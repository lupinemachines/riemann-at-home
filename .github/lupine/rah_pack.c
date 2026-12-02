/* rah_pack.so: serve lean's .olean/.ir parts from a "pack" (LD_PRELOAD).
 *
 * Every lean process maps ~50K .olean/.ir parts of its imports at the fixed address each header names. On 4 KiB
 * pages that is ~1.6M page-table entries per process, plus open/fstat/read/mmap/close for each part: about
 * two seconds of kernel time per module. The pack is a sparse file on a huge=always tmpfs holding each part at
 * file offset == its address, so whole 2 MiB slots of it can be mapped with one PMD entry each.
 *
 * RAH_PACK=<pack> RAH_PACK_INDEX=<index>: the index is an open-addressing table of (fnv1a64(path), address,
 * size) records written by the build before any process that imports the part starts. When lean opens a
 * listed part read-only, this returns a descriptor of its own (no syscall): fstat gives the size, read/pread/
 * lseek copy from the pack, and mmap at the part's own address returns that address, the pack slots being
 * mapped there already (MAP_PRIVATE, copy-on-write, as lean maps the file). Any other file, and any part whose
 * slots cannot be mapped, goes to the kernel unchanged. The bytes lean sees are the file's bytes. */
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <pthread.h>
#include <stdarg.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <unistd.h>

#define SLOT (2UL << 20)
#define FAKE0 (1 << 29) /* our descriptors: FAKE0 + i, far above any the kernel hands out (nr_open <= 2^20) */
#define NFAKE 4096
typedef struct { uint64_t key, base, size; } ent_t;
typedef struct { const ent_t *e; uint64_t pos; int used; } fake_t;

static fake_t fakes[NFAKE];
static const ent_t *tab;
static uint64_t mask;
static int pack_fd = -1;
static uint8_t *mapped; /* one bit per 2 MiB slot of the 128 TiB user address space */
static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;
static pthread_once_t once = PTHREAD_ONCE_INIT;
static long n_served, n_kernel, n_maps;

static long sys_mmap(void *a, size_t l, int p, int f, int fd, off_t o) { return syscall(SYS_mmap, a, l, p, f, fd, o); }

static void init(void) {
  const char *p = getenv("RAH_PACK"), *ix = getenv("RAH_PACK_INDEX");
  if (!p || !ix) return;
  int fd = syscall(SYS_openat, AT_FDCWD, ix, O_RDONLY | O_CLOEXEC);
  if (fd < 0) return;
  struct stat st;
  long t = -1;
  if (syscall(SYS_fstat, fd, &st) == 0 && st.st_size >= (off_t)sizeof(ent_t)) {
    uint64_t n = st.st_size / sizeof(ent_t);
    if ((n & (n - 1)) == 0) { t = sys_mmap(NULL, st.st_size, PROT_READ, MAP_SHARED, fd, 0); mask = n - 1; }
  }
  syscall(SYS_close, fd);
  long b = sys_mmap(NULL, 1UL << 23, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
  if (t == -1 || b == -1) return;
  tab = (const ent_t *)t;
  mapped = (uint8_t *)b;
  pack_fd = syscall(SYS_openat, AT_FDCWD, p, O_RDONLY | O_CLOEXEC);
}

static uint64_t fnv(const char *s) {
  uint64_t h = 1469598103934665603ULL;
  for (; *s; s++) h = (h ^ (unsigned char)*s) * 1099511628211ULL;
  return h ? h : 1;
}

static const ent_t *lookup(uint64_t key) {
  for (uint64_t i = (key ^ (key >> 29)) & mask;; i = (i + 1) & mask) {
    uint64_t k = __atomic_load_n(&tab[i].key, __ATOMIC_ACQUIRE);
    if (k == key) return &tab[i];
    if (k == 0) return NULL;
  }
}

static int ends(const char *p, size_t n, const char *s) { size_t k = strlen(s); return n > k && !memcmp(p + n - k, s, k); }
static int is_part(const char *p) {
  size_t n = strlen(p);
  return p[0] == '/' && (ends(p, n, ".olean") || ends(p, n, ".olean.server") || ends(p, n, ".olean.private") ||
                         ends(p, n, ".ir") || ends(p, n, ".ir.sig"));
}

static int bit(uint64_t k) { return mapped[k >> 3] >> (k & 7) & 1; }

/* Map the pack's 2 MiB slots covering [a, a+len) that are not mapped yet; 1 when all of them are. */
static int map_slots(uint64_t a, size_t len) {
  uint64_t s = a / SLOT, t = (a + len - 1) / SLOT;
  int ok = 1;
  pthread_mutex_lock(&mu);
  for (uint64_t k = s; k <= t && ok;) {
    if (bit(k)) { k++; continue; }
    uint64_t j = k;
    while (j < t && !bit(j + 1)) j++;
    long r = sys_mmap((void *)(k * SLOT), (j - k + 1) * SLOT, PROT_READ | PROT_WRITE,
                      MAP_PRIVATE | MAP_FIXED_NOREPLACE | MAP_NORESERVE, pack_fd, k * SLOT);
    if (r == (long)(k * SLOT)) {
      for (uint64_t q = k; q <= j; q++) mapped[q >> 3] |= 1 << (q & 7);
      n_maps++;
    } else {
      if (r != -1) syscall(SYS_munmap, r, (j - k + 1) * SLOT);
      ok = 0;
    }
    k = j + 1;
  }
  pthread_mutex_unlock(&mu);
  return ok;
}

static fake_t *fake(int fd) {
  unsigned i = (unsigned)fd - FAKE0;
  return i < NFAKE && __atomic_load_n(&fakes[i].used, __ATOMIC_ACQUIRE) ? &fakes[i] : NULL;
}

/* A descriptor of ours for a packed part, or -1 to let the kernel open it. */
static int try_open(int dfd, const char *path, int flags) {
  if (!path || (flags & O_ACCMODE) != O_RDONLY || (flags & (O_CREAT | O_TRUNC | O_DIRECTORY | O_PATH | O_TMPFILE)) ||
      dfd != AT_FDCWD || !is_part(path))
    return -1;
  pthread_once(&once, init);
  if (pack_fd < 0) return -1;
  const ent_t *e = lookup(fnv(path));
  if (!e || !e->size || !map_slots(e->base, e->size)) return -1;
  for (int i = 0; i < NFAKE; i++) {
    int z = 0;
    if (__atomic_compare_exchange_n(&fakes[i].used, &z, -1, 0, __ATOMIC_ACQ_REL, __ATOMIC_RELAXED)) {
      fakes[i].e = e;
      fakes[i].pos = 0;
      __atomic_store_n(&fakes[i].used, 1, __ATOMIC_RELEASE);
      __atomic_add_fetch(&n_served, 1, __ATOMIC_RELAXED);
      return FAKE0 + i;
    }
  }
  return -1;
}

static int do_open(int dfd, const char *path, int flags, mode_t m) {
  int fd = try_open(dfd, path, flags);
  if (fd >= 0) return fd;
  if (path && is_part(path)) __atomic_add_fetch(&n_kernel, 1, __ATOMIC_RELAXED);
  return syscall(SYS_openat, dfd, path, flags, m);
}

static mode_t mode_arg(int flags, va_list ap) { return (flags & (O_CREAT | O_TMPFILE)) ? (mode_t)va_arg(ap, int) : 0; }
#define OPEN_BODY(dfd, path, flags) do { va_list ap; va_start(ap, flags); mode_t m = mode_arg(flags, ap); va_end(ap); \
    return do_open(dfd, path, flags, m); } while (0)
int open(const char *path, int flags, ...) { OPEN_BODY(AT_FDCWD, path, flags); }
int open64(const char *path, int flags, ...) { OPEN_BODY(AT_FDCWD, path, flags); }
int openat(int dfd, const char *path, int flags, ...) { OPEN_BODY(dfd, path, flags); }
int openat64(int dfd, const char *path, int flags, ...) { OPEN_BODY(dfd, path, flags); }
int __open_2(const char *path, int flags) { return do_open(AT_FDCWD, path, flags, 0); }
int __open64_2(const char *path, int flags) { return do_open(AT_FDCWD, path, flags, 0); }
int __openat_2(int dfd, const char *path, int flags) { return do_open(dfd, path, flags, 0); }
int __openat64_2(int dfd, const char *path, int flags) { return do_open(dfd, path, flags, 0); }

int close(int fd) {
  fake_t *f = fake(fd);
  if (f) { __atomic_store_n(&f->used, 0, __ATOMIC_RELEASE); return 0; }
  return syscall(SYS_close, fd);
}

static ssize_t copy_out(fake_t *f, void *buf, size_t n, uint64_t pos) {
  if (pos >= f->e->size) return 0;
  if (n > f->e->size - pos) n = f->e->size - pos;
  memcpy(buf, (const char *)f->e->base + pos, n);
  return n;
}
ssize_t read(int fd, void *buf, size_t n) {
  fake_t *f = fake(fd);
  if (!f) return syscall(SYS_read, fd, buf, n);
  ssize_t k = copy_out(f, buf, n, f->pos);
  f->pos += k;
  return k;
}
ssize_t pread(int fd, void *buf, size_t n, off_t off) {
  fake_t *f = fake(fd);
  if (!f) return syscall(SYS_pread64, fd, buf, n, off);
  if (off < 0) { errno = EINVAL; return -1; }
  return copy_out(f, buf, n, off);
}
ssize_t pread64(int fd, void *buf, size_t n, off_t off) { return pread(fd, buf, n, off); }
off_t lseek(int fd, off_t off, int whence) {
  fake_t *f = fake(fd);
  if (!f) return syscall(SYS_lseek, fd, off, whence);
  int64_t p = whence == SEEK_SET ? off : whence == SEEK_CUR ? (int64_t)f->pos + off : whence == SEEK_END ? (int64_t)f->e->size + off : -1;
  if (p < 0) { errno = EINVAL; return -1; }
  f->pos = p;
  return p;
}
off_t lseek64(int fd, off_t off, int whence) { return lseek(fd, off, whence); }

static int fake_stat(fake_t *f, struct stat *st) {
  memset(st, 0, sizeof *st);
  st->st_mode = S_IFREG | 0644;
  st->st_nlink = 1;
  st->st_size = f->e->size;
  st->st_blksize = 4096;
  st->st_blocks = (f->e->size + 511) / 512;
  return 0;
}
int fstat(int fd, struct stat *st) { fake_t *f = fake(fd); return f ? fake_stat(f, st) : syscall(SYS_fstat, fd, st); }
int fstat64(int fd, struct stat64 *st) { return fstat(fd, (struct stat *)st); }
int __fxstat(int ver, int fd, struct stat *st) { (void)ver; return fstat(fd, st); }
int __fxstat64(int ver, int fd, struct stat64 *st) { (void)ver; return fstat(fd, (struct stat *)st); }

void *mmap(void *addr, size_t len, int prot, int flags, int fd, off_t off) {
  fake_t *f = fake(fd);
  if (!f) return (void *)sys_mmap(addr, len, prot, flags, fd, off);
  /* the slots are mapped already: lean's own call, at the part's address, needs nothing more */
  if ((uint64_t)addr == f->e->base && len == f->e->size && off == 0 && (flags & MAP_PRIVATE) && !(flags & MAP_SHARED))
    return addr;
  errno = EINVAL; /* anything else: lean falls back to reading the part, which read() serves */
  return MAP_FAILED;
}
void *mmap64(void *addr, size_t len, int prot, int flags, int fd, off_t off) { return mmap(addr, len, prot, flags, fd, off); }

int munmap(void *addr, size_t len) {
  if (mapped && len) { /* forget slots this touches, so they are never taken as still mapped */
    uint64_t s = (uint64_t)addr / SLOT, t = ((uint64_t)addr + len - 1) / SLOT;
    if (t < (1UL << 26)) {
      pthread_mutex_lock(&mu);
      for (uint64_t k = s; k <= t; k++) mapped[k >> 3] &= ~(1 << (k & 7));
      pthread_mutex_unlock(&mu);
    }
  }
  return syscall(SYS_munmap, addr, len);
}

/* RAH_NUMA_NODE=n: prefer node n for this process's memory (it runs on that node's CPUs). Besides placing pages
 * where the default local policy would, a policy of its own takes the process out of automatic NUMA balancing,
 * which otherwise keeps unmapping its pages to sample accesses and migrating shared ones between the nodes. */
__attribute__((constructor)) static void numa_prefer(void) {
  const char *n = getenv("RAH_NUMA_NODE");
  if (n && *n) {
    int node = atoi(n);
    unsigned long mask[16] = {0};
    if (node >= 0 && node < 1024) {
      mask[node / 64] = 1UL << (node % 64);
      syscall(SYS_set_mempolicy, 1 /* MPOL_PREFERRED */, mask, 1024UL);
    }
  }
}

__attribute__((destructor)) static void stats(void) {
  const char *p = getenv("RAH_PACK_STATS");
  if (!p || !(n_served + n_kernel)) return;
  char b[200];
  int n = snprintf(b, sizeof b, "rah_pack pid %d: %ld parts from the pack, %ld from files, %ld slot maps\n", getpid(),
                   n_served, n_kernel, n_maps);
  int fd = syscall(SYS_openat, AT_FDCWD, p, O_WRONLY | O_CREAT | O_APPEND, 0644);
  if (fd >= 0) { if (syscall(SYS_write, fd, b, n) < 0) {} syscall(SYS_close, fd); }
}
