/* Independent exhaustive test of Eppstein's bound (simple mode) and of Theorem M (multigraph mode).
   Every Hamiltonian cubic (multi)graph on n vertices = cycle 0..n-1 + a perfect matching ("chords").
   Pinning e = cycle edge (0,1) and enumerating ALL chord matchings covers every pair (G,e) with h(G,e) >= 1
   (rotate a Hamilton cycle through e onto the base cycle).
   simple mode: chords may not join cycle-neighbours.  multi mode: they may (each such chord = one digon).
   Bound checked: h <= 2^floor((n+p)/3), p = #digons.  Reflection i -> 1-i (mod n) fixes edge (0,1): we only
   process the lexicographically smaller of D and its reflection.
   usage: chords n [multi] */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAXN 32
static int n, multi, norefl;
static int mate[MAXN];
static int nb[MAXN][3], mu[MAXN][3], nd[MAXN];   /* distinct neighbours and multiplicities */
static int dead[MAXN];
static unsigned visited;
static long long cnt;
static long long hist[4096];
static long long ndiag = 0, nproc = 0;
static int best_ratio_num = -1; /* track max h / bound */
static double best_ratio = 0;
static int best_mate[MAXN]; static long long best_h; static int best_p;
static long long viol = 0;

static void dfs(int v, int depth, long long w) {
    if (depth == n) {
        for (int k = 0; k < nd[v]; k++) if (nb[v][k] == 0) { cnt += w * mu[v][k]; }
        return;
    }
    for (int k = 0; k < nd[v]; k++) {
        int x = nb[v][k];
        if (visited >> x & 1) continue;
        /* v becomes interior */
        for (int j = 0; j < nd[v]; j++) dead[nb[v][j]]++;
        visited |= 1u << x;
        int ok = 1;
        for (int j = 0; j < nd[v] && ok; j++) {
            int y = nb[v][j];
            if (y != x && !(visited >> y & 1)) { if (nd[y] - dead[y] < 2) ok = 0; }
        }
        if (ok) dfs(x, depth + 1, w * mu[v][k]);
        visited &= ~(1u << x);
        for (int j = 0; j < nd[v]; j++) dead[nb[v][j]]--;
    }
}

static void addnb(int v, int w) {
    for (int k = 0; k < nd[v]; k++) if (nb[v][k] == w) { mu[v][k]++; return; }
    nb[v][nd[v]] = w; mu[v][nd[v]] = 1; nd[v]++;
}

static long long h01(void) {
    memset(nd, 0, sizeof nd); memset(dead, 0, sizeof dead);
    for (int v = 0; v < n; v++) { addnb(v, (v + 1) % n); addnb(v, (v + n - 1) % n); addnb(v, mate[v]); }
    cnt = 0; visited = 1u | 2u;
    /* path 0 -> 1 via the pinned cycle edge; 0 keeps one free slot (closing edge), so 0 is not 'dead' */
    dfs(1, 2, 1);
    return cnt;
}

static int refl_smaller_or_equal(void) {
    /* reflection s(i) = (1 - i) mod n; compare mate sequence of reflected diagram with original */
    int m2[MAXN];
    for (int i = 0; i < n; i++) { int si = (1 - i + n) % n; int sj = (1 - mate[i] + n) % n; m2[si] = sj; }
    for (int i = 0; i < n; i++) { if (mate[i] < m2[i]) return 1; if (mate[i] > m2[i]) return 0; }
    return 1;
}

static void process(void) {
    ndiag++;
    if (!norefl && !refl_smaller_or_equal()) return;
    nproc++;
    int p = 0;
    for (int i = 0; i < n; i++) if (mate[i] > i && (mate[i] == i + 1 || (i == 0 && mate[i] == n - 1))) p++;
    long long h = h01();
    int N = n + p; long long bound = 1LL << (N / 3);
    if (h < 4096) hist[h]++;
    if (h > bound) {
        viol++;
        if (viol <= 5) { printf("VIOLATION h=%lld bound=%lld p=%d mate:", h, bound, p); for (int i = 0; i < n; i++) printf(" %d", mate[i]); printf("\n"); }
    }
    double r = (double)h / (double)bound;
    if (r > best_ratio) { best_ratio = r; memcpy(best_mate, mate, sizeof mate); best_h = h; best_p = p; }
}

static void gen(int i) {
    while (i < n && mate[i] >= 0) i++;
    if (i == n) { process(); return; }
    for (int j = i + 1; j < n; j++) {
        if (mate[j] >= 0) continue;
        int adjc = (j == i + 1) || (i == 0 && j == n - 1);
        if (adjc && !multi) continue;
        mate[i] = j; mate[j] = i;
        gen(i + 1);
        mate[i] = mate[j] = -1;
    }
}

int main(int argc, char **argv) {
    n = atoi(argv[1]); multi = argc > 2 && strcmp(argv[2], "multi") == 0; norefl = argc > 3;
    if (n < 4 || n % 2 || n > 30) { fprintf(stderr, "bad n\n"); return 1; }
    for (int i = 0; i < n; i++) mate[i] = -1;
    gen(0);
    printf("n=%d mode=%s diagrams=%lld processed=%lld violations=%lld\n", n, multi ? "multi" : "simple", ndiag, nproc, viol);
    printf("best h/bound = %.4f (h=%lld, p=%d, bound=%lld) mate:", best_ratio, best_h, best_p, 1LL << ((n + best_p) / 3));
    for (int i = 0; i < n; i++) printf(" %d", best_mate[i]);
    printf("\nhistogram of h (nonzero):");
    for (int h = 0; h < 4096; h++) if (hist[h]) printf(" %d:%lld", h, hist[h]);
    printf("\n");
    return 0;
}
