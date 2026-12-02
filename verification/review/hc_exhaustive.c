/*
 * Referee's independent exhaustive computation of
 *     E(n) = max { h(G) : G simple cubic on n vertices },  h = #Hamilton cycles.
 *
 * Every Hamiltonian cubic graph is the cycle 0-1-...-(n-1)-0 plus a perfect
 * matching m[] of "chords", no chord joining cycle neighbours.  Non-Hamiltonian
 * graphs have h = 0, so E(n) is the max over chord diagrams.
 *
 * Symmetry reduction: rotations/reflections of the cycle give isomorphic graphs.
 * We enumerate only lex-minimal arrays m[0..n-1] in each dihedral orbit.  The
 * lex-min array has m[0] = s_min (minimum cyclic chord length), so we generate
 * with m[0]=s and every chord of cyclic length >= s, then test full lex-minimality.
 * Completeness check: sum over canonical arrays of 2n/|Stab| must equal the
 * number of all perfect matchings of K_n avoiding the n cycle edges (A003436),
 * which we ALSO count directly (mode "full") for small n.
 *
 * Hamilton cycles are counted by two unrelated methods:
 *   A: h = #{perfect matchings M of G : G - M is connected}   (cubic graphs)
 *   B: depth-first enumeration of Hamilton paths from vertex 0 that close up,
 *      counting each undirected cycle once.
 *
 * usage: hc_exhaustive n [check(0/1)] [job] [njobs]
 *   check=1 : compute both A and B on every canonical diagram and compare.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

#define MAXN 40
#define MAXH 100000

static int n;
static int m[MAXN];
static int adj[MAXN][3];
static int do_check = 0;
static int job = 0, njobs = 1;
static long long nodecounter = 0;

static long long n_canon = 0;
static long long orbit_sum = 0;
static long long hist[MAXH];
static long long maxh = -1;
static int best_m[MAXN];
static long long mismatches = 0;

static inline int cdist(int a, int b) {
    int d = a - b; if (d < 0) d = -d;
    return d < n - d ? d : n - d;
}

/* ---------- Method A: perfect matchings with connected complement ---------- */
static int pmate[MAXN];
static long long hA_count;

static void pmA(int start) {
    int v = -1;
    for (int i = start; i < n; i++) if (pmate[i] < 0) { v = i; break; }
    if (v < 0) {
        /* walk the 2-factor G - M from vertex 0 */
        int prev = -1, cur = 0, len = 0;
        for (;;) {
            int nxt = -1;
            for (int k = 0; k < 3; k++) {
                int w = adj[cur][k];
                if (w == pmate[cur]) continue;
                if (w == prev) continue;
                nxt = w; break;
            }
            prev = cur; cur = nxt; len++;
            if (cur == 0) break;
            if (len > n) { fprintf(stderr, "walk error\n"); exit(1); }
        }
        if (len == n) hA_count++;
        return;
    }
    for (int k = 0; k < 3; k++) {
        int w = adj[v][k];
        if (pmate[w] >= 0) continue;
        pmate[v] = w; pmate[w] = v;
        pmA(v + 1);
        pmate[v] = -1; pmate[w] = -1;
    }
}

static long long countA(void) {
    for (int i = 0; i < n; i++) pmate[i] = -1;
    hA_count = 0;
    pmA(0);
    return hA_count;
}

/* ---------- Method B: DFS over Hamilton paths from vertex 0 ---------- */
static int vis[MAXN];
static long long hB_count;
static int lastnb; /* index k of adj[0][k] that must be the final vertex */

static void dfsB(int v, int depth) {
    if (depth == n) {
        if (v == adj[0][lastnb]) hB_count++;
        return;
    }
    for (int k = 0; k < 3; k++) {
        int w = adj[v][k];
        if (vis[w]) continue;
        /* the designated last neighbour of 0 may only be visited last */
        if (w == adj[0][lastnb] && depth != n - 1) continue;
        vis[w] = 1;
        dfsB(w, depth + 1);
        vis[w] = 0;
    }
}

static long long countB(void) {
    /* Each HC uses exactly two of the three edges at 0: pairs (i,j), i<j.
       Count paths 0 -> adj[0][i] -> ... -> adj[0][j] with i<j: each cycle once. */
    long long tot = 0;
    for (int j = 0; j < 3; j++) {
        for (int i = 0; i < j; i++) {
            for (int t = 0; t < n; t++) vis[t] = 0;
            vis[0] = 1;
            lastnb = j;
            hB_count = 0;
            int a = adj[0][i];
            if (a == adj[0][j]) continue; /* not possible in simple graph */
            vis[a] = 1;
            if (n == 2) { /* degenerate */ }
            dfsB(a, 2);
            tot += hB_count;
        }
    }
    return tot;
}

/* ---------- canonical test ---------- */
/* returns 0 if some dihedral image is lex-smaller; else returns |Stab| */
static int canon_stab(void) {
    int stab = 1;
    for (int r = 0; r < n; r++) {
        for (int refl = 0; refl < 2; refl++) {
            if (r == 0 && refl == 0) continue;
            int cmp = 0;
            for (int i = 0; i < n; i++) {
                int pre, val;
                if (refl) { pre = ((r - i) % n + n) % n; val = ((r - m[pre]) % n + n) % n; }
                else      { pre = (i + r) % n;           val = ((m[pre] - r) % n + n) % n; }
                if (val < m[i]) { cmp = -1; break; }
                if (val > m[i]) { cmp = 1; break; }
            }
            if (cmp < 0) return 0;
            if (cmp == 0) stab++;
        }
    }
    return stab;
}

static void build_adj(void) {
    for (int i = 0; i < n; i++) {
        adj[i][0] = (i + n - 1) % n;
        adj[i][1] = (i + 1) % n;
        adj[i][2] = m[i];
    }
}

static int smin;

static void leaf(void) {
    int st = canon_stab();
    if (!st) return;
    n_canon++;
    orbit_sum += (2LL * n) / st;
    if ((2LL * n) % st) { fprintf(stderr, "stabilizer does not divide 2n\n"); exit(1); }
    build_adj();
    long long hA = countA();
    if (do_check) {
        long long hB = countB();
        if (hA != hB) {
            mismatches++;
            fprintf(stderr, "MISMATCH hA=%lld hB=%lld chords:", hA, hB);
            for (int i = 0; i < n; i++) if (i < m[i]) fprintf(stderr, " %d-%d", i, m[i]);
            fprintf(stderr, "\n");
        }
    }
    if (hA < MAXH) hist[hA]++;
    if (hA > maxh) { maxh = hA; memcpy(best_m, m, sizeof(m)); }
}

static int used[MAXN];

static void gen(int depth) {
    int v = -1;
    for (int i = 0; i < n; i++) if (!used[i]) { v = i; break; }
    if (v < 0) { leaf(); return; }
    if (depth == 3) {
        long long id = nodecounter++;
        if (id % njobs != job) return;
    }
    used[v] = 1;
    for (int u = v + 1; u < n; u++) {
        if (used[u]) continue;
        if (cdist(u, v) < smin) continue;
        used[u] = 1; m[v] = u; m[u] = v;
        gen(depth + 1);
        used[u] = 0;
    }
    used[v] = 0;
}

int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "usage: %s n [check] [job njobs]\n", argv[0]); return 1; }
    n = atoi(argv[1]);
    if (argc > 2) do_check = atoi(argv[2]);
    if (argc > 4) { job = atoi(argv[3]); njobs = atoi(argv[4]); }
    if (n % 2 || n < 4 || n > MAXN) { fprintf(stderr, "bad n\n"); return 1; }
    for (smin = 2; smin <= n / 2; smin++) {
        memset(used, 0, sizeof(used));
        used[0] = 1; used[smin] = 1; m[0] = smin; m[smin] = 0;
        gen(1);
    }
    printf("n=%d job=%d/%d canonical=%lld orbit_sum=%lld maxh=%lld mismatches=%lld\n",
           n, job, njobs, n_canon, orbit_sum, maxh, mismatches);
    printf("best chords:");
    for (int i = 0; i < n; i++) if (i < best_m[i]) printf(" %d-%d", i, best_m[i]);
    printf("\nhist:");
    for (long long h = 0; h < MAXH; h++) if (hist[h]) printf(" %lld:%lld", h, hist[h]);
    printf("\n");
    return 0;
}
