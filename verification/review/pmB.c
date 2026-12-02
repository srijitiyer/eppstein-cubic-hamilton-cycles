/* Exhaustive test of Consequence B' over Hamiltonian cubic graphs: G = C_n + chords, e = (0,1).
   If G - e has girth >= 5, check pm(G-e)^3 <= 2^(n-2)  (i.e. pm(G-e) <= 2^((n-2)/3)), exactly.
   usage: pmB n */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MAXN 32
static int n, mate[MAXN];
static unsigned nbm[MAXN];
static long long nd = 0, ngirth = 0, viol = 0, tight = 0;
static double best = 0; static long long bestpm = 0; static int bestm[MAXN];

static long long pmrec(unsigned mask) {
    if (!mask) return 1;
    int i = __builtin_ctz(mask);
    unsigned rest = mask & ~(1u << i), c = nbm[i] & rest; long long t = 0;
    while (c) { int j = __builtin_ctz(c); c &= c - 1; t += pmrec(rest & ~(1u << j)); }
    return t;
}

static int refl_ok(void) {
    int m2[MAXN];
    for (int i = 0; i < n; i++) m2[(1 - i + n) % n] = (1 - mate[i] + n) % n;
    for (int i = 0; i < n; i++) { if (mate[i] < m2[i]) return 1; if (mate[i] > m2[i]) return 0; }
    return 1;
}

static void process(void) {
    if (!refl_ok()) return;
    nd++;
    memset(nbm, 0, sizeof nbm);
    for (int v = 0; v < n; v++) { nbm[v] |= 1u << ((v + 1) % n); nbm[v] |= 1u << ((v + n - 1) % n); nbm[v] |= 1u << mate[v]; }
    nbm[0] &= ~2u; nbm[1] &= ~1u;          /* delete e = (0,1) */
    for (int s = 0; s < n; s++) {           /* girth >= 5 test */
        unsigned N1 = nbm[s], seen = 0, c = N1;
        while (c) { int a = __builtin_ctz(c); c &= c - 1;
            if (nbm[a] & N1) return;        /* triangle */
            unsigned x = nbm[a] & ~(1u << s);
            if (x & seen) return;           /* 4-cycle */
            seen |= x; }
    }
    ngirth++;
    long long p = pmrec((n == 32) ? 0xffffffffu : ((1u << n) - 1));
    /* p^3 <= 2^(n-2) ?  use long double / exact via __int128 */
    __int128 p3 = (__int128)p * p * p, rhs = (__int128)1 << (n - 2);
    if (p3 > rhs) { viol++; if (viol <= 5) { printf("VIOLATION pm=%lld mate:", p); for (int i = 0; i < n; i++) printf(" %d", mate[i]); printf("\n"); } }
    if (p3 == rhs) tight++;
    double r = (double)p / __builtin_pow(2.0, (n - 2) / 3.0);
    if (r > best) { best = r; bestpm = p; memcpy(bestm, mate, sizeof mate); }
}

static void gen(int i) {
    while (i < n && mate[i] >= 0) i++;
    if (i == n) { process(); return; }
    for (int j = i + 1; j < n; j++) {
        if (mate[j] >= 0 || j == i + 1 || (i == 0 && j == n - 1)) continue;
        mate[i] = j; mate[j] = i; gen(i + 1); mate[i] = mate[j] = -1;
    }
}

int main(int argc, char **argv) {
    n = atoi(argv[1]);
    for (int i = 0; i < n; i++) mate[i] = -1;
    gen(0);
    printf("n=%d diagrams(orbit reps)=%lld with girth(G-e)>=5: %lld  violations=%lld  tight(pm=2^((n-2)/3))=%lld  best ratio=%.4f (pm=%lld) mate:",
           n, nd, ngirth, viol, tight, best, bestpm);
    for (int i = 0; i < n; i++) printf(" %d", bestm[i]);
    printf("\n");
    return 0;
}
