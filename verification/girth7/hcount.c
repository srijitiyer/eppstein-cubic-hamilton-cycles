/* Count Hamilton cycles of a cubic graph given as: n, then n lines of 3 neighbours.  DFS from vertex 0 with
   dead-end pruning (same rule as chords_total.c, validated there).  Prints h. */
#include <stdio.h>
#include <stdlib.h>
#define MAXN 64
static int n, nb[MAXN][3]; static unsigned long long visited; static long long cnt;
static int avail(int y, int cur) { int a = 0; for (int k = 0; k < 3; k++) { int z = nb[y][k]; if (!((visited >> z) & 1ULL) || z == 0 || z == cur) a++; } return a; }
static void dfs(int v, int d) {
    if (d == n) { for (int k = 0; k < 3; k++) if (nb[v][k] == 0) cnt++; return; }
    for (int k = 0; k < 3; k++) { int x = nb[v][k]; if ((visited >> x) & 1ULL) continue;
        visited |= 1ULL << x; int ok = 1;
        for (int j = 0; j < 3 && ok; j++) { int y = nb[v][j]; if (y != x && !((visited >> y) & 1ULL) && avail(y, x) < 2) ok = 0; }
        if (ok) dfs(x, d + 1); visited &= ~(1ULL << x); } }
int main(void) { if (scanf("%d", &n) != 1) return 1;
    for (int v = 0; v < n; v++) for (int k = 0; k < 3; k++) scanf("%d", &nb[v][k]);
    visited = 1ULL; cnt = 0; dfs(0, 1); printf("%lld\n", cnt / 2); return 0; }
