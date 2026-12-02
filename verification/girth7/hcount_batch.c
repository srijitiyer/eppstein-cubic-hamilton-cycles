/* Batch Hamilton cycle counter for cubic graphs.  Input: repeated blocks "n" then n lines of 3 neighbours.
   Output: one count per graph.  Same DFS with dead-end pruning as hcount.c. */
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
int main(void) {
    while (scanf("%d", &n) == 1) {
        for (int v = 0; v < n; v++) for (int k = 0; k < 3; k++) if (scanf("%d", &nb[v][k]) != 1) return 1;
        visited = 1ULL; cnt = 0; dfs(0, 1); printf("%lld\n", cnt / 2); fflush(stdout);
    }
    return 0; }
