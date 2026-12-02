"""Exhaustive list of connected subcubic graphs of girth >= 5 (no triangles, no 4-cycles) with a vertex of degree <= 2,
up to N vertices, whose normalized permanent f(H) = alpha^{-(e - v/2)} pm(H) exceeds alpha^{-1}.
Generation: add a new vertex adjacent to a nonempty set (size <= 3) of existing vertices of degree < 3 (BFS-order
argument: every connected graph arises), keep max degree 3 and girth >= 5, de-duplicate up to isomorphism."""
import sys, itertools, collections, time
sys.path.insert(0, "runs")
import networkx as nx
from pm_residual import pm_count
ALPHA = 2 ** (1 / 3)
N = int(sys.argv[1]) if len(sys.argv) > 1 else 12

def girth_ok_after(G, v):
    """check no cycle of length 3 or 4 through the new vertex v"""
    nb = list(G[v])
    for a, b in itertools.combinations(nb, 2):
        if G.has_edge(a, b): return False                  # triangle
        if (set(G[a]) & set(G[b])) - {v}: return False      # 4-cycle
    return True

level = {1: [nx.empty_graph(1)]}
t0 = time.time()
for m in range(1, N):
    buckets = collections.defaultdict(list)
    for G in level[m]:
        avail = [u for u in G if G.degree(u) < 3]
        for r in (1, 2, 3):
            for S in itertools.combinations(avail, r):
                H = G.copy(); H.add_node(m)
                H.add_edges_from((m, u) for u in S)
                if not girth_ok_after(H, m): continue
                key = nx.weisfeiler_lehman_graph_hash(H, iterations=4)
                if any(nx.is_isomorphic(H, X) for X in buckets[key]): continue
                buckets[key].append(H)
    level[m + 1] = [G for l in buckets.values() for G in l]
    print(f"n={m+1}: {len(level[m+1])} connected subcubic girth>=5 graphs ({time.time()-t0:.0f}s)", flush=True)

exc = []
tight = collections.Counter()
for m in range(2, N + 1, 2):
    for G in level[m]:
        if min(d for _, d in G.degree()) > 2: continue
        pm = pm_count(G)
        if pm == 0: continue
        f = pm * ALPHA ** (-(G.number_of_edges() - m / 2))
        if f > ALPHA ** -1 + 1e-9:
            exc.append((m, G.number_of_edges(), pm, round(f, 4), sorted(d for _, d in G.degree())))
        elif abs(f - ALPHA ** -1) < 1e-9:
            tight[m] += 1
print("graphs with f > alpha^-1:")
for x in exc: print("  ", x)
print("graphs with f = alpha^-1 exactly, by order:", dict(tight))
