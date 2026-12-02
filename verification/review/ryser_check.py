import sys, itertools, random
sys.argv = sys.argv[:1]
import networkx as nx
from pmtest import pm as pm_mine
sys.path.insert(0, ".")
def ryser(G):
    L, R = nx.bipartite.sets(G); L, R = sorted(L), sorted(R)
    if len(L) != len(R): return 0
    n = len(L); A = [[1 if G.has_edge(l, r) else 0 for r in R] for l in L]
    tot = 0
    for mask in range(1, 1 << n):
        cols = [j for j in range(n) if mask >> j & 1]
        prod = 1
        for i in range(n):
            s = sum(A[i][j] for j in cols)
            if s == 0: prod = 0; break
            prod *= s
        tot += (-1) ** len(cols) * prod
    return (-1) ** n * tot
gs = {"heawood": nx.heawood_graph(), "desargues": nx.desargues_graph(), "pappus": nx.pappus_graph(),
      "MK": nx.LCF_graph(16, [5, -5], 8), "nauru": nx.LCF_graph(24, [5, -9, 7, -7, 9, -5], 4),
      "tutte_coxeter": nx.LCF_graph(30, [-13, -9, 7, -7, 9, 13], 5), "F26A": nx.LCF_graph(26, [-7, 7], 13)}
rng = random.Random(4)
for name, G in list(gs.items()):
    G = nx.Graph(G); e = next(iter(G.edges())); H = G.copy(); H.remove_edge(*e); gs[name + "-e"] = H
for name, G in gs.items():
    G = nx.convert_node_labels_to_integers(nx.Graph(G))
    print(f"{name:18s} ryser={ryser(G):6d} mine={pm_mine(G):6d}")
