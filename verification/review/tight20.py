import sys
sys.argv = sys.argv[:1]
import networkx as nx, lemmas_random as L
H = nx.heawood_graph(); u, v = next(iter(H.edges())); H.remove_edge(u, v)
K = nx.complete_bipartite_graph(3, 3); K = nx.relabel_nodes(K, {i: ("k", i) for i in K}); K.remove_edge(("k", 0), ("k", 3))
G = nx.union(H, K); G.add_edge(u, ("k", 0)); G.add_edge(("k", 3), v)
g = L.from_nx(G); Gi = nx.convert_node_labels_to_integers(G)
hs = [L.hc(g, i) for i in range(len(g.E))]
print("n =", g.n, "max h(G,e) =", max(hs), "F(n) =", 2 ** (g.n // 3), "cubic:", all(d == 3 for _, d in G.degree()))
