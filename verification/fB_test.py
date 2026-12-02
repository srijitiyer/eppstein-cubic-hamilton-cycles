"""For non-bipartite G - e (C4-free), test f(B) <= alpha^{-2} for the bipartite double cover B of G - e, i.e.
pm(B) <= alpha^{2n-4}; also report pm(G-e)^2 / pm(B) (Alon-Friedland slack) and h(G,e)."""
import sys, random, collections
sys.path.insert(0, "runs")
import networkx as nx
from pm_residual import pm_count, has_c4
import proof_rules as P
ALPHA = 2 ** (1 / 3)
def double_cover(H):
    B = nx.Graph()
    for a, b in H.edges():
        B.add_edge((a, 0), (b, 1)); B.add_edge((b, 0), (a, 1))
    return B
rng = random.Random(8)
rows = []
named = {"petersen": nx.petersen_graph(), "dodecahedron": nx.dodecahedral_graph(), "GP(7,2)": nx.generalized_petersen_graph(7, 2) if hasattr(nx, "generalized_petersen_graph") else None}
for n in (10, 14, 20):
    for t in range(12):
        G = nx.random_regular_graph(3, n, seed=rng.randrange(10**9))
        if nx.is_connected(G) and nx.girth(G) >= 5 and not nx.is_bipartite(G): named[f"r{n}_{t}"] = G
for name, G in named.items():
    if G is None: continue
    G = nx.convert_node_labels_to_integers(nx.Graph(G)); n = G.number_of_nodes()
    for e in list(G.edges())[:3]:
        H = G.copy(); H.remove_edge(*e)
        if has_c4(H) or nx.is_bipartite(H): continue
        B = double_cover(H)
        pmB = pm_count(B); pmH = pm_count(H)
        fB = pmB * ALPHA ** (-(2 * n - 2))
        h = P.h_pinned(nx.MultiGraph(G), (e[0], e[1], 0)) if n <= 20 else -1
        rows.append((fB, name, n, pmH, pmB, h))
rows.sort(reverse=True)
for r in rows[:10]:
    print(f"  {r[1]:12s} n={r[2]:2d} pm(G-e)={r[3]:4d} pm(B)={r[4]:7d} f(B)={r[0]:.4f} (need <= {ALPHA**-2:.4f}); h={r[5]}; pm(G-e)/2^floor(n/3)={r[3]/2**(r[2]//3):.3f}")
