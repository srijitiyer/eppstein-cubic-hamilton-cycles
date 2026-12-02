"""Empirical sup of the ABW-normalized permanent f(H) = alpha^{-(e - v/2)} perm(H) over connected C4-free balanced
bipartite graphs with max degree 3 and at least one vertex of degree 2, grouped by the number d of degree-2 vertices.
Candidates: subgraphs of C4-free cubic bipartite graphs (delete random vertex pairs / edges) and random constructions."""
import sys, random, collections, itertools, math
sys.path.insert(0, "runs")
import networkx as nx
from pm_residual import pm_count, has_c4
ALPHA = 2 ** (1 / 3)
def fval(H):
    pm = pm_count(H)
    return pm * ALPHA ** (-(H.number_of_edges() - H.number_of_nodes() / 2)), pm
bases = {"heawood": nx.heawood_graph(), "pappus": nx.pappus_graph(), "desargues": nx.desargues_graph(),
         "MK": nx.LCF_graph(16, [5, -5], 8), "F26A": nx.LCF_graph(26, [-7, 7], 13), "nauru": nx.LCF_graph(24, [5, -9, 7, -7, 9, -5], 4),
         "GP(10,3)": nx.LCF_graph(20, [5, -5, 9, -9], 5)}
rng = random.Random(5)
best = collections.defaultdict(list)
def consider(H, tag):
    if H.number_of_nodes() < 2 or not nx.is_connected(H) or not nx.is_bipartite(H): return
    if max(d for _, d in H.degree()) > 3 or min(d for _, d in H.degree()) < 1: return
    L, R = nx.bipartite.sets(H)
    if len(L) != len(R) or has_c4(H): return
    d2 = sum(1 for _, d in H.degree() if d == 2)
    if d2 == 0: return
    f, pm = fval(H)
    if pm == 0: return
    best[d2].append((f, tag, H.number_of_nodes(), pm))
for name, G in bases.items():
    G = nx.convert_node_labels_to_integers(nx.Graph(G))
    if not nx.is_bipartite(G) or has_c4(G): continue
    E = list(G.edges()); V = list(G.nodes())
    for e in E[:3]:
        H = G.copy(); H.remove_edge(*e); consider(H, f"{name}-e")
    for _ in range(60):   # delete an adjacent vertex pair (keeps balance)
        a, b = rng.choice(E); H = G.copy(); H.remove_nodes_from([a, b]); consider(H, f"{name}-ab")
    for _ in range(60):   # delete two edges
        e1, e2 = rng.sample(E, 2); H = G.copy(); H.remove_edges_from([e1, e2]); consider(H, f"{name}-2e")
    for _ in range(60):   # delete two adjacent pairs
        (a, b), (c, d) = rng.sample(E, 2)
        if len({a, b, c, d}) < 4: continue
        H = G.copy(); H.remove_nodes_from([a, b, c, d]); consider(H, f"{name}-2ab")
    for _ in range(40):   # delete a path of 4 vertices (balanced)
        a = rng.choice(V); P = [a]
        while len(P) < 4:
            nb = [w for w in G[P[-1]] if w not in P]
            if not nb: break
            P.append(rng.choice(nb))
        if len(P) == 4:
            H = G.copy(); H.remove_nodes_from(P); consider(H, f"{name}-P4")
# small classics
consider(nx.cycle_graph(8), "C8"); consider(nx.cycle_graph(10), "C10")
th = nx.Graph([("a", f"x{i}") for i in range(3)] + [(f"x{i}", f"y{i}") for i in range(3)] + [(f"y{i}", "b") for i in range(3)])
consider(th, "theta333(J?)")
for d2 in sorted(best):
    lst = sorted(best[d2], reverse=True)[:4]
    print(f"d={d2:2d}: " + "; ".join(f"{t}(v={v},pm={pm}) f={f:.4f}" for f, t, v, pm in lst))
print("alpha^-1 =", ALPHA ** -1, " c1 =", ALPHA ** -2 + ALPHA ** -7)
