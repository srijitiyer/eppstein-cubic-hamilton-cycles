import itertools, pickle, collections, subprocess
import networkx as nx
from g7_families_lib import pm, girth
ALPHA = 2 ** (1 / 3)
E = pickle.load(open("Estar_g5.pkl", "rb"))
Eh = collections.defaultdict(list)
for X in E: Eh[nx.weisfeiler_lehman_graph_hash(X, iterations=4)].append(X)
def inE(K): return any(nx.is_isomorphic(K, X) for X in Eh.get(nx.weisfeiler_lehman_graph_hash(K, iterations=4), []))
def hc(G):
    G = nx.convert_node_labels_to_integers(G); n = G.number_of_nodes()
    s = f"{n}\n" + "\n".join(" ".join(map(str, sorted(G[v]))) for v in range(n))
    return int(subprocess.run(["./hcount"], input=s, capture_output=True, text=True).stdout.split()[0])
def two_heawood():
    H = nx.heawood_graph(); a = list(H[0]); H1 = nx.relabel_nodes(H, {v: ("A", v) for v in H}); H2 = nx.relabel_nodes(H, {v: ("B", v) for v in H})
    G = nx.union(H1, H2); G.remove_node(("A", 0)); G.remove_node(("B", 0))
    for x in a: G.add_edge(("A", x), ("B", x))
    return nx.convert_node_labels_to_integers(G)
graphs = {"dodecahedron": nx.dodecahedral_graph(), "Desargues": nx.desargues_graph(), "F26A": nx.LCF_graph(26, [-7, 7], 13), "two-Heawood-v": two_heawood()}
for name, G in graphs.items():
    G = nx.convert_node_labels_to_integers(G); n = G.number_of_nodes(); g = girth(G); h = hc(G)
    cyc = next(c for c in nx.simple_cycles(G.to_directed()) if len(c) == g) if g <= 6 else None
    C = cyc; S = set(C); EC = [(C[i], C[(i + 1) % g]) for i in range(g)]
    port = {v: next(w for w in G[v] if w not in S) for v in C}
    total = 0; worst_child = 0.0; bad = 0
    for r in range(1, g // 2 + 1):
        for mu in itertools.combinations(EC, r):
            cov = [x for e in mu for x in e]
            if len(set(cov)) < len(cov): continue
            L = [v for v in C if v not in cov]; W = [port[v] for v in L]
            X = G.copy(); X.remove_nodes_from(list(S) + W); p = pm(X); total += p
            k = X.number_of_edges() - X.number_of_nodes() / 2
            comps = [X.subgraph(c).copy() for c in nx.connected_components(X)]
            good = any(not inE(nx.convert_node_labels_to_integers(K)) for K in comps)
            ratio = p / (ALPHA ** -2 * ALPHA ** k)
            if good: worst_child = max(worst_child, ratio)
            else: bad += 1
    print(f"{name}: n={n} girth={g} h={h}  sum pm(children)={total}  (h <= sum: {h <= total})  "
          f"bound 2^((n-2)/3)={2 ** ((n - 2) / 3):.1f}  worst good-child pm/(B* bound)={worst_child:.3f}  bad children={bad}")
