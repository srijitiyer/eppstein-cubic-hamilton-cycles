import sys, random, collections
sys.path.insert(0, "runs")
import networkx as nx, io, contextlib
with contextlib.redirect_stdout(io.StringIO()):
    import bstar_checker as C
from bstar_families import girth_ge5, is_exceptional
ALPHA = 2 ** (1 / 3)
rng = random.Random(9)
bases = [nx.heawood_graph(), nx.LCF_graph(16, [5, -5], 8), nx.pappus_graph(), nx.desargues_graph(), nx.dodecahedral_graph(),
         nx.petersen_graph(), nx.LCF_graph(26, [-7, 7], 13), nx.LCF_graph(24, [12, 7, -7], 8)]
for n in (16, 18, 20, 22, 24):
    c = 0
    while c < 6:
        G = nx.random_regular_graph(3, n, seed=rng.randrange(10**9))
        if nx.is_connected(G) and nx.girth(G) >= 5: bases.append(G); c += 1
stats = collections.Counter(); fails = []; fam_sizes = collections.Counter()
for G in bases:
    G = nx.convert_node_labels_to_integers(G); E = list(G.edges()); V = list(G.nodes())
    for trial in range(25):
        H = G.copy()
        k = rng.choice([1, 1, 2, 3])
        if rng.random() < 0.5: H.remove_edges_from(rng.sample(E, k))
        else: H.remove_nodes_from(rng.sample(V, 2 * k))
        for c in list(nx.connected_components(H)):
            K = H.subgraph(c).copy()
            if K.number_of_nodes() < 2 or K.number_of_nodes() > 26 or min(d for _, d in K.degree()) > 2 or is_exceptional(K): continue
            lab, b = C.case_bound(K); stats[lab] += 1
            if b > ALPHA ** -1 + 1e-9:
                fe = C.fexact(K); stats["needs finite family"] += 1; fam_sizes[K.number_of_nodes()] += 1
                if fe > ALPHA ** -1 + 1e-9: fails.append((K.number_of_nodes(), lab, round(fe, 4)))
print(dict(stats)); print("finite-family sizes:", dict(fam_sizes)); print("genuine failures:", fails[:5], len(fails))
