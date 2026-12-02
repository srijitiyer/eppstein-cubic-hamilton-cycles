import sys, random, collections, time
sys.path.insert(0, "runs")
import networkx as nx
import proof_rules as P, stress
from stress2 import gadget_insert, K33e, CUBEe
rng = random.Random(int(sys.argv[1])); N = int(sys.argv[2]); maxn = int(sys.argv[3]) if len(sys.argv) > 3 else 18
stats = collections.Counter(); t0 = time.time()
LAD = nx.ladder_graph(3); LAD.remove_edge(0, 3)   # 2x3 grid minus an end rung -> two degree-2 ports
for trial in range(N):
    base_n = rng.choice([4, 6, 8, 10, 12])
    G0 = nx.random_regular_graph(3, base_n, seed=rng.randrange(10**9)) if base_n > 4 else nx.complete_graph(4)
    for _ in range(rng.randint(0, 6)):
        r = rng.random()
        if r < 0.55: G0 = stress.square_insert(G0, rng)
        elif r < 0.75: G0 = gadget_insert(G0, rng, K33e)
        elif r < 0.9: G0 = gadget_insert(G0, rng, CUBEe)
        else: G0 = gadget_insert(G0, rng, LAD)
    G0 = nx.convert_node_labels_to_integers(G0)
    if not nx.is_connected(G0) or any(d != 3 for _, d in G0.degree()): continue
    G = nx.MultiGraph(G0)
    for (a, b) in rng.sample(list(G0.edges()), 2):
        r = P.check_instance(G, (a, b, 0), max_n_count=maxn)
        stats["ok" if r is None else r[0]] += 1
        if r is not None: print("PROBLEM", r[0], r[1] if len(r) > 1 else "", flush=True)
print(dict(stats), f"{time.time()-t0:.0f}s")
