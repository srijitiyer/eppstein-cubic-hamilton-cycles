"""Wider stress test: square insertions, K33-minus-edge and cube-minus-edge gadget insertions, several seeds."""
import sys, random, collections, time
sys.path.insert(0, "runs")
import networkx as nx
import reducer as R
from stress import square_insert, is_closed_ladder

def gadget_insert(G, rng, gadget):
    """Replace an edge uv by u - [gadget with two degree-2 ports] - v."""
    E = list(G.edges()); u, v = rng.choice(E)
    H = G.copy(); H.remove_edge(u, v)
    m = max(H.nodes()) + 1
    Gd = nx.convert_node_labels_to_integers(gadget, first_label=m)
    deg2 = [x for x in Gd if Gd.degree(x) == 2]
    H = nx.union(H, Gd)
    H.add_edge(u, deg2[0]); H.add_edge(v, deg2[1])
    return H

K33e = nx.complete_bipartite_graph(3, 3); K33e.remove_edge(0, 3)
CUBEe = nx.cubical_graph(); CUBEe.remove_edge(0, 1)
seeds = [int(s) for s in sys.argv[1:]] or [5, 6, 7]
stats = collections.Counter(); stuck = []
t0 = time.time()
for seed in seeds:
    rng = random.Random(seed)
    for trial in range(300):
        base_n = rng.choice([4, 6, 8, 10, 12])
        G = nx.random_regular_graph(3, base_n, seed=rng.randrange(10**9)) if base_n > 4 else nx.complete_graph(4)
        for _ in range(rng.randint(1, 7)):
            r = rng.random()
            if r < 0.6: G = square_insert(G, rng)
            elif r < 0.8: G = gadget_insert(G, rng, K33e)
            else: G = gadget_insert(G, rng, CUBEe)
        G = nx.convert_node_labels_to_integers(G)
        if not nx.is_connected(G) or G.number_of_nodes() > 44: continue
        for e in rng.sample(list(G.edges()), 2):
            res = R.classify2(G, e)
            key = res if isinstance(res, str) else res[0]
            stats[key] += 1
            if key == "STUCK" and not is_closed_ladder(G):
                stuck.append((nx.to_graph6_bytes(G, header=False).strip().decode(), e))
    print("seed", seed, dict(stats), f"{time.time()-t0:.0f}s", flush=True)
print("non-ladder stuck:", len(stuck))
for s in stuck[:12]: print("  ", s)
