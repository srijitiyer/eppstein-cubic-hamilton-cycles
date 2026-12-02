"""Stress test of the reducer on random cubic graphs enriched with 4-cycles (square insertions)."""
import sys, random, collections, time
sys.path.insert(0, "runs")
import networkx as nx
import reducer as R

def square_insert(G, rng):
    """Pick two disjoint edges uv, xy; subdivide u-a-b-v and x-c-d-y; add ac, bd (new 4-cycle a b d c)."""
    E = list(G.edges())
    for _ in range(50):
        (u, v), (x, y) = rng.sample(E, 2)
        if len({u, v, x, y}) < 4: continue
        m = max(G.nodes()) + 1
        a, b, c, d = m, m + 1, m + 2, m + 3
        H = G.copy()
        H.remove_edge(u, v); H.remove_edge(x, y)
        H.add_edges_from([(u, a), (a, b), (b, v), (x, c), (c, d), (d, y), (a, c), (b, d)])
        return H
    return G

def is_closed_ladder(G):
    n = G.number_of_nodes()
    if n % 2: return False
    m = n // 2
    return any(nx.is_isomorphic(G, H) for H in (nx.circular_ladder_graph(m), nx.LCF_graph(n, [m], n)) if H.number_of_nodes() == n)

if __name__ == "__main__":
    rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 3)
    stats = collections.Counter(); stuck = []
    t0 = time.time()
    for trial in range(400):
        base_n = rng.choice([4, 6, 8, 10])
        G = nx.random_regular_graph(3, base_n, seed=rng.randrange(10**9)) if base_n > 4 else nx.complete_graph(4)
        for _ in range(rng.randint(1, 5)): G = square_insert(G, rng)
        G = nx.convert_node_labels_to_integers(G)
        if not nx.is_connected(G): continue
        for e in rng.sample(list(G.edges()), 2):
            r = R.classify2(G, e)
            key = r if isinstance(r, str) else r[0]
            stats[key] += 1
            if key == "STUCK" and not is_closed_ladder(G):
                stuck.append((nx.to_graph6_bytes(G, header=False).strip().decode(), e))
        if trial % 100 == 99: print(trial + 1, dict(stats), f"{time.time()-t0:.0f}s", flush=True)
    print("ALL", dict(stats)); print("non-ladder stuck:", len(stuck))
    for s in stuck[:10]: print("  ", s)
