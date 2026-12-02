"""More Lemma 5b / 5c random tests: build graphs containing the 5b configuration (K_{2,3} substituted for a vertex)."""
import sys, os, random
import networkx as nx
sys.argv = sys.argv[:1]
import lemmas_random as L

def k23_insert(G, rng):
    """replace a vertex w (nbrs p,q,r) by K_{2,3} with parts {a,c},{b,d,a'}: b-p, d-q, a'-r"""
    w = rng.choice(list(G.nodes())); p, q, r = list(G[w])
    m = max(G.nodes()) + 1; a, b, c, d, A = m, m + 1, m + 2, m + 3, m + 4
    H = G.copy(); H.remove_node(w)
    H.add_edges_from([(a, b), (a, d), (a, A), (c, b), (c, d), (c, A), (b, p), (d, q), (A, r)])
    return H

for seed in range(int(os.environ.get("NSEEDS", "20"))):
    rng = random.Random(1000 + seed)
    for t in range(30):
        n0 = rng.choice([6, 8, 10, 12])
        G = nx.random_regular_graph(3, n0, seed=rng.randrange(10 ** 9))
        for _ in range(rng.randint(1, 2)):
            G = k23_insert(G, rng) if rng.random() < 0.6 else L.square_insert(G, rng)
        G = nx.convert_node_labels_to_integers(G)
        if not nx.is_connected(G) or G.number_of_nodes() > 22: continue
        if nx.edge_connectivity(G) >= 3: L.test_square(G)
print(dict(L.stats)); print("failures:", len(L.fails))
