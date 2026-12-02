import random, pickle, collections, itertools
import networkx as nx
from g7_families_lib import pm, girth
E = pickle.load(open("Estar_g5.pkl", "rb"))
Eh = collections.defaultdict(list)
for X in E: Eh[nx.weisfeiler_lehman_graph_hash(X, iterations=4)].append(X)
def inE(K): return any(nx.is_isomorphic(K, X) for X in Eh.get(nx.weisfeiler_lehman_graph_hash(K, iterations=4), []))
def exc(K):
    p = pm(K); e = K.number_of_edges(); v = K.number_of_nodes(); k = e - v // 2
    return v % 2 == 0 and 4 * p ** 3 > 2 ** k
rng = random.Random(7); tested = 0; viol = 0; maxratio = 0.0
for trial in range(400):
    n = rng.choice([16, 18, 20, 22, 24, 26, 28])
    while True:
        G = nx.random_regular_graph(3, n, seed=rng.randrange(10**9))
        if nx.is_connected(G) and girth(G) >= 5: break
    for rem in range(1, 5):
        S = rng.sample(list(G.nodes()), rem)
        H = G.copy(); H.remove_nodes_from(S)
        for c in nx.connected_components(H):
            K = nx.convert_node_labels_to_integers(H.subgraph(c).copy())
            if K.number_of_nodes() < 2 or min(d for _, d in K.degree()) > 2: continue
            tested += 1
            if exc(K) and not inE(K): viol += 1; print("VIOLATION", K.number_of_nodes(), sorted(K.edges()))
            p = pm(K); k = K.number_of_edges() - K.number_of_nodes() / 2
            if not inE(K): maxratio = max(maxratio, p * 2 ** (-k / 3) / 2 ** (-2 / 3))
print(f"random components tested: {tested}; violations of Theorem B*: {viol}; max phi/alpha^-2 outside E*: {maxratio:.4f}")
