"""Residual class test: for cubic G in which G - e has no 4-cycle, compare pm(G-e) and h(G,e) with 2^floor(n/3).
Graphs: named girth-5/6 graphs, random cubic graphs of girth >= 5, and graphs whose 4-cycles all pass through one edge."""
import sys, random, collections, time
sys.path.insert(0, "runs")
import networkx as nx
import proof_rules as P

def pm_count(G):
    """number of perfect matchings (simple graph), by recursion on the lowest-degree vertex with memo on frozensets"""
    adj = {v: set(G[v]) for v in G}
    memo = {}
    def rec(S):
        if not S: return 1
        if S in memo: return memo[S]
        v = min(S, key=lambda x: (len(adj[x] & S), x))
        tot = 0
        for w in adj[v] & S:
            tot += rec(S - {v, w})
        memo[S] = tot
        return tot
    return rec(frozenset(G.nodes()))

def has_c4(H):
    for a in H:
        for b, d in __import__("itertools").combinations(list(H[a]), 2):
            if (set(H[b]) & set(H[d])) - {a}: return True
    return False

if __name__ == "__main__":
    rng = random.Random(3)
    graphs = {"heawood": nx.heawood_graph(), "pappus": nx.pappus_graph(), "desargues": nx.desargues_graph(),
              "moebius_kantor": nx.LCF_graph(16, [5, -5], 8), "dodecahedron": nx.dodecahedral_graph(),
              "petersen": nx.petersen_graph(), "GP(7,2)": nx.generalized_petersen_graph(7, 2) if hasattr(nx, "generalized_petersen_graph") else None,
              "mcgee": nx.LCF_graph(24, [12, 7, -7], 8), "nauru": nx.LCF_graph(24, [5, -9, 7, -7, 9, -5], 4), "F26A": nx.LCF_graph(26, [-7, 7], 13)}
    for n in (14, 20, 26):
        c = 0
        while c < 15:
            G = nx.random_regular_graph(3, n, seed=rng.randrange(10**9))
            if nx.is_connected(G) and nx.girth(G) >= 5: graphs[f"rand{n}_{c}"] = G; c += 1
    best = []
    for name, G in graphs.items():
        if G is None: continue
        G = nx.convert_node_labels_to_integers(nx.Graph(G))
        n = G.number_of_nodes()
        worst = (0, 0, 0)
        for e in list(G.edges())[:8]:
            H = G.copy(); H.remove_edge(*e)
            if has_c4(H): continue
            pm = pm_count(H)
            h = P.h_pinned(nx.MultiGraph(G), (e[0], e[1], 0)) if n <= 26 else -1
            r = pm / 2 ** (n // 3)
            if r > worst[0]: worst = (r, pm, h)
        best.append((worst[0], name, n, worst[1], worst[2], 2 ** (n // 3)))
    best.sort(reverse=True)
    for b in best[:14]: print(f"  {b[1]:14s} n={b[2]:2d} pm(G-e)={b[3]:5d} h(G,e)={b[4]:4d} 2^floor(n/3)={b[5]:5d} ratio pm/bound={b[0]:.3f}")
