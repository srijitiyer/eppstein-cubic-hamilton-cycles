"""Exact expansion factors with outside adjacencies.
A local structure S (subgraph of a cubic graph) has boundary stubs to distinct outside vertices; some pairs of outside
vertices may be adjacent (set A).  For a configuration (mu, L) the child G - S - W (W = outside ends of L's stubs) has
k(child) - n = e(S) - 2.5|S| - 1.5|L| + e_A(W).  With the Theorem B* bound the configuration contributes
alpha^{that} (times multiplicities); F(S, A) = sum over configurations with (S, E(S) - mu) acyclic."""
import itertools, networkx as nx
ALPHA = 2 ** (1 / 3)
def factor(S, stub_to, A):
    """S: graph on inside vertices; stub_to: dict inside vertex -> list of outside vertex names; A: set of frozenset pairs"""
    V = list(S.nodes()); E = list(S.edges()); tot = 0.0
    for r in range(len(V) // 2 + 1):
        for mu in itertools.combinations(E, r):
            cov = [x for e in mu for x in e]
            if len(set(cov)) < len(cov): continue
            L = [v for v in V if v not in cov]
            if any(not stub_to.get(v) for v in L): continue
            R = nx.Graph(); R.add_nodes_from(V); R.add_edges_from(e for e in E if e not in mu)
            if nx.cycle_basis(R): continue
            for choice in itertools.product(*[stub_to[v] for v in L]):
                if len(set(choice)) < len(choice): continue
                eps = sum(1 for a, b in itertools.combinations(choice, 2) if frozenset((a, b)) in A)
                tot += ALPHA ** (S.number_of_edges() - 2.5 * len(V) - 1.5 * len(L) + eps)
    return tot
def local_girth_ok(S, stub_to, A, g):
    G = S.copy()
    for v, outs in stub_to.items():
        for o in outs: G.add_edge(v, o)
    for e in A: G.add_edge(*tuple(e))
    try: return min(len(c) for c in nx.minimum_cycle_basis(G)) >= g and nx.girth(G) >= g
    except Exception: return nx.girth(G) >= g
# --- hexagon with no port adjacency (the only possible ones, opposite ports, are excluded) ---
C6 = nx.cycle_graph(6); stub6 = {i: [f"p{i}"] for i in range(6)}
print("C6, no adjacency:", round(factor(C6, stub6, set()), 6))
# --- theta: hexagon v0..v5 plus p0 ~ p3 ---
T = nx.cycle_graph(6); T.add_edges_from([(0, "p0"), (3, "p3"), ("p0", "p3")])
stubT = {1: ["q1"], 2: ["q2"], 4: ["q4"], 5: ["q5"], "p0": ["x0"], "p3": ["x3"]}
cand = [frozenset(p) for p in [("q1","q4"), ("q2","q5"), ("q1","x3"), ("q2","x0"), ("q4","x0"), ("q5","x3")]]
worst = (0, None); bad = []
for r in range(len(cand) + 1):
    for A in itertools.combinations(cand, r):
        A = set(A)
        if not local_girth_ok(T, stubT, A, 6): continue
        deg = {}
        for e in A:
            for x in e: deg[x] = deg.get(x, 0) + 1
        if any(d > 2 for d in deg.values()): continue
        f = factor(T, stubT, A)
        if f > worst[0]: worst = (f, sorted(tuple(sorted(e)) for e in A))
        if f > 1 + 1e-12: bad.append((round(f, 4), sorted(tuple(sorted(e)) for e in A)))
print("theta: worst factor over all outside-adjacency patterns:", round(worst[0], 4), worst[1])
print("theta patterns with factor > 1:", bad)
# --- pentagon with no port adjacency, and the girth-5 theta (two pentagons sharing a 2-path) for reference ---
C5 = nx.cycle_graph(5); stub5 = {i: [f"p{i}"] for i in range(5)}
print("C5, no adjacency:", round(factor(C5, stub5, set()), 6))
