"""Expansion factor of a local structure S in a cubic graph (generic outside: distinct, pairwise non-adjacent outside
endpoints).  F(S) = sum over perfect-matching configurations (mu inside S, L = S-vertices matched across the boundary)
with (S, E(S) - mu) acyclic [otherwise G - M has a short cycle component, so M is not the complement of a Hamilton cycle]
of alpha^{e(S) - 2.5|S| - 1.5|L|} * prod_{s in L} b(s), where b(s) = number of boundary stubs at s.
With the Theorem B* child bound pm <= alpha^{-2} alpha^{k}, we get h(G) <= F(S) * 2^{(n-2)/3}."""
import itertools, networkx as nx
ALPHA = 2 ** (1 / 3)
def factor(S):
    V = list(S.nodes()); b = {v: 3 - S.degree(v) for v in V}; E = list(S.edges()); tot = 0.0; terms = {}
    for r in range(len(V) // 2 + 1):
        for mu in itertools.combinations(E, r):
            cov = [x for e in mu for x in e]
            if len(set(cov)) < len(cov): continue
            L = [v for v in V if v not in cov]
            if any(b[v] == 0 for v in L): continue
            R = nx.Graph(); R.add_nodes_from(V); R.add_edges_from(e for e in E if e not in mu)
            if nx.cycle_basis(R): continue
            mult = 1
            for v in L: mult *= b[v]
            ex = S.number_of_edges() - 2.5 * len(V) - 1.5 * len(L)
            tot += mult * ALPHA ** ex; terms[len(L)] = terms.get(len(L), 0) + mult
    return tot, terms
def show(name, S):
    f, t = factor(S); print(f"{name}: |S|={S.number_of_nodes()} e(S)={S.number_of_edges()} factor={f:.4f}  configs by |L|: {dict(sorted(t.items()))}")
show("C5", nx.cycle_graph(5))
show("C6", nx.cycle_graph(6))
show("C7", nx.cycle_graph(7))
show("C8", nx.cycle_graph(8))
T = nx.cycle_graph(6); T.add_edges_from([(0, "p0"), (3, "p3"), ("p0", "p3")]); show("theta C6 + p0~p3 (two hexagons sharing a 3-path)", T)
H2 = nx.cycle_graph(6); H2.add_edges_from([(0, "a"), ("a", "b"), ("b", "c"), ("c", "d"), ("d", 1)]); show("two hexagons sharing an edge", H2)
P2 = nx.cycle_graph(5); P2.add_edges_from([(0, "a"), ("a", "b"), ("b", "c"), ("c", 1)]); show("two pentagons sharing an edge", P2)
star = nx.Graph([(0, 1), (0, 2), (0, 3)]); show("vertex star K1,3", star)
edge = nx.Graph([(0, 1)]); show("edge", edge)
