"""theta6 frame: worst-case factor when every configuration with |L| >= 2 may have a bad child with excess factor alpha
(bad child phi <= alpha^-1 instead of the B* bound alpha^-2).  F_worst = F_{|L|=0} + alpha * F_{|L|>=2}."""
import itertools, networkx as nx
from local_check import local_girth_ok
ALPHA = 2 ** (1 / 3)
def factor_split(S, stub_to, A):
    V = list(S.nodes()); E = list(S.edges()); f0 = 0.0; f2 = 0.0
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
                t = ALPHA ** (S.number_of_edges() - 2.5 * len(V) - 1.5 * len(L) + eps)
                if len(L) == 0: f0 += t
                else: f2 += t
    return f0, f2
T = nx.cycle_graph(6); T.add_edges_from([(0, "p0"), (3, "p3"), ("p0", "p3")])
stubT = {1: ["q1"], 2: ["q2"], 4: ["q4"], 5: ["q5"], "p0": ["x0"], "p3": ["x3"]}
cand = [frozenset(p) for p in [("q1","q4"), ("q2","q5"), ("q1","x3"), ("q2","x0"), ("q4","x0"), ("q5","x3")]]
res = []
for r in range(len(cand) + 1):
    for A in itertools.combinations(cand, r):
        A = set(A)
        if not local_girth_ok(T, stubT, A, 6): continue
        deg = {}
        for e in A:
            for x in e: deg[x] = deg.get(x, 0) + 1
        if any(d > 2 for d in deg.values()): continue
        f0, f2 = factor_split(T, stubT, A)
        res.append((f0 + f2, f0 + ALPHA * f2, len(A), sorted(tuple(sorted(e)) for e in A)))
res.sort(key=lambda t: -t[1])
print("patterns:", len(res))
for f, fw, k, A in res[:6]: print(f"  plain {f:.4f}  worst-case-with-excess {fw:.4f}  |A|={k} {A}")
print("max worst-case over non-Heawood patterns:", max(fw for f, fw, k, A in res if k < 6))
