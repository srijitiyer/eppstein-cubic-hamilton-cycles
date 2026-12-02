"""Finite families for the proof of (B*):  every connected graph H of girth >= 5, max degree <= 3, min degree <= 2,
H not in {K2, C6, J},  has  f(H) = alpha^{-(e - v/2)} pm(H) <= alpha^{-1}.

The induction fails only when, in the chosen expansion, some child graph has ALL its components in {K2, C6, J}.
Each such H consists of a small removed core R plus at most (#stubs) exceptional components, joined by the stub edges.
We enumerate every such H (all assignments of stub ends to component vertices, all component multisets), keep those with
girth >= 5, max degree <= 3, connected, and check f(H) <= alpha^{-1} (or H itself exceptional)."""
import sys, itertools, collections
sys.path.insert(0, "runs")
import networkx as nx
from pm_residual import pm_count
ALPHA = 2 ** (1 / 3)

def K2(): return nx.path_graph(2)
def C6(): return nx.cycle_graph(6)
def J():
    G = nx.Graph()
    for i in range(3): G.add_edges_from([("a", f"x{i}"), (f"x{i}", f"y{i}"), (f"y{i}", "b")])
    return nx.convert_node_labels_to_integers(G)
EXC = {"K2": K2(), "C6": C6(), "J": J()}

def girth_ge5(H):
    for a in H:
        nb = list(H[a])
        for b, c in itertools.combinations(nb, 2):
            if H.has_edge(b, c): return False
            if (set(H[b]) & set(H[c])) - {a}: return False
    return True

def is_exceptional(H):
    return any(H.number_of_nodes() == X.number_of_nodes() and nx.is_isomorphic(H, X) for X in EXC.values())

def fval(H):
    H = nx.convert_node_labels_to_integers(H)
    return pm_count(H) * ALPHA ** (-(H.number_of_edges() - H.number_of_nodes() / 2))

def enumerate_family(core_nodes, core_edges, stubs, name):
    """stubs: list of (core_vertex, required_component_degree or None).  Each stub becomes an edge from core_vertex to a
    vertex of some exceptional component; every component gets >= 1 stub."""
    m = len(stubs)
    worst = (0.0, None); count = 0; bad = []
    seen = set()
    for r in range(1, m + 1):
        for comps in itertools.combinations_with_replacement(sorted(EXC), r):
            # disjoint union of components with offset labels
            U = nx.Graph(); offs = []
            off = 0
            for cname in comps:
                X = nx.convert_node_labels_to_integers(EXC[cname], first_label=off)
                U = nx.union(U, X); offs.append(list(X.nodes())); off += X.number_of_nodes()
            compverts = [v for vs in offs for v in vs]
            comp_of = {v: i for i, vs in enumerate(offs) for v in vs}
            for ends in itertools.product(compverts, repeat=m):
                if set(comp_of[v] for v in ends) != set(range(r)): continue       # every component used
                H = U.copy()
                H.add_nodes_from(core_nodes); H.add_edges_from(core_edges)
                ok = True
                for (cv, reqdeg), w in zip(stubs, ends):
                    if H.has_edge(cv, w): ok = False; break
                    H.add_edge(cv, w)
                if not ok: continue
                if max(d for _, d in H.degree()) > 3: continue
                if any(req is not None and U.degree(w) != req for (cv, req), w in zip(stubs, ends)): continue
                if not nx.is_connected(H) or not girth_ge5(H): continue
                key = nx.weisfeiler_lehman_graph_hash(H, iterations=4)
                if key in seen: continue
                seen.add(key)
                count += 1
                if H.number_of_nodes() % 2: continue
                f = fval(H)
                if f > worst[0]: worst = (f, comps)
                if f > ALPHA ** -1 + 1e-9 and not is_exceptional(H):
                    bad.append((round(f, 4), comps, H.number_of_nodes()))
    print(f"{name}: {count} graphs (up to WL-hash), max f = {worst[0]:.4f} ({worst[1]}), violations: {bad[:5]} (total {len(bad)})", flush=True)
    return bad

if __name__ == "__main__":
    allbad = []
    # Case 3: x (deg 2) ~ y1 (deg 3), x ~ y2 in a component with H-degree 3; y1 ~ a, b in components
    allbad += enumerate_family(["x", "y1"], [("x", "y1")], [("x", 2), ("y1", None), ("y1", None)], "C3  (child H - x - y1 all exceptional)")
    # Case 4a, child H - x1 - x2: path y - x1 - x2 - z with y, z of degree 3 (degree 2 in their components)
    allbad += enumerate_family(["x1", "x2"], [("x1", "x2")], [("x1", 2), ("x2", 2)], "C4a-1 (child H - x1 - x2)")
    # Case 4a, child H - {x1,x2,y,z}: y, z each with two stubs
    allbad += enumerate_family(["y", "x1", "x2", "z"], [("y", "x1"), ("x1", "x2"), ("x2", "z")],
                               [("y", None), ("y", None), ("z", None), ("z", None)], "C4a-2 (child H - x1 - x2 - y - z)")
    # Case 4b (t >= 4), child A = H - {x1..x4}: x1 ~ y (deg 3 -> comp deg 2), x4 ~ w (deg 2 if t>=5 -> comp deg 1; deg 3 if t=4)
    for req in (1, 2):
        allbad += enumerate_family(["x1", "x2", "x3", "x4"], [("x1", "x2"), ("x2", "x3"), ("x3", "x4")],
                                   [("x1", 2), ("x4", req)], f"C4b-A (child H - x1..x4), far end comp-degree {req}")
    # Case 4b, child B' = H - {y, x1, x2, x3}: y two stubs, x3 ~ x4 (deg 2 in H -> comp deg 1)
    allbad += enumerate_family(["y", "x1", "x2", "x3"], [("y", "x1"), ("x1", "x2"), ("x2", "x3")],
                               [("y", None), ("y", None), ("x3", 1)], "C4b-B (child H - y - x1 - x2 - x3)")
    print("TOTAL violations:", len(allbad))
