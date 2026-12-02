"""Theorem B, finite families (superset version).

In the proof of Theorem B a child X = H - S is BAD when every component of X is K2, C6 or J.  Then H consists of the
core S (whose internal edges are forced) plus <= (#edges leaving S) exceptional components, joined by the edges leaving
S ("stubs").  Here we enumerate, for every case of the proof, ALL graphs obtained from the core by attaching any multiset
of components from {K2, C6, J} via the prescribed number of stubs per core vertex, with no restriction on where the
stubs land (a superset of the configurations the proof needs).  We keep simple, connected graphs of max degree <= 3 and
girth >= 5 and check phi(H) <= alpha^{-1} unless H itself is K2, C6 or J.  No isomorphism reduction is used.

phi(H) is computed by two independent perfect-matching counters, which must agree."""
import sys, itertools, collections, time
sys.path.insert(0, "runs")
import networkx as nx
from pm_residual import pm_count
ALPHA = 2 ** (1 / 3)

def J():
    G = nx.Graph()
    for i in range(3): G.add_edges_from([("a", f"x{i}"), (f"x{i}", f"y{i}"), (f"y{i}", "b")])
    return nx.convert_node_labels_to_integers(G)
EXC = {"K2": nx.path_graph(2), "C6": nx.cycle_graph(6), "J": J()}

def girth_ge5(H):
    for a in H:
        for b, c in itertools.combinations(list(H[a]), 2):
            if H.has_edge(b, c): return False
            if (set(H[b]) & set(H[c])) - {a}: return False
    return True

def is_exceptional(H):
    return any(H.number_of_nodes() == X.number_of_nodes() and H.number_of_edges() == X.number_of_edges()
               and nx.is_isomorphic(H, X) for X in EXC.values())

def pm_count2(H):
    """independent counter: match the smallest remaining vertex in all possible ways (plain recursion + memo on bitmask)"""
    nodes = sorted(H.nodes()); idx = {v: i for i, v in enumerate(nodes)}
    nb = [0] * len(nodes)
    for u, v in H.edges(): nb[idx[u]] |= 1 << idx[v]; nb[idx[v]] |= 1 << idx[u]
    memo = {}
    def rec(mask):
        if mask == 0: return 1
        if mask in memo: return memo[mask]
        i = (mask & -mask).bit_length() - 1
        rest = mask & ~(1 << i)
        cand = nb[i] & rest; tot = 0
        while cand:
            j = (cand & -cand).bit_length() - 1; cand &= cand - 1
            tot += rec(rest & ~(1 << j))
        memo[mask] = tot; return tot
    return rec((1 << len(nodes)) - 1)

def phi(H, check=True):
    Hi = nx.convert_node_labels_to_integers(H)
    a = pm_count(Hi)
    if check:
        b = pm_count2(Hi)
        assert a == b, ("pm counters disagree", a, b)
    return a * ALPHA ** (-(Hi.number_of_edges() - Hi.number_of_nodes() / 2)), a

def enumerate_family(name, core_edges, stubs_per_core):
    core = sorted({v for e in core_edges for v in e} | set(stubs_per_core))
    stub_src = [c for c, k in stubs_per_core.items() for _ in range(k)]
    m = len(stub_src)
    count = 0; worst = (0.0, None); bad = []; t0 = time.time()
    for r in range(1, m + 1):
        for comps in itertools.combinations_with_replacement(sorted(EXC), r):
            U = nx.Graph(); offs = []; off = 0
            for cname in comps:
                X = nx.convert_node_labels_to_integers(EXC[cname], first_label=off)
                U = nx.union(U, X); offs.append(list(X.nodes())); off += X.number_of_nodes()
            comp_of = {v: i for i, vs in enumerate(offs) for v in vs}
            verts = list(U.nodes())
            for ends in itertools.product(verts, repeat=m):
                if len({comp_of[v] for v in ends}) != r: continue
                H = U.copy(); H.add_nodes_from(core); H.add_edges_from(core_edges)
                ok = True
                for s, w in zip(stub_src, ends):
                    if H.has_edge(s, w): ok = False; break
                    H.add_edge(s, w)
                if not ok or max(d for _, d in H.degree()) > 3: continue
                if not nx.is_connected(H) or not girth_ge5(H): continue
                count += 1
                if H.number_of_nodes() % 2: continue
                f, pm = phi(H, check=True)
                if f > worst[0]: worst = (f, comps)
                if f > ALPHA ** -1 + 1e-9 and not is_exceptional(H):
                    bad.append((round(f, 4), comps, H.number_of_nodes(), sorted(H.edges())))
    print(f"{name}: {count} graphs (no reduction), max phi = {worst[0]:.4f} at {worst[1]}, "
          f"violations {len(bad)}  ({time.time()-t0:.0f}s)", flush=True)
    for b in bad[:3]: print("   VIOLATION", b)
    return bad

if __name__ == "__main__":
    tot = []
    tot += enumerate_family("F3   core {x,y1}: x deg 2, y1 deg 3", [("x", "y1")], {"x": 1, "y1": 2})
    tot += enumerate_family("F4a1 core {x1,x2}", [("x1", "x2")], {"x1": 1, "x2": 1})
    tot += enumerate_family("F4c-A core {x1..x4}", [("x1", "x2"), ("x2", "x3"), ("x3", "x4")], {"x1": 1, "x4": 1})
    tot += enumerate_family("F4c-B core {y,x1,x2,x3}", [("y", "x1"), ("x1", "x2"), ("x2", "x3")], {"y": 2, "x3": 1})
    tot += enumerate_family("F4a2 core {y,x1,x2,z}", [("y", "x1"), ("x1", "x2"), ("x2", "z")], {"y": 2, "z": 2})
    print("TOTAL violations:", len(tot))
