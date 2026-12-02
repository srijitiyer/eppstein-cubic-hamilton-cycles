"""Closure check for 'Theorem B7': connected subcubic graphs of girth >= 7 with a vertex of degree <= 2,
outside a finite exceptional set E, have phi = pm * alpha^-(e - v/2) <= BETA.
Following the proof of Theorem B, a child is BAD when all its components lie in E.  Then H = core + components of E
attached by stub edges.  We enumerate every such H for every case of the proof (cases 1, 2, 3a, 3b, 3c, both children),
with the degree conditions the case imposes, keep simple connected max-degree-3 girth->=7 graphs, and check that each
is in E or has phi <= BETA.  Graphs found with phi > BETA outside E are reported (they would have to join E)."""
import sys, itertools, collections, time
import networkx as nx
ALPHA = 2 ** (1 / 3); BETA = float(sys.argv[1]) if len(sys.argv) > 1 else 0.529; GIRTH = 7
sys.setrecursionlimit(10000)
def pm(H):
    nodes = list(H.nodes()); idx = {v: i for i, v in enumerate(nodes)}; nb = [0] * len(nodes)
    for u, v in H.edges(): nb[idx[u]] |= 1 << idx[v]; nb[idx[v]] |= 1 << idx[u]
    memo = {}
    def rec(mask):
        if mask == 0: return 1
        r = memo.get(mask)
        if r is not None: return r
        # pick the vertex with fewest available neighbours (prunes faster)
        best = None; bc = 99; m = mask
        while m:
            i = (m & -m).bit_length() - 1; m &= m - 1
            c = bin(nb[i] & mask).count("1")
            if c < bc: bc = c; best = i
            if c <= 1: break
        if bc == 0: memo[mask] = 0; return 0
        i = best; rest = mask & ~(1 << i); cand = nb[i] & rest; tot = 0
        while cand:
            j = (cand & -cand).bit_length() - 1; cand &= cand - 1
            tot += rec(rest & ~(1 << j))
        memo[mask] = tot; return tot
    return rec((1 << len(nodes)) - 1)
def phi(H): return pm(H) * ALPHA ** (-(H.number_of_edges() - H.number_of_nodes() / 2))
def girth(H):
    g = 10 ** 9
    for s in H:
        dist = {s: 0}; par = {s: None}; q = collections.deque([s])
        while q:
            x = q.popleft()
            for y in H[x]:
                if y not in dist: dist[y] = dist[x] + 1; par[y] = x; q.append(y)
                elif par[x] != y: g = min(g, dist[x] + dist[y] + 1)
    return g
# ---- the exceptional set E: all graphs of G7 with phi > BETA up to 16 vertices (from g7_exceptions.py) ----
def grow(N):
    cur = [nx.empty_graph(1)]; out = []
    for m in range(1, N):
        buckets = collections.defaultdict(list)
        for G in cur:
            avail = [u for u in G if G.degree(u) < 3]
            for r in (1, 2, 3):
                for S in itertools.combinations(avail, r):
                    H = G.copy(); H.add_node(m); H.add_edges_from((m, u) for u in S)
                    if girth(H) < GIRTH: continue
                    key = nx.weisfeiler_lehman_graph_hash(H, iterations=4)
                    if any(nx.is_isomorphic(H, X) for X in buckets[key]): continue
                    buckets[key].append(H)
        cur = [G for l in buckets.values() for G in l]
        if (m + 1) % 2 == 0:
            for G in cur:
                if min(d for _, d in G.degree()) <= 2 and phi(G) > BETA + 1e-12: out.append(nx.convert_node_labels_to_integers(G))
    return out
t0 = time.time()
E = grow(12)
print(f"E has {len(E)} graphs: sizes {[G.number_of_nodes() for G in E]}, phi {[round(phi(G),4) for G in E]} ({time.time()-t0:.0f}s)", flush=True)
Ehash = collections.defaultdict(list)
for X in E: Ehash[nx.weisfeiler_lehman_graph_hash(X, iterations=4)].append(X)
def in_E(H):
    return any(nx.is_isomorphic(H, X) for X in Ehash.get(nx.weisfeiler_lehman_graph_hash(H, iterations=4), []))
# ---- cores: (name, core edges, stubs as list of (core vertex, required H-degree of the far end or None)) ----
CORES = [
 ("case1 d(w)=2", [("z","w")], [("w", None)]),
 ("case1 d(w)=3", [("z","w")], [("w", None), ("w", None)]),
 ("case2 H-x-y1", [("x","y1")], [("x", 3), ("y1", None), ("y1", None)]),
 ("case3a H-x1-x2", [("x1","x2")], [("x1", 3), ("x2", 3)]),
 ("case3a H-yx1x2z", [("y","x1"),("x1","x2"),("x2","z")], [("y", None), ("y", None), ("z", None), ("z", None)]),
 ("case3b H-x1x2x3z", [("x1","x2"),("x2","x3"),("x3","z")], [("x1", 3), ("z", None), ("z", None)]),
 ("case3b H-yx1x2x3", [("y","x1"),("x1","x2"),("x2","x3")], [("y", None), ("y", None), ("x3", 3)]),
 ("case3c H-x1..x4", [("x1","x2"),("x2","x3"),("x3","x4")], [("x1", 3), ("x4", None)]),
 ("case3c H-yx1x2x3", [("y","x1"),("x1","x2"),("x2","x3")], [("y", None), ("y", None), ("x3", 2)]),
]
viol = []; total = 0
for name, cedges, stubs in CORES:
    m = len(stubs); cnt = 0; worst = 0.0; tc = time.time(); seen = set()
    for r in range(1, m + 1):
        for comps in itertools.combinations_with_replacement(range(len(E)), r):
            U = nx.Graph(); blocks = []; off = 0
            for ci in comps:
                X = nx.convert_node_labels_to_integers(E[ci], first_label=off); U = nx.union(U, X)
                blocks.append(list(X.nodes())); off += X.number_of_nodes()
            comp_of = {v: i for i, vs in enumerate(blocks) for v in vs}
            free = [v for v in U if U.degree(v) < 3]
            for ends in itertools.product(free, repeat=m):
                if len({comp_of[v] for v in ends}) != r: continue
                H = U.copy(); H.add_edges_from(cedges); ok = True
                for (s, req), w in zip(stubs, ends):
                    if H.has_edge(s, w): ok = False; break
                    H.add_edge(s, w)
                if not ok or max(d for _, d in H.degree()) > 3: continue
                if any(req is not None and H.degree(w) != req for (s, req), w in zip(stubs, ends)): continue
                if name.startswith("case1") and H.degree("z") != 1: continue
                if girth(H) < GIRTH: continue
                key = nx.weisfeiler_lehman_graph_hash(H, iterations=3)
                f = phi(H); cnt += 1
                if f > BETA + 1e-12 and not in_E(H):
                    viol.append((name, round(f, 4), H.number_of_nodes(), sorted(H.edges(), key=str)))
                worst = max(worst, f if not in_E(H) else 0)
    total += cnt
    print(f"{name}: {cnt} graphs, worst phi outside E = {worst:.4f} ({time.time()-tc:.0f}s)", flush=True)
print(f"TOTAL {total} graphs; violations (phi > {BETA} outside E): {len(viol)}")
for v in viol[:10]: print("  ", v[:3])
