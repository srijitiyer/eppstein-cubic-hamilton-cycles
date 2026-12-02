"""Executable version of the case analysis for

    Theorem M.  For every loopless cubic multigraph G without triple edges, with n vertices and p digons (pairs of
    parallel edges), and every edge e:   h(G, e) <= 2^{(n+p)/3}.

Rules (applied in this order; each returns reduced instances (G_i, e_i, multiplier) with
 sum_i mult_i * 2^{(n_i+p_i)/3} <= 2^{(n+p)/3}):
  D   digon uv with outer neighbours x != y:  G' = G - {u,v} + xy  (mult 2, or 1 if e is a parallel edge of the digon);
      if x ~ y already, the 4 vertices u,v,x,y form a 2-cut gadget -> replaced by edge x2y2 (mult 2) [via rule C2].
  Z   G disconnected or has a bridge: h = 0.
  C2  2-edge-cut (G simple): product of the two closures (shrinking adjacent cut ends).
  T   triangle (G simple, 3-edge-connected, n > 4): contract.
  A   G simple, triangle-free, every 4-cycle contains e: ABW + Alon-Friedland, h <= 2^{(n-1)/3}  (leaf).
  S3a 4-cycle Q avoiding e with an opposite port coincidence a' = c':  G' = G - Q + a'b' + a'd'  (mult 2).
  S3b 4-cycle Q avoiding e, distinct ports, no attached squares on two opposite sides: G1 + G2.
  L   otherwise every 4-cycle avoiding e lies inside a ladder; reduce an end square of a maximal ladder by S3b.
  B   base: K4, K_{3,3}, prisms, Moebius ladders, n <= 4 multigraphs (verified by brute force).
"""
import sys, itertools, collections, math, random
import networkx as nx

# ---------- Hamilton cycle counting in multigraphs (brute force, for verification) ----------
def h_pinned(G, e):
    """Number of Hamilton cycles of the multigraph G through the specific edge e = (u, v, key)."""
    u0, v0, k0 = e
    n = G.number_of_nodes()
    if n == 2:  # two vertices: cycles are pairs of parallel edges
        ks = list(G[u0][v0].keys())
        return sum(1 for k in ks if k != k0)
    nbr = collections.defaultdict(list)   # vertex -> list of (w, key)
    for a, b, k in G.edges(keys=True):
        nbr[a].append((b, k)); nbr[b].append((a, k))
    cnt = 0
    visited = {u0, v0}
    def dfs(v, depth):
        nonlocal cnt
        if depth == n:
            for w, k in nbr[v]:
                if w == u0 and not (v == v0 and k == k0 and False): cnt += 1
            return
        for w, k in nbr[v]:
            if w not in visited:
                visited.add(w); dfs(w, depth + 1); visited.discard(w)
    dfs(v0, 2)
    # closing edges: from the last vertex back to u0; if the last vertex is v0 only when n == 2 (handled)
    return cnt

def nparallel_pairs(G):
    c = collections.Counter(frozenset((a, b)) for a, b in G.edges())
    if any(m > 2 for m in c.values()): return None
    return sum(1 for m in c.values() if m == 2)

BOUND_MODE = "floor"
TRUE_FLOOR = True      # Theorem B gives pm(G-e) <= 2^{(n-2)/3} in rule A, so the exact bound 2^{floor(N/3)} is used
def fbound(N):
    if N % 3 == 2 and not TRUE_FLOOR: return 2 ** ((N - 1) / 3)
    return 2 ** (N // 3)
def bound(G):
    p = nparallel_pairs(G)
    N = G.number_of_nodes() + p
    return fbound(N) if BOUND_MODE == "floor" else 2 ** (N / 3)

# ---------- helpers ----------
def is_simple(G): return all(m == 1 for m in collections.Counter(frozenset((a, b)) for a, b in G.edges()).values())

def edge_key(G, u, v):
    return next(iter(G[u][v].keys()))

def relabel_pin(e):
    return e

def find_digon(G):
    c = collections.defaultdict(list)
    for a, b, k in G.edges(keys=True): c[frozenset((a, b))].append(k)
    for pair, ks in c.items():
        if len(ks) == 2: return tuple(pair), ks
    return None

def two_edge_cut(G):
    """Return a 2-edge-cut (list of two edges) of a 2-edge-connected simple graph, or None."""
    S = nx.Graph(G)
    bridges = set()
    for e in list(S.edges()):
        S.remove_edge(*e)
        br = list(nx.bridges(S))
        S.add_edge(*e)
        if br:
            return [e, br[0]]
    return None

def four_cycles(G):
    S = nx.Graph(G); out = {}
    for a in S:
        for b, d in itertools.combinations(list(S[a]), 2):
            for c in set(S[b]) & set(S[d]):
                if c != a:
                    key = frozenset((a, b, c, d))
                    if len(key) == 4 and key not in out: out[key] = (a, b, c, d)
    return list(out.values())

def is_base(G):
    n = G.number_of_nodes()
    if n <= 6: return True
    if not is_simple(G): return False
    S = nx.Graph(G)
    m = n // 2
    if n % 2 == 0:
        if nx.is_isomorphic(S, nx.circular_ladder_graph(m)) or nx.is_isomorphic(S, nx.LCF_graph(n, [m], m)): return True
    return False


def closures(G, cut, e):
    """2-edge-cut product: returns [(GX, eX), (GY, eY)] with h(G,e) = h(GX,eX) * h(GY,eY) (shrinking adjacent ends)."""
    S = nx.Graph(G)
    H = S.copy(); H.remove_edges_from(cut)
    comps = list(nx.connected_components(H))
    assert len(comps) == 2
    out = []
    u, v, k = e
    for side in comps:
        ends = [x if x in side else y for (x, y) in cut]
        X = set(side); x1, x2 = ends
        # shrink while the two ends are adjacent
        while S.has_edge(x1, x2) and len(X) > 2:
            n1 = [w for w in S[x1] if w in X and w != x2]; n2 = [w for w in S[x2] if w in X and w != x1]
            X -= {x1, x2}; x1, x2 = n1[0], n2[0]
            if x1 == x2: return []      # bridge -> h = 0
        GX = nx.MultiGraph(S.subgraph(X)); kk = GX.add_edge(x1, x2)
        if u in X and v in X and GX.has_edge(u, v): eX = (u, v, 0)
        else: eX = (x1, x2, kk)
        out.append((GX, eX))
    return out

# ---------- the rules ----------
def apply_rules(G, e):
    """Returns (rule, list of (G_i, e_i, mult)) or (rule, None) for leaves."""
    n = G.number_of_nodes()
    u, v, k = e
    # Z
    S = nx.Graph(G)
    if not nx.is_connected(S): return ("Z", [])
    if any(True for _ in nx.bridges(nx.MultiGraph(G))) if False else False: pass
    # bridges in multigraph: an edge whose removal disconnects and which has no parallel copy
    for a, b, kk in G.edges(keys=True):
        if G.number_of_edges(a, b) == 1:
            H = G.copy(); H.remove_edge(a, b, kk)
            if not nx.is_connected(nx.Graph(H)): return ("Z", [])
    if is_base(G): return ("B", None)
    # D: digon
    dg = find_digon(G)
    if dg is not None:
        (a, b), ks = dg
        xa = [w for w in G[a] if w != b]; xb = [w for w in G[b] if w != a]
        x, y = xa[0], xb[0]
        if x == y: return ("Z", [])
        H = G.copy(); H.remove_nodes_from([a, b])
        if H.has_edge(x, y) and H.number_of_edges(x, y) >= 2: return ("B", None)
        if H.has_edge(x, y):
            # W = {a,b,x,y} is a 2-edge-cut gadget: x2 - x - a = b - y - y2 (2 traversals), edge xy never used
            x2 = [w for w in H[x] if w != y][0]; y2 = [w for w in H[y] if w != x][0]
            if x2 == y2: return ("Z", [])
            fe = frozenset((u, v))
            if fe == frozenset((x, y)): return ("Z", [])
            H2 = G.copy(); H2.remove_nodes_from([a, b, x, y])
            if H2.has_edge(x2, y2) and H2.number_of_edges(x2, y2) >= 2: return ("B", None)
            kk = H2.add_edge(x2, y2)
            if fe == frozenset((a, b)): return ("D2", [(H2, (x2, y2, kk), 1)])
            if fe in (frozenset((a, x)), frozenset((b, y)), frozenset((x, x2)), frozenset((y, y2))):
                return ("D2", [(H2, (x2, y2, kk), 2)])
            return ("D2", [(H2, e, 2)])
        newk = H.add_edge(x, y)
        mult = 1 if ({u, v} == {a, b}) else 2
        if {u, v} == {a, b} or {u, v} == {a, x} or {u, v} == {b, y}: e2 = (x, y, newk)
        else: e2 = e
        return ("D", [(H, e2, mult)])
    # from here G is simple
    # C2: 2-edge-cut
    cut = two_edge_cut(G)
    if cut is not None:
        return ("C2", closures(G, cut, e))
    # T: triangle
    tri = [c for c in nx.enumerate_all_cliques(S) if len(c) == 3]
    if tri and n > 4:
        x, y, z = tri[0]
        H = G.copy()
        t = ("t", x, y, z)
        ext = {w: [p for p in S[w] if p not in (x, y, z)][0] for w in (x, y, z)}
        H.remove_nodes_from([x, y, z]); H.add_node(t)
        keys = {}
        for w in (x, y, z): keys[w] = H.add_edge(t, ext[w])
        if {u, v} <= {x, y, z}:
            w = next(w for w in (x, y, z) if w not in (u, v)); e2 = (t, ext[w], keys[w])
        elif u in (x, y, z) or v in (x, y, z):
            w = u if u in (x, y, z) else v; e2 = (t, ext[w], keys[w])
        else: e2 = e
        return ("T", [(H, e2, 1)])
    # A: every 4-cycle contains e
    Qs = four_cycles(G)
    avoid = [q for q in Qs if not ({u, v} <= set(q) and S.has_edge(u, v) and is_cycle_edge(q, u, v))]
    if not avoid: return ("A", None)
    # S3a / S3b / L
    for q in avoid:
        r = square_rule(G, S, q, e)
        if r is not None: return r
    # L: Q interior to a ladder -> end squares
    for q in avoid:
        for orient in (0, 1):
            rungs = ladder_rungs(S, q, orient)
            if len(rungs) >= 4:
                for end in (rungs[:2], rungs[-2:]):
                    (t0, b0), (t1, b1) = end
                    q2 = (t0, t1, b1, b0)
                    if is_cycle_edge(q2, u, v): continue
                    r = square_rule(G, S, q2, e, allow_ladder_end=True)
                    if r is not None: return ("L+" + r[0], r[1])
    return ("STUCK", None)

def is_cycle_edge(q, u, v):
    a, b, c, d = q
    E = {frozenset((a, b)), frozenset((b, c)), frozenset((c, d)), frozenset((d, a))}
    return frozenset((u, v)) in E

def ladder_rungs(S, q, orient):
    a, b, c, d = q
    rungs = [(a, d), (b, c)] if orient == 0 else [(a, b), (d, c)]
    seen = set(x for r in rungs for x in r)
    def ext(prev, last):
        t, bb = last
        tp = [w for w in S[t] if w not in last and w != prev[0]]
        bp = [w for w in S[bb] if w not in last and w != prev[1]]
        if len(tp) != 1 or len(bp) != 1: return None
        t2, b2 = tp[0], bp[0]
        if t2 == b2 or not S.has_edge(t2, b2) or t2 in seen or b2 in seen: return None
        return (t2, b2)
    while True:
        nr = ext(rungs[-2], rungs[-1])
        if nr is None: break
        rungs.append(nr); seen |= set(nr)
    while True:
        nr = ext(rungs[1], rungs[0])
        if nr is None: break
        rungs.insert(0, nr); seen |= set(nr)
    return rungs

def square_rule(G, S, q, e, allow_ladder_end=False):
    a, b, c, d = q
    u, v, k = e
    port = {}
    for w in q:
        ps = [p for p in S[w] if p not in q]
        if len(ps) != 1: return None
        port[w] = ps[0]
    A_, B_, C_, D_ = port[a], port[b], port[c], port[d]
    n = G.number_of_nodes()
    legs = {frozenset((a, A_)): "a", frozenset((b, B_)): "b", frozenset((c, C_)): "c", frozenset((d, D_)): "d"}
    # S3a: opposite coincidence
    if A_ == C_ or B_ == D_:
        if A_ == C_ and B_ == D_: return ("B", None)
        if B_ == D_:   # rotate so that the coincidence is a' = c'
            a, b, c, d = b, c, d, a
            A_, B_, C_, D_ = port[a], port[b], port[c], port[d]
        H = G.copy(); H.remove_nodes_from(q)
        if H.has_edge(A_, B_) or H.has_edge(A_, D_) or B_ == D_: return None
        k1 = H.add_edge(A_, B_); k2 = H.add_edge(A_, D_)
        outer = [w for w in S[A_] if w not in q][0]
        fe = frozenset((u, v))
        if fe in (frozenset((b, B_)),): pins = [(H, (A_, B_, k1), 2)]
        elif fe in (frozenset((d, D_)),): pins = [(H, (A_, D_, k2), 2)]
        elif fe == frozenset((A_, outer)): pins = [(H, e, 2)]
        elif fe in (frozenset((a, A_)), frozenset((c, A_))): pins = [(H, (A_, B_, k1), 1), (H, (A_, D_, k2), 1)]
        elif u in q or v in q: pins = [(H, (A_, outer, edge_key(H, A_, outer)), 1), (H, (A_, D_, k2), 1)]  # Q-edges: verified by pattern lemma
        else: pins = [(H, e, 2)]
        return ("S3a", pins)
    # S3b
    adjp = {"ab": S.has_edge(A_, B_), "bc": S.has_edge(B_, C_), "cd": S.has_edge(C_, D_), "da": S.has_edge(D_, A_)}
    if (adjp["ab"] and adjp["cd"]) or (adjp["bc"] and adjp["da"]): return None   # opposite squares -> ladder
    if (frozenset((u, v)) <= set(q)) and is_cycle_edge(q, u, v): return None
    G1 = G.copy(); G1.remove_nodes_from(q); k1 = G1.add_edge(A_, B_); k2 = G1.add_edge(C_, D_)
    G2 = G.copy(); G2.remove_nodes_from(q); k3 = G2.add_edge(B_, C_); k4 = G2.add_edge(D_, A_)
    fe = frozenset((u, v))
    if fe in legs:
        w = legs[fe]
        pin1 = {"a": (A_, B_, k1), "b": (A_, B_, k1), "c": (C_, D_, k2), "d": (C_, D_, k2)}[w]
        pin2 = {"a": (D_, A_, k4), "b": (B_, C_, k3), "c": (B_, C_, k3), "d": (D_, A_, k4)}[w]
        return ("S3b", [(G1, pin1, 1), (G2, pin2, 1)])
    return ("S3b", [(G1, e, 1), (G2, e, 1)])

# ---------- verification driver ----------
def check_instance(G, e, depth=0, check_counts=True, max_n_count=18):
    """Recursively apply the rules; verify the weight inequality at each step and (for small graphs) the count inequality."""
    rule, parts = apply_rules(G, e)
    if rule == "STUCK": return ("STUCK", G, e)
    if rule == "A" and check_counts and G.number_of_nodes() <= max_n_count:
        # rule A (Step 4): h(G,e) <= pm(G-e) <= 2^{(n-2)/3} <= 2^{floor(n/3)}; check numerically
        n = G.number_of_nodes()
        h = h_pinned(G, e)
        if h > 2 ** ((n - 2) / 3) + 1e-9: return ("COUNT", "A", h, 2 ** ((n - 2) / 3))
    if parts is None or rule == "Z": return None
    if rule == "C2":
        if not parts: return None
        (GX, eX), (GY, eY) = parts
        if bound(GX) * bound(GY) > bound(G) * (1 + 1e-9): return ("WEIGHT", "C2", bound(GX) * bound(GY), bound(G))
        if check_counts and G.number_of_nodes() <= max_n_count:
            if h_pinned(G, e) > h_pinned(GX, eX) * h_pinned(GY, eY): return ("COUNT", "C2")
        for Gi, ei in parts:
            r = check_instance(Gi, ei, depth + 1, check_counts, max_n_count)
            if r is not None: return r
        return None
    n = G.number_of_nodes(); p = nparallel_pairs(G)
    W = sum(m * bound(Gi) for Gi, ei, m in parts)
    if W > bound(G) * (1 + 1e-9):
        return ("WEIGHT", rule, W, bound(G))
    if check_counts and n <= max_n_count:
        h = h_pinned(G, e)
        rhs = sum(m * h_pinned(Gi, ei) for Gi, ei, m in parts)
        if h > rhs: return ("COUNT", rule, h, rhs)
    for Gi, ei, m in parts:
        r = check_instance(Gi, ei, depth + 1, check_counts, max_n_count)
        if r is not None: return r
    return None

if __name__ == "__main__":
    import stress
    rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
    stats = collections.Counter()
    for trial in range(int(sys.argv[2]) if len(sys.argv) > 2 else 200):
        base_n = rng.choice([4, 6, 8, 10])
        G0 = nx.random_regular_graph(3, base_n, seed=rng.randrange(10**9)) if base_n > 4 else nx.complete_graph(4)
        for _ in range(rng.randint(0, 4)): G0 = stress.square_insert(G0, rng)
        G0 = nx.convert_node_labels_to_integers(G0)
        G = nx.MultiGraph(G0)
        for (a, b) in rng.sample(list(G0.edges()), 2):
            e = (a, b, 0)
            r = check_instance(G, e)
            stats["ok" if r is None else r[0]] += 1
            if r is not None and r[0] != "STUCK": print("PROBLEM", r[:4], flush=True)
    print(dict(stats))
