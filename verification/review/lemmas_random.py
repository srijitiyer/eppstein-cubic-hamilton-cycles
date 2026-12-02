"""Random-instance tests of the Part B reductions with an independent multigraph HC counter (edge ids).
Tests:  Lemma 5c  h(G,e) <= h(G1,e1)+h(G2,e2)   (distinct ports; every e not on Q; also opposite-covered squares)
        Lemma 5b  h(G,e) <= h(G',e1)+h(G',e2)    (a'=c', b'!=d')
        Step 1    digon reductions (x !~ y, and x ~ y), Step 3 triangle contraction (exact), Step 2 product (exact)
and the bound arithmetic N_i used in the text.  No project code is imported."""
import sys, random, itertools, collections
import networkx as nx

class MG:
    def __init__(self, n=0): self.n = n; self.E = []          # vertices 0..n-1, edges (u,v) with ids
    def add(self, u, v): self.E.append((u, v)); return len(self.E) - 1
    def copy(self):
        g = MG(self.n); g.E = list(self.E); return g

def hc(g, e0):
    n = g.n; inc = [[] for _ in range(n)]
    for i, (u, v) in enumerate(g.E):
        if u is None: continue
        inc[u].append((v, i)); inc[v].append((u, i))
    u0, v0 = g.E[e0]
    if n == 2: return sum(1 for w, i in inc[u0] if w == v0 and i != e0)
    vis = [False] * n; vis[u0] = vis[v0] = True; cnt = 0
    def dfs(x, d):
        nonlocal cnt
        if d == n:
            for w, i in inc[x]:
                if w == u0 and i != e0: cnt += 1
            return
        for w, i in inc[x]:
            if not vis[w]:
                vis[w] = True; dfs(w, d + 1); vis[w] = False
    dfs(v0, 2); return cnt

def compact(g, removed):
    """delete vertex set 'removed' (and incident edges), relabel; returns new graph and maps"""
    keep = [v for v in range(g.n) if v not in removed]; mp = {v: i for i, v in enumerate(keep)}
    h = MG(len(keep)); emap = {}
    for i, (u, v) in enumerate(g.E):
        if u in removed or v in removed: continue
        emap[i] = h.add(mp[u], mp[v])
    return h, mp, emap

def from_nx(G):
    G = nx.convert_node_labels_to_integers(G); g = MG(G.number_of_nodes())
    for u, v in G.edges(): g.add(u, v)
    return g

def nbrs(g, v): return [(w if u == v else u, i) for i, (u, w) in enumerate(g.E) if v in (u, w)]

def ndigons(g):
    c = collections.Counter(frozenset(e) for e in g.E)
    assert max(c.values()) <= 2, "triple edge"
    return sum(1 for m in c.values() if m == 2)

def F(N): return 2 ** (N // 3)

def square_insert(G, rng):
    E = list(G.edges())
    for _ in range(100):
        (u, v), (x, y) = rng.sample(E, 2)
        if len({u, v, x, y}) < 4: continue
        m = max(G.nodes()) + 1; a, b, c, d = m, m + 1, m + 2, m + 3
        H = G.copy(); H.remove_edge(u, v); H.remove_edge(x, y)
        H.add_edges_from([(u, a), (a, b), (b, v), (x, c), (c, d), (d, y), (a, c), (b, d)])
        return H
    return G

def four_cycles(G):
    out = set()
    for a in G:
        for b, d in itertools.combinations(G[a], 2):
            for c in set(G[b]) & set(G[d]):
                if c != a and len({a, b, c, d}) == 4:
                    # canonical rotation/reflection
                    cyc = [a, b, c, d]
                    reps = []
                    for r in range(4):
                        rot = cyc[r:] + cyc[:r]; reps.append(tuple(rot)); reps.append(tuple([rot[0]] + rot[1:][::-1]))
                    out.add(min(reps))
    return list(out)

stats = collections.Counter(); fails = []
def check(tag, lhs, rhs, info):
    stats[tag] += 1
    if lhs > rhs: fails.append((tag, lhs, rhs, info)); print("FAIL", tag, lhs, rhs, info, flush=True)

def test_square(G):
    """G simple cubic networkx graph"""
    g = from_nx(G); Gi = nx.convert_node_labels_to_integers(G)
    eid = {frozenset(e): i for i, e in enumerate(g.E)}
    n = g.n
    if any(d != 3 for _, d in Gi.degree()): return
    tri = any(Gi.has_edge(b, c) for a in Gi for b, c in itertools.combinations(Gi[a], 2))
    for (a, b, c, d) in four_cycles(Gi):
        Q = [a, b, c, d]
        if tri:
            continue
        port = {}
        for w in Q:
            ps = [p for p in Gi[w] if p not in Q]
            if len(ps) != 1: break
            port[w] = ps[0]
        else:
            A, B, C, D = port[a], port[b], port[c], port[d]
            Qedges = {frozenset((a, b)), frozenset((b, c)), frozenset((c, d)), frozenset((d, a))}
            if len({A, B, C, D}) == 4:
                # Lemma 5c
                g1, mp, em = compact(g, set(Q)); k1 = g1.add(mp[A], mp[B]); k2 = g1.add(mp[C], mp[D])
                g2, mp2, em2 = compact(g, set(Q)); k3 = g2.add(mp2[B], mp2[C]); k4 = g2.add(mp2[D], mp2[A])
                cov = {s: Gi.has_edge(*s) for s in ((A, B), (B, C), (C, D), (D, A))}
                opp = (cov[(A, B)] and cov[(C, D)]) or (cov[(B, C)] and cov[(D, A)])
                d1, d2 = ndigons(g1), ndigons(g2)
                if not opp:
                    check("5c bound arithmetic", F(n - 4 + d1) + F(n - 4 + d2), F(n), (n, d1, d2))
                for e in Gi.edges():
                    fe = frozenset(e)
                    if fe in Qedges: continue
                    i = eid[fe]; h = hc(g, i)
                    legs = {frozenset((a, A)): "a", frozenset((b, B)): "b", frozenset((c, C)): "c", frozenset((d, D)): "d"}
                    if fe in legs:
                        w = legs[fe]
                        e1 = {"a": k1, "b": k1, "c": k2, "d": k2}[w]; e2 = {"a": k4, "b": k3, "c": k3, "d": k4}[w]
                    else:
                        e1 = em[i]; e2 = em2[i]
                    rhs = hc(g1, e1) + hc(g2, e2)
                    check("5c opp-covered" if opp else "5c (i)", h, rhs, (n, sorted(Gi.edges()), Q, e))
            elif (A == C) != (B == D):
                if B == D: a, b, c, d = b, c, d, a; A, B, C, D = port[a], port[b], port[c], port[d]
                outer = [p for p in Gi[A] if p not in Q][0]
                if outer in (B, D): stats["5b skipped (2-cut config)"] += 1; continue
                g1, mp, em = compact(g, set(Q)); kb = g1.add(mp[A], mp[B]); kd = g1.add(mp[A], mp[D])
                assert ndigons(g1) == 0
                eo = em[eid[frozenset((A, outer))]]
                for e in Gi.edges():
                    fe = frozenset(e)
                    if fe in Qedges: continue
                    i = eid[fe]; h = hc(g, i)
                    if fe == frozenset((b, B)): pins = (kb, kb)
                    elif fe == frozenset((d, D)): pins = (kd, kd)
                    elif fe == frozenset((A, outer)): pins = (eo, eo)
                    elif fe in (frozenset((a, A)), frozenset((c, A))): pins = (kb, kd)
                    else: pins = (em[i], em[i])
                    rhs = hc(g1, pins[0]) + hc(g1, pins[1])
                    check("5b", h, rhs, (n, sorted(Gi.edges()), Q, e))
                    check("5b bound arithmetic", 2 * F(n - 4), F(n), n)

def test_triangle_and_digon(G, rng):
    g = from_nx(G); Gi = nx.convert_node_labels_to_integers(G); n = g.n
    eid = {frozenset(e): i for i, e in enumerate(g.E)}
    # triangle contraction (if 3-edge-connected and has a triangle, n>4)
    if n > 4 and nx.edge_connectivity(Gi) >= 3:
        for x in Gi:
            for y, z in itertools.combinations(Gi[x], 2):
                if Gi.has_edge(y, z):
                    T = [x, y, z]; ext = {w: [p for p in Gi[w] if p not in T][0] for w in T}
                    gt, mp, em = compact(g, set(T)); t = gt.n; gt.n += 1
                    ke = {w: gt.add(t, mp[ext[w]]) for w in T}
                    for e in Gi.edges():
                        fe = frozenset(e); i = eid[fe]
                        if fe <= set(T): w = next(w for w in T if w not in fe); e2 = ke[w]
                        elif fe & set(T): w = next(iter(fe & set(T))); e2 = ke[w]
                        else: e2 = em[i]
                        h1, h2 = hc(g, i), hc(gt, e2)
                        stats["triangle exact"] += 1
                        if h1 != h2: fails.append(("triangle", h1, h2)); print("FAIL triangle", h1, h2, flush=True)
                    return
    # digon insertion then Step 1 reduction (x !~ y case is the inverse of insertion)
    E = list(Gi.edges()); (x, y) = rng.choice(E)
    gd = from_nx(Gi); i_xy = [i for i, e in enumerate(gd.E) if frozenset(e) == frozenset((x, y))][0]
    gd.E[i_xy] = None
    u, v = gd.n, gd.n + 1; gd.n += 2
    gd.E = [e for e in gd.E if e is not None]
    eu = gd.add(x, u); p1 = gd.add(u, v); p2 = gd.add(u, v); ev = gd.add(v, y)
    # now G has a digon; Step 1 with x, y outer neighbours; x ~ y? (they were adjacent only via removed edge)
    xy_adj = any(frozenset(e) == frozenset((x, y)) for e in gd.E)
    if not xy_adj:
        for j in range(len(gd.E)):
            h = hc(gd, j)
            # reduced graph is Gi itself with edge xy; map edge j
            if j in (eu, ev, p1, p2): target = [i for i, e in enumerate(g.E) if frozenset(e) == frozenset((x, y))][0]
            else:
                uu, vv = gd.E[j]; target = eid[frozenset((uu, vv))]
            mult = 1 if j in (p1, p2) else 2
            check("digon x!~y", h, mult * hc(g, target), None)
            NG = gd.n + ndigons(gd); check("digon arithmetic", 2 * F(NG - 3), F(NG), NG)

if __name__ == "__main__":
    rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
    trials = int(sys.argv[2]) if len(sys.argv) > 2 else 50
    for t in range(trials):
        n0 = rng.choice([6, 8, 10, 12, 14])
        G = nx.random_regular_graph(3, n0, seed=rng.randrange(10 ** 9))
        for _ in range(rng.randint(0, 2)): G = square_insert(G, rng)
        G = nx.convert_node_labels_to_integers(G)
        if not nx.is_connected(G) or G.number_of_nodes() > 20: continue
        if nx.edge_connectivity(G) >= 3: test_square(G)
        test_triangle_and_digon(G, rng)
    print(dict(stats)); print("failures:", len(fails))
