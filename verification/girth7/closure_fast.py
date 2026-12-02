"""Theorem B* closure (girth >= GIRTH, exceptions = graphs with phi > alpha^{-2}, tested exactly: 4*pm^3 > 2^k).
Seeds: all exceptions with <= SEEDN vertices (exhaustive generation).  Then iterate the bad-child family check
(interface vectors, exact integers) adding every genuine new exception (girth >= GIRTH, connected, not yet in E),
until no new exception appears.  Prints the final exceptional set."""
import sys, itertools, collections, time, pickle, os
import networkx as nx
from g7_families_lib import pm, girth
GIRTH = int(sys.argv[1]) if len(sys.argv) > 1 else 5
SEEDN = int(sys.argv[2]) if len(sys.argv) > 2 else 14
def kval(e, v): return 2 * e - v          # 2k, to stay integral
def is_exc_counts(p, e, v):
    """phi > alpha^-2  <=>  p > 2^{(k-2)/3}  <=>  p^3 > 2^{k-2}  <=>  4 p^3 > 2^k, with k = e - v/2 (v even)"""
    if v % 2: return False
    k = e - v // 2
    return 4 * p ** 3 > 2 ** k if k >= 0 else True
def is_exc(H): return is_exc_counts(pm(H), H.number_of_edges(), H.number_of_nodes())
seedfile = f"seeds_g{GIRTH}_n{SEEDN}.pkl"
t0 = time.time()
if os.path.exists(seedfile):
    E = pickle.load(open(seedfile, "rb"))
else:
    cur = [nx.empty_graph(1)]; E = []
    for m in range(1, SEEDN):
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
                if min(d for _, d in G.degree()) <= 2 and is_exc(G): E.append(nx.convert_node_labels_to_integers(G))
        print(f"  seeds: order {m+1}: {len(cur)} graphs, exceptions so far {len(E)} ({time.time()-t0:.0f}s)", flush=True)
    pickle.dump(E, open(seedfile, "wb"))
print(f"seed exceptional set: {len(E)} graphs, sizes {sorted(X.number_of_nodes() for X in E)}", flush=True)
Ehash = collections.defaultdict(list)
def add_E(X):
    X = nx.convert_node_labels_to_integers(X)
    h = nx.weisfeiler_lehman_graph_hash(X, iterations=4)
    if any(nx.is_isomorphic(X, Y) for Y in Ehash[h]): return False
    Ehash[h].append(X); E.append(X); return True
E0 = E; E = []
for X in E0: add_E(X)
def in_E(H): return any(nx.is_isomorphic(H, X) for X in Ehash.get(nx.weisfeiler_lehman_graph_hash(H, iterations=4), []))
CORES = [
 ("case1 d(w)=2", [("z","w")], [("w", None)]),
 ("case1 d(w)=3", [("z","w")], [("w", None), ("w", None)]),
 ("case2", [("x","y1")], [("x", 3), ("y1", None), ("y1", None)]),
 ("case3a H-x1-x2", [("x1","x2")], [("x1", 3), ("x2", 3)]),
 ("case3a H-yx1x2z", [("y","x1"),("x1","x2"),("x2","z")], [("y", None), ("y", None), ("z", None), ("z", None)]),
 ("case3b H-x1x2x3z", [("x1","x2"),("x2","x3"),("x3","z")], [("x1", 3), ("z", None), ("z", None)]),
 ("case3b H-yx1x2x3", [("y","x1"),("x1","x2"),("x2","x3")], [("y", None), ("y", None), ("x3", 3)]),
 ("case3c H-x1..x4", [("x1","x2"),("x2","x3"),("x3","x4")], [("x1", 3), ("x4", None)]),
 ("case3c H-yx1x2x3", [("y","x1"),("x1","x2"),("x2","x3")], [("y", None), ("y", None), ("x3", 2)]),
]
pmX = {}
def pm_minus(ci, W):
    key = (ci, W)
    if key not in pmX:
        X = E[ci].copy(); X.remove_nodes_from(W); pmX[key] = pm(X)
    return pmX[key]
groups_cache = {}
def groups(ci, block_stubs):
    key = (ci, block_stubs)
    if key in groups_cache: return groups_cache[key]
    X = E[ci]; free = [v for v in X if X.degree(v) < 3]; k = len(block_stubs); out = collections.defaultdict(list)
    subsets = [T for r in range(k + 1) for T in itertools.combinations(range(k), r)]
    for place in itertools.product(free, repeat=k):
        cnt = collections.Counter(place)
        if any(X.degree(w) + c > 3 for w, c in cnt.items()): continue
        if any(req is not None and X.degree(w) + cnt[w] != req for (c, req), w in zip(block_stubs, place)): continue
        if any(place[i] == place[j] and block_stubs[i][0] == block_stubs[j][0] for i in range(k) for j in range(i + 1, k)): continue
        f = []
        for T in subsets:
            W = [place[i] for i in T]
            f.append(0 if len(set(W)) < len(W) else pm_minus(ci, tuple(sorted(W))))
        out[tuple(f)].append(place)
    groups_cache[key] = out; return out
def set_partitions(items):
    if not items: yield []; return
    first, rest = items[0], items[1:]
    for p in set_partitions(rest):
        for i in range(len(p)): yield p[:i] + [[first] + p[i]] + p[i + 1:]
        yield [[first]] + p
def core_pm(core_vertices, core_edges, removed):
    V = [v for v in core_vertices if v not in removed]
    if len(V) % 2: return 0
    if not V: return 1
    Cg = nx.Graph(); Cg.add_nodes_from(V); Cg.add_edges_from((a, b) for a, b in core_edges if a in V and b in V)
    return pm(Cg)
def run_round(done_upto):
    """check all configurations that involve at least one component with index >= done_upto (new components)"""
    new = []
    for name, cedges, stubs in CORES:
        tc = time.time(); m = len(stubs)
        cverts = sorted({v for e in cedges for v in e} | {s for s, _ in stubs})
        Us = []
        for r in range(m + 1):
            for U in itertools.combinations(range(m), r):
                cs = [stubs[i][0] for i in U]
                if len(set(cs)) < len(cs): continue
                c = core_pm(cverts, cedges, set(cs))
                if c: Us.append((U, c))
        ecore = len(cedges); evals = 0; nviol = 0; spurious = 0; found = 0
        for P in set_partitions(list(range(m))):
            P = [tuple(b) for b in P]
            for comps in itertools.product(range(len(E)), repeat=len(P)):
                if max(comps) < done_upto: continue
                glists = []
                for b, ci in zip(P, comps):
                    g = groups(ci, tuple(stubs[i] for i in b))
                    if not g: break
                    glists.append(list(g.items()))
                else:
                    e_tot = ecore + m + sum(E[ci].number_of_edges() for ci in comps)
                    v_tot = len(cverts) + sum(E[ci].number_of_nodes() for ci in comps)
                    blk_sub = []
                    for b in P:
                        k = len(b); subs = [T for r in range(k + 1) for T in itertools.combinations(range(k), r)]
                        blk_sub.append({T: i for i, T in enumerate(subs)})
                    Umap = []
                    for U, c in Us:
                        Umap.append((c, [blk_sub[bi][tuple(j for j, s in enumerate(b) if s in U)] for bi, b in enumerate(P)]))
                    for choice in itertools.product(*glists):
                        evals += 1; tot = 0
                        for c, idxs in Umap:
                            p = c
                            for (f, _), ix in zip(choice, idxs):
                                p *= f[ix]
                                if not p: break
                            tot += p
                        if not is_exc_counts(tot, e_tot, v_tot): continue
                        nviol += 1
                        for places in itertools.product(*[pl for _, pl in choice]):
                            H = nx.Graph(); H.add_nodes_from(cverts); H.add_edges_from(cedges); off = 0; ok = True
                            for b, ci, pl in zip(P, comps, places):
                                H.add_nodes_from((off, v) for v in E[ci]); H.add_edges_from(((off, a), (off, bb)) for a, bb in E[ci].edges())
                                for si, w in zip(b, pl):
                                    if H.has_edge(stubs[si][0], (off, w)): ok = False
                                    H.add_edge(stubs[si][0], (off, w))
                                off += 1
                            if not ok or not nx.is_connected(H) or max(d for _, d in H.degree()) > 3: continue
                            if girth(H) < GIRTH: spurious += 1; continue
                            if in_E(H): continue
                            new.append(H); found += 1
        print(f"   {name}: {evals} configs, {nviol} above threshold, {spurious} spurious, {found} new ({time.time()-tc:.0f}s)", flush=True)
    return new
done = 0; rnd = 0
while True:
    rnd += 1; before = len(E)
    print(f"round {rnd}: |E| = {len(E)}, checking configurations with a component of index >= {done}", flush=True)
    new = run_round(done)
    done = before; added = 0
    for H in new:
        if add_E(H): added += 1
    print(f"round {rnd}: {added} genuinely new exceptions added; sizes {sorted(X.number_of_nodes() for X in E[before:])} ({time.time()-t0:.0f}s)", flush=True)
    if added == 0: break
pickle.dump(E, open(f"Estar_g{GIRTH}.pkl", "wb"))
print("FINAL exceptional set size", len(E), "max order", max(X.number_of_nodes() for X in E))
for X in sorted(E, key=lambda X: (X.number_of_nodes(), X.number_of_edges())):
    p = pm(X); n = X.number_of_nodes(); e = X.number_of_edges()
    print(f"  n={n} e={e} pm={p} phi={p * 2 ** (-(e - n / 2) / 3):.4f} degs={sorted(d for _, d in X.degree())}")
