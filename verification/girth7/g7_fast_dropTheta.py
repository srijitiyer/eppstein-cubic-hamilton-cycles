"""Fast closure check for Theorem B7 (girth >= 7, threshold BETA) using interface vectors.
H = core + components X_b in E joined by stubs.  pm(H) = sum_U pm(core - C_U) * prod_b pm(X_b - W_b(U)),
U = set of stub edges in the matching.  We enumerate all stub placements (a superset: no girth filter), compute phi(H)
exactly, and for every configuration with phi > BETA rebuild all H realising it and test girth >= 7 / membership in E."""
import sys, itertools, collections, time
import networkx as nx
sys.path.insert(0, ".")
from g7_families_lib import pm, phi, girth, grow, ALPHA
BETA = float(sys.argv[1]) if len(sys.argv) > 1 else 0.529; GIRTH = int(sys.argv[2]) if len(sys.argv) > 2 else 7
t0 = time.time()
E = [X for X in grow(12, BETA, GIRTH) if X.number_of_nodes() < 12]
print(f"E: {len(E)} graphs, sizes {[X.number_of_nodes() for X in E]} ({time.time()-t0:.0f}s)", flush=True)
Ehash = collections.defaultdict(list)
for X in E: Ehash[nx.weisfeiler_lehman_graph_hash(X, iterations=4)].append(X)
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
    """block_stubs: tuple of (core vertex, req).  Returns dict f-vector -> list of placements (tuple of vertices)."""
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
    Cg = nx.Graph(); Cg.add_nodes_from(V); Cg.add_edges_from((a, b) for a, b in core_edges if a in V and b in V)
    return pm(Cg) if V else 1
grand_viol = []
for name, cedges, stubs in CORES:
    tc = time.time(); m = len(stubs)
    cverts = sorted({v for e in cedges for v in e} | {s for s, _ in stubs})
    # matchings U on the core side: stub subsets with distinct core endpoints, with their core pm
    Us = []
    for r in range(m + 1):
        for U in itertools.combinations(range(m), r):
            cs = [stubs[i][0] for i in U]
            if len(set(cs)) < len(cs): continue
            c = core_pm(cverts, cedges, set(cs))
            if c: Us.append((U, c))
    ecore = len(cedges); evals = 0; worst = 0.0; viol_cfg = []
    for P in set_partitions(list(range(m))):
        P = [tuple(b) for b in P]
        for comps in itertools.product(range(len(E)), repeat=len(P)):
            glists = []
            for b, ci in zip(P, comps):
                g = groups(ci, tuple(stubs[i] for i in b))
                if not g: break
                glists.append(list(g.items()))
            else:
                e_tot = ecore + m + sum(E[ci].number_of_edges() for ci in comps)
                v_tot = len(cverts) + sum(E[ci].number_of_nodes() for ci in comps)
                scale = ALPHA ** (-(e_tot - v_tot / 2))
                # index of subset T within each block's subset list
                blk_sub = []
                for b in P:
                    k = len(b); subs = [T for r in range(k + 1) for T in itertools.combinations(range(k), r)]
                    blk_sub.append({T: i for i, T in enumerate(subs)})
                Umap = []
                for U, c in Us:
                    idxs = []
                    for bi, b in enumerate(P):
                        T = tuple(j for j, s in enumerate(b) if s in U)
                        idxs.append(blk_sub[bi][T])
                    Umap.append((c, idxs))
                for choice in itertools.product(*glists):
                    evals += 1
                    tot = 0
                    for c, idxs in Umap:
                        p = c
                        for (f, _), ix in zip(choice, idxs):
                            p *= f[ix]
                            if not p: break
                        tot += p
                    ph = tot * scale
                    if ph > worst: worst = ph
                    if ph > BETA + 1e-12: viol_cfg.append((P, comps, [pl for _, pl in choice], ph))
    # rebuild violating configurations explicitly
    genuine = []; spurious = 0
    for P, comps, placelists, ph in viol_cfg:
        for places in itertools.product(*placelists):
            H = nx.Graph(); H.add_nodes_from(cverts); H.add_edges_from(cedges); off = 0; ok = True
            for b, ci, pl in zip(P, comps, places):
                X = nx.relabel_nodes(E[ci], {v: (off, v) for v in E[ci]}); H.add_edges_from(X.edges()); H.add_nodes_from(X.nodes())
                for si, w in zip(b, pl):
                    if H.has_edge(stubs[si][0], (off, w)): ok = False
                    H.add_edge(stubs[si][0], (off, w))
                off += 1
            if not ok or not nx.is_connected(H) or max(d for _, d in H.degree()) > 3: continue
            if girth(H) < GIRTH: spurious += 1; continue
            if in_E(H): continue
            genuine.append((round(phi(H), 4), H.number_of_nodes()))
            break
    grand_viol += [(name,) + g for g in genuine]
    print(f"{name}: {evals} configurations, max phi (incl. girth<7, E) = {worst:.4f}, >BETA configs {len(viol_cfg)}, "
          f"spurious(girth<7) {spurious}, GENUINE new exceptions {len(genuine)} ({time.time()-tc:.0f}s)", flush=True)
print("NEW EXCEPTIONS:", grand_viol[:20], "count", len(grand_viol))
