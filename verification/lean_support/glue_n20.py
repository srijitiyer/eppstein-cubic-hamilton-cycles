"""The n = 20 excess check: Part E's argument at n = 20 (lean/PLAN.md §4.6; proof.md Part E).

Setting.  G is a 3-edge-connected cubic graph of girth 5 or 6 on n = 20 = 3q + 2 vertices (q = 6); the target is
h(G) <= 2^q = 64.  Girth >= 7 needs at least 22 vertices, and adjacent pentagon ports give h <= 2 max{E(16), F(17)}
= 64 (E4).  Otherwise the pentagon, hexagon or theta expansion gives h <= 64 unless some configuration is excess
(E2, E3).  E6 treats the excess configurations only for n >= 26; this script is E6 at n = 20.

Frames.  A frame is S plus the far ends W of the chosen boundary edges at L = S - V(mu):
    pentagon |L| = 1, 3;   hexagon |L| = 0, 2 (adjacent or opposite), 4;
    theta |L| = 0, 2, 4, for every L of an admissible configuration and every set A of adjacencies inside W among
    the six allowed at girth 6 (as in ../girth7/glue_bad.py).
Pentagon and hexagon frames are taken up to the symmetry of the cycle, as in glue_bad.py.

Excess children.  X = G - S - W has 20 - |S u W| vertices.  Each component meets the frame in >= 4 edges
(3-edge-connectivity and parity), so X is one member of E* or two members, one of which is K2, C6 or J (otherwise
Theorem B* or Theorem B bounds the child).  For every frame and every such multiset whose deficiencies add up to
the frame's free stubs and whose orders bring the total to 20, the components are glued to the frame in every way,
stub by stub, rejecting any edge that closes a cycle shorter than the frame's girth (glue_lists, copied from
../girth7/glue_excess.py).  Every glued graph that is simple, cubic, connected and of girth >= g is kept (labelled
gluings; isomorphic copies are kept too).  This is a superset of the graphs with an excess configuration.

For every glued graph G the script computes
    h(G) by hcount_batch (C; DFS with dead-end pruning, the counter of glue_excess.py);
    h(G) again as #{perfect matchings M of G : G - M connected} (Python), and asserts equality;
    the expansion sum  sum over the admissible configurations of S of pm(G - S - W)  (Lemma E2), which bounds h(G)
        and is the quantity checked by the Lean design of lean/PLAN.md §4.3;
and checks h(G) <= 64.  It also counts the distinct graphs and the 3-edge-connected ones among them.

usage: python3 glue_n20.py [--count-only]   (single core; one line per frame and component multiset)
    --count-only   only enumerate and count the glued graphs (to measure the size first)
The C counter is ../girth7/hcount_batch (compile ../girth7/hcount_batch.c), or the path in $HCOUNT_BATCH.
"""
import os, sys, itertools, collections, pickle, subprocess, time
HERE = os.path.dirname(os.path.abspath(__file__))
G7 = os.path.join(HERE, "..", "girth7")
sys.path.insert(0, G7)
import networkx as nx
from g7_families_lib import girth

E = pickle.load(open(os.path.join(G7, "Estar_g5.pkl"), "rb"))
BATCH = os.environ.get("HCOUNT_BATCH", os.path.join(HERE, "..", "girth7", "hcount_batch"))
N = 20
BOUND = 2 ** ((N - 2) // 3)          # 64
TIME_LIMIT = 14 * 60                 # stop (and say so) rather than run past the budget

# ------------------------------------------------------------------ frames
def admissible(S, stub_to):
    """admissible configurations of S: (mu, L) with mu a matching of S, every vertex of L = S - V(mu) has a
    boundary edge, and S - mu acyclic"""
    V = list(S.nodes()); Ed = list(S.edges()); out = []
    for r in range(len(V) // 2 + 1):
        for mu in itertools.combinations(Ed, r):
            cov = [x for e in mu for x in e]
            if len(set(cov)) < len(cov): continue
            L = tuple(v for v in V if v not in cov)
            if any(v not in stub_to for v in L): continue
            R = nx.Graph(); R.add_nodes_from(V); R.add_edges_from(e for e in Ed if e not in mu)
            if nx.cycle_basis(R): continue
            out.append((mu, L))
    return out

def make_frame(name, S, stub_to, L, A, g):
    F = S.copy(); F.add_edges_from((v, stub_to[v]) for v in L); F.add_edges_from(A)
    st = {v: 1 for v in stub_to if v not in L}
    for v in L: st[stub_to[v]] = 3 - F.degree(stub_to[v])
    assert all(c >= 0 for c in st.values())
    st = {v: c for v, c in st.items() if c > 0}
    return dict(name=name, F=F, stubs=st, g=g, S=S, stub_to=stub_to, L=L)

def theta():
    T = nx.cycle_graph(6); T.add_edges_from([(0, "p0"), (3, "p3"), ("p0", "p3")])
    stub = {1: "q1", 2: "q2", 4: "q4", 5: "q5", "p0": "x0", "p3": "x3"}
    allowed = [("q1", "q4"), ("q2", "q5"), ("q1", "x3"), ("q2", "x0"), ("q4", "x0"), ("q5", "x3")]
    return T, stub, allowed

def frames_n20():
    out = []
    C5 = nx.cycle_graph(5); stub5 = {i: f"w{i}" for i in range(5)}
    out.append(make_frame("C5 |L|=1", C5, stub5, (4,), (), 5))            # mu = {01, 23}
    out.append(make_frame("C5 |L|=3", C5, stub5, (2, 3, 4), (), 5))       # mu = {01}
    C6 = nx.cycle_graph(6); stub6 = {i: f"w{i}" for i in range(6)}
    out.append(make_frame("C6 |L|=0", C6, stub6, (), (), 6))
    out.append(make_frame("C6 |L|=2 adjacent", C6, stub6, (0, 1), (), 6))
    out.append(make_frame("C6 |L|=2 opposite", C6, stub6, (0, 3), (), 6))
    out.append(make_frame("C6 |L|=4", C6, stub6, (2, 3, 4, 5), (), 6))
    T, stubT, allowed = theta()
    Ls = sorted({L for mu, L in admissible(T, stubT) if len(L) in (0, 2, 4)}, key=lambda L: (len(L), str(L)))
    for L in Ls:
        W = [stubT[v] for v in L]
        inner = [p for p in allowed if p[0] in W and p[1] in W]
        for k in range(len(inner) + 1):
            for A in itertools.combinations(inner, k):
                F = T.copy(); F.add_edges_from((v, stubT[v]) for v in L); F.add_edges_from(A)
                if girth(F) < 6: continue
                if any(F.degree(w) > 3 for w in W): continue
                out.append(make_frame(f"theta L={L} A={A}", T, stubT, L, A, 6))
    return out

# ------------------------------------------------------------------ gluing (as in ../girth7/glue_excess.py)
def glue_lists(F, stubs, comps, g):
    """yield adjacency dicts of all gluings (the same dict object, mutated: copy before keeping)"""
    adj = collections.defaultdict(set)
    for a, b in F.edges(): adj[("F", a)].add(("F", b)); adj[("F", b)].add(("F", a))
    for v in F.nodes(): adj[("F", v)]
    slots = []
    for ci, X in enumerate(comps):
        for a, b in X.edges(): adj[(ci, a)].add((ci, b)); adj[(ci, b)].add((ci, a))
        for v in X:
            adj[(ci, v)]
            for _ in range(3 - X.degree(v)): slots.append((ci, v))
    st = [("F", s) for s, c in stubs.items() for _ in range(c)]
    if len(st) != len(slots): return
    used = [False] * len(slots); last = {}
    def far(a, b):
        if b in adj[a]: return False
        seen = {a}; frontier = [a]
        for d in range(g - 2):
            nxt = []
            for x in frontier:
                for y in adj[x]:
                    if y == b: return False
                    if y not in seen: seen.add(y); nxt.append(y)
            frontier = nxt
        return True
    def rec(i):
        if i == len(st):
            yield adj; return
        s = st[i]; tried = set()
        for j, sl in enumerate(slots):
            if used[j] or sl in tried: continue
            if i > 0 and st[i - 1] == s and j < last.get(i - 1, -1): continue
            tried.add(sl)
            if not far(s, sl): continue
            used[j] = True; last[i] = j; adj[s].add(sl); adj[sl].add(s)
            yield from rec(i + 1)
            adj[s].discard(sl); adj[sl].discard(s); used[j] = False
    yield from rec(0)

# ------------------------------------------------------------------ counting
def hc_batch(graphs):
    if not graphs: return []
    text = "\n".join(f"{len(a)}\n" + "\n".join(" ".join(map(str, nb)) for nb in a) for a in graphs) + "\n"
    out = subprocess.run([BATCH], input=text, capture_output=True, text=True, check=True).stdout.split()
    assert len(out) == len(graphs)
    return list(map(int, out))

def hc_pm(a):
    """h = number of perfect matchings M with G - M a single cycle (G cubic)"""
    n = len(a); mate = [-1] * n; cnt = 0
    def hamiltonian():
        prev, cur, ln = -1, 0, 0
        while True:
            nxt = next(w for w in a[cur] if w != mate[cur] and w != prev)
            prev, cur, ln = cur, nxt, ln + 1
            if cur == 0: return ln == n
    def rec(i):
        nonlocal cnt
        while i < n and mate[i] >= 0: i += 1
        if i == n:
            if hamiltonian(): cnt += 1
            return
        for w in a[i]:
            if mate[w] < 0:
                mate[i] = w; mate[w] = i; rec(i + 1); mate[i] = -1; mate[w] = -1
    rec(0); return cnt

def pm_mask(nb, mask, memo):
    if mask == 0: return 1
    r = memo.get(mask)
    if r is not None: return r
    i = (mask & -mask).bit_length() - 1; rest = mask & ~(1 << i); c = nb[i] & rest; t = 0
    while c:
        j = (c & -c).bit_length() - 1; c &= c - 1; t += pm_mask(nb, rest & ~(1 << j), memo)
    memo[mask] = t; return t

def expansion_sum(a, Sidx, confs):
    """sum over admissible configurations (mu, L) of S of pm(G - S - W); Sidx: frame vertex -> index in a"""
    n = len(a); nb = [sum(1 << w for w in a[v]) for v in range(n)]
    Smask = sum(1 << i for i in Sidx.values()); memo = {}; tot = 0
    for mu, L in confs:
        Wmask = 0
        for v in L:
            outs = [w for w in a[Sidx[v]] if not (Smask >> w) & 1]
            assert len(outs) == 1
            Wmask |= 1 << outs[0]
        assert bin(Wmask).count("1") == len(L)          # boundary edges end at distinct vertices
        tot += pm_mask(nb, ((1 << n) - 1) & ~Smask & ~Wmask, memo)
    return tot

def iso_key(H, h):
    """isomorphism invariant used to bucket graphs before the exact test (plain WL cannot separate regular
    graphs): h, and a WL hash seeded with the distance profile (BFS layer sizes) of each vertex"""
    for v in H:
        layers = collections.Counter(nx.single_source_shortest_path_length(H, v).values())
        H.nodes[v]["d"] = ",".join(str(layers[i]) for i in range(max(layers) + 1))
    return (h, nx.weisfeiler_lehman_graph_hash(H, node_attr="d", iterations=3))

# ------------------------------------------------------------------ main
def main():
    count_only = "--count-only" in sys.argv[1:]
    t0 = time.time()
    info = [(X.number_of_nodes(), 3 * X.number_of_nodes() - 2 * X.number_of_edges(), girth(X)) for X in E]
    def is_(X, Y): return nx.is_isomorphic(X, Y)
    J = nx.Graph()
    for i in range(3): J.add_edges_from([("a", f"x{i}"), (f"x{i}", f"y{i}"), (f"y{i}", "b")])
    SMALLRICH = {i for i, X in enumerate(E) if any(is_(X, Y) for Y in (nx.path_graph(2), nx.cycle_graph(6), J))}
    print(f"E*: {len(E)} members; K2, C6, J are members {sorted(SMALLRICH)}; n = {N}, bound 2^{(N - 2) // 3} = {BOUND}")
    frames = frames_n20()
    print(f"{len(frames)} frames", flush=True)
    total = 0; worst_h = (-1, None); worst_x = (-1, None); viol = []; over_x = 0; combos_used = 0; combos_nonempty = 0
    distinct = collections.defaultdict(list); n_distinct = 0
    for fr in frames:
        F, stubs, g, S = fr["F"], fr["stubs"], fr["g"], fr["S"]
        nst = sum(stubs.values()); fsize = F.number_of_nodes()
        confs = admissible(S, fr["stub_to"])
        frame_total = 0
        for r in (1, 2):
            for combo in itertools.combinations_with_replacement(range(len(E)), r):
                D = sum(info[c][1] for c in combo); size = fsize + sum(info[c][0] for c in combo)
                if D != nst or size != N: continue
                if any(info[c][1] < 4 for c in combo): continue
                if g == 6 and any(info[c][2] < 6 for c in combo): continue
                if r == 2 and not any(c in SMALLRICH for c in combo): continue
                combos_used += 1; tc = time.time(); graphs = []; sidx = []
                for adj in glue_lists(F, stubs, [E[c] for c in combo], g):
                    if any(len(nb) != 3 for nb in adj.values()): continue
                    idx = {v: i for i, v in enumerate(adj)}
                    a = [sorted(idx[w] for w in adj[v]) for v in adj]
                    H = nx.Graph(); H.add_edges_from((i, j) for i in range(len(a)) for j in a[i] if i < j)
                    if H.number_of_nodes() != N or not nx.is_connected(H) or girth(H) < g: continue
                    graphs.append(a); sidx.append({v: idx[("F", v)] for v in S.nodes()})
                if count_only:
                    combos_nonempty += bool(graphs); frame_total += len(graphs)
                    desc = "+".join(f"E{c}({info[c][0]},{info[c][1]})" for c in combo)
                    print(f"  {fr['name']}  {desc}: {len(graphs)} glued graphs  ({time.time() - tc:.1f}s)", flush=True)
                    if time.time() - t0 > TIME_LIMIT:
                        print("STOPPED: time limit reached; the count is incomplete"); return 2
                    continue
                combos_nonempty += bool(graphs)
                hs = hc_batch(graphs); mx_h = -1; mx_x = -1
                for a, s, h in zip(graphs, sidx, hs):
                    h2 = hc_pm(a)
                    assert h2 == h, f"Hamilton-cycle counts disagree: {h} vs {h2}"
                    x = expansion_sum(a, s, confs)
                    assert h <= x, "expansion inequality violated"
                    mx_h = max(mx_h, h); mx_x = max(mx_x, x)
                    if h > worst_h[0]: worst_h = (h, (fr["name"], combo))
                    if x > worst_x[0]: worst_x = (x, (fr["name"], combo))
                    if h > BOUND: viol.append((fr["name"], combo, h))
                    if x > BOUND: over_x += 1
                    H = nx.Graph(); H.add_edges_from((i, j) for i in range(len(a)) for j in a[i] if i < j)
                    key = iso_key(H, h)
                    if not any(nx.is_isomorphic(H, Y) for Y in distinct[key]):
                        distinct[key].append(H); n_distinct += 1
                frame_total += len(graphs)
                desc = "+".join(f"E{c}({info[c][0]},{info[c][1]})" for c in combo)
                print(f"  {fr['name']}  {desc}: {len(graphs)} glued graphs, max h = {mx_h}, "
                      f"max expansion sum = {mx_x}  ({time.time() - tc:.1f}s)", flush=True)
                if time.time() - t0 > TIME_LIMIT:
                    print("STOPPED: time limit reached; the check is incomplete"); return 2
        total += frame_total
        print(f"{fr['name']}: {frame_total} glued graphs  (stubs {nst}, |S u W| = {fsize}, "
              f"{len(confs)} configurations; {time.time() - t0:.0f}s)", flush=True)
    if count_only:
        print(f"\nframe-component combinations: {combos_used} tried, {combos_nonempty} with gluings; TOTAL glued graphs {total}; "
              f"time {time.time() - t0:.0f}s")
        return 0
    three = sum(1 for l in distinct.values() for H in l if nx.edge_connectivity(H) >= 3)
    print()
    print(f"frame-component combinations: {combos_used} tried, {combos_nonempty} with gluings")
    print(f"TOTAL glued graphs {total}; distinct up to isomorphism {n_distinct}, of which 3-edge-connected {three}")
    print(f"max h = {worst_h[0]} ({worst_h[1]}); worst ratio h/{BOUND} = {worst_h[0] / BOUND:.4f}")
    print(f"max expansion sum = {worst_x[0]} ({worst_x[1]}); ratio {worst_x[0] / BOUND:.4f}; "
          f"glued graphs with expansion sum > {BOUND}: {over_x}")
    print(f"violations of h <= {BOUND}: {viol if viol else 'none'}")
    print(f"time {time.time() - t0:.0f}s")
    return 1 if viol else 0

if __name__ == "__main__":
    sys.exit(main())
