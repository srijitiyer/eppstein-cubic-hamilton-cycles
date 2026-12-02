"""Bad-child verification for the girth-5/6 expansions.
For each frame F = S u W (local structure plus the removed ports) and each multiset of <= 2 components of E* whose
deficiencies match the frame's free stubs and whose total order gives n = 2 (mod 6), 26 <= n, glue the stubs to the
component slots in all ways (girth pruning), keep simple connected cubic graphs of girth >= g, and count Hamilton
cycles exactly.  Checks h(G) <= 2^((n-2)/3)."""
import sys, itertools, collections, pickle, subprocess, time
import networkx as nx
from g7_families_lib import girth
HC = "./hcount"
E = pickle.load(open("Estar_g5.pkl", "rb"))
def hc(G):
    G = nx.convert_node_labels_to_integers(G); n = G.number_of_nodes()
    s = f"{n}\n" + "\n".join(" ".join(map(str, sorted(G[v]))) for v in range(n))
    return int(subprocess.run([HC], input=s, capture_output=True, text=True).stdout.split()[0])
def frames():
    out = []
    C5 = nx.cycle_graph(5); F = C5.copy(); F.add_edges_from([(2, "w2"), (3, "w3"), (4, "w4")])
    out.append(("C5 |L|=3", F, {0: 1, 1: 1, "w2": 2, "w3": 2, "w4": 2}, 5))
    C6 = nx.cycle_graph(6)
    F = C6.copy(); F.add_edges_from([(0, "w0"), (1, "w1")]); out.append(("C6 |L|=2 adjacent", F, {2: 1, 3: 1, 4: 1, 5: 1, "w0": 2, "w1": 2}, 6))
    F = C6.copy(); F.add_edges_from([(0, "w0"), (3, "w3")]); out.append(("C6 |L|=2 opposite", F, {1: 1, 2: 1, 4: 1, 5: 1, "w0": 2, "w3": 2}, 6))
    F = C6.copy(); F.add_edges_from([(i, f"w{i}") for i in (2, 3, 4, 5)]); out.append(("C6 |L|=4", F, {0: 1, 1: 1, "w2": 2, "w3": 2, "w4": 2, "w5": 2}, 6))
    # theta frames: theta = C6 + p0,p3 with p0~p3; stub vertices and their outside names
    T = nx.cycle_graph(6); T.add_edges_from([(0, "p0"), (3, "p3"), ("p0", "p3")])
    stub = {1: "q1", 2: "q2", 4: "q4", 5: "q5", "p0": "x0", "p3": "x3"}
    allowed = [("q1","q4"), ("q2","q5"), ("q1","x3"), ("q2","x0"), ("q4","x0"), ("q5","x3")]
    Ls = set()
    V = list(T.nodes()); Ed = list(T.edges())
    for r in range(len(V) // 2 + 1):
        for mu in itertools.combinations(Ed, r):
            cov = [x for e in mu for x in e]
            if len(set(cov)) < len(cov): continue
            L = tuple(sorted((v for v in V if v not in cov), key=str))
            if any(v not in stub for v in L): continue
            R = nx.Graph(); R.add_nodes_from(V); R.add_edges_from(e for e in Ed if e not in mu)
            if nx.cycle_basis(R): continue
            if len(L) in (2, 4): Ls.add(L)
    for L in sorted(Ls, key=str):
        W = [stub[v] for v in L]
        inner = [p for p in allowed if p[0] in W and p[1] in W]
        for k in range(len(inner) + 1):
            for A in itertools.combinations(inner, k):
                F = T.copy(); F.add_edges_from((v, stub[v]) for v in L); F.add_edges_from(A)
                if girth(F) < 6: continue
                st = {v: 1 for v in stub if v not in L}
                for w in W: st[w] = 3 - F.degree(w)
                if any(x < 0 for x in st.values()): continue
                st = {v: c for v, c in st.items() if c > 0}
                out.append((f"theta L={L} A={A}", F, st, 6))
    return out
def glue(F, stubs, comps, g):
    """yield all graphs F + comps with frame stubs matched bijectively to component slots"""
    U = F.copy(); slots = []
    for ci, X in enumerate(comps):
        U.add_edges_from(((ci, a), (ci, b)) for a, b in X.edges()); U.add_nodes_from((ci, v) for v in X)
        for v in X:
            for _ in range(3 - X.degree(v)): slots.append((ci, v))
    st = [s for s, c in stubs.items() for _ in range(c)]
    if len(st) != len(slots): return
    used = [False] * len(slots)
    def dist_ok(G, a, b):
        # adding edge a-b must not create a cycle shorter than g: need dist(a,b) >= g-1 in G
        if G.has_edge(a, b): return False
        seen = {a: 0}; q = collections.deque([a])
        while q:
            x = q.popleft()
            if seen[x] >= g - 2: continue
            for y in G[x]:
                if y not in seen:
                    seen[y] = seen[x] + 1
                    if y == b: return False
                    q.append(y)
        return True
    def rec(i, G):
        if i == len(st):
            yield G; return
        s = st[i]; tried = set()
        for j, sl in enumerate(slots):
            if used[j] or sl in tried: continue
            # identical stubs from the same frame vertex: enforce increasing slot index to avoid duplicates
            if i > 0 and st[i - 1] == s and j < rec.last.get(i - 1, -1): continue
            tried.add(sl)
            if not dist_ok(G, s, sl): continue
            used[j] = True; rec.last[i] = j; G.add_edge(s, sl)
            yield from rec(i + 1, G)
            G.remove_edge(s, sl); used[j] = False
    rec.last = {}
    yield from rec(0, U)
def _main():
    t0 = time.time(); worst = (0, None); checked = 0; violations = []
    info = [(i, X.number_of_nodes(), 3 * X.number_of_nodes() - 2 * X.number_of_edges(), girth(X)) for i, X in enumerate(E)]
    for name, F, stubs, g in frames():
        nst = sum(stubs.values()); fsize = F.number_of_nodes(); seen = collections.defaultdict(list); cnt = 0
        for r in (1, 2):
            for combo in itertools.combinations_with_replacement(range(len(E)), r):
                D = sum(info[c][2] for c in combo); size = fsize + sum(info[c][1] for c in combo)
                if D != nst or size < 26 or size % 6 != 2: continue
                if any(info[c][2] < 4 for c in combo): continue
                if g == 6 and any(info[c][3] < 6 for c in combo): continue
                for G in glue(F, stubs, [E[c] for c in combo], g):
                    if max(d for _, d in G.degree()) != 3 or min(d for _, d in G.degree()) != 3: continue
                    if not nx.is_connected(G) or girth(G) < g: continue
                    H = nx.convert_node_labels_to_integers(G)
                    key = nx.weisfeiler_lehman_graph_hash(H, iterations=4)
                    if any(nx.is_isomorphic(H, Y) for Y in seen[key]): continue
                    seen[key].append(H); cnt += 1
                    n = H.number_of_nodes(); h = hc(H); bound = 2 ** ((n - 2) // 3)
                    ratio = h / bound
                    if ratio > worst[0]: worst = (ratio, name, n, h)
                    if h > bound: violations.append((name, n, h))
        checked += cnt
        print(f"{name}: {cnt} distinct graphs (n>=26, n=2 mod 6) ({time.time()-t0:.0f}s)", flush=True)
    print(f"TOTAL distinct glued graphs checked: {checked}; worst h/2^((n-2)/3) = {worst}; violations: {violations}")

if __name__ == "__main__":
    _main()
