"""Python mirror of the Milestone 5 closure checks (EppsteinClosureCore / EppsteinClosureB / D5 / BStar).

Usage: python3 closure_mirror.py [B|D5|Bstar] [family ...]

This mirrors the Lean definitions index for index:
  * patterns `Pat` (r core vertices, core edges, stubs (core vertex, required degree or 0));
  * members `Mem` (n, edge list); `Mem.deg`, `Mem.degSum`; the pm table `pmTable` (bitmask DP,
    expansion at the lowest set bit);
  * `rgfs m`: lists a of length m with a[s] <= s and a[a[s]] = a[s], in lexicographic order;
  * `reps a`; per block (rep rho, member k): placement candidates (free vertices at the block's
    stubs, 0 elsewhere, `itertools.product` order), `validPl`, `vecOf` (one entry per stub mask
    U < 2^m, depending only on U & block), grouped by vector;
  * `glTerms P`: the stub masks of the core expansion (`glAux`), with multiplicity;
  * per combination of (member, vector) per block: v, e, val, the integer test; flagged
    combinations rebuild every placement as a frame on core + blocks and run `findCycle`
    (a cycle of length < g) or `isoSearch` (an isomorphism to a member of the same order).
It prints, per family: combos, flagged, frames, spurious (short cycle found), certified (iso found),
VIOLATION (neither), and the number of pm-table entries computed.
"""
import sys, itertools, collections, time, os, pickle
import networkx as nx

MODE = sys.argv[1] if len(sys.argv) > 1 else "B"
FAMS = sys.argv[2:]

def theta_edges(a, b, c):
    E = []; n = 2
    for L in (a, b, c):
        prev = 0
        for i in range(L - 1):
            E.append((prev, n)); prev = n; n += 1
        E.append((prev, 1))
    return n, E

if MODE == "B":
    G = 5
    MEMS = [(2, [(0, 1)]), (6, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (0, 5)]),
            (8, [(0, 1), (1, 2), (2, 7), (0, 3), (3, 4), (4, 7), (0, 5), (5, 6), (6, 7)])]
    NAMES = ["K2", "C6", "J"]
    def thr(val, e, v): return 2 * val ** 3 <= 2 ** max(e - v // 2, 0)
elif MODE == "D5":
    G = 7
    c8p = [(i, (i + 1) % 8) for i in range(8)] + [(0, 8), (8, 9)]
    MEMS = [(2, [(0, 1)]), (4, [(0, 1), (1, 2), (2, 3)]), (6, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5)]),
            (5, [(0, 1), (0, 2), (2, 3), (0, 4), (4, 5)]),
            (8, [(i, (i + 1) % 8) for i in range(8)]), (10, [(i, (i + 1) % 10) for i in range(10)]),
            (10, c8p), theta_edges(3, 5, 5)]
    MEMS[3] = (6, MEMS[3][1])
    NAMES = ["K2", "P4", "P6", "S122", "C8", "C10", "C8+P2", "theta355"]
    def thr(val, e, v): return 10 ** 9 * val ** 3 <= 529 ** 3 * 2 ** max(e - v // 2, 0)
else:
    G = 5
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "girth7", "Estar_g5.pkl")
    EE = [nx.convert_node_labels_to_integers(X) for X in pickle.load(open(path, "rb"))]
    MEMS = [(X.number_of_nodes(), sorted((min(a, b), max(a, b)) for a, b in X.edges())) for X in EE]
    NAMES = [f"E{i}" for i in range(len(MEMS))]
    def thr(val, e, v): return 4 * val ** 3 <= 2 ** max(e - v // 2, 0)

# ---------------------------------------------------------------- members
class Mem:
    def __init__(self, n, edges):
        self.n = n; self.edges = edges
        self.nb = [set() for _ in range(n)]
        for a, b in edges:
            if a != b: self.nb[a].add(b); self.nb[b].add(a)
        self.deg = [len(self.nb[i]) for i in range(n)]
        self.degSum = sum(self.deg)
        self.table = None
    def adj(self, i, j): return i != j and 0 <= i < self.n and 0 <= j < self.n and j in self.nb[i]
    def pmTable(self):
        """T[mask] = pm of the member restricted to the vertices of mask (expansion at the lowest
        set bit), exactly as `pmDP` in Lean."""
        if self.table is None:
            n = self.n; nbm = [sum(1 << j for j in self.nb[i]) for i in range(n)]
            T = [0] * (1 << n); T[0] = 1
            for mask in range(1, 1 << n):
                x = (mask & -mask).bit_length() - 1
                rest = mask ^ (1 << x); tot = 0
                for y in range(n):
                    if (rest >> y) & 1 and (nbm[x] >> y) & 1: tot += T[rest ^ (1 << y)]
                T[mask] = tot
            self.table = T
        return self.table

MS = [Mem(n, E) for n, E in MEMS]

# ---------------------------------------------------------------- patterns
PATS = {
    "Fam1a":  (2, [(0, 1)], [(1, 0)]),
    "Fam1b":  (2, [(0, 1)], [(1, 0), (1, 0)]),
    "Fam2":   (2, [(0, 1)], [(0, 3), (1, 0), (1, 0)]),
    "Fam3a1": (2, [(0, 1)], [(0, 3), (1, 3)]),
    "Fam3a2": (4, [(0, 1), (1, 2), (2, 3)], [(0, 0), (0, 0), (3, 0), (3, 0)]),
    "Fam3b":  (4, [(0, 1), (1, 2), (2, 3)], [(0, 3), (3, 0), (3, 0)]),
    "Fam3c1": (4, [(0, 1), (1, 2), (2, 3)], [(0, 3), (3, 0)]),
    "Fam3c2": (4, [(0, 1), (1, 2), (2, 3)], [(0, 0), (0, 0), (3, 2)]),
}
ORDER = ["Fam2", "Fam3a1", "Fam3a2", "Fam3c1", "Fam3c2"] if MODE == "B" else list(PATS)
if FAMS: ORDER = FAMS

def cA(P, u, v):
    r, ce, _ = P
    return u != v and any((a == u and b == v) or (a == v and b == u) for a, b in ce)

def cdegSum(P):
    r = P[0]
    return sum(1 for u in range(r) for v in range(r) if cA(P, u, v))

def glAux(P, k, cu, U):
    r, ce, st = P; m = len(st)
    if k == 0: return [U]
    i = r - k
    if (cu >> i) & 1: return glAux(P, k - 1, cu, U)
    out = []
    for j in range(r):
        if cA(P, i, j) and not (cu >> j) & 1:
            out += glAux(P, k - 1, cu | (1 << i) | (1 << j), U)
    for s in range(m):
        if st[s][0] == i:
            out += glAux(P, k - 1, cu | (1 << i), U | (1 << s))
    return out

def glTerms(P): return glAux(P, P[0], 0, 0)

def rgfs(m):
    out = []
    for a in itertools.product(range(m), repeat=m):
        if all(a[s] <= s and a[a[s]] == a[s] for s in range(m)): out.append(list(a))
    return out

def validPl(P, M, a, rho, q):
    st = P[2]; m = len(st)
    B = [s for s in range(m) if a[s] == rho]
    def cnt(v): return sum(1 for s in B if q[s] == v)
    if not all(M.deg[v] + cnt(v) <= 3 for v in range(M.n)): return False
    if not all(st[s][1] == 0 or M.deg[q[s]] + cnt(q[s]) == st[s][1] for s in B): return False
    if not all(not (s < s2) or st[s][0] != st[s2][0] or q[s] != q[s2] for s in B for s2 in B): return False
    return True

def vecOf(P, M, a, rho, q):
    st = P[2]; m = len(st); T = M.pmTable(); full = (1 << M.n) - 1
    B = [s for s in range(m) if a[s] == rho]
    out = []
    for U in range(1 << m):
        L = [s for s in B if (U >> s) & 1]
        W = [q[s] for s in L]
        if len(set(W)) < len(W): out.append(0); continue
        rem = full
        for s in L: rem ^= (1 << q[s])
        out.append(T[rem])
    return tuple(out)

def groupsOf(P, M, a, rho):
    st = P[2]; m = len(st)
    free = [v for v in range(M.n) if M.deg[v] < 3]
    opts = [free if a[s] == rho else [0] for s in range(m)]
    g = collections.OrderedDict()
    for q in itertools.product(*opts):
        q = list(q)
        if not validPl(P, M, a, rho, q): continue
        g.setdefault(vecOf(P, M, a, rho, q), []).append(q)
    return g

# ---------------------------------------------------------------- frames
def frame(P, a, ks, qs):
    """vertices: ('c', u) and ('b', rho, i); qs: dict rho -> placement list."""
    r, ce, st = P; m = len(st)
    reps = [s for s in range(m) if a[s] == s]
    V = [('c', u) for u in range(r)] + [('b', rho, i) for rho in reps for i in range(MS[ks[rho]].n)]
    qAll = [qs[a[s]][s] for s in range(m)]
    def adj(x, y):
        if x[0] == 'c' and y[0] == 'c': return cA(P, x[1], y[1])
        if x[0] == 'c' and y[0] == 'b':
            return any(st[s][0] == x[1] and a[s] == y[1] and qAll[s] == y[2] for s in range(m))
        if x[0] == 'b' and y[0] == 'c': return adj(y, x)
        return x[1] == y[1] and MS[ks[x[1]]].adj(x[2], y[2])
    nb = {x: [y for y in V if adj(x, y)] for x in V}
    return V, adj, nb

def findCycle(V, nb, g):
    """DFS for a cycle with fewer than g vertices; returns its vertex list or None."""
    for v0 in V:
        stack = [(v0, [v0])]
        while stack:
            x, path = stack.pop()
            for y in nb[x]:
                if y == v0 and len(path) >= 3: return path
                if y not in path and len(path) + 1 <= g - 1: stack.append((y, path + [y]))
    return None

def bfsOrder(M):
    order = [0]; par = [None] * M.n; seen = {0}; i = 0
    while i < len(order):
        x = order[i]; i += 1
        for y in sorted(M.nb[x]):
            if y not in seen: seen.add(y); par[y] = x; order.append(y)
    return order, par

def isoSearch(V, adj, nb):
    N = len(V); dsum = sum(len(nb[x]) for x in V)
    for k, M in enumerate(MS):
        if M.n != N or M.degSum != dsum: continue
        order, par = bfsOrder(M)
        if len(order) != N: continue
        sigma = {}
        used = set()
        def rec(t):
            if t == N: return True
            u = order[t]
            cands = V if t == 0 else nb[sigma[par[u]]]
            for x in cands:
                if x in used: continue
                ok = True
                for t2 in range(t):
                    u2 = order[t2]
                    if M.adj(u, u2) != adj(x, sigma[u2]): ok = False; break
                if not ok: continue
                sigma[u] = x; used.add(x)
                if rec(t + 1): return True
                del sigma[u]; used.discard(x)
            return False
        if rec(0): return k, [sigma[i] for i in range(N)]
    return None

# ---------------------------------------------------------------- the check
def check_pattern(name):
    P = PATS[name]; r, ce, st = P; m = len(st)
    GL = glTerms(P); cds = cdegSum(P)
    stt = collections.Counter(); byk0 = collections.Counter()
    for a in rgfs(m):
        reps = [s for s in range(m) if a[s] == s]
        L = []
        for rho in reps:
            Lr = []
            for k, M in enumerate(MS):
                for vec, qs in groupsOf(P, M, a, rho).items():
                    Lr.append((k, vec, qs))
            L.append(Lr)
        for combo in itertools.product(*L):
            stt["combos"] += 1; byk0[combo[0][0]] += 1
            v = r + sum(MS[k].n for k, _, _ in combo)
            e = (cds + 2 * m + sum(MS[k].degSum for k, _, _ in combo)) // 2
            val = 0
            for U in GL:
                p = 1
                for _, vec, _ in combo: p *= vec[U]
                val += p
            if thr(val, e, v): continue
            stt["flagged"] += 1
            ks = {rho: combo[i][0] for i, rho in enumerate(reps)}
            for qcombo in itertools.product(*[c[2] for c in combo]):
                stt["frames"] += 1
                qs = {rho: qcombo[i] for i, rho in enumerate(reps)}
                V, adj, nb = frame(P, a, ks, qs)
                cyc = findCycle(V, nb, G)
                if cyc is not None: stt["spurious"] += 1; continue
                iso = isoSearch(V, adj, nb)
                if iso is not None: stt["certified"] += 1; continue
                stt["VIOLATION"] += 1
    return stt, byk0

t0 = time.time(); tot = collections.Counter()
for name in ORDER:
    stt, byk0 = check_pattern(name)
    tot.update(stt)
    print(f"{name:7s} m={len(PATS[name][2])} glTerms={len(glTerms(PATS[name]))} " +
          "  ".join(f"{k}={stt[k]}" for k in ["combos", "flagged", "frames", "spurious", "certified", "VIOLATION"]) +
          f"  ({time.time() - t0:.1f}s)", flush=True)
    if MODE == "Bstar" and name == "Fam3a2":
        print("   combos by first-block member:", dict(sorted(byk0.items())))
print(f"MODE {MODE}: {len(MS)} members, girth >= {G}")
print("TOTAL " + "  ".join(f"{k}={tot[k]}" for k in ["combos", "flagged", "frames", "spurious", "certified", "VIOLATION"]) +
      f"  ({time.time() - t0:.1f}s)")
