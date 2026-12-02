"""Python mirror of the Milestone 8 gluing checks (E6 for n in {26, 32, 38}, and the new n = 20 check).

Usage:  python3 e6_mirror.py [E6|N20] [--full-theta] [--allowed-A] [--count-only] [--validate K] [--frames SUBSTR]

Outputs (1 Dec 2026, one core): e6_mirror_E6_out.txt, e6_mirror_N20_out.txt (the Lean design: 137,638 and
7,432 gluings, 15 s and 2 s); e6_mirror_E6_glue_excess_out.txt, e6_mirror_N20_glue_n20_out.txt
(--full-theta --allowed-A: the enumerations of ../girth7/glue_excess.py and glue_n20.py, 661,764 and 13,576
gluings, 62 s and 4 s; counts equal glue_excess.out (all 228 combinations) and glue_n20_out.txt).

The Lean check (EppsteinExcessDefs, closure files EppsteinClosureE6_*, EppsteinClosureN20) enumerates
exactly what this script enumerates, index for index:

* Frames (`EFrame`).  Core vertices: S first (C5: 0..4, C6: 0..5, theta: 0..7), then the ports W of the
  excess configuration's L, in increasing order of their S vertex.  Core edges: the edges of S, the edges
  v - port(v) (v in L), and a set A of edges among W.  Stubs: the frame -> X edges, listed by core vertex
  (3 - core degree copies of each core vertex, in increasing core index).
    S = C5: L in {[4], [2,3,4]} (dihedral representatives);  C6: L in {[], [4,5], [2,5], [2,3,4,5]};
    theta = theta(3,3,3) with hubs 0, 3 and paths 0-1-2-3, 0-5-4-3, 0-6-7-3:
      L in {[], [1,2], [1,4], [1,2,4,6]} (representatives of the 21 configurations under Aut(theta),
      order 12; --full-theta uses all L instead, as glue_excess.py / glue_n20.py do).
  A ranges over every set of pairs of W (default, the Lean design): pairsOf(L) = [(L[i], L[j]), i < j],
  A = the pairs selected by a bitmask Am < 2^#pairs, in increasing Am; frames with a core degree > 3
  are dropped, frames whose core has a short cycle are rejected at the root.  --allowed-A instead uses
  only the subsets of the pairs allowed at the frame's girth (the pentagon: none, since p_i ~ p_{i+1}
  is a 4-cycle and p_i ~ p_{i+2} is the case E4; the hexagon: none, opposite ports being the theta
  case; theta: the six pairs of proof.md E3), in order of size, as glue_excess.py does.
* Configurations of S (`confs`): matchings mu of S's edges, every vertex of S - V(mu) has a boundary
  edge (theta hubs have none), and S - mu acyclic.  C5: 10, C6: 17, theta: 21.  Configuration mu gives
  (cu, D): cu = bits of S and of the ports (in W) of L' n L, D = bits of the stubs of L' - L
  (L' = S - V(mu)).  The expansion terms of the frame are the concatenation over the configurations of
  glAux(P, r, cu, D) (EppsteinClosureDefs.glAux, the core expansion of the leftover W vertices).
* Member combinations (`combos`): one member k with def(k) = m (number of stubs), or two members
  k1 <= k2 with def(k1) + def(k2) = m and one of them K2, C6 or J (indices 0, 2, 4); every member has
  deficiency >= 4 (3-edge-connectivity and parity); n = r + orders in the mode's range
  (E6: n >= 26 and n = 2 mod 6; N20: n = 20).  Members are the Lean list MSBStar
  (members_estar_lean.txt), with the Lean labelling.
* Gluings: stub i (at core vertex u) is joined to a member vertex (b, v) (block b of the combination,
  vertex v of its member), tried in order b, v; (b, v) needs free capacity 3 - deg(v); if stub i - 1
  is at the same core vertex, (b, v) must be lexicographically larger than its end (canonical order of
  the two stubs of a W vertex); and the new edge must not close a cycle shorter than g (g = 5 for the
  pentagon, 6 otherwise) in the partial graph (core + members + earlier stubs).  The root (no stubs) is
  rejected if the core + members graph already has a short cycle.
* Leaf value: the expansion sum  sum_{U in terms} prod_b T_b[full_b - ends of U in block b]  (0 if two
  stubs of U end at the same member vertex), where T_b is the member's pm table (bitmask DP).  The test
  is  value <= 2^((n-2)/3).  (Lean, XS.gValX, evaluates the same sum by walking the glAux tree of each
  configuration with one bitmask of the remaining member vertices, cutting colliding branches.)

--validate K recomputes the expansion sum of every K-th glued graph directly (configurations of the
explicit graph, pm by a bitmask DP on the whole graph) and asserts equality with the leaf value.
--count-only only counts the gluings.  Output: one line per (frame, combination), then totals.
Single core.  E6 and N20 are the two Lean checks; mirror their counts index for index.
"""
import os, sys, re, time, itertools, collections

HERE = os.path.dirname(os.path.abspath(__file__))
ARGS = sys.argv[1:]
MODE = ARGS[0] if ARGS and not ARGS[0].startswith("--") else "E6"
FULL_THETA = "--full-theta" in ARGS
ALL_A = "--allowed-A" not in ARGS
COUNT_ONLY = "--count-only" in ARGS
VALIDATE = 0
FRAME_FILTER = None
for i, a in enumerate(ARGS):
    if a == "--validate": VALIDATE = int(ARGS[i + 1])
    if a == "--frames": FRAME_FILTER = ARGS[i + 1]

def ok_n(n):
    if MODE == "E6": return n >= 26 and n % 6 == 2
    if MODE == "N20": return n == 20
    raise SystemExit("mode must be E6 or N20")

# ------------------------------------------------------------------ members (Lean list MSBStar)
def load_members():
    txt = open(os.path.join(HERE, "members_estar_lean.txt")).read()
    body = txt.strip()[1:-1]
    items = []
    depth = 0; cur = ""
    for ch in body:
        if ch in "⟨[(": depth += 1
        if ch in "⟩])": depth -= 1
        if ch == "," and depth == 0:
            items.append(cur.strip()); cur = ""
        else:
            cur += ch
    items.append(cur.strip())
    out = []
    for it in items:
        if it == "memK2": out.append((2, [(0, 1)]))
        elif it.startswith("memCyc"):
            n = int(it.split()[1]); out.append((n, [(i, (i + 1) % n) for i in range(n)]))
        else:
            m = re.match(r"⟨(\d+),\s*\[(.*)\]⟩", it, re.S)
            n = int(m.group(1))
            E = [(int(a), int(b)) for a, b in re.findall(r"\((\d+),\s*(\d+)\)", m.group(2))]
            out.append((n, E))
    assert len(out) == 43
    return out

class MemC:
    def __init__(self, n, edges):
        self.n = n; self.edges = edges
        self.nb = [sorted({b for a, b in edges if a == i} | {a for a, b in edges if b == i}) for i in range(n)]
        self.deg = [len(x) for x in self.nb]
        self.degSum = sum(self.deg)
        self.defi = 3 * n - self.degSum
        self.free = [v for v in range(n) if self.deg[v] < 3]
        self.full = (1 << n) - 1
        self._T = None
    @property
    def T(self):
        """pmTableL: T[mask] = pm(M[mask]), expansion at the lowest vertex, summing over its neighbour list."""
        if self._T is None:
            n = self.n; T = [0] * (1 << n); T[0] = 1; nb = self.nb
            for mask in range(1, 1 << n):
                x = (mask & -mask).bit_length() - 1
                rest = mask ^ (1 << x); t = 0
                for y in nb[x]:
                    if (rest >> y) & 1: t += T[rest ^ (1 << y)]
                T[mask] = t
            self._T = T
        return self._T

MEMS = [MemC(n, E) for n, E in load_members()]
SMALLRICH = (0, 2, 4)     # K2, C6, J
assert MEMS[0].n == 2 and MEMS[2].n == 6 and MEMS[4].n == 8 and len(MEMS[4].edges) == 9

# ------------------------------------------------------------------ S patterns
C5_E = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]                      # = pent.E (EppsteinExpFrames)
C6_E = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)]              # = hex.E
TH_E = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0), (0, 6), (6, 7), (7, 3)]   # = theta.E
TH_HUBS = (0, 3)
# theta: near hub 0: 1 (path a), 5 (b), 6 (c); near hub 3: 2 (a), 4 (b), 7 (c).
TH_ALLOWED = [(1, 4), (1, 7), (2, 5), (2, 6), (4, 6), (5, 7)]

SPAT = {  # name: (Sn, edges, hubs, g, allowed W pairs (as S-vertex pairs), L representatives)
    "C5": (5, C5_E, (), 5, [], [[4], [2, 3, 4]]),
    "C6": (6, C6_E, (), 6, [], [[], [4, 5], [2, 5], [2, 3, 4, 5]]),
    "T":  (8, TH_E, TH_HUBS, 6, TH_ALLOWED, [[], [1, 2], [1, 4], [1, 2, 4, 6]]),
}

def acyclic(nv, edges):
    par = list(range(nv))
    def f(x):
        while par[x] != x: par[x] = par[par[x]]; x = par[x]
        return x
    for a, b in edges:
        ra, rb = f(a), f(b)
        if ra == rb: return False
        par[ra] = rb
    return True

def s_configs(Sn, E, hubs):
    """matchings mu (as tuples of edge indices) with S - mu acyclic and every unmatched vertex not a hub;
    in the order of M7's FramePat.confMus: increasing bitmask of mu over the edge list."""
    out = []
    for M in range(1 << len(E)):
        mu = tuple(i for i in range(len(E)) if (M >> i) & 1)
        cov = [x for i in mu for x in E[i]]
        if len(set(cov)) < len(cov): continue
        L = [v for v in range(Sn) if v not in cov]
        if any(v in hubs for v in L): continue
        if not acyclic(Sn, [E[i] for i in range(len(E)) if i not in mu]): continue
        out.append((mu, L))
    return out

# ------------------------------------------------------------------ frames
class Frame:
    pass

def cA(cadj, u, v): return v in cadj[u]

def glAux(fr, k, cu, U):
    r = fr.r
    if k == 0: return [U]
    i = r - k
    if (cu >> i) & 1: return glAux(fr, k - 1, cu, U)
    out = []
    for j in range(r):
        if j in fr.cadj[i] and not (cu >> j) & 1:
            out += glAux(fr, k - 1, cu | (1 << i) | (1 << j), U)
    for s in range(fr.m):
        if fr.sc[s] == i:
            out += glAux(fr, k - 1, cu | (1 << i), U | (1 << s))
    return out

def make_frame(kind, L, A):
    Sn, SE, hubs, g, allowed, _ = SPAT[kind]
    fr = Frame(); fr.kind = kind; fr.L = list(L); fr.A = list(A); fr.g = g; fr.Sn = Sn
    r = Sn + len(L); fr.r = r
    widx = {v: Sn + j for j, v in enumerate(L)}           # S vertex -> core index of its port
    ce = list(SE) + [(v, widx[v]) for v in L] + [(widx[a], widx[b]) for a, b in A]
    fr.cedges = ce
    cadj = [set() for _ in range(r)]
    for a, b in ce: cadj[a].add(b); cadj[b].add(a)
    fr.cadj = cadj
    if any(len(cadj[u]) > 3 for u in range(r)): return None
    sc = []
    for u in range(r): sc += [u] * (3 - len(cadj[u]))
    fr.sc = sc; fr.m = len(sc)
    stub_of = {}
    for s, u in enumerate(sc):
        if u < Sn: stub_of[u] = s                         # S vertex not in L: its one stub
    confs = []
    for mu, Lp in s_configs(Sn, SE, hubs):
        cu = (1 << Sn) - 1; D = 0
        for v in Lp:
            if v in widx: cu |= 1 << widx[v]
            else: D |= 1 << stub_of[v]
        confs.append((mu, Lp, cu, D))
    fr.confs = confs
    terms = []
    for mu, Lp, cu, D in confs: terms += glAux(fr, r, cu, D)
    fr.terms = terms
    fr.term_bits = [[s for s in range(fr.m) if (U >> s) & 1] for U in terms]
    fr.name = f"{kind} L={L} A={A}"
    return fr

def frames():
    out = []
    for kind in ("C5", "C6", "T"):
        Sn, SE, hubs, g, allowed, reps = SPAT[kind]
        if kind == "T" and FULL_THETA:
            Ls = sorted({tuple(L) for mu, L in s_configs(Sn, SE, hubs)}, key=lambda L: (len(L), L))
        else:
            Ls = [tuple(L) for L in reps]
        for L in Ls:
            pairs = [p for p in itertools.combinations(L, 2)]       # = pairsOf L in Lean
            if ALL_A:
                for Am in range(1 << len(pairs)):
                    A = tuple(pairs[j] for j in range(len(pairs)) if (Am >> j) & 1)
                    fr = make_frame(kind, L, A)
                    if fr is not None: out.append(fr)
                continue
            cand = [p for p in pairs if p in allowed or (p[1], p[0]) in allowed]
            for k in range(len(cand) + 1):
                for A in itertools.combinations(cand, k):
                    fr = make_frame(kind, L, A)
                    if fr is not None: out.append(fr)
    return out

# ------------------------------------------------------------------ combinations
def combos(fr):
    out = []
    m, r = fr.m, fr.r
    for k in range(len(MEMS)):
        M = MEMS[k]
        if M.defi == m and M.defi >= 4 and ok_n(r + M.n): out.append((k,))
    for k1 in range(len(MEMS)):
        for k2 in range(k1, len(MEMS)):
            M1, M2 = MEMS[k1], MEMS[k2]
            if M1.defi + M2.defi != m or M1.defi < 4 or M2.defi < 4: continue
            if k1 not in SMALLRICH and k2 not in SMALLRICH: continue
            if not ok_n(r + M1.n + M2.n): continue
            out.append((k1, k2))
    return out

# ------------------------------------------------------------------ the gluing enumeration
def short_cycle_graph(adj, g):
    """some cycle with fewer than g vertices in the graph adj (list of sets)?"""
    nv = len(adj)
    for s in range(nv):
        dist = {s: 0}; par = {s: -1}; dq = collections.deque([s])
        while dq:
            x = dq.popleft()
            for y in adj[x]:
                if y not in dist:
                    dist[y] = dist[x] + 1; par[y] = x; dq.append(y)
                elif par[x] != y and dist[x] + dist[y] + 1 < g:
                    return True
    return False

def within(adj, a, b, lim):
    """dist(a, b) <= lim in adj"""
    if a == b: return True
    seen = {a}; frontier = [a]
    for _ in range(lim):
        nxt = []
        for x in frontier:
            for y in adj[x]:
                if y == b: return True
                if y not in seen: seen.add(y); nxt.append(y)
        frontier = nxt
        if not frontier: break
    return False

def glue(fr, ks):
    """yields q (list of (b, v), one per stub) for every gluing; mirrors the Lean recursion."""
    r, m, g, sc = fr.r, fr.m, fr.g, fr.sc
    mems = [MEMS[k] for k in ks]
    off = [r]
    for M in mems: off.append(off[-1] + M.n)
    nv = off[-1]
    adj = [set() for _ in range(nv)]
    for a, b in fr.cedges: adj[a].add(b); adj[b].add(a)
    for bi, M in enumerate(mems):
        for a, b in M.edges: adj[off[bi] + a].add(off[bi] + b); adj[off[bi] + b].add(off[bi] + a)
    if short_cycle_graph(adj, g): return
    cap = [[3 - d for d in M.deg] for M in mems]
    slots = [(bi, v) for bi, M in enumerate(mems) for v in M.free]
    q = [None] * m
    def rec(i):
        if i == m:
            yield q; return
        u = sc[i]
        prev = q[i - 1] if (i > 0 and sc[i - 1] == u) else None
        for (bi, v) in slots:
            if cap[bi][v] == 0: continue
            if prev is not None and not (bi, v) > prev: continue
            x = off[bi] + v
            if within(adj, u, x, g - 2): continue          # closes a cycle with < g vertices
            cap[bi][v] -= 1; q[i] = (bi, v); adj[u].add(x); adj[x].add(u)
            yield from rec(i + 1)
            adj[u].discard(x); adj[x].discard(u); cap[bi][v] += 1
        q[i] = None
    yield from rec(0)

def leaf_value(fr, ks, q):
    mems = [MEMS[k] for k in ks]
    Ts = [M.T for M in mems]; fulls = [M.full for M in mems]
    qb = [b for b, v in q]; qbit = [1 << v for b, v in q]
    tot = 0
    nb = len(mems)
    for bits in fr.term_bits:
        masks = list(fulls); ok = True
        for s in bits:
            b = qb[s]; bit = qbit[s]
            if not masks[b] & bit: ok = False; break
            masks[b] ^= bit
        if not ok: continue
        p = 1
        for b in range(nb):
            p *= Ts[b][masks[b]]
            if p == 0: break
        tot += p
    return tot

# ------------------------------------------------------------------ independent recomputation
def pm_dp(nbm, mask, memo):
    if mask == 0: return 1
    r = memo.get(mask)
    if r is not None: return r
    i = (mask & -mask).bit_length() - 1; rest = mask & ~(1 << i); c = nbm[i] & rest; t = 0
    while c:
        j = (c & -c).bit_length() - 1; c &= c - 1; t += pm_dp(nbm, rest & ~(1 << j), memo)
    memo[mask] = t; return t

def direct_value(fr, ks, q):
    """build the glued graph, list the configurations of S in it directly, sum pm(G - S - W)."""
    mems = [MEMS[k] for k in ks]
    off = [fr.r]
    for M in mems: off.append(off[-1] + M.n)
    nv = off[-1]
    adj = [set() for _ in range(nv)]
    for a, b in fr.cedges: adj[a].add(b); adj[b].add(a)
    for bi, M in enumerate(mems):
        for a, b in M.edges: adj[off[bi] + a].add(off[bi] + b); adj[off[bi] + b].add(off[bi] + a)
    for s, (bi, v) in enumerate(q):
        u = fr.sc[s]; x = off[bi] + v; adj[u].add(x); adj[x].add(u)
    assert all(len(adj[x]) == 3 for x in range(nv)), "glued graph not cubic"
    Sn = fr.Sn; Sset = set(range(Sn))
    SE = [(a, b) for a in range(Sn) for b in adj[a] if b in Sset and a < b]
    hubs = [v for v in range(Sn) if all(y in Sset for y in adj[v])]
    nbm = [sum(1 << y for y in adj[x]) for x in range(nv)]
    memo = {}; tot = 0; ncf = 0
    for k in range(Sn // 2 + 1):
        for mu in itertools.combinations(SE, k):
            cov = [x for e in mu for x in e]
            if len(set(cov)) < len(cov): continue
            Lp = [v for v in range(Sn) if v not in cov]
            if any(v in hubs for v in Lp): continue
            if not acyclic(Sn, [e for e in SE if e not in mu]): continue
            W = set()
            for v in Lp:
                outs = [y for y in adj[v] if y not in Sset]; assert len(outs) == 1
                W.add(outs[0])
            assert len(W) == len(Lp)
            mask = ((1 << nv) - 1) & ~sum(1 << x for x in Sset | W)
            tot += pm_dp(nbm, mask, memo); ncf += 1
    assert ncf == len(fr.confs)
    return tot

# ------------------------------------------------------------------ main
def main():
    t0 = time.time()
    frs = frames()
    if FRAME_FILTER: frs = [f for f in frs if FRAME_FILTER in f.name]
    print(f"mode {MODE}; frames {len(frs)} ({'all theta L' if FULL_THETA else 'theta orbit representatives'}, "
          f"{'every A (bitmask order)' if ALL_A else 'allowed A'}); members {len(MEMS)}", flush=True)
    tot_glue = 0; tot_combo = 0; tot_combo_nonempty = 0; worst = (-1.0, None); over = []
    tot_terms_evals = 0; nval = 0
    for fr in frs:
        cs = combos(fr)
        ftot = 0
        for ks in cs:
            tot_combo += 1
            n = fr.r + sum(MEMS[k].n for k in ks); bound = 2 ** ((n - 2) // 3)
            tc = time.time(); cnt = 0; mx = -1; nover = 0
            for q in glue(fr, ks):
                cnt += 1
                if COUNT_ONLY: continue
                val = leaf_value(fr, ks, q)
                tot_terms_evals += len(fr.terms)
                if VALIDATE and (cnt - 1) % VALIDATE == 0:
                    dv = direct_value(fr, ks, q); nval += 1
                    assert dv == val, f"leaf value {val} != direct {dv} in {fr.name} {ks} {q}"
                if val > mx: mx = val
                if val > bound:
                    nover += 1
                    if len(over) < 50: over.append((fr.name, ks, list(q), val, bound))
                if val / bound > worst[0]: worst = (val / bound, (fr.name, ks, n, val, bound))
            if cnt: tot_combo_nonempty += 1
            ftot += cnt
            desc = "+".join(f"E{k}({MEMS[k].n},{MEMS[k].defi})" for k in ks)
            extra = "" if COUNT_ONLY else f", max expansion sum {mx} (bound {bound}), over bound {nover}"
            print(f"  {fr.name}  {desc} n={n}: {cnt} gluings{extra}  ({time.time() - tc:.1f}s)", flush=True)
        tot_glue += ftot
        print(f"{fr.name}: r={fr.r} m={fr.m} g={fr.g} confs={len(fr.confs)} terms={len(fr.terms)} "
              f"combos={len(cs)} gluings={ftot}  ({time.time() - t0:.0f}s)", flush=True)
    print()
    print(f"frames {len(frs)}; frame-combination pairs {tot_combo} ({tot_combo_nonempty} with gluings); "
          f"TOTAL gluings {tot_glue}")
    if not COUNT_ONLY:
        print(f"term evaluations {tot_terms_evals}; validated leaves {nval}")
        print(f"worst expansion sum / bound = {worst[0]:.4f}  {worst[1]}")
        print(f"gluings with expansion sum > bound: {len(over) if len(over) < 50 else '>= 50'}")
        for o in over[:20]: print("   OVER", o)
    print(f"time {time.time() - t0:.0f}s")

if __name__ == "__main__":
    main()
