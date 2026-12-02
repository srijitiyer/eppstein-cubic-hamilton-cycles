"""Independent re-implementation of the Theorem B finite-family check (no project code).
Families come from the proof text: core H[S] + stubs (edges leaving S) landing in a disjoint union of r copies
of K2 / C6 / J (1 <= r <= #stubs), every copy hit.  Keep simple, connected, max deg <= 3, girth >= 5.
Exact test: phi(H) <= alpha^{-1}  <=>  pm(H)^3 <= 2^{k-1},  k = e - v/2.
Also reports counts per family so they can be compared with runs/bstar_families2.py."""
import itertools, sys, time, collections

def K2(): return 2, [(0, 1)]
def C6(): return 6, [(i, (i + 1) % 6) for i in range(6)]
def Jg():  # theta(3,3,3): a=0, b=1, paths 0-x-y-1
    E = []; nxt = 2
    for i in range(3):
        x, y = nxt, nxt + 1; nxt += 2; E += [(0, x), (x, y), (y, 1)]
    return 8, E
COMP = {"C6": C6(), "J": Jg(), "K2": K2()}   # sorted names as in combinations_with_replacement(sorted(...))

def build(core_n, core_edges, stub_src, comps, ends_local):
    """vertices: core 0..core_n-1, then components consecutively"""
    adj = collections.defaultdict(set); off = core_n; nv = core_n
    E = list(core_edges)
    offsets = []
    for c in comps:
        k, ce = COMP[c]; offsets.append(off)
        E += [(off + a, off + b) for a, b in ce]; off += k
    nv = off
    for s, (ci, loc) in zip(stub_src, ends_local):
        E.append((s, offsets[ci] + loc))
    Es = set()
    for a, b in E:
        key = (min(a, b), max(a, b))
        if key in Es: return None
        Es.add(key)
    for a, b in Es: adj[a].add(b); adj[b].add(a)
    if any(len(adj[v]) > 3 for v in range(nv)): return None
    return nv, Es, adj

def connected(nv, adj):
    seen = {0}; st = [0]
    while st:
        x = st.pop()
        for y in adj[x]:
            if y not in seen: seen.add(y); st.append(y)
    return len(seen) == nv

def girth5(nv, adj):
    # a 3- or 4-cycle through s exists iff two neighbours of s are adjacent (triangle) or some x != s is adjacent
    # to two distinct neighbours of s (4-cycle); every short cycle passes through some s.
    for s in range(nv):
        N1 = adj[s]
        for a in N1:
            if adj[a] & N1: return False
        seen = set()
        for a in N1:
            for x in adj[a]:
                if x == s: continue
                if x in seen: return False
                seen.add(x)
    return True

def pm(nv, adj):
    nb = [0] * nv
    for v in range(nv):
        for w in adj[v]: nb[v] |= 1 << w
    memo = {}
    def rec(mask):
        if not mask: return 1
        if mask in memo: return memo[mask]
        # branch on highest set bit (different from the project's choice)
        i = mask.bit_length() - 1
        rest = mask ^ (1 << i); c = nb[i] & rest; t = 0
        while c:
            j = c.bit_length() - 1; c ^= 1 << j
            t += rec(rest ^ (1 << j))
        memo[mask] = t; return t
    return rec((1 << nv) - 1)

def exceptional(nv, Es, adj):
    degs = sorted(len(adj[v]) for v in range(nv))
    if nv == 2: return True
    if nv == 6 and degs == [2] * 6: return True       # connected 2-regular on 6 vertices = C6
    if nv == 8 and len(Es) == 9 and degs == [2] * 6 + [3, 3]:
        a, b = [v for v in range(nv) if len(adj[v]) == 3]
        # theta(3,3,3): removing a and b leaves three K2's each joined to a and b
        rest = [v for v in range(nv) if v not in (a, b)]
        if all(len(adj[v] & {a, b}) == 1 for v in rest): return True
    return False

def family(name, core_n, core_edges, stubs):
    stub_src = [c for c, k in stubs for _ in range(k)]; m = len(stub_src)
    cnt = 0; cnt_even = 0; viol = []; tight = 0; worst = (0, None); t0 = time.time()
    for r in range(1, m + 1):
        for comps in itertools.combinations_with_replacement(sorted(COMP), r):
            slots = [(ci, loc) for ci, c in enumerate(comps) for loc in range(COMP[c][0])]
            for ends in itertools.product(slots, repeat=m):
                if len({ci for ci, _ in ends}) != r: continue
                B = build(core_n, core_edges, stub_src, comps, ends)
                if B is None: continue
                nv, Es, adj = B
                if not connected(nv, adj) or not girth5(nv, adj): continue
                cnt += 1
                if nv % 2: continue
                cnt_even += 1
                k = len(Es) - nv // 2
                p = pm(nv, adj)
                lhs, rhs = p ** 3, 2 ** (k - 1)
                ratio = p / 2 ** ((k - 1) / 3)
                if ratio > worst[0]: worst = (ratio, comps)
                if lhs > rhs and not exceptional(nv, Es, adj): viol.append((comps, ends, p, k))
                if lhs == rhs: tight += 1
    print(f"{name}: {cnt} graphs ({cnt_even} even), max pm/alpha^(k-1) = {worst[0]:.4f} at {worst[1]}, tight(=) {tight}, "
          f"violations {len(viol)} ({time.time()-t0:.0f}s)", flush=True)
    for v in viol[:5]: print("   VIOLATION", v)
    return viol

if __name__ == "__main__":
    V = []
    # core labels: 0,1,... ; stubs listed per core vertex
    V += family("F2   core x-y1 (x:1, y1:2)", 2, [(0, 1)], [(0, 1), (1, 2)])
    V += family("F3a1 core x1-x2 (1,1)", 2, [(0, 1)], [(0, 1), (1, 1)])
    V += family("F3c1 core x1-x2-x3-x4 (x1:1, x4:1)", 4, [(0, 1), (1, 2), (2, 3)], [(0, 1), (3, 1)])
    V += family("F3c2 core y-x1-x2-x3 (y:2, x3:1)", 4, [(0, 1), (1, 2), (2, 3)], [(0, 2), (3, 1)])
    V += family("F3a2 core y-x1-x2-z (y:2, z:2)", 4, [(0, 1), (1, 2), (2, 3)], [(0, 2), (3, 2)])
    print("TOTAL violations:", len(V))
