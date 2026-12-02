"""Audit of the exhaustive base cases E(16), ..., E(22) (program hc_exhaustive.c).

E(n) is the maximum number of Hamilton cycles of a simple cubic graph on n vertices.  hc_exhaustive.c enumerates
chord diagrams (the cycle 0..n-1 plus a perfect matching of chords, no chord between cycle neighbours), keeping
the lexicographically least diagram of every dihedral orbit, and prints per job:
    n=.. job=j/J canonical=.. orbit_sum=.. maxh=.. mismatches=..
    best chords: ...
    hist: h:count ...

usage:
    python3 base_cases_audit.py SOURCE [SOURCE ...]          audit
    python3 base_cases_audit.py --summary OUT SOURCE [...]   also write a short summary of the runs to OUT
A SOURCE is a directory with the job outputs (files n20_job*.out, n20c_job*.out, n22_job*.out, n*_check.out),
or a summary file written by --summary (lines "[label] n=.. job=.. ...").

Checks:
 1. per run family: the jobs 0..J-1 are each present once; totals of canonical diagrams, orbit sums and
    mismatches; merged histogram (its total must equal the canonical total); maximum h;
 2. A003436(n), the number of perfect matchings of K_n avoiding the n cycle edges, in two independent ways
    (inclusion-exclusion over the matchings of C_n; a transfer recursion along the cycle), and by brute force
    for n <= 12.  The orbit sum of a complete run must equal it;
 3. the number of dihedral orbits of chord diagrams, by Burnside's lemma (the fixed diagrams of each non-identity
    rotation and reflection are counted by a memoised search).  The canonical total must equal it;
 4. the extremal diagrams printed by the jobs are rebuilt, checked to be simple and cubic, and their Hamilton
    cycles recounted by a separate depth-first search.
Exact integer arithmetic throughout.  Single core; about a minute.
"""
import os, re, sys
from collections import defaultdict
from math import comb

HEAD = re.compile(r"^(?:\[(?P<label>[\w-]+)\]\s*)?n=(?P<n>\d+) job=(?P<job>\d+)/(?P<njobs>\d+) "
                  r"canonical=(?P<canon>\d+) orbit_sum=(?P<orb>\d+) maxh=(?P<maxh>-?\d+) mismatches=(?P<mis>\d+)")
FNAME = re.compile(r"^(n\d+c?)_(job\d+|check)\.out$")

# ---------------------------------------------------------------- reading the job outputs
def parse_block(lines, label, runs):
    """lines: the lines of one job output (headline, optional best chords, optional hist)"""
    m = HEAD.match(lines[0].strip())
    if not m: return
    d = {k: int(v) for k, v in m.groupdict().items() if k != "label"}
    d["label"] = m.group("label") or label
    d["best"] = None; d["hist"] = None
    for ln in lines[1:]:
        ln = ln.strip()
        ln = re.sub(r"^\[[\w-]+\]\s*", "", ln)
        if ln.startswith("best chords:"):
            d["best"] = [tuple(map(int, c.split("-"))) for c in ln.split(":", 1)[1].split()]
        elif ln.startswith("hist:"):
            d["hist"] = {int(a): int(b) for a, b in (t.split(":") for t in ln.split(":", 1)[1].split())}
    runs[d["label"]].append(d)

def load(sources):
    runs = defaultdict(list)
    for src in sources:
        if os.path.isdir(src):
            for f in sorted(os.listdir(src)):
                m = FNAME.match(f)
                if not m: continue
                label = m.group(1) + ("_check" if m.group(2) == "check" else "")
                with open(os.path.join(src, f)) as fh: lines = fh.read().splitlines()
                if lines: parse_block(lines, label, runs)
        else:
            with open(src) as fh: lines = fh.read().splitlines()
            idx = [i for i, ln in enumerate(lines) if HEAD.match(ln.strip())]
            for a, b in zip(idx, idx[1:] + [len(lines)]):
                lab = HEAD.match(lines[a].strip()).group("label")
                block = [lines[a]] + [ln for ln in lines[a + 1:b] if ln.strip().startswith(f"[{lab}] best") or
                                      ln.strip().startswith(f"[{lab}] hist")]
                parse_block(block, lab, runs)
    return runs

# ---------------------------------------------------------------- A003436 in two ways
def pm_complete(m):
    """number of perfect matchings of K_m (m even): (m-1)!!"""
    r = 1
    for k in range(m - 1, 0, -2): r *= k
    return r

def cycle_matchings(n, k):
    """number of k-edge matchings of the cycle C_n (n >= 3)"""
    if k == 0: return 1
    if 2 * k > n: return 0
    q, r = divmod(n * comb(n - k, k), n - k)
    assert r == 0
    return q

def a003436_ie(n):
    """inclusion-exclusion over the set of cycle edges used"""
    return sum((-1) ** k * cycle_matchings(n, k) * pm_complete(n - 2 * k) for k in range(n // 2 + 1))

def a003436_transfer(n):
    """process the vertices 0..n-1 in cyclic order; each vertex opens a chord or closes an open one.
    state (k, a, z): k open vertices; a = the previous vertex is open; z = vertex 0 is open.
    Forbidden: closing with the previous vertex, and closing vertex n-1 with vertex 0."""
    st = {(2, 1, 1): 1}                      # vertex 0 opens; vertex 1 cannot close with 0, so it opens too
    for v in range(2, n):
        last = v == n - 1; new = defaultdict(int)
        for (k, a, z), c in st.items():
            if not last: new[(k + 1, 1, z)] += c                      # open
            if z and not last: new[(k - 1, 0, 0)] += c                # close with vertex 0
            others = k - z - a                                        # close with another open vertex
            if others > 0: new[(k - 1, 0, z)] += c * others
        st = new
    return sum(c for (k, a, z), c in st.items() if k == 0)

def a003436_brute(n):
    def rec(free):
        if not free: return 1
        v = free[0]; t = 0
        for u in free[1:]:
            d = (u - v) % n
            if min(d, n - d) >= 2: t += rec([w for w in free if w != v and w != u])
        return t
    return rec(list(range(n)))

# ---------------------------------------------------------------- Burnside
def fixed_diagrams(n, g):
    """number of chord diagrams (perfect matchings avoiding cycle edges) invariant under the permutation g"""
    full = (1 << n) - 1; memo = {}
    def ok(a, b):
        d = (a - b) % n
        return min(d, n - d) >= 2
    def rec(mask):
        if mask == full: return 1
        if mask in memo: return memo[mask]
        v = ((mask + 1) & ~mask).bit_length() - 1; tot = 0
        for u in range(n):
            if u == v or (mask >> u) & 1 or not ok(v, u): continue
            add = 0; seen = set(); x, y = v, u; good = True
            while True:                                   # the orbit of the chord {v,u} under <g>
                c = (min(x, y), max(x, y))
                if c in seen: break
                seen.add(c)
                if not ok(x, y) or (mask >> x) & 1 or (mask >> y) & 1 or (add >> x) & 1 or (add >> y) & 1:
                    good = False; break
                add |= (1 << x) | (1 << y); x, y = g[x], g[y]
            if good: tot += rec(mask | add)
        memo[mask] = tot; return tot
    return rec(0)

def dihedral_orbits(n, total):
    """Burnside: (1/2n) * sum over the dihedral group of the fixed diagrams; the identity contributes `total`"""
    s = total
    for r in range(n):
        for refl in (0, 1):
            if r == 0 and refl == 0: continue
            g = [((r - x) % n) if refl else ((x + r) % n) for x in range(n)]
            s += fixed_diagrams(n, g)
    q, rem = divmod(s, 2 * n)
    assert rem == 0, "Burnside sum not divisible by 2n"
    return q

# ---------------------------------------------------------------- recount extremal diagrams
def diagram_graph(n, chords):
    adj = [set() for _ in range(n)]
    for i in range(n): adj[i].add((i + 1) % n); adj[(i + 1) % n].add(i)
    for a, b in chords:
        assert b not in adj[a], "chord parallel to a cycle edge or repeated"
        adj[a].add(b); adj[b].add(a)
    assert all(len(s) == 3 for s in adj), "not cubic (chords are not a perfect matching)"
    return [sorted(s) for s in adj]

def hamilton_cycles(adj):
    """DFS from vertex 0 over Hamilton paths that close up; each cycle is found twice (two directions)"""
    n = len(adj); vis = [False] * n; vis[0] = True; cnt = 0
    def dfs(v, depth):
        nonlocal cnt
        if depth == n:
            if 0 in adj[v]: cnt += 1
            return
        for w in adj[v]:
            if not vis[w]:
                vis[w] = True; dfs(w, depth + 1); vis[w] = False
    dfs(0, 1)
    assert cnt % 2 == 0
    return cnt // 2

# ---------------------------------------------------------------- main
def main(argv):
    summary_out = None
    if argv and argv[0] == "--summary": summary_out = argv[1]; argv = argv[2:]
    if not argv: print(__doc__); return 1
    runs = load(argv); ok_all = True
    A = {}
    print("A003436(n) = perfect matchings of K_n avoiding the n cycle edges")
    for n in range(4, 23, 2):
        ie, tr = a003436_ie(n), a003436_transfer(n)
        br = a003436_brute(n) if n <= 12 else None
        agree = ie == tr and (br is None or br == ie)
        ok_all &= agree; A[n] = ie
        print(f"  n={n:2d}: inclusion-exclusion {ie}, transfer {tr}" + (f", brute force {br}" if br is not None else "")
              + ("" if agree else "  DISAGREE"))
    print()
    E = {4: 3, 6: 6, 8: 6, 10: 12, 12: 16, 14: 24}
    for n in range(16, 23, 2): E[n] = 2 ** (n // 3)
    burn = {}
    summary = []
    for label in sorted(runs, key=lambda s: (int(re.match(r"n(\d+)", s).group(1)), s)):
        jobs = runs[label]; n = jobs[0]["n"]; J = jobs[0]["njobs"]
        assert all(d["n"] == n and d["njobs"] == J for d in jobs), f"{label}: mixed n or job counts"
        idx = sorted(d["job"] for d in jobs)
        complete = idx == list(range(J))
        canon = sum(d["canon"] for d in jobs); orb = sum(d["orb"] for d in jobs)
        mis = sum(d["mis"] for d in jobs); mx = max(d["maxh"] for d in jobs)
        hist = defaultdict(int); hist_ok = True
        for d in jobs:
            if d["hist"] is None: hist_ok = False; continue
            if sum(d["hist"].values()) != d["canon"] or max(d["hist"]) != d["maxh"]: hist_ok = False
            for h, c in d["hist"].items(): hist[h] += c
        if n not in burn: burn[n] = dihedral_orbits(n, A[n])
        orb_ok = orb == A[n]; canon_ok = canon == burn[n]; max_ok = mx == E[n]
        good = complete and orb_ok and canon_ok and max_ok and mis == 0
        ok_all &= good
        print(f"[{label}] n={n}: jobs {len(jobs)}/{J} {'complete' if complete else 'INCOMPLETE ' + str(idx)}")
        print(f"   canonical diagrams {canon}; Burnside orbit count {burn[n]}  -> {'equal' if canon_ok else 'DIFFERENT'}")
        print(f"   orbit sum {orb}; A003436({n}) = {A[n]}  -> {'equal' if orb_ok else 'DIFFERENT'}")
        print(f"   max h {mx}; 2^floor(n/3) = {2 ** (n // 3)}" + ("" if n >= 16 else f"; known E({n}) = {E[n]}")
              + f"  -> {'equal' if max_ok else 'DIFFERENT'}")
        print(f"   mismatches {mis}" + ("" if not hist else f"; per-job histograms {'consistent' if hist_ok else 'INCONSISTENT'}"
                                         f"; diagrams attaining the max: {hist.get(mx, 0)}"))
        best_lines = []
        for d in sorted(jobs, key=lambda d: d["job"]):
            if d["maxh"] == mx and d["best"]:
                h = hamilton_cycles(diagram_graph(n, d["best"]))
                ok_all &= h == mx
                best_lines.append((d["job"], d["best"], h))
        if best_lines:
            j, ch, h = best_lines[0]
            print(f"   extremal diagram (job {j}): chords {' '.join(f'{a}-{b}' for a, b in ch)}; recounted h = {h}"
                  + (f" (all {len(best_lines)} printed maximisers recounted, all = {mx})" if all(x[2] == mx for x in best_lines) else " MISMATCH"))
        summary.append((label, n, J, jobs, canon, orb, mx, mis, hist, best_lines))
        print()
    print("ALL CHECKS PASSED" if ok_all else "SOME CHECK FAILED")
    if summary_out:
        with open(summary_out, "w") as fh:
            fh.write("# Runs of hc_exhaustive.c: one headline per job, then totals; checked by base_cases_audit.py\n")
            for label, n, J, jobs, canon, orb, mx, mis, hist, best_lines in summary:
                both = label.endswith("_check") or re.fullmatch(r"n\d+c", label)
                mode = "both counts (A) and (B) on every diagram, check=1" if both else "count (A) only, check=0"
                fh.write(f"\n# {label}: n={n}, {J} job{'s' if J > 1 else ''}, {mode}\n")
                for d in sorted(jobs, key=lambda d: d["job"]):
                    fh.write(f"[{label}] n={n} job={d['job']}/{J} canonical={d['canon']} orbit_sum={d['orb']} "
                             f"maxh={d['maxh']} mismatches={d['mis']}\n")
                    if d["maxh"] == mx and d["best"]:
                        fh.write(f"[{label}] best chords: {' '.join(f'{a}-{b}' for a, b in d['best'])}\n")
                fh.write(f"# total: canonical={canon} orbit_sum={orb} (A003436={A[n]}) maxh={mx} mismatches={mis}\n")
                if hist:
                    fh.write("# merged hist: " + " ".join(f"{h}:{c}" for h, c in sorted(hist.items())) + "\n")
    return 0 if ok_all else 1

if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
