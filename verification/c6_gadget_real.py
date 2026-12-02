"""6-cycle gadget C (legs at all 6 vertices, distinct ports): patterns and covers for the exact bound in the residual
class (n = 3m+2):  f*(n) = 2^m.  Replacement weights:  matching of the 6 legs (n-6): 1/4;
two new vertices z1,z2 each adjacent to 3 ports (n-4): 1/2;  dumbbell z1~z2 with 2 ports each + one matching edge (n-4): 1/2."""
import sys, itertools, collections
sys.path.insert(0, "runs")
import gadgets as g
adj = {}
V = [f"v{i}" for i in range(6)]
for i in range(6):
    adj[V[i]] = [V[(i - 1) % 6], V[(i + 1) % 6], f"P{i}"]
    adj[f"P{i}"] = [V[i]]
X = set(V); legs = [(V[i], f"P{i}") for i in range(6)]
cX = g.path_families(adj, X, legs)
fmt = lambda pat: tuple(sorted(tuple(sorted(p)) for p in pat))
print(len(cX), "patterns:", sorted((fmt(p), c) for p, c in cX.items()))

def pms(s):
    if not s: yield []; return
    a = s[0]
    for b in s[1:]:
        rest = [x for x in s if x not in (a, b)]
        for pm in pms(rest): yield [(a, b)] + pm
cands = []
for pm in pms(list(range(6))):
    cands.append(("M" + str(pm), 2 ** (-6 / 3), g.matching_gadget_patterns(pm, 6)))
for T in itertools.combinations(range(6), 3):
    if 0 not in T: continue
    U = tuple(x for x in range(6) if x not in T)
    pats = collections.Counter()
    # z1 ~ T, z2 ~ U, no edge z1z2 : each z visited by a path through two of its ports
    for a, b in itertools.combinations(T, 2):
        for c, d in itertools.combinations(U, 2):
            pats[frozenset([frozenset((a, b)), frozenset((c, d))])] += 1
    cands.append(("Z" + str(T), 2 ** (-4 / 3), pats))
for A in itertools.combinations(range(6), 2):
    for B in itertools.combinations([x for x in range(6) if x not in A], 2):
        if A > B: continue
        R = tuple(x for x in range(6) if x not in A + B)
        pats = collections.Counter()
        for i in A:
            for j in B:
                base = frozenset([frozenset((i, j))])
                pats[base] += 1
                pats[base | {frozenset(R)}] += 1
        pats[frozenset([frozenset(A), frozenset(B)])] += 1
        pats[frozenset([frozenset(A), frozenset(B), frozenset(R)])] += 1
        cands.append(("D" + str(A) + str(B), 2 ** (-4 / 3), pats))
pis = list(cX)
best = None
def search(chosen, w, need, start):
    global best
    if best is not None and w >= best[0] - 1e-12: return
    if all(v <= 0 for v in need.values()): best = (w, list(chosen)); return
    pi = next(p for p in pis if need[p] > 0)
    for j in range(len(cands)):
        name, cw, cnt = cands[j]
        if cnt.get(pi, 0) <= 0 or w + cw > 1.6: continue
        need2 = {p: need[p] - cnt.get(p, 0) for p in pis}
        chosen.append(name); search(chosen, w + cw, need2, j); chosen.pop()
search([], 0.0, dict(cX), 0)
print("best cover:", best)
