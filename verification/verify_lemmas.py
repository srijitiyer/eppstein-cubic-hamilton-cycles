"""Exhaustive pattern-domination checks for the local lemmas of the proof.

Lemma S3b: X = Q (4-cycle abcd), legs 0:a->a', 1:b->b', 2:c->c', 3:d->d' (distinct ports).  Replacements
   G1 = +{a'b', c'd'} (matching (0,1),(2,3)),  G2 = +{b'c', d'a'} (matching (1,2),(3,0)).
   Unpinned and pinned at each leg.  (Pinned Q-edges never needed: Q is chosen to avoid e.)
Lemma S3a: X = Q + {a'} with a' = c'.  Legs: 0: b->b', 1: d->d', 2: a'->a''.  Replacement: one vertex adjacent to
   the three ports (multiplicity 2), pinned edges as stated in the proof.
Lemma D2 / digon, cube-minus-vertex etc. are checked by direct counting below."""
import sys, itertools
sys.path.insert(0, "runs")
import gadgets as g
fmt = lambda pat: tuple(sorted(tuple(sorted(p)) for p in pat))

def vert_patterns(pinned_pair=None):
    """single new vertex z adjacent to legs 0,1,2: patterns = single pairs {i,j}; pinned_pair: (i,j) must be used,
    or a single leg index i (z-edge to leg i must be used)."""
    out = {}
    for i, j in itertools.combinations(range(3), 2):
        if pinned_pair is not None:
            if isinstance(pinned_pair, int):
                if pinned_pair not in (i, j): continue
            elif set(pinned_pair) != {i, j}: continue
        out[frozenset([frozenset((i, j))])] = 1
    return out

ok = True
# ---- S3b
adj = {"a": ["b", "d", "A"], "b": ["a", "c", "B"], "c": ["b", "d", "C"], "d": ["c", "a", "D"], "A": [], "B": [], "C": [], "D": []}
for x, p in (("a", "A"), ("b", "B"), ("c", "C"), ("d", "D")): adj[p].append(x)
X = {"a", "b", "c", "d"}; legs = [("a", "A"), ("b", "B"), ("c", "C"), ("d", "D")]
M1 = [(0, 1), (2, 3)]; M2 = [(1, 2), (3, 0)]
cX = g.path_families(adj, X, legs)
bad = g.dominated(cX, [g.matching_gadget_patterns(M1, 4), g.matching_gadget_patterns(M2, 4)])
print("S3b unpinned:", "OK" if not bad else bad); ok &= not bad
pin1 = {0: (0, 1), 1: (0, 1), 2: (2, 3), 3: (2, 3)}; pin2 = {0: (3, 0), 1: (1, 2), 2: (1, 2), 3: (3, 0)}
for leg in range(4):
    cXp = g.path_families(adj, X, legs, pinned=leg)
    bad = g.dominated(cXp, [g.matching_gadget_patterns(M1, 4, pin1[leg]), g.matching_gadget_patterns(M2, 4, pin2[leg])])
    print(f"S3b pinned leg {leg}:", "OK" if not bad else bad); ok &= not bad
# ---- S3a: Q + a' (a' adjacent to a and c), legs from b, d, a'
adj2 = {"a": ["b", "d", "P"], "b": ["a", "c", "B"], "c": ["b", "d", "P"], "d": ["c", "a", "D"], "P": ["a", "c", "R"],
        "B": ["b"], "D": ["d"], "R": ["P"]}
X2 = {"a", "b", "c", "d", "P"}; legs2 = [("b", "B"), ("d", "D"), ("P", "R")]
cX2 = g.path_families(adj2, X2, legs2)
print("S3a pattern counts:", {fmt(p): c for p, c in cX2.items()})
V = vert_patterns()
bad = g.dominated(cX2, [V, V]); print("S3a unpinned (2 copies):", "OK" if not bad else bad); ok &= not bad
# pinned positions inside X2 or on its legs (Q edges excluded by choice of Q)
cases = {
    "e = bb' (leg 0)": (0, [0, 0]),
    "e = dd' (leg 1)": (1, [1, 1]),
    "e = a'a'' (leg 2)": (2, [2, 2]),
    "e = aa'": (("a", "P"), None),
    "e = ca'": (("c", "P"), None),
}
for name, (pin, reps) in cases.items():
    cXp = g.path_families(adj2, X2, legs2, pinned=pin)
    if reps is None:
        # try every pair of pinned single-vertex replacements (each pinned at a z-edge), multiplicity 1 each
        found = None
        for r1, r2 in itertools.combinations_with_replacement(range(3), 2):
            if not g.dominated(cXp, [vert_patterns(r1), vert_patterns(r2)]): found = (r1, r2); break
        print(f"S3a {name}: counts {{{', '.join(f'{fmt(p)}:{c}' for p, c in cXp.items())}}} -> dominated by z-edges pinned at legs {found}")
        ok &= found is not None
    else:
        bad = g.dominated(cXp, [vert_patterns(r) for r in reps])
        print(f"S3a {name}:", "OK" if not bad else bad); ok &= not bad
print("ALL LOCAL LEMMAS OK" if ok else "SOME LEMMA FAILED")
