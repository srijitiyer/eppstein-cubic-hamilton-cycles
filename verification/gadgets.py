"""Gadget (multipole) pattern counts for Hamilton cycles in cubic graphs.

A gadget X is a vertex set of G with legs = edges from X to outside vertices ("ports").  A Hamilton cycle of G meets X in
a family of vertex-disjoint paths covering X, each path starting and ending with a leg.  Its PATTERN is the perfect
matching it induces on the set of used legs.  c_X(pattern) = number of path families realizing it (optionally through a
pinned edge).  If gadgets Y_1..Y_t on the same ports satisfy  c_X(pi) <= sum_i c_{Y_i}(pi)  for every pattern pi, then
h(G, e) <= sum_i h(G_i, e_i), where G_i = (G - X) + Y_i, whatever the outside graph is.
"""
import itertools, collections

def path_families(Gadj, X, legs, pinned=None):
    """Gadj: dict vertex->neighbours (whole graph); X: set of gadget vertices; legs: list of (x, port) pairs, the edges
    leaving X (a port may appear twice).  Returns Counter: pattern -> count, where a pattern is a frozenset of frozenset
    pairs of leg indices.  pinned: an edge (u,v) inside X or a leg (x,port) that must be used."""
    X = set(X)
    leg_at = collections.defaultdict(list)
    for i, (x, p) in enumerate(legs): leg_at[x].append(i)
    out = collections.Counter()
    order = sorted(X, key=str)
    # enumerate: choose the set of used legs (even size >= 2), then count perfect "path covers" of X whose endpoints are
    # exactly the legs' inner ends, by DFS growing paths.
    nlegs = len(legs)
    for k in range(2, nlegs + 1, 2):
        for used in itertools.combinations(range(nlegs), k):
            used = list(used)
            # each used leg contributes one path end at its inner vertex
            ends = collections.Counter(legs[i][0] for i in used)
            # a vertex can be the end of at most 2 path-ends (a single-vertex path uses 2 legs at that vertex)
            if any(c > 2 for c in ends.values()): continue
            # DFS: build paths starting from the first unused-start leg
            used_set = set(used)
            res = collections.Counter()
            def grow(pairs, covered, remaining_legs, cur_path_start_leg, cur_v, edges_used):
                # currently extending a path that started at leg cur_path_start_leg, now at vertex cur_v
                # option 1: end the path here via one of the remaining legs at cur_v
                for li in list(remaining_legs):
                    if legs[li][0] == cur_v:
                        rl = remaining_legs - {li}
                        np_ = pairs + [frozenset((cur_path_start_leg, li))]
                        if not rl:
                            if len(covered) == len(X):
                                eu = edges_used | {("leg", cur_path_start_leg), ("leg", li)}
                                res[(frozenset(np_), frozenset(eu))] += 1
                        else:
                            start = min(rl)
                            v0 = legs[start][0]
                            if v0 in covered: continue
                            grow(np_, covered | {v0}, rl - {start}, start, v0, edges_used | {("leg", cur_path_start_leg), ("leg", li)})
                # option 2: continue to an uncovered neighbour inside X
                for w in Gadj[cur_v]:
                    if w in X and w not in covered:
                        grow(pairs, covered | {w}, remaining_legs, cur_path_start_leg, w,
                             edges_used | {frozenset((cur_v, w))})
            start = used[0]
            v0 = legs[start][0]
            grow([], {v0}, set(used[1:]), start, v0, frozenset())
            for (pat, eu), c in res.items():
                if pinned is not None:
                    pe = ("leg", pinned) if isinstance(pinned, int) else frozenset(pinned)
                    if pe not in eu: continue
                out[pat] += c
    return out

def matching_gadget_patterns(pairs_of_legs, nlegs, pinned_pair=None):
    """Replacement Y = new edges joining the far ports of the given leg pairs (each new edge = merge of two legs).
    Realized patterns: any NONEMPTY subset S of the new edges -> pattern S (each used new edge connects its two legs).
    pinned_pair: a pair that must be used."""
    out = collections.Counter()
    P = [frozenset(p) for p in pairs_of_legs]
    for r in range(1, len(P) + 1):
        for S in itertools.combinations(P, r):
            if pinned_pair is not None and frozenset(pinned_pair) not in S: continue
            out[frozenset(S)] += 1
    return out

def dominated(cX, cYs):
    """Check c_X(pi) <= sum_i c_{Y_i}(pi) for all pi."""
    bad = {}
    for pi, c in cX.items():
        s = sum(cy.get(pi, 0) for cy in cYs)
        if c > s: bad[pi] = (c, s)
    return bad
