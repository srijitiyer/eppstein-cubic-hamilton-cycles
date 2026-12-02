"""Automated reducibility check for the pinned-edge bound  h(G,e) <= 2^{n/3}  (real exponent).

For a simple cubic graph G and an edge e we look for ONE applicable rule:
  R0  G disconnected or has a bridge (h = 0)
  R1  2-edge-cut (product of closures)
  R2  triangle in a 3-edge-connected G (contraction, exact)
  R3  G triangle-free and G - e has no 4-cycle  (Araujo-Balogh-Wang + Alon-Friedland: h <= 2^{(n-1)/3})
  RG  gadget reduction: a vertex set X (built from 4-cycles / ladders avoiding e, possibly with neighbours) and a
      multiset of replacements Y_i (matchings on the legs = new edges between ports, dumbbells = 2 new vertices, or a
      new vertex + matching) such that every resulting graph G_i is SIMPLE cubic, every FEASIBLE pattern of X is
      dominated (pinned version if e lies in X or on a leg), and  sum_i 2^{(|Y_i| - |X|)/3} <= 1.
A pattern is infeasible if one of its paths joins two legs at the same port (it would close a short cycle).
"""
import sys, itertools, collections
sys.path.insert(0, "runs")
import networkx as nx
import gadgets as g

def legs_of(G, X):
    return [(x, p) for x in sorted(X, key=str) for p in G[x] if p not in X]

def feasible(pattern, legs):
    for pair in pattern:
        i, j = tuple(pair)
        if legs[i][1] == legs[j][1]: return False
    return True

def replacement_library(legs):
    """Candidate replacements on the given legs.  Each item: (name, nverts, kind, data)
    kind 'match': data = list of leg pairs joined by new edges (all legs must be covered).
    kind 'dumb' : data = (A, B) two pairs of legs; new p~ports(A), q~ports(B), p~q (4 legs only).
    kind 'vert' : data = (T, pairs) new vertex z ~ ports of the 3 legs in T, remaining legs matched by pairs."""
    m = len(legs); idx = list(range(m)); out = []
    def perfect_matchings(s):
        if not s: yield []; return
        a = s[0]
        for b in s[1:]:
            rest = [x for x in s if x not in (a, b)]
            for pm in perfect_matchings(rest): yield [(a, b)] + pm
    if m % 2 == 0:
        for pm in perfect_matchings(idx): out.append(("match" + str(pm), 0, "match", pm))
        if m == 4:
            for pm in perfect_matchings(idx):
                A, B = pm
                out.append(("dumb" + str(pm), 2, "dumb", (A, B)))
    else:
        for T in itertools.combinations(idx, 3):
            rest = [x for x in idx if x not in T]
            for pm in perfect_matchings(rest): out.append(("vert" + str(T) + str(pm), 1, "vert", (T, pm)))
    return out

def repl_patterns(kind, data, m):
    """Patterns realized by the replacement; returns list of (pattern, set_of_replacement_edges_used)."""
    res = []
    if kind == "match":
        P = [frozenset(p) for p in data]
        for r in range(1, len(P) + 1):
            for S in itertools.combinations(P, r):
                res.append((frozenset(S), frozenset(("new",) + tuple(sorted(p)) for p in S)))
    elif kind == "dumb":
        A, B = data
        for i in A:
            for j in B:
                res.append((frozenset([frozenset((i, j))]), frozenset([("leg", i), ("leg", j), ("pq",)])))
        res.append((frozenset([frozenset(A), frozenset(B)]), frozenset([("leg", x) for x in A + B])))
    elif kind == "vert":
        T, pm = data
        P = [frozenset(p) for p in pm]
        for a, b in itertools.combinations(T, 2):
            base = frozenset((a, b))
            for r in range(0, len(P) + 1):
                for S in itertools.combinations(P, r):
                    res.append((frozenset([base] + list(S)),
                                frozenset([("leg", a), ("leg", b)] + [("new",) + tuple(sorted(p)) for p in S])))
    return res

def build_reduced(G, X, legs, kind, data):
    H = G.copy(); H.remove_nodes_from(X)
    ports = [p for _, p in legs]
    newedges = []
    if kind == "match":
        for a, b in data: newedges.append((ports[a], ports[b]))
    elif kind == "dumb":
        (a1, a2), (b1, b2) = data
        p, q = ("NEWp",), ("NEWq",)
        newedges += [(p, ports[a1]), (p, ports[a2]), (q, ports[b1]), (q, ports[b2]), (p, q)]
    elif kind == "vert":
        T, pm = data
        z = ("NEWz",)
        newedges += [(z, ports[t]) for t in T] + [(ports[a], ports[b]) for a, b in pm]
    for u, v in newedges:
        if u == v or H.has_edge(u, v): return None
        H.add_edge(u, v)
    if any(d != 3 for _, d in H.degree()): return None
    return H

def try_gadget(G, X, e, max_terms=8):
    """Try to find a dominating replacement family for gadget X (pinned e if inside/leg).  Returns description or None."""
    legs = legs_of(G, X)
    m = len(legs)
    if m > 6 or len(X) >= G.number_of_nodes() - 2: return None
    adj = {v: list(G[v]) for v in G}
    ein = None
    if e[0] in X and e[1] in X: ein = tuple(e)
    else:
        for i, (x, p) in enumerate(legs):
            if {x, p} == set(e): ein = i
    cX = g.path_families(adj, X, legs, pinned=ein)
    cX = {pi: c for pi, c in cX.items() if feasible(pi, legs) and c > 0}
    if not cX: return ("empty", 0.0)
    cands = []
    for name, nv, kind, data in replacement_library(legs):
        H = build_reduced(G, X, legs, kind, data)
        if H is None: continue
        pats = repl_patterns(kind, data, m)
        w = 2 ** ((nv - len(X)) / 3)
        # choose the pinned edge for this replacement: if e outside, any pattern counts; else try each replacement edge
        if ein is None:
            cnt = collections.Counter(p for p, _ in pats)
            cands.append((name, w, cnt))
        else:
            edges_used = set().union(*(u for _, u in pats)) if pats else set()
            for pe in edges_used:
                cnt = collections.Counter(p for p, u in pats if pe in u)
                cands.append((name + "|pin" + str(pe), w, cnt))
    # integer cover: greedy + small exhaustive search
    pis = list(cX)
    best = None
    def search(i, chosen, w, need):
        nonlocal best
        if best is not None and w >= best[0] - 1e-12: return
        if all(v <= 0 for v in need.values()):
            best = (w, list(chosen)); return
        if len(chosen) >= max_terms or i >= len(cands): return
        # pick the first unmet pattern, branch on candidates covering it
        pi = next(p for p in pis if need[p] > 0)
        for j in range(len(cands)):
            name, cw, cnt = cands[j]
            if cnt.get(pi, 0) <= 0: continue
            if w + cw > 1 + 1e-12: continue
            need2 = dict(need)
            for p in pis: need2[p] = need[p] - cnt.get(p, 0)
            chosen.append(name); search(i + 1, chosen, w + cw, need2); chosen.pop()
    search(0, [], 0.0, {p: c for p, c in cX.items()})
    return best

def four_cycles(G):
    out = set()
    for a in G:
        for b, d in itertools.combinations(G[a], 2):
            for c in set(G[b]) & set(G[d]):
                if c != a: out.add(frozenset((a, b, c, d)))
    return [tuple(q) for q in out]

def classify(G, e, gadget_radius=2):
    n = G.number_of_nodes()
    if not nx.is_connected(G) or nx.has_bridges(G): return "R0"
    if nx.edge_connectivity(G) == 2: return "R1"
    tri = [c for c in nx.enumerate_all_cliques(G) if len(c) == 3]
    if tri:
        return "R2" if n > 4 else "base"
    H = G.copy(); H.remove_edge(*e)
    if not four_cycles(H): return "R3"
    # gadget search: 4-cycles avoiding e, then grow by adding neighbours
    Qs = [q for q in four_cycles(G) if not (e[0] in q and e[1] in q)]
    tried = set()
    for q in Qs:
        frontier = [frozenset(q)]
        for rad in range(gadget_radius + 1):
            nxt = []
            for X in frontier:
                if X in tried: continue
                tried.add(X)
                r = try_gadget(G, set(X), e)
                if r is not None: return ("RG", sorted(X, key=str), r)
                # grow by one port
                for p in sorted({p for x in X for p in G[x] if p not in X}, key=str):
                    nxt.append(X | {p})
            frontier = nxt[:12]
    return "STUCK"

def ladder_from(G, q, orient):
    """Grow a maximal ladder from the 4-cycle q in one of its two orientations.  Returns list of rungs [(t,b),...]."""
    a, b, c, d = q
    rungs = [(a, d), (b, c)] if orient == 0 else [(a, b), (d, c)]
    def ext(r_prev, r_last):
        t, bb = r_last
        tp = [x for x in G[t] if x not in r_last and x != r_prev[0]]
        bp = [x for x in G[bb] if x not in r_last and x != r_prev[1]]
        if len(tp) != 1 or len(bp) != 1: return None
        t2, b2 = tp[0], bp[0]
        if t2 == b2 or not G.has_edge(t2, b2): return None
        return (t2, b2)
    seen = set(x for r in rungs for x in r)
    for _ in range(G.number_of_nodes()):
        nr = ext(rungs[-2], rungs[-1])
        if nr is None or nr[0] in seen or nr[1] in seen: break
        rungs.append(nr); seen |= set(nr)
    for _ in range(G.number_of_nodes()):
        nr = ext(rungs[1], rungs[0])
        if nr is None or nr[0] in seen or nr[1] in seen: break
        rungs.insert(0, nr); seen |= set(nr)
    return rungs

def ordered_cycle(G, q):
    a = q[0]; nb = [x for x in G[a] if x in q]
    b, d = nb[0], nb[1]; c = next(x for x in q if x not in (a, b, d))
    return (a, b, c, d)

def classify2(G, e, max_sub=6):
    r = classify(G, e)
    if r != "STUCK": return r
    for q in four_cycles(G):
        if e[0] in q and e[1] in q: continue
        q = ordered_cycle(G, q)
        for orient in (0, 1):
            rungs = ladder_from(G, q, orient)
            L = len(rungs)
            for length in range(2, min(L, max_sub + 1) + 1):
                for s in range(0, L - length + 1):
                    X = set(x for rr in rungs[s:s + length] for x in rr)
                    res = try_gadget(G, X, e)
                    if res is not None: return ("RL", sorted(X, key=str), res)
    return "STUCK"
