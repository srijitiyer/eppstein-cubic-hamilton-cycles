"""Mirror of the Lean base case n = 16 (lean/EppsteinBase16.lean, Milestone 9).

Lean argument: G cubic, simple, 3-edge-connected, girth >= 5, n = 16, any edge uv.
  h(G) <= pm(G) = pm(G - uv) + pm(G - u - v).
  * G - uv not in E*:  B* gives 4 pm^3 <= 2^15, pm(G - uv) <= 20.
      - G - u - v not in E*: 4 pm^3 <= 2^12, pm <= 10            -> h <= 30
      - G - u - v in E*: order 14, 19 edges -> members 20, 21      -> pm <= 12, h <= 32
  * G - uv in E*: order 16, 23 edges -> members 27, 28, 34.
      - 34: its two degree-2 vertices are adjacent (impossible: u, v not adjacent in G - uv)
      - 28: its two degree-2 vertices are at distance 3 (4-cycle through uv, impossible at girth 5)
      - 27: G = member 27 + edge between its degree-2 vertices = Moebius-Kantor GP(8,3),
            pm = 33, and the spoke matching has a disconnected complement -> h <= 32.
This script recomputes every number used, from the Lean member list (same indices as MSBStar).
"""
import os, re, sys
from functools import lru_cache

HERE = os.path.dirname(os.path.abspath(__file__))
LEAN = os.path.join(HERE, "..", "lean", "EppsteinMembersEStar.lean")


def members():
    src = open(LEAN).read()
    body = src[src.index("def MSBStar"):src.index("theorem MSBStar_length")]
    out = []
    for m in re.finditer(r"memK2|memCyc (\d+)|⟨(\d+), \[([^\]]*)\]⟩", body):
        if m.group(0) == "memK2":
            out.append((2, [(0, 1)]))
        elif m.group(0).startswith("memCyc"):
            n = int(m.group(1))
            out.append((n, [(i, (i + 1) % n) for i in range(n)]))
        else:
            es = [tuple(map(int, p)) for p in re.findall(r"\((\d+), (\d+)\)", m.group(3))]
            out.append((int(m.group(2)), es))
    return out


def adj(n, es):
    nb = [set() for _ in range(n)]
    for a, b in es:
        nb[a].add(b); nb[b].add(a)
    return nb


def pm(n, es):
    nb = [0] * n
    for a, b in es:
        nb[a] |= 1 << b; nb[b] |= 1 << a

    @lru_cache(None)
    def rec(mask):
        if mask == 0:
            return 1
        x = (mask & -mask).bit_length() - 1
        rest = mask & ~(1 << x); c = nb[x] & rest; t = 0
        while c:
            y = (c & -c).bit_length() - 1; c &= c - 1; t += rec(rest & ~(1 << y))
        return t
    return rec((1 << n) - 1)


def dist(nb, s, t):
    seen = {s}; frontier = [s]; d = 0
    while frontier:
        if t in frontier:
            return d
        d += 1
        nxt = []
        for x in frontier:
            for y in nb[x]:
                if y not in seen:
                    seen.add(y); nxt.append(y)
        frontier = nxt
    return None


def hc_count(n, es):
    nb = adj(n, es); cnt = 0; vis = [False] * n; vis[0] = True

    def dfs(v, depth):
        nonlocal cnt
        if depth == n:
            cnt += 0 in nb[v]
            return
        for w in nb[v]:
            if not vis[w]:
                vis[w] = True; dfs(w, depth + 1); vis[w] = False
    dfs(0, 1)
    return cnt // 2


def main():
    E = members()
    assert len(E) == 43
    print("B* bounds: max p with 4p^3 <= 2^15:", max(p for p in range(100) if 4 * p ** 3 <= 2 ** 15),
          "; with 4p^3 <= 2^12:", max(p for p in range(100) if 4 * p ** 3 <= 2 ** 12))
    for (n, ne) in [(16, 23), (14, 19)]:
        idx = [i for i, (k, es) in enumerate(E) if k == n and len(es) == ne]
        print(f"members of order {n} with {ne} edges: {idx}")
        for i in idx:
            k, es = E[i]; nb = adj(k, es)
            free = [v for v in range(k) if len(nb[v]) < 3]
            line = f"  member {i}: pm = {pm(k, es)}, degree-<3 vertices {free}"
            if n == 16:
                a, b = free
                line += f", distance between them {dist(nb, a, b)}"
            print(line)
    k, es27 = E[27]
    mk = sorted(es27 + [(0, 11)])
    spokes = [(0, 1), (2, 3), (4, 9), (5, 11), (6, 12), (7, 13), (8, 15), (10, 14)]
    K = {0, 3, 6, 7, 9, 11, 14, 15}
    rest = [e for e in mk if e not in spokes]
    cross = [e for e in mk if (e[0] in K) != (e[1] in K)]
    assert all(e in mk for e in spokes) and sorted(sum(map(list, spokes), [])) == list(range(16))
    print("Moebius-Kantor (member 27 + 0-11): pm =", pm(16, mk), " h =", hc_count(16, mk),
          " spokes a perfect matching: True;",
          "cut edges of K = spokes:", sorted(cross) == sorted(spokes),
          "; complement edges crossing K:", sum((e[0] in K) != (e[1] in K) for e in rest))


if __name__ == "__main__":
    main()
