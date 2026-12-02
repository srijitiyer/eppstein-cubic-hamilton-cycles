"""Independent perfect-matching counter (bitmask DP, branch on the highest-index uncovered vertex) and exact
Theorem-B test:  phi(H) <= alpha^{-1}  <=>  pm^3 <= 2^{k-1},  k = e - v/2 (integer for even v)."""
import sys, itertools, random, functools
import networkx as nx

def pm(G):
    nodes = list(G.nodes()); idx = {v: i for i, v in enumerate(nodes)}; n = len(nodes)
    nb = [0] * n
    for u, v in G.edges():
        if u == v: continue
        nb[idx[u]] |= 1 << idx[v]; nb[idx[v]] |= 1 << idx[u]
    sys.setrecursionlimit(10000)
    memo = {}
    def rec(mask):
        if mask == 0: return 1
        r = memo.get(mask)
        if r is not None: return r
        # branch on the uncovered vertex with fewest uncovered neighbours (ties: highest index)
        best = None; bc = 99; m = mask
        while m:
            i = m.bit_length() - 1; m &= ~(1 << i)
            c = bin(nb[i] & mask).count("1")
            if c < bc: bc, best = c, i
            if c == 0: break
        tot = 0
        if bc > 0:
            rest = mask & ~(1 << best); cand = nb[best] & rest
            while cand:
                j = cand.bit_length() - 1; cand &= ~(1 << j)
                tot += rec(rest & ~(1 << j))
        memo[mask] = tot; return tot
    return rec((1 << n) - 1)

def thmB_ok(H):
    v, e = H.number_of_nodes(), H.number_of_edges()
    if v % 2: return True, 0, None
    k = e - v // 2
    p = pm(H)
    return p ** 3 <= 2 ** (k - 1) if k >= 1 else p == 0, p, k

def girth(G):
    try: return nx.girth(G)
    except Exception: return None

if __name__ == "__main__":
    named = {
        "petersen": nx.petersen_graph(), "heawood": nx.heawood_graph(), "mobius_kantor": nx.LCF_graph(16, [5, -5], 8),
        "pappus": nx.pappus_graph(), "desargues": nx.desargues_graph(), "dodecahedron": nx.dodecahedral_graph(),
        "nauru": nx.LCF_graph(24, [5, -9, 7, -7, 9, -5], 4), "mcgee": nx.LCF_graph(24, [12, 7, -7], 8),
        "F26A": nx.LCF_graph(26, [-7, 7], 13), "coxeter28": nx.coxeter_graph() if hasattr(nx, "coxeter_graph") else None,
        "tutte_coxeter30": nx.LCF_graph(30, [-13, -9, 7, -7, 9, 13], 5),
        "dyck32": nx.LCF_graph(32, [5, -5, 13, -13], 8), "GP(10,3)": nx.generalized_petersen_graph(10, 3) if hasattr(nx, "generalized_petersen_graph") else None,
    }
    for k_ in range(5, 21):
        for s in range(2, k_ // 2 + 1):
            G = nx.Graph()
            for i in range(k_):
                G.add_edge(("o", i), ("o", (i + 1) % k_)); G.add_edge(("o", i), ("i", i)); G.add_edge(("i", i), ("i", (i + s) % k_))
            if all(d == 3 for _, d in G.degree()) and girth(G) and girth(G) >= 5: named[f"GP({k_},{s})"] = G
    rows = []
    for name, G in named.items():
        if G is None: continue
        G = nx.convert_node_labels_to_integers(nx.Graph(G))
        n = G.number_of_nodes(); g = girth(G)
        if any(d != 3 for _, d in G.degree()) or g < 5: continue
        P = pm(G)
        worst = None
        for e in G.edges():
            H = G.copy(); H.remove_edge(*e)
            ok, p, k = thmB_ok(H)
            r = p / 2 ** ((n - 2) / 3)
            if worst is None or r > worst[0]: worst = (r, p, ok)
        rows.append((P / 2 ** (n / 3), name, n, g, P, worst))
    rows.sort(reverse=True)
    for r in rows:
        print(f"{r[1]:16s} n={r[2]:3d} girth={r[3]} pm(G)={r[4]:8d} pm/2^(n/3)={r[0]:.4f}  max_e pm(G-e)={r[5][1]} "
              f"ratio to 2^((n-2)/3)={r[5][0]:.4f} ThmB_ok={r[5][2]}")
