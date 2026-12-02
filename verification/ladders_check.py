import networkx as nx, sys
sys.setrecursionlimit(10000)
def hc_count_edge(G, e):
    n = G.number_of_nodes(); a0, b0 = e; cnt = 0
    vis = {a0, b0}
    def dfs(v, depth):
        nonlocal cnt
        if depth == n:
            if G.has_edge(v, a0): cnt += 1
            return
        for w in G[v]:
            if w not in vis:
                vis.add(w); dfs(w, depth + 1); vis.discard(w)
    dfs(b0, 2); return cnt
def total_hc(G):
    return sum(hc_count_edge(G, e) for e in G.edges()) // G.number_of_nodes()
for m in range(3, 11):
    P = nx.circular_ladder_graph(m)
    M = nx.LCF_graph(2 * m, [m], 2 * m) if m % 1 == 0 else None   # Moebius ladder: cycle C_2m plus antipodal chords
    hp = max(hc_count_edge(P, e) for e in P.edges()); hm = max(hc_count_edge(M, e) for e in M.edges())
    B = 2 ** ((2 * m) // 3)
    print(f"m={m}: prism total {total_hc(P)} max h {hp} | moebius total {total_hc(M)} max h {hm} | bound 2^floor(2m/3) = {B}  {'OK' if max(hp, hm) <= B else 'VIOLATION'}")
