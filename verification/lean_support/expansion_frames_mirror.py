"""Mirror of the Milestone 7 frame data (lean/EppsteinExpFrames.lean, lean/EppsteinExpFactor.lean).

For each frame pattern (pent, hex, theta, with the Lean vertex labels) it computes, index for index as
in Lean:
  confMus  the configurations as bitmasks mu < 2^|E| over the frame edge list (a matching, every
           uncovered vertex has a port, the remaining frame edges form a forest), in increasing order;
  confL    the uncovered vertices L of each configuration (sorted);
  xpD      d_mu = 5(k+|L|)/2 - (|E| + |L| + e_A(L)), so that k(child) = n - d_mu;
and the E3 factor sum_mu alpha^{-d_mu} (alpha = 2^{1/3}); for theta, for every adjacency set
A of thetaPairs (64 sublists).  Expected: pent 15/16, hex 1, theta <= 0.97174 for A != thetaPairs,
1.00634 for A = thetaPairs (Heawood).
usage: python3 expansion_frames_mirror.py
"""
import itertools
from fractions import Fraction

ALPHA = 2 ** (1 / 3)
PENT = (5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)], [0, 1, 2, 3, 4])
HEX = (6, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)], [0, 1, 2, 3, 4, 5])
THETA = (8, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0), (0, 6), (6, 7), (7, 3)], [1, 2, 4, 5, 6, 7])
THETA_PAIRS = [(1, 4), (2, 5), (1, 7), (2, 6), (4, 6), (5, 7)]


def conf_ok(F, mu):
    k, E, port = F
    deg = [sum(1 for i, e in enumerate(E) if mu >> i & 1 and x in e) for x in range(k)]
    if any(d > 1 for d in deg):
        return False
    if any(deg[x] == 0 and x not in port for x in range(k)):
        return False
    rest = [e for i, e in enumerate(E) if not mu >> i & 1]
    for R in range(1, 2 ** k):                      # forest: every nonempty R has a vertex of degree <= 1
        Rs = [x for x in range(k) if R >> x & 1]
        if not any(sum(1 for (a, b) in rest if (a == x and b in Rs) or (b == x and a in Rs)) <= 1 for x in Rs):
            return False
    return True


def conf_mus(F):
    return [mu for mu in range(2 ** len(F[1])) if conf_ok(F, mu)]


def conf_L(F, mu):
    k, E, _ = F
    return [x for x in range(k) if not any(mu >> i & 1 and x in e for i, e in enumerate(E))]


def xp_d(F, A, mu):
    k, E, _ = F
    L = conf_L(F, mu)
    eA = sum(1 for (i, j) in A if i in L and j in L)
    return 5 * (k + len(L)) // 2 - (len(E) + len(L) + eA)


def factor(F, A):
    return sum(ALPHA ** (-xp_d(F, A, mu)) for mu in conf_mus(F))


if __name__ == "__main__":
    for name, F in [("pent", PENT), ("hex", HEX), ("theta", THETA)]:
        ms = conf_mus(F)
        print(f"{name}: confMus = {ms}")
        print(f"   confL = {[conf_L(F, m) for m in ms]}")
    print("pent factor", factor(PENT, []), "(15/16 =", 15 / 16, ")")
    print("hex factor", factor(HEX, []))
    worst = max((factor(THETA, list(A)), A) for r in range(6) for A in itertools.combinations(THETA_PAIRS, r))
    print("theta: max factor over the 63 non-Heawood patterns:", round(worst[0], 5), worst[1])
    print("theta: Heawood pattern factor:", round(factor(THETA, THETA_PAIRS), 5))
