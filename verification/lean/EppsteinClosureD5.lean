import EppsteinFamilies

/-!
# The closure checks of Theorem D5 (Milestone 5; `native_decide`)

**Members** (`MSD5`, the list `E₇` of `proof.md` D5): `K₂`, `P₄`, `P₆`, `S(1,2,2)`, `C₈`, `C₁₀`,
`C₈ + P₂` (a pendant path of length 2 at a cycle vertex) and `θ(3,5,5)` (hubs `0`, `1`).

**Checks** (girth 7, threshold `thrD5`: `10⁹·pm³ ≤ 529³·2^k`, i.e. `φ ≤ 0.529`), all seven
families (`Fam1` in two patterns by `d(u)`). Counts from
`../runs/lean_support/closure_mirror.py D5` (identical to `familiesD5_sizes_out.txt`):

| family | combinations | flagged | frames | short cycle | isomorphic to a member |
|---|---:|---:|---:|---:|---:|
| `Fam1`, `d(u)=2` |     8 |   3 |   14 |    0 | 14 |
| `Fam1`, `d(u)=3` |    81 |   2 |    6 |    2 |  4 |
| `Fam2`           |   897 |  43 | 1012 | 1012 |  0 |
| `Fam3a₁`         |    63 |   6 |  124 |  114 | 10 |
| `Fam3a₂`         | 14082 | 139 | 3212 | 3204 |  8 |
| `Fam3b`          |   897 |  11 |  136 |  136 |  0 |
| `Fam3c₁`         |    73 |   5 |   43 |   25 | 18 |
| `Fam3c₂`         |   591 |  17 |  110 |  102 |  8 |
| total            | 16692 | 226 | 4657 | 4595 | 62 |
-/

namespace Eppstein

namespace Cl

/-- The exceptional list `E₇` of Theorem D5. -/
def MSD5 : List Mem :=
  [memK2, ⟨4, [(0, 1), (1, 2), (2, 3)]⟩, ⟨6, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5)]⟩,
    ⟨6, [(0, 1), (0, 2), (2, 3), (0, 4), (4, 5)]⟩, memCyc 8, memCyc 10,
    ⟨10, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 0), (0, 8), (8, 9)]⟩,
    ⟨12, [(0, 2), (2, 3), (3, 1), (0, 4), (4, 5), (5, 6), (6, 7), (7, 1), (0, 8), (8, 9),
      (9, 10), (10, 11), (11, 1)]⟩]

theorem membersD5_ok : MSD5.all memberOK = true := by native_decide

theorem checkD5_fam1a : checkPat MSD5 patFam1a 7 thrD5 0 8 = true := by native_decide

theorem checkD5_fam1b : checkPat MSD5 patFam1b 7 thrD5 0 8 = true := by native_decide

theorem checkD5_fam2 : checkPat MSD5 patFam2 7 thrD5 0 8 = true := by native_decide

theorem checkD5_fam3a1 : checkPat MSD5 patFam3a1 7 thrD5 0 8 = true := by native_decide

theorem checkD5_fam3a2 : checkPat MSD5 patFam3a2 7 thrD5 0 8 = true := by native_decide

theorem checkD5_fam3b : checkPat MSD5 patFam3b 7 thrD5 0 8 = true := by native_decide

theorem checkD5_fam3c1 : checkPat MSD5 patFam3c1 7 thrD5 0 8 = true := by native_decide

theorem checkD5_fam3c2 : checkPat MSD5 patFam3c2 7 thrD5 0 8 = true := by native_decide

end Cl

end Eppstein
