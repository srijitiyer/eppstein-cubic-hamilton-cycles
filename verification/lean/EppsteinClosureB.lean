import EppsteinFamilies

/-!
# The closure checks of Theorem B (Milestone 5; `native_decide`)

**Members** (`MSB`): `K₂`, `C₆` and `J = θ(3,3,3)` (vertices as in `EppsteinDefs.thetaJ`).

**Checks** (girth 5, threshold `thrB`: `2·pm³ ≤ 2^k`, i.e. `φ ≤ α^{−1}`), one per family of the
paper's Lemma 3. Counts from `../runs/lean_support/closure_mirror.py B` (identical to
`familiesB_sizes_out.txt`):

| family | stubs | combinations | flagged | frames | short cycle | isomorphic to `J` |
|---|---:|---:|---:|---:|---:|---:|
| `Fam2`   | 3 |  82 | 5 |  64 |  64 | 0 |
| `Fam3a₁` | 2 |  10 | 2 |  24 |  18 | 6 |
| `Fam3a₂` | 4 | 809 | 8 | 108 | 100 | 8 |
| `Fam3c₁` | 2 |  12 | 0 |   0 |   0 | 0 |
| `Fam3c₂` | 3 |  21 | 0 |   0 |   0 | 0 |

`membersB_ok`: every member has `φ ≤ 1` (`φ(K₂) = 1`, `φ(C₆) = 1`, `φ(J) = 3α^{−5}`).
-/

namespace Eppstein

namespace Cl

/-- `J = θ(3,3,3)`, labelled as `thetaJ`. -/
def memJ : Mem := ⟨8, [(0, 1), (1, 2), (2, 7), (0, 3), (3, 4), (4, 7), (0, 5), (5, 6), (6, 7)]⟩

/-- The exceptional list of Theorem B: `K₂`, `C₆`, `J`. -/
def MSB : List Mem := [memK2, memCyc 6, memJ]

theorem membersB_ok : MSB.all memberOK = true := by native_decide

theorem checkB_fam2 : checkPat MSB patFam2 5 thrB 0 3 = true := by native_decide

theorem checkB_fam3a1 : checkPat MSB patFam3a1 5 thrB 0 3 = true := by native_decide

theorem checkB_fam3a2 : checkPat MSB patFam3a2 5 thrB 0 3 = true := by native_decide

theorem checkB_fam3c1 : checkPat MSB patFam3c1 5 thrB 0 3 = true := by native_decide

theorem checkB_fam3c2 : checkPat MSB patFam3c2 5 thrB 0 3 = true := by native_decide

end Cl

end Eppstein
