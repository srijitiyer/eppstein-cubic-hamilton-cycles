import EppsteinExcessDefs
import EppsteinMembersEStar

/-!
# The E6 excess check, part a (Milestone 8)

`native_decide`: frames 0–59 (pentagon, hexagon, and the θ frames before `L = [1,2,4,6], A = []`). For every combination of `E*` members with `n ≥ 26`,
`n ≡ 2 (mod 6)` and every admissible placement, the expansion sum is at most `2^((n−2)/3)`.
Mirror: `../runs/lean_support/e6_mirror.py E6` (137,638 gluings in all; worst ratio 3/4).
-/

namespace Eppstein

namespace XS

open Cl

theorem checkE6a : excessCheck MSBStar allFrames okE6 richBStar 0 60 = true := by
  native_decide

end XS

end Eppstein
