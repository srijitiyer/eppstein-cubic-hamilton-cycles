import EppsteinExcessDefs
import EppsteinMembersEStar

/-!
# The E6 excess check, part c (Milestone 8)

`native_decide`: frames 61 to the end (the other θ frames with `L = [1,2,4,6]`). For every combination of `E*` members with `n ≥ 26`,
`n ≡ 2 (mod 6)` and every admissible placement, the expansion sum is at most `2^((n−2)/3)`.
Mirror: `../runs/lean_support/e6_mirror.py E6` (137,638 gluings in all; worst ratio 3/4).
-/

namespace Eppstein

namespace XS

open Cl

theorem checkE6c : excessCheck MSBStar allFrames okE6 richBStar 61 (allFrames.length) = true := by
  native_decide

end XS

end Eppstein
