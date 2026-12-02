import EppsteinExcessDefs
import EppsteinMembersEStar

/-!
# The `n = 20` excess check (Milestone 8)

`native_decide`: every frame of `XS.allFrames` (pentagon, hexagon, `θ(3,3,3)`; 101 frames), every
combination of `E*` members of total order `20 − r`, every admissible placement: the expansion sum
is at most `2^6 = 64`. Mirror: `../runs/lean_support/e6_mirror.py N20` (7,432 gluings, worst
expansion sum exactly 64).
-/

namespace Eppstein

namespace XS

open Cl

theorem checkN20 : excessCheck MSBStar allFrames okN20 richBStar 0 allFrames.length = true := by
  native_decide

end XS

end Eppstein
