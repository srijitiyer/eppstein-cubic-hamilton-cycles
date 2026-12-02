import EppsteinMembersEStar

/-!
# The closure checks of Theorem B\*, part 3 (Milestone 5; `native_decide`)

`Fam3a₂` (core `y — x₁ — x₂ — z`, two stubs at `y` and two at `z`; 5,471,373 combinations,
245 flagged, 2,792 frames, 1,400 with a short cycle, 1,392 isomorphic to members), split by the
member of the first block (the block of the first stub at `y`). This file: members
`11 ≤ k < 22` (about 1,390,000 combinations).
-/

namespace Eppstein

namespace Cl

theorem checkBStar_3a2_2 : checkJobs MSBStar 5 thrBStar false [(patFam3a2, 11, 22)] = true := by
  native_decide

end Cl

end Eppstein
