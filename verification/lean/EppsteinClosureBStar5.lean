import EppsteinMembersEStar

/-!
# The closure checks of Theorem B\*, part 5 (Milestone 5; `native_decide`)

`Fam3a₂` (core `y — x₁ — x₂ — z`, two stubs at `y` and two at `z`; 5,471,373 combinations,
245 flagged, 2,792 frames, 1,400 with a short cycle, 1,392 isomorphic to members), split by the
member of the first block (the block of the first stub at `y`). This file: members
`33 ≤ k < 43` (about 1,300,000 combinations).
-/

namespace Eppstein

namespace Cl

theorem checkBStar_3a2_4 : checkJobs MSBStar 5 thrBStar false [(patFam3a2, 33, 43)] = true := by
  native_decide

end Cl

end Eppstein
