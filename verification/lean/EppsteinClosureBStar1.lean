import EppsteinMembersEStar

/-!
# The closure checks of Theorem B\*, part 1 (Milestone 5; `native_decide`)

Members `E*` (`MSBStar`, 43 graphs), girth 5, threshold `thrBStar` (`4·pm³ ≤ 2^k`, i.e.
`φ ≤ α^{−2}`). This file: the member data and the families other than `Fam3a₂`, in one
`native_decide` sharing the member tables (`checkJobs`). Counts from
`../runs/lean_support/closure_mirror.py Bstar`:

| family | combinations | flagged | frames | short cycle | isomorphic to a member |
|---|---:|---:|---:|---:|---:|
| `Fam1`, `d(u)=2` |    43 |   3 |   14 |    0 |  14 |
| `Fam1`, `d(u)=3` |  2009 |   0 |    0 |    0 |   0 |
| `Fam2`           | 99215 | 192 | 2236 | 1976 | 260 |
| `Fam3a₁`         |  1921 |  58 |  368 |  240 | 128 |
| `Fam3b`          | 99215 |  12 |   92 |   92 |   0 |
| `Fam3c₁`         |  1966 |   7 |   40 |    0 |  40 |
| `Fam3c₂`         |  8925 |  13 |   72 |   10 |  62 |
-/

namespace Eppstein

namespace Cl

/-- The member data and the families other than `Fam3a₂`. -/
theorem checkBStar_main : checkJobs MSBStar 5 thrBStar true
    [(patFam1a, 0, 43), (patFam1b, 0, 43), (patFam2, 0, 43), (patFam3a1, 0, 43),
      (patFam3b, 0, 43), (patFam3c1, 0, 43), (patFam3c2, 0, 43)] = true := by
  native_decide

end Cl

end Eppstein
