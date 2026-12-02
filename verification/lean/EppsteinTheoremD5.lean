import EppsteinClosureD5

/-!
# Theorem D5 (Milestone 5)

**`thmD5`** (`proof.md` D5, girth 7): every member `H = (w, S)` of the class `𝒢₇` that is not
isomorphic to a member of `E₇` (`MSD5`) has `φ(H) ≤ 0.529`. It is `thmD5_of_closures`
(`EppsteinThmBGen`) with every hypothesis discharged: member data (`membersD5_ok`), the short
cycles `C₈`, `C₁₀` (listed; `C₄`, `C₆` violate the girth), and the seven families by the closure
checks of `EppsteinClosureD5` (`Fam1` with `K₂` for `d(u) = 1`).
-/

set_option linter.unusedSectionVars false

namespace Eppstein

open Cl

theorem thrD5_sound {V : Type*} [DecidableEq V] (w : Sym2 V → ℕ) (S : Finset V)
    (h : thrD5 (pm w S) (edges w S).card S.card = true) : phi w S ≤ beta7 :=
  (phi_le_beta7_iff S).2 (of_decide_eq_true h)

/-- **Theorem D5**: a member of `𝒢₇` not isomorphic to a member of `E₇` has `φ ≤ 0.529`. -/
theorem thmD5 {V : Type*} [DecidableEq V] (w : Sym2 V → ℕ) :
    ∀ S : Finset V, InClass 7 w S → ¬ IsoExc (memL MSD5) w S → phi w S ≤ beta7 :=
  thmD5_of_closures (memberHyp_of membersD5_ok 7 w)
    (hsmall_of_cycles (j₀ := 6) (fun n h1 h2 h3 => by
      interval_cases n
      · exact absurd h3 (by decide)
      · exact ⟨4, by decide, rfl⟩
      · exact absurd h3 (by decide)
      · exact ⟨5, by decide, rfl⟩
      · exact absurd h3 (by decide)) w)
    (fam1_of_check (checked_of checkD5_fam1a) (checked_of checkD5_fam1b)
      (hK2_of (k := 0) (by decide) rfl 7 w) (thrD5_sound w))
    (fam2_of_check (checked_of checkD5_fam2) (thrD5_sound w))
    (fam3a₁_of_check (checked_of checkD5_fam3a1) (thrD5_sound w))
    (fam3a₂_of_check (checked_of checkD5_fam3a2) (thrD5_sound w))
    (fam3b_of_check (checked_of checkD5_fam3b) (thrD5_sound w))
    (fam3c₁_of_check (checked_of checkD5_fam3c1) (thrD5_sound w))
    (fam3c₂_of_check (checked_of checkD5_fam3c2) (thrD5_sound w))

/-- Every member of `𝒢₇` has `φ ≤ 1`. -/
theorem phi_le_one_g7 {V : Type*} [DecidableEq V] (w : Sym2 V → ℕ) {S : Finset V}
    (hS : InClass 7 w S) : phi w S ≤ 1 := by
  by_cases hE : IsoExc (memL MSD5) w S
  · exact memberHyp_of membersD5_ok 7 w S hS hE
  · exact (thmD5 w S hS hE).trans beta7_le_one

end Eppstein
