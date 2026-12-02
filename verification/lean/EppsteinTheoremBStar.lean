import EppsteinClosureBStar1
import EppsteinClosureBStar2
import EppsteinClosureBStar3
import EppsteinClosureBStar4
import EppsteinClosureBStar5

/-!
# Theorem B\* (Milestone 5)

**`thmBStar`** (`proof.md` §E1, girth 5): every member `H = (w, S)` of the class `𝒢₅` that is not
isomorphic to a member of `E*` (`MSBStar`, 43 graphs) has `φ(H) ≤ α^{−2}`. It is
`thmBStar_of_closures` (`EppsteinThmBGen`) with every hypothesis discharged: the member data and
six families by `EppsteinClosureBStar1`, `Fam3a₂` by `EppsteinClosureBStar2`–`5` (split by the
member of the first block), `K₂` (`d(u) = 1` in `Fam1`), and the short cycles `C₆`, `C₈`.
-/

set_option linter.unusedSectionVars false

namespace Eppstein

open Cl

theorem thrBStar_sound {V : Type*} [DecidableEq V] (w : Sym2 V → ℕ) (S : Finset V)
    (h : thrBStar (pm w S) (edges w S).card S.card = true) : phi w S ≤ (alpha ^ 2)⁻¹ :=
  (phi_le_invAlphaSq_iff S).2 (of_decide_eq_true h)

namespace Cl

theorem checked_of_jobs {MS : List Mem} {g : ℕ} {thr : ℕ → ℕ → ℕ → Bool} {mem : Bool}
    {jobs : List (Pat × ℕ × ℕ)} (h : checkJobs MS g thr mem jobs = true) {P : Pat}
    (hP : (P, 0, MS.length) ∈ jobs) : Checked MS P g thr :=
  checked_of ((checkJobs_sound h).2 _ hP)

theorem checkedBStar {P : Pat}
    (hP : (P, 0, 43) ∈ [(patFam1a, 0, 43), (patFam1b, 0, 43), (patFam2, 0, 43),
      (patFam3a1, 0, 43), (patFam3b, 0, 43), (patFam3c1, 0, 43), (patFam3c2, 0, 43)]) :
    Checked MSBStar P 5 thrBStar :=
  checked_of_jobs checkBStar_main (by rw [MSBStar_length]; exact hP)

theorem checkedBStar_3a2 : Checked MSBStar patFam3a2 5 thrBStar := by
  refine checked_of_ranges [(0, 11), (11, 22), (22, 33), (33, 43)]
    (by rw [MSBStar_length]; decide) fun r hr => ?_
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact (checkJobs_sound checkBStar_3a2_1).2 _ (List.mem_singleton_self _)
  · exact (checkJobs_sound checkBStar_3a2_2).2 _ (List.mem_singleton_self _)
  · exact (checkJobs_sound checkBStar_3a2_3).2 _ (List.mem_singleton_self _)
  · exact (checkJobs_sound checkBStar_3a2_4).2 _ (List.mem_singleton_self _)

end Cl

/-- **Theorem B\***: a member of `𝒢₅` not isomorphic to a member of `E*` has `φ ≤ α^{−2}`. -/
theorem thmBStar {V : Type*} [DecidableEq V] (w : Sym2 V → ℕ) :
    ∀ S : Finset V, InClass 5 w S → ¬ IsoExc (memL MSBStar) w S → phi w S ≤ (alpha ^ 2)⁻¹ :=
  thmBStar_of_closures (memberHyp_of ((checkJobs_sound checkBStar_main).1 rfl) 5 w)
    (hsmall_of_cycles (j₀ := 5) (fun n h1 h2 h3 => by
      interval_cases n
      · exact absurd h3 (by decide)
      · exact ⟨2, by decide, rfl⟩
      · exact absurd h3 (by decide)
      · exact ⟨5, by decide, rfl⟩
      · exact absurd h3 (by decide)) w)
    (fam1_of_check (checkedBStar (by simp)) (checkedBStar (by simp))
      (hK2_of (k := 0) (by decide) rfl 5 w) (thrBStar_sound w))
    (fam2_of_check (checkedBStar (by simp)) (thrBStar_sound w))
    (fam3a₁_of_check (checkedBStar (by simp)) (thrBStar_sound w))
    (fam3a₂_of_check checkedBStar_3a2 (thrBStar_sound w))
    (fam3b_of_check (checkedBStar (by simp)) (thrBStar_sound w))
    (fam3c₁_of_check (checkedBStar (by simp)) (thrBStar_sound w))
    (fam3c₂_of_check (checkedBStar (by simp)) (thrBStar_sound w))

/-- Every member of `𝒢₅` has `φ ≤ 1`. -/
theorem phi_le_one_g5 {V : Type*} [DecidableEq V] (w : Sym2 V → ℕ) {S : Finset V}
    (hS : InClass 5 w S) : phi w S ≤ 1 := by
  by_cases hE : IsoExc (memL MSBStar) w S
  · exact memberHyp_of ((checkJobs_sound checkBStar_main).1 rfl) 5 w S hS hE
  · exact (thmBStar w S hS hE).trans inv_alpha_sq_le_one

end Eppstein
