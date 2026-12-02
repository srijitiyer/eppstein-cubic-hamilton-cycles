import EppsteinClosureSound
import EppsteinCycleIso

/-!
# The families of the induction as patterns (Milestone 5)

The cores of the family hypotheses of `EppsteinThmBGen` (`Fam1`, `Fam2`, `Fam3a₁`, `Fam3a₂`,
`Fam3b`, `Fam3c₁`, `Fam3c₂`) as patterns (`patFam*`, the `CORES` table of
`../runs/lean_support/closure_mirror.py`), and their realizations: a configuration
(`Cfg1`, …, `Cfg3c`) realizes the pattern of each of its children (`realize_fam*`).

Then a passed closure check gives the family hypothesis (`fam*_of_check`), for any member list,
girth and threshold. Together with
* `memberHyp_of` (member data `memberOK`),
* `hK2_of` (`K₂` is listed),
* `hsmall_of_cycles` (the short cycles are listed or violate the girth),
these are all the hypotheses of `thmB_of_closures`, `thmBStar_of_closures`, `thmD5_of_closures`.
-/

set_option linter.unusedSectionVars false

namespace Eppstein

namespace Cl

open Finset

/-! ### The patterns -/

/-- `Fam1`, `d(u) = 2`: core `z — u`, one stub at `u`. -/
def patFam1a : Pat := ⟨2, [(0, 1)], [(1, 0)]⟩
/-- `Fam1`, `d(u) = 3`: core `z — u`, two stubs at `u`. -/
def patFam1b : Pat := ⟨2, [(0, 1)], [(1, 0), (1, 0)]⟩
/-- `Fam2`: core `x — y₁`; stub `x → y₂` (degree 3), two stubs at `y₁`. -/
def patFam2 : Pat := ⟨2, [(0, 1)], [(0, 3), (1, 0), (1, 0)]⟩
/-- `Fam3a₁`: core `x₁ — x₂`; stubs `x₁ → y`, `x₂ → z` (degree 3). -/
def patFam3a1 : Pat := ⟨2, [(0, 1)], [(0, 3), (1, 3)]⟩
/-- `Fam3a₂`: core `y — x₁ — x₂ — z`; two stubs at `y`, two at `z`. -/
def patFam3a2 : Pat := ⟨4, [(0, 1), (1, 2), (2, 3)], [(0, 0), (0, 0), (3, 0), (3, 0)]⟩
/-- `Fam3b`: core `x₁ — x₂ — x₃ — z`; stub `x₁ → y` (degree 3), two stubs at `z`. -/
def patFam3b : Pat := ⟨4, [(0, 1), (1, 2), (2, 3)], [(0, 3), (3, 0), (3, 0)]⟩
/-- `Fam3c₁`: core `x₁ — x₂ — x₃ — x₄`; stubs `x₁ → y` (degree 3), one at `x₄`. -/
def patFam3c1 : Pat := ⟨4, [(0, 1), (1, 2), (2, 3)], [(0, 3), (3, 0)]⟩
/-- `Fam3c₂`: core `y — x₁ — x₂ — x₃`; two stubs at `y`, `x₃ → x₄` (degree 2). -/
def patFam3c2 : Pat := ⟨4, [(0, 1), (1, 2), (2, 3)], [(0, 0), (0, 0), (3, 2)]⟩

variable {V : Type*} [DecidableEq V] {w : Sym2 V → ℕ} {S : Finset V}

/-! ### Realizations from neighbourhoods -/

/-- **A realization from the neighbourhoods of the core vertices.** -/
theorem realizes_of_nbrs {P : Pat} {c t : ℕ → V}
    (hsc : ∀ s < P.m, P.sc s < P.r)
    (hc : ∀ u < P.r, c u ∈ S)
    (hinj : ∀ u < P.r, ∀ v < P.r, c u = c v → u = v)
    (htT : ∀ s < P.m, t s ∉ coreSet P c)
    (htinj : ∀ s < P.m, ∀ s' < P.m, P.sc s = P.sc s' → t s = t s' → s = s')
    (hN : ∀ u < P.r, nbrs w S (c u) =
      ((Finset.range P.r).filter (fun v => P.cA u v = true)).image c ∪
        ((Finset.range P.m).filter (fun s => P.sc s = u)).image t)
    (hdeg : ∀ s < P.m, P.req s ≠ 0 → (nbrs w S (t s)).card = P.req s) :
    Realizes P w S c t := by
  have ht_nb : ∀ s < P.m, t s ∈ nbrs w S (c (P.sc s)) := by
    intro s hs
    rw [hN _ (hsc s hs)]
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem t
      (Finset.mem_filter.2 ⟨Finset.mem_range.2 hs, rfl⟩))
  refine ⟨hc, hinj, fun u hu v hv huv => ?_, hsc, fun s hs => ?_, fun s hs => ?_, htinj,
    fun u hu v hv hw => ?_, hdeg⟩
  · have hne : c v ≠ c u := fun e => huv (hinj v hv u hu e).symm
    constructor
    · intro hw
      have hmem : c v ∈ nbrs w S (c u) := mem_nbrs.2 ⟨hne, hc v hv, hw⟩
      rw [hN u hu, Finset.mem_union] at hmem
      rcases hmem with h | h
      · obtain ⟨v', hv', e⟩ := Finset.mem_image.1 h
        rw [Finset.mem_filter, Finset.mem_range] at hv'
        rw [← hinj v' hv'.1 v hv e]; exact hv'.2
      · obtain ⟨s, hs, e⟩ := Finset.mem_image.1 h
        exact absurd (e ▸ Realizes.mem_coreSet hv)
          (htT s (Finset.mem_range.1 (Finset.mem_filter.1 hs).1))
    · intro hb
      have hmem : c v ∈ nbrs w S (c u) := by
        rw [hN u hu]
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem c
          (Finset.mem_filter.2 ⟨Finset.mem_range.2 hv, hb⟩))
      exact (mem_nbrs.1 hmem).2.2
  · exact Finset.mem_sdiff.2 ⟨(mem_nbrs.1 (ht_nb s hs)).2.1, htT s hs⟩
  · exact (mem_nbrs.1 (ht_nb s hs)).2.2
  · obtain ⟨hvS, hvT⟩ := Finset.mem_sdiff.1 hv
    have hne : v ≠ c u := fun e => hvT (e ▸ Realizes.mem_coreSet hu)
    have hmem : v ∈ nbrs w S (c u) := mem_nbrs.2 ⟨hne, hvS, hw⟩
    rw [hN u hu, Finset.mem_union] at hmem
    rcases hmem with h | h
    · obtain ⟨v', hv', rfl⟩ := Finset.mem_image.1 h
      exact absurd (Realizes.mem_coreSet (Finset.mem_range.1 (Finset.mem_filter.1 hv').1)) hvT
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 h
      obtain ⟨hs, hsu⟩ := Finset.mem_filter.1 hs
      exact ⟨s, Finset.mem_range.1 hs, hsu, rfl⟩

theorem coreSet_two {P : Pat} (hr : P.r = 2) (c : ℕ → V) : coreSet P c = {c 0, c 1} := by
  ext v
  simp only [coreSet, hr, Finset.mem_image, Finset.mem_range, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨u, hu, rfl⟩
    interval_cases u <;> simp
  · rintro (rfl | rfl)
    · exact ⟨0, by norm_num, rfl⟩
    · exact ⟨1, by norm_num, rfl⟩

theorem coreSet_four {P : Pat} (hr : P.r = 4) (c : ℕ → V) :
    coreSet P c = {c 0, c 1, c 2, c 3} := by
  ext v
  simp only [coreSet, hr, Finset.mem_image, Finset.mem_range, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨u, hu, rfl⟩
    interval_cases u <;> simp
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, by norm_num, rfl⟩
    · exact ⟨1, by norm_num, rfl⟩
    · exact ⟨2, by norm_num, rfl⟩
    · exact ⟨3, by norm_num, rfl⟩

/-- A neighbourhood from its parts inside and outside a set `A`. -/
theorem nbrs_split {N A B C : Finset V} (h1 : N \ A = B) (h2 : N ∩ A = C) : N = C ∪ B := by
  rw [← h1, ← h2]
  ext v
  simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
  tauto

/-! ### The realizations -/

theorem realize_fam2 {x y₁ y₂ : V} (h : Cfg2 w S x y₁ y₂) :
    ∃ c t : ℕ → V, Realizes patFam2 w S c t ∧ coreSet patFam2 c = {x, y₁} := by
  obtain ⟨p, q, hpq, hO⟩ := Finset.card_eq_two.1 h.stubs_y₁
  have hy₁ : y₁ ∈ nbrs w S x := mem_pair_left' h.nx
  have hy₂ : y₂ ∈ nbrs w S x := mem_pair_right' h.nx
  have hxy₁ : y₁ ≠ x := (mem_nbrs.1 hy₁).1
  have hxy₂ : y₂ ≠ x := (mem_nbrs.1 hy₂).1
  have hy₁S := (mem_nbrs.1 hy₁).2.1
  have hp : p ∈ nbrs w S y₁ \ {x, y₁} := by rw [hO]; simp
  have hq : q ∈ nbrs w S y₁ \ {x, y₁} := by rw [hO]; simp
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hp hq
  have hxN : x ∈ nbrs w S y₁ := nbrs_symm' h.hx hy₁
  have hNy₁ : nbrs w S y₁ = {x} ∪ {p, q} := nbrs_split hO (by
    ext v
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hv, rfl | rfl⟩
      · rfl
      · exact absurd hv (not_mem_nbrs_self _)
    · rintro rfl; exact ⟨hxN, Or.inl rfl⟩)
  refine ⟨fun u => [x, y₁].getD u x, fun s => [y₂, p, q].getD s x, ?_, coreSet_two rfl _⟩
  have hT : coreSet patFam2 (fun u => [x, y₁].getD u x) = {x, y₁} := coreSet_two rfl _
  apply realizes_of_nbrs
  · decide
  · intro u hu
    change u < 2 at hu
    interval_cases u
    · exact h.hx
    · exact hy₁S
  · intro u hu v hv e
    change u < 2 at hu
    change v < 2 at hv
    interval_cases u <;> interval_cases v <;> simp_all
  · intro s hs
    change s < 3 at hs
    rw [hT]
    interval_cases s <;> simp [hxy₂, h.hne.symm, hp.2, hq.2]
  · intro s hs s' hs' hsc e
    change s < 3 at hs
    change s' < 3 at hs'
    interval_cases s <;> interval_cases s' <;> simp_all [patFam2, Pat.sc]
  · intro u hu
    change u < 2 at hu
    interval_cases u
    · have e1 : ((Finset.range patFam2.r).filter fun v => patFam2.cA 0 v = true) = {1} := by
        decide
      have e2 : ((Finset.range patFam2.m).filter fun s => patFam2.sc s = 0) = {0} := by decide
      rw [e1, e2, Finset.image_singleton, Finset.image_singleton]
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      rw [h.nx]; rfl
    · have e1 : ((Finset.range patFam2.r).filter fun v => patFam2.cA 1 v = true) = {0} := by
        decide
      have e2 : ((Finset.range patFam2.m).filter fun s => patFam2.sc s = 1) = {1, 2} := by
        decide
      rw [e1, e2, Finset.image_singleton, Finset.image_insert, Finset.image_singleton]
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      exact hNy₁
  · intro s hs hreq
    change s < 3 at hs
    interval_cases s
    · exact h.d₂
    · exact absurd rfl hreq
    · exact absurd rfl hreq

/-- The neighbourhood of a vertex `a` with known outside part `nbrs a \ A = B`, whose only
neighbour in `A` is `b`. -/
theorem nbrs_eq_of_out {a b : V} {A B : Finset V} (hO : nbrs w S a \ A = B) (hb : b ∈ nbrs w S a)
    (hbA : b ∈ A) (honly : ∀ v ∈ A, v ∈ nbrs w S a → v = b) : nbrs w S a = {b} ∪ B :=
  nbrs_split hO (by
    ext v
    simp only [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · rintro ⟨hv, hvA⟩; exact honly v hvA hv
    · rintro rfl; exact ⟨hb, hbA⟩)

theorem realize_fam1a {z u : V} (h : Cfg1 w S z u) (hd : (nbrs w S u).card = 2) :
    ∃ c t : ℕ → V, Realizes patFam1a w S c t ∧ coreSet patFam1a c = {z, u} := by
  have hst := h.stubs_u
  rw [hd] at hst
  obtain ⟨p, hO⟩ := Finset.card_eq_one.1 hst
  have hu : u ∈ nbrs w S z := h.mem_u
  have huz : u ≠ z := (mem_nbrs.1 hu).1
  have hp : p ∈ nbrs w S u \ {z, u} := by rw [hO]; simp
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hp
  have hzN : z ∈ nbrs w S u := nbrs_symm' h.hz hu
  have hNu : nbrs w S u = {z} ∪ {p} := nbrs_eq_of_out hO hzN (by simp) (by
    intro v hv hvN
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · rfl
    · exact absurd hvN (not_mem_nbrs_self _))
  refine ⟨fun i => [z, u].getD i z, fun s => [p].getD s z, ?_, coreSet_two rfl _⟩
  have hT : coreSet patFam1a (fun i => [z, u].getD i z) = {z, u} := coreSet_two rfl _
  apply realizes_of_nbrs
  · decide
  · intro i hi
    change i < 2 at hi
    interval_cases i
    · exact h.hz
    · exact h.hu
  · intro i hi j hj e
    change i < 2 at hi
    change j < 2 at hj
    interval_cases i <;> interval_cases j <;> simp_all
  · intro s hs
    change s < 1 at hs
    rw [hT]
    interval_cases s
    simp [hp.2]
  · intro s hs s' hs' _ _
    change s < 1 at hs
    change s' < 1 at hs'
    omega
  · intro i hi
    change i < 2 at hi
    interval_cases i
    · have e1 : ((Finset.range patFam1a.r).filter fun v => patFam1a.cA 0 v = true) = {1} := by
        decide
      have e2 : ((Finset.range patFam1a.m).filter fun s => patFam1a.sc s = 0) = ∅ := by decide
      rw [e1, e2, Finset.image_singleton, Finset.image_empty, Finset.union_empty]
      exact h.nz
    · have e1 : ((Finset.range patFam1a.r).filter fun v => patFam1a.cA 1 v = true) = {0} := by
        decide
      have e2 : ((Finset.range patFam1a.m).filter fun s => patFam1a.sc s = 1) = {0} := by decide
      rw [e1, e2, Finset.image_singleton, Finset.image_singleton]
      exact hNu
  · intro s hs hreq
    change s < 1 at hs
    interval_cases s
    exact absurd rfl hreq

theorem realize_fam1b {z u : V} (h : Cfg1 w S z u) (hd : (nbrs w S u).card = 3) :
    ∃ c t : ℕ → V, Realizes patFam1b w S c t ∧ coreSet patFam1b c = {z, u} := by
  have hst := h.stubs_u
  rw [hd] at hst
  obtain ⟨p, q, hpq, hO⟩ := Finset.card_eq_two.1 hst
  have hu : u ∈ nbrs w S z := h.mem_u
  have huz : u ≠ z := (mem_nbrs.1 hu).1
  have hp : p ∈ nbrs w S u \ {z, u} := by rw [hO]; simp
  have hq : q ∈ nbrs w S u \ {z, u} := by rw [hO]; simp
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hp hq
  have hzN : z ∈ nbrs w S u := nbrs_symm' h.hz hu
  have hNu : nbrs w S u = {z} ∪ {p, q} := nbrs_eq_of_out hO hzN (by simp) (by
    intro v hv hvN
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · rfl
    · exact absurd hvN (not_mem_nbrs_self _))
  refine ⟨fun i => [z, u].getD i z, fun s => [p, q].getD s z, ?_, coreSet_two rfl _⟩
  have hT : coreSet patFam1b (fun i => [z, u].getD i z) = {z, u} := coreSet_two rfl _
  apply realizes_of_nbrs
  · decide
  · intro i hi
    change i < 2 at hi
    interval_cases i
    · exact h.hz
    · exact h.hu
  · intro i hi j hj e
    change i < 2 at hi
    change j < 2 at hj
    interval_cases i <;> interval_cases j <;> simp_all
  · intro s hs
    change s < 2 at hs
    rw [hT]
    interval_cases s <;> simp [hp.2, hq.2]
  · intro s hs s' hs' hsc e
    change s < 2 at hs
    change s' < 2 at hs'
    interval_cases s <;> interval_cases s' <;> simp_all
  · intro i hi
    change i < 2 at hi
    interval_cases i
    · have e1 : ((Finset.range patFam1b.r).filter fun v => patFam1b.cA 0 v = true) = {1} := by
        decide
      have e2 : ((Finset.range patFam1b.m).filter fun s => patFam1b.sc s = 0) = ∅ := by decide
      rw [e1, e2, Finset.image_singleton, Finset.image_empty, Finset.union_empty]
      exact h.nz
    · have e1 : ((Finset.range patFam1b.r).filter fun v => patFam1b.cA 1 v = true) = {0} := by
        decide
      have e2 : ((Finset.range patFam1b.m).filter fun s => patFam1b.sc s = 1) = {0, 1} := by
        decide
      rw [e1, e2, Finset.image_singleton, Finset.image_insert, Finset.image_singleton]
      exact hNu
  · intro s hs hreq
    change s < 2 at hs
    interval_cases s <;> exact absurd rfl hreq

theorem realize_fam3a1 {y x₁ x₂ z : V} (h : Cfg3a w S y x₁ x₂ z) :
    ∃ c t : ℕ → V, Realizes patFam3a1 w S c t ∧ coreSet patFam3a1 c = {x₁, x₂} := by
  obtain ⟨hyx₁, hyx₂, hyz, hx₁x₂, hx₁z, hx₂z⟩ := nodup4 h.nd
  refine ⟨fun i => [x₁, x₂].getD i x₁, fun s => [y, z].getD s x₁, ?_, coreSet_two rfl _⟩
  have hT : coreSet patFam3a1 (fun i => [x₁, x₂].getD i x₁) = {x₁, x₂} := coreSet_two rfl _
  apply realizes_of_nbrs
  · decide
  · intro i hi
    change i < 2 at hi
    interval_cases i
    · exact h.hx₁
    · exact h.hx₂
  · intro i hi j hj e
    change i < 2 at hi
    change j < 2 at hj
    interval_cases i <;> interval_cases j <;> simp_all
  · intro s hs
    change s < 2 at hs
    rw [hT]
    interval_cases s <;> simp [hyx₁, hyx₂, hx₁z.symm, hx₂z.symm]
  · intro s hs s' hs' hsc e
    change s < 2 at hs
    change s' < 2 at hs'
    interval_cases s <;> interval_cases s' <;> simp_all [patFam3a1, Pat.sc]
  · intro i hi
    change i < 2 at hi
    interval_cases i
    · have e1 : ((Finset.range patFam3a1.r).filter fun v => patFam3a1.cA 0 v = true) = {1} := by
        decide
      have e2 : ((Finset.range patFam3a1.m).filter fun s => patFam3a1.sc s = 0) = {0} := by
        decide
      rw [e1, e2, Finset.image_singleton, Finset.image_singleton]
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      rw [h.n₁, Finset.pair_comm]; rfl
    · have e1 : ((Finset.range patFam3a1.r).filter fun v => patFam3a1.cA 1 v = true) = {0} := by
        decide
      have e2 : ((Finset.range patFam3a1.m).filter fun s => patFam3a1.sc s = 1) = {1} := by
        decide
      rw [e1, e2, Finset.image_singleton, Finset.image_singleton]
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      rw [h.n₂]; rfl
  · intro s hs hreq
    change s < 2 at hs
    interval_cases s
    · exact h.dy
    · exact h.dz

theorem realize_fam3a2 {y x₁ x₂ z : V} (h : Cfg3a w S y x₁ x₂ z) :
    ∃ c t : ℕ → V, Realizes patFam3a2 w S c t ∧ coreSet patFam3a2 c = {y, x₁, x₂, z} := by
  obtain ⟨hyx₁, hyx₂, hyz, hx₁x₂, hx₁z, hx₂z⟩ := nodup4 h.nd
  obtain ⟨p, q, hpq, hOy⟩ := Finset.card_eq_two.1 h.stubs_y
  obtain ⟨p', q', hpq', hOz⟩ := Finset.card_eq_two.1 h.stubs_z
  have hp : p ∈ nbrs w S y \ {y, x₁, x₂, z} := by rw [hOy]; simp
  have hq : q ∈ nbrs w S y \ {y, x₁, x₂, z} := by rw [hOy]; simp
  have hp' : p' ∈ nbrs w S z \ {y, x₁, x₂, z} := by rw [hOz]; simp
  have hq' : q' ∈ nbrs w S z \ {y, x₁, x₂, z} := by rw [hOz]; simp
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hp hq hp' hq'
  have hx₁y : x₁ ∈ nbrs w S y := nbrs_symm' h.hx₁ (mem_pair_left' h.n₁)
  have hx₂zN : x₂ ∈ nbrs w S z := nbrs_symm' h.hx₂ (mem_pair_right' h.n₂)
  have hx₂y : x₂ ∉ nbrs w S y := fun hm => by
    have := nbrs_symm' h.hy hm
    rw [h.n₂, Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with e | e
    · exact hyx₁ e
    · exact hyz e
  have hzy : z ∉ nbrs w S y := h.nyz
  have hyz' : y ∉ nbrs w S z := fun hm => hzy (nbrs_symm' h.hz hm)
  have hx₁z' : x₁ ∉ nbrs w S z := fun hm => by
    have := nbrs_symm' h.hz hm
    rw [h.n₁, Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with e | e
    · exact hyz e.symm
    · exact hx₂z e.symm
  have hNy : nbrs w S y = {x₁} ∪ {p, q} := nbrs_eq_of_out hOy hx₁y (by simp) (by
    intro v hv hvN
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact absurd hvN (not_mem_nbrs_self _)
    · rfl
    · exact absurd hvN hx₂y
    · exact absurd hvN hzy)
  have hNz : nbrs w S z = {x₂} ∪ {p', q'} := nbrs_eq_of_out hOz hx₂zN (by simp) (by
    intro v hv hvN
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact absurd hvN hyz'
    · exact absurd hvN hx₁z'
    · rfl
    · exact absurd hvN (not_mem_nbrs_self _))
  refine ⟨fun i => [y, x₁, x₂, z].getD i y, fun s => [p, q, p', q'].getD s y, ?_,
    coreSet_four rfl _⟩
  have hT : coreSet patFam3a2 (fun i => [y, x₁, x₂, z].getD i y) = {y, x₁, x₂, z} :=
    coreSet_four rfl _
  apply realizes_of_nbrs
  · decide
  · intro i hi
    change i < 4 at hi
    interval_cases i
    · exact h.hy
    · exact h.hx₁
    · exact h.hx₂
    · exact h.hz
  · intro i hi j hj e
    change i < 4 at hi
    change j < 4 at hj
    interval_cases i <;> interval_cases j <;> simp_all
  · intro s hs
    change s < 4 at hs
    rw [hT]
    interval_cases s <;> simp [hp.2, hq.2, hp'.2, hq'.2]
  · intro s hs s' hs' hsc e
    change s < 4 at hs
    change s' < 4 at hs'
    interval_cases s <;> interval_cases s' <;> simp_all [patFam3a2, Pat.sc]
  · intro i hi
    change i < 4 at hi
    interval_cases i
    · have e1 : ((Finset.range patFam3a2.r).filter fun v => patFam3a2.cA 0 v = true) = {1} := by
        decide
      have e2 : ((Finset.range patFam3a2.m).filter fun s => patFam3a2.sc s = 0) = {0, 1} := by
        decide
      rw [e1, e2, Finset.image_singleton, Finset.image_insert, Finset.image_singleton]
      exact hNy
    · have e1 : ((Finset.range patFam3a2.r).filter fun v => patFam3a2.cA 1 v = true) =
          {0, 2} := by decide
      have e2 : ((Finset.range patFam3a2.m).filter fun s => patFam3a2.sc s = 1) = ∅ := by
        decide
      rw [e1, e2, Finset.image_insert, Finset.image_singleton, Finset.image_empty,
        Finset.union_empty]
      exact h.n₁
    · have e1 : ((Finset.range patFam3a2.r).filter fun v => patFam3a2.cA 2 v = true) =
          {1, 3} := by decide
      have e2 : ((Finset.range patFam3a2.m).filter fun s => patFam3a2.sc s = 2) = ∅ := by
        decide
      rw [e1, e2, Finset.image_insert, Finset.image_singleton, Finset.image_empty,
        Finset.union_empty]
      exact h.n₂
    · have e1 : ((Finset.range patFam3a2.r).filter fun v => patFam3a2.cA 3 v = true) = {2} := by
        decide
      have e2 : ((Finset.range patFam3a2.m).filter fun s => patFam3a2.sc s = 3) = {2, 3} := by
        decide
      rw [e1, e2, Finset.image_singleton, Finset.image_insert, Finset.image_singleton]
      exact hNz
  · intro s hs hreq
    change s < 4 at hs
    interval_cases s <;> exact absurd rfl hreq

theorem realize_fam3b {y x₁ x₂ x₃ z : V} (h : Cfg3b w S y x₁ x₂ x₃ z) :
    ∃ c t : ℕ → V, Realizes patFam3b w S c t ∧ coreSet patFam3b c = {x₁, x₂, x₃, z} := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nodup5 h.nd
  obtain ⟨p, q, hpq, hOz⟩ := Finset.card_eq_two.1 h.stubs_z
  have hp : p ∈ nbrs w S z \ {x₁, x₂, x₃, z} := by rw [hOz]; simp
  have hq : q ∈ nbrs w S z \ {x₁, x₂, x₃, z} := by rw [hOz]; simp
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hp hq
  have hx₃z : x₃ ∈ nbrs w S z := nbrs_symm' h.hx₃ (mem_pair_right' h.n₃)
  have hx₁z : x₁ ∉ nbrs w S z := fun hm => by
    have := nbrs_symm' h.hz hm
    rw [h.n₁, Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with e | e
    · exact h4 e.symm
    · exact h9 e.symm
  have hx₂z : x₂ ∉ nbrs w S z := fun hm => by
    have := nbrs_symm' h.hz hm
    rw [h.n₂, Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with e | e
    · exact h7 e.symm
    · exact h10 e.symm
  have hNz : nbrs w S z = {x₃} ∪ {p, q} := nbrs_eq_of_out hOz hx₃z (by simp) (by
    intro v hv hvN
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact absurd hvN hx₁z
    · exact absurd hvN hx₂z
    · rfl
    · exact absurd hvN (not_mem_nbrs_self _))
  refine ⟨fun i => [x₁, x₂, x₃, z].getD i x₁, fun s => [y, p, q].getD s x₁, ?_,
    coreSet_four rfl _⟩
  have hT : coreSet patFam3b (fun i => [x₁, x₂, x₃, z].getD i x₁) = {x₁, x₂, x₃, z} :=
    coreSet_four rfl _
  apply realizes_of_nbrs
  · decide
  · intro i hi
    change i < 4 at hi
    interval_cases i
    · exact h.hx₁
    · exact h.hx₂
    · exact h.hx₃
    · exact h.hz
  · intro i hi j hj e
    change i < 4 at hi
    change j < 4 at hj
    interval_cases i <;> interval_cases j <;> simp_all
  · intro s hs
    change s < 3 at hs
    rw [hT]
    interval_cases s <;> simp [h1, h2, h3, h4, hp.2, hq.2]
  · intro s hs s' hs' hsc e
    change s < 3 at hs
    change s' < 3 at hs'
    interval_cases s <;> interval_cases s' <;> simp_all [patFam3b, Pat.sc]
  · intro i hi
    change i < 4 at hi
    interval_cases i
    · have e1 : ((Finset.range patFam3b.r).filter fun v => patFam3b.cA 0 v = true) = {1} := by
        decide
      have e2 : ((Finset.range patFam3b.m).filter fun s => patFam3b.sc s = 0) = {0} := by
        decide
      rw [e1, e2, Finset.image_singleton, Finset.image_singleton]
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      rw [h.n₁, Finset.pair_comm]; rfl
    · have e1 : ((Finset.range patFam3b.r).filter fun v => patFam3b.cA 1 v = true) =
          {0, 2} := by decide
      have e2 : ((Finset.range patFam3b.m).filter fun s => patFam3b.sc s = 1) = ∅ := by
        decide
      rw [e1, e2, Finset.image_insert, Finset.image_singleton, Finset.image_empty,
        Finset.union_empty]
      exact h.n₂
    · have e1 : ((Finset.range patFam3b.r).filter fun v => patFam3b.cA 2 v = true) =
          {1, 3} := by decide
      have e2 : ((Finset.range patFam3b.m).filter fun s => patFam3b.sc s = 2) = ∅ := by
        decide
      rw [e1, e2, Finset.image_insert, Finset.image_singleton, Finset.image_empty,
        Finset.union_empty]
      exact h.n₃
    · have e1 : ((Finset.range patFam3b.r).filter fun v => patFam3b.cA 3 v = true) = {2} := by
        decide
      have e2 : ((Finset.range patFam3b.m).filter fun s => patFam3b.sc s = 3) = {1, 2} := by
        decide
      rw [e1, e2, Finset.image_singleton, Finset.image_insert, Finset.image_singleton]
      exact hNz
  · intro s hs hreq
    change s < 3 at hs
    interval_cases s
    · exact h.dy
    · exact absurd rfl hreq
    · exact absurd rfl hreq

theorem realize_fam3c1 {y x₁ x₂ x₃ x₄ : V} (h : Cfg3c w S y x₁ x₂ x₃ x₄) :
    ∃ c t : ℕ → V, Realizes patFam3c1 w S c t ∧ coreSet patFam3c1 c = {x₁, x₂, x₃, x₄} := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nodup5 h.nd
  have hx₃x₄ : x₃ ∈ nbrs w S x₄ := nbrs_symm' h.hx₃ (mem_pair_right' h.n₃)
  obtain ⟨o, hox₃, hN₄⟩ := eq_pair_of_card_two h.d₄ hx₃x₄
  have ho : o ∈ nbrs w S x₄ := by rw [hN₄]; simp
  have hox₄ : o ≠ x₄ := (mem_nbrs.1 ho).1
  have hox₁ : o ≠ x₁ := fun e => by
    have := nbrs_symm' h.hx₄ ho
    rw [e, h.n₁, Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with e' | e'
    · exact h4 e'.symm
    · exact h9 e'.symm
  have hox₂ : o ≠ x₂ := fun e => by
    have := nbrs_symm' h.hx₄ ho
    rw [e, h.n₂, Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with e' | e'
    · exact h7 e'.symm
    · exact h10 e'.symm
  refine ⟨fun i => [x₁, x₂, x₃, x₄].getD i x₁, fun s => [y, o].getD s x₁, ?_,
    coreSet_four rfl _⟩
  have hT : coreSet patFam3c1 (fun i => [x₁, x₂, x₃, x₄].getD i x₁) = {x₁, x₂, x₃, x₄} :=
    coreSet_four rfl _
  apply realizes_of_nbrs
  · decide
  · intro i hi
    change i < 4 at hi
    interval_cases i
    · exact h.hx₁
    · exact h.hx₂
    · exact h.hx₃
    · exact h.hx₄
  · intro i hi j hj e
    change i < 4 at hi
    change j < 4 at hj
    interval_cases i <;> interval_cases j <;> simp_all
  · intro s hs
    change s < 2 at hs
    rw [hT]
    interval_cases s <;> simp [h1, h2, h3, h4, hox₁, hox₂, hox₃, hox₄]
  · intro s hs s' hs' hsc e
    change s < 2 at hs
    change s' < 2 at hs'
    interval_cases s <;> interval_cases s' <;> simp_all [patFam3c1, Pat.sc]
  · intro i hi
    change i < 4 at hi
    interval_cases i
    · have e1 : ((Finset.range patFam3c1.r).filter fun v => patFam3c1.cA 0 v = true) = {1} := by
        decide
      have e2 : ((Finset.range patFam3c1.m).filter fun s => patFam3c1.sc s = 0) = {0} := by
        decide
      rw [e1, e2, Finset.image_singleton, Finset.image_singleton]
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      rw [h.n₁, Finset.pair_comm]; rfl
    · have e1 : ((Finset.range patFam3c1.r).filter fun v => patFam3c1.cA 1 v = true) =
          {0, 2} := by decide
      have e2 : ((Finset.range patFam3c1.m).filter fun s => patFam3c1.sc s = 1) = ∅ := by
        decide
      rw [e1, e2, Finset.image_insert, Finset.image_singleton, Finset.image_empty,
        Finset.union_empty]
      exact h.n₂
    · have e1 : ((Finset.range patFam3c1.r).filter fun v => patFam3c1.cA 2 v = true) =
          {1, 3} := by decide
      have e2 : ((Finset.range patFam3c1.m).filter fun s => patFam3c1.sc s = 2) = ∅ := by
        decide
      rw [e1, e2, Finset.image_insert, Finset.image_singleton, Finset.image_empty,
        Finset.union_empty]
      exact h.n₃
    · have e1 : ((Finset.range patFam3c1.r).filter fun v => patFam3c1.cA 3 v = true) = {2} := by
        decide
      have e2 : ((Finset.range patFam3c1.m).filter fun s => patFam3c1.sc s = 3) = {1} := by
        decide
      rw [e1, e2, Finset.image_singleton, Finset.image_singleton]
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      rw [hN₄]; rfl
  · intro s hs hreq
    change s < 2 at hs
    interval_cases s
    · exact h.dy
    · exact absurd rfl hreq

theorem realize_fam3c2 {y x₁ x₂ x₃ x₄ : V} (h : Cfg3c w S y x₁ x₂ x₃ x₄) :
    ∃ c t : ℕ → V, Realizes patFam3c2 w S c t ∧ coreSet patFam3c2 c = {y, x₁, x₂, x₃} := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nodup5 h.nd
  obtain ⟨p, q, hpq, hOy⟩ := Finset.card_eq_two.1 h.stubs_y
  have hp : p ∈ nbrs w S y \ {y, x₁, x₂, x₃} := by rw [hOy]; simp
  have hq : q ∈ nbrs w S y \ {y, x₁, x₂, x₃} := by rw [hOy]; simp
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hp hq
  have hx₁y : x₁ ∈ nbrs w S y := nbrs_symm' h.hx₁ (mem_pair_left' h.n₁)
  have hx₂y : x₂ ∉ nbrs w S y := fun hm => by
    have := nbrs_symm' h.hy hm
    rw [h.n₂, Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with e | e
    · exact h1 e
    · exact h3 e
  have hx₃y : x₃ ∉ nbrs w S y := fun hm => by
    have := nbrs_symm' h.hy hm
    rw [h.n₃, Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with e | e
    · exact h2 e
    · exact h4 e
  have hNy : nbrs w S y = {x₁} ∪ {p, q} := nbrs_eq_of_out hOy hx₁y (by simp) (by
    intro v hv hvN
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact absurd hvN (not_mem_nbrs_self _)
    · rfl
    · exact absurd hvN hx₂y
    · exact absurd hvN hx₃y)
  refine ⟨fun i => [y, x₁, x₂, x₃].getD i y, fun s => [p, q, x₄].getD s y, ?_,
    coreSet_four rfl _⟩
  have hT : coreSet patFam3c2 (fun i => [y, x₁, x₂, x₃].getD i y) = {y, x₁, x₂, x₃} :=
    coreSet_four rfl _
  apply realizes_of_nbrs
  · decide
  · intro i hi
    change i < 4 at hi
    interval_cases i
    · exact h.hy
    · exact h.hx₁
    · exact h.hx₂
    · exact h.hx₃
  · intro i hi j hj e
    change i < 4 at hi
    change j < 4 at hj
    interval_cases i <;> interval_cases j <;> simp_all
  · intro s hs
    change s < 3 at hs
    rw [hT]
    interval_cases s <;> simp [hp.2, hq.2, h4.symm, h7.symm, h9.symm, h10.symm]
  · intro s hs s' hs' hsc e
    change s < 3 at hs
    change s' < 3 at hs'
    interval_cases s <;> interval_cases s' <;> simp_all [patFam3c2, Pat.sc]
  · intro i hi
    change i < 4 at hi
    interval_cases i
    · have e1 : ((Finset.range patFam3c2.r).filter fun v => patFam3c2.cA 0 v = true) = {1} := by
        decide
      have e2 : ((Finset.range patFam3c2.m).filter fun s => patFam3c2.sc s = 0) = {0, 1} := by
        decide
      rw [e1, e2, Finset.image_singleton, Finset.image_insert, Finset.image_singleton]
      exact hNy
    · have e1 : ((Finset.range patFam3c2.r).filter fun v => patFam3c2.cA 1 v = true) =
          {0, 2} := by decide
      have e2 : ((Finset.range patFam3c2.m).filter fun s => patFam3c2.sc s = 1) = ∅ := by
        decide
      rw [e1, e2, Finset.image_insert, Finset.image_singleton, Finset.image_empty,
        Finset.union_empty]
      exact h.n₁
    · have e1 : ((Finset.range patFam3c2.r).filter fun v => patFam3c2.cA 2 v = true) =
          {1, 3} := by decide
      have e2 : ((Finset.range patFam3c2.m).filter fun s => patFam3c2.sc s = 2) = ∅ := by
        decide
      rw [e1, e2, Finset.image_insert, Finset.image_singleton, Finset.image_empty,
        Finset.union_empty]
      exact h.n₂
    · have e1 : ((Finset.range patFam3c2.r).filter fun v => patFam3c2.cA 3 v = true) = {2} := by
        decide
      have e2 : ((Finset.range patFam3c2.m).filter fun s => patFam3c2.sc s = 3) = {2} := by
        decide
      rw [e1, e2, Finset.image_singleton, Finset.image_singleton]
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      rw [h.n₃]; rfl
  · intro s hs hreq
    change s < 3 at hs
    interval_cases s
    · exact absurd rfl hreq
    · exact absurd rfl hreq
    · exact h.d₄

/-! ### Family hypotheses from passed checks -/

/-- The check of `P` passed, for every member of the first block (possibly split into ranges). -/
def Checked (MS : List Mem) (P : Pat) (g : ℕ) (thr : ℕ → ℕ → ℕ → Bool) : Prop :=
  ∀ k₀ < MS.length, ∃ lo hi, lo ≤ k₀ ∧ k₀ < hi ∧ checkPat MS P g thr lo hi = true

theorem checked_of {MS : List Mem} {P : Pat} {g : ℕ} {thr : ℕ → ℕ → ℕ → Bool}
    (h : checkPat MS P g thr 0 MS.length = true) : Checked MS P g thr :=
  fun _ hk => ⟨0, MS.length, Nat.zero_le _, hk, h⟩

/-- A check split into ranges of the first block's member that cover all members. -/
theorem checked_of_ranges {MS : List Mem} {P : Pat} {g : ℕ} {thr : ℕ → ℕ → ℕ → Bool}
    (ranges : List (ℕ × ℕ)) (hcov : ∀ k₀ < MS.length, ∃ r ∈ ranges, r.1 ≤ k₀ ∧ k₀ < r.2)
    (hok : ∀ r ∈ ranges, checkPat MS P g thr r.1 r.2 = true) : Checked MS P g thr := by
  intro k₀ hk
  obtain ⟨r, hr, h1, h2⟩ := hcov k₀ hk
  exact ⟨r.1, r.2, h1, h2, hok r hr⟩

/-- **The jobs of a closure file** (`checkJobs`): the member data, and each listed check. -/
theorem checkJobs_sound {MS : List Mem} {g : ℕ} {thr : ℕ → ℕ → ℕ → Bool} {mem : Bool}
    {jobs : List (Pat × ℕ × ℕ)} (h : checkJobs MS g thr mem jobs = true) :
    (mem = true → MS.all memberOK = true) ∧
      ∀ j ∈ jobs, checkPat MS j.1 g thr j.2.1 j.2.2 = true := by
  unfold checkJobs at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun hm => ?_, fun j hj => h.2 j hj⟩
  have h1 := h.1
  rw [hm, Bool.not_true, Bool.false_or, List.all_map] at h1
  exact h1

variable {MS : List Mem} {g : ℕ} {β : ℝ} {thr : ℕ → ℕ → ℕ → Bool}

theorem fam2_of_check (hchk : Checked MS patFam2 g thr)
    (hthr : ∀ S : Finset V, thr (pm w S) (edges w S).card S.card = true → phi w S ≤ β) :
    Fam2 (IsoExc (memL MS)) g β w := by
  intro S x y₁ y₂ hset hcfg hbad
  obtain ⟨c, t, hR, hT⟩ := realize_fam2 hcfg
  exact hthr S (closure_sound hchk (by decide) (by decide) hR hset.cls hset.nexc
    (by rw [hT]; exact hbad))

theorem fam3a₁_of_check (hchk : Checked MS patFam3a1 g thr)
    (hthr : ∀ S : Finset V, thr (pm w S) (edges w S).card S.card = true → phi w S ≤ β) :
    Fam3a₁ (IsoExc (memL MS)) g β w := by
  intro S y x₁ x₂ z hset hcfg hbad
  obtain ⟨c, t, hR, hT⟩ := realize_fam3a1 hcfg
  exact hthr S (closure_sound hchk (by decide) (by decide) hR hset.cls hset.nexc
    (by rw [hT]; exact hbad))

theorem fam3a₂_of_check (hchk : Checked MS patFam3a2 g thr)
    (hthr : ∀ S : Finset V, thr (pm w S) (edges w S).card S.card = true → phi w S ≤ β) :
    Fam3a₂ (IsoExc (memL MS)) g β w := by
  intro S y x₁ x₂ z hset hcfg hbad
  obtain ⟨c, t, hR, hT⟩ := realize_fam3a2 hcfg
  exact hthr S (closure_sound hchk (by decide) (by decide) hR hset.cls hset.nexc
    (by rw [hT]; exact hbad))

theorem fam3b_of_check (hchk : Checked MS patFam3b g thr)
    (hthr : ∀ S : Finset V, thr (pm w S) (edges w S).card S.card = true → phi w S ≤ β) :
    Fam3b (IsoExc (memL MS)) g β w := by
  intro S y x₁ x₂ x₃ z hset hcfg hbad
  obtain ⟨c, t, hR, hT⟩ := realize_fam3b hcfg
  exact hthr S (closure_sound hchk (by decide) (by decide) hR hset.cls hset.nexc
    (by rw [hT]; exact hbad))

theorem fam3c₁_of_check (hchk : Checked MS patFam3c1 g thr)
    (hthr : ∀ S : Finset V, thr (pm w S) (edges w S).card S.card = true → phi w S ≤ β) :
    Fam3c₁ (IsoExc (memL MS)) g β w := by
  intro S y x₁ x₂ x₃ x₄ hset hcfg hbad
  obtain ⟨c, t, hR, hT⟩ := realize_fam3c1 hcfg
  exact hthr S (closure_sound hchk (by decide) (by decide) hR hset.cls hset.nexc
    (by rw [hT]; exact hbad))

theorem fam3c₂_of_check (hchk : Checked MS patFam3c2 g thr)
    (hthr : ∀ S : Finset V, thr (pm w S) (edges w S).card S.card = true → phi w S ≤ β) :
    Fam3c₂ (IsoExc (memL MS)) g β w := by
  intro S y x₁ x₂ x₃ x₄ hset hcfg hbad
  obtain ⟨c, t, hR, hT⟩ := realize_fam3c2 hcfg
  exact hthr S (closure_sound hchk (by decide) (by decide) hR hset.cls hset.nexc
    (by rw [hT]; exact hbad))

/-- `Fam1`: `d(u) = 1` is `K₂`, `d(u) = 2, 3` are the patterns `Fam1a`, `Fam1b`. -/
theorem fam1_of_check (h1a : Checked MS patFam1a g thr) (h1b : Checked MS patFam1b g thr)
    (hK2 : ∀ S : Finset V, InClass g w S → S.card = 2 → IsoExc (memL MS) w S)
    (hthr : ∀ S : Finset V, thr (pm w S) (edges w S).card S.card = true → phi w S ≤ β) :
    Fam1 (IsoExc (memL MS)) g β w := by
  intro S z u hset hcfg hbad
  have hd1 := hcfg.one_le
  have hd3 := hset.cls.maxdeg u hcfg.hu
  rcases (show (nbrs w S u).card = 1 ∨ (nbrs w S u).card = 2 ∨ (nbrs w S u).card = 3 by omega)
    with hd | hd | hd
  · exfalso
    apply hset.nexc
    apply hK2 S hset.cls
    have hzu : z ∈ nbrs w S u := nbrs_symm' hcfg.hz hcfg.mem_u
    have hnu : nbrs w S u = {z} := by
      obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hd
      rw [ha, Finset.mem_singleton] at hzu
      rw [ha, hzu]
    have hsub : S ⊆ {z, u} := by
      intro b hb
      by_contra hbK
      obtain ⟨v, hv, t, ht, hadj⟩ :=
        exists_boundary hset.cls.conn (Finset.mem_insert_self z {u}) hcfg.hz hb hbK
      have htv := (gAdj_iff.1 hadj).2
      rcases Finset.mem_insert.1 hv with e | hv'
      · rw [e, hcfg.nz, Finset.mem_singleton] at htv
        exact ht (by rw [htv]; simp)
      · rw [Finset.mem_singleton] at hv'
        rw [hv', hnu, Finset.mem_singleton] at htv
        exact ht (by rw [htv]; simp)
    rw [Finset.Subset.antisymm hsub (pair_subset' hcfg.hz hcfg.hu), Finset.card_pair hcfg.ne]
  · obtain ⟨c, t, hR, hT⟩ := realize_fam1a hcfg hd
    exact hthr S (closure_sound h1a (by decide) (by decide) hR hset.cls hset.nexc
      (by rw [hT]; exact hbad))
  · obtain ⟨c, t, hR, hT⟩ := realize_fam1b hcfg hd
    exact hthr S (closure_sound h1b (by decide) (by decide) hR hset.cls hset.nexc
      (by rw [hT]; exact hbad))

/-! ### Members, `K₂` and short cycles -/

/-- **Member data** from the check `memberOK`. -/
theorem memberHyp_of (hok : MS.all memberOK = true) (g : ℕ) (w : Sym2 V → ℕ) :
    MemberHyp (IsoExc (memL MS)) g w := by
  apply memberHyp_isoExc
  intro n wM hwM
  simp only [memL, List.mem_map, List.mem_filter, beq_iff_eq] at hwM
  obtain ⟨M, ⟨hM, rfl⟩, rfl⟩ := hwM
  exact phi_le_one_of_memberOK (List.all_eq_true.1 hok M hM)

/-- `K₂`. -/
def memK2 : Mem := ⟨2, [(0, 1)]⟩

/-- **`K₂` is exceptional** when it is listed. -/
theorem hK2_of {k : ℕ} (hk : k < MS.length) (hM : MS.getD k default = memK2) (g : ℕ)
    (w : Sym2 V → ℕ) : ∀ S : Finset V, InClass g w S → S.card = 2 → IsoExc (memL MS) w S := by
  intro S hS h2
  have key : ∀ M : Mem, M = memK2 →
      ∃ f : Fin M.n → V, IsoOn f (M.w M.n) Finset.univ w S := by
    rintro M rfl
    exact isoOn_two (by decide) hS.conn h2
  obtain ⟨f, hf⟩ := key _ hM
  exact isoExc_of_member hk hf

/-- **The short cycles**: a cycle of the class shorter than `2j₀` is listed (or violates the
girth). -/
theorem hsmall_of_cycles {j₀ : ℕ}
    (hcyc : ∀ n, g ≤ n → n < 2 * j₀ → Even n → ∃ k < MS.length, MS.getD k default = memCyc n)
    (w : Sym2 V → ℕ) : ∀ S : Finset V, InClass g w S → (∀ v ∈ S, (nbrs w S v).card = 2) →
      Even S.card → S.card < 2 * j₀ → IsoExc (memL MS) w S := by
  intro S hS h2 heven hlt
  obtain ⟨h3, ⟨e, he⟩, a, t, hcy, hlen⟩ := cycle_iso hS.conn h2
  by_cases hgn : g ≤ S.card
  · obtain ⟨k, hk, hMk⟩ := hcyc S.card hgn hlt heven
    have key : ∀ M : Mem, M = memCyc S.card →
        ∃ f : Fin M.n → V, IsoOn f (M.w M.n) Finset.univ w S := by
      rintro M rfl
      exact ⟨e, he⟩
    obtain ⟨f, hf⟩ := key _ hMk
    exact isoExc_of_member hk hf
  · exfalso
    have := hS.girth a t hcy
    omega

end Cl

end Eppstein
