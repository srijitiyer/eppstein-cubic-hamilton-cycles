import EppsteinClosureLemmas

/-!
# The closure checker: realizations of a pattern and the gluing identity (Milestone 5)

A real graph `H = (w, S)` *realizes* a pattern `P` (`Realizes P w S c t`) through
* an injective core map `c : {0, …, r-1} → S` whose adjacency is the pattern's (`c_adj`);
* a stub map `t : {0, …, m-1} → S \ T` (`T = coreSet P c`): stub `s` is the edge `c (sc s) — t s`;
  stubs at the same core vertex end at different vertices (`t_inj`), every edge from a core vertex
  to `S \ T` is a stub (`t_cover`), and the far ends have the required degrees (`t_deg`).

**The gluing identity** (`pm_eq_sum_glTerms`): `pm(H) = ∑_{U ∈ glTerms P} leafH U`, where
`leafH U = pm(S \ T \ t(U))` if the stubs of `U` have distinct ends, and `0` otherwise. It is
`pm_expand` at the core vertices `0, 1, …, r-1` in turn (`glAux_sum`, `glue_step`); this is
design decision 5 of `M4_STATUS.txt`.
-/

set_option linter.unusedSectionVars false

namespace Eppstein

namespace Cl

open Finset Classical

/-! ### Sums and products over filtered ranges -/

theorem sum_map_filter_range (p : ℕ → Bool) (f : ℕ → ℕ) : ∀ n,
    (((List.range n).filter p).map f).sum =
      ∑ i ∈ (Finset.range n).filter (fun i => p i = true), f i
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.filter_append, List.map_append, List.sum_append,
      sum_map_filter_range p f n, Finset.range_succ, Finset.filter_insert]
    by_cases h : p n = true
    · rw [if_pos h, Finset.sum_insert (by simp)]
      simp [h, add_comm]
    · rw [if_neg h]
      simp [h]

theorem prod_map_filter_range (p : ℕ → Bool) (f : ℕ → ℕ) : ∀ n,
    (((List.range n).filter p).map f).prod =
      ∏ i ∈ (Finset.range n).filter (fun i => p i = true), f i
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.filter_append, List.map_append, List.prod_append,
      prod_map_filter_range p f n, Finset.range_succ, Finset.filter_insert]
    by_cases h : p n = true
    · rw [if_pos h, Finset.prod_insert (by simp)]
      simp [h, mul_comm]
    · rw [if_neg h]
      simp [h]

theorem sum_map_flatMap {α : Type} (L : List α) (f : α → List ℕ) (g : ℕ → ℕ) :
    ((L.flatMap f).map g).sum = (L.map fun x => ((f x).map g).sum).sum := by
  induction L with
  | nil => simp
  | cons x L ih => simp [List.flatMap_cons, List.sum_append, ih]

theorem testBit_or_two_pow (x i j : ℕ) :
    (x ||| 2 ^ i).testBit j = (x.testBit j || decide (i = j)) := by
  rw [Nat.testBit_or, Nat.testBit_two_pow]

/-! ### Realizations -/

variable {V : Type*} [DecidableEq V]

/-- The core set `T = c({0, …, r-1})`. -/
def coreSet (P : Pat) (c : ℕ → V) : Finset V := (Finset.range P.r).image c

/-- **`(w, S)` realizes the pattern `P`** with core map `c` and stub map `t`. -/
structure Realizes (P : Pat) (w : Sym2 V → ℕ) (S : Finset V) (c t : ℕ → V) : Prop where
  c_mem : ∀ u < P.r, c u ∈ S
  c_inj : ∀ u < P.r, ∀ v < P.r, c u = c v → u = v
  c_adj : ∀ u < P.r, ∀ v < P.r, u ≠ v → (w s(c u, c v) ≠ 0 ↔ P.cA u v = true)
  sc_lt : ∀ s < P.m, P.sc s < P.r
  t_mem : ∀ s < P.m, t s ∈ S \ coreSet P c
  t_adj : ∀ s < P.m, w s(c (P.sc s), t s) ≠ 0
  t_inj : ∀ s < P.m, ∀ s' < P.m, P.sc s = P.sc s' → t s = t s' → s = s'
  t_cover : ∀ u < P.r, ∀ v ∈ S \ coreSet P c, w s(c u, v) ≠ 0 → ∃ s < P.m, P.sc s = u ∧ t s = v
  t_deg : ∀ s < P.m, P.req s ≠ 0 → (nbrs w S (t s)).card = P.req s

namespace Realizes

variable {P : Pat} {w : Sym2 V → ℕ} {S : Finset V} {c t : ℕ → V}

theorem mem_coreSet {u : ℕ} (hu : u < P.r) : c u ∈ coreSet P c :=
  Finset.mem_image_of_mem c (Finset.mem_range.2 hu)

theorem coreSet_sub (hR : Realizes P w S c t) : coreSet P c ⊆ S := by
  intro v hv
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
  exact hR.c_mem u (Finset.mem_range.1 hu)

theorem t_S (hR : Realizes P w S c t) {s : ℕ} (hs : s < P.m) : t s ∈ S :=
  (Finset.mem_sdiff.1 (hR.t_mem s hs)).1

theorem t_notT (hR : Realizes P w S c t) {s : ℕ} (hs : s < P.m) : t s ∉ coreSet P c :=
  (Finset.mem_sdiff.1 (hR.t_mem s hs)).2

theorem t_ne_c (hR : Realizes P w S c t) {s u : ℕ} (hs : s < P.m) (hu : u < P.r) : t s ≠ c u :=
  fun e => hR.t_notT hs (e ▸ mem_coreSet hu)

theorem coreSet_nonempty (hr : 0 < P.r) : (coreSet P c).Nonempty :=
  ⟨c 0, mem_coreSet hr⟩

end Realizes

/-! ### The gluing identity -/

/-- The core vertices of the mask `cu`. -/
def cSet (P : Pat) (c : ℕ → V) (cu : ℕ) : Finset V :=
  ((Finset.range P.r).filter fun u => cu.testBit u = true).image c

/-- The ends of the stubs of the mask `U`. -/
def tSet (P : Pat) (t : ℕ → V) (U : ℕ) : Finset V :=
  ((Finset.range P.m).filter fun s => U.testBit s = true).image t

/-- The stubs of `U` have distinct ends. -/
def TInj (P : Pat) (t : ℕ → V) (U : ℕ) : Prop :=
  ∀ s < P.m, ∀ s' < P.m, U.testBit s = true → U.testBit s' = true → t s = t s' → s = s'

/-- The leaf value: `pm` of the child minus the ends of `U`, or `0`. -/
noncomputable def leafH (P : Pat) (w : Sym2 V → ℕ) (S : Finset V) (c t : ℕ → V) (U : ℕ) : ℕ :=
  if TInj P t U then pm w ((S \ coreSet P c) \ tSet P t U) else 0

theorem mem_cSet {P : Pat} {c : ℕ → V} {cu : ℕ} {v : V} :
    v ∈ cSet P c cu ↔ ∃ u < P.r, cu.testBit u = true ∧ c u = v := by
  simp [cSet, and_assoc]

theorem mem_tSet {P : Pat} {t : ℕ → V} {U : ℕ} {v : V} :
    v ∈ tSet P t U ↔ ∃ s < P.m, U.testBit s = true ∧ t s = v := by
  simp [tSet, and_assoc]

theorem TInj.mono {P : Pat} {t : ℕ → V} {U U' : ℕ} (h : TInj P t U')
    (hsub : ∀ s, U.testBit s = true → U'.testBit s = true) : TInj P t U :=
  fun s hs s' hs' h1 h2 e => h s hs s' hs' (hsub s h1) (hsub s' h2) e

variable {P : Pat} {w : Sym2 V → ℕ} {S : Finset V} {c t : ℕ → V}

/-- Adding a stub whose core vertex is unused keeps the ends distinct iff its end is new. -/
theorem tInj_or_iff (hR : Realizes P w S c t) {U s : ℕ} (hs : s < P.m) (hUs : U.testBit s = false)
    (hinj : TInj P t U) : TInj P t (U ||| 2 ^ s) ↔ t s ∉ tSet P t U := by
  constructor
  · intro h hmem
    obtain ⟨s'', hs'', hb, e⟩ := mem_tSet.1 hmem
    have := h s hs s'' hs'' (by rw [testBit_or_two_pow]; simp)
      (by rw [testBit_or_two_pow]; simp [hb]) e.symm
    subst this
    rw [hb] at hUs
    exact absurd hUs (by simp)
  · intro hnot s₁ hs₁ s₂ hs₂ h1 h2 e
    rw [testBit_or_two_pow] at h1 h2
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h1 h2
    rcases h1 with h1 | rfl <;> rcases h2 with h2 | rfl
    · exact hinj s₁ hs₁ s₂ hs₂ h1 h2 e
    · exact absurd (mem_tSet.2 ⟨s₁, hs₁, h1, e⟩) hnot
    · exact absurd (mem_tSet.2 ⟨s₂, hs₂, h2, e.symm⟩) hnot
    · rfl

/-- **One expansion step** at the core vertex `i`. -/
theorem glue_step (hR : Realizes P w S c t) {cu U i : ℕ} (hi : i < P.r)
    (hcu : cu.testBit i = false)
    (hU : ∀ s, U.testBit s = true → s < P.m ∧ cu.testBit (P.sc s) = true) (hinj : TInj P t U) :
    pm w (S \ (cSet P c cu ∪ tSet P t U)) =
      ∑ j ∈ (Finset.range P.r).filter (fun j => (P.cA i j && !cu.testBit j) = true),
          pm w (S \ (cSet P c (cu ||| 2 ^ i ||| 2 ^ j) ∪ tSet P t U)) +
        ∑ s ∈ (Finset.range P.m).filter (fun s => (P.sc s == i) = true),
          (if TInj P t (U ||| 2 ^ s) then
            pm w (S \ (cSet P c (cu ||| 2 ^ i) ∪ tSet P t (U ||| 2 ^ s))) else 0) := by
  set R := cSet P c cu ∪ tSet P t U with hRdef
  set J := (Finset.range P.r).filter (fun j => (P.cA i j && !cu.testBit j) = true) with hJ
  set Sg := (Finset.range P.m).filter (fun s => (P.sc s == i) = true) with hSg
  set Sg' := Sg.filter (fun s => t s ∉ tSet P t U) with hSg'
  clear_value R J Sg Sg'
  -- membership in `S \ R`
  have hcR : ∀ u < P.r, (c u ∈ R ↔ cu.testBit u = true) := by
    intro u hu
    rw [hRdef, Finset.mem_union, mem_cSet, mem_tSet]
    constructor
    · rintro (⟨u', hu', hb, e⟩ | ⟨s, hs, -, e⟩)
      · rwa [hR.c_inj u' hu' u hu e] at hb
      · exact absurd e (hR.t_ne_c hs hu)
    · intro hb; exact Or.inl ⟨u, hu, hb, rfl⟩
  have htR : ∀ s < P.m, (t s ∈ R ↔ t s ∈ tSet P t U) := by
    intro s hs
    rw [hRdef, Finset.mem_union, mem_cSet]
    constructor
    · rintro (⟨u', hu', -, e⟩ | h)
      · exact absurd e.symm (hR.t_ne_c hs hu')
      · exact h
    · exact Or.inr
  have hci : c i ∈ S \ R := Finset.mem_sdiff.2 ⟨hR.c_mem i hi, fun h => by
    rw [hcR i hi, hcu] at h; exact Bool.false_ne_true h⟩
  -- the neighbours of `c i` in `S \ R`
  have hnb : nbrs w (S \ R) (c i) = J.image c ∪ Sg'.image t := by
    ext y
    rw [nbrs_sdiff_eq, Finset.mem_sdiff, mem_nbrs]
    constructor
    · rintro ⟨⟨hyne, hyS, hw⟩, hyR⟩
      apply Finset.mem_union.2
      by_cases hyT : y ∈ coreSet P c
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hyT
        have hj' := Finset.mem_range.1 hj
        have hji : j ≠ i := fun e => hyne (by rw [e])
        refine Or.inl (Finset.mem_image.2 ⟨j, ?_, rfl⟩)
        rw [hJ, Finset.mem_filter]
        refine ⟨hj, ?_⟩
        have h1 := (hR.c_adj i hi j hj' (Ne.symm hji)).1 hw
        have h2 : cu.testBit j = false := by
          cases hb : cu.testBit j
          · rfl
          · exact absurd ((hcR j hj').2 hb) hyR
        simp [h1, h2]
      · obtain ⟨s, hs, hsi, rfl⟩ := hR.t_cover i hi y (Finset.mem_sdiff.2 ⟨hyS, hyT⟩) hw
        refine Or.inr (Finset.mem_image.2 ⟨s, ?_, rfl⟩)
        rw [hSg', hSg, Finset.mem_filter, Finset.mem_filter]
        exact ⟨⟨Finset.mem_range.2 hs, by simp [hsi]⟩, fun h => hyR ((htR s hs).2 h)⟩
    · intro hy
      rcases Finset.mem_union.1 hy with hy | hy
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy
        rw [hJ, Finset.mem_filter, Finset.mem_range] at hj
        obtain ⟨hj', hb⟩ := hj
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hb
        have hji : j ≠ i := fun e => by rw [e, Pat.cA_self] at hb; exact Bool.false_ne_true hb.1
        refine ⟨⟨fun e => hji (hR.c_inj j hj' i hi e), hR.c_mem j hj', ?_⟩, fun h => ?_⟩
        · exact (hR.c_adj i hi j hj' (Ne.symm hji)).2 hb.1
        · rw [hcR j hj', hb.2] at h; exact Bool.false_ne_true h
      · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hy
        rw [hSg', hSg, Finset.mem_filter, Finset.mem_filter, Finset.mem_range] at hs
        obtain ⟨⟨hs', hsi⟩, hnot⟩ := hs
        have hsi' : P.sc s = i := by simpa using hsi
        refine ⟨⟨hR.t_ne_c hs' hi, hR.t_S hs', ?_⟩, fun h => hnot ((htR s hs').1 h)⟩
        rw [← hsi']; exact hR.t_adj s hs'
  rw [pm_expand hci, hnb, Finset.sum_union]
  · congr 1
    · rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun j hj => ?_
        rw [hJ, Finset.mem_filter, Finset.mem_range] at hj
        congr 1
        ext v
        simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_union, mem_cSet, mem_tSet,
          testBit_or_two_pow, Bool.or_eq_true, decide_eq_true_eq, hRdef]
        constructor
        · rintro ⟨hvj, hvi, hvS, hvR⟩
          refine ⟨hvS, ?_⟩
          rintro (⟨u, hu, hb, rfl⟩ | h)
          · rcases hb with (hb | rfl) | rfl
            · exact hvR (Or.inl ⟨u, hu, hb, rfl⟩)
            · exact hvi rfl
            · exact hvj rfl
          · exact hvR (Or.inr h)
        · rintro ⟨hvS, hvR⟩
          refine ⟨fun e => hvR (Or.inl ⟨j, hj.1, Or.inr rfl, e.symm⟩),
            fun e => hvR (Or.inl ⟨i, hi, Or.inl (Or.inr rfl), e.symm⟩), hvS, ?_⟩
          rintro (⟨u, hu, hb, rfl⟩ | h)
          · exact hvR (Or.inl ⟨u, hu, Or.inl (Or.inl hb), rfl⟩)
          · exact hvR (Or.inr h)
      · intro j₁ hj₁ j₂ hj₂ e
        simp only [hJ, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj₁ hj₂
        exact hR.c_inj j₁ hj₁.1 j₂ hj₂.1 e
    · rw [Finset.sum_image, hSg', Finset.sum_filter]
      · refine Finset.sum_congr rfl fun s hs => ?_
        rw [hSg, Finset.mem_filter, Finset.mem_range] at hs
        have hsi : P.sc s = i := by simpa using hs.2
        have hUs : U.testBit s = false := by
          cases hb : U.testBit s
          · rfl
          · have := (hU s hb).2
            rw [hsi, hcu] at this
            exact absurd this (by simp)
        by_cases hnew : t s ∉ tSet P t U
        · rw [if_pos hnew, if_pos ((tInj_or_iff hR hs.1 hUs hinj).2 hnew)]
          congr 1
          ext v
          simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_union, mem_cSet, mem_tSet,
            testBit_or_two_pow, Bool.or_eq_true, decide_eq_true_eq, hRdef]
          constructor
          · rintro ⟨hvt, hvi, hvS, hvR⟩
            refine ⟨hvS, ?_⟩
            rintro (⟨u, hu, hb, rfl⟩ | ⟨s', hs', hb, rfl⟩)
            · rcases hb with hb | rfl
              · exact hvR (Or.inl ⟨u, hu, hb, rfl⟩)
              · exact hvi rfl
            · rcases hb with hb | rfl
              · exact hvR (Or.inr ⟨s', hs', hb, rfl⟩)
              · exact hvt rfl
          · rintro ⟨hvS, hvR⟩
            refine ⟨fun e => hvR (Or.inr ⟨s, hs.1, Or.inr rfl, e.symm⟩),
              fun e => hvR (Or.inl ⟨i, hi, Or.inr rfl, e.symm⟩), hvS, ?_⟩
            rintro (⟨u, hu, hb, rfl⟩ | ⟨s', hs', hb, rfl⟩)
            · exact hvR (Or.inl ⟨u, hu, Or.inl hb, rfl⟩)
            · exact hvR (Or.inr ⟨s', hs', Or.inl hb, rfl⟩)
        · rw [if_neg hnew, if_neg (fun h => hnew ((tInj_or_iff hR hs.1 hUs hinj).1 h))]
      · intro s₁ hs₁ s₂ hs₂ e
        simp only [hSg', hSg, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hs₁ hs₂
        have h1 : P.sc s₁ = i := by simpa using hs₁.1.2
        have h2 : P.sc s₂ = i := by simpa using hs₂.1.2
        exact hR.t_inj s₁ hs₁.1.1 s₂ hs₂.1.1 (h1.trans h2.symm) e
  · rw [Finset.disjoint_left]
    intro v hv hv'
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨s, hs, e⟩ := Finset.mem_image.1 hv'
    rw [hJ, Finset.mem_filter, Finset.mem_range] at hj
    rw [hSg', hSg, Finset.mem_filter, Finset.mem_filter, Finset.mem_range] at hs
    exact hR.t_ne_c hs.1.1 hj.1 e

/-- **The expansion of the core vertices `r - k, …, r - 1`.** -/
theorem glAux_sum (hR : Realizes P w S c t) : ∀ (k cu U : ℕ), k ≤ P.r →
    (∀ i < P.r - k, cu.testBit i = true) →
    (∀ s, U.testBit s = true → s < P.m ∧ cu.testBit (P.sc s) = true) →
    ((glAux P k cu U).map (leafH P w S c t)).sum =
      if TInj P t U then pm w (S \ (cSet P c cu ∪ tSet P t U)) else 0 := by
  intro k
  induction k with
  | zero =>
    intro cu U _ hcu _
    simp only [glAux, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, leafH]
    have hc : cSet P c cu = coreSet P c := by
      ext v
      rw [mem_cSet, coreSet, Finset.mem_image]
      constructor
      · rintro ⟨u, hu, -, rfl⟩; exact ⟨u, Finset.mem_range.2 hu, rfl⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨u, Finset.mem_range.1 hu, hcu u (by simpa using Finset.mem_range.1 hu), rfl⟩
    rw [hc]
    congr 2
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  | succ k ih =>
    intro cu U hk hcu hU
    have hi : P.r - (k + 1) < P.r := by omega
    by_cases hb : cu.testBit (P.r - (k + 1)) = true
    · rw [glAux, if_pos hb]
      refine ih cu U (by omega) (fun i' hi' => ?_) hU
      rcases Nat.lt_or_ge i' (P.r - (k + 1)) with h | h
      · exact hcu i' h
      · have : i' = P.r - (k + 1) := by omega
        rw [this]; exact hb
    · have hb' : cu.testBit (P.r - (k + 1)) = false := by simpa using hb
      rw [glAux, if_neg hb]
      set i := P.r - (k + 1) with hidef
      rw [List.map_append, List.sum_append, sum_map_flatMap, sum_map_flatMap]
      have hJ : ∀ j ∈ (List.range P.r).filter (fun j => P.cA i j && !cu.testBit j),
          ((glAux P k (cu ||| 2 ^ i ||| 2 ^ j) U).map (leafH P w S c t)).sum =
            if TInj P t U then pm w (S \ (cSet P c (cu ||| 2 ^ i ||| 2 ^ j) ∪ tSet P t U))
            else 0 := by
        intro j _
        refine ih _ U (by omega) (fun i' hi' => ?_) (fun s hs => ?_)
        · rw [testBit_or_two_pow, testBit_or_two_pow]
          rcases Nat.lt_or_ge i' i with h | h
          · simp [hcu i' h]
          · have : i' = i := by omega
            simp [this]
        · obtain ⟨h1, h2⟩ := hU s hs
          refine ⟨h1, ?_⟩
          rw [testBit_or_two_pow, testBit_or_two_pow]; simp [h2]
      have hS : ∀ s ∈ (List.range P.m).filter (fun s => P.sc s == i),
          ((glAux P k (cu ||| 2 ^ i) (U ||| 2 ^ s)).map (leafH P w S c t)).sum =
            if TInj P t (U ||| 2 ^ s) then
              pm w (S \ (cSet P c (cu ||| 2 ^ i) ∪ tSet P t (U ||| 2 ^ s))) else 0 := by
        intro s hs
        rw [List.mem_filter, List.mem_range] at hs
        have hsi : P.sc s = i := by simpa using hs.2
        refine ih _ _ (by omega) (fun i' hi' => ?_) (fun s' hs' => ?_)
        · rw [testBit_or_two_pow]
          rcases Nat.lt_or_ge i' i with h | h
          · simp [hcu i' h]
          · have : i' = i := by omega
            simp [this]
        · rw [testBit_or_two_pow] at hs'
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hs'
          rcases hs' with hs' | rfl
          · obtain ⟨h1, h2⟩ := hU s' hs'
            refine ⟨h1, ?_⟩
            rw [testBit_or_two_pow]; simp [h2]
          · refine ⟨hs.1, ?_⟩
            rw [testBit_or_two_pow, hsi]; simp
      rw [List.map_congr_left hJ, List.map_congr_left hS, sum_map_filter_range, sum_map_filter_range]
      by_cases hinj : TInj P t U
      · rw [if_pos hinj, glue_step hR hi hb' hU hinj]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [if_pos hinj]
      · rw [if_neg hinj]
        have h0 : ∀ s, TInj P t (U ||| 2 ^ s) → TInj P t U := fun s h =>
          h.mono fun s' hs' => by rw [testBit_or_two_pow]; simp [hs']
        simp only [if_neg hinj, Finset.sum_const_zero, zero_add]
        refine Finset.sum_eq_zero fun s _ => ?_
        rw [if_neg (fun h => hinj (h0 s h))]

/-- Every stub mask of the expansion uses only stubs `< m`. -/
theorem glAux_bits (P : Pat) : ∀ (k cu U₀ : ℕ), (∀ s, U₀.testBit s = true → s < P.m) →
    ∀ U ∈ glAux P k cu U₀, ∀ s, U.testBit s = true → s < P.m := by
  intro k
  induction k with
  | zero => intro cu U₀ h U hU; simp only [glAux, List.mem_singleton] at hU; subst hU; exact h
  | succ k ih =>
    intro cu U₀ h U hU
    simp only [glAux] at hU
    split_ifs at hU
    · exact ih cu U₀ h U hU
    · rcases List.mem_append.1 hU with hU | hU
      · obtain ⟨j, -, hU⟩ := List.mem_flatMap.1 hU
        exact ih _ U₀ h U hU
      · obtain ⟨s, hs, hU⟩ := List.mem_flatMap.1 hU
        refine ih _ _ (fun s' hs' => ?_) U hU
        rw [testBit_or_two_pow] at hs'
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hs'
        rcases hs' with hs' | rfl
        · exact h s' hs'
        · exact List.mem_range.1 (List.mem_filter.1 hs).1

/-- **The gluing identity**: `pm(H) = ∑_{U ∈ glTerms P} leafH U`. -/
theorem pm_eq_sum_glTerms (hR : Realizes P w S c t) :
    pm w S = ((glTerms P).map (leafH P w S c t)).sum := by
  rw [glTerms, glAux_sum hR P.r 0 0 le_rfl (fun i hi => by omega) (fun s hs => by simp at hs)]
  have hinj : TInj P t 0 := fun s _ s' _ h => by simp at h
  rw [if_pos hinj]
  congr 1
  ext v
  simp [mem_cSet, mem_tSet]

end Cl

end Eppstein
