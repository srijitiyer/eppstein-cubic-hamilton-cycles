import EppsteinClosureDecomp

/-!
# The closure checker: soundness (Milestone 5)

**`closure_sound`.** Let the check `checkPat MS P g thr` pass (possibly split by the member of the
first block). Let `H = (w, S)` be a member of the class `𝒢_g` that realizes `P`, is not
isomorphic to a member, and has a bad child. Then `thr (pm H) (e H) (v H)` holds: the integer
threshold test of the theorem being proved.

The proof follows the check:
* `exists_decomp` gives the partition, members and placements of `H`; they are among the
  enumerated ones (`rgfs`, `cands`, `validPl`, `groupsOf_spec`);
* the combination's value is `pm(H)` (`vecOf_getD`, `leafH_eq_prod`, `pm_eq_sum_glTerms`), and its
  order and edge count are those of `H` (`card_S_eq`, `two_mul_card_edges_eq`);
* if the test fails, the frame of `H`'s placement is checked; the frame is isomorphic to `H`
  (`frame_iso`), so a short cycle of the frame contradicts the girth of `H`, and an isomorphism
  from a member makes `H` exceptional.
-/

set_option linter.unusedSectionVars false

namespace Eppstein

namespace Cl

open Finset Classical

variable {V : Type*} [DecidableEq V]
variable {MS : List Mem} {P : Pat} {w : Sym2 V → ℕ} {S : Finset V} {c t : ℕ → V}
variable {a kOf q : ℕ → ℕ} {K : ℕ → Finset V} {E : ℕ → ℕ → V}

/-! ### Interface vectors -/

/-- The placement list of block `ρ`: `q s` for the stubs of the block, `0` otherwise. -/
def qList (P : Pat) (a q : ℕ → ℕ) (ρ : ℕ) : List ℕ :=
  (List.range P.m).map fun s => if a s = ρ then q s else 0

theorem testBit_foldl_xor {f : ℕ → ℕ} : ∀ (L : List ℕ) (r₀ i : ℕ), (L.map f).Nodup →
    (L.foldl (fun r s => r ^^^ 2 ^ f s) r₀).testBit i = (r₀.testBit i ^^ decide (i ∈ L.map f))
  | [], r₀, i, _ => by simp
  | s :: L, r₀, i, hnd => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [List.foldl_cons, testBit_foldl_xor L _ i hnd.2, testBit_xor_two_pow, List.map_cons]
    by_cases h1 : f s = i
    · subst h1
      have : f s ∉ L.map f := hnd.1
      simp [this]
    · by_cases h2 : i ∈ L.map f
      · simp [h1, h2]
      · simp [h1, h2, Ne.symm h1]

theorem vecOf_getD (D : Decomp MS P w S c t a kOf q K E) {ρ : ℕ} (hρ : ρ ∈ repsF P a) {U : ℕ}
    (hU : U < 2 ^ P.m) :
    (vecOf P (compile (MS.getD (kOf ρ) default)) a ρ (qList P a q ρ)).getD U 0 =
      vEnt MS P a kOf q ρ U := by
  set M := MS.getD (kOf ρ) default with hM
  set L := (blk P a ρ).filter fun s => U.testBit s with hL
  have hLmem : ∀ s, s ∈ L ↔ s < P.m ∧ a s = ρ ∧ U.testBit s = true := by
    intro s
    simp only [hL, blk, List.mem_filter, List.mem_range, beq_iff_eq]
    tauto
  have hq : ∀ s ∈ L, (qList P a q ρ).getD s 0 = q s := by
    intro s hs
    obtain ⟨hs, has, -⟩ := (hLmem s).1 hs
    rw [qList, getD_map_range _ _ hs, if_pos has]
  have hmap : L.map (fun s => (qList P a q ρ).getD s 0) = L.map q := List.map_congr_left hq
  have hLnd : L.Nodup := (List.nodup_range.filter _).filter _
  have hnd_iff : (L.map q).Nodup ↔ QInj P a q ρ U := by
    rw [List.nodup_map_iff_inj_on hLnd]
    constructor
    · intro h s hs s' hs' h1 h2 hb hb' e
      exact h s ((hLmem s).2 ⟨hs, h1, hb⟩) s' ((hLmem s').2 ⟨hs', h2, hb'⟩) e
    · intro h s hs s' hs' e
      obtain ⟨h1, h2, h3⟩ := (hLmem s).1 hs
      obtain ⟨h1', h2', h3'⟩ := (hLmem s').1 hs'
      exact h s h1 s' h1' h2 h2' h3 h3' e
  rw [vecOf, getD_map_range _ _ hU, compile_M]
  simp only
  rw [← hL, hmap, vEnt]
  by_cases hnd : (L.map q).Nodup
  · rw [if_pos hnd, if_pos (hnd_iff.1 hnd)]
    have hqn : ∀ s ∈ L, q s < M.n := by
      intro s hs
      obtain ⟨h1, h2, -⟩ := (hLmem s).1 hs
      have := D.q_lt s h1
      rwa [h2] at this
    have hbit : ∀ i, (remMask M.n L (qList P a q ρ)).testBit i =
        (decide (i < M.n) && !decide (i ∈ L.map q)) := by
      intro i
      rw [remMask, testBit_foldl_xor L _ i (by rw [hmap]; exact hnd), hmap,
        Nat.testBit_two_pow_sub_one]
      by_cases h1 : i < M.n
      · simp [h1]
      · have : i ∉ L.map q := by
          rw [List.mem_map]
          rintro ⟨s, hs, rfl⟩
          exact h1 (hqn s hs)
        simp [h1, this]
    have hlt : remMask M.n L (qList P a q ρ) < 2 ^ M.n := by
      apply Nat.lt_pow_two_of_testBit
      intro i hi
      rw [hbit]
      simp [show ¬ i < M.n by omega]
    rw [compile_T M hlt, pmM]
    congr 1
    ext i
    rw [mem_finsetOf, hbit, Finset.mem_sdiff, qSet, Finset.mem_filter]
    simp only [i.2, decide_true, Bool.true_and, Bool.not_eq_true', decide_eq_false_iff_not,
      List.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro h ⟨s, hs, has, hb, hqs⟩
      exact h ⟨s, (hLmem s).2 ⟨hs, has, hb⟩, hqs⟩
    · rintro h ⟨s, hs, hqs⟩
      obtain ⟨h1, h2, h3⟩ := (hLmem s).1 hs
      exact h ⟨s, h1, h2, h3, hqs⟩
  · rw [if_neg hnd, if_neg (fun h => hnd (hnd_iff.2 h))]

/-! ### The counts -/

theorem card_filter_eq_length (p : ℕ → Bool) (n : ℕ) :
    ((Finset.range n).filter fun i => p i = true).card = ((List.range n).filter p).length := by
  rw [length_filter_range, Finset.card_filter]

namespace Decomp

theorem card_T (D : Decomp MS P w S c t a kOf q K E) : (coreSet P c).card = P.r := by
  rw [coreSet, Finset.card_image_of_injOn, Finset.card_range]
  intro u hu v hv e
  exact D.real.c_inj u (Finset.mem_range.1 hu) v (Finset.mem_range.1 hv) e

theorem card_K (D : Decomp MS P w S c t a kOf q K E) {ρ : ℕ} (hρ : ρ ∈ repsF P a) :
    (K ρ).card = (MS.getD (kOf ρ) default).n := by
  rw [(D.iso ρ (mem_repsF.1 hρ).1 (mem_repsF.1 hρ).2).card_eq, Finset.card_univ,
    Fintype.card_fin]

/-- **The order**: `|S| = r + ∑_ρ n_ρ`. -/
theorem card_S_eq (D : Decomp MS P w S c t a kOf q K E) :
    S.card = P.r + ∑ ρ ∈ repsF P a, (MS.getD (kOf ρ) default).n := by
  rw [← Finset.card_sdiff_add_card_eq_card D.real.coreSet_sub, D.card_T, D.cover,
    Finset.card_biUnion, add_comm]
  · congr 1
    exact Finset.sum_congr rfl fun ρ hρ => D.card_K hρ
  · intro ρ hρ ρ' hρ' hne
    exact D.disj ρ (mem_repsF.1 hρ).1 ρ' (mem_repsF.1 hρ').1 (mem_repsF.1 hρ).2
      (mem_repsF.1 hρ').2 hne

/-- The neighbours of a core vertex. -/
theorem nbrs_c (D : Decomp MS P w S c t a kOf q K E) {u : ℕ} (hu : u < P.r) :
    nbrs w S (c u) = ((Finset.range P.r).filter fun j => P.cA u j = true).image c ∪
      ((Finset.range P.m).filter fun s => P.sc s = u).image t := by
  have hR := D.real
  ext y
  rw [mem_nbrs, Finset.mem_union, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro ⟨hyne, hyS, hw⟩
    by_cases hyT : y ∈ coreSet P c
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hyT
      have hj' := Finset.mem_range.1 hj
      have hju : j ≠ u := fun e => hyne (by rw [e])
      exact Or.inl ⟨j, Finset.mem_filter.2 ⟨hj, (hR.c_adj u hu j hj' (Ne.symm hju)).1 hw⟩, rfl⟩
    · obtain ⟨s, hs, hsu, rfl⟩ := hR.t_cover u hu y (Finset.mem_sdiff.2 ⟨hyS, hyT⟩) hw
      exact Or.inr ⟨s, Finset.mem_filter.2 ⟨Finset.mem_range.2 hs, hsu⟩, rfl⟩
  · rintro (⟨j, hj, rfl⟩ | ⟨s, hs, rfl⟩)
    · obtain ⟨hj, hb⟩ := Finset.mem_filter.1 hj
      have hj' := Finset.mem_range.1 hj
      have hju : j ≠ u := fun e => by rw [e, Pat.cA_self] at hb; exact Bool.false_ne_true hb
      exact ⟨fun e => hju (hR.c_inj j hj' u hu e), hR.c_mem j hj',
        (hR.c_adj u hu j hj' (Ne.symm hju)).2 hb⟩
    · obtain ⟨hs, hsu⟩ := Finset.mem_filter.1 hs
      have hs' := Finset.mem_range.1 hs
      refine ⟨hR.t_ne_c hs' hu, hR.t_S hs', ?_⟩
      rw [← hsu]; exact hR.t_adj s hs'

theorem deg_c (D : Decomp MS P w S c t a kOf q K E) {u : ℕ} (hu : u < P.r) :
    (nbrs w S (c u)).card = P.cdeg u + ((Finset.range P.m).filter fun s => P.sc s = u).card := by
  have hR := D.real
  rw [D.nbrs_c hu, Finset.card_union_of_disjoint, Finset.card_image_of_injOn,
    Finset.card_image_of_injOn, Pat.cdeg, ← card_filter_eq_length]
  · intro s hs s' hs' e
    obtain ⟨hs, hsu⟩ := Finset.mem_filter.1 hs
    obtain ⟨hs', hsu'⟩ := Finset.mem_filter.1 hs'
    exact hR.t_inj s (Finset.mem_range.1 hs) s' (Finset.mem_range.1 hs') (hsu.trans hsu'.symm) e
  · intro j hj j' hj' e
    exact hR.c_inj j (Finset.mem_range.1 (Finset.mem_filter.1 hj).1) j'
      (Finset.mem_range.1 (Finset.mem_filter.1 hj').1) e
  · rw [Finset.disjoint_left]
    intro v hv hv'
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨s, hs, e⟩ := Finset.mem_image.1 hv'
    exact hR.t_ne_c (Finset.mem_range.1 (Finset.mem_filter.1 hs).1)
      (Finset.mem_range.1 (Finset.mem_filter.1 hj).1) e

/-- The neighbours of a block vertex. -/
theorem nbrs_E (D : Decomp MS P w S c t a kOf q K E) {ρ i : ℕ} (hρ : ρ ∈ repsF P a)
    (hi : i < (MS.getD (kOf ρ) default).n) :
    nbrs w S (E ρ i) = nbrs w (K ρ) (E ρ i) ∪
      ((Finset.range P.m).filter fun s => a s = ρ ∧ q s = i).image fun s => c (P.sc s) := by
  have hR := D.real
  obtain ⟨hρm, hρa⟩ := mem_repsF.1 hρ
  have hEX := D.E_X hρ hi
  ext y
  rw [Finset.mem_union, mem_nbrs, mem_nbrs, Finset.mem_image]
  constructor
  · rintro ⟨hyne, hyS, hw⟩
    by_cases hyT : y ∈ coreSet P c
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hyT
      have hu' := Finset.mem_range.1 hu
      have hw' : w s(c u, E ρ i) ≠ 0 := by rw [Sym2.eq_swap]; exact hw
      obtain ⟨s, hs, hsu, hts⟩ := hR.t_cover u hu' _ hEX hw'
      obtain ⟨h1, h2⟩ := (D.t_eq_E_iff hs hρ hi).1 hts
      exact Or.inr ⟨s, Finset.mem_filter.2 ⟨Finset.mem_range.2 hs, h1, h2⟩, by rw [hsu]⟩
    · have hyX : y ∈ S \ coreSet P c := Finset.mem_sdiff.2 ⟨hyS, hyT⟩
      rw [D.cover, Finset.mem_biUnion] at hyX
      obtain ⟨ρ', hρ', hyK⟩ := hyX
      by_cases hρρ' : ρ = ρ'
      · subst hρρ'
        exact Or.inl ⟨hyne, hyK, hw⟩
      · exact absurd (D.noedge ρ hρm ρ' (mem_repsF.1 hρ').1 hρa (mem_repsF.1 hρ').2 hρρ' _
          (D.E_mem hρ hi) y hyK) hw
  · rintro (⟨hyne, hyK, hw⟩ | ⟨s, hs, rfl⟩)
    · exact ⟨hyne, (Finset.mem_sdiff.1 (D.K_sub hρ hyK)).1, hw⟩
    · obtain ⟨hs, h1, h2⟩ := Finset.mem_filter.1 hs
      have hs' := Finset.mem_range.1 hs
      have hts : t s = E ρ i := (D.t_eq_E_iff hs' hρ hi).2 ⟨h1, h2⟩
      refine ⟨fun e => hR.t_ne_c hs' (hR.sc_lt s hs') (hts.trans e.symm),
        hR.c_mem _ (hR.sc_lt s hs'), ?_⟩
      rw [Sym2.eq_swap, ← hts]
      exact hR.t_adj s hs'

theorem deg_E (D : Decomp MS P w S c t a kOf q K E) {ρ i : ℕ} (hρ : ρ ∈ repsF P a)
    (hi : i < (MS.getD (kOf ρ) default).n) :
    (nbrs w S (E ρ i)).card = (MS.getD (kOf ρ) default).deg i +
      ((Finset.range P.m).filter fun s => a s = ρ ∧ q s = i).card := by
  have hR := D.real
  obtain ⟨hρm, hρa⟩ := mem_repsF.1 hρ
  have hI := D.iso ρ hρm hρa
  rw [D.nbrs_E hρ hi, Finset.card_union_of_disjoint, Finset.card_image_of_injOn]
  · congr 1
    rw [Mem.deg_eq_card _ hi]
    exact hI.card_nbrs (a := ⟨i, hi⟩) (Finset.mem_univ _)
  · intro s hs s' hs' e
    obtain ⟨hs, h1, h2⟩ := Finset.mem_filter.1 hs
    obtain ⟨hs', h1', h2'⟩ := Finset.mem_filter.1 hs'
    have hs1 := Finset.mem_range.1 hs
    have hs1' := Finset.mem_range.1 hs'
    have hsc := hR.c_inj _ (hR.sc_lt s hs1) _ (hR.sc_lt s' hs1') e
    refine hR.t_inj s hs1 s' hs1' hsc ?_
    rw [(D.t_eq_E_iff hs1 hρ hi).2 ⟨h1, h2⟩, (D.t_eq_E_iff hs1' hρ hi).2 ⟨h1', h2'⟩]
  · rw [Finset.disjoint_left]
    intro v hv hv'
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hv'
    have hs' := Finset.mem_range.1 (Finset.mem_filter.1 hs).1
    have hvK := (mem_nbrs.1 hv).2.1
    exact (Finset.mem_sdiff.1 (D.K_sub hρ hvK)).2 (Realizes.mem_coreSet (hR.sc_lt s hs'))

/-- **The edge count**: `2e(H) = cdegSum + 2m + ∑_ρ degSum_ρ`. -/
theorem two_mul_card_edges_eq (D : Decomp MS P w S c t a kOf q K E) :
    2 * (edges w S).card = P.cdegSum + 2 * P.m +
      ∑ ρ ∈ repsF P a, (MS.getD (kOf ρ) default).degSum := by
  have hR := D.real
  rw [← sum_card_nbrs, ← Finset.sum_sdiff D.real.coreSet_sub]
  have hT : ∑ v ∈ coreSet P c, (nbrs w S v).card = P.cdegSum + P.m := by
    rw [coreSet, Finset.sum_image (fun u hu v hv e =>
      hR.c_inj u (Finset.mem_range.1 hu) v (Finset.mem_range.1 hv) e)]
    rw [Finset.sum_congr rfl fun u hu => D.deg_c (Finset.mem_range.1 hu), Finset.sum_add_distrib,
      Pat.cdegSum, sum_map_range, ← Finset.card_eq_sum_card_fiberwise
        (fun s hs => Finset.mem_range.2 (hR.sc_lt s (Finset.mem_range.1 hs))), Finset.card_range]
  have hX : ∑ v ∈ S \ coreSet P c, (nbrs w S v).card =
      ∑ ρ ∈ repsF P a, (MS.getD (kOf ρ) default).degSum + P.m := by
    rw [D.cover, Finset.sum_biUnion (fun ρ hρ ρ' hρ' hne => D.disj ρ (mem_repsF.1 hρ).1 ρ'
      (mem_repsF.1 hρ').1 (mem_repsF.1 hρ).2 (mem_repsF.1 hρ').2 hne)]
    have hK : ∀ ρ ∈ repsF P a, ∑ v ∈ K ρ, (nbrs w S v).card =
        (MS.getD (kOf ρ) default).degSum +
          ∑ i ∈ Finset.range (MS.getD (kOf ρ) default).n,
            ((Finset.range P.m).filter fun s => a s = ρ ∧ q s = i).card := by
      intro ρ hρ
      have hI := D.iso ρ (mem_repsF.1 hρ).1 (mem_repsF.1 hρ).2
      rw [← hI.image, Finset.sum_image (fun i _ j _ e => hI.inj i (Finset.mem_univ _) j
        (Finset.mem_univ _) e), Fin.sum_univ_eq_sum_range
          (fun i => (nbrs w S (E ρ i)).card)]
      rw [Finset.sum_congr rfl fun i hi => D.deg_E hρ (Finset.mem_range.1 hi),
        Finset.sum_add_distrib, Mem.degSum, sum_map_range]
    rw [Finset.sum_congr rfl hK, Finset.sum_add_distrib]
    congr 1
    have h1 : ∀ ρ ∈ repsF P a, ∑ i ∈ Finset.range (MS.getD (kOf ρ) default).n,
        ((Finset.range P.m).filter fun s => a s = ρ ∧ q s = i).card =
          ((Finset.range P.m).filter fun s => a s = ρ).card := by
      intro ρ _
      have hq : ∀ s ∈ (Finset.range P.m).filter (fun s => a s = ρ),
          q s ∈ Finset.range (MS.getD (kOf ρ) default).n := by
        intro s hs
        obtain ⟨hs, has⟩ := Finset.mem_filter.1 hs
        have := D.q_lt s (Finset.mem_range.1 hs)
        rw [has] at this
        exact Finset.mem_range.2 this
      rw [Finset.card_eq_sum_card_fiberwise hq]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.filter_filter]
    rw [Finset.sum_congr rfl h1, ← Finset.card_eq_sum_card_fiberwise
      (fun s hs => D.a_rep (Finset.mem_range.1 hs)), Finset.card_range]
  rw [hT, hX]
  ring

end Decomp

/-! ### The frame of a decomposition -/

theorem fadj_comm (MS : List Mem) (P : Pat) (a kOf q : ℕ → ℕ) :
    ∀ x y, fadj MS P a kOf q x y = fadj MS P a kOf q y x
  | .inl u, .inl v => P.cA_comm u v
  | .inl _, .inr _ => rfl
  | .inr _, .inl _ => rfl
  | .inr p, .inr p' => by
    simp only [fadj]
    by_cases h : p.1 = p'.1
    · rw [h, Mem.adjB_comm]
    · have e1 : (p.1 == p'.1) = false := by simpa using h
      have e2 : (p'.1 == p.1) = false := by simpa using Ne.symm h
      rw [e1, e2]
      rfl

/-- The frame graph. -/
def frameW (MS : List Mem) (P : Pat) (a kOf q : ℕ → ℕ) : Sym2 FV → ℕ :=
  adjW (fadj MS P a kOf q) (fadj_comm MS P a kOf q)

/-- The map from the frame to `H`. -/
def fmap (c : ℕ → V) (E : ℕ → ℕ → V) : FV → V
  | .inl u => c u
  | .inr p => E p.1 p.2

theorem mem_fverts {x : FV} : x ∈ fverts MS P a kOf ↔
    (∃ u < P.r, x = Sum.inl u) ∨
      ∃ ρ ∈ repsF P a, ∃ i < (MS.getD (kOf ρ) default).n, x = Sum.inr (ρ, i) := by
  simp only [fverts, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap,
    List.mem_filter, beq_iff_eq, mem_repsF]
  constructor
  · rintro (⟨u, hu, rfl⟩ | ⟨ρ, hρ, i, hi, rfl⟩)
    · exact Or.inl ⟨u, hu, rfl⟩
    · exact Or.inr ⟨ρ, hρ, i, hi, rfl⟩
  · rintro (⟨u, hu, rfl⟩ | ⟨ρ, hρ, i, hi, rfl⟩)
    · exact Or.inl ⟨u, hu, rfl⟩
    · exact Or.inr ⟨ρ, hρ, i, hi, rfl⟩

theorem fadj_inl_inr {u ρ i : ℕ} : fadj MS P a kOf q (Sum.inl u) (Sum.inr (ρ, i)) = true ↔
    ∃ s < P.m, P.sc s = u ∧ a s = ρ ∧ q s = i := by
  simp [fadj, List.any_eq_true, and_assoc]

theorem fadj_inr_inr {ρ i ρ' j : ℕ} :
    fadj MS P a kOf q (Sum.inr (ρ, i)) (Sum.inr (ρ', j)) = true ↔
      ρ = ρ' ∧ (MS.getD (kOf ρ) default).adjB i j = true := by
  simp [fadj]

/-- **The frame is isomorphic to `H`.** -/
theorem frame_iso (D : Decomp MS P w S c t a kOf q K E) :
    IsoOn (fmap c E) (frameW MS P a kOf q) (fverts MS P a kOf).toFinset w S := by
  have hR := D.real
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy e
    rw [List.mem_toFinset, mem_fverts] at hx hy
    rcases hx with ⟨u, hu, rfl⟩ | ⟨ρ, hρ, i, hi, rfl⟩ <;>
      rcases hy with ⟨v, hv, rfl⟩ | ⟨ρ', hρ', j, hj, rfl⟩ <;> simp only [fmap] at e
    · rw [hR.c_inj u hu v hv e]
    · have := D.E_X hρ' hj
      rw [← e] at this
      exact absurd (Realizes.mem_coreSet hu) (Finset.mem_sdiff.1 this).2
    · have := D.E_X hρ hi
      rw [e] at this
      exact absurd (Realizes.mem_coreSet hv) (Finset.mem_sdiff.1 this).2
    · obtain ⟨rfl, rfl⟩ := D.E_eq hρ hρ' hi hj e
      rfl
  · ext v
    rw [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [List.mem_toFinset, mem_fverts] at hx
      rcases hx with ⟨u, hu, rfl⟩ | ⟨ρ, hρ, i, hi, rfl⟩
      · exact hR.c_mem u hu
      · exact (Finset.mem_sdiff.1 (D.E_X hρ hi)).1
    · intro hv
      by_cases hvT : v ∈ coreSet P c
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hvT
        exact ⟨Sum.inl u, List.mem_toFinset.2 (mem_fverts.2 (Or.inl ⟨u, Finset.mem_range.1 hu,
          rfl⟩)), rfl⟩
      · have hvX : v ∈ S \ coreSet P c := Finset.mem_sdiff.2 ⟨hv, hvT⟩
        rw [D.cover, Finset.mem_biUnion] at hvX
        obtain ⟨ρ, hρ, hvK⟩ := hvX
        obtain ⟨i, hi, rfl⟩ := D.exists_E hρ hvK
        exact ⟨Sum.inr (ρ, i), List.mem_toFinset.2 (mem_fverts.2 (Or.inr ⟨ρ, hρ, i, hi, rfl⟩)),
          rfl⟩
  · intro x hx y hy hxy
    rw [frameW, adjW_ne_zero]
    rw [List.mem_toFinset, mem_fverts] at hx hy
    rcases hx with ⟨u, hu, rfl⟩ | ⟨ρ, hρ, i, hi, rfl⟩ <;>
      rcases hy with ⟨v, hv, rfl⟩ | ⟨ρ', hρ', j, hj, rfl⟩
    · have huv : u ≠ v := fun e => hxy (by rw [e])
      exact (hR.c_adj u hu v hv huv).symm
    · rw [fadj_inl_inr]
      simp only [fmap]
      constructor
      · rintro ⟨s, hs, hsu, hsρ, hsi⟩
        rw [← hsu, ← (D.t_eq_E_iff hs hρ' hj).2 ⟨hsρ, hsi⟩]
        exact hR.t_adj s hs
      · intro hw
        obtain ⟨s, hs, hsu, hts⟩ := hR.t_cover u hu _ (D.E_X hρ' hj) hw
        obtain ⟨h1, h2⟩ := (D.t_eq_E_iff hs hρ' hj).1 hts
        exact ⟨s, hs, hsu, h1, h2⟩
    · rw [fadj_comm, fadj_inl_inr]
      simp only [fmap]
      rw [Sym2.eq_swap]
      constructor
      · rintro ⟨s, hs, hsu, hsρ, hsi⟩
        rw [← hsu, ← (D.t_eq_E_iff hs hρ hi).2 ⟨hsρ, hsi⟩]
        exact hR.t_adj s hs
      · intro hw
        obtain ⟨s, hs, hsu, hts⟩ := hR.t_cover v hv _ (D.E_X hρ hi) hw
        obtain ⟨h1, h2⟩ := (D.t_eq_E_iff hs hρ hi).1 hts
        exact ⟨s, hs, hsu, h1, h2⟩
    · rw [fadj_inr_inr]
      simp only [fmap]
      by_cases hρρ : ρ = ρ'
      · subst hρρ
        have hij : i ≠ j := fun e => hxy (by rw [e])
        have hI := D.iso ρ (mem_repsF.1 hρ).1 (mem_repsF.1 hρ).2
        have := hI.adj ⟨i, hi⟩ (Finset.mem_univ _) ⟨j, hj⟩ (Finset.mem_univ _)
          (fun e => hij (congrArg Fin.val e))
        rw [Mem.w_ne_zero] at this
        simp only [true_and]
        exact this
      · have h0 := D.noedge ρ (mem_repsF.1 hρ).1 ρ' (mem_repsF.1 hρ').1 (mem_repsF.1 hρ).2
          (mem_repsF.1 hρ').2 hρρ _ (D.E_mem hρ hi) _ (D.E_mem hρ' hj)
        simp [hρρ, h0]

/-! ### Soundness -/

theorem isRgf_map {m : ℕ} {a : ℕ → ℕ} (hle : ∀ s < m, a s ≤ s) (hid : ∀ s < m, a (a s) = a s) :
    (List.range m).map a ∈ rgfs m := by
  rw [rgfs, List.mem_filter]
  refine ⟨allLists_mem _ _ _ (by simp) fun x hx => ?_, ?_⟩
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
    have := List.mem_range.1 hs
    exact lt_of_le_of_lt (hle s this) this
  · simp only [isRgf, Bool.and_eq_true, beq_iff_eq, List.length_map, List.length_range,
      List.all_eq_true, List.mem_range, decide_eq_true_eq, true_and]
    intro s hs
    rw [getD_map_range _ _ hs, getD_map_range _ _ (lt_of_le_of_lt (hle s hs) hs)]
    exact ⟨hle s hs, hid s hs⟩

theorem cnt_eq (D : Decomp MS P w S c t a kOf q K E) (ρ v : ℕ) :
    ((blk P a ρ).filter fun s => (qList P a q ρ).getD s 0 == v).length =
      ((Finset.range P.m).filter fun s => a s = ρ ∧ q s = v).card := by
  rw [blk, List.filter_filter, ← card_filter_eq_length]
  congr 1
  refine Finset.filter_congr fun s hs => ?_
  have hs' := Finset.mem_range.1 hs
  rw [qList, getD_map_range _ _ hs']
  by_cases h : a s = ρ
  · simp [h]
  · simp [h]

/-- **Soundness of the closure check.** -/
theorem closure_sound {MS : List Mem} {P : Pat} {g : ℕ} {thr : ℕ → ℕ → ℕ → Bool}
    (hchk : ∀ k₀ < MS.length, ∃ lo hi, lo ≤ k₀ ∧ k₀ < hi ∧ checkPat MS P g thr lo hi = true)
    (hr : 0 < P.r) (hm : 0 < P.m) {w : Sym2 V → ℕ} {S : Finset V} {c t : ℕ → V}
    (hR : Realizes P w S c t) (hcls : InClass g w S) (hnexc : ¬ IsoExc (memL MS) w S)
    (hbad : Bad (IsoExc (memL MS)) w (S \ coreSet P c)) :
    thr (pm w S) (edges w S).card S.card = true := by
  obtain ⟨a₀, kOf₀, q₀, K, E, D₀⟩ := exists_decomp hR hcls.conn hr hbad
  have h0rep : a₀ 0 = 0 := Nat.le_zero.1 (D₀.a_le 0 hm)
  obtain ⟨lo, hi, hlo, hhi, hck⟩ := hchk (kOf₀ 0) (D₀.k_lt 0 hm h0rep)
  have haL := isRgf_map D₀.a_le D₀.a_idem
  set aL := (List.range P.m).map a₀ with haLdef
  set a : ℕ → ℕ := fun s => aL.getD s 0 with hadef
  have ha : ∀ s < P.m, a s = a₀ s := fun s hs => getD_map_range _ _ hs
  have D := D₀.congr (a' := a) (kOf' := kOf₀) (q' := q₀) ha (fun _ _ _ => rfl) (fun _ _ => rfl)
  unfold checkPat checkPatC at hck
  simp only [Bool.and_eq_true, List.all_eq_true] at hck
  have hcomb := hck.2 aL haL
  set MC := MS.map compile with hMCdef
  have hMClen : MC.length = MS.length := by rw [hMCdef, List.length_map]
  have hMCget : ∀ k < MS.length, MC.getD k default = compile (MS.getD k default) := by
    intro k hk
    simp [hMCdef, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  have hMCM : MC.map (fun C => C.M) = MS := by
    rw [hMCdef, List.map_map]
    exact List.map_id'' (fun M => compile_M M) MS
  -- the members of the blocks
  set Mb : ℕ → Mem := fun ρ => MS.getD (kOf₀ ρ) default with hMb
  have hdeg : ∀ ρ ∈ repsF P a, ∀ v < (Mb ρ).n,
      (Mb ρ).deg v + ((Finset.range P.m).filter fun s => a s = ρ ∧ q₀ s = v).card ≤ 3 := by
    intro ρ hρ v hv
    rw [← D.deg_E hρ hv]
    exact hcls.maxdeg _ (Finset.mem_sdiff.1 (D.E_X hρ hv)).1
  -- each block's placement is a valid candidate
  have hcand : ∀ ρ ∈ repsF P a, qList P a q₀ ρ ∈ cands P (compile (Mb ρ)) a ρ := by
    intro ρ hρ
    rw [cands, qList]
    apply prodLists_mem
    apply forall₂_range
    intro s hs
    by_cases has : a s = ρ
    · rw [if_pos has, if_pos (by simpa using has), compile_fr]
      have hql : q₀ s < (Mb ρ).n := by have := D.q_lt s hs; rwa [has] at this
      have h1 : 1 ≤ ((Finset.range P.m).filter fun s' => a s' = ρ ∧ q₀ s' = q₀ s).card :=
        Finset.card_pos.2 ⟨s, Finset.mem_filter.2 ⟨Finset.mem_range.2 hs, has, rfl⟩⟩
      have := hdeg ρ hρ (q₀ s) hql
      simp only [Mem.free, List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨hql, by omega⟩
    · rw [if_neg has, if_neg (by simpa using has)]
      exact List.mem_singleton_self 0
  have hvalid : ∀ ρ ∈ repsF P a, validPl P (compile (Mb ρ)) a ρ (qList P a q₀ ρ) = true := by
    intro ρ hρ
    have hbl : ∀ s ∈ blk P a ρ, s < P.m ∧ a s = ρ := by
      intro s hs; simpa [blk] using hs
    have hqs : ∀ s ∈ blk P a ρ, (qList P a q₀ ρ).getD s 0 = q₀ s := by
      intro s hs
      obtain ⟨h1, h2⟩ := hbl s hs
      rw [qList, getD_map_range _ _ h1, if_pos h2]
    simp only [validPl, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq,
      Bool.or_eq_true, beq_iff_eq, compile_M, bne_iff_ne, ne_eq, Bool.not_eq_true',
      decide_eq_false_iff_not]
    refine ⟨⟨fun v hv => ?_, fun s hs => ?_⟩, fun s hs s' hs' => ?_⟩
    · rw [compile_dA _ hv, cnt_eq D]
      exact hdeg ρ hρ v hv
    · obtain ⟨h1, h2⟩ := hbl s hs
      by_cases hreq : P.req s = 0
      · exact Or.inl hreq
      · right
        rw [hqs s hs]
        have hql : q₀ s < (Mb ρ).n := by have := D.q_lt s h1; rwa [h2] at this
        rw [compile_dA _ hql, cnt_eq D, ← D.deg_E hρ hql,
          ← (D.t_eq_E_iff h1 hρ hql).2 ⟨h2, rfl⟩]
        exact hR.t_deg s h1 hreq
    · obtain ⟨h1, h2⟩ := hbl s hs
      obtain ⟨h1', h2'⟩ := hbl s' hs'
      rw [hqs s hs, hqs s' hs']
      by_contra hcon
      push_neg at hcon
      obtain ⟨⟨hlt, hsc⟩, hq⟩ := hcon
      have := hR.t_inj s h1 s' h1' hsc ((D.t_eq_iff h1 h1').2 ⟨h2.trans h2'.symm, hq⟩)
      omega
  -- the groups
  have hgrp : ∀ ρ, ∃ qs : List (List ℕ), ρ ∈ repsF P a →
      ((vecOf P (compile (Mb ρ)) a ρ (qList P a q₀ ρ), qs) ∈
        groupsOf P (compile (Mb ρ)) a ρ ∧ qList P a q₀ ρ ∈ qs) := by
    intro ρ
    by_cases hρ : ρ ∈ repsF P a
    · obtain ⟨qs, h1, h2⟩ := groupsOf_spec P _ a ρ (hcand ρ hρ) (hvalid ρ hρ)
      exact ⟨qs, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨[], fun h => absurd h hρ⟩
  choose qsOf hqsOf using hgrp
  set bc : ℕ → BC := fun ρ => ⟨kOf₀ ρ, (Mb ρ).n, (Mb ρ).degSum,
    (vecOf P (compile (Mb ρ)) a ρ (qList P a q₀ ρ)).toArray, qsOf ρ⟩ with hbc
  set combo := (List.range P.m).map fun s => if a s = s then bc s else dummyBC with hcombo
  have hcombo_get : ∀ ρ ∈ repsF P a, combo.getD ρ dummyBC = bc ρ := by
    intro ρ hρ
    rw [hcombo, getD_map_range _ _ (mem_repsF.1 hρ).1, if_pos (mem_repsF.1 hρ).2]
  have hF : List.Forall₂ (fun x L => x ∈ L) combo (choices MC P a lo hi) := by
    rw [hcombo, choices]
    apply forall₂_range
    intro s hs
    by_cases has : a s = s
    · have hρ : s ∈ repsF P a := mem_repsF.2 ⟨hs, has⟩
      rw [if_pos has, if_pos (by simpa using has), List.mem_filter]
      refine ⟨?_, ?_⟩
      · rw [blockList, List.mem_flatMap]
        refine ⟨kOf₀ s, List.mem_range.2 (by rw [hMClen]; exact D.k_lt s hs has), ?_⟩
        rw [List.mem_map, hMCget _ (D.k_lt s hs has)]
        refine ⟨_, (hqsOf s hρ).1, ?_⟩
        rw [compile_M, compile_ds]
      · by_cases hs0 : s = 0
        · subst hs0
          simp [hbc, hlo, hhi]
        · simp [hs0]
    · rw [if_neg has, if_neg (by simpa using has)]
      exact List.mem_singleton_self _
  have hok := allCombos_spec _ _ hcomb combo hF
  unfold comboOK at hok
  simp only [Bool.or_eq_true] at hok
  -- the representatives, as a list
  have hreps : ∀ f : ℕ → ℕ, (((List.range P.m).filter fun s => aL.getD s 0 == s).map f).sum =
      ∑ ρ ∈ repsF P a, f ρ := by
    intro f
    rw [sum_map_filter_range]
    congr 1
    ext s
    simp [repsF, hadef]
  have hrepsP : ∀ f : ℕ → ℕ, (((List.range P.m).filter fun s => aL.getD s 0 == s).map f).prod =
      ∏ ρ ∈ repsF P a, f ρ := by
    intro f
    rw [prod_map_filter_range]
    congr 1
    ext s
    simp [repsF, hadef]
  -- the value, order and edge count of the combination are those of `H`
  have hval : ((glTerms P).map fun U => (((List.range P.m).filter fun s => aL.getD s 0 == s).map
      fun s => (combo.getD s dummyBC).vec.getD U 0).prod).sum = pm w S := by
    rw [pm_eq_sum_glTerms hR]
    congr 1
    refine List.map_congr_left fun U hU => ?_
    have hUlt : U < 2 ^ P.m := by
      apply Nat.lt_pow_two_of_testBit
      intro i hi
      cases hb : U.testBit i
      · rfl
      · have := glAux_bits P P.r 0 0 (fun s hs => by simp at hs) U hU i hb
        omega
    rw [hrepsP, D.leafH_eq_prod]
    refine Finset.prod_congr rfl fun ρ hρ => ?_
    rw [hcombo_get ρ hρ, hbc]
    simp only
    rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, ← List.getD_eq_getElem?_getD]
    exact vecOf_getD D hρ hUlt
  have hv : P.r + (((List.range P.m).filter fun s => aL.getD s 0 == s).map
      fun s => (combo.getD s dummyBC).n).sum = S.card := by
    rw [hreps, D.card_S_eq]
    congr 1
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    rw [hcombo_get ρ hρ]
  have he : (P.cdegSum + 2 * P.m + (((List.range P.m).filter fun s => aL.getD s 0 == s).map
      fun s => (combo.getD s dummyBC).ds).sum) / 2 = (edges w S).card := by
    rw [hreps]
    have : ∑ ρ ∈ repsF P a, (combo.getD ρ dummyBC).ds =
        ∑ ρ ∈ repsF P a, (MS.getD (kOf₀ ρ) default).degSum :=
      Finset.sum_congr rfl fun ρ hρ => by rw [hcombo_get ρ hρ]
    rw [this, ← D.two_mul_card_edges_eq]
    omega
  rcases hok with hthr | hfr
  · rw [hval, hv, he] at hthr
    exact hthr
  exfalso
  -- the frame of `H`'s placement
  set qc := (List.range P.m).map fun s => if a s = s then qList P a q₀ s else [] with hqc
  have hF' : List.Forall₂ (fun x L => x ∈ L) qc (combo.map (·.qs)) := by
    rw [hqc, hcombo, List.map_map]
    apply forall₂_range
    intro s hs
    by_cases has : a s = s
    · simp only [Function.comp_apply, if_pos has]
      exact (hqsOf s (mem_repsF.2 ⟨hs, has⟩)).2
    · simp only [Function.comp_apply, if_neg has, dummyBC]
      exact List.mem_singleton_self _
  have hfo := allCombos_spec _ _ hfr qc hF'
  set kC : ℕ → ℕ := fun s => (combo.getD s dummyBC).k with hkC
  set qC : ℕ → ℕ := fun s => (qc.getD (a s) []).getD s 0 with hqC
  have D2 := D.congr (a' := a) (kOf' := kC) (q' := qC) (fun _ _ => rfl)
    (fun s hs has => by rw [hkC]; simp only; rw [hcombo_get s (mem_repsF.2 ⟨hs, has⟩)])
    (fun s hs => by
      rw [hqC]
      simp only
      rw [hqc, getD_map_range _ _ (D.a_lt hs), if_pos (D.a_idem s hs), qList,
        getD_map_range _ _ hs, if_pos rfl])
  have hiso := frame_iso D2
  unfold frameOK at hfo
  simp only [hMCM, Bool.or_eq_true] at hfo
  rcases hfo with hcyc | hisoS
  · split at hcyc
    · rename_i cyc _
      obtain ⟨x, t', hC, hlen⟩ := verifyCycle_sound (fadj_comm MS P a kC qC) hcyc
      have := hcls.girth _ _ (hiso.isCycleL_map hC)
      rw [List.length_map] at this
      omega
    · exact Bool.false_ne_true hcyc
  · split at hisoS
    · rename_i kσ _
      obtain ⟨hk, hσ⟩ := verifyIso_sound (fadj_comm MS P a kC qC) hisoS
      exact hnexc (isoExc_of_member hk (hσ.comp hiso))
    · exact Bool.false_ne_true hisoS

end Cl

end Eppstein
