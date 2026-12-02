import EppsteinClosureDecomp

/-!
# Cycle identification (Milestone 5)

A connected graph `(w, S)` in which every vertex has exactly two neighbours is the cycle
`C_n`, `n = |S|` (`cycle_iso`): walking from a vertex, always to the neighbour not just left,
returns to the start after exactly `n` steps, and the walk is an isomorphism from `memCyc n`
(edges `i — (i+1) mod n`). The walk also gives a cycle of length `n` in `(w, S)`.

This discharges the hypotheses `hsmall` of `thmB_of_closures`, `thmBStar_of_closures` and
`thmD5_of_closures` (`hsmall_of_cycles`): a short cycle either violates the girth or is a listed
member `C_n`.
-/

set_option linter.unusedSectionVars false

namespace Eppstein

namespace Cl

open Finset Classical

/-- The cycle `C_n` as a member. -/
def memCyc (n : ℕ) : Mem := ⟨n, (List.range n).map fun i => (i, (i + 1) % n)⟩

theorem memCyc_adjB {n i j : ℕ} (hi : i < n) (hj : j < n) :
    (memCyc n).adjB i j = true ↔ i ≠ j ∧ (j = (i + 1) % n ∨ i = (j + 1) % n) := by
  simp only [memCyc, Mem.adjB, Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true,
    List.mem_map, List.mem_range, Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨hne, e, ⟨k, hk, rfl⟩, (⟨rfl, h⟩ | ⟨rfl, h⟩)⟩
    · exact ⟨hne, Or.inl h.symm⟩
    · exact ⟨hne, Or.inr h.symm⟩
  · rintro ⟨hne, h | h⟩
    · exact ⟨hne, _, ⟨i, hi, rfl⟩, Or.inl ⟨rfl, h.symm⟩⟩
    · exact ⟨hne, _, ⟨j, hj, rfl⟩, Or.inr ⟨rfl, h.symm⟩⟩

variable {V : Type*} [DecidableEq V] {w : Sym2 V → ℕ} {S : Finset V}

/-- The neighbour of `x` other than `p`. -/
noncomputable def nxt (w : Sym2 V → ℕ) (S : Finset V) (p x : V) : V :=
  if h : ((nbrs w S x).erase p).card = 1 then (Finset.card_eq_one.1 h).choose else x

theorem nxt_spec (h2 : ∀ v ∈ S, (nbrs w S v).card = 2) {p x : V} (hx : x ∈ S)
    (hp : p ∈ nbrs w S x) :
    nxt w S p x ∈ nbrs w S x ∧ nxt w S p x ≠ p ∧ nbrs w S x = {p, nxt w S p x} := by
  have hc : ((nbrs w S x).erase p).card = 1 := by rw [card_erase_of_mem hp, h2 x hx]
  have hspec := (Finset.card_eq_one.1 hc).choose_spec
  have hn : nxt w S p x = (Finset.card_eq_one.1 hc).choose := by unfold nxt; rw [dif_pos hc]
  rw [hn]
  set y := (Finset.card_eq_one.1 hc).choose
  have hy : y ∈ (nbrs w S x).erase p := by rw [hspec]; exact mem_singleton_self y
  refine ⟨(mem_erase.1 hy).2, (mem_erase.1 hy).1, ?_⟩
  ext z
  constructor
  · intro hz
    by_cases hzp : z = p
    · rw [hzp]; exact mem_insert_self _ _
    · have : z ∈ (nbrs w S x).erase p := mem_erase.2 ⟨hzp, hz⟩
      rw [hspec, mem_singleton] at this
      rw [this]; exact mem_insert_of_mem (mem_singleton_self _)
  · intro hz
    rcases mem_insert.1 hz with rfl | hz
    · exact hp
    · rw [mem_singleton.1 hz]; exact (mem_erase.1 hy).2

/-- The walk, as pairs (previous, current). -/
noncomputable def walk2 (w : Sym2 V → ℕ) (S : Finset V) (x₀ x₁ : V) : ℕ → V × V
  | 0 => (x₀, x₁)
  | k + 1 => ((walk2 w S x₀ x₁ k).2, nxt w S (walk2 w S x₀ x₁ k).1 (walk2 w S x₀ x₁ k).2)

/-- The `k`-th vertex of the walk. -/
noncomputable def cv (w : Sym2 V → ℕ) (S : Finset V) (x₀ x₁ : V) (k : ℕ) : V :=
  (walk2 w S x₀ x₁ k).1

theorem cv_zero (x₀ x₁ : V) : cv w S x₀ x₁ 0 = x₀ := rfl

theorem cv_one (x₀ x₁ : V) : cv w S x₀ x₁ 1 = x₁ := rfl

theorem walk2_snd (x₀ x₁ : V) (k : ℕ) : (walk2 w S x₀ x₁ k).2 = cv w S x₀ x₁ (k + 1) := rfl

theorem cv_add_two (x₀ x₁ : V) (k : ℕ) :
    cv w S x₀ x₁ (k + 2) = nxt w S (cv w S x₀ x₁ k) (cv w S x₀ x₁ (k + 1)) := rfl

section Walk

variable (h2 : ∀ v ∈ S, (nbrs w S v).card = 2) {x₀ x₁ : V} (hx₀ : x₀ ∈ S)
  (hx₁ : x₁ ∈ nbrs w S x₀)
include h2 hx₀ hx₁

theorem cv_basic : ∀ k, cv w S x₀ x₁ k ∈ S ∧ cv w S x₀ x₁ (k + 1) ∈ nbrs w S (cv w S x₀ x₁ k)
  | 0 => ⟨hx₀, hx₁⟩
  | k + 1 => by
    obtain ⟨h1, h3⟩ := cv_basic k
    have hS : cv w S x₀ x₁ (k + 1) ∈ S := (mem_nbrs.1 h3).2.1
    refine ⟨hS, ?_⟩
    rw [cv_add_two]
    exact (nxt_spec h2 hS (nbrs_symm' h1 h3)).1

theorem cv_mem (k : ℕ) : cv w S x₀ x₁ k ∈ S := (cv_basic h2 hx₀ hx₁ k).1

theorem cv_adj (k : ℕ) : cv w S x₀ x₁ (k + 1) ∈ nbrs w S (cv w S x₀ x₁ k) :=
  (cv_basic h2 hx₀ hx₁ k).2

theorem cv_adj' (k : ℕ) : cv w S x₀ x₁ k ∈ nbrs w S (cv w S x₀ x₁ (k + 1)) :=
  nbrs_symm' (cv_mem h2 hx₀ hx₁ k) (cv_adj h2 hx₀ hx₁ k)

theorem cv_ne_two (k : ℕ) : cv w S x₀ x₁ (k + 2) ≠ cv w S x₀ x₁ k := by
  rw [cv_add_two]
  exact (nxt_spec h2 (cv_mem h2 hx₀ hx₁ (k + 1)) (cv_adj' h2 hx₀ hx₁ k)).2.1

theorem cv_ne_succ (k : ℕ) : cv w S x₀ x₁ (k + 1) ≠ cv w S x₀ x₁ k :=
  (mem_nbrs.1 (cv_adj h2 hx₀ hx₁ k)).1

theorem nbrs_cv (k : ℕ) :
    nbrs w S (cv w S x₀ x₁ (k + 1)) = {cv w S x₀ x₁ k, cv w S x₀ x₁ (k + 2)} := by
  rw [cv_add_two]
  exact (nxt_spec h2 (cv_mem h2 hx₀ hx₁ (k + 1)) (cv_adj' h2 hx₀ hx₁ k)).2.2

end Walk

theorem chain_map_succ {α : Type*} (R : α → α → Prop) : ∀ (n : ℕ) (f : ℕ → α),
    (∀ k < n, R (f k) (f (k + 1))) → List.Chain R (f 0) ((List.range n).map fun k => f (k + 1))
  | 0, f, _ => by simp
  | n + 1, f, h => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    refine List.Chain.cons (h 0 (by omega)) ?_
    have := chain_map_succ R n (fun k => f (k + 1)) (fun k hk => h (k + 1) (by omega))
    simpa [Function.comp_def] using this

/-- **Cycle identification.** A connected graph in which every vertex has two neighbours is the
cycle `C_n`, `n = |S|`; it contains a cycle with `n` vertices. -/
theorem cycle_iso (hconn : GConn w S) (h2 : ∀ v ∈ S, (nbrs w S v).card = 2) :
    3 ≤ S.card ∧ (∃ e : Fin S.card → V, IsoOn e ((memCyc S.card).w S.card) Finset.univ w S) ∧
      ∃ a t, IsCycleL w S a t ∧ t.length + 1 = S.card := by
  obtain ⟨x₀, hx₀⟩ := hconn.1
  obtain ⟨x₁, hx₁⟩ : (nbrs w S x₀).Nonempty := by
    rw [← Finset.card_pos, h2 x₀ hx₀]; norm_num
  obtain ⟨v, hv⟩ : ∃ v : ℕ → V, v = cv w S x₀ x₁ := ⟨_, rfl⟩
  have hmem : ∀ k, v k ∈ S := by rw [hv]; exact cv_mem h2 hx₀ hx₁
  have hadj : ∀ k, v (k + 1) ∈ nbrs w S (v k) := by rw [hv]; exact cv_adj h2 hx₀ hx₁
  have hadj' : ∀ k, v k ∈ nbrs w S (v (k + 1)) := by rw [hv]; exact cv_adj' h2 hx₀ hx₁
  have hne2 : ∀ k, v (k + 2) ≠ v k := by rw [hv]; exact cv_ne_two h2 hx₀ hx₁
  have hne1 : ∀ k, v (k + 1) ≠ v k := by rw [hv]; exact cv_ne_succ h2 hx₀ hx₁
  have hnb : ∀ k, nbrs w S (v (k + 1)) = {v k, v (k + 2)} := by rw [hv]; exact nbrs_cv h2 hx₀ hx₁
  clear hv
  -- a first repetition
  have hex : ∃ j, ∃ i < j, v i = v j := by
    obtain ⟨i, hi, j, hj, hij, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := Finset.range (S.card + 1)) (t := S) (f := v) (by simp) (fun k _ => hmem k)
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · exact ⟨j, i, h, e⟩
    · exact ⟨i, j, h, e.symm⟩
  obtain ⟨j, ⟨i, hij, hvij⟩, hdist⟩ : ∃ j, (∃ i < j, v i = v j) ∧
      ∀ i₁ < j, ∀ i₂ < j, v i₁ = v i₂ → i₁ = i₂ := by
    refine ⟨Nat.find hex, Nat.find_spec hex, fun i₁ h₁ i₂ h₂ e => ?_⟩
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact Nat.find_min hex h₂ ⟨i₁, h, e⟩
    · exact Nat.find_min hex h₁ ⟨i₂, h, e.symm⟩
  -- the repetition is at the start
  have hi0 : i = 0 := by
    by_contra hi0
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have hmemj : v j' ∈ nbrs w S (v (i' + 1)) := by rw [hvij]; exact hadj' j'
    rw [hnb i', Finset.mem_insert, Finset.mem_singleton] at hmemj
    rcases hmemj with e | e
    · have := hdist j' (by omega) i' (by omega) e
      omega
    · rcases Nat.lt_or_ge (i' + 2) (j' + 1) with h | h
      · have h' := hdist j' (by omega) (i' + 2) h e
        subst h'
        exact hne2 (i' + 1) (by rw [show i' + 1 + 2 = i' + 2 + 1 by omega]; exact hvij.symm)
      · have h' : i' + 2 = j' + 1 := by omega
        rw [← h'] at hvij
        exact hne1 (i' + 1) hvij.symm
  subst hi0
  have hj3 : 3 ≤ j := by
    rcases Nat.lt_or_ge j 3 with h | h
    · interval_cases j
      · exact absurd hvij.symm (hne1 0)
      · exact absurd hvij.symm (hne2 0)
    · exact h
  -- the neighbours of `v 0`
  have hjm : v (j - 1) ∈ nbrs w S (v 0) := by
    have := hadj' (j - 1)
    rw [show j - 1 + 1 = j by omega, ← hvij] at this
    exact this
  have hne1j : v 1 ≠ v (j - 1) := fun e => by
    have := hdist 1 (by omega) (j - 1) (by omega) e
    omega
  have hnb0 : nbrs w S (v 0) = {v 1, v (j - 1)} := by
    have hsub : ({v 1, v (j - 1)} : Finset V) ⊆ nbrs w S (v 0) := by
      intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact hadj 0
      · rw [Finset.mem_singleton.1 hz]; exact hjm
    exact (Finset.eq_of_subset_of_card_le hsub (by
      rw [h2 _ (hmem 0), Finset.card_pair hne1j])).symm
  -- the neighbours, with indices mod `j`
  have hnbmod : ∀ k < j, nbrs w S (v k) = {v ((k + 1) % j), v ((k + j - 1) % j)} := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · rw [show (0 + 1) % j = 1 from Nat.mod_eq_of_lt (by omega),
        show (0 + j - 1) % j = j - 1 from by rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)]
      exact hnb0
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [hnb k', show (k' + 1 + j - 1) % j = k' from by
        rw [show k' + 1 + j - 1 = k' + j by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]]
      rcases Nat.lt_or_ge (k' + 2) j with h | h
      · rw [show (k' + 1 + 1) % j = k' + 2 from Nat.mod_eq_of_lt h, Finset.pair_comm]
      · have hj : k' + 2 = j := by omega
        rw [show (k' + 1 + 1) % j = 0 by rw [show k' + 1 + 1 = j by omega, Nat.mod_self], hj,
          ← hvij, Finset.pair_comm]
  -- the first `j` vertices are all of `S`
  have hclosed : ∀ k < j, nbrs w S (v k) ⊆ (Finset.range j).image v := by
    intro k hk z hz
    rw [hnbmod k hk, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact Finset.mem_image_of_mem v (Finset.mem_range.2 (Nat.mod_lt _ (by omega)))
    · exact Finset.mem_image_of_mem v (Finset.mem_range.2 (Nat.mod_lt _ (by omega)))
  have hAS : (Finset.range j).image v = S := by
    apply Finset.Subset.antisymm
    · intro z hz
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hz
      exact hmem k
    · intro z hz
      have hr := hconn.2 (v 0) (hmem 0) z hz
      clear hz
      induction hr with
      | refl => exact Finset.mem_image_of_mem v (Finset.mem_range.2 (by omega))
      | @tail b c' _ hbc ih =>
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 ih
        exact hclosed k (Finset.mem_range.1 hk) ((gAdj_iff.1 hbc).2)
  have hcard : S.card = j := by
    rw [← hAS, Finset.card_image_of_injOn, Finset.card_range]
    intro k₁ h₁ k₂ h₂ e
    exact hdist k₁ (Finset.mem_range.1 h₁) k₂ (Finset.mem_range.1 h₂) e
  have key2 : ∀ x < j, ∀ y < j, x ≠ y →
      ((y = (x + 1) % j ∨ x = (y + 1) % j) ↔ w s(v x, v y) ≠ 0) := by
    intro x hx y hy hxy
    have hvne : v x ≠ v y := fun e => hxy (hdist _ hx _ hy e)
    have hm1 : (x + 1) % j < j := Nat.mod_lt _ (by omega)
    have hm2 : (x + j - 1) % j < j := Nat.mod_lt _ (by omega)
    constructor
    · intro h
      have : v y ∈ nbrs w S (v x) := by
        rw [hnbmod x hx, Finset.mem_insert, Finset.mem_singleton]
        rcases h with h | h
        · left; rw [h]
        · right
          congr 1
          rcases Nat.lt_or_ge (y + 1) j with hy1 | hy1
          · rw [Nat.mod_eq_of_lt hy1] at h
            rw [h, show y + 1 + j - 1 = y + j by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hy]
          · have : y + 1 = j := by omega
            rw [this, Nat.mod_self] at h
            rw [h, show 0 + j - 1 = y by omega, Nat.mod_eq_of_lt hy]
      exact (mem_nbrs.1 this).2.2
    · intro hw
      have hmemb : v y ∈ nbrs w S (v x) := mem_nbrs.2 ⟨Ne.symm hvne, hmem y, hw⟩
      rw [hnbmod x hx, Finset.mem_insert, Finset.mem_singleton] at hmemb
      rcases hmemb with h | h
      · exact Or.inl (hdist _ hy _ hm1 h)
      · right
        have e := hdist _ hy _ hm2 h
        rw [e]
        rcases Nat.eq_zero_or_pos x with h0 | hpos
        · rw [h0, show 0 + j - 1 = j - 1 by omega, Nat.mod_eq_of_lt (show j - 1 < j by omega),
            show j - 1 + 1 = j by omega, Nat.mod_self]
        · rw [show x + j - 1 = (x - 1) + j by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (show x - 1 < j by omega), show x - 1 + 1 = x by omega,
            Nat.mod_eq_of_lt hx]
  refine ⟨by omega, ⟨fun a => v a.1, ?_, ?_, ?_⟩, ?_⟩
  · intro a _ b _ e
    have := a.2
    have := b.2
    exact Fin.ext (hdist a.1 (by omega) b.1 (by omega) e)
  · ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, rfl⟩; exact hmem a.1
    · intro hz
      have hz' : z ∈ (Finset.range j).image v := by rw [hAS]; exact hz
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hz'
      exact ⟨⟨k, by rw [hcard]; exact Finset.mem_range.1 hk⟩, rfl⟩
  · intro a _ b _ hab
    have ha : a.1 < j := by have := a.2; omega
    have hb : b.1 < j := by have := b.2; omega
    have hab' : a.1 ≠ b.1 := fun e => hab (Fin.ext e)
    rw [Mem.w_ne_zero, memCyc_adjB a.2 b.2, and_iff_right hab']
    have := key2 a.1 ha b.1 hb hab'
    rw [← hcard] at this
    exact this
  · refine ⟨v 0, (List.range (j - 1)).map fun k => v (k + 1), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · simp only [List.length_map, List.length_range]; omega
    · rw [List.nodup_cons]
      refine ⟨fun h => ?_, ?_⟩
      · obtain ⟨k, hk, e⟩ := List.mem_map.1 h
        have := hdist (k + 1) (by simp at hk; omega) 0 (by omega) e
        omega
      · apply List.Nodup.map_on _ List.nodup_range
        intro k₁ h₁ k₂ h₂ e
        simp only [List.mem_range] at h₁ h₂
        have := hdist (k₁ + 1) (by omega) (k₂ + 1) (by omega) e
        omega
    · intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact hmem 0
      · obtain ⟨k, -, rfl⟩ := List.mem_map.1 hz; exact hmem _
    · have e : ((List.range (j - 1)).map fun k => v (k + 1)) ++ [v 0] =
          (List.range j).map fun k => v (k + 1) := by
        conv_rhs => rw [show j = j - 1 + 1 by omega, List.range_succ]
        rw [List.map_append, List.map_singleton, show j - 1 + 1 = j by omega, ← hvij]
      rw [e]
      exact chain_map_succ _ j v (fun k _ => gAdj_iff.2 ⟨hmem k, hadj k⟩)
    · simp only [List.length_map, List.length_range]; omega

end Cl

end Eppstein
