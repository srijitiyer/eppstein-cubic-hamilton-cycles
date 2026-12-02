import EppsteinTotalCycles
import EppsteinFrames

/-!
# Relabelling proof-layer graphs (Milestone 6)

The necklaces of `proof.md` D1 are built on the proof layer, on the ambient type `ℕ × ℕ` (bead,
position), where their Hamilton cycles are counted by the 2-edge-cut product. This file transfers
such a graph to a Mathlib graph on `Fin n`.

* **Congruence** (`hcW_congr`, `hcTot_congr`): the counts only depend on the multiplicities of
  pairs inside `S`.
* **Hamilton cycles along an isomorphism** (`IsoOn.isHC_image`): an `IsoOn` map (`EppsteinFrames`:
  injective on `S'`, onto `S`, adjacency preserved) maps Hamilton cycles to Hamilton cycles; with
  its inverse on `S` (`IsoOn.exists_inv`) this gives `h(G) = h(G')` for simple graphs
  (`IsoOn.hcTot_eq`).
* **Realization on `Fin n`** (`exists_fin_graph`): a simple cubic multigraph `(w, S)` with
  `|S| = n` is isomorphic to a cubic `G : SimpleGraph (Fin n)` with `hcCount G = h(w, S)`.
-/

set_option linter.unusedSectionVars false

namespace Eppstein

open Finset

variable {V V' : Type*} [DecidableEq V] [DecidableEq V']

/-! ### Congruence -/

section Congr

variable {w w' : Sym2 V → ℕ} {S : Finset V}

theorem edges_congr (h : ∀ p ∈ S.sym2, w p = w' p) : edges w S = edges w' S := by
  ext p
  simp only [mem_edges]
  constructor
  · rintro ⟨hp, h0, hd⟩
    exact ⟨hp, by rwa [← h p hp], hd⟩
  · rintro ⟨hp, h0, hd⟩
    exact ⟨hp, by rwa [h p hp], hd⟩

theorem isHC_congr (h : ∀ p ∈ S.sym2, w p = w' p) {C : Finset (Sym2 V)} :
    IsHC w S C ↔ IsHC w' S C := by
  unfold IsHC
  rw [edges_congr h]

theorem hcSet_congr (h : ∀ p ∈ S.sym2, w p = w' p) : hcSet w S = hcSet w' S := by
  classical
  ext C
  rw [mem_hcSet, mem_hcSet, isHC_congr h]

/-- `h(G, e)` only depends on the multiplicities inside `S`. -/
theorem hcW_congr (h : ∀ p ∈ S.sym2, w p = w' p) (e : Sym2 V) : hcW w S e = hcW w' S e := by
  rw [hcW, hcW, hcSet_congr h]
  refine sum_congr rfl fun C hC => prod_congr rfl fun p hp => h p ?_
  exact (mem_edges.1 ((mem_hcSet.1 (mem_filter.1 hC).1).subset (mem_of_mem_erase hp))).1

/-- `h(G)` only depends on the multiplicities inside `S`. -/
theorem hcTot_congr (h : ∀ p ∈ S.sym2, w p = w' p) : hcTot w S = hcTot w' S := by
  rw [hcTot, hcTot, hcSet_congr h]
  refine sum_congr rfl fun C hC => prod_congr rfl fun p hp => h p ?_
  exact (mem_edges.1 ((mem_hcSet.1 hC).subset hp)).1

end Congr

/-! ### Hamilton cycles along an isomorphism -/

namespace IsoOn

variable {f : V' → V} {w' : Sym2 V' → ℕ} {S' : Finset V'} {w : Sym2 V → ℕ} {S : Finset V}

/-- **An isomorphism maps Hamilton cycles to Hamilton cycles.** -/
theorem isHC_image (h : IsoOn f w' S' w S) {C : Finset (Sym2 V')} (hC : IsHC w' S' C) :
    IsHC w S (C.image (Sym2.map f)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hp
    induction q using Sym2.ind with
    | h a b =>
      obtain ⟨ha, hb, hw, hab⟩ := mk_mem_edges.1 (hC.subset hq)
      rw [Sym2.map_pair_eq]
      exact mk_mem_edges.2 ⟨h.mem_of_mem ha, h.mem_of_mem hb, (h.adj a ha b hb hab).1 hw,
        h.ne_of_ne ha hb hab⟩
  · obtain ⟨a, ha⟩ := hC.2.1
    exact ⟨f a, h.mem_of_mem ha⟩
  · intro v hv
    obtain ⟨a, ha, rfl⟩ := h.exists_pre hv
    have key : S.filter (fun u => s(f a, u) ∈ C.image (Sym2.map f)) =
        (S'.filter fun b => s(a, b) ∈ C).image f := by
      ext u
      simp only [mem_filter, mem_image]
      constructor
      · rintro ⟨hu, q, hq, hqe⟩
        obtain ⟨b, hb, rfl⟩ := h.exists_pre hu
        refine ⟨b, ⟨hb, ?_⟩, rfl⟩
        induction q using Sym2.ind with
        | h c d =>
          rw [Sym2.map_pair_eq] at hqe
          have hc := hC.inside hq c (Sym2.mem_mk_left _ _)
          have hd := hC.inside hq d (Sym2.mem_mk_right _ _)
          rcases Sym2.eq_iff.1 hqe with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rwa [h.inj c hc a ha h1, h.inj d hd b hb h2] at hq
          · rwa [h.inj c hc b hb h1, h.inj d hd a ha h2, Sym2.eq_swap] at hq
      · rintro ⟨b, ⟨hb, hab⟩, rfl⟩
        exact ⟨h.mem_of_mem hb, s(a, b), hab, by rw [Sym2.map_pair_eq]⟩
    rw [key, card_image_of_injOn fun x hx y hy e =>
      h.inj x (mem_filter.1 (mem_coe.1 hx)).1 y (mem_filter.1 (mem_coe.1 hy)).1 e]
    exact hC.2.2.1 a ha
  · intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := h.exists_pre hx
    obtain ⟨b, hb, rfl⟩ := h.exists_pre hy
    exact (hC.conn ha hb).lift f fun u v huv =>
      mem_image.2 ⟨s(u, v), huv, Sym2.map_pair_eq f u v⟩

/-- **The inverse isomorphism** on `S`. -/
theorem exists_inv [Nonempty V'] (h : IsoOn f w' S' w S) :
    ∃ g : V → V', IsoOn g w S w' S' ∧ (∀ a ∈ S', g (f a) = a) ∧ ∀ v ∈ S, f (g v) = v := by
  classical
  set g := Function.invFunOn f (S' : Set V') with hg
  have hinj : Set.InjOn f (S' : Set V') := fun x hx y hy e => h.inj x hx y hy e
  have hgf' : ∀ a ∈ S', g (f a) = a := fun a ha => hinj.leftInvOn_invFunOn ha
  have hex : ∀ v ∈ S, ∃ a ∈ (S' : Set V'), f a = v := fun v hv => by
    obtain ⟨a, ha, rfl⟩ := h.exists_pre hv
    exact ⟨a, ha, rfl⟩
  have hgS : ∀ v ∈ S, g v ∈ S' := fun v hv => Function.invFunOn_mem (hex v hv)
  have hfg : ∀ v ∈ S, f (g v) = v := fun v hv => Function.invFunOn_eq (hex v hv)
  refine ⟨g, ⟨fun x hx y hy e => ?_, ?_, fun x hx y hy hxy => ?_⟩, hgf', hfg⟩
  · rw [← hfg x hx, ← hfg y hy, e]
  · ext a
    simp only [mem_image]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact hgS v hv
    · intro ha
      exact ⟨f a, h.mem_of_mem ha, hgf' a ha⟩
  · have hne : g x ≠ g y := fun e => hxy (by rw [← hfg x hx, ← hfg y hy, e])
    have := h.adj (g x) (hgS x hx) (g y) (hgS y hy) hne
    rw [hfg x hx, hfg y hy] at this
    exact this.symm

end IsoOn

theorem image_image_map_of_inv {α β : Type*} [DecidableEq α] [DecidableEq β] {f : α → β}
    {g : β → α} {T : Finset α} {C : Finset (Sym2 α)} (hgf : ∀ a ∈ T, g (f a) = a)
    (hC : ∀ p ∈ C, ∀ z ∈ p, z ∈ T) : (C.image (Sym2.map f)).image (Sym2.map g) = C := by
  rw [image_image]
  conv_rhs => rw [← image_id (s := C)]
  refine image_congr fun p hp => ?_
  induction p using Sym2.ind with
  | h a b =>
    simp only [Function.comp_apply, Sym2.map_pair_eq, id]
    rw [hgf a (hC _ hp a (Sym2.mem_mk_left _ _)), hgf b (hC _ hp b (Sym2.mem_mk_right _ _))]

namespace IsoOn

variable {f : V' → V} {w' : Sym2 V' → ℕ} {S' : Finset V'} {w : Sym2 V → ℕ} {S : Finset V}

/-- **Isomorphic simple graphs have the same number of Hamilton cycles.** -/
theorem hcTot_eq (h : IsoOn f w' S' w S) (hs : IsSimpleMG w S) (hs' : IsSimpleMG w' S') :
    hcTot w S = hcTot w' S' := by
  classical
  rcases S'.eq_empty_or_nonempty with rfl | ⟨a₀, -⟩
  · have hS : S = ∅ := by rw [← h.image, image_empty]
    subst hS
    rw [hcTot_empty, hcTot_empty]
  haveI : Nonempty V' := ⟨a₀⟩
  obtain ⟨g, hg, hgf, hfg⟩ := h.exists_inv
  rw [hcTot_eq_card_of_simple hs, hcTot_eq_card_of_simple hs']
  apply le_antisymm
  · refine card_le_card_of_injOn (fun C => C.image (Sym2.map g))
      (fun C hC => mem_hcSet.2 (hg.isHC_image (mem_hcSet.1 hC))) ?_
    intro C₁ hC₁ C₂ hC₂ heq
    have h₁ := mem_hcSet.1 (mem_coe.1 hC₁)
    have h₂ := mem_hcSet.1 (mem_coe.1 hC₂)
    have e := congrArg (fun D => D.image (Sym2.map f)) heq
    simp only at e
    rwa [image_image_map_of_inv hfg fun p hp => h₁.inside hp,
      image_image_map_of_inv hfg fun p hp => h₂.inside hp] at e
  · refine card_le_card_of_injOn (fun C => C.image (Sym2.map f))
      (fun C hC => mem_hcSet.2 (h.isHC_image (mem_hcSet.1 hC))) ?_
    intro C₁ hC₁ C₂ hC₂ heq
    have h₁ := mem_hcSet.1 (mem_coe.1 hC₁)
    have h₂ := mem_hcSet.1 (mem_coe.1 hC₂)
    have e := congrArg (fun D => D.image (Sym2.map g)) heq
    simp only at e
    rwa [image_image_map_of_inv hgf fun p hp => h₁.inside hp,
      image_image_map_of_inv hgf fun p hp => h₂.inside hp] at e

end IsoOn

/-! ### Realization on `Fin n` -/

/-- **A simple cubic multigraph on `n` vertices is a cubic graph on `Fin n` with the same number of
Hamilton cycles.** -/
theorem exists_fin_graph {w : Sym2 V → ℕ} {S : Finset V} (hG : IsCubicMG w S)
    (hs : IsSimpleMG w S) {n : ℕ} (hn : S.card = n) :
    ∃ G : SimpleGraph (Fin n), IsCubic G ∧ hcCount G = hcTot w S := by
  classical
  set e := S.equivFinOfCardEq hn with he
  set f : Fin n → V := fun i => (e.symm i).val with hf
  have finj : ∀ i j, f i = f j → i = j := fun i j hij => e.symm.injective (Subtype.ext hij)
  have fS : ∀ i, f i ∈ S := fun i => (e.symm i).2
  let G : SimpleGraph (Fin n) :=
    { Adj := fun i j => i ≠ j ∧ w s(f i, f j) ≠ 0
      symm := fun i j h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩
      loopless := fun i h => h.1 rfl }
  have hadj : ∀ i j, G.Adj i j ↔ i ≠ j ∧ w s(f i, f j) ≠ 0 := fun _ _ => Iff.rfl
  have hiso : IsoOn f (wOf G) univ w S := by
    refine ⟨fun i _ j _ hij => finj i j hij, ?_, fun i _ j _ hij => ?_⟩
    · ext v
      simp only [mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        exact fS i
      · intro hv
        exact ⟨e ⟨v, hv⟩, by simp [hf]⟩
    · rw [wOf]
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, hadj, ne_eq,
        ite_eq_right_iff, one_ne_zero, imp_false, not_not]
      exact ⟨fun h => h.2, fun h => ⟨hij, h⟩⟩
  have hs' : IsSimpleMG (wOf G) univ := isSimpleMG_wOf G
  refine ⟨G, fun i => ?_, ?_⟩
  · rw [natCard_neighborSet, ← deg_wOf, deg_eq_sum_nbrs,
      sum_congr rfl fun t ht => w_eq_one_of_nbrs hs' (mem_univ i) ht, sum_const, smul_eq_mul,
      mul_one, ← hiso.card_nbrs (mem_univ i)]
    exact card_nbrs_of_simple hG hs (fS i)
  · rw [← hcTot_wOf, hiso.hcTot_eq hs hs']

end Eppstein
