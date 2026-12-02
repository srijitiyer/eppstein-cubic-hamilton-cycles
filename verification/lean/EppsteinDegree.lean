import EppsteinTheoremM

/-!
# Degree and digon bookkeeping (Milestone 3)

The reductions of Milestone 2 delete vertices (`Finset.erase`) and add edges (`addEdge`). To apply
the induction hypothesis of Theorem M, the reduced graph must again be a cubic multigraph, with a
smaller `N`. This file provides the general bookkeeping:

* `deg_erase`: `deg w (S - u) v + w(vu) = deg w S v`;
* `deg_addEdge`: adding `xy` raises the degrees of `x` and `y` by one;
* `digons_subset`: if the reduced multiplicities agree with the old ones off the new edges, and the
  new edges are single, the digons of the reduced graph are old digons;

and uses it for the triangle (`TriHyp.triW_cubic`, `TriHyp.bigN_le`), which turns the adapter
`TriHyp.mreduce` into `TriHyp.mreduce_of_cubic`, a step of the induction whose only hypothesis is
that `G` is a cubic multigraph (for an edge `e` away from the triangle).
-/

set_option linter.unusedSectionVars false

namespace Eppstein

open Finset

variable {V : Type*} [DecidableEq V] {w : Sym2 V → ℕ} {S : Finset V}

/-- Deleting `u` lowers the degree of `v` by `w(vu)`. -/
theorem deg_erase {u v : V} (hu : u ∈ S) (huv : u ≠ v) :
    deg w (S.erase u) v + w s(v, u) = deg w S v := by
  rw [deg, deg, erase_right_comm]
  exact sum_erase_add _ _ (mem_erase.2 ⟨huv, hu⟩)

/-- Adding a copy of `xy` (with `x ≠ y` in `S`) raises the degrees of `x` and `y` by one. -/
theorem deg_addEdge {x y v : V} (hxy : x ≠ y) (hx : x ∈ S) (hy : y ∈ S) :
    deg (addEdge w x y) S v =
      deg w S v + (if v = x then 1 else 0) + (if v = y then 1 else 0) := by
  have h : ∀ u, addEdge w x y s(v, u) = w s(v, u) + (if s(v, u) = s(x, y) then 1 else 0) := by
    intro u; simp only [addEdge]; split_ifs <;> simp
  rw [deg, deg, sum_congr rfl fun u _ => h u, sum_add_distrib, add_assoc]
  congr 1
  rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  by_cases hvx : v = x
  · subst hvx
    have : (S.erase v).filter (fun u => s(v, u) = s(v, y)) = {y} := by
      ext u
      simp only [mem_filter, mem_erase, mem_singleton]
      constructor
      · rintro ⟨-, e⟩; exact Sym2.congr_right.1 e
      · rintro rfl; exact ⟨⟨Ne.symm hxy, hy⟩, rfl⟩
    rw [this, card_singleton, if_pos rfl, if_neg hxy]
  by_cases hvy : v = y
  · subst hvy
    have : (S.erase v).filter (fun u => s(v, u) = s(x, v)) = {x} := by
      ext u
      simp only [mem_filter, mem_erase, mem_singleton]
      constructor
      · rintro ⟨-, e⟩; exact (sym2_eq_swap_iff.1 e)
      · rintro rfl; exact ⟨⟨hxy, hx⟩, Sym2.eq_swap⟩
    rw [this, card_singleton, if_neg hvx, if_pos rfl]
  · have : (S.erase v).filter (fun u => s(v, u) = s(x, y)) = ∅ := by
      ext u
      simp only [mem_filter, mem_erase, Finset.not_mem_empty, iff_false, not_and]
      intro _ e
      exact sym2_ne hvx hvy e
    rw [this, card_empty, if_neg hvx, if_neg hvy]

/-- **Digons of a reduced graph.** If `w'` agrees with `w` on the pairs inside `S' ⊆ S` except on
some pairs of multiplicity `1`, every digon of `(w', S')` is a digon of `(w, S)`. -/
theorem digons_subset {w' : Sym2 V → ℕ} {S' : Finset V} (hS : S' ⊆ S)
    (hw : ∀ p ∈ edges w' S', w' p = w p ∨ w' p = 1) : digons w' S' ⊆ digons w S := by
  intro p hp
  simp only [digons, mem_filter] at hp ⊢
  obtain ⟨hpE, hp2⟩ := hp
  rcases hw p hpE with h | h
  · have := mem_edges.1 hpE
    refine ⟨mem_edges.2 ⟨Finset.mem_sym2_iff.2 fun z hz => hS ((Finset.mem_sym2_iff.1 this.1) z hz),
      by omega, this.2.2⟩, by omega⟩
  · omega

/-- `w(vu) = 0` when `v` is not a neighbour of `u` (with `v ∈ S`, `v ≠ u`). -/
theorem w_eq_zero_of_not_nbr {u v : V} (hv : v ∈ S) (hvu : v ≠ u) (h : v ∉ nbrs w S u) :
    w s(v, u) = 0 := by
  by_contra hne
  exact h (mem_nbrs.2 ⟨hvu, hv, by rw [Sym2.eq_swap]; exact hne⟩)

namespace TriHyp

variable {a b c a₁ b₁ c₁ : V} (H : TriHyp w S a b c a₁ b₁ c₁)
include H

theorem mem_S' {v : V} (hv : v ∈ S) (hvb : v ≠ b) (hvc : v ≠ c) : v ∈ (S.erase b).erase c :=
  mem_erase.2 ⟨hvc, mem_erase.2 ⟨hvb, hv⟩⟩

/-- **`G/T` is a cubic multigraph** (Step 3: "`G/T` is simple cubic"). -/
theorem triW_cubic (hG : IsCubicMG w S) : IsCubicMG (triW w a b₁ c₁) ((S.erase b).erase c) := by
  obtain ⟨hab, hac, haa₁, hab₁, hac₁, hbc, hba₁, hbb₁, hbc₁, hca₁, hcb₁, hcc₁, ha₁b₁, ha₁c₁,
    hb₁c₁⟩ := H.dist
  have haS' := H.mem_S' H.ha (hab) (hac)
  have hb₁S' := H.mem_S' H.hb₁ (Ne.symm hbb₁) (Ne.symm hcb₁)
  have hc₁S' := H.mem_S' H.hc₁ (Ne.symm hbc₁) (Ne.symm hcc₁)
  refine ⟨fun v hv => ?_, fun p hp => ?_⟩
  · obtain ⟨hvc, hv'⟩ := mem_erase.1 hv
    obtain ⟨hvb, hvS⟩ := mem_erase.1 hv'
    have e1 := deg_erase (w := w) (S := S.erase b) (mem_erase.2 ⟨Ne.symm hbc, H.hc⟩) (Ne.symm hvc)
    have e2 := deg_erase (w := w) (S := S) H.hb (Ne.symm hvb)
    have h3 := hG.1 v hvS
    rw [triW, deg_addEdge hac₁ haS' hc₁S', deg_addEdge hab₁ haS' hb₁S']
    by_cases hva : v = a
    · subst hva
      rw [H.wac] at e1; rw [H.wab] at e2
      simp only [if_true, hab₁, hac₁, if_false]
      omega
    by_cases hvb₁ : v = b₁
    · subst hvb₁
      have hcz : w s(v, c) = 0 := w_eq_zero_of_not_nbr H.hb₁ (Ne.symm hcb₁) (by
        rw [H.nc]; simp only [mem_insert, mem_singleton, not_or]
        exact ⟨Ne.symm hab₁, Ne.symm hbb₁, hb₁c₁⟩)
      have hbz : w s(v, b) = 1 := by rw [Sym2.eq_swap]; exact H.wbb
      rw [hcz] at e1; rw [hbz] at e2
      simp only [hva, if_false, if_true, hb₁c₁]
      omega
    by_cases hvc₁ : v = c₁
    · subst hvc₁
      have hbz : w s(v, b) = 0 := w_eq_zero_of_not_nbr H.hc₁ (Ne.symm hbc₁) (by
        rw [H.nb]; simp only [mem_insert, mem_singleton, not_or]
        exact ⟨Ne.symm hac₁, Ne.symm hcc₁, Ne.symm hb₁c₁⟩)
      have hcz : w s(v, c) = 1 := by rw [Sym2.eq_swap]; exact H.wcc
      rw [hcz] at e1; rw [hbz] at e2
      simp only [hva, hvb₁, if_false, if_true]
      omega
    · have hbz : w s(v, b) = 0 := w_eq_zero_of_not_nbr hvS hvb (by
        rw [H.nb]; simp only [mem_insert, mem_singleton, not_or]; exact ⟨hva, hvc, hvb₁⟩)
      have hcz : w s(v, c) = 0 := w_eq_zero_of_not_nbr hvS hvc (by
        rw [H.nc]; simp only [mem_insert, mem_singleton, not_or]; exact ⟨hva, hvb, hvc₁⟩)
      rw [hcz] at e1; rw [hbz] at e2
      simp only [hva, hvb₁, hvc₁, if_false]
      omega
  · have hpS : p ∈ edges w S ∨ p = s(a, b₁) ∨ p = s(a, c₁) := by
      by_cases e1 : p = s(a, b₁)
      · exact Or.inr (Or.inl e1)
      by_cases e2 : p = s(a, c₁)
      · exact Or.inr (Or.inr e2)
      left
      have := mem_edges.1 hp
      rw [triW, addEdge_ne e2, addEdge_ne e1] at this
      exact mem_edges.2 ⟨Finset.mem_sym2_iff.2 fun z hz =>
        (mem_erase.1 (mem_erase.1 ((Finset.mem_sym2_iff.1 this.1) z hz)).2).2, this.2.1, this.2.2⟩
    rcases hpS with hp | rfl | rfl
    · by_cases e1 : p = s(a, b₁)
      · rw [e1, H.triW_ab₁]; omega
      by_cases e2 : p = s(a, c₁)
      · rw [e2, H.triW_ac₁]; omega
      rw [triW, addEdge_ne e2, addEdge_ne e1]
      exact hG.2 p hp
    · rw [H.triW_ab₁]; omega
    · rw [H.triW_ac₁]; omega

/-- **`N(G/T) + 2 ≤ N(G)`**: two vertices fewer, and no new digon. -/
theorem bigN_le : bigN (triW w a b₁ c₁) ((S.erase b).erase c) + 2 ≤ bigN w S := by
  obtain ⟨hab, hac, haa₁, hab₁, hac₁, hbc, hba₁, hbb₁, hbc₁, hca₁, hcb₁, hcc₁, ha₁b₁, ha₁c₁,
    hb₁c₁⟩ := H.dist
  have hsub : digons (triW w a b₁ c₁) ((S.erase b).erase c) ⊆ digons w S := by
    refine digons_subset (fun z hz => (mem_erase.1 (mem_erase.1 hz).2).2) fun p _ => ?_
    by_cases e1 : p = s(a, b₁)
    · right; rw [e1, H.triW_ab₁]
    by_cases e2 : p = s(a, c₁)
    · right; rw [e2, H.triW_ac₁]
    left; rw [triW, addEdge_ne e2, addEdge_ne e1]
  have hcard : ((S.erase b).erase c).card + 2 = S.card := by
    rw [card_erase_of_mem (mem_erase.2 ⟨Ne.symm hbc, H.hc⟩), card_erase_of_mem H.hb]
    have : 2 ≤ S.card := by
      have := card_le_card (show ({b, c} : Finset V) ⊆ S from by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl; exacts [H.hb, H.hc])
      rw [card_pair hbc] at this; exact this
    omega
  have := card_le_card hsub
  unfold bigN
  omega

/-- **Step 3 as an induction step**, for an edge `e` away from the triangle: the only hypothesis
is that `G` is a cubic multigraph. -/
theorem mreduce_of_cubic {V : Type} [DecidableEq V] {w : Sym2 V → ℕ} {S : Finset V}
    {a b c a₁ b₁ c₁ : V} (H : TriHyp w S a b c a₁ b₁ c₁) (hG : IsCubicMG w S) {e : Sym2 V}
    (he : e ∈ edges w S) (ha : a ∉ e) (hb : b ∉ e) (hc : c ∉ e) : MReduce w S e := by
  refine H.mreduce (H.triW_cubic hG) (by have := H.bigN_le; omega) ?_ ha hb hc
  have := mem_edges.1 he
  refine mem_edges.2 ⟨Finset.mem_sym2_iff.2 fun z hz => ?_, ?_, this.2.2⟩
  · refine H.mem_S' ((Finset.mem_sym2_iff.1 this.1) z hz) ?_ ?_
    · rintro rfl; exact hb hz
    · rintro rfl; exact hc hz
  · rw [H.triW_out (fun z hz => mem_triO.2 ⟨(Finset.mem_sym2_iff.1 this.1) z hz,
      fun e' => ha (e' ▸ hz), fun e' => hb (e' ▸ hz), fun e' => hc (e' ▸ hz)⟩)]
    exact this.2.1

end TriHyp

end Eppstein
