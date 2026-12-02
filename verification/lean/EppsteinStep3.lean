import EppsteinStep2

/-!
# Step 3 of Theorem M: triangles (Milestone 3)

`G` is a simple cubic multigraph that is **3-edge-connected** (`EC3`: every nonempty proper vertex
set is left by at least three edges). Let `T = abc` be a triangle with outer neighbours `a', b', c'`.

* If two outer neighbours coincide, `G = K₄` (`k4_of_eq`): the four vertices are left by at most two
  edges, so by `EC3` they are all of `G`; then `h(K₄, e) ≤ 2 = F(4)` (`EppsteinSmallM`).
* Otherwise `TriHyp` holds, `G/T` is a cubic multigraph with `N(G/T) + 2 ≤ N(G)`
  (`EppsteinDegree`), and the pinned table of `EppsteinTriangle` gives `h(G, e) = h(G/T, e*)` for
  every edge `e` (`step3`).
-/

set_option linter.unusedSectionVars false

namespace Eppstein

open Finset

variable {V : Type*} [DecidableEq V] {w : Sym2 V → ℕ} {S : Finset V}

/-- **3-edge-connectivity**: every nonempty proper subset of `S` is left by at least 3 edges. -/
def EC3 (w : Sym2 V → ℕ) (S : Finset V) : Prop :=
  ∀ K ⊆ S, ∀ a ∈ K, ∀ b ∈ S, b ∉ K → 3 ≤ (cross K (edges w S)).card

/-- In a 3-edge-connected graph, a vertex set left by at most two edges is everything. -/
theorem EC3.mem (hec : EC3 w S) {K : Finset V} (hK : K ⊆ S) {a : V} (ha : a ∈ K)
    (h : (cross K (edges w S)).card ≤ 2) {b : V} (hb : b ∈ S) : b ∈ K := by
  by_contra hbK
  have := hec K hK a ha b hb hbK
  omega

theorem card_le_two_of_subset {L : Finset (Sym2 V)} {f g : Sym2 V} (h : L ⊆ {f, g}) :
    L.card ≤ 2 := (card_le_card h).trans card_le_two

/-- Neighbour sets of a simple cubic multigraph from three distinct neighbours. -/
theorem nbrs3 (hG : IsCubicMG w S) (hs : IsSimpleMG w S) {v p q r : V} (hv : v ∈ S)
    (hp : p ∈ nbrs w S v) (hq : q ∈ nbrs w S v) (hr : r ∈ nbrs w S v) (hpq : p ≠ q) (hpr : p ≠ r)
    (hqr : q ≠ r) : nbrs w S v = {p, q, r} :=
  nbrs_eq_of_three (card_nbrs_of_simple hG hs hv) hp hq hr hpq hpr hqr

theorem F_le_of_le {N : ℕ} {m k : ℕ} (hk : F k = m) (hN : k ≤ N) : m ≤ F N := hk ▸ F_mono hN

/-- **Two equal outer neighbours give `K₄`.** -/
theorem k4_of_eq (hG : IsCubicMG w S) (hs : IsSimpleMG w S) (hec : EC3 w S) {a b c d c' : V}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hnd : [a, b, c, d].Nodup)
    (na : nbrs w S a = {b, c, d}) (nb : nbrs w S b = {a, c, d}) (nc : nbrs w S c = {a, b, c'})
    (hc'a : c' ≠ a) (hc'b : c' ≠ b) (e : Sym2 V) : hcW w S e ≤ 2 := by
  have hnd' := hnd
  nodup_split hnd'
  obtain ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd⟩ := hnd'
  have hda : a ∈ nbrs w S d := mem_nbrs_symm ha (by rw [na]; simp)
  have hdb : b ∈ nbrs w S d := mem_nbrs_symm hb (by rw [nb]; simp)
  have hdS : d ∈ S := mem_S_of_nbrs (by rw [na]; simp : d ∈ nbrs w S a)
  obtain ⟨z, hz, hza, hzb, nd⟩ := exists_third (card_nbrs_of_simple hG hs hdS) hda hdb hab
  have hzd : z ≠ d := ne_of_nbrs hz
  have hc' : c' ∈ nbrs w S c := by rw [nc]; simp
  have hc'c : c' ≠ c := ne_of_nbrs hc'
  have hK : ({a, b, c, d} : Finset V) ⊆ S := by
    intro t ht; simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> assumption
  have hcr : (cross {a, b, c, d} (edges w S)).card ≤ 2 := by
    refine card_le_two_of_subset (f := s(c, c')) (g := s(d, z)) (cross_subset_of ?_)
    intro x hx y hy hyK
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · rw [na] at hy; simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> simp at hyK
    · rw [nb] at hy; simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> simp at hyK
    · rw [nc] at hy; simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · simp at hyK
      · simp at hyK
      · simp
    · rw [nd] at hy; simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · simp at hyK
      · simp at hyK
      · simp
  have hc'K := hec.mem hK (mem_insert_self a _) hcr (mem_S_of_nbrs hc')
  have hzK := hec.mem hK (mem_insert_self a _) hcr (mem_S_of_nbrs hz)
  simp only [mem_insert, mem_singleton] at hc'K hzK
  have hc'd : c' = d := by tauto
  have hzc : z = c := by tauto
  rw [hc'd] at nc
  rw [hzc] at nd
  exact hcW_le_K4 hs ha hb hc hdS hnd na nb nc nd e

/-- **Step 3 (triangles)**: in a simple, 3-edge-connected cubic multigraph with a triangle,
`h(G, e) ≤ F(N)`. -/
theorem step3 {V : Type} [DecidableEq V] {w : Sym2 V → ℕ} {S : Finset V} (hG : IsCubicMG w S)
    (hs : IsSimpleMG w S) (hec : EC3 w S) (IH : MIH V S.card) {a b c : V}
    (hab : s(a, b) ∈ edges w S) (hbc : s(b, c) ∈ edges w S) (hac : s(a, c) ∈ edges w S)
    {e : Sym2 V} (he : e ∈ edges w S) : hcW w S e ≤ F (bigN w S) := by
  obtain ⟨ha, hb, -, hab'⟩ := mk_mem_edges.1 hab
  obtain ⟨-, hc, -, hbc'⟩ := mk_mem_edges.1 hbc
  obtain ⟨-, -, -, hac'⟩ := mk_mem_edges.1 hac
  have nab := nbrs_of_edge hab
  have nac := nbrs_of_edge hac
  have nba := nbrs_of_edge (by rw [Sym2.eq_swap]; exact hab : s(b, a) ∈ edges w S)
  have nbc := nbrs_of_edge hbc
  have nca := nbrs_of_edge (by rw [Sym2.eq_swap]; exact hac : s(c, a) ∈ edges w S)
  have ncb := nbrs_of_edge (by rw [Sym2.eq_swap]; exact hbc : s(c, b) ∈ edges w S)
  obtain ⟨a₁, ha₁, ha₁b, ha₁c, na⟩ := exists_third (card_nbrs_of_simple hG hs ha) nab nac hbc'
  obtain ⟨b₁, hb₁, hb₁a, hb₁c, nb⟩ := exists_third (card_nbrs_of_simple hG hs hb) nba nbc hac'
  obtain ⟨c₁, hc₁, hc₁a, hc₁b, nc⟩ := exists_third (card_nbrs_of_simple hG hs hc) nca ncb hab'
  have ha₁a := ne_of_nbrs ha₁
  have hb₁b := ne_of_nbrs hb₁
  have hc₁c := ne_of_nbrs hc₁
  have hNF : 2 ≤ F (bigN w S) := by
    refine F_le_of_le (k := 4) rfl ?_
    have := card_le_of_nodup (l := [a, b, c, a₁]) (by nodup_tac) (by
      intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      exacts [ha, hb, hc, mem_S_of_nbrs ha₁])
    unfold bigN; simp at this; omega
  -- two equal outer neighbours: `K₄`
  by_cases h1 : a₁ = b₁
  · subst h1
    exact (k4_of_eq hG hs hec ha hb hc (by nodup_tac) na nb nc hc₁a hc₁b e).trans hNF
  by_cases h2 : b₁ = c₁
  · subst h2
    refine (k4_of_eq hG hs hec hb hc ha (d := b₁) (c' := a₁) (by nodup_tac) ?_ ?_ ?_ ha₁b ha₁c
      e).trans hNF
    · first | exact nb | (rw [nb]; ext t; simp only [mem_insert, mem_singleton]; tauto)
    · first | exact nc | (rw [nc]; ext t; simp only [mem_insert, mem_singleton]; tauto)
    · exact na
  by_cases h3 : a₁ = c₁
  · subst h3
    refine (k4_of_eq hG hs hec ha hc hb (d := a₁) (c' := b₁) (by nodup_tac) ?_ ?_ ?_ hb₁a hb₁c
      e).trans hNF
    · first | exact na | (rw [na]; ext t; simp only [mem_insert, mem_singleton]; tauto)
    · exact nc
    · exact nb
  -- distinct outer neighbours: contract the triangle
  have H : TriHyp w S a b c a₁ b₁ c₁ :=
    ⟨ha, hb, hc, mem_S_of_nbrs ha₁, mem_S_of_nbrs hb₁, mem_S_of_nbrs hc₁, by nodup_tac,
      na, by rw [nb], by rw [nc], hs _ hab, hs _ hbc, hs _ hac,
      w_eq_one_of_nbrs hs ha ha₁, w_eq_one_of_nbrs hs hb hb₁, w_eq_one_of_nbrs hs hc hc₁⟩
  have hcub := H.triW_cubic hG
  have hN := H.bigN_le
  have hlt := card_erase₂_lt (S := S) (y := c) H.hb
  have hT : ∀ t, (t = a₁ ∨ t = b₁ ∨ t = c₁) →
      hcW (triW w a b₁ c₁) ((S.erase b).erase c) s(a, t) ≤ F (bigN w S) := by
    intro t ht
    have hw : triW w a b₁ c₁ s(a, t) = 1 := by
      rcases ht with rfl | rfl | rfl
      exacts [H.triW_aa₁, H.triW_ab₁, H.triW_ac₁]
    have htS : t ∈ (S.erase b).erase c := by
      rcases ht with rfl | rfl | rfl
      · exact H.mem_S' H.ha₁ ha₁b ha₁c
      · exact H.mem_S' H.hb₁ hb₁b hb₁c
      · exact H.mem_S' H.hc₁ hc₁b hc₁c
    have hat : a ≠ t := by
      rcases ht with rfl | rfl | rfl
      exacts [Ne.symm ha₁a, Ne.symm hb₁a, Ne.symm hc₁a]
    have hE : s(a, t) ∈ edges (triW w a b₁ c₁) ((S.erase b).erase c) :=
      mk_mem_edges.2 ⟨H.mem_S' ha hab' hac', htS, by rw [hw]; norm_num, hat⟩
    exact (IH _ _ _ hcub hE hlt).trans (F_mono (by omega))
  by_cases hon : a ∈ e ∨ b ∈ e ∨ c ∈ e
  · rcases hon with h | h | h
    · obtain ⟨t, ht, he'⟩ := edge_at he h
      rw [na] at ht; simp only [mem_insert, mem_singleton] at ht
      rcases ht with h' | h' | h' <;> rw [he', h']
      · rw [H.hcW_ab]; exact hT c₁ (Or.inr (Or.inr rfl))
      · rw [H.hcW_ac]; exact hT b₁ (Or.inr (Or.inl rfl))
      · rw [H.hcW_aa₁]; exact hT a₁ (Or.inl rfl)
    · obtain ⟨t, ht, he'⟩ := edge_at he h
      rw [nb] at ht; simp only [mem_insert, mem_singleton] at ht
      rcases ht with h' | h' | h' <;> rw [he', h']
      · rw [Sym2.eq_swap, H.hcW_ab]; exact hT c₁ (Or.inr (Or.inr rfl))
      · rw [H.hcW_bc]; exact hT a₁ (Or.inl rfl)
      · rw [H.hcW_bb₁]; exact hT b₁ (Or.inr (Or.inl rfl))
    · obtain ⟨t, ht, he'⟩ := edge_at he h
      rw [nc] at ht; simp only [mem_insert, mem_singleton] at ht
      rcases ht with h' | h' | h' <;> rw [he', h']
      · rw [Sym2.eq_swap, H.hcW_ac]; exact hT b₁ (Or.inr (Or.inl rfl))
      · rw [Sym2.eq_swap, H.hcW_bc]; exact hT a₁ (Or.inl rfl)
      · rw [H.hcW_cc₁]; exact hT c₁ (Or.inr (Or.inr rfl))
  · push_neg at hon
    exact (H.mreduce_of_cubic H hG he hon.1 hon.2.1 hon.2.2).le IH

end Eppstein
