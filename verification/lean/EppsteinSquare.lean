import EppsteinStep4

/-!
# Step 5 of Theorem M: a 4-cycle avoiding `e` — ports, 5a, 5b (Milestone 3)

`G` is a simple, cubic, 3-edge-connected, triangle-free multigraph (`TriFree`), and `Q = abcd` is a
4-cycle with `e ∉ E(Q)`.

* **Ports** (`sqPorts_of`, `SqPorts`): `Q` is induced; its legs `aa', bb', cc', dd'` end at ports
  outside `Q`, and consecutive ports are distinct (both by triangle-freeness). `SqPorts.rotate`
  turns the square.
* **Bookkeeping of the square reductions** (`sq_cubic`, `bigN_sq_le`): deleting `Q` and adding two
  edges among the ports gives a cubic multigraph whose digons are among the added edges that were
  already edges.
* **5a** (`step5a`): `a' = c'` and `b' = d'` give `K₃,₃` (the six vertices are left by at most two
  edges, so by `EC3` they are all of `G`).
* **5b** (`step5b`): `a' = c' = z`, `b' ≠ d'`. The third neighbour `z₂` of `z` is not `b'`, `d'`
  (else a 2-edge-cut), so `Sq5bHyp` holds; `G' = G - Q + zb' + zd'` is simple cubic on `n - 4`
  vertices and Lemma 5b's table gives `h(G, e) ≤ 2·F(n - 4) ≤ F(n)`.
-/

set_option linter.unusedSectionVars false

namespace Eppstein

open Finset

variable {V : Type*} [DecidableEq V] {w : Sym2 V → ℕ} {S : Finset V}

/-- `(w, S)` has no triangle. -/
def TriFree (w : Sym2 V → ℕ) (S : Finset V) : Prop :=
  ∀ a b c : V, s(a, b) ∈ edges w S → s(b, c) ∈ edges w S → s(c, a) ∉ edges w S

/-- The ports of a 4-cycle `abcd`. -/
structure SqPorts (w : Sym2 V → ℕ) (S : Finset V) (a b c d a₁ b₁ c₁ d₁ : V) : Prop where
  ha : a ∈ S
  hb : b ∈ S
  hc : c ∈ S
  hd : d ∈ S
  na : nbrs w S a = {b, d, a₁}
  nb : nbrs w S b = {a, c, b₁}
  nc : nbrs w S c = {b, d, c₁}
  ndd : nbrs w S d = {a, c, d₁}
  nd4 : [a, b, c, d].Nodup
  pa : a₁ ≠ a ∧ a₁ ≠ b ∧ a₁ ≠ c ∧ a₁ ≠ d
  pb : b₁ ≠ a ∧ b₁ ≠ b ∧ b₁ ≠ c ∧ b₁ ≠ d
  pc : c₁ ≠ a ∧ c₁ ≠ b ∧ c₁ ≠ c ∧ c₁ ≠ d
  pd : d₁ ≠ a ∧ d₁ ≠ b ∧ d₁ ≠ c ∧ d₁ ≠ d
  hab : a₁ ≠ b₁
  hbc : b₁ ≠ c₁
  hcd : c₁ ≠ d₁
  hda : d₁ ≠ a₁

theorem edge_swap {x y : V} (h : s(x, y) ∈ edges w S) : s(y, x) ∈ edges w S := by
  rw [Sym2.eq_swap]; exact h

/-- **The ports of a 4-cycle** in a simple, cubic, triangle-free multigraph. -/
theorem sqPorts_of (hG : IsCubicMG w S) (hs : IsSimpleMG w S) (hT : TriFree w S) {a b c d : V}
    (hac : a ≠ c) (hbd : b ≠ d) (eab : s(a, b) ∈ edges w S) (ebc : s(b, c) ∈ edges w S)
    (ecd : s(c, d) ∈ edges w S) (eda : s(d, a) ∈ edges w S) :
    ∃ a₁ b₁ c₁ d₁, SqPorts w S a b c d a₁ b₁ c₁ d₁ := by
  obtain ⟨ha, hb, -, hab⟩ := mk_mem_edges.1 eab
  obtain ⟨-, hc, -, hbc⟩ := mk_mem_edges.1 ebc
  obtain ⟨-, hd, -, hcd⟩ := mk_mem_edges.1 ecd
  obtain ⟨-, -, -, hda⟩ := mk_mem_edges.1 eda
  obtain ⟨a₁, ha₁, ha₁b, ha₁d, na⟩ := exists_third (card_nbrs_of_simple hG hs ha)
    (nbrs_of_edge eab) (nbrs_of_edge (edge_swap eda)) hbd
  obtain ⟨b₁, hb₁, hb₁a, hb₁c, nb⟩ := exists_third (card_nbrs_of_simple hG hs hb)
    (nbrs_of_edge (edge_swap eab)) (nbrs_of_edge ebc) hac
  obtain ⟨c₁, hc₁, hc₁b, hc₁d, nc⟩ := exists_third (card_nbrs_of_simple hG hs hc)
    (nbrs_of_edge (edge_swap ebc)) (nbrs_of_edge ecd) hbd
  obtain ⟨d₁, hd₁, hd₁a, hd₁c, nd⟩ := exists_third (card_nbrs_of_simple hG hs hd)
    (nbrs_of_edge eda) (nbrs_of_edge (edge_swap ecd)) hac
  have e₁ := mem_edges_of_nbrs ha ha₁
  have e₂ := mem_edges_of_nbrs hb hb₁
  have e₃ := mem_edges_of_nbrs hc hc₁
  have e₄ := mem_edges_of_nbrs hd hd₁
  refine ⟨a₁, b₁, c₁, d₁, ⟨ha, hb, hc, hd, na, nb, nc, nd, by nodup_tac,
    ⟨ne_of_nbrs ha₁, ha₁b, ?_, ha₁d⟩, ⟨hb₁a, ne_of_nbrs hb₁, hb₁c, ?_⟩,
    ⟨?_, hc₁b, ne_of_nbrs hc₁, hc₁d⟩, ⟨hd₁a, ?_, hd₁c, ne_of_nbrs hd₁⟩, ?_, ?_, ?_, ?_⟩⟩
  · rintro rfl; exact hT a b a₁ eab ebc (edge_swap e₁)
  · rintro rfl; exact hT b c b₁ ebc ecd (edge_swap e₂)
  · rintro rfl; exact hT c d c₁ ecd eda (edge_swap e₃)
  · rintro rfl; exact hT d a d₁ eda eab (edge_swap e₄)
  · rintro rfl; exact hT a b a₁ eab (mem_edges_of_nbrs hb hb₁) (edge_swap e₁)
  · rintro rfl; exact hT b c b₁ ebc (mem_edges_of_nbrs hc hc₁) (edge_swap e₂)
  · rintro rfl; exact hT c d c₁ ecd (mem_edges_of_nbrs hd hd₁) (edge_swap e₃)
  · rintro rfl; exact hT d a d₁ eda (mem_edges_of_nbrs ha ha₁) (edge_swap e₄)

theorem nbrs_swap12 {v p q r : V} (h : nbrs w S v = {p, q, r}) : nbrs w S v = {q, p, r} := by
  rw [h, insert_comm]

theorem nbrs_rot {v p q r : V} (h : nbrs w S v = {p, q, r}) : nbrs w S v = {q, r, p} := by
  rw [h]; ext t; simp only [mem_insert, mem_singleton]; tauto

namespace SqPorts

variable {a b c d a₁ b₁ c₁ d₁ : V} (P : SqPorts w S a b c d a₁ b₁ c₁ d₁)
include P

theorem dist4 : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  have h := P.nd4
  nodup_split h
  tauto

/-- **Rotating the square** `abcd ↦ bcda`. -/
theorem rotate : SqPorts w S b c d a b₁ c₁ d₁ a₁ := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := P.dist4
  exact ⟨P.hb, P.hc, P.hd, P.ha, nbrs_swap12 P.nb, P.nc, nbrs_swap12 P.ndd, P.na, by nodup_tac,
    ⟨P.pb.2.1, P.pb.2.2.1, P.pb.2.2.2, P.pb.1⟩, ⟨P.pc.2.1, P.pc.2.2.1, P.pc.2.2.2, P.pc.1⟩,
    ⟨P.pd.2.1, P.pd.2.2.1, P.pd.2.2.2, P.pd.1⟩, ⟨P.pa.2.1, P.pa.2.2.1, P.pa.2.2.2, P.pa.1⟩,
    P.hbc, P.hcd, P.hda, P.hab⟩

theorem ha₁ : a₁ ∈ S := mem_S_of_nbrs (by rw [P.na]; simp : a₁ ∈ nbrs w S a)
theorem hb₁ : b₁ ∈ S := mem_S_of_nbrs (by rw [P.nb]; simp : b₁ ∈ nbrs w S b)
theorem hc₁ : c₁ ∈ S := mem_S_of_nbrs (by rw [P.nc]; simp : c₁ ∈ nbrs w S c)
theorem hd₁ : d₁ ∈ S := mem_S_of_nbrs (by rw [P.ndd]; simp : d₁ ∈ nbrs w S d)

theorem a_a₁ : a ∈ nbrs w S a₁ := mem_nbrs_symm P.ha (by rw [P.na]; simp)
theorem b_b₁ : b ∈ nbrs w S b₁ := mem_nbrs_symm P.hb (by rw [P.nb]; simp)
theorem c_c₁ : c ∈ nbrs w S c₁ := mem_nbrs_symm P.hc (by rw [P.nc]; simp)
theorem d_d₁ : d ∈ nbrs w S d₁ := mem_nbrs_symm P.hd (by rw [P.ndd]; simp)

theorem mem_sqS' {t : V} (ht : t ∈ S) (h1 : t ≠ a) (h2 : t ≠ b) (h3 : t ≠ c) (h4 : t ≠ d) :
    t ∈ sqS S a b c d := mem_sqS.2 ⟨ht, h1, h2, h3, h4⟩

theorem a₁S' : a₁ ∈ sqS S a b c d := P.mem_sqS' P.ha₁ P.pa.1 P.pa.2.1 P.pa.2.2.1 P.pa.2.2.2
theorem b₁S' : b₁ ∈ sqS S a b c d := P.mem_sqS' P.hb₁ P.pb.1 P.pb.2.1 P.pb.2.2.1 P.pb.2.2.2
theorem c₁S' : c₁ ∈ sqS S a b c d := P.mem_sqS' P.hc₁ P.pc.1 P.pc.2.1 P.pc.2.2.1 P.pc.2.2.2
theorem d₁S' : d₁ ∈ sqS S a b c d := P.mem_sqS' P.hd₁ P.pd.1 P.pd.2.1 P.pd.2.2.1 P.pd.2.2.2

/-- The weight between an outside vertex and `a`. -/
theorem w_ta (hs : IsSimpleMG w S) {t : V} (ht : t ∈ sqS S a b c d) :
    w s(t, a) = if t = a₁ then 1 else 0 := by
  obtain ⟨htS, hta, htb, htc, htd⟩ := mem_sqS.1 ht
  split_ifs with h
  · subst h; rw [Sym2.eq_swap]; exact w_eq_one_of_nbrs hs P.ha (by rw [P.na]; simp)
  · exact w_eq_zero_of_not_nbr htS hta (by rw [P.na]; simp [htb, htd, h])

theorem w_tb (hs : IsSimpleMG w S) {t : V} (ht : t ∈ sqS S a b c d) :
    w s(t, b) = if t = b₁ then 1 else 0 := by
  obtain ⟨htS, hta, htb, htc, htd⟩ := mem_sqS.1 ht
  split_ifs with h
  · subst h; rw [Sym2.eq_swap]; exact w_eq_one_of_nbrs hs P.hb (by rw [P.nb]; simp)
  · exact w_eq_zero_of_not_nbr htS htb (by rw [P.nb]; simp [hta, htc, h])

theorem w_tc (hs : IsSimpleMG w S) {t : V} (ht : t ∈ sqS S a b c d) :
    w s(t, c) = if t = c₁ then 1 else 0 := by
  obtain ⟨htS, hta, htb, htc, htd⟩ := mem_sqS.1 ht
  split_ifs with h
  · subst h; rw [Sym2.eq_swap]; exact w_eq_one_of_nbrs hs P.hc (by rw [P.nc]; simp)
  · exact w_eq_zero_of_not_nbr htS htc (by rw [P.nc]; simp [htb, htd, h])

theorem w_td (hs : IsSimpleMG w S) {t : V} (ht : t ∈ sqS S a b c d) :
    w s(t, d) = if t = d₁ then 1 else 0 := by
  obtain ⟨htS, hta, htb, htc, htd⟩ := mem_sqS.1 ht
  split_ifs with h
  · subst h; rw [Sym2.eq_swap]; exact w_eq_one_of_nbrs hs P.hd (by rw [P.ndd]; simp)
  · exact w_eq_zero_of_not_nbr htS htd (by rw [P.ndd]; simp [hta, htc, h])

theorem card_sqS : (sqS S a b c d).card + 4 = S.card := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := P.dist4
  have hsub : ({a, b, c, d} : Finset V) ⊆ S := by
    intro z hz; simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    exacts [P.ha, P.hb, P.hc, P.hd]
  have hc4 : ({a, b, c, d} : Finset V).card = 4 := by
    rw [card_insert_of_not_mem (by simp [hab, hac, had]), card_insert_of_not_mem (by simp [hbc, hbd]),
      card_pair hcd]
  have hU : sqS S a b c d ∪ {a, b, c, d} = S := by
    ext t; simp only [mem_union, mem_sqS, mem_insert, mem_singleton]
    constructor
    · rintro (⟨h, -⟩ | rfl | rfl | rfl | rfl)
      exacts [h, P.ha, P.hb, P.hc, P.hd]
    · intro ht
      by_cases h1 : t = a; · exact Or.inr (Or.inl h1)
      by_cases h2 : t = b; · exact Or.inr (Or.inr (Or.inl h2))
      by_cases h3 : t = c; · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
      by_cases h4 : t = d; · exact Or.inr (Or.inr (Or.inr (Or.inr h4)))
      exact Or.inl ⟨ht, h1, h2, h3, h4⟩
  have hD : Disjoint (sqS S a b c d) {a, b, c, d} := by
    rw [disjoint_left]
    intro t ht ht'
    obtain ⟨-, h1, h2, h3, h4⟩ := mem_sqS.1 ht
    simp only [mem_insert, mem_singleton] at ht'
    rcases ht' with rfl | rfl | rfl | rfl
    exacts [h1 rfl, h2 rfl, h3 rfl, h4 rfl]
  have := congrArg Finset.card hU
  rw [card_union_of_disjoint hD, hc4] at this
  exact this

theorem card_lt : (sqS S a b c d).card < S.card := by have := P.card_sqS; omega

/-- **Deleting `Q` and adding two edges among the ports gives a cubic multigraph**, when every
outside vertex gains exactly as many new edges as it had into `Q`. -/
theorem sq_cubic (hG : IsCubicMG w S) (hs : IsSimpleMG w S) {x₁ y₁ x₂ y₂ : V}
    (hx₁ : x₁ ∈ sqS S a b c d) (hy₁ : y₁ ∈ sqS S a b c d) (hx₂ : x₂ ∈ sqS S a b c d)
    (hy₂ : y₂ ∈ sqS S a b c d) (h11 : x₁ ≠ y₁) (h22 : x₂ ≠ y₂) (hne : s(x₁, y₁) ≠ s(x₂, y₂))
    (hdeg : ∀ t ∈ sqS S a b c d,
      (if t = a₁ then 1 else 0) + (if t = b₁ then 1 else 0) + (if t = c₁ then 1 else 0) +
        (if t = d₁ then 1 else 0) = (if t = x₁ then 1 else 0) + (if t = y₁ then 1 else 0) +
          (if t = x₂ then 1 else 0) + (if t = y₂ then 1 else 0)) :
    IsCubicMG (addEdge (addEdge w x₁ y₁) x₂ y₂) (sqS S a b c d) := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := P.dist4
  refine ⟨fun t ht => ?_, fun p hp => ?_⟩
  · obtain ⟨htS, hta, htb, htc, htd⟩ := mem_sqS.1 ht
    have e1 := deg_erase (w := w) (S := ((S.erase a).erase b).erase c)
      (mem_erase.2 ⟨Ne.symm hcd, mem_erase.2 ⟨Ne.symm hbd, mem_erase.2 ⟨Ne.symm had, P.hd⟩⟩⟩)
      (Ne.symm htd)
    have e2 := deg_erase (w := w) (S := (S.erase a).erase b)
      (mem_erase.2 ⟨Ne.symm hbc, mem_erase.2 ⟨Ne.symm hac, P.hc⟩⟩) (Ne.symm htc)
    have e3 := deg_erase (w := w) (S := S.erase a) (mem_erase.2 ⟨Ne.symm hab, P.hb⟩) (Ne.symm htb)
    have e4 := deg_erase (w := w) (S := S) P.ha (Ne.symm hta)
    have h3 := hG.1 t htS
    have hd := hdeg t ht
    rw [P.w_ta hs ht] at e4
    rw [P.w_tb hs ht] at e3
    rw [P.w_tc hs ht] at e2
    rw [P.w_td hs ht] at e1
    rw [deg_addEdge h22 hx₂ hy₂, deg_addEdge h11 hx₁ hy₁, sqS]
    omega
  · have hp' := mem_edges.1 hp
    have hpS : p ∈ S.sym2 := Finset.mem_sym2_iff.2 fun z hz =>
      (mem_sqS.1 ((Finset.mem_sym2_iff.1 hp'.1) z hz)).1
    have hw1 : ∀ q, q ∈ S.sym2 → ¬ q.IsDiag → w q ≤ 1 := by
      intro q hq hqd
      by_cases h0 : w q = 0
      · omega
      · exact (hs q (mem_edges.2 ⟨hq, h0, hqd⟩)).le
    by_cases e2 : p = s(x₂, y₂)
    · rw [e2, addEdge_self, addEdge_ne (Ne.symm hne)]
      have := hw1 _ (e2 ▸ hpS) (e2 ▸ hp'.2.2); omega
    · rw [addEdge_ne e2] at hp' ⊢
      by_cases e1 : p = s(x₁, y₁)
      · rw [e1, addEdge_self]; have := hw1 _ (e1 ▸ hpS) (e1 ▸ hp'.2.2); omega
      · rw [addEdge_ne e1]; have := hw1 p hpS hp'.2.2; omega

end SqPorts

/-- **The digons of a square reduction** are added edges that were already edges. -/
theorem digons_sq (hs : IsSimpleMG w S) {T : Finset V} (hT : T ⊆ S) {x₁ y₁ x₂ y₂ : V}
    (hne : s(x₁, y₁) ≠ s(x₂, y₂)) {p : Sym2 V}
    (hp : p ∈ digons (addEdge (addEdge w x₁ y₁) x₂ y₂) T) :
    (p = s(x₁, y₁) ∧ w p = 1) ∨ (p = s(x₂, y₂) ∧ w p = 1) := by
  obtain ⟨hpE, hp2⟩ := mem_filter.1 hp
  have hp' := mem_edges.1 hpE
  have hpS : p ∈ S.sym2 := Finset.mem_sym2_iff.2 fun z hz => hT ((Finset.mem_sym2_iff.1 hp'.1) z hz)
  by_cases e2 : p = s(x₂, y₂)
  · subst e2
    rw [addEdge_self, addEdge_ne (Ne.symm hne)] at hp2
    exact Or.inr ⟨rfl, by omega⟩
  · rw [addEdge_ne e2] at hp2 hp'
    by_cases e1 : p = s(x₁, y₁)
    · subst e1
      rw [addEdge_self] at hp2
      exact Or.inl ⟨rfl, by omega⟩
    · rw [addEdge_ne e1] at hp2 hp'
      have := hs p (mem_edges.2 ⟨hpS, hp'.2.1, hp'.2.2⟩)
      omega

theorem bigN_sq_le (hs : IsSimpleMG w S) {T : Finset V} (hT : T ⊆ S) {x₁ y₁ x₂ y₂ : V}
    (hne : s(x₁, y₁) ≠ s(x₂, y₂)) :
    bigN (addEdge (addEdge w x₁ y₁) x₂ y₂) T ≤
      T.card + (if w s(x₁, y₁) = 1 then 1 else 0) + (if w s(x₂, y₂) = 1 then 1 else 0) := by
  classical
  have hsub : digons (addEdge (addEdge w x₁ y₁) x₂ y₂) T ⊆
      ((if w s(x₁, y₁) = 1 then {s(x₁, y₁)} else ∅) ∪
        (if w s(x₂, y₂) = 1 then {s(x₂, y₂)} else ∅) : Finset (Sym2 V)) := by
    intro p hp
    rcases digons_sq hs hT hne hp with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact mem_union_left _ (by rw [if_pos h]; exact mem_singleton_self _)
    · exact mem_union_right _ (by rw [if_pos h]; exact mem_singleton_self _)
  have hU : ((if w s(x₁, y₁) = 1 then {s(x₁, y₁)} else ∅) ∪
      (if w s(x₂, y₂) = 1 then {s(x₂, y₂)} else ∅) : Finset (Sym2 V)).card ≤
      (if w s(x₁, y₁) = 1 then 1 else 0) + (if w s(x₂, y₂) = 1 then 1 else 0) := by
    refine (card_union_le _ _).trans ?_
    split_ifs <;> simp
  have h1 := (card_le_card hsub).trans hU
  unfold bigN
  omega

/-! ### 5a: `K₃,₃` -/

/-- **Step 5a**: `a' = c' = z`, `b' = d' = z'`; then `G = K₃,₃` and `h(G, e) ≤ 4 ≤ F(N)`. -/
theorem step5a (hG : IsCubicMG w S) (hs : IsSimpleMG w S) (hec : EC3 w S) {a b c d z z' : V}
    (P : SqPorts w S a b c d z z' z z') (e : Sym2 V) : hcW w S e ≤ F (bigN w S) := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := P.dist4
  have hz := P.ha₁
  have hz' := P.hb₁
  have hzz' := P.hab
  obtain ⟨z₃, hz₃, hz₃a, hz₃c, nz⟩ := exists_third (card_nbrs_of_simple hG hs hz) P.a_a₁ P.c_c₁ hac
  obtain ⟨z₄, hz₄, hz₄b, hz₄d, nz'⟩ := exists_third (card_nbrs_of_simple hG hs hz') P.b_b₁ P.d_d₁ hbd
  have hK : ({a, b, c, d, z, z'} : Finset V) ⊆ S := by
    intro t ht; simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [P.ha, P.hb, P.hc, P.hd, hz, hz']
  have hcr : (cross {a, b, c, d, z, z'} (edges w S)).card ≤ 2 := by
    refine card_le_two_of_subset (f := s(z, z₃)) (g := s(z', z₄)) (cross_subset_of ?_)
    intro x hx y hy hyK
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [P.na] at hy; simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> simp at hyK
    · rw [P.nb] at hy; simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> simp at hyK
    · rw [P.nc] at hy; simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> simp at hyK
    · rw [P.ndd] at hy; simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> simp at hyK
    · rw [nz] at hy; simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · simp at hyK
      · simp at hyK
      · simp
    · rw [nz'] at hy; simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · simp at hyK
      · simp at hyK
      · simp
  have h3K := hec.mem hK (mem_insert_self a _) hcr (mem_S_of_nbrs hz₃)
  have h4K := hec.mem hK (mem_insert_self a _) hcr (mem_S_of_nbrs hz₄)
  simp only [mem_insert, mem_singleton] at h3K h4K
  have hz₃z := ne_of_nbrs hz₃
  have hz₄z' := ne_of_nbrs hz₄
  have hz₃b : z₃ ≠ b := by
    rintro rfl
    have : z ∈ nbrs w S z₃ := mem_nbrs_symm P.ha₁ hz₃
    rw [P.nb] at this; simp only [mem_insert, mem_singleton] at this
    rcases this with h | h | h
    exacts [P.pa.1 h, P.pa.2.2.1 h, hzz' h]
  have hz₃d : z₃ ≠ d := by
    rintro rfl
    have : z ∈ nbrs w S z₃ := mem_nbrs_symm P.ha₁ hz₃
    rw [P.ndd] at this; simp only [mem_insert, mem_singleton] at this
    rcases this with h | h | h
    exacts [P.pa.1 h, P.pa.2.2.1 h, hzz' h]
  have hz₄a : z₄ ≠ a := by
    rintro rfl
    have : z' ∈ nbrs w S z₄ := mem_nbrs_symm P.hb₁ hz₄
    rw [P.na] at this; simp only [mem_insert, mem_singleton] at this
    rcases this with h | h | h
    exacts [P.pb.2.1 h, P.pb.2.2.2 h, hzz' h.symm]
  have hz₄c : z₄ ≠ c := by
    rintro rfl
    have : z' ∈ nbrs w S z₄ := mem_nbrs_symm P.hb₁ hz₄
    rw [P.nc] at this; simp only [mem_insert, mem_singleton] at this
    rcases this with h | h | h
    exacts [P.pb.2.1 h, P.pb.2.2.2 h, hzz' h.symm]
  have e3 : z₃ = z' := by tauto
  have e4 : z₄ = z := by tauto
  rw [e3] at nz
  rw [e4] at nz'
  have h4 := hcW_le_K33 hs P.ha P.hb P.hc P.hd hz hz' (by
    have := P.pa; have := P.pb; nodup_tac) P.na P.nb P.nc P.ndd nz nz' e
  refine h4.trans (F_le_of_le (k := 6) rfl ?_)
  have := card_le_of_nodup (l := [a, b, c, d, z, z']) (by have := P.pa; have := P.pb; nodup_tac)
    (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
        exacts [P.ha, P.hb, P.hc, P.hd, hz, hz'])
  unfold bigN; simp at this; omega

end Eppstein
