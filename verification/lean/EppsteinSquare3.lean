import EppsteinSquare2

/-!
# Step 5 of Theorem M: two opposite sides covered, and the whole of Step 5 (Milestone 3)

Let `Q = abcd` have four distinct ports and both sides `ab` and `cd` covered (`a' ∼ b'`, `c' ∼ d'`),
so that `G₁ = G - Q + a'b' + c'd'` has two digons and `N(G₁) = n - 2`. Let `a''`, `b''` be the
third neighbours of `a'`, `b'` (`proof.md` Part B, 5c(ii)). The formal proof needs **no maximal
ladder**:

* all four sides covered: `G` is the cube (`hcW_le_cube`);
* `a' ∼ c'` and `b' ∼ d'`: `G` is the Wagner graph (`hcW_le_wagner`); here `G₁ = D₄`;
* `a'' ∼ b''` (`step5c_good`): in `G₁` the digon `a'b'` has adjacent outer neighbours, so Step 1
  gives the sharper bound `h(G₁, f) ≤ F(N(G₁) - 1) ≤ F(n - 3)` (`step1_adj`); with
  `N(G₂) ≤ n - 3` this gives `F(n)`;
* likewise at the other end (`c'' ∼ d''`), by rotating the square twice;
* otherwise (`step5c_end`) the end squares `a' b' b a` and `d' c' c d` are vertex-disjoint, one of
  them avoids `e`, and it has a single covered side (`ab`), so it falls under 5c(i).

`step5` puts 5a, 5b and 5c together for any 4-cycle avoiding `e`.
-/

set_option linter.unusedSectionVars false

namespace Eppstein

open Finset

variable {V : Type*} [DecidableEq V] {w : Sym2 V → ℕ} {S : Finset V}

theorem w01 (hs : IsSimpleMG w S) {x y : V} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
    w s(x, y) = 0 ∨ w s(x, y) = 1 := by
  by_cases h : w s(x, y) = 0
  · exact Or.inl h
  · exact Or.inr (hs _ (mk_mem_edges.2 ⟨hx, hy, h, hxy⟩))

theorem nbr_of_w {x y : V} (hy : y ∈ S) (hxy : x ≠ y) (h : w s(x, y) = 1) : y ∈ nbrs w S x :=
  mem_nbrs.2 ⟨Ne.symm hxy, hy, by omega⟩

theorem filter3 {p q r : V} {T : Finset V} (hp : p ∉ T) (hq : q ∈ T) (hr : r ∈ T) :
    ({p, q, r} : Finset V).filter (· ∈ T) = {q, r} := by
  ext t
  simp only [mem_filter, mem_insert, mem_singleton]
  constructor
  · rintro ⟨rfl | rfl | rfl, ht⟩
    · exact absurd ht hp
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨Or.inr (Or.inl rfl), hq⟩
    · exact ⟨Or.inr (Or.inr rfl), hr⟩

theorem OffQ.rotate {a b c d : V} {e : Sym2 V} (h : OffQ a b c d e) : OffQ b c d a e :=
  ⟨h.2.1, h.2.2.1, h.2.2.2, h.1⟩

namespace SqPorts

variable {a b c d a₁ b₁ c₁ d₁ : V} (P : SqPorts w S a b c d a₁ b₁ c₁ d₁)
include P

/-- A neighbour of the port `a'` other than `a` lies outside `Q`. -/
theorem port_nbr (hac₁ : a₁ ≠ c₁) {t : V} (ht : t ∈ nbrs w S a₁) (hta : t ≠ a) :
    t ∈ sqS S a b c d := by
  have htS := mem_S_of_nbrs ht
  have ha₁t : a₁ ∈ nbrs w S t := mem_nbrs_symm P.ha₁ ht
  refine P.mem_sqS' htS hta ?_ ?_ ?_
  · intro h; rw [h, P.nb] at ha₁t; simp only [mem_insert, mem_singleton] at ha₁t
    rcases ha₁t with h | h | h
    exacts [P.pa.1 h, P.pa.2.2.1 h, P.hab h]
  · intro h; rw [h, P.nc] at ha₁t; simp only [mem_insert, mem_singleton] at ha₁t
    rcases ha₁t with h | h | h
    exacts [P.pa.2.1 h, P.pa.2.2.2 h, hac₁ h]
  · intro h; rw [h, P.ndd] at ha₁t; simp only [mem_insert, mem_singleton] at ha₁t
    rcases ha₁t with h | h | h
    exacts [P.pa.1 h, P.pa.2.2.1 h, P.hda h.symm]

/-- The neighbours in `G₁` when both added edges were already edges. -/
theorem nbrs_sq1 (h1 : w s(a₁, b₁) ≠ 0) (h2 : w s(c₁, d₁) ≠ 0) (v : V) :
    nbrs (sq1W w a₁ b₁ c₁ d₁) (sqS S a b c d) v = (nbrs w S v).filter (· ∈ sqS S a b c d) := by
  have hT : sqS S a b c d ⊆ S := fun t ht => (mem_sqS.1 ht).1
  have h2' : addEdge w a₁ b₁ s(c₁, d₁) ≠ 0 := by unfold addEdge; split_ifs <;> omega
  rw [sq1W, nbrs_addEdge_sub hT h2', nbrs_addEdge_sub (subset_refl S) h1,
    filter_true_of_mem (fun t ht => mem_S_of_nbrs ht)]

theorem sq1W_ne {p : Sym2 V} (h1 : p ≠ s(a₁, b₁)) (h2 : p ≠ s(c₁, d₁)) :
    sq1W w a₁ b₁ c₁ d₁ p = w p := by
  rw [sq1W, addEdge_ne h2, addEdge_ne h1]

end SqPorts

/-- **5c(ii), `a'' ∼ b''`**: Step 1 in `G₁` at the digon `a'b'`. -/
theorem step5c_good {V : Type} [DecidableEq V] {w : Sym2 V → ℕ} {S : Finset V}
    (hG : IsCubicMG w S) (hs : IsSimpleMG w S) (hT : TriFree w S) (IH : MIH V S.card)
    {a b c d a₁ b₁ c₁ d₁ x y : V} (P : SqPorts w S a b c d a₁ b₁ c₁ d₁) (hac₁ : a₁ ≠ c₁)
    (hbd₁ : b₁ ≠ d₁) (hab₁ : w s(a₁, b₁) = 1) (hcd₁ : w s(c₁, d₁) = 1)
    (hnot4 : ¬(w s(b₁, c₁) = 1 ∧ w s(d₁, a₁) = 1)) (hnotW : ¬(w s(a₁, c₁) = 1 ∧ w s(b₁, d₁) = 1))
    (hx : x ∈ nbrs w S a₁) (hxa : x ≠ a) (hxb₁ : x ≠ b₁) (nx : nbrs w S a₁ = {a, b₁, x})
    (hy : y ∈ nbrs w S b₁) (hyb : y ≠ b) (hya₁ : y ≠ a₁) (ny : nbrs w S b₁ = {b, a₁, y})
    (hxy : w s(x, y) = 1) {e : Sym2 V} (he : e ∈ edges w S) (heQ : OffQ a b c d e) :
    hcW w S e ≤ F (bigN w S) := by
  have hxT := P.port_nbr hac₁ hx hxa
  have hyT : y ∈ sqS S a b c d := by
    have := P.rotate.port_nbr hbd₁ hy hyb
    rwa [sqS_rotate] at this
  have hxa₁ := ne_of_nbrs hx
  have hyb₁ := ne_of_nbrs hy
  have eab₁ : s(a₁, b₁) ∈ edges w S := mk_mem_edges.2 ⟨P.ha₁, P.hb₁, by omega, P.hab⟩
  have hxney : x ≠ y := by
    intro h
    rw [← h] at hy
    exact hT a₁ b₁ x eab₁ (mem_edges_of_nbrs P.hb₁ hy) (edge_swap (mem_edges_of_nbrs P.ha₁ hx))
  have hne1 : s(x, y) ≠ s(a₁, b₁) := fun e => by
    rcases Sym2.eq_iff.1 e with ⟨h, -⟩ | ⟨h, -⟩
    exacts [hxa₁ h, hxb₁ h]
  have hne2 : s(x, y) ≠ s(c₁, d₁) := by
    intro e
    rcases Sym2.eq_iff.1 e with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hnotW ⟨by rw [← h1]; exact w_eq_one_of_nbrs hs P.ha₁ hx,
        by rw [← h2]; exact w_eq_one_of_nbrs hs P.hb₁ hy⟩
    · exact hnot4 ⟨by rw [← h2]; exact w_eq_one_of_nbrs hs P.hb₁ hy,
        by rw [← h1, Sym2.eq_swap]; exact w_eq_one_of_nbrs hs P.ha₁ hx⟩
  have hc1 : s(a₁, b₁) ≠ s(c₁, d₁) := by have := P.hbc; have := P.hda; sym2_ne
  have hG₁ := sq1_cubic hG hs P hac₁ hbd₁
  have IH₁ : MIH V (sqS S a b c d).card := IH.mono P.card_lt.le
  have hn1 : w s(a₁, b₁) ≠ 0 := by omega
  have hn2 : w s(c₁, d₁) ≠ 0 := by omega
  have haT : a ∉ sqS S a b c d := fun h => (mem_sqS.1 h).2.1 rfl
  have hbT : b ∉ sqS S a b c d := fun h => (mem_sqS.1 h).2.2.1 rfl
  have nu : nbrs (sq1W w a₁ b₁ c₁ d₁) (sqS S a b c d) a₁ = {b₁, x} := by
    rw [P.nbrs_sq1 hn1 hn2, nx, filter3 haT P.b₁S' hxT]
  have nv : nbrs (sq1W w a₁ b₁ c₁ d₁) (sqS S a b c d) b₁ = {a₁, y} := by
    rw [P.nbrs_sq1 hn1 hn2, ny, filter3 hbT P.a₁S' hyT]
  have wuv : sq1W w a₁ b₁ c₁ d₁ s(a₁, b₁) = 2 := by
    rw [sq1W, addEdge_ne hc1, addEdge_self, hab₁]
  have wux : sq1W w a₁ b₁ c₁ d₁ s(a₁, x) = 1 := by
    have k2 : s(a₁, x) ≠ s(c₁, d₁) := by
      intro e
      rcases Sym2.eq_iff.1 e with ⟨h, -⟩ | ⟨h, -⟩
      · exact hac₁ h
      · exact P.hda h.symm
    rw [P.sq1W_ne (fun e => hxb₁ (Sym2.congr_right.1 e)) k2]
    exact w_eq_one_of_nbrs hs P.ha₁ hx
  have wvy : sq1W w a₁ b₁ c₁ d₁ s(b₁, y) = 1 := by
    have k1 : s(b₁, y) ≠ s(a₁, b₁) := by
      intro e
      rcases Sym2.eq_iff.1 e with ⟨h, -⟩ | ⟨-, h'⟩
      · exact P.hab h.symm
      · exact hya₁ h'
    have k2 : s(b₁, y) ≠ s(c₁, d₁) := by
      intro e
      rcases Sym2.eq_iff.1 e with ⟨h, -⟩ | ⟨h, -⟩
      · exact P.hbc h
      · exact hbd₁ h
    rw [P.sq1W_ne k1 k2]
    exact w_eq_one_of_nbrs hs P.hb₁ hy
  have wxy : sq1W w a₁ b₁ c₁ d₁ s(x, y) = 1 := by rw [P.sq1W_ne hne1 hne2, hxy]
  have h3 := P.card_sqS
  have hT' : sqS S a b c d ⊆ S := fun t ht => (mem_sqS.1 ht).1
  have hN1 : bigN (sq1W w a₁ b₁ c₁ d₁) (sqS S a b c d) ≤ (sqS S a b c d).card + 2 := by
    have hb := bigN_sq_le hs hT' (w := w) (x₁ := a₁) (y₁ := b₁) (x₂ := c₁) (y₂ := d₁) hc1
    have e1 : (if w s(a₁, b₁) = 1 then 1 else 0) ≤ 1 := by split_ifs <;> omega
    have e2 : (if w s(c₁, d₁) = 1 then 1 else 0) ≤ 1 := by split_ifs <;> omega
    show bigN (addEdge (addEdge w a₁ b₁) c₁ d₁) (sqS S a b c d) ≤ (sqS S a b c d).card + 2
    omega
  have hN2 : bigN (sq2W w a₁ b₁ c₁ d₁) (sqS S a b c d) ≤ S.card - 3 := by
    have hb := bigN_sq_le hs hT' (w := w) (x₁ := b₁) (y₁ := c₁) (x₂ := d₁) (y₂ := a₁)
      (by have := P.hda; have := P.hbc; have := P.hab; have := P.hcd; sym2_ne)
    have hle : (if w s(b₁, c₁) = 1 then 1 else 0) + (if w s(d₁, a₁) = 1 then 1 else 0) ≤ 1 := by
      by_cases k1 : w s(b₁, c₁) = 1 <;> by_cases k2 : w s(d₁, a₁) = 1
      · exact absurd ⟨k1, k2⟩ hnot4
      all_goals simp [k1, k2]
    show bigN (addEdge (addEdge w b₁ c₁) d₁ a₁) (sqS S a b c d) ≤ S.card - 3
    omega
  refine step5c_of_bounds hs P hac₁ hbd₁ he heQ (fun f hf => ?_)
    (fun f hf => (IH _ _ _ (sq2_cubic hG hs P hac₁ hbd₁) hf P.card_lt).trans (F_mono hN2))
  exact (step1_adj hG₁ IH₁ P.a₁S' P.b₁S' P.hab nu nv wuv wux wvy hxa₁ hxb₁ hya₁ hyb₁ hxney wxy
    hf).trans (F_mono (by omega))

/-- **5c(ii), neither end extends**: the end square `a' b' b a` (when it avoids `e`) has the single
covered side `ba`, so 5c(i) applies to it. -/
theorem step5c_end {V : Type} [DecidableEq V] {w : Sym2 V → ℕ} {S : Finset V}
    (hG : IsCubicMG w S) (hs : IsSimpleMG w S) (hT : TriFree w S) (IH : MIH V S.card)
    {a b c d a₁ b₁ c₁ d₁ x y : V} (P : SqPorts w S a b c d a₁ b₁ c₁ d₁) (hac₁ : a₁ ≠ c₁)
    (hbd₁ : b₁ ≠ d₁) (hab₁ : w s(a₁, b₁) = 1) (hnot4 : ¬(w s(b₁, c₁) = 1 ∧ w s(d₁, a₁) = 1))
    (hx : x ∈ nbrs w S a₁) (hxa : x ≠ a) (hxb₁ : x ≠ b₁) (nx : nbrs w S a₁ = {a, b₁, x})
    (hy : y ∈ nbrs w S b₁) (hyb : y ≠ b) (hya₁ : y ≠ a₁) (ny : nbrs w S b₁ = {b, a₁, y})
    (hxy : w s(x, y) = 0) {e : Sym2 V} (he : e ∈ edges w S) (heQ₁ : OffQ a₁ b₁ b a e) :
    hcW w S e ≤ F (bigN w S) := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := P.dist4
  have hxT := P.port_nbr hac₁ hx hxa
  have hyT : y ∈ sqS S a b c d := by
    have := P.rotate.port_nbr hbd₁ hy hyb
    rwa [sqS_rotate] at this
  obtain ⟨hxS, hxa', hxb, hxc, hxd⟩ := mem_sqS.1 hxT
  obtain ⟨hyS, hya, hyb', hyc, hyd⟩ := mem_sqS.1 hyT
  have hxa₁ := ne_of_nbrs hx
  have hyb₁ := ne_of_nbrs hy
  have eab₁ : s(a₁, b₁) ∈ edges w S := mk_mem_edges.2 ⟨P.ha₁, P.hb₁, by omega, P.hab⟩
  have hxney : x ≠ y := by
    intro h
    rw [← h] at hy
    exact hT a₁ b₁ x eab₁ (mem_edges_of_nbrs P.hb₁ hy) (edge_swap (mem_edges_of_nbrs P.ha₁ hx))
  obtain ⟨p1, p2, p3, p4⟩ := P.pa
  obtain ⟨q1, q2, q3, q4⟩ := P.pb
  obtain ⟨r1, r2, r3, r4⟩ := P.pc
  obtain ⟨s1, s2, s3, s4⟩ := P.pd
  have P' : SqPorts w S a₁ b₁ b a x y c d :=
    ⟨P.ha₁, P.hb₁, P.hb, P.ha, nbrs_swap12 nx, nbrs_swap12 ny, nbrs_rot (nbrs_rot P.nb),
      nbrs_rot (nbrs_rot P.na), by have := P.hab; nodup_tac, ⟨hxa₁, hxb₁, hxb, hxa⟩,
      ⟨hya₁, hyb₁, hyb, hya⟩, ⟨Ne.symm p3, Ne.symm q3, Ne.symm hbc, Ne.symm hac⟩,
      ⟨Ne.symm p4, Ne.symm q4, Ne.symm hbd, Ne.symm had⟩, hxney, hyc, hcd, Ne.symm hxd⟩
  refine step5c_i hG hs IH P' hxc hyd (Or.inl hxy) ?_ he heQ₁
  by_contra hcon
  push_neg at hcon
  obtain ⟨k1, k2⟩ := hcon
  have hyc₁ : y = c₁ := by
    have : y ∈ nbrs w S c := mem_nbrs.2 ⟨hyc, hyS, by rw [Sym2.eq_swap]; exact k1⟩
    rw [P.nc] at this; simp only [mem_insert, mem_singleton] at this
    rcases this with h | h | h
    exacts [absurd h hyb, absurd h hyd, h]
  have hxd₁ : x = d₁ := by
    have : x ∈ nbrs w S d := mem_nbrs.2 ⟨hxd, hxS, k2⟩
    rw [P.ndd] at this; simp only [mem_insert, mem_singleton] at this
    rcases this with h | h | h
    exacts [absurd h hxa, absurd h hxc, h]
  exact hnot4 ⟨by rw [← hyc₁]; exact w_eq_one_of_nbrs hs P.hb₁ hy,
    by rw [← hxd₁, Sym2.eq_swap]; exact w_eq_one_of_nbrs hs P.ha₁ hx⟩

/-- **Step 5c(ii)**: two opposite sides covered. -/
theorem step5c_ii {V : Type} [DecidableEq V] {w : Sym2 V → ℕ} {S : Finset V}
    (hG : IsCubicMG w S) (hs : IsSimpleMG w S) (hT : TriFree w S) (IH : MIH V S.card)
    {a b c d a₁ b₁ c₁ d₁ : V} (P : SqPorts w S a b c d a₁ b₁ c₁ d₁) (hac₁ : a₁ ≠ c₁)
    (hbd₁ : b₁ ≠ d₁) (hab₁ : w s(a₁, b₁) = 1) (hcd₁ : w s(c₁, d₁) = 1) {e : Sym2 V}
    (he : e ∈ edges w S) (heQ : OffQ a b c d e) : hcW w S e ≤ F (bigN w S) := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := P.dist4
  obtain ⟨p1, p2, p3, p4⟩ := P.pa
  obtain ⟨q1, q2, q3, q4⟩ := P.pb
  obtain ⟨r1, r2, r3, r4⟩ := P.pc
  obtain ⟨s1, s2, s3, s4⟩ := P.pd
  have ab := P.hab; have bc := P.hbc; have cd := P.hcd; have da := P.hda
  have hnd8 : [a, b, c, d, a₁, b₁, c₁, d₁].Nodup := by nodup_tac
  have hF4 : 4 ≤ F (bigN w S) := by
    refine F_le_of_le (k := 8) rfl ?_
    have := card_le_of_nodup hnd8 (by
      intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [P.ha, P.hb, P.hc, P.hd, P.ha₁, P.hb₁, P.hc₁, P.hd₁])
    rw [bigN_of_simple hs]; simpa using this
  have nab : b₁ ∈ nbrs w S a₁ := nbr_of_w P.hb₁ P.hab hab₁
  have nba : a₁ ∈ nbrs w S b₁ := mem_nbrs_symm P.ha₁ nab
  have ncd : d₁ ∈ nbrs w S c₁ := nbr_of_w P.hd₁ P.hcd hcd₁
  have ndc : c₁ ∈ nbrs w S d₁ := mem_nbrs_symm P.hc₁ ncd
  -- all four sides covered: the cube
  by_cases h4 : w s(b₁, c₁) = 1 ∧ w s(d₁, a₁) = 1
  · have nbc : c₁ ∈ nbrs w S b₁ := nbr_of_w P.hc₁ P.hbc h4.1
    have nda : a₁ ∈ nbrs w S d₁ := nbr_of_w P.ha₁ P.hda h4.2
    exact (hcW_le_cube hs P.ha P.hb P.hc P.hd P.ha₁ P.hb₁ P.hc₁ P.hd₁ hnd8 P.na P.nb P.nc P.ndd
      (nbrs3 hG hs P.ha₁ P.a_a₁ nab (mem_nbrs_symm P.hd₁ nda) (Ne.symm q1) (Ne.symm s1) hbd₁)
      (nbrs3 hG hs P.hb₁ P.b_b₁ nba nbc (Ne.symm p2) (Ne.symm r2) hac₁)
      (nbrs3 hG hs P.hc₁ P.c_c₁ (mem_nbrs_symm P.hb₁ nbc) ncd (Ne.symm q3) (Ne.symm s3) hbd₁)
      (nbrs3 hG hs P.hd₁ P.d_d₁ ndc nda (Ne.symm r4) (Ne.symm p4) (Ne.symm hac₁)) e).trans hF4
  -- `a' ∼ c'` and `b' ∼ d'`: the Wagner graph
  by_cases hW : w s(a₁, c₁) = 1 ∧ w s(b₁, d₁) = 1
  · have nac : c₁ ∈ nbrs w S a₁ := nbr_of_w P.hc₁ hac₁ hW.1
    have nbd : d₁ ∈ nbrs w S b₁ := nbr_of_w P.hd₁ hbd₁ hW.2
    exact (hcW_le_wagner hs P.ha P.hb P.hc P.hd P.ha₁ P.hb₁ P.hc₁ P.hd₁ hnd8 P.na P.nb P.nc
      P.ndd (nbrs3 hG hs P.ha₁ P.a_a₁ nab nac (Ne.symm q1) (Ne.symm r1) P.hbc)
      (nbrs3 hG hs P.hb₁ P.b_b₁ nba nbd (Ne.symm p2) (Ne.symm s2) (Ne.symm P.hda))
      (nbrs3 hG hs P.hc₁ P.c_c₁ ncd (mem_nbrs_symm P.ha₁ nac) (Ne.symm s3) (Ne.symm p3) P.hda)
      (nbrs3 hG hs P.hd₁ P.d_d₁ ndc (mem_nbrs_symm P.hb₁ nbd) (Ne.symm r4) (Ne.symm q4)
        (Ne.symm P.hbc)) e).trans hF4
  -- the third neighbours of the four ports
  obtain ⟨x, hx, hxa, hxb₁, nx⟩ := exists_third (card_nbrs_of_simple hG hs P.ha₁) P.a_a₁ nab
    (Ne.symm q1)
  obtain ⟨y, hy, hyb, hya₁, ny⟩ := exists_third (card_nbrs_of_simple hG hs P.hb₁) P.b_b₁ nba
    (Ne.symm p2)
  obtain ⟨x', hx', hx'c, hx'd₁, nx'⟩ := exists_third (card_nbrs_of_simple hG hs P.hc₁) P.c_c₁ ncd
    (Ne.symm s3)
  obtain ⟨y', hy', hy'd, hy'c₁, ny'⟩ := exists_third (card_nbrs_of_simple hG hs P.hd₁) P.d_d₁ ndc
    (Ne.symm r4)
  have h4' : ¬(w s(d₁, a₁) = 1 ∧ w s(b₁, c₁) = 1) := fun h => h4 ⟨h.2, h.1⟩
  have hW' : ¬(w s(c₁, a₁) = 1 ∧ w s(d₁, b₁) = 1) := fun h =>
    hW ⟨by rw [Sym2.eq_swap]; exact h.1, by rw [Sym2.eq_swap]; exact h.2⟩
  have PP := P.rotate.rotate
  -- `a'' ∼ b''` or `c'' ∼ d''`: Step 1 in `G₁`
  by_cases g1 : w s(x, y) = 1
  · exact step5c_good hG hs hT IH P hac₁ hbd₁ hab₁ hcd₁ h4 hW hx hxa hxb₁ nx hy hyb hya₁ ny g1
      he heQ
  by_cases g2 : w s(x', y') = 1
  · exact step5c_good hG hs hT IH PP (Ne.symm hac₁) (Ne.symm hbd₁) hcd₁ hab₁ h4' hW' hx' hx'c
      hx'd₁ nx' hy' hy'd hy'c₁ ny' g2 he heQ.rotate.rotate
  -- neither end extends: an end square avoiding `e`
  have eab₁ : s(a₁, b₁) ∈ edges w S := mk_mem_edges.2 ⟨P.ha₁, P.hb₁, by omega, P.hab⟩
  have ecd₁ : s(c₁, d₁) ∈ edges w S := mk_mem_edges.2 ⟨P.hc₁, P.hd₁, by omega, P.hcd⟩
  have hxy : x ≠ y := by
    intro h
    rw [← h] at hy
    exact hT a₁ b₁ x eab₁ (mem_edges_of_nbrs P.hb₁ hy) (edge_swap (mem_edges_of_nbrs P.ha₁ hx))
  have hxy' : x' ≠ y' := by
    intro h
    rw [← h] at hy'
    exact hT c₁ d₁ x' ecd₁ (mem_edges_of_nbrs P.hd₁ hy') (edge_swap (mem_edges_of_nbrs P.hc₁ hx'))
  have g1' : w s(x, y) = 0 := by
    rcases w01 hs (mem_S_of_nbrs hx) (mem_S_of_nbrs hy) hxy with h | h
    exacts [h, absurd h g1]
  have g2' : w s(x', y') = 0 := by
    rcases w01 hs (mem_S_of_nbrs hx') (mem_S_of_nbrs hy') hxy' with h | h
    exacts [h, absurd h g2]
  by_cases hQ₁ : OffQ a₁ b₁ b a e
  · exact step5c_end hG hs hT IH P hac₁ hbd₁ hab₁ h4 hx hxa hxb₁ nx hy hyb hya₁ ny g1' he hQ₁
  have hQ₂ : OffQ c₁ d₁ d c e := by
    have hmem : e = s(a₁, b₁) ∨ e = s(b₁, b) ∨ e = s(b, a) ∨ e = s(a, a₁) := by
      by_contra hc
      push_neg at hc
      exact hQ₁ ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2⟩
    rcases hmem with rfl | rfl | rfl | rfl <;>
      exact ⟨by sym2_ne, by sym2_ne, by sym2_ne, by sym2_ne⟩
  exact step5c_end hG hs hT IH PP (Ne.symm hac₁) (Ne.symm hbd₁) hcd₁ h4' hx' hx'c hx'd₁ nx' hy'
    hy'd hy'c₁ ny' g2' he hQ₂

/-- **Step 5**: a 4-cycle `abcd` avoiding `e` in a simple, cubic, 3-edge-connected, triangle-free
multigraph gives `h(G, e) ≤ F(N)`. -/
theorem step5 {V : Type} [DecidableEq V] {w : Sym2 V → ℕ} {S : Finset V} (hG : IsCubicMG w S)
    (hs : IsSimpleMG w S) (hec : EC3 w S) (hT : TriFree w S) (IH : MIH V S.card) {a b c d : V}
    (hac : a ≠ c) (hbd : b ≠ d) (eab : s(a, b) ∈ edges w S) (ebc : s(b, c) ∈ edges w S)
    (ecd : s(c, d) ∈ edges w S) (eda : s(d, a) ∈ edges w S) {e : Sym2 V} (he : e ∈ edges w S)
    (heQ : OffQ a b c d e) : hcW w S e ≤ F (bigN w S) := by
  obtain ⟨a₁, b₁, c₁, d₁, P⟩ := sqPorts_of hG hs hT hac hbd eab ebc ecd eda
  by_cases h1 : a₁ = c₁ <;> by_cases h2 : b₁ = d₁
  · subst h1 h2
    exact step5a hG hs hec P e
  · subst h1
    exact step5b hG hs hec IH P h2 he heQ
  · subst h2
    exact step5b hG hs hec IH P.rotate (Ne.symm h1) he heQ.rotate
  -- 5c: four distinct ports
  by_cases hc1 : w s(a₁, b₁) = 1 ∧ w s(c₁, d₁) = 1
  · exact step5c_ii hG hs hT IH P h1 h2 hc1.1 hc1.2 he heQ
  by_cases hc2 : w s(b₁, c₁) = 1 ∧ w s(d₁, a₁) = 1
  · exact step5c_ii hG hs hT IH P.rotate h2 (Ne.symm h1) hc2.1 hc2.2 he heQ.rotate
  refine step5c_i hG hs IH P h1 h2 ?_ ?_ he heQ
  · rcases w01 hs P.ha₁ P.hb₁ P.hab with k | k
    · exact Or.inl k
    · rcases w01 hs P.hc₁ P.hd₁ P.hcd with k' | k'
      · exact Or.inr k'
      · exact absurd ⟨k, k'⟩ hc1
  · rcases w01 hs P.hb₁ P.hc₁ P.hbc with k | k
    · exact Or.inl k
    · rcases w01 hs P.hd₁ P.ha₁ P.hda with k' | k'
      · exact Or.inr k'
      · exact absurd ⟨k, k'⟩ hc2

end Eppstein
