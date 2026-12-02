import EppsteinTotalTools

/-!
# Theorem C: the total number of Hamilton cycles (Milestone 6)

`proof.md` Part C, paper §5. For a simple cubic graph `G` on `n` vertices,
`h(G) ≤ 2^(n/3)` unless `n ∈ {4, 6, 10}` (`theoremC_of_B'`, the first clause of
`TotalCountBound`), from Consequence B′ alone.

**The induction** (`theoremCInt_of`, on the proof layer). The statement is
`h(G)³ ≤ Uc n` for every simple cubic multigraph, where `Uc n = U(n)³` with `U(4) = 3`,
`U(6) = 6`, `U(10) = 12` and `U(n) = 2^(n/3)` otherwise. Strong induction on `n`:

* `n ≤ 11`: Corollary 2 and parity (`small_case`). No enumeration.
* `n ≥ 12` (`cstep`), the steps of Part B with nothing pinned; Theorem M is available as a whole:
  * **Step 0**: a set left by at most one edge gives `h = 0`.
  * **Step 2**: a 2-edge-cut. Both cut edges are in every Hamilton cycle, so
    `h(G) = h(G, f) ≤ F(n)` by Theorem M (fact (2) of Part C, without the product).
  * **Step 3** (`tot_step3`): `h(G) = h(G/T)` and `G/T` is simple cubic on `n - 2` vertices.
    Two equal outer neighbours would make `G = K₄` (`k4_card_le`).
  * **Step 5** (`tot_step5`), any 4-cycle `Q`:
    * 5a would make `G = K₃,₃` (`k33_card_le`);
    * 5b: `h(G) = 2h(G')` with `G'` simple cubic on `n - 4` vertices (`tot_step5b`);
    * 5c(i): `h(G) ≤ h(G₁) + h(G₂)`, each `Gᵢ` with `N ≤ n - 3`, so `h(Gᵢ)³ ≤ 2^(n-3)`: by the
      induction hypothesis if `Gᵢ` is simple, by fact (D) if it has a digon (`tot_reduced_le`);
    * 5c(ii), two opposite sides covered: the cube and the Wagner graph (8 vertices, `h ≤ 6`); the
      case `a'' ∼ b''` (`tot_step5c_good`: the digon `a'b'` of `G₁` has adjacent outer neighbours,
      and its forced edge gives `h(G₁) ≤ F(n - 3)` by Step 1); otherwise the end square `a'b'ba`
      falls under 5c(i) (`tot_step5c_end`). Nothing is pinned, so this end square can always be
      used. No ladder is needed.
  * **Step 4** (`tot_step4`), girth at least 5: `2h(G) = ∑_{e ∋ v} h(G, e)` and
    `h(G, e) ≤ pm(G - e) ≤ 2^((n-2)/3)` by B′; so `(2h)³ ≤ 27·2^(n-2) < 8·2^n`.
-/

set_option linter.unusedSectionVars false

namespace Eppstein

open Finset

/-- The induction hypothesis of Theorem C below `n` vertices, on the ambient type `V`. -/
def CIH (V : Type) [DecidableEq V] (n : ℕ) : Prop :=
  ∀ (w' : Sym2 V → ℕ) (S' : Finset V), IsCubicMG w' S' → IsSimpleMG w' S' → S'.card < n →
    hcTot w' S' ^ 3 ≤ Uc S'.card

/-- **Theorem C on the proof layer**: every simple cubic multigraph has `h³ ≤ U(n)³`. -/
def TheoremCInt : Prop :=
  ∀ (V : Type) [DecidableEq V] (w : Sym2 V → ℕ) (S : Finset V), IsCubicMG w S →
    IsSimpleMG w S → hcTot w S ^ 3 ≤ Uc S.card

/-- **Theorem C** (paper Theorem 3, `proof.md` Theorem C), the bound: the first clause of
`TotalCountBound`. -/
def TheoremC : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), IsCubic G →
    Fintype.card V ≠ 4 → Fintype.card V ≠ 6 → Fintype.card V ≠ 10 →
    hcCount G ^ 3 ≤ 2 ^ Fintype.card V

variable {V : Type*} [DecidableEq V] {w : Sym2 V → ℕ} {S : Finset V}

/-! ### Reduced graphs -/

/-- A cubic multigraph with `N ≤ n` on `n` vertices is simple. -/
theorem isSimpleMG_of_bigN (hG : IsCubicMG w S) (h : bigN w S ≤ S.card) : IsSimpleMG w S := by
  refine isSimpleMG_of_digons hG ?_
  unfold bigN at h
  exact card_eq_zero.1 (by omega)

/-- **The reduced graphs of 5c**: on `n - 4` vertices with `N ≤ n - 3`, `h³ ≤ 2^(n-3)`. If the
graph is simple this is the induction hypothesis (`U(n-4)³ ≤ 2^(n-3)`); otherwise it has a digon
and fact (D) gives `h ≤ F(n - 3)`. -/
theorem tot_reduced_le (hM : TheoremM) {V : Type} [DecidableEq V] {n : ℕ} (hn : 12 ≤ n)
    (IH : CIH V n) {w' : Sym2 V → ℕ} {S' : Finset V} (hG' : IsCubicMG w' S')
    (hcard : S'.card + 4 = n) (hN : bigN w' S' ≤ n - 3) : hcTot w' S' ^ 3 ≤ 2 ^ (n - 3) := by
  by_cases hd : digons w' S' = ∅
  · have hs' := isSimpleMG_of_digons hG' hd
    refine (IH w' S' hG' hs' (by omega)).trans ?_
    have := Uc_le_succ (m := S'.card) (by omega)
    rwa [show S'.card + 1 = n - 3 by omega] at this
  · exact (cube_le_of_le ((hcTot_le_of_digons_ne hM hG' hd).trans (F_mono hN))).trans
      (F_cube_le _)

/-- Two bounds `2^(n-3)` (in cube form) on the parts of a sum give `2^n`. -/
theorem tot_sum_le {h h₁ h₂ n : ℕ} (hle : h ≤ h₁ + h₂) (e1 : h₁ ^ 3 ≤ 2 ^ (n - 3))
    (e2 : h₂ ^ 3 ≤ 2 ^ (n - 3)) (hn : 3 ≤ n) : h ^ 3 ≤ 2 ^ n := by
  refine (cube_le_of_le hle).trans ((add_cube_le e1 e2).trans (le_of_eq ?_))
  calc 8 * 2 ^ (n - 3) = 2 ^ (n - 3 + 3) := by ring
    _ = 2 ^ n := by rw [Nat.sub_add_cancel hn]

/-- A bound `B` on every pinned count gives `2h ≤ 3B` (double counting at a vertex). -/
theorem tot_le_of_hcW_le (hs : IsSimpleMG w S) {v p q r : V} (hv : v ∈ S)
    (hn : nbrs w S v = {p, q, r}) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) {B : ℕ}
    (hB : ∀ e, hcW w S e ≤ B) : 2 * hcTot w S ≤ 3 * B := by
  rw [two_mul_hcTot_of_simple hs hv hn hpq hpr hqr]
  have := hB s(v, p)
  have := hB s(v, q)
  have := hB s(v, r)
  omega

/-! ### Step 3: triangles -/

/-- **`K₄` is closed**: with two equal outer neighbours the four vertices are all of `G`. -/
theorem k4_card_le (hG : IsCubicMG w S) (hs : IsSimpleMG w S) (hec : EC3 w S) {a b c d c' : V}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hnd : [a, b, c, d].Nodup)
    (na : nbrs w S a = {b, c, d}) (nb : nbrs w S b = {a, c, d})
    (nc : nbrs w S c = {a, b, c'}) : S.card ≤ 4 := by
  have hnd' := hnd
  nodup_split hnd'
  obtain ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd⟩ := hnd'
  have hda : a ∈ nbrs w S d := mem_nbrs_symm ha (by rw [na]; simp)
  have hdb : b ∈ nbrs w S d := mem_nbrs_symm hb (by rw [nb]; simp)
  have hdS : d ∈ S := mem_S_of_nbrs (by rw [na]; simp : d ∈ nbrs w S a)
  obtain ⟨z, hz, hza, hzb, nd⟩ := exists_third (card_nbrs_of_simple hG hs hdS) hda hdb hab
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
  exact (hec.card_le hK (mem_insert_self a _) hcr).trans card_le_four

/-- **Step 3 of Theorem C**: a triangle gives `h(G) = h(G/T) ≤ U(n - 2) ≤ 2^(n/3)`. -/
theorem tot_step3 {V : Type} [DecidableEq V] {w : Sym2 V → ℕ} {S : Finset V}
    (hG : IsCubicMG w S) (hs : IsSimpleMG w S) (hec : EC3 w S) (hn : 12 ≤ S.card)
    (IH : CIH V S.card) {a b c : V} (hab : s(a, b) ∈ edges w S) (hbc : s(b, c) ∈ edges w S)
    (hac : s(a, c) ∈ edges w S) : hcTot w S ^ 3 ≤ 2 ^ S.card := by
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
  -- two equal outer neighbours: `K₄`, which has 4 vertices
  by_cases h1 : a₁ = b₁
  · subst h1
    have := k4_card_le hG hs hec ha hb hc (by nodup_tac) na nb nc
    omega
  by_cases h2 : b₁ = c₁
  · subst h2
    have := k4_card_le hG hs hec hb hc ha (d := b₁) (c' := a₁) (by nodup_tac) ?_ ?_ na
    · omega
    · first | exact nb | (rw [nb]; ext t; simp only [mem_insert, mem_singleton]; tauto)
    · first | exact nc | (rw [nc]; ext t; simp only [mem_insert, mem_singleton]; tauto)
  by_cases h3 : a₁ = c₁
  · subst h3
    have := k4_card_le hG hs hec ha hc hb (d := a₁) (c' := b₁) (by nodup_tac) ?_ nc nb
    · omega
    · first | exact na | (rw [na]; ext t; simp only [mem_insert, mem_singleton]; tauto)
  -- distinct outer neighbours: contract the triangle
  have H : TriHyp w S a b c a₁ b₁ c₁ :=
    ⟨ha, hb, hc, mem_S_of_nbrs ha₁, mem_S_of_nbrs hb₁, mem_S_of_nbrs hc₁, by nodup_tac,
      na, by rw [nb], by rw [nc], hs _ hab, hs _ hbc, hs _ hac,
      w_eq_one_of_nbrs hs ha ha₁, w_eq_one_of_nbrs hs hb hb₁, w_eq_one_of_nbrs hs hc hc₁⟩
  have hcub := H.triW_cubic hG
  have hN := H.bigN_le
  have hcard : ((S.erase b).erase c).card + 2 = S.card := by
    rw [card_erase_of_mem (mem_erase.2 ⟨Ne.symm hbc', hc⟩), card_erase_of_mem hb]
    omega
  rw [bigN_of_simple hs] at hN
  have hs' := isSimpleMG_of_bigN hcub (by omega)
  rw [H.hcTot_eq]
  refine (IH _ _ hcub hs' (by omega)).trans ?_
  have := Uc_le_add_two (m := ((S.erase b).erase c).card) (by omega)
  rwa [hcard] at this

/-! ### Step 5: 4-cycles -/

/-- **`K₃,₃` is closed** (5a): the six vertices are all of `G`. -/
theorem k33_card_le (hG : IsCubicMG w S) (hs : IsSimpleMG w S) (hec : EC3 w S)
    {a b c d z z' : V} (P : SqPorts w S a b c d z z' z z') : S.card ≤ 6 := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := P.dist4
  have hz := P.ha₁
  have hz' := P.hb₁
  obtain ⟨z₃, hz₃, hz₃a, hz₃c, nz⟩ := exists_third (card_nbrs_of_simple hG hs hz) P.a_a₁ P.c_c₁ hac
  obtain ⟨z₄, hz₄, hz₄b, hz₄d, nz'⟩ :=
    exists_third (card_nbrs_of_simple hG hs hz') P.b_b₁ P.d_d₁ hbd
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
  exact (hec.card_le hK (mem_insert_self a _) hcr).trans card_le_six

/-- **Step 5b of Theorem C**: `h(G) = 2h(G')` with `G'` simple cubic on `n - 4` vertices. -/
theorem tot_step5b {V : Type} [DecidableEq V] {w : Sym2 V → ℕ} {S : Finset V}
    (hG : IsCubicMG w S) (hs : IsSimpleMG w S) (hec : EC3 w S) (hn : 12 ≤ S.card)
    (IH : CIH V S.card) {a b c d z b₁ d₁ : V} (P : SqPorts w S a b c d z b₁ z d₁)
    (hbd₁ : b₁ ≠ d₁) : hcTot w S ^ 3 ≤ 2 ^ S.card := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := P.dist4
  obtain ⟨z₂, hz₂, hz₂a, hz₂c, nz⟩ := exists_third (card_nbrs_of_simple hG hs P.ha₁) P.a_a₁
    P.c_c₁ hac
  have hz₂b₁ := z₂_ne hG hs hec P hbd₁ nz
  have hz₂d₁ := z₂_ne hG hs hec P.reflect (Ne.symm hbd₁) nz
  have hz₂z := ne_of_nbrs hz₂
  have hz₂b : z₂ ≠ b := by
    intro h
    have : z ∈ nbrs w S z₂ := mem_nbrs_symm P.ha₁ hz₂
    rw [h, P.nb] at this; simp only [mem_insert, mem_singleton] at this
    rcases this with h1 | h1 | h1
    exacts [P.pa.1 h1, P.pa.2.2.1 h1, P.hab h1]
  have hz₂d : z₂ ≠ d := by
    intro h
    have : z ∈ nbrs w S z₂ := mem_nbrs_symm P.ha₁ hz₂
    rw [h, P.ndd] at this; simp only [mem_insert, mem_singleton] at this
    rcases this with h1 | h1 | h1
    exacts [P.pa.1 h1, P.pa.2.2.1 h1, P.hda h1.symm]
  have hz₂S : z₂ ∈ S := mem_S_of_nbrs hz₂
  have hnd8 : [a, b, c, d, z, b₁, d₁, z₂].Nodup := by
    obtain ⟨p1, p2, p3, p4⟩ := P.pa
    obtain ⟨q1, q2, q3, q4⟩ := P.pb
    obtain ⟨r1, r2, r3, r4⟩ := P.pd
    have := P.hab; have := P.hda
    nodup_tac
  have H : Sq5bHyp w S a b c d z b₁ d₁ z₂ :=
    ⟨P.ha, P.hb, P.hc, P.hd, P.ha₁, P.hb₁, P.hd₁, hz₂S, hnd8, P.na, P.nb, P.nc, P.ndd, nz,
      w_eq_one_of_nbrs hs P.ha (by rw [P.na]; simp), w_eq_one_of_nbrs hs P.hb (by rw [P.nb]; simp),
      w_eq_one_of_nbrs hs P.hc (by rw [P.nc]; simp),
      w_eq_one_of_nbrs hs P.ha (by rw [P.na]; simp),
      w_eq_one_of_nbrs hs P.ha (by rw [P.na]; simp),
      w_eq_one_of_nbrs hs P.hc (by rw [P.nc]; simp),
      w_eq_one_of_nbrs hs P.hb (by rw [P.nb]; simp),
      w_eq_one_of_nbrs hs P.hd (by rw [P.ndd]; simp), w_eq_one_of_nbrs hs P.ha₁ hz₂⟩
  have hne : s(z, b₁) ≠ s(z, d₁) := fun e => hbd₁ (Sym2.congr_right.1 e)
  have hcub : IsCubicMG (sqW w z b₁ d₁) (sqS S a b c d) :=
    P.sq_cubic hG hs P.a₁S' P.b₁S' P.a₁S' P.d₁S' P.hab (Ne.symm P.hda) hne (fun _ _ => rfl)
  have h3 := P.card_sqS
  have hN : bigN (sqW w z b₁ d₁) (sqS S a b c d) ≤ (sqS S a b c d).card := by
    have h1 := bigN_sq_le hs (fun t ht => (mem_sqS.1 ht).1) hne (w := w) (T := sqS S a b c d)
    rw [H.w_zb₁, H.w_zd₁] at h1
    simpa using h1
  have hs' := isSimpleMG_of_bigN hcub hN
  rw [H.hcTot_eq]
  have e1 := IH _ _ hcub hs' P.card_lt
  have e2 := Uc_le_succ (m := (sqS S a b c d).card) (by omega)
  calc (2 * hcTot (sqW w z b₁ d₁) (sqS S a b c d)) ^ 3
      = 8 * hcTot (sqW w z b₁ d₁) (sqS S a b c d) ^ 3 := by ring
    _ ≤ 8 * 2 ^ ((sqS S a b c d).card + 1) := by omega
    _ = 2 ^ ((sqS S a b c d).card + 4) := by ring
    _ = 2 ^ S.card := by rw [h3]

/-- **Step 5c(i) of Theorem C**: no two opposite sides covered; `h(G) ≤ h(G₁) + h(G₂)` with
`N(Gᵢ) ≤ n - 3`. -/
theorem tot_step5c_i (hM : TheoremM) {V : Type} [DecidableEq V] {w : Sym2 V → ℕ} {S : Finset V}
    (hG : IsCubicMG w S) (hs : IsSimpleMG w S) (hn : 12 ≤ S.card) (IH : CIH V S.card)
    {a b c d a₁ b₁ c₁ d₁ : V} (P : SqPorts w S a b c d a₁ b₁ c₁ d₁) (hac₁ : a₁ ≠ c₁)
    (hbd₁ : b₁ ≠ d₁) (h13 : w s(a₁, b₁) = 0 ∨ w s(c₁, d₁) = 0)
    (h24 : w s(b₁, c₁) = 0 ∨ w s(d₁, a₁) = 0) : hcTot w S ^ 3 ≤ 2 ^ S.card := by
  have h3 := P.card_sqS
  have hT : sqS S a b c d ⊆ S := fun t ht => (mem_sqS.1 ht).1
  have hN1 : bigN (sq1W w a₁ b₁ c₁ d₁) (sqS S a b c d) ≤ S.card - 3 := by
    have hb := bigN_sq_le hs hT (w := w) (x₁ := a₁) (y₁ := b₁) (x₂ := c₁) (y₂ := d₁)
      (by have := P.hbc; have := P.hda; sym2_ne)
    have hle : (if w s(a₁, b₁) = 1 then 1 else 0) + (if w s(c₁, d₁) = 1 then 1 else 0) ≤ 1 := by
      have e1 : (if w s(a₁, b₁) = 1 then 1 else 0) ≤ 1 := by split_ifs <;> omega
      have e2 : (if w s(c₁, d₁) = 1 then 1 else 0) ≤ 1 := by split_ifs <;> omega
      rcases h13 with h | h
      · have : (if w s(a₁, b₁) = 1 then 1 else 0) = 0 := by simp [h]
        omega
      · have : (if w s(c₁, d₁) = 1 then 1 else 0) = 0 := by simp [h]
        omega
    show bigN (addEdge (addEdge w a₁ b₁) c₁ d₁) (sqS S a b c d) ≤ S.card - 3
    omega
  have hN2 : bigN (sq2W w a₁ b₁ c₁ d₁) (sqS S a b c d) ≤ S.card - 3 := by
    have hb := bigN_sq_le hs hT (w := w) (x₁ := b₁) (y₁ := c₁) (x₂ := d₁) (y₂ := a₁)
      (by have := P.hda; have := P.hbc; have := P.hab; have := P.hcd; sym2_ne)
    have hle : (if w s(b₁, c₁) = 1 then 1 else 0) + (if w s(d₁, a₁) = 1 then 1 else 0) ≤ 1 := by
      have e1 : (if w s(b₁, c₁) = 1 then 1 else 0) ≤ 1 := by split_ifs <;> omega
      have e2 : (if w s(d₁, a₁) = 1 then 1 else 0) ≤ 1 := by split_ifs <;> omega
      rcases h24 with h | h
      · have : (if w s(b₁, c₁) = 1 then 1 else 0) = 0 := by simp [h]
        omega
      · have : (if w s(d₁, a₁) = 1 then 1 else 0) = 0 := by simp [h]
        omega
    show bigN (addEdge (addEdge w b₁ c₁) d₁ a₁) (sqS S a b c d) ≤ S.card - 3
    omega
  have e1 := tot_reduced_le hM hn IH (sq1_cubic hG hs P hac₁ hbd₁) h3 hN1
  have e2 := tot_reduced_le hM hn IH (sq2_cubic hG hs P hac₁ hbd₁) h3 hN2
  exact tot_sum_le (sq5cHyp_of hs P hac₁ hbd₁).hcTot_le e1 e2 (by omega)

/-- **5c(ii), `a'' ∼ b''`**: in `G₁` the digon `a'b'` has adjacent outer neighbours; its forced
edge `a'a''` gives `h(G₁) = h(G₁, a'a'') ≤ F(N(G₁) - 1) ≤ F(n - 3)` (Step 1, `step1_adj`). -/
theorem tot_step5c_good (hM : TheoremM) {V : Type} [DecidableEq V] {w : Sym2 V → ℕ}
    {S : Finset V} (hG : IsCubicMG w S) (hs : IsSimpleMG w S) (hT : TriFree w S)
    (hn : 12 ≤ S.card) (IH : CIH V S.card)
    {a b c d a₁ b₁ c₁ d₁ x y : V} (P : SqPorts w S a b c d a₁ b₁ c₁ d₁) (hac₁ : a₁ ≠ c₁)
    (hbd₁ : b₁ ≠ d₁) (hab₁ : w s(a₁, b₁) = 1) (hcd₁ : w s(c₁, d₁) = 1)
    (hnot4 : ¬(w s(b₁, c₁) = 1 ∧ w s(d₁, a₁) = 1)) (hnotW : ¬(w s(a₁, c₁) = 1 ∧ w s(b₁, d₁) = 1))
    (hx : x ∈ nbrs w S a₁) (hxa : x ≠ a) (hxb₁ : x ≠ b₁) (nx : nbrs w S a₁ = {a, b₁, x})
    (hy : y ∈ nbrs w S b₁) (hyb : y ≠ b) (hya₁ : y ≠ a₁) (ny : nbrs w S b₁ = {b, a₁, y})
    (hxy : w s(x, y) = 1) : hcTot w S ^ 3 ≤ 2 ^ S.card := by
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
  have IH₁ : MIH V (sqS S a b c d).card := mih_of_theoremM hM V _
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
  have hf : s(a₁, x) ∈ edges (sq1W w a₁ b₁ c₁ d₁) (sqS S a b c d) :=
    mk_mem_edges.2 ⟨P.a₁S', hxT, by rw [wux]; norm_num, Ne.symm hxa₁⟩
  have e1 : hcTot (sq1W w a₁ b₁ c₁ d₁) (sqS S a b c d) ≤ F (S.card - 3) := by
    rw [hcTot_eq_hcW_of_forced wux fun C hC => (hC.forced P.a₁S' nu).2]
    exact (step1_adj hG₁ IH₁ P.a₁S' P.b₁S' P.hab nu nv wuv wux wvy hxa₁ hxb₁ hya₁ hyb₁ hxney wxy
      hf).trans (F_mono (by omega))
  have e2 := tot_reduced_le hM hn IH (sq2_cubic hG hs P hac₁ hbd₁) h3 hN2
  exact tot_sum_le (sq5cHyp_of hs P hac₁ hbd₁).hcTot_le
    ((cube_le_of_le e1).trans (F_cube_le _)) e2 (by omega)

/-- **5c(ii), neither end extends**: the end square `a' b' b a` has the single covered side `ba`,
so 5c(i) applies to it. -/
theorem tot_step5c_end (hM : TheoremM) {V : Type} [DecidableEq V] {w : Sym2 V → ℕ}
    {S : Finset V} (hG : IsCubicMG w S) (hs : IsSimpleMG w S) (hT : TriFree w S)
    (hn : 12 ≤ S.card) (IH : CIH V S.card)
    {a b c d a₁ b₁ c₁ d₁ x y : V} (P : SqPorts w S a b c d a₁ b₁ c₁ d₁) (hac₁ : a₁ ≠ c₁)
    (hbd₁ : b₁ ≠ d₁) (hab₁ : w s(a₁, b₁) = 1) (hnot4 : ¬(w s(b₁, c₁) = 1 ∧ w s(d₁, a₁) = 1))
    (hx : x ∈ nbrs w S a₁) (hxa : x ≠ a) (hxb₁ : x ≠ b₁) (nx : nbrs w S a₁ = {a, b₁, x})
    (hy : y ∈ nbrs w S b₁) (hyb : y ≠ b) (hya₁ : y ≠ a₁) (ny : nbrs w S b₁ = {b, a₁, y})
    (hxy : w s(x, y) = 0) : hcTot w S ^ 3 ≤ 2 ^ S.card := by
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
  refine tot_step5c_i hM hG hs hn IH P' hxc hyd (Or.inl hxy) ?_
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

/-- **Step 5c(ii) of Theorem C**: two opposite sides covered. -/
theorem tot_step5c_ii (hM : TheoremM) {V : Type} [DecidableEq V] {w : Sym2 V → ℕ}
    {S : Finset V} (hG : IsCubicMG w S) (hs : IsSimpleMG w S) (hT : TriFree w S)
    (hn : 12 ≤ S.card) (IH : CIH V S.card)
    {a b c d a₁ b₁ c₁ d₁ : V} (P : SqPorts w S a b c d a₁ b₁ c₁ d₁) (hac₁ : a₁ ≠ c₁)
    (hbd₁ : b₁ ≠ d₁) (hab₁ : w s(a₁, b₁) = 1) (hcd₁ : w s(c₁, d₁) = 1) :
    hcTot w S ^ 3 ≤ 2 ^ S.card := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := P.dist4
  obtain ⟨p1, p2, p3, p4⟩ := P.pa
  obtain ⟨q1, q2, q3, q4⟩ := P.pb
  obtain ⟨r1, r2, r3, r4⟩ := P.pc
  obtain ⟨s1, s2, s3, s4⟩ := P.pd
  have ab := P.hab; have bc := P.hbc; have cd := P.hcd; have da := P.hda
  have hnd8 : [a, b, c, d, a₁, b₁, c₁, d₁].Nodup := by nodup_tac
  have hpow : (6 : ℕ) ^ 3 ≤ 2 ^ S.card :=
    le_trans (by norm_num) (Nat.pow_le_pow_right two_pos hn)
  have hsmall : ∀ (B : ℕ), B ≤ 4 → (∀ e, hcW w S e ≤ B) → hcTot w S ^ 3 ≤ 2 ^ S.card := by
    intro B hB4 hB
    have := tot_le_of_hcW_le hs P.ha P.na hbd (Ne.symm p2) (Ne.symm p4) hB
    exact (cube_le_of_le (by omega : hcTot w S ≤ 6)).trans hpow
  have nab : b₁ ∈ nbrs w S a₁ := nbr_of_w P.hb₁ P.hab hab₁
  have nba : a₁ ∈ nbrs w S b₁ := mem_nbrs_symm P.ha₁ nab
  have ncd : d₁ ∈ nbrs w S c₁ := nbr_of_w P.hd₁ P.hcd hcd₁
  have ndc : c₁ ∈ nbrs w S d₁ := mem_nbrs_symm P.hc₁ ncd
  -- all four sides covered: the cube, `h ≤ 6`
  by_cases h4 : w s(b₁, c₁) = 1 ∧ w s(d₁, a₁) = 1
  · have nbc : c₁ ∈ nbrs w S b₁ := nbr_of_w P.hc₁ P.hbc h4.1
    have nda : a₁ ∈ nbrs w S d₁ := nbr_of_w P.ha₁ P.hda h4.2
    exact hsmall 4 le_rfl fun e => hcW_le_cube hs P.ha P.hb P.hc P.hd P.ha₁ P.hb₁ P.hc₁ P.hd₁
      hnd8 P.na P.nb P.nc P.ndd
      (nbrs3 hG hs P.ha₁ P.a_a₁ nab (mem_nbrs_symm P.hd₁ nda) (Ne.symm q1) (Ne.symm s1) hbd₁)
      (nbrs3 hG hs P.hb₁ P.b_b₁ nba nbc (Ne.symm p2) (Ne.symm r2) hac₁)
      (nbrs3 hG hs P.hc₁ P.c_c₁ (mem_nbrs_symm P.hb₁ nbc) ncd (Ne.symm q3) (Ne.symm s3) hbd₁)
      (nbrs3 hG hs P.hd₁ P.d_d₁ ndc nda (Ne.symm r4) (Ne.symm p4) (Ne.symm hac₁)) e
  -- `a' ∼ c'` and `b' ∼ d'`: the Wagner graph, `h ≤ 6`
  by_cases hW : w s(a₁, c₁) = 1 ∧ w s(b₁, d₁) = 1
  · have nac : c₁ ∈ nbrs w S a₁ := nbr_of_w P.hc₁ hac₁ hW.1
    have nbd : d₁ ∈ nbrs w S b₁ := nbr_of_w P.hd₁ hbd₁ hW.2
    exact hsmall 4 le_rfl fun e => hcW_le_wagner hs P.ha P.hb P.hc P.hd P.ha₁ P.hb₁ P.hc₁ P.hd₁
      hnd8 P.na P.nb P.nc
      P.ndd (nbrs3 hG hs P.ha₁ P.a_a₁ nab nac (Ne.symm q1) (Ne.symm r1) P.hbc)
      (nbrs3 hG hs P.hb₁ P.b_b₁ nba nbd (Ne.symm p2) (Ne.symm s2) (Ne.symm P.hda))
      (nbrs3 hG hs P.hc₁ P.c_c₁ ncd (mem_nbrs_symm P.ha₁ nac) (Ne.symm s3) (Ne.symm p3) P.hda)
      (nbrs3 hG hs P.hd₁ P.d_d₁ ndc (mem_nbrs_symm P.hb₁ nbd) (Ne.symm r4) (Ne.symm q4)
        (Ne.symm P.hbc)) e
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
  · exact tot_step5c_good hM hG hs hT hn IH P hac₁ hbd₁ hab₁ hcd₁ h4 hW hx hxa hxb₁ nx hy hyb hya₁
      ny g1
  by_cases g2 : w s(x', y') = 1
  · exact tot_step5c_good hM hG hs hT hn IH PP (Ne.symm hac₁) (Ne.symm hbd₁) hcd₁ hab₁ h4' hW'
      hx' hx'c hx'd₁ nx' hy' hy'd hy'c₁ ny' g2
  -- neither end extends: the end square `a' b' b a`
  have eab₁ : s(a₁, b₁) ∈ edges w S := mk_mem_edges.2 ⟨P.ha₁, P.hb₁, by omega, P.hab⟩
  have hxy : x ≠ y := by
    intro h
    rw [← h] at hy
    exact hT a₁ b₁ x eab₁ (mem_edges_of_nbrs P.hb₁ hy) (edge_swap (mem_edges_of_nbrs P.ha₁ hx))
  have g1' : w s(x, y) = 0 := by
    rcases w01 hs (mem_S_of_nbrs hx) (mem_S_of_nbrs hy) hxy with h | h
    exacts [h, absurd h g1]
  exact tot_step5c_end hM hG hs hT hn IH P hac₁ hbd₁ hab₁ h4 hx hxa hxb₁ nx hy hyb hya₁ ny g1'

/-- **Step 5 of Theorem C**: any 4-cycle `abcd` in a simple, cubic, 3-edge-connected,
triangle-free multigraph with `n ≥ 12`. -/
theorem tot_step5 (hM : TheoremM) {V : Type} [DecidableEq V] {w : Sym2 V → ℕ} {S : Finset V}
    (hG : IsCubicMG w S) (hs : IsSimpleMG w S) (hec : EC3 w S) (hT : TriFree w S)
    (hn : 12 ≤ S.card) (IH : CIH V S.card) {a b c d : V} (hac : a ≠ c) (hbd : b ≠ d)
    (eab : s(a, b) ∈ edges w S) (ebc : s(b, c) ∈ edges w S) (ecd : s(c, d) ∈ edges w S)
    (eda : s(d, a) ∈ edges w S) : hcTot w S ^ 3 ≤ 2 ^ S.card := by
  obtain ⟨a₁, b₁, c₁, d₁, P⟩ := sqPorts_of hG hs hT hac hbd eab ebc ecd eda
  by_cases h1 : a₁ = c₁ <;> by_cases h2 : b₁ = d₁
  · subst h1 h2
    have := k33_card_le hG hs hec P
    omega
  · subst h1
    exact tot_step5b hG hs hec hn IH P h2
  · subst h2
    exact tot_step5b hG hs hec hn IH P.rotate (Ne.symm h1)
  -- 5c: four distinct ports
  by_cases hc1 : w s(a₁, b₁) = 1 ∧ w s(c₁, d₁) = 1
  · exact tot_step5c_ii hM hG hs hT hn IH P h1 h2 hc1.1 hc1.2
  by_cases hc2 : w s(b₁, c₁) = 1 ∧ w s(d₁, a₁) = 1
  · exact tot_step5c_ii hM hG hs hT hn IH P.rotate h2 (Ne.symm h1) hc2.1 hc2.2
  refine tot_step5c_i hM hG hs hn IH P h1 h2 ?_ ?_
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

/-! ### Step 4: girth at least 5 -/

/-- **Step 4 of Theorem C**: no 3- or 4-cycles. At a vertex `v`, `2h(G) = ∑_{e ∋ v} h(G, e)`,
each term at most `pm(G - e) ≤ 2^((n-2)/3)` by B′; so `(2h)³ ≤ 27·2^(n-2) < 8·2^n`. -/
theorem tot_step4 (hB : ConsequenceB') {V : Type} [DecidableEq V] {w : Sym2 V → ℕ}
    {S : Finset V} (hG : IsCubicMG w S) (hs : IsSimpleMG w S) (hec : EC3 w S)
    (hT : TriFree w S)
    (h4 : ∀ a b c d : V, a ≠ c → b ≠ d → s(a, b) ∈ edges w S → s(b, c) ∈ edges w S →
      s(c, d) ∈ edges w S → s(d, a) ∉ edges w S) (hn : 2 ≤ S.card) :
    hcTot w S ^ 3 ≤ 2 ^ S.card := by
  obtain ⟨v, hv⟩ : S.Nonempty := card_pos.1 (by omega)
  obtain ⟨p, q, r, hpq, hpr, hqr, hnv⟩ := card_eq_three.1 (card_nbrs_of_simple hG hs hv)
  have hbound : ∀ t ∈ nbrs w S v, hcW w S s(v, t) ^ 3 ≤ 2 ^ (S.card - 2) := by
    intro t ht
    have he := mem_edges_of_nbrs hv ht
    have hNS : NoShortCycles (delEdge w s(v, t)) S :=
      ⟨fun a b c h1 h2 h3 => hT a b c (mem_edges_delEdge.1 h1).1 (mem_edges_delEdge.1 h2).1
          (mem_edges_delEdge.1 h3).1,
        fun a b c d hac hbd h1 h2 h3 h4' => h4 a b c d hac hbd (mem_edges_delEdge.1 h1).1
          (mem_edges_delEdge.1 h2).1 (mem_edges_delEdge.1 h3).1 (mem_edges_delEdge.1 h4').1⟩
    have hpm := hB V w S hG hs _ he (isConnMG_del hec _) hNS
    have hle := hcW_le_pm_del hs (fun u hu => card_edgesAt_of_simple hG hs hu) s(v, t)
    exact (cube_le_of_le hle).trans hpm
  have h2 := two_mul_hcTot_of_simple hs hv hnv hpq hpr hqr
  have hsum := add3_cube_le (hbound p (by rw [hnv]; simp)) (hbound q (by rw [hnv]; simp))
    (hbound r (by rw [hnv]; simp))
  rw [← h2, show (2 * hcTot w S) ^ 3 = 8 * hcTot w S ^ 3 by ring] at hsum
  have h5 : 4 * 2 ^ (S.card - 2) = 2 ^ S.card := by
    calc 4 * 2 ^ (S.card - 2) = 2 ^ (S.card - 2 + 2) := by ring
      _ = 2 ^ S.card := by rw [Nat.sub_add_cancel hn]
  omega

/-! ### The induction -/

/-- **One step of Theorem C** (`n ≥ 12`), given Theorem M, Consequence B′ and the induction
hypothesis below `n`. -/
theorem cstep (hM : TheoremM) (hB : ConsequenceB') {V : Type} [DecidableEq V]
    {w : Sym2 V → ℕ} {S : Finset V} (hG : IsCubicMG w S) (hs : IsSimpleMG w S)
    (hn : 12 ≤ S.card) (IH : CIH V S.card) : hcTot w S ^ 3 ≤ 2 ^ S.card := by
  -- Step 0: a bridge, or `G` disconnected
  by_cases h1 : ∃ K ⊆ S, ∃ a ∈ K, ∃ b ∈ S, b ∉ K ∧ (cross K (edges w S)).card ≤ 1
  · obtain ⟨K, hK, a, ha, b, hb, hbK, hc⟩ := h1
    rw [hcTot_eq_zero_of_cross_le_one hK ha hb hbK hc]
    simp
  -- Step 2: a 2-edge-cut; both cut edges are forced
  by_cases h2 : ∃ K ⊆ S, ∃ a ∈ K, ∃ b ∈ S, b ∉ K ∧ (cross K (edges w S)).card ≤ 2
  · obtain ⟨K, hK, a, ha, b, hb, hbK, hc⟩ := h2
    have hc2 : (cross K (edges w S)).card = 2 := by
      have : ¬ (cross K (edges w S)).card ≤ 1 := fun h => h1 ⟨K, hK, a, ha, b, hb, hbK, h⟩
      omega
    obtain ⟨f, g, -, hcr⟩ := card_eq_two.1 hc2
    have hf : f ∈ edges w S := (mem_cross.1 (by rw [hcr]; exact mem_insert_self f {g})).1
    rw [hcTot_eq_hcW_of_forced (hs f hf) fun C hC =>
      (hC.mem_of_cross_two hK ha hb hbK (by rw [hcr])).1]
    have := hM V w S hG f hf
    rw [bigN_of_simple hs] at this
    exact (cube_le_of_le this).trans (F_cube_le _)
  have hec : EC3 w S := by
    intro K hK a ha b hb hbK
    by_contra hlt
    exact h2 ⟨K, hK, a, ha, b, hb, hbK, by omega⟩
  -- Step 3: a triangle
  by_cases h3 : ∃ a b c, s(a, b) ∈ edges w S ∧ s(b, c) ∈ edges w S ∧ s(a, c) ∈ edges w S
  · obtain ⟨a, b, c, hab, hbc, hac⟩ := h3
    exact tot_step3 hG hs hec hn IH hab hbc hac
  have hT : TriFree w S := fun a b c hab hbc hca => h3 ⟨a, b, c, hab, hbc, edge_swap hca⟩
  -- Step 5: a 4-cycle
  by_cases h5 : ∃ a b c d, a ≠ c ∧ b ≠ d ∧ s(a, b) ∈ edges w S ∧ s(b, c) ∈ edges w S ∧
      s(c, d) ∈ edges w S ∧ s(d, a) ∈ edges w S
  · obtain ⟨a, b, c, d, hac, hbd, eab, ebc, ecd, eda⟩ := h5
    exact tot_step5 hM hG hs hec hT hn IH hac hbd eab ebc ecd eda
  -- Step 4: girth at least 5
  exact tot_step4 hB hG hs hec hT
    (fun a b c d hac hbd eab ebc ecd eda => h5 ⟨a, b, c, d, hac, hbd, eab, ebc, ecd, eda⟩)
    (by omega)

/-- **Theorem C on the proof layer**, from Theorem M and Consequence B′. -/
theorem theoremCInt_of (hM : TheoremM) (hB : ConsequenceB') : TheoremCInt := by
  intro V _ w S hG hs
  induction' hn : S.card using Nat.strong_induction_on with n ih generalizing w S
  rcases Nat.lt_or_ge n 12 with hlt | hge
  · have h1 := two_mul_hcTot_le hM hG hs
    have h2 := even_card_of_simple hG hs
    rw [hn] at h1 h2
    exact small_case (by omega) h2 h1
  · have := cstep hM hB hG hs (by omega)
      (fun w' S' h1 h2 h3 => ih S'.card (hn ▸ h3) w' S' h1 h2 rfl)
    rw [hn] at this
    rwa [Uc_eq (by omega) (by omega) (by omega)]

/-- **Theorem C on the proof layer from Consequence B′.** -/
theorem theoremCInt_of_B' (hB : ConsequenceB') : TheoremCInt :=
  theoremCInt_of (theoremM_of_B' hB) hB

/-- The 0-1 multiplicity of a Mathlib graph is simple. -/
theorem isSimpleMG_wOf {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : IsSimpleMG (wOf G) univ := fun p hp => by
  rw [edges_wOf] at hp
  exact wOf_of_mem G hp

/-- **Theorem C** (paper Theorem 3, `proof.md` Theorem C) **from Consequence B′**: a simple cubic
graph on `n ∉ {4, 6, 10}` vertices has `h(G)³ ≤ 2^n`, i.e. `h(G) ≤ 2^(n/3)`. -/
theorem theoremC_of_B' (hB : ConsequenceB') : TheoremC := by
  intro V _ G hG h4 h6 h10
  classical
  have := theoremCInt_of_B' hB V (wOf G) univ (isCubicMG_wOf G hG) (isSimpleMG_wOf G)
  rwa [hcTot_wOf, card_univ, Uc_eq h4 h6 h10] at this

/-- Theorem C with the real exponent of the paper: `h(G) ≤ 2^(n/3)`. -/
theorem theoremC_real_of_B' (hB : ConsequenceB') (V : Type) [Fintype V] (G : SimpleGraph V)
    (hG : IsCubic G) (h4 : Fintype.card V ≠ 4) (h6 : Fintype.card V ≠ 6)
    (h10 : Fintype.card V ≠ 10) :
    (hcCount G : ℝ) ≤ (2 : ℝ) ^ ((Fintype.card V : ℝ) / 3) :=
  (totalCount_real_iff V G).1 (theoremC_of_B' hB V G hG h4 h6 h10)

/-- **The internal bound for every order**: `h³ ≤ U(n)³`, including `n = 4, 6, 10`. -/
theorem hcCount_cube_le_Uc_of_B' (hB : ConsequenceB') (V : Type) [Fintype V] (G : SimpleGraph V)
    (hG : IsCubic G) : hcCount G ^ 3 ≤ Uc (Fintype.card V) := by
  classical
  have := theoremCInt_of_B' hB V (wOf G) univ (isCubicMG_wOf G hG) (isSimpleMG_wOf G)
  rwa [hcTot_wOf, card_univ] at this

end Eppstein
