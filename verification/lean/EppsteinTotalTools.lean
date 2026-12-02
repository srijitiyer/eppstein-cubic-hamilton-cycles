import EppsteinMFinal

/-!
# Tools for Theorem C, the total count (Milestone 6)

`proof.md` Part C bounds `h(G)`, the total number of Hamilton cycles, by rerunning the Part B
induction without a pinned edge. This file collects the facts that turn the pinned bounds of
Theorem M into total bounds, and the arithmetic of the bound `U(m)`.

* **Totals through a forced edge** (`hcTot_eq_hcW_of_forced`): if every Hamilton cycle uses an edge
  `f` of weight 1, then `h(G) = h(G, f)`. Two cases of Part C are of this kind:
  * a cubic multigraph with a digon `uv` (`proof.md` Part C, fact (D)): the single edge `ux` at the
    digon is forced, so `h(G) = h(G, ux) ≤ F(N)` by Theorem M (`hcTot_le_of_digon`);
  * a 2-edge-cut (fact (2)): both cut edges are forced, so `h(G) = h(G, f) ≤ F(n)`.
* **Double counting at a vertex** (`two_mul_hcTot_of_simple`): in a simple graph,
  `2·h(G) = h(G, e₁) + h(G, e₂) + h(G, e₃)` for the three edges at any vertex. This gives
  Corollary 2 inside the proof layer (`two_mul_hcTot_le`), and Step 4 of Part C.
* **Parity** (`even_card_of_simple`): a simple cubic multigraph has an even number of vertices.
* **The bound `U(m)` in cube form** (`Uc`): `U(4) = 3`, `U(6) = 6`, `U(10) = 12` and `U(m) = 2^(m/3)`
  otherwise, so that `h ≤ U(m)` is `h³ ≤ Uc m`. The base cases `n ≤ 10` (`small_case`) follow from
  Corollary 2 and parity alone.
* **Cube arithmetic** (`add_cube_le`, `add3_cube_le`, `F_cube_le`): `x³, y³ ≤ T` gives
  `(x + y)³ ≤ 8T`, and three terms give `27T`.
-/

set_option linter.unusedSectionVars false

namespace Eppstein

open Finset

variable {V : Type*} [DecidableEq V] {w : Sym2 V → ℕ} {S : Finset V}

/-! ### Totals through a forced edge -/

/-- **A forced edge of weight 1**: if every Hamilton cycle uses `f` and `w f = 1`, then
`h(G) = h(G, f)`. -/
theorem hcTot_eq_hcW_of_forced {f : Sym2 V} (hf : w f = 1) (h : ∀ C, IsHC w S C → f ∈ C) :
    hcTot w S = hcW w S f := by
  classical
  rw [hcTot, hcW, filter_true_of_mem fun C hC => h C (mem_hcSet.1 hC)]
  refine sum_congr rfl fun C hC => ?_
  rw [← mul_prod_erase C (fun p => w p) (h C (mem_hcSet.1 hC)), hf, one_mul]

/-- In a simple multigraph, `h(G)` is the number of Hamilton cycles. -/
theorem hcTot_eq_card_of_simple (hs : IsSimpleMG w S) : hcTot w S = (hcSet w S).card := by
  rw [hcTot, card_eq_sum_ones]
  exact sum_congr rfl fun C hC => prod_eq_one fun p hp => hs p ((mem_hcSet.1 hC).subset hp)

/-- In a simple multigraph, `h(G, e)` is the number of Hamilton cycles through `e`. -/
theorem hcW_eq_card_of_simple (hs : IsSimpleMG w S) (e : Sym2 V) :
    hcW w S e = ((hcSet w S).filter (e ∈ ·)).card := by
  rw [hcW, card_eq_sum_ones]
  exact sum_congr rfl fun C hC => prod_eq_one fun p hp =>
    hs p ((mem_hcSet.1 (mem_filter.1 hC).1).subset (mem_of_mem_erase hp))

/-- **Double counting at a vertex**: in a simple graph every Hamilton cycle uses exactly two of
the three edges at `v`, so `2·h(G) = h(G, vp) + h(G, vq) + h(G, vr)`. -/
theorem two_mul_hcTot_of_simple (hs : IsSimpleMG w S) {v p q r : V} (hv : v ∈ S)
    (hn : nbrs w S v = {p, q, r}) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    2 * hcTot w S = hcW w S s(v, p) + hcW w S s(v, q) + hcW w S s(v, r) := by
  classical
  rw [hcW_eq_card_of_simple hs, hcW_eq_card_of_simple hs, hcW_eq_card_of_simple hs,
    hcTot_eq_card_of_simple hs, card_filter, card_filter, card_filter, ← sum_add_distrib,
    ← sum_add_distrib, card_eq_sum_ones, mul_sum]
  refine sum_congr rfl fun C hC => ?_
  rcases (mem_hcSet.1 hC).two_of_three hv hn hpq hpr hqr with
    ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> simp [h1, h2, h3]

/-- A graph with no vertices has no Hamilton cycle. -/
theorem hcTot_empty (w : Sym2 V → ℕ) : hcTot w (∅ : Finset V) = 0 := by
  classical
  rw [hcTot]
  refine sum_eq_zero fun C hC => ?_
  exact absurd (mem_hcSet.1 hC).2.1 (by simp)

/-- The induction hypothesis of Theorem M holds at every order once Theorem M is known. -/
theorem mih_of_theoremM (hM : TheoremM) (V : Type) [DecidableEq V] (n : ℕ) : MIH V n :=
  fun w' S' e' h1 h2 _ => hM V w' S' h1 e' h2

/-! ### Digons: `proof.md` Part C, fact (D) -/

/-- **Fact (D)**: a cubic multigraph with a digon `uv` has `h(G) ≤ F(N)`. The single edge `ux` at
`u` is in every Hamilton cycle, so `h(G) = h(G, ux)`, and Theorem M applies. -/
theorem hcTot_le_of_digon (hM : TheoremM) {V : Type} [DecidableEq V] {w : Sym2 V → ℕ}
    {S : Finset V} (hG : IsCubicMG w S) {u v : V} (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v)
    (h2 : w s(u, v) = 2) : hcTot w S ≤ F (bigN w S) := by
  obtain ⟨x, hxS, hxu, -, wux, nu⟩ := digon_nbrs hG hu hv huv h2
  rw [hcTot_eq_hcW_of_forced wux fun C hC => (hC.forced hu nu).2]
  exact hM V w S hG _ (mk_mem_edges.2 ⟨hu, hxS, by omega, Ne.symm hxu⟩)

/-- Fact (D) for any multigraph with at least one digon. -/
theorem hcTot_le_of_digons_ne (hM : TheoremM) {V : Type} [DecidableEq V] {w : Sym2 V → ℕ}
    {S : Finset V} (hG : IsCubicMG w S) (hd : digons w S ≠ ∅) : hcTot w S ≤ F (bigN w S) := by
  obtain ⟨p, hp⟩ := nonempty_iff_ne_empty.2 hd
  obtain ⟨hpE, hp2⟩ := mem_filter.1 hp
  induction p using Sym2.ind with
  | h u v =>
    obtain ⟨hu, hv, -, huv⟩ := mk_mem_edges.1 hpE
    exact hcTot_le_of_digon hM hG hu hv huv hp2

/-! ### Corollary 2 inside the proof layer, and parity -/

/-- **Corollary 2** for simple cubic multigraphs: `2·h(G) ≤ 3·F(n)`. -/
theorem two_mul_hcTot_le (hM : TheoremM) {V : Type} [DecidableEq V] {w : Sym2 V → ℕ}
    {S : Finset V} (hG : IsCubicMG w S) (hs : IsSimpleMG w S) : 2 * hcTot w S ≤ 3 * F S.card := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · rw [hcTot_empty]; exact Nat.zero_le _
  obtain ⟨p, q, r, hpq, hpr, hqr, hn⟩ := card_eq_three.1 (card_nbrs_of_simple hG hs hv)
  have hb : ∀ t ∈ nbrs w S v, hcW w S s(v, t) ≤ F S.card := fun t ht => by
    have := hM V w S hG _ (mem_edges_of_nbrs hv ht)
    rwa [bigN_of_simple hs] at this
  rw [two_mul_hcTot_of_simple hs hv hn hpq hpr hqr]
  have := hb p (by rw [hn]; simp)
  have := hb q (by rw [hn]; simp)
  have := hb r (by rw [hn]; simp)
  omega

/-- **A simple cubic multigraph has an even number of vertices** (handshake: `3n = 2|E|`). -/
theorem even_card_of_simple (hG : IsCubicMG w S) (hs : IsSimpleMG w S) : Even S.card := by
  have h := sum_card_edgesAt S (edges w S)
  rw [sum_congr rfl fun v hv => card_edgesAt_of_simple hG hs hv, sum_const, smul_eq_mul] at h
  have h2 : ∀ p ∈ edges w S, (S.filter (· ∈ p)).card = 2 := by
    intro p hp
    induction p using Sym2.ind with
    | h a b =>
      obtain ⟨ha, hb, -, hab⟩ := mk_mem_edges.1 hp
      rw [card_filter_mk S hab, if_pos ha, if_pos hb]
  rw [sum_congr rfl h2, sum_const, smul_eq_mul] at h
  exact Nat.even_iff.2 (by omega)

/-! ### Arithmetic -/

/-- `F(n)³ ≤ 2^n`. -/
theorem F_cube_le (n : ℕ) : F n ^ 3 ≤ 2 ^ n := by
  unfold F
  rw [← pow_mul]
  exact Nat.pow_le_pow_right two_pos (Nat.div_mul_le_self n 3)

theorem cube_le_of_le {x y : ℕ} (h : x ≤ y) : x ^ 3 ≤ y ^ 3 := Nat.pow_le_pow_left h 3

/-- `x³, y³ ≤ T` gives `(x + y)³ ≤ 8T`. -/
theorem add_cube_le {x y T : ℕ} (hx : x ^ 3 ≤ T) (hy : y ^ 3 ≤ T) : (x + y) ^ 3 ≤ 8 * T := by
  rcases le_total x y with h | h
  · calc (x + y) ^ 3 ≤ (2 * y) ^ 3 := cube_le_of_le (by omega)
      _ = 8 * y ^ 3 := by ring
      _ ≤ 8 * T := by omega
  · calc (x + y) ^ 3 ≤ (2 * x) ^ 3 := cube_le_of_le (by omega)
      _ = 8 * x ^ 3 := by ring
      _ ≤ 8 * T := by omega

/-- `x³, y³, z³ ≤ T` gives `(x + y + z)³ ≤ 27T`. -/
theorem add3_cube_le {x y z T : ℕ} (hx : x ^ 3 ≤ T) (hy : y ^ 3 ≤ T) (hz : z ^ 3 ≤ T) :
    (x + y + z) ^ 3 ≤ 27 * T := by
  have hm : ∀ t, t = x ∨ t = y ∨ t = z → t ≤ max x (max y z) := by
    rintro t (rfl | rfl | rfl)
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  have hM : (max x (max y z)) ^ 3 ≤ T := by
    rcases le_total x (max y z) with h | h
    · rw [max_eq_right h]
      rcases le_total y z with h' | h'
      · rw [max_eq_right h']; exact hz
      · rw [max_eq_left h']; exact hy
    · rw [max_eq_left h]; exact hx
  calc (x + y + z) ^ 3 ≤ (3 * max x (max y z)) ^ 3 := by
        refine cube_le_of_le ?_
        have := hm x (Or.inl rfl)
        have := hm y (Or.inr (Or.inl rfl))
        have := hm z (Or.inr (Or.inr rfl))
        omega
    _ = 27 * (max x (max y z)) ^ 3 := by ring
    _ ≤ 27 * T := by omega

/-- **The bound `U(m)` of Theorem C in cube form**: `h ≤ U(m)` is `h³ ≤ Uc m`, with `U(4) = 3`,
`U(6) = 6`, `U(10) = 12` and `U(m) = 2^(m/3)` otherwise. -/
def Uc (m : ℕ) : ℕ := if m = 4 then 27 else if m = 6 then 216 else if m = 10 then 1728 else 2 ^ m

theorem Uc_eq {m : ℕ} (h4 : m ≠ 4) (h6 : m ≠ 6) (h10 : m ≠ 10) : Uc m = 2 ^ m := by
  simp [Uc, h4, h6, h10]

/-- `U(m)³ ≤ 2^(m+1)` for `m ≥ 8` (the case `m = 10` is `1728 ≤ 2048`). -/
theorem Uc_le_succ {m : ℕ} (hm : 8 ≤ m) : Uc m ≤ 2 ^ (m + 1) := by
  by_cases h10 : m = 10
  · subst h10; decide
  · rw [Uc_eq (by omega) (by omega) h10, pow_succ]
    omega

/-- `U(m)³ ≤ 2^(m+2)` for `m ≥ 10` (the case `m = 10` is `1728 ≤ 4096`). -/
theorem Uc_le_add_two {m : ℕ} (hm : 8 ≤ m) : Uc m ≤ 2 ^ (m + 2) :=
  (Uc_le_succ hm).trans (Nat.pow_le_pow_right two_pos (by omega))

/-- **The base cases `n ≤ 11`**: Corollary 2 and parity give `h ≤ U(n)`. -/
theorem small_case {n h : ℕ} (hn : n ≤ 11) (he : Even n) (hh : 2 * h ≤ 3 * F n) :
    h ^ 3 ≤ Uc n := by
  have h1 : h ≤ 3 * F n / 2 := by omega
  refine (cube_le_of_le h1).trans ?_
  obtain ⟨k, rfl⟩ := he
  have hk : k ≤ 5 := by omega
  interval_cases k <;> decide

/-! ### 3-edge-connectivity -/

/-- In a 3-edge-connected graph, a vertex set left by at most two edges contains `S`. -/
theorem EC3.card_le (hec : EC3 w S) {K : Finset V} (hK : K ⊆ S) {a : V} (ha : a ∈ K)
    (h : (cross K (edges w S)).card ≤ 2) : S.card ≤ K.card :=
  card_le_card fun _ hb => hec.mem hK ha h hb

end Eppstein
