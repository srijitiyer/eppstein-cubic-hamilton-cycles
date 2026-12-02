import EppsteinPartE
import EppsteinBase16
import EppsteinTotalFinal
import EppsteinMain

/-!
# Theorem D3 and the exact maximum `E(n) = 2^⌊n/3⌋` (Milestone 9)

`proof.md` Theorem D3 and Part E, paper Theorems 14 and 18. For every simple cubic graph on
`n ≥ 16` vertices, `h(G) ≤ 2^⌊n/3⌋` (`theoremEInt_of_excess`), given the excess-case bound of
Milestone 8 as a hypothesis (`ExcessBound`). With the necklaces of Proposition D1 this is
`ExactMaximum` (`exactMaximum_of_excess`).

**The induction** (`estep`, strong induction on even `n ≥ 16`; `F(m) = 2^⌊m/3⌋`). The induction
hypothesis covers `16 ≤ m < n`; below 16 only `E(12) ≤ 16` and `E(14) ≤ 25` are used, both from
Theorem C (`exact_small_le`). The steps are those of Theorem C (`EppsteinTotal`) with the exact
bound:
* **Step 0**: a set left by at most one edge: `h = 0`.
* **Step 2**: a 2-edge-cut: both cut edges are forced, `h(G) = h(G, f) ≤ F(n)` by Theorem M.
* **Step 3**: a triangle: `h(G) = h(G/T)`, `G/T` simple cubic on `n − 2` vertices.
* **Step 5**: a 4-cycle: 5a is excluded (`K₃,₃`); 5b `h = 2h(G') ≤ 2F(n − 3) = F(n)`; 5c(i)
  `h ≤ h(G₁) + h(G₂) ≤ 2F(n − 3) = F(n)` (each part by the induction hypothesis or fact (D));
  5c(ii) as in Theorem C.
* **Step 4** (3-edge-connected, girth at least 5; `exact_step4`), by `n mod 3`:
  * `r = 0`: Theorem C (`h³ ≤ 2^n`);
  * `r = 1`: `n = 16` is the base case `base16` (`EppsteinBase16`); for `n ≥ 22`, Lemma D2 at any
    edge gives `h ≤ 2F(n − 2) = F(n)`;
  * `r = 2`: Part E (`partE_step`, with `E(n − 4) ≤ F(n − 4)` from the induction hypothesis), and
    `ExcessBound` for the excess configurations (`n ≡ 2 (mod 6)`, `n ≥ 20`).

So the base cases `n = 18` (`r = 0`), `n = 20` (`r = 2`) and `n = 22` (`r = 1`) need nothing beyond
the induction; only `n = 16` needs its own argument. No exhaustive enumeration is used.
-/

set_option linter.unusedSectionVars false

namespace Eppstein

open Finset

/-! ### The statements -/

/-- **The excess-case bound** of Part E (`proof.md` E6 and the `n = 20` check), proved in
Milestone 8 (`EppsteinExcess.excess_hcTot_le`); a hypothesis here. -/
def ExcessBound : Prop :=
  ∀ (V : Type) [DecidableEq V] (w : Sym2 V → ℕ) (T : Finset V), IsCubicMG w T → IsSimpleMG w T →
    EC3 w T → GirthGe 5 w T → T.card % 6 = 2 → 20 ≤ T.card → ExcessFrame w T →
      hcTot w T ≤ 2 ^ (T.card / 3)

/-- **Theorem E on the proof layer**: every simple cubic multigraph on `n ≥ 16` vertices has
`h ≤ 2^⌊n/3⌋`. -/
def TheoremEInt : Prop :=
  ∀ (V : Type) [DecidableEq V] (w : Sym2 V → ℕ) (S : Finset V), IsCubicMG w S → IsSimpleMG w S →
    16 ≤ S.card → hcTot w S ≤ 2 ^ (S.card / 3)

/-- The induction hypothesis of Theorem E below `n`, on the ambient type `V`. -/
def EIH (V : Type) [DecidableEq V] (n : ℕ) : Prop :=
  ∀ (w' : Sym2 V → ℕ) (S' : Finset V), IsCubicMG w' S' → IsSimpleMG w' S' → S'.card < n →
    16 ≤ S'.card → hcTot w' S' ≤ 2 ^ (S'.card / 3)

/-! ### Reduced graphs -/

/-- **Smaller simple cubic graphs** with at least 12 vertices: `h ≤ 2^⌊(m+1)/3⌋`, by the
induction hypothesis for `m ≥ 16` and by Theorem C for `m = 12, 14` (`h ≤ 16`, `h ≤ 25 ≤ 32`). -/
theorem exact_small_le {V : Type} [DecidableEq V] {n : ℕ} (IH : EIH V n) {w' : Sym2 V → ℕ}
    {S' : Finset V} (hG' : IsCubicMG w' S') (hs' : IsSimpleMG w' S') (hlt : S'.card < n)
    (h12 : 12 ≤ S'.card) : hcTot w' S' ≤ 2 ^ ((S'.card + 1) / 3) := by
  by_cases h16 : 16 ≤ S'.card
  · exact (IH w' S' hG' hs' hlt h16).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  · have hc := theoremCInt_of_B' consequenceB' V w' S' hG' hs'
    obtain ⟨k, hk⟩ := even_card_of_simple hG' hs'
    rw [Uc_eq (by omega) (by omega) (by omega)] at hc
    have := le_F_of_cube (n := S'.card + 2) (by rw [Nat.add_sub_cancel]; exact hc)
    unfold F at this
    rwa [show (S'.card + 2) / 3 = (S'.card + 1) / 3 by omega] at this

/-- **The reduced graphs of 5c**: on `n − 4` vertices with `N ≤ n − 3`, `h ≤ F(n − 3)`: by
`exact_small_le` if simple, by fact (D) if there is a digon. -/
theorem exact_reduced_le (hM : TheoremM) {V : Type} [DecidableEq V] {n : ℕ} (hn : 16 ≤ n)
    (IH : EIH V n) {w' : Sym2 V → ℕ} {S' : Finset V} (hG' : IsCubicMG w' S')
    (hcard : S'.card + 4 = n) (hN : bigN w' S' ≤ n - 3) : hcTot w' S' ≤ F (n - 3) := by
  by_cases hd : digons w' S' = ∅
  · have hs' := isSimpleMG_of_digons hG' hd
    refine (exact_small_le IH hG' hs' (by omega) (by omega)).trans (le_of_eq ?_)
    unfold F
    congr 1
    omega
  · exact (hcTot_le_of_digons_ne hM hG' hd).trans (F_mono hN)

/-- Two bounds `F(n − 3)` on the parts of a sum give `F(n)`. -/
theorem exact_sum_le {h h₁ h₂ n : ℕ} (hle : h ≤ h₁ + h₂) (e1 : h₁ ≤ F (n - 3))
    (e2 : h₂ ≤ F (n - 3)) (hn : 3 ≤ n) : h ≤ 2 ^ (n / 3) := by
  have := two_mul_F_sub n hn
  unfold F at this e1 e2
  omega

/-! ### Step 3: triangles -/

/-- **Step 3 of Theorem E**: a triangle gives `h(G) = h(G/T) ≤ 2^⌊(n−1)/3⌋ ≤ 2^⌊n/3⌋`. -/
theorem exact_step3 {V : Type} [DecidableEq V] {w : Sym2 V → ℕ} {S : Finset V}
    (hG : IsCubicMG w S) (hs : IsSimpleMG w S) (hec : EC3 w S) (hn : 16 ≤ S.card)
    (IH : EIH V S.card) {a b c : V} (hab : s(a, b) ∈ edges w S) (hbc : s(b, c) ∈ edges w S)
    (hac : s(a, c) ∈ edges w S) : hcTot w S ≤ 2 ^ (S.card / 3) := by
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
  exact (exact_small_le IH hcub hs' (by omega) (by omega)).trans
    (Nat.pow_le_pow_right (by norm_num) (by omega))

/-! ### Step 5: 4-cycles -/

/-- **Step 5b of Theorem E**: `h(G) = 2h(G')`, `G'` simple cubic on `n − 4` vertices. -/
theorem exact_step5b {V : Type} [DecidableEq V] {w : Sym2 V → ℕ} {S : Finset V}
    (hG : IsCubicMG w S) (hs : IsSimpleMG w S) (hec : EC3 w S) (hn : 16 ≤ S.card)
    (IH : EIH V S.card) {a b c d z b₁ d₁ : V} (P : SqPorts w S a b c d z b₁ z d₁)
    (hbd₁ : b₁ ≠ d₁) : hcTot w S ≤ 2 ^ (S.card / 3) := by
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
  have e1 := exact_small_le IH hcub hs' P.card_lt (by omega)
  calc 2 * hcTot (sqW w z b₁ d₁) (sqS S a b c d)
      ≤ 2 * 2 ^ (((sqS S a b c d).card + 1) / 3) := Nat.mul_le_mul_left 2 e1
    _ = 2 ^ (((sqS S a b c d).card + 1) / 3 + 1) := by ring
    _ ≤ 2 ^ (S.card / 3) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- **Step 5c(i) of Theorem E**: no two opposite sides covered; `h(G) ≤ h(G₁) + h(G₂)` with each
part at most `F(n − 3)`. -/
theorem exact_step5c_i (hM : TheoremM) {V : Type} [DecidableEq V] {w : Sym2 V → ℕ}
    {S : Finset V} (hG : IsCubicMG w S) (hs : IsSimpleMG w S) (hn : 16 ≤ S.card)
    (IH : EIH V S.card) {a b c d a₁ b₁ c₁ d₁ : V} (P : SqPorts w S a b c d a₁ b₁ c₁ d₁)
    (hac₁ : a₁ ≠ c₁) (hbd₁ : b₁ ≠ d₁) (h13 : w s(a₁, b₁) = 0 ∨ w s(c₁, d₁) = 0)
    (h24 : w s(b₁, c₁) = 0 ∨ w s(d₁, a₁) = 0) : hcTot w S ≤ 2 ^ (S.card / 3) := by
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
  have e1 := exact_reduced_le hM hn IH (sq1_cubic hG hs P hac₁ hbd₁) h3 hN1
  have e2 := exact_reduced_le hM hn IH (sq2_cubic hG hs P hac₁ hbd₁) h3 hN2
  exact exact_sum_le (sq5cHyp_of hs P hac₁ hbd₁).hcTot_le e1 e2 (by omega)

/-- **5c(ii), `a'' ∼ b''`**: in `G₁` the digon `a'b'` has adjacent outer neighbours, and its
forced edge gives `h(G₁) ≤ F(n − 3)` (Step 1). -/
theorem exact_step5c_good (hM : TheoremM) {V : Type} [DecidableEq V] {w : Sym2 V → ℕ}
    {S : Finset V} (hG : IsCubicMG w S) (hs : IsSimpleMG w S) (hT : TriFree w S)
    (hn : 16 ≤ S.card) (IH : EIH V S.card)
    {a b c d a₁ b₁ c₁ d₁ x y : V} (P : SqPorts w S a b c d a₁ b₁ c₁ d₁) (hac₁ : a₁ ≠ c₁)
    (hbd₁ : b₁ ≠ d₁) (hab₁ : w s(a₁, b₁) = 1) (hcd₁ : w s(c₁, d₁) = 1)
    (hnot4 : ¬(w s(b₁, c₁) = 1 ∧ w s(d₁, a₁) = 1)) (hnotW : ¬(w s(a₁, c₁) = 1 ∧ w s(b₁, d₁) = 1))
    (hx : x ∈ nbrs w S a₁) (hxa : x ≠ a) (hxb₁ : x ≠ b₁) (nx : nbrs w S a₁ = {a, b₁, x})
    (hy : y ∈ nbrs w S b₁) (hyb : y ≠ b) (hya₁ : y ≠ a₁) (ny : nbrs w S b₁ = {b, a₁, y})
    (hxy : w s(x, y) = 1) : hcTot w S ≤ 2 ^ (S.card / 3) := by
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
    have e1 : (if w s(a₁, b₁) = 1 then 1 else 0) ≤ 1 := by simp [hab₁]
    have e2 : (if w s(c₁, d₁) = 1 then 1 else 0) ≤ 1 := by simp [hcd₁]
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
  have e2 := exact_reduced_le hM hn IH (sq2_cubic hG hs P hac₁ hbd₁) h3 hN2
  exact exact_sum_le (sq5cHyp_of hs P hac₁ hbd₁).hcTot_le e1 e2 (by omega)

/-- **5c(ii), neither end extends**: the end square `a' b' b a` falls under 5c(i). -/
theorem exact_step5c_end (hM : TheoremM) {V : Type} [DecidableEq V] {w : Sym2 V → ℕ}
    {S : Finset V} (hG : IsCubicMG w S) (hs : IsSimpleMG w S) (hT : TriFree w S)
    (hn : 16 ≤ S.card) (IH : EIH V S.card)
    {a b c d a₁ b₁ c₁ d₁ x y : V} (P : SqPorts w S a b c d a₁ b₁ c₁ d₁) (hac₁ : a₁ ≠ c₁)
    (hbd₁ : b₁ ≠ d₁) (hab₁ : w s(a₁, b₁) = 1) (hnot4 : ¬(w s(b₁, c₁) = 1 ∧ w s(d₁, a₁) = 1))
    (hx : x ∈ nbrs w S a₁) (hxa : x ≠ a) (hxb₁ : x ≠ b₁) (nx : nbrs w S a₁ = {a, b₁, x})
    (hy : y ∈ nbrs w S b₁) (hyb : y ≠ b) (hya₁ : y ≠ a₁) (ny : nbrs w S b₁ = {b, a₁, y})
    (hxy : w s(x, y) = 0) : hcTot w S ≤ 2 ^ (S.card / 3) := by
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
  refine exact_step5c_i hM hG hs hn IH P' hxc hyd (Or.inl hxy) ?_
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

/-- **Step 5c(ii) of Theorem E**: two opposite sides covered. -/
theorem exact_step5c_ii (hM : TheoremM) {V : Type} [DecidableEq V] {w : Sym2 V → ℕ}
    {S : Finset V} (hG : IsCubicMG w S) (hs : IsSimpleMG w S) (hT : TriFree w S)
    (hn : 16 ≤ S.card) (IH : EIH V S.card)
    {a b c d a₁ b₁ c₁ d₁ : V} (P : SqPorts w S a b c d a₁ b₁ c₁ d₁) (hac₁ : a₁ ≠ c₁)
    (hbd₁ : b₁ ≠ d₁) (hab₁ : w s(a₁, b₁) = 1) (hcd₁ : w s(c₁, d₁) = 1) :
    hcTot w S ≤ 2 ^ (S.card / 3) := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := P.dist4
  obtain ⟨p1, p2, p3, p4⟩ := P.pa
  obtain ⟨q1, q2, q3, q4⟩ := P.pb
  obtain ⟨r1, r2, r3, r4⟩ := P.pc
  obtain ⟨s1, s2, s3, s4⟩ := P.pd
  have ab := P.hab; have bc := P.hbc; have cd := P.hcd; have da := P.hda
  have hnd8 : [a, b, c, d, a₁, b₁, c₁, d₁].Nodup := by nodup_tac
  have hpow : 32 ≤ 2 ^ (S.card / 3) :=
    le_trans (by norm_num) (Nat.pow_le_pow_right two_pos (show 5 ≤ S.card / 3 by omega))
  have hsmall : ∀ (B : ℕ), B ≤ 4 → (∀ e, hcW w S e ≤ B) → hcTot w S ≤ 2 ^ (S.card / 3) := by
    intro B hB4 hB
    have := tot_le_of_hcW_le hs P.ha P.na hbd (Ne.symm p2) (Ne.symm p4) hB
    omega
  have nab : b₁ ∈ nbrs w S a₁ := nbr_of_w P.hb₁ P.hab hab₁
  have nba : a₁ ∈ nbrs w S b₁ := mem_nbrs_symm P.ha₁ nab
  have ncd : d₁ ∈ nbrs w S c₁ := nbr_of_w P.hd₁ P.hcd hcd₁
  have ndc : c₁ ∈ nbrs w S d₁ := mem_nbrs_symm P.hc₁ ncd
  -- all four sides covered: the cube
  by_cases h4 : w s(b₁, c₁) = 1 ∧ w s(d₁, a₁) = 1
  · have nbc : c₁ ∈ nbrs w S b₁ := nbr_of_w P.hc₁ P.hbc h4.1
    have nda : a₁ ∈ nbrs w S d₁ := nbr_of_w P.ha₁ P.hda h4.2
    exact hsmall 4 le_rfl fun e => hcW_le_cube hs P.ha P.hb P.hc P.hd P.ha₁ P.hb₁ P.hc₁ P.hd₁
      hnd8 P.na P.nb P.nc P.ndd
      (nbrs3 hG hs P.ha₁ P.a_a₁ nab (mem_nbrs_symm P.hd₁ nda) (Ne.symm q1) (Ne.symm s1) hbd₁)
      (nbrs3 hG hs P.hb₁ P.b_b₁ nba nbc (Ne.symm p2) (Ne.symm r2) hac₁)
      (nbrs3 hG hs P.hc₁ P.c_c₁ (mem_nbrs_symm P.hb₁ nbc) ncd (Ne.symm q3) (Ne.symm s3) hbd₁)
      (nbrs3 hG hs P.hd₁ P.d_d₁ ndc nda (Ne.symm r4) (Ne.symm p4) (Ne.symm hac₁)) e
  -- `a' ∼ c'` and `b' ∼ d'`: the Wagner graph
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
  · exact exact_step5c_good hM hG hs hT hn IH P hac₁ hbd₁ hab₁ hcd₁ h4 hW hx hxa hxb₁ nx hy hyb
      hya₁ ny g1
  by_cases g2 : w s(x', y') = 1
  · exact exact_step5c_good hM hG hs hT hn IH PP (Ne.symm hac₁) (Ne.symm hbd₁) hcd₁ hab₁ h4' hW'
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
  exact exact_step5c_end hM hG hs hT hn IH P hac₁ hbd₁ hab₁ h4 hx hxa hxb₁ nx hy hyb hya₁ ny g1'

/-- **Step 5 of Theorem E**: any 4-cycle `abcd` (3-edge-connected, triangle-free, `n ≥ 16`). -/
theorem exact_step5 (hM : TheoremM) {V : Type} [DecidableEq V] {w : Sym2 V → ℕ} {S : Finset V}
    (hG : IsCubicMG w S) (hs : IsSimpleMG w S) (hec : EC3 w S) (hT : TriFree w S)
    (hn : 16 ≤ S.card) (IH : EIH V S.card) {a b c d : V} (hac : a ≠ c) (hbd : b ≠ d)
    (eab : s(a, b) ∈ edges w S) (ebc : s(b, c) ∈ edges w S) (ecd : s(c, d) ∈ edges w S)
    (eda : s(d, a) ∈ edges w S) : hcTot w S ≤ 2 ^ (S.card / 3) := by
  obtain ⟨a₁, b₁, c₁, d₁, P⟩ := sqPorts_of hG hs hT hac hbd eab ebc ecd eda
  by_cases h1 : a₁ = c₁ <;> by_cases h2 : b₁ = d₁
  · subst h1 h2
    have := k33_card_le hG hs hec P
    omega
  · subst h1
    exact exact_step5b hG hs hec hn IH P h2
  · subst h2
    exact exact_step5b hG hs hec hn IH P.rotate (Ne.symm h1)
  -- 5c: four distinct ports
  by_cases hc1 : w s(a₁, b₁) = 1 ∧ w s(c₁, d₁) = 1
  · exact exact_step5c_ii hM hG hs hT hn IH P h1 h2 hc1.1 hc1.2
  by_cases hc2 : w s(b₁, c₁) = 1 ∧ w s(d₁, a₁) = 1
  · exact exact_step5c_ii hM hG hs hT hn IH P.rotate h2 (Ne.symm h1) hc2.1 hc2.2
  refine exact_step5c_i hM hG hs hn IH P h1 h2 ?_ ?_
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

/-! ### Step 4: 3-edge-connected, girth at least 5 -/

/-- No triangles and no 4-cycles is **girth at least 5**. -/
theorem girthGe5_of_noShort {V : Type*} [DecidableEq V] {w : Sym2 V → ℕ} {S : Finset V}
    (hT : TriFree w S)
    (h4 : ∀ a b c d : V, a ≠ c → b ≠ d → s(a, b) ∈ edges w S → s(b, c) ∈ edges w S →
      s(c, d) ∈ edges w S → s(d, a) ∉ edges w S) : GirthGe 5 w S := by
  intro a t hc
  obtain ⟨hlen, hnd, -, hch⟩ := hc
  rcases Nat.lt_or_ge (t.length + 1) 5 with hlt | hge
  swap
  · exact hge
  exfalso
  have hE : ∀ {p q : V}, GAdj w S p q → s(p, q) ∈ edges w S := fun h =>
    mk_mem_edges.2 ⟨h.1, h.2.1, h.2.2.2, h.2.2.1⟩
  rcases (show t.length = 2 ∨ t.length = 3 by omega) with h2 | h3
  · obtain ⟨b, c, rfl⟩ : ∃ b c, t = [b, c] := by
      match t, h2 with
      | [b, c], _ => exact ⟨b, c, rfl⟩
    simp only [List.cons_append, List.nil_append, List.chain_cons, List.Chain.nil,
      and_true] at hch
    exact hT a b c (hE hch.1) (hE hch.2.1) (hE hch.2.2)
  · obtain ⟨b, c, d, rfl⟩ : ∃ b c d, t = [b, c, d] := by
      match t, h3 with
      | [b, c, d], _ => exact ⟨b, c, d, rfl⟩
    simp only [List.cons_append, List.nil_append, List.chain_cons, List.Chain.nil,
      and_true] at hch
    simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, List.not_mem_nil,
      or_false, not_or, List.nodup_nil, and_true] at hnd
    exact h4 a b c d hnd.1.2.1 hnd.2.1.2 (hE hch.1) (hE hch.2.1) (hE hch.2.2.1) (hE hch.2.2.2)

/-- **Lemma D2 applies at every edge** of a simple cubic graph of girth at least 5. -/
theorem d2Hyp_of_girth5 {V : Type*} [DecidableEq V] {w : Sym2 V → ℕ} {S : Finset V}
    (hG : IsCubicMG w S) (hs : IsSimpleMG w S) (hg : GirthGe 5 w S) {u v : V} (hu : u ∈ S)
    (hv : v ∈ nbrs w S u) : ∃ a₁ a₂ b₁ b₂, D2Hyp w S u v a₁ a₂ b₁ b₂ := by
  have h3 : ∀ x ∈ S, (nbrs w S x).card = 3 := fun x hx => card_nbrs_of_simple hG hs hx
  have hvS := mem_S_of_nbrs hv
  have hvu : u ∈ nbrs w S v := mem_nbrs_symm hu hv
  have huv : u ≠ v := Ne.symm (ne_of_nbrs hv)
  obtain ⟨a₁, ha₁'⟩ : ((nbrs w S u).erase v).Nonempty :=
    card_pos.1 (by rw [card_erase_of_mem hv, h3 u hu]; norm_num)
  obtain ⟨ha₁v, ha₁⟩ := mem_erase.1 ha₁'
  obtain ⟨a₂, ha₂, ha₂v, ha₂a₁, nu⟩ := exists_third (h3 u hu) hv ha₁ (Ne.symm ha₁v)
  obtain ⟨b₁, hb₁'⟩ : ((nbrs w S v).erase u).Nonempty :=
    card_pos.1 (by rw [card_erase_of_mem hvu, h3 v hvS]; norm_num)
  obtain ⟨hb₁u, hb₁⟩ := mem_erase.1 hb₁'
  obtain ⟨b₂, hb₂, hb₂u, hb₂b₁, nv⟩ := exists_third (h3 v hvS) hvu hb₁ (Ne.symm hb₁u)
  have ha₁u : a₁ ≠ u := ne_of_nbrs ha₁
  have ha₂u : a₂ ≠ u := ne_of_nbrs ha₂
  have hb₁v : b₁ ≠ v := ne_of_nbrs hb₁
  have hb₂v : b₂ ≠ v := ne_of_nbrs hb₂
  have ma₁ := mem_S_of_nbrs ha₁
  have ma₂ := mem_S_of_nbrs ha₂
  have mb₁ := mem_S_of_nbrs hb₁
  have mb₂ := mem_S_of_nbrs hb₂
  have guv : GAdj w S u v := gadj_of_mem_nbrs hu hv
  have gua₁ : GAdj w S u a₁ := gadj_of_mem_nbrs hu ha₁
  have gua₂ : GAdj w S u a₂ := gadj_of_mem_nbrs hu ha₂
  have gvb₁ : GAdj w S v b₁ := gadj_of_mem_nbrs hvS hb₁
  have gvb₂ : GAdj w S v b₂ := gadj_of_mem_nbrs hvS hb₂
  -- `aᵢ ≠ bⱼ`: otherwise a triangle `u aᵢ v`
  have nab : ∀ {a b : V}, GAdj w S u a → GAdj w S v b → a ≠ b := by
    intro a b ha hb hab
    subst hab
    exact hg.no3 (by norm_num) ha hb.symm guv.symm
  -- `aᵢ ≁ bⱼ`: otherwise a 4-cycle `u aᵢ bⱼ v`
  have wab : ∀ {a b : V}, GAdj w S u a → GAdj w S v b → a ≠ v → b ≠ u → w s(a, b) = 0 := by
    intro a b ha hb hav hbu
    by_contra h
    exact hg.no4 le_rfl ha ⟨ha.2.1, hb.2.1, nab ha hb, h⟩ hb.symm guv.symm (Ne.symm hbu) hav
  have h11 := nab gua₁ gvb₁
  have h12 := nab gua₁ gvb₂
  have h21 := nab gua₂ gvb₁
  have h22 := nab gua₂ gvb₂
  refine ⟨a₁, a₂, b₁, b₂, hu, hvS, nu, nv, by nodup_tac, wab gua₁ gvb₁ ha₁v hb₁u,
    wab gua₁ gvb₂ ha₁v hb₂u, wab gua₂ gvb₁ ha₂v hb₁u, wab gua₂ gvb₂ ha₂v hb₂u,
    w_eq_one_of_nbrs hs hu hv, w_eq_one_of_nbrs hs hu ha₁, w_eq_one_of_nbrs hs hu ha₂,
    w_eq_one_of_nbrs hs hvS hb₁, w_eq_one_of_nbrs hs hvS hb₂⟩

/-- **Step 4 of Theorem E** (`proof.md` D3, Step 4): 3-edge-connected, girth at least 5. By
`n mod 3`: Theorem C (`r = 0`); the base case `n = 16` or Lemma D2 (`r = 1`); Part E with the
excess bound (`r = 2`). -/
theorem exact_step4 (hX : ExcessBound) {V : Type} [DecidableEq V] {w : Sym2 V → ℕ}
    {S : Finset V} (hG : IsCubicMG w S) (hs : IsSimpleMG w S) (hec : EC3 w S)
    (hg : GirthGe 5 w S) (hn : 16 ≤ S.card) (IH : EIH V S.card) :
    hcTot w S ≤ 2 ^ (S.card / 3) := by
  obtain ⟨k, hk⟩ := even_card_of_simple hG hs
  rcases (show S.card % 3 = 0 ∨ S.card % 3 = 1 ∨ S.card % 3 = 2 by omega) with h0 | h1 | h2
  · -- `r = 0`: Theorem C, `h³ ≤ 2^n`
    have hc := theoremCInt_of_B' consequenceB' V w S hG hs
    rw [Uc_eq (by omega) (by omega) (by omega)] at hc
    have := le_F_of_cube (n := S.card + 2) (by rw [Nat.add_sub_cancel]; exact hc)
    unfold F at this
    rwa [show (S.card + 2) / 3 = S.card / 3 by omega] at this
  · -- `r = 1`
    by_cases h16 : S.card = 16
    · rw [h16]
      exact (base16 hG hs hec hg h16).trans (by norm_num)
    -- `n ≥ 22`: Lemma D2 at any edge, `h ≤ 2F(n − 2) = F(n)`
    obtain ⟨u, hu⟩ : S.Nonempty := card_pos.1 (by omega)
    obtain ⟨v, hv⟩ : (nbrs w S u).Nonempty :=
      card_pos.1 (by rw [card_nbrs_of_simple hG hs hu]; norm_num)
    obtain ⟨a₁, a₂, b₁, b₂, H⟩ := d2Hyp_of_girth5 hG hs hg hu hv
    have hc := H.card_S'
    have e1 := IH _ _ (H.w1_cubic hG hs) (H.w1_simple hs) (by omega) (by omega)
    have e2 := IH _ _ (H.w2_cubic hG hs) (H.w2_simple hs) (by omega) (by omega)
    calc hcTot w S ≤ _ := H.hcTot_le
      _ ≤ 2 ^ (((S.erase u).erase v).card / 3) + 2 ^ (((S.erase u).erase v).card / 3) :=
          add_le_add e1 e2
      _ = 2 ^ (S.card / 3) := by
          rw [← two_mul, ← pow_succ']
          congr 1
          omega
  · -- `r = 2`: Part E; `n ≡ 2 (mod 6)`, `n ≥ 20`
    have hB : ∀ (w' : Sym2 V → ℕ) (S' : Finset V), IsCubicMG w' S' → IsSimpleMG w' S' →
        S'.card + 4 = S.card → hcTot w' S' ≤ 2 ^ ((S.card - 4) / 3) := by
      intro w' S' h1 h2 h3
      have := IH w' S' h1 h2 (by omega) (by omega)
      rwa [show S'.card = S.card - 4 by omega] at this
    rcases partE_step hG hs hec hg h2 hn hB with h | h
    · exact h
    · exact hX V w S hG hs hec hg (by omega) (by omega) h

/-! ### The induction -/

/-- **One step of Theorem E** (`n ≥ 16`), given the excess bound and the induction hypothesis. -/
theorem estep (hX : ExcessBound) {V : Type} [DecidableEq V] {w : Sym2 V → ℕ} {S : Finset V}
    (hG : IsCubicMG w S) (hs : IsSimpleMG w S) (hn : 16 ≤ S.card) (IH : EIH V S.card) :
    hcTot w S ≤ 2 ^ (S.card / 3) := by
  have hM : TheoremM := theoremM
  -- Step 0: a bridge, or `G` disconnected
  by_cases h1 : ∃ K ⊆ S, ∃ a ∈ K, ∃ b ∈ S, b ∉ K ∧ (cross K (edges w S)).card ≤ 1
  · obtain ⟨K, hK, a, ha, b, hb, hbK, hc⟩ := h1
    rw [hcTot_eq_zero_of_cross_le_one hK ha hb hbK hc]
    exact Nat.zero_le _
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
    rwa [bigN_of_simple hs] at this
  have hec : EC3 w S := by
    intro K hK a ha b hb hbK
    by_contra hlt
    exact h2 ⟨K, hK, a, ha, b, hb, hbK, by omega⟩
  -- Step 3: a triangle
  by_cases h3 : ∃ a b c, s(a, b) ∈ edges w S ∧ s(b, c) ∈ edges w S ∧ s(a, c) ∈ edges w S
  · obtain ⟨a, b, c, hab, hbc, hac⟩ := h3
    exact exact_step3 hG hs hec hn IH hab hbc hac
  have hT : TriFree w S := fun a b c hab hbc hca => h3 ⟨a, b, c, hab, hbc, edge_swap hca⟩
  -- Step 5: a 4-cycle
  by_cases h5 : ∃ a b c d, a ≠ c ∧ b ≠ d ∧ s(a, b) ∈ edges w S ∧ s(b, c) ∈ edges w S ∧
      s(c, d) ∈ edges w S ∧ s(d, a) ∈ edges w S
  · obtain ⟨a, b, c, d, hac, hbd, eab, ebc, ecd, eda⟩ := h5
    exact exact_step5 hM hG hs hec hT hn IH hac hbd eab ebc ecd eda
  -- Step 4: girth at least 5
  exact exact_step4 hX hG hs hec (girthGe5_of_noShort hT
    (fun a b c d hac hbd eab ebc ecd eda => h5 ⟨a, b, c, d, hac, hbd, eab, ebc, ecd, eda⟩)) hn IH

/-- **Theorem E on the proof layer** from the excess bound: strong induction on `n`. -/
theorem theoremEInt_of_excess (hX : ExcessBound) : TheoremEInt := by
  intro V _ w S hG hs h16
  induction' hn : S.card using Nat.strong_induction_on with n ih generalizing w S
  have := estep hX hG hs (by omega)
    (fun w' S' h1 h2 h3 h4 => ih S'.card (hn ▸ h3) w' S' h1 h2 h4 rfl)
  rwa [hn] at this

/-- **`ExactMaximum` from the excess bound** (paper Theorem 18, `proof.md` Theorem E): for every
even `n ≥ 16` the maximum number of Hamilton cycles of a cubic graph on `n` vertices is exactly
`2^⌊n/3⌋`. The lower bound is the necklace family (`exactMaximum_of_le`, `necklace_exists`). -/
theorem exactMaximum_of_excess (hX : ExcessBound) : ExactMaximum := by
  refine exactMaximum_of_le fun n hn _ V _ G hG hcard => ?_
  classical
  have := theoremEInt_of_excess hX V (wOf G) univ (isCubicMG_wOf G hG) (isSimpleMG_wOf G)
    (by rw [card_univ, hcard]; exact hn)
  rwa [hcTot_wOf, card_univ, hcard] at this

end Eppstein
