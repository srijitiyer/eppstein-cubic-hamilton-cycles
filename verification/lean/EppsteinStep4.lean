import EppsteinStep3

/-!
# Step 4 of Theorem M and the hypothesis B′ (Milestone 3)

**Consequence B′** (`proof.md` Part A; PLAN §3.1, to be proved in Milestone 5 as `pm_del_le`):
for a simple cubic graph `G` on `n` vertices and an edge `e` such that `G - e` is connected and has
no 3- or 4-cycles, `pm(G - e) ≤ 2^{(n-2)/3}`. It is stated on the proof layer `(w, S)`:

* `G - e` is `(delEdge w e, S)`; connectivity is `IsConnMG` (walks along edges);
* "no 3- or 4-cycles" is `NoShortCycles` (for a simple graph this is girth at least 5);
* the bound is in integer form `pm(G - e)^3 ≤ 2^{n-2}` (`ConsequenceB'`); `consequenceB'_iff_real`
  shows it is the real-exponent statement `pm(G - e) ≤ 2^{(n-2)/3}` (`ConsequenceB'Real`).

**Step 4** (`step4`): `G` simple, cubic, 3-edge-connected, triangle-free, and every 4-cycle passes
through `e`. Then `G - e` is connected (`isConnMG_del`) and has no 3- or 4-cycles, the complement of
a Hamilton cycle through `e` is a perfect matching of `G - e` (`hcW_le_pm_del`), and B′ gives
`h(G, e) ≤ pm(G - e) ≤ 2^{⌊n/3⌋} = F(N)` (`le_F_of_cube`).
-/

set_option linter.unusedSectionVars false

namespace Eppstein

open Finset

variable {V : Type*} [DecidableEq V] {w : Sym2 V → ℕ} {S : Finset V}

/-- `(w, S)` is **connected**: any two vertices are joined by a walk along edges. -/
def IsConnMG (w : Sym2 V → ℕ) (S : Finset V) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, Relation.ReflTransGen (fun x y => s(x, y) ∈ edges w S) a b

/-- `(w, S)` has **no 3-cycles and no 4-cycles** (for a simple graph: girth at least 5). -/
def NoShortCycles (w : Sym2 V → ℕ) (S : Finset V) : Prop :=
  (∀ a b c : V, s(a, b) ∈ edges w S → s(b, c) ∈ edges w S → s(c, a) ∉ edges w S) ∧
    ∀ a b c d : V, a ≠ c → b ≠ d → s(a, b) ∈ edges w S → s(b, c) ∈ edges w S →
      s(c, d) ∈ edges w S → s(d, a) ∉ edges w S

/-- **Consequence B′** of Theorem B (`proof.md` Part A), in integer form: for a simple cubic graph
`G = (w, S)` on `n` vertices and an edge `e` such that `G - e` is connected and has no 3- or
4-cycles, `pm(G - e)^3 ≤ 2^{n-2}`, i.e. `pm(G - e) ≤ 2^{(n-2)/3}`. -/
def ConsequenceB' : Prop :=
  ∀ (V : Type) [DecidableEq V] (w : Sym2 V → ℕ) (S : Finset V), IsCubicMG w S → IsSimpleMG w S →
    ∀ e ∈ edges w S, IsConnMG (delEdge w e) S → NoShortCycles (delEdge w e) S →
      pm (delEdge w e) S ^ 3 ≤ 2 ^ (S.card - 2)

/-- Consequence B′ with the real exponent, as in `proof.md`: `pm(G - e) ≤ 2^{(n-2)/3}`. -/
def ConsequenceB'Real : Prop :=
  ∀ (V : Type) [DecidableEq V] (w : Sym2 V → ℕ) (S : Finset V), IsCubicMG w S → IsSimpleMG w S →
    ∀ e ∈ edges w S, IsConnMG (delEdge w e) S → NoShortCycles (delEdge w e) S →
      (pm (delEdge w e) S : ℝ) ≤ (2 : ℝ) ^ (((S.card - 2 : ℕ) : ℝ) / 3)

theorem consequenceB'_iff_real : ConsequenceB' ↔ ConsequenceB'Real := by
  constructor
  · intro h V _ w S h1 h2 e he h3 h4
    exact (pow_three_le_two_pow_iff _ _).1 (h V w S h1 h2 e he h3 h4)
  · intro h V _ w S h1 h2 e he h3 h4
    exact (pow_three_le_two_pow_iff _ _).2 (h V w S h1 h2 e he h3 h4)

/-! ### `G - e` -/

theorem mem_edges_delEdge {e p : Sym2 V} : p ∈ edges (delEdge w e) S ↔ p ∈ edges w S ∧ p ≠ e := by
  simp only [mem_edges, delEdge]
  by_cases h : p = e
  · simp [h]
  · simp [h]

/-- **`G - e` is connected** when `G` is 3-edge-connected. -/
theorem isConnMG_del (hec : EC3 w S) (e : Sym2 V) : IsConnMG (delEdge w e) S := by
  classical
  intro a ha b hb
  by_contra hab
  set R := S.filter fun z => Relation.ReflTransGen (fun x y => s(x, y) ∈ edges (delEdge w e) S) a z
    with hR
  have hRS : R ⊆ S := filter_subset _ _
  have haR : a ∈ R := mem_filter.2 ⟨ha, .refl⟩
  have hbR : b ∉ R := fun h => hab (mem_filter.1 h).2
  have hsub : cross R (edges w S) ⊆ {e} := by
    refine cross_subset_of fun x hx y hy hyR => ?_
    by_contra hne
    rw [mem_singleton] at hne
    apply hyR
    refine mem_filter.2 ⟨mem_S_of_nbrs hy, (mem_filter.1 hx).2.tail ?_⟩
    exact mem_edges_delEdge.2 ⟨mem_edges_of_nbrs (hRS hx) hy, hne⟩
  have h3 := hec R hRS a haR b hb hbR
  have h1 := card_le_card hsub
  rw [card_singleton] at h1
  omega

/-- In a simple cubic multigraph every vertex lies on three edges. -/
theorem card_edgesAt_of_simple (hG : IsCubicMG w S) (hs : IsSimpleMG w S) {v : V} (hv : v ∈ S) :
    (edgesAt (edges w S) v).card = 3 := by
  rw [← card_cnbr_eq (fun p hp => edges_inside hp) v, ← card_nbrs_of_simple hG hs hv]
  congr 1
  ext t
  simp only [mem_filter, mem_nbrs, mk_mem_edges]
  constructor
  · rintro ⟨htS, -, -, hw, hvt⟩
    exact ⟨Ne.symm hvt, htS, hw⟩
  · rintro ⟨htv, htS, hw⟩
    exact ⟨htS, hv, htS, hw, Ne.symm htv⟩

/-- `x³ ≤ 2^{n-2}` implies `x ≤ 2^{⌊n/3⌋} = F(n)`. -/
theorem le_F_of_cube {x n : ℕ} (h : x ^ 3 ≤ 2 ^ (n - 2)) : x ≤ F n := by
  unfold F
  by_contra hlt
  push_neg at hlt
  have h1 : (2 ^ (n / 3)) ^ 3 < x ^ 3 := Nat.pow_lt_pow_left hlt (by norm_num)
  rw [← pow_mul] at h1
  have h2 : 2 ^ (n - 2) ≤ 2 ^ (n / 3 * 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- **Step 4**: if every 4-cycle passes through `e`, Theorem B (through B′) bounds `h(G, e)`. -/
theorem step4 {V : Type} [DecidableEq V] (hB : ConsequenceB') {w : Sym2 V → ℕ} {S : Finset V}
    (hG : IsCubicMG w S) (hs : IsSimpleMG w S) (hec : EC3 w S)
    (hT : ∀ a b c : V, s(a, b) ∈ edges w S → s(b, c) ∈ edges w S → s(c, a) ∉ edges w S)
    {e : Sym2 V} (he : e ∈ edges w S)
    (h4 : ∀ a b c d : V, a ≠ c → b ≠ d → s(a, b) ∈ edges w S → s(b, c) ∈ edges w S →
      s(c, d) ∈ edges w S → s(d, a) ∈ edges w S →
        e = s(a, b) ∨ e = s(b, c) ∨ e = s(c, d) ∨ e = s(d, a)) :
    hcW w S e ≤ F (bigN w S) := by
  have hNS : NoShortCycles (delEdge w e) S := by
    refine ⟨fun a b c h1 h2 h3 => ?_, fun a b c d hac hbd h1 h2 h3 h4' => ?_⟩
    · exact hT a b c (mem_edges_delEdge.1 h1).1 (mem_edges_delEdge.1 h2).1
        (mem_edges_delEdge.1 h3).1
    · rcases h4 a b c d hac hbd (mem_edges_delEdge.1 h1).1 (mem_edges_delEdge.1 h2).1
        (mem_edges_delEdge.1 h3).1 (mem_edges_delEdge.1 h4').1 with h | h | h | h
      · exact (mem_edges_delEdge.1 h1).2 h.symm
      · exact (mem_edges_delEdge.1 h2).2 h.symm
      · exact (mem_edges_delEdge.1 h3).2 h.symm
      · exact (mem_edges_delEdge.1 h4').2 h.symm
  have hpm := hB V w S hG hs e he (isConnMG_del hec e) hNS
  have hle := hcW_le_pm_del hs (fun v hv => card_edgesAt_of_simple hG hs hv) e
  rw [bigN_of_simple hs]
  exact hle.trans (le_F_of_cube hpm)

end Eppstein
