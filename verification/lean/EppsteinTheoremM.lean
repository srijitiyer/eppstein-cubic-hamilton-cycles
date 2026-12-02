import EppsteinArith
import EppsteinEdgeRed
import EppsteinDigonPin

/-!
# Theorem M: the induction skeleton (Milestone 3, started)

`proof.md` Part B proves Theorem M (`h(G, e) ≤ F(N)` for every cubic multigraph `G` and edge `e`,
`N = n + #digons`) by induction on `n`. Every step of the case analysis either bounds `h(G, e)`
directly or controls it by one or two strictly smaller cubic multigraphs **on the same ambient vertex
type** (all reductions of Milestone 2 delete vertices and add edges):

* `one`: `h(G, e) ≤ c·h(G', e')` with `c·F(N') ≤ F(N)` (digon, adjacent digon, triangle, Lemma 5b);
* `two`: `h(G, e) ≤ h(G₁, e₁) + h(G₂, e₂)` with `F(N₁) + F(N₂) ≤ F(N)` (Lemma 5c);
* `prod`: `h(G, e) ≤ h(G₁, e₁)·h(G₂, e₂)` with `F(N₁)·F(N₂) ≤ F(N)` (2-edge-cuts);
* `direct`: the bound itself (Step 0, Step 4 through Theorem B′, the small graphs, closed ladders).

`MReduce w S e` records one such step, and `theoremM_of_reduce` is the induction: **Theorem M
follows from the case analysis `∀ G e, MReduce G e`**. The case analysis is the remaining content of
Milestone 3; the arithmetic of each step is supplied by `EppsteinArith`
(`one_two_mul`, `two_le`, `prod_le` below), and the exact identities by the Milestone 2 modules.
-/

set_option linter.unusedSectionVars false

namespace Eppstein

open Finset

/-- One step of the induction of Theorem M for `(w, S)` and the pinned edge `e`. -/
inductive MReduce {V : Type} [DecidableEq V] (w : Sym2 V → ℕ) (S : Finset V) (e : Sym2 V) : Prop
  /-- The bound holds directly. -/
  | direct (h : hcW w S e ≤ F (bigN w S))
  /-- One smaller cubic multigraph, with a factor `c`. -/
  | one (c : ℕ) (w' : Sym2 V → ℕ) (S' : Finset V) (e' : Sym2 V)
      (hcub : IsCubicMG w' S') (he' : e' ∈ edges w' S') (hlt : S'.card < S.card)
      (hle : hcW w S e ≤ c * hcW w' S' e') (hF : c * F (bigN w' S') ≤ F (bigN w S))
  /-- Two smaller cubic multigraphs, summed. -/
  | two (w₁ : Sym2 V → ℕ) (S₁ : Finset V) (e₁ : Sym2 V) (w₂ : Sym2 V → ℕ) (S₂ : Finset V)
      (e₂ : Sym2 V) (hcub₁ : IsCubicMG w₁ S₁) (he₁ : e₁ ∈ edges w₁ S₁) (hlt₁ : S₁.card < S.card)
      (hcub₂ : IsCubicMG w₂ S₂) (he₂ : e₂ ∈ edges w₂ S₂) (hlt₂ : S₂.card < S.card)
      (hle : hcW w S e ≤ hcW w₁ S₁ e₁ + hcW w₂ S₂ e₂)
      (hF : F (bigN w₁ S₁) + F (bigN w₂ S₂) ≤ F (bigN w S))
  /-- Two smaller cubic multigraphs, multiplied. -/
  | prod (w₁ : Sym2 V → ℕ) (S₁ : Finset V) (e₁ : Sym2 V) (w₂ : Sym2 V → ℕ) (S₂ : Finset V)
      (e₂ : Sym2 V) (hcub₁ : IsCubicMG w₁ S₁) (he₁ : e₁ ∈ edges w₁ S₁) (hlt₁ : S₁.card < S.card)
      (hcub₂ : IsCubicMG w₂ S₂) (he₂ : e₂ ∈ edges w₂ S₂) (hlt₂ : S₂.card < S.card)
      (hle : hcW w S e ≤ hcW w₁ S₁ e₁ * hcW w₂ S₂ e₂)
      (hF : F (bigN w₁ S₁) * F (bigN w₂ S₂) ≤ F (bigN w S))

/-- **The case analysis of Theorem M** (the remaining content of Milestone 3): every cubic
multigraph and edge admit a step. -/
def MCaseAnalysis : Prop :=
  ∀ (V : Type) [DecidableEq V] (w : Sym2 V → ℕ) (S : Finset V), IsCubicMG w S →
    ∀ e ∈ edges w S, MReduce w S e

/-- **Theorem M from its case analysis**, by strong induction on the number of vertices. -/
theorem theoremM_of_reduce (hred : MCaseAnalysis) : TheoremM := by
  intro V _ w S hS e he
  show hcW w S e ≤ F (bigN w S)
  induction' hn : S.card using Nat.strong_induction_on with n ih generalizing w S e
  have IH : ∀ (w' : Sym2 V → ℕ) (S' : Finset V) (e' : Sym2 V), IsCubicMG w' S' →
      e' ∈ edges w' S' → S'.card < S.card → hcW w' S' e' ≤ F (bigN w' S') :=
    fun w' S' e' h1 h2 h3 => ih S'.card (hn ▸ h3) w' S' h1 e' h2 rfl
  rcases hred V w S hS e he with h | ⟨c, w', S', e', hcub, he', hlt, hle, hF⟩ |
    ⟨w₁, S₁, e₁, w₂, S₂, e₂, hc₁, he₁, hl₁, hc₂, he₂, hl₂, hle, hF⟩ |
    ⟨w₁, S₁, e₁, w₂, S₂, e₂, hc₁, he₁, hl₁, hc₂, he₂, hl₂, hle, hF⟩
  · exact h
  · exact hle.trans ((Nat.mul_le_mul_left c (IH w' S' e' hcub he' hlt)).trans hF)
  · exact hle.trans ((Nat.add_le_add (IH w₁ S₁ e₁ hc₁ he₁ hl₁) (IH w₂ S₂ e₂ hc₂ he₂ hl₂)).trans hF)
  · exact hle.trans ((Nat.mul_le_mul (IH w₁ S₁ e₁ hc₁ he₁ hl₁) (IH w₂ S₂ e₂ hc₂ he₂ hl₂)).trans hF)

/-- **Eppstein's conjecture from the case analysis of Theorem M.** -/
theorem eppsteinConjecture_of_reduce (hred : MCaseAnalysis) : EppsteinConjecture :=
  eppsteinConjecture_of_theoremM (theoremM_of_reduce hred)

/-! ### The arithmetic of the steps -/

/-- Steps with factor 1 and `N' ≤ N` (triangle: `N' = N - 2`). -/
theorem F_step_one {N' N : ℕ} (h : N' ≤ N) : 1 * F N' ≤ F N := by
  rw [one_mul]; exact F_mono h

/-- Steps with factor 2 and `N' + 3 ≤ N` (digon: `N' = N - 3`; Lemma 5b: `N' = N - 4`;
adjacent digon: `N' ≤ N - 4`). -/
theorem F_step_two {N' N : ℕ} (h : N' + 3 ≤ N) : 2 * F N' ≤ F N := by
  rw [two_mul_F]; exact F_mono h

/-- Lemma 5c: `N₁, N₂ ≤ N - 3` (each `Gᵢ` has `n - 4` vertices and at most one digon). -/
theorem F_step_sum {N₁ N₂ N : ℕ} (h₁ : N₁ + 3 ≤ N) (h₂ : N₂ + 3 ≤ N) : F N₁ + F N₂ ≤ F N := by
  have h := F_step_two (N' := max N₁ N₂) (N := N) (by omega)
  have h1 : F N₁ ≤ F (max N₁ N₂) := F_mono (le_max_left _ _)
  have h2 : F N₂ ≤ F (max N₁ N₂) := F_mono (le_max_right _ _)
  omega

/-- 2-edge-cuts: `F(N₁)·F(N₂) ≤ F(N)` when `N₁ + N₂ ≤ N`. -/
theorem F_step_prod {N₁ N₂ N : ℕ} (h : N₁ + N₂ ≤ N) : F N₁ * F N₂ ≤ F N :=
  (F_mul_le N₁ N₂).trans (F_mono h)

/-! ### The Milestone 2 reductions as steps

Each adapter turns an exact reduction of Milestone 2 into an `MReduce` step. The hypotheses named
`hcub*` (the reduced graph is a cubic multigraph), `hN*` (its `N` is small enough) and `he'`
(the image of `e` is an edge of it) are the structural facts that Milestone 3 still has to derive from
`IsCubicMG w S`; everything else is proved. Only the case of an edge `e` away from the reduced
configuration is shown; the pinned tables of the Milestone 2 modules give the other cases in the same
way. -/

section Adapters

variable {V : Type} [DecidableEq V] {w : Sym2 V → ℕ} {S : Finset V}

theorem card_erase₂_lt {x y : V} (hx : x ∈ S) : ((S.erase x).erase y).card < S.card :=
  (card_erase_le).trans_lt (card_erase_lt_of_mem hx)

/-- **Step 3 (triangle)**, `e` away from the triangle: factor 1. -/
theorem TriHyp.mreduce {a b c a₁ b₁ c₁ : V} (H : TriHyp w S a b c a₁ b₁ c₁)
    (hcub : IsCubicMG (triW w a b₁ c₁) ((S.erase b).erase c))
    (hN : bigN (triW w a b₁ c₁) ((S.erase b).erase c) ≤ bigN w S) {e : Sym2 V}
    (he' : e ∈ edges (triW w a b₁ c₁) ((S.erase b).erase c)) (ha : a ∉ e) (hb : b ∉ e)
    (hc : c ∉ e) : MReduce w S e :=
  MReduce.one 1 _ _ e hcub he' (card_erase₂_lt H.hb)
    (by rw [H.hcW_eq_outside ha hb hc, one_mul]) (F_step_one hN)

/-- **Step 5b (Lemma 5b)**, `e` away from `R`: factor 2, `N' ≤ N - 3`. -/
theorem Sq5bHyp.mreduce {a b c d z b₁ d₁ z₂ : V} (H : Sq5bHyp w S a b c d z b₁ d₁ z₂)
    (hcub : IsCubicMG (sqW w z b₁ d₁) (sqS S a b c d))
    (hN : bigN (sqW w z b₁ d₁) (sqS S a b c d) + 3 ≤ bigN w S) {e : Sym2 V}
    (he' : e ∈ edges (sqW w z b₁ d₁) (sqS S a b c d)) (ha : a ∉ e) (hb : b ∉ e) (hc : c ∉ e)
    (hd : d ∉ e) (hz : z ∉ e) : MReduce w S e :=
  MReduce.one 2 _ _ e hcub he'
    ((card_erase_le.trans (card_erase_le.trans card_erase_le)).trans_lt (card_erase_lt_of_mem H.ha))
    (le_of_eq (H.hcW_eq_outside ha hb hc hd hz)) (F_step_two hN)

/-- **Step 5c(i) (Lemma 5c)**, `e` off `Q`: two graphs, `Nᵢ ≤ N - 3`. -/
theorem Sq5cHyp.mreduce {a b c d a₁ b₁ c₁ d₁ : V} (H : Sq5cHyp w S a b c d a₁ b₁ c₁ d₁)
    (hcub₁ : IsCubicMG (sq1W w a₁ b₁ c₁ d₁) (sqS S a b c d))
    (hcub₂ : IsCubicMG (sq2W w a₁ b₁ c₁ d₁) (sqS S a b c d))
    (hN₁ : bigN (sq1W w a₁ b₁ c₁ d₁) (sqS S a b c d) + 3 ≤ bigN w S)
    (hN₂ : bigN (sq2W w a₁ b₁ c₁ d₁) (sqS S a b c d) + 3 ≤ bigN w S) {e : Sym2 V}
    (he₁ : e ∈ edges (sq1W w a₁ b₁ c₁ d₁) (sqS S a b c d))
    (he₂ : e ∈ edges (sq2W w a₁ b₁ c₁ d₁) (sqS S a b c d))
    (ha : a ∉ e) (hb : b ∉ e) (hc : c ∉ e) (hd : d ∉ e) : MReduce w S e :=
  have hlt : (sqS S a b c d).card < S.card :=
    (card_erase_le.trans (card_erase_le.trans card_erase_le)).trans_lt (card_erase_lt_of_mem H.ha)
  MReduce.two _ _ e _ _ e hcub₁ he₁ hlt hcub₂ he₂ hlt (H.hcW_le_off ha hb hc hd)
    (F_step_sum hN₁ hN₂)

/-- **Step 1 (digon)**, `e` away from `u, v`: factor `w(ux)·w(uv)·w(vy)` (`= 2` in a cubic
multigraph), `N' ≤ N - 3`. -/
theorem DigonPath.mreduce {u v x y t : V} (H : DigonPath w S u v x y) (ht : t ∈ S) (htu : t ≠ u)
    (htv : t ≠ v) (htx : t ≠ x) (hty : t ≠ y) (hw : w s(u, x) * w s(u, v) * w s(v, y) = 2)
    (hcub : IsCubicMG (addEdge w x y) ((S.erase u).erase v))
    (hN : bigN (addEdge w x y) ((S.erase u).erase v) + 3 ≤ bigN w S) {e : Sym2 V}
    (he' : e ∈ edges (addEdge w x y) ((S.erase u).erase v)) (heu : u ∉ e) (hev : v ∉ e)
    (hexy : e ≠ s(x, y)) : MReduce w S e :=
  MReduce.one 2 _ _ e hcub he' (card_erase₂_lt H.hu)
    (by rw [← hw]; exact H.hcW_le_outside ht htu htv htx hty heu hev hexy) (F_step_two hN)

/-- **Step 2 (2-edge-cut)**, `e` inside `X`, single cut edges: a product step. -/
theorem Cut2Hyp.mreduce {X : Finset V} {x₁ x₂ y₁ y₂ : V} (H : Cut2Hyp w S X x₁ x₂ y₁ y₂)
    (hw₁ : w s(x₁, y₁) = 1) (hw₂ : w s(x₂, y₂) = 1)
    (hcubX : IsCubicMG (addEdge w x₁ x₂) X) (hcubY : IsCubicMG (addEdge w y₁ y₂) (S \ X))
    (hN : bigN (addEdge w x₁ x₂) X + bigN (addEdge w y₁ y₂) (S \ X) ≤ bigN w S) {e : Sym2 V}
    (heX : e ∈ X.sym2) (hne : e ≠ s(x₁, x₂)) (he' : e ∈ edges (addEdge w x₁ x₂) X)
    (hy' : s(y₁, y₂) ∈ edges (addEdge w y₁ y₂) (S \ X)) : MReduce w S e := by
  have hXlt : X.card < S.card := card_lt_card ⟨H.hX, fun h => (mem_sdiff.1 H.hy₁).2 (h (mem_sdiff.1 H.hy₁).1)⟩
  have hYlt : (S \ X).card < S.card := card_lt_card ⟨sdiff_subset, fun h =>
    (mem_sdiff.1 (h (H.hX H.hx₁))).2 H.hx₁⟩
  refine MReduce.prod _ _ e _ _ s(y₁, y₂) hcubX he' hXlt hcubY hy' hYlt ?_ (F_step_prod hN)
  rw [H.hcW_eq_left heX hne, hw₁, hw₂, one_mul, one_mul, hcW_eq_hcE (w := addEdge w x₁ x₂)]
  refine Nat.mul_le_mul_right _ ?_
  rw [show ({s(x₁, x₂), e} : Finset (Sym2 V)) = insert s(x₁, x₂) {e} from rfl]
  exact hcE_insert_le (fun h => hne (mem_singleton.1 h).symm) (by rw [addEdge_self]; omega)

end Adapters

end Eppstein
