import EppsteinDegree
import EppsteinPMBound

/-!
# Tools for the case analysis of Theorem M (Milestone 3)

* **The induction with an explicit hypothesis.** `MIH V n` is the induction hypothesis of Theorem M
  below `n` vertices (on the ambient type `V`); `MStep` says that every cubic multigraph and edge
  satisfy the bound once `MIH` holds below its order, and `theoremM_of_step : MStep → TheoremM`.
  This is more flexible than `MReduce` (a step may use the induction hypothesis several times, e.g.
  the 2-edge-cut side with `x₁ ∼ x₂`); `MReduce.le` turns the old steps into this form.
* **Neighbours and degrees**: `deg_eq_sum_nbrs`, `card_nbrs_of_simple` (a vertex of a simple cubic
  multigraph has three neighbours), `nbrs_eq_of_three`, `exists_third`, `sum_eq_one_unique`.
* **Hamilton cycles**: `IsHC.card_eq` (`|C| = |S|`), `IsHC.subset_of_closed` (a vertex set closed
  under neighbours contains `S`), `hcW_le_of_unique` (one candidate cycle).
* **Cuts**: `cross_subset_of` (the crossing edges of `K` from the neighbours of its vertices),
  `cross_sdiff` (a cut and its complement), `hcE_mono` (more pins, smaller count).
* **Boolean patterns** (`two3b`, `allB`, `hcW_le_of_pats_all`): for the small graphs of the case
  analysis, the local "two of three" logic at every vertex is checked over all `0/1` assignments of
  the edges by kernel `decide` (no `native_decide`), and the Hamilton cycles through `e` are counted
  through the injection `C ↦ (p ∈ C)_{p ∈ L}`.
-/

set_option linter.unusedSectionVars false

/-- Close `s(a, b) ≠ s(c, d)` from the pairwise inequalities of the vertices in context. -/
macro "sym2_ne" : tactic => `(tactic| (
  intro e; rcases Sym2.eq_iff.1 e with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  first | exact absurd h1 ‹_› | exact absurd h2 ‹_› | exact absurd h1.symm ‹_› |
    exact absurd h2.symm ‹_›))

/-- Split a hypothesis `[a, b, …].Nodup` into the pairwise inequalities. -/
macro "nodup_split " h:ident : tactic => `(tactic| (
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    not_false_eq_true, and_true, and_self] at $h:ident))

namespace Eppstein

open Finset

/-! ### The induction with an explicit induction hypothesis -/

/-- The induction hypothesis of Theorem M below `n` vertices, on the ambient type `V`. -/
def MIH (V : Type) [DecidableEq V] (n : ℕ) : Prop :=
  ∀ (w' : Sym2 V → ℕ) (S' : Finset V) (e' : Sym2 V), IsCubicMG w' S' → e' ∈ edges w' S' →
    S'.card < n → hcW w' S' e' ≤ F (bigN w' S')

/-- **One step of Theorem M**: the bound for every cubic multigraph and edge, given the induction
hypothesis below its order. -/
def MStep : Prop :=
  ∀ (V : Type) [DecidableEq V] (w : Sym2 V → ℕ) (S : Finset V), IsCubicMG w S →
    ∀ e ∈ edges w S, MIH V S.card → hcW w S e ≤ F (bigN w S)

/-- **Theorem M from its induction step** (strong induction on the number of vertices). -/
theorem theoremM_of_step (h : MStep) : TheoremM := by
  intro V _ w S hS e he
  show hcW w S e ≤ F (bigN w S)
  induction' hn : S.card using Nat.strong_induction_on with n ih generalizing w S e
  exact h V w S hS e he (fun w' S' e' h1 h2 h3 => ih S'.card (hn ▸ h3) w' S' h1 e' h2 rfl)

theorem MIH.mono {V : Type} [DecidableEq V] {m n : ℕ} (h : MIH V n) (hmn : m ≤ n) : MIH V m :=
  fun w' S' e' h1 h2 h3 => h w' S' e' h1 h2 (lt_of_lt_of_le h3 hmn)

/-- An `MReduce` step gives the bound under the induction hypothesis. -/
theorem MReduce.le {V : Type} [DecidableEq V] {w : Sym2 V → ℕ} {S : Finset V} {e : Sym2 V}
    (h : MReduce w S e) (IH : MIH V S.card) : hcW w S e ≤ F (bigN w S) := by
  rcases h with h | ⟨c, w', S', e', hcub, he', hlt, hle, hF⟩ |
    ⟨w₁, S₁, e₁, w₂, S₂, e₂, hc₁, he₁, hl₁, hc₂, he₂, hl₂, hle, hF⟩ |
    ⟨w₁, S₁, e₁, w₂, S₂, e₂, hc₁, he₁, hl₁, hc₂, he₂, hl₂, hle, hF⟩
  · exact h
  · exact hle.trans ((Nat.mul_le_mul_left c (IH w' S' e' hcub he' hlt)).trans hF)
  · exact hle.trans ((Nat.add_le_add (IH w₁ S₁ e₁ hc₁ he₁ hl₁) (IH w₂ S₂ e₂ hc₂ he₂ hl₂)).trans hF)
  · exact hle.trans ((Nat.mul_le_mul (IH w₁ S₁ e₁ hc₁ he₁ hl₁) (IH w₂ S₂ e₂ hc₂ he₂ hl₂)).trans hF)

/-- `MStep` from the case analysis of `EppsteinTheoremM`. -/
theorem mstep_of_caseAnalysis (h : MCaseAnalysis) : MStep :=
  fun V _ w S hS e he IH => (h V w S hS e he).le IH

variable {V : Type*} [DecidableEq V] {w : Sym2 V → ℕ} {S : Finset V}

/-! ### Neighbours and degrees -/

theorem deg_eq_sum_nbrs (v : V) : deg w S v = ∑ t ∈ nbrs w S v, w s(v, t) := by
  rw [deg, nbrs, sum_filter_ne_zero]

theorem mem_nbrs_symm {u t : V} (hu : u ∈ S) (h : t ∈ nbrs w S u) : u ∈ nbrs w S t := by
  obtain ⟨htu, htS, hw⟩ := mem_nbrs.1 h
  exact mem_nbrs.2 ⟨Ne.symm htu, hu, by rw [Sym2.eq_swap]; exact hw⟩

theorem mem_S_of_nbrs {u t : V} (h : t ∈ nbrs w S u) : t ∈ S := (mem_nbrs.1 h).2.1

theorem ne_of_nbrs {u t : V} (h : t ∈ nbrs w S u) : t ≠ u := (mem_nbrs.1 h).1

theorem w_ne_zero_of_nbrs {u t : V} (h : t ∈ nbrs w S u) : w s(u, t) ≠ 0 := (mem_nbrs.1 h).2.2

theorem nbrs_of_edge {x y : V} (h : s(x, y) ∈ edges w S) : y ∈ nbrs w S x := by
  obtain ⟨-, hy, hw, hxy⟩ := mk_mem_edges.1 h
  exact mem_nbrs.2 ⟨Ne.symm hxy, hy, hw⟩

theorem isSimpleMG_of_digons (hG : IsCubicMG w S) (hd : digons w S = ∅) : IsSimpleMG w S := by
  intro p hp
  have h2 := hG.2 p hp
  have h0 := (mem_edges.1 hp).2.1
  have : w p ≠ 2 := fun h => by
    have : p ∈ digons w S := mem_filter.2 ⟨hp, h⟩
    rw [hd] at this
    exact Finset.not_mem_empty _ this
  omega

/-- In a simple multigraph, neighbours are joined by a single edge. -/
theorem w_eq_one_of_nbrs (hs : IsSimpleMG w S) {u t : V} (hu : u ∈ S) (h : t ∈ nbrs w S u) :
    w s(u, t) = 1 :=
  hs _ (mem_edges_of_nbrs hu h)

/-- **A vertex of a simple cubic multigraph has three neighbours.** -/
theorem card_nbrs_of_simple (hG : IsCubicMG w S) (hs : IsSimpleMG w S) {v : V} (hv : v ∈ S) :
    (nbrs w S v).card = 3 := by
  have h := hG.1 v hv
  rw [deg_eq_sum_nbrs, sum_congr rfl (fun t ht => w_eq_one_of_nbrs hs hv ht)] at h
  simpa using h

theorem nbrs_eq_of_three {v p q r : V} (h3 : (nbrs w S v).card = 3) (hp : p ∈ nbrs w S v)
    (hq : q ∈ nbrs w S v) (hr : r ∈ nbrs w S v) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    nbrs w S v = {p, q, r} := by
  symm
  refine eq_of_subset_of_card_le ?_ ?_
  · intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> assumption
  · rw [h3, card_insert_of_not_mem (by simp [hpq, hpr]), card_pair hqr]

/-- **The third neighbour.** -/
theorem exists_third {v p q : V} (h3 : (nbrs w S v).card = 3) (hp : p ∈ nbrs w S v)
    (hq : q ∈ nbrs w S v) (hpq : p ≠ q) :
    ∃ r, r ∈ nbrs w S v ∧ r ≠ p ∧ r ≠ q ∧ nbrs w S v = {p, q, r} := by
  have hc : (((nbrs w S v).erase p).erase q).card = 1 := by
    rw [card_erase_of_mem (mem_erase.2 ⟨Ne.symm hpq, hq⟩), card_erase_of_mem hp, h3]
  obtain ⟨r, hr⟩ := card_eq_one.1 hc
  have hrm : r ∈ ((nbrs w S v).erase p).erase q := by rw [hr]; exact mem_singleton_self r
  obtain ⟨hrq, hr'⟩ := mem_erase.1 hrm
  obtain ⟨hrp, hrn⟩ := mem_erase.1 hr'
  exact ⟨r, hrn, hrp, hrq, nbrs_eq_of_three h3 hp hq hrn hpq (Ne.symm hrp) (Ne.symm hrq)⟩

/-- A sum of naturals equal to `1` has exactly one nonzero term, equal to `1`. -/
theorem sum_eq_one_unique {s : Finset V} {f : V → ℕ} (h : ∑ t ∈ s, f t = 1) :
    ∃ x ∈ s, f x = 1 ∧ ∀ t ∈ s, t ≠ x → f t = 0 := by
  have hne : ∃ x ∈ s, f x ≠ 0 := by
    by_contra hall
    push_neg at hall
    rw [sum_eq_zero hall] at h
    exact absurd h (by norm_num)
  obtain ⟨x, hx, hx0⟩ := hne
  have hle : f x ≤ 1 := h ▸ single_le_sum (fun _ _ => Nat.zero_le _) hx
  refine ⟨x, hx, by omega, fun t ht htx => ?_⟩
  have hsub : ({t, x} : Finset V) ⊆ s := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have := sum_le_sum_of_subset (f := f) hsub
  rw [sum_pair htx, h] at this
  omega

/-- The degree splits off the known neighbours `K`. -/
theorem deg_split {x : V} {K : Finset V} (hK : K ⊆ S.erase x) :
    deg w S x = ∑ t ∈ K, w s(x, t) + ∑ t ∈ (S.erase x) \ K, w s(x, t) := by
  rw [deg, ← sum_sdiff hK, add_comm]

/-! ### Hamilton cycles -/

/-- **A Hamilton cycle has `|S|` edges.** -/
theorem IsHC.card_eq {C : Finset (Sym2 V)} (h : IsHC w S C) : C.card = S.card := by
  have h1 := sum_card_edgesAt S C
  rw [sum_congr rfl fun v hv => h.card_edgesAt hv] at h1
  have h2 : ∀ p ∈ C, (S.filter (· ∈ p)).card = 2 := by
    intro p hp
    induction p using Sym2.ind with
    | h a b =>
      have hab : a ≠ b := fun e => h.nodiag hp (by rw [e]; exact Sym2.mk_isDiag_iff.2 rfl)
      rw [card_filter_mk S hab, if_pos (h.inside hp a (Sym2.mem_mk_left _ _)),
        if_pos (h.inside hp b (Sym2.mem_mk_right _ _))]
  rw [sum_congr rfl h2, sum_const, sum_const, smul_eq_mul, smul_eq_mul] at h1
  omega

/-- **Closed sets.** If the neighbours of the vertices of `K` lie in `K`, a Hamilton cycle forces
`S ⊆ K` (when `K` meets `S`). -/
theorem IsHC.subset_of_closed {C : Finset (Sym2 V)} (h : IsHC w S C) {K : Finset V}
    (hcl : ∀ x ∈ K, nbrs w S x ⊆ K) {a : V} (ha : a ∈ K) (haS : a ∈ S) : S ⊆ K :=
  fun _ hb => h.mem_of_closed (K := (· ∈ K)) (fun v _ hv ht => hcl v hv (h.mem_nbrs_of_mem ht))
    haS ha hb

/-- A Hamilton cycle containing a pattern `P` with at least `|S|` pairs is `P`. -/
theorem IsHC.eq_of_subset {C P : Finset (Sym2 V)} (h : IsHC w S C) (hP : P ⊆ C)
    (hc : S.card ≤ P.card) : C = P :=
  (eq_of_subset_of_card_le hP (by rw [h.card_eq]; exact hc)).symm

/-- **One candidate.** If every Hamilton cycle through `e` is `P`, then
`h(G, e) ≤ ∏_{P - e} w`. -/
theorem hcW_le_of_unique {e : Sym2 V} {P : Finset (Sym2 V)}
    (h : ∀ C, IsHC w S C → e ∈ C → C = P) : hcW w S e ≤ ∏ p ∈ P.erase e, w p := by
  classical
  rw [hcW]
  calc ∑ C ∈ (hcSet w S).filter (e ∈ ·), ∏ p ∈ C.erase e, w p
      ≤ ∑ C ∈ ({P} : Finset (Finset (Sym2 V))), ∏ p ∈ C.erase e, w p := by
        apply sum_le_sum_of_subset
        intro C hC
        obtain ⟨h1, h2⟩ := mem_filter.1 hC
        rw [h C (mem_hcSet.1 h1) h2]
        exact mem_singleton_self _
    _ = _ := sum_singleton _ _

/-- No Hamilton cycle through `e`: `h(G, e) = 0`. -/
theorem hcW_eq_zero_of_forall {e : Sym2 V} (h : ∀ C, IsHC w S C → e ∉ C) : hcW w S e = 0 := by
  rw [hcW_eq_hcE]
  exact hcE_eq_zero fun C hC hE => h C hC (hE (mem_singleton_self e))

/-! ### Cuts -/

/-- **The crossing edges of `K`**, read off the neighbours of its vertices. -/
theorem cross_subset_of {K : Finset V} {L : Finset (Sym2 V)}
    (h : ∀ a ∈ K, ∀ b ∈ nbrs w S a, b ∉ K → s(a, b) ∈ L) : cross K (edges w S) ⊆ L := by
  intro p hp
  obtain ⟨hpE, hp1⟩ := mem_cross.1 hp
  induction p using Sym2.ind with
  | h x y =>
    obtain ⟨hx, hy, hw, hxy⟩ := mk_mem_edges.1 hpE
    rcases (cross_mk_iff K hxy).1 hp1 with ⟨hxK, hyK⟩ | ⟨hxK, hyK⟩
    · exact h x hxK y (mem_nbrs.2 ⟨Ne.symm hxy, hy, hw⟩) hyK
    · rw [Sym2.eq_swap]
      exact h y hyK x (mem_nbrs.2 ⟨hxy, hx, by rw [Sym2.eq_swap]; exact hw⟩) hxK

/-- A cut and its complement have the same crossing edges. -/
theorem cross_sdiff {K : Finset V} : cross (S \ K) (edges w S) = cross K (edges w S) := by
  ext p
  simp only [mem_cross]
  refine and_congr_right fun hpE => ?_
  induction p using Sym2.ind with
  | h x y =>
    obtain ⟨hx, hy, -, hxy⟩ := mk_mem_edges.1 hpE
    rw [cross_mk_iff _ hxy, cross_mk_iff _ hxy]
    simp only [mem_sdiff]
    tauto

/-- **Pinning more pairs does not increase a count.** -/
theorem hcE_mono {E E' : Finset (Sym2 V)} (h : E' ⊆ E) : hcE w S E ≤ hcE w S E' := by
  classical
  rw [hcE, hcE]
  calc ∑ C ∈ (hcSet w S).filter (E ⊆ ·), ∏ p ∈ C \ E, w p
      ≤ ∑ C ∈ (hcSet w S).filter (E ⊆ ·), ∏ p ∈ C \ E', w p := by
        refine sum_le_sum fun C hC => ?_
        obtain ⟨h1, -⟩ := mem_filter.1 hC
        refine prod_le_prod_of_subset_of_one_le' (sdiff_subset_sdiff (subset_refl C) h) fun p hp _ => ?_
        exact Nat.one_le_iff_ne_zero.2
          (mem_edges.1 ((mem_hcSet.1 h1).subset (mem_sdiff.1 hp).1)).2.1
    _ ≤ _ := sum_le_sum_of_subset fun C hC =>
        mem_filter.2 ⟨(mem_filter.1 hC).1, h.trans (mem_filter.1 hC).2⟩

theorem hcE_le_hcW {E : Finset (Sym2 V)} {e : Sym2 V} (he : e ∈ E) : hcE w S E ≤ hcW w S e := by
  rw [hcW_eq_hcE]; exact hcE_mono (singleton_subset_iff.2 he)

/-! ### Boolean patterns for the small graphs -/

/-- Exactly two of three, as a Boolean. -/
def two3b (x y z : Bool) : Bool := (x && y && !z) || (x && !y && z) || (!x && y && z)

theorem two3b_of {p q r : Prop} [Decidable p] [Decidable q] [Decidable r] (h : Two3 p q r) :
    two3b (decide p) (decide q) (decide r) = true := by
  unfold Two3 at h
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> simp [two3b, h1, h2, h3]

/-- `two3b` at a vertex with three neighbours, for pairs written in any orientation. -/
theorem IsHC.two3b_at {C : Finset (Sym2 V)} (h : IsHC w S C) {v p q r : V} (hv : v ∈ S)
    (hn : nbrs w S v = {p, q, r}) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {e₁ e₂ e₃ : Sym2 V} (h₁ : s(v, p) = e₁) (h₂ : s(v, q) = e₂) (h₃ : s(v, r) = e₃) :
    two3b (decide (e₁ ∈ C)) (decide (e₂ ∈ C)) (decide (e₃ ∈ C)) = true := by
  subst h₁ h₂ h₃
  exact two3b_of (h.two_of_three hv hn hpq hpr hqr)

/-- Not all of four pairs. -/
theorem not_all4 {C : Finset (Sym2 V)} {p₁ p₂ p₃ p₄ : Sym2 V}
    (h : ¬ (p₁ ∈ C ∧ p₂ ∈ C ∧ p₃ ∈ C ∧ p₄ ∈ C)) :
    (decide (p₁ ∈ C) && decide (p₂ ∈ C) && decide (p₃ ∈ C) && decide (p₄ ∈ C)) = false := by
  by_cases h1 : p₁ ∈ C <;> by_cases h2 : p₂ ∈ C <;> by_cases h3 : p₃ ∈ C <;>
    by_cases h4 : p₄ ∈ C <;> simp_all

/-- `∀ b : Bool` as a Boolean. -/
def allB (f : Bool → Bool) : Bool := f false && f true

theorem allB_iff (f : Bool → Bool) : allB f = true ↔ ∀ b, f b = true := by
  simp only [allB, Bool.and_eq_true]
  constructor
  · rintro ⟨h1, h2⟩ b
    cases b <;> assumption
  · intro h
    exact ⟨h false, h true⟩

/-- **Counting through patterns.** If every Hamilton cycle lies in the list `L` of pairs (all of
weight at most 1) and its membership pattern on `L` is one of `pats`, then for each position `i`,
`h(G, L[i])` is at most the number of patterns with a `1` at `i`; so `h(G, e) ≤ B` for every `e`
when every column of `pats` has at most `B` ones. -/
theorem hcW_le_of_pats_all {e : Sym2 V} (L : List (Sym2 V)) (pats : List (List Bool)) (B n : ℕ)
    (hL : ∀ C, IsHC w S C → C ⊆ L.toFinset) (hw : ∀ p ∈ L, w p ≤ 1)
    (hpat : ∀ C, IsHC w S C → L.map (fun p => decide (p ∈ C)) ∈ pats) (hn : L.length ≤ n)
    (hB : ∀ i < n, (pats.filter (fun b => b.getD i false)).length ≤ B) :
    hcW w S e ≤ B := by
  classical
  by_cases hex : ∃ C, IsHC w S C ∧ e ∈ C
  · obtain ⟨C₀, hC₀, he₀⟩ := hex
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 (List.mem_toFinset.1 (hL C₀ hC₀ he₀))
    have hil : i < L.length := by
      by_contra hc
      rw [List.getElem?_eq_none (by omega)] at hi
      exact absurd hi (by simp)
    set pats' := pats.filter (fun b => b.getD i false) with hpats'
    have h1 : hcW w S e ≤ ((hcSet w S).filter (e ∈ ·)).card := by
      rw [hcW, card_eq_sum_ones]
      refine sum_le_sum fun C hC => prod_le_one' fun p hp => ?_
      have hC := mem_hcSet.1 (mem_filter.1 hC).1
      exact hw p (List.mem_toFinset.1 (hL C hC (mem_of_mem_erase hp)))
    have h2 : ((hcSet w S).filter (e ∈ ·)).card ≤ pats'.toFinset.card := by
      refine card_le_card_of_injOn (fun C => L.map (fun p => decide (p ∈ C))) ?_ ?_
      · intro C hC
        obtain ⟨h1, h2⟩ := mem_filter.1 hC
        refine List.mem_toFinset.2 (List.mem_filter.2 ⟨hpat C (mem_hcSet.1 h1), ?_⟩)
        simp [List.getD_eq_getElem?_getD, List.getElem?_map, hi, h2]
      · intro C₁ hC₁ C₂ hC₂ heq
        have hC₁' := mem_hcSet.1 (mem_filter.1 (mem_coe.1 hC₁)).1
        have hC₂' := mem_hcSet.1 (mem_filter.1 (mem_coe.1 hC₂)).1
        have hiff : ∀ p ∈ L, (p ∈ C₁ ↔ p ∈ C₂) := by
          have := List.map_inj_left.1 heq
          intro p hp
          simpa using this p hp
        ext p
        constructor
        · intro hp; exact (hiff p (List.mem_toFinset.1 (hL C₁ hC₁' hp))).1 hp
        · intro hp; exact (hiff p (List.mem_toFinset.1 (hL C₂ hC₂' hp))).2 hp
    exact h1.trans (h2.trans ((List.toFinset_card_le pats').trans (hB i (by omega))))
  · push_neg at hex
    rw [hcW_eq_zero_of_forall fun C hC he => hex C hC he]
    exact Nat.zero_le _

/-- Every Hamilton cycle lies in `L` when the named vertices `K` are closed under neighbours and
all their edges are listed in `L`. -/
theorem hc_subset_of_closed {K : Finset V} {L : List (Sym2 V)}
    (hcl : ∀ x ∈ K, ∀ t ∈ nbrs w S x, t ∈ K ∧ s(x, t) ∈ L) {a : V} (ha : a ∈ K) (haS : a ∈ S) :
    ∀ C, IsHC w S C → C ⊆ L.toFinset := by
  intro C hC p hp
  have hSK := hC.subset_of_closed (fun x hx t ht => (hcl x hx t ht).1) ha haS
  induction p using Sym2.ind with
  | h x y =>
    have hx := hSK (hC.inside hp x (Sym2.mem_mk_left _ _))
    exact List.mem_toFinset.2 (hcl x hx y (hC.mem_nbrs_of_mem hp)).2

end Eppstein
