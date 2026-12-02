import EppsteinClosureB
import EppsteinStep4

/-!
# Theorem B, the perfect matching bound, and Consequence B′ (Milestone 5)

* **`theoremB`** (internal, `proof.md` Part A, paper Theorem 2): every member `H = (w, S)` of the
  class `𝒢₅` that is not isomorphic to `K₂`, `C₆` or `J` has `φ(H) ≤ α^{−1}`. It is
  `thmB_of_closures` (`EppsteinThmBGen`) with the hypotheses discharged by the closure checks of
  `EppsteinClosureB` (`closure_sound`, `fam*_of_check`), the member data, `K₂` and the short
  cycles (`hsmall_of_cycles`, through the cycle identification `cycle_iso`).
* **`perfectMatchingBound : PerfectMatchingBound`**, the statement of `EppsteinDefs` for Mathlib
  graphs: connected, maximum degree `≤ 3`, `egirth ≥ 5`, a vertex of degree `≤ 2`, not isomorphic
  to `K₂`, `C₆`, `θ(3,3,3)` ⇒ `pm(H) ≤ 2^{(e − v/2 − 1)/3}`.
* **`consequenceB' : ConsequenceB'`** (the hypothesis of Theorem M, `EppsteinStep4`): for a
  simple cubic `G` and an edge `e` such that `G − e` is connected without 3- and 4-cycles,
  `pm(G − e)³ ≤ 2^{n−2}`.
-/

set_option linter.unusedSectionVars false

namespace Eppstein

open Finset Cl

/-! ### Theorem B -/

theorem thrB_sound {V : Type*} [DecidableEq V] (w : Sym2 V → ℕ) (S : Finset V)
    (h : thrB (pm w S) (edges w S).card S.card = true) : phi w S ≤ alpha⁻¹ :=
  (phi_le_invAlpha_iff S).2 (of_decide_eq_true h)

/-- **Theorem B** (internal form): a member of `𝒢₅` not isomorphic to `K₂`, `C₆` or `J` has
`φ ≤ α^{−1}`. -/
theorem theoremB {V : Type*} [DecidableEq V] (w : Sym2 V → ℕ) :
    ∀ S : Finset V, InClass 5 w S → ¬ IsoExc (memL MSB) w S → phi w S ≤ alpha⁻¹ :=
  thmB_of_closures (memberHyp_of membersB_ok 5 w) (hK2_of (k := 0) (by decide) rfl 5 w)
    (hsmall_of_cycles (j₀ := 4) (fun n h1 h2 h3 => by
      interval_cases n
      · exact absurd h3 (by decide)
      · exact ⟨1, by decide, rfl⟩
      · exact absurd h3 (by decide)) w)
    (fam2_of_check (checked_of checkB_fam2) (thrB_sound w))
    (fam3a₁_of_check (checked_of checkB_fam3a1) (thrB_sound w))
    (fam3a₂_of_check (checked_of checkB_fam3a2) (thrB_sound w))
    (fam3c₁_of_check (checked_of checkB_fam3c1) (thrB_sound w))
    (fam3c₂_of_check (checked_of checkB_fam3c2) (thrB_sound w))

/-- A member of the exceptional list on `Fin n`. -/
theorem mem_memL {MS : List Mem} {n : ℕ} {wM : Sym2 (Fin n) → ℕ} (h : wM ∈ memL MS n) :
    ∃ M ∈ MS, M.n = n ∧ wM = M.w n := by
  simp only [memL, List.mem_map, List.mem_filter, beq_iff_eq] at h
  obtain ⟨M, ⟨hM, hMn⟩, rfl⟩ := h
  exact ⟨M, hM, hMn, rfl⟩

theorem mem_MSB {M : Mem} (h : M ∈ MSB) : M = memK2 ∨ M = memCyc 6 ∨ M = memJ := by
  simpa [MSB] using h

/-! ### The bridge to Mathlib graphs -/

section Bridge

variable {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

theorem wOf_ne_zero_iff {x y : V} : wOf H s(x, y) ≠ 0 ↔ H.Adj x y := by
  simp [wOf, SimpleGraph.mem_edgeFinset]

theorem gAdj_wOf_iff {x y : V} : GAdj (wOf H) Finset.univ x y ↔ H.Adj x y := by
  rw [GAdj, wOf_ne_zero_iff]
  simp only [Finset.mem_univ, true_and]
  exact ⟨fun h => h.2, fun h => ⟨H.ne_of_adj h, h⟩⟩

theorem nbrs_wOf (v : V) : nbrs (wOf H) Finset.univ v = H.neighborFinset v := by
  ext t
  rw [mem_nbrs, SimpleGraph.mem_neighborFinset, wOf_ne_zero_iff]
  simp only [Finset.mem_univ, true_and]
  exact ⟨fun h => h.2, fun h => ⟨(H.ne_of_adj h).symm, h⟩⟩

theorem card_nbrs_wOf (v : V) :
    (nbrs (wOf H) Finset.univ v).card = Nat.card (H.neighborSet v) := by
  rw [nbrs_wOf, natCard_neighborSet, SimpleGraph.card_neighborFinset_eq_degree]

theorem gconn_wOf (h : H.Connected) : GConn (wOf H) Finset.univ := by
  refine ⟨Finset.univ_nonempty_iff.2 h.nonempty, fun a _ b _ => ?_⟩
  have := (SimpleGraph.reachable_iff_reflTransGen a b).1 (h.preconnected a b)
  exact Relation.ReflTransGen.mono (fun x y hxy => (gAdj_wOf_iff H).2 hxy) this

/-- **Girth**: `5 ≤ egirth` gives no cycle of length 3 or 4. -/
theorem girthGe5_wOf (h : 5 ≤ H.egirth) : GirthGe 5 (wOf H) Finset.univ := by
  intro a t hc
  obtain ⟨hlen, hnd, -, hch⟩ := hc
  by_contra hlt
  push_neg at hlt
  have hcyc : ∀ (u : V) (W : H.Walk u u), W.IsCycle → 5 ≤ W.length := by
    intro u W hW
    have := (SimpleGraph.le_egirth.1 h) u W hW
    exact_mod_cast this
  rcases (show t.length = 2 ∨ t.length = 3 by omega) with h2 | h3
  · obtain ⟨b, c, rfl⟩ : ∃ b c, t = [b, c] := by
      match t, h2 with
      | [b, c], _ => exact ⟨b, c, rfl⟩
    simp only [List.cons_append, List.nil_append, List.chain_cons, List.Chain.nil,
      and_true] at hch
    obtain ⟨hab, hbc, hca⟩ := hch
    rw [gAdj_wOf_iff] at hab hbc hca
    have hab' : a ≠ b := fun e => by subst e; simp at hnd
    have hac' : a ≠ c := fun e => by subst e; simp at hnd
    have hbc' : b ≠ c := fun e => by subst e; simp at hnd
    have := hcyc a (.cons hab (.cons hbc (.cons hca .nil))) (by
      rw [SimpleGraph.Walk.cons_isCycle_iff]
      refine ⟨?_, ?_⟩
      · rw [SimpleGraph.Walk.isPath_def]
        simp [hbc', Ne.symm hab', Ne.symm hac']
      · simp [Sym2.eq_iff, hab', hac', hbc', Ne.symm hab', Ne.symm hac', Ne.symm hbc'])
    simp at this
  · obtain ⟨b, c, d, rfl⟩ : ∃ b c d, t = [b, c, d] := by
      match t, h3 with
      | [b, c, d], _ => exact ⟨b, c, d, rfl⟩
    simp only [List.cons_append, List.nil_append, List.chain_cons, List.Chain.nil,
      and_true] at hch
    obtain ⟨hab, hbc, hcd, hda⟩ := hch
    rw [gAdj_wOf_iff] at hab hbc hcd hda
    have hab' : a ≠ b := fun e => by subst e; simp at hnd
    have hac' : a ≠ c := fun e => by subst e; simp at hnd
    have had' : a ≠ d := fun e => by subst e; simp at hnd
    have hbc' : b ≠ c := fun e => by subst e; simp at hnd
    have hbd' : b ≠ d := fun e => by subst e; simp at hnd
    have hcd' : c ≠ d := fun e => by subst e; simp at hnd
    have := hcyc a (.cons hab (.cons hbc (.cons hcd (.cons hda .nil)))) (by
      rw [SimpleGraph.Walk.cons_isCycle_iff]
      refine ⟨?_, ?_⟩
      · rw [SimpleGraph.Walk.isPath_def]
        simp [hbc', hbd', hcd', Ne.symm hab', Ne.symm hac', Ne.symm had']
      · simp [Sym2.eq_iff, hab', hac', had', hbc', hbd', hcd', Ne.symm hab', Ne.symm hac',
          Ne.symm had', Ne.symm hbc', Ne.symm hbd', Ne.symm hcd'])
    simp at this

/-- An isomorphism `IsoOn` from a member onto `(wOf H, univ)` is a graph isomorphism. -/
theorem nonempty_iso_of_isoOn {n : ℕ} {M : Mem} {G : SimpleGraph (Fin n)}
    (hG : ∀ i j : Fin n, G.Adj i j ↔ M.adjB i.1 j.1 = true) {e : Fin n → V}
    (he : IsoOn e (M.w n) Finset.univ (wOf H) Finset.univ) : Nonempty (H ≃g G) := by
  have hinj : Function.Injective e := fun a b h => he.inj a (Finset.mem_univ _) b
    (Finset.mem_univ _) h
  have hsurj : Function.Surjective e := by
    intro v
    obtain ⟨a, -, rfl⟩ := he.exists_pre (Finset.mem_univ v)
    exact ⟨a, rfl⟩
  let σ : Fin n ≃ V := Equiv.ofBijective e ⟨hinj, hsurj⟩
  have hσ : ∀ i, σ i = e i := fun i => rfl
  let φ : G ≃g H := ⟨σ, fun {a b} => by
    show H.Adj (σ a) (σ b) ↔ G.Adj a b
    rw [hσ, hσ]
    by_cases hab : a = b
    · subst hab
      simp only [SimpleGraph.irrefl]
    · rw [← wOf_ne_zero_iff, ← he.adj a (Finset.mem_univ _) b (Finset.mem_univ _) hab,
        Mem.w_ne_zero, hG]⟩
  exact ⟨φ.symm⟩

theorem adj_K2 : ∀ i j : Fin 2, K2.Adj i j ↔ memK2.adjB i.1 j.1 = true := by decide

theorem adj_C6 : ∀ i j : Fin 6, C6.Adj i j ↔ (memCyc 6).adjB i.1 j.1 = true := by
  intro i j
  rw [show C6 = SimpleGraph.cycleGraph (4 + 2) from rfl, SimpleGraph.cycleGraph_adj]
  revert i j
  decide

theorem adj_J : ∀ i j : Fin 8, thetaJ.Adj i j ↔ memJ.adjB i.1 j.1 = true := by
  intro i j
  simp only [thetaJ, SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert i j
  decide

/-- **`¬ IsoExc`** from the three non-isomorphisms of `PerfectMatchingBound`. -/
theorem not_isoExc_wOf (hK2 : IsEmpty (H ≃g K2)) (hC6 : IsEmpty (H ≃g C6))
    (hJ : IsEmpty (H ≃g thetaJ)) : ¬ IsoExc (memL MSB) (wOf H) Finset.univ := by
  rintro ⟨n, wM, hwM, e, he⟩
  obtain ⟨M, hM, rfl, rfl⟩ := mem_memL hwM
  rcases mem_MSB hM with rfl | rfl | rfl
  · exact hK2.false (nonempty_iso_of_isoOn H adj_K2 he).some
  · exact hC6.false (nonempty_iso_of_isoOn H adj_C6 he).some
  · exact hJ.false (nonempty_iso_of_isoOn H adj_J he).some

end Bridge

/-- **The perfect matching bound** (paper Theorem 2, `proof.md` Theorem B). -/
theorem perfectMatchingBound : PerfectMatchingBound := by
  intro V _ H hconn hdeg hgirth hmin hK2 hC6 hJ
  classical
  have hcls : InClass 5 (wOf H) Finset.univ := by
    refine ⟨gconn_wOf H hconn, fun v _ => ?_, girthGe5_wOf H hgirth, ?_⟩
    · rw [card_nbrs_wOf]; exact hdeg v
    · obtain ⟨v, hv⟩ := hmin
      exact ⟨v, Finset.mem_univ v, by rw [card_nbrs_wOf]; exact hv⟩
  have hB := theoremB (wOf H) Finset.univ hcls (not_isoExc_wOf H hK2 hC6 hJ)
  rw [phi_le_invAlpha_iff_real, pm_wOf] at hB
  have hk : kk (wOf H) Finset.univ =
      (Nat.card H.edgeSet : ℝ) - (Fintype.card V : ℝ) / 2 := by
    rw [kk, edges_wOf, Finset.card_univ, SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card]
  rw [hk] at hB
  exact hB

/-! ### Consequence B′ -/

section BPrime

variable {V : Type} [DecidableEq V] {w : Sym2 V → ℕ} {S : Finset V}

theorem mem_nbrs_delEdge {x y v t : V} :
    t ∈ nbrs (delEdge w s(x, y)) S v ↔ t ∈ nbrs w S v ∧ s(v, t) ≠ s(x, y) := by
  simp only [mem_nbrs, delEdge]
  constructor
  · rintro ⟨h1, h2, h3⟩
    by_cases h : s(v, t) = s(x, y)
    · rw [if_pos h] at h3; exact absurd rfl h3
    · rw [if_neg h] at h3; exact ⟨⟨h1, h2, h3⟩, h⟩
  · rintro ⟨⟨h1, h2, h3⟩, h⟩
    exact ⟨h1, h2, by rw [if_neg h]; exact h3⟩

/-- **Consequence B′** of Theorem B. -/
theorem consequenceB' : ConsequenceB' := by
  intro V _ w S hcub hsimp e he hconn hnsc
  induction e using Sym2.ind with
  | h x y =>
  obtain ⟨hx, hy, hw, hxy⟩ := mk_mem_edges.1 he
  have h3 : ∀ v ∈ S, (nbrs w S v).card = 3 := fun v hv => card_nbrs_of_simple hcub hsimp hv
  have hyx : y ∈ nbrs w S x := (mem_nbrs_iff_mem_edges hx).2 he
  have hxy' : x ∈ nbrs w S y := nbrs_symm' hx hyx
  have hdeg : ∀ v ∈ S, (nbrs (delEdge w s(x, y)) S v).card =
      if v = x ∨ v = y then 2 else 3 := by
    intro v hv
    by_cases hvx : v = x
    · subst hvx
      have : nbrs (delEdge w s(v, y)) S v = (nbrs w S v).erase y := by
        ext t
        rw [mem_nbrs_delEdge, Finset.mem_erase, and_comm]
        apply and_congr_left'
        exact ⟨fun h e => h (by rw [e]), fun h e => h (Sym2.congr_right.1 e)⟩
      rw [this, Finset.card_erase_of_mem hyx, h3 v hv, if_pos (Or.inl rfl)]
    by_cases hvy : v = y
    · subst hvy
      have : nbrs (delEdge w s(x, v)) S v = (nbrs w S v).erase x := by
        ext t
        rw [mem_nbrs_delEdge, Finset.mem_erase, and_comm]
        apply and_congr_left'
        constructor
        · intro h e; apply h; rw [e, Sym2.eq_swap]
        · intro h e; apply h; rw [Sym2.eq_swap] at e; exact Sym2.congr_left.1 e
      rw [this, Finset.card_erase_of_mem hxy', h3 v hv, if_pos (Or.inr rfl)]
    · have : nbrs (delEdge w s(x, y)) S v = nbrs w S v := by
        ext t
        rw [mem_nbrs_delEdge]
        refine ⟨fun h => h.1, fun h => ⟨h, fun e => ?_⟩⟩
        rcases Sym2.eq_iff.1 e with ⟨e1, -⟩ | ⟨e1, -⟩
        · exact hvx e1
        · exact hvy e1
      rw [this, h3 v hv, if_neg (by tauto)]
  -- `G − e` is in the class `𝒢₅`
  have hcls : InClass 5 (delEdge w s(x, y)) S := by
    refine ⟨⟨⟨x, hx⟩, fun a ha b hb => ?_⟩, fun v hv => ?_, ?_, ⟨x, hx, by rw [hdeg x hx]; simp⟩⟩
    · exact Relation.ReflTransGen.mono (fun p q hpq => by
        obtain ⟨hp, hq, hw', hne⟩ := mk_mem_edges.1 hpq
        exact ⟨hp, hq, hne, hw'⟩) (hconn a ha b hb)
    · rw [hdeg v hv]; split_ifs <;> norm_num
    · intro a t hc
      obtain ⟨hlen, hnd, hmem, hch⟩ := hc
      rcases Nat.lt_or_ge (t.length + 1) 5 with hlt | hge
      swap
      · exact hge
      exfalso
      have hE : ∀ {p q : V}, GAdj (delEdge w s(x, y)) S p q →
          s(p, q) ∈ edges (delEdge w s(x, y)) S := fun h =>
        mk_mem_edges.2 ⟨h.1, h.2.1, h.2.2.2, h.2.2.1⟩
      rcases (show t.length = 2 ∨ t.length = 3 by omega) with h2 | h3
      · obtain ⟨b, c, rfl⟩ : ∃ b c, t = [b, c] := by
          match t, h2 with
          | [b, c], _ => exact ⟨b, c, rfl⟩
        simp only [List.cons_append, List.nil_append, List.chain_cons, List.Chain.nil,
          and_true] at hch
        exact hnsc.1 a b c (hE hch.1) (hE hch.2.1) (hE hch.2.2)
      · obtain ⟨b, c, d, rfl⟩ : ∃ b c d, t = [b, c, d] := by
          match t, h3 with
          | [b, c, d], _ => exact ⟨b, c, d, rfl⟩
        simp only [List.cons_append, List.nil_append, List.chain_cons, List.Chain.nil,
          and_true] at hch
        simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, List.not_mem_nil,
          or_false, not_or, List.nodup_nil, and_true] at hnd
        exact hnsc.2 a b c d hnd.1.2.1 hnd.2.1.2 (hE hch.1) (hE hch.2.1) (hE hch.2.2.1)
          (hE hch.2.2.2)
  -- `G − e` is not exceptional: compare degrees
  have hS4 : 4 ≤ S.card := by
    have := Finset.card_le_card (insert_subset hx (nbrs_subset_self (w := w) (S := S) x))
    rw [Finset.card_insert_of_not_mem (not_mem_nbrs_self x), h3 x hx] at this
    exact this
  have hnexc : ¬ IsoExc (memL MSB) (delEdge w s(x, y)) S := by
    rintro ⟨n, wM, hwM, f, hf⟩
    obtain ⟨M, hM, rfl, rfl⟩ := mem_memL hwM
    have hdegf : ∀ i : Fin M.n, (nbrs (M.w M.n) Finset.univ i).card ∈ ({2, 3} : Finset ℕ) := by
      intro i
      rw [← hf.card_nbrs (Finset.mem_univ i), hdeg _ (hf.mem_of_mem (Finset.mem_univ i))]
      split_ifs <;> simp
    rcases mem_MSB hM with rfl | rfl | rfl
    · have := hdegf ⟨0, by decide⟩
      revert this
      decide
    · -- every vertex of `G − e` has degree 2, but `|S| ≥ 4`
      obtain ⟨v, hv, hvxy⟩ := Finset.exists_mem_not_mem_of_card_lt_card
        (s := {x, y}) (t := S) (by have := Finset.card_le_two (a := x) (b := y); omega)
      have hvx : v ≠ x := fun e => hvxy (by rw [e]; simp)
      have hvy : v ≠ y := fun e => hvxy (by rw [e]; simp)
      have hall : ∀ i : Fin 6, (nbrs ((memCyc 6).w 6) Finset.univ i).card = 2 := by decide
      obtain ⟨i, -, rfl⟩ := hf.exists_pre hv
      have h2 : (nbrs ((memCyc 6).w (memCyc 6).n) Finset.univ i).card = 2 := hall i
      rw [← hf.card_nbrs (Finset.mem_univ i), hdeg _ hv, if_neg (by tauto)] at h2
      exact absurd h2 (by norm_num)
    · -- `J` has three vertices of degree 2 (`1, 2, 3`), `G − e` only two
      have hJdeg : ∀ i : Fin 8, i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 →
          (nbrs (memJ.w 8) Finset.univ i).card = 2 := by decide
      have hdeg2 : ∀ i : Fin memJ.n, (nbrs (memJ.w memJ.n) Finset.univ i).card = 2 →
          f i = x ∨ f i = y := by
        intro i hi
        rw [← hf.card_nbrs (Finset.mem_univ i), hdeg _ (hf.mem_of_mem (Finset.mem_univ i))] at hi
        by_cases hcon : f i = x ∨ f i = y
        · exact hcon
        · rw [if_neg hcon] at hi; exact absurd hi (by norm_num)
      have h1 := hdeg2 ⟨1, by decide⟩ (hJdeg ⟨1, by decide⟩ (by decide))
      have h2 := hdeg2 ⟨2, by decide⟩ (hJdeg ⟨2, by decide⟩ (by decide))
      have h3' := hdeg2 ⟨3, by decide⟩ (hJdeg ⟨3, by decide⟩ (by decide))
      have hinj : ∀ i j : Fin memJ.n, f i = f j → i = j := fun i j e =>
        hf.inj i (Finset.mem_univ _) j (Finset.mem_univ _) e
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3' with h3' | h3' <;>
        first
        | exact absurd (hinj _ _ (h1.trans h2.symm)) (by decide)
        | exact absurd (hinj _ _ (h1.trans h3'.symm)) (by decide)
        | exact absurd (hinj _ _ (h2.trans h3'.symm)) (by decide)
  -- the bound
  have hB := theoremB (delEdge w s(x, y)) S hcls hnexc
  rw [phi_le_invAlpha_iff] at hB
  have hcardE : (edges (delEdge w s(x, y)) S).card + 1 = (edges w S).card := by
    have : edges (delEdge w s(x, y)) S = (edges w S).erase s(x, y) := by
      ext p
      rw [mem_edges_delEdge, Finset.mem_erase, and_comm]
    rw [this, Finset.card_erase_add_one he]
  have hhand : 2 * (edges w S).card = 3 * S.card := by
    rw [← sum_card_nbrs, Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul, mul_comm]
  have hk : (edges (delEdge w s(x, y)) S).card - S.card / 2 = S.card - 2 + 1 := by omega
  rw [hk, pow_succ 2 (S.card - 2)] at hB
  omega

end BPrime

end Eppstein
