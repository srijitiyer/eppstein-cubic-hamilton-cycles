import EppsteinGirth7

/-!
# Part E: the case split of Theorem E (Milestone 7)

`proof.md` Part E, paper proof of Theorem `exact`. Let `G = (w, T)` be a 3-edge-connected simple
cubic graph of girth at least 5 with `n ≡ 2 (mod 3)`, `n ≥ 16`. Then (`partE_step`)

  `h(G) ≤ 2^⌊n/3⌋`, or `G` has an **excess configuration** (`ExcessFrame w T`),

given the bound `E(n − 4) ≤ 2^⌊(n−4)/3⌋` on simple cubic graphs on `n − 4` vertices (used only for
adjacent pentagon ports). The cases:
* **girth ≥ 7**: Corollary D6 (`hcTot_le_girth7`);
* **girth 5** (`pent_case`): a 5-cycle; adjacent ports `pᵢ ∼ pᵢ₊₂` give E4 (`pent_adjacent_F`,
  after rotating the pentagon); otherwise the pentagon expansion (`hcTot_le_pent`) unless some
  configuration is excess;
* **girth 6** (`hex_case`): a 6-cycle; without adjacent opposite ports the hexagon expansion
  (`hcTot_le_hex`); with `pᵢ ∼ pᵢ₊₃` the `θ`-expansion (`hcTot_le_theta`, after rotating the
  hexagon), where the Heawood pattern is excluded by `n ≠ 14` (`Theta.card_of_full`); in both
  cases unless some configuration is excess.

**`ExcessFrame w T`** collects the excess outcomes, each with the frame embedding, the exact port
adjacencies and a configuration `μ` whose child is `Excess`. This is the hypothesis of the
excess-case check of Milestone 8.
-/

set_option linter.unusedSectionVars false

namespace Eppstein

open Finset

variable {V : Type*} [DecidableEq V] {w : Sym2 V → ℕ} {T : Finset V}

theorem GirthGe.of_le {g g' : ℕ} (h : GirthGe g w T) (hle : g' ≤ g) : GirthGe g' w T :=
  fun a t ht => hle.trans (h a t ht)

/-- **The excess outcomes of Part E** (`proof.md` E6): an embedded frame (pentagon with no adjacent
ports; hexagon at girth 6 with no adjacent ports; `θ(3,3,3)` at girth 6 with port adjacencies
`A ⊊ thetaPairs`) one of whose configurations has an excess child. -/
def ExcessFrame (w : Sym2 V → ℕ) (T : Finset V) : Prop :=
  (∃ v p : ℕ → V, FrameEmb pent w T v p ∧ PortAdj pent w p [] ∧
      ∃ μ ∈ pent.confMus, Excess w (T \ frameU pent v p μ)) ∨
    (GirthGe 6 w T ∧ ∃ v p : ℕ → V, FrameEmb hex w T v p ∧ PortAdj hex w p [] ∧
      ∃ μ ∈ hex.confMus, Excess w (T \ frameU hex v p μ)) ∨
    (GirthGe 6 w T ∧ ∃ (v p : ℕ → V) (A : List (ℕ × ℕ)), FrameEmb theta w T v p ∧
      PortAdj theta w p A ∧ A ∈ thetaPairs.sublists ∧ A ≠ thetaPairs ∧
      ∃ μ ∈ theta.confMus, Excess w (T \ frameU theta v p μ))

/-- **Girth 5** (`proof.md` E4): adjacent pentagon ports (E4), or the pentagon expansion, or an
excess configuration of the pentagon. -/
theorem pent_case (hG : IsCubicMG w T) (hs : IsSimpleMG w T) (hec : EC3 w T)
    (hg : GirthGe 5 w T) {a b c d e : V} (hcyc : IsCycleL w T a [b, c, d, e])
    (hn : T.card % 3 = 2) (hbig : 10 < T.card)
    (hB : ∀ (w' : Sym2 V → ℕ) (S' : Finset V), IsCubicMG w' S' → IsSimpleMG w' S' →
      S'.card + 4 = T.card → hcTot w' S' ≤ 2 ^ ((T.card - 4) / 3)) :
    hcTot w T ≤ 2 ^ (T.card / 3) ∨
      ∃ v p : ℕ → V, FrameEmb pent w T v p ∧ PortAdj pent w p [] ∧
        ∃ μ ∈ pent.confMus, Excess w (T \ frameU pent v p μ) := by
  obtain ⟨pa, pb, pc, pd, pe, P⟩ := pent_of_cycle hG hs hg hcyc
  by_cases h₁ : GAdj w T pa pc
  · exact Or.inl (pent_adjacent_F hG hs hg P h₁ hn (by omega) hB)
  by_cases h₂ : GAdj w T pb pd
  · exact Or.inl (pent_adjacent_F hG hs hg P.rotate h₂ hn (by omega) hB)
  by_cases h₃ : GAdj w T pc pe
  · exact Or.inl (pent_adjacent_F hG hs hg P.rotate.rotate h₃ hn (by omega) hB)
  by_cases h₄ : GAdj w T pd pa
  · exact Or.inl (pent_adjacent_F hG hs hg P.rotate.rotate.rotate h₄ hn (by omega) hB)
  by_cases h₅ : GAdj w T pe pb
  · exact Or.inl (pent_adjacent_F hG hs hg P.rotate.rotate.rotate.rotate h₅ hn (by omega) hB)
  have hA := P.portAdj_nil h₁ h₂ h₃ h₄ h₅
  by_cases hx : ∃ μ ∈ pent.confMus, Excess w (T \ frameU pent (Pent.pv a b c d e pa pb pc pd pe)
      (Pent.pp a b c d e pa pb pc pd pe) μ)
  · exact Or.inr ⟨_, _, P.frameEmb, hA, hx⟩
  · push_neg at hx
    exact Or.inl (hcTot_le_pent hG hs hec hg P.frameEmb hA hn hbig hx)

/-- **Girth 6** (`proof.md` E5): the hexagon expansion, the `θ`-expansion, or an excess
configuration of one of them. -/
theorem hex_case (hG : IsCubicMG w T) (hs : IsSimpleMG w T) (hec : EC3 w T)
    (hg : GirthGe 6 w T) {a b c d e f : V} (hcyc : IsCycleL w T a [b, c, d, e, f])
    (hn : T.card % 3 = 2) (hbig : 14 < T.card) :
    hcTot w T ≤ 2 ^ (T.card / 3) ∨
      (∃ v p : ℕ → V, FrameEmb hex w T v p ∧ PortAdj hex w p [] ∧
        ∃ μ ∈ hex.confMus, Excess w (T \ frameU hex v p μ)) ∨
      (∃ (v p : ℕ → V) (A : List (ℕ × ℕ)), FrameEmb theta w T v p ∧ PortAdj theta w p A ∧
        A ∈ thetaPairs.sublists ∧ A ≠ thetaPairs ∧
        ∃ μ ∈ theta.confMus, Excess w (T \ frameU theta v p μ)) := by
  have hg5 := hg.of_le (by norm_num : 5 ≤ 6)
  obtain ⟨pa, pb, pc, pd, pe, pf, H⟩ := hex_of_cycle hG hs hg hcyc
  have hconn := gconn_of_ec3 hec H.ha
  -- a hexagon with adjacent opposite ports `p₀ ∼ p₃`: the `θ`-expansion
  have TH : ∀ {a b c d e f pa pb pc pd pe pf : V}, Hex w T a b c d e f pa pb pc pd pe pf →
      GAdj w T pa pd →
      hcTot w T ≤ 2 ^ (T.card / 3) ∨
        (∃ v p : ℕ → V, FrameEmb hex w T v p ∧ PortAdj hex w p [] ∧
          ∃ μ ∈ hex.confMus, Excess w (T \ frameU hex v p μ)) ∨
        (∃ (v p : ℕ → V) (A : List (ℕ × ℕ)), FrameEmb theta w T v p ∧ PortAdj theta w p A ∧
          A ∈ thetaPairs.sublists ∧ A ≠ thetaPairs ∧
          ∃ μ ∈ theta.confMus, Excess w (T \ frameU theta v p μ)) := by
    intro a b c d e f pa pb pc pd pe pf H had
    obtain ⟨xa, xd, Θ⟩ := H.theta hG hs hg had
    have hAne : Theta.adjPairs w a b c d e f pa pd pb pc pe pf xa xd ≠ thetaPairs := fun h => by
      have := Θ.card_of_full hG hs hconn h
      omega
    by_cases hx : ∃ μ ∈ theta.confMus, Excess w (T \ frameU theta
        (Theta.tv a b c d e f pa pd pb pc pe pf xa xd) (Theta.tp a b c d e f pa pd pb pc pe pf xa xd) μ)
    · exact Or.inr (Or.inr ⟨_, _, _, Θ.frameEmb, Θ.portAdj, Θ.adjPairs_sublist, hAne, hx⟩)
    · push_neg at hx
      exact Or.inl (hcTot_le_theta hG hs hec hg5 Θ.frameEmb Θ.portAdj Θ.adjPairs_sublist hAne
        hn hbig hx)
  by_cases h₁ : GAdj w T pa pd
  · exact TH H h₁
  by_cases h₂ : GAdj w T pb pe
  · exact TH H.rotate h₂
  by_cases h₃ : GAdj w T pc pf
  · exact TH H.rotate.rotate h₃
  have hA := H.portAdj_nil h₁ h₂ h₃
  by_cases hx : ∃ μ ∈ hex.confMus, Excess w (T \ frameU hex (Hex.hv a b c d e f pa pb pc pd pe pf)
      (Hex.hp a b c d e f pa pb pc pd pe pf) μ)
  · exact Or.inr (Or.inl ⟨_, _, H.frameEmb, hA, hx⟩)
  · push_neg at hx
    exact Or.inl (hcTot_le_hex hG hs hec hg5 H.frameEmb hA hn (by omega) hx)

/-- **Part E, the case split of Theorem E** (`proof.md` Part E): for a 3-edge-connected simple cubic
graph of girth at least 5 on `n ≥ 16` vertices with `n ≡ 2 (mod 3)`, either `h(G) ≤ 2^⌊n/3⌋`, or
some frame has an excess configuration (`ExcessFrame`, Milestone 8). The hypothesis `hB` is the
bound on simple cubic graphs on `n − 4` vertices (used for adjacent pentagon ports, E4). -/
theorem partE_step (hG : IsCubicMG w T) (hs : IsSimpleMG w T) (hec : EC3 w T)
    (hg : GirthGe 5 w T) (hn : T.card % 3 = 2) (h16 : 16 ≤ T.card)
    (hB : ∀ (w' : Sym2 V → ℕ) (S' : Finset V), IsCubicMG w' S' → IsSimpleMG w' S' →
      S'.card + 4 = T.card → hcTot w' S' ≤ 2 ^ ((T.card - 4) / 3)) :
    hcTot w T ≤ 2 ^ (T.card / 3) ∨ ExcessFrame w T := by
  rcases girth_cases hg with ⟨a, b, c, d, e, h5⟩ | ⟨hg6, a, b, c, d, e, f, h6⟩ | hg7
  · rcases pent_case hG hs hec hg h5 hn (by omega) hB with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rcases hex_case hG hs hec hg6 h6 hn (by omega) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl ⟨hg6, h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hg6, h⟩))
  · exact Or.inl (hcTot_le_girth7 hG hs hec hg7 h16)

/-- **The excess case through E2**: if the expansion sum of the excess frame is at most
`2^⌊n/3⌋` (the content of Milestone 8's check), so is `h(G)`. -/
theorem hcTot_le_of_expSum {F : FramePat} (hF : F.wf = true) {v p : ℕ → V}
    (hG : IsCubicMG w T) (hs : IsSimpleMG w T) (hR : FrameEmb F w T v p) {j₀ : ℕ}
    (hj₀ : j₀ ∈ F.port) {B : ℕ} (hX : expSum w T (frameS F v) ≤ B) : hcTot w T ≤ B :=
  (hcTot_le_expansion hG hs (FrameEmb.frameS_subset hF hR) (hR.pmem j₀ hj₀)
    (FrameEmb.p_not_mem hF hR hj₀)).trans hX

/-! ### Girth 7 needs 22 vertices -/

theorem GirthGe.no6 {g : ℕ} (h : GirthGe g w T) (hg : 7 ≤ g) {a b c d e f : V}
    (hab : GAdj w T a b) (hbc : GAdj w T b c) (hcd : GAdj w T c d) (hde : GAdj w T d e)
    (hef : GAdj w T e f) (hfa : GAdj w T f a) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbd : b ≠ d) (hbe : b ≠ e) (hbf : b ≠ f) (hce : c ≠ e) (hcf : c ≠ f) (hdf : d ≠ f) :
    False := by
  have hc : IsCycleL w T a [b, c, d, e, f] := by
    refine ⟨by simp, ?_, ?_, ?_⟩
    · have h1 := hab.2.2.1
      have h2 := hbc.2.2.1
      have h3 := hcd.2.2.1
      have h4 := hde.2.2.1
      have h5 := hef.2.2.1
      have h6 := hfa.2.2.1
      nodup_tac
    · intro x hx
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [hab.1, hbc.1, hcd.1, hde.1, hef.1, hfa.1]
    · simp only [List.cons_append, List.nil_append, List.chain_cons, List.Chain.nil, and_true]
      exact ⟨hab, hbc, hcd, hde, hef, hfa⟩
  have := h a [b, c, d, e, f] hc
  simp at this
  omega

/-- **Girth at least 7 forces `n ≥ 22`** (`proof.md` Part E, the `n = 20` paragraph): the vertices
at distance at most 3 from a vertex form a tree with `1 + 3 + 6 + 12` vertices. -/
theorem card_ge_of_girth7 (hG : IsCubicMG w T) (hs : IsSimpleMG w T) (hg : GirthGe 7 w T)
    {r : V} (hr : r ∈ T) : 22 ≤ T.card := by
  have h3 : ∀ x ∈ T, (nbrs w T x).card = 3 := fun x hx => card_nbrs_of_simple hG hs hx
  have T3 := fun {x y z : V} => hg.no3 (by norm_num) (a := x) (b := y) (c := z)
  have T4 := fun {x y z u : V} => hg.no4 (by norm_num) (a := x) (b := y) (c := z) (d := u)
  have T5 := fun {x y z u t : V} => hg.no5 (by norm_num) (a := x) (b := y) (c := z) (d := u) (e := t)
  have T6 := fun {x y z u t q : V} =>
    hg.no6 (le_refl 7) (a := x) (b := y) (c := z) (d := u) (e := t) (f := q)
  -- children of `x` away from its parent `p`
  have hch : ∀ {x p : V}, x ∈ T → p ∈ nbrs w T x → ((nbrs w T x).erase p).card = 2 := by
    intro x p hx hp; rw [card_erase_of_mem hp, h3 x hx]
  have mT : ∀ {x y : V}, y ∈ nbrs w T x → y ∈ T := fun h => mem_S_of_nbrs h
  -- level 1
  have L1 : ∀ {x : V}, x ∈ nbrs w T r → x ∈ T ∧ GAdj w T r x := fun h => ⟨mT h, gadj_of_mem_nbrs hr h⟩
  -- level 2: `y ∈ ch x r`
  have L2 : ∀ {x y : V}, x ∈ nbrs w T r → y ∈ (nbrs w T x).erase r →
      y ∈ T ∧ y ≠ r ∧ GAdj w T x y := by
    intro x y hx hy
    obtain ⟨hyr, hyx⟩ := mem_erase.1 hy
    exact ⟨mT hyx, hyr, gadj_of_mem_nbrs (mT hx) hyx⟩
  -- level 3: `c ∈ ch y x`
  have L3 : ∀ {x y c : V}, x ∈ nbrs w T r → y ∈ (nbrs w T x).erase r →
      c ∈ (nbrs w T y).erase x → c ∈ T ∧ c ≠ x ∧ GAdj w T y c := by
    intro x y c hx hy hc
    obtain ⟨hcx, hcy⟩ := mem_erase.1 hc
    exact ⟨mT hcy, hcx, gadj_of_mem_nbrs (L2 hx hy).1 hcy⟩
  -- the three children sets of a level-2 vertex are pairwise disjoint, etc.
  have d2 : ∀ x ∈ nbrs w T r, ∀ x' ∈ nbrs w T r, x ≠ x' →
      Disjoint ((nbrs w T x).erase r) ((nbrs w T x').erase r) := by
    intro x hx x' hx' hxx'
    rw [disjoint_left]
    intro c hc hc'
    obtain ⟨-, hcr, Gxc⟩ := L2 hx hc
    obtain ⟨-, -, Gx'c⟩ := L2 hx' hc'
    exact T4 (L1 hx).2 Gxc Gx'c.symm (L1 hx').2.symm (Ne.symm hcr) hxx'
  have d3in : ∀ x ∈ nbrs w T r, ∀ y ∈ (nbrs w T x).erase r, ∀ y' ∈ (nbrs w T x).erase r, y ≠ y' →
      Disjoint ((nbrs w T y).erase x) ((nbrs w T y').erase x) := by
    intro x hx y hy y' hy' hyy'
    rw [disjoint_left]
    intro c hc hc'
    obtain ⟨-, hcx, Gyc⟩ := L3 hx hy hc
    obtain ⟨-, -, Gy'c⟩ := L3 hx hy' hc'
    exact T4 (L2 hx hy).2.2 Gyc Gy'c.symm (L2 hx hy').2.2.symm (Ne.symm hcx) hyy'
  have d3out : ∀ x ∈ nbrs w T r, ∀ x' ∈ nbrs w T r, x ≠ x' →
      Disjoint (((nbrs w T x).erase r).biUnion fun y => (nbrs w T y).erase x)
        (((nbrs w T x').erase r).biUnion fun y => (nbrs w T y).erase x') := by
    intro x hx x' hx' hxx'
    rw [disjoint_left]
    intro c hc hc'
    obtain ⟨y, hy, hcy⟩ := mem_biUnion.1 hc
    obtain ⟨y', hy', hcy'⟩ := mem_biUnion.1 hc'
    obtain ⟨-, hcx, Gyc⟩ := L3 hx hy hcy
    obtain ⟨-, hcx', Gy'c⟩ := L3 hx' hy' hcy'
    obtain ⟨-, hyr, Gxy⟩ := L2 hx hy
    obtain ⟨-, hy'r, Gx'y'⟩ := L2 hx' hy'
    have Grx := (L1 hx).2
    have Grx' := (L1 hx').2
    have hcr : c ≠ r := by rintro rfl; exact T3 Grx Gxy Gyc
    have hyy' : y ≠ y' := by
      rintro rfl; exact disjoint_left.1 (d2 x hx x' hx' hxx') hy hy'
    have hyx' : y ≠ x' := by rintro rfl; exact T3 Grx Gxy Grx'.symm
    have hy'x : y' ≠ x := by rintro rfl; exact T3 Grx' Gx'y' Grx.symm
    -- the 6-cycle `r x y c y' x'`
    exact T6 Grx Gxy Gyc Gy'c.symm Gx'y'.symm Grx'.symm (Ne.symm hyr) (Ne.symm hcr)
      (Ne.symm hy'r) (Ne.symm hcx) (Ne.symm hy'x) hxx' hyy' hyx' hcx'
  -- level sizes
  set N1 := nbrs w T r with hN1
  set A2 := N1.biUnion fun x => (nbrs w T x).erase r with hA2
  set A3 := N1.biUnion fun x => ((nbrs w T x).erase r).biUnion fun y => (nbrs w T y).erase x
    with hA3
  have c1 : N1.card = 3 := h3 r hr
  have c2 : A2.card = 6 := by
    rw [hA2, card_biUnion d2, sum_congr rfl fun x hx => hch (L1 hx).1 (mem_nbrs_symm hr hx),
      sum_const, c1, smul_eq_mul]
  have c3 : A3.card = 12 := by
    rw [hA3, card_biUnion d3out]
    have : ∀ x ∈ N1, (((nbrs w T x).erase r).biUnion fun y => (nbrs w T y).erase x).card = 4 := by
      intro x hx
      rw [card_biUnion (d3in x hx), sum_congr rfl fun y hy =>
        hch (L2 hx hy).1 (mem_nbrs_symm (L1 hx).1 (mem_erase.1 hy).2), sum_const,
        hch (L1 hx).1 (mem_nbrs_symm hr hx), smul_eq_mul]
    rw [sum_congr rfl this, sum_const, c1, smul_eq_mul]
  -- levels pairwise disjoint
  have r1 : r ∉ N1 := not_mem_nbrs_self r
  have r2 : r ∉ A2 := by
    intro h
    obtain ⟨x, hx, hrx⟩ := mem_biUnion.1 h
    exact (mem_erase.1 hrx).1 rfl
  have r3 : r ∉ A3 := by
    intro h
    obtain ⟨x, hx, h'⟩ := mem_biUnion.1 h
    obtain ⟨y, hy, hry⟩ := mem_biUnion.1 h'
    obtain ⟨-, -, Gyr⟩ := L3 hx hy hry
    exact T3 (L1 hx).2 (L2 hx hy).2.2 Gyr
  have e12 : Disjoint N1 A2 := by
    rw [disjoint_left]
    intro y hy1 hy2
    obtain ⟨x, hx, hyx⟩ := mem_biUnion.1 hy2
    exact T3 (L1 hx).2 (L2 hx hyx).2.2 (L1 hy1).2.symm
  have e13 : Disjoint N1 A3 := by
    rw [disjoint_left]
    intro c hc1 hc3
    obtain ⟨x, hx, h'⟩ := mem_biUnion.1 hc3
    obtain ⟨y, hy, hcy⟩ := mem_biUnion.1 h'
    obtain ⟨-, hcx, Gyc⟩ := L3 hx hy hcy
    obtain ⟨-, hyr, Gxy⟩ := L2 hx hy
    exact T4 (L1 hx).2 Gxy Gyc (L1 hc1).2.symm (Ne.symm hyr) (Ne.symm hcx)
  have e23 : Disjoint A2 A3 := by
    rw [disjoint_left]
    intro c hc2 hc3
    obtain ⟨x', hx', hcx'⟩ := mem_biUnion.1 hc2
    obtain ⟨x, hx, h'⟩ := mem_biUnion.1 hc3
    obtain ⟨y, hy, hcy⟩ := mem_biUnion.1 h'
    obtain ⟨-, hcx, Gyc⟩ := L3 hx hy hcy
    obtain ⟨-, hyr, Gxy⟩ := L2 hx hy
    obtain ⟨-, hcr, Gx'c⟩ := L2 hx' hcx'
    by_cases hxx : x = x'
    · subst hxx
      exact T3 Gxy Gyc Gx'c.symm
    · have hyx' : y ≠ x' := by rintro rfl; exact T3 (L1 hx).2 Gxy (L1 hx').2.symm
      exact T5 (L1 hx).2 Gxy Gyc Gx'c.symm (L1 hx').2.symm (Ne.symm hyr) (Ne.symm hcr)
        (Ne.symm hcx) hxx hyx'
  -- count
  have hsub : (({r} ∪ N1) ∪ A2) ∪ A3 ⊆ T := by
    intro z hz
    simp only [mem_union, mem_singleton] at hz
    rcases hz with ((rfl | h) | h) | h
    · exact hr
    · exact (L1 h).1
    · obtain ⟨x, hx, hzx⟩ := mem_biUnion.1 h
      exact (L2 hx hzx).1
    · obtain ⟨x, hx, h'⟩ := mem_biUnion.1 h
      obtain ⟨y, hy, hzy⟩ := mem_biUnion.1 h'
      exact (L3 hx hy hzy).1
  have hcard : ((({r} ∪ N1) ∪ A2) ∪ A3).card = 22 := by
    rw [card_union_of_disjoint, card_union_of_disjoint, card_union_of_disjoint, card_singleton, c1,
      c2, c3]
    · exact disjoint_singleton_left.2 r1
    · exact disjoint_union_left.2 ⟨disjoint_singleton_left.2 r2, e12⟩
    · exact disjoint_union_left.2 ⟨disjoint_union_left.2 ⟨disjoint_singleton_left.2 r3, e13⟩, e23⟩
  have := card_le_card hsub
  omega

end Eppstein
