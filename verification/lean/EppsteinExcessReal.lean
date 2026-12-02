import EppsteinExcessGlue
import EppsteinPartE

/-!
# The excess gluing checks: M7's embedded frames as real frames (Milestone 8)

The bridge from Milestone 7's frames (`FrameEmb F w T v p` for `F = pent, hex, theta`, its
configurations `F.confMus`, `frameU`, `Excess`) to the check of `EppsteinExcessDefs`:
* `Compat F sp`: the check's `S`-pattern `sp` is `F` (same edges, configurations in the order of
  `F.confMus`);
* the frame of the unmatched set `L` with the **real** adjacency set `realA` among the ports of
  `L` (`mkFrame sp L (realA w p L)`), its core embedded by `coreMap` with exactly the frame's
  adjacency (`coreMap_adj`);
* with member copies covering the child (`MemberCopies`), this is a real frame (`realGlue_of`).
-/

set_option linter.unusedSectionVars false

namespace Eppstein

namespace XS

open Cl Finset Classical

variable {V : Type*} [DecidableEq V]

/-! ### Pairs -/

theorem mem_pairsOf {L : List ℕ} {x y : ℕ} (h : (x, y) ∈ pairsOf L) : x ∈ L ∧ y ∈ L := by
  induction L with
  | nil => simp [pairsOf] at h
  | cons a l ih =>
    simp only [pairsOf, List.mem_append, List.mem_map, Prod.mk.injEq] at h
    rcases h with ⟨b, hb, rfl, rfl⟩ | h
    · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ hb⟩
    · obtain ⟨h1, h2⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩

theorem pairsOf_cover {L : List ℕ} (hL : L.Nodup) {x y : ℕ} (hx : x ∈ L) (hy : y ∈ L)
    (hxy : x ≠ y) : (x, y) ∈ pairsOf L ∨ (y, x) ∈ pairsOf L := by
  induction L with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.nodup_cons] at hL
    simp only [pairsOf, List.mem_append, List.mem_map, Prod.mk.injEq]
    rcases List.mem_cons.1 hx with rfl | hx' <;> rcases List.mem_cons.1 hy with rfl | hy'
    · exact absurd rfl hxy
    · exact Or.inl (Or.inl ⟨y, hy', rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨x, hx', rfl, rfl⟩)
    · rcases ih hL.2 hx' hy' with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)

/-! ### Compatibility of the check's `S`-patterns with Milestone 7's -/

/-- The edges of `sp` join `u` and `u'`. -/
def sJoin (sp : SPat) (u u' : ℕ) : Bool :=
  sp.edges.any fun e => (e.1 == u && e.2 == u') || (e.1 == u' && e.2 == u)

/-- **The check's `S`-pattern `sp` is M7's frame pattern `F`.** -/
structure Compat (F : FramePat) (sp : SPat) : Prop where
  Sn : sp.Sn = F.k
  edges_lt : ∀ e ∈ sp.edges, e.1 < sp.Sn ∧ e.2 < sp.Sn
  adj : ∀ u < sp.Sn, ∀ u' < sp.Sn, sJoin sp u u' = F.adjB u u'
  confL : sp.confL = F.confMus.map fun μ => maskOf (F.confL μ)

/-! ### The core of a frame in a real graph -/

/-- The core map of the frame of `L`: `S` by `v`, the port of `L[j]` at `Sn + j`. -/
def coreMap (Sn : ℕ) (L : List ℕ) (v p : ℕ → V) (u : ℕ) : V :=
  if u < Sn then v u else p (L.getD (u - Sn) 0)

/-- The real adjacencies among the ports of `L`. -/
noncomputable def realA (w : Sym2 V → ℕ) (p : ℕ → V) (L : List ℕ) : List (ℕ × ℕ) :=
  (pairsOf L).filter fun pr => decide (w s(p pr.1, p pr.2) ≠ 0)

theorem widx_ge (Sn : ℕ) (L : List ℕ) (x : ℕ) : Sn ≤ widx Sn L x := Nat.le_add_right _ _

theorem widx_eq_iff {Sn : ℕ} {L : List ℕ} (hL : L.Nodup) {x j : ℕ} (hx : x ∈ L)
    (hj : j < L.length) : widx Sn L x = Sn + j ↔ L.getD j 0 = x := by
  rw [widx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  constructor
  · intro h
    have : L.idxOf x = j := by omega
    subst this
    exact List.getElem_idxOf _
  · rintro rfl
    rw [List.idxOf_getElem hL]

theorem mkFrame_cA (sp : SPat) (L : List ℕ) (A : List (ℕ × ℕ)) (u u' : ℕ) :
    (mkFrame sp L A).P.cA u u' = true ↔ u ≠ u' ∧ (sJoin sp u u' = true ∨
      (∃ x ∈ L, (x = u ∧ widx sp.Sn L x = u') ∨ (x = u' ∧ widx sp.Sn L x = u)) ∨
      ∃ pr ∈ A, (widx sp.Sn L pr.1 = u ∧ widx sp.Sn L pr.2 = u') ∨
        (widx sp.Sn L pr.1 = u' ∧ widx sp.Sn L pr.2 = u)) := by
  simp only [Pat.cA, mkFrame, coreEdges, sJoin, Bool.and_eq_true, bne_iff_ne, ne_eq,
    List.any_append, List.any_map, Bool.or_eq_true, List.any_eq_true, Function.comp,
    beq_iff_eq]
  constructor
  · rintro ⟨hne, (h | h) | h⟩
    · exact ⟨hne, Or.inl h⟩
    · exact ⟨hne, Or.inr (Or.inl h)⟩
    · exact ⟨hne, Or.inr (Or.inr h)⟩
  · rintro ⟨hne, h | h | h⟩
    · exact ⟨hne, Or.inl (Or.inl h)⟩
    · exact ⟨hne, Or.inl (Or.inr h)⟩
    · exact ⟨hne, Or.inr h⟩

/-- The `S`-edges stay in `S`. -/
theorem sJoin_lt {sp : SPat} (hlt : ∀ e ∈ sp.edges, e.1 < sp.Sn ∧ e.2 < sp.Sn) {u u' : ℕ}
    (h : sJoin sp u u' = true) : u < sp.Sn ∧ u' < sp.Sn := by
  simp only [sJoin, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨e, he, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ := h
  · exact hlt e he
  · exact ⟨(hlt e he).2, (hlt e he).1⟩

section Core

variable {F : FramePat} {sp : SPat} {w : Sym2 V → ℕ} {T : Finset V} {v p : ℕ → V}
  {L : List ℕ}

/-- The core image is `S` and the ports of `L`. -/
theorem coreImg_coreMap (hC : Compat F sp) :
    coreImg (sp.Sn + L.length) (coreMap sp.Sn L v p) = frameS F v ∪ (L.map p).toFinset := by
  ext x
  simp only [mem_coreImg, Finset.mem_union, mem_frameS, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨u, hu, rfl⟩
    unfold coreMap
    split_ifs with h
    · exact Or.inl ⟨u, hC.Sn ▸ h, rfl⟩
    · exact Or.inr ⟨L.getD (u - sp.Sn) 0, by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        exact List.getElem_mem _, rfl⟩
  · rintro (⟨i, hi, rfl⟩ | ⟨a, ha, rfl⟩)
    · exact ⟨i, by rw [hC.Sn]; omega, by rw [coreMap, if_pos (by rw [hC.Sn]; exact hi)]⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 ha
      refine ⟨sp.Sn + j, by omega, ?_⟩
      rw [coreMap, if_neg (by omega), show sp.Sn + j - sp.Sn = j by omega,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]

variable (hF : F.wf = true) (hC : Compat F sp) (hR : FrameEmb F w T v p) (hLn : L.Nodup)
  (hLp : ∀ x ∈ L, x ∈ F.port)
include hF hC hR hLn hLp

theorem L_lt {x : ℕ} (hx : x ∈ L) : x < sp.Sn := by
  rw [hC.Sn]; exact FrameEmb.port_lt hF hR (hLp x hx)

/-- The port of `S`-vertex `u` is adjacent to `S`-vertex `u'` only if `u = u'`. -/
theorem port_adj_iff {a u : ℕ} (ha : a ∈ F.port) (hu : u < F.k) :
    w s(v u, p a) ≠ 0 ↔ a = u := by
  constructor
  · intro hw
    have hpn : p a ∈ nbrs w T (v u) := mem_nbrs.2 ⟨hR.pout a ha u hu, hR.pmem a ha, hw⟩
    rcases hR.nbr u hu (p a) hpn with ⟨j, hj, e⟩ | ⟨hup, e⟩
    · exact absurd e (hR.pout a ha j hj)
    · exact hR.pinj a ha u hup e
  · rintro rfl
    exact hR.padj a ha

/-- **The core adjacency of a real frame is the frame's.** -/
theorem coreMap_adj {u u' : ℕ} (hu : u < sp.Sn + L.length) (hu' : u' < sp.Sn + L.length)
    (hne : u ≠ u') :
    w s(coreMap sp.Sn L v p u, coreMap sp.Sn L v p u') ≠ 0 ↔
      (mkFrame sp L (realA w p L)).P.cA u u' = true := by
  rw [mkFrame_cA]
  have hLlt : ∀ x ∈ L, x < sp.Sn := fun x hx => L_lt hF hC hR hLn hLp hx
  have hwi : ∀ x, sp.Sn ≤ widx sp.Sn L x := widx_ge sp.Sn L
  rcases Nat.lt_or_ge u sp.Sn with h1 | h1 <;> rcases Nat.lt_or_ge u' sp.Sn with h2 | h2
  · -- inside `S`
    rw [coreMap, if_pos h1, coreMap, if_pos h2, hR.adj u (hC.Sn ▸ h1) u' (hC.Sn ▸ h2) hne,
      ← hC.adj u h1 u' h2]
    constructor
    · intro h; exact ⟨hne, Or.inl h⟩
    · rintro ⟨-, h | ⟨x, hx, (⟨-, h⟩ | ⟨-, h⟩)⟩ | ⟨pr, -, (⟨h, -⟩ | ⟨h, -⟩)⟩⟩
      · exact h
      · have := hwi x; omega
      · have := hwi x; omega
      · have := hwi pr.1; omega
      · have := hwi pr.1; omega
  · -- `u ∈ S`, `u'` a port of `L`
    set j := u' - sp.Sn
    have hj : j < L.length := by omega
    have hu'j : u' = sp.Sn + j := by omega
    have ha : L.getD j 0 ∈ L := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      exact List.getElem_mem _
    rw [coreMap, if_pos h1, coreMap, if_neg (by omega),
      port_adj_iff hF hC hR hLn hLp (hLp _ ha) (hC.Sn ▸ h1)]
    constructor
    · intro e
      refine ⟨hne, Or.inr (Or.inl ⟨u, e ▸ ha, Or.inl ⟨rfl, ?_⟩⟩)⟩
      rw [hu'j]
      exact (widx_eq_iff hLn (e ▸ ha) hj).2 e
    · rintro ⟨-, h | ⟨x, hx, (⟨rfl, h⟩ | ⟨rfl, h⟩)⟩ | ⟨pr, -, (⟨h, -⟩ | ⟨-, h⟩)⟩⟩
      · have := (sJoin_lt hC.edges_lt h).2; omega
      · rw [hu'j] at h; exact (widx_eq_iff hLn hx hj).1 h
      · have := hLlt _ hx; omega
      · have := hwi pr.1; omega
      · have := hwi pr.2; omega
  · -- `u` a port of `L`, `u' ∈ S`
    set j := u - sp.Sn
    have hj : j < L.length := by omega
    have huj : u = sp.Sn + j := by omega
    have ha : L.getD j 0 ∈ L := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      exact List.getElem_mem _
    rw [coreMap, if_neg (by omega), coreMap, if_pos h2, Sym2.eq_swap,
      port_adj_iff hF hC hR hLn hLp (hLp _ ha) (hC.Sn ▸ h2)]
    constructor
    · intro e
      refine ⟨hne, Or.inr (Or.inl ⟨u', e ▸ ha, Or.inr ⟨rfl, ?_⟩⟩)⟩
      rw [huj]
      exact (widx_eq_iff hLn (e ▸ ha) hj).2 e
    · rintro ⟨-, h | ⟨x, hx, (⟨rfl, h⟩ | ⟨rfl, h⟩)⟩ | ⟨pr, -, (⟨-, h⟩ | ⟨h, -⟩)⟩⟩
      · have := (sJoin_lt hC.edges_lt h).1; omega
      · have := hLlt _ hx; omega
      · rw [huj] at h; exact (widx_eq_iff hLn hx hj).1 h
      · have := hwi pr.2; omega
      · have := hwi pr.1; omega
  · -- two ports of `L`
    set j := u - sp.Sn
    set j' := u' - sp.Sn
    have hj : j < L.length := by omega
    have hj' : j' < L.length := by omega
    have huj : u = sp.Sn + j := by omega
    have hu'j : u' = sp.Sn + j' := by omega
    have hget : ∀ {k : ℕ} (hk : k < L.length), L.getD k 0 = L[k] := fun hk => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    have ha := List.getElem_mem hj
    have ha' := List.getElem_mem hj'
    have hjj : j ≠ j' := fun e => hne (by omega)
    have haa : L[j] ≠ L[j'] := fun e => hjj ((hLn.getElem_inj_iff).1 e)
    rw [coreMap, if_neg (by omega), coreMap, if_neg (by omega), hget hj, hget hj']
    have key : ∀ x y : ℕ, x ∈ L → y ∈ L →
        ((widx sp.Sn L x = u ∧ widx sp.Sn L y = u') ↔ (x = L[j] ∧ y = L[j'])) := by
      intro x y hx hy
      rw [huj, hu'j, widx_eq_iff hLn hx hj, widx_eq_iff hLn hy hj', hget hj, hget hj']
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1.symm, h2.symm⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1.symm, h2.symm⟩
    have key' : ∀ x y : ℕ, x ∈ L → y ∈ L →
        ((widx sp.Sn L x = u' ∧ widx sp.Sn L y = u) ↔ (x = L[j'] ∧ y = L[j])) := by
      intro x y hx hy
      rw [huj, hu'j, widx_eq_iff hLn hx hj', widx_eq_iff hLn hy hj, hget hj, hget hj']
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1.symm, h2.symm⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1.symm, h2.symm⟩
    constructor
    · intro hw
      refine ⟨hne, Or.inr (Or.inr ?_)⟩
      rcases pairsOf_cover hLn ha ha' haa with h | h
      · exact ⟨(L[j], L[j']), List.mem_filter.2 ⟨h, by simpa using hw⟩,
          Or.inl ((key _ _ ha ha').2 ⟨rfl, rfl⟩)⟩
      · refine ⟨(L[j'], L[j]), List.mem_filter.2 ⟨h, ?_⟩, Or.inr ((key' _ _ ha' ha).2 ⟨rfl, rfl⟩)⟩
        rw [Sym2.eq_swap] at hw
        simpa using hw
    · rintro ⟨-, h | ⟨x, hx, (⟨rfl, -⟩ | ⟨rfl, -⟩)⟩ | ⟨pr, hpr, hh⟩⟩
      · have := (sJoin_lt hC.edges_lt h).1; omega
      · have := hLlt _ hx; omega
      · have := hLlt _ hx; omega
      · obtain ⟨hpr, hw⟩ := List.mem_filter.1 hpr
        obtain ⟨hp1, hp2⟩ := mem_pairsOf hpr
        rw [decide_eq_true_eq] at hw
        rcases hh with hh | hh
        · obtain ⟨e1, e2⟩ := (key _ _ hp1 hp2).1 hh
          rw [← e1, ← e2]; exact hw
        · obtain ⟨e1, e2⟩ := (key' _ _ hp1 hp2).1 hh
          rw [← e1, ← e2, Sym2.eq_swap]; exact hw

end Core

/-! ### Member copies covering the child -/

/-- **The child `X` is a disjoint union of copies `K b` of the members `ks`**, with isomorphisms
`E b` and no edges between different copies. -/
structure MemberCopies (MS : List Mem) (ks : List ℕ) (w : Sym2 V → ℕ) (X : Finset V)
    (K : ℕ → Finset V) (E : ℕ → ℕ → V) : Prop where
  lt : ∀ k ∈ ks, k < MS.length
  iso : ∀ b < ks.length, IsoOn (fun i : Fin ((BOf MS ks).getD b default).n => E b i.1)
    (((BOf MS ks).getD b default).w ((BOf MS ks).getD b default).n) Finset.univ w (K b)
  cover : X = (Finset.range ks.length).biUnion K
  disj : ∀ b < ks.length, ∀ b' < ks.length, b ≠ b' → Disjoint (K b) (K b')
  no : ∀ b < ks.length, ∀ b' < ks.length, b ≠ b' → ∀ x ∈ K b, ∀ y ∈ K b', w s(x, y) = 0

namespace MemberCopies

variable {MS : List Mem} {ks : List ℕ} {w : Sym2 V → ℕ} {X : Finset V} {K : ℕ → Finset V}
  {E : ℕ → ℕ → V}

theorem E_memK (hM : MemberCopies MS ks w X K E) {b i : ℕ} (hb : b < ks.length)
    (hi : i < ((BOf MS ks).getD b default).n) : E b i ∈ K b :=
  (hM.iso b hb).mem_of_mem (a := ⟨i, hi⟩) (Finset.mem_univ _)

theorem K_sub (hM : MemberCopies MS ks w X K E) {b : ℕ} (hb : b < ks.length) : K b ⊆ X := by
  rw [hM.cover]
  exact Finset.subset_biUnion_of_mem K (Finset.mem_range.2 hb)

theorem E_mem (hM : MemberCopies MS ks w X K E) {b i : ℕ} (hb : b < ks.length)
    (hi : i < ((BOf MS ks).getD b default).n) : E b i ∈ X :=
  hM.K_sub hb (hM.E_memK hb hi)

theorem E_inj (hM : MemberCopies MS ks w X K E) {b i b' i' : ℕ} (hb : b < ks.length)
    (hi : i < ((BOf MS ks).getD b default).n) (hb' : b' < ks.length)
    (hi' : i' < ((BOf MS ks).getD b' default).n) (e : E b i = E b' i') : b = b' ∧ i = i' := by
  by_cases hbb : b = b'
  · subst hbb
    exact ⟨rfl, congrArg Fin.val ((hM.iso b hb).inj ⟨i, hi⟩ (Finset.mem_univ _) ⟨i', hi'⟩
      (Finset.mem_univ _) e)⟩
  · exact absurd (e ▸ hM.E_memK hb hi)
      (Finset.disjoint_left.1 (hM.disj b' hb' b hb (Ne.symm hbb)) (hM.E_memK hb' hi'))

theorem E_adj (hM : MemberCopies MS ks w X K E) {b i i' : ℕ} (hb : b < ks.length)
    (hi : i < ((BOf MS ks).getD b default).n) (hi' : i' < ((BOf MS ks).getD b default).n)
    (hii : i ≠ i') :
    w s(E b i, E b i') ≠ 0 ↔ ((BOf MS ks).getD b default).adjB i i' = true := by
  have := (hM.iso b hb).adj ⟨i, hi⟩ (Finset.mem_univ _) ⟨i', hi'⟩ (Finset.mem_univ _)
    (fun e => hii (congrArg Fin.val e))
  rw [Mem.w_ne_zero] at this
  exact this.symm

theorem exists_E (hM : MemberCopies MS ks w X K E) {x : V} (hx : x ∈ X) :
    ∃ b < ks.length, ∃ i < ((BOf MS ks).getD b default).n, E b i = x := by
  rw [hM.cover, Finset.mem_biUnion] at hx
  obtain ⟨b, hb, hxK⟩ := hx
  obtain ⟨i, -, e⟩ := (hM.iso b (Finset.mem_range.1 hb)).exists_pre hxK
  exact ⟨b, Finset.mem_range.1 hb, i.1, i.2, e⟩

end MemberCopies

theorem length_BOf (MS : List Mem) (ks : List ℕ) : (BOf MS ks).length = ks.length := by
  simp [BOf]

/-! ### The real frame -/

section Glue

variable {F : FramePat} {sp : SPat} {w : Sym2 V → ℕ} {T : Finset V} {v p : ℕ → V}
  {L : List ℕ}

theorem mkFrame_r (sp : SPat) (L : List ℕ) (A : List (ℕ × ℕ)) :
    (mkFrame sp L A).P.r = sp.Sn + L.length := rfl

theorem coreMap_mem (hC : Compat F sp) {u : ℕ} (hu : u < sp.Sn + L.length) :
    coreMap sp.Sn L v p u ∈ frameS F v ∪ (L.map p).toFinset := by
  rw [← coreImg_coreMap hC]
  exact mem_coreImg.2 ⟨u, hu, rfl⟩

/-- **An embedded frame with member copies covering the child is a real frame.** -/
theorem realGlue_of (hF : F.wf = true) (hC : Compat F sp) (hR : FrameEmb F w T v p)
    (hLn : L.Nodup) (hLp : ∀ x ∈ L, x ∈ F.port) (hcub : ∀ x ∈ T, (nbrs w T x).card = 3)
    {MS : List Mem} {ks : List ℕ} {K : ℕ → Finset V} {E : ℕ → ℕ → V}
    (hM : MemberCopies MS ks w (T \ (frameS F v ∪ (L.map p).toFinset)) K E)
    (hsmall : ∀ k ∈ ks, (MS.getD k default).n < 64) :
    RealGlue (mkFrame sp L (realA w p L)) (BOf MS ks) w T (coreMap sp.Sn L v p) E := by
  have hSsub : frameS F v ∪ (L.map p).toFinset ⊆ T := by
    intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · exact FrameEmb.frameS_subset hF hR h
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 h)
      exact hR.pmem a (hLp a ha)
  refine ⟨hcub, fun u hu => hSsub (coreMap_mem (v := v) (p := p) hC hu), fun u hu u' hu' e => ?_,
    fun u hu u' hu' hne => coreMap_adj hF hC hR hLn hLp hu hu' hne,
    fun b hb i hi => (Finset.mem_sdiff.1 (hM.E_mem (by rwa [length_BOf] at hb) hi)).1,
    fun b hb i hi u hu e => ?_,
    fun b hb i hi b' hb' i' hi' e => hM.E_inj (by rwa [length_BOf] at hb) hi
      (by rwa [length_BOf] at hb') hi' e,
    fun b hb i hi i' hi' hii => hM.E_adj (by rwa [length_BOf] at hb) hi hi' hii,
    fun b hb i hi b' hb' i' hi' hbb => hM.no b (by rwa [length_BOf] at hb) b'
      (by rwa [length_BOf] at hb') hbb _ (hM.E_memK (by rwa [length_BOf] at hb) hi) _
      (hM.E_memK (by rwa [length_BOf] at hb') hi'), fun x hx => ?_, fun b hb => ?_⟩
  · -- the core map is injective
    rw [mkFrame_r] at hu hu'
    have hLlt : ∀ x ∈ L, x < sp.Sn := fun x hx => L_lt hF hC hR hLn hLp hx
    have hget : ∀ {k : ℕ} (hk : k < L.length), L.getD k 0 = L[k] := fun hk => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    unfold coreMap at e
    split_ifs at e with h1 h2 h2
    · exact hR.vinj u (hC.Sn ▸ h1) u' (hC.Sn ▸ h2) e
    · rw [hget (by omega)] at e
      exact absurd e.symm (hR.pout _ (hLp _ (List.getElem_mem _)) u (hC.Sn ▸ h1))
    · rw [hget (by omega)] at e
      exact absurd e (hR.pout _ (hLp _ (List.getElem_mem _)) u' (hC.Sn ▸ h2))
    · rw [hget (by omega), hget (by omega)] at e
      have e2 := hR.pinj _ (hLp _ (List.getElem_mem _)) _ (hLp _ (List.getElem_mem _)) e
      have := (hLn.getElem_inj_iff).1 e2
      omega
  · -- member vertices are not core vertices
    have h1 := (Finset.mem_sdiff.1 (hM.E_mem (by rwa [length_BOf] at hb) hi)).2
    exact h1 (e ▸ coreMap_mem (v := v) (p := p) hC hu)
  · -- covering
    by_cases hxS : x ∈ frameS F v ∪ (L.map p).toFinset
    · rw [← coreImg_coreMap hC] at hxS
      exact Or.inl (mem_coreImg.1 hxS)
    · obtain ⟨b, hb, i, hi, e⟩ := hM.exists_E (Finset.mem_sdiff.2 ⟨hx, hxS⟩)
      exact Or.inr ⟨b, by rwa [length_BOf], i, hi, e⟩
  · rw [length_BOf] at hb
    rw [BOf, getD_map_of_lt _ hb 0]
    exact hsmall _ (by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb]; exact List.getElem_mem hb)

end Glue

/-! ### Deficiencies of the member copies -/

section Def

variable {w : Sym2 V → ℕ} {T : Finset V}

/-- The deficiency `3n − 2e` of a member is the number of edges leaving a copy of it. -/
theorem defOf_eq_cross (hG : IsCubicMG w T) (hs : IsSimpleMG w T) {M : Mem} {K : Finset V}
    {E : ℕ → V} (hI : IsoOn (fun i : Fin M.n => E i.1) (M.w M.n) Finset.univ w K)
    (hK : K ⊆ T) : defOf (compile M) = (cross K (edges w T)).card := by
  have h1 := cross_add_two_mul_edges hG hs hK
  have h2 := hI.card_eq
  have h3 := hI.card_edges
  rw [Finset.card_univ, Fintype.card_fin] at h2
  unfold defOf
  rw [compile_ds, compile_M, M.degSum_eq]
  omega

end Def

/-! ### Member copies from `Excess` -/

section Copies

variable {w : Sym2 V → ℕ}

/-- One copy of a member. -/
theorem copies_one {MS : List Mem} {k : ℕ} (hk : k < MS.length) {X : Finset V} {E : ℕ → V}
    (hI : IsoOn (fun i : Fin (MS.getD k default).n => E i.1) ((MS.getD k default).w
      (MS.getD k default).n) Finset.univ w X) :
    MemberCopies MS [k] w X (fun _ => X) (fun _ => E) where
  lt k' hk' := by rw [List.mem_singleton] at hk'; rw [hk']; exact hk
  iso b hb := by
    have : b = 0 := by simpa using hb
    subst this
    exact hI
  cover := by simp
  disj b hb b' hb' hne := by simp at hb hb'; omega
  no b hb b' hb' hne := by simp at hb hb'; omega

/-- Two disjoint copies with no edges between them. -/
theorem copies_two {MS : List Mem} {k₁ k₂ : ℕ} (hk₁ : k₁ < MS.length) (hk₂ : k₂ < MS.length)
    {K₁ K₂ : Finset V} {E₁ E₂ : ℕ → V}
    (hI₁ : IsoOn (fun i : Fin (MS.getD k₁ default).n => E₁ i.1) ((MS.getD k₁ default).w
      (MS.getD k₁ default).n) Finset.univ w K₁)
    (hI₂ : IsoOn (fun i : Fin (MS.getD k₂ default).n => E₂ i.1) ((MS.getD k₂ default).w
      (MS.getD k₂ default).n) Finset.univ w K₂)
    (hd : Disjoint K₁ K₂) (hno : ∀ x ∈ K₁, ∀ y ∈ K₂, w s(x, y) = 0) :
    MemberCopies MS [k₁, k₂] w (K₁ ∪ K₂) (fun b => if b = 0 then K₁ else K₂)
      (fun b => if b = 0 then E₁ else E₂) where
  lt k hk := by
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl <;> assumption
  iso b hb := by
    have : b = 0 ∨ b = 1 := by simp at hb; omega
    rcases this with rfl | rfl
    · exact hI₁
    · exact hI₂
  cover := by
    ext x
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_range, List.length_cons,
      List.length_nil]
    constructor
    · rintro (h | h)
      · exact ⟨0, by omega, by simpa using h⟩
      · exact ⟨1, by omega, by simpa using h⟩
    · rintro ⟨b, hb, h⟩
      by_cases hb0 : b = 0
      · subst hb0; exact Or.inl (by simpa using h)
      · exact Or.inr (by simpa [hb0] using h)
  disj b hb b' hb' hne := by
    have h1 : b = 0 ∨ b = 1 := by simp at hb; omega
    have h2 : b' = 0 ∨ b' = 1 := by simp at hb'; omega
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · exact absurd rfl hne
    · simpa using hd
    · simpa using hd.symm
    · exact absurd rfl hne
  no b hb b' hb' hne x hx y hy := by
    have h1 : b = 0 ∨ b = 1 := by simp at hb; omega
    have h2 : b' = 0 ∨ b' = 1 := by simp at hb'; omega
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · exact absurd rfl hne
    · exact hno x (by simpa using hx) y (by simpa using hy)
    · rw [Sym2.eq_swap]; exact hno y (by simpa using hy) x (by simpa using hx)
    · exact absurd rfl hne

/-- `J` of Theorem B's list, relabelled as member `4` of `E*`. -/
def sigmaJ : Fin 8 → Fin 8 := ![0, 1, 3, 5, 2, 4, 6, 7]

/-- The relabelling on `ℕ`. -/
def sigmaJN (i : ℕ) : ℕ := [0, 1, 3, 5, 2, 4, 6, 7].getD i 0

theorem sigmaJ_val : ∀ i : Fin 8, (sigmaJ i).1 = sigmaJN i.1 := by decide

theorem isoOn_J : IsoOn sigmaJ ((MSBStar.getD 4 default).w 8) Finset.univ (memJ.w 8)
    Finset.univ where
  inj := by decide
  image := by decide
  adj a _ b _ hab := by
    rw [Mem.w_ne_zero, Mem.w_ne_zero]
    revert a b
    decide

theorem MSB_get0 : MSB.getD 0 default = MSBStar.getD 0 default := rfl
theorem MSB_get1 : MSB.getD 1 default = MSBStar.getD 2 default := rfl
theorem MSB_get2 : MSB.getD 2 default = memJ := rfl
theorem MSBStar_n4 : (MSBStar.getD 4 default).n = 8 := rfl
theorem MSB_length : MSB.length = 3 := rfl

/-- **A copy of `K₂`, `C₆` or `J`** is a copy of member `0`, `2` or `4` of `E*`. -/
theorem msb_to_bstar {K : Finset V} (hK : K.Nonempty) (h : IsoExc (memL MSB) w K) :
    ∃ k ∈ richBStar, ∃ E : ℕ → V, IsoOn (fun i : Fin (MSBStar.getD k default).n => E i.1)
      ((MSBStar.getD k default).w (MSBStar.getD k default).n) Finset.univ w K := by
  obtain ⟨k, hk, E, hE⟩ := exists_member_of_isoExc hK h
  rw [MSB_length] at hk
  interval_cases k
  · exact ⟨0, by simp [richBStar], E, by rw [← MSB_get0]; exact hE⟩
  · exact ⟨2, by simp [richBStar], E, by rw [← MSB_get1]; exact hE⟩
  · refine ⟨4, by simp [richBStar], fun j => E (sigmaJN j), ?_⟩
    have h2 := isoOn_J.comp (f := fun i : Fin memJ.n => E i.1) hE
    have e : (fun i : Fin (MSBStar.getD 4 default).n => E (sigmaJN i.1)) =
        (fun i : Fin memJ.n => E i.1) ∘ sigmaJ := by
      funext i
      simp only [Function.comp]
      rw [sigmaJ_val]
    rw [e]
    exact h2

/-- **The child of an excess configuration is a union of member copies**: one member of `E*`, or
two (in increasing order), one of them `K₂`, `C₆` or `J`. -/
theorem excess_copies {X : Finset V} (hx : Excess w X) :
    ∃ ks K E, MemberCopies MSBStar ks w X K E ∧
      ((∃ k, ks = [k]) ∨ ∃ k₁ k₂, ks = [k₁, k₂] ∧ k₁ ≤ k₂ ∧ (k₁ ∈ richBStar ∨ k₂ ∈ richBStar)) := by
  rcases hx with ⟨hc, hI⟩ | ⟨K₁, K₂, hne, hc, hI₁, hI₂⟩
  · have hX : X.Nonempty := nonempty_of_mem_comps (w := w) (S := X) (by rw [hc]; simp)
    obtain ⟨k, hk, E, hE⟩ := exists_member_of_isoExc hX hI
    exact ⟨[k], _, _, copies_one hk hE, Or.inl ⟨k, rfl⟩⟩
  · have hK₁ : K₁ ∈ comps w X := by rw [hc]; simp
    have hK₂ : K₂ ∈ comps w X := by rw [hc]; simp
    obtain ⟨a, ha, E₁, hE₁⟩ := exists_member_of_isoExc (nonempty_of_mem_comps hK₁) hI₁
    obtain ⟨b, hb, E₂, hE₂⟩ := msb_to_bstar (nonempty_of_mem_comps hK₂) hI₂
    have hbl : b < MSBStar.length := by
      simp only [richBStar, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl <;> decide
    have hd := comps_disjoint hK₁ hK₂ hne
    have hno := comps_noEdge hK₁ hK₂ hne
    have hX : X = K₁ ∪ K₂ := by
      have := comps_biUnion (w := w) X
      rw [hc] at this
      rw [← this]
      ext x
      simp [Finset.mem_biUnion]
    subst hX
    rcases Nat.le_total a b with hab | hab
    · exact ⟨[a, b], _, _, copies_two ha hbl hE₁ hE₂ hd hno, Or.inr ⟨a, b, rfl, hab, Or.inr hb⟩⟩
    · rw [Finset.union_comm]
      exact ⟨[b, a], _, _, copies_two hbl ha hE₂ hE₁ hd.symm
        (fun x hx y hy => by rw [Sym2.eq_swap]; exact hno y hy x hx),
        Or.inr ⟨b, a, rfl, hab, Or.inl hb⟩⟩

end Copies

/-! ### The real combination is enumerated -/

theorem MSBStar_even : ∀ k < MSBStar.length, (MSBStar.getD k default).n % 2 = 0 := by decide

theorem MSBStar_small : ∀ k < MSBStar.length, (MSBStar.getD k default).n < 64 := by decide

section Count

variable {fr : EFrame} {B : List Mem} {w : Sym2 V → ℕ} {T : Finset V} {c : ℕ → V}
  {E : ℕ → ℕ → V}

theorem nbrs_sub_eq {C : Finset V} (hC : C ⊆ T) (x : V) :
    nbrs w C x = (nbrs w T x).filter (· ∈ C) := by
  ext y
  simp only [mem_nbrs, Finset.mem_filter]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, hC h2, h3⟩, h2⟩
  · rintro ⟨⟨h1, -, h3⟩, h2⟩; exact ⟨h1, h2, h3⟩

theorem coreImg_sub (hR : RealGlue fr B w T c E) : coreImg fr.P.r c ⊆ T := by
  intro x hx
  obtain ⟨u, hu, rfl⟩ := mem_coreImg.1 hx
  exact hR.c_mem u hu

theorem card_coreImg (hR : RealGlue fr B w T c E) : (coreImg fr.P.r c).card = fr.P.r := by
  rw [coreImg, Finset.card_image_of_injOn (fun a ha b hb e => hR.c_inj a (Finset.mem_range.1 ha) b
    (Finset.mem_range.1 hb) e), Finset.card_range]

theorem card_nbrs_core (hR : RealGlue fr B w T c E) {u : ℕ} (hu : u < fr.P.r) :
    (nbrs w (coreImg fr.P.r c) (c u)).card = fr.P.cdeg u := by
  rw [nbrs_sub_eq (coreImg_sub hR), hR.nbrs_core hu, Finset.card_image_of_injOn (fun a ha b hb e =>
    hR.c_inj a (Finset.mem_range.1 (Finset.mem_filter.1 ha).1) b
      (Finset.mem_range.1 (Finset.mem_filter.1 hb).1) e), card_filter_eq_length]
  rfl

theorem cdeg_le_three (hR : RealGlue fr B w T c E) {u : ℕ} (hu : u < fr.P.r) : fr.P.cdeg u ≤ 3 := by
  rw [← card_nbrs_core hR hu, ← hR.cub _ (hR.c_mem u hu)]
  exact Finset.card_le_card (nbrs_subset_of_subset (coreImg_sub hR) _)

/-- **The number of stubs is the number of edges leaving the core.** -/
theorem m_eq_cross (hR : RealGlue fr B w T c E) (hwf : frameWF fr = true) (hG : IsCubicMG w T)
    (hs : IsSimpleMG w T) : fr.P.m = (cross (coreImg fr.P.r c) (edges w T)).card := by
  have h1 := cross_add_two_mul_edges hG hs (coreImg_sub hR)
  have h2 := sum_card_nbrs (w := w) (coreImg fr.P.r c)
  rw [coreImg, Finset.sum_image (fun a ha b hb e => hR.c_inj a (Finset.mem_range.1 ha) b
    (Finset.mem_range.1 hb) e)] at h2
  rw [← coreImg] at h2
  rw [Finset.sum_congr rfl fun u hu => card_nbrs_core hR (Finset.mem_range.1 hu)] at h2
  rw [card_coreImg hR] at h1
  have hm : fr.P.m = ∑ u ∈ Finset.range fr.P.r, (3 - fr.P.cdeg u) := by
    have hf : ∀ s ∈ Finset.range fr.P.m, fr.P.sc s ∈ Finset.range fr.P.r :=
      fun s hs => Finset.mem_range.2 (hR.sc_lt hwf (Finset.mem_range.1 hs))
    have := Finset.card_eq_sum_card_fiberwise hf
    rw [Finset.card_range] at this
    rw [this]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [← hR.length_stubsAt hwf (Finset.mem_range.1 hu), stubsAt, ← card_filter_eq_length]
    congr 1
    ext s
    simp
  have hsum : ∑ u ∈ Finset.range fr.P.r, (3 - fr.P.cdeg u) + ∑ u ∈ Finset.range fr.P.r, fr.P.cdeg u =
      3 * fr.P.r := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun u hu =>
      Nat.sub_add_cancel (cdeg_le_three hR (Finset.mem_range.1 hu)), Finset.sum_const,
      Finset.card_range, smul_eq_mul, mul_comm]
  omega

end Count

/-- Membership in the member combinations of a frame. -/
theorem mem_combosOf_one {MC : List MemC} {okN : ℕ → Bool} {rich : List ℕ} {r m k : ℕ}
    (hk : k < MC.length) (h1 : defOf (MC.getD k default) = m) (h2 : 4 ≤ defOf (MC.getD k default))
    (h3 : okN (r + (MC.getD k default).M.n) = true) : [k] ∈ combosOf MC okN rich r m := by
  unfold combosOf
  refine List.mem_append_left _ (List.mem_map.2 ⟨k, List.mem_filter.2 ⟨List.mem_range.2 hk, ?_⟩, rfl⟩)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact ⟨⟨h1, h2⟩, h3⟩

theorem mem_combosOf_two {MC : List MemC} {okN : ℕ → Bool} {rich : List ℕ} {r m k₁ k₂ : ℕ}
    (hk₁ : k₁ < MC.length) (hk₂ : k₂ < MC.length) (hle : k₁ ≤ k₂)
    (h1 : defOf (MC.getD k₁ default) + defOf (MC.getD k₂ default) = m)
    (h2 : 4 ≤ defOf (MC.getD k₁ default)) (h3 : 4 ≤ defOf (MC.getD k₂ default))
    (h4 : k₁ ∈ rich ∨ k₂ ∈ rich)
    (h5 : okN (r + (MC.getD k₁ default).M.n + (MC.getD k₂ default).M.n) = true) :
    [k₁, k₂] ∈ combosOf MC okN rich r m := by
  unfold combosOf
  refine List.mem_append_right _ (List.mem_flatMap.2 ⟨k₁, List.mem_range.2 hk₁,
    List.mem_map.2 ⟨k₂, List.mem_filter.2 ⟨List.mem_range.2 hk₂, ?_⟩, rfl⟩⟩)
  have h4' : (rich.contains k₁ || rich.contains k₂) = true := by
    rcases h4 with h | h <;> simp [h]
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact ⟨⟨⟨⟨⟨hle, h1⟩, h2⟩, h3⟩, h4'⟩, h5⟩

section Combo

variable {fr : EFrame} {w : Sym2 V → ℕ} {T : Finset V} {c : ℕ → V} {E : ℕ → ℕ → V}
  {ks : List ℕ} {K : ℕ → Finset V}

/-- The facts of one block: its deficiency is the number of edges leaving it, at least four
(3-edge-connectivity and parity), and its order is the member's. -/
theorem block_facts (hG : IsCubicMG w T) (hs : IsSimpleMG w T) (hec : EC3 w T)
    (hR : RealGlue fr (BOf MSBStar ks) w T c E)
    (hM : MemberCopies MSBStar ks w (T \ coreImg fr.P.r c) K E) (hr : 0 < fr.P.r) {b : ℕ}
    (hb : b < ks.length) :
    defOf ((MSBStar.map compile).getD (ks.getD b 0) default) = (cross (K b) (edges w T)).card ∧
      4 ≤ (cross (K b) (edges w T)).card ∧ (K b).card = (MSBStar.getD (ks.getD b 0) default).n := by
  have hkb : ks.getD b 0 < MSBStar.length := hM.lt _ (by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb]; exact List.getElem_mem hb)
  have hKT : K b ⊆ T := (hM.K_sub hb).trans Finset.sdiff_subset
  have hI := hM.iso b hb
  rw [BOf, getD_map_of_lt _ hb 0] at hI
  have hcard : (K b).card = (MSBStar.getD (ks.getD b 0) default).n := by
    rw [hI.card_eq, Finset.card_univ, Fintype.card_fin]
  have hdef := defOf_eq_cross hG hs hI hKT
  rw [← getD_map_compile hkb] at hdef
  refine ⟨hdef, ?_, hcard⟩
  have heven := MSBStar_even _ hkb
  have hpos : ∀ k < MSBStar.length, 0 < (MSBStar.getD k default).n := by decide
  have h1 := cross_add_two_mul_edges hG hs hKT
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (by rw [hcard]; exact hpos _ hkb)
  have htK : c 0 ∉ K b := fun h =>
    (Finset.mem_sdiff.1 (hM.K_sub hb h)).2 (mem_coreImg.2 ⟨0, hr, rfl⟩)
  have h3 := hec (K b) hKT a ha (c 0) (hR.c_mem 0 hr) htK
  omega

theorem getD_one (MS : List Mem) (k : ℕ) : (MS.map compile).getD k default = compile (MS.getD k default)
    ∨ k ≥ MS.length := by
  by_cases h : k < MS.length
  · exact Or.inl (getD_map_compile h)
  · exact Or.inr (by omega)

/-- **The real member combination is one of the check's.** -/
theorem combo_mem (hG : IsCubicMG w T) (hs : IsSimpleMG w T) (hec : EC3 w T)
    (hR : RealGlue fr (BOf MSBStar ks) w T c E) (hwf : frameWF fr = true) (hr : 0 < fr.P.r)
    (hM : MemberCopies MSBStar ks w (T \ coreImg fr.P.r c) K E)
    (hshape : (∃ k, ks = [k]) ∨ ∃ k₁ k₂, ks = [k₁, k₂] ∧ k₁ ≤ k₂ ∧ (k₁ ∈ richBStar ∨ k₂ ∈ richBStar))
    {okN : ℕ → Bool} (hn : okN T.card = true) :
    ks ∈ combosOf (MSBStar.map compile) okN richBStar fr.P.r fr.P.m := by
  have hC := coreImg_sub hR
  have hm := m_eq_cross hR hwf hG hs
  rw [← cross_sdiff] at hm
  have hT := Finset.card_sdiff_add_card_eq_card hC
  rw [card_coreImg hR] at hT
  rcases hshape with ⟨k, rfl⟩ | ⟨k₁, k₂, rfl, hle, hrich⟩
  · obtain ⟨hd, h4, hn0⟩ := block_facts hG hs hec hR hM hr (b := 0) (by simp)
    have hX : T \ coreImg fr.P.r c = K 0 := by rw [hM.cover]; simp
    rw [hX] at hm hT
    simp only [List.getD_cons_zero] at hd h4 hn0
    have hk : k < MSBStar.length := hM.lt k (by simp)
    refine mem_combosOf_one (by rw [List.length_map]; exact hk) (by rw [hd, hm]) (by rw [hd]; exact h4) ?_
    rw [getD_map_compile hk, compile_M, ← hn0, add_comm]
    rw [hT]; exact hn
  · obtain ⟨hd₁, h4₁, hn₁⟩ := block_facts hG hs hec hR hM hr (b := 0) (by simp)
    obtain ⟨hd₂, h4₂, hn₂⟩ := block_facts hG hs hec hR hM hr (b := 1) (by simp)
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hd₁ h4₁ hn₁ hd₂ h4₂ hn₂
    have hX : T \ coreImg fr.P.r c = K 0 ∪ K 1 := by
      rw [hM.cover]
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_range, List.length_cons, List.length_nil,
        Finset.mem_union]
      constructor
      · rintro ⟨b, hb, hx⟩
        have : b = 0 ∨ b = 1 := by omega
        rcases this with rfl | rfl
        · exact Or.inl hx
        · exact Or.inr hx
      · rintro (hx | hx)
        · exact ⟨0, by omega, hx⟩
        · exact ⟨1, by omega, hx⟩
    have hd01 := hM.disj 0 (by simp) 1 (by simp) (by omega)
    have hno01 := hM.no 0 (by simp) 1 (by simp) (by omega)
    have hK0T : K 0 ⊆ T := (hM.K_sub (b := 0) (by simp)).trans Finset.sdiff_subset
    have hK1T : K 1 ⊆ T := (hM.K_sub (b := 1) (by simp)).trans Finset.sdiff_subset
    rw [hX] at hm hT
    have hu := cross_add_two_mul_edges hG hs (Finset.union_subset hK0T hK1T)
    have h0 := cross_add_two_mul_edges hG hs hK0T
    have h1 := cross_add_two_mul_edges hG hs hK1T
    have he := card_edges_union (w := w) hd01
    have hz : ∑ y ∈ K 1, (nbrs w (K 0) y).card = 0 := by
      refine Finset.sum_eq_zero fun y hy => Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_not_mem
        fun x hx => ?_)
      obtain ⟨-, hxK, hw⟩ := mem_nbrs.1 hx
      exact hw (by rw [Sym2.eq_swap]; exact hno01 x hxK y hy)
    rw [hz, add_zero] at he
    have hcu := Finset.card_union_of_disjoint hd01
    have hk₁ : k₁ < MSBStar.length := hM.lt k₁ (by simp)
    have hk₂ : k₂ < MSBStar.length := hM.lt k₂ (by simp)
    refine mem_combosOf_two (by rw [List.length_map]; exact hk₁) (by rw [List.length_map]; exact hk₂)
      hle (by rw [hd₁, hd₂, hm]; omega) (by rw [hd₁]; exact h4₁) (by rw [hd₂]; exact h4₂) hrich ?_
    rw [getD_map_compile hk₁, getD_map_compile hk₂, compile_M, compile_M, ← hn₁, ← hn₂,
      show fr.P.r + (K 0).card + (K 1).card = T.card by omega]
    exact hn

end Combo

/-! ### The expansion sum of a real frame -/

/-- The stub of core vertex `v` chosen by `mkFrame` for the masks `D`. -/
def stubOfF (P : Pat) (v : ℕ) : ℕ := ((List.range P.m).find? fun s => P.sc s == v).getD 0

/-- The mask `cu` of a configuration of `mkFrame sp L A` (`S` and the ports in `W`). -/
def cuOfL (sp : SPat) (L : List ℕ) (Lp : ℕ) : ℕ :=
  maskOf (List.range sp.Sn) ||| maskOf ((L.filter fun v => Lp.testBit v).map (widx sp.Sn L))

/-- The mask `D` of a configuration of `mkFrame sp L A` (the stubs of the ports in `X`). -/
def DOfL (sp : SPat) (L : List ℕ) (A : List (ℕ × ℕ)) (Lp : ℕ) : ℕ :=
  maskOf (((List.range sp.Sn).filter fun v => Lp.testBit v && !L.contains v).map
    (stubOfF (mkFrame sp L A).P))

theorem mkFrame_confs (sp : SPat) (L : List ℕ) (A : List (ℕ × ℕ)) :
    (mkFrame sp L A).confs = sp.confL.map fun Lp => (cuOfL sp L Lp, DOfL sp L A Lp) := rfl

theorem testBit_cuOfL {sp : SPat} {L : List ℕ} {Lp u : ℕ} :
    (cuOfL sp L Lp).testBit u = true ↔ u < sp.Sn ∨ ∃ x ∈ L, Lp.testBit x = true ∧ widx sp.Sn L x = u := by
  simp only [cuOfL, Nat.testBit_or, testBit_maskOf, Bool.or_eq_true, decide_eq_true_eq,
    List.mem_range, List.mem_map, List.mem_filter, and_assoc]

theorem not_contains_iff {L : List ℕ} {x : ℕ} : (!L.contains x) = true ↔ x ∉ L := by simp

theorem testBit_DOfL {sp : SPat} {L : List ℕ} {A : List (ℕ × ℕ)} {Lp s : ℕ} :
    (DOfL sp L A Lp).testBit s = true ↔ ∃ x < sp.Sn, Lp.testBit x = true ∧ x ∉ L ∧
      stubOfF (mkFrame sp L A).P x = s := by
  simp only [DOfL, testBit_maskOf, decide_eq_true_eq, List.mem_map, List.mem_filter, List.mem_range,
    Bool.and_eq_true, not_contains_iff]
  constructor
  · rintro ⟨x, ⟨hx, hb, hL⟩, rfl⟩; exact ⟨x, hx, hb, hL, rfl⟩
  · rintro ⟨x, hx, hb, hL, rfl⟩; exact ⟨x, ⟨hx, hb, hL⟩, rfl⟩

theorem stubOfF_spec {P : Pat} {v : ℕ} (h : ∃ s < P.m, P.sc s = v) :
    stubOfF P v < P.m ∧ P.sc (stubOfF P v) = v := by
  unfold stubOfF
  cases hf : (List.range P.m).find? fun s => P.sc s == v with
  | none =>
    rw [List.find?_eq_none] at hf
    obtain ⟨s, hs, e⟩ := h
    exact absurd (by simpa using e) (hf s (List.mem_range.2 hs))
  | some s =>
    have h1 := List.find?_some hf
    have h2 := List.mem_of_find?_eq_some hf
    simp only [Option.getD_some]
    exact ⟨List.mem_range.1 h2, by simpa using h1⟩

/-- The image of a difference under an isomorphism. -/
theorem isoOn_image_sdiff {V' : Type*} [DecidableEq V'] {f : V' → V} {w' : Sym2 V' → ℕ}
    {S' : Finset V'} {w : Sym2 V → ℕ} {S : Finset V} (h : IsoOn f w' S' w S) {R : Finset V'}
    (hR : R ⊆ S') : (S' \ R).image f = S \ R.image f := by
  ext x
  simp only [Finset.mem_image, Finset.mem_sdiff]
  constructor
  · rintro ⟨y, ⟨hy, hyR⟩, rfl⟩
    refine ⟨h.mem_of_mem hy, ?_⟩
    rintro ⟨z, hz, e⟩
    exact hyR (h.inj z (hR hz) y hy e ▸ hz)
  · rintro ⟨hx, hxR⟩
    obtain ⟨y, hy, rfl⟩ := h.exists_pre hx
    exact ⟨y, ⟨hy, fun hyR => hxR ⟨y, hyR, rfl⟩⟩, rfl⟩

section Sum

variable {F : FramePat} {sp : SPat} {w : Sym2 V → ℕ} {T : Finset V} {v p : ℕ → V} {L : List ℕ}
  {ks : List ℕ} {E : ℕ → ℕ → V}

/-- The outside neighbours of an `S`-vertex with a port outside `L`: its port. -/
theorem outN_port (hC : Compat F sp) (hR : FrameEmb F w T v p) (hLp : ∀ x ∈ L, x ∈ F.port) {x : ℕ} (hx : x < sp.Sn) (hxp : x ∈ F.port) (hxL : x ∉ L) :
    outN w T (sp.Sn + L.length) (coreMap sp.Sn L v p) x = {p x} := by
  have hxk : x < F.k := hC.Sn ▸ hx
  rw [outN, coreImg_coreMap hC, coreMap, if_pos hx]
  ext y
  simp only [Finset.mem_filter, Finset.mem_singleton, Finset.mem_union, mem_frameS,
    List.mem_toFinset, List.mem_map, not_or, not_exists, not_and]
  constructor
  · rintro ⟨hy, hyS, -⟩
    rcases hR.nbr x hxk y hy with ⟨j, hj, rfl⟩ | ⟨-, rfl⟩
    · exact absurd rfl (hyS j hj)
    · rfl
  · rintro rfl
    refine ⟨mem_nbrs.2 ⟨hR.pout x hxp x hxk, hR.pmem x hxp, hR.padj x hxp⟩,
      fun j hj e => hR.pout x hxp j hj e.symm, fun a ha e => ?_⟩
    exact hxL (hR.pinj a (hLp a ha) x hxp e ▸ ha)

/-- **Each configuration's term is M7's.** -/
theorem childPm_eq (hF : F.wf = true) (hC : Compat F sp) (hR : FrameEmb F w T v p)
    (hLn : L.Nodup) (hLp : ∀ x ∈ L, x ∈ F.port)
    (hRG : RealGlue (mkFrame sp L (realA w p L)) (BOf MSBStar ks) w T (coreMap sp.Sn L v p) E)
    (hwf : frameWF (mkFrame sp L (realA w p L)) = true) {μ : ℕ} (hμ : μ ∈ F.confMus) :
    childPm (mkFrame sp L (realA w p L)).P (BOf MSBStar ks)
        (qStar (mkFrame sp L (realA w p L)).P w T (coreMap sp.Sn L v p) (BOf MSBStar ks) E)
        (cuOfL sp L (maskOf (F.confL μ)), DOfL sp L (realA w p L) (maskOf (F.confL μ))) =
      pm w (T \ frameU F v p μ) := by
  set fr := mkFrame sp L (realA w p L) with hfr
  set B := BOf MSBStar ks
  set c := coreMap sp.Sn L v p
  set q := qStar fr.P w T c B E
  set Lp := maskOf (F.confL μ)
  have hLp' : ∀ x, Lp.testBit x = true ↔ x ∈ F.confL μ := fun x => by
    rw [testBit_maskOf, decide_eq_true_eq]
  have hcl : ∀ x ∈ F.confL μ, x ∈ F.port := fun x hx => FrameEmb.confL_port hF hR hμ hx
  have hclk : ∀ x ∈ F.confL μ, x < sp.Sn := fun x hx => by
    rw [hC.Sn]; exact FrameEmb.port_lt hF hR (hcl x hx)
  have hr : fr.P.r = sp.Sn + L.length := rfl
  -- the stub of a port of `X` and its end
  have hstub : ∀ x < sp.Sn, x ∈ F.port → x ∉ L →
      stubOfF fr.P x < fr.P.m ∧ fr.P.sc (stubOfF fr.P x) = x ∧
        E (q (stubOfF fr.P x)).1 (q (stubOfF fr.P x)).2 = p x := by
    intro x hx hxp hxL
    have hxr : x < fr.P.r := by rw [hr]; omega
    have hout := outN_port hC hR hLp hx hxp hxL
    have hex : ∃ s < fr.P.m, fr.P.sc s = x := by
      have hlen := hRG.length_stubsAt hwf hxr
      rw [← hRG.card_outN hxr, hr, hout, Finset.card_singleton] at hlen
      obtain ⟨s, hs⟩ := List.exists_mem_of_length_pos (by omega : 0 < (stubsAt fr.P x).length)
      exact ⟨s, (mem_stubsAt.1 hs).1, (mem_stubsAt.1 hs).2⟩
    obtain ⟨h1, h2⟩ := stubOfF_spec hex
    refine ⟨h1, h2, ?_⟩
    have := hRG.qStar_E hwf h1
    rw [h2, hr, hout, Finset.mem_singleton] at this
    exact this
  -- the removed set
  set R := cSet fr.P (Sum.inl : ℕ → FV) (cuOfL sp L Lp) ∪
    tSet fr.P (tq q) (DOfL sp L (realA w p L) Lp) with hRdef
  have hRsub : R ⊆ gVS fr.P B := by
    intro z hz
    rcases Finset.mem_union.1 hz with h | h
    · obtain ⟨u, hu, -, rfl⟩ := mem_cSet.1 h
      exact inl_mem_gVS hu
    · obtain ⟨s, hs, -, rfl⟩ := mem_tSet.1 h
      exact inr_mem_gVS ((hRG.qStar_valid hwf) s hs).1 ((hRG.qStar_valid hwf) s hs).2
  have himg : R.image (gmap c E) = frameU F v p μ := by
    ext y
    simp only [hRdef, Finset.image_union, Finset.mem_union, Finset.mem_image, mem_cSet, mem_tSet,
      frameU, mem_frameS, List.mem_toFinset, List.mem_map]
    constructor
    · rintro (⟨z, ⟨u, hu, hb, rfl⟩, rfl⟩ | ⟨z, ⟨s, hs, hb, rfl⟩, rfl⟩)
      · rcases testBit_cuOfL.1 hb with h | ⟨x, hxL, hxb, rfl⟩
        · exact Or.inl ⟨u, hC.Sn ▸ h, by simp [gmap, c, coreMap, h]⟩
        · refine Or.inr ⟨x, (hLp' x).1 hxb, ?_⟩
          have hxi : L.idxOf x < L.length := List.idxOf_lt_length hxL
          simp only [gmap, c, coreMap, widx, if_neg (by omega : ¬ sp.Sn + L.idxOf x < sp.Sn),
            Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hxi,
            Option.getD_some, List.getElem_idxOf]
      · obtain ⟨x, hx, hxb, hxL, rfl⟩ := testBit_DOfL.1 hb
        have hxm := (hLp' x).1 hxb
        refine Or.inr ⟨x, hxm, ?_⟩
        exact ((hstub x hx (hcl x hxm) hxL).2.2).symm
    · rintro (⟨i, hi, rfl⟩ | ⟨x, hxm, rfl⟩)
      · refine Or.inl ⟨Sum.inl i, ⟨i, by rw [hr]; rw [hC.Sn] at *; omega,
          testBit_cuOfL.2 (Or.inl (hC.Sn ▸ hi)), rfl⟩, ?_⟩
        simp [gmap, c, coreMap, hC.Sn ▸ hi]
      · by_cases hxL : x ∈ L
        · refine Or.inl ⟨Sum.inl (widx sp.Sn L x), ⟨widx sp.Sn L x, ?_,
            testBit_cuOfL.2 (Or.inr ⟨x, hxL, (hLp' x).2 hxm, rfl⟩), rfl⟩, ?_⟩
          · have := List.idxOf_lt_length hxL
            rw [hr, widx]; omega
          · have hxi : L.idxOf x < L.length := List.idxOf_lt_length hxL
            simp only [gmap, c, coreMap, widx, if_neg (by omega : ¬ sp.Sn + L.idxOf x < sp.Sn),
              Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hxi,
              Option.getD_some, List.getElem_idxOf]
        · obtain ⟨h1, -, h3⟩ := hstub x (hclk x hxm) (hcl x hxm) hxL
          refine Or.inr ⟨Sum.inr (q (stubOfF fr.P x)), ⟨stubOfF fr.P x, h1,
            testBit_DOfL.2 ⟨x, hclk x hxm, (hLp' x).2 hxm, hxL, rfl⟩, rfl⟩, ?_⟩
          exact h3
  -- distinct ends
  have hT : TInj fr.P (tq q) (DOfL sp L (realA w p L) Lp) := by
    intro s hs s' hs' hb hb' e
    obtain ⟨x, hx, hxb, hxL, rfl⟩ := testBit_DOfL.1 hb
    obtain ⟨x', hx', hxb', hxL', rfl⟩ := testBit_DOfL.1 hb'
    have hxm := (hLp' x).1 hxb
    have hxm' := (hLp' x').1 hxb'
    have e1 := (hstub x hx (hcl x hxm) hxL).2.2
    have e2 := (hstub x' hx' (hcl x' hxm') hxL').2.2
    have hq : q (stubOfF fr.P x) = q (stubOfF fr.P x') := Sum.inr_injective e
    rw [hq, e2] at e1
    rw [hR.pinj x' (hcl x' hxm') x (hcl x hxm) e1]
  show (if TInj fr.P (tq q) (DOfL sp L (realA w p L) Lp) then
    pm (gW fr.P B fr.P.m q) (gVS fr.P B \ R) else 0) = pm w (T \ frameU F v p μ)
  rw [if_pos hT, ← himg, ← isoOn_image_sdiff (hRG.iso hwf) hRsub, (hRG.iso hwf).pm_image _
    Finset.sdiff_subset]

end Sum

/-! ### The excess bound for a representative frame -/

theorem sum_map_getD {α : Type} (f : α → ℕ) (d : α) :
    ∀ l : List α, (l.map f).sum = ∑ b ∈ Finset.range l.length, f (l.getD b d)
  | [] => by simp
  | a :: l => by
    rw [List.map_cons, List.sum_cons, sum_map_getD f d l, List.length_cons, Finset.sum_range_succ']
    simp [add_comm]

theorem card_X_eq {MS : List Mem} {ks : List ℕ} {w : Sym2 V → ℕ} {X : Finset V} {K : ℕ → Finset V}
    {E : ℕ → ℕ → V} (hM : MemberCopies MS ks w X K E) : X.card = nX (BOf MS ks) := by
  rw [hM.cover, Finset.card_biUnion (fun b hb b' hb' hne => hM.disj b (Finset.mem_range.1 hb) b'
    (Finset.mem_range.1 hb') hne), nX, sum_map_getD (fun M : Mem => M.n) default (BOf MS ks),
    length_BOf]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [(hM.iso b (Finset.mem_range.1 hb)).card_eq, Finset.card_univ, Fintype.card_fin]

/-- **The excess bound for a representative unmatched set `L`**: if the child of the frame of
`L` is `Excess`, the expansion sum is at most `2^((n−2)/3)`, for every frame of the check. -/
theorem expSum_le_of_rep {F : FramePat} (hF : F.wf = true) {sp : SPat} (hC : Compat F sp)
    (hk : 0 < sp.Sn) {okN : ℕ → Bool} {Ls : List (List ℕ)}
    (hchk : ∀ fr ∈ framesOf sp Ls, FrameChecked MSBStar okN richBStar fr)
    {w : Sym2 V → ℕ} {T : Finset V} (hG : IsCubicMG w T) (hs : IsSimpleMG w T) (hec : EC3 w T)
    (hg : GirthGe sp.g w T) {v p : ℕ → V} (hR : FrameEmb F w T v p) {L : List ℕ} (hL : L ∈ Ls)
    (hLn : L.Nodup) (hLp : ∀ x ∈ L, x ∈ F.port)
    (hx : Excess w (T \ (frameS F v ∪ (L.map p).toFinset))) (hn : okN T.card = true) :
    expSum w T (frameS F v) ≤ 2 ^ ((T.card - 2) / 3) := by
  obtain ⟨ks, K, E, hM, hshape⟩ := excess_copies hx
  have hcub : ∀ x ∈ T, (nbrs w T x).card = 3 := fun x hx => card_nbrs_of_simple hG hs hx
  have hRG := realGlue_of (sp := sp) hF hC hR hLn hLp hcub hM
    (fun k hk => MSBStar_small k (hM.lt k hk))
  have hfr : mkFrame sp L (realA w p L) ∈ framesOf sp Ls := by
    unfold framesOf
    rw [List.mem_flatMap]
    refine ⟨L, hL, List.mem_filterMap.2 ⟨realA w p L, List.mem_sublists.2 List.filter_sublist, ?_⟩⟩
    rw [if_pos]
    unfold degOK
    rw [List.all_eq_true]
    intro u hu
    exact decide_eq_true (cdeg_le_three hRG (List.mem_range.1 hu))
  obtain ⟨hwf, hall⟩ := hchk _ hfr
  have hr : 0 < (mkFrame sp L (realA w p L)).P.r := by rw [mkFrame_r]; omega
  have hM' : MemberCopies MSBStar ks w
      (T \ coreImg (mkFrame sp L (realA w p L)).P.r (coreMap sp.Sn L v p)) K E := by
    rw [mkFrame_r, coreImg_coreMap hC]; exact hM
  have hks := combo_mem hG hs hec hRG hwf hr hM' hshape hn
  have hadm := hRG.adm hwf (MS := MSBStar) (fun k hk => hM.lt k hk) rfl hg
  have hsum := hall ks hks _ hadm
  have e : ((mkFrame sp L (realA w p L)).confs.map (childPm (mkFrame sp L (realA w p L)).P
      (BOf MSBStar ks) (qStar (mkFrame sp L (realA w p L)).P w T (coreMap sp.Sn L v p)
        (BOf MSBStar ks) E))).sum = (F.confMus.map fun μ => pm w (T \ frameU F v p μ)).sum := by
    rw [mkFrame_confs, hC.confL, List.map_map, List.map_map]
    congr 1
    refine List.map_congr_left fun μ hμ => ?_
    exact childPm_eq hF hC hR hLn hLp hRG hwf hμ
  have hcard : T.card = (mkFrame sp L (realA w p L)).P.r + nX (BOf MSBStar ks) := by
    have h1 := Finset.card_sdiff_add_card_eq_card (coreImg_sub hRG)
    rw [card_coreImg hRG, card_X_eq hM'] at h1
    omega
  rw [expSum_frame hF hR, ← e, hcard]
  exact hsum

end XS

end Eppstein
