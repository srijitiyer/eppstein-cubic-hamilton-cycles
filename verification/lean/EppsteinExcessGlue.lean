import EppsteinExcessSound

/-!
# The excess gluing checks: a real frame is a glued graph (Milestone 8)

Let `(w, T)` be a graph in which every vertex has three neighbours, with the core of a frame `fr`
embedded by `c` (adjacency exactly the frame's) and the rest of `T` the disjoint union of copies
`E b` of the members `B` (adjacency inside each copy exactly the member's, none between copies):
a **real frame** (`RealGlue`). Then (`realGlue_iso`, `realGlue_adm`)
* the **canonical placement** `qStar` (the stubs of each core vertex, in increasing order, end at
  its outside neighbours in increasing order of their keys `(b, i)`) is admissible for the check's
  combination (capacities, the order at two-stub core vertices, free member vertices; girth from
  `(w, T)`);
* the glued graph of `qStar` is isomorphic to `(w, T)` (`IsoOn gmap`).
-/

set_option linter.unusedSectionVars false

namespace Eppstein

namespace XS

open Cl Finset Classical

variable {V : Type*} [DecidableEq V]

/-- **A real frame** of `fr` in `(w, T)` with member copies `E b` of `B`. -/
structure RealGlue (fr : EFrame) (B : List Mem) (w : Sym2 V → ℕ) (T : Finset V) (c : ℕ → V)
    (E : ℕ → ℕ → V) : Prop where
  cub : ∀ x ∈ T, (nbrs w T x).card = 3
  c_mem : ∀ u < fr.P.r, c u ∈ T
  c_inj : ∀ u < fr.P.r, ∀ u' < fr.P.r, c u = c u' → u = u'
  c_adj : ∀ u < fr.P.r, ∀ u' < fr.P.r, u ≠ u' → (w s(c u, c u') ≠ 0 ↔ fr.P.cA u u' = true)
  E_mem : ∀ b < B.length, ∀ i < (B.getD b default).n, E b i ∈ T
  E_ne : ∀ b < B.length, ∀ i < (B.getD b default).n, ∀ u < fr.P.r, E b i ≠ c u
  E_inj : ∀ b < B.length, ∀ i < (B.getD b default).n, ∀ b' < B.length,
    ∀ i' < (B.getD b' default).n, E b i = E b' i' → b = b' ∧ i = i'
  E_adj : ∀ b < B.length, ∀ i < (B.getD b default).n, ∀ i' < (B.getD b default).n, i ≠ i' →
    (w s(E b i, E b i') ≠ 0 ↔ (B.getD b default).adjB i i' = true)
  E_no : ∀ b < B.length, ∀ i < (B.getD b default).n, ∀ b' < B.length,
    ∀ i' < (B.getD b' default).n, b ≠ b' → w s(E b i, E b' i') = 0
  cover : ∀ x ∈ T, (∃ u < fr.P.r, c u = x) ∨ ∃ b < B.length, ∃ i < (B.getD b default).n, E b i = x
  small : ∀ b < B.length, (B.getD b default).n < 64

/-! ### The canonical placement -/

/-- The core image. -/
def coreImg (r : ℕ) (c : ℕ → V) : Finset V := (Finset.range r).image c

/-- The neighbours of core vertex `u` outside the core. -/
def outN (w : Sym2 V → ℕ) (T : Finset V) (r : ℕ) (c : ℕ → V) (u : ℕ) : Finset V :=
  (nbrs w T (c u)).filter (· ∉ coreImg r c)

/-- The key `(b, i)` of the vertex `E b i`. -/
noncomputable def keyOf (B : List Mem) (E : ℕ → ℕ → V) (x : V) : ℕ × ℕ :=
  if h : ∃ p : ℕ × ℕ, p.1 < B.length ∧ p.2 < (B.getD p.1 default).n ∧ E p.1 p.2 = x then
    Classical.choose h else (0, 0)

/-- Keys as numbers (lexicographic order). -/
def keyN (p : ℕ × ℕ) : ℕ := 64 * p.1 + p.2

/-- Back from numbers to keys. -/
def decN (k : ℕ) : ℕ × ℕ := (k / 64, k % 64)

theorem decN_keyN {p : ℕ × ℕ} (h : p.2 < 64) : decN (keyN p) = p := by
  unfold decN keyN
  ext <;> simp <;> omega

/-- The sorted keys of the outside neighbours of core vertex `u`. -/
noncomputable def sKeys (w : Sym2 V → ℕ) (T : Finset V) (r : ℕ) (c : ℕ → V) (B : List Mem)
    (E : ℕ → ℕ → V) (u : ℕ) : List ℕ :=
  ((outN w T r c u).image fun x => keyN (keyOf B E x)).sort (· ≤ ·)

/-- The stubs of core vertex `u`. -/
def stubsAt (P : Pat) (u : ℕ) : List ℕ := (List.range P.m).filter fun s => P.sc s == u

/-- **The canonical placement of a real frame.** -/
noncomputable def qStar (P : Pat) (w : Sym2 V → ℕ) (T : Finset V) (c : ℕ → V) (B : List Mem)
    (E : ℕ → ℕ → V) (s : ℕ) : ℕ × ℕ :=
  decN ((sKeys w T P.r c B E (P.sc s)).getD ((stubsAt P (P.sc s)).idxOf s) 0)

/-- The map from the glued graph to the real frame. -/
def gmap (c : ℕ → V) (E : ℕ → ℕ → V) : FV → V
  | .inl u => c u
  | .inr p => E p.1 p.2

variable {fr : EFrame} {B : List Mem} {w : Sym2 V → ℕ} {T : Finset V} {c : ℕ → V}
  {E : ℕ → ℕ → V}

theorem mem_coreImg {r : ℕ} {x : V} : x ∈ coreImg r c ↔ ∃ u < r, c u = x := by
  simp [coreImg]

theorem mem_stubsAt {P : Pat} {u s : ℕ} : s ∈ stubsAt P u ↔ s < P.m ∧ P.sc s = u := by
  simp [stubsAt]

theorem stubsAt_sorted (P : Pat) (u : ℕ) : (stubsAt P u).Sorted (· < ·) :=
  (List.sorted_lt_range _).filter _

theorem stubsAt_nodup (P : Pat) (u : ℕ) : (stubsAt P u).Nodup :=
  List.nodup_range.filter _

theorem count_pre (q : ℕ → ℕ × ℕ) (a : ℕ × ℕ) : ∀ m,
    (pre q m).count a = ((Finset.range m).filter fun s => q s = a).card
  | 0 => by simp [pre]
  | m + 1 => by
    rw [pre_succ, List.count_append, count_pre q a m, Finset.range_succ, Finset.filter_insert]
    by_cases h : q m = a
    · rw [if_pos h, Finset.card_insert_of_not_mem (by simp), h, List.count_singleton_self]
    · rw [if_neg h, List.count_singleton]
      simp [h]

namespace RealGlue

variable (hR : RealGlue fr B w T c E)
include hR

theorem keyOf_spec {x : V} (hx : x ∈ T) (hxc : x ∉ coreImg fr.P.r c) :
    (keyOf B E x).1 < B.length ∧ (keyOf B E x).2 < (B.getD (keyOf B E x).1 default).n ∧
      E (keyOf B E x).1 (keyOf B E x).2 = x := by
  have hex : ∃ p : ℕ × ℕ, p.1 < B.length ∧ p.2 < (B.getD p.1 default).n ∧ E p.1 p.2 = x := by
    rcases hR.cover x hx with ⟨u, hu, rfl⟩ | ⟨b, hb, i, hi, rfl⟩
    · exact absurd (mem_coreImg.2 ⟨u, hu, rfl⟩) hxc
    · exact ⟨(b, i), hb, hi, rfl⟩
  rw [keyOf, dif_pos hex]
  exact Classical.choose_spec hex

theorem keyOf_E {b i : ℕ} (hb : b < B.length) (hi : i < (B.getD b default).n) :
    keyOf B E (E b i) = (b, i) := by
  have hx := hR.E_mem b hb i hi
  have hxc : E b i ∉ coreImg fr.P.r c := fun h => by
    obtain ⟨u, hu, e⟩ := mem_coreImg.1 h
    exact hR.E_ne b hb i hi u hu e.symm
  obtain ⟨h1, h2, h3⟩ := hR.keyOf_spec hx hxc
  obtain ⟨e1, e2⟩ := hR.E_inj _ h1 _ h2 b hb i hi h3
  exact Prod.ext e1 e2

theorem keyN_inj {x y : V} (hx : x ∈ T) (hxc : x ∉ coreImg fr.P.r c) (hy : y ∈ T)
    (hyc : y ∉ coreImg fr.P.r c) (e : keyN (keyOf B E x) = keyN (keyOf B E y)) : x = y := by
  obtain ⟨hx1, hx2, hx3⟩ := hR.keyOf_spec hx hxc
  obtain ⟨hy1, hy2, hy3⟩ := hR.keyOf_spec hy hyc
  have s1 := hR.small _ hx1
  have s2 := hR.small _ hy1
  have : keyOf B E x = keyOf B E y := by
    rw [← decN_keyN (show (keyOf B E x).2 < 64 by omega),
      ← decN_keyN (show (keyOf B E y).2 < 64 by omega), e]
  rw [← hx3, ← hy3, this]

theorem outN_sub {u : ℕ} {x : V} (hx : x ∈ outN w T fr.P.r c u) :
    x ∈ T ∧ x ∉ coreImg fr.P.r c := by
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
  exact ⟨(mem_nbrs.1 h1).2.1, h2⟩

/-- The core neighbours of a core vertex are the images of its frame neighbours. -/
theorem nbrs_core {u : ℕ} (hu : u < fr.P.r) :
    (nbrs w T (c u)).filter (· ∈ coreImg fr.P.r c) =
      ((Finset.range fr.P.r).filter fun u' => fr.P.cA u u' = true).image c := by
  ext y
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range, mem_coreImg, mem_nbrs]
  constructor
  · rintro ⟨⟨hyne, -, hw⟩, u', hu', rfl⟩
    have hne : u ≠ u' := fun e => hyne (by rw [e])
    exact ⟨u', ⟨hu', (hR.c_adj u hu u' hu' hne).1 hw⟩, rfl⟩
  · rintro ⟨u', ⟨hu', ha⟩, rfl⟩
    have hne : u ≠ u' := fun e => by rw [e, Pat.cA_self] at ha; exact Bool.false_ne_true ha
    exact ⟨⟨fun e => hne (hR.c_inj u' hu' u hu e).symm, hR.c_mem u' hu',
      (hR.c_adj u hu u' hu' hne).2 ha⟩, u', hu', rfl⟩

/-- **A core vertex has `3 − (core degree)` outside neighbours.** -/
theorem card_outN {u : ℕ} (hu : u < fr.P.r) : (outN w T fr.P.r c u).card = 3 - fr.P.cdeg u := by
  have h3 := hR.cub _ (hR.c_mem u hu)
  have hsplit := Finset.filter_card_add_filter_neg_card_eq_card
    (s := nbrs w T (c u)) (fun y => y ∈ coreImg fr.P.r c)
  rw [hR.nbrs_core hu, Finset.card_image_of_injOn (fun a ha b hb e => hR.c_inj a
    (Finset.mem_range.1 (Finset.mem_filter.1 ha).1) b (Finset.mem_range.1 (Finset.mem_filter.1 hb).1) e),
    card_filter_eq_length] at hsplit
  unfold outN Pat.cdeg
  omega

theorem keys_injOn {u : ℕ} :
    Set.InjOn (fun x => keyN (keyOf B E x)) (outN w T fr.P.r c u : Set V) := by
  intro x hx y hy e
  obtain ⟨hxT, hxc⟩ := hR.outN_sub hx
  obtain ⟨hyT, hyc⟩ := hR.outN_sub hy
  exact hR.keyN_inj hxT hxc hyT hyc e

theorem length_sKeys {u : ℕ} :
    (sKeys w T fr.P.r c B E u).length = (outN w T fr.P.r c u).card := by
  rw [sKeys, Finset.length_sort, Finset.card_image_of_injOn hR.keys_injOn]

theorem length_stubsAt (hwf : frameWF fr = true) {u : ℕ} (hu : u < fr.P.r) :
    (stubsAt fr.P u).length = 3 - fr.P.cdeg u := by
  obtain ⟨-, -, -, -, -, hsc⟩ := frameWF_spec hwf
  unfold stubCountOK at hsc
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hsc
  exact hsc u hu

theorem length_stubsAt_eq (hwf : frameWF fr = true) {u : ℕ} (hu : u < fr.P.r) :
    (stubsAt fr.P u).length = (sKeys w T fr.P.r c B E u).length := by
  rw [hR.length_sKeys, hR.card_outN hu, hR.length_stubsAt hwf hu]

theorem sc_lt (hwf : frameWF fr = true) {s : ℕ} (hs : s < fr.P.m) : fr.P.sc s < fr.P.r :=
  sc_lt_of_wf (frameWF_spec hwf).1 hs

/-- The index of a stub among the stubs of its core vertex. -/
theorem idx_lt (hwf : frameWF fr = true) {s : ℕ} (hs : s < fr.P.m) :
    (stubsAt fr.P (fr.P.sc s)).idxOf s < (sKeys w T fr.P.r c B E (fr.P.sc s)).length := by
  rw [← hR.length_stubsAt_eq hwf (hR.sc_lt hwf hs)]
  exact List.idxOf_lt_length (mem_stubsAt.2 ⟨hs, rfl⟩)

/-- **Every stub ends at an outside neighbour of its core vertex.** -/
theorem qStar_spec (hwf : frameWF fr = true) {s : ℕ} (hs : s < fr.P.m) :
    ∃ x ∈ outN w T fr.P.r c (fr.P.sc s), qStar fr.P w T c B E s = keyOf B E x := by
  have hlt := hR.idx_lt hwf hs
  have hmem : (sKeys w T fr.P.r c B E (fr.P.sc s)).getD
      ((stubsAt fr.P (fr.P.sc s)).idxOf s) 0 ∈ sKeys w T fr.P.r c B E (fr.P.sc s) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact List.getElem_mem hlt
  rw [sKeys, Finset.mem_sort, Finset.mem_image] at hmem
  obtain ⟨x, hx, e⟩ := hmem
  refine ⟨x, hx, ?_⟩
  obtain ⟨hxT, hxc⟩ := hR.outN_sub hx
  obtain ⟨h1, h2, -⟩ := hR.keyOf_spec hxT hxc
  have := hR.small _ h1
  rw [qStar, sKeys, ← e, decN_keyN (by omega)]

theorem qStar_valid (hwf : frameWF fr = true) : ValidQ fr.P B (qStar fr.P w T c B E) := by
  intro s hs
  obtain ⟨x, hx, e⟩ := hR.qStar_spec hwf hs
  obtain ⟨hxT, hxc⟩ := hR.outN_sub hx
  obtain ⟨h1, h2, -⟩ := hR.keyOf_spec hxT hxc
  rw [e]
  exact ⟨h1, h2⟩

theorem qStar_E (hwf : frameWF fr = true) {s : ℕ} (hs : s < fr.P.m) :
    E (qStar fr.P w T c B E s).1 (qStar fr.P w T c B E s).2 ∈ outN w T fr.P.r c (fr.P.sc s) := by
  obtain ⟨x, hx, e⟩ := hR.qStar_spec hwf hs
  obtain ⟨hxT, hxc⟩ := hR.outN_sub hx
  rw [e, (hR.keyOf_spec hxT hxc).2.2]
  exact hx

/-- The keys of the sorted list decode injectively. -/
theorem decN_inj_sKeys {u : ℕ} {k k' : ℕ} (hk : k ∈ sKeys w T fr.P.r c B E u)
    (hk' : k' ∈ sKeys w T fr.P.r c B E u) (e : decN k = decN k') : k = k' := by
  rw [sKeys, Finset.mem_sort, Finset.mem_image] at hk hk'
  obtain ⟨x, hx, rfl⟩ := hk
  obtain ⟨y, hy, rfl⟩ := hk'
  obtain ⟨hxT, hxc⟩ := hR.outN_sub hx
  obtain ⟨hyT, hyc⟩ := hR.outN_sub hy
  obtain ⟨hx1, hx2, -⟩ := hR.keyOf_spec hxT hxc
  obtain ⟨hy1, hy2, -⟩ := hR.keyOf_spec hyT hyc
  have := hR.small _ hx1
  have := hR.small _ hy1
  rw [decN_keyN (by omega), decN_keyN (by omega)] at e
  rw [e]

/-- **Stubs of one core vertex end at different vertices.** -/
theorem qStar_inj (hwf : frameWF fr = true) {s s' : ℕ} (hs : s < fr.P.m) (hs' : s' < fr.P.m)
    (hsc : fr.P.sc s = fr.P.sc s') (e : qStar fr.P w T c B E s = qStar fr.P w T c B E s') :
    s = s' := by
  set u := fr.P.sc s with hu
  have hlt := hR.idx_lt hwf hs
  have hlt' := hR.idx_lt hwf hs'
  rw [← hsc] at hlt'
  unfold qStar at e
  rw [← hsc, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt', Option.getD_some] at e
  have e2 := hR.decN_inj_sKeys (List.getElem_mem hlt) (List.getElem_mem hlt') e
  have hnd : (sKeys w T fr.P.r c B E u).Nodup := Finset.sort_nodup _ _
  have hidx : (stubsAt fr.P u).idxOf s = (stubsAt fr.P u).idxOf s' := (hnd.getElem_inj_iff).1 e2
  have hm : s ∈ stubsAt fr.P u := mem_stubsAt.2 ⟨hs, rfl⟩
  have hm' : s' ∈ stubsAt fr.P u := mem_stubsAt.2 ⟨hs', hsc.symm⟩
  have := congrArg (fun j => (stubsAt fr.P u).getD j 0) hidx
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (List.idxOf_lt_length hm),
    List.getElem?_eq_getElem (List.idxOf_lt_length hm'), Option.getD_some,
    List.getElem_idxOf] at this
  exact this

/-- **Every outside neighbour of a core vertex is the end of one of its stubs.** -/
theorem qStar_surj (hwf : frameWF fr = true) {u : ℕ} (hu : u < fr.P.r) {x : V}
    (hx : x ∈ outN w T fr.P.r c u) :
    ∃ s < fr.P.m, fr.P.sc s = u ∧ qStar fr.P w T c B E s = keyOf B E x := by
  set St := (stubsAt fr.P u).toFinset
  set Kx := (outN w T fr.P.r c u).image (keyOf B E)
  have hsub : St.image (qStar fr.P w T c B E) ⊆ Kx := by
    intro k hk
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hk
    obtain ⟨hs1, hs2⟩ := mem_stubsAt.1 (List.mem_toFinset.1 hs)
    obtain ⟨y, hy, e⟩ := hR.qStar_spec hwf hs1
    rw [hs2] at hy
    exact Finset.mem_image.2 ⟨y, hy, e.symm⟩
  have hcard : Kx.card ≤ (St.image (qStar fr.P w T c B E)).card := by
    have hc1 : (St.image (qStar fr.P w T c B E)).card = St.card :=
      Finset.card_image_of_injOn (fun a ha b hb e => by
        obtain ⟨ha1, ha2⟩ := mem_stubsAt.1 (List.mem_toFinset.1 ha)
        obtain ⟨hb1, hb2⟩ := mem_stubsAt.1 (List.mem_toFinset.1 hb)
        exact hR.qStar_inj hwf ha1 hb1 (ha2.trans hb2.symm) e)
    have hc2 : St.card = (outN w T fr.P.r c u).card := by
      rw [List.toFinset_card_of_nodup (stubsAt_nodup _ _), hR.length_stubsAt hwf hu,
        hR.card_outN hu]
    have hc3 : Kx.card ≤ (outN w T fr.P.r c u).card := Finset.card_image_le
    omega
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have : keyOf B E x ∈ Kx := Finset.mem_image_of_mem _ hx
  rw [← heq] at this
  obtain ⟨s, hs, e⟩ := Finset.mem_image.1 this
  obtain ⟨hs1, hs2⟩ := mem_stubsAt.1 (List.mem_toFinset.1 hs)
  exact ⟨s, hs1, hs2, e⟩

/-- **The order at a two-stub core vertex.** -/
theorem qStar_ord (hwf : frameWF fr = true) {s : ℕ} (hs : s < fr.P.m) (h0 : 0 < s)
    (hsc : fr.P.sc (s - 1) = fr.P.sc s) :
    lexLt (qStar fr.P w T c B E (s - 1)) (qStar fr.P w T c B E s) = true := by
  have hs1 : s - 1 < fr.P.m := by omega
  have hm : s ∈ stubsAt fr.P (fr.P.sc s) := mem_stubsAt.2 ⟨hs, rfl⟩
  have hm1 : s - 1 ∈ stubsAt fr.P (fr.P.sc s) := mem_stubsAt.2 ⟨hs1, hsc⟩
  have hi := List.idxOf_lt_length hm
  have hi1 := List.idxOf_lt_length hm1
  -- the index of `s - 1` is smaller
  have hlt : (stubsAt fr.P (fr.P.sc s)).idxOf (s - 1) < (stubsAt fr.P (fr.P.sc s)).idxOf s := by
    rcases Nat.lt_or_ge ((stubsAt fr.P (fr.P.sc s)).idxOf (s - 1))
        ((stubsAt fr.P (fr.P.sc s)).idxOf s) with h | h
    · exact h
    · exfalso
      rcases Nat.eq_or_lt_of_le h with h | h
      · have := congrArg (fun j => (stubsAt fr.P (fr.P.sc s)).getD j 0) h
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
          List.getElem?_eq_getElem hi1, Option.getD_some, List.getElem_idxOf] at this
        omega
      · have := (stubsAt_sorted fr.P (fr.P.sc s)).rel_get_of_lt
          (a := ⟨_, hi⟩) (b := ⟨_, hi1⟩) h
        simp only [List.get_eq_getElem, List.getElem_idxOf] at this
        omega
  have hlen := hR.length_stubsAt_eq hwf (hR.sc_lt hwf hs)
  have hk : (stubsAt fr.P (fr.P.sc s)).idxOf s < (sKeys w T fr.P.r c B E (fr.P.sc s)).length := by
    omega
  have hk1 : (stubsAt fr.P (fr.P.sc s)).idxOf (s - 1) <
      (sKeys w T fr.P.r c B E (fr.P.sc s)).length := by omega
  have hsorted : (sKeys w T fr.P.r c B E (fr.P.sc s)).Sorted (· < ·) := Finset.sort_sorted_lt _
  have hsort := hsorted.rel_get_of_lt (a := ⟨_, hk1⟩) (b := ⟨_, hk⟩) hlt
  simp only [List.get_eq_getElem] at hsort
  obtain ⟨x, hx, ex⟩ := hR.qStar_spec hwf hs1
  obtain ⟨y, hy, ey⟩ := hR.qStar_spec hwf hs
  rw [hsc] at hx
  obtain ⟨hxT, hxc⟩ := hR.outN_sub hx
  obtain ⟨hyT, hyc⟩ := hR.outN_sub hy
  obtain ⟨hx1, hx2, -⟩ := hR.keyOf_spec hxT hxc
  obtain ⟨hy1, hy2, -⟩ := hR.keyOf_spec hyT hyc
  have := hR.small _ hx1
  have := hR.small _ hy1
  -- the two keys as numbers
  have kx : (sKeys w T fr.P.r c B E (fr.P.sc s))[(stubsAt fr.P (fr.P.sc s)).idxOf (s - 1)] =
      keyN (keyOf B E x) := by
    have h := ex
    unfold qStar at h
    rw [hsc, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1, Option.getD_some] at h
    have hmx : keyN (keyOf B E x) ∈ sKeys w T fr.P.r c B E (fr.P.sc s) := by
      rw [sKeys, Finset.mem_sort]; exact Finset.mem_image_of_mem _ hx
    exact hR.decN_inj_sKeys (List.getElem_mem hk1) hmx (by rw [h, decN_keyN (by omega)])
  have ky : (sKeys w T fr.P.r c B E (fr.P.sc s))[(stubsAt fr.P (fr.P.sc s)).idxOf s] =
      keyN (keyOf B E y) := by
    have h := ey
    unfold qStar at h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at h
    have hmy : keyN (keyOf B E y) ∈ sKeys w T fr.P.r c B E (fr.P.sc s) := by
      rw [sKeys, Finset.mem_sort]; exact Finset.mem_image_of_mem _ hy
    exact hR.decN_inj_sKeys (List.getElem_mem hk) hmy (by rw [h, decN_keyN (by omega)])
  rw [kx, ky] at hsort
  rw [ex, ey]
  unfold keyN at hsort
  unfold lexLt
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
  omega

/-! ### Degrees of member vertices -/

/-- The neighbours of a member vertex: inside its copy, or in the core. -/
theorem nbrs_E {b i : ℕ} (hb : b < B.length) (hi : i < (B.getD b default).n) :
    (nbrs w T (E b i)).filter (· ∉ coreImg fr.P.r c) =
      ((Finset.range (B.getD b default).n).filter fun i' => (B.getD b default).adjB i i' = true).image (E b) := by
  ext y
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range, mem_nbrs]
  constructor
  · rintro ⟨⟨hyne, hyT, hw⟩, hyc⟩
    rcases hR.cover y hyT with ⟨u, hu, rfl⟩ | ⟨b', hb', i', hi', rfl⟩
    · exact absurd (mem_coreImg.2 ⟨u, hu, rfl⟩) hyc
    · by_cases hbb : b = b'
      · subst hbb
        have hii : i ≠ i' := fun e => hyne (by rw [e])
        exact ⟨i', ⟨hi', (hR.E_adj b hb i hi i' hi' hii).1 hw⟩, rfl⟩
      · exact absurd (hR.E_no b hb i hi b' hb' i' hi' hbb) hw
  · rintro ⟨i', ⟨hi', ha⟩, rfl⟩
    have hii : i ≠ i' := fun e => by rw [e, Mem.adjB_self] at ha; exact Bool.false_ne_true ha
    refine ⟨⟨fun e => hii (hR.E_inj b hb i' hi' b hb i hi e).2.symm, hR.E_mem b hb i' hi',
      (hR.E_adj b hb i hi i' hi' hii).2 ha⟩, fun h => ?_⟩
    obtain ⟨u, hu, e⟩ := mem_coreImg.1 h
    exact hR.E_ne b hb i' hi' u hu e.symm

/-- A member vertex has `3 − deg` core neighbours. -/
theorem card_core_E {b i : ℕ} (hb : b < B.length) (hi : i < (B.getD b default).n) :
    ((nbrs w T (E b i)).filter (· ∈ coreImg fr.P.r c)).card = 3 - (B.getD b default).deg i := by
  have h3 := hR.cub _ (hR.E_mem b hb i hi)
  have hsplit := Finset.filter_card_add_filter_neg_card_eq_card
    (s := nbrs w T (E b i)) (fun y => y ∈ coreImg fr.P.r c)
  rw [hR.nbrs_E hb hi, Finset.card_image_of_injOn (fun a ha a' ha' e => (hR.E_inj b hb a
    (Finset.mem_range.1 (Finset.mem_filter.1 ha).1) b hb a' (Finset.mem_range.1 (Finset.mem_filter.1 ha').1) e).2),
    card_filter_eq_length] at hsplit
  unfold Mem.deg
  omega

/-- **Capacities**: a member vertex receives at most `3 − deg` stubs. -/
theorem qStar_cap (hwf : frameWF fr = true) {b i : ℕ} (hb : b < B.length)
    (hi : i < (B.getD b default).n) :
    (pre (qStar fr.P w T c B E) fr.P.m).count (b, i) ≤ 3 - (B.getD b default).deg i := by
  rw [count_pre, ← hR.card_core_E hb hi]
  refine Finset.card_le_card_of_injOn (fun s => c (fr.P.sc s)) (fun s hs => ?_) (fun s hs s' hs' e => ?_)
  · obtain ⟨hs1, hs2⟩ := Finset.mem_filter.1 hs
    have hsm := Finset.mem_range.1 hs1
    have hE := hR.qStar_E hwf hsm
    rw [hs2] at hE
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hE
    refine Finset.mem_filter.2 ⟨?_, mem_coreImg.2 ⟨_, hR.sc_lt hwf hsm, rfl⟩⟩
    obtain ⟨hne, -, hw⟩ := mem_nbrs.1 h1
    exact mem_nbrs.2 ⟨fun e => hne e.symm, hR.c_mem _ (hR.sc_lt hwf hsm), by rw [Sym2.eq_swap]; exact hw⟩
  · obtain ⟨hs1, hs2⟩ := Finset.mem_filter.1 hs
    obtain ⟨hs1', hs2'⟩ := Finset.mem_filter.1 hs'
    have hsm := Finset.mem_range.1 hs1
    have hsm' := Finset.mem_range.1 hs1'
    have hsc := hR.c_inj _ (hR.sc_lt hwf hsm) _ (hR.sc_lt hwf hsm') e
    exact hR.qStar_inj hwf hsm hsm' hsc (hs2.trans hs2'.symm)

/-! ### The isomorphism -/

/-- **The glued graph of the canonical placement is isomorphic to the real frame.** -/
theorem iso (hwf : frameWF fr = true) :
    IsoOn (gmap c E) (gW fr.P B fr.P.m (qStar fr.P w T c B E)) (gVS fr.P B) w T where
  inj x hx y hy e := by
    rcases mem_gVS.1 hx with ⟨u, hu, rfl⟩ | ⟨b, hb, i, hi, rfl⟩ <;>
      rcases mem_gVS.1 hy with ⟨u', hu', rfl⟩ | ⟨b', hb', i', hi', rfl⟩ <;> simp only [gmap] at e
    · rw [hR.c_inj u hu u' hu' e]
    · exact absurd e.symm (hR.E_ne b' hb' i' hi' u hu)
    · exact absurd e (hR.E_ne b hb i hi u' hu')
    · obtain ⟨rfl, rfl⟩ := hR.E_inj b hb i hi b' hb' i' hi' e
      rfl
  image := by
    ext x
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rcases mem_gVS.1 hy with ⟨u, hu, rfl⟩ | ⟨b, hb, i, hi, rfl⟩
      · exact hR.c_mem u hu
      · exact hR.E_mem b hb i hi
    · intro hx
      rcases hR.cover x hx with ⟨u, hu, rfl⟩ | ⟨b, hb, i, hi, rfl⟩
      · exact ⟨_, inl_mem_gVS hu, rfl⟩
      · exact ⟨_, inr_mem_gVS hb hi, rfl⟩
  adj x hx y hy hxy := by
    rw [gW_ne_zero]
    have side : ∀ {u b i : ℕ}, u < fr.P.r → b < B.length → i < (B.getD b default).n →
        (gAdj fr.P B fr.P.m (qStar fr.P w T c B E) (.inl u) (.inr (b, i)) = true ↔
          w s(c u, E b i) ≠ 0) := by
      intro u b i hu hb hi
      rw [gAdj_inl_inr]
      constructor
      · rintro ⟨s, hs, hsc, hq⟩
        have hE := hR.qStar_E hwf hs
        rw [hq, hsc] at hE
        exact (mem_nbrs.1 (Finset.mem_filter.1 hE).1).2.2
      · intro hw
        have hx : E b i ∈ outN w T fr.P.r c u := by
          refine Finset.mem_filter.2 ⟨mem_nbrs.2 ⟨fun e => hR.E_ne b hb i hi u hu e,
            hR.E_mem b hb i hi, hw⟩, fun h => ?_⟩
          obtain ⟨u', hu', e⟩ := mem_coreImg.1 h
          exact hR.E_ne b hb i hi u' hu' e.symm
        obtain ⟨s, hs, hsc, hq⟩ := hR.qStar_surj hwf hu hx
        exact ⟨s, hs, hsc, by rw [hq, hR.keyOf_E hb hi]⟩
    rcases mem_gVS.1 hx with ⟨u, hu, rfl⟩ | ⟨b, hb, i, hi, rfl⟩ <;>
      rcases mem_gVS.1 hy with ⟨u', hu', rfl⟩ | ⟨b', hb', i', hi', rfl⟩
    · have hne : u ≠ u' := fun e => hxy (by rw [e])
      exact (hR.c_adj u hu u' hu' hne).symm
    · exact (side hu hb' hi').trans Iff.rfl
    · rw [gAdj_comm, side hu' hb hi, Sym2.eq_swap]
      rfl
    · simp only [gmap]
      rw [gAdj_inr_inr]
      by_cases hbb : b = b'
      · subst hbb
        have hii : i ≠ i' := fun e => hxy (by rw [e])
        simp only [true_and]
        exact (hR.E_adj b hb i hi i' hi' hii).symm
      · simp only [hbb, false_and, false_iff, not_not]
        exact hR.E_no b hb i hi b' hb' i' hi' hbb

/-- **The canonical placement is admissible** for the check of the combination `ks`. -/
theorem adm (hwf : frameWF fr = true) {MS : List Mem} {ks : List ℕ}
    (hks : ∀ k ∈ ks, k < MS.length) (hB : B = BOf MS ks) (hg : GirthGe fr.g w T) :
    Adm (ctxOf MS fr ks) (qStar fr.P w T c B E) := by
  have hval := hR.qStar_valid hwf
  have hMB : ∀ b < B.length, ((ks.map fun k => (MS.map compile).getD k default).getD b default) =
      compile (B.getD b default) := by
    intro b hb
    have hb' : b < ks.length := by rw [hB, BOf, List.length_map] at hb; exact hb
    have hkb : ks.getD b 0 < MS.length := hks _ (by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb']; exact List.getElem_mem hb')
    rw [getD_map_of_lt _ hb' 0, getD_map_compile hkb, hB, BOf, getD_map_of_lt _ hb' 0]
  refine ⟨fun s hs => ?_, fun s hs => ?_, fun s hs h0 hsc => hR.qStar_ord hwf hs h0 hsc, ?_⟩
  · -- a free member vertex
    obtain ⟨hb, hi⟩ := hval s hs
    have hE := hR.qStar_E hwf hs
    have hcore : 1 ≤ ((nbrs w T (E (qStar fr.P w T c B E s).1 (qStar fr.P w T c B E s).2)).filter
        (· ∈ coreImg fr.P.r c)).card := by
      apply Finset.card_pos.2
      refine ⟨c (fr.P.sc s), Finset.mem_filter.2 ⟨?_, mem_coreImg.2 ⟨_, hR.sc_lt hwf hs, rfl⟩⟩⟩
      obtain ⟨hne, -, hw⟩ := mem_nbrs.1 (Finset.mem_filter.1 hE).1
      exact mem_nbrs.2 ⟨fun e => hne e.symm, hR.c_mem _ (hR.sc_lt hwf hs),
        by rw [Sym2.eq_swap]; exact hw⟩
    rw [hR.card_core_E hb hi] at hcore
    simp only [ctxOf, mkCtx, List.mem_flatMap, List.mem_range, List.mem_map]
    refine ⟨(qStar fr.P w T c B E s).1, by rw [List.length_map]; subst hB; simpa using hb,
      (qStar fr.P w T c B E s).2, ?_, rfl⟩
    rw [hMB _ hb, compile_fr]
    simp only [Mem.free, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨hi, by omega⟩
  · -- capacities
    obtain ⟨hb, hi⟩ := hval s hs
    simp only [ctxOf, mkCtx]
    rw [hMB _ hb, compile_dA _ hi]
    exact hR.qStar_cap hwf hb hi
  · -- girth
    subst hB
    exact (hR.iso hwf).girthGe_iff.1 hg

end RealGlue

end XS

end Eppstein
