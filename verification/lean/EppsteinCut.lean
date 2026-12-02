import EppsteinDigon

/-!
# Structure of Hamilton cycles: cuts, closed sets, pinned counts (Milestone 2)

For a Hamilton cycle `C` of `(w, S)` and a vertex set `K ⊆ S`:

* **Handshake** (`sum_card_edgesAt`): `∑_{v ∈ K} #(C-pairs at v) = ∑_{p ∈ C} #(p ∩ K)`.
* **Cut parity** (`IsHC.even_cross`): `C` crosses `K` an even number of times.
* **Connectivity** (`IsHC.mem_of_closed`, `IsHC.cross_nonempty`): a nonempty `C`-closed set is all
  of `S`, so `C` crosses every nonempty proper `K` at least once, hence at least twice.
* **`C` minus one pair is still connected** (`IsHC.rtg_erase`).
* **Bridges** (`hcSet_eq_empty_of_cross_le_one`): if at most one edge of `(w, S)` leaves a nonempty
  proper `K`, there is no Hamilton cycle (`proof.md` Part B, Step 0).
* **Local degrees** (`IsHC.two_of_three`): a vertex with three neighbours uses exactly two of its
  three edges.

**Pinned counts.** `hcE w S E = ∑_{C ⊇ E} ∏_{p ∈ C \ E} w p` counts the Hamilton cycles through
fixed copies of all pairs of `E`; `hcW w S e = hcE w S {e}` and `hcTot w S = hcE w S ∅`. Two general
identities:

* **adding a parallel copy** (`hcE_addEdge`): `hcE (w + xy) S E = hcE w S E + hcE (w + xy) S (E + xy)`;
* **pattern decomposition** (`hcE_split`): `∏_{C \ E} w = ∏_{P \ E} w · ∏_{C \ (P ∪ E)} w`, so the
  cycles through `E` that contain a fixed `P` contribute `∏_{P \ E} w · hcE w S (P ∪ E)`.
-/

set_option linter.unusedSectionVars false

namespace Eppstein

open Finset

variable {V : Type*} [DecidableEq V]

/-! ### Pairs at a vertex -/

/-- The pairs of `C` that contain `v`. -/
def edgesAt (C : Finset (Sym2 V)) (v : V) : Finset (Sym2 V) := C.filter (v ∈ ·)

theorem mem_edgesAt {C : Finset (Sym2 V)} {v : V} {p : Sym2 V} :
    p ∈ edgesAt C v ↔ p ∈ C ∧ v ∈ p := mem_filter

theorem edgesAt_union (C D : Finset (Sym2 V)) (v : V) :
    edgesAt (C ∪ D) v = edgesAt C v ∪ edgesAt D v := filter_union _ _ _

theorem edgesAt_mono {C D : Finset (Sym2 V)} (h : C ⊆ D) (v : V) : edgesAt C v ⊆ edgesAt D v :=
  filter_subset_filter _ h

theorem edgesAt_disjoint {C D : Finset (Sym2 V)} (h : Disjoint C D) (v : V) :
    Disjoint (edgesAt C v) (edgesAt D v) :=
  disjoint_filter_filter h

theorem edgesAt_insert_of_mem {C : Finset (Sym2 V)} {p : Sym2 V} {v : V} (hv : v ∈ p) :
    edgesAt (insert p C) v = insert p (edgesAt C v) := by
  ext q
  simp only [mem_edgesAt, mem_insert]
  constructor
  · rintro ⟨rfl | h, h'⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨h, h'⟩
  · rintro (rfl | ⟨h, h'⟩)
    · exact ⟨Or.inl rfl, hv⟩
    · exact ⟨Or.inr h, h'⟩

theorem edgesAt_insert_of_not_mem {C : Finset (Sym2 V)} {p : Sym2 V} {v : V} (hv : v ∉ p) :
    edgesAt (insert p C) v = edgesAt C v := by
  ext q
  simp only [mem_edgesAt, mem_insert]
  constructor
  · rintro ⟨rfl | h, h'⟩
    · exact absurd h' hv
    · exact ⟨h, h'⟩
  · rintro ⟨h, h'⟩
    exact ⟨Or.inr h, h'⟩

/-- The neighbour count `#{t ∈ S : s(v, t) ∈ C}` is the number of pairs of `C` at `v`, when every
pair of `C` lies inside `S`. -/
theorem card_cnbr_eq {C : Finset (Sym2 V)} {S : Finset V} (hC : ∀ p ∈ C, ∀ z ∈ p, z ∈ S)
    (v : V) : (cnbr C S v).card = (edgesAt C v).card := by
  refine card_bij (fun t _ => s(v, t)) ?_ ?_ ?_
  · intro t ht
    exact mem_edgesAt.2 ⟨(mem_filter.1 ht).2, Sym2.mem_mk_left v t⟩
  · intro t₁ _ t₂ _ h
    exact Sym2.congr_right.1 h
  · intro p hp
    obtain ⟨hpC, hvp⟩ := mem_edgesAt.1 hp
    refine ⟨Sym2.Mem.other hvp, ?_, Sym2.other_spec hvp⟩
    refine mem_filter.2 ⟨hC p hpC _ (Sym2.other_mem hvp), ?_⟩
    rw [Sym2.other_spec hvp]
    exact hpC

theorem edges_inside {w : Sym2 V → ℕ} {S : Finset V} {p : Sym2 V} (hp : p ∈ edges w S) :
    ∀ z ∈ p, z ∈ S := fun _ hz => Finset.mem_sym2_iff.1 (mem_edges.1 hp).1 _ hz

theorem edges_nodiag {w : Sym2 V → ℕ} {S : Finset V} {p : Sym2 V} (hp : p ∈ edges w S) :
    ¬ p.IsDiag := (mem_edges.1 hp).2.2

/-! ### Accessors for `IsHC` -/

variable {w : Sym2 V → ℕ} {S : Finset V} {C : Finset (Sym2 V)}

theorem IsHC.subset (h : IsHC w S C) : C ⊆ edges w S := h.1

theorem IsHC.inside (h : IsHC w S C) {p : Sym2 V} (hp : p ∈ C) : ∀ z ∈ p, z ∈ S :=
  edges_inside (h.1 hp)

theorem IsHC.nodiag (h : IsHC w S C) {p : Sym2 V} (hp : p ∈ C) : ¬ p.IsDiag :=
  edges_nodiag (h.1 hp)

theorem IsHC.conn (h : IsHC w S C) {a b : V} (ha : a ∈ S) (hb : b ∈ S) :
    Relation.ReflTransGen (fun x y => s(x, y) ∈ C) a b := h.2.2.2 a ha b hb

/-- Every vertex of a Hamilton cycle lies on exactly two of its pairs. -/
theorem IsHC.card_edgesAt (h : IsHC w S C) {v : V} (hv : v ∈ S) : (edgesAt C v).card = 2 := by
  rw [← card_cnbr_eq (fun p hp => h.inside hp)]
  exact h.2.2.1 v hv

/-- A vertex outside `S` lies on no pair of a Hamilton cycle. -/
theorem IsHC.edgesAt_eq_empty (h : IsHC w S C) {v : V} (hv : v ∉ S) : edgesAt C v = ∅ := by
  ext p
  simp only [mem_edgesAt, Finset.not_mem_empty, iff_false, not_and]
  exact fun hp hvp => hv (h.inside hp v hvp)

/-- Monotonicity in the edge set. -/
theorem IsHC.mono {w' : Sym2 V → ℕ} (h : IsHC w S C) (hw : ∀ p ∈ C, w' p ≠ 0) :
    IsHC w' S C := by
  refine ⟨fun p hp => ?_, h.2⟩
  have := mem_edges.1 (h.1 hp)
  exact mem_edges.2 ⟨this.1, hw p hp, this.2.2⟩

/-! ### Handshake and cut parity -/

/-- The pairs of `C` with exactly one end in `K`. -/
def cross (K : Finset V) (C : Finset (Sym2 V)) : Finset (Sym2 V) :=
  C.filter fun p => (K.filter (· ∈ p)).card = 1

theorem mem_cross {K : Finset V} {C : Finset (Sym2 V)} {p : Sym2 V} :
    p ∈ cross K C ↔ p ∈ C ∧ (K.filter (· ∈ p)).card = 1 := mem_filter

theorem cross_mono {K : Finset V} {C D : Finset (Sym2 V)} (h : C ⊆ D) : cross K C ⊆ cross K D :=
  filter_subset_filter _ h

theorem card_filter_mem_le_two (K : Finset V) (p : Sym2 V) : (K.filter (· ∈ p)).card ≤ 2 := by
  induction p using Sym2.ind with
  | h a b =>
    calc (K.filter (· ∈ s(a, b))).card ≤ ({a, b} : Finset V).card := by
          apply card_le_card
          intro z hz
          rw [mem_filter, Sym2.mem_iff] at hz
          rcases hz.2 with rfl | rfl <;> simp
      _ ≤ 2 := card_le_two

theorem card_filter_mk (K : Finset V) {a b : V} (hab : a ≠ b) :
    (K.filter (· ∈ s(a, b))).card = (if a ∈ K then 1 else 0) + (if b ∈ K then 1 else 0) := by
  have : K.filter (· ∈ s(a, b)) = (K.filter (· = a)) ∪ (K.filter (· = b)) := by
    ext z; simp [Sym2.mem_iff, and_or_left]
  rw [this, card_union_of_disjoint]
  · congr 1
    · by_cases ha : a ∈ K
      · rw [if_pos ha, card_eq_one]; exact ⟨a, by ext z; simp only [mem_filter, mem_singleton]; constructor <;> rintro h <;> simp_all⟩
      · rw [if_neg ha, card_eq_zero, filter_eq_empty_iff]; rintro z hz rfl; exact ha hz
    · by_cases hb : b ∈ K
      · rw [if_pos hb, card_eq_one]; exact ⟨b, by ext z; simp only [mem_filter, mem_singleton]; constructor <;> rintro h <;> simp_all⟩
      · rw [if_neg hb, card_eq_zero, filter_eq_empty_iff]; rintro z hz rfl; exact hb hz
  · rw [disjoint_filter]
    rintro z - rfl rfl
    exact hab rfl

/-- A crossing pair `s(a, b)` (with `a ≠ b`) has exactly one end in `K`. -/
theorem cross_mk_iff (K : Finset V) {a b : V} (hab : a ≠ b) :
    (K.filter (· ∈ s(a, b))).card = 1 ↔ (a ∈ K ∧ b ∉ K) ∨ (a ∉ K ∧ b ∈ K) := by
  rw [card_filter_mk K hab]
  by_cases ha : a ∈ K <;> by_cases hb : b ∈ K <;> simp [ha, hb]

/-- **Handshake**: `∑_{v ∈ K} #(pairs of C at v) = ∑_{p ∈ C} #(p ∩ K)`. -/
theorem sum_card_edgesAt (K : Finset V) (C : Finset (Sym2 V)) :
    ∑ v ∈ K, (edgesAt C v).card = ∑ p ∈ C, (K.filter (· ∈ p)).card := by
  simp only [edgesAt, card_eq_sum_ones, sum_filter]
  exact sum_comm

/-- **Cut parity.** If every vertex of `K` lies on exactly two pairs of `C`, then `C` crosses `K`
an even number of times. -/
theorem even_cross_of_deg (K : Finset V) (C : Finset (Sym2 V))
    (hdeg : ∀ v ∈ K, (edgesAt C v).card = 2) : Even (cross K C).card := by
  have h1 : ∑ v ∈ K, (edgesAt C v).card = 2 * K.card := by
    rw [sum_congr rfl hdeg, sum_const, smul_eq_mul, mul_comm]
  have h2 : ∀ p ∈ C, (K.filter (· ∈ p)).card =
      (if (K.filter (· ∈ p)).card = 1 then 1 else 0) +
        2 * (if (K.filter (· ∈ p)).card = 2 then 1 else 0) := by
    intro p _
    have := card_filter_mem_le_two K p
    interval_cases (K.filter (· ∈ p)).card <;> simp
  rw [sum_card_edgesAt, sum_congr rfl h2, sum_add_distrib, ← mul_sum, ← sum_filter,
    ← card_eq_sum_ones] at h1
  refine ⟨K.card - ∑ p ∈ C, if (K.filter (· ∈ p)).card = 2 then 1 else 0, ?_⟩
  change (C.filter fun p => (K.filter (· ∈ p)).card = 1).card = _
  omega

theorem IsHC.even_cross (h : IsHC w S C) {K : Finset V} (hK : K ⊆ S) : Even (cross K C).card :=
  even_cross_of_deg K C fun _ hv => h.card_edgesAt (hK hv)

/-! ### Closed sets and connectivity -/

/-- **A `C`-closed set containing a vertex of `S` contains all of `S`.** -/
theorem IsHC.mem_of_closed (h : IsHC w S C) {K : V → Prop}
    (hcl : ∀ v t, K v → s(v, t) ∈ C → K t) {a b : V} (ha : a ∈ S) (hKa : K a) (hb : b ∈ S) :
    K b := by
  have hr := h.conn ha hb
  clear hb
  induction hr with
  | refl => exact hKa
  | tail _ hcd ih => exact hcl _ _ ih hcd

/-- A Hamilton cycle crosses every nonempty proper subset of `S`. -/
theorem IsHC.cross_nonempty (h : IsHC w S C) {K : Finset V} (hK : K ⊆ S) {a b : V} (ha : a ∈ K)
    (hb : b ∈ S) (hbK : b ∉ K) : (cross K C).Nonempty := by
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  apply hbK
  refine h.mem_of_closed (K := (· ∈ K)) (fun v t hv ht => ?_) (hK ha) ha hb
  by_contra htK
  have hvt : v ≠ t := by rintro rfl; exact htK hv
  have : s(v, t) ∈ cross K C := mem_cross.2 ⟨ht, (cross_mk_iff K hvt).2 (Or.inl ⟨hv, htK⟩)⟩
  rw [hne] at this
  exact Finset.not_mem_empty _ this

/-- A Hamilton cycle crosses every nonempty proper subset of `S` at least twice. -/
theorem IsHC.two_le_cross (h : IsHC w S C) {K : Finset V} (hK : K ⊆ S) {a b : V} (ha : a ∈ K)
    (hb : b ∈ S) (hbK : b ∉ K) : 2 ≤ (cross K C).card := by
  have h1 := (h.cross_nonempty hK ha hb hbK).card_pos
  obtain ⟨k, hk⟩ := h.even_cross hK
  omega

/-- **Step 0 (bridges and disconnected graphs).** If at most one edge of `(w, S)` leaves a nonempty
proper subset `K` of `S`, then `(w, S)` has no Hamilton cycle. -/
theorem hcSet_eq_empty_of_cross_le_one {K : Finset V} (hK : K ⊆ S) {a b : V} (ha : a ∈ K)
    (hb : b ∈ S) (hbK : b ∉ K) (hcut : (cross K (edges w S)).card ≤ 1) : hcSet w S = ∅ := by
  ext C
  simp only [Finset.not_mem_empty, iff_false]
  intro hC
  have h := mem_hcSet.1 hC
  have := h.two_le_cross hK ha hb hbK
  have := card_le_card (cross_mono (K := K) h.subset)
  omega

theorem hcW_eq_zero_of_cross_le_one {K : Finset V} (hK : K ⊆ S) {a b : V} (ha : a ∈ K)
    (hb : b ∈ S) (hbK : b ∉ K) (hcut : (cross K (edges w S)).card ≤ 1) (e : Sym2 V) :
    hcW w S e = 0 := by
  rw [hcW, hcSet_eq_empty_of_cross_le_one hK ha hb hbK hcut]
  rfl

theorem hcTot_eq_zero_of_cross_le_one {K : Finset V} (hK : K ⊆ S) {a b : V} (ha : a ∈ K)
    (hb : b ∈ S) (hbK : b ∉ K) (hcut : (cross K (edges w S)).card ≤ 1) : hcTot w S = 0 := by
  rw [hcTot, hcSet_eq_empty_of_cross_le_one hK ha hb hbK hcut]
  rfl

/-- If the only edges of `(w, S)` leaving `K` are `f₁` and `f₂`, every Hamilton cycle uses both. -/
theorem IsHC.mem_of_cross_two (h : IsHC w S C) {K : Finset V} (hK : K ⊆ S) {a b : V} (ha : a ∈ K)
    (hb : b ∈ S) (hbK : b ∉ K) {f₁ f₂ : Sym2 V} (hcut : cross K (edges w S) ⊆ {f₁, f₂}) :
    f₁ ∈ C ∧ f₂ ∈ C := by
  have h2 := h.two_le_cross hK ha hb hbK
  have hsub : cross K C ⊆ {f₁, f₂} := (cross_mono h.subset).trans hcut
  have heq : cross K C = {f₁, f₂} :=
    eq_of_subset_of_card_le hsub (le_trans card_le_two h2)
  have h1 : f₁ ∈ cross K C := by rw [heq]; exact mem_insert_self _ _
  have h2 : f₂ ∈ cross K C := by rw [heq]; exact mem_insert_of_mem (mem_singleton_self _)
  exact ⟨(mem_cross.1 h1).1, (mem_cross.1 h2).1⟩

/-! ### A Hamilton cycle minus one pair is connected -/

/-- **`C - f` is connected.** Removing one pair `s(p, q)` from a Hamilton cycle leaves every two
vertices of `S` joined (by the Hamilton path from `p` to `q`). -/
theorem IsHC.rtg_erase (h : IsHC w S C) {p q : V} (hf : s(p, q) ∈ C) {a b : V} (ha : a ∈ S)
    (hb : b ∈ S) : Relation.ReflTransGen (fun x y => s(x, y) ∈ C.erase s(p, q)) a b := by
  classical
  set r : V → V → Prop := fun x y => s(x, y) ∈ C.erase s(p, q) with hr
  have hpS : p ∈ S := h.inside hf p (Sym2.mem_mk_left p q)
  have hqS : q ∈ S := h.inside hf q (Sym2.mem_mk_right p q)
  have hpq : p ≠ q := fun e => h.nodiag hf (by rw [e]; exact Sym2.mk_isDiag_iff.2 rfl)
  have hsymm : ∀ x y, r x y → r y x := fun x y hxy => by
    show s(y, x) ∈ C.erase s(p, q)
    rw [show s(y, x) = s(x, y) from Sym2.eq_swap]
    exact hxy
  by_cases hreach : Relation.ReflTransGen r p q
  · refine rtg_lift hreach hsymm ((h.conn ha hb).mono fun x y hxy => ?_)
    by_cases e : s(x, y) = s(p, q)
    · rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inl (mem_erase.2 ⟨e, hxy⟩)
  · exfalso
    set K := S.filter fun z => Relation.ReflTransGen r p z with hK
    have hKS : K ⊆ S := filter_subset _ _
    have hpK : p ∈ K := mem_filter.2 ⟨hpS, Relation.ReflTransGen.refl⟩
    have hqK : q ∉ K := fun hq => hreach (mem_filter.1 hq).2
    -- the only pair of `C` crossing `K` is `s(p, q)`
    have hcr : cross K C = {s(p, q)} := by
      ext g
      simp only [mem_cross, mem_singleton]
      constructor
      · rintro ⟨hgC, hg1⟩
        induction g using Sym2.ind with
        | h c d =>
          by_contra hne
          have hcd : c ≠ d := fun e => h.nodiag hgC (by rw [e]; exact Sym2.mk_isDiag_iff.2 rfl)
          have hcdC : r c d := mem_erase.2 ⟨hne, hgC⟩
          have hdcC : r d c := hsymm c d hcdC
          have hcS := h.inside hgC c (Sym2.mem_mk_left c d)
          have hdS := h.inside hgC d (Sym2.mem_mk_right c d)
          rcases (cross_mk_iff K hcd).1 hg1 with ⟨hc, hd⟩ | ⟨hc, hd⟩
          · exact hd (mem_filter.2 ⟨hdS, (mem_filter.1 hc).2.tail hcdC⟩)
          · exact hc (mem_filter.2 ⟨hcS, (mem_filter.1 hd).2.tail hdcC⟩)
      · rintro rfl
        exact ⟨hf, (cross_mk_iff K hpq).2 (Or.inl ⟨hpK, hqK⟩)⟩
    have := h.even_cross hKS
    rw [hcr, card_singleton] at this
    exact Nat.not_even_one this

/-! ### Local degrees -/

/-- Exactly two of three propositions hold. -/
def Two3 (p q r : Prop) : Prop := (p ∧ q ∧ ¬ r) ∨ (p ∧ ¬ q ∧ r) ∨ (¬ p ∧ q ∧ r)

/-- **A vertex with three neighbours uses exactly two of its three edges.** -/
theorem IsHC.two_of_three (h : IsHC w S C) {v p q r : V} (hv : v ∈ S)
    (hn : nbrs w S v = {p, q, r}) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    Two3 (s(v, p) ∈ C) (s(v, q) ∈ C) (s(v, r) ∈ C) := by
  have hsub : cnbr C S v ⊆ {p, q, r} := by
    intro t ht
    rw [← hn]
    exact h.mem_nbrs_of_mem (mem_filter.1 ht).2
  have hmem : ∀ t ∈ ({p, q, r} : Finset V), t ∈ cnbr C S v ↔ s(v, t) ∈ C := by
    intro t ht
    have : t ∈ nbrs w S v := by rw [hn]; exact ht
    rw [mem_filter]
    exact ⟨fun h => h.2, fun h' => ⟨(mem_nbrs.1 this).2.1, h'⟩⟩
  have hcnbr : cnbr C S v = ({p, q, r} : Finset V).filter fun t => s(v, t) ∈ C := by
    ext t
    constructor
    · intro ht
      have := hsub ht
      exact mem_filter.2 ⟨this, (hmem t this).1 ht⟩
    · intro ht
      obtain ⟨h1, h2⟩ := mem_filter.1 ht
      exact (hmem t h1).2 h2
  have hcard := h.2.2.1 v hv
  change (cnbr C S v).card = 2 at hcard
  rw [hcnbr] at hcard
  simp only [filter_insert, filter_singleton] at hcard
  unfold Two3
  by_cases h1 : s(v, p) ∈ C <;> by_cases h2 : s(v, q) ∈ C <;> by_cases h3 : s(v, r) ∈ C <;>
    simp_all [card_insert_of_not_mem, hpq, hpr, hqr]

/-! ### Pinned counts -/

/-- **`hcE w S E`**: the number of Hamilton cycles through fixed copies of all pairs of `E`
(the weights of the pairs of `E` are not counted). -/
noncomputable def hcE (w : Sym2 V → ℕ) (S : Finset V) (E : Finset (Sym2 V)) : ℕ :=
  ∑ C ∈ (hcSet w S).filter (E ⊆ ·), ∏ p ∈ C \ E, w p

theorem hcW_eq_hcE (w : Sym2 V → ℕ) (S : Finset V) (e : Sym2 V) : hcW w S e = hcE w S {e} := by
  rw [hcW, hcE]
  refine sum_congr (filter_congr fun C _ => singleton_subset_iff.symm) fun C _ => ?_
  rw [erase_eq]

theorem hcTot_eq_hcE (w : Sym2 V → ℕ) (S : Finset V) : hcTot w S = hcE w S ∅ := by
  rw [hcTot, hcE, filter_true_of_mem fun C _ => empty_subset C]
  simp only [sdiff_empty]

/-- If no Hamilton cycle contains `E`, then `hcE w S E = 0`. -/
theorem hcE_eq_zero {E : Finset (Sym2 V)} (h : ∀ C, IsHC w S C → ¬ E ⊆ C) : hcE w S E = 0 := by
  rw [hcE]
  refine sum_eq_zero fun C hC => ?_
  obtain ⟨h1, h2⟩ := mem_filter.1 hC
  exact absurd h2 (h C (mem_hcSet.1 h1))

/-- Three pairs at one vertex never lie on a Hamilton cycle. -/
theorem hcE_eq_zero_of_three {E : Finset (Sym2 V)} {v a b c : V} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (ha : s(v, a) ∈ E) (hb : s(v, b) ∈ E) (hc : s(v, c) ∈ E) : hcE w S E = 0 := by
  refine hcE_eq_zero fun C hC hE => ?_
  have hsub : ({s(v, a), s(v, b), s(v, c)} : Finset (Sym2 V)) ⊆ edgesAt C v := by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact mem_edgesAt.2 ⟨hE ha, Sym2.mem_mk_left _ _⟩
    · exact mem_edgesAt.2 ⟨hE hb, Sym2.mem_mk_left _ _⟩
    · exact mem_edgesAt.2 ⟨hE hc, Sym2.mem_mk_left _ _⟩
  have h3 : ({s(v, a), s(v, b), s(v, c)} : Finset (Sym2 V)).card = 3 := by
    rw [card_insert_of_not_mem, card_pair]
    · exact fun e => hbc (Sym2.congr_right.1 e)
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨fun e => hab (Sym2.congr_right.1 e), fun e => hac (Sym2.congr_right.1 e)⟩
  have := card_le_card hsub
  have hvS : v ∈ S := hC.inside (hE ha) v (Sym2.mem_mk_left _ _)
  rw [h3, hC.card_edgesAt hvS] at this
  omega

/-- **Weights split along a sub-pattern**: for `P ∪ E ⊆ C`,
`∏_{C \ E} w = ∏_{P \ E} w · ∏_{C \ (P ∪ E)} w`. -/
theorem prod_split {P E : Finset (Sym2 V)} (hP : P ⊆ C) :
    ∏ p ∈ C \ E, w p = (∏ p ∈ P \ E, w p) * ∏ p ∈ C \ (P ∪ E), w p := by
  rw [← prod_union]
  · congr 1
    ext p
    simp only [mem_sdiff, mem_union, not_or]
    constructor
    · rintro ⟨hpC, hpE⟩
      by_cases hpP : p ∈ P
      · exact Or.inl ⟨hpP, hpE⟩
      · exact Or.inr ⟨hpC, hpP, hpE⟩
    · rintro (⟨hpP, hpE⟩ | ⟨hpC, -, hpE⟩)
      · exact ⟨hP hpP, hpE⟩
      · exact ⟨hpC, hpE⟩
  · rw [disjoint_left]
    intro p h1 h2
    exact (mem_sdiff.1 h2).2 (mem_union_left _ (mem_sdiff.1 h1).1)

/-- **The cycles through `E` that contain `P`** contribute `∏_{P \ E} w · hcE w S (P ∪ E)`. -/
theorem sum_filter_sub_eq (P E : Finset (Sym2 V)) :
    ∑ C ∈ ((hcSet w S).filter (E ⊆ ·)).filter (P ⊆ ·), ∏ p ∈ C \ E, w p =
      (∏ p ∈ P \ E, w p) * hcE w S (P ∪ E) := by
  rw [hcE, mul_sum, filter_filter]
  refine sum_congr (filter_congr fun C _ => ?_) fun C hC => ?_
  · rw [union_subset_iff, and_comm]
  · exact prod_split (union_subset_iff.1 (mem_filter.1 hC).2).1

theorem sum_eq_filter3 {α M : Type*} [AddCommMonoid M] (s : Finset α) (f : α → M)
    (p q r : α → Prop) [DecidablePred p] [DecidablePred q] [DecidablePred r]
    (h : ∀ x ∈ s, (p x ∧ ¬ q x ∧ ¬ r x) ∨ (¬ p x ∧ q x ∧ ¬ r x) ∨ (¬ p x ∧ ¬ q x ∧ r x)) :
    ∑ x ∈ s, f x = ∑ x ∈ s.filter p, f x + ∑ x ∈ s.filter q, f x + ∑ x ∈ s.filter r, f x := by
  rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  rcases h x hx with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> simp [a, b, c]

theorem sum_eq_filter2 {α M : Type*} [AddCommMonoid M] (s : Finset α) (f : α → M)
    (p q : α → Prop) [DecidablePred p] [DecidablePred q]
    (h : ∀ x ∈ s, (p x ∧ ¬ q x) ∨ (¬ p x ∧ q x)) :
    ∑ x ∈ s, f x = ∑ x ∈ s.filter p, f x + ∑ x ∈ s.filter q, f x := by
  rw [sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  rcases h x hx with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [a, b]

/-- **Pattern decomposition into three patterns.** If every Hamilton cycle through `E` contains
exactly one of `P₁, P₂, P₃`, then `hcE w S E` is the sum of the three pattern counts. -/
theorem hcE_split3 (E P₁ P₂ P₃ : Finset (Sym2 V))
    (hex : ∀ C, IsHC w S C → E ⊆ C →
      (P₁ ⊆ C ∧ ¬ P₂ ⊆ C ∧ ¬ P₃ ⊆ C) ∨ (¬ P₁ ⊆ C ∧ P₂ ⊆ C ∧ ¬ P₃ ⊆ C) ∨
        (¬ P₁ ⊆ C ∧ ¬ P₂ ⊆ C ∧ P₃ ⊆ C)) :
    hcE w S E = (∏ p ∈ P₁ \ E, w p) * hcE w S (P₁ ∪ E) +
      (∏ p ∈ P₂ \ E, w p) * hcE w S (P₂ ∪ E) + (∏ p ∈ P₃ \ E, w p) * hcE w S (P₃ ∪ E) := by
  rw [← sum_filter_sub_eq, ← sum_filter_sub_eq, ← sum_filter_sub_eq, hcE]
  exact sum_eq_filter3 _ _ _ _ _ fun C hC =>
    hex C (mem_hcSet.1 (mem_filter.1 hC).1) (mem_filter.1 hC).2

/-- **Pattern decomposition into two patterns.** -/
theorem hcE_split2 (E P₁ P₂ : Finset (Sym2 V))
    (hex : ∀ C, IsHC w S C → E ⊆ C → (P₁ ⊆ C ∧ ¬ P₂ ⊆ C) ∨ (¬ P₁ ⊆ C ∧ P₂ ⊆ C)) :
    hcE w S E = (∏ p ∈ P₁ \ E, w p) * hcE w S (P₁ ∪ E) +
      (∏ p ∈ P₂ \ E, w p) * hcE w S (P₂ ∪ E) := by
  rw [← sum_filter_sub_eq, ← sum_filter_sub_eq, hcE]
  exact sum_eq_filter2 _ _ _ _ fun C hC =>
    hex C (mem_hcSet.1 (mem_filter.1 hC).1) (mem_filter.1 hC).2

/-- **One pattern.** If every Hamilton cycle through `E` contains `P`, then
`hcE w S E = ∏_{P \ E} w · hcE w S (P ∪ E)`. -/
theorem hcE_split1 (E P : Finset (Sym2 V)) (hex : ∀ C, IsHC w S C → E ⊆ C → P ⊆ C) :
    hcE w S E = (∏ p ∈ P \ E, w p) * hcE w S (P ∪ E) := by
  rw [← sum_filter_sub_eq, hcE]
  congr 1
  symm
  refine filter_true_of_mem fun C hC => ?_
  obtain ⟨h1, h2⟩ := mem_filter.1 hC
  exact hex C (mem_hcSet.1 h1) h2

/-! ### Adding a parallel copy of an edge -/

theorem addEdge_self (w : Sym2 V → ℕ) (x y : V) : addEdge w x y s(x, y) = w s(x, y) + 1 := by
  simp [addEdge]

theorem addEdge_ne {w : Sym2 V → ℕ} {x y : V} {p : Sym2 V} (hp : p ≠ s(x, y)) :
    addEdge w x y p = w p := by
  simp [addEdge, hp]

theorem addEdge_comm (w : Sym2 V → ℕ) (a b c d : V) :
    addEdge (addEdge w a b) c d = addEdge (addEdge w c d) a b := by
  funext p
  simp only [addEdge]
  split_ifs <;> omega

/-- **Adding a parallel copy of `xy`**: the cycles of `G + xy` through `E` are those of `G`, plus
those through the new copy. -/
theorem hcE_addEdge {E : Finset (Sym2 V)} {x y : V} (hxy : s(x, y) ∉ E) :
    hcE (addEdge w x y) S E = hcE w S E + hcE (addEdge w x y) S (insert s(x, y) E) := by
  classical
  set w' := addEdge w x y with hw'
  -- split the cycles of `G + xy` by whether they contain `xy`
  have hsplit : hcE w' S E =
      ∑ C ∈ (hcSet w' S).filter (E ⊆ ·), ∏ p ∈ C \ E, w p +
        hcE w' S (insert s(x, y) E) := by
    rw [hcE, hcE]
    rw [← sum_filter_add_sum_filter_not ((hcSet w' S).filter (E ⊆ ·)) (s(x, y) ∈ ·)]
    have hA : ∀ C ∈ ((hcSet w' S).filter (E ⊆ ·)).filter (s(x, y) ∈ ·),
        ∏ p ∈ C \ E, w' p = ∏ p ∈ C \ E, w p + ∏ p ∈ C \ insert s(x, y) E, w' p := by
      intro C hC
      have hxyC : s(x, y) ∈ C := (mem_filter.1 hC).2
      have hmem : s(x, y) ∈ C \ E := mem_sdiff.2 ⟨hxyC, hxy⟩
      have hrest : (C \ E).erase s(x, y) = C \ insert s(x, y) E := by
        ext p; simp only [mem_erase, mem_sdiff, mem_insert, not_or]; tauto
      rw [← mul_prod_erase _ _ hmem, ← mul_prod_erase _ _ hmem, hrest, hw', addEdge_self,
        add_mul, one_mul]
      congr 1
      congr 1
      refine prod_congr rfl fun p hp => addEdge_ne ?_
      rintro rfl
      exact (mem_sdiff.1 hp).2 (mem_insert_self _ _)
    have hB : ∀ C ∈ ((hcSet w' S).filter (E ⊆ ·)).filter (s(x, y) ∉ ·),
        ∏ p ∈ C \ E, w' p = ∏ p ∈ C \ E, w p := by
      intro C hC
      refine prod_congr rfl fun p hp => addEdge_ne ?_
      rintro rfl
      exact (mem_filter.1 hC).2 (mem_sdiff.1 hp).1
    rw [sum_congr rfl hA, sum_congr rfl hB, sum_add_distrib]
    have hfilt : ((hcSet w' S).filter (insert s(x, y) E ⊆ ·)) =
        ((hcSet w' S).filter (E ⊆ ·)).filter (s(x, y) ∈ ·) := by
      rw [filter_filter]
      exact filter_congr fun C _ => by rw [insert_subset_iff, and_comm]
    rw [hfilt]
    have := sum_filter_add_sum_filter_not ((hcSet w' S).filter (E ⊆ ·)) (s(x, y) ∈ ·)
      (fun C => ∏ p ∈ C \ E, w p)
    omega
  rw [hsplit]
  congr 1
  -- the cycles of `G + xy` that are not cycles of `G` have weight zero
  rw [hcE]
  symm
  apply sum_subset
  · intro C hC
    obtain ⟨h1, h2⟩ := mem_filter.1 hC
    refine mem_filter.2 ⟨mem_hcSet.2 ((mem_hcSet.1 h1).mono fun p hp => ?_), h2⟩
    have := (mem_edges.1 ((mem_hcSet.1 h1).subset hp)).2.1
    by_cases e : p = s(x, y)
    · rw [e, hw', addEdge_self]; omega
    · rw [hw', addEdge_ne e]; exact this
  · intro C hC hC'
    obtain ⟨h1, h2⟩ := mem_filter.1 hC
    have hnot : ¬ IsHC w S C := fun h => hC' (mem_filter.2 ⟨mem_hcSet.2 h, h2⟩)
    -- some pair of `C` has `w = 0`; it must be `xy`
    have : ∃ p ∈ C, w p = 0 := by
      by_contra hall
      push_neg at hall
      exact hnot ((mem_hcSet.1 h1).mono hall)
    obtain ⟨p, hpC, hp0⟩ := this
    have hpxy : p = s(x, y) := by
      by_contra e
      have := (mem_edges.1 ((mem_hcSet.1 h1).subset hpC)).2.1
      rw [hw', addEdge_ne e] at this
      exact this hp0
    subst hpxy
    exact prod_eq_zero (mem_sdiff.2 ⟨hpC, hxy⟩) hp0

end Eppstein
