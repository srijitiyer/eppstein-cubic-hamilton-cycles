import EppsteinExcessDefs
import EppsteinClosureSound

/-!
# The excess gluing checks: soundness (Milestone 8)

What `XS.excessCheck` (`EppsteinExcessDefs`) proves when it returns `true`.

* **The glued graph** of a frame, a list `B` of members and a placement `q` is `gW P B m q` on the
  vertex set `gVS P B` (Milestone 5's frame vertices `FV`).
* **The recursion** (`gRec_sound`): for every *admissible* placement (`Adm`: each stub on a member
  vertex with free capacity, capacities respected, the two stubs of a core vertex in increasing order,
  and the glued graph of girth at least `g`), the leaf test holds. Candidates are skipped only for
  lack of capacity, for the order, or for a short cycle verified by `verifyCycle`; such a cycle lies in
  the glued graph (`gAdj_mono`), contradicting the girth.
* **The leaf value** (`gValX_eq`): the computed expansion sum of a placement is
  `∑_{(cu, D)} [ends of D distinct] · pm(glued graph − core vertices of cu − ends of D)`, by Milestone
  5's expansion step `glue_step` at each core vertex (`gExp_spec`) and the member `pm` tables at the end
  (`leafProd_eq`).
-/

set_option linter.unusedSectionVars false

namespace Eppstein

namespace XS

open Cl Finset Classical

/-! ### The glued graph -/

theorem gAdj_comm (P : Pat) (B : List Mem) (i : ℕ) (q : ℕ → ℕ × ℕ) :
    ∀ x y, gAdj P B i q x y = gAdj P B i q y x
  | .inl u, .inl v => P.cA_comm u v
  | .inl _, .inr _ => rfl
  | .inr _, .inl _ => rfl
  | .inr p, .inr p' => by
    simp only [gAdj]
    by_cases h : p.1 = p'.1
    · rw [h, Mem.adjB_comm]
    · have e1 : (p.1 == p'.1) = false := by simpa using h
      have e2 : (p'.1 == p.1) = false := by simpa using Ne.symm h
      rw [e1, e2]
      rfl

/-- **The glued graph** with the stubs `s < i` placed by `q`. -/
def gW (P : Pat) (B : List Mem) (i : ℕ) (q : ℕ → ℕ × ℕ) : Sym2 FV → ℕ :=
  adjW (gAdj P B i q) (gAdj_comm P B i q)

/-- The vertex set of the glued graph. -/
def gVS (P : Pat) (B : List Mem) : Finset FV := (gVerts P B).toFinset

theorem mem_gVerts {P : Pat} {B : List Mem} {x : FV} :
    x ∈ gVerts P B ↔ (∃ u < P.r, x = .inl u) ∨
      ∃ b < B.length, ∃ v < (B.getD b default).n, x = .inr (b, v) := by
  simp only [gVerts, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap]
  constructor
  · rintro (⟨u, hu, rfl⟩ | ⟨b, hb, v, hv, rfl⟩)
    · exact Or.inl ⟨u, hu, rfl⟩
    · exact Or.inr ⟨b, hb, v, hv, rfl⟩
  · rintro (⟨u, hu, rfl⟩ | ⟨b, hb, v, hv, rfl⟩)
    · exact Or.inl ⟨u, hu, rfl⟩
    · exact Or.inr ⟨b, hb, v, hv, rfl⟩

theorem mem_gVS {P : Pat} {B : List Mem} {x : FV} :
    x ∈ gVS P B ↔ (∃ u < P.r, x = .inl u) ∨
      ∃ b < B.length, ∃ v < (B.getD b default).n, x = .inr (b, v) := by
  rw [gVS, List.mem_toFinset, mem_gVerts]

theorem inl_mem_gVS {P : Pat} {B : List Mem} {u : ℕ} (hu : u < P.r) : (Sum.inl u : FV) ∈ gVS P B :=
  mem_gVS.2 (Or.inl ⟨u, hu, rfl⟩)

theorem inr_mem_gVS {P : Pat} {B : List Mem} {b v : ℕ} (hb : b < B.length)
    (hv : v < (B.getD b default).n) : (Sum.inr (b, v) : FV) ∈ gVS P B :=
  mem_gVS.2 (Or.inr ⟨b, hb, v, hv, rfl⟩)

theorem gW_ne_zero {P : Pat} {B : List Mem} {i : ℕ} {q : ℕ → ℕ × ℕ} {x y : FV} :
    gW P B i q s(x, y) ≠ 0 ↔ gAdj P B i q x y = true := adjW_ne_zero

theorem gAdj_inl_inr {P : Pat} {B : List Mem} {i : ℕ} {q : ℕ → ℕ × ℕ} {u : ℕ} {p : ℕ × ℕ} :
    gAdj P B i q (.inl u) (.inr p) = true ↔ ∃ s < i, P.sc s = u ∧ q s = p := by
  simp [gAdj, List.any_eq_true]

theorem gAdj_inr_inr {P : Pat} {B : List Mem} {i : ℕ} {q : ℕ → ℕ × ℕ} {p p' : ℕ × ℕ} :
    gAdj P B i q (.inr p) (.inr p') = true ↔ p.1 = p'.1 ∧ (B.getD p.1 default).adjB p.2 p'.2 = true := by
  simp [gAdj]

/-- **Monotonicity**: the glued graph with the stubs `s < i` of `q'` is a subgraph of the glued
graph with the stubs `s < m` of `q`, if `q'` agrees with `q` below `i ≤ m`. -/
theorem gAdj_mono {P : Pat} {B : List Mem} {i m : ℕ} {q q' : ℕ → ℕ × ℕ} (him : i ≤ m)
    (hq : ∀ s < i, q' s = q s) : ∀ x y, gAdj P B i q' x y = true → gAdj P B m q x y = true
  | .inl _, .inl _, h => h
  | .inl _, .inr _, h => by
    obtain ⟨s, hs, h1, h2⟩ := gAdj_inl_inr.1 h
    exact gAdj_inl_inr.2 ⟨s, by omega, h1, (hq s hs).symm.trans h2⟩
  | .inr _, .inl _, h => by
    rw [gAdj_comm] at h ⊢
    obtain ⟨s, hs, h1, h2⟩ := gAdj_inl_inr.1 h
    exact gAdj_inl_inr.2 ⟨s, by omega, h1, (hq s hs).symm.trans h2⟩
  | .inr _, .inr _, h => h

/-- A cycle of a subgraph is a cycle of the graph. -/
theorem isCycleL_adjW_mono {adj₁ adj₂ : FV → FV → Bool} {hs₁ : ∀ x y, adj₁ x y = adj₁ y x}
    {hs₂ : ∀ x y, adj₂ x y = adj₂ y x} (h : ∀ x y, adj₁ x y = true → adj₂ x y = true)
    {S : Finset FV} {a : FV} {t : List FV} (hc : IsCycleL (adjW adj₁ hs₁) S a t) :
    IsCycleL (adjW adj₂ hs₂) S a t := by
  obtain ⟨h1, h2, h3, h4⟩ := hc
  refine ⟨h1, h2, h3, h4.imp fun x y hxy => ?_⟩
  obtain ⟨hx, hy, hne, hw⟩ := hxy
  exact ⟨hx, hy, hne, adjW_ne_zero.2 (h x y (adjW_ne_zero.1 hw))⟩

/-- **A verified short cycle contradicts the girth** of the glued graph. -/
theorem verifyCycle_false {P : Pat} {B : List Mem} {g i m : ℕ} {q q' : ℕ → ℕ × ℕ} (him : i ≤ m)
    (hq : ∀ s < i, q' s = q s) {verts : List FV}
    (hgir : GirthGe g (gW P B m q) verts.toFinset) (cyc : List FV) :
    verifyCycle (gAdj P B i q') verts g cyc = false := by
  by_contra hne
  obtain ⟨x, t, hC, hlen⟩ := verifyCycle_sound (gAdj_comm P B i q') (Bool.not_eq_false _ ▸ hne)
  have := hgir x t (isCycleL_adjW_mono (gAdj_mono him hq) hC)
  omega

/-! ### Prefixes of placements -/

/-- The first `i` entries of a placement. -/
def pre (q : ℕ → ℕ × ℕ) (i : ℕ) : List (ℕ × ℕ) := (List.range i).map q

theorem pre_length (q : ℕ → ℕ × ℕ) (i : ℕ) : (pre q i).length = i := by simp [pre]

theorem pre_succ (q : ℕ → ℕ × ℕ) (i : ℕ) : pre q (i + 1) = pre q i ++ [q i] := by
  simp [pre, List.range_succ]

theorem pre_getD (q : ℕ → ℕ × ℕ) {i s : ℕ} (hs : s < i) (d : ℕ × ℕ) : (pre q i).getD s d = q s := by
  simp [pre, hs]

theorem pre_toArray_getD (q : ℕ → ℕ × ℕ) {i s : ℕ} (hs : s < i) (d : ℕ × ℕ) :
    (pre q i).toArray.getD s d = q s := by
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, ← List.getD_eq_getElem?_getD,
    pre_getD q hs]

theorem pre_sublist (q : ℕ → ℕ × ℕ) {i j : ℕ} (hij : i ≤ j) : (pre q i).Sublist (pre q j) :=
  (List.range_sublist.2 hij).map q

theorem count_pre_lt (q : ℕ → ℕ × ℕ) {i m : ℕ} (him : i < m) :
    (pre q i).count (q i) < (pre q m).count (q i) := by
  have h1 : (pre q (i + 1)).count (q i) = (pre q i).count (q i) + 1 := by
    rw [pre_succ, List.count_append, List.count_singleton_self]
  have h2 := (pre_sublist q (show i + 1 ≤ m by omega)).count_le (q i)
  omega

/-! ### The recursion -/

/-- **An admissible placement** for the combination `c`: the placement of a real graph. -/
structure Adm (c : GCtx) (q : ℕ → ℕ × ℕ) : Prop where
  slot : ∀ s < c.P.m, q s ∈ c.slots
  cap : ∀ s < c.P.m, (pre q c.P.m).count (q s) ≤ 3 - (c.MB.getD (q s).1 default).dA.getD (q s).2 0
  ord : ∀ s < c.P.m, 0 < s → c.P.sc (s - 1) = c.P.sc s → lexLt (q (s - 1)) (q s) = true
  girth : GirthGe c.g (gW c.P c.B c.P.m q) c.verts.toFinset

/-- An admissible placement is never skipped. -/
theorem skip_false {c : GCtx} {q : ℕ → ℕ × ℕ} (hq : Adm c q) {i : ℕ} (him : i < c.P.m)
    (adjA : Array (List ℕ)) : c.skip (pre q i) adjA (q i) = false := by
  unfold GCtx.skip
  simp only [pre_length]
  have hcap : ¬ (3 - (c.MB.getD (q i).1 default).dA.getD (q i).2 0 ≤ (pre q i).count (q i)) := by
    have := count_pre_lt q him
    have := hq.cap i him
    omega
  have hord : (decide (0 < i) && c.P.sc (i - 1) == c.P.sc i &&
      !lexLt ((pre q i).getD (i - 1) (0, 0)) (q i)) = false := by
    by_cases h0 : 0 < i
    · rw [pre_getD q (show i - 1 < i by omega)]
      by_cases hsc : c.P.sc (i - 1) = c.P.sc i
      · rw [hq.ord i him h0 hsc]; simp
      · simp [hsc]
    · simp [h0]
  rw [decide_eq_false hcap, hord, Bool.false_or, Bool.false_or]
  split
  · exact verifyCycle_false (show i + 1 ≤ c.P.m by omega)
      (fun s hs => by
        rw [← pre_succ, pre_toArray_getD q hs]) hq.girth _
  · rfl

/-- **Soundness of the recursion**: every admissible placement passes the leaf test. -/
theorem gRec_sound {c : GCtx} {q : ℕ → ℕ × ℕ} (hq : Adm c q) :
    ∀ fuel i (adjA : Array (List ℕ)), i ≤ c.P.m → c.P.m < i + fuel →
      gRec c fuel (pre q i) adjA = true → c.leaf (pre q c.P.m) = true := by
  intro fuel
  induction fuel with
  | zero => intro i _ him hlt _; omega
  | succ fuel ih =>
    intro i adjA him hlt h
    unfold gRec at h
    by_cases hi : i = c.P.m
    · subst hi
      rw [if_pos (pre_length q _)] at h
      exact h
    · rw [if_neg (by rw [pre_length]; exact hi), List.all_eq_true] at h
      have hi' : i < c.P.m := lt_of_le_of_ne him hi
      have := h (q i) (hq.slot i hi')
      rw [skip_false hq hi', Bool.false_or, pre_length, ← pre_succ] at this
      exact ih (i + 1) _ hi' (by omega) this

/-- **Soundness of the check of one combination**: every admissible placement passes the leaf
test. -/
theorem combo_sound {MS : List Mem} {MC : List MemC} {fr : EFrame} {cnbA stA : Array (List ℕ)}
    {confsB : List (ℕ × List ℕ × List ℕ)} {ks : List ℕ}
    (h : comboCheck MS MC fr cnbA stA confsB ks = true) {q : ℕ → ℕ × ℕ}
    (hq : Adm (mkCtx MS MC fr cnbA stA confsB ks) q) :
    (mkCtx MS MC fr cnbA stA confsB ks).leaf (pre q (mkCtx MS MC fr cnbA stA confsB ks).P.m) = true := by
  set c := mkCtx MS MC fr cnbA stA confsB ks with hc
  unfold comboCheck at h
  rw [← hc, Bool.or_eq_true] at h
  rcases h with h | h
  · exfalso
    unfold rootPrune at h
    split at h
    · rw [verifyCycle_false (q' := fun _ => (0, 0)) (Nat.zero_le _) (fun s hs => absurd hs (by omega))
        hq.girth] at h
      exact Bool.false_ne_true h
    · exact Bool.false_ne_true h
  · exact gRec_sound hq _ 0 _ (Nat.zero_le _) (by omega) h

/-! ### Helpers: folds, ranges, bits -/

theorem foldl_add_eq_sum {α : Type} (f : α → ℕ) : ∀ (l : List α) (a : ℕ),
    l.foldl (fun acc x => acc + f x) a = a + (l.map f).sum
  | [], a => by simp
  | x :: l, a => by
    rw [List.foldl_cons, foldl_add_eq_sum f l, List.map_cons, List.sum_cons]
    ring

theorem foldl_mul_eq_prod {α : Type} (f : α → ℕ) : ∀ (l : List α) (a : ℕ),
    l.foldl (fun p x => p * f x) a = a * (l.map f).prod
  | [], a => by simp
  | x :: l, a => by
    rw [List.foldl_cons, foldl_mul_eq_prod f l, List.map_cons, List.prod_cons]
    ring

theorem prod_map_range (f : ℕ → ℕ) : ∀ n, ((List.range n).map f).prod = ∏ i ∈ Finset.range n, f i
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.prod_append, prod_map_range f n,
      Finset.prod_range_succ]
    simp

theorem and_two_pow_eq_zero {ms g : ℕ} : (ms &&& 2 ^ g == 0) = !ms.testBit g := by
  rw [Nat.and_two_pow]
  cases ms.testBit g <;> simp

theorem getD_toArray_map_range' {α : Type} [Inhabited α] (f : ℕ → α) (d : α) {n i : ℕ}
    (hi : i < n) : ((List.range n).map f).toArray.getD i d = f i := by
  simp [hi]

/-! ### Block offsets -/

/-- The offset of block `b` in the mask of member vertices. -/
def offF (B : List Mem) (b : ℕ) : ℕ := ((B.take b).map (·.n)).sum

/-- The number of member vertices. -/
def nX (B : List Mem) : ℕ := (B.map (·.n)).sum

theorem offsOf_getD {B : List Mem} {b : ℕ} (hb : b < B.length) : (offsOf B).getD b 0 = offF B b := by
  simp [offsOf, offF, hb]

theorem offF_succ {B : List Mem} {b : ℕ} (hb : b < B.length) :
    offF B (b + 1) = offF B b + (B.getD b default).n := by
  unfold offF
  rw [List.take_succ, List.map_append, List.sum_append]
  simp [List.getElem?_eq_getElem hb, List.getD_eq_getElem?_getD]

theorem offF_mono {B : List Mem} {b b' : ℕ} (h : b ≤ b') : offF B b ≤ offF B b' := by
  unfold offF
  have : (B.take b).map (·.n) <+: (B.take b').map (·.n) :=
    (List.take_prefix_take_left h).map _
  obtain ⟨l, hl⟩ := this
  rw [← hl, List.sum_append]
  omega

theorem offF_add_le {B : List Mem} {b : ℕ} (hb : b < B.length) :
    offF B b + (B.getD b default).n ≤ nX B := by
  rw [← offF_succ hb, nX, offF]
  have : (B.take (b + 1)).map (·.n) <+: B.map (·.n) := (List.take_prefix _ _).map _
  obtain ⟨l, hl⟩ := this
  rw [← hl, List.sum_append]
  omega

/-- **Global indices are injective** on member vertices. -/
theorem gix_inj {B : List Mem} {b b' v v' : ℕ} (hb : b < B.length) (hb' : b' < B.length)
    (hv : v < (B.getD b default).n) (hv' : v' < (B.getD b' default).n)
    (e : offF B b + v = offF B b' + v') : b = b' ∧ v = v' := by
  have key : ∀ {b₁ b₂ v₁ v₂ : ℕ}, b₁ < b₂ → b₁ < B.length → v₁ < (B.getD b₁ default).n →
      offF B b₁ + v₁ < offF B b₂ + v₂ := by
    intro b₁ b₂ v₁ v₂ hlt hb₁ hv₁
    have h1 := offF_succ hb₁
    have h2 := offF_mono (B := B) (show b₁ + 1 ≤ b₂ by omega)
    omega
  rcases Nat.lt_trichotomy b b' with h | rfl | h
  · exact absurd e (ne_of_lt (key h hb hv))
  · exact ⟨rfl, by omega⟩
  · exact absurd e.symm (ne_of_lt (key h hb' hv'))

/-! ### The glued graph realizes the frame -/

variable {MS : List Mem} {fr : EFrame} {ks : List ℕ}

/-- The stub map of a placement. -/
def tq (q : ℕ → ℕ × ℕ) (s : ℕ) : FV := Sum.inr (q s)

/-- A placement puts every stub on a vertex of a block. -/
def ValidQ (P : Pat) (B : List Mem) (q : ℕ → ℕ × ℕ) : Prop :=
  ∀ s < P.m, (q s).1 < B.length ∧ (q s).2 < (B.getD (q s).1 default).n

/-- Stubs at the same core vertex end at different member vertices. -/
def InjQ (P : Pat) (q : ℕ → ℕ × ℕ) : Prop :=
  ∀ s < P.m, ∀ s' < P.m, P.sc s = P.sc s' → q s = q s' → s = s'

theorem frameWF_spec {fr : EFrame} (h : frameWF fr = true) :
    fr.P.wf = true ∧ stubsOK fr.P = true ∧ confsOK fr = true ∧ (∀ s < fr.P.m, fr.P.req s = 0) ∧
      degOK fr = true ∧ stubCountOK fr.P = true := by
  unfold frameWF at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  refine ⟨h1, h2, h3, fun s hs => ?_, h5, h6⟩
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h4
  exact h4 s hs

theorem sc_lt_of_wf {P : Pat} (h : P.wf = true) {s : ℕ} (hs : s < P.m) : P.sc s < P.r := by
  unfold Pat.wf at h
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact h s hs

/-- **The glued graph realizes the frame's pattern** (Milestone 5's `Realizes`): core vertices
`inl u`, stub `s` ending at `inr (q s)`. -/
theorem realizes_glued {P : Pat} {B : List Mem} {q : ℕ → ℕ × ℕ} (hwf : P.wf = true)
    (hreq : ∀ s < P.m, P.req s = 0) (hval : ValidQ P B q) (hinj : InjQ P q) :
    Realizes P (gW P B P.m q) (gVS P B) Sum.inl (tq q) where
  c_mem u hu := inl_mem_gVS hu
  c_inj u _ v _ e := Sum.inl_injective e
  c_adj u _ v _ _ := by rw [gW_ne_zero]; rfl
  sc_lt s hs := sc_lt_of_wf hwf hs
  t_mem s hs := by
    refine Finset.mem_sdiff.2 ⟨inr_mem_gVS (hval s hs).1 (hval s hs).2, fun h => ?_⟩
    obtain ⟨u, -, e⟩ := Finset.mem_image.1 h
    exact Sum.inl_ne_inr e
  t_adj s hs := gW_ne_zero.2 (gAdj_inl_inr.2 ⟨s, hs, rfl, rfl⟩)
  t_inj s hs s' hs' hsc e := hinj s hs s' hs' hsc (Sum.inr_injective e)
  t_cover u _ v hv hw := by
    obtain ⟨hvS, hvT⟩ := Finset.mem_sdiff.1 hv
    rcases mem_gVS.1 hvS with ⟨u', hu', rfl⟩ | ⟨b, -, w, -, rfl⟩
    · exact absurd (Finset.mem_image_of_mem _ (Finset.mem_range.2 hu')) hvT
    · obtain ⟨s, hs, h1, h2⟩ := gAdj_inl_inr.1 (gW_ne_zero.1 hw)
      exact ⟨s, hs, h1, by rw [tq, h2]⟩
  t_deg s hs h := absurd (hreq s hs) h

/-! ### Masks of member vertices -/

/-- The global index of member vertex `(b, v)` in the mask of member vertices. -/
def gix (B : List Mem) (p : ℕ × ℕ) : ℕ := offF B p.1 + p.2

/-- `ms` is the mask of the member vertices hit by no stub of `U`. -/
def MsSpec (P : Pat) (B : List Mem) (q : ℕ → ℕ × ℕ) (U ms : ℕ) : Prop :=
  ∀ j, ms.testBit j =
    (decide (j < nX B) && !decide (∃ s < P.m, U.testBit s = true ∧ gix B (q s) = j))

theorem gix_lt {B : List Mem} {p : ℕ × ℕ} (hb : p.1 < B.length) (hv : p.2 < (B.getD p.1 default).n) :
    gix B p < nX B := by
  have := offF_add_le hb
  unfold gix
  omega

theorem gix_eq_iff {P : Pat} {B : List Mem} {q : ℕ → ℕ × ℕ} (hval : ValidQ P B q) {s s' : ℕ}
    (hs : s < P.m) (hs' : s' < P.m) : gix B (q s') = gix B (q s) ↔ q s' = q s := by
  constructor
  · intro e
    obtain ⟨h1, h2⟩ := gix_inj (hval s' hs').1 (hval s hs).1 (hval s' hs').2 (hval s hs).2 e
    exact Prod.ext h1 h2
  · intro e; rw [e]

theorem msSpec_full (P : Pat) (B : List Mem) (q : ℕ → ℕ × ℕ) :
    MsSpec P B q 0 (2 ^ nX B - 1) := by
  intro j
  rw [Nat.testBit_two_pow_sub_one]
  simp

/-- The bit of a stub's end is set iff no stub of `U` ends there. -/
theorem msSpec_bit {P : Pat} {B : List Mem} {q : ℕ → ℕ × ℕ} (hval : ValidQ P B q) {U ms : ℕ}
    (hms : MsSpec P B q U ms) {s : ℕ} (hs : s < P.m) :
    ms.testBit (gix B (q s)) = true ↔ tq q s ∉ tSet P (tq q) U := by
  have hlt := gix_lt (hval s hs).1 (hval s hs).2
  have key : (∃ s' < P.m, U.testBit s' = true ∧ gix B (q s') = gix B (q s)) ↔
      tq q s ∈ tSet P (tq q) U := by
    rw [mem_tSet]
    constructor
    · rintro ⟨s', hs', hb, e⟩
      exact ⟨s', hs', hb, by rw [tq, tq, (gix_eq_iff hval hs hs').1 e]⟩
    · rintro ⟨s', hs', hb, e⟩
      exact ⟨s', hs', hb, (gix_eq_iff hval hs hs').2 (Sum.inr_injective e)⟩
  rw [hms, ← key]
  simp [hlt]

theorem msSpec_step {P : Pat} {B : List Mem} {q : ℕ → ℕ × ℕ} {U ms s : ℕ} (hms : MsSpec P B q U ms)
    (hs : s < P.m) (hbit : ms.testBit (gix B (q s)) = true) :
    MsSpec P B q (U ||| 2 ^ s) (ms ^^^ 2 ^ gix B (q s)) := by
  intro j
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases hj : gix B (q s) = j
  · subst hj
    rw [hbit]
    have : decide (∃ s' < P.m, (U ||| 2 ^ s).testBit s' = true ∧ gix B (q s') = gix B (q s)) =
        true := decide_eq_true ⟨s, hs, by rw [Nat.testBit_or, Nat.testBit_two_pow]; simp, rfl⟩
    rw [this]
    simp
  · rw [decide_eq_false hj, Bool.xor_false, hms j]
    have hiff : (∃ s' < P.m, U.testBit s' = true ∧ gix B (q s') = j) ↔
        (∃ s' < P.m, (U ||| 2 ^ s).testBit s' = true ∧ gix B (q s') = j) := by
      constructor
      · rintro ⟨s', hs', hb, e⟩
        exact ⟨s', hs', by rw [Nat.testBit_or, hb, Bool.true_or], e⟩
      · rintro ⟨s', hs', hb, e⟩
        rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true] at hb
        rcases hb with hb | hb
        · exact ⟨s', hs', hb, e⟩
        · rw [decide_eq_true_eq] at hb
          subst hb
          exact absurd e hj
    rw [decide_eq_decide.2 hiff]

/-! ### The leaves of the expansion: member tables -/

theorem getD_map_compile {MS : List Mem} {k : ℕ} (hk : k < MS.length) :
    (MS.map compile).getD k default = compile (MS.getD k default) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]

/-- The blocks of a combination as an isomorphic copy of the member. -/
theorem isoOn_block (P : Pat) (B : List Mem) (i : ℕ) (q : ℕ → ℕ × ℕ) (b : ℕ) :
    IsoOn (fun v : Fin (B.getD b default).n => (Sum.inr (b, v.1) : FV))
      ((B.getD b default).w (B.getD b default).n) Finset.univ (gW P B i q)
      (Finset.univ.image fun v : Fin (B.getD b default).n => (Sum.inr (b, v.1) : FV)) where
  inj v _ v' _ e := Fin.ext (Prod.ext_iff.1 (Sum.inr_injective e)).2
  image := rfl
  adj v _ v' _ _ := by
    rw [Mem.w_ne_zero, gW_ne_zero, gAdj_inr_inr]
    simp

/-- The block entries: `pm` of a block minus the vertices outside a mask. -/
theorem pm_block_mask (P : Pat) (B : List Mem) (i : ℕ) (q : ℕ → ℕ × ℕ) (b mask : ℕ) :
    pm (gW P B i q) ((finsetOf (B.getD b default).n mask).image
      fun v : Fin (B.getD b default).n => (Sum.inr (b, v.1) : FV)) =
      pmM (B.getD b default) mask := by
  rw [(isoOn_block P B i q b).pm_image _ (Finset.subset_univ _), pmM]

variable {P : Pat} {B : List Mem} {q : ℕ → ℕ × ℕ}

/-- The mask of the members' remaining vertices, cut to block `b`. -/
def extB (B : List Mem) (ms b : ℕ) : ℕ := (ms >>> offF B b) &&& (2 ^ (B.getD b default).n - 1)

theorem extB_lt (B : List Mem) (ms b : ℕ) : extB B ms b < 2 ^ (B.getD b default).n := by
  apply Nat.lt_pow_two_of_testBit
  intro j hj
  rw [extB, Nat.testBit_and, Nat.testBit_two_pow_sub_one,
    decide_eq_false (show ¬ j < (B.getD b default).n by omega), Bool.and_false]

/-- **The member factorization**: once every core vertex is matched, `pm` of the rest is the
product of the members' table entries. -/
theorem pm_rest_eq_prod (hval : ValidQ P B q) {U ms : ℕ} (hms : MsSpec P B q U ms) :
    pm (gW P B P.m q) (gVS P B \ (coreSet P (Sum.inl : ℕ → FV) ∪ tSet P (tq q) U)) =
      ∏ b ∈ Finset.range B.length, pmM (B.getD b default) (extB B ms b) := by
  have e : gVS P B \ (coreSet P (Sum.inl : ℕ → FV) ∪ tSet P (tq q) U) =
      (Finset.range B.length).biUnion fun b => (finsetOf (B.getD b default).n (extB B ms b)).image
        fun v : Fin (B.getD b default).n => (Sum.inr (b, v.1) : FV) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_image, mem_finsetOf, not_or]
    constructor
    · rintro ⟨hx, hxc, hxt⟩
      rcases mem_gVS.1 hx with ⟨u, hu, rfl⟩ | ⟨b, hb, v, hv, rfl⟩
      · exact absurd (Finset.mem_image_of_mem _ (Finset.mem_range.2 hu)) hxc
      · refine ⟨b, hb, ⟨v, hv⟩, ?_, rfl⟩
        rw [extB, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, hms]
        have hlt : offF B b + v < nX B := by have := offF_add_le hb; omega
        simp only [hlt, decide_true, Bool.true_and, hv, Bool.and_true, Bool.not_eq_true',
          decide_eq_false_iff_not]
        rintro ⟨s, hs, hb', e⟩
        apply hxt
        refine mem_tSet.2 ⟨s, hs, hb', ?_⟩
        obtain ⟨h1, h2⟩ := gix_inj (hval s hs).1 hb (hval s hs).2 hv e
        rw [tq, show q s = (b, v) from Prod.ext h1 h2]
    · rintro ⟨b, hb, v, hbit, rfl⟩
      refine ⟨inr_mem_gVS hb v.2, fun h => ?_, fun h => ?_⟩
      · obtain ⟨u, -, e⟩ := Finset.mem_image.1 h
        exact Sum.inl_ne_inr e
      · obtain ⟨s, hs, hb', e⟩ := mem_tSet.1 h
        rw [extB, Nat.testBit_and, Nat.testBit_shiftRight, hms] at hbit
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
          decide_eq_false_iff_not] at hbit
        exact hbit.1.2 ⟨s, hs, hb', by rw [gix, show q s = (b, v.1) from Sum.inr_injective e]⟩
  rw [e, pm_biUnion_fn]
  · exact Finset.prod_congr rfl fun b _ => pm_block_mask P B _ q b _
  · intro b _ b' _ hne
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨v', -, e⟩ := Finset.mem_image.1 hx'
    exact hne (Prod.ext_iff.1 (Sum.inr_injective e)).1.symm
  · intro b _ b' _ hne x hx y hy
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨v', -, rfl⟩ := Finset.mem_image.1 hy
    by_contra hw
    exact hne (gAdj_inr_inr.1 (gW_ne_zero.1 hw)).1

/-! ### The core expansion -/

theorem cnbOf_getD {P : Pat} {i : ℕ} (hi : i < P.r) :
    (cnbOf P).getD i [] = (List.range P.r).filter (P.cA i) :=
  getD_toArray_map_range' _ _ hi

theorem stOf_getD {P : Pat} {i : ℕ} (hi : i < P.r) :
    (stOf P).getD i [] = (List.range P.m).filter fun s => P.sc s == i :=
  getD_toArray_map_range' _ _ hi

theorem sbOf_getD (hval : ValidQ P B q) {s : ℕ} (hs : s < P.m) :
    (sbOf (offsOf B) (pre q P.m)).getD s 0 = 2 ^ gix B (q s) := by
  unfold sbOf pre
  rw [List.map_map, getD_toArray_map_range' _ _ hs]
  simp only [Function.comp, gix]
  rw [offsOf_getD (hval s hs).1]

/-- **The core expansion computes `pm`**: `gExp` from a configuration's masks is `pm` of the glued
graph minus the matched core vertices and the ends of the used stubs (Milestone 5's `glue_step` at
each core vertex of `l`). -/
theorem gExp_spec (hwf : P.wf = true) (hreq : ∀ s < P.m, P.req s = 0) (hval : ValidQ P B q)
    (hinj : InjQ P q) (lv : ℕ → ℕ)
    (hlv : ∀ U ms, MsSpec P B q U ms →
      lv ms = pm (gW P B P.m q) (gVS P B \ (coreSet P (Sum.inl : ℕ → FV) ∪ tSet P (tq q) U))) :
    ∀ (l : List ℕ) (cu U ms : ℕ), (∀ i ∈ l, i < P.r) → (∀ u < P.r, u ∉ l → cu.testBit u = true) →
      (∀ s, U.testBit s = true → s < P.m ∧ cu.testBit (P.sc s) = true) → TInj P (tq q) U →
      MsSpec P B q U ms →
      gExp (cnbOf P) (stOf P) (sbOf (offsOf B) (pre q P.m)) lv l cu ms =
        pm (gW P B P.m q) (gVS P B \ (cSet P (Sum.inl : ℕ → FV) cu ∪ tSet P (tq q) U)) := by
  have hR := realizes_glued (B := B) hwf hreq hval hinj
  intro l
  induction l with
  | nil =>
    intro cu U ms _ hall _ _ hms
    have hc : cSet P (Sum.inl : ℕ → FV) cu = coreSet P (Sum.inl : ℕ → FV) := by
      ext v
      rw [mem_cSet, coreSet, Finset.mem_image]
      constructor
      · rintro ⟨u, hu, -, rfl⟩
        exact ⟨u, Finset.mem_range.2 hu, rfl⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨u, Finset.mem_range.1 hu, hall u (Finset.mem_range.1 hu) (by simp), rfl⟩
    rw [gExp, hc]
    exact hlv U ms hms
  | cons i l ih =>
    intro cu U ms hl hall hU hinjU hms
    have hi : i < P.r := hl i (List.mem_cons_self)
    have hl' : ∀ i' ∈ l, i' < P.r := fun i' h => hl i' (List.mem_cons_of_mem _ h)
    by_cases hci : cu.testBit i = true
    · rw [gExp, if_pos hci]
      refine ih cu U ms hl' (fun u hu hnot => ?_) hU hinjU hms
      by_cases hui : u = i
      · rw [hui]; exact hci
      · exact hall u hu (by simp [hui, hnot])
    · have hci' : cu.testBit i = false := by simpa using hci
      have hall' : ∀ (cu' : ℕ), (∀ u, cu.testBit u = true → cu'.testBit u = true) →
          cu'.testBit i = true → ∀ u < P.r, u ∉ l → cu'.testBit u = true := by
        intro cu' hsub hcu'i u hu hnot
        by_cases hui : u = i
        · rw [hui]; exact hcu'i
        · exact hsub u (hall u hu (by simp [hui, hnot]))
      rw [gExp, if_neg hci, foldl_add_eq_sum, foldl_add_eq_sum, zero_add, zero_add,
        cnbOf_getD hi, stOf_getD hi, glue_step hR hi hci' hU hinjU,
        sum_map_filter_range, sum_map_filter_range]
      congr 1
      · rw [Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hcj : P.cA i j = true
        · by_cases hcuj : cu.testBit j = true
          · simp [hcj, hcuj]
          · have hcuj' : cu.testBit j = false := by simpa using hcuj
            rw [if_pos hcj, if_neg hcuj, if_pos (by simp [hcj, hcuj'])]
            refine ih _ U ms hl' (hall' _ (fun u hu => by simp [Nat.testBit_or, hu])
              (by simp [Nat.testBit_or, Nat.testBit_two_pow])) (fun s hs => ?_) hinjU hms
            obtain ⟨h1, h2⟩ := hU s hs
            exact ⟨h1, by simp [Nat.testBit_or, h2]⟩
        · rw [if_neg hcj, if_neg (by simp [hcj])]
      · refine Finset.sum_congr rfl fun s hs => ?_
        obtain ⟨hs', hsi⟩ := Finset.mem_filter.1 hs
        have hsm := Finset.mem_range.1 hs'
        have hsc : P.sc s = i := by simpa using hsi
        have hUs : U.testBit s = false := by
          cases hb : U.testBit s
          · rfl
          · have := (hU s hb).2
            rw [hsc, hci'] at this
            exact absurd this (by simp)
        rw [sbOf_getD hval hsm, and_two_pow_eq_zero]
        by_cases hbit : ms.testBit (gix B (q s)) = true
        · have hT : TInj P (tq q) (U ||| 2 ^ s) :=
            (tInj_or_iff hR hsm hUs hinjU).2 ((msSpec_bit hval hms hsm).1 hbit)
          rw [hbit, if_pos hT]
          simp only [Bool.not_true, Bool.false_eq_true, if_false]
          refine ih _ _ _ hl' (hall' _ (fun u hu => by simp [Nat.testBit_or, hu])
            (by simp [Nat.testBit_or, Nat.testBit_two_pow])) (fun s' hs'' => ?_) hT
            (msSpec_step hms hsm hbit)
          rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true] at hs''
          rcases hs'' with hs'' | hs''
          · obtain ⟨h1, h2⟩ := hU s' hs''
            exact ⟨h1, by simp [Nat.testBit_or, h2]⟩
          · rw [decide_eq_true_eq] at hs''
            subst hs''
            exact ⟨hsm, by simp [Nat.testBit_or, Nat.testBit_two_pow, hsc]⟩
        · have hbit' : ms.testBit (gix B (q s)) = false := by simpa using hbit
          have hT : ¬ TInj P (tq q) (U ||| 2 ^ s) := fun h =>
            hbit ((msSpec_bit hval hms hsm).2 ((tInj_or_iff hR hsm hUs hinjU).1 h))
          rw [hbit', if_neg hT]
          simp

/-! ### The configurations' masks -/

theorem testBit_foldl_or_two_pow : ∀ (l : List ℕ) (a j : ℕ),
    (l.foldl (fun acc v => acc ||| 2 ^ v) a).testBit j = (a.testBit j || decide (j ∈ l))
  | [], a, j => by simp
  | v :: l, a, j => by
    rw [List.foldl_cons, testBit_foldl_or_two_pow l, Nat.testBit_or, Nat.testBit_two_pow]
    by_cases h : v = j
    · subst h; simp
    · simp [h, Ne.symm h]

theorem testBit_maskOf (l : List ℕ) (j : ℕ) : (maskOf l).testBit j = decide (j ∈ l) := by
  rw [maskOf, testBit_foldl_or_two_pow, Nat.zero_testBit, Bool.false_or]

theorem mem_bitsOf {m U s : ℕ} : s ∈ bitsOf m U ↔ s < m ∧ U.testBit s = true := by
  simp [bitsOf]

theorem maskOf_bitsOf {m D : ℕ} (hD : D < 2 ^ m) : maskOf (bitsOf m D) = D := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_maskOf]
  by_cases hj : j < m
  · by_cases hb : D.testBit j = true
    · simp [mem_bitsOf, hj, hb]
    · simp [mem_bitsOf, hj, hb]
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hD (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    simp [mem_bitsOf, hj]

/-- **The initial mask of a configuration**: removing the ends of `D` one by one succeeds iff they
are distinct, and then gives the mask of `D`. -/
theorem clrList_spec (hwf : P.wf = true) (hreq : ∀ s < P.m, P.req s = 0) (hval : ValidQ P B q)
    (hinj : InjQ P q) :
    ∀ (l : List ℕ) (U ms : ℕ), (∀ s ∈ l, s < P.m ∧ U.testBit s = false) → l.Nodup →
      TInj P (tq q) U → MsSpec P B q U ms →
      (∀ ms', clrList (sbOf (offsOf B) (pre q P.m)) l ms = some ms' →
          TInj P (tq q) (U ||| maskOf l) ∧ MsSpec P B q (U ||| maskOf l) ms') ∧
        (clrList (sbOf (offsOf B) (pre q P.m)) l ms = none → ¬ TInj P (tq q) (U ||| maskOf l)) := by
  have hR := realizes_glued (B := B) hwf hreq hval hinj
  intro l
  induction l with
  | nil =>
    intro U ms _ _ hT hms
    have : U ||| maskOf [] = U := by simp [maskOf]
    rw [this]
    refine ⟨fun ms' h => ?_, fun h => absurd h (by simp [clrList])⟩
    simp only [clrList, Option.some.injEq] at h
    subst h
    exact ⟨hT, hms⟩
  | cons s l ih =>
    intro U ms hl hnd hT hms
    obtain ⟨hsm, hUs⟩ := hl s (List.mem_cons_self)
    have hmask : U ||| maskOf (s :: l) = (U ||| 2 ^ s) ||| maskOf l := by
      apply Nat.eq_of_testBit_eq
      intro j
      simp only [Nat.testBit_or, testBit_maskOf, Nat.testBit_two_pow, List.mem_cons]
      by_cases h : j = s
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [hmask]
    rw [List.nodup_cons] at hnd
    simp only [clrList]
    rw [sbOf_getD hval hsm, and_two_pow_eq_zero]
    by_cases hbit : ms.testBit (gix B (q s)) = true
    · rw [hbit]
      simp only [Bool.not_true, Bool.false_eq_true, if_false]
      have hT' : TInj P (tq q) (U ||| 2 ^ s) :=
        (tInj_or_iff hR hsm hUs hT).2 ((msSpec_bit hval hms hsm).1 hbit)
      refine ih _ _ (fun s' hs' => ⟨(hl s' (List.mem_cons_of_mem _ hs')).1, ?_⟩) hnd.2 hT'
        (msSpec_step hms hsm hbit)
      have hne : s ≠ s' := fun e => hnd.1 (e ▸ hs')
      rw [Nat.testBit_or, Nat.testBit_two_pow, (hl s' (List.mem_cons_of_mem _ hs')).2]
      simp [hne]
    · have hbit' : ms.testBit (gix B (q s)) = false := by simpa using hbit
      rw [hbit']
      simp only [Bool.not_false, if_true, reduceCtorEq, false_implies, implies_true, true_and]
      intro _ hTall
      have hmem : tq q s ∈ tSet P (tq q) U := by
        rcases Classical.em (tq q s ∈ tSet P (tq q) U) with h | h
        · exact h
        · exact absurd ((msSpec_bit hval hms hsm).2 h) hbit
      obtain ⟨s', hs', hb', e⟩ := mem_tSet.1 hmem
      have hne : s' ≠ s := fun h => by rw [h, hUs] at hb'; exact Bool.false_ne_true hb'
      exact hne (hTall s' hs' s hsm (by simp [Nat.testBit_or, hb'])
        (by simp [Nat.testBit_or, testBit_maskOf, Nat.testBit_two_pow]) e)

/-! ### The expansion sum of a placement -/

/-- `pm` of the child of configuration `(cu, D)` in the glued graph (`0` if two ends of `D`
coincide). -/
noncomputable def childPm (P : Pat) (B : List Mem) (q : ℕ → ℕ × ℕ) (cd : ℕ × ℕ) : ℕ :=
  if TInj P (tq q) cd.2 then
    pm (gW P B P.m q) (gVS P B \ (cSet P (Sum.inl : ℕ → FV) cd.1 ∪ tSet P (tq q) cd.2)) else 0

theorem confsOK_spec {fr : EFrame} (h : confsOK fr = true) {cd : ℕ × ℕ} (hcd : cd ∈ fr.confs) :
    cd.2 < 2 ^ fr.P.m ∧ ∀ s < fr.P.m, cd.2.testBit s = true → cd.1.testBit (fr.P.sc s) = true := by
  unfold confsOK at h
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h1, h2⟩ := h cd hcd
  refine ⟨h1, fun s hs hb => ?_⟩
  rcases h2 s hs with h | h
  · rw [hb] at h; exact absurd h (by simp)
  · exact h

/-- **The leaf value is the expansion sum** of the glued graph: the computed `gValX` equals
`∑_{(cu, D)} childPm`. -/
theorem gValX_eq {fr : EFrame} (hwf : frameWF fr = true) {B : List Mem} {q : ℕ → ℕ × ℕ}
    (hval : ValidQ fr.P B q) (hinj : InjQ fr.P q) (blks : List (Array ℕ × ℕ × ℕ))
    (hlv : ∀ U ms, MsSpec fr.P B q U ms → leafProd blks ms =
      pm (gW fr.P B fr.P.m q) (gVS fr.P B \ (coreSet fr.P (Sum.inl : ℕ → FV) ∪ tSet fr.P (tq q) U))) :
    gValX (cnbOf fr.P) (stOf fr.P) (confsBits fr) (sbOf (offsOf B) (pre q fr.P.m)) blks
        (2 ^ nX B - 1) = (fr.confs.map (childPm fr.P B q)).sum := by
  obtain ⟨hwfP, -, hconfs, hreq, -, -⟩ := frameWF_spec hwf
  unfold gValX confsBits
  rw [foldl_add_eq_sum, zero_add, List.map_map]
  congr 1
  refine List.map_congr_left fun cd hcd => ?_
  obtain ⟨hD, hDcu⟩ := confsOK_spec hconfs hcd
  simp only [Function.comp]
  obtain ⟨hsome, hnone⟩ := clrList_spec (B := B) hwfP hreq hval hinj (bitsOf fr.P.m cd.2) 0
    (2 ^ nX B - 1) (fun s hs => ⟨(mem_bitsOf.1 hs).1, Nat.zero_testBit s⟩)
    ((List.nodup_range).filter _) (fun s _ s' _ h => absurd h (by simp)) (msSpec_full _ _ _)
  rw [Nat.zero_or, maskOf_bitsOf hD] at hsome hnone
  unfold childPm
  split
  · rename_i ms hms
    obtain ⟨hT, hspec⟩ := hsome ms hms
    rw [if_pos hT]
    refine gExp_spec hwfP hreq hval hinj _ hlv _ cd.1 cd.2 ms
      (fun i hi => (List.mem_range.1 (List.mem_filter.1 hi).1)) (fun u hu hnot => ?_)
      (fun s hs => ?_) hT hspec
    · by_contra hc
      exact hnot (List.mem_filter.2 ⟨List.mem_range.2 hu, by simpa using hc⟩)
    · have hsm : s < fr.P.m := by
        by_contra hge
        rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hD
          (Nat.pow_le_pow_right (by norm_num) (by omega)))] at hs
        exact Bool.false_ne_true hs
      exact ⟨hsm, hDcu s hsm hs⟩
  · rename_i hnone'
    rw [if_neg (hnone hnone')]

/-! ### The check -/

/-- The members of a combination. -/
abbrev BOf (MS : List Mem) (ks : List ℕ) : List Mem := ks.map fun k => MS.getD k default

/-- The bound `2^((n−2)/3)` of a combination. -/
abbrev boundOf (MS : List Mem) (fr : EFrame) (ks : List ℕ) : ℕ := 2 ^ ((fr.P.r + nX (BOf MS ks) - 2) / 3)

/-- The context of a combination as built by the check. -/
abbrev ctxOf (MS : List Mem) (fr : EFrame) (ks : List ℕ) : GCtx :=
  mkCtx MS (MS.map compile) fr (cnbOf fr.P) (stOf fr.P) (confsBits fr) ks

theorem getD_map_of_lt {α β : Type} [Inhabited β] (f : α → β) {l : List α} {b : ℕ} (hb : b < l.length)
    (d : α) : (l.map f).getD b default = f (l.getD b d) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb]

/-- The leaf product of a combination is the product of the members' table entries. -/
theorem leafProd_ctx {MS : List Mem} {fr : EFrame} {ks : List ℕ} (hks : ∀ k ∈ ks, k < MS.length)
    (ms : ℕ) : leafProd (ctxOf MS fr ks).blks ms =
      ∏ b ∈ Finset.range (BOf MS ks).length, pmM ((BOf MS ks).getD b default) (extB (BOf MS ks) ms b) := by
  simp only [ctxOf, mkCtx]
  rw [leafProd, foldl_mul_eq_prod, one_mul, List.map_map, List.length_map, prod_map_range,
    List.length_map]
  refine Finset.prod_congr rfl fun b hb => ?_
  have hb' := Finset.mem_range.1 hb
  have hkb : ks.getD b 0 < MS.length := hks _ (by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb']; exact List.getElem_mem hb')
  have hMB : (ks.map fun k => (MS.map compile).getD k default).getD b default =
      compile ((BOf MS ks).getD b default) := by
    rw [getD_map_of_lt _ hb' 0, getD_map_compile hkb, getD_map_of_lt _ hb' 0]
  simp only [Function.comp]
  rw [hMB, compile_M, offsOf_getD (by simpa using hb')]
  exact compile_T _ (extB_lt _ _ _)

theorem validQ_of_adm {MS : List Mem} {fr : EFrame} {ks : List ℕ} {q : ℕ → ℕ × ℕ}
    (hks : ∀ k ∈ ks, k < MS.length) (hq : Adm (ctxOf MS fr ks) q) : ValidQ fr.P (BOf MS ks) q := by
  intro s hs
  have h := hq.slot s hs
  simp only [ctxOf, mkCtx, List.mem_flatMap, List.mem_range, List.mem_map] at h
  obtain ⟨b, hb, v, hv, e⟩ := h
  rw [List.length_map] at hb
  rw [← e]
  refine ⟨by simpa using hb, ?_⟩
  have hkb : ks.getD b 0 < MS.length := hks _ (by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb]; exact List.getElem_mem hb)
  rw [getD_map_of_lt _ hb 0, getD_map_compile hkb, compile_fr] at hv
  simp only [Mem.free, List.mem_filter, List.mem_range] at hv
  rw [getD_map_of_lt _ hb 0]
  exact hv.1

theorem lexLt_ne {x y : ℕ × ℕ} (h : lexLt x y = true) : x ≠ y := by
  rintro rfl
  simp [lexLt] at h

theorem stubsOK_spec {P : Pat} (h : stubsOK P = true) {s s' : ℕ} (hs : s < P.m) (hs' : s' < P.m)
    (hsc : P.sc s = P.sc s') (hlt : s < s') : s' = s + 1 := by
  unfold stubsOK at h
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    beq_eq_false_iff_ne, ne_eq, decide_eq_false_iff_not, not_lt, beq_iff_eq] at h
  rcases h s hs s' hs' with (h | h) | h
  · exact absurd hsc h
  · omega
  · exact h

theorem injQ_of_adm {MS : List Mem} {fr : EFrame} {ks : List ℕ} {q : ℕ → ℕ × ℕ}
    (hst : stubsOK fr.P = true) (hq : Adm (ctxOf MS fr ks) q) : InjQ fr.P q := by
  have key : ∀ s < fr.P.m, ∀ s' < fr.P.m, s < s' → fr.P.sc s = fr.P.sc s' → q s ≠ q s' := by
    intro s hs s' hs' hlt hsc
    have h1 := stubsOK_spec hst hs hs' hsc hlt
    subst h1
    have := hq.ord (s + 1) hs' (by omega) (by simpa using hsc)
    simpa using lexLt_ne this
  intro s hs s' hs' hsc e
  rcases Nat.lt_trichotomy s s' with h | h | h
  · exact absurd e (key s hs s' hs' h hsc)
  · exact h
  · exact absurd e.symm (key s' hs' s hs h hsc.symm)

/-- **What the check proves about one frame**: for every member combination and every admissible
placement, the expansion sum of the glued graph is at most `2^((n−2)/3)`. -/
def FrameChecked (MS : List Mem) (okN : ℕ → Bool) (rich : List ℕ) (fr : EFrame) : Prop :=
  frameWF fr = true ∧ ∀ ks ∈ combosOf (MS.map compile) okN rich fr.P.r fr.P.m,
    ∀ q, Adm (ctxOf MS fr ks) q → (fr.confs.map (childPm fr.P (BOf MS ks) q)).sum ≤ boundOf MS fr ks

theorem mem_combosOf_lt {MC : List MemC} {okN : ℕ → Bool} {rich : List ℕ} {r m : ℕ} {ks : List ℕ}
    (h : ks ∈ combosOf MC okN rich r m) : ∀ k ∈ ks, k < MC.length := by
  unfold combosOf at h
  simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_range, List.mem_flatMap] at h
  rcases h with ⟨k, ⟨hk, -⟩, rfl⟩ | ⟨k₁, hk₁, k₂, ⟨hk₂, -⟩, rfl⟩
  · simpa using hk
  · intro k hk
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl <;> assumption

/-- **Soundness of the check of a frame.** -/
theorem frameCheck_sound {MS : List Mem} {okN : ℕ → Bool} {rich : List ℕ} {fr : EFrame}
    (h : frameCheck MS (MS.map compile) okN rich fr = true) : FrameChecked MS okN rich fr := by
  unfold frameCheck at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨h.1, fun ks hks q hq => ?_⟩
  have hks' : ∀ k ∈ ks, k < MS.length := by
    intro k hk; have := mem_combosOf_lt hks k hk; rwa [List.length_map] at this
  have hleaf := combo_sound (h.2 ks hks) hq
  obtain ⟨-, hst, -, -, -, -⟩ := frameWF_spec h.1
  have hval := validQ_of_adm hks' hq
  have hinj := injQ_of_adm hst hq
  unfold GCtx.leaf at hleaf
  rw [decide_eq_true_eq] at hleaf
  have e := gValX_eq h.1 hval hinj (ctxOf MS fr ks).blks (fun U ms hms => by
    rw [leafProd_ctx hks', pm_rest_eq_prod hval hms])
  simp only [ctxOf, mkCtx] at hleaf e
  rw [← e]
  exact hleaf

/-- **Soundness of the excess check**, split into ranges of frames that cover the list. -/
theorem frameChecked_of_ranges {MS : List Mem} {frames : List EFrame} {okN : ℕ → Bool}
    {rich : List ℕ} (ranges : List (ℕ × ℕ))
    (hcov : ∀ j < frames.length, ∃ r ∈ ranges, r.1 ≤ j ∧ j < r.2)
    (hok : ∀ r ∈ ranges, excessCheck MS frames okN rich r.1 r.2 = true) :
    ∀ fr ∈ frames, FrameChecked MS okN rich fr := by
  intro fr hfr
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hfr
  obtain ⟨r, hr, h1, h2⟩ := hcov j hj
  have h := hok r hr
  unfold excessCheck at h
  rw [List.all_eq_true] at h
  apply frameCheck_sound
  apply h
  rw [List.mem_iff_getElem]
  refine ⟨j - r.1, ?_, ?_⟩
  · simp only [List.length_take, List.length_drop]
    omega
  · simp only [List.getElem_take, List.getElem_drop]
    congr 1
    omega

end XS

end Eppstein
