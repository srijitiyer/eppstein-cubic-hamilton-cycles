import EppsteinExpansion

/-!
# Frames: the configurations of the pentagon, the hexagon and `θ(3,3,3)` (Milestone 7)

The expansions of `proof.md` E3–E6 use three local structures `S` (*frames*): a 5-cycle, a 6-cycle
and `θ(3,3,3)` (a 6-cycle `v₀ … v₅` with ports `p₀ ∼ p₃`). In each, every vertex of `S` has at most
one boundary edge (its *port*). This file describes a frame by a **pattern** on `0, …, k−1`
(`FramePat`: the edges of `G[S]` and the vertices with a port) and computes its configurations as
data (`FramePat.confMus`: bitmasks `μ` over the frame edges; `FramePat.confL μ`: the vertices `L`
left for their ports). An embedding of the pattern in a real graph (`FrameEmb`: frame vertices
`v i`, ports `p i`) turns the expansion sum into an explicit list sum (`expSum_frame`):

  `expSum w T S = ∑_{μ ∈ F.confMus} pm(T \ (S ∪ p(F.confL μ)))`.

So for a concrete frame the configurations are an explicit finite list, computed once
(`confMus_pent`, `confMus_hex`, `confMus_theta`, kernel `decide`), and `expSum_frame` is the
once-proved lemma that this list is exactly the set of configurations.

**Frames** (`pent`, `hex`, `theta`):
* `pent`: `k = 5`, edges `i(i+1)`, every vertex has a port: 10 configurations (`|L| = 1, 3`).
* `hex`: `k = 6`, edges `i(i+1)`, every vertex has a port: 17 configurations (`|L| = 0, 2, 4`).
* `theta`: `k = 8`, vertices `0 = v₀`, `1 = v₁`, `2 = v₂`, `3 = v₃`, `4 = v₄`, `5 = v₅` (the
  hexagon), `6 = p₀`, `7 = p₃`; edges the hexagon, `0–6`, `6–7`, `7–3`; the hubs `0, 3` have no
  port, the six others have one (`q₁, q₂, q₄, q₅, x₀, x₃` of `proof.md` E3): 21 configurations
  (`|L| = 0, 2, 4`).
-/

set_option linter.unusedSectionVars false

namespace Eppstein

open Finset

/-! ### Frame patterns and their configurations -/

/-- A **frame pattern**: the graph `G[S]` on `0, …, k−1` given by its edge list `E`, and the list
`port` of the vertices with one boundary edge (a port); the others have none. -/
structure FramePat where
  k : ℕ
  E : List (ℕ × ℕ)
  port : List ℕ
deriving Repr

namespace FramePat

variable (F : FramePat)

/-- The `i`-th frame edge. -/
def eAt (i : ℕ) : ℕ × ℕ := F.E.getD i (0, 0)

/-- Vertex `x` lies on frame edge `i`. -/
def onE (i x : ℕ) : Bool := (F.eAt i).1 == x || (F.eAt i).2 == x

/-- Frame edge `i` joins `x` and `y`. -/
def joins (i x y : ℕ) : Bool :=
  ((F.eAt i).1 == x && (F.eAt i).2 == y) || ((F.eAt i).1 == y && (F.eAt i).2 == x)

/-- `x` and `y` are adjacent in the pattern. -/
def adjB (x y : ℕ) : Bool := (List.range F.E.length).any fun i => F.joins i x y

/-- `x` is covered by the matching `μ` (a bitmask over the frame edges). -/
def covB (μ x : ℕ) : Bool := (List.range F.E.length).any fun i => μ.testBit i && F.onE i x

/-- The number of edges of `μ` at `x`. -/
def degMu (μ x : ℕ) : ℕ := ((List.range F.E.length).filter fun i => μ.testBit i && F.onE i x).length

/-- `x` and `y` are joined by a frame edge outside `μ`. -/
def restAdj (μ x y : ℕ) : Bool := (List.range F.E.length).any fun i => !μ.testBit i && F.joins i x y

/-- The frame edges outside `μ` form a forest (every nonempty vertex set has a vertex with at most
one neighbour inside it). -/
def forestB (μ : ℕ) : Bool :=
  (List.range F.k).sublists.all fun R =>
    R.isEmpty || R.any fun x => decide ((R.filter (F.restAdj μ x)).length ≤ 1)

/-- `μ` is (the matching of) a configuration of the pattern: a matching, every uncovered vertex has
a port, and the rest is a forest. -/
def confOK (μ : ℕ) : Bool :=
  (List.range F.k).all (fun x => decide (F.degMu μ x ≤ 1) && (F.covB μ x || F.port.contains x)) &&
    F.forestB μ

/-- **The configurations of the frame**, as bitmasks `μ < 2^|E|` of their matchings. -/
def confMus : List ℕ := (List.range (2 ^ F.E.length)).filter F.confOK

/-- The vertices `L` of configuration `μ` left for their ports. -/
def confL (μ : ℕ) : List ℕ := (List.range F.k).filter fun x => !F.covB μ x

/-- Well-formed pattern: edges join distinct vertices below `k`, no edge is listed twice (in either
orientation), ports are distinct vertices below `k`. -/
def wf : Bool :=
  (List.range F.E.length).all (fun i =>
    decide ((F.eAt i).1 < F.k) && decide ((F.eAt i).2 < F.k) && decide ((F.eAt i).1 ≠ (F.eAt i).2) &&
      (List.range F.E.length).all fun j => decide (i = j) || !F.joins j (F.eAt i).1 (F.eAt i).2) &&
    F.port.all (fun x => decide (x < F.k)) && decide F.port.Nodup

end FramePat

/-! ### The three frames -/

/-- The pentagon `v₀ … v₄`, every vertex with a port. -/
def pent : FramePat := ⟨5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)], [0, 1, 2, 3, 4]⟩

/-- The hexagon `v₀ … v₅`, every vertex with a port. -/
def hex : FramePat := ⟨6, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)], [0, 1, 2, 3, 4, 5]⟩

/-- `θ(3,3,3)`: the hexagon `0 … 5` with the path `0 – 6 – 7 – 3` (`6 = p₀`, `7 = p₃`); hubs `0, 3`
without ports. -/
def theta : FramePat :=
  ⟨8, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0), (0, 6), (6, 7), (7, 3)], [1, 2, 4, 5, 6, 7]⟩

theorem pent_wf : pent.wf = true := by decide
theorem hex_wf : hex.wf = true := by decide
theorem theta_wf : theta.wf = true := by decide

set_option maxRecDepth 100000 in
/-- The 10 configurations of the pentagon. -/
theorem confMus_pent : pent.confMus = [1, 2, 4, 5, 8, 9, 10, 16, 18, 20] := by decide

set_option maxRecDepth 100000 in
/-- The 17 configurations of the hexagon. -/
theorem confMus_hex :
    hex.confMus = [1, 2, 4, 5, 8, 9, 10, 16, 17, 18, 20, 21, 32, 34, 36, 40, 42] := by decide

set_option maxRecDepth 100000 in
/-- The 21 configurations of `θ(3,3,3)`. -/
theorem confMus_theta : theta.confMus =
    [9, 21, 36, 42, 68, 72, 74, 84, 133, 137, 149, 164, 168, 170, 257, 273, 288, 290, 322, 336,
      338] := by decide

/-- The sets `L` of the pentagon's configurations (five with `|L| = 3`, five with `|L| = 1`). -/
theorem confL_pent : pent.confMus.map pent.confL =
    [[2, 3, 4], [0, 3, 4], [0, 1, 4], [4], [0, 1, 2], [2], [0], [1, 2, 3], [3], [1]] := by
  rw [confMus_pent]; decide

/-- The sets `L` of the hexagon's configurations. -/
theorem confL_hex : hex.confMus.map hex.confL =
    [[2, 3, 4, 5], [0, 3, 4, 5], [0, 1, 4, 5], [4, 5], [0, 1, 2, 5], [2, 5], [0, 5],
      [0, 1, 2, 3], [2, 3], [0, 3], [0, 1], [], [1, 2, 3, 4], [3, 4], [1, 4], [1, 2], []] := by
  rw [confMus_hex]; decide

/-- The sets `L` of the configurations of `θ(3,3,3)`. -/
theorem confL_theta : theta.confMus.map theta.confL =
    [[2, 5, 6, 7], [6, 7], [1, 4, 6, 7], [6, 7], [1, 4, 5, 7], [1, 2, 5, 7], [5, 7], [1, 7], [4, 5],
      [2, 5], [], [1, 4], [1, 2], [], [2, 4, 5, 6], [2, 6], [1, 2, 4, 6], [4, 6], [4, 5], [1, 2],
      []] := by
  rw [confMus_theta]; decide

/-! ### Embeddings of frames -/

variable {V : Type*} [DecidableEq V]

/-- **An embedding of the frame pattern `F`** in `(w, T)`: frame vertices `v 0, …, v (k−1)` (distinct,
in `T`, adjacent exactly as in the pattern) and ports `p i` for the port vertices (in `T`, outside
`S`, adjacent to `v i`, distinct); every neighbour of `v i` is a frame vertex or the port of `v i`. -/
structure FrameEmb (F : FramePat) (w : Sym2 V → ℕ) (T : Finset V) (v p : ℕ → V) : Prop where
  vmem : ∀ i < F.k, v i ∈ T
  vinj : ∀ i < F.k, ∀ j < F.k, v i = v j → i = j
  adj : ∀ i < F.k, ∀ j < F.k, i ≠ j → (w s(v i, v j) ≠ 0 ↔ F.adjB i j = true)
  pmem : ∀ i ∈ F.port, p i ∈ T
  pout : ∀ i ∈ F.port, ∀ j < F.k, p i ≠ v j
  padj : ∀ i ∈ F.port, w s(v i, p i) ≠ 0
  pinj : ∀ i ∈ F.port, ∀ j ∈ F.port, p i = p j → i = j
  nbr : ∀ i < F.k, ∀ y ∈ nbrs w T (v i), (∃ j < F.k, y = v j) ∨ (i ∈ F.port ∧ y = p i)

/-- The adjacencies among the ports of an embedded frame are exactly the pairs listed in `A`
(pairs of port vertices of the pattern, in either orientation). -/
def PortAdj (F : FramePat) (w : Sym2 V → ℕ) (p : ℕ → V) (A : List (ℕ × ℕ)) : Prop :=
  ∀ i ∈ F.port, ∀ j ∈ F.port, i ≠ j → (w s(p i, p j) ≠ 0 ↔ (i, j) ∈ A ∨ (j, i) ∈ A)

/-- The six adjacencies among the ports of `θ(3,3,3)` possible at girth 6 (`proof.md` E3):
`q₁q₄, q₂q₅, q₁x₃, q₂x₀, q₄x₀, q₅x₃`. All six together close up the Heawood graph (`n = 14`). -/
def thetaPairs : List (ℕ × ℕ) := [(1, 4), (2, 5), (1, 7), (2, 6), (4, 6), (5, 7)]

/-- The vertex set `S` of an embedded frame. -/
def frameS (F : FramePat) (v : ℕ → V) : Finset V := (range F.k).image v

/-- The vertices `S ∪ W` covered by configuration `μ` of an embedded frame. -/
def frameU (F : FramePat) (v p : ℕ → V) (μ : ℕ) : Finset V :=
  frameS F v ∪ ((F.confL μ).map p).toFinset

/-! ### Specifications of the Boolean pattern functions -/

namespace FramePat

variable {F : FramePat}

theorem onE_iff {i x : ℕ} : F.onE i x = true ↔ (F.eAt i).1 = x ∨ (F.eAt i).2 = x := by
  simp [onE]

theorem joins_iff {i x y : ℕ} : F.joins i x y = true ↔
    ((F.eAt i).1 = x ∧ (F.eAt i).2 = y) ∨ ((F.eAt i).1 = y ∧ (F.eAt i).2 = x) := by
  simp [joins]

theorem adjB_iff {x y : ℕ} : F.adjB x y = true ↔ ∃ i < F.E.length, F.joins i x y = true := by
  simp [adjB]

theorem covB_iff {μ x : ℕ} :
    F.covB μ x = true ↔ ∃ i < F.E.length, μ.testBit i = true ∧ F.onE i x = true := by
  simp [covB]

theorem restAdj_iff {μ x y : ℕ} :
    F.restAdj μ x y = true ↔ ∃ i < F.E.length, μ.testBit i = false ∧ F.joins i x y = true := by
  simp [restAdj]

theorem degMu_eq {μ x : ℕ} : F.degMu μ x =
    ((Finset.range F.E.length).filter fun i => μ.testBit i = true ∧ F.onE i x = true).card := by
  rw [degMu, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  congr 1
  ext i
  simp

theorem forestB_iff {μ : ℕ} : F.forestB μ = true ↔ ∀ R ∈ (List.range F.k).sublists,
    R = [] ∨ ∃ x ∈ R, (R.filter (F.restAdj μ x)).length ≤ 1 := by
  simp [forestB]

theorem confOK_iff {μ : ℕ} : F.confOK μ = true ↔
    (∀ x < F.k, F.degMu μ x ≤ 1 ∧ (F.covB μ x = true ∨ x ∈ F.port)) ∧ F.forestB μ = true := by
  simp [confOK]

theorem mem_confMus {μ : ℕ} : μ ∈ F.confMus ↔ μ < 2 ^ F.E.length ∧ F.confOK μ = true := by
  simp [confMus]

theorem mem_confL {μ j : ℕ} : j ∈ F.confL μ ↔ j < F.k ∧ F.covB μ j = false := by
  simp [confL]

theorem confMus_nodup : F.confMus.Nodup := List.nodup_range.filter _

theorem wf_spec (h : F.wf = true) :
    (∀ i < F.E.length, (F.eAt i).1 < F.k ∧ (F.eAt i).2 < F.k ∧ (F.eAt i).1 ≠ (F.eAt i).2 ∧
      ∀ j < F.E.length, i = j ∨ F.joins j (F.eAt i).1 (F.eAt i).2 = false) ∧
      (∀ x ∈ F.port, x < F.k) ∧ F.port.Nodup := by
  have h' := h
  simp [wf] at h'
  obtain ⟨⟨h1, h2⟩, h3⟩ := h'
  exact ⟨fun i hi => ⟨(h1 i hi).1.1.1, (h1 i hi).1.1.2, (h1 i hi).1.2, (h1 i hi).2⟩, h2, h3⟩

end FramePat

/-! ### Bitmasks -/

/-- The bitmask of the indices `i < m` with `f i`. -/
def xpMask (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | m + 1 => xpMask f m ||| (if f m then 2 ^ m else 0)

theorem testBit_xpMask (f : ℕ → Bool) (m i : ℕ) :
    (xpMask f m).testBit i = (decide (i < m) && f i) := by
  induction m with
  | zero => simp [xpMask]
  | succ m ih =>
    rw [xpMask, Nat.testBit_or, ih]
    by_cases hm : f m
    · rw [if_pos hm, Nat.testBit_two_pow]
      by_cases him : i = m
      · subst him; simp [hm]
      · have : (decide (m = i)) = false := by simp [Ne.symm him]
        rw [this, Bool.or_false]
        congr 1
        simp only [decide_eq_decide]
        omega
    · rw [if_neg hm, Nat.zero_testBit, Bool.or_false]
      by_cases him : i = m
      · subst him; simp [hm]
      · congr 1
        simp only [decide_eq_decide]
        omega

theorem xpMask_lt (f : ℕ → Bool) (m : ℕ) : xpMask f m < 2 ^ m :=
  Nat.lt_pow_two_of_testBit _ fun i hi => by rw [testBit_xpMask]; simp; omega

/-! ### The bijection between configurations and pattern configurations -/

/-- The real edge of the `i`-th frame edge. -/
def frameEdge (F : FramePat) (v : ℕ → V) (i : ℕ) : Sym2 V := s(v (F.eAt i).1, v (F.eAt i).2)

/-- The port edge at `j`. -/
def portEdge (v p : ℕ → V) (j : ℕ) : Sym2 V := s(v j, p j)

/-- The configuration of the real graph given by the pattern configuration `μ`. -/
def embedConf (F : FramePat) (v p : ℕ → V) (μ : ℕ) : Finset (Sym2 V) :=
  ((range F.E.length).filter (fun i => μ.testBit i = true)).image (frameEdge F v) ∪
    ((F.port.toFinset).filter (fun j => F.covB μ j = false)).image (portEdge v p)

theorem mem_frameS {F : FramePat} {v : ℕ → V} {x : V} : x ∈ frameS F v ↔ ∃ i < F.k, v i = x := by
  simp [frameS]

theorem mem_embedConf {F : FramePat} {v p : ℕ → V} {μ : ℕ} {e : Sym2 V} :
    e ∈ embedConf F v p μ ↔ (∃ i < F.E.length, μ.testBit i = true ∧ frameEdge F v i = e) ∨
      (∃ j ∈ F.port, F.covB μ j = false ∧ portEdge v p j = e) := by
  simp [embedConf, and_assoc]

namespace FrameEmb

variable {F : FramePat} {w : Sym2 V → ℕ} {T : Finset V} {v p : ℕ → V}

section
variable (hF : F.wf = true) (hR : FrameEmb F w T v p)
include hF hR

theorem eAt_lt {i : ℕ} (hi : i < F.E.length) :
    (F.eAt i).1 < F.k ∧ (F.eAt i).2 < F.k ∧ (F.eAt i).1 ≠ (F.eAt i).2 :=
  ⟨((FramePat.wf_spec hF).1 i hi).1, ((FramePat.wf_spec hF).1 i hi).2.1,
    ((FramePat.wf_spec hF).1 i hi).2.2.1⟩

theorem port_lt {j : ℕ} (hj : j ∈ F.port) : j < F.k := (FramePat.wf_spec hF).2.1 j hj

theorem frameEdge_mem {i : ℕ} (hi : i < F.E.length) : frameEdge F v i ∈ edges w (frameS F v) := by
  obtain ⟨ha, hb, hab⟩ := eAt_lt hF hR hi
  refine mk_mem_edges.2 ⟨mem_frameS.2 ⟨_, ha, rfl⟩, mem_frameS.2 ⟨_, hb, rfl⟩, ?_,
    fun h => hab (hR.vinj _ ha _ hb h)⟩
  exact (hR.adj _ ha _ hb hab).2 (FramePat.adjB_iff.2 ⟨i, hi, FramePat.joins_iff.2 (Or.inl ⟨rfl, rfl⟩)⟩)

theorem frameS_subset : frameS F v ⊆ T := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := mem_frameS.1 hx
  exact hR.vmem i hi

theorem frameEdge_memT {i : ℕ} (hi : i < F.E.length) : frameEdge F v i ∈ edges w T :=
  edges_subset_of_subset (frameS_subset hF hR) (frameEdge_mem hF hR hi)

theorem portEdge_memT {j : ℕ} (hj : j ∈ F.port) : portEdge v p j ∈ edges w T :=
  mk_mem_edges.2 ⟨hR.vmem j (port_lt hF hR hj), hR.pmem j hj, hR.padj j hj,
    fun h => hR.pout j hj j (port_lt hF hR hj) h.symm⟩

theorem p_not_mem {j : ℕ} (hj : j ∈ F.port) : p j ∉ frameS F v := by
  intro h
  obtain ⟨i, hi, e⟩ := mem_frameS.1 h
  exact hR.pout j hj i hi e.symm

theorem frameEdge_inj {i i' : ℕ} (hi : i < F.E.length) (hi' : i' < F.E.length)
    (h : frameEdge F v i = frameEdge F v i') : i = i' := by
  obtain ⟨ha, hb, -⟩ := eAt_lt hF hR hi
  obtain ⟨ha', hb', -⟩ := eAt_lt hF hR hi'
  rcases ((FramePat.wf_spec hF).1 i' hi').2.2.2 i hi with e | hj
  · exact e.symm
  · exfalso
    rw [frameEdge, frameEdge, Sym2.eq_iff] at h
    have : F.joins i (F.eAt i').1 (F.eAt i').2 = true := by
      rw [FramePat.joins_iff]
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨hR.vinj _ ha _ ha' h1, hR.vinj _ hb _ hb' h2⟩
      · exact Or.inr ⟨hR.vinj _ ha _ hb' h1, hR.vinj _ hb _ ha' h2⟩
    rw [hj] at this
    exact Bool.false_ne_true this

theorem v_mem_frameEdge {i x : ℕ} (hi : i < F.E.length) (hx : x < F.k) :
    v x ∈ frameEdge F v i ↔ F.onE i x = true := by
  obtain ⟨ha, hb, -⟩ := eAt_lt hF hR hi
  rw [frameEdge, Sym2.mem_iff, FramePat.onE_iff]
  constructor
  · rintro (h | h)
    · exact Or.inl (hR.vinj _ ha _ hx h.symm)
    · exact Or.inr (hR.vinj _ hb _ hx h.symm)
  · rintro (h | h)
    · exact Or.inl (by rw [h])
    · exact Or.inr (by rw [h])

theorem frameEdge_eq_iff {i x y : ℕ} (hi : i < F.E.length) (hx : x < F.k) (hy : y < F.k) :
    frameEdge F v i = s(v x, v y) ↔ F.joins i x y = true := by
  obtain ⟨ha, hb, -⟩ := eAt_lt hF hR hi
  rw [frameEdge, Sym2.eq_iff, FramePat.joins_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨hR.vinj _ ha _ hx h1, hR.vinj _ hb _ hy h2⟩
    · exact Or.inr ⟨hR.vinj _ ha _ hy h1, hR.vinj _ hb _ hx h2⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨by rw [h1], by rw [h2]⟩
    · exact Or.inr ⟨by rw [h1], by rw [h2]⟩

theorem v_mem_portEdge {j x : ℕ} (hj : j ∈ F.port) (hx : x < F.k) :
    v x ∈ portEdge v p j ↔ x = j := by
  rw [portEdge, Sym2.mem_iff]
  constructor
  · rintro (h | h)
    · exact hR.vinj _ hx _ (port_lt hF hR hj) h
    · exact absurd h.symm (hR.pout j hj x hx)
  · rintro rfl; exact Or.inl rfl

theorem portEdge_inj {j j' : ℕ} (hj : j ∈ F.port) (hj' : j' ∈ F.port)
    (h : portEdge v p j = portEdge v p j') : j = j' := by
  have : v j ∈ portEdge v p j' := by rw [← h]; exact Sym2.mem_mk_left _ _
  exact (v_mem_portEdge hF hR hj' (port_lt hF hR hj)).1 this

theorem portEdge_not_mem {j : ℕ} (hj : j ∈ F.port) : portEdge v p j ∉ edges w (frameS F v) :=
  fun h => p_not_mem hF hR hj (edges_inside h (p j) (Sym2.mem_mk_right _ _))

theorem frameEdge_ne_portEdge {i j : ℕ} (hi : i < F.E.length) (hj : j ∈ F.port) :
    frameEdge F v i ≠ portEdge v p j := fun h =>
  portEdge_not_mem hF hR hj (h ▸ frameEdge_mem hF hR hi)

/-- The edges of `G[S]` are the frame edges. -/
theorem mem_edgesS {e : Sym2 V} :
    e ∈ edges w (frameS F v) ↔ ∃ i < F.E.length, frameEdge F v i = e := by
  constructor
  · intro he
    induction e using Sym2.ind with
    | h a b =>
      obtain ⟨ha, hb, hw, hab⟩ := mk_mem_edges.1 he
      obtain ⟨x, hx, rfl⟩ := mem_frameS.1 ha
      obtain ⟨y, hy, rfl⟩ := mem_frameS.1 hb
      have hxy : x ≠ y := fun h => hab (by rw [h])
      obtain ⟨i, hi, hj⟩ := FramePat.adjB_iff.1 ((hR.adj x hx y hy hxy).1 hw)
      exact ⟨i, hi, (frameEdge_eq_iff hF hR hi hx hy).2 hj⟩
  · rintro ⟨i, hi, rfl⟩
    exact frameEdge_mem hF hR hi

/-- The edges touching `S` are the frame edges and the port edges. -/
theorem mem_touchE {e : Sym2 V} : e ∈ touchE w T (frameS F v) ↔
    (∃ i < F.E.length, frameEdge F v i = e) ∨ (∃ j ∈ F.port, portEdge v p j = e) := by
  constructor
  · intro he
    obtain ⟨heT, z, hz, hze⟩ := mem_filter.1 he
    obtain ⟨x, hx, rfl⟩ := mem_frameS.1 hz
    have hother : e = s(v x, Sym2.Mem.other hze) := (Sym2.other_spec hze).symm
    have hyn : Sym2.Mem.other hze ∈ nbrs w T (v x) := by
      rw [hother] at heT
      obtain ⟨-, hyT, hw, hne⟩ := mk_mem_edges.1 heT
      exact mem_nbrs.2 ⟨Ne.symm hne, hyT, hw⟩
    rcases hR.nbr x hx _ hyn with ⟨j, hj, hyj⟩ | ⟨hxp, hyp⟩
    · left
      rw [hyj] at hother
      have hej := heT
      rw [hother] at hej
      obtain ⟨-, -, hw, hne⟩ := mk_mem_edges.1 hej
      have hxj : x ≠ j := fun h => hne (by rw [h])
      obtain ⟨i, hi, hji⟩ := FramePat.adjB_iff.1 ((hR.adj x hx j hj hxj).1 hw)
      exact ⟨i, hi, by rw [hother]; exact (frameEdge_eq_iff hF hR hi hx hj).2 hji⟩
    · right
      exact ⟨x, hxp, by rw [hother, hyp]; rfl⟩
  · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
    · refine mem_filter.2 ⟨frameEdge_memT hF hR hi, v (F.eAt i).1,
        mem_frameS.2 ⟨_, (eAt_lt hF hR hi).1, rfl⟩, Sym2.mem_mk_left _ _⟩
    · exact mem_filter.2 ⟨portEdge_memT hF hR hj, v j,
        mem_frameS.2 ⟨j, port_lt hF hR hj, rfl⟩, Sym2.mem_mk_left _ _⟩

/-- A frame edge lies in `embedConf μ` exactly when its bit is set. -/
theorem frameEdge_mem_embed {μ i : ℕ} (hi : i < F.E.length) :
    frameEdge F v i ∈ embedConf F v p μ ↔ μ.testBit i = true := by
  rw [mem_embedConf]
  constructor
  · rintro (⟨i', hi', hb, he⟩ | ⟨j, hj, -, he⟩)
    · rw [frameEdge_inj hF hR hi hi' he.symm]; exact hb
    · exact absurd he.symm (frameEdge_ne_portEdge hF hR hi hj)
  · intro hb; exact Or.inl ⟨i, hi, hb, rfl⟩

/-- **Pattern configurations give configurations.** -/
theorem isConf_embed {μ : ℕ} (hμ : μ ∈ F.confMus) :
    IsConf w T (frameS F v) (embedConf F v p μ) := by
  obtain ⟨-, hok⟩ := FramePat.mem_confMus.1 hμ
  obtain ⟨hloc, hfor⟩ := FramePat.confOK_iff.1 hok
  -- any two edges of `embedConf μ` sharing a vertex are equal
  have hmatch : ∀ x : V, ∀ e₁ ∈ embedConf F v p μ, ∀ e₂ ∈ embedConf F v p μ,
      x ∈ e₁ → x ∈ e₂ → e₁ = e₂ := by
    intro x e₁ he₁ e₂ he₂ hx₁ hx₂
    rcases mem_embedConf.1 he₁ with ⟨i₁, hi₁, hb₁, rfl⟩ | ⟨j₁, hj₁, hc₁, rfl⟩ <;>
    rcases mem_embedConf.1 he₂ with ⟨i₂, hi₂, hb₂, rfl⟩ | ⟨j₂, hj₂, hc₂, rfl⟩
    · -- two frame edges
      obtain ⟨ha₁, hb₁', -⟩ := eAt_lt hF hR hi₁
      have hy : ∃ y < F.k, x = v y ∧ F.onE i₁ y = true := by
        rcases Sym2.mem_iff.1 hx₁ with h | h
        · exact ⟨_, ha₁, h, FramePat.onE_iff.2 (Or.inl rfl)⟩
        · exact ⟨_, hb₁', h, FramePat.onE_iff.2 (Or.inr rfl)⟩
      obtain ⟨y, hy, rfl, ho₁⟩ := hy
      have ho₂ := (v_mem_frameEdge hF hR hi₂ hy).1 hx₂
      by_contra hne
      have hii : i₁ ≠ i₂ := fun h => hne (by rw [h])
      have h2 : 2 ≤ F.degMu μ y := by
        rw [FramePat.degMu_eq]
        have hsub : ({i₁, i₂} : Finset ℕ) ⊆
            (Finset.range F.E.length).filter fun i => μ.testBit i = true ∧ F.onE i y = true := by
          intro i hi
          simp only [mem_insert, mem_singleton] at hi
          rcases hi with rfl | rfl
          · exact mem_filter.2 ⟨mem_range.2 hi₁, hb₁, ho₁⟩
          · exact mem_filter.2 ⟨mem_range.2 hi₂, hb₂, ho₂⟩
        have := card_le_card hsub
        rwa [card_pair hii] at this
      have := (hloc y hy).1
      omega
    · -- a frame edge and a port edge
      exfalso
      obtain ⟨ha₁, hb₁', -⟩ := eAt_lt hF hR hi₁
      have hy : ∃ y < F.k, x = v y ∧ F.onE i₁ y = true := by
        rcases Sym2.mem_iff.1 hx₁ with h | h
        · exact ⟨_, ha₁, h, FramePat.onE_iff.2 (Or.inl rfl)⟩
        · exact ⟨_, hb₁', h, FramePat.onE_iff.2 (Or.inr rfl)⟩
      obtain ⟨y, hy, rfl, ho₁⟩ := hy
      have hyj := (v_mem_portEdge hF hR hj₂ hy).1 hx₂
      subst hyj
      have : F.covB μ y = true := FramePat.covB_iff.2 ⟨i₁, hi₁, hb₁, ho₁⟩
      rw [hc₂] at this
      exact Bool.false_ne_true this
    · exfalso
      obtain ⟨ha₂, hb₂', -⟩ := eAt_lt hF hR hi₂
      have hy : ∃ y < F.k, x = v y ∧ F.onE i₂ y = true := by
        rcases Sym2.mem_iff.1 hx₂ with h | h
        · exact ⟨_, ha₂, h, FramePat.onE_iff.2 (Or.inl rfl)⟩
        · exact ⟨_, hb₂', h, FramePat.onE_iff.2 (Or.inr rfl)⟩
      obtain ⟨y, hy, rfl, ho₂⟩ := hy
      have hyj := (v_mem_portEdge hF hR hj₁ hy).1 hx₁
      subst hyj
      have : F.covB μ y = true := FramePat.covB_iff.2 ⟨i₂, hi₂, hb₂, ho₂⟩
      rw [hc₁] at this
      exact Bool.false_ne_true this
    · -- two port edges
      rw [portEdge, Sym2.mem_iff] at hx₁ hx₂
      have hj₁k := port_lt hF hR hj₁
      have hj₂k := port_lt hF hR hj₂
      have : j₁ = j₂ := by
        rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h
        · exact hR.vinj _ hj₁k _ hj₂k h
        · exact absurd h.symm (hR.pout j₂ hj₂ j₁ hj₁k)
        · exact absurd h (hR.pout j₁ hj₁ j₂ hj₂k)
        · exact hR.pinj _ hj₁ _ hj₂ h
      rw [this]
  have hcard : ∀ x : V, (edgesAt (embedConf F v p μ) x).card ≤ 1 := fun x =>
    card_le_one.2 fun e₁ h₁ e₂ h₂ =>
      hmatch x e₁ (mem_edgesAt.1 h₁).1 e₂ (mem_edgesAt.1 h₂).1 (mem_edgesAt.1 h₁).2
        (mem_edgesAt.1 h₂).2
  refine ⟨?_, fun x _ => hcard x, ?_, ?_⟩
  · -- edges touch `S`
    intro e he
    rw [mem_touchE hF hR]
    rcases mem_embedConf.1 he with ⟨i, hi, -, rfl⟩ | ⟨j, hj, -, rfl⟩
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr ⟨j, hj, rfl⟩
  · -- every vertex of `S` is covered once
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_frameS.1 hx
    refine le_antisymm (hcard _) (card_pos.2 ?_)
    by_cases hc : F.covB μ y = true
    · obtain ⟨i, hi, hb, ho⟩ := FramePat.covB_iff.1 hc
      exact ⟨frameEdge F v i, mem_edgesAt.2 ⟨(frameEdge_mem_embed hF hR hi).2 hb,
        (v_mem_frameEdge hF hR hi hy).2 ho⟩⟩
    · have hport : y ∈ F.port := ((hloc y hy).2.resolve_left hc)
      refine ⟨portEdge v p y, mem_edgesAt.2 ⟨mem_embedConf.2 (Or.inr ⟨y, hport, ?_, rfl⟩),
        Sym2.mem_mk_left _ _⟩⟩
      simpa using hc
  · -- the rest is a forest
    intro R hR' hRne
    rw [mem_powerset] at hR'
    set R' := (List.range F.k).filter (fun i => decide (v i ∈ R)) with hR'def
    have hR'sub : R' ∈ (List.range F.k).sublists := List.mem_sublists.2 List.filter_sublist
    rcases (FramePat.forestB_iff.1 hfor) R' hR'sub with hnil | ⟨x, hxR', hxlen⟩
    · exfalso
      obtain ⟨r, hr⟩ := hRne
      obtain ⟨i, hi, rfl⟩ := mem_frameS.1 (hR' hr)
      have : i ∈ R' := List.mem_filter.2 ⟨List.mem_range.2 hi, by simpa using hr⟩
      rw [hnil] at this
      exact List.not_mem_nil this
    · obtain ⟨hxk, hxR⟩ := List.mem_filter.1 hxR'
      rw [List.mem_range] at hxk
      refine ⟨v x, by simpa using hxR, ?_⟩
      have hsub : R.filter (fun y => s(v x, y) ∈ edges w (frameS F v) \ embedConf F v p μ) ⊆
          (R'.filter (F.restAdj μ x)).toFinset.image v := by
        intro y hy
        obtain ⟨hyR, hyE⟩ := mem_filter.1 hy
        obtain ⟨hyS, hyP⟩ := mem_sdiff.1 hyE
        obtain ⟨j, hj, rfl⟩ := mem_frameS.1 (hR' hyR)
        obtain ⟨i, hi, hie⟩ := (mem_edgesS hF hR).1 hyS
        have hb : μ.testBit i = false := by
          cases hbt : μ.testBit i
          · rfl
          · exact absurd (hie ▸ (frameEdge_mem_embed hF hR hi).2 hbt) hyP
        have hjo : F.joins i x j = true := (frameEdge_eq_iff hF hR hi hxk hj).1 hie
        refine mem_image.2 ⟨j, List.mem_toFinset.2 (List.mem_filter.2 ⟨List.mem_filter.2
          ⟨List.mem_range.2 hj, by simpa using hyR⟩, FramePat.restAdj_iff.2 ⟨i, hi, hb, hjo⟩⟩), rfl⟩
      calc _ ≤ _ := card_le_card hsub
        _ ≤ (R'.filter (F.restAdj μ x)).toFinset.card := card_image_le
        _ ≤ (R'.filter (F.restAdj μ x)).length := List.toFinset_card_le _
        _ ≤ 1 := hxlen

/-- **Configurations come from pattern configurations.** -/
theorem exists_mu {P : Finset (Sym2 V)} (hP : IsConf w T (frameS F v) P) :
    xpMask (fun i => decide (frameEdge F v i ∈ P)) F.E.length ∈ F.confMus ∧
      embedConf F v p (xpMask (fun i => decide (frameEdge F v i ∈ P)) F.E.length) = P := by
  set μ := xpMask (fun i => decide (frameEdge F v i ∈ P)) F.E.length with hμdef
  have hbit : ∀ i < F.E.length, μ.testBit i = true ↔ frameEdge F v i ∈ P := by
    intro i hi
    rw [hμdef, testBit_xpMask]
    simp [hi]
  have hbit' : ∀ i < F.E.length, μ.testBit i = false ↔ frameEdge F v i ∉ P := by
    intro i hi
    rw [← hbit i hi]
    simp
  -- an edge of `P` at `v x` is a frame edge at `x` or the port edge at `x`
  have hPat : ∀ x < F.k, ∀ e ∈ P, v x ∈ e →
      (∃ i < F.E.length, frameEdge F v i = e ∧ F.onE i x = true) ∨
        (x ∈ F.port ∧ portEdge v p x = e) := by
    intro x hx e he hxe
    rcases (mem_touchE hF hR).1 (hP.sub he) with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
    · exact Or.inl ⟨i, hi, rfl, (v_mem_frameEdge hF hR hi hx).1 hxe⟩
    · have := (v_mem_portEdge hF hR hj hx).1 hxe
      subst this
      exact Or.inr ⟨hj, rfl⟩
  -- the port edge at a covered vertex is not in `P`
  have hport_not : ∀ j ∈ F.port, F.covB μ j = true → portEdge v p j ∉ P := by
    intro j hj hc hjP
    obtain ⟨i, hi, hb, ho⟩ := FramePat.covB_iff.1 hc
    have hiP := (hbit i hi).1 hb
    have hjk := port_lt hF hR hj
    have h2 : 2 ≤ (edgesAt P (v j)).card := by
      have hsub : ({frameEdge F v i, portEdge v p j} : Finset (Sym2 V)) ⊆ edgesAt P (v j) := by
        intro e he
        simp only [mem_insert, mem_singleton] at he
        rcases he with rfl | rfl
        · exact mem_edgesAt.2 ⟨hiP, (v_mem_frameEdge hF hR hi hjk).2 ho⟩
        · exact mem_edgesAt.2 ⟨hjP, Sym2.mem_mk_left _ _⟩
      have := card_le_card hsub
      rwa [card_pair (frameEdge_ne_portEdge hF hR hi hj)] at this
    have := hP.matching (v j) (hR.vmem j hjk)
    omega
  have hemb : embedConf F v p μ = P := by
    ext e
    rw [mem_embedConf]
    constructor
    · rintro (⟨i, hi, hb, rfl⟩ | ⟨j, hj, hc, rfl⟩)
      · exact (hbit i hi).1 hb
      · -- `j` uncovered: its edge in `P` is the port edge
        have hjk := port_lt hF hR hj
        obtain ⟨e, he⟩ := card_eq_one.1 (hP.cover (v j) (mem_frameS.2 ⟨j, hjk, rfl⟩))
        have heP : e ∈ edgesAt P (v j) := by rw [he]; exact mem_singleton_self e
        obtain ⟨heP', hje⟩ := mem_edgesAt.1 heP
        rcases hPat j hjk e heP' hje with ⟨i, hi, rfl, ho⟩ | ⟨-, rfl⟩
        · have : F.covB μ j = true := FramePat.covB_iff.2 ⟨i, hi, (hbit i hi).2 heP', ho⟩
          rw [hc] at this
          exact absurd this Bool.false_ne_true
        · exact heP'
    · intro he
      rcases (mem_touchE hF hR).1 (hP.sub he) with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
      · exact Or.inl ⟨i, hi, (hbit i hi).2 he, rfl⟩
      · refine Or.inr ⟨j, hj, ?_, rfl⟩
        cases hc : F.covB μ j
        · rfl
        · exact absurd he (hport_not j hj hc)
  refine ⟨FramePat.mem_confMus.2 ⟨xpMask_lt _ _, FramePat.confOK_iff.2 ⟨fun x hx => ⟨?_, ?_⟩, ?_⟩⟩,
    hemb⟩
  · -- `μ` is a matching at `x`
    rw [FramePat.degMu_eq]
    calc ((Finset.range F.E.length).filter fun i => μ.testBit i = true ∧ F.onE i x = true).card
        ≤ (edgesAt P (v x)).card := by
          refine card_le_card_of_injOn (frameEdge F v) (fun i hi => ?_) (fun i hi i' hi' h => ?_)
          · obtain ⟨hi1, hb, ho⟩ := mem_filter.1 (mem_coe.1 hi)
            rw [mem_range] at hi1
            exact mem_coe.2 (mem_edgesAt.2 ⟨(hbit i hi1).1 hb, (v_mem_frameEdge hF hR hi1 hx).2 ho⟩)
          · exact frameEdge_inj hF hR (mem_range.1 (mem_filter.1 (mem_coe.1 hi)).1)
              (mem_range.1 (mem_filter.1 (mem_coe.1 hi')).1) h
      _ ≤ 1 := hP.matching (v x) (hR.vmem x hx)
  · -- `x` is covered or has a port
    obtain ⟨e, he⟩ := card_eq_one.1 (hP.cover (v x) (mem_frameS.2 ⟨x, hx, rfl⟩))
    have heP : e ∈ edgesAt P (v x) := by rw [he]; exact mem_singleton_self e
    obtain ⟨heP', hxe⟩ := mem_edgesAt.1 heP
    rcases hPat x hx e heP' hxe with ⟨i, hi, rfl, ho⟩ | ⟨hxp, -⟩
    · exact Or.inl (FramePat.covB_iff.2 ⟨i, hi, (hbit i hi).2 heP', ho⟩)
    · exact Or.inr hxp
  · -- the rest of the pattern is a forest
    rw [FramePat.forestB_iff]
    intro R' hR'
    have hR'sub := List.mem_sublists.1 hR'
    have hR'nd : R'.Nodup := hR'sub.nodup List.nodup_range
    by_cases hnil : R' = []
    · exact Or.inl hnil
    right
    have hR'k : ∀ i ∈ R', i < F.k := fun i hi => List.mem_range.1 (hR'sub.subset hi)
    set R := R'.toFinset.image v with hRdef
    have hRS : R ∈ (frameS F v).powerset := by
      rw [mem_powerset]
      intro y hy
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hy
      exact mem_frameS.2 ⟨i, hR'k i (List.mem_toFinset.1 hi), rfl⟩
    have hRne : R.Nonempty := by
      obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil R' hnil
      exact ⟨v i, mem_image.2 ⟨i, List.mem_toFinset.2 hi, rfl⟩⟩
    obtain ⟨y, hyR, hylen⟩ := hP.forest R hRS hRne
    obtain ⟨x, hxR', rfl⟩ := mem_image.1 hyR
    rw [List.mem_toFinset] at hxR'
    have hxk := hR'k x hxR'
    refine ⟨x, hxR', ?_⟩
    rw [← List.toFinset_card_of_nodup (hR'nd.filter _)]
    calc (R'.filter (F.restAdj μ x)).toFinset.card
        ≤ (R.filter fun z => s(v x, z) ∈ edges w (frameS F v) \ P).card := by
          refine card_le_card_of_injOn v (fun j hj => ?_) (fun j hj j' hj' h => ?_)
          · obtain ⟨hjR', hra⟩ := List.mem_filter.1 (List.mem_toFinset.1 (mem_coe.1 hj))
            obtain ⟨i, hi, hb, hjo⟩ := FramePat.restAdj_iff.1 hra
            have hjk := hR'k j hjR'
            have hie := (frameEdge_eq_iff hF hR hi hxk hjk).2 hjo
            refine mem_coe.2 (mem_filter.2 ⟨mem_image.2 ⟨j, List.mem_toFinset.2 hjR', rfl⟩, ?_⟩)
            rw [← hie]
            exact mem_sdiff.2 ⟨frameEdge_mem hF hR hi, (hbit' i hi).1 hb⟩
          · have hj1 := (List.mem_filter.1 (List.mem_toFinset.1 (mem_coe.1 hj))).1
            have hj2 := (List.mem_filter.1 (List.mem_toFinset.1 (mem_coe.1 hj'))).1
            exact hR.vinj _ (hR'k j hj1) _ (hR'k j' hj2) h
      _ ≤ 1 := hylen

/-- `embedConf` is injective on the pattern configurations. -/
theorem embed_injOn {μ₁ μ₂ : ℕ} (h₁ : μ₁ ∈ F.confMus) (h₂ : μ₂ ∈ F.confMus)
    (h : embedConf F v p μ₁ = embedConf F v p μ₂) : μ₁ = μ₂ := by
  have hl₁ := (FramePat.mem_confMus.1 h₁).1
  have hl₂ := (FramePat.mem_confMus.1 h₂).1
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < F.E.length
  · have e₁ := frameEdge_mem_embed (p := p) hF hR (μ := μ₁) hi
    have e₂ := frameEdge_mem_embed (p := p) hF hR (μ := μ₂) hi
    rw [h] at e₁
    cases hb₁ : μ₁.testBit i <;> cases hb₂ : μ₂.testBit i <;> simp_all
  · push_neg at hi
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hl₁ (Nat.pow_le_pow_right (by norm_num) hi)),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hl₂ (Nat.pow_le_pow_right (by norm_num) hi))]

/-- The vertices covered by `embedConf μ` are `S ∪ p(L)`. -/
theorem confCov_embed {μ : ℕ} (hμ : μ ∈ F.confMus) :
    confCov T (embedConf F v p μ) = frameU F v p μ := by
  have hC := isConf_embed hF hR (p := p) hμ
  obtain ⟨-, hok⟩ := FramePat.mem_confMus.1 hμ
  obtain ⟨hloc, -⟩ := FramePat.confOK_iff.1 hok
  ext x
  rw [frameU, mem_union, List.mem_toFinset, List.mem_map]
  constructor
  · intro hx
    obtain ⟨-, e, he, hxe⟩ := mem_filter.1 hx
    rcases mem_embedConf.1 he with ⟨i, hi, -, rfl⟩ | ⟨j, hj, hc, rfl⟩
    · obtain ⟨ha, hb, -⟩ := eAt_lt hF hR hi
      left
      rcases Sym2.mem_iff.1 hxe with rfl | rfl
      · exact mem_frameS.2 ⟨_, ha, rfl⟩
      · exact mem_frameS.2 ⟨_, hb, rfl⟩
    · rcases Sym2.mem_iff.1 hxe with rfl | rfl
      · exact Or.inl (mem_frameS.2 ⟨j, port_lt hF hR hj, rfl⟩)
      · exact Or.inr ⟨j, FramePat.mem_confL.2 ⟨port_lt hF hR hj, hc⟩, rfl⟩
  · rintro (hx | ⟨j, hj, rfl⟩)
    · obtain ⟨e, he⟩ := card_eq_one.1 (hC.cover x hx)
      have heP : e ∈ edgesAt (embedConf F v p μ) x := by rw [he]; exact mem_singleton_self e
      exact mem_filter.2 ⟨frameS_subset hF hR hx, e, (mem_edgesAt.1 heP).1, (mem_edgesAt.1 heP).2⟩
    · obtain ⟨hjk, hc⟩ := FramePat.mem_confL.1 hj
      have hjp : j ∈ F.port := (hloc j hjk).2.resolve_left (by simp [hc])
      exact mem_filter.2 ⟨hR.pmem j hjp, portEdge v p j,
        mem_embedConf.2 (Or.inr ⟨j, hjp, hc, rfl⟩), Sym2.mem_mk_right _ _⟩

end

/-- The configurations of an embedded frame are the images of the pattern configurations. -/
theorem confSet_eq (hF : F.wf = true) (hR : FrameEmb F w T v p) :
    confSet w T (frameS F v) = F.confMus.toFinset.image (embedConf F v p) := by
  ext P
  rw [mem_confSet, mem_image]
  constructor
  · intro hP
    obtain ⟨h1, h2⟩ := exists_mu hF hR hP
    exact ⟨_, List.mem_toFinset.2 h1, h2⟩
  · rintro ⟨μ, hμ, rfl⟩
    exact isConf_embed hF hR (List.mem_toFinset.1 hμ)

end FrameEmb

/-- **The expansion sum of an embedded frame is an explicit list sum** over the frame's
configurations: `expSum w T S = ∑_{μ ∈ F.confMus} pm(T \ (S ∪ p(F.confL μ)))`. -/
theorem expSum_frame {F : FramePat} (hF : F.wf = true) {w : Sym2 V → ℕ} {T : Finset V}
    {v p : ℕ → V} (hR : FrameEmb F w T v p) :
    expSum w T (frameS F v) = (F.confMus.map fun μ => pm w (T \ frameU F v p μ)).sum := by
  rw [expSum, FrameEmb.confSet_eq hF hR, sum_image (fun μ₁ h₁ μ₂ h₂ h =>
    FrameEmb.embed_injOn hF hR (List.mem_toFinset.1 h₁) (List.mem_toFinset.1 h₂) h),
    ← List.sum_toFinset _ FramePat.confMus_nodup]
  refine sum_congr rfl fun μ hμ => ?_
  rw [FrameEmb.confCov_embed hF hR (List.mem_toFinset.1 hμ)]

end Eppstein
