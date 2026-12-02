import EppsteinGirth7
import EppsteinTotalIso

/-!
# The base case `n = 16` of Theorem E (Milestone 9)

PLAN §4.6 and `../runs/lean_support/n16_base.py`: every 3-edge-connected simple cubic graph of girth
at least 5 on 16 vertices has at most `2^5 = 32` Hamilton cycles (`base16`). No enumeration of cubic
graphs is used.

*Proof.* Take any edge `uv`. Then `h(G) ≤ pm(G) = pm(G − uv) + pm(G − u − v)` (`hcTot_le_pm`,
`pm_eq_del_add`), and both graphs lie in `𝒢₅` (as in Corollary D6).
* `G − uv` is not isomorphic to a member of `E*`. Theorem B\* gives `4·pm³ ≤ 2^15`, so
  `pm(G − uv) ≤ 20`.
  * If `G − u − v` is not a member either, `4·pm³ ≤ 2^12` gives `pm(G − u − v) ≤ 10`, so `h ≤ 30`.
  * Otherwise it is a member of order 14 with 19 edges: member 20 or 21 of `MSBStar`
    (`members14B`), with `pm = 11` and `12`. So `h ≤ 32`.
* `G − uv` is a member of order 16 with 23 edges: member 27, 28 or 34 (`members16B`). The
  isomorphism maps the two vertices of degree 2 of the member onto `u, v`.
  * 34: its two vertices of degree 2 are adjacent, but `u ≁ v` in `G − uv` (`not_iso34B`).
  * 28: its two vertices of degree 2 are joined by a path of length 3, which closes a 4-cycle with
    `uv`; impossible at girth 5 (`not_iso28B`).
  * 27: `G` is member 27 plus the edge joining its two vertices of degree 2 (`iso27B_MK`). This is
    the Möbius–Kantor graph `GP(8,3)` (`memMK`), with `pm = 33`. Its spokes form a perfect matching
    whose complement is two 8-cycles, so `h ≤ pm − 1 = 32` (`hcTot_add_one_le_pmB`,
    `hcTot_memMK_le`). In fact `h = 6` (n16_base.py).

**Computation.** The values of `pm` come from `pmRecB`, a recursive evaluator (expansion at the
lowest vertex, as in M5's `pmStep`, without a table), proved equal to `pm` (`pmRecB_spec`). Every
check is kernel `decide`; there is no `native_decide` here.
-/

set_option linter.unusedSectionVars false

namespace Eppstein

open Finset

namespace Cl

/-! ### A recursive `pm` evaluator -/

/-- `pm` of a member graph restricted to the vertex set `mask`: recursive expansion at the lowest
vertex (the step of `pmStep`, without a table). `nb` holds the neighbour masks; `k` is fuel. -/
def pmRecB (nb : Array ℕ) (n : ℕ) : ℕ → ℕ → ℕ
  | 0, mask => if mask = 0 then 1 else 0
  | k + 1, mask =>
    if mask = 0 then 1 else
      let x := lowBit mask n
      let rest := mask ^^^ 2 ^ x
      let cand := rest &&& nb.getD x 0
      sumRange (fun y => if cand.testBit y then pmRecB nb n k (rest ^^^ 2 ^ y) else 0) n

theorem card_finsetOf_posB {n mask : ℕ} (h0 : mask ≠ 0) (hm : mask < 2 ^ n) :
    0 < (finsetOf n mask).card := by
  obtain ⟨hx, hxn, -⟩ := lowBit_spec h0 hm
  exact card_pos.2 ⟨⟨lowBit mask n, hxn⟩, mem_finsetOf.2 hx⟩

/-- **The evaluator is correct**: with fuel `k` at least half the size of `mask`, it computes `pm`
of the member restricted to `mask`. -/
theorem pmRecB_spec (M : Mem) {nb : Array ℕ} (hnb : ∀ x < M.n, nb.getD x 0 = M.nbMask x) :
    ∀ (k mask : ℕ), mask < 2 ^ M.n → (finsetOf M.n mask).card ≤ 2 * k →
      pmRecB nb M.n k mask = pmM M mask := by
  intro k
  induction k with
  | zero =>
    intro mask hm hc
    have h0 : mask = 0 := by
      by_contra h0
      have := card_finsetOf_posB h0 hm
      omega
    subst h0
    simp [pmRecB, pmM, finsetOf_zero, pm_empty']
  | succ k ih =>
    intro mask hm hc
    by_cases h0 : mask = 0
    · subst h0
      simp [pmRecB, pmM, finsetOf_zero, pm_empty']
    have hTv : ∀ j < 2 ^ M.n,
        ((List.range (2 ^ M.n)).map (pmM M)).toArray.getD j 0 = pmM M j :=
      fun j hj => toArray_getD_map_range _ hj
    rw [← pmStep_spec M hnb hm (fun j hj => hTv j (hj.trans hm))]
    obtain ⟨hx, hxn, -⟩ := lowBit_spec h0 hm
    simp only [pmRecB, pmStep, if_neg h0]
    generalize lowBit mask M.n = x at hx hxn ⊢
    rw [sumRange_eq, sumRange_eq]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hc' : ((mask ^^^ 2 ^ x) &&& nb.getD x 0).testBit y = true
    · rw [if_pos hc', if_pos hc']
      rw [Nat.testBit_and, Bool.and_eq_true] at hc'
      obtain ⟨hy1, hy2⟩ := hc'
      rw [hnb x hxn, M.testBit_nbMask, Bool.and_eq_true, decide_eq_true_eq] at hy2
      have hyn := hy2.1
      have hpow : ∀ z < M.n, 2 ^ z < 2 ^ M.n := fun z hz => Nat.pow_lt_pow_right (by norm_num) hz
      have hr : mask ^^^ 2 ^ x < 2 ^ M.n := Nat.xor_lt_two_pow hm (hpow x hxn)
      have hr' : mask ^^^ 2 ^ x ^^^ 2 ^ y < 2 ^ M.n := Nat.xor_lt_two_pow hr (hpow y hyn)
      rw [hTv _ hr']
      refine ih _ hr' ?_
      have hxm : (⟨x, hxn⟩ : Fin M.n) ∈ finsetOf M.n mask := mem_finsetOf.2 hx
      have hym : (⟨y, hyn⟩ : Fin M.n) ∈ (finsetOf M.n mask).erase ⟨x, hxn⟩ := by
        rw [← finsetOf_xor hxn hx]; exact mem_finsetOf.2 hy1
      rw [finsetOf_xor hyn hy1, finsetOf_xor hxn hx, card_erase_of_mem hym,
        card_erase_of_mem hxm]
      omega
    · rw [if_neg hc', if_neg hc']

/-- `pm` of a whole member graph by the evaluator. -/
theorem pm_memW_evalB (M : Mem) {nb : Array ℕ} (hnb : ∀ x < M.n, nb.getD x 0 = M.nbMask x) :
    pm (M.w M.n) univ = pmRecB nb M.n M.n (2 ^ M.n - 1) := by
  have hlt : 2 ^ M.n - 1 < 2 ^ M.n := by
    have : 0 < 2 ^ M.n := pow_pos (by norm_num) _
    omega
  rw [pmRecB_spec M hnb M.n _ hlt (by rw [finsetOf_full, card_univ, Fintype.card_fin]; omega),
    pmM, finsetOf_full]

/-! ### Member graphs -/

/-- Member graphs are simple. -/
theorem isSimpleMG_memWB (M : Mem) (k : ℕ) (S : Finset (Fin k)) : IsSimpleMG (M.w k) S := by
  intro p hp
  have h0 := (mem_edges.1 hp).2.1
  induction p using Sym2.ind with
  | h i j =>
    rw [Mem.w_apply] at h0 ⊢
    split_ifs at h0 ⊢ with h
    · rfl
    · exact absurd rfl h0

/-- A member graph all of whose degrees are 3 is cubic. -/
theorem isCubicMG_memWB (M : Mem) {k : ℕ} (hk : M.n = k) (h : ∀ i < M.n, M.deg i = 3) :
    IsCubicMG (M.w k) (univ : Finset (Fin k)) := by
  subst hk
  refine ⟨fun v _ => ?_, fun p hp => by rw [isSimpleMG_memWB M M.n univ p hp]; norm_num⟩
  rw [deg_eq_sum_nbrs, sum_congr rfl fun t ht => w_eq_one_of_nbrs (isSimpleMG_memWB M M.n univ)
    (mem_univ v) ht, sum_const, smul_eq_mul, mul_one]
  have := Mem.deg_eq_card M v.2
  rw [h v.1 v.2] at this
  exact this.symm

/-- Only the edge list matters for the member graph. -/
theorem Mem.w_congrB {M M' : Mem} (h : M.edges = M'.edges) (k : ℕ) : M.w k = M'.w k := by
  obtain ⟨n, E⟩ := M
  obtain ⟨n', E'⟩ := M'
  simp only at h
  subst h
  rfl

theorem Mem.degSum_eqB (M : Mem) {k : ℕ} (hk : M.n = k) :
    M.degSum = 2 * (Eppstein.edges (M.w k) (univ : Finset (Fin k))).card := by
  subst hk
  exact M.degSum_eq

theorem Mem.deg_eq_cardB (M : Mem) {k : ℕ} (hk : M.n = k) (i : Fin k) :
    M.deg i.1 = (nbrs (M.w k) (univ : Finset (Fin k)) i).card := by
  subst hk
  exact M.deg_eq_card i.2

/-! ### The five members of `E*` that can occur, and the Möbius–Kantor graph -/

/-- Member 20 of `MSBStar` (order 14, 19 edges). -/
def mem20B : Mem := ⟨14, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (2, 7), (3, 8), (3, 9),
  (4, 10), (4, 12), (5, 11), (5, 13), (6, 10), (6, 13), (7, 12), (8, 11), (8, 12), (9, 13)]⟩

/-- Member 21 of `MSBStar` (order 14, 19 edges). -/
def mem21B : Mem := ⟨14, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (2, 7), (3, 8), (3, 9),
  (4, 10), (4, 12), (5, 11), (5, 13), (6, 10), (7, 12), (7, 13), (8, 11), (8, 12), (9, 13)]⟩

/-- Member 27 of `MSBStar` (order 16, 23 edges; degree 2 at 0 and 11). -/
def mem27B : Mem := ⟨16, [(0, 1), (0, 9), (1, 12), (1, 13), (2, 3), (2, 4), (2, 5), (3, 6), (3, 7),
  (4, 8), (4, 9), (5, 10), (5, 11), (6, 12), (6, 14), (7, 13), (7, 15), (8, 12), (8, 15), (9, 14),
  (10, 13), (10, 14), (11, 15)]⟩

/-- Member 28 of `MSBStar` (order 16, 23 edges; degree 2 at 0 and 8). -/
def mem28B : Mem := ⟨16, [(0, 1), (0, 11), (1, 12), (1, 13), (2, 3), (2, 4), (2, 5), (3, 6), (3, 7),
  (4, 8), (4, 9), (5, 10), (5, 11), (6, 12), (6, 14), (7, 13), (7, 15), (8, 12), (9, 14), (9, 15),
  (10, 13), (10, 14), (11, 15)]⟩

/-- Member 34 of `MSBStar` (order 16, 23 edges; degree 2 at 0 and 1). -/
def mem34B : Mem := ⟨16, [(0, 1), (0, 11), (1, 12), (2, 3), (2, 4), (2, 5), (3, 6), (3, 7), (4, 8),
  (4, 9), (5, 10), (5, 11), (6, 12), (6, 13), (7, 14), (7, 15), (8, 12), (8, 14), (9, 13), (9, 15),
  (10, 13), (10, 14), (11, 15)]⟩

/-- Member 27 plus the edge `0 – 11`: the Möbius–Kantor graph `GP(8,3)`. -/
def memMK : Mem := ⟨16, [(0, 1), (0, 9), (0, 11), (1, 12), (1, 13), (2, 3), (2, 4), (2, 5), (3, 6),
  (3, 7), (4, 8), (4, 9), (5, 10), (5, 11), (6, 12), (6, 14), (7, 13), (7, 15), (8, 12), (8, 15),
  (9, 14), (10, 13), (10, 14), (11, 15)]⟩

def nb20B : Array ℕ := #[14, 49, 193, 769, 5122, 10242, 9220, 4100, 6152, 8200, 80, 288, 400, 608]

def nb21B : Array ℕ := #[14, 49, 193, 769, 5122, 10242, 1028, 12292, 6152, 8200, 80, 288, 400, 672]

def nbMK : Array ℕ := #[2562, 12289, 56, 196, 772, 3076, 20488, 40968, 36880, 16401, 24608, 32801,
  322, 1154, 1600, 2432]

theorem nb20B_ok : ∀ x < mem20B.n, nb20B.getD x 0 = mem20B.nbMask x := by decide

theorem nb21B_ok : ∀ x < mem21B.n, nb21B.getD x 0 = mem21B.nbMask x := by decide

theorem nbMK_ok : ∀ x < memMK.n, nbMK.getD x 0 = memMK.nbMask x := by decide

/-- `pm` of member 20 is 11. -/
theorem pm_mem20B : pm (mem20B.w 14) univ = 11 := by
  show pm (mem20B.w mem20B.n) univ = 11
  rw [pm_memW_evalB mem20B nb20B_ok]
  decide

/-- `pm` of member 21 is 12. -/
theorem pm_mem21B : pm (mem21B.w 14) univ = 12 := by
  show pm (mem21B.w mem21B.n) univ = 12
  rw [pm_memW_evalB mem21B nb21B_ok]
  decide

/-- `pm` of the Möbius–Kantor graph is 33. -/
theorem pm_memMK : pm (memMK.w 16) univ = 33 := by
  show pm (memMK.w memMK.n) univ = 33
  rw [pm_memW_evalB memMK nbMK_ok]
  decide

set_option maxRecDepth 10000 in
/-- **The members of order 16 with 23 edges** are 27, 28 and 34. -/
theorem members16B : ∀ M ∈ MSBStar, M.n = 16 → M.degSum = 46 →
    M.edges = mem27B.edges ∨ M.edges = mem28B.edges ∨ M.edges = mem34B.edges := by
  decide

set_option maxRecDepth 10000 in
/-- **The members of order 14 with 19 edges** are 20 and 21. -/
theorem members14B : ∀ M ∈ MSBStar, M.n = 14 → M.degSum = 38 →
    M.edges = mem20B.edges ∨ M.edges = mem21B.edges := by
  decide

theorem deg27B : mem27B.deg 0 = 2 ∧ mem27B.deg 11 = 2 := by decide

theorem deg28B : mem28B.deg 0 = 2 ∧ mem28B.deg 8 = 2 := by decide

theorem deg34B : mem34B.deg 0 = 2 ∧ mem34B.deg 1 = 2 := by decide

theorem adj28B : mem28B.adjB 0 1 = true ∧ mem28B.adjB 1 12 = true ∧ mem28B.adjB 12 8 = true := by
  decide

theorem adj34B : mem34B.adjB 0 1 = true := by decide

theorem adjMK_eq : ∀ a b : Fin 16, memMK.adjB a.1 b.1 =
    (mem27B.adjB a.1 b.1 || ((a.1 == 0 && b.1 == 11) || (a.1 == 11 && b.1 == 0))) := by
  decide

theorem adjMK_false : ∀ a b : Fin 16, ¬((a = 0 ∧ b = 11) ∨ (a = 11 ∧ b = 0)) →
    ((a.1 == 0 && b.1 == 11) || (a.1 == 11 && b.1 == 0)) = false := by
  decide

theorem degMK : ∀ i < memMK.n, memMK.deg i = 3 := by decide

/-! ### The Möbius–Kantor graph has at most 32 Hamilton cycles -/

/-- **A perfect matching that contains every edge of a cut** is not the complement of a Hamilton
cycle; so `h(G) + 1 ≤ pm(G)`. -/
theorem hcTot_add_one_le_pmB {V : Type*} [DecidableEq V] {w : Sym2 V → ℕ} {S : Finset V}
    (hG : IsCubicMG w S) (hs : IsSimpleMG w S) {K : Finset V} (hK : K ⊆ S) {a b : V}
    (ha : a ∈ K) (hb : b ∈ S) (hbK : b ∉ K) {D : Finset (Sym2 V)} (hD : IsPM w S D)
    (hcr : cross K (edges w S) ⊆ D) : hcTot w S + 1 ≤ pm w S := by
  have hDm : D ∈ pmSet w S := mem_filter.2 ⟨mem_powerset.2 hD.1, hD⟩
  have hle : (hcSet w S).card ≤ ((pmSet w S).erase D).card := by
    refine card_le_card_of_injOn (fun C => edges w S \ C) (fun C hC => ?_)
      (fun C₁ hC₁ C₂ hC₂ h => ?_)
    · have hC := mem_hcSet.1 (mem_coe.1 hC)
      have hpm := isPM_compl_hc hG hs hC
      refine mem_coe.2 (mem_erase.2 ⟨fun hE => ?_, mem_filter.2 ⟨mem_powerset.2 hpm.1, hpm⟩⟩)
      have h2 := hC.two_le_cross hK ha hb hbK
      have h0 : cross K C = ∅ := by
        apply eq_empty_of_forall_not_mem
        intro p hp
        obtain ⟨hpC, hpK⟩ := mem_cross.1 hp
        have hpD : p ∈ D := hcr (mem_cross.2 ⟨hC.subset hpC, hpK⟩)
        rw [← hE] at hpD
        exact (mem_sdiff.1 hpD).2 hpC
      rw [h0, card_empty] at h2
      omega
    · have h1 := (mem_hcSet.1 (mem_coe.1 hC₁)).subset
      have h2 := (mem_hcSet.1 (mem_coe.1 hC₂)).subset
      simp only at h
      rw [← sdiff_sdiff_eq_self h1, ← sdiff_sdiff_eq_self h2, h]
  rw [card_erase_of_mem hDm] at hle
  have hpos : 0 < (pmSet w S).card := card_pos.2 ⟨D, hDm⟩
  rw [hcTot_eq_card_of_simple hs, pm]
  omega

/-- The spokes of `GP(8,3)`. -/
def dMK : Finset (Sym2 (Fin 16)) :=
  {s(0, 1), s(2, 3), s(4, 9), s(5, 11), s(6, 12), s(7, 13), s(8, 15), s(10, 14)}

/-- One of the two 8-cycles left by the spokes. -/
def kMK : Finset (Fin 16) := {0, 3, 6, 7, 9, 11, 14, 15}

theorem isPM_dMK : IsPM (memMK.w 16) univ dMK := by
  unfold IsPM
  decide

theorem cross_kMK : cross kMK (edges (memMK.w 16) univ) ⊆ dMK := by
  decide

/-- **`h(GP(8,3)) ≤ 32`**: `pm = 33`, and the spokes are not the complement of a Hamilton cycle. -/
theorem hcTot_memMK_le : hcTot (memMK.w 16) univ ≤ 32 := by
  have := hcTot_add_one_le_pmB (isCubicMG_memWB memMK (k := 16) rfl degMK) (isSimpleMG_memWB memMK 16 univ)
    (subset_univ kMK) (a := (0 : Fin 16)) (by decide) (mem_univ (1 : Fin 16)) (by decide) isPM_dMK
    cross_kMK
  rw [pm_memMK] at this
  omega

end Cl

/-! ### The base case -/

open Cl

section Base16

variable {V : Type*} [DecidableEq V] {w : Sym2 V → ℕ} {T : Finset V} {u v : V}

theorem delEdge_ne_zero_impB {e p : Sym2 V} (h : delEdge w e p ≠ 0) : w p ≠ 0 := by
  unfold delEdge at h
  split_ifs at h
  · exact absurd rfl h
  · exact h

theorem delEdge_of_neB {e p : Sym2 V} (h : p ≠ e) : delEdge w e p = w p := by
  unfold delEdge
  rw [if_neg h]

theorem mem_nbrs_delEdgeB {S : Finset V} {x y z t : V} :
    t ∈ nbrs (delEdge w s(x, y)) S z ↔ t ∈ nbrs w S z ∧ s(z, t) ≠ s(x, y) := by
  simp only [mem_nbrs, delEdge]
  constructor
  · rintro ⟨h1, h2, h3⟩
    by_cases h : s(z, t) = s(x, y)
    · rw [if_pos h] at h3; exact absurd rfl h3
    · rw [if_neg h] at h3; exact ⟨⟨h1, h2, h3⟩, h⟩
  · rintro ⟨⟨h1, h2, h3⟩, h⟩
    exact ⟨h1, h2, by rw [if_neg h]; exact h3⟩

/-- Two vertices of `{u, v}` that are distinct span the pair `uv`. -/
theorem sym2_eq_of_mem_pairB {x y : V} (hx : x = u ∨ x = v) (hy : y = u ∨ y = v) (hxy : x ≠ y) :
    s(x, y) = s(u, v) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact absurd rfl hxy
  · rfl
  · exact Sym2.eq_swap
  · exact absurd rfl hxy

/-- In `G − uv`, a vertex that comes from a vertex of degree 2 of the member is `u` or `v`. -/
theorem mem_uv_of_deg2B {k : ℕ} {M : Mem} (hk : M.n = k) {f : Fin k → V}
    (hf : IsoOn f (M.w k) univ (delEdge w s(u, v)) T)
    (hdeg : ∀ x ∈ T, (nbrs (delEdge w s(u, v)) T x).card = if x = u ∨ x = v then 2 else 3)
    (i : Fin k) (hi : M.deg i.1 = 2) : f i = u ∨ f i = v := by
  have h1 := hf.card_nbrs (mem_univ i)
  rw [← Mem.deg_eq_cardB M hk i, hi, hdeg _ (hf.mem_of_mem (mem_univ i))] at h1
  split_ifs at h1 with h
  · exact h
  · omega

/-- **Member 34 cannot occur**: its two vertices of degree 2 are adjacent. -/
theorem not_iso34B {f : Fin 16 → V} (hf : IsoOn f (mem34B.w 16) univ (delEdge w s(u, v)) T)
    (hdeg : ∀ x ∈ T, (nbrs (delEdge w s(u, v)) T x).card = if x = u ∨ x = v then 2 else 3) :
    False := by
  have h0 := mem_uv_of_deg2B (M := mem34B) (k := 16) rfl hf hdeg 0 deg34B.1
  have h1 := mem_uv_of_deg2B (M := mem34B) (k := 16) rfl hf hdeg 1 deg34B.2
  have hne : f 0 ≠ f 1 := hf.ne_of_ne (mem_univ _) (mem_univ _) (by decide)
  have he := sym2_eq_of_mem_pairB h0 h1 hne
  have := (hf.adj 0 (mem_univ _) 1 (mem_univ _) (by decide)).1
    ((Mem.w_ne_zero mem34B 16 0 1).2 adj34B)
  rw [he] at this
  exact this (by simp [delEdge])

/-- **Member 28 cannot occur**: its two vertices of degree 2 are joined by a path of length 3,
which closes a 4-cycle with `uv`. -/
theorem not_iso28B (hg : GirthGe 5 w T) (huv : w s(u, v) ≠ 0) {f : Fin 16 → V}
    (hf : IsoOn f (mem28B.w 16) univ (delEdge w s(u, v)) T)
    (hdeg : ∀ x ∈ T, (nbrs (delEdge w s(u, v)) T x).card = if x = u ∨ x = v then 2 else 3) :
    False := by
  have h0 := mem_uv_of_deg2B (M := mem28B) (k := 16) rfl hf hdeg 0 deg28B.1
  have h8 := mem_uv_of_deg2B (M := mem28B) (k := 16) rfl hf hdeg 8 deg28B.2
  have hne : ∀ i j : Fin 16, i ≠ j → f i ≠ f j := fun i j h =>
    hf.ne_of_ne (mem_univ _) (mem_univ _) h
  have he := sym2_eq_of_mem_pairB h8 h0 (hne 8 0 (by decide))
  have hadj : ∀ i j : Fin 16, i ≠ j → mem28B.adjB i.1 j.1 = true → GAdj w T (f i) (f j) := by
    intro i j hij h
    refine ⟨hf.mem_of_mem (mem_univ _), hf.mem_of_mem (mem_univ _), hne i j hij,
      delEdge_ne_zero_impB ((hf.adj i (mem_univ _) j (mem_univ _) hij).1
        ((Mem.w_ne_zero mem28B 16 i j).2 h))⟩
  have h80 : GAdj w T (f 8) (f 0) :=
    ⟨hf.mem_of_mem (mem_univ _), hf.mem_of_mem (mem_univ _), hne 8 0 (by decide), by rw [he]; exact huv⟩
  exact hg.no4 le_rfl (hadj 0 1 (by decide) adj28B.1) (hadj 1 12 (by decide) adj28B.2.1)
    (hadj 12 8 (by decide) adj28B.2.2) h80 (hne 0 12 (by decide)) (hne 1 8 (by decide))

/-- **Member 27**: `G` is the Möbius–Kantor graph. -/
theorem iso27B_MK (huv : w s(u, v) ≠ 0) {f : Fin 16 → V}
    (hf : IsoOn f (mem27B.w 16) univ (delEdge w s(u, v)) T)
    (hdeg : ∀ x ∈ T, (nbrs (delEdge w s(u, v)) T x).card = if x = u ∨ x = v then 2 else 3) :
    IsoOn f (memMK.w 16) univ w T := by
  have h0 := mem_uv_of_deg2B (M := mem27B) (k := 16) rfl hf hdeg 0 deg27B.1
  have h11 := mem_uv_of_deg2B (M := mem27B) (k := 16) rfl hf hdeg 11 deg27B.2
  have hne : ∀ i j : Fin 16, i ≠ j → f i ≠ f j := fun i j h =>
    hf.ne_of_ne (mem_univ _) (mem_univ _) h
  have he := sym2_eq_of_mem_pairB h0 h11 (hne 0 11 (by decide))
  refine ⟨hf.inj, hf.image, fun a _ b _ hab => ?_⟩
  by_cases hnew : (a = 0 ∧ b = 11) ∨ (a = 11 ∧ b = 0)
  · have hl : memMK.w 16 s(a, b) ≠ 0 := by
      rcases hnew with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have hr : w s(f a, f b) ≠ 0 := by
      rcases hnew with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [he]; exact huv
      · rw [Sym2.eq_swap, he]; exact huv
    exact ⟨fun _ => hr, fun _ => hl⟩
  · have hne' : s(f a, f b) ≠ s(u, v) := by
      rw [← he]
      intro h
      rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have := hf.inj a (mem_univ _) 0 (mem_univ _) h1
        have := hf.inj b (mem_univ _) 11 (mem_univ _) h2
        exact hnew (Or.inl ⟨by assumption, by assumption⟩)
      · have := hf.inj a (mem_univ _) 11 (mem_univ _) h1
        have := hf.inj b (mem_univ _) 0 (mem_univ _) h2
        exact hnew (Or.inr ⟨by assumption, by assumption⟩)
    have key := hf.adj a (mem_univ _) b (mem_univ _) hab
    rw [delEdge_of_neB hne'] at key
    rw [← key, Mem.w_ne_zero, Mem.w_ne_zero, adjMK_eq a b, adjMK_false a b hnew, Bool.or_false]

/-- **The base case `n = 16`** (PLAN §4.6): a 3-edge-connected simple cubic graph of girth at
least 5 on 16 vertices has at most 32 Hamilton cycles. -/
theorem base16 (hG : IsCubicMG w T) (hs : IsSimpleMG w T) (hec : EC3 w T) (hg : GirthGe 5 w T)
    (hn : T.card = 16) : hcTot w T ≤ 32 := by
  obtain ⟨u, hu⟩ : T.Nonempty := card_pos.1 (by omega)
  have h3 : ∀ x ∈ T, (nbrs w T x).card = 3 := fun x hx => card_nbrs_of_simple hG hs hx
  obtain ⟨v, hv⟩ : (nbrs w T u).Nonempty := card_pos.1 (by rw [h3 u hu]; norm_num)
  have hvT := mem_S_of_nbrs hv
  have huv : u ≠ v := Ne.symm (ne_of_nbrs hv)
  have he : s(u, v) ∈ edges w T := mem_edges_of_nbrs hu hv
  have hwuv : w s(u, v) ≠ 0 := w_ne_zero_of_nbrs hv
  have hE : 2 * (edges w T).card = 3 * T.card := by
    rw [← sum_card_nbrs, sum_congr rfl h3, sum_const, smul_eq_mul, mul_comm]
  -- `G − uv`
  have hvu : u ∈ nbrs w T v := mem_nbrs_symm hu hv
  have hdeg₁ : ∀ x ∈ T, (nbrs (delEdge w s(u, v)) T x).card =
      if x = u ∨ x = v then 2 else 3 := by
    intro x hx
    by_cases hxu : x = u
    · subst hxu
      have : nbrs (delEdge w s(x, v)) T x = (nbrs w T x).erase v := by
        ext t
        rw [mem_nbrs_delEdgeB, Finset.mem_erase, and_comm]
        apply and_congr_left'
        exact ⟨fun h e => h (by rw [e]), fun h e => h (Sym2.congr_right.1 e)⟩
      rw [this, Finset.card_erase_of_mem hv, h3 x hx, if_pos (Or.inl rfl)]
    by_cases hxv : x = v
    · subst hxv
      have : nbrs (delEdge w s(u, x)) T x = (nbrs w T x).erase u := by
        ext t
        rw [mem_nbrs_delEdgeB, Finset.mem_erase, and_comm]
        apply and_congr_left'
        constructor
        · intro h e; apply h; rw [e, Sym2.eq_swap]
        · intro h e; apply h; rw [Sym2.eq_swap] at e; exact Sym2.congr_left.1 e
      rw [this, Finset.card_erase_of_mem hvu, h3 x hx, if_pos (Or.inr rfl)]
    · have : nbrs (delEdge w s(u, v)) T x = nbrs w T x := by
        ext t
        rw [mem_nbrs_delEdgeB]
        refine ⟨fun h => h.1, fun h => ⟨h, fun e => ?_⟩⟩
        rcases Sym2.eq_iff.1 e with ⟨e1, -⟩ | ⟨e1, -⟩
        · exact hxu e1
        · exact hxv e1
      rw [this, h3 x hx, if_neg (by tauto)]
  have hconn₁ : GConn (delEdge w s(u, v)) T := by
    refine ⟨⟨u, hu⟩, fun a ha b hb => ?_⟩
    refine (isConnMG_del hec s(u, v) a ha b hb).mono fun x y hxy => ?_
    obtain ⟨hx, hy, hw, hne⟩ := mk_mem_edges.1 hxy
    exact ⟨hx, hy, hne, hw⟩
  have hcls₁ : InClass 5 (delEdge w s(u, v)) T := by
    refine ⟨hconn₁, fun x hx => ?_, hg.of_delEdge _, ⟨u, hu, ?_⟩⟩
    · rw [hdeg₁ x hx]; split_ifs <;> norm_num
    · rw [hdeg₁ u hu, if_pos (Or.inl rfl)]
  have hcardE₁ : (edges (delEdge w s(u, v)) T).card = 23 := by
    have : edges (delEdge w s(u, v)) T = (edges w T).erase s(u, v) := by
      ext p; rw [mem_edges_delEdge, Finset.mem_erase, and_comm]
    rw [this, card_erase_of_mem he]
    omega
  -- `G − u − v`
  have hS₂ : (T.erase u).erase v ⊆ T := (erase_subset _ _).trans (erase_subset _ _)
  have hcard₂ : ((T.erase u).erase v).card = 14 := by
    rw [card_erase_of_mem (mem_erase.2 ⟨Ne.symm huv, hvT⟩), card_erase_of_mem hu]
    omega
  obtain ⟨a₁, ha₁⟩ : ((nbrs w T u).erase v).Nonempty :=
    card_pos.1 (by rw [card_erase_of_mem hv, h3 u hu]; norm_num)
  obtain ⟨ha₁v, ha₁u⟩ := mem_erase.1 ha₁
  have ha₁T := mem_S_of_nbrs ha₁u
  have ha₁S : a₁ ∈ ((T.erase u).erase v) := mem_erase.2 ⟨ha₁v, mem_erase.2 ⟨ne_of_nbrs ha₁u, ha₁T⟩⟩
  have hcls₂ : InClass 5 w ((T.erase u).erase v) := by
    refine ⟨conn_del2 hG hs hec hu hv (by omega), fun x hx => ?_, hg.mono hS₂, ⟨a₁, ha₁S, ?_⟩⟩
    · exact (card_le_card (nbrs_subset_of_subset hS₂ x)).trans (h3 x (hS₂ hx)).le
    · have hsub : nbrs w ((T.erase u).erase v) a₁ ⊆ (nbrs w T a₁).erase u := by
        intro t ht
        obtain ⟨h1, h2, h3'⟩ := mem_nbrs.1 ht
        obtain ⟨-, h2'⟩ := mem_erase.1 h2
        obtain ⟨htu, htT⟩ := mem_erase.1 h2'
        exact mem_erase.2 ⟨htu, mem_nbrs.2 ⟨h1, htT, h3'⟩⟩
      refine (card_le_card hsub).trans ?_
      rw [card_erase_of_mem (mem_nbrs_symm hu ha₁u), h3 a₁ ha₁T]
  have hcardE₂ : (edges w ((T.erase u).erase v)).card = 19 := by
    have e1 := card_edges_erase (w := w) hu
    have e2 := card_edges_erase (w := w) (S := T.erase u) (mem_erase.2 ⟨Ne.symm huv, hvT⟩)
    have hnv : (nbrs w (T.erase u) v).card = 2 := by
      rw [nbrs_erase_eq, card_erase_of_mem hvu, h3 v hvT]
    rw [h3 u hu] at e1
    rw [hnv] at e2
    omega
  -- `h ≤ pm(G − uv) + pm(G − u − v)`
  have hsplit := pm_eq_del_add (w := w) hu hv
  have hle := hcTot_le_pm hG hs
  by_cases hx₁ : IsoExc (memL MSBStar) (delEdge w s(u, v)) T
  · -- `G − uv` is member 27, 28 or 34
    obtain ⟨k, wM, hwM, f, hf⟩ := hx₁
    obtain ⟨M, hM, hMk, rfl⟩ := mem_memL hwM
    have hk : k = 16 := by
      have := hf.card_eq
      rw [card_univ, Fintype.card_fin, hn] at this
      omega
    subst hk
    have hds : M.degSum = 46 := by
      rw [Mem.degSum_eqB M hMk, ← hf.card_edges, hcardE₁]
    rcases members16B M hM hMk hds with hM' | hM' | hM'
    · rw [Mem.w_congrB hM'] at hf
      rw [(iso27B_MK hwuv hf hdeg₁).hcTot_eq hs (isSimpleMG_memWB memMK 16 univ)]
      exact hcTot_memMK_le
    · rw [Mem.w_congrB hM'] at hf
      exact (not_iso28B hg hwuv hf hdeg₁).elim
    · rw [Mem.w_congrB hM'] at hf
      exact (not_iso34B hf hdeg₁).elim
  · -- Theorem B* for `G − uv`
    have hb₁ := (phi_le_invAlphaSq_iff T).1 (thmBStar _ T hcls₁ hx₁)
    rw [hcardE₁, hn] at hb₁
    norm_num at hb₁
    have hp₁ : pm (delEdge w s(u, v)) T ≤ 20 := by
      rcases Nat.lt_or_ge (pm (delEdge w s(u, v)) T) 21 with h | h
      · omega
      · have := Nat.pow_le_pow_left h 3
        norm_num at this
        omega
    by_cases hx₂ : IsoExc (memL MSBStar) w ((T.erase u).erase v)
    · -- `G − u − v` is member 20 or 21
      obtain ⟨k, wM, hwM, f, hf⟩ := hx₂
      obtain ⟨M, hM, hMk, rfl⟩ := mem_memL hwM
      have hk : k = 14 := by
        have := hf.card_eq
        rw [card_univ, Fintype.card_fin, hcard₂] at this
        omega
      subst hk
      have hds : M.degSum = 38 := by
        rw [Mem.degSum_eqB M hMk, ← hf.card_edges, hcardE₂]
      have hp₂ : pm w ((T.erase u).erase v) ≤ 12 := by
        rw [hf.pm_eq]
        rcases members14B M hM hMk hds with hM' | hM'
        · rw [Mem.w_congrB hM', pm_mem20B]; norm_num
        · rw [Mem.w_congrB hM', pm_mem21B]
      omega
    · have hb₂ := (phi_le_invAlphaSq_iff ((T.erase u).erase v)).1 (thmBStar w ((T.erase u).erase v) hcls₂ hx₂)
      rw [hcardE₂, hcard₂] at hb₂
      norm_num at hb₂
      have hp₂ : pm w ((T.erase u).erase v) ≤ 10 := by
        rcases Nat.lt_or_ge (pm w ((T.erase u).erase v)) 11 with h | h
        · omega
        · have := Nat.pow_le_pow_left h 3
          norm_num at this
          omega
      omega

end Base16

end Eppstein
