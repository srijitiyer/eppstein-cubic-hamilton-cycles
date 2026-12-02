import EppsteinClosureGlue

/-!
# The closure checker: the bad-child decomposition of a real graph (Milestone 5)

Let `H = (w, S)` realize a pattern `P` (`Realizes`) and let the child `S \ T` be bad: all of its
components are isomorphic to members of `MS` (`Bad (IsoExc (memL MS))`). Then `H` determines the
data the check enumerates (`exists_decomp`, structure `Decomp`):
* the partition of the stubs by the component of their far end, in normal form `a`
  (`a s` = the least stub with the same component);
* for each block (representative `ρ`, `a ρ = ρ`) its component `K ρ`, a member index `kOf ρ`
  and an isomorphism `E ρ` from the member onto `K ρ`;
* the placement `q s`: the far end of stub `s` is `E (a s) (q s)`.

From the decomposition:
* **the leaf identity** (`leafH_eq_prod`): `leafH U = ∏_ρ vEnt ρ U`, the product of the members'
  interface-vector entries;
* **the vector entries** (`vecOf_getD`): the computed vector `vecOf` of a block has these entries;
* **the counts** (`card_S_eq`, `two_mul_card_edges_eq`): `|S| = r + ∑_ρ n_ρ` and
  `2e(H) = cdegSum + 2m + ∑_ρ degSum_ρ`.
-/

set_option linter.unusedSectionVars false

namespace Eppstein

namespace Cl

open Finset Classical

variable {V : Type*} [DecidableEq V]

/-! ### The exceptional list of a member list -/

/-- The members of `MS` of order `n`, as graphs on `Fin n`. -/
def memL (MS : List Mem) (n : ℕ) : List (Sym2 (Fin n) → ℕ) :=
  (MS.filter fun M => M.n == n).map fun M => M.w n

theorem getD_eq_getElem' {α : Type} [Inhabited α] {L : List α} {k : ℕ} (hk : k < L.length) :
    L.getD k default = L[k] := by
  simp [List.getD_eq_getElem?_getD, hk]

/-- An isomorphism from a listed member gives membership of the exceptional list. -/
theorem isoExc_of_member {V' : Type*} [DecidableEq V'] {MS : List Mem} {k : ℕ}
    (hk : k < MS.length) {f : Fin (MS.getD k default).n → V'} {w : Sym2 V' → ℕ}
    {S : Finset V'} (h : IsoOn f ((MS.getD k default).w (MS.getD k default).n) Finset.univ w S) :
    IsoExc (memL MS) w S := by
  refine ⟨_, _, ?_, f, h⟩
  simp only [memL, List.mem_map, List.mem_filter, beq_iff_eq]
  exact ⟨MS.getD k default, ⟨by rw [getD_eq_getElem' hk]; exact List.getElem_mem hk, rfl⟩, rfl⟩

/-- A member of the exceptional list, with its index and an isomorphism given on `ℕ`. -/
theorem exists_member_of_isoExc {MS : List Mem} {w : Sym2 V → ℕ} {K : Finset V}
    (hK : K.Nonempty) (h : IsoExc (memL MS) w K) :
    ∃ k < MS.length, ∃ E : ℕ → V, IsoOn (fun i : Fin (MS.getD k default).n => E i.1)
      ((MS.getD k default).w (MS.getD k default).n) Finset.univ w K := by
  obtain ⟨n, wM, hwM, e, he⟩ := h
  simp only [memL, List.mem_map, List.mem_filter, beq_iff_eq] at hwM
  obtain ⟨M, ⟨hM, hMn⟩, rfl⟩ := hwM
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hM
  subst hMn
  obtain ⟨v₀, -⟩ := hK
  refine ⟨k, hk, fun i => if h : i < MS[k].n then e ⟨i, h⟩ else v₀, ?_⟩
  rw [getD_eq_getElem' hk]
  have : (fun i : Fin MS[k].n => if h : i.1 < MS[k].n then e ⟨i.1, h⟩ else v₀) = e := by
    funext i; simp [i.2]
  rw [this]
  exact he

/-! ### The decomposition -/

/-- The representatives of the blocks. -/
def repsF (P : Pat) (a : ℕ → ℕ) : Finset ℕ := (Finset.range P.m).filter fun s => a s = s

theorem mem_repsF {P : Pat} {a : ℕ → ℕ} {ρ : ℕ} : ρ ∈ repsF P a ↔ ρ < P.m ∧ a ρ = ρ := by
  simp [repsF]

/-- **The bad-child decomposition** of `H` relative to the pattern `P`. -/
structure Decomp (MS : List Mem) (P : Pat) (w : Sym2 V → ℕ) (S : Finset V) (c t : ℕ → V)
    (a kOf q : ℕ → ℕ) (K : ℕ → Finset V) (E : ℕ → ℕ → V) : Prop where
  real : Realizes P w S c t
  a_le : ∀ s < P.m, a s ≤ s
  a_idem : ∀ s < P.m, a (a s) = a s
  k_lt : ∀ ρ < P.m, a ρ = ρ → kOf ρ < MS.length
  iso : ∀ ρ < P.m, a ρ = ρ → IsoOn (fun i : Fin (MS.getD (kOf ρ) default).n => E ρ i.1)
    ((MS.getD (kOf ρ) default).w (MS.getD (kOf ρ) default).n) Finset.univ w (K ρ)
  cover : S \ coreSet P c = (repsF P a).biUnion K
  disj : ∀ ρ < P.m, ∀ ρ' < P.m, a ρ = ρ → a ρ' = ρ' → ρ ≠ ρ' → Disjoint (K ρ) (K ρ')
  noedge : ∀ ρ < P.m, ∀ ρ' < P.m, a ρ = ρ → a ρ' = ρ' → ρ ≠ ρ' →
    ∀ x ∈ K ρ, ∀ y ∈ K ρ', w s(x, y) = 0
  q_lt : ∀ s < P.m, q s < (MS.getD (kOf (a s)) default).n
  t_eq : ∀ s < P.m, t s = E (a s) (q s)

variable {MS : List Mem} {P : Pat} {w : Sym2 V → ℕ} {S : Finset V} {c t : ℕ → V}

/-- **Existence of the decomposition** for a connected `H` with a bad child. -/
theorem exists_decomp (hR : Realizes P w S c t) (hconn : GConn w S) (hr : 0 < P.r)
    (hbad : Bad (IsoExc (memL MS)) w (S \ coreSet P c)) :
    ∃ a kOf q K E, Decomp MS P w S c t a kOf q K E := by
  set X := S \ coreSet P c with hX
  set comp : ℕ → Finset V := fun s => compOf w X (t s) with hcompdef
  have hcomp : ∀ s < P.m, comp s ∈ comps w X := fun s hs => mem_comps.2 ⟨t s, hR.t_mem s hs, rfl⟩
  have hex : ∀ s, ∃ s', comp s' = comp s := fun s => ⟨s, rfl⟩
  set a : ℕ → ℕ := fun s => Nat.find (hex s) with hadef
  have ha_spec : ∀ s, comp (a s) = comp s := fun s => Nat.find_spec (hex s)
  have ha_le : ∀ s, a s ≤ s := fun s => Nat.find_min' (hex s) rfl
  have ha_eq : ∀ s s', comp s = comp s' → a s = a s' := by
    intro s s' e
    exact le_antisymm (Nat.find_min' (hex s) (by rw [ha_spec, e]))
      (Nat.find_min' (hex s') (by rw [ha_spec, e]))
  have ha_iff : ∀ s s', a s = a s' ↔ comp s = comp s' := fun s s' =>
    ⟨fun e => by rw [← ha_spec s, e, ha_spec], ha_eq s s'⟩
  have ha_idem : ∀ s, a (a s) = a s := fun s => (ha_iff _ _).2 (ha_spec s)
  have hmemb : ∀ ρ, ∃ k, ∃ E : ℕ → V, (ρ < P.m ∧ a ρ = ρ) → (k < MS.length ∧
      IsoOn (fun i : Fin (MS.getD k default).n => E i.1)
        ((MS.getD k default).w (MS.getD k default).n) Finset.univ w (comp ρ)) := by
    intro ρ
    by_cases h : ρ < P.m ∧ a ρ = ρ
    · obtain ⟨k, hk, E, hE⟩ := exists_member_of_isoExc
        ⟨t ρ, self_mem_compOf (hR.t_mem ρ h.1)⟩ (hbad _ (hcomp ρ h.1))
      exact ⟨k, E, fun _ => ⟨hk, hE⟩⟩
    · exact ⟨0, fun _ => c 0, fun h' => absurd h' h⟩
  choose kOf E hkE using hmemb
  have hq : ∀ s, ∃ i, s < P.m → (i < (MS.getD (kOf (a s)) default).n ∧ E (a s) i = t s) := by
    intro s
    by_cases hs : s < P.m
    · have hρ : a s < P.m ∧ a (a s) = a s := ⟨lt_of_le_of_lt (ha_le s) hs, ha_idem s⟩
      obtain ⟨-, hE⟩ := hkE (a s) hρ
      have : t s ∈ comp (a s) := by rw [ha_spec]; exact self_mem_compOf (hR.t_mem s hs)
      obtain ⟨i, -, hi⟩ := hE.exists_pre this
      exact ⟨i.1, fun _ => ⟨i.2, hi⟩⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose q hq using hq
  have hne : ∀ ρ < P.m, ∀ ρ' < P.m, a ρ = ρ → a ρ' = ρ' → ρ ≠ ρ' → comp ρ ≠ comp ρ' :=
    fun ρ _ ρ' _ h1 h2 hne e => hne (by rw [← h1, ← h2]; exact ha_eq _ _ e)
  refine ⟨a, kOf, q, comp, E, hR, fun s _ => ha_le s, fun s _ => ha_idem s,
    fun ρ hρ h => (hkE ρ ⟨hρ, h⟩).1, fun ρ hρ h => (hkE ρ ⟨hρ, h⟩).2, ?_,
    fun ρ hρ ρ' hρ' h1 h2 hn => comps_disjoint (hcomp ρ hρ) (hcomp ρ' hρ') (hne ρ hρ ρ' hρ' h1 h2 hn),
    fun ρ hρ ρ' hρ' h1 h2 hn => comps_noEdge (hcomp ρ hρ) (hcomp ρ' hρ') (hne ρ hρ ρ' hρ' h1 h2 hn),
    fun s hs => (hq s hs).1, fun s hs => (hq s hs).2.symm⟩
  ext v
  rw [Finset.mem_biUnion]
  constructor
  · intro hv
    have hK : compOf w X v ∈ comps w X := mem_comps.2 ⟨v, hv, rfl⟩
    obtain ⟨v', hv', u, hu, hadj⟩ := comp_adj_core hconn hR.coreSet_sub
      (Realizes.coreSet_nonempty hr) hK
    obtain ⟨u₀, hu₀, rfl⟩ := Finset.mem_image.1 hu
    have hv'X : v' ∈ X := compOf_subset v hv'
    have hw : w s(c u₀, v') ≠ 0 := by rw [Sym2.eq_swap]; exact hadj.2.2.2
    obtain ⟨s, hs, -, rfl⟩ := hR.t_cover u₀ (Finset.mem_range.1 hu₀) v' hv'X hw
    refine ⟨a s, mem_repsF.2 ⟨lt_of_le_of_lt (ha_le s) hs, ha_idem s⟩, ?_⟩
    rw [ha_spec]
    have e : compOf w X v = compOf w X (t s) := eq_compOf_of_mem_comps hK hv'
    show v ∈ compOf w X (t s)
    rw [← e]
    exact self_mem_compOf hv
  · rintro ⟨ρ, -, hv⟩
    exact compOf_subset _ hv

namespace Decomp

variable {a kOf q : ℕ → ℕ} {K : ℕ → Finset V} {E : ℕ → ℕ → V}

/-- The member of block `ρ`. -/
abbrev mem (MS : List Mem) (kOf : ℕ → ℕ) (ρ : ℕ) : Mem := MS.getD (kOf ρ) default

theorem a_lt (D : Decomp MS P w S c t a kOf q K E) {s : ℕ} (hs : s < P.m) : a s < P.m :=
  lt_of_le_of_lt (D.a_le s hs) hs

theorem a_rep (D : Decomp MS P w S c t a kOf q K E) {s : ℕ} (hs : s < P.m) :
    a s ∈ repsF P a := mem_repsF.2 ⟨D.a_lt hs, D.a_idem s hs⟩

theorem E_mem (D : Decomp MS P w S c t a kOf q K E) {ρ i : ℕ} (hρ : ρ ∈ repsF P a)
    (hi : i < (mem MS kOf ρ).n) : E ρ i ∈ K ρ := by
  have := (D.iso ρ (mem_repsF.1 hρ).1 (mem_repsF.1 hρ).2).mem_of_mem
    (a := ⟨i, hi⟩) (Finset.mem_univ _)
  exact this

theorem K_sub (D : Decomp MS P w S c t a kOf q K E) {ρ : ℕ} (hρ : ρ ∈ repsF P a) :
    K ρ ⊆ S \ coreSet P c := by
  rw [D.cover]
  exact Finset.subset_biUnion_of_mem K hρ

theorem E_X (D : Decomp MS P w S c t a kOf q K E) {ρ i : ℕ} (hρ : ρ ∈ repsF P a)
    (hi : i < (mem MS kOf ρ).n) : E ρ i ∈ S \ coreSet P c := D.K_sub hρ (D.E_mem hρ hi)

/-- Vertices of the blocks determine block and index. -/
theorem E_eq (D : Decomp MS P w S c t a kOf q K E) {ρ ρ' i j : ℕ} (hρ : ρ ∈ repsF P a)
    (hρ' : ρ' ∈ repsF P a) (hi : i < (mem MS kOf ρ).n) (hj : j < (mem MS kOf ρ').n)
    (e : E ρ i = E ρ' j) : ρ = ρ' ∧ i = j := by
  have hρρ' : ρ = ρ' := by
    by_contra hne
    obtain ⟨h1, h2⟩ := mem_repsF.1 hρ
    obtain ⟨h1', h2'⟩ := mem_repsF.1 hρ'
    exact Finset.disjoint_left.1 (D.disj ρ h1 ρ' h1' h2 h2' hne) (D.E_mem hρ hi)
      (e ▸ D.E_mem hρ' hj)
  subst hρρ'
  refine ⟨rfl, ?_⟩
  have := (D.iso ρ (mem_repsF.1 hρ).1 (mem_repsF.1 hρ).2).inj ⟨i, hi⟩ (Finset.mem_univ _)
    ⟨j, hj⟩ (Finset.mem_univ _) e
  exact congrArg Fin.val this

theorem q_lt' (D : Decomp MS P w S c t a kOf q K E) {s : ℕ} (hs : s < P.m) :
    q s < (mem MS kOf (a s)).n := D.q_lt s hs

/-- Two stubs have the same end iff same block and same placement. -/
theorem t_eq_iff (D : Decomp MS P w S c t a kOf q K E) {s s' : ℕ} (hs : s < P.m)
    (hs' : s' < P.m) : t s = t s' ↔ a s = a s' ∧ q s = q s' := by
  rw [D.t_eq s hs, D.t_eq s' hs']
  constructor
  · exact D.E_eq (D.a_rep hs) (D.a_rep hs') (D.q_lt s hs) (D.q_lt s' hs')
  · rintro ⟨h1, h2⟩; rw [h1, h2]

/-- The end of stub `s` is in block `ρ` at `i` iff `a s = ρ` and `q s = i`. -/
theorem t_eq_E_iff (D : Decomp MS P w S c t a kOf q K E) {s ρ i : ℕ} (hs : s < P.m)
    (hρ : ρ ∈ repsF P a) (hi : i < (mem MS kOf ρ).n) : t s = E ρ i ↔ a s = ρ ∧ q s = i := by
  rw [D.t_eq s hs]
  constructor
  · exact D.E_eq (D.a_rep hs) hρ (D.q_lt s hs) hi
  · rintro ⟨h1, h2⟩; rw [h1, h2]

/-- Every vertex of a block is `E ρ i`. -/
theorem exists_E (D : Decomp MS P w S c t a kOf q K E) {ρ : ℕ} (hρ : ρ ∈ repsF P a) {v : V}
    (hv : v ∈ K ρ) : ∃ i < (mem MS kOf ρ).n, E ρ i = v := by
  obtain ⟨i, -, hi⟩ := (D.iso ρ (mem_repsF.1 hρ).1 (mem_repsF.1 hρ).2).exists_pre hv
  exact ⟨i.1, i.2, hi⟩

/-- **Congruence**: the decomposition depends only on the values on stubs and representatives. -/
theorem congr (D : Decomp MS P w S c t a kOf q K E) {a' kOf' q' : ℕ → ℕ}
    (ha : ∀ s < P.m, a' s = a s) (hk : ∀ s < P.m, a s = s → kOf' s = kOf s)
    (hq : ∀ s < P.m, q' s = q s) : Decomp MS P w S c t a' kOf' q' K E := by
  have hreps : repsF P a' = repsF P a := by
    ext s; simp only [mem_repsF]
    constructor
    · rintro ⟨hs, h⟩; exact ⟨hs, by rw [← ha s hs]; exact h⟩
    · rintro ⟨hs, h⟩; exact ⟨hs, by rw [ha s hs]; exact h⟩
  have hrep' : ∀ ρ < P.m, a' ρ = ρ → a ρ = ρ := fun ρ hρ h => by rw [← ha ρ hρ]; exact h
  refine ⟨D.real, fun s hs => by rw [ha s hs]; exact D.a_le s hs, fun s hs => ?_,
    fun ρ hρ h => by rw [hk ρ hρ (hrep' ρ hρ h)]; exact D.k_lt ρ hρ (hrep' ρ hρ h),
    fun ρ hρ h => by rw [hk ρ hρ (hrep' ρ hρ h)]; exact D.iso ρ hρ (hrep' ρ hρ h),
    by rw [hreps]; exact D.cover,
    fun ρ hρ ρ' hρ' h1 h2 hn => D.disj ρ hρ ρ' hρ' (hrep' ρ hρ h1) (hrep' ρ' hρ' h2) hn,
    fun ρ hρ ρ' hρ' h1 h2 hn => D.noedge ρ hρ ρ' hρ' (hrep' ρ hρ h1) (hrep' ρ' hρ' h2) hn,
    fun s hs => ?_, fun s hs => ?_⟩
  · rw [ha s hs, ha _ (D.a_lt hs)]; exact D.a_idem s hs
  · rw [hq s hs, ha s hs, hk _ (D.a_lt hs) (D.a_idem s hs)]; exact D.q_lt s hs
  · rw [hq s hs, ha s hs]; exact D.t_eq s hs

end Decomp

/-! ### The leaf identity -/

/-- The stubs of block `ρ` in `U` end at distinct vertices of the member. -/
def QInj (P : Pat) (a q : ℕ → ℕ) (ρ U : ℕ) : Prop :=
  ∀ s < P.m, ∀ s' < P.m, a s = ρ → a s' = ρ → U.testBit s = true → U.testBit s' = true →
    q s = q s' → s = s'

/-- The member vertices used by the stubs of block `ρ` in `U`. -/
def qSet (P : Pat) (a q : ℕ → ℕ) (n ρ U : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => ∃ s < P.m, a s = ρ ∧ U.testBit s = true ∧ q s = i.1

/-- The interface-vector entry of block `ρ` at the stub mask `U`. -/
noncomputable def vEnt (MS : List Mem) (P : Pat) (a kOf q : ℕ → ℕ) (ρ U : ℕ) : ℕ :=
  if QInj P a q ρ U then
    pm ((MS.getD (kOf ρ) default).w (MS.getD (kOf ρ) default).n)
      (Finset.univ \ qSet P a q (MS.getD (kOf ρ) default).n ρ U)
  else 0

namespace Decomp

variable {a kOf q : ℕ → ℕ} {K : ℕ → Finset V} {E : ℕ → ℕ → V}

theorem tInj_iff (D : Decomp MS P w S c t a kOf q K E) (U : ℕ) :
    TInj P t U ↔ ∀ ρ ∈ repsF P a, QInj P a q ρ U := by
  constructor
  · intro h ρ _ s hs s' hs' h1 h2 hb hb' e
    exact h s hs s' hs' hb hb' ((D.t_eq_iff hs hs').2 ⟨h1.trans h2.symm, e⟩)
  · intro h s hs s' hs' hb hb' e
    obtain ⟨h1, h2⟩ := (D.t_eq_iff hs hs').1 e
    exact h (a s) (D.a_rep hs) s hs s' hs' rfl h1.symm hb hb' h2

/-- `pm` of one block minus the ends of `U`. -/
theorem pm_block (D : Decomp MS P w S c t a kOf q K E) {ρ : ℕ} (hρ : ρ ∈ repsF P a) (U : ℕ) :
    pm w (K ρ \ tSet P t U) = pm ((mem MS kOf ρ).w (mem MS kOf ρ).n)
      (Finset.univ \ qSet P a q (mem MS kOf ρ).n ρ U) := by
  have hI := D.iso ρ (mem_repsF.1 hρ).1 (mem_repsF.1 hρ).2
  rw [← hI.pm_image _ (Finset.subset_univ _)]
  congr 1
  ext v
  simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ, true_and, qSet,
    Finset.mem_filter, mem_tSet]
  constructor
  · rintro ⟨hvK, hvt⟩
    obtain ⟨i, hi, rfl⟩ := D.exists_E hρ hvK
    refine ⟨⟨i, hi⟩, fun ⟨s, hs, has, hb, hqs⟩ => hvt ⟨s, hs, hb, ?_⟩, rfl⟩
    exact (D.t_eq_E_iff hs hρ hi).2 ⟨has, hqs⟩
  · rintro ⟨i, hi, rfl⟩
    refine ⟨D.E_mem hρ i.2, fun ⟨s, hs, hb, e⟩ => hi ⟨s, hs, ?_⟩⟩
    obtain ⟨h1, h2⟩ := (D.t_eq_E_iff hs hρ i.2).1 e
    exact ⟨h1, hb, h2⟩

/-- **The leaf identity**: `leafH U = ∏_ρ vEnt ρ U`. -/
theorem leafH_eq_prod (D : Decomp MS P w S c t a kOf q K E) (U : ℕ) :
    leafH P w S c t U = ∏ ρ ∈ repsF P a, vEnt MS P a kOf q ρ U := by
  unfold leafH
  by_cases hinj : TInj P t U
  · rw [if_pos hinj]
    have hq := (D.tInj_iff U).1 hinj
    have e : (S \ coreSet P c) \ tSet P t U = (repsF P a).biUnion fun ρ => K ρ \ tSet P t U := by
      rw [D.cover]
      ext v
      simp only [Finset.mem_sdiff, Finset.mem_biUnion]
      constructor
      · rintro ⟨⟨ρ, hρ, hv⟩, ht⟩; exact ⟨ρ, hρ, hv, ht⟩
      · rintro ⟨ρ, hρ, hv, ht⟩; exact ⟨⟨ρ, hρ, hv⟩, ht⟩
    rw [e, pm_biUnion_fn]
    · refine Finset.prod_congr rfl fun ρ hρ => ?_
      rw [vEnt, if_pos (hq ρ hρ), D.pm_block hρ U]
    · intro ρ hρ ρ' hρ' hne
      exact Finset.disjoint_of_subset_left Finset.sdiff_subset
        (Finset.disjoint_of_subset_right Finset.sdiff_subset
          (D.disj ρ (mem_repsF.1 hρ).1 ρ' (mem_repsF.1 hρ').1 (mem_repsF.1 hρ).2
            (mem_repsF.1 hρ').2 hne))
    · intro ρ hρ ρ' hρ' hne x hx y hy
      exact D.noedge ρ (mem_repsF.1 hρ).1 ρ' (mem_repsF.1 hρ').1 (mem_repsF.1 hρ).2
        (mem_repsF.1 hρ').2 hne x (Finset.mem_sdiff.1 hx).1 y (Finset.mem_sdiff.1 hy).1
  · rw [if_neg hinj]
    have : ¬ ∀ ρ ∈ repsF P a, QInj P a q ρ U := fun h => hinj ((D.tInj_iff U).2 h)
    push_neg at this
    obtain ⟨ρ, hρ, hn⟩ := this
    refine (Finset.prod_eq_zero hρ ?_).symm
    rw [vEnt, if_neg hn]

end Decomp

end Cl

end Eppstein
