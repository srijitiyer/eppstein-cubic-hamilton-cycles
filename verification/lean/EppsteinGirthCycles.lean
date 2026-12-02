import EppsteinExpFactor

/-!
# Part E: shortest cycles, ports and frame embeddings (Milestone 7)

`proof.md` E4–E5 and D6. `G = (w, T)` is a simple cubic graph of girth at least 5.

* **Short cycles** (`GirthGe.no3`, `no4`, `no5`): a cycle on 3, 4 or 5 distinct vertices contradicts
  girth `≥ 4, 5, 6`.
* **Girth cases** (`girth_cases`): a 5-cycle, or girth `≥ 6` and a 6-cycle, or girth `≥ 7`.
* **Frame embeddings from explicit vertex lists** (`FrameEmb.of_list`): the frame vertices and ports
  listed without repetition, with the neighbour sets of the frame vertices.
* **Pentagon** (`Pent`, `pent_of_cycle`, `Pent.frameEmb`): a 5-cycle at girth 5 is induced, its
  five ports are distinct and outside it, and the only possible adjacencies between ports are
  `pᵢ ∼ pᵢ₊₂` (`proof.md` E4). `Pent.portAdj_nil`: without them the ports are pairwise
  non-adjacent (`PortAdj pent w p []`).
* **Hexagon** (`Hex`, `hex_of_cycle`, `Hex.frameEmb`): at girth 6 a 6-cycle is induced, its ports
  are distinct and outside it, and only opposite ports can be adjacent (`proof.md` E5).
* **`θ(3,3,3)`** (`Theta`, `Hex.theta`, `Theta.frameEmb`, `Theta.portAdj`): a hexagon with
  `p₀ ∼ p₃`; its six outside vertices are distinct and outside it, and their only possible
  adjacencies are the six pairs of `thetaPairs`; all six force `n = 14` (`Theta.card_of_full`).
-/

set_option linter.unusedSectionVars false

namespace Eppstein

open Finset

variable {V : Type*} [DecidableEq V] {w : Sym2 V → ℕ} {T : Finset V}

/-! ### Short cycles -/

theorem GirthGe.no3 {g : ℕ} (h : GirthGe g w T) (hg : 4 ≤ g) {a b c : V}
    (hab : GAdj w T a b) (hbc : GAdj w T b c) (hca : GAdj w T c a) : False := by
  have hc : IsCycleL w T a [b, c] := by
    refine ⟨by simp, ?_, ?_, ?_⟩
    · have h1 := hab.2.2.1
      have h2 := hbc.2.2.1
      have h3 := hca.2.2.1
      nodup_tac
    · intro x hx
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      exacts [hab.1, hbc.1, hca.1]
    · simp only [List.cons_append, List.nil_append, List.chain_cons, List.Chain.nil, and_true]
      exact ⟨hab, hbc, hca⟩
  have := h a [b, c] hc
  simp at this
  omega

theorem GirthGe.no4 {g : ℕ} (h : GirthGe g w T) (hg : 5 ≤ g) {a b c d : V}
    (hab : GAdj w T a b) (hbc : GAdj w T b c) (hcd : GAdj w T c d) (hda : GAdj w T d a)
    (hac : a ≠ c) (hbd : b ≠ d) : False := by
  have hc : IsCycleL w T a [b, c, d] := by
    refine ⟨by simp, ?_, ?_, ?_⟩
    · have h1 := hab.2.2.1
      have h2 := hbc.2.2.1
      have h3 := hcd.2.2.1
      have h4 := hda.2.2.1
      nodup_tac
    · intro x hx
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      exacts [hab.1, hbc.1, hcd.1, hda.1]
    · simp only [List.cons_append, List.nil_append, List.chain_cons, List.Chain.nil, and_true]
      exact ⟨hab, hbc, hcd, hda⟩
  have := h a [b, c, d] hc
  simp at this
  omega

theorem GirthGe.no5 {g : ℕ} (h : GirthGe g w T) (hg : 6 ≤ g) {a b c d e : V}
    (hab : GAdj w T a b) (hbc : GAdj w T b c) (hcd : GAdj w T c d) (hde : GAdj w T d e)
    (hea : GAdj w T e a) (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d) (hbe : b ≠ e) (hce : c ≠ e) :
    False := by
  have hc : IsCycleL w T a [b, c, d, e] := by
    refine ⟨by simp, ?_, ?_, ?_⟩
    · have h1 := hab.2.2.1
      have h2 := hbc.2.2.1
      have h3 := hcd.2.2.1
      have h4 := hde.2.2.1
      have h5 := hea.2.2.1
      nodup_tac
    · intro x hx
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      exacts [hab.1, hbc.1, hcd.1, hde.1, hea.1]
    · simp only [List.cons_append, List.nil_append, List.chain_cons, List.Chain.nil, and_true]
      exact ⟨hab, hbc, hcd, hde, hea⟩
  have := h a [b, c, d, e] hc
  simp at this
  omega

/-! ### Girth cases -/

/-- **Girth exactly 5, exactly 6, or at least 7** (`proof.md` Part E). -/
theorem girth_cases (hg : GirthGe 5 w T) :
    (∃ a b c d e, IsCycleL w T a [b, c, d, e]) ∨
      (GirthGe 6 w T ∧ ∃ a b c d e f, IsCycleL w T a [b, c, d, e, f]) ∨ GirthGe 7 w T := by
  by_cases h5 : ∃ a b c d e, IsCycleL w T a [b, c, d, e]
  · exact Or.inl h5
  have hg6 : GirthGe 6 w T := by
    intro a t ht
    have h1 := hg a t ht
    by_contra hlt
    have h4 : t.length = 4 := by omega
    match t, h4 with
    | [b, c, d, e], _ => exact h5 ⟨a, b, c, d, e, ht⟩
  by_cases h6 : ∃ a b c d e f, IsCycleL w T a [b, c, d, e, f]
  · exact Or.inr (Or.inl ⟨hg6, h6⟩)
  refine Or.inr (Or.inr fun a t ht => ?_)
  have h1 := hg6 a t ht
  by_contra hlt
  have h5' : t.length = 5 := by omega
  match t, h5' with
  | [b, c, d, e, f], _ => exact h6 ⟨a, b, c, d, e, f, ht⟩

/-- The adjacencies of a cycle given as a list. -/
theorem IsCycleL.adj5 {a b c d e : V} (h : IsCycleL w T a [b, c, d, e]) :
    GAdj w T a b ∧ GAdj w T b c ∧ GAdj w T c d ∧ GAdj w T d e ∧ GAdj w T e a := by
  have := h.2.2.2
  simpa [List.chain_cons] using this

theorem IsCycleL.adj6 {a b c d e f : V} (h : IsCycleL w T a [b, c, d, e, f]) :
    GAdj w T a b ∧ GAdj w T b c ∧ GAdj w T c d ∧ GAdj w T d e ∧ GAdj w T e f ∧ GAdj w T f a := by
  have := h.2.2.2
  simpa [List.chain_cons] using this

/-! ### Frame embeddings from explicit vertex lists -/

/-- A list is duplicate-free if its entries at positions `i < j` differ. -/
theorem nodup_of_getD {L : List V} (x : V)
    (h : ∀ i j, i < j → j < L.length → L.getD i x ≠ L.getD j x) : L.Nodup := by
  rw [List.Nodup, List.pairwise_iff_getElem]
  intro i j hi hj hij
  have := h i j hij hj
  rwa [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at this

theorem getD_inj_of_nodup {L : List V} (hL : L.Nodup) (x₀ : V) {i j : ℕ} (hi : i < L.length)
    (hj : j < L.length) (h : L.getD i x₀ = L.getD j x₀) : i = j := by
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at h
  exact (hL.getElem_inj_iff).1 h

/-- **Frame embeddings from an explicit list** `L` of the frame vertices (`v i = L[i]`, `i < k`)
and the ports (`p i = L[σ i]`), all distinct, with the neighbour sets of the frame vertices. -/
theorem FrameEmb.of_list {F : FramePat} (hF : F.wf = true) {L : List V} (x₀ : V) (hL : L.Nodup)
    {σ : ℕ → ℕ} (hk : F.k ≤ L.length) (hσ : ∀ i ∈ F.port, F.k ≤ σ i ∧ σ i < L.length)
    (hσinj : ∀ i ∈ F.port, ∀ j ∈ F.port, σ i = σ j → i = j)
    (hmem : ∀ i < F.k, L.getD i x₀ ∈ T)
    (hn : ∀ i < F.k, nbrs w T (L.getD i x₀) =
      (((List.range F.k).filter (F.adjB i)).map (L.getD · x₀) ++
        (if i ∈ F.port then [L.getD (σ i) x₀] else [])).toFinset) :
    FrameEmb F w T (L.getD · x₀) (fun i => L.getD (σ i) x₀) := by
  have port_lt : ∀ i ∈ F.port, i < F.k := (FramePat.wf_spec hF).2.1
  have hinj : ∀ {i j : ℕ}, i < L.length → j < L.length → L.getD i x₀ = L.getD j x₀ → i = j :=
    fun hi hj h => getD_inj_of_nodup hL x₀ hi hj h
  -- membership in the neighbour set of `v i`
  have hnb : ∀ i < F.k, ∀ y, y ∈ nbrs w T (L.getD i x₀) ↔
      (∃ j < F.k, F.adjB i j = true ∧ y = L.getD j x₀) ∨ (i ∈ F.port ∧ y = L.getD (σ i) x₀) := by
    intro i hi y
    rw [hn i hi, List.mem_toFinset, List.mem_append, List.mem_map]
    constructor
    · rintro (⟨j, hj, rfl⟩ | h)
      · obtain ⟨hj1, hj2⟩ := List.mem_filter.1 hj
        exact Or.inl ⟨j, List.mem_range.1 hj1, hj2, rfl⟩
      · split_ifs at h with hp
        · exact Or.inr ⟨hp, List.mem_singleton.1 h⟩
        · simp at h
    · rintro (⟨j, hj, hadj, rfl⟩ | ⟨hp, rfl⟩)
      · exact Or.inl ⟨j, List.mem_filter.2 ⟨List.mem_range.2 hj, hadj⟩, rfl⟩
      · right; rw [if_pos hp]; exact List.mem_singleton_self _
  refine ⟨hmem, fun i hi j hj h => hinj (hi.trans_le hk) (hj.trans_le hk) h, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- adjacency
    intro i hi j hj hij
    have hvij : L.getD j x₀ ≠ L.getD i x₀ := fun h => hij (hinj (hi.trans_le hk) (hj.trans_le hk) h.symm)
    constructor
    · intro hw
      have hy : L.getD j x₀ ∈ nbrs w T (L.getD i x₀) := mem_nbrs.2 ⟨hvij, hmem j hj, hw⟩
      rcases (hnb i hi _).1 hy with ⟨j', hj', hadj, e⟩ | ⟨hp, e⟩
      · rwa [hinj (hj.trans_le hk) (hj'.trans_le hk) e]
      · exfalso
        have := hinj (hj.trans_le hk) (hσ i hp).2 e
        have := (hσ i hp).1
        omega
    · intro hadj
      exact (mem_nbrs.1 ((hnb i hi _).2 (Or.inl ⟨j, hj, hadj, rfl⟩))).2.2
  · intro i hi
    exact mem_S_of_nbrs ((hnb i (port_lt i hi) _).2 (Or.inr ⟨hi, rfl⟩))
  · intro i hi j hj e
    have := hinj (hσ i hi).2 (hj.trans_le hk) e
    have := (hσ i hi).1
    omega
  · intro i hi
    exact (mem_nbrs.1 ((hnb i (port_lt i hi) _).2 (Or.inr ⟨hi, rfl⟩))).2.2
  · intro i hi j hj e
    exact hσinj i hi j hj (hinj (hσ i hi).2 (hσ j hj).2 e)
  · intro i hi y hy
    rcases (hnb i hi y).1 hy with ⟨j, hj, -, rfl⟩ | ⟨hp, rfl⟩
    · exact Or.inl ⟨j, hj, rfl⟩
    · exact Or.inr ⟨hp, rfl⟩

/-! ### The pentagon -/

/-- **A pentagon with its ports** (`proof.md` E4): the 5-cycle `a b c d e`, the ports `pa … pe`
(third neighbours), all ten distinct, and no two consecutive ports adjacent. -/
structure Pent (w : Sym2 V → ℕ) (T : Finset V) (a b c d e pa pb pc pd pe : V) : Prop where
  ha : a ∈ T
  hb : b ∈ T
  hc : c ∈ T
  hd : d ∈ T
  he : e ∈ T
  nd : [a, b, c, d, e, pa, pb, pc, pd, pe].Nodup
  na : nbrs w T a = {b, e, pa}
  nb : nbrs w T b = {a, c, pb}
  nc : nbrs w T c = {b, d, pc}
  nd' : nbrs w T d = {c, e, pd}
  ne' : nbrs w T e = {a, d, pe}
  q₁ : ¬ GAdj w T pa pb
  q₂ : ¬ GAdj w T pb pc
  q₃ : ¬ GAdj w T pc pd
  q₄ : ¬ GAdj w T pd pe
  q₅ : ¬ GAdj w T pe pa

theorem gadj_of_mem_nbrs {x y : V} (hx : x ∈ T) (h : y ∈ nbrs w T x) : GAdj w T x y :=
  gAdj_iff.2 ⟨hx, h⟩

theorem mem_nbrs_of_gadj {x y : V} (h : GAdj w T x y) : y ∈ nbrs w T x := (gAdj_iff.1 h).2

/-- **The pentagon of a 5-cycle** at girth 5: ports, distinctness, consecutive ports
non-adjacent. -/
theorem pent_of_cycle (hG : IsCubicMG w T) (hs : IsSimpleMG w T) (hg : GirthGe 5 w T)
    {a b c d e : V} (hcyc : IsCycleL w T a [b, c, d, e]) :
    ∃ pa pb pc pd pe, Pent w T a b c d e pa pb pc pd pe := by
  obtain ⟨hab, hbc, hcd, hde, hea⟩ := hcyc.adj5
  have hnd5 := hcyc.2.1
  nodup_split hnd5
  obtain ⟨⟨nab, nac, nad, nae⟩, ⟨nbc, nbd, nbe⟩, ⟨ncd, nce⟩, nde⟩ := hnd5
  have ha := hab.1
  have hb := hbc.1
  have hc := hcd.1
  have hd := hde.1
  have he := hea.1
  have h3 : ∀ x ∈ T, (nbrs w T x).card = 3 := fun x hx => card_nbrs_of_simple hG hs hx
  have T3 := fun {x y z : V} => hg.no3 (by norm_num) (a := x) (b := y) (c := z)
  have T4 := fun {x y z u : V} => hg.no4 (le_refl 5) (a := x) (b := y) (c := z) (d := u)
  obtain ⟨pa, hpa, hpab, hpae, na⟩ := exists_third (h3 a ha) (mem_nbrs_of_gadj hab)
    (mem_nbrs_of_gadj hea.symm) nbe
  obtain ⟨pb, hpb, hpba, hpbc, nb⟩ := exists_third (h3 b hb) (mem_nbrs_of_gadj hab.symm)
    (mem_nbrs_of_gadj hbc) nac
  obtain ⟨pc, hpc, hpcb, hpcd, nc⟩ := exists_third (h3 c hc) (mem_nbrs_of_gadj hbc.symm)
    (mem_nbrs_of_gadj hcd) nbd
  obtain ⟨pd, hpd, hpdc, hpde, nd⟩ := exists_third (h3 d hd) (mem_nbrs_of_gadj hcd.symm)
    (mem_nbrs_of_gadj hde) nce
  obtain ⟨pe, hpe, hpea, hped, ne⟩ := exists_third (h3 e he) (mem_nbrs_of_gadj hea)
    (mem_nbrs_of_gadj hde.symm) nad
  have Ga := gadj_of_mem_nbrs ha hpa
  have Gb := gadj_of_mem_nbrs hb hpb
  have Gc := gadj_of_mem_nbrs hc hpc
  have Gd := gadj_of_mem_nbrs hd hpd
  have Ge := gadj_of_mem_nbrs he hpe
  -- no chords
  have cac : ¬ GAdj w T a c := fun h => T3 hab hbc h.symm
  have cad : ¬ GAdj w T a d := fun h => T3 h hde hea
  have cbd : ¬ GAdj w T b d := fun h => T3 hbc hcd h.symm
  have cbe : ¬ GAdj w T b e := fun h => T3 hab.symm hea.symm h.symm
  have cce : ¬ GAdj w T c e := fun h => T3 hcd hde h.symm
  -- ports outside the cycle
  have pac : pa ≠ c := by rintro rfl; exact cac Ga
  have pad : pa ≠ d := by rintro rfl; exact cad Ga
  have pbd : pb ≠ d := by rintro rfl; exact cbd Gb
  have pbe : pb ≠ e := by rintro rfl; exact cbe Gb
  have pca : pc ≠ a := by rintro rfl; exact cac Gc.symm
  have pce : pc ≠ e := by rintro rfl; exact cce Gc
  have pda : pd ≠ a := by rintro rfl; exact cad Gd.symm
  have pdb : pd ≠ b := by rintro rfl; exact cbd Gd.symm
  have peb : pe ≠ b := by rintro rfl; exact cbe Ge.symm
  have pec : pe ≠ c := by rintro rfl; exact cce Ge.symm
  have paa : pa ≠ a := ne_of_nbrs hpa
  have pbb : pb ≠ b := ne_of_nbrs hpb
  have pcc : pc ≠ c := ne_of_nbrs hpc
  have pdd : pd ≠ d := ne_of_nbrs hpd
  have pee : pe ≠ e := ne_of_nbrs hpe
  -- ports distinct
  have papb : pa ≠ pb := by rintro rfl; exact T3 hab Gb Ga.symm
  have papc : pa ≠ pc := by rintro rfl; exact T4 hab hbc Gc Ga.symm nac (Ne.symm hpab)
  have papd : pa ≠ pd := by rintro rfl; exact T4 hea.symm hde.symm Gd Ga.symm nad (Ne.symm hpae)
  have pape : pa ≠ pe := by rintro rfl; exact T3 hea.symm Ge Ga.symm
  have pbpc : pb ≠ pc := by rintro rfl; exact T3 hbc Gc Gb.symm
  have pbpd : pb ≠ pd := by rintro rfl; exact T4 hbc hcd Gd Gb.symm nbd (Ne.symm hpbc)
  have pbpe : pb ≠ pe := by rintro rfl; exact T4 hab.symm hea.symm Ge Gb.symm nbe (Ne.symm hpba)
  have pcpd : pc ≠ pd := by rintro rfl; exact T3 hcd Gd Gc.symm
  have pcpe : pc ≠ pe := by rintro rfl; exact T4 hcd hde Ge Gc.symm nce (Ne.symm hpcd)
  have pdpe : pd ≠ pe := by rintro rfl; exact T3 hde Ge Gd.symm
  refine ⟨pa, pb, pc, pd, pe, ha, hb, hc, hd, he, ?_, na, nb, nc, nd, ne, ?_, ?_, ?_, ?_, ?_⟩
  · refine nodup_of_getD a fun i j hij hj => ?_
    simp only [List.length_cons, List.length_nil] at hj
    interval_cases j <;> interval_cases i <;>
      simp only [List.getD_cons_succ, List.getD_cons_zero] <;>
      first | assumption | exact Ne.symm ‹_›
  · intro h; exact T4 Ga.symm hab Gb h.symm hpab (Ne.symm hpba)
  · intro h; exact T4 Gb.symm hbc Gc h.symm hpbc (Ne.symm hpcb)
  · intro h; exact T4 Gc.symm hcd Gd h.symm hpcd (Ne.symm hpdc)
  · intro h; exact T4 Gd.symm hde Ge h.symm hpde (Ne.symm hped)
  · intro h; exact T4 Ge.symm hea Ga h.symm hpea (Ne.symm hpae)

theorem w_eq_zero_of_not_gadj {x y : V} (hx : x ∈ T) (hy : y ∈ T) (hxy : x ≠ y)
    (h : ¬ GAdj w T x y) : w s(x, y) = 0 := by
  by_contra hw
  exact h ⟨hx, hy, hxy, hw⟩

theorem gadj_iff_w {x y : V} (hx : x ∈ T) (hy : y ∈ T) (hxy : x ≠ y) :
    GAdj w T x y ↔ w s(x, y) ≠ 0 :=
  ⟨fun h => h.2.2.2, fun h => ⟨hx, hy, hxy, h⟩⟩

theorem pentAdjL : ∀ i < 5, (List.range pent.k).filter (pent.adjB i) =
    [[1, 4], [0, 2], [1, 3], [2, 4], [0, 3]].getD i [] := by decide

namespace Pent

variable {a b c d e pa pb pc pd pe : V} (P : Pent w T a b c d e pa pb pc pd pe)
include P

theorem pa_mem : pa ∈ T := mem_S_of_nbrs (by rw [P.na]; simp : pa ∈ nbrs w T a)
theorem pb_mem : pb ∈ T := mem_S_of_nbrs (by rw [P.nb]; simp : pb ∈ nbrs w T b)
theorem pc_mem : pc ∈ T := mem_S_of_nbrs (by rw [P.nc]; simp : pc ∈ nbrs w T c)
theorem pd_mem : pd ∈ T := mem_S_of_nbrs (by rw [P.nd']; simp : pd ∈ nbrs w T d)
theorem pe_mem : pe ∈ T := mem_S_of_nbrs (by rw [P.ne']; simp : pe ∈ nbrs w T e)

/-- The frame vertices of the pentagon. -/
def pv (a b c d e pa pb pc pd pe : V) : ℕ → V := ([a, b, c, d, e, pa, pb, pc, pd, pe].getD · a)

/-- The ports of the pentagon. -/
def pp (a b c d e pa pb pc pd pe : V) : ℕ → V :=
  fun i => [a, b, c, d, e, pa, pb, pc, pd, pe].getD (5 + i) a

/-- **The pentagon frame** (`FrameEmb pent`): vertices `a … e`, ports `pa … pe`. -/
theorem frameEmb : FrameEmb pent w T (pv a b c d e pa pb pc pd pe) (pp a b c d e pa pb pc pd pe) := by
  refine FrameEmb.of_list pent_wf a P.nd (σ := (5 + ·)) (by simp [pent]) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [pent, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
    simp only [pent, List.length_cons, List.length_nil]
    omega
  · intro i hi j hj h; simpa using h
  · intro i hi
    change i < 5 at hi
    interval_cases i
    exacts [P.ha, P.hb, P.hc, P.hd, P.he]
  · intro i hi
    change i < 5 at hi
    rw [pentAdjL i hi]
    interval_cases i <;> simp [pent]
    · rw [P.na]
    · rw [P.nb]
    · rw [P.nc]
    · rw [P.nd']
    · rw [P.ne']

/-- **No port adjacencies** (`proof.md` E4, second case): if no `pᵢ ∼ pᵢ₊₂`, the ports of the
pentagon are pairwise non-adjacent. -/
theorem portAdj_nil (h₁ : ¬ GAdj w T pa pc) (h₂ : ¬ GAdj w T pb pd) (h₃ : ¬ GAdj w T pc pe)
    (h₄ : ¬ GAdj w T pd pa) (h₅ : ¬ GAdj w T pe pb) :
    PortAdj pent w (pp a b c d e pa pb pc pd pe) [] := by
  have key : ∀ x ∈ [pa, pb, pc, pd, pe], ∀ y ∈ [pa, pb, pc, pd, pe], x ≠ y → w s(x, y) = 0 := by
    have ma := P.pa_mem; have mb := P.pb_mem; have mc := P.pc_mem; have md := P.pd_mem
    have me := P.pe_mem
    have q₁ := P.q₁; have q₂ := P.q₂; have q₃ := P.q₃; have q₄ := P.q₄; have q₅ := P.q₅
    intro x hx y hy hxy
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hxy
      | exact w_eq_zero_of_not_gadj ‹_› ‹_› hxy ‹_›
      | exact w_eq_zero_of_not_gadj ‹_› ‹_› hxy (fun h => ‹¬ GAdj w T _ _› h.symm)
  intro i hi j hj hij
  have hE := P.frameEmb
  simp only [List.not_mem_nil, or_self, iff_false, not_not]
  have hmem : ∀ k ∈ pent.port, pp a b c d e pa pb pc pd pe k ∈ [pa, pb, pc, pd, pe] := by
    intro k hk
    simp only [pent, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl <;> simp [pp]
  exact key _ (hmem i hi) _ (hmem j hj) fun h => hij (hE.pinj i hi j hj h)

/-- **Rotating the pentagon** `abcde ↦ bcdea`. -/
theorem rotate : Pent w T b c d e a pb pc pd pe pa := by
  refine ⟨P.hb, P.hc, P.hd, P.he, P.ha, ?_, ?_, P.nc, P.nd', ?_, P.na, P.q₂, P.q₃, P.q₄, P.q₅,
    P.q₁⟩
  · have p1 : [a, b, c, d, e, pa, pb, pc, pd, pe].Perm [b, c, d, e, a, pa, pb, pc, pd, pe] :=
      (List.perm_middle (l₁ := [b, c, d, e]) (a := a) (l₂ := [pa, pb, pc, pd, pe])).symm
    have p2 : [b, c, d, e, a, pa, pb, pc, pd, pe].Perm [b, c, d, e, a, pb, pc, pd, pe, pa] :=
      List.Perm.append_left [b, c, d, e, a] (List.perm_append_singleton pa [pb, pc, pd, pe]).symm
    exact (p1.trans p2).nodup_iff.1 P.nd
  · rw [P.nb, insert_comm]
  · rw [P.ne', insert_comm]

end Pent

/-! ### The hexagon -/

/-- **A hexagon with its ports** (`proof.md` E5): the 6-cycle `a … f`, the ports `pa … pf`, all
twelve distinct, and no adjacency between ports at distance 1 or 2 along the cycle. -/
structure Hex (w : Sym2 V → ℕ) (T : Finset V) (a b c d e f pa pb pc pd pe pf : V) : Prop where
  ha : a ∈ T
  hb : b ∈ T
  hc : c ∈ T
  hd : d ∈ T
  he : e ∈ T
  hf : f ∈ T
  nd : [a, b, c, d, e, f, pa, pb, pc, pd, pe, pf].Nodup
  na : nbrs w T a = {b, f, pa}
  nb : nbrs w T b = {a, c, pb}
  nc : nbrs w T c = {b, d, pc}
  nd' : nbrs w T d = {c, e, pd}
  ne' : nbrs w T e = {d, f, pe}
  nf : nbrs w T f = {a, e, pf}
  q₁ : ¬ GAdj w T pa pb
  q₂ : ¬ GAdj w T pb pc
  q₃ : ¬ GAdj w T pc pd
  q₄ : ¬ GAdj w T pd pe
  q₅ : ¬ GAdj w T pe pf
  q₆ : ¬ GAdj w T pf pa
  r₁ : ¬ GAdj w T pa pc
  r₂ : ¬ GAdj w T pb pd
  r₃ : ¬ GAdj w T pc pe
  r₄ : ¬ GAdj w T pd pf
  r₅ : ¬ GAdj w T pe pa
  r₆ : ¬ GAdj w T pf pb

/-- **The hexagon of a 6-cycle** at girth 6. -/
theorem hex_of_cycle (hG : IsCubicMG w T) (hs : IsSimpleMG w T) (hg : GirthGe 6 w T)
    {a b c d e f : V} (hcyc : IsCycleL w T a [b, c, d, e, f]) :
    ∃ pa pb pc pd pe pf, Hex w T a b c d e f pa pb pc pd pe pf := by
  obtain ⟨hab, hbc, hcd, hde, hef, hfa⟩ := hcyc.adj6
  have hnd6 := hcyc.2.1
  nodup_split hnd6
  obtain ⟨⟨nab, nac, nad, nae, naf⟩, ⟨nbc, nbd, nbe, nbf⟩, ⟨ncd, nce, ncf⟩, ⟨nde, ndf⟩, nef⟩ := hnd6
  have ha := hab.1
  have hb := hbc.1
  have hc := hcd.1
  have hd := hde.1
  have he := hef.1
  have hf := hfa.1
  have h3 : ∀ x ∈ T, (nbrs w T x).card = 3 := fun x hx => card_nbrs_of_simple hG hs hx
  have T3 := fun {x y z : V} => hg.no3 (by norm_num) (a := x) (b := y) (c := z)
  have T4 := fun {x y z u : V} => hg.no4 (by norm_num) (a := x) (b := y) (c := z) (d := u)
  have T5 := fun {x y z u t : V} => hg.no5 (le_refl 6) (a := x) (b := y) (c := z) (d := u) (e := t)
  obtain ⟨pa, hpa, hpab, hpaf, na⟩ := exists_third (h3 a ha) (mem_nbrs_of_gadj hab)
    (mem_nbrs_of_gadj hfa.symm) nbf
  obtain ⟨pb, hpb, hpba, hpbc, nb⟩ := exists_third (h3 b hb) (mem_nbrs_of_gadj hab.symm)
    (mem_nbrs_of_gadj hbc) nac
  obtain ⟨pc, hpc, hpcb, hpcd, nc⟩ := exists_third (h3 c hc) (mem_nbrs_of_gadj hbc.symm)
    (mem_nbrs_of_gadj hcd) nbd
  obtain ⟨pd, hpd, hpdc, hpde, nd⟩ := exists_third (h3 d hd) (mem_nbrs_of_gadj hcd.symm)
    (mem_nbrs_of_gadj hde) nce
  obtain ⟨pe, hpe, hped, hpef, ne⟩ := exists_third (h3 e he) (mem_nbrs_of_gadj hde.symm)
    (mem_nbrs_of_gadj hef) ndf
  obtain ⟨pf, hpf, hpfa, hpfe, nf⟩ := exists_third (h3 f hf) (mem_nbrs_of_gadj hfa)
    (mem_nbrs_of_gadj hef.symm) nae
  have Ga := gadj_of_mem_nbrs ha hpa
  have Gb := gadj_of_mem_nbrs hb hpb
  have Gc := gadj_of_mem_nbrs hc hpc
  have Gd := gadj_of_mem_nbrs hd hpd
  have Ge := gadj_of_mem_nbrs he hpe
  have Gf := gadj_of_mem_nbrs hf hpf
  -- no chords
  have cac : ¬ GAdj w T a c := fun h => T3 hab hbc h.symm
  have cbd : ¬ GAdj w T b d := fun h => T3 hbc hcd h.symm
  have cce : ¬ GAdj w T c e := fun h => T3 hcd hde h.symm
  have cdf : ¬ GAdj w T d f := fun h => T3 hde hef h.symm
  have cea : ¬ GAdj w T e a := fun h => T3 hef hfa h.symm
  have cfb : ¬ GAdj w T f b := fun h => T3 hfa hab h.symm
  have cad : ¬ GAdj w T a d := fun h => T4 hab hbc hcd h.symm nac nbd
  have cbe : ¬ GAdj w T b e := fun h => T4 hbc hcd hde h.symm nbd nce
  have ccf : ¬ GAdj w T c f := fun h => T4 hcd hde hef h.symm nce ndf
  -- ports outside the cycle
  have paa := ne_of_nbrs hpa
  have pbb := ne_of_nbrs hpb
  have pcc := ne_of_nbrs hpc
  have pdd := ne_of_nbrs hpd
  have pee := ne_of_nbrs hpe
  have pff := ne_of_nbrs hpf
  have pac : pa ≠ c := by rintro rfl; exact cac Ga
  have pad : pa ≠ d := by rintro rfl; exact cad Ga
  have pae : pa ≠ e := by rintro rfl; exact cea Ga.symm
  have pbd : pb ≠ d := by rintro rfl; exact cbd Gb
  have pbe : pb ≠ e := by rintro rfl; exact cbe Gb
  have pbf : pb ≠ f := by rintro rfl; exact cfb Gb.symm
  have pca : pc ≠ a := by rintro rfl; exact cac Gc.symm
  have pce : pc ≠ e := by rintro rfl; exact cce Gc
  have pcf : pc ≠ f := by rintro rfl; exact ccf Gc
  have pda : pd ≠ a := by rintro rfl; exact cad Gd.symm
  have pdb : pd ≠ b := by rintro rfl; exact cbd Gd.symm
  have pdf : pd ≠ f := by rintro rfl; exact cdf Gd
  have pea : pe ≠ a := by rintro rfl; exact cea Ge
  have peb : pe ≠ b := by rintro rfl; exact cbe Ge.symm
  have pec : pe ≠ c := by rintro rfl; exact cce Ge.symm
  have pfb : pf ≠ b := by rintro rfl; exact cfb Gf
  have pfc : pf ≠ c := by rintro rfl; exact ccf Gf.symm
  have pfd : pf ≠ d := by rintro rfl; exact cdf Gf.symm
  -- ports distinct
  have papb : pa ≠ pb := by rintro rfl; exact T3 hab Gb Ga.symm
  have pbpc : pb ≠ pc := by rintro rfl; exact T3 hbc Gc Gb.symm
  have pcpd : pc ≠ pd := by rintro rfl; exact T3 hcd Gd Gc.symm
  have pdpe : pd ≠ pe := by rintro rfl; exact T3 hde Ge Gd.symm
  have pepf : pe ≠ pf := by rintro rfl; exact T3 hef Gf Ge.symm
  have pfpa : pf ≠ pa := by rintro rfl; exact T3 hfa Ga Gf.symm
  have papc : pa ≠ pc := by rintro rfl; exact T4 hab hbc Gc Ga.symm nac (Ne.symm hpab)
  have pbpd : pb ≠ pd := by rintro rfl; exact T4 hbc hcd Gd Gb.symm nbd (Ne.symm hpbc)
  have pcpe : pc ≠ pe := by rintro rfl; exact T4 hcd hde Ge Gc.symm nce (Ne.symm hpcd)
  have pdpf : pd ≠ pf := by rintro rfl; exact T4 hde hef Gf Gd.symm ndf (Ne.symm hpde)
  have pepa : pe ≠ pa := by rintro rfl; exact T4 hef hfa Ga Ge.symm (Ne.symm nae) (Ne.symm hpef)
  have pfpb : pf ≠ pb := by rintro rfl; exact T4 hfa hab Gb Gf.symm (Ne.symm nbf) (Ne.symm hpfa)
  have papd : pa ≠ pd := by
    rintro rfl; exact T5 hab hbc hcd Gd Ga.symm nac nad nbd (Ne.symm hpab) (Ne.symm pac)
  have pbpe : pb ≠ pe := by
    rintro rfl; exact T5 hbc hcd hde Ge Gb.symm nbd nbe nce (Ne.symm hpbc) (Ne.symm pbd)
  have pcpf : pc ≠ pf := by
    rintro rfl; exact T5 hcd hde hef Gf Gc.symm nce ncf ndf (Ne.symm hpcd) (Ne.symm pce)
  refine ⟨pa, pb, pc, pd, pe, pf, ha, hb, hc, hd, he, hf, ?_, na, nb, nc, nd, ne, nf, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine nodup_of_getD a fun i j hij hj => ?_
    simp only [List.length_cons, List.length_nil] at hj
    interval_cases j <;> interval_cases i <;>
      simp only [List.getD_cons_succ, List.getD_cons_zero] <;>
      first | assumption | exact Ne.symm ‹_›
  -- consecutive ports: 4-cycles
  · intro h; exact T4 Ga.symm hab Gb h.symm hpab (Ne.symm hpba)
  · intro h; exact T4 Gb.symm hbc Gc h.symm hpbc (Ne.symm hpcb)
  · intro h; exact T4 Gc.symm hcd Gd h.symm hpcd (Ne.symm hpdc)
  · intro h; exact T4 Gd.symm hde Ge h.symm hpde (Ne.symm hped)
  · intro h; exact T4 Ge.symm hef Gf h.symm hpef (Ne.symm hpfe)
  · intro h; exact T4 Gf.symm hfa Ga h.symm hpfa (Ne.symm hpaf)
  -- ports at distance 2: 5-cycles
  · intro h; exact T5 Ga.symm hab hbc Gc h.symm hpab pac nac (Ne.symm pca) (Ne.symm hpcb)
  · intro h; exact T5 Gb.symm hbc hcd Gd h.symm hpbc pbd nbd (Ne.symm pdb) (Ne.symm hpdc)
  · intro h; exact T5 Gc.symm hcd hde Ge h.symm hpcd pce nce (Ne.symm pec) (Ne.symm hped)
  · intro h; exact T5 Gd.symm hde hef Gf h.symm hpde pdf ndf (Ne.symm pfd) (Ne.symm hpfe)
  · intro h; exact T5 Ge.symm hef hfa Ga h.symm hpef pea (Ne.symm nae) (Ne.symm pae)
      (Ne.symm hpaf)
  · intro h; exact T5 Gf.symm hfa hab Gb h.symm hpfa pfb (Ne.symm nbf) (Ne.symm pbf)
      (Ne.symm hpba)

theorem hexAdjL : ∀ i < 6, (List.range hex.k).filter (hex.adjB i) =
    [[1, 5], [0, 2], [1, 3], [2, 4], [3, 5], [0, 4]].getD i [] := by decide

namespace Hex

variable {a b c d e f pa pb pc pd pe pf : V} (H : Hex w T a b c d e f pa pb pc pd pe pf)
include H

theorem pa_mem : pa ∈ T := mem_S_of_nbrs (by rw [H.na]; simp : pa ∈ nbrs w T a)
theorem pb_mem : pb ∈ T := mem_S_of_nbrs (by rw [H.nb]; simp : pb ∈ nbrs w T b)
theorem pc_mem : pc ∈ T := mem_S_of_nbrs (by rw [H.nc]; simp : pc ∈ nbrs w T c)
theorem pd_mem : pd ∈ T := mem_S_of_nbrs (by rw [H.nd']; simp : pd ∈ nbrs w T d)
theorem pe_mem : pe ∈ T := mem_S_of_nbrs (by rw [H.ne']; simp : pe ∈ nbrs w T e)
theorem pf_mem : pf ∈ T := mem_S_of_nbrs (by rw [H.nf]; simp : pf ∈ nbrs w T f)

/-- The frame vertices of the hexagon. -/
def hv (a b c d e f pa pb pc pd pe pf : V) : ℕ → V :=
  ([a, b, c, d, e, f, pa, pb, pc, pd, pe, pf].getD · a)

/-- The ports of the hexagon. -/
def hp (a b c d e f pa pb pc pd pe pf : V) : ℕ → V :=
  fun i => [a, b, c, d, e, f, pa, pb, pc, pd, pe, pf].getD (6 + i) a

/-- **The hexagon frame** (`FrameEmb hex`). -/
theorem frameEmb :
    FrameEmb hex w T (hv a b c d e f pa pb pc pd pe pf) (hp a b c d e f pa pb pc pd pe pf) := by
  refine FrameEmb.of_list hex_wf a H.nd (σ := (6 + ·)) (by simp [hex]) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [hex, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
    simp only [hex, List.length_cons, List.length_nil]
    omega
  · intro i hi j hj h; simpa using h
  · intro i hi
    change i < 6 at hi
    interval_cases i
    exacts [H.ha, H.hb, H.hc, H.hd, H.he, H.hf]
  · intro i hi
    change i < 6 at hi
    rw [hexAdjL i hi]
    interval_cases i <;> simp [hex]
    · rw [H.na]
    · rw [H.nb]
    · rw [H.nc]
    · rw [H.nd']
    · rw [H.ne']
    · rw [H.nf]

/-- **No port adjacencies** (`proof.md` E5, first case): if no opposite ports are adjacent, the
ports of the hexagon are pairwise non-adjacent. -/
theorem portAdj_nil (h₁ : ¬ GAdj w T pa pd) (h₂ : ¬ GAdj w T pb pe) (h₃ : ¬ GAdj w T pc pf) :
    PortAdj hex w (hp a b c d e f pa pb pc pd pe pf) [] := by
  have key : ∀ x ∈ [pa, pb, pc, pd, pe, pf], ∀ y ∈ [pa, pb, pc, pd, pe, pf], x ≠ y →
      w s(x, y) = 0 := by
    have ma := H.pa_mem; have mb := H.pb_mem; have mc := H.pc_mem; have md := H.pd_mem
    have me := H.pe_mem; have mf := H.pf_mem
    have q₁ := H.q₁; have q₂ := H.q₂; have q₃ := H.q₃; have q₄ := H.q₄; have q₅ := H.q₅
    have q₆ := H.q₆; have r₁ := H.r₁; have r₂ := H.r₂; have r₃ := H.r₃; have r₄ := H.r₄
    have r₅ := H.r₅; have r₆ := H.r₆
    intro x hx y hy hxy
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hxy
      | exact w_eq_zero_of_not_gadj ‹_› ‹_› hxy ‹_›
      | exact w_eq_zero_of_not_gadj ‹_› ‹_› hxy (fun h => ‹¬ GAdj w T _ _› h.symm)
  intro i hi j hj hij
  have hE := H.frameEmb
  simp only [List.not_mem_nil, or_self, iff_false, not_not]
  have hmem : ∀ k ∈ hex.port, hp a b c d e f pa pb pc pd pe pf k ∈ [pa, pb, pc, pd, pe, pf] := by
    intro k hk
    simp only [hex, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hp]
  exact key _ (hmem i hi) _ (hmem j hj) fun h => hij (hE.pinj i hi j hj h)

/-- **Rotating the hexagon** `abcdef ↦ bcdefa`. -/
theorem rotate : Hex w T b c d e f a pb pc pd pe pf pa := by
  refine ⟨H.hb, H.hc, H.hd, H.he, H.hf, H.ha, ?_, ?_, H.nc, H.nd', H.ne', ?_, H.na, H.q₂, H.q₃,
    H.q₄, H.q₅, H.q₆, H.q₁, H.r₂, H.r₃, H.r₄, H.r₅, H.r₆, H.r₁⟩
  · have p1 : [a, b, c, d, e, f, pa, pb, pc, pd, pe, pf].Perm
        [b, c, d, e, f, a, pa, pb, pc, pd, pe, pf] :=
      (List.perm_middle (l₁ := [b, c, d, e, f]) (a := a) (l₂ := [pa, pb, pc, pd, pe, pf])).symm
    have p2 : [b, c, d, e, f, a, pa, pb, pc, pd, pe, pf].Perm
        [b, c, d, e, f, a, pb, pc, pd, pe, pf, pa] :=
      List.Perm.append_left [b, c, d, e, f, a]
        (List.perm_append_singleton pa [pb, pc, pd, pe, pf]).symm
    exact (p1.trans p2).nodup_iff.1 H.nd
  · rw [H.nb, insert_comm]
  · rw [H.nf, insert_comm]

end Hex

/-! ### `θ(3,3,3)` -/

/-- **`θ(3,3,3)` with its outside vertices** (`proof.md` E3, E5): the hexagon `a … f` with
`pa ∼ pd`; the outside vertices `pb, pc, pe, pf` (ports of `b, c, e, f`) and `xa, xd` (third
neighbours of `pa, pd`); all fourteen distinct; and the nine adjacencies among the outside vertices
other than the six of `thetaPairs` are absent. -/
structure Theta (w : Sym2 V → ℕ) (T : Finset V) (a b c d e f pa pd pb pc pe pf xa xd : V) :
    Prop where
  ha : a ∈ T
  hb : b ∈ T
  hc : c ∈ T
  hd : d ∈ T
  he : e ∈ T
  hf : f ∈ T
  hpa : pa ∈ T
  hpd : pd ∈ T
  nd : [a, b, c, d, e, f, pa, pd, pb, pc, pe, pf, xa, xd].Nodup
  na : nbrs w T a = {b, f, pa}
  nb : nbrs w T b = {a, c, pb}
  nc : nbrs w T c = {b, d, pc}
  nd' : nbrs w T d = {c, e, pd}
  ne' : nbrs w T e = {d, f, pe}
  nf : nbrs w T f = {a, e, pf}
  npa : nbrs w T pa = {a, pd, xa}
  npd : nbrs w T pd = {d, pa, xd}
  x₁ : ¬ GAdj w T pb pc
  x₂ : ¬ GAdj w T pe pf
  x₃ : ¬ GAdj w T pb pf
  x₄ : ¬ GAdj w T pc pe
  x₅ : ¬ GAdj w T pb xa
  x₆ : ¬ GAdj w T pf xa
  x₇ : ¬ GAdj w T pc xd
  x₈ : ¬ GAdj w T pe xd
  x₉ : ¬ GAdj w T xa xd

/-- **The `θ` of a hexagon with adjacent opposite ports** `pa ∼ pd`, at girth 6. -/
theorem Hex.theta (hG : IsCubicMG w T) (hs : IsSimpleMG w T) (hg : GirthGe 6 w T)
    {a b c d e f pa pb pc pd pe pf : V} (H : Hex w T a b c d e f pa pb pc pd pe pf)
    (had : GAdj w T pa pd) : ∃ xa xd, Theta w T a b c d e f pa pd pb pc pe pf xa xd := by
  have hnd' := H.nd
  nodup_split hnd'
  obtain ⟨⟨nab, nac, nad, nae, naf, napa, napb, napc, napd, nape, napf⟩,
    ⟨nbc, nbd, nbe, nbf, nbpa, nbpb, nbpc, nbpd, nbpe, nbpf⟩,
    ⟨ncd, nce, ncf, ncpa, ncpb, ncpc, ncpd, ncpe, ncpf⟩,
    ⟨nde, ndf, ndpa, ndpb, ndpc, ndpd, ndpe, ndpf⟩, ⟨nef, nepa, nepb, nepc, nepd, nepe, nepf⟩,
    ⟨nfpa, nfpb, nfpc, nfpd, nfpe, nfpf⟩, ⟨papb, papc, papd, pape, papf⟩,
    ⟨pbpc, pbpd, pbpe, pbpf⟩, ⟨pcpd, pcpe, pcpf⟩, ⟨pdpe, pdpf⟩, pepf⟩ := hnd'
  have h3 : ∀ x ∈ T, (nbrs w T x).card = 3 := fun x hx => card_nbrs_of_simple hG hs hx
  have T3 := fun {x y z : V} => hg.no3 (by norm_num) (a := x) (b := y) (c := z)
  have T4 := fun {x y z u : V} => hg.no4 (by norm_num) (a := x) (b := y) (c := z) (d := u)
  have T5 := fun {x y z u t : V} => hg.no5 (le_refl 6) (a := x) (b := y) (c := z) (d := u) (e := t)
  have hab := gadj_of_mem_nbrs H.ha (by rw [H.na]; simp : b ∈ nbrs w T a)
  have haf := gadj_of_mem_nbrs H.ha (by rw [H.na]; simp : f ∈ nbrs w T a)
  have hapa := gadj_of_mem_nbrs H.ha (by rw [H.na]; simp : pa ∈ nbrs w T a)
  have hbc := gadj_of_mem_nbrs H.hb (by rw [H.nb]; simp : c ∈ nbrs w T b)
  have hbpb := gadj_of_mem_nbrs H.hb (by rw [H.nb]; simp : pb ∈ nbrs w T b)
  have hcd := gadj_of_mem_nbrs H.hc (by rw [H.nc]; simp : d ∈ nbrs w T c)
  have hcpc := gadj_of_mem_nbrs H.hc (by rw [H.nc]; simp : pc ∈ nbrs w T c)
  have hde := gadj_of_mem_nbrs H.hd (by rw [H.nd']; simp : e ∈ nbrs w T d)
  have hdpd := gadj_of_mem_nbrs H.hd (by rw [H.nd']; simp : pd ∈ nbrs w T d)
  have hef := gadj_of_mem_nbrs H.he (by rw [H.ne']; simp : f ∈ nbrs w T e)
  have hepe := gadj_of_mem_nbrs H.he (by rw [H.ne']; simp : pe ∈ nbrs w T e)
  have hfpf := gadj_of_mem_nbrs H.hf (by rw [H.nf]; simp : pf ∈ nbrs w T f)
  have mpa := H.pa_mem
  have mpd := H.pd_mem
  obtain ⟨xa, hxa, hxaa, hxapd, npa⟩ := exists_third (h3 pa mpa) (mem_nbrs_of_gadj hapa.symm)
    (mem_nbrs_of_gadj had) napd
  obtain ⟨xd, hxd, hxdd, hxdpa, npd⟩ := exists_third (h3 pd mpd) (mem_nbrs_of_gadj hdpd.symm)
    (mem_nbrs_of_gadj had.symm) ndpa
  have Gxa := gadj_of_mem_nbrs mpa hxa
  have Gxd := gadj_of_mem_nbrs mpd hxd
  have xapa : xa ≠ pa := ne_of_nbrs hxa
  have xdpd : xd ≠ pd := ne_of_nbrs hxd
  have xab : xa ≠ b := by rintro rfl; exact T3 hab Gxa.symm hapa.symm
  have xac : xa ≠ c := by rintro rfl; exact T4 hab hbc Gxa.symm hapa.symm nac nbpa
  have xad : xa ≠ d := by rintro rfl; exact T3 Gxa hdpd had.symm
  have xae : xa ≠ e := by rintro rfl; exact T4 haf hef.symm Gxa.symm hapa.symm nae nfpa
  have xaf : xa ≠ f := by rintro rfl; exact T3 haf Gxa.symm hapa.symm
  have xapb : xa ≠ pb := by rintro rfl; exact H.q₁ Gxa
  have xapc : xa ≠ pc := by rintro rfl; exact H.r₁ Gxa
  have xape : xa ≠ pe := by rintro rfl; exact H.r₅ Gxa.symm
  have xapf : xa ≠ pf := by rintro rfl; exact H.q₆ Gxa.symm
  have xaxd : xa ≠ xd := by rintro rfl; exact T3 had Gxd Gxa.symm
  have xdc : xd ≠ c := by rintro rfl; exact T3 hcd hdpd Gxd
  have xdb : xd ≠ b := by
    rintro rfl; exact T4 hcd.symm hbc.symm Gxd.symm hdpd.symm (Ne.symm nbd) ncpd
  have xda : xd ≠ a := by rintro rfl; exact T3 hapa had Gxd
  have xde : xd ≠ e := by rintro rfl; exact T3 hde Gxd.symm hdpd.symm
  have xdf : xd ≠ f := by rintro rfl; exact T4 hde hef Gxd.symm hdpd.symm ndf nepd
  have xdpc : xd ≠ pc := by rintro rfl; exact H.q₃ Gxd.symm
  have xdpe : xd ≠ pe := by rintro rfl; exact H.q₄ Gxd
  have xdpb : xd ≠ pb := by rintro rfl; exact H.r₂ Gxd.symm
  have xdpf : xd ≠ pf := by rintro rfl; exact H.r₄ Gxd
  refine ⟨xa, xd, H.ha, H.hb, H.hc, H.hd, H.he, H.hf, mpa, mpd, ?_, H.na, H.nb, H.nc, H.nd', H.ne',
    H.nf, npa, npd, H.q₂, H.q₅, fun h => H.r₆ h.symm, H.r₃, ?_, ?_, ?_, ?_, ?_⟩
  · refine nodup_of_getD a fun i j hij hj => ?_
    simp only [List.length_cons, List.length_nil] at hj
    interval_cases j <;> interval_cases i <;>
      simp only [List.getD_cons_succ, List.getD_cons_zero] <;>
      first | assumption | exact Ne.symm ‹_›
  · intro h
    exact T5 hbpb.symm hab.symm hapa Gxa h.symm (Ne.symm napb) (Ne.symm papb) nbpa
      (Ne.symm xab) (Ne.symm hxaa)
  · intro h
    exact T5 hfpf.symm haf.symm hapa Gxa h.symm (Ne.symm napf) (Ne.symm papf) nfpa
      (Ne.symm xaf) (Ne.symm hxaa)
  · intro h
    exact T5 hcpc.symm hcd hdpd Gxd h.symm (Ne.symm ndpc) pcpd ncpd (Ne.symm xdc) (Ne.symm hxdd)
  · intro h
    exact T5 hepe.symm hde.symm hdpd Gxd h.symm (Ne.symm ndpe) (Ne.symm pdpe) nepd (Ne.symm xde)
      (Ne.symm hxdd)
  · intro h
    exact T4 Gxa.symm had Gxd h.symm hxapd (Ne.symm hxdpa)

theorem thetaAdjL : ∀ i < 8, (List.range theta.k).filter (theta.adjB i) =
    [[1, 5, 6], [0, 2], [1, 3], [2, 4, 7], [3, 5], [0, 4], [0, 7], [3, 6]].getD i [] := by decide

/-- The port positions of `θ` in the vertex list. -/
def thetaσ : ℕ → ℕ := fun i => [0, 8, 9, 0, 10, 11, 12, 13].getD i 0

/-- The nine pairs of `θ`-ports that cannot be adjacent at girth 6. -/
def thetaExcl : List (ℕ × ℕ) := [(1, 2), (4, 5), (1, 5), (2, 4), (1, 6), (5, 6), (2, 7), (4, 7), (6, 7)]

theorem theta_pairs_cases : ∀ i ∈ theta.port, ∀ j ∈ theta.port, i ≠ j →
    (i, j) ∈ thetaPairs ∨ (j, i) ∈ thetaPairs ∨ (i, j) ∈ thetaExcl ∨ (j, i) ∈ thetaExcl := by
  decide

theorem thetaPairs_asymm : ∀ e ∈ thetaPairs, (e.2, e.1) ∉ thetaPairs := by decide

theorem thetaExcl_not : ∀ e ∈ thetaExcl, e ∉ thetaPairs ∧ (e.2, e.1) ∉ thetaPairs := by decide

namespace Theta

variable {a b c d e f pa pd pb pc pe pf xa xd : V}
  (Θ : Theta w T a b c d e f pa pd pb pc pe pf xa xd)
include Θ

/-- The vertex list of `θ` and its outside vertices. -/
def tL (a b c d e f pa pd pb pc pe pf xa xd : V) : List V :=
  [a, b, c, d, e, f, pa, pd, pb, pc, pe, pf, xa, xd]

/-- The frame vertices of `θ`. -/
def tv (a b c d e f pa pd pb pc pe pf xa xd : V) : ℕ → V :=
  ((tL a b c d e f pa pd pb pc pe pf xa xd).getD · a)

/-- The ports of `θ`: `1 ↦ pb`, `2 ↦ pc`, `4 ↦ pe`, `5 ↦ pf`, `6 ↦ xa`, `7 ↦ xd`. -/
def tp (a b c d e f pa pd pb pc pe pf xa xd : V) : ℕ → V :=
  fun i => (tL a b c d e f pa pd pb pc pe pf xa xd).getD (thetaσ i) a

theorem pb_mem : pb ∈ T := mem_S_of_nbrs (by rw [Θ.nb]; simp : pb ∈ nbrs w T b)
theorem pc_mem : pc ∈ T := mem_S_of_nbrs (by rw [Θ.nc]; simp : pc ∈ nbrs w T c)
theorem pe_mem : pe ∈ T := mem_S_of_nbrs (by rw [Θ.ne']; simp : pe ∈ nbrs w T e)
theorem pf_mem : pf ∈ T := mem_S_of_nbrs (by rw [Θ.nf]; simp : pf ∈ nbrs w T f)
theorem xa_mem : xa ∈ T := mem_S_of_nbrs (by rw [Θ.npa]; simp : xa ∈ nbrs w T pa)
theorem xd_mem : xd ∈ T := mem_S_of_nbrs (by rw [Θ.npd]; simp : xd ∈ nbrs w T pd)

/-- **The `θ(3,3,3)` frame** (`FrameEmb theta`). -/
theorem frameEmb : FrameEmb theta w T (tv a b c d e f pa pd pb pc pe pf xa xd)
    (tp a b c d e f pa pd pb pc pe pf xa xd) := by
  refine FrameEmb.of_list theta_wf a Θ.nd (σ := thetaσ) (by simp [theta]) ?_ (by decide) ?_ ?_
  · intro i hi
    simp only [theta, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [thetaσ, theta]
  · intro i hi
    change i < 8 at hi
    interval_cases i
    exacts [Θ.ha, Θ.hb, Θ.hc, Θ.hd, Θ.he, Θ.hf, Θ.hpa, Θ.hpd]
  · intro i hi
    change i < 8 at hi
    rw [thetaAdjL i hi]
    interval_cases i <;> simp [theta, thetaσ]
    · rw [Θ.na]
    · rw [Θ.nb]
    · rw [Θ.nc]
    · rw [Θ.nd']
    · rw [Θ.ne']
    · rw [Θ.nf]
    · rw [Θ.npa]
    · rw [Θ.npd]

/-- The nine excluded pairs are not adjacent. -/
theorem excl_zero : ∀ q ∈ thetaExcl,
    w s(tp a b c d e f pa pd pb pc pe pf xa xd q.1, tp a b c d e f pa pd pb pc pe pf xa xd q.2) = 0 := by
  have hnd := Θ.nd
  have hinj : ∀ i j, i < 14 → j < 14 → i ≠ j →
      (tL a b c d e f pa pd pb pc pe pf xa xd).getD i a ≠
        (tL a b c d e f pa pd pb pc pe pf xa xd).getD j a :=
    fun i j hi hj hij h => hij (getD_inj_of_nodup hnd a (by simpa [tL] using hi)
      (by simpa [tL] using hj) h)
  have mb := Θ.pb_mem; have mc := Θ.pc_mem; have me := Θ.pe_mem; have mf := Θ.pf_mem
  have mxa := Θ.xa_mem; have mxd := Θ.xd_mem
  intro p hp
  simp only [thetaExcl, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [tp, thetaσ, tL, List.getD_cons_succ, List.getD_cons_zero]
  · exact w_eq_zero_of_not_gadj mb mc (hinj 8 9 (by norm_num) (by norm_num) (by norm_num)) Θ.x₁
  · exact w_eq_zero_of_not_gadj me mf (hinj 10 11 (by norm_num) (by norm_num) (by norm_num)) Θ.x₂
  · exact w_eq_zero_of_not_gadj mb mf (hinj 8 11 (by norm_num) (by norm_num) (by norm_num)) Θ.x₃
  · exact w_eq_zero_of_not_gadj mc me (hinj 9 10 (by norm_num) (by norm_num) (by norm_num)) Θ.x₄
  · exact w_eq_zero_of_not_gadj mb mxa (hinj 8 12 (by norm_num) (by norm_num) (by norm_num)) Θ.x₅
  · exact w_eq_zero_of_not_gadj mf mxa (hinj 11 12 (by norm_num) (by norm_num) (by norm_num)) Θ.x₆
  · exact w_eq_zero_of_not_gadj mc mxd (hinj 9 13 (by norm_num) (by norm_num) (by norm_num)) Θ.x₇
  · exact w_eq_zero_of_not_gadj me mxd (hinj 10 13 (by norm_num) (by norm_num) (by norm_num)) Θ.x₈
  · exact w_eq_zero_of_not_gadj mxa mxd (hinj 12 13 (by norm_num) (by norm_num) (by norm_num)) Θ.x₉

/-- The adjacencies among the outside vertices of `θ`: the pairs of `thetaPairs` that are
adjacent. -/
def adjPairs (w : Sym2 V → ℕ) (a b c d e f pa pd pb pc pe pf xa xd : V) : List (ℕ × ℕ) :=
  thetaPairs.filter fun p =>
    decide (w s(tp a b c d e f pa pd pb pc pe pf xa xd p.1, tp a b c d e f pa pd pb pc pe pf xa xd p.2) ≠ 0)

theorem adjPairs_sublist : adjPairs w a b c d e f pa pd pb pc pe pf xa xd ∈ thetaPairs.sublists :=
  List.mem_sublists.2 List.filter_sublist

/-- **The outside vertices of `θ`** (`proof.md` E3, E5): their adjacencies are exactly the pairs
`adjPairs ⊆ thetaPairs`. -/
theorem portAdj : PortAdj theta w (tp a b c d e f pa pd pb pc pe pf xa xd)
    (adjPairs w a b c d e f pa pd pb pc pe pf xa xd) := by
  have hex := Θ.excl_zero
  set q := tp a b c d e f pa pd pb pc pe pf xa xd
  intro i hi j hj hij
  have hA : ∀ x y, (x, y) ∈ adjPairs w a b c d e f pa pd pb pc pe pf xa xd ↔
      (x, y) ∈ thetaPairs ∧ w s(q x, q y) ≠ 0 := by
    intro x y; simp [adjPairs, q]
  rw [hA, hA]
  rcases theta_pairs_cases i hi j hj hij with h | h | h | h
  · have h' := thetaPairs_asymm _ h
    simp only [h, true_and, h', false_and, or_false]
  · have h' := thetaPairs_asymm _ h
    simp only [h, true_and, h', false_and, false_or]
    rw [Sym2.eq_swap]
  · obtain ⟨h1, h2⟩ := thetaExcl_not _ h
    simp only [h1, false_and, h2, or_self, iff_false, not_not]
    exact hex _ h
  · obtain ⟨h1, h2⟩ := thetaExcl_not _ h
    simp only at h1 h2
    simp only [h1, false_and, h2, or_self, iff_false, not_not]
    rw [Sym2.eq_swap]
    exact hex _ h

end Theta

/-- In a connected graph, a vertex set closed under neighbours and meeting `T` contains `T`. -/
theorem subset_of_nbrs_closed {w : Sym2 V → ℕ} {T : Finset V} (hconn : GConn w T) {K : Finset V}
    {x : V} (hxK : x ∈ K) (hxT : x ∈ T) (hcl : ∀ y ∈ K, nbrs w T y ⊆ K) : T ⊆ K := by
  intro z hz
  have hr := hconn.2 x hxT z hz
  clear hz
  induction hr with
  | refl => exact hxK
  | tail _ hadj ih => exact hcl _ ih (mem_nbrs_of_gadj hadj)

/-- **The Heawood pattern** (`proof.md` E3): if all six adjacencies of `thetaPairs` are present,
the fourteen vertices are closed under neighbours, so `G` is the Heawood graph and `n = 14`. -/
theorem Theta.card_of_full (hG : IsCubicMG w T) (hs : IsSimpleMG w T) (hconn : GConn w T)
    {a b c d e f pa pd pb pc pe pf xa xd : V} (Θ : Theta w T a b c d e f pa pd pb pc pe pf xa xd)
    (hfull : Theta.adjPairs w a b c d e f pa pd pb pc pe pf xa xd = thetaPairs) : T.card = 14 := by
  have hnd := Θ.nd
  have hadj : ∀ p ∈ thetaPairs,
      w s(Theta.tp a b c d e f pa pd pb pc pe pf xa xd p.1,
        Theta.tp a b c d e f pa pd pb pc pe pf xa xd p.2) ≠ 0 := by
    intro p hp
    rw [← hfull] at hp
    simpa [Theta.adjPairs] using (List.mem_filter.1 hp).2
  have mb := Θ.pb_mem; have mc := Θ.pc_mem; have me := Θ.pe_mem; have mf := Θ.pf_mem
  have mxa := Θ.xa_mem; have mxd := Θ.xd_mem
  have D : ∀ i j, i < 14 → j < 14 → i ≠ j →
      (Theta.tL a b c d e f pa pd pb pc pe pf xa xd).getD i a ≠
        (Theta.tL a b c d e f pa pd pb pc pe pf xa xd).getD j a :=
    fun i j hi hj hij h => hij (getD_inj_of_nodup hnd a (by simpa [Theta.tL] using hi)
      (by simpa [Theta.tL] using hj) h)
  have h3 : ∀ x ∈ T, (nbrs w T x).card = 3 := fun x hx => card_nbrs_of_simple hG hs hx
  have N : ∀ {x y : V}, x ∈ T → y ∈ T → x ≠ y → w s(x, y) ≠ 0 → y ∈ nbrs w T x :=
    fun hx hy hxy hw => mem_nbrs.2 ⟨Ne.symm hxy, hy, hw⟩
  have S' : ∀ {x y : V}, w s(x, y) ≠ 0 → w s(y, x) ≠ 0 := fun h => by rwa [Sym2.eq_swap]
  have a14 := hadj (1, 4) (by decide)
  have a25 := hadj (2, 5) (by decide)
  have a17 := hadj (1, 7) (by decide)
  have a26 := hadj (2, 6) (by decide)
  have a46 := hadj (4, 6) (by decide)
  have a57 := hadj (5, 7) (by decide)
  simp only [Theta.tp, Theta.tL, thetaσ, List.getD_cons_succ, List.getD_cons_zero] at a14 a25 a17 a26 a46 a57
  have bpe : b ≠ pe := by simpa [Theta.tL] using D 1 10 (by norm_num) (by norm_num) (by norm_num)
  have bxd : b ≠ xd := by simpa [Theta.tL] using D 1 13 (by norm_num) (by norm_num) (by norm_num)
  have pexd : pe ≠ xd := by simpa [Theta.tL] using D 10 13 (by norm_num) (by norm_num) (by norm_num)
  have cpf : c ≠ pf := by simpa [Theta.tL] using D 2 11 (by norm_num) (by norm_num) (by norm_num)
  have cxa : c ≠ xa := by simpa [Theta.tL] using D 2 12 (by norm_num) (by norm_num) (by norm_num)
  have pfxa : pf ≠ xa := by simpa [Theta.tL] using D 11 12 (by norm_num) (by norm_num) (by norm_num)
  have epb : e ≠ pb := by simpa [Theta.tL] using D 4 8 (by norm_num) (by norm_num) (by norm_num)
  have exa : e ≠ xa := by simpa [Theta.tL] using D 4 12 (by norm_num) (by norm_num) (by norm_num)
  have pbxa : pb ≠ xa := by simpa [Theta.tL] using D 8 12 (by norm_num) (by norm_num) (by norm_num)
  have fpc : f ≠ pc := by simpa [Theta.tL] using D 5 9 (by norm_num) (by norm_num) (by norm_num)
  have fxd : f ≠ xd := by simpa [Theta.tL] using D 5 13 (by norm_num) (by norm_num) (by norm_num)
  have pcxd : pc ≠ xd := by simpa [Theta.tL] using D 9 13 (by norm_num) (by norm_num) (by norm_num)
  have papc : pa ≠ pc := by simpa [Theta.tL] using D 6 9 (by norm_num) (by norm_num) (by norm_num)
  have pape : pa ≠ pe := by simpa [Theta.tL] using D 6 10 (by norm_num) (by norm_num) (by norm_num)
  have pcpe : pc ≠ pe := by simpa [Theta.tL] using D 9 10 (by norm_num) (by norm_num) (by norm_num)
  have pdpb : pd ≠ pb := by simpa [Theta.tL] using D 7 8 (by norm_num) (by norm_num) (by norm_num)
  have pdpf : pd ≠ pf := by simpa [Theta.tL] using D 7 11 (by norm_num) (by norm_num) (by norm_num)
  have pbpf : pb ≠ pf := by simpa [Theta.tL] using D 8 11 (by norm_num) (by norm_num) (by norm_num)
  have bpb : b ∈ nbrs w T pb := mem_nbrs_symm Θ.hb (by rw [Θ.nb]; simp)
  have cpc : c ∈ nbrs w T pc := mem_nbrs_symm Θ.hc (by rw [Θ.nc]; simp)
  have epe : e ∈ nbrs w T pe := mem_nbrs_symm Θ.he (by rw [Θ.ne']; simp)
  have fpf : f ∈ nbrs w T pf := mem_nbrs_symm Θ.hf (by rw [Θ.nf]; simp)
  have paxa : pa ∈ nbrs w T xa := mem_nbrs_symm Θ.hpa (by rw [Θ.npa]; simp)
  have pdxd : pd ∈ nbrs w T xd := mem_nbrs_symm Θ.hpd (by rw [Θ.npd]; simp)
  have npb : nbrs w T pb = {b, pe, xd} := nbrs_eq_of_three (h3 pb mb) bpb
    (N mb me (by simpa [Theta.tL] using D 8 10 (by norm_num) (by norm_num) (by norm_num)) a14) (N mb mxd (by simpa [Theta.tL] using D 8 13 (by norm_num) (by norm_num) (by norm_num))
      a17) bpe bxd pexd
  have npc : nbrs w T pc = {c, pf, xa} := nbrs_eq_of_three (h3 pc mc) cpc
    (N mc mf (by simpa [Theta.tL] using D 9 11 (by norm_num) (by norm_num) (by norm_num)) a25)
    (N mc mxa (by simpa [Theta.tL] using D 9 12 (by norm_num) (by norm_num) (by norm_num)) a26)
    cpf cxa pfxa
  have npe : nbrs w T pe = {e, pb, xa} := nbrs_eq_of_three (h3 pe me) epe
    (N me mb (by simpa [Theta.tL] using D 10 8 (by norm_num) (by norm_num) (by norm_num)) (S' a14))
    (N me mxa (by simpa [Theta.tL] using D 10 12 (by norm_num) (by norm_num) (by norm_num)) a46)
    epb exa pbxa
  have npf : nbrs w T pf = {f, pc, xd} := nbrs_eq_of_three (h3 pf mf) fpf
    (N mf mc (by simpa [Theta.tL] using D 11 9 (by norm_num) (by norm_num) (by norm_num)) (S' a25))
    (N mf mxd (by simpa [Theta.tL] using D 11 13 (by norm_num) (by norm_num) (by norm_num)) a57)
    fpc fxd pcxd
  have nxa : nbrs w T xa = {pa, pc, pe} := nbrs_eq_of_three (h3 xa mxa) paxa
    (N mxa mc (by simpa [Theta.tL] using D 12 9 (by norm_num) (by norm_num) (by norm_num)) (S' a26))
    (N mxa me (by simpa [Theta.tL] using D 12 10 (by norm_num) (by norm_num) (by norm_num)) (S' a46))
    papc pape pcpe
  have nxd : nbrs w T xd = {pd, pb, pf} := nbrs_eq_of_three (h3 xd mxd) pdxd
    (N mxd mb (by simpa [Theta.tL] using D 13 8 (by norm_num) (by norm_num) (by norm_num)) (S' a17))
    (N mxd mf (by simpa [Theta.tL] using D 13 11 (by norm_num) (by norm_num) (by norm_num)) (S' a57))
    pdpb pdpf pbpf
  have hcl : ∀ y ∈ (Theta.tL a b c d e f pa pd pb pc pe pf xa xd).toFinset,
      nbrs w T y ⊆ (Theta.tL a b c d e f pa pd pb pc pe pf xa xd).toFinset := by
    intro y hy
    rw [List.mem_toFinset] at hy
    simp only [Theta.tL, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl <;>
      (first
        | rw [Θ.na] | rw [Θ.nb] | rw [Θ.nc] | rw [Θ.nd'] | rw [Θ.ne'] | rw [Θ.nf] | rw [Θ.npa]
        | rw [Θ.npd] | rw [npb] | rw [npc] | rw [npe] | rw [npf] | rw [nxa] | rw [nxd]) <;>
      (intro z hz
       rw [List.mem_toFinset]
       simp only [mem_insert, mem_singleton] at hz
       rcases hz with rfl | rfl | rfl <;> simp only [Theta.tL, List.mem_cons, true_or, or_true])
  have hTK : T ⊆ (Theta.tL a b c d e f pa pd pb pc pe pf xa xd).toFinset :=
    subset_of_nbrs_closed hconn (x := a) (List.mem_toFinset.2 (by simp [Theta.tL])) Θ.ha hcl
  have hKT : (Theta.tL a b c d e f pa pd pb pc pe pf xa xd).toFinset ⊆ T := by
    have m1 := Θ.ha; have m2 := Θ.hb; have m3 := Θ.hc; have m4 := Θ.hd; have m5 := Θ.he
    have m6 := Θ.hf; have m7 := Θ.hpa; have m8 := Θ.hpd
    intro y hy
    rw [List.mem_toFinset] at hy
    simp only [Theta.tL, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl <;> assumption
  rw [subset_antisymm hTK hKT]
  exact List.toFinset_card_of_nodup hnd

end Eppstein
