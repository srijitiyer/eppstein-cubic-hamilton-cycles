import EppsteinThmBGen

/-!
# Frames: isomorphism transfer and the bad-child decomposition (Milestone 4)

The closure checks of Milestone 5 (`proof.md` Part A, Lemma 3; §E1; D5) run on explicit graphs on
`Fin N` (*frames*): a core, member components and stub edges. This file gives the two generic facts
that connect a real graph `H = (w, S)` of the induction to a frame.

**Frame transfer** (`IsoOn`, `frame_transfer`). `IsoOn f w' S' w S` says that `f` maps `(w', S')`
isomorphically onto `(w, S)`: injective on `S'`, image `S`, adjacency preserved. Then
* `pm`, the edge count, `k` and `φ` agree (`IsoOn.pm_eq`, `IsoOn.card_edges`, `IsoOn.kk_eq`,
  `IsoOn.phi_eq`);
* degrees, connectivity, girth and membership of the class agree (`IsoOn.card_nbrs`,
  `IsoOn.gconn_iff`, `IsoOn.girthGe_iff`, `IsoOn.inClass_iff`);
* isomorphisms compose (`IsoOn.comp`).

`pm_eq` is proved by vertex expansion along `f` (no bijection of matchings is needed), girth by
mapping cycles forward and pulling them back along `Function.invFunOn`.

**Exceptional sets given by isomorphism** (`IsoExc mem w S`): `(w, S)` is isomorphic to a member
`wM ∈ mem n` on `Fin n`. It is invariant under isomorphism (`IsoExc.of_isoOn`), and member data
`φ(member) ≤ 1` gives the hypothesis `MemberHyp` of the induction (`memberHyp_isoExc`).

**The bad-child decomposition** (`family_complete`). For a connected `H`, a nonempty core
`T ⊆ S` and a bad child `S \ T` with `IsoExc` components:
* `S` is the disjoint union of `T` and the components of `S \ T`;
* each component is isomorphic to a member, by an explicit `IsoOn` from `Fin n`;
* each component contains a vertex adjacent to the core (a stub endpoint);
* every edge of `H` joins two core vertices, a core vertex and a component, or two vertices of the
  same component (`edge_cases`); no edge joins two different components.

Together with the configuration data of `EppsteinThmBGen` (`Cfg2.nx`, `Cfg3a.n₁`, …, which fix the
core edges and the number of stubs at each core vertex), these are the facts from which Milestone 5
builds, for a real `H` with a bad child, the frame on `Fin N` and the isomorphism `IsoOn` onto `H`.
-/

set_option linter.unusedSectionVars false

namespace Eppstein

open Finset

variable {V V' V'' : Type*} [DecidableEq V] [DecidableEq V'] [DecidableEq V'']

/-! ### Isomorphisms of proof-layer graphs -/

/-- `f` maps `(w', S')` **isomorphically** onto `(w, S)`: it is injective on `S'`, its image is
`S`, and it preserves adjacency between distinct vertices. -/
structure IsoOn (f : V' → V) (w' : Sym2 V' → ℕ) (S' : Finset V') (w : Sym2 V → ℕ)
    (S : Finset V) : Prop where
  inj : ∀ a ∈ S', ∀ b ∈ S', f a = f b → a = b
  image : S'.image f = S
  adj : ∀ a ∈ S', ∀ b ∈ S', a ≠ b → (w' s(a, b) ≠ 0 ↔ w s(f a, f b) ≠ 0)

namespace IsoOn

variable {f : V' → V} {w' : Sym2 V' → ℕ} {S' : Finset V'} {w : Sym2 V → ℕ} {S : Finset V}

theorem mem_of_mem (h : IsoOn f w' S' w S) {a : V'} (ha : a ∈ S') : f a ∈ S :=
  h.image ▸ Finset.mem_image_of_mem f ha

theorem exists_pre (h : IsoOn f w' S' w S) {v : V} (hv : v ∈ S) : ∃ a ∈ S', f a = v := by
  rw [← h.image, Finset.mem_image] at hv
  exact hv

theorem ne_of_ne (h : IsoOn f w' S' w S) {a b : V'} (ha : a ∈ S') (hb : b ∈ S') (hab : a ≠ b) :
    f a ≠ f b := fun e => hab (h.inj a ha b hb e)

theorem card_eq (h : IsoOn f w' S' w S) : S.card = S'.card := by
  rw [← h.image, card_image_of_injOn]
  intro a ha b hb e
  exact h.inj a ha b hb e

theorem gAdj_iff (h : IsoOn f w' S' w S) {a b : V'} (ha : a ∈ S') (hb : b ∈ S') :
    GAdj w S (f a) (f b) ↔ GAdj w' S' a b := by
  constructor
  · rintro ⟨-, -, hne, hw⟩
    have hab : a ≠ b := fun e => hne (by rw [e])
    exact ⟨ha, hb, hab, (h.adj a ha b hb hab).2 hw⟩
  · rintro ⟨-, -, hab, hw⟩
    exact ⟨h.mem_of_mem ha, h.mem_of_mem hb, h.ne_of_ne ha hb hab, (h.adj a ha b hb hab).1 hw⟩

/-- The neighbours of `f a` are the images of the neighbours of `a`. -/
theorem nbrs_eq (h : IsoOn f w' S' w S) {a : V'} (ha : a ∈ S') :
    nbrs w S (f a) = (nbrs w' S' a).image f := by
  ext v
  rw [Finset.mem_image]
  constructor
  · intro hv
    obtain ⟨hvne, hvS, hw⟩ := mem_nbrs.1 hv
    obtain ⟨b, hb, rfl⟩ := h.exists_pre hvS
    have hba : b ≠ a := fun e => hvne (by rw [e])
    exact ⟨b, mem_nbrs.2 ⟨hba, hb, (h.adj a ha b hb hba.symm).2 hw⟩, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨hba, hbS, hw⟩ := mem_nbrs.1 hb
    exact mem_nbrs.2 ⟨h.ne_of_ne hbS ha hba, h.mem_of_mem hbS, (h.adj a ha b hbS hba.symm).1 hw⟩

/-- **Degrees are preserved.** -/
theorem card_nbrs (h : IsoOn f w' S' w S) {a : V'} (ha : a ∈ S') :
    (nbrs w S (f a)).card = (nbrs w' S' a).card := by
  rw [h.nbrs_eq ha, card_image_of_injOn]
  intro b hb c hc e
  exact h.inj b (nbrs_subset_self a (mem_coe.1 hb)) c (nbrs_subset_self a (mem_coe.1 hc)) e

/-- The restriction to a subset. -/
theorem restrict (h : IsoOn f w' S' w S) {A' : Finset V'} (hA : A' ⊆ S') :
    IsoOn f w' A' w (A'.image f) :=
  ⟨fun a ha b hb e => h.inj a (hA ha) b (hA hb) e, rfl,
    fun a ha b hb hab => h.adj a (hA ha) b (hA hb) hab⟩

theorem image_erase (h : IsoOn f w' S' w S) {A' : Finset V'} (hA : A' ⊆ S') {a : V'}
    (ha : a ∈ S') : (A'.erase a).image f = (A'.image f).erase (f a) := by
  ext v
  simp only [Finset.mem_image, mem_erase]
  constructor
  · rintro ⟨b, ⟨hba, hb⟩, rfl⟩
    exact ⟨h.ne_of_ne (hA hb) ha hba, b, hb, rfl⟩
  · rintro ⟨hv, b, hb, rfl⟩
    exact ⟨b, ⟨fun e => hv (by rw [e]), hb⟩, rfl⟩

theorem pm_image (h : IsoOn f w' S' w S) :
    ∀ A' : Finset V', A' ⊆ S' → pm w (A'.image f) = pm w' A' := by
  intro A'
  induction A' using Finset.strongInduction with
  | H A' ih =>
    intro hA
    rcases A'.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · rw [Finset.image_empty, pm_empty', pm_empty']
    · have hr := h.restrict hA
      rw [pm_expand hx, pm_expand (Finset.mem_image_of_mem f hx), hr.nbrs_eq hx, sum_image]
      · refine sum_congr rfl fun y hy => ?_
        have hyA : y ∈ A' := nbrs_subset_self x hy
        have hyx : y ≠ x := (mem_nbrs.1 hy).1
        rw [← h.image_erase hA (hA hx),
          ← h.image_erase ((erase_subset _ _).trans hA) (hA hyA)]
        exact ih _ (Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) (erase_ssubset hx))
          ((erase_subset _ _).trans ((erase_subset _ _).trans hA))
      · intro b hb c hc e
        exact h.inj b (hA (nbrs_subset_self x (mem_coe.1 hb))) c
          (hA (nbrs_subset_self x (mem_coe.1 hc))) e

/-- **`pm` is preserved.** -/
theorem pm_eq (h : IsoOn f w' S' w S) : pm w S = pm w' S' := by
  rw [← h.image]
  exact h.pm_image S' subset_rfl

/-- **The edge count is preserved** (by the handshake identity). -/
theorem card_edges (h : IsoOn f w' S' w S) : (edges w S).card = (edges w' S').card := by
  have e1 := sum_card_nbrs (w := w) S
  have e2 := sum_card_nbrs (w := w') S'
  have : ∑ v ∈ S, (nbrs w S v).card = ∑ a ∈ S', (nbrs w' S' a).card := by
    calc ∑ v ∈ S, (nbrs w S v).card = ∑ v ∈ S'.image f, (nbrs w S v).card := by rw [h.image]
      _ = ∑ a ∈ S', (nbrs w S (f a)).card := sum_image fun a ha b hb e => h.inj a ha b hb e
      _ = ∑ a ∈ S', (nbrs w' S' a).card := sum_congr rfl fun a ha => h.card_nbrs ha
  omega

theorem kk_eq (h : IsoOn f w' S' w S) : kk w S = kk w' S' := by
  unfold kk
  rw [h.card_edges, h.card_eq]

/-- **`φ` is preserved.** -/
theorem phi_eq (h : IsoOn f w' S' w S) : phi w S = phi w' S' := by
  unfold phi
  rw [h.pm_eq, h.kk_eq]

theorem reach_map (h : IsoOn f w' S' w S) {a b : V'} (hab : GReach w' S' a b) :
    GReach w S (f a) (f b) := by
  induction hab with
  | refl => exact Relation.ReflTransGen.refl
  | @tail c d _ hcd ih => exact ih.tail ((h.gAdj_iff hcd.1 hcd.2.1).2 hcd)

theorem reach_pull (h : IsoOn f w' S' w S) {a : V'} (ha : a ∈ S') {v : V}
    (hv : GReach w S (f a) v) : ∀ b ∈ S', f b = v → GReach w' S' a b := by
  induction hv with
  | refl =>
    intro b hb e
    rw [h.inj a ha b hb e.symm]
    exact Relation.ReflTransGen.refl
  | @tail c d _ hcd ih =>
    intro b hb e
    obtain ⟨c', hc', rfl⟩ := h.exists_pre hcd.1
    subst e
    exact (ih c' hc' rfl).tail ((h.gAdj_iff hc' hb).1 hcd)

/-- **Connectivity is preserved.** -/
theorem gconn_iff (h : IsoOn f w' S' w S) : GConn w S ↔ GConn w' S' := by
  constructor
  · rintro ⟨⟨v, hv⟩, hc⟩
    obtain ⟨a, ha, -⟩ := h.exists_pre hv
    exact ⟨⟨a, ha⟩, fun a ha b hb =>
      h.reach_pull ha (hc _ (h.mem_of_mem ha) _ (h.mem_of_mem hb)) b hb rfl⟩
  · rintro ⟨⟨a, ha⟩, hc⟩
    refine ⟨⟨f a, h.mem_of_mem ha⟩, fun u hu v hv => ?_⟩
    obtain ⟨a', ha', rfl⟩ := h.exists_pre hu
    obtain ⟨b', hb', rfl⟩ := h.exists_pre hv
    exact h.reach_map (hc a' ha' b' hb')

/-- A cycle of `(w', S')` maps to a cycle of `(w, S)`. -/
theorem isCycleL_map (h : IsoOn f w' S' w S) {a : V'} {t : List V'} (hc : IsCycleL w' S' a t) :
    IsCycleL w S (f a) (t.map f) := by
  obtain ⟨h1, h2, h3, h4⟩ := hc
  refine ⟨by rw [List.length_map]; exact h1, ?_, ?_, ?_⟩
  · have : (f a :: t.map f) = (a :: t).map f := rfl
    rw [this]
    exact h2.map_on fun x hx y hy e => h.inj x (h3 x hx) y (h3 y hy) e
  · intro v hv
    have : v ∈ (a :: t).map f := hv
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 this
    exact h.mem_of_mem (h3 x hx)
  · have : t.map f ++ [f a] = (t ++ [a]).map f := by simp
    rw [this, List.chain_map]
    exact h4.imp fun x y hxy => (h.gAdj_iff hxy.1 hxy.2.1).2 hxy

/-- **Girth is preserved.** -/
theorem girthGe_iff (h : IsoOn f w' S' w S) {g : ℕ} : GirthGe g w S ↔ GirthGe g w' S' := by
  constructor
  · intro hg a t hc
    have := hg _ _ (h.isCycleL_map hc)
    rwa [List.length_map] at this
  · intro hg a t hc
    obtain ⟨h1, h2, h3, h4⟩ := hc
    obtain ⟨a₀, ha₀, -⟩ := h.exists_pre (h3 a (by simp))
    haveI : Nonempty V' := ⟨a₀⟩
    set p := Function.invFunOn f (S' : Set V')
    have hpre : ∀ v ∈ S, p v ∈ S' ∧ f (p v) = v := fun v hv => by
      obtain ⟨b, hb, e⟩ := h.exists_pre hv
      have hex : ∃ b ∈ (S' : Set V'), f b = v := ⟨b, mem_coe.2 hb, e⟩
      exact ⟨mem_coe.1 (Function.invFunOn_mem hex), Function.invFunOn_eq hex⟩
    have hc' : IsCycleL w' S' (p a) (t.map p) := by
      refine ⟨by rw [List.length_map]; exact h1, ?_, ?_, ?_⟩
      · have : (p a :: t.map p) = (a :: t).map p := rfl
        rw [this]
        refine h2.map_on fun x hx y hy e => ?_
        rw [← (hpre x (h3 x hx)).2, ← (hpre y (h3 y hy)).2, e]
      · intro v hv
        have : v ∈ (a :: t).map p := hv
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 this
        exact (hpre x (h3 x hx)).1
      · have : t.map p ++ [p a] = (t ++ [a]).map p := by simp
        rw [this, List.chain_map]
        refine h4.imp fun x y hxy => ?_
        have hx := hpre x hxy.1
        have hy := hpre y hxy.2.1
        rw [← hx.2, ← hy.2] at hxy
        exact (h.gAdj_iff hx.1 hy.1).1 hxy
    have := hg _ _ hc'
    rwa [List.length_map] at this

/-- **Membership of the class is preserved.** -/
theorem inClass_iff (h : IsoOn f w' S' w S) {g : ℕ} : InClass g w S ↔ InClass g w' S' := by
  constructor
  · rintro ⟨hc, hmax, hgir, ⟨v, hv, hvd⟩⟩
    obtain ⟨a, ha, rfl⟩ := h.exists_pre hv
    refine ⟨h.gconn_iff.1 hc, fun b hb => ?_, h.girthGe_iff.1 hgir, ⟨a, ha, ?_⟩⟩
    · rw [← h.card_nbrs hb]; exact hmax _ (h.mem_of_mem hb)
    · rw [← h.card_nbrs ha]; exact hvd
  · rintro ⟨hc, hmax, hgir, ⟨a, ha, had⟩⟩
    refine ⟨h.gconn_iff.2 hc, fun v hv => ?_, h.girthGe_iff.2 hgir,
      ⟨f a, h.mem_of_mem ha, by rw [h.card_nbrs ha]; exact had⟩⟩
    obtain ⟨b, hb, rfl⟩ := h.exists_pre hv
    rw [h.card_nbrs hb]
    exact hmax b hb

/-- **Isomorphisms compose.** -/
theorem comp {g : V'' → V'} {w'' : Sym2 V'' → ℕ} {S'' : Finset V''}
    (hg : IsoOn g w'' S'' w' S') (hf : IsoOn f w' S' w S) : IsoOn (f ∘ g) w'' S'' w S where
  inj a ha b hb e := hg.inj a ha b hb (hf.inj _ (hg.mem_of_mem ha) _ (hg.mem_of_mem hb) e)
  image := by rw [← image_image, hg.image, hf.image]
  adj a ha b hb hab := (hg.adj a ha b hb hab).trans
    (hf.adj _ (hg.mem_of_mem ha) _ (hg.mem_of_mem hb) (hg.ne_of_ne ha hb hab))

/-- The identity. -/
theorem refl' (w : Sym2 V → ℕ) (S : Finset V) : IsoOn id w S w S :=
  ⟨fun _ _ _ _ e => e, image_id, fun _ _ _ _ _ => Iff.rfl⟩

end IsoOn

/-- **Frame transfer**: an isomorphism from a frame `(w', S')` onto `(w, S)` carries `φ`, the
class `𝒢_g` and the girth. -/
theorem frame_transfer {f : V' → V} {w' : Sym2 V' → ℕ} {S' : Finset V'} {w : Sym2 V → ℕ}
    {S : Finset V} (h : IsoOn f w' S' w S) {g : ℕ} :
    phi w S = phi w' S' ∧ pm w S = pm w' S' ∧ kk w S = kk w' S' ∧
      (InClass g w S ↔ InClass g w' S') ∧ (GirthGe g w S ↔ GirthGe g w' S') :=
  ⟨h.phi_eq, h.pm_eq, h.kk_eq, h.inClass_iff, h.girthGe_iff⟩

/-! ### Exceptional sets given by isomorphism to members -/

/-- `(w, S)` is **isomorphic to a member** of `mem`, a list of graphs on `Fin n` for each `n`. -/
def IsoExc (mem : (n : ℕ) → List (Sym2 (Fin n) → ℕ)) (w : Sym2 V → ℕ) (S : Finset V) : Prop :=
  ∃ n, ∃ wM ∈ mem n, ∃ e : Fin n → V, IsoOn e wM univ w S

/-- `IsoExc` is invariant under isomorphism. -/
theorem IsoExc.of_isoOn {mem : (n : ℕ) → List (Sym2 (Fin n) → ℕ)} {f : V' → V}
    {w' : Sym2 V' → ℕ} {S' : Finset V'} {w : Sym2 V → ℕ} {S : Finset V}
    (hE : IsoExc mem w' S') (hf : IsoOn f w' S' w S) : IsoExc mem w S := by
  obtain ⟨n, wM, hM, e, he⟩ := hE
  exact ⟨n, wM, hM, f ∘ e, he.comp hf⟩

/-- **Member data gives `MemberHyp`**: if every member has `φ ≤ 1`, so does every graph isomorphic to
a member. -/
theorem memberHyp_isoExc {mem : (n : ℕ) → List (Sym2 (Fin n) → ℕ)}
    (hM : ∀ n, ∀ wM ∈ mem n, phi wM (univ : Finset (Fin n)) ≤ 1) (g : ℕ) (w : Sym2 V → ℕ) :
    MemberHyp (IsoExc mem) g w := by
  intro S _ hE
  obtain ⟨n, wM, hwM, e, he⟩ := hE
  rw [he.phi_eq]
  exact hM n wM hwM

/-! ### The bad-child decomposition -/

/-- Adjacent vertices of `S \ T` lie in the same component. -/
theorem same_comp_of_adj {X : Finset V} {w : Sym2 V → ℕ} {a b : V} (ha : a ∈ X) (hb : b ∈ X)
    (hab : a ≠ b) (hw : w s(a, b) ≠ 0) : compOf w X a = compOf w X b :=
  compOf_eq_of_reach (Relation.ReflTransGen.single ⟨ha, hb, hab, hw⟩)

/-- **Every edge of `H` is a core edge, a stub, or an edge inside one component.** -/
theorem edge_cases {S T : Finset V} {w : Sym2 V → ℕ} {a b : V} (ha : a ∈ S) (hb : b ∈ S)
    (hab : a ≠ b) (hw : w s(a, b) ≠ 0) :
    (a ∈ T ∧ b ∈ T) ∨ (a ∈ T ∧ b ∈ S \ T) ∨ (a ∈ S \ T ∧ b ∈ T) ∨
      ∃ K ∈ comps w (S \ T), a ∈ K ∧ b ∈ K := by
  by_cases haT : a ∈ T <;> by_cases hbT : b ∈ T
  · exact Or.inl ⟨haT, hbT⟩
  · exact Or.inr (Or.inl ⟨haT, mem_sdiff.2 ⟨hb, hbT⟩⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨mem_sdiff.2 ⟨ha, haT⟩, hbT⟩))
  · have ha' : a ∈ S \ T := mem_sdiff.2 ⟨ha, haT⟩
    have hb' : b ∈ S \ T := mem_sdiff.2 ⟨hb, hbT⟩
    refine Or.inr (Or.inr (Or.inr ⟨compOf w (S \ T) a, mem_comps.2 ⟨a, ha', rfl⟩,
      self_mem_compOf ha', ?_⟩))
    rw [same_comp_of_adj ha' hb' hab hw]
    exact self_mem_compOf hb'

/-- **The families are complete** (paper §2, "The families are complete"). Let `H = (w, S)` be
connected, `∅ ≠ T ⊆ S` a core, and suppose the child `S \ T` is bad for an exceptional set given by
isomorphism. Then `S` is the disjoint union of `T` and the components of `S \ T`; every component is
isomorphic to a member by an explicit map from `Fin n`; every component contains a vertex adjacent
to the core; and distinct components are disjoint with no edge between them. -/
theorem family_complete {mem : (n : ℕ) → List (Sym2 (Fin n) → ℕ)} {S T : Finset V}
    {w : Sym2 V → ℕ} (hconn : GConn w S) (hT : T ⊆ S) (hTne : T.Nonempty)
    (hbad : Bad (IsoExc mem) w (S \ T)) :
    S = T ∪ (comps w (S \ T)).biUnion id ∧
      (∀ K ∈ comps w (S \ T), Disjoint T K) ∧
      (∀ K ∈ comps w (S \ T), ∃ n, ∃ wM ∈ mem n, ∃ e : Fin n → V, IsoOn e wM univ w K) ∧
      (∀ K ∈ comps w (S \ T), ∃ v ∈ K, ∃ u ∈ T, GAdj w S v u) ∧
      (∀ K ∈ comps w (S \ T), ∀ K' ∈ comps w (S \ T), K ≠ K' →
        Disjoint K K' ∧ ∀ a ∈ K, ∀ b ∈ K', w s(a, b) = 0) := by
  refine ⟨?_, fun K hK => ?_, fun K hK => hbad K hK, fun K hK => comp_adj_core hconn hT hTne hK,
    fun K hK K' hK' hne => ⟨comps_disjoint hK hK' hne, comps_noEdge hK hK' hne⟩⟩
  · rw [comps_biUnion, union_sdiff_of_subset hT]
  · rw [disjoint_left]
    intro t htT htK
    exact (mem_sdiff.1 (subset_of_mem_comps hK htK)).2 htT

/-! ### The member factor of the gluing formula -/

/-- `pm` of a union of parts `P i` (pairwise disjoint, no edges between) is the product. -/
theorem pm_biUnion_fn {ι : Type*} [DecidableEq ι] {w : Sym2 V → ℕ} (s : Finset ι)
    (P : ι → Finset V) (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (P i) (P j))
    (hno : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ a ∈ P i, ∀ b ∈ P j, w s(a, b) = 0) :
    pm w (s.biUnion P) = ∏ i ∈ s, pm w (P i) := by
  induction s using Finset.induction_on with
  | empty => rw [biUnion_empty, prod_empty, pm_empty']
  | @insert i s hi ih =>
    have sub : ∀ x ∈ s, x ∈ insert i s := fun x hx => mem_insert_of_mem hx
    rw [biUnion_insert, prod_insert hi, pm_union, ih]
    · exact fun x hx y hy => hd x (sub x hx) y (sub y hy)
    · exact fun x hx y hy => hno x (sub x hx) y (sub y hy)
    · rw [disjoint_biUnion_right]
      exact fun j hj => hd i (mem_insert_self i s) j (sub j hj) (fun e => hi (e ▸ hj))
    · intro a ha b hb
      obtain ⟨j, hj, hbj⟩ := mem_biUnion.1 hb
      exact hno i (mem_insert_self i s) j (sub j hj) (fun e => hi (e ▸ hj)) a ha b hbj

/-- **The member factor of the gluing formula.** Deleting a set `W` (the stub endpoints used by a
matching) from a child, `pm` factors over the components of the child:
`pm(X − W) = ∏_K pm(K − W)`. With the vertex expansion at the core vertices (`pm_expand`), this
computes `pm(H)` from the interface vectors `T ↦ pm(K − T)` of the member components. -/
theorem pm_sdiff_comps {w : Sym2 V → ℕ} (X W : Finset V) :
    pm w (X \ W) = ∏ K ∈ comps w X, pm w (K \ W) := by
  have e : X \ W = (comps w X).biUnion (fun K => K \ W) := by
    ext t
    simp only [mem_sdiff, mem_biUnion]
    constructor
    · rintro ⟨htX, htW⟩
      exact ⟨compOf w X t, mem_comps.2 ⟨t, htX, rfl⟩, self_mem_compOf htX, htW⟩
    · rintro ⟨K, hK, htK, htW⟩
      exact ⟨subset_of_mem_comps hK htK, htW⟩
  rw [e, pm_biUnion_fn]
  · intro K hK K' hK' hne
    exact disjoint_of_subset_left sdiff_subset
      (disjoint_of_subset_right sdiff_subset (comps_disjoint hK hK' hne))
  · intro K hK K' hK' hne a ha b hb
    exact comps_noEdge hK hK' hne a (mem_sdiff.1 ha).1 b (mem_sdiff.1 hb).1

/-! ### `K₂` -/

/-- **`K₂` is identified by its order**: a connected graph on two vertices is isomorphic to any
graph on `Fin 2` with an edge (for the hypothesis `hK2` of `thmB_of_closures`). -/
theorem isoOn_two {wM : Sym2 (Fin 2) → ℕ} (hM : wM s(0, 1) ≠ 0) {w : Sym2 V → ℕ}
    {S : Finset V} (hconn : GConn w S) (h2 : S.card = 2) :
    ∃ e : Fin 2 → V, IsoOn e wM univ w S := by
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 h2
  have hw : w s(a, b) ≠ 0 := by
    obtain ⟨v, hv, u, hu, hadj⟩ := exists_boundary (K := {a}) hconn (mem_singleton_self a)
      (mem_insert_self a {b}) (mem_insert_of_mem (mem_singleton_self b))
      (by simpa using hab.symm)
    rw [mem_singleton] at hv
    subst hv
    have hu' : u = b := by
      rcases mem_insert.1 hadj.2.1 with e | e
      · exact absurd (e ▸ mem_singleton_self v) hu
      · exact mem_singleton.1 e
    rw [← hu']
    exact hadj.2.2.2
  have hw' : w s(b, a) ≠ 0 := by rw [Sym2.eq_swap]; exact hw
  have hM' : wM s(1, 0) ≠ 0 := by rw [Sym2.eq_swap]; exact hM
  refine ⟨![a, b], ?_, ?_, ?_⟩
  · intro i _ j _ e
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  · ext t
    simp only [Finset.mem_image, mem_univ, true_and, Fin.exists_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, mem_insert, mem_singleton]
    tauto
  · intro i _ j _ hij
    fin_cases i <;> fin_cases j <;> simp_all

/-! ### Stub counts of the family cores

For each family the number of edges leaving the core at each vertex of degree 3 (the table of
`closure_fast.py`, `CORES`). The vertices of degree 2 have their outside neighbours given
explicitly by the configuration fields (`Cfg2.nx`, `Cfg3a.n₁`, …). -/

/-- **Fam1**: `u` has `d(u) − 1` stubs. -/
theorem Cfg1.stubs_u {w : Sym2 V → ℕ} {S : Finset V} {z u : V} (h : Cfg1 w S z u) :
    (nbrs w S u \ {z, u}).card = (nbrs w S u).card - 1 := by
  refine card_sdiff_eq_pred (nbrs_symm' h.hz h.mem_u) (by simp) fun t ht htA => ?_
  rcases mem_insert.1 htA with e | e
  · exact e
  · exact absurd (mem_singleton.1 e ▸ ht) (not_mem_nbrs_self u)

/-- **Fam2**: `y₁` has 2 stubs. -/
theorem Cfg2.stubs_y₁ {w : Sym2 V → ℕ} {S : Finset V} {x y₁ y₂ : V} (h : Cfg2 w S x y₁ y₂) :
    (nbrs w S y₁ \ {x, y₁}).card = 2 := by
  rw [card_sdiff_eq_pred (nbrs_symm' h.hx (mem_pair_left' h.nx)) (by simp), h.d₁]
  intro t ht htA
  rcases mem_insert.1 htA with e | e
  · exact e
  · exact absurd (mem_singleton.1 e ▸ ht) (not_mem_nbrs_self y₁)

/-- **Fam3a₂**: `y` has 2 stubs. -/
theorem Cfg3a.stubs_y {w : Sym2 V → ℕ} {S : Finset V} {y x₁ x₂ z : V}
    (h : Cfg3a w S y x₁ x₂ z) : (nbrs w S y \ {y, x₁, x₂, z}).card = 2 := by
  obtain ⟨hyx₁, hyx₂, hyz, hx₁x₂, hx₁z, hx₂z⟩ := nodup4 h.nd
  rw [card_sdiff_eq_pred (nbrs_symm' h.hx₁ (mem_pair_left' h.n₁)) (by simp), h.dy]
  intro t ht htA
  simp only [mem_insert, mem_singleton] at htA
  rcases htA with rfl | rfl | rfl | rfl
  · exact absurd ht (not_mem_nbrs_self t)
  · rfl
  · have := nbrs_symm' h.hy ht
    rw [h.n₂, mem_insert, mem_singleton] at this
    rcases this with e | e
    · exact absurd e hyx₁
    · exact absurd e hyz
  · exact absurd ht h.nyz

/-- **Fam3a₂**: `z` has 2 stubs. -/
theorem Cfg3a.stubs_z {w : Sym2 V → ℕ} {S : Finset V} {y x₁ x₂ z : V}
    (h : Cfg3a w S y x₁ x₂ z) : (nbrs w S z \ {y, x₁, x₂, z}).card = 2 := by
  obtain ⟨hyx₁, hyx₂, hyz, hx₁x₂, hx₁z, hx₂z⟩ := nodup4 h.nd
  rw [card_sdiff_eq_pred (nbrs_symm' h.hx₂ (mem_pair_right' h.n₂)) (by simp), h.dz]
  intro t ht htA
  simp only [mem_insert, mem_singleton] at htA
  rcases htA with rfl | rfl | rfl | rfl
  · exact absurd (nbrs_symm' h.hz ht) h.nyz
  · have := nbrs_symm' h.hz ht
    rw [h.n₁, mem_insert, mem_singleton] at this
    rcases this with e | e
    · exact absurd e.symm hyz
    · exact absurd e.symm hx₂z
  · rfl
  · exact absurd ht (not_mem_nbrs_self t)

/-- **Fam3b**: `z` has 2 stubs. -/
theorem Cfg3b.stubs_z {w : Sym2 V → ℕ} {S : Finset V} {y x₁ x₂ x₃ z : V}
    (h : Cfg3b w S y x₁ x₂ x₃ z) : (nbrs w S z \ {x₁, x₂, x₃, z}).card = 2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nodup5 h.nd
  rw [card_sdiff_eq_pred (nbrs_symm' h.hx₃ (mem_pair_right' h.n₃)) (by simp), h.dz]
  intro t ht htA
  simp only [mem_insert, mem_singleton] at htA
  rcases htA with rfl | rfl | rfl | rfl
  · have := nbrs_symm' h.hz ht
    rw [h.n₁, mem_insert, mem_singleton] at this
    rcases this with e | e
    · exact absurd e.symm h4
    · exact absurd e.symm h9
  · have := nbrs_symm' h.hz ht
    rw [h.n₂, mem_insert, mem_singleton] at this
    rcases this with e | e
    · exact absurd e.symm h7
    · exact absurd e.symm h10
  · rfl
  · exact absurd ht (not_mem_nbrs_self t)

/-- **Fam3c₂**: `y` has 2 stubs. -/
theorem Cfg3c.stubs_y {w : Sym2 V → ℕ} {S : Finset V} {y x₁ x₂ x₃ x₄ : V}
    (h : Cfg3c w S y x₁ x₂ x₃ x₄) : (nbrs w S y \ {y, x₁, x₂, x₃}).card = 2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := nodup5 h.nd
  rw [card_sdiff_eq_pred (nbrs_symm' h.hx₁ (mem_pair_left' h.n₁)) (by simp), h.dy]
  intro t ht htA
  simp only [mem_insert, mem_singleton] at htA
  rcases htA with rfl | rfl | rfl | rfl
  · exact absurd ht (not_mem_nbrs_self t)
  · rfl
  · have := nbrs_symm' h.hy ht
    rw [h.n₂, mem_insert, mem_singleton] at this
    rcases this with e | e
    · exact absurd e h1
    · exact absurd e h3
  · have := nbrs_symm' h.hy ht
    rw [h.n₃, mem_insert, mem_singleton] at this
    rcases this with e | e
    · exact absurd e h2
    · exact absurd e h4

end Eppstein
