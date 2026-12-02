import EppsteinTwoCut
import EppsteinSquare5c

/-!
# Lemma D2: the edge reduction (`proof.md` Part D)

Let `uv` be an edge with `N(u) = {v, a₁, a₂}` and `N(v) = {u, b₁, b₂}`, the six vertices distinct,
no `aᵢ` adjacent to a `bⱼ`, and all edges at `u, v` single. Put
`G₁ = G - {u, v} + a₁b₁ + a₂b₂` and `G₂ = G - {u, v} + a₁b₂ + a₂b₁`. Then `h(G) ≤ h(G₁) + h(G₂)`
(`D2Hyp.hcTot_le`).

* A Hamilton cycle through `uv` runs `aᵢ u v bⱼ`; contracting that path to `aᵢbⱼ` lands in `G₁`
  (`i = j`) or `G₂` (`i ≠ j`), through exactly one new edge.
* A Hamilton cycle avoiding `uv` runs `a₁ u a₂` and `b₁ v b₂`. Contracting both gives a Hamilton
  cycle of `H = G - {u, v} + a₁a₂ + b₁b₂` through both new edges, and the **2-switch**
  (`switch_conn`) replaces `{a₁a₂, b₁b₂}` by `{a₁b₁, a₂b₂}` or by `{a₁b₂, a₂b₁}`, giving a Hamilton
  cycle of `G₁` or `G₂` through both new edges (`hcE_switch_le`).

The 2-switch is proved without components: in `C - pq` every vertex is reached from `p`, and along
such a walk one tracks which of `p, r, t` the current vertex is joined to inside `D = C - pq - rt`.
-/

set_option linter.unusedSectionVars false

namespace Eppstein

open Finset

variable {V : Type*} [DecidableEq V] {w : Sym2 V → ℕ}

/-! ### The 2-switch -/

/-- **The 2-switch.** If `D + pq + rt` is a Hamilton cycle on `T`, then `p` reaches every vertex
along `D + pr + qt` or along `D + pt + qr`. -/
theorem switch_conn {T : Finset V} {D : Finset (Sym2 V)} {p q r t : V}
    (hC : IsHC w T (insert s(p, q) (insert s(r, t) D))) (hpq : s(p, q) ∉ insert s(r, t) D)
    (hpT : p ∈ T) :
    (∀ a ∈ T, Relation.ReflTransGen (fun x y => s(x, y) ∈ insert s(p, r) (insert s(q, t) D)) p a) ∨
      (∀ a ∈ T, Relation.ReflTransGen (fun x y => s(x, y) ∈ insert s(p, t) (insert s(q, r) D)) p a) := by
  set RD : V → V → Prop := fun x y => s(x, y) ∈ D with hRD
  have hsymm : ∀ {a b : V}, Relation.ReflTransGen RD a b → Relation.ReflTransGen RD b a :=
    fun h => rtg_symm h
  -- `C - pq` is connected
  have hconn : ∀ a ∈ T, Relation.ReflTransGen (fun x y => s(x, y) ∈ insert s(r, t) D) p a := by
    intro a ha
    have := hC.rtg_erase (mem_insert_self _ _) hpT ha
    rwa [erase_insert hpq] at this
  -- the invariant along a walk in `C - pq`
  have inv : ∀ z, Relation.ReflTransGen (fun x y => s(x, y) ∈ insert s(r, t) D) p z →
      Relation.ReflTransGen RD p z ∨ (Relation.ReflTransGen RD p r ∧ Relation.ReflTransGen RD t z) ∨
        (Relation.ReflTransGen RD p t ∧ Relation.ReflTransGen RD r z) := by
    intro z hz
    induction hz with
    | refl => exact Or.inl .refl
    | @tail c d _ hcd ih =>
      rcases mem_insert.1 hcd with e | hD
      · rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases ih with h | ⟨h1, -⟩ | ⟨h1, -⟩
          · exact Or.inr (Or.inl ⟨h, .refl⟩)
          · exact Or.inr (Or.inl ⟨h1, .refl⟩)
          · exact Or.inl h1
        · rcases ih with h | ⟨h1, -⟩ | ⟨h1, -⟩
          · exact Or.inr (Or.inr ⟨h, .refl⟩)
          · exact Or.inl h1
          · exact Or.inr (Or.inr ⟨h1, .refl⟩)
      · rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (h.tail hD)
        · exact Or.inr (Or.inl ⟨h1, h2.tail hD⟩)
        · exact Or.inr (Or.inr ⟨h1, h2.tail hD⟩)
  have mono₁ : ∀ {a b : V}, Relation.ReflTransGen RD a b →
      Relation.ReflTransGen (fun x y => s(x, y) ∈ insert s(p, r) (insert s(q, t) D)) a b :=
    fun h => h.mono fun x y hxy => mem_insert_of_mem (mem_insert_of_mem hxy)
  have mono₂ : ∀ {a b : V}, Relation.ReflTransGen RD a b →
      Relation.ReflTransGen (fun x y => s(x, y) ∈ insert s(p, t) (insert s(q, r) D)) a b :=
    fun h => h.mono fun x y hxy => mem_insert_of_mem (mem_insert_of_mem hxy)
  by_cases hB : Relation.ReflTransGen RD p r ∧ Relation.ReflTransGen RD t q
  · right
    intro a ha
    rcases inv a (hconn a ha) with h | ⟨-, h2⟩ | ⟨-, h2⟩
    · exact mono₂ h
    · exact (Relation.ReflTransGen.single (mem_insert_self _ _)).trans (mono₂ h2)
    · exact (mono₂ hB.1).trans (mono₂ h2)
  · left
    have hq : Relation.ReflTransGen (fun x y => s(x, y) ∈ insert s(p, r) (insert s(q, t) D)) p q := by
      rcases inv q (hconn q (hC.inside (mem_insert_self _ _) q (Sym2.mem_mk_right _ _))) with
        h | ⟨h1, h2⟩ | ⟨-, h2⟩
      · exact mono₁ h
      · exact absurd ⟨h1, h2⟩ hB
      · exact (Relation.ReflTransGen.single (mem_insert_self _ _)).trans (mono₁ h2)
    intro a ha
    rcases inv a (hconn a ha) with h | ⟨-, h2⟩ | ⟨-, h2⟩
    · exact mono₁ h
    · exact (hq.tail (mem_insert_of_mem (mem_insert_self _ _))).trans (mono₁ h2)
    · exact (Relation.ReflTransGen.single (mem_insert_self _ _)).trans (mono₁ h2)

/-- Membership counts at a vertex agree for `{pr, qt}` and `{pq, rt}` (both are `[v ∈ {p,q,r,t}]`). -/
theorem ind_switch {p q r t v : V} (hpq : p ≠ q) (hpr : p ≠ r) (hpt : p ≠ t) (hqr : q ≠ r)
    (hqt : q ≠ t) (hrt : r ≠ t) :
    (if v ∈ s(q, t) then 1 else 0) + (if v ∈ s(p, r) then 1 else 0) =
      (if v ∈ s(r, t) then 1 else 0) + (if v ∈ s(p, q) then (1 : ℕ) else 0) := by
  simp only [Sym2.mem_iff]
  by_cases h1 : v = p
  · subst h1; simp [hpq, hpr, hpt]
  by_cases h2 : v = q
  · subst h2; simp [hqr, hqt, Ne.symm hpq]
  by_cases h3 : v = r
  · subst h3; simp [hrt, Ne.symm hqr, Ne.symm hpr]
  by_cases h4 : v = t
  · subst h4; simp [Ne.symm hrt, Ne.symm hqt, Ne.symm hpt]
  simp [h1, h2, h3, h4]

/-- An option of the 2-switch whose new pair set is connected is a Hamilton cycle. -/
theorem switch_isHC {T : Finset V} {D : Finset (Sym2 V)} {p q r t : V} {wH w' : Sym2 V → ℕ}
    (hC : IsHC wH T (insert s(p, q) (insert s(r, t) D))) (hpq : s(p, q) ∉ insert s(r, t) D)
    (hrtD : s(r, t) ∉ D) {f₁ f₂ : Sym2 V} (hf₁ : f₁ ∉ insert f₂ D) (hf₂ : f₂ ∉ D)
    (hD : ∀ g ∈ D, w' g ≠ 0) (hf₁e : f₁ ∈ edges w' T) (hf₂e : f₂ ∈ edges w' T)
    (hind : ∀ v, (if v ∈ f₂ then 1 else 0) + (if v ∈ f₁ then 1 else 0) =
      (if v ∈ s(r, t) then 1 else 0) + (if v ∈ s(p, q) then (1 : ℕ) else 0))
    (hconn : ∀ a ∈ T, Relation.ReflTransGen (fun x y => s(x, y) ∈ insert f₁ (insert f₂ D)) p a)
    (hpT : p ∈ T) : IsHC w' T (insert f₁ (insert f₂ D)) := by
  have hsub : insert f₁ (insert f₂ D) ⊆ edges w' T := by
    intro g hg
    rcases mem_insert.1 hg with rfl | hg
    · exact hf₁e
    rcases mem_insert.1 hg with rfl | hg
    · exact hf₂e
    have := mem_edges.1 (hC.subset (mem_insert_of_mem (mem_insert_of_mem hg)))
    exact mem_edges.2 ⟨this.1, hD g hg, this.2.2⟩
  refine ⟨hsub, ⟨p, hpT⟩, fun v hv => ?_, fun a ha b hb => (rtg_symm (hconn a ha)).trans
    (hconn b hb)⟩
  rw [card_cnbr_eq (fun g hg => edges_inside (hsub hg)), card_edgesAt_insert hf₁,
    card_edgesAt_insert hf₂, add_assoc, hind v]
  have h2 := hC.card_edgesAt hv
  rw [card_edgesAt_insert hpq, card_edgesAt_insert hrtD] at h2
  omega

/-- **The 2-switch, counted**: the Hamilton cycles of `H = G + pq + rt` through both new copies
inject into those of `G + pr + qt` and of `G + pt + qr` through both new copies. -/
theorem hcE_switch_le {T : Finset V} {p q r t : V} (hp : p ∈ T) (hq : q ∈ T) (hr : r ∈ T)
    (ht : t ∈ T) (hpq : p ≠ q) (hpr : p ≠ r) (hpt : p ≠ t) (hqr : q ≠ r) (hqt : q ≠ t)
    (hrt : r ≠ t) (w_pr : w s(p, r) = 0) (w_qt : w s(q, t) = 0) (w_pt : w s(p, t) = 0)
    (w_qr : w s(q, r) = 0) :
    hcE (addEdge (addEdge w p q) r t) T {s(r, t), s(p, q)} ≤
      hcE (addEdge (addEdge w p r) q t) T {s(q, t), s(p, r)} +
      hcE (addEdge (addEdge w p t) q r) T {s(q, r), s(p, t)} := by
  classical
  set wH := addEdge (addEdge w p q) r t with hwH
  set w₁ := addEdge (addEdge w p r) q t with hw₁
  set w₂ := addEdge (addEdge w p t) q r with hw₂
  -- the six pairs are distinct
  have d : ∀ {a b c d : V}, a ≠ c → a ≠ d → s(a, b) ≠ s(c, d) := fun h1 h2 e =>
    ne_of_not_mem' (not_mem_mk h1 h2) e
  have e_pq_rt : s(p, q) ≠ s(r, t) := d hpr hpt
  have e_pr_qt : s(p, r) ≠ s(q, t) := d hpq hpt
  have e_pt_qr : s(p, t) ≠ s(q, r) := d hpq hpr
  -- weights away from the new pairs
  have wH_eq : ∀ g, g ≠ s(p, q) → g ≠ s(r, t) → wH g = w g := fun g h1 h2 => by
    rw [hwH, addEdge_ne h2, addEdge_ne h1]
  have w₁_eq : ∀ g, g ≠ s(p, r) → g ≠ s(q, t) → w₁ g = w g := fun g h1 h2 => by
    rw [hw₁, addEdge_ne h2, addEdge_ne h1]
  have w₂_eq : ∀ g, g ≠ s(p, t) → g ≠ s(q, r) → w₂ g = w g := fun g h1 h2 => by
    rw [hw₂, addEdge_ne h2, addEdge_ne h1]
  set A := (hcSet wH T).filter ({s(r, t), s(p, q)} ⊆ ·) with hA
  -- the decomposition of a cycle of `H`
  have dec : ∀ C ∈ A, IsHC wH T C ∧
      C = insert s(p, q) (insert s(r, t) (C \ {s(r, t), s(p, q)})) ∧
      s(p, q) ∉ insert s(r, t) (C \ {s(r, t), s(p, q)}) ∧ s(r, t) ∉ C \ {s(r, t), s(p, q)} ∧
      ∀ g ∈ C \ {s(r, t), s(p, q)}, w g ≠ 0 := by
    intro C hC
    obtain ⟨h1, h2⟩ := mem_filter.1 hC
    have hCh := mem_hcSet.1 h1
    refine ⟨hCh, ?_, ?_, ?_, ?_⟩
    · ext g
      simp only [mem_insert, mem_sdiff, mem_singleton, not_or]
      constructor
      · intro hg
        by_cases e1 : g = s(p, q)
        · exact Or.inl e1
        by_cases e2 : g = s(r, t)
        · exact Or.inr (Or.inl e2)
        exact Or.inr (Or.inr ⟨hg, e2, e1⟩)
      · rintro (rfl | rfl | ⟨hg, -, -⟩)
        · exact h2 (by simp)
        · exact h2 (by simp)
        · exact hg
    · rw [mem_insert, not_or]
      exact ⟨e_pq_rt, fun h => (mem_sdiff.1 h).2 (by simp)⟩
    · exact fun h => (mem_sdiff.1 h).2 (by simp)
    · intro g hg
      simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hg
      have := (mem_edges.1 (hCh.subset hg.1)).2.1
      rwa [wH_eq g hg.2.2 hg.2.1] at this
  have notin : ∀ C ∈ A, ∀ g, w g = 0 → g ∉ C \ {s(r, t), s(p, q)} := fun C hC g hg h =>
    (dec C hC).2.2.2.2 g h hg
  -- the two options
  have opt₁ : ∀ C ∈ A, (∀ a ∈ T, Relation.ReflTransGen
      (fun x y => s(x, y) ∈ insert s(p, r) (insert s(q, t) (C \ {s(r, t), s(p, q)}))) p a) →
      IsHC w₁ T (insert s(p, r) (insert s(q, t) (C \ {s(r, t), s(p, q)}))) := by
    intro C hC hconn
    obtain ⟨hCh, hCe, hpqD, hrtD, hDw⟩ := dec C hC
    rw [hCe] at hCh
    refine switch_isHC hCh hpqD hrtD ?_ (notin C hC _ w_qt) (fun g hg => ?_) ?_ ?_
      (fun v => ind_switch hpq hpr hpt hqr hqt hrt) hconn hp
    · rw [mem_insert, not_or]; exact ⟨e_pr_qt, notin C hC _ w_pr⟩
    · have hne1 : g ≠ s(p, r) := fun e => notin C hC _ w_pr (e ▸ hg)
      have hne2 : g ≠ s(q, t) := fun e => notin C hC _ w_qt (e ▸ hg)
      rw [w₁_eq g hne1 hne2]; exact hDw g hg
    · exact mk_mem_edges.2 ⟨hp, hr, by rw [hw₁, addEdge_ne e_pr_qt, addEdge_self]; omega, hpr⟩
    · exact mk_mem_edges.2 ⟨hq, ht, by rw [hw₁, addEdge_self]; omega, hqt⟩
  have opt₂ : ∀ C ∈ A, (∀ a ∈ T, Relation.ReflTransGen
      (fun x y => s(x, y) ∈ insert s(p, t) (insert s(q, r) (C \ {s(r, t), s(p, q)}))) p a) →
      IsHC w₂ T (insert s(p, t) (insert s(q, r) (C \ {s(r, t), s(p, q)}))) := by
    intro C hC hconn
    obtain ⟨hCh, hCe, hpqD, hrtD, hDw⟩ := dec C hC
    rw [hCe] at hCh
    refine switch_isHC hCh hpqD hrtD ?_ (notin C hC _ w_qr) (fun g hg => ?_) ?_ ?_
      (fun v => by
        have := ind_switch (v := v) hpq hpt hpr hqt hqr (Ne.symm hrt)
        rw [Sym2.eq_swap (a := t) (b := r)] at this
        exact this) hconn hp
    · rw [mem_insert, not_or]; exact ⟨e_pt_qr, notin C hC _ w_pt⟩
    · have hne1 : g ≠ s(p, t) := fun e => notin C hC _ w_pt (e ▸ hg)
      have hne2 : g ≠ s(q, r) := fun e => notin C hC _ w_qr (e ▸ hg)
      rw [w₂_eq g hne1 hne2]; exact hDw g hg
    · exact mk_mem_edges.2 ⟨hp, ht, by rw [hw₂, addEdge_ne e_pt_qr, addEdge_self]; omega, hpt⟩
    · exact mk_mem_edges.2 ⟨hq, hr, by rw [hw₂, addEdge_self]; omega, hqr⟩
  -- split the cycles of `H` by which option is a Hamilton cycle
  rw [hcE, ← sum_filter_add_sum_filter_not A
    (fun C => IsHC w₁ T (insert s(p, r) (insert s(q, t) (C \ {s(r, t), s(p, q)}))))]
  -- the common outside part determines the cycle
  have inj : ∀ {f₁ f₂ : Sym2 V}, (w f₁ = 0) → (w f₂ = 0) →
      Set.InjOn (fun C => insert f₁ (insert f₂ (C \ {s(r, t), s(p, q)}))) (A : Set (Finset (Sym2 V))) := by
    intro f₁ f₂ h₁ h₂ C₁ hC₁ C₂ hC₂ h
    simp only at h
    have k : ∀ C ∈ A, (insert f₁ (insert f₂ (C \ {s(r, t), s(p, q)}))) \ {f₁, f₂} =
        C \ {s(r, t), s(p, q)} := by
      intro C hC
      ext g
      simp only [mem_sdiff, mem_insert, mem_singleton, not_or]
      constructor
      · rintro ⟨rfl | rfl | h, hn1, hn2⟩
        · exact absurd rfl hn1
        · exact absurd rfl hn2
        · exact h
      · intro hg
        have hg' : g ∈ C \ {s(r, t), s(p, q)} := by
          simp only [mem_sdiff, mem_insert, mem_singleton, not_or]; exact hg
        refine ⟨Or.inr (Or.inr hg), fun e => notin C hC _ h₁ (e ▸ hg'), fun e =>
          notin C hC _ h₂ (e ▸ hg')⟩
    have hD : C₁ \ {s(r, t), s(p, q)} = C₂ \ {s(r, t), s(p, q)} := by
      rw [← k C₁ hC₁, ← k C₂ hC₂, h]
    rw [(dec C₁ hC₁).2.1, (dec C₂ hC₂).2.1, hD]
  have wt : ∀ C ∈ A, ∀ {f₁ f₂ : Sym2 V} {w' : Sym2 V → ℕ}, w f₁ = 0 → w f₂ = 0 →
      (∀ g, g ≠ f₁ → g ≠ f₂ → w' g = w g) →
      ∏ g ∈ C \ {s(r, t), s(p, q)}, wH g =
        ∏ g ∈ insert f₁ (insert f₂ (C \ {s(r, t), s(p, q)})) \ {f₂, f₁}, w' g := by
    intro C hC f₁ f₂ w' h₁ h₂ hw'
    have hset : insert f₁ (insert f₂ (C \ {s(r, t), s(p, q)})) \ {f₂, f₁} =
        C \ {s(r, t), s(p, q)} := by
      ext g
      simp only [mem_sdiff, mem_insert, mem_singleton, not_or]
      constructor
      · rintro ⟨rfl | rfl | h, hn1, hn2⟩
        · exact absurd rfl hn2
        · exact absurd rfl hn1
        · exact h
      · intro hg
        have hg' : g ∈ C \ {s(r, t), s(p, q)} := by
          simp only [mem_sdiff, mem_insert, mem_singleton, not_or]; exact hg
        refine ⟨Or.inr (Or.inr hg), fun e => notin C hC _ h₂ (e ▸ hg'), fun e =>
          notin C hC _ h₁ (e ▸ hg')⟩
    rw [hset]
    refine prod_congr rfl fun g hg => ?_
    have hgw : w g ≠ 0 := (dec C hC).2.2.2.2 g hg
    have hne : g ∉ ({s(r, t), s(p, q)} : Finset (Sym2 V)) := (mem_sdiff.1 hg).2
    simp only [mem_insert, mem_singleton, not_or] at hne
    rw [wH_eq g hne.2 hne.1, hw' g (fun e => hgw (e ▸ h₁)) (fun e => hgw (e ▸ h₂))]
  refine add_le_add ?_ ?_
  · rw [hcE]
    calc ∑ C ∈ A.filter _, ∏ g ∈ C \ {s(r, t), s(p, q)}, wH g
        = ∑ C ∈ A.filter (fun C => IsHC w₁ T (insert s(p, r) (insert s(q, t)
            (C \ {s(r, t), s(p, q)})))), ∏ g ∈ insert s(p, r) (insert s(q, t)
            (C \ {s(r, t), s(p, q)})) \ {s(q, t), s(p, r)}, w₁ g :=
          sum_congr rfl fun C hC => wt C (mem_filter.1 hC).1 w_pr w_qt w₁_eq
      _ = ∑ C' ∈ (A.filter (fun C => IsHC w₁ T (insert s(p, r) (insert s(q, t)
            (C \ {s(r, t), s(p, q)}))))).image
            (fun C => insert s(p, r) (insert s(q, t) (C \ {s(r, t), s(p, q)}))),
            ∏ g ∈ C' \ {s(q, t), s(p, r)}, w₁ g := by
          rw [sum_image]
          intro C₁ hC₁ C₂ hC₂ h
          exact inj w_pr w_qt (mem_filter.1 hC₁).1 (mem_filter.1 hC₂).1 h
      _ ≤ _ := by
          refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
          intro C' hC'
          obtain ⟨C, hC, rfl⟩ := mem_image.1 hC'
          obtain ⟨hCA, hCH⟩ := mem_filter.1 hC
          refine mem_filter.2 ⟨mem_hcSet.2 hCH, ?_⟩
          intro g hg
          simp only [mem_insert, mem_singleton] at hg
          rcases hg with rfl | rfl
          · exact mem_insert_of_mem (mem_insert_self _ _)
          · exact mem_insert_self _ _
  · rw [hcE]
    have good₂ : ∀ C ∈ A.filter (fun C => ¬ IsHC w₁ T (insert s(p, r) (insert s(q, t)
        (C \ {s(r, t), s(p, q)})))), IsHC w₂ T (insert s(p, t) (insert s(q, r)
        (C \ {s(r, t), s(p, q)}))) := by
      intro C hC
      obtain ⟨hCA, hnot⟩ := mem_filter.1 hC
      obtain ⟨hCh, hCe, hpqD, -, -⟩ := dec C hCA
      rw [hCe] at hCh
      rcases switch_conn hCh hpqD hp with h | h
      · exact absurd (opt₁ C hCA h) hnot
      · exact opt₂ C hCA h
    calc ∑ C ∈ A.filter _, ∏ g ∈ C \ {s(r, t), s(p, q)}, wH g
        = ∑ C ∈ A.filter (fun C => ¬ IsHC w₁ T (insert s(p, r) (insert s(q, t)
            (C \ {s(r, t), s(p, q)})))), ∏ g ∈ insert s(p, t) (insert s(q, r)
            (C \ {s(r, t), s(p, q)})) \ {s(q, r), s(p, t)}, w₂ g :=
          sum_congr rfl fun C hC => wt C (mem_filter.1 hC).1 w_pt w_qr w₂_eq
      _ = ∑ C' ∈ (A.filter (fun C => ¬ IsHC w₁ T (insert s(p, r) (insert s(q, t)
            (C \ {s(r, t), s(p, q)}))))).image
            (fun C => insert s(p, t) (insert s(q, r) (C \ {s(r, t), s(p, q)}))),
            ∏ g ∈ C' \ {s(q, r), s(p, t)}, w₂ g := by
          rw [sum_image]
          intro C₁ hC₁ C₂ hC₂ h
          exact inj w_pt w_qr (mem_filter.1 hC₁).1 (mem_filter.1 hC₂).1 h
      _ ≤ _ := by
          refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
          intro C' hC'
          obtain ⟨C, hC, rfl⟩ := mem_image.1 hC'
          refine mem_filter.2 ⟨mem_hcSet.2 (good₂ C hC), ?_⟩
          intro g hg
          simp only [mem_insert, mem_singleton] at hg
          rcases hg with rfl | rfl
          · exact mem_insert_of_mem (mem_insert_self _ _)
          · exact mem_insert_self _ _

/-! ### Lemma D2 -/

/-- The data of Lemma D2: the edge `uv`, `N(u) = {v, a₁, a₂}`, `N(v) = {u, b₁, b₂}`, six distinct
vertices, no edge `aᵢbⱼ`, and single edges at `u, v`. -/
structure D2Hyp (w : Sym2 V → ℕ) (S : Finset V) (u v a₁ a₂ b₁ b₂ : V) : Prop where
  hu : u ∈ S
  hv : v ∈ S
  nu : nbrs w S u = {v, a₁, a₂}
  nv : nbrs w S v = {u, b₁, b₂}
  nodup : [u, v, a₁, a₂, b₁, b₂].Nodup
  w11 : w s(a₁, b₁) = 0
  w12 : w s(a₁, b₂) = 0
  w21 : w s(a₂, b₁) = 0
  w22 : w s(a₂, b₂) = 0
  wuv : w s(u, v) = 1
  wua₁ : w s(u, a₁) = 1
  wua₂ : w s(u, a₂) = 1
  wvb₁ : w s(v, b₁) = 1
  wvb₂ : w s(v, b₂) = 1

/-- `G₁ = G - {u, v} + a₁b₁ + a₂b₂`. -/
def d2W₁ (w : Sym2 V → ℕ) (a₁ a₂ b₁ b₂ : V) : Sym2 V → ℕ := addEdge (addEdge w a₁ b₁) a₂ b₂

/-- `G₂ = G - {u, v} + a₁b₂ + a₂b₁`. -/
def d2W₂ (w : Sym2 V → ℕ) (a₁ a₂ b₁ b₂ : V) : Sym2 V → ℕ := addEdge (addEdge w a₁ b₂) a₂ b₁

/-- The local logic of D2: a Hamilton cycle uses `uv` with one edge at each end, or avoids it. -/
theorem logicD2 {UV UA1 UA2 VB1 VB2 : Prop} (tu : Two3 UV UA1 UA2) (tv : Two3 UV VB1 VB2) :
    ((UV ∧ ¬ (UA1 ∧ UA2 ∧ VB1 ∧ VB2)) ∨ (¬ UV ∧ (UA1 ∧ UA2 ∧ VB1 ∧ VB2))) ∧
      (UV → (UA1 ∧ ¬ UA2) ∨ (¬ UA1 ∧ UA2)) ∧ (UV → (VB1 ∧ ¬ VB2) ∨ (¬ VB1 ∧ VB2)) := by
  unfold Two3 at tu tv
  rcases tu with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
  rcases tv with ⟨h4, h5, h6⟩ | ⟨h4, h5, h6⟩ | ⟨h4, h5, h6⟩ <;>
  simp_all

namespace D2Hyp

variable {S : Finset V} {u v a₁ a₂ b₁ b₂ : V} (H : D2Hyp w S u v a₁ a₂ b₁ b₂)
include H

theorem dist : u ≠ v ∧ u ≠ a₁ ∧ u ≠ a₂ ∧ u ≠ b₁ ∧ u ≠ b₂ ∧ v ≠ a₁ ∧ v ≠ a₂ ∧ v ≠ b₁ ∧ v ≠ b₂ ∧
    a₁ ≠ a₂ ∧ a₁ ≠ b₁ ∧ a₁ ≠ b₂ ∧ a₂ ≠ b₁ ∧ a₂ ≠ b₂ ∧ b₁ ≠ b₂ := by
  have := H.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, List.nodup_nil,
    and_true] at this
  tauto

theorem mem_a₁ : a₁ ∈ S := (mem_nbrs.1 (by rw [H.nu]; simp : a₁ ∈ nbrs w S u)).2.1
theorem mem_a₂ : a₂ ∈ S := (mem_nbrs.1 (by rw [H.nu]; simp : a₂ ∈ nbrs w S u)).2.1
theorem mem_b₁ : b₁ ∈ S := (mem_nbrs.1 (by rw [H.nv]; simp : b₁ ∈ nbrs w S v)).2.1
theorem mem_b₂ : b₂ ∈ S := (mem_nbrs.1 (by rw [H.nv]; simp : b₂ ∈ nbrs w S v)).2.1

theorem logic {C : Finset (Sym2 V)} (hC : IsHC w S C) :
    ((s(u, v) ∈ C ∧ ¬ (s(u, a₁) ∈ C ∧ s(u, a₂) ∈ C ∧ s(v, b₁) ∈ C ∧ s(v, b₂) ∈ C)) ∨
      (s(u, v) ∉ C ∧ (s(u, a₁) ∈ C ∧ s(u, a₂) ∈ C ∧ s(v, b₁) ∈ C ∧ s(v, b₂) ∈ C))) ∧
    (s(u, v) ∈ C → (s(u, a₁) ∈ C ∧ s(u, a₂) ∉ C) ∨ (s(u, a₁) ∉ C ∧ s(u, a₂) ∈ C)) ∧
    (s(u, v) ∈ C → (s(v, b₁) ∈ C ∧ s(v, b₂) ∉ C) ∨ (s(v, b₁) ∉ C ∧ s(v, b₂) ∈ C)) := by
  obtain ⟨huv, hua₁, hua₂, hub₁, hub₂, hva₁, hva₂, hvb₁, hvb₂, ha₁a₂, ha₁b₁, ha₁b₂, ha₂b₁,
    ha₂b₂, hb₁b₂⟩ := H.dist
  have tu := hC.two_of_three H.hu H.nu hva₁ hva₂ ha₁a₂
  have tv := hC.two_of_three H.hv H.nv hub₁ hub₂ hb₁b₂
  rw [Sym2.eq_swap (a := v) (b := u)] at tv
  exact logicD2 tu tv

/-- The five patterns of a Hamilton cycle of `G`. -/
theorem split_tot : hcTot w S =
    hcE w S {s(u, a₁), s(u, v), s(v, b₁)} + hcE w S {s(u, a₁), s(u, v), s(v, b₂)} +
    hcE w S {s(u, a₂), s(u, v), s(v, b₁)} + hcE w S {s(u, a₂), s(u, v), s(v, b₂)} +
    hcE w S {s(u, a₁), s(u, a₂), s(v, b₁), s(v, b₂)} := by
  have unit : ∀ P : Finset (Sym2 V), (∀ p ∈ P, w p = 1) → ∏ p ∈ P \ ∅, w p = 1 :=
    fun P hP => prod_eq_one_of_unit hP
  rw [hcTot_eq_hcE, hcE_split2 ∅ {s(u, v)} {s(u, a₁), s(u, a₂), s(v, b₁), s(v, b₂)} (fun C hC _ =>
    by simpa only [singleton_subset_iff, insert_subset_iff] using (H.logic hC).1)]
  rw [sdiff_empty, prod_singleton, H.wuv, one_mul, union_empty, union_empty,
    prod_eq_one_of_unit (E := ∅) (by
      intro p hp; simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      exacts [H.wua₁, H.wua₂, H.wvb₁, H.wvb₂]), one_mul]
  rw [hcE_split2 {s(u, v)} {s(u, a₁)} {s(u, a₂)} (fun C hC hE => by
    simpa only [singleton_subset_iff] using (H.logic hC).2.1 (hE (mem_singleton_self _)))]
  rw [hcE_split2 ({s(u, a₁)} ∪ {s(u, v)}) {s(v, b₁)} {s(v, b₂)} (fun C hC hE => by
      simpa only [singleton_subset_iff] using (H.logic hC).2.2 (hE (by simp))),
    hcE_split2 ({s(u, a₂)} ∪ {s(u, v)}) {s(v, b₁)} {s(v, b₂)} (fun C hC hE => by
      simpa only [singleton_subset_iff] using (H.logic hC).2.2 (hE (by simp)))]
  have u1 : ∀ {x : Sym2 V}, w x = 1 → ∀ E : Finset (Sym2 V), ∏ p ∈ {x} \ E, w p = 1 :=
    fun hx _ => prod_eq_one_of_unit (fun p hp => by rw [mem_singleton.1 hp]; exact hx)
  simp only [u1 H.wua₁, u1 H.wua₂, u1 H.wvb₁, u1 H.wvb₂, one_mul]
  have e : ∀ i j : V, ({s(v, j)} ∪ ({s(u, i)} ∪ {s(u, v)}) : Finset (Sym2 V)) =
      {s(u, i), s(u, v), s(v, j)} := by
    intro i j; ext p; simp only [mem_union, mem_insert, mem_singleton]; tauto
  rw [e, e, e, e]
  ring

theorem union : (S.erase u).erase v ∪ {u, v} = S := by
  ext t
  simp only [mem_union, mem_erase, mem_insert, mem_singleton]
  constructor
  · rintro (⟨-, -, h⟩ | rfl | rfl)
    exacts [h, H.hu, H.hv]
  · intro ht
    by_cases h1 : t = u; · exact Or.inr (Or.inl h1)
    by_cases h2 : t = v; · exact Or.inr (Or.inr h2)
    exact Or.inl ⟨h2, h1, ht⟩

theorem disj : Disjoint ((S.erase u).erase v) {u, v} := by
  rw [disjoint_left]
  intro t ht ht'
  simp only [mem_erase, mem_insert, mem_singleton] at ht ht'
  rcases ht' with rfl | rfl
  exacts [ht.2.1 rfl, ht.1 rfl]

theorem mem_S' {t : V} (ht : t ∈ S) (hu : t ≠ u) (hv : t ≠ v) : t ∈ (S.erase u).erase v :=
  mem_erase.2 ⟨hv, mem_erase.2 ⟨hu, ht⟩⟩

/-- A cycle through `uv` contracts: `X_ij = h(G - {u,v} + aᵢbⱼ, aᵢbⱼ)`. -/
theorem countX {i j k : V} (hiS : i ∈ (S.erase u).erase v) (hjS : j ∈ (S.erase u).erase v)
    (hkS : k ∈ (S.erase u).erase v) (hki : k ≠ i) (hkj : k ≠ j) (hij : i ≠ j)
    (hui : s(u, i) ∈ edges w S) (hvj : s(v, j) ∈ edges w S) :
    hcE w S {s(u, i), s(u, v), s(v, j)} = hcE (addEdge w i j) ((S.erase u).erase v) {s(i, j)} := by
  obtain ⟨huv, hua₁, hua₂, hub₁, hub₂, hva₁, hva₂, hvb₁, hvb₂, ha₁a₂, ha₁b₁, ha₁b₂, ha₂b₁,
    ha₂b₂, hb₁b₂⟩ := H.dist
  have hiu : i ≠ u := (mem_erase.1 (mem_erase.1 hiS).2).1
  have hiv : i ≠ v := (mem_erase.1 hiS).1
  have hju : j ≠ u := (mem_erase.1 (mem_erase.1 hjS).2).1
  have hjv : j ≠ v := (mem_erase.1 hjS).1
  have hP : IsPathOf {s(u, i), s(u, v), s(v, j)} i j {u, v} := by
    refine isPathOf_of_pathE (l := [u, v]) ?_ (by simp) (by nodup_tac)
    simp only [List.cons_append, List.nil_append, pathE_cons, pathE_nil,
      LawfulSingleton.insert_empty_eq]
    rw [Sym2.eq_swap (a := i)]
  have := hcE_contract hP (insert_nonempty _ _) H.disj hiS hjS hkS hki hkj (E := ∅) (by
      rw [H.union]
      intro p hp; simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      exacts [hui, mem_edges_of_nbrs H.hu (by rw [H.nu]; simp), hvj])
    (disjoint_empty_left _) (Finset.not_mem_empty _)
  rwa [H.union, union_empty, union_empty] at this

/-- A cycle avoiding `uv` contracts twice: `X₀ = h(G - {u,v} + a₁a₂ + b₁b₂; both new copies)`. -/
theorem countX₀ : hcE w S {s(u, a₁), s(u, a₂), s(v, b₁), s(v, b₂)} =
    hcE (addEdge (addEdge w a₁ a₂) b₁ b₂) ((S.erase u).erase v) {s(b₁, b₂), s(a₁, a₂)} := by
  obtain ⟨huv, hua₁, hua₂, hub₁, hub₂, hva₁, hva₂, hvb₁, hvb₂, ha₁a₂, ha₁b₁, ha₁b₂, ha₂b₁,
    ha₂b₂, hb₁b₂⟩ := H.dist
  have hP₁ : IsPathOf {s(u, a₁), s(u, a₂)} a₁ a₂ {u} := by
    refine isPathOf_of_pathE (l := [u]) ?_ (by simp) (by nodup_tac)
    simp only [List.cons_append, List.nil_append, pathE_cons, pathE_nil,
      LawfulSingleton.insert_empty_eq]
    rw [Sym2.eq_swap (a := a₁)]
  have hP₂ : IsPathOf {s(v, b₁), s(v, b₂)} b₁ b₂ {v} := by
    refine isPathOf_of_pathE (l := [v]) ?_ (by simp) (by nodup_tac)
    simp only [List.cons_append, List.nil_append, pathE_cons, pathE_nil,
      LawfulSingleton.insert_empty_eq]
    rw [Sym2.eq_swap (a := b₁)]
  have hU1 : S.erase u ∪ {u} = S := by
    ext t; simp only [mem_union, mem_erase, mem_singleton]
    constructor
    · rintro (⟨-, h⟩ | rfl); exacts [h, H.hu]
    · intro ht; by_cases h : t = u; exacts [Or.inr h, Or.inl ⟨h, ht⟩]
  have hU2 : (S.erase u).erase v ∪ {v} = S.erase u := by
    ext t; simp only [mem_union, mem_erase, mem_singleton]
    constructor
    · rintro (⟨-, h⟩ | rfl); exacts [h, ⟨Ne.symm huv, H.hv⟩]
    · intro ht; by_cases h : t = v; exacts [Or.inr h, Or.inl ⟨h, ht⟩]
  have hsplit : ({s(u, a₁), s(u, a₂), s(v, b₁), s(v, b₂)} : Finset (Sym2 V)) =
      {s(u, a₁), s(u, a₂)} ∪ {s(v, b₁), s(v, b₂)} := by
    ext p; simp only [mem_union, mem_insert, mem_singleton]; tauto
  have nu1 : ∀ {j : V}, u ∉ s(v, j) ∨ j = u → j ≠ u → u ∉ s(v, j) := fun h hj =>
    h.resolve_right hj
  have s1 := hcE_contract hP₁ (singleton_nonempty u)
    (disjoint_left.2 fun t ht ht' => (mem_erase.1 ht).1 (mem_singleton.1 ht'))
    (mem_erase.2 ⟨Ne.symm hua₁, H.mem_a₁⟩) (mem_erase.2 ⟨Ne.symm hua₂, H.mem_a₂⟩)
    (mem_erase.2 ⟨Ne.symm hub₁, H.mem_b₁⟩) (Ne.symm ha₁b₁) (Ne.symm ha₂b₁) (by
      rw [hU1]
      intro p hp; simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact mem_edges_of_nbrs H.hu (by rw [H.nu]; simp)
      · exact mem_edges_of_nbrs H.hu (by rw [H.nu]; simp))
    (E := {s(v, b₁), s(v, b₂)}) (by
      rw [disjoint_left]
      intro p hp hp'
      simp only [mem_insert, mem_singleton] at hp hp'
      rcases hp with rfl | rfl <;> rcases hp' with e | e <;> rcases Sym2.eq_iff.1 e with
        ⟨h, -⟩ | ⟨h, -⟩
      all_goals first | exact huv h.symm | exact hva₁ h | exact hva₂ h)
    (by
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨ne_of_not_mem' (not_mem_mk (Ne.symm hva₁) ha₁b₁),
        ne_of_not_mem' (not_mem_mk (Ne.symm hva₁) ha₁b₂)⟩)
  rw [hU1] at s1
  have s2 := hcE_contract (w := addEdge w a₁ a₂) hP₂ (singleton_nonempty v)
    (disjoint_left.2 fun t ht ht' => (mem_erase.1 ht).1 (mem_singleton.1 ht'))
    (H.mem_S' H.mem_b₁ (Ne.symm hub₁) (Ne.symm hvb₁)) (H.mem_S' H.mem_b₂ (Ne.symm hub₂)
      (Ne.symm hvb₂)) (H.mem_S' H.mem_a₁ (Ne.symm hua₁) (Ne.symm hva₁)) ha₁b₁ ha₁b₂ (by
      rw [hU2]
      intro p hp; simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact mem_edges_addEdge_of_mem (mem_edges_erase.2 ⟨mem_edges_of_nbrs H.hv
          (by rw [H.nv]; simp), not_mem_mk huv hub₁⟩)
      · exact mem_edges_addEdge_of_mem (mem_edges_erase.2 ⟨mem_edges_of_nbrs H.hv
          (by rw [H.nv]; simp), not_mem_mk huv hub₂⟩))
    (E := {s(a₁, a₂)}) (by
      rw [disjoint_singleton_left]
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨ne_of_not_mem' (not_mem_mk (Ne.symm hva₁) ha₁b₁),
        ne_of_not_mem' (not_mem_mk (Ne.symm hva₁) ha₁b₂)⟩)
    (by
      rw [mem_singleton]
      exact ne_of_not_mem' (not_mem_mk (Ne.symm ha₁b₁) (Ne.symm ha₂b₁)))
  rw [hU2] at s2
  rw [hsplit, s1, union_comm, s2, ← insert_eq]

end D2Hyp

/-- Splitting the cycles of `G + x₁y₁ + x₂y₂` by the added copies they use. -/
theorem hcE_addEdge_two {S : Finset V} {x₁ y₁ x₂ y₂ : V} {E : Finset (Sym2 V)}
    (h₁ : s(x₁, y₁) ∉ E) (h₂ : s(x₂, y₂) ∉ E) (hne : s(x₁, y₁) ≠ s(x₂, y₂)) :
    hcE (addEdge (addEdge w x₁ y₁) x₂ y₂) S E = hcE w S E +
      hcE (addEdge w x₁ y₁) S (insert s(x₁, y₁) E) +
      hcE (addEdge w x₂ y₂) S (insert s(x₂, y₂) E) +
      hcE (addEdge (addEdge w x₁ y₁) x₂ y₂) S (insert s(x₂, y₂) (insert s(x₁, y₁) E)) := by
  have hne' : s(x₁, y₁) ∉ insert s(x₂, y₂) E := by
    rw [mem_insert, not_or]; exact ⟨hne, h₁⟩
  rw [hcE_addEdge h₂, hcE_addEdge h₁, addEdge_comm w x₁ y₁ x₂ y₂, hcE_addEdge hne',
    addEdge_comm w x₂ y₂ x₁ y₁, insert_comm s(x₁, y₁) s(x₂, y₂) E]
  ring

namespace D2Hyp

variable {S : Finset V} {u v a₁ a₂ b₁ b₂ : V} (H : D2Hyp w S u v a₁ a₂ b₁ b₂)
include H

/-- **Lemma D2**: `h(G) ≤ h(G₁) + h(G₂)`. -/
theorem hcTot_le : hcTot w S ≤ hcTot (d2W₁ w a₁ a₂ b₁ b₂) ((S.erase u).erase v) +
    hcTot (d2W₂ w a₁ a₂ b₁ b₂) ((S.erase u).erase v) := by
  obtain ⟨huv, hua₁, hua₂, hub₁, hub₂, hva₁, hva₂, hvb₁, hvb₂, ha₁a₂, ha₁b₁, ha₁b₂, ha₂b₁,
    ha₂b₂, hb₁b₂⟩ := H.dist
  have ea₁ : s(u, a₁) ∈ edges w S := mem_edges_of_nbrs H.hu (by rw [H.nu]; simp)
  have ea₂ : s(u, a₂) ∈ edges w S := mem_edges_of_nbrs H.hu (by rw [H.nu]; simp)
  have eb₁ : s(v, b₁) ∈ edges w S := mem_edges_of_nbrs H.hv (by rw [H.nv]; simp)
  have eb₂ : s(v, b₂) ∈ edges w S := mem_edges_of_nbrs H.hv (by rw [H.nv]; simp)
  have ma₁ := H.mem_S' H.mem_a₁ (Ne.symm hua₁) (Ne.symm hva₁)
  have ma₂ := H.mem_S' H.mem_a₂ (Ne.symm hua₂) (Ne.symm hva₂)
  have mb₁ := H.mem_S' H.mem_b₁ (Ne.symm hub₁) (Ne.symm hvb₁)
  have mb₂ := H.mem_S' H.mem_b₂ (Ne.symm hub₂) (Ne.symm hvb₂)
  have X11 := H.countX ma₁ mb₁ ma₂ (Ne.symm ha₁a₂) ha₂b₁ ha₁b₁ ea₁ eb₁
  have X12 := H.countX ma₁ mb₂ ma₂ (Ne.symm ha₁a₂) ha₂b₂ ha₁b₂ ea₁ eb₂
  have X21 := H.countX ma₂ mb₁ ma₁ ha₁a₂ ha₁b₁ ha₂b₁ ea₂ eb₁
  have X22 := H.countX ma₂ mb₂ ma₁ ha₁a₂ ha₁b₂ ha₂b₂ ea₂ eb₂
  have hG₁ := hcE_addEdge_two (w := w) (S := (S.erase u).erase v) (x₁ := a₁) (y₁ := b₁)
    (x₂ := a₂) (y₂ := b₂) (E := ∅) (Finset.not_mem_empty _) (Finset.not_mem_empty _)
    (ne_of_not_mem' (not_mem_mk ha₁a₂ ha₁b₂))
  have hG₂ := hcE_addEdge_two (w := w) (S := (S.erase u).erase v) (x₁ := a₁) (y₁ := b₂)
    (x₂ := a₂) (y₂ := b₁) (E := ∅) (Finset.not_mem_empty _) (Finset.not_mem_empty _)
    (ne_of_not_mem' (not_mem_mk ha₁a₂ ha₁b₁))
  simp only [LawfulSingleton.insert_empty_eq] at hG₁ hG₂
  have hsw := hcE_switch_le (w := w) (T := (S.erase u).erase v) ma₁ ma₂ mb₁ mb₂ ha₁a₂ ha₁b₁ ha₁b₂
    ha₂b₁ ha₂b₂ hb₁b₂ H.w11 H.w22 H.w12 H.w21
  rw [H.split_tot, X11, X12, X21, X22, H.countX₀, hcTot_eq_hcE, hcTot_eq_hcE, d2W₁, d2W₂, hG₁,
    hG₂]
  omega

end D2Hyp

end Eppstein
