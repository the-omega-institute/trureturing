/- GID: D5/S3/Combinatorics/Graph/OneBendUniversal/External/PaperLib/Combinatorics/StructuralDecomposition/PlanarMapChordCore
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/OneBendUniversal/External/PaperLib/Combinatorics/StructuralDecomposition/PlanarMapChordCore
   mirror-E: none(waiver:external-source-adaptation)
   anchors: []
   utility: none
   digest: Planar-map and permutation machinery for canonical graph layouts. -/

/- Adapted source: https://raw.githubusercontent.com/google-deepmind/formal-papers/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Combinatorics/StructuralDecomposition/PlanarMapChord.lean.
License: docs/reports/licenses/OneBendPaperLib-LICENSE.txt; upstream copyright and attribution retained.
Changes: selected proof declarations and their source imports, aligned Lean and Mathlib APIs
with the pinned versions, split independent sections and changed D5 import paths.
Retire transplanted declarations when the actual pinned Mathlib supplies equivalent results
and replace their consumers by direct applications of that source. No independent
mathematical novelty or escape credit is claimed for the borrowed proof.
-/

module

public import D5.S3.Combinatorics.Graph.OneBendUniversal.External.PaperLib.Combinatorics.StructuralDecomposition.PlanarMapSplit

import D5.S3.Combinatorics.Graph.OneBendUniversal.External.TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Chord-Splitting Theorem and Crossing-Diagonal Exclusion for Planar Maps

Proves the pure-combinatorial chord-splitting theorem (`SimpleGraph.PlanarMap.splitAlongChord`)
for `2`-vertex-connected planar maps and its crossing-diagonal exclusion corollary
(`SimpleGraph.PlanarMap.not_adj_of_face_quad`), built on the two-orbit algebraic decomposition
in `PaperLib.Combinatorics.StructuralDecomposition.PlanarMapSplit`.
-/

@[expose] public section

open Equiv Equiv.Perm

namespace SimpleGraph

/-! ### 3. Chord-Splitting Theorem and Crossing-Diagonal Exclusion -/

section ChordSplitMain

variable {V : Type*}

/-- Data returned by splitting a `2`-connected planar map `M` along an internal chord `e` of the
face containing darts `b_u` (tail `e.fst`) and `b_w` (tail `e.snd`). -/
structure PlanarMap.ChordSplit {G : SimpleGraph V} (M : PlanarMap G) (b_u b_w e : G.Dart) where
  /-- First vertex side of the chord split (containing `b_u.snd`). -/
  V₁ : Set V
  /-- Second vertex side of the chord split (containing `b_w.snd`). -/
  V₂ : Set V
  /-- Induced planar map on `G.induce V₁`. -/
  M₁ : PlanarMap (G.induce V₁)
  /-- Induced planar map on `G.induce V₂`. -/
  M₂ : PlanarMap (G.induce V₂)
  /-- The two vertex sides cover the entire vertex set. -/
  union_eq : V₁ ∪ V₂ = Set.univ
  /-- The two vertex sides intersect precisely in the chord endpoints `{e.fst, e.snd}`. -/
  inter_eq : V₁ ∩ V₂ = {e.fst, e.snd}
  /-- `b_u.snd` lies strictly inside `V₁ \ V₂`. -/
  bu_snd_mem : b_u.snd ∈ V₁ ∧ b_u.snd ∉ V₂
  /-- `b_w.snd` lies strictly inside `V₂ \ V₁`. -/
  bw_snd_mem : b_w.snd ∈ V₂ ∧ b_w.snd ∉ V₁
  /-- Every edge of `G` lies entirely inside `V₁` or entirely inside `V₂`. -/
  adj_subset : ∀ ⦃x y : V⦄, G.Adj x y → (x ∈ V₁ ∧ y ∈ V₁) ∨ (x ∈ V₂ ∧ y ∈ V₂)
  /-- First induced subgraph is `2`-vertex-connected. -/
  conn₁ : (G.induce V₁).IsVertexConnected 2
  /-- Second induced subgraph is `2`-vertex-connected. -/
  conn₂ : (G.induce V₂).IsVertexConnected 2
  /-- Tail of the chord belongs to `V₁`. -/
  e_fst_mem₁ : e.fst ∈ V₁
  /-- Head of the chord belongs to `V₁`. -/
  e_snd_mem₁ : e.snd ∈ V₁
  /-- Tail of the chord belongs to `V₂`. -/
  e_fst_mem₂ : e.fst ∈ V₂
  /-- Head of the chord belongs to `V₂`. -/
  e_snd_mem₂ : e.snd ∈ V₂
  /-- Every dart of the original outer face `F` lifts to the outer face of `M₁` (containing
  `e₁.symm`) or to the outer face of `M₂` (containing `e₂`). -/
  outer_mem_or : ∀ d₀ : G.Dart, M.SameFace d₀ b_u →
    (∃ d₁ : (G.induce V₁).Dart, dartIncl G V₁ d₁ = d₀ ∧
      M₁.SameFace d₁ ⟨(⟨e.snd, e_snd_mem₁⟩, ⟨e.fst, e_fst_mem₁⟩), e.adj.symm⟩) ∨
    (∃ d₂ : (G.induce V₂).Dart, dartIncl G V₂ d₂ = d₀ ∧
      M₂.SameFace d₂ ⟨(⟨e.fst, e_fst_mem₂⟩, ⟨e.snd, e_snd_mem₂⟩), e.adj⟩)
  /-- Every non-outer dart of `M₁` is non-outer in `M` and follows the exact same face orbit. -/
  inner₁_pow_eq : ∀ d : (G.induce V₁).Dart,
    ¬ M₁.SameFace d ⟨(⟨e.snd, e_snd_mem₁⟩, ⟨e.fst, e_fst_mem₁⟩), e.adj.symm⟩ →
    ¬ M.SameFace (dartIncl G V₁ d) b_u ∧
      ∀ n : ℕ, dartIncl G V₁ ((M₁.facePerm ^ n) d) = (M.facePerm ^ n) (dartIncl G V₁ d)
  /-- Every non-outer dart of `M₂` is non-outer in `M` and follows the exact same face orbit. -/
  inner₂_pow_eq : ∀ d : (G.induce V₂).Dart,
    ¬ M₂.SameFace d ⟨(⟨e.fst, e_fst_mem₂⟩, ⟨e.snd, e_snd_mem₂⟩), e.adj⟩ →
    ¬ M.SameFace (dartIncl G V₂ d) b_u ∧
      ∀ n : ℕ, dartIncl G V₂ ((M₂.facePerm ^ n) d) = (M.facePerm ^ n) (dartIncl G V₂ d)

/-- Helper: orbit-restriction Euler characteristic bound for a single orbit of a `2`-generator
group. -/
private theorem dartEulerChar_subtypePerm_orbit_le_two {X : Type*} [Fintype X]
    (ρ α : Perm X) (x₀ : X) :
    let H := Subgroup.closure ({ρ, α} : Set (Perm X))
    let P : X → Prop := fun x ↦ x ∈ MulAction.orbit H x₀
    let _ := Classical.decPred P
    have hρ : ∀ x, P (ρ x) ↔ P x := fun x ↦ by
      change ρ x ∈ MulAction.orbit H x₀ ↔ x ∈ MulAction.orbit H x₀
      constructor
      · rintro ⟨⟨g, hg⟩, hgx⟩
        refine ⟨⟨ρ⁻¹ * g, mul_mem (inv_mem (Subgroup.subset_closure (by simp))) hg⟩, ?_⟩
        change (ρ⁻¹ * g) x₀ = x
        rw [Perm.mul_apply, show g x₀ = ρ x from hgx]; simp
      · rintro ⟨⟨g, hg⟩, hgx⟩
        refine ⟨⟨ρ * g, mul_mem (Subgroup.subset_closure (by simp)) hg⟩, ?_⟩
        change (ρ * g) x₀ = ρ x
        rw [Perm.mul_apply, show g x₀ = x from hgx]
    have hα : ∀ x, P (α x) ↔ P x := fun x ↦ by
      change α x ∈ MulAction.orbit H x₀ ↔ x ∈ MulAction.orbit H x₀
      constructor
      · rintro ⟨⟨g, hg⟩, hgx⟩
        refine ⟨⟨α⁻¹ * g, mul_mem (inv_mem (Subgroup.subset_closure (by simp))) hg⟩, ?_⟩
        change (α⁻¹ * g) x₀ = x
        rw [Perm.mul_apply, show g x₀ = α x from hgx]; simp
      · rintro ⟨⟨g, hg⟩, hgx⟩
        refine ⟨⟨α * g, mul_mem (Subgroup.subset_closure (by simp)) hg⟩, ?_⟩
        change (α * g) x₀ = α x
        rw [Perm.mul_apply, show g x₀ = x from hgx]
    TauCeti.dartEulerChar (ρ.subtypePerm hρ) (α.subtypePerm hα) ≤ 2 := by
  intro H P _ hρ hα
  have hpre := isPretransitive_closure_subtypePerm_orbit ρ α x₀
  set K := Subgroup.closure ({ρ.subtypePerm hρ, α.subtypePerm hα} : Set (Perm {x // P x}))
  have h1 : Nat.card (MulAction.orbitRel.Quotient K {x // P x}) = 1 := by
    let _ : Nonempty (MulAction.orbitRel.Quotient K {x // P x}) :=
      ⟨Quotient.mk _ ⟨x₀, MulAction.mem_orbit_self x₀⟩⟩
    let _ : Subsingleton (MulAction.orbitRel.Quotient K {x // P x}) :=
      ⟨fun q₁ q₂ ↦ by
        induction q₁ using Quotient.inductionOn with | _ a =>
        induction q₂ using Quotient.inductionOn with | _ b =>
        exact Quotient.sound (hpre.exists_smul_eq b a)⟩
    exact Nat.card_unique
  have hle := TauCeti.dartEulerChar_le_two_mul_orbits (ρ.subtypePerm hρ) (α.subtypePerm hα)
  change TauCeti.dartEulerChar (ρ.subtypePerm hρ) (α.subtypePerm hα) ≤
    2 * (Nat.card (MulAction.orbitRel.Quotient K {x // P x}) : ℤ) at hle
  omega

/-- **Chord-Splitting Theorem for `2`-Connected Planar Maps**: splitting a `2`-connected planar map
`M` along an internal chord `e` of a face `F` produces two strictly smaller `2`-connected planar
maps intersecting in `{e.fst, e.snd}` that partition `F` and preserve all non-outer faces
identically. -/
theorem PlanarMap.splitAlongChord [Finite V] {G : SimpleGraph V}
    (hG : G.IsVertexConnected 2) (M : PlanarMap G) {b_u b_w e : G.Dart}
    (hface : M.SameFace b_u b_w) (hu : b_u.fst = e.fst) (hw : b_w.fst = e.snd)
    (hnot_e : ¬ M.SameFace b_u e) (hnot_es : ¬ M.SameFace b_u e.symm) :
    Nonempty (M.ChordSplit b_u b_w e) := by
  let _ : Finite G.Dart := M.finite_dart
  let _ := Fintype.ofFinite V
  let _ := Classical.decEq G.Dart
  let _ := Fintype.ofFinite (G.Dart ⊕ Bool)
  classical
  set ρ₁ := splitRho1 M e
  set ρ₂ := splitRho2 M b_u e
  set ρ₃ := splitRho3 M b_u b_w e
  set α₁ := addEdgeSumSymm G
  set φ₁ := ρ₁ * α₁
  set φ₂ := ρ₂ * α₁
  set φ₃ := ρ₃ * α₁
  set H₃ : Subgroup (Perm (G.Dart ⊕ Bool)) := Subgroup.closure ({ρ₃, α₁} : Set _)
  obtain ⟨hnot_d2, hbu_mem, hbw_mem, hcover, heuler4⟩ :=
    split3_orbit_decomposition (hG.connected (by decide)) M hface hu hw hnot_es
  have hρ₃_mem : ρ₃ ∈ H₃ := Subgroup.subset_closure (by simp)
  have hα₁_mem : α₁ ∈ H₃ := Subgroup.subset_closure (by simp)
  have hφ₃_mem : φ₃ ∈ H₃ := mul_mem hρ₃_mem hα₁_mem
  have hbu_ne_bw : b_u ≠ b_w := fun h ↦
    e.adj.ne (hu.symm.trans ((congrArg (fun d : G.Dart ↦ d.fst) h).trans hw))
  have hbu_ne_es : b_u ≠ e.symm := fun h ↦ hnot_es (h ▸ M.sameFace_refl b_u)
  have hbw_ne_es : b_w ≠ e.symm := fun h ↦ hnot_es (h ▸ hface)
  -- Orbit predicates P₁ and P₂ = ¬ P₁
  let P₁ : G.Dart ⊕ Bool → Prop := fun x ↦ x ∈ MulAction.orbit H₃ (Sum.inl e)
  let P₂ : G.Dart ⊕ Bool → Prop := fun x ↦ ¬ P₁ x
  have hP₁_inv : ∀ g ∈ H₃, ∀ x, P₁ (g x) ↔ P₁ x := fun g hg x ↦ by
    change g x ∈ MulAction.orbit H₃ (Sum.inl e) ↔ x ∈ MulAction.orbit H₃ (Sum.inl e)
    constructor
    · rintro ⟨⟨k, hk⟩, hkx⟩
      refine ⟨⟨g⁻¹ * k, mul_mem (inv_mem hg) hk⟩, ?_⟩
      change (g⁻¹ * k) (Sum.inl e) = x
      rw [Perm.mul_apply, show k (Sum.inl e) = g x from hkx]; simp
    · rintro ⟨⟨k, hk⟩, hkx⟩
      refine ⟨⟨g * k, mul_mem hg hk⟩, ?_⟩
      change (g * k) (Sum.inl e) = g x
      rw [Perm.mul_apply, show k (Sum.inl e) = x from hkx]
  have hP₁_ρ₃ : ∀ x, P₁ (ρ₃ x) ↔ P₁ x := hP₁_inv ρ₃ hρ₃_mem
  have hP₁_α₁ : ∀ x, P₁ (α₁ x) ↔ P₁ x := hP₁_inv α₁ hα₁_mem
  have hP₁_φ₃ : ∀ x, P₁ (φ₃ x) ↔ P₁ x := hP₁_inv φ₃ hφ₃_mem
  have hP₂_ρ₃ : ∀ x, P₂ (ρ₃ x) ↔ P₂ x := fun x ↦ not_congr (hP₁_ρ₃ x)
  have hP₂_α₁ : ∀ x, P₂ (α₁ x) ↔ P₂ x := fun x ↦ not_congr (hP₁_α₁ x)
  have hP₂_φ₃ : ∀ x, P₂ (φ₃ x) ↔ P₂ x := fun x ↦ not_congr (hP₁_φ₃ x)
  have hP₂_iff : ∀ x, P₂ x ↔ x ∈ MulAction.orbit H₃ (Sum.inr false) := fun x ↦ by
    constructor
    · intro hx; exact (hcover x).resolve_left hx
    · rintro ⟨⟨g, hg⟩, hgx⟩ hx
      have hgx' : g (Sum.inr false) = x := hgx
      exact hnot_d2 ((hP₁_inv g hg (Sum.inr false)).mp (hgx' ▸ hx))
  have hP₁_e : P₁ (Sum.inl e) := MulAction.mem_orbit_self _
  have hP₁_es : P₁ (Sum.inl e.symm) := (hP₁_α₁ (Sum.inl e)).mpr hP₁_e
  have hP₂_f : P₂ (Sum.inr false) := hnot_d2
  have hP₂_t : P₂ (Sum.inr true) := (hP₂_α₁ (Sum.inr false)).mpr hP₂_f
  have hP₁_bu : P₁ (Sum.inl b_u) := hbu_mem
  have hP₂_bw : P₂ (Sum.inl b_w) := (hP₂_iff _).mpr hbw_mem
  have hP₁_inl : ∀ x, P₁ x → ∃ d : G.Dart, x = Sum.inl d := by
    rintro (d | b) hx
    · exact ⟨d, rfl⟩
    · cases b
      · exact (hP₂_f hx).elim
      · exact (hP₂_t hx).elim
  -- Tail preservation and agreement of ρ₃ with M.rot away from {e.fst, e.snd}
  have hρ₂_fst : ∀ x, splitFst e (ρ₂ x) = splitFst e x := fun x ↦ by
    change splitFst e ((Equiv.swap (Sum.inl b_u) (Sum.inr false)) (ρ₁ x)) = splitFst e x
    by_cases h1 : ρ₁ x = Sum.inl b_u
    · rw [h1, Equiv.swap_apply_left]
      have hf := splitRho1_fst M e x; rw [h1] at hf; exact hu.symm.trans hf
    · by_cases h2 : ρ₁ x = Sum.inr false
      · rw [h2, Equiv.swap_apply_right]
        have hf := splitRho1_fst M e x; rw [h2] at hf; exact hu.trans hf
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact splitRho1_fst M e x
  have hρ₃_fst : ∀ x, splitFst e (ρ₃ x) = splitFst e x := fun x ↦ by
    change splitFst e ((Equiv.swap (Sum.inl b_w) (Sum.inl e.symm)) (ρ₂ x)) = splitFst e x
    by_cases h1 : ρ₂ x = Sum.inl b_w
    · rw [h1, Equiv.swap_apply_left]
      have hf := hρ₂_fst x; rw [h1] at hf; exact hw.symm.trans hf
    · by_cases h2 : ρ₂ x = Sum.inl e.symm
      · rw [h2, Equiv.swap_apply_right]
        have hf := hρ₂_fst x; rw [h2] at hf; exact hw.trans hf
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hρ₂_fst x
  have hρ₃_other : ∀ d : G.Dart, d.fst ≠ e.fst → d.fst ≠ e.snd →
      ρ₃ (Sum.inl d) = Sum.inl (M.rot d) := fun d h1 h2 ↦ by
    have hd_ne_e : d ≠ e := fun h ↦ h1 (congrArg (fun a : G.Dart ↦ a.fst) h)
    have hrot_fst : (M.rot d).fst = d.fst := M.rot_fst d
    have hrot_ne_es : M.rot d ≠ e.symm := fun h ↦
      h2 (hrot_fst.symm.trans (congrArg (fun a : G.Dart ↦ a.fst) h))
    have hrot_ne_bu : M.rot d ≠ b_u := fun h ↦
      h1 (hrot_fst.symm.trans ((congrArg (fun a : G.Dart ↦ a.fst) h).trans hu))
    have hrot_ne_bw : M.rot d ≠ b_w := fun h ↦
      h2 (hrot_fst.symm.trans ((congrArg (fun a : G.Dart ↦ a.fst) h).trans hw))
    have hρ₁_d : ρ₁ (Sum.inl d) = Sum.inl (M.rot d) := by
      rw [show ρ₁ = splitRho1 M e from rfl, splitRho1_def]; simp only [Perm.mul_apply]
      rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ hd_ne_e (Sum.inl.inj h)) Sum.inl_ne_inr]
      simp only [Equiv.Perm.sumCongr_apply, Sum.map_inl]
      exact Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr (fun h ↦ hrot_ne_es (Sum.inl.inj h))
    change (Equiv.swap (Sum.inl b_w) (Sum.inl e.symm))
      ((Equiv.swap (Sum.inl b_u) (Sum.inr false)) (ρ₁ (Sum.inl d))) = Sum.inl (M.rot d)
    rw [hρ₁_d, Equiv.swap_apply_of_ne_of_ne (fun h ↦ hrot_ne_bu (Sum.inl.inj h)) Sum.inl_ne_inr,
      Equiv.swap_apply_of_ne_of_ne (fun h ↦ hrot_ne_bw (Sum.inl.inj h))
        (fun h ↦ hrot_ne_es (Sum.inl.inj h))]
  have hρ₃_sc_other : ∀ d₁ d₂ : G.Dart, d₁.fst = d₂.fst → d₁.fst ≠ e.fst → d₁.fst ≠ e.snd →
      ρ₃.SameCycle (Sum.inl d₁) (Sum.inl d₂) := fun d₁ d₂ hfst h1 h2 ↦ by
    obtain ⟨n, hn⟩ := (M.sameCycle_of_fst_eq d₁ d₂ hfst).exists_nat_pow_eq
    suffices h : ∀ k : ℕ, (ρ₃ ^ k) (Sum.inl d₁) = Sum.inl ((M.rot ^ k) d₁) by
      exact ⟨(n : ℤ), by rw [zpow_natCast, h n, hn]⟩
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih]
      have hkf : ((M.rot ^ k) d₁).fst = d₁.fst := by
        clear ih hn
        induction k with
        | zero => rfl
        | succ m ihm => rw [pow_succ', Perm.mul_apply, M.rot_fst, ihm]
      exact hρ₃_other _ (hkf.symm ▸ h1) (hkf.symm ▸ h2)
  -- Vertex sets V₁, V₂ and their structural properties
  let V₁ : Set V := {v | ∃ x, P₁ x ∧ splitFst e x = v}
  let V₂ : Set V := {v | ∃ x, P₂ x ∧ splitFst e x = v}
  have he_fst₁ : e.fst ∈ V₁ := ⟨Sum.inl e, hP₁_e, rfl⟩
  have he_snd₁ : e.snd ∈ V₁ := ⟨Sum.inl e.symm, hP₁_es, rfl⟩
  have he_fst₂ : e.fst ∈ V₂ := ⟨Sum.inr false, hP₂_f, rfl⟩
  have he_snd₂ : e.snd ∈ V₂ := ⟨Sum.inr true, hP₂_t, rfl⟩
  have hunion : V₁ ∪ V₂ = Set.univ := by
    ext v; simp only [Set.mem_union, Set.mem_univ, iff_true]
    obtain ⟨w, _, hvw⟩ := hG.exists_adj_compl_of_two v v
    let d : G.Dart := ⟨(v, w), hvw⟩
    by_cases h : P₁ (Sum.inl d)
    · exact Or.inl ⟨Sum.inl d, h, rfl⟩
    · exact Or.inr ⟨Sum.inl d, h, rfl⟩
  have hinter : V₁ ∩ V₂ = {e.fst, e.snd} := by
    ext v; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨x₁, hx₁, hfx₁⟩, ⟨x₂, hx₂, hfx₂⟩⟩
      by_contra hne
      push Not at hne
      rcases x₁ with d₁ | b₁
      · rcases x₂ with d₂ | b₂
        · obtain ⟨k, hk⟩ := hρ₃_sc_other d₁ d₂ (hfx₁.trans hfx₂.symm)
            (fun h ↦ hne.1 (hfx₁.symm.trans h)) (fun h ↦ hne.2 (hfx₁.symm.trans h))
          have hmem : ρ₃ ^ k ∈ H₃ := zpow_mem hρ₃_mem k
          exact hx₂ ((hP₁_inv _ hmem (Sum.inl d₁)).mpr hx₁ |> fun h ↦ by rwa [hk] at h)
        · cases b₂
          · exact hne.1 hfx₂.symm
          · exact hne.2 hfx₂.symm
      · cases b₁
        · exact hne.1 hfx₁.symm
        · exact hne.2 hfx₁.symm
    · rintro (rfl | rfl)
      · exact ⟨he_fst₁, he_fst₂⟩
      · exact ⟨he_snd₁, he_snd₂⟩
  have hadj_sub : ∀ ⦃x y : V⦄, G.Adj x y → (x ∈ V₁ ∧ y ∈ V₁) ∨ (x ∈ V₂ ∧ y ∈ V₂) := by
    intro x y hxy
    let d : G.Dart := ⟨(x, y), hxy⟩
    by_cases h : P₁ (Sum.inl d)
    · exact Or.inl ⟨⟨Sum.inl d, h, rfl⟩, ⟨Sum.inl d.symm, (hP₁_α₁ (Sum.inl d)).mpr h, rfl⟩⟩
    · exact Or.inr ⟨⟨Sum.inl d, h, rfl⟩, ⟨Sum.inl d.symm, (hP₂_α₁ (Sum.inl d)).mpr h, rfl⟩⟩
  have hbu_snd_mem : b_u.snd ∈ V₁ ∧ b_u.snd ∉ V₂ := by
    have hm1 : b_u.snd ∈ V₁ := ⟨Sum.inl b_u.symm, (hP₁_α₁ (Sum.inl b_u)).mpr hP₁_bu, rfl⟩
    refine ⟨hm1, fun hm2 ↦ ?_⟩
    have hmem : b_u.snd ∈ ({e.fst, e.snd} : Set V) := hinter ▸ ⟨hm1, hm2⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h1 | h2
    · exact b_u.adj.ne (hu.trans h1.symm)
    · exact hnot_e (by
        have hEq : b_u = e := by apply Dart.ext; exact Prod.ext hu h2
        rw [hEq]; exact M.sameFace_refl e)
  have hbw_snd_mem : b_w.snd ∈ V₂ ∧ b_w.snd ∉ V₁ := by
    have hm2 : b_w.snd ∈ V₂ := ⟨Sum.inl b_w.symm, (hP₂_α₁ (Sum.inl b_w)).mpr hP₂_bw, rfl⟩
    refine ⟨hm2, fun hm1 ↦ ?_⟩
    have hmem : b_w.snd ∈ ({e.fst, e.snd} : Set V) := hinter ▸ ⟨hm1, hm2⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h1 | h2
    · exact hnot_es (by
        have hEq : b_w = e.symm := by apply Dart.ext; exact Prod.ext hw h1
        rwa [← hEq])
    · exact b_w.adj.ne (hw.trans h2.symm)
  have hcard₁ : 3 ≤ Nat.card V₁ := by
    rw [Nat.card_eq_fintype_card]
    let a₁ : V₁ := ⟨e.fst, he_fst₁⟩
    let a₂ : V₁ := ⟨e.snd, he_snd₁⟩
    let a₃ : V₁ := ⟨b_u.snd, hbu_snd_mem.1⟩
    have h12 : a₁ ≠ a₂ := fun h ↦ e.adj.ne (congrArg Subtype.val h)
    have h13 : a₁ ≠ a₃ := fun h ↦ by
      have hv : e.fst = b_u.snd := congrArg Subtype.val h
      exact hbu_snd_mem.2 (hv ▸ he_fst₂)
    have h23 : a₂ ≠ a₃ := fun h ↦ by
      have hv : e.snd = b_u.snd := congrArg Subtype.val h
      exact hbu_snd_mem.2 (hv ▸ he_snd₂)
    have hsub : ({a₁, a₂, a₃} : Finset V₁).card ≤ Fintype.card V₁ := Finset.card_le_univ _
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23] at hsub
    exact hsub
  have hcard₂ : 3 ≤ Nat.card V₂ := by
    rw [Nat.card_eq_fintype_card]
    let a₁ : V₂ := ⟨e.fst, he_fst₂⟩
    let a₂ : V₂ := ⟨e.snd, he_snd₂⟩
    let a₃ : V₂ := ⟨b_w.snd, hbw_snd_mem.1⟩
    have h12 : a₁ ≠ a₂ := fun h ↦ e.adj.ne (congrArg Subtype.val h)
    have h13 : a₁ ≠ a₃ := fun h ↦ by
      have hv : e.fst = b_w.snd := congrArg Subtype.val h
      exact hbw_snd_mem.2 (hv ▸ he_fst₁)
    have h23 : a₂ ≠ a₃ := fun h ↦ by
      have hv : e.snd = b_w.snd := congrArg Subtype.val h
      exact hbw_snd_mem.2 (hv ▸ he_snd₁)
    have hsub : ({a₁, a₂, a₃} : Finset V₂).card ≤ Fintype.card V₂ := Finset.card_le_univ _
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23] at hsub
    exact hsub
  have hconn₁ : (G.induce V₁).IsVertexConnected 2 :=
    isVertexConnected_two_of_two_cut hG hinter e.adj hadj_sub hcard₁
  have hconn₂ : (G.induce V₂).IsVertexConnected 2 :=
    isVertexConnected_two_of_two_cut hG (by rw [Set.inter_comm]; exact hinter) e.adj
      (fun _ _ h ↦ (hadj_sub h).symm) hcard₂
  -- Dart equivalences ι₁ and ι₂
  have hP₁_of_induce₁ : ∀ d : (G.induce V₁).Dart, P₁ (Sum.inl (dartIncl G V₁ d)) := by
    intro d
    by_contra hnot
    have hfst₂ : d.fst.1 ∈ V₂ := ⟨Sum.inl (dartIncl G V₁ d), hnot, rfl⟩
    have hsnd₂ : d.snd.1 ∈ V₂ :=
      ⟨Sum.inl (dartIncl G V₁ d).symm, (hP₂_α₁ (Sum.inl (dartIncl G V₁ d))).mpr hnot, rfl⟩
    have hf : d.fst.1 ∈ ({e.fst, e.snd} : Set V) := hinter ▸ ⟨d.fst.2, hfst₂⟩
    have hs : d.snd.1 ∈ ({e.fst, e.snd} : Set V) := hinter ▸ ⟨d.snd.2, hsnd₂⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf hs
    rcases hf with h1 | h1 <;> rcases hs with h2 | h2
    · exact d.adj.ne (Subtype.ext (h1.trans h2.symm))
    · exact hnot (by
        have hEq : dartIncl G V₁ d = e := by apply Dart.ext; exact Prod.ext h1 h2
        rw [hEq]; exact hP₁_e)
    · exact hnot (by
        have hEq : dartIncl G V₁ d = e.symm := by apply Dart.ext; exact Prod.ext h1 h2
        rw [hEq]; exact hP₁_es)
    · exact d.adj.ne (Subtype.ext (h1.trans h2.symm))
  let ι₁ : (G.induce V₁).Dart ≃ {x // P₁ x} :=
    { toFun := fun d ↦ ⟨Sum.inl (dartIncl G V₁ d), hP₁_of_induce₁ d⟩
      invFun := fun x ↦
        let d := (hP₁_inl x.1 x.2).choose
        have hd : x.1 = Sum.inl d := (hP₁_inl x.1 x.2).choose_spec
        have hdx : P₁ (Sum.inl d) := hd ▸ x.2
        ⟨(⟨d.fst, ⟨Sum.inl d, hdx, rfl⟩⟩,
          ⟨d.snd, ⟨Sum.inl d.symm, (hP₁_α₁ (Sum.inl d)).mpr hdx, rfl⟩⟩), d.adj⟩
      left_inv := fun d ↦ by
        apply dartIncl_injective G V₁
        have hspec := (hP₁_inl (Sum.inl (dartIncl G V₁ d)) (hP₁_of_induce₁ d)).choose_spec
        exact (Sum.inl.inj hspec).symm
      right_inv := fun x ↦ by
        apply Subtype.ext
        exact (hP₁_inl x.1 x.2).choose_spec.symm }
  let e₂ : (G.induce V₂).Dart := ⟨(⟨e.fst, he_fst₂⟩, ⟨e.snd, he_snd₂⟩), e.adj⟩
  have hP₂_of_induce₂ : ∀ d : (G.induce V₂).Dart,
      dartIncl G V₂ d ≠ e → dartIncl G V₂ d ≠ e.symm → P₂ (Sum.inl (dartIncl G V₂ d)) := by
    intro d hne1 hne2 hP1
    have hfst₁ : d.fst.1 ∈ V₁ := ⟨Sum.inl (dartIncl G V₂ d), hP1, rfl⟩
    have hsnd₁ : d.snd.1 ∈ V₁ :=
      ⟨Sum.inl (dartIncl G V₂ d).symm, (hP₁_α₁ (Sum.inl (dartIncl G V₂ d))).mpr hP1, rfl⟩
    have hf : d.fst.1 ∈ ({e.fst, e.snd} : Set V) := hinter ▸ ⟨hfst₁, d.fst.2⟩
    have hs : d.snd.1 ∈ ({e.fst, e.snd} : Set V) := hinter ▸ ⟨hsnd₁, d.snd.2⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf hs
    rcases hf with h1 | h1 <;> rcases hs with h2 | h2
    · exact d.adj.ne (Subtype.ext (h1.trans h2.symm))
    · exact hne1 (by apply Dart.ext; exact Prod.ext h1 h2)
    · exact hne2 (by apply Dart.ext; exact Prod.ext h1 h2)
    · exact d.adj.ne (Subtype.ext (h1.trans h2.symm))
  let ι₂ : (G.induce V₂).Dart ≃ {x // P₂ x} :=
    { toFun := fun d ↦
        if h1 : dartIncl G V₂ d = e then ⟨Sum.inr false, hP₂_f⟩
        else if h2 : dartIncl G V₂ d = e.symm then ⟨Sum.inr true, hP₂_t⟩
        else ⟨Sum.inl (dartIncl G V₂ d), hP₂_of_induce₂ d h1 h2⟩
      invFun := fun x ↦
        match x with
        | ⟨Sum.inr false, _⟩ => e₂
        | ⟨Sum.inr true, _⟩ => e₂.symm
        | ⟨Sum.inl d, hd⟩ =>
          ⟨(⟨d.fst, ⟨Sum.inl d, hd, rfl⟩⟩,
            ⟨d.snd, ⟨Sum.inl d.symm, (hP₂_α₁ (Sum.inl d)).mpr hd, rfl⟩⟩), d.adj⟩
      left_inv := fun d ↦ by
        dsimp only
        split_ifs with h1 h2
        · exact dartIncl_injective G V₂ h1.symm
        · exact dartIncl_injective G V₂ h2.symm
        · exact dartIncl_injective G V₂ rfl
      right_inv := fun ⟨x, hx⟩ ↦ by
        rcases x with d | b
        · have hne1 : d ≠ e := fun h ↦ hx (h ▸ hP₁_e)
          have hne2 : d ≠ e.symm := fun h ↦ hx (h ▸ hP₁_es)
          apply Subtype.ext; dsimp only
          split_ifs with h1 h2
          · exact (hne1 h1).elim
          · exact (hne2 h2).elim
          · rfl
        · cases b
          · apply Subtype.ext; dsimp only
            split_ifs with h1 h2
            · rfl
            · exact (h1 rfl).elim
            · exact (h1 rfl).elim
          · apply Subtype.ext; dsimp only
            have hne : e.symm ≠ e := fun h ↦
              e.adj.ne (congrArg (fun a : G.Dart ↦ a.fst) h).symm
            split_ifs with h1 h2
            · exact (hne h1).elim
            · rfl
            · exact (h2 rfl).elim }
  have hι₂_val : ∀ d : (G.induce V₂).Dart, (ι₂ d).1 =
      if dartIncl G V₂ d = e then Sum.inr false
      else if dartIncl G V₂ d = e.symm then Sum.inr true
      else Sum.inl (dartIncl G V₂ d) := fun d ↦ by
    dsimp only [ι₂, Equiv.coe_fn_mk]; split_ifs <;> rfl
  -- Check splitFst and α₁ intertwining under ι₁ and ι₂
  have hι₁_fst : ∀ d : (G.induce V₁).Dart, splitFst e (ι₁ d).1 = d.fst.1 := fun _ ↦ rfl
  have hι₂_fst : ∀ d : (G.induce V₂).Dart, splitFst e (ι₂ d).1 = d.fst.1 := fun d ↦ by
    rw [hι₂_val]
    split_ifs with h1 h2
    · exact (congrArg (fun a : G.Dart ↦ a.fst) h1).symm
    · exact (congrArg (fun a : G.Dart ↦ a.fst) h2).symm
    · rfl
  have hα₁_conj₁ : ι₁.symm.permCongr (α₁.subtypePerm hP₁_α₁) = (G.induce V₁).dartSymmPerm := by
    apply Equiv.ext; intro d
    apply ι₁.injective; apply Subtype.ext
    simp only [Equiv.permCongr_apply, Equiv.apply_symm_apply, Perm.subtypePerm_apply]
    rfl
  have hα₁_conj₂ : ι₂.symm.permCongr (α₁.subtypePerm hP₂_α₁) = (G.induce V₂).dartSymmPerm := by
    apply Equiv.ext; intro d
    apply ι₂.injective; apply Subtype.ext
    simp only [Equiv.permCongr_apply, Equiv.apply_symm_apply, Perm.subtypePerm_apply]
    change α₁ (ι₂ d).1 = (ι₂ d.symm).1
    rw [hι₂_val d, hι₂_val d.symm]
    have hne_ee : e.symm ≠ e := fun h ↦ e.adj.ne (congrArg (fun a : G.Dart ↦ a.fst) h).symm
    by_cases h1 : dartIncl G V₂ d = e
    · have h1s : dartIncl G V₂ d.symm = e.symm := by rw [← dartIncl_symm, h1]
      simp only [h1, h1s, hne_ee, ↓reduceIte]; rfl
    · by_cases h2 : dartIncl G V₂ d = e.symm
      · have h2s : dartIncl G V₂ d.symm = e := by rw [← dartIncl_symm, h2, Dart.symm_symm]
        simp only [h2, h2s, hne_ee, ↓reduceIte]; rfl
      · have h1s : dartIncl G V₂ d.symm ≠ e := fun h ↦
          h2 (by rw [← h, ← dartIncl_symm, Dart.symm_symm])
        have h2s : dartIncl G V₂ d.symm ≠ e.symm := fun h ↦
          h1 (by rw [← Dart.symm_symm (dartIncl G V₂ d), dartIncl_symm, h, Dart.symm_symm])
        simp only [h1, h2, h1s, h2s, ↓reduceIte]; rfl
  -- Euler characteristic = 2 on both P₁ and P₂
  have heuler_add := dartEulerChar_subtypePerm_add ρ₃ α₁ P₁ hP₁_ρ₃ hP₁_α₁
  have heuler_tot : TauCeti.dartEulerChar ρ₃ α₁ = 4 := by
    rw [dartEulerChar_eq_sum_sub_card_mul_right, ← Nat.card_eq_fintype_card,
      TauCeti.orbitCount_mul_comm ρ₃ α₁]
    change (TauCeti.orbitCount ρ₃ : ℤ) + (TauCeti.orbitCount α₁ : ℤ) +
      (TauCeti.orbitCount (α₁ * ρ₃) : ℤ) = (Nat.card (G.Dart ⊕ Bool) : ℤ) + 4 at heuler4
    omega
  have hle₁ : TauCeti.dartEulerChar (ρ₃.subtypePerm hP₁_ρ₃) (α₁.subtypePerm hP₁_α₁) ≤ 2 :=
    dartEulerChar_subtypePerm_orbit_le_two ρ₃ α₁ (Sum.inl e)
  have hle₂ : TauCeti.dartEulerChar (ρ₃.subtypePerm hP₂_ρ₃) (α₁.subtypePerm hP₂_α₁) ≤ 2 := by
    let eq₂ : {x // P₂ x} ≃ {x // x ∈ MulAction.orbit H₃ (Sum.inr false)} :=
      Equiv.subtypeEquivRight hP₂_iff
    have hbase := dartEulerChar_subtypePerm_orbit_le_two ρ₃ α₁ (Sum.inr false)
    rw [← TauCeti.dartEulerChar_permCongr eq₂]
    convert hbase using 2
    · apply Equiv.ext; intro y; apply Subtype.ext; rfl
    · apply Equiv.ext; intro y; apply Subtype.ext; rfl
  have heuler_P₁ : TauCeti.dartEulerChar (ρ₃.subtypePerm hP₁_ρ₃) (α₁.subtypePerm hP₁_α₁) = 2 := by
    omega
  have heuler_P₂ : TauCeti.dartEulerChar (ρ₃.subtypePerm hP₂_ρ₃) (α₁.subtypePerm hP₂_α₁) = 2 := by
    omega
  -- Transitivity of ρ₃ on vertex fibers inside P₁ and inside P₂
  have hρ₁_fst_zpow : ∀ (k : ℤ) (x : G.Dart ⊕ Bool), splitFst e ((ρ₁ ^ k) x) = splitFst e x := by
    intro k
    refine Int.induction_on k (fun _ ↦ rfl)
      (fun n ih x ↦ by rw [zpow_add_one, Perm.mul_apply, ih, splitRho1_fst])
      (fun n ih x ↦ by
        rw [zpow_sub_one, Perm.mul_apply, ih]
        simpa [ρ₁] using (splitRho1_fst M e (ρ₁⁻¹ x)).symm)
  have hρ₂_fst_zpow : ∀ (k : ℤ) (x : G.Dart ⊕ Bool), splitFst e ((ρ₂ ^ k) x) = splitFst e x := by
    intro k
    refine Int.induction_on k (fun _ ↦ rfl)
      (fun n ih x ↦ by rw [zpow_add_one, Perm.mul_apply, ih, hρ₂_fst])
      (fun n ih x ↦ by
        rw [zpow_sub_one, Perm.mul_apply, ih]
        simpa using (hρ₂_fst (ρ₂⁻¹ x)).symm)
  have hρ₃_eq_ρ₂_of_u : ∀ x, splitFst e x = e.fst → ∀ k : ℕ, (ρ₃ ^ k) x = (ρ₂ ^ k) x := by
    intro x hx k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih]
      have hf : splitFst e (ρ₂ ((ρ₂ ^ k) x)) = e.fst := by
        rw [hρ₂_fst, show (ρ₂ ^ k) x = (ρ₂ ^ (k : ℤ)) x by simp, hρ₂_fst_zpow, hx]
      have hne1 : ρ₂ ((ρ₂ ^ k) x) ≠ Sum.inl b_w := fun h ↦
        e.adj.ne (hf.symm.trans ((congrArg (splitFst e) h).trans hw))
      have hne2 : ρ₂ ((ρ₂ ^ k) x) ≠ Sum.inl e.symm := fun h ↦
        e.adj.ne (hf.symm.trans (congrArg (splitFst e) h))
      exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
  have hρ₂_eq_ρ₁_of_w : ∀ x, splitFst e x = e.snd → ∀ k : ℕ, (ρ₂ ^ k) x = (ρ₁ ^ k) x := by
    intro x hx k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih]
      have hf : splitFst e (ρ₁ ((ρ₁ ^ k) x)) = e.snd := by
        rw [splitRho1_fst, show (ρ₁ ^ k) x = (ρ₁ ^ (k : ℤ)) x by simp, hρ₁_fst_zpow, hx]
      have hne1 : ρ₁ ((ρ₁ ^ k) x) ≠ Sum.inl b_u := fun h ↦
        e.adj.ne (hu.symm.trans ((congrArg (splitFst e) h.symm).trans hf))
      have hne2 : ρ₁ ((ρ₁ ^ k) x) ≠ Sum.inr false := fun h ↦
        e.adj.ne ((congrArg (splitFst e) h.symm).trans hf)
      exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
  have hρ₃_sc_u : ∀ x, splitFst e x = e.fst →
      ρ₃.SameCycle x (Sum.inl b_u) ∨ ρ₃.SameCycle x (Sum.inr false) := by
    intro x hx
    have hsc1 : ρ₁.SameCycle x (Sum.inl b_u) :=
      splitRho1_sameCycle_of_fst_eq M e x (Sum.inl b_u) (hx.trans hu.symm)
    have hρ₂_def : ρ₂ = Equiv.swap (Sum.inl b_u) (Sum.inr false) * ρ₁ := splitRho2_def M b_u e
    rcases sameCycle_swap_mul_or_of_sameCycle (b := Sum.inr false) hsc1 with h2 | h2
    · obtain ⟨n, hn⟩ := h2.exists_nat_pow_eq
      exact Or.inl ⟨(n : ℤ), by rw [zpow_natCast, hρ₃_eq_ρ₂_of_u x hx n, hρ₂_def, hn]⟩
    · obtain ⟨n, hn⟩ := h2.exists_nat_pow_eq
      exact Or.inr ⟨(n : ℤ), by rw [zpow_natCast, hρ₃_eq_ρ₂_of_u x hx n, hρ₂_def, hn]⟩
  have hρ₃_sc_w : ∀ x, splitFst e x = e.snd →
      ρ₃.SameCycle x (Sum.inl b_w) ∨ ρ₃.SameCycle x (Sum.inl e.symm) := by
    intro x hx
    obtain ⟨n, hn⟩ := (splitRho1_sameCycle_of_fst_eq M e x (Sum.inl b_w)
      (hx.trans hw.symm)).exists_nat_pow_eq
    have hsc2 : ρ₂.SameCycle x (Sum.inl b_w) :=
      ⟨(n : ℤ), by rw [zpow_natCast, hρ₂_eq_ρ₁_of_w x hx n, hn]⟩
    have hρ₃_def : ρ₃ = Equiv.swap (Sum.inl b_w) (Sum.inl e.symm) * ρ₂ := splitRho3_def M b_u b_w e
    rw [hρ₃_def]
    exact sameCycle_swap_mul_or_of_sameCycle (b := Sum.inl e.symm) hsc2
  have hρ₃_sc_P₁ : ∀ x y : G.Dart ⊕ Bool, P₁ x → P₁ y → splitFst e x = splitFst e y →
      ρ₃.SameCycle x y := by
    intro x y hx hy hfst
    by_cases hu' : splitFst e x = e.fst
    · have h1 : ρ₃.SameCycle x (Sum.inl b_u) := (hρ₃_sc_u x hu').resolve_right fun ⟨k, hk⟩ ↦
        hP₂_f ((hP₁_inv _ (zpow_mem hρ₃_mem k) x).mpr hx |> fun h ↦ by rwa [hk] at h)
      have h2 : ρ₃.SameCycle y (Sum.inl b_u) :=
        (hρ₃_sc_u y (hfst.symm.trans hu')).resolve_right fun ⟨k, hk⟩ ↦
          hP₂_f ((hP₁_inv _ (zpow_mem hρ₃_mem k) y).mpr hy |> fun h ↦ by rwa [hk] at h)
      exact h1.trans h2.symm
    · by_cases hw' : splitFst e x = e.snd
      · have h1 : ρ₃.SameCycle x (Sum.inl e.symm) := (hρ₃_sc_w x hw').resolve_left fun ⟨k, hk⟩ ↦
          hP₂_bw ((hP₁_inv _ (zpow_mem hρ₃_mem k) x).mpr hx |> fun h ↦ by rwa [hk] at h)
        have h2 : ρ₃.SameCycle y (Sum.inl e.symm) :=
          (hρ₃_sc_w y (hfst.symm.trans hw')).resolve_left fun ⟨k, hk⟩ ↦
            hP₂_bw ((hP₁_inv _ (zpow_mem hρ₃_mem k) y).mpr hy |> fun h ↦ by rwa [hk] at h)
        exact h1.trans h2.symm
      · obtain ⟨dx, rfl⟩ := hP₁_inl x hx
        obtain ⟨dy, rfl⟩ := hP₁_inl y hy
        exact hρ₃_sc_other dx dy hfst hu' hw'
  have hρ₃_sc_P₂ : ∀ x y : G.Dart ⊕ Bool, P₂ x → P₂ y → splitFst e x = splitFst e y →
      ρ₃.SameCycle x y := by
    intro x y hx hy hfst
    by_cases hu' : splitFst e x = e.fst
    · have h1 : ρ₃.SameCycle x (Sum.inr false) := (hρ₃_sc_u x hu').resolve_left fun ⟨k, hk⟩ ↦
        hx ((hP₁_inv _ (zpow_mem hρ₃_mem k) x).mp (by rwa [hk]))
      have h2 : ρ₃.SameCycle y (Sum.inr false) :=
        (hρ₃_sc_u y (hfst.symm.trans hu')).resolve_left fun ⟨k, hk⟩ ↦
          hy ((hP₁_inv _ (zpow_mem hρ₃_mem k) y).mp (by rwa [hk]))
      exact h1.trans h2.symm
    · by_cases hw' : splitFst e x = e.snd
      · have h1 : ρ₃.SameCycle x (Sum.inl b_w) := (hρ₃_sc_w x hw').resolve_right fun ⟨k, hk⟩ ↦
          hx ((hP₁_inv _ (zpow_mem hρ₃_mem k) x).mp (by rwa [hk]))
        have h2 : ρ₃.SameCycle y (Sum.inl b_w) :=
          (hρ₃_sc_w y (hfst.symm.trans hw')).resolve_right fun ⟨k, hk⟩ ↦
            hy ((hP₁_inv _ (zpow_mem hρ₃_mem k) y).mp (by rwa [hk]))
        exact h1.trans h2.symm
      · rcases x with dx | bx
        · rcases y with dy | by_
          · exact hρ₃_sc_other dx dy hfst hu' hw'
          · cases by_
            · exact (hu' hfst).elim
            · exact (hw' hfst).elim
        · cases bx
          · exact (hu' rfl).elim
          · exact (hw' rfl).elim
  -- Construct M₁ and M₂
  let _ := Fintype.ofFinite (G.induce V₁).Dart
  let _ := Fintype.ofFinite (G.induce V₂).Dart
  have hsub₁_zpow : ∀ (k : ℤ) (y : {x // P₁ x}),
      (((ρ₃.subtypePerm hP₁_ρ₃) ^ k) y).1 = (ρ₃ ^ k) y.1 := fun k ↦
    Int.induction_on k (fun _ ↦ rfl)
      (fun n ih y ↦ by
        rw [zpow_add_one, zpow_add_one, Perm.mul_apply, Perm.mul_apply, ih, Perm.subtypePerm_apply])
      (fun n ih y ↦ by
        rw [zpow_sub_one, zpow_sub_one, Perm.mul_apply, Perm.mul_apply, ih,
          ← Perm.subtypePerm_inv, Perm.subtypePerm_apply]
        exact hP₁_inv _ (inv_mem hρ₃_mem))
  have hsub₂_zpow : ∀ (k : ℤ) (y : {x // P₂ x}),
      (((ρ₃.subtypePerm hP₂_ρ₃) ^ k) y).1 = (ρ₃ ^ k) y.1 := fun k ↦
    Int.induction_on k (fun _ ↦ rfl)
      (fun n ih y ↦ by
        rw [zpow_add_one, zpow_add_one, Perm.mul_apply, Perm.mul_apply, ih, Perm.subtypePerm_apply])
      (fun n ih y ↦ by
        rw [zpow_sub_one, zpow_sub_one, Perm.mul_apply, Perm.mul_apply, ih,
          ← Perm.subtypePerm_inv, Perm.subtypePerm_apply]
        exact fun x ↦ not_congr (hP₁_inv _ (inv_mem hρ₃_mem) x))
  let M₁ : PlanarMap (G.induce V₁) :=
    PlanarMap.ofDartEulerChar (ι₁.symm.permCongr (ρ₃.subtypePerm hP₁_ρ₃))
      (fun d ↦ by
        apply Subtype.ext
        rw [← hι₁_fst]
        simp only [Equiv.permCongr_apply, Equiv.apply_symm_apply, Perm.subtypePerm_apply]
        exact (hρ₃_fst (ι₁ d).1).trans (hι₁_fst d))
      (fun d₁ d₂ hfst ↦ by
        obtain ⟨k, hk⟩ := hρ₃_sc_P₁ (ι₁ d₁).1 (ι₁ d₂).1 (ι₁ d₁).2 (ι₁ d₂).2
          (by rw [hι₁_fst, hι₁_fst, hfst])
        refine ⟨k, ?_⟩
        rw [show (ι₁.symm.permCongr (ρ₃.subtypePerm hP₁_ρ₃)) ^ k =
          ι₁.symm.permCongr ((ρ₃.subtypePerm hP₁_ρ₃) ^ k) from
          (map_zpow ι₁.symm.permCongrHom _ k).symm]
        apply ι₁.injective; apply Subtype.ext
        simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
        rw [hsub₁_zpow]; exact hk)
      (by rw [← hα₁_conj₁, TauCeti.dartEulerChar_permCongr]; exact heuler_P₁)
  let M₂ : PlanarMap (G.induce V₂) :=
    PlanarMap.ofDartEulerChar (ι₂.symm.permCongr (ρ₃.subtypePerm hP₂_ρ₃))
      (fun d ↦ by
        apply Subtype.ext
        rw [← hι₂_fst]
        simp only [Equiv.permCongr_apply, Equiv.apply_symm_apply, Perm.subtypePerm_apply]
        exact (hρ₃_fst (ι₂ d).1).trans (hι₂_fst d))
      (fun d₁ d₂ hfst ↦ by
        obtain ⟨k, hk⟩ := hρ₃_sc_P₂ (ι₂ d₁).1 (ι₂ d₂).1 (ι₂ d₁).2 (ι₂ d₂).2
          (by rw [hι₂_fst, hι₂_fst, hfst])
        refine ⟨k, ?_⟩
        rw [show (ι₂.symm.permCongr (ρ₃.subtypePerm hP₂_ρ₃)) ^ k =
          ι₂.symm.permCongr ((ρ₃.subtypePerm hP₂_ρ₃) ^ k) from
          (map_zpow ι₂.symm.permCongrHom _ k).symm]
        apply ι₂.injective; apply Subtype.ext
        simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
        rw [hsub₂_zpow]; exact hk)
      (by rw [← hα₁_conj₂, TauCeti.dartEulerChar_permCongr]; exact heuler_P₂)
  -- Face-permutation intertwining with φ₃
  have hface₁ : ∀ d : (G.induce V₁).Dart, (ι₁ (M₁.facePerm d)).1 = φ₃ (ι₁ d).1 := fun d ↦ by
    rw [PlanarMap.facePerm_def, Perm.mul_apply]
    change (ι₁ (ι₁.symm ((ρ₃.subtypePerm hP₁_ρ₃) (ι₁ ((G.induce V₁).dartSymmPerm d))))).1 =
      ρ₃ (α₁ (ι₁ d).1)
    rw [Equiv.apply_symm_apply, Perm.subtypePerm_apply, ← hα₁_conj₁, Equiv.permCongr_apply,
      Equiv.symm_symm, Equiv.apply_symm_apply, Perm.subtypePerm_apply]
  have hface₂ : ∀ d : (G.induce V₂).Dart, (ι₂ (M₂.facePerm d)).1 = φ₃ (ι₂ d).1 := fun d ↦ by
    rw [PlanarMap.facePerm_def, Perm.mul_apply]
    change (ι₂ (ι₂.symm ((ρ₃.subtypePerm hP₂_ρ₃) (ι₂ ((G.induce V₂).dartSymmPerm d))))).1 =
      ρ₃ (α₁ (ι₂ d).1)
    rw [Equiv.apply_symm_apply, Perm.subtypePerm_apply, ← hα₁_conj₂, Equiv.permCongr_apply,
      Equiv.symm_symm, Equiv.apply_symm_apply, Perm.subtypePerm_apply]
  have hface₁_pow : ∀ (n : ℕ) (d : (G.induce V₁).Dart),
      (ι₁ ((M₁.facePerm ^ n) d)).1 = (φ₃ ^ n) (ι₁ d).1 := fun n d ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, hface₁, ih]
  have hface₂_pow : ∀ (n : ℕ) (d : (G.induce V₂).Dart),
      (ι₂ ((M₂.facePerm ^ n) d)).1 = (φ₃ ^ n) (ι₂ d).1 := fun n d ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, hface₂, ih]
  have hsameFace₁_iff : ∀ d a : (G.induce V₁).Dart,
      M₁.SameFace d a ↔ φ₃.SameCycle (ι₁ d).1 (ι₁ a).1 := fun d a ↦ by
    constructor
    · intro h; obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
      exact ⟨(n : ℤ), by rw [zpow_natCast, ← hface₁_pow, hn]⟩
    · intro h; obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
      refine ⟨(n : ℤ), ?_⟩
      rw [zpow_natCast]
      exact ι₁.injective (Subtype.ext ((hface₁_pow n d).trans hn))
  have hsameFace₂_iff : ∀ d a : (G.induce V₂).Dart,
      M₂.SameFace d a ↔ φ₃.SameCycle (ι₂ d).1 (ι₂ a).1 := fun d a ↦ by
    constructor
    · intro h; obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
      exact ⟨(n : ℤ), by rw [zpow_natCast, ← hface₂_pow, hn]⟩
    · intro h; obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
      refine ⟨(n : ℤ), ?_⟩
      rw [zpow_natCast]
      exact ι₂.injective (Subtype.ext ((hface₂_pow n d).trans hn))
  -- Outer-face orbit splitting
  have houter_φ₃ : ∀ d₀ : G.Dart, M.SameFace d₀ b_u →
      φ₃.SameCycle (Sum.inl d₀) (Sum.inl e.symm) ∨ φ₃.SameCycle (Sum.inl d₀) (Sum.inr false) := by
    intro d₀ hd₀
    have hφ₁_d0_bu : φ₁.SameCycle (Sum.inl d₀) (Sum.inl b_u) := by
      obtain ⟨n, hn⟩ := hd₀.exists_nat_pow_eq
      suffices h : ∀ j : ℕ, (φ₁ ^ j) (Sum.inl d₀) = Sum.inl ((M.facePerm ^ j) d₀) by
        exact ⟨(n : ℤ), by rw [zpow_natCast, h n, hn]⟩
      intro j
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih]
        have hne_cur : (M.facePerm ^ j) d₀ ≠ e.symm := fun heq ↦
          hnot_es (hd₀.symm.trans ⟨(j : ℤ), by simpa using heq⟩)
        have hne_nxt : M.facePerm ((M.facePerm ^ j) d₀) ≠ e.symm := fun heq ↦
          hnot_es (hd₀.symm.trans ⟨((j + 1 : ℕ) : ℤ), by
            rw [zpow_natCast, pow_succ', Perm.mul_apply]; exact heq⟩)
        change (splitRho1 M e * addEdgeSumSymm G) (Sum.inl ((M.facePerm ^ j) d₀)) =
          Sum.inl (M.facePerm ((M.facePerm ^ j) d₀))
        rw [splitRho1_mul_symm]; simp only [Perm.mul_apply]
        rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ hne_cur (Sum.inl.inj h)) Sum.inl_ne_inr]
        simp only [Equiv.Perm.sumCongr_apply, Sum.map_inl]
        rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ hne_nxt (Sum.inl.inj h)) Sum.inl_ne_inr,
          Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr (fun h ↦ hne_nxt (Sum.inl.inj h))]
    have hφ₁_d2 : φ₁ (Sum.inr false) = Sum.inl e.symm := by
      change (splitRho1 M e * addEdgeSumSymm G) (Sum.inr false) = Sum.inl e.symm
      rw [splitRho1_mul_symm]; simp only [Perm.mul_apply]
      rw [Equiv.swap_apply_of_ne_of_ne (x := Sum.inr false) (by simp) (by simp)]
      simp only [Equiv.Perm.sumCongr_apply, Sum.map_inr, Perm.one_apply]
      rw [Equiv.swap_apply_of_ne_of_ne (x := Sum.inr false) (by simp) (by simp),
        Equiv.swap_apply_left]
    have hφ₁_d1' : φ₁ (Sum.inl e.symm) = Sum.inr false := by
      change (splitRho1 M e * addEdgeSumSymm G) (Sum.inl e.symm) = Sum.inr false
      rw [splitRho1_mul_symm]
      simp only [Perm.mul_apply, Equiv.swap_apply_left, Equiv.Perm.sumCongr_apply, Sum.map_inr,
        Perm.one_apply, Equiv.swap_apply_right]
    have hφ₁_not_bu : ¬ φ₁.SameCycle (Sum.inl b_u) (Sum.inr false) := by
      intro h
      have hinv : ∀ k : ℕ, (φ₁ ^ k) (Sum.inr false) = Sum.inr false ∨
          (φ₁ ^ k) (Sum.inr false) = Sum.inl e.symm := fun k ↦ by
        induction k with
        | zero => exact Or.inl rfl
        | succ k ih =>
          rw [pow_succ', Perm.mul_apply]
          rcases ih with h0 | h0 <;> rw [h0]
          · exact Or.inr hφ₁_d2
          · exact Or.inl hφ₁_d1'
      obtain ⟨n, hn⟩ := h.symm.exists_nat_pow_eq
      rcases hinv n with h0 | h0
      · exact Sum.inl_ne_inr (hn.symm.trans h0)
      · exact hbu_ne_es (Sum.inl.inj (hn.symm.trans h0))
    have hφ₂_eq : φ₂ = Equiv.swap (Sum.inl b_u) (Sum.inr false) * φ₁ := by
      change splitRho2 M b_u e * α₁ =
        Equiv.swap (Sum.inl b_u) (Sum.inr false) * (splitRho1 M e * α₁)
      rw [splitRho2_def, mul_assoc]
    have hφ₂_sc_bu_d2 : φ₂.SameCycle (Sum.inl b_u) (Sum.inr false) := by
      rw [hφ₂_eq]
      exact TauCeti.sameCycle_swap_mul_of_mem_periodicPts_of_not_sameCycle
        (φ₁.injective.mem_periodicPts _) hφ₁_not_bu
    have hφ₂_d0_es : φ₂.SameCycle (Sum.inl d₀) (Sum.inl e.symm) := by
      have h1 : φ₂.SameCycle (Sum.inl d₀) (Sum.inl b_u) := by
        rw [hφ₂_eq]; exact (hφ₂_eq ▸ hφ₂_sc_bu_d2).swap_mul_of_sameCycle hφ₁_d0_bu
      have h2 : φ₂.SameCycle (Sum.inr false) (Sum.inl e.symm) := by
        rw [hφ₂_eq]
        exact (hφ₂_eq ▸ hφ₂_sc_bu_d2).swap_mul_of_sameCycle ⟨1, by rw [zpow_one]; exact hφ₁_d2⟩
      exact h1.trans (hφ₂_sc_bu_d2.trans h2)
    have hφ₃_eq : φ₃ = Equiv.swap (Sum.inl e.symm) (Sum.inl b_w) * φ₂ := by
      rw [Equiv.swap_comm]
      change splitRho3 M b_u b_w e * α₁ =
        Equiv.swap (Sum.inl b_w) (Sum.inl e.symm) * (splitRho2 M b_u e * α₁)
      rw [splitRho3_def, mul_assoc]
    rcases sameCycle_swap_mul_or_of_sameCycle (b := Sum.inl b_w) hφ₂_d0_es with h | h
    · exact Or.inl (hφ₃_eq.symm ▸ h)
    · refine Or.inr ((hφ₃_eq.symm ▸ h).trans ?_)
      exact (SameCycle.symm ⟨1, by rw [zpow_one]; exact splitFace3_apply_d2 M hbu_ne_es⟩)
  -- Projection π : G.Dart ⊕ Bool → G.Dart for non-outer face preservation
  let π : G.Dart ⊕ Bool → G.Dart := fun x ↦
    match x with
    | Sum.inl d => d
    | Sum.inr false => e
    | Sum.inr true => e.symm
  have hπ_ι₂ : ∀ d : (G.induce V₂).Dart, π (ι₂ d).1 = dartIncl G V₂ d := fun d ↦ by
    rw [hι₂_val]; split_ifs with h1 h2 <;> [exact h1.symm; exact h2.symm; rfl]
  let e₁s : (G.induce V₁).Dart := ⟨(⟨e.snd, he_snd₁⟩, ⟨e.fst, he_fst₁⟩), e.adj.symm⟩
  have hι₁_e₁s : (ι₁ e₁s).1 = Sum.inl e.symm := rfl
  have hι₂_e₂ : (ι₂ e₂).1 = Sum.inr false := by
    rw [hι₂_val, show dartIncl G V₂ e₂ = e from rfl]; simp
  refine ⟨{
    V₁ := V₁
    V₂ := V₂
    M₁ := M₁
    M₂ := M₂
    union_eq := hunion
    inter_eq := hinter
    bu_snd_mem := hbu_snd_mem
    bw_snd_mem := hbw_snd_mem
    adj_subset := hadj_sub
    conn₁ := hconn₁
    conn₂ := hconn₂
    e_fst_mem₁ := he_fst₁
    e_snd_mem₁ := he_snd₁
    e_fst_mem₂ := he_fst₂
    e_snd_mem₂ := he_snd₂
    outer_mem_or := fun d₀ hd₀ ↦ by
      rcases houter_φ₃ d₀ hd₀ with h1 | h2
      · have hx₁ : P₁ (Sum.inl d₀) := by
          obtain ⟨k, hk⟩ := h1
          exact (hP₁_inv _ (zpow_mem hφ₃_mem k) (Sum.inl d₀)).mp (by rwa [hk])
        let d₁ := ι₁.symm ⟨Sum.inl d₀, hx₁⟩
        have hd₁ : (ι₁ d₁).1 = Sum.inl d₀ := congrArg Subtype.val (ι₁.apply_symm_apply _)
        refine Or.inl ⟨d₁, Sum.inl.inj hd₁, (hsameFace₁_iff d₁ e₁s).mpr ?_⟩
        rwa [hd₁, hι₁_e₁s]
      · have hx₂ : P₂ (Sum.inl d₀) := by
          obtain ⟨k, hk⟩ := h2
          exact (hP₂_iff _).mpr ⟨⟨(φ₃ ^ k)⁻¹, inv_mem (zpow_mem hφ₃_mem k)⟩, by
            change (φ₃ ^ k)⁻¹ (Sum.inr false) = Sum.inl d₀
            rw [← hk]; simp⟩
        let d₂ := ι₂.symm ⟨Sum.inl d₀, hx₂⟩
        have hd₂ : (ι₂ d₂).1 = Sum.inl d₀ := congrArg Subtype.val (ι₂.apply_symm_apply _)
        have hincl : dartIncl G V₂ d₂ = d₀ := by rw [← hπ_ι₂ d₂, hd₂]
        refine Or.inr ⟨d₂, hincl, (hsameFace₂_iff d₂ e₂).mpr ?_⟩
        rwa [hd₂, hι₂_e₂]
    inner₁_pow_eq := fun d hnot ↦ by
      have hnot_sc : ∀ k : ℕ, ¬ φ₃.SameCycle (ι₁ ((M₁.facePerm ^ k) d)).1 (Sum.inl e.symm) := by
        intro k h
        have hsc : φ₃.SameCycle (ι₁ d).1 (Sum.inl e.symm) := by
          rw [hface₁_pow] at h
          exact Perm.SameCycle.trans ⟨(k : ℤ), by rw [zpow_natCast]⟩ h
        exact hnot ((hsameFace₁_iff d e₁s).mpr (by rwa [hι₁_e₁s]))
      have hnot_out : ¬ M.SameFace (dartIncl G V₁ d) b_u := fun h ↦ by
        rcases houter_φ₃ (dartIncl G V₁ d) h with h1 | h2
        · exact hnot_sc 0 h1
        · obtain ⟨k, hk⟩ := h2
          exact hP₂_f ((hP₁_inv _ (zpow_mem hφ₃_mem k) (ι₁ d).1).mpr (ι₁ d).2 |> fun hm ↦ by
            rwa [show (ι₁ d).1 = Sum.inl (dartIncl G V₁ d) from rfl, hk] at hm)
      refine ⟨hnot_out, fun n ↦ ?_⟩
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ← ih]
        set c := (M₁.facePerm ^ n) d
        have hc_not : ¬ φ₃.SameCycle (Sum.inl (dartIncl G V₁ c)) (Sum.inl e.symm) := hnot_sc n
        have hne_cur : dartIncl G V₁ c ≠ e.symm := fun heq ↦
          hc_not (heq ▸ SameCycle.refl _ _)
        have hstep : φ₃ (Sum.inl (dartIncl G V₁ c)) = Sum.inl (M.facePerm (dartIncl G V₁ c)) := by
          have hφ₃_def : φ₃ = Equiv.swap (Sum.inl b_w) (Sum.inl e.symm) *
              Equiv.swap (Sum.inl b_u) (Sum.inr false) *
              (splitRho1 M e * addEdgeSumSymm G) := by
            change splitRho3 M b_u b_w e * addEdgeSumSymm G = _
            rw [splitRho3_def, splitRho2_def, mul_assoc, mul_assoc, mul_assoc]
          have hφ₁_c : (splitRho1 M e * addEdgeSumSymm G) (Sum.inl (dartIncl G V₁ c)) =
              if M.facePerm (dartIncl G V₁ c) = e.symm then Sum.inr true
              else Sum.inl (M.facePerm (dartIncl G V₁ c)) := by
            rw [splitRho1_mul_symm]; simp only [Perm.mul_apply]
            rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ hne_cur (Sum.inl.inj h)) Sum.inl_ne_inr]
            simp only [Equiv.Perm.sumCongr_apply, Sum.map_inl]
            by_cases hm : M.facePerm (dartIncl G V₁ c) = e.symm
            · simp only [hm, ↓reduceIte, Equiv.swap_apply_left]
              exact Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
            · simp only [hm, ↓reduceIte]
              rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ hm (Sum.inl.inj h)) Sum.inl_ne_inr,
                Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr (fun h ↦ hm (Sum.inl.inj h))]
          have hne_m_es : M.facePerm (dartIncl G V₁ c) ≠ e.symm := fun hm ↦ by
            have hval : φ₃ (Sum.inl (dartIncl G V₁ c)) = Sum.inr true := by
              rw [hφ₃_def, Perm.mul_apply, Perm.mul_apply, hφ₁_c]
              simp only [hm, ↓reduceIte]
              rw [Equiv.swap_apply_of_ne_of_ne (x := Sum.inr true) (by simp) (by simp),
                Equiv.swap_apply_of_ne_of_ne (x := Sum.inr true) (by simp) (by simp)]
            exact hP₂_t (hval ▸ (hP₁_φ₃ (ι₁ c).1).mpr (ι₁ c).2)
          have hne_m_bu : M.facePerm (dartIncl G V₁ c) ≠ b_u := fun hm ↦ by
            have hval : φ₃ (Sum.inl (dartIncl G V₁ c)) = Sum.inr false := by
              rw [hφ₃_def, Perm.mul_apply, Perm.mul_apply, hφ₁_c]
              simp only [hne_m_es, ↓reduceIte]
              rw [hm, Equiv.swap_apply_left]
              exact Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
            exact hP₂_f (hval ▸ (hP₁_φ₃ (ι₁ c).1).mpr (ι₁ c).2)
          have hne_m_bw : M.facePerm (dartIncl G V₁ c) ≠ b_w := fun hm ↦ by
            have hval : φ₃ (Sum.inl (dartIncl G V₁ c)) = Sum.inl e.symm := by
              rw [hφ₃_def, Perm.mul_apply, Perm.mul_apply, hφ₁_c]
              simp only [hne_m_es, ↓reduceIte]
              rw [hm, Equiv.swap_apply_of_ne_of_ne
                  (fun h ↦ hbu_ne_bw (Sum.inl.inj h).symm) Sum.inl_ne_inr,
                Equiv.swap_apply_left]
            exact hc_not ⟨1, by rw [zpow_one]; exact hval⟩
          rw [hφ₃_def, Perm.mul_apply, Perm.mul_apply, hφ₁_c]
          simp only [hne_m_es, ↓reduceIte]
          rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ hne_m_bu (Sum.inl.inj h)) Sum.inl_ne_inr,
            Equiv.swap_apply_of_ne_of_ne (fun h ↦ hne_m_bw (Sum.inl.inj h))
              (fun h ↦ hne_m_es (Sum.inl.inj h))]
        exact Sum.inl.inj ((hface₁ c).trans hstep)
    inner₂_pow_eq := fun d hnot ↦ by
      have hnot_sc : ∀ k : ℕ, ¬ φ₃.SameCycle (ι₂ ((M₂.facePerm ^ k) d)).1 (Sum.inr false) := by
        intro k h
        have hsc : φ₃.SameCycle (ι₂ d).1 (Sum.inr false) := by
          rw [hface₂_pow] at h
          exact Perm.SameCycle.trans ⟨(k : ℤ), by rw [zpow_natCast]⟩ h
        exact hnot ((hsameFace₂_iff d e₂).mpr (by rwa [hι₂_e₂]))
      have hnot_out : ¬ M.SameFace (dartIncl G V₂ d) b_u := fun h ↦ by
        by_cases heq_e : dartIncl G V₂ d = e
        · exact hnot_e (heq_e ▸ h.symm)
        · by_cases heq_es : dartIncl G V₂ d = e.symm
          · exact hnot_es (heq_es ▸ h.symm)
          · have hx : (ι₂ d).1 = Sum.inl (dartIncl G V₂ d) := by
              rw [hι₂_val]; simp only [heq_e, heq_es, ↓reduceIte]
            rcases houter_φ₃ (dartIncl G V₂ d) h with h1 | h2
            · obtain ⟨k, hk⟩ := h1
              exact (ι₂ d).2 (hx ▸ (hP₁_inv _ (zpow_mem hφ₃_mem k) _).mp (by rwa [hk]))
            · exact hnot_sc 0 (hx ▸ h2)
      refine ⟨hnot_out, fun n ↦ ?_⟩
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ← ih, ← hπ_ι₂, ← hπ_ι₂, hface₂]
        set x := (ι₂ ((M₂.facePerm ^ n) d)).1
        have hx_P₂ : P₂ x := (ι₂ ((M₂.facePerm ^ n) d)).2
        have hx_not : ¬ φ₃.SameCycle x (Sum.inr false) := hnot_sc n
        have hx_ne_f : x ≠ Sum.inr false := fun h ↦ hx_not (h ▸ SameCycle.refl _ _)
        have hτ_x : Equiv.swap (Sum.inl e.symm) (Sum.inr true) x = Sum.inl (π x) := by
          rcases x with dx | bx
          · have hdx : dx ≠ e.symm := fun h ↦ hx_P₂ (h ▸ hP₁_es)
            exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hdx (Sum.inl.inj h)) Sum.inl_ne_inr
          · cases bx
            · exact (hx_ne_f rfl).elim
            · exact Equiv.swap_apply_right _ _
        have hφ₃_def : φ₃ = Equiv.swap (Sum.inl b_w) (Sum.inl e.symm) *
            Equiv.swap (Sum.inl b_u) (Sum.inr false) *
            (splitRho1 M e * addEdgeSumSymm G) := by
          change splitRho3 M b_u b_w e * addEdgeSumSymm G = _
          rw [splitRho3_def, splitRho2_def, mul_assoc, mul_assoc, mul_assoc]
        have hφ₁_x : (splitRho1 M e * addEdgeSumSymm G) x =
            if M.facePerm (π x) = e.symm then Sum.inr true else Sum.inl (M.facePerm (π x)) := by
          rw [splitRho1_mul_symm]; simp only [Perm.mul_apply, hτ_x]
          simp only [Equiv.Perm.sumCongr_apply, Sum.map_inl]
          by_cases hm : M.facePerm (π x) = e.symm
          · simp only [hm, ↓reduceIte, Equiv.swap_apply_left]
            exact Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
          · simp only [hm, ↓reduceIte]
            rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ hm (Sum.inl.inj h)) Sum.inl_ne_inr,
              Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr (fun h ↦ hm (Sum.inl.inj h))]
        by_cases hm : M.facePerm (π x) = e.symm
        · rw [hφ₃_def, Perm.mul_apply, Perm.mul_apply, hφ₁_x]
          simp only [hm, ↓reduceIte]
          rw [Equiv.swap_apply_of_ne_of_ne (x := Sum.inr true) (by simp) (by simp),
            Equiv.swap_apply_of_ne_of_ne (x := Sum.inr true) (by simp) (by simp)]
        · have hne_bu : M.facePerm (π x) ≠ b_u := fun hbu ↦ by
            have hval : φ₃ x = Sum.inr false := by
              rw [hφ₃_def, Perm.mul_apply, Perm.mul_apply, hφ₁_x]
              simp only [hm, ↓reduceIte]
              rw [hbu, Equiv.swap_apply_left]
              exact Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
            exact hx_not ⟨1, by rw [zpow_one]; exact hval⟩
          have hne_bw : M.facePerm (π x) ≠ b_w := fun hbw ↦ by
            have hval : φ₃ x = Sum.inl e.symm := by
              rw [hφ₃_def, Perm.mul_apply, Perm.mul_apply, hφ₁_x]
              simp only [hm, ↓reduceIte]
              rw [hbw, Equiv.swap_apply_of_ne_of_ne
                  (fun h ↦ hbu_ne_bw (Sum.inl.inj h).symm) Sum.inl_ne_inr,
                Equiv.swap_apply_left]
            exact (hP₂_φ₃ x).mpr hx_P₂ (hval ▸ hP₁_es)
          rw [hφ₃_def, Perm.mul_apply, Perm.mul_apply, hφ₁_x]
          simp only [hm, ↓reduceIte]
          rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ hne_bu (Sum.inl.inj h)) Sum.inl_ne_inr,
            Equiv.swap_apply_of_ne_of_ne (fun h ↦ hne_bw (Sum.inl.inj h))
              (fun h ↦ hm (Sum.inl.inj h))]
  }⟩

end ChordSplitMain
end SimpleGraph
