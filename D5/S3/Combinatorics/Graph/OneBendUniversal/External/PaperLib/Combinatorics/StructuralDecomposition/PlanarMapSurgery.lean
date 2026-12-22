/- GID: D5/S3/Combinatorics/Graph/OneBendUniversal/External/PaperLib/Combinatorics/StructuralDecomposition/PlanarMapSurgery
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/OneBendUniversal/External/PaperLib/Combinatorics/StructuralDecomposition/PlanarMapSurgery
   mirror-E: none(waiver:external-source-adaptation)
   anchors: []
   utility: none
   digest: Planar-map and permutation machinery for canonical graph layouts. -/

/- Adapted source: https://raw.githubusercontent.com/google-deepmind/formal-papers/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Combinatorics/StructuralDecomposition/PlanarMapSurgery.lean.
License: docs/reports/licenses/OneBendPaperLib-LICENSE.txt; upstream copyright and attribution retained.
Changes: selected proof declarations and their source imports, aligned Lean and Mathlib APIs
with the pinned versions, split independent sections and changed D5 import paths.
Retire transplanted declarations when the actual pinned Mathlib supplies equivalent results
and replace their consumers by direct applications of that source. No independent
mathematical novelty or escape credit is claimed for the borrowed proof.
-/

module

public import D5.S3.Combinatorics.Graph.OneBendUniversal.External.PaperLib.Combinatorics.StructuralDecomposition.ThomassenPlanarMap

import D5.S3.Combinatorics.Graph.OneBendUniversal.External.TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Combinatorial Planar Map Surgery: Chords and Leaves

Constructs elementary face-preserving surgeries on combinatorial planar maps
(`SimpleGraph.PlanarMap`) needed for both the combinatorial Wagner planarity theorem and
Thomassen's list-coloring induction:

1. **Adding a chord across a face (`SimpleGraph.PlanarMap.addChord`)**: given two darts `d₁, d₂` on
   the same face with distinct non-adjacent tails `u, w`, inserts edge `s(u, w)` into `G`, splits
   that face into two smaller faces along the forward arcs, and preserves every other face
   identically.
2. **Attaching a leaf inside a face (`SimpleGraph.PlanarMap.addLeaf`)**: attaches a degree-`1`
   vertex `none` to `d₁.fst` inside the face of `d₁`, inserting a corner at `none` into that face
   and preserving every other face identically.
-/

@[expose] public section

open Equiv Equiv.Perm

namespace SimpleGraph

/-! ### 1. Adding a Chord Across a Face -/

section AddChord

variable {V : Type*}

/-- The graph obtained from `G` by adjoining the edge `s(u, w)`. -/
def addEdgeGraph (G : SimpleGraph V) (u w : V) : SimpleGraph V :=
  G ⊔ SimpleGraph.fromEdgeSet {s(u, w)}

theorem addEdgeGraph_adj (G : SimpleGraph V) (u w a b : V) :
    (addEdgeGraph G u w).Adj a b ↔
      G.Adj a b ∨ (a ≠ b ∧ ((a = u ∧ b = w) ∨ (a = w ∧ b = u))) := by
  simp only [addEdgeGraph, sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff]
  tauto

theorem le_addEdgeGraph (G : SimpleGraph V) (u w : V) : G ≤ addEdgeGraph G u w :=
  le_sup_left

theorem addEdgeGraph_adj_of_ne (G : SimpleGraph V) {u w : V} (hne : u ≠ w) :
    (addEdgeGraph G u w).Adj u w :=
  (addEdgeGraph_adj G u w u w).mpr (Or.inr ⟨hne, Or.inl ⟨rfl, rfl⟩⟩)

/-- Canonical bijection `G.Dart ⊕ Bool ≃ (addEdgeGraph G u w).Dart` when `u ≠ w` and `¬ G.Adj u w`.
`Sum.inr false` represents the dart `(u → w)` and `Sum.inr true` represents `(w → u)`. -/
noncomputable def dartEquivAddEdge (G : SimpleGraph V) {u w : V}
    (hne : u ≠ w) (hnadj : ¬ G.Adj u w) :
    G.Dart ⊕ Bool ≃ (addEdgeGraph G u w).Dart := by
  classical
  exact
    { toFun := Sum.elim
        (fun d ↦ ⟨d.toProd, le_addEdgeGraph G u w d.adj⟩)
        (fun b ↦ if b then ⟨(w, u), (addEdgeGraph_adj_of_ne G hne).symm⟩
                 else ⟨(u, w), addEdgeGraph_adj_of_ne G hne⟩)
      invFun := fun d ↦
        if h : G.Adj d.fst d.snd then Sum.inl ⟨d.toProd, h⟩
        else if d.fst = u then Sum.inr false else Sum.inr true
      left_inv := by
        rintro (d | b)
        · simp [d.adj]
        · cases b
          · simp [hnadj]
          · have hba : ¬ G.Adj w u := fun h ↦ hnadj h.symm
            simp [hba, Ne.symm hne]
      right_inv := by
        intro d
        by_cases h : G.Adj d.fst d.snd
        · simp only [h, ↓reduceDIte, Sum.elim_inl]
        · have hd := (addEdgeGraph_adj G u w d.fst d.snd).mp d.adj
          rcases hd with hG | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
          · exact (h hG).elim
          · simp only [h, ↓reduceDIte]
            simp only [h1, ↓reduceIte, Sum.elim_inr, Bool.false_eq_true]
            apply Dart.ext; exact Prod.ext h1.symm h2.symm
          · have hne' : d.fst ≠ u := fun heq ↦ hne (h1.symm.trans heq).symm
            simp only [h, ↓reduceDIte]
            simp only [hne', ↓reduceIte, Sum.elim_inr]
            apply Dart.ext; exact Prod.ext h1.symm h2.symm }

@[simp]
theorem dartEquivAddEdge_inl (G : SimpleGraph V) {u w : V} (hne : u ≠ w) (hnadj : ¬ G.Adj u w)
    (d : G.Dart) :
    dartEquivAddEdge G hne hnadj (Sum.inl d) = ⟨d.toProd, le_addEdgeGraph G u w d.adj⟩ := rfl

@[simp]
theorem dartEquivAddEdge_false (G : SimpleGraph V) {u w : V} (hne : u ≠ w) (hnadj : ¬ G.Adj u w) :
    dartEquivAddEdge G hne hnadj (Sum.inr false) = ⟨(u, w), addEdgeGraph_adj_of_ne G hne⟩ := rfl

@[simp]
theorem dartEquivAddEdge_true (G : SimpleGraph V) {u w : V} (hne : u ≠ w) (hnadj : ¬ G.Adj u w) :
    dartEquivAddEdge G hne hnadj (Sum.inr true) =
      ⟨(w, u), (addEdgeGraph_adj_of_ne G hne).symm⟩ := rfl

/-- Rotation permutation on `G.Dart ⊕ Bool` obtained by inserting a new edge between `d₁.fst`
and `d₂.fst` immediately before `d₁` and `d₂` in their vertex rotations. -/
def addChordSumRot {G : SimpleGraph V} [DecidableEq G.Dart] (M : PlanarMap G) (d₁ d₂ : G.Dart) :
    Perm (G.Dart ⊕ Bool) :=
  Equiv.swap (Sum.inr false) (Sum.inl d₁) *
    Equiv.swap (Sum.inr true) (Sum.inl d₂) * (M.rot.sumCongr 1)

/-- Edge-reversal involution on `G.Dart ⊕ Bool` pairing `Sum.inr false` and `Sum.inr true`. -/
def addEdgeSumSymm (G : SimpleGraph V) [DecidableEq G.Dart] : Perm (G.Dart ⊕ Bool) :=
  Equiv.swap (Sum.inr false) (Sum.inr true) * (G.dartSymmPerm.sumCongr 1)

theorem addEdgeSumSymm_def (G : SimpleGraph V) [DecidableEq G.Dart] :
    addEdgeSumSymm G = Equiv.swap (Sum.inr false) (Sum.inr true) * (G.dartSymmPerm.sumCongr 1) :=
  rfl

theorem addEdgeSumSymm_permCongr {G : SimpleGraph V} [DecidableEq G.Dart] {u w : V}
    (hne : u ≠ w) (hnadj : ¬ G.Adj u w) :
    (dartEquivAddEdge G hne hnadj).permCongr (addEdgeSumSymm G) =
      (addEdgeGraph G u w).dartSymmPerm := by
  apply Equiv.ext; intro d
  obtain ⟨x, rfl⟩ := (dartEquivAddEdge G hne hnadj).surjective d
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rcases x with a | b
  · have h1 : Sum.inl a.symm ≠ (Sum.inr false : G.Dart ⊕ Bool) := Sum.inl_ne_inr
    have h2 : Sum.inl a.symm ≠ (Sum.inr true : G.Dart ⊕ Bool) := Sum.inl_ne_inr
    change dartEquivAddEdge G hne hnadj
      (Equiv.swap (Sum.inr false) (Sum.inr true) (Sum.inl a.symm)) = _
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    apply Dart.ext; rfl
  · cases b
    · change dartEquivAddEdge G hne hnadj
        (Equiv.swap (Sum.inr false) (Sum.inr true) (Sum.inr false)) = _
      rw [Equiv.swap_apply_left]; apply Dart.ext; rfl
    · change dartEquivAddEdge G hne hnadj
        (Equiv.swap (Sum.inr false) (Sum.inr true) (Sum.inr true)) = _
      rw [Equiv.swap_apply_right]; apply Dart.ext; rfl

theorem addChordSumRot_mul_addEdgeSumSymm {G : SimpleGraph V} [DecidableEq G.Dart]
    (M : PlanarMap G) (d₁ d₂ : G.Dart) :
    addChordSumRot M d₁ d₂ * addEdgeSumSymm G =
      Equiv.swap (Sum.inr false) (Sum.inl d₁) *
        Equiv.swap (Sum.inr true) (Sum.inl d₂) *
          Equiv.swap (Sum.inr false) (Sum.inr true) * (M.facePerm.sumCongr 1) := by
  have hcomm : (M.rot.sumCongr (1 : Perm Bool)) * Equiv.swap (Sum.inr false) (Sum.inr true) =
      Equiv.swap (Sum.inr false) (Sum.inr true) * (M.rot.sumCongr 1) := by
    apply Equiv.ext; rintro (a | b)
    · simp [Equiv.swap_apply_of_ne_of_ne]
    · cases b <;> simp
  have hprod : (M.rot.sumCongr (1 : Perm Bool)) * (G.dartSymmPerm.sumCongr 1) =
      M.facePerm.sumCongr 1 := by
    apply Equiv.ext; rintro (a | b) <;> rfl
  calc
    addChordSumRot M d₁ d₂ * addEdgeSumSymm G
        = Equiv.swap (Sum.inr false) (Sum.inl d₁) * Equiv.swap (Sum.inr true) (Sum.inl d₂) *
            ((M.rot.sumCongr 1) * Equiv.swap (Sum.inr false) (Sum.inr true)) *
              (G.dartSymmPerm.sumCongr 1) := by
          simp only [addChordSumRot, addEdgeSumSymm, mul_assoc]
    _ = Equiv.swap (Sum.inr false) (Sum.inl d₁) * Equiv.swap (Sum.inr true) (Sum.inl d₂) *
          Equiv.swap (Sum.inr false) (Sum.inr true) *
            ((M.rot.sumCongr 1) * (G.dartSymmPerm.sumCongr 1)) := by
          rw [hcomm]; simp only [mul_assoc]
    _ = _ := by rw [hprod]

theorem addChordSumFace_inl_of_ne {G : SimpleGraph V} [DecidableEq G.Dart] (M : PlanarMap G)
    {d₁ d₂ d : G.Dart} (h1 : M.facePerm d ≠ d₁) (h2 : M.facePerm d ≠ d₂) :
    (addChordSumRot M d₁ d₂ * addEdgeSumSymm G) (Sum.inl d) = Sum.inl (M.facePerm d) := by
  rw [addChordSumRot_mul_addEdgeSumSymm]
  simp only [Perm.mul_apply, Equiv.Perm.sumCongr_apply, Sum.map_inl]
  rw [Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr Sum.inl_ne_inr,
    Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr (fun h ↦ h2 (Sum.inl.inj h)),
    Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr (fun h ↦ h1 (Sum.inl.inj h))]

theorem addChord_rot_fst {G : SimpleGraph V} [DecidableEq G.Dart] (M : PlanarMap G) {d₁ d₂ : G.Dart}
    (hne : d₁.fst ≠ d₂.fst) (hnadj : ¬ G.Adj d₁.fst d₂.fst)
    (d : (addEdgeGraph G d₁.fst d₂.fst).Dart) :
    ((dartEquivAddEdge G hne hnadj).permCongr (addChordSumRot M d₁ d₂) d).fst = d.fst := by
  obtain ⟨x, rfl⟩ := (dartEquivAddEdge G hne hnadj).surjective d
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  have hdne : d₁ ≠ d₂ := fun h ↦ hne (congrArg (fun x : G.Dart ↦ x.fst) h)
  rcases x with a | b
  · change (dartEquivAddEdge G hne hnadj
      (Equiv.swap (Sum.inr false) (Sum.inl d₁)
        (Equiv.swap (Sum.inr true) (Sum.inl d₂) (Sum.inl (M.rot a))))).fst = a.fst
    by_cases h2 : M.rot a = d₂
    · rw [h2, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
      simp only [dartEquivAddEdge_true]
      exact (M.rot_fst a ▸ congrArg (fun x : G.Dart ↦ x.fst) h2).symm
    · rw [Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr (fun h ↦ h2 (Sum.inl.inj h))]
      by_cases h1 : M.rot a = d₁
      · rw [h1, Equiv.swap_apply_right]
        simp only [dartEquivAddEdge_false]
        exact (M.rot_fst a ▸ congrArg (fun x : G.Dart ↦ x.fst) h1).symm
      · rw [Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr (fun h ↦ h1 (Sum.inl.inj h))]
        exact M.rot_fst a
  · cases b
    · change (dartEquivAddEdge G hne hnadj
        (Equiv.swap (Sum.inr false) (Sum.inl d₁)
          (Equiv.swap (Sum.inr true) (Sum.inl d₂) (Sum.inr false)))).fst = d₁.fst
      rw [Equiv.swap_apply_of_ne_of_ne (a := Sum.inr true) (by simp) (by simp),
        Equiv.swap_apply_left]; rfl
    · change (dartEquivAddEdge G hne hnadj
        (Equiv.swap (Sum.inr false) (Sum.inl d₁)
          (Equiv.swap (Sum.inr true) (Sum.inl d₂) (Sum.inr true)))).fst = d₂.fst
      rw [Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne (by simp) (fun h ↦ hdne.symm (Sum.inl.inj h))]; rfl

theorem addChord_sameCycle_of_fst_eq [Finite V] {G : SimpleGraph V} [DecidableEq G.Dart]
    (M : PlanarMap G) {d₁ d₂ : G.Dart} (hne : d₁.fst ≠ d₂.fst) (hnadj : ¬ G.Adj d₁.fst d₂.fst)
    (a b : (addEdgeGraph G d₁.fst d₂.fst).Dart) (hfst : a.fst = b.fst) :
    ((dartEquivAddEdge G hne hnadj).permCongr (addChordSumRot M d₁ d₂)).SameCycle a b := by
  let _ : Finite G.Dart := M.finite_dart
  set e := dartEquivAddEdge G hne hnadj
  set σ₀ : Perm (G.Dart ⊕ Bool) := M.rot.sumCongr 1
  set σ₁ : Perm (G.Dart ⊕ Bool) := Equiv.swap (Sum.inr true) (Sum.inl d₂) * σ₀
  set ρ' : Perm (G.Dart ⊕ Bool) := Equiv.swap (Sum.inr false) (Sum.inl d₁) * σ₁
  have hσ₁_sc : σ₁.SameCycle (Sum.inr true) (Sum.inl d₂) :=
    TauCeti.sameCycle_swap_mul_of_mem_periodicPts_of_not_sameCycle
      (σ₀.injective.mem_periodicPts _)
      (fun h ↦ not_sameCycle_sumCongr_inl_inr M.rot 1 d₂ true h.symm)
  have hσ₁_not : ¬ σ₁.SameCycle (Sum.inr false) (Sum.inl d₁) := by
    intro h
    rcases h.sameCycle_or_of_swap_mul with h0 | ⟨hf, _⟩
    · exact not_sameCycle_sumCongr_inl_inr M.rot 1 d₁ false h0.symm
    · rcases hf with hft | hfd
      · have h' := sameCycle_sumCongr_inr.mp hft
        obtain ⟨k, hk⟩ := h'; simp at hk
      · exact not_sameCycle_sumCongr_inl_inr M.rot 1 d₂ false hfd.symm
  have hρ'_sc1 : ρ'.SameCycle (Sum.inr false) (Sum.inl d₁) :=
    TauCeti.sameCycle_swap_mul_of_mem_periodicPts_of_not_sameCycle
      (σ₁.injective.mem_periodicPts _) hσ₁_not
  have hρ'_of_σ₀ : ∀ x y, σ₀.SameCycle x y → ρ'.SameCycle x y := fun x y hxy ↦
    hρ'_sc1.swap_mul_of_sameCycle (hσ₁_sc.swap_mul_of_sameCycle hxy)
  have hρ'_sc2 : ρ'.SameCycle (Sum.inr true) (Sum.inl d₂) :=
    hρ'_sc1.swap_mul_of_sameCycle hσ₁_sc
  have hto : ∀ x : G.Dart ⊕ Bool, ∃ d : G.Dart, d.fst = (e x).fst ∧ ρ'.SameCycle x (Sum.inl d) := by
    rintro (d | b)
    · exact ⟨d, rfl, SameCycle.refl ρ' _⟩
    · cases b
      · exact ⟨d₁, rfl, hρ'_sc1⟩
      · exact ⟨d₂, rfl, hρ'_sc2⟩
  obtain ⟨x, rfl⟩ := e.surjective a
  obtain ⟨y, rfl⟩ := e.surjective b
  obtain ⟨da, hda, hxa⟩ := hto x
  obtain ⟨db, hdb, hyb⟩ := hto y
  have hsc_sum : ρ'.SameCycle x y :=
    hxa.trans ((hρ'_of_σ₀ _ _ (sameCycle_sumCongr_inl.mpr
      (M.sameCycle_of_fst_eq da db (hda.trans (hfst.trans hdb.symm))))).trans hyb.symm)
  obtain ⟨k, hk⟩ := hsc_sum
  refine ⟨k, ?_⟩
  have hz : (e.permCongr ρ') ^ k = e.permCongr (ρ' ^ k) :=
    (map_zpow e.permCongrHom ρ' k).symm
  rw [show addChordSumRot M d₁ d₂ = ρ' by simp [addChordSumRot, ρ', σ₁, σ₀, mul_assoc],
    hz, Equiv.permCongr_apply, Equiv.symm_apply_apply, hk]

theorem addChord_euler_eq_two [Finite V] {G : SimpleGraph V} [DecidableEq G.Dart]
    (M : PlanarMap G) {d₁ d₂ : G.Dart} (hface : M.SameFace d₁ d₂)
    (hne : d₁.fst ≠ d₂.fst) (hnadj : ¬ G.Adj d₁.fst d₂.fst) :
    let H := addEdgeGraph G d₁.fst d₂.fst
    let ρ := (dartEquivAddEdge G hne hnadj).permCongr (addChordSumRot M d₁ d₂)
    (TauCeti.orbitCount ρ : ℤ) + TauCeti.orbitCount H.dartSymmPerm +
      TauCeti.orbitCount (H.dartSymmPerm * ρ) = (Nat.card H.Dart : ℤ) + 2 := by
  let _ : Finite G.Dart := M.finite_dart
  have hbool : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_bool]
  intro H ρ
  set e := dartEquivAddEdge G hne hnadj
  have hsymm := addEdgeSumSymm_permCongr (G := G) hne hnadj
  rw [← hsymm, ← Equiv.permCongr_mul, Equiv.orbitCount_permCongr, Equiv.orbitCount_permCongr,
    Equiv.orbitCount_permCongr, ← Nat.card_congr e, Nat.card_sum, hbool]
  set σ₀ : Perm (G.Dart ⊕ Bool) := M.rot.sumCongr 1
  set σ₁ : Perm (G.Dart ⊕ Bool) := Equiv.swap (Sum.inr true) (Sum.inl d₂) * σ₀
  have hσ₀ : TauCeti.orbitCount σ₀ = TauCeti.orbitCount M.rot + 2 := by
    rw [orbitCount_sumCongr, TauCeti.orbitCount_one, hbool]
  have hσ₁_not : ¬ σ₀.SameCycle (Sum.inr true) (Sum.inl d₂) :=
    fun h ↦ not_sameCycle_sumCongr_inl_inr M.rot 1 d₂ true h.symm
  have hσ₁ : TauCeti.orbitCount σ₁ + 1 = TauCeti.orbitCount σ₀ :=
    TauCeti.orbitCount_swap_mul_add_one_of_not_sameCycle hσ₁_not
  have hσ₂_not : ¬ σ₁.SameCycle (Sum.inr false) (Sum.inl d₁) := by
    intro h
    rcases h.sameCycle_or_of_swap_mul with h0 | ⟨hf, _⟩
    · exact not_sameCycle_sumCongr_inl_inr M.rot 1 d₁ false h0.symm
    · rcases hf with hft | hfd
      · obtain ⟨k, hk⟩ := sameCycle_sumCongr_inr.mp hft; simp at hk
      · exact not_sameCycle_sumCongr_inl_inr M.rot 1 d₂ false hfd.symm
  have hρ_orb : TauCeti.orbitCount (addChordSumRot M d₁ d₂) + 1 = TauCeti.orbitCount σ₁ := by
    rw [show addChordSumRot M d₁ d₂ = Equiv.swap (Sum.inr false) (Sum.inl d₁) * σ₁ by
      simp [addChordSumRot, σ₁, σ₀, mul_assoc]]
    exact TauCeti.orbitCount_swap_mul_add_one_of_not_sameCycle hσ₂_not
  have hα_not : ¬ (G.dartSymmPerm.sumCongr (1 : Perm Bool)).SameCycle
      (Sum.inr false) (Sum.inr true) := by
    intro h; obtain ⟨k, hk⟩ := sameCycle_sumCongr_inr.mp h; simp at hk
  have hα_orb : TauCeti.orbitCount (addEdgeSumSymm G) + 1 =
      TauCeti.orbitCount G.dartSymmPerm + 2 := by
    have h := TauCeti.orbitCount_swap_mul_add_one_of_not_sameCycle hα_not
    rw [orbitCount_sumCongr, TauCeti.orbitCount_one, hbool] at h
    exact h
  rw [TauCeti.orbitCount_mul_comm, addChordSumRot_mul_addEdgeSumSymm]
  set ψ₀ : Perm (G.Dart ⊕ Bool) := M.facePerm.sumCongr 1
  set ψ₁ : Perm (G.Dart ⊕ Bool) := Equiv.swap (Sum.inr false) (Sum.inr true) * ψ₀
  set ψ₂ : Perm (G.Dart ⊕ Bool) := Equiv.swap (Sum.inr true) (Sum.inl d₂) * ψ₁
  have hψ₀ : TauCeti.orbitCount ψ₀ = TauCeti.orbitCount M.facePerm + 2 := by
    rw [orbitCount_sumCongr, TauCeti.orbitCount_one, hbool]
  have hψ₁_not : ¬ ψ₀.SameCycle (Sum.inr false) (Sum.inr true) := by
    intro h; obtain ⟨k, hk⟩ := sameCycle_sumCongr_inr.mp h; simp at hk
  have hψ₁ : TauCeti.orbitCount ψ₁ + 1 = TauCeti.orbitCount ψ₀ :=
    TauCeti.orbitCount_swap_mul_add_one_of_not_sameCycle hψ₁_not
  have hψ₁_sc : ψ₁.SameCycle (Sum.inr false) (Sum.inr true) :=
    TauCeti.sameCycle_swap_mul_of_mem_periodicPts_of_not_sameCycle
      (ψ₀.injective.mem_periodicPts _) hψ₁_not
  have hψ₂_not : ¬ ψ₁.SameCycle (Sum.inr true) (Sum.inl d₂) := by
    intro h
    rcases h.sameCycle_or_of_swap_mul with h0 | ⟨_, h2⟩
    · exact not_sameCycle_sumCongr_inl_inr M.facePerm 1 d₂ true h0.symm
    · rcases h2 with h2f | h2t
      · exact not_sameCycle_sumCongr_inl_inr M.facePerm 1 d₂ false h2f
      · exact not_sameCycle_sumCongr_inl_inr M.facePerm 1 d₂ true h2t
  have hψ₂ : TauCeti.orbitCount ψ₂ + 1 = TauCeti.orbitCount ψ₁ :=
    TauCeti.orbitCount_swap_mul_add_one_of_not_sameCycle hψ₂_not
  have hψ₂_sc : ψ₂.SameCycle (Sum.inr true) (Sum.inl d₂) :=
    TauCeti.sameCycle_swap_mul_of_mem_periodicPts_of_not_sameCycle
      (ψ₁.injective.mem_periodicPts _) hψ₂_not
  have hψ₂_sc12 : ψ₂.SameCycle (Sum.inr false) (Sum.inl d₁) := by
    have hft : ψ₂.SameCycle (Sum.inr false) (Sum.inr true) :=
      hψ₂_sc.swap_mul_of_sameCycle hψ₁_sc
    have hd21 : ψ₂.SameCycle (Sum.inl d₂) (Sum.inl d₁) :=
      hψ₂_sc.swap_mul_of_sameCycle
        (hψ₁_sc.swap_mul_of_sameCycle (sameCycle_sumCongr_inl.mpr hface.symm))
    exact hft.trans (hψ₂_sc.trans hd21)
  have hφ_orb : TauCeti.orbitCount
      (Equiv.swap (Sum.inr false) (Sum.inl d₁) *
        Equiv.swap (Sum.inr true) (Sum.inl d₂) *
          Equiv.swap (Sum.inr false) (Sum.inr true) * ψ₀) = TauCeti.orbitCount ψ₂ + 1 := by
    rw [show Equiv.swap (Sum.inr false) (Sum.inl d₁) * Equiv.swap (Sum.inr true) (Sum.inl d₂) *
          Equiv.swap (Sum.inr false) (Sum.inr true) * ψ₀ =
          Equiv.swap (Sum.inr false) (Sum.inl d₁) * ψ₂ by simp [ψ₂, ψ₁, mul_assoc]]
    exact TauCeti.orbitCount_swap_mul_of_sameCycle Sum.inr_ne_inl hψ₂_sc12
  have h2 := M.euler_eq_two
  rw [TauCeti.orbitCount_mul_comm G.dartSymmPerm M.rot] at h2
  change (TauCeti.orbitCount M.rot : ℤ) + TauCeti.orbitCount G.dartSymmPerm +
    TauCeti.orbitCount M.facePerm = (Nat.card G.Dart : ℤ) + 2 at h2
  omega

/-- Adding a chord between the tails of two same-face darts `d₁, d₂` (`d₁.fst ≠ d₂.fst`,
`¬ G.Adj d₁.fst d₂.fst`) yields a combinatorial `PlanarMap` on `addEdgeGraph G d₁.fst d₂.fst`. -/
noncomputable def PlanarMap.addChord [Finite V] {G : SimpleGraph V} (M : PlanarMap G)
    {d₁ d₂ : G.Dart} (hface : M.SameFace d₁ d₂)
    (hne : d₁.fst ≠ d₂.fst) (hnadj : ¬ G.Adj d₁.fst d₂.fst) :
    PlanarMap (addEdgeGraph G d₁.fst d₂.fst) :=
  let _ := Classical.decEq G.Dart
  { rot := (dartEquivAddEdge G hne hnadj).permCongr (addChordSumRot M d₁ d₂)
    rot_fst := addChord_rot_fst M hne hnadj
    sameCycle_of_fst_eq := addChord_sameCycle_of_fst_eq M hne hnadj
    euler_eq_two := addChord_euler_eq_two M hface hne hnadj }

private theorem PlanarMap.addChord_facePerm_eq [Finite V] {G : SimpleGraph V} (M : PlanarMap G)
    {d₁ d₂ : G.Dart} (hface : M.SameFace d₁ d₂)
    (hne : d₁.fst ≠ d₂.fst) (hnadj : ¬ G.Adj d₁.fst d₂.fst) :
    let _ := Classical.decEq G.Dart
    (M.addChord hface hne hnadj).facePerm =
      (dartEquivAddEdge G hne hnadj).permCongr (addChordSumRot M d₁ d₂ * addEdgeSumSymm G) := by
  let _ := Classical.decEq G.Dart
  rw [PlanarMap.facePerm_def]
  dsimp only [PlanarMap.addChord]
  rw [← addEdgeSumSymm_permCongr (G := G) hne hnadj, ← Equiv.permCongr_mul]

/-- Every face of `M` disjoint from the face of `d₁, d₂` is preserved identically by `addChord`. -/
theorem PlanarMap.addChord_pow_facePerm_of_not_sameFace [Finite V] {G : SimpleGraph V}
    (M : PlanarMap G) {d₁ d₂ d : G.Dart} (hface : M.SameFace d₁ d₂)
    (hne : d₁.fst ≠ d₂.fst) (hnadj : ¬ G.Adj d₁.fst d₂.fst)
    (hnot : ¬ M.SameFace d d₁) (n : ℕ) :
    ((M.addChord hface hne hnadj).facePerm ^ n)
        (dartEquivAddEdge G hne hnadj (Sum.inl d)) =
      dartEquivAddEdge G hne hnadj (Sum.inl ((M.facePerm ^ n) d)) := by
  let _ := Classical.decEq G.Dart
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih, M.addChord_facePerm_eq,
      Equiv.permCongr_apply, Equiv.symm_apply_apply]
    have h1 : M.facePerm ((M.facePerm ^ n) d) ≠ d₁ := fun heq ↦
      hnot ⟨((n + 1 : ℕ) : ℤ), by rw [zpow_natCast, pow_succ', Perm.mul_apply]; exact heq⟩
    have h2 : M.facePerm ((M.facePerm ^ n) d) ≠ d₂ := fun heq ↦
      hnot (SameCycle.trans ⟨((n + 1 : ℕ) : ℤ), by
        rw [zpow_natCast, pow_succ', Perm.mul_apply]; exact heq⟩ hface.symm)
    rw [addChordSumFace_inl_of_ne M h1 h2]

theorem PlanarMap.addChord_sameFace_of_not_sameFace [Finite V] {G : SimpleGraph V}
    (M : PlanarMap G) {d₁ d₂ a b : G.Dart} (hface : M.SameFace d₁ d₂)
    (hne : d₁.fst ≠ d₂.fst) (hnadj : ¬ G.Adj d₁.fst d₂.fst) (hnot : ¬ M.SameFace a d₁) :
    (M.addChord hface hne hnadj).SameFace
        (dartEquivAddEdge G hne hnadj (Sum.inl a))
        (dartEquivAddEdge G hne hnadj (Sum.inl b)) ↔ M.SameFace a b := by
  let _ : Finite G.Dart := M.finite_dart
  let _ : Finite (addEdgeGraph G d₁.fst d₂.fst).Dart :=
    (M.addChord hface hne hnadj).finite_dart
  constructor
  · intro hsc; obtain ⟨n, hn⟩ := hsc.exists_nat_pow_eq
    rw [M.addChord_pow_facePerm_of_not_sameFace hface hne hnadj hnot n] at hn
    refine ⟨(n : ℤ), ?_⟩
    rw [zpow_natCast]
    exact Sum.inl.inj ((dartEquivAddEdge G hne hnadj).injective hn)
  · intro hsc; obtain ⟨n, hn⟩ := hsc.exists_nat_pow_eq
    refine ⟨(n : ℤ), ?_⟩
    rw [zpow_natCast, M.addChord_pow_facePerm_of_not_sameFace hface hne hnadj hnot n, hn]

end AddChord

/-! ### 2. Attaching a Leaf Vertex Inside a Face -/

section AddLeaf

variable {V : Type*}

end AddLeaf

end SimpleGraph
