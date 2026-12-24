/- GID: D5/S3/Geometry/PlanarTriangulation/Descent/PartialOrderDescent
   generality: G
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Internal partial order descent lemmas for the planar triangulation proof. -/

import D5.S3.Geometry.PlanarTriangulation.Descent.FiniteDescent

namespace D5.S3.Geometry.PlanarTriangulation

/-- A finite flip component has a terminal mesh for any strict partial
    order that decreases along the selected moves. -/
theorem reaches_terminal_mesh {P : Set Point} (hP : P.Finite)
    (improves : Mesh P → Mesh P → Prop)
    (irrefl : ∀ X, ¬ improves X X)
    (trans : ∀ {X Y Z}, improves X Y → improves Y Z → improves X Z)
    (A : Mesh P) :
    ∃ B, Relation.ReflTransGen (fun X Y => Flip X Y ∧ improves Y X) A B ∧
      ∀ C, Flip B C → ¬ improves C B := by
  classical
  let _ := finite_meshes hP
  let _ := Fintype.ofFinite (Mesh P)
  let step (X Y : Mesh P) := Flip X Y ∧ improves Y X
  let R := (Finset.univ : Finset (Mesh P)).filter (Relation.ReflTransGen step A)
  have hn : R.Nonempty := ⟨A,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Relation.ReflTransGen.refl⟩⟩
  let predecessors (X : Mesh P) := R.filter fun Y => improves Y X
  obtain ⟨B,hB,hmin⟩ := R.exists_min_image (fun X => (predecessors X).card) hn
  have hAB := (Finset.mem_filter.mp hB).2
  refine ⟨B,hAB,?_⟩
  intro C hBC hCB
  have hCR := Finset.mem_filter.mpr ⟨Finset.mem_univ C,hAB.tail ⟨hBC, hCB⟩⟩
  apply (hmin C hCR).not_gt
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
  · intro X hX
    obtain ⟨hXR,hXC⟩ := Finset.mem_filter.mp hX
    exact Finset.mem_filter.mpr ⟨hXR,trans hXC hCB⟩
  · intro he
    have h : C ∈ predecessors B := Finset.mem_filter.mpr ⟨hCR,hCB⟩
    rw [← he] at h
    exact irrefl C (Finset.mem_filter.mp h).2

theorem flip_graph_connected_of_unique_minimum {P : Set Point} (hP : P.Finite)
    (improves : Mesh P → Mesh P → Prop)
    (irrefl : ∀ X, ¬ improves X X)
    (trans : ∀ {X Y Z}, improves X Y → improves Y Z → improves X Z)
    (unq : ∀ X Y, (∀ C, Flip X C → ¬ improves C X) →
      (∀ C, Flip Y C → ¬ improves C Y) → X = Y)
    (A B : Mesh P) : Relation.ReflTransGen Flip A B := by
  obtain ⟨X,hAX,hX⟩ := reaches_terminal_mesh hP improves irrefl trans A
  obtain ⟨Y,hBY,hY⟩ := reaches_terminal_mesh hP improves irrefl trans B
  have hAX' : Relation.ReflTransGen Flip A X :=
    Relation.ReflTransGen.mono (fun _ _ h => h.1) A X hAX
  have hBY' : Relation.ReflTransGen Flip B Y :=
    Relation.ReflTransGen.mono (fun _ _ h => h.1) B Y hBY
  have hYB : Relation.ReflTransGen Flip Y B :=
    Relation.ReflTransGen.mono (fun _ _ h => h.symm) Y B (Relation.ReflTransGen.swap Y B hBY')
  exact hAX'.trans ((unq X Y hX hY).symm ▸ hYB)

end D5.S3.Geometry.PlanarTriangulation
