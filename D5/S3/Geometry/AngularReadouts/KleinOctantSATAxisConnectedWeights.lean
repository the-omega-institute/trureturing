/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATAxisConnectedWeights
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATAxisConnectedWeights
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Use the solver to evaluate a connected covered table's weighted witness sum with six products of vertex weights, or zero when no colouring exists. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisConnectedSolver

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisConnectedWeights
open Equiv Finset KleinOctantSATSharedAxisFaces KleinOctantSATAxisTableWords KleinOctantSATAxisFacePropagation
open KleinOctantSATAxisConnectedSolver
set_option autoImplicit false

def evaluate {R : Type*} [CommSemiring R] (T : Table 3) (seed : Fin T.rows)
    (w : Fin T.vertices → Axis → R) : R :=
  match solveFrom T seed with
  | none => 0
  | some b => ∑ σ : Perm Axis, ∏ v,w v (σ (b[v]))

open scoped Classical in
theorem evaluate_eq {R : Type*} [CommSemiring R] (T : Table 3) (seed : Fin T.rows)
    (conn : ∀ t,Relation.ReflTransGen (Touch T.atIndex) seed t)
    (cover : ∀ v,∃ t i,T.atIndex t i=v) (w : Fin T.vertices → Axis → R) :
    evaluate T seed w = ∑ b : Solution T.atIndex, ∏ v,w v (b.val v) := by
  cases h : solveFrom T seed with
  | none =>
    have empty : IsEmpty (Solution T.atIndex) := ⟨fun a => by
      have yes := KleinOctantSATAxisConnectedSolver.complete T seed conn a.val a.property
      simp [h] at yes⟩
    simp [evaluate,h]
  | some b =>
    let sol : Solution T.atIndex := ⟨fun v => b[v],sound T seed b h⟩
    simp only [evaluate,h]
    convert (six_terms T.atIndex seed conn cover sol w).symm using 2
    ext; simp

end D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisConnectedWeights
