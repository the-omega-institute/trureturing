import D5.S3.Combinatorics.Graph.MutualVisibility.Geodesics
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! The distance from the starting vertex is observed at the vertex on the walk. -/

namespace Reg.D5.S3.Combinatorics.Graph.MutualVisibility.Geodesics

open _root_.D5.S3.Combinatorics.Graph.MutualVisibility (shortest_member_dist)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit SimpleGraph

universe u

noncomputable section

private abbrev distanceSignature :=
  signature (Σ V : Type u, Σ _ : SimpleGraph V, V) (fun p => p.1) (fun _ => ℕ)

private def actual : Realization distanceSignature.{u} :=
  realize distanceSignature (fun _ p a => p.2.1.dist p.2.2 a) (fun e => nomatch e)

private def replaced : Realization distanceSignature.{u} :=
  realize distanceSignature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev law (R : Realization distanceSignature.{u}) : Prop :=
  ∀ {V : Type u} [DecidableEq V] {H : SimpleGraph V} {u v a : V} {p : H.Walk u v},
    p.length = H.dist u v → a ∈ p.support →
    R.readout () ⟨V, H, u⟩ a + H.dist a v = H.dist u v

private abbrev arena : Arena := ⟨distanceSignature, law⟩

private abbrev Test := ULift.{u} (Fin 2)

private theorem rejected : ¬ law replaced.{u} := by
  classical
  intro h
  let G : SimpleGraph Test.{u} := ⊥
  let x : Test.{u} := ⟨0⟩
  have hfalse := h (H := G) (p := (Walk.nil : G.Walk x x)) (a := x) (by simp) (by simp)
  change 1 + G.dist x x = G.dist x x at hfalse
  simpa using hfalse

private theorem dependence : ObservationalDependence distanceSignature.{u} actual := by
  intro i
  let G : SimpleGraph Test.{u} := ⊤
  let x : Test.{u} := ⟨0⟩
  let y : Test.{u} := ⟨1⟩
  have hxy : G.Adj x y := by
    change x ≠ y
    intro h
    have hdown := congrArg ULift.down h
    change (0 : Fin 2) = 1 at hdown
    exact (by decide : (0 : Fin 2) ≠ 1) hdown
  refine ⟨⟨Test, G, x⟩, x, y, ?_⟩
  change G.dist x x ≠ G.dist x y
  rw [G.dist_self, dist_eq_one_iff_adj.mpr hxy]
  decide

def family : Registration arena.{u} (type_of% (@shortest_member_dist.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@shortest_member_dist.{u}, replaced, rejected⟩
  sensitivity := sensitivity law actual replaced rejected
  dependence := dependence

def registration :
    Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
      (@shortest_member_dist.{u}) (Realization distanceSignature.{u}) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.MutualVisibility.shortest_member_dist.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.MutualVisibility.Geodesics.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize distanceSignature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.MutualVisibility.Geodesics
    definition := none
    coordinates := #[0, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.MutualVisibility.Geodesics
