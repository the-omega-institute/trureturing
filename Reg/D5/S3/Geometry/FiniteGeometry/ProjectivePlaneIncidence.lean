import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.FiniteGeometry.ProjectivePlaneIncidence
import Reg.Support.DependentFamily
import Mathlib.Algebra.Field.ZMod

/-! A dependent-family observation of connectivity on the point-line carrier. -/

namespace Reg.D5.S3.Geometry.FiniteGeometry.ProjectivePlaneIncidence

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.FiniteGeometry.ProjectivePlaneIncidence
open Configuration SimpleGraph
open scoped LinearAlgebra.Projectivization

set_option autoImplicit false

universe u v

noncomputable section

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private abbrev PlaneRay := ℙ (ZMod 2) (Fin 3 → ZMod 2)
private abbrev LiftedPoint := ULift.{u} PlaneRay
private abbrev LiftedLine := ULift.{v} PlaneRay

private instance liftedMembership : Membership LiftedPoint.{u} LiftedLine.{v} :=
  ⟨fun l p => p.down ∈ l.down⟩

set_option linter.checkUnivs false in
private instance liftedPlane : ProjectivePlane LiftedPoint.{u} LiftedLine.{v} where
  exists_point l := by
    obtain ⟨p, hp⟩ := Nondegenerate.exists_point (P := PlaneRay) l.down
    exact ⟨⟨p⟩, hp⟩
  exists_line p := by
    obtain ⟨l, hl⟩ := Nondegenerate.exists_line (L := PlaneRay) p.down
    exact ⟨⟨l⟩, hl⟩
  eq_or_eq := fun {p₁ p₂ l₁ l₂} h₁ h₂ h₃ h₄ =>
    (Nondegenerate.eq_or_eq (p₁ := p₁.down) (p₂ := p₂.down) (l₁ := l₁.down)
      (l₂ := l₂.down) h₁ h₂ h₃ h₄).imp ULift.ext ULift.ext
  mkPoint h := ⟨HasPoints.mkPoint (P := PlaneRay) (L := PlaneRay)
    (fun he => h (ULift.ext he))⟩
  mkPoint_ax h := HasPoints.mkPoint_ax (P := PlaneRay) (L := PlaneRay)
    (fun he => h (ULift.ext he))
  mkLine h := ⟨HasLines.mkLine (P := PlaneRay) (L := PlaneRay)
    (fun he => h (ULift.ext he))⟩
  mkLine_ax h := HasLines.mkLine_ax (P := PlaneRay) (L := PlaneRay)
    (fun he => h (ULift.ext he))
  exists_config := by
    obtain ⟨a, b, c, l, m, n, h⟩ := ProjectivePlane.exists_config (P := PlaneRay) (L := PlaneRay)
    exact ⟨⟨a⟩, ⟨b⟩, ⟨c⟩, ⟨l⟩, ⟨m⟩, ⟨n⟩, h⟩

set_option linter.checkUnivs false in
abbrev connectedSignature : Signature where
  Params := Σ P : Type u, Σ L : Type v, Membership P L
  State p := SimpleGraph (p.1 ⊕ p.2.1)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Bool
  Anchor := Empty
  finiteAnchor := inferInstance

set_option linter.checkUnivs false in
abbrev connectedArena : Arena where
  signature := connectedSignature.{u,v}
  Law R := ∀ {P : Type u} {L : Type v} [Membership P L] [ProjectivePlane P L],
    R.readout () ⟨P, L, inferInstance⟩ (incidenceGraph P L) = true

def connectedActual : Realization connectedSignature.{u,v} :=
  realize _ (fun _ _ G => @decide G.Connected (Classical.propDecidable _)) (fun e => nomatch e)

private def connectedFalse : Realization connectedSignature.{u,v} :=
  realize _ (fun _ _ _ => false) (fun e => nomatch e)

private theorem rejected : ¬ connectedArena.{u,v}.Law connectedFalse := by
  intro h
  exact Bool.false_ne_true (h (P := LiftedPoint.{u}) (L := LiftedLine.{v}))

private theorem dependence : ObservationalDependence connectedSignature.{u,v} connectedActual := by
  intro r
  refine ⟨⟨ULift.{u} Unit, ULift.{v} Unit, ⟨fun _ _ => False⟩⟩, ⊤, ⊥, ?_⟩
  let V := ULift.{u} Unit ⊕ ULift.{v} Unit
  change @decide (⊤ : SimpleGraph V).Connected (Classical.propDecidable _) ≠
    @decide (⊥ : SimpleGraph V).Connected (Classical.propDecidable _)
  have hn : ¬ (⊥ : SimpleGraph V).Connected := fun h =>
    Sum.inl_ne_inr (reachable_bot.mp (h.preconnected (Sum.inl ⟨()⟩) (Sum.inr ⟨()⟩)))
  simp [connected_top, hn]

def connectedEvidence :
    Registration connectedArena.{u,v} (type_of% @incidence_connected.{u,v}) where
  actual := connectedActual
  bridge := by simp [connectedActual, realize]
  variation := ⟨fun {P L} _ _ => @decide_eq_true _ (Classical.propDecidable _)
    (incidence_connected (P := P) (L := L)), connectedFalse, rejected⟩
  sensitivity :=
    ⟨fun i => ⟨connectedFalse, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩,
      fun e => nomatch e⟩
  dependence := dependence

def connectedRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@incidence_connected.{u,v}) (Realization connectedSignature.{u,v}) Unit Unit := {
  unitName :=
    `D5.S3.Geometry.FiniteGeometry.ProjectivePlaneIncidence.incidence_connected.__information_unit
  realizationName :=
    `Reg.D5.S3.Geometry.FiniteGeometry.ProjectivePlaneIncidence.connectedEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨connectedArena⟩
  objectArena := .source ⟨connectedArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source connectedArena ⟨connectedEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize connectedSignature (fun _ _ G => @decide G.Connected (Classical.propDecidable _)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.FiniteGeometry.ProjectivePlaneIncidence
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end

end Reg.D5.S3.Geometry.FiniteGeometry.ProjectivePlaneIncidence
