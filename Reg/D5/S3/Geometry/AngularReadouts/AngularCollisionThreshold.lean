import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.AngularReadouts.AngularCollisionThreshold
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
noncomputable section
universe u
namespace Reg.D5.S3.Geometry.AngularReadouts.AngularCollisionThreshold

open _root_.D5.S3.Geometry.AngularReadouts.AngularCollisionThreshold
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit Real Set

abbrev sig := SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization sig :=
  realize sig (fun _ _ s => angle s) (fun e => nomatch e)

def erased : Realization sig :=
  realize sig (fun _ _ _ => π) (fun e => nomatch e)

abbrev arena : Arena where
  signature := sig
  Law R := ∀ {ι : Type u} [Nonempty ι] (A B : ι → ℝ) (S : ℝ)
    (_hA : ∀ i, 0<A i) (_hS : IsLUB (range (fun i => B i/A i)) S),
    IsGLB (collisions A B) (R.readout () () S) ∧
    (∀ i E, E ∈ Icc 0 π →
      (reading (A i) (B i) E < cos E ↔ E < angle (B i/A i)) ∧
      (reading (A i) (B i) E = cos E ↔ E = angle (B i/A i))) ∧
    (∀ i, reading (A i) (B i) (angle S) = cos (angle S) ↔ B i/A i=S) ∧
    ((¬∃ i, B i/A i=S) → (∀ i, reading (A i) (B i) (angle S) < cos (angle S)) ∧
      ∀ ε>0, ∃ E ∈ collisions A B, angle S<E ∧ E<angle S+ε) ∧
    (0<S → angle S=arctan (1/S))

private theorem erased_fails : ¬ arena.{u}.Law erased := by
  intro h
  let I := ULift.{u} Unit
  have hs : IsLUB (range (fun _ : I => (0:ℝ)/1)) 0 := by simp
  have bad := (h (fun _ : I => (1:ℝ)) (fun _ => 0) 0 (by intro; norm_num) hs).1
  have mid : π/2 ∈ collisions (fun _ : I => (1:ℝ)) (fun _ => 0) := by
    refine ⟨⟨(pi_div_two_pos).le, by linarith [pi_pos]⟩,⟨()⟩,?_⟩
    simp [reading]
  have violated : π ≤ π / 2 := bad.1 mid
  linarith [pi_pos]

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨(),0,1,?_⟩
  change angle 0 ≠ angle 1
  intro eq
  have := arctan_injective (sub_right_inj.mp eq)
  norm_num at this

def evidence : Registration arena.{u} (type_of% (@collision_threshold.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@collision_threshold.{u}, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def angleRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@collision_threshold.{u}) (Realization sig) Unit Unit where
  unitName := `D5.S3.Geometry.AngularReadouts.AngularCollisionThreshold.collision_threshold.audit
  realizationName := `Reg.D5.S3.Geometry.AngularReadouts.AngularCollisionThreshold.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨evidence.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ s => angle s)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.AngularReadouts.AngularCollisionThreshold
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms angleRegistration

end Reg.D5.S3.Geometry.AngularReadouts.AngularCollisionThreshold
