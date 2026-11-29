import D5.S3.Zeros.Repulsion.AffineEnvelope
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The diagonal affine energy is the dependent scalar readout. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

namespace Reg.D5.S3.Zeros.Repulsion.AffineEnvelope

open _root_.D5.S3.Zeros.Repulsion.AffineEnvelope
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

universe u

private abbrev Spaces := Σ E : Type u, Σ additive : NormedAddCommGroup E,
  @InnerProductSpace ℝ E _ additive.toSeminormedAddCommGroup
private abbrev Params := Σ p : Spaces.{u}, p.1

private abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature Params.{u} (fun p => p.1.1) (fun _ => ℝ)

private def actual : Realization signature.{u} :=
  realize signature (fun _ p b => by
    letI := p.1.2.1
    letI := p.1.2.2
    exact (12 + 1 / 1800 : ℝ) * (‖p.2‖ ^ 2 + ‖b‖ ^ 2 / 12))
    (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u b : E),
    ‖u - (1 / 2 : ℝ) • b‖ ^ 2 + ‖u + (1 / 2 : ℝ) • b‖ ^ 2 +
      2 * ‖b‖ * (∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖u + y • b‖) ≤
      R.readout () ⟨⟨E, inferInstance, inferInstance⟩, u⟩ b

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have hh := h (E := EuclideanSpace ℝ (ULift.{u} Unit)) 0 0
  norm_num [rejected, realize] at hh

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro role
  let E := EuclideanSpace ℝ (ULift.{u} Unit)
  let e : E := EuclideanSpace.single ⟨()⟩ 1
  refine ⟨⟨⟨E, inferInstance, inferInstance⟩, 0⟩, 0, e, ?_⟩
  norm_num [actual, realize, e]
  rw [norm_eq_zero]
  intro h
  have hp := congrArg (fun v : E => v ⟨()⟩) h
  norm_num [EuclideanSpace.single, PiLp.single_apply] at hp

def family : Registration arena.{u} (type_of% @affine_envelope_le.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@affine_envelope_le.{u}, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@affine_envelope_le.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Zeros.Repulsion.AffineEnvelope.affine_envelope_le.__information_unit
  realizationName := `Reg.D5.S3.Zeros.Repulsion.AffineEnvelope.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u} ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p b => by
    letI := p.1.2.1
    letI := p.1.2.2
    exact (12 + 1 / 1800 : ℝ) * (‖p.2‖ ^ 2 + ‖b‖ ^ 2 / 12))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Zeros.Repulsion.AffineEnvelope
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family
#print axioms audit

end Reg.D5.S3.Zeros.Repulsion.AffineEnvelope
