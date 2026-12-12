import D5.S3.Geometry.Lorentz.QuaternionBoostFactor
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Tactic.NormNum

/-! Source registrations for the two factorizations of the ordered filter composition. -/

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.Lorentz.QuaternionBoostFactor
open LeanInformationAudit
open scoped Quaternion

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Geometry.Lorentz.QuaternionBoostFactor

noncomputable section

private abbrev Parameters := Σ _ : ℍ[ℝ], Σ _ : ℍ[ℝ], ℍ[ℝ]

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Parameters (fun _ => ℍ[ℝ]) (fun _ => ℍ[ℝ])

private def actual : Realization signature :=
  realize signature (fun _ p q => filter p.1 p.2.1 (filter p.1 p.2.2 q)) (fun e => nomatch e)

/-- Reverse the two filters throughout the same parameter and state family. -/
private def reversed : Realization signature :=
  realize signature (fun _ p q => filter p.1 p.2.2 (filter p.1 p.2.1 q)) (fun e => nomatch e)

private def polarLaw (R : Realization signature) : Prop :=
  ∀ (axis w₁ w₂ q : ℍ[ℝ]), axis * axis = -1 → 1 - w₁ * w₂ ≠ 0 →
    R.readout () ⟨axis, w₁, w₂⟩ q =
      (1 - w₁ * w₂) * filter axis ((1 - w₁ * w₂)⁻¹ * (w₁ + w₂)) q

private def outgoingLaw (R : Realization signature) : Prop :=
  ∀ (axis w₁ w₂ q : ℍ[ℝ]), axis * axis = -1 → 1 - w₁ * w₂ ≠ 0 →
    let c := 1 - w₁ * w₂
    R.readout () ⟨axis, w₁, w₂⟩ q = filter axis ((w₁ + w₂) * c⁻¹) (c * q)

private abbrev polarArena : Arena := ⟨signature, polarLaw⟩
private abbrev outgoingArena : Arena := ⟨signature, outgoingLaw⟩

private def k : ℍ[ℝ] := ⟨0, 0, 0, 1⟩
private def halfI : ℍ[ℝ] := ⟨0, 1/2, 0, 0⟩
private def halfJ : ℍ[ℝ] := ⟨0, 0, 1/2, 0⟩

private theorem axis_sq : k * k = -1 := by
  ext <;> norm_num [k]

private theorem coefficient_ne : 1 - halfI * halfJ ≠ 0 := by
  intro h
  have hRe := congrArg (fun x : ℍ[ℝ] => x.re) h
  norm_num [halfI, halfJ] at hRe

private theorem reversed_ne :
    filter k halfJ (filter k halfI 1) ≠ filter k halfI (filter k halfJ 1) := by
  intro h
  have hK := congrArg (fun x : ℍ[ℝ] => x.imK) h
  norm_num [filter, k, halfI, halfJ] at hK

private theorem polar_reversed_fails : ¬ polarArena.Law reversed := by
  intro law
  exact reversed_ne ((law k halfI halfJ 1 axis_sq coefficient_ne).trans
    (ordered_factors k halfI halfJ 1 axis_sq coefficient_ne).symm)

private theorem outgoing_reversed_fails : ¬ outgoingArena.Law reversed := by
  intro law
  exact reversed_ne ((law k halfI halfJ 1 axis_sq coefficient_ne).trans
    (ordered_outgoing_factor k halfI halfJ 1 axis_sq coefficient_ne).symm)

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨k, halfI, halfJ⟩, 0, 1, ?_⟩
  change filter k halfI (filter k halfJ 0) ≠ filter k halfI (filter k halfJ 1)
  intro h
  have hRe := congrArg (fun x : ℍ[ℝ] => x.re) h
  norm_num [filter, k, halfI, halfJ] at hRe

def polarSource : Registration polarArena (type_of% ordered_factors) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨ordered_factors, reversed, polar_reversed_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    polarLaw actual reversed polar_reversed_fails
  dependence := dependence

def outgoingSource : Registration outgoingArena (type_of% ordered_outgoing_factor) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨ordered_outgoing_factor, reversed, outgoing_reversed_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    outgoingLaw actual reversed outgoing_reversed_fails
  dependence := dependence

def polarRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    ordered_factors (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.Lorentz.QuaternionBoostFactor.ordered_factors.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Lorentz.QuaternionBoostFactor.polarSource
  realizationSource := none
  generated := false
  arena := .source ⟨polarArena⟩
  objectArena := .source ⟨polarArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source polarArena ⟨polarSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ p q => filter p.1 p.2.1 (filter p.1 p.2.2 q)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Lorentz.QuaternionBoostFactor
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def outgoingRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    ordered_outgoing_factor (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Geometry.Lorentz.QuaternionBoostFactor.ordered_outgoing_factor.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Lorentz.QuaternionBoostFactor.outgoingSource
  realizationSource := none
  generated := false
  arena := .source ⟨outgoingArena⟩
  objectArena := .source ⟨outgoingArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source outgoingArena ⟨outgoingSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ p q => filter p.1 p.2.1 (filter p.1 p.2.2 q)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Lorentz.QuaternionBoostFactor
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body",
        "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.Lorentz.QuaternionBoostFactor
