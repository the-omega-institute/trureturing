import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analytic.Polynomial.DencilEndpointMinimum
import Mathlib.Tactic.Linarith
import Reg.Support.SingleDependentReadout

open _root_.D5.S3.Analytic.Polynomial.DencilEndpointMinimum
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (sensitivity)
open LeanInformationAudit Polynomial

noncomputable section

namespace Reg.D5.S3.Analytic.Polynomial.DencilEndpointMinimum

namespace CubicDifference

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℝ (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ α x => (Q α 3).eval x) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ α _ => (Q α 3).eval (-1) - 1) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ {α : ℝ}, 1 < α → ∀ x : ℝ,
    R.readout () α x - (Q α 3).eval (-1) =
      (12 * α * (α - 1) * (2 - α) / ((α + 1) * (α + 2)^2)) * (x + 1)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hbad := h (α := 2) (by norm_num) (-1)
  change (Q 2 3).eval (-1) - 1 - (Q 2 3).eval (-1) =
    (12 * 2 * (2 - 1) * (2 - 2) / ((2 + 1) * (2 + 2)^2)) * (-1 + 1) at hbad
  norm_num at hbad
  linarith

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(3 / 2 : ℝ), -1, 1, ?_⟩
  intro he
  change (Q (3 / 2) 3).eval (-1) = (Q (3 / 2) 3).eval 1 at he
  have h := cubic_difference (α := (3 / 2 : ℝ)) (by norm_num) 1
  norm_num at h
  linarith

def family : Registration arena (type_of% (@cubic_difference)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@cubic_difference, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@cubic_difference) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Analytic.Polynomial.DencilEndpointMinimum.CubicDifference.unit
  realizationName := `Reg.D5.S3.Analytic.Polynomial.DencilEndpointMinimum.CubicDifference.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ α x => (Q α 3).eval x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Polynomial.DencilEndpointMinimum
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CubicDifference

end Reg.D5.S3.Analytic.Polynomial.DencilEndpointMinimum
