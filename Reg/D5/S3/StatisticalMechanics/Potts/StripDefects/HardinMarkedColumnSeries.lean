import D5.S3.StatisticalMechanics.Potts.StripDefects.HardinMarkedColumnSeries
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! The coefficient series as an observation of strip height. -/

namespace Reg.D5.S3.StatisticalMechanics.Potts.StripDefects.HardinMarkedColumnSeries

open _root_.D5.S3.StatisticalMechanics.Potts.StripDefects.HardinMarkedColumnSeries
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open PowerSeries (C X coeff)
open scoped Polynomial

noncomputable section

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ)
    (fun _ => PowerSeries ℚ)

def actual : Realization signature :=
  realize signature (fun _ _ r => counts r) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ r : ℕ,
    let F := R.readout () () r
    let A := 1 - (Polynomial.X : ℚ[X]) • (hit r 0).map Polynomial.C
    let S := (1 - (X : PowerSeries ℚ) • (hit r 0).map C)⁻¹
    F = X * dotProduct (fun _ => 1)
        ((S * (hit r 1).map C * S).mulVec (fun _ => 1)) * C (1 / 6 : ℚ) ∧
      ∃ p : ℚ[X], A.det.coeff 0 = 1 ∧
        (A.det : PowerSeries ℚ)^2 * F = (p : PowerSeries ℚ) ∧
        (algebraMap ℚ[X] (RatFunc ℚ) p /
          algebraMap ℚ[X] (RatFunc ℚ) (A.det ^ 2)).denom ∣ A.det ^ 2

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hc := congrArg (coeff 0) (h 0).1
  simp [rejected, realize, PowerSeries.coeff_mul_C] at hc

set_option maxRecDepth 10000 in
private theorem observed : ObservationalDependence signature actual := by
  intro ⟨⟩
  refine ⟨(), 0, 1, ?_⟩
  intro h
  have hc := congrArg (coeff 1) h
  simp only [actual, realize, counts, PowerSeries.coeff_mk] at hc
  have h₂ : count 0 2 = 4 := by decide +kernel
  have h₃ : count 1 2 = 20 := by decide +kernel
  norm_num [h₂, h₃] at hc

def family : Registration arena (type_of% @result) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨result, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := observed

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@result) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.StatisticalMechanics.Potts.StripDefects.HardinMarkedColumnSeries.result.__information_unit
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ r => counts r) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.StatisticalMechanics.Potts.StripDefects.HardinMarkedColumnSeries
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.StatisticalMechanics.Potts.StripDefects.HardinMarkedColumnSeries
