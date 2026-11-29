import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analytic.Probability.FrankCopula.DebyeIntegral
import Reg.Support.SingleDependentReadout

/-! The relation on the two real expressions is the readout for each Debye theorem. -/

open _root_.D5.S3.Analytic.Probability.FrankCopula
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open MeasureTheory
open scoped BigOperators

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

namespace Reg.D5.S3.Analytic.Probability.FrankCopula.DebyeIntegral

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)


namespace Integral

private def actual : Realization signature :=
  realize signature (fun _ _ x y => x = y) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ x y => ¬ x = y) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ {t : ℝ}, 0 < t → r.readout () () (∫ x in (0 : ℝ)..t, ∫ y in (0 : ℝ)..t, L t x y)
      (t^3/3 - t * S t + 2 * T t)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact h (t := 1) zero_lt_one (H_eq zero_lt_one)

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨(), 0, 1, ?_⟩
  intro h
  have hh : (1 : ℝ) = 0 := (congrFun h 0).mp rfl
  exact (one_ne_zero) hh

def sourceRegistration : Registration arena (type_of% @H_eq) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@H_eq, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@H_eq) (Realization signature) Unit Unit := {
  unitName := `Reg.D5.S3.Analytic.Probability.FrankCopula.DebyeIntegral.Integral.unit
  realizationName := `Reg.D5.S3.Analytic.Probability.FrankCopula.DebyeIntegral.Integral.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Probability.FrankCopula.DebyeIntegral
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Integral


namespace LowerBound

private def actual : Realization signature :=
  realize signature (fun _ _ x y => x ≤ y) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ x y => ¬ x ≤ y) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ {t : ℝ}, 0 < t → r.readout () () (t * ((∑ i ∈ Finset.range 32, 1 / ((i : ℝ)+1)^2) + 1/33) -
      4 * ((∑ i ∈ Finset.range 32, 1 / ((i : ℝ)+1)^3) + 1/(2*32^2)))
      (t * S t - 2 * T t)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact h (t := 1) zero_lt_one (finite_debye zero_lt_one)

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨(), 0, 1, ?_⟩
  intro h
  have hh : (1 : ℝ) ≤ 0 := (congrFun h 0).mp le_rfl
  exact (not_le_of_gt zero_lt_one) hh

def sourceRegistration : Registration arena (type_of% @finite_debye) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@finite_debye, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@finite_debye) (Realization signature) Unit Unit := {
  unitName := `Reg.D5.S3.Analytic.Probability.FrankCopula.DebyeIntegral.LowerBound.unit
  realizationName := `Reg.D5.S3.Analytic.Probability.FrankCopula.DebyeIntegral.LowerBound.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x ≤ y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Probability.FrankCopula.DebyeIntegral
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end LowerBound


namespace Positive

private def actual : Realization signature :=
  realize signature (fun _ _ x y => x < y) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ x y => ¬ x < y) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ {t : ℝ}, 12 < t → r.readout () () 0 (1 - 12 * (t * S t - 2 * T t) / t^3)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact h (t := 13) (by norm_num : (12 : ℝ) < 13) (positive_debye (by norm_num : (12 : ℝ) < 13))

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨(), 0, 1, ?_⟩
  intro h
  have hh : (1 : ℝ) < 1 := (congrFun h 1).mp zero_lt_one
  exact (lt_irrefl (1 : ℝ)) hh

def sourceRegistration : Registration arena (type_of% @positive_debye) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@positive_debye, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@positive_debye) (Realization signature) Unit Unit := {
  unitName := `Reg.D5.S3.Analytic.Probability.FrankCopula.DebyeIntegral.Positive.unit
  realizationName := `Reg.D5.S3.Analytic.Probability.FrankCopula.DebyeIntegral.Positive.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x < y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Probability.FrankCopula.DebyeIntegral
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Positive


end Reg.D5.S3.Analytic.Probability.FrankCopula.DebyeIntegral
