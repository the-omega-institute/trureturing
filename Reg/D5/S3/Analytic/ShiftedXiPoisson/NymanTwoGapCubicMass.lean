import D5.S3.Analytic.ShiftedXiPoisson.NymanTwoGapCubicMass
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Dependent observations of the two-gap cubic mass. -/

set_option autoImplicit false

open LeanInformationAudit

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanTwoGapCubicMass

open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanTwoGapCubicMass
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanCubicGapDefect (cubicGapMass)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

private abbrev massSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → ℝ)

private def mass : Realization massSignature :=
  realize massSignature (fun _ _ p q => cubicGapMass (![p, q] : Fin 2 → ℝ)) (fun e => nomatch e)

private def negativeMass : Realization massSignature :=
  realize massSignature (fun _ _ _ _ => -1) (fun e => nomatch e)

private def evaluationArena : Arena where
  signature := massSignature
  Law R := ∀ {p q : ℝ}, 0 ≤ p → p < q →
    R.readout () () p q = 2 * (q ^ 5 - p ^ 5) / (q ^ 2 - p ^ 2)

private def boundArena : Arena where
  signature := massSignature
  Law R := ∀ {p q : ℝ}, 0 ≤ p → p < q → 2 * q ^ 3 ≤ R.readout () () p q

private theorem negativeEvaluation_rejected : ¬ evaluationArena.Law negativeMass := by
  intro h
  have he := h (p := 0) (q := 1) (by norm_num) (by norm_num)
  change (-1 : ℝ) = 2 * (1 ^ 5 - 0 ^ 5) / (1 ^ 2 - 0 ^ 2) at he
  norm_num at he

private theorem negativeBound_rejected : ¬ boundArena.Law negativeMass := by
  intro h
  have he := h (p := 0) (q := 1) (by norm_num) (by norm_num)
  change 2 * (1 : ℝ) ^ 3 ≤ -1 at he
  norm_num at he

private theorem mass_dependence : ObservationalDependence massSignature mass := by
  rintro ⟨⟩
  refine ⟨(), 0, 1, fun he => ?_⟩
  have h := congrFun he 2
  change cubicGapMass (![0, 2] : Fin 2 → ℝ) = cubicGapMass (![1, 2] : Fin 2 → ℝ) at h
  rw [cubicGapMass_pair (by norm_num) (by norm_num), cubicGapMass_pair (by norm_num) (by norm_num)] at h
  norm_num at h

def evaluationFamily : Registration evaluationArena (type_of% @cubicGapMass_pair) where
  actual := mass
  bridge := Iff.rfl
  variation := ⟨@cubicGapMass_pair, negativeMass, negativeEvaluation_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    evaluationArena.Law mass negativeMass negativeEvaluation_rejected
  dependence := mass_dependence

def boundFamily : Registration boundArena (type_of% @two_le_cubicGapMass_pair) where
  actual := mass
  bridge := Iff.rfl
  variation := ⟨@two_le_cubicGapMass_pair, negativeMass, negativeBound_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    boundArena.Law mass negativeMass negativeBound_rejected
  dependence := mass_dependence

def evaluationAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@cubicGapMass_pair) (Realization massSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanTwoGapCubicMass.evaluationAudit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanTwoGapCubicMass.evaluationFamily
  realizationSource := none
  generated := false
  arena := .source ⟨evaluationArena⟩
  objectArena := .source ⟨evaluationArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source evaluationArena ⟨evaluationFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize massSignature mass.readout mass.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanTwoGapCubicMass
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

def boundAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@two_le_cubicGapMass_pair) (Realization massSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanTwoGapCubicMass.boundAudit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanTwoGapCubicMass.boundFamily
  realizationSource := none
  generated := false
  arena := .source ⟨boundArena⟩
  objectArena := .source ⟨boundArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source boundArena ⟨boundFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize massSignature mass.readout mass.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanTwoGapCubicMass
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

end Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanTwoGapCubicMass
