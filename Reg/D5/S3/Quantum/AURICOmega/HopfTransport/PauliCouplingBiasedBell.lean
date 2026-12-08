import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingBiasedBell

set_option autoImplicit false
noncomputable section

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingBiasedBell
open scoped BigOperators

namespace Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingBiasedBell

abbrev bellGapSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Fin 4) (fun _ => Fin 4 → ℝ) (fun _ => ℝ)

def bellGapActual : Realization bellGapSignature :=
  realize bellGapSignature (fun _ axis μ => optimalCalibrationGap μ axis) (fun e => nomatch e)

def bellGapRejected : Realization bellGapSignature :=
  realize bellGapSignature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev bellGapArena : Arena where
  signature := bellGapSignature
  Law model := ∀ (axis : Fin 4) (μ : Fin 4 → ℝ)
    (_hnn : ∀ a, 0 ≤ μ a) (_htotal : ∑ a, μ a = 1),
    let gap := model.readout () axis μ
    (axis ≠ 0 → μ 0 + μ axis ≠ 1 / 2 → SharpRotationObstruction μ axis gap) ∧
    (¬ (∀ a, μ a = 1 / 4) →
      ∃ t ≠ 0, SharpRotationObstruction μ t (optimalCalibrationGap μ t))

private def pointInput : Fin 4 → ℝ := ![1, 0, 0, 0]

private def uniformInput : Fin 4 → ℝ := fun _ => 1 / 4

private theorem bellGapRejectedLaw : ¬ bellGapArena.Law bellGapRejected := by
  intro h
  have nonnegative : ∀ a, 0 ≤ pointInput a := by intro a; fin_cases a <;> norm_num [pointInput]
  have normalized : ∑ a, pointInput a = 1 := by norm_num [Fin.sum_univ_four, pointInput]
  have obstruction : SharpRotationObstruction pointInput 3 0 :=
    (h 3 pointInput nonnegative normalized).1 (by decide) (by norm_num [pointInput])
  obtain ⟨_, _, _, _, _, _, _, _, _, hpos, _, _, _⟩ := obstruction
  exact lt_irrefl 0 hpos

private theorem bellGapDependence : ObservationalDependence bellGapSignature bellGapActual := by
  intro role
  refine ⟨3, uniformInput, pointInput, ?_⟩
  change optimalCalibrationGap uniformInput 3 ≠ optimalCalibrationGap pointInput 3
  norm_num [optimalCalibrationGap, heavierHalfPairMass, uniformInput, pointInput]

def bellGapSource : Registration bellGapArena (type_of% @biased_bell_calibration_obstruction) where
  actual := bellGapActual
  bridge := Iff.rfl
  variation := ⟨@biased_bell_calibration_obstruction, bellGapRejected, bellGapRejectedLaw⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity bellGapArena.Law
    bellGapActual bellGapRejected bellGapRejectedLaw
  dependence := bellGapDependence

def bellGapRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@biased_bell_calibration_obstruction) (Realization bellGapSignature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingBiasedBell.bellGapUnit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingBiasedBell.bellGapSource
  realizationSource := none
  generated := false
  arena := .source ⟨bellGapArena⟩
  objectArena := .source ⟨bellGapArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source bellGapArena ⟨bellGapSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize bellGapSignature
    (fun _ axis μ => optimalCalibrationGap μ axis) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingBiasedBell
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "value"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingBiasedBell
