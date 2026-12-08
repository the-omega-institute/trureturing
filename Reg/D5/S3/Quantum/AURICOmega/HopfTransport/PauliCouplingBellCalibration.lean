import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingBellCalibration

set_option autoImplicit false
noncomputable section

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingBellCalibration
open _root_.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCycleFiber (PauliCell realizesCyclicRecord)
open _root_.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingReadoutCalibration (sign)

namespace Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingBellCalibration

abbrev phaseToleranceSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

def phaseToleranceActual : Realization phaseToleranceSignature :=
  realize phaseToleranceSignature (fun _ _ ε => phaseTolerance ε) (fun e => nomatch e)

def phaseToleranceRejected : Realization phaseToleranceSignature :=
  realize phaseToleranceSignature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev phaseToleranceArena : Arena where
  signature := phaseToleranceSignature
  Law model := ∀ (ε : ℝ) (he0 : 0 ≤ ε) (he1 : ε ≤ 1) (reverse : Bool),
    let tolerance := model.readout () () ε
    (∀ left a b s, localObservation ε he0 he1 left a b s =
      if a = b then inputSign s * ∑ i : Fin 4, rawBellMarginal ε i * (sign a.succ i : ℝ) else 0) ∧
    (∀ k s t, cyclicObservation ε he0 he1 reverse k s t = 0) ∧
    rawBellObservation ε he0 he1 = rawBellXor ε ∧
    averagedBellObservation ε he0 he1 = rawBellMarginal ε ∧
    IsLeast {e : ℝ | ∃ (g : Fin 3 → ℝ) (table : PauliCell → ℝ),
      realizesCyclicRecord reverse (rawBellMarginal ε) (rawBellMarginal ε)
        (rawBellObservation ε he0 he1) g table ∧
        ∀ k, |g k - balancedObservation ε he0 he1 reverse k| ≤ e} tolerance ∧
    ∃ table : PauliCell → ℝ, realizesCyclicRecord reverse (rawBellMarginal ε) (rawBellMarginal ε)
      (averagedBellObservation ε he0 he1) (balancedObservation ε he0 he1 reverse) table

private theorem phaseToleranceRejectedLaw : ¬ phaseToleranceArena.Law phaseToleranceRejected := by
  intro h
  have hz := (h 0 le_rfl (by norm_num) false).2.2.2.2.1.unique
    (correlated_phase_bell_calibration 0 le_rfl (by norm_num) false).2.2.2.2.1
  change (0 : ℝ) = phaseTolerance 0 at hz
  norm_num [phaseTolerance] at hz

private theorem phaseToleranceDependence : ObservationalDependence phaseToleranceSignature phaseToleranceActual := by
  intro role
  refine ⟨(), 0, 1, ?_⟩
  change phaseTolerance 0 ≠ phaseTolerance 1
  norm_num [phaseTolerance]

def phaseToleranceSource : Registration phaseToleranceArena (type_of% @correlated_phase_bell_calibration) where
  actual := phaseToleranceActual
  bridge := Iff.rfl
  variation := ⟨@correlated_phase_bell_calibration, phaseToleranceRejected, phaseToleranceRejectedLaw⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity phaseToleranceArena.Law
    phaseToleranceActual phaseToleranceRejected phaseToleranceRejectedLaw
  dependence := phaseToleranceDependence

def phaseToleranceRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@correlated_phase_bell_calibration) (Realization phaseToleranceSignature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingBellCalibration.phaseToleranceUnit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingBellCalibration.phaseToleranceSource
  realizationSource := none
  generated := false
  arena := .source ⟨phaseToleranceArena⟩
  objectArena := .source ⟨phaseToleranceArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source phaseToleranceArena ⟨phaseToleranceSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize phaseToleranceSignature (fun _ _ ε => phaseTolerance ε) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingBellCalibration
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingBellCalibration
