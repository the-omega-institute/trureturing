import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.QPEFixedTailMonotonicity
import Reg.Support.SingleDependentReadout

/-! Read out the entire fixed-count Fourier tail as the offset varies. -/

namespace Reg.D5.S3.Quantum.QPEFixedTailMonotonicity

open QuantumPhaseEstimationGeneral
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Set
noncomputable section

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Σ _ : ℕ, ℕ) (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ p => evenGridFixedTail (2 ^ p.1) p.2) (fun e => nomatch e)

def constantReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (n N : ℕ), 0 < N → N < 2 * 2 ^ n →
    StrictMonoOn (R.readout () ⟨n, N⟩) (Icc 0 (1 / 2)) ∧
      ContinuousOn (R.readout () ⟨n, N⟩) (Icc 0 (1 / 2))

private theorem constantReadout_fails : ¬ arena.Law constantReadout := by
  intro h
  have hp := (h 0 1 (by decide) (by decide)).1
    (show (0 : ℝ) ∈ Icc 0 (1 / 2) by norm_num)
    (show (1 / 2 : ℝ) ∈ Icc 0 (1 / 2) by norm_num)
    (by norm_num : (0 : ℝ) < 1 / 2)
  exact (lt_irrefl (0 : ℝ)) hp

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨⟨0, 1⟩, 0, 1 / 2, ?_⟩
  exact ne_of_lt ((evenGridFixedTail_strictMonoOn_and_continuousOn 0 1 (by decide) (by decide)).1
    (by norm_num : (0 : ℝ) ∈ Icc 0 (1 / 2)) (by norm_num : (1 / 2 : ℝ) ∈ Icc 0 (1 / 2))
    (by norm_num : (0 : ℝ) < 1 / 2))

def sourceRegistration :
    Registration arena (type_of% @evenGridFixedTail_strictMonoOn_and_continuousOn) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@evenGridFixedTail_strictMonoOn_and_continuousOn,
    constantReadout, constantReadout_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual constantReadout constantReadout_fails
  dependence := dependence

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@evenGridFixedTail_strictMonoOn_and_continuousOn)
      (Realization signature) Unit Unit := {
  unitName :=
    `QuantumPhaseEstimationGeneral.evenGridFixedTail_strictMonoOn_and_continuousOn.__information_unit
  realizationName := `Reg.D5.S3.Quantum.QPEFixedTailMonotonicity.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature (fun _ p => evenGridFixedTail (2 ^ p.1) p.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.QPEFixedTailMonotonicity
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end
end Reg.D5.S3.Quantum.QPEFixedTailMonotonicity
