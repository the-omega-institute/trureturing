import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Measurement.Instruments.LudersPairedReadout
import Reg.Support.DependentFamily

/-! Source-bound audit of the strength dependence in the paired-readout maximum. -/

namespace Reg.D5.S3.Quantum.Measurement.Instruments.LudersPairedReadout

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.FiniteDimensional (QubitMatrix)
open _root_.D5.S3.Quantum.Measurement.Instruments.LudersEquatorialStrength
open _root_.D5.S3.Quantum.Measurement.Instruments.LudersPairedReadout
open Matrix

set_option autoImplicit false

noncomputable section

private abbrev contractionSignature : Signature where
  Params := Unit
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization contractionSignature :=
  realize contractionSignature (fun _ _ η => 1 - η ^ 2) (fun e => nomatch e)

private def constantOne : Realization contractionSignature :=
  realize contractionSignature (fun _ _ _ => 1) (fun e => nomatch e)

private theorem dependence : ObservationalDependence contractionSignature actual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  change (1 : ℝ) - 0 ^ 2 ≠ 1 - 1 ^ 2
  norm_num

abbrev recoveryArena : Arena where
  signature := contractionSignature
  Law R := ∀ (P Q : QubitMatrix),
    RankOneReadout P → RankOneReadout Q → |readoutOverlap P Q| < 1 →
    ∀ (η : ℝ), η ∈ Set.Icc (0 : ℝ) 1 → ∀ (U : QubitUnitary),
      IsGreatest (readoutQuotients P Q (table P η U) (table Q η U)) (R.readout () () η)

private theorem constantOne_fails : ¬ recoveryArena.Law constantOne := by
  intro h
  let P : QubitMatrix := !![1, 0; 0, 0]
  let Q : QubitMatrix := !![1 / 2, 1 / 2; 1 / 2, 1 / 2]
  have hP : RankOneReadout P := by
    unfold RankOneReadout
    refine ⟨?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [P]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [P, Matrix.trace, Fin.sum_univ_two]
  have hQ : RankOneReadout Q := by
    unfold RankOneReadout
    refine ⟨?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Q]
    · ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Q, Matrix.mul_apply, Fin.sum_univ_two]
    · norm_num [Q, Matrix.trace, Fin.sum_univ_two]
  have hn : |readoutOverlap P Q| < 1 := by
    norm_num [readoutOverlap, P, Q, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
  have hη : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have observed : IsGreatest (readoutQuotients P Q (table P 1 1) (table Q 1 1)) 0 := by
    simpa using maximum_readout_quotient P Q hP hQ hn 1 hη 1
  have fake : IsGreatest (readoutQuotients P Q (table P 1 1) (table Q 1 1)) 1 :=
    h P Q hP hQ hn 1 hη 1
  exact zero_ne_one (observed.unique fake)

def recoveryEvidence : Registration recoveryArena (type_of% maximum_readout_quotient) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨maximum_readout_quotient, constantOne, constantOne_fails⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constantOne, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, constantOne_fails⟩
    · intro e
      exact nomatch e
  dependence := dependence

def recoveryRegistration : Contract.Registration.{0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@maximum_readout_quotient) (Realization contractionSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Measurement.Instruments.LudersPairedReadout.maximum_readout_quotient.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Measurement.Instruments.LudersPairedReadout.recoveryEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨recoveryArena⟩
  objectArena := .source ⟨recoveryArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source recoveryArena ⟨recoveryEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize contractionSignature (fun _ _ η => 1 - η ^ 2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Measurement.Instruments.LudersPairedReadout
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Measurement.Instruments.LudersPairedReadout
