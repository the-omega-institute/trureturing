import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Measurement.Dephasing.FlatBasisDephasingDiscrimination
import Reg.Support.SingleDependentReadout

/-! Readout bindings for the dephasing score and the Walsh output identity. -/

open _root_.D5.S3.Quantum.Measurement.Dephasing.FlatBasisDephasingDiscrimination
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped BigOperators ComplexOrder Matrix

noncomputable section

namespace Reg.D5.S3.Quantum.Measurement.Dephasing.FlatBasisDephasingDiscrimination

namespace WalshOptimum

private abbrev Effect := Matrix (Fin 8) (Fin 8) ℂ
private abbrev Measurement := Fin 8 → Effect

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℝ (fun _ => Measurement) (fun _ => ℝ)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (η : ℝ), η ≤ 1 →
    (∀ E : Measurement, (∀ a, (E a).PosSemidef) → (∑ a, E a = 1) →
      R.readout () η E ≤ 1 - 7 * η / 8) ∧
    (∀ a : Fin 8, (basisProjector walshBasis a).PosSemidef) ∧
    (∑ a : Fin 8, basisProjector walshBasis a) = 1 ∧
    dephasedSuccess walshBasis η (basisProjector walshBasis) = 1 - 7 * η / 8

private def actual : Realization signature :=
  realize signature (fun _ η E => dephasedSuccess walshBasis η E) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 2) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hη : (0 : ℝ) ≤ 1 := by norm_num
  obtain ⟨_, hPos, hMass, _⟩ := walsh_eight_optimal_success 0 hη
  have hbound := (h 0 hη).1 (basisProjector walshBasis) hPos hMass
  norm_num [rejected, realize] at hbound

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨0, basisProjector walshBasis, fun _ => 0, ?_⟩
  change dephasedSuccess walshBasis 0 (basisProjector walshBasis) ≠
    dephasedSuccess walshBasis 0 (fun _ => 0)
  have hη : (0 : ℝ) ≤ 1 := by norm_num
  rw [(walsh_eight_optimal_success 0 hη).2.2.2]
  norm_num [dephasedSuccess]

def family : Registration arena (type_of% @walsh_eight_optimal_success) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨walsh_eight_optimal_success, rejected, rejected_law⟩
  sensitivity :=
    _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@walsh_eight_optimal_success) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Measurement.Dephasing.FlatBasisDephasingDiscrimination.walsh_eight_optimal_success.audit
  realizationName := `Reg.D5.S3.Quantum.Measurement.Dephasing.FlatBasisDephasingDiscrimination.WalshOptimum.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ η E => dephasedSuccess walshBasis η E) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Measurement.Dephasing.FlatBasisDephasingDiscrimination
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "body", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end WalshOptimum

namespace WalshOutput

private abbrev State := Matrix (Fin 8) (Fin 8) ℂ

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℝ (fun _ => State) (fun _ => State)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (η : ℝ) (a : Fin 8),
    R.readout () η (basisProjector walshBasis a) =
      ((1 - η : ℝ) : ℂ) • basisProjector walshBasis a +
        (η : ℂ) • (((8 : ℝ)⁻¹ : ℂ) • (1 : State))

private def actual : Realization signature :=
  realize signature (fun _ η ρ => dephase η ρ) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hentry := congrArg (fun A : State => A 0 0) (h 1 0)
  norm_num [rejected, realize, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hentry

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨0, 0, 1, ?_⟩
  change dephase 0 (0 : State) ≠ dephase 0 (1 : State)
  simp [dephase]

def family : Registration arena (type_of% @walsh_eight_dephased_state) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨walsh_eight_dephased_state, rejected, rejected_law⟩
  sensitivity :=
    _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@walsh_eight_dephased_state) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Measurement.Dephasing.FlatBasisDephasingDiscrimination.walsh_eight_dephased_state.audit
  realizationName := `Reg.D5.S3.Quantum.Measurement.Dephasing.FlatBasisDephasingDiscrimination.WalshOutput.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ η ρ => dephase η ρ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Measurement.Dephasing.FlatBasisDephasingDiscrimination
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end WalshOutput

namespace StochasticOptimum

private abbrev Measurement (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ _ : ℕ, ℝ)
    (fun p => Measurement p.1) (fun _ => ℝ)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {d : ℕ}, 0 < d → ∀ (η : ℝ), η ≤ 1 →
    (∀ M ∈ Matrix.colStochastic ℝ (Fin d), R.readout () ⟨d, η⟩ M ≤ 1 - η + η / d) ∧
    (1 : Measurement d) ∈ Matrix.colStochastic ℝ (Fin d) ∧
    success η (1 : Measurement d) = 1 - η + η / d

private def actual : Realization signature :=
  realize signature (fun _ p M => success p.2 M) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 2) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hbound := (h (d := 1) (by decide) 0 (by norm_num)).1 1
    (Matrix.colStochastic ℝ (Fin 1)).one_mem
  norm_num [rejected, realize] at hbound

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨⟨1, 0⟩, 1, 0, ?_⟩
  change success (d := 1) 0 1 ≠ success (d := 1) 0 0
  rw [(optimal_success (d := 1) (by decide) 0 (by norm_num)).2.2]
  norm_num [success]

def family : Registration arena (type_of% @optimal_success) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨optimal_success, rejected, rejected_law⟩
  sensitivity :=
    _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@optimal_success) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Measurement.Dephasing.FlatBasisDephasingDiscrimination.optimal_success.audit
  realizationName := `Reg.D5.S3.Quantum.Measurement.Dephasing.FlatBasisDephasingDiscrimination.StochasticOptimum.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p M => success p.2 M) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Measurement.Dephasing.FlatBasisDephasingDiscrimination
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "body", "body", "fn",
        "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end StochasticOptimum

namespace BornOptimum

private abbrev Effect (d : ℕ) := Matrix (Fin d) (Fin d) ℂ
private abbrev Measurement (d : ℕ) := Fin d → Effect d

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ _ : ℕ, ℝ)
    (fun p => Measurement p.1) (fun _ => ℝ)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {d : ℕ}, 0 < d → ∀ (η : ℝ), η ≤ 1 →
    (∀ E : Measurement d, (∀ a, (E a).PosSemidef) → (∑ a, E a = 1) →
      R.readout () ⟨d, η⟩ E ≤ 1 - η + η / d) ∧
    (∀ a : Fin d, (basisMeasurement a).PosSemidef) ∧
    (∑ a : Fin d, basisMeasurement a) = 1 ∧
    bornSuccess η (basisMeasurement (d := d)) = 1 - η + η / d

private def actual : Realization signature :=
  realize signature (fun _ p E => bornSuccess p.2 E) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 2) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hη : (0 : ℝ) ≤ 1 := by norm_num
  obtain ⟨_, hPos, hMass, _⟩ := optimal_born_success (d := 1) (by decide) 0 hη
  have hbound := (h (d := 1) (by decide) 0 hη).1 basisMeasurement hPos hMass
  norm_num [rejected, realize] at hbound

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨⟨1, 0⟩, basisMeasurement, fun _ => 0, ?_⟩
  change bornSuccess (d := 1) 0 basisMeasurement ≠ bornSuccess (d := 1) 0 (fun _ => 0)
  rw [(optimal_born_success (d := 1) (by decide) 0 (by norm_num)).2.2.2]
  norm_num [bornSuccess]

def family : Registration arena (type_of% @optimal_born_success) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨optimal_born_success, rejected, rejected_law⟩
  sensitivity :=
    _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@optimal_born_success) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Measurement.Dephasing.FlatBasisDephasingDiscrimination.optimal_born_success.audit
  realizationName := `Reg.D5.S3.Quantum.Measurement.Dephasing.FlatBasisDephasingDiscrimination.BornOptimum.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p E => bornSuccess p.2 E) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Measurement.Dephasing.FlatBasisDephasingDiscrimination
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "body", "body", "body",
        "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end BornOptimum

namespace FlatOptimum

private abbrev Effect (d : ℕ) := Matrix (Fin d) (Fin d) ℂ
private abbrev Measurement (d : ℕ) := Fin d → Effect d

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ d : ℕ, Σ _ : ℝ, Effect d)
    (fun p => Measurement p.1) (fun _ => ℝ)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {d : ℕ}, 0 < d → ∀ (η : ℝ), η ≤ 1 →
    ∀ (U : Effect d), U * Uᴴ = 1 →
      (∀ i a, U i a * star (U i a) = ((d : ℝ)⁻¹ : ℂ)) →
    (∀ E : Measurement d, (∀ a, (E a).PosSemidef) → (∑ a, E a = 1) →
      R.readout () ⟨d, η, U⟩ E ≤ 1 - η + η / d) ∧
    (∀ a : Fin d, (basisProjector U a).PosSemidef) ∧
    (∑ a : Fin d, basisProjector U a) = 1 ∧
    dephasedSuccess U η (basisProjector U) = 1 - η + η / d

private theorem flat_one (i a : Fin 1) :
    (1 : Effect 1) i a * star ((1 : Effect 1) i a) = (((1 : ℕ) : ℝ)⁻¹ : ℂ) := by
  have h : i = a := Subsingleton.elim i a
  subst a
  simp

private def actual : Realization signature :=
  realize signature (fun _ p E => dephasedSuccess p.2.2 p.2.1 E) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 2) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hη : (0 : ℝ) ≤ 1 := by norm_num
  obtain ⟨_, hPos, hMass, _⟩ := optimal_dephasing_success (d := 1) (by decide) 0 hη
    1 (by simp) flat_one
  have hbound := (h (d := 1) (by decide) 0 hη 1 (by simp) flat_one).1
    (basisProjector 1) hPos hMass
  norm_num [rejected, realize] at hbound

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨⟨1, 0, 1⟩, basisProjector 1, fun _ => 0, ?_⟩
  change dephasedSuccess (d := 1) 1 0 (basisProjector 1) ≠
    dephasedSuccess (d := 1) 1 0 (fun _ => 0)
  have hη : (0 : ℝ) ≤ 1 := by norm_num
  have heq := (optimal_dephasing_success (d := 1) (by decide) 0 hη
    1 (by simp) flat_one).2.2.2
  rw [heq]
  norm_num [dephasedSuccess]

def family : Registration arena (type_of% @optimal_dephasing_success) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨optimal_dephasing_success, rejected, rejected_law⟩
  sensitivity :=
    _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@optimal_dephasing_success) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Measurement.Dephasing.FlatBasisDephasingDiscrimination.optimal_dephasing_success.audit
  realizationName := `Reg.D5.S3.Quantum.Measurement.Dephasing.FlatBasisDephasingDiscrimination.FlatOptimum.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p E => dephasedSuccess p.2.2 p.2.1 E) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Measurement.Dephasing.FlatBasisDephasingDiscrimination
    definition := none
    coordinates := #[0, 2, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn",
        "arg", "body", "body", "body", "fn", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FlatOptimum

end Reg.D5.S3.Quantum.Measurement.Dephasing.FlatBasisDephasingDiscrimination
