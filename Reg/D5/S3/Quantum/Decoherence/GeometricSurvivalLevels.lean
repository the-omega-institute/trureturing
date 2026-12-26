import D5.S3.Quantum.Decoherence.GeometricSurvivalLevels
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

namespace Reg.D5.S3.Quantum.Decoherence.GeometricSurvivalLevels

open _root_.D5.S3.Quantum.Decoherence.GeometricSurvivalLevels
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped BigOperators ComplexOrder

set_option autoImplicit false

noncomputable section

private abbrev signature (X : Type) := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => X) (fun _ => X)

private def actual (X : Type) : Realization (signature X) :=
  realize (signature X) (fun _ _ a => a) (fun e => nomatch e)

/-- The reading that ignores the parameter and returns a fixed value. -/
private def constant {X : Type} (c : X) : Realization (signature X) :=
  realize (signature X) (fun _ _ _ => c) (fun e => nomatch e)

private theorem depends {X : Type} {a b : X} (hab : a ≠ b) :
    ObservationalDependence (signature X) (actual X) := by
  intro i
  refine ⟨(), a, b, ?_⟩
  change a ≠ b
  exact hab

/-- One stationary level satisfies the empty survival law at time `0` for every ratio. -/
private theorem one_level (x : ℝ) :
    GeometricSurvival (fun _ : Fin 1 => 1) (fun _ => 1) x 0 where
  nonneg _ := zero_le_one
  sum_eq_one := by simp
  norm_eq_one _ := norm_one
  law t h1 h2 := by omega

private abbrev horizonArena : Arena where
  signature := signature ℕ
  Law R := ∀ {n T : ℕ} {p : Fin n → ℝ} {z : Fin n → ℂ} {x : ℝ},
    GeometricSurvival p z x T → 0 ≤ x →
      (∑ k, p k ^ 2) * (1 + T * (1 - x) / (1 + x)) ≤ 1 ∧
        (R.readout () () T : ℝ) * (1 - x) ≤ (n - 1) * (1 + x)

/-- Reading the time as one makes the bound demand more than one level. -/
private theorem horizon_rejected : ¬ horizonArena.Law (constant (1 : ℕ)) := by
  intro h
  have h0 : ((1 : ℕ) : ℝ) * (1 - 1 / 2) ≤ (((1 : ℕ) : ℝ) - 1) * (1 + 1 / 2) :=
    (h (one_level (1 / 2)) (by norm_num)).2
  norm_num at h0

def horizonFamily : Registration horizonArena (type_of% @horizon_bound) where
  actual := actual ℕ
  bridge := Iff.rfl
  variation := ⟨@horizon_bound, constant 1, horizon_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ horizon_rejected
  dependence := depends zero_ne_one

def horizonRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@horizon_bound) (Realization (signature ℕ)) Unit Unit where
  unitName := `D5.S3.Quantum.Decoherence.GeometricSurvivalLevels.horizon_bound.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Decoherence.GeometricSurvivalLevels.horizonFamily
  realizationSource := none
  generated := false
  arena := .source ⟨horizonArena⟩
  objectArena := .source ⟨horizonArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source horizonArena ⟨horizonFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (signature ℕ) (fun _ _ a => a) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Decoherence.GeometricSurvivalLevels
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "arg", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev levelsArena : Arena where
  signature := signature ℕ
  Law R := ∀ {n T : ℕ} {p : Fin n → ℝ} {z : Fin n → ℂ} {x : ℝ},
    GeometricSurvival p z x T → (comparisonMatrix x T).PosDef →
      R.readout () () T + 1 ≤ n

/-- Reading the time as one demands two levels where one level suffices. -/
private theorem levels_rejected : ¬ levelsArena.Law (constant (1 : ℕ)) := by
  intro h
  have h0 : 1 + 1 ≤ 1 :=
    h (one_level 0) (comparisonMatrix_posDef_iff.mpr (by norm_num) 0)
  omega

def levelsFamily : Registration levelsArena (type_of% @levels_of_comparisonMatrix_posDef) where
  actual := actual ℕ
  bridge := Iff.rfl
  variation := ⟨@levels_of_comparisonMatrix_posDef, constant 1, levels_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ levels_rejected
  dependence := depends zero_ne_one

def levelsRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@levels_of_comparisonMatrix_posDef) (Realization (signature ℕ)) Unit Unit where
  unitName := `D5.S3.Quantum.Decoherence.GeometricSurvivalLevels.levels_of_comparisonMatrix_posDef.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Decoherence.GeometricSurvivalLevels.levelsFamily
  realizationSource := none
  generated := false
  arena := .source ⟨levelsArena⟩
  objectArena := .source ⟨levelsArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source levelsArena ⟨levelsFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (signature ℕ) (fun _ _ a => a) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Decoherence.GeometricSurvivalLevels
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev rangeArena : Arena where
  signature := signature ℝ
  Law R := ∀ {x : ℝ},
    (∀ T, (comparisonMatrix x T).PosDef) ↔ R.readout () () x ≤ 1 / 9

/-- Reading the ratio as one denies positive definiteness at ratio zero. -/
private theorem range_rejected : ¬ rangeArena.Law (constant (1 : ℝ)) := by
  intro h
  have h0 : (1 : ℝ) ≤ 1 / 9 :=
    (h (x := 0)).mp (comparisonMatrix_posDef_iff.mpr (by norm_num))
  norm_num at h0

def rangeFamily : Registration rangeArena (type_of% @comparisonMatrix_posDef_iff) where
  actual := actual ℝ
  bridge := Iff.rfl
  variation := ⟨@comparisonMatrix_posDef_iff, constant 1, range_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ range_rejected
  dependence := depends zero_ne_one

def rangeRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@comparisonMatrix_posDef_iff) (Realization (signature ℝ)) Unit Unit where
  unitName := `D5.S3.Quantum.Decoherence.GeometricSurvivalLevels.comparisonMatrix_posDef_iff.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Decoherence.GeometricSurvivalLevels.rangeFamily
  realizationSource := none
  generated := false
  arena := .source ⟨rangeArena⟩
  objectArena := .source ⟨rangeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source rangeArena ⟨rangeFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (signature ℝ) (fun _ _ a => a) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Decoherence.GeometricSurvivalLevels
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev fewArena : Arena where
  signature := signature ℕ
  Law R := ∀ {n T : ℕ} {p : Fin n → ℝ} {z : Fin n → ℂ} {x : ℝ},
    GeometricSurvival p z x T → x ≠ 1 →
      (n ≤ 2 → R.readout () () T ≤ 2) ∧ (n ≤ 3 → T ≤ 4)

/-- Reading the time as three contradicts the bound for at most two levels. -/
private theorem few_rejected : ¬ fewArena.Law (constant (3 : ℕ)) := by
  intro h
  have h0 : 3 ≤ 2 := (h (one_level (1 / 2)) (by norm_num)).1 (by norm_num)
  omega

def fewFamily : Registration fewArena (type_of% @horizon_of_few_levels) where
  actual := actual ℕ
  bridge := Iff.rfl
  variation := ⟨@horizon_of_few_levels, constant 3, few_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ few_rejected
  dependence := depends zero_ne_one

def fewRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@horizon_of_few_levels) (Realization (signature ℕ)) Unit Unit where
  unitName := `D5.S3.Quantum.Decoherence.GeometricSurvivalLevels.horizon_of_few_levels.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Decoherence.GeometricSurvivalLevels.fewFamily
  realizationSource := none
  generated := false
  arena := .source ⟨fewArena⟩
  objectArena := .source ⟨fewArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source fewArena ⟨fewFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (signature ℕ) (fun _ _ a => a) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Decoherence.GeometricSurvivalLevels
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Decoherence.GeometricSurvivalLevels
