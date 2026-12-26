import D5.S3.Analytic.Convexity.StieltjesDoublingRange
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

namespace Reg.D5.S3.Analytic.Convexity.StieltjesDoublingRange

open _root_.D5.S3.Analytic.Convexity.StieltjesDoublingRange
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ y => y) (fun e => nomatch e)

private def zero : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem depends : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  change (0 : ℝ) ≠ 1
  exact zero_ne_one

/-- The observation is the first reading, used as the strict upper bound of the second. -/
private abbrev rangeArena : Arena where
  signature := signature
  Law R := ∀ {Λ u : ℝ}, 1 < Λ → 0 < u →
    (∀ y v : ℝ,
      (∃ (k : ℕ) (p t : Fin k → ℝ), IsMixture p t ∧
        reading p t u = y ∧ reading p t (Λ * u) = v) ↔
      0 < y ∧ y < 1 ∧ y / (Λ - (Λ - 1) * y) ≤ v ∧ v < R.readout () () y) ∧
    (∀ y v : ℝ, 0 < y → y < 1 → y / (Λ - (Λ - 1) * y) ≤ v → v < y →
      ∃ p t : Fin 2 → ℝ, IsMixture p t ∧ (∀ i, 0 < p i ∧ 0 < t i) ∧
        reading p t u = y ∧ reading p t (Λ * u) = v) ∧
    (∀ (k : ℕ) (p t : Fin k → ℝ), IsMixture p t →
      (reading p t (Λ * u) = reading p t u / (Λ - (Λ - 1) * reading p t u) ↔
        ∀ i j, 0 < p i → 0 < p j → t i = t j))

/-- With the upper bound replaced by zero no pair would be allowed, but the pair
`(1/2, 1/3)` occurs for `Λ = 2` and `u = 1`. -/
private theorem range_rejected : ¬ rangeArena.Law zero := by
  intro h
  have hΛ : (1 : ℝ) < 2 := by norm_num
  have hex := ((doubling_reading_range hΛ one_pos).1 (1 / 2) (1 / 3)).2 (by norm_num)
  have h1 := (((h hΛ one_pos).1 (1 / 2) (1 / 3)).1 hex).2.2.2
  change (1 / 3 : ℝ) < 0 at h1
  norm_num at h1

def rangeFamily : Registration rangeArena
    (type_of% @doubling_reading_range) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@doubling_reading_range, zero, range_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ range_rejected
  dependence := depends

def rangeRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@doubling_reading_range) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.Convexity.StieltjesDoublingRange.doubling_reading_range.__information_unit
  realizationName := `Reg.D5.S3.Analytic.Convexity.StieltjesDoublingRange.rangeFamily
  realizationSource := none
  generated := false
  arena := .source ⟨rangeArena⟩
  objectArena := .source ⟨rangeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source rangeArena ⟨rangeFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ y => y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Convexity.StieltjesDoublingRange
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "body", "body", "arg",
        "arg", "arg", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Analytic.Convexity.StieltjesDoublingRange
