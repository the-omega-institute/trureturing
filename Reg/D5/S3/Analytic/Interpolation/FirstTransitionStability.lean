import D5.S3.Analytic.Interpolation.FirstTransitionStability
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source-bound audit for the first-transition stability bound. -/

open MeasureTheory Real Set LeanInformationAudit
open D5.S3.Analytic.Interpolation.FirstTransitionStability
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

namespace Reg.D5.S3.Analytic.Interpolation.FirstTransitionStability

noncomputable section

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ _a : ℝ, ℝ) (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ p ε => (p.2 - p.1) * ε + p.2 * √(2 * (p.2 - p.1) * ε / p.1))
    (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law V := ∀ {a b ε : ℝ}, 0 < a → a ≤ b → 0 ≤ ε →
    ∀ (μ ν : Measure (Icc a b)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      (∀ t ∈ Icc a b, |survival μ t - survival ν t| ≤ ε) →
      (∫ t in Icc a b, |tail μ t - tail ν t|) ≤ V.readout () ⟨a, b⟩ ε

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  let x : Icc (1 : ℝ) 1 := ⟨1, le_rfl, le_rfl⟩
  let μ := Measure.dirac x
  have hbound := h (a := 1) (b := 1) (ε := 0) zero_lt_one le_rfl le_rfl μ μ
    (fun t _ => by simp)
  change (∫ t in Icc (1 : ℝ) 1, |tail μ t - tail μ t|) ≤ -1 at hbound
  norm_num at hbound

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨⟨1, 2⟩, 1, 0, ?_⟩
  change (2 - 1 : ℝ) * 1 + 2 * √(2 * (2 - 1) * 1 / 1) ≠
    (2 - 1 : ℝ) * 0 + 2 * √(2 * (2 - 1) * 0 / 1)
  norm_num
  positivity

def family : Registration arena (type_of% @tail_area_le) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@tail_area_le, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@tail_area_le) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.Interpolation.FirstTransitionStability.tail_area_le.audit
  realizationName := `Reg.D5.S3.Analytic.Interpolation.FirstTransitionStability.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ p ε => (p.2 - p.1) * ε + p.2 * √(2 * (p.2 - p.1) * ε / p.1))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Interpolation.FirstTransitionStability
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Analytic.Interpolation.FirstTransitionStability
