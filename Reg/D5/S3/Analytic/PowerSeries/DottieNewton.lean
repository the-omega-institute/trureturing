import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analytic.PowerSeries.DottieNewton
import Reg.Support.SingleDependentReadout

open Filter Set Topology
open _root_.D5.S3.Analytic.PowerSeries.DottieNewton
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

namespace Reg.D5.S3.Analytic.PowerSeries.DottieNewton

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℝ (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ α x => errorFactor α x) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

/-- Observe the coefficient at the seed in the exact error identity. -/
abbrev arena : Arena where
  signature := signature
  Law R := ∀ α : ℝ, Real.cos α = α →
      0 < α ∧ α < 1 ∧
      (∀ x ∈ Icc (0 : ℝ) 1, newton x - α = R.readout () α x * (x - α)^2) ∧
      ContinuousOn (errorFactor α) (Icc 0 1) ∧
      StrictAntiOn (errorFactor α) (Icc 0 1) ∧
      errorFactor α 0 = (1 - α) / α^2 ∧
      errorFactor α α = α / (2 * (1 + Real.sin α)) ∧
      errorFactor α 1 = (newton 1 - α) / (1 - α)^2 ∧
      0 < errorFactor α 1 ∧
      (∀ c : ℝ, (∀ x ∈ Icc (0 : ℝ) 1, c * (x - α)^2 ≤ newton x - α)
        ↔ c ≤ errorFactor α 1) ∧
      (∀ c : ℝ, (∀ x ∈ Icc (0 : ℝ) 1, newton x - α ≤ c * (x - α)^2)
        ↔ errorFactor α 0 ≤ c) ∧
      (∀ c : ℝ, (∀ x ∈ Icc α 1, newton x - α ≤ c * (x - α)^2)
        ↔ errorFactor α α ≤ c) ∧
      newton '' Icc 0 1 = Icc α 1 ∧
      newton 0 = 1 ∧ newton α = α ∧
      (∀ x ∈ Icc (0 : ℝ) 1, newton x = 1 ↔ x = 0) ∧
      (∀ x ∈ Icc (0 : ℝ) 1,
        Tendsto (fun n : ℕ => newton^[n] x) atTop (𝓝 α) ∧
        (x ≠ α →
          (∀ n : ℕ, α < newton^[n + 1] x ∧
            newton^[n + 2] x < newton^[n + 1] x) ∧
          Tendsto (fun n : ℕ => (newton^[n + 1] x - α) / (newton^[n] x - α)^2)
            atTop (𝓝 (errorFactor α α))))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨α, -, hα, hfixed, -⟩ :=
    _root_.D5.S3.Analytic.PowerSeries.DottieIteration.cos_iterate_tendsto
  have hl := h α ((hfixed α).mpr rfl)
  have hz := hl.2.2.1 0 (by simp)
  change newton 0 - α = 0 * (0 - α)^2 at hz
  simp [newton] at hz
  linarith

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  obtain ⟨α, -, -, hfixed, -⟩ :=
    _root_.D5.S3.Analytic.PowerSeries.DottieIteration.cos_iterate_tendsto
  have hs := sharp_newton_error α ((hfixed α).mpr rfl)
  refine ⟨α, 0, 1, ?_⟩
  exact (hs.2.2.2.2.1 (by simp) (by simp) zero_lt_one).ne'

def family : Registration arena (type_of% sharp_newton_error) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨sharp_newton_error, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    sharp_newton_error (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Analytic.PowerSeries.DottieNewton.sharp_newton_error_unit
  realizationName := `Reg.D5.S3.Analytic.PowerSeries.DottieNewton.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ α x => errorFactor α x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.PowerSeries.DottieNewton
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "fn", "arg", "body", "body", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.PowerSeries.DottieNewton
