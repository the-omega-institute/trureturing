import D5.S3.Geometry.ProbabilityTransport.SeparatedSurvivalResidual
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! The upper-tail test needs the prescribed tolerance. -/

namespace Reg.D5.S3.Geometry.ProbabilityTransport.SeparatedSurvivalResidual

open _root_.CostTransport.SeparatedSurvivalResidual
open _root_.CostTransport.PrescribedSurvivalResidual (admissibleWithResidual)
open _root_.CostTransport.ReciprocalMomentCorrection (correction)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit MeasureTheory
open scoped NNReal

noncomputable section

private abbrev ToleranceSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization ToleranceSignature :=
  realize ToleranceSignature (fun _ _ e => e) (fun a => nomatch a)

private def rejected : Realization ToleranceSignature :=
  realize ToleranceSignature (fun _ _ _ => 0) (fun a => nomatch a)

private abbrev arena : Arena where
  signature := ToleranceSignature
  Law O := ∀ (P Q : Measure ℝ) (g : ℝ → ℝ) (_hg : Integrable g Q)
    {c : ℝ} (_hc : 0 < c) (_hP : ∀ᵐ w ∂P, 0 < w ∧ w ≤ c)
    (_hQ : ∀ᵐ w ∂Q, c ≤ w) (Δ : ℝ≥0) {pos neg e : ℝ}
    (_hp : 0 ≤ pos) (_hn : 0 ≤ neg),
    (admissibleWithResidual P (correction Q g) Δ pos neg e).Nonempty ↔
      |correction Q g 0| ≤ e ∧ ∀ t ≥ c, |correction Q g t| ≤ O.readout () () e

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  let P : Measure ℝ := 0
  let Q : Measure ℝ := Measure.dirac 2
  let g : ℝ → ℝ := fun _ => 1
  have hP : ∀ᵐ w ∂P, 0 < w ∧ w ≤ 1 := by simp [P]
  have hQ : ∀ᵐ w ∂Q, (1 : ℝ) ≤ w := by norm_num [Q, ae_dirac_eq, Filter.eventually_pure]
  have hg : Integrable g Q := integrable_const _
  have hbound (t : ℝ) (ht : 0 ≤ t) : |correction Q g t| ≤ 1 := by
    rw [show correction Q g t = max (1 - t / 2) 0 by simp [correction, Q, g]]
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [div_nonneg ht (show (0 : ℝ) ≤ 2 by norm_num)]) zero_le_one
  have hfeasible := (admissible_iff_cutoff_tests P Q g hg (c := 1) (by norm_num) hP hQ
    0 (pos := 0) (neg := 0) (e := 1) le_rfl le_rfl).mpr
    ⟨hbound 0 le_rfl, fun t ht => hbound t (zero_le_one.trans ht)⟩
  have hbad := ((law P Q g hg (c := 1) (by norm_num) hP hQ
    0 (pos := 0) (neg := 0) (e := 1) le_rfl le_rfl).mp hfeasible).2 1 le_rfl
  change |correction Q g 1| ≤ 0 at hbad
  norm_num [correction, Q, g, integral_dirac, max_def] at hbad

def family : Registration arena (type_of% @admissible_iff_cutoff_tests) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@admissible_iff_cutoff_tests, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro role
    exact ⟨(), 0, 1, zero_ne_one⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@admissible_iff_cutoff_tests) (Realization ToleranceSignature) Unit Unit where
  unitName := `CostTransport.SeparatedSurvivalResidual.admissible_iff_cutoff_tests.audit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.SeparatedSurvivalResidual.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize ToleranceSignature (fun _ _ e => e) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.SeparatedSurvivalResidual
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "arg", "arg", "body", "body", "arg"]
      stateBinder := 11
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.ProbabilityTransport.SeparatedSurvivalResidual
