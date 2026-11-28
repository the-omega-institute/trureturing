import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Analytic.GoldenTomography.FinitePronyFourthMomentRange

/-! The upper endpoint depends on the third centered moment and the support interval. -/

set_option autoImplicit false

namespace Reg.D5.S3.Analytic.GoldenTomography.FinitePronyFourthMomentRange

open _root_.D5.S3.Analytic.GoldenTomography.FinitePronyFourthMomentRange
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev signature := Reg.Support.SingleDependentReadout.signature
  (Σ _A : ℝ, Σ _B : ℝ, ℝ) (fun _ => ℝ) (fun _ => ℝ)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ ⟨A, B, v⟩ c =>
    A * B * v + (B - A) * c - ((B - A) * v - c) ^ 2 / (A * B - v)) (fun e => nomatch e)

private noncomputable def rejected : Realization signature :=
  realize signature (fun _ ⟨A, B, v⟩ c => A * B * v + (B - A) * c) (fun e => nomatch e)

private def law (R : Realization signature) : Prop :=
  ∀ {A B v c d : ℝ}, 0 < A → 0 < B → 0 < v → v < A * B →
    v * (v / A - A) < c → c < v * (B - v / B) →
    let L := v ^ 2 + c ^ 2 / v
    let U := R.readout () ⟨A, B, v⟩ c
    ((∃ n, HasMoments n A B v c d) ↔ L ≤ d ∧ d < U) ∧
    (∀ n, HasMoments n A B v c d → 2 ≤ n ∧ (n = 2 ↔ d = L)) ∧
    (d = L → HasMoments 2 A B v c d) ∧
    (L < d → d < U → HasMoments 3 A B v c d)

private abbrev arena : Arena := ⟨signature, law⟩

private theorem rejected_law : ¬ law rejected := by
  intro h
  let A : ℝ := 1
  let B : ℝ := 2
  let v : ℝ := 1/2
  let c : ℝ := 1/4
  let d : ℝ := 29/24
  have hA : 0 < A := by norm_num [A]
  have hB : 0 < B := by norm_num [B]
  have hv : 0 < v := by norm_num [v]
  have hgap : v < A * B := by norm_num [v, A, B]
  have hc₁ : v * (v / A - A) < c := by norm_num [v, A, c]
  have hc₂ : c < v * (B - v / B) := by norm_num [v, B, c]
  have hrealization := (h (d := d) hA hB hv hgap hc₁ hc₂).1.mpr
    ⟨by norm_num [d, v, c], by
      change d < A * B * v + (B - A) * c
      norm_num [A, B, v, c, d]⟩
  have hupper := ((finite_prony_fourth_moment_range (d := d) hA hB hv hgap hc₁ hc₂).1.mp
    hrealization).2
  dsimp [A, B, v, c, d] at hupper
  norm_num at hupper

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨⟨1, 2, 1/2⟩, 0, 1/4, ?_⟩
  change (1 : ℝ) * 2 * (1/2) + (2 - 1) * 0 - ((2 - 1) * (1/2) - 0) ^ 2 /
    (1 * 2 - (1/2)) ≠ 1 * 2 * (1/2) + (2 - 1) * (1/4) -
    ((2 - 1) * (1/2) - (1/4)) ^ 2 / (1 * 2 - (1/2))
  norm_num

noncomputable def family : Registration arena (type_of% @finite_prony_fourth_moment_range) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@finite_prony_fourth_moment_range, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity law actual rejected rejected_law
  dependence := dependence

noncomputable def audit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@finite_prony_fourth_moment_range) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.GoldenTomography.FinitePronyFourthMomentRange.finite_prony_fourth_moment_range.__information_unit
  realizationName := `Reg.D5.S3.Analytic.GoldenTomography.FinitePronyFourthMomentRange.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ ⟨A, B, v⟩ c =>
    A * B * v + (B - A) * c - ((B - A) * v - c) ^ 2 / (A * B - v)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.GoldenTomography.FinitePronyFourthMomentRange
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "value"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.GoldenTomography.FinitePronyFourthMomentRange
