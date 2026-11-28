import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Analytic.GoldenTomography.FinitePronyTailTolerance
import Mathlib.Tactic.NormNum

/-! The first positive-order gap changes with the added pole at a fixed weight. -/

set_option autoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.GoldenTomography.FinitePronyTailTolerance

open _root_.D5.S3.Analytic.GoldenTomography.FinitePronyHankelReconstruction
open _root_.D5.S3.Analytic.GoldenTomography.FinitePronyTailTolerance
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev signature :=
  Reg.Support.SingleDependentReadout.signature ℝ (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ w q => w * q) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def law (R : Realization signature) : Prop :=
  ∀ {m : ℕ} (nodes weights : Fin m → ℝ) {w q ε : ℝ}, 0 ≤ q → q ≤ 1 → 0 ≤ w →
    ((∃ y : ℕ → ℝ, ∀ k : ℕ,
      |y k - pronyMoment nodes weights (k + 1)| ≤ ε ∧
      |y k - pronyMoment (Fin.cons q nodes) (Fin.cons w weights) (k + 1)| ≤ ε) ↔
    R.readout () w q ≤ 2 * ε)

private abbrev arena : Arena := ⟨signature, law⟩

private theorem rejected_law : ¬ law rejected := by
  intro h
  let nodes : Fin 1 → ℝ := fun _ => 0
  let weights : Fin 1 → ℝ := fun _ => 1
  have hFalse := (h nodes weights (w := 1) (q := 1) (ε := 0)
    (by norm_num) (by norm_num) (by norm_num)).mpr (by change (0 : ℝ) ≤ 2 * 0; norm_num)
  have hBound := (prony_tail_shared_error_iff nodes weights (w := 1) (q := 1) (ε := 0)
    (by norm_num) (by norm_num) (by norm_num)).mp hFalse
  norm_num at hBound

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨1, 1 / 4, 1 / 8, ?_⟩
  change (1 : ℝ) * (1 / 4) ≠ 1 * (1 / 8)
  norm_num

def family : Registration arena (type_of% @prony_tail_shared_error_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@prony_tail_shared_error_iff, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@prony_tail_shared_error_iff) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.GoldenTomography.FinitePronyTailTolerance.prony_tail_shared_error_iff.__information_unit
  realizationName := `Reg.D5.S3.Analytic.GoldenTomography.FinitePronyTailTolerance.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ w q => w * q) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.GoldenTomography.FinitePronyTailTolerance
    definition := none
    coordinates := #[3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.GoldenTomography.FinitePronyTailTolerance
