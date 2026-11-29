import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Analytic.GoldenTomography.FinitePronyMomentCollision

/-! The first separating moment depends on the grid step at fixed order. -/

set_option autoImplicit false

namespace Reg.D5.S3.Analytic.GoldenTomography.FinitePronyMomentCollision

open _root_.D5.S3.Analytic.GoldenTomography.FinitePronyHankelReconstruction
open _root_.D5.S3.Analytic.GoldenTomography.FinitePronyMomentCollision
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev signature :=
  Reg.Support.SingleDependentReadout.signature ℕ (fun _ => ℚ) (fun _ => ℚ)

private def actual : Realization signature :=
  realize signature (fun _ m h => (↑(2 * m + 1).factorial : ℚ) * h ^ (2 * m + 1) / 2 ^ (2 * m))
    (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def law (R : Realization signature) : Prop :=
  ∀ (m : ℕ) {h : ℚ}, 0 < h → (↑(2 * m + 1 : ℕ) : ℚ) * h < 1 →
    ∃ x y u v : Fin (m + 1) → ℚ,
      Function.Injective x ∧ Function.Injective y ∧
      (∀ i j, x i ≠ y j) ∧
      (∀ i, x i ∈ Set.Ico (0 : ℚ) 1 ∧ y i ∈ Set.Ico (0 : ℚ) 1) ∧
      (∀ i, 0 < u i ∧ 0 < v i) ∧ pronyMoment x u 0 = 1 ∧ pronyMoment y v 0 = 1 ∧
      (∀ k < 2 * m + 1, pronyMoment x u k = pronyMoment y v k) ∧
      pronyMoment y v (2 * m + 1) - pronyMoment x u (2 * m + 1) = R.readout () m h

private abbrev arena : Arena := ⟨signature, law⟩

private theorem rejected_law : ¬ law rejected := by
  intro hr
  obtain ⟨x, y, u, v, _, _, hxy, _, _, hu, hv, _, hg⟩ :=
    hr 0 (h := 1 / 2) (by norm_num) (by norm_num)
  have hu' : u 0 = 1 := by simpa [pronyMoment, Fin.sum_univ_one] using hu
  have hv' : v 0 = 1 := by simpa [pronyMoment, Fin.sum_univ_one] using hv
  change pronyMoment y v 1 - pronyMoment x u 1 = 0 at hg
  have hg' : y 0 - x 0 = 0 := by
    simpa [pronyMoment, Fin.sum_univ_one, hu', hv'] using hg
  exact hxy 0 0 (sub_eq_zero.mp hg').symm

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨0, 1 / 2, 1 / 3, ?_⟩
  change (↑(2 * 0 + 1).factorial : ℚ) * (1 / 2) ^ (2 * 0 + 1) / 2 ^ (2 * 0) ≠
    (↑(2 * 0 + 1).factorial : ℚ) * (1 / 3) ^ (2 * 0 + 1) / 2 ^ (2 * 0)
  norm_num [Nat.factorial]

def family : Registration arena (type_of% @finite_prony_moment_collision) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@finite_prony_moment_collision, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@finite_prony_moment_collision) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.GoldenTomography.FinitePronyMomentCollision.finite_prony_moment_collision.__information_unit
  realizationName := `Reg.D5.S3.Analytic.GoldenTomography.FinitePronyMomentCollision.family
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
    (fun _ m h => (↑(2 * m + 1).factorial : ℚ) * h ^ (2 * m + 1) / 2 ^ (2 * m))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.GoldenTomography.FinitePronyMomentCollision
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "arg", "body",
        "arg", "body", "arg", "body", "arg", "arg", "arg", "arg", "arg", "arg", "arg",
        "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.GoldenTomography.FinitePronyMomentCollision
