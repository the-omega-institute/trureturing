import D5.S3.Quantum.Analysis.NullConeGravity.ExponentialVolterraRenewal
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Tactic.NormNum

/-! Source-equivalent registration for the Volterra resolvent. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Quantum.Analysis.NullConeGravity.ExponentialVolterraRenewal

open _root_.D5.S3.Quantum.Analysis.NullConeGravity.ExponentialVolterraRenewal
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit MeasureTheory

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature ℝ
    (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ x y => resolventAt x y) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    ∀ x : ℝ,
      let observe := R.readout () x
      observe 0 = kernel x + (∫ y in 0..x, kernel y * observe y) ∧
      Real.exp (-(1 / 4 : ℝ) * x) + (∫ y in 0..x, observe y * Real.exp (-(1 / 4 : ℝ) * y)) =
        3 / 4 + 1 / 4 * Real.exp (-x) ∧
      Real.exp (-(3 / 4 : ℝ) * x) + (∫ y in 0..x, observe y * Real.exp (-(3 / 4 : ℝ) * y)) =
        1 / 4 + 3 / 4 * Real.exp (-x) ∧
      Real.exp (-(7 / 4 : ℝ) * x) + (∫ y in 0..x, observe y * Real.exp (-(7 / 4 : ℝ) * y)) =
        3 / 28 - 1 / 4 * Real.exp (-x) + 8 / 7 * Real.exp (-(7 / 4 : ℝ) * x)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have htest := (h 1).1
  change (0 : ℝ) = kernel 1 + (∫ y in (0 : ℝ)..1, kernel y * 0) at htest
  simp only [mul_zero, intervalIntegral.integral_zero, add_zero] at htest
  have hpos : 0 < kernel 1 := by
    unfold kernel
    exact mul_pos (by norm_num) (sub_pos.mpr (Real.exp_lt_exp.mpr (by norm_num)))
  exact (ne_of_gt hpos) htest.symm

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨1, 0, 1, ?_⟩
  change resolventAt 1 0 ≠ resolventAt 1 1
  have hlt : Real.exp (-(1 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  unfold resolventAt
  rw [sub_zero, sub_self, neg_zero, Real.exp_zero, sub_self, mul_zero]
  exact ne_of_gt (mul_pos (by norm_num) (sub_pos.mpr hlt))

def source : Registration arena (type_of% @renewal_and_responses) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨renewal_and_responses, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

set_option linter.style.longLine false in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@renewal_and_responses) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Analysis.NullConeGravity.ExponentialVolterraRenewal.renewal_and_responses.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Analysis.NullConeGravity.ExponentialVolterraRenewal.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ x y => resolventAt x y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.NullConeGravity.ExponentialVolterraRenewal
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Analysis.NullConeGravity.ExponentialVolterraRenewal
