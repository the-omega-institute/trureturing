import D5.S3.Quantum.Analysis.NullConeGravity.InfraredVolterraResponse
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Source-equivalent registration for the infrared Volterra response. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Quantum.Analysis.NullConeGravity.InfraredVolterraResponse

open _root_.D5.S3.Quantum.Analysis.NullConeGravity.ExponentialVolterraRenewal
open _root_.D5.S3.Quantum.Analysis.NullConeGravity.InfraredVolterraResponse
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit MeasureTheory Set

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
  Law R := ∀ x : ℝ,
    let observe := R.readout () x
    (Real.exp (-(5 / 4 : ℝ) * x) +
        (∫ y in 0..x, observe y * Real.exp (-(5 / 4 : ℝ) * y)) =
      3 / 20 - 3 / 4 * Real.exp (-x) + 8 / 5 * Real.exp (-(5 / 4 : ℝ) * x)) ∧
    ∀ t : ℝ, 0 < t →
      HasDerivAt (deriv (fun s : ℝ => s ^ (-(1 / 4) : ℝ)))
        ((5 / 16 : ℝ) * t ^ (-(9 / 4) : ℝ)) t ∧
      (8 / 5 : ℝ) * deriv (deriv (fun s : ℝ => s ^ (-(1 / 4) : ℝ))) t =
        (1 / 2 : ℝ) * t ^ (-(9 / 4) : ℝ)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have herased := (h 1).1
  have hactual := (five_quarters_response 1).1
  change Real.exp (-(5 / 4 : ℝ) * 1) +
      (∫ y in (0 : ℝ)..1, (0 : ℝ) * Real.exp (-(5 / 4 : ℝ) * y)) = _ at herased
  simp only [zero_mul, intervalIntegral.integral_zero, add_zero] at herased
  change Real.exp (-(5 / 4 : ℝ) * 1) +
      (∫ y in (0 : ℝ)..1, resolventAt 1 y * Real.exp (-(5 / 4 : ℝ) * y)) = _ at hactual
  have hpos : 0 < ∫ y in (0 : ℝ)..1, resolventAt 1 y * Real.exp (-(5 / 4 : ℝ) * y) := by
    apply intervalIntegral.integral_pos (by norm_num)
    · unfold resolventAt
      fun_prop
    · intro y hy
      exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sub_nonneg.mpr hy.2))))) (Real.exp_pos _).le
    · refine ⟨0, by norm_num, ?_⟩
      exact mul_pos (mul_pos (by norm_num) (sub_pos.mpr
        (Real.exp_lt_one_iff.mpr (by norm_num)))) (Real.exp_pos _)
  linarith

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨1, 0, 1, ?_⟩
  change resolventAt 1 0 ≠ resolventAt 1 1
  have hlt : Real.exp (-(1 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  unfold resolventAt
  rw [sub_zero, sub_self, neg_zero, Real.exp_zero, sub_self, mul_zero]
  exact ne_of_gt (mul_pos (by norm_num) (sub_pos.mpr hlt))

def source : Registration arena (type_of% @five_quarters_response) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨five_quarters_response, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

set_option linter.style.longLine false in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@five_quarters_response) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Analysis.NullConeGravity.InfraredVolterraResponse.five_quarters_response.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Analysis.NullConeGravity.InfraredVolterraResponse.source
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
    owner := `D5.S3.Quantum.Analysis.NullConeGravity.InfraredVolterraResponse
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
end Reg.D5.S3.Quantum.Analysis.NullConeGravity.InfraredVolterraResponse
