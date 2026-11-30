import D5.S3.Weil.Analytic.NymanRieszMellinError
import D5.S3.Zeros.GRH
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The squared error bound observes the cutoff power X^(-2b). -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Weil.Analytic.NymanRieszMellinError

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Weil.Analytic.NymanRieszMellinError (riesz_mellin_error)
open Complex LeanInformationAudit MeasureTheory
open scoped ArithmeticFunction.Moebius

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℝ (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ b X => X ^ (-2 * b)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law R := (∀ z : ℂ, 1 / 2 < z.re → z ≠ 1 → riemannZeta z ≠ 0) →
    ∀ {e b : ℝ}, e ≤ 1 / 4 → 0 < b → b < e →
      ∃ K : ℝ, 0 < K ∧ ∀ X : ℝ, 1 ≤ X →
        let sq := fun t : ℝ =>
          let sMinus : ℂ := ((1 / 2 - e : ℝ) : ℂ) + (t : ℂ) * I
          let sPlus : ℂ := ((1 / 2 + e : ℝ) : ℂ) + (t : ℂ) * I
          let cutoff := ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ((μ n : ℂ) / (n : ℂ) ^ sPlus) *
            (1 - (n : ℂ) / (X : ℂ))
          ‖(riemannZeta sMinus / sMinus) * (cutoff - (riemannZeta sPlus)⁻¹)‖ ^ 2
        Integrable sq ∧ (∫ t : ℝ, sq t) ≤ K * R.readout () b X

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hzero (z : ℂ) (hz : 1 / 2 < z.re) (hpole : z ≠ 1) : riemannZeta z ≠ 0 := by
    intro hzeta
    have htrivial : ¬ ∃ n : ℕ, z = -2 * (n + 1) := by
      rintro ⟨n, rfl⟩
      simp at hz
      linarith [Nat.cast_nonneg (R := ℝ) n]
    exact (ne_of_gt hz) (riemannHypothesis z hzeta htrivial hpole)
  obtain ⟨K, hK, hbound⟩ := h hzero (e := 1 / 4) (b := 1 / 8)
    le_rfl (by norm_num) (by norm_num)
  have hcase := (hbound 1 le_rfl).2
  have hnonneg : 0 ≤ _ := (integral_nonneg fun _ => sq_nonneg _).trans hcase
  change 0 ≤ K * (-1) at hnonneg
  linarith

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨1 / 8, 2, 3, ?_⟩
  change (2 : ℝ) ^ (-2 * (1 / 8 : ℝ)) ≠ (3 : ℝ) ^ (-2 * (1 / 8 : ℝ))
  exact ne_of_gt (Real.rpow_lt_rpow_of_neg (by norm_num) (by norm_num) (by norm_num))

def family : Registration arena (type_of% @riesz_mellin_error) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@riesz_mellin_error, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@riesz_mellin_error) (Realization signature) Unit Unit where
  unitName := `D5.S3.Weil.Analytic.NymanRieszMellinError.riesz_mellin_error.audit
  realizationName := `Reg.D5.S3.Weil.Analytic.NymanRieszMellinError.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ b X => X ^ (-2 * b)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.Analytic.NymanRieszMellinError
    definition := none
    coordinates := #[2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "body",
        "arg", "body", "body", "body", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Weil.Analytic.NymanRieszMellinError
