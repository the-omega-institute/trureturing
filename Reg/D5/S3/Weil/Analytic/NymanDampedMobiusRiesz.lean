import D5.S3.Weil.Analytic.NymanDampedMobiusRiesz
import D5.S3.Zeros.GRH
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The estimate observes the decay factor on the shifted vertical line. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Weil.Analytic.NymanDampedMobiusRiesz

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Weil.Analytic.NymanDampedMobiusRiesz (weighted_mobius_error)
open LeanInformationAudit Complex
open scoped ArithmeticFunction.Moebius

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℝ (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ b x => x ^ (-b)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law R := (∀ w : ℂ, 1 / 2 < w.re → w ≠ 1 → riemannZeta w ≠ 0) →
    ∀ {e b δ : ℝ}, 0 < e → e < 1 / 2 → 0 < b → b < e → 0 < δ →
      ∃ C : ℝ, 0 < C ∧ ∀ x t : ℝ, 1 ≤ x →
        let s : ℂ := ((1 / 2 + e : ℝ) : ℂ) + (t : ℂ) * I
        ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((μ n : ℂ) / (n : ℂ) ^ s) *
          (1 - (n : ℂ) / (x : ℂ))) - (riemannZeta s)⁻¹‖ ≤
          C * R.readout () b x * (1 + |t|) ^ δ

private theorem zero_free_right (w : ℂ) (hw : 1 / 2 < w.re) (hpole : w ≠ 1) :
    riemannZeta w ≠ 0 := by
  intro hz
  have hn : ¬ ∃ n : ℕ, w = -2 * (n + 1) := by
    rintro ⟨n, h⟩
    have hr := congrArg Complex.re h
    simp at hr
    have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  exact (ne_of_gt hw) (riemannHypothesis w hz hn hpole)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨C, hC, h⟩ := h zero_free_right
    (e := 1 / 8) (b := 1 / 16) (δ := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hcase := h 1 0 le_rfl
  have hbound : 0 ≤ C * (-1 : ℝ) * (1 + |(0 : ℝ)|) ^ (1 / 2 : ℝ) :=
    (norm_nonneg _).trans hcase
  simp at hbound
  linarith

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨1 / 16, 2, 3, ?_⟩
  change (2 : ℝ) ^ (-(1 / 16 : ℝ)) ≠ (3 : ℝ) ^ (-(1 / 16 : ℝ))
  exact ne_of_gt (Real.rpow_lt_rpow_of_neg (by norm_num) (by norm_num) (by norm_num))

def family : Registration arena (type_of% @weighted_mobius_error) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@weighted_mobius_error, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@weighted_mobius_error) (Realization signature) Unit Unit where
  unitName := `D5.S3.Weil.Analytic.NymanDampedMobiusRiesz.weighted_mobius_error.audit
  realizationName := `Reg.D5.S3.Weil.Analytic.NymanDampedMobiusRiesz.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ b x => x ^ (-b)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.Analytic.NymanDampedMobiusRiesz
    definition := none
    coordinates := #[2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "body", "body", "body", "body", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Weil.Analytic.NymanDampedMobiusRiesz
