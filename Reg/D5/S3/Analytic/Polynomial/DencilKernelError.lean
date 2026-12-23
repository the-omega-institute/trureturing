import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analytic.Polynomial.DencilKernelError
import Reg.Support.SingleDependentReadout
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Source-bound registrations for the integrated remainder and its norm bounds. -/

namespace Reg.D5.S3.Analytic.Polynomial.DencilKernelError

open _root_.D5.S3.Analytic.Polynomial.DencilEndpointMinimum
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (sensitivity)
open LeanInformationAudit Complex Set MeasureTheory intervalIntegral

noncomputable section

namespace Exact

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℝ (fun _ => ℂ) (fun _ => ℂ)

def actual : Realization signature :=
  realize signature (fun _ t r => (t : ℂ) * r) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ {t : ℝ}, 0 < t → t < 1 → ∀ k : ℕ, ∀ {r : ℂ}, 0 ≤ r.re →
    let scale := R.readout () t r
    normalizedBetaError t k r =
      (betaD t k : ℂ) / (1 + r) / (realBetaIntegral ((k : ℝ) + 1 + t) (1 - t) : ℂ) *
        ∫ y : ℝ in 0..1, ((y ^ ((k : ℝ) + t) * (1 - y) ^ (-t) : ℝ) : ℂ) *
          (scale * ∫ a : ℝ in 1..(1 / y), (1 + r * (a : ℂ)) ^ ((t - 1 : ℝ) : ℂ))

private theorem positiveMoment :
    0 < ∫ y : ℝ in 0..1, y ^ ((1 : ℝ) / 2) * (1 - y) ^ ((1 : ℝ) / 2) := by
  apply intervalIntegral.integral_pos zero_lt_one
  · exact ((Real.continuous_rpow_const (by norm_num)).mul
      ((Real.continuous_rpow_const (by norm_num)).comp
        (continuous_const.sub continuous_id))).continuousOn
  · intro y hy
    exact mul_nonneg (Real.rpow_nonneg hy.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hy.2) _)
  · refine ⟨1 / 2, by constructor <;> norm_num, ?_⟩
    positivity

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hbad := h (t := 1 / 2) (by norm_num) (by norm_num) 1 (r := 0) (by simp)
  have hzero := normalizedBetaError_eq_integral (t := 1 / 2) (by norm_num)
    (by norm_num) 1 (r := 0) (by simp)
  simp only [mul_zero, zero_mul, intervalIntegral.integral_zero, mul_zero] at hzero
  let W : ℝ → ℝ := fun y => y ^ ((1 : ℝ) / 2) * (1 - y) ^ ((1 : ℝ) / 2)
  have hInt :
      (∫ y : ℝ in 0..1,
        ((y ^ ((1 : ℝ) + 1 / 2) * (1 - y) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          ((1 / y : ℝ) - 1 : ℝ)) = (∫ y : ℝ in 0..1, W y : ℝ) := by
    rw [← intervalIntegral.integral_ofReal]
    apply integral_congr_Ioo_of_le zero_le_one
    intro y hy
    dsimp only [W]
    rw [← ofReal_mul]
    congr 1
    rw [Real.rpow_add hy.1, Real.rpow_one,
      show (1 / 2 : ℝ) = -(1 / 2) + 1 by ring, Real.rpow_add_one (sub_pos.mpr hy.2).ne']
    field_simp [hy.1.ne']
    norm_num
  simp only [rejected, realize, add_zero, Nat.cast_one, div_one, zero_mul, one_cpow, one_mul,
    intervalIntegral.integral_const, Complex.real_smul, mul_one] at hbad
  rw [hzero, hInt, ← ofReal_div, ← ofReal_mul, ← ofReal_zero, ofReal_inj] at hbad
  have hm : 0 < realBetaIntegral (1 + 1 + 1 / 2) (1 - 1 / 2) := by
    rw [realBetaIntegral_eq_gamma (by norm_num) (by norm_num)]
    exact div_pos (mul_pos (Real.Gamma_pos_of_pos (by norm_num))
      (Real.Gamma_pos_of_pos (by norm_num))) (Real.Gamma_pos_of_pos (by norm_num))
  have hd : 0 < betaD (1 / 2) 1 := by unfold betaD; positivity
  exact (mul_pos (div_pos hd hm) positiveMoment).ne' hbad.symm

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨1, 0, 1, ?_⟩
  norm_num [actual, realize]

def family : Registration arena (type_of% @normalizedBetaError_eq_integral) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@normalizedBetaError_eq_integral, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@normalizedBetaError_eq_integral) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Analytic.Polynomial.DencilKernelError.Exact.unit
  realizationName := `Reg.D5.S3.Analytic.Polynomial.DencilKernelError.Exact.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ t r => (t : ℂ) * r) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Polynomial.DencilKernelError
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "value"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Exact

namespace Pointwise

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℂ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ r => ‖r‖ / ‖1 + r‖) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ {t : ℝ}, 0 < t → t < 1 → ∀ {k : ℕ}, 0 < k → ∀ {r : ℂ}, 0 ≤ r.re →
    let radialFactor := R.readout () () r
    ‖normalizedBetaError t k r‖ ≤ ((1 - t) / (k : ℝ)) * radialFactor

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hbad := h (t := 1 / 2) (by norm_num) (by norm_num) (k := 1) (by norm_num)
    (r := 0) (by simp)
  norm_num [rejected, realize] at hbad
  linarith [norm_nonneg (normalizedBetaError (1 / 2) 1 0)]

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  have h : ‖(1 : ℂ) + 1‖ = 2 := by rw [← Complex.ofReal_one, ← Complex.ofReal_add]; norm_num
  norm_num [actual, realize, h]

def family : Registration arena (type_of% @norm_normalizedBetaError_le) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@norm_normalizedBetaError_le, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@norm_normalizedBetaError_le) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Analytic.Polynomial.DencilKernelError.Pointwise.unit
  realizationName := `Reg.D5.S3.Analytic.Polynomial.DencilKernelError.Pointwise.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ r => ‖r‖ / ‖1 + r‖) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Polynomial.DencilKernelError
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "value"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Pointwise

namespace Radial

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ a => a / (1 + a)) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 3) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ {t : ℝ}, 0 < t → t < 1 → ∀ {k : ℕ}, 0 < k →
    ∀ {r : ℂ}, ‖r‖ = 1 → ∀ {a : ℝ}, 0 ≤ a → a ≤ r.re →
    let e := (1 - t) / (k : ℝ)
    let b := R.readout () () a
    let η := fun s : ℝ => normalizedBetaError t k ((s : ℂ) * r)
    ‖∫ s : ℝ in 0..1, η s‖ ≤ e * (1 / 2 - b / 3) ∧
    ‖∫ s : ℝ in 0..1, (1 - (s : ℂ)) * η s‖ ≤ e * (1 / 6 - b / 12) ∧
    ‖∫ s : ℝ in 0..1, (s : ℂ) * η s‖ ≤ e * (1 / 3 - b / 4)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hbad := (h (t := 1 / 2) (by norm_num) (by norm_num) (k := 1) (by norm_num)
    (r := 1) (by simp) (a := 0) (by norm_num) (by simp)).1
  norm_num [rejected, realize] at hbad
  linarith [norm_nonneg (∫ s : ℝ in 0..1, normalizedBetaError (1 / 2) 1 (s : ℂ))]

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  norm_num [actual, realize]

def family : Registration arena (type_of% @norm_radial_normalizedBetaError_le) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@norm_radial_normalizedBetaError_le, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@norm_radial_normalizedBetaError_le) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Analytic.Polynomial.DencilKernelError.Radial.unit
  realizationName := `Reg.D5.S3.Analytic.Polynomial.DencilKernelError.Radial.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ a => a / (1 + a)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Polynomial.DencilKernelError
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "value"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Radial

end

end Reg.D5.S3.Analytic.Polynomial.DencilKernelError
