/- GID: D5/S3/Geometry/Lorentz/RotatingStringEnergy
   generality: G
   mirror-B: D5/B/S3/Geometry/Lorentz/RotatingStringEnergy
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact excess energy and inertia identity under rotating radial force balance. -/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Real Set intervalIntegral MeasureTheory

namespace D5.S3.Geometry.Lorentz.RotatingStringEnergy

/-- The inverse Lorentz factor on a normalized rotating half-segment. -/
def weight (k x : ℝ) : ℝ := Real.sqrt (1 - k * x ^ 2)

/-- Excess normalized line energy above the constant profile. -/
def energyExcess (k mu : ℝ) (e : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, (e x - mu) / weight k x

/-- Excess normalized radial second moment above the constant profile. -/
def inertiaExcess (k mu : ℝ) (e : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, x ^ 2 * (e x - mu) / weight k x

private theorem radicand_pos {k x : ℝ} (hk₀ : 0 ≤ k) (hk₁ : k < 1)
    (hx : x ∈ Icc 0 1) : 0 < 1 - k * x ^ 2 := by
  have hsquare : x ^ 2 ≤ 1 := by
    nlinarith only [mul_nonneg hx.1 (sub_nonneg.mpr hx.2), hx.2]
  have hproduct := mul_le_mul_of_nonneg_left hsquare hk₀
  nlinarith only [hproduct, hk₁]

private theorem weight_pos {k x : ℝ} (hk₀ : 0 ≤ k) (hk₁ : k < 1)
    (hx : x ∈ Icc 0 1) : 0 < weight k x :=
  Real.sqrt_pos.2 (radicand_pos hk₀ hk₁ hx)

private theorem weight_sq {k x : ℝ} (hk₀ : 0 ≤ k) (hk₁ : k < 1)
    (hx : x ∈ Icc 0 1) : weight k x ^ 2 = 1 - k * x ^ 2 :=
  Real.sq_sqrt (radicand_pos hk₀ hk₁ hx).le

private theorem continuous_weight (k : ℝ) : Continuous (weight k) := by
  unfold weight
  fun_prop

private theorem radial_derivative {k x : ℝ} (hk₀ : 0 ≤ k) (hk₁ : k < 1)
    (hx : x ∈ Icc 0 1) :
    HasDerivAt (fun y : ℝ => y * weight k y) ((1 - 2 * k * x ^ 2) / weight k x) x := by
  have hbase : HasDerivAt (fun y : ℝ => 1 - k * y ^ 2) (-2 * k * x) x := by
    convert (hasDerivAt_const x (1 : ℝ)).sub (((hasDerivAt_id x).pow 2).const_mul k) using 1
    · rfl
    · simp; ring
  have hs : HasDerivAt (weight k) (-k * x / weight k x) x := by
    unfold weight
    convert (Real.hasDerivAt_sqrt (radicand_pos hk₀ hk₁ hx).ne').comp x hbase using 1
    · rfl
    · field_simp
  convert (hasDerivAt_id x).mul hs using 1
  · rfl
  · have hws := weight_sq hk₀ hk₁ hx
    have hw := (weight_pos hk₀ hk₁ hx).ne'
    simp only [id_eq]
    field_simp
    nlinarith only [hws]

/-- Integrating the radial momentum balance against the weighted radius yields
the excess energy identity and characterizes its saturation. -/
theorem excess_identity_and_minimum (k mu : ℝ) (e T : ℝ → ℝ)
    (hk₀ : 0 ≤ k) (hk₁ : k < 1)
    (he : ContinuousOn e (Icc 0 1))
    (hT : ∀ x ∈ Icc 0 1, HasDerivAt T (-k * x * (e x - T x) / (1 - k * x ^ 2)) x)
    (hend : T 1 = mu)
    (hle : ∀ x ∈ Icc 0 1, T x ≤ e x) :
    (∀ x ∈ Icc 0 1, mu ≤ T x ∧ mu ≤ e x) ∧
    0 ≤ energyExcess k mu e ∧ 0 ≤ inertiaExcess k mu e ∧
    energyExcess k mu e - 2 * k * inertiaExcess k mu e =
      (∫ x in (0 : ℝ)..1, weight k x * (e x - T x)) ∧
    (energyExcess k mu e = 2 * k * inertiaExcess k mu e ↔
      ∀ x ∈ Icc 0 1, e x = mu ∧ T x = mu) := by
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have hInterval : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le h01
  have hTc : ContinuousOn T (Icc 0 1) :=
    fun x hx => (hT x hx).continuousAt.continuousWithinAt
  have hanti : AntitoneOn T (Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hTc
    · intro x hx
      exact (hT x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [(hT x hx').deriv]
      apply div_nonpos_of_nonpos_of_nonneg _ (radicand_pos hk₀ hk₁ hx').le
      have hprod := mul_nonneg (mul_nonneg hk₀ hx'.1) (sub_nonneg.mpr (hle x hx'))
      nlinarith only [hprod]
  have hmin (x : ℝ) (hx : x ∈ Icc 0 1) : mu ≤ T x ∧ mu ≤ e x := by
    have h1 : (1 : ℝ) ∈ Icc 0 1 := ⟨h01, le_rfl⟩
    have ht := hanti hx h1 hx.2
    rw [hend] at ht
    exact ⟨ht, ht.trans (hle x hx)⟩
  have hE : 0 ≤ energyExcess k mu e :=
    integral_nonneg h01 (fun x hx =>
      div_nonneg (sub_nonneg.mpr (hmin x hx).2) (weight_pos hk₀ hk₁ hx).le)
  have hI : 0 ≤ inertiaExcess k mu e :=
    integral_nonneg h01 (fun x hx =>
    div_nonneg (mul_nonneg (sq_nonneg x) (sub_nonneg.mpr (hmin x hx).2))
      (weight_pos hk₀ hk₁ hx).le)
  have hden : ContinuousOn (fun x : ℝ => 1 - k * x ^ 2) (Icc 0 1) := by fun_prop
  have hwc := (continuous_weight k).continuousOn (s := Icc (0 : ℝ) 1)
  have hwne (x : ℝ) (hx : x ∈ Icc 0 1) : weight k x ≠ 0 := (weight_pos hk₀ hk₁ hx).ne'
  have hEd : ContinuousOn (fun x => (e x - mu) / weight k x) (Icc 0 1) :=
    (he.sub continuousOn_const).div hwc hwne
  have hId : ContinuousOn (fun x => x ^ 2 * (e x - mu) / weight k x) (Icc 0 1) :=
    ((continuousOn_id.pow 2).mul (he.sub continuousOn_const)).div hwc hwne
  have hUd : ContinuousOn (fun x => (1 - 2 * k * x ^ 2) / weight k x) (Icc 0 1) :=
    (by fun_prop : ContinuousOn (fun x => 1 - 2 * k * x ^ 2) (Icc 0 1)).div hwc hwne
  have hTd : ContinuousOn (fun x => -k * x * (e x - T x) / (1 - k * x ^ 2)) (Icc 0 1) :=
    ((continuousOn_const.mul continuousOn_id).mul (he.sub hTc)).div hden
      (fun x hx => (radicand_pos hk₀ hk₁ hx).ne')
  have hD : ContinuousOn (fun x => weight k x * (e x - T x)) (Icc 0 1) :=
    hwc.mul (he.sub hTc)
  have int_of_cont {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
      IntervalIntegrable f volume 0 1 :=
    (hInterval.symm ▸ hf).intervalIntegrable
  have hprod :
      (∫ x in (0 : ℝ)..1,
        ((1 - 2 * k * x ^ 2) / weight k x) * (T x - mu) +
          (x * weight k x) * (-k * x * (e x - T x) / (1 - k * x ^ 2))) = 0 := by
    have h := intervalIntegral.integral_deriv_mul_eq_sub
      (u := fun x => x * weight k x) (u' := fun x => (1 - 2 * k * x ^ 2) / weight k x)
      (v := fun x => T x - mu) (v' := fun x => -k * x * (e x - T x) / (1 - k * x ^ 2))
      (fun x hx => radial_derivative hk₀ hk₁ (hInterval ▸ hx))
      (fun x hx => (hT x (hInterval ▸ hx)).sub_const mu)
      (int_of_cont hUd) (int_of_cont hTd)
    simpa [hend] using h
  have hprodInt : IntervalIntegrable (fun x =>
      ((1 - 2 * k * x ^ 2) / weight k x) * (T x - mu) +
        (x * weight k x) * (-k * x * (e x - T x) / (1 - k * x ^ 2))) volume 0 1 :=
    int_of_cont ((hUd.mul (hTc.sub continuousOn_const)).add
      ((continuousOn_id.mul hwc).mul hTd))
  have hidentity :
      energyExcess k mu e - 2 * k * inertiaExcess k mu e =
        (∫ x in (0 : ℝ)..1, weight k x * (e x - T x)) := by
    unfold energyExcess inertiaExcess
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (int_of_cont hEd)
      ((int_of_cont hId).const_mul (2 * k))]
    calc
      _ = ∫ x in (0 : ℝ)..1, weight k x * (e x - T x) +
          (((1 - 2 * k * x ^ 2) / weight k x) * (T x - mu) +
            (x * weight k x) * (-k * x * (e x - T x) / (1 - k * x ^ 2))) := by
        apply integral_congr
        intro x hx
        rw [hInterval] at hx
        have hw := hwne x hx
        have hs := weight_sq hk₀ hk₁ hx
        have hd := (radicand_pos hk₀ hk₁ hx).ne'
        have hcancel :
            (x * weight k x) * (-k * x * (e x - T x) / (1 - k * x ^ 2)) =
              -k * x ^ 2 * (e x - T x) / weight k x := by
          rw [← hs]
          field_simp
        change (e x - mu) / weight k x - 2 * k * (x ^ 2 * (e x - mu) / weight k x) =
          weight k x * (e x - T x) +
            (((1 - 2 * k * x ^ 2) / weight k x) * (T x - mu) +
              (x * weight k x) * (-k * x * (e x - T x) / (1 - k * x ^ 2)))
        rw [hcancel]
        field_simp
        linear_combination -(e x - T x) * hs
      _ = _ := by rw [intervalIntegral.integral_add (int_of_cont hD) hprodInt, hprod, add_zero]
  refine ⟨hmin, hE, hI, hidentity, ?_⟩
  constructor
  · intro hsat
    have hzero : (∫ x in (0 : ℝ)..1, weight k x * (e x - T x)) = 0 := by
      rw [← hidentity, hsat, sub_self]
    have hEq (x : ℝ) (hx : x ∈ Icc 0 1) : e x = T x := by
      by_contra hne
      have hpositive := intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 1) hD
        (fun y hy => mul_nonneg (weight_pos hk₀ hk₁ (Ioc_subset_Icc_self hy)).le
          (sub_nonneg.mpr (hle y (Ioc_subset_Icc_self hy))))
        ⟨x, hx, mul_pos (weight_pos hk₀ hk₁ hx)
          (sub_pos.mpr (lt_of_le_of_ne (hle x hx) (Ne.symm hne)))⟩
      linarith only [hpositive, hzero]
    have hmono : MonotoneOn T (Icc 0 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hTc
      · intro x hx
        exact (hT x (interior_subset hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx' := interior_subset hx
        rw [(hT x hx').deriv, hEq x hx']
        simp
    intro x hx
    have h1 : (1 : ℝ) ∈ Icc 0 1 := ⟨h01, le_rfl⟩
    have ht := hmono hx h1 hx.2
    rw [hend] at ht
    have htEq := le_antisymm ht (hmin x hx).1
    exact ⟨(hEq x hx).trans htEq, htEq⟩
  · intro hconstant
    have hzero : (∫ x in (0 : ℝ)..1, weight k x * (e x - T x)) = 0 := by
      calc
        _ = ∫ x in (0 : ℝ)..1, (0 : ℝ) := by
          apply integral_congr
          intro x hx
          rw [hInterval] at hx
          change weight k x * (e x - T x) = 0
          rw [(hconstant x hx).1, (hconstant x hx).2]
          simp
        _ = 0 := by simp
    linarith only [hidentity, hzero]

end D5.S3.Geometry.Lorentz.RotatingStringEnergy
