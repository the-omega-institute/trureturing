/- GID: D5/S3/Geometry/Lorentz/ThreeEmitterQuadrupole
   generality: G
   mirror-B: D5/B/S3/Geometry/Lorentz/ThreeEmitterQuadrupole
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Quartic dark-rate limit for three equal quadrupole emitters. -/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Real Set Filter intervalIntegral
open scoped Topology

namespace D5.S3.Geometry.Lorentz.ThreeEmitterQuadrupole

/-- The normalized angular TT weight for the axial helicity-two transition. -/
def weight (x : ℝ) : ℝ := (5 / 32) * (1 + 6 * x ^ 2 + x ^ 4)

/-- Weighted angular average over the emission interval. -/
def average (f : ℝ → ℝ) : ℝ :=
  ∫ x in (-1 : ℝ)..1, weight x * f x

/-- The real overlap as a function of dimensionless separation. -/
def overlap (y : ℝ) : ℝ := average (fun x => cos (y * x))

/-- The determinant of the even sector of the symmetric three-emitter matrix. -/
def determinant (y : ℝ) : ℝ := 1 + overlap (2 * y) - 2 * overlap y ^ 2

/-- Odd-sector rate of the dimensionless matrix. -/
def oddRate (y : ℝ) : ℝ := 1 - overlap (2 * y)

/-- Even-sector smaller rate, evaluated with the determinant and larger root. -/
def evenRate (y : ℝ) : ℝ :=
  2 * determinant y / (2 + overlap (2 * y) + sqrt (overlap (2 * y) ^ 2 + 8 * overlap y ^ 2))

/-- Minimum of the odd and even smaller rates. -/
def minRate (y : ℝ) : ℝ := min (oddRate y) (evenRate y)

private theorem continuous_weight : Continuous weight := by
  unfold weight
  fun_prop

private theorem weight_nonneg (x : ℝ) : 0 ≤ weight x := by
  unfold weight
  positivity

private theorem avg_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    average (fun x => f x + g x) = average f + average g := by
  unfold average
  simp_rw [mul_add]
  exact integral_add ((continuous_weight.mul hf).intervalIntegrable _ _)
    ((continuous_weight.mul hg).intervalIntegrable _ _)

private theorem avg_sub {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    average (fun x => f x - g x) = average f - average g := by
  unfold average
  simp_rw [mul_sub]
  exact integral_sub ((continuous_weight.mul hf).intervalIntegrable _ _)
    ((continuous_weight.mul hg).intervalIntegrable _ _)

private theorem avg_scale (s : ℝ) (f : ℝ → ℝ) :
    average (fun x => s * f x) = s * average f := by
  unfold average
  simp_rw [mul_left_comm (weight _) s]
  exact integral_const_mul _ _

private theorem avg_mono {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x ∈ Icc (-1 : ℝ) 1, f x ≤ g x) :
    average f ≤ average g := by
  unfold average
  exact integral_mono_on (by norm_num) ((continuous_weight.mul hf).intervalIntegrable _ _)
    ((continuous_weight.mul hg).intervalIntegrable _ _)
    (fun x hx => mul_le_mul_of_nonneg_left (h x hx) (weight_nonneg x))

private theorem moment (n : ℕ) :
    average (fun x => x ^ n) = (5 / 32) *
      (((1 : ℝ) ^ (n + 1) - (-1) ^ (n + 1)) / (n + 1) +
        6 * (((1 : ℝ) ^ (n + 3) - (-1) ^ (n + 3)) / (n + 3)) +
        (((1 : ℝ) ^ (n + 5) - (-1) ^ (n + 5)) / (n + 5))) := by
  unfold average weight
  simp_rw [show ∀ x : ℝ, (5 / 32) * (1 + 6 * x ^ 2 + x ^ 4) * x ^ n =
      (5 / 32) * (x ^ n + 6 * x ^ (n + 2) + x ^ (n + 4)) by
    intro x
    simp only [pow_add]
    ring]
  rw [integral_const_mul,
    integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_const_mul, integral_pow, integral_pow, integral_pow]
  simp only [Nat.cast_add, Nat.cast_ofNat]
  congr 1
  ring

private theorem avg_one : average (fun _ => (1 : ℝ)) = 1 := by
  simpa using (show average (fun x : ℝ => x ^ (0 : ℕ)) = 1 from by
    rw [moment]
    norm_num)

private theorem avg_const (a : ℝ) : average (fun _ => a) = a := by
  simpa [avg_one] using avg_scale a (fun _ => 1)

private theorem moment_two : average (fun x => x ^ 2) = 11 / 21 := by
  rw [moment]
  norm_num

private theorem moment_four : average (fun x => x ^ 4) = 23 / 63 := by
  rw [moment]
  norm_num

private def quotient (y x : ℝ) := (cos (y * x) - 1) / y ^ 2

private def quadratic (x : ℝ) := -x ^ 2 / 2

private theorem pointwise {y x : ℝ} (hy : y ≠ 0) (hy₁ : |y| ≤ 1)
    (hx : x ∈ Icc (-1 : ℝ) 1) :
    -(1 / 2 : ℝ) ≤ quotient y x ∧ quotient y x ≤ 0 ∧
    -(1 / 2 : ℝ) ≤ quadratic x ∧ quadratic x ≤ 0 ∧
    |quotient y x - quadratic x| ≤ (5 / 96) * y ^ 2 := by
  have hy₂ : 0 < y ^ 2 := sq_pos_of_ne_zero hy
  have hx₁ : |x| ≤ 1 := abs_le.mpr hx
  have hp : |y * x| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hx₁ (abs_nonneg y)).trans (by simpa using hy₁)
  have hx₂ : x ^ 2 ≤ 1 := by
    nlinarith only [sq_abs x, mul_nonneg (abs_nonneg x) (sub_nonneg.mpr hx₁), hx₁]
  have hl : -x ^ 2 / 2 ≤ quotient y x := by
    unfold quotient
    apply (le_div_iff₀ hy₂).mpr
    have h := one_sub_sq_div_two_le_cos (x := y * x)
    ring_nf at h ⊢
    linarith
  have hu : quotient y x ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (cos_le_one _)) hy₂.le
  refine ⟨?_, hu, ?_, ?_, ?_⟩
  · exact (by linarith : -(1 / 2 : ℝ) ≤ -x ^ 2 / 2).trans hl
  · unfold quadratic
    linarith
  · unfold quadratic
    nlinarith only [sq_nonneg x]
  · have ha : |x| ^ 4 ≤ 1 := by
      exact (pow_le_pow_left₀ (abs_nonneg x) hx₁ 4).trans_eq (by norm_num)
    have hb : |y| ^ 4 * |x| ^ 4 ≤ y ^ 4 := by
      calc
        _ ≤ |y| ^ 4 * 1 := mul_le_mul_of_nonneg_left ha (pow_nonneg (abs_nonneg y) 4)
        _ = y ^ 4 := by
          rw [mul_one, show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq_abs, ← pow_mul]
    have he' : |cos (y * x) - (1 - (y * x) ^ 2 / 2)| ≤ y ^ 4 * (5 / 96) :=
      (cos_bound hp).trans (by
        rw [abs_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right hb (by norm_num))
    unfold quadratic quotient
    rw [show (cos (y*x)-1)/y^2 - -(x^2)/2 =
      (cos (y*x)-(1-(y*x)^2/2))/y^2 by field_simp; ring,
      abs_div, abs_of_pos hy₂]
    apply (div_le_iff₀ hy₂).mpr
    convert he' using 1
    ring

private theorem average_bounds {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ x ∈ Icc (-1 : ℝ) 1, -(1 / 2 : ℝ) ≤ f x ∧ f x ≤ 0) :
    -(1 / 2 : ℝ) ≤ average f ∧ average f ≤ 0 := by
  constructor
  · rw [← avg_const (-(1 / 2 : ℝ))]
    apply avg_mono continuous_const hf
    exact fun x hx => (h x hx).1
  · rw [← avg_const (0 : ℝ)]
    apply avg_mono hf continuous_const
    exact fun x hx => (h x hx).2

private theorem average_close {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {C : ℝ} (h : ∀ x ∈ Icc (-1 : ℝ) 1, |f x - g x| ≤ C) :
    |average f - average g| ≤ C := by
  rw [← avg_sub hf hg]
  apply abs_le.mpr
  constructor
  · rw [← avg_const (-C)]
    apply avg_mono continuous_const (hf.sub hg)
    intro x hx
    exact (abs_le.mp (h x hx)).1
  · rw [← avg_const C]
    apply avg_mono (hf.sub hg) continuous_const
    intro x hx
    exact (abs_le.mp (h x hx)).2

private theorem square_close {a b C : ℝ}
    (ha : -(1 / 2 : ℝ) ≤ a ∧ a ≤ 0) (hb : -(1 / 2 : ℝ) ≤ b ∧ b ≤ 0)
    (h : |a - b| ≤ C) : |a ^ 2 - b ^ 2| ≤ C := by
  rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring, abs_mul]
  have hab : |a + b| ≤ 1 := abs_le.mpr ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩
  calc
    _ ≤ |a - b| * 1 := mul_le_mul_of_nonneg_left hab (abs_nonneg _)
    _ ≤ C := by simpa using h

private theorem overlap_expansion (y : ℝ) (hy : y ≠ 0) :
    overlap y = 1 + y ^ 2 * average (quotient y) ∧
    overlap (2 * y) =
      1 + 4 * y ^ 2 * average (quotient y) +
        2 * y ^ 4 * average (fun x => quotient y x ^ 2) := by
  have hq : Continuous (quotient y) := by unfold quotient; fun_prop
  have hA : overlap y = 1 + y ^ 2 * average (quotient y) := by
    unfold overlap
    have h : (fun x => cos (y * x)) = (fun x => 1 + y ^ 2 * quotient y x) := by
      funext x
      unfold quotient
      field_simp
      ring
    rw [h, avg_add (f := fun _ => 1) (g := fun x => y ^ 2 * quotient y x)
      continuous_const (continuous_const.mul hq), avg_one, avg_scale]
  have hB : overlap (2 * y) =
      1 + 4 * y ^ 2 * average (quotient y) + 2 * y ^ 4 * average (fun x => quotient y x ^ 2) := by
    unfold overlap
    have h : (fun x => cos ((2 * y) * x)) =
        (fun x => (1 + 4 * y ^ 2 * quotient y x) + 2 * y ^ 4 * quotient y x ^ 2) := by
      funext x
      rw [show (2 * y) * x = 2 * (y*x) by ring, cos_two_mul]
      unfold quotient
      field_simp
      ring
    rw [h, avg_add (f := fun x => 1 + 4 * y ^ 2 * quotient y x)
      (g := fun x => 2 * y ^ 4 * quotient y x ^ 2)
      (continuous_const.add (continuous_const.mul hq)) (continuous_const.mul (hq.pow 2)),
      avg_add (f := fun _ => 1) (g := fun x => 4 * y ^ 2 * quotient y x)
        continuous_const (continuous_const.mul hq), avg_one, avg_scale, avg_scale]
  exact ⟨hA, hB⟩

private theorem determinant_variance (y : ℝ) (hy : y ≠ 0) :
    determinant y / y ^ 4 =
      2 * (average (fun x => quotient y x ^ 2) - average (quotient y) ^ 2) := by
  obtain ⟨hA, hB⟩ := overlap_expansion y hy
  unfold determinant
  rw [hA, hB]
  field_simp
  ring

private theorem average_quadratic : average quadratic = -11 / 42 := by
  change average (fun x => -x^2/2) = _
  rw [show (fun x : ℝ => -x ^ 2 / 2) = (fun x => (-1 / 2) * x ^ 2) by funext x; ring,
      avg_scale, moment_two]
  norm_num

private theorem average_quadratic_sq : average (fun x => quadratic x ^ 2) = 23 / 252 := by
  rw [show (fun x => quadratic x ^ 2) = (fun x => (1 / 4) * x ^ 4) by
      funext x
      unfold quadratic
      ring, avg_scale, moment_four]
  norm_num

private theorem determinant_error (y : ℝ) (hy : y ≠ 0) (hy₁ : |y| ≤ 1) :
    |determinant y / y ^ 4 - 20 / 441| ≤ (5 / 24) * y ^ 2 := by
  have hf : Continuous (quotient y) := by unfold quotient; fun_prop
  have hg : Continuous quadratic := by unfold quadratic; fun_prop
  have hfB : -(1 / 2 : ℝ) ≤ average (quotient y) ∧ average (quotient y) ≤ 0 :=
    average_bounds hf (fun x hx => ⟨(pointwise hy hy₁ hx).1, (pointwise hy hy₁ hx).2.1⟩)
  have hgB : -(1 / 2 : ℝ) ≤ average quadratic ∧ average quadratic ≤ 0 :=
    average_bounds hg (fun x hx => ⟨(pointwise hy hy₁ hx).2.2.1, (pointwise hy hy₁ hx).2.2.2.1⟩)
  have hd := average_close hf hg (fun x hx => (pointwise hy hy₁ hx).2.2.2.2)
  have hd₂ := square_close hfB hgB hd
  have hD := average_close (hf.pow 2) (hg.pow 2) (fun x hx =>
    square_close ⟨(pointwise hy hy₁ hx).1, (pointwise hy hy₁ hx).2.1⟩
      ⟨(pointwise hy hy₁ hx).2.2.1, (pointwise hy hy₁ hx).2.2.2.1⟩
      (pointwise hy hy₁ hx).2.2.2.2)
  rw [determinant_variance y hy]
  change |average (fun x => quotient y x ^ 2) - average (fun x => quadratic x ^ 2)| ≤
    (5 / 96) * y ^ 2 at hD
  rw [abs_le] at hd₂ hD ⊢
  rw [average_quadratic] at hd₂
  rw [average_quadratic_sq] at hD
  constructor <;> nlinarith only [hd₂.1, hd₂.2, hD.1, hD.2]

private theorem eventually_small :
    ∀ᶠ y : ℝ in 𝓝[≠] (0 : ℝ), y ≠ 0 ∧ |y| ≤ 1 := by
  have hAbs : Tendsto abs (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa only [abs_zero] using
      (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hlt := hAbs.eventually_lt
    (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[≠] (0 : ℝ)) (𝓝 1))
    zero_lt_one
  filter_upwards [self_mem_nhdsWithin, hlt] with y hy hlt'
  exact ⟨hy, hlt'.le⟩

private theorem limit_from_error {f : ℝ → ℝ} {c C : ℝ}
    (h : ∀ y : ℝ, y ≠ 0 → |y| ≤ 1 → |f y - c| ≤ C * y ^ 2) :
    Tendsto f (𝓝[≠] (0 : ℝ)) (𝓝 c) := by
  have hlow : Tendsto (fun y : ℝ => c - C * y ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 c) := by
    have hc : ContinuousAt (fun y : ℝ => c - C * y ^ 2) 0 := by fun_prop
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hup : Tendsto (fun y : ℝ => c + C * y ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 c) := by
    have hc : ContinuousAt (fun y : ℝ => c + C * y ^ 2) 0 := by fun_prop
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  apply hlow.squeeze' hup
  · filter_upwards [eventually_small] with y hy
    exact sub_le_iff_le_add'.mpr (by linarith [(abs_le.mp (h y hy.1 hy.2)).1])
  · filter_upwards [eventually_small] with y hy
    linarith [(abs_le.mp (h y hy.1 hy.2)).2]

private theorem quotient_limits :
    Tendsto (fun y => average (quotient y)) (𝓝[≠] (0 : ℝ)) (𝓝 (-11/42)) ∧
    Tendsto (fun y => average (fun x => quotient y x ^ 2)) (𝓝[≠] (0 : ℝ)) (𝓝 (23/252)) := by
  constructor
  · apply limit_from_error (C := 5/96)
    intro y hy hsmall
    have hf : Continuous (quotient y) := by unfold quotient; fun_prop
    have hg : Continuous quadratic := by unfold quadratic; fun_prop
    simpa only [average_quadratic] using
      average_close hf hg (fun x hx => (pointwise hy hsmall hx).2.2.2.2)
  · apply limit_from_error (C := 5/96)
    intro y hy hsmall
    have hf : Continuous (quotient y) := by unfold quotient; fun_prop
    have hg : Continuous quadratic := by unfold quadratic; fun_prop
    have hD := average_close (hf.pow 2) (hg.pow 2) (fun x hx =>
      square_close ⟨(pointwise hy hsmall hx).1, (pointwise hy hsmall hx).2.1⟩
        ⟨(pointwise hy hsmall hx).2.2.1, (pointwise hy hsmall hx).2.2.2.1⟩
        (pointwise hy hsmall hx).2.2.2.2)
    change |average (fun x => quotient y x ^ 2) - average (fun x => quadratic x ^ 2)| ≤
      (5 / 96) * y ^ 2 at hD
    simpa only [average_quadratic_sq] using hD

private theorem overlap_limits :
    Tendsto overlap (𝓝[≠] (0 : ℝ)) (𝓝 1) ∧
    Tendsto (fun y => overlap (2*y)) (𝓝[≠] (0 : ℝ)) (𝓝 1) ∧
    Tendsto (fun y => oddRate y / y ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 (22/21)) := by
  obtain ⟨hq,hq₂⟩ := quotient_limits
  have hid : Tendsto (fun y : ℝ => y) (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hpow : Tendsto (fun y : ℝ => y ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    simpa using hid.pow 2
  have hpow₄ : Tendsto (fun y : ℝ => y ^ 4) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    simpa using hid.pow 4
  have hu : Tendsto (fun y => 1 + y ^ 2 * average (quotient y))
      (𝓝[≠] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
    simpa using (tendsto_const_nhds.add (hpow.mul hq))
  have hv : Tendsto (fun y => 1 + 4 * y ^ 2 * average (quotient y) +
        2 * y ^ 4 * average (fun x => quotient y x ^ 2)) (𝓝[≠] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
    simpa using ((tendsto_const_nhds.add ((hpow.const_mul 4).mul hq)).add
      ((hpow₄.const_mul 2).mul hq₂))
  have hw : Tendsto (fun y => -4 * average (quotient y) -
        2 * y ^ 2 * average (fun x => quotient y x ^ 2))
      (𝓝[≠] (0 : ℝ)) (𝓝 (22 / 21 : ℝ)) := by
    convert (hq.const_mul (-4)).sub ((hpow.const_mul 2).mul hq₂) using 1
    norm_num
  refine ⟨hu.congr' ?_, hv.congr' ?_, hw.congr' ?_⟩
  · filter_upwards [eventually_small] with y hy
    exact (overlap_expansion y hy.1).1.symm
  · filter_upwards [eventually_small] with y hy
    exact (overlap_expansion y hy.1).2.symm
  · filter_upwards [eventually_small] with y hy
    unfold oddRate
    rw [(overlap_expansion y hy.1).2]
    field_simp [hy.1]
    ring

/-- Uniform determinant remainder and the exact quartic coefficient of the
smallest rate of the three-emitter spectral matrix. -/
theorem min_rate_quartic :
    (∀ y : ℝ, y ≠ 0 → |y| ≤ 1 →
      |determinant y / y ^ 4 - 20 / 441| ≤ (5 / 24) * y ^ 2) ∧
    Tendsto (fun y => determinant y / y ^ 4) (𝓝[≠] (0 : ℝ)) (𝓝 (20 / 441)) ∧
    Tendsto (fun y => minRate y / y ^ 4) (𝓝[≠] (0 : ℝ)) (𝓝 (20 / 1323)) := by
  have hd : Tendsto (fun y => determinant y / y ^ 4) (𝓝[≠] (0 : ℝ)) (𝓝 (20 / 441)) :=
    limit_from_error determinant_error
  obtain ⟨ha,hb,ho⟩ := overlap_limits
  have hsq : Tendsto (fun y => overlap (2*y) ^ 2 + 8 * overlap y ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 (9 : ℝ)) := by
    convert (hb.pow 2).add ((ha.pow 2).const_mul 8) using 1
    norm_num
  have hsqrt : Tendsto (fun y => sqrt (overlap (2*y) ^ 2 + 8 * overlap y ^ 2))
      (𝓝[≠] (0 : ℝ)) (𝓝 (3 : ℝ)) := by
    have h3 : sqrt (9 : ℝ) = 3 := by
      convert Real.sqrt_sq (by norm_num : 0 ≤ (3 : ℝ)) using 1
      norm_num
    have ht := (Real.continuous_sqrt.continuousAt (x := (9 : ℝ))).tendsto.comp hsq
    rw [h3] at ht
    exact ht
  have hden : Tendsto (fun y => 2 + overlap (2*y) +
        sqrt (overlap (2*y) ^ 2 + 8 * overlap y ^ 2))
      (𝓝[≠] (0 : ℝ)) (𝓝 (6 : ℝ)) := by
    convert ((tendsto_const_nhds.add hb).add hsqrt) using 1
    norm_num
  have he : Tendsto (fun y => evenRate y / y ^ 4)
      (𝓝[≠] (0 : ℝ)) (𝓝 (20 / 1323)) := by
    have hlim := (hd.const_mul 2).div hden (by norm_num)
    have hl : Tendsto (fun y => (2 * (determinant y / y ^ 4)) /
        (2 + overlap (2*y) + sqrt (overlap (2*y) ^ 2 + 8 * overlap y ^ 2)))
        (𝓝[≠] (0 : ℝ)) (𝓝 (20 / 1323)) := by
      convert hlim using 1
      norm_num
    apply hl.congr
    intro y
    unfold evenRate
    ring
  have hid : Tendsto (fun y : ℝ => y) (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hpow : Tendsto (fun y : ℝ => y ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    simpa using hid.pow 2
  have hsmall : Tendsto (fun y => evenRate y / y ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have ht : Tendsto (fun y => y ^ 2 * (evenRate y / y ^ 4))
        (𝓝[≠] (0 : ℝ)) (𝓝 0) := by simpa using hpow.mul he
    apply ht.congr'
    filter_upwards [eventually_small] with y hy
    field_simp [hy.1]
  have hlt := hsmall.eventually_lt ho (by norm_num : (0 : ℝ) < 22 / 21)
  refine ⟨determinant_error, hd, he.congr' ?_⟩
  filter_upwards [eventually_small, hlt] with y hy h
  have hle : evenRate y ≤ oddRate y :=
    le_of_lt ((div_lt_div_iff_of_pos_right (sq_pos_of_ne_zero hy.1)).mp h)
  simp [minRate, min_eq_right hle]

end D5.S3.Geometry.Lorentz.ThreeEmitterQuadrupole
