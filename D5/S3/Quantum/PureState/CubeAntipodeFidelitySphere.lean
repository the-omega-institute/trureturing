/- GID: D5/S3/Quantum/PureState/CubeAntipodeFidelitySphere
   generality: G
   mirror-B: none(waiver:evidence-not-specified-by-formal-manifest)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Spherical mean and uniform angular expansion of the five-copy antipode fidelity. -/

import D5.S3.Quantum.PureState.CubeAntipodeFidelityPolynomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The loss polynomial in equal-area spherical coordinates and along unit tangent directions. -/

open MeasureTheory Real
open scoped Interval

set_option autoImplicit false

noncomputable section

namespace D5.S3.Quantum.PureState.CubeAntipodeFidelity

private theorem azimuth_moment :
    (∫ θ in (0:ℝ)..(2*π), sin θ ^ 2 * cos θ ^ 2) = π / 4 := by
  rw [integral_sin_sq_mul_cos_sq]
  rw [show 4 * (2 * π) = (8 : ℕ) * π by norm_num; ring, Real.sin_nat_mul_pi]
  simp
  ring

private def pairLat (t : ℝ) := (1-t^2)*t^2 + (1-t^2)^2/8
private def tripleLat (t : ℝ) := (1-t^2)^2*t^2/8

private theorem polar_integral (t : ℝ) :
    (∫ θ in (0:ℝ)..(2*π),
      1 - infidelity ((1-t^2)*cos θ^2) ((1-t^2)*sin θ^2) (t^2)) =
      (2*π) * (5/8 + (7/8)*pairLat t + (9/4)*tripleLat t) := by
  let f (θ : ℝ) := sin θ ^ 2 * cos θ ^ 2
  let a : ℝ := 5/8 + (7/8)*((1-t^2)*t^2)
  let b : ℝ := (7/8)*(1-t^2)^2 + (9/4)*((1-t^2)^2*t^2)
  have hp (θ : ℝ) :
      1 - infidelity ((1-t^2)*cos θ^2) ((1-t^2)*sin θ^2) (t^2) = a + b * f θ := by
    unfold infidelity a b f
    linear_combination (7/8)*(1-t^2)*t^2 * (sin_sq_add_cos_sq θ)
  simp_rw [hp]
  have hf : Continuous f := by unfold f; fun_prop
  have ha : Continuous (fun _ : ℝ => a) := continuous_const
  have hb : Continuous (fun θ : ℝ => b * f θ) := continuous_const.mul hf
  rw [intervalIntegral.integral_add (ha.intervalIntegrable 0 (2*π))
    (hb.intervalIntegrable 0 (2*π)), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul]
  change (2*π-0) • a + b * (∫ θ in (0:ℝ)..(2*π), sin θ ^ 2 * cos θ ^ 2) = _
  rw [azimuth_moment]
  unfold a b pairLat tripleLat
  simp only [smul_eq_mul]
  ring

/-- The fidelity averaged in surface-area coordinates, with height uniform in [-1, 1]
and azimuth uniform in [0, 2π]. -/
theorem uniform_bloch_fidelity_mean :
    (∫ t in (-1:ℝ)..1, ∫ θ in (0:ℝ)..(2*π),
      1 - infidelity ((1-t^2)*cos θ^2) ((1-t^2)*sin θ^2) (t^2)) / (4*π) = 23/28 := by
  simp_rw [polar_integral]
  rw [intervalIntegral.integral_const_mul]
  have he (t : ℝ) : 5/8 + (7/8)*pairLat t + (9/4)*tripleLat t =
       (47:ℝ)/64 + (15/16)*t^2 - (85/64)*t^4 + (9/32)*t^6 := by
    unfold pairLat tripleLat
    ring
  simp_rw [he]
  have h0 : Continuous (fun _ : ℝ => (47:ℝ)/64) := continuous_const
  have h2 : Continuous (fun t : ℝ => (15/16)*t^2) := by fun_prop
  have h4 : Continuous (fun t : ℝ => (85/64)*t^4) := by fun_prop
  have h6 : Continuous (fun t : ℝ => (9/32)*t^6) := by fun_prop
  have houter := intervalIntegral.integral_add (((h0.add h2).sub h4).intervalIntegrable (μ := volume) (-1) 1)
    (h6.intervalIntegrable (μ := volume) (-1) 1)
  have hsub := intervalIntegral.integral_sub ((h0.add h2).intervalIntegrable (μ := volume) (-1) 1)
    (h4.intervalIntegrable (μ := volume) (-1) 1)
  have hadd := intervalIntegral.integral_add (h0.intervalIntegrable (μ := volume) (-1) 1)
    (h2.intervalIntegrable (μ := volume) (-1) 1)
  simp only [Pi.add_apply, Pi.sub_apply] at houter hsub hadd
  rw [houter,hsub,hadd]
  simp only [intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_pow,
    smul_eq_mul]
  norm_num
  field_simp [Real.pi_ne_zero]; ring

private theorem square_deviation {v t θ : ℝ}
    (hv : v^2 = 1/3) (ht : t^2 ≤ 1) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    let d := (v * cos θ + t * sin θ)^2 - 1/3
    let l := 2*v*t*θ
    |d-l| ≤ 3*θ^2 ∧ |l| ≤ 2*θ ∧ |d| ≤ 5*θ := by
  dsimp only
  let d := (v * cos θ + t * sin θ)^2 - 1/3
  let l := 2*v*t*θ
  change |d-l| ≤ 3*θ^2 ∧ |l| ≤ 2*θ ∧ |d| ≤ 5*θ
  have hvs : |v| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (v-1), sq_nonneg (v+1)]
  have hts : |t| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (t-1), sq_nonneg (t+1)]
  have hprod : |v*t| ≤ 1 := by
    rw [abs_mul]
    calc
      |v| * |t| ≤ 1 * 1 := mul_le_mul hvs hts (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hsd : |t^2-v^2| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith only [hv, ht, sq_nonneg t]
  have hsin : sin θ ^ 2 ≤ θ^2 := by
    have hs := abs_sin_le_abs (x := θ)
    rw [abs_of_nonneg hθ₀] at hs
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (sin θ)) hs 2
  have herr := abs_sub_sin_le (2*θ)
  have htwoθ : 0 ≤ 2 * θ := mul_nonneg (by norm_num) hθ₀
  have herr' : |sin (2*θ)-2*θ| ≤ (2*θ)^3/6 := by
    rw [abs_sub_comm]
    simpa only [abs_of_nonneg htwoθ] using herr
  have heq : d-l = (t^2-v^2)*sin θ^2 + (v*t)*(sin (2*θ)-2*θ) := by
    unfold d l
    rw [sin_two_mul]
    linear_combination v^2 * (sin_sq_add_cos_sq θ) + hv
  have hθ₃ : θ^3 ≤ θ^2 := by nlinarith [mul_nonneg (sq_nonneg θ) (sub_nonneg.mpr hθ₁)]
  have hdl : |d-l| ≤ 3 * θ^2 := by
    rw [heq]
    calc
      _ ≤ |(t^2-v^2)*sin θ^2| + |(v*t)*(sin (2*θ)-2*θ)| := abs_add_le _ _
      _ ≤ 1 * θ^2 + 1 * (2*θ)^3/6 := by
        rw [abs_mul (t^2-v^2), abs_of_nonneg (sq_nonneg (sin θ)), abs_mul (v*t)]
        convert add_le_add (mul_le_mul hsd hsin (sq_nonneg _) (by norm_num))
          (mul_le_mul hprod herr' (abs_nonneg _) (by norm_num)) using 1; ring
      _ ≤ _ := by nlinarith only [hθ₃,sq_nonneg θ]
  have hl : |l| ≤ 2*θ := by
    rw [show l = 2 * (v*t) * θ by unfold l; ring, abs_mul, abs_mul,
      abs_of_nonneg hθ₀, abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)]
    exact mul_le_mul_of_nonneg_right (by linarith only [hprod]) hθ₀
  have hd : |d| ≤ 5*θ := by
    have hθ₂ : θ^2 ≤ θ := by nlinarith [mul_nonneg hθ₀ (sub_nonneg.mpr hθ₁)]
    calc
      |d| = |(d-l)+l| := by rw [sub_add_cancel]
      _ ≤ |d-l| + |l| := abs_add_le _ _
      _ ≤ _ := by linarith only [hdl,hl,hθ₂]
  exact ⟨hdl,hl,hd⟩

/-- The quadratic antipode loss near any vertex is uniform over all unit tangent directions. -/
theorem infidelity_vertex_angular_error
    (v t : Fin 3 → ℝ) (hv : ∀ i, v i ^ 2 = 1/3)
    (ht : ∑ i, t i ^ 2 = 1) (hvt : ∑ i, v i * t i = 0)
    {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    let point (i : Fin 3) := v i * cos θ + t i * sin θ
    |infidelity (point 0 ^ 2) (point 1 ^ 2) (point 2 ^ 2) - (13/12)*θ^2| ≤ 400*θ^3 := by
  let point (i : Fin 3) := v i * cos θ + t i * sin θ
  let d (i : Fin 3) := point i ^ 2 - 1/3
  let l (i : Fin 3) := 2 * v i * t i * θ
  change |infidelity (point 0 ^ 2) (point 1 ^ 2) (point 2 ^ 2) - (13/12)*θ^2| ≤ 400*θ^3
  have hn : ∑ i, v i ^ 2 = 1 := by simp only [Fin.sum_univ_three,hv]; norm_num
  have hsum : d 0 + d 1 + d 2 = 0 := by
    simp only [Fin.sum_univ_three] at hn ht hvt
    dsimp [d,point]
    linear_combination (cos θ)^2*hn + (sin θ)^2*ht +
      2*cos θ*sin θ*hvt + sin_sq_add_cos_sq θ
  have hlinear : l 0^2 + l 1^2 + l 2^2 = (4/3)*θ^2 := by
    calc
      _ = 4 * θ^2 * (v 0^2*t 0^2 + v 1^2*t 1^2 + v 2^2*t 2^2) := by unfold l; ring
      _ = _ := by
        rw [hv 0,hv 1,hv 2]
        simp only [Fin.sum_univ_three] at ht
        linear_combination ((4/3)*θ^2) * ht
  have htone (i : Fin 3) : t i^2 ≤ 1 :=
    (Finset.single_le_sum (fun j _ => sq_nonneg (t j)) (Finset.mem_univ i)).trans_eq ht
  have bound (i : Fin 3) : |d i-l i| ≤ 3*θ^2 ∧ |l i| ≤ 2*θ ∧ |d i| ≤ 5*θ :=
    square_deviation (hv i) (htone i) hθ₀ hθ₁
  have diff (i : Fin 3) : |d i^2-l i^2| ≤ 21*θ^3 := by
    rw [show d i^2-l i^2 = (d i-l i)*(d i+l i) by ring, abs_mul]
    have h := (abs_add_le (d i) (l i)).trans (add_le_add (bound i).2.2 (bound i).2.1)
    exact (mul_le_mul (bound i).1 h (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hthree : |(d 0^2+d 1^2+d 2^2) - (4/3)*θ^2| ≤ 63*θ^3 := by
    rw [← hlinear, show d 0^2+d 1^2+d 2^2-(l 0^2+l 1^2+l 2^2) =
      (d 0^2-l 0^2)+(d 1^2-l 1^2)+(d 2^2-l 2^2) by ring]
    have h₁ := (abs_add_le (d 0^2-l 0^2) (d 1^2-l 1^2)).trans (add_le_add (diff 0) (diff 1))
    exact ((abs_add_le _ _).trans (add_le_add h₁ (diff 2))).trans_eq (by ring)
  have htriple : |d 0*d 1*d 2| ≤ 125*θ^3 := by
    rw [abs_mul,abs_mul]
    exact (mul_le_mul (mul_le_mul (bound 0).2.2 (bound 1).2.2 (abs_nonneg _)
      (by positivity)) (bound 2).2.2 (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hexp := infidelity_centered hsum
  have hpoint (i : Fin 3) : 1/3 + d i = point i^2 := by dsimp [d]; ring
  rw [hpoint 0,hpoint 1,hpoint 2] at hexp
  rw [hexp, show (13/16)*(d 0^2+d 1^2+d 2^2)-(9/4)*d 0*d 1*d 2-(13/12)*θ^2 =
    (13/16)*((d 0^2+d 1^2+d 2^2)-(4/3)*θ^2) - (9/4)*(d 0*d 1*d 2) by ring]
  calc
    _ ≤ |(13/16)*((d 0^2+d 1^2+d 2^2)-(4/3)*θ^2)| + |(9/4)*(d 0*d 1*d 2)| := by
      rw [sub_eq_add_neg]
      exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
    _ ≤ (13/16)*(63*θ^3) + (9/4)*(125*θ^3) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 13/16),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ 9/4)]
      exact add_le_add (mul_le_mul_of_nonneg_left hthree (by norm_num))
        (mul_le_mul_of_nonneg_left htriple (by norm_num))
    _ ≤ _ := by nlinarith only [show 0 ≤ θ^3 by positivity]

end D5.S3.Quantum.PureState.CubeAntipodeFidelity
