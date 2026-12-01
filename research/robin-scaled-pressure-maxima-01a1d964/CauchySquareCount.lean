import Mathlib.Analysis.Complex.CauchyIntegral

/-! Draft for the compact quadratic-twist selector. The statement bounds the number of
selected witnesses by the pointwise boundary second moment. -/

open Complex Metric Set
open scoped Real

theorem card_le_of_sq_norm_sum_le_on_sphere {ι : Type*} (indices : Finset ι)
    (error : ι → ℂ → ℂ) (witness : ι → ℂ) (center : ℂ) {radius gap budget : ℝ}
    (hradius : 0 < radius) (hgap : 0 < gap)
    (hwitness : ∀ i ∈ indices, dist (witness i) center ≤ radius - gap)
    (hanalytic : ∀ i ∈ indices, DifferentiableOn ℂ (error i) (closedBall center radius))
    (hthreshold : ∀ i ∈ indices, 1 ≤ ‖error i (witness i)‖)
    (hbudget : ∀ z ∈ sphere center radius, ∑ i ∈ indices, ‖error i z‖ ^ 2 ≤ budget) :
    (indices.card : ℝ) ≤ radius * (budget / gap) := by
  classical
  let weight (i : ι) := ((error i (witness i)) ^ 2)⁻¹
  let kernel (i : ι) (z : ℂ) := weight i • ((z - witness i)⁻¹ • (error i z) ^ 2)
  have hdist (i : ι) (hi : i ∈ indices) (z : ℂ) (hz : z ∈ sphere center radius) :
      gap ≤ ‖z - witness i‖ := by
    have htriangle := dist_triangle z (witness i) center
    rw [mem_sphere] at hz
    rw [hz] at htriangle
    rw [← dist_eq_norm]
    linarith [hwitness i hi]
  have hw_zero (i : ι) (hi : i ∈ indices) : error i (witness i) ≠ 0 := by
    intro hzero
    have := hthreshold i hi
    rw [hzero, norm_zero] at this
    linarith
  have hcircle (i : ι) (hi : i ∈ indices) : CircleIntegrable (kernel i) center radius := by
    have herror : ContinuousOn (error i) (sphere center radius) :=
      (hanalytic i hi).continuousOn.mono sphere_subset_closedBall
    have hinverse :
        ContinuousOn (fun z : ℂ ↦ (z - witness i)⁻¹) (sphere center radius) :=
      (continuousOn_id.sub continuousOn_const).inv₀ fun z hz ↦
        norm_pos_iff.mp (lt_of_lt_of_le hgap (hdist i hi z hz))
    apply ContinuousOn.circleIntegrable hradius.le
    exact continuousOn_const.smul (hinverse.smul (herror.pow 2))
  have hvalue (i : ι) (hi : i ∈ indices) :
      (∮ z in C(center, radius), kernel i z) = (2 * π * I : ℂ) := by
    have hinside : witness i ∈ ball center radius :=
      mem_ball.mpr (lt_of_le_of_lt (hwitness i hi) (sub_lt_self _ hgap))
    have hcauchy :=
      ((hanalytic i hi).pow 2).circleIntegral_sub_inv_smul hinside
    change (∮ z in C(center, radius),
      weight i • ((z - witness i)⁻¹ • (error i z) ^ 2)) = _
    rw [circleIntegral.integral_smul, hcauchy]
    simp only [weight, smul_eq_mul]
    calc
      ((error i (witness i)) ^ 2)⁻¹ * (2 * π * I * error i (witness i) ^ 2) =
          ((error i (witness i)) ^ 2)⁻¹ * (error i (witness i)) ^ 2 * (2 * π * I) := by ring
      _ = _ := by simp [hw_zero i hi]
  have hnorm (z : ℂ) (hz : z ∈ sphere center radius) :
      ‖∑ i ∈ indices, kernel i z‖ ≤ budget / gap := by
    calc
      ‖∑ i ∈ indices, kernel i z‖ ≤ ∑ i ∈ indices, ‖kernel i z‖ :=
        norm_sum_le _ _
      _ ≤ ∑ i ∈ indices, ‖error i z‖ ^ 2 / gap := by
        apply Finset.sum_le_sum
        intro i hi
        have hinverse : ‖(z - witness i)⁻¹‖ ≤ gap⁻¹ := by
          rw [norm_inv]
          simpa only [one_div] using one_div_le_one_div_of_le hgap (hdist i hi z hz)
        have hweight : ‖weight i‖ ≤ 1 := by
          rw [weight, norm_inv, norm_pow]
          have hsquare : 1 ≤ ‖error i (witness i)‖ ^ 2 := by
            nlinarith [hthreshold i hi]
          simpa only [one_div, inv_one] using one_div_le_one_div_of_le Real.zero_lt_one hsquare
        rw [kernel, norm_smul, norm_smul, norm_pow, div_eq_mul_inv]
        calc
          ‖weight i‖ * (‖(z - witness i)⁻¹‖ * ‖error i z‖ ^ 2) ≤
              1 * (gap⁻¹ * ‖error i z‖ ^ 2) := by gcongr
          _ = _ := by ring
      _ ≤ _ := by
        rw [← Finset.sum_div]
        exact div_le_div_of_nonneg_right (hbudget z hz) hgap.le
  have hflux :
      ((2 * π * I : ℂ)⁻¹ • ∮ z in C(center, radius), ∑ i ∈ indices, kernel i z) =
        (indices.card : ℂ) := by
    rw [circleIntegral.integral_fun_sum hcircle, Finset.sum_congr rfl hvalue]
    rw [Finset.sum_const, nsmul_eq_mul, smul_eq_mul, mul_left_comm]
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  simpa only [hflux, Complex.norm_natCast] using
    circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hradius.le hnorm
