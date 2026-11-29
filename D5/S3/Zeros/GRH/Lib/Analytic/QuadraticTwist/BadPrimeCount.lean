/- GID: D5/S3/Zeros/GRH/Lib/Analytic/QuadraticTwist/BadPrimeCount
   generality: G
   mirror-B: D5/B/S3/Zeros/GRH/Lib/Analytic/QuadraticTwist/BadPrimeCount
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A single-circle bound for the number of primitive quadratic twists with a zero. -/

import D5.S3.Zeros.GRH.Lib.Analytic.QuadraticTwist.MollifiedMoment
import Mathlib.Analysis.Complex.CauchyIntegral

/-! # Counting bad primes in a dyadic quadratic-twist block -/

set_option autoImplicit false

open ArithmeticFunction Moebius Complex DirichletCharacter Finset Metric Set
open scoped Real

namespace QuadraticTwist

open private blockCharacter blockLevelNeZero mollifier from
  D5.S3.Zeros.GRH.Lib.Analytic.QuadraticTwist.MollifiedMoment

attribute [local instance] blockLevelNeZero

private theorem card_le_of_sq_norm_sum_le_on_sphere {ι : Type*} (indices : Finset ι)
    (error : ι → ℂ → ℂ) (witness : ι → ℂ) (center : ℂ) {radius gap budget : ℝ}
    (hradius : 0 < radius) (hgap : 0 < gap)
    (hwitness : ∀ i ∈ indices, dist (witness i) center ≤ radius - gap)
    (hanalytic : ∀ i ∈ indices, DifferentiableOn ℂ (error i) (closedBall center radius))
    (hunit : ∀ i ∈ indices, error i (witness i) ^ 2 = 1)
    (hbudget : ∀ z ∈ sphere center radius, ∑ i ∈ indices, ‖error i z‖ ^ 2 ≤ budget) :
    (indices.card : ℝ) ≤ radius * (budget / gap) := by
  let kernel (i : ι) (z : ℂ) := (z - witness i)⁻¹ • (error i z) ^ 2
  have hdist (i : ι) (hi : i ∈ indices) (z : ℂ) (hz : z ∈ sphere center radius) :
      gap ≤ ‖z - witness i‖ := by
    have htriangle := dist_triangle z (witness i) center
    rw [mem_sphere] at hz
    rw [hz] at htriangle
    rw [← dist_eq_norm]
    linarith [hwitness i hi]
  have hcircle (i : ι) (hi : i ∈ indices) : CircleIntegrable (kernel i) center radius := by
    have herror : ContinuousOn (error i) (sphere center radius) :=
      (hanalytic i hi).continuousOn.mono sphere_subset_closedBall
    have hinverse :
        ContinuousOn (fun z : ℂ ↦ (z - witness i)⁻¹) (sphere center radius) :=
      (continuousOn_id.sub continuousOn_const).inv₀ fun z hz ↦
        norm_pos_iff.mp (lt_of_lt_of_le hgap (hdist i hi z hz))
    exact (hinverse.smul (herror.pow 2)).circleIntegrable hradius.le
  have hvalue (i : ι) (hi : i ∈ indices) :
      (∮ z in C(center, radius), kernel i z) = (2 * π * I : ℂ) := by
    have hinside : witness i ∈ ball center radius :=
      mem_ball.mpr (lt_of_le_of_lt (hwitness i hi) (sub_lt_self _ hgap))
    change (∮ z in C(center, radius), (z - witness i)⁻¹ • (error i z) ^ 2) = _
    rw [((hanalytic i hi).fun_pow 2).circleIntegral_sub_inv_smul hinside, hunit i hi, smul_eq_mul,
      mul_one]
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
        change ‖(z - witness i)⁻¹ • (error i z) ^ 2‖ ≤ _
        rw [norm_smul, norm_pow, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_right hinverse (sq_nonneg _)
      _ ≤ _ := by
        rw [← Finset.sum_div]
        exact div_le_div_of_nonneg_right (hbudget z hz) hgap.le
  have hflux :
      ((2 * π * I : ℂ)⁻¹ • ∮ z in C(center, radius), ∑ i ∈ indices, kernel i z) =
        (indices.card : ℂ) := by
    rw [circleIntegral.integral_fun_sum hcircle, Finset.sum_congr rfl hvalue]
    have hfactor : (2 * π * I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
    rw [Finset.sum_const, nsmul_eq_mul, smul_eq_mul, mul_left_comm, inv_mul_cancel₀ hfactor,
      mul_one]
  simpa only [hflux, Complex.norm_natCast] using
    circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hradius.le hnorm

/-- Count every prime in the dyadic block whose primitive twist has a zero in the window.
The window lies at least `δ` inside a disk whose boundary is in `Re s ≥ 1/2 + a`. -/
theorem card_bad_quadTwist_primes_le
    {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f) (hψ : ψ.IsPrimitive)
    (j : Fin 2) (hpar : ψ (-1) = -(-1) ^ j.1)
    {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 8)
    {W : Set ℂ} {c : ℂ} {R δ : ℝ}
    (hR : 0 < R) (hδ : 0 < δ) (hW : ∀ w ∈ W, dist w c ≤ R - δ)
    (hsphere : ∀ z ∈ sphere c R, 1 / 2 + a ≤ z.re) :
    ∃ C > (0 : ℝ), ∀ X : ℕ, 2 ≤ X →
      let D := thetaTwistPrimeBlock f X
      let B : Finset D := by
        classical
        exact D.attach.filter (fun d ↦ ∃ w ∈ W,
          (@quadTwist f ψ d.1 ⟨(Finset.mem_filter.mp d.2).2.1⟩).LFunction w = 0)
      (B.card : ℝ) ≤ C * (X : ℝ) ^ (1 - a ^ 2 / 2) := by
  classical
  obtain ⟨C, hC, hmoment⟩ := sum_sq_mollified_quadTwist_div_le ψ hψ j hpar ha ha'
    (isCompact_sphere c R) hsphere
  refine ⟨R * C / δ, by positivity, ?_⟩
  intro X hX D B
  let U := ⌊(X : ℝ) ^ (a / 3)⌋₊
  let E (d : D) (s : ℂ) := (blockCharacter ψ d).LFunction s * mollifier (blockCharacter ψ d) s U - 1
  have hbad (d : D) (hd : d ∈ B) : ∃ w ∈ W, (blockCharacter ψ d).LFunction w = 0 :=
    (Finset.mem_filter.mp hd).2
  let witness (d : D) := if hd : d ∈ B then (hbad d hd).choose else c
  have hwitness (d : D) (hd : d ∈ B) :
      witness d ∈ W ∧ (blockCharacter ψ d).LFunction (witness d) = 0 := by
    simpa only [witness, dite_eq_left hd] using (hbad d hd).choose_spec
  have hanalytic (d : D) : Differentiable ℂ (E d) := by
    have hd := (Finset.mem_filter.mp d.2).2
    let : Fact d.1.Prime := ⟨hd.1⟩
    have hne : blockCharacter ψ d ≠ 1 := quadTwist_ne_one ψ d.1 (by omega) hd.2.2
    have hmollifier : Differentiable ℂ (fun s ↦ mollifier (blockCharacter ψ d) s U) := by
      unfold mollifier
      apply Differentiable.fun_sum
      intro m hm
      have hm₀ : m ≠ 0 := (Finset.mem_Ioc.mp hm).1.ne'
      exact (differentiable_const _).mul (differentiable_id.neg.const_cpow
        (.inl (by exact_mod_cast hm₀)))
    exact ((differentiable_LFunction hne).mul hmollifier).sub (differentiable_const 1)
  have hx : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hbudget (z : ℂ) (hz : z ∈ sphere c R) :
      ∑ d ∈ B, ‖E d z‖ ^ 2 ≤ C * (X : ℝ) ^ (-(a ^ 2 / 2)) * (X : ℝ) := by
    calc
      _ ≤ ∑ d ∈ D.attach, ‖E d z‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ ↦ sq_nonneg _)
      _ ≤ _ := (div_le_iff₀ hx).mp (hmoment X hX z hz)
  calc
    (B.card : ℝ) ≤ R * (C * (X : ℝ) ^ (-(a ^ 2 / 2)) * (X : ℝ) / δ) :=
      card_le_of_sq_norm_sum_le_on_sphere B E witness c hR hδ
        (fun d hd ↦ hW _ (hwitness d hd).1) (fun d _ ↦ (hanalytic d).differentiableOn)
        (fun d hd ↦ by simp [E, (hwitness d hd).2]) hbudget
    _ = R * C / δ * (X : ℝ) ^ (1 - a ^ 2 / 2) := by
      rw [sub_eq_add_neg 1, Real.rpow_add hx, Real.rpow_one]
      ring

/-- info: 'QuadraticTwist.card_bad_quadTwist_primes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms card_bad_quadTwist_primes_le

end QuadraticTwist
