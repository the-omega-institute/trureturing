/- GID: D5/S3/Arith/DirichletLValue/EffectiveEndpoint
   generality: G
   mirror-B: D5/B/S3/Arith/DirichletLValue/EffectiveEndpoint
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: An effective lower bound at one for every nonprincipal Dirichlet character. -/

import D5.S3.CharacterSums.DirichletTrivialZeros
import D5.S3.Zeros.GRH
import D5.S3.Analytic.Boundary.LogNormDirectionalDerivative
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic
import D5.S3.PrimeGaps.EulerProducts
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Dirichlet

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set
open D5.S3.CharacterSums.DirichletTrivialZeros
open D5.S3.Analytic.Boundary.LogNormDirectionalDerivative
open scoped Classical BigOperators ArithmeticFunction.Moebius

namespace D5.S3.Arith.DirichletLValue

private theorem resolvent_kernel_le {u b x : ℝ}
    (hu : 1 / 2 ≤ u) (hu' : u ≤ 3 / 4)
    (hb : 2 / 3 ≤ b) (hx : 0 ≤ x) :
    u / (u ^ 2 + x) ≤ (2 * b) * (b / (b ^ 2 + x)) := by
  have hu0 : 0 < u := by linarith
  have hb0 : 0 < b := by linarith
  have hdu : 0 < u ^ 2 + x := by positivity
  have hdb : 0 < b ^ 2 + x := by positivity
  have hb2 : 4 / 9 ≤ b ^ 2 := by nlinarith
  have hc : 0 ≤ 2 * b ^ 2 - u := by linarith
  have hfirst : 0 ≤ u * b ^ 2 * (2 * u - 1) :=
    mul_nonneg (mul_nonneg hu0.le (sq_nonneg b)) (by linarith)
  have hsecond := mul_nonneg hc hx
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ hdu hdb).mpr
  nlinarith only [hfirst, hsecond]

private theorem completion_zero_re_half {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hprim : χ.IsPrimitive)
    (ρ : {z : ℂ // completion χ z = 0}) : ρ.1.re = 1 / 2 := by
  have hs := completion_zero_strip hprim ρ.2
  have hr0 : ρ.1 ≠ 0 := by
    intro h
    simpa [h] using hs.1
  have hc : χ.completedLFunction ρ.1 = 0 := by
    have hz := ρ.2
    unfold completion at hz
    exact (mul_eq_zero.mp hz).resolve_left (Complex.exp_ne_zero _)
  have hL : χ.LFunction ρ.1 = 0 := by
    rw [χ.LFunction_eq_completed_div_gammaFactor ρ.1 (.inl hr0), hc, zero_div]
  exact LFunction_eq_zero_re q χ ρ.1 hs.1 hs.2 hL

private theorem completion_resolvent_hasSum {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hprim : χ.IsPrimitive) (hne : χ ≠ 1)
    {σ : ℝ} (hσ : 1 ≤ σ) :
    HasSum (fun ρ : {z : ℂ // completion χ z = 0} =>
      (analyticOrderNatAt (completion χ) ρ.1 : ℝ) *
        ((σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + ρ.1.im ^ 2)))
      (logDeriv (completion χ) (σ : ℂ)).re := by
  have hn : completion χ (σ : ℂ) ≠ 0 :=
    completion_ne_zero_of_one_le_re χ (.inl hne) (by simpa using hσ)
  have hs := completion_vertical_resolvent hprim hne σ 0 (by simpa using hn)
  have he (ρ : {z : ℂ // completion χ z = 0}) :
      (analyticOrderNatAt (completion χ) ρ.1 : ℝ) * (σ - ρ.1.re) /
          ((σ - ρ.1.re) ^ 2 + (0 - ρ.1.im) ^ 2) =
        (analyticOrderNatAt (completion χ) ρ.1 : ℝ) *
          ((σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + ρ.1.im ^ 2)) := by
    rw [completion_zero_re_half hprim ρ]
    simp only [zero_sub, neg_sq, mul_div_assoc]
  simpa only [he, Complex.ofReal_zero, zero_mul, add_zero] using hs

private theorem completion_resolvent_nonneg {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hprim : χ.IsPrimitive) (hne : χ ≠ 1)
    {σ : ℝ} (hσ : 1 ≤ σ) :
    0 ≤ (logDeriv (completion χ) (σ : ℂ)).re := by
  have hs := completion_resolvent_hasSum hprim hne hσ
  apply hasSum_le (f := fun _ : {z : ℂ // completion χ z = 0} => (0 : ℝ))
    (fun ρ => ?_) hasSum_zero hs
  have hu : 0 ≤ σ - 1 / 2 := by linarith
  positivity

private theorem completion_resolvent_le {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hprim : χ.IsPrimitive) (hne : χ ≠ 1)
    {σ t : ℝ} (hσ : 1 ≤ σ) (hσ' : σ ≤ 5 / 4)
    (ht : 7 / 6 ≤ t) :
    (logDeriv (completion χ) (σ : ℂ)).re ≤
      (2 * t - 1) * (logDeriv (completion χ) (t : ℂ)).re := by
  have hs := completion_resolvent_hasSum hprim hne hσ
  have ht1 : 1 ≤ t := by linarith
  have htSum := (completion_resolvent_hasSum hprim hne ht1).mul_left (2 * t - 1)
  apply hasSum_le (fun ρ => ?_) hs htSum
  have hk := resolvent_kernel_le
    (u := σ - 1 / 2) (b := t - 1 / 2) (x := ρ.1.im ^ 2)
    (by linarith) (by linarith) (by linarith) (sq_nonneg _)
  have hm := mul_le_mul_of_nonneg_left hk
    (Nat.cast_nonneg (analyticOrderNatAt (completion χ) ρ.1) : (0 : ℝ) ≤ _)
  convert hm using 1 <;> ring

private theorem completion_log_norm_hasDerivAt {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hne : χ ≠ 1)
    {t : ℝ} (ht : 1 ≤ t) :
    HasDerivAt (fun u : ℝ => Real.log ‖completion χ (u : ℂ)‖)
      (logDeriv (completion χ) (t : ℂ)).re t := by
  have hd := (differentiable_completion χ hne (t : ℂ)).hasDerivAt
  have hn : completion χ (t : ℂ) ≠ 0 :=
    completion_ne_zero_of_one_le_re χ (.inl hne) (by simpa using ht)
  simpa only [zero_add, mul_one, one_mul, logDeriv_apply] using
    log_norm_affine_direction_hasDerivAt
      (completion χ) (deriv (completion χ) (t : ℂ)) 0 1 t
      (by simpa using hd) (by simpa using hn)

private theorem completion_resolvent_le_secant {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hprim : χ.IsPrimitive) (hne : χ ≠ 1)
    {σ : ℝ} (hσ : 1 ≤ σ) (hσ' : σ ≤ 5 / 4) :
    (logDeriv (completion χ) (σ : ℂ)).re ≤
      (3 / 2) * (Real.log ‖completion χ ((19 / 6 : ℝ) : ℂ)‖ -
        Real.log ‖completion χ ((7 / 6 : ℝ) : ℂ)‖) := by
  let D : ℝ → ℝ := fun t => (logDeriv (completion χ) (t : ℂ)).re
  let G : ℝ → ℝ := fun t => Real.log ‖completion χ (t : ℂ)‖
  let H : ℝ → ℝ := fun t => G t - (D σ / 2) * Real.log (2 * t - 1)
  have hh (t : ℝ) (ht : 1 ≤ t) :
      HasDerivAt H (D t - D σ / (2 * t - 1)) t := by
    have hd : HasDerivAt G (D t) t := completion_log_norm_hasDerivAt hne ht
    have hl : HasDerivAt (fun u : ℝ => 2 * u - 1) 2 t := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul 2).sub_const 1
    have hn : 2 * t - 1 ≠ 0 := by linarith
    change HasDerivAt (fun u => G u - (D σ / 2) * Real.log (2 * u - 1)) _ t
    convert hd.sub ((hl.log hn).const_mul (D σ / 2)) using 1 <;> ring
  have hmono : MonotoneOn H (Icc (7 / 6) (19 / 6)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro t ht
      exact (hh t (by linarith [ht.1])).continuousAt.continuousWithinAt
    · intro t ht
      exact (hh t (by linarith [(interior_subset ht).1])).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht0 := interior_subset ht
      have ht1 : 1 ≤ t := by linarith [ht0.1]
      rw [(hh t ht1).deriv]
      have hcmp : D σ ≤ (2 * t - 1) * D t :=
        completion_resolvent_le hprim hne hσ hσ' ht0.1
      have hdiv : D σ / (2 * t - 1) ≤ D t :=
        (div_le_iff₀ (by linarith : 0 < 2 * t - 1)).mpr (by
          simpa only [mul_comm] using hcmp)
      exact sub_nonneg.mpr hdiv
  have h := hmono
    (show (7 / 6 : ℝ) ∈ Icc (7 / 6) (19 / 6) by norm_num)
    (show (19 / 6 : ℝ) ∈ Icc (7 / 6) (19 / 6) by norm_num)
    (by norm_num)
  have hlog : Real.log (2 * (19 / 6 : ℝ) - 1) -
      Real.log (2 * (7 / 6 : ℝ) - 1) = 2 * Real.log 2 := by
    rw [← Real.log_div (by norm_num) (by norm_num),
      show (2 * (19 / 6 : ℝ) - 1) / (2 * (7 / 6 : ℝ) - 1) = 2 ^ 2 by norm_num,
      Real.log_pow] <;> norm_num
  have hDσ : 0 ≤ D σ := completion_resolvent_nonneg hprim hne hσ
  have hl : (2 / 3 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hmul := mul_le_mul_of_nonneg_left hl hDσ
  have hlogmul := congrArg (fun z : ℝ => (D σ / 2) * z) hlog
  dsimp only [H] at h
  change D σ ≤ (3 / 2) * (G (19 / 6) - G (7 / 6))
  nlinarith only [h, hlogmul, hmul]

/-- Complete multiplicity-weighted zero resolvents control every short real
increment of the completed Dirichlet logarithmic norm. -/
private theorem completion_log_norm_increment_le {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hprim : χ.IsPrimitive) (hne : χ ≠ 1)
    {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) (hy : y ≤ 5 / 4) :
    Real.log ‖completion χ (y : ℂ)‖ - Real.log ‖completion χ (x : ℂ)‖ ≤
      (3 / 2) * (Real.log ‖completion χ ((19 / 6 : ℝ) : ℂ)‖ -
        Real.log ‖completion χ ((7 / 6 : ℝ) : ℂ)‖) * (y - x) := by
  let G : ℝ → ℝ := fun t => Real.log ‖completion χ (t : ℂ)‖
  have hd (t : ℝ) (ht : 1 ≤ t) :
      HasDerivAt G (logDeriv (completion χ) (t : ℂ)).re t :=
    completion_log_norm_hasDerivAt hne ht
  apply (convex_Icc x y).image_sub_le_mul_sub_of_deriv_le
    (f := G) ?_ ?_ ?_ x ⟨le_rfl, hxy⟩ y ⟨hxy, le_rfl⟩ hxy
  · intro t ht
    exact (hd t (hx.trans ht.1)).continuousAt.continuousWithinAt
  · intro t ht
    exact (hd t (hx.trans (interior_subset ht).1)).differentiableAt.differentiableWithinAt
  · intro t ht
    have ht0 := interior_subset ht
    rw [(hd t (hx.trans ht0.1)).deriv]
    exact completion_resolvent_le_secant hprim hne
      (hx.trans ht0.1) (ht0.2.trans hy)

end D5.S3.Arith.DirichletLValue

namespace D5.S3.Arith.DirichletLValue.EffectiveEndpoint

open D5.S3.CharacterSums.DirichletTrivialZeros

private def logGamma (x : ℝ) : ℝ := Real.log (Real.Gamma x)

private theorem logGamma_one : logGamma 1 = 0 := by
  simp [logGamma]

private theorem logGamma_two : logGamma 2 = 0 := by
  norm_num [logGamma]

private theorem logGamma_shift {x : ℝ} (hx : 0 < x) :
    logGamma (x + 1) = Real.log x + logGamma x := by
  rw [logGamma, Real.Gamma_add_one hx.ne',
    Real.log_mul hx.ne' (Real.Gamma_pos_of_pos hx).ne']
  rfl

private theorem logGamma_three_half :
    logGamma (3 / 2) = Real.log Real.pi / 2 - Real.log 2 := by
  have h := logGamma_shift (x := 1 / 2) (by norm_num)
  rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at h
  dsimp only [logGamma] at h ⊢
  rw [Real.Gamma_one_half_eq, Real.log_sqrt Real.pi_pos.le,
    Real.log_div (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0),
    Real.log_one] at h
  linarith only [h]

private theorem logGamma_secant_even :
    logGamma (19 / 12) - logGamma (7 / 12) ≤ 0 := by
  have h := logGamma_shift (x := 7 / 12) (by norm_num)
  rw [show (7 / 12 : ℝ) + 1 = 19 / 12 by norm_num] at h
  have hl := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 7 / 12)
  linarith only [h, hl]

private theorem logGamma_secant_odd :
    logGamma (25 / 12) - logGamma (13 / 12) ≤ 1 / 12 := by
  have h := logGamma_shift (x := 13 / 12) (by norm_num)
  rw [show (13 / 12 : ℝ) + 1 = 25 / 12 by norm_num] at h
  have hl := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 13 / 12)
  linarith only [h, hl]

private theorem logGamma_increment_even {δ : ℝ} (hδ : 0 < δ) :
    δ * (Real.log Real.pi / 2 - Real.log 2 - 1) ≤
      logGamma (1 / 2 + δ / 2) - logGamma (1 / 2) := by
  have hs := Real.convexOn_log_Gamma.slope_mono_adjacent
    (x := 1) (y := 3 / 2) (z := 3 / 2 + δ / 2)
    (by norm_num) (by change 0 < (3 / 2 : ℝ) + δ / 2; positivity)
    (by norm_num) (by linarith)
  change (logGamma (3 / 2) - logGamma 1) / (3 / 2 - 1) ≤
    (logGamma (3 / 2 + δ / 2) - logGamma (3 / 2)) /
      (3 / 2 + δ / 2 - 3 / 2) at hs
  rw [logGamma_one] at hs
  norm_num only at hs
  have hd2 : 0 < δ / 2 := by positivity
  have hm := (le_div_iff₀ hd2).mp
    (show 2 * logGamma (3 / 2) ≤
      (logGamma (3 / 2 + δ / 2) - logGamma (3 / 2)) / (δ / 2) by
      convert hs using 1 <;> ring)
  have hr0 := logGamma_shift (x := 1 / 2) (by norm_num)
  have hr1 := logGamma_shift (x := 1 / 2 + δ / 2) (by linarith)
  rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at hr0
  rw [show (1 / 2 : ℝ) + δ / 2 + 1 = 3 / 2 + δ / 2 by ring] at hr1
  have hlogs : Real.log (1 / 2 + δ / 2) - Real.log (1 / 2) =
      Real.log (1 + δ) := by
    rw [← Real.log_div (by linarith : (1 / 2 : ℝ) + δ / 2 ≠ 0)
      (by norm_num : (1 / 2 : ℝ) ≠ 0)]
    congr 1
    ring
  have hlog := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + δ)
  rw [logGamma_three_half] at hm hr0
  nlinarith only [hm, hr0, hr1, hlogs, hlog]

private theorem logGamma_increment_odd {δ : ℝ} (hδ : 0 < δ) :
    -δ * (Real.log Real.pi / 2 - Real.log 2 + 1 / 2) ≤
      logGamma (1 + δ / 2) - logGamma 1 := by
  have hs := Real.convexOn_log_Gamma.slope_mono_adjacent
    (x := 3 / 2) (y := 2) (z := 2 + δ / 2)
    (by norm_num) (by change 0 < (2 : ℝ) + δ / 2; positivity)
    (by norm_num) (by linarith)
  change (logGamma 2 - logGamma (3 / 2)) / (2 - 3 / 2) ≤
    (logGamma (2 + δ / 2) - logGamma 2) / (2 + δ / 2 - 2) at hs
  rw [logGamma_two] at hs
  norm_num only at hs
  have hd2 : 0 < δ / 2 := by positivity
  have hm := (le_div_iff₀ hd2).mp
    (show -2 * logGamma (3 / 2) ≤
      (logGamma (2 + δ / 2) - 0) / (δ / 2) by
      convert hs using 1 <;> ring)
  have hr := logGamma_shift (x := 1 + δ / 2) (by linarith)
  rw [show (1 : ℝ) + δ / 2 + 1 = 2 + δ / 2 by ring] at hr
  have hlog := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + δ / 2)
  rw [logGamma_three_half] at hm
  rw [logGamma_one]
  nlinarith only [hm, hr, hlog]

private theorem log_euler_budget : Real.log (133 / 13 : ℝ) < 12 / 5 := by
  apply (Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 133 / 13)).mpr
  have h := Real.sum_le_exp_of_nonneg (x := (12 / 5 : ℝ)) (by norm_num) 6
  norm_num [Finset.sum_range_succ] at h
  linarith

private theorem log_pi_gt_one : 1 < Real.log Real.pi := by
  exact (Real.lt_log_iff_exp_lt Real.pi_pos).mpr
    (Real.exp_one_lt_three.trans Real.pi_gt_three)

private theorem parity_constants_lt_four :
    (3 / 2) * Real.log (133 / 13 : ℝ) - (3 / 2) * Real.log Real.pi +
      Real.log 2 + 1 < 4 ∧
    (3 / 2) * Real.log (133 / 13 : ℝ) - Real.log Real.pi / 2 -
      Real.log 2 + 5 / 8 < 4 := by
  have hlow : (1 / 2 : ℝ) ≤ Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hupp : Real.log 2 < 7 / 10 := by
    linarith [Real.log_two_lt_d9]
  constructor <;> linarith [log_euler_budget, log_pi_gt_one]

/- The actual-character consumer derives both normalization equations for
   its own completion. The final theorem supplies the same-character Euler
   secant and the complete-resolvent increment. -/
private theorem short_log_increment {ℓ J δ A B : ℝ} {a : ℕ}
    (ha : a = 0 ∨ a = 1) (hδ : 0 < δ)
    (htransport : A ≤ (3 / 2) * δ * J)
    (hnormalization : A = δ * (ℓ - Real.log Real.pi) / 2 +
      (logGamma (((1 + δ) + a) / 2) - logGamma ((1 + a) / 2)) + B)
    (hsecant : J ≤ ℓ - Real.log Real.pi +
      (logGamma (((19 / 6 : ℝ) + a) / 2) -
        logGamma (((7 / 6 : ℝ) + a) / 2)) + Real.log (133 / 13 : ℝ)) :
    B ≤ δ * (ℓ + 4) := by
  have hsecant_mul := mul_le_mul_of_nonneg_left hsecant (by positivity : 0 ≤ (3 / 2) * δ)
  obtain rfl | rfl := ha
  · norm_num only [Nat.cast_zero, add_zero] at hnormalization hsecant_mul
    have hinc := logGamma_increment_even hδ
    have hfixed := logGamma_secant_even
    have hfixed_mul := mul_le_mul_of_nonneg_left hfixed (by positivity : 0 ≤ (3 / 2) * δ)
    have hconst := mul_le_mul_of_nonneg_left parity_constants_lt_four.1.le hδ.le
    norm_num only at hnormalization hsecant_mul
    rw [show (1 + δ) / 2 = 1 / 2 + δ / 2 by ring] at hnormalization
    nlinarith only [htransport, hnormalization, hsecant_mul, hinc, hfixed_mul, hconst]
  · norm_num only [Nat.cast_one] at hnormalization hsecant_mul
    have hinc := logGamma_increment_odd hδ
    have hfixed := logGamma_secant_odd
    have hfixed_mul := mul_le_mul_of_nonneg_left hfixed (by positivity : 0 ≤ (3 / 2) * δ)
    have hconst := mul_le_mul_of_nonneg_left parity_constants_lt_four.2.le hδ.le
    norm_num only at hnormalization hsecant_mul
    rw [show (1 + δ + 1) / 2 = 1 + δ / 2 by ring] at hnormalization
    nlinarith only [htransport, hnormalization, hsecant_mul, hinc, hfixed_mul, hconst]

/- In the intended consumer, x=|L(1,chi)| and
   y=|L(1+1/(log q+4),chi)|. No actual-L-function theorem is claimed here. -/
private theorem endpoint_of_log_increment {ℓ x y : ℝ}
    (hx : 0 < x) (hy : 0 < y)
    (hanchor : 1 / (ℓ + 5) ≤ y)
    (hincrement : Real.log y - Real.log x ≤ 1) :
    Real.exp (-1) / (ℓ + 5) ≤ x := by
  have hlog : Real.log y - 1 ≤ Real.log x := by linarith
  have he := Real.exp_le_exp.mpr hlog
  rw [Real.exp_sub, Real.exp_log hy, Real.exp_log hx] at he
  have hanchor_mul := mul_le_mul_of_nonneg_left hanchor (Real.exp_pos (-1)).le
  have he' : Real.exp (-1) * y ≤ x := by
    simpa [Real.exp_neg, div_eq_mul_inv, mul_comm] using he
  simpa only [mul_one_div] using hanchor_mul.trans he'

private theorem norm_gammaReal {s : ℝ} (hs : 0 < s) :
    ‖Complex.Gammaℝ (s : ℂ)‖ =
      Real.pi ^ (-s / 2) * Real.Gamma (s / 2) := by
  rw [Complex.Gammaℝ_def, norm_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
  have he : (s : ℂ) / 2 = ((s / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [he, Complex.Gamma_ofReal,
    Complex.norm_of_nonneg (Real.Gamma_pos_of_pos (by linarith : 0 < s / 2)).le]
  simp only [Complex.div_ofNat_re, Complex.neg_re, Complex.ofReal_re]

/- This derives the normalization from the public division identity, without
   copying the private completed_eq_mul proof or assuming a Gamma divisor. -/
private theorem completion_log_norm_identity {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hne : χ ≠ 1) {a : ℕ}
    (ha : (χ.Even ∧ a = 0) ∨ (χ.Odd ∧ a = 1))
    {s : ℝ} (hs : 1 ≤ s) :
    Real.log ‖completion χ (s : ℂ)‖ =
      s / 2 * Real.log (q : ℝ) - (s + a) / 2 * Real.log Real.pi +
        logGamma ((s + a) / 2) + Real.log ‖χ.LFunction (s : ℂ)‖ := by
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have harg : 0 < s + (a : ℝ) := by linarith
  have hgf : χ.gammaFactor (s : ℂ) = Complex.Gammaℝ ((s + a : ℝ) : ℂ) := by
    rcases ha with ⟨he, rfl⟩ | ⟨ho, rfl⟩
    · simpa using he.gammaFactor_def (s : ℂ)
    · simpa using ho.gammaFactor_def (s : ℂ)
  have hgn : ‖χ.gammaFactor (s : ℂ)‖ =
      Real.pi ^ (-(s + a) / 2) * Real.Gamma ((s + a) / 2) := by
    rw [hgf, norm_gammaReal harg]
  have hgp : 0 < ‖χ.gammaFactor (s : ℂ)‖ := by
    rw [hgn]
    exact mul_pos (Real.rpow_pos_of_pos Real.pi_pos _)
      (Real.Gamma_pos_of_pos (by linarith : 0 < (s + (a : ℝ)) / 2))
  have hnF : completion χ (s : ℂ) ≠ 0 :=
    completion_ne_zero_of_one_le_re χ (.inl hne) (by simpa using hs)
  have hnC : χ.completedLFunction (s : ℂ) ≠ 0 := by
    intro hz
    apply hnF
    simp only [completion, hz, mul_zero]
  have hs0 : (s : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (by linarith)
  have hL := congrArg (fun z : ℂ => Real.log ‖z‖)
    (χ.LFunction_eq_completed_div_gammaFactor (s : ℂ) (.inl hs0))
  rw [norm_div, Real.log_div (norm_ne_zero_iff.mpr hnC) hgp.ne'] at hL
  have hG : Real.log ‖χ.gammaFactor (s : ℂ)‖ =
      -(s + a) / 2 * Real.log Real.pi + logGamma ((s + a) / 2) := by
    rw [hgn, Real.log_mul
      (Real.rpow_pos_of_pos Real.pi_pos _).ne'
      (Real.Gamma_pos_of_pos (by linarith : 0 < (s + (a : ℝ)) / 2)).ne',
      Real.log_rpow Real.pi_pos]
    rfl
  have hF : Real.log ‖completion χ (s : ℂ)‖ =
      Real.log (q : ℝ) / 2 * s + Real.log ‖χ.completedLFunction (s : ℂ)‖ := by
    rw [completion, norm_mul, Real.log_mul
      (norm_ne_zero_iff.mpr (Complex.exp_ne_zero _)) (norm_ne_zero_iff.mpr hnC),
      Complex.norm_exp, Real.log_exp]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  rw [hG] at hL
  linarith only [hL, hF]

private theorem actual_log_increment_of_complete_suppliers {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hne : χ ≠ 1)
    {δ : ℝ} (hδ : 0 < δ)
    (htransport : Real.log ‖completion χ ((1 + δ : ℝ) : ℂ)‖ -
      Real.log ‖completion χ 1‖ ≤
      (3 / 2) * δ * (Real.log ‖completion χ ((19 / 6 : ℝ) : ℂ)‖ -
        Real.log ‖completion χ ((7 / 6 : ℝ) : ℂ)‖))
    (hsecant : Real.log ‖χ.LFunction ((19 / 6 : ℝ) : ℂ)‖ -
      Real.log ‖χ.LFunction ((7 / 6 : ℝ) : ℂ)‖ ≤ Real.log (133 / 13 : ℝ)) :
    Real.log ‖χ.LFunction ((1 + δ : ℝ) : ℂ)‖ -
      Real.log ‖χ.LFunction 1‖ ≤ δ * (Real.log (q : ℝ) + 4) := by
  let ℓ := Real.log (q : ℝ)
  let H : ℝ → ℝ := fun t => Real.log ‖completion χ (t : ℂ)‖
  let E : ℝ → ℝ := fun t => Real.log ‖χ.LFunction (t : ℂ)‖
  have hresult (a : ℕ) (ha : (χ.Even ∧ a = 0) ∨ (χ.Odd ∧ a = 1)) :
      E (1 + δ) - E 1 ≤ δ * (ℓ + 4) := by
    have hha : a = 0 ∨ a = 1 := ha.elim (fun h => .inl h.2) (fun h => .inr h.2)
    have hid (s : ℝ) (hs : 1 ≤ s) : H s =
        s / 2 * ℓ - (s + a) / 2 * Real.log Real.pi +
        logGamma ((s + a) / 2) + E s :=
      completion_log_norm_identity hne ha hs
    have hn : H (1 + δ) - H 1 = δ * (ℓ - Real.log Real.pi) / 2 +
        (logGamma ((1 + δ + a) / 2) - logGamma ((1 + a) / 2)) +
        (E (1 + δ) - E 1) := by
      rw [hid (1 + δ) (by linarith), hid 1 le_rfl]
      ring
    have hj : H (19 / 6) - H (7 / 6) ≤ ℓ - Real.log Real.pi +
        (logGamma (((19 / 6 : ℝ) + a) / 2) -
          logGamma (((7 / 6 : ℝ) + a) / 2)) + Real.log (133 / 13 : ℝ) := by
      rw [hid (19 / 6) (by norm_num), hid (7 / 6) (by norm_num)]
      change E (19 / 6) - E (7 / 6) ≤ _ at hsecant
      linarith only [hsecant]
    have hi := short_log_increment hha hδ htransport hn hj
    exact hi
  change E (1 + δ) - E 1 ≤ δ * (ℓ + 4)
  rcases χ.even_or_odd with he | ho
  · exact hresult 0 (.inl ⟨he, rfl⟩)
  · exact hresult 1 (.inr ⟨ho, rfl⟩)
end D5.S3.Arith.DirichletLValue.EffectiveEndpoint

namespace D5.S3.Arith.DirichletLValue.EffectiveEndpoint

private def majorant (s : ℝ) : ℝ :=
  ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-s)

private theorem majorant_summable {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-s)) := by
  exact (summable_nat_add_iff 1).mpr
    (Real.summable_nat_rpow.mpr (by linarith))

private theorem majorant_le_integral {s : ℝ} (hs : 1 < s) :
    majorant s ≤ 1 + 1 / (s - 1) := by
  simpa only [majorant, Nat.cast_add, Nat.cast_one] using
    LongGapsBetweenPrimes.tsum_succ_rpow_le hs

private theorem norm_series_le_majorant {f : ℕ → ℂ} {s : ℝ}
    (hf : ∀ n, ‖f n‖ ≤ 1) (hs : 1 < s) :
    ‖LSeries f (s : ℂ)‖ ≤ majorant s := by
  have ht : Summable (LSeries.term f (s : ℂ)) :=
    LSeriesSummable_of_bounded_of_one_lt_re
      (fun n _ => hf n) (by simpa using hs)
  have hn : Summable (fun n : ℕ => ‖LSeries.term f (s : ℂ) (n + 1)‖) :=
    (summable_nat_add_iff 1).mpr ht.norm
  have hb (n : ℕ) : ‖LSeries.term f (s : ℂ) (n + 1)‖ ≤
      ((n + 1 : ℕ) : ℝ) ^ (-s) := by
    rw [LSeries.norm_term_eq]
    simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, if_false,
      Complex.ofReal_re]
    rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ (n + 1 : ℕ))]
    simpa only [one_div] using
      div_le_div_of_nonneg_right (hf (n + 1))
        (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (n + 1 : ℕ)) s)
  change ‖∑' n, LSeries.term f (s : ℂ) n‖ ≤ _
  rw [ht.tsum_eq_zero_add]
  simp only [LSeries.term_zero, zero_add]
  exact (norm_tsum_le_tsum_norm hn).trans
    (hn.tsum_le_tsum hb (majorant_summable hs))

private def inverseSeries {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℝ) : ℂ :=
  LSeries ((fun n : ℕ => χ n) * (fun n : ℕ => (μ n : ℂ))) (s : ℂ)

private theorem norm_inverse_le {q : ℕ} (χ : DirichletCharacter ℂ q)
    {s : ℝ} (hs : 1 < s) : ‖inverseSeries χ s‖ ≤ majorant s := by
  apply norm_series_le_majorant (s := s) ?_ hs
  intro n
  have hm : ‖(μ n : ℂ)‖ ≤ 1 := by
    norm_cast
    exact ArithmeticFunction.abs_moebius_le_one
  simpa only [Pi.mul_apply, norm_mul, one_mul] using
    mul_le_mul (χ.norm_le_one n) hm (norm_nonneg _) zero_le_one

private theorem inverse_identity {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℝ} (hs : 1 < s) :
    χ.LFunction (s : ℂ) * inverseSeries χ s = 1 := by
  rw [χ.LFunction_eq_LSeries (by simpa using hs)]
  exact DirichletCharacter.LSeries.mul_mu_eq_one χ (by simpa using hs)

private theorem euler_anchor {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {δ : ℝ} (hδ : 0 < δ) :
    δ / (1 + δ) ≤ ‖χ.LFunction ((1 + δ : ℝ) : ℂ)‖ := by
  have hinv := inverse_identity χ (s := 1 + δ) (by linarith)
  have hone : ‖χ.LFunction ((1 + δ : ℝ) : ℂ)‖ *
      ‖inverseSeries χ (1 + δ)‖ = 1 := by
    simpa only [norm_mul, norm_one] using congrArg norm hinv
  have hb : ‖inverseSeries χ (1 + δ)‖ ≤ (1 + δ) / δ := by
    have h : ‖inverseSeries χ (1 + δ)‖ ≤ 1 + 1 / δ := by
      simpa only [add_sub_cancel_left] using
        (norm_inverse_le χ (s := 1 + δ) (by linarith)).trans
          (majorant_le_integral (s := 1 + δ) (by linarith))
    calc
      _ ≤ 1 + 1 / δ := h
      _ = (1 + δ) / δ := by field_simp [hδ.ne']; ring
  have hp : 1 ≤ ‖χ.LFunction ((1 + δ : ℝ) : ℂ)‖ * ((1 + δ) / δ) := by
    calc
      1 = ‖χ.LFunction ((1 + δ : ℝ) : ℂ)‖ * ‖inverseSeries χ (1 + δ)‖ := hone.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hb
        (norm_nonneg (χ.LFunction ((1 + δ : ℝ) : ℂ)))
  apply (div_le_iff₀ (by linarith : 0 < 1 + δ)).mpr
  simpa only [one_mul] using (le_div_iff₀ hδ).mp
    (show 1 ≤ ‖χ.LFunction ((1 + δ : ℝ) : ℂ)‖ * (1 + δ) / δ by
      simpa only [mul_div_assoc] using hp)

private theorem euler_log_secant {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) :
    Real.log ‖χ.LFunction ((19 / 6 : ℝ) : ℂ)‖ -
      Real.log ‖χ.LFunction ((7 / 6 : ℝ) : ℂ)‖ ≤ Real.log (133 / 13 : ℝ) := by
  have hInv := inverse_identity χ (s := 7 / 6) (by norm_num)
  have hL3 : χ.LFunction ((7 / 6 : ℝ) : ℂ) ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hInv
    exact zero_ne_one hInv
  have hI3 : inverseSeries χ (7 / 6) ≠ 0 := by
    intro hz
    simp [hz] at hInv
  have hL5 : χ.LFunction ((19 / 6 : ℝ) : ℂ) ≠ 0 := by
    have h := inverse_identity χ (s := 19 / 6) (by norm_num)
    intro hz
    rw [hz, zero_mul] at h
    exact zero_ne_one h
  have hNorm : ‖χ.LFunction ((7 / 6 : ℝ) : ℂ)‖ *
      ‖inverseSeries χ (7 / 6)‖ = 1 := by
    simpa only [norm_mul, norm_one] using congrArg norm hInv
  have h5 : ‖χ.LFunction ((19 / 6 : ℝ) : ℂ)‖ ≤ 19 / 13 := by
    rw [χ.LFunction_eq_LSeries (by norm_num)]
    exact (norm_series_le_majorant (fun n => χ.norm_le_one n) (by norm_num)).trans
      (by
        have hb := majorant_le_integral (s := 19 / 6) (by norm_num)
        norm_num at hb
        exact hb)
  have h3 : ‖inverseSeries χ (7 / 6)‖ ≤ 7 :=
    (norm_inverse_le χ (by norm_num)).trans (by
      have hb := majorant_le_integral (s := 7 / 6) (by norm_num)
      norm_num at hb
      exact hb)
  have hp : ‖χ.LFunction ((19 / 6 : ℝ) : ℂ)‖ *
      ‖inverseSeries χ (7 / 6)‖ ≤ (133 / 13 : ℝ) :=
    (mul_le_mul h5 h3 (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have hl := Real.log_le_log
    (mul_pos (norm_pos_iff.mpr hL5) (norm_pos_iff.mpr hI3)) hp
  rw [Real.log_mul (norm_ne_zero_iff.mpr hL5) (norm_ne_zero_iff.mpr hI3)] at hl
  have hz : Real.log ‖χ.LFunction ((7 / 6 : ℝ) : ℂ)‖ +
      Real.log ‖inverseSeries χ (7 / 6)‖ = 0 := by
    rw [← Real.log_mul (norm_ne_zero_iff.mpr hL3) (norm_ne_zero_iff.mpr hI3),
      hNorm, Real.log_one]
  linarith only [hl, hz]

end D5.S3.Arith.DirichletLValue.EffectiveEndpoint

namespace D5.S3.Arith.DirichletLValue.EffectiveEndpoint

private theorem primitive_log_norm_increment_le {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hprim : χ.IsPrimitive) (hne : χ ≠ 1)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) :
    Real.log ‖χ.LFunction ((1 + δ : ℝ) : ℂ)‖ -
      Real.log ‖χ.LFunction 1‖ ≤ δ * (Real.log (q : ℝ) + 4) := by
  apply actual_log_increment_of_complete_suppliers hne hδ
  · have h := completion_log_norm_increment_le hprim hne
      (x := 1) (y := 1 + δ) le_rfl (by linarith) (by linarith)
    convert h using 1 <;> ring
  · exact euler_log_secant χ

end D5.S3.Arith.DirichletLValue.EffectiveEndpoint

namespace DirichletEndpointRecovery

private theorem half_le_norm_factor {r : ℝ} {z : ℂ}
    (hr : 0 ≤ r) (hr' : r ≤ 1 / 2) (hz : ‖z‖ ≤ 1) :
    1 / 2 ≤ ‖1 - (r : ℂ) * z‖ := by
  have hmul : ‖(r : ℂ) * z‖ ≤ r := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
    nlinarith [norm_nonneg z]
  have hid : (1 : ℂ) = (1 - (r : ℂ) * z) + (r : ℂ) * z := by ring
  have h := norm_add_le (1 - (r : ℂ) * z) ((r : ℂ) * z)
  rw [← hid, norm_one] at h
  linarith

private theorem unit_disk_factor_ratio {r u : ℝ} {z : ℂ}
    (hr : 0 ≤ r) (hr' : r < 1) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hz : ‖z‖ ≤ 1) :
    ‖1 - ((r * u : ℝ) : ℂ) * z‖ ≤
      ((1 - r * u) / (1 - r)) * ‖1 - (r : ℂ) * z‖ := by
  let M : ℝ := ‖1 - (r : ℂ) * z‖
  have hd : 0 < 1 - r := sub_pos.mpr hr'
  have hmul : ‖(r : ℂ) * z‖ ≤ r := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
    nlinarith [norm_nonneg z]
  have hid : (1 : ℂ) = (1 - (r : ℂ) * z) + (r : ℂ) * z := by ring
  have hbase : 1 - r ≤ M := by
    have h := norm_add_le (1 - (r : ℂ) * z) ((r : ℂ) * z)
    rw [← hid, norm_one] at h
    dsimp only [M]
    linarith
  have hratio : 1 ≤ M / (1 - r) :=
    (le_div_iff₀ hd).mpr (by simpa using hbase)
  have hweight := mul_le_mul_of_nonneg_left hratio (sub_nonneg.mpr hu')
  have hsplit : (1 : ℂ) - ((r * u : ℝ) : ℂ) * z =
      (u : ℂ) * (1 - (r : ℂ) * z) + ((1 - u : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hsplit]
  calc
    _ ≤ ‖(u : ℂ) * (1 - (r : ℂ) * z)‖ + ‖((1 - u : ℝ) : ℂ)‖ :=
      norm_add_le _ _
    _ = u * M + (1 - u) := by
      simp only [M, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hu, abs_of_nonneg (sub_nonneg.mpr hu')]
    _ ≤ u * M + (1 - u) * (M / (1 - r)) := by linarith only [hweight]
    _ = ((1 - r * u) / (1 - r)) * M := by field_simp [hd.ne']; ring

private theorem real_euler_log_increment_le {p δ : ℝ}
    (hp : 2 ≤ p) (hδ : 0 ≤ δ) :
    Real.log ((1 - p ^ (-(1 + δ))) / (1 - p ^ (-1 : ℝ))) ≤
      δ * Real.log p / (p - 1) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 < p := by linarith
  have hpm : 0 < p - 1 := sub_pos.mpr hp1
  have hnum : 0 < 1 - p ^ (-(1 + δ)) := sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith))
  have hden : 0 < 1 - p ^ (-1 : ℝ) := sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg hp1 (by norm_num))
  have hpow : 1 - p ^ (-δ) ≤ δ * Real.log p := by
    rw [Real.rpow_def_of_pos hp0]
    have h := Real.add_one_le_exp (Real.log p * -δ)
    nlinarith only [h]
  have hratio : (1 - p ^ (-(1 + δ))) / (1 - p ^ (-1 : ℝ)) =
      1 + (1 - p ^ (-δ)) / (p - 1) := by
    rw [neg_add, Real.rpow_add hp0, Real.rpow_neg_one]
    field_simp [hp0.ne', hpm.ne'] <;> ring
  calc
    _ ≤ (1 - p ^ (-(1 + δ))) / (1 - p ^ (-1 : ℝ)) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hnum hden)
    _ = (1 - p ^ (-δ)) / (p - 1) := by rw [hratio]; ring
    _ ≤ δ * Real.log p / (p - 1) :=
      div_le_div_of_nonneg_right hpow hpm.le

end DirichletEndpointRecovery

namespace D5.S3.Arith.DirichletLValue.EffectiveEndpoint

open scoped BigOperators

private def extra_level_primes (f q : ℕ) : Finset ℕ :=
  q.primeFactors.filter (fun p => ¬p ∣ f)

private def level_euler_factor {f : ℕ} (ψ : DirichletCharacter ℂ f)
    (p : ℕ) (s : ℝ) : ℂ :=
  1 - (((p : ℝ) ^ (-s) : ℝ) : ℂ) * ψ p

private theorem level_euler_factor_pos {f p : ℕ}
    (ψ : DirichletCharacter ℂ f) (hp : p.Prime) {s : ℝ} (hs : 1 ≤ s) :
    0 < ‖level_euler_factor ψ p s‖ := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  have hr0 : 0 ≤ (p : ℝ) ^ (-s) := Real.rpow_nonneg hp0.le _
  have hr : (p : ℝ) ^ (-s) ≤ 1 / 2 := by
    apply (Real.rpow_le_rpow_of_exponent_le hp1
      (show -s ≤ (-1 : ℝ) by linarith)).trans
    rw [Real.rpow_neg_one, inv_eq_one_div]
    apply (div_le_iff₀ hp0).mpr
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    linarith
  exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
    (DirichletEndpointRecovery.half_le_norm_factor hr0 hr (ψ.norm_le_one p))

private theorem level_euler_factor_log_increment {f p : ℕ}
    (ψ : DirichletCharacter ℂ f) (hp : p.Prime) {δ : ℝ} (hδ : 0 < δ) :
    Real.log ‖level_euler_factor ψ p (1 + δ)‖ -
      Real.log ‖level_euler_factor ψ p 1‖ ≤
        δ * (Real.log (p : ℝ) / ((p : ℝ) - 1)) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  let r : ℝ := (p : ℝ) ^ (-1 : ℝ)
  let u : ℝ := (p : ℝ) ^ (-δ)
  have hr0 : 0 ≤ r := Real.rpow_nonneg hp0.le _
  have hr : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg
    (by exact_mod_cast hp.one_lt) (by norm_num)
  have hu0 : 0 ≤ u := Real.rpow_nonneg hp0.le _
  have hu : u ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hp1 (by linarith)
  have hru : r * u = (p : ℝ) ^ (-(1 + δ)) := by
    dsimp only [r, u]
    rw [← Real.rpow_add hp0]
    congr 1
    ring
  have hA := level_euler_factor_pos ψ hp (s := 1) le_rfl
  have hB := level_euler_factor_pos ψ hp (s := 1 + δ) (by linarith)
  have hratio := DirichletEndpointRecovery.unit_disk_factor_ratio
    hr0 hr hu0 hu (ψ.norm_le_one p)
  rw [hru] at hratio
  have hnum : 0 < 1 - (p : ℝ) ^ (-(1 + δ)) := sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt)
      (by linarith))
  have hden : 0 < 1 - (p : ℝ) ^ (-1 : ℝ) := by
    change 0 < 1 - r
    linarith
  dsimp only [level_euler_factor] at hA hB
  dsimp only [r] at hratio
  have h := Real.log_le_log hB hratio
  rw [Real.log_mul (div_pos hnum hden).ne' hA.ne'] at h
  have hs := DirichletEndpointRecovery.real_euler_log_increment_le hp2 hδ.le
  calc
    _ ≤ Real.log ((1 - (p : ℝ) ^ (-(1 + δ))) /
        (1 - (p : ℝ) ^ (-1 : ℝ))) := by
      dsimp only [level_euler_factor]
      linarith only [h]
    _ ≤ δ * (Real.log (p : ℝ) / ((p : ℝ) - 1)) := by
      simpa only [mul_div_assoc] using hs

private theorem level_factorization {f q : ℕ} [NeZero f] [NeZero q]
    (hfq : f ∣ q) (ψ : DirichletCharacter ℂ f) (hψ : ψ ≠ 1) (s : ℝ) :
    (ψ.changeLevel hfq).LFunction (s : ℂ) = ψ.LFunction (s : ℂ) *
      ∏ p ∈ extra_level_primes f q, level_euler_factor ψ p s := by
  classical
  rw [DirichletCharacter.LFunction_changeLevel hfq ψ (Or.inl hψ)]
  congr 1
  have hfull :
      (∏ p ∈ q.primeFactors, (1 - ψ p * (p : ℂ) ^ (-(s : ℂ)))) =
        ∏ p ∈ q.primeFactors, level_euler_factor ψ p s := by
    apply Finset.prod_congr rfl
    intro p _
    have hpow : (p : ℂ) ^ (-(s : ℂ)) =
        (((p : ℝ) ^ (-s) : ℝ) : ℂ) := by
      rw [show -(s : ℂ) = ((-s : ℝ) : ℂ) by push_cast; rfl]
      exact (Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ p) (-s)).symm
    rw [hpow, level_euler_factor]
    ring
  rw [hfull]
  symm
  apply Finset.prod_subset (Finset.filter_subset _ _)
  intro p hp hnot
  have hpf : p ∣ f := by
    by_contra h
    exact hnot (Finset.mem_filter.mpr ⟨hp, h⟩)
  have hz : ψ p = 0 := by
    apply ψ.map_nonunit
    rw [ZMod.isUnit_iff_coprime, (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd]
    exact not_not.mpr hpf
  simp only [level_euler_factor, hz, mul_zero, sub_zero]

private theorem level_log_norm_identity {f q : ℕ} [NeZero f] [NeZero q]
    (hfq : f ∣ q) (ψ : DirichletCharacter ℂ f) (hψ : ψ ≠ 1)
    {s : ℝ} (hs : 1 ≤ s) :
    Real.log ‖(ψ.changeLevel hfq).LFunction (s : ℂ)‖ =
      Real.log ‖ψ.LFunction (s : ℂ)‖ +
        ∑ p ∈ extra_level_primes f q, Real.log ‖level_euler_factor ψ p s‖ := by
  classical
  have hL : ψ.LFunction (s : ℂ) ≠ 0 :=
    ψ.LFunction_ne_zero_of_one_le_re (Or.inl hψ) (by simpa using hs)
  have hfac (p : ℕ) (hp : p ∈ extra_level_primes f q) :
      0 < ‖level_euler_factor ψ p s‖ :=
    level_euler_factor_pos ψ
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1) hs
  have hprod : (∏ p ∈ extra_level_primes f q, level_euler_factor ψ p s) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    exact norm_pos_iff.mp (hfac p hp)
  rw [level_factorization hfq ψ hψ s, norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr hL) (norm_ne_zero_iff.mpr hprod), norm_prod,
    Real.log_prod (fun p hp => (hfac p hp).ne')]

/-- The actual primitive-parent increment and every omitted Euler factor
give a uniform increment for the original nonprincipal complex character. -/
private theorem nonprincipal_log_norm_increment_le {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hne : χ ≠ 1)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) :
    Real.log ‖χ.LFunction ((1 + δ : ℝ) : ℂ)‖ -
      Real.log ‖χ.LFunction 1‖ ≤ δ *
        (Real.log (χ.conductor : ℝ) + 4 +
          ∑ p ∈ extra_level_primes χ.conductor q,
            Real.log (p : ℝ) / ((p : ℝ) - 1)) := by
  classical
  let f := χ.conductor
  letI : NeZero f := ⟨χ.conductor_ne_zero⟩
  let ψ : DirichletCharacter ℂ f := χ.primitiveCharacter
  have hfq : f ∣ q := χ.conductor_dvd_level
  have hψ : ψ ≠ 1 := by
    intro h
    apply hne
    calc
      χ = ψ.changeLevel hfq := χ.changeLevel_primitiveCharacter.symm
      _ = 1 := by rw [h, DirichletCharacter.changeLevel_one]
  have hid (s : ℝ) (hs : 1 ≤ s) :
      Real.log ‖χ.LFunction (s : ℂ)‖ =
        Real.log ‖ψ.LFunction (s : ℂ)‖ +
          ∑ p ∈ extra_level_primes f q, Real.log ‖level_euler_factor ψ p s‖ := by
    have hi := level_log_norm_identity hfq ψ hψ hs
    simpa only [ψ, χ.changeLevel_primitiveCharacter] using hi
  have hprim : ψ.IsPrimitive := χ.primitiveCharacter_isPrimitive
  have hp := primitive_log_norm_increment_le hprim hψ hδ hδ'
  have hid1 := hid 1 le_rfl
  simp only [Complex.ofReal_one] at hid1
  rw [hid (1 + δ) (by linarith), hid1]
  calc
    _ = (Real.log ‖ψ.LFunction ((1 + δ : ℝ) : ℂ)‖ - Real.log ‖ψ.LFunction 1‖) +
        ∑ p ∈ extra_level_primes f q,
          (Real.log ‖level_euler_factor ψ p (1 + δ)‖ -
            Real.log ‖level_euler_factor ψ p 1‖) := by
      rw [Finset.sum_sub_distrib]
      ring
    _ ≤ δ * (Real.log (f : ℝ) + 4) +
        ∑ p ∈ extra_level_primes f q,
          δ * (Real.log (p : ℝ) / ((p : ℝ) - 1)) := by
      apply add_le_add hp
      apply Finset.sum_le_sum
      intro p hpS
      exact level_euler_factor_log_increment ψ
        (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hpS).1) hδ
    _ = δ * (Real.log (f : ℝ) + 4 +
        ∑ p ∈ extra_level_primes f q,
          Real.log (p : ℝ) / ((p : ℝ) - 1)) := by
      rw [← Finset.mul_sum]
      ring

/-- The inverse series is anchored to the original character, so the
effective endpoint includes every nonprincipal imprimitive character. -/
theorem nonprincipal_effective_lvalue {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hne : χ ≠ 1) :
    Real.exp (-1) /
      (Real.log (χ.conductor : ℝ) +
        (∑ p ∈ q.primeFactors.filter (fun p => ¬p ∣ χ.conductor),
          Real.log (p : ℝ) / ((p : ℝ) - 1)) + 5) ≤ ‖χ.LFunction 1‖ := by
  classical
  let ℓ := Real.log (χ.conductor : ℝ) +
    ∑ p ∈ extra_level_primes χ.conductor q,
      Real.log (p : ℝ) / ((p : ℝ) - 1)
  let δ := 1 / (ℓ + 4)
  have hℓ : 0 ≤ ℓ := by
    apply add_nonneg
    · exact Real.log_nonneg (by exact_mod_cast
        Nat.one_le_iff_ne_zero.mpr χ.conductor_ne_zero)
    · apply Finset.sum_nonneg
      intro p hpS
      have hp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hpS).1
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
      exact div_nonneg (Real.log_nonneg hp1) (sub_nonneg.mpr hp1)
  have hK : 0 < ℓ + 4 := by linarith
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hδ' : δ ≤ 1 / 4 := by
    dsimp only [δ]
    apply (div_le_div_iff₀ hK (by norm_num : (0 : ℝ) < 4)).mpr
    linarith
  have hbudget : δ * (ℓ + 4) = 1 := by
    dsimp only [δ]
    exact one_div_mul_cancel hK.ne'
  have hx : 0 < ‖χ.LFunction 1‖ := norm_pos_iff.mpr
    (χ.LFunction_ne_zero_of_one_le_re (Or.inl hne) (by norm_num))
  have hy : 0 < ‖χ.LFunction ((1 + δ : ℝ) : ℂ)‖ := norm_pos_iff.mpr
    (χ.LFunction_ne_zero_of_one_le_re (Or.inl hne)
      (by simp only [Complex.ofReal_re]; linarith))
  have hanchor : 1 / (ℓ + 5) ≤ ‖χ.LFunction ((1 + δ : ℝ) : ℂ)‖ := by
    have he : δ / (1 + δ) = 1 / (ℓ + 5) := by
      apply (div_eq_div_iff (by linarith : 1 + δ ≠ 0)
        (by linarith : ℓ + 5 ≠ 0)).mpr
      nlinarith only [hbudget]
    rw [← he]
    exact euler_anchor χ hδ
  have hincr : Real.log ‖χ.LFunction ((1 + δ : ℝ) : ℂ)‖ -
      Real.log ‖χ.LFunction 1‖ ≤ 1 := by
    have hi := nonprincipal_log_norm_increment_le hne hδ hδ'
    have he : δ * (Real.log (χ.conductor : ℝ) + 4 +
        ∑ p ∈ extra_level_primes χ.conductor q,
          Real.log (p : ℝ) / ((p : ℝ) - 1)) = 1 := by
      convert hbudget using 1 <;> dsimp only [ℓ] <;> ring
    exact hi.trans_eq he
  exact endpoint_of_log_increment hx hy hanchor hincr

end D5.S3.Arith.DirichletLValue.EffectiveEndpoint
