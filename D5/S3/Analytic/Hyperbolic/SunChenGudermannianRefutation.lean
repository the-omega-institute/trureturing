/- GID: D5/S3/Analytic/Hyperbolic/SunChenGudermannianRefutation
   generality: G
   mirror-B: D5/B/S3/Analytic/Hyperbolic/SunChenGudermannianRefutation
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Analytic/Hyperbolic/SunChenGudermannianRefutation.claim; result=D5/S3/Analytic/Hyperbolic/SunChenGudermannianRefutation.result; claim=D5/S3/Analytic/Hyperbolic/SunChenGudermannianRefutation.claim
   digest: The strict reverse of Sun–Chen Conjecture 5 holds on the entire tail from eight. -/

/-
admission_basis: open-problem-resolution (preregistration #35903)
result
  proof_shape: content
  Direct frozen dependencies: none
  escape_witness: The rational comparison at eight and the derivative sign estimate
    give the strict reverse inequality for every real x ≥ 8. The proof of result
    uses reverse_of_eight_le at eight.
-/

import OmegaBuild.Commands
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

compile_only_with_mathlib

noncomputable section

namespace D5.S3.Analytic.Hyperbolic.SunChenGudermannianRefutation

open MeasureTheory Set

/-- The source's defining integral of the hyperbolic secant. -/
def gd (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, (Real.cosh t)⁻¹

/-- The rational-power expression in equation (17) and Conjecture 5. -/
def approximation (x : ℝ) : ℝ :=
  ((59 / 35 : ℝ) * x) / (24 / 35 + (1 + (47 / 105 : ℝ) * x ^ 2) ^ (59 / 94 : ℝ))

/-- Sun and Chen's Conjecture 5 on the full positive half-line. -/
def claim : Prop :=
  ∀ x : ℝ, 0 < x → gd x < approximation x

private theorem gd_eq_arctan_sinh (x : ℝ) : gd x = Real.arctan (Real.sinh x) := by
  have hderiv (t : ℝ) :
      HasDerivAt (fun y => Real.arctan (Real.sinh y)) (Real.cosh t)⁻¹ t := by
    convert (Real.hasDerivAt_sinh t).arctan using 1
    rw [← Real.cosh_sq']
    field_simp [(Real.cosh_pos t).ne']
  have hc : Continuous (fun t : ℝ => (Real.cosh t)⁻¹) :=
    Real.continuous_cosh.inv₀ fun t => (Real.cosh_pos t).ne'
  unfold gd
  simpa only [Real.sinh_zero, Real.arctan_zero, sub_zero] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
      (hc.intervalIntegrable 0 x)

private theorem approximation_eight_lt : approximation 8 < (3 / 2 : ℝ) := by
  let base : ℝ := 3113 / 105
  let threshold : ℝ := 872 / 105
  have hbase : 1 < base := by norm_num [base]
  have hbase_pos : 0 < base := lt_trans zero_lt_one hbase
  have hcertificate₁ : threshold ^ 2 < (7 / 3 : ℝ) * base := by
    norm_num [threshold, base]
  have hcertificate₂ : (7 / 3 : ℝ) ^ 4 < base := by norm_num [base]
  have hpow : threshold ^ 8 < base ^ 5 := by
    calc
      threshold ^ 8 = (threshold ^ 2) ^ 4 := by ring
      _ < ((7 / 3 : ℝ) * base) ^ 4 :=
        pow_lt_pow_left₀ hcertificate₁ (sq_nonneg _) (by decide)
      _ = (7 / 3 : ℝ) ^ 4 * base ^ 4 := mul_pow _ _ _
      _ < base * base ^ 4 :=
        mul_lt_mul_of_pos_right hcertificate₂ (pow_pos hbase_pos _)
      _ = base ^ 5 := by ring
  have hroot : threshold < base ^ (5 / 8 : ℝ) := by
    apply lt_of_pow_lt_pow_left₀ (n := 8) (Real.rpow_nonneg hbase_pos.le _)
    rw [← Real.rpow_mul_natCast hbase_pos.le, show (5 / 8 : ℝ) * (8 : ℕ) = (5 : ℕ) by norm_num,
      Real.rpow_natCast]
    exact hpow
  have hthreshold : threshold < base ^ (59 / 94 : ℝ) :=
    hroot.trans (Real.rpow_lt_rpow_of_exponent_lt hbase (by norm_num))
  have hden : 0 < 24 / 35 + base ^ (59 / 94 : ℝ) :=
    add_pos (by norm_num) (Real.rpow_pos_of_pos hbase_pos _)
  unfold approximation
  rw [show 1 + (47 / 105 : ℝ) * (8 : ℝ) ^ 2 = base by norm_num [base]]
  apply (div_lt_iff₀ hden).2
  dsimp [threshold] at hthreshold
  linarith only [hthreshold]

private theorem gd_eight_gt : (38 / 25 : ℝ) < gd 8 := by
  have hexp := Real.quadratic_le_exp_of_nonneg (x := 8) (by norm_num : (0 : ℝ) ≤ 8)
  have hneg : Real.exp (-8) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hsinh : 20 < Real.sinh 8 := by
    rw [Real.sinh_eq]
    linarith only [hexp, hneg]
  have hinv := Real.arctan_inv_of_pos (by norm_num : (0 : ℝ) < 20)
  have harctan := Real.arctan_lt_self (inv_pos.mpr (by norm_num : (0 : ℝ) < 20))
  have hbound : (38 / 25 : ℝ) < Real.arctan 20 := by
    linarith only [Real.pi_gt_d2, hinv, harctan]
  rw [gd_eq_arctan_sinh]
  exact hbound.trans (Real.arctan_strictMono hsinh)

private theorem approximation_strictAntiOn : StrictAntiOn approximation (Ici (8 : ℝ)) := by
  let base (x : ℝ) : ℝ := 1 + (47 / 105 : ℝ) * x ^ 2
  let denominator (x : ℝ) : ℝ := 24 + 35 * base x ^ (59 / 94 : ℝ)
  have hbase (x : ℝ) : 0 < base x := by
    dsimp [base]
    positivity
  have hdenominator (x : ℝ) : 0 < denominator x := by
    dsimp [denominator]
    positivity
  have hderiv (x : ℝ) :
      HasDerivAt approximation
        (59 * (24 + (35 - 4 * x ^ 2) * base x ^ (-35 / 94 : ℝ)) / denominator x ^ 2) x := by
    have hbase_deriv : HasDerivAt base ((94 / 105 : ℝ) * x) x := by
      have hsquare : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
        simpa using (hasDerivAt_id' x).fun_pow 2
      convert (hsquare.const_mul (47 / 105 : ℝ)).const_add 1 using 1
      ring
    have hpow_deriv :
        HasDerivAt (fun y => base y ^ (59 / 94 : ℝ))
          ((94 / 105 : ℝ) * x * (59 / 94 : ℝ) * base x ^ (-35 / 94 : ℝ)) x := by
      convert hbase_deriv.rpow_const (p := (59 / 94 : ℝ)) (Or.inl (hbase x).ne') using 1
      norm_num
    have hden_deriv :
        HasDerivAt denominator (35 * ((94 / 105 : ℝ) * x * (59 / 94 : ℝ) *
          base x ^ (-35 / 94 : ℝ))) x :=
      (hpow_deriv.const_mul 35).const_add 24
    have hnum_deriv : HasDerivAt (fun y : ℝ => 59 * y) 59 x := by
      simpa using (hasDerivAt_id x).const_mul (59 : ℝ)
    convert hnum_deriv.fun_div hden_deriv (hdenominator x).ne' using 1
    · funext y
      unfold approximation
      dsimp [denominator, base]
      rw [div_eq_div_iff (by positivity) (hdenominator y).ne']
      ring
    · unfold denominator
      rw [show base x ^ (59 / 94 : ℝ) = base x ^ (-35 / 94 : ℝ) * base x by
        rw [← Real.rpow_add_one (hbase x).ne']
        norm_num]
      unfold base
      congr 1
      ring
  refine strictAntiOn_of_deriv_neg (convex_Ici _) (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
    fun x hx => ?_
  have hx₈ : 8 ≤ x := mem_Ici.mp (interior_subset hx)
  have hx₀ : 0 < x := lt_of_lt_of_le (by norm_num) hx₈
  have hx₁ : 1 < base x := by
    dsimp [base]
    nlinarith only [sq_pos_of_pos hx₀]
  have hbase_sq : base x < x ^ 2 := by
    dsimp [base]
    nlinarith only [sq_nonneg (x - 8), mul_nonneg (sub_nonneg.mpr hx₈) (by norm_num : (0 : ℝ) ≤ 16)]
  have hpow_le : base x ^ (35 / 94 : ℝ) < x := by
    calc
      base x ^ (35 / 94 : ℝ) < base x ^ (1 / 2 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt hx₁ (by norm_num)
      _ = Real.sqrt (base x) := (Real.sqrt_eq_rpow _).symm
      _ < Real.sqrt (x ^ 2) := Real.sqrt_lt_sqrt (hbase x).le hbase_sq
      _ = x := Real.sqrt_sq hx₀.le
  have hpoly : 24 * x < 4 * x ^ 2 - 35 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx₈) (show 0 ≤ x + 2 by positivity)]
  have hquot : 24 < (4 * x ^ 2 - 35) / base x ^ (35 / 94 : ℝ) :=
    (lt_div_iff₀ (Real.rpow_pos_of_pos (hbase x) _)).2
      ((mul_lt_mul_of_pos_left hpow_le (by norm_num)).trans hpoly)
  rw [(hderiv x).deriv, show (-35 / 94 : ℝ) = -(35 / 94) by ring,
    Real.rpow_neg (hbase x).le]
  apply div_neg_of_neg_of_pos _ (pow_pos (hdenominator x) _)
  apply mul_neg_of_pos_of_neg (by norm_num)
  rw [show 35 - 4 * x ^ 2 = -(4 * x ^ 2 - 35) by ring, neg_mul, ← div_eq_mul_inv,
    ← sub_eq_add_neg]
  exact sub_neg.mpr hquot

private theorem reverse_of_eight_le {x : ℝ} (hx : 8 ≤ x) : approximation x < gd x := by
  have hright : approximation x ≤ approximation 8 :=
    approximation_strictAntiOn.antitoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
  have hleft : gd 8 ≤ gd x := by
    rw [gd_eq_arctan_sinh, gd_eq_arctan_sinh]
    exact Real.arctan_strictMono.monotone (Real.sinh_strictMono.monotone hx)
  exact hright.trans_lt (approximation_eight_lt.trans
    ((by norm_num : (3 / 2 : ℝ) < 38 / 25).trans (gd_eight_gt.trans_le hleft)))

/-- The published strict upper bound fails at the positive input eight. -/
theorem result : ¬ claim := by
  intro h
  exact (not_lt_of_ge (reverse_of_eight_le (x := 8) le_rfl).le) (h 8 (by norm_num))

end D5.S3.Analytic.Hyperbolic.SunChenGudermannianRefutation
