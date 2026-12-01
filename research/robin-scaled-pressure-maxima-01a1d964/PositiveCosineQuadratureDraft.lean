import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.ChebyshevGauss
import Mathlib.Tactic
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic

/-! Explicit positive weights for the midpoint cosine grid used in requests 879 and 961. -/

open Finset Polynomial

namespace PositiveCosineQuadratureDraft

noncomputable section

def angle (m i : ℕ) : ℝ :=
  ((2 * (i : ℝ) + 1) / (2 * (m : ℝ))) * Real.pi

def node (m i : ℕ) : ℝ :=
  3 / 2 + Real.cos (angle m i) / 2

private def frequency (k : ℕ) : ℤ := 2 * ((k : ℤ) + 1)

private def denominator (k : ℕ) : ℝ := 4 * ((k : ℝ) + 1) ^ 2 - 1

def weight (m i : ℕ) : ℝ :=
  (1 - 2 * ∑ k ∈ range ((m - 1) / 2),
    Real.cos ((frequency k : ℝ) * angle m i) / denominator k) / (m : ℝ)

private theorem denominator_pos (k : ℕ) : 0 < denominator k := by
  unfold denominator
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  nlinarith [sq_nonneg (k : ℝ)]

private theorem telescopingTerm (k : ℕ) :
    2 / denominator k = 1 / (2 * (k : ℝ) + 1) - 1 / (2 * (k : ℝ) + 3) := by
  have hd := (denominator_pos k).ne'
  have ha : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  have hb : (2 * (k : ℝ) + 3) ≠ 0 := by positivity
  field_simp [ha, hb, hd]
  unfold denominator
  ring

private theorem twice_sum_denominator_inv (q : ℕ) :
    (2 : ℝ) * (∑ k ∈ range q, 1 / denominator k) =
      1 - 1 / (2 * (q : ℝ) + 1) := by
  induction q with
  | zero => simp
  | succ q ih =>
      rw [sum_range_succ, mul_add, ih]
      rw [mul_one_div, telescopingTerm]
      push_cast
      ring_nf

theorem weight_lower {m : ℕ} (hm : 0 < m) (i : ℕ) :
    1 / ((m : ℝ) * (2 * (((m - 1) / 2 : ℕ) : ℝ) + 1)) ≤ weight m i := by
  let q := (m - 1) / 2
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsum :
      (∑ k ∈ range q, Real.cos ((frequency k : ℝ) * angle m i) / denominator k) ≤
        ∑ k ∈ range q, 1 / denominator k :=
    sum_le_sum fun k _ =>
      div_le_div_of_nonneg_right (Real.cos_le_one _) (denominator_pos k).le
  have hnum :
      1 / (2 * (q : ℝ) + 1) ≤
        1 - 2 * ∑ k ∈ range q, Real.cos ((frequency k : ℝ) * angle m i) / denominator k := by
    linarith [twice_sum_denominator_inv q]
  simpa only [weight, q, div_div, mul_comm] using
    div_le_div_of_nonneg_right hnum hm'.le

theorem weight_pos {m : ℕ} (hm : 0 < m) (i : ℕ) : 0 < weight m i := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  exact lt_of_lt_of_le (by positivity) (weight_lower hm i)

private theorem mode_sum_zero {m k : ℕ} (hm : 0 < m)
    (hk : k < (m - 1) / 2) :
    ∑ i ∈ range m, Real.cos ((frequency k : ℝ) * angle m i) = 0 := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hk' : k + 1 < m := by omega
  have hfpos : (0 : ℤ) < frequency k := by unfold frequency; positivity
  have hflt : frequency k < 2 * (m : ℤ) := by
    unfold frequency
    exact_mod_cast (show 2 * (k + 1) < 2 * m by omega)
  have hdvd : ¬ (2 * (m : ℤ)) ∣ frequency k := by
    refine (Int.not_dvd_iff_lt_mul_succ _ (by positivity)).mpr ⟨0, ?_⟩
    simpa using And.intro hfpos hflt
  have h := Polynomial.Chebyshev.sumZeroes_T_of_not_dvd hdvd
  simp_rw [Polynomial.Chebyshev.sumZeroes, Polynomial.Chebyshev.T_real_cos] at h
  exact (mul_eq_zero.mp h).resolve_left (div_ne_zero Real.pi_ne_zero hm'.ne')

theorem sum_weight {m : ℕ} (hm : 0 < m) : ∑ i ∈ range m, weight m i = 1 := by
  let q := (m - 1) / 2
  have hm' : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  have hc :
      (∑ i ∈ range m, ∑ k ∈ range q,
          Real.cos ((frequency k : ℝ) * angle m i) / denominator k) = 0 := by
    rw [sum_comm]
    refine sum_eq_zero fun k hk => ?_
    rw [← sum_div, mode_sum_zero hm (mem_range.mp hk), zero_div]
  simp only [weight, ← sum_div, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]
  rw [← mul_sum, hc, mul_zero, sub_zero, div_self hm']

open Polynomial.Chebyshev

private theorem integral_sin_int_mul (r : ℤ) :
    (∫ θ in (0 : ℝ)..Real.pi, Real.sin ((r : ℝ) * θ)) =
      (1 - Real.cos ((r : ℝ) * Real.pi)) / (r : ℝ) := by
  by_cases hr : r = 0
  · simp [hr]
  · rw [intervalIntegral.integral_comp_mul_left Real.sin (Int.cast_ne_zero.mpr hr)]
    simp [integral_sin, div_eq_mul_inv, mul_comm]

private theorem integral_eval_T_volume (n : ℕ) :
    (∫ x in (-1 : ℝ)..1, (T ℝ (n : ℤ)).eval x) =
      (1 + Real.cos ((n : ℝ) * Real.pi)) / (1 - (n : ℝ) ^ 2) := by
  have hsub := intervalIntegral.integral_comp_mul_deriv
    (a := 0) (b := Real.pi) (f := Real.cos) (f' := fun θ => -Real.sin θ)
    (g := fun x => (T ℝ (n : ℤ)).eval x)
    (fun θ _ => Real.hasDerivAt_cos θ) (by fun_prop) (by fun_prop)
  simp only [Function.comp_apply, Real.cos_zero, Real.cos_pi, T_real_cos,
    Int.cast_natCast, mul_neg, intervalIntegral.integral_neg] at hsub
  rw [intervalIntegral.integral_symm (a := -1) (b := 1), neg_inj] at hsub
  rw [← hsub]
  have htrig (θ : ℝ) :
      Real.cos ((n : ℝ) * θ) * Real.sin θ =
        (Real.sin ((((1 : ℤ) + n : ℤ) : ℝ) * θ) +
          Real.sin ((((1 : ℤ) - n : ℤ) : ℝ) * θ)) / 2 := by
    push_cast
    rw [add_mul, sub_mul, one_mul, Real.sin_add, Real.sin_sub]
    ring
  simp_rw [htrig]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_sin_int_mul, integral_sin_int_mul]
  push_cast
  rw [add_mul, sub_mul, one_mul, Real.cos_add, Real.cos_sub]
  simp only [Real.cos_pi, Real.sin_pi, zero_mul, add_zero, sub_zero, neg_one_mul, sub_neg_eq_add]
  by_cases hn : n = 1
  · norm_num [hn]
  · have hcast : (n : ℝ) ≠ 1 := by exact_mod_cast hn
    have hplus : (1 : ℝ) + n ≠ 0 := by positivity
    have hminus : (1 : ℝ) - n ≠ 0 := sub_ne_zero.mpr hcast.symm
    have hsq : (1 : ℝ) - (n : ℝ) ^ 2 ≠ 0 := by
      rw [show (1 : ℝ) - (n : ℝ) ^ 2 = (1 + n) * (1 - n) by ring]
      exact mul_ne_zero hplus hminus
    field_simp [hplus, hminus, hsq]
    ring

private theorem frequency_eq_natCast (k : ℕ) :
    frequency k = ((2 * (k + 1) : ℕ) : ℤ) := by
  unfold frequency
  push_cast
  ring

private def correction (q : ℕ) : ℝ[X] :=
  1 - 2 * ∑ k ∈ range q, (denominator k)⁻¹ • T ℝ (frequency k)

private theorem correction_eval_cos (q : ℕ) (θ : ℝ) :
    (correction q).eval (Real.cos θ) =
      1 - 2 * ∑ k ∈ range q, Real.cos ((frequency k : ℝ) * θ) / denominator k := by
  simp only [correction, eval_sub, eval_mul, eval_one, eval_ofNat, eval_finsetSum, eval_smul,
    smul_eq_mul, T_real_cos, div_eq_inv_mul]

private theorem natDegree_correction_le (q : ℕ) :
    (correction q).natDegree ≤ 2 * q := by
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · simp
  · refine natDegree_mul_le_of_le (p := (2 : ℝ[X])) (m := 0) (by simp) ?_ |>.trans_eq (zero_add _)
    refine natDegree_sum_le_of_forall_le (range q) _ fun k hk => ?_
    refine (natDegree_smul_le _ _).trans ?_
    rw [natDegree_T, frequency_eq_natCast, Int.natAbs_natCast]
    have := mem_range.mp hk
    omega

private theorem integral_correction_mul (q : ℕ) (p : ℝ[X]) :
    (∫ x, ((correction q) * p).eval x ∂measureT) =
      (∫ x, p.eval x ∂measureT) -
        2 * ∑ k ∈ range q,
          (∫ x, (T ℝ (frequency k)).eval x * p.eval x ∂measureT) / denominator k := by
  have heval (x : ℝ) :
      ((correction q) * p).eval x =
        p.eval x - 2 * ∑ k ∈ range q, (denominator k)⁻¹ *
          ((T ℝ (frequency k)).eval x * p.eval x) := by
    simp only [correction, eval_mul, eval_sub, eval_ofNat, eval_finsetSum,
      eval_smul, smul_eq_mul, sub_mul, one_mul, mul_assoc, sum_mul]
  simp_rw [heval]
  rw [MeasureTheory.integral_sub (integrable_measureT (by fun_prop))
    (integrable_measureT (by fun_prop)), MeasureTheory.integral_const_mul,
    MeasureTheory.integral_finsetSum]
  · simp_rw [MeasureTheory.integral_const_mul, div_eq_mul_inv, mul_comm]
  · exact fun k _ => integrable_measureT (by fun_prop)

private theorem integral_correction_mode {m n : ℕ} (hn : n < m) :
    (∫ x, (correction ((m - 1) / 2) * T ℝ (n : ℤ)).eval x ∂measureT) =
      Real.pi / 2 * (∫ x in (-1 : ℝ)..1, (T ℝ (n : ℤ)).eval x) := by
  let q := (m - 1) / 2
  rw [integral_correction_mul, integral_eval_T_volume]
  simp_rw [frequency_eq_natCast]
  by_cases hn0 : n = 0
  · subst n
    have hsum :
        (∑ k ∈ range q,
          (∫ x, (T ℝ ((2 * (k + 1) : ℕ) : ℤ)).eval x * (T ℝ (0 : ℤ)).eval x ∂measureT)
            / denominator k) = 0 := by
      refine sum_eq_zero fun k _ => ?_
      have hne : 2 * (k + 1) ≠ (0 : ℕ) := by omega
      simpa only [Nat.cast_zero, zero_div] using
        congrArg (fun v : ℝ => v / denominator k)
          (integral_eval_T_real_mul_eval_T_real_measureT_of_ne hne)
    rw [Nat.cast_zero, hsum, integral_eval_T_real_measureT_zero]
    norm_num
  have hz : (n : ℤ) ≠ 0 := by exact_mod_cast hn0
  rw [integral_eval_T_real_measureT_of_ne_zero hz, Real.cos_nat_mul_pi]
  rcases Nat.even_or_odd n with heven | hodd
  · have hcos : (-1 : ℝ) ^ n = 1 := heven.neg_one_pow
    obtain ⟨j, hj⟩ := heven
    let k := j - 1
    have hkn : 2 * (k + 1) = n := by dsimp [k]; omega
    have hk : k ∈ range q := by
      apply mem_range.mpr
      dsimp [q]
      omega
    rw [sum_eq_single_of_mem k hk]
    · rw [hkn, integral_T_real_mul_self_measureT_of_ne_zero hn0, hcos]
      have hd : denominator k = (n : ℝ) ^ 2 - 1 := by
        have hcast : (2 : ℝ) * ((k : ℝ) + 1) = (n : ℝ) := by exact_mod_cast hkn
        unfold denominator
        rw [← hcast]
        ring
      rw [hd]
      have hsign : 1 - (n : ℝ) ^ 2 = -((n : ℝ) ^ 2 - 1) := by ring
      rw [hsign, div_neg, sub_eq_add_neg]
      ring
    · intro l _ hlk
      have hne : 2 * (l + 1) ≠ n := by omega
      rw [integral_eval_T_real_mul_eval_T_real_measureT_of_ne hne, zero_div]
  · have hsum :
        (∑ k ∈ range q,
          (∫ x, (T ℝ ((2 * (k + 1) : ℕ) : ℤ)).eval x * (T ℝ (n : ℤ)).eval x ∂measureT)
            / denominator k) = 0 := by
      refine sum_eq_zero fun k _ => ?_
      have hne : 2 * (k + 1) ≠ n := by obtain ⟨j, hj⟩ := hodd; omega
      rw [integral_eval_T_real_mul_eval_T_real_measureT_of_ne hne, zero_div]
    rw [hsum, hodd.neg_one_pow]
    simp

private theorem integral_correction_eq {m : ℕ} {p : ℝ[X]} (hp : p.degree < m) :
    (∫ x, (correction ((m - 1) / 2) * p).eval x ∂measureT) =
      Real.pi / 2 * (∫ x in (-1 : ℝ)..1, p.eval x) := by
  have hmem : p ∈ degreeLT ℝ m := mem_degreeLT.mpr hp
  rw [← Sequence.span_degreeLT (chebyshevTSequence ℝ) (by simp),
    show Set.Iio m = Finset.range m by simp,
    Submodule.mem_span_image_finset_iff_exists_fun'] at hmem
  obtain ⟨c, rfl⟩ := hmem
  let W := correction ((m - 1) / 2)
  have heval (x : ℝ) :
      (W * ∑ i ∈ range m, c i • chebyshevTSequence ℝ i).eval x =
        ∑ i ∈ range m, c i * (W * T ℝ (i : ℤ)).eval x := by
    simp only [eval_mul, eval_finsetSum, eval_smul, smul_eq_mul, mul_sum, chebyshevTSequence]
    refine sum_congr rfl fun i _ => ?_
    ring
  change (∫ x, (W * ∑ i ∈ range m, c i • chebyshevTSequence ℝ i).eval x ∂measureT) = _
  simp_rw [heval]
  simp only [eval_finsetSum, eval_smul, smul_eq_mul, chebyshevTSequence]
  rw [MeasureTheory.integral_finsetSum _
      (fun i _ => integrable_measureT (by fun_prop)),
    intervalIntegral.integral_finsetSum (fun i _ =>
      Continuous.intervalIntegrable (by fun_prop) _ _), mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [MeasureTheory.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_correction_mode (mem_range.mp hi)]
  ring

/-- The positive cosine quadrature integrates every real polynomial of degree below its node count. -/
theorem polynomial_exactness {m : ℕ} (hm : 0 < m) (p : ℝ[X]) (hp : p.degree < m) :
    (∑ i ∈ range m, weight m i * p.eval (node m i)) = ∫ t in (1 : ℝ)..2, p.eval t := by
  let affine : ℝ[X] := C (3 / 2) + C (1 / 2) * X
  let p' := p.comp affine
  let W := correction ((m - 1) / 2)
  have heval (x : ℝ) : p'.eval x = p.eval (3 / 2 + x / 2) := by
    rw [show p' = p.comp affine from rfl, eval_comp]
    congr 1
    simp [affine]
    ring
  have ha : affine.natDegree ≤ 1 := by
    exact natDegree_add_le_of_le (m := 0) (by simp)
      ((natDegree_C_mul_le _ _).trans (by simp))
  have hpNat : p.natDegree < m := by
    by_cases hp0 : p = 0
    · simpa [hp0] using hm
    · exact (natDegree_lt_iff_degree_lt hp0).mpr hp
  have hp'Nat : p'.natDegree < m :=
    (natDegree_comp_le.trans (Nat.mul_le_mul_left _ ha)).trans_lt (by simpa using hpNat)
  have hp' : p'.degree < m :=
    degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hp'Nat)
  have hprodNat : (W * p').natDegree < 2 * m := by
    have hW := natDegree_correction_le ((m - 1) / 2)
    have hmul : (W * p').natDegree ≤ W.natDegree + p'.natDegree := natDegree_mul_le
    change W.natDegree ≤ 2 * ((m - 1) / 2) at hW
    omega
  have hprod : (W * p').degree < 2 * m :=
    degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hprodNat)
  have hquad :
      sumZeroes m (W * p') = Real.pi * (∑ i ∈ range m, weight m i * p.eval (node m i)) := by
    rw [sumZeroes, mul_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    change Real.pi / (m : ℝ) * (W * p').eval (Real.cos (angle m i)) = _
    simp only [W, eval_mul, correction_eval_cos, heval, node, weight]
    ring
  have hsub :
      (1 / 2 : ℝ) * (∫ x in (-1 : ℝ)..1, p'.eval x) = ∫ t in (1 : ℝ)..2, p.eval t := by
    simp_rw [heval]
    convert intervalIntegral.inv_mul_integral_comp_add_div
      (a := -1) (b := 1) (f := fun t => p.eval t) 2 (3 / 2) using 1 <;> norm_num
  apply mul_left_cancel₀ Real.pi_ne_zero
  calc
    _ = sumZeroes m (W * p') := hquad.symm
    _ = ∫ x, (W * p').eval x ∂measureT := (integral_eq_sumZeroes hm.ne' hprod).symm
    _ = Real.pi / 2 * (∫ x in (-1 : ℝ)..1, p'.eval x) := integral_correction_eq hp'
    _ = _ := by rw [← hsub]; ring


open MeasureTheory

/-- Every existing midpoint-cosine node belongs to the integration interval. -/
theorem node_mem_Icc (m i : ℕ) : node m i ∈ Set.Icc (1 : ℝ) 2 := by
  unfold node
  exact ⟨by linarith [Real.neg_one_le_cos (angle m i)],
    by linarith [Real.cos_le_one (angle m i)]⟩

private theorem ofReal_center :
    ((3 / 2 : ℝ) : ℂ) = (3 / 2 : ℂ) := by
  norm_num

private theorem norm_sub_center_le {t : ℝ} (ht : t ∈ Set.Icc (1 : ℝ) 2) :
    ‖(t : ℂ) - (3 / 2 : ℂ)‖ ≤ 1 / 2 := by
  rw [← ofReal_center, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩

private def centeredTaylorCoeff (f : ℂ → ℂ) (n : ℕ) : ℂ :=
  (n.factorial : ℂ)⁻¹ * iteratedDeriv n f (3 / 2 : ℂ)

private def centeredPartial (m : ℕ) (a : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑ k ∈ range m, a k * (z - (3 / 2 : ℂ)) ^ k

/-- Cauchy's estimate on the circle of radius one, divided by the factorial. -/
private theorem centeredTaylorCoeff_norm_le {f : ℂ → ℂ} {M : ℝ}
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall (3 / 2 : ℂ) 1))
    (hbound : ∀ z ∈ Metric.closedBall (3 / 2 : ℂ) 1, ‖f z‖ ≤ M)
    (n : ℕ) : ‖centeredTaylorCoeff f n‖ ≤ M := by
  have hd : DiffContOnCl ℂ f (Metric.ball (3 / 2 : ℂ) 1) :=
    hf.differentiableOn.diffContOnCl_ball (by intro z hz; exact hz)
  have hC := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
    n (by norm_num : (0 : ℝ) < 1) hd
    (fun z hz => hbound z (Metric.sphere_subset_closedBall hz))
  simp only [one_pow, div_one] at hC
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  rw [centeredTaylorCoeff, norm_mul, norm_inv, Complex.norm_natCast, ← div_eq_inv_mul]
  exact (div_le_iff₀ hfac).mpr (by simpa only [mul_comm] using hC)

/-- Uniform remainder after the first `m` Taylor coefficients, on the half-radius disc. -/
private theorem centeredTaylor_remainder_le {f : ℂ → ℂ} {M : ℝ}
    (hM : 0 ≤ M)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall (3 / 2 : ℂ) 1))
    (hbound : ∀ z ∈ Metric.closedBall (3 / 2 : ℂ) 1, ‖f z‖ ≤ M)
    (m : ℕ) {z : ℂ} (hz : ‖z - (3 / 2 : ℂ)‖ ≤ 1 / 2) :
    ‖f z - centeredPartial m (centeredTaylorCoeff f) z‖ ≤ 2 * M / (2 : ℝ) ^ m := by
  have hd : DifferentiableOn ℂ f (Metric.ball (3 / 2 : ℂ) 1) :=
    (hf.mono Metric.ball_subset_closedBall).differentiableOn
  have hmem : z ∈ Metric.ball (3 / 2 : ℂ) 1 :=
    mem_ball_iff_norm.mpr (hz.trans_lt (by norm_num))
  have hs : HasSum (fun n : ℕ =>
      centeredTaylorCoeff f n * (z - (3 / 2 : ℂ)) ^ n) (f z) := by
    simpa only [centeredTaylorCoeff, smul_eq_mul, mul_assoc, mul_left_comm, mul_comm]
      using Complex.hasSum_taylorSeries_on_ball hd hmem
  have htail : HasSum (fun n : ℕ =>
      centeredTaylorCoeff f (n + m) * (z - (3 / 2 : ℂ)) ^ (n + m))
      (f z - centeredPartial m (centeredTaylorCoeff f) z) := by
    simpa only [centeredPartial] using (hasSum_nat_add_iff' m).mpr hs
  have hgeo : HasSum (fun n : ℕ =>
      (M * (1 / 2 : ℝ) ^ m) * (1 / 2 : ℝ) ^ n)
      (2 * M / (2 : ℝ) ^ m) := by
    have h := HasSum.mul_left (M * (1 / 2 : ℝ) ^ m) hasSum_geometric_two
    have heq : M * (1 / 2 : ℝ) ^ m * 2 = 2 * M / (2 : ℝ) ^ m := by
      rw [div_pow, one_pow]
      ring
    rw [heq] at h
    exact h
  refine htail.norm_le_of_bounded hgeo (fun n => ?_)
  rw [norm_mul, norm_pow]
  calc
    ‖centeredTaylorCoeff f (n + m)‖ * ‖z - (3 / 2 : ℂ)‖ ^ (n + m) ≤
        M * (1 / 2 : ℝ) ^ (n + m) :=
      mul_le_mul (centeredTaylorCoeff_norm_le hf hbound (n + m))
        (pow_le_pow_left₀ (norm_nonneg _) hz _) (by positivity) hM
    _ = _ := by rw [pow_add]; ring

private def realCenteredPolynomial (m : ℕ) (a : ℕ → ℝ) : ℝ[X] :=
  ∑ k ∈ range m, C (a k) * (X - C (3 / 2 : ℝ)) ^ k

private theorem realCenteredPolynomial_degree_lt {m : ℕ} (hm : 0 < m)
    (a : ℕ → ℝ) : (realCenteredPolynomial m a).degree < m := by
  have hbase : (X - C (3 / 2 : ℝ) : ℝ[X]).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (by simp)
  have hdeg : (realCenteredPolynomial m a).natDegree ≤ m - 1 := by
    unfold realCenteredPolynomial
    refine natDegree_sum_le_of_forall_le (range m) _ (fun k hk => ?_)
    have hpow : ((X - C (3 / 2 : ℝ) : ℝ[X]) ^ k).natDegree ≤ k := by
      simpa only [mul_one] using natDegree_pow_le_of_le k hbase
    exact (natDegree_C_mul_le _ _).trans (hpow.trans (by
      have hk' := mem_range.mp hk
      omega))
  have hlt : (realCenteredPolynomial m a).natDegree < m := by omega
  exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hlt)

private theorem centeredPartial_continuous (m : ℕ) (a : ℕ → ℂ) :
    Continuous (fun t : ℝ => centeredPartial m a (t : ℂ)) := by
  unfold centeredPartial
  exact continuous_finsetSum _ fun k _ =>
    continuous_const.mul ((Complex.continuous_ofReal.sub continuous_const).pow k)

private theorem centeredPartial_re (m : ℕ) (a : ℕ → ℂ) (t : ℝ) :
    (centeredPartial m a (t : ℂ)).re =
      (realCenteredPolynomial m (fun k => (a k).re)).eval t := by
  simp only [centeredPartial, realCenteredPolynomial, eval_finsetSum, eval_mul, eval_C,
    eval_pow, eval_sub, eval_X, ← ofReal_center, ← Complex.ofReal_sub,
    ← Complex.ofReal_pow, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]

private theorem centeredPartial_im (m : ℕ) (a : ℕ → ℂ) (t : ℝ) :
    (centeredPartial m a (t : ℂ)).im =
      (realCenteredPolynomial m (fun k => (a k).im)).eval t := by
  simp only [centeredPartial, realCenteredPolynomial, eval_finsetSum, eval_mul, eval_C,
    eval_pow, eval_sub, eval_X, ← ofReal_center, ← Complex.ofReal_sub,
    ← Complex.ofReal_pow, Complex.im_sum, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, zero_add]

/-- Apply real polynomial exactness separately to the real and imaginary coefficients. -/
private theorem complex_centered_polynomial_exactness {m : ℕ} (hm : 0 < m) (a : ℕ → ℂ) :
    (∑ i ∈ range m, (weight m i : ℂ) * centeredPartial m a (node m i : ℂ)) =
      ∫ t in (1 : ℝ)..2, centeredPartial m a (t : ℂ) := by
  have hpInt : IntervalIntegrable (fun t : ℝ => centeredPartial m a (t : ℂ))
      volume 1 2 := (centeredPartial_continuous m a).intervalIntegrable _ _
  have hre := intervalIntegral.intervalIntegral_re hpInt
  have him := intervalIntegral.intervalIntegral_im hpInt
  rw [RCLike.re_eq_complex_re] at hre
  rw [RCLike.im_eq_complex_im] at him
  apply Complex.ext
  · rw [← hre]
    simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, centeredPartial_re]
    exact polynomial_exactness hm _ (realCenteredPolynomial_degree_lt hm _)
  · rw [← him]
    simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, centeredPartial_im]
    exact polynomial_exactness hm _ (realCenteredPolynomial_degree_lt hm _)

/-- Quantitative analytic quadrature error for the positive midpoint-cosine grid.

The closed disc of radius one centered at `3/2` contains the real interval and
all quadrature nodes within its half-radius disc. The bound applies to the
analytic kernels for sparse Mangoldt and Báez–Duarte quadrature whenever the
specified analytic-neighborhood and uniform disk bound hypotheses hold. -/
theorem analytic_quadrature_error {m : ℕ} (hm : 0 < m) {f : ℂ → ℂ} {M : ℝ}
    (hM : 0 ≤ M)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall (3 / 2 : ℂ) 1))
    (hbound : ∀ z ∈ Metric.closedBall (3 / 2 : ℂ) 1, ‖f z‖ ≤ M) :
    ‖(∫ t in (1 : ℝ)..2, f (t : ℂ)) -
      ∑ i ∈ range m, (weight m i : ℂ) * f (node m i : ℂ)‖ ≤
      4 * M / (2 : ℝ) ^ m := by
  let g : ℝ → ℂ := fun t => f (t : ℂ)
  let p : ℝ → ℂ := fun t => centeredPartial m (centeredTaylorCoeff f) (t : ℂ)
  let r : ℝ → ℂ := fun t => g t - p t
  let B : ℝ := 2 * M / (2 : ℝ) ^ m
  have hrem (t : ℝ) (ht : t ∈ Set.Icc (1 : ℝ) 2) : ‖r t‖ ≤ B :=
    centeredTaylor_remainder_le hM hf hbound m (norm_sub_center_le ht)
  have hcont : ContinuousOn g (Set.Icc (1 : ℝ) 2) := by
    exact hf.continuousOn.comp' Complex.continuous_ofReal.continuousOn
      (fun t ht => mem_closedBall_iff_norm.mpr
        ((norm_sub_center_le ht).trans (by norm_num)))
  have hgInt : IntervalIntegrable g volume 1 2 :=
    ContinuousOn.intervalIntegrable_of_Icc (by norm_num) hcont
  have hpInt : IntervalIntegrable p volume 1 2 :=
    (centeredPartial_continuous m (centeredTaylorCoeff f)).intervalIntegrable _ _
  have hpExact : (∑ i ∈ range m, (weight m i : ℂ) * p (node m i)) =
      ∫ t in (1 : ℝ)..2, p t :=
    complex_centered_polynomial_exactness hm (centeredTaylorCoeff f)
  have hIntegral : ‖∫ t in (1 : ℝ)..2, r t‖ ≤ B := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := r) (a := 1) (b := 2) (C := B) (fun t ht => by
        apply hrem
        rw [Set.uIoc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at ht
        exact ⟨ht.1.le, ht.2⟩)
    norm_num at h
    exact h
  have hQuadrature : ‖∑ i ∈ range m, (weight m i : ℂ) * r (node m i)‖ ≤ B := by
    calc
      _ ≤ ∑ i ∈ range m, ‖(weight m i : ℂ) * r (node m i)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ i ∈ range m, weight m i * B := by
        refine sum_le_sum (fun i _ => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (weight_pos hm i).le]
        exact mul_le_mul_of_nonneg_left (hrem _ (node_mem_Icc m i)) (weight_pos hm i).le
      _ = B := by rw [← sum_mul, sum_weight hm, one_mul]
  have hIntegralSub : (∫ t in (1 : ℝ)..2, r t) =
      (∫ t in (1 : ℝ)..2, g t) - ∫ t in (1 : ℝ)..2, p t :=
    intervalIntegral.integral_sub hgInt hpInt
  have hQuadratureSub : (∑ i ∈ range m, (weight m i : ℂ) * r (node m i)) =
      (∑ i ∈ range m, (weight m i : ℂ) * g (node m i)) -
        (∑ i ∈ range m, (weight m i : ℂ) * p (node m i)) := by
    simp only [r, mul_sub, sum_sub_distrib]
  have herror :
      (∫ t in (1 : ℝ)..2, g t) - (∑ i ∈ range m, (weight m i : ℂ) * g (node m i)) =
      (∫ t in (1 : ℝ)..2, r t) - (∑ i ∈ range m, (weight m i : ℂ) * r (node m i)) := by
    rw [hIntegralSub, hQuadratureSub, hpExact]
    abel
  change ‖(∫ t in (1 : ℝ)..2, g t) -
    ∑ i ∈ range m, (weight m i : ℂ) * g (node m i)‖ ≤ _
  rw [herror]
  calc
    _ ≤ ‖∫ t in (1 : ℝ)..2, r t‖ +
        ‖∑ i ∈ range m, (weight m i : ℂ) * r (node m i)‖ := norm_sub_le _ _
    _ ≤ B + B := add_le_add hIntegral hQuadrature
    _ = _ := by dsimp [B]; ring

end

end PositiveCosineQuadratureDraft
