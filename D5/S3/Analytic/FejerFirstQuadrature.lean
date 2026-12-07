/- GID: D5/S3/Analytic/FejerFirstQuadrature
   generality: G
   mirror-B: D5/B/S3/Analytic/FejerFirstQuadrature
   mirror-E: none(waiver:universal-quadrature-identity)
   anchors: []
   utility: none
   digest: Positive Fejér first-rule weights integrate low-degree polynomials on [1,2]. -/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.ChebyshevGauss
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Fejér's first quadrature rule on the unit dyadic block

The midpoint cosine nodes and ordinary Lebesgue weights are the affine image
of Fejér's first rule. See Waldvogel, *Fast Construction of the Fejér and
Clenshaw–Curtis Quadrature Rules*, §2. The Chebyshev–Gauss rule supplies the
discrete orthogonality. The Lebesgue moments supply the coefficients and a
telescoping bound proves strict positivity.
-/

set_option autoImplicit false

noncomputable section

namespace D5.S3.Analytic.FejerFirstQuadrature

open Finset Polynomial Polynomial.Chebyshev Real MeasureTheory
open scoped BigOperators Interval

/-- Affine midpoint cosine nodes in the interval from one to two. -/
def node {m : ℕ} (i : Fin m) : ℝ :=
  3 / 2 + cos (π * ((i : ℝ) + 1 / 2) / (m : ℝ)) / 2

private def abscissa (m i : ℕ) : ℝ :=
  cos ((2 * (i : ℝ) + 1) / (2 * (m : ℝ)) * π)

private theorem node_eq {m : ℕ} (i : Fin m) :
    node i = 3 / 2 + abscissa m i / 2 := by
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast i.pos.ne'
  unfold node abscissa
  rw [show π * ((i : ℝ) + 1 / 2) / (m : ℝ) =
    (2 * (i : ℝ) + 1) / (2 * (m : ℝ)) * π by
      field_simp]

private def mode (k : ℕ) : ℝ[X] := T ℝ (k : ℤ)

private def coefficient (r : ℕ) : ℝ := 2 / (4 * ((r : ℝ) + 1) ^ 2 - 1)

/-- The Fejér-I weight, scaled to an interval of length one. -/
def weight {m : ℕ} (i : Fin m) : ℝ :=
  (1 - ∑ r ∈ range ((m - 1) / 2),
      coefficient r * (mode (2 * (r + 1))).eval (abscissa m i)) / (m : ℝ)

private theorem coefficient_sum (q : ℕ) :
    ∑ r ∈ range q, coefficient r = 1 - 1 / (2 * (q : ℝ) + 1) := by
  induction q with
  | zero => simp
  | succ q ih =>
      rw [sum_range_succ, ih]
      push_cast
      have ha : (0 : ℝ) ≤ q := Nat.cast_nonneg _
      unfold coefficient
      have hb : (4 * ((q : ℝ) + 1) ^ 2 - 1) ≠ 0 := by nlinarith
      field_simp
      ring

private theorem weight_pos {m : ℕ} (i : Fin m) : 0 < weight i := by
  have hm : (0 : ℝ) < m := by exact_mod_cast i.pos
  unfold weight
  refine div_pos ?_ hm
  have h := sum_le_sum (s := range ((m - 1) / 2)) (fun r _ => show
      coefficient r * (mode (2 * (r + 1))).eval (abscissa m i) ≤ coefficient r from by
    have hc : 0 ≤ coefficient r := by
      unfold coefficient
      have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg _
      exact div_nonneg (by norm_num) (by nlinarith)
    apply mul_le_of_le_one_right hc
    rw [mode, abscissa, T_real_cos]
    exact cos_le_one _)
  rw [coefficient_sum] at h
  have : (0 : ℝ) < 1 / (2 * (((m - 1) / 2 : ℕ) : ℝ) + 1) := by positivity
  linarith

private theorem discrete_pairing {m k l : ℕ} (hm : 0 < m) (hk : k < m) (hl : l < m) :
    (∑ i : Fin m, (mode k).eval (abscissa m i) * (mode l).eval (abscissa m i)) =
      if k = l then if k = 0 then (m : ℝ) else (m : ℝ) / 2 else 0 := by
  have hd : (mode k * mode l).degree < (2 * m : ℕ) := by
    apply lt_of_le_of_lt degree_le_natDegree
    have h := natDegree_mul_le (p := mode k) (q := mode l)
    have hn : (mode k * mode l).natDegree < 2 * m := by
      simp only [mode, natDegree_T, Int.natAbs_natCast] at h ⊢
      omega
    exact WithBot.coe_lt_coe.mpr hn
  have h := integral_eq_sumZeroes hm.ne' hd
  simp only [eval_mul, sumZeroes, ← Fin.sum_univ_eq_sum_range] at h
  change (∫ x, (mode k).eval x * (mode l).eval x ∂measureT) =
    (π / (m : ℝ)) *
      ∑ i : Fin m, (mode k).eval (abscissa m i) * (mode l).eval (abscissa m i) at h
  have hπ : π / (m : ℝ) ≠ 0 := by positivity
  apply (mul_right_inj' hπ).mp
  rw [← h]
  by_cases hkl : k = l
  · subst l
    by_cases hk0 : k = 0
    · subst k
      simpa [mode, show π / (m : ℝ) * (m : ℝ) = π by
        exact div_mul_cancel₀ _ (by positivity)] using integral_eval_T_real_mul_self_measureT_zero
    · simp only [ite_true, ite_eq_right hk0]
      rw [show (∫ x, (mode k).eval x * (mode k).eval x ∂measureT) = π / 2 from
        integral_T_real_mul_self_measureT_of_ne_zero hk0]
      field_simp
  · simpa [mode, hkl] using integral_eval_T_real_mul_eval_T_real_measureT_of_ne hkl

private theorem discrete_mean {m k : ℕ} (hm : 0 < m) (hk : k < m) :
    (∑ i : Fin m, (mode k).eval (abscissa m i)) = if k = 0 then (m : ℝ) else 0 := by
  have h := discrete_pairing (l := 0) hm hk hm
  by_cases hk0 : k = 0
  · simp [mode, hk0]
  · simpa [mode, hk0] using h

private theorem weighted_mode {m k : ℕ} (hm : 0 < m) (hk : k < m) :
    (∑ i : Fin m, weight i * (mode k).eval (abscissa m i)) =
      if k % 2 = 0 then 1 / (1 - (k : ℝ) ^ 2) else 0 := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hrange (r : ℕ) (hr : r ∈ range ((m - 1) / 2)) : 2 * (r + 1) < m := by
    simp only [mem_range] at hr
    omega
  have h (r : ℕ) (hr : r ∈ range ((m - 1) / 2)) :
      (∑ i : Fin m, (mode (2 * (r + 1))).eval (abscissa m i) *
        (mode k).eval (abscissa m i)) = if 2 * (r + 1) = k then (m : ℝ) / 2 else 0 := by
    simpa using discrete_pairing hm (hrange r hr) hk
  simp only [weight, div_mul_eq_mul_div, ← sum_div, sub_mul, one_mul, sum_sub_distrib,
    sum_mul, mul_assoc]
  rw [sum_comm (s := univ), discrete_mean hm hk]
  simp_rw [← mul_sum]
  rw [sum_congr rfl fun r hr => congrArg (coefficient r * ·) (h r hr)]
  simp only [mul_ite, mul_zero]
  by_cases hk0 : k = 0
  · subst k
    simp [hm']
  by_cases hk2 : k % 2 = 0
  · let r := k / 2 - 1
    have he : 2 * (r + 1) = k := by dsimp [r]; omega
    have hr : r ∈ range ((m - 1) / 2) := by rw [mem_range]; omega
    have hu (s : ℕ) (_ : s ∈ range ((m - 1) / 2)) (hs : s ≠ r) :
        (if 2 * (s + 1) = k then coefficient s * ((m : ℝ) / 2) else 0) = 0 := by
      rw [ite_eq_right (by omega)]
    rw [sum_eq_single_of_mem r hr hu, ite_eq_left he, ite_eq_right hk0, ite_eq_left hk2]
    rw [← he]
    push_cast
    have hr' : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    have hd : 4 * ((r : ℝ) + 1) ^ 2 - 1 ≠ 0 := by nlinarith
    rw [show 1 - (2 * ((r : ℝ) + 1)) ^ 2 =
      -(4 * ((r : ℝ) + 1) ^ 2 - 1) by ring]
    unfold coefficient
    field_simp [hm', hd]
    ring
  · rw [ite_eq_right hk2, ite_eq_right hk0]
    have he (r : ℕ) : ¬ 2 * (r + 1) = k := by omega
    simp [he]

private theorem lebesgue_mode (k : ℕ) :
    (∫ x in (-1 : ℝ)..1, (mode k).eval x) =
      2 * (if k % 2 = 0 then 1 / (1 - (k : ℝ) ^ 2) else 0) := by
  have hsub := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := π)
    (f := cos) (f' := fun t => -sin t) (g := (mode k).eval)
    (fun t _ => hasDerivAt_cos t) (by fun_prop) (by fun_prop)
  simp only [Function.comp_apply, cos_zero, cos_pi, mode, T_real_cos, Int.cast_natCast,
    mul_neg, intervalIntegral.integral_neg, intervalIntegral.integral_symm (-1 : ℝ) 1] at hsub
  have he : (∫ x in (-1 : ℝ)..1, (mode k).eval x) =
      ∫ t in 0..π, cos ((k : ℝ) * t) * sin t := by
    simpa only [mode, neg_inj] using hsub.symm
  rw [he]
  by_cases hk : k = 1
  · subst k
    rw [ite_eq_right (by decide : ¬ 1 % 2 = 0)]
    simp only [Nat.cast_one, one_mul, mul_zero]
    calc
      _ = ∫ t in 0..π, sin t * cos t :=
        intervalIntegral.integral_congr fun t _ => mul_comm _ _
      _ = 0 := by rw [integral_sin_mul_cos₁]; simp
  have hc (t : ℝ) : HasDerivAt
      (fun t => -cos t * cos ((k : ℝ) * t) - (k : ℝ) * sin t * sin ((k : ℝ) * t))
      ((1 - (k : ℝ) ^ 2) * (cos ((k : ℝ) * t) * sin t)) t := by
    convert ((hasDerivAt_cos t).neg.mul
      ((hasDerivAt_cos ((k : ℝ) * t)).comp t ((hasDerivAt_id t).const_mul (k : ℝ)))).sub
      (((hasDerivAt_sin t).const_mul (k : ℝ)).mul
        ((hasDerivAt_sin ((k : ℝ) * t)).comp t ((hasDerivAt_id t).const_mul (k : ℝ)))) using 1
    · rfl
    · simp only [Function.comp_apply, Pi.neg_apply]
      ring
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hc t)
    (show IntervalIntegrable
      (fun t => (1 - (k : ℝ) ^ 2) * (cos ((k : ℝ) * t) * sin t)) volume 0 π from
        Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_const_mul] at hf
  simp only [cos_pi, cos_zero, sin_pi, sin_zero, mul_zero, zero_mul, sub_zero, neg_neg,
    one_mul, neg_mul, sub_neg_eq_add, cos_nat_mul_pi] at hf
  have hk' : (k : ℝ) ≠ 1 := by exact_mod_cast hk
  have hn : 1 - (k : ℝ) ^ 2 ≠ 0 := by
    have hkp : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    intro h
    apply hk'
    nlinarith
  apply (mul_right_inj' hn).mp
  rw [hf]
  by_cases hp : k % 2 = 0
  · obtain ⟨r, hr⟩ : ∃ r, k = 2 * r := ⟨k / 2, by omega⟩
    have hs : (-1 : ℝ) ^ k = 1 := by rw [hr, pow_mul]; norm_num
    rw [ite_eq_left hp, hs]
    field_simp [hn]
    norm_num
  · obtain ⟨r, hr⟩ : ∃ r, k = 2 * r + 1 := ⟨k / 2, by omega⟩
    rw [ite_eq_right hp, hr, pow_succ, pow_mul]
    norm_num

private theorem exact_on_standard_interval {m : ℕ} (hm : 0 < m)
    (p : ℝ[X]) (hp : p.degree < m) :
    (∑ i : Fin m, weight i * p.eval (abscissa m i)) =
      (∫ x in (-1 : ℝ)..1, p.eval x) / 2 := by
  have hmem : p ∈ degreeLT ℝ m := by rwa [mem_degreeLT]
  rw [← Sequence.span_degreeLT (chebyshevTSequence ℝ) (by simp),
    show Set.Iio m = range m by simp, Submodule.mem_span_image_finset_iff_exists_fun'] at hmem
  obtain ⟨c, rfl⟩ := hmem
  change (∑ i : Fin m, weight i *
    (∑ k ∈ range m, c k • mode k).eval (abscissa m i)) =
      (∫ x in (-1 : ℝ)..1, (∑ k ∈ range m, c k • mode k).eval x) / 2
  simp only [eval_finsetSum, eval_smul, smul_eq_mul]
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [mul_sum, mul_left_comm (weight _)]
    rw [sum_comm, sum_div]
    refine sum_congr rfl fun k hk => ?_
    rw [← mul_sum, weighted_mode hm (mem_range.mp hk),
      intervalIntegral.integral_const_mul, lebesgue_mode]
    ring
  · intro k _
    apply Continuous.intervalIntegrable
    fun_prop

private theorem exact_on_block {m : ℕ} (hm : 0 < m) (p : ℝ[X]) (hp : p.degree < m) :
    (∑ i : Fin m, weight i * p.eval (node i)) = ∫ x in (1 : ℝ)..2, p.eval x := by
  let affine : ℝ[X] := C (3 / 2) + C (1 / 2) * X
  have ha : affine.natDegree ≤ 1 := by
    exact (natDegree_add_le _ _).trans (by simp)
  have hdegree : (p.comp affine).degree < m := by
    by_cases hz : p = 0
    · simp [hz]
    have hn : p.natDegree < m := (natDegree_lt_iff_degree_lt hz).mpr hp
    refine lt_of_le_of_lt degree_le_natDegree ?_
    have h : (p.comp affine).natDegree < m :=
      natDegree_comp_le.trans_lt ((Nat.mul_le_mul_left _ ha).trans_lt (by simpa using hn))
    exact_mod_cast h
  have h := exact_on_standard_interval hm (p.comp affine) hdegree
  simp only [eval_comp, affine, eval_add, eval_C, eval_mul, eval_X] at h
  have hn' (i : Fin m) : node i = 3 / 2 + (1 / 2 : ℝ) * abscissa m i := by
    rw [node_eq]
    ring
  simp_rw [hn']
  have hs := intervalIntegral.integral_comp_mul_deriv (a := -1) (b := 1)
    (f := fun x => 3 / 2 + (1 / 2 : ℝ) * x) (f' := fun _ => 1 / 2) (g := p.eval)
    (fun x _ => by
      simpa only [id_eq, mul_one] using
        ((hasDerivAt_id x).const_mul (1 / 2 : ℝ)).const_add (3 / 2))
    (by fun_prop) (by fun_prop)
  rw [show (3 / 2 + (1 / 2 : ℝ) * -1) = 1 by norm_num,
    show (3 / 2 + (1 / 2 : ℝ) * 1) = 2 by norm_num] at hs
  simp only [Function.comp_apply] at hs
  rw [← hs]
  simp_rw [mul_comm _ (1 / 2 : ℝ), intervalIntegral.integral_const_mul]
  calc
    _ = (∫ x in (-1 : ℝ)..1, p.eval (3 / 2 + 1 / 2 * x)) / 2 := h
    _ = _ := by ring

/-- At every positive node count, the positive weights have mass one and
integrate each real polynomial of degree below the node count on `[1,2]`. -/
theorem fejer_first_exact {m : ℕ} (hm : 0 < m) :
    (∀ i : Fin m, 0 < weight i) ∧ (∑ i : Fin m, weight i) = 1 ∧
      ∀ p : ℝ[X], p.degree < m →
        (∑ i : Fin m, weight i * p.eval (node i)) = ∫ x in (1 : ℝ)..2, p.eval x := by
  refine ⟨weight_pos, ?_, exact_on_block hm⟩
  have h := exact_on_block hm 1 (by simpa using hm)
  norm_num at h ⊢
  exact h

end D5.S3.Analytic.FejerFirstQuadrature
