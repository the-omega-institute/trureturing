/- GID: D5/S3/Analytic/ShiftedXiPoisson/NymanCoalescence
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/NymanCoalescence
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.Lagrange]
   utility: none
   digest: Quantify coalescence and classify the limiting shapes of singular grids. -/

import D5.S3.Analytic.ShiftedXiPoisson.NymanPrescribedUpperBlock
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Polynomial Filter
open scoped Topology

noncomputable section

namespace D5.S3.Analytic.ShiftedXiPoisson.NymanCoalescence

open D5.S3.Analytic.Interpolation.UniformCoefficientBudget (interpolate_coeff_mean)
open D5.S3.Analytic.ShiftedXiPoisson.PositiveMultiplicitySamples (kernel)
open D5.S3.Analytic.ShiftedXiPoisson.NymanPrescribedUpperBlock
  (residual coefficient_union_eq_residual residual_smooth residual_odd_bound)

private theorem interpolate_pair_coeff (U : Finset ℝ) (k : ℕ) (hU : U.card = k + 1)
    (A c : ℝ) :
    (Lagrange.interpolate U id (fun x => A * x ^ k + c * x ^ (k + 1))).coeff k =
      A + c * ∑ x ∈ U, x := by
  let q := Lagrange.nodal U id
  let p := C A * X ^ k + C c * X ^ (k + 1)
  let r := p - C c * q
  have hq : q.natDegree = k + 1 := Lagrange.natDegree_nodal.trans hU
  have hqtop : q.coeff (k + 1) = 1 := by
    rw [← hq, coeff_natDegree, (Lagrange.nodal_monic (s := U) (v := id)).leadingCoeff]
  have hp : p.natDegree ≤ k + 1 := by
    apply natDegree_add_le_of_le
    · exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans (Nat.le_succ _))
    · exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _)
  have hqc : (C c * q).natDegree ≤ k + 1 := (natDegree_C_mul_le _ _).trans hq.le
  have hrtop : r.coeff (k + 1) = 0 := by
    simp [r, p, coeff_C_mul, coeff_X_pow, hqtop, Nat.ne_of_lt (Nat.lt_succ_self k)]
  have hr : r.natDegree ≤ k := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with he | hlt
    · exact he ▸ hrtop
    · rw [show r = p - C c * q from rfl, coeff_sub,
        coeff_eq_zero_of_natDegree_lt (hp.trans_lt hlt),
        coeff_eq_zero_of_natDegree_lt (hqc.trans_lt hlt), sub_zero]
  have heq : r = Lagrange.interpolate U id (fun x => A * x ^ k + c * x ^ (k + 1)) := by
    apply Lagrange.eq_interpolate_of_eval_eq Function.injective_id.injOn
    · rw [hU]
      exact (degree_le_of_natDegree_le hr).trans_lt (by exact_mod_cast Nat.lt_succ_self k)
    · intro x hx
      simp [r, p, Lagrange.eval_nodal_at_node (v := id) hx]
  have hqk : q.coeff k = -∑ x ∈ U, x := by
    have h := prod_X_sub_C_coeff_card_pred U id (by rw [hU]; omega)
    simpa [q, Lagrange.nodal_eq, hU] using h
  rw [← heq]
  simp [r, p, coeff_C_mul, coeff_X_pow, hqk, Nat.ne_of_gt (Nat.lt_succ_self k)]

private theorem pair_derivative (k : ℕ) (A c x : ℝ) :
    iteratedDeriv k (fun t => A * t ^ k + c * t ^ (k + 1)) x =
      (k.factorial : ℝ) * (A + c * ((k : ℝ) + 1) * x) := by
  have h : (k + 1).descFactorial k = (k + 1).factorial := by
    simpa using Nat.factorial_mul_descFactorial (n := k + 1) (k := k) (Nat.le_succ k)
  rw [iteratedDeriv_fun_add (by fun_prop) (by fun_prop)]
  simp only [iteratedDeriv_const_mul_field, iteratedDeriv_pow, Nat.descFactorial_self,
    Nat.sub_self, pow_zero, mul_one, h, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_succ, Nat.add_sub_cancel_left, pow_one]
  ring

/-- Subtract a polynomial whose normalized derivative has the desired affine part. -/
private theorem interpolate_affine_comparison (U : Finset ℝ) (k : ℕ)
    (hU : U.card = k + 1) (lo hi A c : ℝ) (f : ℝ → ℝ)
    (hnodes : ∀ x ∈ U, x ∈ Icc lo hi)
    (hsmooth : ∀ x ∈ Icc lo hi, ContDiffAt ℝ k f x) :
    ∃ x ∈ Icc lo hi,
      (Lagrange.interpolate U id f).coeff k - (A + c * ∑ u ∈ U, u) =
        iteratedDeriv k f x / (k.factorial : ℝ) - (A + c * ((k : ℝ) + 1) * x) := by
  let p : ℝ → ℝ := fun x => A * x ^ k + c * x ^ (k + 1)
  have hp : ContDiff ℝ k p := by dsimp [p]; fun_prop
  obtain ⟨x, hx, he⟩ := interpolate_coeff_mean U k hU lo hi (f - p) hnodes
    (fun x hx => (hsmooth x hx).sub hp.contDiffAt)
  rw [map_sub, coeff_sub, interpolate_pair_coeff U k hU A c,
    iteratedDeriv_sub (hsmooth x hx) hp.contDiffAt, pair_derivative] at he
  refine ⟨x, hx, ?_⟩
  have hfac : (0 : ℝ) < k.factorial := by positivity
  apply (mul_right_inj' hfac.ne').mp
  rw [mul_sub, mul_div_cancel₀ _ hfac.ne']
  linarith only [he]

private theorem diff_normalized {f : ℝ → ℝ} {k m : ℕ} {x : ℝ}
    (hf : ContDiffAt ℝ m f x) (hk : k < m) (d : ℝ) :
    HasDerivAt (fun t => iteratedDeriv k f t / d) (iteratedDeriv (k + 1) f x / d) x := by
  have hd : DifferentiableAt ℝ (iteratedDeriv k f) x := by
    rw [iteratedDeriv_eq_equiv_comp]
    apply DifferentiableAt.comp x
    · exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) ℝ).symm.differentiableAt
    · exact hf.differentiableAt_iteratedFDeriv (by exact_mod_cast hk)
  simpa only [iteratedDeriv_succ] using hd.hasDerivAt.div_const d

private theorem cont_normalized {f : ℝ → ℝ} {k m : ℕ} {x : ℝ}
    (hf : ContDiffAt ℝ m f x) (hk : k ≤ m) (d : ℝ) :
    ContinuousAt (fun t => iteratedDeriv k f t / d) x := by
  have hd : ContinuousAt (iteratedDeriv k f) x := by
    rw [iteratedDeriv_eq_equiv_comp]
    exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) ℝ).symm.continuous.continuousAt.comp
      (hf.continuousAt_iteratedFDeriv (by exact_mod_cast hk))
  exact hd.div_const d

private theorem norm_bound_near {f : ℝ → ℝ} {z : ℝ} (hf : ContinuousAt f z) :
    ∃ ρ > 0, ∀ x ∈ Metric.ball z ρ, |f x| ≤ |f z| + 1 := by
  obtain ⟨ρ, hρ, h⟩ := Metric.continuousAt_iff.mp hf 1 zero_lt_one
  refine ⟨ρ, hρ, fun x hx => ?_⟩
  have hdist := h (Metric.mem_ball.mp hx)
  rw [Real.dist_eq] at hdist
  have ht := abs_sub_le (f x) (f z) 0
  simp only [sub_zero] at ht
  linarith

private theorem affine_error {F F' F'' : ℝ → ℝ} {z r M : ℝ}
    (hr : 0 ≤ r) (hM : 0 ≤ M)
    (hF : ∀ x ∈ Icc (z - r) (z + r), HasDerivAt F (F' x) x)
    (hF' : ∀ x ∈ Icc (z - r) (z + r), HasDerivAt F' (F'' x) x)
    (hF'' : ∀ x ∈ Icc (z - r) (z + r), |F'' x| ≤ M)
    {x : ℝ} (hx : x ∈ Icc (z - r) (z + r)) :
    |F x - (F z + F' z * (x - z))| ≤ M * r ^ 2 := by
  have hz : z ∈ Icc (z - r) (z + r) := ⟨by linarith, by linarith⟩
  have hdiff (y : ℝ) (hy : y ∈ Icc (z - r) (z + r)) : |F' y - F' z| ≤ M * r := by
    have hb := (convex_Icc (z - r) (z + r)).norm_image_sub_le_of_norm_deriv_le
      (fun t ht => (hF' t ht).differentiableAt)
      (fun t ht => by rw [(hF' t ht).deriv, Real.norm_eq_abs]; exact hF'' t ht) hz hy
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hb
    have ha : |y - z| ≤ r := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    exact hb.trans (mul_le_mul_of_nonneg_left ha hM)
  let E := fun t => F t - (F z + F' z * (t - z))
  have hE (t : ℝ) (ht : t ∈ Icc (z - r) (z + r)) :
      HasDerivAt E (F' t - F' z) t := by
    simpa [E] using (hF t ht).sub
      (((hasDerivAt_id t).sub_const z).const_mul (F' z) |>.const_add (F z))
  have hb := (convex_Icc (z - r) (z + r)).norm_image_sub_le_of_norm_deriv_le
    (fun t ht => (hE t ht).differentiableAt)
    (fun t ht => by rw [(hE t ht).deriv, Real.norm_eq_abs]; exact hdiff t ht) hz hx
  have ha : |x - z| ≤ r := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  calc
    _ = ‖E x - E z‖ := by simp [E, Real.norm_eq_abs]
    _ ≤ M * r * ‖x - z‖ := hb
    _ ≤ M * r ^ 2 := by
      rw [Real.norm_eq_abs, pow_two, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left ha (mul_nonneg hM hr)

private theorem sum_knots (T : Finset ℝ) {a z : ℝ} {k : ℕ}
    (hc : T.card = k) (ha : a ∉ T) :
    (∑ x ∈ insert a T, x) - ((k : ℝ) + 1) * z =
      ((k : ℝ) + 1) * (a - z) - ∑ t ∈ T, (a - t) := by
  rw [Finset.sum_insert ha, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hc]
  ring

private theorem coefficient_on_lower (B T : Finset ℝ) {a : ℝ} {k : ℕ}
    (hB : ∀ b ∈ B, a < b) (hc : T.card = k) (hT : ∀ t ∈ T, t < a) :
    (Lagrange.interpolate (B ∪ insert a T) id kernel).coeff (B.card + k) =
      (Lagrange.interpolate (insert a T) id (residual B)).coeff k := by
  have hdisj : Disjoint B (insert a T) := Finset.disjoint_left.mpr fun x hb hx => by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact (hB x hb).false
    · exact ((hB x hb).trans (hT x hx)).false
  have hcard : (insert a T).card = k + 1 := by
    rw [Finset.card_insert_of_notMem (fun hx => (hT a hx).false), hc]
  exact coefficient_union_eq_residual B _ hdisj k hcard kernel

end D5.S3.Analytic.ShiftedXiPoisson.NymanCoalescence
