/- GID: D5/S3/Quantum/Matrix/Jacobi/SeparatedInverseSquareKernel
   generality: G
   mirror-B: D5/B/S3/Quantum/Matrix/Jacobi/SeparatedInverseSquareKernel
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Spectral width of the inverse-square kernel for separated ordered real frequencies. -/

import D5.S3.Quantum.Matrix.Jacobi.SeparatedExponentialKernel
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The Laplace representation of the inverse-square matrix gives a bound on
its quadratic-form width, with the odd part of the zeta-two series. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Finset MeasureTheory Set
namespace D5.S3.Quantum.Matrix.Jacobi.SeparatedInverseSquareKernel

theorem odd_reciprocal_squares :
    HasSum (fun k : ℕ => (1 : ℝ) / (2 * (k : ℝ) + 1)^2) (Real.pi ^ 2 / 8) := by
  let f (k : ℕ) := (1 : ℝ) / (k : ℝ)^2
  have hf : HasSum f (Real.pi ^ 2 / 6) := hasSum_zeta_two
  have he : Summable (fun k : ℕ => f (2 * k)) :=
    hf.summable.comp_injective (by intro a b hab; change 2 * a = 2 * b at hab; omega)
  have ho : Summable (fun k : ℕ => f (2 * k + 1)) :=
    hf.summable.comp_injective (by intro a b hab; change 2 * a + 1 = 2 * b + 1 at hab; omega)
  have heval : (∑' k : ℕ, f (2*k)) = Real.pi ^ 2 / 24 := by
    calc
      _ = ∑' k : ℕ, (1 / 4 : ℝ) * f k := by
        congr 1; funext k; dsimp [f]; push_cast
        rw [mul_pow]; norm_num; ring
      _ = _ := by rw [hf.summable.tsum_mul_left, hf.tsum_eq]; ring
  have h := tsum_even_add_odd he ho
  rw [heval, hf.tsum_eq] at h
  have hval : (∑' k : ℕ, f (2*k+1)) = Real.pi ^ 2 / 8 := by linarith
  convert ho.hasSum using 1
  · ext k; simp [f]
  · exact hval.symm

private theorem laplace_square (a : ℝ) (ha : 0 < a) :
    (∫ s : ℝ in Ioi 0, s * Real.exp (-a * s)) = 1 / a ^ 2 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := a) (by norm_num) ha
  have hG : Real.Gamma 2 = 1 := by
    norm_num [show (2 : ℝ) = (1 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
  rw [hG] at h
  norm_num [Real.rpow_two] at h
  convert h using 1
  · congr 1; ext s; ring
  · ring

private theorem laplace_integrable (a : ℝ) (ha : 0 < a) :
    IntegrableOn (fun s : ℝ => s * Real.exp (-a * s)) (Ioi 0) :=
  Integrable.of_integral_ne_zero (by rw [laplace_square a ha]; positivity)

private def majorant (δ s : ℝ) : ℝ :=
  ∑' k : ℕ, s * Real.exp (-((2 * (k : ℝ) + 1) * δ) * s)

private theorem majorant_eval (δ s : ℝ) (hδ : 0 < δ) (hs : 0 < s) :
    majorant δ s = s * Real.exp (-s * δ) / (1 - Real.exp (-s * δ)^2) := by
  let q := Real.exp (-s * δ)
  have hq : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [mul_pos hs hδ])
  have hp : q^2 < 1 := by nlinarith
  have hgeom := summable_geometric_of_lt_one (sq_nonneg q) hp
  unfold majorant
  calc
    _ = ∑' k : ℕ, (s * q) * (q^2)^k := by
      congr 1; ext k
      rw [show -((2 * (k : ℝ) + 1) * δ) * s =
        (k : ℝ) * (2 * (-s * δ)) + (-s * δ) by ring,
        Real.exp_add, Real.exp_nat_mul, show (2 : ℝ) * (-s * δ) = (2 : ℕ) * (-s * δ) by norm_num,
        Real.exp_nat_mul]
      dsimp [q]; ring
    _ = _ := by rw [hgeom.tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg q) hp]; ring

private theorem majorant_integral (δ : ℝ) (hδ : 0 < δ) :
    (∫ s : ℝ in Ioi 0, majorant δ s) = Real.pi^2 / (8 * δ^2) := by
  let F (k : ℕ) (s : ℝ) := s * Real.exp (-((2 * (k : ℝ) + 1) * δ) * s)
  let μ := volume.restrict (Ioi (0 : ℝ))
  have hpos (k : ℕ) : 0 < (2 * (k : ℝ) + 1) * δ := by positivity
  have hi (k : ℕ) : Integrable (F k) μ := laplace_integrable _ (hpos k)
  have hv (k : ℕ) : (∫ s, F k s ∂μ) = (δ^2)⁻¹ * (1 / (2 * (k : ℝ) + 1)^2) := by
    rw [show (∫ s, F k s ∂μ) = _ from laplace_square _ (hpos k)]
    rw [mul_pow, one_div, mul_inv_rev]
    ring
  have hnorm (k : ℕ) : (∫ s, ‖F k s‖ ∂μ) = ∫ s, F k s ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
    exact Real.norm_of_nonneg (mul_nonneg (le_of_lt hs) (Real.exp_nonneg _))
  have hsumm : Summable (fun k : ℕ => ∫ s, ‖F k s‖ ∂μ) := by
    simp_rw [hnorm, hv]
    exact odd_reciprocal_squares.summable.mul_left _
  change (∫ s, ∑' k : ℕ, F k s ∂μ) = _
  rw [← integral_tsum_of_summable_integral_norm hi hsumm]
  simp_rw [hv]
  rw [odd_reciprocal_squares.summable.tsum_mul_left, odd_reciprocal_squares.tsum_eq]
  ring

/-- Difference of quadratic forms of the inverse-square off-diagonal matrix
on a real vector and a complex vector of equal squared norm. The latter
is represented by its two real components. -/
theorem inverse_square_width (N : ℕ) (freq c d e : ℕ → ℝ) (δ : ℝ)
    (hδ : 0 < δ) (hsep : ∀ i, i+1 < N → δ ≤ freq (i+1) - freq i)
    (heq : (∑ i ∈ range N, c i ^ 2) = (∑ i ∈ range N, d i ^ 2) + ∑ i ∈ range N, e i ^ 2) :
    |∑ i ∈ range N, ∑ j ∈ range N,
      if i = j then 0 else (c i * c j - d i * d j - e i * e j) / (freq i - freq j)^2| ≤
      Real.pi^2 / (2 * δ^2) * (∑ i ∈ range N, c i ^ 2) := by
  let D := ∑ i ∈ range N, c i ^ 2
  have hD : 0 ≤ D := sum_nonneg fun i _ => sq_nonneg _
  let Q (v : ℕ → ℝ) (s : ℝ) :=
    ∑ i ∈ range N, ∑ j ∈ range N, v i * v j * Real.exp (-s * |freq i - freq j|)
  let F (i j : ℕ) (s : ℝ) :=
    if i = j then 0 else (c i * c j - d i * d j - e i * e j) * (s * Real.exp (-|freq i - freq j| * s))
  let μ := volume.restrict (Ioi (0 : ℝ))
  have hmono (i j : ℕ) (hij : i < j) (hj : j < N) : freq i < freq j := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases h : i = j
      · subst i
        linarith [hsep j hj]
      · exact (ih (by omega) (by omega)).trans (by linarith [hsep j hj])
  have hdist (i j : ℕ) (hi : i ∈ range N) (hj : j ∈ range N) (hij : i ≠ j) :
      0 < |freq i - freq j| := by
    apply abs_pos.mpr
    apply sub_ne_zero.mpr
    rcases lt_or_gt_of_ne hij with h | h
    · exact (hmono i j h (mem_range.mp hj)).ne
    · exact (hmono j i h (mem_range.mp hi)).ne.symm
  have hi (i j : ℕ) (hi : i ∈ range N) (hj : j ∈ range N) : Integrable (F i j) μ := by
    by_cases hij : i = j
    · simp [F, hij]
    · simpa [F, hij] using (laplace_integrable _ (hdist i j hi hj hij)).const_mul
        (c i * c j - d i * d j - e i * e j)
  have hv (i j : ℕ) (hi : i ∈ range N) (hj : j ∈ range N) : (∫ s, F i j s ∂μ) =
      if i = j then 0 else (c i * c j - d i * d j - e i * e j) / (freq i - freq j)^2 := by
    by_cases hij : i = j
    · simp [F, hij]
    · simp only [F, ite_eq_right hij, integral_const_mul]
      rw [laplace_square _ (hdist i j hi hj hij), sq_abs]
      ring
  let H (s : ℝ) := ∑ i ∈ range N, ∑ j ∈ range N, F i j s
  have hH : Integrable H μ :=
    integrable_finsetSum _ fun i hi₀ => integrable_finsetSum _ fun j hj => hi i j hi₀ hj
  have hHint : (∫ s, H s ∂μ) =
      ∑ i ∈ range N, ∑ j ∈ range N, if i = j then 0 else
        (c i * c j - d i * d j - e i * e j) / (freq i - freq j)^2 := by
    unfold H
    rw [integral_finsetSum _ (fun i hi₀ => integrable_finsetSum _ fun j hj => hi i j hi₀ hj)]
    apply sum_congr rfl
    intro i hi₀
    rw [integral_finsetSum _ (fun j hj => hi i j hi₀ hj)]
    exact sum_congr rfl (fun j hj => hv i j hi₀ hj)
  have hHval (s : ℝ) : H s = s * (Q c s - (Q d s + Q e s)) := by
    have hdiag (v : ℕ → ℝ) :
        Q v s = (∑ i ∈ range N, v i ^ 2) +
          ∑ i ∈ range N, ∑ j ∈ range N,
            if i = j then 0 else v i * v j * Real.exp (-s * |freq i - freq j|) := by
      unfold Q
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro i hi
      have hsingle : (∑ j ∈ range N, if j = i then v i ^ 2 else 0) = v i ^ 2 := by simp [hi]
      rw [← hsingle]
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro j hj
      by_cases h : i = j
      · subst j; simp; ring
      · simp [h, Ne.symm h]
    rw [hdiag c, hdiag d, hdiag e, heq]
    rw [show ∀ a b u v w : ℝ, a + b + u - (a + v + (b + w)) = u - (v + w) by intros; ring]
    rw [mul_sub]
    simp only [H, ← sum_add_distrib, ← sum_sub_distrib, mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    by_cases h : i = j
    · simp [F, h]
    · simp [F, h]
      ring
  have hbound (s : ℝ) (hs : 0 < s) : |H s| ≤ 4 * D * majorant δ s := by
    let q := Real.exp (-s * δ)
    have hq : 0 < q := Real.exp_pos _
    have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [mul_pos hs hδ])
    have hp : 0 < 1 - q^2 := by nlinarith
    have hc := SeparatedExponentialKernel.exponential_quadratic_bounds N freq c s δ hs.le hδ hsep
    have hd := SeparatedExponentialKernel.exponential_quadratic_bounds N freq d s δ hs.le hδ hsep
    change (1-q)*D ≤ (1+q)*Q c s ∧ (1-q)*Q c s ≤ (1+q)*D at hc
    have he := SeparatedExponentialKernel.exponential_quadratic_bounds N freq e s δ hs.le hδ hsep
    change (1-q)*(∑ i ∈ range N, d i^2) ≤ (1+q)*Q d s ∧
      (1-q)*Q d s ≤ (1+q)*(∑ i ∈ range N, d i^2) at hd
    change (1-q)*(∑ i ∈ range N, e i^2) ≤ (1+q)*Q e s ∧
      (1-q)*Q e s ≤ (1+q)*(∑ i ∈ range N, e i^2) at he
    have hde : (1-q)*D ≤ (1+q)*(Q d s + Q e s) ∧
        (1-q)*(Q d s + Q e s) ≤ (1+q)*D := by
      dsimp [D]
      rw [heq]
      constructor <;> nlinarith only [hd.1, hd.2, he.1, he.2]
    have upper (v : ℝ) (hv : (1-q)*v ≤ (1+q)*D) :
        (1-q^2)*v ≤ (1+q)^2*D := by
      have := mul_le_mul_of_nonneg_left hv (by linarith : 0 ≤ 1+q)
      nlinarith only [this]
    have lower (v : ℝ) (hv : (1-q)*D ≤ (1+q)*v) :
        (1-q)^2*D ≤ (1-q^2)*v := by
      have := mul_le_mul_of_nonneg_left hv (by linarith : 0 ≤ 1-q)
      nlinarith only [this]
    have hw : |Q c s - (Q d s + Q e s)| ≤ 4*q*D / (1-q^2) := by
      apply (le_div_iff₀ hp).mpr
      rw [← abs_of_pos hp, ← abs_mul, abs_le]
      constructor <;> nlinarith only [upper _ hc.2, upper _ hde.2, lower _ hc.1, lower _ hde.1]
    rw [hHval, abs_mul, abs_of_pos hs, majorant_eval δ s hδ hs]
    exact (mul_le_mul_of_nonneg_left hw hs.le).trans_eq (by change _ = 4*D*(s*q/(1-q^2)); ring)
  have hmajor : Integrable (majorant δ) μ :=
    Integrable.of_integral_ne_zero (by rw [majorant_integral δ hδ]; positivity)
  rw [← hHint]
  calc
    |∫ s, H s ∂μ| ≤ ∫ s, ‖H s‖ ∂μ := by simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (μ := μ) H)
    _ ≤ ∫ s, (4*D)*majorant δ s ∂μ := by
      apply integral_mono_ae hH.norm (hmajor.const_mul _)
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
      simpa [Real.norm_eq_abs] using hbound s hs
    _ = _ := by rw [integral_const_mul, majorant_integral δ hδ]; dsimp [D]; ring

#print axioms inverse_square_width
end D5.S3.Quantum.Matrix.Jacobi.SeparatedInverseSquareKernel
