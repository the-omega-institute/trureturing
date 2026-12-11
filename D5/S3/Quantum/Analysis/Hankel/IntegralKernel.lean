/- GID: D5/S3/Quantum/Analysis/Hankel/IntegralKernel
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The closed Hankel kernel and the termwise Bochner integral. -/

import D5.S3.Quantum.Analysis.Hankel.ExponentialSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Identification of the operator series with the shifted Hankel integral. -/

section

namespace D5.S3.Quantum.Analysis.Hankel

open Real
open scoped BigOperators

private theorem hankel_kernel_exponential_series {s : ℝ} (hs : 0 < s) :
    (∑' q : ℕ, (s / (4 * π ^ 2)) * exp (-((q : ℝ) + 1 / 2) * s)) =
      s / (8 * π ^ 2 * sinh (s / 2)) := by
  have expSmall : exp (-s) < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos hs)
  have expSequence : ∀ q : ℕ, exp (-((q : ℝ) + 1 / 2) * s) =
      exp (-(s / 2)) * (exp (-s)) ^ q := by
    intro q
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  simp_rw [expSequence, ← mul_assoc]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (exp_pos _).le expSmall]
  have denominator : 1 - exp (-s) = exp (-(s / 2)) * (2 * sinh (s / 2)) := by
    rw [Real.sinh_eq]
    have positiveProduct : exp (-(s / 2)) * exp (s / 2) = 1 := by
      rw [← exp_add, neg_add_cancel, exp_zero]
    have negativeProduct : exp (-(s / 2)) * exp (-(s / 2)) = exp (-s) := by
      rw [← exp_add]
      congr 1
      ring
    calc
      _ = exp (-(s / 2)) * exp (s / 2) -
          exp (-(s / 2)) * exp (-(s / 2)) := by rw [positiveProduct,negativeProduct]
      _ = _ := by ring
  have pNonzero : π ≠ 0 := Real.pi_ne_zero
  have expNonzero : exp (-(s / 2)) ≠ 0 := (exp_pos _).ne'
  have sinhNonzero : sinh (s / 2) ≠ 0 := (Real.sinh_pos_iff.mpr (half_pos hs)).ne'
  rw [denominator]
  field_simp
  ring

end D5.S3.Quantum.Analysis.Hankel

end

section

open MeasureTheory Real InnerProductSpace ContinuousLinearMap
open scoped InnerProductSpace ENNReal

namespace D5.S3.Quantum.Analysis.Hankel
noncomputable section

def shiftOutputProfile (R : ℝ) {α : ℝ} (hα : 0 < α) (u : H) (x : ℝ) : ℂ :=
  (exp (-(2 * R * α)) : ℂ) *
    (((2 * R : ℝ) : ℂ) * (⟪expVector hα, u⟫_ℂ * expProfile α x) +
      ⟪expVector hα, u⟫_ℂ * linearExpProfile α x +
      ⟪linearExpVector hα, u⟫_ℂ * expProfile α x)

private theorem coe_smul_add {f g : H} {ff gg : ℝ → ℂ}
    (hf : (f : ℝ → ℂ) =ᵐ[μ] ff) (hg : (g : ℝ → ℂ) =ᵐ[μ] gg) (c : ℂ) :
    ((c • f + g : H) : ℝ → ℂ) =ᵐ[μ] fun x => c * ff x + gg x := by
  filter_upwards [Lp.coeFn_add (c • f) g, Lp.coeFn_smul c f, hf, hg] with x h0 h1 h2 h3
  simp only [Pi.add_apply, Pi.smul_apply] at h0 h1
  rw [h0, h1, h2, h3, smul_eq_mul]

private theorem shiftSummand_ae_eq_profile (R : ℝ) {α : ℝ} (hα : 0 < α) (u : H) :
    (shiftSummand R hα u : ℝ → ℂ) =ᵐ[μ] shiftOutputProfile R hα u := by
  have hf : (expVector hα : ℝ → ℂ) =ᵐ[μ] expProfile α := (expProfile_mem hα).coeFn_toLp
  have hg : (linearExpVector hα : ℝ → ℂ) =ᵐ[μ] linearExpProfile α :=
    (linearExpProfile_mem hα).coeFn_toLp
  have hs (c : ℂ) {f : H} {g : ℝ → ℂ} (h : (f : ℝ → ℂ) =ᵐ[μ] g) :
      ((c • f : H) : ℝ → ℂ) =ᵐ[μ] fun x => c * g x := by
    filter_upwards [Lp.coeFn_smul c f, h] with x h1 h2
    rw [h1]
    change c • f x = _
    rw [h2, smul_eq_mul]
  simp only [shiftSummand, smul_apply, add_apply, rankOne_apply]
  have h01 := coe_smul_add (hs ⟪expVector hα,u⟫_ℂ hf) (hs ⟪expVector hα,u⟫_ℂ hg) (↑(2 * R : ℝ) : ℂ)
  have h12 := coe_smul_add h01 (hs ⟪linearExpVector hα,u⟫_ℂ hf) (1 : ℂ)
  have he := hs (↑(exp (-(2 * R * α))) : ℂ) h12
  unfold shiftOutputProfile
  simpa only [one_smul, one_mul] using he

private theorem shiftedOperator_ae_eq_integralSeries (R : ℝ) (hR : 0 ≤ R) (u : H) :
    (shiftedOperator R u : ℝ → ℂ) =ᵐ[μ] fun x =>
      (↑(1 / (4 * Real.pi ^ 2) : ℝ) : ℂ) * (∑' q, shiftOutputProfile R (rate_pos q) u x) := by
  let c : ℂ := (1 / (4 * Real.pi ^ 2) : ℝ)
  let F (q : ℕ) : H := shiftSummand R (rate_pos q) u
  have hF : Summable (fun q => ‖F q‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
      ((summable_hankel_tail_trace_majorant R hR).mul_right ‖u‖)
    intro q
    exact ((shiftSummand R (rate_pos q)).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right (shiftSummand_norm_le R hR (rate_pos q)) (norm_nonneg _))
  have hT : shiftedOperator R u = c • (∑' q, F q) := by
    rw [shiftedOperator, smul_apply]
    congr 1
    exact (ContinuousLinearMap.apply ℂ H u).map_tsum (summable_shiftSummand R hR)
  have hsum : (⇑(∑' q, F q) : ℝ → ℂ) =ᵐ[μ] fun x =>
      ∑' q, shiftOutputProfile R (rate_pos q) u x :=
    (Lp.coeFn_tsum (tsum_enorm_ne_top_iff_summable_norm.mpr hF)).trans
      ((ae_all_iff.mpr (fun q => shiftSummand_ae_eq_profile R (rate_pos q) u)).mono
        fun _ hx => tsum_congr hx)
  rw [hT]
  filter_upwards [Lp.coeFn_smul c (∑' q, F q), hsum] with x hx hy
  rw [hx]
  change c • ⇑(∑' q, F q) x = _
  rw [hy, smul_eq_mul]

end
end D5.S3.Quantum.Analysis.Hankel

end

section

open MeasureTheory Real InnerProductSpace
open scoped InnerProductSpace ComplexConjugate

namespace D5.S3.Quantum.Analysis.Hankel
noncomputable section

def shiftKernelTerm (R α x y : ℝ) : ℝ :=
  (2 * R + x + y) * exp (-(α * (2 * R + x + y)))

private theorem expProfile_ae_pair {α : ℝ} (hα : 0 < α) (u : H) :
    (fun y : ℝ => ⟪expVector hα y, u y⟫_ℂ) =ᵐ[μ] (fun y => expProfile α y * u y) := by
  filter_upwards [(expProfile_mem hα).coeFn_toLp] with y hy
  change ⟪(expProfile_mem hα).toLp (expProfile α) y, u y⟫_ℂ = _
  rw [hy, expProfile]
  change u y * conj (↑(exp (-(α * y))) : ℂ) = _
  rw [Complex.conj_ofReal, mul_comm]

private theorem linearProfile_ae_pair {α : ℝ} (hα : 0 < α) (u : H) :
    (fun y : ℝ => ⟪linearExpVector hα y, u y⟫_ℂ) =ᵐ[μ]
      (fun y => linearExpProfile α y * u y) := by
  filter_upwards [(linearExpProfile_mem hα).coeFn_toLp] with y hy
  change ⟪(linearExpProfile_mem hα).toLp (linearExpProfile α) y, u y⟫_ℂ = _
  rw [hy, linearExpProfile]
  change u y * conj (↑(y * exp (-(α * y))) : ℂ) = _
  rw [Complex.conj_ofReal, mul_comm]

private theorem expProfile_mul_integrable {α : ℝ} (hα : 0 < α) (u : H) :
    Integrable (fun y => expProfile α y * u y) μ :=
  (L2.integrable_inner (expVector hα) u).congr (expProfile_ae_pair hα u)

private theorem linearProfile_mul_integrable {α : ℝ} (hα : 0 < α) (u : H) :
    Integrable (fun y => linearExpProfile α y * u y) μ :=
  (L2.integrable_inner (linearExpVector hα) u).congr (linearProfile_ae_pair hα u)

private theorem shiftKernelTerm_split (R α x y : ℝ) :
    (shiftKernelTerm R α x y : ℂ) =
      (exp (-(2 * R * α)) : ℂ) *
        ((((2 * R : ℝ) : ℂ) * expProfile α x + linearExpProfile α x) * expProfile α y +
          expProfile α x * linearExpProfile α y) := by
  have he : exp (-(α * (2 * R + x + y))) =
      exp (-(2 * R * α)) * exp (-(α * x)) * exp (-(α * y)) := by
    rw [← exp_add, ← exp_add]
    congr 1
    ring
  simp only [shiftKernelTerm, expProfile, linearExpProfile, he,
    Complex.ofReal_mul, Complex.ofReal_add]
  ring

private theorem shiftOutputProfile_eq_integral (R : ℝ) {α : ℝ} (hα : 0 < α) (u : H) (x : ℝ) :
    shiftOutputProfile R hα u x = ∫ y, (shiftKernelTerm R α x y : ℂ) * u y ∂μ := by
  let c : ℂ := (exp (-(2 * R * α)) : ℝ)
  let A : ℂ := ((2 * R : ℝ) : ℂ) * expProfile α x + linearExpProfile α x
  let B : ℂ := expProfile α x
  have eq (y : ℝ) :
      (shiftKernelTerm R α x y : ℂ) * u y =
        c * (A * (expProfile α y * u y) + B * (linearExpProfile α y * u y)) := by
    rw [shiftKernelTerm_split, mul_assoc, add_mul]
    unfold A B c
    ring
  simp_rw [eq, integral_const_mul]
  rw [integral_add ((expProfile_mul_integrable hα u).const_mul A)
    ((linearProfile_mul_integrable hα u).const_mul B)]
  simp only [integral_const_mul]
  have hf : (∫ y, expProfile α y * u y ∂μ) = ⟪expVector hα,u⟫_ℂ := by
    rw [L2.inner_def]
    exact (integral_congr_ae (expProfile_ae_pair hα u)).symm
  have hg : (∫ y, linearExpProfile α y * u y ∂μ) = ⟪linearExpVector hα,u⟫_ℂ := by
    rw [L2.inner_def]
    exact (integral_congr_ae (linearProfile_ae_pair hα u)).symm
  rw [hf,hg]
  unfold shiftOutputProfile c A B
  ring

end
end D5.S3.Quantum.Analysis.Hankel

end

section

open MeasureTheory Real Set

namespace D5.S3.Quantum.Analysis.Hankel
noncomputable section

def kernel (s : ℝ) : ℝ := s / (8 * π ^ 2 * sinh (s / 2))

private theorem kernelTerm_integrable (R x : ℝ) {α : ℝ} (hα : 0 < α) (u : H) :
    Integrable (fun y => (shiftKernelTerm R α x y : ℂ) * u y) μ := by
  let a : ℂ := ((2 * R : ℝ) : ℂ) * expProfile α x + linearExpProfile α x
  let b : ℂ := expProfile α x
  have h := (((expProfile_mul_integrable hα u).const_mul a).add
    ((linearProfile_mul_integrable hα u).const_mul b)).const_mul
      ((exp (-(2 * R * α)) : ℝ) : ℂ)
  apply h.congr
  filter_upwards [] with y
  dsimp only [Pi.add_apply]
  rw [shiftKernelTerm, expProfile, linearExpProfile]
  have he : exp (-(α * (2 * R + x + y))) =
      exp (-(2 * R * α)) * exp (-(α * x)) * exp (-(α * y)) := by
    rw [← exp_add, ← exp_add]
    congr 1
    ring
  simp only [a, b, expProfile, linearExpProfile, he, Complex.ofReal_mul, Complex.ofReal_add]
  ring

private theorem kernelTerm_geometric {R x y : ℝ} (hR : 0 ≤ R) (hx : 0 < x)
    (hy : 0 < y) (q : ℕ) :
    shiftKernelTerm R (rate q) x y ≤ exp (-x) ^ q * shiftKernelTerm R (1 / 2) x y := by
  let s := 2 * R + x + y
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hxs : x ≤ s := by dsimp [s]; linarith
  have he : exp (-(rate q * s)) = exp (-(↑q * s)) * exp (-(s / 2)) := by
    rw [← exp_add]
    congr 1
    unfold rate
    ring
  have hq : exp (-(↑q * s)) ≤ exp (-x) ^ q := by
    rw [← exp_nat_mul]
    apply exp_le_exp.mpr
    have ht := mul_le_mul_of_nonneg_left hxs (Nat.cast_nonneg (α := ℝ) q)
    linarith
  change s * exp (-(rate q * s)) ≤ exp (-x) ^ q * (s * exp (-(1 / 2 * s)))
  rw [he, show (-(1 / 2 * s)) = -(s / 2) by ring]
  calc
    _ = exp (-(↑q * s)) * (s * exp (-(s / 2))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hq (mul_nonneg hs (exp_pos _).le)

private theorem norm_kernelTerm_geometric {R x y : ℝ} (hR : 0 ≤ R) (hx : 0 < x)
    (hy : 0 < y) (q : ℕ) (z : ℂ) :
    ‖(shiftKernelTerm R (rate q) x y : ℂ) * z‖ ≤
      exp (-x) ^ q * ‖(shiftKernelTerm R (1 / 2) x y : ℂ) * z‖ := by
  have hn (α : ℝ) : 0 ≤ shiftKernelTerm R α x y := by
    unfold shiftKernelTerm
    positivity
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hn _)]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (kernelTerm_geometric hR hx hy q) (norm_nonneg z)

private theorem kernelTerm_integral_summable {R x : ℝ} (hR : 0 ≤ R) (hx : 0 < x) (u : H) :
    Summable fun q : ℕ => ∫ y, ‖(shiftKernelTerm R (rate q) x y : ℂ) * u y‖ ∂μ := by
  let base (y : ℝ) := ‖(shiftKernelTerm R (1 / 2) x y : ℂ) * u y‖
  have hbase : Integrable base μ := (kernelTerm_integrable R x (by norm_num) u).norm
  have hgeo := summable_geometric_of_lt_one (exp_pos (-x)).le
    (exp_lt_one_iff.mpr (neg_neg_of_pos hx))
  refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) ?_
    (hgeo.mul_right (∫ y, base y ∂μ))
  intro q
  rw [← integral_const_mul]
  apply integral_mono_ae (kernelTerm_integrable R x (rate_pos q) u).norm
    (hbase.const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact norm_kernelTerm_geometric hR hx hy q (u y)

private theorem kernel_eq_series {R x y : ℝ} (hR : 0 ≤ R) (hx : 0 < x) (hy : 0 < y)
    (z : ℂ) :
    (↑(1 / (4 * π ^ 2) : ℝ) : ℂ) * (∑' q : ℕ, (shiftKernelTerm R (rate q) x y : ℂ) * z) =
      (kernel (2 * R + x + y) : ℂ) * z := by
  let s := 2 * R + x + y
  have hs : 0 < s := by dsimp [s]; positivity
  have hsum : Summable (fun q : ℕ => shiftKernelTerm R (rate q) x y) := by
    have hgeo := summable_geometric_of_lt_one (exp_pos (-x)).le
      (exp_lt_one_iff.mpr (neg_neg_of_pos hx))
    refine Summable.of_nonneg_of_le (fun q => by unfold shiftKernelTerm; positivity)
      (fun q => kernelTerm_geometric hR hx hy q) (hgeo.mul_right _)
  have hcast : ((∑' q : ℕ, shiftKernelTerm R (rate q) x y : ℝ) : ℂ) =
      ∑' q : ℕ, (shiftKernelTerm R (rate q) x y : ℂ) :=
    Complex.ofRealCLM.map_tsum hsum
  have hre : (1 / (4 * π ^ 2)) * (∑' q : ℕ, shiftKernelTerm R (rate q) x y) = kernel s := by
    rw [← tsum_mul_left]
    have h := hankel_kernel_exponential_series hs
    unfold kernel
    convert h using 2 with q
    unfold shiftKernelTerm rate s
    ring
  rw [tsum_mul_right, ← mul_assoc, ← hcast, ← Complex.ofReal_mul, hre]

theorem shiftedOperator_ae_eq_kernel (R : ℝ) (hR : 0 ≤ R) (u : H) :
    (shiftedOperator R u : ℝ → ℂ) =ᵐ[μ] fun x =>
      ∫ y, (kernel (2 * R + x + y) : ℂ) * u y ∂μ := by
  filter_upwards [shiftedOperator_ae_eq_integralSeries R hR u,
    ae_restrict_mem measurableSet_Ioi] with x he hx
  change 0 < x at hx
  rw [he]
  simp_rw [shiftOutputProfile_eq_integral]
  rw [integral_tsum_of_summable_integral_norm (fun q : ℕ => kernelTerm_integrable R x (rate_pos q) u)
    (kernelTerm_integral_summable hR hx u), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact kernel_eq_series hR hx hy (u y)

end
end D5.S3.Quantum.Analysis.Hankel

end
