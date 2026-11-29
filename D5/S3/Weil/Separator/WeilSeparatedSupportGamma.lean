/- GID: D5/S3/Weil/Separator/WeilSeparatedSupportGamma
   generality: I
   mirror-B: D5/B/S3/Weil/Separator/WeilSeparatedSupportGamma
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Bound the native gamma form on finitely many separated support cells. -/

import D5.S3.Weil.Separator.WeilExteriorSupportEnergy
import D5.S3.Weil.TestFunctions.SeparatedCellEnergy

/-! A quantitative native gamma floor independent of the number of support cells. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Weil.Separator.WeilSeparatedSupportGamma

open MeasureTheory Set Finset
open D5.S3.Weil.TestFunctions
open D5.S3.Weil.ZetaGamma.ArchimedeanJumpDecomposition
open D5.S3.Weil.Separator.WeilExteriorSupportEnergy
open scoped NNReal ENNReal

open private extendedJumpKernel extendedJumpKernel_antitone extended_radial_energy_eq from
  D5.S3.Weil.Separator.WeilExteriorSupportEnergy
open private integrable_normSq jump_energy_nonnegative from
  D5.S3.Weil.ZetaGamma.ArchimedeanJumpDecomposition
open private archimedean_constant_lower from
  D5.S3.Weil.Separator.WeilSmallSupportCoercive

private def rate (j : ℕ) : ℝ := 2 * (j : ℝ) + 1 / 2

private def kernel (t : ℝ) : ℝ := ∑ j ∈ range 32, Real.exp (-(rate j) * t)

private def kernelTail (e : ℝ) : ℝ :=
  ∑ j ∈ range 32, Real.exp (-(rate j) * e) / rate j

private theorem rate_pos (j : ℕ) : 0 < rate j := by unfold rate; positivity

private theorem kernel_nonnegative (t : ℝ) : 0 ≤ kernel t := by
  exact sum_nonneg fun j _ => (Real.exp_pos _).le

private theorem tail_nonnegative (e : ℝ) : 0 ≤ kernelTail e := by
  exact sum_nonneg fun j _ => div_nonneg (Real.exp_pos _).le (rate_pos j).le

private theorem kernel_le_native (t : ℝ) (ht : 0 < t) :
    kernel t ≤ archimedeanJumpDensity t := by
  let q := Real.exp (-2 * t)
  have hq : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hd : 0 < 1 - q := sub_pos.mpr hq1
  have hEq : kernel t = Real.exp (-t / 2) * ∑ j ∈ range 32, q ^ j := by
    rw [kernel, mul_sum]
    apply sum_congr rfl
    intro j _
    dsimp only [rate, q]
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  have hGeom : (∑ j ∈ range 32, q ^ j) ≤ 1 / (1 - q) := by
    apply (le_div_iff₀ hd).mpr
    rw [geom_sum_mul_neg]
    linarith [pow_nonneg hq 32]
  rw [hEq, archimedeanJumpDensity]
  calc
    _ ≤ Real.exp (-t / 2) * (1 / (1 - q)) :=
      mul_le_mul_of_nonneg_left hGeom (Real.exp_pos _).le
    _ = _ := by dsimp [q]; ring

private theorem kernel_integrable (e : ℝ) : IntegrableOn kernel (Ioi e) := by
  unfold kernel IntegrableOn
  refine integrable_finsetSum (range 32) ?_
  intro j _
  exact integrableOn_exp_mul_Ioi (neg_neg_of_pos (rate_pos j)) e

private theorem kernel_integral (e : ℝ) :
    (∫ t : ℝ in Ioi e, kernel t) = kernelTail e := by
  unfold kernel kernelTail
  rw [integral_finsetSum (range 32)]
  · apply sum_congr rfl
    intro j _
    rw [integral_exp_mul_Ioi (neg_neg_of_pos (rate_pos j))]
    ring
  · intro j _
    exact integrableOn_exp_mul_Ioi (neg_neg_of_pos (rate_pos j)) e

private theorem tail_le_native (e : ℝ) (he : 0 ≤ e) :
    ENNReal.ofReal (kernelTail e) ≤ ∫⁻ t : ℝ in Ioi e, extendedJumpKernel ‖t‖₊ := by
  rw [← kernel_integral]
  rw [ofReal_integral_eq_lintegral_ofReal (kernel_integrable e)
    (Filter.Eventually.of_forall kernel_nonnegative)]
  apply lintegral_mono_ae
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
  have ht0 : 0 < t := he.trans_lt ht
  have hn : ‖t‖₊ ≠ 0 := nnnorm_ne_zero_iff.mpr ht0.ne'
  rw [extendedJumpKernel, ite_eq_right hn]
  have hnorm : (‖t‖₊ : ℝ) = t := Real.norm_of_nonneg ht0.le
  rw [hnorm]
  exact ENNReal.ofReal_le_ofReal (kernel_le_native t ht0)

private theorem tail_linear_lower (e : ℝ) :
    (192 / 25 : ℝ) - 64 * e ≤ 2 * kernelTail e := by
  have hTerm (j : ℕ) : 1 / rate j - e ≤ Real.exp (-(rate j) * e) / rate j := by
    have hExp : 1 - rate j * e ≤ Real.exp (-(rate j) * e) := by
      simpa only [neg_mul] using Real.one_sub_le_exp_neg (rate j * e)
    calc
      _ = (1 - rate j * e) / rate j := by field_simp [(rate_pos j).ne']
      _ ≤ _ := div_le_div_of_nonneg_right hExp (rate_pos j).le
  have hSum := sum_le_sum (s := range 32) (fun j _ => hTerm j)
  have hRewrite : (∑ j ∈ range 32, (1 / rate j - e)) =
      (∑ j ∈ range 32, 1 / rate j) - 32 * e := by
    rw [sum_sub_distrib]
    simp
  rw [hRewrite] at hSum
  have hRational : (96 / 25 : ℝ) ≤ ∑ j ∈ range 32, 1 / rate j := by
    norm_num [rate, Finset.sum_range_succ]
  dsimp only [kernelTail]
  linarith

/-- The native gamma form has an explicit floor on separated support cells.
The coefficient depends on their width and separation, but not their number or diameter. -/
theorem separated_support_gamma_lower (f : WeilTestFunction) (C : Finset ℝ)
    (h e : ℝ) (hh : 0 < h) (he : 0 ≤ e) (heh : 2 * e ≤ h)
    (hsep : (C : Set ℝ).Pairwise (fun c d => h ≤ |c - d|))
    (hsupp : ∀ x ∉ (⋃ c ∈ C, Icc (c - e) (c + e)), f x = 0) :
    ((1 - 2 * e / h) * (192 / 25 - 64 * e) - 549 / 100) * l2Mass f ≤
      archimedeanConstant * l2Mass f + archimedeanJumpEnergy f := by
  let d : ℝ := 1 - 2 * e / h
  have hd : 0 ≤ d := sub_nonneg.mpr ((div_le_one hh).2 heh)
  have hM : 0 ≤ l2Mass f := integral_nonneg fun _ => Complex.normSq_nonneg _
  have hT : 0 ≤ kernelTail e := tail_nonnegative e
  have hE : 0 ≤ archimedeanJumpEnergy f := jump_energy_nonnegative f
  have hMass : ExteriorDirichletEnergy.mass (f : ℝ → ℂ) =
      ENNReal.ofReal (l2Mass f) := by
    exact (ofReal_integral_eq_lintegral_ofReal (integrable_normSq f)
      (Filter.Eventually.of_forall fun x => Complex.normSq_nonneg _)).symm
  have hSeparated := D5.S3.Weil.TestFunctions.SeparatedCellEnergy.separated_cell_energy_lower
    extendedJumpKernel extendedJumpKernel_antitone C h e hh hsep
      (f : ℝ → ℂ) f.continuous.measurable hsupp
  rw [hMass, extended_radial_energy_eq f] at hSeparated
  have hFour : 4 * ENNReal.ofReal d * ENNReal.ofReal (kernelTail e) *
      ENNReal.ofReal (l2Mass f) ≤ 2 * ENNReal.ofReal (archimedeanJumpEnergy f) := by
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (tail_le_native e he) (by positivity))
        (by positivity)).trans hSeparated
  have hReal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top) hFour
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hd,
    ENNReal.toReal_ofReal hT, ENNReal.toReal_ofReal hM,
    ENNReal.toReal_ofReal hE, ENNReal.toReal_ofNat] at hReal
  have hEnergy : 2 * d * kernelTail e * l2Mass f ≤ archimedeanJumpEnergy f := by
    linarith
  have hLinear : d * (192 / 25 - 64 * e) * l2Mass f ≤
      2 * d * kernelTail e * l2Mass f := by
    calc
      _ ≤ d * (2 * kernelTail e) * l2Mass f := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (tail_linear_lower e) hd) hM
      _ = _ := by ring
  have hConstant := mul_le_mul_of_nonneg_right archimedean_constant_lower hM
  dsimp only [d] at hEnergy hLinear
  nlinarith [hLinear.trans hEnergy]

#print axioms separated_support_gamma_lower

end D5.S3.Weil.Separator.WeilSeparatedSupportGamma
