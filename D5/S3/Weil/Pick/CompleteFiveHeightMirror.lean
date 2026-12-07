/- GID: D5/S3/Weil/Pick/CompleteFiveHeightMirror
   generality: G
   mirror-B: D5/B/S3/Weil/Pick/CompleteFiveHeightMirror
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Five-height mirror detection with complete backgrounds and nodal errors. -/

import D5.S3.Weil.Pick.AffineMirrorSampling
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

/-!
# A complete and noisy five-height mirror obstruction

The background contains every real pole of a finite positive weighted measure,
including its complete unbounded tail. The error matrix is induced by the same
five complex nodal values. An explicit real direction cancels arbitrary affine
drift and detects the mirror pair when the weighted mass is at most one and
each imaginary nodal error is at most three ten-thousandths in absolute value.
No arithmetic transfer identification or RH premise is used.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Matrix MeasureTheory Set
open scoped ComplexOrder
open D5.S3.Weil.Pick.AffineMirrorSampling
open D5.S3.Weil.Pick.TwoPointMirrorPortCriterion

namespace D5.S3.Weil.Pick.CompleteFiveHeightMirror

/-- Five distinct imaginary heights in a fixed compact interval. -/
def height : Fin 5 → ℝ := ![2, 9 / 4, 5 / 2, 11 / 4, 3]

/-- The cancelling direction retains the mixed mirror residue. -/
def weight : Fin 5 → ℝ :=
  ![80750 / 13, -393414 / 13, 711645 / 13, -567226 / 13, 168245 / 13]

/-- The weighted real-pole kernel, in real and imaginary coordinates. -/
def poleKernel (t : ℝ) (j k : Fin 5) : ℂ :=
  (((t ^ 2 + 1) * (t ^ 2 + height j * height k) /
    ((t ^ 2 + height j ^ 2) * (t ^ 2 + height k ^ 2)) : ℝ) : ℂ) +
  (((t ^ 2 + 1) * t * (height j - height k) /
    ((t ^ 2 + height j ^ 2) * (t ^ 2 + height k ^ 2)) : ℝ) : ℂ) * Complex.I

/-- The Hermitian error uses the same nodal errors in both coordinates. -/
def nodalError (e : Fin 5 → ℂ) (j k : Fin 5) : ℂ :=
  (e j - star (e k)) / (((height j + height k : ℝ) : ℂ) * Complex.I)

/-- Complete real support, arbitrary affine drift, and actual nodal errors. -/
def completeGram (beta : ℝ) (μ : Measure ℝ) (e : Fin 5 → ℂ) :
    Matrix (Fin 5) (Fin 5) ℂ :=
  affineMirrorGram beta height +
    Matrix.of (fun j k => ∫ t, poleKernel t j k ∂μ) + Matrix.of (nodalError e)

/-- The real quadratic value of the fixed direction. -/
def quadratic (A : Matrix (Fin 5) (Fin 5) ℂ) : ℝ :=
  ∑ j, ∑ k, weight j * weight k * (A j k).re

private theorem height_one (j : Fin 5) : 1 < height j := by
  fin_cases j <;> norm_num [height]

private theorem denominator_pos (t : ℝ) (j : Fin 5) : 0 < t ^ 2 + height j ^ 2 := by
  have := height_one j
  nlinarith [sq_nonneg t]

private theorem pole_real (t : ℝ) (j k : Fin 5) :
    (poleKernel t j k).re = (t ^ 2 + 1) * (t ^ 2 + height j * height k) /
      ((t ^ 2 + height j ^ 2) * (t ^ 2 + height k ^ 2)) := by
  simp only [poleKernel, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]

private theorem pole_imag (t : ℝ) (j k : Fin 5) :
    (poleKernel t j k).im = (t ^ 2 + 1) * t * (height j - height k) /
      ((t ^ 2 + height j ^ 2) * (t ^ 2 + height k ^ 2)) := by
  simp only [poleKernel, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add]

private theorem pole_identity (t : ℝ) (j k : Fin 5) :
    poleKernel t j k = ((1 + t ^ 2 : ℝ) : ℂ) /
      (((t : ℂ) - (height j : ℂ) * Complex.I) *
        ((t : ℂ) + (height k : ℂ) * Complex.I)) := by
  have hj := ne_of_gt (denominator_pos t j)
  have hk := ne_of_gt (denominator_pos t k)
  have hm : (t : ℂ) - (height j : ℂ) * Complex.I ≠ 0 := by
    intro h
    have hh := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero,
      zero_sub, Complex.zero_im] at hh
    linarith [height_one j]
  have hp : (t : ℂ) + (height k : ℂ) * Complex.I ≠ 0 := by
    intro h
    have hh := congrArg Complex.im h
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero,
      zero_add, add_zero, Complex.zero_im] at hh
    linarith [height_one k]
  apply (eq_div_iff (mul_ne_zero hm hp)).2
  apply Complex.ext <;>
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, pole_real, pole_imag,
      mul_zero, mul_one, sub_zero, zero_sub, add_zero, zero_add] <;>
    field_simp [hj, hk] <;> ring

private theorem pole_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] (j k : Fin 5) :
    Integrable (fun t => poleKernel t j k) μ := by
  have hm : Measurable (fun t => poleKernel t j k) := by
    unfold poleKernel
    fun_prop
  apply (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro t
  have hj := denominator_pos t j
  have hk := denominator_pos t k
  have hsq : Complex.normSq (poleKernel t j k) =
      (t ^ 2 + 1) ^ 2 / ((t ^ 2 + height j ^ 2) * (t ^ 2 + height k ^ 2)) := by
    rw [pole_identity, Complex.normSq_div, Complex.normSq_mul]
    rw [Complex.normSq_ofReal]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, sub_zero, zero_sub, add_zero, zero_add]
    ring
  have hbound : ‖poleKernel t j k‖ ^ 2 ≤ 1 := by
    rw [Complex.sq_norm, hsq]
    apply (div_le_one (mul_pos hj hk)).2
    have ha := height_one j
    have hb := height_one k
    have hja : 1 ≤ height j ^ 2 := by nlinarith
    have hka : 1 ≤ height k ^ 2 := by nlinarith
    nlinarith [mul_le_mul (by linarith : t ^ 2 + 1 ≤ t ^ 2 + height j ^ 2)
      (by linarith : t ^ 2 + 1 ≤ t ^ 2 + height k ^ 2)
      (by positivity : 0 ≤ t ^ 2 + 1) hj.le]
  nlinarith [norm_nonneg (poleKernel t j k)]

private def denominator (x : ℝ) : ℝ :=
  (x + 4) * (x + 81 / 16) * (x + 25 / 4) * (x + 121 / 16) * (x + 9)

private def numerator (x : ℝ) : ℝ :=
  (19 / 416 : ℝ) ^ 2 * x * (x + 1) * (496 * x - 4391) ^ 2

private theorem profile_bound (x : ℝ) (hx : 0 ≤ x) :
    numerator x / denominator x ≤ 6241 / 1521 := by
  have hd : 0 < denominator x := by unfold denominator; positivity
  have hid : (x + 1) * ((6241 / 1521) * denominator x - numerator x) =
      ((1232 * x ^ 3 - 60815 * x ^ 2 + 38888 * x + 117315) ^ 2 +
        78 * x * (1024 * denominator x)) / 389376 := by
    unfold numerator denominator
    ring
  have hr : 0 ≤ (x + 1) * ((6241 / 1521) * denominator x - numerator x) := by
    rw [hid]
    positivity
  have hg : 0 ≤ (6241 / 1521) * denominator x - numerator x :=
    nonneg_of_mul_nonneg_right hr (by linarith)
  exact (div_le_iff₀ hd).2 (by linarith)

set_option maxRecDepth 8192 in
private theorem pole_quadratic (t : ℝ) :
    quadratic (poleKernel t) = numerator (t ^ 2) / denominator (t ^ 2) := by
  have h4 : t ^ 2 + 4 ≠ 0 := by positivity
  have h81 : t ^ 2 + 81 / 16 ≠ 0 := by positivity
  have h25 : t ^ 2 + 25 / 4 ≠ 0 := by positivity
  have h121 : t ^ 2 + 121 / 16 ≠ 0 := by positivity
  have h9 : t ^ 2 + 9 ≠ 0 := by positivity
  simp only [quadratic, pole_real]
  norm_num [height, weight, Fin.sum_univ_succ, numerator, denominator]
  field_simp [h4, h81, h25, h121, h9]
  ring

private theorem integral_quadratic (μ : Measure ℝ) [IsFiniteMeasure μ] :
    quadratic (fun j k => ∫ t, poleKernel t j k ∂μ) =
      ∫ t, quadratic (poleKernel t) ∂μ := by
  have hi (j k : Fin 5) : Integrable
      (fun t => weight j * weight k * (poleKernel t j k).re) μ :=
    (pole_integrable μ j k).re.const_mul _
  unfold quadratic
  rw [integral_finsetSum _ (fun j _ =>
    integrable_finsetSum _ (fun k _ => hi j k))]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_finsetSum _ (fun k _ => hi j k)]
  apply Finset.sum_congr rfl
  intro k _
  rw [integral_const_mul]
  congr 1
  exact (integral_re (pole_integrable μ j k)).symm

private theorem background_bound (μ : Measure ℝ) [IsFiniteMeasure μ] :
    quadratic (fun j k => ∫ t, poleKernel t j k ∂μ) ≤ μ.real univ * (6241 / 1521) := by
  have hi : Integrable (fun t => quadratic (poleKernel t)) μ :=
    integrable_finsetSum _ (fun j _ => integrable_finsetSum _ (fun k _ =>
      (pole_integrable μ j k).re.const_mul _))
  rw [integral_quadratic]
  simpa only [integral_const, smul_eq_mul] using
    integral_mono hi (integrable_const (6241 / 1521 : ℝ))
      (fun t => by rw [pole_quadratic]; exact profile_bound _ (sq_nonneg t))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
-- The twenty-five exact source entries share one finite normalization budget.
private theorem source_entry (beta : ℝ) (j k : Fin 5) :
    (affineMirrorGram beta height j k).re = beta +
      2 * (height j * height k - 1) / ((height j ^ 2 - 1) * (height k ^ 2 - 1)) := by
  fin_cases j <;> fin_cases k <;>
    norm_num [height, affineMirrorGram, mirrorNevanlinnaBlock, mirrorResolvent,
      Complex.star_def, Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, Complex.inv_def, Complex.normSq_apply,
      Complex.mul_re, Complex.mul_im, map_ofNat, map_div₀] <;> ring

set_option maxRecDepth 8192 in
private theorem source_quadratic (beta : ℝ) :
    quadratic (affineMirrorGram beta height) = -319321467 / 10765300 := by
  simp only [quadratic, source_entry]
  norm_num [weight, height, Fin.sum_univ_succ]
  ring

private theorem error_real (e : Fin 5 → ℂ) (j k : Fin 5) :
    (nodalError e j k).re = ((e j).im + (e k).im) / (height j + height k) := by
  have hs : height j + height k ≠ 0 := by linarith [height_one j, height_one k]
  simp only [nodalError, Complex.div_re, Complex.sub_re, Complex.sub_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero,
    add_zero, zero_add, sub_neg_eq_add]
  field_simp [hs]
  ring

set_option maxRecDepth 8192 in
private theorem error_quadratic (e : Fin 5 → ℂ) :
    quadratic (nodalError e) =
      -(2018750 / 507) * (e 0).im + (15212008 / 845) * (e 1).im -
      (107695610 / 3549) * (e 2).im + (133865336 / 5915) * (e 3).im -
      (3196655 / 507) * (e 4).im := by
  simp only [quadratic, error_real]
  norm_num [weight, height, Fin.sum_univ_succ]
  ring

private theorem quadratic_add (A B : Matrix (Fin 5) (Fin 5) ℂ) :
    quadratic (A + B) = quadratic A + quadratic B := by
  simp only [quadratic, Matrix.add_apply, Complex.add_re, mul_add,
    Finset.sum_add_distrib]

private theorem quadratic_nonneg (A : Matrix (Fin 5) (Fin 5) ℂ) (h : A.PosSemidef) :
    0 ≤ quadratic A := by
  have hn := h.re_dotProduct_nonneg (fun j => (weight j : ℂ))
  simpa [quadratic, dotProduct, Matrix.mulVec, Finset.mul_sum,
    Complex.mul_re, Complex.star_def, mul_assoc, mul_comm, mul_left_comm] using hn

/-- Every complete weighted background of mass at most one remains detected,
even with arbitrary real affine drift and bounded imaginary nodal errors.
The displayed negative margin belongs to the unnormalized fixed direction. -/
theorem five_height_complete_obstruction (beta : ℝ) (μ : Measure ℝ)
    [IsFiniteMeasure μ] (e : Fin 5 → ℂ) (hμ : μ.real univ ≤ 1)
    (he : ∀ j, |(e j).im| ≤ 3 / 10000) :
    quadratic (completeGram beta μ e) ≤ -57119188081 / 48443850000 ∧
      ¬ (completeGram beta μ e).PosSemidef := by
  have hb := background_bound μ
  have hm : μ.real univ * (6241 / 1521) ≤ 6241 / 1521 := by
    nlinarith
  have he0 := abs_le.mp (he 0)
  have he1 := abs_le.mp (he 1)
  have he2 := abs_le.mp (he 2)
  have he3 := abs_le.mp (he 3)
  have he4 := abs_le.mp (he 4)
  have hq : quadratic (completeGram beta μ e) ≤ -57119188081 / 48443850000 := by
    rw [completeGram, quadratic_add, quadratic_add, source_quadratic]
    change -319321467 / 10765300 +
      quadratic (fun j k => ∫ t, poleKernel t j k ∂μ) + quadratic (nodalError e) ≤ _
    rw [error_quadratic]
    linarith
  refine ⟨hq, ?_⟩
  intro h
  have hn := quadratic_nonneg _ h
  linarith

#print axioms five_height_complete_obstruction

end D5.S3.Weil.Pick.CompleteFiveHeightMirror
