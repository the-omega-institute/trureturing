/- GID: D5/S3/Analytic/Fourier/CauchyCornerSquareComparison
   generality: G
   mirror-B: D5/B/S3/Analytic/Fourier/CauchyCornerSquareComparison
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Uniform trace-norm comparison for the equal-side Cauchy corner. -/

import D5.S3.Analytic.Fourier.CauchyCornerSquare
import D5.S3.Quantum.Analysis.NullConeGravity.IntegralKernelLinearity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # The rotated comparison on a Cauchy corner square -/

set_option autoImplicit false

noncomputable section

open MeasureTheory MeasureTheory.Measure Set Filter NullConeGravity HilbertSchmidt
open scoped ENNReal ComplexConjugate
open D5.S3.Observer.HilbertGeometry.HilbertPathFundamentalTheorem
open D5.S3.Analytic.Fourier.CauchyCornerTrace
open D5.S3.Analytic.Fourier.CauchyCornerSquare

namespace D5.S3.Analytic.Fourier.CauchyCornerSquareComparison

local notation "ρ" => ((Real.sqrt 2)⁻¹)
local notation "vol" => (volume : Measure ℝ)
local notation "volPair" => (Measure.prod vol vol)
local notation "B₀" => (Real.sqrt 2 * (1 - Real.exp (-2) / 2))

private def coefficient (a t : ℝ) : ℂ :=
  rotation * (Complex.exp (-(a : ℂ) * rotation * (t : ℂ)) -
    Complex.exp (-(a : ℂ) * conj rotation * (t : ℂ)))

private theorem coefficient_norm_le {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    ‖coefficient a t‖ ≤ 2 * ρ * a * t * Real.exp (-(ρ * a) * t) := by
  let z := -(a : ℂ) * conj rotation * (t : ℂ)
  let x : ℝ := -(2 * ρ * a * t)
  have hrot : rotation = conj rotation + Complex.I * ((2 * ρ : ℝ) : ℂ) := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.conj_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    · simp only [Complex.add_im, Complex.conj_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
      change ρ = -ρ + (0 * 0 + 1 * (2 * ρ))
      ring
  have hz : -(a : ℂ) * rotation * (t : ℂ) = z + Complex.I * (x : ℂ) := by
    conv_lhs => rw [hrot]
    dsimp [z, x]
    push_cast
    ring
  have hre : z.re = -(ρ * a) * t := by
    simp only [z, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.conj_re, neg_zero, mul_zero, zero_mul, sub_zero]
    change -a * ρ * t = -(ρ * a) * t
    ring
  have hx : x ≤ 0 := neg_nonpos.mpr (by positivity)
  rw [coefficient, hz, Complex.exp_add, ← mul_sub_one, norm_mul, rotation_norm, one_mul,
    norm_mul, Complex.norm_exp, hre]
  calc
    _ ≤ Real.exp (-(ρ * a) * t) * ‖x‖ :=
      mul_le_mul_of_nonneg_left Real.norm_exp_I_mul_ofReal_sub_one_le (Real.exp_pos _).le
    _ = _ := by rw [Real.norm_eq_abs, abs_of_nonpos hx]; dsimp [x]; ring

private theorem coefficient_norm_le_tail (a t : ℝ) :
    ‖coefficient a t‖ ≤ 2 * Real.exp (-(ρ * a) * t) := by
  have hre (z : ℂ) (hz : z.re = ρ) :
      (-(a : ℂ) * z * (t : ℂ)).re = -(ρ * a) * t := by
    simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
      Complex.ofReal_im, neg_zero, zero_mul, mul_zero, sub_zero, hz]
    ring
  rw [coefficient, norm_mul, rotation_norm, one_mul]
  refine (norm_sub_le _ _).trans_eq ?_
  rw [Complex.norm_exp, Complex.norm_exp, hre rotation rfl,
    hre (conj rotation) (Complex.conj_re _), two_mul]

private def density (a m : ℝ) : ℝ × ℝ → ℝ :=
  (Ioi 0 ×ˢ Ioo 0 m).indicator fun p =>
    ‖coefficient a p.1‖ * Real.exp (-(2 * ρ * p.1) * p.2)

private theorem density_integral {a m : ℝ} (ha : 0 < a) :
    Integrable (density a m) volPair ∧
      (∫ p, density a m p ∂volPair) ≤ B₀ := by
  let g := fun t : ℝ => ∫ u, density a m (t, u)
  have hρ : 0 < ρ := by positivity
  have hρa : 0 < ρ * a := mul_pos hρ ha
  have hrate : -(ρ * a) < 0 := neg_lt_zero.mpr hρa
  let T : ℝ := 2 / (ρ * a)
  have hT : 0 < T := div_pos (by norm_num) hρa
  let main := (Ioi 0).indicator fun t => a * Real.exp (-(ρ * a) * t)
  let tail := (Ioi T).indicator fun t => (a / 2) * Real.exp (-(ρ * a) * t)
  let b := fun t => main t - tail t
  have hmeas : Measurable (density a m) := by
    apply Measurable.indicator _ (measurableSet_Ioi.prod measurableSet_Ioo)
    unfold coefficient
    fun_prop
  have hnonneg (p : ℝ × ℝ) : 0 ≤ density a m p :=
    indicator_nonneg (fun _ _ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) _
  have hmain : Integrable main vol :=
    (integrable_indicator_iff measurableSet_Ioi).2
      ((integrableOn_exp_mul_Ioi hrate 0).const_mul a)
  have htail : Integrable tail vol :=
    (integrable_indicator_iff measurableSet_Ioi).2
      ((integrableOn_exp_mul_Ioi hrate T).const_mul (a / 2))
  have hb : Integrable b vol := hmain.sub htail
  have hsection (t : ℝ) :
      Integrable (fun u => density a m (t, u)) vol ∧ g t ≤ b t := by
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · have ht' : 0 < t := ht
      have hrt : 0 < 2 * ρ * t := by positivity
      have he (u : ℝ) : density a m (t, u) =
          (Ioo 0 m).indicator
          (fun x => ‖coefficient a t‖ * Real.exp (-(2 * ρ * t) * x)) u := by
        by_cases hu : u ∈ Ioo 0 m <;> simp [density, ht, hu]
      have heI : IntegrableOn (fun u => Real.exp (-(2 * ρ * t) * u)) (Ioi 0) :=
        integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hrt) 0
      have hsub : Ioo (0 : ℝ) m ⊆ Ioi 0 := fun _ hu => hu.1
      refine ⟨?_, ?_⟩
      · simp_rw [he]
        exact (integrable_indicator_iff measurableSet_Ioo).2 ((heI.mono_set hsub).const_mul _)
      · simp_rw [g, he]
        rw [integral_indicator measurableSet_Ioo, integral_const_mul]
        have hsp := setIntegral_mono_set heI (.of_forall fun _ => (Real.exp_pos _).le)
          (Eventually.of_forall hsub)
        rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hrt)] at hsp
        simp only [mul_zero, Real.exp_zero, neg_div_neg_eq, one_div] at hsp
        calc
          _ ≤ ‖coefficient a t‖ * (2 * ρ * t)⁻¹ :=
            mul_le_mul_of_nonneg_left hsp (norm_nonneg _)
          _ ≤ b t := by
            dsimp [b, main, tail]
            rw [indicator_of_mem ht]
            by_cases htailt : t ∈ Ioi T
            · rw [indicator_of_mem htailt, show
                  a * Real.exp (-(ρ * a) * t) - (a / 2) * Real.exp (-(ρ * a) * t) =
                    (a / 2) * Real.exp (-(ρ * a) * t) by ring]
              have hcut : 2 ≤ ρ * a * t :=
                (by simpa only [mul_comm t] using
                  (div_lt_iff₀ hρa).mp (show T < t from htailt) : 2 < ρ * a * t).le
              refine (mul_le_mul_of_nonneg_right (coefficient_norm_le_tail a t)
                (by positivity)).trans ?_
              rw [← div_eq_mul_inv]
              refine (div_le_iff₀ hrt).2 ?_
              calc
                _ ≤ (ρ * a * t) * Real.exp (-(ρ * a) * t) :=
                  mul_le_mul_of_nonneg_right hcut (Real.exp_pos _).le
                _ = _ := by ring
            · rw [indicator_of_notMem htailt, sub_zero]
              calc
                _ ≤ (2 * ρ * a * t * Real.exp (-(ρ * a) * t)) * (2 * ρ * t)⁻¹ :=
                  mul_le_mul_of_nonneg_right (coefficient_norm_le ha ht') (by positivity)
                _ = _ := by field_simp
    · have htailt : t ∉ Ioi T := fun h => ht (hT.trans (show T < t from h))
      simp [density, g, b, main, tail, ht, htailt]
  have hg : Integrable g vol := by
    apply hb.mono' hmeas.aestronglyMeasurable.integral_prod_right'
    refine .of_forall fun t => ?_
    rw [Real.norm_of_nonneg (integral_nonneg fun u => hnonneg (t, u))]
    exact (hsection t).2
  have hd : Integrable (density a m) volPair := by
    apply (integrable_prod_iff hmeas.aestronglyMeasurable).2
    refine ⟨.of_forall fun t => (hsection t).1, ?_⟩
    simpa only [Real.norm_of_nonneg (hnonneg _)] using hg
  refine ⟨hd, ?_⟩
  rw [integral_prod _ hd]
  calc
    _ ≤ ∫ t, b t := integral_mono hg hb fun t => (hsection t).2
    _ = _ := by
      change (∫ t, main t - tail t) = _
      rw [integral_sub hmain htail]
      dsimp [main, tail]
      rw [integral_indicator measurableSet_Ioi, integral_indicator measurableSet_Ioi,
        integral_const_mul, integral_const_mul, integral_exp_mul_Ioi hrate,
        integral_exp_mul_Ioi hrate]
      have hcut : -(ρ * a) * T = -2 := by dsimp [T]; field_simp
      rw [hcut, mul_zero, Real.exp_zero, neg_div_neg_eq, neg_div_neg_eq]
      field_simp

private def amplitude (a t : ℝ) : ℂ := (Real.sqrt ‖coefficient a t‖ : ℂ)
private def phase (a t : ℝ) : ℂ := coefficient a t / amplitude a t

private theorem amplitude_norm_sq (a t : ℝ) :
    ‖amplitude a t‖ ^ 2 = ‖coefficient a t‖ := by
  rw [amplitude, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (norm_nonneg _)]

private theorem weight_product (a t : ℝ) : amplitude a t * phase a t = coefficient a t := by
  by_cases h : coefficient a t = 0
  · simp [phase, h]
  · have hd : amplitude a t ≠ 0 :=
      norm_pos_iff.mp (by
        rw [amplitude, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.sqrt_pos.2 (norm_pos_iff.mpr h))]
        exact Real.sqrt_pos.2 (norm_pos_iff.mpr h))
    simp [phase, mul_comm (amplitude a t), hd]

private theorem phase_norm_sq (a t : ℝ) : ‖phase a t‖ ^ 2 = ‖coefficient a t‖ := by
  by_cases h : coefficient a t = 0
  · simp [phase, h]
  · rw [phase, norm_div, div_pow, amplitude_norm_sq, pow_two,
      mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr h)]

private def feature (m : ℝ) (w : ℝ → ℂ) : ℝ × ℝ → ℂ :=
  (Ioi 0 ×ˢ Ioo 0 m).indicator fun p =>
    w p.1 * Complex.exp (-(conj rotation) * (p.2 : ℂ) * (p.1 : ℂ))

private theorem feature_memLp_energy {a m : ℝ} (ha : 0 < a) {w : ℝ → ℂ}
    (hw : Measurable w) (hsq : ∀ t, ‖w t‖ ^ 2 = ‖coefficient a t‖) :
    MemLp (feature m w) 2 volPair ∧
      (∫ p, ‖feature m w p‖ ^ 2 ∂volPair) ≤ B₀ := by
  have hm : Measurable (feature m w) := by
    apply Measurable.indicator _ (measurableSet_Ioi.prod measurableSet_Ioo)
    fun_prop
  have he (p : ℝ × ℝ) : ‖feature m w p‖ ^ 2 = density a m p := by
    by_cases hp : p ∈ Ioi 0 ×ˢ Ioo 0 m
    · simp only [feature, density, indicator_of_mem hp, norm_mul, mul_pow, hsq, Complex.norm_exp,
        ← Real.exp_nat_mul, Complex.mul_re, Complex.neg_re, Complex.conj_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero]
      change ‖coefficient a p.1‖ * Real.exp (↑(2 : ℕ) * (-ρ * p.2 * p.1)) = _
      push_cast
      congr 2
      ring
    · simp [feature, density, indicator_of_notMem hp]
  obtain ⟨hi, hb⟩ := density_integral (m := m) ha
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
  simpa only [he] using And.intro hi hb

private theorem complex_ray {b : ℂ} (hb : 0 < b.re) :
    ∫ t : ℝ in Ioi 0, Complex.exp (-b * (t : ℂ)) = b⁻¹ := by
  rw [integral_exp_mul_complex_Ioi (by simpa only [Complex.neg_re] using neg_lt_zero.mpr hb)]
  simp [div_eq_mul_inv]

private theorem rotated_kernel {a m : ℝ} (ha : 0 < a) (p : ℝ × ℝ) :
    cornerKernel a m m p - Complex.I * carlemanKernel a m p =
      ∫ t, feature m (amplitude a) (t, p.1) * feature m (phase a) (t, p.2) := by
  by_cases hx : p.1 ∈ Ioo 0 m
  · by_cases hy : p.2 ∈ Ioo 0 m
    · let b := rate a p.1 + rate a p.2
      let r : ℝ := a + p.1 + p.2
      let c : ℂ := conj rotation * (r : ℂ)
      have hρ : 0 < ρ := by positivity
      have hr : 0 < r := by dsimp [r]; linarith [hx.1, hy.1]
      have hb : 0 < b.re := by
        simp only [b, Complex.add_re, rate_re]
        exact add_pos (mul_pos hρ (by linarith [hx.1])) (mul_pos hρ (by linarith [hy.1]))
      have hc : 0 < c.re := by
        simpa only [c, Complex.mul_re, Complex.conj_re, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero, show rotation.re = ρ from rfl]
          using mul_pos hρ hr
      have hrot : rotation = Complex.I * conj rotation := by
        apply Complex.ext <;> simp [rotation, Complex.mul_re, Complex.mul_im]
      have hrot0 : rotation ≠ 0 := norm_ne_zero_iff.mp (by rw [rotation_norm]; norm_num)
      have hconj0 : conj rotation ≠ 0 := (map_ne_zero _).mpr hrot0
      have he (t : ℝ) :
          feature m (amplitude a) (t, p.1) * feature m (phase a) (t, p.2) =
            (Ioi 0).indicator (fun s : ℝ =>
              rotation * (Complex.exp (-b * (s : ℂ)) - Complex.exp (-c * (s : ℂ)))) t := by
        by_cases ht : t ∈ Ioi 0
        · have htx : (t, p.1) ∈ Ioi 0 ×ˢ Ioo 0 m := ⟨ht, hx⟩
          have hty : (t, p.2) ∈ Ioi 0 ×ˢ Ioo 0 m := ⟨ht, hy⟩
          simp only [feature, indicator_of_mem htx, indicator_of_mem hty, indicator_of_mem ht]
          rw [mul_mul_mul_comm, weight_product, ← Complex.exp_add, coefficient,
            mul_assoc, sub_mul, ← Complex.exp_add, ← Complex.exp_add]
          have h₁ : -(a : ℂ) * rotation * ↑t +
              (-(conj rotation) * ↑p.1 * ↑t + -(conj rotation) * ↑p.2 * ↑t) =
                -b * ↑t := by
            dsimp [b, rate]
            ring
          have h₂ : -(a : ℂ) * conj rotation * ↑t +
              (-(conj rotation) * ↑p.1 * ↑t + -(conj rotation) * ↑p.2 * ↑t) =
                -c * ↑t := by
            dsimp [c, r]
            push_cast
            ring
          rw [h₁, h₂]
        · simp [feature, ht]
      simp_rw [he]
      rw [integral_indicator measurableSet_Ioi, integral_const_mul, integral_sub,
        complex_ray hb, complex_ray hc]
      · have hp : p ∈ Ioo 0 m ×ˢ Ioo 0 m := ⟨hx, hy⟩
        rw [cornerKernel, carlemanKernel, indicator_of_mem hp, indicator_of_mem hp, mul_sub]
        have h₁ : rotation * b⁻¹ = (denom a p.1 p.2)⁻¹ := by
          change rotation * (rate a p.1 + rate a p.2)⁻¹ = _
          rw [rate_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ hrot0, one_mul]
        have h₂ : rotation * c⁻¹ = Complex.I * (r : ℂ)⁻¹ := by
          calc
            _ = (Complex.I * conj rotation) * c⁻¹ := congrArg (· * c⁻¹) hrot
            _ = _ := by
              rw [show c = conj rotation * (r : ℂ) from rfl, mul_inv, mul_assoc,
                ← mul_assoc (conj rotation), mul_inv_cancel₀ hconj0, one_mul]
        rw [h₁, h₂]
      · exact integrableOn_exp_mul_complex_Ioi
          (by simpa only [Complex.neg_re] using neg_lt_zero.mpr hb) 0
      · exact integrableOn_exp_mul_complex_Ioi
          (by simpa only [Complex.neg_re] using neg_lt_zero.mpr hc) 0
    · simp [cornerKernel, carlemanKernel, feature, indicator_apply, hy]
  · simp [cornerKernel, carlemanKernel, feature, indicator_apply, hx]


private theorem signed_comparison {a m : ℝ} (ha : 0 < a)
    (hS : MemLp (cornerKernel a m m) 2 volPair)
    (hB : MemLp (carlemanKernel a m) 2 volPair) :
    ∃ hD : IsTraceClass (integralKernelOp vol (cornerKernel a m m) hS -
        Complex.I • integralKernelOp vol (carlemanKernel a m) hB),
      traceNorm (integralKernelOp vol (cornerKernel a m m) hS -
          Complex.I • integralKernelOp vol (carlemanKernel a m) hB) hD ≤ B₀ := by
  let A := integralKernelOp vol (cornerKernel a m m) hS
  let B := integralKernelOp vol (carlemanKernel a m) hB
  let K := ![cornerKernel a m m, carlemanKernel a m]
  let w : Fin 2 → ℂ := ![1, -Complex.I]
  have hK (i : Fin 2) : MemLp (K i) 2 volPair := by
    fin_cases i
    · exact hS
    · exact hB
  have he (p : ℝ × ℝ) : (∑ i, w i * K i p) =
      (cornerKernel a m m - Complex.I • carlemanKernel a m) p := by
    simp [Fin.sum_univ_two, K, w, sub_eq_add_neg]
  have hD : MemLp (fun p => ∑ i, w i * K i p) 2 volPair :=
    (hS.sub (hB.const_smul Complex.I)).ae_eq (.of_forall fun p => (he p).symm)
  have hop : integralKernelOp vol _ hD = A - Complex.I • B := by
    rw [kernelOp_weighted_sum K hK w hD]
    ext1 f
    simp [Fin.sum_univ_two, K, w, A, B, sub_eq_add_neg]
  let F : ℝ × ℝ → ℂ := fun p => feature m (amplitude a) p.swap
  let G : ℝ × ℝ → ℂ := feature m (phase a)
  have hmeas : Measurable (coefficient a) := by unfold coefficient; fun_prop
  have hampl : Measurable (amplitude a) := Complex.continuous_ofReal.measurable.comp hmeas.norm.sqrt
  obtain ⟨hF', hEF'⟩ := feature_memLp_energy (m := m) ha hampl (amplitude_norm_sq a)
  obtain ⟨hG, hEG⟩ := feature_memLp_energy (m := m) ha (hmeas.div hampl) (phase_norm_sq a)
  change MemLp G 2 volPair at hG
  change (∫ p, ‖G p‖ ^ 2 ∂volPair) ≤ B₀ at hEG
  have hF : MemLp F 2 volPair := hF'.comp_measurePreserving measurePreserving_swap
  have hEF : (∫ p, ‖F p‖ ^ 2 ∂volPair) ≤ B₀ :=
    (integral_prod_swap fun p => ‖feature m (amplitude a) p‖ ^ 2).trans_le hEF'
  have hFG := integralKernelOp_comp vol _ F G hD hF hG
    (Eventually.of_forall fun p => (he p).trans (rotated_kernel ha p))
  let Line := Lp ℂ 2 vol
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  let : SecondCountableTopology Line := Lp.SecondCountableTopology
  obtain ⟨s, b, hb⟩ := exists_hilbertBasis ℂ Line
  let : Countable s :=
    (CountableBasisPort.countable_of_orthonormal (hb ▸ b.orthonormal)).to_subtype
  have hHSF := integralKernelOp_hilbertSchmidt vol F hF
  have hHSG := integralKernelOp_hilbertSchmidt vol G hG
  have hprod := isTraceClass_mul_of_isHilbertSchmidt hHSF hHSG
  have hOp := hop.symm.trans hFG
  refine ⟨hOp.symm ▸ hprod, ?_⟩
  have hnorm := traceNorm_mul_le_of_isHilbertSchmidt hHSF hHSG hprod b
  rw [integralKernelOp_basis_sq vol b, integralKernelOp_basis_sq vol b] at hnorm
  calc
    _ = traceNorm _ hprod := by congr 1
    _ ≤ _ := hnorm
    _ ≤ Real.sqrt B₀ * Real.sqrt B₀ :=
      mul_le_mul (Real.sqrt_le_sqrt hEF) (Real.sqrt_le_sqrt hEG)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := Real.mul_self_sqrt ((integral_nonneg fun _ => sq_nonneg _).trans hEG)

/-- The rotated trace-norm distance and the absolute logarithmic error each admit the
explicit uniform bound `√2 * (1 - exp (-2) / 2)`, strictly below `√2`. -/
theorem cauchy_corner_square_comparison_improved (a m : ℝ) (ha : 0 < a) (hm : 0 ≤ m) :
    ∃ (hS : MemLp (cornerKernel a m m) 2 volPair)
      (hB : MemLp (carlemanKernel a m) 2 volPair)
      (hST : IsTraceClass (integralKernelOp vol (cornerKernel a m m) hS))
      (hDT : IsTraceClass (integralKernelOp vol (cornerKernel a m m) hS -
        Complex.I • integralKernelOp vol (carlemanKernel a m) hB)),
      traceNorm (integralKernelOp vol (cornerKernel a m m) hS -
          Complex.I • integralKernelOp vol (carlemanKernel a m) hB) hDT ≤ B₀ ∧
        |traceNorm (integralKernelOp vol (cornerKernel a m m) hS) hST -
          1 / 2 * Real.log (1 + 2 * m / a)| ≤ B₀ ∧ B₀ < Real.sqrt 2 := by
  obtain ⟨hS, hST, _⟩ := cauchy_corner_trace a m m ha hm hm
  obtain ⟨hB, hBT, _, hnormB⟩ := carleman_square_trace a m ha hm
  obtain ⟨hDT, hbound⟩ := signed_comparison ha hS hB
  refine ⟨hS, hB, hST, hDT, hbound, ?_, ?_⟩
  · let S := TraceClass.ofOperator _ hST
    let B := TraceClass.ofOperator _ hBT
    have hnorm : ‖(Complex.I • B : TraceClass (Lp ℂ 2 vol))‖ = ‖B‖ := by
      rw [norm_smul, Complex.norm_I, one_mul]
    have h := abs_norm_sub_norm_le S (Complex.I • B)
    rw [hnorm] at h
    rw [← hnormB]
    exact h.trans hbound
  · exact mul_lt_of_lt_one_right (Real.sqrt_pos.2 (by norm_num))
      (by linarith [Real.exp_pos (-2)])

/-- The equal-side Cauchy corner differs from the imaginary multiple of its positive comparator
by at most √2 in full trace norm. Its norm lies within √2 of the exact positive square norm. -/
theorem cauchy_corner_square_comparison (a m : ℝ) (ha : 0 < a) (hm : 0 ≤ m) :
    ∃ (hS : MemLp (cornerKernel a m m) 2 volPair)
      (hB : MemLp (carlemanKernel a m) 2 volPair)
      (hST : IsTraceClass (integralKernelOp vol (cornerKernel a m m) hS))
      (hDT : IsTraceClass (integralKernelOp vol (cornerKernel a m m) hS -
        Complex.I • integralKernelOp vol (carlemanKernel a m) hB)),
      traceNorm (integralKernelOp vol (cornerKernel a m m) hS -
          Complex.I • integralKernelOp vol (carlemanKernel a m) hB) hDT ≤ Real.sqrt 2 ∧
        |traceNorm (integralKernelOp vol (cornerKernel a m m) hS) hST -
          1 / 2 * Real.log (1 + 2 * m / a)| ≤ Real.sqrt 2 := by
  obtain ⟨hS, hB, hST, hDT, hdist, habs, hlt⟩ :=
    cauchy_corner_square_comparison_improved a m ha hm
  exact ⟨hS, hB, hST, hDT, hdist.trans hlt.le, habs.trans hlt.le⟩

end D5.S3.Analytic.Fourier.CauchyCornerSquareComparison
