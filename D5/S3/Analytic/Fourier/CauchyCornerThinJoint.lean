/- GID: D5/S3/Analytic/Fourier/CauchyCornerThinJoint
   generality: G
   mirror-B: D5/B/S3/Analytic/Fourier/CauchyCornerThinJoint
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Rational rank-two approximation of a finite thin Cauchy corner. -/

import D5.S3.Analytic.Fourier.CauchyCornerThin

/-! # Rational rank-two approximation of a thin Cauchy corner -/

set_option autoImplicit false

noncomputable section

open MeasureTheory MeasureTheory.Measure Set Filter NullConeGravity HilbertSchmidt InnerProductSpace
open scoped ENNReal InnerProductSpace
open D5.S3.Analytic.Fourier.CauchyCornerTrace (denom denom_re)
open D5.S3.Analytic.Fourier.CauchyCornerTail
open D5.S3.Analytic.Fourier.CauchyCornerThin
open D5.S3.Analytic.Fourier.CauchyCornerThin.Rows (inputFactor inputFactor_norm
  multiplier_norm denom_zero_row_norm rankOneTrace_ae)
open D5.S3.Quantum.Analysis.Hankel (rankOneTrace)

namespace D5.S3.Analytic.Fourier.CauchyCornerThinJoint

local notation "vol" => (volume : Measure ℝ)
local notation "volPair" => (Measure.prod vol vol)
local notation "Line" => (Lp ℂ 2 vol)

private def inverse (x : ℝ) : ℂ := (denom 1 0 x)⁻¹

private def q (t : ℝ) : ℝ → ℂ := inputFactor (Ioo 0 t)

private def coordinate (t : ℝ) : ℝ → ℂ :=
  (Ioo 0 t).indicator fun x => (x : ℂ) * inverse x

private def g (t : ℝ) : ℝ → ℂ := fun x => q t x * coordinate t x

private theorem coordinate_measurable (t : ℝ) : Measurable (coordinate t) := by
  apply Measurable.indicator _ measurableSet_Ioo
  unfold inverse denom
  fun_prop

private theorem coordinate_bound {t : ℝ} (ht : 0 ≤ t) (x : ℝ) : ‖coordinate t x‖ ≤ t := by
  have hi : ‖inverse x‖ ≤ 1 := by
    rw [inverse, norm_inv]
    exact inv_le_one_of_one_le₀ (denom_zero_row_norm x)
  by_cases hx : x ∈ Ioo 0 t
  · rw [coordinate, indicator_of_mem hx, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hx.1.le]
    exact (mul_le_of_le_one_right hx.1.le hi).trans hx.2.le
  · simp [coordinate, hx, ht]

private theorem q_memLp {t : ℝ} (ht : 0 ≤ t) : MemLp (q t) 2 vol := by
  have hv : (∫ x in Ioo 0 t, (1 + x ^ 2)⁻¹) = Real.arctan t := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht,
      integral_inv_one_add_sq, Real.arctan_zero, sub_zero]
  exact (inputFactor_norm measurableSet_Ioo hv).choose

private theorem g_memLp {t : ℝ} (ht : 0 ≤ t) : MemLp (g t) 2 vol :=
  (q_memLp ht).mul (memLp_top_of_bound (coordinate_measurable t).aestronglyMeasurable t
    (.of_forall (coordinate_bound ht)))

private theorem square_memLp {t : ℝ} (ht : 0 ≤ t) :
    MemLp (fun x => coordinate t x ^ 2) ∞ vol :=
  memLp_top_of_bound ((coordinate_measurable t).pow_const 2).aestronglyMeasurable (t ^ 2)
    (.of_forall fun x => by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (coordinate_bound ht x) _)

private def truncation (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) : TraceClass Line :=
  rankOneTrace ((q_memLp hr).toLp (q r)) ((q_memLp hs).star.toLp (star (q s))) -
    rankOneTrace ((g_memLp hr).toLp (g r)) ((g_memLp hs).star.toLp (star (g s)))

private theorem kernel_split (r s x y : ℝ) :
    tailKernel 1 r (Ioo 0 s) (x, y) =
      q r x * q s y - g r x * g s y +
        coordinate r x ^ 2 * tailKernel 1 r (Ioo 0 s) (x, y) * coordinate s y ^ 2 := by
  by_cases hx : x ∈ Ioo 0 r <;> by_cases hy : y ∈ Ioo 0 s
  · have hxy : (x, y) ∈ Ioo 0 r ×ˢ Ioo 0 s := ⟨hx, hy⟩
    have hne (u v : ℝ) : denom 1 u v ≠ 0 := by
      intro h
      have hd := denom_re 1 u v
      rw [h, Complex.zero_re] at hd
      norm_num at hd
    simp only [tailKernel, q, g, coordinate, inputFactor, inverse,
      indicator_of_mem hxy, indicator_of_mem hx, indicator_of_mem hy]
    field_simp [hne x y, hne 0 x, hne 0 y]
    simp only [denom, Complex.ofReal_one, Complex.ofReal_zero, zero_add]
    ring_nf
    norm_num [Complex.I_sq]
    ring
  all_goals simp [tailKernel, q, g, coordinate, inputFactor, hx, hy]

private theorem operator_split {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hK : MemLp (tailKernel 1 r (Ioo 0 s)) 2 volPair) :
    let T := integralKernelOp vol (tailKernel 1 r (Ioo 0 s)) hK
    T = (truncation r s hr hs).1 +
      mulOp vol _ (square_memLp hr) * T * mulOp vol _ (square_memLp hs) := by
  let K := tailKernel 1 r (Ioo 0 s)
  let T := integralKernelOp vol K hK
  let P := truncation r s hr hs
  let L := rankOneTrace ((q_memLp hr).toLp _) ((q_memLp hs).star.toLp _)
  let M := rankOneTrace ((g_memLp hr).toLp _) ((g_memLp hs).star.toLp _)
  let W : ℝ × ℝ → ℂ := fun p => coordinate r p.1 ^ 2 * K p * coordinate s p.2 ^ 2
  obtain ⟨hW, hw⟩ : ∃ h : MemLp W 2 volPair,
      mulOp vol _ (square_memLp hr) * T * mulOp vol _ (square_memLp hs) =
        integralKernelOp vol W h :=
    ⟨_, integralKernelOp_mulOp_both vol K hK _ _ (square_memLp hr) (square_memLp hs)⟩
  change T = P.1 + _
  rw [hw]
  ext1 f
  apply Lp.ext
  have hP : P.1 f = L.1 f - M.1 f := rfl
  filter_upwards [integralKernelOp_ae vol K hK f, integralKernelOp_ae vol W hW f,
    rankOneTrace_ae (q_memLp hr) (q_memLp hs) f,
    rankOneTrace_ae (g_memLp hr) (g_memLp hs) f,
    Lp.coeFn_add (P.1 f) (integralKernelOp vol W hW f),
    Lp.coeFn_sub (L.1 f) (M.1 f),
    KernelSections.kernel_section_memLp vol hW] with x hx hweight hL hM hadd hsub hsection
  change (T f) x = (P.1 f + integralKernelOp vol W hW f) x
  rw [hadd, Pi.add_apply, hP, hsub, Pi.sub_apply, hx, hweight]
  change (∫ y, K (x, y) * f y) = (L.1 f) x - (M.1 f) x + ∫ y, W (x, y) * f y
  change (L.1 f) x = _ at hL
  change (M.1 f) x = _ at hM
  have hiq : Integrable (fun y => q r x * (q s y * f y)) vol := ((q_memLp hs).integrable_mul (Lp.memLp f)).const_mul (q r x)
  have hig : Integrable (fun y => g r x * (g s y * f y)) vol := ((g_memLp hs).integrable_mul (Lp.memLp f)).const_mul (g r x)
  rw [hL, hM, ← integral_const_mul, ← integral_const_mul, ← integral_sub hiq hig]
  have hiW : Integrable (fun y => W (x, y) * f y) vol := hsection.integrable_mul (Lp.memLp f)
  have hiDiff : Integrable (fun y => q r x * (q s y * f y) - g r x * (g s y * f y)) vol :=
    hiq.sub hig
  rw [← integral_add hiDiff hiW]
  exact integral_congr_ae (.of_forall fun y => by
    change tailKernel 1 r (Ioo 0 s) (x, y) * f y = _
    rw [kernel_split r s x y]
    change _ = q r x * (q s y * f y) - g r x * (g s y * f y) +
      (coordinate r x ^ 2 * tailKernel 1 r (Ioo 0 s) (x, y) * coordinate s y ^ 2) * f y
    ring)

private theorem residual_bound {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hK : MemLp (tailKernel 1 r (Ioo 0 s)) 2 volPair)
    (hT : IsTraceClass (integralKernelOp vol (tailKernel 1 r (Ioo 0 s)) hK)) :
    let T := TraceClass.ofOperator (integralKernelOp vol (tailKernel 1 r (Ioo 0 s)) hK) hT
    ‖T - truncation r s hr hs‖ ≤ r ^ 2 * s ^ 2 * ‖T‖ := by
  let T := TraceClass.ofOperator (integralKernelOp vol (tailKernel 1 r (Ioo 0 s)) hK) hT
  let A := mulOp vol _ (square_memLp hr)
  let B := mulOp vol _ (square_memLp hs)
  let R := TraceClass.ofOperator (A * T.1 * B) (isTraceClass_mul_mul hT)
  have hR : T - truncation r s hr hs = R := by
    apply Subtype.ext
    change T.1 - (truncation r s hr hs).1 = A * T.1 * B
    exact sub_eq_iff_eq_add'.2 (operator_split hr hs hK)
  have hA : ‖A‖ ≤ r ^ 2 := multiplier_norm (sq_nonneg r) (square_memLp hr) fun x => by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (coordinate_bound hr x) _
  have hB : ‖B‖ ≤ s ^ 2 := multiplier_norm (sq_nonneg s) (square_memLp hs) fun x => by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (coordinate_bound hs x) _
  change ‖T - truncation r s hr hs‖ ≤ _
  rw [hR, TraceClass.norm_eq_traceNorm R]
  calc
    _ ≤ ‖A‖ * ‖T‖ * ‖B‖ := by
      rw [TraceClass.norm_eq_traceNorm T]
      exact traceNorm_mul_mul_le hT _
    _ ≤ r ^ 2 * ‖T‖ * s ^ 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_right hA (norm_nonneg _)) hB
        (norm_nonneg _) (mul_nonneg (sq_nonneg _) (norm_nonneg _))
    _ = _ := by ring

/-- The finite rational truncation compares to the actual Cauchy operator in trace norm. -/
private theorem truncation_norm_error {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s)
    (hδ : r + s ≤ 1 / 2) :
    ∃ (hK : MemLp (tailKernel 1 r (Ioo 0 s)) 2 volPair)
      (hT : IsTraceClass (integralKernelOp vol (tailKernel 1 r (Ioo 0 s)) hK)),
      |traceNorm (integralKernelOp vol (tailKernel 1 r (Ioo 0 s)) hK) hT -
        ‖truncation r s hr.le (hr.le.trans hrs)‖| ≤
        2 * r ^ 2 * s ^ 2 * Real.sqrt (r * Real.arctan s) := by
  have hr₁ : r < 1 := by linarith
  obtain ⟨hK, hT, habs, _⟩ := cauchy_corner_thin_leading r _ _ hr.le hr₁
    (Or.inl ⟨s, hrs, rfl, rfl⟩)
  let T := TraceClass.ofOperator (integralKernelOp vol (tailKernel 1 r (Ioo 0 s)) hK) hT
  let E := Real.sqrt (r * Real.arctan s)
  have hroot : 1 ≤ Real.sqrt 3 := by
    have hsqrt := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    nlinarith only [hsqrt, Real.sqrt_nonneg 3]
  have hsmall : r ≤ Real.sqrt 3 * (1 - r) := by
    have h := mul_le_mul_of_nonneg_right hroot (sub_nonneg.mpr hr₁.le)
    linarith only [h, hrs, hδ]
  have hrat : E * r / (Real.sqrt 3 * (1 - r)) ≤ E := by
    apply (div_le_iff₀ (by positivity)).2
    nlinarith only [mul_le_mul_of_nonneg_left hsmall (show 0 ≤ E from Real.sqrt_nonneg _)]
  have hn : ‖T‖ ≤ 2 * E := by
    change |‖T‖ - E| ≤ _ at habs
    linarith only [(abs_le.mp habs).2, hrat]
  refine ⟨hK, hT, ?_⟩
  change |‖T‖ - _| ≤ _
  calc
    _ ≤ ‖T - truncation r s hr.le (hr.le.trans hrs)‖ := abs_norm_sub_norm_le _ _
    _ ≤ r ^ 2 * s ^ 2 * ‖T‖ := residual_bound hr.le (hr.le.trans hrs) hK hT
    _ ≤ r ^ 2 * s ^ 2 * (2 * E) := mul_le_mul_of_nonneg_left hn (by positivity)
    _ = _ := by ring

end D5.S3.Analytic.Fourier.CauchyCornerThinJoint
