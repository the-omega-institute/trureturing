/- GID: D5/S3/Analytic/Fourier/CauchyCornerThinJoint
   generality: G
   mirror-B: D5/B/S3/Analytic/Fourier/CauchyCornerThinJoint
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Rational rank-two approximation of a finite thin Cauchy corner. -/

import D5.S3.Analytic.Fourier.CauchyCornerThinCorrection

/-! # Rational rank-two approximation of a thin Cauchy corner -/

set_option autoImplicit false

noncomputable section

open MeasureTheory MeasureTheory.Measure Set Filter NullConeGravity HilbertSchmidt InnerProductSpace
open scoped ENNReal InnerProductSpace ComplexConjugate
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


private def angle (t : ℝ) : ℝ := Real.arctan t
private def crossReal (t : ℝ) : ℝ := Real.sin (angle t) ^ 2 / 2
private def secondMoment (t : ℝ) : ℝ :=
  (angle t - Real.sin (angle t) * Real.cos (angle t)) / 2
private def determinant (t : ℝ) : ℝ := (angle t ^ 2 - Real.sin (angle t) ^ 2) / 4

private theorem g_identity (t x : ℝ) :
    g t x = Complex.I * (q t x - q t x * inverse x) := by
  by_cases hx : x ∈ Ioo 0 t
  · have hn : denom 1 0 x ≠ 0 := by
      intro h
      have hd := denom_re 1 0 x
      rw [h, Complex.zero_re] at hd
      norm_num at hd
    simp only [g, q, inputFactor, coordinate, indicator_of_mem hx, inverse]
    field_simp [hn]
    simp only [denom, Complex.ofReal_one, Complex.ofReal_zero, zero_add]
    linear_combination (x : ℂ) * Complex.I_sq
  · simp [g, q, inputFactor, hx]

private theorem rational_moments {t : ℝ} (ht : 0 ≤ t) :
    let Q := (q_memLp ht).toLp (q t)
    let G := (g_memLp ht).toLp (g t)
    let Q' := (q_memLp ht).star.toLp (star (q t))
    let G' := (g_memLp ht).star.toLp (star (g t))
    ‖Q‖ ^ 2 = angle t ∧ ‖Q'‖ ^ 2 = angle t ∧
      ‖G‖ ^ 2 = secondMoment t ∧ ‖G'‖ ^ 2 = secondMoment t ∧
      ⟪Q, G⟫_ℂ = (crossReal t : ℂ) + Complex.I * (secondMoment t : ℂ) ∧
      ⟪Q', G'⟫_ℂ = (crossReal t : ℂ) - Complex.I * (secondMoment t : ℂ) := by
  let Q := (q_memLp ht).toLp (q t)
  let G := (g_memLp ht).toLp (g t)
  let Q' := (q_memLp ht).star.toLp (star (q t))
  let G' := (g_memLp ht).star.toLp (star (g t))
  have hi : MemLp inverse ∞ vol := by
    apply memLp_top_of_bound _ 1 ?_
    · apply Measurable.aestronglyMeasurable
      unfold inverse denom
      fun_prop
    · exact .of_forall fun x => by
        rw [inverse, norm_inv]
        exact inv_le_one_of_one_le₀ (denom_zero_row_norm x)
  have hp : MemLp (fun y => q t y * inverse y) 2 vol := (q_memLp ht).mul hi
  let p : Line := (-Complex.I) • hp.star.toLp _
  obtain ⟨hQ', hp₂, hre, him⟩ :=
    CauchyCornerThinCorrection.Moments.cauchy_input_moments
      (Or.inl ⟨t, ht, rfl, rfl⟩) (q_memLp ht) hp
  change ‖Q'‖ ^ 2 = angle t at hQ'
  change ‖p‖ ^ 2 = _ at hp₂
  change (⟪Q', p⟫_ℂ).re = _ at hre
  change (⟪Q', p⟫_ℂ).im = -‖p‖ ^ 2 at him
  have hrepr : G' = (-Complex.I) • Q' - p := by
    apply Lp.ext
    filter_upwards [(g_memLp ht).star.coeFn_toLp, (q_memLp ht).star.coeFn_toLp,
      hp.star.coeFn_toLp, Lp.coeFn_sub ((-Complex.I) • Q') p,
      Lp.coeFn_smul (-Complex.I) Q', Lp.coeFn_smul (-Complex.I) (hp.star.toLp _)]
      with x hg hq hp' hsub hsm hsp
    rw [hsub, Pi.sub_apply, hsm]
    change G' x = (-Complex.I) • Q' x - p x
    rw [show G' x = star (g t x) from hg]
    rw [show Q' x = star (q t x) from hq, show p x = (-Complex.I) •
      (hp.star.toLp _) x from hsp, hp', g_identity]
    simp [smul_eq_mul, mul_sub]
  have hqinner : ⟪Q', Q'⟫_ℂ = (angle t : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, hQ']
  have hpinner : ⟪p, p⟫_ℂ = (↑(‖p‖ ^ 2) : ℂ) :=
    by rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]
  have hG' : ‖G'‖ ^ 2 = secondMoment t := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hrepr]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      map_neg, Complex.conj_I, neg_neg, hqinner, hpinner, ← inner_conj_symm p Q']
    rw [RCLike.re_eq_complex_re]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im, him]
    unfold secondMoment angle
    linarith only [hp₂]
  have hcross' : ⟪Q', G'⟫_ℂ =
      (crossReal t : ℂ) - Complex.I * (secondMoment t : ℂ) := by
    rw [hrepr, inner_sub_right, inner_smul_right, hqinner]
    apply Complex.ext <;>
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, hre, him, crossReal, secondMoment, angle] <;>
      linarith only [hp₂]
  have hcross : ⟪Q, G⟫_ℂ = starRingEnd ℂ ⟪Q', G'⟫_ℂ := by
    rw [L2.inner_def, KernelSections.section_inner vol (q_memLp ht)]
    rw [← integral_conj]
    apply integral_congr_ae
    filter_upwards [(q_memLp ht).coeFn_toLp, (g_memLp ht).coeFn_toLp,
      (g_memLp ht).star.coeFn_toLp] with x hq hg hg'
    rw [RCLike.inner_apply']
    change conj (Q x) * G x = conj (q t x * G' x)
    rw [show Q x = q t x from hq, show G x = g t x from hg,
      show G' x = conj (g t x) from hg', map_mul, Complex.conj_conj]
  rw [hcross', map_sub, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal,
    neg_mul, sub_neg_eq_add] at hcross
  have norm_eq {f : ℝ → ℂ} (hf : MemLp f 2 vol) :
      ‖hf.toLp f‖ ^ 2 = ‖hf.star.toLp (star f)‖ ^ 2 := by
    rw [KernelSections.section_norm vol hf, KernelSections.lp_norm_sq_integral vol]
    exact integral_congr_ae (hf.coeFn_toLp.fun_comp (fun z => ‖z‖ ^ 2))
  exact ⟨(norm_eq (q_memLp ht)).trans hQ', hQ', (norm_eq (g_memLp ht)).trans hG',
    hG', hcross, hcross'⟩

private theorem determinant_identity (t : ℝ) :
    angle t * secondMoment t - crossReal t ^ 2 - secondMoment t ^ 2 = determinant t := by
  unfold secondMoment crossReal determinant angle
  linear_combination -(Real.sin (Real.arctan t) ^ 2 / 4) * Real.sin_sq_add_cos_sq (Real.arctan t)

private theorem determinant_pos {t : ℝ} (ht : 0 < t) : 0 < determinant t := by
  have ha : 0 < angle t := Real.arctan_pos.mpr ht
  have h := pow_lt_pow_left₀ (Real.sin_lt ha) (Real.sin_arctan_nonneg.mpr ht.le) (by decide : 2 ≠ 0)
  unfold determinant
  linarith only [h]


private theorem two_pair_norm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (Q G V W : H) (A B C D m n j k : ℝ)
    (hA : 0 < A) (hdet : 0 < A * B - m ^ 2 - j ^ 2)
    (hQ : ‖Q‖ ^ 2 = A) (hG : ‖G‖ ^ 2 = B)
    (hV : ‖V‖ ^ 2 = C) (hW : ‖W‖ ^ 2 = D)
    (hQG : ⟪Q, G⟫_ℂ = (m : ℂ) + Complex.I * (j : ℂ))
    (hVW : ⟪V, W⟫_ℂ = (n : ℂ) - Complex.I * (k : ℂ)) :
    ‖rankOneTrace Q V - rankOneTrace G W‖ ^ 2 =
      A * C - 2 * m * n + 2 * j * k + B * D +
        2 * Real.sqrt ((A * B - m ^ 2 - j ^ 2) * (C * D - n ^ 2 - k ^ 2)) := by
  let a := Real.sqrt A
  let c := Real.sqrt ((A * B - m ^ 2 - j ^ 2) / A)
  let Z : ℂ := (m : ℂ) + Complex.I * (j : ℂ)
  have ha : 0 < a := Real.sqrt_pos.2 hA
  have hc : 0 < c := Real.sqrt_pos.2 (div_pos hdet hA)
  have ha₂ : a ^ 2 = A := Real.sq_sqrt hA.le
  have hc₂ : c ^ 2 = (A * B - m ^ 2 - j ^ 2) / A :=
    Real.sq_sqrt (div_nonneg hdet.le hA.le)
  have hca : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hcc : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hcA : (A : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  let u : Fin 2 → H := ![((a : ℂ)⁻¹) • Q, ((c : ℂ)⁻¹) • (G - (Z / (A : ℂ)) • Q)]
  let v : Fin 2 → H := ![(a : ℂ) • V - (conj Z / (a : ℂ)) • W, (-(c : ℂ)) • W]
  have diag (x : H) (t : ℝ) (h : ‖x‖ ^ 2 = t) : ⟪x, x⟫_ℂ = (t : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, h]
  have hQQ := diag Q A hQ
  have hGG := diag G B hG
  have hVV := diag V C hV
  have hWW := diag W D hW
  have hGQ : ⟪G, Q⟫_ℂ = conj Z := by rw [← inner_conj_symm, hQG]
  have h01 : ⟪u 0, u 1⟫_ℂ = 0 := by
    simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, inner_smul_left, inner_smul_right,
      inner_sub_right, hQQ, show ⟪Q, G⟫_ℂ = Z from hQG]
    field_simp [hcA]
    ring
  have h00 : ⟪u 0, u 0⟫_ℂ = 1 := by
    simp only [u, Matrix.cons_val_zero, inner_smul_left, inner_smul_right, map_inv₀,
      Complex.conj_ofReal, hQQ, ← ha₂, Complex.ofReal_pow]
    field_simp
  have h11 : ⟪u 1, u 1⟫_ℂ = 1 := by
    simp only [u, Matrix.cons_val_one, Matrix.cons_val_zero, inner_smul_left, inner_smul_right,
      inner_sub_left, inner_sub_right, hQQ, hGG, hGQ, show ⟪Q, G⟫_ℂ = Z from hQG,
      map_inv₀, map_div₀, Complex.conj_ofReal]
    have hz : conj Z * Z = (↑(m ^ 2 + j ^ 2 : ℝ) : ℂ) := by
      dsimp [Z]
      rw [map_add, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal]
      push_cast
      linear_combination -(j : ℂ) ^ 2 * Complex.I_sq
    have hcval : (c : ℂ) ^ 2 = ((A : ℂ) * B - (m : ℂ) ^ 2 - (j : ℂ) ^ 2) / A := by
      exact_mod_cast hc₂
    field_simp [hcA] at hcval
    push_cast at hz
    field_simp [hcc, hcA]
    dsimp [Z] at hz ⊢
    linear_combination -hcval - hz
  have h10 : ⟪u 1, u 0⟫_ℂ = 0 := by rw [← inner_conj_symm, h01, map_zero]
  have hu : Orthonormal ℂ u := by
    rw [orthonormal_iff_ite]
    intro i l
    fin_cases i <;> fin_cases l <;> first
      | simpa using h00
      | simpa using h01
      | simpa using h10
      | simpa using h11
  have heq : rankOneTrace (u 0) (v 0) + rankOneTrace (u 1) (v 1) =
      rankOneTrace Q V - rankOneTrace G W := by
    apply Subtype.ext
    ext1 f
    change rankOne ℂ (u 0) (v 0) f + rankOne ℂ (u 1) (v 1) f =
      rankOne ℂ Q V f - rankOne ℂ G W f
    simp only [u, v, Matrix.cons_val_zero, Matrix.cons_val_one, rankOne_apply,
      inner_sub_left, inner_smul_left, map_div₀, map_neg, Complex.conj_ofReal, Complex.conj_conj]
    have haC : (a : ℂ) ^ 2 = (A : ℂ) := by exact_mod_cast ha₂
    match_scalars
    · field_simp [hca, hcc, hcA]
      linear_combination Z * ⟪W, f⟫_ℂ * haC
    · field_simp [hcc]
  rw [← heq, CauchyCornerThinCorrection.traceNorm_sq_two_rows u v hu]
  have hv₀ : v 0 = (a : ℂ) • V - (conj Z / (a : ℂ)) • W := rfl
  have hv₁ : v 1 = (-(c : ℂ)) • W := rfl
  have hexp : conj Z / (a : ℂ) = ((m / a : ℝ) : ℂ) - Complex.I * ((j / a : ℝ) : ℂ) := by
    simp only [Z, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_div]
    ring
  have hva : (Matrix.gram ℂ v).trace.re = A * C - 2 * m * n + 2 * j * k + B * D := by
    simp only [Matrix.trace_fin_two, Matrix.gram_apply, hv₀, hv₁, hexp, inner_sub_left,
      inner_sub_right, inner_smul_left, inner_smul_right, hVV, hWW, ← inner_conj_symm W V, hVW]
    simp only [map_sub, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal,
      Complex.add_re, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
      Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    field_simp [ha.ne']
    linear_combination (C * a ^ 2 + D * c ^ 2 - B * D) * ha₂ +
      D * ((eq_div_iff hA.ne').mp hc₂)
  have hvd : (Matrix.gram ℂ v).det.re =
      (A * B - m ^ 2 - j ^ 2) * (C * D - n ^ 2 - k ^ 2) := by
    simp only [Matrix.det_fin_two, Matrix.gram_apply, hv₀, hv₁, hexp, inner_sub_left,
      inner_sub_right, inner_smul_left, inner_smul_right, hVV, hWW, ← inner_conj_symm W V, hVW]
    simp only [map_sub, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im]
    have hh : a ^ 2 * c ^ 2 = A * B - m ^ 2 - j ^ 2 := by
      rw [ha₂, hc₂, mul_comm, div_mul_cancel₀ _ hA.ne']
    linear_combination (C * D - n ^ 2 - k ^ 2) * hh
  rw [hva, hvd]

private theorem truncation_norm_sq {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) :
    ‖truncation r s hr.le hs‖ ^ 2 =
      angle r * angle s - 2 * crossReal r * crossReal s + 3 * secondMoment r * secondMoment s +
        2 * Real.sqrt (determinant r * determinant s) := by
  obtain ⟨hQ, _, hG, _, hQG, _⟩ := rational_moments hr.le
  obtain ⟨_, hV, _, hW, _, hVW⟩ := rational_moments hs
  have hdet := determinant_pos hr
  rw [← determinant_identity] at hdet
  have hangle : 0 < angle r := Real.arctan_pos.mpr hr
  unfold truncation
  rw [two_pair_norm _ _ _ _ _ _ _ _ _ _ _ _ hangle hdet
    hQ hG hV hW hQG hVW, determinant_identity, determinant_identity]
  ring

private theorem cauchy_corner_rational_norm_error {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s)
    (hδ : r + s ≤ 1 / 2) :
    ∃ (hK : MemLp (tailKernel 1 r (Ioo 0 s)) 2 volPair)
      (hT : IsTraceClass (integralKernelOp vol (tailKernel 1 r (Ioo 0 s)) hK)),
      |traceNorm (integralKernelOp vol (tailKernel 1 r (Ioo 0 s)) hK) hT -
        Real.sqrt (angle r * angle s - 2 * crossReal r * crossReal s +
          3 * secondMoment r * secondMoment s +
          2 * Real.sqrt (determinant r * determinant s))| ≤
        2 * r ^ 2 * s ^ 2 * Real.sqrt (r * Real.arctan s) := by
  have hs : 0 ≤ s := hr.le.trans hrs
  have h := truncation_norm_sq hr hs
  obtain ⟨hK, hT, herror⟩ := truncation_norm_error hr hrs hδ
  refine ⟨hK, hT, ?_⟩
  rw [← h, Real.sqrt_sq (norm_nonneg _)]
  exact herror

end D5.S3.Analytic.Fourier.CauchyCornerThinJoint
