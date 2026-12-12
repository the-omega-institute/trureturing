/- GID: D5/S3/Analytic/Fourier/CauchyCornerThinJoint
   generality: G
   mirror-B: D5/B/S3/Analytic/Fourier/CauchyCornerThinJoint
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Rational rank-two approximation of a finite thin Cauchy corner. -/

import D5.S3.Analytic.Fourier.CauchyCornerThinSign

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
  have hiq : Integrable (fun y => q r x * (q s y * f y)) vol :=
    ((q_memLp hs).integrable_mul (Lp.memLp f)).const_mul (q r x)
  have hig : Integrable (fun y => g r x * (g s y * f y)) vol :=
    ((g_memLp hs).integrable_mul (Lp.memLp f)).const_mul (g r x)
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
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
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

private def approximationSq (r s : ℝ) : ℝ :=
  angle r * angle s - 2 * crossReal r * crossReal s + 3 * secondMoment r * secondMoment s +
    2 * Real.sqrt (determinant r * determinant s)

private theorem cauchy_corner_rational_norm_error {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s)
    (hδ : r + s ≤ 1 / 2) :
    ∃ (hK : MemLp (tailKernel 1 r (Ioo 0 s)) 2 volPair)
      (hT : IsTraceClass (integralKernelOp vol (tailKernel 1 r (Ioo 0 s)) hK)),
      |traceNorm (integralKernelOp vol (tailKernel 1 r (Ioo 0 s)) hK) hT -
        Real.sqrt (approximationSq r s)| ≤
        2 * r ^ 2 * s ^ 2 * Real.sqrt (r * Real.arctan s) := by
  have hs : 0 ≤ s := hr.le.trans hrs
  have h := truncation_norm_sq hr hs
  obtain ⟨hK, hT, herror⟩ := truncation_norm_error hr hrs hδ
  refine ⟨hK, hT, ?_⟩
  rw [approximationSq, ← h, Real.sqrt_sq (norm_nonneg _)]
  exact herror


private theorem arctan_cubic {t : ℝ} (ht : 0 ≤ t) :
    t - t ^ 3 / 3 ≤ angle t ∧ angle t ≤ t - t ^ 3 / 3 + t ^ 5 / 5 := by
  let f : ℝ → ℝ := fun x => 1 - x ^ 2
  let g : ℝ → ℝ := fun x => (1 + x ^ 2)⁻¹
  let k : ℝ → ℝ := fun x => 1 - x ^ 2 + x ^ 4
  have hf : Continuous f := by fun_prop
  have hg : Continuous g := by
    apply Continuous.inv₀ (by fun_prop)
    intro x
    positivity
  have hk : Continuous k := by fun_prop
  have hfg : ∀ x ∈ Icc 0 t, f x ≤ g x := by
    intro x _
    dsimp [f, g]
    rw [inv_eq_one_div, le_div_iff₀ (by positivity)]
    nlinarith only [pow_nonneg (sq_nonneg x) 2]
  have hgk : ∀ x ∈ Icc 0 t, g x ≤ k x := by
    intro x _
    dsimp [g, k]
    rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
    nlinarith only [pow_nonneg (sq_nonneg x) 3]
  have h₁ := intervalIntegral.integral_mono_on (μ := vol) ht (hf.intervalIntegrable 0 t)
    (hg.intervalIntegrable 0 t) hfg
  have h₂ := intervalIntegral.integral_mono_on (μ := vol) ht (hg.intervalIntegrable 0 t)
    (hk.intervalIntegrable 0 t) hgk
  have hfint : (∫ x in (0 : ℝ)..t, f x) = t - t ^ 3 / 3 := by
    norm_num [f, intervalIntegral.integral_sub, integral_pow]
  have hkint : (∫ x in (0 : ℝ)..t, k x) = t - t ^ 3 / 3 + t ^ 5 / 5 := by
    have hi : IntervalIntegrable (fun x : ℝ => x ^ 4) vol 0 t :=
      (continuous_id.pow 4).intervalIntegrable _ _
    rw [show k = fun x => f x + x ^ 4 from rfl, intervalIntegral.integral_add
      (hf.intervalIntegrable 0 t) hi, hfint, integral_pow]
    norm_num
  have hgint : (∫ x in (0 : ℝ)..t, g x) = angle t := by
    rw [show g = fun x => (1 + x ^ 2)⁻¹ from rfl, integral_inv_one_add_sq]
    simp [angle]
  rw [hfint, hgint] at h₁
  rw [hgint, hkint] at h₂
  exact ⟨h₁, h₂⟩

private def alpha (t : ℝ) : ℝ := angle t / t
private def m (t : ℝ) : ℝ := crossReal t / angle t
private def j (t : ℝ) : ℝ := secondMoment t / angle t
private def w (t : ℝ) : ℝ := Real.sqrt (determinant t) / angle t

private theorem alpha_bounds {t : ℝ} (ht : 0 < t) (hhalf : t ≤ 1 / 2) :
    11 / 12 ≤ alpha t ∧ alpha t ≤ 1 ∧
      0 ≤ alpha t - (1 - t ^ 2 / 3) ∧ alpha t - (1 - t ^ 2 / 3) ≤ t ^ 4 / 5 := by
  obtain ⟨hl, hu⟩ := arctan_cubic ht.le
  have hal : 1 - t ^ 2 / 3 ≤ alpha t := by
    apply (le_div_iff₀ ht).2
    nlinarith only [hl]
  have hau : alpha t ≤ 1 - t ^ 2 / 3 + t ^ 4 / 5 := by
    apply (div_le_iff₀ ht).2
    nlinarith only [hu]
  have hsq : t ^ 2 ≤ 1 / 4 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hhalf) (show 0 ≤ t + 1 / 2 by positivity)]
  exact ⟨by linarith only [hsq, hal], (div_le_iff₀ ht).2 (by simpa [angle] using Real.arctan_le_self ht.le),
    by linarith only [hal], by linarith only [hau]⟩

private theorem arctan_lower_fraction {t : ℝ} (ht : 0 ≤ t) :
    t / (1 + t ^ 2) ≤ angle t := by
  rw [angle, ← sub_zero (Real.arctan t), ← Real.arctan_zero, ← integral_inv_one_add_sq]
  have hc : Continuous (fun x : ℝ => (1 + x ^ 2)⁻¹) :=
    Continuous.inv₀ (by fun_prop) fun _ => by positivity
  have hm := intervalIntegral.integral_mono_on (μ := vol) ht
    (continuous_const.intervalIntegrable 0 t) (hc.intervalIntegrable 0 t)
    (f := fun _ => (1 + t ^ 2)⁻¹) fun x hx =>
      inv_anti₀ (by positivity) (by
        exact add_le_add_right (pow_le_pow_left₀ hx.1 hx.2 2) 1)
  simpa [div_eq_mul_inv, mul_comm] using hm

private theorem trig_moments (t : ℝ) :
    Real.sin (angle t) ^ 2 = t ^ 2 / (1 + t ^ 2) ∧
      Real.sin (angle t) * Real.cos (angle t) = t / (1 + t ^ 2) := by
  simp only [angle, Real.sin_arctan, Real.cos_arctan, div_pow, ← mul_div_mul_comm,
    mul_one, ← pow_two, Real.sq_sqrt (by positivity : 0 ≤ 1 + t ^ 2)]
  grind

private theorem cross_bounds {t : ℝ} (ht : 0 < t) :
    0 ≤ m t ∧ m t ≤ t / 2 ∧ t / 2 - m t ≤ t ^ 3 / 2 ∧
      0 ≤ j t ∧ j t ≤ t ^ 2 / 2 := by
  have ha : 0 < angle t := Real.arctan_pos.mpr ht
  have hθl := arctan_lower_fraction ht.le
  have hθu : angle t ≤ t := Real.arctan_le_self ht.le
  have hmθ : 0 ≤ crossReal t := by unfold crossReal; positivity
  have haux : t ^ 2 / (1 + t ^ 2) = t * (t / (1 + t ^ 2)) := by ring
  refine ⟨div_nonneg hmθ ha.le, ?_, ?_, ?_, ?_⟩
  · apply (div_le_iff₀ ha).2
    rw [crossReal, (trig_moments t).1, haux]
    nlinarith only [mul_le_mul_of_nonneg_left hθl ht.le]
  · have hlo : t / (2 * (1 + t ^ 2)) ≤ m t := by
      unfold m crossReal
      rw [(trig_moments t).1, haux]
      apply (le_div_iff₀ ha).2
      field_simp
      exact hθu
    have h : t / 2 - t / (2 * (1 + t ^ 2)) ≤ t ^ 3 / 2 := by
      apply sub_le_iff_le_add.mpr
      field_simp
      nlinarith only [pow_nonneg ht.le 5]
    linarith only [hlo, h]
  · unfold j secondMoment
    rw [(trig_moments t).2]
    exact div_nonneg (by linarith only [hθl]) ha.le
  · unfold j secondMoment
    rw [(trig_moments t).2]
    apply (div_le_iff₀ ha).2
    have aux : angle t - t / (1 + t ^ 2) ≤ t ^ 2 * angle t := by
      have hing : t = t / (1 + t ^ 2) + t ^ 2 * (t / (1 + t ^ 2)) := by
        field_simp
      linarith only [hθu, hing, mul_le_mul_of_nonneg_left hθl (sq_nonneg t)]
    linarith only [aux]


private theorem w_bounds {t : ℝ} (ht : 0 < t) (hhalf : t ≤ 1 / 2) :
    0 ≤ w t ∧ w t ≤ t ∧ |w t - t / Real.sqrt 12| ≤ 2 * t ^ 3 := by
  let a := alpha t
  let z := t ^ 2
  let b := (1 + z)⁻¹
  have hθ : 0 < angle t := Real.arctan_pos.mpr ht
  have hz : 0 ≤ z := sq_nonneg t
  have hz₁ : z ≤ 1 / 4 := by
    dsimp [z]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hhalf) (show 0 ≤ t + 1 / 2 by positivity)]
  obtain ⟨ha, ha₁, he₀, he₁⟩ := alpha_bounds ht hhalf
  change 11 / 12 ≤ a at ha
  change a ≤ 1 at ha₁
  change 0 ≤ a - (1 - z / 3) at he₀
  have he : a - (1 - z / 3) ≤ z ^ 2 / 5 := by simpa only [z, ← pow_mul, Nat.reduceMul] using he₁
  have ha₂ : (11 / 12) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (by norm_num) ha _
  have hab : a ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (by linarith : 0 ≤ a) ha₁ 2
  have hb₀ : 0 ≤ b := by dsimp [b]; positivity
  have hb₁ : b ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [hz])
  have hbase : b = 1 - z + z ^ 2 * b := by
    dsimp [b]
    field_simp [show 1 + z ≠ 0 by positivity]
    ring
  have he₂ : 0 ≤ a ^ 2 - (1 - z / 3) ^ 2 := by
    have hh := mul_nonneg he₀ (show 0 ≤ a + (1 - z / 3) by linarith only [ha, hz₁])
    nlinarith only [hh]
  have he₃ : a ^ 2 - (1 - z / 3) ^ 2 ≤ 2 * (z ^ 2 / 5) := by
    have hsum : 0 ≤ a + (1 - z / 3) := by linarith only [ha, hz₁]
    have hh := mul_le_mul he (show a + (1 - z / 3) ≤ 2 by linarith only [ha₁,hz])
      hsum (show 0 ≤ z ^ 2 / 5 by positivity)
    nlinarith only [hh]
  have hx : |a ^ 2 - b - z / 3| ≤ z ^ 2 := by
    rw [abs_le]
    constructor <;>
      nlinarith only [hbase, he₂, he₃, mul_nonneg (sq_nonneg z) hb₀,
        mul_le_mul_of_nonneg_left hb₁ (sq_nonneg z), sq_nonneg z]
  have haeq : angle t = a * t := by
    dsimp [a, alpha]
    field_simp
  have hw : 0 ≤ w t := div_nonneg (Real.sqrt_nonneg _) hθ.le
  have hwid : (w t) ^ 2 * (4 * a ^ 2) = a ^ 2 - b := by
    rw [w, div_pow, Real.sq_sqrt (determinant_pos ht).le, determinant, (trig_moments t).1, haeq]
    dsimp [b, z]
    field_simp [ht.ne', show a ≠ 0 by linarith only [ha], show 1 + t ^ 2 ≠ 0 by positivity]
  have haerr : 1 - a ^ 2 ≤ 2 * z / 3 := by
    nlinarith only [he₂, sq_nonneg z]
  have hwsq : |(w t) ^ 2 - z / 12| ≤ z ^ 2 / 2 := by
    have hzerr := mul_le_mul_of_nonneg_left haerr (show 0 ≤ z / 3 by positivity)
    have hza := mul_le_mul_of_nonneg_left ha₂ (show 0 ≤ z ^ 2 by positivity)
    have hexpr : ((w t) ^ 2 - z / 12) * (4 * a ^ 2) =
        (a ^ 2 - b - z / 3) + z / 3 * (1 - a ^ 2) := by
      linear_combination hwid
    have hpos : 0 < 4 * a ^ 2 := by positivity
    rw [abs_le]
    constructor
    · apply le_of_mul_le_mul_right _ hpos
      rw [hexpr]
      nlinarith only [(abs_le.mp hx).1, hza, sq_nonneg z,
        mul_nonneg (show 0 ≤ z / 3 by positivity) (sub_nonneg.mpr hab)]
    · apply le_of_mul_le_mul_right _ hpos
      rw [hexpr]
      nlinarith only [(abs_le.mp hx).2, hzerr, hza, sq_nonneg z]
  have hwsq₁ : (w t) ^ 2 ≤ t ^ 2 := by
    nlinarith only [(abs_le.mp hwsq).2, hz, mul_le_mul_of_nonneg_left hz₁ hz]
  have hroot : Real.sqrt 12 ≤ 4 := (Real.sqrt_le_iff).2 (by norm_num)
  have hrootp : 0 < Real.sqrt 12 := by positivity
  have hden : t / 4 ≤ w t + t / Real.sqrt 12 := by
    have hbnd := div_le_div_of_nonneg_left ht.le hrootp hroot
    linarith only [hw, hbnd]
  have htsq : (t / Real.sqrt 12) ^ 2 = z / 12 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
  have hfactor : |w t - t / Real.sqrt 12| * (w t + t / Real.sqrt 12) =
      |(w t) ^ 2 - z / 12| := by
    rw [← htsq, sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg hw (by positivity))]
    exact mul_comm _ _
  refine ⟨hw, (sq_le_sq₀ hw ht.le).mp hwsq₁, ?_⟩
  apply le_of_mul_le_mul_right _ (show 0 < t / 4 by positivity)
  calc
    _ ≤ |w t - t / Real.sqrt 12| * (w t + t / Real.sqrt 12) :=
      mul_le_mul_of_nonneg_left hden (abs_nonneg _)
    _ = _ := hfactor
    _ ≤ _ := hwsq
    _ = 2 * t ^ 3 * (t / 4) := by dsimp [z]; ring


private theorem product_error (a b u v A B e f : ℝ)
    (ha : |a| ≤ A) (hv : |v| ≤ B) (he : |a - u| ≤ e) (hf : |b - v| ≤ f) :
    |a * b - u * v| ≤ A * f + e * B := by
  rw [show a * b - u * v = a * (b - v) + (a - u) * v by ring]
  exact (abs_add_le ..).trans (by
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul ha hf (abs_nonneg _) ((abs_nonneg _).trans ha))
      (mul_le_mul he hv (abs_nonneg _) ((abs_nonneg _).trans he)))

private theorem normalized_sq_error {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s)
    (hδ : r + s ≤ 1 / 2) :
    let δ := r + s
    let h := 1 - r * δ / 6
    let v := alpha r * (1 - 2 * m r * m s + 3 * j r * j s + 2 * w r * w s)
    |v - h ^ 2| ≤ 3 / 2 * δ ^ 4 ∧ |v - h ^ 2| ≤ 6 * r * δ ^ 3 := by
  let δ := r + s
  let h := 1 - r * δ / 6
  let R := r * s * (r ^ 2 + s ^ 2)
  let v := alpha r * (1 - 2 * m r * m s + 3 * j r * j s + 2 * w r * w s)
  have hs := hr.trans_le hrs
  have h₁ : r ≤ 1 / 2 := by linarith only [hδ, hs]
  have h₂ : s ≤ 1 / 2 := by linarith only [hδ, hr]
  obtain ⟨ha, ha₁, hae₀, hae₁⟩ := alpha_bounds hr h₁
  obtain ⟨hmr, hmr₁, hmr₂, hjr, hjr₁⟩ := cross_bounds hr
  obtain ⟨hms, hms₁, hms₂, hjs, hjs₁⟩ := cross_bounds hs
  obtain ⟨hwr, hwr₁, hwr₂⟩ := w_bounds hr h₁
  obtain ⟨hws, hws₁, hws₂⟩ := w_bounds hs h₂
  have hm : |m r * m s - (r / 2) * (s / 2)| ≤ R / 4 := by
    have hp := product_error (m r) (m s) (r / 2) (s / 2) (r / 2) (s / 2)
      (r ^ 3 / 2) (s ^ 3 / 2) (by simpa [abs_of_nonneg hmr] using hmr₁)
      (by rw [abs_of_pos (by positivity : 0 < s / 2)])
      (by rwa [abs_of_nonpos (sub_nonpos.mpr hmr₁), neg_sub])
      (by rwa [abs_of_nonpos (sub_nonpos.mpr hms₁), neg_sub])
    convert hp using 1
    dsimp [R]
    ring
  have h12 : (1 : ℝ) ≤ Real.sqrt 12 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have hbase : (r / Real.sqrt 12) * (s / Real.sqrt 12) = r * s / 12 := by
    rw [← mul_div_mul_comm, ← pow_two, Real.sq_sqrt (by norm_num)]
  have hw : |w r * w s - r * s / 12| ≤ 2 * R := by
    rw [← hbase]
    have hp := product_error (w r) (w s) (r / Real.sqrt 12) (s / Real.sqrt 12) r s
      (2 * r ^ 3) (2 * s ^ 3) (by simpa [abs_of_nonneg hwr] using hwr₁)
      (by rw [abs_of_nonneg (by positivity)]
          exact div_le_self hs.le h12) hwr₂ hws₂
    convert hp using 1
    dsimp [R]
    ring
  have hj₀ : 0 ≤ j r * j s := mul_nonneg hjr hjs
  have hj₁ : j r * j s ≤ r ^ 2 * s ^ 2 / 4 := by
    nlinarith only [mul_le_mul hjr₁ hjs₁ hjs (show 0 ≤ r ^ 2 / 2 by positivity)]
  let e := -2 * (m r * m s - (r / 2) * (s / 2)) +
    3 * (j r * j s) + 2 * (w r * w s - r * s / 12)
  have he : |e| ≤ (9 / 2) * R + (3 / 4) * r ^ 2 * s ^ 2 := by
    dsimp [e]
    rw [abs_le]
    constructor <;>
      linarith only [(abs_le.mp hm).1, (abs_le.mp hm).2,
        (abs_le.mp hw).1, (abs_le.mp hw).2, hj₀, hj₁,
        show 0 ≤ r ^ 2 * s ^ 2 by positivity]
  have hα : |alpha r * e| ≤ (9 / 2) * R + (3 / 4) * r ^ 2 * s ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by linarith only [ha])]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha₁).trans he
  have heq : v - h ^ 2 = (alpha r - (1 - r ^ 2 / 3)) +
      alpha r * e + (1 - alpha r) * (r * s / 3) - r ^ 2 * δ ^ 2 / 36 := by
    dsimp [v, h, δ, e]
    ring
  have hthird : 0 ≤ (1 - alpha r) * (r * s / 3) :=
    mul_nonneg (sub_nonneg.mpr ha₁) (by positivity)
  have hthird' : (1 - alpha r) * (r * s / 3) ≤ r ^ 3 * s / 9 := by
    nlinarith only [mul_le_mul_of_nonneg_right
      (show 1 - alpha r ≤ r ^ 2 / 3 by linarith only [hae₀])
      (show 0 ≤ r * s / 3 by positivity)]
  have hε : |v - h ^ 2| ≤ r ^ 4 / 5 + (9 / 2) * R + (3 / 4) * r ^ 2 * s ^ 2 +
      r ^ 3 * s / 9 + r ^ 2 * δ ^ 2 / 36 := by
    rw [heq, abs_le]
    constructor <;>
      linarith only [hae₀, hae₁, (abs_le.mp hα).1, (abs_le.mp hα).2, hthird, hthird',
        show 0 ≤ r ^ 4 / 5 by positivity, show 0 ≤ r ^ 3 * s / 9 by positivity,
        show 0 ≤ r ^ 2 * δ ^ 2 / 36 by positivity]
  have hd : 0 < δ := add_pos hr hs
  have hrd : r ≤ δ := le_add_of_nonneg_right hs.le
  have hsd : s ≤ δ := le_add_of_nonneg_left hr.le
  have hr₂ := pow_le_pow_left₀ hr.le hrd 2
  have hrsq : r ^ 2 + s ^ 2 ≤ δ ^ 2 := by
    dsimp [δ]
    nlinarith only [mul_nonneg hr.le hs.le]
  have hrsprod : r * s ≤ δ ^ 2 / 4 := by
    dsimp [δ]
    nlinarith only [sq_nonneg (r - s)]
  have hR : R ≤ δ ^ 4 / 4 := by
    dsimp [R]
    nlinarith only [mul_le_mul hrsprod hrsq (by positivity : 0 ≤ r ^ 2 + s ^ 2)
      (by positivity : 0 ≤ δ ^ 2 / 4)]
  have hprod4 : r ^ 2 * s ^ 2 ≤ δ ^ 4 / 16 := by
    nlinarith only [pow_le_pow_left₀ (mul_nonneg hr.le hs.le) hrsprod 2]
  have hr3s : r ^ 3 * s ≤ δ ^ 4 / 4 := by
    nlinarith only [mul_le_mul hr₂ hrsprod (mul_nonneg hr.le hs.le) (sq_nonneg δ)]
  have hrd4 : r ^ 2 * δ ^ 2 ≤ δ ^ 4 := by
    nlinarith only [mul_le_mul_of_nonneg_right hr₂ (sq_nonneg δ)]
  have hr4 := pow_le_pow_left₀ hr.le hrd 4
  have hRm : R ≤ r * δ ^ 3 := by
    dsimp [R]
    have hh := mul_le_mul hsd hrsq (by positivity : 0 ≤ r ^ 2 + s ^ 2) hd.le
    nlinarith only [mul_le_mul_of_nonneg_left hh hr.le]
  have hm₁ : r ^ 2 * s ^ 2 ≤ r * δ ^ 3 := by
    have hh := mul_le_mul hrd (pow_le_pow_left₀ hs.le hsd 2) (sq_nonneg s) hd.le
    nlinarith only [mul_le_mul_of_nonneg_left hh hr.le]
  have hm₂ : r ^ 3 * s ≤ r * δ ^ 3 := by
    have hh := mul_le_mul hr₂ hsd hs.le (sq_nonneg δ)
    nlinarith only [mul_le_mul_of_nonneg_left hh hr.le]
  have hm₃ : r ^ 2 * δ ^ 2 ≤ r * δ ^ 3 := by
    nlinarith only [mul_le_mul_of_nonneg_right hrd (show 0 ≤ r * δ ^ 2 by positivity)]
  have hm₄ : r ^ 4 ≤ r * δ ^ 3 := by
    nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hrd 3) hr.le]
  change |v - h ^ 2| ≤ _ ∧ |v - h ^ 2| ≤ _
  have hδ₄ : 0 ≤ δ ^ 4 := by positivity
  have hrδ₃ : 0 ≤ r * δ ^ 3 := by positivity
  exact ⟨hε.trans (by linarith only [hr4, hR, hprod4, hr3s, hrd4, hδ₄]),
    hε.trans (by linarith only [hm₄, hRm, hm₁, hm₂, hm₃, hrδ₃])⟩


private theorem rationalized_error (a b : ℝ) (hsum : 0 ≤ a + b) :
    |a - b| * (a + b) = |a ^ 2 - b ^ 2| := by
  rw [sq_sub_sq, abs_mul, abs_of_nonneg hsum, mul_comm]

private theorem angle_scale_error {s : ℝ} (hs : 0 < s) (hhalf : s ≤ 1 / 2) :
    0 ≤ Real.sqrt (alpha s) ∧ Real.sqrt (alpha s) ≤ 1 ∧
      |Real.sqrt (alpha s) - (1 - s ^ 2 / 6)| ≤ s ^ 4 / 5 := by
  obtain ⟨ha, ha₁, he₀, he₁⟩ := alpha_bounds hs hhalf
  have hap : 0 ≤ alpha s := by linarith only [ha]
  have hz : s ^ 2 ≤ 1 / 4 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hhalf) (show 0 ≤ s + 1 / 2 by positivity)]
  have hc : 1 / 2 ≤ 1 - s ^ 2 / 6 := by linarith only [hz]
  have hroot : 1 / 2 ≤ Real.sqrt (alpha s) :=
    (Real.le_sqrt (by norm_num) hap).2 (by linarith only [ha])
  have hsum : 1 ≤ Real.sqrt (alpha s) + (1 - s ^ 2 / 6) := by linarith only [hroot, hc]
  refine ⟨Real.sqrt_nonneg _, (Real.sqrt_le_one).2 ha₁, ?_⟩
  calc
    _ ≤ |Real.sqrt (alpha s) - (1 - s ^ 2 / 6)| *
        (Real.sqrt (alpha s) + (1 - s ^ 2 / 6)) :=
      le_mul_of_one_le_right (abs_nonneg _) hsum
    _ = |alpha s - (1 - s ^ 2 / 6) ^ 2| := by
      rw [rationalized_error _ _ (zero_le_one.trans hsum), Real.sq_sqrt hap]
    _ ≤ _ := by
      rw [abs_le]
      constructor <;> linarith only [he₀, he₁, show 0 ≤ s ^ 4 by positivity]

/-- Joint finite-width estimates for the full trace norm of the normalized Cauchy kernel. -/
theorem cauchy_corner_thin_joint (r s : ℝ) (hr : 0 < r) (hrs : r ≤ s)
    (hδ : r + s ≤ 1 / 2) :
    ∃ (hK : MemLp (tailKernel 1 r (Ioo 0 s)) 2 volPair)
      (hT : IsTraceClass (integralKernelOp vol (tailKernel 1 r (Ioo 0 s)) hK)),
      let n := traceNorm (integralKernelOp vol (tailKernel 1 r (Ioo 0 s)) hK) hT
      let δ := r + s
      |n / Real.sqrt (r * Real.arctan s) - (1 - r * δ / 6)| ≤ 2 * δ ^ 4 ∧
      |n / Real.sqrt (r * Real.arctan s) - (1 - r * δ / 6)| ≤ 7 * r * δ ^ 3 ∧
      |n / Real.sqrt (r * s) - (1 - (r ^ 2 + r * s + s ^ 2) / 6)| ≤ 3 * δ ^ 4 := by
  let δ := r + s
  let E := Real.sqrt (r * angle s)
  let P := Real.sqrt (approximationSq r s) / E
  let h := 1 - r * δ / 6
  have hs := hr.trans_le hrs
  have ha : 0 < angle r := Real.arctan_pos.mpr hr
  have hb : 0 < angle s := Real.arctan_pos.mpr hs
  have hE : 0 < E := Real.sqrt_pos.2 (mul_pos hr hb)
  have hd : 0 < δ := add_pos hr hs
  have hrd : r ≤ δ := le_add_of_nonneg_right hs.le
  have hsd : s ≤ δ := le_add_of_nonneg_left hr.le
  have hδ' : δ ≤ 1 / 2 := hδ
  have hh : 23 / 24 ≤ h := by
    have hm := mul_le_mul (hrd.trans hδ') hδ' hd.le (by norm_num)
    dsimp [h]
    linarith only [hm]
  have hh₁ : h ≤ 1 := by dsimp [h]; nlinarith only [mul_nonneg hr.le hd.le]
  have hP : 0 ≤ P := div_nonneg (Real.sqrt_nonneg _) hE.le
  have hPsq : P ^ 2 = alpha r * (1 - 2 * m r * m s + 3 * j r * j s + 2 * w r * w s) := by
    have hF : 0 ≤ approximationSq r s := by
      rw [approximationSq, ← truncation_norm_sq hr hs.le]
      positivity
    dsimp only [P, E]
    rw [div_pow, Real.sq_sqrt hF, Real.sq_sqrt (mul_nonneg hr.le hb.le)]
    unfold approximationSq alpha m j w
    rw [Real.sqrt_mul (determinant_pos hr).le]
    have hne₁ : angle r ≠ 0 := ha.ne'
    have hne₂ : angle s ≠ 0 := hb.ne'
    field_simp [hr.ne', hne₁, hne₂]
  obtain ⟨h₄, h₃⟩ := normalized_sq_error hr hrs hδ
  change |alpha r * _ - h ^ 2| ≤ _ at h₄ h₃
  rw [← hPsq] at h₄ h₃
  have hhP : 23 / 24 ≤ P + h := by linarith only [hh, hP]
  have hPP : |P - h| * (23 / 24) ≤ |P ^ 2 - h ^ 2| := by
    rw [← rationalized_error P h (by linarith only [hhP])]
    exact mul_le_mul_of_nonneg_left hhP (abs_nonneg _)
  obtain ⟨hK, hT, htrace⟩ := cauchy_corner_rational_norm_error hr hrs hδ
  let n := traceNorm (integralKernelOp vol (tailKernel 1 r (Ioo 0 s)) hK) hT
  have hnerr : |n / E - P| ≤ 2 * r ^ 2 * s ^ 2 := by
    change |n / E - Real.sqrt (approximationSq r s) / E| ≤ _
    rw [← sub_div, abs_div, abs_of_pos hE, div_le_iff₀ hE]
    exact htrace
  have hprod : r * s ≤ δ ^ 2 / 4 := by
    dsimp [δ]
    nlinarith only [sq_nonneg (r - s)]
  have htrace₄ : 2 * r ^ 2 * s ^ 2 ≤ δ ^ 4 / 8 := by
    nlinarith only [pow_le_pow_left₀ (mul_nonneg hr.le hs.le) hprod 2]
  have htrace₃ : 2 * r ^ 2 * s ^ 2 ≤ r * δ ^ 3 / 2 := by
    have h := mul_le_mul hprod hsd hs.le (by positivity : 0 ≤ δ ^ 2 / 4)
    nlinarith only [mul_le_mul_of_nonneg_left h hr.le]
  have ht : |n / E - h| ≤ |n / E - P| + |P - h| := by
    convert abs_add_le (n / E - P) (P - h) using 1
    congr 1
    ring
  have hn₄ : |n / E - h| ≤ 2 * δ ^ 4 := by
    linarith only [ht, hnerr, hPP, h₄, htrace₄, show 0 ≤ δ ^ 4 by positivity]
  have hn₃ : |n / E - h| ≤ 7 * r * δ ^ 3 := by
    linarith only [ht, hnerr, hPP, h₃, htrace₃, show 0 ≤ r * δ ^ 3 by positivity]
  refine ⟨hK, hT, hn₄, hn₃, ?_⟩
  have hrel : n / Real.sqrt (r * s) = (n / E) * Real.sqrt (alpha s) := by
    have hscale : E = Real.sqrt (r * s) * Real.sqrt (alpha s) := by
      rw [← Real.sqrt_mul (mul_nonneg hr.le hs.le)]
      unfold alpha E
      field_simp [hs.ne']
    have hp : 0 < Real.sqrt (r * s) := Real.sqrt_pos.2 (mul_pos hr hs)
    have he : Real.sqrt (alpha s) = E / Real.sqrt (r * s) :=
      (eq_div_iff hp.ne').2 (by rw [mul_comm, ← hscale])
    rw [he]
    field_simp [hE.ne', hp.ne']
  rw [hrel]
  let b := 1 - s ^ 2 / 6
  have ⟨ha₀, ha₁, hae⟩ := angle_scale_error hs (hsd.trans hδ')
  have hmul : |Real.sqrt (alpha s) * (n / E) - b * h| ≤ 2 * δ ^ 4 + s ^ 4 / 5 := by
    have hhh : |h| ≤ 1 := by rwa [abs_of_nonneg (by linarith only [hh])]
    simpa [one_mul, mul_one] using
      product_error (Real.sqrt (alpha s)) (n / E) b h 1 1 (s ^ 4 / 5) (2 * δ ^ 4)
        (by rwa [abs_of_nonneg ha₀]) hhh hae hn₄
  have hm : b * h - (1 - (r ^ 2 + r * s + s ^ 2) / 6) = r * δ * s ^ 2 / 36 := by
    dsimp [b, h, δ]
    ring
  have htri := abs_add_le (Real.sqrt (alpha s) * (n / E) - b * h)
    (b * h - (1 - (r ^ 2 + r * s + s ^ 2) / 6))
  rw [hm, abs_of_nonneg (show 0 ≤ r * δ * s ^ 2 / 36 by positivity)] at htri
  have htri' : |(n / E) * Real.sqrt (alpha s) - (1 - (r ^ 2 + r * s + s ^ 2) / 6)| ≤
      |Real.sqrt (alpha s) * (n / E) - b * h| + r * δ * s ^ 2 / 36 := by
    calc
      _ = |Real.sqrt (alpha s) * (n / E) - b * h + r * δ * s ^ 2 / 36| := by
        rw [← hm]
        congr 1
        ring
      _ ≤ _ := htri
  have hs₄ := pow_le_pow_left₀ hs.le hsd 4
  have hcross : r * δ * s ^ 2 ≤ δ ^ 4 := by
    have hc := mul_le_mul hrd (pow_le_pow_left₀ hs.le hsd 2) (sq_nonneg s) hd.le
    nlinarith only [mul_le_mul_of_nonneg_right hc hd.le]
  exact htri'.trans (by linarith only [hmul, hs₄, hcross, show 0 ≤ δ ^ 4 by positivity])

/-- Uniform deficit for positive shorter widths, including a full half-line on the other side. -/
theorem cauchy_corner_thin_uniform_deficit (r : ℝ) (J : Set ℝ) (θ ℓ : ℝ)
    (hr : 0 < r) (hr₀ : r ≤ 1 / 19200)
    (hJ : (∃ s : ℝ, r ≤ s ∧ J = Ioo 0 s ∧ θ = Real.arctan s ∧ ℓ = min s 1) ∨
      (J = Ioi 0 ∧ θ = Real.pi / 2 ∧ ℓ = 1)) :
    ∃ (hK : MemLp (tailKernel 1 r J) 2 volPair)
      (hT : IsTraceClass (integralKernelOp vol (tailKernel 1 r J) hK)),
      1 - traceNorm (integralKernelOp vol (tailKernel 1 r J) hK) hT /
        Real.sqrt (r * θ) ∈ Icc (r * ℓ / 240) (r * ℓ / 2) := by
  rcases hJ with ⟨s, hrs, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · by_cases hb : s ≤ 1 / 20
    · have hs := hr.trans_le hrs
      have hd : r + s ≤ 1 / 10 := by linarith only [hrs, hb]
      obtain ⟨hK, hT, _, hmix, _⟩ := cauchy_corner_thin_joint r s hr hrs (by linarith only [hd])
      rw [abs_le] at hmix
      have hsq : (r + s) ^ 2 ≤ 1 / 100 := by
        nlinarith only [pow_le_pow_left₀ (add_nonneg hr.le hs.le) hd 2]
      have hsmall : 7 * r * (r + s) ^ 3 ≤ r * (r + s) / 12 := by
        nlinarith only [mul_le_mul_of_nonneg_left hsq (show 0 ≤ r * (r + s) by positivity),
          show 0 ≤ r * (r + s) by positivity]
      have hlo := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (a := s) hr.le) hr.le
      have hhi := mul_le_mul_of_nonneg_left (add_le_add_right hrs s) hr.le
      rw [min_eq_left (show s ≤ 1 by linarith only [hb])]
      exact ⟨hK, hT, by linarith only [hmix.2, hsmall, hlo, mul_nonneg hr.le hs.le],
        by linarith only [hmix.1, hsmall, hhi]⟩
    · apply CauchyCornerThinSign.cauchy_corner_thin_deficit r _ _ _ hr _ (Or.inl ⟨s, hrs, rfl, rfl, rfl⟩)
      have hs : 1 / 20 ≤ min s 1 := le_min (le_of_not_ge hb) (by norm_num)
      linarith only [hr₀, hs]
  · exact CauchyCornerThinSign.cauchy_corner_thin_deficit r _ _ _ hr
      (by linarith only [hr₀]) (Or.inr ⟨rfl, rfl, rfl⟩)

end D5.S3.Analytic.Fourier.CauchyCornerThinJoint
