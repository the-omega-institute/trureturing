/- GID: D5/S3/Analytic/Fourier/CauchyEndpointTrace
   generality: G
   mirror-B: D5/B/S3/Analytic/Fourier/CauchyEndpointTrace
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Weighted factors and the trace of the signed Cauchy window kernel. -/

import D5.S3.Analytic.Fourier.CauchyEndpointDiagonal
import D5.S3.Quantum.Analysis.NullConeGravity.IntegralKernel.Composition
import D5.S3.Quantum.Analysis.TraceClass.GeneralProduct
import D5.S3.Quantum.Analysis.TraceClass.Pairing
import D5.S3.Observer.HilbertGeometry.HilbertPathFundamentalTheorem
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space

set_option autoImplicit false

noncomputable section
open MeasureTheory MeasureTheory.Measure Set Filter Real
open NullConeGravity HilbertSchmidt
open D5.S3.Analytic.Fourier.CauchyCompoundMoment (continuedCauchy)
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace D5.S3.Analytic.Fourier.CauchyEndpointTrace

/-- A zero-extended weighted Cauchy factor on the positive half-line and window. -/
def factor (m a e : ℝ) (p : ℝ × ℝ) : ℂ :=
  (Ioi (0 : ℝ) ×ˢ Ioo 0 m).indicator
    (fun p : ℝ × ℝ => ((p.1 ^ e / (p.1 + (a + p.2)) : ℝ) : ℂ)) p

private theorem measurable_factor (m a e : ℝ) : Measurable (factor m a e) := by
  unfold factor
  exact (by fun_prop : Measurable (fun p : ℝ × ℝ =>
    ((p.1 ^ e / (p.1 + (a + p.2)) : ℝ) : ℂ))).indicator
    (measurableSet_Ioi.prod measurableSet_Ioo)

private theorem factor_norm_sq {m a e w u : ℝ} (hw : 0 < w) (hu : u ∈ Ioo 0 m)
    (ha : 0 ≤ a) :
    ‖factor m a e (w,u)‖ ^ 2 = w ^ (2 * e) / (w + (a + u)) ^ 2 := by
  have hwu : 0 < w + (a + u) := by linarith [hu.1]
  rw [factor, indicator_of_mem (show (w,u) ∈ Ioi (0 : ℝ) ×ˢ Ioo 0 m from ⟨hw, hu⟩)]
  change ‖((w ^ e / (w + (a + u)) : ℝ) : ℂ)‖ ^ 2 = _
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.rpow_nonneg hw.le _) hwu.le),
    div_pow, ← Real.rpow_mul_natCast hw.le]
  norm_num [mul_comm e]

private theorem pow_tail_mass {w : ℝ} (hw : 0 < w) :
    (∫ u in Ioi (0 : ℝ), (u + w) ^ (-2 : ℝ)) = w⁻¹ := by
  rw [show (∫ u in Ioi (0 : ℝ), (u + w) ^ (-2 : ℝ)) =
      ∫ v in Ioi w, v ^ (-2 : ℝ) by
    have h := (measurePreserving_add_right volume w).setIntegral_preimage_emb
      (MeasurableEquiv.addRight w).measurableEmbedding (fun v : ℝ => v ^ (-2 : ℝ)) (Ioi w)
    simpa [show (fun u : ℝ => u + w) ⁻¹' Ioi w = Ioi 0 by ext u; simp] using h]
  rw [integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hw]
  norm_num [Real.rpow_neg_one]

private theorem row_integrable {m a e w : ℝ} (ha : 0 ≤ a) :
    Integrable (fun u => ‖factor m a e (w,u)‖ ^ 2) := by
  by_cases hw : 0 < w
  · have hi := integrableOn_add_rpow_Ioi_of_lt (by norm_num : (-2 : ℝ) < -1)
      (show -(w + a) < 0 by linarith)
    have hwin : IntegrableOn (fun u : ℝ => w ^ (2 * e) * (u + (w + a)) ^ (-2 : ℝ))
        (Ioo 0 m) := by
      have hs : IntegrableOn (fun u : ℝ => w ^ (2 * e) * (u + (w + a)) ^ (-2 : ℝ))
          (Ioi 0) := hi.const_mul (w ^ (2 * e))
      exact hs.mono_set Ioo_subset_Ioi_self
    rw [← integrable_indicator_iff measurableSet_Ioo] at hwin
    refine hwin.congr (Eventually.of_forall fun u => ?_)
    by_cases hu : u ∈ Ioo 0 m
    · change (Ioo 0 m).indicator _ u = ‖factor m a e (w,u)‖ ^ 2
      rw [indicator_of_mem hu, factor_norm_sq hw hu ha,
        show u + (w + a) = w + (a + u) by ring, Real.rpow_neg (by linarith [hu.1]),
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_eq_mul_inv]
    · simp [factor, hu]
  · exact (integrable_zero _ _ _).congr (Eventually.of_forall fun u => by simp [factor, hw])

private theorem row_bound {m a e w : ℝ} (ha : 0 ≤ a)
    (hw : 0 < w) (hm : 0 < m) :
    (∫ u, ‖factor m a e (w,u)‖ ^ 2) ≤
      min (w ^ (2 * e) * w⁻¹) (m * (w ^ (2 * e) / (w + a) ^ 2)) := by
  have hr := row_integrable (m := m) (e := e) (w := w) ha
  have heq : (∫ u, ‖factor m a e (w,u)‖ ^ 2) =
      ∫ u in Ioo 0 m, ‖factor m a e (w,u)‖ ^ 2 := by
    rw [← integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    exact Eventually.of_forall fun u => by by_cases hu : u ∈ Ioo 0 m <;> simp [factor, hu]
  have hle (u : ℝ) (hu : u ∈ Ioo 0 m) :
      w ^ (2 * e) / (w + (a + u)) ^ 2 ≤ w ^ (2 * e) / (w + a) ^ 2 :=
    div_le_div_of_nonneg_left (Real.rpow_nonneg hw.le _) (by positivity)
      (by nlinarith [hu.1, mul_nonneg (show 0 ≤ w + a by positivity) hu.1.le])
  have hsing (u : ℝ) (hu : u ∈ Ioo 0 m) :
      w ^ (2 * e) / (w + (a + u)) ^ 2 ≤ w ^ (2 * e) * (u + w) ^ (-2 : ℝ) := by
    rw [Real.rpow_neg (by linarith [hu.1]), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, ← div_eq_mul_inv]
    apply div_le_div_of_nonneg_left (Real.rpow_nonneg hw.le _) (pow_pos (add_pos hu.1 hw) 2)
    have hu0 := hu.1
    nlinarith [mul_nonneg (show 0 ≤ u + w by positivity) ha]
  rw [heq, le_min_iff]
  constructor
  · have ht : IntegrableOn (fun u : ℝ => w ^ (2 * e) * (u + w) ^ (-2 : ℝ)) (Ioi 0) :=
      (integrableOn_add_rpow_Ioi_of_lt (by norm_num : (-2 : ℝ) < -1)
      (show -w < 0 by linarith)).const_mul (w ^ (2 * e))
    calc
      _ ≤ ∫ u in Ioo 0 m, w ^ (2 * e) * (u + w) ^ (-2 : ℝ) :=
        setIntegral_mono_on hr.integrableOn (ht.mono_set Ioo_subset_Ioi_self)
          measurableSet_Ioo fun u hu => (factor_norm_sq hw hu ha).le.trans (hsing u hu)
      _ ≤ ∫ u in Ioi (0 : ℝ), w ^ (2 * e) * (u + w) ^ (-2 : ℝ) :=
        setIntegral_mono_set ht (by
          filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with u hu
          exact mul_nonneg (Real.rpow_nonneg hw.le _)
            (Real.rpow_nonneg (add_nonneg (mem_Ioi.mp hu).le hw.le) _))
          (Eventually.of_forall fun _ h => h.1)
      _ = _ := by rw [integral_const_mul, pow_tail_mass hw]
  · calc
      _ ≤ ∫ _ in Ioo 0 m, w ^ (2 * e) / (w + a) ^ 2 :=
        setIntegral_mono_on hr.integrableOn (integrableOn_const (by simp [Real.volume_Ioo]))
          measurableSet_Ioo fun u hu => (factor_norm_sq hw hu ha).le.trans (hle u hu)
      _ = _ := by simp [hm.le, mul_comm]

private theorem factor_memLp {m a e : ℝ} (hm : 0 < m) (ha : 0 ≤ a)
    (he : e = 1 / 4 ∨ (e = -(1 / 4) ∧ 0 < a)) :
    MemLp (factor m a e) 2 ((volume : Measure ℝ).prod volume) := by
  have hmeas := (measurable_factor m a e).aestronglyMeasurable
    (μ := (volume : Measure ℝ).prod volume)
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have hsq : AEStronglyMeasurable (fun p => ‖factor m a e p‖ ^ 2)
      ((volume : Measure ℝ).prod volume) := hmeas.norm.pow 2
  refine (integrable_prod_iff hsq).2 ⟨Eventually.of_forall (fun w => row_integrable (w := w) ha), ?_⟩
  simp only [Real.norm_eq_abs, abs_pow, abs_norm]
  let mass : ℝ → ℝ := fun w => ∫ u, ‖factor m a e (w,u)‖ ^ 2
  change Integrable mass
  have hmmeas : AEStronglyMeasurable mass volume := hsq.integral_prod_right'
  have hpos (w : ℝ) : 0 ≤ mass w := integral_nonneg (fun _ => sq_nonneg _)
  have htail : IntegrableOn mass (Ioi 1) := by
    apply ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 / 2 : ℝ) < -1) zero_lt_one).const_mul m).mono'
      hmmeas.restrict
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    have hw0 : 0 < w := zero_lt_one.trans hw
    rw [Real.norm_eq_abs, abs_of_nonneg (hpos w)]
    apply ((row_bound ha hw0 hm).trans (min_le_right _ _)).trans
    apply mul_le_mul_of_nonneg_left _ hm.le
    calc
      _ ≤ w ^ (2 * e) / w ^ 2 :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg hw0.le _) (by positivity)
          (pow_le_pow_left₀ hw0.le (by linarith) _)
      _ = w ^ (2 * e - 2) := by
        rw [Real.rpow_sub hw0, Real.rpow_two]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hw.le (by rcases he with h | ⟨h, _⟩ <;> rw [h] <;> norm_num)
  have hnear : IntegrableOn mass (Ioc 0 1) := by
    rw [← integrableOn_congr_set_ae Ioo_ae_eq_Ioc]
    have hi := (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).2
      (by norm_num : -1 < (-1 / 2 : ℝ))
    rcases he with h | ⟨h, ha'⟩
    · apply hi.mono' hmmeas.restrict
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
      rw [Real.norm_eq_abs, abs_of_nonneg (hpos w)]
      apply ((row_bound ha hw.1 hm).trans (min_le_left _ _)).trans
      rw [← Real.rpow_neg_one, ← Real.rpow_add hw.1, h]
      norm_num
    · apply (hi.const_mul (m / a ^ 2)).mono' hmmeas.restrict
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
      rw [Real.norm_eq_abs, abs_of_nonneg (hpos w)]
      apply ((row_bound ha hw.1 hm).trans (min_le_right _ _)).trans
      have hden : a ^ 2 ≤ (w + a) ^ 2 :=
        pow_le_pow_left₀ ha (by linarith [hw.1]) _
      have hnum : w ^ (2 * e) = w ^ (-1 / 2 : ℝ) := by rw [h]; norm_num
      rw [hnum]
      calc
        _ ≤ m * (w ^ (-1 / 2 : ℝ) / a ^ 2) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left (Real.rpow_nonneg hw.1.le _) (by positivity) hden) hm.le
        _ = _ := by ring
  have hhalf : IntegrableOn mass (Ioi 0) :=
    Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1) ▸ hnear.union htail
  rw [← integrable_indicator_iff measurableSet_Ioi] at hhalf
  refine hhalf.congr (Eventually.of_forall fun w => ?_)
  by_cases hw : 0 < w
  · exact indicator_of_mem hw _
  · simp [mass, factor, hw]


local notation "μ" => (volume : Measure ℝ)

private theorem section_inner {f g : ℝ → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp f, hg.toLp g⟫_ℂ = ∫ w, conj (f w) * g w := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with w hw hw'
  rw [RCLike.inner_apply', hw, hw']

private theorem lp_sq (f : Lp ℂ 2 μ) : ‖f‖ ^ 2 = ∫ w, ‖f w‖ ^ 2 := by
  rw [← Lp.toLp_coeFn f (Lp.memLp f), Lp.norm_toLp,
    (Lp.memLp f).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  simp only [Lp.toLp_coeFn, ENNReal.toReal_ofNat, Real.rpow_two]
  rw [ENNReal.toReal_ofReal (by positivity),
    show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]

private theorem memLp_swap {K : ℝ × ℝ → ℂ} (hK : MemLp K 2 ((μ).prod μ)) :
    MemLp (K ∘ Prod.swap) 2 ((μ).prod μ) :=
  hK.comp_measurePreserving ((show MeasurePreserving Prod.swap ((μ).prod μ) ((μ).prod μ) from measurePreserving_swap))

private theorem column_data {K : ℝ × ℝ → ℂ} (hK : MemLp K 2 ((μ).prod μ)) :
    (∀ᵐ u ∂μ, MemLp (fun w => K (w,u)) 2 μ) ∧
      Integrable (fun u => ∫ w, ‖K (w,u)‖ ^ 2) μ := by
  have hsq := (memLp_two_iff_integrable_sq_norm hK.aestronglyMeasurable).1 hK
  refine ⟨?_, ?_⟩
  · filter_upwards [hK.aestronglyMeasurable.prodMk_right, hsq.prod_left_ae] with u hu hi
    exact (memLp_two_iff_integrable_sq_norm hu).2 hi
  · simpa only [Real.norm_eq_abs, abs_pow, abs_norm] using
      ((integrable_prod_iff' hsq.aestronglyMeasurable).1 hsq).2

private theorem mixed_kernel_memLp {F G : ℝ × ℝ → ℂ}
    (hF : Measurable F) (hG : Measurable G) (hFL : MemLp F 2 ((μ).prod μ))
    (hGL : MemLp G 2 ((μ).prod μ)) :
    MemLp (fun p : ℝ × ℝ => ∫ w, conj (F (w,p.1)) * G (w,p.2)) 2 ((μ).prod μ) := by
  let K := fun p : ℝ × ℝ => ∫ w, conj (F (w,p.1)) * G (w,p.2)
  have hmeas : Measurable K := by
    have h : Measurable (fun q : (ℝ × ℝ) × ℝ =>
        conj (F (q.2, q.1.1)) * G (q.2, q.1.2)) := by fun_prop
    exact (h.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  change MemLp K 2 ((μ).prod μ)
  rw [memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable]
  obtain ⟨hFc, hFm⟩ := column_data hFL
  obtain ⟨hGc, hGm⟩ := column_data hGL
  apply (hFm.mul_prod hGm).mono' (hmeas.aestronglyMeasurable.norm.pow 2)
  filter_upwards [quasiMeasurePreserving_fst.ae hFc, quasiMeasurePreserving_snd.ae hGc] with p hp hq
  change ‖‖K p‖ ^ 2‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  rw [show K p = ⟪hp.toLp _, hq.toLp _⟫_ℂ from (section_inner hp hq).symm]
  have hn := norm_inner_le_norm (𝕜 := ℂ) (hp.toLp _) (hq.toLp _)
  have he := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hn
  rw [mul_pow, lp_sq, lp_sq] at he
  have hs (f : ℝ → ℂ) (hf : MemLp f 2 μ) :
      (∫ w, ‖hf.toLp f w‖ ^ 2) = ∫ w, ‖f w‖ ^ 2 :=
    integral_congr_ae (by filter_upwards [hf.coeFn_toLp] with w hw; rw [hw])
  simpa only [hs _ hp, hs _ hq] using he

private theorem mixed_gram_trace {F G : ℝ × ℝ → ℂ}
    (hF : MemLp F 2 ((μ).prod μ)) (hG : MemLp G 2 ((μ).prod μ)) :
    let A := integralKernelOp μ F hF
    let B := integralKernelOp μ G hG
    ∀ hT : IsTraceClass (star A * B),
      trace (star A * B) hT = ∫ p, conj (F p) * G p ∂((μ).prod μ) := by
  classical
  let A := integralKernelOp μ F hF
  let B := integralKernelOp μ G hG
  dsimp only
  intro hT
  obtain ⟨s, b, hb⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 μ)
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  have : Countable s :=
    (D5.S3.Observer.HilbertGeometry.HilbertPathFundamentalTheorem.CountableBasisPort.countable_of_orthonormal
      (hb ▸ b.orthonormal)).to_subtype
  let f (i : s) (w : ℝ) := conj (A (b i) w) * B (b i) w
  have hfi (i : s) : Integrable (f i) μ :=
    (Lp.memLp (A (b i))).star.integrable_mul (Lp.memLp (B (b i)))
  have hbound (i : s) :
      (∫ w, ‖f i w‖) ≤ ‖A (b i)‖ ^ 2 + ‖B (b i)‖ ^ 2 := by
    have hA := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (A (b i)))).1
      (Lp.memLp (A (b i)))
    have hB := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (B (b i)))).1
      (Lp.memLp (B (b i)))
    calc
      _ ≤ ∫ w, ‖A (b i) w‖ ^ 2 + ‖B (b i) w‖ ^ 2 := by
        apply integral_mono (hfi i).norm (hA.add hB)
        intro w
        change ‖f i w‖ ≤ ‖A (b i) w‖ ^ 2 + ‖B (b i) w‖ ^ 2
        simp only [f, norm_mul, Complex.norm_conj]
        nlinarith [sq_nonneg (‖A (b i) w‖ - ‖B (b i) w‖),
          mul_nonneg (norm_nonneg (A (b i) w)) (norm_nonneg (B (b i) w))]
      _ = _ := by rw [integral_add hA hB, lp_sq, lp_sq]
  have hs := (summable_norm_sq_apply_of_hilbertBasis s b
    (integralKernelOp_hilbertSchmidt μ F hF)).add (summable_norm_sq_apply_of_hilbertBasis s b
      (integralKernelOp_hilbertSchmidt μ G hG))
  have hs' : Summable (fun i => ∫ w, ‖f i w‖) :=
    Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) hbound hs
  have hparseval : (fun w => ∑' i, f i w) =ᵐ[μ]
      fun w => ∫ u, conj (F (w,u)) * G (w,u) := by
    have hrow {K : ℝ × ℝ → ℂ} (hK : MemLp K 2 ((μ).prod μ)) :
        ∀ᵐ w ∂μ, MemLp (fun u => K (w,u)) 2 μ :=
      (column_data (memLp_swap hK)).1
    have hAe : ∀ᵐ w ∂μ, ∀ i, (A (b i) : ℝ → ℂ) w =
        ∫ u, F (w,u) * b i u :=
      ae_all_iff.2 fun i => integralKernelOp_ae μ F hF (b i)
    have hBe : ∀ᵐ w ∂μ, ∀ i, (B (b i) : ℝ → ℂ) w =
        ∫ u, G (w,u) * b i u :=
      ae_all_iff.2 fun i => integralKernelOp_ae μ G hG (b i)
    filter_upwards [hAe, hBe, hrow hF, hrow hG] with w hAw hBw hFw hGw
    let x := hFw.star.toLp (star (fun u => F (w,u)))
    let y := hGw.star.toLp (star (fun u => G (w,u)))
    have hx (i : s) : A (b i) w = ⟪x, b i⟫_ℂ := by
      rw [hAw, ← Lp.toLp_coeFn (b i) (Lp.memLp (b i)), section_inner]
      simp
    have hy (i : s) : B (b i) w = ⟪y, b i⟫_ℂ := by
      rw [hBw, ← Lp.toLp_coeFn (b i) (Lp.memLp (b i)), section_inner]
      simp
    calc
      _ = ∑' i, ⟪y, b i⟫_ℂ * ⟪b i, x⟫_ℂ := by
        simp only [f, hx, hy, inner_conj_symm]
        exact tsum_congr fun _ => mul_comm _ _
      _ = ⟪y, x⟫_ℂ := b.tsum_inner_mul_inner y x
      _ = _ := by
        change ⟪hGw.star.toLp _, hFw.star.toLp _⟫_ℂ = _
        rw [section_inner]
        simp [mul_comm]
  change trace (star A * B) hT = _
  rw [trace_eq_of_hilbertBasis hT b]
  change (∑' i, ⟪b i, (star A * B) (b i)⟫_ℂ) = _
  have hdiag (i : s) : ⟪b i, (star A * B) (b i)⟫_ℂ = ∫ w, f i w := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, L2.inner_def]
    simp [f, mul_comm]
  simp_rw [hdiag]
  rw [(hasSum_integral_of_summable_integral_norm hfi hs').tsum_eq,
    integral_congr_ae hparseval]
  exact (integral_prod (fun p => conj (F p) * G p) (hF.star.integrable_mul hG)).symm

/-- The signed continued Cauchy kernel, extended by zero off the open window square. -/
def windowKernel (N m b : ℝ) (p : ℝ × ℝ) : ℂ :=
  (Ioo 0 m ×ˢ Ioo 0 m).indicator (fun p : ℝ × ℝ =>
    (continuedCauchy N b p.1 p.2 : ℂ)) p

/-- The small offset takes the positive exponent and the large offset takes its negative. -/
def leftExponent (b : ℝ) : ℝ := if 0 ≤ b then 1 / 4 else -(1 / 4)

private theorem windowKernel_exact (N m b e : ℝ) (p : ℝ × ℝ) :
    windowKernel N m b p =
      ∫ w, conj (factor m (N - b) e (w,p.1)) * factor m (N + b) (-e) (w,p.2) := by
  by_cases hu : p.1 ∈ Ioo 0 m <;> by_cases hx : p.2 ∈ Ioo 0 m
  · rw [windowKernel, indicator_of_mem (show p ∈ Ioo 0 m ×ˢ Ioo 0 m from ⟨hu, hx⟩),
      continuedCauchy, ← integral_complex_ofReal,
      ← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    refine Eventually.of_forall fun w => ?_
    by_cases hw : 0 < w
    · rw [indicator_of_mem (mem_Ioi.mpr hw)]
      simp only [factor, indicator_of_mem
        (show (w,p.1) ∈ Ioi (0 : ℝ) ×ˢ Ioo 0 m from ⟨hw,hu⟩),
        indicator_of_mem (show (w,p.2) ∈ Ioi (0 : ℝ) ×ˢ Ioo 0 m from ⟨hw,hx⟩),
        Complex.conj_ofReal, ← Complex.ofReal_mul]
      congr 1
      rw [div_mul_div_comm, ← Real.rpow_add hw, add_neg_cancel, Real.rpow_zero, one_div]
    · simp [factor, hw]
  all_goals simp [windowKernel, factor, hu, hx]

/-- The signed Cauchy window kernel has two square-integrable weighted factors and
their integral represents the kernel pointwise, including on the diagonal. -/
theorem window_kernel_factorization {N m b : ℝ} (hN : 0 < N) (hm : 0 < m)
    (hb : b ∈ Icc (-N) N) :
    MemLp (factor m (N - b) (leftExponent b)) 2
        ((volume : Measure ℝ).prod volume) ∧
    MemLp (factor m (N + b) (-leftExponent b)) 2
        ((volume : Measure ℝ).prod volume) ∧
    ∀ p : ℝ × ℝ, windowKernel N m b p =
      ∫ w, conj (factor m (N - b) (leftExponent b) (w,p.1)) *
        factor m (N + b) (-leftExponent b) (w,p.2) := by
  let e := leftExponent b
  let F := factor m (N - b) e
  let G := factor m (N + b) (-e)
  have hA : MemLp F 2 ((μ).prod μ) := by
    apply factor_memLp hm (sub_nonneg.mpr hb.2)
    by_cases h : 0 ≤ b
    · exact Or.inl (ite_eq_left h)
    · exact Or.inr ⟨ite_eq_right h, by linarith⟩
  have hB : MemLp G 2 ((μ).prod μ) := by
    apply factor_memLp hm (by linarith [hb.1])
    by_cases h : 0 ≤ b
    · exact Or.inr ⟨by simp [e, leftExponent, h], by linarith⟩
    · exact Or.inl (by simp [e, leftExponent, h])
  have heq (p : ℝ × ℝ) : windowKernel N m b p = ∫ w, conj (F (w,p.1)) * G (w,p.2) :=
    windowKernel_exact N m b e p
  exact ⟨hA, hB, heq⟩

/-- For every closed signed shift, the literal zero-extended kernel gives a trace-class
mixed Hilbert–Schmidt Gram operator on complex Lebesgue L². Its trace is the integral of
the literal scalar diagonal over the open window. -/
theorem window_operator_trace {N m b : ℝ} (hN : 0 < N) (hm : 0 < m)
    (hb : b ∈ Icc (-N) N) :
    ∃ (hA : MemLp (factor m (N - b) (leftExponent b)) 2 ((μ).prod μ))
      (hB : MemLp (factor m (N + b) (-leftExponent b)) 2 ((μ).prod μ))
      (hK : MemLp (windowKernel N m b) 2 ((μ).prod μ)),
      integralKernelOp μ (windowKernel N m b) hK =
        star (integralKernelOp μ _ hA) * integralKernelOp μ _ hB ∧
      ∃ hT : IsTraceClass (integralKernelOp μ (windowKernel N m b) hK),
        trace _ hT = ((∫ u in Ioo 0 m, continuedCauchy N b u u) : ℂ) := by
  let e := leftExponent b
  let F := factor m (N - b) e
  let G := factor m (N + b) (-e)
  obtain ⟨hA, hB, heq⟩ := window_kernel_factorization hN hm hb
  have hK : MemLp (windowKernel N m b) 2 ((μ).prod μ) :=
    MemLp.ae_eq (Eventually.of_forall fun p => (heq p).symm)
      (mixed_kernel_memLp (measurable_factor ..) (measurable_factor ..) hA hB)
  have hOp : integralKernelOp μ (windowKernel N m b) hK =
      star (integralKernelOp μ F hA) * integralKernelOp μ G hB := by
    rw [ContinuousLinearMap.star_eq_adjoint, integralKernelOp_adjoint]
    exact integralKernelOp_comp μ _ _ G hK _ hB (Eventually.of_forall heq)
  have hGram := isTraceClass_mul_of_isHilbertSchmidt
    (isHilbertSchmidt_star (integralKernelOp_hilbertSchmidt μ F hA))
    (integralKernelOp_hilbertSchmidt μ G hB)
  refine ⟨hA, hB, hK, hOp, hOp.symm ▸ hGram, ?_⟩
  rw [(TraceClass.trace_transport hOp.symm hGram).symm,
    mixed_gram_trace hA hB hGram, integral_prod_symm (fun p => conj (F p) * G p) (hA.star.integrable_mul hB),
    ← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  exact Eventually.of_forall fun u => by
    change (∫ w, conj (F (w,u)) * G (w,u)) = _
    rw [← heq (u,u)]
    by_cases hu : u ∈ Ioo 0 m <;> simp [windowKernel, hu]

end D5.S3.Analytic.Fourier.CauchyEndpointTrace
