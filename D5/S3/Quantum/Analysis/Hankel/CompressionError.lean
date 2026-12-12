/- GID: D5/S3/Quantum/Analysis/Hankel/CompressionError
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Trace-norm approximation of the half-line Hankel operator by front compressions. -/

import D5.S3.Quantum.Analysis.Hankel.TailCompression
import D5.S3.Quantum.Analysis.Hankel.TraceClassSeries
import D5.S3.Quantum.Analysis.TraceClass.FiniteCompression
import D5.S3.Quantum.Analysis.TraceClass.LogRegularization

/-! Trace-norm approximation of the half-line Hankel operator by front compressions. -/

section

open MeasureTheory Real Set ContinuousLinearMap
open scoped ENNReal

namespace D5.S3.Quantum.Analysis.Hankel
noncomputable section

private theorem tailTranslate_restrict_ae (r : ℝ) (hr : 0 ≤ r) (u : H) :
    (tailTranslate r (tailRestrict r hr u) : ℝ → ℂ) =ᵐ[μ] fun x => u (x + r) := by
  have hshift : MeasurePreserving (fun x : ℝ => x + r) μ (tailMeasure r) := by
    simpa using translate_preserving 0 r
  exact (Lp.coeFn_compMeasurePreserving (tailRestrict r hr u) hshift).trans
    (hshift.quasiMeasurePreserving.ae (tailRestrict_ae r hr u))

private theorem tailTranslate_restrict_expVector (r : ℝ) (hr : 0 ≤ r) {a : ℝ} (ha : 0 < a) :
    tailTranslate r (tailRestrict r hr (expVector ha)) =
      (exp (-a * r) : ℂ) • expVector ha := by
  have hshift : MeasurePreserving (fun x : ℝ => x + r) μ (tailMeasure r) := by
    simpa using translate_preserving 0 r
  have hexp := (expProfile_mem ha).coeFn_toLp
  have htail : ∀ᵐ x ∂tailMeasure r, expVector ha x = expProfile a x := by
    rw [show tailMeasure r = μ.restrict (Ioi r) from
      (Measure.restrict_restrict_of_subset (μ := volume) (Ioi_subset_Ioi hr)).symm]
    exact ae_restrict_of_ae hexp
  apply Lp.ext
  filter_upwards [tailTranslate_restrict_ae r hr (expVector ha),
    hshift.quasiMeasurePreserving.ae htail, hexp,
    Lp.coeFn_smul (exp (-a * r) : ℂ) (expVector ha)] with x hx hy hz ht
  rw [hx, hy, ht]
  change expProfile a (x + r) = (exp (-a * r) : ℂ) * expVector ha x
  change expVector ha x = expProfile a x at hz
  rw [hz]
  unfold expProfile
  rw [show -(a * (x + r)) = -a * r + -(a * x) by ring, Real.exp_add, Complex.ofReal_mul]

private theorem tailTranslate_restrict_linearExpVector (r : ℝ) (hr : 0 ≤ r) {a : ℝ} (ha : 0 < a) :
    tailTranslate r (tailRestrict r hr (linearExpVector ha)) =
      (exp (-a * r) : ℂ) • (linearExpVector ha + (r : ℂ) • expVector ha) := by
  have hshift : MeasurePreserving (fun x : ℝ => x + r) μ (tailMeasure r) := by
    simpa using translate_preserving 0 r
  have hlinear := (linearExpProfile_mem ha).coeFn_toLp
  have hexp := (expProfile_mem ha).coeFn_toLp
  have htail : ∀ᵐ x ∂tailMeasure r, linearExpVector ha x = linearExpProfile a x := by
    rw [show tailMeasure r = μ.restrict (Ioi r) from
      (Measure.restrict_restrict_of_subset (μ := volume) (Ioi_subset_Ioi hr)).symm]
    exact ae_restrict_of_ae hlinear
  apply Lp.ext
  filter_upwards [tailTranslate_restrict_ae r hr (linearExpVector ha),
    hshift.quasiMeasurePreserving.ae htail, hlinear, hexp,
    Lp.coeFn_smul (exp (-a * r) : ℂ) (linearExpVector ha + (r : ℂ) • expVector ha),
    Lp.coeFn_add (linearExpVector ha) ((r : ℂ) • expVector ha),
    Lp.coeFn_smul (r : ℂ) (expVector ha)] with x hx hy hl hf hg hadd hscale
  rw [hx, hy, hg]
  change linearExpProfile a (x + r) = (exp (-a * r) : ℂ) *
    (linearExpVector ha + (r : ℂ) • expVector ha) x
  change linearExpVector ha x = linearExpProfile a x at hl
  change expVector ha x = expProfile a x at hf
  rw [hadd]
  change linearExpProfile a (x + r) = (exp (-a * r) : ℂ) *
    (linearExpVector ha x + ((r : ℂ) • expVector ha) x)
  rw [hl, hscale]
  change linearExpProfile a (x + r) = (exp (-a * r) : ℂ) *
    (linearExpProfile a x + (r : ℂ) * expVector ha x)
  rw [hf]
  unfold linearExpProfile expProfile
  rw [show -(a * (x + r)) = -a * r + -(a * x) by ring, Real.exp_add, Complex.ofReal_mul,
    Complex.ofReal_add]
  simp only [Complex.ofReal_mul, neg_mul]
  ring

end
end D5.S3.Quantum.Analysis.Hankel

end

section

open MeasureTheory Set Real ContinuousLinearMap
open scoped ENNReal

namespace D5.S3.Quantum.Analysis.Hankel
noncomputable section

def tailProjection (r : ℝ) (hr : 0 ≤ r) : H →L[ℂ] H :=
  (tailExtend r hr).toContinuousLinearMap.comp (tailRestrict r hr)

def frontProjection (r : ℝ) (hr : 0 ≤ r) : H →L[ℂ] H :=
  1 - tailProjection r hr

private theorem tailProjection_apply_ae (r : ℝ) (hr : 0 ≤ r) (u : H) :
    (tailProjection r hr u : ℝ → ℂ) =ᵐ[μ] (Ioi r).indicator (u : ℝ → ℂ) := by
  have hsub : μ.restrict (Ioi r) = tailMeasure r :=
    Measure.restrict_restrict_of_subset (Ioi_subset_Ioi hr)
  have hw : (tailRestrict r hr u : ℝ → ℂ) =ᵐ[μ.restrict (Ioi r)] (u : ℝ → ℂ) := by
    rw [hsub]
    exact tailRestrict_ae r hr u
  filter_upwards [tailExtend_ae r hr (tailRestrict r hr u), ae_imp_of_ae_restrict hw] with x hx hy
  change tailExtend r hr (tailRestrict r hr u) x = _
  rw [hx]
  by_cases hxmem : x ∈ Ioi r
  · simp only [indicator_of_mem hxmem, hy hxmem]
  · simp only [indicator_of_notMem hxmem]

theorem frontProjection_apply_ae (r : ℝ) (hr : 0 ≤ r) (u : H) :
    (frontProjection r hr u : ℝ → ℂ) =ᵐ[μ] (Iic r).indicator (u : ℝ → ℂ) := by
  change (↑(u - tailProjection r hr u) : ℝ → ℂ) =ᵐ[μ] _
  filter_upwards [Lp.coeFn_sub u (tailProjection r hr u), tailProjection_apply_ae r hr u]
    with x hx ht
  rw [hx]
  change u x - tailProjection r hr u x = _
  rw [ht]
  by_cases hs : x ≤ r
  · rw [indicator_of_notMem (show x ∉ Ioi r from not_lt.mpr hs), sub_zero, indicator_of_mem (show x ∈ Iic r from hs)]
  · rw [indicator_of_mem (show x ∈ Ioi r from lt_of_not_ge hs), sub_self, indicator_of_notMem (show x ∉ Iic r from hs)]

theorem frontProjection_apply_norm_le (r : ℝ) (hr : 0 ≤ r) (u : H) :
    ‖frontProjection r hr u‖ ≤ ‖u‖ := by
  rw [Lp.norm_def, eLpNorm_congr_ae (frontProjection_apply_ae r hr u),
    eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Iic.nullMeasurableSet, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp u).eLpNorm_ne_top (eLpNorm_restrict_le _ _ _ _)

theorem frontProjection_adjoint (r : ℝ) (hr : 0 ≤ r) :
    (frontProjection r hr).adjoint = frontProjection r hr := by
  simp only [frontProjection, tailProjection, map_sub, adjoint_one, adjoint_comp,
    ← tailExtend_adjoint r hr, adjoint_adjoint]

private theorem tailProjection_expVector_norm (r : ℝ) (hr : 0 ≤ r) {a : ℝ} (ha : 0 < a) :
    ‖tailProjection r hr (expVector ha)‖ = exp (-a * r) * ‖expVector ha‖ := by
  change ‖tailExtend r hr (tailRestrict r hr (expVector ha))‖ = _
  rw [(tailExtend r hr).norm_map, ← (tailTranslate r).norm_map,
    tailTranslate_restrict_expVector r hr ha, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (exp_pos _).le]

private theorem tailProjection_linearExpVector_norm_le (r : ℝ) (hr : 0 ≤ r) {a : ℝ} (ha : 0 < a) :
    ‖tailProjection r hr (linearExpVector ha)‖ ≤
      exp (-a * r) * (‖linearExpVector ha‖ + r * ‖expVector ha‖) := by
  change ‖tailExtend r hr (tailRestrict r hr (linearExpVector ha))‖ ≤ _
  rw [(tailExtend r hr).norm_map, ← (tailTranslate r).norm_map,
    tailTranslate_restrict_linearExpVector r hr ha, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (exp_pos _).le]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  calc
    _ ≤ ‖linearExpVector ha‖ + ‖(r : ℂ) • expVector ha‖ := norm_add_le _ _
    _ = _ := by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr]

end
end D5.S3.Quantum.Analysis.Hankel

end

section

open Real ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace

namespace D5.S3.Quantum.Analysis.Hankel
noncomputable section

private theorem rankOneTrace_sub_frontCompression (r : ℝ) (hr : 0 ≤ r) (u v : H) :
    rankOneTrace u v - TraceClassCompression.compress (frontProjection r hr) (rankOneTrace u v) =
      rankOneTrace (tailProjection r hr u) v +
        rankOneTrace (frontProjection r hr u) (tailProjection r hr v) := by
  apply Subtype.ext
  let P := frontProjection r hr
  let Q := tailProjection r hr
  change rankOne ℂ u v - P * rankOne ℂ u v * P =
    rankOne ℂ (Q u) v + rankOne ℂ (P u) (Q v)
  have hP : P.adjoint = P := frontProjection_adjoint r hr
  have hPu (x : H) : P x = x - Q x := rfl
  ext1 x
  change ⟪v, x⟫_ℂ • u - P (rankOne ℂ u v (P x)) =
    (rankOne ℂ (Q u) v) x + (rankOne ℂ (P u) (Q v)) x
  simp only [rankOne_apply, map_smul]
  have hi : ⟪v, P x⟫_ℂ = ⟪P v, x⟫_ℂ := by
    rw [← adjoint_inner_left, hP]
  rw [hi, hPu v, inner_sub_left, sub_smul]
  have hu : ⟪v, x⟫_ℂ • P u = ⟪v, x⟫_ℂ • u - ⟪v, x⟫_ℂ • Q u := by
    rw [hPu, smul_sub]
  rw [hu]
  abel

private theorem rankOneTrace_sub_frontCompression_norm_le (r : ℝ) (hr : 0 ≤ r) (u v : H) :
    ‖rankOneTrace u v - TraceClassCompression.compress (frontProjection r hr) (rankOneTrace u v)‖ ≤
      ‖tailProjection r hr u‖ * ‖v‖ + ‖u‖ * ‖tailProjection r hr v‖ := by
  rw [rankOneTrace_sub_frontCompression]
  refine (norm_add_le _ _).trans ?_
  simp only [rankOneTrace_norm]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (frontProjection_apply_norm_le r hr u)
    (norm_nonneg _)) _

private theorem shiftSummandTrace_sub_frontCompression_norm_le (r : ℝ) (hr : 0 ≤ r) {a : ℝ} (ha : 0 < a) :
    ‖shiftSummandTrace 0 ha -
      TraceClassCompression.compress (frontProjection r hr) (shiftSummandTrace 0 ha)‖ ≤
      exp (-a * r) * (sqrt 2 / a ^ 2 + r / a) := by
  let f := expVector ha
  let g := linearExpVector ha
  let P := frontProjection r hr
  let Q := tailProjection r hr
  let C := TraceClassCompression.compress P
  let A := rankOneTrace g f
  let B := rankOneTrace f g
  have hS : shiftSummandTrace 0 ha = A + B := by
    simp [shiftSummandTrace, A, B, f, g]
  have hqf : ‖Q f‖ = exp (-a * r) * ‖f‖ := tailProjection_expVector_norm r hr ha
  have hqg : ‖Q g‖ ≤ exp (-a * r) * (‖g‖ + r * ‖f‖) :=
    tailProjection_linearExpVector_norm_le r hr ha
  calc
    _ = ‖(A - C A) + (B - C B)‖ := by
      rw [hS, show TraceClassCompression.compress (frontProjection r hr) = C from rfl, map_add]
      congr 1
      abel
    _ ≤ (‖Q g‖ * ‖f‖ + ‖g‖ * ‖Q f‖) + (‖Q f‖ * ‖g‖ + ‖f‖ * ‖Q g‖) :=
      (norm_add_le _ _).trans (add_le_add
        (rankOneTrace_sub_frontCompression_norm_le r hr g f)
        (rankOneTrace_sub_frontCompression_norm_le r hr f g))
    _ ≤ (exp (-a * r) * (‖g‖ + r * ‖f‖) * ‖f‖ + ‖g‖ * ‖Q f‖) +
        (‖Q f‖ * ‖g‖ + ‖f‖ * (exp (-a * r) * (‖g‖ + r * ‖f‖))) := by
      exact add_le_add (add_le_add
        (mul_le_mul_of_nonneg_right hqg (norm_nonneg _)) le_rfl)
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hqg (norm_nonneg _)))
    _ = exp (-a * r) * (2 * (2 * ‖f‖ * ‖g‖) + 2 * r * ‖f‖ ^ 2) := by rw [hqf]; ring
    _ = _ := by
      rw [show 2 * ‖f‖ * ‖g‖ = 1 / (sqrt 2 * a ^ 2) from
        twice_expVector_norm_mul_linearExpVector_norm ha,
        show ‖f‖ ^ 2 = 1 / (2 * a) from expVector_norm_sq ha]
      congr 1
      have hs : 0 < sqrt (2 : ℝ) := sqrt_pos.2 (by norm_num)
      field_simp [ha.ne', hs.ne']
      nlinarith [sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

end
end D5.S3.Quantum.Analysis.Hankel

end

section

open Real

namespace D5.S3.Quantum.Analysis.Hankel

noncomputable def frontCompressionMajorant (r : ℝ) (q : ℕ) : ℝ :=
  exp (-rate q * r) * (sqrt 2 / rate q ^ 2 + r / rate q)

theorem frontCompressionMajorant_sum_le (r : ℝ) (hr : 1/2 ≤ r) :
    Summable (frontCompressionMajorant r) ∧
      (∑' q : ℕ, frontCompressionMajorant r q) ≤
        ((4 * sqrt 2 + 2) / (1 - exp (-(1 / 2)))) * (1 + r) * exp (-r / 2) := by
  have hr0 : 0 ≤ r := by linarith
  let t : ℝ := exp (-(1/2))
  let C : ℝ := (4 * sqrt 2 + 2) * (1 + r) * exp (-r/2)
  have ht0 : 0 ≤ t := (exp_pos _).le
  have ht1 : t < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hsum : Summable (fun q : ℕ => C * t ^ q) :=
    (summable_geometric_of_lt_one ht0 ht1).mul_left C
  have hnonneg (q : ℕ) : 0 ≤ frontCompressionMajorant r q := by
    unfold frontCompressionMajorant
    exact mul_nonneg (exp_pos _).le (add_nonneg (div_nonneg (sqrt_nonneg _) (sq_nonneg _)) (div_nonneg hr0 (rate_pos q).le))
  have hterm (q : ℕ) : frontCompressionMajorant r q ≤ C * t ^ q := by
    have ha : 0 < rate q := rate_pos q
    have ha' : 1/2 ≤ rate q := by unfold rate; linarith [Nat.cast_nonneg (α := ℝ) q]
    have hd : sqrt 2 / rate q ^ 2 + r / rate q ≤ (4 * sqrt 2 + 2) * (1 + r) := by
      have hsq : (1/2 : ℝ)^2 ≤ rate q ^ 2 := by
        exact pow_le_pow_left₀ (by norm_num) ha' 2
      have hfirst : sqrt 2 / rate q ^ 2 ≤ 4 * sqrt 2 := by
        have hn := div_le_div_of_nonneg_left (sqrt_nonneg 2) (by norm_num) hsq
        norm_num at hn
        linarith
      have hsecond : r / rate q ≤ 2 * r := by
        have hn := div_le_div_of_nonneg_left hr0 (by norm_num) ha'
        norm_num at hn
        linarith
      nlinarith [sqrt_nonneg (2 : ℝ), mul_nonneg hr0 (sqrt_nonneg (2 : ℝ))]
    have hexp : exp (-rate q * r) ≤ exp (-r/2) * t ^ q := by
      have hsplit : -rate q * r = -r/2 + q * (-r) := by unfold rate; ring
      rw [hsplit, exp_add, exp_nat_mul]
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      apply pow_le_pow_left₀ (exp_pos _).le _ q
      exact exp_le_exp.mpr (by linarith)
    unfold frontCompressionMajorant
    calc
      _ ≤ (exp (-r/2) * t ^ q) * ((4 * sqrt 2 + 2) * (1 + r)) :=
        mul_le_mul hexp hd (by positivity) (by positivity)
      _ = C * t ^ q := by unfold C; ring
  have hs := hsum.of_nonneg_of_le hnonneg hterm
  refine ⟨hs, (hs.tsum_le_tsum hterm hsum).trans_eq ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one ht0 ht1]
  unfold C t
  ring

end D5.S3.Quantum.Analysis.Hankel

end

section

open Real ContinuousLinearMap

namespace D5.S3.Quantum.Analysis.Hankel
noncomputable section

theorem originalOperator_frontCompression_error (r : ℝ) (hr : 1/2 ≤ r) :
    ‖TraceClass.ofOperator (shiftedOperator 0) (shiftedOperator_isTraceClass 0 le_rfl) -
      TraceClassCompression.compress (frontProjection r (by linarith))
        (TraceClass.ofOperator (shiftedOperator 0) (shiftedOperator_isTraceClass 0 le_rfl))‖ ≤
    ((4 * sqrt 2 + 2) / (4 * π ^ 2 * (1 - exp (-(1 / 2))))) *
      (1 + r) * exp (-r / 2) := by
  have hr0 : 0 ≤ r := by linarith
  have hπ : 0 < Real.pi := Real.pi_pos
  let P := frontProjection r hr0
  let L : TraceClass H →L[ℂ] TraceClass H :=
    ContinuousLinearMap.id ℂ (TraceClass H) - TraceClassCompression.compress P
  let f (q : ℕ) := shiftSummandTrace 0 (rate_pos q)
  let c : ℂ := (1 / (4 * π ^ 2) : ℝ)
  let T : TraceClass H := c • ∑' q, f q
  have hs : Summable f := Summable.of_norm_bounded (summable_hankel_tail_trace_majorant 0 le_rfl)
    (fun q => shiftSummandTrace_norm_le 0 le_rfl (rate_pos q))
  have hT : T.1 = shiftedOperator 0 := by
    change QuantumLogEnergy.operatorCLM T = _
    rw [show T = c • ∑' q, f q from rfl, map_smul, QuantumLogEnergy.operatorCLM.map_tsum hs]
    rfl
  have hmain : TraceClass.ofOperator (shiftedOperator 0) (shiftedOperator_isTraceClass 0 le_rfl) =
      T := Subtype.ext hT.symm
  have hpoint (q : ℕ) : ‖L (f q)‖ ≤ frontCompressionMajorant r q :=
    shiftSummandTrace_sub_frontCompression_norm_le r hr0 (rate_pos q)
  obtain ⟨hg, hbound⟩ := frontCompressionMajorant_sum_le r hr
  have habs : Summable (fun q => ‖L (f q)‖) :=
    hg.of_nonneg_of_le (fun _ => norm_nonneg _) hpoint
  have hc : ‖c‖ = 1 / (4 * π ^ 2) := by
    unfold c
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hmain]
  change ‖L T‖ ≤ _
  rw [show T = c • ∑' q, f q from rfl, map_smul, L.map_tsum hs, norm_smul, hc]
  calc
    _ ≤ (1 / (4 * π ^ 2)) * ∑' q, frontCompressionMajorant r q :=
      mul_le_mul_of_nonneg_left ((norm_tsum_le_tsum_norm habs).trans
        (habs.tsum_le_tsum hpoint hg)) (by positivity)
    _ ≤ (1 / (4 * π ^ 2)) *
        (((4 * sqrt 2 + 2) / (1 - exp (-(1 / 2)))) * (1 + r) * exp (-r / 2)) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = _ := by
      have hgap : 0 < 1 - exp (-(1 / 2 : ℝ)) :=
        sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
      field_simp [Real.pi_ne_zero, hgap.ne']

end
end D5.S3.Quantum.Analysis.Hankel

end

section

open MeasureTheory Set ContinuousLinearMap

namespace D5.S3.Quantum.Analysis.Hankel
noncomputable section

theorem frontProjection_mul_nested (r ell : ℝ) (hr : 0 ≤ r) (hre : r ≤ ell) :
    let he : 0 ≤ ell := hr.trans hre
    frontProjection ell he * frontProjection r hr = frontProjection r hr ∧
      frontProjection r hr * frontProjection ell he = frontProjection r hr := by
  let he : 0 ≤ ell := hr.trans hre
  have hleft : frontProjection ell he * frontProjection r hr = frontProjection r hr := by
    ext1 u
    apply Lp.ext
    filter_upwards [frontProjection_apply_ae ell he (frontProjection r hr u),
      frontProjection_apply_ae r hr u] with x hx hy
    change frontProjection ell he (frontProjection r hr u) x = frontProjection r hr u x
    rw [hx]
    by_cases hs : x ∈ Iic ell
    · exact indicator_of_mem hs _
    · rw [indicator_of_notMem hs, hy]
      rw [indicator_of_notMem (show x ∉ Iic r from fun ht => hs (ht.trans hre))]
  refine ⟨hleft, ?_⟩
  apply (adjoint : (H →L[ℂ] H) ≃ₗᵢ⋆[ℂ] (H →L[ℂ] H)).injective
  change (frontProjection r hr * frontProjection ell he).adjoint = (frontProjection r hr).adjoint
  rw [← star_eq_adjoint, ← star_eq_adjoint, star_mul]
  simp only [star_eq_adjoint, frontProjection_adjoint, hleft]

theorem wholeProjection_absorbs_nested (r ell : ℝ) (hr : 0 ≤ r) (hre : r ≤ ell)
    (A : TraceClass H) :
    TraceClassCompression.compress (frontProjection ell (hr.trans hre))
      (TraceClassCompression.compress (frontProjection r hr) A) =
        TraceClassCompression.compress (frontProjection r hr) A := by
  obtain ⟨hleft, hright⟩ := frontProjection_mul_nested r ell hr hre
  let P := frontProjection ell (hr.trans hre)
  let Q := frontProjection r hr
  apply Subtype.ext
  change P * (Q * A.val * Q) * P = Q * A.val * Q
  rw [← mul_assoc P (Q * A.val) Q, ← mul_assoc P Q A.val, hleft, mul_assoc (Q * A.val) Q P, hright]

end
end D5.S3.Quantum.Analysis.Hankel

end
