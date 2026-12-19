/- GID: D5/S3/Geometry/ProbabilityTransport/ReciprocalMomentCorrection
   generality: G
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/ReciprocalMomentCorrection
   mirror-E: none(waiver:noncomputational-measure-construction)
   anchors: []
   utility: none
   digest: Sharp quantile endpoints for the reciprocal moment and a least uniform survival correction on a fixed window. -/

import D5.S3.Geometry.ProbabilityTransport.PairedSignedTransport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Reciprocal moments of bounded signed survival corrections -/

namespace CostTransport.ReciprocalMomentCorrection

open MeasureTheory Set Filter

private theorem signed_cutoff_le {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (f p n u v : X → ℝ) {lo hi Δ : ℝ} (hcut : lo ≤ hi)
    (hp : Integrable p μ) (hn : Integrable n μ) (hu : Integrable u μ) (hv : Integrable v μ)
    (hfp : Integrable (fun x => f x * p x) μ)
    (hfn : Integrable (fun x => f x * n x) μ)
    (hfu : Integrable (fun x => f x * u x) μ)
    (hfv : Integrable (fun x => f x * v x) μ)
    (hb : ∀ᵐ x ∂μ, 0 ≤ p x ∧ p x ≤ Δ ∧ 0 ≤ n x ∧ n x ≤ Δ)
    (hu₁ : ∀ᵐ x ∂μ, (f x < hi → u x = 0) ∧ (hi < f x → u x = Δ))
    (hv₁ : ∀ᵐ x ∂μ, (f x < lo → v x = Δ) ∧ (lo < f x → v x = 0))
    (hsigned : (∫ x, p x ∂μ) - (∫ x, n x ∂μ) = (∫ x, u x ∂μ) - (∫ x, v x ∂μ))
    (hmass : (∫ x, p x ∂μ) ≤ ∫ x, u x ∂μ) :
    (∫ x, f x * (p x - n x) ∂μ) ≤ ∫ x, f x * (u x - v x) ∂μ := by
  have hi₁ : Integrable (fun x => (f x - hi) * p x) μ := by
    simp only [sub_mul]
    exact hfp.sub (hp.const_mul hi)
  have hi₂ : Integrable (fun x => (f x - hi) * u x) μ := by
    simp only [sub_mul]
    exact hfu.sub (hu.const_mul hi)
  have lo₁ : Integrable (fun x => (f x - lo) * v x) μ := by
    simp only [sub_mul]
    exact hfv.sub (hv.const_mul lo)
  have lo₂ : Integrable (fun x => (f x - lo) * n x) μ := by
    simp only [sub_mul]
    exact hfn.sub (hn.const_mul lo)
  have upper := integral_mono_ae hi₁ hi₂ (by
    filter_upwards [hb, hu₁] with x hx hfill
    rcases lt_trichotomy (f x) hi with h | h | h
    · rw [hfill.1 h, mul_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le) hx.1
    · simp [h]
    · rw [hfill.2 h]
      exact mul_le_mul_of_nonneg_left hx.2.1 (sub_nonneg.mpr h.le))
  have lower := integral_mono_ae lo₁ lo₂ (by
    filter_upwards [hb, hv₁] with x hx hfill
    rcases lt_trichotomy (f x) lo with h | h | h
    · rw [hfill.1 h]
      exact mul_le_mul_of_nonpos_left hx.2.2.2 (sub_nonpos.mpr h.le)
    · simp [h]
    · rw [hfill.2 h, mul_zero]
      exact mul_nonneg (sub_nonneg.mpr h.le) hx.2.2.1)
  simp only [sub_mul] at upper lower
  rw [integral_sub hfp (hp.const_mul hi), integral_sub hfu (hu.const_mul hi),
    integral_const_mul, integral_const_mul] at upper
  rw [integral_sub hfv (hv.const_mul lo), integral_sub hfn (hn.const_mul lo),
    integral_const_mul, integral_const_mul] at lower
  simp only [mul_sub]
  rw [integral_sub hfp hfn, integral_sub hfu hfv]
  have massDiff : (∫ x, n x ∂μ) - (∫ x, v x ∂μ) =
      (∫ x, p x ∂μ) - (∫ x, u x ∂μ) := by linarith
  have hproduct := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hcut)
    (sub_nonpos.mpr hmass)
  have hlo := congrArg (lo * ·) massDiff
  nlinarith

private noncomputable def closedQuantile (μ : Measure ℝ) (lo hi t : ℝ) :=
  if t ≤ 0 then lo else if 1 ≤ t then hi else μ.quantile t

private theorem quantile_mem {μ : Measure ℝ} [IsProbabilityMeasure μ] {lo hi : ℝ}
    (hsupp : ∀ᵐ x ∂μ, x ∈ Icc lo hi) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    μ.quantile t ∈ Icc lo hi := by
  have htop : μ.real (Iic hi) = 1 := by
    have hae : Iic hi =ᵐ[μ] (univ : Set ℝ) := hsupp.mono (fun x hx => by simp [hx.2])
    simp [Measure.real, measure_congr hae]
  have hqhi : μ.quantile t ≤ hi := by
    apply (Measure.quantile_le_iff ht).mpr
    change t ≤ μ.real (Iic hi)
    rw [htop]
    exact ht.2.le
  refine ⟨?_, hqhi⟩
  by_contra! hbelow
  let q := μ.quantile t
  have hae : Iic q =ᵐ[μ] (∅ : Set ℝ) :=
    hsupp.mono (fun x hx => by simpa using hbelow.trans_le hx.1)
  have hz : μ.real (Iic q) = 0 := by simp [Measure.real, measure_congr hae]
  have hle : t ≤ μ.real (Iic q) := (Measure.quantile_le_iff ht).mp le_rfl
  exact ht.1.not_ge (hz ▸ hle)

private theorem monotone_closedQuantile {μ : Measure ℝ} [IsProbabilityMeasure μ] {lo hi : ℝ} (hle : lo ≤ hi)
    (hsupp : ∀ᵐ x ∂μ, x ∈ Icc lo hi) : Monotone (closedQuantile μ lo hi) := by
  intro r s hrs
  by_cases hs₀ : s ≤ 0
  · simp [closedQuantile, hs₀, hrs.trans hs₀]
  by_cases hr₁ : 1 ≤ r
  · simp [closedQuantile, hr₁, hr₁.trans hrs, not_le_of_gt (zero_lt_one.trans_le hr₁), hs₀]
  by_cases hr₀ : r ≤ 0
  · by_cases hs₁ : 1 ≤ s
    · simpa [closedQuantile, hr₀, hs₀, hs₁] using hle
    · simpa [closedQuantile, hr₀, hs₀, hs₁] using
        (quantile_mem hsupp ⟨lt_of_not_ge hs₀, lt_of_not_ge hs₁⟩).1
  · by_cases hs₁ : 1 ≤ s
    · simpa [closedQuantile, hr₀, hr₁, hs₀, hs₁] using
        (quantile_mem hsupp ⟨lt_of_not_ge hr₀, lt_of_not_ge hr₁⟩).2
    · simpa [closedQuantile, hr₀, hr₁, hs₀, hs₁] using
        Measure.monotoneOn_quantile (μ := μ)
          ⟨lt_of_not_ge hr₀, lt_of_not_ge hr₁⟩ ⟨lt_of_not_ge hs₀, lt_of_not_ge hs₁⟩ hrs

open scoped NNReal

private theorem upper_bound (μ : Measure ℝ) [IsProbabilityMeasure μ] (Δ : ℝ≥0) {lo hi p n : ℝ}
    (hle : lo ≤ hi) (hsupp : ∀ᵐ x ∂μ, x ∈ Icc lo hi)
    (hp : 0 ≤ p) (hn : 0 ≤ n) (hs : p + n ≤ 1)
    (h : ℝ → ℝ) (hm : AEMeasurable h μ) (hb : ∀ᵐ x ∂μ, |h x| ≤ Δ)
    (hmean : (∫ x, h x ∂μ) = (Δ : ℝ) * (p - n))
    (hpos : (∫ x, max (h x) 0 ∂μ) ≤ (Δ : ℝ) * p) :
    (∫ x, x * h x ∂μ) ≤ (Δ : ℝ) *
        ((∫ t in Ioo (1-p) 1, μ.quantile t) - ∫ t in Ioo 0 n, μ.quantile t) := by
  let R : Measure ℝ := volume.restrict (Ioo 0 1)
  let q := μ.quantile
  let f := closedQuantile μ lo hi
  have hfm : Monotone f := monotone_closedQuantile hle hsupp
  have hq : AEMeasurable q R := Measure.aemeasurable_quantile_restrict_Ioo
  have hmap : R.map q = μ := Measure.map_quantile_volume_Ioo
  have hfq : f =ᵐ[R] q := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    simp [f, q, closedQuantile, ht.1.not_ge, ht.2.not_ge]
  have hi : Integrable (fun x : ℝ => x) μ := by
    apply Integrable.of_bound measurable_id.aestronglyMeasurable (max |lo| |hi|)
    filter_upwards [hsupp] with x hx
    change |x| ≤ max |lo| |hi|
    exact abs_le.mpr ⟨by linarith [hx.1, le_max_left |lo| |hi|, neg_le_abs lo],
      hx.2.trans ((le_abs_self hi).trans (le_max_right ..))⟩
  have hqi : Integrable q R := by
    apply (integrable_map_measure aestronglyMeasurable_id hq).mp
    rwa [hmap]
  have hfi : Integrable f R := hqi.congr hfq.symm
  let g : ℝ → ℝ := fun t => h (q t)
  let gpos : ℝ → ℝ := fun t => max (g t) 0
  let gneg : ℝ → ℝ := fun t => max (-g t) 0
  have hg : AEMeasurable g R := (hmap.symm ▸ hm).comp_aemeasurable hq
  have ha : ∀ᵐ t ∂R, |g t| ≤ Δ := by
    apply ae_of_ae_map hq (p := fun x => |h x| ≤ Δ)
    rwa [hmap]
  have hgb : ∀ᵐ t ∂R, 0 ≤ gpos t ∧ gpos t ≤ Δ ∧ 0 ≤ gneg t ∧ gneg t ≤ Δ := by
    filter_upwards [ha] with t ht
    exact ⟨le_max_right _ _, max_le ((le_abs_self _).trans ht) Δ.coe_nonneg,
      le_max_right _ _, max_le ((neg_le_abs _).trans ht) Δ.coe_nonneg⟩
  let P : Set ℝ := Ioo (1-p) 1
  let N : Set ℝ := Ioo 0 n
  let u : ℝ → ℝ := P.indicator fun _ => (Δ : ℝ)
  let v : ℝ → ℝ := N.indicator fun _ => (Δ : ℝ)
  have hPu : R.restrict P = volume.restrict P :=
    Measure.restrict_restrict_of_subset (fun x hx => ⟨by linarith [hx.1], hx.2⟩)
  have hNv : R.restrict N = volume.restrict N :=
    Measure.restrict_restrict_of_subset (fun x hx => ⟨hx.1, by linarith [hx.2]⟩)
  have hintu : (∫ t, u t ∂R) = (Δ : ℝ) * p := by
    rw [integral_indicator measurableSet_Ioo, hPu, setIntegral_const,
      Real.volume_real_Ioo_of_le (by linarith), smul_eq_mul]
    ring
  have hintv : (∫ t, v t ∂R) = (Δ : ℝ) * n := by
    rw [integral_indicator measurableSet_Ioo, hNv, setIntegral_const,
      Real.volume_real_Ioo_of_le hn, sub_zero, smul_eq_mul, mul_comm]
  have hui : Integrable u R := (integrable_const _).indicator measurableSet_Ioo
  have hvi : Integrable v R := (integrable_const _).indicator measurableSet_Ioo
  have gpMeas : AEMeasurable gpos R := hg.max aemeasurable_const
  have gnMeas : AEMeasurable gneg R := hg.neg.max aemeasurable_const
  have gpBound : ∀ᵐ t ∂R, ‖gpos t‖ ≤ (Δ : ℝ) := by
    filter_upwards [hgb] with t ht
    rw [Real.norm_of_nonneg ht.1]
    exact ht.2.1
  have gnBound : ∀ᵐ t ∂R, ‖gneg t‖ ≤ (Δ : ℝ) := by
    filter_upwards [hgb] with t ht
    rw [Real.norm_of_nonneg ht.2.2.1]
    exact ht.2.2.2
  have hpi : Integrable gpos R := Integrable.of_bound gpMeas.aestronglyMeasurable Δ gpBound
  have hni : Integrable gneg R := Integrable.of_bound gnMeas.aestronglyMeasurable Δ gnBound
  have hpF : Integrable (fun t => f t * gpos t) R := by
    simpa only [mul_comm] using hfi.bdd_mul gpMeas.aestronglyMeasurable gpBound
  have hnF : Integrable (fun t => f t * gneg t) R := by
    simpa only [mul_comm] using hfi.bdd_mul gnMeas.aestronglyMeasurable gnBound
  have huF_eq (t : ℝ) : f t * u t = P.indicator (fun s => (Δ : ℝ) * f s) t := by
    by_cases H : t ∈ P <;> simp [u, H, mul_comm]
  have hvF_eq (t : ℝ) : f t * v t = N.indicator (fun s => (Δ : ℝ) * f s) t := by
    by_cases H : t ∈ N <;> simp [v, H, mul_comm]
  have huF : Integrable (fun t => f t * u t) R := by
    simpa only [huF_eq] using (hfi.const_mul Δ).indicator (s := P) measurableSet_Ioo
  have hvF : Integrable (fun t => f t * v t) R := by
    simpa only [hvF_eq] using (hfi.const_mul Δ).indicator (s := N) measurableSet_Ioo
  have hfillUp : ∀ᵐ t ∂R, (f t < f (1-p) → u t = 0) ∧ (f (1-p) < f t → u t = Δ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    refine ⟨?_, ?_⟩
    · intro hlt
      have hnP : t ∉ P := fun hP => hlt.not_ge (hfm hP.1.le)
      simp [u, indicator_of_notMem hnP]
    · intro hgt
      have ht' : 1-p < t := lt_of_not_ge (fun hh => hgt.not_ge (hfm hh))
      exact indicator_of_mem (show t ∈ P from ⟨ht', ht.2⟩) _
  have hfillLo : ∀ᵐ t ∂R, (f t < f n → v t = Δ) ∧ (f n < f t → v t = 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    refine ⟨?_, ?_⟩
    · intro hlt
      have ht' : t < n := lt_of_not_ge (fun hh => hlt.not_ge (hfm hh))
      exact indicator_of_mem (show t ∈ N from ⟨ht.1, ht'⟩) _
    · intro hgt
      have hnN : t ∉ N := fun hN => hgt.not_ge (hfm hN.2.le)
      simp [v, indicator_of_notMem hnN]
  have hsplit (t : ℝ) : gpos t - gneg t = g t := by
    simpa only [gpos, gneg, posPart_def, negPart_def] using posPart_sub_negPart (g t)
  have hmass : (∫ t, gpos t ∂R) ≤ ∫ t, u t ∂R := by
    rw [hintu, ← Measure.integral_eq_integral_quantile (μ := μ) (fun x => max (h x) 0)
      (hm.max aemeasurable_const).aestronglyMeasurable]
    exact hpos
  have hdiff : (∫ t, gpos t ∂R) - (∫ t, gneg t ∂R) =
      (∫ t, u t ∂R) - (∫ t, v t ∂R) := by
    rw [hintu, hintv, ← integral_sub hpi hni]
    simp only [hsplit]
    rw [← Measure.integral_eq_integral_quantile (μ := μ) h hm.aestronglyMeasurable,
      hmean, mul_sub]
  have hx := signed_cutoff_le R f gpos gneg u v (hfm (by linarith : n ≤ 1-p))
    hpi hni hui hvi hpF hnF huF hvF hgb hfillUp hfillLo hdiff hmass
  simp only [hsplit, mul_sub] at hx
  rw [integral_sub huF hvF] at hx
  simp only [huF_eq, hvF_eq] at hx
  rw [integral_indicator measurableSet_Ioo, integral_indicator measurableSet_Ioo, hPu, hNv] at hx
  rw [Measure.integral_eq_integral_quantile (μ := μ) (fun x => x*h x)
    (measurable_id.aemeasurable.mul hm).aestronglyMeasurable]
  have hfP : f =ᵐ[volume.restrict P] q := by
    rw [← hPu]
    exact hfq.filter_mono (ae_mono Measure.restrict_le_self)
  have hfN : f =ᵐ[volume.restrict N] q := by
    rw [← hNv]
    exact hfq.filter_mono (ae_mono Measure.restrict_le_self)
  have hpEq : (∫ t in P, (Δ : ℝ) * f t) = ∫ t in P, (Δ : ℝ) * q t :=
    integral_congr_ae (hfP.mono fun t ht => by simp only [ht])
  have hnEq : (∫ t in N, (Δ : ℝ) * f t) = ∫ t in N, (Δ : ℝ) * q t :=
    integral_congr_ae (hfN.mono fun t ht => by simp only [ht])
  rw [hpEq, hnEq, integral_const_mul, integral_const_mul, ← mul_sub] at hx
  calc
    _ = ∫ t, f t * g t ∂R := integral_congr_ae (hfq.mono fun t ht => by
      change q t * g t = f t * g t
      rw [ht])
    _ ≤ _ := hx

private theorem upper_attained (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (Δ : ℝ≥0) {p n : ℝ} (hp : 0 ≤ p) (hn : 0 ≤ n) (hs : p + n ≤ 1)
    (hi : Integrable (fun x : ℝ => x) μ) :
    ∃ h : ℝ → ℝ, Measurable h ∧ (∀ᵐ x ∂μ, |h x| ≤ Δ) ∧
      (∫ x, h x ∂μ) = (Δ : ℝ) * (p - n) ∧
      (∫ x, max (h x) 0 ∂μ) ≤ (Δ : ℝ) * p ∧
      (∫ x, max (-h x) 0 ∂μ) ≤ (Δ : ℝ) * n ∧
      (∫ x, h x * x ∂μ) = (Δ : ℝ) *
        ((∫ t in Ioo (1-p) 1, μ.quantile t) - ∫ t in Ioo 0 n, μ.quantile t) := by
  let R : Measure ℝ := volume.restrict (Ioo 0 1)
  have hq : AEMeasurable μ.quantile R := Measure.aemeasurable_quantile_restrict_Ioo
  let coords (t : ℝ) := (t, μ.quantile t)
  have hc : AEMeasurable coords R := measurable_id.aemeasurable.prodMk hq
  let π := R.map coords
  have hπ : CostTransport.IsCoupling π R μ := by
    constructor
    · change (R.map coords).map Prod.fst = R
      rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hc]
      exact Measure.map_id
    · change (R.map coords).map Prod.snd = μ
      rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hc]
      exact Measure.map_quantile_volume_Ioo
  let P : Set ℝ := Ioo (1-p) 1
  let N : Set ℝ := Ioo 0 n
  let u : ℝ → ℝ := P.indicator fun _ => (Δ : ℝ)
  let v : ℝ → ℝ := N.indicator fun _ => (Δ : ℝ)
  have hul : P ⊆ Ioo (0 : ℝ) 1 := fun x hx => ⟨by linarith [hx.1], hx.2⟩
  have hvl : N ⊆ Ioo (0 : ℝ) 1 := fun x hx => ⟨hx.1, by linarith [hx.2]⟩
  have huv : Disjoint P N := by
    refine Set.disjoint_left.mpr ?_
    intro t ht ht'
    linarith [ht.1, ht'.2]
  have hum : Measurable u := measurable_const.indicator measurableSet_Ioo
  have hvm : Measurable v := measurable_const.indicator measurableSet_Ioo
  have hparts (t : ℝ) : |u t - v t| ≤ Δ ∧ max (u t - v t) 0 = u t ∧
      max (-(u t - v t)) 0 = v t := by
    by_cases hu : t ∈ P
    · have hv : t ∉ N := fun hv => Set.disjoint_left.mp huv hu hv
      simp only [u, v, indicator_of_mem hu, indicator_of_notMem hv]
      simp [abs_of_nonneg Δ.coe_nonneg]
    · by_cases hv : t ∈ N
      · simp only [u, v, indicator_of_notMem hu, indicator_of_mem hv]
        simp [abs_of_nonneg Δ.coe_nonneg]
      · simp [u, v, indicator_of_notMem hu, indicator_of_notMem hv]
  have hPu : R.restrict P = volume.restrict P :=
    Measure.restrict_restrict_of_subset hul
  have hNv : R.restrict N = volume.restrict N :=
    Measure.restrict_restrict_of_subset hvl
  have hintu : (∫ t, u t ∂R) = (Δ : ℝ) * p := by
    rw [integral_indicator measurableSet_Ioo, hPu, setIntegral_const,
      Real.volume_real_Ioo_of_le (by linarith), smul_eq_mul]
    ring
  have hintv : (∫ t, v t ∂R) = (Δ : ℝ) * n := by
    rw [integral_indicator measurableSet_Ioo, hNv, setIntegral_const,
      Real.volume_real_Ioo_of_le hn, sub_zero, smul_eq_mul, mul_comm]
  have hui : Integrable u R := (integrable_const _).indicator measurableSet_Ioo
  have hvi : Integrable v R := (integrable_const _).indicator measurableSet_Ioo
  obtain ⟨h, hm, hh, hmean, hpos, hneg, htest, _⟩ :=
    CostTransport.PairedSignedTransport.exists_paired_signed_transport π R μ hπ
      (fun t => u t - v t) (hum.sub hvm).aemeasurable Δ (Eventually.of_forall fun t => (hparts t).1)
  refine ⟨h, hm, hh, ?_, ?_, ?_, ?_⟩
  · rw [hmean, integral_sub hui hvi, hintu, hintv, mul_sub]
  · simp_rw [fun t => (hparts t).2.1] at hpos
    exact hpos.trans_eq hintu
  · simp_rw [fun t => (hparts t).2.2] at hneg
    exact hneg.trans_eq hintv
  · rw [htest _ hi]
    have hmeas : AEStronglyMeasurable (fun z : ℝ × ℝ => (u z.1 - v z.1) * z.2) (R.map coords) :=
      ((hum.comp measurable_fst).sub (hvm.comp measurable_fst)).mul measurable_snd
        |>.aestronglyMeasurable
    change (∫ z : ℝ × ℝ, (u z.1 - v z.1) * z.2 ∂R.map coords) = _
    rw [integral_map hc hmeas]
    have hqi : Integrable μ.quantile R := by
      apply (integrable_map_measure aestronglyMeasurable_id hq).mp
      rwa [Measure.map_quantile_volume_Ioo]
    have huEq (t : ℝ) : u t * μ.quantile t = P.indicator (fun s => (Δ : ℝ) * μ.quantile s) t := by
      by_cases H : t ∈ P <;> simp [u, H]
    have hvEq (t : ℝ) : v t * μ.quantile t = N.indicator (fun s => (Δ : ℝ) * μ.quantile s) t := by
      by_cases H : t ∈ N <;> simp [v, H]
    change (∫ t, (u t - v t) * μ.quantile t ∂R) = _
    simp only [sub_mul, huEq, hvEq]
    rw [integral_sub ((hqi.const_mul Δ).indicator measurableSet_Ioo)
      ((hqi.const_mul Δ).indicator measurableSet_Ioo),
      integral_indicator measurableSet_Ioo, integral_indicator measurableSet_Ioo,
      hPu, hNv, integral_const_mul, integral_const_mul, mul_sub]

/-- The extremes use opposite rank tails. Their convex mixtures fill the entire interval. -/
private theorem rank_moment_iff (μ : Measure ℝ) [IsProbabilityMeasure μ] (Δ : ℝ≥0) {lo hi p n : ℝ}
    (hle : lo ≤ hi) (hsupp : ∀ᵐ x ∂μ, x ∈ Icc lo hi)
    (hp : 0 ≤ p) (hn : 0 ≤ n) (hs : p + n ≤ 1) :
    let lower := (Δ : ℝ) * ((∫ t in Ioo 0 p, μ.quantile t) -
      ∫ t in Ioo (1-n) 1, μ.quantile t)
    let upper := (Δ : ℝ) * ((∫ t in Ioo (1-p) 1, μ.quantile t) -
      ∫ t in Ioo 0 n, μ.quantile t)
    ∀ r : ℝ, r ∈ Icc lower upper ↔
      ∃ h : ℝ → ℝ, Measurable h ∧ (∀ᵐ x ∂μ, |h x| ≤ Δ) ∧
        (∫ x, h x ∂μ) = (Δ : ℝ) * (p-n) ∧
        (∫ x, max (h x) 0 ∂μ) ≤ (Δ : ℝ) * p ∧
        (∫ x, max (-h x) 0 ∂μ) ≤ (Δ : ℝ) * n ∧
        (∫ x, x * h x ∂μ) = r := by
  let lower := (Δ : ℝ) * ((∫ t in Ioo 0 p, μ.quantile t) - ∫ t in Ioo (1-n) 1, μ.quantile t)
  let upper := (Δ : ℝ) * ((∫ t in Ioo (1-p) 1, μ.quantile t) - ∫ t in Ioo 0 n, μ.quantile t)
  have hiInt : Integrable (fun x : ℝ => x) μ := by
    apply Integrable.of_bound measurable_id.aestronglyMeasurable (max |lo| |hi|)
    filter_upwards [hsupp] with x hx
    change |x| ≤ max |lo| |hi|
    exact abs_le.mpr ⟨by linarith [hx.1, le_max_left |lo| |hi|, neg_le_abs lo],
      hx.2.trans ((le_abs_self hi).trans (le_max_right ..))⟩
  have intCap (h : ℝ → ℝ) (hm : Measurable h) (hb : ∀ᵐ x ∂μ, |h x| ≤ Δ) :
      Integrable h μ := Integrable.of_bound hm.aestronglyMeasurable Δ
      (by simpa only [Real.norm_eq_abs] using hb)
  have momCap (h : ℝ → ℝ) (hm : Measurable h) (hb : ∀ᵐ x ∂μ, |h x| ≤ Δ) :
      Integrable (fun x => x * h x) μ := by
    simpa only [mul_comm] using hiInt.bdd_mul hm.aestronglyMeasurable
      (by simpa only [Real.norm_eq_abs] using hb)
  have lowBound (h : ℝ → ℝ) (hm : Measurable h) (hb : ∀ᵐ x ∂μ, |h x| ≤ Δ)
      (hmn : (∫ x, h x ∂μ) = (Δ : ℝ)*(p-n))
      (hneg : (∫ x, max (-h x) 0 ∂μ) ≤ (Δ : ℝ)*n) :
      lower ≤ ∫ x, x * h x ∂μ := by
    have hbs : ∀ᵐ x ∂μ, |(-h x)| ≤ Δ := by simpa only [abs_neg] using hb
    have hms : (∫ x, -h x ∂μ) = (Δ : ℝ)*(n-p) := by
      rw [integral_neg, hmn]
      ring
    have H := upper_bound μ Δ hle hsupp hn hp (by linarith) (fun x => -h x)
      hm.neg.aemeasurable hbs hms hneg
    simp only [mul_neg, integral_neg] at H
    dsimp [lower]
    linarith
  change ∀ r : ℝ, r ∈ Icc lower upper ↔ _
  intro r
  constructor
  · intro hr
    obtain ⟨hu, hum, hub, humean, hupos, huneg, huR⟩ :=
      upper_attained μ Δ hp hn hs hiInt
    obtain ⟨hv, hvm, hvb, hvmean, hvpos, hvneg, hvR⟩ :=
      upper_attained μ Δ hn hp (by linarith) hiInt
    let hL : ℝ → ℝ := fun x => -hv x
    have hlm : Measurable hL := hvm.neg
    have hlb : ∀ᵐ x ∂μ, |hL x| ≤ Δ := by simpa only [hL, abs_neg] using hvb
    have hlmean : (∫ x, hL x ∂μ) = (Δ : ℝ)*(p-n) := by
      simp only [hL, integral_neg, hvmean]; ring
    have hlpos : (∫ x, max (hL x) 0 ∂μ) ≤ (Δ : ℝ)*p := hvneg
    have hlneg : (∫ x, max (-hL x) 0 ∂μ) ≤ (Δ : ℝ)*n := by
      simpa only [hL, neg_neg] using hvpos
    have hlR : (∫ x, x * hL x ∂μ) = lower := by
      simp only [hL, mul_neg, integral_neg]
      rw [show (∫ x, x * hv x ∂μ) = (∫ x, hv x * x ∂μ) by simp only [mul_comm], hvR]
      dsimp [lower]; ring
    have huR' : (∫ x, x * hu x ∂μ) = upper := by
      simpa only [upper, mul_comm] using huR
    by_cases hflat : lower = upper
    · exact ⟨hL, hlm, hlb, hlmean, hlpos, hlneg, hlR.trans (le_antisymm (hflat ▸ hr.2) hr.1).symm⟩
    have hlt : lower < upper := lt_of_le_of_ne (hr.1.trans hr.2) hflat
    let t := (r-lower)/(upper-lower)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hr.1) (sub_nonneg.mpr hlt.le)
    have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (by linarith [hr.2])
    let k : ℝ → ℝ := fun x => (1-t)*hL x + t*hu x
    have hkm : Measurable k := (measurable_const.mul hlm).add (measurable_const.mul hum)
    have hkb : ∀ᵐ x ∂μ, |k x| ≤ Δ := by
      filter_upwards [hlb, hub] with x hbl hbu
      dsimp [k]
      calc
        _ ≤ |(1-t)*hL x| + |t*hu x| := abs_add_le _ _
        _ = (1-t)*|hL x| + t*|hu x| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht1), abs_of_nonneg ht0]
        _ ≤ (1-t)*Δ + t*Δ := add_le_add
          (mul_le_mul_of_nonneg_left hbl (sub_nonneg.mpr ht1)) (mul_le_mul_of_nonneg_left hbu ht0)
        _ = Δ := by ring
    have hmL := intCap hL hlm hlb
    have hmU := intCap hu hum hub
    have hmK := intCap k hkm hkb
    have hkMean : (∫ x, k x ∂μ) = (Δ : ℝ)*(p-n) := by
      simp only [k]
      rw [integral_add (hmL.const_mul _) (hmU.const_mul _), integral_const_mul,
        integral_const_mul, hlmean, humean]
      ring
    have maxmix (x y : ℝ) : max ((1-t)*x+t*y) 0 ≤ (1-t)*max x 0+t*max y 0 := by
      apply max_le
      · exact add_le_add
          (mul_le_mul_of_nonneg_left (le_max_left ..) (sub_nonneg.mpr ht1))
          (mul_le_mul_of_nonneg_left (le_max_left ..) ht0)
      · positivity
    have posInt (h : ℝ → ℝ) (hi : Integrable h μ) : Integrable (fun x => max (h x) 0) μ :=
      hi.sup (integrable_const 0)
    have hkPos : (∫ x, max (k x) 0 ∂μ) ≤ (Δ : ℝ)*p := by
      calc
        _ ≤ ∫ x, (1-t)*max (hL x) 0 + t*max (hu x) 0 ∂μ := by
          apply integral_mono (posInt k hmK) ((posInt hL hmL).const_mul _ |>.add ((posInt hu hmU).const_mul _))
          intro x
          exact maxmix _ _
        _ = (1-t)*(∫ x, max (hL x) 0 ∂μ) + t*(∫ x, max (hu x) 0 ∂μ) := by
          rw [integral_add ((posInt hL hmL).const_mul _) ((posInt hu hmU).const_mul _),
            integral_const_mul, integral_const_mul]
        _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hlpos (sub_nonneg.mpr ht1),
          mul_le_mul_of_nonneg_left hupos ht0]
    have hkNeg : (∫ x, max (-k x) 0 ∂μ) ≤ (Δ : ℝ)*n := by
      calc
        _ ≤ ∫ x, (1-t)*max (-hL x) 0 + t*max (-hu x) 0 ∂μ := by
          apply integral_mono (posInt _ hmK.neg) ((posInt _ hmL.neg).const_mul _ |>.add ((posInt _ hmU.neg).const_mul _))
          intro x
          dsimp [k]
          rw [show -((1-t)*hL x+t*hu x) = (1-t)*(-hL x)+t*(-hu x) by ring]
          exact maxmix _ _
        _ = (1-t)*(∫ x, max (-hL x) 0 ∂μ) + t*(∫ x, max (-hu x) 0 ∂μ) := by
          have hLpos : Integrable (fun x => max (-hL x) 0) μ := posInt _ hmL.neg
          have hUpos : Integrable (fun x => max (-hu x) 0) μ := posInt _ hmU.neg
          rw [integral_add (hLpos.const_mul _) (hUpos.const_mul _),
            integral_const_mul, integral_const_mul]
        _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hlneg (sub_nonneg.mpr ht1),
          mul_le_mul_of_nonneg_left huneg ht0]
    refine ⟨k,hkm,hkb,hkMean,hkPos,hkNeg,?_⟩
    have hmul (x : ℝ) : x*k x = (1-t)*(x*hL x)+t*(x*hu x) := by dsimp [k]; ring
    simp only [hmul]
    rw [integral_add ((momCap hL hlm hlb).const_mul _) ((momCap hu hum hub).const_mul _),
      integral_const_mul, integral_const_mul, hlR, huR']
    dsimp [t]
    field_simp [sub_ne_zero.mpr hlt.ne']
    ring
  · rintro ⟨h, hm, hb, hmean, hpos, hneg, hr⟩
    rw [← hr]
    exact ⟨lowBound h hm hb hmean hneg,
      upper_bound μ Δ hle hsupp hp hn hs h hm.aemeasurable hb hmean hpos⟩

/-- Optimal nominal masses compatible with a fixed net mass and two upper budgets. -/
private theorem nominal_masses {C d pCap nCap : ℝ} (hpCap : 0 ≤ pCap) (hnCap : 0 ≤ nCap)
    (hC : |d| ≤ C) (hdp : d ≤ pCap) (hdn : -d ≤ nCap) :
    let p := min pCap (min (nCap+d) ((C+d)/2))
    let n := p-d
    p ∈ Set.Icc 0 pCap ∧ n ∈ Set.Icc 0 nCap ∧ p+n ≤ C ∧
      ∀ p' n' : ℝ, p' ≤ pCap → n' ≤ nCap → p'+n' ≤ C → p'-n'=d → p' ≤ p ∧ n' ≤ n := by
  intro p n
  have hp0 : 0 ≤ p := le_min hpCap (le_min (by linarith) (by linarith [(abs_le.mp hC).1]))
  have hpd : d ≤ p := le_min hdp (le_min (by linarith) (by linarith [(abs_le.mp hC).2]))
  have hpP : p ≤ pCap := min_le_left ..
  have hpN : p ≤ nCap+d := (min_le_right ..).trans (min_le_left ..)
  have hpC : p ≤ (C+d)/2 := (min_le_right ..).trans (min_le_right ..)
  refine ⟨⟨hp0, hpP⟩, ⟨sub_nonneg.mpr hpd, by dsimp [n]; linarith⟩, by dsimp [n]; linarith, ?_⟩
  intro p' n' hp' hn' hC' hd'
  have hp'p : p' ≤ p := le_min hp' (le_min (by linarith) (by linarith))
  exact ⟨hp'p, by dsimp [n]; linarith⟩

open scoped ENNReal

private noncomputable def reciprocalLaw (μ : Measure ℝ) :=
  ((μ univ)⁻¹ • μ).map (fun x : ℝ => x⁻¹)

private theorem reciprocal_law_support (μ : Measure ℝ) [IsFiniteMeasure μ] [NeZero μ] {b : ℝ} (hb : 0 < b)
    (hs : ∀ᵐ w ∂μ, b ≤ w) : ∀ᵐ x ∂reciprocalLaw μ, x ∈ Icc 0 b⁻¹ := by
  let ν : Measure ℝ := (μ univ)⁻¹ • μ
  change ∀ᵐ x ∂ν.map (fun w : ℝ => w⁻¹), x ∈ Icc 0 b⁻¹
  apply (ae_map_iff (measurable_inv.aemeasurable) measurableSet_Icc).mpr
  exact (Measure.ae_smul_measure hs _).mono fun w hw =>
    ⟨inv_nonneg.mpr (hb.le.trans hw), (inv_le_inv₀ (hb.trans_le hw) hb).mpr hw⟩

private theorem integral_reciprocal_law (μ : Measure ℝ) [IsFiniteMeasure μ] [NeZero μ] (h : ℝ → ℝ) (hm : Measurable h) :
    (∫ w, h w ∂μ) = μ.real univ * (∫ x, h x⁻¹ ∂reciprocalLaw μ) := by
  have hpos : 0 < μ.real univ :=
    ENNReal.toReal_pos (NeZero.ne (μ univ)) (measure_ne_top _ _)
  unfold reciprocalLaw
  have hhm : Measurable (fun x : ℝ => h x⁻¹) := hm.comp measurable_inv
  rw [integral_map measurable_inv.aemeasurable hhm.aestronglyMeasurable]
  simp only [inv_inv, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
  change (∫ w, h w ∂μ) = μ.real univ * ((μ.real univ)⁻¹ * ∫ w, h w ∂μ)
  rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]

private theorem reciprocal_cap_iff (μ : Measure ℝ) [IsFiniteMeasure μ]
    (h : ℝ → ℝ) (hm : Measurable h) (Δ : ℝ≥0) :
    (∀ᵐ x ∂reciprocalLaw μ, |h x⁻¹| ≤ Δ) ↔ ∀ᵐ w ∂μ, |h w| ≤ Δ := by
  let ν : Measure ℝ := (μ univ)⁻¹ • μ
  have hmeasure : Measurable (fun x : ℝ => |h x⁻¹|) := continuous_abs.measurable.comp (hm.comp measurable_inv)
  have he := ae_map_iff (μ := ν) measurable_inv.aemeasurable
    (measurableSet_le hmeasure measurable_const (f := fun x : ℝ => |h x⁻¹|)
      (g := fun _ : ℝ => (Δ : ℝ)))
  have hh : (μ univ)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)
  change (∀ᵐ x ∂ν.map (fun w : ℝ => w⁻¹), |h x⁻¹| ≤ Δ) ↔ _
  rw [he]
  simp only [inv_inv]
  exact Measure.ae_ennreal_smul_measure_iff hh

private theorem mass_bounds (μ : Measure ℝ) [IsFiniteMeasure μ] (h : ℝ → ℝ)
    (hm : Measurable h) (Δ : ℝ≥0) (hb : ∀ᵐ w ∂μ, |h w| ≤ Δ) :
    let p := ∫ w, max (h w) 0 ∂μ
    let n := ∫ w, max (-h w) 0 ∂μ
    0 ≤ p ∧ 0 ≤ n ∧ p + n ≤ (Δ : ℝ)*μ.real univ ∧
      p-n = ∫ w, h w ∂μ := by
  have hi : Integrable h μ := Integrable.of_bound hm.aestronglyMeasurable Δ
    (by simpa only [Real.norm_eq_abs] using hb)
  have hp : Integrable (fun w => max (h w) 0) μ := hi.sup (integrable_const 0)
  have hn : Integrable (fun w => max (-h w) 0) μ := hi.neg.sup (integrable_const 0)
  refine ⟨integral_nonneg (fun _ => le_max_right ..),
    integral_nonneg (fun _ => le_max_right ..), ?_, ?_⟩
  · rw [← integral_add hp hn]
    have heq (x : ℝ) : max x 0 + max (-x) 0 = |x| := by
      rcases le_total 0 x with h | h
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), add_zero, abs_of_nonneg h]
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_add, abs_of_nonpos h]
    simp_rw [heq]
    have hMono := integral_mono_ae hi.abs (integrable_const (Δ : ℝ)) hb
    simpa only [integral_const, smul_eq_mul, mul_comm] using hMono
  · rw [← integral_sub hp hn]
    have hs (w : ℝ) : max (h w) 0 - max (-h w) 0 = h w := by
      simpa only [posPart_def, negPart_def] using posPart_sub_negPart (h w)
    simp only [hs]

private theorem compare_integrals (μ : Measure ℝ) [IsFiniteMeasure μ] [NeZero μ]
    (h : ℝ → ℝ) (hm : Measurable h) :
    (∫ w, h w ∂μ) = μ.real univ * (∫ x, h x⁻¹ ∂reciprocalLaw μ) ∧
    (∫ w, max (h w) 0 ∂μ) = μ.real univ * (∫ x, max (h x⁻¹) 0 ∂reciprocalLaw μ) ∧
    (∫ w, max (-h w) 0 ∂μ) = μ.real univ * (∫ x, max (-h x⁻¹) 0 ∂reciprocalLaw μ) ∧
    (∫ w, w⁻¹ * h w ∂μ) = μ.real univ * (∫ x, x * h x⁻¹ ∂reciprocalLaw μ) := by
  refine ⟨integral_reciprocal_law μ h hm,
    integral_reciprocal_law μ _ (hm.max measurable_const),
    integral_reciprocal_law μ _ (hm.neg.max measurable_const), ?_⟩
  simpa only [inv_inv] using integral_reciprocal_law μ (fun w => w⁻¹ * h w) (measurable_inv.mul hm)

private theorem positive_capacity_interval (μ : Measure ℝ) [IsFiniteMeasure μ] [NeZero μ] (Δ : ℝ≥0)
    {b d Mplus Mminus : ℝ} (hb : 0 < b) (hs : ∀ᵐ w ∂μ, b ≤ w)
    (hΔ : 0 < (Δ : ℝ)) (hMplus : 0 ≤ Mplus) (hMminus : 0 ≤ Mminus)
    (hd : |d| ≤ (Δ : ℝ)*μ.real univ) (hdplus : d ≤ Mplus) (hdminus : -d ≤ Mminus) :
    let C := (Δ : ℝ)*μ.real univ
    let p := min Mplus (min (Mminus+d) ((C+d)/2))
    let n := p-d
    let q := (reciprocalLaw μ).quantile
    let lower := C * ((∫ t in Ioo 0 (p/C), q t) - ∫ t in Ioo (1-n/C) 1, q t)
    let upper := C * ((∫ t in Ioo (1-p/C) 1, q t) - ∫ t in Ioo 0 (n/C), q t)
    ∀ r : ℝ, r ∈ Icc lower upper ↔
      ∃ h : ℝ → ℝ, Measurable h ∧ (∀ᵐ w ∂μ, |h w| ≤ Δ) ∧
        (∫ w, h w ∂μ) = d ∧
        (∫ w, max (h w) 0 ∂μ) ≤ Mplus ∧
        (∫ w, max (-h w) 0 ∂μ) ≤ Mminus ∧
        (∫ w, w⁻¹ * h w ∂μ) = r := by
  let m := μ.real univ
  have hm : 0 < m := ENNReal.toReal_pos (NeZero.ne (μ univ)) (measure_ne_top _ _)
  let C := (Δ : ℝ)*m
  have hC : 0 < C := mul_pos hΔ hm
  let p := min Mplus (min (Mminus+d) ((C+d)/2))
  let n := p-d
  let ν := reciprocalLaw μ
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff measurable_inv.aemeasurable).mpr inferInstance
  have hnoms := nominal_masses hMplus hMminus hd hdplus hdminus
  change p ∈ Icc 0 Mplus ∧ n ∈ Icc 0 Mminus ∧ p+n ≤ C ∧ _ at hnoms
  obtain ⟨hp, hn, hsum, hmax⟩ := hnoms
  have hpart₁ : 0 ≤ p/C := div_nonneg hp.1 hC.le
  have hpart₂ : 0 ≤ n/C := div_nonneg hn.1 hC.le
  have hparts : p/C+n/C ≤ 1 := by rw [← add_div]; exact (div_le_one hC).mpr hsum
  have hrank := rank_moment_iff ν Δ (inv_nonneg.mpr hb.le)
    (reciprocal_law_support μ hb hs) hpart₁ hpart₂ hparts
  let lower := (Δ : ℝ)*((∫ t in Ioo 0 (p/C), ν.quantile t) -
    ∫ t in Ioo (1-n/C) 1, ν.quantile t)
  let upper := (Δ : ℝ)*((∫ t in Ioo (1-p/C) 1, ν.quantile t) -
    ∫ t in Ioo 0 (n/C), ν.quantile t)
  have hnorm (z : ℝ) : m*((Δ : ℝ)*(z/C)) = z := by
    dsimp [C]
    field_simp [hm.ne',hΔ.ne']
  have hdmean : m*((Δ : ℝ)*(p/C-n/C)) = d := by
    rw [mul_sub, mul_sub, hnorm, hnorm]
    dsimp [n]
    ring
  change ∀ r : ℝ, r ∈ Icc _ _ ↔ _
  intro r
  have hlo : C*((∫ t in Ioo 0 (p/C), ν.quantile t) -
    ∫ t in Ioo (1-n/C) 1, ν.quantile t) = m*lower := by dsimp [C,lower]; ring
  have hup : C*((∫ t in Ioo (1-p/C) 1, ν.quantile t) -
    ∫ t in Ioo 0 (n/C), ν.quantile t) = m*upper := by dsimp [C,upper]; ring
  change r ∈ Icc (C*((∫ t in Ioo 0 (p/C), ν.quantile t) -
    ∫ t in Ioo (1-n/C) 1, ν.quantile t))
    (C*((∫ t in Ioo (1-p/C) 1, ν.quantile t) - ∫ t in Ioo 0 (n/C), ν.quantile t)) ↔ _
  rw [hlo, hup]
  have hinterval : r ∈ Icc (m*lower) (m*upper) ↔ r/m ∈ Icc lower upper := by
    unfold Membership.mem
    change m*lower ≤ r ∧ r ≤ m*upper ↔ lower ≤ r/m ∧ r/m ≤ upper
    rw [le_div_iff₀ hm, div_le_iff₀ hm]
    simp only [mul_comm]
  rw [hinterval, hrank]
  constructor
  · rintro ⟨k, hkm, hkb, hkmean, hkpos, hkneg, hkR⟩
    let h : ℝ → ℝ := fun w => k w⁻¹
    have hhm : Measurable h := hkm.comp measurable_inv
    have hcap : ∀ᵐ w ∂μ, |h w| ≤ Δ :=
      (reciprocal_cap_iff μ h hhm Δ).mp (by simpa only [h, inv_inv] using hkb)
    obtain ⟨hmn, hp', hn', hr⟩ := compare_integrals μ h hhm
    simp only [h, inv_inv] at hmn hp' hn' hr
    refine ⟨h, hhm, hcap, ?_, ?_, ?_, ?_⟩
    · rw [hmn, hkmean, hdmean]
    · rw [hp']
      exact (mul_le_mul_of_nonneg_left hkpos hm.le).trans (by rw [hnorm]; exact hp.2)
    · rw [hn']
      exact (mul_le_mul_of_nonneg_left hkneg hm.le).trans (by rw [hnorm]; exact hn.2)
    · rw [hr, hkR, mul_comm m, div_mul_cancel₀ _ hm.ne']
  · rintro ⟨h, hhm, hcap, hmean, hp', hn', hR⟩
    let k : ℝ → ℝ := fun x => h x⁻¹
    have hkm : Measurable k := hhm.comp measurable_inv
    have hkb : ∀ᵐ x ∂ν, |k x| ≤ Δ := (reciprocal_cap_iff μ h hhm Δ).mpr hcap
    obtain ⟨hpos0, hneg0, htotal, hnet⟩ := mass_bounds μ h hhm Δ hcap
    have hmax' := hmax _ _ hp' hn' htotal (hnet.trans hmean)
    obtain ⟨hmn, hpartP, hpartN, hmom⟩ := compare_integrals μ h hhm
    refine ⟨k, hkm, hkb, ?_, ?_, ?_, ?_⟩
    · apply (mul_left_cancel₀ hm.ne')
      rw [← hmn, hmean, hdmean]
    · apply (le_of_mul_le_mul_left · hm)
      rw [← hpartP, hnorm]
      exact hmax'.1
    · apply (le_of_mul_le_mul_left · hm)
      rw [← hpartN, hnorm]
      exact hmax'.2
    · apply (mul_left_cancel₀ hm.ne')
      rw [← hmom, hR, mul_comm m, div_mul_cancel₀ _ hm.ne']

/-- Upper endpoint of the admissible reciprocal-moment interval. -/
noncomputable def momentEndpoint (μ : Measure ℝ) (Δ : ℝ≥0)
    (d positiveBudget negativeBudget : ℝ) : ℝ :=
  let C := (Δ : ℝ)*μ.real univ
  let p := min positiveBudget (min (negativeBudget+d) ((C+d)/2))
  let n := p-d
  C*((∫ t in Ioo (1-p/C) 1, (reciprocalLaw μ).quantile t) -
    ∫ t in Ioo 0 (n/C), (reciprocalLaw μ).quantile t)

/-- Two budget constraints and the quantile endpoints characterize attainable reciprocal moments. -/
theorem reciprocal_moment_iff (μ : Measure ℝ) [IsFiniteMeasure μ] (Δ : ℝ≥0) {b d pos neg : ℝ}
    (hb : 0 < b) (hs : ∀ᵐ w ∂μ, b ≤ w) (hp : 0 ≤ pos) (hn : 0 ≤ neg) (r : ℝ) :
    (∃ h : ℝ → ℝ, Measurable h ∧ (∀ᵐ w ∂μ, |h w| ≤ Δ) ∧
        (∫ w, h w ∂μ) = d ∧ (∫ w, max (h w) 0 ∂μ) ≤ pos ∧
        (∫ w, max (-h w) 0 ∂μ) ≤ neg ∧ (∫ w, w⁻¹*h w ∂μ) = r) ↔
      (|d| ≤ (Δ : ℝ)*μ.real univ ∧ d ≤ pos ∧ -d ≤ neg) ∧
        r ∈ Icc (-momentEndpoint μ Δ (-d) neg pos) (momentEndpoint μ Δ d pos neg) := by
  have feasible (h : ℝ → ℝ) (hm : Measurable h) (hc : ∀ᵐ w ∂μ, |h w| ≤ Δ)
      (hd : (∫ w, h w ∂μ) = d) (hpos : (∫ w, max (h w) 0 ∂μ) ≤ pos)
      (hneg : (∫ w, max (-h w) 0 ∂μ) ≤ neg) :
      |d| ≤ (Δ : ℝ)*μ.real univ ∧ d ≤ pos ∧ -d ≤ neg := by
    obtain ⟨hp0, hn0, hsum, hnet⟩ := mass_bounds μ h hm Δ hc
    rw [hd] at hnet
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have buildZero (hd : d=0) (hr : r=0) :
      ∃ h : ℝ → ℝ, Measurable h ∧ (∀ᵐ w ∂μ, |h w| ≤ Δ) ∧
        (∫ w, h w ∂μ) = d ∧ (∫ w, max (h w) 0 ∂μ) ≤ pos ∧
        (∫ w, max (-h w) 0 ∂μ) ≤ neg ∧ (∫ w, w⁻¹*h w ∂μ) = r := by
    refine ⟨0, measurable_const, Eventually.of_forall (fun _ => by simp), ?_, ?_, ?_, ?_⟩
    · simp [hd]
    · simpa using hp
    · simpa using hn
    · simp [hr]
  by_cases hμ : μ = 0
  · subst μ
    simp only [momentEndpoint, Measure.real, Measure.coe_zero, Pi.zero_apply, ENNReal.toReal_zero, mul_zero, zero_mul,
      neg_zero, mem_Icc]
    constructor
    · rintro ⟨h, _, _, hd, _, _, hr⟩
      simp only [integral_zero_measure] at hd hr
      simp [← hd, ← hr, hp, hn]
    · rintro ⟨⟨hd, _, _⟩, hlo, hhi⟩
      exact buildZero (abs_eq_zero.mp (le_antisymm hd (abs_nonneg _))) (le_antisymm hhi hlo)
  by_cases hΔ : Δ = 0
  · subst Δ
    simp only [momentEndpoint, NNReal.coe_zero, zero_mul, neg_zero, mem_Icc]
    constructor
    · rintro ⟨h, hm, hc, hd, hpos, hneg, hr⟩
      have hz : h =ᵐ[μ] 0 := hc.mono fun w hw => abs_eq_zero.mp (le_antisymm hw (abs_nonneg _))
      have hr0 : (∫ w, w⁻¹*h w ∂μ)=0 := integral_eq_zero_of_ae
        (hz.mono fun w hw => by simp only [hw, Pi.zero_apply, mul_zero])
      exact ⟨by simpa using feasible h hm hc hd hpos hneg,
        by rw [← hr, hr0], by rw [← hr, hr0]⟩
    · rintro ⟨⟨hd, _, _⟩, hlo, hhi⟩
      exact buildZero (abs_eq_zero.mp (le_antisymm hd (abs_nonneg _))) (le_antisymm hhi hlo)
  have : NeZero μ := ⟨hμ⟩
  have hΔpos : 0 < (Δ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hΔ)
  have interval (hF : |d| ≤ (Δ : ℝ)*μ.real univ ∧ d ≤ pos ∧ -d ≤ neg) :=
    positive_capacity_interval μ Δ hb hs hΔpos hp hn hF.1 hF.2.1 hF.2.2 r
  have hendpoint : -(momentEndpoint μ Δ (-d) neg pos) =
      (Δ : ℝ)*μ.real univ *
        ((∫ t in Ioo 0
            (min pos (min (neg+d) (((Δ : ℝ)*μ.real univ+d)/2)) /
            ((Δ : ℝ)*μ.real univ)), (reciprocalLaw μ).quantile t) -
         ∫ t in Ioo
            (1-(min pos (min (neg+d) (((Δ : ℝ)*μ.real univ+d)/2))-d) /
            ((Δ : ℝ)*μ.real univ)) 1, (reciprocalLaw μ).quantile t) := by
    let C := (Δ : ℝ)*μ.real univ
    have hswap : min neg (min (pos-d) ((C-d)/2)) = min pos (min (neg+d) ((C+d)/2))-d := by
      rw [← min_sub_sub_right, ← min_sub_sub_right]
      have heq : (C+d)/2-d = (C-d)/2 := by ring
      rw [heq, add_sub_cancel_right]
      exact min_left_comm ..
    have h₁ : min neg (min (pos+ -d) ((C+ -d)/2)) =
        min pos (min (neg+d) ((C+d)/2))-d := by simpa only [sub_eq_add_neg] using hswap
    unfold momentEndpoint
    dsimp
    change -(C*((∫ t in Ioo (1-(min neg (min (pos+ -d) ((C+ -d)/2)))/C) 1,
      (reciprocalLaw μ).quantile t) -
      ∫ t in Ioo 0 ((min neg (min (pos+ -d) ((C+ -d)/2)) - -d)/C),
        (reciprocalLaw μ).quantile t)) = _
    rw [h₁, sub_neg_eq_add, sub_add_cancel]
    ring
  rw [hendpoint]
  constructor
  · intro H
    obtain ⟨h, hm, hc, hd, hpos, hneg, hr⟩ := H
    have hF := feasible h hm hc hd hpos hneg
    exact ⟨hF, (interval hF).mpr ⟨h, hm, hc, hd, hpos, hneg, hr⟩⟩
  · rintro ⟨hF, hr⟩
    exact (interval hF).mp hr

private theorem endpoint_abs (x y : ℝ) : max |x + y| |x - y| = |x| + |y| := by
  refine le_antisymm (max_le (abs_add_le x y) ?_) ?_
  · simpa only [sub_eq_add_neg, abs_neg] using abs_add_le x (-y)
  · rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
    · calc
        |x| + |y| = |x+y| := by rw [abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonneg (add_nonneg hx hy)]
        _ ≤ max |x+y| |x-y| := le_max_left _ _
    · calc
        |x| + |y| = |x-y| := by
          rw [abs_of_nonneg hx, abs_of_nonpos hy, abs_of_nonneg (sub_nonneg.mpr (hy.trans hx))]
          ring
        _ ≤ max |x+y| |x-y| := le_max_right _ _
    · have hxy : x - y ≤ 0 := sub_nonpos.mpr (hx.trans hy)
      rw [abs_of_nonpos hx, abs_of_nonneg hy]
      calc
        -x + y = |x - y| := by rw [abs_of_nonpos hxy]; ring
        _ ≤ max |x+y| |x-y| := le_max_right _ _
    · rw [abs_of_nonpos hx, abs_of_nonpos hy]
      calc
        -x + -y = |x + y| := by rw [abs_of_nonpos (add_nonpos hx hy)]; ring
        _ ≤ max |x+y| |x-y| := le_max_left _ _

private theorem endpoint_optimum {a b d lower upper : ℝ} (ha : 0 < a) (hab : a < b) (hlu : lower ≤ upper) :
    let r₀ := 2 * d / (a+b)
    let r₁ := min upper (max lower r₀)
    r₁ ∈ Icc lower upper ∧
      ∀ r ∈ Icc lower upper, max |d-a*r₁| |d-b*r₁| + a * |r-r₁| ≤ max |d-a*r| |d-b*r| := by
  let c := (a+b)/2
  let e := (b-a)/2
  have hc : 0 < c := by dsimp [c]; linarith
  have he : 0 ≤ e := by dsimp [e]; linarith
  have hce : c-e = a := by dsimp [c,e]; ring
  have hmid : ∀ r : ℝ, max |d-a*r| |d-b*r| = |d-c*r| + e*|r| := by
    intro r
    have h₁ : d-a*r = (d-c*r)+e*r := by dsimp [c,e]; ring
    have h₂ : d-b*r = (d-c*r)-e*r := by dsimp [c,e]; ring
    rw [h₁, h₂, endpoint_abs, abs_mul, abs_of_nonneg he]
  let r₀ := 2*d/(a+b)
  let r₁ := min upper (max lower r₀)
  change r₁ ∈ Icc lower upper ∧ _
  have hcenter : c*r₀=d := by
    dsimp [c,r₀]
    have hsum : a+b ≠ 0 := by linarith
    field_simp
  have left {r s : ℝ} (hrs : r ≤ s) (hs : s ≤ r₀) :
      |d-c*s|+e*|s| + a*(s-r) ≤ |d-c*r|+e*|r| := by
    rw [abs_of_nonneg (sub_nonneg.mpr (hcenter ▸ mul_le_mul_of_nonneg_left hs hc.le)),
      abs_of_nonneg (sub_nonneg.mpr (hcenter ▸ mul_le_mul_of_nonneg_left (hrs.trans hs) hc.le))]
    have ht : |s| ≤ |r|+(s-r) := by
      calc
        |s| = |r + (s-r)| := by congr 1; ring
        _ ≤ |r|+|s-r| := abs_add_le _ _
        _ = |r|+(s-r) := by rw [abs_of_nonneg (sub_nonneg.mpr hrs)]
    have hte := mul_le_mul_of_nonneg_left ht he
    rw [← hce]
    nlinarith only [hte]
  have right {r s : ℝ} (hr : r₀ ≤ r) (hrs : r ≤ s) :
      |d-c*r|+e*|r| + a*(s-r) ≤ |d-c*s|+e*|s| := by
    rw [abs_of_nonpos (sub_nonpos.mpr (hcenter ▸ mul_le_mul_of_nonneg_left hr hc.le)),
      abs_of_nonpos (sub_nonpos.mpr (hcenter ▸ mul_le_mul_of_nonneg_left (hr.trans hrs) hc.le))]
    have ht : |r| ≤ |s|+(s-r) := by
      calc
        |r| = |s + (r-s)| := by congr 1; ring
        _ ≤ |s|+|r-s| := abs_add_le _ _
        _ = |s|+(s-r) := by rw [abs_of_nonpos (sub_nonpos.mpr hrs)]; ring
    have hte := mul_le_mul_of_nonneg_left ht he
    rw [← hce]
    nlinarith only [hte]
  refine ⟨⟨le_min hlu (le_max_left ..), min_le_left ..⟩, ?_⟩
  intro r hr
  change max |d-a*r₁| |d-b*r₁| + a*|r-r₁| ≤ max |d-a*r| |d-b*r|
  rw [hmid, hmid]
  rcases le_total r₁ r with h | h
  · by_cases hlo : upper ≤ r₀
    · have heq : r₁ = upper := min_eq_left (hlo.trans (le_max_right ..))
      rw [heq] at h ⊢
      simp [le_antisymm hr.2 h]
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact right (le_min (le_of_not_ge hlo) (le_max_right ..)) h
  · by_cases hup : r₀ ≤ lower
    · have heq : r₁ = lower := by simp [r₁, max_eq_left hup, min_eq_right hlu]
      rw [heq] at h ⊢
      simp [le_antisymm h hr.1]
    · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
      exact left h ((min_le_right ..).trans (max_le (le_of_not_ge hup) le_rfl))

/-- Contribution of a signed profile to the first-transition survival readout. -/
noncomputable def correction (μ : Measure ℝ) (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ w, h w * max (1-t/w) 0 ∂μ

private theorem correction_eq_affine (μ : Measure ℝ) [IsFiniteMeasure μ] {b t : ℝ}
    (hb : 0 < b) (ht : t ≤ b) (hs : ∀ᵐ w ∂μ, b ≤ w)
    (h : ℝ → ℝ) (hm : Measurable h) (Δ : ℝ≥0) (hc : ∀ᵐ w ∂μ, |h w| ≤ Δ) :
    correction μ h t = (∫ w, h w ∂μ) - t*(∫ w, w⁻¹*h w ∂μ) := by
  have hi : Integrable h μ := Integrable.of_bound hm.aestronglyMeasurable Δ
    (by simpa only [Real.norm_eq_abs] using hc)
  have hinv : ∀ᵐ w ∂μ, ‖w⁻¹‖ ≤ b⁻¹ := by
    filter_upwards [hs] with w hw
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (hb.le.trans hw))]
    exact (inv_le_inv₀ (hb.trans_le hw) hb).mpr hw
  have hI := hi.bdd_mul measurable_inv.aestronglyMeasurable hinv
  rw [← integral_const_mul, ← integral_sub hi (hI.const_mul t)]
  apply integral_congr_ae
  filter_upwards [hs] with w hw
  have hw0 := hb.trans_le hw
  have ht' : t / w ≤ 1 := (div_le_one hw0).mpr (ht.trans hw)
  rw [max_eq_left (sub_nonneg.mpr ht'), div_eq_mul_inv]
  ring

private theorem affine_abs_le_endpoints {a b d r t : ℝ} (hab : a < b) (ht : t ∈ Icc a b) :
    |d-t*r| ≤ max |d-a*r| |d-b*r| := by
  let θ := (t-a)/(b-a)
  have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr hab.le)
  have hθ1 : θ ≤ 1 := (div_le_one (sub_pos.mpr hab)).mpr (by linarith [ht.2])
  have htEq : (1-θ)*a+θ*b=t := by
    dsimp [θ]
    field_simp [sub_ne_zero.mpr hab.ne']
    ring
  have hlin : d-t*r = (1-θ)*(d-a*r)+θ*(d-b*r) := by rw [← htEq]; ring
  rw [hlin]
  calc
    _ ≤ |(1-θ)*(d-a*r)| + |θ*(d-b*r)| := abs_add_le _ _
    _ = (1-θ)*|d-a*r| + θ*|d-b*r| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hθ1), abs_of_nonneg hθ0]
    _ ≤ (1-θ)*max |d-a*r| |d-b*r| + θ*max |d-a*r| |d-b*r| := add_le_add
      (mul_le_mul_of_nonneg_left (le_max_left ..) (sub_nonneg.mpr hθ1))
      (mul_le_mul_of_nonneg_left (le_max_right ..) hθ0)
    _ = _ := by ring

private theorem constant_feasible (μ : Measure ℝ) [IsFiniteMeasure μ] (Δ : ℝ≥0)
    {d pos neg : ℝ} (hp : 0 ≤ pos) (hn : 0 ≤ neg)
    (hF : |d| ≤ (Δ : ℝ)*μ.real univ ∧ d ≤ pos ∧ -d ≤ neg) :
    ∃ h : ℝ → ℝ, Measurable h ∧ (∀ᵐ w ∂μ, |h w| ≤ Δ) ∧
      (∫ w, h w ∂μ) = d ∧ (∫ w, max (h w) 0 ∂μ) ≤ pos ∧
      (∫ w, max (-h w) 0 ∂μ) ≤ neg := by
  let m := μ.real univ
  have hm0 : 0 ≤ m := measureReal_nonneg
  by_cases hm : m=0
  · have hd : d=0 := abs_eq_zero.mp (le_antisymm
      (by simpa only [← show m = μ.real univ from rfl, hm, mul_zero] using hF.1) (abs_nonneg _))
    exact ⟨0, measurable_const, Eventually.of_forall (fun _ => by simp),
      by simp [hd], by simpa using hp, by simpa using hn⟩
  have hmPos := lt_of_le_of_ne hm0 (Ne.symm hm)
  let c := d/m
  have hmean : m*c=d := by dsimp [c]; field_simp
  have hcap : |c| ≤ Δ := by
    rw [show c=d/m from rfl, abs_div, abs_of_pos hmPos]
    exact (div_le_iff₀ hmPos).mpr hF.1
  refine ⟨fun _ => c, measurable_const, Eventually.of_forall (fun _ => hcap), ?_, ?_, ?_⟩
  · rw [integral_const, smul_eq_mul]
    exact hmean
  · rw [integral_const, smul_eq_mul, mul_max_of_nonneg _ _ hm0, mul_zero, hmean]
    exact max_le hF.2.1 hp
  · rw [integral_const, smul_eq_mul, mul_max_of_nonneg _ _ hm0, mul_zero, mul_neg, hmean]
    exact max_le hF.2.2 hn

/-- The clipped balancing moment attains the least worst-case correction on the threshold window. -/
theorem exists_minimax_correction (μ : Measure ℝ) [IsFiniteMeasure μ] (Δ : ℝ≥0) {a b d pos neg : ℝ}
    (ha : 0 < a) (hab : a < b) (hs : ∀ᵐ w ∂μ, b ≤ w) (hp : 0 ≤ pos) (hn : 0 ≤ neg)
    (hF : |d| ≤ (Δ : ℝ)*μ.real univ ∧ d ≤ pos ∧ -d ≤ neg) :
    let lower := -momentEndpoint μ Δ (-d) neg pos
    let upper := momentEndpoint μ Δ d pos neg
    let r := min upper (max lower (2*d/(a+b)))
    let err := max |d-a*r| |d-b*r|
    (∃ h : ℝ → ℝ, Measurable h ∧ (∀ᵐ w ∂μ, |h w| ≤ Δ) ∧
      (∫ w, h w ∂μ) = d ∧ (∫ w, max (h w) 0 ∂μ) ≤ pos ∧
      (∫ w, max (-h w) 0 ∂μ) ≤ neg ∧ (∫ w, w⁻¹*h w ∂μ) = r ∧
      (∀ t ∈ Icc a b, |correction μ h t| ≤ err) ∧
      ∃ t ∈ Icc a b, |correction μ h t| = err) ∧
    ∀ (h : ℝ → ℝ), Measurable h → (∀ᵐ w ∂μ, |h w| ≤ Δ) →
      (∫ w, h w ∂μ) = d → (∫ w, max (h w) 0 ∂μ) ≤ pos →
      (∫ w, max (-h w) 0 ∂μ) ≤ neg →
      ∃ t ∈ Icc a b, err + a * |(∫ w, w⁻¹ * h w ∂μ) - r| ≤ |correction μ h t| := by
  intro lower upper r err
  have hb := ha.trans hab
  obtain ⟨g, hgm, hgc, hgd, hgp, hgn⟩ := constant_feasible μ Δ hp hn hF
  have hgM := ((reciprocal_moment_iff μ Δ hb hs hp hn _).mp
    ⟨g,hgm,hgc,hgd,hgp,hgn,rfl⟩).2
  have hI : lower ≤ upper := hgM.1.trans hgM.2
  obtain ⟨hr, hopt⟩ := endpoint_optimum (d := d) ha hab hI
  have hR : r ∈ Icc lower upper := hr
  obtain ⟨h, hhm, hhc, hhd, hhp, hhn, hhR⟩ :=
    (reciprocal_moment_iff μ Δ hb hs hp hn r).mpr ⟨hF,hR⟩
  have win (f : ℝ → ℝ) (hf : Measurable f) (hc : ∀ᵐ w ∂μ, |f w| ≤ Δ)
      (hd : (∫ w, f w ∂μ) = d) {t : ℝ} (ht : t ≤ b) :
      correction μ f t = d-t*(∫ w, w⁻¹*f w ∂μ) := by
    rw [correction_eq_affine μ hb ht hs f hf Δ hc, hd]
  refine ⟨⟨h,hhm,hhc,hhd,hhp,hhn,hhR,?_,?_⟩,?_⟩
  · intro t ht
    rw [win h hhm hhc hhd ht.2, hhR]
    exact affine_abs_le_endpoints hab ht
  · by_cases hle : |d-a*r| ≤ |d-b*r|
    · exact ⟨b,⟨hab.le,le_rfl⟩,by rw [win h hhm hhc hhd le_rfl,hhR]; exact (max_eq_right hle).symm⟩
    · exact ⟨a,⟨le_rfl,hab.le⟩,by rw [win h hhm hhc hhd hab.le,hhR]; exact (max_eq_left (le_of_not_ge hle)).symm⟩
  · intro f hf hfc hfd hfp hfn
    let rf := ∫ w, w⁻¹*f w ∂μ
    have hfM := ((reciprocal_moment_iff μ Δ hb hs hp hn rf).mp
      ⟨f,hf,hfc,hfd,hfp,hfn,rfl⟩).2
    have h := hopt rf hfM
    by_cases hle : |d-a*rf| ≤ |d-b*rf|
    · exact ⟨b,⟨hab.le,le_rfl⟩,by rw [win f hf hfc hfd le_rfl]; rwa [max_eq_right hle] at h⟩
    · exact ⟨a,⟨le_rfl,hab.le⟩,by rw [win f hf hfc hfd hab.le]; rwa [max_eq_left (le_of_not_ge hle)] at h⟩

end CostTransport.ReciprocalMomentCorrection
