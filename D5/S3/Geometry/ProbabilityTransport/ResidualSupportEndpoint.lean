/- GID: D5/S3/Geometry/ProbabilityTransport/ResidualSupportEndpoint
   generality: I
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/ResidualSupportEndpoint
   mirror-E: none(waiver:noncomputational-measure-optimization)
   anchors: []
   utility: none
   digest: The endpoint atom determines positive-budget residual robustness on a bounded carrier. -/

import D5.S3.Geometry.ProbabilityTransport.CarrierResidualRobustness

/-! # Positive-budget residual robustness at a bounded support endpoint -/

namespace CostTransport.ResidualSupportEndpoint

open MeasureTheory Set
open scoped ENNReal

private theorem support_clamp (Q : Measure ℝ) {s q t : ℝ}
    (hSupport : ∀ᵐ w ∂Q, w ≤ s)
    (hTail : ∀ x < s, 0 < Q (Ioi x)) :
    (essSup (fun w => ENNReal.ofReal |max (w-t) 0 - max (w-q) 0|) Q).toReal =
      |min s t - min s q| := by
  let d (w : ℝ) := |max (w-t) 0 - max (w-q) 0|
  have hLip (x y : ℝ) : |d x - d y| ≤ 2 * |x-y| := by
    have h1 := abs_max_sub_max_le_abs (x-t) (y-t) (0 : ℝ)
    have h2 := abs_max_sub_max_le_abs (x-q) (y-q) (0 : ℝ)
    rw [show x-t-(y-t)=x-y by ring] at h1
    rw [show x-q-(y-q)=x-y by ring] at h2
    have hu := abs_abs_sub_abs_le_abs_sub (max (x-t) 0 - max (x-q) 0)
      (max (y-t) 0 - max (y-q) 0)
    unfold d
    refine hu.trans ?_
    rw [show max (x-t) 0 - max (x-q) 0 - (max (y-t) 0 - max (y-q) 0) =
      (max (x-t) 0 - max (y-t) 0) + (-(max (x-q) 0 - max (y-q) 0)) by ring]
    have hs := abs_add_le (max (x-t) 0 - max (y-t) 0) (-(max (x-q) 0 - max (y-q) 0))
    rw [abs_neg] at hs
    linarith
  have hMono (x y : ℝ) (hxy : x ≤ y) : d x ≤ d y := by
    rcases le_total q t with hqt | htq
    · have hh (w : ℝ) : d w = min (t-q) (max (w-q) 0) := by
        unfold d
        by_cases hw : w ≤ q
        · simp [max_eq_right (sub_nonpos.mpr hw),
            max_eq_right (sub_nonpos.mpr (hw.trans hqt)), min_eq_right (sub_nonneg.mpr hqt)]
        · by_cases hwt : w ≤ t
          · rw [max_eq_right (sub_nonpos.mpr hwt), max_eq_left (sub_nonneg.mpr (le_of_not_ge hw)),
              zero_sub, abs_neg, abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hw)),
              min_eq_right (sub_le_sub_right hwt q)]
          · rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge hwt)),
              max_eq_left (sub_nonneg.mpr (le_of_not_ge hw)),
              show w-t-(w-q)=-(t-q) by ring, abs_neg, abs_of_nonneg (sub_nonneg.mpr hqt)]
            exact (min_eq_left (sub_le_sub_right (le_of_not_ge hwt) q)).symm
      rw [hh x, hh y]
      exact min_le_min_left _ (max_le_max_right _ (sub_le_sub_right hxy _))
    · have hh (w : ℝ) : d w = min (q-t) (max (w-t) 0) := by
        unfold d
        by_cases hw : w ≤ t
        · simp [max_eq_right (sub_nonpos.mpr hw),
            max_eq_right (sub_nonpos.mpr (hw.trans htq)), min_eq_right (sub_nonneg.mpr htq)]
        · by_cases hwq : w ≤ q
          · rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge hw)), max_eq_right (sub_nonpos.mpr hwq),
              sub_zero, abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hw)),
              min_eq_right (sub_le_sub_right hwq t)]
          · rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge hw)),
              max_eq_left (sub_nonneg.mpr (le_of_not_ge hwq)),
              show w-t-(w-q)=q-t by ring, abs_of_nonneg (sub_nonneg.mpr htq),
              min_eq_left (sub_le_sub_right (le_of_not_ge hwq) t)]
      rw [hh x, hh y]
      exact min_le_min_left _ (max_le_max_right _ (sub_le_sub_right hxy _))
  have hUpper : essSup (fun w => ENNReal.ofReal (d w)) Q ≤ ENNReal.ofReal (d s) :=
    essSup_le_of_ae_le _ (hSupport.mono fun w hw => ENNReal.ofReal_le_ofReal (hMono w s hw))
  have hLower : ENNReal.ofReal (d s) ≤ essSup (fun w => ENNReal.ofReal (d w)) Q := by
    let M := essSup (fun w => ENNReal.ofReal (d w)) Q
    have hFinite : M ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hUpper
    by_contra! h
    have hGap : M.toReal < d s := by
      have hReal := (ENNReal.toReal_lt_toReal hFinite ENNReal.ofReal_ne_top).2 h
      have hd : 0 ≤ d s := abs_nonneg _
      rwa [ENNReal.toReal_ofReal hd] at hReal
    let x := s - (d s - M.toReal)/4
    have hx : x < s := by dsimp [x]; linarith
    have hSmall : M.toReal < d x := by
      have lip := hLip s x
      rw [abs_of_nonneg (sub_nonneg.mpr hx.le)] at lip
      have hv := (le_abs_self (d s - d x)).trans lip
      dsimp [x] at hv
      linarith
    have hNull : ∀ᵐ w ∂Q, ¬ x < w := by
      filter_upwards [ENNReal.ae_le_essSup (μ := Q) (fun w => ENNReal.ofReal (d w))] with w hw hgt
      have hReal := ENNReal.toReal_mono hFinite hw
      rw [ENNReal.toReal_ofReal (abs_nonneg _)] at hReal
      exact (not_le_of_gt hSmall) ((hMono x w hgt.le).trans hReal)
    have hZero : Q (Ioi x) = 0 := by simpa only [not_not, ← mem_Ioi, Set.ofPred_mem_eq] using (ae_iff.mp hNull)
    exact (ne_of_gt (hTail x hx)) hZero
  change (essSup (fun w => ENNReal.ofReal (d w)) Q).toReal = _
  rw [le_antisymm hUpper hLower, ENNReal.toReal_ofReal (abs_nonneg _)]
  have h (x : ℝ) : max (s-x) 0 = s - min s x := by
    rcases le_total s x with hh | hh
    · simp [min_eq_left hh, max_eq_right (sub_nonpos.mpr hh)]
    · simp [min_eq_right hh, max_eq_left (sub_nonneg.mpr hh)]
  rw [h t, h q]
  rw [show s - min s t - (s - min s q) = -(min s t - min s q) by ring, abs_neg]

open CostTransport.ReciprocalMomentCorrection (correction)
open CostTransport.InfiniteReciprocalSurvival (weighted bounded_first_moment)
open CostTransport.SignedResidualTailCheck (reciprocal_integrable)
open CostTransport.StopLossBandCrossing (oriented_band_formula band_sufficient band_minimizer_iff)
open CostTransport.CarrierResidualRobustness (stable_iff_essential_gap)

private theorem closed_tail_eq_atom (Q : Measure ℝ) (g : ℝ → ℝ)
    (hg : Integrable g Q) {c l r s : ℝ} (hc : 0 < c) (hQ : ∀ᵐ w ∂Q, c ≤ w)
    (hs : ∀ᵐ w ∂Q, w ∈ Ioo l r → 0 ≤ g w) (hHigh : Q (Ici r) = 0)
    (hls : l < s) (hsr : s ≤ r) (hSupport : ∀ᵐ w ∂Q, w ≤ s) :
    (weighted (Q.restrict (Ioo l r)) g).real (Ici s) = ∫ w in {s}, g w / w ∂Q := by
  have hrestrict : (Q.restrict (Ioo l r)).restrict (Ici s) = Q.restrict {s} := by
    rw [Measure.restrict_restrict measurableSet_Ici]
    rcases hsr.lt_or_eq with hlt | rfl
    · apply Measure.restrict_congr_set
      filter_upwards [hSupport] with w hw
      apply propext

      change (s ≤ w ∧ l < w ∧ w < r) ↔ w = s
      constructor
      · exact fun h => le_antisymm hw h.1
      · rintro rfl
        exact ⟨le_rfl, hls, hlt⟩
    · have hempty : Ici s ∩ Ioo l s = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        exact fun w hw => not_lt_of_ge hw.1 hw.2.2
      rw [hempty, Measure.restrict_empty, Measure.restrict_eq_zero.mpr]
      exact measure_mono_null (singleton_subset_iff.mpr (le_refl s)) hHigh
  have hNonneg : 0 ≤ᵐ[Q.restrict {s}] fun w => g w / w := by
    rw [← hrestrict]
    have hBand := ae_restrict_of_ae
      (ae_restrict_mem (μ := Q) (s := Ioo l r) measurableSet_Ioo) (s := Ici s)
    filter_upwards [hBand, ae_restrict_of_ae (ae_restrict_of_ae hs),
      ae_restrict_of_ae (ae_restrict_of_ae hQ)] with w hb hw hwc
    exact div_nonneg (hw hb) (hc.trans_le hwc).le
  rw [weighted, Measure.real, withDensity_apply _ measurableSet_Ici, hrestrict]
  exact (integral_eq_lintegral_of_nonneg_ae hNonneg
    (reciprocal_integrable Q g hg hc hQ).restrict.1).symm

/-- With no upper-ray mass and nonnegative density on the open band, every threshold
survives if the carrier lies at or below the band. Otherwise a positive budget preserves
a threshold exactly when it lies at or above the essential support endpoint and the budget
does not exceed the reciprocal-weighted mass of that endpoint. -/
theorem stable_iff_endpoint_atom (Q : Measure ℝ) [IsFiniteMeasure Q]
    (g : ℝ → ℝ) (hg : Integrable g Q) {c l q r s ρ : ℝ}
    (hc : 0 < c) (hcl : c ≤ l) (hQ : ∀ᵐ w ∂Q, c ≤ w) (hq : q ∈ Icc l r)
    (hs : ∀ᵐ w ∂Q, w ∈ Ioo l r → 0 ≤ g w) (hHigh : Q (Ici r) = 0)
    (hSupport : ∀ᵐ w ∂Q, w ≤ s)
    (hTail : ∀ x < s, 0 < Q (Ioi x)) (hρ : 0 < ρ) :
    (∀ e : ℝ → ℝ, Integrable e Q → (∫ w, |e w / w| ∂Q) ≤ ρ →
      IsMinOn (correction Q (g + e)) (Icc l r) q) ↔
    s ≤ l ∨ (s ≤ q ∧ ρ ≤ (∫ w in {s}, g w / w ∂Q)) := by
  have hsr : s ≤ r := by
    by_contra! h
    exact (ne_of_gt (hTail r h)) (measure_mono_null Ioi_subset_Ici_self hHigh)
  let μ := weighted (Q.restrict (Ioo l r)) g
  have hgi := reciprocal_integrable Q g hg hc hQ
  let : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal (hgi.restrict (s := Ioo l r)).2
  have hCarrier : ∀ᵐ w ∂μ, w ∈ Ioo l r :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem (μ := Q) measurableSet_Ioo)
  have hUpper : ∀ᵐ w ∂μ, w ≤ s :=
    (withDensity_absolutelyContinuous _ _).ae_le
      (ae_mono (Measure.restrict_le_self (s := Ioo l r)) hSupport)
  have hMoment := bounded_first_moment μ
    (hCarrier.mono fun _ hw => ⟨hc.trans_le (hcl.trans hw.1.le), hw.2.le⟩)
  have hZero : Q.restrict (Ici r) = 0 := Measure.restrict_eq_zero.mpr hHigh
  have hFormula (u : ℝ) (hu : u ∈ Icc l r) : correction Q g u = μ.stopLoss u := by
    rw [oriented_band_formula Q g hg hc hcl hQ hs hu, hZero]
    simp [μ]
  have hVanishing (u : ℝ) (hu : s ≤ u) : μ.stopLoss u = 0 := by
    unfold Measure.stopLoss
    rw [← integral_zero]
    apply integral_congr_ae
    filter_upwards [hUpper] with w hw
    simp [max_eq_right (sub_nonpos.mpr (hw.trans hu))]
  have hMono : Antitone μ.stopLoss := by
    intro x y hxy
    exact integral_mono (μ.stopLoss_integrable hMoment y) (μ.stopLoss_integrable hMoment x)
      (fun w => max_le_max_right 0 (sub_le_sub_left hxy w))
  rw [stable_iff_essential_gap Q g hg hc hcl hQ hq hρ.le]
  simp_rw [support_clamp Q hSupport hTail]
  constructor
  · intro h
    rcases le_or_gt s l with hsl | hls
    · exact Or.inl hsl
    · right
      have hsq : s ≤ q := by
        by_contra! hqs
        let t := (q+s)/2
        have hqt : q < t := by dsimp [t]; linarith
        have hts : t < s := by dsimp [t]; linarith
        have ht : t ∈ Icc l r := ⟨hq.1.trans hqt.le, hts.le.trans hsr⟩
        have hh := h t ht
        rw [min_eq_right hts.le, min_eq_right hqs.le, abs_of_nonneg (sub_nonneg.mpr hqt.le),
          hFormula _ ht, hFormula _ hq] at hh
        have hd := hMono hqt.le
        exact (not_le_of_gt (mul_pos hρ (sub_pos.mpr hqt))) (hh.trans (sub_nonpos.mpr hd))
      refine ⟨hsq, ?_⟩
      have hmin : IsMinOn (fun t => μ.stopLoss t + ρ*t) (Icc l s) s := by
        intro t ht
        have htr : t ∈ Icc l r := ⟨ht.1, ht.2.trans hsr⟩
        have hh := h t htr
        rw [min_eq_right ht.2, min_eq_left hsq, abs_of_nonpos (sub_nonpos.mpr ht.2),
          hFormula _ htr, hFormula _ hq, hVanishing q hsq] at hh
        change μ.stopLoss s + ρ*s ≤ μ.stopLoss t + ρ*t
        rw [hVanishing s le_rfl]
        linarith
      rw [← closed_tail_eq_atom Q g hg hc hQ hs hHigh hls hsr hSupport]
      exact ((band_minimizer_iff μ hMoment
        (right_mem_Icc.mpr hls.le)).mp hmin).2.resolve_left hls.ne'
  · intro h t ht
    rcases h with hsl | ⟨hsq, hb⟩
    · have hst : s ≤ t := hsl.trans ht.1
      have hsq : s ≤ q := hsl.trans hq.1
      rw [min_eq_left hst, min_eq_left hsq, hFormula _ ht, hFormula _ hq,
        hVanishing t hst, hVanishing q hsq]
      simp
    · rw [min_eq_left hsq, hFormula _ ht, hFormula _ hq, hVanishing q hsq]
      rcases le_or_gt s t with hst | hts
      · rw [min_eq_left hst, hVanishing t hst]
        simp
      · rw [← closed_tail_eq_atom Q g hg hc hQ hs hHigh
          (ht.1.trans_lt hts) hsr hSupport] at hb
        have hmin : IsMinOn (fun t => μ.stopLoss t + ρ*t) (Icc l s) s :=
          band_sufficient μ hMoment (right_mem_Icc.mpr (ht.1.trans hts.le))
            ⟨Or.inl rfl, Or.inr hb⟩
        have hh : μ.stopLoss s + ρ*s ≤ μ.stopLoss t + ρ*t := hmin ⟨ht.1, hts.le⟩
        rw [hVanishing s le_rfl] at hh
        rw [min_eq_right hts.le, abs_of_nonpos (sub_nonpos.mpr hts.le)]
        linarith

end CostTransport.ResidualSupportEndpoint
