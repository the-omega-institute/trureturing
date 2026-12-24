/- GID: D5/S3/Geometry/ProbabilityTransport/OrdinaryMassRobustness
   generality: I
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/OrdinaryMassRobustness
   mirror-E: none(waiver:noncomputational-measure-optimization)
   anchors: []
   utility: none
   digest: Ordinary-mass conserving errors give an exact intersection test for the admissible slopes. -/

import D5.S3.Geometry.ProbabilityTransport.CarrierResidualRobustness

/-! # Residual robustness under ordinary mass conservation -/

namespace CostTransport.OrdinaryMassRobustness

open MeasureTheory Set Filter

private theorem ae_interval_has_common_point {Q : Measure ℝ} [NeZero Q]
    (a b : ℝ → ℝ) {B : ℝ} (ha : ∀ᵐ w ∂Q, |a w| ≤ B) (hb : ∀ᵐ w ∂Q, |b w| ≤ B) :
    (∃ pivot : ℝ, ∀ᵐ w ∂Q, a w ≤ pivot ∧ pivot ≤ b w) ↔ essSup a Q ≤ essInf b Q := by
  have hal := ha.mono fun _ h => (abs_le.mp h).1
  have hau := ha.mono fun _ h => (abs_le.mp h).2
  have hbl := hb.mono fun _ h => (abs_le.mp h).1
  have hbu := hb.mono fun _ h => (abs_le.mp h).2
  constructor
  · rintro ⟨pivot, h⟩
    exact (essSup_le_of_ae_le pivot (h.mono fun _ hw => hw.1)
      (isCoboundedUnder_le_of_eventually_le _ hal)).trans
      (le_essInf_of_ae_le pivot (h.mono fun _ hw => hw.2)
        (isCoboundedUnder_ge_of_eventually_le _ hbu))
  · intro h
    refine ⟨essSup a Q, ?_⟩
    filter_upwards [ae_le_essSup (isBoundedUnder_of_eventually_le hau),
      ae_essInf_le (isBoundedUnder_of_eventually_ge hbl)] with w hw hw'
    exact ⟨hw, h.trans hw'⟩

private theorem interval_iff_abs {w f d pivot : ℝ} (hw : 0 < w) :
    (f - d) / w ≤ pivot ∧ pivot ≤ (f + d) / w ↔ |f - pivot*w| ≤ d := by
  rw [div_le_iff₀ hw, le_div_iff₀ hw, abs_le]
  constructor
  · rintro ⟨hl, hu⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hl, hu⟩
    exact ⟨by linarith, by linarith⟩

open scoped ENNReal

private theorem mass_one_above (Q : Measure ℝ) [IsFiniteMeasure Q]
    (a : ℝ → ℝ) (ha : Integrable a Q) (hm : Measurable a) {p : ℝ}
    (hMass : 0 < Q {w | p < a w}) :
    ∃ u : ℝ → ℝ, Integrable u Q ∧ (∀ w, 0 ≤ u w) ∧
      (∫ w, u w ∂Q) = 1 ∧ Integrable (fun w => u w * a w) Q ∧
      p < ∫ w, u w * a w ∂Q := by
  let A := {w | p < a w}
  let k := (Q.real A)⁻¹
  let u := A.indicator (fun _ : ℝ => k)
  have hA : MeasurableSet A := measurableSet_lt measurable_const hm
  have hReal : 0 < Q.real A := ENNReal.toReal_pos hMass.ne' (measure_ne_top Q A)
  have hk : 0 < k := inv_pos.mpr hReal
  have huI : Integrable u Q := (integrable_const _).indicator hA
  have huF : (fun w => u w * a w) = A.indicator (fun w => k * a w) := by
    ext w
    by_cases hw : w ∈ A <;> simp [u, hw]
  refine ⟨u, huI, fun w => ?_, ?_, ?_, ?_⟩
  · by_cases hw : w ∈ A <;> simp [u, hw, hk.le]
  · rw [integral_indicator_const _ hA]
    change Q.real A * (Q.real A)⁻¹ = 1
    exact mul_inv_cancel₀ hReal.ne'
  · rw [huF]
    exact (ha.const_mul k).indicator hA
  · have hpos : 0 < ∫ w in A, a w - p ∂Q := by
      apply (setIntegral_pos_iff_support_of_nonneg_ae
        ((ae_restrict_mem hA).mono fun w hw => sub_nonneg.mpr (le_of_lt hw))
        ((ha.sub (integrable_const _)).restrict)).2
      rwa [inter_eq_self_of_subset_right]
      intro w hw
      exact (sub_pos.mpr hw).ne'
    rw [integral_sub ha.restrict (integrable_const p), integral_const,
      measureReal_restrict_apply_univ, smul_eq_mul] at hpos
    rw [huF, integral_indicator hA, integral_const_mul]
    exact (lt_inv_mul_iff₀ hReal).mpr (by linarith [hpos])

open CostTransport.SignedResidualTailCheck (reciprocal_integrable)

private theorem fit_bounds_mass_zero (Q : Measure ℝ) (F e : ℝ → ℝ)
    (hm : Measurable F) (he : Integrable e Q) {B c d ρ pivot : ℝ}
    (hF : ∀ w, |F w| ≤ B) (hc : 0 < c) (hQ : ∀ᵐ w ∂Q, c ≤ w)
    (hd : 0 ≤ d) (hfit : ∀ᵐ w ∂Q, |F w - pivot*w| ≤ d)
    (heZ : ∫ w, e w ∂Q = 0) (heB : (∫ w, |e w / w| ∂Q) ≤ ρ) :
    (∫ w, (e w/w) * F w ∂Q) ≤ ρ*d := by
  have hE := reciprocal_integrable Q e he hc hQ
  have hEF : Integrable (fun w => (e w/w) * F w) Q :=
    hE.mul_bdd (c := B) hm.aestronglyMeasurable (Eventually.of_forall fun w => by simpa using hF w)
  have hShift :
      (fun w => (e w/w) * (F w - pivot*w)) =ᵐ[Q]
        fun w => (e w/w) * F w - pivot * e w := by
    filter_upwards [hQ] with w hw
    field_simp [(hc.trans_le hw).ne']
  have hint : Integrable (fun w => (e w/w) * (F w - pivot*w)) Q :=
    (hEF.sub (he.const_mul pivot)).congr hShift.symm
  have hpair : (∫ w, (e w/w) * (F w - pivot*w) ∂Q) = ∫ w, (e w/w) * F w ∂Q := by
    rw [integral_congr_ae hShift, integral_sub hEF (he.const_mul pivot),
      integral_const_mul, heZ, mul_zero, sub_zero]
  rw [← hpair]
  calc
    _ ≤ ∫ w, |e w/w| * d ∂Q := by
      refine integral_mono_ae hint (hE.abs.mul_const d) (hfit.mono fun w hw => ?_)
      exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hw (abs_nonneg _))
    _ = (∫ w, |e w/w| ∂Q) * d := integral_mul_const _ _
    _ ≤ ρ*d := mul_le_mul_of_nonneg_right heB hd

private theorem mass_violation (Q : Measure ℝ) [IsFiniteMeasure Q]
    (F : ℝ → ℝ) (hm : Measurable F)
    {c d ρ B pivot : ℝ} (hc : 0 < c) (hQ : ∀ᵐ w ∂Q, c ≤ w)
    (hρ : 0 < ρ) (hF : ∀ w, |F w| ≤ B)
    (hHigh : 0 < Q {w | pivot < (F w - d) / w})
    (hLow : 0 < Q {w | (F w + d) / w < pivot}) :
    ∃ e : ℝ → ℝ, Integrable e Q ∧ (∫ w, e w ∂Q) = 0 ∧
      (∫ w, |e w / w| ∂Q) ≤ ρ ∧ ρ*d < ∫ w, (e w/w) * F w ∂Q := by
  let a (w : ℝ) := (F w - d) / w
  let b (w : ℝ) := (F w + d) / w
  have hFI : Integrable F Q :=
    (integrable_const B).mono' hm.aestronglyMeasurable (Eventually.of_forall fun w => by simpa using hF w)
  have haI : Integrable a Q := reciprocal_integrable Q _ (hFI.sub (integrable_const _)) hc hQ
  have hbI : Integrable b Q := reciprocal_integrable Q _ (hFI.add (integrable_const _)) hc hQ
  have haM : Measurable a := (hm.sub measurable_const).div measurable_id
  have hbM : Measurable b := (hm.add measurable_const).div measurable_id
  obtain ⟨u, huI, huPos, huOne, huA, huGt⟩ := mass_one_above Q a haI haM hHigh
  have hbNeg : 0 < Q {w | -pivot < -b w} := by simpa only [neg_lt_neg_iff] using hLow
  obtain ⟨v, hvI, hvPos, hvOne, hvB, hvGt⟩ := mass_one_above Q (fun w => -b w) hbI.neg hbM.neg hbNeg
  let x (w : ℝ) := u w / w
  let y (w : ℝ) := v w / w
  have hxI : Integrable x Q := reciprocal_integrable Q u huI hc hQ
  have hyI : Integrable y Q := reciprocal_integrable Q v hvI hc hQ
  have hxnn : 0 ≤ᵐ[Q] x := hQ.mono fun w hw => div_nonneg (huPos w) (hc.trans_le hw).le
  have hynn : 0 ≤ᵐ[Q] y := hQ.mono fun w hw => div_nonneg (hvPos w) (hc.trans_le hw).le
  have hxpos : 0 < ∫ w, x w ∂Q := by
    by_contra! hh
    have hzero := le_antisymm hh (integral_nonneg_of_ae hxnn)
    have haz := (integral_eq_zero_iff_of_nonneg_ae hxnn hxI).mp hzero
    have huZ : u =ᵐ[Q] 0 := by
      filter_upwards [haz, hQ] with w hw hwc
      exact (div_eq_zero_iff.mp hw).resolve_right (hc.trans_le hwc).ne'
    have hz := integral_congr_ae huZ
    simp [huOne] at hz
  let S := ∫ w, x w + y w ∂Q
  have hS : 0 < S := by
    dsimp [S]
    rw [integral_add hxI hyI]
    exact add_pos_of_pos_of_nonneg hxpos (integral_nonneg_of_ae hynn)
  let C := ∫ w, (x w - y w) * F w ∂Q
  have hCF : Integrable (fun w => (x w-y w)*F w) Q :=
    (hxI.sub hyI).mul_bdd (c := B) hm.aestronglyMeasurable (Eventually.of_forall fun w => by simpa using hF w)
  have hgap : d*S < C := by
    have hEq : (∫ w, u w * a w + v w * -b w ∂Q) = C - d*S := by
      dsimp only [C,S]
      have hD : Integrable (fun w => d * (x w + y w)) Q := (hxI.add hyI).const_mul d
      rw [← integral_const_mul, ← integral_sub hCF hD]
      apply integral_congr_ae (Eventually.of_forall fun w => ?_)
      dsimp [x,y,a,b]
      simp only [sub_div, add_div]
      ring
    rw [integral_add huA hvB] at hEq
    linarith
  let k := ρ / S
  have hk : 0 ≤ k := div_nonneg hρ.le hS.le
  have hkS : k*S = ρ := div_mul_cancel₀ _ hS.ne'
  let e (w : ℝ) := k * (u w - v w)
  refine ⟨e, (huI.sub hvI).const_mul k, ?_, ?_, ?_⟩
  · change (∫ w, k * (u w-v w) ∂Q) = 0
    rw [integral_const_mul, integral_sub huI hvI, huOne, hvOne, sub_self, mul_zero]
  · have hpoint : ∀ᵐ w ∂Q, |e w / w| ≤ k*(x w+y w) := by
      filter_upwards [hxnn,hynn] with w hxu hyv
      change 0 ≤ x w at hxu
      change 0 ≤ y w at hyv
      have hT : |x w - y w| ≤ x w + y w := by
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      rw [show e w / w = k*(x w-y w) by simp [e,x,y,mul_div_assoc,sub_div],
        abs_mul, abs_of_nonneg hk]
      exact mul_le_mul_of_nonneg_left hT hk
    calc
      _ ≤ ∫ w, k*(x w+y w) ∂Q :=
        integral_mono_ae (reciprocal_integrable Q e ((huI.sub hvI).const_mul k) hc hQ).abs
          ((hxI.add hyI).const_mul k) hpoint
      _ = ρ := by rw [integral_const_mul]; exact hkS
  · have hkPos : 0 < k := div_pos hρ hS
    have hEq : (∫ w, (e w / w)*F w ∂Q) = k*C := by
      rw [← integral_const_mul]
      apply integral_congr_ae (Eventually.of_forall fun w => ?_)
      simp only [e,x,y,mul_div_assoc,sub_div]
      ring
    rw [hEq, ← hkS]
    convert mul_lt_mul_of_pos_left hgap hkPos using 1
    ring

private theorem mass_zero_iff_essential_intervals (Q : Measure ℝ) [IsFiniteMeasure Q] [NeZero Q]
    (F : ℝ → ℝ) (hm : Measurable F) {c d ρ B : ℝ}
    (hc : 0 < c) (hQ : ∀ᵐ w ∂Q, c ≤ w) (hd : 0 ≤ d) (hρ : 0 < ρ)
    (hF : ∀ w, |F w| ≤ B) :
    (∀ e : ℝ → ℝ, Integrable e Q → (∫ w, e w ∂Q) = 0 →
      (∫ w, |e w / w| ∂Q) ≤ ρ → (∫ w, (e w/w) * F w ∂Q) ≤ ρ*d) ↔
    essSup (fun w => (F w-d)/w) Q ≤ essInf (fun w => (F w+d)/w) Q := by
  let a (w : ℝ) := (F w-d)/w
  let b (w : ℝ) := (F w+d)/w
  have hK : 0 ≤ B + |d| := add_nonneg ((abs_nonneg _).trans (hF 0)) (abs_nonneg _)
  have bounds (f : ℝ → ℝ) (hf : ∀ w, |f w| ≤ B+|d|) :
      ∀ᵐ w ∂Q, |f w/w| ≤ (B+|d|)/c := by
    filter_upwards [hQ] with w hw
    have hp := hc.trans_le hw
    rw [abs_div, abs_of_pos hp]
    exact ((div_le_div_iff_of_pos_right hp).mpr (hf w)).trans
      (div_le_div_of_nonneg_left hK hc hw)
  have ha : ∀ᵐ w ∂Q, |a w| ≤ (B+|d|)/c := bounds (fun w => F w-d) (fun w =>
    (by simpa using abs_sub_le (F w) 0 d : |F w-d| ≤ |F w|+|d|).trans (add_le_add (hF w) le_rfl))
  have hb : ∀ᵐ w ∂Q, |b w| ≤ (B+|d|)/c := bounds (fun w => F w+d) (fun w =>
    (abs_add_le (F w) d).trans (add_le_add (hF w) le_rfl))
  change _ ↔ essSup a Q ≤ essInf b Q
  constructor
  · intro h
    by_contra! hbad
    obtain ⟨pivot, hlo, hhi⟩ := exists_between hbad
    have hHigh : 0 < Q {w | pivot < a w} := by
      by_contra! hh
      have hNull : Q {w | pivot < a w} = 0 := le_antisymm hh bot_le
      have hAe : ∀ᵐ w ∂Q, a w ≤ pivot := ae_iff.mpr (by simpa only [not_le] using hNull)
      have hU := essSup_le_of_ae_le pivot hAe
        (isCoboundedUnder_le_of_eventually_le _ (ha.mono fun _ hw => (abs_le.mp hw).1))
      exact (not_le_of_gt hhi) hU
    have hLow : 0 < Q {w | b w < pivot} := by
      by_contra! hh
      have hNull : Q {w | b w < pivot} = 0 := le_antisymm hh bot_le
      have hAe : ∀ᵐ w ∂Q, pivot ≤ b w := ae_iff.mpr (by simpa only [not_le] using hNull)
      have hL := le_essInf_of_ae_le pivot hAe
        (isCoboundedUnder_ge_of_eventually_le _ (hb.mono fun _ hw => (abs_le.mp hw).2))
      exact (not_le_of_gt hlo) hL
    obtain ⟨e, he, hz, hbudget, hviol⟩ := mass_violation Q F hm hc hQ hρ hF hHigh hLow
    exact (not_le_of_gt hviol) (h e he hz hbudget)
  · intro h e he hz hbudget
    obtain ⟨pivot, hp⟩ := (ae_interval_has_common_point a b ha hb).mpr h
    have hfit : ∀ᵐ w ∂Q, |F w - pivot*w| ≤ d := by
      filter_upwards [hp,hQ] with w hw hwc
      exact (interval_iff_abs (hc.trans_le hwc)).mp hw
    exact fit_bounds_mass_zero Q F e hm he hF hc hQ hd hfit hz hbudget

open CostTransport.CarrierResidualRobustness (correction_add correction_sub)
open CostTransport.ReciprocalMomentCorrection (correction)

/-- The original gap withstands every ordinary-mass conserving error exactly when
it is nonnegative and the carrier intervals for the compensating slope intersect almost everywhere. -/
theorem stable_iff_mass_interval (Q : Measure ℝ) [IsFiniteMeasure Q] [NeZero Q]
    (g : ℝ → ℝ) (hg : Integrable g Q) {c l q r ρ : ℝ} (hc : 0 < c)
    (hcl : c ≤ l) (hQ : ∀ᵐ w ∂Q, c ≤ w) (hq : q ∈ Icc l r) (hρ : 0 < ρ) :
    (∀ e : ℝ → ℝ, Integrable e Q → (∫ w, e w ∂Q) = 0 →
      (∫ w, |e w / w| ∂Q) ≤ ρ → IsMinOn (correction Q (g + e)) (Icc l r) q) ↔
    ∀ t ∈ Icc l r,
      let F (w : ℝ) := max (w-q) 0 - max (w-t) 0
      let D := correction Q g t - correction Q g q
      0 ≤ D ∧ essSup (fun w => (F w-D/ρ)/w) Q ≤ essInf (fun w => (F w+D/ρ)/w) Q := by
  have hpos := hQ.mono fun _ hw => hc.trans_le hw
  have hqpos := hc.le.trans (hcl.trans hq.1)
  have readGap (e : ℝ → ℝ) (he : Integrable e Q) (t : ℝ) (ht : t ∈ Icc l r) :
      correction Q (g + e) q ≤ correction Q (g + e) t ↔
        (∫ w, (e w / w) * (max (w-q) 0 - max (w-t) 0) ∂Q) ≤
          correction Q g t - correction Q g q := by
    have htpos := hc.le.trans (hcl.trans ht.1)
    rw [correction_add Q g e hg he hpos hqpos, correction_add Q g e hg he hpos htpos,
      ← correction_sub Q e he hpos hqpos htpos]
    constructor <;> intro h <;> linarith
  have cutTest (t : ℝ) : Measurable (fun w : ℝ => max (w - q) 0 - max (w - t) 0) ∧
      ∀ w : ℝ, |max (w - q) 0 - max (w - t) 0| ≤ |t - q| := by
    constructor
    · fun_prop
    · intro w
      simpa only [show w-q-(w-t) = t-q by ring] using abs_max_sub_max_le_abs (w-q) (w-t) 0
  have transform (t : ℝ) (hGap : 0 ≤ correction Q g t - correction Q g q) :=
    mass_zero_iff_essential_intervals Q _ (cutTest t).1 hc hQ (div_nonneg hGap hρ.le) hρ (cutTest t).2
  have scaled (t : ℝ) : ρ * ((correction Q g t - correction Q g q) / ρ) =
      correction Q g t - correction Q g q := mul_div_cancel₀ _ hρ.ne'
  constructor
  · intro h t ht
    have hOrig : IsMinOn (correction Q g) (Icc l r) q := by
      simpa using h 0 (by simp) (by simp) (by simpa using hρ.le)
    have hGap : correction Q g q ≤ correction Q g t := hOrig ht
    have hD := sub_nonneg.mpr hGap
    refine ⟨hD, (transform t hD).mp (fun e he hz hb => ?_)⟩
    rw [scaled t]
    exact (readGap e he t ht).mp (h e he hz hb ht)
  · intro h e he hz hb t ht
    obtain ⟨hD, hFit⟩ := h t ht
    apply (readGap e he t ht).mpr
    have hBound := ((transform t hD).mpr hFit) e he hz hb
    rwa [scaled t] at hBound

end CostTransport.OrdinaryMassRobustness
