/- GID: D5/S3/Geometry/ProbabilityTransport/InfiniteReciprocalSurvival
   generality: I
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/InfiniteReciprocalSurvival
   mirror-E: none(waiver:noncomputational-measure-optimization)
   anchors: []
   utility: none
   digest: A finite tail locates the largest signed survival deficit at infinite reciprocal mass. -/

import D5.S3.Analytic.Probability.CompactConvexOrder
import D5.S3.Geometry.ProbabilityTransport.SeparatedSurvivalResidual

namespace CostTransport.InfiniteReciprocalSurvival

open MeasureTheory Set Filter
open scoped ENNReal

private noncomputable def weighted (P : Measure ℝ) (h : ℝ → ℝ) : Measure ℝ :=
  P.withDensity fun w => ENNReal.ofReal (h w / w)

private theorem finite_weighted_tail (P : Measure ℝ) (h : ℝ → ℝ)
    (hi : Integrable h P) {a : ℝ} (ha : 0 < a) :
    weighted P h (Ioi a) < ∞ := by
  rw [weighted, withDensity_apply _ measurableSet_Ioi]
  have hi' : Integrable (fun w => a⁻¹ * h w) (P.restrict (Ioi a)) :=
    (hi.const_mul _).restrict
  refine (lintegral_mono_ae (g := fun w => ‖a⁻¹ * h w‖ₑ) ?_).trans_lt hi'.2
  filter_upwards [ae_restrict_mem (μ := P) measurableSet_Ioi] with w hw
  have hw' : a < w := hw
  by_cases hh : 0 ≤ h w
  · apply (ENNReal.ofReal_le_ofReal ?_).trans (Real.ofReal_le_enorm _)
    rw [div_eq_mul_inv, mul_comm a⁻¹]
    exact mul_le_mul_of_nonneg_left ((inv_le_inv₀ (ha.trans hw') ha).mpr hw'.le) hh
  · rw [ENNReal.ofReal_eq_zero.mpr (div_nonpos_of_nonpos_of_nonneg
      (le_of_not_ge hh) (ha.trans hw').le)]
    exact bot_le

private theorem exists_heavy_positive_tail (ρ : Measure ℝ)
    (hρ : ∀ᵐ w ∂ρ, 0 < w) (hInf : ρ univ = ∞)
    {b : ℝ≥0∞} (hb : b < ∞) :
    ∃ a > (0 : ℝ), b < ρ (Ioi a) := by
  have hzero : ρ (Ioi (0 : ℝ)) = ∞ :=
    (measure_congr (hρ.mono fun w hw => propext (iff_of_true hw (mem_univ w)))).trans hInf
  let S (n : ℕ) := Ioi ((n + 1 : ℝ)⁻¹)
  have hmono : Monotone S := by
    intro m n hmn
    apply Ioi_subset_Ioi
    have hm : 0 < (m + 1 : ℝ) := by positivity
    have hn : 0 < (n + 1 : ℝ) := by positivity
    exact (inv_le_inv₀ hn hm).mpr (by exact_mod_cast Nat.succ_le_succ hmn)
  have hUnion : ⋃ n, S n = Ioi (0 : ℝ) := by
    ext x
    simp only [mem_iUnion, S, mem_Ioi]
    constructor
    · rintro ⟨n, hn⟩
      exact (by positivity : 0 < (↑n + 1 : ℝ)⁻¹).trans hn
    · intro hx
      simpa only [one_div] using exists_nat_one_div_lt hx
  have ht := tendsto_measure_iUnion_atTop (μ := ρ) hmono
  rw [hUnion, hzero] at ht
  have ht' : ∀ᶠ n in atTop, b < ρ (S n) := ht.eventually (Ioi_mem_nhds hb)
  obtain ⟨n, hn⟩ := ht'.exists
  exact ⟨(n + 1 : ℝ)⁻¹, by positivity, hn⟩

private theorem hinge_truncation_exact (ρ : Measure ℝ) {a t : ℝ} (hat : a ≤ t)
    (hi : Integrable (fun w : ℝ => max (w - t) 0) ρ) :
    (ρ.restrict (Ioi a)).stopLoss t = ρ.stopLoss t := by
  unfold Measure.stopLoss
  have hz : ∫ w in (Ioi a)ᶜ, max (w - t) 0 ∂ρ = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem (μ := ρ) measurableSet_Ioi.compl] with w hw
    have hwle : w ≤ a := by simpa only [compl_Ioi, mem_Iic] using hw
    exact max_eq_right (sub_nonpos.mpr (hwle.trans hat))
  rw [← integral_add_compl measurableSet_Ioi hi, hz, add_zero]

private theorem hinge_decrease_below_cutoff (ρ : Measure ℝ) {a t b : ℝ} (hta : t ≤ a)
    (hfin : ρ (Ioi a) < ∞) (hm : b ≤ (ρ (Ioi a)).toReal)
    (hi : Integrable (fun w : ℝ => max (w - t) 0) ρ)
    (hj : Integrable (fun w : ℝ => max (w - a) 0) ρ) :
    ρ.stopLoss a + b * a ≤ ρ.stopLoss t + b * t := by
  let τ := ρ.restrict (Ioi a)
  let : IsFiniteMeasure τ := ⟨by simpa [τ, Measure.restrict_apply MeasurableSet.univ] using hfin⟩
  have hlower : ∫ w, (a - t) ∂τ ≤ ∫ w, max (w - t) 0 - max (w - a) 0 ∂τ := by
    refine integral_mono_ae (integrable_const _) ((hi.sub hj).restrict) ?_
    filter_upwards [ae_restrict_mem (μ := ρ) (s := Ioi a) measurableSet_Ioi] with w hw
    rw [max_eq_left (sub_nonneg.mpr (hta.trans hw.le)),
      max_eq_left (sub_nonneg.mpr hw.le)]
    linarith
  have hpos : 0 ≤ ∫ w in (Ioi a)ᶜ, max (w - t) 0 ∂ρ :=
    integral_nonneg fun _ => le_max_right _ _
  have heq := integral_add_compl (measurableSet_Ioi (a := a)) hi
  have hx := mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr hta)
  have hmass : τ.real univ = (ρ (Ioi a)).toReal := by
    simp [τ, Measure.real, Measure.restrict_apply MeasurableSet.univ]
  rw [integral_const, smul_eq_mul, hmass, integral_sub hi.restrict hj.restrict] at hlower
  have hcut := hinge_truncation_exact ρ (a := a) le_rfl hj
  unfold Measure.stopLoss at hcut ⊢
  change ∫ w, max (w - a) 0 ∂τ = ∫ w, max (w - a) 0 ∂ρ at hcut
  change (∫ w, max (w - t) 0 ∂τ) + _ = _ at heq
  linarith

private theorem bounded_first_moment (ρ : Measure ℝ) [IsFiniteMeasure ρ] {c : ℝ}
    (hρ : ∀ᵐ w ∂ρ, 0 < w ∧ w ≤ c) : Integrable (fun w : ℝ => w) ρ :=
  Integrable.of_bound aestronglyMeasurable_id c
    (hρ.mono fun _ hw => (Real.norm_of_nonneg hw.1.le).trans_le hw.2)

private theorem interior_weighted_quantile
    (ρ : Measure ℝ) [IsFiniteMeasure ρ] {c b : ℝ}
    (hρ : ∀ᵐ w ∂ρ, 0 < w ∧ w ≤ c)
    (hb : 0 < b) (hbt : b < ρ.real univ) :
    let s := (ρ univ)⁻¹ • ρ
    let q := s.quantile (1 - b / ρ.real univ)
    q ∈ Icc 0 c ∧ ∀ t : ℝ, ρ.stopLoss q + b * q ≤ ρ.stopLoss t + b * t := by
  let m := ρ univ
  let s := m⁻¹ • ρ
  have hmpos : 0 < m.toReal := hb.trans hbt
  have hm0 : m ≠ 0 := fun h => hmpos.ne' (by simp [h])
  have : IsProbabilityMeasure s := ⟨ENNReal.inv_mul_cancel hm0 (measure_ne_top ρ _)⟩
  let p : ℝ := 1 - b / m.toReal
  have hp : p ∈ Ioo (0 : ℝ) 1 := by
    have h₁ := (div_lt_one hmpos).mpr hbt
    have h₂ := div_pos hb hmpos
    exact ⟨by dsimp [p]; linarith, by dsimp [p]; linarith⟩
  let q := s.quantile p
  have hs : ∀ᵐ w ∂s, 0 < w ∧ w ≤ c := Measure.ae_smul_measure hρ _
  have hi := bounded_first_moment s hs
  have hq_upper : q ≤ c := by
    apply (Measure.quantile_le_iff hp).mpr
    have h : s (Iic c) = 1 := by
      simpa only [measure_univ] using
        ((ae_mem_iff_measure_eq measurableSet_Iic.nullMeasurableSet).mp (hs.mono fun _ hw => hw.2))
    rw [h, ENNReal.toReal_one]
    exact hp.2.le
  have hq_lower : 0 ≤ q := by
    by_contra! hq
    have hlt : ∀ᵐ w ∂s, q < w := hs.mono fun _ hw => hq.trans hw.1
    have hz : s (Iic q) = 0 := by simpa only [Iic, not_lt] using (ae_iff.mp hlt)
    have hle := (Measure.quantile_le_iff hp (x := q)).mp le_rfl
    rw [hz, ENNReal.toReal_zero] at hle
    exact (not_le_of_gt hp.1) hle
  refine ⟨⟨hq_lower, hq_upper⟩, ?_⟩
  intro t
  have h := (Measure.upperIntegratedQuantile_eq_stopLoss_add (μ := s) hi hp).symm.trans_le
    (Measure.upperIntegratedQuantile_le_stopLoss_add hi ⟨hp.1.le, hp.2.le⟩ t)
  have hs_read (x : ℝ) : s.stopLoss x = m.toReal⁻¹ * ρ.stopLoss x := by
    unfold s Measure.stopLoss
    rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
  rw [hs_read, hs_read, show 1 - p = b / m.toReal by dsimp [p]; ring] at h
  change ρ.stopLoss q + b * q ≤ ρ.stopLoss t + b * t
  apply (mul_le_mul_iff_of_pos_left (inv_pos.mpr hmpos)).mp
  calc
    m.toReal⁻¹ * (ρ.stopLoss q + b * q) =
        m.toReal⁻¹ * ρ.stopLoss q + b / m.toReal * q := by ring
    _ ≤ m.toReal⁻¹ * ρ.stopLoss t + b / m.toReal * t := by simpa only [q, mul_comm q, mul_comm t] using h
    _ = m.toReal⁻¹ * (ρ.stopLoss t + b * t) := by ring


private theorem quantile_left_mass (μ : Measure ℝ) [IsProbabilityMeasure μ] {p : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1) : μ.real (Iio (μ.quantile p)) ≤ p := by
  let q := μ.quantile p
  let S (n : ℕ) := Iic (q - (n + 1 : ℝ)⁻¹)
  have hmono : Monotone S := by
    intro m n hmn
    apply Iic_subset_Iic.mpr
    have hm : 0 < (m + 1 : ℝ) := by positivity
    have hn : 0 < (n + 1 : ℝ) := by positivity
    exact sub_le_sub_left ((inv_le_inv₀ hn hm).mpr (by exact_mod_cast Nat.succ_le_succ hmn)) _
  have hUnion : ⋃ n, S n = Iio q := by
    ext x
    simp only [mem_iUnion, S, mem_Iic, mem_Iio]
    constructor
    · rintro ⟨n, hn⟩
      have hpos : 0 < (n + 1 : ℝ)⁻¹ := by positivity
      linarith
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
      refine ⟨n, ?_⟩
      rw [one_div] at hn
      linarith
  have hval (n : ℕ) : μ (S n) ≤ ENNReal.ofReal p := by
    apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) hp.1.le).mpr
    apply le_of_lt
    have hpos : 0 < (n + 1 : ℝ)⁻¹ := by positivity
    exact lt_of_not_ge fun h => (not_le_of_gt (sub_lt_self q hpos))
      ((Measure.quantile_le_iff hp).mpr h)
  have hbound : μ (Iio q) ≤ ENNReal.ofReal p := by
    rw [← hUnion, hmono.measure_iUnion]
    exact iSup_le hval
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) hp.1.le).mp hbound

private theorem exists_positive_hinge_minimizer (ρ : Measure ℝ) {c b : ℝ} (hb : 0 < b)
    (hs : ∀ᵐ w ∂ρ, 0 < w ∧ w ≤ c) (hInf : ρ univ = ∞)
    (hFiniteTail : ∀ a > 0, ρ (Ioi a) < ∞)
    (hi : ∀ t ≥ 0, Integrable (fun w : ℝ => max (w - t) 0) ρ) :
    ∃ q ∈ Ioc 0 c, ρ (Ioi q) ≤ ENNReal.ofReal b ∧ ENNReal.ofReal b ≤ ρ (Ici q) ∧
      ∀ t ≥ 0, ρ.stopLoss q + b * q ≤ ρ.stopLoss t + b * t := by
  obtain ⟨a, ha, haMass⟩ := exists_heavy_positive_tail ρ (hs.mono fun _ hw => hw.1)
    hInf (b := ENNReal.ofReal b) ENNReal.ofReal_lt_top
  let τ := ρ.restrict (Ioi a)
  have hτa : ∀ᵐ w ∂τ, a < w := ae_restrict_mem measurableSet_Ioi
  have hτ : ∀ᵐ w ∂τ, 0 < w ∧ w ≤ c := ae_restrict_of_ae hs
  have hτFin : τ univ < ∞ := by
    simpa [τ, Measure.restrict_apply MeasurableSet.univ] using hFiniteTail a ha
  let : IsFiniteMeasure τ := ⟨hτFin⟩
  have hmass : b < τ.real univ := by
    have h0 := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (hFiniteTail a ha).ne).mpr haMass
    simpa [τ, Measure.real, Measure.restrict_apply MeasurableSet.univ,
      ENNReal.toReal_ofReal hb.le] using h0
  let s := (τ univ)⁻¹ • τ
  let p := 1 - b / τ.real univ
  let q := s.quantile p
  have hm0 : τ univ ≠ 0 := fun h => (hb.trans hmass).ne' (by simp [Measure.real, h])
  let : IsProbabilityMeasure s := ⟨ENNReal.inv_mul_cancel hm0 (measure_ne_top τ _)⟩
  have hp : p ∈ Ioo (0 : ℝ) 1 := by
    have h1 := (div_lt_one (hb.trans hmass)).mpr hmass
    have h2 := div_pos hb (hb.trans hmass)
    exact ⟨by dsimp [p]; linarith, by dsimp [p]; linarith⟩
  have hsa : ∀ᵐ w ∂s, a < w := Measure.ae_smul_measure hτa _
  have hsz : s (Iic a) = 0 := by
    simpa only [Iic, not_lt] using ae_iff.mp hsa
  have hqa : a < q := by
    by_contra! h
    have hl := (Measure.quantile_le_iff hp).mp h
    rw [hsz, ENNReal.toReal_zero] at hl
    exact (not_le_of_gt hp.1) hl
  obtain ⟨hq, hmin⟩ := interior_weighted_quantile τ hτ hb hmass
  change q ∈ Icc 0 c at hq
  change ∀ t : ℝ, τ.stopLoss q + b * q ≤ τ.stopLoss t + b * t at hmin
  have compClosed : s.real (Ioi q) = 1 - s.real (Iic q) := by
    simpa only [compl_Iic, probReal_univ] using
      (measureReal_compl (μ := s) (measurableSet_Iic (a := q)))
  have compOpen : s.real (Ici q) = 1 - s.real (Iio q) := by
    simpa only [compl_Iio, probReal_univ] using
      (measureReal_compl (μ := s) (measurableSet_Iio (a := q)))
  have hclosed := (Measure.quantile_le_iff hp (x := q)).mp le_rfl
  change p ≤ s.real (Iic q) at hclosed
  have hopen := quantile_left_mass s hp
  have hScale (A : Set ℝ) : s.real A = (τ.real univ)⁻¹ * τ.real A := by
    simp only [s, Measure.real, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_inv]
  have hright : τ.real (Ioi q) ≤ b := by
    have h : s.real (Ioi q) ≤ b / τ.real univ := by
      rw [compClosed]
      dsimp [p] at hclosed
      linarith
    rw [hScale] at h
    apply (mul_le_mul_iff_of_pos_left (inv_pos.mpr (hb.trans hmass))).mp
    simpa only [div_eq_mul_inv, mul_comm b] using h
  have hleft : b ≤ τ.real (Ici q) := by
    have h : b / τ.real univ ≤ s.real (Ici q) := by
      rw [compOpen]
      dsimp [p, q] at hopen ⊢
      linarith
    rw [hScale] at h
    apply (mul_le_mul_iff_of_pos_left (inv_pos.mpr (hb.trans hmass))).mp
    simpa only [div_eq_mul_inv, mul_comm b] using h
  have htail : τ (Ioi q) = ρ (Ioi q) := by
    dsimp only [τ]
    rw [Measure.restrict_apply measurableSet_Ioi, inter_eq_left.mpr (Ioi_subset_Ioi hqa.le)]
  have htailClosed : τ (Ici q) = ρ (Ici q) := by
    dsimp only [τ]
    rw [Measure.restrict_apply measurableSet_Ici, inter_eq_left.mpr]
    exact fun _ hw => hqa.trans_le hw
  have hright' : ρ (Ioi q) ≤ ENNReal.ofReal b := by
    rw [← htail]
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top τ _) hb.le).mpr hright
  have hleft' : ENNReal.ofReal b ≤ ρ (Ici q) := by
    rw [← htailClosed]
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top τ _)).mpr hleft
  refine ⟨q, ⟨ha.trans hqa, hq.2⟩, hright', hleft', fun t ht => ?_⟩
  have hqExact := hinge_truncation_exact ρ hqa.le (hi _ hq.1)
  by_cases hta : a ≤ t
  · rw [← hqExact, ← hinge_truncation_exact ρ hta (hi t ht)]
    exact hmin t
  have haExact := hinge_truncation_exact ρ (a := a) le_rfl (hi a ha.le)
  have hminA := hmin a
  rw [hqExact, haExact] at hminA
  refine hminA.trans (hinge_decrease_below_cutoff ρ (le_of_not_ge hta) (hFiniteTail a ha)
    ?_ (hi t ht) (hi a ha.le))
  simpa [τ, Measure.real, Measure.restrict_apply MeasurableSet.univ] using hmass.le

private theorem weighted_hinge_integrable (P : Measure ℝ) (h : ℝ → ℝ)
    (hh : Measurable h) (hi : Integrable h P)
    (hs : ∀ᵐ w ∂P, 0 < w ∧ 0 ≤ h w) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun w : ℝ => max (w - t) 0) (weighted P h) := by
  let f : ℝ → ℝ≥0∞ := fun w => ENNReal.ofReal (h w / w)
  have hf : Measurable f := (hh.div measurable_id).ennreal_ofReal
  apply (integrable_withDensity_iff_integrable_smul' hf
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mpr
  refine hi.mono' ((hf.ennreal_toReal).aestronglyMeasurable.smul
    ((measurable_id.sub measurable_const).max measurable_const).aestronglyMeasurable) ?_
  filter_upwards [hs] with w hw
  rw [smul_eq_mul, ENNReal.toReal_ofReal (div_nonneg hw.2 hw.1.le),
    Real.norm_of_nonneg (mul_nonneg (div_nonneg hw.2 hw.1.le) (le_max_right _ _))]
  have hmax : max (w - t) 0 ≤ w := max_le (sub_le_self _ ht) hw.1.le
  exact (mul_le_mul_of_nonneg_left hmax (div_nonneg hw.2 hw.1.le)).trans_eq
    (div_mul_cancel₀ _ hw.1.ne')


open CostTransport.ReciprocalMomentCorrection (correction)
open CostTransport.SeparatedSurvivalResidual (residual_affine)

private theorem weighted_correction_eq (P : Measure ℝ) (h : ℝ → ℝ)
    (hh : Measurable h) (hP : ∀ᵐ w ∂P, 0 < w ∧ 0 ≤ h w) (t : ℝ) :
    (weighted P h).stopLoss t = correction P h t := by
  unfold weighted Measure.stopLoss correction
  have hd : Measurable (fun w : ℝ => ENNReal.ofReal (h w / w)) :=
    (hh.div measurable_id).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hd
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [hP] with w hw
  rw [smul_eq_mul, ENNReal.toReal_ofReal (div_nonneg hw.2 hw.1.le)]
  rcases le_total t w with htw | hwt
  · rw [max_eq_left (sub_nonneg.mpr htw),
      max_eq_left (sub_nonneg.mpr ((div_le_one hw.1).mpr htw))]
    field_simp [hw.1.ne']
  · rw [max_eq_right (sub_nonpos.mpr hwt),
      max_eq_right (sub_nonpos.mpr ((le_div_iff₀ hw.1).mpr (by simpa using hwt))),
      mul_zero, mul_zero]

private theorem stopLoss_zero_on_tail (ρ : Measure ℝ) {t : ℝ}
    (hρ : ∀ᵐ w ∂ρ, w ≤ t) : ρ.stopLoss t = 0 := by
  exact integral_eq_zero_of_ae (hρ.mono fun _ hw => max_eq_right (sub_nonpos.mpr hw))

private theorem stopLoss_at_origin (ρ : Measure ℝ) (hρ : ∀ᵐ w ∂ρ, 0 ≤ w) :
    ρ.stopLoss 0 = ∫ w, w ∂ρ := by
  apply integral_congr_ae
  exact hρ.mono fun _ hw => by simpa only [sub_zero] using max_eq_left hw

private theorem weighted_stopLoss_chord (ρ : Measure ℝ) {c t : ℝ}
    (hc : 0 < c) (hρ : ∀ᵐ w ∂ρ, 0 < w ∧ w ≤ c) (ht : t ∈ Icc 0 c)
    (hi : Integrable (fun w : ℝ => w) ρ)
    (hj : Integrable (fun w : ℝ => max (w - t) 0) ρ) :
    ρ.stopLoss t ≤ (1 - t / c) * ρ.stopLoss 0 := by
  rw [stopLoss_at_origin ρ (hρ.mono fun _ hw => hw.1.le), ← integral_const_mul]
  refine integral_mono_ae hj (hi.const_mul _) ?_
  filter_upwards [hρ] with w hw
  have hθ0 : 0 ≤ t / c := div_nonneg ht.1 hc.le
  have hθ1 : 0 ≤ 1 - t / c := sub_nonneg.mpr ((div_le_one hc).mpr ht.2)
  have hmul : (t / c) * w ≤ t :=
    (mul_le_mul_of_nonneg_left hw.2 hθ0).trans_eq (div_mul_cancel₀ _ hc.ne')
  exact max_le (by linarith) (mul_nonneg hθ1 hw.1.le)

/-- A finite positive tail determines an exact worst threshold even when the full
reciprocal-weighted correcting measure has infinite mass. -/
theorem infinite_weighted_survival_threshold
    (P Q : Measure ℝ) (h g : ℝ → ℝ) (hh : Measurable h)
    (hi : Integrable h P) (hg : Integrable g Q) {c : ℝ} (hc : 0 < c)
    (hP : ∀ᵐ w ∂P, (0 < w ∧ w ≤ c) ∧ 0 ≤ h w)
    (hQ : ∀ᵐ w ∂Q, c ≤ w)
    (hInf : (P.withDensity fun w => ENNReal.ofReal (h w / w)) univ = ∞)
    (hb : 0 < ∫ w, w⁻¹ * g w ∂Q)
    (hmass : (∫ w, h w ∂P) = (∫ w, g w ∂Q)) :
    let ρ := P.withDensity (fun w => ENNReal.ofReal (h w / w))
    let b := ∫ w, w⁻¹ * g w ∂Q
    ∃ q ∈ Ioc 0 c,
      ρ (Ioi q) ≤ ENNReal.ofReal b ∧ ENNReal.ofReal b ≤ ρ (Ici q) ∧
      (∀ t ∈ Icc 0 c,
        correction Q g t - correction P h t ≤ correction Q g q - correction P h q) ∧
      ∀ ε : ℝ, (∀ t ≥ 0, |correction Q g t - correction P h t| ≤ ε) ↔
        (correction Q g q - correction P h q ≤ ε ∧ ∀ t ≥ c, |correction Q g t| ≤ ε) := by
  let ρ := weighted P h
  let b := ∫ w, w⁻¹ * g w ∂Q
  have hs : ∀ᵐ w ∂ρ, 0 < w ∧ w ≤ c :=
    (withDensity_absolutelyContinuous P _).ae_le (hP.mono fun _ hw => hw.1)
  have hpn : ∀ᵐ w ∂P, 0 < w ∧ 0 ≤ h w := hP.mono fun _ hw => ⟨hw.1.1, hw.2⟩
  have hInt := fun t ht => weighted_hinge_integrable P h hh hi hpn (t := t) ht
  have hRead := weighted_correction_eq P h hh hpn
  obtain ⟨q, hq, hlow, hhigh, hmin⟩ := exists_positive_hinge_minimizer ρ hb hs hInf
    (fun _ => finite_weighted_tail P h hi) hInt
  have haff (t : ℝ) (ht : t ≤ c) :
      correction Q g t = (∫ w, g w ∂Q) - t * b :=
    residual_affine Q g hg hc ht hQ
  have hpeakMax : ∀ t ∈ Icc 0 c,
      correction Q g t - correction P h t ≤ correction Q g q - correction P h q := by
    intro t ht
    have hmax := hmin t ht.1
    change (weighted P h).stopLoss q + b * q ≤ (weighted P h).stopLoss t + b * t at hmax
    rw [hRead q, hRead t] at hmax
    rw [haff t ht.2, haff q hq.2]
    linarith
  have hfirst : Integrable (fun w : ℝ => w) ρ := by
    refine (hInt 0 le_rfl).congr ?_
    exact hs.mono fun _ hw => by simp [max_eq_left hw.1.le]
  have htail (t : ℝ) (ht : c ≤ t) : correction P h t = 0 :=
    (hRead t).symm.trans (stopLoss_zero_on_tail ρ (hs.mono fun _ hw => hw.2.trans ht))
  have hz : ρ.stopLoss 0 = ∫ w, g w ∂Q := by
    rw [hRead 0, correction]
    simpa using hmass
  refine ⟨q, hq, hlow, hhigh, hpeakMax, fun ε => ⟨?_, ?_⟩⟩
  · intro hall
    refine ⟨(le_abs_self _).trans (hall q hq.1.le), fun t ht => ?_⟩
    simpa only [htail t ht, sub_zero] using hall t (hc.le.trans ht)
  · rintro ⟨hpeak, hbound⟩ t ht
    by_cases htc : c ≤ t
    · simpa only [htail t htc, sub_zero] using hbound t htc
    have ht' : t ∈ Icc 0 c := ⟨ht, le_of_not_ge htc⟩
    have hchord := weighted_stopLoss_chord ρ hc hs ht' hfirst (hInt t ht)
    rw [hz, hRead t] at hchord
    have hε := (abs_nonneg _).trans (hbound c le_rfl)
    have hθ1 : t / c ≤ 1 := (div_le_one hc).mpr ht'.2
    have hneg := mul_le_mul_of_nonneg_left (neg_le_of_abs_le (hbound c le_rfl))
      (div_nonneg ht hc.le)
    have hnegε := mul_le_mul_of_nonpos_right hθ1 (neg_nonpos.mpr hε)
    have hchord' : (t / c) * correction Q g c ≤ correction Q g t - correction P h t := by
      rw [haff t ht'.2, haff c le_rfl]
      calc
        _ = (t / c) * (∫ w, g w ∂Q) - t * b := by
          rw [mul_sub, ← mul_assoc, div_mul_cancel₀ _ hc.ne']
        _ ≤ _ := by linarith
    rw [one_mul] at hnegε
    exact abs_le.mpr ⟨hnegε.trans (hneg.trans hchord'), (hpeakMax t ht').trans hpeak⟩

end CostTransport.InfiniteReciprocalSurvival
