/- GID: D5/S3/Combinatorics/Poset/OrderPolytope/DeletionWindowMoments
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Poset/OrderPolytope/DeletionWindowMoments
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The third-to-first deletion moment ratio bounds the marked window second moment. -/
import D5.S3.Combinatorics.Poset.OrderPolytope.DeletionWindowVolume
import Mathlib.MeasureTheory.Integral.Layercake

open MeasureTheory Set Filter
open scoped ENNReal

namespace AiresKahn

variable {P Q I : Type*} [Fintype P] [Fintype Q] [Fintype I]

private def preWithSentinel (z : Coordinates P Q I) : Option P → ℝ
  | none => 0
  | some p => preCoord z p

private def postWithSentinel (z : Coordinates P Q I) : Option Q → ℝ
  | none => 1
  | some q => postCoord z q

private theorem univ_option_nonempty (J : Type*) [Fintype J] :
    (Finset.univ : Finset (Option J)).Nonempty :=
  ⟨none, Finset.mem_univ _⟩

/-- The lower allowed value of the marked coordinate, with sentinel zero. -/
noncomputable def lowerEndpoint (z : Coordinates P Q I) : ℝ :=
  Finset.univ.sup' (univ_option_nonempty P) (preWithSentinel z)

/-- The upper allowed value of the marked coordinate, with sentinel one. -/
noncomputable def upperEndpoint (z : Coordinates P Q I) : ℝ :=
  Finset.univ.inf' (univ_option_nonempty Q) (postWithSentinel z)

/-- Deletion window, including the sentinels for empty predecessor and successor blocks. -/
noncomputable def windowLength (z : Coordinates P Q I) : ℝ :=
  upperEndpoint z - lowerEndpoint z

omit [Fintype P] [Fintype I] in
private theorem continuous_upperEndpoint : Continuous (upperEndpoint : Coordinates P Q I → ℝ) := by
  unfold upperEndpoint
  apply Continuous.finset_inf'_apply
  intro j _
  cases j
  · exact continuous_const
  · exact continuous_apply _

omit [Fintype Q] [Fintype I] in
private theorem continuous_lowerEndpoint : Continuous (lowerEndpoint : Coordinates P Q I → ℝ) := by
  unfold lowerEndpoint
  apply Continuous.finset_sup'_apply
  intro j _
  cases j
  · exact continuous_const
  · exact continuous_apply _

omit [Fintype I] in
private theorem continuous_windowLength : Continuous (windowLength : Coordinates P Q I → ℝ) :=
  continuous_upperEndpoint.sub continuous_lowerEndpoint

omit [Fintype I] in
private theorem le_windowLength_iff (z : Coordinates P Q I) (y : ℝ) :
    y ≤ windowLength z ↔ ∀ p q, y ≤ postWithSentinel z q - preWithSentinel z p := by
  unfold windowLength upperEndpoint lowerEndpoint
  simp only [le_sub_iff_add_le, Finset.le_inf'_iff, Finset.mem_univ, true_implies]
  simp_rw [add_comm y, ← le_sub_iff_add_le, Finset.sup'_le_iff, Finset.mem_univ, true_implies]
  constructor
  · intro h p q
    linarith [h q p]
  · intro h q p
    linarith [h p q]

private theorem threshold_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ threshold s := by
  unfold threshold
  rw [sub_nonneg, ← Real.exp_zero]
  exact Real.exp_le_exp.mpr (neg_nonpos.mpr hs)

private theorem threshold_lt_one (s : ℝ) : threshold s < 1 :=
  sub_lt_self _ (Real.exp_pos _)

omit [Fintype I] in
/-- The deletion event is a superlevel set of the actual difference between the
minimum successor coordinate and maximum predecessor coordinate. -/
theorem deletionEvent_eq_superlevel (C : Comparisons P Q I) {s : ℝ} (hs : 0 ≤ s) :
    deletionEvent C s = {z | z ∈ deletionEvent C 0 ∧ threshold s ≤ windowLength z} := by
  have hzero : threshold 0 = 0 := by simp [threshold]
  have he : Real.exp (-s) = 1 - threshold s := by simp [threshold]
  ext z
  constructor
  · rintro ⟨_, hcube, hpp, hqq, hii, hgap, hpi, hiq, hpre, hpost⟩
    refine ⟨⟨le_rfl, hcube, hpp, hqq, hii, ?_, hpi, hiq, ?_, ?_⟩,
      (le_windowLength_iff z _).mpr ?_⟩
    · intro p q
      rw [hzero]
      exact (threshold_nonneg hs).trans (hgap p q)
    · intro p
      simpa using (hcube (.inl p)).2.le
    · intro q
      rw [hzero]
      exact (hcube (.inr (.inl q))).1.le
    · intro p q
      cases p with
      | none =>
        cases q with
        | none => simpa [preWithSentinel, postWithSentinel] using (threshold_lt_one s).le
        | some q => simpa [preWithSentinel, postWithSentinel] using hpost q
      | some p =>
        cases q with
        | none =>
          change threshold s ≤ 1 - preCoord z p
          linarith [hpre p]
        | some q => exact hgap p q
  · rintro ⟨⟨_, hcube, hpp, hqq, hii, _, hpi, hiq, _, _⟩, hwin⟩
    have h := (le_windowLength_iff z _).mp hwin
    refine ⟨hs, hcube, hpp, hqq, hii, fun p q => h (some p) (some q), hpi, hiq,
      fun p => ?_, fun q => ?_⟩
    · have hp := h (some p) none
      change threshold s ≤ 1 - preCoord z p at hp
      linarith
    · simpa [preWithSentinel, postWithSentinel] using h none (some q)

omit [Fintype I] in
private theorem windowLength_mem (C : Comparisons P Q I)
    {z : Coordinates P Q I} (hz : z ∈ deletionEvent C 0) :
    windowLength z ∈ Icc 0 1 := by
  have hzero : threshold 0 = 0 := by simp [threshold]
  have hlo := ((deletionEvent_eq_superlevel C (s := 0) le_rfl).subset hz).2
  rw [hzero] at hlo
  have hhi := (le_windowLength_iff z (windowLength z)).mp le_rfl none none
  exact ⟨hlo, by simpa [preWithSentinel, postWithSentinel] using hhi⟩

/-- The finite, unnormalized deletion law. Its overall normalization cancels in
all ratios of moments used in the proof. -/
noncomputable def deletionMeasure (C : Comparisons P Q I) : Measure (Coordinates P Q I) :=
  volume.restrict (deletionEvent C 0)

instance (C : Comparisons P Q I) : IsFiniteMeasure (deletionMeasure C) where
  measure_univ_lt_top := by
    rw [deletionMeasure, Measure.restrict_apply_univ, ← transformedMass_eq_volume_deletionEvent]
    exact (transformedMass_le_one C 0).trans_lt ENNReal.one_lt_top

private theorem measurableSet_deletionEvent (C : Comparisons P Q I) (s : ℝ) :
    MeasurableSet (deletionEvent C s) := by
  unfold deletionEvent
  measurability

private theorem ae_windowLength_mem (C : Comparisons P Q I) :
    ∀ᵐ z ∂deletionMeasure C, windowLength z ∈ Icc 0 1 :=
  (ae_restrict_mem (measurableSet_deletionEvent C 0)).mono (fun _ => windowLength_mem C)

private theorem deletionDensity_eq_tail (C : Comparisons P Q I) (Z : ℝ)
    {y : ℝ} (hy : y ∈ Ioo 0 1) :
    deletionDensity C Z y = (deletionMeasure C {z | y ≤ windowLength z}).toReal / Z := by
  have hs : 0 ≤ -Real.log (1 - y) :=
    (neg_pos.mpr (Real.log_neg (sub_pos.mpr hy.2) (sub_lt_self _ hy.1))).le
  unfold deletionDensity deletionMeasure
  rw [transformedMass_eq_volume_deletionEvent, deletionEvent_eq_superlevel C hs, threshold_inv hy,
    Measure.restrict_apply (measurableSet_le measurable_const continuous_windowLength.measurable)]
  rw [inter_comm]
  rfl

/-- Weighted layer cake for a measurable length with values in the unit interval. -/
private theorem integral_tail_pow {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {L : X → ℝ} (hL : Measurable L)
    (hunit : ∀ᵐ x ∂μ, L x ∈ Icc (0 : ℝ) 1) (k : ℕ) :
    (∫ y in Ioo (0 : ℝ) 1, y ^ k * (μ {x | y ≤ L x}).toReal) =
      (∫ x, L x ^ (k + 1) ∂μ) / (k + 1) := by
  let T (y : ℝ) := μ {x | y ≤ L x}
  have hT : Antitone T := fun _ _ h => measure_mono (fun _ hx => h.trans hx)
  have hpow : Continuous (fun y : ℝ => y ^ k) := continuous_id.pow k
  have hnn : ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ y ^ k :=
    (ae_restrict_mem measurableSet_Ioi).mono (fun _ hy => pow_nonneg (le_of_lt hy) _)
  have hcake := lintegral_comp_eq_lintegral_meas_le_mul (f := L) (g := fun y => y ^ k) μ
    (hunit.mono (fun _ hx => hx.1)) hL.aemeasurable
    (fun t _ => hpow.intervalIntegrable 0 t) hnn
  change (∫⁻ x, ENNReal.ofReal (∫ y in (0 : ℝ)..L x, y ^ k) ∂μ) =
    ∫⁻ y in Ioi (0 : ℝ), T y * ENNReal.ofReal (y ^ k) at hcake
  have houter : ∫⁻ y in Ioi (1 : ℝ), T y * ENNReal.ofReal (y ^ k) = 0 := by
    calc
      _ = ∫⁻ _ in Ioi (1 : ℝ), (0 : ℝ≥0∞) := by
        apply setLIntegral_congr_fun measurableSet_Ioi
        intro y hy
        have hzero : T y = 0 := by
          apply measure_mono_null (t := {x | ¬ L x ∈ Icc (0 : ℝ) 1})
          · intro x hx hmem
            exact (not_le_of_gt hy) (hx.trans hmem.2)
          · exact ae_iff.mp hunit
        simp [hzero]
      _ = 0 := lintegral_zero
  have hI : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hI, lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl), houter, add_zero,
    ← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume))] at hcake
  have hleft : (∫⁻ x, ENNReal.ofReal (∫ y in (0 : ℝ)..L x, y ^ k) ∂μ) =
      ∫⁻ x, ENNReal.ofReal (L x ^ (k + 1) / (k + 1)) ∂μ := by
    apply lintegral_congr
    intro x
    rw [integral_pow]
    simp
  rw [hleft] at hcake
  have hfirst :
      (∫ y in Ioo (0 : ℝ) 1, y ^ k * (T y).toReal) =
        (∫⁻ y in Ioo (0 : ℝ) 1, T y * ENNReal.ofReal (y ^ k)).toReal := by
    have hm : Measurable (fun y : ℝ => T y * ENNReal.ofReal (y ^ k)) :=
      hT.measurable.mul (ENNReal.measurable_ofReal.comp hpow.measurable)
    rw [← integral_toReal (μ := volume.restrict (Ioo (0 : ℝ) 1)) hm.aemeasurable
      (ae_of_all _ fun y => ENNReal.mul_lt_top (measure_lt_top μ _) ENNReal.ofReal_lt_top)]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro y hy
    change y ^ k * (T y).toReal = (T y * ENNReal.ofReal (y ^ k)).toReal
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hy.1.le _), mul_comm]
  change (∫ y in Ioo (0 : ℝ) 1, y ^ k * (T y).toReal) = _
  have hnonneg : ∀ᵐ x ∂μ, 0 ≤ L x ^ (k + 1) / ((k : ℝ) + 1) :=
    hunit.mono (fun _ hx => by positivity [hx.1])
  have hmeas : Measurable (fun x => L x ^ (k + 1) / ((k : ℝ) + 1)) :=
    (hL.pow_const (k + 1)).div measurable_const
  rw [hfirst, ← hcake, ← integral_eq_lintegral_of_nonneg_ae hnonneg hmeas.aestronglyMeasurable,
    integral_div]

/-- The first three deletion-window moments are the mass, first moment, and second
moment of the normalized tail density, with the layer-cake factors. -/
theorem deletionDensity_moment (C : Comparisons P Q I) (Z : ℝ) (k : ℕ) :
    (∫ y in Ioo (0 : ℝ) 1, y ^ k * deletionDensity C Z y) =
      (∫ z, windowLength z ^ (k + 1) ∂deletionMeasure C) / ((k + 1) * Z) := by
  calc
    _ = ∫ y in Ioo (0 : ℝ) 1, (y ^ k * (deletionMeasure C {z | y ≤ windowLength z}).toReal) / Z := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro y hy
      change y ^ k * deletionDensity C Z y = _
      rw [deletionDensity_eq_tail C Z hy]
      exact (mul_div_assoc _ _ _).symm
    _ = _ := by
      rw [integral_div, integral_tail_pow (deletionMeasure C) continuous_windowLength.measurable
        (ae_windowLength_mem C), div_div]


/-- The (k)-th raw length moment under the unnormalized deletion measure. -/
noncomputable def windowMoment (C : Comparisons P Q I) (k : ℕ) : ℝ :=
  ∫ z, windowLength z ^ k ∂deletionMeasure C

private theorem integrable_windowLength_pow (C : Comparisons P Q I) (k : ℕ) :
    Integrable (fun z => windowLength z ^ k) (deletionMeasure C) := by
  apply (integrable_const (1 : ℝ)).mono'
    (continuous_windowLength.pow k).aestronglyMeasurable
  filter_upwards [ae_windowLength_mem C] with z hz
  change ‖windowLength z ^ k‖ ≤ 1
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hz.1 _)]
  exact pow_le_one₀ hz.1 hz.2

private theorem windowMoment_two_pos (C : Comparisons P Q I) (h : 0 < windowMoment C 1) :
    0 < windowMoment C 2 := by
  have hnn : ∀ᵐ z ∂deletionMeasure C, 0 ≤ windowLength z ^ 2 :=
    ae_of_all _ (fun z => sq_nonneg _)
  by_contra! hn
  have hz : windowMoment C 2 = 0 :=
    le_antisymm hn (integral_nonneg_of_ae hnn)
  have ha := (integral_eq_zero_iff_of_nonneg_ae hnn (integrable_windowLength_pow C 2)).mp hz
  have hzero : (fun z : Coordinates P Q I => windowLength z) =ᵐ[deletionMeasure C] 0 :=
    ha.mono (fun z hz => (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp hz)
  have h1 : windowMoment C 1 = 0 := by
    unfold windowMoment
    simp only [pow_one]
    simpa using (integral_congr_ae hzero)
  linarith

/-- The sharp deletion-window moment bound. The mean (W) and the second moment
are ratios of consecutive raw moments, as given by length bias. The equality
clause is for the normalized tail density under the deletion law. -/
theorem windowMoment_three_div_one_le (C : Comparisons P Q I)
    (hM : 0 < windowMoment C 1) :
    let W := windowMoment C 2 / windowMoment C 1
    windowMoment C 3 / windowMoment C 1 ≤ 3 * (W ^ 2 / (2 + W)) ∧
    (windowMoment C 3 / windowMoment C 1 = 3 * (W ^ 2 / (2 + W)) ↔
      deletionDensity C (windowMoment C 1) =ᵐ[volume.restrict (Ioo 0 1)]
        betaOneDensity (2 / W - 1)) := by
  dsimp only
  let Z := windowMoment C 1
  let W := windowMoment C 2 / Z
  have hW : W ∈ Ioc 0 1 := by
    refine ⟨div_pos (windowMoment_two_pos C hM) hM, (div_le_one hM).mpr ?_⟩
    apply integral_mono_ae (integrable_windowLength_pow C 2) (integrable_windowLength_pow C 1)
    filter_upwards [ae_windowLength_mem C] with z hz
    rw [pow_one, pow_two]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hz.2 hz.1
  have h0 : (∫ y in Ioo 0 1, deletionDensity C Z y) = 1 := by
    have h := deletionDensity_moment C Z 0
    norm_num at h
    rw [h]
    have hz : (∫ z, windowLength z ∂deletionMeasure C) = Z := by simp [Z, windowMoment]
    exact (congrArg (· / Z) hz).trans (div_self hM.ne')
  have h1 : (∫ y in Ioo 0 1, y * deletionDensity C Z y) = W / 2 := by
    have h := deletionDensity_moment C Z 1
    norm_num at h
    rw [h]
    change windowMoment C 2 / (2 * Z) = (windowMoment C 2 / Z) / 2
    rw [div_div, mul_comm Z]
  have h2 : (∫ y in Ioo 0 1, y ^ 2 * deletionDensity C Z y) = windowMoment C 3 / Z / 3 := by
    have h := deletionDensity_moment C Z 2
    norm_num at h
    rw [h]
    change windowMoment C 3 / (3 * Z) = windowMoment C 3 / Z / 3
    rw [div_div, mul_comm Z]
  obtain ⟨hle, heq⟩ := deletionDensity_secondMoment C hM hW h0 h1
  rw [h2] at hle heq
  exact ⟨by linarith, (by
    rw [← heq]
    constructor <;> intro h <;> linarith)⟩

end AiresKahn
