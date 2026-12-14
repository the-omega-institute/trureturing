/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactOffsetJointDistribution
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactOffsetJointDistribution
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Signed joint conditional law at finite offsets from moving-cap contact. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactMultiplier
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.SignedJointDistribution

/-! Joint reference probabilities through the contact transition. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactOffsetJointDistribution

open Set MeasureTheory
open scoped ENNReal
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactSublevelVolume

noncomputable section

private def region (ℓ δ : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | -δ ≤ p.1 ∧ ℓ*p.1 + p.1^2 + p.2.1^2 + p.2.2^2 < 1}

private def upperRoot (ℓ : ℝ) : ℝ := (Real.sqrt (ℓ^2+4)-ℓ)/2

private def lowerEndpoint (ℓ δ : ℝ) : ℝ := max (-δ) (-ℓ-upperRoot ℓ)

private def primitive (ℓ z : ℝ) : ℝ := z - ℓ*z^2/2 - z^3/3

private theorem upper_spec (ℓ : ℝ) : 0 < upperRoot ℓ ∧ (upperRoot ℓ)^2+ℓ*upperRoot ℓ = 1 := by
  have hPos : 0 ≤ ℓ^2+4 := by positivity
  have hSq := Real.sq_sqrt hPos
  have hAbs : |ℓ| < Real.sqrt (ℓ^2+4) := by
    apply (sq_lt_sq₀ (abs_nonneg ℓ) (Real.sqrt_nonneg _)).mp
    rw [sq_abs, hSq]
    linarith
  constructor
  · unfold upperRoot
    linarith [le_abs_self ℓ]
  · unfold upperRoot
    nlinarith only [hSq]

private theorem region_volume {ℓ δ : ℝ} (hℓ : 0 ≤ ℓ) (hδ : 0 ≤ δ) :
    volume (region ℓ δ) =
      ENNReal.ofReal (primitive ℓ (upperRoot ℓ) - primitive ℓ (lowerEndpoint ℓ δ)) * NNReal.pi := by
  let h := upperRoot ℓ
  let m := -ℓ-h
  let L := lowerEndpoint ℓ δ
  obtain ⟨hh, hroot⟩ : 0 < h ∧ h^2+ℓ*h = 1 := upper_spec ℓ
  have hL : L = max (-δ) m := rfl
  have hm : m ≤ 0 := by dsimp [m]; linarith
  have hLo : L ≤ h := calc
    L ≤ 0 := by rw [hL]; exact max_le (neg_nonpos.mpr hδ) hm
    _ ≤ h := hh.le
  have hFactor (u : ℝ) : 1-ℓ*u-u^2 = (h-u)*(u-m) := by
    dsimp [m]
    linear_combination -hroot
  calc
    volume (region ℓ δ) =
        ∫⁻ u in Ioi (-δ), ENNReal.ofReal (1-ℓ*u-u^2)*NNReal.pi := by
      simpa [region] using (model_slice_volume 1 1 1 ℓ δ 1 zero_lt_one zero_lt_one)
    _ = (∫⁻ u in Ioc L h, ENNReal.ofReal (1-ℓ*u-u^2))*NNReal.pi := by
      rw [lintegral_mul_const _ (by fun_prop)]
      congr 1
      have hInc : Ioc L h ⊆ Ioi (-δ) :=
        fun _ hu => (show -δ ≤ L by rw [hL]; exact le_max_left _ _).trans_lt hu.1
      rw [← inter_eq_left.mpr hInc, ← setLIntegral_indicator measurableSet_Ioc]
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro u hu
      by_cases hcut : u ∈ Ioc L h
      · rw [indicator_of_mem hcut]
      · rw [indicator_of_notMem hcut]
        apply (ENNReal.ofReal_eq_zero).mpr
        rw [hFactor]
        by_cases he : u ≤ h
        · have huL : u ≤ L := le_of_not_gt fun ht => hcut ⟨ht, he⟩
          have hum : u ≤ m := by
            change -δ < u at hu
            rw [hL, le_max_iff] at huL
            exact huL.resolve_left (not_le.mpr hu)
          exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr he) (sub_nonpos.mpr hum)
        · have hhu : h ≤ u := le_of_not_ge he
          exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hhu)
            (sub_nonneg.mpr (hm.trans (hh.le.trans hhu)))
    _ = _ := by
      congr 1
      have hCont : Continuous (fun u : ℝ => 1-ℓ*u-u^2) := by fun_prop
      have hInt := hCont.intervalIntegrable (μ := volume) L h
      have hNonneg : 0 ≤ᵐ[volume.restrict (Ioc L h)] fun u : ℝ => 1-ℓ*u-u^2 := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        rw [hFactor]
        exact mul_nonneg (sub_nonneg.mpr hu.2)
          (sub_nonneg.mpr ((show m ≤ L by rw [hL]; exact le_max_right _ _).trans hu.1.le))
      rw [← ofReal_integral_eq_lintegral_ofReal
         ((intervalIntegrable_iff_integrableOn_Ioc_of_le hLo).1 hInt) hNonneg,
        ← intervalIntegral.integral_of_le hLo]
      congr 1
      have hOne : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume L h :=
        continuous_const.intervalIntegrable _ _
      have hLinear : IntervalIntegrable (fun u : ℝ => ℓ*u) volume L h :=
        (by fun_prop : Continuous fun u : ℝ => ℓ*u).intervalIntegrable _ _
      have hSquare : IntervalIntegrable (fun u : ℝ => u^2) volume L h :=
        (by fun_prop : Continuous fun u : ℝ => u^2).intervalIntegrable _ _
      rw [intervalIntegral.integral_sub (hOne.sub hLinear) hSquare,
        intervalIntegral.integral_sub hOne hLinear, intervalIntegral.integral_const,
        intervalIntegral.integral_const_mul, integral_id, integral_pow]
      dsimp [primitive]
      norm_num
      ring

private theorem region_mono {ℓ₁ ℓ₂ δ₁ δ₂ : ℝ} (hℓ : ℓ₂ ≤ ℓ₁) (hδ : δ₁ ≤ δ₂)
    (hℓ₂ : 0 ≤ ℓ₂) (hcomp : ℓ₁*δ₁ = 0) : region ℓ₁ δ₁ ⊆ region ℓ₂ δ₂ := by
  rintro p ⟨hSide, hBody⟩
  refine ⟨by linarith only [hSide, hδ], ?_⟩
  have hTerm : ℓ₂*p.1 ≤ ℓ₁*p.1 := by
    by_cases hp : 0 ≤ p.1
    · exact mul_le_mul_of_nonneg_right hℓ hp
    · rcases mul_eq_zero.mp hcomp with hZero | hZero
      · rw [hZero] at hℓ ⊢
        rw [le_antisymm hℓ hℓ₂]
      · exact False.elim (by rw [hZero, neg_zero] at hSide; exact hp hSide)
  change ℓ₂*p.1+p.1^2+p.2.1^2+p.2.2^2 < 1
  linarith only [hTerm, hBody]

private theorem region_measurable (ℓ δ : ℝ) : MeasurableSet (region ℓ δ) := by
  apply MeasurableSet.inter
  · exact measurableSet_le measurable_const measurable_fst
  · exact measurableSet_lt
      (f := fun p : ℝ × ℝ × ℝ => ℓ*p.1 + p.1^2 + p.2.1^2 + p.2.2^2)
      (by fun_prop) measurable_const

private def law (ℓ δ : ℝ) : Measure (ℝ × ℝ × ℝ) := volume.restrict (region ℓ δ)

private theorem law_finite {ℓ δ : ℝ} (hℓ : 0 ≤ ℓ) (hδ : 0 ≤ δ) : IsFiniteMeasure (law ℓ δ) :=
  ⟨by
    rw [law, Measure.restrict_apply_univ, region_volume hℓ hδ]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.coe_lt_top⟩

private theorem law_mass_active {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    (law ℓ 0).real univ = Real.pi * (upperRoot ℓ) * (3+(upperRoot ℓ)^2)/6 := by
  obtain ⟨hPos, hRoot⟩ := upper_spec ℓ
  have hL : lowerEndpoint ℓ 0 = 0 := by
    unfold lowerEndpoint
    rw [neg_zero, max_eq_left]
    linarith
  have hPrim : primitive ℓ (upperRoot ℓ) - primitive ℓ 0 = upperRoot ℓ*(3+(upperRoot ℓ)^2)/6 := by
    unfold primitive
    ring_nf
    linear_combination -(upperRoot ℓ/2) * hRoot
  rw [Measure.real, law, Measure.restrict_apply_univ, region_volume hℓ le_rfl, hL, hPrim,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  rw [show ((NNReal.pi : ℝ≥0∞).toReal) = Real.pi by rfl]
  ring

private theorem law_mass_inactive {δ : ℝ} (hδ : 0 ≤ δ) :
    (law 0 δ).real univ = Real.pi * (2 + 3*min δ 1 - (min δ 1)^3)/3 := by
  have hh : upperRoot 0 = 1 := by norm_num [upperRoot]
  have hL : lowerEndpoint 0 δ = -(min δ 1) := by
    simp only [lowerEndpoint, hh, neg_zero, zero_sub]
    rcases le_total δ 1 with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]
    · rw [min_eq_right h, max_eq_right (by linarith)]
  have hM : 0 ≤ min δ 1 := le_min hδ zero_le_one
  have hm : min δ 1 ≤ 1 := min_le_right _ _
  have hs : (min δ 1)^3 ≤ min δ 1 := calc
    (min δ 1)^3 = min δ 1 * (min δ 1)^2 := by ring
    _ ≤ min δ 1 * 1 :=
      mul_le_mul_of_nonneg_left (pow_le_one₀ hM hm) hM
    _ = min δ 1 := mul_one _
  have hPrim :
      primitive 0 1 - primitive 0 (-(min δ 1)) =
        (2 + 3*min δ 1 - (min δ 1)^3)/3 := by
    unfold primitive
    ring
  rw [Measure.real, law, Measure.restrict_apply_univ, region_volume le_rfl hδ, hh, hL, hPrim,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith only [hM, hs])]
  rw [show ((NNReal.pi : ℝ≥0∞).toReal) = Real.pi by rfl]
  ring

private theorem nested_uniform_law {T : Type*} [MeasurableSpace T]
    {μ : Measure T} {small large : Set T} (hSmall : MeasurableSet small)
    (hLarge : MeasurableSet large) (hSub : small ⊆ large) (hFinite : μ large ≠ ∞)
    (hPositive : 0 < μ.real small) :
    let first := μ.restrict small
    let second := μ.restrict large
    let dist (E : Set T) := |first.real E / first.real univ - second.real E / second.real univ|
    (∀ E, MeasurableSet E → dist E ≤ 1 - first.real univ / second.real univ) ∧
    dist (large \ small) = 1 - first.real univ / second.real univ := by
  intro first second dist
  have hSmallFin : μ small ≠ ∞ := ne_top_of_le_ne_top hFinite (measure_mono hSub)
  let : IsFiniteMeasure first := ⟨by
    rw [show first = μ.restrict small by rfl, Measure.restrict_apply_univ]
    exact lt_top_iff_ne_top.mpr hSmallFin⟩
  let : IsFiniteMeasure second := ⟨by
    rw [show second = μ.restrict large by rfl, Measure.restrict_apply_univ]
    exact lt_top_iff_ne_top.mpr hFinite⟩
  have hSubRestrict : first ≤ second := Measure.restrict_mono hSub le_rfl
  have hPos : 0 < first.real univ := by
    simpa [first, Measure.real, Measure.restrict_apply_univ] using hPositive
  refine ⟨fun E hE => ?_, ?_⟩
  · exact D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactSlackDistribution.normalized_event_distance_of_measure_brackets
      first first second second le_rfl hSubRestrict hSubRestrict le_rfl hPos E hE
  · let D := large \ small
    have hD : MeasurableSet D := hLarge.diff hSmall
    have hZero : first.real D = 0 := by
      simp only [first, Measure.real, Measure.restrict_apply hD]
      have hEmpty : D ∩ small = ∅ := by
        ext x
        simp only [D, mem_inter_iff, mem_sdiff, mem_empty_iff_false]
        tauto
      rw [hEmpty, measure_empty, ENNReal.toReal_zero]
    have hFull : second.real small = first.real univ := by
      simp [first, second, Measure.real, Measure.restrict_apply hSmall,
        inter_eq_left.mpr hSub]
    have hCompl : second.real D = second.real univ - first.real univ := by
      rw [← hFull, ← measureReal_compl hSmall]
      simp only [D, second, Measure.real, Measure.restrict_apply hD, Measure.restrict_apply hSmall.compl]
      congr 2
      ext x
      simp only [mem_inter_iff, mem_sdiff, mem_compl_iff]
      tauto
    have hSecond : 0 < second.real univ :=
      hPos.trans_le (ENNReal.toReal_mono (measure_ne_top _ _) (hSubRestrict univ))
    change |first.real D / _ - second.real D / _| = _
    rw [hZero, zero_div, zero_sub, abs_neg, abs_of_nonneg (by positivity), hCompl, sub_div,
      div_self hSecond.ne']

/-- The joint reference region at a signed, scaled cap offset. -/
def contactOffsetRegion (c : ℝ) := region (2*max (-c) 0) (max c 0)

private theorem family_monotone : Monotone contactOffsetRegion := by
  intro c d h
  apply region_mono
  · exact mul_le_mul_of_nonneg_left (max_le_max (neg_le_neg h) le_rfl) (by norm_num)
  · exact max_le_max h le_rfl
  · exact mul_nonneg (by norm_num) (le_max_right _ _)
  · by_cases hc : 0 ≤ c
    · simp [max_eq_right (neg_nonpos.mpr hc)]
    · simp [max_eq_right (le_of_not_ge hc)]

open Filter Topology

private def mass (c : ℝ) : ℝ := volume.real (contactOffsetRegion c)

/-- Normalized Lebesgue probability on the joint reference region. -/
def contactOffsetProbability (c : ℝ) (E : Set (ℝ × ℝ × ℝ)) : ℝ :=
  (volume.restrict (contactOffsetRegion c)).real E / mass c

private theorem family_measurable (c : ℝ) : MeasurableSet (contactOffsetRegion c) := region_measurable .. 

private theorem mass_formula (c : ℝ) :
    mass c = Real.pi * max 0
      (primitive (2*max (-c) 0) (upperRoot (2*max (-c) 0)) -
        primitive (2*max (-c) 0) (lowerEndpoint (2*max (-c) 0) (max c 0))) := by
  have hℓ : 0 ≤ 2*max (-c) 0 := mul_nonneg (by norm_num) (le_max_right _ _)
  have hδ : 0 ≤ max c 0 := le_max_right _ _
  rw [mass, contactOffsetRegion, Measure.real, region_volume hℓ hδ, ENNReal.toReal_mul, ENNReal.toReal_ofReal',
    show ((NNReal.pi : ℝ≥0∞).toReal) = Real.pi by rfl]
  rw [max_comm, mul_comm]

private theorem mass_continuous : Continuous mass := by
  have eq : mass = fun c => Real.pi * max 0
      (primitive (2*max (-c) 0) (upperRoot (2*max (-c) 0)) -
        primitive (2*max (-c) 0) (lowerEndpoint (2*max (-c) 0) (max c 0))) := funext mass_formula
  rw [eq]
  simp only [primitive, upperRoot, lowerEndpoint]
  fun_prop

private theorem mass_active {c : ℝ} (hc : c ≤ 0) :
    mass c = Real.pi * upperRoot (-2*c) * (3+(upperRoot (-2*c))^2)/6 := by
  have hEq : 2 * -c = -2*c := by ring
  unfold mass contactOffsetRegion
  rw [max_eq_left (neg_nonneg.mpr hc), max_eq_right hc, hEq]
  simpa [law, Measure.real, Measure.restrict_apply_univ] using
    (law_mass_active (ℓ := -2*c) (by linarith only [hc]))

private theorem mass_inactive {c : ℝ} (hc : 0 ≤ c) :
    mass c = Real.pi * (2 + 3*min c 1 - (min c 1)^3)/3 := by
  unfold mass contactOffsetRegion
  rw [max_eq_right (neg_nonpos.mpr hc), max_eq_left hc, mul_zero]
  simpa [law, Measure.real, Measure.restrict_apply_univ] using law_mass_inactive hc

private theorem mass_positive (c : ℝ) : 0 < mass c := by
  rcases le_total c 0 with hc | hc
  · rw [mass_active hc]
    have : 0 < upperRoot (-2*c) := (upper_spec _).1
    positivity
  · rw [mass_inactive hc]
    have hM : 0 ≤ min c 1 := le_min hc zero_le_one
    have hm : min c 1 ≤ 1 := min_le_right _ _
    have hs : (min c 1)^3 ≤ min c 1 := calc
      (min c 1)^3 = min c 1 * (min c 1)^2 := by ring
      _ ≤ min c 1 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hM hm) hM
      _ = min c 1 := mul_one _
    exact div_pos (mul_pos Real.pi_pos (by linarith only [hM, hs])) (by norm_num)

private theorem family_finite (c : ℝ) : volume (contactOffsetRegion c) ≠ ∞ := by
  have hℓ : 0 ≤ 2*max (-c) 0 := mul_nonneg (by norm_num) (le_max_right _ _)
  have hδ : 0 ≤ max c 0 := le_max_right _ _
  rw [contactOffsetRegion, region_volume hℓ hδ]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top

private theorem family_event_distance {c d : ℝ} (hc : c ≤ d) :
    (∀ E, MeasurableSet E → |contactOffsetProbability c E - contactOffsetProbability d E| ≤ 1 - mass c / mass d) ∧
    |contactOffsetProbability c (contactOffsetRegion d \ contactOffsetRegion c) - contactOffsetProbability d (contactOffsetRegion d \ contactOffsetRegion c)| = 1 - mass c / mass d := by
  simpa [contactOffsetProbability, mass, Measure.real, Measure.restrict_apply_univ] using
    nested_uniform_law (family_measurable c) (family_measurable d) (family_monotone hc)
      (family_finite d) (mass_positive c)

private theorem family_events_bound (c d : ℝ) (E : Set (ℝ × ℝ × ℝ)) (hE : MeasurableSet E) :
    |contactOffsetProbability c E - contactOffsetProbability d E| ≤ 1 - mass (min c d) / mass (max c d) := by
  rcases le_total c d with h | h
  · rw [min_eq_left h, max_eq_right h]
    exact (family_event_distance h).1 E hE
  · rw [min_eq_right h, max_eq_left h, abs_sub_comm]
    exact (family_event_distance h).1 E hE

private theorem family_events_bound_tendsto (d : ℝ) :
    Tendsto (fun c => 1 - mass (min c d) / mass (max c d)) (𝓝 d) (𝓝 0) := by
  have hCont : Continuous (fun c => 1 - mass (min c d) / mass (max c d)) := by
    refine continuous_const.sub
      ((mass_continuous.comp (continuous_id.min continuous_const)).div
        (mass_continuous.comp (continuous_id.max continuous_const)) ?_)
    exact fun c => (mass_positive (max c d)).ne'
  simpa [(mass_positive d).ne'] using (hCont.continuousAt (x := d)).tendsto

/-- The scaled centered depth and signed-angle coordinates. -/
def contactOffsetChart (A D u v w : ℝ) (x : ℝ × ℝ) (p : (ℝ × ℝ) × ℝ) : ℝ × ℝ × ℝ :=
  (u*((p.1.2-x.2)-(p.1.1-x.1)),
    v*((A*(p.1.1-x.1)+D*(p.1.2-x.2))/(A+D)), w*p.2)

private theorem chart_volume {A D u v w : ℝ} (hAD : 0 < A+D)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (x : ℝ × ℝ) :
    (volume : Measure ((ℝ × ℝ) × ℝ)).map (contactOffsetChart A D u v w x) =
      ENNReal.ofReal (u⁻¹*(v⁻¹*w⁻¹)) • (volume : Measure (ℝ × ℝ × ℝ)) := by
  let depth (z : ℝ × ℝ) :=
    ((z.2-x.2)-(z.1-x.1), (A*(z.1-x.1)+D*(z.2-x.2))/(A+D))
  let center (p : (ℝ × ℝ) × ℝ) := ((depth p.1).1,(depth p.1).2,p.2)
  let stretch (p : ℝ × ℝ × ℝ) := (u*p.1,v*p.2.1,w*p.2.2)
  have hCenter : MeasurePreserving center := by
    exact (volume_preserving_prodAssoc (α₁ := ℝ) (β₁ := ℝ) (γ₁ := ℝ)).comp
      ((centered_coordinates_preserving A D hAD x).prod (MeasurePreserving.id volume))
  have hStretch : Measurable stretch := by unfold stretch; fun_prop
  have hComp : contactOffsetChart A D u v w x = stretch ∘ center := rfl
  rw [hComp, ← Measure.map_map hStretch hCenter.measurable, hCenter.map_eq]
  have hScale (c : ℝ) : Measurable fun r : ℝ => c*r := by fun_prop
  let V : Measure ℝ := volume
  change ((V.prod (V.prod V)).map (Prod.map (fun z => u*z)
    (Prod.map (fun z => v*z) (fun z => w*z)))) =
      ENNReal.ofReal (u⁻¹*(v⁻¹*w⁻¹)) • (V.prod (V.prod V))
  rw [← Measure.map_prod_map _ _ (hScale u) ((hScale v).prodMap (hScale w)),
    ← Measure.map_prod_map _ _ (hScale v) (hScale w)]
  simp only [V, Real.map_volume_mul_left hu.ne', Real.map_volume_mul_left hv.ne',
    Real.map_volume_mul_left hw.ne', abs_of_pos (inv_pos.mpr hu),
    abs_of_pos (inv_pos.mpr hv), abs_of_pos (inv_pos.mpr hw),
    Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    ENNReal.ofReal_mul (inv_nonneg.mpr hu.le), ENNReal.ofReal_mul (inv_nonneg.mpr hv.le)]
  congr 1
  simp only [mul_comm]

private theorem chart_preimage {A D G μ ε : ℝ}
    (hA : 0 < A) (hD : 0 < D) (hG : 0 < G) (hε : 0 < ε)
    (x : ℝ × ℝ) (hComp : μ*(x.2-x.1)=0) :
    let C := A+D
    let a := A*D/C
    let u := Real.sqrt (a/ε)
    let v := Real.sqrt (C/ε)
    let w := Real.sqrt (G/ε)
    let ℓ := μ/Real.sqrt (a*ε)
    let δ := (x.2-x.1)*u
    contactOffsetChart A D u v w x ⁻¹' region ℓ δ = centeredSublevel A D G μ x ε := by
  intro C a u v w ℓ δ
  have hC : 0 < C := add_pos hA hD
  have ha : 0 < a := by dsimp [a]; positivity
  have hu : 0 < u := Real.sqrt_pos.2 (div_pos ha hε)
  have huSq : u^2 = a/ε := Real.sq_sqrt (div_nonneg ha.le hε.le)
  have hvSq : v^2 = C/ε := Real.sq_sqrt (div_nonneg hC.le hε.le)
  have hwSq : w^2 = G/ε := Real.sq_sqrt (div_nonneg hG.le hε.le)
  have hRoot : Real.sqrt (a*ε) = u*ε := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hu.le hε.le)).mp
    rw [Real.sq_sqrt (mul_nonneg ha.le hε.le), mul_pow, huSq]
    field_simp [hε.ne']
  have hMul : ℓ*u = μ/ε := by
    dsimp [ℓ]
    rw [hRoot]
    field_simp [hε.ne', hu.ne']
  ext z
  let r := z.1.1-x.1
  let q := z.1.2-x.2
  let T := (A*r+D*q)/C
  have hDiag : A*r^2+D*q^2 = C*T^2+a*(q-r)^2 := by
    dsimp [C, T, a]
    field_simp [(add_pos hA hD).ne']
    ring
  have hSlack : z.1.2-z.1.1 = q-r+(x.2-x.1) := by dsimp [r, q]; ring
  have hShift : μ*(z.1.2-z.1.1) = μ*(q-r) := by rw [hSlack, mul_add, hComp, add_zero]
  change (-δ ≤ u*(q-r) ∧
      ℓ*(u*(q-r))+(u*(q-r))^2+(v*T)^2+(w*z.2)^2 < 1) ↔
    (z.1.1 ≤ z.1.2 ∧ μ*(z.1.2-z.1.1)+A*r^2+D*q^2+G*z.2^2 < ε)
  have hSide : -δ ≤ u*(q-r) ↔ z.1.1 ≤ z.1.2 := by
    dsimp [δ]
    rw [show -((x.2-x.1)*u) = u*(-(x.2-x.1)) by ring,
      mul_le_mul_iff_right₀ hu]
    constructor <;> intro hz <;> linarith only [hSlack, hz]
  have hBody : ℓ*(u*(q-r))+(u*(q-r))^2+(v*T)^2+(w*z.2)^2 =
      (μ*(z.1.2-z.1.1)+A*r^2+D*q^2+G*z.2^2)/ε := by
    rw [← mul_assoc ℓ, hMul, mul_pow, mul_pow, mul_pow, huSq, hvSq, hwSq, hShift]
    field_simp [hε.ne']
    linear_combination -hDiag
  rw [hSide, hBody, div_lt_iff₀ hε, one_mul]

private theorem family_eq_region {ℓ δ : ℝ} (hℓ : 0 ≤ ℓ) (hδ : 0 ≤ δ) (hComp : ℓ*δ = 0) :
    contactOffsetRegion (δ-ℓ/2) = region ℓ δ := by
  rcases mul_eq_zero.mp hComp with h | h
  · subst ℓ
    simp [contactOffsetRegion, max_eq_left hδ, max_eq_right (neg_nonpos.2 hδ)]
  · subst δ
    have h : 0 ≤ ℓ/2 := by positivity
    simp [contactOffsetRegion, max_eq_left h, max_eq_right (neg_nonpos.2 h), show 2*(ℓ/2)=ℓ by ring]

private theorem reference_chart {A D G μ ε : ℝ}
    (hA : 0 < A) (hD : 0 < D) (hG : 0 < G) (hε : 0 < ε)
    (x : ℝ × ℝ) (hμ : 0 ≤ μ) (hs : 0 ≤ x.2-x.1) (hComp : μ*(x.2-x.1)=0) :
    let C := A+D
    let a := A*D/C
    let u := Real.sqrt (a/ε)
    let v := Real.sqrt (C/ε)
    let w := Real.sqrt (G/ε)
    let ℓ := μ/Real.sqrt (a*ε)
    let δ := (x.2-x.1)*u
    let reference := (volume : Measure ((ℝ × ℝ) × ℝ)).restrict
      (centeredSublevel A D G μ x ε)
    Measurable (contactOffsetChart A D u v w x) ∧
    (reference.map (contactOffsetChart A D u v w x) =
      ENNReal.ofReal ((u*v*w)⁻¹) • (volume : Measure (ℝ × ℝ × ℝ)).restrict (contactOffsetRegion (δ-ℓ/2))) ∧
    ∀ E, MeasurableSet E →
      reference.real (contactOffsetChart A D u v w x ⁻¹' E) / reference.real univ = contactOffsetProbability (δ-ℓ/2) E := by
  intro C a u v w ℓ δ reference
  have hC : 0 < C := add_pos hA hD
  have ha : 0 < a := by dsimp [a]; positivity
  have hu : 0 < u := Real.sqrt_pos.2 (div_pos ha hε)
  have hv : 0 < v := Real.sqrt_pos.2 (div_pos hC hε)
  have hw : 0 < w := Real.sqrt_pos.2 (div_pos hG hε)
  have hℓ : 0 ≤ ℓ := div_nonneg hμ (Real.sqrt_nonneg _)
  have hδ : 0 ≤ δ := mul_nonneg hs hu.le
  have hCompNorm : ℓ*δ = 0 := by
    dsimp only [ℓ, δ]
    rw [div_mul_eq_mul_div, ← mul_assoc, hComp, zero_mul, zero_div]
  let f := contactOffsetChart A D u v w x
  have hMeas : Measurable f := by
    show Measurable (contactOffsetChart A D u v w x)
    unfold contactOffsetChart
    fun_prop
  have hPre : f ⁻¹' contactOffsetRegion (δ-ℓ/2) = centeredSublevel A D G μ x ε := by
    rw [family_eq_region hℓ hδ hCompNorm]
    exact chart_preimage hA hD hG hε x hComp
  have hScale : 0 < (u*v*w)⁻¹ := inv_pos.2 (mul_pos (mul_pos hu hv) hw)
  have hMap : reference.map f =
      ENNReal.ofReal ((u*v*w)⁻¹) • (volume : Measure (ℝ × ℝ × ℝ)).restrict (contactOffsetRegion (δ-ℓ/2)) := by
    dsimp only [reference]
    rw [← hPre, ← Measure.restrict_map hMeas (family_measurable _),
      chart_volume hC hu hv hw x, Measure.restrict_smul]
    simp only [mul_inv_rev, mul_comm, mul_assoc]
  refine ⟨hMeas, hMap, fun E hE => ?_⟩
  have hEvent : (reference.map f).real E = reference.real (f ⁻¹' E) := by
    simp only [Measure.real, Measure.map_apply hMeas hE]
  have hTotal : (reference.map f).real univ = reference.real univ := by
    simp only [Measure.real, Measure.map_apply hMeas MeasurableSet.univ, preimage_univ]
  rw [← hEvent, ← hTotal, hMap, measureReal_ennreal_smul_apply, measureReal_ennreal_smul_apply,
    ENNReal.toReal_ofReal hScale.le, mul_div_mul_left _ _ hScale.ne']
  simp only [contactOffsetProbability, mass, Measure.real, Measure.restrict_apply_univ]

open scoped Topology

private theorem cuts_agree
    {k : ℝ} {W V : ℝ → ℝ}
    (hW : Tendsto W (𝓝[>] 0) (𝓝 k)) (hV : Tendsto V (𝓝[>] 0) (𝓝 k))
    (hLocal : ∀ᶠ p in 𝓝 ((0,k) : ℝ × ℝ), 0 < p.1 →
       ∃ v : ℝ, (v = 1 ↔ p.2 ≤ W p.1) ∧
       (1-1/2)*p.1*max 0 (p.2-V p.1) ≤ 1-v ∧
       1-v ≤ (1+1/2)*p.1*max 0 (p.2-V p.1)) :
    W =ᶠ[𝓝[>] 0] V := by
  apply D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactDeficit.nearby_lower_cuts_eq hW hV
  filter_upwards [hLocal] with p hp
  intro ht
  obtain ⟨v, hW, hLo, hHi⟩ := hp ht
  rw [← hW]
  constructor
  · intro hv
    by_contra! hbad
    have hpos : 0 < (1-1/2)*p.1*max 0 (p.2-V p.1) :=
      mul_pos (mul_pos (by norm_num) ht) (lt_max_of_lt_right (sub_pos.2 hbad))
    linarith only [hLo,hpos,hv]
  · intro h
    have hOff : max 0 (p.2-V p.1) = 0 := max_eq_left (sub_nonpos.2 h)
    rw [hOff, mul_zero] at hLo hHi
    linarith only [hLo,hHi]

private theorem shape_error {a ε d μ s ζ : ℝ} (ha : 0 < a) (hε : 0 < ε)
    (hμ : |μ - (2*a)*max 0 (-d)| ≤ (2*a*ζ)*max 0 (-d))
    (hs : (1-ζ)*max 0 d ≤ s ∧ s ≤ (1+ζ)*max 0 d) :
    |s*Real.sqrt (a/ε) - (μ/Real.sqrt (a*ε))/2 - Real.sqrt a*(d/Real.sqrt ε)| ≤
      ζ*|Real.sqrt a*(d/Real.sqrt ε)| := by
  let u := Real.sqrt (a/ε)
  let w := Real.sqrt (a*ε)
  have hu : 0 < u := Real.sqrt_pos.2 (div_pos ha hε)
  have hw : 0 < w := Real.sqrt_pos.2 (mul_pos ha hε)
  have hεroot : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε
  have hProduct : a/w = u := by
    dsimp only [w, u]
    rw [Real.sqrt_mul ha.le, Real.sqrt_div ha.le]
    field_simp [(Real.sqrt_pos.2 ha).ne', hεroot.ne']
    exact (Real.sq_sqrt ha.le).symm
  have hScale : Real.sqrt a*(d/Real.sqrt ε) = u*d := by
    dsimp only [u]
    rw [Real.sqrt_div ha.le]
    ring
  have hSlack : |s - max 0 d| ≤ ζ*max 0 d := by
    apply abs_le.mpr
    constructor <;> linarith only [hs.1,hs.2]
  have hMultiplier :
      |μ/w/2 - u*max 0 (-d)| ≤ u*ζ*max 0 (-d) := by
    have hScaleMul : u*max 0 (-d) = ((2*a)*max 0 (-d))/(2*w) := by
      rw [← hProduct]
      ring
    rw [hScaleMul, div_div, mul_comm w 2, ← sub_div, abs_div, abs_of_pos (mul_pos (by norm_num) hw)]
    apply (div_le_iff₀ (mul_pos (by norm_num) hw)).2
    convert hμ using 1
    rw [← hProduct]
    field_simp [hw.ne']
  have hRel : max 0 d - max 0 (-d) = d := by
    rcases le_total d 0 with h | h
    · simp [max_eq_left h, max_eq_right (neg_nonneg.2 h)]
    · simp [max_eq_right h, max_eq_left (neg_nonpos.2 h)]
  have hSum : max 0 d + max 0 (-d) = |d| := by
    rcases le_total d 0 with h | h
    · simp [max_eq_left h, max_eq_right (neg_nonneg.2 h), abs_of_nonpos h]
    · simp [max_eq_right h, max_eq_left (neg_nonpos.2 h), abs_of_nonneg h]
  rw [hScale]
  calc
    |s*u - μ/w/2 - u*d| =
        |(s-max 0 d)*u - (μ/w/2-u*max 0 (-d))| := by
      congr 1
      linear_combination u*hRel
    _ ≤ |(s-max 0 d)*u| + |μ/w/2-u*max 0 (-d)| := (abs_sub_le _ 0 _).trans_eq (by simp only [sub_zero, zero_sub, abs_neg])
    _ ≤ ζ*max 0 d*u + u*ζ*max 0 (-d) := by
      rw [abs_mul, abs_of_pos hu]
      exact add_le_add (mul_le_mul_of_nonneg_right hSlack hu.le) hMultiplier
    _ = ζ*|u*d| := by rw [abs_mul, abs_of_pos hu, ← hSum]; ring

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap WeightedCappedLimit QuarticDepthInfima JointDirectionReduction
open MovingCapWeakGap.ContactProfile MovingCapWeakGap.ContactCurve
open MovingCapWeakGap.ContactDeficit MovingCapWeakGap.ContactMultiplier
open MovingCapWeakGap.SignedJointDistribution
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition

set_option maxHeartbeats 1200000 in
private theorem optimizer_shape {rho : ℝ} (hRoot : anchorRadialNumerator rho = 0) :
    let A := 5*anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let a := A*D/(A+D)
    let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
    let H := contactHessian rho
    let Q := contactInfimum rho
    ∃ W : ℝ → ℝ, W 0 = k ∧ ContDiffAt ℝ 2 W 0 ∧
      (∀ᶠ p in 𝓝 ((0,k) : ℝ × ℝ), 0 < p.1 →
        ∃ y ∈ cappedUnitDirections, H p y = Q p ∧
          ∀ z ∈ cappedUnitDirections, H p z = Q p →
            z.1 = y.1 ∧ (z.1.2 = 1 ↔ p.2 ≤ W p.1)) ∧
      ∀ ζ ∈ Ioo (0 : ℝ) 1, ∀ᶠ p in 𝓝 ((0,k) : ℝ × ℝ), 0 < p.1 →
        ∀ y ∈ cappedUnitDirections, H p y = Q p →
          let x := scaledDepth p.1 y.1
          let μ := (movingGradient rho (p,x)).2
          ∀ ε > 0,
            let c := (x.2-x.1)*Real.sqrt (a/ε)-(μ/Real.sqrt (a*ε))/2
            let offset := Real.sqrt a*((p.2-W p.1)/Real.sqrt ε)
            |c-offset| ≤ ζ*|offset| := by
  intro A D a k H Q
  obtain ⟨_,hA,_,hD,_,_⟩ := moving_stationary_branch hRoot (k := k) rfl
  have ha : 0 < a := by
    have hB : 0 < A := by dsimp [A]; positivity
    dsimp [a]
    positivity
  obtain ⟨W, _, _, hW0, hWDiff, hContact, hMultiplier⟩ := moving_cap_contact_multiplier hRoot
  obtain ⟨V, hV0, hVDeriv, _, hDeficit, _⟩ := moving_cap_contact_deficit hRoot
  change W 0 = k at hW0
  change V 0 = k at hV0
  have hW : Tendsto W (𝓝[>] 0) (𝓝 k) :=
    hW0 ▸ hWDiff.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hV : Tendsto V (𝓝[>] 0) (𝓝 k) :=
    hV0 ▸ hVDeriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hHalf : (1/2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hEq : W =ᶠ[𝓝[>] 0] V := by
    apply cuts_agree hW hV
    filter_upwards [hContact, hDeficit _ hHalf] with p hC hD
    intro ht
    obtain ⟨y, hy, hMin, hAll⟩ := hC ht
    have hDy := hD ht y hy hMin
    exact ⟨y.1.2, (hAll y hy hMin).2, hDy⟩
  have hEqPos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < t → W t = V t :=
    eventually_nhdsWithin_iff.1 hEq
  have hEqP : ∀ᶠ p in 𝓝 ((0,k) : ℝ × ℝ), 0 < p.1 → W p.1 = V p.1 :=
    (show Tendsto (fun p : ℝ × ℝ => p.1) (𝓝 (0,k)) (𝓝 0) from
      continuous_fst.continuousAt).eventually hEqPos
  refine ⟨W,hW0,hWDiff,hContact,?_⟩
  intro ζ hζ
  have hTol : 0 < 2*a*ζ := mul_pos (mul_pos (by norm_num) ha) hζ.1
  filter_upwards [hMultiplier (2*a*ζ) hTol, hDeficit ζ hζ, hEqP] with p hM hD hWV
  intro ht y hy hMin x μ ε hε c offset
  have hμ := (hM ht y hy hMin).2.2.2.1
  change |μ - (2*A*D/(A+D))*max 0 (W p.1-p.2)| ≤
    (2*a*ζ)*max 0 (W p.1-p.2) at hμ
  have hCoeff : 2*A*D/(A+D) = 2*a := by dsimp [a]; ring
  rw [hCoeff, show W p.1-p.2 = -(p.2-W p.1) by ring] at hμ
  have hs := hD ht y hy hMin
  rw [← hWV ht] at hs
  have hDepth : x.2-x.1 = (1-y.1.2)/p.1 := by
    dsimp [x, scaledDepth]
    field_simp [ht.ne']
    ring
  apply shape_error ha hε hμ
  rw [hDepth, le_div_iff₀ ht, div_le_iff₀ ht]
  simpa only [mul_right_comm] using hs

set_option maxHeartbeats 1600000 in
/-- Along a finite scaled cap offset, the signed sample probabilities approach the corresponding uniform law. -/
theorem moving_cap_contact_offset_joint_distribution :
    let readH (input : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ)) :=
      let (cap,weight,depth,dir) := input
      lineHessian (normalizeCost 1 0 weight cap) depth dir
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    let A := 5*anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let C := A+D
    let a := A*D/C
    let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
    let G := jointSeparation rho (0,k,k)
    let H (p : ℝ × ℝ) (y : (ℝ × ℝ) × (ℝ × ℝ)) :=
      readH (capAt rho p,p.1^5,y.1,y.2)
    let Q (p : ℝ × ℝ) := sInf (H p '' cappedUnitDirections)
    ∃ W : ℝ → ℝ, W 0 = k ∧ ContDiffAt ℝ 2 W 0 ∧
      (∀ᶠ p in 𝓝 ((0,k) : ℝ × ℝ), 0 < p.1 →
        ∃ y ∈ cappedUnitDirections, H p y = Q p ∧
          ∀ z ∈ cappedUnitDirections, H p z = Q p →
            z.1 = y.1 ∧ (z.1.2 = 1 ↔ p.2 ≤ W p.1)) ∧
      ∀ {t Wcap threshold : ℝ → ℝ} {κ : ℝ},
        Tendsto (fun i => (t i,Wcap i)) (𝓝[>] 0) (𝓝 (0,k)) →
        Tendsto threshold (𝓝[>] 0) (𝓝 0) →
        (∀ᶠ i in 𝓝[>] 0, 0 < t i ∧ 0 < threshold i) →
        Tendsto (fun i => (Wcap i-W (t i))/Real.sqrt (threshold i)) (𝓝[>] 0) (𝓝 κ) →
        ∀ η > 0, ∀ᶠ i in 𝓝[>] 0,
          let p := (t i, Wcap i)
          let ε := threshold i
          ∃ y ∈ cappedUnitDirections, H p y = Q p ∧
            let x := scaledDepth p.1 y.1
            let raw (z : (ℝ × ℝ) × ℝ) :=
              let dir := angleDirection y.2 z.2
              (scaledDepth p.1 z.1, (y.2.1*dir.2-y.2.2*dir.1)/p.1)
            let f := contactOffsetChart A D (Real.sqrt (a/ε)) (Real.sqrt (C/ε)) (Real.sqrt (G/ε)) x
            let samples := contactSamples (H p) y.2 (Q p+ε*p.1^2)
            let measure := (volume : Measure (ℝ × ℝ)).prod
              ((volume : Measure ℝ).restrict (Ioc (-(Real.pi/2)) (3*Real.pi/2)))
            let actual := (measure.restrict samples).map (f ∘ raw)
            0 < actual.real univ ∧
            ∀ E, MeasurableSet E →
              |actual.real E / actual.real univ - contactOffsetProbability (Real.sqrt a*κ) E| ≤ η := by
  intro readH rho hRoot A D C a k G H Q
  obtain ⟨hρ,hBase,_,hD,hk,_⟩ := moving_stationary_branch hRoot (k := k) rfl
  have hA : 0 < A := by dsimp [A]; positivity
  have hC : 0 < C := add_pos hA hD
  have ha : 0 < a := by dsimp [a]; positivity
  have hG : 0 < G := by
    obtain ⟨_,_,hg,_⟩ := moving_joint_profile_extension (w := k) (q := k) hρ hk.ne'
    simpa [G, movingCap] using hg
  obtain ⟨W,hW,hSmooth,hContact,hShape⟩ := optimizer_shape hRoot
  refine ⟨W,hW,hSmooth,hContact,?_⟩
  intro t Wcap threshold κ hPath hThreshold hPos hOffset η hη
  let target := Real.sqrt a*κ
  let offset (i : ℝ) := Real.sqrt a*((Wcap i-W (t i))/Real.sqrt (threshold i))
  have hNear : Tendsto offset (𝓝[>] 0) (𝓝 target) := tendsto_const_nhds.mul hOffset
  have hHalf : 0 < η/2 := half_pos hη
  obtain ⟨β,hβ,hSigned⟩ := moving_cap_signed_joint_distribution hRoot (η/2) hHalf
  have hLevel : ∀ᶠ i in 𝓝[>] 0, threshold i < β :=
    hThreshold.eventually (Iio_mem_nhds hβ)
  let distance (c : ℝ) := 1 - mass (min c target) / mass (max c target)
  have hDistance : ∀ᶠ c in 𝓝 target, distance c < η/2 :=
    (family_events_bound_tendsto target).eventually (Iio_mem_nhds hHalf)
  obtain ⟨r,hr,hBall⟩ := Metric.eventually_nhds_iff_ball.mp hDistance
  let M := |target|+1
  have hM : 0 < M := by dsimp [M]; positivity
  let ζ := min (1/2 : ℝ) (r/(2*M))
  have hζ : ζ ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min (by norm_num) (div_pos hr (by positivity)),
      (min_le_left _ _).trans_lt (by norm_num)⟩
  have hζM : ζ*M ≤ r/2 := by
    calc
      _ ≤ (r/(2*M))*M := mul_le_mul_of_nonneg_right (min_le_right _ _) hM.le
      _ = _ := by field_simp [hM.ne']
  have hOffsetNear := (Metric.tendsto_nhds.mp hNear) (min 1 (r/2))
    (lt_min zero_lt_one (half_pos hr))
  filter_upwards [hPos,hLevel,hPath.eventually hSigned,
    hPath.eventually (hShape ζ hζ),hOffsetNear] with i hi hLe hFit hBound hClose
  intro pNow ε
  obtain ⟨y,hy,hMin,hμ,hs,hComp,hSignedAt⟩ := hFit hi.1
  refine ⟨y,hy,hMin,?_⟩
  intro x raw f samples measure actual
  let μ := (movingGradient rho (pNow,x)).2
  let c := (x.2-x.1)*Real.sqrt (a/ε) - (μ/Real.sqrt (a*ε))/2
  have hShapeAt : |c-offset i| ≤ ζ*|offset i| := hBound hi.1 y hy hMin ε hi.2
  rw [Real.dist_eq] at hClose
  have hOffsetBound : |offset i| ≤ M := by
    have herr := hClose.trans_le (min_le_left _ _)
    calc
      _ = |(offset i-target)+target| := by ring_nf
      _ ≤ |offset i-target|+|target| := abs_add_le _ _
      _ ≤ M := by dsimp [M]; linarith only [herr]
  have hc : c ∈ Metric.ball target r := by
    rw [Metric.mem_ball, Real.dist_eq]
    calc
      _ ≤ |c-offset i|+|offset i-target| := abs_sub_le _ _ _
      _ ≤ ζ*|offset i|+|offset i-target| := by linarith only [hShapeAt]
      _ ≤ ζ*M+|offset i-target| :=
        by linarith only [mul_le_mul_of_nonneg_left hOffsetBound hζ.1.le]
      _ < r := by
        have hBound := hClose.trans_le (min_le_right _ _)
        linarith only [hBound,hζM]
  have hRefNear := hBall c hc
  have hAt := hSignedAt ε ⟨hi.2,hLe⟩
  obtain ⟨hActual,_,hCompare⟩ := hAt
  obtain ⟨hF, _, hRef⟩ := reference_chart hA hD hG hi.2 x hμ hs hComp
  have hRaw : Measurable raw := by unfold raw angleDirection scaledDepth; fun_prop
  let oldActual := (measure.restrict samples).map raw
  have hPush : actual = oldActual.map f := by
    dsimp only [actual, oldActual]
    rw [Measure.map_map hF hRaw]
  have hTotal : actual.real univ = oldActual.real univ := by
    rw [hPush, Measure.real, Measure.map_apply hF MeasurableSet.univ, preimage_univ]
    rfl
  refine ⟨hTotal.symm ▸ hActual, fun E hE => ?_⟩
  have hEvent : actual.real E = oldActual.real (f ⁻¹' E) := by
    rw [hPush, Measure.real, Measure.map_apply hF hE]
    rfl
  have hActualBound : |actual.real E / actual.real univ - contactOffsetProbability c E| ≤ η/2 := by
    rw [hEvent,hTotal]
    rw [← hRef E hE]
    exact hCompare (f ⁻¹' E) (hF hE)
  have hLimit := (family_events_bound c target E hE).trans hRefNear.le
  calc
    _ ≤ |actual.real E / actual.real univ - contactOffsetProbability c E| + |contactOffsetProbability c E - contactOffsetProbability target E| :=
      abs_sub_le _ _ _
    _ ≤ η/2 + η/2 := add_le_add hActualBound hLimit
    _ = η := by ring

/-- The relative change in volume from the contact reference region. -/
def contactOffsetDistance (c : ℝ) : ℝ := 1 - mass (min c 0) / mass (max c 0)

private theorem mass_zero : mass 0 = Real.pi * 2 / 3 := by
  rw [mass_inactive le_rfl]
  norm_num

private theorem contact_error_active {c : ℝ} (hc : c ≤ 0) :
    contactOffsetDistance c = 1 - upperRoot (-2*c)*(3+(upperRoot (-2*c))^2)/4 := by
  rw [contactOffsetDistance,min_eq_left hc,max_eq_right hc,mass_active hc,mass_zero]
  field_simp [Real.pi_pos.ne']
  ring

private theorem contact_error_inactive {c : ℝ} (hc : 0 ≤ c) :
    contactOffsetDistance c = (3*min c 1-(min c 1)^3)/(2+3*min c 1-(min c 1)^3) := by
  rw [contactOffsetDistance,min_eq_right hc,max_eq_left hc,mass_inactive hc,mass_zero]
  have hDen : 2+3*min c 1-(min c 1)^3 ≠ 0 := by
    have h := mass_positive c
    rw [mass_inactive hc] at h
    have hNumer : 0 < Real.pi*(2+3*min c 1-(min c 1)^3) :=
      (div_pos_iff_of_pos_right (by norm_num : (0:ℝ) < 3)).mp h
    exact ((mul_pos_iff_of_pos_left Real.pi_pos).mp hNumer).ne'
  field_simp [Real.pi_pos.ne', hDen]
  ring

private theorem contact_error_exact (c : ℝ) :
    (∀ E, MeasurableSet E → |contactOffsetProbability c E - contactOffsetProbability 0 E| ≤ contactOffsetDistance c) ∧
    let shell := contactOffsetRegion (max c 0) \ contactOffsetRegion (min c 0)
    MeasurableSet shell ∧ |contactOffsetProbability c shell - contactOffsetProbability 0 shell| = contactOffsetDistance c := by
  refine ⟨fun E hE => family_events_bound c 0 E hE, ?_⟩
  refine ⟨(family_measurable _).diff (family_measurable _), ?_⟩
  rcases le_total c 0 with hc | hc
  · simpa [contactOffsetDistance,min_eq_left hc,max_eq_right hc] using (family_event_distance hc).2
  · simpa [contactOffsetDistance,min_eq_right hc,max_eq_left hc,abs_sub_comm] using
      (family_event_distance hc).2

private theorem contact_error_ratio :
    Tendsto (fun c : ℝ => contactOffsetDistance c / |c|) (𝓝[≠] 0) (𝓝 (3/2)) := by
  let f (c : ℝ) :=
    let h := upperRoot (-2*c)
    h*(h^2+h+4)/(2*(1+h))
  let g (c : ℝ) := (3-c^2)/(2+3*c-c^3)
  have hF : ContinuousAt f 0 := by
    unfold f upperRoot
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    norm_num
  have hG : ContinuousAt g 0 := by
    unfold g
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    norm_num
  have hF0 : f 0 = 3/2 := by norm_num [f,upperRoot]
  have hG0 : g 0 = 3/2 := by norm_num [g]
  have hT : Tendsto f (𝓝[≠] 0) (𝓝 (3/2)) := by
    rw [← hF0]
    exact hF.tendsto.mono_left nhdsWithin_le_nhds
  have hU : Tendsto g (𝓝[≠] 0) (𝓝 (3/2)) := by
    rw [← hG0]
    exact hG.tendsto.mono_left nhdsWithin_le_nhds
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hNonzero : ∀ᶠ c : ℝ in 𝓝[≠] 0, c ≠ 0 := self_mem_nhdsWithin
  have hSmall : ∀ᶠ c : ℝ in 𝓝[≠] 0, c < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (show (0:ℝ) < 1 from zero_lt_one))
  filter_upwards [(Metric.tendsto_nhds.mp hT) ε hε,(Metric.tendsto_nhds.mp hU) ε hε,
    hNonzero, hSmall] with c hLeft hRight hc hSmall
  rcases lt_or_gt_of_ne hc with h | h
  · have hEq : contactOffsetDistance c / |c| = f c := by
      rw [contact_error_active h.le, abs_of_neg h]
      let h₀ := upperRoot (-2*c)
      have hPos : 0 < h₀ := (upper_spec _).1
      have hRoot : h₀^2+(-2*c)*h₀ = 1 := (upper_spec _).2
      have hFactor : (1-h₀)*(1+h₀) = (-2*c)*h₀ := by linear_combination -hRoot
      have hDen : 0 < 1+h₀ := by positivity
      change (1-h₀*(3+h₀^2)/4)/(-c) = h₀*(h₀^2+h₀+4)/(2*(1+h₀))
      rw [show 1-h₀*(3+h₀^2)/4 = (1-h₀)*(h₀^2+h₀+4)/4 by ring]
      calc
        _ = ((1-h₀)*(1+h₀))*(h₀^2+h₀+4)/(4*(-c)*(1+h₀)) := by
          field_simp [h.ne,hDen.ne']
        _ = _ := by
          rw [hFactor]
          field_simp [h.ne,hDen.ne']
          ring
    simpa only [hEq] using hLeft
  · have hEq : contactOffsetDistance c / |c| = g c := by
      rw [contact_error_inactive h.le, abs_of_pos h, min_eq_left hSmall.le]
      dsimp [g]
      rw [div_div, show 3*c-c^3 = c*(3-c^2) by ring,
        mul_comm (2+3*c-c^3) c, mul_div_mul_left _ _ h.ne']
    simpa only [hEq] using hRight

/-- The exact distance from contact, attained on the difference of the two regions. -/
theorem contact_offset_reference_distance :
    (∀ c : ℝ,
      0 < (volume : Measure (ℝ × ℝ × ℝ)).real (contactOffsetRegion c) ∧
      (volume : Measure (ℝ × ℝ × ℝ)) (contactOffsetRegion c) ≠ ∞ ∧
      (∀ E, MeasurableSet E →
        |contactOffsetProbability c E - contactOffsetProbability 0 E| ≤ contactOffsetDistance c) ∧
      let shell := contactOffsetRegion (max c 0) \ contactOffsetRegion (min c 0)
      MeasurableSet shell ∧
        |contactOffsetProbability c shell - contactOffsetProbability 0 shell| = contactOffsetDistance c) ∧
    (∀ c ≤ 0,
      let h := (Real.sqrt ((-2*c)^2+4)+2*c)/2
      contactOffsetDistance c = 1-h*(3+h^2)/4) ∧
    (∀ c ≥ 0,
      let m := min c 1
      contactOffsetDistance c = (3*m-m^3)/(2+3*m-m^3)) ∧
    Tendsto (fun c : ℝ => contactOffsetDistance c / |c|) (𝓝[≠] 0) (𝓝 (3/2)) := by
  refine ⟨fun c => ⟨mass_positive c, family_finite c, contact_error_exact c⟩,?_,?_,contact_error_ratio⟩
  · intro c hc h
    have he : h = upperRoot (-2*c) := by dsimp [h,upperRoot]; ring
    rw [he]
    exact contact_error_active hc
  · exact fun _ hc => contact_error_inactive hc

end

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactOffsetJointDistribution
