/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/SignedJointDistribution
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/SignedJointDistribution
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: A joint conditional law for the scaled depths and signed direction near cap contact. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactSlackDistribution

/-! Conditional sampling in the signed angle chart. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.SignedJointDistribution

open Set MeasureTheory
open scoped ENNReal
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactProfile MovingCapWeakGap.ContactSublevelVolume
open MovingCapWeakGap.ContactSlackDistribution
open MovingCapWeakGap QuarticDepthInfima

noncomputable section

private theorem two_arc_measure_arbitrary (t : ℝ) (ht : 0 < t) (s : Set ℝ) (hs : MeasurableSet s)
    (hArc : ∀ b ∈ s, |t*b| < 1) :
    volume (Ioc (-(Real.pi/2)) (3*Real.pi/2) ∩ (fun θ => Real.sin θ/t) ⁻¹' s) =
      2 * volume ((fun b => Real.arcsin (t*b)) '' s) := by
  let small (u v : ℝ) := Ioc u v ∩ (fun θ => Real.sin θ/t) ⁻¹' s
  have hPi := Real.pi_pos
  have hAngles :
      small (-(Real.pi/2)) (Real.pi/2) ∪ small (Real.pi/2) (3*Real.pi/2) =
        small (-(Real.pi/2)) (3*Real.pi/2) := by
    simp only [small, ← union_inter_distrib_right]
    rw [Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)]
  have hDisjoint : Disjoint (small (-(Real.pi/2)) (Real.pi/2)) (small (Real.pi/2) (3*Real.pi/2)) := by
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    exact not_lt_of_ge hx.1.2 hy.1.1
  have hMeas : MeasurableSet (small (Real.pi/2) (3*Real.pi/2)) := by
    exact measurableSet_Ioc.inter ((Real.continuous_sin.div_const t).measurable hs)
  have hEndpoint (θ : ℝ) (hSin : |Real.sin θ| = 1) : Real.sin θ/t ∉ s := by
    intro hMem
    have h := hArc (Real.sin θ/t) hMem
    rw [show t * (Real.sin θ / t) = Real.sin θ by field_simp [ht.ne'], hSin] at h
    exact (lt_irrefl (1 : ℝ)) h
  have hRight := hEndpoint (Real.pi/2) (by rw [Real.sin_pi_div_two, abs_one])
  have hLeft := hEndpoint (-(Real.pi/2)) (by rw [Real.sin_neg, Real.sin_pi_div_two, abs_neg, abs_one])
  have hReflect :
      (fun x => Real.pi - x) ⁻¹' small (Real.pi/2) (3*Real.pi/2) =
        small (-(Real.pi/2)) (Real.pi/2) := by
    ext x
    change ((Real.pi/2 < Real.pi-x ∧ Real.pi-x ≤ 3*Real.pi/2) ∧ Real.sin (Real.pi-x)/t ∈ s) ↔
      ((-(Real.pi/2) < x ∧ x ≤ Real.pi/2) ∧ Real.sin x/t ∈ s)
    rw [Real.sin_pi_sub]
    constructor
    · rintro ⟨⟨hlo,hhi⟩,hx⟩
      have hNe : x ≠ -(Real.pi/2) := fun heq => hLeft (heq ▸ hx)
      exact ⟨⟨lt_of_le_of_ne (by linarith) hNe.symm, by linarith⟩,hx⟩
    · rintro ⟨⟨hlo,hhi⟩,hx⟩
      have hNe : x ≠ Real.pi/2 := fun heq => hRight (heq ▸ hx)
      have hLt := lt_of_le_of_ne hhi hNe
      exact ⟨⟨by linarith, by linarith⟩,hx⟩
  have hSame : volume (small (Real.pi/2) (3*Real.pi/2)) =
       volume (small (-(Real.pi/2)) (Real.pi/2)) := by
    rw [← hReflect]
    simp_rw [sub_eq_add_neg, add_comm Real.pi]
    change volume (small (Real.pi/2) (3*Real.pi/2)) =
      volume ((fun x : ℝ => -x) ⁻¹' ((fun x : ℝ => x+Real.pi) ⁻¹'
        small (Real.pi/2) (3*Real.pi/2)))
    have hAddMeas : Measurable (fun x : ℝ => x+Real.pi) := by fun_prop
    symm
    calc
      _ = volume ((fun x : ℝ => x+Real.pi) ⁻¹' small (Real.pi/2) (3*Real.pi/2)) :=
        (Measure.measurePreserving_neg (volume : Measure ℝ)).measure_preimage
          (hAddMeas hMeas).nullMeasurableSet
      _ = _ := measure_preimage_add_right volume Real.pi _
  change volume (small (-(Real.pi/2)) (3*Real.pi/2)) = _
  rw [← hAngles, measure_union hDisjoint hMeas, hSame]
  have hImage := first_arc_image t ht s hArc
  change (fun b => Real.arcsin (t*b)) '' s = small (-(Real.pi/2)) (Real.pi/2) at hImage
  rw [hImage, two_mul]

private theorem angular_product_volume_arbitrary (t : ℝ) (ht : 0 < t) (s : Set ((ℝ × ℝ) × ℝ)) (hs : MeasurableSet s)
    (hArc : ∀ p ∈ s, |t*p.2| < 1) :
    let angles := Ioc (-(Real.pi/2)) (3*Real.pi/2)
    let unroll (p : (ℝ × ℝ) × ℝ) := (p.1, Real.sin p.2/t)
    let weighted := (volume : Measure ℝ).withDensity
      (fun b => ENNReal.ofReal (t / Real.sqrt (1-(t*b)^2)))
    (volume : Measure (ℝ × ℝ)).prod ((volume : Measure ℝ).restrict angles) (unroll ⁻¹' s) =
      2 * (volume : Measure (ℝ × ℝ)).prod weighted s := by
  intro angles unroll weighted
  have hunroll : Measurable unroll := by fun_prop
  rw [Measure.prod_apply (hunroll hs), Measure.prod_apply hs, ← lintegral_const_mul' _ _ (by simp)]
  apply lintegral_congr
  intro z
  let sectionSet := Prod.mk z ⁻¹' s
  have hMeas : MeasurableSet sectionSet := measurable_prodMk_left hs
  have hSupport : ∀ b ∈ sectionSet, |t*b| < 1 := fun b hb => hArc (z,b) hb
  have hSection : Prod.mk z ⁻¹' (unroll ⁻¹' s) = (fun θ => Real.sin θ/t) ⁻¹' sectionSet := rfl
  rw [hSection, Measure.restrict_apply ((Real.continuous_sin.div_const t).measurable hMeas),
    inter_comm _ angles]
  rw [two_arc_measure_arbitrary t ht sectionSet hMeas hSupport,
    arc_image_density t ht sectionSet hMeas hSupport]
  simp [sectionSet, weighted, withDensity_apply _ hMeas]

private theorem physical_chart_volume_arbitrary (t δ : ℝ) (ht : 0 < t) (hδ : δ < 1) (s : Set ((ℝ × ℝ) × ℝ))
    (hs : MeasurableSet s) (hSupport : ∀ p ∈ s, |t*p.2| ≤ δ)
    :
    let angles := Ioc (-(Real.pi/2)) (3*Real.pi/2)
    let unroll (p : (ℝ × ℝ) × ℝ) := (p.1, Real.sin p.2/t)
    let restore (p : ℝ × ℝ) := (1-t*(p.2+p.1), 1-t*(p.2-p.1))
    let physical := (volume : Measure (ℝ × ℝ)).prod ((volume : Measure ℝ).restrict angles)
      ((Prod.map restore id) '' (unroll ⁻¹' s))
    ENNReal.ofReal (4*t^3) * volume s ≤ physical ∧
      physical ≤ ENNReal.ofReal (4*t^3 / Real.sqrt (1-δ^2)) * volume s := by
  intro angles unroll restore physical
  have hunroll : Measurable unroll := by fun_prop
  have hs' := hunroll hs
  have hslt : ∀ p ∈ s, |t*p.2| < 1 := fun p hp => (hSupport p hp).trans_lt hδ
  have h1 := depth_product_volume t ht ((volume : Measure ℝ).restrict angles) _ hs'
  have h2 := angular_product_volume_arbitrary t ht s hs hslt
  have h3 := angular_product_bounds t δ ht.le hδ s hs hSupport
  let weighted := (volume : Measure ℝ).withDensity
    (fun b => ENNReal.ofReal (t / Real.sqrt (1-(t*b)^2)))
  have hPhysical : physical = ENNReal.ofReal (2*t^2) * (2 * (volume : Measure (ℝ × ℝ)).prod weighted s) := by
    dsimp only [physical]
    rw [h1, h2]
  rw [hPhysical, ← mul_assoc, ← ENNReal.ofReal_ofNat (n := 2),
    ← ENNReal.ofReal_mul (by positivity)]
  change ENNReal.ofReal t * volume s ≤ (volume : Measure (ℝ × ℝ)).prod weighted s ∧
    (volume : Measure (ℝ × ℝ)).prod weighted s ≤
      ENNReal.ofReal (t/Real.sqrt (1-δ^2)) * volume s at h3
  constructor
  · calc
      _ = ENNReal.ofReal (2*t^2*2) * (ENNReal.ofReal t * volume s) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        ring
      _ ≤ _ := by gcongr; exact h3.1
  · calc
      _ ≤ ENNReal.ofReal (2*t^2*2) * (ENNReal.ofReal (t/Real.sqrt (1-δ^2)) * volume s) := by
        gcongr; exact h3.2
      _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← mul_div_assoc]
        congr 3
        ring

private def signedSample (t : ℝ) (sample : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ :=
  (scaledDepth t sample.1, Real.sin sample.2/t)

private def restoreDepth (t : ℝ) (sample : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ :=
  ((1-t*(sample.1.2+sample.1.1),1-t*(sample.1.2-sample.1.1)),sample.2)

private def signedAngle (t : ℝ) (sample : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ :=
  (sample.1,Real.sin sample.2/t)

private theorem restrict_joint_chart (t : ℝ) (ht : t ≠ 0)
    (model event : Set ((ℝ × ℝ) × ℝ)) :
    restoreDepth t '' (signedAngle t ⁻¹' (model ∩ event)) =
      (restoreDepth t '' (signedAngle t ⁻¹' model)) ∩ signedSample t ⁻¹' event := by
  have hObservation : signedAngle t = signedSample t ∘ restoreDepth t := by
    funext u
    have hInverse : scaledDepth t (restoreDepth t u).1 = u.1 := by
      apply Prod.ext <;> dsimp [scaledDepth, restoreDepth] <;> field_simp [ht] <;> ring
    exact Prod.ext hInverse.symm rfl
  calc
    _ = restoreDepth t '' (signedAngle t ⁻¹' model ∩ signedAngle t ⁻¹' event) := by
      rw [preimage_inter]
    _ = restoreDepth t '' (signedAngle t ⁻¹' model ∩ restoreDepth t ⁻¹' (signedSample t ⁻¹' event)) := by
      have hEvent : signedAngle t ⁻¹' event = restoreDepth t ⁻¹' (signedSample t ⁻¹' event) :=
        congrArg (fun f => f ⁻¹' event) hObservation
      rw [hEvent]
    _ = _ := image_inter_preimage _ _ _

private def sampleVolume : Measure ((ℝ × ℝ) × ℝ) :=
  (volume : Measure (ℝ × ℝ)).prod
    ((volume : Measure ℝ).restrict (Ioc (-(Real.pi/2)) (3*Real.pi/2)))

private theorem signed_joint_chart_measure_brackets (t δ : ℝ) (ht : 0 < t) (hδ : δ < 1)
    (S : Set ((ℝ × ℝ) × ℝ)) (hS : MeasurableSet S) (hSupport : ∀ u ∈ S, |t*u.2| ≤ δ) :
    let chart := (volume : Measure ((ℝ × ℝ) × ℝ)).restrict S
    let physical := (sampleVolume.restrict (restoreDepth t '' (signedAngle t ⁻¹' S))).map (signedSample t)
    ENNReal.ofReal (4*t^3) • chart ≤ physical ∧
      physical ≤ ENNReal.ofReal (4*t^3 / Real.sqrt (1-δ^2)) • chart := by
  intro chart physical
  have hSample : Measurable (signedSample t) := by unfold signedSample scaledDepth; fun_prop
  have hEvent (event : Set ((ℝ × ℝ) × ℝ)) (hevent : MeasurableSet event) :
      ENNReal.ofReal (4*t^3) * chart event ≤ physical event ∧
        physical event ≤ ENNReal.ofReal (4*t^3 / Real.sqrt (1-δ^2)) * chart event := by
    let T := S ∩ event
    have hb := physical_chart_volume_arbitrary t δ ht hδ T (hS.inter hevent)
      (fun u hu => hSupport u hu.1)
    dsimp only [chart,physical]
    rw [Measure.map_apply hSample hevent, Measure.restrict_apply hevent,
      Measure.restrict_apply (hSample hevent)]
    rw [inter_comm (signedSample t ⁻¹' event), ← restrict_joint_chart t ht.ne' S event,
      inter_comm event S]
    exact hb
  constructor
  · apply Measure.le_iff.mpr
    intro E hE
    simpa only [Measure.smul_apply, smul_eq_mul] using (hEvent E hE).1
  · apply Measure.le_iff.mpr
    intro E hE
    simpa only [Measure.smul_apply, smul_eq_mul] using (hEvent E hE).2

private theorem compare_joint_observations
    (t δ : ℝ) (ht : 0 < t) (hδ0 : 0 ≤ δ) (hδ : δ < 1)
    (L M U T : Set ((ℝ × ℝ) × ℝ))
    (hL : MeasurableSet L) (hU : MeasurableSet U)
    (hSupport : ∀ u ∈ U, |t*u.2| ≤ δ)
    (hLM : L ⊆ M) (hMU : M ⊆ U)
    (hLT : restoreDepth t '' (signedAngle t ⁻¹' L) ⊆ T)
    (hTU : T ⊆ restoreDepth t '' (signedAngle t ⁻¹' U))
    (hPositive : 0 < volume L) (hFinite : volume U < ∞) :
    let actual := (sampleVolume.restrict T).map (signedSample t)
    let model := ((volume : Measure ((ℝ × ℝ) × ℝ)).restrict M)
    0 < actual.real univ ∧ 0 < model.real univ ∧
    ∀ E : Set ((ℝ × ℝ) × ℝ), MeasurableSet E →
      |actual.real E / actual.real univ - model.real E / model.real univ| ≤
        1 - Real.sqrt (1-δ^2) * ((volume : Measure ((ℝ × ℝ) × ℝ)).real L /
          (volume : Measure ((ℝ × ℝ) × ℝ)).real U) := by
  intro actual model
  let chart (S : Set ((ℝ × ℝ) × ℝ)) :=
    ((volume : Measure ((ℝ × ℝ) × ℝ)).restrict S)
  let c := 4*t^3
  let d := Real.sqrt (1-δ^2)
  have hc : 0 < c := by dsimp [c]; positivity
  have hd : 0 < d := by
    apply Real.sqrt_pos.mpr
    nlinarith only [mul_pos (sub_pos.mpr hδ) (show 0 < 1+δ by linarith only [hδ0])]
  have hd1 : d ≤ 1 := by
    simpa [d] using Real.sqrt_le_sqrt (show 1-δ^2 ≤ 1 by linarith [sq_nonneg δ])
  let lower := ENNReal.ofReal c • chart L
  let upper := ENNReal.ofReal (c/d) • chart U
  have hSample : Measurable (signedSample t) := by unfold signedSample scaledDepth; fun_prop
  have hLower : lower ≤ actual :=
    (signed_joint_chart_measure_brackets t δ ht hδ L hL
      (fun u hu => hSupport u (hMU (hLM hu)))).1.trans
      (Measure.map_mono (Measure.restrict_mono_set sampleVolume hLT) hSample)
  have hUpper : actual ≤ upper :=
    (Measure.map_mono (Measure.restrict_mono_set sampleVolume hTU) hSample).trans
      (signed_joint_chart_measure_brackets t δ ht hδ U hU hSupport).2
  have hChartMono {X Y : Set ((ℝ × ℝ) × ℝ)} (hXY : X ⊆ Y) : chart X ≤ chart Y :=
    Measure.restrict_mono_set _ hXY
  have hLowerModel : lower ≤ ENNReal.ofReal c • model := by
    apply Measure.le_iff.mpr
    intro E _
    simp only [lower, Measure.smul_apply, smul_eq_mul]
    gcongr
    exact hChartMono hLM
  have hUpperModel : ENNReal.ofReal c • model ≤ upper := by
    apply Measure.le_iff.mpr
    intro E _
    simp only [upper, Measure.smul_apply, smul_eq_mul]
    gcongr
    · exact (le_div_iff₀ hd).2 (by simpa using mul_le_mul_of_nonneg_left hd1 hc.le)
    · exact hChartMono hMU
  have hChartMass (S : Set ((ℝ × ℝ) × ℝ)) : chart S univ = volume S :=
    Measure.restrict_apply_univ S
  have hPosReal : 0 < (volume : Measure ((ℝ × ℝ) × ℝ)).real L :=
    ENNReal.toReal_pos hPositive.ne' ((measure_mono (hLM.trans hMU)).trans_lt hFinite).ne
  have hUpperReal : 0 < (volume : Measure ((ℝ × ℝ) × ℝ)).real U :=
    ENNReal.toReal_pos (hPositive.trans_le (measure_mono (hLM.trans hMU))).ne' hFinite.ne
  have : IsFiniteMeasure upper := ⟨by
    change (ENNReal.ofReal (c/d) • chart U) univ < ∞
    rw [Measure.smul_apply, smul_eq_mul, hChartMass]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hFinite⟩
  have : IsFiniteMeasure lower := isFiniteMeasure_of_le _ (hLower.trans hUpper)
  have : IsFiniteMeasure actual := isFiniteMeasure_of_le _ hUpper
  have hModelFinite : volume M < ∞ := (measure_mono hMU).trans_lt hFinite
  have : IsFiniteMeasure model := ⟨by
    change chart M univ < ∞
    rw [hChartMass]
    exact hModelFinite⟩
  have : IsFiniteMeasure (ENNReal.ofReal c • model) := ⟨by
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have mass_lower : lower.real univ = c * (volume : Measure ((ℝ × ℝ) × ℝ)).real L := by
    simp only [Measure.real, lower, Measure.smul_apply, smul_eq_mul, hChartMass,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le]
  have mass_upper : upper.real univ =
      c/d*(volume : Measure ((ℝ × ℝ) × ℝ)).real U := by
    simp only [Measure.real, upper, Measure.smul_apply, smul_eq_mul, hChartMass,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_nonneg hc.le hd.le)]
  have hNorm (E : Set ((ℝ × ℝ) × ℝ)) :
      (ENNReal.ofReal c • model).real E / (ENNReal.ofReal c • model).real univ =
        model.real E / model.real univ := by
    simp only [Measure.real, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hc.le, mul_div_mul_left _ _ hc.ne']
  have hLReal : 0 < lower.real univ := by rw [mass_lower]; exact mul_pos hc hPosReal
  have hActualReal : 0 < actual.real univ :=
    hLReal.trans_le (ENNReal.toReal_mono (measure_ne_top _ _) (hLower univ))
  have hModelReal : 0 < model.real univ := by
    have h := hLReal.trans_le (ENNReal.toReal_mono (measure_ne_top _ _) (hLowerModel univ))
    simp only [Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hc.le] at h
    exact pos_of_mul_pos_right h hc.le
  refine ⟨hActualReal,hModelReal,?_⟩
  intro E hE
  have h := normalized_event_distance_of_measure_brackets lower actual
    (ENNReal.ofReal c • model) upper hLower hLowerModel hUpper hUpperModel
    (by rw [mass_lower]; exact mul_pos hc hPosReal) E hE
  rw [hNorm E, mass_lower, mass_upper, show
    c*(volume : Measure ((ℝ × ℝ) × ℝ)).real L /
      (c/d*(volume : Measure ((ℝ × ℝ) × ℝ)).real U) =
    d*((volume : Measure ((ℝ × ℝ) × ℝ)).real L /
      (volume : Measure ((ℝ × ℝ) × ℝ)).real U) by
    field_simp [hc.ne',hd.ne',hUpperReal.ne']
    ] at h
  exact h

open Filter Topology
open FixedCapAnchorRadial FixedCapWeakGap WeightedCappedLimit JointDirectionReduction QuarticDepthInfima
open MovingCapWeakGap.ContactJointDirection
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
set_option maxHeartbeats 800000 in
private theorem actual_joint_distribution_at_fixed_tolerance {rho : ℝ}
    (hRoot : anchorRadialNumerator rho = 0) (δ : ℝ) (hδ : 0 < δ) (hδOne : δ < 1) :
    let A := 5*anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
    let G := jointSeparation rho (0,k,k)
    ∃ R > 0, ∃ β > 0, ∀ᶠ p in 𝓝 ((0,k) : ℝ × ℝ), 0 < p.1 →
      ∃ y ∈ cappedUnitDirections, contactHessian rho p y = contactInfimum rho p ∧
        let x := scaledDepth p.1 y.1
        let multiplier := (movingGradient rho (p,x)).2
        let slack := x.2-x.1
        0 ≤ multiplier ∧ 0 ≤ slack ∧ multiplier*slack = 0 ∧
        ∀ ε ∈ Ioo 0 β,
          let samples := contactSamples (contactHessian rho p) y.2 (contactInfimum rho p + ε*p.1^2)
          let actual := (sampleVolume.restrict samples).map (signedSample p.1)
          let reference := (volume : Measure ((ℝ × ℝ) × ℝ)).restrict (centeredSublevel A D G multiplier x ε)
          0 < actual.real univ ∧ 0 < reference.real univ ∧
          ∀ E : Set ((ℝ × ℝ) × ℝ), MeasurableSet E →
            |actual.real E / actual.real univ - reference.real E / reference.real univ| ≤
              1 - Real.sqrt (1-(p.1*(R/2))^2)*((1-δ)/(1+δ))^3 := by
  intro A D k G
  obtain ⟨hρ,hBaseA,_,hD,hk,_⟩ := moving_stationary_branch hRoot (k := k) rfl
  have hA : 0 < A := by dsimp [A]; positivity
  have hG : 0 < G := by
    obtain ⟨_,_,hg,_⟩ := moving_joint_profile_extension (w := k) (q := k) hρ hk.ne'
    simpa [G, movingCap] using hg
  have hp : 0 < 1+δ := by linarith
  have hm : 0 < 1-δ := by linarith
  obtain ⟨R,hR,β,hβ,hSets⟩ := capSublevel_angle_sets hRoot δ hδ hδOne
  have hAngle : ∀ᶠ p : ℝ × ℝ in 𝓝 (0,k), p.1*(R/2) < 1 :=
    (continuous_fst.mul continuous_const).continuousAt.eventually (Iio_mem_nhds (by simp))
  refine ⟨R,hR,β,hβ,?_⟩
  filter_upwards [hSets,hAngle] with p hpSets hpAngle
  intro ht
  obtain ⟨y,hy,hyQ,hμ,hComp,hAt⟩ := hpSets ht
  let x := scaledDepth p.1 y.1
  let multiplier := (movingGradient rho (p,x)).2
  let slack := x.2-x.1
  let S := centeredSublevel A D G multiplier x
  have hOrder : x.1 ≤ x.2 := scaledDepth_feasible ht hy.1
  have hSlack : 0 ≤ slack := sub_nonneg.mpr hOrder
  have hSlackComp : multiplier*slack = 0 := by dsimp [slack]; linarith only [hComp]
  refine ⟨y,hy,hyQ,hμ,hSlack,hSlackComp,?_⟩
  intro ε hε
  let lower := ε/(1+δ)
  let upper := ε/(1-δ)
  have hLower : 0 < lower := div_pos hε.1 hp
  have hUpper : 0 < upper := div_pos hε.1 hm
  have hlm : lower ≤ ε := (div_le_iff₀ hp).2 (by nlinarith [hε.1,hδ])
  have hmu : ε ≤ upper := (le_div_iff₀ hm).2 (by nlinarith [hε.1,hδ])
  have hSmono {u v : ℝ} (h : u ≤ v) : S u ⊆ S v :=
    fun _ hmem => ⟨hmem.1, hmem.2.trans_le h⟩
  have hSMeas (r : ℝ) : MeasurableSet (S r) := by
    apply MeasurableSet.inter
    · exact measurableSet_le (f := fun u : (ℝ × ℝ) × ℝ => u.1.1)
        (g := fun u : (ℝ × ℝ) × ℝ => u.1.2) (by fun_prop) (by fun_prop)
    · exact measurableSet_lt (g := fun _ => r) (by fun_prop) measurable_const
  obtain ⟨hLT,hTU,hSupport⟩ := hAt ε hε
  have hRestore : (fun u : (ℝ × ℝ) × ℝ => (depths (p.1,u.1),u.2)) = restoreDepth p.1 := by
    funext u
    unfold restoreDepth depths
    ext <;> dsimp <;> ring
  dsimp only at hLT hTU
  rw [hRestore] at hLT hTU
  have hSupp : ∀ u ∈ S upper, |p.1*u.2| ≤ p.1*(R/2) := by
    intro u hu
    rw [abs_mul, abs_of_pos ht]
    exact mul_le_mul_of_nonneg_left (hSupport u hu).le ht.le
  have hLPos := (centered_model_volume_pos_finite hA hD hG hμ hOrder hComp hLower).1
  have hUPos := (centered_model_volume_pos_finite hA hD hG hμ hOrder hComp hUpper).1
  have hUF := (centered_model_volume_pos_finite hA hD hG hμ hOrder hComp hUpper).2
  have hCompare := compare_joint_observations p.1 (p.1*(R/2))
    ht (by positivity) hpAngle (S lower) (S ε) (S upper) _
    (hSMeas _) (hSMeas _) hSupp (hSmono hlm) (hSmono hmu)
    hLT hTU hLPos hUF
  let factor := (1-δ)/(1+δ)
  have hFactor : 0 < factor := div_pos hm hp
  have hFactorOne : factor ≤ 1 := (div_le_one hp).2 (by linarith)
  have hContraction := centered_model_contraction hA.le hD.le hG.le hOrder hComp
    (ε := upper) hFactor hFactorOne
  dsimp only at hContraction
  rw [show factor*upper = lower by dsimp [factor,upper,lower]; field_simp [hm.ne',hp.ne']] at hContraction
  have hVolumeRatio : factor^3 ≤
      (volume : Measure ((ℝ × ℝ) × ℝ)).real (S lower) /
        (volume : Measure ((ℝ × ℝ) × ℝ)).real (S upper) := by
    have hpos : 0 < (volume : Measure ((ℝ × ℝ) × ℝ)).real (S upper) :=
      ENNReal.toReal_pos hUPos.ne' hUF.ne
    apply (le_div_iff₀ hpos).2
    have h := ENNReal.toReal_mono ((measure_mono ((hSmono hlm).trans (hSmono hmu))).trans_lt hUF).ne
      hContraction
    simpa only [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ factor^3)] using h
  obtain ⟨hActualPos, hRefPos, hEvents⟩ := hCompare
  refine ⟨hActualPos,hRefPos,?_⟩
  intro E hE
  exact (hEvents E hE).trans
    (sub_le_sub_left (mul_le_mul_of_nonneg_left hVolumeRatio (by positivity)) 1)

set_option maxHeartbeats 800000 in
theorem moving_cap_signed_joint_distribution :
    let readH (input : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ)) :=
      let (c, w, x, d) := input
      lineHessian (normalizeCost 1 0 w c) x d
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 → ∀ η > 0,
    let A := 5*anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
    let G := jointSeparation rho (0,k,k)
    let H (p : ℝ × ℝ) (sample : (ℝ × ℝ) × (ℝ × ℝ)) :=
      readH (capAt rho p,p.1^5,sample.1,sample.2)
    let Q (p : ℝ × ℝ) := sInf (H p '' cappedUnitDirections)
    ∃ β > 0, ∀ᶠ p in 𝓝 ((0,k) : ℝ × ℝ), 0 < p.1 →
      ∃ y ∈ cappedUnitDirections, H p y = Q p ∧
        let x := scaledDepth p.1 y.1
        let multiplier := (movingGradient rho (p,x)).2
        let slack := x.2-x.1
        0 ≤ multiplier ∧ 0 ≤ slack ∧ multiplier*slack = 0 ∧
        ∀ ε ∈ Ioo 0 β,
          let samples : Set ((ℝ × ℝ) × ℝ) :=
            {u | u.1 ∈ depthTriangle 1 ∧ H p (u.1,angleDirection y.2 u.2) < Q p + ε*p.1^2}
          let angles := Ioc (-(Real.pi/2)) (3*Real.pi/2)
          let sampleMeasure := (volume : Measure (ℝ × ℝ)).prod
            ((volume : Measure ℝ).restrict angles)
          let actual := (sampleMeasure.restrict samples).map
            (fun u =>
              let d := angleDirection y.2 u.2
              (scaledDepth p.1 u.1, (y.2.1*d.2-y.2.2*d.1)/p.1))
          let reference := (volume : Measure ((ℝ × ℝ) × ℝ)).restrict
            (centeredSublevel A D G multiplier x ε)
          0 < actual.real univ ∧ 0 < reference.real univ ∧
          ∀ E : Set ((ℝ × ℝ) × ℝ), MeasurableSet E →
            |actual.real E / actual.real univ - reference.real E / reference.real univ| ≤ η := by
  intro readH rho hRoot η hη A D k G H Q
  let factor (δ : ℝ) := ((1-δ)/(1+δ))^3
  have hCont : ContinuousAt factor 0 := by
    unfold factor
    exact ((by fun_prop : ContinuousAt (fun x : ℝ => 1-x) 0).div
      (by fun_prop : ContinuousAt (fun x : ℝ => 1+x) 0) (by norm_num)).pow 3
  have hNear : ∀ᶠ δ in 𝓝 (0 : ℝ), 1-η < factor δ :=
    hCont.eventually (Ioi_mem_nhds (by simp [factor]; linarith))
  have hChoose : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧ δ < 1 ∧ 1-η < factor δ := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
      nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
      nhdsWithin_le_nhds hNear] with d hPos hLT hVal
    exact ⟨hPos,hLT,hVal⟩
  obtain ⟨δ,hδ,hδOne,hFactor⟩ := hChoose.exists
  obtain ⟨R,hR,β,hβ,hTV⟩ := actual_joint_distribution_at_fixed_tolerance hRoot δ hδ hδOne
  have hErr : ∀ᶠ p : ℝ × ℝ in 𝓝 (0,k), 1 - Real.sqrt (1-(p.1*(R/2))^2)*factor δ < η := by
    let err (p : ℝ × ℝ) := 1 - Real.sqrt (1-(p.1*(R/2))^2)*factor δ
    have hErrCont : Continuous err := by unfold err; fun_prop
    have hZero : err (0,k) < η := by
      dsimp [err]
      simp
      linarith only [hFactor]
    exact hErrCont.continuousAt.eventually (Iio_mem_nhds hZero)
  refine ⟨β,hβ,?_⟩
  filter_upwards [hTV,hErr] with p hp hError
  intro ht
  obtain ⟨y,hy,hMin,hμ,hs,hComp,hAt⟩ := hp ht
  refine ⟨y,hy,hMin,hμ,hs,hComp,?_⟩
  intro ε hε
  have hRead (u : (ℝ × ℝ) × ℝ) :
      let d := angleDirection y.2 u.2
      y.2.1*d.2-y.2.2*d.1 = Real.sin u.2 :=
    angleDirection_det hy.2 u.2
  simp only [hRead]
  obtain ⟨hActualPos,hRefPos,hEvents⟩ := hAt ε hε
  refine ⟨hActualPos,hRefPos,?_⟩
  intro E hE
  exact (hEvents E hE).trans hError.le

end

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.SignedJointDistribution
