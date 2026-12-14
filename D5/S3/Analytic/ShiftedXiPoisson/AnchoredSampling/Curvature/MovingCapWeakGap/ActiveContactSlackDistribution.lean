/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ActiveContactSlackDistribution
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ActiveContactSlackDistribution
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Uniform triangular approximation for the physical slack law on the active side. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactMultiplier
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactSlackDistribution

/-! The active-cap law in original sample coordinates. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ActiveContactSlackDistribution

open MeasureTheory Set
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactSlackDistribution

noncomputable section

private def activeHeight (α z : ℝ) : ℝ := max (1 - z - α * z ^ 2) 0

private theorem active_mass_deficit (α : ℝ) :
    (∫ z in (0 : ℝ)..1, activeHeight 0 z) = 1 / 2 ∧
    (∫ z in (0 : ℝ)..1, activeHeight 0 z - activeHeight α z) ≤ α / 3 := by
  have hUnit : ∀ z ∈ Icc (0 : ℝ) 1, activeHeight 0 z = 1 - z := by
    intro z hz
    simpa [activeHeight] using hz.2
  have hMass : (∫ z in (0 : ℝ)..1, activeHeight 0 z) = 1 / 2 := by
    calc
      _ = ∫ z in (0 : ℝ)..1, 1 - z :=
        intervalIntegral.integral_congr (by rw [uIcc_of_le zero_le_one]; exact hUnit)
      _ = _ := by
        have hOne : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 1 :=
          continuous_const.intervalIntegrable _ _
        have hId : IntervalIntegrable (fun z : ℝ => z) volume 0 1 :=
          continuous_id.intervalIntegrable _ _
        rw [intervalIntegral.integral_sub hOne hId, intervalIntegral.integral_const, integral_id]
        norm_num
  refine ⟨hMass, ?_⟩
  calc
    _ ≤ ∫ z in (0 : ℝ)..1, α * z ^ 2 := by
      have hCont (r : ℝ) : Continuous (activeHeight r) := by unfold activeHeight; fun_prop
      refine intervalIntegral.integral_mono_on zero_le_one
        (((hCont 0).sub (hCont α)).intervalIntegrable 0 1)
        ((by fun_prop : Continuous (fun z : ℝ => α * z ^ 2)).intervalIntegrable 0 1) ?_
      intro z hz
      rw [hUnit z hz]
      dsimp only [activeHeight]
      linarith [le_max_left (1 - z - α * z ^ 2) 0]
    _ = α / 3 := by rw [intervalIntegral.integral_const_mul, integral_pow]; norm_num; ring

private theorem active_height_order {α : ℝ} (hα : 0 ≤ α) (z : ℝ) :
    activeHeight α z ≤ activeHeight 0 z := by
  unfold activeHeight
  apply max_le_max _ le_rfl
  nlinarith [mul_nonneg hα (sq_nonneg z)]

private def activeMeasure (α : ℝ) : Measure ℝ :=
  ((volume : Measure ℝ).restrict (Ioc 0 1)).withDensity
    (fun z => ENNReal.ofReal (activeHeight α z))

private theorem activeMeasure_mass (α : ℝ) :
    activeMeasure α univ = ENNReal.ofReal (∫ z in (0 : ℝ)..1, activeHeight α z) := by
  have hCont : Continuous (activeHeight α) := by unfold activeHeight; fun_prop
  have hInt : IntegrableOn (activeHeight α) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 (hCont.intervalIntegrable _ _)
  have hNonneg : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Ioc 0 1)] activeHeight α :=
    Filter.Eventually.of_forall fun z => le_max_right _ _
  rw [activeMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    intervalIntegral.integral_of_le zero_le_one, ofReal_integral_eq_lintegral_ofReal hInt hNonneg]

private instance (α : ℝ) : IsFiniteMeasure (activeMeasure α) :=
  ⟨by rw [activeMeasure_mass]; exact ENNReal.ofReal_lt_top⟩

private theorem activeMeasure_real (α : ℝ) :
    (activeMeasure α).real univ = ∫ z in (0 : ℝ)..1, activeHeight α z := by
  have hNonneg : 0 ≤ ∫ z in (0 : ℝ)..1, activeHeight α z :=
    intervalIntegral.integral_nonneg zero_le_one (fun z _ => le_max_right _ _)
  rw [Measure.real, activeMeasure_mass, ENNReal.toReal_ofReal hNonneg]

private theorem active_model_event_bound {α : ℝ} (hα : 0 ≤ α) (hSmall : α ≤ 1)
    (E : Set ℝ) (hE : MeasurableSet E) :
    |(activeMeasure α).real E / (activeMeasure α).real univ -
        (activeMeasure 0).real E / (activeMeasure 0).real univ| ≤ 2 * α / 3 := by
  obtain ⟨_, hError⟩ := active_mass_deficit α
  have hCont (r : ℝ) : Continuous (activeHeight r) := by unfold activeHeight; fun_prop
  rw [intervalIntegral.integral_sub ((hCont 0).intervalIntegrable 0 1)
    ((hCont α).intervalIntegrable 0 1), ← activeMeasure_real, ← activeMeasure_real] at hError
  have hBase : (activeMeasure 0).real univ = 1 / 2 :=
    (activeMeasure_real 0).trans (active_mass_deficit α).1
  have hMassPos : 0 < (activeMeasure α).real univ := by linarith
  have hOrder : activeMeasure α ≤ activeMeasure 0 :=
    withDensity_mono (Filter.Eventually.of_forall fun z =>
      ENNReal.ofReal_le_ofReal (active_height_order hα z))
  have hBound :
      1 - (activeMeasure α).real univ / (activeMeasure 0).real univ ≤ 2 * α / 3 := by
    rw [hBase]
    rw [hBase] at hError
    linarith
  exact (normalized_event_distance_of_measure_brackets
    (activeMeasure α) (activeMeasure α) (activeMeasure 0) (activeMeasure 0)
    le_rfl hOrder hOrder le_rfl hMassPos E hE).trans hBound

open scoped ENNReal

private theorem activeMeasure_halfline {α : ℝ} (hα : 0 ≤ α) :
    ((volume : Measure ℝ).restrict (Ioi 0)).withDensity
        (fun z => ENNReal.ofReal (activeHeight α z)) = activeMeasure α := by
  rw [activeMeasure, ← withDensity_indicator measurableSet_Ioc,
    ← withDensity_indicator measurableSet_Ioi]
  refine withDensity_congr_ae (Filter.Eventually.of_forall ?_)
  intro z
  by_cases hz : 0 < z
  · by_cases hOne : z ≤ 1
    · simp [Set.indicator_of_mem, hz, hOne]
    · have hVal : activeHeight α z = 0 := by
        unfold activeHeight
        exact max_eq_right (by nlinarith [mul_nonneg hα (sq_nonneg z)])
      simp [Set.indicator_of_notMem, hz, hOne, hVal]
  · simp [Set.indicator_of_notMem, hz]

private def slackReference (lambda : ℝ) : Measure ℝ :=
  ((volume : Measure ℝ).restrict (Ioi 0)).withDensity
    (fun v => ENNReal.ofReal (1-v^2-lambda*v))

private theorem map_slackReference {lambda : ℝ} (hlambda : 0 < lambda) :
    (slackReference lambda).map (fun v => lambda * v) =
      ENNReal.ofReal lambda⁻¹ • activeMeasure (lambda⁻¹ ^ 2) := by
  let scale (v : ℝ) := lambda * v
  let density (z : ℝ) := ENNReal.ofReal (activeHeight (lambda⁻¹ ^ 2) z)
  have hScale : Measurable scale := by unfold scale; fun_prop
  have hDensity : Measurable density := by unfold density activeHeight; fun_prop
  have hPull (v : ℝ) : ENNReal.ofReal (1-v^2-lambda*v) = density (scale v) := by
    unfold density activeHeight scale
    rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left (show (0 : ℝ≥0∞) ≤ _ from bot_le)]
    congr 1
    field_simp [hlambda.ne']
    ring
  have hPre : scale ⁻¹' (Ioi (0 : ℝ)) = Ioi 0 := by
    ext x
    change 0 < lambda * x ↔ 0 < x
    simpa using (mul_pos_iff_of_pos_left hlambda : 0 < lambda * x ↔ 0 < x)
  have hChange :
      ((volume : Measure ℝ).restrict (Ioi 0)).map scale =
        ENNReal.ofReal lambda⁻¹ • (volume : Measure ℝ).restrict (Ioi 0) := by
    calc
      _ = ((volume : Measure ℝ).map scale).restrict (Ioi 0) := by
        rw [Measure.restrict_map hScale measurableSet_Ioi, hPre]
      _ = _ := by
        change ((volume : Measure ℝ).map (fun v => lambda * v)).restrict (Ioi 0) =
          ENNReal.ofReal lambda⁻¹ • _
        rw [Real.map_volume_mul_left hlambda.ne', abs_of_pos (inv_pos.mpr hlambda),
          Measure.restrict_smul]
  have hComp : (fun v => ENNReal.ofReal (1-v^2-lambda*v)) = fun v => density (scale v) :=
    funext hPull
  rw [slackReference, hComp, ← activeMeasure_halfline (sq_nonneg lambda⁻¹)]
  change (((volume : Measure ℝ).restrict (Ioi 0)).withDensity
    (fun v => density (scale v))).map scale =
      ENNReal.ofReal lambda⁻¹ • ((volume : Measure ℝ).restrict (Ioi 0)).withDensity density
  ext E hE
  rw [Measure.map_apply hScale hE, withDensity_apply _ (hScale hE),
    ← setLIntegral_map hE hDensity hScale,
    hChange, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul,
    Measure.smul_apply, smul_eq_mul, withDensity_apply _ hE]

private theorem actual_active_event_bound (actual : Measure ℝ) {lambda eta : ℝ}
    (hlambda : 1 ≤ lambda)
    (hActual : ∀ E : Set ℝ, MeasurableSet E →
      |actual.real E / actual.real univ -
        (slackReference lambda).real E / (slackReference lambda).real univ| ≤ eta)
    (E : Set ℝ) (hE : MeasurableSet E) :
    let scale (v : ℝ) := lambda * v
    let observed := actual.map scale
    |observed.real E / observed.real univ -
      (activeMeasure 0).real E / (activeMeasure 0).real univ| ≤ eta + 2 * lambda⁻¹ ^ 2 / 3 := by
  intro scale observed
  have hPos : 0 < lambda := zero_lt_one.trans_le hlambda
  have hScale : Measurable scale := by unfold scale; fun_prop
  have hOne : lambda⁻¹ ^ 2 ≤ 1 := by
    have hInv : lambda⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hlambda
    simpa using pow_le_pow_left₀ (inv_nonneg.mpr hPos.le) hInv 2
  let model := (slackReference lambda).map scale
  have hNormalize (m : Measure ℝ) :
      (m.map scale).real E / (m.map scale).real univ =
        m.real (scale ⁻¹' E) / m.real univ := by
    simp only [Measure.real, Measure.map_apply hScale hE,
      Measure.map_apply hScale MeasurableSet.univ, preimage_univ]
  have hApprox : |observed.real E / observed.real univ - model.real E / model.real univ| ≤ eta := by
    change |(actual.map scale).real E / (actual.map scale).real univ -
      ((slackReference lambda).map scale).real E / ((slackReference lambda).map scale).real univ| ≤ eta
    rw [hNormalize, hNormalize]
    exact hActual (scale ⁻¹' E) (hScale hE)
  have hModel : model.real E / model.real univ =
      (activeMeasure (lambda⁻¹ ^ 2)).real E / (activeMeasure (lambda⁻¹ ^ 2)).real univ := by
    dsimp [model, scale]
    rw [map_slackReference hPos]
    simp only [Measure.real, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hPos.le)]
    exact mul_div_mul_left _ _ (inv_ne_zero hPos.ne')
  exact (abs_sub_le _ (model.real E / model.real univ) _).trans
    (add_le_add hApprox (hModel ▸ active_model_event_bound (sq_nonneg lambda⁻¹) hOne E hE))

open Filter Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap WeightedCappedLimit JointDirectionReduction QuarticDepthInfima
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open MovingCapWeakGap MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactProfile
open MovingCapWeakGap.ContactSublevelVolume

set_option maxHeartbeats 800000 in
-- The specialization elaborates the full physical sample measure.
private theorem active_slack_approximation :
    let readH (input : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ)) :=
      let (c, w, x, d) := input
      lineHessian (normalizeCost 1 0 w c) x d
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 → ∀ η > 0,
    let A := 5*anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let a := A*D/(A+D)
    let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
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
          let width := Real.sqrt (ε/a)
          let samples : Set ((ℝ × ℝ) × ℝ) :=
            {u | u.1 ∈ depthTriangle 1 ∧ H p (u.1,angleDirection y.2 u.2) < Q p + ε*p.1^2}
          let angles := Ioc (-(Real.pi/2)) (3*Real.pi/2)
          let sampleMeasure := (volume : Measure (ℝ × ℝ)).prod
            ((volume : Measure ℝ).restrict angles)
          let actual := (sampleMeasure.restrict samples).map
            (fun u => ((1-u.1.2)/p.1-slack)/width)
          let lambda := multiplier*width/ε
          let scaled := actual.map (fun v => lambda*v)
          let reference := activeMeasure 0
          1 ≤ lambda → 0 < scaled.real univ ∧
            ∀ E : Set ℝ, MeasurableSet E →
              |scaled.real E / scaled.real univ - reference.real E / reference.real univ| ≤
                η + 2 * lambda⁻¹ ^ 2 / 3 := by
  intro readH rho hRoot η hη A D a k H Q
  obtain ⟨β, hβ, hLaw⟩ := moving_cap_slack_distribution hRoot η hη
  refine ⟨β, hβ, ?_⟩
  filter_upwards [hLaw] with p hp
  intro ht
  obtain ⟨y, hy, hMin, hμ, hs, hComp, hLocal⟩ := hp ht
  refine ⟨y,hy,hMin,hμ,hs,hComp,?_⟩
  intro ε hε width samples angles sampleMeasure actual lambda scaled reference hlambda
  have hMu : (movingGradient rho (p,scaledDepth p.1 y.1)).2 ≠ 0 := by
    intro hZero
    have hZeroLambda : lambda = 0 := by
      dsimp [lambda]
      rw [hZero, zero_mul, zero_div]
    linarith
  have hSlack : (scaledDepth p.1 y.1).2 - (scaledDepth p.1 y.1).1 = 0 :=
    Or.resolve_left (mul_eq_zero.mp hComp) hMu
  obtain ⟨hPos, _, hApprox⟩ := hLocal ε hε
  have hScale : Measurable (fun v : ℝ => lambda * v) := by fun_prop
  refine ⟨?_, ?_⟩
  · simpa [scaled, Measure.real, Measure.map_apply hScale MeasurableSet.univ] using hPos
  intro E hE
  refine actual_active_event_bound actual hlambda ?_ E hE
  intro B hB
  have h := hApprox B hB
  let originalRef := ((volume : Measure ℝ).restrict
    (Ioi (-((scaledDepth p.1 y.1).2-(scaledDepth p.1 y.1).1)/width))).withDensity
    (fun v => ENNReal.ofReal (1-v^2-lambda*v))
  have hEqual : originalRef = slackReference lambda := by
    dsimp only [originalRef, slackReference]
    rw [hSlack, neg_zero, zero_div]
  change |actual.real B / actual.real univ - originalRef.real B / originalRef.real univ| ≤ η at h
  rwa [hEqual] at h

private theorem active_scale_bounds {a d μ ε : ℝ}
    (ha : 0 < a) (hd : 0 < d) (hε : 0 < ε)
    (hsmall : ε ≤ a * d^2) (hμ : a * d ≤ μ) :
    let lambda := μ * Real.sqrt (ε/a) / ε
    1 ≤ lambda ∧ lambda⁻¹ ^ 2 ≤ ε / (a*d^2) := by
  intro lambda
  let w := Real.sqrt (ε/a)
  have hw : 0 < w := Real.sqrt_pos.2 (div_pos hε ha)
  have hw2 : w^2 = ε/a := Real.sq_sqrt (div_nonneg hε.le ha.le)
  have hwle : w ≤ d := by
    have hSquare : w^2 ≤ d^2 := by rw [hw2]; exact (div_le_iff₀ ha).2 (by linarith)
    nlinarith [mul_nonneg hw.le hd.le]
  have hεw : ε = a*w^2 := by rw [hw2]; field_simp
  have hlam : lambda = μ / (a*w) := by
    change μ*w/ε = _
    rw [hεw]
    field_simp [ha.ne',hw.ne']
  have hLower : d/w ≤ lambda := by
    rw [hlam]
    exact (div_le_div_iff₀ hw (mul_pos ha hw)).2 (by
      have := mul_le_mul_of_nonneg_right hμ hw.le
      linarith only [this])
  have hOne : 1 ≤ lambda :=
    ((le_div_iff₀ hw).2 (by simpa using hwle)).trans hLower
  have hRatio : lambda⁻¹ ≤ w/d := by
    rw [← inv_div]
    exact (inv_le_inv₀ (zero_lt_one.trans_le hOne) (div_pos hd hw)).2 hLower
  refine ⟨hOne, ?_⟩
  calc
    lambda⁻¹ ^ 2 ≤ (w/d)^2 := pow_le_pow_left₀ (by positivity) hRatio 2
    _ = ε / (a*d^2) := by rw [div_pow,hw2,div_div]

open MovingCapWeakGap.ContactMultiplier

set_option maxHeartbeats 800000 in
-- The proof aligns two local estimates with a change of measure coordinates.
/-- Uniform triangular approximation of the physical slack below the contact curve. -/
theorem moving_cap_active_slack_distribution :
    let readH (input : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ)) :=
      let (c, w, x, d) := input
      lineHessian (normalizeCost 1 0 w c) x d
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    let A := 5*anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let a := A*D/(A+D)
    let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
    let H (p : ℝ × ℝ) (sample : (ℝ × ℝ) × (ℝ × ℝ)) :=
      readH (capAt rho p,p.1^5,sample.1,sample.2)
    let Q (p : ℝ × ℝ) := sInf (H p '' cappedUnitDirections)
    ∃ W : ℝ → ℝ, W 0 = k ∧ ContDiffAt ℝ 2 W 0 ∧
      ∀ η > 0, ∃ β > 0, ∀ᶠ p in 𝓝 ((0,k) : ℝ × ℝ), 0 < p.1 →
      let d := W p.1 - p.2
      0 < d →
      ∃ y ∈ cappedUnitDirections, H p y = Q p ∧
        let x := scaledDepth p.1 y.1
        let multiplier := (movingGradient rho (p,x)).2
        let slack := x.2-x.1
        a*d ≤ multiplier ∧ slack = 0 ∧
        ∀ ε ∈ Ioo 0 β,
          let samples : Set ((ℝ × ℝ) × ℝ) :=
            {u | u.1 ∈ depthTriangle 1 ∧ H p (u.1,angleDirection y.2 u.2) < Q p + ε*p.1^2}
          let angles := Ioc (-(Real.pi/2)) (3*Real.pi/2)
          let sampleMeasure := (volume : Measure (ℝ × ℝ)).prod
            ((volume : Measure ℝ).restrict angles)
          let scaled := (sampleMeasure.restrict samples).map
            (fun u => multiplier * ((1-u.1.2)/p.1) / ε)
          let reference := ((volume : Measure ℝ).restrict (Ioc 0 1)).withDensity
            (fun z => ENNReal.ofReal (1-z))
          let lambda := multiplier * Real.sqrt (ε/a) / ε
          (ε ≤ a*d^2 → 1 ≤ lambda) ∧
          (1 ≤ lambda → 0 < scaled.real univ ∧ reference.real univ = 1/2 ∧
            ∀ E : Set ℝ, MeasurableSet E →
              let error := |scaled.real E / scaled.real univ -
                reference.real E / reference.real univ|
              error ≤ η + 2 * lambda⁻¹ ^ 2 / 3 ∧
              (ε ≤ a*d^2 → error ≤ η + 2 * (ε / (a*d^2)) / 3)) := by
  intro _ rho hRoot A D a k _ _
  obtain ⟨_, hA, _, hD, _, _⟩ := moving_stationary_branch hRoot (k := k) rfl
  have ha : 0 < a := by dsimp [a,A,D]; positivity
  obtain ⟨W, _, _, hW, hWDiff, _, hMultiplier⟩ := moving_cap_contact_multiplier hRoot
  refine ⟨W,hW,hWDiff,?_⟩
  intro η hη
  obtain ⟨β, hβ, hLaw⟩ := active_slack_approximation hRoot η hη
  refine ⟨β,hβ,?_⟩
  filter_upwards [hLaw,hMultiplier a ha] with p hp hM
  intro ht d hd
  obtain ⟨y, hy, hMin, _, _, hComp, hLocal⟩ := hp ht
  let μ := (movingGradient rho (p,scaledDepth p.1 y.1)).2
  have hM' := (hM ht y hy hMin).2.2.2.1
  have hClose : |μ - 2*a*d| ≤ a*d := by
    have hEq : 2*A*D/(A+D) = 2*a := by dsimp [a]; ring
    have hPos : max 0 (W p.1-p.2) = d := max_eq_right hd.le
    change |μ - (2*A*D/(A+D))*max 0 (W p.1-p.2)| ≤ a * max 0 (W p.1-p.2) at hM'
    simpa only [hEq,hPos] using hM'
  have hMu : a*d ≤ μ := by
    have hNeg := (abs_le.mp hClose).1
    linarith
  have hμPos : 0 < μ := (mul_pos ha hd).trans_le hMu
  have hSlack : (scaledDepth p.1 y.1).2 - (scaledDepth p.1 y.1).1 = 0 :=
    Or.resolve_left (mul_eq_zero.mp hComp) hμPos.ne'
  refine ⟨y, hy, hMin, hMu, hSlack, ?_⟩
  intro ε hε samples angles sampleMeasure scaled reference lambda
  have hScaleBounds (hSmall : ε ≤ a*d^2) :
      1 ≤ lambda ∧ lambda⁻¹ ^ 2 ≤ ε / (a*d^2) :=
    active_scale_bounds ha hd hε.1 hSmall hMu
  refine ⟨fun hSmall => (hScaleBounds hSmall).1, ?_⟩
  intro hOne
  let width := Real.sqrt (ε/a)
  have hWidth : 0 < width := Real.sqrt_pos.2 (div_pos hε.1 ha)
  let physical := sampleMeasure.restrict samples
  let normRead (u : (ℝ × ℝ) × ℝ) := ((1-u.1.2)/p.1 -
    ((scaledDepth p.1 y.1).2 - (scaledDepth p.1 y.1).1))/width
  let scale (v : ℝ) := lambda*v
  have hNorm : Measurable normRead := by unfold normRead; fun_prop
  have hScale : Measurable scale := by unfold scale; fun_prop
  have hMap : (physical.map normRead).map scale = scaled := by
    rw [Measure.map_map hScale hNorm]
    congr 1
    funext u
    dsimp only [Function.comp_apply, scale, normRead]
    change (μ * width / ε) * _ = _
    rw [hSlack, sub_zero]
    field_simp [hWidth.ne', hε.1.ne']
    exact mul_comm μ _
  obtain ⟨hPos,hEvents⟩ := hLocal ε hε hOne
  change 0 < ((physical.map normRead).map scale).real univ at hPos
  rw [hMap] at hPos
  have hReference : reference = activeMeasure 0 := by
    dsimp only [reference, activeMeasure, activeHeight]
    congr 1
    funext z
    rw [zero_mul, sub_zero, ENNReal.ofReal_max, ENNReal.ofReal_zero]
    exact (max_eq_left (show (0 : ℝ≥0∞) ≤ ENNReal.ofReal (1-z) from bot_le)).symm
  refine ⟨hPos, by rw [hReference, activeMeasure_real]; exact (active_mass_deficit 0).1, ?_⟩
  intro E hE error
  have hEvent := hEvents E hE
  change |((physical.map normRead).map scale).real E /
      ((physical.map normRead).map scale).real univ -
      (activeMeasure 0).real E / (activeMeasure 0).real univ| ≤ η + 2 * lambda⁻¹ ^ 2 / 3 at hEvent
  rw [hMap, ← hReference] at hEvent
  refine ⟨hEvent, fun hSmall => hEvent.trans ?_⟩
  exact add_le_add_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hScaleBounds hSmall).2 (by norm_num : (0 : ℝ) ≤ 2))
    (by norm_num : (0 : ℝ) ≤ 3)) η

end

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ActiveContactSlackDistribution
