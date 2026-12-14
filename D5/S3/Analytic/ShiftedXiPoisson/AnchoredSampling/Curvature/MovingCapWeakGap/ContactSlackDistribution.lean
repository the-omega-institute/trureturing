/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactSlackDistribution
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactSlackDistribution
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Uniform conditional distribution of the slack in near-minimizing Hessian samples. -/

import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactSublevelVolume

/-! Conditional laws for the original depth and direction measure near cap contact. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactSlackDistribution

noncomputable section

open Set MeasureTheory

variable {α : Type*} [MeasurableSpace α]

/-- Two normalized finite measures with common lower and upper measures
differ on a measurable event by at most the relative mass between the bounds. -/
private theorem normalized_event_distance_of_measure_brackets
    (lower first second upper : Measure α)
    [IsFiniteMeasure lower] [IsFiniteMeasure first]
    [IsFiniteMeasure second] [IsFiniteMeasure upper]
    (hLowerFirst : lower ≤ first) (hLowerSecond : lower ≤ second)
    (hFirstUpper : first ≤ upper) (hSecondUpper : second ≤ upper)
    (hPositive : 0 < lower.real univ) (event : Set α) (hevent : MeasurableSet event) :
    |first.real event / first.real univ - second.real event / second.real univ| ≤
      1 - lower.real univ / upper.real univ := by
  have real_mono {μ ν : Measure α} [IsFiniteMeasure ν] (h : μ ≤ ν) (s : Set α) :
      μ.real s ≤ ν.real s :=
    ENNReal.toReal_mono (measure_ne_top _ _) (h s)
  have hFirst : 0 < first.real univ := hPositive.trans_le (real_mono hLowerFirst univ)
  have hSecond : 0 < second.real univ := hPositive.trans_le (real_mono hLowerSecond univ)
  have hUpper : 0 < upper.real univ := hFirst.trans_le (real_mono hFirstUpper univ)
  have event_lower {μ : Measure α} [IsFiniteMeasure μ] (hLow : lower ≤ μ)
      (hHigh : μ ≤ upper) (hμ : 0 < μ.real univ) (s : Set α) :
      lower.real s / upper.real univ ≤ μ.real s / μ.real univ :=
    (div_le_div_of_nonneg_left ENNReal.toReal_nonneg hμ (real_mono hHigh univ)).trans
      (div_le_div_of_nonneg_right (real_mono hLow s) hμ.le)
  have first_event := event_lower hLowerFirst hFirstUpper hFirst event
  have second_event := event_lower hLowerSecond hSecondUpper hSecond event
  have first_compl := event_lower hLowerFirst hFirstUpper hFirst eventᶜ
  have second_compl := event_lower hLowerSecond hSecondUpper hSecond eventᶜ
  simp only [measureReal_compl hevent, sub_div, div_self hFirst.ne', div_self hSecond.ne']
    at first_compl second_compl
  exact abs_le.mpr ⟨by linarith only [second_compl,first_event],
    by linarith only [first_compl,second_event]⟩

open scoped ENNReal
open Filter Topology

private theorem normalized_slack_mass_pos (multiplier slack : ℝ) (hSlack : 0 ≤ slack) :
    0 < ∫⁻ v in Ioi (-slack), ENNReal.ofReal (1-v^2-multiplier*v) := by
  let f (v : ℝ) := 1-v^2-multiplier*v
  have hf : Continuous f := by unfold f; fun_prop
  have hEvent : {v | (1/2 : ℝ) < f v} ∈ 𝓝 (0 : ℝ) :=
    hf.continuousAt.eventually (Ioi_mem_nhds (by norm_num [f]))
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp hEvent
  have hSupport : Ioo 0 r ⊆ Ioi (-slack) :=
    fun v hv => (neg_nonpos.mpr hSlack).trans_lt hv.1
  have hMass :
      (∫⁻ _ in Ioo (0 : ℝ) r, ENNReal.ofReal (1/2 : ℝ)) ≤
        ∫⁻ v in Ioo (0 : ℝ) r, ENNReal.ofReal (f v) := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with v hv
    refine ENNReal.ofReal_le_ofReal ((hBall ?_).le)
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hv.1]
    exact hv.2
  rw [setLIntegral_const, Real.volume_Ioo, sub_zero] at hMass
  have hPos : 0 < ENNReal.ofReal (1/2 : ℝ) * ENNReal.ofReal r :=
    by rw [← ENNReal.ofReal_mul (by norm_num : 0 ≤ (1/2 : ℝ))]
       exact ENNReal.ofReal_pos.mpr (mul_pos (by norm_num) hr)
  exact (hPos.trans_le hMass).trans_le (lintegral_mono_set hSupport)

open Set MeasureTheory
open scoped ENNReal


private def normalSample (t slack width : ℝ) (sample : (ℝ × ℝ) × ℝ) : ℝ :=
  ((1-sample.1.2)/t-slack)/width

private def normalChart (slack width : ℝ) (sample : (ℝ × ℝ) × ℝ) : ℝ :=
  (sample.1.2-sample.1.1-slack)/width

private def restore (t : ℝ) (u : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ :=
  ((1-t*(u.1.2+u.1.1),1-t*(u.1.2-u.1.1)),u.2)

private def unroll (t : ℝ) (u : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ :=
  (u.1,Real.sin u.2/t)

private theorem restrict_chart_to_event (t slack width : ℝ) (ht : t ≠ 0)
    (model : Set ((ℝ × ℝ) × ℝ)) (event : Set ℝ) :
    restore t '' (unroll t ⁻¹' (model ∩ normalChart slack width ⁻¹' event)) =
      (restore t '' (unroll t ⁻¹' model)) ∩ normalSample t slack width ⁻¹' event := by
  have hObservation : normalChart slack width ∘ unroll t =
      normalSample t slack width ∘ restore t := by
    funext u
    dsimp [normalChart,normalSample,unroll,restore]
    rw [sub_sub_cancel, mul_div_cancel_left₀ _ ht]
  rw [preimage_inter, preimage_preimage]
  change restore t '' (unroll t ⁻¹' model ∩ (normalChart slack width ∘ unroll t) ⁻¹' event) = _
  rw [hObservation]
  change restore t '' (unroll t ⁻¹' model ∩ restore t ⁻¹' (normalSample t slack width ⁻¹' event)) = _
  rw [image_inter_preimage]

open private physical_chart_volume from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactSublevelVolume

private def physicalVolume : Measure ((ℝ × ℝ) × ℝ) :=
  (volume : Measure (ℝ × ℝ)).prod
    ((volume : Measure ℝ).restrict (Ioc (-(Real.pi/2)) (3*Real.pi/2)))

private theorem chart_observation_brackets (t δ slack width : ℝ)
    (ht : 0 < t) (hδ : δ < 1) (S : Set ((ℝ × ℝ) × ℝ)) (hS : MeasurableSet S)
    (hSupport : ∀ u ∈ S, |t*u.2| ≤ δ)
    (hEven : ∀ z b, (z,-b) ∈ S ↔ (z,b) ∈ S) :
    let chart := ((volume : Measure ((ℝ × ℝ) × ℝ)).restrict S).map (normalChart slack width)
    let physical := (physicalVolume.restrict (restore t '' (unroll t ⁻¹' S))).map
      (normalSample t slack width)
    ENNReal.ofReal (4*t^3) • chart ≤ physical ∧
      physical ≤ ENNReal.ofReal (4*t^3 / Real.sqrt (1-δ^2)) • chart := by
  intro chart physical
  have hSample : Measurable (normalSample t slack width) := by unfold normalSample; fun_prop
  have hChart : Measurable (normalChart slack width) := by unfold normalChart; fun_prop
  have hEvent (event : Set ℝ) (hevent : MeasurableSet event) :
      ENNReal.ofReal (4*t^3) * chart event ≤ physical event ∧
        physical event ≤ ENNReal.ofReal (4*t^3 / Real.sqrt (1-δ^2)) * chart event := by
    let T := S ∩ normalChart slack width ⁻¹' event
    have hT : MeasurableSet T := hS.inter (hChart hevent)
    have hEvenT (z : ℝ × ℝ) (b : ℝ) : (z,-b) ∈ T ↔ (z,b) ∈ T :=
      and_congr (hEven z b) Iff.rfl
    have hb := physical_chart_volume t δ ht hδ T hT (fun u hu => hSupport u hu.1) hEvenT
    dsimp only [chart,physical]
    rw [Measure.map_apply hSample hevent, Measure.map_apply hChart hevent,
      Measure.restrict_apply (hSample hevent), Measure.restrict_apply (hChart hevent)]
    rw [inter_comm (normalSample t slack width ⁻¹' event),
      ← restrict_chart_to_event t slack width ht.ne' S event,
      inter_comm (normalChart slack width ⁻¹' event)]
    exact hb
  constructor
  · apply Measure.le_iff.mpr
    intro E hE
    simpa only [Measure.smul_apply, smul_eq_mul] using (hEvent E hE).1
  · apply Measure.le_iff.mpr
    intro E hE
    simpa only [Measure.smul_apply, smul_eq_mul] using (hEvent E hE).2


open Set MeasureTheory
open scoped ENNReal


open private centeredSublevel centered_coordinates_preserving model_slice_volume normalized_model_slice from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactSublevelVolume

private theorem centered_slack_tail {A D G multiplier : ℝ} {x : ℝ × ℝ}
    (hA : 0 < A) (hD : 0 < D) (hG : 0 < G) (hComp : multiplier*(x.1-x.2) = 0)
    {width ε : ℝ} (hWidth : 0 < width) (hε : 0 < ε)
    (hScale : (A*D/(A+D))*width^2 = ε) (cutoff : ℝ) :
    let slack := x.2-x.1
    volume (centeredSublevel A D G multiplier x ε ∩
      {u : (ℝ × ℝ) × ℝ | cutoff ≤ (u.1.2-u.1.1-slack)/width}) =
      ENNReal.ofReal (width*ε/(Real.sqrt (A+D)*Real.sqrt G)) * NNReal.pi *
        ∫⁻ v in Ioi (max (-slack/width) cutoff), ENNReal.ofReal (1-v^2-(multiplier*width/ε)*v) := by
  intro slack
  let a := A*D/(A+D)
  let f (z : ℝ × ℝ) := ((z.2-x.2)-(z.1-x.1), (A*(z.1-x.1)+D*(z.2-x.2))/(A+D))
  let f3 (u : (ℝ × ℝ) × ℝ) := ((f u.1).1,(f u.1).2,u.2)
  let wall := max (-slack) (width*cutoff)
  let box : Set (ℝ × ℝ × ℝ) := {p | wall ≤ p.1 ∧
    multiplier*p.1+a*p.1^2+(A+D)*p.2.1^2+G*p.2.2^2 < ε}
  have hf : MeasurePreserving f := centered_coordinates_preserving A D (add_pos hA hD) x
  have hExt : MeasurePreserving (Prod.map f (id : ℝ → ℝ)) := by
    refine ⟨hf.measurable.prodMap measurable_id,?_⟩
    rw [Measure.volume_eq_prod, ← Measure.map_prod_map _ _ hf.measurable measurable_id,
      hf.map_eq, Measure.map_id]
  have hF3 : MeasurePreserving f3 :=
    (volume_preserving_prodAssoc (α₁ := ℝ) (β₁ := ℝ) (γ₁ := ℝ)).comp hExt
  have hBox : MeasurableSet box := by
    apply MeasurableSet.inter (measurableSet_le measurable_const measurable_fst)
    exact measurableSet_lt (f := fun p : ℝ × ℝ × ℝ =>
      multiplier*p.1+a*p.1^2+(A+D)*p.2.1^2+G*p.2.2^2)
      (g := fun _ => ε) (by fun_prop) measurable_const
  have hSet : centeredSublevel A D G multiplier x ε ∩
      {u : (ℝ × ℝ) × ℝ | cutoff ≤ (u.1.2-u.1.1-slack)/width} = f3 ⁻¹' box := by
    ext u
    let r := u.1.1-x.1
    let q := u.1.2-x.2
    let z := (A*r+D*q)/(A+D)
    have hDepth : A*r^2+D*q^2 = (A+D)*z^2+a*(q-r)^2 := by
      dsimp [z,a]
      field_simp [(add_pos hA hD).ne']
      ring
    have hNormal : multiplier*(u.1.2-u.1.1) = multiplier*(q-r) := by
      dsimp [q,r]
      linarith only [hComp]
    have hSide : u.1.1 ≤ u.1.2 ↔ -slack ≤ q-r := by
      dsimp [slack,q,r]
      constructor <;> intro h <;> linarith only [h]
    have hCut : cutoff ≤ (u.1.2-u.1.1-slack)/width ↔ width*cutoff ≤ q-r := by
      rw [le_div_iff₀ hWidth, mul_comm cutoff]
      dsimp [q,r,slack]
      constructor <;> intro h <;> linarith only [h]
    change ((u.1.1 ≤ u.1.2 ∧ multiplier*(u.1.2-u.1.1)+A*r^2+D*q^2+G*u.2^2 < ε) ∧
      cutoff ≤ (u.1.2-u.1.1-slack)/width) ↔
        wall ≤ q-r ∧ multiplier*(q-r)+a*(q-r)^2+(A+D)*z^2+G*u.2^2 < ε
    rw [hSide,hCut,hNormal,show wall ≤ q-r ↔ -slack ≤ q-r ∧ width*cutoff ≤ q-r from max_le_iff]
    constructor
    · rintro ⟨⟨hOrder,hLevel⟩,hCut⟩
      exact ⟨⟨hOrder,hCut⟩,by linarith only [hLevel,hDepth]⟩
    · rintro ⟨⟨hOrder,hCut⟩,hLevel⟩
      exact ⟨⟨hOrder,by linarith only [hLevel,hDepth]⟩,hCut⟩
  rw [hSet, hF3.measure_preimage hBox.nullMeasurableSet]
  have hSlice := model_slice_volume a (A+D) G multiplier (-wall) ε (add_pos hA hD) hG
  simp only [neg_neg] at hSlice
  change volume box = _
  rw [hSlice]
  have hNorm := normalized_model_slice width a (A+D) G multiplier (-wall) ε
    hWidth (add_pos hA hD) hG hε hScale
  dsimp only at hNorm
  simp only [neg_neg] at hNorm
  rw [hNorm,show wall/width = max (-slack/width) cutoff by
    rw [show wall = max (-slack) (width*cutoff) from rfl,
      ← max_div_div_right hWidth.le, mul_comm width, mul_div_cancel_right₀ _ hWidth.ne']]

open private centered_model_slice_measure from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactSublevelVolume

private def slackMap (x : ℝ × ℝ) (width : ℝ) (u : (ℝ × ℝ) × ℝ) : ℝ :=
  (u.1.2-u.1.1-(x.2-x.1))/width

private theorem slack_map_density {A D G multiplier : ℝ} {x : ℝ × ℝ}
    (hA : 0 < A) (hD : 0 < D) (hG : 0 < G) (hComp : multiplier*(x.1-x.2) = 0)
    {width ε : ℝ} (hWidth : 0 < width) (hε : 0 < ε)
    (hScale : (A*D/(A+D))*width^2 = ε)
    (hFinite : volume (centeredSublevel A D G multiplier x ε) < ∞) :
    let S := centeredSublevel A D G multiplier x ε
    let slack := x.2-x.1
    let shape (v : ℝ) := ENNReal.ofReal (1-v^2-(multiplier*width/ε)*v)
    let C := ENNReal.ofReal (width*ε/(Real.sqrt (A+D)*Real.sqrt G)) * NNReal.pi
    ((volume : Measure ((ℝ × ℝ) × ℝ)).restrict S).map (slackMap x width) =
      C • (((volume : Measure ℝ).restrict (Ioi (-slack/width))).withDensity shape) := by
  intro S slack shape C
  let inner := (volume : Measure ((ℝ × ℝ) × ℝ)).restrict S
  have hMeas : Measurable (slackMap x width) := by unfold slackMap; fun_prop
  have : IsFiniteMeasure inner := ⟨by
    simpa [inner, Measure.restrict_apply_univ] using hFinite⟩
  apply Measure.ext_of_Ici
  intro cutoff
  change inner.map _ (Ici cutoff) = _
  rw [Measure.map_apply hMeas measurableSet_Ici, Measure.restrict_apply (hMeas measurableSet_Ici)]
  rw [inter_comm, Measure.smul_apply, smul_eq_mul, withDensity_apply _ measurableSet_Ici,
    restrict_Ioi_eq_restrict_Ici (a := -slack/width), Measure.restrict_restrict measurableSet_Ici,
    Ici_inter_Ici, max_comm cutoff, ← restrict_Ioi_eq_restrict_Ici]
  exact centered_slack_tail hA hD hG hComp hWidth hε hScale cutoff




open private centeredSublevel centered_model_slice_measure normalized_model_slice
  centered_model_contraction modelSublevel_support from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactSublevelVolume

private theorem centered_model_volume_pos_finite {A D G multiplier : ℝ} {x : ℝ × ℝ}
    (hA : 0 < A) (hD : 0 < D) (hG : 0 < G) (hMult : 0 ≤ multiplier)
    (hOrder : x.1 ≤ x.2) (hComp : multiplier*(x.1-x.2) = 0)
    {τ : ℝ} (hτ : 0 < τ) :
    0 < volume (centeredSublevel A D G multiplier x τ) ∧
      volume (centeredSublevel A D G multiplier x τ) < ∞ := by
  let a := A*D/(A+D)
  let width := Real.sqrt (τ/a)
  have ha : 0 < a := by dsimp [a]; positivity
  have hWidth : 0 < width := Real.sqrt_pos.mpr (div_pos hτ ha)
  have hScale : a*width^2 = τ := by
    dsimp [width]
    rw [Real.sq_sqrt (div_nonneg hτ.le ha.le)]
    field_simp [ha.ne']
  have hSlice := centered_model_slice_measure hA hD hG hComp τ
  dsimp only at hSlice
  rw [normalized_model_slice width a (A+D) G multiplier (x.2-x.1) τ
    hWidth (add_pos hA hD) hG hτ hScale] at hSlice
  constructor
  · unfold centeredSublevel
    rw [hSlice, neg_div]
    have hCoeff : 0 < width*τ/(Real.sqrt (A+D)*Real.sqrt G) := by positivity
    have hIntegral := normalized_slack_mass_pos (multiplier*width/τ) ((x.2-x.1)/width)
      (div_nonneg (sub_nonneg.mpr hOrder) hWidth.le)
    have hPi : 0 < (NNReal.pi : ℝ≥0∞) := by exact_mod_cast NNReal.pi_pos
    exact pos_iff_ne_zero.mpr (mul_ne_zero
      (mul_ne_zero (ENNReal.ofReal_pos.mpr hCoeff).ne' hPi.ne') hIntegral.ne')
  · let m := min A (min D G)
    have hm : 0 < m := lt_min hA (lt_min hD hG)
    let radius := 2*Real.sqrt (τ/m)
    have hr : 0 < radius := by
      dsimp [radius]
      exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (div_pos hτ hm))
    have hτr : τ ≤ m*(radius/2)^2 := by
      dsimp [radius]
      rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0),
        Real.sq_sqrt (div_nonneg hτ.le hm.le)]
      field_simp [hm.ne']
      exact le_rfl
    have hSupport : centeredSublevel A D G multiplier x τ ⊆ Metric.ball (x,0) radius := by
      rintro ⟨z,b⟩ ⟨hz,hVal⟩
      obtain ⟨hd,hb⟩ :=
        modelSublevel_support hm (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))
          ((min_le_right _ _).trans (min_le_right _ _)) hMult hr
          (Metric.mem_ball_self (half_pos hr)) hz hτr hVal
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero]
      exact ⟨hd,hb.trans (half_lt_self hr)⟩
    exact (measure_mono hSupport).trans_lt measure_ball_lt_top


private theorem compare_normal_observations
    (t δ slack width : ℝ) (ht : 0 < t) (hδ0 : 0 ≤ δ) (hδ : δ < 1)
    (L M U T : Set ((ℝ × ℝ) × ℝ))
    (hL : MeasurableSet L) (hU : MeasurableSet U)
    (hSupport : ∀ u ∈ U, |t*u.2| ≤ δ)
    (hEvenL : ∀ z b, (z,-b) ∈ L ↔ (z,b) ∈ L)
    (hEvenU : ∀ z b, (z,-b) ∈ U ↔ (z,b) ∈ U)
    (hLM : L ⊆ M) (hMU : M ⊆ U)
    (hLT : restore t '' (unroll t ⁻¹' L) ⊆ T)
    (hTU : T ⊆ restore t '' (unroll t ⁻¹' U))
    (hPositive : 0 < volume L) (hFinite : volume U < ∞) :
    let actual := (physicalVolume.restrict T).map (normalSample t slack width)
    let model := ((volume : Measure ((ℝ × ℝ) × ℝ)).restrict M).map (normalChart slack width)
    0 < actual.real univ ∧ 0 < model.real univ ∧
    ∀ E : Set ℝ, MeasurableSet E →
      |actual.real E / actual.real univ - model.real E / model.real univ| ≤
        1 - Real.sqrt (1-δ^2) * ((volume : Measure ((ℝ × ℝ) × ℝ)).real L /
          (volume : Measure ((ℝ × ℝ) × ℝ)).real U) := by
  intro actual model
  let chart (S : Set ((ℝ × ℝ) × ℝ)) :=
    ((volume : Measure ((ℝ × ℝ) × ℝ)).restrict S).map (normalChart slack width)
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
  have hSample : Measurable (normalSample t slack width) := by unfold normalSample; fun_prop
  have hChart : Measurable (normalChart slack width) := by unfold normalChart; fun_prop
  have hLower : lower ≤ actual :=
    (chart_observation_brackets t δ slack width ht hδ L hL
      (fun u hu => hSupport u (hMU (hLM hu))) hEvenL).1.trans
      (Measure.map_mono (Measure.restrict_mono_set physicalVolume hLT) hSample)
  have hUpper : actual ≤ upper :=
    (Measure.map_mono (Measure.restrict_mono_set physicalVolume hTU) hSample).trans
      (chart_observation_brackets t δ slack width ht hδ U hU hSupport hEvenU).2
  have hChartMono {X Y : Set ((ℝ × ℝ) × ℝ)} (hXY : X ⊆ Y) : chart X ≤ chart Y :=
    Measure.map_mono (Measure.restrict_mono_set _ hXY) hChart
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
  have hChartMass (S : Set ((ℝ × ℝ) × ℝ)) : chart S univ = volume S := by
    rw [show chart S = ((volume : Measure ((ℝ × ℝ) × ℝ)).restrict S).map
      (normalChart slack width) from rfl, Measure.map_apply hChart .univ, preimage_univ,
      Measure.restrict_apply_univ]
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
  have hNorm (E : Set ℝ) :
      (ENNReal.ofReal c • model).real E / (ENNReal.ofReal c • model).real univ =
        model.real E / model.real univ := by
    simp only [Measure.real, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hc.le, mul_div_mul_left _ _ hc.ne']
  have hLReal : 0 < lower.real univ := by rw [mass_lower]; exact mul_pos hc hPosReal
  have hActualReal : 0 < actual.real univ :=
    hLReal.trans_le (ENNReal.toReal_mono (measure_ne_top _ _) (hLower univ))
  have hModelReal : 0 < model.real univ := by
    have h := hLReal.trans_le (ENNReal.toReal_mono (measure_ne_top _ _) (hLowerModel univ))
    simp only [Measure.real, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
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


open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactSublevelVolume
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap WeightedCappedLimit JointDirectionReduction QuarticDepthInfima
open MovingCapWeakGap.ContactProfile MovingCapWeakGap.ContactCurve
open MovingCapWeakGap.ContactJointDirection
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition

open private capSublevel_angle_sets contactHessian contactInfimum contactSamples angleDirection from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactSublevelVolume

private theorem actual_slack_distribution_at_fixed_tolerance {rho : ℝ}
    (hRoot : anchorRadialNumerator rho = 0) (δ : ℝ) (hδ : 0 < δ) (hδOne : δ < 1) :
    let A := 5*anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let a := A*D/(A+D)
    let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
    let _G := jointSeparation rho (0,k,k)
    ∃ R > 0, ∃ β > 0, ∀ᶠ p in 𝓝 ((0,k) : ℝ × ℝ), 0 < p.1 →
      ∃ y ∈ cappedUnitDirections, contactHessian rho p y = contactInfimum rho p ∧
        let x := scaledDepth p.1 y.1
        let multiplier := (movingGradient rho (p,x)).2
        let slack := x.2-x.1
        0 ≤ multiplier ∧ 0 ≤ slack ∧ multiplier*slack = 0 ∧
        ∀ ε ∈ Ioo 0 β,
          let width := Real.sqrt (ε/a)
          let samples := contactSamples (contactHessian rho p) y.2 (contactInfimum rho p + ε*p.1^2)
          let actual := (physicalVolume.restrict samples).map (normalSample p.1 slack width)
          let reference := ((volume : Measure ℝ).restrict (Ioi (-slack/width))).withDensity
            (fun v => ENNReal.ofReal (1-v^2-(multiplier*width/ε)*v))
          0 < actual.real univ ∧ 0 < reference.real univ ∧
          ∀ E : Set ℝ, MeasurableSet E →
            |actual.real E / actual.real univ - reference.real E / reference.real univ| ≤
              1 - Real.sqrt (1-(p.1*(R/2))^2)*((1-δ)/(1+δ))^3 := by
  intro A D a k G
  obtain ⟨hρ,hBaseA,_,hD,hk,_⟩ := moving_stationary_branch hRoot (k := k) rfl
  have hA : 0 < A := by dsimp [A]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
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
  let width := Real.sqrt (ε/a)
  have hWidth : 0 < width := Real.sqrt_pos.mpr (div_pos hε.1 ha)
  have hScale : a*width^2 = ε := by
    dsimp [width]
    rw [Real.sq_sqrt (div_nonneg hε.1.le ha.le)]
    field_simp [ha.ne']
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
  have hSEven (r : ℝ) (z : ℝ × ℝ) (b : ℝ) : (z,-b) ∈ S r ↔ (z,b) ∈ S r := by
    simp [S,centeredSublevel]
  obtain ⟨hLT,hTU,hSupport⟩ := hAt ε hε
  have hRestore : (fun u : (ℝ × ℝ) × ℝ => (depths (p.1,u.1),u.2)) = restore p.1 := by
    funext u
    unfold restore depths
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
  have hMF := (measure_mono (hSmono hmu)).trans_lt hUF
  have hCompare := compare_normal_observations p.1 (p.1*(R/2)) slack width
    ht (by positivity) hpAngle (S lower) (S ε) (S upper) _
    (hSMeas _) (hSMeas _) hSupp (hSEven _) (hSEven _) (hSmono hlm) (hSmono hmu)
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
  have hDensity := slack_map_density hA hD hG hComp hWidth hε.1 hScale hMF
  let C := ENNReal.ofReal (width*ε/(Real.sqrt (A+D)*Real.sqrt G)) * NNReal.pi
  have hCoeff : 0 < width*ε/(Real.sqrt (A+D)*Real.sqrt G) :=
    div_pos (mul_pos hWidth hε.1)
      (mul_pos (Real.sqrt_pos.mpr (add_pos hA hD)) (Real.sqrt_pos.mpr hG))
  have hC : 0 < C.toReal := by
    dsimp only [C]
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCoeff.le, ENNReal.coe_toReal]
    exact mul_pos hCoeff (by exact_mod_cast NNReal.pi_pos)
  dsimp only at hCompare hDensity ⊢
  change ((volume : Measure ((ℝ × ℝ) × ℝ)).restrict (S ε)).map (normalChart slack width) = _ at hDensity
  rw [hDensity] at hCompare
  let reference := ((volume : Measure ℝ).restrict (Ioi (-slack/width))).withDensity
    (fun v => ENNReal.ofReal (1-v^2-(multiplier*width/ε)*v))
  obtain ⟨hActualPos, hScaledPos, hEvents⟩ := hCompare
  change 0 < (C • reference).real univ at hScaledPos
  simp only [Measure.real, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul] at hScaledPos
  have hRefPos : 0 < reference.real univ := pos_of_mul_pos_right hScaledPos hC.le
  refine ⟨hActualPos,hRefPos,?_⟩
  intro E hE
  have h := hEvents E hE
  have hCancel : (C • reference).real E / (C • reference).real univ =
      reference.real E / reference.real univ := by
    simp only [Measure.real, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul]
    exact mul_div_mul_left _ _ hC.ne'
  have hBound := h.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left hVolumeRatio (by positivity)) 1)
  change |_ - (C • reference).real E / (C • reference).real univ| ≤ _ at hBound
  rw [hCancel] at hBound
  exact hBound


set_option maxHeartbeats 800000 in
/-- The near-minimum slack law is uniformly close to the normalized model on every Borel event. -/
theorem moving_cap_slack_distribution :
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
          let reference := ((volume : Measure ℝ).restrict (Ioi (-slack/width))).withDensity
            (fun v => ENNReal.ofReal (1-v^2-(multiplier*width/ε)*v))
          0 < actual.real univ ∧ 0 < reference.real univ ∧
          ∀ E : Set ℝ, MeasurableSet E →
            |actual.real E / actual.real univ - reference.real E / reference.real univ| ≤ η := by
  intro readH rho hRoot η hη A D a k H Q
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
  obtain ⟨R,hR,β,hβ,hTV⟩ := actual_slack_distribution_at_fixed_tolerance hRoot δ hδ hδOne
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
  obtain ⟨hActualPos,hRefPos,hEvents⟩ := hAt ε hε
  refine ⟨hActualPos,hRefPos,?_⟩
  intro E hE
  exact (hEvents E hE).trans hError.le

end

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactSlackDistribution
