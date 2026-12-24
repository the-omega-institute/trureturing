/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ActiveContactJointDistribution
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ActiveContactJointDistribution
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Full joint conditional sampling and the exact reference error below cap contact. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.SignedJointDistribution

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactMultiplier

/-! The conditional sampling law in active contact coordinates. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ActiveContactJointDistribution

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal
open ContactSublevelVolume ContactSlackDistribution

private def activeJointRegion (α : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 + α * p.1^2 + p.2.1^2 + p.2.2^2 < 1}

private theorem activeJointRegion_measurable (α : ℝ) :
    MeasurableSet (activeJointRegion α) := by
  apply MeasurableSet.inter
  · exact measurableSet_le measurable_const measurable_fst
  · exact measurableSet_lt (f := fun p : ℝ × ℝ × ℝ =>
      p.1 + α * p.1^2 + p.2.1^2 + p.2.2^2) (g := fun _ => 1)
      (by fun_prop) measurable_const

private theorem activeJointRegion_mono {α : ℝ} (hα : 0 ≤ α) :
    activeJointRegion α ⊆ activeJointRegion 0 := by
  rintro ⟨z, x, y⟩ ⟨hz, hxyz⟩
  exact ⟨hz, by dsimp at *; nlinarith [mul_nonneg hα (sq_nonneg z)]⟩

private theorem activeJointRegion_volume_at_root {α s : ℝ}
    (hα : 0 ≤ α) (hs : 0 < s) (hroot : s + α*s^2 = 1) :
    volume (activeJointRegion α) = ENNReal.ofReal (s*(4-s)/6) * NNReal.pi := by
  have hshape (z : ℝ) :
      1 - z - α*z^2 = (s-z) * (1 + α*(s+z)) := by
    linear_combination -hroot
  have hPos (z : ℝ) (hz : 0 ≤ z) : 0 < 1 + α*(s+z) := by
    have h := mul_nonneg hα (add_nonneg hs.le hz)
    linarith
  calc
    volume (activeJointRegion α) =
        ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (1-z-α*z^2) * NNReal.pi := by
      simpa [activeJointRegion, sub_eq_add_neg] using
        (model_slice_volume α 1 1 1 0 1 zero_lt_one zero_lt_one)
    _ = (∫⁻ z in Ioc (0 : ℝ) s, ENNReal.ofReal (1-z-α*z^2)) * NNReal.pi := by
      rw [lintegral_mul_const _ (by fun_prop)]
      congr 1
      have hInter : Ioc (0 : ℝ) s ∩ Ioi 0 = Ioc 0 s :=
        inter_eq_left.mpr fun _ hz => hz.1
      rw [← hInter, ← setLIntegral_indicator measurableSet_Ioc]
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro z hz
      by_cases hzs : z ≤ s
      · rw [indicator_of_mem (show z ∈ Ioc (0 : ℝ) s from ⟨hz, hzs⟩)]
      · rw [indicator_of_notMem (show z ∉ Ioc (0 : ℝ) s from fun h => hzs h.2)]
        exact ENNReal.ofReal_eq_zero.mpr (by
          rw [hshape]
          exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge hzs))
            (hPos z hz.le).le)
    _ = _ := by
      congr 1
      have hc : Continuous (fun z : ℝ => 1-z-α*z^2) := by fun_prop
      have hInt := hc.intervalIntegrable (μ := volume) 0 s
      have hNonneg : 0 ≤ᵐ[volume.restrict (Ioc 0 s)] fun z : ℝ => 1-z-α*z^2 := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
        rw [hshape]
        exact mul_nonneg (sub_nonneg.mpr hz.2) (hPos z hz.1.le).le
      rw [← ofReal_integral_eq_lintegral_ofReal
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs.le).1 hInt) hNonneg,
        ← intervalIntegral.integral_of_le hs.le]
      congr 1
      have hOne : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 s :=
        continuous_const.intervalIntegrable _ _
      have hId : IntervalIntegrable (fun z : ℝ => z) volume 0 s :=
        continuous_id.intervalIntegrable _ _
      have hSq : IntervalIntegrable (fun z : ℝ => α*z^2) volume 0 s :=
        (by fun_prop : Continuous fun z : ℝ => α*z^2).intervalIntegrable _ _
      rw [intervalIntegral.integral_sub (hOne.sub hId) hSq,
        intervalIntegral.integral_sub hOne hId, intervalIntegral.integral_const, integral_id,
        intervalIntegral.integral_const_mul, integral_pow]
      norm_num
      linear_combination -(s/3) * hroot

private def activeJointCutoff (α : ℝ) : ℝ :=
  2 / (1 + Real.sqrt (1 + 4*α))

private theorem activeJointCutoff_spec {α : ℝ} (hα : 0 ≤ α) :
    0 < activeJointCutoff α ∧ activeJointCutoff α + α*(activeJointCutoff α)^2 = 1 := by
  let u := Real.sqrt (1+4*α)
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u^2 = 1+4*α := Real.sq_sqrt (by linarith)
  have hden : 0 < 1+u := by positivity
  change 0 < 2/(1+u) ∧ 2/(1+u)+α*(2/(1+u))^2 = 1
  refine ⟨div_pos (by norm_num) hden, ?_⟩
  field_simp [hden.ne']
  nlinarith only [hu2]

private def activeJointMeasure (α : ℝ) : Measure (ℝ × ℝ × ℝ) :=
  volume.restrict (activeJointRegion α)

private theorem activeJointMeasure_finite {α s : ℝ}
    (hα : 0 ≤ α) (hs : 0 < s) (hroot : s+α*s^2 = 1) :
    IsFiniteMeasure (activeJointMeasure α) :=
  ⟨by
    rw [activeJointMeasure, Measure.restrict_apply_univ, activeJointRegion_volume_at_root hα hs hroot]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.coe_lt_top⟩

private theorem activeJointMeasure_real {α s : ℝ}
    (hα : 0 ≤ α) (hs : 0 < s) (hroot : s+α*s^2 = 1) :
    (activeJointMeasure α).real univ = (s*(4-s)/6) * Real.pi := by
  have hsOne : s ≤ 1 := by nlinarith [mul_nonneg hα (sq_nonneg s)]
  have hMass : 0 ≤ s*(4-s)/6 := by
    have h : 0 ≤ 4-s := by linarith
    positivity
  rw [Measure.real, activeJointMeasure, Measure.restrict_apply_univ,
    activeJointRegion_volume_at_root hα hs hroot, ENNReal.toReal_mul, ENNReal.toReal_ofReal hMass]
  rfl

private theorem activeJointMeasure_exact {α : ℝ} (hα : 0 ≤ α) :
    let s := activeJointCutoff α
    let rate := α*s^2*(3-s)/3
    let discrepancy (E : Set (ℝ × ℝ × ℝ)) :=
      |(activeJointMeasure α).real E / (activeJointMeasure α).real univ -
        (activeJointMeasure 0).real E / (activeJointMeasure 0).real univ|
    0 < (activeJointMeasure α).real univ ∧ 0 < (activeJointMeasure 0).real univ ∧
    (∀ E, MeasurableSet E → discrepancy E ≤ rate) ∧
    discrepancy (activeJointRegion 0 \ activeJointRegion α) = rate ∧ rate ≤ 2*α/3 := by
  intro s rate discrepancy
  obtain ⟨hs, hroot⟩ : 0 < s ∧ s+α*s^2 = 1 := activeJointCutoff_spec hα
  have hsOne : s ≤ 1 := by nlinarith [mul_nonneg hα (sq_nonneg s)]
  have hsFour : 0 < 4-s := by linarith
  let : IsFiniteMeasure (activeJointMeasure α) := activeJointMeasure_finite hα hs hroot
  let : IsFiniteMeasure (activeJointMeasure 0) :=
    activeJointMeasure_finite le_rfl (show (0:ℝ) < 1 by norm_num) (by norm_num)
  have hMass := activeJointMeasure_real hα hs hroot
  have hBase : (activeJointMeasure 0).real univ = Real.pi/2 := by
    rw [activeJointMeasure_real le_rfl (show (0:ℝ) < 1 by norm_num) (by norm_num)]
    ring
  have hPos : 0 < (activeJointMeasure α).real univ := by
    rw [hMass]
    positivity
  have hBasePos : 0 < (activeJointMeasure 0).real univ := by rw [hBase]; positivity
  have hRate : 1 - (activeJointMeasure α).real univ / (activeJointMeasure 0).real univ = rate := by
    rw [hMass, hBase]
    have hCancel : s*(4-s)/6*Real.pi/(Real.pi/2) = s*(4-s)/3 := by
      field_simp [Real.pi_pos.ne']
      norm_num
    rw [hCancel]
    change 1 - s*(4-s)/3 = α*s^2*(3-s)/3
    linear_combination ((s-3)/3) * hroot
  have hInclude := activeJointRegion_mono hα
  have hOrder : activeJointMeasure α ≤ activeJointMeasure 0 := Measure.restrict_mono hInclude le_rfl
  refine ⟨hPos, hBasePos, fun E hE => ?_, ?_, ?_⟩
  · rw [← hRate]
    exact normalized_event_distance_of_measure_brackets _ _ _ _
      le_rfl hOrder hOrder le_rfl hPos E hE
  · let shell := activeJointRegion 0 \ activeJointRegion α
    have hShell : MeasurableSet shell :=
      (activeJointRegion_measurable 0).diff (activeJointRegion_measurable α)
    have hZero : (activeJointMeasure α).real shell = 0 := by
      rw [Measure.real, activeJointMeasure, Measure.restrict_apply hShell,
        show shell ∩ activeJointRegion α = ∅ from by
          ext p
          simp only [shell, mem_inter_iff, Set.mem_sdiff, mem_empty_iff_false]
          tauto, measure_empty, ENNReal.toReal_zero]
    have hFull : (activeJointMeasure 0).real (activeJointRegion α) =
        (activeJointMeasure α).real univ := by
      simp only [activeJointMeasure, Measure.restrict_apply_univ, Measure.real,
        Measure.restrict_apply (activeJointRegion_measurable α), inter_eq_left.mpr hInclude]
    have hCompl : (activeJointMeasure 0).real shell =
        (activeJointMeasure 0).real univ - (activeJointMeasure α).real univ := by
      rw [← hFull, ← measureReal_compl (activeJointRegion_measurable α)]
      simp only [Measure.real, activeJointMeasure, Measure.restrict_apply hShell,
        Measure.restrict_apply (activeJointRegion_measurable α).compl]
      congr 2
      ext p
      simp only [shell, mem_inter_iff, Set.mem_sdiff, mem_compl_iff]
      tauto
    change |(activeJointMeasure α).real shell / _ - (activeJointMeasure 0).real shell / _| = rate
    rw [hZero, zero_div, zero_sub, abs_neg, abs_of_nonneg (by positivity), hCompl, sub_div,
      div_self hBasePos.ne', hRate]
  · have hFactor : 0 ≤ (1-s)*(2+2*s-s^2) := by
      apply mul_nonneg (sub_nonneg.mpr hsOne)
      have hSquare : s^2 ≤ s := by nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hsOne)]
      linarith
    have hPoly : s^2*(3-s) ≤ 2 := by nlinarith only [hFactor]
    exact div_le_div_of_nonneg_right (by
      calc
        α*s^2*(3-s) = α*(s^2*(3-s)) := by ring
        _ ≤ α*2 := mul_le_mul_of_nonneg_left hPoly hα
        _ = 2*α := by ring) (by norm_num)

private def activeChart (A D u v w : ℝ) (x : ℝ × ℝ) (p : (ℝ × ℝ) × ℝ) :
    ℝ × ℝ × ℝ :=
  (u*(p.1.2-p.1.1), v*((A*(p.1.1-x.1)+D*(p.1.2-x.2))/(A+D)), w*p.2)

private theorem activeChart_bijective {A D u v w : ℝ} (hAD : 0 < A+D)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (x : ℝ × ℝ) (hx : x.1 = x.2) :
    Function.Bijective (activeChart A D u v w x) := by
  let inverse (p : ℝ × ℝ × ℝ) : (ℝ × ℝ) × ℝ :=
    let z := p.1/u
    let m := p.2.1/v
    ((x.1+m-D/(A+D)*z, x.2+m+A/(A+D)*z),p.2.2/w)
  have hLeft : Function.LeftInverse inverse (activeChart A D u v w x) := by
    intro p
    unfold inverse activeChart
    dsimp only
    apply Prod.ext
    · apply Prod.ext <;> dsimp only <;> rw [← hx] <;>
        field_simp [hu.ne', hv.ne', hAD.ne'] <;> ring
    · dsimp only
      exact mul_div_cancel_left₀ _ hw.ne'
  have hRight : Function.RightInverse inverse (activeChart A D u v w x) := by
    intro p
    unfold inverse activeChart
    dsimp only
    apply Prod.ext
    · dsimp only
      rw [← hx]
      field_simp [hu.ne', hAD.ne']
      ring
    · apply Prod.ext
      · dsimp only
        field_simp [hu.ne', hv.ne', hAD.ne']
        ring
      · dsimp only
        exact mul_div_cancel₀ _ hw.ne'
  exact ⟨hLeft.injective,hRight.surjective⟩

private theorem activeChart_volume {A D u v w : ℝ} (hAD : 0 < A+D)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (x : ℝ × ℝ) (hx : x.1 = x.2) :
    (volume : Measure ((ℝ × ℝ) × ℝ)).map (activeChart A D u v w x) =
      ENNReal.ofReal (u⁻¹*(v⁻¹*w⁻¹)) • (volume : Measure (ℝ × ℝ × ℝ)) := by
  let depth (z : ℝ × ℝ) :=
    ((z.2-x.2)-(z.1-x.1), (A*(z.1-x.1)+D*(z.2-x.2))/(A+D))
  let center (p : (ℝ × ℝ) × ℝ) := ((depth p.1).1,(depth p.1).2,p.2)
  let stretch (p : ℝ × ℝ × ℝ) := (u*p.1,v*p.2.1,w*p.2.2)
  have hCenter : MeasurePreserving center := by
    exact (volume_preserving_prodAssoc (α₁ := ℝ) (β₁ := ℝ) (γ₁ := ℝ)).comp
      ((centered_coordinates_preserving A D hAD x).prod (MeasurePreserving.id volume))
  have hStretch : Measurable stretch := by unfold stretch; fun_prop
  have hComp : activeChart A D u v w x = stretch ∘ center := by
    funext p
    simp only [activeChart, stretch, center, depth, Function.comp_apply, hx]
    ring_nf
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

private theorem activeChart_preimage {A D G μ ε : ℝ}
    (hA : 0 < A) (hD : 0 < D) (hG : 0 < G) (hμ : 0 < μ) (hε : 0 < ε)
    (x : ℝ × ℝ) (hx : x.1 = x.2) :
    let C := A+D
    let a := A*D/C
    let α := a*ε/μ^2
    let chart := activeChart A D (μ/ε) (Real.sqrt (C/ε)) (Real.sqrt (G/ε)) x
    chart ⁻¹' activeJointRegion α = centeredSublevel A D G μ x ε := by
  intro C a α chart
  have hC : 0 < C := add_pos hA hD
  have hu : 0 < μ/ε := div_pos hμ hε
  have hC2 : (Real.sqrt (C/ε))^2 = C/ε := Real.sq_sqrt (by positivity)
  have hG2 : (Real.sqrt (G/ε))^2 = G/ε := Real.sq_sqrt (by positivity)
  ext p
  change (0 ≤ (μ/ε)*(p.1.2-p.1.1) ∧
      (μ/ε)*(p.1.2-p.1.1) + α*((μ/ε)*(p.1.2-p.1.1))^2 +
        (Real.sqrt (C/ε)*((A*(p.1.1-x.1)+D*(p.1.2-x.2))/C))^2 +
        (Real.sqrt (G/ε)*p.2)^2 < 1) ↔
    (p.1.1 ≤ p.1.2 ∧ μ*(p.1.2-p.1.1)+A*(p.1.1-x.1)^2+D*(p.1.2-x.2)^2+G*p.2^2 < ε)
  rw [mul_nonneg_iff_of_pos_left hu, sub_nonneg]
  refine and_congr_right fun _ => ?_
  rw [mul_pow (Real.sqrt (C/ε)), mul_pow (Real.sqrt (G/ε)), hC2, hG2]
  have hScore :
      (μ/ε)*(p.1.2-p.1.1) + α*((μ/ε)*(p.1.2-p.1.1))^2 +
        (C/ε)*((A*(p.1.1-x.1)+D*(p.1.2-x.2))/C)^2 + (G/ε)*p.2^2 =
      (μ*(p.1.2-p.1.1)+A*(p.1.1-x.1)^2+D*(p.1.2-x.2)^2+G*p.2^2)/ε := by
    dsimp [α, a, C]
    rw [← hx]
    field_simp [hε.ne', hμ.ne', show A+D ≠ 0 from hC.ne']
    ring
  rw [hScore, div_lt_iff₀ hε, one_mul]

private theorem activeJointMeasure_chart {A D G μ ε : ℝ}
    (hA : 0 < A) (hD : 0 < D) (hG : 0 < G) (hμ : 0 < μ) (hε : 0 < ε)
    (x : ℝ × ℝ) (hx : x.1 = x.2) :
    let C := A+D
    let a := A*D/C
    let α := a*ε/μ^2
    let chart := activeChart A D (μ/ε) (Real.sqrt (C/ε)) (Real.sqrt (G/ε)) x
    let reference := (volume : Measure ((ℝ × ℝ) × ℝ)).restrict
      (centeredSublevel A D G μ x ε)
    let scale := (μ/ε)⁻¹*((Real.sqrt (C/ε))⁻¹*(Real.sqrt (G/ε))⁻¹)
    Measurable chart ∧ Function.Bijective chart ∧
      reference.map chart = ENNReal.ofReal scale • activeJointMeasure α ∧
      ∀ E : Set (ℝ × ℝ × ℝ), MeasurableSet E →
        reference.real (chart ⁻¹' E) / reference.real univ =
          (activeJointMeasure α).real E / (activeJointMeasure α).real univ := by
  intro C a α chart reference scale
  have hC : 0 < C := add_pos hA hD
  have hu : 0 < μ/ε := div_pos hμ hε
  have hv : 0 < Real.sqrt (C/ε) := Real.sqrt_pos.2 (div_pos hC hε)
  have hw : 0 < Real.sqrt (G/ε) := Real.sqrt_pos.2 (div_pos hG hε)
  have hChart : Measurable chart := by unfold chart activeChart; fun_prop
  have hRegion := activeJointRegion_measurable α
  have hScale : 0 < scale := mul_pos (inv_pos.mpr hu) (mul_pos (inv_pos.mpr hv) (inv_pos.mpr hw))
  have hMap : reference.map chart = ENNReal.ofReal scale • activeJointMeasure α := by
    change ((volume : Measure ((ℝ × ℝ) × ℝ)).restrict
      (centeredSublevel A D G μ x ε)).map chart = _
    have hPre : chart ⁻¹' activeJointRegion α = centeredSublevel A D G μ x ε :=
      activeChart_preimage hA hD hG hμ hε x hx
    rw [← hPre, ← Measure.restrict_map hChart hRegion, activeChart_volume hC hu hv hw x hx,
      Measure.restrict_smul]
    rfl
  refine ⟨hChart,activeChart_bijective hC hu hv hw x hx,hMap,fun E hE => ?_⟩
  have hEvent : (reference.map chart).real E = reference.real (chart ⁻¹' E) := by
    simp only [Measure.real, Measure.map_apply hChart hE]
  have hTotal : (reference.map chart).real univ = reference.real univ := by
    simp only [Measure.real, Measure.map_apply hChart MeasurableSet.univ, preimage_univ]
  rw [← hEvent, ← hTotal, hMap, measureReal_ennreal_smul_apply,
    measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal hScale.le,
    mul_div_mul_left _ _ hScale.ne']

private theorem activeJointRate_first_order :
    Tendsto (fun α : ℝ =>
      (α*(activeJointCutoff α)^2*(3-activeJointCutoff α)/3)/α)
      (𝓝[>] 0) (𝓝 (2/3 : ℝ)) := by
  have hCont : ContinuousAt activeJointCutoff 0 := by
    unfold activeJointCutoff
    apply continuousAt_const.div (by fun_prop)
    norm_num
  have hCutoff : activeJointCutoff 0 = 1 := by norm_num [activeJointCutoff]
  have hCore : ContinuousAt (fun α : ℝ => (activeJointCutoff α)^2*(3-activeJointCutoff α)/3) 0 := by
    fun_prop
  have hVal : (activeJointCutoff 0)^2*(3-activeJointCutoff 0)/3 = 2/3 := by
    norm_num [hCutoff]
  rw [← hVal]
  refine (hCore.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with α hα
  have hα' : 0 < α := hα
  field_simp [hα'.ne']

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap WeightedCappedLimit JointDirectionReduction
open MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactProfile
open MovingCapWeakGap.ContactMultiplier MovingCapWeakGap.SignedJointDistribution
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition

/-- The exact probability discrepancy between the clipped and unclipped reference laws. -/
theorem active_joint_reference_distance :
    let s (α : ℝ) := 2/(1+Real.sqrt (1+4*α))
    let error (α : ℝ) := α*(s α)^2*(3-s α)/3
    let region (α : ℝ) : Set (ℝ × ℝ × ℝ) :=
      {p | 0 ≤ p.1 ∧ p.1 + α*p.1^2 + p.2.1^2 + p.2.2^2 < 1}
    let ν (α : ℝ) := (volume : Measure (ℝ × ℝ × ℝ)).restrict (region α)
    let mass (p : ℝ × Set (ℝ × ℝ × ℝ)) := (ν p.1).real p.2
    let discrepancy (α : ℝ) (E : Set (ℝ × ℝ × ℝ)) :=
      |mass (α,E) / mass (α,univ) - mass (0,E) / mass (0,univ)|
    (∀ α ≥ 0, 0 < mass (α,univ) ∧ 0 < mass (0,univ) ∧
      (∀ E, MeasurableSet E → discrepancy α E ≤ error α) ∧
      discrepancy α (region 0 \ region α) = error α ∧ error α ≤ 2*α/3 ∧
      s α + α*(s α)^2 = 1 ∧ mass (α,univ) = (s α)*(4-s α)/6*Real.pi ∧
      MeasurableSet (region 0 \ region α)) ∧
    Tendsto (fun α => error α/α) (𝓝[>] 0) (𝓝 (2/3 : ℝ)) := by
  refine ⟨?_,activeJointRate_first_order⟩
  intro α hα
  obtain ⟨hPos,hFixed,hEvents,hShell,hBound⟩ := activeJointMeasure_exact hα
  obtain ⟨hCut,hRoot⟩ := activeJointCutoff_spec hα
  exact ⟨hPos,hFixed,hEvents,hShell,hBound,hRoot,activeJointMeasure_real hα hCut hRoot,
    (activeJointRegion_measurable 0).diff (activeJointRegion_measurable α)⟩

/-- The physical joint law below contact in normalized slack and two transverse coordinates. -/
theorem moving_cap_active_joint_distribution :
    let readH (input : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ)) :=
      let (c,w,x,d) := input
      lineHessian (normalizeCost 1 0 w c) x d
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
      ∀ η > 0, ∃ β > 0, ∀ᶠ p in 𝓝 ((0,k) : ℝ × ℝ), 0 < p.1 →
      let d := W p.1 - p.2
      0 < d →
      ∃ y ∈ cappedUnitDirections, H p y = Q p ∧
        let x := scaledDepth p.1 y.1
        let μ := (movingGradient rho (p,x)).2
        a*d ≤ μ ∧ x.1 = x.2 ∧
        ∀ ε ∈ Ioo 0 β,
          let lambda := μ/Real.sqrt (a*ε)
          let α := a*ε/μ^2
          let s := 2/(1+Real.sqrt (1+4*α))
          let error := α*s^2*(3-s)/3
          let samples := contactSamples (H p) y.2 (Q p+ε*p.1^2)
          let angles := Ioc (-(Real.pi/2)) (3*Real.pi/2)
          let sampleMeasure := (volume : Measure (ℝ × ℝ)).prod
            ((volume : Measure ℝ).restrict angles)
          let actual := (sampleMeasure.restrict samples).map
            (fun u =>
              let b := angleDirection y.2 u.2
              let (r,q) := scaledDepth p.1 u.1
              (μ*(q-r)/ε, Real.sqrt (C/ε)*(r-x.1+(D/C)*(q-r)),
                Real.sqrt (G/ε)*((y.2.1*b.2-y.2.2*b.1)/p.1)))
          let chart (z : (ℝ × ℝ) × ℝ) :=
            ((μ/ε)*(z.1.2-z.1.1),
              Real.sqrt (C/ε)*((A*(z.1.1-x.1)+D*(z.1.2-x.2))/C), Real.sqrt (G/ε)*z.2)
          let moving := (volume : Measure ((ℝ × ℝ) × ℝ)).restrict
            (centeredSublevel A D G μ x ε)
          let region (c : ℝ) : Set (ℝ × ℝ × ℝ) :=
            {z | 0 ≤ z.1 ∧ z.1 + c*z.1^2 + z.2.1^2 + z.2.2^2 < 1}
          let ref (c : ℝ) := (volume : Measure (ℝ × ℝ × ℝ)).restrict (region c)
          let jac := (μ/ε)*Real.sqrt (C/ε)*Real.sqrt (G/ε)
          Function.Bijective chart ∧ moving.map chart = ENNReal.ofReal jac⁻¹ • ref α ∧
          0 < actual.real univ ∧ 0 < (ref 0).real univ ∧ 0 < (ref α).real univ ∧
          α = lambda⁻¹ ^ 2 ∧ (1 ≤ lambda ↔ ε ≤ μ^2/a) ∧ (ε ≤ a*d^2 → 1 ≤ lambda) ∧
          let physical (E : Set (ℝ × ℝ × ℝ)) := actual.real E / actual.real univ
          let reference (c : ℝ) (E : Set (ℝ × ℝ × ℝ)) := (ref c).real E / (ref c).real univ
          let shell := region 0 \ region α
          (∀ E, MeasurableSet E →
            let diff := |physical E - reference 0 E|
            |physical E - reference α E| ≤ η ∧ diff ≤ η+error ∧
              diff ≤ η+2*α/3 ∧ diff ≤ η+2*(ε/(a*d^2))/3) ∧
          0 ≤ physical shell ∧ physical shell ≤ min 1 η ∧
          reference α shell = 0 ∧ reference 0 shell = error ∧
          error-min 1 η ≤ reference 0 shell-physical shell ∧
          reference 0 shell-physical shell ≤ error ∧
          max 0 (error-η) ≤ |physical shell-reference 0 shell| ∧
          |physical shell-reference 0 shell| ≤ max error (min 1 η-error) := by
  intro _ rho hRoot A D C a k G H Q
  obtain ⟨hρ,hBaseA,_,hD,hk,_⟩ := moving_stationary_branch hRoot (k := k) rfl
  have hA : 0 < A := by dsimp [A]; positivity
  have hC : 0 < C := add_pos hA hD
  have ha : 0 < a := by dsimp [a]; positivity
  have hG : 0 < G := by
    obtain ⟨_,_,hg,_⟩ := moving_joint_profile_extension (w := k) (q := k) hρ hk.ne'
    simpa [G, movingCap] using hg
  obtain ⟨W, _, _, hW, hWDiff, hContact, hMultiplier⟩ := moving_cap_contact_multiplier hRoot
  refine ⟨W, hW, hWDiff, hContact, ?_⟩
  intro η hη
  obtain ⟨β,hβ,hLaw⟩ := moving_cap_signed_joint_distribution hRoot η hη
  refine ⟨β,hβ,?_⟩
  filter_upwards [hLaw, hMultiplier a ha] with p hp hM
  intro ht d hd
  obtain ⟨y,hy,hMin,_,_,hComp,hAt⟩ := hp ht
  let x := scaledDepth p.1 y.1
  let μ := (movingGradient rho (p,x)).2
  have hClose : |μ - 2*a*d| ≤ a*d := by
    have hEq : 2*A*D/(A+D) = 2*a := by dsimp [a, C]; ring
    have hPos : max 0 (W p.1-p.2) = d := max_eq_right hd.le
    have hBound := (hM ht y hy hMin).2.2.2.1
    change |μ - (2*A*D/(A+D))*max 0 (W p.1-p.2)| ≤ a*max 0 (W p.1-p.2) at hBound
    simpa only [hEq,hPos] using hBound
  have hMu : a*d ≤ μ := by
    have hNeg := (abs_le.mp hClose).1
    linarith
  have hμ : 0 < μ := (mul_pos ha hd).trans_le hMu
  have hx : x.1 = x.2 :=
    (sub_eq_zero.mp (Or.resolve_left (mul_eq_zero.mp hComp) hμ.ne')).symm
  refine ⟨y,hy,hMin,hMu,hx,?_⟩
  intro ε hε lambda α s error samples angles sampleMeasure actual chart moving region ref jac
  let raw (u : (ℝ × ℝ) × ℝ) :=
    let b := angleDirection y.2 u.2
    (scaledDepth p.1 u.1,(y.2.1*b.2-y.2.2*b.1)/p.1)
  let physical := (sampleMeasure.restrict samples).map raw
  have hRaw : Measurable raw := by unfold raw angleDirection scaledDepth; fun_prop
  have hPush : actual = physical.map chart := by
    have hChart : Measurable chart := by unfold chart; fun_prop
    rw [Measure.map_map hChart hRaw]
    dsimp only [actual]
    congr 1
    funext u
    let r := (scaledDepth p.1 u.1).1
    let q := (scaledDepth p.1 u.1).2
    have hCenter : r-x.1+(D/C)*(q-r) = (A*(r-x.1)+D*(q-x.2))/C := by
      dsimp [C]
      rw [← hx]
      field_simp [show A+D ≠ 0 from hC.ne']
      ring
    change (μ*(q-r)/ε, Real.sqrt (C/ε)*(r-x.1+(D/C)*(q-r)),
      Real.sqrt (G/ε)*(raw u).2) =
      ((μ/ε)*(q-r), Real.sqrt (C/ε)*((A*(r-x.1)+D*(q-x.2))/C),
        Real.sqrt (G/ε)*(raw u).2)
    rw [hCenter, div_mul_eq_mul_div]
  have hα : 0 ≤ α := div_nonneg (mul_nonneg ha.le hε.1.le) (sq_nonneg μ)
  have hRatio : α ≤ ε/(a*d^2) := by
    have hSquare : (a*d)^2 ≤ μ^2 := pow_le_pow_left₀ (by positivity) hMu 2
    calc
      _ ≤ a*ε/(a*d)^2 := div_le_div_of_nonneg_left (mul_nonneg ha.le hε.1.le)
        (sq_pos_of_pos (mul_pos ha hd)) hSquare
      _ = _ := by field_simp [ha.ne', hd.ne']
  obtain ⟨hMeas,hBij,hPushRef,hModel⟩ := activeJointMeasure_chart hA hD hG hμ hε.1 x hx
  have hChart : Measurable chart := hMeas
  have hJac : moving.map chart = ENNReal.ofReal jac⁻¹ • ref α := by
    have hj : jac⁻¹ = (μ/ε)⁻¹*((Real.sqrt (C/ε))⁻¹*(Real.sqrt (G/ε))⁻¹) := by
      dsimp only [jac]
      simp only [mul_inv_rev]
      ring
    rw [hj]
    exact hPushRef
  obtain ⟨hPhysical,_,hLawEvent⟩ := hAt ε hε
  obtain ⟨hClipped,hFixed,hRefEvent,hShellExact,hModelRate,_,_,hShellMeas⟩ :=
    active_joint_reference_distance.1 α hα
  change 0 < physical.real univ at hPhysical
  have hMass : actual.real univ = physical.real univ := by
    rw [hPush, Measure.real, Measure.map_apply hChart MeasurableSet.univ, preimage_univ]
    rfl
  have hSquareRoot : 0 < Real.sqrt (a*ε) := Real.sqrt_pos.2 (mul_pos ha hε.1)
  have hAlpha : α = lambda⁻¹ ^ 2 := by
    change a*ε/μ^2 = (μ/Real.sqrt (a*ε))⁻¹ ^ 2
    rw [inv_div, div_pow, Real.sq_sqrt (mul_nonneg ha.le hε.1.le)]
  have hLambda : 1 ≤ lambda ↔ ε ≤ μ^2/a := by
    change 1 ≤ μ/Real.sqrt (a*ε) ↔ ε ≤ μ^2/a
    rw [le_div_iff₀ hSquareRoot, one_mul, ← sq_le_sq₀ hSquareRoot.le hμ.le,
      Real.sq_sqrt (mul_nonneg ha.le hε.1.le), le_div_iff₀ ha, mul_comm a ε]
  refine ⟨hBij,hJac,by rw [hMass]; exact hPhysical,hFixed,hClipped,hAlpha,hLambda,fun hSmall => ?_,?_⟩
  · have hSq : (Real.sqrt (a*ε))^2 ≤ (a*d)^2 := by
      rw [Real.sq_sqrt (mul_nonneg ha.le hε.1.le)]
      calc
        _ ≤ a*(a*d^2) := mul_le_mul_of_nonneg_left hSmall ha.le
        _ = _ := by ring
    have hRootLe : Real.sqrt (a*ε) ≤ a*d :=
      (sq_le_sq₀ hSquareRoot.le (mul_pos ha hd).le).mp hSq
    change 1 ≤ μ/Real.sqrt (a*ε)
    exact (le_div_iff₀ hSquareRoot).2 (by simpa using hRootLe.trans hMu)
  intro observed reference shell
  have hTransfer (E : Set (ℝ × ℝ × ℝ)) (hE : MeasurableSet E) :
      |observed E - reference α E| ≤ η := by
    have hEvent : actual.real E = physical.real (chart ⁻¹' E) := by
      rw [hPush, Measure.real, Measure.map_apply hChart hE]
      rfl
    have hComparison := hLawEvent (chart ⁻¹' E) (hChart hE)
    change |physical.real (chart ⁻¹' E) / physical.real univ -
      moving.real (chart ⁻¹' E) / moving.real univ| ≤ η at hComparison
    have hMove : moving.real (chart ⁻¹' E) / moving.real univ =
        (activeJointMeasure α).real E / (activeJointMeasure α).real univ := hModel E hE
    rw [hMove] at hComparison
    change |actual.real E / actual.real univ -
      (activeJointMeasure α).real E / (activeJointMeasure α).real univ| ≤ η
    rw [hEvent,hMass]
    exact hComparison
  refine ⟨?_,?_⟩
  · intro E hE diff

    have hCompare := hTransfer E hE
    have hRef : |reference α E-reference 0 E| ≤ error := hRefEvent E hE
    have hStrong : diff ≤ η+error :=
      (abs_sub_le _ (reference α E) _).trans (add_le_add hCompare hRef)
    have hWeak : diff ≤ η+2*α/3 :=
      hStrong.trans (add_le_add le_rfl hModelRate)
    have hCost : 2*α/3 ≤ 2*(ε/(a*d^2))/3 :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hRatio (by norm_num)) (by norm_num)
    exact ⟨hCompare,hStrong,hWeak,hWeak.trans (add_le_add le_rfl hCost)⟩
  · have hShell : MeasurableSet shell := hShellMeas
    have hExact : |reference α shell - reference 0 shell| = error := hShellExact
    have hEmpty : shell ∩ region α = ∅ := by
      ext z
      simp only [shell, mem_inter_iff, Set.mem_sdiff, mem_empty_iff_false]
      tauto
    have hClippedZero : reference α shell = 0 := by
      change (ref α).real shell / (ref α).real univ = 0
      rw [show (ref α).real shell = 0 from by
        unfold ref
        rw [Measure.real, Measure.restrict_apply hShell, hEmpty, measure_empty, ENNReal.toReal_zero],
        zero_div]
    have hFixedNonneg : 0 ≤ reference 0 shell :=
      div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    have hFixedExact : reference 0 shell = error := by
      simpa only [hClippedZero, zero_sub, abs_neg, abs_of_nonneg hFixedNonneg] using hExact
    have hObservedNonneg : 0 ≤ observed shell :=
      div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    have hObservedη : observed shell ≤ η := by
      have h := hTransfer shell hShell
      rwa [hClippedZero, sub_zero, abs_of_nonneg hObservedNonneg] at h
    have hActualPos : 0 < actual.real univ := by rw [hMass]; exact hPhysical
    have hFinite : actual univ ≠ ∞ := by
      intro h
      rw [Measure.real,h,ENNReal.toReal_top] at hActualPos
      exact (lt_irrefl _ hActualPos)
    have hObservedOne : observed shell ≤ 1 :=
      (div_le_one hActualPos).2 (measureReal_mono (subset_univ shell) hFinite)
    have hObservedBound : observed shell ≤ min 1 η := le_min hObservedOne hObservedη
    refine ⟨hObservedNonneg,hObservedBound,hClippedZero,hFixedExact,?_,?_,?_,?_⟩
    · rw [hFixedExact]
      linarith only [hObservedBound]
    · rw [hFixedExact]
      linarith only [hObservedNonneg]
    · apply max_le (abs_nonneg _)
      rw [hFixedExact]
      exact (by linarith only [hObservedη] : error-η ≤ -(observed shell-error)).trans
        (neg_le_abs _)
    · rw [hFixedExact]
      apply abs_le.mpr
      constructor
      · have h := le_max_left error (min 1 η-error)
        linarith only [h,hObservedNonneg]
      · exact (sub_le_sub_right hObservedBound _).trans (le_max_right _ _)

end

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ActiveContactJointDistribution
