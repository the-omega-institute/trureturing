import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactSlackDistribution
import Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Source registration for the conditional Hessian slack law at moving-cap contact. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology MeasureTheory LeanInformationAudit
open scoped ENNReal
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap AllPathWeakGap WeightedCappedLimit
open JointDirectionReduction QuarticDepthInfima
open MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactProfile
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactSlackDistribution

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactSlackDistribution

open _root_.Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain
  (signature actual zeroReadout dependence)

open private angleDirection from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactSublevelVolume

private noncomputable def arena : Arena where
  signature := signature
  Law model :=
    let readH := model.readout () ()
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
        let μ := (movingGradient rho (p,x)).2
        let s := x.2-x.1
        let samples (ε : ℝ) : Set ((ℝ × ℝ) × ℝ) :=
          {u | u.1 ∈ depthTriangle 1 ∧ H p (u.1,angleDirection y.2 u.2) < Q p + ε*p.1^2}
        let angles := Ioc (-(Real.pi/2)) (3*Real.pi/2)
        let sampleMeasure := (volume : Measure (ℝ × ℝ)).prod
          ((volume : Measure ℝ).restrict angles)
        0 ≤ μ ∧ 0 ≤ s ∧ μ*s = 0 ∧ ∀ ε ∈ Ioo 0 β,
          let width := Real.sqrt (ε/a)
          let actual := (sampleMeasure.restrict (samples ε)).map
            (fun u => ((1-u.1.2)/p.1-s)/width)
          let reference := ((volume : Measure ℝ).restrict (Ioi (-s/width))).withDensity
            (fun v => ENNReal.ofReal (1-v^2-(μ*width/ε)*v))
          0 < actual.real univ ∧ 0 < reference.real univ ∧
          ∀ E : Set ℝ, MeasurableSet E →
            |actual.real E / actual.real univ - reference.real E / reference.real univ| ≤ η

private theorem normalized_slack_outside_zero (multiplier σ : ℝ) (hm : 0 ≤ multiplier)
    (hComp : multiplier*σ = 0) :
    (((volume : Measure ℝ).restrict (Ioi (-σ))).withDensity
      (fun v => ENNReal.ofReal (1-v^2-multiplier*v))) (Icc (-1) 1)ᶜ = 0 := by
  rw [withDensity_apply _ measurableSet_Icc.compl, Measure.restrict_restrict measurableSet_Icc.compl]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
    (measurableSet_Icc.compl.inter measurableSet_Ioi)] with v hv
  have hOut : v ∉ Icc (-1 : ℝ) 1 := hv.1
  have hLin : 0 ≤ multiplier*v := by
    rcases mul_eq_zero.mp hComp with h | h
    · simp [h]
    · exact mul_nonneg hm (by simpa [h] using (show -σ < v from hv.2).le)
  simp only [mem_Icc, not_and_or, not_le] at hOut
  have hSq : 1 ≤ v^2 := by
    rcases hOut with h | h
    · nlinarith only [mul_nonneg (show 0 ≤ -1-v by linarith) (show 0 ≤ 1-v by linarith)]
    · nlinarith only [mul_nonneg (show 0 ≤ v-1 by linarith) (show 0 ≤ v+1 by linarith)]
  exact ENNReal.ofReal_eq_zero.mpr (by linarith only [hSq,hLin])

private theorem rectangle_mass
    (l : ℝ) (angles : Set ℝ) (hAngles : angles = Ioc (-(Real.pi/2)) (3*Real.pi/2)) :
    let rect := Ioo (0 : ℝ) (1/8) ×ˢ Ioo l (l+1/8)
    let ν := (volume : Measure (ℝ × ℝ)).prod ((volume : Measure ℝ).restrict angles)
    ν (rect ×ˢ angles) = ENNReal.ofReal (Real.pi/32) := by
  intro rect ν
  subst angles
  dsimp only [rect,ν]
  rw [Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo,
    Real.volume_Ioo, Measure.restrict_apply measurableSet_Ioc, inter_self, Real.volume_Ioc,
    show l+1/8-l = (1/8 : ℝ) by ring, sub_zero,
    show 3*Real.pi/2 - -(Real.pi/2) = 2*Real.pi by ring,
    ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (1/8 : ℝ)),
    ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (1/8 : ℝ)*(1/8))]
  congr 1
  ring

private theorem zero_rejected : ¬ arena.Law zeroReadout := by
  intro law
  obtain ⟨rho, _, hRoot, _, _, _⟩ := fixed_cap_anchor_radial_threshold.2.1
  let A := 5*anchorScaleCoefficient rho 1
  let D := radialCoefficient rho rho 1
  let a := A*D/(A+D)
  let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
  obtain ⟨_,hBaseA,_,hD,_,_⟩ := moving_stationary_branch hRoot (k := k) rfl
  have ha : 0 < a := by dsimp [a,A,D]; positivity
  obtain ⟨β,hβ,hLoc⟩ := law hRoot (1/128) (by norm_num)
  have hp : Tendsto (fun t : ℝ => (t,k)) (𝓝[>] 0) (𝓝 (0,k)) :=
    (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
  have htPos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hAttain⟩ := (htPos.and (hp.eventually hLoc)).exists
  obtain ⟨y,hy,hyQ,hμ,hs,hComp,hVol⟩ := hAttain ht
  let x := scaledDepth t y.1
  let μ := (movingGradient rho ((t,k),x)).2
  let s := x.2-x.1
  let angles := Ioc (-(Real.pi/2)) (3*Real.pi/2)
  let ν := (volume : Measure (ℝ × ℝ)).prod ((volume : Measure ℝ).restrict angles)
  let ε := min (β/2) (a*(1/(8*t))^2)
  have hε : 0 < ε := lt_min (half_pos hβ) (mul_pos ha (sq_pos_of_pos (by positivity)))
  have hεβ : ε < β := (min_le_left _ _).trans_lt (half_lt_self hβ)
  let width := Real.sqrt (ε/a)
  have hw : 0 < width := Real.sqrt_pos.mpr (div_pos hε ha)
  have hWidth : width ≤ 1/(8*t) := by
    rw [show width = Real.sqrt (ε/a) from rfl,
      ← Real.sqrt_sq (show 0 ≤ 1/(8*t) by positivity)]
    apply Real.sqrt_le_sqrt
    exact (div_le_iff₀ ha).2 (by simpa [mul_comm] using (show ε ≤ _ from min_le_right _ _))
  have htW : t*width ≤ 1/8 := calc
    _ ≤ t*(1/(8*t)) := mul_le_mul_of_nonneg_left hWidth ht.le
    _ = _ := by field_simp [ht.ne']
  let obs (u : (ℝ × ℝ) × ℝ) := ((1-u.1.2)/t-s)/width
  have hObs : Measurable obs := by unfold obs; fun_prop
  have hSlack : s = (1-y.1.2)/t := by
    unfold s x scaledDepth
    field_simp [ht.ne'] <;> ring
  have hObsValue (u : (ℝ × ℝ) × ℝ) : obs u = (y.1.2-u.1.2)/(t*width) := by
    unfold obs
    rw [hSlack]
    field_simp [ht.ne',hw.ne'] <;> ring
  let E : Set ℝ := (Icc (-1) 1)ᶜ
  have hE : MeasurableSet E := measurableSet_Icc.compl
  let l : ℝ := if y.1.2 ≤ 1/2 then 3/4 else 1/8
  let rect := Ioo (0 : ℝ) (1/8) ×ˢ Ioo l (l+1/8)
  have hRect (u : ℝ × ℝ) (hu : u ∈ rect) : u ∈ depthTriangle 1 := by
    obtain ⟨h₁,h₂⟩ := hu
    dsimp only [l] at h₂
    split at h₂ <;> exact ⟨h₁.1, by linarith [h₁.2,h₂.1], by linarith [h₂.2]⟩
  have hFar (u : (ℝ × ℝ) × ℝ) (hu : u.1 ∈ rect) : obs u ∈ E := by
    have hSecond := hu.2
    dsimp only [l] at hSecond
    rw [hObsValue]
    change ¬ (y.1.2-u.1.2)/(t*width) ∈ Icc (-1) 1
    intro h
    have htw : 0 < t*width := mul_pos ht hw
    have hLow := (le_div_iff₀ htw).1 h.1
    have hHigh := (div_le_iff₀ htw).1 h.2
    split at hSecond
    · linarith only [hLow,hSecond.1,htW,‹y.1.2 ≤ 1/2›]
    · linarith only [hHigh,hSecond.2,htW,show 1/2 < y.1.2 from lt_of_not_ge ‹¬ y.1.2 ≤ 1/2›]
  have hQ : sInf ((fun _ : (ℝ × ℝ) × (ℝ × ℝ) => (0 : ℝ)) '' cappedUnitDirections) = 0 := hyQ.symm
  let samples : Set ((ℝ × ℝ) × ℝ) := {u | u.1 ∈ depthTriangle 1}
  let actual := (ν.restrict samples).map obs
  let reference := ((volume : Measure ℝ).restrict (Ioi (-s/width))).withDensity
    (fun v => ENNReal.ofReal (1-v^2-(μ*width/ε)*v))
  obtain ⟨_,_,hBound⟩ := hVol ε ⟨hε,hεβ⟩
  have hLaw : |actual.real E / actual.real univ -
      reference.real E / reference.real univ| ≤ 1/128 := by
    have h := hBound E hE
    let raw : Set ((ℝ × ℝ) × ℝ) := {u | u.1 ∈ depthTriangle 1 ∧
      0 < sInf ((fun _ : (ℝ × ℝ) × (ℝ × ℝ) => (0 : ℝ)) '' cappedUnitDirections) + ε*t^2}
    change |((ν.restrict raw).map obs).real E / ((ν.restrict raw).map obs).real univ -
      reference.real E / reference.real univ| ≤ 1/128 at h
    have hRaw : raw = samples := by ext u; simp [raw,samples,hQ,mul_pos hε (sq_pos_of_pos ht)]
    rw [hRaw] at h
    exact h
  have hReference : reference E = 0 := by
    unfold reference
    rw [show -s/width = -(s/width) by ring]
    apply normalized_slack_outside_zero
    · exact div_nonneg (mul_nonneg hμ hw.le) hε.le
    · change μ*s = 0 at hComp
      calc
        _ = μ*s/ε := by field_simp [hw.ne',hε.ne']
        _ = 0 := by rw [hComp,zero_div]
  have hMass' : actual univ = ν samples := by
    rw [show actual = (ν.restrict samples).map obs from rfl, Measure.map_apply hObs MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply_univ]
  have hActEvent : actual E = ν (obs ⁻¹' E ∩ samples) := by
    rw [show actual = (ν.restrict samples).map obs from rfl, Measure.map_apply hObs hE,
      Measure.restrict_apply (hObs hE)]
  have hSamples : samples ⊆ (Ioo (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1) ×ˢ univ := by
    rintro ⟨⟨u,v⟩,θ⟩ ⟨hu,huv,hv⟩
    exact ⟨⟨⟨hu,huv.trans_le hv⟩,⟨hu.trans huv,hv⟩⟩,mem_univ θ⟩
  have hBox : ν ((Ioo (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1) ×ˢ univ) =
      ENNReal.ofReal (2*Real.pi) := by
    simp only [ν, Measure.prod_prod, Measure.volume_eq_prod, Real.volume_Ioo, Real.volume_Ioc,
      Measure.restrict_apply_univ, sub_zero, ENNReal.ofReal_one, one_mul, angles]
    congr 1
    ring
  have hMassBound : actual univ ≤ ENNReal.ofReal (2*Real.pi) := by
    rw [hMass',← hBox]
    exact measure_mono hSamples
  have hLowerMass : ENNReal.ofReal (Real.pi/32) ≤ actual E := by
    rw [hActEvent, ← rectangle_mass l angles rfl]
    exact measure_mono (fun u hu => ⟨hFar u hu.1, hRect u.1 hu.1⟩)
  have hEvtFin : actual E ≠ ∞ := (((measure_mono (subset_univ E)).trans hMassBound).trans_lt
    ENNReal.ofReal_lt_top).ne
  have hActualPos : 0 < actual.real univ := by
    apply ENNReal.toReal_pos _ (hMassBound.trans_lt ENNReal.ofReal_lt_top).ne
    exact ((ENNReal.ofReal_pos.mpr (div_pos Real.pi_pos (by norm_num))).trans_le
      (hLowerMass.trans (measure_mono (subset_univ E)))).ne'
  have hLE : Real.pi/32 ≤ actual.real E := by
    have h := ENNReal.toReal_mono hEvtFin hLowerMass
    simpa [Measure.real, ENNReal.toReal_ofReal (show 0 ≤ Real.pi/32 by positivity)] using h
  have hUE : actual.real univ ≤ 2*Real.pi := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hMassBound
    simpa only [Measure.real, ENNReal.toReal_ofReal (show 0 ≤ 2*Real.pi by positivity)] using h
  have hReferenceReal : reference.real E = 0 := by simp [Measure.real,hReference]
  have hEventNonneg : 0 ≤ actual.real E := ENNReal.toReal_nonneg
  rw [hReferenceReal,zero_div,sub_zero,
    abs_of_nonneg (div_nonneg hEventNonneg hActualPos.le)] at hLaw
  have hSmall := (div_le_iff₀ hActualPos).1 hLaw
  linarith only [hLE,hUE,hSmall,Real.pi_pos]

noncomputable def movingContactSlackDistributionFamily :
    Registration arena (type_of% @moving_cap_slack_distribution) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@moving_cap_slack_distribution, zeroReadout, zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual zeroReadout zero_rejected
  dependence := dependence


set_option linter.style.longLine false in
noncomputable def movingContactSlackDistributionAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@moving_cap_slack_distribution) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactSlackDistribution.moving_cap_slack_distribution.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactSlackDistribution.movingContactSlackDistributionFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨movingContactSlackDistributionFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactSlackDistribution
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactSlackDistribution
