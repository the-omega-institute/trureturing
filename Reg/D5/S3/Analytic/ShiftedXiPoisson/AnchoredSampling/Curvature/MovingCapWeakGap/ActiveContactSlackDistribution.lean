import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ActiveContactSlackDistribution
import Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactSlackDistribution
import Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Source registration for the actual active-cap slack law. -/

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
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactSublevelVolume
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ActiveContactSlackDistribution

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ActiveContactSlackDistribution

open _root_.Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain
  (signature actual zeroReadout dependence)
open _root_.Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactSlackDistribution (rectangle_mass)

private noncomputable def activeArena : Arena where
  signature := signature
  Law model :=
    let readH := model.readout () ()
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
              (ε ≤ a*d^2 → error ≤ η + 2 * (ε / (a*d^2)) / 3))
private theorem active_zero_rejected : ¬ activeArena.Law zeroReadout := by
  intro law
  obtain ⟨rho, _, hRoot, _, _, _⟩ := fixed_cap_anchor_radial_threshold.2.1
  let A := 5*anchorScaleCoefficient rho 1
  let D := radialCoefficient rho rho 1
  let a := A*D/(A+D)
  let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
  obtain ⟨_,hBaseA,_,hD,_,_⟩ := moving_stationary_branch hRoot (k := k) rfl
  have ha : 0 < a := by dsimp [a,A,D]; positivity
  obtain ⟨W,hW,hWD,hLaw⟩ := law hRoot
  obtain ⟨β,hβ,hLoc⟩ := hLaw (1/256) (by norm_num)
  let p (t : ℝ) := (t,W t-t)
  have hIn : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hWLim : Tendsto W (𝓝[>] 0) (𝓝 (W 0)) :=
    hWD.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hDispl : Tendsto (fun t : ℝ => W t-t) (𝓝[>] 0) (𝓝 k) := by
    simpa [hW] using hWLim.sub hIn
  have hPLim : Tendsto p (𝓝[>] 0) (𝓝 (0,k)) := hIn.prodMk_nhds hDispl
  have htPos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hAttain⟩ := (htPos.and (hPLim.eventually hLoc)).exists
  let d := W (p t).1-(p t).2
  have hd : 0 < d := by simpa [d,p] using ht
  obtain ⟨y,hy,hyQ,hμ,hs,hBound⟩ := hAttain ht hd
  let x := scaledDepth t y.1
  let μ := (movingGradient rho (p t,x)).2
  have hMut : 0 < μ := (mul_pos ha hd).trans_le hμ
  let ε := min (β/2) (min (a*d^2/256) (μ/(4*t)))
  have hε : 0 < ε := lt_min (half_pos hβ)
    (lt_min (div_pos (mul_pos ha (sq_pos_of_pos hd)) (by norm_num)) (by positivity))
  have hεβ : ε < β := (min_le_left _ _).trans_lt (half_lt_self hβ)
  have hCut : ε ≤ a*d^2/256 := (min_le_right _ _).trans (min_le_left _ _)
  have hSide : ε ≤ μ/(4*t) := (min_le_right _ _).trans (min_le_right _ _)
  have hSmall : ε ≤ a*d^2 := hCut.trans (by nlinarith [mul_nonneg ha.le (sq_nonneg d)])
  let angles := Ioc (-(Real.pi/2)) (3*Real.pi/2)
  let ν := (volume : Measure (ℝ × ℝ)).prod ((volume : Measure ℝ).restrict angles)
  let obs (u : (ℝ × ℝ) × ℝ) := μ*((1-u.1.2)/t)/ε
  have hObs : Measurable obs := by unfold obs; fun_prop
  let E : Set ℝ := Ioi 1
  have hE : MeasurableSet E := measurableSet_Ioi
  let samples : Set ((ℝ × ℝ) × ℝ) := {u | u.1 ∈ depthTriangle 1}
  let raw : Set ((ℝ × ℝ) × ℝ) := {u | u.1 ∈ depthTriangle 1 ∧
      (0 : ℝ) < sInf ((fun _ : (ℝ × ℝ) × (ℝ × ℝ) => (0 : ℝ)) '' cappedUnitDirections) + ε*t^2}
  have hQ : sInf ((fun _ : (ℝ × ℝ) × (ℝ × ℝ) => (0 : ℝ)) '' cappedUnitDirections) = 0 :=
    hyQ.symm
  have hRaw : raw = samples := by ext u; simp [raw,samples,hQ,mul_pos hε (sq_pos_of_pos ht)]
  let reference := ((volume : Measure ℝ).restrict (Ioc 0 1)).withDensity
    (fun z => ENNReal.ofReal (1-z))
  let actual := (ν.restrict samples).map obs
  have hReference : reference.real E = 0 := by
    have hEmpty : E ∩ Ioc (0 : ℝ) 1 = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      exact fun z hz => not_lt_of_ge hz.2.2 hz.1
    rw [Measure.real, withDensity_apply _ hE, Measure.restrict_restrict hE, hEmpty]
    simp
  obtain ⟨hThreshold, hDistribution⟩ := hBound ε ⟨hε,hεβ⟩
  obtain ⟨hAct, hRef, hEvents⟩ := hDistribution (hThreshold hSmall)
  have hLawEvent : |actual.real E / actual.real univ - reference.real E / reference.real univ| ≤
      1/256 + 2 * (ε/(a*d^2))/3 := by
    have h := (hEvents E hE).2 hSmall
    change |((ν.restrict raw).map obs).real E / ((ν.restrict raw).map obs).real univ -
      reference.real E / reference.real univ| ≤ _ at h
    rwa [hRaw] at h
  have hEventSmall : 1/256 + 2 * (ε/(a*d^2))/3 < (1/64 : ℝ) := by
    have hCut' : ε/(a*d^2) ≤ 1/256 := (div_le_iff₀ (mul_pos ha (sq_pos_of_pos hd))).2 (by linarith)
    linarith
  let rect := Ioo (0 : ℝ) (1/8) ×ˢ Ioo (1/8 : ℝ) (1/8+1/8)
  have hRect (u : ℝ × ℝ) (hu : u ∈ rect) : u ∈ depthTriangle 1 :=
    ⟨hu.1.1, hu.1.2.trans hu.2.1, by linarith [hu.2.2]⟩
  have hFar (u : (ℝ × ℝ) × ℝ) (hu : u.1 ∈ rect) : obs u ∈ E := by
    change 1 < μ*((1-u.1.2)/t)/ε
    have hEq : μ/(4*t) = μ*((1/4)/t) := by ring
    rw [hEq] at hSide
    have hZ : (1/4 : ℝ) < 1-u.1.2 := by linarith [hu.2.2]
    exact (lt_div_iff₀ hε).2 (by
      rw [one_mul]
      exact hSide.trans_lt (mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hZ ht) hMut))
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
    rw [hActEvent, ← rectangle_mass (1/8) angles rfl]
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
  have hEventNonneg : 0 ≤ actual.real E := ENNReal.toReal_nonneg
  rw [hReference,zero_div,sub_zero,
    abs_of_nonneg (div_nonneg hEventNonneg hActualPos.le)] at hLawEvent
  have hIneq := (div_lt_iff₀ hActualPos).1 (hLawEvent.trans_lt hEventSmall)
  linarith only [hLE,hUE,hIneq]

noncomputable def movingActiveContactSlackDistributionFamily :
    Registration activeArena (type_of% @moving_cap_active_slack_distribution) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@moving_cap_active_slack_distribution, zeroReadout, active_zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity activeArena.Law
    actual zeroReadout active_zero_rejected
  dependence := dependence


set_option linter.style.longLine false in
noncomputable def movingActiveContactSlackDistributionAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@moving_cap_active_slack_distribution) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ActiveContactSlackDistribution.moving_cap_active_slack_distribution.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ActiveContactSlackDistribution.movingActiveContactSlackDistributionFamily
  realizationSource := none
  generated := false
  arena := .source ⟨activeArena⟩
  objectArena := .source ⟨activeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source activeArena ⟨movingActiveContactSlackDistributionFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ActiveContactSlackDistribution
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


end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ActiveContactSlackDistribution
