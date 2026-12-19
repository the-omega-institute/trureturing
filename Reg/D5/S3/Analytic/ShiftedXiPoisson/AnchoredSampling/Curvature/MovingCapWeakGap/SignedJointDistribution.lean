import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.SignedJointDistribution
import Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Source registration for the signed joint conditional law. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology MeasureTheory LeanInformationAudit
open scoped ENNReal
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap WeightedCappedLimit JointDirectionReduction QuarticDepthInfima
open MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactProfile MovingCapWeakGap.ContactJointDirection
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactSublevelVolume
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.SignedJointDistribution

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.SignedJointDistribution

open _root_.Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain
  (signature actual zeroReadout dependence)

private noncomputable def signedJointArena : Arena where
  signature := signature
  Law model :=
    let readH := model.readout () ()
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
            |actual.real E / actual.real univ - reference.real E / reference.real univ| ≤ η

private theorem signed_joint_zero_rejected : ¬ signedJointArena.Law zeroReadout := by
  intro law
  obtain ⟨rho, _, hRoot, _, _, _⟩ := fixed_cap_anchor_radial_threshold.2.1
  let A := 5*anchorScaleCoefficient rho 1
  let D := radialCoefficient rho rho 1
  let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
  let G := jointSeparation rho (0,k,k)
  obtain ⟨hρ,hBaseA,_,hD,hk,_⟩ := moving_stationary_branch hRoot (k := k) rfl
  have hA : 0 < A := by dsimp [A]; positivity
  have hG : 0 < G := by
    obtain ⟨_,_,hg,_⟩ := moving_joint_profile_extension (w := k) (q := k) hρ hk.ne'
    simpa [G, movingCap] using hg
  obtain ⟨β,hβ,hLoc⟩ := law hRoot (1/768) (by norm_num)
  let p (t : ℝ) : ℝ × ℝ := (t,k)
  have hT : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hLim : Tendsto p (𝓝[>] 0) (𝓝 (0,k)) :=
    hT.prodMk_nhds tendsto_const_nhds
  have htPos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hAt⟩ := (htPos.and (hLim.eventually hLoc)).exists
  obtain ⟨y,hy,hyQ,hμ,_,_,hBound⟩ := hAt ht
  let x := scaledDepth t y.1
  let μ := (movingGradient rho (p t,x)).2
  let ε := min (β/2) (G*(1/(2*t))^2)
  have hε : 0 < ε := lt_min (half_pos hβ) (mul_pos hG (by positivity))
  have hεβ : ε < β := (min_le_left _ _).trans_lt (half_lt_self hβ)
  have hSmall : ε ≤ G*(1/(2*t))^2 := min_le_right _ _
  let angles := Ioc (-(Real.pi/2)) (3*Real.pi/2)
  let ν := (volume : Measure (ℝ × ℝ)).prod ((volume : Measure ℝ).restrict angles)
  let obs (u : (ℝ × ℝ) × ℝ) := (scaledDepth t u.1, Real.sin u.2/t)
  have hObs : Measurable obs := by unfold obs scaledDepth; fun_prop
  let E : Set ((ℝ × ℝ) × ℝ) := {u | 1/(2*t) < u.2}
  have hE : MeasurableSet E := measurableSet_lt measurable_const measurable_snd
  let samples : Set ((ℝ × ℝ) × ℝ) := {u | u.1 ∈ depthTriangle 1}
  let raw : Set ((ℝ × ℝ) × ℝ) := {u | u.1 ∈ depthTriangle 1 ∧
      (0 : ℝ) < sInf ((fun _ : (ℝ × ℝ) × (ℝ × ℝ) => (0 : ℝ)) '' cappedUnitDirections) + ε*t^2}
  have hQ : sInf ((fun _ : (ℝ × ℝ) × (ℝ × ℝ) => (0 : ℝ)) '' cappedUnitDirections) = 0 :=
    hyQ.symm
  have hRaw : raw = samples := by ext u; simp [raw,samples,hQ,mul_pos hε (sq_pos_of_pos ht)]
  let S := centeredSublevel A D G μ x ε
  let reference := (volume : Measure ((ℝ × ℝ) × ℝ)).restrict S
  let physical := (ν.restrict samples).map obs
  have hReference : reference.real E = 0 := by
    have hEmpty : E ∩ S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro ⟨⟨r,q⟩,b⟩ ⟨hb,hrq,hEnergy⟩
      change 1/(2*t) < b at hb
      change r ≤ q at hrq
      have hB : (1/(2*t))^2 < b^2 := by
        have hPos : 0 < 1/(2*t) := by positivity
        nlinarith only [mul_pos (sub_pos.mpr hb) (show 0 < b+1/(2*t) by linarith)]
      change μ*(q-r)+A*(r-x.1)^2+D*(q-x.2)^2+G*b^2 < ε at hEnergy
      exact (not_lt_of_ge (hSmall.trans ((mul_lt_mul_of_pos_left hB hG).le.trans
        (by linarith only [mul_nonneg hμ (sub_nonneg.mpr hrq),
          mul_nonneg hA.le (sq_nonneg (r-x.1)), mul_nonneg hD.le (sq_nonneg (q-x.2))])))) hEnergy
    rw [Measure.real, Measure.restrict_apply hE, hEmpty, measure_empty, ENNReal.toReal_zero]
  obtain ⟨hPhysical, _, hEvents⟩ := hBound ε ⟨hε,hεβ⟩
  have hDistance : |physical.real E / physical.real univ - reference.real E / reference.real univ| ≤ 1/768 := by
    have h := hEvents E hE
    have hDet :
        (fun u : (ℝ × ℝ) × ℝ =>
          let d := angleDirection y.2 u.2
          (scaledDepth t u.1, (y.2.1*d.2-y.2.2*d.1)/t)) = obs := by
      funext u
      exact congrArg (fun b => (scaledDepth t u.1, b/t)) (angleDirection_det hy.2 u.2)
    change |((ν.restrict raw).map _).real E / ((ν.restrict raw).map _).real univ -
      reference.real E / reference.real univ| ≤ _ at h
    rwa [hRaw, hDet] at h
  let rect := Ioo (0 : ℝ) (1/8) ×ˢ Ioo (1/8 : ℝ) (1/4)
  let arc := Ioo (Real.pi/6) (Real.pi/2)
  have hArc : arc ⊆ angles := by
    intro θ hθ
    exact ⟨by linarith [Real.pi_pos,hθ.1], by linarith [Real.pi_pos,hθ.2]⟩
  have hArcObs (θ : ℝ) (hθ : θ ∈ arc) : 1/(2*t) < Real.sin θ/t := by
    have hSin := Real.strictMonoOn_sin
      (show Real.pi/6 ∈ Icc (-(Real.pi/2)) (Real.pi/2) from
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
      (show θ ∈ Icc (-(Real.pi/2)) (Real.pi/2) from
        ⟨by linarith [Real.pi_pos, hθ.1], hθ.2.le⟩) hθ.1
    rw [Real.sin_pi_div_six] at hSin
    rw [show (1 : ℝ)/(2*t) = (1/2)/t by ring]
    exact div_lt_div_of_pos_right hSin ht
  have hMass' : physical univ = ν samples := by
    rw [show physical = (ν.restrict samples).map obs from rfl,
      Measure.map_apply hObs MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ]
  have hAtE : physical E = ν (obs ⁻¹' E ∩ samples) := by
    rw [show physical = (ν.restrict samples).map obs from rfl,
      Measure.map_apply hObs hE, Measure.restrict_apply (hObs hE)]
  have hSamples : samples ⊆ (Ioo (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1) ×ˢ univ := by
    rintro ⟨⟨u,v⟩,θ⟩ ⟨hu,huv,hv⟩
    exact ⟨⟨⟨hu,huv.trans_le hv⟩,⟨hu.trans huv,hv⟩⟩,mem_univ θ⟩
  have hBox : ν ((Ioo (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1) ×ˢ univ) =
      ENNReal.ofReal (2*Real.pi) := by
    simp only [ν, Measure.prod_prod, Measure.volume_eq_prod, Real.volume_Ioo, Real.volume_Ioc,
      Measure.restrict_apply_univ, sub_zero, ENNReal.ofReal_one, one_mul, angles]
    congr 1
    ring
  have hMassBound : physical univ ≤ ENNReal.ofReal (2*Real.pi) := by
    rw [hMass',← hBox]
    exact measure_mono hSamples
  have hRectangleMass : ν (rect ×ˢ arc) = ENNReal.ofReal (Real.pi/192) := by
    dsimp only [ν, rect, arc]
    rw [Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo,
      Real.volume_Ioo, Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hArc,
      Real.volume_Ioo, sub_zero, show (1/4 : ℝ)-1/8 = 1/8 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (1/8 : ℝ)),
      ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (1/8 : ℝ)*(1/8))]
    congr 1
    ring
  have hLowerMass : ENNReal.ofReal (Real.pi/192) ≤ physical E := by
    rw [hAtE, ← hRectangleMass]
    apply measure_mono
    rintro u ⟨⟨hu,hv⟩,hθ⟩
    exact ⟨hArcObs u.2 hθ, ⟨hu.1,hu.2.trans hv.1,by linarith [hv.2]⟩⟩
  have hEvtFin : physical E ≠ ∞ := (((measure_mono (subset_univ E)).trans hMassBound).trans_lt
    ENNReal.ofReal_lt_top).ne
  have hPhysicalPos : 0 < physical.real univ := by
    exact ENNReal.toReal_pos
      ((ENNReal.ofReal_pos.mpr (by positivity : 0 < Real.pi/192)).trans_le
        (hLowerMass.trans (measure_mono (subset_univ E)))).ne'
      (hMassBound.trans_lt ENNReal.ofReal_lt_top).ne
  have hLE : Real.pi/192 ≤ physical.real E := by
    simpa [Measure.real, ENNReal.toReal_ofReal (show 0 ≤ Real.pi/192 by positivity)] using
      (ENNReal.toReal_mono hEvtFin hLowerMass)
  have hUE : physical.real univ ≤ 2*Real.pi := by
    simpa only [Measure.real, ENNReal.toReal_ofReal (show 0 ≤ 2*Real.pi by positivity)] using
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hMassBound)
  have hEventNonneg : 0 ≤ physical.real E := ENNReal.toReal_nonneg
  rw [hReference, zero_div, sub_zero,
    abs_of_nonneg (div_nonneg hEventNonneg hPhysicalPos.le)] at hDistance
  have hIneq := (div_le_iff₀ hPhysicalPos).1 hDistance
  linarith only [hLE,hUE,hIneq,Real.pi_pos]

noncomputable def movingSignedJointDistributionFamily :
    Registration signedJointArena (type_of% @moving_cap_signed_joint_distribution) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@moving_cap_signed_joint_distribution, zeroReadout, signed_joint_zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity signedJointArena.Law
    actual zeroReadout signed_joint_zero_rejected
  dependence := dependence


set_option linter.style.longLine false in
noncomputable def movingSignedJointDistributionAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@moving_cap_signed_joint_distribution) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.SignedJointDistribution.moving_cap_signed_joint_distribution.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.SignedJointDistribution.movingSignedJointDistributionFamily
  realizationSource := none
  generated := false
  arena := .source ⟨signedJointArena⟩
  objectArena := .source ⟨signedJointArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source signedJointArena ⟨movingSignedJointDistributionFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.SignedJointDistribution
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


end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.SignedJointDistribution
