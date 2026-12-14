import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactSignedDensity
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.SignedJointDistribution
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Registration of the signed observation in the physical density identity. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology MeasureTheory LeanInformationAudit
open scoped ENNReal
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap WeightedCappedLimit QuarticDepthInfima JointDirectionReduction
open MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactSublevelVolume
open MovingCapWeakGap.ContactSignedDensity MovingCapWeakGap.SignedJointDistribution

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactSignedDensity

private abbrev Sample := (ℝ × ℝ) × ℝ
private abbrev Input := ℝ × (ℝ × ℝ) × Sample

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => Input) (fun _ => Sample)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ _ input =>
    let (t, d, z) := input
    let sample := angleDirection d z.2
    (scaledDepth t z.1, (d.1*sample.2-d.2*sample.1)/t)) (fun e => nomatch e)

private noncomputable def constantReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private noncomputable def arena : Arena where
  signature := signature
  Law model :=
    let read := model.readout () ()
    ∀ (rho bound : ℝ) (p d : ℝ × ℝ),
    0 < p.1 → euclideanSquare d = 1 → capAt rho p ∈ Icc 0 1 →
    let t := p.1
    let gate := contactSamples (contactHessian rho p) d bound
    let angles := Ioc (-(Real.pi/2)) (3*Real.pi/2)
    let physical := (volume : Measure (ℝ × ℝ)).prod ((volume : Measure ℝ).restrict angles)
    let observe (z : Sample) := read (t,d,z)
    let plus := branchGate t (fun b => Real.arcsin (t*b)) gate
    let minus := branchGate t (fun b => Real.pi - Real.arcsin (t*b)) gate
    let density (z : Sample) := ENNReal.ofReal (2*t^3 / Real.sqrt (1-(t*z.2)^2))
    (physical.restrict gate).map observe =
      (volume : Measure Sample).withDensity (plus.indicator density + minus.indicator density)

private theorem constant_rejected : ¬ arena.Law constantReadout := by
  intro law
  obtain ⟨rho,hRho,hRoot,_,_,_⟩ := fixed_cap_anchor_radial_threshold.2.1
  let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
  obtain ⟨β,hβ,hLaw⟩ := moving_cap_signed_joint_distribution hRoot 1 zero_lt_one
  have hCap : ContinuousAt (capAt rho) ((0,k) : ℝ × ℝ) := by
    unfold capAt
    exact continuousAt_const.div (by fun_prop) (by simp)
  have hAtCap : capAt rho ((0,k) : ℝ × ℝ) = rho := by simp [capAt]
  have hRange : ∀ᶠ p in 𝓝 ((0,k) : ℝ × ℝ), capAt rho p ∈ Ioo 0 1 :=
    hCap.eventually (Ioo_mem_nhds (by rw [hAtCap]; linarith [hRho.1])
      (by rw [hAtCap]; linarith [hRho.2]))
  have hTime : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hPath := hTime.prodMk_nhds (tendsto_const_nhds (x := k))
  have hPositive : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,hPos,hCapped,hAt⟩ :=
    (hPositive.and ((hPath.eventually hRange).and (hPath.eventually hLaw))).exists
  let p : ℝ × ℝ := (t,k)
  obtain ⟨y,hy,_,_,_,_,hAt⟩ := hAt hPos
  let ε := β/2
  have hε : ε ∈ Ioo 0 β := ⟨half_pos hβ, half_lt_self hβ⟩
  let bound := contactInfimum rho p + ε*p.1^2
  let gate := contactSamples (contactHessian rho p) y.2 bound
  let angles := Ioc (-(Real.pi/2)) (3*Real.pi/2)
  let physical := (volume : Measure (ℝ × ℝ)).prod ((volume : Measure ℝ).restrict angles)
  let observe (z : Sample) :=
    let sample := angleDirection y.2 z.2
    (scaledDepth t z.1, (y.2.1*sample.2-y.2.2*sample.1)/t)
  have hAt : 0 < ((physical.restrict gate).map observe).real univ := (hAt ε hε).1
  have hObs : Measurable observe := by dsimp [observe, scaledDepth, angleDirection]; fun_prop
  have hMass : (physical.restrict gate) univ ≠ 0 := by
    intro hZero
    rw [Measure.real, Measure.map_apply hObs MeasurableSet.univ, preimage_univ, hZero,
      ENNReal.toReal_zero] at hAt
    exact lt_irrefl _ hAt
  have hFalse := law rho bound p y.2 hPos hy.2 ⟨hCapped.1.le,hCapped.2.le⟩
  dsimp only [arena, constantReadout, realize] at hFalse
  let axis : Set Sample := univ ×ˢ ({0} : Set ℝ)
  have hAxis : MeasurableSet axis := MeasurableSet.univ.prod (measurableSet_singleton _)
  have hOnAxis : (0 : Sample) ∈ axis := by simp [axis]
  have hAtom := congrArg (fun μ : Measure Sample => μ axis) hFalse
  rw [Measure.map_apply measurable_const hAxis, preimage_const_of_mem hOnAxis] at hAtom
  have hNull : (volume : Measure Sample) axis = 0 := by
    change ((volume : Measure (ℝ × ℝ)).prod (volume : Measure ℝ))
      (univ ×ˢ ({0} : Set ℝ)) = 0
    rw [Measure.prod_prod, measure_singleton, mul_zero]
  exact hMass (hAtom.trans (withDensity_absolutelyContinuous _ _ hNull))

private theorem dependent : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨(), (1,(1,0),((1/4,1/2),0)), (1,(1,0),((1/4,3/4),0)), ?_⟩
  intro h
  have hGap := congrArg (fun z : Sample => z.1.1) h
  norm_num [actual, realize, scaledDepth] at hGap

noncomputable def family :
    Registration arena (type_of% @moving_cap_contact_signed_density) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@moving_cap_contact_signed_density, constantReadout, constant_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual constantReadout constant_rejected
  dependence := dependent

set_option linter.style.longLine false in
noncomputable def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@moving_cap_contact_signed_density) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactSignedDensity.moving_cap_contact_signed_density.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactSignedDensity.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactSignedDensity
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

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactSignedDensity
