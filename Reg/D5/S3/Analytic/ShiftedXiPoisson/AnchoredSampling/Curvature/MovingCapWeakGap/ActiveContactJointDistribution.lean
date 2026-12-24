import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ActiveContactJointDistribution
import Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactSlackDistribution
import Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Source registrations for the reference and physical active-contact laws. -/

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
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ActiveContactJointDistribution

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ActiveContactJointDistribution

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
          |physical shell-reference 0 shell| ≤ max error (min 1 η-error)

private theorem active_zero_rejected : ¬ activeArena.Law zeroReadout := by
  intro law
  obtain ⟨rho, _, hRoot, _, _, _⟩ := fixed_cap_anchor_radial_threshold.2.1
  let A := 5*anchorScaleCoefficient rho 1
  let D := radialCoefficient rho rho 1
  let a := A*D/(A+D)
  let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
  obtain ⟨_,hBaseA,_,hD,_,_⟩ := moving_stationary_branch hRoot (k := k) rfl
  have ha : 0 < a := by dsimp [a,A,D]; positivity
  obtain ⟨W,hW,hWD,_,hLaw⟩ := law hRoot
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
  let angles := Ioc (-(Real.pi/2)) (3*Real.pi/2)
  let ν := (volume : Measure (ℝ × ℝ)).prod ((volume : Measure ℝ).restrict angles)
  let C := A+D
  let G := jointSeparation rho (0,k,k)
  let obs (u : (ℝ × ℝ) × ℝ) : ℝ × ℝ × ℝ :=
    let b := angleDirection y.2 u.2
    let (r,q) := scaledDepth t u.1
    (μ*(q-r)/ε, Real.sqrt (C/ε)*(r-x.1+(D/C)*(q-r)),
      Real.sqrt (G/ε)*((y.2.1*b.2-y.2.2*b.1)/t))
  have hObs : Measurable obs := by unfold obs angleDirection scaledDepth; fun_prop
  let E : Set (ℝ × ℝ × ℝ) := Prod.fst ⁻¹' Ioi 1
  have hE : MeasurableSet E := measurable_fst measurableSet_Ioi
  let samples : Set ((ℝ × ℝ) × ℝ) := {u | u.1 ∈ depthTriangle 1}
  let raw : Set ((ℝ × ℝ) × ℝ) := {u | u.1 ∈ depthTriangle 1 ∧
      (0 : ℝ) < sInf ((fun _ : (ℝ × ℝ) × (ℝ × ℝ) => (0 : ℝ)) '' cappedUnitDirections) + ε*t^2}
  have hQ : sInf ((fun _ : (ℝ × ℝ) × (ℝ × ℝ) => (0 : ℝ)) '' cappedUnitDirections) = 0 :=
    hyQ.symm
  have hRaw : raw = samples := by ext u; simp [raw,samples,hQ,mul_pos hε (sq_pos_of_pos ht)]
  let region : Set (ℝ × ℝ × ℝ) :=
    {z | 0 ≤ z.1 ∧ z.1 + 0*z.1^2 + z.2.1^2 + z.2.2^2 < 1}
  let reference := (volume : Measure (ℝ × ℝ × ℝ)).restrict region
  let actual := (ν.restrict samples).map obs
  have hReference : reference.real E = 0 := by
    have hEmpty : E ∩ region = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      have h1 : 1 < z.1 := hz.1
      have h2 : z.1 + 0*z.1^2 + z.2.1^2 + z.2.2^2 < 1 := hz.2.2
      nlinarith [sq_nonneg z.2.1, sq_nonneg z.2.2]
    rw [Measure.real, Measure.restrict_apply hE, hEmpty, measure_empty, ENNReal.toReal_zero]
  obtain ⟨_,_,_,_,_,_,_,_,hEvents,_⟩ := hBound ε ⟨hε,hεβ⟩
  have hLawEvent : |actual.real E / actual.real univ - reference.real E / reference.real univ| ≤
      1/256 + 2 * (ε/(a*d^2))/3 := by
    have h := (hEvents E hE).2.2.2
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
    change 1 < μ*((scaledDepth t u.1).2-(scaledDepth t u.1).1)/ε
    have hSlack : (scaledDepth t u.1).2-(scaledDepth t u.1).1 = (1-u.1.2)/t := by
      unfold scaledDepth
      dsimp
      field_simp [ht.ne']
      ring
    rw [hSlack]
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


noncomputable def movingActiveContactJointDistributionFamily :
    Registration activeArena (type_of% @moving_cap_active_joint_distribution) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@moving_cap_active_joint_distribution, zeroReadout, active_zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity activeArena.Law
    actual zeroReadout active_zero_rejected
  dependence := dependence


set_option linter.style.longLine false in
noncomputable def movingActiveContactJointDistributionAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@moving_cap_active_joint_distribution) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ActiveContactJointDistribution.moving_cap_active_joint_distribution.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ActiveContactJointDistribution.movingActiveContactJointDistributionFamily
  realizationSource := none
  generated := false
  arena := .source ⟨activeArena⟩
  objectArena := .source ⟨activeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source activeArena ⟨movingActiveContactJointDistributionFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ActiveContactJointDistribution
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



private abbrev ReferenceQuery := ℝ × Set (ℝ × ℝ × ℝ)

private abbrev referenceSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ReferenceQuery) (fun _ => ℝ)

private noncomputable def referenceReading : Realization referenceSignature :=
  realize referenceSignature (fun _ _ query =>
    let region : Set (ℝ × ℝ × ℝ) :=
      {p | 0 ≤ p.1 ∧ p.1 + query.1*p.1^2 + p.2.1^2 + p.2.2^2 < 1}
    ((volume : Measure (ℝ × ℝ × ℝ)).restrict region).real query.2)
    (fun e => nomatch e)

private noncomputable def referenceZero : Realization referenceSignature :=
  realize referenceSignature (fun _ _ _ => 0) (fun e => nomatch e)

private noncomputable def referenceArena : Arena where
  signature := referenceSignature
  Law model :=
    let mass (α : ℝ) (event : Set (ℝ × ℝ × ℝ)) := model.readout () () (α,event)
    let s (α : ℝ) := 2/(1+Real.sqrt (1+4*α))
    let error (α : ℝ) := α*(s α)^2*(3-s α)/3
    let region (α : ℝ) : Set (ℝ × ℝ × ℝ) :=
      {p | 0 ≤ p.1 ∧ p.1 + α*p.1^2 + p.2.1^2 + p.2.2^2 < 1}
    let discrepancy (α : ℝ) (E : Set (ℝ × ℝ × ℝ)) :=
      |mass α E / mass α univ - mass 0 E / mass 0 univ|
    (∀ α ≥ 0, 0 < mass α univ ∧ 0 < mass 0 univ ∧
      (∀ E, MeasurableSet E → discrepancy α E ≤ error α) ∧
      discrepancy α (region 0 \ region α) = error α ∧ error α ≤ 2*α/3 ∧
      s α + α*(s α)^2 = 1 ∧ mass α univ = (s α)*(4-s α)/6*Real.pi ∧
      MeasurableSet (region 0 \ region α)) ∧
    Tendsto (fun α => error α/α) (𝓝[>] 0) (𝓝 (2/3 : ℝ))

private theorem reference_zero_rejected : ¬ referenceArena.Law referenceZero := by
  intro law
  exact (lt_irrefl (0 : ℝ)) ((law.1 0 le_rfl).1)

private theorem reference_dependence : ObservationalDependence referenceSignature referenceReading := by
  intro role
  cases role
  refine ⟨(), (0,univ), (0,∅), ?_⟩
  have hPos := (active_joint_reference_distance.1 0 le_rfl).1
  intro hEq
  have hEmpty : referenceReading.readout () () (0,∅) = 0 := by
    change (Measure.restrict _ _).real ∅ = _
    exact measureReal_empty
  rw [hEmpty] at hEq
  exact hPos.ne' hEq

noncomputable def activeJointReferenceFamily :
    Registration referenceArena (type_of% @active_joint_reference_distance) where
  actual := referenceReading
  bridge := Iff.rfl
  variation := ⟨@active_joint_reference_distance, referenceZero, reference_zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity referenceArena.Law
    referenceReading referenceZero reference_zero_rejected
  dependence := reference_dependence

set_option linter.style.longLine false in
noncomputable def activeJointReferenceAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@active_joint_reference_distance) (Realization referenceSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ActiveContactJointDistribution.active_joint_reference_distance.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ActiveContactJointDistribution.activeJointReferenceFamily
  realizationSource := none
  generated := false
  arena := .source ⟨referenceArena⟩
  objectArena := .source ⟨referenceArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source referenceArena ⟨activeJointReferenceFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize referenceSignature referenceReading.readout referenceReading.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ActiveContactJointDistribution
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

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ActiveContactJointDistribution
