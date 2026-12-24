import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.ActualBoxVolumeRate
import Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Source registration for the growing-box reflected volume limit. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology MeasureTheory LeanInformationAudit
open scoped ENNReal symmDiff
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap AllPathWeakGap WeightedCappedLimit SignedDirectionGain
open JointDirectionReduction
open MovingCapWeakGap.ContactRegularity
open ProfileHalfGap
open MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactProfile
open MovingCapWeakGap.ContactSignedDensity MovingCapWeakGap.ContactSublevelVolume
open MovingCapWeakGap.ContactBranchDisagreementVolume
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.ReflectedBoxVolume
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.QuarticDepthInfima

open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.ActualBoxVolumeRate

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.ActualBoxVolumeRate

open _root_.Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain
  (signature actual zeroReadout dependence)

private noncomputable def variableWidthVolumeArena : Arena where
  signature := signature
  Law model :=
    let readH := model.readout () ()
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
      let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
      let H := 5*anchorScaleCoefficient rho 1
      let D := radialCoefficient rho rho 1
      let a := H*D/(H+D)
      let G := jointSeparation rho (0,k,k)
      let energy (p : ℝ × ℝ) (y : (ℝ × ℝ) × (ℝ × ℝ)) :=
        readH (capAt rho p,p.1^5,y.1,y.2)
      let Q (p : ℝ × ℝ) := sInf (energy p '' cappedUnitDirections)
      ∃ (W : ℝ → ℝ) (R T : ℝ),
        W 0 = k ∧ ContDiffAt ℝ 2 W 0 ∧ 0 < R ∧ 0 < T ∧
        (∀ t w : ℝ, 0 < t → t < T → |w-k| < T →
          ∃ y ∈ cappedUnitDirections, energy (t,w) y = Q (t,w) ∧
            ∀ z ∈ cappedUnitDirections, energy (t,w) z = Q (t,w) →
              z.1 = y.1 ∧ (z.1.2 = 1 ↔ w ≤ W t)) ∧
        ∀ ell : ℝ, ∃ C ≥ 0, ∃ L ≥ 0, ∃ B₀ ≥ 1, ∃ δ > 0, δ ≤ T ∧
          ∀ t w width : ℝ, 0 < t → t < δ → |w-k| < δ → W t < w →
          B₀ ≤ width → (t+|w-k|)*width < 1 →
          ∀ y ∈ cappedUnitDirections, energy (t,w) y = Q (t,w) →
            let x := scaledDepth t y.1
            let d := w-W t
            let E (r : ℝ) := normalizedReferenceExcess rho w (t,x,(r,r))
            let I := Icc (k-R) (k+R)
            let e := t+|w-k|
            ∃ m ∈ Ioo (k-R) (k+R), IsMinOn E I m ∧
              (∀ r ∈ I, E r = E m → r = m) ∧
              (∀ p ∈ box width, let z := sampleMap t d m p;
                depths (t,z.1) ∈ depthTriangle 1 ∧ |t*z.2| < 1) ∧
              let gate := contactSamples (energy (t,w)) y.2 (Q (t,w)+t^2*E m+t^4*d^2*ell)
              let plus := branchGate t (fun b => Real.arcsin (t*b)) gate
              let minus := branchGate t (fun b => Real.pi-Real.arcsin (t*b)) gate
              let V := volume.real ((plus ∆ minus) ∩ sampleMap t d m '' box width)
              |V/(t^4*d^3*(Real.sqrt width)^3) -
                16*k*(Real.sqrt (2*a))^3/(3*G*Real.sqrt (H+D))| ≤ C*width⁻¹ + L*(e*width*Real.sqrt width)

private theorem actual_localized_box_volume_bound_zero_rejected : ¬ variableWidthVolumeArena.Law zeroReadout := by
  intro law
  obtain ⟨rho, _, hRoot, _, _, _⟩ := fixed_cap_anchor_radial_threshold.2.1
  let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
  obtain ⟨_, _, δ, _, _, _, hδ, hOpt, _⟩ := law hRoot
  let t := δ/2
  have ht : 0 < t := by dsimp [t]; positivity
  have htδ : t < δ := by dsimp [t]; linarith
  have hw : |k-k| < δ := by simpa only [sub_self,abs_zero] using hδ
  obtain ⟨y, _, _, hShared⟩ := hOpt t k ht htδ hw
  let u : ℝ × ℝ := (1/2,1)
  let v : ℝ × ℝ := (1/4,1/2)
  have hu : (u,gapDirection) ∈ cappedUnitDirections :=
    ⟨⟨by norm_num [u], by norm_num [u], le_rfl⟩, gap_direction_unit⟩
  have hv : (v,gapDirection) ∈ cappedUnitDirections :=
    ⟨⟨by norm_num [v], by norm_num [v], by norm_num [v]⟩, gap_direction_unit⟩
  have hZero (z : (ℝ × ℝ) × (ℝ × ℝ)) :
      zeroReadout.readout () () (capAt rho (t,k),t^5,z.1,z.2) =
        sInf ((fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
          zeroReadout.readout () () (capAt rho (t,k),t^5,w.1,w.2)) '' cappedUnitDirections) := by
    change 0 = sInf ((fun _ : (ℝ × ℝ) × (ℝ × ℝ) => (0 : ℝ)) '' cappedUnitDirections)
    have hNonempty : cappedUnitDirections.Nonempty := ⟨_,hu⟩
    rw [hNonempty.image_const, csInf_singleton]
  have hU : u = y.1 := (hShared _ hu (hZero _)).1
  have hV : v = y.1 := (hShared _ hv (hZero _)).1
  have hEq := congrArg Prod.snd (hU.trans hV.symm)
  norm_num [u,v] at hEq

noncomputable def variableWidthVolumeFamily :
    Registration variableWidthVolumeArena (type_of% @actual_localized_box_volume_bound) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@actual_localized_box_volume_bound, zeroReadout, actual_localized_box_volume_bound_zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity variableWidthVolumeArena.Law
    actual zeroReadout actual_localized_box_volume_bound_zero_rejected
  dependence := dependence

set_option linter.style.longLine false in
noncomputable def variableWidthVolumeAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@actual_localized_box_volume_bound) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.ActualBoxVolumeRate.actual_localized_box_volume_bound.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.ActualBoxVolumeRate.variableWidthVolumeFamily
  realizationSource := none
  generated := false
  arena := .source ⟨variableWidthVolumeArena⟩
  objectArena := .source ⟨variableWidthVolumeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source variableWidthVolumeArena ⟨variableWidthVolumeFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.ActualBoxVolumeRate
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


private noncomputable def variableWidthEnergyArena : Arena where
  signature := signature
  Law model :=
    let readH := model.readout () ()
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
    let H := 5*anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let a := H*D/(H+D)
    let G := jointSeparation rho (0,k,k)
    let Energy (p : ℝ × ℝ) (y : (ℝ × ℝ) × (ℝ × ℝ)) :=
      readH (capAt rho p,p.1^5,y.1,y.2)
    let Q (p : ℝ × ℝ) := sInf (Energy p '' cappedUnitDirections)
    ∃ (W : ℝ → ℝ) (R T K : ℝ), W 0 = k ∧ ContDiffAt ℝ 2 W 0 ∧ 0 < R ∧ 0 < T ∧ 0 ≤ K ∧
      (∀ t w : ℝ, 0 < t → t < T → |w-k| < T →
        ∃ y ∈ cappedUnitDirections, Energy (t,w) y = Q (t,w) ∧
          ∀ z ∈ cappedUnitDirections, Energy (t,w) z = Q (t,w) →
            z.1 = y.1 ∧ (z.1.2 = 1 ↔ w ≤ W t)) ∧
      ∃ δ > 0, δ ≤ T ∧
        ∀ (t w B : ℝ), 0 < t → t < δ → |w-k| < δ → W t < w →
          1 ≤ B → (t+|w-k|)*B < 1 →
          ∀ y ∈ cappedUnitDirections, Energy (t,w) y = Q (t,w) →
          let x := scaledDepth t y.1
          let d := w-W t
          let E (r : ℝ) := normalizedReferenceExcess rho w (t,x,(r,r))
          let I := Icc (k-R) (k+R)
          ∃ m ∈ Ioo (k-R) (k+R), IsMinOn E I m ∧
            (∀ r ∈ I, E r = E m → r = m) ∧
            ∀ (h : ℝ), 1 ≤ h → h ≤ B → ∀ u v b : ℝ, |u| ≤ h → |v| ≤ B → |b| ≤ h → 0 ≤ v →
              let r := m+t*d*u
              let z : ℝ × ℝ := (r,r+t^2*d*v)
              let α := Real.arcsin (t*(t*d*b))
              let qp := Energy (t,w) (depths (t,z),angleDirection y.2 α)
              let qn := Energy (t,w) (depths (t,z),angleDirection y.2 (Real.pi-α))
              let E₀ := Q (t,w)+t^2*E m
              let even := (H+D)*u^2-2*a*v+G*b^2
              let odd := 4*k*a*b
              depths (t,z) ∈ depthTriangle 1 ∧ |t*(t*d*b)| < 1 ∧
              |(qp-E₀)/(t^4*d^2)-(even-odd)| ≤ K*((t+|w-k|)*B*h) ∧
                |(qn-E₀)/(t^4*d^2)-(even+odd)| ≤ K*((t+|w-k|)*B*h)

private theorem actual_reflected_face_rate_zero_rejected : ¬ variableWidthEnergyArena.Law zeroReadout := by
  intro law
  obtain ⟨rho, _, hRoot, _, _, _⟩ := fixed_cap_anchor_radial_threshold.2.1
  let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
  obtain ⟨_, _, δ, _, _, _, _, hδ, _, hOpt, _⟩ := law hRoot
  let t := δ/2
  have ht : 0 < t := by dsimp [t]; positivity
  have htδ : t < δ := by dsimp [t]; linarith
  have hw : |k-k| < δ := by simpa only [sub_self,abs_zero] using hδ
  obtain ⟨y, _, _, hShared⟩ := hOpt t k ht htδ hw
  let u : ℝ × ℝ := (1/2,1)
  let v : ℝ × ℝ := (1/4,1/2)
  have hu : (u,gapDirection) ∈ cappedUnitDirections :=
    ⟨⟨by norm_num [u], by norm_num [u], le_rfl⟩, gap_direction_unit⟩
  have hv : (v,gapDirection) ∈ cappedUnitDirections :=
    ⟨⟨by norm_num [v], by norm_num [v], by norm_num [v]⟩, gap_direction_unit⟩
  have hZero (z : (ℝ × ℝ) × (ℝ × ℝ)) :
      zeroReadout.readout () () (capAt rho (t,k),t^5,z.1,z.2) =
        sInf ((fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
          zeroReadout.readout () () (capAt rho (t,k),t^5,w.1,w.2)) '' cappedUnitDirections) := by
    change 0 = sInf ((fun _ : (ℝ × ℝ) × (ℝ × ℝ) => (0 : ℝ)) '' cappedUnitDirections)
    have hNonempty : cappedUnitDirections.Nonempty := ⟨_,hu⟩
    rw [hNonempty.image_const, csInf_singleton]
  have hU : u = y.1 := (hShared _ hu (hZero _)).1
  have hV : v = y.1 := (hShared _ hv (hZero _)).1
  have hEq := congrArg Prod.snd (hU.trans hV.symm)
  norm_num [u,v] at hEq

noncomputable def variableWidthEnergyFamily :
    Registration variableWidthEnergyArena (type_of% @actual_reflected_face_rate) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@actual_reflected_face_rate, zeroReadout, actual_reflected_face_rate_zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity variableWidthEnergyArena.Law
    actual zeroReadout actual_reflected_face_rate_zero_rejected
  dependence := dependence

set_option linter.style.longLine false in
noncomputable def variableWidthEnergyAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@actual_reflected_face_rate) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.ActualBoxVolumeRate.actual_reflected_face_rate.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.ActualBoxVolumeRate.variableWidthEnergyFamily
  realizationSource := none
  generated := false
  arena := .source ⟨variableWidthEnergyArena⟩
  objectArena := .source ⟨variableWidthEnergyArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source variableWidthEnergyArena ⟨variableWidthEnergyFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.ActualBoxVolumeRate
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

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.ActualBoxVolumeRate
