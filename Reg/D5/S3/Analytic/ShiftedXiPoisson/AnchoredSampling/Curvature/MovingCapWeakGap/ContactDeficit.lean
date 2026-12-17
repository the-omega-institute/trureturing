import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactDeficit
import Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Source registration for the uniform depth deficit near moving-cap contact. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology LeanInformationAudit
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap AllPathWeakGap WeightedCappedLimit SignedDirectionGain
open ProfileHalfGap
open MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactProfile
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactDeficit
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.QuarticDepthInfima

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactDeficit

open _root_.Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain
  (signature actual zeroReadout dependence)

private noncomputable def arena : Arena where
  signature := signature
  Law model :=
    let readH := model.readout () ()
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
    let M := -k^2 - (k^2*deriv (anchorScaleCoefficient rho) 1 +
      deriv (leadingGap rho) 1/k^3)/(2*radialCoefficient rho rho 1)
    let H (p : ℝ × ℝ) (y : (ℝ × ℝ) × (ℝ × ℝ)) :=
      readH (rho/(1-p.1*p.2),p.1^5,y.1,y.2)
    let Q (p : ℝ × ℝ) := sInf (H p '' cappedUnitDirections)
    ∃ W : ℝ → ℝ, W 0 = k ∧ HasDerivAt W M 0 ∧
      (∀ᶠ p in 𝓝 (0,k), 0 < p.1 → ∃ y ∈ cappedUnitDirections, H p y = Q p) ∧
      (∀ ε ∈ Ioo (0 : ℝ) 1, ∀ᶠ p in 𝓝 (0,k), 0 < p.1 →
        ∀ y ∈ cappedUnitDirections, H p y = Q p →
          (1-ε)*p.1*max 0 (p.2-W p.1) ≤ 1-y.1.2 ∧
          1-y.1.2 ≤ (1+ε)*p.1*max 0 (p.2-W p.1)) ∧
      ∀ {w : ℝ → ℝ} {L : ℝ}, Tendsto (fun t => (w t-k)/t) (𝓝[>] 0) (𝓝 L) →
        ∀ {y : ℝ → (ℝ × ℝ) × (ℝ × ℝ)},
          (∀ᶠ t in 𝓝[>] 0, y t ∈ cappedUnitDirections ∧ H (t,w t) (y t) = Q (t,w t)) →
          Tendsto (fun t => (1-(y t).1.2)/t^2) (𝓝[>] 0) (𝓝 (max 0 (L-M)))

private theorem zero_rejected : ¬ arena.Law zeroReadout := by
  intro law
  obtain ⟨rho, _, hRoot, _, _, _⟩ := fixed_cap_anchor_radial_threshold.2.1
  let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
  obtain ⟨W, _, _, _, hBounds, _⟩ := law hRoot
  have hT : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hPair : Tendsto (fun t : ℝ => (t,k)) (𝓝[>] 0) (𝓝 (0,k)) :=
    hT.prodMk_nhds tendsto_const_nhds
  have hPos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hBound⟩ :=
    (hPos.and (hPair.eventually (hBounds (1/2) (by norm_num)))).exists
  let u : ℝ × ℝ := (1/2,1)
  let v : ℝ × ℝ := (1/4,1/2)
  have hu : (u,gapDirection) ∈ cappedUnitDirections :=
    ⟨⟨by norm_num [u], by norm_num [u], le_rfl⟩, gap_direction_unit⟩
  have hv : (v,gapDirection) ∈ cappedUnitDirections :=
    ⟨⟨by norm_num [v], by norm_num [v], by norm_num [v]⟩, gap_direction_unit⟩
  have hZero (y : (ℝ × ℝ) × (ℝ × ℝ)) :
      zeroReadout.readout () () (rho/(1-t*k),t^5,y.1,y.2) =
        sInf ((fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
          zeroReadout.readout () () (rho/(1-t*k),t^5,z.1,z.2)) '' cappedUnitDirections) := by
    change 0 = sInf ((fun _ : (ℝ × ℝ) × (ℝ × ℝ) => (0 : ℝ)) '' cappedUnitDirections)
    have hNonempty : cappedUnitDirections.Nonempty := ⟨_,hu⟩
    rw [hNonempty.image_const, csInf_singleton]
  have hU := (hBound ht (u,gapDirection) hu (hZero _)).1
  have hV := (hBound ht (v,gapDirection) hv (hZero _)).2
  let slack : ℝ := max 0 (k-W t)
  change (1-1/2)*t*slack ≤ 1-u.2 at hU
  change 1-v.2 ≤ (1+1/2)*t*slack at hV
  have hS : 0 ≤ slack := le_max_left _ _
  have hZ : t*slack = 0 := by
    have hTS := mul_nonneg ht.le hS
    norm_num [u] at hU
    linarith only [hU,hTS]
  have hEq : (1+1/2)*t*slack = (1+1/2)*(t*slack) := mul_assoc _ _ _
  rw [hEq,hZ,mul_zero] at hV
  norm_num [v] at hV

noncomputable def movingContactDeficitFamily :
    Registration arena (type_of% @moving_cap_contact_deficit) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@moving_cap_contact_deficit, zeroReadout, zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual zeroReadout zero_rejected
  dependence := dependence


set_option linter.style.longLine false in
noncomputable def movingContactDeficitAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@moving_cap_contact_deficit) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactDeficit.moving_cap_contact_deficit.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactDeficit.movingContactDeficitFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨movingContactDeficitFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactDeficit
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

private noncomputable def faceRateArena : Arena where
  signature := signature
  Law model :=
    let readH := model.readout () ()
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
    let M := -k^2 - (k^2*deriv (anchorScaleCoefficient rho) 1 +
      deriv (leadingGap rho) 1/k^3)/(2*radialCoefficient rho rho 1)
    let H (p : ℝ × ℝ) (y : (ℝ × ℝ) × (ℝ × ℝ)) :=
      readH (capAt rho p,p.1^5,y.1,y.2)
    let Q (p : ℝ × ℝ) := sInf (H p '' cappedUnitDirections)
    ∃ (W : ℝ → ℝ) (C : ℝ), W 0 = k ∧ HasDerivAt W M 0 ∧ ContDiffAt ℝ 2 W 0 ∧ 0 ≤ C ∧
      (∀ᶠ p in 𝓝 (0,k), 0 < p.1 → ∃ y ∈ cappedUnitDirections, H p y = Q p ∧
        ∀ z ∈ cappedUnitDirections, H p z = Q p →
          z.1 = y.1 ∧ (z.1.2 = 1 ↔ p.2 ≤ W p.1)) ∧
      ∀ᶠ p in 𝓝 (0,k), 0 < p.1 →
        ∀ y ∈ cappedUnitDirections, H p y = Q p →
          let x := scaledDepth p.1 y.1
          |(x.2-x.1)-max 0 (p.2-W p.1)| ≤ C*(p.1+|p.2-k|)*max 0 (p.2-W p.1)

private theorem face_rate_zero_rejected : ¬ faceRateArena.Law zeroReadout := by
  intro law
  obtain ⟨rho, _, hRoot, _, _, _⟩ := fixed_cap_anchor_radial_threshold.2.1
  let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
  obtain ⟨_, _, _, _, _, _, hOpt, _⟩ := law hRoot
  have htend : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hpair : Tendsto (fun t : ℝ => (t,k)) (𝓝[>] 0) (𝓝 (0,k)) :=
    htend.prodMk_nhds tendsto_const_nhds
  have hPos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hAttained⟩ := (hPos.and (hpair.eventually hOpt)).exists
  obtain ⟨y, _, _, hShared⟩ := hAttained ht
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

noncomputable def contactFaceRateFamily :
    Registration faceRateArena (type_of% @moving_cap_contact_face_rate) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@moving_cap_contact_face_rate, zeroReadout, face_rate_zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity faceRateArena.Law
    actual zeroReadout face_rate_zero_rejected
  dependence := dependence

set_option linter.style.longLine false in
noncomputable def contactFaceRateAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@moving_cap_contact_face_rate) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactDeficit.moving_cap_contact_face_rate.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactDeficit.contactFaceRateFamily
  realizationSource := none
  generated := false
  arena := .source ⟨faceRateArena⟩
  objectArena := .source ⟨faceRateArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source faceRateArena ⟨contactFaceRateFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactDeficit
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

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactDeficit
