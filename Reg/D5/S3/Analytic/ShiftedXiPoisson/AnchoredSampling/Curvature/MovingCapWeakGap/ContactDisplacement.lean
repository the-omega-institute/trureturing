import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactDisplacement
import Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Source registration for the uniform scaled optimizer displacement near moving-cap contact. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology LeanInformationAudit
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap AllPathWeakGap WeightedCappedLimit SignedDirectionGain
open ProfileHalfGap
open MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactProfile
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactDisplacement
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.QuarticDepthInfima

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactDisplacement

open _root_.Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain
  (signature actual zeroReadout dependence)

private noncomputable def arena : Arena where
  signature := signature
  Law model :=
    let readH := model.readout () ()
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    let A := 5 * anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let b : ℝ × ℝ := (-D/(A+D),A/(A+D))
    let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
    let M := -k^2 - (k^2*deriv (anchorScaleCoefficient rho) 1 +
      deriv (leadingGap rho) 1/k^3)/(2*D)
    let H (p : ℝ × ℝ) (y : (ℝ × ℝ) × (ℝ × ℝ)) :=
      readH (rho/(1-p.1*p.2),p.1^5,y.1,y.2)
    let Q (p : ℝ × ℝ) := sInf (H p '' cappedUnitDirections)
    ∃ s : ℝ × ℝ → ℝ × ℝ, s (0,k) = (k,k) ∧ ContDiffAt ℝ 2 s (0,k) ∧
      (∀ᶠ v in 𝓝 ((0,k),(k,k)), movingGradient rho v = 0 ↔ s v.1 = v.2) ∧
      ∃ W : ℝ → ℝ, W 0 = k ∧ ContDiffAt ℝ 2 W 0 ∧ HasDerivAt W M 0 ∧
        (∀ᶠ p in 𝓝 (0,k), 0 < p.1 →
          ∃ y ∈ cappedUnitDirections, H p y = Q p ∧
            ∀ z ∈ cappedUnitDirections, H p z = Q p → z.1 = y.1 ∧ (z.1.2 = 1 ↔ p.2 ≤ W p.1)) ∧
        (∀ ε > 0, ∀ᶠ p in 𝓝 (0,k), 0 < p.1 →
          ∀ y ∈ cappedUnitDirections, H p y = Q p →
            let e := max 0 (W p.1-p.2)
            ‖scaledDepth p.1 y.1-s p-e • b‖ ≤ ε*e) ∧
        ∀ {w : ℝ → ℝ} {L : ℝ}, Tendsto (fun t => (w t-k)/t) (𝓝[>] 0) (𝓝 L) →
          ∀ {y : ℝ → (ℝ × ℝ) × (ℝ × ℝ)},
            (∀ᶠ t in 𝓝[>] 0, y t ∈ cappedUnitDirections ∧ H (t,w t) (y t) = Q (t,w t)) →
            Tendsto (fun t => t⁻¹ • (scaledDepth t (y t).1-s (t,w t))) (𝓝[>] 0)
              (𝓝 (max 0 (M-L) • b))

private theorem zero_rejected : ¬ arena.Law zeroReadout := by
  intro law
  obtain ⟨rho, _, hRoot, _, _, _⟩ := fixed_cap_anchor_radial_threshold.2.1
  let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
  obtain ⟨s, _, _, _, W, hW0, _, hW, _, hBounds, _⟩ := law hRoot
  have hT : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  change W 0 = k at hW0
  have hWT : Tendsto W (𝓝[>] 0) (𝓝 k) :=
    hW0 ▸ hW.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hPair : Tendsto (fun t : ℝ => (t,W t)) (𝓝[>] 0) (𝓝 (0,k)) :=
    hT.prodMk_nhds hWT
  have hPos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hCut⟩ := (hPos.and (hPair.eventually (hBounds 1 zero_lt_one))).exists
  let u : ℝ × ℝ := (1/2,1)
  let v : ℝ × ℝ := (1/4,1/2)
  have hu : (u,gapDirection) ∈ cappedUnitDirections :=
    ⟨⟨by norm_num [u], by norm_num [u], le_rfl⟩, gap_direction_unit⟩
  have hv : (v,gapDirection) ∈ cappedUnitDirections :=
    ⟨⟨by norm_num [v], by norm_num [v], by norm_num [v]⟩, gap_direction_unit⟩
  have hZero (y : (ℝ × ℝ) × (ℝ × ℝ)) :
      zeroReadout.readout () () (rho/(1-t*W t),t^5,y.1,y.2) =
        sInf ((fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
          zeroReadout.readout () () (rho/(1-t*W t),t^5,z.1,z.2)) '' cappedUnitDirections) := by
    change 0 = sInf ((fun _ : (ℝ × ℝ) × (ℝ × ℝ) => (0 : ℝ)) '' cappedUnitDirections)
    have hNonempty : cappedUnitDirections.Nonempty := ⟨_,hu⟩
    rw [hNonempty.image_const, csInf_singleton]
  have hDepth {x : ℝ × ℝ} (hx : (x,gapDirection) ∈ cappedUnitDirections) :
      scaledDepth t x = s (t,W t) := by
    have h := hCut ht (x,gapDirection) hx (hZero _)
    dsimp only at h
    rw [sub_self,max_self,zero_smul,sub_zero,mul_zero] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
  have hUV := (hDepth hu).trans (hDepth hv).symm
  have he := congrArg (fun z : ℝ × ℝ => depths (t,z)) hUV
  rw [scaledDepth_inverse ht.ne' u, scaledDepth_inverse ht.ne' v] at he
  have hSecond : u.2 = v.2 := congrArg Prod.snd he
  norm_num [u,v] at hSecond

noncomputable def movingContactDisplacementFamily :
    Registration arena (type_of% @moving_cap_contact_displacement) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@moving_cap_contact_displacement, zeroReadout, zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual zeroReadout zero_rejected
  dependence := dependence


set_option linter.style.longLine false in
noncomputable def movingContactDisplacementAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@moving_cap_contact_displacement) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactDisplacement.moving_cap_contact_displacement.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactDisplacement.movingContactDisplacementFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨movingContactDisplacementFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactDisplacement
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

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactDisplacement
