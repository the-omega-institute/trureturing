import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Source registration for the fixed-depth directional gain. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology LeanInformationAudit
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial WeightedCappedLimit
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain

private abbrev Sample := ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ)

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => Sample) (fun _ => ℝ)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ _ input =>
    let (c,w,x,d) := input
    lineHessian (normalizeCost 1 0 w c) x d) (fun e => nomatch e)

private noncomputable def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private noncomputable def arena : Arena where
  signature := signature
  Law model :=
    let readH := model.readout () ()
    ∀ {rho z : ℝ}, anchorRadialNumerator rho = 0 → 0 < z →
      let u : ℝ × ℝ := (Real.sqrt 2/2,Real.sqrt 2/2)
      let v : ℝ × ℝ := (-(Real.sqrt 2/2),Real.sqrt 2/2)
      let x (t : ℝ) : ℝ × ℝ := (1-2*(t*z),1)
      let H (t : ℝ) (d : ℝ × ℝ) := readH (rho,t^5,x t,d)
      let A t := H t u
      let Q t := H t v
      let B t := (H t (0,1)-H t (1,0))/2
      let G := readH (rho,0,(1,1),u)-readH (rho,0,(1,1),v)
      let K := rho*(-76+106*rho-72*rho^2)*z^2/(2*(1-rho)^2)
      let L t := sInf ((fun p : ℝ × ℝ => H t (p.1 • u+p.2 • v)) ''
        {p : ℝ × ℝ | euclideanSquare p = 1})
      0 < G ∧ K < 0 ∧
        Tendsto (fun t => A t-Q t) (𝓝[>] 0) (𝓝 G) ∧
        Tendsto (fun t => B t/t^2) (𝓝[>] 0) (𝓝 K) ∧
        Tendsto (fun t => (Q t-L t)/t^4) (𝓝[>] 0) (𝓝 (K^2/G)) ∧
        ∃ a b : ℝ → ℝ,
          (∀ᶠ t in 𝓝[>] 0, x t ∈ depthTriangle 1 ∧ 0 < b t ∧
            euclideanSquare (a t,b t) = 1 ∧ H t (a t • u+b t • v) = L t) ∧
          Tendsto (fun t => a t/t^2) (𝓝[>] 0) (𝓝 (-K/G))

private theorem zero_rejected : ¬ arena.Law zeroReadout := by
  intro law
  obtain ⟨rho,_,hRoot,_,_,_⟩ := fixed_cap_anchor_radial_threshold.2.1
  have hGain := (law hRoot (by norm_num : (0:ℝ) < 1)).1
  change (0:ℝ) < 0-0 at hGain
  simpa using hGain

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  obtain ⟨rho,_,hRoot,_,_,_⟩ := fixed_cap_anchor_radial_threshold.2.1
  let u : ℝ × ℝ := (Real.sqrt 2/2,Real.sqrt 2/2)
  let v : ℝ × ℝ := (-(Real.sqrt 2/2),Real.sqrt 2/2)
  refine ⟨(),(rho,0,(1,1),u),(rho,0,(1,1),v),?_⟩
  have hGain := (signed_directional_gain hRoot (by norm_num : (0:ℝ) < 1)).1
  exact ne_of_gt (sub_pos.mp hGain)

noncomputable def directionalGainFamily :
    Registration arena (type_of% @signed_directional_gain) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@signed_directional_gain, zeroReadout, zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual zeroReadout zero_rejected
  dependence := dependence

set_option linter.style.longLine false in
noncomputable def directionalGainAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@signed_directional_gain) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain.signed_directional_gain.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain.directionalGainFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨directionalGainFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain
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

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain
