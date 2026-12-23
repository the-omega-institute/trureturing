import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.CancellationRayCertified
import Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Source registration for the certified cancelling-ray cutoff expansion. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter MeasureTheory LeanInformationAudit Real
open scoped symmDiff Topology
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open FixedCapAnchorRadial FixedCapWeakGap QuarticDepthInfima JointDirectionReduction WeightedCappedLimit SignedDirectionGain
open MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactProfile
open MovingCapWeakGap.ContactBranchDisagreementVolume MovingCapWeakGap.ContactSublevelVolume
open MovingCapWeakGap.ContactSignedDensity
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.CancellationRayCertified

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.CancellationRayCertified

open _root_.Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain
  (signature actual zeroReadout dependence)

private noncomputable def arena : Arena where
  signature := signature
  Law model :=
    let readH := model.readout () ()
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    let A := anchorScaleCoefficient rho 1
    let g := leadingGap rho 1
    let k := (3*g/(2*A))^((5 : ℝ)⁻¹)
    let D := radialCoefficient rho rho 1
    let H := 5*A
    let a := H*D/(H+D)
    let G := jointSeparation rho (0,k,k)
    let C := 32*k*(√a)^3/(3*G*√H)
    let u := D/(H+D)
    let α := 7*A-rho*deriv (fun r => anchorScaleCoefficient r 1) rho
    let γ := 2*g-rho*deriv (fun r => leadingGap r 1) rho
    let s := (k^2*α+γ/k^3)/(2*D)-k^2
    let At := C*(4*k-3*(k*α-3*γ/(2*k^4))/(H+D)+2*s*u^2/k)
    let Aw := -2*C*u^2/k
    let criticalSlope := At/(-Aw)
    ∃ (W b : ℝ → ℝ) (R b₀ : ℝ), W 0 = k ∧ HasDerivAt W s 0 ∧ 0 < R ∧ criticalSlope > s ∧
      b₀ = NymanTaylor.reducedQuadraticCoefficient rho k s criticalSlope ∧
      (95:ℝ) < b₀ ∧ b₀ < 96 ∧
      ∀ L ε : ℝ, 0 < L → 0 < ε → ∀ᶠ t in 𝓝[>] (0:ℝ),
        let w := k+criticalSlope*t
        let e (y : (ℝ × ℝ) × (ℝ × ℝ)) := readH (capAt rho (t,w),t^5,y.1,y.2)
        let Q := sInf (e '' cappedUnitDirections)
        let d := w-W t
        0 < d ∧ (∃ y ∈ cappedUnitDirections, e y = Q ∧
          ∀ z ∈ cappedUnitDirections, e z = Q → z.1 = y.1) ∧
        ∀ y ∈ cappedUnitDirections, e y = Q →
          let E (m : ℝ) := normalizedReferenceExcess rho w (t,scaledDepth t y.1,(m,m))
          ∃ m ∈ Icc (k-R) (k+R), IsMinOn E (Icc (k-R) (k+R)) m ∧
            ∀ m' ∈ Icc (k-R) (k+R), IsMinOn E (Icc (k-R) (k+R)) m' →
              E m'/d^2 = b t ∧
              ∀ ell ∈ Icc (-L) L,
              let S := contactSamples e y.2 (Q+t^2*E m'+t^4*d^2*ell)
              let V := volume.real (branchGate t (fun β => arcsin (t*β)) S ∆
                branchGate t (fun β => π-arcsin (t*β)) S)
              |(V/(t*d^3)-C)/t^2-b₀-16*k*√a/(G*√H)*ell| ≤ ε

private theorem zero_rejected : ¬ arena.Law zeroReadout := by
  intro law
  obtain ⟨rho,_,hRoot,_,_,_⟩ := fixed_cap_anchor_radial_threshold.2.1
  obtain ⟨W,b,R,b₀,_,_,_,_,_,_,_,hNear⟩ := law hRoot
  obtain ⟨t,ht⟩ := (hNear 1 1 (by norm_num) (by norm_num)).exists
  obtain ⟨_,⟨y,hy,_,hUnique⟩,_⟩ := ht
  let u : ℝ × ℝ := (1/2,1)
  let v : ℝ × ℝ := (1/4,1/2)
  have hu : (u,gapDirection) ∈ cappedUnitDirections :=
    ⟨⟨by norm_num [u], by norm_num [u], le_rfl⟩, gap_direction_unit⟩
  have hv : (v,gapDirection) ∈ cappedUnitDirections :=
    ⟨⟨by norm_num [v], by norm_num [v], by norm_num [v]⟩, gap_direction_unit⟩
  have hValue :
      (0 : ℝ) = sInf ((fun _ : (ℝ × ℝ) × (ℝ × ℝ) => (0 : ℝ)) '' cappedUnitDirections) := by
    have hNonempty : cappedUnitDirections.Nonempty := ⟨_,hu⟩
    rw [hNonempty.image_const, csInf_singleton]
  have hU : u = y.1 := hUnique _ hu hValue
  have hV : v = y.1 := hUnique _ hv hValue
  have hEq := congrArg Prod.snd (hU.trans hV.symm)
  norm_num [u,v] at hEq

noncomputable def cancellationRayFamily :
    Registration arena (type_of% @cancellation_ray_certified) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@cancellation_ray_certified, zeroReadout, zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual zeroReadout zero_rejected
  dependence := dependence

set_option linter.style.longLine false in
noncomputable def cancellationRayAudit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@cancellation_ray_certified) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.CancellationRayCertified.cancellation_ray_certified.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.CancellationRayCertified.cancellationRayFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨cancellationRayFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.CancellationRayCertified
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

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.CancellationRayCertified
