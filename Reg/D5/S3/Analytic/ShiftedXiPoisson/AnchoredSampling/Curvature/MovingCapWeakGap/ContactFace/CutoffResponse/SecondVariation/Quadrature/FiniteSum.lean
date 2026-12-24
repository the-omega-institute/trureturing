import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Quadrature.FiniteSum
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Dependent readout registration for the second polar variation. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Real Set Filter Topology LeanInformationAudit
open scoped Topology ContDiff
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open FixedCapAnchorRadial FixedCapWeakGap QuarticDepthInfima JointDirectionReduction
open MovingCapWeakGap.ContactProfile MovingCapWeakGap.ContactBranchVariableGeometry
open MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Quadrature
open MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.SmoothData
open MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.ChartMass
open MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.PolarMass
open MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.PolarMass

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
namespace MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Quadrature.FiniteSum

private abbrev derivativeSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ → ℝ) (fun _ => ℝ)

private noncomputable def actual : Realization derivativeSignature :=
  realize derivativeSignature (fun _ _ mass => iteratedDeriv 2 mass 0) (fun e => nomatch e)

private noncomputable def shifted : Realization derivativeSignature :=
  realize derivativeSignature (fun _ _ mass => iteratedDeriv 2 mass 0 + 1) (fun e => nomatch e)

private noncomputable def derivativeArena : Arena where
  signature := derivativeSignature
  Law model :=
    ∀ {rho k slope S : ℝ} {W b : ℝ → ℝ} {x : ℝ × ℝ → ℝ × ℝ},
    anchorRadialNumerator rho = 0 →
    k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹) →
    W 0 = k → ContDiffAt ℝ 2 W 0 → x (0,k) = (k,k) → ContDiffAt ℝ 2 x (0,k) →
    ContDiffAt ℝ 2 b 0 →
    let readDerivative := model.readout () ()
    let H := 5*anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let a := H*D/(H+D)
    b 0 = a → √a < S →
    let chart := polarChart (H := H) (D := D) W x
    let c := mixedAverage rho ∘ chart
    let g := capRotationSeparation rho ∘ fun u => sampleSegment (chart u,1)
    let U (u : PolarArguments) := √((g u)^2+4*(u.1.1.1.1)^4*(chart u).2.1^2*(c u)^2)
    let F (u : PolarArguments) := energyAverage rho (chart u) -
      (u.1.1.1.1)^2*(2*(c u)^2/(U u+g u))*(1-u.1.2.2^2)-u.1.1.2
    let ray (t : ℝ) : LevelParameter := ((t,k+slope*t),b t)
    let q (z : PolarPoint) (v : ℝ × ℝ) : PolarArguments := ((ray v.1,z.1,z.2.1),v.2)
    let cutoff (z : PolarPoint) (v : ℝ × ℝ) := F (q z v)
    let weight (z : PolarPoint) (v : ℝ × ℝ) :=
      4*v.2^2*z.2.2*c (q z (v.1,v.2*z.2.2))/(√H*√D*U (q z (v.1,v.2*z.2.2)))
    let d₁ (z : PolarPoint) := -(deriv (fun t => cutoff z (t,√a)) 0)/(2*√a)
    let d₂ (z : PolarPoint) := -(
      iteratedDeriv 2 (fun t => cutoff z (t,√a)) 0 +
      2*d₁ z*deriv (fun s => deriv (fun t => cutoff z (t,s)) 0) (√a) +
      2*(d₁ z)^2)/(2*√a)
    let J (z : PolarPoint) :=
      iteratedDeriv 2 (fun t => weight z (t,√a)) 0 +
      2*d₁ z*deriv (fun s => deriv (fun t => weight z (t,s)) 0) (√a) +
      (d₁ z)^2*iteratedDeriv 2 (fun s => weight z (0,s)) (√a) +
      d₂ z*deriv (fun s => weight z (0,s)) (√a)
    let Q (θ β : ℝ) := (9/40)*J (θ,β,1/3)+(9/20)*J (θ,β,2/3)+(13/120)*J (θ,β,1)
    let L (θ : ℝ) := (2*Q θ 0+Q θ 1)/3
    let R (x : ℝ) := (L (arccos x)-L (-arccos x))/√(1-x^2)
    let cₛ := √smallNodeSquared
    let cₗ := √largeNodeSquared
    readDerivative (fixedSignPolarMassOnRay rho k slope S W x b) =
      smallWeight*(R (-cₛ)+R cₛ)+largeWeight*(R (-cₗ)+R cₗ)

set_option maxHeartbeats 800000 in
private theorem shifted_rejected : ¬ derivativeArena.Law shifted := by
  intro law
  obtain ⟨rho,_,hRoot,_,_,_⟩ := fixed_cap_anchor_radial_threshold.2.1
  let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
  let H := 5*anchorScaleCoefficient rho 1
  let D := radialCoefficient rho rho 1
  let a := H*D/(H+D)
  let W : ℝ → ℝ := fun _ => k
  let x : ℝ × ℝ → ℝ × ℝ := fun _ => (k,k)
  let b : ℝ → ℝ := fun _ => a
  have hS : √a < √a+1 := by linarith
  have hActual := fixed_sign_polar_mass_finite_quadrature_on_ray
    (k := k) (slope := 0) (S := √a+1) (W := W) (x := x) (b := b)
    hRoot rfl rfl contDiffAt_const rfl contDiffAt_const contDiffAt_const rfl hS
  have hShift := law (k := k) (slope := 0) (S := √a+1) (W := W) (x := x) (b := b)
    hRoot rfl rfl contDiffAt_const rfl contDiffAt_const contDiffAt_const rfl hS
  change iteratedDeriv 2 (fixedSignPolarMassOnRay rho k 0 (√a+1) W x b) 0 = _ at hActual
  change iteratedDeriv 2 (fixedSignPolarMassOnRay rho k 0 (√a+1) W x b) 0 + 1 = _ at hShift
  let d := iteratedDeriv 2 (fixedSignPolarMassOnRay rho k 0 (√a+1) W x b) 0
  have hImpossible : d + 1 = d := hShift.trans hActual.symm
  linarith only [hImpossible]

private theorem observational_dependence : ObservationalDependence derivativeSignature actual := by
  intro i
  cases i
  refine ⟨(),fun _ => 0,fun t => t^2,?_⟩
  change iteratedDeriv 2 (fun _ : ℝ => (0 : ℝ)) 0 ≠ iteratedDeriv 2 (fun t : ℝ => t^2) 0
  rw [iteratedDeriv_const, iteratedDeriv_pow]
  norm_num

noncomputable def finiteSumFamily :
    Registration derivativeArena (type_of% @fixed_sign_polar_mass_finite_quadrature_on_ray) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@fixed_sign_polar_mass_finite_quadrature_on_ray, shifted, shifted_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity derivativeArena.Law
    actual shifted shifted_rejected
  dependence := observational_dependence

set_option linter.style.longLine false in
noncomputable def finiteSumAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@fixed_sign_polar_mass_finite_quadrature_on_ray) (Realization derivativeSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Quadrature.fixed_sign_polar_mass_finite_quadrature_on_ray.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Quadrature.FiniteSum.finiteSumFamily
  realizationSource := none
  generated := false
  arena := .source ⟨derivativeArena⟩
  objectArena := .source ⟨derivativeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source derivativeArena ⟨finiteSumFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize derivativeSignature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Quadrature.FiniteSum
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #[
        "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body",
        "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Quadrature.FiniteSum
end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
