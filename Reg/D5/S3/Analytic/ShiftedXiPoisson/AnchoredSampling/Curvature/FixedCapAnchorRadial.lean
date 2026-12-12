import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapAnchorRadial
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Registration of the anti-diagonal Hessian at a colliding depth. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Set Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedCappedLimit
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapAnchorRadial

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapAnchorRadial

open LeanInformationAudit
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ × ℝ) (fun _ => ℝ)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ _ p =>
    lineHessian (normalizeCost 1 0 0 p.1) (p.2,p.2) (Real.sqrt 2/2,-(Real.sqrt 2/2)))
    (fun e => nomatch e)

private noncomputable def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private noncomputable def radialArena : Arena where
  signature := signature
  Law model :=
    let direction : ℝ × ℝ := (Real.sqrt 2 / 2, -(Real.sqrt 2 / 2))
    let read := model.readout () ()
    (∀ c m : ℝ, 0 < m → c*m < 1 →
      read (c,m) = diagonalCurvature c m ∧
        HasDerivAt (fun x => read (c,x))
          (-anchorRadialNumerator (c*m)/(2*(1-c*m)^2*m^6)) m) ∧
    (∃ ρ ∈ Ioo (82224/100000:ℝ) (82225/100000),
      anchorRadialNumerator ρ = 0 ∧
      (∀ r, anchorRadialNumerator r = 0 → r = ρ) ∧
      (∀ c ∈ Ioo (0:ℝ) 1,
        let m₀ := min 1 (ρ/c)
        m₀ ∈ Ioc (0:ℝ) 1 ∧
          ∀ m ∈ Ioc (0:ℝ) 1, m ≠ m₀ → read (c,m₀) < read (c,m)) ∧
      (∀ c ∈ Ioo (0:ℝ) 1, ρ < c →
        ∃ u v : ℝ, 0 < u ∧ u < v ∧ v ≤ 1 ∧
          lineHessian (normalizeCost 1 0 0 c) (u,v) direction < read (c,1))) ∧
    lineHessian (normalizeCost 1 0 0 (1/2)) (1/2,1) (-7/25,24/25) < read (1/2,3/4)

private theorem zero_rejected : ¬ radialArena.Law zeroReadout := by
  intro h
  have hValue := (h.1 0 1 (by norm_num) (by norm_num)).1
  change (0 : ℝ) = diagonalCurvature 0 1 at hValue
  norm_num [diagonalCurvature] at hValue

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨(), (0, 1), (0, 1/2), ?_⟩
  change
    lineHessian (normalizeCost 1 0 0 0) (1,1) (Real.sqrt 2/2,-(Real.sqrt 2/2)) ≠
    lineHessian (normalizeCost 1 0 0 0) (1/2,1/2) (Real.sqrt 2/2,-(Real.sqrt 2/2))
  have h1 := (fixed_cap_anchor_radial_threshold.1 0 1 (by norm_num) (by norm_num)).1
  have h2 := (fixed_cap_anchor_radial_threshold.1 0 (1/2) (by norm_num) (by norm_num)).1
  dsimp only at h1 h2
  rw [h1, h2]
  norm_num [diagonalCurvature]

noncomputable def fixedCapRadialFamily :
    Registration radialArena (type_of% fixed_cap_anchor_radial_threshold) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨fixed_cap_anchor_radial_threshold, zeroReadout, zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity radialArena.Law actual
    zeroReadout zero_rejected
  dependence := dependence

set_option linter.style.longLine false in
noncomputable def fixedCapRadialAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@fixed_cap_anchor_radial_threshold) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapAnchorRadial.fixed_cap_anchor_radial_threshold.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapAnchorRadial.fixedCapRadialFamily
  realizationSource := none
  generated := false
  arena := .source ⟨radialArena⟩
  objectArena := .source ⟨radialArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source radialArena ⟨fixedCapRadialFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapAnchorRadial
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapAnchorRadial
