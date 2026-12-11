import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeakAnchorCurvatureLimit
import Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedCappedLimit
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Registration for the weak anchor-weight curvature limit with a positive outer weight. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter Topology LeanInformationAudit
open Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedCappedLimit (zero_modulus_max)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
  (depthTriangle depthTriangle_convex transformedCost)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeakAnchorCurvatureLimit
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedCappedLimit
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeakAnchorCurvatureLimit

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => ℝ × (ℝ × (ℝ × ℝ))) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature
    (fun _ _ input => transformedCost input.1 0 input.2.1 input.2.2) (fun e => nomatch e)

private def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def limitArena : Arena where
  signature := signature
  Law model :=
    let readCost := model.readout () ()
    ∀ {γ : ℝ}, 0 < γ →
    let scale := fun ε : ℝ => ε ^ ((5 : ℝ)⁻¹)
    let k := (Real.sqrt 41 - 5) / 4
    let A := (6 - 20 * k + 20 * k ^ 2) / (1 + k ^ 2)
    let B := 6 / (1 + k ^ 2)
    let r₀ := (4 * B / A) ^ ((5 : ℝ)⁻¹)
    ∃ (C : ℝ) (_ : 0 < C) (L : ℝ → ℝ),
      (∀ α > 0, 0 < L α ∧
        IsLeast ((fun p => lineHessian (limitingCost α 0 γ) p.1 p.2) '' capEdgeUnitDirections)
          (L α) ∧
        (∀ p ∈ cappedUnitDirections, p.1.2 < 1 →
          L α < lineHessian (limitingCost α 0 γ) p.1 p.2) ∧
        Tendsto (fun c => c ^ 5 * sSup {m | ConvexOn ℝ (depthTriangle c)
          (fun z => readCost (α, γ, z) - m / 2 * (z.1 ^ 2 + z.2 ^ 2))})
          (𝓝[>] 0) (𝓝 (L α))) ∧
      Tendsto (fun ε => (L (γ * ε) / γ - (7 - Real.sqrt 41)) / scale ε) (𝓝[>] 0) (𝓝 ((5 / 4)
        * A * r₀)) ∧
      ∀ points : ℝ → (ℝ × ℝ) × (ℝ × ℝ),
        (∀ᶠ ε : ℝ in 𝓝[>] 0, points ε ∈ cappedUnitDirections ∧
          lineHessian (limitingCost (γ * ε) 0 γ) (points ε).1 (points ε).2 = L (γ * ε)) →
        Tendsto (fun ε => (points ε).1.1 / scale ε) (𝓝[>] 0) (𝓝 r₀) ∧
        (∀ᶠ ε : ℝ in 𝓝[>] 0, |(points ε).2.2 - k * (points ε).2.1| ≤ C * scale ε)

private theorem limit_zero_rejected : ¬ limitArena.Law zeroReadout := by
  intro h
  obtain ⟨_, _, L, hFixed, _, _⟩ := h (γ := 1) zero_lt_one
  obtain ⟨hPos,_,_,hLimit⟩ := hFixed 1 zero_lt_one
  simp only [zeroReadout, realize] at hLimit
  have hEq : (fun c : ℝ => c ^ 5 * sSup {m | ConvexOn ℝ (depthTriangle c)
      (fun z => 0 - m / 2 * (z.1 ^ 2 + z.2 ^ 2))}) =ᶠ[𝓝[>] 0] (fun _ => 0) := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with c hc
    rw [(zero_modulus_max hc).csSup_eq, mul_zero]
  exact hPos.ne' (tendsto_nhds_unique (hLimit.congr' hEq) tendsto_const_nhds)

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨(), (1, 1, (1 / 4, 1 / 2)), (1, 1, (1 / 3, 1 / 2)), ?_⟩
  change transformedCost 1 0 1 (1 / 4, 1 / 2) ≠ transformedCost 1 0 1 (1 / 3, 1 / 2)
  norm_num [transformedCost]

def weakAnchorFamily : Registration limitArena (type_of% @weak_anchor_curvature_limit) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@weak_anchor_curvature_limit, zeroReadout, limit_zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity limitArena.Law actual
    zeroReadout limit_zero_rejected
  dependence := dependence

set_option linter.style.longLine false in
def weakAnchorAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@weak_anchor_curvature_limit) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeakAnchorCurvatureLimit.weak_anchor_curvature_limit.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeakAnchorCurvatureLimit.weakAnchorFamily
  realizationSource := none
  generated := false
  arena := .source ⟨limitArena⟩
  objectArena := .source ⟨limitArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source limitArena ⟨weakAnchorFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeakAnchorCurvatureLimit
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

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeakAnchorCurvatureLimit
