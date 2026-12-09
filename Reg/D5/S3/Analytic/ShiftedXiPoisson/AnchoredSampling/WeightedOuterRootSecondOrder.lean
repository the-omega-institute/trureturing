import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedOuterRootSecondOrder
import Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionQuadratic
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The second-order displacement depends on the original weighted scale-one cost. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedOuterRootSecondOrder

open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedOuterRootSecondOrder
  (weighted_outer_root_second_order)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionQuadratic
  (scaleOneInnerCost scaleOneInnerCost_pos)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness (legalRatios)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open WeightedTransitionQuadratic
  (quadraticSignature quadraticActual quadraticZero quadratic_dependence)
open Filter LeanInformationAudit Set
open scoped Topology

private def outerRootArena : Arena where
  signature := quadraticSignature
  Law R := ∀ {α β : ℝ}, 0 < α → 0 < β → ∀ opt : ℝ → ℝ × ℝ,
    (∀ δ ∈ Icc (0 : ℝ) α, opt δ ∈ legalRatios ∧
      IsMinOn (R.readout () ⟨α, β, δ⟩) legalRatios (opt δ)) →
    let x := (opt 0).1
    let s := 1 - x
    let D := 4 * scaleOneInnerCost α β x + α * (2 - x)
    let C := s / D
    let E := 2 * s * (2 * s + 1) / D ^ 2
    0 < E ∧ Tendsto (fun δ => (√(1 - (opt δ).2) - C * δ) / δ ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 E)

private theorem zero_readout_rejected : ¬ outerRootArena.Law quadraticZero := by
  intro h
  let boundaryDesign : ℝ × ℝ := (1 / 2, 1)
  have hmem : boundaryDesign ∈ legalRatios := by norm_num [boundaryDesign, legalRatios]
  obtain ⟨hE, hlim⟩ := h (α := 1) (β := 1) (by norm_num) (by norm_num)
    (fun _ => boundaryDesign)
    (fun _ _ => ⟨hmem, fun _ _ => by
      change (0 : ℝ) ≤ 0
      exact le_rfl⟩)
  let x := boundaryDesign.1
  let D := 4 * scaleOneInnerCost 1 1 x + 1 * (2 - x)
  let C := (1 - x) / D
  have hx : x < 1 := hmem.2.1.trans_le hmem.2.2
  have hA := scaleOneInnerCost_pos (α := 1) (β := 1) zero_le_one zero_lt_one hmem.1 hx
  have hD : 0 < D := by dsimp only [D]; linarith
  have hC : 0 ≤ C := (div_pos (sub_pos.mpr hx) hD).le
  have hnonpos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (√(1 - boundaryDesign.2) - C * δ) / δ ^ 2 ≤ 0 := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with δ hδ
    have hδpos : 0 < δ := hδ
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg δ)
    simpa only [boundaryDesign, sub_self, Real.sqrt_zero, zero_sub, neg_nonpos] using
      mul_nonneg hC hδpos.le
  exact hE.not_ge (le_of_tendsto hlim hnonpos)

def outerRootFamily : Registration outerRootArena (type_of% @weighted_outer_root_second_order) where
  actual := quadraticActual
  bridge := Iff.rfl
  variation := ⟨@weighted_outer_root_second_order, quadraticZero, zero_readout_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    outerRootArena.Law quadraticActual quadraticZero zero_readout_rejected
  dependence := quadratic_dependence

set_option linter.style.longLine false in
def outerRootAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@weighted_outer_root_second_order) (Realization quadraticSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedOuterRootSecondOrder.weighted_outer_root_second_order.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedOuterRootSecondOrder.outerRootFamily
  realizationSource := none
  generated := false
  arena := .source ⟨outerRootArena⟩
  objectArena := .source ⟨outerRootArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source outerRootArena ⟨outerRootFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize quadraticSignature quadraticActual.readout quadraticActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedOuterRootSecondOrder
    definition := none
    coordinates := #[0, 1, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "domain", "body", "body",
        "arg", "fn", "fn", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedOuterRootSecondOrder
