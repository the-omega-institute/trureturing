import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingScaleOrder
import Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness

/-! The scale comparison uses the actual inverse norm of each design at its own scale. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingScaleOrder

open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingScaleOrder
  (three_anchored_optima_strictly_ordered)
open _root_.Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness
  (signature actual zeroReadout designs dependence)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Set

private def orderArena : Arena where
  signature := signature
  Law R := ∀ {s t : ℝ}, 0 < s → s < t → t ≤ 1 →
    ∀ {z w : ℝ × ℝ},
      (0 < z.1 ∧ z.1 < z.2 ∧ z.2 ≤ 1) → (0 < w.1 ∧ w.1 < w.2 ∧ w.2 ≤ 1) →
    let costS := R.readout () s
    let costT := R.readout () t
    let designs : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1}
    IsMinOn costS designs z → IsMinOn costT designs w → z.1 < w.1

private theorem zero_order_rejected : ¬ orderArena.Law zeroReadout := by
  intro h
  let z : ℝ × ℝ := (1 / 2, 1)
  have hz : 0 < z.1 ∧ z.1 < z.2 ∧ z.2 ≤ 1 := by norm_num [z]
  have hmin : IsMinOn (fun _ : ℝ × ℝ => (0 : ℝ)) designs z := by
    intro p hp
    change (0 : ℝ) ≤ 0
    exact le_rfl
  have hbad := h (s := 1 / 2) (t := 1) (by norm_num) (by norm_num) le_rfl
    (z := z) (w := z) hz hz hmin hmin
  exact (lt_irrefl _ hbad)

def orderFamily : Registration orderArena (type_of% @three_anchored_optima_strictly_ordered) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@three_anchored_optima_strictly_ordered, zeroReadout, zero_order_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity orderArena.Law
    actual zeroReadout zero_order_rejected
  dependence := dependence

set_option linter.style.longLine false in
def orderAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@three_anchored_optima_strictly_ordered) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingScaleOrder.three_anchored_optima_strictly_ordered.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingScaleOrder.orderFamily
  realizationSource := none
  generated := false
  arena := .source ⟨orderArena⟩
  objectArena := .source ⟨orderArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source orderArena ⟨orderFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingScaleOrder
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }, {
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingScaleOrder
