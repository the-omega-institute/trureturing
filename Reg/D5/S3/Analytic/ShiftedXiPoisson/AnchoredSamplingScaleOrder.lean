import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingScaleOrder
import Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness

/-! Each of the two scale-dependent cost functions has its own observation role. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingScaleOrder

open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingScaleOrder
  (three_anchored_optima_strictly_ordered)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredOptimalSampling
  (optimal_three_anchored_ratios)
open _root_.Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness
  (actual designs dependence)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Set

private abbrev orderSignature : Signature where
  Params := Σ _ : ℝ, ℝ
  State _ := ℝ × ℝ
  Role := Bool
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private def orderActual : Realization orderSignature :=
  realize orderSignature
    (fun i p => actual.readout () (if i then p.2 else p.1)) (fun e => nomatch e)

private def orderArena : Arena where
  signature := orderSignature
  Law R := ∀ {s t : ℝ}, 0 < s → s < t → t ≤ 1 →
    ∀ {z w : ℝ × ℝ},
      (0 < z.1 ∧ z.1 < z.2 ∧ z.2 ≤ 1) → (0 < w.1 ∧ w.1 < w.2 ∧ w.2 ≤ 1) →
    let costS := R.readout false ⟨s, t⟩
    let costT := R.readout true ⟨s, t⟩
    let designs : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1}
    IsMinOn costS designs z → IsMinOn costT designs w → z.1 < w.1

private def flattenRole (i : Bool) : Realization orderSignature :=
  realize orderSignature (fun j p z => if i = j then 0 else orderActual.readout j p z)
    (fun e => nomatch e)

private theorem flattenRole_rejected (i : Bool) : ¬ orderArena.Law (flattenRole i) := by
  intro h
  have hminExists (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
      ∃ z ∈ designs, IsMinOn (actual.readout () t) designs z :=
    (optimal_three_anchored_ratios ht).1
  have hflat {z : ℝ × ℝ} : IsMinOn (fun _ => (0 : ℝ)) designs z :=
    by
      intro p hp
      change (0 : ℝ) ≤ 0
      exact le_rfl
  cases i with
  | false =>
    obtain ⟨z, hz, hmin⟩ := hminExists 1 (by norm_num)
    exact (lt_irrefl z.1)
      (h (s := 1 / 2) (t := 1) (by norm_num) (by norm_num) le_rfl hz hz hflat hmin)
  | true =>
    obtain ⟨z, hz, hmin⟩ := hminExists (1 / 2) (by norm_num)
    exact (lt_irrefl z.1)
      (h (s := 1 / 2) (t := 1) (by norm_num) (by norm_num) le_rfl hz hz hmin hflat)

private theorem orderDependence : ObservationalDependence orderSignature orderActual := by
  intro i
  obtain ⟨t, z, w, h⟩ := dependence ()
  refine ⟨⟨t, t⟩, z, w, ?_⟩
  cases i <;> exact h

def orderFamily : Registration orderArena (type_of% @three_anchored_optima_strictly_ordered) where
  actual := orderActual
  bridge := Iff.rfl
  variation := ⟨@three_anchored_optima_strictly_ordered, flattenRole false,
    flattenRole_rejected false⟩
  sensitivity := ⟨fun i => ⟨flattenRole i, (by
    intro j hj
    funext p z
    cases i <;> cases j <;> first
    | exact (hj rfl).elim
    | simp [flattenRole, realize]), rfl, flattenRole_rejected i⟩, fun e => nomatch e⟩
  dependence := orderDependence

set_option linter.style.longLine false in
def orderAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@three_anchored_optima_strictly_ordered) (Realization orderSignature) Unit Unit where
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
  readout := some (realize orderSignature orderActual.readout orderActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingScaleOrder
    definition := none
    coordinates := #[0, 1]
    -- Bool is enumerated as true, false, so the cost at t comes first.
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }, {
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingScaleOrder
