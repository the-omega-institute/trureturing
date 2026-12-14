import D5.S3.Combinatorics.PinwheelCovering.FourPeriodLowerBound
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source readouts of assignments, schedulability, period values, and density. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.PinwheelCovering.FourPeriodLowerBound

open _root_.D5.S3.Combinatorics.PinwheelCovering
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support
open LeanInformationAudit
open Filter Topology
open scoped BigOperators

universe u

namespace eightSlotWindow

abbrev signature : Signature.{u + 1, 0, 0, u, 0} where
  Params := (α : Type u) × (ℤ → Fin 3 ⊕ α)
  State _ := ℤ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Fin 3 ⊕ p.1
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u} := realize signature (fun _ p t => p.2 t)
  (fun e => nomatch e)

def rejected : Realization signature.{u} := realize signature (fun _ _ _ => .inl 0)
  (fun e => nomatch e)

def arena : Arena.{u + 1, 0, 0, u, 0} where
  signature := signature
  Law R := ∀ {α : Type u} (assign : ℤ → Fin 3 ⊕ α) (start : ℤ),
    (∀ ⦃s t : ℤ⦄ (i : Fin 3), start ≤ s → s < t → t < start + 8 →
      assign s = .inl i → assign t = .inl i → ((![2, 3, 5] i : ℕ) : ℤ) ≤ t - s) →
    ∃ t, start ≤ t ∧ t < start + 8 ∧ ∃ a : α, R.readout () ⟨α, assign⟩ t = .inr a

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let assign : ℤ → Fin 3 ⊕ ULift.{u} Unit := fun _ => .inr ⟨()⟩
  obtain ⟨t, _, _, a, ha⟩ := h assign 0 (by
    intro s t i _ _ _ hs _
    cases hs)
  change (Sum.inl 0 : Fin 3 ⊕ ULift.{u} Unit) = .inr a at ha
  cases ha

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro i
  let assign : ℤ → Fin 3 ⊕ ULift.{u} Unit := fun t =>
    if t = 0 then .inl 0 else .inr ⟨()⟩
  refine ⟨⟨ULift.{u} Unit, assign⟩, 0, 1, ?_⟩
  change assign 0 ≠ assign 1
  simp [assign]

def family : Registration arena.{u} (type_of% @eight_slot_window.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨eight_slot_window, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨rejected, fun j h => (h (@Subsingleton.elim Unit _ j i)).elim, rfl, rejected_law⟩
    · intro e
      exact nomatch e
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@eight_slot_window.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Combinatorics.PinwheelCovering.eight_slot_window.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.PinwheelCovering.FourPeriodLowerBound.eightSlotWindow.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.PinwheelCovering.FourPeriodLowerBound
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "arg", "arg", "arg", "body",
        "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end eightSlotWindow

namespace positiveAssignment

abbrev signature := SingleDependentReadout.signature
  (Σ z : ℕ, ℤ → Fin 3 ⊕ Fin z) (fun _ => ℤ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ p t => fourPeriod p.1 (p.2 t)) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ (z : ℕ) (assign : ℤ → Fin 3 ⊕ Fin z),
    (∀ ⦃s t : ℤ⦄, 1 ≤ s → s < t → assign s = assign t →
      (R.readout () ⟨z, assign⟩ s : ℤ) ≤ t - s) → False

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  apply h 0 (fun _ => .inl 0)
  intro s t _ hst _
  change (0 : ℤ) ≤ t - s
  omega

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  let assign (t : ℤ) : Fin 3 ⊕ Fin 0 := if t = 1 then .inl 0 else .inl 1
  refine ⟨⟨0, assign⟩, 1, 2, ?_⟩
  change (2 : ℕ) ≠ 3
  decide

def family : Registration arena (type_of% @four_period_no_positive_assignment) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨four_period_no_positive_assignment, rejected, rejected_law⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law _ _ rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@four_period_no_positive_assignment) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.PinwheelCovering.four_period_no_positive_assignment.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.PinwheelCovering.FourPeriodLowerBound.positiveAssignment.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.PinwheelCovering.FourPeriodLowerBound
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "domain", "body", "body", "body", "body", "body",
        "fn", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end positiveAssignment

namespace schedulability

abbrev signature := SingleDependentReadout.signature ℕ (fun z => Fin 3 ⊕ Fin z → ℕ)
  (fun _ => Bool)

noncomputable def actual : Realization signature := realize signature
  (fun _ _ periods => @decide (Schedulable periods) (Classical.propDecidable _))
  (fun e => nomatch e)

def rejected : Realization signature := realize signature (fun _ _ _ => true) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ z : ℕ, ¬ R.readout () z (fourPeriod z) = true

private theorem rejected_law : ¬ arena.Law rejected := fun h => h 0 rfl

private theorem dependence : ObservationalDependence signature actual := by
  classical
  intro i
  refine ⟨0, fourPeriod 0, fun _ => 1, ?_⟩
  change decide (Schedulable (fourPeriod 0)) ≠ decide (Schedulable (fun _ => 1))
  have hunit : Schedulable (fun _ : Fin 3 ⊕ Fin 0 => 1) := by
    refine ⟨fun _ => .inl 0, ?_⟩
    intro s t hst _
    change (1 : ℤ) ≤ t - s
    omega
  simp [four_period_nonschedulable, hunit]

noncomputable def family : Registration arena (type_of% @four_period_nonschedulable) where
  actual := actual
  bridge := by
    classical
    change (∀ z, ¬ Schedulable (fourPeriod z)) ↔
      (∀ z, ¬ decide (Schedulable (fourPeriod z)) = true)
    simp
  variation := ⟨by
    classical
    intro z
    change ¬ decide (Schedulable (fourPeriod z)) = true
    simp [four_period_nonschedulable], rejected, rejected_law⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law _ _ rejected_law
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@four_period_nonschedulable) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.PinwheelCovering.four_period_nonschedulable.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.PinwheelCovering.FourPeriodLowerBound.schedulability.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.PinwheelCovering.FourPeriodLowerBound
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end schedulability

namespace periodValues

abbrev signature := SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => Finset ℕ)

def actual : Realization signature := realize signature
  (fun _ _ z => Finset.univ.image (fourPeriod z)) (fun e => nomatch e)

def rejected : Realization signature := realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ {z : ℕ}, 0 < z → R.readout () () z = {2, 3, 5, 8 * z + 1}

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hbad := @h 1 (by decide)
  change (∅ : Finset ℕ) = {2, 3, 5, 9} at hbad
  exact (by decide : (∅ : Finset ℕ) ≠ {2, 3, 5, 9}) hbad

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 1, 2, ?_⟩
  change Finset.univ.image (fourPeriod 1) ≠ Finset.univ.image (fourPeriod 2)
  rw [four_period_values (z := 1) (by decide), four_period_values (z := 2) (by decide)]
  decide

def family : Registration arena (type_of% @four_period_values) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨four_period_values, rejected, rejected_law⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law _ _ rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@four_period_values) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.PinwheelCovering.four_period_values.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.PinwheelCovering.FourPeriodLowerBound.periodValues.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.PinwheelCovering.FourPeriodLowerBound
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end periodValues

namespace densityGap

abbrev signature := SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℚ)

def actual : Realization signature := realize signature
  (fun _ _ z => fourPeriodDensity z) (fun e => nomatch e)

def rejected : Realization signature := realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ z : ℕ, R.readout () () z = 139 / 120 - 1 / (8 * (8 * (z : ℚ) + 1))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hbad := h 0
  change (0 : ℚ) = 139 / 120 - 1 / (8 * (8 * ((0 : ℕ) : ℚ) + 1)) at hbad
  norm_num at hbad

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 1, 2, ?_⟩
  change fourPeriodDensity 1 ≠ fourPeriodDensity 2
  rw [four_period_density_gap 1, four_period_density_gap 2]
  norm_num

def family : Registration arena (type_of% @four_period_density_gap) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨four_period_density_gap, rejected, rejected_law⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law _ _ rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@four_period_density_gap) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.PinwheelCovering.four_period_density_gap.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.PinwheelCovering.FourPeriodLowerBound.densityGap.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.PinwheelCovering.FourPeriodLowerBound
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end densityGap

namespace densityLimit

open densityGap (signature actual dependence)

def rejected : Realization signature := realize signature (fun _ _ _ => 2) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := (∀ z : ℕ, R.readout () () z < 139 / 120) ∧
    Tendsto (fun z : ℕ => R.readout () () z) atTop (𝓝 (139 / 120 : ℚ))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hbad : (2 : ℚ) < 139 / 120 := h.1 0
  norm_num at hbad

def family : Registration arena (type_of% @four_period_density_from_below) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨four_period_density_from_below, rejected, rejected_law⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law _ _ rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@four_period_density_from_below) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.PinwheelCovering.four_period_density_from_below.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.PinwheelCovering.FourPeriodLowerBound.densityLimit.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.PinwheelCovering.FourPeriodLowerBound
    definition := none
    coordinates := #[]
    readouts := #[
      { path := #["fn", "arg", "body", "fn", "arg"]
        stateBinder := 0
        functionOperand := false
        stateOperand := none
        booleanPredicate := false },
      { path := #["arg", "fn", "fn", "arg", "body"]
        stateBinder := 0
        functionOperand := false
        stateOperand := none
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end densityLimit

end Reg.D5.S3.Combinatorics.PinwheelCovering.FourPeriodLowerBound
