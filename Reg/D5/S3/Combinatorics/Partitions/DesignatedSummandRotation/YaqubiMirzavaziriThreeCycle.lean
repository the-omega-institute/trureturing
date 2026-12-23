import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Partitions.DesignatedSummandRotation.YaqubiMirzavaziriThreeCycle
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Combinatorics.Partitions.DesignatedSummandRotation.YaqubiMirzavaziriThreeCycle

open _root_.D5.S3.Combinatorics.Partitions.DesignatedSummands (MarkedPartition MarkedTuple)
open _root_.D5.S3.Combinatorics.Partitions.DesignatedSummandRotation.YaqubiMirzavaziriThreeCycle
  (result rotate statistic)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

private abbrev Parameters := Σ _ : ℕ, ℕ

private abbrev Fiber (p : Parameters) :=
  MarkedTuple (3 * p.1 + 1) (3 * p.2 + 2)

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Parameters Fiber (fun _ => ZMod 3)

def actual : Realization signature :=
  realize signature (fun _ p x => (statistic (j := p.1) (N := 3 * p.2 + 2) x : ZMod 3))
    (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature
    (fun _ p x => (statistic (j := p.1) (N := 3 * p.2 + 2)
      (rotate (j := p.1) (N := 3 * p.2 + 2) x) : ZMod 3))
    (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ j n : ℕ,
    (∀ x : MarkedTuple (3 * j + 1) (3 * n + 2), rotate (rotate (rotate x)) = x) ∧
    (∀ x : MarkedTuple (3 * j + 1) (3 * n + 2),
      (statistic (rotate x) : ZMod 3) = R.readout () ⟨j, n⟩ x + 1) ∧
    ∀ a b : ZMod 3,
      Fintype.card {x : MarkedTuple (3 * j + 1) (3 * n + 2) // (statistic x : ZMod 3) = a} =
      Fintype.card {x : MarkedTuple (3 * j + 1) (3 * n + 2) // (statistic x : ZMod 3) = b}

private def markedTwo : MarkedPartition 2 := by
  let p : Nat.Partition 2 := Nat.Partition.indiscrete 2
  refine ⟨p, fun i => ⟨0, ?_⟩⟩
  exact Multiset.count_pos.mpr (Multiset.mem_toFinset.mp i.property)

private def xAtZero : MarkedTuple 1 2 := by
  let degrees : ℕ →₀ ℕ := Finsupp.single 0 2
  have hdegrees : degrees ∈ (Finset.range 1).finsuppAntidiag 2 := by
    refine Finset.mem_finsuppAntidiag.mpr ⟨?_, ?_⟩
    · simp only [Finset.range_one, Finset.sum_singleton, degrees, Finsupp.single_eq_same]
    · rw [Finset.range_one]
      exact Finsupp.support_single_subset
  refine ⟨⟨degrees, hdegrees⟩, fun i => ?_⟩
  have hi : i.val = 0 := by
    simpa only [Finset.range_one, Finset.mem_singleton] using i.property
  change MarkedPartition (Finsupp.single 0 (2 : ℕ) i.val)
  rw [hi, Finsupp.single_eq_same]
  exact markedTwo

private theorem residue_ne_add_one (z : ZMod 3) : z ≠ z + 1 := by
  intro h
  exact (by decide : (0 : ZMod 3) ≠ 1) (add_left_cancel ((add_zero z).trans h))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hzero := (h 0 0).2.1 xAtZero
  let z : ZMod 3 := statistic (rotate (j := 0) (N := 2) xAtZero)
  change z = z + 1 at hzero
  exact residue_ne_add_one z hzero

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨⟨0, 0⟩, xAtZero, rotate (j := 0) (N := 2) xAtZero, ?_⟩
  change (statistic (j := 0) (N := 2) xAtZero : ZMod 3) ≠
    (statistic (j := 0) (N := 2) (rotate (j := 0) (N := 2) xAtZero) : ZMod 3)
  intro h
  exact residue_ne_add_one _ (h.trans ((result 0 0).2.1 xAtZero))

def source_registration : Registration arena (type_of% @result) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨result, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@result) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Partitions.DesignatedSummandRotation.YaqubiMirzavaziriThreeCycle.result.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Partitions.DesignatedSummandRotation.YaqubiMirzavaziriThreeCycle.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ p x => (statistic (j := p.1) (N := 3 * p.2 + 2) x : ZMod 3))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Partitions.DesignatedSummandRotation.YaqubiMirzavaziriThreeCycle
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      -- Enter the middle conjunct and its state binder, then select the left operand of the RHS sum.
      path := #["body", "body", "arg", "fn", "arg", "body", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Partitions.DesignatedSummandRotation.YaqubiMirzavaziriThreeCycle
