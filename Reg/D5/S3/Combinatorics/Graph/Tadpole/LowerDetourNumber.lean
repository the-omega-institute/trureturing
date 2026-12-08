import D5.S3.Combinatorics.Graph.Tadpole.LowerDetourNumber
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Mathlib.Data.Finset.BooleanAlgebra

/-! Source-bound readouts for the native tadpole lower number and its retained minimum formula. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.Tadpole.LowerDetourNumber

open LeanInformationAudit
open _root_.AlsinaiAhmed.Tadpole
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)

noncomputable section

-- The tail length is the parameter and the cycle length is the observed input.
private abbrev lowerSignature := signature ℕ (fun _ => ℕ) (fun _ => ℕ)

private def lowerActual : Realization lowerSignature :=
  realize lowerSignature (fun _ n m => lowerNumber m n) (fun e => nomatch e)

private def lowerRejected : Realization lowerSignature :=
  realize lowerSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem maximalOrder_pos {m n k : ℕ} (hk : k ∈ maximalOrders m n) : 0 < k := by
  obtain ⟨S, hS, hcard⟩ := hk
  rw [← hcard]
  exact Finset.card_pos.mpr hS.1.1

private theorem lowerNumber_three_one_ne_zero : lowerNumber 3 1 ≠ 0 :=
  Nat.ne_of_gt (maximalOrder_pos
    (isLeast_maximalOrders_lowerNumber (m := 3) (n := 1) (by decide) (by decide)).1)

private theorem lowerNumber_zero_one : lowerNumber 0 1 = 0 := by
  letI : Subsingleton (Vertex 0 1) := by
    constructor
    intro a b
    rcases a with i | i
    · exact i.elim0
    · rcases b with j | j
      · exact j.elim0
      · exact congrArg Sum.inr (Subsingleton.elim i j)
  have hOrders : maximalOrders 0 1 = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro k hk
    obtain ⟨S, hS, _⟩ := hk
    have hDDD : IsDDD S := hS.1
    exact hDDD.2.1 hDDD.1.eq_univ
  rw [lowerNumber, hOrders, Nat.sInf_empty]

private theorem lowerDependence : ObservationalDependence lowerSignature lowerActual := by
  intro _
  -- The total readout is defined at m = 0 even though the endpoint laws require m ≥ 3.
  refine ⟨1, 3, 0, ?_⟩
  change lowerNumber 3 1 ≠ lowerNumber 0 1
  rw [lowerNumber_zero_one]
  exact lowerNumber_three_one_ne_zero

namespace NativeLeast

private def arena : Arena where
  signature := lowerSignature
  Law R := ∀ {m n : ℕ} (_hm : 3 ≤ m) (_hn : 1 ≤ n),
    IsLeast (maximalOrders m n) (R.readout () n m)

private theorem rejected_law : ¬ arena.Law lowerRejected := by
  intro law
  have hmem : 0 ∈ maximalOrders 3 1 :=
    (law (m := 3) (n := 1) (by decide) (by decide)).1
  exact (Nat.lt_irrefl 0) (maximalOrder_pos hmem)

def family : Registration arena (type_of% (@isLeast_maximalOrders_lowerNumber)) where
  actual := lowerActual
  bridge := Iff.rfl
  variation := ⟨@isLeast_maximalOrders_lowerNumber, lowerRejected, rejected_law⟩
  sensitivity := sensitivity arena.Law lowerActual lowerRejected rejected_law
  dependence := lowerDependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@isLeast_maximalOrders_lowerNumber) (Realization lowerSignature) Unit Unit where
  unitName := `AlsinaiAhmed.Tadpole.isLeast_maximalOrders_lowerNumber.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Tadpole.LowerDetourNumber.NativeLeast.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize lowerSignature (fun _ n m => lowerNumber m n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Tadpole.LowerDetourNumber
    definition := none
    coordinates := #[1]
    readouts := #[{
      -- The last argument of IsLeast is lowerNumber m n.
      path := #["body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end NativeLeast

namespace RetainedMinimum

private def arena : Arena where
  signature := lowerSignature
  Law R := ∀ {m n : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n),
    R.readout () n m = (retainedCandidateOrders m n).min' (retainedCandidateOrders_nonempty hm hn)

private theorem rejected_law : ¬ arena.Law lowerRejected := by
  intro law
  have hzero : 0 = lowerNumber 3 1 :=
    (law (m := 3) (n := 1) (by decide) (by decide)).trans
      (lowerNumber_eq_min (m := 3) (n := 1) (by decide) (by decide)).symm
  exact lowerNumber_three_one_ne_zero hzero.symm

def family : Registration arena (type_of% (@lowerNumber_eq_min)) where
  actual := lowerActual
  bridge := Iff.rfl
  variation := ⟨@lowerNumber_eq_min, lowerRejected, rejected_law⟩
  sensitivity := sensitivity arena.Law lowerActual lowerRejected rejected_law
  dependence := lowerDependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@lowerNumber_eq_min) (Realization lowerSignature) Unit Unit where
  unitName := `AlsinaiAhmed.Tadpole.lowerNumber_eq_min.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Tadpole.LowerDetourNumber.RetainedMinimum.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize lowerSignature (fun _ n m => lowerNumber m n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Tadpole.LowerDetourNumber
    definition := none
    coordinates := #[1]
    readouts := #[{
      -- Select the left side of the minimum equality.
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RetainedMinimum

end

end Reg.D5.S3.Combinatorics.Graph.Tadpole.LowerDetourNumber

namespace Reg.D5.S3.Combinatorics.Graph.Tadpole.LowerDetourNumber.RetainedNonempty

open LeanInformationAudit
open _root_.AlsinaiAhmed.Tadpole
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)

noncomputable section

private abbrev retainedSignature := signature ℕ (fun _ => ℕ) (fun _ => Finset ℕ)

private def retainedActual : Realization retainedSignature :=
  realize retainedSignature (fun _ n m => retainedCandidateOrders m n) (fun e => nomatch e)

private def retainedRejected : Realization retainedSignature :=
  realize retainedSignature (fun _ _ _ => ∅) (fun e => nomatch e)

private def arena : Arena where
  signature := retainedSignature
  Law R := ∀ {m n : ℕ} (_hm : 3 ≤ m) (_hn : 1 ≤ n), (R.readout () n m).Nonempty

private theorem rejected_law : ¬ arena.Law retainedRejected := by
  intro law
  exact Finset.not_nonempty_empty (law (m := 3) (n := 1) (by decide) (by decide))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem retainedDependence : ObservationalDependence retainedSignature retainedActual := by
  intro _
  -- Order 3 separates two admissible cycle lengths in the tail-length-one fiber.
  refine ⟨1, 3, 4, ?_⟩
  change retainedCandidateOrders 3 1 ≠ retainedCandidateOrders 4 1
  intro h
  have hthree : 3 ∉ retainedCandidateOrders 3 1 := by decide +kernel
  have hfour : 3 ∈ retainedCandidateOrders 4 1 := by decide +kernel
  exact hthree (h.symm ▸ hfour)

def family : Registration arena (type_of% (@retainedCandidateOrders_nonempty)) where
  actual := retainedActual
  bridge := Iff.rfl
  variation := ⟨@retainedCandidateOrders_nonempty, retainedRejected, rejected_law⟩
  sensitivity := sensitivity arena.Law retainedActual retainedRejected rejected_law
  dependence := retainedDependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@retainedCandidateOrders_nonempty) (Realization retainedSignature) Unit Unit where
  unitName := `AlsinaiAhmed.Tadpole.retainedCandidateOrders_nonempty.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Tadpole.LowerDetourNumber.RetainedNonempty.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize retainedSignature
    (fun _ n m => retainedCandidateOrders m n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Tadpole.LowerDetourNumber
    definition := none
    coordinates := #[1]
    readouts := #[{
      -- Select the finset argument of Finset.Nonempty. The m binder precedes n,
      -- so stateOperand abstracts m in the selected application with n fixed.
      path := #["body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.Tadpole.LowerDetourNumber.RetainedNonempty
