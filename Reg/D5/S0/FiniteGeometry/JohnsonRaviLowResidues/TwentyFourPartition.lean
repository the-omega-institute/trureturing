import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFourPartition
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFourPartition

open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum
open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.TwentyFourToTwentySeven
open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.TwentyFourToTwentySeven.FiberOccupancy
open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open CappedAxes WrappedFibers Finset
open scoped BigOperators Classical
open private wrappedCases partitions from D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFourPartition
attribute [local instance] submoduleFintype

noncomputable section

namespace CapEditBudget

abbrev Params := Σ n : ℕ, Fin 4 → Ambient n

abbrev Complement (p : Params) :=
  ↥(Submodule.exists_isCompl (Submodule.span F (Set.range p.2))).choose

abbrev signature : Signature := Reg.Support.SingleDependentReadout.signature
  Params (fun p => Complement p → ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ charge => ∑ w, charge w) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ charge => (∑ w, charge w) + 1) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ} (B : Finset (Ambient n))
      (f : Fin 4 → Ambient n) (_hf : LinearIndependent F f)
      (cap : ℕ) (_hlo : 14 ≤ cap) (_hhi : cap ≤ 23)
      (_hbasis : ∀ i, B.card - shiftCount B (f i) ≤ cap),
      let H := Submodule.span F (Set.range f)
      let C := majorityRound H B
      let e := (coordinates H).toAddEquiv
      R.readout () ⟨n, f⟩ (fun w => capCost cap (productFiber e (B \ C) w).card) +
        (∑ w, capCost cap (productFiber e (C \ B) w).card) ≤
        ∑ i, (B.card - shiftCount B (f i))

private abbrev basis : Fin 4 → Ambient 4 := Pi.basisFun F (Fin 4)

private theorem basis_independent : LinearIndependent F basis :=
  (Pi.basisFun F (Fin 4)).linearIndependent

private theorem majority_empty (H : Submodule F (Ambient 4)) :
    majorityRound H ∅ = ∅ := by
  simp [majorityRound]

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have bad := @h 4 ∅ basis basis_independent 14 (by decide) (by decide) (by simp)
  simp [majority_empty, rejected, realize, productFiber,
    show capCost 14 0 = 0 by decide +kernel] at bad

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨⟨4, basis⟩, (fun _ => 0), (fun _ => 1), ?_⟩
  change (∑ _ : Complement ⟨4, basis⟩, 0) ≠ ∑ _ : Complement ⟨4, basis⟩, 1
  have hpos : 0 < (univ : Finset (Complement ⟨4, basis⟩)).card :=
    card_pos.mpr ⟨0, mem_univ _⟩
  simpa only [sum_const_zero, sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_one] using hpos.ne

def family : Registration arena (type_of% (@cap_edit_budget)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@cap_edit_budget, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@cap_edit_budget) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.cap_edit_budget.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFourPartition.CapEditBudget.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ charge => ∑ w, charge w) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFourPartition
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms CapEditBudget.family
#print axioms CapEditBudget.registration

end CapEditBudget

private theorem sample_positive : ∀ z ∈ ([19, 19, 19] : List ℕ), 0 < z ∧ z ≤ 40 := by
  simp

private theorem sample_sorted : ([19, 19, 19] : List ℕ).Pairwise (fun x y => y ≤ x) := by
  decide +kernel

private theorem sample_budget : partitionCost 23 [19, 19, 19] + partitionCost 23 [] ≤ 4 * 23 := by
  decide +kernel

private theorem sample_mem : ([19, 19, 19], []) ∈ wrappedCases 23 :=
  wrappedCases_complete (by decide) (by decide) _ _ sample_positive (by simp)
    sample_sorted (by simp) (by decide) sample_budget (by decide)

private theorem empty_not_mem_wrappedCases : (([], []) : List ℕ × List ℕ) ∉ wrappedCases 23 := by
  intro h
  have h' := h
  unfold wrappedCases at h'
  rcases List.mem_flatMap.mp h' with ⟨y, _, hy⟩
  rcases List.mem_flatMap.mp hy with ⟨b, _, hb⟩
  split at hb
  · obtain ⟨a, ha, he⟩ := List.mem_map.mp hb
    have ha' := (List.mem_filter.mp ha).1
    have hea : a = [] := congrArg Prod.fst he
    subst a
    rw [show 57 + y = (56 + y) + 1 by omega] at ha'
    rw [partitions] at ha'
    simp only [Nat.succ_ne_zero, ite_false] at ha'
    split at ha'
    · exact List.not_mem_nil ha'
    · obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp ha'
      split at hj <;> simp at hj
  · exact List.not_mem_nil hb

namespace WrappedCasesComplete

abbrev signature : Signature := Reg.Support.SingleDependentReadout.signature
  (Σ _c : ℕ, List ℕ) (fun _ => List ℕ) (fun _ => Bool)

def actual : Realization signature :=
  realize signature
    (fun _ p a => id (decide ((a, p.2) ∈ wrappedCases p.1)))
    (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => false) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ {c : ℕ} (_hlo : 14 ≤ c) (_hhi : c ≤ 23)
      (a b : List ℕ) (_ha : ∀ z ∈ a, 0 < z ∧ z ≤ 40)
      (_hb : ∀ z ∈ b, 0 < z ∧ z ≤ 40)
      (_hsa : a.Pairwise (fun x y => y ≤ x)) (_hsb : b.Pairwise (fun x y => y ≤ x))
      (_hm : a.sum = 57 + b.sum)
      (_hc : partitionCost c a + partitionCost c b ≤ 4*c)
      (_hspread : topSpread a + topSpread b ≤ 23),
    R.readout () ⟨c, b⟩ a = true

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact Bool.noConfusion (@h 23 (by decide) (by decide) _ _ sample_positive (by simp)
    sample_sorted (by simp) (by decide) sample_budget (by decide))

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨⟨23, []⟩, [19, 19, 19], [], ?_⟩
  change decide (([19, 19, 19], []) ∈ wrappedCases 23) ≠
    decide ((([], []) : List ℕ × List ℕ) ∈ wrappedCases 23)
  have yes : decide (([19, 19, 19], []) ∈ wrappedCases 23) =
      true := decide_eq_true sample_mem
  have no : decide ((([], []) : List ℕ × List ℕ) ∈ wrappedCases 23) =
      false := decide_eq_false empty_not_mem_wrappedCases
  rw [yes, no]
  decide

def family : Registration arena (type_of% (@wrappedCases_complete)) where
  actual := actual
  bridge := by simp only [arena, actual, realize, id_eq, decide_eq_true_eq]
  variation := ⟨by simpa only [arena, actual, realize, id_eq, decide_eq_true_eq]
    using @wrappedCases_complete, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@wrappedCases_complete) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.wrappedCases_complete.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFourPartition.WrappedCasesComplete.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ p a => id (decide ((a, p.2) ∈ wrappedCases p.1)))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFourPartition
    definition := none
    coordinates := #[0, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "fn", "arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms WrappedCasesComplete.family
#print axioms WrappedCasesComplete.registration

end WrappedCasesComplete

namespace WrappedPartitionImplication

abbrev signature : Signature := Reg.Support.SingleDependentReadout.signature
  (Σ _c : ℕ, Σ _a : List ℕ, List ℕ) (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ p h => wrappedPartitionHorizontalCap p.1 h p.2.1 p.2.2)
    (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 3249) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ (c : ℕ) (a b : List ℕ) (h k : ℕ),
    14 ≤ c → c ≤ 23 → (a, b) ∈ wrappedCases c → 4 ≤ h → 1 ≤ k → 28 ≤ h + k →
    let M := a.sum + b.sum
    let totalPairs := a.sum ^ 2 + b.sum ^ 2
    let crossPairs := totalPairs - wrappedPartitionSquares (a ++ b)
    let outsidePerShift := M - max c (topSpread a + topSpread b)
    min (R.readout () ⟨c, a, b⟩ h + min (k * outsidePerShift) crossPairs)
      totalPairs ≤ (M - 24) * (h + k) + 576

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have bad := h 23 [19, 19, 19] [] 4 24 (by decide) (by decide)
    sample_mem (by decide) (by decide) (by decide)
  change min (3249 + min (24 * (57 - max 23 (topSpread [19,19,19] + topSpread [])))
    (57 ^ 2 + 0 ^ 2 - wrappedPartitionSquares ([19,19,19] ++ [])))
      (57 ^ 2 + 0 ^ 2) ≤ (57 - 24) * (4 + 24) + 576 at bad
  exact (by decide +kernel : ¬ _) bad

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨⟨23, [19, 19, 19], []⟩, 4, 5, ?_⟩
  change wrappedPartitionHorizontalCap 23 4 [19, 19, 19] [] ≠
    wrappedPartitionHorizontalCap 23 5 [19, 19, 19] []
  decide +kernel

def family : Registration arena WrappedPartitionImplication24 where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨wrapped_partition_implication24, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@wrapped_partition_implication24) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.wrapped_partition_implication24.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFourPartition.WrappedPartitionImplication.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p h => wrappedPartitionHorizontalCap p.1 h p.2.1 p.2.2)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFourPartition
    definition := some {
      owner := `D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFourPartition
      name := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.WrappedPartitionImplication24
      path := #[] }
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms WrappedPartitionImplication.family
#print axioms WrappedPartitionImplication.registration

end WrappedPartitionImplication

end

end Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFourPartition
