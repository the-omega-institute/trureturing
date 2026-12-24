import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Combinatorics.Compositions.ElizaldeDeutsch.Formula

/-! The coefficient as an observation of degree at fixed composition size. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Compositions.ElizaldeDeutsch.Formula

open _root_.D5.S3.Combinatorics.Compositions.ElizaldeDeutsch
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open scoped BigOperators

noncomputable section

abbrev signature :=
  Reg.Support.SingleDependentReadout.signature Nat (fun _ => Nat) (fun _ => Nat)

def actual : Realization signature :=
  realize signature (fun _ n k => (unimodalFiber n k).card) (fun e => nomatch e)

def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ (n k : Nat),
    r.readout () n k =
      (∑ a ∈ Finset.range (n + 1),
        if 0 < a then PairChains.pairCoeff a a (n - a) k else 0) +
      (∑ a ∈ Finset.range (n + 1),
        if 0 < a ∧ a + a ≤ n then
          PairChains.pairCoeff a a (n - (a + a)) k else 0) +
      2 * increasingCoeff n k

private theorem size_one_degree_zero_pos : 0 < (unimodalFiber 1 0).card := by
  classical
  apply Finset.card_pos.mpr
  refine ⟨[1], ?_⟩
  simp only [unimodalFiber, Finset.mem_filter]
  refine ⟨Finiteness.mem_positiveLists.mpr ⟨rfl, by simp, by decide⟩, ?_, by decide⟩
  exact ⟨[], 1, [], rfl, List.sortedLE_cons.mpr ⟨by simp, List.sortedLE_nil⟩,
    List.sortedGE_cons.mpr ⟨by simp, List.sortedGE_nil⟩⟩

private theorem erased_law : ¬ arena.Law erased := by
  intro law
  have zero : (unimodalFiber 1 0).card = 0 :=
    (card_unimodalFiber_formula 1 0).trans (law 1 0).symm
  exact (Nat.ne_of_gt size_one_degree_zero_pos) zero

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨1, 0, 1, ?_⟩
  change (unimodalFiber 1 0).card ≠ (unimodalFiber 1 1).card
  have degreeOneEmpty : unimodalFiber 1 1 = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro l hl
    exact (by decide : ¬ 3 * (1 : Nat) ≤ 1) (unimodalFiber_degree_support hl)
  rw [Finset.card_eq_zero.mpr degreeOneEmpty]
  exact Nat.ne_of_gt size_one_degree_zero_pos

def sourceRegistration : Registration arena (type_of% @card_unimodalFiber_formula) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@card_unimodalFiber_formula, erased, erased_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased
    erased_law
  dependence := dependence

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@card_unimodalFiber_formula) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Compositions.ElizaldeDeutsch.card_unimodalFiber_formula.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Compositions.ElizaldeDeutsch.Formula.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ n k => (unimodalFiber n k).card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Compositions.ElizaldeDeutsch.Formula
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Compositions.ElizaldeDeutsch.Formula
