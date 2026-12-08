import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.FairDivision.Necklace.NecklaceFlipWalk
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Combinatorics.FairDivision.Necklace.NecklaceFlipWalk

open _root_.D5.S3.Combinatorics.FairDivision.Necklace.FairCompletions
  (Assignment Fair fibre)
open _root_.D5.S3.Combinatorics.FairDivision.Necklace.NecklaceFlipWalk
  (Bisection complement complement_complement cuts exists_fair_flip_walk flipGraph flip_graph_adj_iff)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

private abbrev Parameters := Σ n : ℕ, Σ k : ℕ, Fin n → Fin k

private abbrev VertexAt (p : Parameters) := Bisection p.2.2 (p.2.1 + 1)

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Parameters VertexAt VertexAt

def actual : Realization signature :=
  realize signature
    (fun _ p A => complement (colour := p.2.2) (r := p.2.1 + 1) A)
    (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ {n k : ℕ} (colour : Fin n → Fin k)
      (_evenFibre : ∀ c, Even (fibre colour c).card),
    ∃ A : Bisection colour (k + 1),
      Nonempty ((flipGraph colour (k + 1)).Walk A (R.readout () ⟨n, ⟨k, colour⟩⟩ A))

private def witnessColour (i : Fin 12) : Fin 2 :=
  if i ∈ ({2, 4, 6, 8, 10, 11} : Assignment 12) then 0 else 1

private def witnessPlus : Assignment 12 := {0, 1, 2, 6, 7, 8}

private def witnessParams : Parameters := ⟨12, ⟨2, witnessColour⟩⟩

private theorem witness_even : ∀ c, Even (fibre witnessColour c).card := by
  have card_eq : ∀ c, (fibre witnessColour c).card = 6 := by decide +kernel
  exact fun c => ⟨3, card_eq c⟩

private def isolated : VertexAt witnessParams :=
  ⟨witnessPlus, by
    change Fair witnessColour witnessPlus
    unfold Fair
    decide +kernel, by
    change cuts witnessPlus ≤ 3
    decide +kernel⟩

private def opposite : VertexAt witnessParams := complement isolated

private theorem isolated_ne_opposite : isolated ≠ opposite := by
  intro h
  have hplus : (0 : Fin 12) ∈ witnessPlus := by decide
  have hminus : (0 : Fin 12) ∉ witnessPlusᶜ := Finset.notMem_compl.mpr hplus
  have hsets : witnessPlus = witnessPlusᶜ := congrArg Subtype.val h
  exact hminus (hsets ▸ hplus)

-- Check the cut budget directly for the two bead positions of each legal exchange.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem exchange_exceeds_budget :
    ∀ i j : Fin 12, witnessColour i = witnessColour j → i ∈ witnessPlus → j ∉ witnessPlus →
      3 < cuts (insert j (witnessPlus.erase i)) := by
  decide +kernel

private theorem isolated_neighbors : (flipGraph witnessColour 3).neighborSet isolated = ∅ := by
  refine Set.not_nonempty_iff_eq_empty.mp ?_
  rintro ⟨B, hB⟩
  obtain ⟨i, j, hcolour, hi, hj, hexchange⟩ := (flip_graph_adj_iff isolated B).mp hB
  have hbudget := B.property.2
  rw [hexchange] at hbudget
  exact (Nat.not_lt_of_ge hbudget) (exchange_exceeds_budget i j hcolour hi hj)

private def rejectedAtWitness (A : VertexAt witnessParams) : VertexAt witnessParams := by
  classical
  exact if A = isolated then opposite else isolated

private def rejected : Realization signature :=
  realize signature
    (fun _ p A => by
      classical
      exact if h : p = witnessParams then
        cast (congrArg VertexAt h.symm) (rejectedAtWitness (cast (congrArg VertexAt h) A))
      else actual.readout () p A)
    (fun e => nomatch e)

private theorem rejected_at_witness (A : VertexAt witnessParams) :
    rejected.readout () witnessParams A = rejectedAtWitness A := by
  simp only [rejected, realize, cast_eq, dite_true]

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have witness : ∃ A : VertexAt witnessParams,
      (flipGraph witnessParams.2.2 (witnessParams.2.1 + 1)).Reachable A
        (rejected.readout () witnessParams A) :=
    h witnessColour witness_even
  obtain ⟨A, walk⟩ := witness
  rw [rejected_at_witness, rejectedAtWitness] at walk
  by_cases heq : A = isolated
  · subst A
    rw [ite_eq_left rfl] at walk
    exact SimpleGraph.not_reachable_of_neighborSet_left_eq_empty isolated_ne_opposite
      isolated_neighbors walk
  · rw [ite_eq_right heq] at walk
    exact SimpleGraph.not_reachable_of_neighborSet_right_eq_empty heq isolated_neighbors walk

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨witnessParams, isolated, opposite, ?_⟩
  change opposite ≠ complement (complement isolated)
  rw [complement_complement]
  exact isolated_ne_opposite.symm

def source_registration : Registration arena (type_of% @exists_fair_flip_walk) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_fair_flip_walk, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_fair_flip_walk) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.FairDivision.Necklace.NecklaceFlipWalk.exists_fair_flip_walk.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.FairDivision.Necklace.NecklaceFlipWalk.source_registration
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
    (fun _ p A => complement (colour := p.2.2) (r := p.2.1 + 1) A)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.FairDivision.Necklace.NecklaceFlipWalk
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      -- Enter the existential predicate and select the terminal vertex of the walk.
      path := #["body", "body", "body", "body", "arg", "body", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.FairDivision.Necklace.NecklaceFlipWalk
