import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Data.List.Permutation
import Reg.Support.SingleDependentReadout
import D5.S3.Combinatorics.Permutation.SemiBaxter.Equinumerosity

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Permutation.SemiBaxter.Equinumerosity

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.Permutation.SemiBaxter
open Insertion (Literal1423)
open AdjacentSwap (avoiding ContainsV2143)
open _root_.D5.S3.Combinatorics.Permutation.SemiBaxter.Equinumerosity (result)

noncomputable section

private theorem card_zero (contains : List ℕ → Prop) (hnil : ¬ contains []) :
    (avoiding contains 0).ncard = 1 := by
  have h : avoiding contains 0 = {[]} := by
    ext p
    change (p.Perm (List.range' 1 0) ∧ ¬ contains p) ↔ p = []
    constructor
    · exact fun h => List.perm_nil.mp h.1
    · rintro rfl
      exact ⟨List.Perm.nil, hnil⟩
  simp [h]

private theorem card_left_zero : (avoiding Literal1423 0).ncard = 1 := by
  apply card_zero
  rintro ⟨a, c, d, hac, hcd, hd, _⟩
  simp at hd

private theorem card_right_zero : (avoiding ContainsV2143 0).ncard = 1 := by
  apply card_zero
  rintro ⟨i, j, k, hij, hjk, hk, _⟩
  simp at hk

private theorem one_lt_card_left_two : 1 < (avoiding Literal1423 2).ncard := by
  classical
  have finite : (avoiding Literal1423 2).Finite := by
    refine ((List.range' 1 2).permutations.toFinset.finite_toSet).subset ?_
    intro p hp
    exact List.mem_toFinset.mpr (List.mem_permutations.mpr hp.1)
  have avoids_short (p : List ℕ) (h : p.length = 2) : ¬ Literal1423 p := by
    rintro ⟨a, c, d, hac, hcd, hd, _⟩
    omega
  have increasing : [1, 2] ∈ avoiding Literal1423 2 := ⟨by decide, avoids_short _ rfl⟩
  have decreasing : [2, 1] ∈ avoiding Literal1423 2 := ⟨by decide, avoids_short _ rfl⟩
  have subset : ({[1, 2], [2, 1]} : Set (List ℕ)) ⊆ avoiding Literal1423 2 := by
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl
    · exact increasing
    · exact decreasing
  have bound := Set.ncard_le_ncard subset finite
  rw [Set.ncard_pair (by decide : ([1, 2] : List ℕ) ≠ [2, 1])] at bound
  exact bound

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ n => (avoiding Literal1423 n).ncard) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ n : ℕ, r.readout () () n = (avoiding ContainsV2143 n).ncard

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h0 : 0 = (avoiding ContainsV2143 0).ncard := h 0
  rw [card_right_zero] at h0
  exact Nat.zero_ne_one h0

def family : Registration arena (type_of% @result) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨result, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨(), 0, 2, ?_⟩
    change (avoiding Literal1423 0).ncard ≠ (avoiding Literal1423 2).ncard
    rw [card_left_zero]
    exact Nat.ne_of_lt one_lt_card_left_two

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@result) (Realization signature) Type Unit where
  unitName :=
    `D5.S3.Combinatorics.Permutation.SemiBaxter.Equinumerosity.result.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.SemiBaxter.Equinumerosity.family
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
    (fun _ _ n => (avoiding Literal1423 n).ncard) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.SemiBaxter.Equinumerosity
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

end

end Reg.D5.S3.Combinatorics.Permutation.SemiBaxter.Equinumerosity
