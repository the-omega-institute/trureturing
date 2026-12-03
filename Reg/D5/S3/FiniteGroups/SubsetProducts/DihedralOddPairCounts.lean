import LeanInformationAuditInterface.Contract.Registration
import D5.S3.FiniteGroups.SubsetProducts.DihedralOddPairCounts
import Reg.Support.DependentFamily

/-! The number of balanced two-element subsets depends on the rotation order. -/

namespace Reg.D5.S3.FiniteGroups.SubsetProducts.DihedralOddPairCounts

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.FiniteGroups.SubsetProducts.DihedralOddPairCounts
open _root_.D5.S3.FiniteGroups.SubsetProducts.DicyclicSubsetParityRefutation

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

abbrev signature : Signature where
  Params := Unit
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ q => q ^ 2) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (q : ℕ) (hq : Odd q),
    letI : NeZero q := ⟨by rw [Nat.odd_iff] at hq; omega⟩
    (sumDominantCount (DihedralGroup q) 2, differenceDominantCount (DihedralGroup q) 2,
      balancedCount (DihedralGroup q) 2) = (q * (q - 1), 0, R.readout () () q)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hlaw := congrArg (fun t : ℕ × ℕ × ℕ => t.2.2) (h 1 (by decide))
  have hexact := congrArg (fun t : ℕ × ℕ × ℕ => t.2.2) (dihedral_odd_pair_counts 1 (by decide))
  exact (by decide : (1 : ℕ) ≠ 0) (hexact.symm.trans hlaw)

def sourceRegistration : Registration arena (type_of% @dihedral_odd_pair_counts) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨dihedral_odd_pair_counts, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j hj
      exact (hj (Subsingleton.elim j i)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨(), 1, 3, ?_⟩
    exact (by decide : (1 : ℕ) ≠ 9)

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@dihedral_odd_pair_counts) (Realization signature) Unit Unit := {
  unitName := `D5.S3.FiniteGroups.SubsetProducts.DihedralOddPairCounts.dihedral_odd_pair_counts.__information_unit
  realizationName := `Reg.D5.S3.FiniteGroups.SubsetProducts.DihedralOddPairCounts.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ q => q ^ 2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.FiniteGroups.SubsetProducts.DihedralOddPairCounts
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end

end Reg.D5.S3.FiniteGroups.SubsetProducts.DihedralOddPairCounts
