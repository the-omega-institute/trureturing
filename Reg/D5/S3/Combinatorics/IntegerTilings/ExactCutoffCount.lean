import D5.S3.Combinatorics.IntegerTilings.ExactCutoffCount
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

namespace Reg.D5.S3.Combinatorics.IntegerTilings.ExactCutoffCount

open BKT Finset ExactSignatureCount
open _root_.D5.S3.Combinatorics.IntegerTilings.PowerOfTwoTile (Tiles)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open scoped BigOperators
open Classical LeanInformationAudit

noncomputable section

private abbrev countSignature : Signature where
  Params := Unit
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℤ
  Anchor := Empty
  finiteAnchor := inferInstance

private abbrev observed (n : ℕ) : ℤ :=
  ((((powers (range (n + 1))).powerset.filter fun S ↦ S.Nonempty ∧ Tiles S).card) : ℤ)

private abbrev rhs (n : ℕ) : ℤ :=
  (n + 1 : ℤ) + ((n + 1).choose 2 : ℤ) +
    ∑ k ∈ oddSizes n, ∑ F ∈ (((range (n + 1)).erase 0).image (powerDepth k)).powerset.filter
      (fun F ↦ F.Nonempty ∧ accepted k F),
      multiplicity (bktLabel (powerDepth k)) (range (n + 1)) k F

private def actual : Realization countSignature :=
  realize countSignature (fun _ _ n => observed n) (fun e => nomatch e)

private def rejected : Realization countSignature :=
  realize countSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := countSignature
  Law r := ∀ n : ℕ, r.readout () () n = rhs n

private theorem oddSizes_zero : oddSizes 0 = ∅ := by decide
private theorem oddSizes_one : oddSizes 1 = ∅ := by decide

private theorem rhs_zero : rhs 0 = 1 := by norm_num [rhs, oddSizes_zero]
private theorem rhs_one : rhs 1 = 3 := by norm_num [rhs, oddSizes_one]

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hzero := h 0
  change (0 : ℤ) = rhs 0 at hzero
  rw [rhs_zero] at hzero
  omega

def family : Registration arena (type_of% @BKT.exact_cutoff_count) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨exact_cutoff_count, rejected, rejected_law⟩
  sensitivity := by
    refine ⟨?_, fun e => nomatch e⟩
    intro i
    refine ⟨rejected, ?_, ?_, rejected_law⟩
    · intro j hj
      exact (hj (Subsingleton.elim j i)).elim
    · funext e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨(), 0, 1, ?_⟩
    change observed 0 ≠ observed 1
    have hzero : observed 0 = 1 := (exact_cutoff_count 0).trans rhs_zero
    have hone : observed 1 = 3 := (exact_cutoff_count 1).trans rhs_one
    rw [hzero, hone]
    decide

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@BKT.exact_cutoff_count) (Realization countSignature) Unit Unit where
  unitName := `BKT.exact_cutoff_count.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.IntegerTilings.ExactCutoffCount.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize countSignature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.IntegerTilings.ExactCutoffCount
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false
    }]
  }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.IntegerTilings.ExactCutoffCount
