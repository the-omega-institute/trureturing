import D5.S3.Combinatorics.Graph.CycleSystems.BookTrees
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.CycleSystems.BookTrees

open _root_.D5.S3.Combinatorics.Graph.CorryCycleSystems
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (sensitivity)
open LeanInformationAudit

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ _ n => cycleSystemCount (bookOn n)) (fun e => nomatch e)

private def constantZero : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ}, 3 ≤ n → R.readout () () n = (n - 1) ^ (n - 3)

private theorem constantZero_invalid : ¬ arena.Law constantZero := by
  intro h
  have hz := @h 3 (by decide)
  change (0 : ℕ) = 1 at hz
  exact Nat.noConfusion hz

noncomputable def evidence : Registration arena (type_of% (@book_count_exact)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@book_count_exact, constantZero, constantZero_invalid⟩
  sensitivity := sensitivity arena.Law actual constantZero constantZero_invalid
  dependence := by
    intro role
    cases role
    refine ⟨(), 3, 4, ?_⟩
    change cycleSystemCount (bookOn 3) ≠ cycleSystemCount (bookOn 4)
    rw [book_count_exact (by decide : 3 ≤ 3), book_count_exact (by decide : 3 ≤ 4)]
    decide

noncomputable def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@book_count_exact) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.CorryCycleSystems.book_count_exact.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.CycleSystems.BookTrees.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => cycleSystemCount (bookOn n)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.CycleSystems.BookTrees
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

end Reg.D5.S3.Combinatorics.Graph.CycleSystems.BookTrees
