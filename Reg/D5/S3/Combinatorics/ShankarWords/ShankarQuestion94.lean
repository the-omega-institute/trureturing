import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.ShankarWords.ShankarQuestion94
import Reg.Support.DependentFamily

/-! Audit the exact theorem via the early-twos readout in its literal-cut clause. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.ShankarWords.ActualWordExtremal (IsAdmissible IsLattice Avoids321)
open _root_.D5.S3.Combinatorics.ShankarWords.ShankarQuestion94

namespace Reg.D5.S3.Combinatorics.ShankarWords.ShankarQuestion94

private abbrev signature : Signature where
  Params := ℕ
  State := Words
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature :=
  realize signature (fun _ k w => pathB (tripleDyckEquiv k w)) (fun e => nomatch e)

private def shifted : Realization signature :=
  realize signature (fun _ k w => pathB (tripleDyckEquiv k w) + 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law observation := ∀ (k : ℕ),
    (∀ (w : Words k) (p q : List ℕ), w.val = p ++ 1 :: q → 1 ∉ q →
      observation.readout () k w = p.count 2 ∧
      pathC (tripleDyckEquiv k w) = p.count 3 ∧
      (p.count 2 = 0 → pathR (tripleDyckEquiv k w) = none) ∧
      (∀ u v, p = u ++ 2 :: v → 2 ∉ v →
        pathR (tripleDyckEquiv k w) = some (u.count 1))) ∧
    (∀ (b c : ℕ) (r : Option ℕ), ∃ e : WordFiber k b c r ≃ PathFiber k b c r,
      (∀ w, (e w).val = tripleDyckEquiv k w.val) ∧
      (∀ p, (e.symm p).val = (tripleDyckEquiv k).symm p.val))

private def noEarlyTwo : Words 2 := ⟨[1, 1, 2, 2, 3, 3], by
  unfold IsAdmissible IsLattice Avoids321
  decide +kernel⟩

private def earlyTwo : Words 2 := ⟨[1, 2, 1, 2, 3, 3], by
  unfold IsAdmissible IsLattice Avoids321
  decide +kernel⟩

private theorem noEarlyTwoB : pathB (tripleDyckEquiv 2 noEarlyTwo) = 0 :=
  ((result 2).1 noEarlyTwo [1] [2, 2, 3, 3] rfl (by decide)).1

private theorem earlyTwoB : pathB (tripleDyckEquiv 2 earlyTwo) = 1 :=
  ((result 2).1 earlyTwo [1, 2] [2, 3, 3] rfl (by decide)).1

private theorem shifted_fails : ¬ arena.Law shifted := by
  intro h
  have hB := ((h 2).1 noEarlyTwo [1] [2, 2, 3, 3] rfl (by decide)).1
  change pathB (tripleDyckEquiv 2 noEarlyTwo) + 1 = 0 at hB
  rw [noEarlyTwoB] at hB
  exact (by decide : ¬ 0 + 1 = (0 : ℕ)) hB

def registration : Registration arena (arena.Law actual) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@result, shifted, shifted_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨shifted, ?_, rfl, shifted_fails⟩
      intro j h
      exact (h (Subsingleton.elim _ _)).elim
    · intro i
      exact nomatch i
  dependence := by
    intro i
    refine ⟨2, noEarlyTwo, earlyTwo, ?_⟩
    change pathB (tripleDyckEquiv 2 noEarlyTwo) ≠ pathB (tripleDyckEquiv 2 earlyTwo)
    rw [noEarlyTwoB, earlyTwoB]
    decide

def registrationContract : Contract.Registration.{0,0,1,0,0,0,0,0,0,0,0,0}
    (@result)
    (type_of% (realize signature (fun _ k w => pathB (tripleDyckEquiv k w))
      (fun e => nomatch e))) Unit Unit := {
  unitName := Lean.Name.str
    (Lean.Name.str
      `D5.S3.Combinatorics.ShankarWords.ShankarQuestion94.result
      "Reg.D5.S3.Combinatorics.ShankarWords.ShankarQuestion94/arena")
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.ShankarWords.ShankarQuestion94.registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ k w => pathB (tripleDyckEquiv k w))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.ShankarWords.ShankarQuestion94
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "fn", "arg", "body", "body", "body", "body", "body",
        "fn", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Reg.D5.S3.Combinatorics.ShankarWords.ShankarQuestion94
