import D5.S1.Words.Complexity.ThueMorseReducedAbelianRecurrence
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Source-bound observation of reduced abelian complexity by factor length. -/

namespace Reg.D5.S1.Words.Complexity.ThueMorseReducedAbelianRecurrence

open LeanInformationAudit
open _root_.D5.S1.Words.Complexity
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => Nat) (fun _ => Nat)

def actual : Realization signature :=
  realize signature (fun _ _ length => R length) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law family := ∀ n : Nat,
    let state := alternationParity n
    (family.readout () () (4 * n) = if n = 0 then 1
      else family.readout () () (n + 1) + 1 + state.minBit) ∧
    (family.readout () () (4 * n + 2) = if n = 0 then 3
      else family.readout () () (n + 1) + 1 + state.maxBit) ∧
    ((family.readout () () (4 * n + 2) : Int) - family.readout () () (4 * n) =
      if n = 0 then 2 else (state.maxBit : Int) - state.minBit)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hzero : (0 : Nat) = 1 := (h 0).1
  exact Nat.zero_ne_one hzero

def family : Registration arena
    (type_of% @reducedAbelianComplexity_even_recurrence_and_signed_difference) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@reducedAbelianComplexity_even_recurrence_and_signed_difference, rejected,
    rejected_law⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro _
    refine ⟨(), 0, 2, ?_⟩
    change R 0 ≠ R 2
    have hzero : R 0 = 1 :=
      (reducedAbelianComplexity_even_recurrence_and_signed_difference 0).1
    rw [hzero, reducedAbelianComplexity_two]
    decide

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
    (@reducedAbelianComplexity_even_recurrence_and_signed_difference)
    (Realization signature) Unit Unit where
  unitName := Lean.Name.str
    `D5.S1.Words.Complexity.reducedAbelianComplexity_even_recurrence_and_signed_difference
    "__information_unit"
  realizationName := `Reg.D5.S1.Words.Complexity.ThueMorseReducedAbelianRecurrence.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ length => R length) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Words.Complexity.ThueMorseReducedAbelianRecurrence
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S1.Words.Complexity.ThueMorseReducedAbelianRecurrence
