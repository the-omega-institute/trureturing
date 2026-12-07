import LeanInformationAuditInterface.Contract.Registration
import D5.S1.Recurrence.PerrinEvenSquare
import Reg.Support.SingleDependentReadout

/-! Source-bound audit for square exclusion at even Perrin indices. -/

namespace Reg.D5.S1.Recurrence.PerrinEvenSquare

open _root_.D5.S1.Recurrence.PerrinEvenSquare
open _root_.D5.S1.Recurrence.PerrinTrace
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℤ)

def actual : Realization signature :=
  realize signature (fun _ _ n => perrin (2 * n)) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 4) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (n : ℕ) (z : ℤ), 2 ≤ z → R.readout () () n ≠ z ^ 2

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact h 0 2 (by decide) rfl

def family : Registration arena (type_of% @perrin_even_ne_square) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨perrin_even_ne_square, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨(), 0, 1, ?_⟩
    change perrin 0 ≠ perrin 2
    decide

def audit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@perrin_even_ne_square) (Realization signature) Type Unit where
  unitName := `Reg.D5.S1.Recurrence.PerrinEvenSquare.auditUnit
  realizationName := `Reg.D5.S1.Recurrence.PerrinEvenSquare.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => perrin (2 * n)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Recurrence.PerrinEvenSquare
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S1.Recurrence.PerrinEvenSquare
