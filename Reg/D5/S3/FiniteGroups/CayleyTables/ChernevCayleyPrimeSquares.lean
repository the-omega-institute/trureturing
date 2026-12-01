import LeanInformationAuditInterface.Contract.Registration
import D5.S3.FiniteGroups.CayleyTables.ChernevCayleyPrimeSquares
import Reg.Support.DependentFamily

/-! Readouts of the minimum identifying filling size at prime-square orders. -/

namespace Reg.D5.S3.FiniteGroups.CayleyTables.ChernevCayleyPrimeSquares

open ChernevCayley
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

private abbrev signature : Signature where
  Params := Unit
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature :=
  realize signature (fun _ _ n => a n) (fun e => nomatch e)

private def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)


private abbrev order49Arena : Arena where
  signature := signature
  Law R := R.readout () () 49 = 3

private theorem order49_zero_fails : ¬ order49Arena.Law zeroReadout := by
  decide

def order49Source : Registration order49Arena (type_of% (@a_order49)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨a_order49, zeroReadout, order49_zero_fails⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨zeroReadout, fun j h => (h (Subsingleton.elim j i)).elim,
        rfl, order49_zero_fails⟩
    · intro e
      exact nomatch e
  dependence := by
    intro _
    refine ⟨(), 121, 289, ?_⟩
    change a 121 ≠ a 289
    rw [a_order121, a_order289]
    decide

def order49Registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@a_order49) (Realization signature) Unit Unit := {
  unitName := `ChernevCayley.a_order49.__information_unit
  realizationName :=
    `Reg.D5.S3.FiniteGroups.CayleyTables.ChernevCayleyPrimeSquares.order49Source
  realizationSource := none
  generated := false
  arena := .source ⟨order49Arena⟩
  objectArena := .source ⟨order49Arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source order49Arena ⟨order49Source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => a n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.FiniteGroups.CayleyTables.ChernevCayleyPrimeSquares
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

private abbrev order121Arena : Arena where
  signature := signature
  Law R := R.readout () () 121 = 4

private theorem order121_zero_fails : ¬ order121Arena.Law zeroReadout := by
  decide

def order121Source : Registration order121Arena (type_of% (@a_order121)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨a_order121, zeroReadout, order121_zero_fails⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨zeroReadout, fun j h => (h (Subsingleton.elim j i)).elim,
        rfl, order121_zero_fails⟩
    · intro e
      exact nomatch e
  dependence := by
    intro _
    refine ⟨(), 49, 289, ?_⟩
    change a 49 ≠ a 289
    rw [a_order49, a_order289]
    decide

def order121Registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@a_order121) (Realization signature) Unit Unit := {
  unitName := `ChernevCayley.a_order121.__information_unit
  realizationName :=
    `Reg.D5.S3.FiniteGroups.CayleyTables.ChernevCayleyPrimeSquares.order121Source
  realizationSource := none
  generated := false
  arena := .source ⟨order121Arena⟩
  objectArena := .source ⟨order121Arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source order121Arena ⟨order121Source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => a n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.FiniteGroups.CayleyTables.ChernevCayleyPrimeSquares
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

private abbrev order289Arena : Arena where
  signature := signature
  Law R := R.readout () () 289 = 5

private theorem order289_zero_fails : ¬ order289Arena.Law zeroReadout := by
  decide

def order289Source : Registration order289Arena (type_of% (@a_order289)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨a_order289, zeroReadout, order289_zero_fails⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨zeroReadout, fun j h => (h (Subsingleton.elim j i)).elim,
        rfl, order289_zero_fails⟩
    · intro e
      exact nomatch e
  dependence := by
    intro _
    refine ⟨(), 49, 121, ?_⟩
    change a 49 ≠ a 121
    rw [a_order49, a_order121]
    decide

def order289Registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@a_order289) (Realization signature) Unit Unit := {
  unitName := `ChernevCayley.a_order289.__information_unit
  realizationName :=
    `Reg.D5.S3.FiniteGroups.CayleyTables.ChernevCayleyPrimeSquares.order289Source
  realizationSource := none
  generated := false
  arena := .source ⟨order289Arena⟩
  objectArena := .source ⟨order289Arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source order289Arena ⟨order289Source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => a n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.FiniteGroups.CayleyTables.ChernevCayleyPrimeSquares
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end
end Reg.D5.S3.FiniteGroups.CayleyTables.ChernevCayleyPrimeSquares
