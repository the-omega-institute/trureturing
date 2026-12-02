import LeanInformationAuditInterface.Contract.Registration
import D5.S3.FiniteGroups.CayleyTables.ChernevCayleyOrder25
import Reg.Support.DependentFamily

/-! The minimum filling size read out at order 25. -/

namespace Reg.D5.S3.FiniteGroups.CayleyTables.ChernevCayleyOrder25

open ChernevCayley
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false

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
  realize signature (fun _ _ n => a n) (fun e => nomatch e)

def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := R.readout () () 25 = 3

private theorem zeroReadout_fails : ¬ arena.Law zeroReadout := by
  decide

private theorem a_one : a 1 = 0 := by
  let P : Filling 1 := ⟨∅, by simp⟩
  have hp : Identifies P := by
    refine ⟨⟨Multiplicative (ZMod 1), inferInstance, ?_⟩, ?_⟩
    · exact ⟨(ZMod.finEquiv 1).toEquiv.trans Multiplicative.ofAdd, by simp [P]⟩
    · intro G H _ _ hG hH
      obtain ⟨eG, _⟩ := hG
      obtain ⟨eH, _⟩ := hH
      let e := eG.symm.trans eH
      let _ : Subsingleton H := eH.symm.injective.subsingleton
      exact ⟨{ e with map_mul' := fun _ _ => Subsingleton.elim _ _ }⟩
  exact Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨P, hp, rfl⟩)

def sourceRegistration : Registration arena (type_of% (@a_order25)) where
  actual := realize signature (fun _ _ n => a n) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨a_order25, zeroReadout, zeroReadout_fails⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨zeroReadout, fun j h => (h (Subsingleton.elim j i)).elim,
        rfl, zeroReadout_fails⟩
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨(), 1, 25, ?_⟩
    change a 1 ≠ a 25
    rw [a_one, a_order25]
    decide

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@a_order25) (Realization signature) Unit Unit := {
  unitName := `ChernevCayley.a_order25.__information_unit
  realizationName :=
    `Reg.D5.S3.FiniteGroups.CayleyTables.ChernevCayleyOrder25.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => a n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.FiniteGroups.CayleyTables.ChernevCayleyOrder25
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
end Reg.D5.S3.FiniteGroups.CayleyTables.ChernevCayleyOrder25
