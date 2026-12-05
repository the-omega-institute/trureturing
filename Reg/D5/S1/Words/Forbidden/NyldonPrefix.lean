import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S1.Words.Forbidden.NyldonPrefix

/-! The two observations of the proposed prefix are forbiddenness and membership
in the family of Proposition 9. -/

namespace Reg.D5.S1.Words.Forbidden.NyldonPrefix

open _root_.D5.S1.Words.Forbidden.NyldonPrefix
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

private abbrev WordReadout : Signature where
  Params := Unit
  State _ := Word
  Role := Bool
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Bool
  Anchor := Empty
  finiteAnchor := inferInstance

private def observe (role : Bool) (p : Word) : Bool := by
  classical
  exact if role then decide (FamilyF p) else decide (ForbiddenPrefix p)

private def actual : Realization WordReadout :=
  realize WordReadout (fun role _ p => observe role p) (fun e => nomatch e)

private def rejected (side : Bool) : Realization WordReadout :=
  realize WordReadout (fun role _ p =>
    if role = side then side else observe role p)
    (fun e => nomatch e)

private abbrev arena : Arena where
  signature := WordReadout
  Law R := ∃ p : Word, p = [1,0,0,0,1,0,0,1,0,1] ∧
    R.readout false () p = true ∧ ¬ R.readout true () p = true

private theorem rejected_law (side : Bool) : ¬ arena.Law (rejected side) := by
  rintro ⟨p, _, hp, hn⟩
  cases side
  · contradiction
  · exact hn rfl

private theorem nyldon_zero : Nyldon [0] := by
  rw [Nyldon]
  refine ⟨by simp, ?_⟩
  rintro ⟨fs, hf, _, hn⟩
  have allEmpty : ∀ x ∈ fs, x = [] := by
    intro x hx
    obtain ⟨hl, _⟩ := hn x hx
    have hzero : x.length = 0 := by simpa using Nat.lt_one_iff.mp hl
    exact List.length_eq_zero_iff.mp hzero
  have flattenEmpty : fs.flatten = [] := by simpa using allEmpty
  rw [flattenEmpty] at hf
  contradiction

private theorem zero_not_forbidden : ¬ ForbiddenPrefix [0] := by
  intro h
  exact h [] nyldon_zero

private theorem zero_zero_in_family : FamilyF [0,0] := by
  refine ⟨[0], [0], [], rfl, nyldon_zero, le_rfl, ?_⟩
  intro u n ns h
  have hn := h.2.2 n (by simp)
  rw [Nyldon] at hn
  exact List.length_pos_iff.mpr hn.1

private theorem witness_observations :
    ForbiddenPrefix [1,0,0,0,1,0,0,1,0,1] ∧
      ¬ FamilyF [1,0,0,0,1,0,0,1,0,1] := by
  obtain ⟨p, rfl, hp, hn⟩ := result
  exact ⟨hp, hn⟩

private theorem bridge : (type_of% (@result)) ↔ arena.Law actual := by
  classical
  simp [actual, realize, observe]

def family : Registration arena (type_of% (@result)) where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp result, rejected false, rejected_law false⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected i, ?_, rfl, rejected_law i⟩
      intro j hj
      funext p x
      simp [actual, rejected, realize, hj]
    · intro i
      exact nomatch i
  dependence := by
    intro i
    cases i
    · refine ⟨(), [1,0,0,0,1,0,0,1,0,1], [0], ?_⟩
      classical
      simp [actual, realize, observe, witness_observations.1, zero_not_forbidden]
    · refine ⟨(), [0,0], [1,0,0,0,1,0,0,1,0,1], ?_⟩
      classical
      simp [actual, realize, observe, zero_zero_in_family, witness_observations.2]

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@_root_.D5.S1.Words.Forbidden.NyldonPrefix.result)
    (Realization WordReadout) Unit Unit where
  unitName := `D5.S1.Words.Forbidden.NyldonPrefix.result.__information_unit
  realizationName := `Reg.D5.S1.Words.Forbidden.NyldonPrefix.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize WordReadout (fun role _ p => observe role p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Words.Forbidden.NyldonPrefix
    definition := none
    coordinates := #[]
    readouts := #[
      { path := #["arg", "body", "arg", "fn", "arg"]
        stateBinder := 0, functionOperand := false, stateOperand := some #["arg"]
        booleanPredicate := true },
      { path := #["arg", "body", "arg", "arg", "arg"]
        stateBinder := 0, functionOperand := false, stateOperand := some #["arg"]
        booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S1.Words.Forbidden.NyldonPrefix
