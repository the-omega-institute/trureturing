import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S0.Automata.TerminalTree

/-! Observe language recognition, the comparison on input trees and strict inclusion. -/

namespace Reg.D5.S0.Automata.TerminalTree

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S0.Automata.TerminalTree
open Classical

noncomputable section

private theorem empty_rec : Recognizable (fun _ => False) := by
  refine ⟨Bool, inferInstance, compareRules true, ∅, ?_⟩
  intro t
  simp

private theorem comparison_nonregular : ¬ Recognizable language :=
  not_recognizable_of_comparison language accepts_comparison

namespace One

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => Input → Prop) (fun _ => Bool)

def actual : Realization signature :=
  realize signature (fun _ _ x => decide (Recognizable x)) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => false) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ L : Input → Prop, WithComponents Unit L ↔ R.readout () () L = true

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact Bool.false_ne_true ((h (fun _ => False)).mp ((one_iff_recognizable _).mpr empty_rec))

def evidence : Registration arena (type_of% (@one_iff_recognizable)) where
  actual := actual
  bridge := by simp [arena, actual, realize]
  variation := ⟨by simpa [arena, actual, realize] using @one_iff_recognizable, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨(), (fun _ => False), language, ?_⟩
    simp [actual, realize, empty_rec, comparison_nonregular]

def registration : LeanInformationAudit.Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@one_iff_recognizable) (Realization signature) Unit True where
  unitName := `D5.S0.Automata.TerminalTree.one_iff_recognizable.__information_unit
  realizationName := `Reg.D5.S0.Automata.TerminalTree.One.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => decide (Recognizable x)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Automata.TerminalTree
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end One

namespace Compare

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => Input) (fun _ => Bool)

def actual : Realization signature :=
  realize signature (fun _ _ x => decide (language x)) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => false) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ r s : Nat, R.readout () () (sample r s) = true ↔ s < r

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact Bool.false_ne_true ((h 1 0).mpr (by decide))

def evidence : Registration arena (type_of% (@accepts_comparison)) where
  actual := actual
  bridge := by simp [arena, actual, realize]
  variation := ⟨by simpa [arena, actual, realize] using @accepts_comparison, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨(), sample 0 0, sample 1 0, ?_⟩
    simp [actual, realize, accepts_comparison]

def registration : LeanInformationAudit.Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@accepts_comparison) (Realization signature) Unit True where
  unitName := `D5.S0.Automata.TerminalTree.accepts_comparison.__information_unit
  realizationName := `Reg.D5.S0.Automata.TerminalTree.Compare.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => decide (language x)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Automata.TerminalTree
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","fn","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Compare

namespace Context

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => Input → Prop) (fun _ => Bool)

def actual : Realization signature :=
  realize signature (fun _ _ x => decide (Recognizable x)) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => true) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ L : Input → Prop, (∀ r s, L (sample r s) ↔ s < r) → ¬ R.readout () () L = true

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact h language accepts_comparison rfl

def evidence : Registration arena (type_of% (@not_recognizable_of_comparison)) where
  actual := actual
  bridge := by simp [arena, actual, realize]
  variation := ⟨by simpa [arena, actual, realize] using @not_recognizable_of_comparison, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨(), (fun _ => False), language, ?_⟩
    simp [actual, realize, empty_rec, comparison_nonregular]

def registration : LeanInformationAudit.Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@not_recognizable_of_comparison) (Realization signature) Unit True where
  unitName := `D5.S0.Automata.TerminalTree.not_recognizable_of_comparison.__information_unit
  realizationName := `Reg.D5.S0.Automata.TerminalTree.Context.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => decide (Recognizable x)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Automata.TerminalTree
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Context

namespace Separation

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => Set (Input → Prop)) (fun _ => Bool)

def actual : Realization signature :=
  realize signature (fun _ _ x => decide ({L | WithComponents Unit L} ⊂ x)) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => false) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := R.readout () () {L | WithComponents Bool L} = true

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact Bool.false_ne_true h

def evidence : Registration arena (type_of% (@result)) where
  actual := actual
  bridge := by simp [arena, actual, realize]
  variation := ⟨by simpa [arena, actual, realize] using @result, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨(), {L | WithComponents Bool L}, {L | WithComponents Unit L}, ?_⟩
    simp [actual, realize, result]

def registration : LeanInformationAudit.Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@result) (Realization signature) Unit True where
  unitName := `D5.S0.Automata.TerminalTree.result.__information_unit
  realizationName := `Reg.D5.S0.Automata.TerminalTree.Separation.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => decide ({L | WithComponents Unit L} ⊂ x)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Automata.TerminalTree
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #[]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Separation

end

end Reg.D5.S0.Automata.TerminalTree
