import LeanInformationAuditInterface.Contract.Registration
import D5.S3.ForkAudit.Fixture
import Reg.Support.ForkAuditTemplate

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

namespace Reg.D5.S3.ForkAudit.Fixture

noncomputable section

abbrev signature : Signature where
  Params := Unit
  State _ := Bool
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := List Bool
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ state => ForkAudit.readout state) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => []) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ state : Bool, R.readout () () state = [state]

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hf := h false
  change [] = [false] at hf
  contradiction

def registration : Registration arena (∀ state : Bool, ForkAudit.readout state = [state]) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨ForkAudit.result, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, ?_, rejected_law⟩
      · intro j hj; exact False.elim (hj (@Subsingleton.elim Unit _ j i))
      · funext e; exact nomatch e
    · intro e; exact nomatch e
  dependence := by
    intro i
    cases i
    refine ⟨(), false, true, ?_⟩
    change [false] ≠ [true]
    decide

def registration_1 : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@ForkAudit.result) (type_of% (realize.{0,0,0,0,0} signature
      (fun _ _ state => ForkAudit.readout state) (fun e => nomatch e))) Unit Unit := {
  unitName := `ForkAuditFixture.unit,
  realizationName := `Reg.D5.S3.ForkAudit.Fixture.registration,
  realizationSource := none,
  generated := false,
  arena := .source ⟨arena⟩,
  objectArena := .source ⟨arena⟩,
  catalog := Lean.Name.anonymous,
  localNames := false,
  realization := .source arena ⟨registration⟩,
  correspondence := { stage := .evidence, objectStage := .evidence },
  bundleNonempty := .absent,
  readout := some (realize.{0,0,0,0,0} signature
    (fun _ _ state => ForkAudit.readout state) (fun e => nomatch e)),
  variation := .absent,
  sensitivity := .absent,
  partialSensitivity := none,
  escapeFrom := none,
  sourceSelection := some {
    owner := `D5.S3.ForkAudit.Fixture, definition := none, coordinates := #[], readouts := #[{ path := #["body", "fn", "arg"], stateBinder := 0, functionOperand := false, stateOperand := none, booleanPredicate := false }] },
  continuation := .unknown,
  familyRecord := none,
  options := #[{ name := `Elab.async, value := .bool true }, { name := `internal.cmdlineSnapshots, value := .bool true }, { name := `maxSynthPendingDepth, value := .nat 3 }, { name := `pp.unicode.fun, value := .bool true }] }

end
end Reg.D5.S3.ForkAudit.Fixture
