import D5.S0.Computability.WordNetwork.WordROMTapeKernel
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S0.Computability.WordNetwork.WordROMTapeKernel

open _root_.D5.S0.Computability.WordNetwork
open _root_.D5.S0.Computability.WordNetwork.WordROMTapeKernel
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit Turing

noncomputable section

private def empty : Tape := ⟨[], []⟩
private def explicitBlank : Tape := ⟨[], [0]⟩

namespace Movement

private abbrev sig : Signature :=
  signature (Σ _ : Tape, Fin 4) (fun _ => Direction) (fun _ => Side → List Bool)

private def actual : Realization sig :=
  realize sig (fun _ p d => (TM2.stepAux (move d) (p.2, 0) (tapeRails p.1)).stk)
    (fun e => nomatch e)

private def erased : Realization sig :=
  realize sig (fun _ _ _ _ => []) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law O := ∀ (t : Tape) (w : Fin 4) (d : Direction),
    O.readout () ⟨t, w⟩ d = tapeRails (t.update w d)

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have bad := congrFun (law empty 0 .stay) Side.right
  change ([] : List Bool) = [false, false] at bad
  cases bad

private theorem actual_depends : ObservationalDependence sig actual := by
  intro role
  cases role
  refine ⟨⟨empty, 0⟩, .stay, .right, ?_⟩
  simp only [actual, realize, source_move]
  intro same
  have bits := congrFun same Side.right
  change [false, false] = [] at bits
  cases bits

def family : Registration arena (type_of% @source_move) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@source_move, erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := actual_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@source_move) (Realization sig) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.WordROMTapeKernel.source_move.audit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.WordROMTapeKernel.Movement.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p d =>
    (TM2.stepAux (move d) (p.2, 0) (tapeRails p.1)).stk) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.WordROMTapeKernel
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Movement

namespace LegalEncoding

private abbrev sig : Signature :=
  signature Unit (fun _ => Tape) (fun _ => Side → List Bool)

private def actual : Realization sig :=
  realize sig (fun _ _ tape => tapeRails tape) (fun e => nomatch e)

private def erased : Realization sig :=
  realize sig (fun _ _ _ _ => []) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law O := ∀ (a b : Tape), a.Valid → b.Valid → O.readout () () a = O.readout () () b → a = b

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have emptyValid : empty.Valid := by simp [empty, Tape.Valid]
  have blankValid : explicitBlank.Valid := by simp [explicitBlank, Tape.Valid]
  have bad := law empty explicitBlank emptyValid blankValid rfl
  have right := congrArg Tape.right bad
  change ([] : List Word) = [0] at right
  cases right

private theorem actual_depends : ObservationalDependence sig actual := by
  intro role
  cases role
  refine ⟨(), empty, explicitBlank, ?_⟩
  intro same
  have bits := congrFun same Side.right
  change ([] : List Bool) = [false, false] at bits
  cases bits

def family : Registration arena (type_of% @tapeRails_inj) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@tapeRails_inj, erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := actual_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@tapeRails_inj) (Realization sig) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.WordROMTapeKernel.tapeRails_inj.audit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.WordROMTapeKernel.LegalEncoding.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ tape => tapeRails tape) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.WordROMTapeKernel
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end LegalEncoding

end

end Reg.D5.S0.Computability.WordNetwork.WordROMTapeKernel
