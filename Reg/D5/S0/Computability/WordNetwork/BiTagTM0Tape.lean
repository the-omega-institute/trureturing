import D5.S0.Computability.WordNetwork.BiTagTM0Tape
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

set_option autoImplicit false

namespace Reg.D5.S0.Computability.WordNetwork.BiTagTM0Tape

open Turing
open _root_.D5.S0.Computability.WordNetwork.BiTagTM0Ring
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

-- Preserve the instance selecting the blank symbol on every original
-- alphabet, rather than specializing the law to the witness alphabet.
private abbrev Alphabet := Σ Γ : Type, Inhabited Γ

namespace Load

private abbrev readoutSignature : Signature.{1, 0, 0, 0, 0} where
  Params := Alphabet
  State p := List p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := TapeLists p.1
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ p input => TapeLists.load p.2.default input)
    (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ p _ => TapeLists.load p.2.default [])
    (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law R := ∀ {Γ : Type} [inst : Inhabited Γ] (input : List Γ),
    (R.readout () ⟨Γ, inst⟩ input).denote = Turing.Tape.mk₁ input

private theorem rejected : ¬ arena.Law erased := by
  intro law
  letI : Inhabited Bool := ⟨false⟩
  have bad := law [true]
  change (TapeLists.load false []).denote = Turing.Tape.mk₁ [true] at bad
  have heads := congrArg (fun tape : Turing.Tape Bool => tape.head) bad
  change false = true at heads
  cases heads

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨⟨Bool, ⟨false⟩⟩, [], [true], ?_⟩
  intro same
  have heads := congrArg (fun tape : TapeLists Bool => tape.head) same
  change false = true at heads
  cases heads

def family : Registration arena (type_of% @denote_load) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@denote_load, erased, rejected⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨erased, ?_, ?_, rejected⟩
      · intro j h
        exact (h (Subsingleton.elim j i)).elim
      · funext e
        exact nomatch e
    · intro e
      exact nomatch e
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@denote_load) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagTM0Ring.denote_load.audit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagTM0Tape.Load.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ p input => TapeLists.load p.2.default input)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagTM0Tape
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Load

namespace Act

private abbrev Parameters := Σ Γ : Type, Σ _ : Inhabited Γ, TapeLists Γ

private abbrev readoutSignature : Signature.{1, 0, 0, 0, 0} where
  Params := Parameters
  State p := TM0.Stmt p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := TapeLists p.1
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ p s => p.2.2.act p.2.1.default s) (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ p _ => p.2.2) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law R := ∀ {Γ : Type} [inst : Inhabited Γ] (t : TapeLists Γ) (s : TM0.Stmt Γ),
    (R.readout () ⟨Γ, inst, t⟩ s).denote = match s with
      | .write a => t.denote.write a
      | .move d => t.denote.move d

private def sample : TapeLists Bool := ⟨[], false, []⟩

private theorem rejected : ¬ arena.Law erased := by
  intro law
  letI : Inhabited Bool := ⟨false⟩
  have bad := law sample (.write true)
  change sample.denote = sample.denote.write true at bad
  have heads := congrArg (fun tape : Turing.Tape Bool => tape.head) bad
  change false = true at heads
  cases heads

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨⟨Bool, ⟨false⟩, sample⟩, .write false, .write true, ?_⟩
  intro same
  have heads := congrArg (fun tape : TapeLists Bool => tape.head) same
  change false = true at heads
  cases heads

def family : Registration arena (type_of% @denote_act) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@denote_act, erased, rejected⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨erased, ?_, ?_, rejected⟩
      · intro j h
        exact (h (Subsingleton.elim j i)).elim
      · funext e
        exact nomatch e
    · intro e
      exact nomatch e
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@denote_act) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagTM0Ring.denote_act.audit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagTM0Tape.Act.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ p s => p.2.2.act p.2.1.default s)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagTM0Tape
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Act

end

end Reg.D5.S0.Computability.WordNetwork.BiTagTM0Tape
