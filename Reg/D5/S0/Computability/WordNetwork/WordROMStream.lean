import D5.S0.Computability.WordNetwork.WordROMStream
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S0.Computability.WordNetwork.WordROMStream

open _root_.D5.S0.Computability.WordNetwork
open _root_.D5.S0.Computability.WordNetwork.WordROMStream
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

private abbrev Parameters := Σ states : Nat, Σ _ : Program states, Nat
private abbrev Output := Option (Fault ⊕ (Bool × Tape))

private abbrev sig : Signature :=
  signature Parameters (fun _ => Config) (fun _ => Output)

private def actual : Realization sig :=
  realize sig (fun _ p c => execute p.2.1.fits (encode p.2.1) p.2.2 c)
    (fun e => nomatch e)

private def absent : Realization sig :=
  realize sig (fun _ _ _ => none) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law O := ∀ {states : Nat} (p : Program states) (fuel : Nat) (c : Config),
    O.readout () ⟨states, p, fuel⟩ c = run p fuel c

private def exampleProgram : Program 1 where
  fits := by decide
  start := 0
  rom := Vector.ofFn fun _ => Vector.ofFn fun _ => .halt true

private theorem absent_fails : ¬ arena.Law absent := by
  intro h
  have differs := h exampleProgram 1 (initial exampleProgram [])
  change none = some (Sum.inr (true, ⟨[], []⟩) : Fault ⊕ (Bool × Tape)) at differs
  cases differs

private theorem actual_depends : ObservationalDependence sig actual := by
  intro role
  cases role
  let c := initial exampleProgram []
  refine ⟨⟨1, exampleProgram, 1⟩, c, { c with state := 1 }, ?_⟩
  simp only [actual, realize, execute_eq]
  change some (Sum.inr (true, ⟨[], []⟩) : Fault ⊕ (Bool × Tape)) ≠ some (Sum.inl Fault.state)
  intro h
  cases h

def family : Registration arena (type_of% @execute_eq) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@execute_eq, absent, absent_fails⟩
  sensitivity := sensitivity arena.Law actual absent absent_fails
  dependence := actual_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@execute_eq) (Realization sig) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.WordROMStream.execute_eq.audit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.WordROMStream.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p c => execute p.2.1.fits (encode p.2.1) p.2.2 c)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.WordROMStream
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S0.Computability.WordNetwork.WordROMStream
