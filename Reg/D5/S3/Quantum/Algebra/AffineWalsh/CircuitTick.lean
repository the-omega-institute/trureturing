import D5.S3.Quantum.Algebra.AffineWalsh.CircuitTick
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Bind the reference fault priorities and finite-run observations. -/

namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.CircuitTick

open _root_.D5.S0.Computability.WordNetwork
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.CircuitTick
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

private abbrev reference : Program 6 := compile biTagReference (by decide)
private def badState : Config := ⟨6, ⟨[], [4]⟩⟩
private def badSymbol : Config := ⟨0, ⟨[], [4]⟩⟩

namespace Tick

private abbrev readoutSignature : Signature :=
  signature Unit (fun _ => Config) (fun _ => Outcome)

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ _ c => circuitTick c) (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => Outcome.invalid .state) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ c : Config, O.readout () () c = tick reference c

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have contrary : Outcome.invalid .state = Outcome.invalid .symbol := law badSymbol
  cases contrary

private theorem actual_depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨(), badState, badSymbol, ?_⟩
  have hstate : circuitTick badState = .invalid .state := (circuitTick_eq_tick _).trans rfl
  have hsymbol : circuitTick badSymbol = .invalid .symbol := (circuitTick_eq_tick _).trans rfl
  change circuitTick badState ≠ circuitTick badSymbol
  rw [hstate, hsymbol]
  intro h
  cases h

def family : Registration arena (type_of% @circuitTick_eq_tick) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@circuitTick_eq_tick, erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := actual_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@circuitTick_eq_tick) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.CircuitTick.circuitTick_eq_tick.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.CircuitTick.Tick.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ _ c => circuitTick c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.CircuitTick
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Tick

namespace Run

private abbrev readoutSignature : Signature :=
  signature Nat (fun _ => Config) (fun _ => Option (Fault ⊕ (Bool × Tape)))

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ fuel c => circuitRun fuel c) (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => none) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (fuel : Nat) (c : Config), O.readout () fuel c = run reference fuel c

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have contrary : (none : Option (Fault ⊕ (Bool × Tape))) = some (Sum.inl Fault.state) :=
    law 1 badState
  cases contrary

private theorem actual_depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨1, badState, badSymbol, ?_⟩
  have hstate : circuitRun 1 badState = some (.inl .state) := (circuitRun_eq_run _ _).trans rfl
  have hsymbol : circuitRun 1 badSymbol = some (.inl .symbol) :=
    (circuitRun_eq_run _ _).trans rfl
  change circuitRun 1 badState ≠ circuitRun 1 badSymbol
  rw [hstate, hsymbol]
  intro h
  cases h

def family : Registration arena (type_of% @circuitRun_eq_run) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@circuitRun_eq_run, erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := actual_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@circuitRun_eq_run) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.CircuitTick.circuitRun_eq_run.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.CircuitTick.Run.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature
    (fun _ fuel c => circuitRun fuel c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.CircuitTick
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Run

end
end Reg.D5.S3.Quantum.Algebra.AffineWalsh.CircuitTick
