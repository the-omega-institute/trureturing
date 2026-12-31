import D5.S3.Quantum.Algebra.AffineWalsh.TypedSKNormalizerReadout
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.TypedSKNormalizerReadout

open _root_.D5.S0.Computability.WordNetwork
open _root_.D5.S0.Rewriting.TypedSKCodec (Bits encodeInput decodeInput)
open _root_.D5.S0.Rewriting.TypedSKProofAcceptance (readRun)
open _root_.D5.S0.Rewriting.TypedSKExecutableAcceptance (normalizingTarget)
open _root_.D5.S0.Rewriting.TypedSKValueCodec (RunResult)
open _root_.D5.S0.Rewriting.TypedSK (Ty Term HasType)
open _root_.D5.S0.Rewriting.TypedSK.Normalization (advance step?)
open _root_.D5.S0.Rewriting.TypedSKSharedLoop (budget)
open _root_.D5.S3.Quantum.Algebra.AffineWalsh
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.TypedSKNormalizerReadout
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

private abbrev Decoder := signature Unit (fun _ => Tape) (fun _ => Option RunResult)
private abbrev table : Program 6 := compile biTagReference (by decide)

private def actual : Realization Decoder :=
  realize Decoder (fun _ _ tape => result tape) (fun e => nomatch e)

private def erased : Realization Decoder :=
  realize Decoder (fun _ _ _ => none) (fun e => nomatch e)

private theorem depends : ObservationalDependence Decoder actual := by
  intro role
  cases role
  obtain ⟨early, earlyRead, _, _⟩ := (bounded_readout [] 0).2.2.2
  have exhausted : readRun normalizingTarget 0 [] = .error .fuel := rfl
  obtain ⟨_, _, _, time, _, _, _, _, _, _, _, _, _, _, during⟩ :=
    terminal_readout [.atom 0] (.var 0) (.atom 0) (.var rfl)
  obtain ⟨late, lateRead, _, _⟩ := (during time).2
  rw [ite_eq_left le_rfl] at lateRead
  refine ⟨(), early, late, ?_⟩
  intro same
  change result early = result late at same
  rw [earlyRead, exhausted, lateRead] at same
  cases same

namespace Bounded

private abbrev arena : Arena where
  signature := Decoder
  Law R := ∀ (w : Bits) (b : Nat),
    (∀ outer, CircuitTick.circuitRun outer (initial w b) = run table outer (initial w b)) ∧
    (∀ outer < firstBudget w b, run table outer (initial w b) = none) ∧
    (∀ outer d tape, run table outer (initial w b) = some (.inr (d, tape)) ∨
      CircuitTick.circuitRun outer (initial w b) = some (.inr (d, tape)) →
      d = true ∧ result tape = some (readRun normalizingTarget b w)) ∧
    ∃ tape, R.readout () () tape = some (readRun normalizingTarget b w) ∧
      run table (firstBudget w b) (initial w b) = some (.inr (true, tape)) ∧
      CircuitTick.circuitRun (firstBudget w b) (initial w b) = some (.inr (true, tape))

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  obtain ⟨_, impossible, _, _⟩ := (law [] 0).2.2.2
  simp [erased, realize] at impossible

def family : Registration arena (type_of% @bounded_readout) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@bounded_readout, erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@bounded_readout) (Realization Decoder) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.TypedSKNormalizerReadout.bounded_readout.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.TypedSKNormalizerReadout.Bounded.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Decoder (fun _ _ tape => result tape) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.TypedSKNormalizerReadout
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "arg", "arg", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Bounded

namespace Typed

private abbrev arena : Arena where
  signature := Decoder
  Law R := ∀ (Γ : List Ty) (t : Term) (a : Ty), HasType Γ t a →
    ∃ (steps : Nat) (u : Term) (stackTime time : Nat) (sourceTape : Complexity.Tape),
      advance steps t = some u ∧ step? u = none ∧ HasType Γ u a ∧
      (∀ m v, advance m t = some v → step? v = none → v = u) ∧
      0 < stackTime ∧ 0 < time ∧ time ≤ budget (encodeInput Γ t) stackTime ∧
      sourceTape.output = encodeInput Γ u ∧ decodeInput sourceTape.output = some (Γ, u) ∧
      ∀ b, (run normalizingTarget.program b (normalizingTarget.initial (encodeInput Γ t)) =
        if time ≤ b then some (.inr (true, encodeTape sourceTape)) else none) ∧
        ∃ tape, R.readout () () tape =
          some (if time ≤ b then .ok (true, encodeInput Γ u) else .error .fuel) ∧
          run table (firstBudget (encodeInput Γ t) b) (initial (encodeInput Γ t) b) =
            some (.inr (true, tape)) ∧
          CircuitTick.circuitRun (firstBudget (encodeInput Γ t) b) (initial (encodeInput Γ t) b) =
            some (.inr (true, tape))

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, during⟩ :=
    law [.atom 0] (.var 0) (.atom 0) (.var rfl)
  obtain ⟨_, impossible, _, _⟩ := (during 0).2
  simp [erased, realize] at impossible

def family : Registration arena (type_of% @terminal_readout) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@terminal_readout, erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@terminal_readout) (Realization Decoder) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.TypedSKNormalizerReadout.terminal_readout.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.TypedSKNormalizerReadout.Typed.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Decoder (fun _ _ tape => result tape) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.TypedSKNormalizerReadout
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "arg", "body", "arg", "body", "arg", "body", "arg", "body",
        "arg", "arg", "arg", "arg", "arg", "arg", "arg", "arg", "arg", "body", "arg",
        "arg", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Typed

end
end Reg.D5.S3.Quantum.Algebra.AffineWalsh.TypedSKNormalizerReadout
