/- GID: D5/S3/Quantum/Algebra/AffineWalsh/TypedSKSixStateReadout
   generality: I
   mirror-B: D5/B/S3/Quantum/Algebra/AffineWalsh/TypedSKSixStateReadout
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Data.Nat.Find]
   utility: none
   digest: The fixed six-state table and its circuit return the bounded checker's complete result. -/

import D5.S0.Rewriting.TypedSKExecutableAcceptance
import D5.S0.Rewriting.TypedSKRunCode
import D5.S3.Quantum.Algebra.AffineWalsh.BiTagSixStateUniversal
import Mathlib.Data.Nat.Find

set_option autoImplicit false

namespace D5.S3.Quantum.Algebra.AffineWalsh.TypedSKSixStateReadout

open D5.S0.Computability.WordNetwork
open D5.S0.Rewriting
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.BiTagSixStateUniversal
  (initialConfig readValue word_halt_value)
open TypedSKCodec (Bits checkInput encodeResult)
open TypedSKValueCodec (RunResult packInput packRun unpackRun)
open TypedSKProofAcceptance (readRun)
open TypedSKExecutableAcceptance (checkingTarget)

private def checkerCode : BiTagUniversalSource.PartrecCode :=
  TypedSKRunCode.compile checkingTarget

/-- The loader receives only the submitted bits, source budget and fixed syntax. -/
def initial (input : Bits) (sourceFuel : Nat) : Config :=
  initialConfig checkerCode (packInput (input, sourceFuel))

def table : Program 6 := compile biTagReference (by decide)

/-- The result decoder reads the complete six-state terminal tape. -/
def decodeResult (tape : Tape) : Option RunResult :=
  (readValue tape).bind unpackRun

/-- At every common outer budget the original table and original-code
controller agree, including exhaustion and the entire terminating tape. -/
theorem circuit_eq_table (input : Bits) (sourceFuel outer : Nat) :
    CircuitTick.circuitRun outer (initial input sourceFuel) =
      run table outer (initial input sourceFuel) :=
  CircuitTick.circuitRun_eq_run outer (initial input sourceFuel)

private theorem checker_eval (input : Bits) (sourceFuel : Nat) :
    checkerCode.eval (packInput (input, sourceFuel)) =
      Part.some (packRun (readRun checkingTarget sourceFuel input)) :=
  TypedSKRunCode.compile_eval checkingTarget input sourceFuel

/-- Every actual halt of either implementation reports the same bounded
checker result, keeping its error tag or decision and whole bit payload. -/
theorem halt_reads (input : Bits) (sourceFuel outer : Nat) (decision : Bool) (tape : Tape)
    (halted : run table outer (initial input sourceFuel) = some (.inr (decision, tape)) ∨
      CircuitTick.circuitRun outer (initial input sourceFuel) = some (.inr (decision, tape))) :
    decision = true ∧
      readValue tape = some (packRun (readRun checkingTarget sourceFuel input)) ∧
      decodeResult tape = some (readRun checkingTarget sourceFuel input) := by
  let argument := packInput (input, sourceFuel)
  obtain ⟨accepted, value, read, member, _⟩ :=
    (word_halt_value checkerCode argument).1 outer decision tape halted
  have value_eq : value = packRun (readRun checkingTarget sourceFuel input) := by
    change value ∈ checkerCode.eval (packInput (input, sourceFuel)) at member
    rw [checker_eval] at member
    exact Part.mem_some_iff.mp member
  subst value
  exact ⟨accepted, read, by
    simp only [decodeResult, read, Option.bind_some]
    exact (TypedSKValueCodec.unpackRun_exact _ _).mpr rfl⟩

private theorem result_exists (input : Bits) (sourceFuel : Nat) :
    ∃ outer tape, run table outer (initial input sourceFuel) = some (.inr (true, tape)) ∧
      readValue tape = some (packRun (readRun checkingTarget sourceFuel input)) := by
  let argument := packInput (input, sourceFuel)
  let value := packRun (readRun checkingTarget sourceFuel input)
  have member : value ∈ checkerCode.eval argument := by
    change value ∈ checkerCode.eval (packInput (input, sourceFuel))
    rw [checker_eval]
    exact Part.mem_some value
  exact ((word_halt_value checkerCode argument).2.1 value).mp member

private theorem no_fault (fuel : Nat) (c : Config) (valid : c.Valid 6) (fault : Fault) :
    run table fuel c ≠ some (.inl fault) := by
  induction fuel generalizing c with
  | zero => intro impossible; cases impossible
  | succ n ih =>
    have step := tick_valid table c valid
    cases h : tick table c with
    | invalid f => rw [h] at step; exact step.elim
    | halt b t => simp [run, h]
    | next next =>
      rw [h] at step
      simpa [run, h] using ih next step.1

private theorem validInitial (input : Bits) (fuel : Nat) :
    (initial input fuel).Valid 6 :=
  encode_config_valid biTagReference (by decide) _

private theorem some_outer (input : Bits) (sourceFuel : Nat) :
    ∃ outer, (run table outer (initial input sourceFuel)).isSome = true := by
  obtain ⟨outer, tape, halted, _⟩ := result_exists input sourceFuel
  exact ⟨outer, by simp [halted]⟩

/-- The executable search tests successive finite outer runs until the first
one with a result. Termination follows from the total bounded source run. -/
def firstBudget (input : Bits) (sourceFuel : Nat) : Nat :=
  Nat.find (some_outer input sourceFuel)

/-- Earlier budgets are exhausted. At the first successful budget the table
and circuit both really halt with a decodable full result. -/
theorem first_budget_spec (input : Bits) (sourceFuel : Nat) :
    (∀ outer < firstBudget input sourceFuel, run table outer (initial input sourceFuel) = none) ∧
    ∃ tape, run table (firstBudget input sourceFuel) (initial input sourceFuel) =
        some (.inr (true, tape)) ∧
      CircuitTick.circuitRun (firstBudget input sourceFuel) (initial input sourceFuel) =
        some (.inr (true, tape)) ∧
      decodeResult tape = some (readRun checkingTarget sourceFuel input) := by
  constructor
  · intro outer early
    have no := Nat.find_min (some_outer input sourceFuel) early
    cases out : run table outer (initial input sourceFuel) with
    | none => rfl
    | some raw => exact (no (by simp [out])).elim
  · have someResult := Nat.find_spec (some_outer input sourceFuel)
    change (run table (firstBudget input sourceFuel) (initial input sourceFuel)).isSome = true
      at someResult
    cases out : run table (firstBudget input sourceFuel) (initial input sourceFuel) with
    | none => simp [out] at someResult
    | some raw =>
      cases raw with
      | inl fault =>
        exact (no_fault _ _ (validInitial input sourceFuel) fault out).elim
      | inr result =>
        obtain ⟨decision, tape⟩ := result
        obtain ⟨accepted, _, decoded⟩ :=
          halt_reads input sourceFuel (firstBudget input sourceFuel) decision tape (.inl out)
        subst decision
        exact ⟨tape, rfl, (circuit_eq_table input sourceFuel _).trans out, decoded⟩

/-- The original totality bound supplies enough source fuel for the exact
syntax and all three original classifications, with the outer budget separate. -/
theorem checker_total_readout (input : Bits) :
    ∃ sourceFuel tape,
      (let r := checkInput input
       let decision := match r with
          | .accepted _ => true
          | .malformed => false
          | .rejected => false
       decodeResult tape = some (.ok (decision, encodeResult r))) ∧
      run table (firstBudget input sourceFuel) (initial input sourceFuel) =
        some (.inr (true, tape)) ∧
      CircuitTick.circuitRun (firstBudget input sourceFuel) (initial input sourceFuel) =
        some (.inr (true, tape)) := by
  obtain ⟨steps, fuel, final, registers, stack, bound, source, output, size⟩ :=
    TypedSKCheckNetwork.checker_network_total input
  obtain ⟨tape, stopped, circ, decoded⟩ := (first_budget_spec input fuel).2
  have read := TypedSKExecutableAcceptance.read_halt checkingTarget input fuel _ final source
  refine ⟨fuel, tape, ?_, stopped, circ⟩
  rw [decoded, read, output]
  rfl

end D5.S3.Quantum.Algebra.AffineWalsh.TypedSKSixStateReadout
