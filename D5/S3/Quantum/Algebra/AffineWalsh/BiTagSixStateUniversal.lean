/- GID: D5/S3/Quantum/Algebra/AffineWalsh/BiTagSixStateUniversal
   generality: I
   mirror-B: D5/B/S3/Quantum/Algebra/AffineWalsh/BiTagSixStateUniversal
   mirror-E: none(waiver:fixed-machine-source-simulation)
   anchors: []
   utility: none
   digest: The fixed six-state word program returns the numerical partial value through its complete tape. -/

import D5.S0.Computability.WordNetwork.BiTagMacroSimulation
import D5.S0.Computability.WordNetwork.BiTagUniversalReduction
import D5.S3.Quantum.Algebra.AffineWalsh.CircuitTick

set_option autoImplicit false

namespace D5.S3.Quantum.Algebra.AffineWalsh.BiTagSixStateUniversal

open D5.S0.Computability.WordNetwork
open BiTagUniversalSource (PartrecCode)
open BiTagUniversalReduction (translate execute sourceLetters sourceNativeStates sourceControl
  source_value_iff source_halt_yields_value)
open BiTagInput (load)
open BiTagClockwise (runSource)
open BiTagSource (sourceStep)
open BiTagUniversalNumbering (readNumbered)
open BiTagMacroSimulation (encoded_halt_payload encoded_load_observation_iff)

/-- Load the full bi-tag program and the numerical query using the admitted two-sided loader. -/
def initialConfig (p : PartrecCode) (x : Nat) : Config :=
  encodeConfig biTagReference (by decide) (load (translate p x))

private def observePayload (payload : Fin (sourceControl + 2) × List (Fin sourceLetters)) :
    Option Nat := do
  let ring ← BiTagClockwise.decodeHalt ([], payload.1, payload.2)
  let tape ← BiTagTM0Ring.decodeClockwise (g := 1250) (k := sourceNativeStates) ring
  readNumbered tape

/-- Read the inclusive terminal tape. The decoder receives the output tape
and the fixed source alphabet and tag counts. -/
def readValue (tape : Tape) : Option Nat :=
  (BiTagTerminalReadout.decodeWords sourceLetters (sourceControl + 2) tape).bind observePayload

private theorem source_payload_read {p : PartrecCode} {x fuel value : Nat}
    {tag : Fin (sourceControl + 2)} {letters : List (Fin sourceLetters)}
    (raw : runSource sourceStep fuel (translate p x) = some ([], tag, letters)) :
    observePayload (tag, letters) = some value ↔
      ∃ t, execute fuel p x = some t ∧ readNumbered t = some value := by
  unfold execute
  rw [raw]
  change (BiTagClockwise.decodeHalt ([], tag, letters)).bind
      (fun ring => (BiTagTM0Ring.decodeClockwise (g := 1250) (k := sourceNativeStates) ring).bind readNumbered) =
      some value ↔ _
  cases stopped : BiTagClockwise.decodeHalt ([], tag, letters) with
  | none => simp [stopped]
  | some ring =>
    cases decoded : BiTagTM0Ring.decodeClockwise (g := 1250) (k := sourceNativeStates) ring with
    | none => simp [stopped, decoded]
    | some t =>
      constructor
      · intro observed
        exact ⟨t, by simp only [stopped, decoded, Option.bind_some], by
          simpa only [stopped, decoded, Option.bind_some] using observed⟩
      · rintro ⟨u, observed, read⟩
        have same : t = u := by
          simpa only [stopped, decoded, Option.bind_some, Option.some.injEq] using observed
        subst u
        simpa only [stopped, decoded, Option.bind_some] using read

private theorem source_execute_read {p : PartrecCode} {x fuel value : Nat}
    {out : BiTagTM0Ring.TapeLists (Fin 1250)}
    (run : execute fuel p x = some out) (read : readNumbered out = some value) :
    ∃ tag letters, runSource sourceStep fuel (translate p x) = some ([], tag, letters) ∧
      observePayload (tag, letters) = some value := by
  cases emitted : runSource sourceStep fuel (translate p x) with
  | none =>
    rw [execute, emitted] at run
    cases run
  | some word =>
    obtain ⟨before, tag, letters⟩ := word
    cases before with
    | nil =>
      exact ⟨tag, letters, rfl, (source_payload_read emitted).mpr ⟨out, run, read⟩⟩
    | cons a before =>
      rw [execute, emitted] at run
      cases run

/-- The actual six-state table with the original loader returns exactly
the numerical results of the independently sourced partial interpreter. -/
theorem word_value_iff (p : PartrecCode) (x value : Nat) :
    value ∈ p.eval x ↔
    ∃ ticks tape, run (compile biTagReference (by decide)) ticks (initialConfig p x) =
        some (.inr (true, tape)) ∧ readValue tape = some value := by
  constructor
  · intro computed
    obtain ⟨fuel, sourceTape, executed, read⟩ := (source_value_iff p x value).mp computed
    obtain ⟨tag, letters, source, observation⟩ := source_execute_read executed read
    obtain ⟨ticks, tape, halted, decoded⟩ :=
      (encoded_load_observation_iff (translate p x) tag letters).mp ⟨fuel, source⟩
    exact ⟨ticks, tape, halted, by rw [readValue, decoded, Option.bind_some]; exact observation⟩
  · rintro ⟨ticks, tape, halted, read⟩
    obtain ⟨_, fuel, tag, letters, source, decoded⟩ :=
      encoded_halt_payload (translate p x) ticks true tape halted
    rw [readValue, decoded, Option.bind_some] at read
    obtain ⟨out, executed, observation⟩ := (source_payload_read source).mp read
    exact (source_value_iff p x value).mpr ⟨fuel, out, executed, observation⟩

/-- A physical halt always yields a value in the original partial
computation. Exhaustion and failure cannot give such a halt. -/
theorem word_halt_value (p : PartrecCode) (x ticks : Nat) (decision : Bool) (tape : Tape)
    (runWord : run (compile biTagReference (by decide)) ticks (initialConfig p x) =
      some (.inr (decision, tape))) :
    decision = true ∧ ∃ value, value ∈ p.eval x ∧ readValue tape = some value := by
  obtain ⟨trueHalt, fuel, tag, letters, raw, decoded⟩ :=
    encoded_halt_payload (translate p x) ticks decision tape runWord
  obtain ⟨out, value, executed, observation⟩ :=
    source_halt_yields_value p x fuel ([], tag, letters) raw
  refine ⟨trueHalt, value, (source_value_iff p x value).mpr ⟨fuel, out, executed, observation⟩, ?_⟩
  rw [readValue, decoded, Option.bind_some]
  exact (source_payload_read raw).mpr ⟨out, executed, observation⟩

/-- The two computations agree on whether they halt. The physical side
quantifies over every returned tape without conditioning on its decoder. -/
theorem word_terminates_iff (p : PartrecCode) (x : Nat) :
    (p.eval x).Dom ↔
    ∃ ticks decision tape, run (compile biTagReference (by decide)) ticks (initialConfig p x) =
        some (.inr (decision, tape)) := by
  rw [Part.dom_iff_mem]
  constructor
  · rintro ⟨value, computed⟩
    obtain ⟨ticks, tape, halted, _⟩ := (word_value_iff p x value).mp computed
    exact ⟨ticks, true, tape, halted⟩
  · rintro ⟨ticks, decision, tape, halted⟩
    obtain ⟨_, value, computed, _⟩ := word_halt_value p x ticks decision tape halted
    exact ⟨value, computed⟩

/-- Replacing instruction selection by the fixed shared-exchange circuit
preserves the same complete-tape numerical observation. -/
theorem circuit_value_iff (p : PartrecCode) (x value : Nat) :
    value ∈ p.eval x ↔
    ∃ ticks tape, CircuitTick.circuitRun ticks (initialConfig p x) =
        some (.inr (true, tape)) ∧ readValue tape = some value := by
  simp only [CircuitTick.circuitRun_eq_run]
  exact word_value_iff p x value

end D5.S3.Quantum.Algebra.AffineWalsh.BiTagSixStateUniversal
