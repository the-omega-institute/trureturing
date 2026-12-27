/- GID: D5/S3/Quantum/Algebra/AffineWalsh/BiTagSixStateUniversal
   generality: I
   mirror-B: D5/B/S3/Quantum/Algebra/AffineWalsh/BiTagSixStateUniversal
   mirror-E: none(waiver:fixed-machine-source-simulation)
   anchors: []
   utility: none
   digest: Every six-state word or circuit halt bounds the first source budget for its complete payload and numerical value. -/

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

/-- Count the first successful source budget, including its terminal call.
Every continuing call consumes a positive machine prefix before the next
synchronized configuration. -/
private theorem source_cutoff {q n : Nat} (p : BiTagInput.Input q (n + 2))
    (c : Complexity.Config biTagReference) (sync : BiTagPhases.Synchronized p c)
    (ticks fuel : Nat) (word : BiTagClockwise.TagWord q (n + 2))
    (returned : Complexity.run biTagReference ticks c ≠ none)
    (raw : runSource sourceStep fuel p = some word) :
    ∃ b, 0 < b ∧ b ≤ ticks ∧ ∀ k, runSource sourceStep k p =
      if k < b then none else some word := by
  induction fuel generalizing p c ticks with
  | zero => cases raw
  | succ fuel ih =>
    cases step : sourceStep p with
    | inl terminal =>
      have positive : 0 < ticks := by
        cases ticks with
        | zero => exact (returned rfl).elim
        | succ t => exact Nat.succ_pos t
      have equal : terminal = word := by
        simpa only [runSource, step, Option.some.injEq] using raw
      refine ⟨1, Nat.zero_lt_one, positive, ?_⟩
      intro k
      cases k with
      | zero => rfl
      | succ k =>
        rw [if_neg (show ¬ k + 1 < 1 by omega)]
        simp only [runSource, step, equal]
    | inr next =>
      obtain ⟨d, after, positive, moved, aligned, beforeStop⟩ :=
        BiTagMacroSimulation.source_continuation p next c (by omega) step sync
      have past : d < ticks := Nat.lt_of_not_ge fun h => returned (beforeStop ticks h)
      have suffix : Complexity.run biTagReference (ticks - d) after ≠ none := by
        rw [← TerminalOnlyObstruction.run_after_moves (ticks - d) moved,
          Nat.add_sub_of_le past.le]
        exact returned
      have rest : runSource sourceStep fuel next = some word := by
        simpa only [runSource, step] using raw
      obtain ⟨b, _, bounded, profile⟩ := ih next after aligned (ticks - d) suffix rest
      refine ⟨b + 1, Nat.succ_pos b, by omega, ?_⟩
      intro k
      cases k with
      | zero => simp only [runSource, Nat.zero_lt_succ, if_true]
      | succ k => simp only [runSource, step, profile, Nat.succ_lt_succ_iff]

/-- For either implementation a halt fixes the earliest successful source
budget and the entire output from that budget on. The terminal decoder
receives only the returned word tape. -/
private theorem loaded_halt (p : PartrecCode) (x : Nat) :
    ∀ (ticks : Nat) (decision : Bool) (tape : Tape),
      (run (compile biTagReference (by decide)) ticks (initialConfig p x) =
          some (.inr (decision, tape)) ∨
        CircuitTick.circuitRun ticks (initialConfig p x) = some (.inr (decision, tape))) →
      decision = true ∧ ∃ value, readValue tape = some value ∧ value ∈ p.eval x ∧
        ∃ b tag letters out, 0 < b ∧ b ≤ ticks ∧
          BiTagTerminalReadout.decodeWords sourceLetters (sourceControl + 2) tape =
            some (tag, letters) ∧ readNumbered out = some value ∧
          ∀ k, (k < b → runSource sourceStep k (translate p x) = none ∧
            execute k p x = none) ∧
            (b ≤ k → runSource sourceStep k (translate p x) = some ([], tag, letters) ∧
              execute k p x = some out) := by
  intro ticks decision tape observed
  have halted : run (compile biTagReference (by decide)) ticks (initialConfig p x) =
      some (.inr (decision, tape)) := by
    rcases observed with ran | ran
    · exact ran
    · rw [CircuitTick.circuitRun_eq_run] at ran
      exact ran
  have returned : Complexity.run biTagReference ticks (load (translate p x)) ≠ none := by
    intro exhausted
    unfold initialConfig at halted
    rw [run_encode, exhausted] at halted
    cases halted
  obtain ⟨accepted, fuel, tag, letters, raw, decoded⟩ :=
    encoded_halt_payload (translate p x) ticks decision tape halted
  obtain ⟨b, positive, bounded, profile⟩ :=
    source_cutoff _ _ (BiTagPhases.load_synchronized (translate p x)) ticks fuel _ returned raw
  have first := profile b
  rw [if_neg (Nat.lt_irrefl b)] at first
  obtain ⟨out, value, executed, read⟩ :=
    source_halt_yields_value p x b ([], tag, letters) first
  have observedValue : readValue tape = some value := by
    rw [readValue, decoded, Option.bind_some]
    exact (source_payload_read first).mpr ⟨out, executed, read⟩
  refine ⟨accepted, value, observedValue, (source_value_iff p x value).mpr
    ⟨b, out, executed, read⟩, b, tag, letters, out, positive, bounded, decoded, read, ?_⟩
  intro k
  have atBudget := profile k
  constructor
  · intro early
    rw [if_pos early] at atBudget
    exact ⟨atBudget, by rw [execute, atBudget]; rfl⟩
  · intro enough
    rw [if_neg (Nat.not_lt_of_ge enough)] at atBudget
    refine ⟨atBudget, ?_⟩
    rw [execute, atBudget]
    rw [execute, first] at executed
    exact executed

/-- Each halt of the original word program or its circuit has a true
decision and yields the actual partial value. Its least source budget
counts the last source step and is bounded by the supplied machine ticks.
The value equivalences use arbitrary finite budgets. At each common tick
budget the two implementations agree on the complete result. -/
theorem word_halt_value (p : PartrecCode) (x : Nat) :
    (∀ (ticks : Nat) (decision : Bool) (tape : Tape),
      (run (compile biTagReference (by decide)) ticks (initialConfig p x) =
          some (.inr (decision, tape)) ∨
        CircuitTick.circuitRun ticks (initialConfig p x) = some (.inr (decision, tape))) →
      decision = true ∧ ∃ value, readValue tape = some value ∧ value ∈ p.eval x ∧
        ∃ b tag letters out, 0 < b ∧ b ≤ ticks ∧
          BiTagTerminalReadout.decodeWords sourceLetters (sourceControl + 2) tape =
            some (tag, letters) ∧ readNumbered out = some value ∧
          ∀ k, (k < b → runSource sourceStep k (translate p x) = none ∧
            execute k p x = none) ∧
            (b ≤ k → runSource sourceStep k (translate p x) = some ([], tag, letters) ∧
              execute k p x = some out)) ∧
    (∀ value, value ∈ p.eval x ↔
      ∃ ticks tape, run (compile biTagReference (by decide)) ticks (initialConfig p x) =
        some (.inr (true, tape)) ∧ readValue tape = some value) ∧
    ((p.eval x).Dom ↔ ∃ ticks decision tape,
      run (compile biTagReference (by decide)) ticks (initialConfig p x) =
        some (.inr (decision, tape))) ∧
    (∀ ticks, CircuitTick.circuitRun ticks (initialConfig p x) =
      run (compile biTagReference (by decide)) ticks (initialConfig p x)) ∧
    (∀ value, value ∈ p.eval x ↔
      ∃ ticks tape, CircuitTick.circuitRun ticks (initialConfig p x) =
        some (.inr (true, tape)) ∧ readValue tape = some value) := by
  have sound := loaded_halt p x
  have table : ∀ value, value ∈ p.eval x ↔
      ∃ ticks tape, run (compile biTagReference (by decide)) ticks (initialConfig p x) =
        some (.inr (true, tape)) ∧ readValue tape = some value := by
    intro value
    constructor
    · intro computed
      obtain ⟨fuel, sourceTape, executed, read⟩ := (source_value_iff p x value).mp computed
      obtain ⟨tag, letters, source, observation⟩ := source_execute_read executed read
      obtain ⟨ticks, tape, halted, decoded⟩ :=
        (encoded_load_observation_iff (translate p x) tag letters).mp ⟨fuel, source⟩
      exact ⟨ticks, tape, halted, by rw [readValue, decoded, Option.bind_some]; exact observation⟩
    · rintro ⟨ticks, tape, halted, read⟩
      obtain ⟨_, y, actual, computed, _⟩ := sound ticks true tape (.inl halted)
      exact Option.some.inj (actual.symm.trans read) ▸ computed
  have agree : ∀ ticks, CircuitTick.circuitRun ticks (initialConfig p x) =
      run (compile biTagReference (by decide)) ticks (initialConfig p x) :=
    fun ticks => CircuitTick.circuitRun_eq_run ticks (initialConfig p x)
  refine ⟨sound, table, ?_, agree, ?_⟩
  · rw [Part.dom_iff_mem]
    constructor
    · rintro ⟨value, computed⟩
      obtain ⟨ticks, tape, halted, _⟩ := (table value).mp computed
      exact ⟨ticks, true, tape, halted⟩
    · rintro ⟨ticks, decision, tape, halted⟩
      obtain ⟨_, value, _, computed, _⟩ := sound ticks decision tape (.inl halted)
      exact ⟨value, computed⟩
  · intro value
    simp only [agree]
    exact table value

end D5.S3.Quantum.Algebra.AffineWalsh.BiTagSixStateUniversal
