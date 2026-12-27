/- GID: D5/S3/Quantum/Algebra/AffineWalsh/CircuitTick
   generality: I
   mirror-B: D5/B/S3/Quantum/Algebra/AffineWalsh/CircuitTick
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The fixed two-word controller preserves all six-state ticks and bounded runs. -/

import D5.S3.Quantum.Algebra.AffineWalsh.OneExchangeController
import D5.S0.Computability.WordNetwork.TerminalOnlyObstruction

/-! Use the two output words of the fixed circuit in place of the instruction table. -/

set_option autoImplicit false

namespace D5.S3.Quantum.Algebra.AffineWalsh.CircuitTick

open D5.S0.Computability.WordNetwork
open D5.S3.Quantum.Algebra.AffineWalsh.OneExchangeController

private abbrev referenceFits : biTagReference.states + 1 ≤ 4096 := by decide

private abbrev reference : Program 6 := compile biTagReference referenceFits

private def perform (c : Config) : Instruction 6 → Outcome
  | .halt decision => .halt decision c.tape
  | .move letter direction state =>
    .next ⟨Fin.castLE referenceFits state, c.tape.update letter direction⟩

private def validTick (c : Config) (q : Fin 6) (s : Fin 4) : Outcome :=
  (Instruction.ofWords (controlWords q s)).elim (.invalid .symbol) (perform c)

private theorem validTick_eq (c : Config) (q : Fin 6) (s : Fin 4) :
    validTick c q s = perform c ((reference.rom.get q).get s) := by
  have words : controlWords q s = (reference.wordTable.get q).get s :=
    controlWords_eq_table q s
  have decoded : Instruction.ofWords (controlWords q s) = some ((reference.rom.get q).get s) :=
    (congrArg (Instruction.ofWords (states := 6)) words).trans
      (Program.wordTable_read reference q s)
  simp only [validTick, decoded] <;> rfl

private theorem readRom_nat (q : Fin 6) (s : Fin 4) :
    reference.rom[q.val][s.val] = (reference.rom.get q).get s := rfl

/-- Check the original inputs before evaluating the fixed circuit. Reuse the
two-word instruction decoder and the existing local tape update. -/
def circuitTick (c : Config) : Outcome :=
  if hstate : c.state.val < 6 then
    if hsym : c.tape.scan.val < 4 then
      validTick c ⟨c.state.val, hstate⟩ ⟨c.tape.scan.val, hsym⟩
    else .invalid .symbol
  else .invalid .state

/-- The two ticks agree on every configuration, including the original fault
priorities and tapes with malformed cells away from the head. -/
theorem circuitTick_eq_tick (c : Config) :
    circuitTick c = tick reference c := by
  by_cases hstate : c.state.val < 6
  · by_cases hsym : c.tape.scan.val < 4
    · have original : tick reference c =
          perform c ((reference.rom.get ⟨c.state.val, hstate⟩).get ⟨c.tape.scan.val, hsym⟩) := by
        rw [← readRom_nat ⟨c.state.val, hstate⟩ ⟨c.tape.scan.val, hsym⟩]
        simp only [tick, dite_eq_left hstate, dite_eq_left hsym]
        cases reference.rom[c.state.val][c.tape.scan.val] <;> rfl
      simp only [circuitTick, dite_eq_left hstate, dite_eq_left hsym]
      exact (validTick_eq c ⟨c.state.val, hstate⟩ ⟨c.tape.scan.val, hsym⟩).trans original.symm
    · simp only [circuitTick, tick, dite_eq_left hstate, dite_eq_right hsym]
  · simp only [circuitTick, tick, dite_eq_right hstate]

/-- Run the circuit tick with the same fuel and outcome convention. -/
def circuitRun : Nat → Config → Option (Fault ⊕ (Bool × Tape))
  | 0, _ => none
  | fuel + 1, c =>
    match circuitTick c with
    | .next next => circuitRun fuel next
    | .halt decision tape => some (.inr (decision, tape))
    | .invalid fault => some (.inl fault)

/-- Every finite execution agrees on the complete network result. -/
theorem circuitRun_eq_run (fuel : Nat) (c : Config) :
    circuitRun fuel c = run reference fuel c := by
  induction fuel generalizing c with
  | zero => rfl
  | succ fuel ih =>
    rw [circuitRun, run, circuitTick_eq_tick]
    cases tick reference c with
    | next next => exact ih next
    | halt decision tape => rfl
    | invalid fault => rfl

example : circuitTick ⟨6, ⟨[], [4]⟩⟩ = .invalid .state := by
  rw [circuitTick_eq_tick]; rfl

example : circuitTick ⟨0, ⟨[], [4]⟩⟩ = .invalid .symbol := by
  rw [circuitTick_eq_tick]; rfl

example : circuitTick ⟨0, ⟨[], [3, 4]⟩⟩ = .next ⟨1, ⟨[0], [4]⟩⟩ := by
  rw [circuitTick_eq_tick]; rfl

example : circuitRun 2 ⟨0, ⟨[], [3, 4]⟩⟩ = some (.inl .symbol) := by
  rw [circuitRun_eq_run]; rfl

example : circuitTick ⟨0, ⟨[], []⟩⟩ = .next ⟨0, ⟨[], [0, 3]⟩⟩ := by
  rw [circuitTick_eq_tick]; rfl

example : circuitTick ⟨5, ⟨[1], [0, 2]⟩⟩ = .halt true ⟨[1], [0, 2]⟩ := by
  rw [circuitTick_eq_tick]; rfl

example (c : Config) : circuitRun 0 c = none := rfl

example (fuel : Nat) (c : Complexity.Config biTagReference) :
    circuitRun fuel (encodeConfig biTagReference referenceFits c) =
      (Complexity.run biTagReference fuel c).map (fun (b, t) => Sum.inr (b, encodeTape t)) := by
  exact (circuitRun_eq_run _ _).trans (run_encode biTagReference referenceFits fuel c)

example (fuel : Nat) :
    circuitRun fuel (encodeConfig biTagReference referenceFits
      (BiTagInput.load TerminalOnlyObstruction.input)) = none := by
  let c := BiTagInput.load TerminalOnlyObstruction.input
  have simulated := (circuitRun_eq_run fuel (encodeConfig biTagReference referenceFits c)).trans
    (run_encode biTagReference referenceFits fuel c)
  change circuitRun fuel (encodeConfig biTagReference referenceFits c) = none
  rw [simulated]
  cases h : Complexity.run biTagReference fuel (BiTagInput.load TerminalOnlyObstruction.input) with
  | none => rfl
  | some observation => exact (TerminalOnlyObstruction.result ⟨fuel, observation, h⟩).elim

end D5.S3.Quantum.Algebra.AffineWalsh.CircuitTick
