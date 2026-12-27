/- GID: D5/S0/Computability/WordNetwork/BiTagSourceAdapter
   generality: G
   mirror-B: none(waiver:unbounded-symbolic-proof)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The actual bi-tag step realizes clockwise execution on inputs admitted by the loader. -/

import D5.S0.Computability.WordNetwork.BiTagClockwise
import D5.S0.Computability.WordNetwork.BiTagSource

/-! Connect the concrete source step and loader to the clockwise reduction. -/

namespace D5.S0.Computability.WordNetwork.BiTagSourceAdapter

open BiTagClockwise

/-- The source consumes the very table stored in the input word. A working
tag selects its original row, and only the last tag can halt at the front. -/
theorem source_rules {q n : Nat} (table : Table q n) :
    Rules table BiTagSource.sourceStep := by
  constructor
  · intro state a pending seen
    rfl
  · intro state a tail
    have working : state.castSucc.val + 1 ≠ n + 2 := by
      have bound := state.isLt
      rw [Fin.val_castSucc]
      omega
    unfold encode word BiTagClockwise.Config.ring
    simp only [BiTagSource.sourceStep]
    split
    · rename_i h
      exact (working h).elim
    · have row : (⟨state.castSucc.val, by simpa only [Fin.val_castSucc] using state.isLt⟩ :
          Fin (n + 1)) = state := Fin.ext rfl
      rw [row]
      cases table state a <;> rfl
  · intro a tail
    let input := encode table ⟨terminal n, a, tail⟩
    have before : input.beforeTag = [] := rfl
    have last : input.tag.val + 1 = n + 2 := rfl
    change BiTagSource.sourceStep input = _
    have spec := BiTagSource.source_step_spec input
    cases result : BiTagSource.sourceStep input with
    | inl w =>
      rw [result] at spec
      have value : w = BiTagSource.dataword input := spec.2.2
      exact congrArg Sum.inl value
    | inr next =>
      rw [result] at spec
      have running : input.beforeTag ≠ [] ∨ input.tag.val + 1 ≠ n + 2 := spec.1
      exact (running.elim (fun h => h before) (fun h => h last)).elim

/-- The input has a working tag and a terminal tag even for n = 0.
The scanned letter witnesses nonemptiness, including when the tail is empty. -/
theorem admitted_input {q n : Nat} (table : Table q n) (c : BiTagClockwise.Config q n) :
    2 ≤ n + 2 ∧ (encode table c).afterTag ≠ [] ∧
    BiTagSource.loadInitial (encode table c) = some (BiTagInput.load (encode table c)) ∧
    BiTagSource.decodeRight q (n + 2) (BiTagInput.load (encode table c)).tape.right =
      some ([], c.state, c.ring) := by
  have tags : 2 ≤ n + 2 := by omega
  refine ⟨tags, ?_, ?_, BiTagSource.decode_loaded (encode table c)⟩
  · simp [encode, word, BiTagClockwise.Config.ring]
  · simp only [BiTagSource.loadInitial, ite_eq_left tags]

/-- The raw terminal word and the original Boolean observation agree at
every budget. Exhaustion remains none, distinct from an observed false. -/
theorem source_observation {q n : Nat} (table : Table q n) (fuel : Nat)
    (c : BiTagClockwise.Config q n) (observe : BiTagClockwise.Config q n → Bool) :
    runSource BiTagSource.sourceStep fuel (encode table c) =
      (runClockwise table fuel c).map haltWord ∧
    ((runSource BiTagSource.sourceStep fuel (encode table c)).bind decodeHalt).map observe =
      (runClockwise table fuel c).map observe := by
  obtain ⟨wordResult, decoded⟩ := BiTagClockwise.run_encode (source_rules table) fuel c
  exact ⟨wordResult, congrArg (Option.map observe) decoded⟩

end D5.S0.Computability.WordNetwork.BiTagSourceAdapter
