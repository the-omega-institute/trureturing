/- GID: D5/S0/Computability/WordNetwork/BiTagMacroSimulation
   generality: I
   mirror-B: D5/B/S0/Computability/WordNetwork/BiTagMacroSimulation
   mirror-E: none(waiver:fixed-machine-source-simulation)
   anchors: []
   utility: none
   digest: The six-state machine preserves continuing bi-tag steps and complete terminal observations. -/

import D5.S0.Computability.WordNetwork.BiTagPhases
import D5.S0.Computability.WordNetwork.BiTagSource
import D5.S0.Computability.WordNetwork.BiTagTerminalReadout
import D5.S0.Computability.WordNetwork.BiTagTerminalSuffix
import D5.S0.Computability.WordNetwork.BiTagClockwise
import Lean.Elab.Tactic.Omega

set_option autoImplicit false

namespace D5.S0.Computability.WordNetwork.BiTagMacroSimulation

open BiTagInput BiTagSource BiTagPhases
open BiTagClockwise (runSource)

/-- Every continuing step of the actual source has a positive synchronized
simulation. No machine run can halt at or before the completion of this
continuing path. The physical continuation retains the original table. -/
theorem source_continuation {q h : Nat} (p next : Input q h)
    (c : Complexity.Config biTagReference) (admitted : 2 ≤ h)
    (transition : sourceStep p = .inr next) (sync : Synchronized p c) :
    ∃ fuel after, 0 < fuel ∧ afterMoves fuel c = some after ∧ Synchronized next after ∧
      ∀ n, n ≤ fuel → Complexity.run biTagReference n c = none := by
  rcases p with ⟨rules, before, tag, after, present, spacer⟩
  cases before with
  | nil =>
    cases after with
    | nil => exact (present.elim (fun H => H rfl) (fun H => H rfl)).elim
    | cons a tail =>
      let p : Input q h := ⟨rules, [], tag, a :: tail, present, spacer⟩
      change sourceStep p = .inr next at transition
      change Synchronized p c at sync
      have spec := source_step_spec p
      rw [transition] at spec
      change (p.beforeTag ≠ [] ∨ p.tag.val + 1 ≠ h) ∧ _ at spec
      have live : tag.val + 1 ≠ h := spec.1.resolve_left (fun H => H rfl)
      let e : Fin (h - 1) := ⟨tag.val, by have bound := tag.isLt; omega⟩
      let expected := match rules e a with
        | .one first t =>
          { p with
            beforeTag := tail ++ [first]
            tag := t
            afterTag := []
            hasLetter := Or.inl (by simp) }
        | .two first second t =>
          { p with
            beforeTag := tail ++ [first, second]
            tag := t
            afterTag := []
            hasLetter := Or.inl (by simp) }
      have source : sourceStep p = .inr expected := by
        simp only [p, sourceStep, dif_neg live]
        change Sum.inr _ = Sum.inr expected
        cases entry : rules e a <;> simp only [expected, entry] <;> rfl
      have equal : expected = next := Sum.inr.inj (source.symm.trans transition)
      rw [← equal]
      exact nonterminal_tag_step p c e a tail rfl rfl rfl sync
  | cons a tail =>
    let p : Input q h := ⟨rules, a :: tail, tag, after, present, spacer⟩
    change sourceStep p = .inr next at transition
    change Synchronized p c at sync
    let expected := { p with
      beforeTag := tail
      afterTag := after ++ [a]
      hasLetter := Or.inr (by simp) }
    have source : sourceStep p = .inr expected := rfl
    have equal : expected = next := Sum.inr.inj (source.symm.trans transition)
    rw [← equal]
    exact synchronized_rotation p c a tail admitted rfl sync

private theorem physical_terminal {q h : Nat} (p : Input q h)
    (c : Complexity.Config biTagReference) (admitted : 2 ≤ h)
    (front : p.beforeTag = []) (last : p.tag.val + 1 = h) (sync : Synchronized p c) :
    ∃ fuel tape, Complexity.run biTagReference fuel c = some (true, tape) ∧
      BiTagTerminalReadout.decode q h tape = some (p.tag, p.afterTag) := by
  have letters : p.afterTag ≠ [] := p.hasLetter.resolve_left (fun H => H front)
  have qpos : 0 < q := by
    cases data : p.afterTag with
    | nil => exact (letters data).elim
    | cons a xs => exact Nat.zero_lt_of_lt a.isLt
  obtain ⟨fuel, tape, earlier, space, padding, ran, right⟩ :=
    synchronized_terminal_halts p c qpos admitted front last sync
  refine ⟨fuel, tape, ran, ?_⟩
  let marker := 8 * q * (h + 1) + 5 + 2 * space
  have positive : 0 < marker := by simp only [marker]; omega
  have sameTag : (⟨h - 1, by omega⟩ : Fin h) = p.tag := by
    apply Fin.ext
    change h - 1 = p.tag.val
    omega
  have t : tape = ⟨tape.left, (.blank :: ((b :: b :: earlier) ++ [sep, sep] ++
      List.replicate marker b ++ [sep] ++ p.afterTag.flatMap aData ++ [b, b, b])) ++
      List.replicate padding .blank⟩ := by
    cases tape with
    | mk left output =>
      simp only [Complexity.Tape.right] at right
      simpa only [marker, List.cons_append, List.append_assoc, List.singleton_append] using
        congrArg (fun right => (⟨left, right⟩ : Complexity.Tape)) right
  rw [t, BiTagTerminalSuffix.decode_ordinary_suffix h marker (by omega) positive, sameTag]

private theorem source_to_machine {q n : Nat} (p : Input q (n + 2))
    (c : Complexity.Config biTagReference) (sync : Synchronized p c)
    (fuel : Nat) (tag : Fin (n + 2)) (letters : List (Fin q))
    (result : runSource sourceStep fuel p = some ([], tag, letters)) :
    ∃ ticks tape, Complexity.run biTagReference ticks c = some (true, tape) ∧
      BiTagTerminalReadout.decode q (n + 2) tape = some (tag, letters) := by
  have admitted : 2 ≤ n + 2 := by omega
  induction fuel generalizing p c with
  | zero => simp [runSource] at result
  | succ fuel ih =>
    cases step : sourceStep p with
    | inl halted =>
      have spec := source_step_spec p
      rw [step] at spec
      change p.beforeTag = [] ∧ p.tag.val + 1 = n + 2 ∧ halted = dataword p at spec
      obtain ⟨front, last, value⟩ := spec
      have got : dataword p = ([], tag, letters) := by
        simpa only [runSource, step, value, Option.some.injEq] using result
      have pair : (p.tag, p.afterTag) = (tag, letters) := congrArg Prod.snd got
      obtain ⟨ticks, tape, ran, dec⟩ := physical_terminal p c admitted front last sync
      exact ⟨ticks, tape, ran, dec.trans (congrArg some pair)⟩
    | inr next =>
      obtain ⟨ticks, after, _, moved, synchronized, _⟩ := source_continuation p next c admitted step sync
      have rest : runSource sourceStep fuel next = some ([], tag, letters) := by
        simpa only [runSource, step] using result
      obtain ⟨remaining, tape, ran, dec⟩ := ih next after synchronized rest
      exact ⟨ticks + remaining, tape, (run_after_moves remaining moved).trans ran, dec⟩

/-- Every halt reached from a synchronized configuration is a true halt
with a decodable terminal word produced by the source execution. -/
theorem machine_halt_payload {q n : Nat} (p : Input q (n + 2))
    (c : Complexity.Config biTagReference) (sync : Synchronized p c)
    (fuel : Nat) (decision : Bool) (tape : Complexity.Tape)
    (ran : Complexity.run biTagReference fuel c = some (decision, tape)) :
    decision = true ∧ ∃ remaining tag letters,
      runSource sourceStep remaining p = some ([], tag, letters) ∧
      BiTagTerminalReadout.decode q (n + 2) tape = some (tag, letters) := by
  have admitted : 2 ≤ n + 2 := by omega
  induction fuel using Nat.strongRecOn generalizing p c with
  | ind fuel ih =>
    cases step : sourceStep p with
    | inl halted =>
      have spec := source_step_spec p
      rw [step] at spec
      change p.beforeTag = [] ∧ p.tag.val + 1 = n + 2 ∧ halted = dataword p at spec
      obtain ⟨front, last, value⟩ := spec
      obtain ⟨ticks, output, otherRun, dec⟩ := physical_terminal p c admitted front last sync
      have equal := Complexity.run_deterministic biTagReference c ran otherRun
      refine ⟨congrArg Prod.fst equal, 1, p.tag, p.afterTag, ?_, ?_⟩
      · simp only [runSource, step, value, dataword, front]
      · have sameTape : tape = output := congrArg Prod.snd equal
        rw [sameTape]
        exact dec
    | inr next =>
      obtain ⟨ticks, after, positive, moved, synchronized, beforeStop⟩ :=
        source_continuation p next c admitted step sync
      have before : ticks < fuel := by
        by_contra notBefore
        rw [beforeStop fuel (by omega)] at ran
        cases ran
      have afterRun : Complexity.run biTagReference (fuel - ticks) after = some (decision, tape) := by
        rw [← run_after_moves (fuel - ticks) moved, Nat.add_sub_of_le (Nat.le_of_lt before)]
        exact ran
      obtain ⟨trueHalt, remaining, tag, letters, decoded, read⟩ :=
        ih (fuel - ticks) (by omega) next after synchronized afterRun
      exact ⟨trueHalt, remaining + 1, tag, letters, by simp only [runSource, step, decoded], read⟩

/-- For any admitted synchronized configuration, the actual source and
fixed six-state machine give the same terminal tag and complete payload.
Their fuel budgets count different events. Either both eventually return
that payload or neither does. -/
theorem source_observation_iff {q n : Nat} (p : Input q (n + 2))
    (c : Complexity.Config biTagReference) (sync : Synchronized p c)
    (tag : Fin (n + 2)) (letters : List (Fin q)) :
    (∃ fuel, runSource sourceStep fuel p = some ([], tag, letters)) ↔
    ∃ ticks tape, Complexity.run biTagReference ticks c = some (true, tape) ∧
      BiTagTerminalReadout.decode q (n + 2) tape = some (tag, letters) := by
  constructor
  · rintro ⟨fuel, result⟩
    exact source_to_machine p c sync fuel tag letters result
  · rintro ⟨fuel, tape, ran, dec⟩
    obtain ⟨_, remaining, actualTag, actualLetters, source, observed⟩ :=
      machine_halt_payload p c sync fuel true tape ran
    have same := Option.some.inj (observed.symm.trans dec)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact ⟨remaining, source⟩

/-- The admitted original loader and compiled word program expose exactly
the terminal observations of the source computation. -/
theorem encoded_load_observation_iff {q n : Nat} (p : Input q (n + 2))
    (tag : Fin (n + 2)) (letters : List (Fin q)) :
    (∃ fuel, runSource sourceStep fuel p = some ([], tag, letters)) ↔
    ∃ ticks tape, WordNetwork.run (WordNetwork.compile biTagReference (by decide)) ticks
        (WordNetwork.encodeConfig biTagReference (by decide) (load p)) = some (.inr (true, tape)) ∧
      BiTagTerminalReadout.decodeWords q (n + 2) tape = some (tag, letters) := by
  rw [source_observation_iff p (load p) (load_synchronized p) tag letters]
  constructor
  · rintro ⟨ticks, tape, ran, dec⟩
    obtain ⟨encoded, runWord, decoded⟩ :=
      (BiTagTerminalReadout.word_observation_iff q (n + 2) ticks (load p) (tag, letters)).mp
        ⟨tape, ran, dec⟩
    exact ⟨ticks, encoded, runWord, decoded⟩
  · rintro ⟨ticks, encoded, ran, dec⟩
    obtain ⟨tape, runMachine, decoded⟩ :=
      (BiTagTerminalReadout.word_observation_iff q (n + 2) ticks (load p) (tag, letters)).mpr
        ⟨encoded, ran, dec⟩
    exact ⟨ticks, tape, runMachine, decoded⟩

/-- Every halt of the original compiled loader has a terminal observation.
This assertion does not assume the existence of a decoded result. -/
theorem encoded_halt_payload {q n : Nat} (p : Input q (n + 2))
    (ticks : Nat) (decision : Bool) (tape : WordNetwork.Tape)
    (ran : WordNetwork.run (WordNetwork.compile biTagReference (by decide)) ticks
        (WordNetwork.encodeConfig biTagReference (by decide) (load p)) =
          some (.inr (decision, tape))) :
    decision = true ∧ ∃ remaining tag letters,
      runSource sourceStep remaining p = some ([], tag, letters) ∧
      BiTagTerminalReadout.decodeWords q (n + 2) tape = some (tag, letters) := by
  rw [WordNetwork.run_encode] at ran
  cases original : Complexity.run biTagReference ticks (load p) with
  | none => simp only [original, Option.map_none, reduceCtorEq] at ran
  | some result =>
    obtain ⟨b, t⟩ := result
    rw [original, Option.map_some] at ran
    have same := Sum.inr.inj (Option.some.inj ran)
    have decisionEq : b = decision := congrArg Prod.fst same
    have tapeEq : WordNetwork.encodeTape t = tape := congrArg Prod.snd same
    obtain ⟨trueHalt, remaining, tag, letters, source, observed⟩ :=
      machine_halt_payload p (load p) (load_synchronized p) ticks b t original
    refine ⟨decisionEq.symm.trans trueHalt, remaining, tag, letters, source, ?_⟩
    rw [← tapeEq, BiTagTerminalReadout.decodeWords, WordNetwork.decode_encode_tape]
    exact observed

end D5.S0.Computability.WordNetwork.BiTagMacroSimulation
