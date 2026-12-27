/- GID: D5/S0/Computability/WordNetwork/BiTagClockwise
   generality: G
   mirror-B: D5/B/S0/Computability/WordNetwork/BiTagClockwise
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A clockwise finite-table machine compiles to bi-tag with an exact step budget and recoverable terminal ring. -/

import D5.S0.Computability.WordNetwork.Simulation
import Lean.Elab.Tactic.Omega

namespace D5.S0.Computability.WordNetwork.BiTagClockwise

open BiTagInput (Input Production)

abbrev TagWord (q h : Nat) := List (Fin q) × Fin h × List (Fin q)

/-- There are `n + 1` working states and one terminal state. A clockwise
instruction replaces the scanned letter by one or two letters and advances
to the old clockwise successor. Its table has the same rows as a production table. -/
abbrev Table (q n : Nat) := Fin (n + 1) → Fin q → Production q (n + 2)

/-- The nonempty ring is listed from its scanned letter clockwise. -/
structure Config (q n : Nat) where
  state : Fin (n + 2)
  head : Fin q
  tail : List (Fin q)

def Config.ring {q n : Nat} (c : Config q n) : List (Fin q) := c.head :: c.tail

def terminal (n : Nat) : Fin (n + 2) := Fin.last (n + 1)

def word {q n : Nat} (table : Table q n) (state : Fin (n + 2))
    (before after : List (Fin q)) (hasLetter : before ≠ [] ∨ after ≠ []) : Input q (n + 2) where
  productions := table
  beforeTag := before
  tag := state
  afterTag := after
  hasLetter := hasLetter
  spacerBlocks := 0

/-- A synchronized word starts with the state tag followed by the whole ring. -/
def encode {q n : Nat} (table : Table q n) (c : Config q n) : Input q (n + 2) :=
  word table c.state [] c.ring (Or.inr (by simp [Config.ring]))

def haltWord {q n : Nat} (c : Config q n) : TagWord q (n + 2) :=
  ([], c.state, c.ring)

/-- The terminal readout uses only the halted source word. -/
def decodeHalt {q n : Nat} : TagWord q (n + 2) → Option (Config q n)
  | ([], state, head :: tail) =>
    if state = terminal n then some ⟨state, head, tail⟩ else none
  | _ => none

private def writeSize {q h : Nat} : Production q h → Nat
  | .one _ _ => 1
  | .two _ _ _ => 2

private def shifted {q n : Nat} (state : Fin (n + 2)) (tail : List (Fin q))
    (first : Fin q) (extra : List (Fin q)) : Config q n :=
  match tail with
  | [] => ⟨state, first, extra⟩
  | a :: as => ⟨state, a, as ++ first :: extra⟩

private theorem shifted_ring {q n : Nat} (state : Fin (n + 2)) (tail : List (Fin q))
    (first : Fin q) (extra : List (Fin q)) :
    (shifted state tail first extra).ring = tail ++ first :: extra := by
  cases tail <;> rfl

private theorem shifted_state {q n : Nat} (state : Fin (n + 2)) (tail : List (Fin q))
    (first : Fin q) (extra : List (Fin q)) :
    (shifted state tail first extra).state = state := by
  cases tail <;> rfl

def execute {q n : Nat} (tail : List (Fin q)) : Production q (n + 2) → Config q n
  | .one a state => shifted state tail a []
  | .two a b state => shifted state tail a [b]

def charge {q n : Nat} (c : Config q n) (instruction : Production q (n + 2)) : Nat :=
  c.ring.length + writeSize instruction

private theorem charge_size {q n : Nat} (c : Config q n)
    (instruction : Production q (n + 2)) :
    charge c instruction = (execute c.tail instruction).ring.length + 1 := by
  have oldLength : c.ring.length = c.tail.length + 1 := rfl
  cases instruction <;>
    simp only [charge, oldLength, execute, shifted_ring, List.length_append, List.length_cons,
      List.length_nil, writeSize] <;> omega

private theorem charge_positive {q n : Nat} (c : Config q n)
    (instruction : Production q (n + 2)) : 0 < charge c instruction := by
  simp only [charge, Config.ring, List.length_cons]
  omega

def emitted {q n : Nat} (table : Table q n) (tail : List (Fin q)) :
    Production q (n + 2) → Input q (n + 2)
  | .one a state => word table state (tail ++ [a]) [] (Or.inl (by simp))
  | .two a b state => word table state (tail ++ [a, b]) [] (Or.inl (by simp))

abbrev SourceStep (q n : Nat) :=
  Input q (n + 2) → TagWord q (n + 2) ⊕ Input q (n + 2)

/-- These are the three source transitions needed by the reduction.
The adapter is a proof about the source implementation passed as `step`. -/
structure Rules {q n : Nat} (table : Table q n) (step : SourceStep q n) : Prop where
  rotate (state : Fin (n + 2)) (a : Fin q) (pending seen : List (Fin q)) :
    step (word table state (a :: pending) seen (Or.inl (by simp))) =
      .inr (word table state pending (seen ++ [a]) (Or.inr (by simp)))
  produce (state : Fin (n + 1)) (a : Fin q) (tail : List (Fin q)) :
    step (encode table ⟨state.castSucc, a, tail⟩) =
      .inr (emitted table tail (table state a))
  halt (a : Fin q) (tail : List (Fin q)) :
    step (encode table ⟨terminal n, a, tail⟩) = .inl ([], terminal n, a :: tail)

/-- Count only continuing source steps. A halt encountered earlier yields none. -/
def continueFor {q n : Nat} (step : SourceStep q n) :
    Nat → Input q (n + 2) → Option (Input q (n + 2))
  | 0, p => some p
  | k + 1, p =>
    match step p with
    | .inl _ => none
    | .inr next => continueFor step k next

def runSource {q n : Nat} (step : SourceStep q n) :
    Nat → Input q (n + 2) → Option (TagWord q (n + 2))
  | 0, _ => none
  | k + 1, p =>
    match step p with
    | .inl w => some w
    | .inr next => runSource step k next

private theorem rotated_nonempty {q : Nat} {pending seen : List (Fin q)}
    (hasLetter : pending ≠ [] ∨ seen ≠ []) : seen ++ pending ≠ [] := by
  cases seen with
  | nil => simpa using hasLetter
  | cons a as => simp

private theorem rotate_all {q n : Nat} {table : Table q n} {step : SourceStep q n}
    (rules : Rules table step) (state : Fin (n + 2)) (pending seen : List (Fin q))
    (hasLetter : pending ≠ [] ∨ seen ≠ []) :
    continueFor step pending.length (word table state pending seen hasLetter) =
      some (word table state [] (seen ++ pending) (Or.inr (rotated_nonempty hasLetter))) := by
  induction pending generalizing seen with
  | nil => simp [continueFor]
  | cons a pending ih =>
    rw [List.length_cons, continueFor, rules.rotate]
    simpa only [List.append_assoc, List.singleton_append] using
      ih (seen ++ [a]) (Or.inr (by simp))

private theorem after_emission {q n : Nat} {table : Table q n} {step : SourceStep q n}
    (rules : Rules table step) (tail : List (Fin q)) (instruction : Production q (n + 2)) :
    continueFor step (tail.length + writeSize instruction) (emitted table tail instruction) =
      some (encode table (execute tail instruction)) := by
  cases instruction with
  | one a state =>
    simpa only [List.length_append, List.length_cons, List.length_nil, List.nil_append,
      Nat.zero_add, writeSize, emitted, execute, encode, shifted_ring, shifted_state] using
      rotate_all rules state (tail ++ [a]) [] (Or.inl (by simp))
  | two a b state =>
    simpa only [List.length_append, List.length_cons, List.length_nil, List.nil_append,
      Nat.zero_add, writeSize, emitted, execute, encode, shifted_ring, shifted_state] using
      rotate_all rules state (tail ++ [a, b]) [] (Or.inl (by simp))

/-- One mixed production followed by letter rotations uses exactly the old
ring length plus the length of the write. Every step in that segment continues. -/
theorem macro_step {q n : Nat} {table : Table q n} {step : SourceStep q n}
    (rules : Rules table step) (state : Fin (n + 1)) (head : Fin q) (tail : List (Fin q)) :
    continueFor step (charge ⟨state.castSucc, head, tail⟩ (table state head))
      (encode table ⟨state.castSucc, head, tail⟩) =
      some (encode table (execute tail (table state head))) ∧
    charge ⟨state.castSucc, head, tail⟩ (table state head) =
      (execute tail (table state head)).ring.length + 1 := by
  refine ⟨?_, charge_size _ _⟩
  have hc : charge ⟨state.castSucc, head, tail⟩ (table state head) =
      (tail.length + writeSize (table state head)) + 1 := by
    simp only [charge, Config.ring, List.length_cons]
    omega
  rw [hc, continueFor, rules.produce]
  exact after_emission rules tail (table state head)

private theorem run_after {q n : Nat} {step : SourceStep q n}
    {spent : Nat} {p next : Input q (n + 2)} (h : continueFor step spent p = some next)
    (fuel : Nat) : runSource step (spent + fuel) p = runSource step fuel next := by
  induction spent generalizing p with
  | zero =>
    have hp : p = next := Option.some.inj h
    simp [hp]
  | succ spent ih =>
    rw [continueFor] at h
    rw [Nat.succ_add, runSource]
    cases hs : step p with
    | inl w => simp [hs] at h
    | inr p' => simpa only [hs] using ih (by simpa only [hs] using h)

private theorem run_before {q n : Nat} {step : SourceStep q n}
    {spent fuel : Nat} {p next : Input q (n + 2)} (h : continueFor step spent p = some next)
    (earlier : fuel < spent) : runSource step fuel p = none := by
  induction fuel generalizing spent p with
  | zero => rfl
  | succ fuel ih =>
    cases spent with
    | zero => omega
    | succ spent =>
      rw [continueFor] at h
      rw [runSource]
      cases hs : step p with
      | inl w => simp [hs] at h
      | inr p' => simpa only [hs] using ih (by simpa only [hs] using h) (by omega)

/-- Clockwise execution under a bi-tag budget. Each continuing instruction is
charged its mixed production and all rotations, and reading a terminal tag costs one. -/
def runClockwise {q n : Nat} (table : Table q n) (fuel : Nat) (c : Config q n) :
    Option (Config q n) :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    if h : c.state.val < n + 1 then
      let instruction := table ⟨c.state.val, h⟩ c.head
      let spent := charge c instruction
      if spent ≤ fuel + 1 then
        runClockwise table (fuel + 1 - spent) (execute c.tail instruction)
      else none
    else some c
termination_by fuel
decreasing_by
  have positive := charge_positive c (table ⟨c.state.val, h⟩ c.head)
  omega

private theorem run_word {q n : Nat} {table : Table q n} {step : SourceStep q n}
    (rules : Rules table step) (fuel : Nat) (c : Config q n) :
    runSource step fuel (encode table c) = (runClockwise table fuel c).map haltWord := by
  induction fuel using Nat.strongRecOn generalizing c with
  | ind fuel ih =>
    cases fuel with
    | zero => rw [runClockwise] <;> rfl
    | succ fuel =>
      rcases c with ⟨state, head, tail⟩
      by_cases running : state.val < n + 1
      · let working : Fin (n + 1) := ⟨state.val, running⟩
        let spent := charge ⟨state, head, tail⟩ (table working head)
        have segment : continueFor step spent (encode table ⟨state, head, tail⟩) =
            some (encode table (execute tail (table working head))) := by
          have sameState : working.castSucc = state := Fin.ext rfl
          simpa only [sameState, spent] using (macro_step rules working head tail).1
        have positive : 0 < spent := charge_positive _ _
        by_cases fits : spent ≤ fuel + 1
        · have splitFuel : fuel + 1 = spent + (fuel + 1 - spent) := by omega
          rw [runClockwise, dif_pos running]
          change _ = (if spent ≤ fuel + 1 then
            runClockwise table (fuel + 1 - spent) (execute tail (table working head))
            else none).map haltWord
          rw [if_pos fits]
          calc
            _ = runSource step (fuel + 1 - spent)
                (encode table (execute tail (table working head))) :=
              (congrArg (fun k => runSource step k (encode table ⟨state, head, tail⟩))
                splitFuel).trans (run_after segment _)
            _ = _ := ih _ (by omega) _
        · have early := run_before segment (show fuel + 1 < spent by omega)
          rw [runClockwise, dif_pos running]
          change _ = (if spent ≤ fuel + 1 then
            runClockwise table (fuel + 1 - spent) (execute tail (table working head))
            else none).map haltWord
          rw [if_neg fits, early] <;> rfl
      · have last : state = terminal n := by
          apply Fin.ext
          change state.val = n + 1
          have bound := state.isLt
          omega
        subst state
        rw [runClockwise, dif_neg running, runSource, rules.halt] <;> rfl

private theorem terminal_result {q n : Nat} (table : Table q n) (fuel : Nat) (c out : Config q n)
    (h : runClockwise table fuel c = some out) : out.state = terminal n := by
  induction fuel using Nat.strongRecOn generalizing c with
  | ind fuel ih =>
    cases fuel with
    | zero => rw [runClockwise] at h; cases h
    | succ fuel =>
      by_cases running : c.state.val < n + 1
      · rw [runClockwise, dif_pos running] at h
        let instruction := table ⟨c.state.val, running⟩ c.head
        let spent := charge c instruction
        change (if spent ≤ fuel + 1 then
          runClockwise table (fuel + 1 - spent) (execute c.tail instruction)
          else none) = some out at h
        by_cases fits : spent ≤ fuel + 1
        · rw [if_pos fits] at h
          have positive : 0 < spent := charge_positive _ _
          exact ih _ (by omega) _ h
        · rw [if_neg fits] at h
          cases h
      · rw [runClockwise, dif_neg running] at h
        have equal : c = out := Option.some.inj h
        subst out
        apply Fin.ext
        change c.state.val = n + 1
        have bound := c.state.isLt
        omega

/-- For every budget, the raw halt word and its decoded ring match the
clockwise execution. In particular no undecodable halt is hidden by the decoder. -/
theorem run_encode {q n : Nat} {table : Table q n} {step : SourceStep q n}
    (rules : Rules table step) (fuel : Nat) (c : Config q n) :
    runSource step fuel (encode table c) = (runClockwise table fuel c).map haltWord ∧
    (runSource step fuel (encode table c)).bind decodeHalt = runClockwise table fuel c := by
  have raw := run_word rules fuel c
  refine ⟨raw, ?_⟩
  rw [raw]
  cases observed : runClockwise table fuel c with
  | none => rfl
  | some out =>
    have stopped := terminal_result table fuel c out observed
    rcases out with ⟨state, head, tail⟩
    change state = terminal n at stopped
    change decodeHalt ([], state, head :: tail) = some (⟨state, head, tail⟩ : Config q n)
    simp [decodeHalt, stopped]

end D5.S0.Computability.WordNetwork.BiTagClockwise
