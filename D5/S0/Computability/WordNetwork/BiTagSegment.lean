/- GID: D5/S0/Computability/WordNetwork/BiTagSegment
   generality: I
   mirror-B: D5/B/S0/Computability/WordNetwork/BiTagSegment
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S0/Computability/WordNetwork/BiTagSegment.replay_first_halt; instance=D5/S0/Computability/WordNetwork/BiTagSegment.shortAcceptance
   digest: Rows of the fixed six-state table replay against the complete word tape. -/

module

public import D5.S0.Computability.WordNetwork.Simulation

@[expose] public section

namespace D5.S0.Computability.WordNetwork.BiTagSegment

def program : Program 6 := compile biTagReference (by decide)

structure Row where
  state : Word
  scan : Word
  next : Word
  operation : Word
  deriving DecidableEq

/-- Select the two serialized words using the current state and actual scanned word. -/
def readRow (c : Config) : Option Row :=
  if hq : c.state.val < 6 then
    if hs : c.tape.scan.val < 4 then
      let words := (program.wordTable.get ⟨c.state.val, hq⟩).get ⟨c.tape.scan.val, hs⟩
      some ⟨c.state, c.tape.scan, words.1, words.2⟩
    else none
  else none

/-- The original row fields must agree before the decoded action can affect the tape. -/
def rowTick (c : Config) (r : Row) : Option Outcome :=
  (readRow c).bind fun expected =>
    if r = expected then
      (Instruction.ofWords (r.next, r.operation) : Option (Instruction 6)).map fun ins =>
        match ins with
        | .halt b => .halt b c.tape
        | .move s d q => .next ⟨Fin.castLE (by decide) q, c.tape.update s d⟩
    else none

/-- A row agrees exactly with the selected words and the resulting ordinary tick. -/
theorem rowTick_iff (c : Config) (r : Row) (outcome : Outcome) :
    rowTick c r = some outcome ↔ readRow c = some r ∧ tick program c = outcome := by
  unfold rowTick readRow
  split <;> rename_i hq
  · split <;> rename_i hs
    · let q : Fin 6 := ⟨c.state.val, hq⟩
      let s : Fin 4 := ⟨c.tape.scan.val, hs⟩
      let words := (program.wordTable.get q).get s
      let expected : Row := ⟨c.state, c.tape.scan, words.1, words.2⟩
      change (if r = expected then
        (Instruction.ofWords (r.next, r.operation) : Option (Instruction 6)).map fun ins =>
          match ins with
          | .halt b => Outcome.halt b c.tape
          | .move a d i => Outcome.next ⟨Fin.castLE (by decide) i, c.tape.update a d⟩
        else none) = some outcome ↔ some expected = some r ∧ tick program c = outcome
      by_cases h : r = expected
      · subst r
        simp only [true_and]
        change (Instruction.ofWords words : Option (Instruction 6)).map (fun ins =>
          match ins with
          | .halt b => Outcome.halt b c.tape
          | .move a d i => Outcome.next ⟨Fin.castLE (by decide) i, c.tape.update a d⟩
          ) = some outcome ↔ tick program c = outcome
        rw [show Instruction.ofWords words = some ((program.rom.get q).get s) from
          program.wordTable_read q s]
        have picked : program.rom[c.state.val][c.tape.scan.val] = (program.rom.get q).get s := rfl
        simp only [Option.map_some, Option.some.injEq, tick, dite_eq_left hq, dite_eq_left hs, picked]
        cases (program.rom.get q).get s <;> rfl
      · have h' : expected ≠ r := Ne.symm h
        simp [h, h']
    · simp
  · simp

abbrev End := Config ⊕ (Bool × Tape)

/-- Replay exact rows. A halt consumes its row, and must be the last row. -/
def replay (c : Config) : List Row → Option End
  | [] => some (.inl c)
  | r :: rows =>
    match rowTick c r with
    | some (.next next) => replay next rows
    | some (.halt b t) => if rows.isEmpty then some (.inr (b, t)) else none
    | some (.invalid _) | none => none

/-- Nonterminal segments include the entire last configuration and use every row. -/
theorem replay_prefix (c last : Config) (rows : List Row)
    (accepted : replay c rows = some (.inl last)) :
    Advances program rows.length c last := by
  induction rows generalizing c with
  | nil =>
      have eq : c = last := by simpa [replay] using accepted
      subst last
      exact .zero c
  | cons row rows ih =>
      cases hrow : rowTick c row with
      | none => simp [replay, hrow] at accepted
      | some outcome =>
          cases outcome with
          | invalid f => simp [replay, hrow] at accepted
          | halt b t => cases rows <;> simp [replay, hrow] at accepted
          | next next =>
              have rest : replay next rows = some (.inl last) := by
                simpa [replay, hrow] using accepted
              exact .more ((rowTick_iff c row _).mp hrow).2 (ih next rest)

/-- A terminal segment reaches its first halt at its last row. -/
theorem replay_first_halt (c : Config) (rows : List Row) (b : Bool) (t : Tape)
    (accepted : replay c rows = some (.inr (b, t))) :
    run program rows.length c = some (.inr (b, t)) ∧
      run program (rows.length - 1) c = none := by
  induction rows generalizing c with
  | nil => simp [replay] at accepted
  | cons row rows ih =>
      cases hrow : rowTick c row with
      | none => simp [replay, hrow] at accepted
      | some outcome =>
          have ht := ((rowTick_iff c row outcome).mp hrow).2
          cases outcome with
          | invalid f => simp [replay, hrow] at accepted
          | halt decision final =>
              cases rows with
              | nil =>
                  have eq : some (Sum.inr (decision, final) : End) = some (.inr (b, t)) :=
                    by simpa [replay, hrow] using accepted
                  cases eq
                  exact ⟨by simp [run, ht], rfl⟩
              | cons r rest => simp [replay, hrow] at accepted
          | next next =>
              cases rows with
              | nil => simp [replay, hrow] at accepted
              | cons r rest =>
                  have tail : replay next (r :: rest) = some (.inr (b, t)) := by
                    simpa [replay, hrow] using accepted
                  obtain ⟨yes, before⟩ := ih next tail
                  exact ⟨by simpa [run, ht] using yes, by simpa [run, ht] using before⟩

/-- A verified prefix can be followed at its exact final configuration. A
terminal segment has no continuation with additional rows. -/
theorem replay_append (c : Config) (rows suffix : List Row) :
    replay c (rows ++ suffix) =
      match replay c rows with
      | some (.inl last) => replay last suffix
      | some (.inr terminal) => if suffix.isEmpty then some (.inr terminal) else none
      | none => none := by
  induction rows generalizing c with
  | nil => rfl
  | cons row rows ih =>
      cases h : rowTick c row with
      | none => simp [replay, h]
      | some outcome =>
          cases outcome with
          | invalid f => simp [replay, h]
          | next next => simpa [replay, h] using ih next
          | halt b t => cases rows <;> cases suffix <;> simp [replay, h]

private theorem selected_row (c : Config) (outcome : Outcome)
    (checked : c.state.val < 6 ∧ c.tape.scan.val < 4)
    (action : tick program c = outcome) :
    ∃ row, rowTick c row = some outcome := by
  obtain ⟨hq, hs⟩ := checked
  let words := (program.wordTable.get ⟨c.state.val, hq⟩).get ⟨c.tape.scan.val, hs⟩
  let r : Row := ⟨c.state, c.tape.scan, words.1, words.2⟩
  refine ⟨r, (rowTick_iff c r outcome).2 ⟨?_, action⟩⟩
  simp [readRow, hq, hs]
  rfl

private theorem selected_of_halt (c : Config) (b : Bool) (t : Tape)
    (action : tick program c = .halt b t) :
    c.state.val < 6 ∧ c.tape.scan.val < 4 := by
  by_cases hq : c.state.val < 6
  · by_cases hs : c.tape.scan.val < 4
    · exact ⟨hq, hs⟩
    · simp [tick, hq, hs] at action
  · simp [tick, hq] at action

private theorem selected_of_next (c next : Config) (action : tick program c = .next next) :
    c.state.val < 6 ∧ c.tape.scan.val < 4 := by
  by_cases hq : c.state.val < 6
  · by_cases hs : c.tape.scan.val < 4
    · exact ⟨hq, hs⟩
    · simp [tick, hq, hs] at action
  · simp [tick, hq] at action

/-- Any finite nonterminal prefix of the reference produces exact table rows. -/
theorem replay_of_prefix {n : Nat} {c last : Config}
    (steps : Advances program n c last) :
    ∃ rows, rows.length = n ∧ replay c rows = some (.inl last) := by
  induction steps with
  | zero c => exact ⟨[], rfl, rfl⟩
  | @more n c next last h _ ih =>
      obtain ⟨rows, size, accepted⟩ := ih
      obtain ⟨row, actual⟩ := selected_row c _ (selected_of_next c next h) h
      exact ⟨row :: rows, by simp [size], by simp [replay, actual, accepted]⟩

/-- An actual halt at the first successful fuel budget also produces rows. -/
theorem replay_of_first_halt (fuel : Nat) (c : Config) (b : Bool) (t : Tape)
    (halted : run program fuel c = some (.inr (b, t)))
    (earlier : run program (fuel - 1) c = none) :
    ∃ rows, rows.length = fuel ∧ replay c rows = some (.inr (b, t)) := by
  induction fuel generalizing c with
  | zero => simp [run] at halted
  | succ n ih =>
      cases act : tick program c with
      | invalid f => simp [run, act] at halted
      | halt decision final =>
          have eq : some (Sum.inr (decision, final) : Fault ⊕ (Bool × Tape)) =
              some (.inr (b, t)) := by simpa [run, act] using halted
          cases eq
          cases n with
          | zero =>
              obtain ⟨row, hr⟩ := selected_row c _ (selected_of_halt c b t act) act
              exact ⟨[row], rfl, by simp [replay, hr]⟩
          | succ n => simp [run, act] at earlier
      | next next =>
          cases n with
          | zero => simp [run, act] at halted
          | succ k =>
              obtain ⟨rows, len, rest⟩ :=
                ih next (by simpa [run, act] using halted) (by simpa [run, act] using earlier)
              obtain ⟨row, hr⟩ := selected_row c _ (selected_of_next c next act) act
              exact ⟨row :: rows, by simp [len], by simp [replay, hr, rest]⟩

-- Identical state and scan words need not give identical segment boundaries.
example :
    replay ⟨0, ⟨[], []⟩⟩ [⟨0, 0, 0, 7⟩] = some (.inl ⟨0, ⟨[], [0, 3]⟩⟩) ∧
      replay ⟨0, ⟨[1], []⟩⟩ [⟨0, 0, 0, 7⟩] = some (.inl ⟨0, ⟨[], [1, 3]⟩⟩) := by
  have first : rowTick ⟨0, ⟨[], []⟩⟩ ⟨0, 0, 0, 7⟩ =
      some (.next ⟨0, ⟨[], [0, 3]⟩⟩) := (rowTick_iff _ _ _).2 ⟨by decide +kernel, rfl⟩
  have second : rowTick ⟨0, ⟨[1], []⟩⟩ ⟨0, 0, 0, 7⟩ =
      some (.next ⟨0, ⟨[], [1, 3]⟩⟩) := (rowTick_iff _ _ _).2 ⟨by decide +kernel, rfl⟩
  exact ⟨by simp [replay, first], by simp [replay, second]⟩


/-- The two-row certificate starts with a write and move, then halts true
and retains the complete terminal tape. -/
def shortAcceptance :
    { rows : List Row //
        replay ⟨4, ⟨[], [2]⟩⟩ rows = some (.inr (true, ⟨[], [0, 1]⟩)) ∧
        run program rows.length ⟨4, ⟨[], [2]⟩⟩ = some (.inr (true, ⟨[], [0, 1]⟩)) ∧
        run program (rows.length - 1) ⟨4, ⟨[], [2]⟩⟩ = none } := by
  let shortStart : Config := ⟨4, ⟨[], [2]⟩⟩
  let shortMiddle : Config := ⟨5, ⟨[], [0, 1]⟩⟩
  let move : Row := ⟨4, 2, 5, 5⟩
  let stop : Row := ⟨5, 0, 0, 13⟩
  have moveOk : rowTick shortStart move = some (.next shortMiddle) :=
    (rowTick_iff _ _ _).mpr ⟨by decide +kernel, rfl⟩
  have stopOk : rowTick shortMiddle stop = some (.halt true shortMiddle.tape) :=
    (rowTick_iff _ _ _).mpr ⟨by decide +kernel, rfl⟩
  have accepted : replay shortStart [move, stop] = some (.inr (true, ⟨[], [0, 1]⟩)) := by
    simp [replay, moveOk, stopOk, shortMiddle]
  exact ⟨[move, stop], accepted, replay_first_halt shortStart [move, stop] _ _ accepted⟩

end D5.S0.Computability.WordNetwork.BiTagSegment
