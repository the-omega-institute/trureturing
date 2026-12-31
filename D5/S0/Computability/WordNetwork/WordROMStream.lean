/- GID: D5/S0/Computability/WordNetwork/WordROMStream
   generality: G
   mirror-B: D5/B/S0/Computability/WordNetwork/WordROMStream
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A flat two-word ROM replays exactly the original finite word network for every configuration and fuel. -/

import D5.S0.Computability.WordNetwork.Simulation

set_option autoImplicit false

namespace D5.S0.Computability.WordNetwork.WordROMStream


/-- Serialize four adjacent instructions for each state, each in the original two-word format. -/
def encode {states : Nat} (p : Program states) : Vector (Word × Word) (states * 4) :=
  let table := p.wordTable
  Vector.ofFn fun i =>
    (table.get ⟨i.val / 4, by have hi := i.isLt; omega⟩).get
      ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩

private theorem indexed {states : Nat} (p : Program states) (q : Fin states) (s : Fin 4) :
    (encode p).get ⟨q.val * 4 + s.val, by have := q.isLt; have := s.isLt; omega⟩ =
      (p.wordTable.get q).get s := by
  change (encode p)[q.val * 4 + s.val] = _
  rw [encode, Vector.getElem_ofFn]
  congr 2
  · apply Fin.ext
    change (q.val * 4 + s.val) / 4 = q.val
    have h := s.isLt
    omega
  · change (q.val * 4 + s.val) % 4 = s.val
    have h := s.isLt
    omega

private def executeTick {states : Nat} (fits : states ≤ 4096)
    (rom : Vector (Word × Word) (states * 4)) (c : Config) : Outcome :=
  if hstate : c.state.val < states then
    if hsym : c.tape.scan.val < 4 then
      let address := c.state.val * 4 + c.tape.scan.val
      let instruction : Option (Instruction states) := Instruction.ofWords
        (rom.get ⟨address, by dsimp [address]; omega⟩)
      match instruction with
      | none => .invalid .symbol
      | some (.halt b) => .halt b c.tape
      | some (.move s d q) => .next ⟨Fin.castLE fits q, c.tape.update s d⟩
    else .invalid .symbol
  else .invalid .state

private theorem executeTick_eq {states : Nat} (p : Program states) (c : Config) :
    executeTick p.fits (encode p) c = tick p c := by
  by_cases hstate : c.state.val < states
  · by_cases hsym : c.tape.scan.val < 4
    · simp only [executeTick, tick, dite_eq_left hstate, dite_eq_left hsym]
      rw [indexed p ⟨_, hstate⟩ ⟨_, hsym⟩, Program.wordTable_read]
      have getEntry : (p.rom.get ⟨c.state.val, hstate⟩).get ⟨c.tape.scan.val, hsym⟩ =
          p.rom[c.state.val][c.tape.scan.val] := rfl
      rw [getEntry]
      cases p.rom[c.state.val][c.tape.scan.val] <;> rfl
    · simp [executeTick, tick, hstate, hsym]
  · simp [executeTick, tick, hstate]

def execute {states : Nat} (fits : states ≤ 4096)
    (rom : Vector (Word × Word) (states * 4)) :
    Nat → Config → Option (Fault ⊕ (Bool × Tape))
  | 0, _ => none
  | n + 1, c =>
    match executeTick fits rom c with
    | .next next => execute fits rom n next
    | .halt b t => some (.inr (b, t))
    | .invalid fault => some (.inl fault)

/-- Every bounded replay preserves the complete original halt or fault, with identical exhaustion. -/
theorem execute_eq {states : Nat} (p : Program states) (fuel : Nat) (c : Config) :
    execute p.fits (encode p) fuel c = run p fuel c := by
  induction fuel generalizing c with
  | zero => rfl
  | succ fuel ih =>
    simp only [execute, executeTick_eq]
    rw [show run p (fuel+1) c = match tick p c with
      | .next next => run p fuel next
      | .halt b t => some (.inr (b, t))
      | .invalid fault => some (.inl fault) from rfl]
    cases tick p c <;> simp [ih]


end D5.S0.Computability.WordNetwork.WordROMStream
