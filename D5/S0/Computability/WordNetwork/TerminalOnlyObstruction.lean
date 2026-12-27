/- GID: D5/S0/Computability/WordNetwork/TerminalOnlyObstruction
   generality: I
   mirror-B: D5/B/S0/Computability/WordNetwork/TerminalOnlyObstruction
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S0/Computability/WordNetwork/TerminalOnlyObstruction.claim; result=D5/S0/Computability/WordNetwork/TerminalOnlyObstruction.result; claim=D5/S0/Computability/WordNetwork/TerminalOnlyObstruction.claim
   digest: The terminal-only bi-tag input diverges under the empty-production-table layout. -/

module

public import D5.S0.Computability.WordNetwork.Simulation

@[expose] public section

namespace D5.S0.Computability.WordNetwork.TerminalOnlyObstruction

/-- One letter, one terminal tag and no nonterminal production. The dataword
starts with the terminal tag and the loader uses no spacer blocks. -/
def input : BiTagInput.Input 1 1 where
  productions := fun e _ => e.elim0
  beforeTag := []
  tag := 0
  afterTag := [0]
  hasLetter := Or.inr (by decide)
  spacerBlocks := 0

/-- The terminal-only dataword has a halting observation under this loader. -/
def claim : Prop :=
  ∃ fuel observation, Complexity.run biTagReference fuel (BiTagInput.load input) = some observation

section

private abbrev Cfg := Complexity.Config biTagReference

def afterMoves : Nat → Complexity.Config biTagReference → Option (Complexity.Config biTagReference)
  | 0, c => some c
  | n + 1, c =>
    match Complexity.step biTagReference c with
    | .inl _ => none
    | .inr next => afterMoves n next

theorem run_after_moves {n : Nat} {c last : Complexity.Config biTagReference} (more : Nat)
    (h : afterMoves n c = some last) :
    Complexity.run biTagReference (n + more) c = Complexity.run biTagReference more last := by
  induction n generalizing c with
  | zero =>
    have hc : c = last := Option.some.inj h
    subst c
    simp only [Nat.zero_add]
  | succ n ih =>
    rw [Nat.succ_add, Complexity.run_succ]
    cases hs : Complexity.step biTagReference c with
    | inl obs => simp [afterMoves, hs] at h
    | inr next =>
      exact ih (by simpa [afterMoves, hs] using h)

private def escaped (c : Cfg) : Bool :=
  c.state.val == 0 && c.tape.left.isEmpty && c.tape.read == .blank

private def escapedAfter (n : Nat) : Bool :=
  match afterMoves n (BiTagInput.load input) with
  | none => false
  | some c => escaped c

private theorem escaped_after_960 : escapedAfter 960 = true := by decide +kernel

private theorem infinite_blank_run (fuel : Nat) (rest : List Complexity.Symbol) :
    Complexity.run biTagReference fuel ⟨0, ⟨[], .blank :: rest⟩⟩ = none := by
  induction fuel generalizing rest with
  | zero => rfl
  | succ n ih =>
    change Complexity.run biTagReference n ⟨0, ⟨[], .blank :: .sep :: rest⟩⟩ = none
    exact ih (.sep :: rest)

private theorem escaped_run (fuel : Nat) (c : Cfg) (h : escaped c = true) :
    Complexity.run biTagReference fuel c = none := by
  simp only [escaped, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
  rcases c with ⟨state, left, right⟩
  have hs : state = 0 := Fin.ext h.1.1
  have hl : left = [] := h.1.2
  subst state left
  cases right with
  | nil =>
    cases fuel with
    | zero => rfl
    | succ n =>
      change Complexity.run biTagReference n ⟨0, ⟨[], [.blank, .sep]⟩⟩ = none
      exact infinite_blank_run n [.sep]
  | cons s rest =>
    have hs : s = .blank := h.2
    subst s
    exact infinite_blank_run fuel rest

end

/-- The fixed input cannot halt. At the witnessed head position every
remaining step sees another blank to its left and keeps the same state. -/
theorem result : ¬ claim := by
  rintro ⟨fuel, observation, h⟩
  obtain ⟨last, hlast, hes⟩ :
      ∃ last, afterMoves 960 (BiTagInput.load input) = some last ∧ escaped last = true := by
    have reached := escaped_after_960
    unfold escapedAfter at reached
    cases hc : afterMoves 960 (BiTagInput.load input) with
    | none => rw [hc] at reached; cases reached
    | some last => exact ⟨last, rfl, by simpa [hc] using reached⟩
  have hlong := Complexity.run_add biTagReference fuel 960 (BiTagInput.load input) observation h
  rw [Nat.add_comm fuel 960, run_after_moves fuel hlast, escaped_run fuel last hes] at hlong
  cases hlong

end D5.S0.Computability.WordNetwork.TerminalOnlyObstruction
