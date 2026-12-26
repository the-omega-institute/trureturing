/- GID: D5/S0/Computability/WordNetwork/Tape
   generality: G
   mirror-B: D5/B/S0/Computability/WordNetwork/Tape
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Local word-tape transitions preserve legality and have a finite growth bound. -/

module

public import Init
import Lean.Elab.Tactic.Omega

@[expose] public section

namespace D5.S0.Computability.WordNetwork

abbrev Word := Fin 4096

/-- The represented interval is split at the head, nearest cells first.
The first right cell is scanned. Absent cells are blank, with code zero. -/
structure Tape where
  left : List Word
  right : List Word

inductive Direction where
  | stay | left | right

namespace Tape

def size (t : Tape) : Nat := t.left.length + t.right.length

def Valid (t : Tape) : Prop :=
  (∀ w ∈ t.left, w.val < 4) ∧ (∀ w ∈ t.right, w.val < 4)

def scan (t : Tape) : Word := t.right.headD 0

/-- Overwrite the scanned cell and move the head. Prefix insertion and
removal act only at the head. No global traversal is part of a tick. -/
def update (t : Tape) (s : Fin 4) (d : Direction) : Tape :=
  let written := Fin.castLE (show 4 ≤ 4096 by decide) s
  match d with
  | .stay => ⟨t.left, written :: t.right.tail⟩
  | .left => ⟨t.left.tail, t.left.headD 0 :: written :: t.right.tail⟩
  | .right => ⟨written :: t.left, t.right.tail⟩

private theorem valid_tail (cells : List Word) (h : ∀ w ∈ cells, w.val < 4) :
    ∀ w ∈ cells.tail, w.val < 4 := by
  cases cells with
  | nil => simp
  | cons a rest => exact fun w hw => h w (List.mem_cons_of_mem a hw)

private theorem valid_head (cells : List Word) (h : ∀ w ∈ cells, w.val < 4) :
    (cells.headD 0).val < 4 := by
  cases cells with
  | nil => decide
  | cons a rest => exact h a (by simp)

private theorem valid_cons (a : Word) (ha : a.val < 4)
    (cells : List Word) (h : ∀ w ∈ cells, w.val < 4) :
    ∀ w ∈ a :: cells, w.val < 4 := by
  intro w hw
  rcases List.mem_cons.mp hw with rfl | hmem
  · exact ha
  · exact h w hmem

private theorem update_valid (t : Tape) (h : t.Valid) (s : Fin 4) (d : Direction) :
    (t.update s d).Valid := by
  have hs : (Fin.castLE (show 4 ≤ 4096 by decide) s).val < 4 := s.isLt
  have hr := valid_tail t.right h.2
  have hw := valid_cons (Fin.castLE (show 4 ≤ 4096 by decide) s) hs t.right.tail hr
  cases d with
  | stay => exact ⟨h.1, hw⟩
  | left =>
    exact ⟨valid_tail t.left h.1,
      valid_cons (t.left.headD 0) (valid_head t.left h.1) _ hw⟩
  | right => exact ⟨valid_cons (Fin.castLE (show 4 ≤ 4096 by decide) s) hs t.left h.1, hr⟩

/-- The maximum growth occurs on a left move from the empty tape. Once
there is a represented cell, each instruction adds at most one cell. -/
private theorem update_size (t : Tape) (s : Fin 4) (d : Direction) :
    t.size ≤ (t.update s d).size ∧
      (t.update s d).size ≤ t.size + (if t.size = 0 then 2 else 1) := by
  rcases t with ⟨l, r⟩
  cases l <;> cases r <;> cases d <;> simp [size, update] <;> omega

end Tape

structure Config where
  state : Word
  tape : Tape

def Config.Valid (states : Nat) (c : Config) : Prop :=
  c.state.val < states ∧ c.tape.Valid

inductive Instruction (states : Nat) where
  | halt (decision : Bool)
  | move (write : Fin 4) (direction : Direction) (next : Fin states)
namespace Instruction

/-- A first word stores the next state, or zero at a halt. The second word
stores one of the twelve direction/symbol pairs or two halting decisions. -/
def toWords {states : Nat} (fits : states ≤ 4096) :
    Instruction states → Word × Word
  | .halt false => (0, 12)
  | .halt true => (0, 13)
  | .move s d q =>
    let opcode := match d with
      | .stay => Fin.castLE (show 4 ≤ 4096 by decide) s
      | .left => ⟨4 + s.val, by omega⟩
      | .right => ⟨8 + s.val, by omega⟩
    (Fin.castLE fits q, opcode)

/-- Unused operation tags, out-of-range state indices and noncanonical halt
records are rejected. -/
def ofWords {states : Nat} (words : Word × Word) : Option (Instruction states) :=
  let (state, tag) := words
  if ht : tag.val < 12 then
    if hq : state.val < states then
      let symbol : Fin 4 := ⟨tag.val % 4, Nat.mod_lt _ (by decide)⟩
      let dir := if tag.val < 4 then .stay else if tag.val < 8 then .left else .right
      some (.move symbol dir ⟨state.val, hq⟩)
    else none
  else if state.val = 0 then
    if tag.val = 12 then some (.halt false)
    else if tag.val = 13 then some (.halt true)
    else none
  else none

/-- Every instruction of a finite table fitting the state word can be stored
losslessly in exactly two words. -/
theorem ofWords_toWords {states : Nat} (fits : states ≤ 4096) (i : Instruction states) :
    ofWords (toWords fits i) = some i := by
  cases i with
  | halt b => cases b <;> rfl
  | move s d q =>
    have hs := s.isLt
    have hq := q.isLt
    cases d with
    | stay =>
      have htag : s.val < 12 := by omega
      have heq : (⟨s.val % 4, by omega⟩ : Fin 4) = s := Fin.ext (Nat.mod_eq_of_lt hs)
      simp only [toWords, ofWords, Fin.val_castLE, dite_eq_left htag, dite_eq_left hq,
        heq, Fin.eta]
      change some (Instruction.move s (if s.val < 4 then .stay else if s.val < 8 then .left else .right) q) = _
      simp only [ite_eq_left hs]
    | left =>
      have htag : 4 + s.val < 12 := by omega
      have hleft : 4 + s.val < 8 := by omega
      have hstay : ¬ 4 + s.val < 4 := by omega
      have heq : (⟨(4 + s.val) % 4, by omega⟩ : Fin 4) = s := Fin.ext (by change (_ + s.val) % 4 = s.val; omega)
      simp only [toWords, ofWords, Fin.val_castLE, dite_eq_left htag, dite_eq_left hq,
        heq, Fin.eta]
      change some (Instruction.move s (if 4 + s.val < 4 then .stay else if 4 + s.val < 8 then .left else .right) q) = _
      simp only [ite_eq_right hstay, ite_eq_left hleft]
    | right =>
      have htag : 8 + s.val < 12 := by omega
      have hleft : ¬ 8 + s.val < 8 := by omega
      have hstay : ¬ 8 + s.val < 4 := by omega
      have heq : (⟨(8 + s.val) % 4, by omega⟩ : Fin 4) = s := Fin.ext (by change (_ + s.val) % 4 = s.val; omega)
      simp only [toWords, ofWords, Fin.val_castLE, dite_eq_left htag, dite_eq_left hq,
        heq, Fin.eta]
      change some (Instruction.move s (if 8 + s.val < 4 then .stay else if 8 + s.val < 8 then .left else .right) q) = _
      simp only [ite_eq_right hstay, ite_eq_right hleft]

end Instruction


/-- The table is immutable. Its two finite indices select one instruction. -/
structure Program (states : Nat) where
  fits : states ≤ 4096
  start : Fin states
  rom : Vector (Vector (Instruction states) 4) states

/-- The serialized table has four rows of instructions per state and two
words per entry. This counts words in the encoding, not Lean heap cells. -/
def Program.wordTable {states : Nat} (p : Program states) :
    Vector (Vector (Word × Word) 4) states :=
  p.rom.map (fun row => row.map (Instruction.toWords p.fits))

/-- Reading the two-word entry at the same pair of indices recovers the
logical instruction used by the local update. -/
theorem Program.wordTable_read {states : Nat} (p : Program states)
    (q : Fin states) (s : Fin 4) :
    Instruction.ofWords (p.wordTable.get q |>.get s) = some (p.rom.get q |>.get s) := by
  change Instruction.ofWords (p.wordTable[q.val][s.val]) = some (p.rom[q.val][s.val])
  simp only [Program.wordTable, Vector.getElem_map, Instruction.ofWords_toWords]

inductive Fault where
  | state | symbol

inductive Outcome where
  | next (c : Config)
  | halt (decision : Bool) (tape : Tape)
  | invalid (fault : Fault)

/-- This is a bit-input loader. The head starts at the first input bit,
or reads implicit blank if the input is empty. -/
def initial {states : Nat} (program : Program states) (input : List Bool) : Config :=
  ⟨⟨program.start.val, Nat.lt_of_lt_of_le program.start.isLt program.fits⟩,
    ⟨[], input.map (fun b => if b then 2 else 1)⟩⟩

/-- Only the state and the scanned symbol select an instruction. Malformed
words farther from the head can be discovered when they are scanned. -/
def tick {states : Nat} (program : Program states) (c : Config) : Outcome :=
  if hstate : c.state.val < states then
    if hsym : c.tape.scan.val < 4 then
      match program.rom[c.state.val][c.tape.scan.val] with
      | .halt b => .halt b c.tape
      | .move s d q =>
        .next ⟨⟨q.val, Nat.lt_of_lt_of_le q.isLt program.fits⟩, c.tape.update s d⟩
    else .invalid .symbol
  else .invalid .state

/-- Finite input starts in the valid subspace and occupies one tape word per bit. -/
theorem initial_valid {states : Nat} (program : Program states) (input : List Bool) :
    (initial program input).Valid states ∧ (initial program input).tape.size = input.length := by
  refine ⟨⟨program.start.isLt, ?_⟩, by simp [initial, Tape.size]⟩
  constructor
  · simp [initial]
  · intro w hw
    change w ∈ input.map (fun b => (if b then 2 else 1 : Word)) at hw
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hw
    cases b <;> decide

/-- A valid tick either halts or preserves validity and the head-local
growth bound. In particular, a valid configuration cannot fault. -/
theorem tick_valid {states : Nat} (p : Program states) (c : Config)
    (h : c.Valid states) :
    match tick p c with
    | .next next =>
      next.Valid states ∧ c.tape.size ≤ next.tape.size ∧
        next.tape.size ≤ c.tape.size + (if c.tape.size = 0 then 2 else 1)
    | .halt _ tape => tape = c.tape
    | .invalid _ => False := by
  have hs : c.tape.scan.val < 4 := Tape.valid_head c.tape.right h.2.2
  simp only [tick, dite_eq_left h.1, dite_eq_left hs]
  have hq : c.state.val < states := h.1
  cases p.rom[c.state.val][c.tape.scan.val] with
  | halt b => rfl
  | move s d q =>
    exact ⟨⟨q.isLt, Tape.update_valid c.tape h.2 s d⟩, Tape.update_size c.tape s d⟩

/-- A path measures successful transitions. A halt or a fault cannot be
counted as a successful transition, and fuel exhaustion is external. -/
inductive Advances {states : Nat} (p : Program states) : Nat → Config → Config → Prop
  | zero (c : Config) : Advances p 0 c c
  | more {n c next last} : tick p c = .next next → Advances p n next last →
      Advances p (n + 1) c last

/-- From any valid finite configuration, every finite prefix remains valid.
The first expansion from an empty tape can cost one extra word. -/
theorem advances_valid {states : Nat} {p : Program states} {n : Nat} {c last : Config}
    (run : Advances p n c last) (h : c.Valid states) :
    last.Valid states ∧
      last.tape.size ≤ c.tape.size + n + (if c.tape.size = 0 ∧ n ≠ 0 then 1 else 0) := by
  induction run with
  | zero c => simpa using h
  | @more n c next last step _ ih =>
    have hstep := tick_valid p c h
    rw [step] at hstep
    obtain ⟨hnext, hmono, hbound⟩ := hstep
    obtain ⟨hlast, hrest⟩ := ih hnext
    refine ⟨hlast, ?_⟩
    by_cases hc : c.tape.size = 0
    · by_cases hn : next.tape.size = 0
      · simp [hc, hn] at hrest ⊢
        split at hrest <;> omega
      · simp [hc] at hbound ⊢
        simp [hn] at hrest
        omega
    · have hn : next.tape.size ≠ 0 := by omega
      simp [hc] at hbound ⊢
      simp [hn] at hrest
      omega

end D5.S0.Computability.WordNetwork
