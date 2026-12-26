/- GID: D5/S0/Computability/WordNetwork/Simulation
   generality: G
   mirror-B: D5/B/S0/Computability/WordNetwork/Simulation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A word network with a finite local table exactly simulates a four-symbol tape machine. -/

module

public import D5.S0.Computability.WordNetwork.Tape
public import D5.S0.Computability.BinaryMachine.Machine

@[expose] public section

namespace D5.S0.Computability.WordNetwork

def symbolCode : Complexity.Symbol → Fin 4
  | .blank => 0
  | .bit false => 1
  | .bit true => 2
  | .sep => 3

def symbolOfCode : Fin 4 → Complexity.Symbol
  | ⟨0, _⟩ => .blank
  | ⟨1, _⟩ => .bit false
  | ⟨2, _⟩ => .bit true
  | _ => .sep

private theorem symbol_roundtrip (s : Complexity.Symbol) :
    symbolOfCode (symbolCode s) = s := by
  cases s with
  | blank | sep => rfl
  | bit b => cases b <;> rfl

def encodeCell (s : Complexity.Symbol) : Word :=
  ⟨(symbolCode s).val, Nat.lt_trans (symbolCode s).isLt (by decide)⟩

def decodeCell (w : Word) : Option Complexity.Symbol :=
  if h : w.val < 4 then some (symbolOfCode ⟨w.val, h⟩) else none

/-- The observation decoder can traverse a tape. No target transition calls it. -/
def decodeTape (t : Tape) : Option Complexity.Tape := do
  let l ← t.left.mapM decodeCell
  let r ← t.right.mapM decodeCell
  pure ⟨l, r⟩

def encodeTape (t : Complexity.Tape) : Tape :=
  ⟨t.left.map encodeCell, t.right.map encodeCell⟩

private theorem decode_cells (xs : List Complexity.Symbol) :
    (xs.map encodeCell).mapM decodeCell = some xs := by
  have cell (s : Complexity.Symbol) : decodeCell (encodeCell s) = some s := by
    unfold decodeCell
    rw [dite_eq_left (show (encodeCell s).val < 4 from (symbolCode s).isLt)]
    exact congrArg some (symbol_roundtrip s)
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.mapM_cons, cell, ih]

/-- Decoding recovers the entire source tape, including explicit blank cells
and the head position. -/
theorem decode_encode_tape (t : Complexity.Tape) :
    decodeTape (encodeTape t) = some t := by
  cases t with
  | mk l r => simp only [decodeTape, encodeTape, decode_cells]; rfl

def encodeDirection : Complexity.Move → Direction
  | .left => .left
  | .stay => .stay
  | .right => .right

/-- Translate a fixed finite control table. Target ticks consult only the
current state and symbol. -/
def compile (m : Complexity.Machine) (fits : m.states + 1 ≤ 4096) :
    Program (m.states + 1) where
  fits := fits
  start := m.start
  rom := Vector.ofFn fun q => Vector.ofFn fun s =>
    match m.code q (symbolOfCode s) with
    | .halt b => .halt b
    | .step s d q => .move (symbolCode s) (encodeDirection d) q

def encodeConfig (m : Complexity.Machine) (fits : m.states + 1 ≤ 4096)
    (c : Complexity.Config m) : Config :=
  ⟨⟨c.state.val, Nat.lt_of_lt_of_le c.state.isLt fits⟩, encodeTape c.tape⟩

/-- The network bit loader agrees with the source bit loader. -/
theorem initial_encode (m : Complexity.Machine) (fits : m.states + 1 ≤ 4096)
    (input : List Bool) :
    initial (compile m fits) input = encodeConfig m fits (Complexity.initial m input) := by
  simp only [initial, compile, encodeConfig, encodeTape, Complexity.initial,
    Complexity.Tape.ofInput, List.map_nil, List.map_map, Config.mk.injEq, Tape.mk.injEq,
    true_and]
  apply List.map_congr_left
  intro b _
  cases b <;> rfl

private theorem scan_encode (t : Complexity.Tape) :
    (encodeTape t).scan = encodeCell t.read := by
  rcases t with ⟨l, r⟩
  cases r <;> rfl

private theorem update_encode (t : Complexity.Tape) (s : Complexity.Symbol) (d : Complexity.Move) :
    (encodeTape t).update (symbolCode s) (encodeDirection d) =
      encodeTape ((t.write s).move d) := by
  rcases t with ⟨l, r⟩
  cases l <;> cases r <;> cases d <;> rfl

private theorem cells_valid (xs : List Complexity.Symbol) :
    ∀ w ∈ xs.map encodeCell, w.val < 4 := by
  intro w hw
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp hw
  exact (symbolCode s).isLt

/-- Encoding every finite source configuration, including an already
positioned head, produces a valid network. -/
theorem encode_config_valid (m : Complexity.Machine) (fits : m.states + 1 ≤ 4096)
    (c : Complexity.Config m) :
    (encodeConfig m fits c).Valid (m.states + 1) :=
  ⟨c.state.isLt, cells_valid c.tape.left, cells_valid c.tape.right⟩

/-- One executed source instruction takes exactly one target tick, including
halt. The target's halting observation consists of the decision and entire
encoded tape. -/
theorem tick_encode (m : Complexity.Machine) (fits : m.states + 1 ≤ 4096)
    (c : Complexity.Config m) :
    tick (compile m fits) (encodeConfig m fits c) =
      Sum.elim (fun (b, t) => Outcome.halt b (encodeTape t))
        (fun next => Outcome.next (encodeConfig m fits next)) (Complexity.step m c) := by
  have hs : (encodeCell c.tape.read).val < 4 := (symbolCode c.tape.read).isLt
  simp only [tick, encodeConfig, dite_eq_left c.state.isLt, scan_encode, dite_eq_left hs]
  simp only [encodeCell, Fin.eta, compile, Vector.getElem_ofFn, symbol_roundtrip, Complexity.step]
  cases m.code c.state c.tape.read with
  | halt b => rfl
  | step s d q => simp only [update_encode, Sum.elim_inr]

/-- A bounded execution reports a fault separately from a halt. A result
of none records that the fuel ended before either event. -/
def run {states : Nat} (p : Program states) (fuel : Nat) (c : Config) :
    Option (Fault ⊕ (Bool × Tape)) :=
  match fuel with
  | 0 => none
  | n + 1 =>
    match tick p c with
    | .next next => run p n next
    | .halt b t => some (.inr (b, t))
    | .invalid fault => some (.inl fault)

/-- Over every finite fuel budget and every source configuration,
the network and its source agree on whether and how they halt. -/
theorem run_encode (m : Complexity.Machine) (fits : m.states + 1 ≤ 4096)
    (fuel : Nat) (c : Complexity.Config m) :
    run (compile m fits) fuel (encodeConfig m fits c) =
      (Complexity.run m fuel c).map (fun (b, t) => Sum.inr (b, encodeTape t)) := by
  induction fuel generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [run, Complexity.run_succ, tick_encode]
    cases hs : Complexity.step m c with
    | inl result => rcases result with ⟨b, t⟩; rfl
    | inr next => exact ih next

/-- The reference table from Neary and Woods, *Four small universal Turing
machines*, Section 3.4, Table 11. States 0 through 5 represent u1 through u6.
The blank represents c, the two bit symbols represent b and g respectively,
and sep represents delta. The table's missing entry is a halting instruction.

Using this machine as a bi-tag simulator additionally requires the paper's
finite tape and head encoding. The local simulation above preserves the
full halting tape and does not use the bit-prefix output of the reference API.
-/
def biTagReference : Complexity.Machine where
  states := 5
  start := 0
  code q s :=
    let row : Vector (Complexity.Instruction 6) 6 :=
      match s with
      | .bit true =>
        #v[.step (.bit false) .left 0, .step (.bit true) .right 0,
          .step (.bit false) .left 2, .step (.bit false) .right 1,
          .step (.bit false) .left 5, .step (.bit false) .left 3]
      | .bit false =>
        #v[.step (.bit true) .left 0, .step (.bit true) .right 1,
          .step (.bit false) .left 4, .step (.bit true) .right 3,
          .step (.bit true) .right 5, .step (.bit true) .right 4]
      | .sep =>
        #v[.step .blank .right 1, .step .blank .right 1,
          .step .sep .left 4, .step .blank .right 3,
          .step .sep .right 4, .step (.bit true) .right 0]
      | .blank =>
        #v[.step .sep .left 0, .step (.bit true) .right 4,
          .step .sep .left 2, .step .blank .right 4,
          .step (.bit false) .left 2, .halt true]
    row[q.val]


private theorem bi_tag_halt_entry (q : Fin 6) (s : Complexity.Symbol) (b : Bool)
    (h : biTagReference.code q s = .halt b) : s = .blank ∧ b = true := by
  cases s with
  | blank => revert q b; decide +kernel
  | bit value => cases value <;> revert q b <;> decide +kernel
  | sep => revert q b; decide +kernel

private theorem output_of_blank (t : Complexity.Tape) (h : t.read = .blank) :
    t.output = [] := by
  cases hr : t.right with
  | nil => simp [Complexity.Tape.output, Complexity.Tape.bits, hr]
  | cons s rest =>
    have hs : s = .blank := by simpa [Complexity.Tape.read, hr] using h
    simp [Complexity.Tape.output, Complexity.Tape.bits, hr, hs]

/-- Every observed halt of the six-state reference has blank under the head.
Its bit-prefix readout is therefore always empty, independently of the
initial configuration and fuel, even when the full halting tapes differ. -/
theorem bi_tag_empty_output_at_halt (fuel : Nat) (c : Complexity.Config biTagReference)
    (b : Bool) (t : Complexity.Tape) (h : Complexity.run biTagReference fuel c = some (b, t)) :
    b = true ∧ t.read = .blank ∧ t.output = [] := by
  induction fuel generalizing c with
  | zero => cases h
  | succ n ih =>
    rw [Complexity.run_succ, Complexity.step] at h
    cases hc : biTagReference.code c.state c.tape.read with
    | halt decision =>
      have entry := bi_tag_halt_entry c.state c.tape.read decision hc
      rw [hc] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨entry.2, entry.1, output_of_blank _ entry.1⟩
    | step s d next =>
      rw [hc] at h
      exact ih _ h


namespace BiTagInput

/-- Table 1 has two forms of production for a nonterminal E tag. The
one-symbol A productions are implicit since each emits that same symbol. -/
inductive Production (letters tags : Nat) where
  | one (letter : Fin letters) (tag : Fin tags)
  | two (first second : Fin letters) (tag : Fin tags)

/-- A finite bi-tag input has one E tag and at least one A letter. The
highest E index is the terminal tag. The caller specifies the number of
initial S blocks in the paper's tape layout. -/
structure Input (letters tags : Nat) where
  productions : Fin (tags - 1) → Fin letters → Production letters tags
  beforeTag : List (Fin letters)
  tag : Fin tags
  afterTag : List (Fin letters)
  hasLetter : beforeTag ≠ [] ∨ afterTag ≠ []
  spacerBlocks : Nat

abbrev b : Complexity.Symbol := .bit false
abbrev g : Complexity.Symbol := .bit true
abbrev sep : Complexity.Symbol := .sep

def aData {q : Nat} (a : Fin q) : List Complexity.Symbol :=
  List.replicate (8 * a.val + 3) b ++ [sep]

def eData (q : Nat) {h : Nat} (e : Fin h) : List Complexity.Symbol :=
  if e.val + 1 = h then
    List.replicate (8 * q * (h + 1) + 5) b ++ [sep]
  else
    List.replicate (8 * q * (e.val + 1)) b

def aRule {q : Nat} (a : Fin q) : List Complexity.Symbol :=
  List.replicate 5 sep ++ List.replicate (12 * a.val + 2) g ++ [sep]

def actionRule {q h : Nat} (production : Production q h) :
    List Complexity.Symbol :=
  let tagPrefix (tag : Fin h) :=
    List.replicate ((if tag.val + 1 = h then 12 * q + 8 else 0) + 12 * q * (tag.val + 1)) g
  match production with
  | .one a tag =>
    List.replicate 4 sep ++ tagPrefix tag ++ [sep, sep]
      ++ List.replicate (12 * a.val + 2) g ++ [sep]
  | .two a₁ a₂ tag =>
    [sep, sep] ++ tagPrefix tag ++ [sep, sep]
      ++ List.replicate (12 * h * q + 12 * a₂.val + 8) g ++ [sep, sep]
      ++ List.replicate (12 * a₁.val + 2) g ++ [sep]

def productionTape {q h : Nat} (p : Input q h) : List Complexity.Symbol :=
  let letters := (List.finRange q).reverse
  let aRules := List.intercalate [sep, sep] (letters.map aRule) ++ [sep, sep, sep]
  let mixed := (List.finRange (h - 1)).reverse.flatMap fun tag =>
    letters.map fun letter => actionRule (p.productions tag letter)
  let middle := if mixed.isEmpty then [] else List.intercalate [sep] mixed ++ [sep, sep]
  [.blank, g, b, sep, sep] ++ aRules ++ middle ++ aRules

def dataTape {q h : Nat} (p : Input q h) : List Complexity.Symbol :=
  p.beforeTag.flatMap aData ++ eData q p.tag ++ p.afterTag.flatMap aData ++ [b]

/-- Initial layout from Neary–Woods Equations (1)–(3) and Tables 1–2.
The production text and S blocks lie to the left of the head. The head
begins at the first encoded dataword symbol in state u1. Absent cells
on both sides are blank. For a terminal-only E alphabet, this implementation
omits the empty nonterminal segment and its separators. -/
def load {letters tags : Nat} (input : Input letters tags) : Complexity.Config biTagReference :=
  let left := productionTape input ++ List.replicate (2 * input.spacerBlocks) g
  ⟨biTagReference.start, ⟨left.reverse, dataTape input⟩⟩

private theorem before_head {q : Nat} (a : Fin q) (rest : List Complexity.Symbol) :
    (aData a ++ rest).headD .blank = b := by
  unfold aData
  have hs : 8 * a.val + 3 ≠ 0 := by omega
  generalize 8 * a.val + 3 = n at hs ⊢
  cases n with
  | zero => contradiction
  | succ n => rfl

private theorem tag_head {q h : Nat} (hq : 0 < q) (tag : Fin h)
    (rest : List Complexity.Symbol) : (eData q tag ++ rest).headD .blank = b := by
  unfold eData
  split
  · rename_i ht
    have hs : 8 * q * (h + 1) + 5 ≠ 0 := by omega
    generalize 8 * q * (h + 1) + 5 = n at hs ⊢
    cases n with
    | zero => contradiction
    | succ n => rfl
  · rename_i ht
    have hs : 8 * q * (tag.val + 1) ≠ 0 := by
      exact Nat.ne_of_gt (Nat.mul_pos (by omega) (Nat.succ_pos _))
    generalize 8 * q * (tag.val + 1) = n at hs ⊢
    cases n with
    | zero => contradiction
    | succ n => rfl

/-- The head starts at a data symbol, whether the dataword begins with an A
letter or its unique E tag. This is a layout invariant, before any step. -/
theorem load_scans_data {q h : Nat} (input : Input q h) :
    (load input).tape.read = .bit false := by
  cases hb : input.beforeTag with
  | nil =>
    have ha : input.afterTag ≠ [] := by simpa [hb] using input.hasLetter
    have hq : 0 < q := by
      cases h : input.afterTag with
      | nil => exact (ha h).elim
      | cons a _ => exact Nat.lt_of_le_of_lt (Nat.zero_le a.val) a.isLt
    simpa [load, Complexity.Tape.read, dataTape, hb, List.append_assoc] using
      tag_head hq input.tag (input.afterTag.flatMap aData ++ [b])
  | cons a rest =>
    simpa [load, Complexity.Tape.read, dataTape, hb, List.append_assoc] using
      before_head a (rest.flatMap aData ++ eData q input.tag ++ input.afterTag.flatMap aData ++ [b])

end BiTagInput

end D5.S0.Computability.WordNetwork
