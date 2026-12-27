/- GID: D5/S0/Computability/WordNetwork/BiTagTerminalReadout
   generality: I
   mirror-B: D5/B/S0/Computability/WordNetwork/BiTagTerminalReadout
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Recover bi-tag data from a delimited terminal tape with ordinary or extended letter blocks. -/

import D5.S0.Computability.WordNetwork.Simulation
import Lean.Elab.Tactic.Omega

set_option autoImplicit false

namespace D5.S0.Computability.WordNetwork.BiTagTerminalReadout

open BiTagInput

/-- The second emitted letter can remain in its extended form. -/
structure Letter (q : Nat) where
  value : Fin q
  extended : Bool

def letterLength {q : Nat} (h : Nat) (letter : Letter q) : Nat :=
  if letter.extended then 8 * q * h + 8 * letter.value.val + 5
  else 8 * letter.value.val + 3

/-- Lengths are read as natural numbers, without truncating the alphabet. -/
def readLetter (q h n : Nat) : Option (Fin q) :=
  if n % 8 = 3 then
    if hk : n / 8 < q then some ⟨n / 8, hk⟩ else none
  else if n % 8 = 5 then
    if hk : q * h ≤ n / 8 ∧ n / 8 - q * h < q then
      some ⟨n / 8 - q * h, hk.2⟩
    else none
  else none

theorem readLetter_length {q : Nat} (h : Nat) (letter : Letter q) :
    readLetter q h (letterLength h letter) = some letter.value := by
  rcases letter with ⟨a, extended⟩
  have ha := a.isLt
  cases extended with
  | false =>
    have hl : (8 * a.val + 3) / 8 = a.val := by omega
    have hm : (8 * a.val + 3) % 8 = 3 := by omega
    simp [letterLength, readLetter, hm, hl, ha]
  | true =>
    have hl : (8 * q * h + 8 * a.val + 5) / 8 = q * h + a.val := by
      rw [Nat.mul_assoc]
      omega
    have hm : (8 * q * h + 8 * a.val + 5) % 8 = 5 := by
      rw [Nat.mul_assoc]
      omega
    have hk : q * h ≤ q * h + a.val ∧ q * h + a.val - q * h < q := by omega
    simp [letterLength, readLetter, hm, hl, hk]

/-- Scan from the far right. A separator followed by another separator
ends the payload. Earlier letters have already been collected in order. -/
private def blocks (q h : Nat) :
    List Complexity.Symbol → Nat → List (Fin q) → Option (List (Fin q))
  | [], _, _ => none
  | .bit false :: rest, n, xs => blocks q h rest (n + 1) xs
  | .sep :: .sep :: _, n, xs => if n = 0 then none else some xs
  | .sep :: rest, n, xs =>
    match readLetter q h n with
    | none => none
    | some a => blocks q h rest 0 (a :: xs)
  | _, _, _ => none

private def backwardLetters {q : Nat} (h : Nat) : List (Letter q) → List Complexity.Symbol
  | [] => []
  | a :: xs => List.replicate (letterLength h a) b ++ sep :: backwardLetters h xs

/-- A terminal layout has two adjacent separators to the left of the
final marker, then the letters and the final three zero bits. -/
def terminalTape {q : Nat} (h marker outerBlankCount : Nat)
    (left earlier : List Complexity.Symbol) (letters : List (Letter q)) : Complexity.Tape :=
  let data := backwardLetters h letters.reverse ++ List.replicate marker b ++ sep :: sep :: earlier
  ⟨left, .blank :: (List.replicate outerBlankCount Complexity.Symbol.blank ++
    b :: b :: b :: sep :: data).reverse⟩

private def isBlank : Complexity.Symbol → Bool
  | .blank => true
  | _ => false

private theorem drop_outer_blanks (n : Nat) (rest : List Complexity.Symbol) :
    (List.replicate n Complexity.Symbol.blank ++ b :: rest).dropWhile isBlank = b :: rest := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, List.dropWhile_cons_of_pos (by rfl)]
    exact ih

/-- Only the tape and the fixed alphabet sizes are needed for this parser. -/
def decode (q h : Nat) (t : Complexity.Tape) : Option (Fin h × List (Fin q)) :=
  if hh : 0 < h then
    match t.right.reverse.dropWhile isBlank with
    | .bit false :: .bit false :: .bit false :: .sep :: rest =>
      (blocks q h rest 0 []).map fun xs => (⟨h - 1, by omega⟩, xs)
    | _ => none
  else none

private theorem read_run (q h n k : Nat) (rest : List Complexity.Symbol) (xs : List (Fin q)) :
    blocks q h (List.replicate n b ++ rest) k xs = blocks q h rest (k + n) xs := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, blocks, ih]
    rw [Nat.add_assoc, Nat.add_comm 1]

private theorem read_letters {q : Nat} (h marker : Nat) (hm : 0 < marker)
    (earlier : List Complexity.Symbol) (letters : List (Letter q)) (xs : List (Fin q)) :
    blocks q h (backwardLetters h letters ++ List.replicate marker b ++ sep :: sep :: earlier)
        0 xs = some ((letters.map Letter.value).reverse ++ xs) := by
  induction letters generalizing xs with
  | nil =>
    simp only [backwardLetters, List.nil_append, read_run, Nat.zero_add, blocks, ite_eq_right
      (Nat.ne_of_gt hm), List.map_nil, List.reverse_nil, List.nil_append]
  | cons a letters ih =>
    let remaining := backwardLetters h letters ++ List.replicate marker b ++ sep :: sep :: earlier
    have expand : backwardLetters h (a :: letters) ++ List.replicate marker b ++ sep :: sep :: earlier =
        List.replicate (letterLength h a) b ++ sep :: remaining := by
      simp only [remaining, backwardLetters, List.append_assoc, List.cons_append]
    have begins : ∃ tail, remaining = b :: tail := by
      cases letters with
      | nil =>
        cases marker with
        | zero => omega
        | succ k => exact ⟨List.replicate k b ++ sep :: sep :: earlier, rfl⟩
      | cons first tail =>
        have positive : 0 < letterLength h first := by
          unfold letterLength
          split <;> omega
        cases len : letterLength h first with
        | zero => omega
        | succ n =>
          refine ⟨List.replicate n b ++ sep :: backwardLetters h tail ++
            List.replicate marker b ++ sep :: sep :: earlier, ?_⟩
          simp only [remaining, backwardLetters, len, List.replicate_succ, List.cons_append]
    obtain ⟨tail, shape⟩ := begins
    rw [expand, read_run, Nat.zero_add]
    have consume :
        blocks q h (sep :: remaining) (letterLength h a) xs =
          blocks q h remaining 0 (a.value :: xs) := by
      rw [shape]
      simp only [blocks, readLetter_length]
    rw [consume]
    simpa [remaining, List.reverse_cons, List.append_assoc] using ih (a.value :: xs)

/-- A complete delimited terminal payload uniquely recovers the terminal
tag and the source letters, independently of the marker length and of
the representation used for individual letters. -/
theorem decode_terminal {q : Nat} (h marker : Nat) (hh : 0 < h) (hm : 0 < marker)
    (outerBlankCount : Nat) (left earlier : List Complexity.Symbol) (letters : List (Letter q)) :
    decode q h (terminalTape h marker outerBlankCount left earlier letters) =
      some (⟨h - 1, by omega⟩, letters.map Letter.value) := by
  simp only [decode, dite_eq_left hh, terminalTape, List.reverse_cons, List.reverse_reverse,
    List.cons_append, List.append_assoc, drop_outer_blanks]
  have read := read_letters h marker hm (earlier ++ [Complexity.Symbol.blank]) letters.reverse []
  simp only [List.append_assoc, List.cons_append, List.map_reverse, List.reverse_reverse,
    List.append_nil] at read
  rw [read] <;> rfl

private theorem backward_letters_append {q : Nat} (h : Nat) (xs ys : List (Letter q)) :
    backwardLetters h (xs ++ ys) = backwardLetters h xs ++ backwardLetters h ys := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.cons_append, backwardLetters, ih, List.append_assoc]

private theorem reverse_ordinary_letters {q : Nat} (h : Nat) (letters : List (Fin q))
    (suffix : List Complexity.Symbol) :
    (backwardLetters h (letters.map (fun a => ⟨a, false⟩)).reverse).reverse ++ sep :: suffix =
      sep :: (letters.flatMap aData ++ suffix) := by
  induction letters generalizing suffix with
  | nil => rfl
  | cons a letters ih =>
    simp only [List.map_cons, List.reverse_cons, backward_letters_append, List.reverse_append,
      backwardLetters, List.reverse_replicate, List.reverse_nil, List.nil_append, List.append_nil,
      List.singleton_append, List.append_assoc, List.cons_append, letterLength, Bool.false_eq_true,
      if_false, List.flatMap_cons, aData]
    rw [ih]

/-- The decoder consumes the forward suffix printed at a synchronized
terminal tag. The cells before the two delimiters and the far-end blank
padding are irrelevant to the decoded word. -/
theorem decode_ordinary_suffix {q : Nat} (h marker : Nat) (hh : 0 < h) (hm : 0 < marker)
    (padding : Nat) (left earlier : List Complexity.Symbol) (letters : List (Fin q)) :
    decode q h ⟨left, (.blank :: (earlier ++ [sep, sep] ++ List.replicate marker b ++
      [sep] ++ letters.flatMap aData ++ [b, b, b])) ++ List.replicate padding .blank⟩ =
      some (⟨h - 1, by omega⟩, letters) := by
  let ordinary := letters.map (fun a => (⟨a, false⟩ : Letter q))
  have shape : terminalTape h marker padding left earlier.reverse ordinary =
      ⟨left, (.blank :: (earlier ++ [sep, sep] ++ List.replicate marker b ++
        [sep] ++ letters.flatMap aData ++ [b, b, b])) ++ List.replicate padding .blank⟩ := by
    simp only [terminalTape, ordinary, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.reverse_reverse, List.reverse_replicate, List.nil_append, List.append_assoc,
      List.cons_append, List.singleton_append, reverse_ordinary_letters]
  rw [← shape, decode_terminal h marker hh hm]
  have values : Letter.value ∘ (fun a : Fin q => (⟨a, false⟩ : Letter q)) = id := rfl
  simp only [ordinary, List.map_map, values, List.map_id]

/-- The word readout decodes the full tape, and then extracts the delimited
terminal payload. The machine itself only executes the compiled table. -/
def decodeWords (q h : Nat) (t : WordNetwork.Tape) : Option (Fin h × List (Fin q)) :=
  (WordNetwork.decodeTape t).bind (decode q h)

/-- An observed terminal payload on the original machine is preserved by
the compiled word table with exactly the same fuel. Conversely every
such observation on a compiled input comes from its original run. -/
theorem word_observation_iff (q h fuel : Nat) (c : Complexity.Config biTagReference)
    (payload : Fin h × List (Fin q)) :
    (∃ tape, Complexity.run biTagReference fuel c = some (true, tape) ∧
      decode q h tape = some payload) ↔
    ∃ tape,
      WordNetwork.run (WordNetwork.compile biTagReference (by decide)) fuel
        (WordNetwork.encodeConfig biTagReference (by decide) c) = some (.inr (true, tape)) ∧
      decodeWords q h tape = some payload := by
  rw [WordNetwork.run_encode]
  constructor
  · rintro ⟨tape, hr, hd⟩
    exact ⟨WordNetwork.encodeTape tape, by simp [hr],
      by simpa [decodeWords, WordNetwork.decode_encode_tape] using hd⟩
  · rintro ⟨tape, hr, hd⟩
    cases source : Complexity.run biTagReference fuel c with
    | none => simp [source] at hr
    | some observed =>
      rcases observed with ⟨decision, sourceTape⟩
      have eq : (decision, WordNetwork.encodeTape sourceTape) = (true, tape) :=
        Sum.inr.inj (Option.some.inj (by simpa only [source, Option.map_some] using hr))
      have accepted : decision = true := congrArg Prod.fst eq
      have encoded : WordNetwork.encodeTape sourceTape = tape := congrArg Prod.snd eq
      subst decision
      subst tape
      exact ⟨sourceTape, rfl, by simpa [decodeWords, WordNetwork.decode_encode_tape] using hd⟩

end D5.S0.Computability.WordNetwork.BiTagTerminalReadout
