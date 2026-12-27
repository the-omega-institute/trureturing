/- GID: D5/S0/Computability/WordNetwork/BiTagTerminalSuffix
   generality: I
   mirror-B: D5/B/S0/Computability/WordNetwork/BiTagTerminalSuffix
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Decode the ordinary letter suffix of a tape with the specified terminal layout. -/

import D5.S0.Computability.WordNetwork.BiTagTerminalReadout
import Lean.Elab.Tactic.Omega

set_option autoImplicit false

namespace D5.S0.Computability.WordNetwork.BiTagTerminalSuffix

open BiTagInput BiTagTerminalReadout

-- Read the data behind the three zero bits and the separator of a terminal tape.
private def backwardData {q : Nat} (h marker : Nat) (earlier : List Complexity.Symbol)
    (letters : List (Letter q)) : List Complexity.Symbol :=
  ((terminalTape h marker 0 [] earlier letters.reverse).right.tail.reverse).drop 4

private theorem backwardData_nil {q : Nat} (h marker : Nat)
    (earlier : List Complexity.Symbol) :
    backwardData h marker earlier ([] : List (Letter q)) =
      List.replicate marker b ++ sep :: sep :: earlier := by
  simp only [backwardData, terminalTape, List.tail_cons, List.reverse_reverse] <;> rfl

private theorem backwardData_cons {q : Nat} (h marker : Nat)
    (earlier : List Complexity.Symbol) (a : Letter q) (letters : List (Letter q)) :
    backwardData h marker earlier (a :: letters) =
      List.replicate (letterLength h a) b ++ sep :: backwardData h marker earlier letters := by
  simp only [backwardData, terminalTape, List.tail_cons, List.reverse_reverse, List.replicate_zero,
    List.nil_append, List.drop_succ_cons, List.drop_zero, List.append_assoc]
  with_unfolding_all
    change (List.replicate (letterLength h a) b ++ (sep :: _)) ++
        (List.replicate marker b ++ sep :: sep :: earlier) =
      List.replicate (letterLength h a) b ++
        (sep :: (_ ++ (List.replicate marker b ++ sep :: sep :: earlier)))
  simp only [List.append_assoc, List.cons_append]

private theorem terminalTape_layout {q : Nat} (h marker padding : Nat)
    (left earlier : List Complexity.Symbol) (letters : List (Letter q)) :
    terminalTape h marker padding left earlier letters =
      ⟨left, Complexity.Symbol.blank :: (List.replicate padding Complexity.Symbol.blank ++
        b :: b :: b :: sep :: backwardData h marker earlier letters.reverse).reverse⟩ := by
  simp only [backwardData, terminalTape, List.tail_cons, List.reverse_reverse] <;> rfl

private theorem reverse_ordinary_data {q : Nat} (h marker : Nat)
    (earlier : List Complexity.Symbol) (letters : List (Fin q))
    (suffix : List Complexity.Symbol) :
    (backwardData h marker earlier (letters.map (fun a => ⟨a, false⟩))).reverse ++ sep :: suffix =
      earlier.reverse ++ [sep, sep] ++ List.replicate marker b ++ [sep] ++
        letters.reverse.flatMap aData ++ suffix := by
  induction letters generalizing suffix with
  | nil =>
    simp only [List.map_nil, backwardData_nil, List.reverse_append, List.reverse_cons,
      List.reverse_replicate, List.reverse_nil, List.flatMap_nil, List.nil_append,
      List.append_assoc, List.cons_append]
  | cons a letters ih =>
    simp only [List.map_cons, backwardData_cons, List.reverse_append, List.reverse_cons,
      List.reverse_replicate, letterLength, Bool.false_eq_true, ite_false, List.append_assoc,
      List.singleton_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    simpa only [aData, List.append_assoc, List.cons_append, List.nil_append] using
      ih (aData a ++ suffix)

/-- A tape with the specified terminal layout decodes to the terminal tag
and the ordinary letters in order. The left tape, earlier right-side cells,
and far-right blank padding are arbitrary. -/
theorem decode_ordinary_suffix {q : Nat} (h marker : Nat) (hh : 0 < h) (hm : 0 < marker)
    (padding : Nat) (left earlier : List Complexity.Symbol) (letters : List (Fin q)) :
    decode q h ⟨left, (.blank :: (earlier ++ [sep, sep] ++ List.replicate marker b ++
      [sep] ++ letters.flatMap aData ++ [b, b, b])) ++ List.replicate padding .blank⟩ =
      some (⟨h - 1, by omega⟩, letters) := by
  let ordinary := letters.map (fun a => (⟨a, false⟩ : Letter q))
  have shape : terminalTape h marker padding left earlier.reverse ordinary =
      ⟨left, (.blank :: (earlier ++ [sep, sep] ++ List.replicate marker b ++
        [sep] ++ letters.flatMap aData ++ [b, b, b])) ++ List.replicate padding .blank⟩ := by
    rw [terminalTape_layout]
    simp only [ordinary, ← List.map_reverse, List.reverse_append, List.reverse_cons,
      List.reverse_reverse, List.reverse_replicate, List.nil_append, List.append_nil,
      List.append_assoc, List.cons_append, reverse_ordinary_data]
  rw [← shape, decode_terminal h marker hh hm]
  have values : Letter.value ∘ (fun a : Fin q => (⟨a, false⟩ : Letter q)) = id := rfl
  simp only [ordinary, List.map_map, values, List.map_id]

end D5.S0.Computability.WordNetwork.BiTagTerminalSuffix
