/- GID: D5/S0/Computability/WordNetwork/BiTagTerminalSuffix
   generality: I
   mirror-B: D5/B/S0/Computability/WordNetwork/BiTagTerminalSuffix
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The fixed terminal decoder recovers the ordinary letter suffix written at halt. -/

import D5.S0.Computability.WordNetwork.BiTagTerminalReadout
import Batteries.Tactic.OpenPrivate
import Lean.Elab.Tactic.Omega

set_option autoImplicit false

namespace D5.S0.Computability.WordNetwork.BiTagTerminalSuffix

open BiTagInput BiTagTerminalReadout
open private backwardLetters from D5.S0.Computability.WordNetwork.BiTagTerminalReadout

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

end D5.S0.Computability.WordNetwork.BiTagTerminalSuffix
