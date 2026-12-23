/- GID: D5/S1/Words/RunLength/DestutterAdjacentCount
   generality: G
   mirror-B: D5/B/S1/Words/RunLength/DestutterAdjacentCount
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: The length of a destuttered word counts every change after its initial letter. -/

import Mathlib.Data.List.Destutter

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S1.Words.RunLength.DestutterAdjacentCount

variable {A : Type*} [DecidableEq A]

/-- The compressed word has one letter for every adjacent unequal pair and one
initial letter exactly when the input is nonempty. -/
theorem length_destutter_eq_countP_adjacent_ne (word : List A) :
    (word.destutter (· ≠ ·)).length =
      (word.zip word.tail).countP (fun pair => decide (pair.1 ≠ pair.2)) +
        (if word.isEmpty then 0 else 1) := by
  cases word with
  | nil => rfl
  | cons a tail =>
      induction tail generalizing a with
      | nil => rfl
      | cons b rest ih =>
          simp only [List.tail_cons, List.isEmpty_cons, Bool.false_eq_true, ite_false] at ih ⊢
          simp only [List.destutter_cons'] at ih
          rw [List.destutter_cons_cons, List.zip_cons_cons, List.countP_cons]
          by_cases h : a = b
          · rw [ite_eq_right (not_not_intro h)]
            subst a
            simpa using ih b
          · rw [ite_eq_left h, List.length_cons, ih b]
            simp [h]

end D5.S1.Words.RunLength.DestutterAdjacentCount
