/- GID: D5/S3/Combinatorics/Permutation/ClassicalPattern213
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutation/ClassicalPattern213
   mirror-E: none(waiver:classical-pattern-containment)
   anchors: []
   utility: none
   digest: Classical 213 occurrences persist under sublist inclusion. -/

import Mathlib.Data.List.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Permutation.ClassicalPattern213

/-- A classical occurrence of 213 in a word of natural numbers. -/
def Has213 (word : List Nat) : Prop :=
  ∃ first second third : Nat, [first, second, third].Sublist word ∧
    second < first ∧ first < third

theorem has213_mono {subword word : List Nat} (occurrence : Has213 subword)
    (inclusion : subword.Sublist word) : Has213 word := by
  obtain ⟨first, second, third, positions, lower, upper⟩ := occurrence
  exact ⟨first, second, third, positions.trans inclusion, lower, upper⟩

end D5.S3.Combinatorics.Permutation.ClassicalPattern213
