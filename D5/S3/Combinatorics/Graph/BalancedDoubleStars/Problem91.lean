/- GID: D5/S3/Combinatorics/Graph/BalancedDoubleStars/Problem91
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/BalancedDoubleStars/Problem91
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Tactic.Sat.FromLRAT]
   utility: none
   digest: The least positive balanced leaf count admitting an avoiding coloring is six. -/

import D5.S3.Combinatorics.Graph.BalancedDoubleStars.ThreeLeafExclusion
import D5.S3.Combinatorics.Graph.BalancedDoubleStars.FourLeafExclusion
import D5.S3.Combinatorics.Graph.BalancedDoubleStars.FiveLeafExclusion

/-! The minimum asked for in the first sentence of Khamseh–Safareh, Problem 9.1. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.BalancedDoubleStars.Problem91

/-- The positive leaf counts for which an avoiding coloring exists at the spanning order. -/
def avoidingLeafCounts : Set Nat :=
  {a | 1 ≤ a ∧ ∃ χ : Coloring a, ¬ HasSpanningCopy χ}

/-- The least positive balanced leaf count admitting an avoiding coloring is six. -/
theorem result : IsLeast avoidingLeafCounts 6 := by
  refine ⟨?_, ?_⟩
  · obtain ⟨χ, _, _, hχ⟩ := exists_six_witness
    exact ⟨by decide, χ, hχ⟩
  · intro a ha
    obtain ⟨hpos, χ, hχ⟩ := ha
    by_contra! hlt
    have ha : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by omega
    rcases ha with rfl | rfl | rfl | rfl | rfl
    · exact hχ (has_spanning_copy_one χ)
    · exact hχ (has_spanning_copy_two χ)
    · exact ThreeLeafExclusion.result ⟨χ, hχ⟩
    · exact FourLeafExclusion.result ⟨χ, hχ⟩
    · exact FiveLeafExclusion.result ⟨χ, hχ⟩

#print axioms result

end D5.S3.Combinatorics.Graph.BalancedDoubleStars.Problem91
