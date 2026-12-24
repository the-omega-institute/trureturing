/- GID: D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Seven
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Seven
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The ordinary Ramsey number of an octagon with seven leaves is 21. -/

import D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Seven.Degree
import D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Seven.Lower
import D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Seven.Marked4By8
import D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Seven.Marked4By9
import D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Seven.Marked4By10
import D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Seven.Marked5By8
import D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Seven.Marked5By9
import D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Seven.Marked6By8
import D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Seven.Marked7By7
import D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Seven.Marked8By6

/-! The ordinary Ramsey number of an octagon with seven leaves is 21. -/

namespace D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Seven
open D5.S3.Combinatorics.Graph.Coloring.YoshidaTargetRamsey

/-- The ordinary Ramsey number of an octagon with seven leaves at one vertex is 21. -/
theorem ramsey_twenty_one :
    IsLeast {n : ℕ | 0 < n ∧ OrdinaryForces (octagonPendant 7) n} 21 := by
  have exclude (a b : ℕ) (h : MarkCounts a b) : ∀ red, ¬ AvoidingMatrix a b red := by
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨ha,ha',ht⟩
    · exact fun red avoid => case4x8 ⟨red, avoid⟩
    · exact fun red avoid => case4x9 ⟨red, avoid⟩
    · exact fun red avoid => case5x8 ⟨red, avoid⟩
    · have cases : (a = 4 ∧ b = 10) ∨ (a = 5 ∧ b = 9) ∨
          (a = 6 ∧ b = 8) ∨ (a = 7 ∧ b = 7) ∨ (a = 8 ∧ b = 6) := by omega
      rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact fun red avoid => case4x10 ⟨red, avoid⟩
      · exact fun red avoid => case5x9 ⟨red, avoid⟩
      · exact fun red avoid => case6x8 ⟨red, avoid⟩
      · exact fun red avoid => case7x7 ⟨red, avoid⟩
      · exact fun red avoid => case8x6 ⟨red, avoid⟩
  refine ⟨⟨by decide, forces_twenty_one_of_high_degree
    (copy_of_degree_twelve_of_matrices exclude)⟩, ?_⟩
  intro n hn
  by_contra h
  exact not_forces_at_most_twenty (by omega) hn.2

end D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Seven
