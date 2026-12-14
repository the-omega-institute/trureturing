/- GID: D5/S3/Combinatorics/Graph/BalancedDoubleStars/FiveLeafExclusion
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/BalancedDoubleStars/FiveLeafExclusion
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Tactic.Sat.FromLRAT]
   utility: kind=bounded-enumeration; basis=refutes=gid:D5/S3/Combinatorics/Graph/BalancedDoubleStars/FiveLeafExclusion.claim; result=D5/S3/Combinatorics/Graph/BalancedDoubleStars/FiveLeafExclusion.result; claim=D5/S3/Combinatorics/Graph/BalancedDoubleStars/FiveLeafExclusion.claim
   digest: Every three-coloring of K12 has a spanning double star omitting a color. -/

import D5.S3.Combinatorics.Graph.BalancedDoubleStars.FiveLeaf.Case119.Batch1
import D5.S3.Combinatorics.Graph.BalancedDoubleStars.FiveLeaf.Case128.Batch1
import D5.S3.Combinatorics.Graph.BalancedDoubleStars.FiveLeaf.Case137.Batch1
import D5.S3.Combinatorics.Graph.BalancedDoubleStars.FiveLeaf.Case146.Batch1
import D5.S3.Combinatorics.Graph.BalancedDoubleStars.FiveLeaf.Case155.Batch1
import D5.S3.Combinatorics.Graph.BalancedDoubleStars.FiveLeaf.Case227.Batch1
import D5.S3.Combinatorics.Graph.BalancedDoubleStars.FiveLeaf.Case236.Batch3
import D5.S3.Combinatorics.Graph.BalancedDoubleStars.FiveLeaf.Case245.Batch1
import D5.S3.Combinatorics.Graph.BalancedDoubleStars.FiveLeaf.Case344.Batch8
import D5.S3.Combinatorics.Graph.BalancedDoubleStars.FiveLeaf.Case335.Combine

/-! The exclusion with five leaves at each center. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.BalancedDoubleStars.FiveLeafExclusion

open FiveLeaf

/-- An avoiding coloring on twelve vertices. -/
def claim : Prop := ∃ χ : Coloring 5, ¬ HasSpanningCopy χ

/-- Every three-coloring has an ordinary spanning copy using at most two colors. -/
theorem result : ¬ claim := by
  rintro ⟨χ, hχ⟩
  exact hχ (all_partitions χ no119 no128 no137 no146 no155 no227 no236 no245 no335 no344)

#print axioms result

end D5.S3.Combinatorics.Graph.BalancedDoubleStars.FiveLeafExclusion
