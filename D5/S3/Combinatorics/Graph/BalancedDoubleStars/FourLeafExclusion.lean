/- GID: D5/S3/Combinatorics/Graph/BalancedDoubleStars/FourLeafExclusion
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/BalancedDoubleStars/FourLeafExclusion
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [D5/S3/Combinatorics/Graph/BalancedDoubleStars/ColoringCertificates]
   utility: kind=bounded-enumeration; basis=refutes=gid:D5/S3/Combinatorics/Graph/BalancedDoubleStars/FourLeafExclusion.claim; result=D5/S3/Combinatorics/Graph/BalancedDoubleStars/FourLeafExclusion.result; claim=D5/S3/Combinatorics/Graph/BalancedDoubleStars/FourLeafExclusion.claim
   digest: Every three-coloring of K10 has a spanning double star omitting a color. -/

import D5.S3.Combinatorics.Graph.BalancedDoubleStars.ColoringCertificates

/-! The exclusion with four leaves at each center. -/

namespace D5.S3.Combinatorics.Graph.BalancedDoubleStars.FourLeafExclusion

open ColoringConstraints

-- The valuation proof checks each clause in the finite encoding.
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
replay_double_star noAvoidingColoring 4 5731889267127814802
  (include_str "../../../../../Evidence/D5/S3/Combinatorics/Graph/BalancedDoubleStars/FourLeafExclusion.result.json")

/-- An avoiding coloring on 10 vertices. -/
def claim : Prop := ∃ χ : Coloring 4, ¬ HasSpanningCopy χ

/-- Every three-coloring has an ordinary spanning copy using at most two colors. -/
theorem result : ¬ claim := by
  rintro ⟨χ, hχ⟩
  exact noAvoidingColoring χ (Bad.of_no_spanning_copy hχ)

end D5.S3.Combinatorics.Graph.BalancedDoubleStars.FourLeafExclusion
