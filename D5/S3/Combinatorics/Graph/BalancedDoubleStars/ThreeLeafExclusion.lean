/- GID: D5/S3/Combinatorics/Graph/BalancedDoubleStars/ThreeLeafExclusion
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/BalancedDoubleStars/ThreeLeafExclusion
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [D5/S3/Combinatorics/Graph/BalancedDoubleStars/ColoringCertificates]
   utility: kind=bounded-enumeration; basis=refutes=gid:D5/S3/Combinatorics/Graph/BalancedDoubleStars/ThreeLeafExclusion.claim; result=D5/S3/Combinatorics/Graph/BalancedDoubleStars/ThreeLeafExclusion.result; claim=D5/S3/Combinatorics/Graph/BalancedDoubleStars/ThreeLeafExclusion.claim
   digest: Every three-coloring of K8 has a spanning double star omitting a color. -/

import D5.S3.Combinatorics.Graph.BalancedDoubleStars.ColoringCertificates

/-! The exclusion with three leaves at each center. -/

namespace D5.S3.Combinatorics.Graph.BalancedDoubleStars.ThreeLeafExclusion

open ColoringConstraints

-- The valuation proof checks each clause in the finite encoding.
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
replay_double_star noAvoidingColoring 3 7032420705663861193
  (include_str "../../../../../Evidence/D5/S3/Combinatorics/Graph/BalancedDoubleStars/ThreeLeafExclusion.result.json")

/-- An avoiding coloring on 8 vertices. -/
def claim : Prop := ∃ χ : Coloring 3, ¬ HasSpanningCopy χ

/-- Every three-coloring has an ordinary spanning copy using at most two colors. -/
theorem result : ¬ claim := by
  rintro ⟨χ, hχ⟩
  exact noAvoidingColoring χ (Bad.of_no_spanning_copy hχ)

end D5.S3.Combinatorics.Graph.BalancedDoubleStars.ThreeLeafExclusion
