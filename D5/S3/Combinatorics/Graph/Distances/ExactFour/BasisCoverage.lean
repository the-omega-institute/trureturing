/- GID: D5/S3/Combinatorics/Graph/Distances/ExactFour/BasisCoverage
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Distances/ExactFour/BasisCoverage
   mirror-E: none(waiver:proof-only)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Distances/ExactFour/Certificates.orderTen_full_range; instance=D5/S3/Combinatorics/Graph/Distances/ExactFour/BasisCoverage.covers7
   digest: The order-seven representative trees cover every strict upper-triangle code. -/

module

public import D5.S3.Combinatorics.Graph.Distances.ExactFour.Coverage.SmallerOrders
public import D5.S3.Combinatorics.Graph.Distances.ExactFour.Coverage.Extensions0
public import D5.S3.Combinatorics.Graph.Distances.ExactFour.Coverage.Extensions1
public import D5.S3.Combinatorics.Graph.Distances.ExactFour.Coverage.Extensions2
public import D5.S3.Combinatorics.Graph.Distances.ExactFour.Coverage.Extensions3

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimension.ExactFour.Census


/-- Every labeled seven-vertex basis code is represented up to permutation. -/
theorem covers7 : Covers 7 tree7.codes := by
  apply covers_succ covers6
  intro low h high hh
  have partition :
      tree6.codes = lowerCodes0 ++ (lowerCodes1 ++ (lowerCodes2 ++ lowerCodes3)) := by
    decide +kernel
  rw [partition] at h
  simp only [List.mem_append] at h
  rcases h with h | h | h | h
  · exact coversExtensions0 low h high hh
  · exact coversExtensions1 low h high hh
  · exact coversExtensions2 low h high hh
  · exact coversExtensions3 low h high hh


end D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimension.ExactFour.Census
