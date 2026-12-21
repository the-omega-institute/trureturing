/- GID: D5/S3/Combinatorics/Graph/Distances/ExactFour/BasisCoverage
   generality: G
   mirror-B: none(waiver:covered-by-exact-four-result-blueprint)
   mirror-E: none(waiver:proof-only)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Distances/ExactFour/Certificates.orderTen_deletion; instance=D5/S3/Combinatorics/Graph/Distances/ExactFour/BasisCoverage.transfer_representatives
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


/-- Transport a property from the seven-vertex representatives to every labeled code,
using invariance under the checked relabelings. -/
theorem transfer_representatives (P : Nat → Prop)
    (hrep : ∀ rep ∈ tree7.codes, P rep)
    (transport : ∀ code rep, code < 2 ^ edgeCount 7 →
      rep < 2 ^ edgeCount 7 → Relabels 7 code rep → P rep → P code)
    (code : Nat) (hc : code < 2 ^ edgeCount 7) : P code := by
  have coverage : Covers 7 tree7.codes := by
    apply covers_succ_of_six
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
  obtain ⟨rep, hm, hrange, hrel⟩ := coverage code hc
  exact transport code rep hc hrange hrel (hrep rep hm)


end D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimension.ExactFour.Census
