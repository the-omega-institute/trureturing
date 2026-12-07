/- GID: D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Witness21
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Witness21
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=certified-instance; basis=consumer=D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Witness21.witness34; instance=D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Witness21.certificateAccepted_edges
   digest: Gluing a four-clique along the first edge of the order-19 coloring attains span 34 at order 21. -/

import D5.S3.Combinatorics.Graph.EdgeColouring.IntervalOrder19.Witness19

set_option autoImplicit false

namespace IntervalOrder21
open IntervalColoring

/-- Shift the order-19 colors and attach the remaining five edges of a four-clique. -/
def edges : List WitnessEdge :=
  IntervalOrder19.edges.map (fun e => ⟨e.u, e.v, e.color + 3⟩) ++
    [⟨19, 20, 1⟩, ⟨0, 19, 2⟩, ⟨1, 20, 2⟩, ⟨0, 20, 3⟩, ⟨1, 19, 3⟩]

def lowerEndpoint : List Nat :=
  [2, 2] ++ (IntervalOrder19.lowerEndpoint.drop 2).map (· + 3) ++ [1, 1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem certificateAccepted_edges :
    certificateAccepted 21 34 157 edges lowerEndpoint = true := by decide

/-- The 157-edge certificate interpreted as a coloring on 21 vertices. -/
def witness34 : Coloring 21 34 :=
  (certificate_sound edges lowerEndpoint certificateAccepted_edges).toColoring.val

end IntervalOrder21
