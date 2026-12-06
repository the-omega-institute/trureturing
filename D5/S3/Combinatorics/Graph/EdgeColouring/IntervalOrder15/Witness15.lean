/- GID: D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Witness15
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Witness15
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Optimum15.exactOptimum15; instance=D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Witness15.certificateAccepted_edges
   digest: A checked 92-edge coloring attains span 23 at order 15. -/

/-
admission_basis: escape-witness
Direct frozen dependencies: none.
proof_shape and live content
certificateAccepted_edges discharges the checker premise for the attaining list.
The witness definition applies checker soundness and the typed builder.
The repository-derived edge data is from issue #40692. The MIT-licensed companion verifier is an external check. See Library/EdgeLabeling/lin2026takagi.md.
-/

import D5.S3.Combinatorics.Graph.EdgeColouring.IntervalColoring.WitnessCertificate

/-! Certificate for an order-15 coloring with span 23. -/

set_option autoImplicit false

namespace IntervalOrder15
open IntervalColoring

def edges : List WitnessEdge :=
  [
    ⟨0, 1, 1⟩, ⟨0, 2, 2⟩, ⟨0, 3, 3⟩, ⟨0, 4, 4⟩,
    ⟨0, 5, 11⟩, ⟨0, 6, 6⟩, ⟨0, 7, 5⟩, ⟨0, 8, 8⟩,
    ⟨0, 9, 7⟩, ⟨0, 10, 9⟩, ⟨0, 11, 10⟩, ⟨0, 12, 13⟩,
    ⟨0, 13, 12⟩, ⟨1, 2, 3⟩, ⟨1, 3, 2⟩, ⟨1, 4, 5⟩,
    ⟨1, 5, 4⟩, ⟨1, 6, 7⟩, ⟨1, 7, 6⟩, ⟨1, 8, 9⟩,
    ⟨1, 9, 8⟩, ⟨1, 10, 10⟩, ⟨1, 11, 11⟩, ⟨1, 12, 12⟩,
    ⟨1, 13, 13⟩, ⟨2, 3, 4⟩, ⟨2, 4, 6⟩, ⟨2, 5, 5⟩,
    ⟨2, 6, 8⟩, ⟨2, 7, 9⟩, ⟨2, 8, 7⟩, ⟨2, 9, 13⟩,
    ⟨2, 10, 11⟩, ⟨2, 11, 12⟩, ⟨2, 12, 10⟩, ⟨2, 13, 14⟩,
    ⟨3, 4, 7⟩, ⟨3, 5, 6⟩, ⟨3, 6, 5⟩, ⟨3, 7, 8⟩,
    ⟨3, 8, 10⟩, ⟨3, 9, 9⟩, ⟨3, 10, 12⟩, ⟨3, 11, 13⟩,
    ⟨3, 12, 14⟩, ⟨3, 13, 11⟩, ⟨4, 5, 8⟩, ⟨4, 6, 9⟩,
    ⟨4, 7, 10⟩, ⟨4, 8, 11⟩, ⟨4, 9, 12⟩, ⟨4, 10, 13⟩,
    ⟨4, 11, 14⟩, ⟨4, 13, 15⟩, ⟨5, 6, 13⟩, ⟨5, 7, 7⟩,
    ⟨5, 8, 12⟩, ⟨5, 9, 14⟩, ⟨5, 10, 15⟩, ⟨5, 11, 9⟩,
    ⟨5, 13, 10⟩, ⟨6, 7, 12⟩, ⟨6, 8, 14⟩, ⟨6, 9, 10⟩,
    ⟨6, 10, 17⟩, ⟨6, 11, 15⟩, ⟨6, 12, 11⟩, ⟨6, 13, 16⟩,
    ⟨7, 8, 13⟩, ⟨7, 9, 11⟩, ⟨7, 10, 14⟩, ⟨7, 11, 16⟩,
    ⟨7, 12, 15⟩, ⟨7, 13, 17⟩, ⟨8, 9, 15⟩, ⟨8, 10, 18⟩,
    ⟨8, 11, 17⟩, ⟨8, 12, 16⟩, ⟨8, 13, 19⟩, ⟨9, 10, 16⟩,
    ⟨9, 11, 19⟩, ⟨9, 12, 17⟩, ⟨9, 13, 18⟩, ⟨10, 11, 20⟩,
    ⟨10, 12, 19⟩, ⟨10, 13, 22⟩, ⟨10, 14, 21⟩, ⟨11, 12, 18⟩,
    ⟨11, 13, 21⟩, ⟨11, 14, 22⟩, ⟨12, 13, 20⟩, ⟨13, 14, 23⟩
  ]

def lowerEndpoint : List Nat :=
  [1, 1, 2, 2, 4, 4, 5, 5, 7, 7, 9, 9, 10, 10, 21]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem certificateAccepted_edges :
    certificateAccepted 15 23 92 edges lowerEndpoint = true := by decide

private def checkedWitness : {G : Coloring 15 23 // G.edges.card = 92} :=
  (certificate_sound edges lowerEndpoint certificateAccepted_edges).toColoring

/-- The 92-edge certificate interpreted as a coloring on 15 vertices. -/
def witness23 : Coloring 15 23 :=
  checkedWitness.val

end IntervalOrder15
