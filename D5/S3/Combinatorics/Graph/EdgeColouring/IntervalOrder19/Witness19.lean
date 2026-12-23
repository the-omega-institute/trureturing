/- GID: D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder19/Witness19
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder19/Witness19
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder19/Optimum19.exactOptimum19; instance=D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder19/Witness19.certificateAccepted_edges
   digest: A checked 152-edge coloring attains span 31 at order 19. -/

/-
admission_basis: escape-witness
Direct frozen dependencies: none.
proof_shape and live content
certificateAccepted_edges discharges the checker premise for the attaining list.
The witness definition applies checker soundness and the typed builder.
The repository-derived edge data is from issue #40703. The MIT-licensed companion verifier is an external check. See Library/EdgeLabeling/lin2026takagi.md.
-/

import D5.S3.Combinatorics.Graph.EdgeColouring.IntervalColoring.WitnessCertificate

/-! Certificate for an order-19 coloring with span 31. -/

set_option autoImplicit false

namespace IntervalOrder19
open IntervalColoring

def edges : List WitnessEdge :=
  [
    ⟨0, 1, 1⟩, ⟨0, 2, 3⟩, ⟨0, 3, 2⟩, ⟨0, 4, 5⟩,
    ⟨0, 5, 4⟩, ⟨0, 6, 6⟩, ⟨0, 7, 7⟩, ⟨0, 9, 8⟩,
    ⟨1, 2, 2⟩, ⟨1, 3, 3⟩, ⟨1, 4, 4⟩, ⟨1, 5, 7⟩,
    ⟨1, 6, 5⟩, ⟨1, 7, 6⟩, ⟨1, 8, 8⟩, ⟨1, 9, 10⟩,
    ⟨1, 10, 9⟩, ⟨1, 11, 11⟩, ⟨1, 12, 13⟩, ⟨1, 13, 12⟩,
    ⟨1, 14, 14⟩, ⟨1, 15, 15⟩, ⟨2, 3, 4⟩, ⟨2, 4, 6⟩,
    ⟨2, 5, 5⟩, ⟨2, 6, 7⟩, ⟨2, 7, 8⟩, ⟨2, 8, 9⟩,
    ⟨2, 9, 11⟩, ⟨2, 10, 10⟩, ⟨2, 11, 12⟩, ⟨2, 12, 14⟩,
    ⟨2, 13, 13⟩, ⟨2, 14, 16⟩, ⟨2, 15, 18⟩, ⟨2, 16, 15⟩,
    ⟨2, 17, 17⟩, ⟨3, 4, 7⟩, ⟨3, 5, 6⟩, ⟨3, 6, 8⟩,
    ⟨3, 7, 5⟩, ⟨3, 8, 10⟩, ⟨3, 9, 9⟩, ⟨3, 10, 11⟩,
    ⟨3, 11, 15⟩, ⟨3, 12, 12⟩, ⟨3, 13, 14⟩, ⟨3, 14, 13⟩,
    ⟨3, 15, 16⟩, ⟨3, 16, 17⟩, ⟨3, 17, 18⟩, ⟨4, 5, 8⟩,
    ⟨4, 6, 10⟩, ⟨4, 7, 9⟩, ⟨4, 8, 12⟩, ⟨4, 9, 14⟩,
    ⟨4, 10, 15⟩, ⟨4, 11, 13⟩, ⟨4, 12, 11⟩, ⟨4, 13, 18⟩,
    ⟨4, 14, 17⟩, ⟨4, 15, 20⟩, ⟨4, 16, 19⟩, ⟨4, 17, 16⟩,
    ⟨5, 6, 9⟩, ⟨5, 7, 10⟩, ⟨5, 8, 11⟩, ⟨5, 9, 13⟩,
    ⟨5, 10, 14⟩, ⟨5, 11, 19⟩, ⟨5, 12, 16⟩, ⟨5, 13, 15⟩,
    ⟨5, 14, 12⟩, ⟨5, 15, 17⟩, ⟨5, 16, 18⟩, ⟨5, 17, 20⟩,
    ⟨5, 18, 21⟩, ⟨6, 7, 11⟩, ⟨6, 8, 14⟩, ⟨6, 9, 12⟩,
    ⟨6, 10, 13⟩, ⟨6, 11, 17⟩, ⟨6, 12, 18⟩, ⟨6, 13, 20⟩,
    ⟨6, 14, 15⟩, ⟨6, 15, 21⟩, ⟨6, 16, 16⟩, ⟨6, 17, 19⟩,
    ⟨7, 8, 13⟩, ⟨7, 9, 15⟩, ⟨7, 10, 12⟩, ⟨7, 11, 14⟩,
    ⟨7, 12, 17⟩, ⟨7, 13, 16⟩, ⟨7, 14, 18⟩, ⟨7, 15, 19⟩,
    ⟨7, 16, 20⟩, ⟨7, 17, 21⟩, ⟨7, 18, 22⟩, ⟨8, 9, 17⟩,
    ⟨8, 10, 16⟩, ⟨8, 11, 18⟩, ⟨8, 12, 15⟩, ⟨8, 13, 19⟩,
    ⟨8, 14, 20⟩, ⟨8, 16, 21⟩, ⟨8, 17, 22⟩, ⟨9, 10, 18⟩,
    ⟨9, 11, 16⟩, ⟨9, 12, 20⟩, ⟨9, 13, 21⟩, ⟨9, 14, 19⟩,
    ⟨9, 15, 22⟩, ⟨9, 16, 23⟩, ⟨9, 17, 24⟩, ⟨9, 18, 25⟩,
    ⟨10, 11, 20⟩, ⟨10, 12, 19⟩, ⟨10, 13, 17⟩, ⟨10, 14, 21⟩,
    ⟨10, 15, 24⟩, ⟨10, 16, 22⟩, ⟨10, 17, 25⟩, ⟨10, 18, 23⟩,
    ⟨11, 12, 21⟩, ⟨11, 13, 25⟩, ⟨11, 14, 22⟩, ⟨11, 15, 23⟩,
    ⟨11, 16, 27⟩, ⟨11, 17, 26⟩, ⟨11, 18, 24⟩, ⟨12, 13, 22⟩,
    ⟨12, 14, 24⟩, ⟨12, 15, 25⟩, ⟨12, 16, 26⟩, ⟨12, 17, 23⟩,
    ⟨12, 18, 27⟩, ⟨13, 14, 23⟩, ⟨13, 15, 27⟩, ⟨13, 16, 24⟩,
    ⟨13, 17, 28⟩, ⟨13, 18, 26⟩, ⟨14, 15, 26⟩, ⟨14, 16, 25⟩,
    ⟨14, 17, 27⟩, ⟨14, 18, 28⟩, ⟨15, 16, 28⟩, ⟨15, 17, 30⟩,
    ⟨15, 18, 29⟩, ⟨16, 17, 29⟩, ⟨16, 18, 30⟩, ⟨17, 18, 31⟩
  ]

def lowerEndpoint : List Nat :=
  [1, 1, 2, 2, 4, 4, 5, 5, 8, 8, 9, 11, 11, 12, 12, 15, 15, 16, 21]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem certificateAccepted_edges :
    certificateAccepted 19 31 152 edges lowerEndpoint = true := by decide

private def checkedWitness : {G : Coloring 19 31 // G.edges.card = 152} :=
  (certificate_sound edges lowerEndpoint certificateAccepted_edges).toColoring

/-- The 152-edge certificate interpreted as a coloring on 19 vertices. -/
def witness31 : Coloring 19 31 :=
  checkedWitness.val

end IntervalOrder19
