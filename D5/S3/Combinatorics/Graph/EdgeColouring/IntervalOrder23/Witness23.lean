/- GID: D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder23/Witness23
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder23/Witness23
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder23/Optimum23.exactOptimum23; instance=D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder23/Witness23.certificateAccepted_edges
   digest: A checked 232-edge coloring attains span 38 at order 23. -/

/-
 admission_basis: escape-witness
 Direct frozen dependencies:
 - D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Coloring
   statement_id: sha256:58487ee5203a70926b2827aa43813876104d96feb8a5d42f148fd474498c3b8e
 - D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/WitnessCertificate
   statement_id: sha256:17ef158ba4c8c6ef692b31a78c3c763257d585498820f0e893c7735f4e0c2487
 proof_shape and live content
 certificateAccepted_edges discharges the checker premise for the attaining list.
 The witness definition applies checker soundness and the typed builder.
 The edge list colors K22 with 37 colors and adds the pendant edge (20, 22) of color 38.
-/

import D5.S3.Combinatorics.Graph.EdgeColouring.IntervalColoring.WitnessCertificate

/-! A finite span-38 witness on 23 vertices. -/

set_option autoImplicit false

namespace IntervalOrder23

open IntervalColoring

def edges : List WitnessEdge :=
  [
    ⟨0, 1, 1⟩, ⟨0, 3, 2⟩, ⟨1, 2, 2⟩, ⟨0, 2, 3⟩, ⟨1, 3, 3⟩,
    ⟨0, 4, 4⟩, ⟨1, 5, 4⟩, ⟨2, 3, 4⟩, ⟨0, 7, 5⟩, ⟨1, 6, 5⟩,
    ⟨2, 5, 5⟩, ⟨3, 4, 5⟩, ⟨0, 6, 6⟩, ⟨1, 7, 6⟩, ⟨2, 4, 6⟩,
    ⟨3, 5, 6⟩, ⟨0, 5, 7⟩, ⟨1, 8, 7⟩, ⟨2, 9, 7⟩, ⟨3, 6, 7⟩,
    ⟨4, 7, 7⟩, ⟨0, 8, 8⟩, ⟨1, 9, 8⟩, ⟨2, 6, 8⟩, ⟨3, 7, 8⟩,
    ⟨4, 5, 8⟩, ⟨0, 11, 9⟩, ⟨1, 10, 9⟩, ⟨2, 7, 9⟩, ⟨3, 8, 9⟩,
    ⟨4, 9, 9⟩, ⟨5, 6, 9⟩, ⟨0, 10, 10⟩, ⟨1, 11, 10⟩, ⟨2, 8, 10⟩,
    ⟨3, 9, 10⟩, ⟨4, 6, 10⟩, ⟨5, 7, 10⟩, ⟨0, 13, 11⟩, ⟨1, 4, 11⟩,
    ⟨2, 11, 11⟩, ⟨3, 12, 11⟩, ⟨5, 10, 11⟩, ⟨6, 9, 11⟩, ⟨7, 8, 11⟩,
    ⟨0, 12, 12⟩, ⟨1, 13, 12⟩, ⟨2, 10, 12⟩, ⟨3, 11, 12⟩, ⟨4, 8, 12⟩,
    ⟨5, 9, 12⟩, ⟨6, 7, 12⟩, ⟨0, 14, 13⟩, ⟨1, 15, 13⟩, ⟨2, 12, 13⟩,
    ⟨3, 13, 13⟩, ⟨4, 10, 13⟩, ⟨5, 11, 13⟩, ⟨6, 8, 13⟩, ⟨7, 9, 13⟩,
    ⟨0, 9, 14⟩, ⟨1, 16, 14⟩, ⟨2, 17, 14⟩, ⟨3, 14, 14⟩, ⟨4, 15, 14⟩,
    ⟨5, 12, 14⟩, ⟨6, 13, 14⟩, ⟨7, 10, 14⟩, ⟨8, 11, 14⟩, ⟨0, 16, 15⟩,
    ⟨1, 17, 15⟩, ⟨2, 14, 15⟩, ⟨3, 15, 15⟩, ⟨4, 12, 15⟩, ⟨5, 13, 15⟩,
    ⟨6, 10, 15⟩, ⟨7, 11, 15⟩, ⟨8, 9, 15⟩, ⟨0, 18, 16⟩, ⟨1, 19, 16⟩,
    ⟨2, 16, 16⟩, ⟨3, 17, 16⟩, ⟨4, 14, 16⟩, ⟨5, 15, 16⟩, ⟨6, 12, 16⟩,
    ⟨7, 13, 16⟩, ⟨8, 10, 16⟩, ⟨9, 11, 16⟩, ⟨0, 20, 17⟩, ⟨1, 21, 17⟩,
    ⟨2, 18, 17⟩, ⟨3, 19, 17⟩, ⟨4, 16, 17⟩, ⟨5, 17, 17⟩, ⟨6, 14, 17⟩,
    ⟨7, 15, 17⟩, ⟨8, 12, 17⟩, ⟨9, 13, 17⟩, ⟨10, 11, 17⟩, ⟨0, 15, 18⟩,
    ⟨1, 18, 18⟩, ⟨2, 13, 18⟩, ⟨3, 16, 18⟩, ⟨4, 21, 18⟩, ⟨5, 8, 18⟩,
    ⟨6, 19, 18⟩, ⟨7, 20, 18⟩, ⟨9, 14, 18⟩, ⟨10, 17, 18⟩, ⟨11, 12, 18⟩,
    ⟨0, 17, 19⟩, ⟨1, 20, 19⟩, ⟨2, 21, 19⟩, ⟨3, 18, 19⟩, ⟨4, 11, 19⟩,
    ⟨5, 14, 19⟩, ⟨6, 15, 19⟩, ⟨7, 12, 19⟩, ⟨8, 19, 19⟩, ⟨9, 10, 19⟩,
    ⟨13, 16, 19⟩, ⟨0, 19, 20⟩, ⟨1, 12, 20⟩, ⟨2, 15, 20⟩, ⟨3, 10, 20⟩,
    ⟨4, 17, 20⟩, ⟨5, 16, 20⟩, ⟨6, 21, 20⟩, ⟨7, 14, 20⟩, ⟨8, 13, 20⟩,
    ⟨9, 20, 20⟩, ⟨11, 18, 20⟩, ⟨0, 21, 21⟩, ⟨1, 14, 21⟩, ⟨2, 19, 21⟩,
    ⟨3, 20, 21⟩, ⟨4, 13, 21⟩, ⟨5, 18, 21⟩, ⟨6, 11, 21⟩, ⟨7, 16, 21⟩,
    ⟨8, 17, 21⟩, ⟨9, 12, 21⟩, ⟨10, 15, 21⟩, ⟨2, 20, 22⟩, ⟨3, 21, 22⟩,
    ⟨4, 18, 22⟩, ⟨5, 19, 22⟩, ⟨6, 16, 22⟩, ⟨7, 17, 22⟩, ⟨8, 14, 22⟩,
    ⟨9, 15, 22⟩, ⟨10, 12, 22⟩, ⟨11, 13, 22⟩, ⟨4, 19, 23⟩, ⟨5, 20, 23⟩,
    ⟨6, 17, 23⟩, ⟨7, 18, 23⟩, ⟨8, 15, 23⟩, ⟨9, 16, 23⟩, ⟨10, 13, 23⟩,
    ⟨11, 14, 23⟩, ⟨12, 21, 23⟩, ⟨4, 20, 24⟩, ⟨5, 21, 24⟩, ⟨6, 18, 24⟩,
    ⟨7, 19, 24⟩, ⟨8, 16, 24⟩, ⟨9, 17, 24⟩, ⟨10, 14, 24⟩, ⟨11, 15, 24⟩,
    ⟨12, 13, 24⟩, ⟨6, 20, 25⟩, ⟨7, 21, 25⟩, ⟨8, 18, 25⟩, ⟨9, 19, 25⟩,
    ⟨10, 16, 25⟩, ⟨11, 17, 25⟩, ⟨12, 14, 25⟩, ⟨13, 15, 25⟩, ⟨8, 21, 26⟩,
    ⟨9, 18, 26⟩, ⟨10, 19, 26⟩, ⟨11, 16, 26⟩, ⟨12, 15, 26⟩, ⟨13, 14, 26⟩,
    ⟨17, 20, 26⟩, ⟨8, 20, 27⟩, ⟨9, 21, 27⟩, ⟨10, 18, 27⟩, ⟨11, 19, 27⟩,
    ⟨12, 16, 27⟩, ⟨13, 17, 27⟩, ⟨14, 15, 27⟩, ⟨10, 21, 28⟩, ⟨11, 20, 28⟩,
    ⟨12, 17, 28⟩, ⟨13, 18, 28⟩, ⟨14, 19, 28⟩, ⟨15, 16, 28⟩, ⟨10, 20, 29⟩,
    ⟨11, 21, 29⟩, ⟨12, 18, 29⟩, ⟨13, 19, 29⟩, ⟨14, 16, 29⟩, ⟨15, 17, 29⟩,
    ⟨12, 19, 30⟩, ⟨13, 20, 30⟩, ⟨14, 17, 30⟩, ⟨15, 18, 30⟩, ⟨16, 21, 30⟩,
    ⟨12, 20, 31⟩, ⟨13, 21, 31⟩, ⟨14, 18, 31⟩, ⟨15, 19, 31⟩, ⟨16, 17, 31⟩,
    ⟨14, 21, 32⟩, ⟨15, 20, 32⟩, ⟨16, 19, 32⟩, ⟨17, 18, 32⟩, ⟨14, 20, 33⟩,
    ⟨15, 21, 33⟩, ⟨16, 18, 33⟩, ⟨17, 19, 33⟩, ⟨16, 20, 34⟩, ⟨17, 21, 34⟩,
    ⟨18, 19, 34⟩, ⟨18, 21, 35⟩, ⟨19, 20, 35⟩, ⟨18, 20, 36⟩, ⟨19, 21, 36⟩,
    ⟨20, 21, 37⟩, ⟨20, 22, 38⟩
  ]

def lowerEndpoint : List Nat :=
  [1, 1, 2, 2, 4, 4, 5, 5, 7, 7, 9, 9, 11, 11, 13, 13, 14, 14, 16, 16, 17, 17, 38]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem certificateAccepted_edges :
    certificateAccepted 23 38 232 edges lowerEndpoint = true := by
  decide

private def checkedWitness : {G : Coloring 23 38 // G.edges.card = 232} :=
  (certificate_sound edges lowerEndpoint certificateAccepted_edges).toColoring

/-- The 232-edge certificate interpreted as a coloring on 23 vertices. -/
def witness38 : Coloring 23 38 :=
  checkedWitness.val

end IntervalOrder23
