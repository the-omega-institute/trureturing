/- GID: D5/S3/Combinatorics/Graph/Distances/RadialMoore/DegreeFourRefutation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Distances/RadialMoore/DegreeFourRefutation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Finite, mathlib/module/Mathlib.Combinatorics.SimpleGraph.Metric]
   utility: kind=bounded-enumeration; basis=refutes=gid:D5/S3/Combinatorics/Graph/Distances/RadialMoore/DegreeFourRefutation.claim; result=D5/S3/Combinatorics/Graph/Distances/RadialMoore/DegreeFourRefutation.result; claim=D5/S3/Combinatorics/Graph/Distances/RadialMoore/DegreeFourRefutation.claim
   digest: No connected simple 4-regular graph on 17 vertices satisfies the degree-four radius-two plus one-outlier condition. -/

module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
import all D5.S3.Combinatorics.Graph.Distances.RadialMoore.DegreeFour.Boundary

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.Distances.RadialMoore.DegreeFourRefutation

/-- The existence assertion for the degree-four boundary. -/
public def claim : Prop :=
  ∃ (V : Type) (vertices : Fintype V) (G : SimpleGraph V)
    (adjacency : DecidableRel G.Adj) (root : V),
      letI : Fintype V := vertices
      letI : DecidableRel G.Adj := adjacency
      Fintype.card V = 17 ∧
      G.IsRegularOfDegree 4 ∧
      G.Connected ∧
      (∀ v, G.dist root v ≤ 2) ∧
      (∀ u v w, 2 < G.dist u v → 2 < G.dist u w → v = w)

/-- The degree-four boundary is empty. -/
public theorem result : ¬ claim := by
  rintro ⟨V, vertices, G, adjacency, root, horder, hreg, hconn, hroot, houtlier⟩
  letI : Fintype V := vertices
  letI : DecidableRel G.Adj := adjacency
  exact DegreeFour.no_degree_four_radius_two G horder hreg hconn root hroot houtlier

end D5.S3.Combinatorics.Graph.Distances.RadialMoore.DegreeFourRefutation
