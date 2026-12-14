/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Target
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen
   digest: Label the six edges in the checked chain certificate. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaSeven.ChainWitness

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges

open YoshidaSeven.ChainWitness

/-- The terminal target in the certificate's edge order. -/
def edges : Edges 9 := ![(0, 4), (1, 5), (2, 6), (3, 7), (0, 8), (4, 8)]

theorem edges_ne : ∀ i, (edges i).1 ≠ (edges i).2 := by decide

abbrev target := graph edges edges_ne

end D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges
