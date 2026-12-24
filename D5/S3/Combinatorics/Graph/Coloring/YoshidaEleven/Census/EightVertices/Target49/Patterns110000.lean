/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target49/Patterns110000
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target49/Upper.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target49/Upper.patterns_checked
   digest: Check a contiguous block of the certificate for G_K?GK. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target49.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target49.Patterns110000

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 1000000 in
theorem checked0_8 : ∀ i, 0 ≤ i → i < 8 → (fun i => checkPatternAt Target49.edges 11 (Target49.table.read 11 i)) i = true :=
  checkBlock_sound (start := 0) (count := 8) rfl

set_option linter.style.longLine.maxLineLength 125

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target49.Patterns110000
