/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target47/Patterns90256
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target47/Upper.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target47/Upper.patterns_checked
   digest: Check a contiguous block of the certificate for GGC?KK. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target47.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target47.Patterns90256

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 1000000 in
theorem checked256_264 : ∀ i, 256 ≤ i → i < 264 → (fun i => checkPatternAt Target47.edges 9 (Target47.table.read 9 i)) i = true :=
  checkBlock_sound (start := 256) (count := 8) rfl

set_option linter.style.longLine.maxLineLength 131

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target47.Patterns90256
