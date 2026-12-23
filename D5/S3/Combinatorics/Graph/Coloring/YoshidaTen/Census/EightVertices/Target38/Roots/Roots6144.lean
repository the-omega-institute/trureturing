/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/EightVertices/Target38/Roots/Roots6144
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/EightVertices/Target38/Upper.forces_ten; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/EightVertices/Target38/Roots/Roots6144.checked6144_6178
   digest: Check roots6144 in the prefix replay for G??GfC. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.EightVertices.Target38.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.EightVertices.Target38.Roots6144

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 600000 in
theorem checked6144_6178 : ∀ i, 6144 ≤ i → i < 6178 → checkRoot grouped i = true :=
  checkBlock_sound (start := 6144) (count := 34) rfl

set_option linter.style.longLine.maxLineLength 252

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.EightVertices.Target38.Roots6144
