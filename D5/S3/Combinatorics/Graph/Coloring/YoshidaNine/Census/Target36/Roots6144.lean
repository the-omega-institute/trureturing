/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Census/Target36/Roots6144
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Census/Target36/Upper.forces_nine; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Census/Target36/Roots6144.checked6144_6178
   digest: Check catalog root assignments for G???^_. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target36.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target36.Roots6144

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness Replay

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 400000 in
theorem checked6144_6178 :
     ∀ i, 6144 ≤ i → i < 6178 → checkRoot grouped i = true :=
  checkBlock_sound (start := 6144) (count := 34) rfl

-- The utility header and packed data can contain long lines.
set_option linter.style.longLine.maxLineLength 221

end D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target36.Roots6144
