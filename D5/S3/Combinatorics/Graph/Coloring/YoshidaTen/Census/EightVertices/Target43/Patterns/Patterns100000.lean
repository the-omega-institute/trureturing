/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/EightVertices/Target43/Patterns/Patterns100000
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/EightVertices/Target43/Upper.forces_ten; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/EightVertices/Target43/Patterns/Patterns100000.checked0_4
   digest: Check patterns100000 in the prefix replay for G_?@Gs. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.EightVertices.Target43.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.EightVertices.Target43.Patterns100000

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 800000 in
theorem checked0_4 : ∀ i, 0 ≤ i → i < 4 → (fun i => checkPattern edges 10 (grouped.patterns10 i)) i = true :=
  checkBlock_sound (start := 0) (count := 4) rfl

set_option linter.style.longLine.maxLineLength 254

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.EightVertices.Target43.Patterns100000
