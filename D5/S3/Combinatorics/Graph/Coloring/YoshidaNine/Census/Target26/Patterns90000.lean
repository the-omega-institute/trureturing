/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Census/Target26/Patterns90000
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Census/Target26/Upper.forces_nine; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Census/Target26/Patterns90000.checked0_16
   digest: Check patterns on nine vertices for F@G]?. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target26.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target26.Patterns90000

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness Replay

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 500000 in
private theorem checked0_8 : ∀ i, 0 ≤ i → i < 8 → checkPattern9 edges grouped i = true :=
  checkBlock_sound (start := 0) (count := 8) rfl

set_option maxHeartbeats 500000 in
private theorem checked8_16 : ∀ i, 8 ≤ i → i < 16 → checkPattern9 edges grouped i = true :=
  checkBlock_sound (start := 8) (count := 8) rfl

theorem checked0_16 :
     ∀ i, 0 ≤ i → i < 16 → checkPattern9 edges grouped i = true :=
  replay_split checked0_8 checked8_16

-- The utility header and packed data can contain long lines.
set_option linter.style.longLine.maxLineLength 220

end D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target26.Patterns90000
