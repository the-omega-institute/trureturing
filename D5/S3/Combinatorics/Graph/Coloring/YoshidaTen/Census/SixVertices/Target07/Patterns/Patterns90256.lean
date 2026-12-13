/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Patterns/Patterns90256
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Upper.forces_ten; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Patterns/Patterns90256.checked256_271
   digest: Check patterns90256 in the prefix replay for EwCW. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Patterns90256

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 800000 in
private theorem checked256_264 : ∀ i, 256 ≤ i → i < 264 → (fun i => checkPattern edges 9 (grouped.patterns9 i)) i = true :=
  checkBlock_sound (start := 256) (count := 8) rfl

set_option maxHeartbeats 800000 in
private theorem checked264_271 : ∀ i, 264 ≤ i → i < 271 → (fun i => checkPattern edges 9 (grouped.patterns9 i)) i = true :=
  checkBlock_sound (start := 264) (count := 7) rfl

theorem checked256_271 : ∀ i, 256 ≤ i → i < 271 → (fun i => checkPattern edges 9 (grouped.patterns9 i)) i = true :=
  replay_split checked256_264 checked264_271

set_option linter.style.longLine.maxLineLength 253

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Patterns90256
