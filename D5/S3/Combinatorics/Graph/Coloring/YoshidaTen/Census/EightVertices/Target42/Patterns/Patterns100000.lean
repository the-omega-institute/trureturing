/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/EightVertices/Target42/Patterns/Patterns100000
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/EightVertices/Target42/Upper.forces_ten; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/EightVertices/Target42/Patterns/Patterns100000.checked0_14
   digest: Check patterns100000 in the prefix replay for G?o__K. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.EightVertices.Target42.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.EightVertices.Target42.Patterns100000

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 800000 in
private theorem checked0_8 : ∀ i, 0 ≤ i → i < 8 → (fun i => checkPattern edges 10 (grouped.patterns10 i)) i = true :=
  checkBlock_sound (start := 0) (count := 8) rfl

set_option maxHeartbeats 800000 in
private theorem checked8_14 : ∀ i, 8 ≤ i → i < 14 → (fun i => checkPattern edges 10 (grouped.patterns10 i)) i = true :=
  checkBlock_sound (start := 8) (count := 6) rfl

theorem checked0_14 : ∀ i, 0 ≤ i → i < 14 → (fun i => checkPattern edges 10 (grouped.patterns10 i)) i = true :=
  replay_split checked0_8 checked8_14

set_option linter.style.longLine.maxLineLength 255

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.EightVertices.Target42.Patterns100000
