/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/EightVertices/Target40/Patterns/Patterns81024
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/EightVertices/Target40/Upper.forces_ten; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/EightVertices/Target40/Patterns/Patterns81024.checked1024_1036
   digest: Check patterns81024 in the prefix replay for G??O^?. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.EightVertices.Target40.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.EightVertices.Target40.Patterns81024

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 800000 in
private theorem checked1024_1032 : ∀ i, 1024 ≤ i → i < 1032 → (fun i => checkPattern edges 8 (grouped.patterns8 i)) i = true :=
  checkBlock_sound (start := 1024) (count := 8) rfl

set_option maxHeartbeats 800000 in
private theorem checked1032_1036 : ∀ i, 1032 ≤ i → i < 1036 → (fun i => checkPattern edges 8 (grouped.patterns8 i)) i = true :=
  checkBlock_sound (start := 1032) (count := 4) rfl

theorem checked1024_1036 : ∀ i, 1024 ≤ i → i < 1036 → (fun i => checkPattern edges 8 (grouped.patterns8 i)) i = true :=
  replay_split checked1024_1032 checked1032_1036

set_option linter.style.longLine.maxLineLength 259

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.EightVertices.Target40.Patterns81024
