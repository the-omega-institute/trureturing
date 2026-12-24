/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target06/Patterns/Patterns90000
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target06/Upper.forces_ten; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target06/Patterns/Patterns90000.checked0_11
   digest: Check patterns90000 in the prefix replay for E_Kw. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target06.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target06.Patterns90000

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 800000 in
private theorem checked0_8 : ∀ i, 0 ≤ i → i < 8 → (fun i => checkPattern edges 9 (grouped.patterns9 i)) i = true :=
  checkBlock_sound (start := 0) (count := 8) rfl

set_option maxHeartbeats 800000 in
private theorem checked8_11 : ∀ i, 8 ≤ i → i < 11 → (fun i => checkPattern edges 9 (grouped.patterns9 i)) i = true :=
  checkBlock_sound (start := 8) (count := 3) rfl

theorem checked0_11 : ∀ i, 0 ≤ i → i < 11 → (fun i => checkPattern edges 9 (grouped.patterns9 i)) i = true :=
  replay_split checked0_8 checked8_11

set_option linter.style.longLine.maxLineLength 250

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target06.Patterns90000
