/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/EightVertices/Target39/Patterns/Patterns90000
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/EightVertices/Target39/Upper.forces_ten; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/EightVertices/Target39/Patterns/Patterns90000.checked0_41
   digest: Check patterns90000 in the prefix replay for G??HeG. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.EightVertices.Target39.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.EightVertices.Target39.Patterns90000

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 800000 in
private theorem checked0_8 : ∀ i, 0 ≤ i → i < 8 → (fun i => checkPattern edges 9 (grouped.patterns9 i)) i = true :=
  checkBlock_sound (start := 0) (count := 8) rfl

set_option maxHeartbeats 800000 in
private theorem checked8_16 : ∀ i, 8 ≤ i → i < 16 → (fun i => checkPattern edges 9 (grouped.patterns9 i)) i = true :=
  checkBlock_sound (start := 8) (count := 8) rfl

set_option maxHeartbeats 800000 in
private theorem checked16_24 : ∀ i, 16 ≤ i → i < 24 → (fun i => checkPattern edges 9 (grouped.patterns9 i)) i = true :=
  checkBlock_sound (start := 16) (count := 8) rfl

private theorem checked8_24 : ∀ i, 8 ≤ i → i < 24 → (fun i => checkPattern edges 9 (grouped.patterns9 i)) i = true :=
  replay_split checked8_16 checked16_24

private theorem checked0_24 : ∀ i, 0 ≤ i → i < 24 → (fun i => checkPattern edges 9 (grouped.patterns9 i)) i = true :=
  replay_split checked0_8 checked8_24

set_option maxHeartbeats 800000 in
private theorem checked24_32 : ∀ i, 24 ≤ i → i < 32 → (fun i => checkPattern edges 9 (grouped.patterns9 i)) i = true :=
  checkBlock_sound (start := 24) (count := 8) rfl

set_option maxHeartbeats 800000 in
private theorem checked32_40 : ∀ i, 32 ≤ i → i < 40 → (fun i => checkPattern edges 9 (grouped.patterns9 i)) i = true :=
  checkBlock_sound (start := 32) (count := 8) rfl

set_option maxHeartbeats 800000 in
private theorem checked40_41 : ∀ i, 40 ≤ i → i < 41 → (fun i => checkPattern edges 9 (grouped.patterns9 i)) i = true :=
  checkBlock_sound (start := 40) (count := 1) rfl

private theorem checked32_41 : ∀ i, 32 ≤ i → i < 41 → (fun i => checkPattern edges 9 (grouped.patterns9 i)) i = true :=
  replay_split checked32_40 checked40_41

private theorem checked24_41 : ∀ i, 24 ≤ i → i < 41 → (fun i => checkPattern edges 9 (grouped.patterns9 i)) i = true :=
  replay_split checked24_32 checked32_41

theorem checked0_41 : ∀ i, 0 ≤ i → i < 41 → (fun i => checkPattern edges 9 (grouped.patterns9 i)) i = true :=
  replay_split checked0_24 checked24_41

set_option linter.style.longLine.maxLineLength 254

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.EightVertices.Target39.Patterns90000
