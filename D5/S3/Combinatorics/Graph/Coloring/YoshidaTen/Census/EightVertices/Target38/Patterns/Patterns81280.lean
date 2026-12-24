/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/EightVertices/Target38/Patterns/Patterns81280
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/EightVertices/Target38/Upper.forces_ten; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/EightVertices/Target38/Patterns/Patterns81280.checked1280_1319
   digest: Check patterns81280 in the prefix replay for G??GfC. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.EightVertices.Target38.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.EightVertices.Target38.Patterns81280

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 800000 in
private theorem checked1280_1288 : ∀ i, 1280 ≤ i → i < 1288 → (fun i => checkPattern edges 8 (grouped.patterns8 i)) i = true :=
  checkBlock_sound (start := 1280) (count := 8) rfl

set_option maxHeartbeats 800000 in
private theorem checked1288_1296 : ∀ i, 1288 ≤ i → i < 1296 → (fun i => checkPattern edges 8 (grouped.patterns8 i)) i = true :=
  checkBlock_sound (start := 1288) (count := 8) rfl

private theorem checked1280_1296 : ∀ i, 1280 ≤ i → i < 1296 → (fun i => checkPattern edges 8 (grouped.patterns8 i)) i = true :=
  replay_split checked1280_1288 checked1288_1296

set_option maxHeartbeats 800000 in
private theorem checked1296_1304 : ∀ i, 1296 ≤ i → i < 1304 → (fun i => checkPattern edges 8 (grouped.patterns8 i)) i = true :=
  checkBlock_sound (start := 1296) (count := 8) rfl

set_option maxHeartbeats 800000 in
private theorem checked1304_1312 : ∀ i, 1304 ≤ i → i < 1312 → (fun i => checkPattern edges 8 (grouped.patterns8 i)) i = true :=
  checkBlock_sound (start := 1304) (count := 8) rfl

set_option maxHeartbeats 800000 in
private theorem checked1312_1319 : ∀ i, 1312 ≤ i → i < 1319 → (fun i => checkPattern edges 8 (grouped.patterns8 i)) i = true :=
  checkBlock_sound (start := 1312) (count := 7) rfl

private theorem checked1304_1319 : ∀ i, 1304 ≤ i → i < 1319 → (fun i => checkPattern edges 8 (grouped.patterns8 i)) i = true :=
  replay_split checked1304_1312 checked1312_1319

private theorem checked1296_1319 : ∀ i, 1296 ≤ i → i < 1319 → (fun i => checkPattern edges 8 (grouped.patterns8 i)) i = true :=
  replay_split checked1296_1304 checked1304_1319

theorem checked1280_1319 : ∀ i, 1280 ≤ i → i < 1319 → (fun i => checkPattern edges 8 (grouped.patterns8 i)) i = true :=
  replay_split checked1280_1296 checked1296_1319

set_option linter.style.longLine.maxLineLength 259

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.EightVertices.Target38.Patterns81280
