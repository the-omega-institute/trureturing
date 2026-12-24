/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/SixVertices/Target10/Patterns80768
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/SixVertices/Target10/Upper.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/SixVertices/Target10/Upper.patterns_checked
   digest: Check a contiguous block of the certificate for E@ow. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.SixVertices.Target10.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.SixVertices.Target10.Patterns80768

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 1000000 in
private theorem checked768_776 : ∀ i, 768 ≤ i → i < 776 → (fun i => checkPatternAt Target10.edges 8 (Target10.table.read 8 i)) i = true :=
  checkBlock_sound (start := 768) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked776_784 : ∀ i, 776 ≤ i → i < 784 → (fun i => checkPatternAt Target10.edges 8 (Target10.table.read 8 i)) i = true :=
  checkBlock_sound (start := 776) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked784_788 : ∀ i, 784 ≤ i → i < 788 → (fun i => checkPatternAt Target10.edges 8 (Target10.table.read 8 i)) i = true :=
  checkBlock_sound (start := 784) (count := 4) rfl

private theorem checked776_788 : ∀ i, 776 ≤ i → i < 788 → (fun i => checkPatternAt Target10.edges 8 (Target10.table.read 8 i)) i = true :=
  replay_split checked776_784 checked784_788

theorem checked768_788 : ∀ i, 768 ≤ i → i < 788 → (fun i => checkPatternAt Target10.edges 8 (Target10.table.read 8 i)) i = true :=
  replay_split checked768_776 checked776_788

set_option linter.style.longLine.maxLineLength 139

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.SixVertices.Target10.Patterns80768
