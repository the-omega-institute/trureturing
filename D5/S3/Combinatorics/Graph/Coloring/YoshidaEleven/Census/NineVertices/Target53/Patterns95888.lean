/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target53/Patterns95888
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target53/Upper.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target53/Upper.patterns_checked
   digest: Check a contiguous block of the certificate for H??G?Fo. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target53.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target53.Patterns95888

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 1000000 in
private theorem checked5888_5896 : ∀ i, 5888 ≤ i → i < 5896 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5888) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked5896_5904 : ∀ i, 5896 ≤ i → i < 5904 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5896) (count := 8) rfl

private theorem checked5888_5904 : ∀ i, 5888 ≤ i → i < 5904 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5888_5896 checked5896_5904

set_option maxHeartbeats 1000000 in
private theorem checked5904_5912 : ∀ i, 5904 ≤ i → i < 5912 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5904) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked5912_5920 : ∀ i, 5912 ≤ i → i < 5920 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5912) (count := 8) rfl

private theorem checked5904_5920 : ∀ i, 5904 ≤ i → i < 5920 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5904_5912 checked5912_5920

private theorem checked5888_5920 : ∀ i, 5888 ≤ i → i < 5920 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5888_5904 checked5904_5920

set_option maxHeartbeats 1000000 in
private theorem checked5920_5928 : ∀ i, 5920 ≤ i → i < 5928 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5920) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked5928_5936 : ∀ i, 5928 ≤ i → i < 5936 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5928) (count := 8) rfl

private theorem checked5920_5936 : ∀ i, 5920 ≤ i → i < 5936 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5920_5928 checked5928_5936

set_option maxHeartbeats 1000000 in
private theorem checked5936_5944 : ∀ i, 5936 ≤ i → i < 5944 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5936) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked5944_5952 : ∀ i, 5944 ≤ i → i < 5952 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5944) (count := 8) rfl

private theorem checked5936_5952 : ∀ i, 5936 ≤ i → i < 5952 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5936_5944 checked5944_5952

private theorem checked5920_5952 : ∀ i, 5920 ≤ i → i < 5952 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5920_5936 checked5936_5952

private theorem checked5888_5952 : ∀ i, 5888 ≤ i → i < 5952 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5888_5920 checked5920_5952

set_option maxHeartbeats 1000000 in
private theorem checked5952_5960 : ∀ i, 5952 ≤ i → i < 5960 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5952) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked5960_5968 : ∀ i, 5960 ≤ i → i < 5968 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5960) (count := 8) rfl

private theorem checked5952_5968 : ∀ i, 5952 ≤ i → i < 5968 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5952_5960 checked5960_5968

set_option maxHeartbeats 1000000 in
private theorem checked5968_5976 : ∀ i, 5968 ≤ i → i < 5976 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5968) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked5976_5984 : ∀ i, 5976 ≤ i → i < 5984 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5976) (count := 8) rfl

private theorem checked5968_5984 : ∀ i, 5968 ≤ i → i < 5984 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5968_5976 checked5976_5984

private theorem checked5952_5984 : ∀ i, 5952 ≤ i → i < 5984 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5952_5968 checked5968_5984

set_option maxHeartbeats 1000000 in
private theorem checked5984_5992 : ∀ i, 5984 ≤ i → i < 5992 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5984) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked5992_6000 : ∀ i, 5992 ≤ i → i < 6000 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 5992) (count := 8) rfl

private theorem checked5984_6000 : ∀ i, 5984 ≤ i → i < 6000 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5984_5992 checked5992_6000

set_option maxHeartbeats 1000000 in
private theorem checked6000_6008 : ∀ i, 6000 ≤ i → i < 6008 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6000) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked6008_6016 : ∀ i, 6008 ≤ i → i < 6016 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6008) (count := 8) rfl

private theorem checked6000_6016 : ∀ i, 6000 ≤ i → i < 6016 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6000_6008 checked6008_6016

private theorem checked5984_6016 : ∀ i, 5984 ≤ i → i < 6016 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5984_6000 checked6000_6016

private theorem checked5952_6016 : ∀ i, 5952 ≤ i → i < 6016 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5952_5984 checked5984_6016

private theorem checked5888_6016 : ∀ i, 5888 ≤ i → i < 6016 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5888_5952 checked5952_6016

set_option maxHeartbeats 1000000 in
private theorem checked6016_6024 : ∀ i, 6016 ≤ i → i < 6024 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6016) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked6024_6032 : ∀ i, 6024 ≤ i → i < 6032 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6024) (count := 8) rfl

private theorem checked6016_6032 : ∀ i, 6016 ≤ i → i < 6032 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6016_6024 checked6024_6032

set_option maxHeartbeats 1000000 in
private theorem checked6032_6040 : ∀ i, 6032 ≤ i → i < 6040 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6032) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked6040_6048 : ∀ i, 6040 ≤ i → i < 6048 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6040) (count := 8) rfl

private theorem checked6032_6048 : ∀ i, 6032 ≤ i → i < 6048 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6032_6040 checked6040_6048

private theorem checked6016_6048 : ∀ i, 6016 ≤ i → i < 6048 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6016_6032 checked6032_6048

set_option maxHeartbeats 1000000 in
private theorem checked6048_6056 : ∀ i, 6048 ≤ i → i < 6056 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6048) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked6056_6064 : ∀ i, 6056 ≤ i → i < 6064 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6056) (count := 8) rfl

private theorem checked6048_6064 : ∀ i, 6048 ≤ i → i < 6064 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6048_6056 checked6056_6064

set_option maxHeartbeats 1000000 in
private theorem checked6064_6072 : ∀ i, 6064 ≤ i → i < 6072 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6064) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked6072_6080 : ∀ i, 6072 ≤ i → i < 6080 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6072) (count := 8) rfl

private theorem checked6064_6080 : ∀ i, 6064 ≤ i → i < 6080 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6064_6072 checked6072_6080

private theorem checked6048_6080 : ∀ i, 6048 ≤ i → i < 6080 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6048_6064 checked6064_6080

private theorem checked6016_6080 : ∀ i, 6016 ≤ i → i < 6080 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6016_6048 checked6048_6080

set_option maxHeartbeats 1000000 in
private theorem checked6080_6088 : ∀ i, 6080 ≤ i → i < 6088 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6080) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked6088_6096 : ∀ i, 6088 ≤ i → i < 6096 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6088) (count := 8) rfl

private theorem checked6080_6096 : ∀ i, 6080 ≤ i → i < 6096 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6080_6088 checked6088_6096

set_option maxHeartbeats 1000000 in
private theorem checked6096_6104 : ∀ i, 6096 ≤ i → i < 6104 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6096) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked6104_6112 : ∀ i, 6104 ≤ i → i < 6112 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6104) (count := 8) rfl

private theorem checked6096_6112 : ∀ i, 6096 ≤ i → i < 6112 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6096_6104 checked6104_6112

private theorem checked6080_6112 : ∀ i, 6080 ≤ i → i < 6112 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6080_6096 checked6096_6112

set_option maxHeartbeats 1000000 in
private theorem checked6112_6120 : ∀ i, 6112 ≤ i → i < 6120 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6112) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked6120_6128 : ∀ i, 6120 ≤ i → i < 6128 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6120) (count := 8) rfl

private theorem checked6112_6128 : ∀ i, 6112 ≤ i → i < 6128 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6112_6120 checked6120_6128

set_option maxHeartbeats 1000000 in
private theorem checked6128_6136 : ∀ i, 6128 ≤ i → i < 6136 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6128) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked6136_6144 : ∀ i, 6136 ≤ i → i < 6144 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6136) (count := 8) rfl

private theorem checked6128_6144 : ∀ i, 6128 ≤ i → i < 6144 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6128_6136 checked6136_6144

private theorem checked6112_6144 : ∀ i, 6112 ≤ i → i < 6144 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6112_6128 checked6128_6144

private theorem checked6080_6144 : ∀ i, 6080 ≤ i → i < 6144 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6080_6112 checked6112_6144

private theorem checked6016_6144 : ∀ i, 6016 ≤ i → i < 6144 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6016_6080 checked6080_6144

theorem checked5888_6144 : ∀ i, 5888 ≤ i → i < 6144 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked5888_6016 checked6016_6144

set_option linter.style.longLine.maxLineLength 143

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target53.Patterns95888
