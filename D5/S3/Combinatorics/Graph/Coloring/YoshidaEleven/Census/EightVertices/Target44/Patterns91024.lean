/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target44/Patterns91024
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target44/Upper.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target44/Upper.patterns_checked
   digest: Check a contiguous block of the certificate for G???No. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target44.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target44.Patterns91024

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 1000000 in
private theorem checked1024_1032 : ∀ i, 1024 ≤ i → i < 1032 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1024) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked1032_1040 : ∀ i, 1032 ≤ i → i < 1040 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1032) (count := 8) rfl

private theorem checked1024_1040 : ∀ i, 1024 ≤ i → i < 1040 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1024_1032 checked1032_1040

set_option maxHeartbeats 1000000 in
private theorem checked1040_1048 : ∀ i, 1040 ≤ i → i < 1048 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1040) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked1048_1056 : ∀ i, 1048 ≤ i → i < 1056 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1048) (count := 8) rfl

private theorem checked1040_1056 : ∀ i, 1040 ≤ i → i < 1056 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1040_1048 checked1048_1056

private theorem checked1024_1056 : ∀ i, 1024 ≤ i → i < 1056 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1024_1040 checked1040_1056

set_option maxHeartbeats 1000000 in
private theorem checked1056_1064 : ∀ i, 1056 ≤ i → i < 1064 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1056) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked1064_1072 : ∀ i, 1064 ≤ i → i < 1072 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1064) (count := 8) rfl

private theorem checked1056_1072 : ∀ i, 1056 ≤ i → i < 1072 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1056_1064 checked1064_1072

set_option maxHeartbeats 1000000 in
private theorem checked1072_1080 : ∀ i, 1072 ≤ i → i < 1080 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1072) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked1080_1088 : ∀ i, 1080 ≤ i → i < 1088 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1080) (count := 8) rfl

private theorem checked1072_1088 : ∀ i, 1072 ≤ i → i < 1088 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1072_1080 checked1080_1088

private theorem checked1056_1088 : ∀ i, 1056 ≤ i → i < 1088 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1056_1072 checked1072_1088

private theorem checked1024_1088 : ∀ i, 1024 ≤ i → i < 1088 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1024_1056 checked1056_1088

set_option maxHeartbeats 1000000 in
private theorem checked1088_1096 : ∀ i, 1088 ≤ i → i < 1096 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1088) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked1096_1104 : ∀ i, 1096 ≤ i → i < 1104 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1096) (count := 8) rfl

private theorem checked1088_1104 : ∀ i, 1088 ≤ i → i < 1104 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1088_1096 checked1096_1104

set_option maxHeartbeats 1000000 in
private theorem checked1104_1112 : ∀ i, 1104 ≤ i → i < 1112 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1104) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked1112_1120 : ∀ i, 1112 ≤ i → i < 1120 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1112) (count := 8) rfl

private theorem checked1104_1120 : ∀ i, 1104 ≤ i → i < 1120 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1104_1112 checked1112_1120

private theorem checked1088_1120 : ∀ i, 1088 ≤ i → i < 1120 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1088_1104 checked1104_1120

set_option maxHeartbeats 1000000 in
private theorem checked1120_1128 : ∀ i, 1120 ≤ i → i < 1128 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1120) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked1128_1136 : ∀ i, 1128 ≤ i → i < 1136 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1128) (count := 8) rfl

private theorem checked1120_1136 : ∀ i, 1120 ≤ i → i < 1136 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1120_1128 checked1128_1136

set_option maxHeartbeats 1000000 in
private theorem checked1136_1144 : ∀ i, 1136 ≤ i → i < 1144 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1136) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked1144_1152 : ∀ i, 1144 ≤ i → i < 1152 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1144) (count := 8) rfl

private theorem checked1136_1152 : ∀ i, 1136 ≤ i → i < 1152 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1136_1144 checked1144_1152

private theorem checked1120_1152 : ∀ i, 1120 ≤ i → i < 1152 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1120_1136 checked1136_1152

private theorem checked1088_1152 : ∀ i, 1088 ≤ i → i < 1152 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1088_1120 checked1120_1152

private theorem checked1024_1152 : ∀ i, 1024 ≤ i → i < 1152 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1024_1088 checked1088_1152

set_option maxHeartbeats 1000000 in
private theorem checked1152_1160 : ∀ i, 1152 ≤ i → i < 1160 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1152) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked1160_1168 : ∀ i, 1160 ≤ i → i < 1168 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1160) (count := 8) rfl

private theorem checked1152_1168 : ∀ i, 1152 ≤ i → i < 1168 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1152_1160 checked1160_1168

set_option maxHeartbeats 1000000 in
private theorem checked1168_1176 : ∀ i, 1168 ≤ i → i < 1176 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1168) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked1176_1184 : ∀ i, 1176 ≤ i → i < 1184 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1176) (count := 8) rfl

private theorem checked1168_1184 : ∀ i, 1168 ≤ i → i < 1184 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1168_1176 checked1176_1184

private theorem checked1152_1184 : ∀ i, 1152 ≤ i → i < 1184 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1152_1168 checked1168_1184

set_option maxHeartbeats 1000000 in
private theorem checked1184_1192 : ∀ i, 1184 ≤ i → i < 1192 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1184) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked1192_1200 : ∀ i, 1192 ≤ i → i < 1200 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1192) (count := 8) rfl

private theorem checked1184_1200 : ∀ i, 1184 ≤ i → i < 1200 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1184_1192 checked1192_1200

set_option maxHeartbeats 1000000 in
private theorem checked1200_1208 : ∀ i, 1200 ≤ i → i < 1208 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1200) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked1208_1216 : ∀ i, 1208 ≤ i → i < 1216 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1208) (count := 8) rfl

private theorem checked1200_1216 : ∀ i, 1200 ≤ i → i < 1216 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1200_1208 checked1208_1216

private theorem checked1184_1216 : ∀ i, 1184 ≤ i → i < 1216 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1184_1200 checked1200_1216

private theorem checked1152_1216 : ∀ i, 1152 ≤ i → i < 1216 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1152_1184 checked1184_1216

set_option maxHeartbeats 1000000 in
private theorem checked1216_1224 : ∀ i, 1216 ≤ i → i < 1224 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1216) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked1224_1232 : ∀ i, 1224 ≤ i → i < 1232 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1224) (count := 8) rfl

private theorem checked1216_1232 : ∀ i, 1216 ≤ i → i < 1232 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1216_1224 checked1224_1232

set_option maxHeartbeats 1000000 in
private theorem checked1232_1240 : ∀ i, 1232 ≤ i → i < 1240 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1232) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked1240_1248 : ∀ i, 1240 ≤ i → i < 1248 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1240) (count := 8) rfl

private theorem checked1232_1248 : ∀ i, 1232 ≤ i → i < 1248 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1232_1240 checked1240_1248

private theorem checked1216_1248 : ∀ i, 1216 ≤ i → i < 1248 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1216_1232 checked1232_1248

set_option maxHeartbeats 1000000 in
private theorem checked1248_1256 : ∀ i, 1248 ≤ i → i < 1256 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1248) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked1256_1264 : ∀ i, 1256 ≤ i → i < 1264 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1256) (count := 8) rfl

private theorem checked1248_1264 : ∀ i, 1248 ≤ i → i < 1264 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1248_1256 checked1256_1264

set_option maxHeartbeats 1000000 in
private theorem checked1264_1272 : ∀ i, 1264 ≤ i → i < 1272 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1264) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked1272_1280 : ∀ i, 1272 ≤ i → i < 1280 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1272) (count := 8) rfl

private theorem checked1264_1280 : ∀ i, 1264 ≤ i → i < 1280 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1264_1272 checked1272_1280

private theorem checked1248_1280 : ∀ i, 1248 ≤ i → i < 1280 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1248_1264 checked1264_1280

private theorem checked1216_1280 : ∀ i, 1216 ≤ i → i < 1280 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1216_1248 checked1248_1280

private theorem checked1152_1280 : ∀ i, 1152 ≤ i → i < 1280 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1152_1216 checked1216_1280

theorem checked1024_1280 : ∀ i, 1024 ≤ i → i < 1280 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1024_1152 checked1152_1280

set_option linter.style.longLine.maxLineLength 143

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target44.Patterns91024
