/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/PatternChecks/Order10/Patterns101024
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/Patterns.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/PatternChecks/Order10/Patterns101024.checked1024_1236
   digest: Check a block of order-10 chain patterns. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Data

/-! Check a block of order-10 chain patterns. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Patterns101024

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked1024_1032 : ∀ i, 1024 ≤ i → i < 1032 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1024) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked1032_1040 : ∀ i, 1032 ≤ i → i < 1040 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1032) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked1040_1048 : ∀ i, 1040 ≤ i → i < 1048 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1040) (count := 8) rfl

private theorem checked1032_1048 : ∀ i, 1032 ≤ i → i < 1048 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1032_1040 checked1040_1048

private theorem checked1024_1048 : ∀ i, 1024 ≤ i → i < 1048 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1024_1032 checked1032_1048

set_option maxHeartbeats 2000000 in
private theorem checked1048_1056 : ∀ i, 1048 ≤ i → i < 1056 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1048) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked1056_1064 : ∀ i, 1056 ≤ i → i < 1064 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1056) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked1064_1072 : ∀ i, 1064 ≤ i → i < 1072 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1064) (count := 8) rfl

private theorem checked1056_1072 : ∀ i, 1056 ≤ i → i < 1072 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1056_1064 checked1064_1072

private theorem checked1048_1072 : ∀ i, 1048 ≤ i → i < 1072 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1048_1056 checked1056_1072

private theorem checked1024_1072 : ∀ i, 1024 ≤ i → i < 1072 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1024_1048 checked1048_1072

set_option maxHeartbeats 2000000 in
private theorem checked1072_1080 : ∀ i, 1072 ≤ i → i < 1080 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1072) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked1080_1088 : ∀ i, 1080 ≤ i → i < 1088 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1080) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked1088_1096 : ∀ i, 1088 ≤ i → i < 1096 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1088) (count := 8) rfl

private theorem checked1080_1096 : ∀ i, 1080 ≤ i → i < 1096 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1080_1088 checked1088_1096

private theorem checked1072_1096 : ∀ i, 1072 ≤ i → i < 1096 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1072_1080 checked1080_1096

set_option maxHeartbeats 2000000 in
private theorem checked1096_1104 : ∀ i, 1096 ≤ i → i < 1104 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1096) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked1104_1112 : ∀ i, 1104 ≤ i → i < 1112 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1104) (count := 8) rfl

private theorem checked1096_1112 : ∀ i, 1096 ≤ i → i < 1112 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1096_1104 checked1104_1112

set_option maxHeartbeats 2000000 in
private theorem checked1112_1120 : ∀ i, 1112 ≤ i → i < 1120 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1112) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked1120_1128 : ∀ i, 1120 ≤ i → i < 1128 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1120) (count := 8) rfl

private theorem checked1112_1128 : ∀ i, 1112 ≤ i → i < 1128 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1112_1120 checked1120_1128

private theorem checked1096_1128 : ∀ i, 1096 ≤ i → i < 1128 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1096_1112 checked1112_1128

private theorem checked1072_1128 : ∀ i, 1072 ≤ i → i < 1128 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1072_1096 checked1096_1128

private theorem checked1024_1128 : ∀ i, 1024 ≤ i → i < 1128 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1024_1072 checked1072_1128

set_option maxHeartbeats 2000000 in
private theorem checked1128_1136 : ∀ i, 1128 ≤ i → i < 1136 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1128) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked1136_1144 : ∀ i, 1136 ≤ i → i < 1144 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1136) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked1144_1152 : ∀ i, 1144 ≤ i → i < 1152 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1144) (count := 8) rfl

private theorem checked1136_1152 : ∀ i, 1136 ≤ i → i < 1152 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1136_1144 checked1144_1152

private theorem checked1128_1152 : ∀ i, 1128 ≤ i → i < 1152 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1128_1136 checked1136_1152

set_option maxHeartbeats 2000000 in
private theorem checked1152_1160 : ∀ i, 1152 ≤ i → i < 1160 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1152) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked1160_1168 : ∀ i, 1160 ≤ i → i < 1168 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1160) (count := 8) rfl

private theorem checked1152_1168 : ∀ i, 1152 ≤ i → i < 1168 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1152_1160 checked1160_1168

set_option maxHeartbeats 2000000 in
private theorem checked1168_1176 : ∀ i, 1168 ≤ i → i < 1176 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1168) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked1176_1184 : ∀ i, 1176 ≤ i → i < 1184 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1176) (count := 8) rfl

private theorem checked1168_1184 : ∀ i, 1168 ≤ i → i < 1184 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1168_1176 checked1176_1184

private theorem checked1152_1184 : ∀ i, 1152 ≤ i → i < 1184 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1152_1168 checked1168_1184

private theorem checked1128_1184 : ∀ i, 1128 ≤ i → i < 1184 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1128_1152 checked1152_1184

set_option maxHeartbeats 2000000 in
private theorem checked1184_1192 : ∀ i, 1184 ≤ i → i < 1192 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1184) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked1192_1200 : ∀ i, 1192 ≤ i → i < 1200 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1192) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked1200_1208 : ∀ i, 1200 ≤ i → i < 1208 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1200) (count := 8) rfl

private theorem checked1192_1208 : ∀ i, 1192 ≤ i → i < 1208 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1192_1200 checked1200_1208

private theorem checked1184_1208 : ∀ i, 1184 ≤ i → i < 1208 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1184_1192 checked1192_1208

set_option maxHeartbeats 2000000 in
private theorem checked1208_1216 : ∀ i, 1208 ≤ i → i < 1216 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1208) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked1216_1224 : ∀ i, 1216 ≤ i → i < 1224 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1216) (count := 8) rfl

private theorem checked1208_1224 : ∀ i, 1208 ≤ i → i < 1224 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1208_1216 checked1216_1224

set_option maxHeartbeats 2000000 in
private theorem checked1224_1232 : ∀ i, 1224 ≤ i → i < 1232 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1224) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked1232_1236 : ∀ i, 1232 ≤ i → i < 1236 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1232) (count := 4) rfl

private theorem checked1224_1236 : ∀ i, 1224 ≤ i → i < 1236 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1224_1232 checked1232_1236

private theorem checked1208_1236 : ∀ i, 1208 ≤ i → i < 1236 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1208_1224 checked1224_1236

private theorem checked1184_1236 : ∀ i, 1184 ≤ i → i < 1236 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1184_1208 checked1208_1236

private theorem checked1128_1236 : ∀ i, 1128 ≤ i → i < 1236 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1128_1184 checked1184_1236

theorem checked1024_1236 : ∀ i, 1024 ≤ i → i < 1236 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1024_1128 checked1128_1236

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Patterns101024
