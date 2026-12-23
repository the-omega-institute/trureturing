/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/PatternChecks/Order10/Patterns101024
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/Patterns.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/PatternChecks/Order10/Patterns101024.checked1024_1178
   digest: Check a block of order-10 chain patterns. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Data

/-! Check a block of order-10 chain patterns. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Patterns101024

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

private theorem checked1024_1040 : ∀ i, 1024 ≤ i → i < 1040 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1024_1032 checked1032_1040

set_option maxHeartbeats 2000000 in
private theorem checked1040_1048 : ∀ i, 1040 ≤ i → i < 1048 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1040) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked1048_1056 : ∀ i, 1048 ≤ i → i < 1056 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1048) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked1056_1064 : ∀ i, 1056 ≤ i → i < 1064 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1056) (count := 8) rfl

private theorem checked1048_1064 : ∀ i, 1048 ≤ i → i < 1064 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1048_1056 checked1056_1064

private theorem checked1040_1064 : ∀ i, 1040 ≤ i → i < 1064 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1040_1048 checked1048_1064

private theorem checked1024_1064 : ∀ i, 1024 ≤ i → i < 1064 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1024_1040 checked1040_1064

set_option maxHeartbeats 2000000 in
private theorem checked1064_1072 : ∀ i, 1064 ≤ i → i < 1072 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1064) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked1072_1080 : ∀ i, 1072 ≤ i → i < 1080 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1072) (count := 8) rfl

private theorem checked1064_1080 : ∀ i, 1064 ≤ i → i < 1080 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1064_1072 checked1072_1080

set_option maxHeartbeats 2000000 in
private theorem checked1080_1088 : ∀ i, 1080 ≤ i → i < 1088 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1080) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked1088_1096 : ∀ i, 1088 ≤ i → i < 1096 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1088) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked1096_1104 : ∀ i, 1096 ≤ i → i < 1104 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1096) (count := 8) rfl

private theorem checked1088_1104 : ∀ i, 1088 ≤ i → i < 1104 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1088_1096 checked1096_1104

private theorem checked1080_1104 : ∀ i, 1080 ≤ i → i < 1104 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1080_1088 checked1088_1104

private theorem checked1064_1104 : ∀ i, 1064 ≤ i → i < 1104 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1064_1080 checked1080_1104

private theorem checked1024_1104 : ∀ i, 1024 ≤ i → i < 1104 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1024_1064 checked1064_1104

set_option maxHeartbeats 2000000 in
private theorem checked1104_1112 : ∀ i, 1104 ≤ i → i < 1112 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1104) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked1112_1120 : ∀ i, 1112 ≤ i → i < 1120 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1112) (count := 8) rfl

private theorem checked1104_1120 : ∀ i, 1104 ≤ i → i < 1120 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1104_1112 checked1112_1120

set_option maxHeartbeats 2000000 in
private theorem checked1120_1128 : ∀ i, 1120 ≤ i → i < 1128 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1120) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked1128_1136 : ∀ i, 1128 ≤ i → i < 1136 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1128) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked1136_1144 : ∀ i, 1136 ≤ i → i < 1144 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1136) (count := 8) rfl

private theorem checked1128_1144 : ∀ i, 1128 ≤ i → i < 1144 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1128_1136 checked1136_1144

private theorem checked1120_1144 : ∀ i, 1120 ≤ i → i < 1144 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1120_1128 checked1128_1144

private theorem checked1104_1144 : ∀ i, 1104 ≤ i → i < 1144 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1104_1120 checked1120_1144

set_option maxHeartbeats 2000000 in
private theorem checked1144_1152 : ∀ i, 1144 ≤ i → i < 1152 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1144) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked1152_1160 : ∀ i, 1152 ≤ i → i < 1160 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1152) (count := 8) rfl

private theorem checked1144_1160 : ∀ i, 1144 ≤ i → i < 1160 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1144_1152 checked1152_1160

set_option maxHeartbeats 2000000 in
private theorem checked1160_1168 : ∀ i, 1160 ≤ i → i < 1168 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1160) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked1168_1176 : ∀ i, 1168 ≤ i → i < 1176 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1168) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked1176_1178 : ∀ i, 1176 ≤ i → i < 1178 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 1176) (count := 2) rfl

private theorem checked1168_1178 : ∀ i, 1168 ≤ i → i < 1178 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1168_1176 checked1176_1178

private theorem checked1160_1178 : ∀ i, 1160 ≤ i → i < 1178 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1160_1168 checked1168_1178

private theorem checked1144_1178 : ∀ i, 1144 ≤ i → i < 1178 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1144_1160 checked1160_1178

private theorem checked1104_1178 : ∀ i, 1104 ≤ i → i < 1178 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1104_1144 checked1144_1178

theorem checked1024_1178 : ∀ i, 1024 ≤ i → i < 1178 →
    checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked1024_1104 checked1104_1178

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Patterns101024
