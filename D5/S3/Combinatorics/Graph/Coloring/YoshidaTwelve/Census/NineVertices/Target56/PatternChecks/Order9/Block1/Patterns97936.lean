/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/PatternChecks/Order9/Block1/Patterns97936
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/Patterns.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/PatternChecks/Order9/Block1/Patterns97936.checked7936_8192
   digest: Check a block of order-9 chain patterns. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Data

/-! Check a block of order-9 chain patterns. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns97936

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked7936_7944 : ∀ i, 7936 ≤ i → i < 7944 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7936) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7944_7952 : ∀ i, 7944 ≤ i → i < 7952 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7944) (count := 8) rfl

private theorem checked7936_7952 : ∀ i, 7936 ≤ i → i < 7952 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7936_7944 checked7944_7952

set_option maxHeartbeats 2000000 in
private theorem checked7952_7960 : ∀ i, 7952 ≤ i → i < 7960 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7952) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7960_7968 : ∀ i, 7960 ≤ i → i < 7968 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7960) (count := 8) rfl

private theorem checked7952_7968 : ∀ i, 7952 ≤ i → i < 7968 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7952_7960 checked7960_7968

private theorem checked7936_7968 : ∀ i, 7936 ≤ i → i < 7968 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7936_7952 checked7952_7968

set_option maxHeartbeats 2000000 in
private theorem checked7968_7976 : ∀ i, 7968 ≤ i → i < 7976 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7968) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7976_7984 : ∀ i, 7976 ≤ i → i < 7984 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7976) (count := 8) rfl

private theorem checked7968_7984 : ∀ i, 7968 ≤ i → i < 7984 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7968_7976 checked7976_7984

set_option maxHeartbeats 2000000 in
private theorem checked7984_7992 : ∀ i, 7984 ≤ i → i < 7992 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7984) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7992_8000 : ∀ i, 7992 ≤ i → i < 8000 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7992) (count := 8) rfl

private theorem checked7984_8000 : ∀ i, 7984 ≤ i → i < 8000 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7984_7992 checked7992_8000

private theorem checked7968_8000 : ∀ i, 7968 ≤ i → i < 8000 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7968_7984 checked7984_8000

private theorem checked7936_8000 : ∀ i, 7936 ≤ i → i < 8000 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7936_7968 checked7968_8000

set_option maxHeartbeats 2000000 in
private theorem checked8000_8008 : ∀ i, 8000 ≤ i → i < 8008 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8000) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8008_8016 : ∀ i, 8008 ≤ i → i < 8016 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8008) (count := 8) rfl

private theorem checked8000_8016 : ∀ i, 8000 ≤ i → i < 8016 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8000_8008 checked8008_8016

set_option maxHeartbeats 2000000 in
private theorem checked8016_8024 : ∀ i, 8016 ≤ i → i < 8024 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8016) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8024_8032 : ∀ i, 8024 ≤ i → i < 8032 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8024) (count := 8) rfl

private theorem checked8016_8032 : ∀ i, 8016 ≤ i → i < 8032 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8016_8024 checked8024_8032

private theorem checked8000_8032 : ∀ i, 8000 ≤ i → i < 8032 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8000_8016 checked8016_8032

set_option maxHeartbeats 2000000 in
private theorem checked8032_8040 : ∀ i, 8032 ≤ i → i < 8040 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8032) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8040_8048 : ∀ i, 8040 ≤ i → i < 8048 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8040) (count := 8) rfl

private theorem checked8032_8048 : ∀ i, 8032 ≤ i → i < 8048 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8032_8040 checked8040_8048

set_option maxHeartbeats 2000000 in
private theorem checked8048_8056 : ∀ i, 8048 ≤ i → i < 8056 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8048) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8056_8064 : ∀ i, 8056 ≤ i → i < 8064 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8056) (count := 8) rfl

private theorem checked8048_8064 : ∀ i, 8048 ≤ i → i < 8064 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8048_8056 checked8056_8064

private theorem checked8032_8064 : ∀ i, 8032 ≤ i → i < 8064 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8032_8048 checked8048_8064

private theorem checked8000_8064 : ∀ i, 8000 ≤ i → i < 8064 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8000_8032 checked8032_8064

private theorem checked7936_8064 : ∀ i, 7936 ≤ i → i < 8064 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7936_8000 checked8000_8064

set_option maxHeartbeats 2000000 in
private theorem checked8064_8072 : ∀ i, 8064 ≤ i → i < 8072 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8064) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8072_8080 : ∀ i, 8072 ≤ i → i < 8080 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8072) (count := 8) rfl

private theorem checked8064_8080 : ∀ i, 8064 ≤ i → i < 8080 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8064_8072 checked8072_8080

set_option maxHeartbeats 2000000 in
private theorem checked8080_8088 : ∀ i, 8080 ≤ i → i < 8088 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8080) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8088_8096 : ∀ i, 8088 ≤ i → i < 8096 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8088) (count := 8) rfl

private theorem checked8080_8096 : ∀ i, 8080 ≤ i → i < 8096 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8080_8088 checked8088_8096

private theorem checked8064_8096 : ∀ i, 8064 ≤ i → i < 8096 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8064_8080 checked8080_8096

set_option maxHeartbeats 2000000 in
private theorem checked8096_8104 : ∀ i, 8096 ≤ i → i < 8104 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8096) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8104_8112 : ∀ i, 8104 ≤ i → i < 8112 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8104) (count := 8) rfl

private theorem checked8096_8112 : ∀ i, 8096 ≤ i → i < 8112 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8096_8104 checked8104_8112

set_option maxHeartbeats 2000000 in
private theorem checked8112_8120 : ∀ i, 8112 ≤ i → i < 8120 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8112) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8120_8128 : ∀ i, 8120 ≤ i → i < 8128 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8120) (count := 8) rfl

private theorem checked8112_8128 : ∀ i, 8112 ≤ i → i < 8128 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8112_8120 checked8120_8128

private theorem checked8096_8128 : ∀ i, 8096 ≤ i → i < 8128 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8096_8112 checked8112_8128

private theorem checked8064_8128 : ∀ i, 8064 ≤ i → i < 8128 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8064_8096 checked8096_8128

set_option maxHeartbeats 2000000 in
private theorem checked8128_8136 : ∀ i, 8128 ≤ i → i < 8136 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8128) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8136_8144 : ∀ i, 8136 ≤ i → i < 8144 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8136) (count := 8) rfl

private theorem checked8128_8144 : ∀ i, 8128 ≤ i → i < 8144 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8128_8136 checked8136_8144

set_option maxHeartbeats 2000000 in
private theorem checked8144_8152 : ∀ i, 8144 ≤ i → i < 8152 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8144) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8152_8160 : ∀ i, 8152 ≤ i → i < 8160 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8152) (count := 8) rfl

private theorem checked8144_8160 : ∀ i, 8144 ≤ i → i < 8160 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8144_8152 checked8152_8160

private theorem checked8128_8160 : ∀ i, 8128 ≤ i → i < 8160 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8128_8144 checked8144_8160

set_option maxHeartbeats 2000000 in
private theorem checked8160_8168 : ∀ i, 8160 ≤ i → i < 8168 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8160) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8168_8176 : ∀ i, 8168 ≤ i → i < 8176 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8168) (count := 8) rfl

private theorem checked8160_8176 : ∀ i, 8160 ≤ i → i < 8176 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8160_8168 checked8168_8176

set_option maxHeartbeats 2000000 in
private theorem checked8176_8184 : ∀ i, 8176 ≤ i → i < 8184 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8176) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8184_8192 : ∀ i, 8184 ≤ i → i < 8192 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 8184) (count := 8) rfl

private theorem checked8176_8192 : ∀ i, 8176 ≤ i → i < 8192 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8176_8184 checked8184_8192

private theorem checked8160_8192 : ∀ i, 8160 ≤ i → i < 8192 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8160_8176 checked8176_8192

private theorem checked8128_8192 : ∀ i, 8128 ≤ i → i < 8192 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8128_8160 checked8160_8192

private theorem checked8064_8192 : ∀ i, 8064 ≤ i → i < 8192 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked8064_8128 checked8128_8192

theorem checked7936_8192 : ∀ i, 7936 ≤ i → i < 8192 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7936_8064 checked8064_8192

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns97936
