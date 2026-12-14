/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/PatternChecks/Order9/Patterns97168
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/Patterns.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/PatternChecks/Order9/Patterns97168.checked7168_7310
   digest: Check a block of order-9 chain patterns. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Data

/-! Check a block of order-9 chain patterns. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Patterns97168

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked7168_7176 : ∀ i, 7168 ≤ i → i < 7176 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7168) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7176_7184 : ∀ i, 7176 ≤ i → i < 7184 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7176) (count := 8) rfl

private theorem checked7168_7184 : ∀ i, 7168 ≤ i → i < 7184 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7168_7176 checked7176_7184

set_option maxHeartbeats 2000000 in
private theorem checked7184_7192 : ∀ i, 7184 ≤ i → i < 7192 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7184) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7192_7200 : ∀ i, 7192 ≤ i → i < 7200 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7192) (count := 8) rfl

private theorem checked7184_7200 : ∀ i, 7184 ≤ i → i < 7200 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7184_7192 checked7192_7200

private theorem checked7168_7200 : ∀ i, 7168 ≤ i → i < 7200 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7168_7184 checked7184_7200

set_option maxHeartbeats 2000000 in
private theorem checked7200_7208 : ∀ i, 7200 ≤ i → i < 7208 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7200) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7208_7216 : ∀ i, 7208 ≤ i → i < 7216 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7208) (count := 8) rfl

private theorem checked7200_7216 : ∀ i, 7200 ≤ i → i < 7216 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7200_7208 checked7208_7216

set_option maxHeartbeats 2000000 in
private theorem checked7216_7224 : ∀ i, 7216 ≤ i → i < 7224 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7216) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7224_7232 : ∀ i, 7224 ≤ i → i < 7232 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7224) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7232_7240 : ∀ i, 7232 ≤ i → i < 7240 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7232) (count := 8) rfl

private theorem checked7224_7240 : ∀ i, 7224 ≤ i → i < 7240 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7224_7232 checked7232_7240

private theorem checked7216_7240 : ∀ i, 7216 ≤ i → i < 7240 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7216_7224 checked7224_7240

private theorem checked7200_7240 : ∀ i, 7200 ≤ i → i < 7240 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7200_7216 checked7216_7240

private theorem checked7168_7240 : ∀ i, 7168 ≤ i → i < 7240 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7168_7200 checked7200_7240

set_option maxHeartbeats 2000000 in
private theorem checked7240_7248 : ∀ i, 7240 ≤ i → i < 7248 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7240) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7248_7256 : ∀ i, 7248 ≤ i → i < 7256 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7248) (count := 8) rfl

private theorem checked7240_7256 : ∀ i, 7240 ≤ i → i < 7256 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7240_7248 checked7248_7256

set_option maxHeartbeats 2000000 in
private theorem checked7256_7264 : ∀ i, 7256 ≤ i → i < 7264 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7256) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7264_7272 : ∀ i, 7264 ≤ i → i < 7272 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7264) (count := 8) rfl

private theorem checked7256_7272 : ∀ i, 7256 ≤ i → i < 7272 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7256_7264 checked7264_7272

private theorem checked7240_7272 : ∀ i, 7240 ≤ i → i < 7272 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7240_7256 checked7256_7272

set_option maxHeartbeats 2000000 in
private theorem checked7272_7280 : ∀ i, 7272 ≤ i → i < 7280 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7272) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7280_7288 : ∀ i, 7280 ≤ i → i < 7288 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7280) (count := 8) rfl

private theorem checked7272_7288 : ∀ i, 7272 ≤ i → i < 7288 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7272_7280 checked7280_7288

set_option maxHeartbeats 2000000 in
private theorem checked7288_7296 : ∀ i, 7288 ≤ i → i < 7296 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7288) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7296_7304 : ∀ i, 7296 ≤ i → i < 7304 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7296) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7304_7310 : ∀ i, 7304 ≤ i → i < 7310 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7304) (count := 6) rfl

private theorem checked7296_7310 : ∀ i, 7296 ≤ i → i < 7310 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7296_7304 checked7304_7310

private theorem checked7288_7310 : ∀ i, 7288 ≤ i → i < 7310 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7288_7296 checked7296_7310

private theorem checked7272_7310 : ∀ i, 7272 ≤ i → i < 7310 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7272_7288 checked7288_7310

private theorem checked7240_7310 : ∀ i, 7240 ≤ i → i < 7310 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7240_7272 checked7272_7310

theorem checked7168_7310 : ∀ i, 7168 ≤ i → i < 7310 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7168_7240 checked7240_7310

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Patterns97168
