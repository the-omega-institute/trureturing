/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/PatternChecks/Order9/Block1/Patterns97168
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/Patterns.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/PatternChecks/Order9/Block1/Patterns97168.checked7168_7424
   digest: Check a block of order-9 chain patterns. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Data

/-! Check a block of order-9 chain patterns. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns97168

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

private theorem checked7216_7232 : ∀ i, 7216 ≤ i → i < 7232 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7216_7224 checked7224_7232

private theorem checked7200_7232 : ∀ i, 7200 ≤ i → i < 7232 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7200_7216 checked7216_7232

private theorem checked7168_7232 : ∀ i, 7168 ≤ i → i < 7232 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7168_7200 checked7200_7232

set_option maxHeartbeats 2000000 in
private theorem checked7232_7240 : ∀ i, 7232 ≤ i → i < 7240 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7232) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7240_7248 : ∀ i, 7240 ≤ i → i < 7248 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7240) (count := 8) rfl

private theorem checked7232_7248 : ∀ i, 7232 ≤ i → i < 7248 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7232_7240 checked7240_7248

set_option maxHeartbeats 2000000 in
private theorem checked7248_7256 : ∀ i, 7248 ≤ i → i < 7256 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7248) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7256_7264 : ∀ i, 7256 ≤ i → i < 7264 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7256) (count := 8) rfl

private theorem checked7248_7264 : ∀ i, 7248 ≤ i → i < 7264 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7248_7256 checked7256_7264

private theorem checked7232_7264 : ∀ i, 7232 ≤ i → i < 7264 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7232_7248 checked7248_7264

set_option maxHeartbeats 2000000 in
private theorem checked7264_7272 : ∀ i, 7264 ≤ i → i < 7272 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7264) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7272_7280 : ∀ i, 7272 ≤ i → i < 7280 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7272) (count := 8) rfl

private theorem checked7264_7280 : ∀ i, 7264 ≤ i → i < 7280 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7264_7272 checked7272_7280

set_option maxHeartbeats 2000000 in
private theorem checked7280_7288 : ∀ i, 7280 ≤ i → i < 7288 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7280) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7288_7296 : ∀ i, 7288 ≤ i → i < 7296 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7288) (count := 8) rfl

private theorem checked7280_7296 : ∀ i, 7280 ≤ i → i < 7296 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7280_7288 checked7288_7296

private theorem checked7264_7296 : ∀ i, 7264 ≤ i → i < 7296 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7264_7280 checked7280_7296

private theorem checked7232_7296 : ∀ i, 7232 ≤ i → i < 7296 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7232_7264 checked7264_7296

private theorem checked7168_7296 : ∀ i, 7168 ≤ i → i < 7296 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7168_7232 checked7232_7296

set_option maxHeartbeats 2000000 in
private theorem checked7296_7304 : ∀ i, 7296 ≤ i → i < 7304 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7296) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7304_7312 : ∀ i, 7304 ≤ i → i < 7312 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7304) (count := 8) rfl

private theorem checked7296_7312 : ∀ i, 7296 ≤ i → i < 7312 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7296_7304 checked7304_7312

set_option maxHeartbeats 2000000 in
private theorem checked7312_7320 : ∀ i, 7312 ≤ i → i < 7320 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7312) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7320_7328 : ∀ i, 7320 ≤ i → i < 7328 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7320) (count := 8) rfl

private theorem checked7312_7328 : ∀ i, 7312 ≤ i → i < 7328 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7312_7320 checked7320_7328

private theorem checked7296_7328 : ∀ i, 7296 ≤ i → i < 7328 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7296_7312 checked7312_7328

set_option maxHeartbeats 2000000 in
private theorem checked7328_7336 : ∀ i, 7328 ≤ i → i < 7336 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7328) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7336_7344 : ∀ i, 7336 ≤ i → i < 7344 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7336) (count := 8) rfl

private theorem checked7328_7344 : ∀ i, 7328 ≤ i → i < 7344 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7328_7336 checked7336_7344

set_option maxHeartbeats 2000000 in
private theorem checked7344_7352 : ∀ i, 7344 ≤ i → i < 7352 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7344) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7352_7360 : ∀ i, 7352 ≤ i → i < 7360 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7352) (count := 8) rfl

private theorem checked7344_7360 : ∀ i, 7344 ≤ i → i < 7360 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7344_7352 checked7352_7360

private theorem checked7328_7360 : ∀ i, 7328 ≤ i → i < 7360 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7328_7344 checked7344_7360

private theorem checked7296_7360 : ∀ i, 7296 ≤ i → i < 7360 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7296_7328 checked7328_7360

set_option maxHeartbeats 2000000 in
private theorem checked7360_7368 : ∀ i, 7360 ≤ i → i < 7368 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7360) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7368_7376 : ∀ i, 7368 ≤ i → i < 7376 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7368) (count := 8) rfl

private theorem checked7360_7376 : ∀ i, 7360 ≤ i → i < 7376 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7360_7368 checked7368_7376

set_option maxHeartbeats 2000000 in
private theorem checked7376_7384 : ∀ i, 7376 ≤ i → i < 7384 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7376) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7384_7392 : ∀ i, 7384 ≤ i → i < 7392 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7384) (count := 8) rfl

private theorem checked7376_7392 : ∀ i, 7376 ≤ i → i < 7392 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7376_7384 checked7384_7392

private theorem checked7360_7392 : ∀ i, 7360 ≤ i → i < 7392 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7360_7376 checked7376_7392

set_option maxHeartbeats 2000000 in
private theorem checked7392_7400 : ∀ i, 7392 ≤ i → i < 7400 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7392) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7400_7408 : ∀ i, 7400 ≤ i → i < 7408 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7400) (count := 8) rfl

private theorem checked7392_7408 : ∀ i, 7392 ≤ i → i < 7408 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7392_7400 checked7400_7408

set_option maxHeartbeats 2000000 in
private theorem checked7408_7416 : ∀ i, 7408 ≤ i → i < 7416 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7408) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7416_7424 : ∀ i, 7416 ≤ i → i < 7424 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 7416) (count := 8) rfl

private theorem checked7408_7424 : ∀ i, 7408 ≤ i → i < 7424 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7408_7416 checked7416_7424

private theorem checked7392_7424 : ∀ i, 7392 ≤ i → i < 7424 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7392_7408 checked7408_7424

private theorem checked7360_7424 : ∀ i, 7360 ≤ i → i < 7424 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7360_7392 checked7392_7424

private theorem checked7296_7424 : ∀ i, 7296 ≤ i → i < 7424 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7296_7360 checked7360_7424

theorem checked7168_7424 : ∀ i, 7168 ≤ i → i < 7424 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked7168_7296 checked7296_7424

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns97168
