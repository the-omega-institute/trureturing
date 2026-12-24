/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/PatternChecks/Order9/Block2/Patterns99216
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/Patterns.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/PatternChecks/Order9/Block2/Patterns99216.checked9216_9472
   digest: Check a block of order-9 chain patterns. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Data

/-! Check a block of order-9 chain patterns. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns99216

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked9216_9224 : ∀ i, 9216 ≤ i → i < 9224 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9216) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9224_9232 : ∀ i, 9224 ≤ i → i < 9232 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9224) (count := 8) rfl

private theorem checked9216_9232 : ∀ i, 9216 ≤ i → i < 9232 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9216_9224 checked9224_9232

set_option maxHeartbeats 2000000 in
private theorem checked9232_9240 : ∀ i, 9232 ≤ i → i < 9240 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9232) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9240_9248 : ∀ i, 9240 ≤ i → i < 9248 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9240) (count := 8) rfl

private theorem checked9232_9248 : ∀ i, 9232 ≤ i → i < 9248 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9232_9240 checked9240_9248

private theorem checked9216_9248 : ∀ i, 9216 ≤ i → i < 9248 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9216_9232 checked9232_9248

set_option maxHeartbeats 2000000 in
private theorem checked9248_9256 : ∀ i, 9248 ≤ i → i < 9256 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9248) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9256_9264 : ∀ i, 9256 ≤ i → i < 9264 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9256) (count := 8) rfl

private theorem checked9248_9264 : ∀ i, 9248 ≤ i → i < 9264 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9248_9256 checked9256_9264

set_option maxHeartbeats 2000000 in
private theorem checked9264_9272 : ∀ i, 9264 ≤ i → i < 9272 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9264) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9272_9280 : ∀ i, 9272 ≤ i → i < 9280 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9272) (count := 8) rfl

private theorem checked9264_9280 : ∀ i, 9264 ≤ i → i < 9280 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9264_9272 checked9272_9280

private theorem checked9248_9280 : ∀ i, 9248 ≤ i → i < 9280 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9248_9264 checked9264_9280

private theorem checked9216_9280 : ∀ i, 9216 ≤ i → i < 9280 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9216_9248 checked9248_9280

set_option maxHeartbeats 2000000 in
private theorem checked9280_9288 : ∀ i, 9280 ≤ i → i < 9288 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9280) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9288_9296 : ∀ i, 9288 ≤ i → i < 9296 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9288) (count := 8) rfl

private theorem checked9280_9296 : ∀ i, 9280 ≤ i → i < 9296 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9280_9288 checked9288_9296

set_option maxHeartbeats 2000000 in
private theorem checked9296_9304 : ∀ i, 9296 ≤ i → i < 9304 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9296) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9304_9312 : ∀ i, 9304 ≤ i → i < 9312 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9304) (count := 8) rfl

private theorem checked9296_9312 : ∀ i, 9296 ≤ i → i < 9312 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9296_9304 checked9304_9312

private theorem checked9280_9312 : ∀ i, 9280 ≤ i → i < 9312 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9280_9296 checked9296_9312

set_option maxHeartbeats 2000000 in
private theorem checked9312_9320 : ∀ i, 9312 ≤ i → i < 9320 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9312) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9320_9328 : ∀ i, 9320 ≤ i → i < 9328 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9320) (count := 8) rfl

private theorem checked9312_9328 : ∀ i, 9312 ≤ i → i < 9328 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9312_9320 checked9320_9328

set_option maxHeartbeats 2000000 in
private theorem checked9328_9336 : ∀ i, 9328 ≤ i → i < 9336 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9328) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9336_9344 : ∀ i, 9336 ≤ i → i < 9344 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9336) (count := 8) rfl

private theorem checked9328_9344 : ∀ i, 9328 ≤ i → i < 9344 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9328_9336 checked9336_9344

private theorem checked9312_9344 : ∀ i, 9312 ≤ i → i < 9344 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9312_9328 checked9328_9344

private theorem checked9280_9344 : ∀ i, 9280 ≤ i → i < 9344 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9280_9312 checked9312_9344

private theorem checked9216_9344 : ∀ i, 9216 ≤ i → i < 9344 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9216_9280 checked9280_9344

set_option maxHeartbeats 2000000 in
private theorem checked9344_9352 : ∀ i, 9344 ≤ i → i < 9352 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9344) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9352_9360 : ∀ i, 9352 ≤ i → i < 9360 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9352) (count := 8) rfl

private theorem checked9344_9360 : ∀ i, 9344 ≤ i → i < 9360 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9344_9352 checked9352_9360

set_option maxHeartbeats 2000000 in
private theorem checked9360_9368 : ∀ i, 9360 ≤ i → i < 9368 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9360) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9368_9376 : ∀ i, 9368 ≤ i → i < 9376 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9368) (count := 8) rfl

private theorem checked9360_9376 : ∀ i, 9360 ≤ i → i < 9376 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9360_9368 checked9368_9376

private theorem checked9344_9376 : ∀ i, 9344 ≤ i → i < 9376 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9344_9360 checked9360_9376

set_option maxHeartbeats 2000000 in
private theorem checked9376_9384 : ∀ i, 9376 ≤ i → i < 9384 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9376) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9384_9392 : ∀ i, 9384 ≤ i → i < 9392 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9384) (count := 8) rfl

private theorem checked9376_9392 : ∀ i, 9376 ≤ i → i < 9392 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9376_9384 checked9384_9392

set_option maxHeartbeats 2000000 in
private theorem checked9392_9400 : ∀ i, 9392 ≤ i → i < 9400 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9392) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9400_9408 : ∀ i, 9400 ≤ i → i < 9408 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9400) (count := 8) rfl

private theorem checked9392_9408 : ∀ i, 9392 ≤ i → i < 9408 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9392_9400 checked9400_9408

private theorem checked9376_9408 : ∀ i, 9376 ≤ i → i < 9408 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9376_9392 checked9392_9408

private theorem checked9344_9408 : ∀ i, 9344 ≤ i → i < 9408 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9344_9376 checked9376_9408

set_option maxHeartbeats 2000000 in
private theorem checked9408_9416 : ∀ i, 9408 ≤ i → i < 9416 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9408) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9416_9424 : ∀ i, 9416 ≤ i → i < 9424 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9416) (count := 8) rfl

private theorem checked9408_9424 : ∀ i, 9408 ≤ i → i < 9424 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9408_9416 checked9416_9424

set_option maxHeartbeats 2000000 in
private theorem checked9424_9432 : ∀ i, 9424 ≤ i → i < 9432 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9424) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9432_9440 : ∀ i, 9432 ≤ i → i < 9440 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9432) (count := 8) rfl

private theorem checked9424_9440 : ∀ i, 9424 ≤ i → i < 9440 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9424_9432 checked9432_9440

private theorem checked9408_9440 : ∀ i, 9408 ≤ i → i < 9440 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9408_9424 checked9424_9440

set_option maxHeartbeats 2000000 in
private theorem checked9440_9448 : ∀ i, 9440 ≤ i → i < 9448 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9440) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9448_9456 : ∀ i, 9448 ≤ i → i < 9456 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9448) (count := 8) rfl

private theorem checked9440_9456 : ∀ i, 9440 ≤ i → i < 9456 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9440_9448 checked9448_9456

set_option maxHeartbeats 2000000 in
private theorem checked9456_9464 : ∀ i, 9456 ≤ i → i < 9464 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9456) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked9464_9472 : ∀ i, 9464 ≤ i → i < 9472 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 9464) (count := 8) rfl

private theorem checked9456_9472 : ∀ i, 9456 ≤ i → i < 9472 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9456_9464 checked9464_9472

private theorem checked9440_9472 : ∀ i, 9440 ≤ i → i < 9472 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9440_9456 checked9456_9472

private theorem checked9408_9472 : ∀ i, 9408 ≤ i → i < 9472 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9408_9440 checked9440_9472

private theorem checked9344_9472 : ∀ i, 9344 ≤ i → i < 9472 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9344_9408 checked9408_9472

theorem checked9216_9472 : ∀ i, 9216 ≤ i → i < 9472 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked9216_9344 checked9344_9472

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns99216
