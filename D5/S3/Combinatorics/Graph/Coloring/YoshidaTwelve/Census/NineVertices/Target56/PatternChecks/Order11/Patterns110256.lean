/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/PatternChecks/Order11/Patterns110256
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/Patterns.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/PatternChecks/Order11/Patterns110256.checked256_500
   digest: Check a block of order-11 chain patterns. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Data

/-! Check a block of order-11 chain patterns. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns110256

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked256_264 : ∀ i, 256 ≤ i → i < 264 →
    checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 256) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked264_272 : ∀ i, 264 ≤ i → i < 272 →
    checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 264) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked272_280 : ∀ i, 272 ≤ i → i < 280 →
    checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 272) (count := 8) rfl

private theorem checked264_280 : ∀ i, 264 ≤ i → i < 280 →
    checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked264_272 checked272_280

private theorem checked256_280 : ∀ i, 256 ≤ i → i < 280 →
    checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked256_264 checked264_280

set_option maxHeartbeats 2000000 in
private theorem checked280_288 : ∀ i, 280 ≤ i → i < 288 →
    checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 280) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked288_296 : ∀ i, 288 ≤ i → i < 296 →
    checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 288) (count := 8) rfl

private theorem checked280_296 : ∀ i, 280 ≤ i → i < 296 →
    checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked280_288 checked288_296

set_option maxHeartbeats 2000000 in
private theorem checked296_304 : ∀ i, 296 ≤ i → i < 304 →
    checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 296) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked304_312 : ∀ i, 304 ≤ i → i < 312 →
    checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 304) (count := 8) rfl

private theorem checked296_312 : ∀ i, 296 ≤ i → i < 312 →
    checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked296_304 checked304_312

private theorem checked280_312 : ∀ i, 280 ≤ i → i < 312 →
    checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked280_296 checked296_312

private theorem checked256_312 : ∀ i, 256 ≤ i → i < 312 →
    checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked256_280 checked280_312

set_option maxHeartbeats 2000000 in
private theorem checked312_320 : ∀ i, 312 ≤ i → i < 320 →
    checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 312) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked320_328 : ∀ i, 320 ≤ i → i < 328 →
    checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 320) (count := 8) rfl

private theorem checked312_328 : ∀ i, 312 ≤ i → i < 328 →
    checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked312_320 checked320_328

set_option maxHeartbeats 2000000 in
private theorem checked328_336 : ∀ i, 328 ≤ i → i < 336 →
    checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 328) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked336_344 : ∀ i, 336 ≤ i → i < 344 →
    checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 336) (count := 8) rfl

private theorem checked328_344 : ∀ i, 328 ≤ i → i < 344 →
    checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked328_336 checked336_344

private theorem checked312_344 : ∀ i, 312 ≤ i → i < 344 →
    checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked312_328 checked328_344

set_option maxHeartbeats 2000000 in
private theorem checked344_352 : ∀ i, 344 ≤ i → i < 352 →
    checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 344) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked352_360 : ∀ i, 352 ≤ i → i < 360 →
    checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 352) (count := 8) rfl

private theorem checked344_360 : ∀ i, 344 ≤ i → i < 360 →
    checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked344_352 checked352_360

set_option maxHeartbeats 2000000 in
private theorem checked360_368 : ∀ i, 360 ≤ i → i < 368 →
    checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 360) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked368_376 : ∀ i, 368 ≤ i → i < 376 →
    checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 368) (count := 8) rfl

private theorem checked360_376 : ∀ i, 360 ≤ i → i < 376 →
    checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked360_368 checked368_376

private theorem checked344_376 : ∀ i, 344 ≤ i → i < 376 →
    checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked344_360 checked360_376

private theorem checked312_376 : ∀ i, 312 ≤ i → i < 376 →
    checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked312_344 checked344_376

private theorem checked256_376 : ∀ i, 256 ≤ i → i < 376 →
    checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked256_312 checked312_376

set_option maxHeartbeats 2000000 in
private theorem checked376_384 : ∀ i, 376 ≤ i → i < 384 →
    checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 376) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked384_392 : ∀ i, 384 ≤ i → i < 392 →
    checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 384) (count := 8) rfl

private theorem checked376_392 : ∀ i, 376 ≤ i → i < 392 →
    checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked376_384 checked384_392

set_option maxHeartbeats 2000000 in
private theorem checked392_400 : ∀ i, 392 ≤ i → i < 400 →
    checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 392) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked400_408 : ∀ i, 400 ≤ i → i < 408 →
    checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 400) (count := 8) rfl

private theorem checked392_408 : ∀ i, 392 ≤ i → i < 408 →
    checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked392_400 checked400_408

private theorem checked376_408 : ∀ i, 376 ≤ i → i < 408 →
    checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked376_392 checked392_408

set_option maxHeartbeats 2000000 in
private theorem checked408_416 : ∀ i, 408 ≤ i → i < 416 →
    checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 408) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked416_424 : ∀ i, 416 ≤ i → i < 424 →
    checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 416) (count := 8) rfl

private theorem checked408_424 : ∀ i, 408 ≤ i → i < 424 →
    checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked408_416 checked416_424

set_option maxHeartbeats 2000000 in
private theorem checked424_432 : ∀ i, 424 ≤ i → i < 432 →
    checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 424) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked432_440 : ∀ i, 432 ≤ i → i < 440 →
    checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 432) (count := 8) rfl

private theorem checked424_440 : ∀ i, 424 ≤ i → i < 440 →
    checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked424_432 checked432_440

private theorem checked408_440 : ∀ i, 408 ≤ i → i < 440 →
    checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked408_424 checked424_440

private theorem checked376_440 : ∀ i, 376 ≤ i → i < 440 →
    checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked376_408 checked408_440

set_option maxHeartbeats 2000000 in
private theorem checked440_448 : ∀ i, 440 ≤ i → i < 448 →
    checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 440) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked448_456 : ∀ i, 448 ≤ i → i < 456 →
    checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 448) (count := 8) rfl

private theorem checked440_456 : ∀ i, 440 ≤ i → i < 456 →
    checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked440_448 checked448_456

set_option maxHeartbeats 2000000 in
private theorem checked456_464 : ∀ i, 456 ≤ i → i < 464 →
    checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 456) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked464_472 : ∀ i, 464 ≤ i → i < 472 →
    checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 464) (count := 8) rfl

private theorem checked456_472 : ∀ i, 456 ≤ i → i < 472 →
    checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked456_464 checked464_472

private theorem checked440_472 : ∀ i, 440 ≤ i → i < 472 →
    checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked440_456 checked456_472

set_option maxHeartbeats 2000000 in
private theorem checked472_480 : ∀ i, 472 ≤ i → i < 480 →
    checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 472) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked480_488 : ∀ i, 480 ≤ i → i < 488 →
    checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 480) (count := 8) rfl

private theorem checked472_488 : ∀ i, 472 ≤ i → i < 488 →
    checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked472_480 checked480_488

set_option maxHeartbeats 2000000 in
private theorem checked488_496 : ∀ i, 488 ≤ i → i < 496 →
    checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 488) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked496_500 : ∀ i, 496 ≤ i → i < 500 →
    checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 496) (count := 4) rfl

private theorem checked488_500 : ∀ i, 488 ≤ i → i < 500 →
    checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked488_496 checked496_500

private theorem checked472_500 : ∀ i, 472 ≤ i → i < 500 →
    checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked472_488 checked488_500

private theorem checked440_500 : ∀ i, 440 ≤ i → i < 500 →
    checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked440_472 checked472_500

private theorem checked376_500 : ∀ i, 376 ≤ i → i < 500 →
    checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked376_440 checked440_500

theorem checked256_500 : ∀ i, 256 ≤ i → i < 500 →
    checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked256_376 checked376_500

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns110256
