/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target52/Patterns100256
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target52/Upper.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target52/Upper.patterns_checked
   digest: Check a contiguous block of the certificate for H??E@GW. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target52.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target52.Patterns100256

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 1000000 in
private theorem checked256_264 : ∀ i, 256 ≤ i → i < 264 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  checkBlock_sound (start := 256) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked264_272 : ∀ i, 264 ≤ i → i < 272 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  checkBlock_sound (start := 264) (count := 8) rfl

private theorem checked256_272 : ∀ i, 256 ≤ i → i < 272 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  replay_split checked256_264 checked264_272

set_option maxHeartbeats 1000000 in
private theorem checked272_280 : ∀ i, 272 ≤ i → i < 280 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  checkBlock_sound (start := 272) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked280_288 : ∀ i, 280 ≤ i → i < 288 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  checkBlock_sound (start := 280) (count := 8) rfl

private theorem checked272_288 : ∀ i, 272 ≤ i → i < 288 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  replay_split checked272_280 checked280_288

private theorem checked256_288 : ∀ i, 256 ≤ i → i < 288 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  replay_split checked256_272 checked272_288

set_option maxHeartbeats 1000000 in
private theorem checked288_296 : ∀ i, 288 ≤ i → i < 296 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  checkBlock_sound (start := 288) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked296_304 : ∀ i, 296 ≤ i → i < 304 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  checkBlock_sound (start := 296) (count := 8) rfl

private theorem checked288_304 : ∀ i, 288 ≤ i → i < 304 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  replay_split checked288_296 checked296_304

set_option maxHeartbeats 1000000 in
private theorem checked304_312 : ∀ i, 304 ≤ i → i < 312 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  checkBlock_sound (start := 304) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked312_320 : ∀ i, 312 ≤ i → i < 320 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  checkBlock_sound (start := 312) (count := 8) rfl

private theorem checked304_320 : ∀ i, 304 ≤ i → i < 320 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  replay_split checked304_312 checked312_320

private theorem checked288_320 : ∀ i, 288 ≤ i → i < 320 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  replay_split checked288_304 checked304_320

private theorem checked256_320 : ∀ i, 256 ≤ i → i < 320 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  replay_split checked256_288 checked288_320

set_option maxHeartbeats 1000000 in
private theorem checked320_328 : ∀ i, 320 ≤ i → i < 328 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  checkBlock_sound (start := 320) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked328_336 : ∀ i, 328 ≤ i → i < 336 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  checkBlock_sound (start := 328) (count := 8) rfl

private theorem checked320_336 : ∀ i, 320 ≤ i → i < 336 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  replay_split checked320_328 checked328_336

set_option maxHeartbeats 1000000 in
private theorem checked336_344 : ∀ i, 336 ≤ i → i < 344 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  checkBlock_sound (start := 336) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked344_352 : ∀ i, 344 ≤ i → i < 352 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  checkBlock_sound (start := 344) (count := 8) rfl

private theorem checked336_352 : ∀ i, 336 ≤ i → i < 352 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  replay_split checked336_344 checked344_352

private theorem checked320_352 : ∀ i, 320 ≤ i → i < 352 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  replay_split checked320_336 checked336_352

set_option maxHeartbeats 1000000 in
private theorem checked352_360 : ∀ i, 352 ≤ i → i < 360 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  checkBlock_sound (start := 352) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked360_368 : ∀ i, 360 ≤ i → i < 368 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  checkBlock_sound (start := 360) (count := 8) rfl

private theorem checked352_368 : ∀ i, 352 ≤ i → i < 368 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  replay_split checked352_360 checked360_368

set_option maxHeartbeats 1000000 in
private theorem checked368_376 : ∀ i, 368 ≤ i → i < 376 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  checkBlock_sound (start := 368) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked376_384 : ∀ i, 376 ≤ i → i < 384 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  checkBlock_sound (start := 376) (count := 8) rfl

private theorem checked368_384 : ∀ i, 368 ≤ i → i < 384 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  replay_split checked368_376 checked376_384

private theorem checked352_384 : ∀ i, 352 ≤ i → i < 384 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  replay_split checked352_368 checked368_384

private theorem checked320_384 : ∀ i, 320 ≤ i → i < 384 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  replay_split checked320_352 checked352_384

private theorem checked256_384 : ∀ i, 256 ≤ i → i < 384 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  replay_split checked256_320 checked320_384

set_option maxHeartbeats 1000000 in
private theorem checked384_392 : ∀ i, 384 ≤ i → i < 392 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  checkBlock_sound (start := 384) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked392_400 : ∀ i, 392 ≤ i → i < 400 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  checkBlock_sound (start := 392) (count := 8) rfl

private theorem checked384_400 : ∀ i, 384 ≤ i → i < 400 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  replay_split checked384_392 checked392_400

set_option maxHeartbeats 1000000 in
private theorem checked400_408 : ∀ i, 400 ≤ i → i < 408 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  checkBlock_sound (start := 400) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked408_416 : ∀ i, 408 ≤ i → i < 416 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  checkBlock_sound (start := 408) (count := 8) rfl

private theorem checked400_416 : ∀ i, 400 ≤ i → i < 416 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  replay_split checked400_408 checked408_416

private theorem checked384_416 : ∀ i, 384 ≤ i → i < 416 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  replay_split checked384_400 checked400_416

set_option maxHeartbeats 1000000 in
private theorem checked416_424 : ∀ i, 416 ≤ i → i < 424 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  checkBlock_sound (start := 416) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked424_432 : ∀ i, 424 ≤ i → i < 432 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  checkBlock_sound (start := 424) (count := 8) rfl

private theorem checked416_432 : ∀ i, 416 ≤ i → i < 432 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  replay_split checked416_424 checked424_432

set_option maxHeartbeats 1000000 in
private theorem checked432_440 : ∀ i, 432 ≤ i → i < 440 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  checkBlock_sound (start := 432) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked440_448 : ∀ i, 440 ≤ i → i < 448 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  checkBlock_sound (start := 440) (count := 8) rfl

private theorem checked432_448 : ∀ i, 432 ≤ i → i < 448 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  replay_split checked432_440 checked440_448

private theorem checked416_448 : ∀ i, 416 ≤ i → i < 448 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  replay_split checked416_432 checked432_448

private theorem checked384_448 : ∀ i, 384 ≤ i → i < 448 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  replay_split checked384_416 checked416_448

set_option maxHeartbeats 1000000 in
private theorem checked448_456 : ∀ i, 448 ≤ i → i < 456 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  checkBlock_sound (start := 448) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked456_464 : ∀ i, 456 ≤ i → i < 464 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  checkBlock_sound (start := 456) (count := 8) rfl

private theorem checked448_464 : ∀ i, 448 ≤ i → i < 464 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  replay_split checked448_456 checked456_464

set_option maxHeartbeats 1000000 in
private theorem checked464_472 : ∀ i, 464 ≤ i → i < 472 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  checkBlock_sound (start := 464) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked472_480 : ∀ i, 472 ≤ i → i < 480 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  checkBlock_sound (start := 472) (count := 8) rfl

private theorem checked464_480 : ∀ i, 464 ≤ i → i < 480 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  replay_split checked464_472 checked472_480

private theorem checked448_480 : ∀ i, 448 ≤ i → i < 480 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  replay_split checked448_464 checked464_480

set_option maxHeartbeats 1000000 in
private theorem checked480_488 : ∀ i, 480 ≤ i → i < 488 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  checkBlock_sound (start := 480) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked488_496 : ∀ i, 488 ≤ i → i < 496 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  checkBlock_sound (start := 488) (count := 8) rfl

private theorem checked480_496 : ∀ i, 480 ≤ i → i < 496 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  replay_split checked480_488 checked488_496

set_option maxHeartbeats 1000000 in
private theorem checked496_504 : ∀ i, 496 ≤ i → i < 504 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  checkBlock_sound (start := 496) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked504_512 : ∀ i, 504 ≤ i → i < 512 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  checkBlock_sound (start := 504) (count := 8) rfl

private theorem checked496_512 : ∀ i, 496 ≤ i → i < 512 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  replay_split checked496_504 checked504_512

private theorem checked480_512 : ∀ i, 480 ≤ i → i < 512 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  replay_split checked480_496 checked496_512

private theorem checked448_512 : ∀ i, 448 ≤ i → i < 512 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  replay_split checked448_480 checked480_512

private theorem checked384_512 : ∀ i, 384 ≤ i → i < 512 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  replay_split checked384_448 checked448_512

theorem checked256_512 : ∀ i, 256 ≤ i → i < 512 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  replay_split checked256_384 checked384_512

set_option linter.style.longLine.maxLineLength 141

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target52.Patterns100256
