/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SevenVertices/Target31/Patterns/Patterns90256
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SevenVertices/Target31/Upper.forces_ten; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SevenVertices/Target31/Patterns/Patterns90256.checked256_460
   digest: Check patterns90256 in the prefix replay for F??Ng. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SevenVertices.Target31.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SevenVertices.Target31.Patterns90256

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 800000 in
private theorem checked256_264 : ∀ i, 256 ≤ i → i < 264 → (fun i => checkPattern edges 9 (grouped.patterns9 i)) i = true :=
  checkBlock_sound (start := 256) (count := 8) rfl

set_option maxHeartbeats 800000 in
private theorem checked264_272 : ∀ i, 264 ≤ i → i < 272 → (fun i => checkPattern edges 9 (grouped.patterns9 i)) i = true :=
  checkBlock_sound (start := 264) (count := 8) rfl

set_option maxHeartbeats 800000 in
private theorem checked272_280 : ∀ i, 272 ≤ i → i < 280 → (fun i => checkPattern edges 9 (grouped.patterns9 i)) i = true :=
  checkBlock_sound (start := 272) (count := 8) rfl

private theorem checked264_280 : ∀ i, 264 ≤ i → i < 280 → (fun i => checkPattern edges 9 (grouped.patterns9 i)) i = true :=
  replay_split checked264_272 checked272_280

private theorem checked256_280 : ∀ i, 256 ≤ i → i < 280 → (fun i => checkPattern edges 9 (grouped.patterns9 i)) i = true :=
  replay_split checked256_264 checked264_280

set_option maxHeartbeats 800000 in
private theorem checked280_288 : ∀ i, 280 ≤ i → i < 288 → (fun i => checkPattern edges 9 (grouped.patterns9 i)) i = true :=
  checkBlock_sound (start := 280) (count := 8) rfl

set_option maxHeartbeats 800000 in
private theorem checked288_296 : ∀ i, 288 ≤ i → i < 296 → (fun i => checkPattern edges 9 (grouped.patterns9 i)) i = true :=
  checkBlock_sound (start := 288) (count := 8) rfl

set_option maxHeartbeats 800000 in
private theorem checked296_304 : ∀ i, 296 ≤ i → i < 304 → (fun i => checkPattern edges 9 (grouped.patterns9 i)) i = true :=
  checkBlock_sound (start := 296) (count := 8) rfl

private theorem checked288_304 : ∀ i, 288 ≤ i → i < 304 → (fun i => checkPattern edges 9 (grouped.patterns9 i)) i = true :=
  replay_split checked288_296 checked296_304

private theorem checked280_304 : ∀ i, 280 ≤ i → i < 304 → (fun i => checkPattern edges 9 (grouped.patterns9 i)) i = true :=
  replay_split checked280_288 checked288_304

private theorem checked256_304 : ∀ i, 256 ≤ i → i < 304 → (fun i => checkPattern edges 9 (grouped.patterns9 i)) i = true :=
  replay_split checked256_280 checked280_304

set_option maxHeartbeats 800000 in
private theorem checked304_312 : ∀ i, 304 ≤ i → i < 312 → (fun i => checkPattern edges 9 (grouped.patterns9 i)) i = true :=
  checkBlock_sound (start := 304) (count := 8) rfl

set_option maxHeartbeats 800000 in
private theorem checked312_320 : ∀ i, 312 ≤ i → i < 320 → (fun i => checkPattern edges 9 (grouped.patterns9 i)) i = true :=
  checkBlock_sound (start := 312) (count := 8) rfl

set_option maxHeartbeats 800000 in
private theorem checked320_328 : ∀ i, 320 ≤ i → i < 328 → (fun i => checkPattern edges 9 (grouped.patterns9 i)) i = true :=
  checkBlock_sound (start := 320) (count := 8) rfl

private theorem checked312_328 : ∀ i, 312 ≤ i → i < 328 → (fun i => checkPattern edges 9 (grouped.patterns9 i)) i = true :=
  replay_split checked312_320 checked320_328

private theorem checked304_328 : ∀ i, 304 ≤ i → i < 328 → (fun i => checkPattern edges 9 (grouped.patterns9 i)) i = true :=
  replay_split checked304_312 checked312_328

set_option maxHeartbeats 800000 in
private theorem checked328_336 : ∀ i, 328 ≤ i → i < 336 → (fun i => checkPattern edges 9 (grouped.patterns9 i)) i = true :=
  checkBlock_sound (start := 328) (count := 8) rfl

set_option maxHeartbeats 800000 in
private theorem checked336_344 : ∀ i, 336 ≤ i → i < 344 → (fun i => checkPattern edges 9 (grouped.patterns9 i)) i = true :=
  checkBlock_sound (start := 336) (count := 8) rfl

private theorem checked328_344 : ∀ i, 328 ≤ i → i < 344 → (fun i => checkPattern edges 9 (grouped.patterns9 i)) i = true :=
  replay_split checked328_336 checked336_344

set_option maxHeartbeats 800000 in
private theorem checked344_352 : ∀ i, 344 ≤ i → i < 352 → (fun i => checkPattern edges 9 (grouped.patterns9 i)) i = true :=
  checkBlock_sound (start := 344) (count := 8) rfl

set_option maxHeartbeats 800000 in
private theorem checked352_360 : ∀ i, 352 ≤ i → i < 360 → (fun i => checkPattern edges 9 (grouped.patterns9 i)) i = true :=
  checkBlock_sound (start := 352) (count := 8) rfl

private theorem checked344_360 : ∀ i, 344 ≤ i → i < 360 → (fun i => checkPattern edges 9 (grouped.patterns9 i)) i = true :=
  replay_split checked344_352 checked352_360

private theorem checked328_360 : ∀ i, 328 ≤ i → i < 360 → (fun i => checkPattern edges 9 (grouped.patterns9 i)) i = true :=
  replay_split checked328_344 checked344_360

private theorem checked304_360 : ∀ i, 304 ≤ i → i < 360 → (fun i => checkPattern edges 9 (grouped.patterns9 i)) i = true :=
  replay_split checked304_328 checked328_360

private theorem checked256_360 : ∀ i, 256 ≤ i → i < 360 → (fun i => checkPattern edges 9 (grouped.patterns9 i)) i = true :=
  replay_split checked256_304 checked304_360

set_option maxHeartbeats 800000 in
private theorem checked360_368 : ∀ i, 360 ≤ i → i < 368 → (fun i => checkPattern edges 9 (grouped.patterns9 i)) i = true :=
  checkBlock_sound (start := 360) (count := 8) rfl

set_option maxHeartbeats 800000 in
private theorem checked368_376 : ∀ i, 368 ≤ i → i < 376 → (fun i => checkPattern edges 9 (grouped.patterns9 i)) i = true :=
  checkBlock_sound (start := 368) (count := 8) rfl

set_option maxHeartbeats 800000 in
private theorem checked376_384 : ∀ i, 376 ≤ i → i < 384 → (fun i => checkPattern edges 9 (grouped.patterns9 i)) i = true :=
  checkBlock_sound (start := 376) (count := 8) rfl

private theorem checked368_384 : ∀ i, 368 ≤ i → i < 384 → (fun i => checkPattern edges 9 (grouped.patterns9 i)) i = true :=
  replay_split checked368_376 checked376_384

private theorem checked360_384 : ∀ i, 360 ≤ i → i < 384 → (fun i => checkPattern edges 9 (grouped.patterns9 i)) i = true :=
  replay_split checked360_368 checked368_384

set_option maxHeartbeats 800000 in
private theorem checked384_392 : ∀ i, 384 ≤ i → i < 392 → (fun i => checkPattern edges 9 (grouped.patterns9 i)) i = true :=
  checkBlock_sound (start := 384) (count := 8) rfl

set_option maxHeartbeats 800000 in
private theorem checked392_400 : ∀ i, 392 ≤ i → i < 400 → (fun i => checkPattern edges 9 (grouped.patterns9 i)) i = true :=
  checkBlock_sound (start := 392) (count := 8) rfl

set_option maxHeartbeats 800000 in
private theorem checked400_408 : ∀ i, 400 ≤ i → i < 408 → (fun i => checkPattern edges 9 (grouped.patterns9 i)) i = true :=
  checkBlock_sound (start := 400) (count := 8) rfl

private theorem checked392_408 : ∀ i, 392 ≤ i → i < 408 → (fun i => checkPattern edges 9 (grouped.patterns9 i)) i = true :=
  replay_split checked392_400 checked400_408

private theorem checked384_408 : ∀ i, 384 ≤ i → i < 408 → (fun i => checkPattern edges 9 (grouped.patterns9 i)) i = true :=
  replay_split checked384_392 checked392_408

private theorem checked360_408 : ∀ i, 360 ≤ i → i < 408 → (fun i => checkPattern edges 9 (grouped.patterns9 i)) i = true :=
  replay_split checked360_384 checked384_408

set_option maxHeartbeats 800000 in
private theorem checked408_416 : ∀ i, 408 ≤ i → i < 416 → (fun i => checkPattern edges 9 (grouped.patterns9 i)) i = true :=
  checkBlock_sound (start := 408) (count := 8) rfl

set_option maxHeartbeats 800000 in
private theorem checked416_424 : ∀ i, 416 ≤ i → i < 424 → (fun i => checkPattern edges 9 (grouped.patterns9 i)) i = true :=
  checkBlock_sound (start := 416) (count := 8) rfl

set_option maxHeartbeats 800000 in
private theorem checked424_432 : ∀ i, 424 ≤ i → i < 432 → (fun i => checkPattern edges 9 (grouped.patterns9 i)) i = true :=
  checkBlock_sound (start := 424) (count := 8) rfl

private theorem checked416_432 : ∀ i, 416 ≤ i → i < 432 → (fun i => checkPattern edges 9 (grouped.patterns9 i)) i = true :=
  replay_split checked416_424 checked424_432

private theorem checked408_432 : ∀ i, 408 ≤ i → i < 432 → (fun i => checkPattern edges 9 (grouped.patterns9 i)) i = true :=
  replay_split checked408_416 checked416_432

set_option maxHeartbeats 800000 in
private theorem checked432_440 : ∀ i, 432 ≤ i → i < 440 → (fun i => checkPattern edges 9 (grouped.patterns9 i)) i = true :=
  checkBlock_sound (start := 432) (count := 8) rfl

set_option maxHeartbeats 800000 in
private theorem checked440_448 : ∀ i, 440 ≤ i → i < 448 → (fun i => checkPattern edges 9 (grouped.patterns9 i)) i = true :=
  checkBlock_sound (start := 440) (count := 8) rfl

private theorem checked432_448 : ∀ i, 432 ≤ i → i < 448 → (fun i => checkPattern edges 9 (grouped.patterns9 i)) i = true :=
  replay_split checked432_440 checked440_448

set_option maxHeartbeats 800000 in
private theorem checked448_456 : ∀ i, 448 ≤ i → i < 456 → (fun i => checkPattern edges 9 (grouped.patterns9 i)) i = true :=
  checkBlock_sound (start := 448) (count := 8) rfl

set_option maxHeartbeats 800000 in
private theorem checked456_460 : ∀ i, 456 ≤ i → i < 460 → (fun i => checkPattern edges 9 (grouped.patterns9 i)) i = true :=
  checkBlock_sound (start := 456) (count := 4) rfl

private theorem checked448_460 : ∀ i, 448 ≤ i → i < 460 → (fun i => checkPattern edges 9 (grouped.patterns9 i)) i = true :=
  replay_split checked448_456 checked456_460

private theorem checked432_460 : ∀ i, 432 ≤ i → i < 460 → (fun i => checkPattern edges 9 (grouped.patterns9 i)) i = true :=
  replay_split checked432_448 checked448_460

private theorem checked408_460 : ∀ i, 408 ≤ i → i < 460 → (fun i => checkPattern edges 9 (grouped.patterns9 i)) i = true :=
  replay_split checked408_432 checked432_460

private theorem checked360_460 : ∀ i, 360 ≤ i → i < 460 → (fun i => checkPattern edges 9 (grouped.patterns9 i)) i = true :=
  replay_split checked360_408 checked408_460

theorem checked256_460 : ∀ i, 256 ≤ i → i < 460 → (fun i => checkPattern edges 9 (grouped.patterns9 i)) i = true :=
  replay_split checked256_360 checked360_460

set_option linter.style.longLine.maxLineLength 257

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SevenVertices.Target31.Patterns90256
