/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Patterns0384
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/FiniteCoverage.ordinaryRows; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Patterns0384.patterns0384_checked
   digest: Replay a block of projected chain checks at the order-nine threshold. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.WitnessData

/-! Replay a block of projected chain checks at the order-nine threshold. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaNine

open YoshidaCycleProbe
set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option exponentiation.threshold 16384

private theorem patterns384_392 : ∀ i, 384 ≤ i → i < 392 → checkPattern8 i = true :=
  checkBlock_sound (start := 384) (count := 8) rfl

private theorem patterns392_400 : ∀ i, 392 ≤ i → i < 400 → checkPattern8 i = true :=
  checkBlock_sound (start := 392) (count := 8) rfl

private theorem patterns400_408 : ∀ i, 400 ≤ i → i < 408 → checkPattern8 i = true :=
  checkBlock_sound (start := 400) (count := 8) rfl

private theorem patterns408_416 : ∀ i, 408 ≤ i → i < 416 → checkPattern8 i = true :=
  checkBlock_sound (start := 408) (count := 8) rfl

private theorem patterns416_424 : ∀ i, 416 ≤ i → i < 424 → checkPattern8 i = true :=
  checkBlock_sound (start := 416) (count := 8) rfl

private theorem patterns424_432 : ∀ i, 424 ≤ i → i < 432 → checkPattern8 i = true :=
  checkBlock_sound (start := 424) (count := 8) rfl

private theorem patterns432_440 : ∀ i, 432 ≤ i → i < 440 → checkPattern8 i = true :=
  checkBlock_sound (start := 432) (count := 8) rfl

private theorem patterns440_448 : ∀ i, 440 ≤ i → i < 448 → checkPattern8 i = true :=
  checkBlock_sound (start := 440) (count := 8) rfl

private theorem patterns448_456 : ∀ i, 448 ≤ i → i < 456 → checkPattern8 i = true :=
  checkBlock_sound (start := 448) (count := 8) rfl

private theorem patterns456_464 : ∀ i, 456 ≤ i → i < 464 → checkPattern8 i = true :=
  checkBlock_sound (start := 456) (count := 8) rfl

private theorem patterns464_472 : ∀ i, 464 ≤ i → i < 472 → checkPattern8 i = true :=
  checkBlock_sound (start := 464) (count := 8) rfl

private theorem patterns472_480 : ∀ i, 472 ≤ i → i < 480 → checkPattern8 i = true :=
  checkBlock_sound (start := 472) (count := 8) rfl

private theorem patterns480_488 : ∀ i, 480 ≤ i → i < 488 → checkPattern8 i = true :=
  checkBlock_sound (start := 480) (count := 8) rfl

private theorem patterns488_496 : ∀ i, 488 ≤ i → i < 496 → checkPattern8 i = true :=
  checkBlock_sound (start := 488) (count := 8) rfl

private theorem patterns496_504 : ∀ i, 496 ≤ i → i < 504 → checkPattern8 i = true :=
  checkBlock_sound (start := 496) (count := 8) rfl

private theorem patterns504_512 : ∀ i, 504 ≤ i → i < 512 → checkPattern8 i = true :=
  checkBlock_sound (start := 504) (count := 8) rfl

private theorem patterns384_400 : ∀ i, 384 ≤ i → i < 400 → checkPattern8 i = true :=
  replay_split patterns384_392 patterns392_400

private theorem patterns400_416 : ∀ i, 400 ≤ i → i < 416 → checkPattern8 i = true :=
  replay_split patterns400_408 patterns408_416

private theorem patterns416_432 : ∀ i, 416 ≤ i → i < 432 → checkPattern8 i = true :=
  replay_split patterns416_424 patterns424_432

private theorem patterns432_448 : ∀ i, 432 ≤ i → i < 448 → checkPattern8 i = true :=
  replay_split patterns432_440 patterns440_448

private theorem patterns448_464 : ∀ i, 448 ≤ i → i < 464 → checkPattern8 i = true :=
  replay_split patterns448_456 patterns456_464

private theorem patterns464_480 : ∀ i, 464 ≤ i → i < 480 → checkPattern8 i = true :=
  replay_split patterns464_472 patterns472_480

private theorem patterns480_496 : ∀ i, 480 ≤ i → i < 496 → checkPattern8 i = true :=
  replay_split patterns480_488 patterns488_496

private theorem patterns496_512 : ∀ i, 496 ≤ i → i < 512 → checkPattern8 i = true :=
  replay_split patterns496_504 patterns504_512

private theorem patterns384_416 : ∀ i, 384 ≤ i → i < 416 → checkPattern8 i = true :=
  replay_split patterns384_400 patterns400_416

private theorem patterns416_448 : ∀ i, 416 ≤ i → i < 448 → checkPattern8 i = true :=
  replay_split patterns416_432 patterns432_448

private theorem patterns448_480 : ∀ i, 448 ≤ i → i < 480 → checkPattern8 i = true :=
  replay_split patterns448_464 patterns464_480

private theorem patterns480_512 : ∀ i, 480 ≤ i → i < 512 → checkPattern8 i = true :=
  replay_split patterns480_496 patterns496_512

private theorem patterns384_448 : ∀ i, 384 ≤ i → i < 448 → checkPattern8 i = true :=
  replay_split patterns384_416 patterns416_448

private theorem patterns448_512 : ∀ i, 448 ≤ i → i < 512 → checkPattern8 i = true :=
  replay_split patterns448_480 patterns480_512

private theorem patterns384_512 : ∀ i, 384 ≤ i → i < 512 → checkPattern8 i = true :=
  replay_split patterns384_448 patterns448_512

theorem patterns0384_checked (i : Nat) (hl : 384 ≤ i) (hu : i < 512) :
    checkPattern8 i = true :=
  patterns384_512 i hl hu

-- The utility header contains fully qualified declaration addresses.
set_option linter.style.longLine.maxLineLength 206

end D5.S3.Combinatorics.Graph.Coloring.YoshidaNine
