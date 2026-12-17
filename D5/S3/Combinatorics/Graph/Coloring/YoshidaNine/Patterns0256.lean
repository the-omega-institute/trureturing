/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Patterns0256
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/FiniteCoverage.ordinaryRows; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Patterns0256.patterns0256_checked
   digest: Replay a block of projected chain checks at the order-nine threshold. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.WitnessData

/-! Replay a block of projected chain checks at the order-nine threshold. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaNine

open YoshidaCycleProbe
set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option exponentiation.threshold 16384

private theorem patterns256_264 : ∀ i, 256 ≤ i → i < 264 → checkPattern8 i = true :=
  checkBlock_sound (start := 256) (count := 8) rfl

private theorem patterns264_272 : ∀ i, 264 ≤ i → i < 272 → checkPattern8 i = true :=
  checkBlock_sound (start := 264) (count := 8) rfl

private theorem patterns272_280 : ∀ i, 272 ≤ i → i < 280 → checkPattern8 i = true :=
  checkBlock_sound (start := 272) (count := 8) rfl

private theorem patterns280_288 : ∀ i, 280 ≤ i → i < 288 → checkPattern8 i = true :=
  checkBlock_sound (start := 280) (count := 8) rfl

private theorem patterns288_296 : ∀ i, 288 ≤ i → i < 296 → checkPattern8 i = true :=
  checkBlock_sound (start := 288) (count := 8) rfl

private theorem patterns296_304 : ∀ i, 296 ≤ i → i < 304 → checkPattern8 i = true :=
  checkBlock_sound (start := 296) (count := 8) rfl

private theorem patterns304_312 : ∀ i, 304 ≤ i → i < 312 → checkPattern8 i = true :=
  checkBlock_sound (start := 304) (count := 8) rfl

private theorem patterns312_320 : ∀ i, 312 ≤ i → i < 320 → checkPattern8 i = true :=
  checkBlock_sound (start := 312) (count := 8) rfl

private theorem patterns320_328 : ∀ i, 320 ≤ i → i < 328 → checkPattern8 i = true :=
  checkBlock_sound (start := 320) (count := 8) rfl

private theorem patterns328_336 : ∀ i, 328 ≤ i → i < 336 → checkPattern8 i = true :=
  checkBlock_sound (start := 328) (count := 8) rfl

private theorem patterns336_344 : ∀ i, 336 ≤ i → i < 344 → checkPattern8 i = true :=
  checkBlock_sound (start := 336) (count := 8) rfl

private theorem patterns344_352 : ∀ i, 344 ≤ i → i < 352 → checkPattern8 i = true :=
  checkBlock_sound (start := 344) (count := 8) rfl

private theorem patterns352_360 : ∀ i, 352 ≤ i → i < 360 → checkPattern8 i = true :=
  checkBlock_sound (start := 352) (count := 8) rfl

private theorem patterns360_368 : ∀ i, 360 ≤ i → i < 368 → checkPattern8 i = true :=
  checkBlock_sound (start := 360) (count := 8) rfl

private theorem patterns368_376 : ∀ i, 368 ≤ i → i < 376 → checkPattern8 i = true :=
  checkBlock_sound (start := 368) (count := 8) rfl

private theorem patterns376_384 : ∀ i, 376 ≤ i → i < 384 → checkPattern8 i = true :=
  checkBlock_sound (start := 376) (count := 8) rfl

private theorem patterns256_272 : ∀ i, 256 ≤ i → i < 272 → checkPattern8 i = true :=
  replay_split patterns256_264 patterns264_272

private theorem patterns272_288 : ∀ i, 272 ≤ i → i < 288 → checkPattern8 i = true :=
  replay_split patterns272_280 patterns280_288

private theorem patterns288_304 : ∀ i, 288 ≤ i → i < 304 → checkPattern8 i = true :=
  replay_split patterns288_296 patterns296_304

private theorem patterns304_320 : ∀ i, 304 ≤ i → i < 320 → checkPattern8 i = true :=
  replay_split patterns304_312 patterns312_320

private theorem patterns320_336 : ∀ i, 320 ≤ i → i < 336 → checkPattern8 i = true :=
  replay_split patterns320_328 patterns328_336

private theorem patterns336_352 : ∀ i, 336 ≤ i → i < 352 → checkPattern8 i = true :=
  replay_split patterns336_344 patterns344_352

private theorem patterns352_368 : ∀ i, 352 ≤ i → i < 368 → checkPattern8 i = true :=
  replay_split patterns352_360 patterns360_368

private theorem patterns368_384 : ∀ i, 368 ≤ i → i < 384 → checkPattern8 i = true :=
  replay_split patterns368_376 patterns376_384

private theorem patterns256_288 : ∀ i, 256 ≤ i → i < 288 → checkPattern8 i = true :=
  replay_split patterns256_272 patterns272_288

private theorem patterns288_320 : ∀ i, 288 ≤ i → i < 320 → checkPattern8 i = true :=
  replay_split patterns288_304 patterns304_320

private theorem patterns320_352 : ∀ i, 320 ≤ i → i < 352 → checkPattern8 i = true :=
  replay_split patterns320_336 patterns336_352

private theorem patterns352_384 : ∀ i, 352 ≤ i → i < 384 → checkPattern8 i = true :=
  replay_split patterns352_368 patterns368_384

private theorem patterns256_320 : ∀ i, 256 ≤ i → i < 320 → checkPattern8 i = true :=
  replay_split patterns256_288 patterns288_320

private theorem patterns320_384 : ∀ i, 320 ≤ i → i < 384 → checkPattern8 i = true :=
  replay_split patterns320_352 patterns352_384

private theorem patterns256_384 : ∀ i, 256 ≤ i → i < 384 → checkPattern8 i = true :=
  replay_split patterns256_320 patterns320_384

theorem patterns0256_checked (i : Nat) (hl : 256 ≤ i) (hu : i < 384) :
    checkPattern8 i = true :=
  patterns256_384 i hl hu

-- The utility header contains fully qualified declaration addresses.
set_option linter.style.longLine.maxLineLength 206

end D5.S3.Combinatorics.Graph.Coloring.YoshidaNine
