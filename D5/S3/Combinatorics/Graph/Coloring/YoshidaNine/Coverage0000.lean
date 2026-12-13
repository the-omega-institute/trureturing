/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Coverage0000
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/FiniteCoverage.ordinaryRows; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Coverage0000.coverage0000_checked
   digest: Replay a block of projected chain checks at the order-nine threshold. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.WitnessData

/-! Replay a block of projected chain checks at the order-nine threshold. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaNine

open YoshidaCycleProbe
set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option exponentiation.threshold 16384

private theorem roots0_64 : ∀ i, 0 ≤ i → i < 64 → checkRoot i = true :=
  checkBlock_sound (start := 0) (count := 64) rfl

private theorem roots64_128 : ∀ i, 64 ≤ i → i < 128 → checkRoot i = true :=
  checkBlock_sound (start := 64) (count := 64) rfl

private theorem roots128_192 : ∀ i, 128 ≤ i → i < 192 → checkRoot i = true :=
  checkBlock_sound (start := 128) (count := 64) rfl

private theorem roots192_256 : ∀ i, 192 ≤ i → i < 256 → checkRoot i = true :=
  checkBlock_sound (start := 192) (count := 64) rfl

private theorem roots256_320 : ∀ i, 256 ≤ i → i < 320 → checkRoot i = true :=
  checkBlock_sound (start := 256) (count := 64) rfl

private theorem roots320_384 : ∀ i, 320 ≤ i → i < 384 → checkRoot i = true :=
  checkBlock_sound (start := 320) (count := 64) rfl

private theorem roots384_448 : ∀ i, 384 ≤ i → i < 448 → checkRoot i = true :=
  checkBlock_sound (start := 384) (count := 64) rfl

private theorem roots448_512 : ∀ i, 448 ≤ i → i < 512 → checkRoot i = true :=
  checkBlock_sound (start := 448) (count := 64) rfl

private theorem roots0_128 : ∀ i, 0 ≤ i → i < 128 → checkRoot i = true :=
  replay_split roots0_64 roots64_128

private theorem roots128_256 : ∀ i, 128 ≤ i → i < 256 → checkRoot i = true :=
  replay_split roots128_192 roots192_256

private theorem roots256_384 : ∀ i, 256 ≤ i → i < 384 → checkRoot i = true :=
  replay_split roots256_320 roots320_384

private theorem roots384_512 : ∀ i, 384 ≤ i → i < 512 → checkRoot i = true :=
  replay_split roots384_448 roots448_512

private theorem roots0_256 : ∀ i, 0 ≤ i → i < 256 → checkRoot i = true :=
  replay_split roots0_128 roots128_256

private theorem roots256_512 : ∀ i, 256 ≤ i → i < 512 → checkRoot i = true :=
  replay_split roots256_384 roots384_512

private theorem roots0_512 : ∀ i, 0 ≤ i → i < 512 → checkRoot i = true :=
  replay_split roots0_256 roots256_512

theorem coverage0000_checked (i : Nat) (hl : 0 ≤ i) (hu : i < 512) :
    checkRoot i = true :=
  roots0_512 i hl hu

-- The utility header contains fully qualified declaration addresses.
set_option linter.style.longLine.maxLineLength 206

end D5.S3.Combinatorics.Graph.Coloring.YoshidaNine
