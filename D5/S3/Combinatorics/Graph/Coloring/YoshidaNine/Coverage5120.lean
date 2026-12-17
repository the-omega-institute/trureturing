/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Coverage5120
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/FiniteCoverage.ordinaryRows; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Coverage5120.coverage5120_checked
   digest: Replay a block of projected chain checks at the order-nine threshold. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.WitnessData

/-! Replay a block of projected chain checks at the order-nine threshold. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaNine

open YoshidaCycleProbe
set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option exponentiation.threshold 16384

private theorem roots5120_5184 : ∀ i, 5120 ≤ i → i < 5184 → checkRoot i = true :=
  checkBlock_sound (start := 5120) (count := 64) rfl

private theorem roots5184_5248 : ∀ i, 5184 ≤ i → i < 5248 → checkRoot i = true :=
  checkBlock_sound (start := 5184) (count := 64) rfl

private theorem roots5248_5312 : ∀ i, 5248 ≤ i → i < 5312 → checkRoot i = true :=
  checkBlock_sound (start := 5248) (count := 64) rfl

private theorem roots5312_5376 : ∀ i, 5312 ≤ i → i < 5376 → checkRoot i = true :=
  checkBlock_sound (start := 5312) (count := 64) rfl

private theorem roots5376_5440 : ∀ i, 5376 ≤ i → i < 5440 → checkRoot i = true :=
  checkBlock_sound (start := 5376) (count := 64) rfl

private theorem roots5440_5504 : ∀ i, 5440 ≤ i → i < 5504 → checkRoot i = true :=
  checkBlock_sound (start := 5440) (count := 64) rfl

private theorem roots5504_5568 : ∀ i, 5504 ≤ i → i < 5568 → checkRoot i = true :=
  checkBlock_sound (start := 5504) (count := 64) rfl

private theorem roots5568_5632 : ∀ i, 5568 ≤ i → i < 5632 → checkRoot i = true :=
  checkBlock_sound (start := 5568) (count := 64) rfl

private theorem roots5120_5248 : ∀ i, 5120 ≤ i → i < 5248 → checkRoot i = true :=
  replay_split roots5120_5184 roots5184_5248

private theorem roots5248_5376 : ∀ i, 5248 ≤ i → i < 5376 → checkRoot i = true :=
  replay_split roots5248_5312 roots5312_5376

private theorem roots5376_5504 : ∀ i, 5376 ≤ i → i < 5504 → checkRoot i = true :=
  replay_split roots5376_5440 roots5440_5504

private theorem roots5504_5632 : ∀ i, 5504 ≤ i → i < 5632 → checkRoot i = true :=
  replay_split roots5504_5568 roots5568_5632

private theorem roots5120_5376 : ∀ i, 5120 ≤ i → i < 5376 → checkRoot i = true :=
  replay_split roots5120_5248 roots5248_5376

private theorem roots5376_5632 : ∀ i, 5376 ≤ i → i < 5632 → checkRoot i = true :=
  replay_split roots5376_5504 roots5504_5632

private theorem roots5120_5632 : ∀ i, 5120 ≤ i → i < 5632 → checkRoot i = true :=
  replay_split roots5120_5376 roots5376_5632

theorem coverage5120_checked (i : Nat) (hl : 5120 ≤ i) (hu : i < 5632) :
    checkRoot i = true :=
  roots5120_5632 i hl hu

-- The utility header contains fully qualified declaration addresses.
set_option linter.style.longLine.maxLineLength 206

end D5.S3.Combinatorics.Graph.Coloring.YoshidaNine
