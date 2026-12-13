/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Coverage2048
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/FiniteCoverage.ordinaryRows; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Coverage2048.coverage2048_checked
   digest: Replay a block of projected chain checks at the order-nine threshold. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.WitnessData

/-! Replay a block of projected chain checks at the order-nine threshold. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaNine

open YoshidaCycleProbe
set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option exponentiation.threshold 16384

private theorem roots2048_2112 : ∀ i, 2048 ≤ i → i < 2112 → checkRoot i = true :=
  checkBlock_sound (start := 2048) (count := 64) rfl

private theorem roots2112_2176 : ∀ i, 2112 ≤ i → i < 2176 → checkRoot i = true :=
  checkBlock_sound (start := 2112) (count := 64) rfl

private theorem roots2176_2240 : ∀ i, 2176 ≤ i → i < 2240 → checkRoot i = true :=
  checkBlock_sound (start := 2176) (count := 64) rfl

private theorem roots2240_2304 : ∀ i, 2240 ≤ i → i < 2304 → checkRoot i = true :=
  checkBlock_sound (start := 2240) (count := 64) rfl

private theorem roots2304_2368 : ∀ i, 2304 ≤ i → i < 2368 → checkRoot i = true :=
  checkBlock_sound (start := 2304) (count := 64) rfl

private theorem roots2368_2432 : ∀ i, 2368 ≤ i → i < 2432 → checkRoot i = true :=
  checkBlock_sound (start := 2368) (count := 64) rfl

private theorem roots2432_2496 : ∀ i, 2432 ≤ i → i < 2496 → checkRoot i = true :=
  checkBlock_sound (start := 2432) (count := 64) rfl

private theorem roots2496_2560 : ∀ i, 2496 ≤ i → i < 2560 → checkRoot i = true :=
  checkBlock_sound (start := 2496) (count := 64) rfl

private theorem roots2048_2176 : ∀ i, 2048 ≤ i → i < 2176 → checkRoot i = true :=
  replay_split roots2048_2112 roots2112_2176

private theorem roots2176_2304 : ∀ i, 2176 ≤ i → i < 2304 → checkRoot i = true :=
  replay_split roots2176_2240 roots2240_2304

private theorem roots2304_2432 : ∀ i, 2304 ≤ i → i < 2432 → checkRoot i = true :=
  replay_split roots2304_2368 roots2368_2432

private theorem roots2432_2560 : ∀ i, 2432 ≤ i → i < 2560 → checkRoot i = true :=
  replay_split roots2432_2496 roots2496_2560

private theorem roots2048_2304 : ∀ i, 2048 ≤ i → i < 2304 → checkRoot i = true :=
  replay_split roots2048_2176 roots2176_2304

private theorem roots2304_2560 : ∀ i, 2304 ≤ i → i < 2560 → checkRoot i = true :=
  replay_split roots2304_2432 roots2432_2560

private theorem roots2048_2560 : ∀ i, 2048 ≤ i → i < 2560 → checkRoot i = true :=
  replay_split roots2048_2304 roots2304_2560

theorem coverage2048_checked (i : Nat) (hl : 2048 ≤ i) (hu : i < 2560) :
    checkRoot i = true :=
  roots2048_2560 i hl hu

-- The utility header contains fully qualified declaration addresses.
set_option linter.style.longLine.maxLineLength 206

end D5.S3.Combinatorics.Graph.Coloring.YoshidaNine
