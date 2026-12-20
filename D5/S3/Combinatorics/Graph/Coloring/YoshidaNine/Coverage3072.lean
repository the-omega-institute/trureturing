/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Coverage3072
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/FiniteCoverage.ordinaryRows; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Coverage3072.coverage3072_checked
   digest: Replay a block of projected chain checks at the order-nine threshold. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.WitnessData

/-! Replay a block of projected chain checks at the order-nine threshold. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaNine

open YoshidaCycleProbe
set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option exponentiation.threshold 16384

private theorem roots3072_3136 : ∀ i, 3072 ≤ i → i < 3136 → checkRoot i = true :=
  checkBlock_sound (start := 3072) (count := 64) rfl

private theorem roots3136_3200 : ∀ i, 3136 ≤ i → i < 3200 → checkRoot i = true :=
  checkBlock_sound (start := 3136) (count := 64) rfl

private theorem roots3200_3264 : ∀ i, 3200 ≤ i → i < 3264 → checkRoot i = true :=
  checkBlock_sound (start := 3200) (count := 64) rfl

private theorem roots3264_3328 : ∀ i, 3264 ≤ i → i < 3328 → checkRoot i = true :=
  checkBlock_sound (start := 3264) (count := 64) rfl

private theorem roots3328_3392 : ∀ i, 3328 ≤ i → i < 3392 → checkRoot i = true :=
  checkBlock_sound (start := 3328) (count := 64) rfl

private theorem roots3392_3456 : ∀ i, 3392 ≤ i → i < 3456 → checkRoot i = true :=
  checkBlock_sound (start := 3392) (count := 64) rfl

private theorem roots3456_3520 : ∀ i, 3456 ≤ i → i < 3520 → checkRoot i = true :=
  checkBlock_sound (start := 3456) (count := 64) rfl

private theorem roots3520_3584 : ∀ i, 3520 ≤ i → i < 3584 → checkRoot i = true :=
  checkBlock_sound (start := 3520) (count := 64) rfl

private theorem roots3072_3200 : ∀ i, 3072 ≤ i → i < 3200 → checkRoot i = true :=
  replay_split roots3072_3136 roots3136_3200

private theorem roots3200_3328 : ∀ i, 3200 ≤ i → i < 3328 → checkRoot i = true :=
  replay_split roots3200_3264 roots3264_3328

private theorem roots3328_3456 : ∀ i, 3328 ≤ i → i < 3456 → checkRoot i = true :=
  replay_split roots3328_3392 roots3392_3456

private theorem roots3456_3584 : ∀ i, 3456 ≤ i → i < 3584 → checkRoot i = true :=
  replay_split roots3456_3520 roots3520_3584

private theorem roots3072_3328 : ∀ i, 3072 ≤ i → i < 3328 → checkRoot i = true :=
  replay_split roots3072_3200 roots3200_3328

private theorem roots3328_3584 : ∀ i, 3328 ≤ i → i < 3584 → checkRoot i = true :=
  replay_split roots3328_3456 roots3456_3584

private theorem roots3072_3584 : ∀ i, 3072 ≤ i → i < 3584 → checkRoot i = true :=
  replay_split roots3072_3328 roots3328_3584

theorem coverage3072_checked (i : Nat) (hl : 3072 ≤ i) (hu : i < 3584) :
    checkRoot i = true :=
  roots3072_3584 i hl hu

-- The utility header contains fully qualified declaration addresses.
set_option linter.style.longLine.maxLineLength 206

end D5.S3.Combinatorics.Graph.Coloring.YoshidaNine
