/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Coverage3584
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/FiniteCoverage.ordinaryRows; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Coverage3584.coverage3584_checked
   digest: Replay a block of projected chain checks at the order-nine threshold. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.WitnessData

/-! Replay a block of projected chain checks at the order-nine threshold. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaNine

open YoshidaCycleProbe
set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option exponentiation.threshold 16384

private theorem roots3584_3648 : ∀ i, 3584 ≤ i → i < 3648 → checkRoot i = true :=
  checkBlock_sound (start := 3584) (count := 64) rfl

private theorem roots3648_3712 : ∀ i, 3648 ≤ i → i < 3712 → checkRoot i = true :=
  checkBlock_sound (start := 3648) (count := 64) rfl

private theorem roots3712_3776 : ∀ i, 3712 ≤ i → i < 3776 → checkRoot i = true :=
  checkBlock_sound (start := 3712) (count := 64) rfl

private theorem roots3776_3840 : ∀ i, 3776 ≤ i → i < 3840 → checkRoot i = true :=
  checkBlock_sound (start := 3776) (count := 64) rfl

private theorem roots3840_3904 : ∀ i, 3840 ≤ i → i < 3904 → checkRoot i = true :=
  checkBlock_sound (start := 3840) (count := 64) rfl

private theorem roots3904_3968 : ∀ i, 3904 ≤ i → i < 3968 → checkRoot i = true :=
  checkBlock_sound (start := 3904) (count := 64) rfl

private theorem roots3968_4032 : ∀ i, 3968 ≤ i → i < 4032 → checkRoot i = true :=
  checkBlock_sound (start := 3968) (count := 64) rfl

private theorem roots4032_4096 : ∀ i, 4032 ≤ i → i < 4096 → checkRoot i = true :=
  checkBlock_sound (start := 4032) (count := 64) rfl

private theorem roots3584_3712 : ∀ i, 3584 ≤ i → i < 3712 → checkRoot i = true :=
  replay_split roots3584_3648 roots3648_3712

private theorem roots3712_3840 : ∀ i, 3712 ≤ i → i < 3840 → checkRoot i = true :=
  replay_split roots3712_3776 roots3776_3840

private theorem roots3840_3968 : ∀ i, 3840 ≤ i → i < 3968 → checkRoot i = true :=
  replay_split roots3840_3904 roots3904_3968

private theorem roots3968_4096 : ∀ i, 3968 ≤ i → i < 4096 → checkRoot i = true :=
  replay_split roots3968_4032 roots4032_4096

private theorem roots3584_3840 : ∀ i, 3584 ≤ i → i < 3840 → checkRoot i = true :=
  replay_split roots3584_3712 roots3712_3840

private theorem roots3840_4096 : ∀ i, 3840 ≤ i → i < 4096 → checkRoot i = true :=
  replay_split roots3840_3968 roots3968_4096

private theorem roots3584_4096 : ∀ i, 3584 ≤ i → i < 4096 → checkRoot i = true :=
  replay_split roots3584_3840 roots3840_4096

theorem coverage3584_checked (i : Nat) (hl : 3584 ≤ i) (hu : i < 4096) :
    checkRoot i = true :=
  roots3584_4096 i hl hu

-- The utility header contains fully qualified declaration addresses.
set_option linter.style.longLine.maxLineLength 206

end D5.S3.Combinatorics.Graph.Coloring.YoshidaNine
