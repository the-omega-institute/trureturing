/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Coverage4608
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/FiniteCoverage.ordinaryRows; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Coverage4608.coverage4608_checked
   digest: Replay a block of projected chain checks at the order-nine threshold. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.WitnessData

/-! Replay a block of projected chain checks at the order-nine threshold. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaNine

open YoshidaCycleProbe
set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option exponentiation.threshold 16384

private theorem roots4608_4672 : ∀ i, 4608 ≤ i → i < 4672 → checkRoot i = true :=
  checkBlock_sound (start := 4608) (count := 64) rfl

private theorem roots4672_4736 : ∀ i, 4672 ≤ i → i < 4736 → checkRoot i = true :=
  checkBlock_sound (start := 4672) (count := 64) rfl

private theorem roots4736_4800 : ∀ i, 4736 ≤ i → i < 4800 → checkRoot i = true :=
  checkBlock_sound (start := 4736) (count := 64) rfl

private theorem roots4800_4864 : ∀ i, 4800 ≤ i → i < 4864 → checkRoot i = true :=
  checkBlock_sound (start := 4800) (count := 64) rfl

private theorem roots4864_4928 : ∀ i, 4864 ≤ i → i < 4928 → checkRoot i = true :=
  checkBlock_sound (start := 4864) (count := 64) rfl

private theorem roots4928_4992 : ∀ i, 4928 ≤ i → i < 4992 → checkRoot i = true :=
  checkBlock_sound (start := 4928) (count := 64) rfl

private theorem roots4992_5056 : ∀ i, 4992 ≤ i → i < 5056 → checkRoot i = true :=
  checkBlock_sound (start := 4992) (count := 64) rfl

private theorem roots5056_5120 : ∀ i, 5056 ≤ i → i < 5120 → checkRoot i = true :=
  checkBlock_sound (start := 5056) (count := 64) rfl

private theorem roots4608_4736 : ∀ i, 4608 ≤ i → i < 4736 → checkRoot i = true :=
  replay_split roots4608_4672 roots4672_4736

private theorem roots4736_4864 : ∀ i, 4736 ≤ i → i < 4864 → checkRoot i = true :=
  replay_split roots4736_4800 roots4800_4864

private theorem roots4864_4992 : ∀ i, 4864 ≤ i → i < 4992 → checkRoot i = true :=
  replay_split roots4864_4928 roots4928_4992

private theorem roots4992_5120 : ∀ i, 4992 ≤ i → i < 5120 → checkRoot i = true :=
  replay_split roots4992_5056 roots5056_5120

private theorem roots4608_4864 : ∀ i, 4608 ≤ i → i < 4864 → checkRoot i = true :=
  replay_split roots4608_4736 roots4736_4864

private theorem roots4864_5120 : ∀ i, 4864 ≤ i → i < 5120 → checkRoot i = true :=
  replay_split roots4864_4992 roots4992_5120

private theorem roots4608_5120 : ∀ i, 4608 ≤ i → i < 5120 → checkRoot i = true :=
  replay_split roots4608_4864 roots4864_5120

theorem coverage4608_checked (i : Nat) (hl : 4608 ≤ i) (hu : i < 5120) :
    checkRoot i = true :=
  roots4608_5120 i hl hu

-- The utility header contains fully qualified declaration addresses.
set_option linter.style.longLine.maxLineLength 206

end D5.S3.Combinatorics.Graph.Coloring.YoshidaNine
