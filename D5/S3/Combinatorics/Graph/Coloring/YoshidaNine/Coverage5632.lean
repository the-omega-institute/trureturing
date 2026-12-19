/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Coverage5632
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/FiniteCoverage.ordinaryRows; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Coverage5632.coverage5632_checked
   digest: Replay a block of projected chain checks at the order-nine threshold. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.WitnessData

/-! Replay a block of projected chain checks at the order-nine threshold. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaNine

open YoshidaCycleProbe
set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option exponentiation.threshold 16384

private theorem roots5632_5696 : ∀ i, 5632 ≤ i → i < 5696 → checkRoot i = true :=
  checkBlock_sound (start := 5632) (count := 64) rfl

private theorem roots5696_5760 : ∀ i, 5696 ≤ i → i < 5760 → checkRoot i = true :=
  checkBlock_sound (start := 5696) (count := 64) rfl

private theorem roots5760_5824 : ∀ i, 5760 ≤ i → i < 5824 → checkRoot i = true :=
  checkBlock_sound (start := 5760) (count := 64) rfl

private theorem roots5824_5888 : ∀ i, 5824 ≤ i → i < 5888 → checkRoot i = true :=
  checkBlock_sound (start := 5824) (count := 64) rfl

private theorem roots5888_5952 : ∀ i, 5888 ≤ i → i < 5952 → checkRoot i = true :=
  checkBlock_sound (start := 5888) (count := 64) rfl

private theorem roots5952_6016 : ∀ i, 5952 ≤ i → i < 6016 → checkRoot i = true :=
  checkBlock_sound (start := 5952) (count := 64) rfl

private theorem roots6016_6080 : ∀ i, 6016 ≤ i → i < 6080 → checkRoot i = true :=
  checkBlock_sound (start := 6016) (count := 64) rfl

private theorem roots6080_6144 : ∀ i, 6080 ≤ i → i < 6144 → checkRoot i = true :=
  checkBlock_sound (start := 6080) (count := 64) rfl

private theorem roots5632_5760 : ∀ i, 5632 ≤ i → i < 5760 → checkRoot i = true :=
  replay_split roots5632_5696 roots5696_5760

private theorem roots5760_5888 : ∀ i, 5760 ≤ i → i < 5888 → checkRoot i = true :=
  replay_split roots5760_5824 roots5824_5888

private theorem roots5888_6016 : ∀ i, 5888 ≤ i → i < 6016 → checkRoot i = true :=
  replay_split roots5888_5952 roots5952_6016

private theorem roots6016_6144 : ∀ i, 6016 ≤ i → i < 6144 → checkRoot i = true :=
  replay_split roots6016_6080 roots6080_6144

private theorem roots5632_5888 : ∀ i, 5632 ≤ i → i < 5888 → checkRoot i = true :=
  replay_split roots5632_5760 roots5760_5888

private theorem roots5888_6144 : ∀ i, 5888 ≤ i → i < 6144 → checkRoot i = true :=
  replay_split roots5888_6016 roots6016_6144

private theorem roots5632_6144 : ∀ i, 5632 ≤ i → i < 6144 → checkRoot i = true :=
  replay_split roots5632_5888 roots5888_6144

theorem coverage5632_checked (i : Nat) (hl : 5632 ≤ i) (hu : i < 6144) :
    checkRoot i = true :=
  roots5632_6144 i hl hu

-- The utility header contains fully qualified declaration addresses.
set_option linter.style.longLine.maxLineLength 206

end D5.S3.Combinatorics.Graph.Coloring.YoshidaNine
