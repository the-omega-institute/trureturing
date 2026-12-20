/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Coverage2560
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/FiniteCoverage.ordinaryRows; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Coverage2560.coverage2560_checked
   digest: Replay a block of projected chain checks at the order-nine threshold. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.WitnessData

/-! Replay a block of projected chain checks at the order-nine threshold. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaNine

open YoshidaCycleProbe
set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option exponentiation.threshold 16384

private theorem roots2560_2624 : ∀ i, 2560 ≤ i → i < 2624 → checkRoot i = true :=
  checkBlock_sound (start := 2560) (count := 64) rfl

private theorem roots2624_2688 : ∀ i, 2624 ≤ i → i < 2688 → checkRoot i = true :=
  checkBlock_sound (start := 2624) (count := 64) rfl

private theorem roots2688_2752 : ∀ i, 2688 ≤ i → i < 2752 → checkRoot i = true :=
  checkBlock_sound (start := 2688) (count := 64) rfl

private theorem roots2752_2816 : ∀ i, 2752 ≤ i → i < 2816 → checkRoot i = true :=
  checkBlock_sound (start := 2752) (count := 64) rfl

private theorem roots2816_2880 : ∀ i, 2816 ≤ i → i < 2880 → checkRoot i = true :=
  checkBlock_sound (start := 2816) (count := 64) rfl

private theorem roots2880_2944 : ∀ i, 2880 ≤ i → i < 2944 → checkRoot i = true :=
  checkBlock_sound (start := 2880) (count := 64) rfl

private theorem roots2944_3008 : ∀ i, 2944 ≤ i → i < 3008 → checkRoot i = true :=
  checkBlock_sound (start := 2944) (count := 64) rfl

private theorem roots3008_3072 : ∀ i, 3008 ≤ i → i < 3072 → checkRoot i = true :=
  checkBlock_sound (start := 3008) (count := 64) rfl

private theorem roots2560_2688 : ∀ i, 2560 ≤ i → i < 2688 → checkRoot i = true :=
  replay_split roots2560_2624 roots2624_2688

private theorem roots2688_2816 : ∀ i, 2688 ≤ i → i < 2816 → checkRoot i = true :=
  replay_split roots2688_2752 roots2752_2816

private theorem roots2816_2944 : ∀ i, 2816 ≤ i → i < 2944 → checkRoot i = true :=
  replay_split roots2816_2880 roots2880_2944

private theorem roots2944_3072 : ∀ i, 2944 ≤ i → i < 3072 → checkRoot i = true :=
  replay_split roots2944_3008 roots3008_3072

private theorem roots2560_2816 : ∀ i, 2560 ≤ i → i < 2816 → checkRoot i = true :=
  replay_split roots2560_2688 roots2688_2816

private theorem roots2816_3072 : ∀ i, 2816 ≤ i → i < 3072 → checkRoot i = true :=
  replay_split roots2816_2944 roots2944_3072

private theorem roots2560_3072 : ∀ i, 2560 ≤ i → i < 3072 → checkRoot i = true :=
  replay_split roots2560_2816 roots2816_3072

theorem coverage2560_checked (i : Nat) (hl : 2560 ≤ i) (hu : i < 3072) :
    checkRoot i = true :=
  roots2560_3072 i hl hu

-- The utility header contains fully qualified declaration addresses.
set_option linter.style.longLine.maxLineLength 206

end D5.S3.Combinatorics.Graph.Coloring.YoshidaNine
