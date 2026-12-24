/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Coverage1536
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/FiniteCoverage.ordinaryRows; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Coverage1536.coverage1536_checked
   digest: Replay a block of projected chain checks at the order-nine threshold. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.WitnessData

/-! Replay a block of projected chain checks at the order-nine threshold. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaNine

open YoshidaCycleProbe
set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option exponentiation.threshold 16384

private theorem roots1536_1600 : ∀ i, 1536 ≤ i → i < 1600 → checkRoot i = true :=
  checkBlock_sound (start := 1536) (count := 64) rfl

private theorem roots1600_1664 : ∀ i, 1600 ≤ i → i < 1664 → checkRoot i = true :=
  checkBlock_sound (start := 1600) (count := 64) rfl

private theorem roots1664_1728 : ∀ i, 1664 ≤ i → i < 1728 → checkRoot i = true :=
  checkBlock_sound (start := 1664) (count := 64) rfl

private theorem roots1728_1792 : ∀ i, 1728 ≤ i → i < 1792 → checkRoot i = true :=
  checkBlock_sound (start := 1728) (count := 64) rfl

private theorem roots1792_1856 : ∀ i, 1792 ≤ i → i < 1856 → checkRoot i = true :=
  checkBlock_sound (start := 1792) (count := 64) rfl

private theorem roots1856_1920 : ∀ i, 1856 ≤ i → i < 1920 → checkRoot i = true :=
  checkBlock_sound (start := 1856) (count := 64) rfl

private theorem roots1920_1984 : ∀ i, 1920 ≤ i → i < 1984 → checkRoot i = true :=
  checkBlock_sound (start := 1920) (count := 64) rfl

private theorem roots1984_2048 : ∀ i, 1984 ≤ i → i < 2048 → checkRoot i = true :=
  checkBlock_sound (start := 1984) (count := 64) rfl

private theorem roots1536_1664 : ∀ i, 1536 ≤ i → i < 1664 → checkRoot i = true :=
  replay_split roots1536_1600 roots1600_1664

private theorem roots1664_1792 : ∀ i, 1664 ≤ i → i < 1792 → checkRoot i = true :=
  replay_split roots1664_1728 roots1728_1792

private theorem roots1792_1920 : ∀ i, 1792 ≤ i → i < 1920 → checkRoot i = true :=
  replay_split roots1792_1856 roots1856_1920

private theorem roots1920_2048 : ∀ i, 1920 ≤ i → i < 2048 → checkRoot i = true :=
  replay_split roots1920_1984 roots1984_2048

private theorem roots1536_1792 : ∀ i, 1536 ≤ i → i < 1792 → checkRoot i = true :=
  replay_split roots1536_1664 roots1664_1792

private theorem roots1792_2048 : ∀ i, 1792 ≤ i → i < 2048 → checkRoot i = true :=
  replay_split roots1792_1920 roots1920_2048

private theorem roots1536_2048 : ∀ i, 1536 ≤ i → i < 2048 → checkRoot i = true :=
  replay_split roots1536_1792 roots1792_2048

theorem coverage1536_checked (i : Nat) (hl : 1536 ≤ i) (hu : i < 2048) :
    checkRoot i = true :=
  roots1536_2048 i hl hu

-- The utility header contains fully qualified declaration addresses.
set_option linter.style.longLine.maxLineLength 206

end D5.S3.Combinatorics.Graph.Coloring.YoshidaNine
