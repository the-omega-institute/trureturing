/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Coverage1024
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/FiniteCoverage.ordinaryRows; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Coverage1024.coverage1024_checked
   digest: Replay a block of projected chain checks at the order-nine threshold. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.WitnessData

/-! Replay a block of projected chain checks at the order-nine threshold. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaNine

open YoshidaCycleProbe
set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option exponentiation.threshold 16384

private theorem roots1024_1088 : ∀ i, 1024 ≤ i → i < 1088 → checkRoot i = true :=
  checkBlock_sound (start := 1024) (count := 64) rfl

private theorem roots1088_1152 : ∀ i, 1088 ≤ i → i < 1152 → checkRoot i = true :=
  checkBlock_sound (start := 1088) (count := 64) rfl

private theorem roots1152_1216 : ∀ i, 1152 ≤ i → i < 1216 → checkRoot i = true :=
  checkBlock_sound (start := 1152) (count := 64) rfl

private theorem roots1216_1280 : ∀ i, 1216 ≤ i → i < 1280 → checkRoot i = true :=
  checkBlock_sound (start := 1216) (count := 64) rfl

private theorem roots1280_1344 : ∀ i, 1280 ≤ i → i < 1344 → checkRoot i = true :=
  checkBlock_sound (start := 1280) (count := 64) rfl

private theorem roots1344_1408 : ∀ i, 1344 ≤ i → i < 1408 → checkRoot i = true :=
  checkBlock_sound (start := 1344) (count := 64) rfl

private theorem roots1408_1472 : ∀ i, 1408 ≤ i → i < 1472 → checkRoot i = true :=
  checkBlock_sound (start := 1408) (count := 64) rfl

private theorem roots1472_1536 : ∀ i, 1472 ≤ i → i < 1536 → checkRoot i = true :=
  checkBlock_sound (start := 1472) (count := 64) rfl

private theorem roots1024_1152 : ∀ i, 1024 ≤ i → i < 1152 → checkRoot i = true :=
  replay_split roots1024_1088 roots1088_1152

private theorem roots1152_1280 : ∀ i, 1152 ≤ i → i < 1280 → checkRoot i = true :=
  replay_split roots1152_1216 roots1216_1280

private theorem roots1280_1408 : ∀ i, 1280 ≤ i → i < 1408 → checkRoot i = true :=
  replay_split roots1280_1344 roots1344_1408

private theorem roots1408_1536 : ∀ i, 1408 ≤ i → i < 1536 → checkRoot i = true :=
  replay_split roots1408_1472 roots1472_1536

private theorem roots1024_1280 : ∀ i, 1024 ≤ i → i < 1280 → checkRoot i = true :=
  replay_split roots1024_1152 roots1152_1280

private theorem roots1280_1536 : ∀ i, 1280 ≤ i → i < 1536 → checkRoot i = true :=
  replay_split roots1280_1408 roots1408_1536

private theorem roots1024_1536 : ∀ i, 1024 ≤ i → i < 1536 → checkRoot i = true :=
  replay_split roots1024_1280 roots1280_1536

theorem coverage1024_checked (i : Nat) (hl : 1024 ≤ i) (hu : i < 1536) :
    checkRoot i = true :=
  roots1024_1536 i hl hu

-- The utility header contains fully qualified declaration addresses.
set_option linter.style.longLine.maxLineLength 206

end D5.S3.Combinatorics.Graph.Coloring.YoshidaNine
