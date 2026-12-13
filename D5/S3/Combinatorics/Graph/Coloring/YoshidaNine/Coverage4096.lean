/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Coverage4096
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/FiniteCoverage.ordinaryRows; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Coverage4096.coverage4096_checked
   digest: Replay a block of projected chain checks at the order-nine threshold. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.WitnessData

/-! Replay a block of projected chain checks at the order-nine threshold. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaNine

open YoshidaCycleProbe
set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option exponentiation.threshold 16384

private theorem roots4096_4160 : ∀ i, 4096 ≤ i → i < 4160 → checkRoot i = true :=
  checkBlock_sound (start := 4096) (count := 64) rfl

private theorem roots4160_4224 : ∀ i, 4160 ≤ i → i < 4224 → checkRoot i = true :=
  checkBlock_sound (start := 4160) (count := 64) rfl

private theorem roots4224_4288 : ∀ i, 4224 ≤ i → i < 4288 → checkRoot i = true :=
  checkBlock_sound (start := 4224) (count := 64) rfl

private theorem roots4288_4352 : ∀ i, 4288 ≤ i → i < 4352 → checkRoot i = true :=
  checkBlock_sound (start := 4288) (count := 64) rfl

private theorem roots4352_4416 : ∀ i, 4352 ≤ i → i < 4416 → checkRoot i = true :=
  checkBlock_sound (start := 4352) (count := 64) rfl

private theorem roots4416_4480 : ∀ i, 4416 ≤ i → i < 4480 → checkRoot i = true :=
  checkBlock_sound (start := 4416) (count := 64) rfl

private theorem roots4480_4544 : ∀ i, 4480 ≤ i → i < 4544 → checkRoot i = true :=
  checkBlock_sound (start := 4480) (count := 64) rfl

private theorem roots4544_4608 : ∀ i, 4544 ≤ i → i < 4608 → checkRoot i = true :=
  checkBlock_sound (start := 4544) (count := 64) rfl

private theorem roots4096_4224 : ∀ i, 4096 ≤ i → i < 4224 → checkRoot i = true :=
  replay_split roots4096_4160 roots4160_4224

private theorem roots4224_4352 : ∀ i, 4224 ≤ i → i < 4352 → checkRoot i = true :=
  replay_split roots4224_4288 roots4288_4352

private theorem roots4352_4480 : ∀ i, 4352 ≤ i → i < 4480 → checkRoot i = true :=
  replay_split roots4352_4416 roots4416_4480

private theorem roots4480_4608 : ∀ i, 4480 ≤ i → i < 4608 → checkRoot i = true :=
  replay_split roots4480_4544 roots4544_4608

private theorem roots4096_4352 : ∀ i, 4096 ≤ i → i < 4352 → checkRoot i = true :=
  replay_split roots4096_4224 roots4224_4352

private theorem roots4352_4608 : ∀ i, 4352 ≤ i → i < 4608 → checkRoot i = true :=
  replay_split roots4352_4480 roots4480_4608

private theorem roots4096_4608 : ∀ i, 4096 ≤ i → i < 4608 → checkRoot i = true :=
  replay_split roots4096_4352 roots4352_4608

theorem coverage4096_checked (i : Nat) (hl : 4096 ≤ i) (hu : i < 4608) :
    checkRoot i = true :=
  roots4096_4608 i hl hu

-- The utility header contains fully qualified declaration addresses.
set_option linter.style.longLine.maxLineLength 206

end D5.S3.Combinatorics.Graph.Coloring.YoshidaNine
