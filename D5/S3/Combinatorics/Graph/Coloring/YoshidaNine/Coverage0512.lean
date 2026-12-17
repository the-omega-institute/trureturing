/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Coverage0512
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/FiniteCoverage.ordinaryRows; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Coverage0512.coverage0512_checked
   digest: Replay a block of projected chain checks at the order-nine threshold. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.WitnessData

/-! Replay a block of projected chain checks at the order-nine threshold. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaNine

open YoshidaCycleProbe
set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option exponentiation.threshold 16384

private theorem roots512_576 : ∀ i, 512 ≤ i → i < 576 → checkRoot i = true :=
  checkBlock_sound (start := 512) (count := 64) rfl

private theorem roots576_640 : ∀ i, 576 ≤ i → i < 640 → checkRoot i = true :=
  checkBlock_sound (start := 576) (count := 64) rfl

private theorem roots640_704 : ∀ i, 640 ≤ i → i < 704 → checkRoot i = true :=
  checkBlock_sound (start := 640) (count := 64) rfl

private theorem roots704_768 : ∀ i, 704 ≤ i → i < 768 → checkRoot i = true :=
  checkBlock_sound (start := 704) (count := 64) rfl

private theorem roots768_832 : ∀ i, 768 ≤ i → i < 832 → checkRoot i = true :=
  checkBlock_sound (start := 768) (count := 64) rfl

private theorem roots832_896 : ∀ i, 832 ≤ i → i < 896 → checkRoot i = true :=
  checkBlock_sound (start := 832) (count := 64) rfl

private theorem roots896_960 : ∀ i, 896 ≤ i → i < 960 → checkRoot i = true :=
  checkBlock_sound (start := 896) (count := 64) rfl

private theorem roots960_1024 : ∀ i, 960 ≤ i → i < 1024 → checkRoot i = true :=
  checkBlock_sound (start := 960) (count := 64) rfl

private theorem roots512_640 : ∀ i, 512 ≤ i → i < 640 → checkRoot i = true :=
  replay_split roots512_576 roots576_640

private theorem roots640_768 : ∀ i, 640 ≤ i → i < 768 → checkRoot i = true :=
  replay_split roots640_704 roots704_768

private theorem roots768_896 : ∀ i, 768 ≤ i → i < 896 → checkRoot i = true :=
  replay_split roots768_832 roots832_896

private theorem roots896_1024 : ∀ i, 896 ≤ i → i < 1024 → checkRoot i = true :=
  replay_split roots896_960 roots960_1024

private theorem roots512_768 : ∀ i, 512 ≤ i → i < 768 → checkRoot i = true :=
  replay_split roots512_640 roots640_768

private theorem roots768_1024 : ∀ i, 768 ≤ i → i < 1024 → checkRoot i = true :=
  replay_split roots768_896 roots896_1024

private theorem roots512_1024 : ∀ i, 512 ≤ i → i < 1024 → checkRoot i = true :=
  replay_split roots512_768 roots768_1024

theorem coverage0512_checked (i : Nat) (hl : 512 ≤ i) (hu : i < 1024) :
    checkRoot i = true :=
  roots512_1024 i hl hu

-- The utility header contains fully qualified declaration addresses.
set_option linter.style.longLine.maxLineLength 206

end D5.S3.Combinatorics.Graph.Coloring.YoshidaNine
