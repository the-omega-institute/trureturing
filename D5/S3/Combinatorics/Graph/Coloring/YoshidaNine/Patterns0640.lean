/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Patterns0640
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/FiniteCoverage.ordinaryRows; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Patterns0640.patterns0640_checked
   digest: Replay a block of projected chain checks at the order-nine threshold. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.WitnessData

/-! Replay a block of projected chain checks at the order-nine threshold. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaNine

open YoshidaCycleProbe
set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option exponentiation.threshold 16384

private theorem patterns640_648 : ∀ i, 640 ≤ i → i < 648 → checkPattern8 i = true :=
  checkBlock_sound (start := 640) (count := 8) rfl

private theorem patterns648_656 : ∀ i, 648 ≤ i → i < 656 → checkPattern8 i = true :=
  checkBlock_sound (start := 648) (count := 8) rfl

private theorem patterns656_664 : ∀ i, 656 ≤ i → i < 664 → checkPattern8 i = true :=
  checkBlock_sound (start := 656) (count := 8) rfl

private theorem patterns664_672 : ∀ i, 664 ≤ i → i < 672 → checkPattern8 i = true :=
  checkBlock_sound (start := 664) (count := 8) rfl

private theorem patterns672_680 : ∀ i, 672 ≤ i → i < 680 → checkPattern8 i = true :=
  checkBlock_sound (start := 672) (count := 8) rfl

private theorem patterns680_688 : ∀ i, 680 ≤ i → i < 688 → checkPattern8 i = true :=
  checkBlock_sound (start := 680) (count := 8) rfl

private theorem patterns688_696 : ∀ i, 688 ≤ i → i < 696 → checkPattern8 i = true :=
  checkBlock_sound (start := 688) (count := 8) rfl

private theorem patterns696_704 : ∀ i, 696 ≤ i → i < 704 → checkPattern8 i = true :=
  checkBlock_sound (start := 696) (count := 8) rfl

private theorem patterns704_712 : ∀ i, 704 ≤ i → i < 712 → checkPattern8 i = true :=
  checkBlock_sound (start := 704) (count := 8) rfl

private theorem patterns712_720 : ∀ i, 712 ≤ i → i < 720 → checkPattern8 i = true :=
  checkBlock_sound (start := 712) (count := 8) rfl

private theorem patterns720_728 : ∀ i, 720 ≤ i → i < 728 → checkPattern8 i = true :=
  checkBlock_sound (start := 720) (count := 8) rfl

private theorem patterns728_736 : ∀ i, 728 ≤ i → i < 736 → checkPattern8 i = true :=
  checkBlock_sound (start := 728) (count := 8) rfl

private theorem patterns736_744 : ∀ i, 736 ≤ i → i < 744 → checkPattern8 i = true :=
  checkBlock_sound (start := 736) (count := 8) rfl

private theorem patterns744_752 : ∀ i, 744 ≤ i → i < 752 → checkPattern8 i = true :=
  checkBlock_sound (start := 744) (count := 8) rfl

private theorem patterns752_760 : ∀ i, 752 ≤ i → i < 760 → checkPattern8 i = true :=
  checkBlock_sound (start := 752) (count := 8) rfl

private theorem patterns760_768 : ∀ i, 760 ≤ i → i < 768 → checkPattern8 i = true :=
  checkBlock_sound (start := 760) (count := 8) rfl

private theorem patterns640_656 : ∀ i, 640 ≤ i → i < 656 → checkPattern8 i = true :=
  replay_split patterns640_648 patterns648_656

private theorem patterns656_672 : ∀ i, 656 ≤ i → i < 672 → checkPattern8 i = true :=
  replay_split patterns656_664 patterns664_672

private theorem patterns672_688 : ∀ i, 672 ≤ i → i < 688 → checkPattern8 i = true :=
  replay_split patterns672_680 patterns680_688

private theorem patterns688_704 : ∀ i, 688 ≤ i → i < 704 → checkPattern8 i = true :=
  replay_split patterns688_696 patterns696_704

private theorem patterns704_720 : ∀ i, 704 ≤ i → i < 720 → checkPattern8 i = true :=
  replay_split patterns704_712 patterns712_720

private theorem patterns720_736 : ∀ i, 720 ≤ i → i < 736 → checkPattern8 i = true :=
  replay_split patterns720_728 patterns728_736

private theorem patterns736_752 : ∀ i, 736 ≤ i → i < 752 → checkPattern8 i = true :=
  replay_split patterns736_744 patterns744_752

private theorem patterns752_768 : ∀ i, 752 ≤ i → i < 768 → checkPattern8 i = true :=
  replay_split patterns752_760 patterns760_768

private theorem patterns640_672 : ∀ i, 640 ≤ i → i < 672 → checkPattern8 i = true :=
  replay_split patterns640_656 patterns656_672

private theorem patterns672_704 : ∀ i, 672 ≤ i → i < 704 → checkPattern8 i = true :=
  replay_split patterns672_688 patterns688_704

private theorem patterns704_736 : ∀ i, 704 ≤ i → i < 736 → checkPattern8 i = true :=
  replay_split patterns704_720 patterns720_736

private theorem patterns736_768 : ∀ i, 736 ≤ i → i < 768 → checkPattern8 i = true :=
  replay_split patterns736_752 patterns752_768

private theorem patterns640_704 : ∀ i, 640 ≤ i → i < 704 → checkPattern8 i = true :=
  replay_split patterns640_672 patterns672_704

private theorem patterns704_768 : ∀ i, 704 ≤ i → i < 768 → checkPattern8 i = true :=
  replay_split patterns704_736 patterns736_768

private theorem patterns640_768 : ∀ i, 640 ≤ i → i < 768 → checkPattern8 i = true :=
  replay_split patterns640_704 patterns704_768

theorem patterns0640_checked (i : Nat) (hl : 640 ≤ i) (hu : i < 768) :
    checkPattern8 i = true :=
  patterns640_768 i hl hu

-- The utility header contains fully qualified declaration addresses.
set_option linter.style.longLine.maxLineLength 206

end D5.S3.Combinatorics.Graph.Coloring.YoshidaNine
