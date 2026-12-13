/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Patterns0768
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/FiniteCoverage.ordinaryRows; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Patterns0768.patterns0768_checked
   digest: Replay a block of projected chain checks at the order-nine threshold. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.WitnessData

/-! Replay a block of projected chain checks at the order-nine threshold. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaNine

open YoshidaCycleProbe
set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option exponentiation.threshold 16384

private theorem patterns768_776 : ∀ i, 768 ≤ i → i < 776 → checkPattern8 i = true :=
  checkBlock_sound (start := 768) (count := 8) rfl

private theorem patterns776_784 : ∀ i, 776 ≤ i → i < 784 → checkPattern8 i = true :=
  checkBlock_sound (start := 776) (count := 8) rfl

private theorem patterns784_792 : ∀ i, 784 ≤ i → i < 792 → checkPattern8 i = true :=
  checkBlock_sound (start := 784) (count := 8) rfl

private theorem patterns792_800 : ∀ i, 792 ≤ i → i < 800 → checkPattern8 i = true :=
  checkBlock_sound (start := 792) (count := 8) rfl

private theorem patterns800_808 : ∀ i, 800 ≤ i → i < 808 → checkPattern8 i = true :=
  checkBlock_sound (start := 800) (count := 8) rfl

private theorem patterns808_816 : ∀ i, 808 ≤ i → i < 816 → checkPattern8 i = true :=
  checkBlock_sound (start := 808) (count := 8) rfl

private theorem patterns816_824 : ∀ i, 816 ≤ i → i < 824 → checkPattern8 i = true :=
  checkBlock_sound (start := 816) (count := 8) rfl

private theorem patterns824_832 : ∀ i, 824 ≤ i → i < 832 → checkPattern8 i = true :=
  checkBlock_sound (start := 824) (count := 8) rfl

private theorem patterns832_840 : ∀ i, 832 ≤ i → i < 840 → checkPattern8 i = true :=
  checkBlock_sound (start := 832) (count := 8) rfl

private theorem patterns840_848 : ∀ i, 840 ≤ i → i < 848 → checkPattern8 i = true :=
  checkBlock_sound (start := 840) (count := 8) rfl

private theorem patterns848_856 : ∀ i, 848 ≤ i → i < 856 → checkPattern8 i = true :=
  checkBlock_sound (start := 848) (count := 8) rfl

private theorem patterns856_864 : ∀ i, 856 ≤ i → i < 864 → checkPattern8 i = true :=
  checkBlock_sound (start := 856) (count := 8) rfl

private theorem patterns864_872 : ∀ i, 864 ≤ i → i < 872 → checkPattern8 i = true :=
  checkBlock_sound (start := 864) (count := 8) rfl

private theorem patterns872_880 : ∀ i, 872 ≤ i → i < 880 → checkPattern8 i = true :=
  checkBlock_sound (start := 872) (count := 8) rfl

private theorem patterns880_888 : ∀ i, 880 ≤ i → i < 888 → checkPattern8 i = true :=
  checkBlock_sound (start := 880) (count := 8) rfl

private theorem patterns888_896 : ∀ i, 888 ≤ i → i < 896 → checkPattern8 i = true :=
  checkBlock_sound (start := 888) (count := 8) rfl

private theorem patterns768_784 : ∀ i, 768 ≤ i → i < 784 → checkPattern8 i = true :=
  replay_split patterns768_776 patterns776_784

private theorem patterns784_800 : ∀ i, 784 ≤ i → i < 800 → checkPattern8 i = true :=
  replay_split patterns784_792 patterns792_800

private theorem patterns800_816 : ∀ i, 800 ≤ i → i < 816 → checkPattern8 i = true :=
  replay_split patterns800_808 patterns808_816

private theorem patterns816_832 : ∀ i, 816 ≤ i → i < 832 → checkPattern8 i = true :=
  replay_split patterns816_824 patterns824_832

private theorem patterns832_848 : ∀ i, 832 ≤ i → i < 848 → checkPattern8 i = true :=
  replay_split patterns832_840 patterns840_848

private theorem patterns848_864 : ∀ i, 848 ≤ i → i < 864 → checkPattern8 i = true :=
  replay_split patterns848_856 patterns856_864

private theorem patterns864_880 : ∀ i, 864 ≤ i → i < 880 → checkPattern8 i = true :=
  replay_split patterns864_872 patterns872_880

private theorem patterns880_896 : ∀ i, 880 ≤ i → i < 896 → checkPattern8 i = true :=
  replay_split patterns880_888 patterns888_896

private theorem patterns768_800 : ∀ i, 768 ≤ i → i < 800 → checkPattern8 i = true :=
  replay_split patterns768_784 patterns784_800

private theorem patterns800_832 : ∀ i, 800 ≤ i → i < 832 → checkPattern8 i = true :=
  replay_split patterns800_816 patterns816_832

private theorem patterns832_864 : ∀ i, 832 ≤ i → i < 864 → checkPattern8 i = true :=
  replay_split patterns832_848 patterns848_864

private theorem patterns864_896 : ∀ i, 864 ≤ i → i < 896 → checkPattern8 i = true :=
  replay_split patterns864_880 patterns880_896

private theorem patterns768_832 : ∀ i, 768 ≤ i → i < 832 → checkPattern8 i = true :=
  replay_split patterns768_800 patterns800_832

private theorem patterns832_896 : ∀ i, 832 ≤ i → i < 896 → checkPattern8 i = true :=
  replay_split patterns832_864 patterns864_896

private theorem patterns768_896 : ∀ i, 768 ≤ i → i < 896 → checkPattern8 i = true :=
  replay_split patterns768_832 patterns832_896

theorem patterns0768_checked (i : Nat) (hl : 768 ≤ i) (hu : i < 896) :
    checkPattern8 i = true :=
  patterns768_896 i hl hu

-- The utility header contains fully qualified declaration addresses.
set_option linter.style.longLine.maxLineLength 206

end D5.S3.Combinatorics.Graph.Coloring.YoshidaNine
