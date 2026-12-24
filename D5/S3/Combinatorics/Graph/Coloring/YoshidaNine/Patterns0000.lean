/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Patterns0000
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/FiniteCoverage.ordinaryRows; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Patterns0000.patterns0000_checked
   digest: Replay a block of projected chain checks at the order-nine threshold. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.WitnessData

/-! Replay a block of projected chain checks at the order-nine threshold. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaNine

open YoshidaCycleProbe
set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option exponentiation.threshold 16384

private theorem patterns0_8 : ∀ i, 0 ≤ i → i < 8 → checkPattern8 i = true :=
  checkBlock_sound (start := 0) (count := 8) rfl

private theorem patterns8_16 : ∀ i, 8 ≤ i → i < 16 → checkPattern8 i = true :=
  checkBlock_sound (start := 8) (count := 8) rfl

private theorem patterns16_24 : ∀ i, 16 ≤ i → i < 24 → checkPattern8 i = true :=
  checkBlock_sound (start := 16) (count := 8) rfl

private theorem patterns24_32 : ∀ i, 24 ≤ i → i < 32 → checkPattern8 i = true :=
  checkBlock_sound (start := 24) (count := 8) rfl

private theorem patterns32_40 : ∀ i, 32 ≤ i → i < 40 → checkPattern8 i = true :=
  checkBlock_sound (start := 32) (count := 8) rfl

private theorem patterns40_48 : ∀ i, 40 ≤ i → i < 48 → checkPattern8 i = true :=
  checkBlock_sound (start := 40) (count := 8) rfl

private theorem patterns48_56 : ∀ i, 48 ≤ i → i < 56 → checkPattern8 i = true :=
  checkBlock_sound (start := 48) (count := 8) rfl

private theorem patterns56_64 : ∀ i, 56 ≤ i → i < 64 → checkPattern8 i = true :=
  checkBlock_sound (start := 56) (count := 8) rfl

private theorem patterns64_72 : ∀ i, 64 ≤ i → i < 72 → checkPattern8 i = true :=
  checkBlock_sound (start := 64) (count := 8) rfl

private theorem patterns72_80 : ∀ i, 72 ≤ i → i < 80 → checkPattern8 i = true :=
  checkBlock_sound (start := 72) (count := 8) rfl

private theorem patterns80_88 : ∀ i, 80 ≤ i → i < 88 → checkPattern8 i = true :=
  checkBlock_sound (start := 80) (count := 8) rfl

private theorem patterns88_96 : ∀ i, 88 ≤ i → i < 96 → checkPattern8 i = true :=
  checkBlock_sound (start := 88) (count := 8) rfl

private theorem patterns96_104 : ∀ i, 96 ≤ i → i < 104 → checkPattern8 i = true :=
  checkBlock_sound (start := 96) (count := 8) rfl

private theorem patterns104_112 : ∀ i, 104 ≤ i → i < 112 → checkPattern8 i = true :=
  checkBlock_sound (start := 104) (count := 8) rfl

private theorem patterns112_120 : ∀ i, 112 ≤ i → i < 120 → checkPattern8 i = true :=
  checkBlock_sound (start := 112) (count := 8) rfl

private theorem patterns120_128 : ∀ i, 120 ≤ i → i < 128 → checkPattern8 i = true :=
  checkBlock_sound (start := 120) (count := 8) rfl

private theorem patterns0_16 : ∀ i, 0 ≤ i → i < 16 → checkPattern8 i = true :=
  replay_split patterns0_8 patterns8_16

private theorem patterns16_32 : ∀ i, 16 ≤ i → i < 32 → checkPattern8 i = true :=
  replay_split patterns16_24 patterns24_32

private theorem patterns32_48 : ∀ i, 32 ≤ i → i < 48 → checkPattern8 i = true :=
  replay_split patterns32_40 patterns40_48

private theorem patterns48_64 : ∀ i, 48 ≤ i → i < 64 → checkPattern8 i = true :=
  replay_split patterns48_56 patterns56_64

private theorem patterns64_80 : ∀ i, 64 ≤ i → i < 80 → checkPattern8 i = true :=
  replay_split patterns64_72 patterns72_80

private theorem patterns80_96 : ∀ i, 80 ≤ i → i < 96 → checkPattern8 i = true :=
  replay_split patterns80_88 patterns88_96

private theorem patterns96_112 : ∀ i, 96 ≤ i → i < 112 → checkPattern8 i = true :=
  replay_split patterns96_104 patterns104_112

private theorem patterns112_128 : ∀ i, 112 ≤ i → i < 128 → checkPattern8 i = true :=
  replay_split patterns112_120 patterns120_128

private theorem patterns0_32 : ∀ i, 0 ≤ i → i < 32 → checkPattern8 i = true :=
  replay_split patterns0_16 patterns16_32

private theorem patterns32_64 : ∀ i, 32 ≤ i → i < 64 → checkPattern8 i = true :=
  replay_split patterns32_48 patterns48_64

private theorem patterns64_96 : ∀ i, 64 ≤ i → i < 96 → checkPattern8 i = true :=
  replay_split patterns64_80 patterns80_96

private theorem patterns96_128 : ∀ i, 96 ≤ i → i < 128 → checkPattern8 i = true :=
  replay_split patterns96_112 patterns112_128

private theorem patterns0_64 : ∀ i, 0 ≤ i → i < 64 → checkPattern8 i = true :=
  replay_split patterns0_32 patterns32_64

private theorem patterns64_128 : ∀ i, 64 ≤ i → i < 128 → checkPattern8 i = true :=
  replay_split patterns64_96 patterns96_128

private theorem patterns0_128 : ∀ i, 0 ≤ i → i < 128 → checkPattern8 i = true :=
  replay_split patterns0_64 patterns64_128

theorem patterns0000_checked (i : Nat) (hl : 0 ≤ i) (hu : i < 128) :
    checkPattern8 i = true :=
  patterns0_128 i hl hu

-- The utility header contains fully qualified declaration addresses.
set_option linter.style.longLine.maxLineLength 206

end D5.S3.Combinatorics.Graph.Coloring.YoshidaNine
