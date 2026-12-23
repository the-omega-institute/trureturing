/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Patterns1024
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/FiniteCoverage.ordinaryRows; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Patterns1024.patterns1024_checked
   digest: Replay a block of projected chain checks at the order-nine threshold. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.WitnessData

/-! Replay a block of projected chain checks at the order-nine threshold. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaNine

open YoshidaCycleProbe
set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option exponentiation.threshold 16384

private theorem patterns1024_1032 : ∀ i, 1024 ≤ i → i < 1032 → checkPattern8 i = true :=
  checkBlock_sound (start := 1024) (count := 8) rfl

private theorem patterns1032_1040 : ∀ i, 1032 ≤ i → i < 1040 → checkPattern8 i = true :=
  checkBlock_sound (start := 1032) (count := 8) rfl

private theorem patterns1040_1048 : ∀ i, 1040 ≤ i → i < 1048 → checkPattern8 i = true :=
  checkBlock_sound (start := 1040) (count := 8) rfl

private theorem patterns1048_1056 : ∀ i, 1048 ≤ i → i < 1056 → checkPattern8 i = true :=
  checkBlock_sound (start := 1048) (count := 8) rfl

private theorem patterns1056_1064 : ∀ i, 1056 ≤ i → i < 1064 → checkPattern8 i = true :=
  checkBlock_sound (start := 1056) (count := 8) rfl

private theorem patterns1064_1072 : ∀ i, 1064 ≤ i → i < 1072 → checkPattern8 i = true :=
  checkBlock_sound (start := 1064) (count := 8) rfl

private theorem patterns1072_1080 : ∀ i, 1072 ≤ i → i < 1080 → checkPattern8 i = true :=
  checkBlock_sound (start := 1072) (count := 8) rfl

private theorem patterns1080_1088 : ∀ i, 1080 ≤ i → i < 1088 → checkPattern8 i = true :=
  checkBlock_sound (start := 1080) (count := 8) rfl

private theorem patterns1088_1096 : ∀ i, 1088 ≤ i → i < 1096 → checkPattern8 i = true :=
  checkBlock_sound (start := 1088) (count := 8) rfl

private theorem patterns1096_1104 : ∀ i, 1096 ≤ i → i < 1104 → checkPattern8 i = true :=
  checkBlock_sound (start := 1096) (count := 8) rfl

private theorem patterns1104_1112 : ∀ i, 1104 ≤ i → i < 1112 → checkPattern8 i = true :=
  checkBlock_sound (start := 1104) (count := 8) rfl

private theorem patterns1112_1120 : ∀ i, 1112 ≤ i → i < 1120 → checkPattern8 i = true :=
  checkBlock_sound (start := 1112) (count := 8) rfl

private theorem patterns1120_1128 : ∀ i, 1120 ≤ i → i < 1128 → checkPattern8 i = true :=
  checkBlock_sound (start := 1120) (count := 8) rfl

private theorem patterns1128_1136 : ∀ i, 1128 ≤ i → i < 1136 → checkPattern8 i = true :=
  checkBlock_sound (start := 1128) (count := 8) rfl

private theorem patterns1136_1144 : ∀ i, 1136 ≤ i → i < 1144 → checkPattern8 i = true :=
  checkBlock_sound (start := 1136) (count := 8) rfl

private theorem patterns1144_1152 : ∀ i, 1144 ≤ i → i < 1152 → checkPattern8 i = true :=
  checkBlock_sound (start := 1144) (count := 8) rfl

private theorem patterns1024_1040 : ∀ i, 1024 ≤ i → i < 1040 → checkPattern8 i = true :=
  replay_split patterns1024_1032 patterns1032_1040

private theorem patterns1040_1056 : ∀ i, 1040 ≤ i → i < 1056 → checkPattern8 i = true :=
  replay_split patterns1040_1048 patterns1048_1056

private theorem patterns1056_1072 : ∀ i, 1056 ≤ i → i < 1072 → checkPattern8 i = true :=
  replay_split patterns1056_1064 patterns1064_1072

private theorem patterns1072_1088 : ∀ i, 1072 ≤ i → i < 1088 → checkPattern8 i = true :=
  replay_split patterns1072_1080 patterns1080_1088

private theorem patterns1088_1104 : ∀ i, 1088 ≤ i → i < 1104 → checkPattern8 i = true :=
  replay_split patterns1088_1096 patterns1096_1104

private theorem patterns1104_1120 : ∀ i, 1104 ≤ i → i < 1120 → checkPattern8 i = true :=
  replay_split patterns1104_1112 patterns1112_1120

private theorem patterns1120_1136 : ∀ i, 1120 ≤ i → i < 1136 → checkPattern8 i = true :=
  replay_split patterns1120_1128 patterns1128_1136

private theorem patterns1136_1152 : ∀ i, 1136 ≤ i → i < 1152 → checkPattern8 i = true :=
  replay_split patterns1136_1144 patterns1144_1152

private theorem patterns1024_1056 : ∀ i, 1024 ≤ i → i < 1056 → checkPattern8 i = true :=
  replay_split patterns1024_1040 patterns1040_1056

private theorem patterns1056_1088 : ∀ i, 1056 ≤ i → i < 1088 → checkPattern8 i = true :=
  replay_split patterns1056_1072 patterns1072_1088

private theorem patterns1088_1120 : ∀ i, 1088 ≤ i → i < 1120 → checkPattern8 i = true :=
  replay_split patterns1088_1104 patterns1104_1120

private theorem patterns1120_1152 : ∀ i, 1120 ≤ i → i < 1152 → checkPattern8 i = true :=
  replay_split patterns1120_1136 patterns1136_1152

private theorem patterns1024_1088 : ∀ i, 1024 ≤ i → i < 1088 → checkPattern8 i = true :=
  replay_split patterns1024_1056 patterns1056_1088

private theorem patterns1088_1152 : ∀ i, 1088 ≤ i → i < 1152 → checkPattern8 i = true :=
  replay_split patterns1088_1120 patterns1120_1152

private theorem patterns1024_1152 : ∀ i, 1024 ≤ i → i < 1152 → checkPattern8 i = true :=
  replay_split patterns1024_1088 patterns1088_1152

theorem patterns1024_checked (i : Nat) (hl : 1024 ≤ i) (hu : i < 1152) :
    checkPattern8 i = true :=
  patterns1024_1152 i hl hu

-- The utility header contains fully qualified declaration addresses.
set_option linter.style.longLine.maxLineLength 206

end D5.S3.Combinatorics.Graph.Coloring.YoshidaNine
