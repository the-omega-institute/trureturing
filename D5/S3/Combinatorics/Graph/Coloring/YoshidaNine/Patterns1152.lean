/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Patterns1152
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/FiniteCoverage.ordinaryRows; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Patterns1152.patterns1152_checked
   digest: Replay a block of projected chain checks at the order-nine threshold. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.WitnessData

/-! Replay a block of projected chain checks at the order-nine threshold. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaNine

open YoshidaCycleProbe
set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option exponentiation.threshold 16384

private theorem patterns1152_1160 : ∀ i, 1152 ≤ i → i < 1160 → checkPattern8 i = true :=
  checkBlock_sound (start := 1152) (count := 8) rfl

private theorem patterns1160_1168 : ∀ i, 1160 ≤ i → i < 1168 → checkPattern8 i = true :=
  checkBlock_sound (start := 1160) (count := 8) rfl

private theorem patterns1168_1176 : ∀ i, 1168 ≤ i → i < 1176 → checkPattern8 i = true :=
  checkBlock_sound (start := 1168) (count := 8) rfl

private theorem patterns1176_1184 : ∀ i, 1176 ≤ i → i < 1184 → checkPattern8 i = true :=
  checkBlock_sound (start := 1176) (count := 8) rfl

private theorem patterns1184_1192 : ∀ i, 1184 ≤ i → i < 1192 → checkPattern8 i = true :=
  checkBlock_sound (start := 1184) (count := 8) rfl

private theorem patterns1192_1200 : ∀ i, 1192 ≤ i → i < 1200 → checkPattern8 i = true :=
  checkBlock_sound (start := 1192) (count := 8) rfl

private theorem patterns1200_1208 : ∀ i, 1200 ≤ i → i < 1208 → checkPattern8 i = true :=
  checkBlock_sound (start := 1200) (count := 8) rfl

private theorem patterns1208_1216 : ∀ i, 1208 ≤ i → i < 1216 → checkPattern8 i = true :=
  checkBlock_sound (start := 1208) (count := 8) rfl

private theorem patterns1152_1168 : ∀ i, 1152 ≤ i → i < 1168 → checkPattern8 i = true :=
  replay_split patterns1152_1160 patterns1160_1168

private theorem patterns1168_1184 : ∀ i, 1168 ≤ i → i < 1184 → checkPattern8 i = true :=
  replay_split patterns1168_1176 patterns1176_1184

private theorem patterns1184_1200 : ∀ i, 1184 ≤ i → i < 1200 → checkPattern8 i = true :=
  replay_split patterns1184_1192 patterns1192_1200

private theorem patterns1200_1216 : ∀ i, 1200 ≤ i → i < 1216 → checkPattern8 i = true :=
  replay_split patterns1200_1208 patterns1208_1216

private theorem patterns1152_1184 : ∀ i, 1152 ≤ i → i < 1184 → checkPattern8 i = true :=
  replay_split patterns1152_1168 patterns1168_1184

private theorem patterns1184_1216 : ∀ i, 1184 ≤ i → i < 1216 → checkPattern8 i = true :=
  replay_split patterns1184_1200 patterns1200_1216

private theorem patterns1152_1216 : ∀ i, 1152 ≤ i → i < 1216 → checkPattern8 i = true :=
  replay_split patterns1152_1184 patterns1184_1216

theorem patterns1152_checked (i : Nat) (hl : 1152 ≤ i) (hu : i < 1216) :
    checkPattern8 i = true :=
  patterns1152_1216 i hl hu

-- The utility header contains fully qualified declaration addresses.
set_option linter.style.longLine.maxLineLength 206

end D5.S3.Combinatorics.Graph.Coloring.YoshidaNine
