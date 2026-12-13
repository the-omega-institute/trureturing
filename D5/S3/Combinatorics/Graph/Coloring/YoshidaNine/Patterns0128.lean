/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Patterns0128
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/FiniteCoverage.ordinaryRows; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Patterns0128.patterns0128_checked
   digest: Replay a block of projected chain checks at the order-nine threshold. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.WitnessData

/-! Replay a block of projected chain checks at the order-nine threshold. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaNine

open YoshidaCycleProbe
set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option exponentiation.threshold 16384

private theorem patterns128_136 : ∀ i, 128 ≤ i → i < 136 → checkPattern8 i = true :=
  checkBlock_sound (start := 128) (count := 8) rfl

private theorem patterns136_144 : ∀ i, 136 ≤ i → i < 144 → checkPattern8 i = true :=
  checkBlock_sound (start := 136) (count := 8) rfl

private theorem patterns144_152 : ∀ i, 144 ≤ i → i < 152 → checkPattern8 i = true :=
  checkBlock_sound (start := 144) (count := 8) rfl

private theorem patterns152_160 : ∀ i, 152 ≤ i → i < 160 → checkPattern8 i = true :=
  checkBlock_sound (start := 152) (count := 8) rfl

private theorem patterns160_168 : ∀ i, 160 ≤ i → i < 168 → checkPattern8 i = true :=
  checkBlock_sound (start := 160) (count := 8) rfl

private theorem patterns168_176 : ∀ i, 168 ≤ i → i < 176 → checkPattern8 i = true :=
  checkBlock_sound (start := 168) (count := 8) rfl

private theorem patterns176_184 : ∀ i, 176 ≤ i → i < 184 → checkPattern8 i = true :=
  checkBlock_sound (start := 176) (count := 8) rfl

private theorem patterns184_192 : ∀ i, 184 ≤ i → i < 192 → checkPattern8 i = true :=
  checkBlock_sound (start := 184) (count := 8) rfl

private theorem patterns192_200 : ∀ i, 192 ≤ i → i < 200 → checkPattern8 i = true :=
  checkBlock_sound (start := 192) (count := 8) rfl

private theorem patterns200_208 : ∀ i, 200 ≤ i → i < 208 → checkPattern8 i = true :=
  checkBlock_sound (start := 200) (count := 8) rfl

private theorem patterns208_216 : ∀ i, 208 ≤ i → i < 216 → checkPattern8 i = true :=
  checkBlock_sound (start := 208) (count := 8) rfl

private theorem patterns216_224 : ∀ i, 216 ≤ i → i < 224 → checkPattern8 i = true :=
  checkBlock_sound (start := 216) (count := 8) rfl

private theorem patterns224_232 : ∀ i, 224 ≤ i → i < 232 → checkPattern8 i = true :=
  checkBlock_sound (start := 224) (count := 8) rfl

private theorem patterns232_240 : ∀ i, 232 ≤ i → i < 240 → checkPattern8 i = true :=
  checkBlock_sound (start := 232) (count := 8) rfl

private theorem patterns240_248 : ∀ i, 240 ≤ i → i < 248 → checkPattern8 i = true :=
  checkBlock_sound (start := 240) (count := 8) rfl

private theorem patterns248_256 : ∀ i, 248 ≤ i → i < 256 → checkPattern8 i = true :=
  checkBlock_sound (start := 248) (count := 8) rfl

private theorem patterns128_144 : ∀ i, 128 ≤ i → i < 144 → checkPattern8 i = true :=
  replay_split patterns128_136 patterns136_144

private theorem patterns144_160 : ∀ i, 144 ≤ i → i < 160 → checkPattern8 i = true :=
  replay_split patterns144_152 patterns152_160

private theorem patterns160_176 : ∀ i, 160 ≤ i → i < 176 → checkPattern8 i = true :=
  replay_split patterns160_168 patterns168_176

private theorem patterns176_192 : ∀ i, 176 ≤ i → i < 192 → checkPattern8 i = true :=
  replay_split patterns176_184 patterns184_192

private theorem patterns192_208 : ∀ i, 192 ≤ i → i < 208 → checkPattern8 i = true :=
  replay_split patterns192_200 patterns200_208

private theorem patterns208_224 : ∀ i, 208 ≤ i → i < 224 → checkPattern8 i = true :=
  replay_split patterns208_216 patterns216_224

private theorem patterns224_240 : ∀ i, 224 ≤ i → i < 240 → checkPattern8 i = true :=
  replay_split patterns224_232 patterns232_240

private theorem patterns240_256 : ∀ i, 240 ≤ i → i < 256 → checkPattern8 i = true :=
  replay_split patterns240_248 patterns248_256

private theorem patterns128_160 : ∀ i, 128 ≤ i → i < 160 → checkPattern8 i = true :=
  replay_split patterns128_144 patterns144_160

private theorem patterns160_192 : ∀ i, 160 ≤ i → i < 192 → checkPattern8 i = true :=
  replay_split patterns160_176 patterns176_192

private theorem patterns192_224 : ∀ i, 192 ≤ i → i < 224 → checkPattern8 i = true :=
  replay_split patterns192_208 patterns208_224

private theorem patterns224_256 : ∀ i, 224 ≤ i → i < 256 → checkPattern8 i = true :=
  replay_split patterns224_240 patterns240_256

private theorem patterns128_192 : ∀ i, 128 ≤ i → i < 192 → checkPattern8 i = true :=
  replay_split patterns128_160 patterns160_192

private theorem patterns192_256 : ∀ i, 192 ≤ i → i < 256 → checkPattern8 i = true :=
  replay_split patterns192_224 patterns224_256

private theorem patterns128_256 : ∀ i, 128 ≤ i → i < 256 → checkPattern8 i = true :=
  replay_split patterns128_192 patterns192_256

theorem patterns0128_checked (i : Nat) (hl : 128 ≤ i) (hu : i < 256) :
    checkPattern8 i = true :=
  patterns128_256 i hl hu

-- The utility header contains fully qualified declaration addresses.
set_option linter.style.longLine.maxLineLength 206

end D5.S3.Combinatorics.Graph.Coloring.YoshidaNine
