/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Exceptions
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/FiniteCoverage.exceptionalRows; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Exceptions.exceptions_checked
   digest: Replay a block of projected chain checks at the order-nine threshold. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.WitnessData

/-! Replay a block of projected chain checks at the order-nine threshold. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaNine

open YoshidaCycleProbe
set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option exponentiation.threshold 16384

private theorem links0_64 : ∀ i, 0 ≤ i → i < 64 → checkExtensionLink i = true :=
  checkBlock_sound (start := 0) (count := 64) rfl

private theorem links64_128 : ∀ i, 64 ≤ i → i < 128 → checkExtensionLink i = true :=
  checkBlock_sound (start := 64) (count := 64) rfl

private theorem links128_192 : ∀ i, 128 ≤ i → i < 192 → checkExtensionLink i = true :=
  checkBlock_sound (start := 128) (count := 64) rfl

private theorem links192_256 : ∀ i, 192 ≤ i → i < 256 → checkExtensionLink i = true :=
  checkBlock_sound (start := 192) (count := 64) rfl

private theorem links0_128 : ∀ i, 0 ≤ i → i < 128 → checkExtensionLink i = true :=
  replay_split links0_64 links64_128

private theorem links128_256 : ∀ i, 128 ≤ i → i < 256 → checkExtensionLink i = true :=
  replay_split links128_192 links192_256

private theorem links0_256 : ∀ i, 0 ≤ i → i < 256 → checkExtensionLink i = true :=
  replay_split links0_128 links128_256

theorem exceptions_checked (i : Nat) (hl : 0 ≤ i) (hu : i < 256) :
    checkExtensionLink i = true :=
  links0_256 i hl hu

-- The utility header contains fully qualified declaration addresses.
set_option linter.style.longLine.maxLineLength 205

end D5.S3.Combinatorics.Graph.Coloring.YoshidaNine
