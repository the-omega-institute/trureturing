/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEight/ECXo/Patterns00
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEight/ECXo/Checked.catalogWitness_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEight/ECXo/Patterns00.PatternsRange0To18
   digest: Replay a range of distinct chain patterns for ECXo. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEight.ECXo.Data

/-! Replay a range of distinct chain patterns for ECXo. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEight.ECXo

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness YoshidaChainProjection

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option exponentiation.threshold 8192

private theorem PatternsBlock0 : ∀ i, 0 ≤ i → i < 9 → checkPatternAt i = true :=
  checkBlock_sound (start := 0) (count := 9) rfl

private theorem PatternsBlock9 : ∀ i, 9 ≤ i → i < 18 → checkPatternAt i = true :=
  checkBlock_sound (start := 9) (count := 9) rfl

private theorem PatternsBlock18 : ∀ i, 18 ≤ i → i < 27 → checkPatternAt i = true :=
  checkBlock_sound (start := 18) (count := 9) rfl

private theorem PatternsBlock27 : ∀ i, 27 ≤ i → i < 36 → checkPatternAt i = true :=
  checkBlock_sound (start := 27) (count := 9) rfl

private theorem PatternsBlock36 : ∀ i, 36 ≤ i → i < 45 → checkPatternAt i = true :=
  checkBlock_sound (start := 36) (count := 9) rfl

private theorem PatternsBlock45 : ∀ i, 45 ≤ i → i < 54 → checkPatternAt i = true :=
  checkBlock_sound (start := 45) (count := 9) rfl

private theorem PatternsBlock54 : ∀ i, 54 ≤ i → i < 63 → checkPatternAt i = true :=
  checkBlock_sound (start := 54) (count := 9) rfl

private theorem PatternsBlock63 : ∀ i, 63 ≤ i → i < 72 → checkPatternAt i = true :=
  checkBlock_sound (start := 63) (count := 9) rfl

private theorem PatternsBlock72 : ∀ i, 72 ≤ i → i < 81 → checkPatternAt i = true :=
  checkBlock_sound (start := 72) (count := 9) rfl

private theorem PatternsBlock81 : ∀ i, 81 ≤ i → i < 90 → checkPatternAt i = true :=
  checkBlock_sound (start := 81) (count := 9) rfl

private theorem PatternsBlock90 : ∀ i, 90 ≤ i → i < 99 → checkPatternAt i = true :=
  checkBlock_sound (start := 90) (count := 9) rfl

private theorem PatternsBlock99 : ∀ i, 99 ≤ i → i < 108 → checkPatternAt i = true :=
  checkBlock_sound (start := 99) (count := 9) rfl

private theorem PatternsBlock108 : ∀ i, 108 ≤ i → i < 117 → checkPatternAt i = true :=
  checkBlock_sound (start := 108) (count := 9) rfl

private theorem PatternsBlock117 : ∀ i, 117 ≤ i → i < 126 → checkPatternAt i = true :=
  checkBlock_sound (start := 117) (count := 9) rfl

private theorem PatternsBlock126 : ∀ i, 126 ≤ i → i < 135 → checkPatternAt i = true :=
  checkBlock_sound (start := 126) (count := 9) rfl

private theorem PatternsBlock135 : ∀ i, 135 ≤ i → i < 144 → checkPatternAt i = true :=
  checkBlock_sound (start := 135) (count := 9) rfl

private theorem PatternsBlock144 : ∀ i, 144 ≤ i → i < 153 → checkPatternAt i = true :=
  checkBlock_sound (start := 144) (count := 9) rfl

private theorem PatternsBlock153 : ∀ i, 153 ≤ i → i < 162 → checkPatternAt i = true :=
  checkBlock_sound (start := 153) (count := 9) rfl

private theorem PatternsBlock162 : ∀ i, 162 ≤ i → i < 171 → checkPatternAt i = true :=
  checkBlock_sound (start := 162) (count := 9) rfl

private theorem PatternsBlock171 : ∀ i, 171 ≤ i → i < 180 → checkPatternAt i = true :=
  checkBlock_sound (start := 171) (count := 9) rfl

private theorem PatternsBlock180 : ∀ i, 180 ≤ i → i < 189 → checkPatternAt i = true :=
  checkBlock_sound (start := 180) (count := 9) rfl

private theorem PatternsBlock189 : ∀ i, 189 ≤ i → i < 198 → checkPatternAt i = true :=
  checkBlock_sound (start := 189) (count := 9) rfl

private theorem PatternsBlock198 : ∀ i, 198 ≤ i → i < 207 → checkPatternAt i = true :=
  checkBlock_sound (start := 198) (count := 9) rfl

private theorem PatternsBlock207 : ∀ i, 207 ≤ i → i < 216 → checkPatternAt i = true :=
  checkBlock_sound (start := 207) (count := 9) rfl

private theorem PatternsBlock216 : ∀ i, 216 ≤ i → i < 225 → checkPatternAt i = true :=
  checkBlock_sound (start := 216) (count := 9) rfl

private theorem PatternsBlock225 : ∀ i, 225 ≤ i → i < 234 → checkPatternAt i = true :=
  checkBlock_sound (start := 225) (count := 9) rfl

private theorem PatternsBlock234 : ∀ i, 234 ≤ i → i < 243 → checkPatternAt i = true :=
  checkBlock_sound (start := 234) (count := 9) rfl

private theorem PatternsBlock243 : ∀ i, 243 ≤ i → i < 252 → checkPatternAt i = true :=
  checkBlock_sound (start := 243) (count := 9) rfl

private theorem PatternsBlock252 : ∀ i, 252 ≤ i → i < 261 → checkPatternAt i = true :=
  checkBlock_sound (start := 252) (count := 9) rfl

private theorem PatternsBlock261 : ∀ i, 261 ≤ i → i < 270 → checkPatternAt i = true :=
  checkBlock_sound (start := 261) (count := 9) rfl

private theorem PatternsBlock270 : ∀ i, 270 ≤ i → i < 279 → checkPatternAt i = true :=
  checkBlock_sound (start := 270) (count := 9) rfl

private theorem PatternsBlock279 : ∀ i, 279 ≤ i → i < 288 → checkPatternAt i = true :=
  checkBlock_sound (start := 279) (count := 9) rfl

theorem PatternsRange0To18 : ∀ i, 0 ≤ i → i < 18 → checkPatternAt i = true :=
  replay_split PatternsBlock0 PatternsBlock9

theorem PatternsRange18To36 : ∀ i, 18 ≤ i → i < 36 → checkPatternAt i = true :=
  replay_split PatternsBlock18 PatternsBlock27

theorem PatternsRange0To36 : ∀ i, 0 ≤ i → i < 36 → checkPatternAt i = true :=
  replay_split PatternsRange0To18 PatternsRange18To36

theorem PatternsRange36To54 : ∀ i, 36 ≤ i → i < 54 → checkPatternAt i = true :=
  replay_split PatternsBlock36 PatternsBlock45

theorem PatternsRange54To72 : ∀ i, 54 ≤ i → i < 72 → checkPatternAt i = true :=
  replay_split PatternsBlock54 PatternsBlock63

theorem PatternsRange36To72 : ∀ i, 36 ≤ i → i < 72 → checkPatternAt i = true :=
  replay_split PatternsRange36To54 PatternsRange54To72

theorem PatternsRange0To72 : ∀ i, 0 ≤ i → i < 72 → checkPatternAt i = true :=
  replay_split PatternsRange0To36 PatternsRange36To72

theorem PatternsRange72To90 : ∀ i, 72 ≤ i → i < 90 → checkPatternAt i = true :=
  replay_split PatternsBlock72 PatternsBlock81

theorem PatternsRange90To108 : ∀ i, 90 ≤ i → i < 108 → checkPatternAt i = true :=
  replay_split PatternsBlock90 PatternsBlock99

theorem PatternsRange72To108 : ∀ i, 72 ≤ i → i < 108 → checkPatternAt i = true :=
  replay_split PatternsRange72To90 PatternsRange90To108

theorem PatternsRange108To126 : ∀ i, 108 ≤ i → i < 126 → checkPatternAt i = true :=
  replay_split PatternsBlock108 PatternsBlock117

theorem PatternsRange126To144 : ∀ i, 126 ≤ i → i < 144 → checkPatternAt i = true :=
  replay_split PatternsBlock126 PatternsBlock135

theorem PatternsRange108To144 : ∀ i, 108 ≤ i → i < 144 → checkPatternAt i = true :=
  replay_split PatternsRange108To126 PatternsRange126To144

theorem PatternsRange72To144 : ∀ i, 72 ≤ i → i < 144 → checkPatternAt i = true :=
  replay_split PatternsRange72To108 PatternsRange108To144

theorem PatternsRange0To144 : ∀ i, 0 ≤ i → i < 144 → checkPatternAt i = true :=
  replay_split PatternsRange0To72 PatternsRange72To144

theorem PatternsRange144To162 : ∀ i, 144 ≤ i → i < 162 → checkPatternAt i = true :=
  replay_split PatternsBlock144 PatternsBlock153

theorem PatternsRange162To180 : ∀ i, 162 ≤ i → i < 180 → checkPatternAt i = true :=
  replay_split PatternsBlock162 PatternsBlock171

theorem PatternsRange144To180 : ∀ i, 144 ≤ i → i < 180 → checkPatternAt i = true :=
  replay_split PatternsRange144To162 PatternsRange162To180

theorem PatternsRange180To198 : ∀ i, 180 ≤ i → i < 198 → checkPatternAt i = true :=
  replay_split PatternsBlock180 PatternsBlock189

theorem PatternsRange198To216 : ∀ i, 198 ≤ i → i < 216 → checkPatternAt i = true :=
  replay_split PatternsBlock198 PatternsBlock207

theorem PatternsRange180To216 : ∀ i, 180 ≤ i → i < 216 → checkPatternAt i = true :=
  replay_split PatternsRange180To198 PatternsRange198To216

theorem PatternsRange144To216 : ∀ i, 144 ≤ i → i < 216 → checkPatternAt i = true :=
  replay_split PatternsRange144To180 PatternsRange180To216

theorem PatternsRange216To234 : ∀ i, 216 ≤ i → i < 234 → checkPatternAt i = true :=
  replay_split PatternsBlock216 PatternsBlock225

theorem PatternsRange234To252 : ∀ i, 234 ≤ i → i < 252 → checkPatternAt i = true :=
  replay_split PatternsBlock234 PatternsBlock243

theorem PatternsRange216To252 : ∀ i, 216 ≤ i → i < 252 → checkPatternAt i = true :=
  replay_split PatternsRange216To234 PatternsRange234To252

theorem PatternsRange252To270 : ∀ i, 252 ≤ i → i < 270 → checkPatternAt i = true :=
  replay_split PatternsBlock252 PatternsBlock261

theorem PatternsRange270To288 : ∀ i, 270 ≤ i → i < 288 → checkPatternAt i = true :=
  replay_split PatternsBlock270 PatternsBlock279

theorem PatternsRange252To288 : ∀ i, 252 ≤ i → i < 288 → checkPatternAt i = true :=
  replay_split PatternsRange252To270 PatternsRange270To288

theorem PatternsRange216To288 : ∀ i, 216 ≤ i → i < 288 → checkPatternAt i = true :=
  replay_split PatternsRange216To252 PatternsRange252To288

theorem PatternsRange144To288 : ∀ i, 144 ≤ i → i < 288 → checkPatternAt i = true :=
  replay_split PatternsRange144To216 PatternsRange216To288

theorem PatternsShard0 : ∀ i, 0 ≤ i → i < 288 → checkPatternAt i = true :=
  replay_split PatternsRange0To144 PatternsRange144To288

-- The utility header contains fully qualified declaration addresses.
set_option linter.style.longLine.maxLineLength 217

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEight.ECXo
