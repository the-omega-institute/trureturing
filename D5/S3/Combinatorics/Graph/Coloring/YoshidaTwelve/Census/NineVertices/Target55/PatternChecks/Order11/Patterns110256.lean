/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/PatternChecks/Order11/Patterns110256
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/Patterns.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/PatternChecks/Order11/Patterns110256.checked256_312
   digest: Check a block of order-11 chain patterns. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Data

/-! Check a block of order-11 chain patterns. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Patterns110256

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked256_264 : ∀ i, 256 ≤ i → i < 264 →
    checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 256) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked264_272 : ∀ i, 264 ≤ i → i < 272 →
    checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 264) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked272_280 : ∀ i, 272 ≤ i → i < 280 →
    checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 272) (count := 8) rfl

private theorem checked264_280 : ∀ i, 264 ≤ i → i < 280 →
    checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked264_272 checked272_280

private theorem checked256_280 : ∀ i, 256 ≤ i → i < 280 →
    checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked256_264 checked264_280

set_option maxHeartbeats 2000000 in
private theorem checked280_288 : ∀ i, 280 ≤ i → i < 288 →
    checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 280) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked288_296 : ∀ i, 288 ≤ i → i < 296 →
    checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 288) (count := 8) rfl

private theorem checked280_296 : ∀ i, 280 ≤ i → i < 296 →
    checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked280_288 checked288_296

set_option maxHeartbeats 2000000 in
private theorem checked296_304 : ∀ i, 296 ≤ i → i < 304 →
    checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 296) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked304_312 : ∀ i, 304 ≤ i → i < 312 →
    checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 304) (count := 8) rfl

private theorem checked296_312 : ∀ i, 296 ≤ i → i < 312 →
    checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked296_304 checked304_312

private theorem checked280_312 : ∀ i, 280 ≤ i → i < 312 →
    checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked280_296 checked296_312

theorem checked256_312 : ∀ i, 256 ≤ i → i < 312 →
    checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked256_280 checked280_312

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Patterns110256
