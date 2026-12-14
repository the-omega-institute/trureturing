/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/PatternChecks/Order11/Patterns110256
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/Patterns.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/PatternChecks/Order11/Patterns110256.checked256_293
   digest: Check a block of order-11 chain patterns. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Data

/-! Check a block of order-11 chain patterns. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Patterns110256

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

private theorem checked256_272 : ∀ i, 256 ≤ i → i < 272 →
    checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked256_264 checked264_272

set_option maxHeartbeats 2000000 in
private theorem checked272_280 : ∀ i, 272 ≤ i → i < 280 →
    checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 272) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked280_288 : ∀ i, 280 ≤ i → i < 288 →
    checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 280) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked288_293 : ∀ i, 288 ≤ i → i < 293 →
    checkPatternAt edges 11 (table.read 11 i) = true :=
  checkBlock_sound (start := 288) (count := 5) rfl

private theorem checked280_293 : ∀ i, 280 ≤ i → i < 293 →
    checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked280_288 checked288_293

private theorem checked272_293 : ∀ i, 272 ≤ i → i < 293 →
    checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked272_280 checked280_293

theorem checked256_293 : ∀ i, 256 ≤ i → i < 293 →
    checkPatternAt edges 11 (table.read 11 i) = true :=
  replay_split checked256_272 checked272_293

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Patterns110256
