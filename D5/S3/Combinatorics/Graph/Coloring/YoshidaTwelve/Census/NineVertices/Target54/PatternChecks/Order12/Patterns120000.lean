/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/PatternChecks/Order12/Patterns120000
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/Patterns.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/PatternChecks/Order12/Patterns120000.checked0_16
   digest: Check a block of order-12 chain patterns. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Data

/-! Check a block of order-12 chain patterns. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Patterns120000

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked0_8 : ∀ i, 0 ≤ i → i < 8 →
    checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 0) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8_16 : ∀ i, 8 ≤ i → i < 16 →
    checkPatternAt edges 12 (table.read 12 i) = true :=
  checkBlock_sound (start := 8) (count := 8) rfl

theorem checked0_16 (i : Nat) (hi : i < 16) :
    checkPatternAt edges 12 (table.read 12 i) = true :=
  replay_split checked0_8 checked8_16 i (Nat.zero_le i) hi

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Patterns120000
