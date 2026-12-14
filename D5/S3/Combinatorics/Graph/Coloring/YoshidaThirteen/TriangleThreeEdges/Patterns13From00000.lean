/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Patterns13From00000
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Patterns.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen
   digest: Check order-13 chain patterns at indices 0 through 31. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Patterns13From00000

open YoshidaCycleProbe YoshidaTargetRamsey YoshidaSeven.ChainWitness
open YoshidaEleven

namespace Part00000

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked0_8 : ∀ i, 0 ≤ i → i < 8 → checkPatternAt edges 13 (table.read 13 i) = true :=
  checkBlock_sound (start := 0) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked8_16 : ∀ i, 8 ≤ i → i < 16 → checkPatternAt edges 13 (table.read 13 i) = true :=
  checkBlock_sound (start := 8) (count := 8) (by decide +kernel)

private theorem checked0_16 : ∀ i, 0 ≤ i → i < 16 → checkPatternAt edges 13 (table.read 13 i) = true :=
  replay_split checked0_8 checked8_16

set_option maxHeartbeats 2000000 in
private theorem checked16_24 : ∀ i, 16 ≤ i → i < 24 → checkPatternAt edges 13 (table.read 13 i) = true :=
  checkBlock_sound (start := 16) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked24_32 : ∀ i, 24 ≤ i → i < 32 → checkPatternAt edges 13 (table.read 13 i) = true :=
  checkBlock_sound (start := 24) (count := 8) (by decide +kernel)

private theorem checked16_32 : ∀ i, 16 ≤ i → i < 32 → checkPatternAt edges 13 (table.read 13 i) = true :=
  replay_split checked16_24 checked24_32

private theorem checked0_32 : ∀ i, 0 ≤ i → i < 32 → checkPatternAt edges 13 (table.read 13 i) = true :=
  replay_split checked0_16 checked16_32

end Part00000

theorem checked (i : Nat) (lo : 0 ≤ i) (hi : i < 32) :
    checkPatternAt edges 13 (table.read 13 i) = true :=
  Part00000.checked0_32 i lo hi

end D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Patterns13From00000
