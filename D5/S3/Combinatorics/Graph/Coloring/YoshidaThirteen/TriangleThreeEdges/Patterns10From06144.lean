/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Patterns10From06144
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Patterns.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen
   digest: Check order-10 chain patterns at indices 6144 through 8191. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Patterns10From06144

open YoshidaCycleProbe YoshidaTargetRamsey YoshidaSeven.ChainWitness
open YoshidaEleven

namespace Part06144

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked6144_6152 : ∀ i, 6144 ≤ i → i < 6152 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6144) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6152_6160 : ∀ i, 6152 ≤ i → i < 6160 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6152) (count := 8) rfl

private theorem checked6144_6160 : ∀ i, 6144 ≤ i → i < 6160 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6144_6152 checked6152_6160

set_option maxHeartbeats 2000000 in
private theorem checked6160_6168 : ∀ i, 6160 ≤ i → i < 6168 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6160) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6168_6176 : ∀ i, 6168 ≤ i → i < 6176 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6168) (count := 8) rfl

private theorem checked6160_6176 : ∀ i, 6160 ≤ i → i < 6176 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6160_6168 checked6168_6176

private theorem checked6144_6176 : ∀ i, 6144 ≤ i → i < 6176 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6144_6160 checked6160_6176

set_option maxHeartbeats 2000000 in
private theorem checked6176_6184 : ∀ i, 6176 ≤ i → i < 6184 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6176) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6184_6192 : ∀ i, 6184 ≤ i → i < 6192 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6184) (count := 8) rfl

private theorem checked6176_6192 : ∀ i, 6176 ≤ i → i < 6192 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6176_6184 checked6184_6192

set_option maxHeartbeats 2000000 in
private theorem checked6192_6200 : ∀ i, 6192 ≤ i → i < 6200 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6192) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6200_6208 : ∀ i, 6200 ≤ i → i < 6208 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6200) (count := 8) rfl

private theorem checked6192_6208 : ∀ i, 6192 ≤ i → i < 6208 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6192_6200 checked6200_6208

private theorem checked6176_6208 : ∀ i, 6176 ≤ i → i < 6208 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6176_6192 checked6192_6208

private theorem checked6144_6208 : ∀ i, 6144 ≤ i → i < 6208 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6144_6176 checked6176_6208

set_option maxHeartbeats 2000000 in
private theorem checked6208_6216 : ∀ i, 6208 ≤ i → i < 6216 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6208) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6216_6224 : ∀ i, 6216 ≤ i → i < 6224 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6216) (count := 8) rfl

private theorem checked6208_6224 : ∀ i, 6208 ≤ i → i < 6224 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6208_6216 checked6216_6224

set_option maxHeartbeats 2000000 in
private theorem checked6224_6232 : ∀ i, 6224 ≤ i → i < 6232 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6224) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6232_6240 : ∀ i, 6232 ≤ i → i < 6240 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6232) (count := 8) rfl

private theorem checked6224_6240 : ∀ i, 6224 ≤ i → i < 6240 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6224_6232 checked6232_6240

private theorem checked6208_6240 : ∀ i, 6208 ≤ i → i < 6240 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6208_6224 checked6224_6240

set_option maxHeartbeats 2000000 in
private theorem checked6240_6248 : ∀ i, 6240 ≤ i → i < 6248 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6240) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6248_6256 : ∀ i, 6248 ≤ i → i < 6256 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6248) (count := 8) rfl

private theorem checked6240_6256 : ∀ i, 6240 ≤ i → i < 6256 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6240_6248 checked6248_6256

set_option maxHeartbeats 2000000 in
private theorem checked6256_6264 : ∀ i, 6256 ≤ i → i < 6264 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6256) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6264_6272 : ∀ i, 6264 ≤ i → i < 6272 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6264) (count := 8) rfl

private theorem checked6256_6272 : ∀ i, 6256 ≤ i → i < 6272 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6256_6264 checked6264_6272

private theorem checked6240_6272 : ∀ i, 6240 ≤ i → i < 6272 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6240_6256 checked6256_6272

private theorem checked6208_6272 : ∀ i, 6208 ≤ i → i < 6272 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6208_6240 checked6240_6272

private theorem checked6144_6272 : ∀ i, 6144 ≤ i → i < 6272 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6144_6208 checked6208_6272

set_option maxHeartbeats 2000000 in
private theorem checked6272_6280 : ∀ i, 6272 ≤ i → i < 6280 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6272) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6280_6288 : ∀ i, 6280 ≤ i → i < 6288 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6280) (count := 8) rfl

private theorem checked6272_6288 : ∀ i, 6272 ≤ i → i < 6288 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6272_6280 checked6280_6288

set_option maxHeartbeats 2000000 in
private theorem checked6288_6296 : ∀ i, 6288 ≤ i → i < 6296 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6288) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6296_6304 : ∀ i, 6296 ≤ i → i < 6304 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6296) (count := 8) rfl

private theorem checked6288_6304 : ∀ i, 6288 ≤ i → i < 6304 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6288_6296 checked6296_6304

private theorem checked6272_6304 : ∀ i, 6272 ≤ i → i < 6304 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6272_6288 checked6288_6304

set_option maxHeartbeats 2000000 in
private theorem checked6304_6312 : ∀ i, 6304 ≤ i → i < 6312 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6304) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6312_6320 : ∀ i, 6312 ≤ i → i < 6320 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6312) (count := 8) rfl

private theorem checked6304_6320 : ∀ i, 6304 ≤ i → i < 6320 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6304_6312 checked6312_6320

set_option maxHeartbeats 2000000 in
private theorem checked6320_6328 : ∀ i, 6320 ≤ i → i < 6328 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6320) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6328_6336 : ∀ i, 6328 ≤ i → i < 6336 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6328) (count := 8) rfl

private theorem checked6320_6336 : ∀ i, 6320 ≤ i → i < 6336 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6320_6328 checked6328_6336

private theorem checked6304_6336 : ∀ i, 6304 ≤ i → i < 6336 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6304_6320 checked6320_6336

private theorem checked6272_6336 : ∀ i, 6272 ≤ i → i < 6336 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6272_6304 checked6304_6336

set_option maxHeartbeats 2000000 in
private theorem checked6336_6344 : ∀ i, 6336 ≤ i → i < 6344 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6336) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6344_6352 : ∀ i, 6344 ≤ i → i < 6352 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6344) (count := 8) rfl

private theorem checked6336_6352 : ∀ i, 6336 ≤ i → i < 6352 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6336_6344 checked6344_6352

set_option maxHeartbeats 2000000 in
private theorem checked6352_6360 : ∀ i, 6352 ≤ i → i < 6360 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6352) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6360_6368 : ∀ i, 6360 ≤ i → i < 6368 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6360) (count := 8) rfl

private theorem checked6352_6368 : ∀ i, 6352 ≤ i → i < 6368 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6352_6360 checked6360_6368

private theorem checked6336_6368 : ∀ i, 6336 ≤ i → i < 6368 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6336_6352 checked6352_6368

set_option maxHeartbeats 2000000 in
private theorem checked6368_6376 : ∀ i, 6368 ≤ i → i < 6376 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6368) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6376_6384 : ∀ i, 6376 ≤ i → i < 6384 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6376) (count := 8) rfl

private theorem checked6368_6384 : ∀ i, 6368 ≤ i → i < 6384 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6368_6376 checked6376_6384

set_option maxHeartbeats 2000000 in
private theorem checked6384_6392 : ∀ i, 6384 ≤ i → i < 6392 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6384) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6392_6400 : ∀ i, 6392 ≤ i → i < 6400 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6392) (count := 8) rfl

private theorem checked6384_6400 : ∀ i, 6384 ≤ i → i < 6400 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6384_6392 checked6392_6400

private theorem checked6368_6400 : ∀ i, 6368 ≤ i → i < 6400 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6368_6384 checked6384_6400

private theorem checked6336_6400 : ∀ i, 6336 ≤ i → i < 6400 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6336_6368 checked6368_6400

private theorem checked6272_6400 : ∀ i, 6272 ≤ i → i < 6400 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6272_6336 checked6336_6400

private theorem checked6144_6400 : ∀ i, 6144 ≤ i → i < 6400 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6144_6272 checked6272_6400

end Part06144

namespace Part06400

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked6400_6408 : ∀ i, 6400 ≤ i → i < 6408 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6400) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6408_6416 : ∀ i, 6408 ≤ i → i < 6416 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6408) (count := 8) rfl

private theorem checked6400_6416 : ∀ i, 6400 ≤ i → i < 6416 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6400_6408 checked6408_6416

set_option maxHeartbeats 2000000 in
private theorem checked6416_6424 : ∀ i, 6416 ≤ i → i < 6424 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6416) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6424_6432 : ∀ i, 6424 ≤ i → i < 6432 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6424) (count := 8) rfl

private theorem checked6416_6432 : ∀ i, 6416 ≤ i → i < 6432 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6416_6424 checked6424_6432

private theorem checked6400_6432 : ∀ i, 6400 ≤ i → i < 6432 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6400_6416 checked6416_6432

set_option maxHeartbeats 2000000 in
private theorem checked6432_6440 : ∀ i, 6432 ≤ i → i < 6440 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6432) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6440_6448 : ∀ i, 6440 ≤ i → i < 6448 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6440) (count := 8) rfl

private theorem checked6432_6448 : ∀ i, 6432 ≤ i → i < 6448 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6432_6440 checked6440_6448

set_option maxHeartbeats 2000000 in
private theorem checked6448_6456 : ∀ i, 6448 ≤ i → i < 6456 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6448) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6456_6464 : ∀ i, 6456 ≤ i → i < 6464 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6456) (count := 8) rfl

private theorem checked6448_6464 : ∀ i, 6448 ≤ i → i < 6464 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6448_6456 checked6456_6464

private theorem checked6432_6464 : ∀ i, 6432 ≤ i → i < 6464 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6432_6448 checked6448_6464

private theorem checked6400_6464 : ∀ i, 6400 ≤ i → i < 6464 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6400_6432 checked6432_6464

set_option maxHeartbeats 2000000 in
private theorem checked6464_6472 : ∀ i, 6464 ≤ i → i < 6472 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6464) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6472_6480 : ∀ i, 6472 ≤ i → i < 6480 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6472) (count := 8) rfl

private theorem checked6464_6480 : ∀ i, 6464 ≤ i → i < 6480 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6464_6472 checked6472_6480

set_option maxHeartbeats 2000000 in
private theorem checked6480_6488 : ∀ i, 6480 ≤ i → i < 6488 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6480) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6488_6496 : ∀ i, 6488 ≤ i → i < 6496 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6488) (count := 8) rfl

private theorem checked6480_6496 : ∀ i, 6480 ≤ i → i < 6496 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6480_6488 checked6488_6496

private theorem checked6464_6496 : ∀ i, 6464 ≤ i → i < 6496 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6464_6480 checked6480_6496

set_option maxHeartbeats 2000000 in
private theorem checked6496_6504 : ∀ i, 6496 ≤ i → i < 6504 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6496) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6504_6512 : ∀ i, 6504 ≤ i → i < 6512 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6504) (count := 8) rfl

private theorem checked6496_6512 : ∀ i, 6496 ≤ i → i < 6512 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6496_6504 checked6504_6512

set_option maxHeartbeats 2000000 in
private theorem checked6512_6520 : ∀ i, 6512 ≤ i → i < 6520 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6512) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6520_6528 : ∀ i, 6520 ≤ i → i < 6528 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6520) (count := 8) rfl

private theorem checked6512_6528 : ∀ i, 6512 ≤ i → i < 6528 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6512_6520 checked6520_6528

private theorem checked6496_6528 : ∀ i, 6496 ≤ i → i < 6528 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6496_6512 checked6512_6528

private theorem checked6464_6528 : ∀ i, 6464 ≤ i → i < 6528 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6464_6496 checked6496_6528

private theorem checked6400_6528 : ∀ i, 6400 ≤ i → i < 6528 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6400_6464 checked6464_6528

set_option maxHeartbeats 2000000 in
private theorem checked6528_6536 : ∀ i, 6528 ≤ i → i < 6536 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6528) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6536_6544 : ∀ i, 6536 ≤ i → i < 6544 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6536) (count := 8) rfl

private theorem checked6528_6544 : ∀ i, 6528 ≤ i → i < 6544 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6528_6536 checked6536_6544

set_option maxHeartbeats 2000000 in
private theorem checked6544_6552 : ∀ i, 6544 ≤ i → i < 6552 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6544) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6552_6560 : ∀ i, 6552 ≤ i → i < 6560 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6552) (count := 8) rfl

private theorem checked6544_6560 : ∀ i, 6544 ≤ i → i < 6560 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6544_6552 checked6552_6560

private theorem checked6528_6560 : ∀ i, 6528 ≤ i → i < 6560 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6528_6544 checked6544_6560

set_option maxHeartbeats 2000000 in
private theorem checked6560_6568 : ∀ i, 6560 ≤ i → i < 6568 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6560) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6568_6576 : ∀ i, 6568 ≤ i → i < 6576 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6568) (count := 8) rfl

private theorem checked6560_6576 : ∀ i, 6560 ≤ i → i < 6576 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6560_6568 checked6568_6576

set_option maxHeartbeats 2000000 in
private theorem checked6576_6584 : ∀ i, 6576 ≤ i → i < 6584 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6576) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6584_6592 : ∀ i, 6584 ≤ i → i < 6592 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6584) (count := 8) rfl

private theorem checked6576_6592 : ∀ i, 6576 ≤ i → i < 6592 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6576_6584 checked6584_6592

private theorem checked6560_6592 : ∀ i, 6560 ≤ i → i < 6592 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6560_6576 checked6576_6592

private theorem checked6528_6592 : ∀ i, 6528 ≤ i → i < 6592 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6528_6560 checked6560_6592

set_option maxHeartbeats 2000000 in
private theorem checked6592_6600 : ∀ i, 6592 ≤ i → i < 6600 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6592) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6600_6608 : ∀ i, 6600 ≤ i → i < 6608 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6600) (count := 8) rfl

private theorem checked6592_6608 : ∀ i, 6592 ≤ i → i < 6608 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6592_6600 checked6600_6608

set_option maxHeartbeats 2000000 in
private theorem checked6608_6616 : ∀ i, 6608 ≤ i → i < 6616 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6608) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6616_6624 : ∀ i, 6616 ≤ i → i < 6624 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6616) (count := 8) rfl

private theorem checked6608_6624 : ∀ i, 6608 ≤ i → i < 6624 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6608_6616 checked6616_6624

private theorem checked6592_6624 : ∀ i, 6592 ≤ i → i < 6624 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6592_6608 checked6608_6624

set_option maxHeartbeats 2000000 in
private theorem checked6624_6632 : ∀ i, 6624 ≤ i → i < 6632 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6624) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6632_6640 : ∀ i, 6632 ≤ i → i < 6640 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6632) (count := 8) rfl

private theorem checked6624_6640 : ∀ i, 6624 ≤ i → i < 6640 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6624_6632 checked6632_6640

set_option maxHeartbeats 2000000 in
private theorem checked6640_6648 : ∀ i, 6640 ≤ i → i < 6648 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6640) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6648_6656 : ∀ i, 6648 ≤ i → i < 6656 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6648) (count := 8) rfl

private theorem checked6640_6656 : ∀ i, 6640 ≤ i → i < 6656 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6640_6648 checked6648_6656

private theorem checked6624_6656 : ∀ i, 6624 ≤ i → i < 6656 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6624_6640 checked6640_6656

private theorem checked6592_6656 : ∀ i, 6592 ≤ i → i < 6656 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6592_6624 checked6624_6656

private theorem checked6528_6656 : ∀ i, 6528 ≤ i → i < 6656 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6528_6592 checked6592_6656

private theorem checked6400_6656 : ∀ i, 6400 ≤ i → i < 6656 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6400_6528 checked6528_6656

end Part06400

namespace Part06656

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked6656_6664 : ∀ i, 6656 ≤ i → i < 6664 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6656) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6664_6672 : ∀ i, 6664 ≤ i → i < 6672 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6664) (count := 8) rfl

private theorem checked6656_6672 : ∀ i, 6656 ≤ i → i < 6672 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6656_6664 checked6664_6672

set_option maxHeartbeats 2000000 in
private theorem checked6672_6680 : ∀ i, 6672 ≤ i → i < 6680 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6672) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6680_6688 : ∀ i, 6680 ≤ i → i < 6688 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6680) (count := 8) rfl

private theorem checked6672_6688 : ∀ i, 6672 ≤ i → i < 6688 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6672_6680 checked6680_6688

private theorem checked6656_6688 : ∀ i, 6656 ≤ i → i < 6688 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6656_6672 checked6672_6688

set_option maxHeartbeats 2000000 in
private theorem checked6688_6696 : ∀ i, 6688 ≤ i → i < 6696 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6688) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6696_6704 : ∀ i, 6696 ≤ i → i < 6704 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6696) (count := 8) rfl

private theorem checked6688_6704 : ∀ i, 6688 ≤ i → i < 6704 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6688_6696 checked6696_6704

set_option maxHeartbeats 2000000 in
private theorem checked6704_6712 : ∀ i, 6704 ≤ i → i < 6712 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6704) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6712_6720 : ∀ i, 6712 ≤ i → i < 6720 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6712) (count := 8) rfl

private theorem checked6704_6720 : ∀ i, 6704 ≤ i → i < 6720 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6704_6712 checked6712_6720

private theorem checked6688_6720 : ∀ i, 6688 ≤ i → i < 6720 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6688_6704 checked6704_6720

private theorem checked6656_6720 : ∀ i, 6656 ≤ i → i < 6720 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6656_6688 checked6688_6720

set_option maxHeartbeats 2000000 in
private theorem checked6720_6728 : ∀ i, 6720 ≤ i → i < 6728 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6720) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6728_6736 : ∀ i, 6728 ≤ i → i < 6736 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6728) (count := 8) rfl

private theorem checked6720_6736 : ∀ i, 6720 ≤ i → i < 6736 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6720_6728 checked6728_6736

set_option maxHeartbeats 2000000 in
private theorem checked6736_6744 : ∀ i, 6736 ≤ i → i < 6744 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6736) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6744_6752 : ∀ i, 6744 ≤ i → i < 6752 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6744) (count := 8) rfl

private theorem checked6736_6752 : ∀ i, 6736 ≤ i → i < 6752 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6736_6744 checked6744_6752

private theorem checked6720_6752 : ∀ i, 6720 ≤ i → i < 6752 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6720_6736 checked6736_6752

set_option maxHeartbeats 2000000 in
private theorem checked6752_6760 : ∀ i, 6752 ≤ i → i < 6760 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6752) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6760_6768 : ∀ i, 6760 ≤ i → i < 6768 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6760) (count := 8) rfl

private theorem checked6752_6768 : ∀ i, 6752 ≤ i → i < 6768 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6752_6760 checked6760_6768

set_option maxHeartbeats 2000000 in
private theorem checked6768_6776 : ∀ i, 6768 ≤ i → i < 6776 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6768) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6776_6784 : ∀ i, 6776 ≤ i → i < 6784 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6776) (count := 8) rfl

private theorem checked6768_6784 : ∀ i, 6768 ≤ i → i < 6784 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6768_6776 checked6776_6784

private theorem checked6752_6784 : ∀ i, 6752 ≤ i → i < 6784 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6752_6768 checked6768_6784

private theorem checked6720_6784 : ∀ i, 6720 ≤ i → i < 6784 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6720_6752 checked6752_6784

private theorem checked6656_6784 : ∀ i, 6656 ≤ i → i < 6784 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6656_6720 checked6720_6784

set_option maxHeartbeats 2000000 in
private theorem checked6784_6792 : ∀ i, 6784 ≤ i → i < 6792 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6784) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6792_6800 : ∀ i, 6792 ≤ i → i < 6800 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6792) (count := 8) rfl

private theorem checked6784_6800 : ∀ i, 6784 ≤ i → i < 6800 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6784_6792 checked6792_6800

set_option maxHeartbeats 2000000 in
private theorem checked6800_6808 : ∀ i, 6800 ≤ i → i < 6808 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6800) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6808_6816 : ∀ i, 6808 ≤ i → i < 6816 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6808) (count := 8) rfl

private theorem checked6800_6816 : ∀ i, 6800 ≤ i → i < 6816 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6800_6808 checked6808_6816

private theorem checked6784_6816 : ∀ i, 6784 ≤ i → i < 6816 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6784_6800 checked6800_6816

set_option maxHeartbeats 2000000 in
private theorem checked6816_6824 : ∀ i, 6816 ≤ i → i < 6824 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6816) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6824_6832 : ∀ i, 6824 ≤ i → i < 6832 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6824) (count := 8) rfl

private theorem checked6816_6832 : ∀ i, 6816 ≤ i → i < 6832 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6816_6824 checked6824_6832

set_option maxHeartbeats 2000000 in
private theorem checked6832_6840 : ∀ i, 6832 ≤ i → i < 6840 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6832) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6840_6848 : ∀ i, 6840 ≤ i → i < 6848 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6840) (count := 8) rfl

private theorem checked6832_6848 : ∀ i, 6832 ≤ i → i < 6848 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6832_6840 checked6840_6848

private theorem checked6816_6848 : ∀ i, 6816 ≤ i → i < 6848 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6816_6832 checked6832_6848

private theorem checked6784_6848 : ∀ i, 6784 ≤ i → i < 6848 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6784_6816 checked6816_6848

set_option maxHeartbeats 2000000 in
private theorem checked6848_6856 : ∀ i, 6848 ≤ i → i < 6856 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6848) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6856_6864 : ∀ i, 6856 ≤ i → i < 6864 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6856) (count := 8) rfl

private theorem checked6848_6864 : ∀ i, 6848 ≤ i → i < 6864 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6848_6856 checked6856_6864

set_option maxHeartbeats 2000000 in
private theorem checked6864_6872 : ∀ i, 6864 ≤ i → i < 6872 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6864) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6872_6880 : ∀ i, 6872 ≤ i → i < 6880 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6872) (count := 8) rfl

private theorem checked6864_6880 : ∀ i, 6864 ≤ i → i < 6880 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6864_6872 checked6872_6880

private theorem checked6848_6880 : ∀ i, 6848 ≤ i → i < 6880 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6848_6864 checked6864_6880

set_option maxHeartbeats 2000000 in
private theorem checked6880_6888 : ∀ i, 6880 ≤ i → i < 6888 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6880) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6888_6896 : ∀ i, 6888 ≤ i → i < 6896 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6888) (count := 8) rfl

private theorem checked6880_6896 : ∀ i, 6880 ≤ i → i < 6896 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6880_6888 checked6888_6896

set_option maxHeartbeats 2000000 in
private theorem checked6896_6904 : ∀ i, 6896 ≤ i → i < 6904 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6896) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6904_6912 : ∀ i, 6904 ≤ i → i < 6912 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6904) (count := 8) rfl

private theorem checked6896_6912 : ∀ i, 6896 ≤ i → i < 6912 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6896_6904 checked6904_6912

private theorem checked6880_6912 : ∀ i, 6880 ≤ i → i < 6912 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6880_6896 checked6896_6912

private theorem checked6848_6912 : ∀ i, 6848 ≤ i → i < 6912 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6848_6880 checked6880_6912

private theorem checked6784_6912 : ∀ i, 6784 ≤ i → i < 6912 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6784_6848 checked6848_6912

private theorem checked6656_6912 : ∀ i, 6656 ≤ i → i < 6912 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6656_6784 checked6784_6912

end Part06656

namespace Part06912

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked6912_6920 : ∀ i, 6912 ≤ i → i < 6920 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6912) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6920_6928 : ∀ i, 6920 ≤ i → i < 6928 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6920) (count := 8) rfl

private theorem checked6912_6928 : ∀ i, 6912 ≤ i → i < 6928 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6912_6920 checked6920_6928

set_option maxHeartbeats 2000000 in
private theorem checked6928_6936 : ∀ i, 6928 ≤ i → i < 6936 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6928) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6936_6944 : ∀ i, 6936 ≤ i → i < 6944 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6936) (count := 8) rfl

private theorem checked6928_6944 : ∀ i, 6928 ≤ i → i < 6944 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6928_6936 checked6936_6944

private theorem checked6912_6944 : ∀ i, 6912 ≤ i → i < 6944 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6912_6928 checked6928_6944

set_option maxHeartbeats 2000000 in
private theorem checked6944_6952 : ∀ i, 6944 ≤ i → i < 6952 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6944) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6952_6960 : ∀ i, 6952 ≤ i → i < 6960 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6952) (count := 8) rfl

private theorem checked6944_6960 : ∀ i, 6944 ≤ i → i < 6960 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6944_6952 checked6952_6960

set_option maxHeartbeats 2000000 in
private theorem checked6960_6968 : ∀ i, 6960 ≤ i → i < 6968 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6960) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6968_6976 : ∀ i, 6968 ≤ i → i < 6976 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6968) (count := 8) rfl

private theorem checked6960_6976 : ∀ i, 6960 ≤ i → i < 6976 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6960_6968 checked6968_6976

private theorem checked6944_6976 : ∀ i, 6944 ≤ i → i < 6976 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6944_6960 checked6960_6976

private theorem checked6912_6976 : ∀ i, 6912 ≤ i → i < 6976 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6912_6944 checked6944_6976

set_option maxHeartbeats 2000000 in
private theorem checked6976_6984 : ∀ i, 6976 ≤ i → i < 6984 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6976) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked6984_6992 : ∀ i, 6984 ≤ i → i < 6992 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6984) (count := 8) rfl

private theorem checked6976_6992 : ∀ i, 6976 ≤ i → i < 6992 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6976_6984 checked6984_6992

set_option maxHeartbeats 2000000 in
private theorem checked6992_7000 : ∀ i, 6992 ≤ i → i < 7000 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 6992) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7000_7008 : ∀ i, 7000 ≤ i → i < 7008 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7000) (count := 8) rfl

private theorem checked6992_7008 : ∀ i, 6992 ≤ i → i < 7008 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6992_7000 checked7000_7008

private theorem checked6976_7008 : ∀ i, 6976 ≤ i → i < 7008 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6976_6992 checked6992_7008

set_option maxHeartbeats 2000000 in
private theorem checked7008_7016 : ∀ i, 7008 ≤ i → i < 7016 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7008) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7016_7024 : ∀ i, 7016 ≤ i → i < 7024 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7016) (count := 8) rfl

private theorem checked7008_7024 : ∀ i, 7008 ≤ i → i < 7024 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7008_7016 checked7016_7024

set_option maxHeartbeats 2000000 in
private theorem checked7024_7032 : ∀ i, 7024 ≤ i → i < 7032 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7024) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7032_7040 : ∀ i, 7032 ≤ i → i < 7040 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7032) (count := 8) rfl

private theorem checked7024_7040 : ∀ i, 7024 ≤ i → i < 7040 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7024_7032 checked7032_7040

private theorem checked7008_7040 : ∀ i, 7008 ≤ i → i < 7040 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7008_7024 checked7024_7040

private theorem checked6976_7040 : ∀ i, 6976 ≤ i → i < 7040 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6976_7008 checked7008_7040

private theorem checked6912_7040 : ∀ i, 6912 ≤ i → i < 7040 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6912_6976 checked6976_7040

set_option maxHeartbeats 2000000 in
private theorem checked7040_7048 : ∀ i, 7040 ≤ i → i < 7048 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7040) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7048_7056 : ∀ i, 7048 ≤ i → i < 7056 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7048) (count := 8) rfl

private theorem checked7040_7056 : ∀ i, 7040 ≤ i → i < 7056 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7040_7048 checked7048_7056

set_option maxHeartbeats 2000000 in
private theorem checked7056_7064 : ∀ i, 7056 ≤ i → i < 7064 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7056) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7064_7072 : ∀ i, 7064 ≤ i → i < 7072 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7064) (count := 8) rfl

private theorem checked7056_7072 : ∀ i, 7056 ≤ i → i < 7072 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7056_7064 checked7064_7072

private theorem checked7040_7072 : ∀ i, 7040 ≤ i → i < 7072 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7040_7056 checked7056_7072

set_option maxHeartbeats 2000000 in
private theorem checked7072_7080 : ∀ i, 7072 ≤ i → i < 7080 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7072) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7080_7088 : ∀ i, 7080 ≤ i → i < 7088 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7080) (count := 8) rfl

private theorem checked7072_7088 : ∀ i, 7072 ≤ i → i < 7088 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7072_7080 checked7080_7088

set_option maxHeartbeats 2000000 in
private theorem checked7088_7096 : ∀ i, 7088 ≤ i → i < 7096 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7088) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7096_7104 : ∀ i, 7096 ≤ i → i < 7104 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7096) (count := 8) rfl

private theorem checked7088_7104 : ∀ i, 7088 ≤ i → i < 7104 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7088_7096 checked7096_7104

private theorem checked7072_7104 : ∀ i, 7072 ≤ i → i < 7104 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7072_7088 checked7088_7104

private theorem checked7040_7104 : ∀ i, 7040 ≤ i → i < 7104 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7040_7072 checked7072_7104

set_option maxHeartbeats 2000000 in
private theorem checked7104_7112 : ∀ i, 7104 ≤ i → i < 7112 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7104) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7112_7120 : ∀ i, 7112 ≤ i → i < 7120 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7112) (count := 8) rfl

private theorem checked7104_7120 : ∀ i, 7104 ≤ i → i < 7120 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7104_7112 checked7112_7120

set_option maxHeartbeats 2000000 in
private theorem checked7120_7128 : ∀ i, 7120 ≤ i → i < 7128 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7120) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7128_7136 : ∀ i, 7128 ≤ i → i < 7136 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7128) (count := 8) rfl

private theorem checked7120_7136 : ∀ i, 7120 ≤ i → i < 7136 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7120_7128 checked7128_7136

private theorem checked7104_7136 : ∀ i, 7104 ≤ i → i < 7136 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7104_7120 checked7120_7136

set_option maxHeartbeats 2000000 in
private theorem checked7136_7144 : ∀ i, 7136 ≤ i → i < 7144 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7136) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7144_7152 : ∀ i, 7144 ≤ i → i < 7152 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7144) (count := 8) rfl

private theorem checked7136_7152 : ∀ i, 7136 ≤ i → i < 7152 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7136_7144 checked7144_7152

set_option maxHeartbeats 2000000 in
private theorem checked7152_7160 : ∀ i, 7152 ≤ i → i < 7160 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7152) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7160_7168 : ∀ i, 7160 ≤ i → i < 7168 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7160) (count := 8) rfl

private theorem checked7152_7168 : ∀ i, 7152 ≤ i → i < 7168 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7152_7160 checked7160_7168

private theorem checked7136_7168 : ∀ i, 7136 ≤ i → i < 7168 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7136_7152 checked7152_7168

private theorem checked7104_7168 : ∀ i, 7104 ≤ i → i < 7168 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7104_7136 checked7136_7168

private theorem checked7040_7168 : ∀ i, 7040 ≤ i → i < 7168 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7040_7104 checked7104_7168

private theorem checked6912_7168 : ∀ i, 6912 ≤ i → i < 7168 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked6912_7040 checked7040_7168

end Part06912

namespace Part07168

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked7168_7176 : ∀ i, 7168 ≤ i → i < 7176 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7168) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7176_7184 : ∀ i, 7176 ≤ i → i < 7184 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7176) (count := 8) rfl

private theorem checked7168_7184 : ∀ i, 7168 ≤ i → i < 7184 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7168_7176 checked7176_7184

set_option maxHeartbeats 2000000 in
private theorem checked7184_7192 : ∀ i, 7184 ≤ i → i < 7192 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7184) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7192_7200 : ∀ i, 7192 ≤ i → i < 7200 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7192) (count := 8) rfl

private theorem checked7184_7200 : ∀ i, 7184 ≤ i → i < 7200 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7184_7192 checked7192_7200

private theorem checked7168_7200 : ∀ i, 7168 ≤ i → i < 7200 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7168_7184 checked7184_7200

set_option maxHeartbeats 2000000 in
private theorem checked7200_7208 : ∀ i, 7200 ≤ i → i < 7208 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7200) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7208_7216 : ∀ i, 7208 ≤ i → i < 7216 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7208) (count := 8) rfl

private theorem checked7200_7216 : ∀ i, 7200 ≤ i → i < 7216 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7200_7208 checked7208_7216

set_option maxHeartbeats 2000000 in
private theorem checked7216_7224 : ∀ i, 7216 ≤ i → i < 7224 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7216) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7224_7232 : ∀ i, 7224 ≤ i → i < 7232 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7224) (count := 8) rfl

private theorem checked7216_7232 : ∀ i, 7216 ≤ i → i < 7232 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7216_7224 checked7224_7232

private theorem checked7200_7232 : ∀ i, 7200 ≤ i → i < 7232 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7200_7216 checked7216_7232

private theorem checked7168_7232 : ∀ i, 7168 ≤ i → i < 7232 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7168_7200 checked7200_7232

set_option maxHeartbeats 2000000 in
private theorem checked7232_7240 : ∀ i, 7232 ≤ i → i < 7240 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7232) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7240_7248 : ∀ i, 7240 ≤ i → i < 7248 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7240) (count := 8) rfl

private theorem checked7232_7248 : ∀ i, 7232 ≤ i → i < 7248 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7232_7240 checked7240_7248

set_option maxHeartbeats 2000000 in
private theorem checked7248_7256 : ∀ i, 7248 ≤ i → i < 7256 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7248) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7256_7264 : ∀ i, 7256 ≤ i → i < 7264 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7256) (count := 8) rfl

private theorem checked7248_7264 : ∀ i, 7248 ≤ i → i < 7264 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7248_7256 checked7256_7264

private theorem checked7232_7264 : ∀ i, 7232 ≤ i → i < 7264 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7232_7248 checked7248_7264

set_option maxHeartbeats 2000000 in
private theorem checked7264_7272 : ∀ i, 7264 ≤ i → i < 7272 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7264) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7272_7280 : ∀ i, 7272 ≤ i → i < 7280 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7272) (count := 8) rfl

private theorem checked7264_7280 : ∀ i, 7264 ≤ i → i < 7280 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7264_7272 checked7272_7280

set_option maxHeartbeats 2000000 in
private theorem checked7280_7288 : ∀ i, 7280 ≤ i → i < 7288 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7280) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7288_7296 : ∀ i, 7288 ≤ i → i < 7296 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7288) (count := 8) rfl

private theorem checked7280_7296 : ∀ i, 7280 ≤ i → i < 7296 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7280_7288 checked7288_7296

private theorem checked7264_7296 : ∀ i, 7264 ≤ i → i < 7296 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7264_7280 checked7280_7296

private theorem checked7232_7296 : ∀ i, 7232 ≤ i → i < 7296 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7232_7264 checked7264_7296

private theorem checked7168_7296 : ∀ i, 7168 ≤ i → i < 7296 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7168_7232 checked7232_7296

set_option maxHeartbeats 2000000 in
private theorem checked7296_7304 : ∀ i, 7296 ≤ i → i < 7304 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7296) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7304_7312 : ∀ i, 7304 ≤ i → i < 7312 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7304) (count := 8) rfl

private theorem checked7296_7312 : ∀ i, 7296 ≤ i → i < 7312 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7296_7304 checked7304_7312

set_option maxHeartbeats 2000000 in
private theorem checked7312_7320 : ∀ i, 7312 ≤ i → i < 7320 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7312) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7320_7328 : ∀ i, 7320 ≤ i → i < 7328 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7320) (count := 8) rfl

private theorem checked7312_7328 : ∀ i, 7312 ≤ i → i < 7328 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7312_7320 checked7320_7328

private theorem checked7296_7328 : ∀ i, 7296 ≤ i → i < 7328 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7296_7312 checked7312_7328

set_option maxHeartbeats 2000000 in
private theorem checked7328_7336 : ∀ i, 7328 ≤ i → i < 7336 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7328) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7336_7344 : ∀ i, 7336 ≤ i → i < 7344 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7336) (count := 8) rfl

private theorem checked7328_7344 : ∀ i, 7328 ≤ i → i < 7344 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7328_7336 checked7336_7344

set_option maxHeartbeats 2000000 in
private theorem checked7344_7352 : ∀ i, 7344 ≤ i → i < 7352 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7344) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7352_7360 : ∀ i, 7352 ≤ i → i < 7360 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7352) (count := 8) rfl

private theorem checked7344_7360 : ∀ i, 7344 ≤ i → i < 7360 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7344_7352 checked7352_7360

private theorem checked7328_7360 : ∀ i, 7328 ≤ i → i < 7360 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7328_7344 checked7344_7360

private theorem checked7296_7360 : ∀ i, 7296 ≤ i → i < 7360 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7296_7328 checked7328_7360

set_option maxHeartbeats 2000000 in
private theorem checked7360_7368 : ∀ i, 7360 ≤ i → i < 7368 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7360) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7368_7376 : ∀ i, 7368 ≤ i → i < 7376 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7368) (count := 8) rfl

private theorem checked7360_7376 : ∀ i, 7360 ≤ i → i < 7376 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7360_7368 checked7368_7376

set_option maxHeartbeats 2000000 in
private theorem checked7376_7384 : ∀ i, 7376 ≤ i → i < 7384 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7376) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7384_7392 : ∀ i, 7384 ≤ i → i < 7392 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7384) (count := 8) rfl

private theorem checked7376_7392 : ∀ i, 7376 ≤ i → i < 7392 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7376_7384 checked7384_7392

private theorem checked7360_7392 : ∀ i, 7360 ≤ i → i < 7392 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7360_7376 checked7376_7392

set_option maxHeartbeats 2000000 in
private theorem checked7392_7400 : ∀ i, 7392 ≤ i → i < 7400 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7392) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7400_7408 : ∀ i, 7400 ≤ i → i < 7408 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7400) (count := 8) rfl

private theorem checked7392_7408 : ∀ i, 7392 ≤ i → i < 7408 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7392_7400 checked7400_7408

set_option maxHeartbeats 2000000 in
private theorem checked7408_7416 : ∀ i, 7408 ≤ i → i < 7416 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7408) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7416_7424 : ∀ i, 7416 ≤ i → i < 7424 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7416) (count := 8) rfl

private theorem checked7408_7424 : ∀ i, 7408 ≤ i → i < 7424 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7408_7416 checked7416_7424

private theorem checked7392_7424 : ∀ i, 7392 ≤ i → i < 7424 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7392_7408 checked7408_7424

private theorem checked7360_7424 : ∀ i, 7360 ≤ i → i < 7424 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7360_7392 checked7392_7424

private theorem checked7296_7424 : ∀ i, 7296 ≤ i → i < 7424 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7296_7360 checked7360_7424

private theorem checked7168_7424 : ∀ i, 7168 ≤ i → i < 7424 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7168_7296 checked7296_7424

end Part07168

namespace Part07424

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked7424_7432 : ∀ i, 7424 ≤ i → i < 7432 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7424) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7432_7440 : ∀ i, 7432 ≤ i → i < 7440 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7432) (count := 8) rfl

private theorem checked7424_7440 : ∀ i, 7424 ≤ i → i < 7440 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7424_7432 checked7432_7440

set_option maxHeartbeats 2000000 in
private theorem checked7440_7448 : ∀ i, 7440 ≤ i → i < 7448 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7440) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7448_7456 : ∀ i, 7448 ≤ i → i < 7456 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7448) (count := 8) rfl

private theorem checked7440_7456 : ∀ i, 7440 ≤ i → i < 7456 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7440_7448 checked7448_7456

private theorem checked7424_7456 : ∀ i, 7424 ≤ i → i < 7456 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7424_7440 checked7440_7456

set_option maxHeartbeats 2000000 in
private theorem checked7456_7464 : ∀ i, 7456 ≤ i → i < 7464 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7456) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7464_7472 : ∀ i, 7464 ≤ i → i < 7472 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7464) (count := 8) rfl

private theorem checked7456_7472 : ∀ i, 7456 ≤ i → i < 7472 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7456_7464 checked7464_7472

set_option maxHeartbeats 2000000 in
private theorem checked7472_7480 : ∀ i, 7472 ≤ i → i < 7480 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7472) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7480_7488 : ∀ i, 7480 ≤ i → i < 7488 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7480) (count := 8) rfl

private theorem checked7472_7488 : ∀ i, 7472 ≤ i → i < 7488 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7472_7480 checked7480_7488

private theorem checked7456_7488 : ∀ i, 7456 ≤ i → i < 7488 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7456_7472 checked7472_7488

private theorem checked7424_7488 : ∀ i, 7424 ≤ i → i < 7488 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7424_7456 checked7456_7488

set_option maxHeartbeats 2000000 in
private theorem checked7488_7496 : ∀ i, 7488 ≤ i → i < 7496 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7488) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7496_7504 : ∀ i, 7496 ≤ i → i < 7504 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7496) (count := 8) rfl

private theorem checked7488_7504 : ∀ i, 7488 ≤ i → i < 7504 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7488_7496 checked7496_7504

set_option maxHeartbeats 2000000 in
private theorem checked7504_7512 : ∀ i, 7504 ≤ i → i < 7512 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7504) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7512_7520 : ∀ i, 7512 ≤ i → i < 7520 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7512) (count := 8) rfl

private theorem checked7504_7520 : ∀ i, 7504 ≤ i → i < 7520 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7504_7512 checked7512_7520

private theorem checked7488_7520 : ∀ i, 7488 ≤ i → i < 7520 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7488_7504 checked7504_7520

set_option maxHeartbeats 2000000 in
private theorem checked7520_7528 : ∀ i, 7520 ≤ i → i < 7528 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7520) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7528_7536 : ∀ i, 7528 ≤ i → i < 7536 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7528) (count := 8) rfl

private theorem checked7520_7536 : ∀ i, 7520 ≤ i → i < 7536 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7520_7528 checked7528_7536

set_option maxHeartbeats 2000000 in
private theorem checked7536_7544 : ∀ i, 7536 ≤ i → i < 7544 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7536) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7544_7552 : ∀ i, 7544 ≤ i → i < 7552 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7544) (count := 8) rfl

private theorem checked7536_7552 : ∀ i, 7536 ≤ i → i < 7552 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7536_7544 checked7544_7552

private theorem checked7520_7552 : ∀ i, 7520 ≤ i → i < 7552 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7520_7536 checked7536_7552

private theorem checked7488_7552 : ∀ i, 7488 ≤ i → i < 7552 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7488_7520 checked7520_7552

private theorem checked7424_7552 : ∀ i, 7424 ≤ i → i < 7552 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7424_7488 checked7488_7552

set_option maxHeartbeats 2000000 in
private theorem checked7552_7560 : ∀ i, 7552 ≤ i → i < 7560 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7552) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7560_7568 : ∀ i, 7560 ≤ i → i < 7568 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7560) (count := 8) rfl

private theorem checked7552_7568 : ∀ i, 7552 ≤ i → i < 7568 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7552_7560 checked7560_7568

set_option maxHeartbeats 2000000 in
private theorem checked7568_7576 : ∀ i, 7568 ≤ i → i < 7576 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7568) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7576_7584 : ∀ i, 7576 ≤ i → i < 7584 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7576) (count := 8) rfl

private theorem checked7568_7584 : ∀ i, 7568 ≤ i → i < 7584 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7568_7576 checked7576_7584

private theorem checked7552_7584 : ∀ i, 7552 ≤ i → i < 7584 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7552_7568 checked7568_7584

set_option maxHeartbeats 2000000 in
private theorem checked7584_7592 : ∀ i, 7584 ≤ i → i < 7592 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7584) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7592_7600 : ∀ i, 7592 ≤ i → i < 7600 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7592) (count := 8) rfl

private theorem checked7584_7600 : ∀ i, 7584 ≤ i → i < 7600 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7584_7592 checked7592_7600

set_option maxHeartbeats 2000000 in
private theorem checked7600_7608 : ∀ i, 7600 ≤ i → i < 7608 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7600) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7608_7616 : ∀ i, 7608 ≤ i → i < 7616 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7608) (count := 8) rfl

private theorem checked7600_7616 : ∀ i, 7600 ≤ i → i < 7616 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7600_7608 checked7608_7616

private theorem checked7584_7616 : ∀ i, 7584 ≤ i → i < 7616 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7584_7600 checked7600_7616

private theorem checked7552_7616 : ∀ i, 7552 ≤ i → i < 7616 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7552_7584 checked7584_7616

set_option maxHeartbeats 2000000 in
private theorem checked7616_7624 : ∀ i, 7616 ≤ i → i < 7624 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7616) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7624_7632 : ∀ i, 7624 ≤ i → i < 7632 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7624) (count := 8) rfl

private theorem checked7616_7632 : ∀ i, 7616 ≤ i → i < 7632 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7616_7624 checked7624_7632

set_option maxHeartbeats 2000000 in
private theorem checked7632_7640 : ∀ i, 7632 ≤ i → i < 7640 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7632) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7640_7648 : ∀ i, 7640 ≤ i → i < 7648 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7640) (count := 8) rfl

private theorem checked7632_7648 : ∀ i, 7632 ≤ i → i < 7648 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7632_7640 checked7640_7648

private theorem checked7616_7648 : ∀ i, 7616 ≤ i → i < 7648 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7616_7632 checked7632_7648

set_option maxHeartbeats 2000000 in
private theorem checked7648_7656 : ∀ i, 7648 ≤ i → i < 7656 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7648) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7656_7664 : ∀ i, 7656 ≤ i → i < 7664 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7656) (count := 8) rfl

private theorem checked7648_7664 : ∀ i, 7648 ≤ i → i < 7664 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7648_7656 checked7656_7664

set_option maxHeartbeats 2000000 in
private theorem checked7664_7672 : ∀ i, 7664 ≤ i → i < 7672 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7664) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7672_7680 : ∀ i, 7672 ≤ i → i < 7680 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7672) (count := 8) rfl

private theorem checked7664_7680 : ∀ i, 7664 ≤ i → i < 7680 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7664_7672 checked7672_7680

private theorem checked7648_7680 : ∀ i, 7648 ≤ i → i < 7680 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7648_7664 checked7664_7680

private theorem checked7616_7680 : ∀ i, 7616 ≤ i → i < 7680 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7616_7648 checked7648_7680

private theorem checked7552_7680 : ∀ i, 7552 ≤ i → i < 7680 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7552_7616 checked7616_7680

private theorem checked7424_7680 : ∀ i, 7424 ≤ i → i < 7680 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7424_7552 checked7552_7680

end Part07424

namespace Part07680

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked7680_7688 : ∀ i, 7680 ≤ i → i < 7688 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7680) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7688_7696 : ∀ i, 7688 ≤ i → i < 7696 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7688) (count := 8) rfl

private theorem checked7680_7696 : ∀ i, 7680 ≤ i → i < 7696 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7680_7688 checked7688_7696

set_option maxHeartbeats 2000000 in
private theorem checked7696_7704 : ∀ i, 7696 ≤ i → i < 7704 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7696) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7704_7712 : ∀ i, 7704 ≤ i → i < 7712 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7704) (count := 8) rfl

private theorem checked7696_7712 : ∀ i, 7696 ≤ i → i < 7712 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7696_7704 checked7704_7712

private theorem checked7680_7712 : ∀ i, 7680 ≤ i → i < 7712 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7680_7696 checked7696_7712

set_option maxHeartbeats 2000000 in
private theorem checked7712_7720 : ∀ i, 7712 ≤ i → i < 7720 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7712) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7720_7728 : ∀ i, 7720 ≤ i → i < 7728 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7720) (count := 8) rfl

private theorem checked7712_7728 : ∀ i, 7712 ≤ i → i < 7728 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7712_7720 checked7720_7728

set_option maxHeartbeats 2000000 in
private theorem checked7728_7736 : ∀ i, 7728 ≤ i → i < 7736 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7728) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7736_7744 : ∀ i, 7736 ≤ i → i < 7744 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7736) (count := 8) rfl

private theorem checked7728_7744 : ∀ i, 7728 ≤ i → i < 7744 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7728_7736 checked7736_7744

private theorem checked7712_7744 : ∀ i, 7712 ≤ i → i < 7744 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7712_7728 checked7728_7744

private theorem checked7680_7744 : ∀ i, 7680 ≤ i → i < 7744 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7680_7712 checked7712_7744

set_option maxHeartbeats 2000000 in
private theorem checked7744_7752 : ∀ i, 7744 ≤ i → i < 7752 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7744) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7752_7760 : ∀ i, 7752 ≤ i → i < 7760 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7752) (count := 8) rfl

private theorem checked7744_7760 : ∀ i, 7744 ≤ i → i < 7760 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7744_7752 checked7752_7760

set_option maxHeartbeats 2000000 in
private theorem checked7760_7768 : ∀ i, 7760 ≤ i → i < 7768 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7760) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7768_7776 : ∀ i, 7768 ≤ i → i < 7776 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7768) (count := 8) rfl

private theorem checked7760_7776 : ∀ i, 7760 ≤ i → i < 7776 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7760_7768 checked7768_7776

private theorem checked7744_7776 : ∀ i, 7744 ≤ i → i < 7776 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7744_7760 checked7760_7776

set_option maxHeartbeats 2000000 in
private theorem checked7776_7784 : ∀ i, 7776 ≤ i → i < 7784 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7776) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7784_7792 : ∀ i, 7784 ≤ i → i < 7792 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7784) (count := 8) rfl

private theorem checked7776_7792 : ∀ i, 7776 ≤ i → i < 7792 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7776_7784 checked7784_7792

set_option maxHeartbeats 2000000 in
private theorem checked7792_7800 : ∀ i, 7792 ≤ i → i < 7800 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7792) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7800_7808 : ∀ i, 7800 ≤ i → i < 7808 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7800) (count := 8) rfl

private theorem checked7792_7808 : ∀ i, 7792 ≤ i → i < 7808 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7792_7800 checked7800_7808

private theorem checked7776_7808 : ∀ i, 7776 ≤ i → i < 7808 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7776_7792 checked7792_7808

private theorem checked7744_7808 : ∀ i, 7744 ≤ i → i < 7808 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7744_7776 checked7776_7808

private theorem checked7680_7808 : ∀ i, 7680 ≤ i → i < 7808 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7680_7744 checked7744_7808

set_option maxHeartbeats 2000000 in
private theorem checked7808_7816 : ∀ i, 7808 ≤ i → i < 7816 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7808) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7816_7824 : ∀ i, 7816 ≤ i → i < 7824 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7816) (count := 8) rfl

private theorem checked7808_7824 : ∀ i, 7808 ≤ i → i < 7824 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7808_7816 checked7816_7824

set_option maxHeartbeats 2000000 in
private theorem checked7824_7832 : ∀ i, 7824 ≤ i → i < 7832 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7824) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7832_7840 : ∀ i, 7832 ≤ i → i < 7840 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7832) (count := 8) rfl

private theorem checked7824_7840 : ∀ i, 7824 ≤ i → i < 7840 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7824_7832 checked7832_7840

private theorem checked7808_7840 : ∀ i, 7808 ≤ i → i < 7840 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7808_7824 checked7824_7840

set_option maxHeartbeats 2000000 in
private theorem checked7840_7848 : ∀ i, 7840 ≤ i → i < 7848 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7840) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7848_7856 : ∀ i, 7848 ≤ i → i < 7856 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7848) (count := 8) rfl

private theorem checked7840_7856 : ∀ i, 7840 ≤ i → i < 7856 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7840_7848 checked7848_7856

set_option maxHeartbeats 2000000 in
private theorem checked7856_7864 : ∀ i, 7856 ≤ i → i < 7864 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7856) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7864_7872 : ∀ i, 7864 ≤ i → i < 7872 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7864) (count := 8) rfl

private theorem checked7856_7872 : ∀ i, 7856 ≤ i → i < 7872 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7856_7864 checked7864_7872

private theorem checked7840_7872 : ∀ i, 7840 ≤ i → i < 7872 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7840_7856 checked7856_7872

private theorem checked7808_7872 : ∀ i, 7808 ≤ i → i < 7872 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7808_7840 checked7840_7872

set_option maxHeartbeats 2000000 in
private theorem checked7872_7880 : ∀ i, 7872 ≤ i → i < 7880 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7872) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7880_7888 : ∀ i, 7880 ≤ i → i < 7888 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7880) (count := 8) rfl

private theorem checked7872_7888 : ∀ i, 7872 ≤ i → i < 7888 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7872_7880 checked7880_7888

set_option maxHeartbeats 2000000 in
private theorem checked7888_7896 : ∀ i, 7888 ≤ i → i < 7896 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7888) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7896_7904 : ∀ i, 7896 ≤ i → i < 7904 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7896) (count := 8) rfl

private theorem checked7888_7904 : ∀ i, 7888 ≤ i → i < 7904 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7888_7896 checked7896_7904

private theorem checked7872_7904 : ∀ i, 7872 ≤ i → i < 7904 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7872_7888 checked7888_7904

set_option maxHeartbeats 2000000 in
private theorem checked7904_7912 : ∀ i, 7904 ≤ i → i < 7912 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7904) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7912_7920 : ∀ i, 7912 ≤ i → i < 7920 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7912) (count := 8) rfl

private theorem checked7904_7920 : ∀ i, 7904 ≤ i → i < 7920 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7904_7912 checked7912_7920

set_option maxHeartbeats 2000000 in
private theorem checked7920_7928 : ∀ i, 7920 ≤ i → i < 7928 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7920) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7928_7936 : ∀ i, 7928 ≤ i → i < 7936 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7928) (count := 8) rfl

private theorem checked7920_7936 : ∀ i, 7920 ≤ i → i < 7936 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7920_7928 checked7928_7936

private theorem checked7904_7936 : ∀ i, 7904 ≤ i → i < 7936 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7904_7920 checked7920_7936

private theorem checked7872_7936 : ∀ i, 7872 ≤ i → i < 7936 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7872_7904 checked7904_7936

private theorem checked7808_7936 : ∀ i, 7808 ≤ i → i < 7936 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7808_7872 checked7872_7936

private theorem checked7680_7936 : ∀ i, 7680 ≤ i → i < 7936 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7680_7808 checked7808_7936

end Part07680

namespace Part07936

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked7936_7944 : ∀ i, 7936 ≤ i → i < 7944 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7936) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7944_7952 : ∀ i, 7944 ≤ i → i < 7952 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7944) (count := 8) rfl

private theorem checked7936_7952 : ∀ i, 7936 ≤ i → i < 7952 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7936_7944 checked7944_7952

set_option maxHeartbeats 2000000 in
private theorem checked7952_7960 : ∀ i, 7952 ≤ i → i < 7960 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7952) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7960_7968 : ∀ i, 7960 ≤ i → i < 7968 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7960) (count := 8) rfl

private theorem checked7952_7968 : ∀ i, 7952 ≤ i → i < 7968 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7952_7960 checked7960_7968

private theorem checked7936_7968 : ∀ i, 7936 ≤ i → i < 7968 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7936_7952 checked7952_7968

set_option maxHeartbeats 2000000 in
private theorem checked7968_7976 : ∀ i, 7968 ≤ i → i < 7976 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7968) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7976_7984 : ∀ i, 7976 ≤ i → i < 7984 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7976) (count := 8) rfl

private theorem checked7968_7984 : ∀ i, 7968 ≤ i → i < 7984 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7968_7976 checked7976_7984

set_option maxHeartbeats 2000000 in
private theorem checked7984_7992 : ∀ i, 7984 ≤ i → i < 7992 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7984) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked7992_8000 : ∀ i, 7992 ≤ i → i < 8000 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7992) (count := 8) rfl

private theorem checked7984_8000 : ∀ i, 7984 ≤ i → i < 8000 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7984_7992 checked7992_8000

private theorem checked7968_8000 : ∀ i, 7968 ≤ i → i < 8000 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7968_7984 checked7984_8000

private theorem checked7936_8000 : ∀ i, 7936 ≤ i → i < 8000 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7936_7968 checked7968_8000

set_option maxHeartbeats 2000000 in
private theorem checked8000_8008 : ∀ i, 8000 ≤ i → i < 8008 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8000) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8008_8016 : ∀ i, 8008 ≤ i → i < 8016 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8008) (count := 8) rfl

private theorem checked8000_8016 : ∀ i, 8000 ≤ i → i < 8016 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8000_8008 checked8008_8016

set_option maxHeartbeats 2000000 in
private theorem checked8016_8024 : ∀ i, 8016 ≤ i → i < 8024 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8016) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8024_8032 : ∀ i, 8024 ≤ i → i < 8032 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8024) (count := 8) rfl

private theorem checked8016_8032 : ∀ i, 8016 ≤ i → i < 8032 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8016_8024 checked8024_8032

private theorem checked8000_8032 : ∀ i, 8000 ≤ i → i < 8032 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8000_8016 checked8016_8032

set_option maxHeartbeats 2000000 in
private theorem checked8032_8040 : ∀ i, 8032 ≤ i → i < 8040 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8032) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8040_8048 : ∀ i, 8040 ≤ i → i < 8048 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8040) (count := 8) rfl

private theorem checked8032_8048 : ∀ i, 8032 ≤ i → i < 8048 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8032_8040 checked8040_8048

set_option maxHeartbeats 2000000 in
private theorem checked8048_8056 : ∀ i, 8048 ≤ i → i < 8056 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8048) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8056_8064 : ∀ i, 8056 ≤ i → i < 8064 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8056) (count := 8) rfl

private theorem checked8048_8064 : ∀ i, 8048 ≤ i → i < 8064 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8048_8056 checked8056_8064

private theorem checked8032_8064 : ∀ i, 8032 ≤ i → i < 8064 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8032_8048 checked8048_8064

private theorem checked8000_8064 : ∀ i, 8000 ≤ i → i < 8064 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8000_8032 checked8032_8064

private theorem checked7936_8064 : ∀ i, 7936 ≤ i → i < 8064 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7936_8000 checked8000_8064

set_option maxHeartbeats 2000000 in
private theorem checked8064_8072 : ∀ i, 8064 ≤ i → i < 8072 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8064) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8072_8080 : ∀ i, 8072 ≤ i → i < 8080 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8072) (count := 8) rfl

private theorem checked8064_8080 : ∀ i, 8064 ≤ i → i < 8080 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8064_8072 checked8072_8080

set_option maxHeartbeats 2000000 in
private theorem checked8080_8088 : ∀ i, 8080 ≤ i → i < 8088 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8080) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8088_8096 : ∀ i, 8088 ≤ i → i < 8096 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8088) (count := 8) rfl

private theorem checked8080_8096 : ∀ i, 8080 ≤ i → i < 8096 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8080_8088 checked8088_8096

private theorem checked8064_8096 : ∀ i, 8064 ≤ i → i < 8096 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8064_8080 checked8080_8096

set_option maxHeartbeats 2000000 in
private theorem checked8096_8104 : ∀ i, 8096 ≤ i → i < 8104 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8096) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8104_8112 : ∀ i, 8104 ≤ i → i < 8112 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8104) (count := 8) rfl

private theorem checked8096_8112 : ∀ i, 8096 ≤ i → i < 8112 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8096_8104 checked8104_8112

set_option maxHeartbeats 2000000 in
private theorem checked8112_8120 : ∀ i, 8112 ≤ i → i < 8120 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8112) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8120_8128 : ∀ i, 8120 ≤ i → i < 8128 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8120) (count := 8) rfl

private theorem checked8112_8128 : ∀ i, 8112 ≤ i → i < 8128 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8112_8120 checked8120_8128

private theorem checked8096_8128 : ∀ i, 8096 ≤ i → i < 8128 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8096_8112 checked8112_8128

private theorem checked8064_8128 : ∀ i, 8064 ≤ i → i < 8128 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8064_8096 checked8096_8128

set_option maxHeartbeats 2000000 in
private theorem checked8128_8136 : ∀ i, 8128 ≤ i → i < 8136 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8128) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8136_8144 : ∀ i, 8136 ≤ i → i < 8144 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8136) (count := 8) rfl

private theorem checked8128_8144 : ∀ i, 8128 ≤ i → i < 8144 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8128_8136 checked8136_8144

set_option maxHeartbeats 2000000 in
private theorem checked8144_8152 : ∀ i, 8144 ≤ i → i < 8152 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8144) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8152_8160 : ∀ i, 8152 ≤ i → i < 8160 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8152) (count := 8) rfl

private theorem checked8144_8160 : ∀ i, 8144 ≤ i → i < 8160 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8144_8152 checked8152_8160

private theorem checked8128_8160 : ∀ i, 8128 ≤ i → i < 8160 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8128_8144 checked8144_8160

set_option maxHeartbeats 2000000 in
private theorem checked8160_8168 : ∀ i, 8160 ≤ i → i < 8168 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8160) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8168_8176 : ∀ i, 8168 ≤ i → i < 8176 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8168) (count := 8) rfl

private theorem checked8160_8176 : ∀ i, 8160 ≤ i → i < 8176 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8160_8168 checked8168_8176

set_option maxHeartbeats 2000000 in
private theorem checked8176_8184 : ∀ i, 8176 ≤ i → i < 8184 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8176) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked8184_8192 : ∀ i, 8184 ≤ i → i < 8192 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8184) (count := 8) rfl

private theorem checked8176_8192 : ∀ i, 8176 ≤ i → i < 8192 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8176_8184 checked8184_8192

private theorem checked8160_8192 : ∀ i, 8160 ≤ i → i < 8192 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8160_8176 checked8176_8192

private theorem checked8128_8192 : ∀ i, 8128 ≤ i → i < 8192 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8128_8160 checked8160_8192

private theorem checked8064_8192 : ∀ i, 8064 ≤ i → i < 8192 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8064_8128 checked8128_8192

private theorem checked7936_8192 : ∀ i, 7936 ≤ i → i < 8192 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7936_8064 checked8064_8192

end Part07936

theorem checked (i : Nat) (lo : 6144 ≤ i) (hi : i < 8192) :
    checkPatternAt edges 10 (table.read 10 i) = true :=
  (replay_split (replay_split (replay_split Part06144.checked6144_6400
  Part06400.checked6400_6656)
  (replay_split Part06656.checked6656_6912
  Part06912.checked6912_7168))
  (replay_split (replay_split Part07168.checked7168_7424
  Part07424.checked7424_7680)
  (replay_split Part07680.checked7680_7936
  Part07936.checked7936_8192))) i lo hi

end D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Patterns10From06144
