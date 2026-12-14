/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/PatternChecks/Order10From07168
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Patterns.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen
   digest: Check order-10 chain patterns at indices 7168 through 8191. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Order10From07168

open YoshidaCycleProbe YoshidaTargetRamsey YoshidaSeven.ChainWitness
open YoshidaEleven

namespace Part07168

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked7168_7176 : ∀ i, 7168 ≤ i → i < 7176 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7168) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked7176_7184 : ∀ i, 7176 ≤ i → i < 7184 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7176) (count := 8) (by decide +kernel)

private theorem checked7168_7184 : ∀ i, 7168 ≤ i → i < 7184 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7168_7176 checked7176_7184

set_option maxHeartbeats 2000000 in
private theorem checked7184_7192 : ∀ i, 7184 ≤ i → i < 7192 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7184) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked7192_7200 : ∀ i, 7192 ≤ i → i < 7200 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7192) (count := 8) (by decide +kernel)

private theorem checked7184_7200 : ∀ i, 7184 ≤ i → i < 7200 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7184_7192 checked7192_7200

private theorem checked7168_7200 : ∀ i, 7168 ≤ i → i < 7200 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7168_7184 checked7184_7200

set_option maxHeartbeats 2000000 in
private theorem checked7200_7208 : ∀ i, 7200 ≤ i → i < 7208 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7200) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked7208_7216 : ∀ i, 7208 ≤ i → i < 7216 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7208) (count := 8) (by decide +kernel)

private theorem checked7200_7216 : ∀ i, 7200 ≤ i → i < 7216 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7200_7208 checked7208_7216

set_option maxHeartbeats 2000000 in
private theorem checked7216_7224 : ∀ i, 7216 ≤ i → i < 7224 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7216) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked7224_7232 : ∀ i, 7224 ≤ i → i < 7232 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7224) (count := 8) (by decide +kernel)

private theorem checked7216_7232 : ∀ i, 7216 ≤ i → i < 7232 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7216_7224 checked7224_7232

private theorem checked7200_7232 : ∀ i, 7200 ≤ i → i < 7232 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7200_7216 checked7216_7232

private theorem checked7168_7232 : ∀ i, 7168 ≤ i → i < 7232 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7168_7200 checked7200_7232

set_option maxHeartbeats 2000000 in
private theorem checked7232_7240 : ∀ i, 7232 ≤ i → i < 7240 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7232) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked7240_7248 : ∀ i, 7240 ≤ i → i < 7248 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7240) (count := 8) (by decide +kernel)

private theorem checked7232_7248 : ∀ i, 7232 ≤ i → i < 7248 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7232_7240 checked7240_7248

set_option maxHeartbeats 2000000 in
private theorem checked7248_7256 : ∀ i, 7248 ≤ i → i < 7256 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7248) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked7256_7264 : ∀ i, 7256 ≤ i → i < 7264 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7256) (count := 8) (by decide +kernel)

private theorem checked7248_7264 : ∀ i, 7248 ≤ i → i < 7264 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7248_7256 checked7256_7264

private theorem checked7232_7264 : ∀ i, 7232 ≤ i → i < 7264 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7232_7248 checked7248_7264

set_option maxHeartbeats 2000000 in
private theorem checked7264_7272 : ∀ i, 7264 ≤ i → i < 7272 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7264) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked7272_7280 : ∀ i, 7272 ≤ i → i < 7280 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7272) (count := 8) (by decide +kernel)

private theorem checked7264_7280 : ∀ i, 7264 ≤ i → i < 7280 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7264_7272 checked7272_7280

set_option maxHeartbeats 2000000 in
private theorem checked7280_7288 : ∀ i, 7280 ≤ i → i < 7288 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7280) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked7288_7296 : ∀ i, 7288 ≤ i → i < 7296 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7288) (count := 8) (by decide +kernel)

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
  checkBlock_sound (start := 7296) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked7304_7312 : ∀ i, 7304 ≤ i → i < 7312 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7304) (count := 8) (by decide +kernel)

private theorem checked7296_7312 : ∀ i, 7296 ≤ i → i < 7312 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7296_7304 checked7304_7312

set_option maxHeartbeats 2000000 in
private theorem checked7312_7320 : ∀ i, 7312 ≤ i → i < 7320 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7312) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked7320_7328 : ∀ i, 7320 ≤ i → i < 7328 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7320) (count := 8) (by decide +kernel)

private theorem checked7312_7328 : ∀ i, 7312 ≤ i → i < 7328 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7312_7320 checked7320_7328

private theorem checked7296_7328 : ∀ i, 7296 ≤ i → i < 7328 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7296_7312 checked7312_7328

set_option maxHeartbeats 2000000 in
private theorem checked7328_7336 : ∀ i, 7328 ≤ i → i < 7336 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7328) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked7336_7344 : ∀ i, 7336 ≤ i → i < 7344 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7336) (count := 8) (by decide +kernel)

private theorem checked7328_7344 : ∀ i, 7328 ≤ i → i < 7344 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7328_7336 checked7336_7344

set_option maxHeartbeats 2000000 in
private theorem checked7344_7352 : ∀ i, 7344 ≤ i → i < 7352 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7344) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked7352_7360 : ∀ i, 7352 ≤ i → i < 7360 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7352) (count := 8) (by decide +kernel)

private theorem checked7344_7360 : ∀ i, 7344 ≤ i → i < 7360 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7344_7352 checked7352_7360

private theorem checked7328_7360 : ∀ i, 7328 ≤ i → i < 7360 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7328_7344 checked7344_7360

private theorem checked7296_7360 : ∀ i, 7296 ≤ i → i < 7360 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7296_7328 checked7328_7360

set_option maxHeartbeats 2000000 in
private theorem checked7360_7368 : ∀ i, 7360 ≤ i → i < 7368 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7360) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked7368_7376 : ∀ i, 7368 ≤ i → i < 7376 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7368) (count := 8) (by decide +kernel)

private theorem checked7360_7376 : ∀ i, 7360 ≤ i → i < 7376 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7360_7368 checked7368_7376

set_option maxHeartbeats 2000000 in
private theorem checked7376_7384 : ∀ i, 7376 ≤ i → i < 7384 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7376) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked7384_7392 : ∀ i, 7384 ≤ i → i < 7392 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7384) (count := 8) (by decide +kernel)

private theorem checked7376_7392 : ∀ i, 7376 ≤ i → i < 7392 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7376_7384 checked7384_7392

private theorem checked7360_7392 : ∀ i, 7360 ≤ i → i < 7392 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7360_7376 checked7376_7392

set_option maxHeartbeats 2000000 in
private theorem checked7392_7400 : ∀ i, 7392 ≤ i → i < 7400 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7392) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked7400_7408 : ∀ i, 7400 ≤ i → i < 7408 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7400) (count := 8) (by decide +kernel)

private theorem checked7392_7408 : ∀ i, 7392 ≤ i → i < 7408 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7392_7400 checked7400_7408

set_option maxHeartbeats 2000000 in
private theorem checked7408_7416 : ∀ i, 7408 ≤ i → i < 7416 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7408) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked7416_7424 : ∀ i, 7416 ≤ i → i < 7424 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7416) (count := 8) (by decide +kernel)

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

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked7424_7432 : ∀ i, 7424 ≤ i → i < 7432 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7424) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked7432_7440 : ∀ i, 7432 ≤ i → i < 7440 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7432) (count := 8) (by decide +kernel)

private theorem checked7424_7440 : ∀ i, 7424 ≤ i → i < 7440 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7424_7432 checked7432_7440

set_option maxHeartbeats 2000000 in
private theorem checked7440_7448 : ∀ i, 7440 ≤ i → i < 7448 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7440) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked7448_7456 : ∀ i, 7448 ≤ i → i < 7456 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7448) (count := 8) (by decide +kernel)

private theorem checked7440_7456 : ∀ i, 7440 ≤ i → i < 7456 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7440_7448 checked7448_7456

private theorem checked7424_7456 : ∀ i, 7424 ≤ i → i < 7456 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7424_7440 checked7440_7456

set_option maxHeartbeats 2000000 in
private theorem checked7456_7464 : ∀ i, 7456 ≤ i → i < 7464 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7456) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked7464_7472 : ∀ i, 7464 ≤ i → i < 7472 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7464) (count := 8) (by decide +kernel)

private theorem checked7456_7472 : ∀ i, 7456 ≤ i → i < 7472 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7456_7464 checked7464_7472

set_option maxHeartbeats 2000000 in
private theorem checked7472_7480 : ∀ i, 7472 ≤ i → i < 7480 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7472) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked7480_7488 : ∀ i, 7480 ≤ i → i < 7488 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7480) (count := 8) (by decide +kernel)

private theorem checked7472_7488 : ∀ i, 7472 ≤ i → i < 7488 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7472_7480 checked7480_7488

private theorem checked7456_7488 : ∀ i, 7456 ≤ i → i < 7488 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7456_7472 checked7472_7488

private theorem checked7424_7488 : ∀ i, 7424 ≤ i → i < 7488 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7424_7456 checked7456_7488

set_option maxHeartbeats 2000000 in
private theorem checked7488_7496 : ∀ i, 7488 ≤ i → i < 7496 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7488) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked7496_7504 : ∀ i, 7496 ≤ i → i < 7504 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7496) (count := 8) (by decide +kernel)

private theorem checked7488_7504 : ∀ i, 7488 ≤ i → i < 7504 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7488_7496 checked7496_7504

set_option maxHeartbeats 2000000 in
private theorem checked7504_7512 : ∀ i, 7504 ≤ i → i < 7512 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7504) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked7512_7520 : ∀ i, 7512 ≤ i → i < 7520 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7512) (count := 8) (by decide +kernel)

private theorem checked7504_7520 : ∀ i, 7504 ≤ i → i < 7520 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7504_7512 checked7512_7520

private theorem checked7488_7520 : ∀ i, 7488 ≤ i → i < 7520 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7488_7504 checked7504_7520

set_option maxHeartbeats 2000000 in
private theorem checked7520_7528 : ∀ i, 7520 ≤ i → i < 7528 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7520) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked7528_7536 : ∀ i, 7528 ≤ i → i < 7536 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7528) (count := 8) (by decide +kernel)

private theorem checked7520_7536 : ∀ i, 7520 ≤ i → i < 7536 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7520_7528 checked7528_7536

set_option maxHeartbeats 2000000 in
private theorem checked7536_7544 : ∀ i, 7536 ≤ i → i < 7544 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7536) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked7544_7552 : ∀ i, 7544 ≤ i → i < 7552 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7544) (count := 8) (by decide +kernel)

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
  checkBlock_sound (start := 7552) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked7560_7568 : ∀ i, 7560 ≤ i → i < 7568 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7560) (count := 8) (by decide +kernel)

private theorem checked7552_7568 : ∀ i, 7552 ≤ i → i < 7568 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7552_7560 checked7560_7568

set_option maxHeartbeats 2000000 in
private theorem checked7568_7576 : ∀ i, 7568 ≤ i → i < 7576 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7568) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked7576_7584 : ∀ i, 7576 ≤ i → i < 7584 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7576) (count := 8) (by decide +kernel)

private theorem checked7568_7584 : ∀ i, 7568 ≤ i → i < 7584 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7568_7576 checked7576_7584

private theorem checked7552_7584 : ∀ i, 7552 ≤ i → i < 7584 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7552_7568 checked7568_7584

set_option maxHeartbeats 2000000 in
private theorem checked7584_7592 : ∀ i, 7584 ≤ i → i < 7592 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7584) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked7592_7600 : ∀ i, 7592 ≤ i → i < 7600 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7592) (count := 8) (by decide +kernel)

private theorem checked7584_7600 : ∀ i, 7584 ≤ i → i < 7600 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7584_7592 checked7592_7600

set_option maxHeartbeats 2000000 in
private theorem checked7600_7608 : ∀ i, 7600 ≤ i → i < 7608 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7600) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked7608_7616 : ∀ i, 7608 ≤ i → i < 7616 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7608) (count := 8) (by decide +kernel)

private theorem checked7600_7616 : ∀ i, 7600 ≤ i → i < 7616 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7600_7608 checked7608_7616

private theorem checked7584_7616 : ∀ i, 7584 ≤ i → i < 7616 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7584_7600 checked7600_7616

private theorem checked7552_7616 : ∀ i, 7552 ≤ i → i < 7616 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7552_7584 checked7584_7616

set_option maxHeartbeats 2000000 in
private theorem checked7616_7624 : ∀ i, 7616 ≤ i → i < 7624 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7616) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked7624_7632 : ∀ i, 7624 ≤ i → i < 7632 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7624) (count := 8) (by decide +kernel)

private theorem checked7616_7632 : ∀ i, 7616 ≤ i → i < 7632 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7616_7624 checked7624_7632

set_option maxHeartbeats 2000000 in
private theorem checked7632_7640 : ∀ i, 7632 ≤ i → i < 7640 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7632) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked7640_7648 : ∀ i, 7640 ≤ i → i < 7648 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7640) (count := 8) (by decide +kernel)

private theorem checked7632_7648 : ∀ i, 7632 ≤ i → i < 7648 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7632_7640 checked7640_7648

private theorem checked7616_7648 : ∀ i, 7616 ≤ i → i < 7648 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7616_7632 checked7632_7648

set_option maxHeartbeats 2000000 in
private theorem checked7648_7656 : ∀ i, 7648 ≤ i → i < 7656 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7648) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked7656_7664 : ∀ i, 7656 ≤ i → i < 7664 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7656) (count := 8) (by decide +kernel)

private theorem checked7648_7664 : ∀ i, 7648 ≤ i → i < 7664 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7648_7656 checked7656_7664

set_option maxHeartbeats 2000000 in
private theorem checked7664_7672 : ∀ i, 7664 ≤ i → i < 7672 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7664) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked7672_7680 : ∀ i, 7672 ≤ i → i < 7680 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7672) (count := 8) (by decide +kernel)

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

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked7680_7688 : ∀ i, 7680 ≤ i → i < 7688 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7680) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked7688_7696 : ∀ i, 7688 ≤ i → i < 7696 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7688) (count := 8) (by decide +kernel)

private theorem checked7680_7696 : ∀ i, 7680 ≤ i → i < 7696 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7680_7688 checked7688_7696

set_option maxHeartbeats 2000000 in
private theorem checked7696_7704 : ∀ i, 7696 ≤ i → i < 7704 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7696) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked7704_7712 : ∀ i, 7704 ≤ i → i < 7712 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7704) (count := 8) (by decide +kernel)

private theorem checked7696_7712 : ∀ i, 7696 ≤ i → i < 7712 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7696_7704 checked7704_7712

private theorem checked7680_7712 : ∀ i, 7680 ≤ i → i < 7712 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7680_7696 checked7696_7712

set_option maxHeartbeats 2000000 in
private theorem checked7712_7720 : ∀ i, 7712 ≤ i → i < 7720 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7712) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked7720_7728 : ∀ i, 7720 ≤ i → i < 7728 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7720) (count := 8) (by decide +kernel)

private theorem checked7712_7728 : ∀ i, 7712 ≤ i → i < 7728 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7712_7720 checked7720_7728

set_option maxHeartbeats 2000000 in
private theorem checked7728_7736 : ∀ i, 7728 ≤ i → i < 7736 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7728) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked7736_7744 : ∀ i, 7736 ≤ i → i < 7744 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7736) (count := 8) (by decide +kernel)

private theorem checked7728_7744 : ∀ i, 7728 ≤ i → i < 7744 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7728_7736 checked7736_7744

private theorem checked7712_7744 : ∀ i, 7712 ≤ i → i < 7744 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7712_7728 checked7728_7744

private theorem checked7680_7744 : ∀ i, 7680 ≤ i → i < 7744 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7680_7712 checked7712_7744

set_option maxHeartbeats 2000000 in
private theorem checked7744_7752 : ∀ i, 7744 ≤ i → i < 7752 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7744) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked7752_7760 : ∀ i, 7752 ≤ i → i < 7760 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7752) (count := 8) (by decide +kernel)

private theorem checked7744_7760 : ∀ i, 7744 ≤ i → i < 7760 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7744_7752 checked7752_7760

set_option maxHeartbeats 2000000 in
private theorem checked7760_7768 : ∀ i, 7760 ≤ i → i < 7768 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7760) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked7768_7776 : ∀ i, 7768 ≤ i → i < 7776 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7768) (count := 8) (by decide +kernel)

private theorem checked7760_7776 : ∀ i, 7760 ≤ i → i < 7776 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7760_7768 checked7768_7776

private theorem checked7744_7776 : ∀ i, 7744 ≤ i → i < 7776 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7744_7760 checked7760_7776

set_option maxHeartbeats 2000000 in
private theorem checked7776_7784 : ∀ i, 7776 ≤ i → i < 7784 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7776) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked7784_7792 : ∀ i, 7784 ≤ i → i < 7792 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7784) (count := 8) (by decide +kernel)

private theorem checked7776_7792 : ∀ i, 7776 ≤ i → i < 7792 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7776_7784 checked7784_7792

set_option maxHeartbeats 2000000 in
private theorem checked7792_7800 : ∀ i, 7792 ≤ i → i < 7800 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7792) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked7800_7808 : ∀ i, 7800 ≤ i → i < 7808 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7800) (count := 8) (by decide +kernel)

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
  checkBlock_sound (start := 7808) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked7816_7824 : ∀ i, 7816 ≤ i → i < 7824 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7816) (count := 8) (by decide +kernel)

private theorem checked7808_7824 : ∀ i, 7808 ≤ i → i < 7824 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7808_7816 checked7816_7824

set_option maxHeartbeats 2000000 in
private theorem checked7824_7832 : ∀ i, 7824 ≤ i → i < 7832 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7824) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked7832_7840 : ∀ i, 7832 ≤ i → i < 7840 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7832) (count := 8) (by decide +kernel)

private theorem checked7824_7840 : ∀ i, 7824 ≤ i → i < 7840 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7824_7832 checked7832_7840

private theorem checked7808_7840 : ∀ i, 7808 ≤ i → i < 7840 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7808_7824 checked7824_7840

set_option maxHeartbeats 2000000 in
private theorem checked7840_7848 : ∀ i, 7840 ≤ i → i < 7848 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7840) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked7848_7856 : ∀ i, 7848 ≤ i → i < 7856 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7848) (count := 8) (by decide +kernel)

private theorem checked7840_7856 : ∀ i, 7840 ≤ i → i < 7856 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7840_7848 checked7848_7856

set_option maxHeartbeats 2000000 in
private theorem checked7856_7864 : ∀ i, 7856 ≤ i → i < 7864 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7856) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked7864_7872 : ∀ i, 7864 ≤ i → i < 7872 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7864) (count := 8) (by decide +kernel)

private theorem checked7856_7872 : ∀ i, 7856 ≤ i → i < 7872 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7856_7864 checked7864_7872

private theorem checked7840_7872 : ∀ i, 7840 ≤ i → i < 7872 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7840_7856 checked7856_7872

private theorem checked7808_7872 : ∀ i, 7808 ≤ i → i < 7872 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7808_7840 checked7840_7872

set_option maxHeartbeats 2000000 in
private theorem checked7872_7880 : ∀ i, 7872 ≤ i → i < 7880 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7872) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked7880_7888 : ∀ i, 7880 ≤ i → i < 7888 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7880) (count := 8) (by decide +kernel)

private theorem checked7872_7888 : ∀ i, 7872 ≤ i → i < 7888 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7872_7880 checked7880_7888

set_option maxHeartbeats 2000000 in
private theorem checked7888_7896 : ∀ i, 7888 ≤ i → i < 7896 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7888) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked7896_7904 : ∀ i, 7896 ≤ i → i < 7904 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7896) (count := 8) (by decide +kernel)

private theorem checked7888_7904 : ∀ i, 7888 ≤ i → i < 7904 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7888_7896 checked7896_7904

private theorem checked7872_7904 : ∀ i, 7872 ≤ i → i < 7904 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7872_7888 checked7888_7904

set_option maxHeartbeats 2000000 in
private theorem checked7904_7912 : ∀ i, 7904 ≤ i → i < 7912 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7904) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked7912_7920 : ∀ i, 7912 ≤ i → i < 7920 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7912) (count := 8) (by decide +kernel)

private theorem checked7904_7920 : ∀ i, 7904 ≤ i → i < 7920 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7904_7912 checked7912_7920

set_option maxHeartbeats 2000000 in
private theorem checked7920_7928 : ∀ i, 7920 ≤ i → i < 7928 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7920) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked7928_7936 : ∀ i, 7928 ≤ i → i < 7936 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7928) (count := 8) (by decide +kernel)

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

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked7936_7944 : ∀ i, 7936 ≤ i → i < 7944 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7936) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked7944_7952 : ∀ i, 7944 ≤ i → i < 7952 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7944) (count := 8) (by decide +kernel)

private theorem checked7936_7952 : ∀ i, 7936 ≤ i → i < 7952 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7936_7944 checked7944_7952

set_option maxHeartbeats 2000000 in
private theorem checked7952_7960 : ∀ i, 7952 ≤ i → i < 7960 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7952) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked7960_7968 : ∀ i, 7960 ≤ i → i < 7968 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7960) (count := 8) (by decide +kernel)

private theorem checked7952_7968 : ∀ i, 7952 ≤ i → i < 7968 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7952_7960 checked7960_7968

private theorem checked7936_7968 : ∀ i, 7936 ≤ i → i < 7968 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7936_7952 checked7952_7968

set_option maxHeartbeats 2000000 in
private theorem checked7968_7976 : ∀ i, 7968 ≤ i → i < 7976 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7968) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked7976_7984 : ∀ i, 7976 ≤ i → i < 7984 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7976) (count := 8) (by decide +kernel)

private theorem checked7968_7984 : ∀ i, 7968 ≤ i → i < 7984 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7968_7976 checked7976_7984

set_option maxHeartbeats 2000000 in
private theorem checked7984_7992 : ∀ i, 7984 ≤ i → i < 7992 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7984) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked7992_8000 : ∀ i, 7992 ≤ i → i < 8000 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 7992) (count := 8) (by decide +kernel)

private theorem checked7984_8000 : ∀ i, 7984 ≤ i → i < 8000 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7984_7992 checked7992_8000

private theorem checked7968_8000 : ∀ i, 7968 ≤ i → i < 8000 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7968_7984 checked7984_8000

private theorem checked7936_8000 : ∀ i, 7936 ≤ i → i < 8000 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked7936_7968 checked7968_8000

set_option maxHeartbeats 2000000 in
private theorem checked8000_8008 : ∀ i, 8000 ≤ i → i < 8008 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8000) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked8008_8016 : ∀ i, 8008 ≤ i → i < 8016 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8008) (count := 8) (by decide +kernel)

private theorem checked8000_8016 : ∀ i, 8000 ≤ i → i < 8016 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8000_8008 checked8008_8016

set_option maxHeartbeats 2000000 in
private theorem checked8016_8024 : ∀ i, 8016 ≤ i → i < 8024 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8016) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked8024_8032 : ∀ i, 8024 ≤ i → i < 8032 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8024) (count := 8) (by decide +kernel)

private theorem checked8016_8032 : ∀ i, 8016 ≤ i → i < 8032 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8016_8024 checked8024_8032

private theorem checked8000_8032 : ∀ i, 8000 ≤ i → i < 8032 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8000_8016 checked8016_8032

set_option maxHeartbeats 2000000 in
private theorem checked8032_8040 : ∀ i, 8032 ≤ i → i < 8040 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8032) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked8040_8048 : ∀ i, 8040 ≤ i → i < 8048 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8040) (count := 8) (by decide +kernel)

private theorem checked8032_8048 : ∀ i, 8032 ≤ i → i < 8048 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8032_8040 checked8040_8048

set_option maxHeartbeats 2000000 in
private theorem checked8048_8056 : ∀ i, 8048 ≤ i → i < 8056 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8048) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked8056_8064 : ∀ i, 8056 ≤ i → i < 8064 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8056) (count := 8) (by decide +kernel)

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
  checkBlock_sound (start := 8064) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked8072_8080 : ∀ i, 8072 ≤ i → i < 8080 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8072) (count := 8) (by decide +kernel)

private theorem checked8064_8080 : ∀ i, 8064 ≤ i → i < 8080 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8064_8072 checked8072_8080

set_option maxHeartbeats 2000000 in
private theorem checked8080_8088 : ∀ i, 8080 ≤ i → i < 8088 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8080) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked8088_8096 : ∀ i, 8088 ≤ i → i < 8096 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8088) (count := 8) (by decide +kernel)

private theorem checked8080_8096 : ∀ i, 8080 ≤ i → i < 8096 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8080_8088 checked8088_8096

private theorem checked8064_8096 : ∀ i, 8064 ≤ i → i < 8096 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8064_8080 checked8080_8096

set_option maxHeartbeats 2000000 in
private theorem checked8096_8104 : ∀ i, 8096 ≤ i → i < 8104 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8096) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked8104_8112 : ∀ i, 8104 ≤ i → i < 8112 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8104) (count := 8) (by decide +kernel)

private theorem checked8096_8112 : ∀ i, 8096 ≤ i → i < 8112 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8096_8104 checked8104_8112

set_option maxHeartbeats 2000000 in
private theorem checked8112_8120 : ∀ i, 8112 ≤ i → i < 8120 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8112) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked8120_8128 : ∀ i, 8120 ≤ i → i < 8128 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8120) (count := 8) (by decide +kernel)

private theorem checked8112_8128 : ∀ i, 8112 ≤ i → i < 8128 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8112_8120 checked8120_8128

private theorem checked8096_8128 : ∀ i, 8096 ≤ i → i < 8128 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8096_8112 checked8112_8128

private theorem checked8064_8128 : ∀ i, 8064 ≤ i → i < 8128 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8064_8096 checked8096_8128

set_option maxHeartbeats 2000000 in
private theorem checked8128_8136 : ∀ i, 8128 ≤ i → i < 8136 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8128) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked8136_8144 : ∀ i, 8136 ≤ i → i < 8144 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8136) (count := 8) (by decide +kernel)

private theorem checked8128_8144 : ∀ i, 8128 ≤ i → i < 8144 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8128_8136 checked8136_8144

set_option maxHeartbeats 2000000 in
private theorem checked8144_8152 : ∀ i, 8144 ≤ i → i < 8152 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8144) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked8152_8160 : ∀ i, 8152 ≤ i → i < 8160 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8152) (count := 8) (by decide +kernel)

private theorem checked8144_8160 : ∀ i, 8144 ≤ i → i < 8160 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8144_8152 checked8152_8160

private theorem checked8128_8160 : ∀ i, 8128 ≤ i → i < 8160 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8128_8144 checked8144_8160

set_option maxHeartbeats 2000000 in
private theorem checked8160_8168 : ∀ i, 8160 ≤ i → i < 8168 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8160) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked8168_8176 : ∀ i, 8168 ≤ i → i < 8176 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8168) (count := 8) (by decide +kernel)

private theorem checked8160_8176 : ∀ i, 8160 ≤ i → i < 8176 → checkPatternAt edges 10 (table.read 10 i) = true :=
  replay_split checked8160_8168 checked8168_8176

set_option maxHeartbeats 2000000 in
private theorem checked8176_8184 : ∀ i, 8176 ≤ i → i < 8184 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8176) (count := 8) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem checked8184_8192 : ∀ i, 8184 ≤ i → i < 8192 → checkPatternAt edges 10 (table.read 10 i) = true :=
  checkBlock_sound (start := 8184) (count := 8) (by decide +kernel)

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

theorem checked (i : Nat) (lo : 7168 ≤ i) (hi : i < 8192) :
    checkPatternAt edges 10 (table.read 10 i) = true :=
  (replay_split (replay_split Part07168.checked7168_7424
  Part07424.checked7424_7680)
  (replay_split Part07680.checked7680_7936
  Part07936.checked7936_8192)) i lo hi

end D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Order10From07168
