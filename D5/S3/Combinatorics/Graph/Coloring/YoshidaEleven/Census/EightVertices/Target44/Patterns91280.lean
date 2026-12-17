/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target44/Patterns91280
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target44/Upper.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target44/Upper.patterns_checked
   digest: Check a contiguous block of the certificate for G???No. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target44.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target44.Patterns91280

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 1000000 in
private theorem checked1280_1288 : ∀ i, 1280 ≤ i → i < 1288 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1280) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked1288_1296 : ∀ i, 1288 ≤ i → i < 1296 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1288) (count := 8) rfl

private theorem checked1280_1296 : ∀ i, 1280 ≤ i → i < 1296 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1280_1288 checked1288_1296

set_option maxHeartbeats 1000000 in
private theorem checked1296_1304 : ∀ i, 1296 ≤ i → i < 1304 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1296) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked1304_1312 : ∀ i, 1304 ≤ i → i < 1312 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1304) (count := 8) rfl

private theorem checked1296_1312 : ∀ i, 1296 ≤ i → i < 1312 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1296_1304 checked1304_1312

private theorem checked1280_1312 : ∀ i, 1280 ≤ i → i < 1312 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1280_1296 checked1296_1312

set_option maxHeartbeats 1000000 in
private theorem checked1312_1320 : ∀ i, 1312 ≤ i → i < 1320 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1312) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked1320_1328 : ∀ i, 1320 ≤ i → i < 1328 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1320) (count := 8) rfl

private theorem checked1312_1328 : ∀ i, 1312 ≤ i → i < 1328 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1312_1320 checked1320_1328

set_option maxHeartbeats 1000000 in
private theorem checked1328_1336 : ∀ i, 1328 ≤ i → i < 1336 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1328) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked1336_1344 : ∀ i, 1336 ≤ i → i < 1344 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1336) (count := 8) rfl

private theorem checked1328_1344 : ∀ i, 1328 ≤ i → i < 1344 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1328_1336 checked1336_1344

private theorem checked1312_1344 : ∀ i, 1312 ≤ i → i < 1344 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1312_1328 checked1328_1344

private theorem checked1280_1344 : ∀ i, 1280 ≤ i → i < 1344 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1280_1312 checked1312_1344

set_option maxHeartbeats 1000000 in
private theorem checked1344_1352 : ∀ i, 1344 ≤ i → i < 1352 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1344) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked1352_1360 : ∀ i, 1352 ≤ i → i < 1360 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1352) (count := 8) rfl

private theorem checked1344_1360 : ∀ i, 1344 ≤ i → i < 1360 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1344_1352 checked1352_1360

set_option maxHeartbeats 1000000 in
private theorem checked1360_1368 : ∀ i, 1360 ≤ i → i < 1368 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1360) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked1368_1376 : ∀ i, 1368 ≤ i → i < 1376 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1368) (count := 8) rfl

private theorem checked1360_1376 : ∀ i, 1360 ≤ i → i < 1376 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1360_1368 checked1368_1376

private theorem checked1344_1376 : ∀ i, 1344 ≤ i → i < 1376 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1344_1360 checked1360_1376

set_option maxHeartbeats 1000000 in
private theorem checked1376_1384 : ∀ i, 1376 ≤ i → i < 1384 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1376) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked1384_1392 : ∀ i, 1384 ≤ i → i < 1392 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1384) (count := 8) rfl

private theorem checked1376_1392 : ∀ i, 1376 ≤ i → i < 1392 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1376_1384 checked1384_1392

set_option maxHeartbeats 1000000 in
private theorem checked1392_1400 : ∀ i, 1392 ≤ i → i < 1400 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1392) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked1400_1408 : ∀ i, 1400 ≤ i → i < 1408 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1400) (count := 8) rfl

private theorem checked1392_1408 : ∀ i, 1392 ≤ i → i < 1408 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1392_1400 checked1400_1408

private theorem checked1376_1408 : ∀ i, 1376 ≤ i → i < 1408 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1376_1392 checked1392_1408

private theorem checked1344_1408 : ∀ i, 1344 ≤ i → i < 1408 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1344_1376 checked1376_1408

private theorem checked1280_1408 : ∀ i, 1280 ≤ i → i < 1408 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1280_1344 checked1344_1408

set_option maxHeartbeats 1000000 in
private theorem checked1408_1416 : ∀ i, 1408 ≤ i → i < 1416 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1408) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked1416_1424 : ∀ i, 1416 ≤ i → i < 1424 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1416) (count := 8) rfl

private theorem checked1408_1424 : ∀ i, 1408 ≤ i → i < 1424 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1408_1416 checked1416_1424

set_option maxHeartbeats 1000000 in
private theorem checked1424_1432 : ∀ i, 1424 ≤ i → i < 1432 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1424) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked1432_1440 : ∀ i, 1432 ≤ i → i < 1440 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1432) (count := 8) rfl

private theorem checked1424_1440 : ∀ i, 1424 ≤ i → i < 1440 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1424_1432 checked1432_1440

private theorem checked1408_1440 : ∀ i, 1408 ≤ i → i < 1440 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1408_1424 checked1424_1440

set_option maxHeartbeats 1000000 in
private theorem checked1440_1448 : ∀ i, 1440 ≤ i → i < 1448 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1440) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked1448_1456 : ∀ i, 1448 ≤ i → i < 1456 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1448) (count := 8) rfl

private theorem checked1440_1456 : ∀ i, 1440 ≤ i → i < 1456 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1440_1448 checked1448_1456

set_option maxHeartbeats 1000000 in
private theorem checked1456_1464 : ∀ i, 1456 ≤ i → i < 1464 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1456) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked1464_1472 : ∀ i, 1464 ≤ i → i < 1472 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1464) (count := 8) rfl

private theorem checked1456_1472 : ∀ i, 1456 ≤ i → i < 1472 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1456_1464 checked1464_1472

private theorem checked1440_1472 : ∀ i, 1440 ≤ i → i < 1472 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1440_1456 checked1456_1472

private theorem checked1408_1472 : ∀ i, 1408 ≤ i → i < 1472 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1408_1440 checked1440_1472

set_option maxHeartbeats 1000000 in
private theorem checked1472_1480 : ∀ i, 1472 ≤ i → i < 1480 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1472) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked1480_1488 : ∀ i, 1480 ≤ i → i < 1488 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1480) (count := 8) rfl

private theorem checked1472_1488 : ∀ i, 1472 ≤ i → i < 1488 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1472_1480 checked1480_1488

set_option maxHeartbeats 1000000 in
private theorem checked1488_1496 : ∀ i, 1488 ≤ i → i < 1496 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1488) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked1496_1504 : ∀ i, 1496 ≤ i → i < 1504 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1496) (count := 8) rfl

private theorem checked1488_1504 : ∀ i, 1488 ≤ i → i < 1504 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1488_1496 checked1496_1504

private theorem checked1472_1504 : ∀ i, 1472 ≤ i → i < 1504 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1472_1488 checked1488_1504

set_option maxHeartbeats 1000000 in
private theorem checked1504_1512 : ∀ i, 1504 ≤ i → i < 1512 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1504) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked1512_1520 : ∀ i, 1512 ≤ i → i < 1520 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1512) (count := 8) rfl

private theorem checked1504_1520 : ∀ i, 1504 ≤ i → i < 1520 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1504_1512 checked1512_1520

set_option maxHeartbeats 1000000 in
private theorem checked1520_1528 : ∀ i, 1520 ≤ i → i < 1528 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1520) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked1528_1536 : ∀ i, 1528 ≤ i → i < 1536 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 1528) (count := 8) rfl

private theorem checked1520_1536 : ∀ i, 1520 ≤ i → i < 1536 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1520_1528 checked1528_1536

private theorem checked1504_1536 : ∀ i, 1504 ≤ i → i < 1536 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1504_1520 checked1520_1536

private theorem checked1472_1536 : ∀ i, 1472 ≤ i → i < 1536 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1472_1504 checked1504_1536

private theorem checked1408_1536 : ∀ i, 1408 ≤ i → i < 1536 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1408_1472 checked1472_1536

theorem checked1280_1536 : ∀ i, 1280 ≤ i → i < 1536 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked1280_1408 checked1408_1536

set_option linter.style.longLine.maxLineLength 143

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target44.Patterns91280
