/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Census/Target36/Patterns81280
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Census/Target36/Upper.forces_nine; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Census/Target36/Patterns81280.checked1280_1411
   digest: Check patterns on eight vertices for G???^_. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target36.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target36.Patterns81280

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness Replay

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 500000 in
private theorem checked1280_1288 : ∀ i, 1280 ≤ i → i < 1288 → checkPattern8 edges grouped i = true :=
  checkBlock_sound (start := 1280) (count := 8) rfl

set_option maxHeartbeats 500000 in
private theorem checked1288_1296 : ∀ i, 1288 ≤ i → i < 1296 → checkPattern8 edges grouped i = true :=
  checkBlock_sound (start := 1288) (count := 8) rfl

private theorem checked1280_1296 : ∀ i, 1280 ≤ i → i < 1296 → checkPattern8 edges grouped i = true :=
  replay_split checked1280_1288 checked1288_1296

set_option maxHeartbeats 500000 in
private theorem checked1296_1304 : ∀ i, 1296 ≤ i → i < 1304 → checkPattern8 edges grouped i = true :=
  checkBlock_sound (start := 1296) (count := 8) rfl

set_option maxHeartbeats 500000 in
private theorem checked1304_1312 : ∀ i, 1304 ≤ i → i < 1312 → checkPattern8 edges grouped i = true :=
  checkBlock_sound (start := 1304) (count := 8) rfl

private theorem checked1296_1312 : ∀ i, 1296 ≤ i → i < 1312 → checkPattern8 edges grouped i = true :=
  replay_split checked1296_1304 checked1304_1312

private theorem checked1280_1312 : ∀ i, 1280 ≤ i → i < 1312 → checkPattern8 edges grouped i = true :=
  replay_split checked1280_1296 checked1296_1312

set_option maxHeartbeats 500000 in
private theorem checked1312_1320 : ∀ i, 1312 ≤ i → i < 1320 → checkPattern8 edges grouped i = true :=
  checkBlock_sound (start := 1312) (count := 8) rfl

set_option maxHeartbeats 500000 in
private theorem checked1320_1328 : ∀ i, 1320 ≤ i → i < 1328 → checkPattern8 edges grouped i = true :=
  checkBlock_sound (start := 1320) (count := 8) rfl

private theorem checked1312_1328 : ∀ i, 1312 ≤ i → i < 1328 → checkPattern8 edges grouped i = true :=
  replay_split checked1312_1320 checked1320_1328

set_option maxHeartbeats 500000 in
private theorem checked1328_1336 : ∀ i, 1328 ≤ i → i < 1336 → checkPattern8 edges grouped i = true :=
  checkBlock_sound (start := 1328) (count := 8) rfl

set_option maxHeartbeats 500000 in
private theorem checked1336_1344 : ∀ i, 1336 ≤ i → i < 1344 → checkPattern8 edges grouped i = true :=
  checkBlock_sound (start := 1336) (count := 8) rfl

private theorem checked1328_1344 : ∀ i, 1328 ≤ i → i < 1344 → checkPattern8 edges grouped i = true :=
  replay_split checked1328_1336 checked1336_1344

private theorem checked1312_1344 : ∀ i, 1312 ≤ i → i < 1344 → checkPattern8 edges grouped i = true :=
  replay_split checked1312_1328 checked1328_1344

private theorem checked1280_1344 : ∀ i, 1280 ≤ i → i < 1344 → checkPattern8 edges grouped i = true :=
  replay_split checked1280_1312 checked1312_1344

set_option maxHeartbeats 500000 in
private theorem checked1344_1352 : ∀ i, 1344 ≤ i → i < 1352 → checkPattern8 edges grouped i = true :=
  checkBlock_sound (start := 1344) (count := 8) rfl

set_option maxHeartbeats 500000 in
private theorem checked1352_1360 : ∀ i, 1352 ≤ i → i < 1360 → checkPattern8 edges grouped i = true :=
  checkBlock_sound (start := 1352) (count := 8) rfl

private theorem checked1344_1360 : ∀ i, 1344 ≤ i → i < 1360 → checkPattern8 edges grouped i = true :=
  replay_split checked1344_1352 checked1352_1360

set_option maxHeartbeats 500000 in
private theorem checked1360_1368 : ∀ i, 1360 ≤ i → i < 1368 → checkPattern8 edges grouped i = true :=
  checkBlock_sound (start := 1360) (count := 8) rfl

set_option maxHeartbeats 500000 in
private theorem checked1368_1376 : ∀ i, 1368 ≤ i → i < 1376 → checkPattern8 edges grouped i = true :=
  checkBlock_sound (start := 1368) (count := 8) rfl

private theorem checked1360_1376 : ∀ i, 1360 ≤ i → i < 1376 → checkPattern8 edges grouped i = true :=
  replay_split checked1360_1368 checked1368_1376

private theorem checked1344_1376 : ∀ i, 1344 ≤ i → i < 1376 → checkPattern8 edges grouped i = true :=
  replay_split checked1344_1360 checked1360_1376

set_option maxHeartbeats 500000 in
private theorem checked1376_1384 : ∀ i, 1376 ≤ i → i < 1384 → checkPattern8 edges grouped i = true :=
  checkBlock_sound (start := 1376) (count := 8) rfl

set_option maxHeartbeats 500000 in
private theorem checked1384_1392 : ∀ i, 1384 ≤ i → i < 1392 → checkPattern8 edges grouped i = true :=
  checkBlock_sound (start := 1384) (count := 8) rfl

private theorem checked1376_1392 : ∀ i, 1376 ≤ i → i < 1392 → checkPattern8 edges grouped i = true :=
  replay_split checked1376_1384 checked1384_1392

set_option maxHeartbeats 500000 in
private theorem checked1392_1400 : ∀ i, 1392 ≤ i → i < 1400 → checkPattern8 edges grouped i = true :=
  checkBlock_sound (start := 1392) (count := 8) rfl

set_option maxHeartbeats 500000 in
private theorem checked1400_1408 : ∀ i, 1400 ≤ i → i < 1408 → checkPattern8 edges grouped i = true :=
  checkBlock_sound (start := 1400) (count := 8) rfl

set_option maxHeartbeats 500000 in
private theorem checked1408_1411 : ∀ i, 1408 ≤ i → i < 1411 → checkPattern8 edges grouped i = true :=
  checkBlock_sound (start := 1408) (count := 3) rfl

private theorem checked1400_1411 : ∀ i, 1400 ≤ i → i < 1411 → checkPattern8 edges grouped i = true :=
  replay_split checked1400_1408 checked1408_1411

private theorem checked1392_1411 : ∀ i, 1392 ≤ i → i < 1411 → checkPattern8 edges grouped i = true :=
  replay_split checked1392_1400 checked1400_1411

private theorem checked1376_1411 : ∀ i, 1376 ≤ i → i < 1411 → checkPattern8 edges grouped i = true :=
  replay_split checked1376_1392 checked1392_1411

private theorem checked1344_1411 : ∀ i, 1344 ≤ i → i < 1411 → checkPattern8 edges grouped i = true :=
  replay_split checked1344_1376 checked1376_1411

theorem checked1280_1411 :
     ∀ i, 1280 ≤ i → i < 1411 → checkPattern8 edges grouped i = true :=
  replay_split checked1280_1344 checked1344_1411

-- The utility header and packed data can contain long lines.
set_option linter.style.longLine.maxLineLength 225

end D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target36.Patterns81280
