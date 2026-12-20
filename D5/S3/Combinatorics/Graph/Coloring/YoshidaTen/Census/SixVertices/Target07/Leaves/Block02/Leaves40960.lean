/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Leaves/Block02/Leaves40960
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Upper.forces_ten; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Leaves/Block02/Leaves40960.checked40960_43008
   digest: Check leaves40960 in the prefix replay for EwCW. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Leaves40960

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 600000 in
private theorem checked40960_41024 : ∀ i, 40960 ≤ i → i < 41024 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 40960) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked41024_41088 : ∀ i, 41024 ≤ i → i < 41088 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 41024) (count := 64) rfl

private theorem checked40960_41088 : ∀ i, 40960 ≤ i → i < 41088 → checkLeaf grouped i = true :=
  replay_split checked40960_41024 checked41024_41088

set_option maxHeartbeats 600000 in
private theorem checked41088_41152 : ∀ i, 41088 ≤ i → i < 41152 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 41088) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked41152_41216 : ∀ i, 41152 ≤ i → i < 41216 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 41152) (count := 64) rfl

private theorem checked41088_41216 : ∀ i, 41088 ≤ i → i < 41216 → checkLeaf grouped i = true :=
  replay_split checked41088_41152 checked41152_41216

private theorem checked40960_41216 : ∀ i, 40960 ≤ i → i < 41216 → checkLeaf grouped i = true :=
  replay_split checked40960_41088 checked41088_41216

set_option maxHeartbeats 600000 in
private theorem checked41216_41280 : ∀ i, 41216 ≤ i → i < 41280 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 41216) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked41280_41344 : ∀ i, 41280 ≤ i → i < 41344 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 41280) (count := 64) rfl

private theorem checked41216_41344 : ∀ i, 41216 ≤ i → i < 41344 → checkLeaf grouped i = true :=
  replay_split checked41216_41280 checked41280_41344

set_option maxHeartbeats 600000 in
private theorem checked41344_41408 : ∀ i, 41344 ≤ i → i < 41408 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 41344) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked41408_41472 : ∀ i, 41408 ≤ i → i < 41472 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 41408) (count := 64) rfl

private theorem checked41344_41472 : ∀ i, 41344 ≤ i → i < 41472 → checkLeaf grouped i = true :=
  replay_split checked41344_41408 checked41408_41472

private theorem checked41216_41472 : ∀ i, 41216 ≤ i → i < 41472 → checkLeaf grouped i = true :=
  replay_split checked41216_41344 checked41344_41472

private theorem checked40960_41472 : ∀ i, 40960 ≤ i → i < 41472 → checkLeaf grouped i = true :=
  replay_split checked40960_41216 checked41216_41472

set_option maxHeartbeats 600000 in
private theorem checked41472_41536 : ∀ i, 41472 ≤ i → i < 41536 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 41472) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked41536_41600 : ∀ i, 41536 ≤ i → i < 41600 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 41536) (count := 64) rfl

private theorem checked41472_41600 : ∀ i, 41472 ≤ i → i < 41600 → checkLeaf grouped i = true :=
  replay_split checked41472_41536 checked41536_41600

set_option maxHeartbeats 600000 in
private theorem checked41600_41664 : ∀ i, 41600 ≤ i → i < 41664 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 41600) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked41664_41728 : ∀ i, 41664 ≤ i → i < 41728 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 41664) (count := 64) rfl

private theorem checked41600_41728 : ∀ i, 41600 ≤ i → i < 41728 → checkLeaf grouped i = true :=
  replay_split checked41600_41664 checked41664_41728

private theorem checked41472_41728 : ∀ i, 41472 ≤ i → i < 41728 → checkLeaf grouped i = true :=
  replay_split checked41472_41600 checked41600_41728

set_option maxHeartbeats 600000 in
private theorem checked41728_41792 : ∀ i, 41728 ≤ i → i < 41792 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 41728) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked41792_41856 : ∀ i, 41792 ≤ i → i < 41856 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 41792) (count := 64) rfl

private theorem checked41728_41856 : ∀ i, 41728 ≤ i → i < 41856 → checkLeaf grouped i = true :=
  replay_split checked41728_41792 checked41792_41856

set_option maxHeartbeats 600000 in
private theorem checked41856_41920 : ∀ i, 41856 ≤ i → i < 41920 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 41856) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked41920_41984 : ∀ i, 41920 ≤ i → i < 41984 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 41920) (count := 64) rfl

private theorem checked41856_41984 : ∀ i, 41856 ≤ i → i < 41984 → checkLeaf grouped i = true :=
  replay_split checked41856_41920 checked41920_41984

private theorem checked41728_41984 : ∀ i, 41728 ≤ i → i < 41984 → checkLeaf grouped i = true :=
  replay_split checked41728_41856 checked41856_41984

private theorem checked41472_41984 : ∀ i, 41472 ≤ i → i < 41984 → checkLeaf grouped i = true :=
  replay_split checked41472_41728 checked41728_41984

private theorem checked40960_41984 : ∀ i, 40960 ≤ i → i < 41984 → checkLeaf grouped i = true :=
  replay_split checked40960_41472 checked41472_41984

set_option maxHeartbeats 600000 in
private theorem checked41984_42048 : ∀ i, 41984 ≤ i → i < 42048 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 41984) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked42048_42112 : ∀ i, 42048 ≤ i → i < 42112 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 42048) (count := 64) rfl

private theorem checked41984_42112 : ∀ i, 41984 ≤ i → i < 42112 → checkLeaf grouped i = true :=
  replay_split checked41984_42048 checked42048_42112

set_option maxHeartbeats 600000 in
private theorem checked42112_42176 : ∀ i, 42112 ≤ i → i < 42176 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 42112) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked42176_42240 : ∀ i, 42176 ≤ i → i < 42240 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 42176) (count := 64) rfl

private theorem checked42112_42240 : ∀ i, 42112 ≤ i → i < 42240 → checkLeaf grouped i = true :=
  replay_split checked42112_42176 checked42176_42240

private theorem checked41984_42240 : ∀ i, 41984 ≤ i → i < 42240 → checkLeaf grouped i = true :=
  replay_split checked41984_42112 checked42112_42240

set_option maxHeartbeats 600000 in
private theorem checked42240_42304 : ∀ i, 42240 ≤ i → i < 42304 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 42240) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked42304_42368 : ∀ i, 42304 ≤ i → i < 42368 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 42304) (count := 64) rfl

private theorem checked42240_42368 : ∀ i, 42240 ≤ i → i < 42368 → checkLeaf grouped i = true :=
  replay_split checked42240_42304 checked42304_42368

set_option maxHeartbeats 600000 in
private theorem checked42368_42432 : ∀ i, 42368 ≤ i → i < 42432 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 42368) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked42432_42496 : ∀ i, 42432 ≤ i → i < 42496 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 42432) (count := 64) rfl

private theorem checked42368_42496 : ∀ i, 42368 ≤ i → i < 42496 → checkLeaf grouped i = true :=
  replay_split checked42368_42432 checked42432_42496

private theorem checked42240_42496 : ∀ i, 42240 ≤ i → i < 42496 → checkLeaf grouped i = true :=
  replay_split checked42240_42368 checked42368_42496

private theorem checked41984_42496 : ∀ i, 41984 ≤ i → i < 42496 → checkLeaf grouped i = true :=
  replay_split checked41984_42240 checked42240_42496

set_option maxHeartbeats 600000 in
private theorem checked42496_42560 : ∀ i, 42496 ≤ i → i < 42560 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 42496) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked42560_42624 : ∀ i, 42560 ≤ i → i < 42624 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 42560) (count := 64) rfl

private theorem checked42496_42624 : ∀ i, 42496 ≤ i → i < 42624 → checkLeaf grouped i = true :=
  replay_split checked42496_42560 checked42560_42624

set_option maxHeartbeats 600000 in
private theorem checked42624_42688 : ∀ i, 42624 ≤ i → i < 42688 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 42624) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked42688_42752 : ∀ i, 42688 ≤ i → i < 42752 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 42688) (count := 64) rfl

private theorem checked42624_42752 : ∀ i, 42624 ≤ i → i < 42752 → checkLeaf grouped i = true :=
  replay_split checked42624_42688 checked42688_42752

private theorem checked42496_42752 : ∀ i, 42496 ≤ i → i < 42752 → checkLeaf grouped i = true :=
  replay_split checked42496_42624 checked42624_42752

set_option maxHeartbeats 600000 in
private theorem checked42752_42816 : ∀ i, 42752 ≤ i → i < 42816 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 42752) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked42816_42880 : ∀ i, 42816 ≤ i → i < 42880 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 42816) (count := 64) rfl

private theorem checked42752_42880 : ∀ i, 42752 ≤ i → i < 42880 → checkLeaf grouped i = true :=
  replay_split checked42752_42816 checked42816_42880

set_option maxHeartbeats 600000 in
private theorem checked42880_42944 : ∀ i, 42880 ≤ i → i < 42944 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 42880) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked42944_43008 : ∀ i, 42944 ≤ i → i < 43008 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 42944) (count := 64) rfl

private theorem checked42880_43008 : ∀ i, 42880 ≤ i → i < 43008 → checkLeaf grouped i = true :=
  replay_split checked42880_42944 checked42944_43008

private theorem checked42752_43008 : ∀ i, 42752 ≤ i → i < 43008 → checkLeaf grouped i = true :=
  replay_split checked42752_42880 checked42880_43008

private theorem checked42496_43008 : ∀ i, 42496 ≤ i → i < 43008 → checkLeaf grouped i = true :=
  replay_split checked42496_42752 checked42752_43008

private theorem checked41984_43008 : ∀ i, 41984 ≤ i → i < 43008 → checkLeaf grouped i = true :=
  replay_split checked41984_42496 checked42496_43008

theorem checked40960_43008 : ∀ i, 40960 ≤ i → i < 43008 → checkLeaf grouped i = true :=
  replay_split checked40960_41984 checked41984_43008

set_option linter.style.longLine.maxLineLength 261

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Leaves40960
