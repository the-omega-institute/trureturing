/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Leaves/Block03/Leaves49152
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Upper.forces_ten; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Leaves/Block03/Leaves49152.checked49152_51200
   digest: Check leaves49152 in the prefix replay for EwCW. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Leaves49152

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 600000 in
private theorem checked49152_49216 : ∀ i, 49152 ≤ i → i < 49216 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 49152) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked49216_49280 : ∀ i, 49216 ≤ i → i < 49280 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 49216) (count := 64) rfl

private theorem checked49152_49280 : ∀ i, 49152 ≤ i → i < 49280 → checkLeaf grouped i = true :=
  replay_split checked49152_49216 checked49216_49280

set_option maxHeartbeats 600000 in
private theorem checked49280_49344 : ∀ i, 49280 ≤ i → i < 49344 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 49280) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked49344_49408 : ∀ i, 49344 ≤ i → i < 49408 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 49344) (count := 64) rfl

private theorem checked49280_49408 : ∀ i, 49280 ≤ i → i < 49408 → checkLeaf grouped i = true :=
  replay_split checked49280_49344 checked49344_49408

private theorem checked49152_49408 : ∀ i, 49152 ≤ i → i < 49408 → checkLeaf grouped i = true :=
  replay_split checked49152_49280 checked49280_49408

set_option maxHeartbeats 600000 in
private theorem checked49408_49472 : ∀ i, 49408 ≤ i → i < 49472 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 49408) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked49472_49536 : ∀ i, 49472 ≤ i → i < 49536 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 49472) (count := 64) rfl

private theorem checked49408_49536 : ∀ i, 49408 ≤ i → i < 49536 → checkLeaf grouped i = true :=
  replay_split checked49408_49472 checked49472_49536

set_option maxHeartbeats 600000 in
private theorem checked49536_49600 : ∀ i, 49536 ≤ i → i < 49600 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 49536) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked49600_49664 : ∀ i, 49600 ≤ i → i < 49664 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 49600) (count := 64) rfl

private theorem checked49536_49664 : ∀ i, 49536 ≤ i → i < 49664 → checkLeaf grouped i = true :=
  replay_split checked49536_49600 checked49600_49664

private theorem checked49408_49664 : ∀ i, 49408 ≤ i → i < 49664 → checkLeaf grouped i = true :=
  replay_split checked49408_49536 checked49536_49664

private theorem checked49152_49664 : ∀ i, 49152 ≤ i → i < 49664 → checkLeaf grouped i = true :=
  replay_split checked49152_49408 checked49408_49664

set_option maxHeartbeats 600000 in
private theorem checked49664_49728 : ∀ i, 49664 ≤ i → i < 49728 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 49664) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked49728_49792 : ∀ i, 49728 ≤ i → i < 49792 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 49728) (count := 64) rfl

private theorem checked49664_49792 : ∀ i, 49664 ≤ i → i < 49792 → checkLeaf grouped i = true :=
  replay_split checked49664_49728 checked49728_49792

set_option maxHeartbeats 600000 in
private theorem checked49792_49856 : ∀ i, 49792 ≤ i → i < 49856 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 49792) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked49856_49920 : ∀ i, 49856 ≤ i → i < 49920 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 49856) (count := 64) rfl

private theorem checked49792_49920 : ∀ i, 49792 ≤ i → i < 49920 → checkLeaf grouped i = true :=
  replay_split checked49792_49856 checked49856_49920

private theorem checked49664_49920 : ∀ i, 49664 ≤ i → i < 49920 → checkLeaf grouped i = true :=
  replay_split checked49664_49792 checked49792_49920

set_option maxHeartbeats 600000 in
private theorem checked49920_49984 : ∀ i, 49920 ≤ i → i < 49984 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 49920) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked49984_50048 : ∀ i, 49984 ≤ i → i < 50048 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 49984) (count := 64) rfl

private theorem checked49920_50048 : ∀ i, 49920 ≤ i → i < 50048 → checkLeaf grouped i = true :=
  replay_split checked49920_49984 checked49984_50048

set_option maxHeartbeats 600000 in
private theorem checked50048_50112 : ∀ i, 50048 ≤ i → i < 50112 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 50048) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked50112_50176 : ∀ i, 50112 ≤ i → i < 50176 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 50112) (count := 64) rfl

private theorem checked50048_50176 : ∀ i, 50048 ≤ i → i < 50176 → checkLeaf grouped i = true :=
  replay_split checked50048_50112 checked50112_50176

private theorem checked49920_50176 : ∀ i, 49920 ≤ i → i < 50176 → checkLeaf grouped i = true :=
  replay_split checked49920_50048 checked50048_50176

private theorem checked49664_50176 : ∀ i, 49664 ≤ i → i < 50176 → checkLeaf grouped i = true :=
  replay_split checked49664_49920 checked49920_50176

private theorem checked49152_50176 : ∀ i, 49152 ≤ i → i < 50176 → checkLeaf grouped i = true :=
  replay_split checked49152_49664 checked49664_50176

set_option maxHeartbeats 600000 in
private theorem checked50176_50240 : ∀ i, 50176 ≤ i → i < 50240 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 50176) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked50240_50304 : ∀ i, 50240 ≤ i → i < 50304 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 50240) (count := 64) rfl

private theorem checked50176_50304 : ∀ i, 50176 ≤ i → i < 50304 → checkLeaf grouped i = true :=
  replay_split checked50176_50240 checked50240_50304

set_option maxHeartbeats 600000 in
private theorem checked50304_50368 : ∀ i, 50304 ≤ i → i < 50368 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 50304) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked50368_50432 : ∀ i, 50368 ≤ i → i < 50432 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 50368) (count := 64) rfl

private theorem checked50304_50432 : ∀ i, 50304 ≤ i → i < 50432 → checkLeaf grouped i = true :=
  replay_split checked50304_50368 checked50368_50432

private theorem checked50176_50432 : ∀ i, 50176 ≤ i → i < 50432 → checkLeaf grouped i = true :=
  replay_split checked50176_50304 checked50304_50432

set_option maxHeartbeats 600000 in
private theorem checked50432_50496 : ∀ i, 50432 ≤ i → i < 50496 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 50432) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked50496_50560 : ∀ i, 50496 ≤ i → i < 50560 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 50496) (count := 64) rfl

private theorem checked50432_50560 : ∀ i, 50432 ≤ i → i < 50560 → checkLeaf grouped i = true :=
  replay_split checked50432_50496 checked50496_50560

set_option maxHeartbeats 600000 in
private theorem checked50560_50624 : ∀ i, 50560 ≤ i → i < 50624 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 50560) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked50624_50688 : ∀ i, 50624 ≤ i → i < 50688 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 50624) (count := 64) rfl

private theorem checked50560_50688 : ∀ i, 50560 ≤ i → i < 50688 → checkLeaf grouped i = true :=
  replay_split checked50560_50624 checked50624_50688

private theorem checked50432_50688 : ∀ i, 50432 ≤ i → i < 50688 → checkLeaf grouped i = true :=
  replay_split checked50432_50560 checked50560_50688

private theorem checked50176_50688 : ∀ i, 50176 ≤ i → i < 50688 → checkLeaf grouped i = true :=
  replay_split checked50176_50432 checked50432_50688

set_option maxHeartbeats 600000 in
private theorem checked50688_50752 : ∀ i, 50688 ≤ i → i < 50752 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 50688) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked50752_50816 : ∀ i, 50752 ≤ i → i < 50816 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 50752) (count := 64) rfl

private theorem checked50688_50816 : ∀ i, 50688 ≤ i → i < 50816 → checkLeaf grouped i = true :=
  replay_split checked50688_50752 checked50752_50816

set_option maxHeartbeats 600000 in
private theorem checked50816_50880 : ∀ i, 50816 ≤ i → i < 50880 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 50816) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked50880_50944 : ∀ i, 50880 ≤ i → i < 50944 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 50880) (count := 64) rfl

private theorem checked50816_50944 : ∀ i, 50816 ≤ i → i < 50944 → checkLeaf grouped i = true :=
  replay_split checked50816_50880 checked50880_50944

private theorem checked50688_50944 : ∀ i, 50688 ≤ i → i < 50944 → checkLeaf grouped i = true :=
  replay_split checked50688_50816 checked50816_50944

set_option maxHeartbeats 600000 in
private theorem checked50944_51008 : ∀ i, 50944 ≤ i → i < 51008 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 50944) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked51008_51072 : ∀ i, 51008 ≤ i → i < 51072 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 51008) (count := 64) rfl

private theorem checked50944_51072 : ∀ i, 50944 ≤ i → i < 51072 → checkLeaf grouped i = true :=
  replay_split checked50944_51008 checked51008_51072

set_option maxHeartbeats 600000 in
private theorem checked51072_51136 : ∀ i, 51072 ≤ i → i < 51136 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 51072) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked51136_51200 : ∀ i, 51136 ≤ i → i < 51200 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 51136) (count := 64) rfl

private theorem checked51072_51200 : ∀ i, 51072 ≤ i → i < 51200 → checkLeaf grouped i = true :=
  replay_split checked51072_51136 checked51136_51200

private theorem checked50944_51200 : ∀ i, 50944 ≤ i → i < 51200 → checkLeaf grouped i = true :=
  replay_split checked50944_51072 checked51072_51200

private theorem checked50688_51200 : ∀ i, 50688 ≤ i → i < 51200 → checkLeaf grouped i = true :=
  replay_split checked50688_50944 checked50944_51200

private theorem checked50176_51200 : ∀ i, 50176 ≤ i → i < 51200 → checkLeaf grouped i = true :=
  replay_split checked50176_50688 checked50688_51200

theorem checked49152_51200 : ∀ i, 49152 ≤ i → i < 51200 → checkLeaf grouped i = true :=
  replay_split checked49152_50176 checked50176_51200

set_option linter.style.longLine.maxLineLength 261

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Leaves49152
