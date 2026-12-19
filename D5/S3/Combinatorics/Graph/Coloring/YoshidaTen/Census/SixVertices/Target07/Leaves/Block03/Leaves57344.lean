/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Leaves/Block03/Leaves57344
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Upper.forces_ten; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Leaves/Block03/Leaves57344.checked57344_59392
   digest: Check leaves57344 in the prefix replay for EwCW. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Leaves57344

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 600000 in
private theorem checked57344_57408 : ∀ i, 57344 ≤ i → i < 57408 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 57344) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked57408_57472 : ∀ i, 57408 ≤ i → i < 57472 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 57408) (count := 64) rfl

private theorem checked57344_57472 : ∀ i, 57344 ≤ i → i < 57472 → checkLeaf grouped i = true :=
  replay_split checked57344_57408 checked57408_57472

set_option maxHeartbeats 600000 in
private theorem checked57472_57536 : ∀ i, 57472 ≤ i → i < 57536 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 57472) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked57536_57600 : ∀ i, 57536 ≤ i → i < 57600 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 57536) (count := 64) rfl

private theorem checked57472_57600 : ∀ i, 57472 ≤ i → i < 57600 → checkLeaf grouped i = true :=
  replay_split checked57472_57536 checked57536_57600

private theorem checked57344_57600 : ∀ i, 57344 ≤ i → i < 57600 → checkLeaf grouped i = true :=
  replay_split checked57344_57472 checked57472_57600

set_option maxHeartbeats 600000 in
private theorem checked57600_57664 : ∀ i, 57600 ≤ i → i < 57664 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 57600) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked57664_57728 : ∀ i, 57664 ≤ i → i < 57728 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 57664) (count := 64) rfl

private theorem checked57600_57728 : ∀ i, 57600 ≤ i → i < 57728 → checkLeaf grouped i = true :=
  replay_split checked57600_57664 checked57664_57728

set_option maxHeartbeats 600000 in
private theorem checked57728_57792 : ∀ i, 57728 ≤ i → i < 57792 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 57728) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked57792_57856 : ∀ i, 57792 ≤ i → i < 57856 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 57792) (count := 64) rfl

private theorem checked57728_57856 : ∀ i, 57728 ≤ i → i < 57856 → checkLeaf grouped i = true :=
  replay_split checked57728_57792 checked57792_57856

private theorem checked57600_57856 : ∀ i, 57600 ≤ i → i < 57856 → checkLeaf grouped i = true :=
  replay_split checked57600_57728 checked57728_57856

private theorem checked57344_57856 : ∀ i, 57344 ≤ i → i < 57856 → checkLeaf grouped i = true :=
  replay_split checked57344_57600 checked57600_57856

set_option maxHeartbeats 600000 in
private theorem checked57856_57920 : ∀ i, 57856 ≤ i → i < 57920 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 57856) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked57920_57984 : ∀ i, 57920 ≤ i → i < 57984 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 57920) (count := 64) rfl

private theorem checked57856_57984 : ∀ i, 57856 ≤ i → i < 57984 → checkLeaf grouped i = true :=
  replay_split checked57856_57920 checked57920_57984

set_option maxHeartbeats 600000 in
private theorem checked57984_58048 : ∀ i, 57984 ≤ i → i < 58048 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 57984) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked58048_58112 : ∀ i, 58048 ≤ i → i < 58112 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 58048) (count := 64) rfl

private theorem checked57984_58112 : ∀ i, 57984 ≤ i → i < 58112 → checkLeaf grouped i = true :=
  replay_split checked57984_58048 checked58048_58112

private theorem checked57856_58112 : ∀ i, 57856 ≤ i → i < 58112 → checkLeaf grouped i = true :=
  replay_split checked57856_57984 checked57984_58112

set_option maxHeartbeats 600000 in
private theorem checked58112_58176 : ∀ i, 58112 ≤ i → i < 58176 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 58112) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked58176_58240 : ∀ i, 58176 ≤ i → i < 58240 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 58176) (count := 64) rfl

private theorem checked58112_58240 : ∀ i, 58112 ≤ i → i < 58240 → checkLeaf grouped i = true :=
  replay_split checked58112_58176 checked58176_58240

set_option maxHeartbeats 600000 in
private theorem checked58240_58304 : ∀ i, 58240 ≤ i → i < 58304 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 58240) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked58304_58368 : ∀ i, 58304 ≤ i → i < 58368 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 58304) (count := 64) rfl

private theorem checked58240_58368 : ∀ i, 58240 ≤ i → i < 58368 → checkLeaf grouped i = true :=
  replay_split checked58240_58304 checked58304_58368

private theorem checked58112_58368 : ∀ i, 58112 ≤ i → i < 58368 → checkLeaf grouped i = true :=
  replay_split checked58112_58240 checked58240_58368

private theorem checked57856_58368 : ∀ i, 57856 ≤ i → i < 58368 → checkLeaf grouped i = true :=
  replay_split checked57856_58112 checked58112_58368

private theorem checked57344_58368 : ∀ i, 57344 ≤ i → i < 58368 → checkLeaf grouped i = true :=
  replay_split checked57344_57856 checked57856_58368

set_option maxHeartbeats 600000 in
private theorem checked58368_58432 : ∀ i, 58368 ≤ i → i < 58432 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 58368) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked58432_58496 : ∀ i, 58432 ≤ i → i < 58496 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 58432) (count := 64) rfl

private theorem checked58368_58496 : ∀ i, 58368 ≤ i → i < 58496 → checkLeaf grouped i = true :=
  replay_split checked58368_58432 checked58432_58496

set_option maxHeartbeats 600000 in
private theorem checked58496_58560 : ∀ i, 58496 ≤ i → i < 58560 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 58496) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked58560_58624 : ∀ i, 58560 ≤ i → i < 58624 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 58560) (count := 64) rfl

private theorem checked58496_58624 : ∀ i, 58496 ≤ i → i < 58624 → checkLeaf grouped i = true :=
  replay_split checked58496_58560 checked58560_58624

private theorem checked58368_58624 : ∀ i, 58368 ≤ i → i < 58624 → checkLeaf grouped i = true :=
  replay_split checked58368_58496 checked58496_58624

set_option maxHeartbeats 600000 in
private theorem checked58624_58688 : ∀ i, 58624 ≤ i → i < 58688 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 58624) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked58688_58752 : ∀ i, 58688 ≤ i → i < 58752 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 58688) (count := 64) rfl

private theorem checked58624_58752 : ∀ i, 58624 ≤ i → i < 58752 → checkLeaf grouped i = true :=
  replay_split checked58624_58688 checked58688_58752

set_option maxHeartbeats 600000 in
private theorem checked58752_58816 : ∀ i, 58752 ≤ i → i < 58816 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 58752) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked58816_58880 : ∀ i, 58816 ≤ i → i < 58880 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 58816) (count := 64) rfl

private theorem checked58752_58880 : ∀ i, 58752 ≤ i → i < 58880 → checkLeaf grouped i = true :=
  replay_split checked58752_58816 checked58816_58880

private theorem checked58624_58880 : ∀ i, 58624 ≤ i → i < 58880 → checkLeaf grouped i = true :=
  replay_split checked58624_58752 checked58752_58880

private theorem checked58368_58880 : ∀ i, 58368 ≤ i → i < 58880 → checkLeaf grouped i = true :=
  replay_split checked58368_58624 checked58624_58880

set_option maxHeartbeats 600000 in
private theorem checked58880_58944 : ∀ i, 58880 ≤ i → i < 58944 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 58880) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked58944_59008 : ∀ i, 58944 ≤ i → i < 59008 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 58944) (count := 64) rfl

private theorem checked58880_59008 : ∀ i, 58880 ≤ i → i < 59008 → checkLeaf grouped i = true :=
  replay_split checked58880_58944 checked58944_59008

set_option maxHeartbeats 600000 in
private theorem checked59008_59072 : ∀ i, 59008 ≤ i → i < 59072 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 59008) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked59072_59136 : ∀ i, 59072 ≤ i → i < 59136 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 59072) (count := 64) rfl

private theorem checked59008_59136 : ∀ i, 59008 ≤ i → i < 59136 → checkLeaf grouped i = true :=
  replay_split checked59008_59072 checked59072_59136

private theorem checked58880_59136 : ∀ i, 58880 ≤ i → i < 59136 → checkLeaf grouped i = true :=
  replay_split checked58880_59008 checked59008_59136

set_option maxHeartbeats 600000 in
private theorem checked59136_59200 : ∀ i, 59136 ≤ i → i < 59200 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 59136) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked59200_59264 : ∀ i, 59200 ≤ i → i < 59264 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 59200) (count := 64) rfl

private theorem checked59136_59264 : ∀ i, 59136 ≤ i → i < 59264 → checkLeaf grouped i = true :=
  replay_split checked59136_59200 checked59200_59264

set_option maxHeartbeats 600000 in
private theorem checked59264_59328 : ∀ i, 59264 ≤ i → i < 59328 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 59264) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked59328_59392 : ∀ i, 59328 ≤ i → i < 59392 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 59328) (count := 64) rfl

private theorem checked59264_59392 : ∀ i, 59264 ≤ i → i < 59392 → checkLeaf grouped i = true :=
  replay_split checked59264_59328 checked59328_59392

private theorem checked59136_59392 : ∀ i, 59136 ≤ i → i < 59392 → checkLeaf grouped i = true :=
  replay_split checked59136_59264 checked59264_59392

private theorem checked58880_59392 : ∀ i, 58880 ≤ i → i < 59392 → checkLeaf grouped i = true :=
  replay_split checked58880_59136 checked59136_59392

private theorem checked58368_59392 : ∀ i, 58368 ≤ i → i < 59392 → checkLeaf grouped i = true :=
  replay_split checked58368_58880 checked58880_59392

theorem checked57344_59392 : ∀ i, 57344 ≤ i → i < 59392 → checkLeaf grouped i = true :=
  replay_split checked57344_58368 checked58368_59392

set_option linter.style.longLine.maxLineLength 261

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Leaves57344
