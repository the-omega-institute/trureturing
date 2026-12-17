/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Leaves/Block03/Leaves61440
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Upper.forces_ten; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Leaves/Block03/Leaves61440.checked61440_63488
   digest: Check leaves61440 in the prefix replay for EwCW. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Leaves61440

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 600000 in
private theorem checked61440_61504 : ∀ i, 61440 ≤ i → i < 61504 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 61440) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked61504_61568 : ∀ i, 61504 ≤ i → i < 61568 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 61504) (count := 64) rfl

private theorem checked61440_61568 : ∀ i, 61440 ≤ i → i < 61568 → checkLeaf grouped i = true :=
  replay_split checked61440_61504 checked61504_61568

set_option maxHeartbeats 600000 in
private theorem checked61568_61632 : ∀ i, 61568 ≤ i → i < 61632 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 61568) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked61632_61696 : ∀ i, 61632 ≤ i → i < 61696 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 61632) (count := 64) rfl

private theorem checked61568_61696 : ∀ i, 61568 ≤ i → i < 61696 → checkLeaf grouped i = true :=
  replay_split checked61568_61632 checked61632_61696

private theorem checked61440_61696 : ∀ i, 61440 ≤ i → i < 61696 → checkLeaf grouped i = true :=
  replay_split checked61440_61568 checked61568_61696

set_option maxHeartbeats 600000 in
private theorem checked61696_61760 : ∀ i, 61696 ≤ i → i < 61760 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 61696) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked61760_61824 : ∀ i, 61760 ≤ i → i < 61824 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 61760) (count := 64) rfl

private theorem checked61696_61824 : ∀ i, 61696 ≤ i → i < 61824 → checkLeaf grouped i = true :=
  replay_split checked61696_61760 checked61760_61824

set_option maxHeartbeats 600000 in
private theorem checked61824_61888 : ∀ i, 61824 ≤ i → i < 61888 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 61824) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked61888_61952 : ∀ i, 61888 ≤ i → i < 61952 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 61888) (count := 64) rfl

private theorem checked61824_61952 : ∀ i, 61824 ≤ i → i < 61952 → checkLeaf grouped i = true :=
  replay_split checked61824_61888 checked61888_61952

private theorem checked61696_61952 : ∀ i, 61696 ≤ i → i < 61952 → checkLeaf grouped i = true :=
  replay_split checked61696_61824 checked61824_61952

private theorem checked61440_61952 : ∀ i, 61440 ≤ i → i < 61952 → checkLeaf grouped i = true :=
  replay_split checked61440_61696 checked61696_61952

set_option maxHeartbeats 600000 in
private theorem checked61952_62016 : ∀ i, 61952 ≤ i → i < 62016 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 61952) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked62016_62080 : ∀ i, 62016 ≤ i → i < 62080 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 62016) (count := 64) rfl

private theorem checked61952_62080 : ∀ i, 61952 ≤ i → i < 62080 → checkLeaf grouped i = true :=
  replay_split checked61952_62016 checked62016_62080

set_option maxHeartbeats 600000 in
private theorem checked62080_62144 : ∀ i, 62080 ≤ i → i < 62144 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 62080) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked62144_62208 : ∀ i, 62144 ≤ i → i < 62208 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 62144) (count := 64) rfl

private theorem checked62080_62208 : ∀ i, 62080 ≤ i → i < 62208 → checkLeaf grouped i = true :=
  replay_split checked62080_62144 checked62144_62208

private theorem checked61952_62208 : ∀ i, 61952 ≤ i → i < 62208 → checkLeaf grouped i = true :=
  replay_split checked61952_62080 checked62080_62208

set_option maxHeartbeats 600000 in
private theorem checked62208_62272 : ∀ i, 62208 ≤ i → i < 62272 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 62208) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked62272_62336 : ∀ i, 62272 ≤ i → i < 62336 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 62272) (count := 64) rfl

private theorem checked62208_62336 : ∀ i, 62208 ≤ i → i < 62336 → checkLeaf grouped i = true :=
  replay_split checked62208_62272 checked62272_62336

set_option maxHeartbeats 600000 in
private theorem checked62336_62400 : ∀ i, 62336 ≤ i → i < 62400 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 62336) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked62400_62464 : ∀ i, 62400 ≤ i → i < 62464 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 62400) (count := 64) rfl

private theorem checked62336_62464 : ∀ i, 62336 ≤ i → i < 62464 → checkLeaf grouped i = true :=
  replay_split checked62336_62400 checked62400_62464

private theorem checked62208_62464 : ∀ i, 62208 ≤ i → i < 62464 → checkLeaf grouped i = true :=
  replay_split checked62208_62336 checked62336_62464

private theorem checked61952_62464 : ∀ i, 61952 ≤ i → i < 62464 → checkLeaf grouped i = true :=
  replay_split checked61952_62208 checked62208_62464

private theorem checked61440_62464 : ∀ i, 61440 ≤ i → i < 62464 → checkLeaf grouped i = true :=
  replay_split checked61440_61952 checked61952_62464

set_option maxHeartbeats 600000 in
private theorem checked62464_62528 : ∀ i, 62464 ≤ i → i < 62528 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 62464) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked62528_62592 : ∀ i, 62528 ≤ i → i < 62592 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 62528) (count := 64) rfl

private theorem checked62464_62592 : ∀ i, 62464 ≤ i → i < 62592 → checkLeaf grouped i = true :=
  replay_split checked62464_62528 checked62528_62592

set_option maxHeartbeats 600000 in
private theorem checked62592_62656 : ∀ i, 62592 ≤ i → i < 62656 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 62592) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked62656_62720 : ∀ i, 62656 ≤ i → i < 62720 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 62656) (count := 64) rfl

private theorem checked62592_62720 : ∀ i, 62592 ≤ i → i < 62720 → checkLeaf grouped i = true :=
  replay_split checked62592_62656 checked62656_62720

private theorem checked62464_62720 : ∀ i, 62464 ≤ i → i < 62720 → checkLeaf grouped i = true :=
  replay_split checked62464_62592 checked62592_62720

set_option maxHeartbeats 600000 in
private theorem checked62720_62784 : ∀ i, 62720 ≤ i → i < 62784 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 62720) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked62784_62848 : ∀ i, 62784 ≤ i → i < 62848 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 62784) (count := 64) rfl

private theorem checked62720_62848 : ∀ i, 62720 ≤ i → i < 62848 → checkLeaf grouped i = true :=
  replay_split checked62720_62784 checked62784_62848

set_option maxHeartbeats 600000 in
private theorem checked62848_62912 : ∀ i, 62848 ≤ i → i < 62912 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 62848) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked62912_62976 : ∀ i, 62912 ≤ i → i < 62976 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 62912) (count := 64) rfl

private theorem checked62848_62976 : ∀ i, 62848 ≤ i → i < 62976 → checkLeaf grouped i = true :=
  replay_split checked62848_62912 checked62912_62976

private theorem checked62720_62976 : ∀ i, 62720 ≤ i → i < 62976 → checkLeaf grouped i = true :=
  replay_split checked62720_62848 checked62848_62976

private theorem checked62464_62976 : ∀ i, 62464 ≤ i → i < 62976 → checkLeaf grouped i = true :=
  replay_split checked62464_62720 checked62720_62976

set_option maxHeartbeats 600000 in
private theorem checked62976_63040 : ∀ i, 62976 ≤ i → i < 63040 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 62976) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked63040_63104 : ∀ i, 63040 ≤ i → i < 63104 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 63040) (count := 64) rfl

private theorem checked62976_63104 : ∀ i, 62976 ≤ i → i < 63104 → checkLeaf grouped i = true :=
  replay_split checked62976_63040 checked63040_63104

set_option maxHeartbeats 600000 in
private theorem checked63104_63168 : ∀ i, 63104 ≤ i → i < 63168 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 63104) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked63168_63232 : ∀ i, 63168 ≤ i → i < 63232 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 63168) (count := 64) rfl

private theorem checked63104_63232 : ∀ i, 63104 ≤ i → i < 63232 → checkLeaf grouped i = true :=
  replay_split checked63104_63168 checked63168_63232

private theorem checked62976_63232 : ∀ i, 62976 ≤ i → i < 63232 → checkLeaf grouped i = true :=
  replay_split checked62976_63104 checked63104_63232

set_option maxHeartbeats 600000 in
private theorem checked63232_63296 : ∀ i, 63232 ≤ i → i < 63296 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 63232) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked63296_63360 : ∀ i, 63296 ≤ i → i < 63360 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 63296) (count := 64) rfl

private theorem checked63232_63360 : ∀ i, 63232 ≤ i → i < 63360 → checkLeaf grouped i = true :=
  replay_split checked63232_63296 checked63296_63360

set_option maxHeartbeats 600000 in
private theorem checked63360_63424 : ∀ i, 63360 ≤ i → i < 63424 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 63360) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked63424_63488 : ∀ i, 63424 ≤ i → i < 63488 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 63424) (count := 64) rfl

private theorem checked63360_63488 : ∀ i, 63360 ≤ i → i < 63488 → checkLeaf grouped i = true :=
  replay_split checked63360_63424 checked63424_63488

private theorem checked63232_63488 : ∀ i, 63232 ≤ i → i < 63488 → checkLeaf grouped i = true :=
  replay_split checked63232_63360 checked63360_63488

private theorem checked62976_63488 : ∀ i, 62976 ≤ i → i < 63488 → checkLeaf grouped i = true :=
  replay_split checked62976_63232 checked63232_63488

private theorem checked62464_63488 : ∀ i, 62464 ≤ i → i < 63488 → checkLeaf grouped i = true :=
  replay_split checked62464_62976 checked62976_63488

theorem checked61440_63488 : ∀ i, 61440 ≤ i → i < 63488 → checkLeaf grouped i = true :=
  replay_split checked61440_62464 checked62464_63488

set_option linter.style.longLine.maxLineLength 261

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Leaves61440
