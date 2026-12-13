/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Leaves/Block02/Leaves45056
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Upper.forces_ten; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Leaves/Block02/Leaves45056.checked45056_47104
   digest: Check leaves45056 in the prefix replay for EwCW. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Leaves45056

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 600000 in
private theorem checked45056_45120 : ∀ i, 45056 ≤ i → i < 45120 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 45056) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked45120_45184 : ∀ i, 45120 ≤ i → i < 45184 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 45120) (count := 64) rfl

private theorem checked45056_45184 : ∀ i, 45056 ≤ i → i < 45184 → checkLeaf grouped i = true :=
  replay_split checked45056_45120 checked45120_45184

set_option maxHeartbeats 600000 in
private theorem checked45184_45248 : ∀ i, 45184 ≤ i → i < 45248 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 45184) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked45248_45312 : ∀ i, 45248 ≤ i → i < 45312 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 45248) (count := 64) rfl

private theorem checked45184_45312 : ∀ i, 45184 ≤ i → i < 45312 → checkLeaf grouped i = true :=
  replay_split checked45184_45248 checked45248_45312

private theorem checked45056_45312 : ∀ i, 45056 ≤ i → i < 45312 → checkLeaf grouped i = true :=
  replay_split checked45056_45184 checked45184_45312

set_option maxHeartbeats 600000 in
private theorem checked45312_45376 : ∀ i, 45312 ≤ i → i < 45376 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 45312) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked45376_45440 : ∀ i, 45376 ≤ i → i < 45440 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 45376) (count := 64) rfl

private theorem checked45312_45440 : ∀ i, 45312 ≤ i → i < 45440 → checkLeaf grouped i = true :=
  replay_split checked45312_45376 checked45376_45440

set_option maxHeartbeats 600000 in
private theorem checked45440_45504 : ∀ i, 45440 ≤ i → i < 45504 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 45440) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked45504_45568 : ∀ i, 45504 ≤ i → i < 45568 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 45504) (count := 64) rfl

private theorem checked45440_45568 : ∀ i, 45440 ≤ i → i < 45568 → checkLeaf grouped i = true :=
  replay_split checked45440_45504 checked45504_45568

private theorem checked45312_45568 : ∀ i, 45312 ≤ i → i < 45568 → checkLeaf grouped i = true :=
  replay_split checked45312_45440 checked45440_45568

private theorem checked45056_45568 : ∀ i, 45056 ≤ i → i < 45568 → checkLeaf grouped i = true :=
  replay_split checked45056_45312 checked45312_45568

set_option maxHeartbeats 600000 in
private theorem checked45568_45632 : ∀ i, 45568 ≤ i → i < 45632 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 45568) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked45632_45696 : ∀ i, 45632 ≤ i → i < 45696 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 45632) (count := 64) rfl

private theorem checked45568_45696 : ∀ i, 45568 ≤ i → i < 45696 → checkLeaf grouped i = true :=
  replay_split checked45568_45632 checked45632_45696

set_option maxHeartbeats 600000 in
private theorem checked45696_45760 : ∀ i, 45696 ≤ i → i < 45760 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 45696) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked45760_45824 : ∀ i, 45760 ≤ i → i < 45824 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 45760) (count := 64) rfl

private theorem checked45696_45824 : ∀ i, 45696 ≤ i → i < 45824 → checkLeaf grouped i = true :=
  replay_split checked45696_45760 checked45760_45824

private theorem checked45568_45824 : ∀ i, 45568 ≤ i → i < 45824 → checkLeaf grouped i = true :=
  replay_split checked45568_45696 checked45696_45824

set_option maxHeartbeats 600000 in
private theorem checked45824_45888 : ∀ i, 45824 ≤ i → i < 45888 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 45824) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked45888_45952 : ∀ i, 45888 ≤ i → i < 45952 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 45888) (count := 64) rfl

private theorem checked45824_45952 : ∀ i, 45824 ≤ i → i < 45952 → checkLeaf grouped i = true :=
  replay_split checked45824_45888 checked45888_45952

set_option maxHeartbeats 600000 in
private theorem checked45952_46016 : ∀ i, 45952 ≤ i → i < 46016 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 45952) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked46016_46080 : ∀ i, 46016 ≤ i → i < 46080 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 46016) (count := 64) rfl

private theorem checked45952_46080 : ∀ i, 45952 ≤ i → i < 46080 → checkLeaf grouped i = true :=
  replay_split checked45952_46016 checked46016_46080

private theorem checked45824_46080 : ∀ i, 45824 ≤ i → i < 46080 → checkLeaf grouped i = true :=
  replay_split checked45824_45952 checked45952_46080

private theorem checked45568_46080 : ∀ i, 45568 ≤ i → i < 46080 → checkLeaf grouped i = true :=
  replay_split checked45568_45824 checked45824_46080

private theorem checked45056_46080 : ∀ i, 45056 ≤ i → i < 46080 → checkLeaf grouped i = true :=
  replay_split checked45056_45568 checked45568_46080

set_option maxHeartbeats 600000 in
private theorem checked46080_46144 : ∀ i, 46080 ≤ i → i < 46144 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 46080) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked46144_46208 : ∀ i, 46144 ≤ i → i < 46208 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 46144) (count := 64) rfl

private theorem checked46080_46208 : ∀ i, 46080 ≤ i → i < 46208 → checkLeaf grouped i = true :=
  replay_split checked46080_46144 checked46144_46208

set_option maxHeartbeats 600000 in
private theorem checked46208_46272 : ∀ i, 46208 ≤ i → i < 46272 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 46208) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked46272_46336 : ∀ i, 46272 ≤ i → i < 46336 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 46272) (count := 64) rfl

private theorem checked46208_46336 : ∀ i, 46208 ≤ i → i < 46336 → checkLeaf grouped i = true :=
  replay_split checked46208_46272 checked46272_46336

private theorem checked46080_46336 : ∀ i, 46080 ≤ i → i < 46336 → checkLeaf grouped i = true :=
  replay_split checked46080_46208 checked46208_46336

set_option maxHeartbeats 600000 in
private theorem checked46336_46400 : ∀ i, 46336 ≤ i → i < 46400 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 46336) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked46400_46464 : ∀ i, 46400 ≤ i → i < 46464 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 46400) (count := 64) rfl

private theorem checked46336_46464 : ∀ i, 46336 ≤ i → i < 46464 → checkLeaf grouped i = true :=
  replay_split checked46336_46400 checked46400_46464

set_option maxHeartbeats 600000 in
private theorem checked46464_46528 : ∀ i, 46464 ≤ i → i < 46528 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 46464) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked46528_46592 : ∀ i, 46528 ≤ i → i < 46592 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 46528) (count := 64) rfl

private theorem checked46464_46592 : ∀ i, 46464 ≤ i → i < 46592 → checkLeaf grouped i = true :=
  replay_split checked46464_46528 checked46528_46592

private theorem checked46336_46592 : ∀ i, 46336 ≤ i → i < 46592 → checkLeaf grouped i = true :=
  replay_split checked46336_46464 checked46464_46592

private theorem checked46080_46592 : ∀ i, 46080 ≤ i → i < 46592 → checkLeaf grouped i = true :=
  replay_split checked46080_46336 checked46336_46592

set_option maxHeartbeats 600000 in
private theorem checked46592_46656 : ∀ i, 46592 ≤ i → i < 46656 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 46592) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked46656_46720 : ∀ i, 46656 ≤ i → i < 46720 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 46656) (count := 64) rfl

private theorem checked46592_46720 : ∀ i, 46592 ≤ i → i < 46720 → checkLeaf grouped i = true :=
  replay_split checked46592_46656 checked46656_46720

set_option maxHeartbeats 600000 in
private theorem checked46720_46784 : ∀ i, 46720 ≤ i → i < 46784 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 46720) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked46784_46848 : ∀ i, 46784 ≤ i → i < 46848 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 46784) (count := 64) rfl

private theorem checked46720_46848 : ∀ i, 46720 ≤ i → i < 46848 → checkLeaf grouped i = true :=
  replay_split checked46720_46784 checked46784_46848

private theorem checked46592_46848 : ∀ i, 46592 ≤ i → i < 46848 → checkLeaf grouped i = true :=
  replay_split checked46592_46720 checked46720_46848

set_option maxHeartbeats 600000 in
private theorem checked46848_46912 : ∀ i, 46848 ≤ i → i < 46912 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 46848) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked46912_46976 : ∀ i, 46912 ≤ i → i < 46976 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 46912) (count := 64) rfl

private theorem checked46848_46976 : ∀ i, 46848 ≤ i → i < 46976 → checkLeaf grouped i = true :=
  replay_split checked46848_46912 checked46912_46976

set_option maxHeartbeats 600000 in
private theorem checked46976_47040 : ∀ i, 46976 ≤ i → i < 47040 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 46976) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked47040_47104 : ∀ i, 47040 ≤ i → i < 47104 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 47040) (count := 64) rfl

private theorem checked46976_47104 : ∀ i, 46976 ≤ i → i < 47104 → checkLeaf grouped i = true :=
  replay_split checked46976_47040 checked47040_47104

private theorem checked46848_47104 : ∀ i, 46848 ≤ i → i < 47104 → checkLeaf grouped i = true :=
  replay_split checked46848_46976 checked46976_47104

private theorem checked46592_47104 : ∀ i, 46592 ≤ i → i < 47104 → checkLeaf grouped i = true :=
  replay_split checked46592_46848 checked46848_47104

private theorem checked46080_47104 : ∀ i, 46080 ≤ i → i < 47104 → checkLeaf grouped i = true :=
  replay_split checked46080_46592 checked46592_47104

theorem checked45056_47104 : ∀ i, 45056 ≤ i → i < 47104 → checkLeaf grouped i = true :=
  replay_split checked45056_46080 checked46080_47104

set_option linter.style.longLine.maxLineLength 261

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Leaves45056
