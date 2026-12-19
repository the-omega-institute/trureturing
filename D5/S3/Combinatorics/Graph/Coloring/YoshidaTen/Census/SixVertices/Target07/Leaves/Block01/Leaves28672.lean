/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Leaves/Block01/Leaves28672
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Upper.forces_ten; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Leaves/Block01/Leaves28672.checked28672_30720
   digest: Check leaves28672 in the prefix replay for EwCW. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Leaves28672

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 600000 in
private theorem checked28672_28736 : ∀ i, 28672 ≤ i → i < 28736 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 28672) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked28736_28800 : ∀ i, 28736 ≤ i → i < 28800 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 28736) (count := 64) rfl

private theorem checked28672_28800 : ∀ i, 28672 ≤ i → i < 28800 → checkLeaf grouped i = true :=
  replay_split checked28672_28736 checked28736_28800

set_option maxHeartbeats 600000 in
private theorem checked28800_28864 : ∀ i, 28800 ≤ i → i < 28864 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 28800) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked28864_28928 : ∀ i, 28864 ≤ i → i < 28928 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 28864) (count := 64) rfl

private theorem checked28800_28928 : ∀ i, 28800 ≤ i → i < 28928 → checkLeaf grouped i = true :=
  replay_split checked28800_28864 checked28864_28928

private theorem checked28672_28928 : ∀ i, 28672 ≤ i → i < 28928 → checkLeaf grouped i = true :=
  replay_split checked28672_28800 checked28800_28928

set_option maxHeartbeats 600000 in
private theorem checked28928_28992 : ∀ i, 28928 ≤ i → i < 28992 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 28928) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked28992_29056 : ∀ i, 28992 ≤ i → i < 29056 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 28992) (count := 64) rfl

private theorem checked28928_29056 : ∀ i, 28928 ≤ i → i < 29056 → checkLeaf grouped i = true :=
  replay_split checked28928_28992 checked28992_29056

set_option maxHeartbeats 600000 in
private theorem checked29056_29120 : ∀ i, 29056 ≤ i → i < 29120 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 29056) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked29120_29184 : ∀ i, 29120 ≤ i → i < 29184 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 29120) (count := 64) rfl

private theorem checked29056_29184 : ∀ i, 29056 ≤ i → i < 29184 → checkLeaf grouped i = true :=
  replay_split checked29056_29120 checked29120_29184

private theorem checked28928_29184 : ∀ i, 28928 ≤ i → i < 29184 → checkLeaf grouped i = true :=
  replay_split checked28928_29056 checked29056_29184

private theorem checked28672_29184 : ∀ i, 28672 ≤ i → i < 29184 → checkLeaf grouped i = true :=
  replay_split checked28672_28928 checked28928_29184

set_option maxHeartbeats 600000 in
private theorem checked29184_29248 : ∀ i, 29184 ≤ i → i < 29248 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 29184) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked29248_29312 : ∀ i, 29248 ≤ i → i < 29312 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 29248) (count := 64) rfl

private theorem checked29184_29312 : ∀ i, 29184 ≤ i → i < 29312 → checkLeaf grouped i = true :=
  replay_split checked29184_29248 checked29248_29312

set_option maxHeartbeats 600000 in
private theorem checked29312_29376 : ∀ i, 29312 ≤ i → i < 29376 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 29312) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked29376_29440 : ∀ i, 29376 ≤ i → i < 29440 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 29376) (count := 64) rfl

private theorem checked29312_29440 : ∀ i, 29312 ≤ i → i < 29440 → checkLeaf grouped i = true :=
  replay_split checked29312_29376 checked29376_29440

private theorem checked29184_29440 : ∀ i, 29184 ≤ i → i < 29440 → checkLeaf grouped i = true :=
  replay_split checked29184_29312 checked29312_29440

set_option maxHeartbeats 600000 in
private theorem checked29440_29504 : ∀ i, 29440 ≤ i → i < 29504 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 29440) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked29504_29568 : ∀ i, 29504 ≤ i → i < 29568 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 29504) (count := 64) rfl

private theorem checked29440_29568 : ∀ i, 29440 ≤ i → i < 29568 → checkLeaf grouped i = true :=
  replay_split checked29440_29504 checked29504_29568

set_option maxHeartbeats 600000 in
private theorem checked29568_29632 : ∀ i, 29568 ≤ i → i < 29632 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 29568) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked29632_29696 : ∀ i, 29632 ≤ i → i < 29696 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 29632) (count := 64) rfl

private theorem checked29568_29696 : ∀ i, 29568 ≤ i → i < 29696 → checkLeaf grouped i = true :=
  replay_split checked29568_29632 checked29632_29696

private theorem checked29440_29696 : ∀ i, 29440 ≤ i → i < 29696 → checkLeaf grouped i = true :=
  replay_split checked29440_29568 checked29568_29696

private theorem checked29184_29696 : ∀ i, 29184 ≤ i → i < 29696 → checkLeaf grouped i = true :=
  replay_split checked29184_29440 checked29440_29696

private theorem checked28672_29696 : ∀ i, 28672 ≤ i → i < 29696 → checkLeaf grouped i = true :=
  replay_split checked28672_29184 checked29184_29696

set_option maxHeartbeats 600000 in
private theorem checked29696_29760 : ∀ i, 29696 ≤ i → i < 29760 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 29696) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked29760_29824 : ∀ i, 29760 ≤ i → i < 29824 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 29760) (count := 64) rfl

private theorem checked29696_29824 : ∀ i, 29696 ≤ i → i < 29824 → checkLeaf grouped i = true :=
  replay_split checked29696_29760 checked29760_29824

set_option maxHeartbeats 600000 in
private theorem checked29824_29888 : ∀ i, 29824 ≤ i → i < 29888 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 29824) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked29888_29952 : ∀ i, 29888 ≤ i → i < 29952 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 29888) (count := 64) rfl

private theorem checked29824_29952 : ∀ i, 29824 ≤ i → i < 29952 → checkLeaf grouped i = true :=
  replay_split checked29824_29888 checked29888_29952

private theorem checked29696_29952 : ∀ i, 29696 ≤ i → i < 29952 → checkLeaf grouped i = true :=
  replay_split checked29696_29824 checked29824_29952

set_option maxHeartbeats 600000 in
private theorem checked29952_30016 : ∀ i, 29952 ≤ i → i < 30016 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 29952) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked30016_30080 : ∀ i, 30016 ≤ i → i < 30080 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 30016) (count := 64) rfl

private theorem checked29952_30080 : ∀ i, 29952 ≤ i → i < 30080 → checkLeaf grouped i = true :=
  replay_split checked29952_30016 checked30016_30080

set_option maxHeartbeats 600000 in
private theorem checked30080_30144 : ∀ i, 30080 ≤ i → i < 30144 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 30080) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked30144_30208 : ∀ i, 30144 ≤ i → i < 30208 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 30144) (count := 64) rfl

private theorem checked30080_30208 : ∀ i, 30080 ≤ i → i < 30208 → checkLeaf grouped i = true :=
  replay_split checked30080_30144 checked30144_30208

private theorem checked29952_30208 : ∀ i, 29952 ≤ i → i < 30208 → checkLeaf grouped i = true :=
  replay_split checked29952_30080 checked30080_30208

private theorem checked29696_30208 : ∀ i, 29696 ≤ i → i < 30208 → checkLeaf grouped i = true :=
  replay_split checked29696_29952 checked29952_30208

set_option maxHeartbeats 600000 in
private theorem checked30208_30272 : ∀ i, 30208 ≤ i → i < 30272 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 30208) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked30272_30336 : ∀ i, 30272 ≤ i → i < 30336 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 30272) (count := 64) rfl

private theorem checked30208_30336 : ∀ i, 30208 ≤ i → i < 30336 → checkLeaf grouped i = true :=
  replay_split checked30208_30272 checked30272_30336

set_option maxHeartbeats 600000 in
private theorem checked30336_30400 : ∀ i, 30336 ≤ i → i < 30400 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 30336) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked30400_30464 : ∀ i, 30400 ≤ i → i < 30464 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 30400) (count := 64) rfl

private theorem checked30336_30464 : ∀ i, 30336 ≤ i → i < 30464 → checkLeaf grouped i = true :=
  replay_split checked30336_30400 checked30400_30464

private theorem checked30208_30464 : ∀ i, 30208 ≤ i → i < 30464 → checkLeaf grouped i = true :=
  replay_split checked30208_30336 checked30336_30464

set_option maxHeartbeats 600000 in
private theorem checked30464_30528 : ∀ i, 30464 ≤ i → i < 30528 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 30464) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked30528_30592 : ∀ i, 30528 ≤ i → i < 30592 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 30528) (count := 64) rfl

private theorem checked30464_30592 : ∀ i, 30464 ≤ i → i < 30592 → checkLeaf grouped i = true :=
  replay_split checked30464_30528 checked30528_30592

set_option maxHeartbeats 600000 in
private theorem checked30592_30656 : ∀ i, 30592 ≤ i → i < 30656 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 30592) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked30656_30720 : ∀ i, 30656 ≤ i → i < 30720 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 30656) (count := 64) rfl

private theorem checked30592_30720 : ∀ i, 30592 ≤ i → i < 30720 → checkLeaf grouped i = true :=
  replay_split checked30592_30656 checked30656_30720

private theorem checked30464_30720 : ∀ i, 30464 ≤ i → i < 30720 → checkLeaf grouped i = true :=
  replay_split checked30464_30592 checked30592_30720

private theorem checked30208_30720 : ∀ i, 30208 ≤ i → i < 30720 → checkLeaf grouped i = true :=
  replay_split checked30208_30464 checked30464_30720

private theorem checked29696_30720 : ∀ i, 29696 ≤ i → i < 30720 → checkLeaf grouped i = true :=
  replay_split checked29696_30208 checked30208_30720

theorem checked28672_30720 : ∀ i, 28672 ≤ i → i < 30720 → checkLeaf grouped i = true :=
  replay_split checked28672_29696 checked29696_30720

set_option linter.style.longLine.maxLineLength 261

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Leaves28672
