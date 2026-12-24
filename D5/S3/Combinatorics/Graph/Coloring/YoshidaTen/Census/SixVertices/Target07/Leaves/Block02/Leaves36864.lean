/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Leaves/Block02/Leaves36864
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Upper.forces_ten; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Leaves/Block02/Leaves36864.checked36864_38912
   digest: Check leaves36864 in the prefix replay for EwCW. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Leaves36864

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 600000 in
private theorem checked36864_36928 : ∀ i, 36864 ≤ i → i < 36928 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 36864) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked36928_36992 : ∀ i, 36928 ≤ i → i < 36992 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 36928) (count := 64) rfl

private theorem checked36864_36992 : ∀ i, 36864 ≤ i → i < 36992 → checkLeaf grouped i = true :=
  replay_split checked36864_36928 checked36928_36992

set_option maxHeartbeats 600000 in
private theorem checked36992_37056 : ∀ i, 36992 ≤ i → i < 37056 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 36992) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked37056_37120 : ∀ i, 37056 ≤ i → i < 37120 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 37056) (count := 64) rfl

private theorem checked36992_37120 : ∀ i, 36992 ≤ i → i < 37120 → checkLeaf grouped i = true :=
  replay_split checked36992_37056 checked37056_37120

private theorem checked36864_37120 : ∀ i, 36864 ≤ i → i < 37120 → checkLeaf grouped i = true :=
  replay_split checked36864_36992 checked36992_37120

set_option maxHeartbeats 600000 in
private theorem checked37120_37184 : ∀ i, 37120 ≤ i → i < 37184 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 37120) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked37184_37248 : ∀ i, 37184 ≤ i → i < 37248 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 37184) (count := 64) rfl

private theorem checked37120_37248 : ∀ i, 37120 ≤ i → i < 37248 → checkLeaf grouped i = true :=
  replay_split checked37120_37184 checked37184_37248

set_option maxHeartbeats 600000 in
private theorem checked37248_37312 : ∀ i, 37248 ≤ i → i < 37312 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 37248) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked37312_37376 : ∀ i, 37312 ≤ i → i < 37376 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 37312) (count := 64) rfl

private theorem checked37248_37376 : ∀ i, 37248 ≤ i → i < 37376 → checkLeaf grouped i = true :=
  replay_split checked37248_37312 checked37312_37376

private theorem checked37120_37376 : ∀ i, 37120 ≤ i → i < 37376 → checkLeaf grouped i = true :=
  replay_split checked37120_37248 checked37248_37376

private theorem checked36864_37376 : ∀ i, 36864 ≤ i → i < 37376 → checkLeaf grouped i = true :=
  replay_split checked36864_37120 checked37120_37376

set_option maxHeartbeats 600000 in
private theorem checked37376_37440 : ∀ i, 37376 ≤ i → i < 37440 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 37376) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked37440_37504 : ∀ i, 37440 ≤ i → i < 37504 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 37440) (count := 64) rfl

private theorem checked37376_37504 : ∀ i, 37376 ≤ i → i < 37504 → checkLeaf grouped i = true :=
  replay_split checked37376_37440 checked37440_37504

set_option maxHeartbeats 600000 in
private theorem checked37504_37568 : ∀ i, 37504 ≤ i → i < 37568 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 37504) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked37568_37632 : ∀ i, 37568 ≤ i → i < 37632 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 37568) (count := 64) rfl

private theorem checked37504_37632 : ∀ i, 37504 ≤ i → i < 37632 → checkLeaf grouped i = true :=
  replay_split checked37504_37568 checked37568_37632

private theorem checked37376_37632 : ∀ i, 37376 ≤ i → i < 37632 → checkLeaf grouped i = true :=
  replay_split checked37376_37504 checked37504_37632

set_option maxHeartbeats 600000 in
private theorem checked37632_37696 : ∀ i, 37632 ≤ i → i < 37696 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 37632) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked37696_37760 : ∀ i, 37696 ≤ i → i < 37760 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 37696) (count := 64) rfl

private theorem checked37632_37760 : ∀ i, 37632 ≤ i → i < 37760 → checkLeaf grouped i = true :=
  replay_split checked37632_37696 checked37696_37760

set_option maxHeartbeats 600000 in
private theorem checked37760_37824 : ∀ i, 37760 ≤ i → i < 37824 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 37760) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked37824_37888 : ∀ i, 37824 ≤ i → i < 37888 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 37824) (count := 64) rfl

private theorem checked37760_37888 : ∀ i, 37760 ≤ i → i < 37888 → checkLeaf grouped i = true :=
  replay_split checked37760_37824 checked37824_37888

private theorem checked37632_37888 : ∀ i, 37632 ≤ i → i < 37888 → checkLeaf grouped i = true :=
  replay_split checked37632_37760 checked37760_37888

private theorem checked37376_37888 : ∀ i, 37376 ≤ i → i < 37888 → checkLeaf grouped i = true :=
  replay_split checked37376_37632 checked37632_37888

private theorem checked36864_37888 : ∀ i, 36864 ≤ i → i < 37888 → checkLeaf grouped i = true :=
  replay_split checked36864_37376 checked37376_37888

set_option maxHeartbeats 600000 in
private theorem checked37888_37952 : ∀ i, 37888 ≤ i → i < 37952 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 37888) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked37952_38016 : ∀ i, 37952 ≤ i → i < 38016 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 37952) (count := 64) rfl

private theorem checked37888_38016 : ∀ i, 37888 ≤ i → i < 38016 → checkLeaf grouped i = true :=
  replay_split checked37888_37952 checked37952_38016

set_option maxHeartbeats 600000 in
private theorem checked38016_38080 : ∀ i, 38016 ≤ i → i < 38080 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 38016) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked38080_38144 : ∀ i, 38080 ≤ i → i < 38144 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 38080) (count := 64) rfl

private theorem checked38016_38144 : ∀ i, 38016 ≤ i → i < 38144 → checkLeaf grouped i = true :=
  replay_split checked38016_38080 checked38080_38144

private theorem checked37888_38144 : ∀ i, 37888 ≤ i → i < 38144 → checkLeaf grouped i = true :=
  replay_split checked37888_38016 checked38016_38144

set_option maxHeartbeats 600000 in
private theorem checked38144_38208 : ∀ i, 38144 ≤ i → i < 38208 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 38144) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked38208_38272 : ∀ i, 38208 ≤ i → i < 38272 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 38208) (count := 64) rfl

private theorem checked38144_38272 : ∀ i, 38144 ≤ i → i < 38272 → checkLeaf grouped i = true :=
  replay_split checked38144_38208 checked38208_38272

set_option maxHeartbeats 600000 in
private theorem checked38272_38336 : ∀ i, 38272 ≤ i → i < 38336 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 38272) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked38336_38400 : ∀ i, 38336 ≤ i → i < 38400 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 38336) (count := 64) rfl

private theorem checked38272_38400 : ∀ i, 38272 ≤ i → i < 38400 → checkLeaf grouped i = true :=
  replay_split checked38272_38336 checked38336_38400

private theorem checked38144_38400 : ∀ i, 38144 ≤ i → i < 38400 → checkLeaf grouped i = true :=
  replay_split checked38144_38272 checked38272_38400

private theorem checked37888_38400 : ∀ i, 37888 ≤ i → i < 38400 → checkLeaf grouped i = true :=
  replay_split checked37888_38144 checked38144_38400

set_option maxHeartbeats 600000 in
private theorem checked38400_38464 : ∀ i, 38400 ≤ i → i < 38464 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 38400) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked38464_38528 : ∀ i, 38464 ≤ i → i < 38528 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 38464) (count := 64) rfl

private theorem checked38400_38528 : ∀ i, 38400 ≤ i → i < 38528 → checkLeaf grouped i = true :=
  replay_split checked38400_38464 checked38464_38528

set_option maxHeartbeats 600000 in
private theorem checked38528_38592 : ∀ i, 38528 ≤ i → i < 38592 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 38528) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked38592_38656 : ∀ i, 38592 ≤ i → i < 38656 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 38592) (count := 64) rfl

private theorem checked38528_38656 : ∀ i, 38528 ≤ i → i < 38656 → checkLeaf grouped i = true :=
  replay_split checked38528_38592 checked38592_38656

private theorem checked38400_38656 : ∀ i, 38400 ≤ i → i < 38656 → checkLeaf grouped i = true :=
  replay_split checked38400_38528 checked38528_38656

set_option maxHeartbeats 600000 in
private theorem checked38656_38720 : ∀ i, 38656 ≤ i → i < 38720 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 38656) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked38720_38784 : ∀ i, 38720 ≤ i → i < 38784 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 38720) (count := 64) rfl

private theorem checked38656_38784 : ∀ i, 38656 ≤ i → i < 38784 → checkLeaf grouped i = true :=
  replay_split checked38656_38720 checked38720_38784

set_option maxHeartbeats 600000 in
private theorem checked38784_38848 : ∀ i, 38784 ≤ i → i < 38848 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 38784) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked38848_38912 : ∀ i, 38848 ≤ i → i < 38912 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 38848) (count := 64) rfl

private theorem checked38784_38912 : ∀ i, 38784 ≤ i → i < 38912 → checkLeaf grouped i = true :=
  replay_split checked38784_38848 checked38848_38912

private theorem checked38656_38912 : ∀ i, 38656 ≤ i → i < 38912 → checkLeaf grouped i = true :=
  replay_split checked38656_38784 checked38784_38912

private theorem checked38400_38912 : ∀ i, 38400 ≤ i → i < 38912 → checkLeaf grouped i = true :=
  replay_split checked38400_38656 checked38656_38912

private theorem checked37888_38912 : ∀ i, 37888 ≤ i → i < 38912 → checkLeaf grouped i = true :=
  replay_split checked37888_38400 checked38400_38912

theorem checked36864_38912 : ∀ i, 36864 ≤ i → i < 38912 → checkLeaf grouped i = true :=
  replay_split checked36864_37888 checked37888_38912

set_option linter.style.longLine.maxLineLength 261

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Leaves36864
