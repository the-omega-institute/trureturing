/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Leaves/Block02/Leaves34816
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Upper.forces_ten; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Leaves/Block02/Leaves34816.checked34816_36864
   digest: Check leaves34816 in the prefix replay for EwCW. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Leaves34816

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 600000 in
private theorem checked34816_34880 : ∀ i, 34816 ≤ i → i < 34880 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 34816) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked34880_34944 : ∀ i, 34880 ≤ i → i < 34944 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 34880) (count := 64) rfl

private theorem checked34816_34944 : ∀ i, 34816 ≤ i → i < 34944 → checkLeaf grouped i = true :=
  replay_split checked34816_34880 checked34880_34944

set_option maxHeartbeats 600000 in
private theorem checked34944_35008 : ∀ i, 34944 ≤ i → i < 35008 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 34944) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked35008_35072 : ∀ i, 35008 ≤ i → i < 35072 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 35008) (count := 64) rfl

private theorem checked34944_35072 : ∀ i, 34944 ≤ i → i < 35072 → checkLeaf grouped i = true :=
  replay_split checked34944_35008 checked35008_35072

private theorem checked34816_35072 : ∀ i, 34816 ≤ i → i < 35072 → checkLeaf grouped i = true :=
  replay_split checked34816_34944 checked34944_35072

set_option maxHeartbeats 600000 in
private theorem checked35072_35136 : ∀ i, 35072 ≤ i → i < 35136 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 35072) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked35136_35200 : ∀ i, 35136 ≤ i → i < 35200 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 35136) (count := 64) rfl

private theorem checked35072_35200 : ∀ i, 35072 ≤ i → i < 35200 → checkLeaf grouped i = true :=
  replay_split checked35072_35136 checked35136_35200

set_option maxHeartbeats 600000 in
private theorem checked35200_35264 : ∀ i, 35200 ≤ i → i < 35264 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 35200) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked35264_35328 : ∀ i, 35264 ≤ i → i < 35328 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 35264) (count := 64) rfl

private theorem checked35200_35328 : ∀ i, 35200 ≤ i → i < 35328 → checkLeaf grouped i = true :=
  replay_split checked35200_35264 checked35264_35328

private theorem checked35072_35328 : ∀ i, 35072 ≤ i → i < 35328 → checkLeaf grouped i = true :=
  replay_split checked35072_35200 checked35200_35328

private theorem checked34816_35328 : ∀ i, 34816 ≤ i → i < 35328 → checkLeaf grouped i = true :=
  replay_split checked34816_35072 checked35072_35328

set_option maxHeartbeats 600000 in
private theorem checked35328_35392 : ∀ i, 35328 ≤ i → i < 35392 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 35328) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked35392_35456 : ∀ i, 35392 ≤ i → i < 35456 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 35392) (count := 64) rfl

private theorem checked35328_35456 : ∀ i, 35328 ≤ i → i < 35456 → checkLeaf grouped i = true :=
  replay_split checked35328_35392 checked35392_35456

set_option maxHeartbeats 600000 in
private theorem checked35456_35520 : ∀ i, 35456 ≤ i → i < 35520 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 35456) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked35520_35584 : ∀ i, 35520 ≤ i → i < 35584 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 35520) (count := 64) rfl

private theorem checked35456_35584 : ∀ i, 35456 ≤ i → i < 35584 → checkLeaf grouped i = true :=
  replay_split checked35456_35520 checked35520_35584

private theorem checked35328_35584 : ∀ i, 35328 ≤ i → i < 35584 → checkLeaf grouped i = true :=
  replay_split checked35328_35456 checked35456_35584

set_option maxHeartbeats 600000 in
private theorem checked35584_35648 : ∀ i, 35584 ≤ i → i < 35648 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 35584) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked35648_35712 : ∀ i, 35648 ≤ i → i < 35712 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 35648) (count := 64) rfl

private theorem checked35584_35712 : ∀ i, 35584 ≤ i → i < 35712 → checkLeaf grouped i = true :=
  replay_split checked35584_35648 checked35648_35712

set_option maxHeartbeats 600000 in
private theorem checked35712_35776 : ∀ i, 35712 ≤ i → i < 35776 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 35712) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked35776_35840 : ∀ i, 35776 ≤ i → i < 35840 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 35776) (count := 64) rfl

private theorem checked35712_35840 : ∀ i, 35712 ≤ i → i < 35840 → checkLeaf grouped i = true :=
  replay_split checked35712_35776 checked35776_35840

private theorem checked35584_35840 : ∀ i, 35584 ≤ i → i < 35840 → checkLeaf grouped i = true :=
  replay_split checked35584_35712 checked35712_35840

private theorem checked35328_35840 : ∀ i, 35328 ≤ i → i < 35840 → checkLeaf grouped i = true :=
  replay_split checked35328_35584 checked35584_35840

private theorem checked34816_35840 : ∀ i, 34816 ≤ i → i < 35840 → checkLeaf grouped i = true :=
  replay_split checked34816_35328 checked35328_35840

set_option maxHeartbeats 600000 in
private theorem checked35840_35904 : ∀ i, 35840 ≤ i → i < 35904 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 35840) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked35904_35968 : ∀ i, 35904 ≤ i → i < 35968 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 35904) (count := 64) rfl

private theorem checked35840_35968 : ∀ i, 35840 ≤ i → i < 35968 → checkLeaf grouped i = true :=
  replay_split checked35840_35904 checked35904_35968

set_option maxHeartbeats 600000 in
private theorem checked35968_36032 : ∀ i, 35968 ≤ i → i < 36032 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 35968) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked36032_36096 : ∀ i, 36032 ≤ i → i < 36096 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 36032) (count := 64) rfl

private theorem checked35968_36096 : ∀ i, 35968 ≤ i → i < 36096 → checkLeaf grouped i = true :=
  replay_split checked35968_36032 checked36032_36096

private theorem checked35840_36096 : ∀ i, 35840 ≤ i → i < 36096 → checkLeaf grouped i = true :=
  replay_split checked35840_35968 checked35968_36096

set_option maxHeartbeats 600000 in
private theorem checked36096_36160 : ∀ i, 36096 ≤ i → i < 36160 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 36096) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked36160_36224 : ∀ i, 36160 ≤ i → i < 36224 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 36160) (count := 64) rfl

private theorem checked36096_36224 : ∀ i, 36096 ≤ i → i < 36224 → checkLeaf grouped i = true :=
  replay_split checked36096_36160 checked36160_36224

set_option maxHeartbeats 600000 in
private theorem checked36224_36288 : ∀ i, 36224 ≤ i → i < 36288 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 36224) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked36288_36352 : ∀ i, 36288 ≤ i → i < 36352 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 36288) (count := 64) rfl

private theorem checked36224_36352 : ∀ i, 36224 ≤ i → i < 36352 → checkLeaf grouped i = true :=
  replay_split checked36224_36288 checked36288_36352

private theorem checked36096_36352 : ∀ i, 36096 ≤ i → i < 36352 → checkLeaf grouped i = true :=
  replay_split checked36096_36224 checked36224_36352

private theorem checked35840_36352 : ∀ i, 35840 ≤ i → i < 36352 → checkLeaf grouped i = true :=
  replay_split checked35840_36096 checked36096_36352

set_option maxHeartbeats 600000 in
private theorem checked36352_36416 : ∀ i, 36352 ≤ i → i < 36416 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 36352) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked36416_36480 : ∀ i, 36416 ≤ i → i < 36480 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 36416) (count := 64) rfl

private theorem checked36352_36480 : ∀ i, 36352 ≤ i → i < 36480 → checkLeaf grouped i = true :=
  replay_split checked36352_36416 checked36416_36480

set_option maxHeartbeats 600000 in
private theorem checked36480_36544 : ∀ i, 36480 ≤ i → i < 36544 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 36480) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked36544_36608 : ∀ i, 36544 ≤ i → i < 36608 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 36544) (count := 64) rfl

private theorem checked36480_36608 : ∀ i, 36480 ≤ i → i < 36608 → checkLeaf grouped i = true :=
  replay_split checked36480_36544 checked36544_36608

private theorem checked36352_36608 : ∀ i, 36352 ≤ i → i < 36608 → checkLeaf grouped i = true :=
  replay_split checked36352_36480 checked36480_36608

set_option maxHeartbeats 600000 in
private theorem checked36608_36672 : ∀ i, 36608 ≤ i → i < 36672 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 36608) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked36672_36736 : ∀ i, 36672 ≤ i → i < 36736 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 36672) (count := 64) rfl

private theorem checked36608_36736 : ∀ i, 36608 ≤ i → i < 36736 → checkLeaf grouped i = true :=
  replay_split checked36608_36672 checked36672_36736

set_option maxHeartbeats 600000 in
private theorem checked36736_36800 : ∀ i, 36736 ≤ i → i < 36800 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 36736) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked36800_36864 : ∀ i, 36800 ≤ i → i < 36864 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 36800) (count := 64) rfl

private theorem checked36736_36864 : ∀ i, 36736 ≤ i → i < 36864 → checkLeaf grouped i = true :=
  replay_split checked36736_36800 checked36800_36864

private theorem checked36608_36864 : ∀ i, 36608 ≤ i → i < 36864 → checkLeaf grouped i = true :=
  replay_split checked36608_36736 checked36736_36864

private theorem checked36352_36864 : ∀ i, 36352 ≤ i → i < 36864 → checkLeaf grouped i = true :=
  replay_split checked36352_36608 checked36608_36864

private theorem checked35840_36864 : ∀ i, 35840 ≤ i → i < 36864 → checkLeaf grouped i = true :=
  replay_split checked35840_36352 checked36352_36864

theorem checked34816_36864 : ∀ i, 34816 ≤ i → i < 36864 → checkLeaf grouped i = true :=
  replay_split checked34816_35840 checked35840_36864

set_option linter.style.longLine.maxLineLength 261

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Leaves34816
