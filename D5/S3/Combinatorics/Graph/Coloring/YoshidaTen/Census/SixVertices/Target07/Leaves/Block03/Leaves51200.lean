/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Leaves/Block03/Leaves51200
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Upper.forces_ten; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Leaves/Block03/Leaves51200.checked51200_53248
   digest: Check leaves51200 in the prefix replay for EwCW. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Leaves51200

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 600000 in
private theorem checked51200_51264 : ∀ i, 51200 ≤ i → i < 51264 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 51200) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked51264_51328 : ∀ i, 51264 ≤ i → i < 51328 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 51264) (count := 64) rfl

private theorem checked51200_51328 : ∀ i, 51200 ≤ i → i < 51328 → checkLeaf grouped i = true :=
  replay_split checked51200_51264 checked51264_51328

set_option maxHeartbeats 600000 in
private theorem checked51328_51392 : ∀ i, 51328 ≤ i → i < 51392 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 51328) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked51392_51456 : ∀ i, 51392 ≤ i → i < 51456 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 51392) (count := 64) rfl

private theorem checked51328_51456 : ∀ i, 51328 ≤ i → i < 51456 → checkLeaf grouped i = true :=
  replay_split checked51328_51392 checked51392_51456

private theorem checked51200_51456 : ∀ i, 51200 ≤ i → i < 51456 → checkLeaf grouped i = true :=
  replay_split checked51200_51328 checked51328_51456

set_option maxHeartbeats 600000 in
private theorem checked51456_51520 : ∀ i, 51456 ≤ i → i < 51520 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 51456) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked51520_51584 : ∀ i, 51520 ≤ i → i < 51584 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 51520) (count := 64) rfl

private theorem checked51456_51584 : ∀ i, 51456 ≤ i → i < 51584 → checkLeaf grouped i = true :=
  replay_split checked51456_51520 checked51520_51584

set_option maxHeartbeats 600000 in
private theorem checked51584_51648 : ∀ i, 51584 ≤ i → i < 51648 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 51584) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked51648_51712 : ∀ i, 51648 ≤ i → i < 51712 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 51648) (count := 64) rfl

private theorem checked51584_51712 : ∀ i, 51584 ≤ i → i < 51712 → checkLeaf grouped i = true :=
  replay_split checked51584_51648 checked51648_51712

private theorem checked51456_51712 : ∀ i, 51456 ≤ i → i < 51712 → checkLeaf grouped i = true :=
  replay_split checked51456_51584 checked51584_51712

private theorem checked51200_51712 : ∀ i, 51200 ≤ i → i < 51712 → checkLeaf grouped i = true :=
  replay_split checked51200_51456 checked51456_51712

set_option maxHeartbeats 600000 in
private theorem checked51712_51776 : ∀ i, 51712 ≤ i → i < 51776 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 51712) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked51776_51840 : ∀ i, 51776 ≤ i → i < 51840 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 51776) (count := 64) rfl

private theorem checked51712_51840 : ∀ i, 51712 ≤ i → i < 51840 → checkLeaf grouped i = true :=
  replay_split checked51712_51776 checked51776_51840

set_option maxHeartbeats 600000 in
private theorem checked51840_51904 : ∀ i, 51840 ≤ i → i < 51904 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 51840) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked51904_51968 : ∀ i, 51904 ≤ i → i < 51968 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 51904) (count := 64) rfl

private theorem checked51840_51968 : ∀ i, 51840 ≤ i → i < 51968 → checkLeaf grouped i = true :=
  replay_split checked51840_51904 checked51904_51968

private theorem checked51712_51968 : ∀ i, 51712 ≤ i → i < 51968 → checkLeaf grouped i = true :=
  replay_split checked51712_51840 checked51840_51968

set_option maxHeartbeats 600000 in
private theorem checked51968_52032 : ∀ i, 51968 ≤ i → i < 52032 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 51968) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked52032_52096 : ∀ i, 52032 ≤ i → i < 52096 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 52032) (count := 64) rfl

private theorem checked51968_52096 : ∀ i, 51968 ≤ i → i < 52096 → checkLeaf grouped i = true :=
  replay_split checked51968_52032 checked52032_52096

set_option maxHeartbeats 600000 in
private theorem checked52096_52160 : ∀ i, 52096 ≤ i → i < 52160 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 52096) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked52160_52224 : ∀ i, 52160 ≤ i → i < 52224 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 52160) (count := 64) rfl

private theorem checked52096_52224 : ∀ i, 52096 ≤ i → i < 52224 → checkLeaf grouped i = true :=
  replay_split checked52096_52160 checked52160_52224

private theorem checked51968_52224 : ∀ i, 51968 ≤ i → i < 52224 → checkLeaf grouped i = true :=
  replay_split checked51968_52096 checked52096_52224

private theorem checked51712_52224 : ∀ i, 51712 ≤ i → i < 52224 → checkLeaf grouped i = true :=
  replay_split checked51712_51968 checked51968_52224

private theorem checked51200_52224 : ∀ i, 51200 ≤ i → i < 52224 → checkLeaf grouped i = true :=
  replay_split checked51200_51712 checked51712_52224

set_option maxHeartbeats 600000 in
private theorem checked52224_52288 : ∀ i, 52224 ≤ i → i < 52288 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 52224) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked52288_52352 : ∀ i, 52288 ≤ i → i < 52352 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 52288) (count := 64) rfl

private theorem checked52224_52352 : ∀ i, 52224 ≤ i → i < 52352 → checkLeaf grouped i = true :=
  replay_split checked52224_52288 checked52288_52352

set_option maxHeartbeats 600000 in
private theorem checked52352_52416 : ∀ i, 52352 ≤ i → i < 52416 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 52352) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked52416_52480 : ∀ i, 52416 ≤ i → i < 52480 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 52416) (count := 64) rfl

private theorem checked52352_52480 : ∀ i, 52352 ≤ i → i < 52480 → checkLeaf grouped i = true :=
  replay_split checked52352_52416 checked52416_52480

private theorem checked52224_52480 : ∀ i, 52224 ≤ i → i < 52480 → checkLeaf grouped i = true :=
  replay_split checked52224_52352 checked52352_52480

set_option maxHeartbeats 600000 in
private theorem checked52480_52544 : ∀ i, 52480 ≤ i → i < 52544 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 52480) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked52544_52608 : ∀ i, 52544 ≤ i → i < 52608 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 52544) (count := 64) rfl

private theorem checked52480_52608 : ∀ i, 52480 ≤ i → i < 52608 → checkLeaf grouped i = true :=
  replay_split checked52480_52544 checked52544_52608

set_option maxHeartbeats 600000 in
private theorem checked52608_52672 : ∀ i, 52608 ≤ i → i < 52672 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 52608) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked52672_52736 : ∀ i, 52672 ≤ i → i < 52736 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 52672) (count := 64) rfl

private theorem checked52608_52736 : ∀ i, 52608 ≤ i → i < 52736 → checkLeaf grouped i = true :=
  replay_split checked52608_52672 checked52672_52736

private theorem checked52480_52736 : ∀ i, 52480 ≤ i → i < 52736 → checkLeaf grouped i = true :=
  replay_split checked52480_52608 checked52608_52736

private theorem checked52224_52736 : ∀ i, 52224 ≤ i → i < 52736 → checkLeaf grouped i = true :=
  replay_split checked52224_52480 checked52480_52736

set_option maxHeartbeats 600000 in
private theorem checked52736_52800 : ∀ i, 52736 ≤ i → i < 52800 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 52736) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked52800_52864 : ∀ i, 52800 ≤ i → i < 52864 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 52800) (count := 64) rfl

private theorem checked52736_52864 : ∀ i, 52736 ≤ i → i < 52864 → checkLeaf grouped i = true :=
  replay_split checked52736_52800 checked52800_52864

set_option maxHeartbeats 600000 in
private theorem checked52864_52928 : ∀ i, 52864 ≤ i → i < 52928 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 52864) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked52928_52992 : ∀ i, 52928 ≤ i → i < 52992 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 52928) (count := 64) rfl

private theorem checked52864_52992 : ∀ i, 52864 ≤ i → i < 52992 → checkLeaf grouped i = true :=
  replay_split checked52864_52928 checked52928_52992

private theorem checked52736_52992 : ∀ i, 52736 ≤ i → i < 52992 → checkLeaf grouped i = true :=
  replay_split checked52736_52864 checked52864_52992

set_option maxHeartbeats 600000 in
private theorem checked52992_53056 : ∀ i, 52992 ≤ i → i < 53056 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 52992) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked53056_53120 : ∀ i, 53056 ≤ i → i < 53120 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 53056) (count := 64) rfl

private theorem checked52992_53120 : ∀ i, 52992 ≤ i → i < 53120 → checkLeaf grouped i = true :=
  replay_split checked52992_53056 checked53056_53120

set_option maxHeartbeats 600000 in
private theorem checked53120_53184 : ∀ i, 53120 ≤ i → i < 53184 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 53120) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked53184_53248 : ∀ i, 53184 ≤ i → i < 53248 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 53184) (count := 64) rfl

private theorem checked53120_53248 : ∀ i, 53120 ≤ i → i < 53248 → checkLeaf grouped i = true :=
  replay_split checked53120_53184 checked53184_53248

private theorem checked52992_53248 : ∀ i, 52992 ≤ i → i < 53248 → checkLeaf grouped i = true :=
  replay_split checked52992_53120 checked53120_53248

private theorem checked52736_53248 : ∀ i, 52736 ≤ i → i < 53248 → checkLeaf grouped i = true :=
  replay_split checked52736_52992 checked52992_53248

private theorem checked52224_53248 : ∀ i, 52224 ≤ i → i < 53248 → checkLeaf grouped i = true :=
  replay_split checked52224_52736 checked52736_53248

theorem checked51200_53248 : ∀ i, 51200 ≤ i → i < 53248 → checkLeaf grouped i = true :=
  replay_split checked51200_52224 checked52224_53248

set_option linter.style.longLine.maxLineLength 261

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Leaves51200
