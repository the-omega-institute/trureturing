/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SevenVertices/Target31/Leaves/Block00/Leaves12288
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SevenVertices/Target31/Upper.forces_ten; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SevenVertices/Target31/Leaves/Block00/Leaves12288.checked12288_13824
   digest: Check leaves12288 in the prefix replay for F??Ng. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SevenVertices.Target31.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SevenVertices.Target31.Leaves12288

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 600000 in
private theorem checked12288_12352 : ∀ i, 12288 ≤ i → i < 12352 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 12288) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked12352_12416 : ∀ i, 12352 ≤ i → i < 12416 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 12352) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked12416_12480 : ∀ i, 12416 ≤ i → i < 12480 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 12416) (count := 64) rfl

private theorem checked12352_12480 : ∀ i, 12352 ≤ i → i < 12480 → checkLeaf grouped i = true :=
  replay_split checked12352_12416 checked12416_12480

private theorem checked12288_12480 : ∀ i, 12288 ≤ i → i < 12480 → checkLeaf grouped i = true :=
  replay_split checked12288_12352 checked12352_12480

set_option maxHeartbeats 600000 in
private theorem checked12480_12544 : ∀ i, 12480 ≤ i → i < 12544 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 12480) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked12544_12608 : ∀ i, 12544 ≤ i → i < 12608 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 12544) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked12608_12672 : ∀ i, 12608 ≤ i → i < 12672 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 12608) (count := 64) rfl

private theorem checked12544_12672 : ∀ i, 12544 ≤ i → i < 12672 → checkLeaf grouped i = true :=
  replay_split checked12544_12608 checked12608_12672

private theorem checked12480_12672 : ∀ i, 12480 ≤ i → i < 12672 → checkLeaf grouped i = true :=
  replay_split checked12480_12544 checked12544_12672

private theorem checked12288_12672 : ∀ i, 12288 ≤ i → i < 12672 → checkLeaf grouped i = true :=
  replay_split checked12288_12480 checked12480_12672

set_option maxHeartbeats 600000 in
private theorem checked12672_12736 : ∀ i, 12672 ≤ i → i < 12736 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 12672) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked12736_12800 : ∀ i, 12736 ≤ i → i < 12800 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 12736) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked12800_12864 : ∀ i, 12800 ≤ i → i < 12864 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 12800) (count := 64) rfl

private theorem checked12736_12864 : ∀ i, 12736 ≤ i → i < 12864 → checkLeaf grouped i = true :=
  replay_split checked12736_12800 checked12800_12864

private theorem checked12672_12864 : ∀ i, 12672 ≤ i → i < 12864 → checkLeaf grouped i = true :=
  replay_split checked12672_12736 checked12736_12864

set_option maxHeartbeats 600000 in
private theorem checked12864_12928 : ∀ i, 12864 ≤ i → i < 12928 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 12864) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked12928_12992 : ∀ i, 12928 ≤ i → i < 12992 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 12928) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked12992_13056 : ∀ i, 12992 ≤ i → i < 13056 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 12992) (count := 64) rfl

private theorem checked12928_13056 : ∀ i, 12928 ≤ i → i < 13056 → checkLeaf grouped i = true :=
  replay_split checked12928_12992 checked12992_13056

private theorem checked12864_13056 : ∀ i, 12864 ≤ i → i < 13056 → checkLeaf grouped i = true :=
  replay_split checked12864_12928 checked12928_13056

private theorem checked12672_13056 : ∀ i, 12672 ≤ i → i < 13056 → checkLeaf grouped i = true :=
  replay_split checked12672_12864 checked12864_13056

private theorem checked12288_13056 : ∀ i, 12288 ≤ i → i < 13056 → checkLeaf grouped i = true :=
  replay_split checked12288_12672 checked12672_13056

set_option maxHeartbeats 600000 in
private theorem checked13056_13120 : ∀ i, 13056 ≤ i → i < 13120 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 13056) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked13120_13184 : ∀ i, 13120 ≤ i → i < 13184 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 13120) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked13184_13248 : ∀ i, 13184 ≤ i → i < 13248 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 13184) (count := 64) rfl

private theorem checked13120_13248 : ∀ i, 13120 ≤ i → i < 13248 → checkLeaf grouped i = true :=
  replay_split checked13120_13184 checked13184_13248

private theorem checked13056_13248 : ∀ i, 13056 ≤ i → i < 13248 → checkLeaf grouped i = true :=
  replay_split checked13056_13120 checked13120_13248

set_option maxHeartbeats 600000 in
private theorem checked13248_13312 : ∀ i, 13248 ≤ i → i < 13312 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 13248) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked13312_13376 : ∀ i, 13312 ≤ i → i < 13376 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 13312) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked13376_13440 : ∀ i, 13376 ≤ i → i < 13440 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 13376) (count := 64) rfl

private theorem checked13312_13440 : ∀ i, 13312 ≤ i → i < 13440 → checkLeaf grouped i = true :=
  replay_split checked13312_13376 checked13376_13440

private theorem checked13248_13440 : ∀ i, 13248 ≤ i → i < 13440 → checkLeaf grouped i = true :=
  replay_split checked13248_13312 checked13312_13440

private theorem checked13056_13440 : ∀ i, 13056 ≤ i → i < 13440 → checkLeaf grouped i = true :=
  replay_split checked13056_13248 checked13248_13440

set_option maxHeartbeats 600000 in
private theorem checked13440_13504 : ∀ i, 13440 ≤ i → i < 13504 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 13440) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked13504_13568 : ∀ i, 13504 ≤ i → i < 13568 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 13504) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked13568_13632 : ∀ i, 13568 ≤ i → i < 13632 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 13568) (count := 64) rfl

private theorem checked13504_13632 : ∀ i, 13504 ≤ i → i < 13632 → checkLeaf grouped i = true :=
  replay_split checked13504_13568 checked13568_13632

private theorem checked13440_13632 : ∀ i, 13440 ≤ i → i < 13632 → checkLeaf grouped i = true :=
  replay_split checked13440_13504 checked13504_13632

set_option maxHeartbeats 600000 in
private theorem checked13632_13696 : ∀ i, 13632 ≤ i → i < 13696 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 13632) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked13696_13760 : ∀ i, 13696 ≤ i → i < 13760 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 13696) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked13760_13824 : ∀ i, 13760 ≤ i → i < 13824 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 13760) (count := 64) rfl

private theorem checked13696_13824 : ∀ i, 13696 ≤ i → i < 13824 → checkLeaf grouped i = true :=
  replay_split checked13696_13760 checked13760_13824

private theorem checked13632_13824 : ∀ i, 13632 ≤ i → i < 13824 → checkLeaf grouped i = true :=
  replay_split checked13632_13696 checked13696_13824

private theorem checked13440_13824 : ∀ i, 13440 ≤ i → i < 13824 → checkLeaf grouped i = true :=
  replay_split checked13440_13632 checked13632_13824

private theorem checked13056_13824 : ∀ i, 13056 ≤ i → i < 13824 → checkLeaf grouped i = true :=
  replay_split checked13056_13440 checked13440_13824

theorem checked12288_13824 : ∀ i, 12288 ≤ i → i < 13824 → checkLeaf grouped i = true :=
  replay_split checked12288_13056 checked13056_13824

set_option linter.style.longLine.maxLineLength 265

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SevenVertices.Target31.Leaves12288
