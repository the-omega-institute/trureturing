/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Leaves/Block03/Leaves59392
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Upper.forces_ten; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Leaves/Block03/Leaves59392.checked59392_61440
   digest: Check leaves59392 in the prefix replay for EwCW. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Leaves59392

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 600000 in
private theorem checked59392_59456 : ∀ i, 59392 ≤ i → i < 59456 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 59392) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked59456_59520 : ∀ i, 59456 ≤ i → i < 59520 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 59456) (count := 64) rfl

private theorem checked59392_59520 : ∀ i, 59392 ≤ i → i < 59520 → checkLeaf grouped i = true :=
  replay_split checked59392_59456 checked59456_59520

set_option maxHeartbeats 600000 in
private theorem checked59520_59584 : ∀ i, 59520 ≤ i → i < 59584 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 59520) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked59584_59648 : ∀ i, 59584 ≤ i → i < 59648 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 59584) (count := 64) rfl

private theorem checked59520_59648 : ∀ i, 59520 ≤ i → i < 59648 → checkLeaf grouped i = true :=
  replay_split checked59520_59584 checked59584_59648

private theorem checked59392_59648 : ∀ i, 59392 ≤ i → i < 59648 → checkLeaf grouped i = true :=
  replay_split checked59392_59520 checked59520_59648

set_option maxHeartbeats 600000 in
private theorem checked59648_59712 : ∀ i, 59648 ≤ i → i < 59712 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 59648) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked59712_59776 : ∀ i, 59712 ≤ i → i < 59776 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 59712) (count := 64) rfl

private theorem checked59648_59776 : ∀ i, 59648 ≤ i → i < 59776 → checkLeaf grouped i = true :=
  replay_split checked59648_59712 checked59712_59776

set_option maxHeartbeats 600000 in
private theorem checked59776_59840 : ∀ i, 59776 ≤ i → i < 59840 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 59776) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked59840_59904 : ∀ i, 59840 ≤ i → i < 59904 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 59840) (count := 64) rfl

private theorem checked59776_59904 : ∀ i, 59776 ≤ i → i < 59904 → checkLeaf grouped i = true :=
  replay_split checked59776_59840 checked59840_59904

private theorem checked59648_59904 : ∀ i, 59648 ≤ i → i < 59904 → checkLeaf grouped i = true :=
  replay_split checked59648_59776 checked59776_59904

private theorem checked59392_59904 : ∀ i, 59392 ≤ i → i < 59904 → checkLeaf grouped i = true :=
  replay_split checked59392_59648 checked59648_59904

set_option maxHeartbeats 600000 in
private theorem checked59904_59968 : ∀ i, 59904 ≤ i → i < 59968 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 59904) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked59968_60032 : ∀ i, 59968 ≤ i → i < 60032 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 59968) (count := 64) rfl

private theorem checked59904_60032 : ∀ i, 59904 ≤ i → i < 60032 → checkLeaf grouped i = true :=
  replay_split checked59904_59968 checked59968_60032

set_option maxHeartbeats 600000 in
private theorem checked60032_60096 : ∀ i, 60032 ≤ i → i < 60096 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 60032) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked60096_60160 : ∀ i, 60096 ≤ i → i < 60160 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 60096) (count := 64) rfl

private theorem checked60032_60160 : ∀ i, 60032 ≤ i → i < 60160 → checkLeaf grouped i = true :=
  replay_split checked60032_60096 checked60096_60160

private theorem checked59904_60160 : ∀ i, 59904 ≤ i → i < 60160 → checkLeaf grouped i = true :=
  replay_split checked59904_60032 checked60032_60160

set_option maxHeartbeats 600000 in
private theorem checked60160_60224 : ∀ i, 60160 ≤ i → i < 60224 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 60160) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked60224_60288 : ∀ i, 60224 ≤ i → i < 60288 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 60224) (count := 64) rfl

private theorem checked60160_60288 : ∀ i, 60160 ≤ i → i < 60288 → checkLeaf grouped i = true :=
  replay_split checked60160_60224 checked60224_60288

set_option maxHeartbeats 600000 in
private theorem checked60288_60352 : ∀ i, 60288 ≤ i → i < 60352 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 60288) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked60352_60416 : ∀ i, 60352 ≤ i → i < 60416 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 60352) (count := 64) rfl

private theorem checked60288_60416 : ∀ i, 60288 ≤ i → i < 60416 → checkLeaf grouped i = true :=
  replay_split checked60288_60352 checked60352_60416

private theorem checked60160_60416 : ∀ i, 60160 ≤ i → i < 60416 → checkLeaf grouped i = true :=
  replay_split checked60160_60288 checked60288_60416

private theorem checked59904_60416 : ∀ i, 59904 ≤ i → i < 60416 → checkLeaf grouped i = true :=
  replay_split checked59904_60160 checked60160_60416

private theorem checked59392_60416 : ∀ i, 59392 ≤ i → i < 60416 → checkLeaf grouped i = true :=
  replay_split checked59392_59904 checked59904_60416

set_option maxHeartbeats 600000 in
private theorem checked60416_60480 : ∀ i, 60416 ≤ i → i < 60480 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 60416) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked60480_60544 : ∀ i, 60480 ≤ i → i < 60544 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 60480) (count := 64) rfl

private theorem checked60416_60544 : ∀ i, 60416 ≤ i → i < 60544 → checkLeaf grouped i = true :=
  replay_split checked60416_60480 checked60480_60544

set_option maxHeartbeats 600000 in
private theorem checked60544_60608 : ∀ i, 60544 ≤ i → i < 60608 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 60544) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked60608_60672 : ∀ i, 60608 ≤ i → i < 60672 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 60608) (count := 64) rfl

private theorem checked60544_60672 : ∀ i, 60544 ≤ i → i < 60672 → checkLeaf grouped i = true :=
  replay_split checked60544_60608 checked60608_60672

private theorem checked60416_60672 : ∀ i, 60416 ≤ i → i < 60672 → checkLeaf grouped i = true :=
  replay_split checked60416_60544 checked60544_60672

set_option maxHeartbeats 600000 in
private theorem checked60672_60736 : ∀ i, 60672 ≤ i → i < 60736 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 60672) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked60736_60800 : ∀ i, 60736 ≤ i → i < 60800 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 60736) (count := 64) rfl

private theorem checked60672_60800 : ∀ i, 60672 ≤ i → i < 60800 → checkLeaf grouped i = true :=
  replay_split checked60672_60736 checked60736_60800

set_option maxHeartbeats 600000 in
private theorem checked60800_60864 : ∀ i, 60800 ≤ i → i < 60864 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 60800) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked60864_60928 : ∀ i, 60864 ≤ i → i < 60928 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 60864) (count := 64) rfl

private theorem checked60800_60928 : ∀ i, 60800 ≤ i → i < 60928 → checkLeaf grouped i = true :=
  replay_split checked60800_60864 checked60864_60928

private theorem checked60672_60928 : ∀ i, 60672 ≤ i → i < 60928 → checkLeaf grouped i = true :=
  replay_split checked60672_60800 checked60800_60928

private theorem checked60416_60928 : ∀ i, 60416 ≤ i → i < 60928 → checkLeaf grouped i = true :=
  replay_split checked60416_60672 checked60672_60928

set_option maxHeartbeats 600000 in
private theorem checked60928_60992 : ∀ i, 60928 ≤ i → i < 60992 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 60928) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked60992_61056 : ∀ i, 60992 ≤ i → i < 61056 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 60992) (count := 64) rfl

private theorem checked60928_61056 : ∀ i, 60928 ≤ i → i < 61056 → checkLeaf grouped i = true :=
  replay_split checked60928_60992 checked60992_61056

set_option maxHeartbeats 600000 in
private theorem checked61056_61120 : ∀ i, 61056 ≤ i → i < 61120 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 61056) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked61120_61184 : ∀ i, 61120 ≤ i → i < 61184 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 61120) (count := 64) rfl

private theorem checked61056_61184 : ∀ i, 61056 ≤ i → i < 61184 → checkLeaf grouped i = true :=
  replay_split checked61056_61120 checked61120_61184

private theorem checked60928_61184 : ∀ i, 60928 ≤ i → i < 61184 → checkLeaf grouped i = true :=
  replay_split checked60928_61056 checked61056_61184

set_option maxHeartbeats 600000 in
private theorem checked61184_61248 : ∀ i, 61184 ≤ i → i < 61248 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 61184) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked61248_61312 : ∀ i, 61248 ≤ i → i < 61312 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 61248) (count := 64) rfl

private theorem checked61184_61312 : ∀ i, 61184 ≤ i → i < 61312 → checkLeaf grouped i = true :=
  replay_split checked61184_61248 checked61248_61312

set_option maxHeartbeats 600000 in
private theorem checked61312_61376 : ∀ i, 61312 ≤ i → i < 61376 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 61312) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked61376_61440 : ∀ i, 61376 ≤ i → i < 61440 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 61376) (count := 64) rfl

private theorem checked61312_61440 : ∀ i, 61312 ≤ i → i < 61440 → checkLeaf grouped i = true :=
  replay_split checked61312_61376 checked61376_61440

private theorem checked61184_61440 : ∀ i, 61184 ≤ i → i < 61440 → checkLeaf grouped i = true :=
  replay_split checked61184_61312 checked61312_61440

private theorem checked60928_61440 : ∀ i, 60928 ≤ i → i < 61440 → checkLeaf grouped i = true :=
  replay_split checked60928_61184 checked61184_61440

private theorem checked60416_61440 : ∀ i, 60416 ≤ i → i < 61440 → checkLeaf grouped i = true :=
  replay_split checked60416_60928 checked60928_61440

theorem checked59392_61440 : ∀ i, 59392 ≤ i → i < 61440 → checkLeaf grouped i = true :=
  replay_split checked59392_60416 checked60416_61440

set_option linter.style.longLine.maxLineLength 261

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Leaves59392
