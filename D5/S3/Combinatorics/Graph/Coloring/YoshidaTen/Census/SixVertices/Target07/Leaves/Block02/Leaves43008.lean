/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Leaves/Block02/Leaves43008
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Upper.forces_ten; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Leaves/Block02/Leaves43008.checked43008_45056
   digest: Check leaves43008 in the prefix replay for EwCW. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Leaves43008

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 600000 in
private theorem checked43008_43072 : ∀ i, 43008 ≤ i → i < 43072 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 43008) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked43072_43136 : ∀ i, 43072 ≤ i → i < 43136 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 43072) (count := 64) rfl

private theorem checked43008_43136 : ∀ i, 43008 ≤ i → i < 43136 → checkLeaf grouped i = true :=
  replay_split checked43008_43072 checked43072_43136

set_option maxHeartbeats 600000 in
private theorem checked43136_43200 : ∀ i, 43136 ≤ i → i < 43200 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 43136) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked43200_43264 : ∀ i, 43200 ≤ i → i < 43264 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 43200) (count := 64) rfl

private theorem checked43136_43264 : ∀ i, 43136 ≤ i → i < 43264 → checkLeaf grouped i = true :=
  replay_split checked43136_43200 checked43200_43264

private theorem checked43008_43264 : ∀ i, 43008 ≤ i → i < 43264 → checkLeaf grouped i = true :=
  replay_split checked43008_43136 checked43136_43264

set_option maxHeartbeats 600000 in
private theorem checked43264_43328 : ∀ i, 43264 ≤ i → i < 43328 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 43264) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked43328_43392 : ∀ i, 43328 ≤ i → i < 43392 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 43328) (count := 64) rfl

private theorem checked43264_43392 : ∀ i, 43264 ≤ i → i < 43392 → checkLeaf grouped i = true :=
  replay_split checked43264_43328 checked43328_43392

set_option maxHeartbeats 600000 in
private theorem checked43392_43456 : ∀ i, 43392 ≤ i → i < 43456 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 43392) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked43456_43520 : ∀ i, 43456 ≤ i → i < 43520 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 43456) (count := 64) rfl

private theorem checked43392_43520 : ∀ i, 43392 ≤ i → i < 43520 → checkLeaf grouped i = true :=
  replay_split checked43392_43456 checked43456_43520

private theorem checked43264_43520 : ∀ i, 43264 ≤ i → i < 43520 → checkLeaf grouped i = true :=
  replay_split checked43264_43392 checked43392_43520

private theorem checked43008_43520 : ∀ i, 43008 ≤ i → i < 43520 → checkLeaf grouped i = true :=
  replay_split checked43008_43264 checked43264_43520

set_option maxHeartbeats 600000 in
private theorem checked43520_43584 : ∀ i, 43520 ≤ i → i < 43584 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 43520) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked43584_43648 : ∀ i, 43584 ≤ i → i < 43648 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 43584) (count := 64) rfl

private theorem checked43520_43648 : ∀ i, 43520 ≤ i → i < 43648 → checkLeaf grouped i = true :=
  replay_split checked43520_43584 checked43584_43648

set_option maxHeartbeats 600000 in
private theorem checked43648_43712 : ∀ i, 43648 ≤ i → i < 43712 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 43648) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked43712_43776 : ∀ i, 43712 ≤ i → i < 43776 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 43712) (count := 64) rfl

private theorem checked43648_43776 : ∀ i, 43648 ≤ i → i < 43776 → checkLeaf grouped i = true :=
  replay_split checked43648_43712 checked43712_43776

private theorem checked43520_43776 : ∀ i, 43520 ≤ i → i < 43776 → checkLeaf grouped i = true :=
  replay_split checked43520_43648 checked43648_43776

set_option maxHeartbeats 600000 in
private theorem checked43776_43840 : ∀ i, 43776 ≤ i → i < 43840 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 43776) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked43840_43904 : ∀ i, 43840 ≤ i → i < 43904 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 43840) (count := 64) rfl

private theorem checked43776_43904 : ∀ i, 43776 ≤ i → i < 43904 → checkLeaf grouped i = true :=
  replay_split checked43776_43840 checked43840_43904

set_option maxHeartbeats 600000 in
private theorem checked43904_43968 : ∀ i, 43904 ≤ i → i < 43968 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 43904) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked43968_44032 : ∀ i, 43968 ≤ i → i < 44032 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 43968) (count := 64) rfl

private theorem checked43904_44032 : ∀ i, 43904 ≤ i → i < 44032 → checkLeaf grouped i = true :=
  replay_split checked43904_43968 checked43968_44032

private theorem checked43776_44032 : ∀ i, 43776 ≤ i → i < 44032 → checkLeaf grouped i = true :=
  replay_split checked43776_43904 checked43904_44032

private theorem checked43520_44032 : ∀ i, 43520 ≤ i → i < 44032 → checkLeaf grouped i = true :=
  replay_split checked43520_43776 checked43776_44032

private theorem checked43008_44032 : ∀ i, 43008 ≤ i → i < 44032 → checkLeaf grouped i = true :=
  replay_split checked43008_43520 checked43520_44032

set_option maxHeartbeats 600000 in
private theorem checked44032_44096 : ∀ i, 44032 ≤ i → i < 44096 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 44032) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked44096_44160 : ∀ i, 44096 ≤ i → i < 44160 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 44096) (count := 64) rfl

private theorem checked44032_44160 : ∀ i, 44032 ≤ i → i < 44160 → checkLeaf grouped i = true :=
  replay_split checked44032_44096 checked44096_44160

set_option maxHeartbeats 600000 in
private theorem checked44160_44224 : ∀ i, 44160 ≤ i → i < 44224 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 44160) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked44224_44288 : ∀ i, 44224 ≤ i → i < 44288 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 44224) (count := 64) rfl

private theorem checked44160_44288 : ∀ i, 44160 ≤ i → i < 44288 → checkLeaf grouped i = true :=
  replay_split checked44160_44224 checked44224_44288

private theorem checked44032_44288 : ∀ i, 44032 ≤ i → i < 44288 → checkLeaf grouped i = true :=
  replay_split checked44032_44160 checked44160_44288

set_option maxHeartbeats 600000 in
private theorem checked44288_44352 : ∀ i, 44288 ≤ i → i < 44352 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 44288) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked44352_44416 : ∀ i, 44352 ≤ i → i < 44416 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 44352) (count := 64) rfl

private theorem checked44288_44416 : ∀ i, 44288 ≤ i → i < 44416 → checkLeaf grouped i = true :=
  replay_split checked44288_44352 checked44352_44416

set_option maxHeartbeats 600000 in
private theorem checked44416_44480 : ∀ i, 44416 ≤ i → i < 44480 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 44416) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked44480_44544 : ∀ i, 44480 ≤ i → i < 44544 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 44480) (count := 64) rfl

private theorem checked44416_44544 : ∀ i, 44416 ≤ i → i < 44544 → checkLeaf grouped i = true :=
  replay_split checked44416_44480 checked44480_44544

private theorem checked44288_44544 : ∀ i, 44288 ≤ i → i < 44544 → checkLeaf grouped i = true :=
  replay_split checked44288_44416 checked44416_44544

private theorem checked44032_44544 : ∀ i, 44032 ≤ i → i < 44544 → checkLeaf grouped i = true :=
  replay_split checked44032_44288 checked44288_44544

set_option maxHeartbeats 600000 in
private theorem checked44544_44608 : ∀ i, 44544 ≤ i → i < 44608 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 44544) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked44608_44672 : ∀ i, 44608 ≤ i → i < 44672 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 44608) (count := 64) rfl

private theorem checked44544_44672 : ∀ i, 44544 ≤ i → i < 44672 → checkLeaf grouped i = true :=
  replay_split checked44544_44608 checked44608_44672

set_option maxHeartbeats 600000 in
private theorem checked44672_44736 : ∀ i, 44672 ≤ i → i < 44736 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 44672) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked44736_44800 : ∀ i, 44736 ≤ i → i < 44800 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 44736) (count := 64) rfl

private theorem checked44672_44800 : ∀ i, 44672 ≤ i → i < 44800 → checkLeaf grouped i = true :=
  replay_split checked44672_44736 checked44736_44800

private theorem checked44544_44800 : ∀ i, 44544 ≤ i → i < 44800 → checkLeaf grouped i = true :=
  replay_split checked44544_44672 checked44672_44800

set_option maxHeartbeats 600000 in
private theorem checked44800_44864 : ∀ i, 44800 ≤ i → i < 44864 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 44800) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked44864_44928 : ∀ i, 44864 ≤ i → i < 44928 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 44864) (count := 64) rfl

private theorem checked44800_44928 : ∀ i, 44800 ≤ i → i < 44928 → checkLeaf grouped i = true :=
  replay_split checked44800_44864 checked44864_44928

set_option maxHeartbeats 600000 in
private theorem checked44928_44992 : ∀ i, 44928 ≤ i → i < 44992 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 44928) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked44992_45056 : ∀ i, 44992 ≤ i → i < 45056 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 44992) (count := 64) rfl

private theorem checked44928_45056 : ∀ i, 44928 ≤ i → i < 45056 → checkLeaf grouped i = true :=
  replay_split checked44928_44992 checked44992_45056

private theorem checked44800_45056 : ∀ i, 44800 ≤ i → i < 45056 → checkLeaf grouped i = true :=
  replay_split checked44800_44928 checked44928_45056

private theorem checked44544_45056 : ∀ i, 44544 ≤ i → i < 45056 → checkLeaf grouped i = true :=
  replay_split checked44544_44800 checked44800_45056

private theorem checked44032_45056 : ∀ i, 44032 ≤ i → i < 45056 → checkLeaf grouped i = true :=
  replay_split checked44032_44544 checked44544_45056

theorem checked43008_45056 : ∀ i, 43008 ≤ i → i < 45056 → checkLeaf grouped i = true :=
  replay_split checked43008_44032 checked44032_45056

set_option linter.style.longLine.maxLineLength 261

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Leaves43008
