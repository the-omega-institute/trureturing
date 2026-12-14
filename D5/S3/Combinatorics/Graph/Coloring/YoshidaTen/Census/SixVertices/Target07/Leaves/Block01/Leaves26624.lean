/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Leaves/Block01/Leaves26624
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Upper.forces_ten; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Leaves/Block01/Leaves26624.checked26624_28672
   digest: Check leaves26624 in the prefix replay for EwCW. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Leaves26624

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 600000 in
private theorem checked26624_26688 : ∀ i, 26624 ≤ i → i < 26688 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 26624) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked26688_26752 : ∀ i, 26688 ≤ i → i < 26752 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 26688) (count := 64) rfl

private theorem checked26624_26752 : ∀ i, 26624 ≤ i → i < 26752 → checkLeaf grouped i = true :=
  replay_split checked26624_26688 checked26688_26752

set_option maxHeartbeats 600000 in
private theorem checked26752_26816 : ∀ i, 26752 ≤ i → i < 26816 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 26752) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked26816_26880 : ∀ i, 26816 ≤ i → i < 26880 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 26816) (count := 64) rfl

private theorem checked26752_26880 : ∀ i, 26752 ≤ i → i < 26880 → checkLeaf grouped i = true :=
  replay_split checked26752_26816 checked26816_26880

private theorem checked26624_26880 : ∀ i, 26624 ≤ i → i < 26880 → checkLeaf grouped i = true :=
  replay_split checked26624_26752 checked26752_26880

set_option maxHeartbeats 600000 in
private theorem checked26880_26944 : ∀ i, 26880 ≤ i → i < 26944 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 26880) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked26944_27008 : ∀ i, 26944 ≤ i → i < 27008 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 26944) (count := 64) rfl

private theorem checked26880_27008 : ∀ i, 26880 ≤ i → i < 27008 → checkLeaf grouped i = true :=
  replay_split checked26880_26944 checked26944_27008

set_option maxHeartbeats 600000 in
private theorem checked27008_27072 : ∀ i, 27008 ≤ i → i < 27072 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 27008) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked27072_27136 : ∀ i, 27072 ≤ i → i < 27136 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 27072) (count := 64) rfl

private theorem checked27008_27136 : ∀ i, 27008 ≤ i → i < 27136 → checkLeaf grouped i = true :=
  replay_split checked27008_27072 checked27072_27136

private theorem checked26880_27136 : ∀ i, 26880 ≤ i → i < 27136 → checkLeaf grouped i = true :=
  replay_split checked26880_27008 checked27008_27136

private theorem checked26624_27136 : ∀ i, 26624 ≤ i → i < 27136 → checkLeaf grouped i = true :=
  replay_split checked26624_26880 checked26880_27136

set_option maxHeartbeats 600000 in
private theorem checked27136_27200 : ∀ i, 27136 ≤ i → i < 27200 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 27136) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked27200_27264 : ∀ i, 27200 ≤ i → i < 27264 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 27200) (count := 64) rfl

private theorem checked27136_27264 : ∀ i, 27136 ≤ i → i < 27264 → checkLeaf grouped i = true :=
  replay_split checked27136_27200 checked27200_27264

set_option maxHeartbeats 600000 in
private theorem checked27264_27328 : ∀ i, 27264 ≤ i → i < 27328 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 27264) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked27328_27392 : ∀ i, 27328 ≤ i → i < 27392 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 27328) (count := 64) rfl

private theorem checked27264_27392 : ∀ i, 27264 ≤ i → i < 27392 → checkLeaf grouped i = true :=
  replay_split checked27264_27328 checked27328_27392

private theorem checked27136_27392 : ∀ i, 27136 ≤ i → i < 27392 → checkLeaf grouped i = true :=
  replay_split checked27136_27264 checked27264_27392

set_option maxHeartbeats 600000 in
private theorem checked27392_27456 : ∀ i, 27392 ≤ i → i < 27456 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 27392) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked27456_27520 : ∀ i, 27456 ≤ i → i < 27520 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 27456) (count := 64) rfl

private theorem checked27392_27520 : ∀ i, 27392 ≤ i → i < 27520 → checkLeaf grouped i = true :=
  replay_split checked27392_27456 checked27456_27520

set_option maxHeartbeats 600000 in
private theorem checked27520_27584 : ∀ i, 27520 ≤ i → i < 27584 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 27520) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked27584_27648 : ∀ i, 27584 ≤ i → i < 27648 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 27584) (count := 64) rfl

private theorem checked27520_27648 : ∀ i, 27520 ≤ i → i < 27648 → checkLeaf grouped i = true :=
  replay_split checked27520_27584 checked27584_27648

private theorem checked27392_27648 : ∀ i, 27392 ≤ i → i < 27648 → checkLeaf grouped i = true :=
  replay_split checked27392_27520 checked27520_27648

private theorem checked27136_27648 : ∀ i, 27136 ≤ i → i < 27648 → checkLeaf grouped i = true :=
  replay_split checked27136_27392 checked27392_27648

private theorem checked26624_27648 : ∀ i, 26624 ≤ i → i < 27648 → checkLeaf grouped i = true :=
  replay_split checked26624_27136 checked27136_27648

set_option maxHeartbeats 600000 in
private theorem checked27648_27712 : ∀ i, 27648 ≤ i → i < 27712 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 27648) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked27712_27776 : ∀ i, 27712 ≤ i → i < 27776 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 27712) (count := 64) rfl

private theorem checked27648_27776 : ∀ i, 27648 ≤ i → i < 27776 → checkLeaf grouped i = true :=
  replay_split checked27648_27712 checked27712_27776

set_option maxHeartbeats 600000 in
private theorem checked27776_27840 : ∀ i, 27776 ≤ i → i < 27840 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 27776) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked27840_27904 : ∀ i, 27840 ≤ i → i < 27904 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 27840) (count := 64) rfl

private theorem checked27776_27904 : ∀ i, 27776 ≤ i → i < 27904 → checkLeaf grouped i = true :=
  replay_split checked27776_27840 checked27840_27904

private theorem checked27648_27904 : ∀ i, 27648 ≤ i → i < 27904 → checkLeaf grouped i = true :=
  replay_split checked27648_27776 checked27776_27904

set_option maxHeartbeats 600000 in
private theorem checked27904_27968 : ∀ i, 27904 ≤ i → i < 27968 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 27904) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked27968_28032 : ∀ i, 27968 ≤ i → i < 28032 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 27968) (count := 64) rfl

private theorem checked27904_28032 : ∀ i, 27904 ≤ i → i < 28032 → checkLeaf grouped i = true :=
  replay_split checked27904_27968 checked27968_28032

set_option maxHeartbeats 600000 in
private theorem checked28032_28096 : ∀ i, 28032 ≤ i → i < 28096 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 28032) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked28096_28160 : ∀ i, 28096 ≤ i → i < 28160 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 28096) (count := 64) rfl

private theorem checked28032_28160 : ∀ i, 28032 ≤ i → i < 28160 → checkLeaf grouped i = true :=
  replay_split checked28032_28096 checked28096_28160

private theorem checked27904_28160 : ∀ i, 27904 ≤ i → i < 28160 → checkLeaf grouped i = true :=
  replay_split checked27904_28032 checked28032_28160

private theorem checked27648_28160 : ∀ i, 27648 ≤ i → i < 28160 → checkLeaf grouped i = true :=
  replay_split checked27648_27904 checked27904_28160

set_option maxHeartbeats 600000 in
private theorem checked28160_28224 : ∀ i, 28160 ≤ i → i < 28224 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 28160) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked28224_28288 : ∀ i, 28224 ≤ i → i < 28288 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 28224) (count := 64) rfl

private theorem checked28160_28288 : ∀ i, 28160 ≤ i → i < 28288 → checkLeaf grouped i = true :=
  replay_split checked28160_28224 checked28224_28288

set_option maxHeartbeats 600000 in
private theorem checked28288_28352 : ∀ i, 28288 ≤ i → i < 28352 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 28288) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked28352_28416 : ∀ i, 28352 ≤ i → i < 28416 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 28352) (count := 64) rfl

private theorem checked28288_28416 : ∀ i, 28288 ≤ i → i < 28416 → checkLeaf grouped i = true :=
  replay_split checked28288_28352 checked28352_28416

private theorem checked28160_28416 : ∀ i, 28160 ≤ i → i < 28416 → checkLeaf grouped i = true :=
  replay_split checked28160_28288 checked28288_28416

set_option maxHeartbeats 600000 in
private theorem checked28416_28480 : ∀ i, 28416 ≤ i → i < 28480 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 28416) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked28480_28544 : ∀ i, 28480 ≤ i → i < 28544 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 28480) (count := 64) rfl

private theorem checked28416_28544 : ∀ i, 28416 ≤ i → i < 28544 → checkLeaf grouped i = true :=
  replay_split checked28416_28480 checked28480_28544

set_option maxHeartbeats 600000 in
private theorem checked28544_28608 : ∀ i, 28544 ≤ i → i < 28608 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 28544) (count := 64) rfl

set_option maxHeartbeats 600000 in
private theorem checked28608_28672 : ∀ i, 28608 ≤ i → i < 28672 → checkLeaf grouped i = true :=
  checkBlock_sound (start := 28608) (count := 64) rfl

private theorem checked28544_28672 : ∀ i, 28544 ≤ i → i < 28672 → checkLeaf grouped i = true :=
  replay_split checked28544_28608 checked28608_28672

private theorem checked28416_28672 : ∀ i, 28416 ≤ i → i < 28672 → checkLeaf grouped i = true :=
  replay_split checked28416_28544 checked28544_28672

private theorem checked28160_28672 : ∀ i, 28160 ≤ i → i < 28672 → checkLeaf grouped i = true :=
  replay_split checked28160_28416 checked28416_28672

private theorem checked27648_28672 : ∀ i, 27648 ≤ i → i < 28672 → checkLeaf grouped i = true :=
  replay_split checked27648_28160 checked28160_28672

theorem checked26624_28672 : ∀ i, 26624 ≤ i → i < 28672 → checkLeaf grouped i = true :=
  replay_split checked26624_27648 checked27648_28672

set_option linter.style.longLine.maxLineLength 261

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Leaves26624
