/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target44/Patterns92560
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target44/Upper.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target44/Upper.patterns_checked
   digest: Check a contiguous block of the certificate for G???No. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target44.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target44.Patterns92560

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 1000000 in
private theorem checked2560_2568 : ∀ i, 2560 ≤ i → i < 2568 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2560) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked2568_2576 : ∀ i, 2568 ≤ i → i < 2576 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2568) (count := 8) rfl

private theorem checked2560_2576 : ∀ i, 2560 ≤ i → i < 2576 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2560_2568 checked2568_2576

set_option maxHeartbeats 1000000 in
private theorem checked2576_2584 : ∀ i, 2576 ≤ i → i < 2584 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2576) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked2584_2592 : ∀ i, 2584 ≤ i → i < 2592 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2584) (count := 8) rfl

private theorem checked2576_2592 : ∀ i, 2576 ≤ i → i < 2592 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2576_2584 checked2584_2592

private theorem checked2560_2592 : ∀ i, 2560 ≤ i → i < 2592 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2560_2576 checked2576_2592

set_option maxHeartbeats 1000000 in
private theorem checked2592_2600 : ∀ i, 2592 ≤ i → i < 2600 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2592) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked2600_2608 : ∀ i, 2600 ≤ i → i < 2608 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2600) (count := 8) rfl

private theorem checked2592_2608 : ∀ i, 2592 ≤ i → i < 2608 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2592_2600 checked2600_2608

set_option maxHeartbeats 1000000 in
private theorem checked2608_2616 : ∀ i, 2608 ≤ i → i < 2616 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2608) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked2616_2624 : ∀ i, 2616 ≤ i → i < 2624 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2616) (count := 8) rfl

private theorem checked2608_2624 : ∀ i, 2608 ≤ i → i < 2624 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2608_2616 checked2616_2624

private theorem checked2592_2624 : ∀ i, 2592 ≤ i → i < 2624 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2592_2608 checked2608_2624

private theorem checked2560_2624 : ∀ i, 2560 ≤ i → i < 2624 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2560_2592 checked2592_2624

set_option maxHeartbeats 1000000 in
private theorem checked2624_2632 : ∀ i, 2624 ≤ i → i < 2632 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2624) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked2632_2640 : ∀ i, 2632 ≤ i → i < 2640 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2632) (count := 8) rfl

private theorem checked2624_2640 : ∀ i, 2624 ≤ i → i < 2640 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2624_2632 checked2632_2640

set_option maxHeartbeats 1000000 in
private theorem checked2640_2648 : ∀ i, 2640 ≤ i → i < 2648 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2640) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked2648_2656 : ∀ i, 2648 ≤ i → i < 2656 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2648) (count := 8) rfl

private theorem checked2640_2656 : ∀ i, 2640 ≤ i → i < 2656 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2640_2648 checked2648_2656

private theorem checked2624_2656 : ∀ i, 2624 ≤ i → i < 2656 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2624_2640 checked2640_2656

set_option maxHeartbeats 1000000 in
private theorem checked2656_2664 : ∀ i, 2656 ≤ i → i < 2664 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2656) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked2664_2672 : ∀ i, 2664 ≤ i → i < 2672 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2664) (count := 8) rfl

private theorem checked2656_2672 : ∀ i, 2656 ≤ i → i < 2672 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2656_2664 checked2664_2672

set_option maxHeartbeats 1000000 in
private theorem checked2672_2680 : ∀ i, 2672 ≤ i → i < 2680 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2672) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked2680_2688 : ∀ i, 2680 ≤ i → i < 2688 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2680) (count := 8) rfl

private theorem checked2672_2688 : ∀ i, 2672 ≤ i → i < 2688 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2672_2680 checked2680_2688

private theorem checked2656_2688 : ∀ i, 2656 ≤ i → i < 2688 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2656_2672 checked2672_2688

private theorem checked2624_2688 : ∀ i, 2624 ≤ i → i < 2688 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2624_2656 checked2656_2688

private theorem checked2560_2688 : ∀ i, 2560 ≤ i → i < 2688 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2560_2624 checked2624_2688

set_option maxHeartbeats 1000000 in
private theorem checked2688_2696 : ∀ i, 2688 ≤ i → i < 2696 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2688) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked2696_2704 : ∀ i, 2696 ≤ i → i < 2704 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2696) (count := 8) rfl

private theorem checked2688_2704 : ∀ i, 2688 ≤ i → i < 2704 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2688_2696 checked2696_2704

set_option maxHeartbeats 1000000 in
private theorem checked2704_2712 : ∀ i, 2704 ≤ i → i < 2712 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2704) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked2712_2720 : ∀ i, 2712 ≤ i → i < 2720 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2712) (count := 8) rfl

private theorem checked2704_2720 : ∀ i, 2704 ≤ i → i < 2720 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2704_2712 checked2712_2720

private theorem checked2688_2720 : ∀ i, 2688 ≤ i → i < 2720 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2688_2704 checked2704_2720

set_option maxHeartbeats 1000000 in
private theorem checked2720_2728 : ∀ i, 2720 ≤ i → i < 2728 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2720) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked2728_2736 : ∀ i, 2728 ≤ i → i < 2736 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2728) (count := 8) rfl

private theorem checked2720_2736 : ∀ i, 2720 ≤ i → i < 2736 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2720_2728 checked2728_2736

set_option maxHeartbeats 1000000 in
private theorem checked2736_2744 : ∀ i, 2736 ≤ i → i < 2744 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2736) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked2744_2752 : ∀ i, 2744 ≤ i → i < 2752 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2744) (count := 8) rfl

private theorem checked2736_2752 : ∀ i, 2736 ≤ i → i < 2752 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2736_2744 checked2744_2752

private theorem checked2720_2752 : ∀ i, 2720 ≤ i → i < 2752 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2720_2736 checked2736_2752

private theorem checked2688_2752 : ∀ i, 2688 ≤ i → i < 2752 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2688_2720 checked2720_2752

set_option maxHeartbeats 1000000 in
private theorem checked2752_2760 : ∀ i, 2752 ≤ i → i < 2760 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2752) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked2760_2768 : ∀ i, 2760 ≤ i → i < 2768 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2760) (count := 8) rfl

private theorem checked2752_2768 : ∀ i, 2752 ≤ i → i < 2768 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2752_2760 checked2760_2768

set_option maxHeartbeats 1000000 in
private theorem checked2768_2776 : ∀ i, 2768 ≤ i → i < 2776 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2768) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked2776_2784 : ∀ i, 2776 ≤ i → i < 2784 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2776) (count := 8) rfl

private theorem checked2768_2784 : ∀ i, 2768 ≤ i → i < 2784 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2768_2776 checked2776_2784

private theorem checked2752_2784 : ∀ i, 2752 ≤ i → i < 2784 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2752_2768 checked2768_2784

set_option maxHeartbeats 1000000 in
private theorem checked2784_2792 : ∀ i, 2784 ≤ i → i < 2792 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2784) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked2792_2800 : ∀ i, 2792 ≤ i → i < 2800 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2792) (count := 8) rfl

private theorem checked2784_2800 : ∀ i, 2784 ≤ i → i < 2800 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2784_2792 checked2792_2800

set_option maxHeartbeats 1000000 in
private theorem checked2800_2808 : ∀ i, 2800 ≤ i → i < 2808 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2800) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked2808_2816 : ∀ i, 2808 ≤ i → i < 2816 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2808) (count := 8) rfl

private theorem checked2800_2816 : ∀ i, 2800 ≤ i → i < 2816 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2800_2808 checked2808_2816

private theorem checked2784_2816 : ∀ i, 2784 ≤ i → i < 2816 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2784_2800 checked2800_2816

private theorem checked2752_2816 : ∀ i, 2752 ≤ i → i < 2816 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2752_2784 checked2784_2816

private theorem checked2688_2816 : ∀ i, 2688 ≤ i → i < 2816 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2688_2752 checked2752_2816

theorem checked2560_2816 : ∀ i, 2560 ≤ i → i < 2816 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2560_2688 checked2688_2816

set_option linter.style.longLine.maxLineLength 143

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target44.Patterns92560
