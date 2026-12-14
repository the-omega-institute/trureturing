/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target45/Patterns80512
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target45/Upper.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target45/Upper.patterns_checked
   digest: Check a contiguous block of the certificate for G?`H?c. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target45.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target45.Patterns80512

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 1000000 in
private theorem checked512_520 : ∀ i, 512 ≤ i → i < 520 → (fun i => checkPatternAt Target45.edges 8 (Target45.table.read 8 i)) i = true :=
  checkBlock_sound (start := 512) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked520_528 : ∀ i, 520 ≤ i → i < 528 → (fun i => checkPatternAt Target45.edges 8 (Target45.table.read 8 i)) i = true :=
  checkBlock_sound (start := 520) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked528_536 : ∀ i, 528 ≤ i → i < 536 → (fun i => checkPatternAt Target45.edges 8 (Target45.table.read 8 i)) i = true :=
  checkBlock_sound (start := 528) (count := 8) rfl

private theorem checked520_536 : ∀ i, 520 ≤ i → i < 536 → (fun i => checkPatternAt Target45.edges 8 (Target45.table.read 8 i)) i = true :=
  replay_split checked520_528 checked528_536

private theorem checked512_536 : ∀ i, 512 ≤ i → i < 536 → (fun i => checkPatternAt Target45.edges 8 (Target45.table.read 8 i)) i = true :=
  replay_split checked512_520 checked520_536

set_option maxHeartbeats 1000000 in
private theorem checked536_544 : ∀ i, 536 ≤ i → i < 544 → (fun i => checkPatternAt Target45.edges 8 (Target45.table.read 8 i)) i = true :=
  checkBlock_sound (start := 536) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked544_552 : ∀ i, 544 ≤ i → i < 552 → (fun i => checkPatternAt Target45.edges 8 (Target45.table.read 8 i)) i = true :=
  checkBlock_sound (start := 544) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked552_560 : ∀ i, 552 ≤ i → i < 560 → (fun i => checkPatternAt Target45.edges 8 (Target45.table.read 8 i)) i = true :=
  checkBlock_sound (start := 552) (count := 8) rfl

private theorem checked544_560 : ∀ i, 544 ≤ i → i < 560 → (fun i => checkPatternAt Target45.edges 8 (Target45.table.read 8 i)) i = true :=
  replay_split checked544_552 checked552_560

private theorem checked536_560 : ∀ i, 536 ≤ i → i < 560 → (fun i => checkPatternAt Target45.edges 8 (Target45.table.read 8 i)) i = true :=
  replay_split checked536_544 checked544_560

private theorem checked512_560 : ∀ i, 512 ≤ i → i < 560 → (fun i => checkPatternAt Target45.edges 8 (Target45.table.read 8 i)) i = true :=
  replay_split checked512_536 checked536_560

set_option maxHeartbeats 1000000 in
private theorem checked560_568 : ∀ i, 560 ≤ i → i < 568 → (fun i => checkPatternAt Target45.edges 8 (Target45.table.read 8 i)) i = true :=
  checkBlock_sound (start := 560) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked568_576 : ∀ i, 568 ≤ i → i < 576 → (fun i => checkPatternAt Target45.edges 8 (Target45.table.read 8 i)) i = true :=
  checkBlock_sound (start := 568) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked576_584 : ∀ i, 576 ≤ i → i < 584 → (fun i => checkPatternAt Target45.edges 8 (Target45.table.read 8 i)) i = true :=
  checkBlock_sound (start := 576) (count := 8) rfl

private theorem checked568_584 : ∀ i, 568 ≤ i → i < 584 → (fun i => checkPatternAt Target45.edges 8 (Target45.table.read 8 i)) i = true :=
  replay_split checked568_576 checked576_584

private theorem checked560_584 : ∀ i, 560 ≤ i → i < 584 → (fun i => checkPatternAt Target45.edges 8 (Target45.table.read 8 i)) i = true :=
  replay_split checked560_568 checked568_584

set_option maxHeartbeats 1000000 in
private theorem checked584_592 : ∀ i, 584 ≤ i → i < 592 → (fun i => checkPatternAt Target45.edges 8 (Target45.table.read 8 i)) i = true :=
  checkBlock_sound (start := 584) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked592_600 : ∀ i, 592 ≤ i → i < 600 → (fun i => checkPatternAt Target45.edges 8 (Target45.table.read 8 i)) i = true :=
  checkBlock_sound (start := 592) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked600_608 : ∀ i, 600 ≤ i → i < 608 → (fun i => checkPatternAt Target45.edges 8 (Target45.table.read 8 i)) i = true :=
  checkBlock_sound (start := 600) (count := 8) rfl

private theorem checked592_608 : ∀ i, 592 ≤ i → i < 608 → (fun i => checkPatternAt Target45.edges 8 (Target45.table.read 8 i)) i = true :=
  replay_split checked592_600 checked600_608

private theorem checked584_608 : ∀ i, 584 ≤ i → i < 608 → (fun i => checkPatternAt Target45.edges 8 (Target45.table.read 8 i)) i = true :=
  replay_split checked584_592 checked592_608

private theorem checked560_608 : ∀ i, 560 ≤ i → i < 608 → (fun i => checkPatternAt Target45.edges 8 (Target45.table.read 8 i)) i = true :=
  replay_split checked560_584 checked584_608

private theorem checked512_608 : ∀ i, 512 ≤ i → i < 608 → (fun i => checkPatternAt Target45.edges 8 (Target45.table.read 8 i)) i = true :=
  replay_split checked512_560 checked560_608

set_option maxHeartbeats 1000000 in
private theorem checked608_616 : ∀ i, 608 ≤ i → i < 616 → (fun i => checkPatternAt Target45.edges 8 (Target45.table.read 8 i)) i = true :=
  checkBlock_sound (start := 608) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked616_624 : ∀ i, 616 ≤ i → i < 624 → (fun i => checkPatternAt Target45.edges 8 (Target45.table.read 8 i)) i = true :=
  checkBlock_sound (start := 616) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked624_632 : ∀ i, 624 ≤ i → i < 632 → (fun i => checkPatternAt Target45.edges 8 (Target45.table.read 8 i)) i = true :=
  checkBlock_sound (start := 624) (count := 8) rfl

private theorem checked616_632 : ∀ i, 616 ≤ i → i < 632 → (fun i => checkPatternAt Target45.edges 8 (Target45.table.read 8 i)) i = true :=
  replay_split checked616_624 checked624_632

private theorem checked608_632 : ∀ i, 608 ≤ i → i < 632 → (fun i => checkPatternAt Target45.edges 8 (Target45.table.read 8 i)) i = true :=
  replay_split checked608_616 checked616_632

set_option maxHeartbeats 1000000 in
private theorem checked632_640 : ∀ i, 632 ≤ i → i < 640 → (fun i => checkPatternAt Target45.edges 8 (Target45.table.read 8 i)) i = true :=
  checkBlock_sound (start := 632) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked640_648 : ∀ i, 640 ≤ i → i < 648 → (fun i => checkPatternAt Target45.edges 8 (Target45.table.read 8 i)) i = true :=
  checkBlock_sound (start := 640) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked648_656 : ∀ i, 648 ≤ i → i < 656 → (fun i => checkPatternAt Target45.edges 8 (Target45.table.read 8 i)) i = true :=
  checkBlock_sound (start := 648) (count := 8) rfl

private theorem checked640_656 : ∀ i, 640 ≤ i → i < 656 → (fun i => checkPatternAt Target45.edges 8 (Target45.table.read 8 i)) i = true :=
  replay_split checked640_648 checked648_656

private theorem checked632_656 : ∀ i, 632 ≤ i → i < 656 → (fun i => checkPatternAt Target45.edges 8 (Target45.table.read 8 i)) i = true :=
  replay_split checked632_640 checked640_656

private theorem checked608_656 : ∀ i, 608 ≤ i → i < 656 → (fun i => checkPatternAt Target45.edges 8 (Target45.table.read 8 i)) i = true :=
  replay_split checked608_632 checked632_656

set_option maxHeartbeats 1000000 in
private theorem checked656_664 : ∀ i, 656 ≤ i → i < 664 → (fun i => checkPatternAt Target45.edges 8 (Target45.table.read 8 i)) i = true :=
  checkBlock_sound (start := 656) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked664_672 : ∀ i, 664 ≤ i → i < 672 → (fun i => checkPatternAt Target45.edges 8 (Target45.table.read 8 i)) i = true :=
  checkBlock_sound (start := 664) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked672_680 : ∀ i, 672 ≤ i → i < 680 → (fun i => checkPatternAt Target45.edges 8 (Target45.table.read 8 i)) i = true :=
  checkBlock_sound (start := 672) (count := 8) rfl

private theorem checked664_680 : ∀ i, 664 ≤ i → i < 680 → (fun i => checkPatternAt Target45.edges 8 (Target45.table.read 8 i)) i = true :=
  replay_split checked664_672 checked672_680

private theorem checked656_680 : ∀ i, 656 ≤ i → i < 680 → (fun i => checkPatternAt Target45.edges 8 (Target45.table.read 8 i)) i = true :=
  replay_split checked656_664 checked664_680

set_option maxHeartbeats 1000000 in
private theorem checked680_688 : ∀ i, 680 ≤ i → i < 688 → (fun i => checkPatternAt Target45.edges 8 (Target45.table.read 8 i)) i = true :=
  checkBlock_sound (start := 680) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked688_696 : ∀ i, 688 ≤ i → i < 696 → (fun i => checkPatternAt Target45.edges 8 (Target45.table.read 8 i)) i = true :=
  checkBlock_sound (start := 688) (count := 8) rfl

private theorem checked680_696 : ∀ i, 680 ≤ i → i < 696 → (fun i => checkPatternAt Target45.edges 8 (Target45.table.read 8 i)) i = true :=
  replay_split checked680_688 checked688_696

set_option maxHeartbeats 1000000 in
private theorem checked696_704 : ∀ i, 696 ≤ i → i < 704 → (fun i => checkPatternAt Target45.edges 8 (Target45.table.read 8 i)) i = true :=
  checkBlock_sound (start := 696) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked704_712 : ∀ i, 704 ≤ i → i < 712 → (fun i => checkPatternAt Target45.edges 8 (Target45.table.read 8 i)) i = true :=
  checkBlock_sound (start := 704) (count := 8) rfl

private theorem checked696_712 : ∀ i, 696 ≤ i → i < 712 → (fun i => checkPatternAt Target45.edges 8 (Target45.table.read 8 i)) i = true :=
  replay_split checked696_704 checked704_712

private theorem checked680_712 : ∀ i, 680 ≤ i → i < 712 → (fun i => checkPatternAt Target45.edges 8 (Target45.table.read 8 i)) i = true :=
  replay_split checked680_696 checked696_712

private theorem checked656_712 : ∀ i, 656 ≤ i → i < 712 → (fun i => checkPatternAt Target45.edges 8 (Target45.table.read 8 i)) i = true :=
  replay_split checked656_680 checked680_712

private theorem checked608_712 : ∀ i, 608 ≤ i → i < 712 → (fun i => checkPatternAt Target45.edges 8 (Target45.table.read 8 i)) i = true :=
  replay_split checked608_656 checked656_712

theorem checked512_712 : ∀ i, 512 ≤ i → i < 712 → (fun i => checkPatternAt Target45.edges 8 (Target45.table.read 8 i)) i = true :=
  replay_split checked512_608 checked608_712

set_option linter.style.longLine.maxLineLength 139

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target45.Patterns80512
