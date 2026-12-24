/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target48/Patterns80512
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target48/Upper.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target48/Upper.patterns_checked
   digest: Check a contiguous block of the certificate for G_GOOK. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target48.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target48.Patterns80512

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 1000000 in
private theorem checked512_520 : ∀ i, 512 ≤ i → i < 520 → (fun i => checkPatternAt Target48.edges 8 (Target48.table.read 8 i)) i = true :=
  checkBlock_sound (start := 512) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked520_528 : ∀ i, 520 ≤ i → i < 528 → (fun i => checkPatternAt Target48.edges 8 (Target48.table.read 8 i)) i = true :=
  checkBlock_sound (start := 520) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked528_536 : ∀ i, 528 ≤ i → i < 536 → (fun i => checkPatternAt Target48.edges 8 (Target48.table.read 8 i)) i = true :=
  checkBlock_sound (start := 528) (count := 8) rfl

private theorem checked520_536 : ∀ i, 520 ≤ i → i < 536 → (fun i => checkPatternAt Target48.edges 8 (Target48.table.read 8 i)) i = true :=
  replay_split checked520_528 checked528_536

private theorem checked512_536 : ∀ i, 512 ≤ i → i < 536 → (fun i => checkPatternAt Target48.edges 8 (Target48.table.read 8 i)) i = true :=
  replay_split checked512_520 checked520_536

set_option maxHeartbeats 1000000 in
private theorem checked536_544 : ∀ i, 536 ≤ i → i < 544 → (fun i => checkPatternAt Target48.edges 8 (Target48.table.read 8 i)) i = true :=
  checkBlock_sound (start := 536) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked544_552 : ∀ i, 544 ≤ i → i < 552 → (fun i => checkPatternAt Target48.edges 8 (Target48.table.read 8 i)) i = true :=
  checkBlock_sound (start := 544) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked552_560 : ∀ i, 552 ≤ i → i < 560 → (fun i => checkPatternAt Target48.edges 8 (Target48.table.read 8 i)) i = true :=
  checkBlock_sound (start := 552) (count := 8) rfl

private theorem checked544_560 : ∀ i, 544 ≤ i → i < 560 → (fun i => checkPatternAt Target48.edges 8 (Target48.table.read 8 i)) i = true :=
  replay_split checked544_552 checked552_560

private theorem checked536_560 : ∀ i, 536 ≤ i → i < 560 → (fun i => checkPatternAt Target48.edges 8 (Target48.table.read 8 i)) i = true :=
  replay_split checked536_544 checked544_560

private theorem checked512_560 : ∀ i, 512 ≤ i → i < 560 → (fun i => checkPatternAt Target48.edges 8 (Target48.table.read 8 i)) i = true :=
  replay_split checked512_536 checked536_560

set_option maxHeartbeats 1000000 in
private theorem checked560_568 : ∀ i, 560 ≤ i → i < 568 → (fun i => checkPatternAt Target48.edges 8 (Target48.table.read 8 i)) i = true :=
  checkBlock_sound (start := 560) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked568_576 : ∀ i, 568 ≤ i → i < 576 → (fun i => checkPatternAt Target48.edges 8 (Target48.table.read 8 i)) i = true :=
  checkBlock_sound (start := 568) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked576_584 : ∀ i, 576 ≤ i → i < 584 → (fun i => checkPatternAt Target48.edges 8 (Target48.table.read 8 i)) i = true :=
  checkBlock_sound (start := 576) (count := 8) rfl

private theorem checked568_584 : ∀ i, 568 ≤ i → i < 584 → (fun i => checkPatternAt Target48.edges 8 (Target48.table.read 8 i)) i = true :=
  replay_split checked568_576 checked576_584

private theorem checked560_584 : ∀ i, 560 ≤ i → i < 584 → (fun i => checkPatternAt Target48.edges 8 (Target48.table.read 8 i)) i = true :=
  replay_split checked560_568 checked568_584

set_option maxHeartbeats 1000000 in
private theorem checked584_592 : ∀ i, 584 ≤ i → i < 592 → (fun i => checkPatternAt Target48.edges 8 (Target48.table.read 8 i)) i = true :=
  checkBlock_sound (start := 584) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked592_600 : ∀ i, 592 ≤ i → i < 600 → (fun i => checkPatternAt Target48.edges 8 (Target48.table.read 8 i)) i = true :=
  checkBlock_sound (start := 592) (count := 8) rfl

private theorem checked584_600 : ∀ i, 584 ≤ i → i < 600 → (fun i => checkPatternAt Target48.edges 8 (Target48.table.read 8 i)) i = true :=
  replay_split checked584_592 checked592_600

set_option maxHeartbeats 1000000 in
private theorem checked600_608 : ∀ i, 600 ≤ i → i < 608 → (fun i => checkPatternAt Target48.edges 8 (Target48.table.read 8 i)) i = true :=
  checkBlock_sound (start := 600) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked608_616 : ∀ i, 608 ≤ i → i < 616 → (fun i => checkPatternAt Target48.edges 8 (Target48.table.read 8 i)) i = true :=
  checkBlock_sound (start := 608) (count := 8) rfl

private theorem checked600_616 : ∀ i, 600 ≤ i → i < 616 → (fun i => checkPatternAt Target48.edges 8 (Target48.table.read 8 i)) i = true :=
  replay_split checked600_608 checked608_616

private theorem checked584_616 : ∀ i, 584 ≤ i → i < 616 → (fun i => checkPatternAt Target48.edges 8 (Target48.table.read 8 i)) i = true :=
  replay_split checked584_600 checked600_616

private theorem checked560_616 : ∀ i, 560 ≤ i → i < 616 → (fun i => checkPatternAt Target48.edges 8 (Target48.table.read 8 i)) i = true :=
  replay_split checked560_584 checked584_616

private theorem checked512_616 : ∀ i, 512 ≤ i → i < 616 → (fun i => checkPatternAt Target48.edges 8 (Target48.table.read 8 i)) i = true :=
  replay_split checked512_560 checked560_616

set_option maxHeartbeats 1000000 in
private theorem checked616_624 : ∀ i, 616 ≤ i → i < 624 → (fun i => checkPatternAt Target48.edges 8 (Target48.table.read 8 i)) i = true :=
  checkBlock_sound (start := 616) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked624_632 : ∀ i, 624 ≤ i → i < 632 → (fun i => checkPatternAt Target48.edges 8 (Target48.table.read 8 i)) i = true :=
  checkBlock_sound (start := 624) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked632_640 : ∀ i, 632 ≤ i → i < 640 → (fun i => checkPatternAt Target48.edges 8 (Target48.table.read 8 i)) i = true :=
  checkBlock_sound (start := 632) (count := 8) rfl

private theorem checked624_640 : ∀ i, 624 ≤ i → i < 640 → (fun i => checkPatternAt Target48.edges 8 (Target48.table.read 8 i)) i = true :=
  replay_split checked624_632 checked632_640

private theorem checked616_640 : ∀ i, 616 ≤ i → i < 640 → (fun i => checkPatternAt Target48.edges 8 (Target48.table.read 8 i)) i = true :=
  replay_split checked616_624 checked624_640

set_option maxHeartbeats 1000000 in
private theorem checked640_648 : ∀ i, 640 ≤ i → i < 648 → (fun i => checkPatternAt Target48.edges 8 (Target48.table.read 8 i)) i = true :=
  checkBlock_sound (start := 640) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked648_656 : ∀ i, 648 ≤ i → i < 656 → (fun i => checkPatternAt Target48.edges 8 (Target48.table.read 8 i)) i = true :=
  checkBlock_sound (start := 648) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked656_664 : ∀ i, 656 ≤ i → i < 664 → (fun i => checkPatternAt Target48.edges 8 (Target48.table.read 8 i)) i = true :=
  checkBlock_sound (start := 656) (count := 8) rfl

private theorem checked648_664 : ∀ i, 648 ≤ i → i < 664 → (fun i => checkPatternAt Target48.edges 8 (Target48.table.read 8 i)) i = true :=
  replay_split checked648_656 checked656_664

private theorem checked640_664 : ∀ i, 640 ≤ i → i < 664 → (fun i => checkPatternAt Target48.edges 8 (Target48.table.read 8 i)) i = true :=
  replay_split checked640_648 checked648_664

private theorem checked616_664 : ∀ i, 616 ≤ i → i < 664 → (fun i => checkPatternAt Target48.edges 8 (Target48.table.read 8 i)) i = true :=
  replay_split checked616_640 checked640_664

set_option maxHeartbeats 1000000 in
private theorem checked664_672 : ∀ i, 664 ≤ i → i < 672 → (fun i => checkPatternAt Target48.edges 8 (Target48.table.read 8 i)) i = true :=
  checkBlock_sound (start := 664) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked672_680 : ∀ i, 672 ≤ i → i < 680 → (fun i => checkPatternAt Target48.edges 8 (Target48.table.read 8 i)) i = true :=
  checkBlock_sound (start := 672) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked680_688 : ∀ i, 680 ≤ i → i < 688 → (fun i => checkPatternAt Target48.edges 8 (Target48.table.read 8 i)) i = true :=
  checkBlock_sound (start := 680) (count := 8) rfl

private theorem checked672_688 : ∀ i, 672 ≤ i → i < 688 → (fun i => checkPatternAt Target48.edges 8 (Target48.table.read 8 i)) i = true :=
  replay_split checked672_680 checked680_688

private theorem checked664_688 : ∀ i, 664 ≤ i → i < 688 → (fun i => checkPatternAt Target48.edges 8 (Target48.table.read 8 i)) i = true :=
  replay_split checked664_672 checked672_688

set_option maxHeartbeats 1000000 in
private theorem checked688_696 : ∀ i, 688 ≤ i → i < 696 → (fun i => checkPatternAt Target48.edges 8 (Target48.table.read 8 i)) i = true :=
  checkBlock_sound (start := 688) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked696_704 : ∀ i, 696 ≤ i → i < 704 → (fun i => checkPatternAt Target48.edges 8 (Target48.table.read 8 i)) i = true :=
  checkBlock_sound (start := 696) (count := 8) rfl

private theorem checked688_704 : ∀ i, 688 ≤ i → i < 704 → (fun i => checkPatternAt Target48.edges 8 (Target48.table.read 8 i)) i = true :=
  replay_split checked688_696 checked696_704

set_option maxHeartbeats 1000000 in
private theorem checked704_712 : ∀ i, 704 ≤ i → i < 712 → (fun i => checkPatternAt Target48.edges 8 (Target48.table.read 8 i)) i = true :=
  checkBlock_sound (start := 704) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked712_720 : ∀ i, 712 ≤ i → i < 720 → (fun i => checkPatternAt Target48.edges 8 (Target48.table.read 8 i)) i = true :=
  checkBlock_sound (start := 712) (count := 8) rfl

private theorem checked704_720 : ∀ i, 704 ≤ i → i < 720 → (fun i => checkPatternAt Target48.edges 8 (Target48.table.read 8 i)) i = true :=
  replay_split checked704_712 checked712_720

private theorem checked688_720 : ∀ i, 688 ≤ i → i < 720 → (fun i => checkPatternAt Target48.edges 8 (Target48.table.read 8 i)) i = true :=
  replay_split checked688_704 checked704_720

private theorem checked664_720 : ∀ i, 664 ≤ i → i < 720 → (fun i => checkPatternAt Target48.edges 8 (Target48.table.read 8 i)) i = true :=
  replay_split checked664_688 checked688_720

private theorem checked616_720 : ∀ i, 616 ≤ i → i < 720 → (fun i => checkPatternAt Target48.edges 8 (Target48.table.read 8 i)) i = true :=
  replay_split checked616_664 checked664_720

theorem checked512_720 : ∀ i, 512 ≤ i → i < 720 → (fun i => checkPatternAt Target48.edges 8 (Target48.table.read 8 i)) i = true :=
  replay_split checked512_616 checked616_720

set_option linter.style.longLine.maxLineLength 139

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target48.Patterns80512
