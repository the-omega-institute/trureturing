/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/SixVertices/Target15/Patterns80512
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/SixVertices/Target15/Upper.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/SixVertices/Target15/Upper.patterns_checked
   digest: Check a contiguous block of the certificate for EGcw. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.SixVertices.Target15.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.SixVertices.Target15.Patterns80512

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 1000000 in
private theorem checked512_520 : ∀ i, 512 ≤ i → i < 520 → (fun i => checkPatternAt Target15.edges 8 (Target15.table.read 8 i)) i = true :=
  checkBlock_sound (start := 512) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked520_528 : ∀ i, 520 ≤ i → i < 528 → (fun i => checkPatternAt Target15.edges 8 (Target15.table.read 8 i)) i = true :=
  checkBlock_sound (start := 520) (count := 8) rfl

private theorem checked512_528 : ∀ i, 512 ≤ i → i < 528 → (fun i => checkPatternAt Target15.edges 8 (Target15.table.read 8 i)) i = true :=
  replay_split checked512_520 checked520_528

set_option maxHeartbeats 1000000 in
private theorem checked528_536 : ∀ i, 528 ≤ i → i < 536 → (fun i => checkPatternAt Target15.edges 8 (Target15.table.read 8 i)) i = true :=
  checkBlock_sound (start := 528) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked536_544 : ∀ i, 536 ≤ i → i < 544 → (fun i => checkPatternAt Target15.edges 8 (Target15.table.read 8 i)) i = true :=
  checkBlock_sound (start := 536) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked544_552 : ∀ i, 544 ≤ i → i < 552 → (fun i => checkPatternAt Target15.edges 8 (Target15.table.read 8 i)) i = true :=
  checkBlock_sound (start := 544) (count := 8) rfl

private theorem checked536_552 : ∀ i, 536 ≤ i → i < 552 → (fun i => checkPatternAt Target15.edges 8 (Target15.table.read 8 i)) i = true :=
  replay_split checked536_544 checked544_552

private theorem checked528_552 : ∀ i, 528 ≤ i → i < 552 → (fun i => checkPatternAt Target15.edges 8 (Target15.table.read 8 i)) i = true :=
  replay_split checked528_536 checked536_552

private theorem checked512_552 : ∀ i, 512 ≤ i → i < 552 → (fun i => checkPatternAt Target15.edges 8 (Target15.table.read 8 i)) i = true :=
  replay_split checked512_528 checked528_552

set_option maxHeartbeats 1000000 in
private theorem checked552_560 : ∀ i, 552 ≤ i → i < 560 → (fun i => checkPatternAt Target15.edges 8 (Target15.table.read 8 i)) i = true :=
  checkBlock_sound (start := 552) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked560_568 : ∀ i, 560 ≤ i → i < 568 → (fun i => checkPatternAt Target15.edges 8 (Target15.table.read 8 i)) i = true :=
  checkBlock_sound (start := 560) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked568_576 : ∀ i, 568 ≤ i → i < 576 → (fun i => checkPatternAt Target15.edges 8 (Target15.table.read 8 i)) i = true :=
  checkBlock_sound (start := 568) (count := 8) rfl

private theorem checked560_576 : ∀ i, 560 ≤ i → i < 576 → (fun i => checkPatternAt Target15.edges 8 (Target15.table.read 8 i)) i = true :=
  replay_split checked560_568 checked568_576

private theorem checked552_576 : ∀ i, 552 ≤ i → i < 576 → (fun i => checkPatternAt Target15.edges 8 (Target15.table.read 8 i)) i = true :=
  replay_split checked552_560 checked560_576

set_option maxHeartbeats 1000000 in
private theorem checked576_584 : ∀ i, 576 ≤ i → i < 584 → (fun i => checkPatternAt Target15.edges 8 (Target15.table.read 8 i)) i = true :=
  checkBlock_sound (start := 576) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked584_592 : ∀ i, 584 ≤ i → i < 592 → (fun i => checkPatternAt Target15.edges 8 (Target15.table.read 8 i)) i = true :=
  checkBlock_sound (start := 584) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked592_600 : ∀ i, 592 ≤ i → i < 600 → (fun i => checkPatternAt Target15.edges 8 (Target15.table.read 8 i)) i = true :=
  checkBlock_sound (start := 592) (count := 8) rfl

private theorem checked584_600 : ∀ i, 584 ≤ i → i < 600 → (fun i => checkPatternAt Target15.edges 8 (Target15.table.read 8 i)) i = true :=
  replay_split checked584_592 checked592_600

private theorem checked576_600 : ∀ i, 576 ≤ i → i < 600 → (fun i => checkPatternAt Target15.edges 8 (Target15.table.read 8 i)) i = true :=
  replay_split checked576_584 checked584_600

private theorem checked552_600 : ∀ i, 552 ≤ i → i < 600 → (fun i => checkPatternAt Target15.edges 8 (Target15.table.read 8 i)) i = true :=
  replay_split checked552_576 checked576_600

private theorem checked512_600 : ∀ i, 512 ≤ i → i < 600 → (fun i => checkPatternAt Target15.edges 8 (Target15.table.read 8 i)) i = true :=
  replay_split checked512_552 checked552_600

set_option maxHeartbeats 1000000 in
private theorem checked600_608 : ∀ i, 600 ≤ i → i < 608 → (fun i => checkPatternAt Target15.edges 8 (Target15.table.read 8 i)) i = true :=
  checkBlock_sound (start := 600) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked608_616 : ∀ i, 608 ≤ i → i < 616 → (fun i => checkPatternAt Target15.edges 8 (Target15.table.read 8 i)) i = true :=
  checkBlock_sound (start := 608) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked616_624 : ∀ i, 616 ≤ i → i < 624 → (fun i => checkPatternAt Target15.edges 8 (Target15.table.read 8 i)) i = true :=
  checkBlock_sound (start := 616) (count := 8) rfl

private theorem checked608_624 : ∀ i, 608 ≤ i → i < 624 → (fun i => checkPatternAt Target15.edges 8 (Target15.table.read 8 i)) i = true :=
  replay_split checked608_616 checked616_624

private theorem checked600_624 : ∀ i, 600 ≤ i → i < 624 → (fun i => checkPatternAt Target15.edges 8 (Target15.table.read 8 i)) i = true :=
  replay_split checked600_608 checked608_624

set_option maxHeartbeats 1000000 in
private theorem checked624_632 : ∀ i, 624 ≤ i → i < 632 → (fun i => checkPatternAt Target15.edges 8 (Target15.table.read 8 i)) i = true :=
  checkBlock_sound (start := 624) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked632_640 : ∀ i, 632 ≤ i → i < 640 → (fun i => checkPatternAt Target15.edges 8 (Target15.table.read 8 i)) i = true :=
  checkBlock_sound (start := 632) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked640_648 : ∀ i, 640 ≤ i → i < 648 → (fun i => checkPatternAt Target15.edges 8 (Target15.table.read 8 i)) i = true :=
  checkBlock_sound (start := 640) (count := 8) rfl

private theorem checked632_648 : ∀ i, 632 ≤ i → i < 648 → (fun i => checkPatternAt Target15.edges 8 (Target15.table.read 8 i)) i = true :=
  replay_split checked632_640 checked640_648

private theorem checked624_648 : ∀ i, 624 ≤ i → i < 648 → (fun i => checkPatternAt Target15.edges 8 (Target15.table.read 8 i)) i = true :=
  replay_split checked624_632 checked632_648

private theorem checked600_648 : ∀ i, 600 ≤ i → i < 648 → (fun i => checkPatternAt Target15.edges 8 (Target15.table.read 8 i)) i = true :=
  replay_split checked600_624 checked624_648

set_option maxHeartbeats 1000000 in
private theorem checked648_656 : ∀ i, 648 ≤ i → i < 656 → (fun i => checkPatternAt Target15.edges 8 (Target15.table.read 8 i)) i = true :=
  checkBlock_sound (start := 648) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked656_664 : ∀ i, 656 ≤ i → i < 664 → (fun i => checkPatternAt Target15.edges 8 (Target15.table.read 8 i)) i = true :=
  checkBlock_sound (start := 656) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked664_672 : ∀ i, 664 ≤ i → i < 672 → (fun i => checkPatternAt Target15.edges 8 (Target15.table.read 8 i)) i = true :=
  checkBlock_sound (start := 664) (count := 8) rfl

private theorem checked656_672 : ∀ i, 656 ≤ i → i < 672 → (fun i => checkPatternAt Target15.edges 8 (Target15.table.read 8 i)) i = true :=
  replay_split checked656_664 checked664_672

private theorem checked648_672 : ∀ i, 648 ≤ i → i < 672 → (fun i => checkPatternAt Target15.edges 8 (Target15.table.read 8 i)) i = true :=
  replay_split checked648_656 checked656_672

set_option maxHeartbeats 1000000 in
private theorem checked672_680 : ∀ i, 672 ≤ i → i < 680 → (fun i => checkPatternAt Target15.edges 8 (Target15.table.read 8 i)) i = true :=
  checkBlock_sound (start := 672) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked680_688 : ∀ i, 680 ≤ i → i < 688 → (fun i => checkPatternAt Target15.edges 8 (Target15.table.read 8 i)) i = true :=
  checkBlock_sound (start := 680) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked688_696 : ∀ i, 688 ≤ i → i < 696 → (fun i => checkPatternAt Target15.edges 8 (Target15.table.read 8 i)) i = true :=
  checkBlock_sound (start := 688) (count := 8) rfl

private theorem checked680_696 : ∀ i, 680 ≤ i → i < 696 → (fun i => checkPatternAt Target15.edges 8 (Target15.table.read 8 i)) i = true :=
  replay_split checked680_688 checked688_696

private theorem checked672_696 : ∀ i, 672 ≤ i → i < 696 → (fun i => checkPatternAt Target15.edges 8 (Target15.table.read 8 i)) i = true :=
  replay_split checked672_680 checked680_696

private theorem checked648_696 : ∀ i, 648 ≤ i → i < 696 → (fun i => checkPatternAt Target15.edges 8 (Target15.table.read 8 i)) i = true :=
  replay_split checked648_672 checked672_696

private theorem checked600_696 : ∀ i, 600 ≤ i → i < 696 → (fun i => checkPatternAt Target15.edges 8 (Target15.table.read 8 i)) i = true :=
  replay_split checked600_648 checked648_696

theorem checked512_696 : ∀ i, 512 ≤ i → i < 696 → (fun i => checkPatternAt Target15.edges 8 (Target15.table.read 8 i)) i = true :=
  replay_split checked512_600 checked600_696

set_option linter.style.longLine.maxLineLength 139

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.SixVertices.Target15.Patterns80512
