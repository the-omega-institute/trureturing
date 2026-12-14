/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target52/Patterns100512
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target52/Upper.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target52/Upper.patterns_checked
   digest: Check a contiguous block of the certificate for H??E@GW. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target52.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target52.Patterns100512

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 1000000 in
private theorem checked512_520 : ∀ i, 512 ≤ i → i < 520 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  checkBlock_sound (start := 512) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked520_528 : ∀ i, 520 ≤ i → i < 528 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  checkBlock_sound (start := 520) (count := 8) rfl

private theorem checked512_528 : ∀ i, 512 ≤ i → i < 528 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  replay_split checked512_520 checked520_528

set_option maxHeartbeats 1000000 in
private theorem checked528_536 : ∀ i, 528 ≤ i → i < 536 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  checkBlock_sound (start := 528) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked536_544 : ∀ i, 536 ≤ i → i < 544 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  checkBlock_sound (start := 536) (count := 8) rfl

private theorem checked528_544 : ∀ i, 528 ≤ i → i < 544 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  replay_split checked528_536 checked536_544

private theorem checked512_544 : ∀ i, 512 ≤ i → i < 544 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  replay_split checked512_528 checked528_544

set_option maxHeartbeats 1000000 in
private theorem checked544_552 : ∀ i, 544 ≤ i → i < 552 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  checkBlock_sound (start := 544) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked552_560 : ∀ i, 552 ≤ i → i < 560 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  checkBlock_sound (start := 552) (count := 8) rfl

private theorem checked544_560 : ∀ i, 544 ≤ i → i < 560 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  replay_split checked544_552 checked552_560

set_option maxHeartbeats 1000000 in
private theorem checked560_568 : ∀ i, 560 ≤ i → i < 568 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  checkBlock_sound (start := 560) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked568_576 : ∀ i, 568 ≤ i → i < 576 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  checkBlock_sound (start := 568) (count := 8) rfl

private theorem checked560_576 : ∀ i, 560 ≤ i → i < 576 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  replay_split checked560_568 checked568_576

private theorem checked544_576 : ∀ i, 544 ≤ i → i < 576 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  replay_split checked544_560 checked560_576

private theorem checked512_576 : ∀ i, 512 ≤ i → i < 576 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  replay_split checked512_544 checked544_576

set_option maxHeartbeats 1000000 in
private theorem checked576_584 : ∀ i, 576 ≤ i → i < 584 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  checkBlock_sound (start := 576) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked584_592 : ∀ i, 584 ≤ i → i < 592 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  checkBlock_sound (start := 584) (count := 8) rfl

private theorem checked576_592 : ∀ i, 576 ≤ i → i < 592 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  replay_split checked576_584 checked584_592

set_option maxHeartbeats 1000000 in
private theorem checked592_600 : ∀ i, 592 ≤ i → i < 600 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  checkBlock_sound (start := 592) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked600_608 : ∀ i, 600 ≤ i → i < 608 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  checkBlock_sound (start := 600) (count := 8) rfl

private theorem checked592_608 : ∀ i, 592 ≤ i → i < 608 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  replay_split checked592_600 checked600_608

private theorem checked576_608 : ∀ i, 576 ≤ i → i < 608 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  replay_split checked576_592 checked592_608

set_option maxHeartbeats 1000000 in
private theorem checked608_616 : ∀ i, 608 ≤ i → i < 616 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  checkBlock_sound (start := 608) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked616_624 : ∀ i, 616 ≤ i → i < 624 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  checkBlock_sound (start := 616) (count := 8) rfl

private theorem checked608_624 : ∀ i, 608 ≤ i → i < 624 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  replay_split checked608_616 checked616_624

set_option maxHeartbeats 1000000 in
private theorem checked624_632 : ∀ i, 624 ≤ i → i < 632 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  checkBlock_sound (start := 624) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked632_640 : ∀ i, 632 ≤ i → i < 640 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  checkBlock_sound (start := 632) (count := 8) rfl

private theorem checked624_640 : ∀ i, 624 ≤ i → i < 640 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  replay_split checked624_632 checked632_640

private theorem checked608_640 : ∀ i, 608 ≤ i → i < 640 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  replay_split checked608_624 checked624_640

private theorem checked576_640 : ∀ i, 576 ≤ i → i < 640 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  replay_split checked576_608 checked608_640

private theorem checked512_640 : ∀ i, 512 ≤ i → i < 640 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  replay_split checked512_576 checked576_640

set_option maxHeartbeats 1000000 in
private theorem checked640_648 : ∀ i, 640 ≤ i → i < 648 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  checkBlock_sound (start := 640) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked648_656 : ∀ i, 648 ≤ i → i < 656 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  checkBlock_sound (start := 648) (count := 8) rfl

private theorem checked640_656 : ∀ i, 640 ≤ i → i < 656 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  replay_split checked640_648 checked648_656

set_option maxHeartbeats 1000000 in
private theorem checked656_664 : ∀ i, 656 ≤ i → i < 664 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  checkBlock_sound (start := 656) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked664_672 : ∀ i, 664 ≤ i → i < 672 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  checkBlock_sound (start := 664) (count := 8) rfl

private theorem checked656_672 : ∀ i, 656 ≤ i → i < 672 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  replay_split checked656_664 checked664_672

private theorem checked640_672 : ∀ i, 640 ≤ i → i < 672 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  replay_split checked640_656 checked656_672

set_option maxHeartbeats 1000000 in
private theorem checked672_680 : ∀ i, 672 ≤ i → i < 680 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  checkBlock_sound (start := 672) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked680_688 : ∀ i, 680 ≤ i → i < 688 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  checkBlock_sound (start := 680) (count := 8) rfl

private theorem checked672_688 : ∀ i, 672 ≤ i → i < 688 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  replay_split checked672_680 checked680_688

set_option maxHeartbeats 1000000 in
private theorem checked688_696 : ∀ i, 688 ≤ i → i < 696 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  checkBlock_sound (start := 688) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked696_704 : ∀ i, 696 ≤ i → i < 704 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  checkBlock_sound (start := 696) (count := 8) rfl

private theorem checked688_704 : ∀ i, 688 ≤ i → i < 704 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  replay_split checked688_696 checked696_704

private theorem checked672_704 : ∀ i, 672 ≤ i → i < 704 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  replay_split checked672_688 checked688_704

private theorem checked640_704 : ∀ i, 640 ≤ i → i < 704 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  replay_split checked640_672 checked672_704

set_option maxHeartbeats 1000000 in
private theorem checked704_712 : ∀ i, 704 ≤ i → i < 712 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  checkBlock_sound (start := 704) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked712_720 : ∀ i, 712 ≤ i → i < 720 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  checkBlock_sound (start := 712) (count := 8) rfl

private theorem checked704_720 : ∀ i, 704 ≤ i → i < 720 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  replay_split checked704_712 checked712_720

set_option maxHeartbeats 1000000 in
private theorem checked720_728 : ∀ i, 720 ≤ i → i < 728 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  checkBlock_sound (start := 720) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked728_736 : ∀ i, 728 ≤ i → i < 736 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  checkBlock_sound (start := 728) (count := 8) rfl

private theorem checked720_736 : ∀ i, 720 ≤ i → i < 736 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  replay_split checked720_728 checked728_736

private theorem checked704_736 : ∀ i, 704 ≤ i → i < 736 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  replay_split checked704_720 checked720_736

set_option maxHeartbeats 1000000 in
private theorem checked736_744 : ∀ i, 736 ≤ i → i < 744 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  checkBlock_sound (start := 736) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked744_752 : ∀ i, 744 ≤ i → i < 752 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  checkBlock_sound (start := 744) (count := 8) rfl

private theorem checked736_752 : ∀ i, 736 ≤ i → i < 752 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  replay_split checked736_744 checked744_752

set_option maxHeartbeats 1000000 in
private theorem checked752_760 : ∀ i, 752 ≤ i → i < 760 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  checkBlock_sound (start := 752) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked760_768 : ∀ i, 760 ≤ i → i < 768 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  checkBlock_sound (start := 760) (count := 8) rfl

private theorem checked752_768 : ∀ i, 752 ≤ i → i < 768 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  replay_split checked752_760 checked760_768

private theorem checked736_768 : ∀ i, 736 ≤ i → i < 768 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  replay_split checked736_752 checked752_768

private theorem checked704_768 : ∀ i, 704 ≤ i → i < 768 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  replay_split checked704_736 checked736_768

private theorem checked640_768 : ∀ i, 640 ≤ i → i < 768 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  replay_split checked640_704 checked704_768

theorem checked512_768 : ∀ i, 512 ≤ i → i < 768 → (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  replay_split checked512_640 checked640_768

set_option linter.style.longLine.maxLineLength 141

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target52.Patterns100512
