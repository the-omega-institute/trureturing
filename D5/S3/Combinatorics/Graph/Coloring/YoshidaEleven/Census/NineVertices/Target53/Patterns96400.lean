/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target53/Patterns96400
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target53/Upper.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target53/Upper.patterns_checked
   digest: Check a contiguous block of the certificate for H??G?Fo. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target53.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target53.Patterns96400

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 1000000 in
private theorem checked6400_6408 : ∀ i, 6400 ≤ i → i < 6408 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6400) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked6408_6416 : ∀ i, 6408 ≤ i → i < 6416 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6408) (count := 8) rfl

private theorem checked6400_6416 : ∀ i, 6400 ≤ i → i < 6416 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6400_6408 checked6408_6416

set_option maxHeartbeats 1000000 in
private theorem checked6416_6424 : ∀ i, 6416 ≤ i → i < 6424 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6416) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked6424_6432 : ∀ i, 6424 ≤ i → i < 6432 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6424) (count := 8) rfl

private theorem checked6416_6432 : ∀ i, 6416 ≤ i → i < 6432 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6416_6424 checked6424_6432

private theorem checked6400_6432 : ∀ i, 6400 ≤ i → i < 6432 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6400_6416 checked6416_6432

set_option maxHeartbeats 1000000 in
private theorem checked6432_6440 : ∀ i, 6432 ≤ i → i < 6440 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6432) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked6440_6448 : ∀ i, 6440 ≤ i → i < 6448 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6440) (count := 8) rfl

private theorem checked6432_6448 : ∀ i, 6432 ≤ i → i < 6448 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6432_6440 checked6440_6448

set_option maxHeartbeats 1000000 in
private theorem checked6448_6456 : ∀ i, 6448 ≤ i → i < 6456 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6448) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked6456_6464 : ∀ i, 6456 ≤ i → i < 6464 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6456) (count := 8) rfl

private theorem checked6448_6464 : ∀ i, 6448 ≤ i → i < 6464 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6448_6456 checked6456_6464

private theorem checked6432_6464 : ∀ i, 6432 ≤ i → i < 6464 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6432_6448 checked6448_6464

private theorem checked6400_6464 : ∀ i, 6400 ≤ i → i < 6464 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6400_6432 checked6432_6464

set_option maxHeartbeats 1000000 in
private theorem checked6464_6472 : ∀ i, 6464 ≤ i → i < 6472 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6464) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked6472_6480 : ∀ i, 6472 ≤ i → i < 6480 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6472) (count := 8) rfl

private theorem checked6464_6480 : ∀ i, 6464 ≤ i → i < 6480 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6464_6472 checked6472_6480

set_option maxHeartbeats 1000000 in
private theorem checked6480_6488 : ∀ i, 6480 ≤ i → i < 6488 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6480) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked6488_6496 : ∀ i, 6488 ≤ i → i < 6496 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6488) (count := 8) rfl

private theorem checked6480_6496 : ∀ i, 6480 ≤ i → i < 6496 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6480_6488 checked6488_6496

private theorem checked6464_6496 : ∀ i, 6464 ≤ i → i < 6496 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6464_6480 checked6480_6496

set_option maxHeartbeats 1000000 in
private theorem checked6496_6504 : ∀ i, 6496 ≤ i → i < 6504 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6496) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked6504_6512 : ∀ i, 6504 ≤ i → i < 6512 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6504) (count := 8) rfl

private theorem checked6496_6512 : ∀ i, 6496 ≤ i → i < 6512 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6496_6504 checked6504_6512

set_option maxHeartbeats 1000000 in
private theorem checked6512_6520 : ∀ i, 6512 ≤ i → i < 6520 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6512) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked6520_6528 : ∀ i, 6520 ≤ i → i < 6528 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6520) (count := 8) rfl

private theorem checked6512_6528 : ∀ i, 6512 ≤ i → i < 6528 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6512_6520 checked6520_6528

private theorem checked6496_6528 : ∀ i, 6496 ≤ i → i < 6528 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6496_6512 checked6512_6528

private theorem checked6464_6528 : ∀ i, 6464 ≤ i → i < 6528 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6464_6496 checked6496_6528

private theorem checked6400_6528 : ∀ i, 6400 ≤ i → i < 6528 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6400_6464 checked6464_6528

set_option maxHeartbeats 1000000 in
private theorem checked6528_6536 : ∀ i, 6528 ≤ i → i < 6536 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6528) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked6536_6544 : ∀ i, 6536 ≤ i → i < 6544 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6536) (count := 8) rfl

private theorem checked6528_6544 : ∀ i, 6528 ≤ i → i < 6544 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6528_6536 checked6536_6544

set_option maxHeartbeats 1000000 in
private theorem checked6544_6552 : ∀ i, 6544 ≤ i → i < 6552 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6544) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked6552_6560 : ∀ i, 6552 ≤ i → i < 6560 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6552) (count := 8) rfl

private theorem checked6544_6560 : ∀ i, 6544 ≤ i → i < 6560 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6544_6552 checked6552_6560

private theorem checked6528_6560 : ∀ i, 6528 ≤ i → i < 6560 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6528_6544 checked6544_6560

set_option maxHeartbeats 1000000 in
private theorem checked6560_6568 : ∀ i, 6560 ≤ i → i < 6568 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6560) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked6568_6576 : ∀ i, 6568 ≤ i → i < 6576 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6568) (count := 8) rfl

private theorem checked6560_6576 : ∀ i, 6560 ≤ i → i < 6576 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6560_6568 checked6568_6576

set_option maxHeartbeats 1000000 in
private theorem checked6576_6584 : ∀ i, 6576 ≤ i → i < 6584 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6576) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked6584_6592 : ∀ i, 6584 ≤ i → i < 6592 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6584) (count := 8) rfl

private theorem checked6576_6592 : ∀ i, 6576 ≤ i → i < 6592 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6576_6584 checked6584_6592

private theorem checked6560_6592 : ∀ i, 6560 ≤ i → i < 6592 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6560_6576 checked6576_6592

private theorem checked6528_6592 : ∀ i, 6528 ≤ i → i < 6592 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6528_6560 checked6560_6592

set_option maxHeartbeats 1000000 in
private theorem checked6592_6600 : ∀ i, 6592 ≤ i → i < 6600 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6592) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked6600_6608 : ∀ i, 6600 ≤ i → i < 6608 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6600) (count := 8) rfl

private theorem checked6592_6608 : ∀ i, 6592 ≤ i → i < 6608 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6592_6600 checked6600_6608

set_option maxHeartbeats 1000000 in
private theorem checked6608_6616 : ∀ i, 6608 ≤ i → i < 6616 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6608) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked6616_6624 : ∀ i, 6616 ≤ i → i < 6624 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6616) (count := 8) rfl

private theorem checked6608_6624 : ∀ i, 6608 ≤ i → i < 6624 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6608_6616 checked6616_6624

private theorem checked6592_6624 : ∀ i, 6592 ≤ i → i < 6624 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6592_6608 checked6608_6624

set_option maxHeartbeats 1000000 in
private theorem checked6624_6632 : ∀ i, 6624 ≤ i → i < 6632 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6624) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked6632_6640 : ∀ i, 6632 ≤ i → i < 6640 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6632) (count := 8) rfl

private theorem checked6624_6640 : ∀ i, 6624 ≤ i → i < 6640 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6624_6632 checked6632_6640

set_option maxHeartbeats 1000000 in
private theorem checked6640_6648 : ∀ i, 6640 ≤ i → i < 6648 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6640) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked6648_6656 : ∀ i, 6648 ≤ i → i < 6656 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 6648) (count := 8) rfl

private theorem checked6640_6656 : ∀ i, 6640 ≤ i → i < 6656 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6640_6648 checked6648_6656

private theorem checked6624_6656 : ∀ i, 6624 ≤ i → i < 6656 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6624_6640 checked6640_6656

private theorem checked6592_6656 : ∀ i, 6592 ≤ i → i < 6656 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6592_6624 checked6624_6656

private theorem checked6528_6656 : ∀ i, 6528 ≤ i → i < 6656 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6528_6592 checked6592_6656

theorem checked6400_6656 : ∀ i, 6400 ≤ i → i < 6656 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked6400_6528 checked6528_6656

set_option linter.style.longLine.maxLineLength 143

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target53.Patterns96400
