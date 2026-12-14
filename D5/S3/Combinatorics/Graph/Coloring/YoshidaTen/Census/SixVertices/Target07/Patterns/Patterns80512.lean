/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Patterns/Patterns80512
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Upper.forces_ten; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target07/Patterns/Patterns80512.checked512_645
   digest: Check patterns80512 in the prefix replay for EwCW. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Patterns80512

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 800000 in
private theorem checked512_520 : ∀ i, 512 ≤ i → i < 520 → (fun i => checkPattern edges 8 (grouped.patterns8 i)) i = true :=
  checkBlock_sound (start := 512) (count := 8) rfl

set_option maxHeartbeats 800000 in
private theorem checked520_528 : ∀ i, 520 ≤ i → i < 528 → (fun i => checkPattern edges 8 (grouped.patterns8 i)) i = true :=
  checkBlock_sound (start := 520) (count := 8) rfl

private theorem checked512_528 : ∀ i, 512 ≤ i → i < 528 → (fun i => checkPattern edges 8 (grouped.patterns8 i)) i = true :=
  replay_split checked512_520 checked520_528

set_option maxHeartbeats 800000 in
private theorem checked528_536 : ∀ i, 528 ≤ i → i < 536 → (fun i => checkPattern edges 8 (grouped.patterns8 i)) i = true :=
  checkBlock_sound (start := 528) (count := 8) rfl

set_option maxHeartbeats 800000 in
private theorem checked536_544 : ∀ i, 536 ≤ i → i < 544 → (fun i => checkPattern edges 8 (grouped.patterns8 i)) i = true :=
  checkBlock_sound (start := 536) (count := 8) rfl

private theorem checked528_544 : ∀ i, 528 ≤ i → i < 544 → (fun i => checkPattern edges 8 (grouped.patterns8 i)) i = true :=
  replay_split checked528_536 checked536_544

private theorem checked512_544 : ∀ i, 512 ≤ i → i < 544 → (fun i => checkPattern edges 8 (grouped.patterns8 i)) i = true :=
  replay_split checked512_528 checked528_544

set_option maxHeartbeats 800000 in
private theorem checked544_552 : ∀ i, 544 ≤ i → i < 552 → (fun i => checkPattern edges 8 (grouped.patterns8 i)) i = true :=
  checkBlock_sound (start := 544) (count := 8) rfl

set_option maxHeartbeats 800000 in
private theorem checked552_560 : ∀ i, 552 ≤ i → i < 560 → (fun i => checkPattern edges 8 (grouped.patterns8 i)) i = true :=
  checkBlock_sound (start := 552) (count := 8) rfl

private theorem checked544_560 : ∀ i, 544 ≤ i → i < 560 → (fun i => checkPattern edges 8 (grouped.patterns8 i)) i = true :=
  replay_split checked544_552 checked552_560

set_option maxHeartbeats 800000 in
private theorem checked560_568 : ∀ i, 560 ≤ i → i < 568 → (fun i => checkPattern edges 8 (grouped.patterns8 i)) i = true :=
  checkBlock_sound (start := 560) (count := 8) rfl

set_option maxHeartbeats 800000 in
private theorem checked568_576 : ∀ i, 568 ≤ i → i < 576 → (fun i => checkPattern edges 8 (grouped.patterns8 i)) i = true :=
  checkBlock_sound (start := 568) (count := 8) rfl

private theorem checked560_576 : ∀ i, 560 ≤ i → i < 576 → (fun i => checkPattern edges 8 (grouped.patterns8 i)) i = true :=
  replay_split checked560_568 checked568_576

private theorem checked544_576 : ∀ i, 544 ≤ i → i < 576 → (fun i => checkPattern edges 8 (grouped.patterns8 i)) i = true :=
  replay_split checked544_560 checked560_576

private theorem checked512_576 : ∀ i, 512 ≤ i → i < 576 → (fun i => checkPattern edges 8 (grouped.patterns8 i)) i = true :=
  replay_split checked512_544 checked544_576

set_option maxHeartbeats 800000 in
private theorem checked576_584 : ∀ i, 576 ≤ i → i < 584 → (fun i => checkPattern edges 8 (grouped.patterns8 i)) i = true :=
  checkBlock_sound (start := 576) (count := 8) rfl

set_option maxHeartbeats 800000 in
private theorem checked584_592 : ∀ i, 584 ≤ i → i < 592 → (fun i => checkPattern edges 8 (grouped.patterns8 i)) i = true :=
  checkBlock_sound (start := 584) (count := 8) rfl

private theorem checked576_592 : ∀ i, 576 ≤ i → i < 592 → (fun i => checkPattern edges 8 (grouped.patterns8 i)) i = true :=
  replay_split checked576_584 checked584_592

set_option maxHeartbeats 800000 in
private theorem checked592_600 : ∀ i, 592 ≤ i → i < 600 → (fun i => checkPattern edges 8 (grouped.patterns8 i)) i = true :=
  checkBlock_sound (start := 592) (count := 8) rfl

set_option maxHeartbeats 800000 in
private theorem checked600_608 : ∀ i, 600 ≤ i → i < 608 → (fun i => checkPattern edges 8 (grouped.patterns8 i)) i = true :=
  checkBlock_sound (start := 600) (count := 8) rfl

private theorem checked592_608 : ∀ i, 592 ≤ i → i < 608 → (fun i => checkPattern edges 8 (grouped.patterns8 i)) i = true :=
  replay_split checked592_600 checked600_608

private theorem checked576_608 : ∀ i, 576 ≤ i → i < 608 → (fun i => checkPattern edges 8 (grouped.patterns8 i)) i = true :=
  replay_split checked576_592 checked592_608

set_option maxHeartbeats 800000 in
private theorem checked608_616 : ∀ i, 608 ≤ i → i < 616 → (fun i => checkPattern edges 8 (grouped.patterns8 i)) i = true :=
  checkBlock_sound (start := 608) (count := 8) rfl

set_option maxHeartbeats 800000 in
private theorem checked616_624 : ∀ i, 616 ≤ i → i < 624 → (fun i => checkPattern edges 8 (grouped.patterns8 i)) i = true :=
  checkBlock_sound (start := 616) (count := 8) rfl

private theorem checked608_624 : ∀ i, 608 ≤ i → i < 624 → (fun i => checkPattern edges 8 (grouped.patterns8 i)) i = true :=
  replay_split checked608_616 checked616_624

set_option maxHeartbeats 800000 in
private theorem checked624_632 : ∀ i, 624 ≤ i → i < 632 → (fun i => checkPattern edges 8 (grouped.patterns8 i)) i = true :=
  checkBlock_sound (start := 624) (count := 8) rfl

set_option maxHeartbeats 800000 in
private theorem checked632_640 : ∀ i, 632 ≤ i → i < 640 → (fun i => checkPattern edges 8 (grouped.patterns8 i)) i = true :=
  checkBlock_sound (start := 632) (count := 8) rfl

set_option maxHeartbeats 800000 in
private theorem checked640_645 : ∀ i, 640 ≤ i → i < 645 → (fun i => checkPattern edges 8 (grouped.patterns8 i)) i = true :=
  checkBlock_sound (start := 640) (count := 5) rfl

private theorem checked632_645 : ∀ i, 632 ≤ i → i < 645 → (fun i => checkPattern edges 8 (grouped.patterns8 i)) i = true :=
  replay_split checked632_640 checked640_645

private theorem checked624_645 : ∀ i, 624 ≤ i → i < 645 → (fun i => checkPattern edges 8 (grouped.patterns8 i)) i = true :=
  replay_split checked624_632 checked632_645

private theorem checked608_645 : ∀ i, 608 ≤ i → i < 645 → (fun i => checkPattern edges 8 (grouped.patterns8 i)) i = true :=
  replay_split checked608_624 checked624_645

private theorem checked576_645 : ∀ i, 576 ≤ i → i < 645 → (fun i => checkPattern edges 8 (grouped.patterns8 i)) i = true :=
  replay_split checked576_608 checked608_645

theorem checked512_645 : ∀ i, 512 ≤ i → i < 645 → (fun i => checkPattern edges 8 (grouped.patterns8 i)) i = true :=
  replay_split checked512_576 checked576_645

set_option linter.style.longLine.maxLineLength 253

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target07.Patterns80512
