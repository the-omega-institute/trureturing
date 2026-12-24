/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Census/Target26/Patterns80512
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Census/Target26/Upper.forces_nine; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Census/Target26/Patterns80512.checked512_590
   digest: Check patterns on eight vertices for F@G]?. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target26.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target26.Patterns80512

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness Replay

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 500000 in
private theorem checked512_520 : ∀ i, 512 ≤ i → i < 520 → checkPattern8 edges grouped i = true :=
  checkBlock_sound (start := 512) (count := 8) rfl

set_option maxHeartbeats 500000 in
private theorem checked520_528 : ∀ i, 520 ≤ i → i < 528 → checkPattern8 edges grouped i = true :=
  checkBlock_sound (start := 520) (count := 8) rfl

private theorem checked512_528 : ∀ i, 512 ≤ i → i < 528 → checkPattern8 edges grouped i = true :=
  replay_split checked512_520 checked520_528

set_option maxHeartbeats 500000 in
private theorem checked528_536 : ∀ i, 528 ≤ i → i < 536 → checkPattern8 edges grouped i = true :=
  checkBlock_sound (start := 528) (count := 8) rfl

set_option maxHeartbeats 500000 in
private theorem checked536_544 : ∀ i, 536 ≤ i → i < 544 → checkPattern8 edges grouped i = true :=
  checkBlock_sound (start := 536) (count := 8) rfl

set_option maxHeartbeats 500000 in
private theorem checked544_552 : ∀ i, 544 ≤ i → i < 552 → checkPattern8 edges grouped i = true :=
  checkBlock_sound (start := 544) (count := 8) rfl

private theorem checked536_552 : ∀ i, 536 ≤ i → i < 552 → checkPattern8 edges grouped i = true :=
  replay_split checked536_544 checked544_552

private theorem checked528_552 : ∀ i, 528 ≤ i → i < 552 → checkPattern8 edges grouped i = true :=
  replay_split checked528_536 checked536_552

private theorem checked512_552 : ∀ i, 512 ≤ i → i < 552 → checkPattern8 edges grouped i = true :=
  replay_split checked512_528 checked528_552

set_option maxHeartbeats 500000 in
private theorem checked552_560 : ∀ i, 552 ≤ i → i < 560 → checkPattern8 edges grouped i = true :=
  checkBlock_sound (start := 552) (count := 8) rfl

set_option maxHeartbeats 500000 in
private theorem checked560_568 : ∀ i, 560 ≤ i → i < 568 → checkPattern8 edges grouped i = true :=
  checkBlock_sound (start := 560) (count := 8) rfl

private theorem checked552_568 : ∀ i, 552 ≤ i → i < 568 → checkPattern8 edges grouped i = true :=
  replay_split checked552_560 checked560_568

set_option maxHeartbeats 500000 in
private theorem checked568_576 : ∀ i, 568 ≤ i → i < 576 → checkPattern8 edges grouped i = true :=
  checkBlock_sound (start := 568) (count := 8) rfl

set_option maxHeartbeats 500000 in
private theorem checked576_584 : ∀ i, 576 ≤ i → i < 584 → checkPattern8 edges grouped i = true :=
  checkBlock_sound (start := 576) (count := 8) rfl

set_option maxHeartbeats 500000 in
private theorem checked584_590 : ∀ i, 584 ≤ i → i < 590 → checkPattern8 edges grouped i = true :=
  checkBlock_sound (start := 584) (count := 6) rfl

private theorem checked576_590 : ∀ i, 576 ≤ i → i < 590 → checkPattern8 edges grouped i = true :=
  replay_split checked576_584 checked584_590

private theorem checked568_590 : ∀ i, 568 ≤ i → i < 590 → checkPattern8 edges grouped i = true :=
  replay_split checked568_576 checked576_590

private theorem checked552_590 : ∀ i, 552 ≤ i → i < 590 → checkPattern8 edges grouped i = true :=
  replay_split checked552_568 checked568_590

theorem checked512_590 :
     ∀ i, 512 ≤ i → i < 590 → checkPattern8 edges grouped i = true :=
  replay_split checked512_552 checked552_590

-- The utility header and packed data can contain long lines.
set_option linter.style.longLine.maxLineLength 223

end D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target26.Patterns80512
