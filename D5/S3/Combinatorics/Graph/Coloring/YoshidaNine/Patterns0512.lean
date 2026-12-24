/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Patterns0512
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/FiniteCoverage.ordinaryRows; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Patterns0512.patterns0512_checked
   digest: Replay a block of projected chain checks at the order-nine threshold. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.WitnessData

/-! Replay a block of projected chain checks at the order-nine threshold. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaNine

open YoshidaCycleProbe
set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option exponentiation.threshold 16384

private theorem patterns512_520 : ∀ i, 512 ≤ i → i < 520 → checkPattern8 i = true :=
  checkBlock_sound (start := 512) (count := 8) rfl

private theorem patterns520_528 : ∀ i, 520 ≤ i → i < 528 → checkPattern8 i = true :=
  checkBlock_sound (start := 520) (count := 8) rfl

private theorem patterns528_536 : ∀ i, 528 ≤ i → i < 536 → checkPattern8 i = true :=
  checkBlock_sound (start := 528) (count := 8) rfl

private theorem patterns536_544 : ∀ i, 536 ≤ i → i < 544 → checkPattern8 i = true :=
  checkBlock_sound (start := 536) (count := 8) rfl

private theorem patterns544_552 : ∀ i, 544 ≤ i → i < 552 → checkPattern8 i = true :=
  checkBlock_sound (start := 544) (count := 8) rfl

private theorem patterns552_560 : ∀ i, 552 ≤ i → i < 560 → checkPattern8 i = true :=
  checkBlock_sound (start := 552) (count := 8) rfl

private theorem patterns560_568 : ∀ i, 560 ≤ i → i < 568 → checkPattern8 i = true :=
  checkBlock_sound (start := 560) (count := 8) rfl

private theorem patterns568_576 : ∀ i, 568 ≤ i → i < 576 → checkPattern8 i = true :=
  checkBlock_sound (start := 568) (count := 8) rfl

private theorem patterns576_584 : ∀ i, 576 ≤ i → i < 584 → checkPattern8 i = true :=
  checkBlock_sound (start := 576) (count := 8) rfl

private theorem patterns584_592 : ∀ i, 584 ≤ i → i < 592 → checkPattern8 i = true :=
  checkBlock_sound (start := 584) (count := 8) rfl

private theorem patterns592_600 : ∀ i, 592 ≤ i → i < 600 → checkPattern8 i = true :=
  checkBlock_sound (start := 592) (count := 8) rfl

private theorem patterns600_608 : ∀ i, 600 ≤ i → i < 608 → checkPattern8 i = true :=
  checkBlock_sound (start := 600) (count := 8) rfl

private theorem patterns608_616 : ∀ i, 608 ≤ i → i < 616 → checkPattern8 i = true :=
  checkBlock_sound (start := 608) (count := 8) rfl

private theorem patterns616_624 : ∀ i, 616 ≤ i → i < 624 → checkPattern8 i = true :=
  checkBlock_sound (start := 616) (count := 8) rfl

private theorem patterns624_632 : ∀ i, 624 ≤ i → i < 632 → checkPattern8 i = true :=
  checkBlock_sound (start := 624) (count := 8) rfl

private theorem patterns632_640 : ∀ i, 632 ≤ i → i < 640 → checkPattern8 i = true :=
  checkBlock_sound (start := 632) (count := 8) rfl

private theorem patterns512_528 : ∀ i, 512 ≤ i → i < 528 → checkPattern8 i = true :=
  replay_split patterns512_520 patterns520_528

private theorem patterns528_544 : ∀ i, 528 ≤ i → i < 544 → checkPattern8 i = true :=
  replay_split patterns528_536 patterns536_544

private theorem patterns544_560 : ∀ i, 544 ≤ i → i < 560 → checkPattern8 i = true :=
  replay_split patterns544_552 patterns552_560

private theorem patterns560_576 : ∀ i, 560 ≤ i → i < 576 → checkPattern8 i = true :=
  replay_split patterns560_568 patterns568_576

private theorem patterns576_592 : ∀ i, 576 ≤ i → i < 592 → checkPattern8 i = true :=
  replay_split patterns576_584 patterns584_592

private theorem patterns592_608 : ∀ i, 592 ≤ i → i < 608 → checkPattern8 i = true :=
  replay_split patterns592_600 patterns600_608

private theorem patterns608_624 : ∀ i, 608 ≤ i → i < 624 → checkPattern8 i = true :=
  replay_split patterns608_616 patterns616_624

private theorem patterns624_640 : ∀ i, 624 ≤ i → i < 640 → checkPattern8 i = true :=
  replay_split patterns624_632 patterns632_640

private theorem patterns512_544 : ∀ i, 512 ≤ i → i < 544 → checkPattern8 i = true :=
  replay_split patterns512_528 patterns528_544

private theorem patterns544_576 : ∀ i, 544 ≤ i → i < 576 → checkPattern8 i = true :=
  replay_split patterns544_560 patterns560_576

private theorem patterns576_608 : ∀ i, 576 ≤ i → i < 608 → checkPattern8 i = true :=
  replay_split patterns576_592 patterns592_608

private theorem patterns608_640 : ∀ i, 608 ≤ i → i < 640 → checkPattern8 i = true :=
  replay_split patterns608_624 patterns624_640

private theorem patterns512_576 : ∀ i, 512 ≤ i → i < 576 → checkPattern8 i = true :=
  replay_split patterns512_544 patterns544_576

private theorem patterns576_640 : ∀ i, 576 ≤ i → i < 640 → checkPattern8 i = true :=
  replay_split patterns576_608 patterns608_640

private theorem patterns512_640 : ∀ i, 512 ≤ i → i < 640 → checkPattern8 i = true :=
  replay_split patterns512_576 patterns576_640

theorem patterns0512_checked (i : Nat) (hl : 512 ≤ i) (hu : i < 640) :
    checkPattern8 i = true :=
  patterns512_640 i hl hu

-- The utility header contains fully qualified declaration addresses.
set_option linter.style.longLine.maxLineLength 206

end D5.S3.Combinatorics.Graph.Coloring.YoshidaNine
