/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/PatternChecks/Order9/Block1/Patterns95376
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/Patterns.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/PatternChecks/Order9/Block1/Patterns95376.checked5376_5632
   digest: Check a block of order-9 chain patterns. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Data

/-! Check a block of order-9 chain patterns. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns95376

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 2000000 in
private theorem checked5376_5384 : ∀ i, 5376 ≤ i → i < 5384 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 5376) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5384_5392 : ∀ i, 5384 ≤ i → i < 5392 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 5384) (count := 8) rfl

private theorem checked5376_5392 : ∀ i, 5376 ≤ i → i < 5392 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked5376_5384 checked5384_5392

set_option maxHeartbeats 2000000 in
private theorem checked5392_5400 : ∀ i, 5392 ≤ i → i < 5400 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 5392) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5400_5408 : ∀ i, 5400 ≤ i → i < 5408 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 5400) (count := 8) rfl

private theorem checked5392_5408 : ∀ i, 5392 ≤ i → i < 5408 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked5392_5400 checked5400_5408

private theorem checked5376_5408 : ∀ i, 5376 ≤ i → i < 5408 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked5376_5392 checked5392_5408

set_option maxHeartbeats 2000000 in
private theorem checked5408_5416 : ∀ i, 5408 ≤ i → i < 5416 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 5408) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5416_5424 : ∀ i, 5416 ≤ i → i < 5424 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 5416) (count := 8) rfl

private theorem checked5408_5424 : ∀ i, 5408 ≤ i → i < 5424 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked5408_5416 checked5416_5424

set_option maxHeartbeats 2000000 in
private theorem checked5424_5432 : ∀ i, 5424 ≤ i → i < 5432 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 5424) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5432_5440 : ∀ i, 5432 ≤ i → i < 5440 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 5432) (count := 8) rfl

private theorem checked5424_5440 : ∀ i, 5424 ≤ i → i < 5440 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked5424_5432 checked5432_5440

private theorem checked5408_5440 : ∀ i, 5408 ≤ i → i < 5440 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked5408_5424 checked5424_5440

private theorem checked5376_5440 : ∀ i, 5376 ≤ i → i < 5440 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked5376_5408 checked5408_5440

set_option maxHeartbeats 2000000 in
private theorem checked5440_5448 : ∀ i, 5440 ≤ i → i < 5448 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 5440) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5448_5456 : ∀ i, 5448 ≤ i → i < 5456 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 5448) (count := 8) rfl

private theorem checked5440_5456 : ∀ i, 5440 ≤ i → i < 5456 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked5440_5448 checked5448_5456

set_option maxHeartbeats 2000000 in
private theorem checked5456_5464 : ∀ i, 5456 ≤ i → i < 5464 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 5456) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5464_5472 : ∀ i, 5464 ≤ i → i < 5472 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 5464) (count := 8) rfl

private theorem checked5456_5472 : ∀ i, 5456 ≤ i → i < 5472 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked5456_5464 checked5464_5472

private theorem checked5440_5472 : ∀ i, 5440 ≤ i → i < 5472 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked5440_5456 checked5456_5472

set_option maxHeartbeats 2000000 in
private theorem checked5472_5480 : ∀ i, 5472 ≤ i → i < 5480 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 5472) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5480_5488 : ∀ i, 5480 ≤ i → i < 5488 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 5480) (count := 8) rfl

private theorem checked5472_5488 : ∀ i, 5472 ≤ i → i < 5488 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked5472_5480 checked5480_5488

set_option maxHeartbeats 2000000 in
private theorem checked5488_5496 : ∀ i, 5488 ≤ i → i < 5496 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 5488) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5496_5504 : ∀ i, 5496 ≤ i → i < 5504 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 5496) (count := 8) rfl

private theorem checked5488_5504 : ∀ i, 5488 ≤ i → i < 5504 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked5488_5496 checked5496_5504

private theorem checked5472_5504 : ∀ i, 5472 ≤ i → i < 5504 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked5472_5488 checked5488_5504

private theorem checked5440_5504 : ∀ i, 5440 ≤ i → i < 5504 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked5440_5472 checked5472_5504

private theorem checked5376_5504 : ∀ i, 5376 ≤ i → i < 5504 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked5376_5440 checked5440_5504

set_option maxHeartbeats 2000000 in
private theorem checked5504_5512 : ∀ i, 5504 ≤ i → i < 5512 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 5504) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5512_5520 : ∀ i, 5512 ≤ i → i < 5520 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 5512) (count := 8) rfl

private theorem checked5504_5520 : ∀ i, 5504 ≤ i → i < 5520 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked5504_5512 checked5512_5520

set_option maxHeartbeats 2000000 in
private theorem checked5520_5528 : ∀ i, 5520 ≤ i → i < 5528 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 5520) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5528_5536 : ∀ i, 5528 ≤ i → i < 5536 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 5528) (count := 8) rfl

private theorem checked5520_5536 : ∀ i, 5520 ≤ i → i < 5536 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked5520_5528 checked5528_5536

private theorem checked5504_5536 : ∀ i, 5504 ≤ i → i < 5536 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked5504_5520 checked5520_5536

set_option maxHeartbeats 2000000 in
private theorem checked5536_5544 : ∀ i, 5536 ≤ i → i < 5544 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 5536) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5544_5552 : ∀ i, 5544 ≤ i → i < 5552 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 5544) (count := 8) rfl

private theorem checked5536_5552 : ∀ i, 5536 ≤ i → i < 5552 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked5536_5544 checked5544_5552

set_option maxHeartbeats 2000000 in
private theorem checked5552_5560 : ∀ i, 5552 ≤ i → i < 5560 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 5552) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5560_5568 : ∀ i, 5560 ≤ i → i < 5568 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 5560) (count := 8) rfl

private theorem checked5552_5568 : ∀ i, 5552 ≤ i → i < 5568 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked5552_5560 checked5560_5568

private theorem checked5536_5568 : ∀ i, 5536 ≤ i → i < 5568 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked5536_5552 checked5552_5568

private theorem checked5504_5568 : ∀ i, 5504 ≤ i → i < 5568 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked5504_5536 checked5536_5568

set_option maxHeartbeats 2000000 in
private theorem checked5568_5576 : ∀ i, 5568 ≤ i → i < 5576 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 5568) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5576_5584 : ∀ i, 5576 ≤ i → i < 5584 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 5576) (count := 8) rfl

private theorem checked5568_5584 : ∀ i, 5568 ≤ i → i < 5584 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked5568_5576 checked5576_5584

set_option maxHeartbeats 2000000 in
private theorem checked5584_5592 : ∀ i, 5584 ≤ i → i < 5592 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 5584) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5592_5600 : ∀ i, 5592 ≤ i → i < 5600 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 5592) (count := 8) rfl

private theorem checked5584_5600 : ∀ i, 5584 ≤ i → i < 5600 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked5584_5592 checked5592_5600

private theorem checked5568_5600 : ∀ i, 5568 ≤ i → i < 5600 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked5568_5584 checked5584_5600

set_option maxHeartbeats 2000000 in
private theorem checked5600_5608 : ∀ i, 5600 ≤ i → i < 5608 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 5600) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5608_5616 : ∀ i, 5608 ≤ i → i < 5616 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 5608) (count := 8) rfl

private theorem checked5600_5616 : ∀ i, 5600 ≤ i → i < 5616 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked5600_5608 checked5608_5616

set_option maxHeartbeats 2000000 in
private theorem checked5616_5624 : ∀ i, 5616 ≤ i → i < 5624 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 5616) (count := 8) rfl

set_option maxHeartbeats 2000000 in
private theorem checked5624_5632 : ∀ i, 5624 ≤ i → i < 5632 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  checkBlock_sound (start := 5624) (count := 8) rfl

private theorem checked5616_5632 : ∀ i, 5616 ≤ i → i < 5632 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked5616_5624 checked5624_5632

private theorem checked5600_5632 : ∀ i, 5600 ≤ i → i < 5632 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked5600_5616 checked5616_5632

private theorem checked5568_5632 : ∀ i, 5568 ≤ i → i < 5632 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked5568_5600 checked5600_5632

private theorem checked5504_5632 : ∀ i, 5504 ≤ i → i < 5632 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked5504_5568 checked5568_5632

theorem checked5376_5632 : ∀ i, 5376 ≤ i → i < 5632 →
    checkPatternAt edges 9 (table.read 9 i) = true :=
  replay_split checked5376_5504 checked5504_5632

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns95376
