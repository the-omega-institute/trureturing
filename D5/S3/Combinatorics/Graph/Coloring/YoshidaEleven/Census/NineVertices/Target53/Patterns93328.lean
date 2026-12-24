/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target53/Patterns93328
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target53/Upper.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target53/Upper.patterns_checked
   digest: Check a contiguous block of the certificate for H??G?Fo. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target53.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target53.Patterns93328

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 1000000 in
private theorem checked3328_3336 : ∀ i, 3328 ≤ i → i < 3336 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3328) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked3336_3344 : ∀ i, 3336 ≤ i → i < 3344 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3336) (count := 8) rfl

private theorem checked3328_3344 : ∀ i, 3328 ≤ i → i < 3344 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked3328_3336 checked3336_3344

set_option maxHeartbeats 1000000 in
private theorem checked3344_3352 : ∀ i, 3344 ≤ i → i < 3352 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3344) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked3352_3360 : ∀ i, 3352 ≤ i → i < 3360 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3352) (count := 8) rfl

private theorem checked3344_3360 : ∀ i, 3344 ≤ i → i < 3360 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked3344_3352 checked3352_3360

private theorem checked3328_3360 : ∀ i, 3328 ≤ i → i < 3360 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked3328_3344 checked3344_3360

set_option maxHeartbeats 1000000 in
private theorem checked3360_3368 : ∀ i, 3360 ≤ i → i < 3368 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3360) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked3368_3376 : ∀ i, 3368 ≤ i → i < 3376 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3368) (count := 8) rfl

private theorem checked3360_3376 : ∀ i, 3360 ≤ i → i < 3376 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked3360_3368 checked3368_3376

set_option maxHeartbeats 1000000 in
private theorem checked3376_3384 : ∀ i, 3376 ≤ i → i < 3384 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3376) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked3384_3392 : ∀ i, 3384 ≤ i → i < 3392 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3384) (count := 8) rfl

private theorem checked3376_3392 : ∀ i, 3376 ≤ i → i < 3392 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked3376_3384 checked3384_3392

private theorem checked3360_3392 : ∀ i, 3360 ≤ i → i < 3392 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked3360_3376 checked3376_3392

private theorem checked3328_3392 : ∀ i, 3328 ≤ i → i < 3392 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked3328_3360 checked3360_3392

set_option maxHeartbeats 1000000 in
private theorem checked3392_3400 : ∀ i, 3392 ≤ i → i < 3400 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3392) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked3400_3408 : ∀ i, 3400 ≤ i → i < 3408 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3400) (count := 8) rfl

private theorem checked3392_3408 : ∀ i, 3392 ≤ i → i < 3408 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked3392_3400 checked3400_3408

set_option maxHeartbeats 1000000 in
private theorem checked3408_3416 : ∀ i, 3408 ≤ i → i < 3416 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3408) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked3416_3424 : ∀ i, 3416 ≤ i → i < 3424 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3416) (count := 8) rfl

private theorem checked3408_3424 : ∀ i, 3408 ≤ i → i < 3424 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked3408_3416 checked3416_3424

private theorem checked3392_3424 : ∀ i, 3392 ≤ i → i < 3424 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked3392_3408 checked3408_3424

set_option maxHeartbeats 1000000 in
private theorem checked3424_3432 : ∀ i, 3424 ≤ i → i < 3432 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3424) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked3432_3440 : ∀ i, 3432 ≤ i → i < 3440 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3432) (count := 8) rfl

private theorem checked3424_3440 : ∀ i, 3424 ≤ i → i < 3440 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked3424_3432 checked3432_3440

set_option maxHeartbeats 1000000 in
private theorem checked3440_3448 : ∀ i, 3440 ≤ i → i < 3448 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3440) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked3448_3456 : ∀ i, 3448 ≤ i → i < 3456 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3448) (count := 8) rfl

private theorem checked3440_3456 : ∀ i, 3440 ≤ i → i < 3456 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked3440_3448 checked3448_3456

private theorem checked3424_3456 : ∀ i, 3424 ≤ i → i < 3456 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked3424_3440 checked3440_3456

private theorem checked3392_3456 : ∀ i, 3392 ≤ i → i < 3456 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked3392_3424 checked3424_3456

private theorem checked3328_3456 : ∀ i, 3328 ≤ i → i < 3456 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked3328_3392 checked3392_3456

set_option maxHeartbeats 1000000 in
private theorem checked3456_3464 : ∀ i, 3456 ≤ i → i < 3464 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3456) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked3464_3472 : ∀ i, 3464 ≤ i → i < 3472 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3464) (count := 8) rfl

private theorem checked3456_3472 : ∀ i, 3456 ≤ i → i < 3472 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked3456_3464 checked3464_3472

set_option maxHeartbeats 1000000 in
private theorem checked3472_3480 : ∀ i, 3472 ≤ i → i < 3480 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3472) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked3480_3488 : ∀ i, 3480 ≤ i → i < 3488 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3480) (count := 8) rfl

private theorem checked3472_3488 : ∀ i, 3472 ≤ i → i < 3488 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked3472_3480 checked3480_3488

private theorem checked3456_3488 : ∀ i, 3456 ≤ i → i < 3488 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked3456_3472 checked3472_3488

set_option maxHeartbeats 1000000 in
private theorem checked3488_3496 : ∀ i, 3488 ≤ i → i < 3496 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3488) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked3496_3504 : ∀ i, 3496 ≤ i → i < 3504 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3496) (count := 8) rfl

private theorem checked3488_3504 : ∀ i, 3488 ≤ i → i < 3504 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked3488_3496 checked3496_3504

set_option maxHeartbeats 1000000 in
private theorem checked3504_3512 : ∀ i, 3504 ≤ i → i < 3512 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3504) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked3512_3520 : ∀ i, 3512 ≤ i → i < 3520 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3512) (count := 8) rfl

private theorem checked3504_3520 : ∀ i, 3504 ≤ i → i < 3520 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked3504_3512 checked3512_3520

private theorem checked3488_3520 : ∀ i, 3488 ≤ i → i < 3520 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked3488_3504 checked3504_3520

private theorem checked3456_3520 : ∀ i, 3456 ≤ i → i < 3520 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked3456_3488 checked3488_3520

set_option maxHeartbeats 1000000 in
private theorem checked3520_3528 : ∀ i, 3520 ≤ i → i < 3528 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3520) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked3528_3536 : ∀ i, 3528 ≤ i → i < 3536 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3528) (count := 8) rfl

private theorem checked3520_3536 : ∀ i, 3520 ≤ i → i < 3536 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked3520_3528 checked3528_3536

set_option maxHeartbeats 1000000 in
private theorem checked3536_3544 : ∀ i, 3536 ≤ i → i < 3544 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3536) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked3544_3552 : ∀ i, 3544 ≤ i → i < 3552 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3544) (count := 8) rfl

private theorem checked3536_3552 : ∀ i, 3536 ≤ i → i < 3552 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked3536_3544 checked3544_3552

private theorem checked3520_3552 : ∀ i, 3520 ≤ i → i < 3552 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked3520_3536 checked3536_3552

set_option maxHeartbeats 1000000 in
private theorem checked3552_3560 : ∀ i, 3552 ≤ i → i < 3560 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3552) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked3560_3568 : ∀ i, 3560 ≤ i → i < 3568 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3560) (count := 8) rfl

private theorem checked3552_3568 : ∀ i, 3552 ≤ i → i < 3568 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked3552_3560 checked3560_3568

set_option maxHeartbeats 1000000 in
private theorem checked3568_3576 : ∀ i, 3568 ≤ i → i < 3576 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3568) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked3576_3584 : ∀ i, 3576 ≤ i → i < 3584 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 3576) (count := 8) rfl

private theorem checked3568_3584 : ∀ i, 3568 ≤ i → i < 3584 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked3568_3576 checked3576_3584

private theorem checked3552_3584 : ∀ i, 3552 ≤ i → i < 3584 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked3552_3568 checked3568_3584

private theorem checked3520_3584 : ∀ i, 3520 ≤ i → i < 3584 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked3520_3552 checked3552_3584

private theorem checked3456_3584 : ∀ i, 3456 ≤ i → i < 3584 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked3456_3520 checked3520_3584

theorem checked3328_3584 : ∀ i, 3328 ≤ i → i < 3584 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked3328_3456 checked3456_3584

set_option linter.style.longLine.maxLineLength 143

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target53.Patterns93328
