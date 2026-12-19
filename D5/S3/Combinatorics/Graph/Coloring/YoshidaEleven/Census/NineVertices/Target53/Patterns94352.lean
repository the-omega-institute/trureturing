/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target53/Patterns94352
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target53/Upper.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target53/Upper.patterns_checked
   digest: Check a contiguous block of the certificate for H??G?Fo. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target53.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target53.Patterns94352

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 1000000 in
private theorem checked4352_4360 : ∀ i, 4352 ≤ i → i < 4360 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4352) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked4360_4368 : ∀ i, 4360 ≤ i → i < 4368 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4360) (count := 8) rfl

private theorem checked4352_4368 : ∀ i, 4352 ≤ i → i < 4368 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4352_4360 checked4360_4368

set_option maxHeartbeats 1000000 in
private theorem checked4368_4376 : ∀ i, 4368 ≤ i → i < 4376 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4368) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked4376_4384 : ∀ i, 4376 ≤ i → i < 4384 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4376) (count := 8) rfl

private theorem checked4368_4384 : ∀ i, 4368 ≤ i → i < 4384 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4368_4376 checked4376_4384

private theorem checked4352_4384 : ∀ i, 4352 ≤ i → i < 4384 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4352_4368 checked4368_4384

set_option maxHeartbeats 1000000 in
private theorem checked4384_4392 : ∀ i, 4384 ≤ i → i < 4392 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4384) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked4392_4400 : ∀ i, 4392 ≤ i → i < 4400 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4392) (count := 8) rfl

private theorem checked4384_4400 : ∀ i, 4384 ≤ i → i < 4400 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4384_4392 checked4392_4400

set_option maxHeartbeats 1000000 in
private theorem checked4400_4408 : ∀ i, 4400 ≤ i → i < 4408 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4400) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked4408_4416 : ∀ i, 4408 ≤ i → i < 4416 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4408) (count := 8) rfl

private theorem checked4400_4416 : ∀ i, 4400 ≤ i → i < 4416 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4400_4408 checked4408_4416

private theorem checked4384_4416 : ∀ i, 4384 ≤ i → i < 4416 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4384_4400 checked4400_4416

private theorem checked4352_4416 : ∀ i, 4352 ≤ i → i < 4416 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4352_4384 checked4384_4416

set_option maxHeartbeats 1000000 in
private theorem checked4416_4424 : ∀ i, 4416 ≤ i → i < 4424 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4416) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked4424_4432 : ∀ i, 4424 ≤ i → i < 4432 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4424) (count := 8) rfl

private theorem checked4416_4432 : ∀ i, 4416 ≤ i → i < 4432 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4416_4424 checked4424_4432

set_option maxHeartbeats 1000000 in
private theorem checked4432_4440 : ∀ i, 4432 ≤ i → i < 4440 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4432) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked4440_4448 : ∀ i, 4440 ≤ i → i < 4448 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4440) (count := 8) rfl

private theorem checked4432_4448 : ∀ i, 4432 ≤ i → i < 4448 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4432_4440 checked4440_4448

private theorem checked4416_4448 : ∀ i, 4416 ≤ i → i < 4448 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4416_4432 checked4432_4448

set_option maxHeartbeats 1000000 in
private theorem checked4448_4456 : ∀ i, 4448 ≤ i → i < 4456 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4448) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked4456_4464 : ∀ i, 4456 ≤ i → i < 4464 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4456) (count := 8) rfl

private theorem checked4448_4464 : ∀ i, 4448 ≤ i → i < 4464 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4448_4456 checked4456_4464

set_option maxHeartbeats 1000000 in
private theorem checked4464_4472 : ∀ i, 4464 ≤ i → i < 4472 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4464) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked4472_4480 : ∀ i, 4472 ≤ i → i < 4480 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4472) (count := 8) rfl

private theorem checked4464_4480 : ∀ i, 4464 ≤ i → i < 4480 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4464_4472 checked4472_4480

private theorem checked4448_4480 : ∀ i, 4448 ≤ i → i < 4480 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4448_4464 checked4464_4480

private theorem checked4416_4480 : ∀ i, 4416 ≤ i → i < 4480 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4416_4448 checked4448_4480

private theorem checked4352_4480 : ∀ i, 4352 ≤ i → i < 4480 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4352_4416 checked4416_4480

set_option maxHeartbeats 1000000 in
private theorem checked4480_4488 : ∀ i, 4480 ≤ i → i < 4488 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4480) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked4488_4496 : ∀ i, 4488 ≤ i → i < 4496 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4488) (count := 8) rfl

private theorem checked4480_4496 : ∀ i, 4480 ≤ i → i < 4496 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4480_4488 checked4488_4496

set_option maxHeartbeats 1000000 in
private theorem checked4496_4504 : ∀ i, 4496 ≤ i → i < 4504 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4496) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked4504_4512 : ∀ i, 4504 ≤ i → i < 4512 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4504) (count := 8) rfl

private theorem checked4496_4512 : ∀ i, 4496 ≤ i → i < 4512 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4496_4504 checked4504_4512

private theorem checked4480_4512 : ∀ i, 4480 ≤ i → i < 4512 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4480_4496 checked4496_4512

set_option maxHeartbeats 1000000 in
private theorem checked4512_4520 : ∀ i, 4512 ≤ i → i < 4520 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4512) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked4520_4528 : ∀ i, 4520 ≤ i → i < 4528 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4520) (count := 8) rfl

private theorem checked4512_4528 : ∀ i, 4512 ≤ i → i < 4528 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4512_4520 checked4520_4528

set_option maxHeartbeats 1000000 in
private theorem checked4528_4536 : ∀ i, 4528 ≤ i → i < 4536 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4528) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked4536_4544 : ∀ i, 4536 ≤ i → i < 4544 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4536) (count := 8) rfl

private theorem checked4528_4544 : ∀ i, 4528 ≤ i → i < 4544 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4528_4536 checked4536_4544

private theorem checked4512_4544 : ∀ i, 4512 ≤ i → i < 4544 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4512_4528 checked4528_4544

private theorem checked4480_4544 : ∀ i, 4480 ≤ i → i < 4544 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4480_4512 checked4512_4544

set_option maxHeartbeats 1000000 in
private theorem checked4544_4552 : ∀ i, 4544 ≤ i → i < 4552 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4544) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked4552_4560 : ∀ i, 4552 ≤ i → i < 4560 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4552) (count := 8) rfl

private theorem checked4544_4560 : ∀ i, 4544 ≤ i → i < 4560 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4544_4552 checked4552_4560

set_option maxHeartbeats 1000000 in
private theorem checked4560_4568 : ∀ i, 4560 ≤ i → i < 4568 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4560) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked4568_4576 : ∀ i, 4568 ≤ i → i < 4576 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4568) (count := 8) rfl

private theorem checked4560_4576 : ∀ i, 4560 ≤ i → i < 4576 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4560_4568 checked4568_4576

private theorem checked4544_4576 : ∀ i, 4544 ≤ i → i < 4576 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4544_4560 checked4560_4576

set_option maxHeartbeats 1000000 in
private theorem checked4576_4584 : ∀ i, 4576 ≤ i → i < 4584 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4576) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked4584_4592 : ∀ i, 4584 ≤ i → i < 4592 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4584) (count := 8) rfl

private theorem checked4576_4592 : ∀ i, 4576 ≤ i → i < 4592 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4576_4584 checked4584_4592

set_option maxHeartbeats 1000000 in
private theorem checked4592_4600 : ∀ i, 4592 ≤ i → i < 4600 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4592) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked4600_4608 : ∀ i, 4600 ≤ i → i < 4608 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  checkBlock_sound (start := 4600) (count := 8) rfl

private theorem checked4592_4608 : ∀ i, 4592 ≤ i → i < 4608 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4592_4600 checked4600_4608

private theorem checked4576_4608 : ∀ i, 4576 ≤ i → i < 4608 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4576_4592 checked4592_4608

private theorem checked4544_4608 : ∀ i, 4544 ≤ i → i < 4608 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4544_4576 checked4576_4608

private theorem checked4480_4608 : ∀ i, 4480 ≤ i → i < 4608 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4480_4544 checked4544_4608

theorem checked4352_4608 : ∀ i, 4352 ≤ i → i < 4608 → (fun i => checkPatternAt Target53.edges 9 (Target53.table.read 9 i)) i = true :=
  replay_split checked4352_4480 checked4480_4608

set_option linter.style.longLine.maxLineLength 143

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target53.Patterns94352
