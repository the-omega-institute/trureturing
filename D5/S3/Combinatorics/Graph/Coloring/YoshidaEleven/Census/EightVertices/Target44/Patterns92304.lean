/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target44/Patterns92304
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target44/Upper.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target44/Upper.patterns_checked
   digest: Check a contiguous block of the certificate for G???No. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target44.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target44.Patterns92304

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 1000000 in
private theorem checked2304_2312 : ∀ i, 2304 ≤ i → i < 2312 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2304) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked2312_2320 : ∀ i, 2312 ≤ i → i < 2320 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2312) (count := 8) rfl

private theorem checked2304_2320 : ∀ i, 2304 ≤ i → i < 2320 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2304_2312 checked2312_2320

set_option maxHeartbeats 1000000 in
private theorem checked2320_2328 : ∀ i, 2320 ≤ i → i < 2328 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2320) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked2328_2336 : ∀ i, 2328 ≤ i → i < 2336 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2328) (count := 8) rfl

private theorem checked2320_2336 : ∀ i, 2320 ≤ i → i < 2336 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2320_2328 checked2328_2336

private theorem checked2304_2336 : ∀ i, 2304 ≤ i → i < 2336 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2304_2320 checked2320_2336

set_option maxHeartbeats 1000000 in
private theorem checked2336_2344 : ∀ i, 2336 ≤ i → i < 2344 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2336) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked2344_2352 : ∀ i, 2344 ≤ i → i < 2352 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2344) (count := 8) rfl

private theorem checked2336_2352 : ∀ i, 2336 ≤ i → i < 2352 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2336_2344 checked2344_2352

set_option maxHeartbeats 1000000 in
private theorem checked2352_2360 : ∀ i, 2352 ≤ i → i < 2360 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2352) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked2360_2368 : ∀ i, 2360 ≤ i → i < 2368 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2360) (count := 8) rfl

private theorem checked2352_2368 : ∀ i, 2352 ≤ i → i < 2368 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2352_2360 checked2360_2368

private theorem checked2336_2368 : ∀ i, 2336 ≤ i → i < 2368 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2336_2352 checked2352_2368

private theorem checked2304_2368 : ∀ i, 2304 ≤ i → i < 2368 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2304_2336 checked2336_2368

set_option maxHeartbeats 1000000 in
private theorem checked2368_2376 : ∀ i, 2368 ≤ i → i < 2376 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2368) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked2376_2384 : ∀ i, 2376 ≤ i → i < 2384 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2376) (count := 8) rfl

private theorem checked2368_2384 : ∀ i, 2368 ≤ i → i < 2384 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2368_2376 checked2376_2384

set_option maxHeartbeats 1000000 in
private theorem checked2384_2392 : ∀ i, 2384 ≤ i → i < 2392 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2384) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked2392_2400 : ∀ i, 2392 ≤ i → i < 2400 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2392) (count := 8) rfl

private theorem checked2384_2400 : ∀ i, 2384 ≤ i → i < 2400 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2384_2392 checked2392_2400

private theorem checked2368_2400 : ∀ i, 2368 ≤ i → i < 2400 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2368_2384 checked2384_2400

set_option maxHeartbeats 1000000 in
private theorem checked2400_2408 : ∀ i, 2400 ≤ i → i < 2408 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2400) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked2408_2416 : ∀ i, 2408 ≤ i → i < 2416 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2408) (count := 8) rfl

private theorem checked2400_2416 : ∀ i, 2400 ≤ i → i < 2416 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2400_2408 checked2408_2416

set_option maxHeartbeats 1000000 in
private theorem checked2416_2424 : ∀ i, 2416 ≤ i → i < 2424 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2416) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked2424_2432 : ∀ i, 2424 ≤ i → i < 2432 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2424) (count := 8) rfl

private theorem checked2416_2432 : ∀ i, 2416 ≤ i → i < 2432 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2416_2424 checked2424_2432

private theorem checked2400_2432 : ∀ i, 2400 ≤ i → i < 2432 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2400_2416 checked2416_2432

private theorem checked2368_2432 : ∀ i, 2368 ≤ i → i < 2432 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2368_2400 checked2400_2432

private theorem checked2304_2432 : ∀ i, 2304 ≤ i → i < 2432 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2304_2368 checked2368_2432

set_option maxHeartbeats 1000000 in
private theorem checked2432_2440 : ∀ i, 2432 ≤ i → i < 2440 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2432) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked2440_2448 : ∀ i, 2440 ≤ i → i < 2448 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2440) (count := 8) rfl

private theorem checked2432_2448 : ∀ i, 2432 ≤ i → i < 2448 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2432_2440 checked2440_2448

set_option maxHeartbeats 1000000 in
private theorem checked2448_2456 : ∀ i, 2448 ≤ i → i < 2456 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2448) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked2456_2464 : ∀ i, 2456 ≤ i → i < 2464 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2456) (count := 8) rfl

private theorem checked2448_2464 : ∀ i, 2448 ≤ i → i < 2464 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2448_2456 checked2456_2464

private theorem checked2432_2464 : ∀ i, 2432 ≤ i → i < 2464 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2432_2448 checked2448_2464

set_option maxHeartbeats 1000000 in
private theorem checked2464_2472 : ∀ i, 2464 ≤ i → i < 2472 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2464) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked2472_2480 : ∀ i, 2472 ≤ i → i < 2480 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2472) (count := 8) rfl

private theorem checked2464_2480 : ∀ i, 2464 ≤ i → i < 2480 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2464_2472 checked2472_2480

set_option maxHeartbeats 1000000 in
private theorem checked2480_2488 : ∀ i, 2480 ≤ i → i < 2488 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2480) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked2488_2496 : ∀ i, 2488 ≤ i → i < 2496 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2488) (count := 8) rfl

private theorem checked2480_2496 : ∀ i, 2480 ≤ i → i < 2496 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2480_2488 checked2488_2496

private theorem checked2464_2496 : ∀ i, 2464 ≤ i → i < 2496 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2464_2480 checked2480_2496

private theorem checked2432_2496 : ∀ i, 2432 ≤ i → i < 2496 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2432_2464 checked2464_2496

set_option maxHeartbeats 1000000 in
private theorem checked2496_2504 : ∀ i, 2496 ≤ i → i < 2504 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2496) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked2504_2512 : ∀ i, 2504 ≤ i → i < 2512 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2504) (count := 8) rfl

private theorem checked2496_2512 : ∀ i, 2496 ≤ i → i < 2512 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2496_2504 checked2504_2512

set_option maxHeartbeats 1000000 in
private theorem checked2512_2520 : ∀ i, 2512 ≤ i → i < 2520 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2512) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked2520_2528 : ∀ i, 2520 ≤ i → i < 2528 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2520) (count := 8) rfl

private theorem checked2512_2528 : ∀ i, 2512 ≤ i → i < 2528 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2512_2520 checked2520_2528

private theorem checked2496_2528 : ∀ i, 2496 ≤ i → i < 2528 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2496_2512 checked2512_2528

set_option maxHeartbeats 1000000 in
private theorem checked2528_2536 : ∀ i, 2528 ≤ i → i < 2536 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2528) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked2536_2544 : ∀ i, 2536 ≤ i → i < 2544 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2536) (count := 8) rfl

private theorem checked2528_2544 : ∀ i, 2528 ≤ i → i < 2544 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2528_2536 checked2536_2544

set_option maxHeartbeats 1000000 in
private theorem checked2544_2552 : ∀ i, 2544 ≤ i → i < 2552 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2544) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked2552_2560 : ∀ i, 2552 ≤ i → i < 2560 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2552) (count := 8) rfl

private theorem checked2544_2560 : ∀ i, 2544 ≤ i → i < 2560 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2544_2552 checked2552_2560

private theorem checked2528_2560 : ∀ i, 2528 ≤ i → i < 2560 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2528_2544 checked2544_2560

private theorem checked2496_2560 : ∀ i, 2496 ≤ i → i < 2560 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2496_2528 checked2528_2560

private theorem checked2432_2560 : ∀ i, 2432 ≤ i → i < 2560 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2432_2496 checked2496_2560

theorem checked2304_2560 : ∀ i, 2304 ≤ i → i < 2560 → (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  replay_split checked2304_2432 checked2432_2560

set_option linter.style.longLine.maxLineLength 143

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target44.Patterns92304
