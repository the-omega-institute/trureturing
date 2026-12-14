/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target51/Patterns92304
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target51/Upper.patterns_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target51/Upper.patterns_checked
   digest: Check a contiguous block of the certificate for H???Gr_. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target51.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target51.Patterns92304

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 1000000 in
private theorem checked2304_2312 : ∀ i, 2304 ≤ i → i < 2312 → (fun i => checkPatternAt Target51.edges 9 (Target51.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2304) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked2312_2320 : ∀ i, 2312 ≤ i → i < 2320 → (fun i => checkPatternAt Target51.edges 9 (Target51.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2312) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked2320_2328 : ∀ i, 2320 ≤ i → i < 2328 → (fun i => checkPatternAt Target51.edges 9 (Target51.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2320) (count := 8) rfl

private theorem checked2312_2328 : ∀ i, 2312 ≤ i → i < 2328 → (fun i => checkPatternAt Target51.edges 9 (Target51.table.read 9 i)) i = true :=
  replay_split checked2312_2320 checked2320_2328

private theorem checked2304_2328 : ∀ i, 2304 ≤ i → i < 2328 → (fun i => checkPatternAt Target51.edges 9 (Target51.table.read 9 i)) i = true :=
  replay_split checked2304_2312 checked2312_2328

set_option maxHeartbeats 1000000 in
private theorem checked2328_2336 : ∀ i, 2328 ≤ i → i < 2336 → (fun i => checkPatternAt Target51.edges 9 (Target51.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2328) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked2336_2344 : ∀ i, 2336 ≤ i → i < 2344 → (fun i => checkPatternAt Target51.edges 9 (Target51.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2336) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked2344_2352 : ∀ i, 2344 ≤ i → i < 2352 → (fun i => checkPatternAt Target51.edges 9 (Target51.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2344) (count := 8) rfl

private theorem checked2336_2352 : ∀ i, 2336 ≤ i → i < 2352 → (fun i => checkPatternAt Target51.edges 9 (Target51.table.read 9 i)) i = true :=
  replay_split checked2336_2344 checked2344_2352

private theorem checked2328_2352 : ∀ i, 2328 ≤ i → i < 2352 → (fun i => checkPatternAt Target51.edges 9 (Target51.table.read 9 i)) i = true :=
  replay_split checked2328_2336 checked2336_2352

private theorem checked2304_2352 : ∀ i, 2304 ≤ i → i < 2352 → (fun i => checkPatternAt Target51.edges 9 (Target51.table.read 9 i)) i = true :=
  replay_split checked2304_2328 checked2328_2352

set_option maxHeartbeats 1000000 in
private theorem checked2352_2360 : ∀ i, 2352 ≤ i → i < 2360 → (fun i => checkPatternAt Target51.edges 9 (Target51.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2352) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked2360_2368 : ∀ i, 2360 ≤ i → i < 2368 → (fun i => checkPatternAt Target51.edges 9 (Target51.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2360) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked2368_2376 : ∀ i, 2368 ≤ i → i < 2376 → (fun i => checkPatternAt Target51.edges 9 (Target51.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2368) (count := 8) rfl

private theorem checked2360_2376 : ∀ i, 2360 ≤ i → i < 2376 → (fun i => checkPatternAt Target51.edges 9 (Target51.table.read 9 i)) i = true :=
  replay_split checked2360_2368 checked2368_2376

private theorem checked2352_2376 : ∀ i, 2352 ≤ i → i < 2376 → (fun i => checkPatternAt Target51.edges 9 (Target51.table.read 9 i)) i = true :=
  replay_split checked2352_2360 checked2360_2376

set_option maxHeartbeats 1000000 in
private theorem checked2376_2384 : ∀ i, 2376 ≤ i → i < 2384 → (fun i => checkPatternAt Target51.edges 9 (Target51.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2376) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked2384_2392 : ∀ i, 2384 ≤ i → i < 2392 → (fun i => checkPatternAt Target51.edges 9 (Target51.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2384) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked2392_2400 : ∀ i, 2392 ≤ i → i < 2400 → (fun i => checkPatternAt Target51.edges 9 (Target51.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2392) (count := 8) rfl

private theorem checked2384_2400 : ∀ i, 2384 ≤ i → i < 2400 → (fun i => checkPatternAt Target51.edges 9 (Target51.table.read 9 i)) i = true :=
  replay_split checked2384_2392 checked2392_2400

private theorem checked2376_2400 : ∀ i, 2376 ≤ i → i < 2400 → (fun i => checkPatternAt Target51.edges 9 (Target51.table.read 9 i)) i = true :=
  replay_split checked2376_2384 checked2384_2400

private theorem checked2352_2400 : ∀ i, 2352 ≤ i → i < 2400 → (fun i => checkPatternAt Target51.edges 9 (Target51.table.read 9 i)) i = true :=
  replay_split checked2352_2376 checked2376_2400

private theorem checked2304_2400 : ∀ i, 2304 ≤ i → i < 2400 → (fun i => checkPatternAt Target51.edges 9 (Target51.table.read 9 i)) i = true :=
  replay_split checked2304_2352 checked2352_2400

set_option maxHeartbeats 1000000 in
private theorem checked2400_2408 : ∀ i, 2400 ≤ i → i < 2408 → (fun i => checkPatternAt Target51.edges 9 (Target51.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2400) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked2408_2416 : ∀ i, 2408 ≤ i → i < 2416 → (fun i => checkPatternAt Target51.edges 9 (Target51.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2408) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked2416_2424 : ∀ i, 2416 ≤ i → i < 2424 → (fun i => checkPatternAt Target51.edges 9 (Target51.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2416) (count := 8) rfl

private theorem checked2408_2424 : ∀ i, 2408 ≤ i → i < 2424 → (fun i => checkPatternAt Target51.edges 9 (Target51.table.read 9 i)) i = true :=
  replay_split checked2408_2416 checked2416_2424

private theorem checked2400_2424 : ∀ i, 2400 ≤ i → i < 2424 → (fun i => checkPatternAt Target51.edges 9 (Target51.table.read 9 i)) i = true :=
  replay_split checked2400_2408 checked2408_2424

set_option maxHeartbeats 1000000 in
private theorem checked2424_2432 : ∀ i, 2424 ≤ i → i < 2432 → (fun i => checkPatternAt Target51.edges 9 (Target51.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2424) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked2432_2440 : ∀ i, 2432 ≤ i → i < 2440 → (fun i => checkPatternAt Target51.edges 9 (Target51.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2432) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked2440_2448 : ∀ i, 2440 ≤ i → i < 2448 → (fun i => checkPatternAt Target51.edges 9 (Target51.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2440) (count := 8) rfl

private theorem checked2432_2448 : ∀ i, 2432 ≤ i → i < 2448 → (fun i => checkPatternAt Target51.edges 9 (Target51.table.read 9 i)) i = true :=
  replay_split checked2432_2440 checked2440_2448

private theorem checked2424_2448 : ∀ i, 2424 ≤ i → i < 2448 → (fun i => checkPatternAt Target51.edges 9 (Target51.table.read 9 i)) i = true :=
  replay_split checked2424_2432 checked2432_2448

private theorem checked2400_2448 : ∀ i, 2400 ≤ i → i < 2448 → (fun i => checkPatternAt Target51.edges 9 (Target51.table.read 9 i)) i = true :=
  replay_split checked2400_2424 checked2424_2448

set_option maxHeartbeats 1000000 in
private theorem checked2448_2456 : ∀ i, 2448 ≤ i → i < 2456 → (fun i => checkPatternAt Target51.edges 9 (Target51.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2448) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked2456_2464 : ∀ i, 2456 ≤ i → i < 2464 → (fun i => checkPatternAt Target51.edges 9 (Target51.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2456) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked2464_2472 : ∀ i, 2464 ≤ i → i < 2472 → (fun i => checkPatternAt Target51.edges 9 (Target51.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2464) (count := 8) rfl

private theorem checked2456_2472 : ∀ i, 2456 ≤ i → i < 2472 → (fun i => checkPatternAt Target51.edges 9 (Target51.table.read 9 i)) i = true :=
  replay_split checked2456_2464 checked2464_2472

private theorem checked2448_2472 : ∀ i, 2448 ≤ i → i < 2472 → (fun i => checkPatternAt Target51.edges 9 (Target51.table.read 9 i)) i = true :=
  replay_split checked2448_2456 checked2456_2472

set_option maxHeartbeats 1000000 in
private theorem checked2472_2480 : ∀ i, 2472 ≤ i → i < 2480 → (fun i => checkPatternAt Target51.edges 9 (Target51.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2472) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked2480_2488 : ∀ i, 2480 ≤ i → i < 2488 → (fun i => checkPatternAt Target51.edges 9 (Target51.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2480) (count := 8) rfl

private theorem checked2472_2488 : ∀ i, 2472 ≤ i → i < 2488 → (fun i => checkPatternAt Target51.edges 9 (Target51.table.read 9 i)) i = true :=
  replay_split checked2472_2480 checked2480_2488

set_option maxHeartbeats 1000000 in
private theorem checked2488_2496 : ∀ i, 2488 ≤ i → i < 2496 → (fun i => checkPatternAt Target51.edges 9 (Target51.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2488) (count := 8) rfl

set_option maxHeartbeats 1000000 in
private theorem checked2496_2503 : ∀ i, 2496 ≤ i → i < 2503 → (fun i => checkPatternAt Target51.edges 9 (Target51.table.read 9 i)) i = true :=
  checkBlock_sound (start := 2496) (count := 7) rfl

private theorem checked2488_2503 : ∀ i, 2488 ≤ i → i < 2503 → (fun i => checkPatternAt Target51.edges 9 (Target51.table.read 9 i)) i = true :=
  replay_split checked2488_2496 checked2496_2503

private theorem checked2472_2503 : ∀ i, 2472 ≤ i → i < 2503 → (fun i => checkPatternAt Target51.edges 9 (Target51.table.read 9 i)) i = true :=
  replay_split checked2472_2488 checked2488_2503

private theorem checked2448_2503 : ∀ i, 2448 ≤ i → i < 2503 → (fun i => checkPatternAt Target51.edges 9 (Target51.table.read 9 i)) i = true :=
  replay_split checked2448_2472 checked2472_2503

private theorem checked2400_2503 : ∀ i, 2400 ≤ i → i < 2503 → (fun i => checkPatternAt Target51.edges 9 (Target51.table.read 9 i)) i = true :=
  replay_split checked2400_2448 checked2448_2503

theorem checked2304_2503 : ∀ i, 2304 ≤ i → i < 2503 → (fun i => checkPatternAt Target51.edges 9 (Target51.table.read 9 i)) i = true :=
  replay_split checked2304_2400 checked2400_2503

set_option linter.style.longLine.maxLineLength 143

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target51.Patterns92304
