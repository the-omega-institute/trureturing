/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block0/Roots1408
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block0/Roots1408.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots1408

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 2605), (1, leaf 2606)],
  branch [(0, leaf 2492), (1, leaf 2607)],
  branch [(0, leaf 2605), (1, leaf 2606)],
  branch [(0, leaf 2502), (1, leaf 2608)],
  branch [(0, leaf 2490), (1, leaf 2604)],
  branch [(0, leaf 2492), (1, leaf 2607)],
  branch [(0, leaf 2609), (1, leaf 2606)],
  branch [(0, leaf 2490), (1, leaf 2604)],
  branch [(0, leaf 2492), (1, leaf 2607)],
  branch [(0, leaf 2609), (1, leaf 2606)],
  branch [(0, leaf 2494), (1, leaf 2495)],
  branch [(0, leaf 2492), (1, leaf 2607)],
  branch [(0, leaf 2609), (1, leaf 2606)],
  branch [(0, leaf 2605), (1, leaf 2606)],
  branch [(0, leaf 2490), (1, leaf 2604)],
  branch [(0, leaf 2609), (1, leaf 2606)],
  branch [(0, leaf 2494), (1, leaf 2495)],
  branch [(0, leaf 2492), (1, leaf 2607)],
  branch [(0, leaf 2609), (1, leaf 2606)],
  branch [(0, leaf 2605), (1, leaf 2606)],
  branch [(0, leaf 2494), (1, leaf 2496), (3, leaf 2610)],
  branch [(0, leaf 2609), (1, leaf 2606)],
  branch [(0, leaf 2492), (1, leaf 2499)],
  branch [(0, leaf 2609), (1, leaf 2489)],
  branch [(0, leaf 2605), (1, leaf 2606)],
  branch [(0, leaf 2505), (1, leaf 2611)],
  branch [(0, leaf 2502), (1, leaf 2608)],
  branch [(0, leaf 2490), (1, leaf 2604)],
  branch [(0, leaf 2492), (1, leaf 2607)],
  branch [(0, leaf 2609), (1, leaf 2606)],
  branch [(0, leaf 2502), (1, leaf 2608)],
  branch [(0, leaf 2490), (1, leaf 2604)],
  branch [(0, leaf 2492), (1, leaf 2607)],
  branch [(0, leaf 2609), (1, leaf 2606)],
  branch [(0, leaf 2490), (1, leaf 2604)],
  branch [(0, leaf 2492), (1, leaf 2607)],
  branch [(0, leaf 2609), (1, leaf 2606)],
  branch [(0, leaf 2494), (1, leaf 2495)],
  branch [(0, leaf 2492), (1, leaf 2607)],
  branch [(0, leaf 2609), (1, leaf 2606)],
  branch [(0, leaf 2605), (1, leaf 2606)],
  branch [(0, leaf 2612), (1, leaf 2613)],
  branch [(0, leaf 2505), (1, leaf 2611)],
  branch [(0, leaf 2502), (1, leaf 2608)],
  branch [(0, leaf 2490), (1, leaf 2604)],
  branch [(0, leaf 2492), (1, leaf 2607)],
  branch [(0, leaf 2609), (1, leaf 2606)],
  branch [(0, leaf 2509), (128, leaf 2510), (129, leaf 2614), (131, leaf 2615), (135, leaf 2616)],
  branch [(0, leaf 2617), (1, leaf 2618), (3, leaf 2619), (7, leaf 2620), (15, leaf 2621)],
  branch [(0, leaf 2622), (1, leaf 2623)],
  branch [(0, leaf 2622), (1, leaf 2623)],
  branch [(0, leaf 2624), (1, leaf 2625), (3, leaf 2626), (7, leaf 2627), (15, leaf 2628)],
  branch [(0, leaf 2629), (1, leaf 2630), (3, leaf 2631), (7, leaf 2632), (15, leaf 2633)],
  branch [(0, leaf 2624), (1, leaf 2625), (3, leaf 2626), (7, leaf 2627), (15, leaf 2628)],
  branch [(0, leaf 2634), (1, leaf 2635)],
  branch [(0, leaf 2636), (1, leaf 2637)],
  branch [(0, leaf 2638), (1, leaf 2639), (3, leaf 2640), (7, leaf 2641), (15, leaf 2642)],
  branch [(0, leaf 2643), (1, leaf 2644)],
  branch [(0, leaf 2622), (1, leaf 2623)],
  branch [(0, leaf 2636), (1, leaf 2637)],
  branch [(0, leaf 2645), (1, leaf 2646), (3, leaf 2647), (7, leaf 2648), (15, leaf 2642)],
  branch [(0, leaf 2643), (1, leaf 2644)],
  branch [(0, leaf 2649), (1, leaf 2650), (3, leaf 2651), (7, leaf 2652), (15, leaf 2642)],
  branch [(0, leaf 2624), (1, leaf 2625), (3, leaf 2626), (7, leaf 2627), (15, leaf 2628)],
  branch [(0, leaf 2653), (1, leaf 2654)],
  branch [(0, leaf 2634), (1, leaf 2635)],
  branch [(0, leaf 2636), (1, leaf 2637)],
  branch [(0, leaf 2655), (1, leaf 2656), (2, leaf 2657), (3, leaf 2658), (7, leaf 2659), (15, leaf 2642)],
  branch [(0, leaf 2660), (128, branch [(0, leaf 1216), (1, leaf 1217)]), (129, leaf 2661), (130, leaf 2662), (131, leaf 2663), (132, leaf 2664), (135, leaf 2665), (136, leaf 2666), (144, leaf 2667), (160, leaf 2668), (192, leaf 2669)],
  branch [(0, leaf 2435), (1, leaf 2436), (3, leaf 2437), (7, leaf 2438), (15, leaf 2439)],
  branch [(0, leaf 2444), (1, leaf 2445), (3, leaf 2446), (7, leaf 2447), (15, leaf 2448)],
  branch [(0, leaf 2449), (1, leaf 2450), (3, leaf 2451), (7, leaf 2452), (15, leaf 2453)],
  branch [(0, leaf 2461), (1, leaf 2462)],
  branch [(0, leaf 2463), (1, leaf 2464), (3, leaf 2465), (7, leaf 2466), (15, leaf 2439)],
  branch [(0, leaf 2440), (1, leaf 2441)],
  branch [(0, leaf 2442), (1, leaf 2443)],
  branch [(0, leaf 2467), (1, leaf 2459)],
  branch [(0, leaf 2435), (1, leaf 2436), (3, leaf 2437), (7, leaf 2438), (15, leaf 2439)],
  branch [(0, leaf 2440), (1, leaf 2441)],
  branch [(0, leaf 2442), (1, leaf 2443)],
  branch [(0, leaf 2444), (1, leaf 2445), (3, leaf 2446), (7, leaf 2447), (15, leaf 2448)],
  branch [(0, leaf 2444), (1, leaf 2445), (3, leaf 2446), (7, leaf 2447), (15, leaf 2448)],
  branch [(0, leaf 2454), (1, leaf 2455), (3, leaf 2456), (7, leaf 2457), (15, leaf 2458)],
  branch [(0, leaf 2670), (1, leaf 2459)],
  branch [(0, leaf 2468), (1, leaf 2469)],
  branch [(0, leaf 2461), (1, leaf 2462)],
  branch [(0, leaf 2470), (1, leaf 2471), (3, leaf 2472), (7, leaf 2473), (15, leaf 2439)],
  branch [(0, leaf 2440), (1, leaf 2441)],
  branch [(0, leaf 2461), (1, leaf 2462)],
  branch [(0, leaf 2463), (1, leaf 2464), (3, leaf 2465), (7, leaf 2466), (15, leaf 2439)],
  branch [(0, leaf 2440), (1, leaf 2441)],
  branch [(0, leaf 2442), (1, leaf 2443)],
  branch [(0, leaf 2467), (1, leaf 2459)],
  branch [(0, leaf 2435), (1, leaf 2436), (3, leaf 2437), (7, leaf 2438), (15, leaf 2439)],
  branch [(0, leaf 2440), (1, leaf 2441)],
  branch [(0, leaf 2442), (1, leaf 2443)],
  branch [(0, leaf 2444), (1, leaf 2445), (3, leaf 2446), (7, leaf 2447), (15, leaf 2448)],
  branch [(0, leaf 2474), (1, leaf 2475)],
  branch [(0, leaf 2468), (1, leaf 2469)],
  branch [(0, leaf 2461), (1, leaf 2462)],
  branch [(0, leaf 2476), (1, leaf 2671), (2, leaf 2478), (3, leaf 2672), (7, leaf 2673), (15, leaf 2439)],
  branch [(0, leaf 2440), (1, leaf 2441)],
  branch [(0, leaf 2674), (128, leaf 2482), (129, leaf 2483), (131, leaf 2484), (135, leaf 2675)],
  branch [(0, leaf 2622), (1, leaf 2676), (3, leaf 2677)],
  branch [(0, leaf 2678), (1, leaf 2630), (3, leaf 2631), (7, leaf 2679), (15, leaf 2633)],
  branch [(0, leaf 2624), (1, leaf 2680), (3, leaf 2681), (7, leaf 2682), (15, leaf 2683)],
  branch [(0, leaf 2684), (1, leaf 2685), (3, leaf 2686), (7, leaf 2687), (15, leaf 2688)],
  branch [(0, leaf 2689), (1, leaf 2690), (3, leaf 2691), (7, leaf 2692), (15, leaf 2693)],
  branch [(0, leaf 2617), (1, leaf 2618), (3, leaf 2619), (7, leaf 2620), (15, leaf 2694)],
  branch [(0, leaf 2634), (1, leaf 2695), (3, leaf 2696)],
  branch [(0, leaf 2636), (1, leaf 2697), (3, leaf 2698)],
  branch [(0, leaf 2699), (1, leaf 2639), (3, leaf 2640), (7, leaf 2641), (15, leaf 2642)],
  branch [(0, leaf 2643), (1, leaf 2700), (3, leaf 2701)],
  branch [(0, leaf 2622), (1, leaf 2676), (3, leaf 2677)],
  branch [(0, leaf 2649), (1, leaf 2650), (3, leaf 2702), (7, leaf 2703), (15, leaf 2642)],
  branch [(0, leaf 2643), (1, leaf 2700), (3, leaf 2701)],
  branch [(0, leaf 2622), (1, leaf 2676), (3, leaf 2677)],
  branch [(0, leaf 2624), (1, leaf 2680), (3, leaf 2681), (7, leaf 2682), (15, leaf 2683)],
  branch [(0, leaf 2684), (1, leaf 2685), (3, leaf 2686), (7, leaf 2687), (15, leaf 2688)],
  branch [(0, leaf 2678), (1, leaf 2630), (3, leaf 2631), (7, leaf 2679), (15, leaf 2633)],
  branch [(0, leaf 2704), (1, leaf 2705), (3, leaf 2677)],
  branch [(0, leaf 2653), (1, leaf 2706), (3, leaf 2707)],
  branch [(0, leaf 2636), (1, leaf 2697), (3, leaf 2698)],
  branch [(0, leaf 2708), (1, leaf 2656), (2, leaf 2657), (3, leaf 2658), (7, leaf 2659), (15, leaf 2642)],
  branch [(0, leaf 2643), (1, leaf 2700), (3, leaf 2701)],
  branch [(0, leaf 2622), (1, leaf 2676), (3, leaf 2677)],
  branch [(0, leaf 2660), (128, branch [(0, leaf 1216), (1, leaf 1218), (3, leaf 1219)]), (129, branch [(0, leaf 1220), (1, leaf 1221), (3, leaf 1222)]), (130, leaf 2709), (131, leaf 2710), (132, leaf 2664), (133, leaf 2711), (135, leaf
    2712), (136, leaf 2666), (137, leaf 2713), (144, leaf 2667), (145, leaf 2714), (160, leaf 2668), (161, leaf 2715), (192, leaf 2669), (193, leaf 2716)],
  branch [(0, leaf 2717), (1, leaf 2718)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 4 8 (catalog8 i) (roots.getD (i - 1408) (leaf 0))

private theorem checked1408_1412 (i : Nat) (hl : 1408 ≤ i) (hh : i < 1412) :
    checkRoot i = true :=
  checkBlock_sound (start := 1408) (count := 4) rfl i hl hh
private theorem checked1412_1416 (i : Nat) (hl : 1412 ≤ i) (hh : i < 1416) :
    checkRoot i = true :=
  checkBlock_sound (start := 1412) (count := 4) rfl i hl hh
private theorem checked1408_1416 (i : Nat) (hl : 1408 ≤ i) (hh : i < 1416) :
    checkRoot i = true :=
  replay_split checked1408_1412 checked1412_1416 i hl hh
private theorem checked1416_1420 (i : Nat) (hl : 1416 ≤ i) (hh : i < 1420) :
    checkRoot i = true :=
  checkBlock_sound (start := 1416) (count := 4) rfl i hl hh
private theorem checked1420_1424 (i : Nat) (hl : 1420 ≤ i) (hh : i < 1424) :
    checkRoot i = true :=
  checkBlock_sound (start := 1420) (count := 4) rfl i hl hh
private theorem checked1416_1424 (i : Nat) (hl : 1416 ≤ i) (hh : i < 1424) :
    checkRoot i = true :=
  replay_split checked1416_1420 checked1420_1424 i hl hh
private theorem checked1408_1424 (i : Nat) (hl : 1408 ≤ i) (hh : i < 1424) :
    checkRoot i = true :=
  replay_split checked1408_1416 checked1416_1424 i hl hh
private theorem checked1424_1428 (i : Nat) (hl : 1424 ≤ i) (hh : i < 1428) :
    checkRoot i = true :=
  checkBlock_sound (start := 1424) (count := 4) rfl i hl hh
private theorem checked1428_1432 (i : Nat) (hl : 1428 ≤ i) (hh : i < 1432) :
    checkRoot i = true :=
  checkBlock_sound (start := 1428) (count := 4) rfl i hl hh
private theorem checked1424_1432 (i : Nat) (hl : 1424 ≤ i) (hh : i < 1432) :
    checkRoot i = true :=
  replay_split checked1424_1428 checked1428_1432 i hl hh
private theorem checked1432_1436 (i : Nat) (hl : 1432 ≤ i) (hh : i < 1436) :
    checkRoot i = true :=
  checkBlock_sound (start := 1432) (count := 4) rfl i hl hh
private theorem checked1436_1440 (i : Nat) (hl : 1436 ≤ i) (hh : i < 1440) :
    checkRoot i = true :=
  checkBlock_sound (start := 1436) (count := 4) rfl i hl hh
private theorem checked1432_1440 (i : Nat) (hl : 1432 ≤ i) (hh : i < 1440) :
    checkRoot i = true :=
  replay_split checked1432_1436 checked1436_1440 i hl hh
private theorem checked1424_1440 (i : Nat) (hl : 1424 ≤ i) (hh : i < 1440) :
    checkRoot i = true :=
  replay_split checked1424_1432 checked1432_1440 i hl hh
private theorem checked1408_1440 (i : Nat) (hl : 1408 ≤ i) (hh : i < 1440) :
    checkRoot i = true :=
  replay_split checked1408_1424 checked1424_1440 i hl hh
private theorem checked1440_1444 (i : Nat) (hl : 1440 ≤ i) (hh : i < 1444) :
    checkRoot i = true :=
  checkBlock_sound (start := 1440) (count := 4) rfl i hl hh
private theorem checked1444_1448 (i : Nat) (hl : 1444 ≤ i) (hh : i < 1448) :
    checkRoot i = true :=
  checkBlock_sound (start := 1444) (count := 4) rfl i hl hh
private theorem checked1440_1448 (i : Nat) (hl : 1440 ≤ i) (hh : i < 1448) :
    checkRoot i = true :=
  replay_split checked1440_1444 checked1444_1448 i hl hh
private theorem checked1448_1452 (i : Nat) (hl : 1448 ≤ i) (hh : i < 1452) :
    checkRoot i = true :=
  checkBlock_sound (start := 1448) (count := 4) rfl i hl hh
private theorem checked1452_1456 (i : Nat) (hl : 1452 ≤ i) (hh : i < 1456) :
    checkRoot i = true :=
  checkBlock_sound (start := 1452) (count := 4) rfl i hl hh
private theorem checked1448_1456 (i : Nat) (hl : 1448 ≤ i) (hh : i < 1456) :
    checkRoot i = true :=
  replay_split checked1448_1452 checked1452_1456 i hl hh
private theorem checked1440_1456 (i : Nat) (hl : 1440 ≤ i) (hh : i < 1456) :
    checkRoot i = true :=
  replay_split checked1440_1448 checked1448_1456 i hl hh
private theorem checked1456_1460 (i : Nat) (hl : 1456 ≤ i) (hh : i < 1460) :
    checkRoot i = true :=
  checkBlock_sound (start := 1456) (count := 4) rfl i hl hh
private theorem checked1460_1464 (i : Nat) (hl : 1460 ≤ i) (hh : i < 1464) :
    checkRoot i = true :=
  checkBlock_sound (start := 1460) (count := 4) rfl i hl hh
private theorem checked1456_1464 (i : Nat) (hl : 1456 ≤ i) (hh : i < 1464) :
    checkRoot i = true :=
  replay_split checked1456_1460 checked1460_1464 i hl hh
private theorem checked1464_1468 (i : Nat) (hl : 1464 ≤ i) (hh : i < 1468) :
    checkRoot i = true :=
  checkBlock_sound (start := 1464) (count := 4) rfl i hl hh
private theorem checked1468_1472 (i : Nat) (hl : 1468 ≤ i) (hh : i < 1472) :
    checkRoot i = true :=
  checkBlock_sound (start := 1468) (count := 4) rfl i hl hh
private theorem checked1464_1472 (i : Nat) (hl : 1464 ≤ i) (hh : i < 1472) :
    checkRoot i = true :=
  replay_split checked1464_1468 checked1468_1472 i hl hh
private theorem checked1456_1472 (i : Nat) (hl : 1456 ≤ i) (hh : i < 1472) :
    checkRoot i = true :=
  replay_split checked1456_1464 checked1464_1472 i hl hh
private theorem checked1440_1472 (i : Nat) (hl : 1440 ≤ i) (hh : i < 1472) :
    checkRoot i = true :=
  replay_split checked1440_1456 checked1456_1472 i hl hh
private theorem checked1408_1472 (i : Nat) (hl : 1408 ≤ i) (hh : i < 1472) :
    checkRoot i = true :=
  replay_split checked1408_1440 checked1440_1472 i hl hh
private theorem checked1472_1476 (i : Nat) (hl : 1472 ≤ i) (hh : i < 1476) :
    checkRoot i = true :=
  checkBlock_sound (start := 1472) (count := 4) rfl i hl hh
private theorem checked1476_1480 (i : Nat) (hl : 1476 ≤ i) (hh : i < 1480) :
    checkRoot i = true :=
  checkBlock_sound (start := 1476) (count := 4) rfl i hl hh
private theorem checked1472_1480 (i : Nat) (hl : 1472 ≤ i) (hh : i < 1480) :
    checkRoot i = true :=
  replay_split checked1472_1476 checked1476_1480 i hl hh
private theorem checked1480_1484 (i : Nat) (hl : 1480 ≤ i) (hh : i < 1484) :
    checkRoot i = true :=
  checkBlock_sound (start := 1480) (count := 4) rfl i hl hh
private theorem checked1484_1488 (i : Nat) (hl : 1484 ≤ i) (hh : i < 1488) :
    checkRoot i = true :=
  checkBlock_sound (start := 1484) (count := 4) rfl i hl hh
private theorem checked1480_1488 (i : Nat) (hl : 1480 ≤ i) (hh : i < 1488) :
    checkRoot i = true :=
  replay_split checked1480_1484 checked1484_1488 i hl hh
private theorem checked1472_1488 (i : Nat) (hl : 1472 ≤ i) (hh : i < 1488) :
    checkRoot i = true :=
  replay_split checked1472_1480 checked1480_1488 i hl hh
private theorem checked1488_1492 (i : Nat) (hl : 1488 ≤ i) (hh : i < 1492) :
    checkRoot i = true :=
  checkBlock_sound (start := 1488) (count := 4) rfl i hl hh
private theorem checked1492_1496 (i : Nat) (hl : 1492 ≤ i) (hh : i < 1496) :
    checkRoot i = true :=
  checkBlock_sound (start := 1492) (count := 4) rfl i hl hh
private theorem checked1488_1496 (i : Nat) (hl : 1488 ≤ i) (hh : i < 1496) :
    checkRoot i = true :=
  replay_split checked1488_1492 checked1492_1496 i hl hh
private theorem checked1496_1500 (i : Nat) (hl : 1496 ≤ i) (hh : i < 1500) :
    checkRoot i = true :=
  checkBlock_sound (start := 1496) (count := 4) rfl i hl hh
private theorem checked1500_1504 (i : Nat) (hl : 1500 ≤ i) (hh : i < 1504) :
    checkRoot i = true :=
  checkBlock_sound (start := 1500) (count := 4) rfl i hl hh
private theorem checked1496_1504 (i : Nat) (hl : 1496 ≤ i) (hh : i < 1504) :
    checkRoot i = true :=
  replay_split checked1496_1500 checked1500_1504 i hl hh
private theorem checked1488_1504 (i : Nat) (hl : 1488 ≤ i) (hh : i < 1504) :
    checkRoot i = true :=
  replay_split checked1488_1496 checked1496_1504 i hl hh
private theorem checked1472_1504 (i : Nat) (hl : 1472 ≤ i) (hh : i < 1504) :
    checkRoot i = true :=
  replay_split checked1472_1488 checked1488_1504 i hl hh
private theorem checked1504_1508 (i : Nat) (hl : 1504 ≤ i) (hh : i < 1508) :
    checkRoot i = true :=
  checkBlock_sound (start := 1504) (count := 4) rfl i hl hh
private theorem checked1508_1512 (i : Nat) (hl : 1508 ≤ i) (hh : i < 1512) :
    checkRoot i = true :=
  checkBlock_sound (start := 1508) (count := 4) rfl i hl hh
private theorem checked1504_1512 (i : Nat) (hl : 1504 ≤ i) (hh : i < 1512) :
    checkRoot i = true :=
  replay_split checked1504_1508 checked1508_1512 i hl hh
private theorem checked1512_1516 (i : Nat) (hl : 1512 ≤ i) (hh : i < 1516) :
    checkRoot i = true :=
  checkBlock_sound (start := 1512) (count := 4) rfl i hl hh
private theorem checked1516_1520 (i : Nat) (hl : 1516 ≤ i) (hh : i < 1520) :
    checkRoot i = true :=
  checkBlock_sound (start := 1516) (count := 4) rfl i hl hh
private theorem checked1512_1520 (i : Nat) (hl : 1512 ≤ i) (hh : i < 1520) :
    checkRoot i = true :=
  replay_split checked1512_1516 checked1516_1520 i hl hh
private theorem checked1504_1520 (i : Nat) (hl : 1504 ≤ i) (hh : i < 1520) :
    checkRoot i = true :=
  replay_split checked1504_1512 checked1512_1520 i hl hh
private theorem checked1520_1524 (i : Nat) (hl : 1520 ≤ i) (hh : i < 1524) :
    checkRoot i = true :=
  checkBlock_sound (start := 1520) (count := 4) rfl i hl hh
private theorem checked1524_1528 (i : Nat) (hl : 1524 ≤ i) (hh : i < 1528) :
    checkRoot i = true :=
  checkBlock_sound (start := 1524) (count := 4) rfl i hl hh
private theorem checked1520_1528 (i : Nat) (hl : 1520 ≤ i) (hh : i < 1528) :
    checkRoot i = true :=
  replay_split checked1520_1524 checked1524_1528 i hl hh
private theorem checked1528_1532 (i : Nat) (hl : 1528 ≤ i) (hh : i < 1532) :
    checkRoot i = true :=
  checkBlock_sound (start := 1528) (count := 4) rfl i hl hh
private theorem checked1532_1536 (i : Nat) (hl : 1532 ≤ i) (hh : i < 1536) :
    checkRoot i = true :=
  checkBlock_sound (start := 1532) (count := 4) rfl i hl hh
private theorem checked1528_1536 (i : Nat) (hl : 1528 ≤ i) (hh : i < 1536) :
    checkRoot i = true :=
  replay_split checked1528_1532 checked1532_1536 i hl hh
private theorem checked1520_1536 (i : Nat) (hl : 1520 ≤ i) (hh : i < 1536) :
    checkRoot i = true :=
  replay_split checked1520_1528 checked1528_1536 i hl hh
private theorem checked1504_1536 (i : Nat) (hl : 1504 ≤ i) (hh : i < 1536) :
    checkRoot i = true :=
  replay_split checked1504_1520 checked1520_1536 i hl hh
private theorem checked1472_1536 (i : Nat) (hl : 1472 ≤ i) (hh : i < 1536) :
    checkRoot i = true :=
  replay_split checked1472_1504 checked1504_1536 i hl hh
private theorem checked1408_1536 (i : Nat) (hl : 1408 ≤ i) (hh : i < 1536) :
    checkRoot i = true :=
  replay_split checked1408_1472 checked1472_1536 i hl hh

theorem covered (i : Nat) (hl : 1408 ≤ i)
    (hh : i < 1536) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns_checked (YoshidaTen.catalog_bound i) (checked1408_1536 i hl hh)

set_option linter.style.longLine.maxLineLength 326

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots1408
