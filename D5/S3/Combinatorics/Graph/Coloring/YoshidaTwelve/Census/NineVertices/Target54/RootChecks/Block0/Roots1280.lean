/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block0/Roots1280
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block0/Roots1280.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Data

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots1280

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 2525), (1, leaf 2526), (3, leaf 2527), (7, leaf 2528), (15, leaf 2529)],
  branch [(0, leaf 2537), (1, leaf 2519)],
  branch [(0, leaf 2538), (1, leaf 2539)],
  branch [(0, leaf 2540), (1, leaf 2541), (3, leaf 2542), (7, leaf 2543), (15, leaf 2515)],
  branch [(0, leaf 2544), (1, leaf 2517)],
  branch [(0, leaf 2545), (1, leaf 2519)],
  branch [(0, leaf 2546), (1, leaf 2536)],
  branch [(0, leaf 2511), (1, leaf 2512), (3, leaf 2513), (7, leaf 2514), (15, leaf 2515)],
  branch [(0, leaf 2516), (1, leaf 2517)],
  branch [(0, leaf 2518), (1, leaf 2519)],
  branch [(0, leaf 2547), (1, leaf 2536)],
  branch [(0, leaf 2520), (1, leaf 2521), (3, leaf 2522), (7, leaf 2523), (15, leaf 2524)],
  branch [(0, leaf 2525), (1, leaf 2526), (3, leaf 2527), (7, leaf 2528), (15, leaf 2529)],
  branch [(0, leaf 2530), (1, leaf 2531), (3, leaf 2532), (7, leaf 2533), (15, leaf 2534)],
  branch [(0, leaf 2537), (1, leaf 2519)],
  branch [(0, leaf 2511), (1, leaf 2512), (3, leaf 2513), (7, leaf 2514), (15, leaf 2515)],
  branch [(0, leaf 2516), (1, leaf 2517)],
  branch [(0, leaf 2518), (1, leaf 2519)],
  branch [(0, leaf 2520), (1, leaf 2521), (3, leaf 2522), (7, leaf 2523), (15, leaf 2524)],
  branch [(0, leaf 2525), (1, leaf 2526), (3, leaf 2527), (7, leaf 2528), (15, leaf 2529)],
  branch [(0, leaf 2520), (1, leaf 2521), (3, leaf 2522), (7, leaf 2523), (15, leaf 2524)],
  branch [(0, leaf 2548), (1, leaf 2549)],
  branch [(0, leaf 2550), (1, leaf 2539)],
  branch [(0, leaf 2551), (1, leaf 2552), (3, leaf 2553), (7, leaf 2554), (15, leaf 2515)],
  branch [(0, leaf 2544), (1, leaf 2517)],
  branch [(0, leaf 2545), (1, leaf 2519)],
  branch [(0, leaf 2546), (1, leaf 2536)],
  branch [(0, leaf 2538), (1, leaf 2539)],
  branch [(0, leaf 2540), (1, leaf 2541), (3, leaf 2542), (7, leaf 2543), (15, leaf 2515)],
  branch [(0, leaf 2544), (1, leaf 2517)],
  branch [(0, leaf 2545), (1, leaf 2519)],
  branch [(0, leaf 2511), (1, leaf 2512), (3, leaf 2513), (7, leaf 2514), (15, leaf 2515)],
  branch [(0, leaf 2516), (1, leaf 2517)],
  branch [(0, leaf 2555), (1, leaf 2556)],
  branch [(0, leaf 2548), (1, leaf 2549)],
  branch [(0, leaf 2550), (1, leaf 2539)],
  branch [(0, leaf 2557), (1, leaf 2558), (2, leaf 2559), (3, leaf 2560), (7, leaf 2561), (15, leaf 2515)],
  branch [(0, leaf 2562), (128, leaf 2563), (129, leaf 2564), (131, leaf 2565), (135, leaf 2566)],
  branch [(0, leaf 2567), (1, leaf 2568)],
  branch [(0, leaf 2569), (1, leaf 2570), (3, leaf 2571), (7, leaf 2572)],
  branch [(0, leaf 2573), (1, leaf 2574)],
  branch [(0, leaf 2575), (1, leaf 2576)],
  branch [(0, leaf 2577), (1, leaf 2568)],
  branch [(0, leaf 2578), (1, leaf 2579), (3, leaf 2580), (7, leaf 2581)],
  branch [(0, leaf 2582), (1, leaf 2568)],
  branch [(0, leaf 2583), (1, leaf 2576)],
  branch [(0, leaf 2578), (1, leaf 2579), (3, leaf 2580), (7, leaf 2581)],
  branch [(0, leaf 2583), (1, leaf 2576)],
  branch [(0, leaf 2584), (1, leaf 2568)],
  branch [(0, leaf 2567), (1, leaf 2568)],
  branch [(0, leaf 2585), (1, leaf 2586)],
  branch [(0, leaf 2587), (1, leaf 2588)],
  branch [(0, leaf 2585), (1, leaf 2589), (3, leaf 2590)],
  branch [(0, leaf 2591), (1, leaf 2592)],
  branch [(0, leaf 2593), (1, leaf 2574)],
  branch [(0, leaf 2594), (1, leaf 2576)],
  branch [(0, leaf 2595), (1, leaf 2568)],
  branch [(0, leaf 2573), (1, leaf 2574)],
  branch [(0, leaf 2575), (1, leaf 2576)],
  branch [(0, leaf 2578), (1, leaf 2579), (3, leaf 2580), (7, leaf 2581)],
  branch [(0, leaf 2573), (1, leaf 2574)],
  branch [(0, leaf 2575), (1, leaf 2576)],
  branch [(0, leaf 2577), (1, leaf 2568)],
  branch [(0, leaf 2578), (1, leaf 2596)],
  branch [(0, leaf 2583), (1, leaf 2576)],
  branch [(0, leaf 2582), (1, leaf 2568)],
  branch [(0, leaf 2578), (1, leaf 2579), (3, leaf 2597)],
  branch [(0, leaf 2583), (1, leaf 2576)],
  branch [(0, leaf 2598), (1, leaf 2599)],
  branch [(0, leaf 2600), (1, leaf 2592)],
  branch [(0, leaf 2593), (1, leaf 2574)],
  branch [(0, leaf 2591), (1, leaf 2592)],
  branch [(0, leaf 2593), (1, leaf 2574)],
  branch [(0, leaf 2594), (1, leaf 2576)],
  branch [(0, leaf 2595), (1, leaf 2568)],
  branch [(0, leaf 2573), (1, leaf 2574)],
  branch [(0, leaf 2575), (1, leaf 2576)],
  branch [(0, leaf 2578), (1, leaf 2596)],
  branch [(0, leaf 2601), (1, leaf 2602)],
  branch [(0, leaf 2598), (1, leaf 2599)],
  branch [(0, leaf 2600), (1, leaf 2592)],
  branch [(0, leaf 2593), (1, leaf 2574)],
  branch [(0, leaf 2603), (128, leaf 2604)],
  branch [(0, leaf 2605), (1, leaf 2606), (3, leaf 2607), (7, leaf 2608), (15, leaf 2609)],
  branch [(0, leaf 2610), (1, leaf 2611), (3, leaf 2612), (7, leaf 2613), (15, leaf 2614)],
  branch [(0, leaf 2610), (1, leaf 2611), (3, leaf 2612), (7, leaf 2613), (15, leaf 2614)],
  branch [(0, leaf 2615), (1, leaf 2616)],
  branch [(0, leaf 2617), (1, leaf 2618), (3, leaf 2619), (7, leaf 2620), (15, leaf 2609)],
  branch [(0, leaf 2621), (1, leaf 2622)],
  branch [(0, leaf 2605), (1, leaf 2606), (3, leaf 2607), (7, leaf 2608), (15, leaf 2609)],
  branch [(0, leaf 2610), (1, leaf 2611), (3, leaf 2612), (7, leaf 2613), (15, leaf 2614)],
  branch [(0, leaf 2623), (1, leaf 2624)],
  branch [(0, leaf 2615), (1, leaf 2616)],
  branch [(0, leaf 2625), (1, leaf 2626), (3, leaf 2627), (7, leaf 2554), (15, leaf 2609)],
  branch [(0, leaf 2610), (1, leaf 2611), (3, leaf 2612), (7, leaf 2613), (15, leaf 2614)],
  branch [(0, leaf 2628), (1, leaf 2629)],
  branch [(0, leaf 2630), (1, leaf 2631), (2, leaf 2632), (3, leaf 2633), (7, leaf 2634), (15, leaf 2609)],
  branch [(0, leaf 2635), (128, branch [(0, leaf 1156), (1, leaf 1157)]), (129, leaf 2636), (130, leaf 2637), (131, leaf 2638), (132, leaf 2639), (135, leaf 2640), (136, leaf 2641), (144, leaf 2642), (160, leaf 2643), (192, leaf 2644)],
  branch [(0, leaf 2645), (1, leaf 2646)],
  branch [(0, leaf 2647), (1, leaf 2648), (3, leaf 2649), (7, leaf 2650), (15, leaf 2651)],
  branch [(0, leaf 2546), (1, leaf 2652)],
  branch [(0, leaf 2653), (1, leaf 2654), (3, leaf 2655), (7, leaf 2656), (15, leaf 2651)],
  branch [(0, leaf 2657), (1, leaf 2658)],
  branch [(0, leaf 2659), (1, leaf 2660)],
  branch [(0, leaf 2661), (1, leaf 2652)],
  branch [(0, leaf 2662), (1, leaf 2663), (3, leaf 2664), (7, leaf 2665), (15, leaf 2666)],
  branch [(0, leaf 2667), (1, leaf 2668), (3, leaf 2669), (7, leaf 2670), (15, leaf 2671)],
  branch [(0, leaf 2672), (1, leaf 2673), (3, leaf 2674), (7, leaf 2675), (15, leaf 2676)],
  branch [(0, leaf 2653), (1, leaf 2654), (3, leaf 2655), (7, leaf 2656), (15, leaf 2651)],
  branch [(0, leaf 2662), (1, leaf 2663), (3, leaf 2664), (7, leaf 2665), (15, leaf 2666)],
  branch [(0, leaf 2677), (1, leaf 2678)],
  branch [(0, leaf 2679), (1, leaf 2646)],
  branch [(0, leaf 2680), (1, leaf 2681), (3, leaf 2682), (7, leaf 2683), (15, leaf 2651)],
  branch [(0, leaf 2684), (1, leaf 2658)],
  branch [(0, leaf 2685), (1, leaf 2660)],
  branch [(0, leaf 2546), (1, leaf 2652)],
  branch [(0, leaf 2645), (1, leaf 2646)],
  branch [(0, leaf 2647), (1, leaf 2648), (3, leaf 2649), (7, leaf 2650), (15, leaf 2651)],
  branch [(0, leaf 2684), (1, leaf 2658)],
  branch [(0, leaf 2685), (1, leaf 2660)],
  branch [(0, leaf 2653), (1, leaf 2654), (3, leaf 2655), (7, leaf 2656), (15, leaf 2651)],
  branch [(0, leaf 2657), (1, leaf 2658)],
  branch [(0, leaf 2555), (1, leaf 2686)],
  branch [(0, leaf 2677), (1, leaf 2678)],
  branch [(0, leaf 2679), (1, leaf 2646)],
  branch [(0, leaf 2687), (1, leaf 2688), (2, leaf 2689), (3, leaf 2690), (7, leaf 2691), (15, leaf 2651)],
  branch [(0, leaf 2692), (128, leaf 2693), (129, leaf 2694), (131, leaf 2695)],
  branch [(0, leaf 2696), (1, leaf 2697)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 4 8 (catalog8 i) (roots.getD (i - 1280) (leaf 0))

private theorem checked1280_1284 (i : Nat) (hl : 1280 ≤ i) (hh : i < 1284) :
    checkRoot i = true :=
  checkBlock_sound (start := 1280) (count := 4) rfl i hl hh
private theorem checked1284_1288 (i : Nat) (hl : 1284 ≤ i) (hh : i < 1288) :
    checkRoot i = true :=
  checkBlock_sound (start := 1284) (count := 4) rfl i hl hh
private theorem checked1280_1288 (i : Nat) (hl : 1280 ≤ i) (hh : i < 1288) :
    checkRoot i = true :=
  replay_split checked1280_1284 checked1284_1288 i hl hh
private theorem checked1288_1292 (i : Nat) (hl : 1288 ≤ i) (hh : i < 1292) :
    checkRoot i = true :=
  checkBlock_sound (start := 1288) (count := 4) rfl i hl hh
private theorem checked1292_1296 (i : Nat) (hl : 1292 ≤ i) (hh : i < 1296) :
    checkRoot i = true :=
  checkBlock_sound (start := 1292) (count := 4) rfl i hl hh
private theorem checked1288_1296 (i : Nat) (hl : 1288 ≤ i) (hh : i < 1296) :
    checkRoot i = true :=
  replay_split checked1288_1292 checked1292_1296 i hl hh
private theorem checked1280_1296 (i : Nat) (hl : 1280 ≤ i) (hh : i < 1296) :
    checkRoot i = true :=
  replay_split checked1280_1288 checked1288_1296 i hl hh
private theorem checked1296_1300 (i : Nat) (hl : 1296 ≤ i) (hh : i < 1300) :
    checkRoot i = true :=
  checkBlock_sound (start := 1296) (count := 4) rfl i hl hh
private theorem checked1300_1304 (i : Nat) (hl : 1300 ≤ i) (hh : i < 1304) :
    checkRoot i = true :=
  checkBlock_sound (start := 1300) (count := 4) rfl i hl hh
private theorem checked1296_1304 (i : Nat) (hl : 1296 ≤ i) (hh : i < 1304) :
    checkRoot i = true :=
  replay_split checked1296_1300 checked1300_1304 i hl hh
private theorem checked1304_1308 (i : Nat) (hl : 1304 ≤ i) (hh : i < 1308) :
    checkRoot i = true :=
  checkBlock_sound (start := 1304) (count := 4) rfl i hl hh
private theorem checked1308_1312 (i : Nat) (hl : 1308 ≤ i) (hh : i < 1312) :
    checkRoot i = true :=
  checkBlock_sound (start := 1308) (count := 4) rfl i hl hh
private theorem checked1304_1312 (i : Nat) (hl : 1304 ≤ i) (hh : i < 1312) :
    checkRoot i = true :=
  replay_split checked1304_1308 checked1308_1312 i hl hh
private theorem checked1296_1312 (i : Nat) (hl : 1296 ≤ i) (hh : i < 1312) :
    checkRoot i = true :=
  replay_split checked1296_1304 checked1304_1312 i hl hh
private theorem checked1280_1312 (i : Nat) (hl : 1280 ≤ i) (hh : i < 1312) :
    checkRoot i = true :=
  replay_split checked1280_1296 checked1296_1312 i hl hh
private theorem checked1312_1316 (i : Nat) (hl : 1312 ≤ i) (hh : i < 1316) :
    checkRoot i = true :=
  checkBlock_sound (start := 1312) (count := 4) rfl i hl hh
private theorem checked1316_1320 (i : Nat) (hl : 1316 ≤ i) (hh : i < 1320) :
    checkRoot i = true :=
  checkBlock_sound (start := 1316) (count := 4) rfl i hl hh
private theorem checked1312_1320 (i : Nat) (hl : 1312 ≤ i) (hh : i < 1320) :
    checkRoot i = true :=
  replay_split checked1312_1316 checked1316_1320 i hl hh
private theorem checked1320_1324 (i : Nat) (hl : 1320 ≤ i) (hh : i < 1324) :
    checkRoot i = true :=
  checkBlock_sound (start := 1320) (count := 4) rfl i hl hh
private theorem checked1324_1328 (i : Nat) (hl : 1324 ≤ i) (hh : i < 1328) :
    checkRoot i = true :=
  checkBlock_sound (start := 1324) (count := 4) rfl i hl hh
private theorem checked1320_1328 (i : Nat) (hl : 1320 ≤ i) (hh : i < 1328) :
    checkRoot i = true :=
  replay_split checked1320_1324 checked1324_1328 i hl hh
private theorem checked1312_1328 (i : Nat) (hl : 1312 ≤ i) (hh : i < 1328) :
    checkRoot i = true :=
  replay_split checked1312_1320 checked1320_1328 i hl hh
private theorem checked1328_1332 (i : Nat) (hl : 1328 ≤ i) (hh : i < 1332) :
    checkRoot i = true :=
  checkBlock_sound (start := 1328) (count := 4) rfl i hl hh
private theorem checked1332_1336 (i : Nat) (hl : 1332 ≤ i) (hh : i < 1336) :
    checkRoot i = true :=
  checkBlock_sound (start := 1332) (count := 4) rfl i hl hh
private theorem checked1328_1336 (i : Nat) (hl : 1328 ≤ i) (hh : i < 1336) :
    checkRoot i = true :=
  replay_split checked1328_1332 checked1332_1336 i hl hh
private theorem checked1336_1340 (i : Nat) (hl : 1336 ≤ i) (hh : i < 1340) :
    checkRoot i = true :=
  checkBlock_sound (start := 1336) (count := 4) rfl i hl hh
private theorem checked1340_1344 (i : Nat) (hl : 1340 ≤ i) (hh : i < 1344) :
    checkRoot i = true :=
  checkBlock_sound (start := 1340) (count := 4) rfl i hl hh
private theorem checked1336_1344 (i : Nat) (hl : 1336 ≤ i) (hh : i < 1344) :
    checkRoot i = true :=
  replay_split checked1336_1340 checked1340_1344 i hl hh
private theorem checked1328_1344 (i : Nat) (hl : 1328 ≤ i) (hh : i < 1344) :
    checkRoot i = true :=
  replay_split checked1328_1336 checked1336_1344 i hl hh
private theorem checked1312_1344 (i : Nat) (hl : 1312 ≤ i) (hh : i < 1344) :
    checkRoot i = true :=
  replay_split checked1312_1328 checked1328_1344 i hl hh
private theorem checked1280_1344 (i : Nat) (hl : 1280 ≤ i) (hh : i < 1344) :
    checkRoot i = true :=
  replay_split checked1280_1312 checked1312_1344 i hl hh
private theorem checked1344_1348 (i : Nat) (hl : 1344 ≤ i) (hh : i < 1348) :
    checkRoot i = true :=
  checkBlock_sound (start := 1344) (count := 4) rfl i hl hh
private theorem checked1348_1352 (i : Nat) (hl : 1348 ≤ i) (hh : i < 1352) :
    checkRoot i = true :=
  checkBlock_sound (start := 1348) (count := 4) rfl i hl hh
private theorem checked1344_1352 (i : Nat) (hl : 1344 ≤ i) (hh : i < 1352) :
    checkRoot i = true :=
  replay_split checked1344_1348 checked1348_1352 i hl hh
private theorem checked1352_1356 (i : Nat) (hl : 1352 ≤ i) (hh : i < 1356) :
    checkRoot i = true :=
  checkBlock_sound (start := 1352) (count := 4) rfl i hl hh
private theorem checked1356_1360 (i : Nat) (hl : 1356 ≤ i) (hh : i < 1360) :
    checkRoot i = true :=
  checkBlock_sound (start := 1356) (count := 4) rfl i hl hh
private theorem checked1352_1360 (i : Nat) (hl : 1352 ≤ i) (hh : i < 1360) :
    checkRoot i = true :=
  replay_split checked1352_1356 checked1356_1360 i hl hh
private theorem checked1344_1360 (i : Nat) (hl : 1344 ≤ i) (hh : i < 1360) :
    checkRoot i = true :=
  replay_split checked1344_1352 checked1352_1360 i hl hh
private theorem checked1360_1364 (i : Nat) (hl : 1360 ≤ i) (hh : i < 1364) :
    checkRoot i = true :=
  checkBlock_sound (start := 1360) (count := 4) rfl i hl hh
private theorem checked1364_1368 (i : Nat) (hl : 1364 ≤ i) (hh : i < 1368) :
    checkRoot i = true :=
  checkBlock_sound (start := 1364) (count := 4) rfl i hl hh
private theorem checked1360_1368 (i : Nat) (hl : 1360 ≤ i) (hh : i < 1368) :
    checkRoot i = true :=
  replay_split checked1360_1364 checked1364_1368 i hl hh
private theorem checked1368_1372 (i : Nat) (hl : 1368 ≤ i) (hh : i < 1372) :
    checkRoot i = true :=
  checkBlock_sound (start := 1368) (count := 4) rfl i hl hh
private theorem checked1372_1376 (i : Nat) (hl : 1372 ≤ i) (hh : i < 1376) :
    checkRoot i = true :=
  checkBlock_sound (start := 1372) (count := 4) rfl i hl hh
private theorem checked1368_1376 (i : Nat) (hl : 1368 ≤ i) (hh : i < 1376) :
    checkRoot i = true :=
  replay_split checked1368_1372 checked1372_1376 i hl hh
private theorem checked1360_1376 (i : Nat) (hl : 1360 ≤ i) (hh : i < 1376) :
    checkRoot i = true :=
  replay_split checked1360_1368 checked1368_1376 i hl hh
private theorem checked1344_1376 (i : Nat) (hl : 1344 ≤ i) (hh : i < 1376) :
    checkRoot i = true :=
  replay_split checked1344_1360 checked1360_1376 i hl hh
private theorem checked1376_1380 (i : Nat) (hl : 1376 ≤ i) (hh : i < 1380) :
    checkRoot i = true :=
  checkBlock_sound (start := 1376) (count := 4) rfl i hl hh
private theorem checked1380_1384 (i : Nat) (hl : 1380 ≤ i) (hh : i < 1384) :
    checkRoot i = true :=
  checkBlock_sound (start := 1380) (count := 4) rfl i hl hh
private theorem checked1376_1384 (i : Nat) (hl : 1376 ≤ i) (hh : i < 1384) :
    checkRoot i = true :=
  replay_split checked1376_1380 checked1380_1384 i hl hh
private theorem checked1384_1388 (i : Nat) (hl : 1384 ≤ i) (hh : i < 1388) :
    checkRoot i = true :=
  checkBlock_sound (start := 1384) (count := 4) rfl i hl hh
private theorem checked1388_1392 (i : Nat) (hl : 1388 ≤ i) (hh : i < 1392) :
    checkRoot i = true :=
  checkBlock_sound (start := 1388) (count := 4) rfl i hl hh
private theorem checked1384_1392 (i : Nat) (hl : 1384 ≤ i) (hh : i < 1392) :
    checkRoot i = true :=
  replay_split checked1384_1388 checked1388_1392 i hl hh
private theorem checked1376_1392 (i : Nat) (hl : 1376 ≤ i) (hh : i < 1392) :
    checkRoot i = true :=
  replay_split checked1376_1384 checked1384_1392 i hl hh
private theorem checked1392_1396 (i : Nat) (hl : 1392 ≤ i) (hh : i < 1396) :
    checkRoot i = true :=
  checkBlock_sound (start := 1392) (count := 4) rfl i hl hh
private theorem checked1396_1400 (i : Nat) (hl : 1396 ≤ i) (hh : i < 1400) :
    checkRoot i = true :=
  checkBlock_sound (start := 1396) (count := 4) rfl i hl hh
private theorem checked1392_1400 (i : Nat) (hl : 1392 ≤ i) (hh : i < 1400) :
    checkRoot i = true :=
  replay_split checked1392_1396 checked1396_1400 i hl hh
private theorem checked1400_1404 (i : Nat) (hl : 1400 ≤ i) (hh : i < 1404) :
    checkRoot i = true :=
  checkBlock_sound (start := 1400) (count := 4) rfl i hl hh
private theorem checked1404_1408 (i : Nat) (hl : 1404 ≤ i) (hh : i < 1408) :
    checkRoot i = true :=
  checkBlock_sound (start := 1404) (count := 4) rfl i hl hh
private theorem checked1400_1408 (i : Nat) (hl : 1400 ≤ i) (hh : i < 1408) :
    checkRoot i = true :=
  replay_split checked1400_1404 checked1404_1408 i hl hh
private theorem checked1392_1408 (i : Nat) (hl : 1392 ≤ i) (hh : i < 1408) :
    checkRoot i = true :=
  replay_split checked1392_1400 checked1400_1408 i hl hh
private theorem checked1376_1408 (i : Nat) (hl : 1376 ≤ i) (hh : i < 1408) :
    checkRoot i = true :=
  replay_split checked1376_1392 checked1392_1408 i hl hh
private theorem checked1344_1408 (i : Nat) (hl : 1344 ≤ i) (hh : i < 1408) :
    checkRoot i = true :=
  replay_split checked1344_1376 checked1376_1408 i hl hh
private theorem checked1280_1408 (i : Nat) (hl : 1280 ≤ i) (hh : i < 1408) :
    checkRoot i = true :=
  replay_split checked1280_1344 checked1344_1408 i hl hh

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 1280 ≤ i)
    (hh : i < 1408) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked1280_1408 i hl hh)

set_option linter.style.longLine.maxLineLength 236

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots1280
