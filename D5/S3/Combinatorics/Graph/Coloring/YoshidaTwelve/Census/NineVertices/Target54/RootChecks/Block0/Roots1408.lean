/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block0/Roots1408
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block0/Roots1408.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Data

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots1408

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 2698), (1, leaf 2699)],
  branch [(0, leaf 2700), (1, leaf 2701)],
  branch [(0, leaf 2698), (1, leaf 2699)],
  branch [(0, leaf 2702), (1, leaf 2703)],
  branch [(0, leaf 2704), (1, leaf 2697)],
  branch [(0, leaf 2705), (1, leaf 2701)],
  branch [(0, leaf 2706), (1, leaf 2699)],
  branch [(0, leaf 2696), (1, leaf 2697)],
  branch [(0, leaf 2707), (1, leaf 2701)],
  branch [(0, leaf 2708), (1, leaf 2699)],
  branch [(0, leaf 2709), (1, leaf 2710)],
  branch [(0, leaf 2700), (1, leaf 2701)],
  branch [(0, leaf 2711), (1, leaf 2699)],
  branch [(0, leaf 2698), (1, leaf 2699)],
  branch [(0, leaf 2696), (1, leaf 2697)],
  branch [(0, leaf 2708), (1, leaf 2699)],
  branch [(0, leaf 2709), (1, leaf 2710)],
  branch [(0, leaf 2700), (1, leaf 2701)],
  branch [(0, leaf 2711), (1, leaf 2699)],
  branch [(0, leaf 2698), (1, leaf 2699)],
  branch [(0, leaf 2709), (1, leaf 2712), (3, leaf 2713)],
  branch [(0, leaf 2711), (1, leaf 2699)],
  branch [(0, leaf 2714), (1, leaf 2715)],
  branch [(0, leaf 2716), (1, leaf 2717)],
  branch [(0, leaf 2698), (1, leaf 2699)],
  branch [(0, leaf 2718), (1, leaf 2719)],
  branch [(0, leaf 2720), (1, leaf 2703)],
  branch [(0, leaf 2704), (1, leaf 2697)],
  branch [(0, leaf 2705), (1, leaf 2701)],
  branch [(0, leaf 2706), (1, leaf 2699)],
  branch [(0, leaf 2702), (1, leaf 2703)],
  branch [(0, leaf 2704), (1, leaf 2697)],
  branch [(0, leaf 2705), (1, leaf 2701)],
  branch [(0, leaf 2706), (1, leaf 2699)],
  branch [(0, leaf 2696), (1, leaf 2697)],
  branch [(0, leaf 2707), (1, leaf 2701)],
  branch [(0, leaf 2708), (1, leaf 2699)],
  branch [(0, leaf 2709), (1, leaf 2710)],
  branch [(0, leaf 2700), (1, leaf 2701)],
  branch [(0, leaf 2711), (1, leaf 2699)],
  branch [(0, leaf 2698), (1, leaf 2699)],
  branch [(0, leaf 2721), (1, leaf 2722)],
  branch [(0, leaf 2718), (1, leaf 2719)],
  branch [(0, leaf 2720), (1, leaf 2703)],
  branch [(0, leaf 2704), (1, leaf 2697)],
  branch [(0, leaf 2705), (1, leaf 2701)],
  branch [(0, leaf 2706), (1, leaf 2699)],
  branch [(0, leaf 2723), (128, leaf 2724), (129, leaf 2725), (131, leaf 2726)],
  branch [(0, leaf 2727), (1, leaf 2728), (3, leaf 2729), (7, leaf 2730), (15, leaf 2731)],
  branch [(0, leaf 2732), (1, leaf 2733)],
  branch [(0, leaf 2732), (1, leaf 2733)],
  branch [(0, leaf 2734), (1, leaf 2735), (3, leaf 2736), (7, leaf 2737), (15, leaf 2738)],
  branch [(0, leaf 2739), (1, leaf 2740), (3, leaf 2741), (7, leaf 2742), (15, leaf 2743)],
  branch [(0, leaf 2734), (1, leaf 2735), (3, leaf 2736), (7, leaf 2737), (15, leaf 2738)],
  branch [(0, leaf 2744), (1, leaf 2745)],
  branch [(0, leaf 2746), (1, leaf 2747)],
  branch [(0, leaf 2748), (1, leaf 2749), (3, leaf 2750), (7, leaf 2751), (15, leaf 2752)],
  branch [(0, leaf 2753), (1, leaf 2754)],
  branch [(0, leaf 2732), (1, leaf 2733)],
  branch [(0, leaf 2746), (1, leaf 2747)],
  branch [(0, leaf 2755), (1, leaf 2756), (3, leaf 2757), (7, leaf 2758), (15, leaf 2752)],
  branch [(0, leaf 2753), (1, leaf 2754)],
  branch [(0, leaf 2759), (1, leaf 2760), (3, leaf 2761), (7, leaf 2762), (15, leaf 2752)],
  branch [(0, leaf 2734), (1, leaf 2735), (3, leaf 2736), (7, leaf 2737), (15, leaf 2738)],
  branch [(0, leaf 2628), (1, leaf 2629)],
  branch [(0, leaf 2744), (1, leaf 2745)],
  branch [(0, leaf 2746), (1, leaf 2747)],
  branch [(0, leaf 2763), (1, leaf 2764), (2, leaf 2765), (3, leaf 2766), (7, leaf 2767), (15, leaf 2752)],
  branch [(0, leaf 2768), (128, branch [(0, leaf 1156), (1, leaf 1158)]), (129, leaf 2769), (130, leaf 2770), (131, leaf 2771), (132, leaf 2772), (135, leaf 2773), (136, leaf 2774), (144, leaf 2775), (160, leaf 2776), (192, leaf 2777)],
  branch [(0, leaf 2778), (1, leaf 2779), (3, leaf 2780), (7, leaf 2781), (15, leaf 2515)],
  branch [(0, leaf 2782), (1, leaf 2783), (3, leaf 2784), (7, leaf 2785), (15, leaf 2786)],
  branch [(0, leaf 2787), (1, leaf 2788), (3, leaf 2789), (7, leaf 2790), (15, leaf 2791)],
  branch [(0, leaf 2792), (1, leaf 2539)],
  branch [(0, leaf 2793), (1, leaf 2794), (3, leaf 2795), (7, leaf 2796), (15, leaf 2515)],
  branch [(0, leaf 2797), (1, leaf 2798)],
  branch [(0, leaf 2799), (1, leaf 2800)],
  branch [(0, leaf 2801), (1, leaf 2802)],
  branch [(0, leaf 2778), (1, leaf 2779), (3, leaf 2780), (7, leaf 2781), (15, leaf 2515)],
  branch [(0, leaf 2797), (1, leaf 2798)],
  branch [(0, leaf 2799), (1, leaf 2800)],
  branch [(0, leaf 2782), (1, leaf 2783), (3, leaf 2784), (7, leaf 2785), (15, leaf 2786)],
  branch [(0, leaf 2782), (1, leaf 2783), (3, leaf 2784), (7, leaf 2785), (15, leaf 2786)],
  branch [(0, leaf 2803), (1, leaf 2804), (3, leaf 2805), (7, leaf 2806), (15, leaf 2807)],
  branch [(0, leaf 2808), (1, leaf 2802)],
  branch [(0, leaf 2809), (1, leaf 2810)],
  branch [(0, leaf 2792), (1, leaf 2539)],
  branch [(0, leaf 2811), (1, leaf 2812), (3, leaf 2813), (7, leaf 2814), (15, leaf 2515)],
  branch [(0, leaf 2797), (1, leaf 2798)],
  branch [(0, leaf 2792), (1, leaf 2539)],
  branch [(0, leaf 2793), (1, leaf 2794), (3, leaf 2795), (7, leaf 2796), (15, leaf 2515)],
  branch [(0, leaf 2797), (1, leaf 2798)],
  branch [(0, leaf 2799), (1, leaf 2800)],
  branch [(0, leaf 2801), (1, leaf 2802)],
  branch [(0, leaf 2778), (1, leaf 2779), (3, leaf 2780), (7, leaf 2781), (15, leaf 2515)],
  branch [(0, leaf 2797), (1, leaf 2798)],
  branch [(0, leaf 2799), (1, leaf 2800)],
  branch [(0, leaf 2782), (1, leaf 2783), (3, leaf 2784), (7, leaf 2785), (15, leaf 2786)],
  branch [(0, leaf 2815), (1, leaf 2556)],
  branch [(0, leaf 2809), (1, leaf 2810)],
  branch [(0, leaf 2792), (1, leaf 2539)],
  branch [(0, leaf 2816), (1, leaf 2558), (2, leaf 2559), (3, leaf 2560), (7, leaf 2817), (15, leaf 2515)],
  branch [(0, leaf 2797), (1, leaf 2798)],
  branch [(0, leaf 2818), (128, leaf 2819), (129, leaf 2820), (131, leaf 2821)],
  branch [(0, leaf 2822), (1, leaf 2823), (3, leaf 2824)],
  branch [(0, leaf 2739), (1, leaf 2740), (3, leaf 2741), (7, leaf 2742), (15, leaf 2825)],
  branch [(0, leaf 2734), (1, leaf 2826), (3, leaf 2827), (7, leaf 2828), (15, leaf 2829)],
  branch [(0, leaf 2830), (1, leaf 2831), (3, leaf 2832), (7, leaf 2833), (15, leaf 2834)],
  branch [(0, leaf 2835), (1, leaf 2836), (3, leaf 2837), (7, leaf 2838), (15, leaf 2839)],
  branch [(0, leaf 2727), (1, leaf 2728), (3, leaf 2729), (7, leaf 2730), (15, leaf 2840)],
  branch [(0, leaf 2841), (1, leaf 2842), (3, leaf 2843)],
  branch [(0, leaf 2844), (1, leaf 2845), (3, leaf 2846)],
  branch [(0, leaf 2748), (1, leaf 2749), (3, leaf 2750), (7, leaf 2751), (15, leaf 2752)],
  branch [(0, leaf 2847), (1, leaf 2848), (3, leaf 2849)],
  branch [(0, leaf 2822), (1, leaf 2823), (3, leaf 2824)],
  branch [(0, leaf 2759), (1, leaf 2850), (3, leaf 2851), (7, leaf 2852), (15, leaf 2752)],
  branch [(0, leaf 2853), (1, leaf 2854), (3, leaf 2849)],
  branch [(0, leaf 2822), (1, leaf 2823), (3, leaf 2824)],
  branch [(0, leaf 2734), (1, leaf 2826), (3, leaf 2827), (7, leaf 2828), (15, leaf 2829)],
  branch [(0, leaf 2830), (1, leaf 2831), (3, leaf 2832), (7, leaf 2833), (15, leaf 2834)],
  branch [(0, leaf 2739), (1, leaf 2740), (3, leaf 2741), (7, leaf 2742), (15, leaf 2825)],
  branch [(0, leaf 2855), (1, leaf 2856), (3, leaf 2857)],
  branch [(0, leaf 2858), (1, leaf 2859), (3, leaf 2860)],
  branch [(0, leaf 2844), (1, leaf 2845), (3, leaf 2846)],
  branch [(0, leaf 2763), (1, leaf 2764), (2, leaf 2765), (3, leaf 2766), (7, leaf 2767), (15, leaf 2752)],
  branch [(0, leaf 2847), (1, leaf 2848), (3, leaf 2849)],
  branch [(0, leaf 2822), (1, leaf 2823), (3, leaf 2824)],
  branch [(0, leaf 2861), (128, branch [(0, leaf 1159), (1, leaf 1160), (3, leaf 1161)]), (129, branch [(0, leaf 1162), (1, leaf 1163), (3, leaf 1164)]), (130, leaf 2862), (131, leaf 2863), (132, leaf 2864), (133, leaf 2865), (136, leaf 2866), (137, leaf 2867), (144, leaf 2775), (145, leaf 2868), (160, leaf 2776), (161, leaf
    2869), (192, leaf 2777), (193, leaf 2870)],
  branch [(0, leaf 2871), (1, leaf 2872)]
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

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 1408 ≤ i)
    (hh : i < 1536) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked1408_1536 i hl hh)

set_option linter.style.longLine.maxLineLength 326

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots1408
