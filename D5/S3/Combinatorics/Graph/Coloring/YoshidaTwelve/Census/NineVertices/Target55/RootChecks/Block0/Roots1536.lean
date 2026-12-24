/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block0/Roots1536
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block0/Roots1536.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots1536

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 2719), (1, leaf 2720), (3, leaf 2721), (7, leaf 2722), (15, leaf 2723)],
  branch [(0, leaf 2724), (1, leaf 2725)],
  branch [(0, leaf 2726), (1, leaf 2727)],
  branch [(0, leaf 2728), (1, leaf 2729), (3, leaf 2730), (7, leaf 2731), (15, leaf 2723)],
  branch [(0, leaf 2732), (1, leaf 2733)],
  branch [(0, leaf 2734), (1, leaf 2733)],
  branch [(0, leaf 2735), (1, leaf 2736)],
  branch [(0, leaf 2717), (1, leaf 2718)],
  branch [(0, leaf 2737), (1, leaf 2738), (3, leaf 2739), (7, leaf 2740), (15, leaf 2723)],
  branch [(0, leaf 2724), (1, leaf 2725)],
  branch [(0, leaf 2728), (1, leaf 2729), (3, leaf 2730), (7, leaf 2731), (15, leaf 2723)],
  branch [(0, leaf 2724), (1, leaf 2725)],
  branch [(0, leaf 2741), (1, leaf 2742)],
  branch [(0, leaf 2717), (1, leaf 2718)],
  branch [(0, leaf 2743), (1, leaf 2744), (2, leaf 2745), (3, leaf 2746), (7, leaf 2747), (15, leaf 2723)],
  branch [(0, leaf 2748), (128, leaf 2749), (129, leaf 2750), (131, leaf 2751)],
  branch [(0, leaf 2609), (1, leaf 2752)],
  branch [(0, leaf 2609), (1, leaf 2752)],
  branch [(0, leaf 2609), (1, leaf 2752)],
  branch [(0, leaf 2753), (1, leaf 2752)],
  branch [(0, leaf 2754), (1, leaf 2755)],
  branch [(0, leaf 2756), (1, leaf 2757)],
  branch [(0, leaf 2758), (1, leaf 2759)],
  branch [(0, leaf 2760), (1, leaf 2761)],
  branch [(0, leaf 2609), (1, leaf 2752)],
  branch [(0, leaf 2756), (1, leaf 2757)],
  branch [(0, leaf 2758), (1, leaf 2759)],
  branch [(0, leaf 2760), (1, leaf 2761)],
  branch [(0, leaf 2609), (1, leaf 2752)],
  branch [(0, leaf 2758), (1, leaf 2759)],
  branch [(0, leaf 2609), (1, leaf 2752)],
  branch [(0, leaf 2762), (1, leaf 2763)],
  branch [(0, leaf 2760), (1, leaf 2761)],
  branch [(0, leaf 2609), (1, leaf 2752)],
  branch [(0, leaf 2753), (1, leaf 2752)],
  branch [(0, leaf 2764), (1, leaf 2765)],
  branch [(0, leaf 2754), (1, leaf 2755)],
  branch [(0, leaf 2756), (1, leaf 2757)],
  branch [(0, leaf 2758), (1, leaf 2759)],
  branch [(0, leaf 2760), (1, leaf 2761)],
  branch [(0, leaf 2609), (1, leaf 2752)],
  branch [(0, leaf 2766), (128, leaf 2767), (129, leaf 2768), (131, leaf 2769)],
  branch [(0, leaf 2770), (1, leaf 2771), (3, leaf 2772), (7, leaf 2773), (15, leaf 2774)],
  branch [(0, leaf 2775), (1, leaf 2563)],
  branch [(0, leaf 2776), (1, leaf 2588)],
  branch [(0, leaf 2555), (1, leaf 2556)],
  branch [(0, leaf 2777), (1, leaf 2590), (3, leaf 2591), (7, leaf 2778), (15, leaf 2561)],
  branch [(0, leaf 2779), (1, leaf 2569)],
  branch [(0, leaf 2780), (1, leaf 2571)],
  branch [(0, leaf 2781), (1, leaf 2563)],
  branch [(0, leaf 2782), (1, leaf 2783), (3, leaf 2784), (7, leaf 2785), (15, leaf 2561)],
  branch [(0, leaf 2779), (1, leaf 2569)],
  branch [(0, leaf 2786), (1, leaf 2787), (3, leaf 2788), (7, leaf 2789), (15, leaf 2576)],
  branch [(0, leaf 2770), (1, leaf 2771), (3, leaf 2772), (7, leaf 2773), (15, leaf 2774)],
  branch [(0, leaf 2775), (1, leaf 2563)],
  branch [(0, leaf 2790), (1, leaf 2594)],
  branch [(0, leaf 2776), (1, leaf 2588)],
  branch [(0, leaf 2555), (1, leaf 2556)],
  branch [(0, leaf 2791), (1, leaf 2792), (2, leaf 2597), (3, leaf 2793), (7, leaf 2794), (15, leaf 2561)],
  branch [(0, leaf 2779), (1, leaf 2569)],
  branch [(0, leaf 2780), (1, leaf 2571)],
  branch [(0, leaf 2781), (1, leaf 2563)],
  branch [(0, leaf 2795), (128, leaf 2601), (129, leaf 2602), (131, leaf 2603)],
  branch [(0, leaf 2796), (1, leaf 2797)],
  branch [(0, leaf 2796), (1, leaf 2797)],
  branch [(0, leaf 2796), (1, leaf 2797)],
  branch [(0, leaf 2798), (1, leaf 2799)],
  branch [(0, leaf 2800), (1, leaf 2801)],
  branch [(0, leaf 2802), (1, leaf 2803)],
  branch [(0, leaf 2804), (1, leaf 2805)],
  branch [(0, leaf 2796), (1, leaf 2797)],
  branch [(0, leaf 2802), (1, leaf 2803)],
  branch [(0, leaf 2804), (1, leaf 2805)],
  branch [(0, leaf 2796), (1, leaf 2797)],
  branch [(0, leaf 2802), (1, leaf 2803)],
  branch [(0, leaf 2796), (1, leaf 2797)],
  branch [(0, leaf 2806), (1, leaf 2807)],
  branch [(0, leaf 2804), (1, leaf 2805)],
  branch [(0, leaf 2796), (1, leaf 2797)],
  branch [(0, leaf 2764), (1, leaf 2808)],
  branch [(0, leaf 2798), (1, leaf 2799)],
  branch [(0, leaf 2800), (1, leaf 2801)],
  branch [(0, leaf 2802), (1, leaf 2803)],
  branch [(0, leaf 2804), (1, leaf 2805)],
  branch [(0, leaf 2796), (1, leaf 2797)],
  branch [(0, leaf 2809), (128, leaf 2810), (129, leaf 2811), (131, leaf 2812)],
  branch [(0, leaf 2813), (1, leaf 2814)],
  branch [(0, leaf 2815), (1, leaf 2816)],
  branch [(0, leaf 2817), (1, leaf 2818)],
  branch [(0, leaf 2505), (1, leaf 2819)],
  branch [(0, leaf 2502), (1, leaf 2819)],
  branch [(0, leaf 2813), (1, leaf 2814)],
  branch [(0, leaf 2813), (1, leaf 2814)],
  branch [(0, leaf 2815), (1, leaf 2816)],
  branch [(0, leaf 2817), (1, leaf 2818)],
  branch [(0, leaf 2820), (1, leaf 2819)],
  branch [(0, leaf 2505), (1, leaf 2819)],
  branch [(0, leaf 2502), (1, leaf 2819)],
  branch [(0, leaf 2813), (1, leaf 2814)],
  branch [(0, leaf 2821), (128, leaf 2822), (129, leaf 2819)],
  branch [(0, leaf 2562), (1, leaf 2563)],
  branch [(0, leaf 2587), (1, leaf 2588)],
  branch [(0, leaf 2555), (1, leaf 2556)],
  branch [(0, leaf 2589), (1, leaf 2590), (3, leaf 2591), (7, leaf 2592), (15, leaf 2561)],
  branch [(0, leaf 2568), (1, leaf 2569)],
  branch [(0, leaf 2570), (1, leaf 2571)],
  branch [(0, leaf 2562), (1, leaf 2563)],
  branch [(0, leaf 2557), (1, leaf 2558), (3, leaf 2559), (7, leaf 2560), (15, leaf 2561)],
  branch [(0, leaf 2568), (1, leaf 2569)],
  branch [(0, leaf 2562), (1, leaf 2563)],
  branch [(0, leaf 2564), (1, leaf 2565), (3, leaf 2566), (7, leaf 2567), (15, leaf 2561)],
  branch [(0, leaf 2568), (1, leaf 2569)],
  branch [(0, leaf 2572), (1, leaf 2573), (3, leaf 2574), (7, leaf 2575), (15, leaf 2576)],
  branch [(0, leaf 2577), (1, leaf 2578), (3, leaf 2579), (7, leaf 2580), (15, leaf 2581)],
  branch [(0, leaf 2582), (1, leaf 2583), (3, leaf 2584), (7, leaf 2585), (15, leaf 2586)],
  branch [(0, leaf 2823), (1, leaf 2571)],
  branch [(0, leaf 2824), (1, leaf 2563)],
  branch [(0, leaf 2593), (1, leaf 2594)],
  branch [(0, leaf 2587), (1, leaf 2588)],
  branch [(0, leaf 2555), (1, leaf 2556)],
  branch [(0, leaf 2595), (1, leaf 2596), (2, leaf 2597), (3, leaf 2598), (7, leaf 2599), (15, leaf 2561)],
  branch [(0, leaf 2568), (1, leaf 2569)],
  branch [(0, leaf 2570), (1, leaf 2571)],
  branch [(0, leaf 2562), (1, leaf 2563)],
  branch [(0, leaf 2600), (128, leaf 2601), (129, leaf 2602), (131, leaf 2603)],
  branch [(0, leaf 2825), (1, leaf 2797)],
  branch [(0, leaf 2798), (1, leaf 2799)],
  branch [(0, leaf 2800), (1, leaf 2801)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 4 8 (catalog8 i) (roots.getD (i - 1536) (leaf 0))

private theorem checked1536_1540 (i : Nat) (hl : 1536 ≤ i) (hh : i < 1540) :
    checkRoot i = true :=
  checkBlock_sound (start := 1536) (count := 4) rfl i hl hh
private theorem checked1540_1544 (i : Nat) (hl : 1540 ≤ i) (hh : i < 1544) :
    checkRoot i = true :=
  checkBlock_sound (start := 1540) (count := 4) rfl i hl hh
private theorem checked1536_1544 (i : Nat) (hl : 1536 ≤ i) (hh : i < 1544) :
    checkRoot i = true :=
  replay_split checked1536_1540 checked1540_1544 i hl hh
private theorem checked1544_1548 (i : Nat) (hl : 1544 ≤ i) (hh : i < 1548) :
    checkRoot i = true :=
  checkBlock_sound (start := 1544) (count := 4) rfl i hl hh
private theorem checked1548_1552 (i : Nat) (hl : 1548 ≤ i) (hh : i < 1552) :
    checkRoot i = true :=
  checkBlock_sound (start := 1548) (count := 4) rfl i hl hh
private theorem checked1544_1552 (i : Nat) (hl : 1544 ≤ i) (hh : i < 1552) :
    checkRoot i = true :=
  replay_split checked1544_1548 checked1548_1552 i hl hh
private theorem checked1536_1552 (i : Nat) (hl : 1536 ≤ i) (hh : i < 1552) :
    checkRoot i = true :=
  replay_split checked1536_1544 checked1544_1552 i hl hh
private theorem checked1552_1556 (i : Nat) (hl : 1552 ≤ i) (hh : i < 1556) :
    checkRoot i = true :=
  checkBlock_sound (start := 1552) (count := 4) rfl i hl hh
private theorem checked1556_1560 (i : Nat) (hl : 1556 ≤ i) (hh : i < 1560) :
    checkRoot i = true :=
  checkBlock_sound (start := 1556) (count := 4) rfl i hl hh
private theorem checked1552_1560 (i : Nat) (hl : 1552 ≤ i) (hh : i < 1560) :
    checkRoot i = true :=
  replay_split checked1552_1556 checked1556_1560 i hl hh
private theorem checked1560_1564 (i : Nat) (hl : 1560 ≤ i) (hh : i < 1564) :
    checkRoot i = true :=
  checkBlock_sound (start := 1560) (count := 4) rfl i hl hh
private theorem checked1564_1568 (i : Nat) (hl : 1564 ≤ i) (hh : i < 1568) :
    checkRoot i = true :=
  checkBlock_sound (start := 1564) (count := 4) rfl i hl hh
private theorem checked1560_1568 (i : Nat) (hl : 1560 ≤ i) (hh : i < 1568) :
    checkRoot i = true :=
  replay_split checked1560_1564 checked1564_1568 i hl hh
private theorem checked1552_1568 (i : Nat) (hl : 1552 ≤ i) (hh : i < 1568) :
    checkRoot i = true :=
  replay_split checked1552_1560 checked1560_1568 i hl hh
private theorem checked1536_1568 (i : Nat) (hl : 1536 ≤ i) (hh : i < 1568) :
    checkRoot i = true :=
  replay_split checked1536_1552 checked1552_1568 i hl hh
private theorem checked1568_1572 (i : Nat) (hl : 1568 ≤ i) (hh : i < 1572) :
    checkRoot i = true :=
  checkBlock_sound (start := 1568) (count := 4) rfl i hl hh
private theorem checked1572_1576 (i : Nat) (hl : 1572 ≤ i) (hh : i < 1576) :
    checkRoot i = true :=
  checkBlock_sound (start := 1572) (count := 4) rfl i hl hh
private theorem checked1568_1576 (i : Nat) (hl : 1568 ≤ i) (hh : i < 1576) :
    checkRoot i = true :=
  replay_split checked1568_1572 checked1572_1576 i hl hh
private theorem checked1576_1580 (i : Nat) (hl : 1576 ≤ i) (hh : i < 1580) :
    checkRoot i = true :=
  checkBlock_sound (start := 1576) (count := 4) rfl i hl hh
private theorem checked1580_1584 (i : Nat) (hl : 1580 ≤ i) (hh : i < 1584) :
    checkRoot i = true :=
  checkBlock_sound (start := 1580) (count := 4) rfl i hl hh
private theorem checked1576_1584 (i : Nat) (hl : 1576 ≤ i) (hh : i < 1584) :
    checkRoot i = true :=
  replay_split checked1576_1580 checked1580_1584 i hl hh
private theorem checked1568_1584 (i : Nat) (hl : 1568 ≤ i) (hh : i < 1584) :
    checkRoot i = true :=
  replay_split checked1568_1576 checked1576_1584 i hl hh
private theorem checked1584_1588 (i : Nat) (hl : 1584 ≤ i) (hh : i < 1588) :
    checkRoot i = true :=
  checkBlock_sound (start := 1584) (count := 4) rfl i hl hh
private theorem checked1588_1592 (i : Nat) (hl : 1588 ≤ i) (hh : i < 1592) :
    checkRoot i = true :=
  checkBlock_sound (start := 1588) (count := 4) rfl i hl hh
private theorem checked1584_1592 (i : Nat) (hl : 1584 ≤ i) (hh : i < 1592) :
    checkRoot i = true :=
  replay_split checked1584_1588 checked1588_1592 i hl hh
private theorem checked1592_1596 (i : Nat) (hl : 1592 ≤ i) (hh : i < 1596) :
    checkRoot i = true :=
  checkBlock_sound (start := 1592) (count := 4) rfl i hl hh
private theorem checked1596_1600 (i : Nat) (hl : 1596 ≤ i) (hh : i < 1600) :
    checkRoot i = true :=
  checkBlock_sound (start := 1596) (count := 4) rfl i hl hh
private theorem checked1592_1600 (i : Nat) (hl : 1592 ≤ i) (hh : i < 1600) :
    checkRoot i = true :=
  replay_split checked1592_1596 checked1596_1600 i hl hh
private theorem checked1584_1600 (i : Nat) (hl : 1584 ≤ i) (hh : i < 1600) :
    checkRoot i = true :=
  replay_split checked1584_1592 checked1592_1600 i hl hh
private theorem checked1568_1600 (i : Nat) (hl : 1568 ≤ i) (hh : i < 1600) :
    checkRoot i = true :=
  replay_split checked1568_1584 checked1584_1600 i hl hh
private theorem checked1536_1600 (i : Nat) (hl : 1536 ≤ i) (hh : i < 1600) :
    checkRoot i = true :=
  replay_split checked1536_1568 checked1568_1600 i hl hh
private theorem checked1600_1604 (i : Nat) (hl : 1600 ≤ i) (hh : i < 1604) :
    checkRoot i = true :=
  checkBlock_sound (start := 1600) (count := 4) rfl i hl hh
private theorem checked1604_1608 (i : Nat) (hl : 1604 ≤ i) (hh : i < 1608) :
    checkRoot i = true :=
  checkBlock_sound (start := 1604) (count := 4) rfl i hl hh
private theorem checked1600_1608 (i : Nat) (hl : 1600 ≤ i) (hh : i < 1608) :
    checkRoot i = true :=
  replay_split checked1600_1604 checked1604_1608 i hl hh
private theorem checked1608_1612 (i : Nat) (hl : 1608 ≤ i) (hh : i < 1612) :
    checkRoot i = true :=
  checkBlock_sound (start := 1608) (count := 4) rfl i hl hh
private theorem checked1612_1616 (i : Nat) (hl : 1612 ≤ i) (hh : i < 1616) :
    checkRoot i = true :=
  checkBlock_sound (start := 1612) (count := 4) rfl i hl hh
private theorem checked1608_1616 (i : Nat) (hl : 1608 ≤ i) (hh : i < 1616) :
    checkRoot i = true :=
  replay_split checked1608_1612 checked1612_1616 i hl hh
private theorem checked1600_1616 (i : Nat) (hl : 1600 ≤ i) (hh : i < 1616) :
    checkRoot i = true :=
  replay_split checked1600_1608 checked1608_1616 i hl hh
private theorem checked1616_1620 (i : Nat) (hl : 1616 ≤ i) (hh : i < 1620) :
    checkRoot i = true :=
  checkBlock_sound (start := 1616) (count := 4) rfl i hl hh
private theorem checked1620_1624 (i : Nat) (hl : 1620 ≤ i) (hh : i < 1624) :
    checkRoot i = true :=
  checkBlock_sound (start := 1620) (count := 4) rfl i hl hh
private theorem checked1616_1624 (i : Nat) (hl : 1616 ≤ i) (hh : i < 1624) :
    checkRoot i = true :=
  replay_split checked1616_1620 checked1620_1624 i hl hh
private theorem checked1624_1628 (i : Nat) (hl : 1624 ≤ i) (hh : i < 1628) :
    checkRoot i = true :=
  checkBlock_sound (start := 1624) (count := 4) rfl i hl hh
private theorem checked1628_1632 (i : Nat) (hl : 1628 ≤ i) (hh : i < 1632) :
    checkRoot i = true :=
  checkBlock_sound (start := 1628) (count := 4) rfl i hl hh
private theorem checked1624_1632 (i : Nat) (hl : 1624 ≤ i) (hh : i < 1632) :
    checkRoot i = true :=
  replay_split checked1624_1628 checked1628_1632 i hl hh
private theorem checked1616_1632 (i : Nat) (hl : 1616 ≤ i) (hh : i < 1632) :
    checkRoot i = true :=
  replay_split checked1616_1624 checked1624_1632 i hl hh
private theorem checked1600_1632 (i : Nat) (hl : 1600 ≤ i) (hh : i < 1632) :
    checkRoot i = true :=
  replay_split checked1600_1616 checked1616_1632 i hl hh
private theorem checked1632_1636 (i : Nat) (hl : 1632 ≤ i) (hh : i < 1636) :
    checkRoot i = true :=
  checkBlock_sound (start := 1632) (count := 4) rfl i hl hh
private theorem checked1636_1640 (i : Nat) (hl : 1636 ≤ i) (hh : i < 1640) :
    checkRoot i = true :=
  checkBlock_sound (start := 1636) (count := 4) rfl i hl hh
private theorem checked1632_1640 (i : Nat) (hl : 1632 ≤ i) (hh : i < 1640) :
    checkRoot i = true :=
  replay_split checked1632_1636 checked1636_1640 i hl hh
private theorem checked1640_1644 (i : Nat) (hl : 1640 ≤ i) (hh : i < 1644) :
    checkRoot i = true :=
  checkBlock_sound (start := 1640) (count := 4) rfl i hl hh
private theorem checked1644_1648 (i : Nat) (hl : 1644 ≤ i) (hh : i < 1648) :
    checkRoot i = true :=
  checkBlock_sound (start := 1644) (count := 4) rfl i hl hh
private theorem checked1640_1648 (i : Nat) (hl : 1640 ≤ i) (hh : i < 1648) :
    checkRoot i = true :=
  replay_split checked1640_1644 checked1644_1648 i hl hh
private theorem checked1632_1648 (i : Nat) (hl : 1632 ≤ i) (hh : i < 1648) :
    checkRoot i = true :=
  replay_split checked1632_1640 checked1640_1648 i hl hh
private theorem checked1648_1652 (i : Nat) (hl : 1648 ≤ i) (hh : i < 1652) :
    checkRoot i = true :=
  checkBlock_sound (start := 1648) (count := 4) rfl i hl hh
private theorem checked1652_1656 (i : Nat) (hl : 1652 ≤ i) (hh : i < 1656) :
    checkRoot i = true :=
  checkBlock_sound (start := 1652) (count := 4) rfl i hl hh
private theorem checked1648_1656 (i : Nat) (hl : 1648 ≤ i) (hh : i < 1656) :
    checkRoot i = true :=
  replay_split checked1648_1652 checked1652_1656 i hl hh
private theorem checked1656_1660 (i : Nat) (hl : 1656 ≤ i) (hh : i < 1660) :
    checkRoot i = true :=
  checkBlock_sound (start := 1656) (count := 4) rfl i hl hh
private theorem checked1660_1664 (i : Nat) (hl : 1660 ≤ i) (hh : i < 1664) :
    checkRoot i = true :=
  checkBlock_sound (start := 1660) (count := 4) rfl i hl hh
private theorem checked1656_1664 (i : Nat) (hl : 1656 ≤ i) (hh : i < 1664) :
    checkRoot i = true :=
  replay_split checked1656_1660 checked1660_1664 i hl hh
private theorem checked1648_1664 (i : Nat) (hl : 1648 ≤ i) (hh : i < 1664) :
    checkRoot i = true :=
  replay_split checked1648_1656 checked1656_1664 i hl hh
private theorem checked1632_1664 (i : Nat) (hl : 1632 ≤ i) (hh : i < 1664) :
    checkRoot i = true :=
  replay_split checked1632_1648 checked1648_1664 i hl hh
private theorem checked1600_1664 (i : Nat) (hl : 1600 ≤ i) (hh : i < 1664) :
    checkRoot i = true :=
  replay_split checked1600_1632 checked1632_1664 i hl hh
private theorem checked1536_1664 (i : Nat) (hl : 1536 ≤ i) (hh : i < 1664) :
    checkRoot i = true :=
  replay_split checked1536_1600 checked1600_1664 i hl hh

theorem covered (i : Nat) (hl : 1536 ≤ i)
    (hh : i < 1664) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns_checked (YoshidaTen.catalog_bound i) (checked1536_1664 i hl hh)

set_option linter.style.longLine.maxLineLength 107

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots1536
