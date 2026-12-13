/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block0/Roots1536
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block0/Roots1536.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Data

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots1536

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 2873), (1, leaf 2874), (3, leaf 2875), (7, leaf 2876), (15, leaf 2877)],
  branch [(0, leaf 2878), (1, leaf 2879)],
  branch [(0, leaf 2880), (1, leaf 2881)],
  branch [(0, leaf 2882), (1, leaf 2883), (3, leaf 2884), (7, leaf 2885), (15, leaf 2877)],
  branch [(0, leaf 2886), (1, leaf 2887)],
  branch [(0, leaf 2888), (1, leaf 2887)],
  branch [(0, leaf 2889), (1, leaf 2890)],
  branch [(0, leaf 2871), (1, leaf 2872)],
  branch [(0, leaf 2891), (1, leaf 2892), (3, leaf 2893), (7, leaf 2894), (15, leaf 2877)],
  branch [(0, leaf 2878), (1, leaf 2879)],
  branch [(0, leaf 2882), (1, leaf 2883), (3, leaf 2884), (7, leaf 2885), (15, leaf 2877)],
  branch [(0, leaf 2895), (1, leaf 2879)],
  branch [(0, leaf 2858), (1, leaf 2896)],
  branch [(0, leaf 2871), (1, leaf 2872)],
  branch [(0, leaf 2897), (1, leaf 2898), (2, leaf 2899), (3, leaf 2900), (7, leaf 2901), (15, leaf 2877)],
  branch [(0, leaf 2902), (128, leaf 2903), (129, leaf 2904), (131, leaf 2905)],
  branch [(0, leaf 2906), (1, leaf 2907)],
  branch [(0, leaf 2908), (1, leaf 2907)],
  branch [(0, leaf 2909), (1, leaf 2907)],
  branch [(0, leaf 2910), (1, leaf 2907)],
  branch [(0, leaf 2911), (1, leaf 2912)],
  branch [(0, leaf 2913), (1, leaf 2914)],
  branch [(0, leaf 2915), (1, leaf 2916)],
  branch [(0, leaf 2917), (1, leaf 2918)],
  branch [(0, leaf 2906), (1, leaf 2907)],
  branch [(0, leaf 2919), (1, leaf 2914)],
  branch [(0, leaf 2915), (1, leaf 2916)],
  branch [(0, leaf 2917), (1, leaf 2918)],
  branch [(0, leaf 2906), (1, leaf 2907)],
  branch [(0, leaf 2920), (1, leaf 2916)],
  branch [(0, leaf 2908), (1, leaf 2907)],
  branch [(0, leaf 2921), (1, leaf 2922)],
  branch [(0, leaf 2923), (1, leaf 2918)],
  branch [(0, leaf 2909), (1, leaf 2907)],
  branch [(0, leaf 2910), (1, leaf 2907)],
  branch [(0, leaf 2924), (1, leaf 2925)],
  branch [(0, leaf 2911), (1, leaf 2912)],
  branch [(0, leaf 2913), (1, leaf 2914)],
  branch [(0, leaf 2915), (1, leaf 2916)],
  branch [(0, leaf 2917), (1, leaf 2918)],
  branch [(0, leaf 2906), (1, leaf 2907)],
  branch [(0, leaf 2926), (128, leaf 2927)],
  branch [(0, leaf 2928), (1, leaf 2929), (3, leaf 2930), (7, leaf 2931), (15, leaf 2932)],
  branch [(0, leaf 2933), (1, leaf 2934)],
  branch [(0, leaf 2935), (1, leaf 2678)],
  branch [(0, leaf 2936), (1, leaf 2646)],
  branch [(0, leaf 2937), (1, leaf 2938), (3, leaf 2939), (7, leaf 2940), (15, leaf 2651)],
  branch [(0, leaf 2941), (1, leaf 2942)],
  branch [(0, leaf 2943), (1, leaf 2660)],
  branch [(0, leaf 2944), (1, leaf 2934)],
  branch [(0, leaf 2945), (1, leaf 2946), (3, leaf 2947), (7, leaf 2948), (15, leaf 2651)],
  branch [(0, leaf 2941), (1, leaf 2942)],
  branch [(0, leaf 2949), (1, leaf 2950), (3, leaf 2951), (7, leaf 2952), (15, leaf 2953)],
  branch [(0, leaf 2928), (1, leaf 2929), (3, leaf 2930), (7, leaf 2931), (15, leaf 2932)],
  branch [(0, leaf 2933), (1, leaf 2934)],
  branch [(0, leaf 2954), (1, leaf 2686)],
  branch [(0, leaf 2935), (1, leaf 2678)],
  branch [(0, leaf 2936), (1, leaf 2646)],
  branch [(0, leaf 2955), (1, leaf 2688), (2, leaf 2689), (3, leaf 2690), (7, leaf 2956), (15, leaf 2651)],
  branch [(0, leaf 2941), (1, leaf 2942)],
  branch [(0, leaf 2943), (1, leaf 2660)],
  branch [(0, leaf 2944), (1, leaf 2934)],
  branch [(0, leaf 2957), (128, leaf 2958), (129, leaf 2694), (131, leaf 2821)],
  branch [(0, leaf 2959), (1, leaf 2960)],
  branch [(0, leaf 2959), (1, leaf 2960)],
  branch [(0, leaf 2959), (1, leaf 2960)],
  branch [(0, leaf 2961), (1, leaf 2962)],
  branch [(0, leaf 2963), (1, leaf 2964)],
  branch [(0, leaf 2965), (1, leaf 2966)],
  branch [(0, leaf 2967), (1, leaf 2968)],
  branch [(0, leaf 2959), (1, leaf 2960)],
  branch [(0, leaf 2965), (1, leaf 2966)],
  branch [(0, leaf 2967), (1, leaf 2968)],
  branch [(0, leaf 2959), (1, leaf 2960)],
  branch [(0, leaf 2965), (1, leaf 2966)],
  branch [(0, leaf 2959), (1, leaf 2960)],
  branch [(0, leaf 2969), (1, leaf 2970)],
  branch [(0, leaf 2967), (1, leaf 2968)],
  branch [(0, leaf 2959), (1, leaf 2960)],
  branch [(0, leaf 2971), (1, leaf 2972)],
  branch [(0, leaf 2961), (1, leaf 2962)],
  branch [(0, leaf 2963), (1, leaf 2964)],
  branch [(0, leaf 2965), (1, leaf 2966)],
  branch [(0, leaf 2967), (1, leaf 2968)],
  branch [(0, leaf 2959), (1, leaf 2960)],
  branch [(0, leaf 2973), (128, leaf 2974)],
  branch [(0, leaf 2975), (1, leaf 2976)],
  branch [(0, leaf 2977), (1, leaf 2699)],
  branch [(0, leaf 2978), (1, leaf 2710)],
  branch [(0, leaf 2979), (1, leaf 2719)],
  branch [(0, leaf 2980), (1, leaf 2703)],
  branch [(0, leaf 2975), (1, leaf 2976)],
  branch [(0, leaf 2975), (1, leaf 2976)],
  branch [(0, leaf 2977), (1, leaf 2699)],
  branch [(0, leaf 2978), (1, leaf 2710)],
  branch [(0, leaf 2971), (1, leaf 2722)],
  branch [(0, leaf 2979), (1, leaf 2719)],
  branch [(0, leaf 2980), (1, leaf 2703)],
  branch [(0, leaf 2975), (1, leaf 2976)],
  branch [(0, leaf 2981), (128, leaf 2982)],
  branch [(0, leaf 2983), (1, leaf 2652)],
  branch [(0, leaf 2984), (1, leaf 2678)],
  branch [(0, leaf 2985), (1, leaf 2646)],
  branch [(0, leaf 2680), (1, leaf 2986), (3, leaf 2987), (7, leaf 2683), (15, leaf 2651)],
  branch [(0, leaf 2988), (1, leaf 2658)],
  branch [(0, leaf 2989), (1, leaf 2660)],
  branch [(0, leaf 2983), (1, leaf 2652)],
  branch [(0, leaf 2990), (1, leaf 2991), (3, leaf 2992), (7, leaf 2993), (15, leaf 2651)],
  branch [(0, leaf 2988), (1, leaf 2658)],
  branch [(0, leaf 2983), (1, leaf 2652)],
  branch [(0, leaf 2653), (1, leaf 2994), (3, leaf 2995), (7, leaf 2996), (15, leaf 2651)],
  branch [(0, leaf 2988), (1, leaf 2658)],
  branch [(0, leaf 2662), (1, leaf 2997), (3, leaf 2998), (7, leaf 2999), (15, leaf 2666)],
  branch [(0, leaf 3000), (1, leaf 3001), (3, leaf 3002), (7, leaf 3003), (15, leaf 2671)],
  branch [(0, leaf 3004), (1, leaf 3005), (3, leaf 2674), (7, leaf 2675), (15, leaf 2676)],
  branch [(0, leaf 3006), (1, leaf 2660)],
  branch [(0, leaf 3007), (1, leaf 2652)],
  branch [(0, leaf 3008), (1, leaf 2686)],
  branch [(0, leaf 2984), (1, leaf 2678)],
  branch [(0, leaf 2985), (1, leaf 2646)],
  branch [(0, leaf 3009), (1, leaf 2688), (2, leaf 2689), (3, leaf 2690), (7, leaf 2691), (15, leaf 2651)],
  branch [(0, leaf 2988), (1, leaf 2658)],
  branch [(0, leaf 2989), (1, leaf 2660)],
  branch [(0, leaf 2983), (1, leaf 2652)],
  branch [(0, leaf 3010), (128, leaf 2693), (129, leaf 2694), (131, leaf 2905)],
  branch [(0, leaf 3011), (1, leaf 2960)],
  branch [(0, leaf 3012), (1, leaf 2962)],
  branch [(0, leaf 3013), (1, leaf 2964)]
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

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 1536 ≤ i)
    (hh : i < 1664) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked1536_1664 i hl hh)

set_option linter.style.longLine.maxLineLength 107

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots1536
