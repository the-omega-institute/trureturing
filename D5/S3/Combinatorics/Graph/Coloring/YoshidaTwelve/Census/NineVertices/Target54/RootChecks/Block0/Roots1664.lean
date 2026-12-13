/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block0/Roots1664
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block0/Roots1664.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Data

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots1664

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 3014), (1, leaf 2966)],
  branch [(0, leaf 3013), (1, leaf 2964)],
  branch [(0, leaf 3014), (1, leaf 2966)],
  branch [(0, leaf 3015), (1, leaf 2968)],
  branch [(0, leaf 3011), (1, leaf 2960)],
  branch [(0, leaf 3014), (1, leaf 2966)],
  branch [(0, leaf 3016), (1, leaf 2968)],
  branch [(0, leaf 3017), (1, leaf 2970)],
  branch [(0, leaf 3018), (1, leaf 2972)],
  branch [(0, leaf 3012), (1, leaf 2962)],
  branch [(0, leaf 3013), (1, leaf 2964)],
  branch [(0, leaf 3014), (1, leaf 2966)],
  branch [(0, leaf 3019), (128, leaf 3020), (129, leaf 3021), (131, leaf 3022)],
  branch [(0, leaf 2744), (1, leaf 2745)],
  branch [(0, leaf 2746), (1, leaf 2747)],
  branch [(0, leaf 2748), (1, leaf 2749), (3, leaf 2750), (7, leaf 2751), (15, leaf 2752)],
  branch [(0, leaf 2734), (1, leaf 3023), (3, leaf 3024), (7, leaf 3025), (15, leaf 2738)],
  branch [(0, leaf 2628), (1, leaf 2629)],
  branch [(0, leaf 2744), (1, leaf 2745)],
  branch [(0, leaf 2746), (1, leaf 2747)],
  branch [(0, leaf 2763), (1, leaf 2764), (2, leaf 2765), (3, leaf 2766), (7, leaf 2767), (15, leaf 2752)],
  branch [(0, leaf 2768), (128, branch [(0, leaf 1156), (1, leaf 1158)]), (129, leaf 2769), (130, leaf 2770), (131, leaf 2771), (132, leaf 2772), (135, leaf 2773), (136, leaf 2774), (144, leaf 2775), (160, leaf 2776), (192, leaf 2777)],
  branch [(0, leaf 3026), (1, leaf 3027)],
  branch [(0, leaf 3028), (1, leaf 3029)],
  branch [(0, leaf 3030), (1, leaf 3031)],
  branch [(0, leaf 2971), (1, leaf 2925)],
  branch [(0, leaf 3026), (1, leaf 3027)],
  branch [(0, leaf 3028), (1, leaf 3029)],
  branch [(0, leaf 3030), (1, leaf 3031)],
  branch [(0, leaf 3032), (128, leaf 2974)],
  branch [(0, leaf 3033), (1, leaf 3034)],
  branch [(0, leaf 3035), (1, leaf 2914)],
  branch [(0, leaf 3036), (1, leaf 2916)],
  branch [(0, leaf 3037), (1, leaf 2918)],
  branch [(0, leaf 3038), (1, leaf 2907)],
  branch [(0, leaf 3018), (1, leaf 2925)],
  branch [(0, leaf 3033), (1, leaf 3034)],
  branch [(0, leaf 3035), (1, leaf 2914)],
  branch [(0, leaf 3036), (1, leaf 2916)],
  branch [(0, leaf 3037), (1, leaf 2918)],
  branch [(0, leaf 3038), (1, leaf 2907)],
  branch [(0, leaf 3039), (128, leaf 2927)],
  branch [(0, leaf 2937), (1, leaf 2938), (3, leaf 2939), (7, leaf 3040), (15, leaf 2651)],
  branch [(0, leaf 2941), (1, leaf 2942)],
  branch [(0, leaf 2954), (1, leaf 2686)],
  branch [(0, leaf 2941), (1, leaf 2942)],
  branch [(0, leaf 2971), (1, leaf 2925)],
  branch [(0, leaf 3041), (1, leaf 3042), (3, leaf 3043), (7, leaf 3044), (15, leaf 3045)],
  branch [(0, leaf 3046), (1, leaf 3047), (3, leaf 3048)],
  branch [(0, leaf 3049), (1, leaf 3050), (3, leaf 3051), (7, leaf 3052), (15, leaf 3053)],
  branch [(0, leaf 3054), (1, leaf 3055)],
  branch [(0, leaf 3056), (1, leaf 3057), (3, leaf 3058), (7, leaf 3059), (15, leaf 3060)],
  branch [(0, leaf 3061), (1, leaf 3062)],
  branch [(0, leaf 3063), (1, leaf 3064), (3, leaf 3065), (7, leaf 3066), (15, leaf 3045)],
  branch [(0, leaf 3067), (1, leaf 3068)],
  branch [(0, leaf 3041), (1, leaf 3042), (3, leaf 3043), (7, leaf 3044), (15, leaf 3045)],
  branch [(0, leaf 3069), (1, leaf 3068)],
  branch [(0, leaf 3046), (1, leaf 3047), (3, leaf 3048)],
  branch [(0, leaf 3049), (1, leaf 3050), (3, leaf 3051), (7, leaf 3052), (15, leaf 3053)],
  branch [(0, leaf 3056), (1, leaf 3057), (3, leaf 3058), (7, leaf 3059), (15, leaf 3060)],
  branch [(0, leaf 3070), (1, leaf 3071)],
  branch [(0, leaf 3072), (1, leaf 3062)],
  branch [(0, leaf 3073), (1, leaf 3074), (3, leaf 3075), (7, leaf 3076), (15, leaf 3045)],
  branch [(0, leaf 3067), (1, leaf 3068)],
  branch [(0, leaf 3041), (1, leaf 3042), (3, leaf 3043), (7, leaf 3044), (15, leaf 3045)],
  branch [(0, leaf 3046), (1, leaf 3047), (3, leaf 3048)],
  branch [(0, leaf 3077), (1, leaf 3078)],
  branch [(0, leaf 3072), (1, leaf 3062)],
  branch [(0, leaf 3079), (1, leaf 3080), (2, leaf 3081), (3, leaf 3082), (7, leaf 3083), (15, leaf 3045)],
  branch [(0, leaf 3084), (128, leaf 3085), (129, leaf 3086), (131, leaf 3087), (135, leaf 3088), (143, leaf 3089)],
  branch [(0, leaf 3090), (1, leaf 3091)],
  branch [(0, leaf 3092), (1, leaf 3093), (3, leaf 3094)],
  branch [(0, leaf 3095), (1, leaf 3096)],
  branch [(0, leaf 3097), (1, leaf 3091)],
  branch [(0, leaf 3098), (1, leaf 3099), (3, leaf 3100)],
  branch [(0, leaf 3101), (1, leaf 3102)],
  branch [(0, leaf 3103), (1, leaf 3091)],
  branch [(0, leaf 3101), (1, leaf 3102)],
  branch [(0, leaf 3090), (1, leaf 3091)],
  branch [(0, leaf 3104), (1, leaf 3105)],
  branch [(0, leaf 3106), (1, leaf 3107), (3, leaf 3100)],
  branch [(0, leaf 3092), (1, leaf 3093), (3, leaf 3094)],
  branch [(0, leaf 3108), (1, leaf 3109)],
  branch [(0, leaf 3108), (1, leaf 3110), (3, leaf 3111)],
  branch [(0, leaf 3106), (1, leaf 3107), (3, leaf 3100)],
  branch [(0, leaf 3112), (1, leaf 3113), (3, leaf 3094)],
  branch [(0, leaf 3114), (1, leaf 3115)],
  branch [(0, leaf 3116), (1, leaf 3096)],
  branch [(0, leaf 3117), (1, leaf 3091)],
  branch [(0, leaf 3095), (1, leaf 3096)],
  branch [(0, leaf 3118), (1, leaf 3102)],
  branch [(0, leaf 3097), (1, leaf 3091)],
  branch [(0, leaf 3098), (1, leaf 3099), (3, leaf 3100)],
  branch [(0, leaf 3101), (1, leaf 3102)],
  branch [(0, leaf 3103), (1, leaf 3091)],
  branch [(0, leaf 3119), (1, leaf 3105)],
  branch [(0, leaf 3101), (1, leaf 3102)],
  branch [(0, leaf 3090), (1, leaf 3091)],
  branch [(0, leaf 3120), (1, leaf 3121), (3, leaf 3100)],
  branch [(0, leaf 3092), (1, leaf 3093), (3, leaf 3094)],
  branch [(0, leaf 3108), (1, leaf 3109)],
  branch [(0, leaf 3122), (1, leaf 3123)],
  branch [(0, leaf 3124), (1, leaf 3115)],
  branch [(0, leaf 3116), (1, leaf 3096)],
  branch [(0, leaf 3125), (1, leaf 3102)],
  branch [(0, leaf 3117), (1, leaf 3091)],
  branch [(0, leaf 3095), (1, leaf 3096)],
  branch [(0, leaf 3097), (1, leaf 3091)],
  branch [(0, leaf 3098), (1, leaf 3099), (3, leaf 3100)],
  branch [(0, leaf 3101), (1, leaf 3102)],
  branch [(0, leaf 3103), (1, leaf 3091)],
  branch [(0, leaf 3126), (1, leaf 3127)],
  branch [(0, leaf 3124), (1, leaf 3115)],
  branch [(0, leaf 3116), (1, leaf 3096)],
  branch [(0, leaf 3117), (1, leaf 3091)],
  branch [(0, leaf 3128), (128, leaf 3129), (129, leaf 3130), (131, leaf 3131), (135, leaf 3132)],
  branch [(0, leaf 3133), (1, leaf 3134), (3, leaf 3135), (7, leaf 3136), (15, leaf 3137)],
  branch [(0, leaf 3138), (1, leaf 3139), (3, leaf 3140), (7, leaf 3141), (15, leaf 3142)],
  branch [(0, leaf 3138), (1, leaf 3139), (3, leaf 3140), (7, leaf 3141), (15, leaf 3142)],
  branch [(0, leaf 3143), (1, leaf 3144)],
  branch [(0, leaf 3143), (1, leaf 3145), (3, leaf 3146), (7, leaf 3147), (15, leaf 3148)],
  branch [(0, leaf 3149), (1, leaf 3150)],
  branch [(0, leaf 3151), (1, leaf 3152)],
  branch [(0, leaf 3153), (1, leaf 3154), (3, leaf 3155), (7, leaf 3156), (15, leaf 3137)],
  branch [(0, leaf 3157), (1, leaf 3158)],
  branch [(0, leaf 3159), (1, leaf 3150)],
  branch [(0, leaf 3133), (1, leaf 3134), (3, leaf 3135), (7, leaf 3136), (15, leaf 3137)],
  branch [(0, leaf 3160), (1, leaf 3158)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 4 8 (catalog8 i) (roots.getD (i - 1664) (leaf 0))

private theorem checked1664_1668 (i : Nat) (hl : 1664 ≤ i) (hh : i < 1668) :
    checkRoot i = true :=
  checkBlock_sound (start := 1664) (count := 4) rfl i hl hh
private theorem checked1668_1672 (i : Nat) (hl : 1668 ≤ i) (hh : i < 1672) :
    checkRoot i = true :=
  checkBlock_sound (start := 1668) (count := 4) rfl i hl hh
private theorem checked1664_1672 (i : Nat) (hl : 1664 ≤ i) (hh : i < 1672) :
    checkRoot i = true :=
  replay_split checked1664_1668 checked1668_1672 i hl hh
private theorem checked1672_1676 (i : Nat) (hl : 1672 ≤ i) (hh : i < 1676) :
    checkRoot i = true :=
  checkBlock_sound (start := 1672) (count := 4) rfl i hl hh
private theorem checked1676_1680 (i : Nat) (hl : 1676 ≤ i) (hh : i < 1680) :
    checkRoot i = true :=
  checkBlock_sound (start := 1676) (count := 4) rfl i hl hh
private theorem checked1672_1680 (i : Nat) (hl : 1672 ≤ i) (hh : i < 1680) :
    checkRoot i = true :=
  replay_split checked1672_1676 checked1676_1680 i hl hh
private theorem checked1664_1680 (i : Nat) (hl : 1664 ≤ i) (hh : i < 1680) :
    checkRoot i = true :=
  replay_split checked1664_1672 checked1672_1680 i hl hh
private theorem checked1680_1684 (i : Nat) (hl : 1680 ≤ i) (hh : i < 1684) :
    checkRoot i = true :=
  checkBlock_sound (start := 1680) (count := 4) rfl i hl hh
private theorem checked1684_1688 (i : Nat) (hl : 1684 ≤ i) (hh : i < 1688) :
    checkRoot i = true :=
  checkBlock_sound (start := 1684) (count := 4) rfl i hl hh
private theorem checked1680_1688 (i : Nat) (hl : 1680 ≤ i) (hh : i < 1688) :
    checkRoot i = true :=
  replay_split checked1680_1684 checked1684_1688 i hl hh
private theorem checked1688_1692 (i : Nat) (hl : 1688 ≤ i) (hh : i < 1692) :
    checkRoot i = true :=
  checkBlock_sound (start := 1688) (count := 4) rfl i hl hh
private theorem checked1692_1696 (i : Nat) (hl : 1692 ≤ i) (hh : i < 1696) :
    checkRoot i = true :=
  checkBlock_sound (start := 1692) (count := 4) rfl i hl hh
private theorem checked1688_1696 (i : Nat) (hl : 1688 ≤ i) (hh : i < 1696) :
    checkRoot i = true :=
  replay_split checked1688_1692 checked1692_1696 i hl hh
private theorem checked1680_1696 (i : Nat) (hl : 1680 ≤ i) (hh : i < 1696) :
    checkRoot i = true :=
  replay_split checked1680_1688 checked1688_1696 i hl hh
private theorem checked1664_1696 (i : Nat) (hl : 1664 ≤ i) (hh : i < 1696) :
    checkRoot i = true :=
  replay_split checked1664_1680 checked1680_1696 i hl hh
private theorem checked1696_1700 (i : Nat) (hl : 1696 ≤ i) (hh : i < 1700) :
    checkRoot i = true :=
  checkBlock_sound (start := 1696) (count := 4) rfl i hl hh
private theorem checked1700_1704 (i : Nat) (hl : 1700 ≤ i) (hh : i < 1704) :
    checkRoot i = true :=
  checkBlock_sound (start := 1700) (count := 4) rfl i hl hh
private theorem checked1696_1704 (i : Nat) (hl : 1696 ≤ i) (hh : i < 1704) :
    checkRoot i = true :=
  replay_split checked1696_1700 checked1700_1704 i hl hh
private theorem checked1704_1708 (i : Nat) (hl : 1704 ≤ i) (hh : i < 1708) :
    checkRoot i = true :=
  checkBlock_sound (start := 1704) (count := 4) rfl i hl hh
private theorem checked1708_1712 (i : Nat) (hl : 1708 ≤ i) (hh : i < 1712) :
    checkRoot i = true :=
  checkBlock_sound (start := 1708) (count := 4) rfl i hl hh
private theorem checked1704_1712 (i : Nat) (hl : 1704 ≤ i) (hh : i < 1712) :
    checkRoot i = true :=
  replay_split checked1704_1708 checked1708_1712 i hl hh
private theorem checked1696_1712 (i : Nat) (hl : 1696 ≤ i) (hh : i < 1712) :
    checkRoot i = true :=
  replay_split checked1696_1704 checked1704_1712 i hl hh
private theorem checked1712_1716 (i : Nat) (hl : 1712 ≤ i) (hh : i < 1716) :
    checkRoot i = true :=
  checkBlock_sound (start := 1712) (count := 4) rfl i hl hh
private theorem checked1716_1720 (i : Nat) (hl : 1716 ≤ i) (hh : i < 1720) :
    checkRoot i = true :=
  checkBlock_sound (start := 1716) (count := 4) rfl i hl hh
private theorem checked1712_1720 (i : Nat) (hl : 1712 ≤ i) (hh : i < 1720) :
    checkRoot i = true :=
  replay_split checked1712_1716 checked1716_1720 i hl hh
private theorem checked1720_1724 (i : Nat) (hl : 1720 ≤ i) (hh : i < 1724) :
    checkRoot i = true :=
  checkBlock_sound (start := 1720) (count := 4) rfl i hl hh
private theorem checked1724_1728 (i : Nat) (hl : 1724 ≤ i) (hh : i < 1728) :
    checkRoot i = true :=
  checkBlock_sound (start := 1724) (count := 4) rfl i hl hh
private theorem checked1720_1728 (i : Nat) (hl : 1720 ≤ i) (hh : i < 1728) :
    checkRoot i = true :=
  replay_split checked1720_1724 checked1724_1728 i hl hh
private theorem checked1712_1728 (i : Nat) (hl : 1712 ≤ i) (hh : i < 1728) :
    checkRoot i = true :=
  replay_split checked1712_1720 checked1720_1728 i hl hh
private theorem checked1696_1728 (i : Nat) (hl : 1696 ≤ i) (hh : i < 1728) :
    checkRoot i = true :=
  replay_split checked1696_1712 checked1712_1728 i hl hh
private theorem checked1664_1728 (i : Nat) (hl : 1664 ≤ i) (hh : i < 1728) :
    checkRoot i = true :=
  replay_split checked1664_1696 checked1696_1728 i hl hh
private theorem checked1728_1732 (i : Nat) (hl : 1728 ≤ i) (hh : i < 1732) :
    checkRoot i = true :=
  checkBlock_sound (start := 1728) (count := 4) rfl i hl hh
private theorem checked1732_1736 (i : Nat) (hl : 1732 ≤ i) (hh : i < 1736) :
    checkRoot i = true :=
  checkBlock_sound (start := 1732) (count := 4) rfl i hl hh
private theorem checked1728_1736 (i : Nat) (hl : 1728 ≤ i) (hh : i < 1736) :
    checkRoot i = true :=
  replay_split checked1728_1732 checked1732_1736 i hl hh
private theorem checked1736_1740 (i : Nat) (hl : 1736 ≤ i) (hh : i < 1740) :
    checkRoot i = true :=
  checkBlock_sound (start := 1736) (count := 4) rfl i hl hh
private theorem checked1740_1744 (i : Nat) (hl : 1740 ≤ i) (hh : i < 1744) :
    checkRoot i = true :=
  checkBlock_sound (start := 1740) (count := 4) rfl i hl hh
private theorem checked1736_1744 (i : Nat) (hl : 1736 ≤ i) (hh : i < 1744) :
    checkRoot i = true :=
  replay_split checked1736_1740 checked1740_1744 i hl hh
private theorem checked1728_1744 (i : Nat) (hl : 1728 ≤ i) (hh : i < 1744) :
    checkRoot i = true :=
  replay_split checked1728_1736 checked1736_1744 i hl hh
private theorem checked1744_1748 (i : Nat) (hl : 1744 ≤ i) (hh : i < 1748) :
    checkRoot i = true :=
  checkBlock_sound (start := 1744) (count := 4) rfl i hl hh
private theorem checked1748_1752 (i : Nat) (hl : 1748 ≤ i) (hh : i < 1752) :
    checkRoot i = true :=
  checkBlock_sound (start := 1748) (count := 4) rfl i hl hh
private theorem checked1744_1752 (i : Nat) (hl : 1744 ≤ i) (hh : i < 1752) :
    checkRoot i = true :=
  replay_split checked1744_1748 checked1748_1752 i hl hh
private theorem checked1752_1756 (i : Nat) (hl : 1752 ≤ i) (hh : i < 1756) :
    checkRoot i = true :=
  checkBlock_sound (start := 1752) (count := 4) rfl i hl hh
private theorem checked1756_1760 (i : Nat) (hl : 1756 ≤ i) (hh : i < 1760) :
    checkRoot i = true :=
  checkBlock_sound (start := 1756) (count := 4) rfl i hl hh
private theorem checked1752_1760 (i : Nat) (hl : 1752 ≤ i) (hh : i < 1760) :
    checkRoot i = true :=
  replay_split checked1752_1756 checked1756_1760 i hl hh
private theorem checked1744_1760 (i : Nat) (hl : 1744 ≤ i) (hh : i < 1760) :
    checkRoot i = true :=
  replay_split checked1744_1752 checked1752_1760 i hl hh
private theorem checked1728_1760 (i : Nat) (hl : 1728 ≤ i) (hh : i < 1760) :
    checkRoot i = true :=
  replay_split checked1728_1744 checked1744_1760 i hl hh
private theorem checked1760_1764 (i : Nat) (hl : 1760 ≤ i) (hh : i < 1764) :
    checkRoot i = true :=
  checkBlock_sound (start := 1760) (count := 4) rfl i hl hh
private theorem checked1764_1768 (i : Nat) (hl : 1764 ≤ i) (hh : i < 1768) :
    checkRoot i = true :=
  checkBlock_sound (start := 1764) (count := 4) rfl i hl hh
private theorem checked1760_1768 (i : Nat) (hl : 1760 ≤ i) (hh : i < 1768) :
    checkRoot i = true :=
  replay_split checked1760_1764 checked1764_1768 i hl hh
private theorem checked1768_1772 (i : Nat) (hl : 1768 ≤ i) (hh : i < 1772) :
    checkRoot i = true :=
  checkBlock_sound (start := 1768) (count := 4) rfl i hl hh
private theorem checked1772_1776 (i : Nat) (hl : 1772 ≤ i) (hh : i < 1776) :
    checkRoot i = true :=
  checkBlock_sound (start := 1772) (count := 4) rfl i hl hh
private theorem checked1768_1776 (i : Nat) (hl : 1768 ≤ i) (hh : i < 1776) :
    checkRoot i = true :=
  replay_split checked1768_1772 checked1772_1776 i hl hh
private theorem checked1760_1776 (i : Nat) (hl : 1760 ≤ i) (hh : i < 1776) :
    checkRoot i = true :=
  replay_split checked1760_1768 checked1768_1776 i hl hh
private theorem checked1776_1780 (i : Nat) (hl : 1776 ≤ i) (hh : i < 1780) :
    checkRoot i = true :=
  checkBlock_sound (start := 1776) (count := 4) rfl i hl hh
private theorem checked1780_1784 (i : Nat) (hl : 1780 ≤ i) (hh : i < 1784) :
    checkRoot i = true :=
  checkBlock_sound (start := 1780) (count := 4) rfl i hl hh
private theorem checked1776_1784 (i : Nat) (hl : 1776 ≤ i) (hh : i < 1784) :
    checkRoot i = true :=
  replay_split checked1776_1780 checked1780_1784 i hl hh
private theorem checked1784_1788 (i : Nat) (hl : 1784 ≤ i) (hh : i < 1788) :
    checkRoot i = true :=
  checkBlock_sound (start := 1784) (count := 4) rfl i hl hh
private theorem checked1788_1792 (i : Nat) (hl : 1788 ≤ i) (hh : i < 1792) :
    checkRoot i = true :=
  checkBlock_sound (start := 1788) (count := 4) rfl i hl hh
private theorem checked1784_1792 (i : Nat) (hl : 1784 ≤ i) (hh : i < 1792) :
    checkRoot i = true :=
  replay_split checked1784_1788 checked1788_1792 i hl hh
private theorem checked1776_1792 (i : Nat) (hl : 1776 ≤ i) (hh : i < 1792) :
    checkRoot i = true :=
  replay_split checked1776_1784 checked1784_1792 i hl hh
private theorem checked1760_1792 (i : Nat) (hl : 1760 ≤ i) (hh : i < 1792) :
    checkRoot i = true :=
  replay_split checked1760_1776 checked1776_1792 i hl hh
private theorem checked1728_1792 (i : Nat) (hl : 1728 ≤ i) (hh : i < 1792) :
    checkRoot i = true :=
  replay_split checked1728_1760 checked1760_1792 i hl hh
private theorem checked1664_1792 (i : Nat) (hl : 1664 ≤ i) (hh : i < 1792) :
    checkRoot i = true :=
  replay_split checked1664_1728 checked1728_1792 i hl hh

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 1664 ≤ i)
    (hh : i < 1792) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked1664_1792 i hl hh)

set_option linter.style.longLine.maxLineLength 236

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots1664
