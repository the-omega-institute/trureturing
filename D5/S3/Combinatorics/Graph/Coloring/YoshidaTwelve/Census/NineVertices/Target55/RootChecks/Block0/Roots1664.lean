/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block0/Roots1664
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block0/Roots1664.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots1664

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 2802), (1, leaf 2803)],
  branch [(0, leaf 2800), (1, leaf 2801)],
  branch [(0, leaf 2802), (1, leaf 2803)],
  branch [(0, leaf 2804), (1, leaf 2805)],
  branch [(0, leaf 2825), (1, leaf 2797)],
  branch [(0, leaf 2802), (1, leaf 2803)],
  branch [(0, leaf 2804), (1, leaf 2805)],
  branch [(0, leaf 2806), (1, leaf 2807)],
  branch [(0, leaf 2764), (1, leaf 2808)],
  branch [(0, leaf 2798), (1, leaf 2799)],
  branch [(0, leaf 2800), (1, leaf 2801)],
  branch [(0, leaf 2802), (1, leaf 2803)],
  branch [(0, leaf 2809), (128, leaf 2826), (129, leaf 2811), (131, leaf 2812)],
  branch [(0, leaf 2634), (1, leaf 2635)],
  branch [(0, leaf 2636), (1, leaf 2637)],
  branch [(0, leaf 2827), (1, leaf 2639), (3, leaf 2640), (7, leaf 2641), (15, leaf 2642)],
  branch [(0, leaf 2624), (1, leaf 2828), (3, leaf 2829), (7, leaf 2830), (15, leaf 2628)],
  branch [(0, leaf 2653), (1, leaf 2654)],
  branch [(0, leaf 2634), (1, leaf 2635)],
  branch [(0, leaf 2636), (1, leaf 2637)],
  branch [(0, leaf 2831), (1, leaf 2656), (2, leaf 2657), (3, leaf 2658), (7, leaf 2659), (15, leaf 2642)],
  branch [(0, leaf 2660), (128, branch [(0, leaf 1216), (1, leaf 1217)]), (129, leaf 2661), (130, leaf 2662), (131, leaf 2663), (132, leaf 2664), (135, leaf 2832), (136, leaf 2666), (144, leaf 2667), (160, leaf 2668), (192, leaf 2669)],
  branch [(0, leaf 2833), (1, leaf 2819)],
  branch [(0, leaf 2834), (1, leaf 2835)],
  branch [(0, leaf 2815), (1, leaf 2836)],
  branch [(0, leaf 2764), (1, leaf 2819)],
  branch [(0, leaf 2833), (1, leaf 2819)],
  branch [(0, leaf 2834), (1, leaf 2835)],
  branch [(0, leaf 2815), (1, leaf 2836)],
  branch [(0, leaf 2837), (128, leaf 2838), (129, leaf 2819)],
  branch [(0, leaf 2754), (1, leaf 2755)],
  branch [(0, leaf 2756), (1, leaf 2757)],
  branch [(0, leaf 2758), (1, leaf 2759)],
  branch [(0, leaf 2760), (1, leaf 2761)],
  branch [(0, leaf 2609), (1, leaf 2752)],
  branch [(0, leaf 2764), (1, leaf 2765)],
  branch [(0, leaf 2754), (1, leaf 2755)],
  branch [(0, leaf 2756), (1, leaf 2757)],
  branch [(0, leaf 2758), (1, leaf 2759)],
  branch [(0, leaf 2760), (1, leaf 2761)],
  branch [(0, leaf 2609), (1, leaf 2752)],
  branch [(0, leaf 2766), (128, leaf 2767), (129, leaf 2768), (131, leaf 2839)],
  branch [(0, leaf 2777), (1, leaf 2590), (3, leaf 2591), (7, leaf 2840), (15, leaf 2561)],
  branch [(0, leaf 2779), (1, leaf 2569)],
  branch [(0, leaf 2790), (1, leaf 2594)],
  branch [(0, leaf 2779), (1, leaf 2569)],
  branch [(0, leaf 2764), (1, leaf 2819)],
  branch [(0, leaf 2841), (1, leaf 2842), (3, leaf 2843), (7, leaf 2844), (15, leaf 2845)],
  branch [(0, leaf 2846), (1, leaf 2847)],
  branch [(0, leaf 2848), (1, leaf 2849), (3, leaf 2850), (7, leaf 2851), (15, leaf 2852)],
  branch [(0, leaf 2853), (1, leaf 2854)],
  branch [(0, leaf 2855), (1, leaf 2856), (3, leaf 2857), (7, leaf 2858), (15, leaf 2859)],
  branch [(0, leaf 2860), (1, leaf 2861)],
  branch [(0, leaf 2862), (1, leaf 2863), (3, leaf 2864), (7, leaf 2865), (15, leaf 2845)],
  branch [(0, leaf 2866), (1, leaf 2867)],
  branch [(0, leaf 2841), (1, leaf 2842), (3, leaf 2843), (7, leaf 2844), (15, leaf 2845)],
  branch [(0, leaf 2866), (1, leaf 2867)],
  branch [(0, leaf 2846), (1, leaf 2847)],
  branch [(0, leaf 2848), (1, leaf 2849), (3, leaf 2850), (7, leaf 2851), (15, leaf 2852)],
  branch [(0, leaf 2855), (1, leaf 2856), (3, leaf 2857), (7, leaf 2858), (15, leaf 2859)],
  branch [(0, leaf 2868), (1, leaf 2869)],
  branch [(0, leaf 2860), (1, leaf 2861)],
  branch [(0, leaf 2870), (1, leaf 2871), (3, leaf 2872), (7, leaf 2873), (15, leaf 2845)],
  branch [(0, leaf 2866), (1, leaf 2867)],
  branch [(0, leaf 2841), (1, leaf 2842), (3, leaf 2843), (7, leaf 2844), (15, leaf 2845)],
  branch [(0, leaf 2846), (1, leaf 2847)],
  branch [(0, leaf 2874), (1, leaf 2875)],
  branch [(0, leaf 2860), (1, leaf 2861)],
  branch [(0, leaf 2876), (1, leaf 2877), (2, leaf 2878), (3, leaf 2879), (7, leaf 2880), (15, leaf 2845)],
  branch [(0, leaf 2881), (128, leaf 2882), (129, leaf 2883), (131, leaf 2884), (135, leaf 2885), (143, leaf 2886)],
  branch [(0, leaf 2887), (1, leaf 2888)],
  branch [(0, leaf 2889), (1, leaf 2890)],
  branch [(0, leaf 2891), (1, leaf 2892)],
  branch [(0, leaf 2887), (1, leaf 2888)],
  branch [(0, leaf 2893), (1, leaf 2894)],
  branch [(0, leaf 2895), (1, leaf 2896)],
  branch [(0, leaf 2887), (1, leaf 2888)],
  branch [(0, leaf 2895), (1, leaf 2896)],
  branch [(0, leaf 2887), (1, leaf 2888)],
  branch [(0, leaf 2887), (1, leaf 2897)],
  branch [(0, leaf 2898), (1, leaf 2894)],
  branch [(0, leaf 2889), (1, leaf 2890)],
  branch [(0, leaf 2887), (1, leaf 2899)],
  branch [(0, leaf 2887), (1, leaf 2900), (3, leaf 2901)],
  branch [(0, leaf 2898), (1, leaf 2894)],
  branch [(0, leaf 2889), (1, leaf 2890)],
  branch [(0, leaf 2902), (1, leaf 2903)],
  branch [(0, leaf 2891), (1, leaf 2892)],
  branch [(0, leaf 2887), (1, leaf 2888)],
  branch [(0, leaf 2891), (1, leaf 2892)],
  branch [(0, leaf 2895), (1, leaf 2896)],
  branch [(0, leaf 2887), (1, leaf 2888)],
  branch [(0, leaf 2893), (1, leaf 2894)],
  branch [(0, leaf 2895), (1, leaf 2896)],
  branch [(0, leaf 2887), (1, leaf 2888)],
  branch [(0, leaf 2887), (1, leaf 2897)],
  branch [(0, leaf 2895), (1, leaf 2896)],
  branch [(0, leaf 2887), (1, leaf 2888)],
  branch [(0, leaf 2893), (1, leaf 2894)],
  branch [(0, leaf 2889), (1, leaf 2890)],
  branch [(0, leaf 2887), (1, leaf 2899)],
  branch [(0, leaf 2904), (1, leaf 2905)],
  branch [(0, leaf 2902), (1, leaf 2903)],
  branch [(0, leaf 2891), (1, leaf 2892)],
  branch [(0, leaf 2895), (1, leaf 2896)],
  branch [(0, leaf 2887), (1, leaf 2888)],
  branch [(0, leaf 2891), (1, leaf 2892)],
  branch [(0, leaf 2887), (1, leaf 2888)],
  branch [(0, leaf 2893), (1, leaf 2894)],
  branch [(0, leaf 2895), (1, leaf 2896)],
  branch [(0, leaf 2887), (1, leaf 2888)],
  branch [(0, leaf 2906), (1, leaf 2907)],
  branch [(0, leaf 2902), (1, leaf 2903)],
  branch [(0, leaf 2891), (1, leaf 2892)],
  branch [(0, leaf 2887), (1, leaf 2888)],
  branch [(0, leaf 2908), (128, leaf 2909), (129, leaf 2910), (131, leaf 2911), (135, leaf 2912), (143, leaf 2913)],
  branch [(0, leaf 2914), (1, leaf 2915), (3, leaf 2916), (7, leaf 2917), (15, leaf 2918)],
  branch [(0, leaf 2919), (1, leaf 2920), (3, leaf 2921), (7, leaf 2922), (15, leaf 2923)],
  branch [(0, leaf 2919), (1, leaf 2920), (3, leaf 2921), (7, leaf 2922), (15, leaf 2923)],
  branch [(0, leaf 2924), (1, leaf 2925)],
  branch [(0, leaf 2924), (1, leaf 2926), (3, leaf 2927), (7, leaf 2928), (15, leaf 2929)],
  branch [(0, leaf 2930), (1, leaf 2931)],
  branch [(0, leaf 2932), (1, leaf 2933)],
  branch [(0, leaf 2934), (1, leaf 2935), (3, leaf 2936), (7, leaf 2937), (15, leaf 2918)],
  branch [(0, leaf 2938), (1, leaf 2939)],
  branch [(0, leaf 2940), (1, leaf 2931)],
  branch [(0, leaf 2914), (1, leaf 2915), (3, leaf 2916), (7, leaf 2917), (15, leaf 2918)],
  branch [(0, leaf 2938), (1, leaf 2939)]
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

theorem covered (i : Nat) (hl : 1664 ≤ i)
    (hh : i < 1792) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns_checked (YoshidaTen.catalog_bound i) (checked1664_1792 i hl hh)

set_option linter.style.longLine.maxLineLength 236

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots1664
