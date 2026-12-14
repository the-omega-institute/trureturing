/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block0/Roots1792
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block0/Roots1792.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots1792

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 2940), (1, leaf 2931)],
  branch [(0, leaf 2941), (1, leaf 2942), (3, leaf 2943), (7, leaf 2944), (15, leaf 2945)],
  branch [(0, leaf 2919), (1, leaf 2920), (3, leaf 2921), (7, leaf 2922), (15, leaf 2923)],
  branch [(0, leaf 2924), (1, leaf 2925)],
  branch [(0, leaf 2946), (1, leaf 2931)],
  branch [(0, leaf 2914), (1, leaf 2915), (3, leaf 2916), (7, leaf 2917), (15, leaf 2918)],
  branch [(0, leaf 2941), (1, leaf 2942), (3, leaf 2943), (7, leaf 2944), (15, leaf 2945)],
  branch [(0, leaf 2919), (1, leaf 2920), (3, leaf 2921), (7, leaf 2922), (15, leaf 2923)],
  branch [(0, leaf 2947), (1, leaf 2948)],
  branch [(0, leaf 2932), (1, leaf 2933)],
  branch [(0, leaf 2949), (1, leaf 2950), (3, leaf 2951), (7, leaf 2952), (15, leaf 2918)],
  branch [(0, leaf 2938), (1, leaf 2939)],
  branch [(0, leaf 2940), (1, leaf 2931)],
  branch [(0, leaf 2932), (1, leaf 2933)],
  branch [(0, leaf 2934), (1, leaf 2935), (3, leaf 2936), (7, leaf 2937), (15, leaf 2918)],
  branch [(0, leaf 2938), (1, leaf 2939)],
  branch [(0, leaf 2940), (1, leaf 2931)],
  branch [(0, leaf 2914), (1, leaf 2915), (3, leaf 2916), (7, leaf 2917), (15, leaf 2918)],
  branch [(0, leaf 2938), (1, leaf 2939)],
  branch [(0, leaf 2940), (1, leaf 2931)],
  branch [(0, leaf 2941), (1, leaf 2942), (3, leaf 2943), (7, leaf 2944), (15, leaf 2945)],
  branch [(0, leaf 2919), (1, leaf 2920), (3, leaf 2921), (7, leaf 2922), (15, leaf 2923)],
  branch [(0, leaf 2924), (1, leaf 2925)],
  branch [(0, leaf 2946), (1, leaf 2931)],
  branch [(0, leaf 2953), (1, leaf 2954)],
  branch [(0, leaf 2947), (1, leaf 2948)],
  branch [(0, leaf 2932), (1, leaf 2933)],
  branch [(0, leaf 2955), (1, leaf 2956), (2, leaf 2957), (3, leaf 2958), (7, leaf 2959), (15, leaf 2918)],
  branch [(0, leaf 2938), (1, leaf 2939)],
  branch [(0, leaf 2940), (1, leaf 2931)],
  branch [(0, leaf 2960), (128, leaf 2961), (129, leaf 2962), (131, leaf 2963)],
  branch [(0, leaf 2964), (1, leaf 2965)],
  branch [(0, leaf 2966), (1, leaf 2967)],
  branch [(0, leaf 2968), (1, leaf 2969)],
  branch [(0, leaf 2970), (1, leaf 2971)],
  branch [(0, leaf 2970), (1, leaf 2972)],
  branch [(0, leaf 2966), (1, leaf 2967)],
  branch [(0, leaf 2970), (1, leaf 2973)],
  branch [(0, leaf 2966), (1, leaf 2967)],
  branch [(0, leaf 2966), (1, leaf 2974)],
  branch [(0, leaf 2975), (1, leaf 2976)],
  branch [(0, leaf 2964), (1, leaf 2965)],
  branch [(0, leaf 2968), (1, leaf 2969)],
  branch [(0, leaf 2970), (1, leaf 2971)],
  branch [(0, leaf 2977), (1, leaf 2978)],
  branch [(0, leaf 2964), (1, leaf 2965)],
  branch [(0, leaf 2968), (1, leaf 2969)],
  branch [(0, leaf 2970), (1, leaf 2971)],
  branch [(0, leaf 2977), (1, leaf 2978)],
  branch [(0, leaf 2968), (1, leaf 2969)],
  branch [(0, leaf 2970), (1, leaf 2971)],
  branch [(0, leaf 2977), (1, leaf 2978)],
  branch [(0, leaf 2970), (1, leaf 2972)],
  branch [(0, leaf 2979), (1, leaf 2978)],
  branch [(0, leaf 2966), (1, leaf 2967)],
  branch [(0, leaf 2964), (1, leaf 2965)],
  branch [(0, leaf 2968), (1, leaf 2969)],
  branch [(0, leaf 2970), (1, leaf 2971)],
  branch [(0, leaf 2968), (1, leaf 2969)],
  branch [(0, leaf 2970), (1, leaf 2971)],
  branch [(0, leaf 2977), (1, leaf 2978)],
  branch [(0, leaf 2970), (1, leaf 2972)],
  branch [(0, leaf 2979), (1, leaf 2978)],
  branch [(0, leaf 2966), (1, leaf 2967)],
  branch [(0, leaf 2970), (1, leaf 2973)],
  branch [(0, leaf 2980), (1, leaf 2981)],
  branch [(0, leaf 2975), (1, leaf 2976)],
  branch [(0, leaf 2964), (1, leaf 2965)],
  branch [(0, leaf 2968), (1, leaf 2969)],
  branch [(0, leaf 2970), (1, leaf 2971)],
  branch [(0, leaf 2977), (1, leaf 2978)],
  branch [(0, leaf 2975), (1, leaf 2976)],
  branch [(0, leaf 2964), (1, leaf 2965)],
  branch [(0, leaf 2968), (1, leaf 2969)],
  branch [(0, leaf 2970), (1, leaf 2971)],
  branch [(0, leaf 2977), (1, leaf 2978)],
  branch [(0, leaf 2964), (1, leaf 2965)],
  branch [(0, leaf 2968), (1, leaf 2969)],
  branch [(0, leaf 2970), (1, leaf 2971)],
  branch [(0, leaf 2977), (1, leaf 2978)],
  branch [(0, leaf 2968), (1, leaf 2969)],
  branch [(0, leaf 2970), (1, leaf 2971)],
  branch [(0, leaf 2977), (1, leaf 2978)],
  branch [(0, leaf 2970), (1, leaf 2972)],
  branch [(0, leaf 2979), (1, leaf 2978)],
  branch [(0, leaf 2966), (1, leaf 2967)],
  branch [(0, leaf 2982), (1, leaf 2983)],
  branch [(0, leaf 2980), (1, leaf 2981)],
  branch [(0, leaf 2975), (1, leaf 2976)],
  branch [(0, leaf 2964), (1, leaf 2965)],
  branch [(0, leaf 2968), (1, leaf 2969)],
  branch [(0, leaf 2970), (1, leaf 2971)],
  branch [(0, leaf 2977), (1, leaf 2978)],
  branch [(0, leaf 2984), (128, leaf 2985), (129, leaf 2986), (131, leaf 2987), (135, leaf 2988)],
  branch [(0, leaf 2891), (1, leaf 2989)],
  branch [(0, leaf 2990), (1, leaf 2991)],
  branch [(0, leaf 2992), (1, leaf 2993)],
  branch [(0, leaf 2990), (1, leaf 2991)],
  branch [(0, leaf 2992), (1, leaf 2993)],
  branch [(0, leaf 2992), (1, leaf 2994)],
  branch [(0, leaf 2902), (1, leaf 2903)],
  branch [(0, leaf 2891), (1, leaf 2989)],
  branch [(0, leaf 2995), (1, leaf 2996)],
  branch [(0, leaf 2891), (1, leaf 2989)],
  branch [(0, leaf 2995), (1, leaf 2996)],
  branch [(0, leaf 2990), (1, leaf 2991)],
  branch [(0, leaf 2995), (1, leaf 2996)],
  branch [(0, leaf 2992), (1, leaf 2993)],
  branch [(0, leaf 2891), (1, leaf 2989)],
  branch [(0, leaf 2995), (1, leaf 2996)],
  branch [(0, leaf 2990), (1, leaf 2991)],
  branch [(0, leaf 2995), (1, leaf 2996)],
  branch [(0, leaf 2992), (1, leaf 2993)],
  branch [(0, leaf 2995), (1, leaf 2996)],
  branch [(0, leaf 2992), (1, leaf 2994)],
  branch [(0, leaf 2904), (1, leaf 2905)],
  branch [(0, leaf 2902), (1, leaf 2903)],
  branch [(0, leaf 2891), (1, leaf 2989)],
  branch [(0, leaf 2995), (1, leaf 2996)],
  branch [(0, leaf 2902), (1, leaf 2903)],
  branch [(0, leaf 2891), (1, leaf 2989)],
  branch [(0, leaf 2995), (1, leaf 2996)],
  branch [(0, leaf 2891), (1, leaf 2989)],
  branch [(0, leaf 2995), (1, leaf 2996)],
  branch [(0, leaf 2990), (1, leaf 2991)],
  branch [(0, leaf 2995), (1, leaf 2996)],
  branch [(0, leaf 2992), (1, leaf 2993)],
  branch [(0, leaf 2997), (1, leaf 2998)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 4 8 (catalog8 i) (roots.getD (i - 1792) (leaf 0))

private theorem checked1792_1796 (i : Nat) (hl : 1792 ≤ i) (hh : i < 1796) :
    checkRoot i = true :=
  checkBlock_sound (start := 1792) (count := 4) rfl i hl hh
private theorem checked1796_1800 (i : Nat) (hl : 1796 ≤ i) (hh : i < 1800) :
    checkRoot i = true :=
  checkBlock_sound (start := 1796) (count := 4) rfl i hl hh
private theorem checked1792_1800 (i : Nat) (hl : 1792 ≤ i) (hh : i < 1800) :
    checkRoot i = true :=
  replay_split checked1792_1796 checked1796_1800 i hl hh
private theorem checked1800_1804 (i : Nat) (hl : 1800 ≤ i) (hh : i < 1804) :
    checkRoot i = true :=
  checkBlock_sound (start := 1800) (count := 4) rfl i hl hh
private theorem checked1804_1808 (i : Nat) (hl : 1804 ≤ i) (hh : i < 1808) :
    checkRoot i = true :=
  checkBlock_sound (start := 1804) (count := 4) rfl i hl hh
private theorem checked1800_1808 (i : Nat) (hl : 1800 ≤ i) (hh : i < 1808) :
    checkRoot i = true :=
  replay_split checked1800_1804 checked1804_1808 i hl hh
private theorem checked1792_1808 (i : Nat) (hl : 1792 ≤ i) (hh : i < 1808) :
    checkRoot i = true :=
  replay_split checked1792_1800 checked1800_1808 i hl hh
private theorem checked1808_1812 (i : Nat) (hl : 1808 ≤ i) (hh : i < 1812) :
    checkRoot i = true :=
  checkBlock_sound (start := 1808) (count := 4) rfl i hl hh
private theorem checked1812_1816 (i : Nat) (hl : 1812 ≤ i) (hh : i < 1816) :
    checkRoot i = true :=
  checkBlock_sound (start := 1812) (count := 4) rfl i hl hh
private theorem checked1808_1816 (i : Nat) (hl : 1808 ≤ i) (hh : i < 1816) :
    checkRoot i = true :=
  replay_split checked1808_1812 checked1812_1816 i hl hh
private theorem checked1816_1820 (i : Nat) (hl : 1816 ≤ i) (hh : i < 1820) :
    checkRoot i = true :=
  checkBlock_sound (start := 1816) (count := 4) rfl i hl hh
private theorem checked1820_1824 (i : Nat) (hl : 1820 ≤ i) (hh : i < 1824) :
    checkRoot i = true :=
  checkBlock_sound (start := 1820) (count := 4) rfl i hl hh
private theorem checked1816_1824 (i : Nat) (hl : 1816 ≤ i) (hh : i < 1824) :
    checkRoot i = true :=
  replay_split checked1816_1820 checked1820_1824 i hl hh
private theorem checked1808_1824 (i : Nat) (hl : 1808 ≤ i) (hh : i < 1824) :
    checkRoot i = true :=
  replay_split checked1808_1816 checked1816_1824 i hl hh
private theorem checked1792_1824 (i : Nat) (hl : 1792 ≤ i) (hh : i < 1824) :
    checkRoot i = true :=
  replay_split checked1792_1808 checked1808_1824 i hl hh
private theorem checked1824_1828 (i : Nat) (hl : 1824 ≤ i) (hh : i < 1828) :
    checkRoot i = true :=
  checkBlock_sound (start := 1824) (count := 4) rfl i hl hh
private theorem checked1828_1832 (i : Nat) (hl : 1828 ≤ i) (hh : i < 1832) :
    checkRoot i = true :=
  checkBlock_sound (start := 1828) (count := 4) rfl i hl hh
private theorem checked1824_1832 (i : Nat) (hl : 1824 ≤ i) (hh : i < 1832) :
    checkRoot i = true :=
  replay_split checked1824_1828 checked1828_1832 i hl hh
private theorem checked1832_1836 (i : Nat) (hl : 1832 ≤ i) (hh : i < 1836) :
    checkRoot i = true :=
  checkBlock_sound (start := 1832) (count := 4) rfl i hl hh
private theorem checked1836_1840 (i : Nat) (hl : 1836 ≤ i) (hh : i < 1840) :
    checkRoot i = true :=
  checkBlock_sound (start := 1836) (count := 4) rfl i hl hh
private theorem checked1832_1840 (i : Nat) (hl : 1832 ≤ i) (hh : i < 1840) :
    checkRoot i = true :=
  replay_split checked1832_1836 checked1836_1840 i hl hh
private theorem checked1824_1840 (i : Nat) (hl : 1824 ≤ i) (hh : i < 1840) :
    checkRoot i = true :=
  replay_split checked1824_1832 checked1832_1840 i hl hh
private theorem checked1840_1844 (i : Nat) (hl : 1840 ≤ i) (hh : i < 1844) :
    checkRoot i = true :=
  checkBlock_sound (start := 1840) (count := 4) rfl i hl hh
private theorem checked1844_1848 (i : Nat) (hl : 1844 ≤ i) (hh : i < 1848) :
    checkRoot i = true :=
  checkBlock_sound (start := 1844) (count := 4) rfl i hl hh
private theorem checked1840_1848 (i : Nat) (hl : 1840 ≤ i) (hh : i < 1848) :
    checkRoot i = true :=
  replay_split checked1840_1844 checked1844_1848 i hl hh
private theorem checked1848_1852 (i : Nat) (hl : 1848 ≤ i) (hh : i < 1852) :
    checkRoot i = true :=
  checkBlock_sound (start := 1848) (count := 4) rfl i hl hh
private theorem checked1852_1856 (i : Nat) (hl : 1852 ≤ i) (hh : i < 1856) :
    checkRoot i = true :=
  checkBlock_sound (start := 1852) (count := 4) rfl i hl hh
private theorem checked1848_1856 (i : Nat) (hl : 1848 ≤ i) (hh : i < 1856) :
    checkRoot i = true :=
  replay_split checked1848_1852 checked1852_1856 i hl hh
private theorem checked1840_1856 (i : Nat) (hl : 1840 ≤ i) (hh : i < 1856) :
    checkRoot i = true :=
  replay_split checked1840_1848 checked1848_1856 i hl hh
private theorem checked1824_1856 (i : Nat) (hl : 1824 ≤ i) (hh : i < 1856) :
    checkRoot i = true :=
  replay_split checked1824_1840 checked1840_1856 i hl hh
private theorem checked1792_1856 (i : Nat) (hl : 1792 ≤ i) (hh : i < 1856) :
    checkRoot i = true :=
  replay_split checked1792_1824 checked1824_1856 i hl hh
private theorem checked1856_1860 (i : Nat) (hl : 1856 ≤ i) (hh : i < 1860) :
    checkRoot i = true :=
  checkBlock_sound (start := 1856) (count := 4) rfl i hl hh
private theorem checked1860_1864 (i : Nat) (hl : 1860 ≤ i) (hh : i < 1864) :
    checkRoot i = true :=
  checkBlock_sound (start := 1860) (count := 4) rfl i hl hh
private theorem checked1856_1864 (i : Nat) (hl : 1856 ≤ i) (hh : i < 1864) :
    checkRoot i = true :=
  replay_split checked1856_1860 checked1860_1864 i hl hh
private theorem checked1864_1868 (i : Nat) (hl : 1864 ≤ i) (hh : i < 1868) :
    checkRoot i = true :=
  checkBlock_sound (start := 1864) (count := 4) rfl i hl hh
private theorem checked1868_1872 (i : Nat) (hl : 1868 ≤ i) (hh : i < 1872) :
    checkRoot i = true :=
  checkBlock_sound (start := 1868) (count := 4) rfl i hl hh
private theorem checked1864_1872 (i : Nat) (hl : 1864 ≤ i) (hh : i < 1872) :
    checkRoot i = true :=
  replay_split checked1864_1868 checked1868_1872 i hl hh
private theorem checked1856_1872 (i : Nat) (hl : 1856 ≤ i) (hh : i < 1872) :
    checkRoot i = true :=
  replay_split checked1856_1864 checked1864_1872 i hl hh
private theorem checked1872_1876 (i : Nat) (hl : 1872 ≤ i) (hh : i < 1876) :
    checkRoot i = true :=
  checkBlock_sound (start := 1872) (count := 4) rfl i hl hh
private theorem checked1876_1880 (i : Nat) (hl : 1876 ≤ i) (hh : i < 1880) :
    checkRoot i = true :=
  checkBlock_sound (start := 1876) (count := 4) rfl i hl hh
private theorem checked1872_1880 (i : Nat) (hl : 1872 ≤ i) (hh : i < 1880) :
    checkRoot i = true :=
  replay_split checked1872_1876 checked1876_1880 i hl hh
private theorem checked1880_1884 (i : Nat) (hl : 1880 ≤ i) (hh : i < 1884) :
    checkRoot i = true :=
  checkBlock_sound (start := 1880) (count := 4) rfl i hl hh
private theorem checked1884_1888 (i : Nat) (hl : 1884 ≤ i) (hh : i < 1888) :
    checkRoot i = true :=
  checkBlock_sound (start := 1884) (count := 4) rfl i hl hh
private theorem checked1880_1888 (i : Nat) (hl : 1880 ≤ i) (hh : i < 1888) :
    checkRoot i = true :=
  replay_split checked1880_1884 checked1884_1888 i hl hh
private theorem checked1872_1888 (i : Nat) (hl : 1872 ≤ i) (hh : i < 1888) :
    checkRoot i = true :=
  replay_split checked1872_1880 checked1880_1888 i hl hh
private theorem checked1856_1888 (i : Nat) (hl : 1856 ≤ i) (hh : i < 1888) :
    checkRoot i = true :=
  replay_split checked1856_1872 checked1872_1888 i hl hh
private theorem checked1888_1892 (i : Nat) (hl : 1888 ≤ i) (hh : i < 1892) :
    checkRoot i = true :=
  checkBlock_sound (start := 1888) (count := 4) rfl i hl hh
private theorem checked1892_1896 (i : Nat) (hl : 1892 ≤ i) (hh : i < 1896) :
    checkRoot i = true :=
  checkBlock_sound (start := 1892) (count := 4) rfl i hl hh
private theorem checked1888_1896 (i : Nat) (hl : 1888 ≤ i) (hh : i < 1896) :
    checkRoot i = true :=
  replay_split checked1888_1892 checked1892_1896 i hl hh
private theorem checked1896_1900 (i : Nat) (hl : 1896 ≤ i) (hh : i < 1900) :
    checkRoot i = true :=
  checkBlock_sound (start := 1896) (count := 4) rfl i hl hh
private theorem checked1900_1904 (i : Nat) (hl : 1900 ≤ i) (hh : i < 1904) :
    checkRoot i = true :=
  checkBlock_sound (start := 1900) (count := 4) rfl i hl hh
private theorem checked1896_1904 (i : Nat) (hl : 1896 ≤ i) (hh : i < 1904) :
    checkRoot i = true :=
  replay_split checked1896_1900 checked1900_1904 i hl hh
private theorem checked1888_1904 (i : Nat) (hl : 1888 ≤ i) (hh : i < 1904) :
    checkRoot i = true :=
  replay_split checked1888_1896 checked1896_1904 i hl hh
private theorem checked1904_1908 (i : Nat) (hl : 1904 ≤ i) (hh : i < 1908) :
    checkRoot i = true :=
  checkBlock_sound (start := 1904) (count := 4) rfl i hl hh
private theorem checked1908_1912 (i : Nat) (hl : 1908 ≤ i) (hh : i < 1912) :
    checkRoot i = true :=
  checkBlock_sound (start := 1908) (count := 4) rfl i hl hh
private theorem checked1904_1912 (i : Nat) (hl : 1904 ≤ i) (hh : i < 1912) :
    checkRoot i = true :=
  replay_split checked1904_1908 checked1908_1912 i hl hh
private theorem checked1912_1916 (i : Nat) (hl : 1912 ≤ i) (hh : i < 1916) :
    checkRoot i = true :=
  checkBlock_sound (start := 1912) (count := 4) rfl i hl hh
private theorem checked1916_1920 (i : Nat) (hl : 1916 ≤ i) (hh : i < 1920) :
    checkRoot i = true :=
  checkBlock_sound (start := 1916) (count := 4) rfl i hl hh
private theorem checked1912_1920 (i : Nat) (hl : 1912 ≤ i) (hh : i < 1920) :
    checkRoot i = true :=
  replay_split checked1912_1916 checked1916_1920 i hl hh
private theorem checked1904_1920 (i : Nat) (hl : 1904 ≤ i) (hh : i < 1920) :
    checkRoot i = true :=
  replay_split checked1904_1912 checked1912_1920 i hl hh
private theorem checked1888_1920 (i : Nat) (hl : 1888 ≤ i) (hh : i < 1920) :
    checkRoot i = true :=
  replay_split checked1888_1904 checked1904_1920 i hl hh
private theorem checked1856_1920 (i : Nat) (hl : 1856 ≤ i) (hh : i < 1920) :
    checkRoot i = true :=
  replay_split checked1856_1888 checked1888_1920 i hl hh
private theorem checked1792_1920 (i : Nat) (hl : 1792 ≤ i) (hh : i < 1920) :
    checkRoot i = true :=
  replay_split checked1792_1856 checked1856_1920 i hl hh

theorem covered (i : Nat) (hl : 1792 ≤ i)
    (hh : i < 1920) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns_checked (YoshidaTen.catalog_bound i) (checked1792_1920 i hl hh)

set_option linter.style.longLine.maxLineLength 107

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots1792
