/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block0/Roots1792
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block0/Roots1792.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Data

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots1792

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 3161), (1, leaf 3150)],
  branch [(0, leaf 3162), (1, leaf 3163), (3, leaf 3164), (7, leaf 3165), (15, leaf 3166)],
  branch [(0, leaf 3138), (1, leaf 3139), (3, leaf 3140), (7, leaf 3141), (15, leaf 3142)],
  branch [(0, leaf 3143), (1, leaf 3144)],
  branch [(0, leaf 3167), (1, leaf 3150)],
  branch [(0, leaf 3133), (1, leaf 3134), (3, leaf 3135), (7, leaf 3136), (15, leaf 3137)],
  branch [(0, leaf 3162), (1, leaf 3163), (3, leaf 3164), (7, leaf 3165), (15, leaf 3166)],
  branch [(0, leaf 3138), (1, leaf 3139), (3, leaf 3140), (7, leaf 3141), (15, leaf 3142)],
  branch [(0, leaf 3168), (1, leaf 3169)],
  branch [(0, leaf 3170), (1, leaf 3152)],
  branch [(0, leaf 3171), (1, leaf 3172), (3, leaf 3173), (7, leaf 3174), (15, leaf 3137)],
  branch [(0, leaf 3157), (1, leaf 3158)],
  branch [(0, leaf 3159), (1, leaf 3150)],
  branch [(0, leaf 3151), (1, leaf 3152)],
  branch [(0, leaf 3153), (1, leaf 3154), (3, leaf 3155), (7, leaf 3156), (15, leaf 3137)],
  branch [(0, leaf 3157), (1, leaf 3158)],
  branch [(0, leaf 3159), (1, leaf 3150)],
  branch [(0, leaf 3133), (1, leaf 3134), (3, leaf 3135), (7, leaf 3136), (15, leaf 3137)],
  branch [(0, leaf 3160), (1, leaf 3158)],
  branch [(0, leaf 3161), (1, leaf 3150)],
  branch [(0, leaf 3162), (1, leaf 3163), (3, leaf 3164), (7, leaf 3165), (15, leaf 3166)],
  branch [(0, leaf 3138), (1, leaf 3139), (3, leaf 3140), (7, leaf 3141), (15, leaf 3142)],
  branch [(0, leaf 3143), (1, leaf 3144)],
  branch [(0, leaf 3167), (1, leaf 3150)],
  branch [(0, leaf 3175), (1, leaf 3176)],
  branch [(0, leaf 3168), (1, leaf 3169)],
  branch [(0, leaf 3170), (1, leaf 3152)],
  branch [(0, leaf 3177), (1, leaf 3178), (2, leaf 3179), (3, leaf 3180), (7, leaf 3181), (15, leaf 3137)],
  branch [(0, leaf 3157), (1, leaf 3158)],
  branch [(0, leaf 3159), (1, leaf 3150)],
  branch [(0, leaf 3182), (128, leaf 3183), (129, leaf 3184), (131, leaf 3185)],
  branch [(0, leaf 3186), (1, leaf 3187)],
  branch [(0, leaf 3188), (1, leaf 3189)],
  branch [(0, leaf 3190), (1, leaf 3191)],
  branch [(0, leaf 3192), (1, leaf 3193)],
  branch [(0, leaf 3194), (1, leaf 3195)],
  branch [(0, leaf 3188), (1, leaf 3189)],
  branch [(0, leaf 3194), (1, leaf 3196)],
  branch [(0, leaf 3188), (1, leaf 3189)],
  branch [(0, leaf 3188), (1, leaf 3197)],
  branch [(0, leaf 3198), (1, leaf 3199)],
  branch [(0, leaf 3200), (1, leaf 3187)],
  branch [(0, leaf 3201), (1, leaf 3191)],
  branch [(0, leaf 3202), (1, leaf 3193)],
  branch [(0, leaf 3203), (1, leaf 3204)],
  branch [(0, leaf 3186), (1, leaf 3187)],
  branch [(0, leaf 3205), (1, leaf 3191)],
  branch [(0, leaf 3206), (1, leaf 3193)],
  branch [(0, leaf 3207), (1, leaf 3204)],
  branch [(0, leaf 3190), (1, leaf 3191)],
  branch [(0, leaf 3192), (1, leaf 3193)],
  branch [(0, leaf 3208), (1, leaf 3204)],
  branch [(0, leaf 3194), (1, leaf 3195)],
  branch [(0, leaf 3209), (1, leaf 3204)],
  branch [(0, leaf 3188), (1, leaf 3189)],
  branch [(0, leaf 3186), (1, leaf 3187)],
  branch [(0, leaf 3205), (1, leaf 3191)],
  branch [(0, leaf 3206), (1, leaf 3193)],
  branch [(0, leaf 3190), (1, leaf 3191)],
  branch [(0, leaf 3192), (1, leaf 3193)],
  branch [(0, leaf 3208), (1, leaf 3204)],
  branch [(0, leaf 3194), (1, leaf 3195)],
  branch [(0, leaf 3209), (1, leaf 3204)],
  branch [(0, leaf 3188), (1, leaf 3189)],
  branch [(0, leaf 3194), (1, leaf 3196)],
  branch [(0, leaf 3210), (1, leaf 3211)],
  branch [(0, leaf 3212), (1, leaf 3199)],
  branch [(0, leaf 3200), (1, leaf 3187)],
  branch [(0, leaf 3201), (1, leaf 3191)],
  branch [(0, leaf 3202), (1, leaf 3193)],
  branch [(0, leaf 3203), (1, leaf 3204)],
  branch [(0, leaf 3198), (1, leaf 3199)],
  branch [(0, leaf 3200), (1, leaf 3187)],
  branch [(0, leaf 3201), (1, leaf 3191)],
  branch [(0, leaf 3202), (1, leaf 3193)],
  branch [(0, leaf 3203), (1, leaf 3204)],
  branch [(0, leaf 3186), (1, leaf 3187)],
  branch [(0, leaf 3205), (1, leaf 3191)],
  branch [(0, leaf 3206), (1, leaf 3193)],
  branch [(0, leaf 3207), (1, leaf 3204)],
  branch [(0, leaf 3190), (1, leaf 3191)],
  branch [(0, leaf 3192), (1, leaf 3193)],
  branch [(0, leaf 3208), (1, leaf 3204)],
  branch [(0, leaf 3194), (1, leaf 3195)],
  branch [(0, leaf 3209), (1, leaf 3204)],
  branch [(0, leaf 3188), (1, leaf 3189)],
  branch [(0, leaf 3213), (1, leaf 3214)],
  branch [(0, leaf 3210), (1, leaf 3211)],
  branch [(0, leaf 3212), (1, leaf 3199)],
  branch [(0, leaf 3200), (1, leaf 3187)],
  branch [(0, leaf 3201), (1, leaf 3191)],
  branch [(0, leaf 3202), (1, leaf 3193)],
  branch [(0, leaf 3203), (1, leaf 3204)],
  branch [(0, leaf 3215), (128, leaf 3216), (129, leaf 3217), (131, leaf 3218), (135, leaf 3219)],
  branch [(0, leaf 3220), (1, leaf 3221)],
  branch [(0, leaf 3222), (1, leaf 3223), (3, leaf 3224)],
  branch [(0, leaf 3225), (1, leaf 3226)],
  branch [(0, leaf 3227), (1, leaf 3228), (3, leaf 3224)],
  branch [(0, leaf 3225), (1, leaf 3226)],
  branch [(0, leaf 3225), (1, leaf 3229)],
  branch [(0, leaf 3230), (1, leaf 3115)],
  branch [(0, leaf 3116), (1, leaf 3221)],
  branch [(0, leaf 3125), (1, leaf 3102)],
  branch [(0, leaf 3220), (1, leaf 3221)],
  branch [(0, leaf 3231), (1, leaf 3102)],
  branch [(0, leaf 3222), (1, leaf 3223), (3, leaf 3224)],
  branch [(0, leaf 3232), (1, leaf 3102)],
  branch [(0, leaf 3225), (1, leaf 3226)],
  branch [(0, leaf 3220), (1, leaf 3221)],
  branch [(0, leaf 3231), (1, leaf 3102)],
  branch [(0, leaf 3222), (1, leaf 3223), (3, leaf 3224)],
  branch [(0, leaf 3232), (1, leaf 3102)],
  branch [(0, leaf 3225), (1, leaf 3226)],
  branch [(0, leaf 3232), (1, leaf 3102)],
  branch [(0, leaf 3225), (1, leaf 3229)],
  branch [(0, leaf 3122), (1, leaf 3123)],
  branch [(0, leaf 3124), (1, leaf 3115)],
  branch [(0, leaf 3116), (1, leaf 3221)],
  branch [(0, leaf 3125), (1, leaf 3102)],
  branch [(0, leaf 3230), (1, leaf 3115)],
  branch [(0, leaf 3116), (1, leaf 3221)],
  branch [(0, leaf 3125), (1, leaf 3102)],
  branch [(0, leaf 3220), (1, leaf 3221)],
  branch [(0, leaf 3231), (1, leaf 3102)],
  branch [(0, leaf 3222), (1, leaf 3223), (3, leaf 3224)],
  branch [(0, leaf 3232), (1, leaf 3102)],
  branch [(0, leaf 3225), (1, leaf 3226)],
  branch [(0, leaf 3126), (1, leaf 3233)]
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

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 1792 ≤ i)
    (hh : i < 1920) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked1792_1920 i hl hh)

set_option linter.style.longLine.maxLineLength 107

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots1792
