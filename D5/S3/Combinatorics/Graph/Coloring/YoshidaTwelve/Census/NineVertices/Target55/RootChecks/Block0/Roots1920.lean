/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block0/Roots1920
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block0/Roots1920.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots1920

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 2904), (1, leaf 2905)],
  branch [(0, leaf 2902), (1, leaf 2903)],
  branch [(0, leaf 2891), (1, leaf 2989)],
  branch [(0, leaf 2995), (1, leaf 2996)],
  branch [(0, leaf 2999), (128, leaf 3000), (129, leaf 3001), (131, leaf 3002), (135, leaf 3003), (143, leaf 3004)],
  branch [(0, leaf 3005), (1, leaf 3006), (3, leaf 3007), (7, leaf 3008), (15, leaf 3009)],
  branch [(0, leaf 3010), (1, leaf 3011), (3, leaf 3012), (7, leaf 3013), (15, leaf 3014)],
  branch [(0, leaf 3015), (1, leaf 3016), (3, leaf 3017), (7, leaf 3018), (15, leaf 3019)],
  branch [(0, leaf 3020), (1, leaf 3021)],
  branch [(0, leaf 3022), (1, leaf 3023), (3, leaf 3024), (7, leaf 3025), (15, leaf 3019)],
  branch [(0, leaf 3026), (1, leaf 3027)],
  branch [(0, leaf 3028), (1, leaf 3029), (3, leaf 3030), (7, leaf 3031), (15, leaf 3009)],
  branch [(0, leaf 3032), (1, leaf 3033)],
  branch [(0, leaf 3034), (1, leaf 3035)],
  branch [(0, leaf 3005), (1, leaf 3006), (3, leaf 3007), (7, leaf 3008), (15, leaf 3009)],
  branch [(0, leaf 3032), (1, leaf 3033)],
  branch [(0, leaf 3034), (1, leaf 3035)],
  branch [(0, leaf 3036), (1, leaf 3021)],
  branch [(0, leaf 3010), (1, leaf 3011), (3, leaf 3012), (7, leaf 3013), (15, leaf 3014)],
  branch [(0, leaf 3015), (1, leaf 3016), (3, leaf 3017), (7, leaf 3018), (15, leaf 3019)],
  branch [(0, leaf 3022), (1, leaf 3035)],
  branch [(0, leaf 3010), (1, leaf 3011), (3, leaf 3012), (7, leaf 3013), (15, leaf 3014)],
  branch [(0, leaf 3015), (1, leaf 3016), (3, leaf 3017), (7, leaf 3018), (15, leaf 3019)],
  branch [(0, leaf 3037), (1, leaf 3038)],
  branch [(0, leaf 3026), (1, leaf 3027)],
  branch [(0, leaf 3039), (1, leaf 3040), (3, leaf 3041), (7, leaf 3042), (15, leaf 3009)],
  branch [(0, leaf 3032), (1, leaf 3033)],
  branch [(0, leaf 3034), (1, leaf 3035)],
  branch [(0, leaf 3026), (1, leaf 3027)],
  branch [(0, leaf 3028), (1, leaf 3029), (3, leaf 3030), (7, leaf 3031), (15, leaf 3009)],
  branch [(0, leaf 3032), (1, leaf 3033)],
  branch [(0, leaf 3034), (1, leaf 3035)],
  branch [(0, leaf 3005), (1, leaf 3006), (3, leaf 3007), (7, leaf 3008), (15, leaf 3009)],
  branch [(0, leaf 3032), (1, leaf 3033)],
  branch [(0, leaf 3034), (1, leaf 3035)],
  branch [(0, leaf 3036), (1, leaf 3021)],
  branch [(0, leaf 3010), (1, leaf 3011), (3, leaf 3012), (7, leaf 3013), (15, leaf 3014)],
  branch [(0, leaf 3015), (1, leaf 3016), (3, leaf 3017), (7, leaf 3018), (15, leaf 3019)],
  branch [(0, leaf 3022), (1, leaf 3035)],
  branch [(0, leaf 3043), (1, leaf 3044)],
  branch [(0, leaf 3037), (1, leaf 3038)],
  branch [(0, leaf 3026), (1, leaf 3027)],
  branch [(0, leaf 3045), (1, leaf 3046), (2, leaf 3047), (3, leaf 3048), (7, leaf 3049), (15, leaf 3009)],
  branch [(0, leaf 3032), (1, leaf 3033)],
  branch [(0, leaf 3034), (1, leaf 3035)],
  branch [(0, leaf 3050), (128, leaf 3051), (129, leaf 3052), (131, leaf 3053)],
  branch [(0, leaf 3054), (1, leaf 3055)],
  branch [(0, leaf 3056), (1, leaf 3057)],
  branch [(0, leaf 3058), (1, leaf 3059)],
  branch [(0, leaf 3058), (1, leaf 3060)],
  branch [(0, leaf 3061), (1, leaf 3062)],
  branch [(0, leaf 3063), (1, leaf 3064)],
  branch [(0, leaf 3054), (1, leaf 3055)],
  branch [(0, leaf 3063), (1, leaf 3064)],
  branch [(0, leaf 3054), (1, leaf 3055)],
  branch [(0, leaf 3065), (1, leaf 3057)],
  branch [(0, leaf 3054), (1, leaf 3055)],
  branch [(0, leaf 3058), (1, leaf 3059)],
  branch [(0, leaf 3063), (1, leaf 3064)],
  branch [(0, leaf 3054), (1, leaf 3055)],
  branch [(0, leaf 3058), (1, leaf 3059)],
  branch [(0, leaf 3066), (1, leaf 3067)],
  branch [(0, leaf 3061), (1, leaf 3062)],
  branch [(0, leaf 3063), (1, leaf 3064)],
  branch [(0, leaf 3054), (1, leaf 3055)],
  branch [(0, leaf 3061), (1, leaf 3062)],
  branch [(0, leaf 3063), (1, leaf 3064)],
  branch [(0, leaf 3054), (1, leaf 3055)],
  branch [(0, leaf 3063), (1, leaf 3064)],
  branch [(0, leaf 3054), (1, leaf 3055)],
  branch [(0, leaf 3065), (1, leaf 3057)],
  branch [(0, leaf 3054), (1, leaf 3055)],
  branch [(0, leaf 3058), (1, leaf 3059)],
  branch [(0, leaf 3068), (1, leaf 3069)],
  branch [(0, leaf 3066), (1, leaf 3067)],
  branch [(0, leaf 3061), (1, leaf 3062)],
  branch [(0, leaf 3063), (1, leaf 3064)],
  branch [(0, leaf 3054), (1, leaf 3055)],
  branch [(0, leaf 3070), (128, leaf 3071), (129, leaf 3072), (131, leaf 3073)],
  branch [(0, leaf 3026), (1, leaf 3027)],
  branch [(0, leaf 3028), (1, leaf 3029), (3, leaf 3030), (7, leaf 3031), (15, leaf 3009)],
  branch [(0, leaf 3032), (1, leaf 3033)],
  branch [(0, leaf 3034), (1, leaf 3035)],
  branch [(0, leaf 3036), (1, leaf 3021)],
  branch [(0, leaf 3010), (1, leaf 3011), (3, leaf 3012), (7, leaf 3013), (15, leaf 3014)],
  branch [(0, leaf 3015), (1, leaf 3016), (3, leaf 3017), (7, leaf 3018), (15, leaf 3019)],
  branch [(0, leaf 3074), (1, leaf 3075), (3, leaf 3076), (7, leaf 3077), (15, leaf 3078)],
  branch [(0, leaf 3022), (1, leaf 3035)],
  branch [(0, leaf 3079), (1, leaf 3021)],
  branch [(0, leaf 3005), (1, leaf 3006), (3, leaf 3007), (7, leaf 3008), (15, leaf 3009)],
  branch [(0, leaf 3032), (1, leaf 3033)],
  branch [(0, leaf 3034), (1, leaf 3035)],
  branch [(0, leaf 3010), (1, leaf 3011), (3, leaf 3012), (7, leaf 3013), (15, leaf 3014)],
  branch [(0, leaf 3015), (1, leaf 3016), (3, leaf 3017), (7, leaf 3018), (15, leaf 3019)],
  branch [(0, leaf 3074), (1, leaf 3075), (3, leaf 3076), (7, leaf 3077), (15, leaf 3078)],
  branch [(0, leaf 3022), (1, leaf 3035)],
  branch [(0, leaf 3079), (1, leaf 3021)],
  branch [(0, leaf 3020), (1, leaf 3021)],
  branch [(0, leaf 3010), (1, leaf 3011), (3, leaf 3012), (7, leaf 3013), (15, leaf 3014)],
  branch [(0, leaf 3015), (1, leaf 3016), (3, leaf 3017), (7, leaf 3018), (15, leaf 3019)],
  branch [(0, leaf 3022), (1, leaf 3023), (3, leaf 3024), (7, leaf 3025), (15, leaf 3019)],
  branch [(0, leaf 3079), (1, leaf 3080), (3, leaf 3081), (7, leaf 3082), (15, leaf 3078)],
  branch [(0, leaf 3020), (1, leaf 3083), (3, leaf 3084), (7, leaf 3085), (15, leaf 3086)],
  branch [(0, leaf 3037), (1, leaf 3038)],
  branch [(0, leaf 3026), (1, leaf 3027)],
  branch [(0, leaf 3039), (1, leaf 3040), (3, leaf 3041), (7, leaf 3042), (15, leaf 3009)],
  branch [(0, leaf 3032), (1, leaf 3033)],
  branch [(0, leaf 3034), (1, leaf 3035)],
  branch [(0, leaf 3036), (1, leaf 3021)],
  branch [(0, leaf 3026), (1, leaf 3027)],
  branch [(0, leaf 3028), (1, leaf 3029), (3, leaf 3030), (7, leaf 3031), (15, leaf 3009)],
  branch [(0, leaf 3032), (1, leaf 3033)],
  branch [(0, leaf 3034), (1, leaf 3035)],
  branch [(0, leaf 3036), (1, leaf 3021)],
  branch [(0, leaf 3005), (1, leaf 3006), (3, leaf 3007), (7, leaf 3008), (15, leaf 3009)],
  branch [(0, leaf 3032), (1, leaf 3033)],
  branch [(0, leaf 3034), (1, leaf 3035)],
  branch [(0, leaf 3036), (1, leaf 3021)],
  branch [(0, leaf 3010), (1, leaf 3011), (3, leaf 3012), (7, leaf 3013), (15, leaf 3014)],
  branch [(0, leaf 3015), (1, leaf 3016), (3, leaf 3017), (7, leaf 3018), (15, leaf 3019)],
  branch [(0, leaf 3074), (1, leaf 3075), (3, leaf 3076), (7, leaf 3077), (15, leaf 3078)],
  branch [(0, leaf 3022), (1, leaf 3035)],
  branch [(0, leaf 3079), (1, leaf 3021)],
  branch [(0, leaf 3020), (1, leaf 3021)],
  branch [(0, leaf 3043), (1, leaf 3044)],
  branch [(0, leaf 3037), (1, leaf 3038)],
  branch [(0, leaf 3026), (1, leaf 3027)],
  branch [(0, leaf 3045), (1, leaf 3087), (2, leaf 3047), (3, leaf 3088), (7, leaf 3089), (15, leaf 3009)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 4 8 (catalog8 i) (roots.getD (i - 1920) (leaf 0))

private theorem checked1920_1924 (i : Nat) (hl : 1920 ≤ i) (hh : i < 1924) :
    checkRoot i = true :=
  checkBlock_sound (start := 1920) (count := 4) rfl i hl hh
private theorem checked1924_1928 (i : Nat) (hl : 1924 ≤ i) (hh : i < 1928) :
    checkRoot i = true :=
  checkBlock_sound (start := 1924) (count := 4) rfl i hl hh
private theorem checked1920_1928 (i : Nat) (hl : 1920 ≤ i) (hh : i < 1928) :
    checkRoot i = true :=
  replay_split checked1920_1924 checked1924_1928 i hl hh
private theorem checked1928_1932 (i : Nat) (hl : 1928 ≤ i) (hh : i < 1932) :
    checkRoot i = true :=
  checkBlock_sound (start := 1928) (count := 4) rfl i hl hh
private theorem checked1932_1936 (i : Nat) (hl : 1932 ≤ i) (hh : i < 1936) :
    checkRoot i = true :=
  checkBlock_sound (start := 1932) (count := 4) rfl i hl hh
private theorem checked1928_1936 (i : Nat) (hl : 1928 ≤ i) (hh : i < 1936) :
    checkRoot i = true :=
  replay_split checked1928_1932 checked1932_1936 i hl hh
private theorem checked1920_1936 (i : Nat) (hl : 1920 ≤ i) (hh : i < 1936) :
    checkRoot i = true :=
  replay_split checked1920_1928 checked1928_1936 i hl hh
private theorem checked1936_1940 (i : Nat) (hl : 1936 ≤ i) (hh : i < 1940) :
    checkRoot i = true :=
  checkBlock_sound (start := 1936) (count := 4) rfl i hl hh
private theorem checked1940_1944 (i : Nat) (hl : 1940 ≤ i) (hh : i < 1944) :
    checkRoot i = true :=
  checkBlock_sound (start := 1940) (count := 4) rfl i hl hh
private theorem checked1936_1944 (i : Nat) (hl : 1936 ≤ i) (hh : i < 1944) :
    checkRoot i = true :=
  replay_split checked1936_1940 checked1940_1944 i hl hh
private theorem checked1944_1948 (i : Nat) (hl : 1944 ≤ i) (hh : i < 1948) :
    checkRoot i = true :=
  checkBlock_sound (start := 1944) (count := 4) rfl i hl hh
private theorem checked1948_1952 (i : Nat) (hl : 1948 ≤ i) (hh : i < 1952) :
    checkRoot i = true :=
  checkBlock_sound (start := 1948) (count := 4) rfl i hl hh
private theorem checked1944_1952 (i : Nat) (hl : 1944 ≤ i) (hh : i < 1952) :
    checkRoot i = true :=
  replay_split checked1944_1948 checked1948_1952 i hl hh
private theorem checked1936_1952 (i : Nat) (hl : 1936 ≤ i) (hh : i < 1952) :
    checkRoot i = true :=
  replay_split checked1936_1944 checked1944_1952 i hl hh
private theorem checked1920_1952 (i : Nat) (hl : 1920 ≤ i) (hh : i < 1952) :
    checkRoot i = true :=
  replay_split checked1920_1936 checked1936_1952 i hl hh
private theorem checked1952_1956 (i : Nat) (hl : 1952 ≤ i) (hh : i < 1956) :
    checkRoot i = true :=
  checkBlock_sound (start := 1952) (count := 4) rfl i hl hh
private theorem checked1956_1960 (i : Nat) (hl : 1956 ≤ i) (hh : i < 1960) :
    checkRoot i = true :=
  checkBlock_sound (start := 1956) (count := 4) rfl i hl hh
private theorem checked1952_1960 (i : Nat) (hl : 1952 ≤ i) (hh : i < 1960) :
    checkRoot i = true :=
  replay_split checked1952_1956 checked1956_1960 i hl hh
private theorem checked1960_1964 (i : Nat) (hl : 1960 ≤ i) (hh : i < 1964) :
    checkRoot i = true :=
  checkBlock_sound (start := 1960) (count := 4) rfl i hl hh
private theorem checked1964_1968 (i : Nat) (hl : 1964 ≤ i) (hh : i < 1968) :
    checkRoot i = true :=
  checkBlock_sound (start := 1964) (count := 4) rfl i hl hh
private theorem checked1960_1968 (i : Nat) (hl : 1960 ≤ i) (hh : i < 1968) :
    checkRoot i = true :=
  replay_split checked1960_1964 checked1964_1968 i hl hh
private theorem checked1952_1968 (i : Nat) (hl : 1952 ≤ i) (hh : i < 1968) :
    checkRoot i = true :=
  replay_split checked1952_1960 checked1960_1968 i hl hh
private theorem checked1968_1972 (i : Nat) (hl : 1968 ≤ i) (hh : i < 1972) :
    checkRoot i = true :=
  checkBlock_sound (start := 1968) (count := 4) rfl i hl hh
private theorem checked1972_1976 (i : Nat) (hl : 1972 ≤ i) (hh : i < 1976) :
    checkRoot i = true :=
  checkBlock_sound (start := 1972) (count := 4) rfl i hl hh
private theorem checked1968_1976 (i : Nat) (hl : 1968 ≤ i) (hh : i < 1976) :
    checkRoot i = true :=
  replay_split checked1968_1972 checked1972_1976 i hl hh
private theorem checked1976_1980 (i : Nat) (hl : 1976 ≤ i) (hh : i < 1980) :
    checkRoot i = true :=
  checkBlock_sound (start := 1976) (count := 4) rfl i hl hh
private theorem checked1980_1984 (i : Nat) (hl : 1980 ≤ i) (hh : i < 1984) :
    checkRoot i = true :=
  checkBlock_sound (start := 1980) (count := 4) rfl i hl hh
private theorem checked1976_1984 (i : Nat) (hl : 1976 ≤ i) (hh : i < 1984) :
    checkRoot i = true :=
  replay_split checked1976_1980 checked1980_1984 i hl hh
private theorem checked1968_1984 (i : Nat) (hl : 1968 ≤ i) (hh : i < 1984) :
    checkRoot i = true :=
  replay_split checked1968_1976 checked1976_1984 i hl hh
private theorem checked1952_1984 (i : Nat) (hl : 1952 ≤ i) (hh : i < 1984) :
    checkRoot i = true :=
  replay_split checked1952_1968 checked1968_1984 i hl hh
private theorem checked1920_1984 (i : Nat) (hl : 1920 ≤ i) (hh : i < 1984) :
    checkRoot i = true :=
  replay_split checked1920_1952 checked1952_1984 i hl hh
private theorem checked1984_1988 (i : Nat) (hl : 1984 ≤ i) (hh : i < 1988) :
    checkRoot i = true :=
  checkBlock_sound (start := 1984) (count := 4) rfl i hl hh
private theorem checked1988_1992 (i : Nat) (hl : 1988 ≤ i) (hh : i < 1992) :
    checkRoot i = true :=
  checkBlock_sound (start := 1988) (count := 4) rfl i hl hh
private theorem checked1984_1992 (i : Nat) (hl : 1984 ≤ i) (hh : i < 1992) :
    checkRoot i = true :=
  replay_split checked1984_1988 checked1988_1992 i hl hh
private theorem checked1992_1996 (i : Nat) (hl : 1992 ≤ i) (hh : i < 1996) :
    checkRoot i = true :=
  checkBlock_sound (start := 1992) (count := 4) rfl i hl hh
private theorem checked1996_2000 (i : Nat) (hl : 1996 ≤ i) (hh : i < 2000) :
    checkRoot i = true :=
  checkBlock_sound (start := 1996) (count := 4) rfl i hl hh
private theorem checked1992_2000 (i : Nat) (hl : 1992 ≤ i) (hh : i < 2000) :
    checkRoot i = true :=
  replay_split checked1992_1996 checked1996_2000 i hl hh
private theorem checked1984_2000 (i : Nat) (hl : 1984 ≤ i) (hh : i < 2000) :
    checkRoot i = true :=
  replay_split checked1984_1992 checked1992_2000 i hl hh
private theorem checked2000_2004 (i : Nat) (hl : 2000 ≤ i) (hh : i < 2004) :
    checkRoot i = true :=
  checkBlock_sound (start := 2000) (count := 4) rfl i hl hh
private theorem checked2004_2008 (i : Nat) (hl : 2004 ≤ i) (hh : i < 2008) :
    checkRoot i = true :=
  checkBlock_sound (start := 2004) (count := 4) rfl i hl hh
private theorem checked2000_2008 (i : Nat) (hl : 2000 ≤ i) (hh : i < 2008) :
    checkRoot i = true :=
  replay_split checked2000_2004 checked2004_2008 i hl hh
private theorem checked2008_2012 (i : Nat) (hl : 2008 ≤ i) (hh : i < 2012) :
    checkRoot i = true :=
  checkBlock_sound (start := 2008) (count := 4) rfl i hl hh
private theorem checked2012_2016 (i : Nat) (hl : 2012 ≤ i) (hh : i < 2016) :
    checkRoot i = true :=
  checkBlock_sound (start := 2012) (count := 4) rfl i hl hh
private theorem checked2008_2016 (i : Nat) (hl : 2008 ≤ i) (hh : i < 2016) :
    checkRoot i = true :=
  replay_split checked2008_2012 checked2012_2016 i hl hh
private theorem checked2000_2016 (i : Nat) (hl : 2000 ≤ i) (hh : i < 2016) :
    checkRoot i = true :=
  replay_split checked2000_2008 checked2008_2016 i hl hh
private theorem checked1984_2016 (i : Nat) (hl : 1984 ≤ i) (hh : i < 2016) :
    checkRoot i = true :=
  replay_split checked1984_2000 checked2000_2016 i hl hh
private theorem checked2016_2020 (i : Nat) (hl : 2016 ≤ i) (hh : i < 2020) :
    checkRoot i = true :=
  checkBlock_sound (start := 2016) (count := 4) rfl i hl hh
private theorem checked2020_2024 (i : Nat) (hl : 2020 ≤ i) (hh : i < 2024) :
    checkRoot i = true :=
  checkBlock_sound (start := 2020) (count := 4) rfl i hl hh
private theorem checked2016_2024 (i : Nat) (hl : 2016 ≤ i) (hh : i < 2024) :
    checkRoot i = true :=
  replay_split checked2016_2020 checked2020_2024 i hl hh
private theorem checked2024_2028 (i : Nat) (hl : 2024 ≤ i) (hh : i < 2028) :
    checkRoot i = true :=
  checkBlock_sound (start := 2024) (count := 4) rfl i hl hh
private theorem checked2028_2032 (i : Nat) (hl : 2028 ≤ i) (hh : i < 2032) :
    checkRoot i = true :=
  checkBlock_sound (start := 2028) (count := 4) rfl i hl hh
private theorem checked2024_2032 (i : Nat) (hl : 2024 ≤ i) (hh : i < 2032) :
    checkRoot i = true :=
  replay_split checked2024_2028 checked2028_2032 i hl hh
private theorem checked2016_2032 (i : Nat) (hl : 2016 ≤ i) (hh : i < 2032) :
    checkRoot i = true :=
  replay_split checked2016_2024 checked2024_2032 i hl hh
private theorem checked2032_2036 (i : Nat) (hl : 2032 ≤ i) (hh : i < 2036) :
    checkRoot i = true :=
  checkBlock_sound (start := 2032) (count := 4) rfl i hl hh
private theorem checked2036_2040 (i : Nat) (hl : 2036 ≤ i) (hh : i < 2040) :
    checkRoot i = true :=
  checkBlock_sound (start := 2036) (count := 4) rfl i hl hh
private theorem checked2032_2040 (i : Nat) (hl : 2032 ≤ i) (hh : i < 2040) :
    checkRoot i = true :=
  replay_split checked2032_2036 checked2036_2040 i hl hh
private theorem checked2040_2044 (i : Nat) (hl : 2040 ≤ i) (hh : i < 2044) :
    checkRoot i = true :=
  checkBlock_sound (start := 2040) (count := 4) rfl i hl hh
private theorem checked2044_2048 (i : Nat) (hl : 2044 ≤ i) (hh : i < 2048) :
    checkRoot i = true :=
  checkBlock_sound (start := 2044) (count := 4) rfl i hl hh
private theorem checked2040_2048 (i : Nat) (hl : 2040 ≤ i) (hh : i < 2048) :
    checkRoot i = true :=
  replay_split checked2040_2044 checked2044_2048 i hl hh
private theorem checked2032_2048 (i : Nat) (hl : 2032 ≤ i) (hh : i < 2048) :
    checkRoot i = true :=
  replay_split checked2032_2040 checked2040_2048 i hl hh
private theorem checked2016_2048 (i : Nat) (hl : 2016 ≤ i) (hh : i < 2048) :
    checkRoot i = true :=
  replay_split checked2016_2032 checked2032_2048 i hl hh
private theorem checked1984_2048 (i : Nat) (hl : 1984 ≤ i) (hh : i < 2048) :
    checkRoot i = true :=
  replay_split checked1984_2016 checked2016_2048 i hl hh
private theorem checked1920_2048 (i : Nat) (hl : 1920 ≤ i) (hh : i < 2048) :
    checkRoot i = true :=
  replay_split checked1920_1984 checked1984_2048 i hl hh

theorem covered (i : Nat) (hl : 1920 ≤ i)
    (hh : i < 2048) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns_checked (YoshidaTen.catalog_bound i) (checked1920_2048 i hl hh)

set_option linter.style.longLine.maxLineLength 107

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots1920
