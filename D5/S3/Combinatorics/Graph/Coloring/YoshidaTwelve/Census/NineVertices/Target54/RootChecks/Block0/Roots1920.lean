/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block0/Roots1920
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block0/Roots1920.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Data

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots1920

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 3122), (1, leaf 3123)],
  branch [(0, leaf 3124), (1, leaf 3115)],
  branch [(0, leaf 3116), (1, leaf 3221)],
  branch [(0, leaf 3125), (1, leaf 3102)],
  branch [(0, leaf 3128), (128, leaf 3234), (129, leaf 3130), (131, leaf 3235)],
  branch [(0, leaf 3236), (1, leaf 3237), (3, leaf 3238), (7, leaf 3239), (15, leaf 3240)],
  branch [(0, leaf 3241), (1, leaf 3242), (3, leaf 3243), (7, leaf 3244), (15, leaf 3245)],
  branch [(0, leaf 3246), (1, leaf 3247), (3, leaf 3248), (7, leaf 3249), (15, leaf 3250)],
  branch [(0, leaf 3251), (1, leaf 3252)],
  branch [(0, leaf 3253), (1, leaf 3254), (3, leaf 3255), (7, leaf 3256), (15, leaf 3250)],
  branch [(0, leaf 3257), (1, leaf 3258)],
  branch [(0, leaf 3259), (1, leaf 3260), (3, leaf 3261), (7, leaf 3262), (15, leaf 3240)],
  branch [(0, leaf 3263), (1, leaf 3264)],
  branch [(0, leaf 3265), (1, leaf 3266)],
  branch [(0, leaf 3236), (1, leaf 3237), (3, leaf 3238), (7, leaf 3239), (15, leaf 3240)],
  branch [(0, leaf 3263), (1, leaf 3264)],
  branch [(0, leaf 3265), (1, leaf 3266)],
  branch [(0, leaf 3267), (1, leaf 3252)],
  branch [(0, leaf 3241), (1, leaf 3242), (3, leaf 3243), (7, leaf 3244), (15, leaf 3245)],
  branch [(0, leaf 3246), (1, leaf 3247), (3, leaf 3248), (7, leaf 3249), (15, leaf 3250)],
  branch [(0, leaf 3253), (1, leaf 3266)],
  branch [(0, leaf 3241), (1, leaf 3242), (3, leaf 3243), (7, leaf 3244), (15, leaf 3245)],
  branch [(0, leaf 3246), (1, leaf 3247), (3, leaf 3248), (7, leaf 3249), (15, leaf 3250)],
  branch [(0, leaf 3268), (1, leaf 3269)],
  branch [(0, leaf 3257), (1, leaf 3258)],
  branch [(0, leaf 3270), (1, leaf 3271), (3, leaf 3272), (7, leaf 3273), (15, leaf 3240)],
  branch [(0, leaf 3263), (1, leaf 3264)],
  branch [(0, leaf 3265), (1, leaf 3266)],
  branch [(0, leaf 3257), (1, leaf 3258)],
  branch [(0, leaf 3259), (1, leaf 3260), (3, leaf 3261), (7, leaf 3262), (15, leaf 3240)],
  branch [(0, leaf 3263), (1, leaf 3264)],
  branch [(0, leaf 3265), (1, leaf 3266)],
  branch [(0, leaf 3236), (1, leaf 3237), (3, leaf 3238), (7, leaf 3239), (15, leaf 3240)],
  branch [(0, leaf 3263), (1, leaf 3264)],
  branch [(0, leaf 3265), (1, leaf 3266)],
  branch [(0, leaf 3267), (1, leaf 3252)],
  branch [(0, leaf 3241), (1, leaf 3242), (3, leaf 3243), (7, leaf 3244), (15, leaf 3245)],
  branch [(0, leaf 3246), (1, leaf 3247), (3, leaf 3248), (7, leaf 3249), (15, leaf 3250)],
  branch [(0, leaf 3253), (1, leaf 3266)],
  branch [(0, leaf 3274), (1, leaf 3275)],
  branch [(0, leaf 3268), (1, leaf 3269)],
  branch [(0, leaf 3257), (1, leaf 3258)],
  branch [(0, leaf 3276), (1, leaf 3277), (2, leaf 3278), (3, leaf 3279), (7, leaf 3280), (15, leaf 3240)],
  branch [(0, leaf 3263), (1, leaf 3264)],
  branch [(0, leaf 3265), (1, leaf 3266)],
  branch [(0, leaf 3281), (128, leaf 3282), (129, leaf 3283), (131, leaf 3284)],
  branch [(0, leaf 3285), (1, leaf 3286)],
  branch [(0, leaf 3287), (1, leaf 3288)],
  branch [(0, leaf 3289), (1, leaf 3290)],
  branch [(0, leaf 3289), (1, leaf 3291)],
  branch [(0, leaf 3292), (1, leaf 3293)],
  branch [(0, leaf 3294), (1, leaf 3295)],
  branch [(0, leaf 3285), (1, leaf 3286)],
  branch [(0, leaf 3294), (1, leaf 3295)],
  branch [(0, leaf 3285), (1, leaf 3286)],
  branch [(0, leaf 3287), (1, leaf 3288)],
  branch [(0, leaf 3285), (1, leaf 3286)],
  branch [(0, leaf 3289), (1, leaf 3290)],
  branch [(0, leaf 3294), (1, leaf 3295)],
  branch [(0, leaf 3285), (1, leaf 3286)],
  branch [(0, leaf 3289), (1, leaf 3296), (3, leaf 3297)],
  branch [(0, leaf 3298), (1, leaf 3293)],
  branch [(0, leaf 3292), (1, leaf 3293)],
  branch [(0, leaf 3294), (1, leaf 3295)],
  branch [(0, leaf 3285), (1, leaf 3286)],
  branch [(0, leaf 3292), (1, leaf 3293)],
  branch [(0, leaf 3294), (1, leaf 3295)],
  branch [(0, leaf 3285), (1, leaf 3286)],
  branch [(0, leaf 3294), (1, leaf 3295)],
  branch [(0, leaf 3285), (1, leaf 3286)],
  branch [(0, leaf 3287), (1, leaf 3288)],
  branch [(0, leaf 3285), (1, leaf 3286)],
  branch [(0, leaf 3289), (1, leaf 3290)],
  branch [(0, leaf 3299), (1, leaf 3293)],
  branch [(0, leaf 3298), (1, leaf 3293)],
  branch [(0, leaf 3292), (1, leaf 3293)],
  branch [(0, leaf 3294), (1, leaf 3295)],
  branch [(0, leaf 3285), (1, leaf 3286)],
  branch [(0, leaf 3300), (128, leaf 3301)],
  branch [(0, leaf 3302), (1, leaf 3258)],
  branch [(0, leaf 3303), (1, leaf 3304), (3, leaf 3305), (7, leaf 3306), (15, leaf 3240)],
  branch [(0, leaf 3307), (1, leaf 3308)],
  branch [(0, leaf 3309), (1, leaf 3195)],
  branch [(0, leaf 3310), (1, leaf 3197)],
  branch [(0, leaf 3311), (1, leaf 3312), (3, leaf 3313), (7, leaf 3314), (15, leaf 3315)],
  branch [(0, leaf 3316), (1, leaf 3317), (3, leaf 3318), (7, leaf 3319), (15, leaf 3320)],
  branch [(0, leaf 3321), (1, leaf 3322), (3, leaf 3323), (7, leaf 3324), (15, leaf 3325)],
  branch [(0, leaf 3326), (1, leaf 3195)],
  branch [(0, leaf 3327), (1, leaf 3197)],
  branch [(0, leaf 3328), (1, leaf 3329), (3, leaf 3330), (7, leaf 3331), (15, leaf 3240)],
  branch [(0, leaf 3307), (1, leaf 3308)],
  branch [(0, leaf 3309), (1, leaf 3195)],
  branch [(0, leaf 3311), (1, leaf 3312), (3, leaf 3313), (7, leaf 3314), (15, leaf 3315)],
  branch [(0, leaf 3316), (1, leaf 3317), (3, leaf 3318), (7, leaf 3319), (15, leaf 3320)],
  branch [(0, leaf 3321), (1, leaf 3322), (3, leaf 3323), (7, leaf 3324), (15, leaf 3325)],
  branch [(0, leaf 3326), (1, leaf 3195)],
  branch [(0, leaf 3327), (1, leaf 3197)],
  branch [(0, leaf 3332), (1, leaf 3197)],
  branch [(0, leaf 3311), (1, leaf 3312), (3, leaf 3313), (7, leaf 3314), (15, leaf 3315)],
  branch [(0, leaf 3316), (1, leaf 3317), (3, leaf 3318), (7, leaf 3319), (15, leaf 3320)],
  branch [(0, leaf 3326), (1, leaf 3333), (3, leaf 3334), (7, leaf 3335), (15, leaf 3320)],
  branch [(0, leaf 3327), (1, leaf 3336), (3, leaf 3337), (7, leaf 3338), (15, leaf 3325)],
  branch [(0, leaf 3332), (1, leaf 3339), (3, leaf 3340), (7, leaf 3341), (15, leaf 3342)],
  branch [(0, leaf 3343), (1, leaf 3344)],
  branch [(0, leaf 3302), (1, leaf 3258)],
  branch [(0, leaf 3345), (1, leaf 3346), (3, leaf 3347), (7, leaf 3348), (15, leaf 3240)],
  branch [(0, leaf 3307), (1, leaf 3308)],
  branch [(0, leaf 3309), (1, leaf 3195)],
  branch [(0, leaf 3310), (1, leaf 3197)],
  branch [(0, leaf 3302), (1, leaf 3258)],
  branch [(0, leaf 3303), (1, leaf 3304), (3, leaf 3305), (7, leaf 3306), (15, leaf 3240)],
  branch [(0, leaf 3307), (1, leaf 3308)],
  branch [(0, leaf 3309), (1, leaf 3195)],
  branch [(0, leaf 3310), (1, leaf 3197)],
  branch [(0, leaf 3328), (1, leaf 3329), (3, leaf 3330), (7, leaf 3331), (15, leaf 3240)],
  branch [(0, leaf 3307), (1, leaf 3308)],
  branch [(0, leaf 3309), (1, leaf 3195)],
  branch [(0, leaf 3310), (1, leaf 3197)],
  branch [(0, leaf 3311), (1, leaf 3312), (3, leaf 3313), (7, leaf 3314), (15, leaf 3315)],
  branch [(0, leaf 3316), (1, leaf 3317), (3, leaf 3318), (7, leaf 3319), (15, leaf 3320)],
  branch [(0, leaf 3321), (1, leaf 3322), (3, leaf 3323), (7, leaf 3324), (15, leaf 3325)],
  branch [(0, leaf 3326), (1, leaf 3195)],
  branch [(0, leaf 3327), (1, leaf 3197)],
  branch [(0, leaf 3332), (1, leaf 3197)],
  branch [(0, leaf 3349), (1, leaf 3275)],
  branch [(0, leaf 3343), (1, leaf 3344)],
  branch [(0, leaf 3302), (1, leaf 3258)],
  branch [(0, leaf 3350), (1, leaf 3277), (2, leaf 3278), (3, leaf 3279), (7, leaf 3351), (15, leaf 3240)]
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

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 1920 ≤ i)
    (hh : i < 2048) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked1920_2048 i hl hh)

set_option linter.style.longLine.maxLineLength 107

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots1920
