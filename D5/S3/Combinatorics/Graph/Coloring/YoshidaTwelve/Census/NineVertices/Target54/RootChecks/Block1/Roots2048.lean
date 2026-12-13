/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block1/Roots2048
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block1/Roots2048.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Data

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots2048

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 3307), (1, leaf 3308)],
  branch [(0, leaf 3309), (1, leaf 3195)],
  branch [(0, leaf 3310), (1, leaf 3197)],
  branch [(0, leaf 3352), (128, leaf 3353), (129, leaf 3354), (131, leaf 3355)],
  branch [(0, leaf 3356), (1, leaf 3062)],
  branch [(0, leaf 3357), (1, leaf 3358), (3, leaf 3359), (7, leaf 3360), (15, leaf 3045)],
  branch [(0, leaf 3361), (1, leaf 3068)],
  branch [(0, leaf 3362), (1, leaf 3363), (3, leaf 3364), (7, leaf 3044), (15, leaf 3045)],
  branch [(0, leaf 3361), (1, leaf 3068)],
  branch [(0, leaf 3365), (1, leaf 3366), (3, leaf 3048)],
  branch [(0, leaf 3367), (1, leaf 3368), (3, leaf 3369), (7, leaf 3370), (15, leaf 3053)],
  branch [(0, leaf 3371), (1, leaf 3055)],
  branch [(0, leaf 3367), (1, leaf 3368), (3, leaf 3369), (7, leaf 3370), (15, leaf 3053)],
  branch [(0, leaf 3372), (1, leaf 3373), (3, leaf 3374), (7, leaf 3375), (15, leaf 3060)],
  branch [(0, leaf 3371), (1, leaf 3055)],
  branch [(0, leaf 3376), (1, leaf 3377), (3, leaf 3048)],
  branch [(0, leaf 3371), (1, leaf 3378), (3, leaf 3379), (7, leaf 3380), (15, leaf 3381)],
  branch [(0, leaf 3382), (1, leaf 3071)],
  branch [(0, leaf 3356), (1, leaf 3062)],
  branch [(0, leaf 3383), (1, leaf 3384), (3, leaf 3385), (7, leaf 3386), (15, leaf 3045)],
  branch [(0, leaf 3361), (1, leaf 3068)],
  branch [(0, leaf 3362), (1, leaf 3363), (3, leaf 3364), (7, leaf 3044), (15, leaf 3045)],
  branch [(0, leaf 3361), (1, leaf 3068)],
  branch [(0, leaf 3365), (1, leaf 3366), (3, leaf 3048)],
  branch [(0, leaf 3367), (1, leaf 3368), (3, leaf 3369), (7, leaf 3370), (15, leaf 3053)],
  branch [(0, leaf 3371), (1, leaf 3055)],
  branch [(0, leaf 3387), (1, leaf 3078)],
  branch [(0, leaf 3356), (1, leaf 3062)],
  branch [(0, leaf 3388), (1, leaf 3080), (2, leaf 3081), (3, leaf 3082), (7, leaf 3083), (15, leaf 3045)],
  branch [(0, leaf 3361), (1, leaf 3068)],
  branch [(0, leaf 3389), (128, leaf 3085), (129, leaf 3086), (131, leaf 3087), (135, leaf 3088), (143, leaf 3390)],
  branch [(0, leaf 3391), (1, leaf 3392)],
  branch [(0, leaf 3393), (1, leaf 3295)],
  branch [(0, leaf 3394), (1, leaf 3395)],
  branch [(0, leaf 3396), (1, leaf 3288)],
  branch [(0, leaf 3397), (1, leaf 3295)],
  branch [(0, leaf 3394), (1, leaf 3395)],
  branch [(0, leaf 3396), (1, leaf 3288)],
  branch [(0, leaf 3398), (1, leaf 3395)],
  branch [(0, leaf 3399), (1, leaf 3288)],
  branch [(0, leaf 3400), (1, leaf 3401)],
  branch [(0, leaf 3402), (1, leaf 3288)],
  branch [(0, leaf 3397), (1, leaf 3295)],
  branch [(0, leaf 3394), (1, leaf 3395)],
  branch [(0, leaf 3396), (1, leaf 3288)],
  branch [(0, leaf 3398), (1, leaf 3395)],
  branch [(0, leaf 3399), (1, leaf 3288)],
  branch [(0, leaf 3400), (1, leaf 3401)],
  branch [(0, leaf 3402), (1, leaf 3288)],
  branch [(0, leaf 3398), (1, leaf 3395)],
  branch [(0, leaf 3400), (1, leaf 3403), (3, leaf 3404)],
  branch [(0, leaf 3400), (1, leaf 3401)],
  branch [(0, leaf 3402), (1, leaf 3288)],
  branch [(0, leaf 3405), (1, leaf 3406)],
  branch [(0, leaf 3407), (1, leaf 3408)],
  branch [(0, leaf 3391), (1, leaf 3392)],
  branch [(0, leaf 3393), (1, leaf 3295)],
  branch [(0, leaf 3394), (1, leaf 3395)],
  branch [(0, leaf 3396), (1, leaf 3288)],
  branch [(0, leaf 3391), (1, leaf 3392)],
  branch [(0, leaf 3393), (1, leaf 3295)],
  branch [(0, leaf 3394), (1, leaf 3395)],
  branch [(0, leaf 3396), (1, leaf 3288)],
  branch [(0, leaf 3397), (1, leaf 3295)],
  branch [(0, leaf 3394), (1, leaf 3395)],
  branch [(0, leaf 3396), (1, leaf 3288)],
  branch [(0, leaf 3398), (1, leaf 3395)],
  branch [(0, leaf 3399), (1, leaf 3288)],
  branch [(0, leaf 3400), (1, leaf 3401)],
  branch [(0, leaf 3402), (1, leaf 3288)],
  branch [(0, leaf 3409), (1, leaf 3410)],
  branch [(0, leaf 3407), (1, leaf 3408)],
  branch [(0, leaf 3391), (1, leaf 3392)],
  branch [(0, leaf 3393), (1, leaf 3295)],
  branch [(0, leaf 3394), (1, leaf 3395)],
  branch [(0, leaf 3396), (1, leaf 3288)],
  branch [(0, leaf 3411), (128, leaf 3412), (129, leaf 3413), (131, leaf 3414)],
  branch [(0, leaf 3415), (1, leaf 3115)],
  branch [(0, leaf 3416), (1, leaf 3096)],
  branch [(0, leaf 3417), (1, leaf 3091)],
  branch [(0, leaf 3416), (1, leaf 3096)],
  branch [(0, leaf 3418), (1, leaf 3102)],
  branch [(0, leaf 3417), (1, leaf 3091)],
  branch [(0, leaf 3419), (1, leaf 3420), (3, leaf 3100)],
  branch [(0, leaf 3421), (1, leaf 3102)],
  branch [(0, leaf 3417), (1, leaf 3091)],
  branch [(0, leaf 3422), (1, leaf 3105)],
  branch [(0, leaf 3421), (1, leaf 3102)],
  branch [(0, leaf 3417), (1, leaf 3091)],
  branch [(0, leaf 3423), (1, leaf 3424), (3, leaf 3094)],
  branch [(0, leaf 3422), (1, leaf 3425)],
  branch [(0, leaf 3426), (1, leaf 3123)],
  branch [(0, leaf 3415), (1, leaf 3115)],
  branch [(0, leaf 3416), (1, leaf 3096)],
  branch [(0, leaf 3418), (1, leaf 3102)],
  branch [(0, leaf 3417), (1, leaf 3091)],
  branch [(0, leaf 3416), (1, leaf 3096)],
  branch [(0, leaf 3417), (1, leaf 3091)],
  branch [(0, leaf 3419), (1, leaf 3420), (3, leaf 3100)],
  branch [(0, leaf 3421), (1, leaf 3102)],
  branch [(0, leaf 3417), (1, leaf 3091)],
  branch [(0, leaf 3427), (1, leaf 3127)],
  branch [(0, leaf 3415), (1, leaf 3115)],
  branch [(0, leaf 3416), (1, leaf 3096)],
  branch [(0, leaf 3417), (1, leaf 3091)],
  branch [(0, leaf 3428), (128, leaf 3429), (129, leaf 3130), (131, leaf 3430)],
  branch [(0, leaf 3391), (1, leaf 3431)],
  branch [(0, leaf 3432), (1, leaf 3433), (3, leaf 3434), (7, leaf 3435), (15, leaf 3436)],
  branch [(0, leaf 3437), (1, leaf 3438)],
  branch [(0, leaf 3439), (1, leaf 3440), (3, leaf 3441), (7, leaf 3442), (15, leaf 3436)],
  branch [(0, leaf 3437), (1, leaf 3438)],
  branch [(0, leaf 3398), (1, leaf 3443), (3, leaf 3444), (7, leaf 3445), (15, leaf 3446)],
  branch [(0, leaf 3447), (1, leaf 3448)],
  branch [(0, leaf 3439), (1, leaf 3440), (3, leaf 3441), (7, leaf 3442), (15, leaf 3436)],
  branch [(0, leaf 3398), (1, leaf 3443), (3, leaf 3444), (7, leaf 3445), (15, leaf 3446)],
  branch [(0, leaf 3447), (1, leaf 3448)],
  branch [(0, leaf 3447), (1, leaf 3403), (3, leaf 3449), (7, leaf 3450), (15, leaf 3451)],
  branch [(0, leaf 3407), (1, leaf 3452)],
  branch [(0, leaf 3391), (1, leaf 3431)],
  branch [(0, leaf 3453), (1, leaf 3454), (3, leaf 3455), (7, leaf 3456), (15, leaf 3436)],
  branch [(0, leaf 3437), (1, leaf 3438)],
  branch [(0, leaf 3391), (1, leaf 3431)],
  branch [(0, leaf 3432), (1, leaf 3433), (3, leaf 3434), (7, leaf 3435), (15, leaf 3436)],
  branch [(0, leaf 3437), (1, leaf 3438)],
  branch [(0, leaf 3439), (1, leaf 3440), (3, leaf 3441), (7, leaf 3442), (15, leaf 3436)],
  branch [(0, leaf 3437), (1, leaf 3438)],
  branch [(0, leaf 3396), (1, leaf 3457)],
  branch [(0, leaf 3398), (1, leaf 3443), (3, leaf 3444), (7, leaf 3445), (15, leaf 3446)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 4 8 (catalog8 i) (roots.getD (i - 2048) (leaf 0))

private theorem checked2048_2052 (i : Nat) (hl : 2048 ≤ i) (hh : i < 2052) :
    checkRoot i = true :=
  checkBlock_sound (start := 2048) (count := 4) rfl i hl hh
private theorem checked2052_2056 (i : Nat) (hl : 2052 ≤ i) (hh : i < 2056) :
    checkRoot i = true :=
  checkBlock_sound (start := 2052) (count := 4) rfl i hl hh
private theorem checked2048_2056 (i : Nat) (hl : 2048 ≤ i) (hh : i < 2056) :
    checkRoot i = true :=
  replay_split checked2048_2052 checked2052_2056 i hl hh
private theorem checked2056_2060 (i : Nat) (hl : 2056 ≤ i) (hh : i < 2060) :
    checkRoot i = true :=
  checkBlock_sound (start := 2056) (count := 4) rfl i hl hh
private theorem checked2060_2064 (i : Nat) (hl : 2060 ≤ i) (hh : i < 2064) :
    checkRoot i = true :=
  checkBlock_sound (start := 2060) (count := 4) rfl i hl hh
private theorem checked2056_2064 (i : Nat) (hl : 2056 ≤ i) (hh : i < 2064) :
    checkRoot i = true :=
  replay_split checked2056_2060 checked2060_2064 i hl hh
private theorem checked2048_2064 (i : Nat) (hl : 2048 ≤ i) (hh : i < 2064) :
    checkRoot i = true :=
  replay_split checked2048_2056 checked2056_2064 i hl hh
private theorem checked2064_2068 (i : Nat) (hl : 2064 ≤ i) (hh : i < 2068) :
    checkRoot i = true :=
  checkBlock_sound (start := 2064) (count := 4) rfl i hl hh
private theorem checked2068_2072 (i : Nat) (hl : 2068 ≤ i) (hh : i < 2072) :
    checkRoot i = true :=
  checkBlock_sound (start := 2068) (count := 4) rfl i hl hh
private theorem checked2064_2072 (i : Nat) (hl : 2064 ≤ i) (hh : i < 2072) :
    checkRoot i = true :=
  replay_split checked2064_2068 checked2068_2072 i hl hh
private theorem checked2072_2076 (i : Nat) (hl : 2072 ≤ i) (hh : i < 2076) :
    checkRoot i = true :=
  checkBlock_sound (start := 2072) (count := 4) rfl i hl hh
private theorem checked2076_2080 (i : Nat) (hl : 2076 ≤ i) (hh : i < 2080) :
    checkRoot i = true :=
  checkBlock_sound (start := 2076) (count := 4) rfl i hl hh
private theorem checked2072_2080 (i : Nat) (hl : 2072 ≤ i) (hh : i < 2080) :
    checkRoot i = true :=
  replay_split checked2072_2076 checked2076_2080 i hl hh
private theorem checked2064_2080 (i : Nat) (hl : 2064 ≤ i) (hh : i < 2080) :
    checkRoot i = true :=
  replay_split checked2064_2072 checked2072_2080 i hl hh
private theorem checked2048_2080 (i : Nat) (hl : 2048 ≤ i) (hh : i < 2080) :
    checkRoot i = true :=
  replay_split checked2048_2064 checked2064_2080 i hl hh
private theorem checked2080_2084 (i : Nat) (hl : 2080 ≤ i) (hh : i < 2084) :
    checkRoot i = true :=
  checkBlock_sound (start := 2080) (count := 4) rfl i hl hh
private theorem checked2084_2088 (i : Nat) (hl : 2084 ≤ i) (hh : i < 2088) :
    checkRoot i = true :=
  checkBlock_sound (start := 2084) (count := 4) rfl i hl hh
private theorem checked2080_2088 (i : Nat) (hl : 2080 ≤ i) (hh : i < 2088) :
    checkRoot i = true :=
  replay_split checked2080_2084 checked2084_2088 i hl hh
private theorem checked2088_2092 (i : Nat) (hl : 2088 ≤ i) (hh : i < 2092) :
    checkRoot i = true :=
  checkBlock_sound (start := 2088) (count := 4) rfl i hl hh
private theorem checked2092_2096 (i : Nat) (hl : 2092 ≤ i) (hh : i < 2096) :
    checkRoot i = true :=
  checkBlock_sound (start := 2092) (count := 4) rfl i hl hh
private theorem checked2088_2096 (i : Nat) (hl : 2088 ≤ i) (hh : i < 2096) :
    checkRoot i = true :=
  replay_split checked2088_2092 checked2092_2096 i hl hh
private theorem checked2080_2096 (i : Nat) (hl : 2080 ≤ i) (hh : i < 2096) :
    checkRoot i = true :=
  replay_split checked2080_2088 checked2088_2096 i hl hh
private theorem checked2096_2100 (i : Nat) (hl : 2096 ≤ i) (hh : i < 2100) :
    checkRoot i = true :=
  checkBlock_sound (start := 2096) (count := 4) rfl i hl hh
private theorem checked2100_2104 (i : Nat) (hl : 2100 ≤ i) (hh : i < 2104) :
    checkRoot i = true :=
  checkBlock_sound (start := 2100) (count := 4) rfl i hl hh
private theorem checked2096_2104 (i : Nat) (hl : 2096 ≤ i) (hh : i < 2104) :
    checkRoot i = true :=
  replay_split checked2096_2100 checked2100_2104 i hl hh
private theorem checked2104_2108 (i : Nat) (hl : 2104 ≤ i) (hh : i < 2108) :
    checkRoot i = true :=
  checkBlock_sound (start := 2104) (count := 4) rfl i hl hh
private theorem checked2108_2112 (i : Nat) (hl : 2108 ≤ i) (hh : i < 2112) :
    checkRoot i = true :=
  checkBlock_sound (start := 2108) (count := 4) rfl i hl hh
private theorem checked2104_2112 (i : Nat) (hl : 2104 ≤ i) (hh : i < 2112) :
    checkRoot i = true :=
  replay_split checked2104_2108 checked2108_2112 i hl hh
private theorem checked2096_2112 (i : Nat) (hl : 2096 ≤ i) (hh : i < 2112) :
    checkRoot i = true :=
  replay_split checked2096_2104 checked2104_2112 i hl hh
private theorem checked2080_2112 (i : Nat) (hl : 2080 ≤ i) (hh : i < 2112) :
    checkRoot i = true :=
  replay_split checked2080_2096 checked2096_2112 i hl hh
private theorem checked2048_2112 (i : Nat) (hl : 2048 ≤ i) (hh : i < 2112) :
    checkRoot i = true :=
  replay_split checked2048_2080 checked2080_2112 i hl hh
private theorem checked2112_2116 (i : Nat) (hl : 2112 ≤ i) (hh : i < 2116) :
    checkRoot i = true :=
  checkBlock_sound (start := 2112) (count := 4) rfl i hl hh
private theorem checked2116_2120 (i : Nat) (hl : 2116 ≤ i) (hh : i < 2120) :
    checkRoot i = true :=
  checkBlock_sound (start := 2116) (count := 4) rfl i hl hh
private theorem checked2112_2120 (i : Nat) (hl : 2112 ≤ i) (hh : i < 2120) :
    checkRoot i = true :=
  replay_split checked2112_2116 checked2116_2120 i hl hh
private theorem checked2120_2124 (i : Nat) (hl : 2120 ≤ i) (hh : i < 2124) :
    checkRoot i = true :=
  checkBlock_sound (start := 2120) (count := 4) rfl i hl hh
private theorem checked2124_2128 (i : Nat) (hl : 2124 ≤ i) (hh : i < 2128) :
    checkRoot i = true :=
  checkBlock_sound (start := 2124) (count := 4) rfl i hl hh
private theorem checked2120_2128 (i : Nat) (hl : 2120 ≤ i) (hh : i < 2128) :
    checkRoot i = true :=
  replay_split checked2120_2124 checked2124_2128 i hl hh
private theorem checked2112_2128 (i : Nat) (hl : 2112 ≤ i) (hh : i < 2128) :
    checkRoot i = true :=
  replay_split checked2112_2120 checked2120_2128 i hl hh
private theorem checked2128_2132 (i : Nat) (hl : 2128 ≤ i) (hh : i < 2132) :
    checkRoot i = true :=
  checkBlock_sound (start := 2128) (count := 4) rfl i hl hh
private theorem checked2132_2136 (i : Nat) (hl : 2132 ≤ i) (hh : i < 2136) :
    checkRoot i = true :=
  checkBlock_sound (start := 2132) (count := 4) rfl i hl hh
private theorem checked2128_2136 (i : Nat) (hl : 2128 ≤ i) (hh : i < 2136) :
    checkRoot i = true :=
  replay_split checked2128_2132 checked2132_2136 i hl hh
private theorem checked2136_2140 (i : Nat) (hl : 2136 ≤ i) (hh : i < 2140) :
    checkRoot i = true :=
  checkBlock_sound (start := 2136) (count := 4) rfl i hl hh
private theorem checked2140_2144 (i : Nat) (hl : 2140 ≤ i) (hh : i < 2144) :
    checkRoot i = true :=
  checkBlock_sound (start := 2140) (count := 4) rfl i hl hh
private theorem checked2136_2144 (i : Nat) (hl : 2136 ≤ i) (hh : i < 2144) :
    checkRoot i = true :=
  replay_split checked2136_2140 checked2140_2144 i hl hh
private theorem checked2128_2144 (i : Nat) (hl : 2128 ≤ i) (hh : i < 2144) :
    checkRoot i = true :=
  replay_split checked2128_2136 checked2136_2144 i hl hh
private theorem checked2112_2144 (i : Nat) (hl : 2112 ≤ i) (hh : i < 2144) :
    checkRoot i = true :=
  replay_split checked2112_2128 checked2128_2144 i hl hh
private theorem checked2144_2148 (i : Nat) (hl : 2144 ≤ i) (hh : i < 2148) :
    checkRoot i = true :=
  checkBlock_sound (start := 2144) (count := 4) rfl i hl hh
private theorem checked2148_2152 (i : Nat) (hl : 2148 ≤ i) (hh : i < 2152) :
    checkRoot i = true :=
  checkBlock_sound (start := 2148) (count := 4) rfl i hl hh
private theorem checked2144_2152 (i : Nat) (hl : 2144 ≤ i) (hh : i < 2152) :
    checkRoot i = true :=
  replay_split checked2144_2148 checked2148_2152 i hl hh
private theorem checked2152_2156 (i : Nat) (hl : 2152 ≤ i) (hh : i < 2156) :
    checkRoot i = true :=
  checkBlock_sound (start := 2152) (count := 4) rfl i hl hh
private theorem checked2156_2160 (i : Nat) (hl : 2156 ≤ i) (hh : i < 2160) :
    checkRoot i = true :=
  checkBlock_sound (start := 2156) (count := 4) rfl i hl hh
private theorem checked2152_2160 (i : Nat) (hl : 2152 ≤ i) (hh : i < 2160) :
    checkRoot i = true :=
  replay_split checked2152_2156 checked2156_2160 i hl hh
private theorem checked2144_2160 (i : Nat) (hl : 2144 ≤ i) (hh : i < 2160) :
    checkRoot i = true :=
  replay_split checked2144_2152 checked2152_2160 i hl hh
private theorem checked2160_2164 (i : Nat) (hl : 2160 ≤ i) (hh : i < 2164) :
    checkRoot i = true :=
  checkBlock_sound (start := 2160) (count := 4) rfl i hl hh
private theorem checked2164_2168 (i : Nat) (hl : 2164 ≤ i) (hh : i < 2168) :
    checkRoot i = true :=
  checkBlock_sound (start := 2164) (count := 4) rfl i hl hh
private theorem checked2160_2168 (i : Nat) (hl : 2160 ≤ i) (hh : i < 2168) :
    checkRoot i = true :=
  replay_split checked2160_2164 checked2164_2168 i hl hh
private theorem checked2168_2172 (i : Nat) (hl : 2168 ≤ i) (hh : i < 2172) :
    checkRoot i = true :=
  checkBlock_sound (start := 2168) (count := 4) rfl i hl hh
private theorem checked2172_2176 (i : Nat) (hl : 2172 ≤ i) (hh : i < 2176) :
    checkRoot i = true :=
  checkBlock_sound (start := 2172) (count := 4) rfl i hl hh
private theorem checked2168_2176 (i : Nat) (hl : 2168 ≤ i) (hh : i < 2176) :
    checkRoot i = true :=
  replay_split checked2168_2172 checked2172_2176 i hl hh
private theorem checked2160_2176 (i : Nat) (hl : 2160 ≤ i) (hh : i < 2176) :
    checkRoot i = true :=
  replay_split checked2160_2168 checked2168_2176 i hl hh
private theorem checked2144_2176 (i : Nat) (hl : 2144 ≤ i) (hh : i < 2176) :
    checkRoot i = true :=
  replay_split checked2144_2160 checked2160_2176 i hl hh
private theorem checked2112_2176 (i : Nat) (hl : 2112 ≤ i) (hh : i < 2176) :
    checkRoot i = true :=
  replay_split checked2112_2144 checked2144_2176 i hl hh
private theorem checked2048_2176 (i : Nat) (hl : 2048 ≤ i) (hh : i < 2176) :
    checkRoot i = true :=
  replay_split checked2048_2112 checked2112_2176 i hl hh

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 2048 ≤ i)
    (hh : i < 2176) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked2048_2176 i hl hh)

set_option linter.style.longLine.maxLineLength 116

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots2048
