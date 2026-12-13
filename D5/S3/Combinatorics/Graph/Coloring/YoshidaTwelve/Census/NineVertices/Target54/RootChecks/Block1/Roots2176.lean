/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block1/Roots2176
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block1/Roots2176.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Data

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots2176

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 3447), (1, leaf 3448)],
  branch [(0, leaf 3409), (1, leaf 3458)],
  branch [(0, leaf 3407), (1, leaf 3452)],
  branch [(0, leaf 3391), (1, leaf 3431)],
  branch [(0, leaf 3459), (1, leaf 3460), (2, leaf 3461), (3, leaf 3462), (7, leaf 3463), (15, leaf 3436)],
  branch [(0, leaf 3437), (1, leaf 3438)],
  branch [(0, leaf 3464), (128, branch [(0, leaf 1165), (1, leaf 1166)]), (129, leaf 3465), (130, leaf 3466), (131, leaf 3467), (132, leaf 3468), (136, leaf 3469), (144, leaf 3470), (160, branch [(0, leaf 1165), (1, leaf 1166)]), (192, leaf 3471)],
  branch [(0, leaf 3472), (1, leaf 3473)],
  branch [(0, leaf 3474), (1, leaf 3475)],
  branch [(0, leaf 3476), (1, leaf 3477)],
  branch [(0, leaf 3478), (1, leaf 3479)],
  branch [(0, leaf 3480), (1, leaf 3477)],
  branch [(0, leaf 3481), (1, leaf 3482)],
  branch [(0, leaf 3483), (1, leaf 3473)],
  branch [(0, leaf 3474), (1, leaf 3475)],
  branch [(0, leaf 3476), (1, leaf 3477)],
  branch [(0, leaf 3478), (1, leaf 3479)],
  branch [(0, leaf 3472), (1, leaf 3473)],
  branch [(0, leaf 3474), (1, leaf 3475)],
  branch [(0, leaf 3476), (1, leaf 3477)],
  branch [(0, leaf 3478), (1, leaf 3479)],
  branch [(0, leaf 3480), (1, leaf 3477)],
  branch [(0, leaf 3213), (1, leaf 3482)],
  branch [(0, leaf 3481), (1, leaf 3482)],
  branch [(0, leaf 3483), (1, leaf 3473)],
  branch [(0, leaf 3474), (1, leaf 3475)],
  branch [(0, leaf 3476), (1, leaf 3477)],
  branch [(0, leaf 3478), (1, leaf 3479)],
  branch [(0, leaf 3484), (128, leaf 3485)],
  branch [(0, leaf 3486), (1, leaf 3487), (3, leaf 3488), (7, leaf 3489), (15, leaf 3490)],
  branch [(0, leaf 3491), (1, leaf 3492)],
  branch [(0, leaf 3493), (1, leaf 3152)],
  branch [(0, leaf 3494), (1, leaf 3495), (3, leaf 3496), (7, leaf 3497), (15, leaf 3490)],
  branch [(0, leaf 3498), (1, leaf 3499)],
  branch [(0, leaf 3486), (1, leaf 3487), (3, leaf 3488), (7, leaf 3489), (15, leaf 3490)],
  branch [(0, leaf 3500), (1, leaf 3501)],
  branch [(0, leaf 3491), (1, leaf 3492)],
  branch [(0, leaf 3493), (1, leaf 3152)],
  branch [(0, leaf 3502), (1, leaf 3178), (2, leaf 3179), (3, leaf 3180), (7, leaf 3503), (15, leaf 3490)],
  branch [(0, leaf 3498), (1, leaf 3499)],
  branch [(0, leaf 3504), (128, leaf 3505), (129, leaf 3506), (131, leaf 3284)],
  branch [(0, leaf 3507), (1, leaf 3508)],
  branch [(0, leaf 3509), (1, leaf 3191)],
  branch [(0, leaf 3510), (1, leaf 3511)],
  branch [(0, leaf 3512), (1, leaf 3293)],
  branch [(0, leaf 3513), (1, leaf 3293)],
  branch [(0, leaf 3507), (1, leaf 3508)],
  branch [(0, leaf 3509), (1, leaf 3191)],
  branch [(0, leaf 3510), (1, leaf 3511)],
  branch [(0, leaf 3507), (1, leaf 3508)],
  branch [(0, leaf 3509), (1, leaf 3191)],
  branch [(0, leaf 3510), (1, leaf 3511)],
  branch [(0, leaf 3514), (1, leaf 3293)],
  branch [(0, leaf 3512), (1, leaf 3293)],
  branch [(0, leaf 3513), (1, leaf 3293)],
  branch [(0, leaf 3507), (1, leaf 3508)],
  branch [(0, leaf 3509), (1, leaf 3191)],
  branch [(0, leaf 3510), (1, leaf 3511)],
  branch [(0, leaf 3515), (128, leaf 3516)],
  branch [(0, leaf 3517), (1, leaf 3152)],
  branch [(0, leaf 3518), (1, leaf 3154), (3, leaf 3519), (7, leaf 3520), (15, leaf 3137)],
  branch [(0, leaf 3521), (1, leaf 3158)],
  branch [(0, leaf 3522), (1, leaf 3150)],
  branch [(0, leaf 3523), (1, leaf 3169)],
  branch [(0, leaf 3517), (1, leaf 3152)],
  branch [(0, leaf 3171), (1, leaf 3172), (3, leaf 3173), (7, leaf 3174), (15, leaf 3137)],
  branch [(0, leaf 3521), (1, leaf 3158)],
  branch [(0, leaf 3522), (1, leaf 3150)],
  branch [(0, leaf 3517), (1, leaf 3152)],
  branch [(0, leaf 3518), (1, leaf 3154), (3, leaf 3519), (7, leaf 3520), (15, leaf 3137)],
  branch [(0, leaf 3521), (1, leaf 3158)],
  branch [(0, leaf 3522), (1, leaf 3150)],
  branch [(0, leaf 3133), (1, leaf 3134), (3, leaf 3135), (7, leaf 3136), (15, leaf 3137)],
  branch [(0, leaf 3524), (1, leaf 3525), (3, leaf 3164), (7, leaf 3165), (15, leaf 3166)],
  branch [(0, leaf 3526), (1, leaf 3139), (3, leaf 3527), (7, leaf 3528), (15, leaf 3142)],
  branch [(0, leaf 3349), (1, leaf 3176)],
  branch [(0, leaf 3523), (1, leaf 3169)],
  branch [(0, leaf 3517), (1, leaf 3152)],
  branch [(0, leaf 3529), (1, leaf 3178), (2, leaf 3179), (3, leaf 3180), (7, leaf 3181), (15, leaf 3137)],
  branch [(0, leaf 3521), (1, leaf 3158)],
  branch [(0, leaf 3522), (1, leaf 3150)],
  branch [(0, leaf 3530), (128, leaf 3183), (129, leaf 3184), (131, leaf 3355)],
  branch [(0, leaf 3531), (1, leaf 3199)],
  branch [(0, leaf 3532), (1, leaf 3187)],
  branch [(0, leaf 3307), (1, leaf 3191)],
  branch [(0, leaf 3533), (1, leaf 3193)],
  branch [(0, leaf 3419), (1, leaf 3204)],
  branch [(0, leaf 3534), (1, leaf 3211)],
  branch [(0, leaf 3531), (1, leaf 3199)],
  branch [(0, leaf 3532), (1, leaf 3187)],
  branch [(0, leaf 3307), (1, leaf 3191)],
  branch [(0, leaf 3533), (1, leaf 3193)],
  branch [(0, leaf 3419), (1, leaf 3204)],
  branch [(0, leaf 3531), (1, leaf 3199)],
  branch [(0, leaf 3532), (1, leaf 3187)],
  branch [(0, leaf 3307), (1, leaf 3191)],
  branch [(0, leaf 3533), (1, leaf 3193)],
  branch [(0, leaf 3419), (1, leaf 3204)],
  branch [(0, leaf 3532), (1, leaf 3187)],
  branch [(0, leaf 3307), (1, leaf 3191)],
  branch [(0, leaf 3533), (1, leaf 3193)],
  branch [(0, leaf 3190), (1, leaf 3191)],
  branch [(0, leaf 3533), (1, leaf 3193)],
  branch [(0, leaf 3419), (1, leaf 3204)],
  branch [(0, leaf 3194), (1, leaf 3195)],
  branch [(0, leaf 3209), (1, leaf 3204)],
  branch [(0, leaf 3188), (1, leaf 3189)],
  branch [(0, leaf 3427), (1, leaf 3214)],
  branch [(0, leaf 3534), (1, leaf 3211)],
  branch [(0, leaf 3531), (1, leaf 3199)],
  branch [(0, leaf 3532), (1, leaf 3187)],
  branch [(0, leaf 3307), (1, leaf 3191)],
  branch [(0, leaf 3533), (1, leaf 3193)],
  branch [(0, leaf 3419), (1, leaf 3204)],
  branch [(0, leaf 3535), (128, leaf 3216), (129, leaf 3217), (131, leaf 3414)],
  branch [(0, leaf 3536), (1, leaf 3115)],
  branch [(0, leaf 3537), (1, leaf 3221)],
  branch [(0, leaf 3538), (1, leaf 3102)],
  branch [(0, leaf 3539), (1, leaf 3123)],
  branch [(0, leaf 3536), (1, leaf 3115)],
  branch [(0, leaf 3537), (1, leaf 3221)],
  branch [(0, leaf 3538), (1, leaf 3102)],
  branch [(0, leaf 3536), (1, leaf 3115)],
  branch [(0, leaf 3537), (1, leaf 3221)],
  branch [(0, leaf 3538), (1, leaf 3102)],
  branch [(0, leaf 3537), (1, leaf 3221)],
  branch [(0, leaf 3538), (1, leaf 3102)],
  branch [(0, leaf 3540), (1, leaf 3541), (3, leaf 3224)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 4 8 (catalog8 i) (roots.getD (i - 2176) (leaf 0))

private theorem checked2176_2180 (i : Nat) (hl : 2176 ≤ i) (hh : i < 2180) :
    checkRoot i = true :=
  checkBlock_sound (start := 2176) (count := 4) rfl i hl hh
private theorem checked2180_2184 (i : Nat) (hl : 2180 ≤ i) (hh : i < 2184) :
    checkRoot i = true :=
  checkBlock_sound (start := 2180) (count := 4) rfl i hl hh
private theorem checked2176_2184 (i : Nat) (hl : 2176 ≤ i) (hh : i < 2184) :
    checkRoot i = true :=
  replay_split checked2176_2180 checked2180_2184 i hl hh
private theorem checked2184_2188 (i : Nat) (hl : 2184 ≤ i) (hh : i < 2188) :
    checkRoot i = true :=
  checkBlock_sound (start := 2184) (count := 4) rfl i hl hh
private theorem checked2188_2192 (i : Nat) (hl : 2188 ≤ i) (hh : i < 2192) :
    checkRoot i = true :=
  checkBlock_sound (start := 2188) (count := 4) rfl i hl hh
private theorem checked2184_2192 (i : Nat) (hl : 2184 ≤ i) (hh : i < 2192) :
    checkRoot i = true :=
  replay_split checked2184_2188 checked2188_2192 i hl hh
private theorem checked2176_2192 (i : Nat) (hl : 2176 ≤ i) (hh : i < 2192) :
    checkRoot i = true :=
  replay_split checked2176_2184 checked2184_2192 i hl hh
private theorem checked2192_2196 (i : Nat) (hl : 2192 ≤ i) (hh : i < 2196) :
    checkRoot i = true :=
  checkBlock_sound (start := 2192) (count := 4) rfl i hl hh
private theorem checked2196_2200 (i : Nat) (hl : 2196 ≤ i) (hh : i < 2200) :
    checkRoot i = true :=
  checkBlock_sound (start := 2196) (count := 4) rfl i hl hh
private theorem checked2192_2200 (i : Nat) (hl : 2192 ≤ i) (hh : i < 2200) :
    checkRoot i = true :=
  replay_split checked2192_2196 checked2196_2200 i hl hh
private theorem checked2200_2204 (i : Nat) (hl : 2200 ≤ i) (hh : i < 2204) :
    checkRoot i = true :=
  checkBlock_sound (start := 2200) (count := 4) rfl i hl hh
private theorem checked2204_2208 (i : Nat) (hl : 2204 ≤ i) (hh : i < 2208) :
    checkRoot i = true :=
  checkBlock_sound (start := 2204) (count := 4) rfl i hl hh
private theorem checked2200_2208 (i : Nat) (hl : 2200 ≤ i) (hh : i < 2208) :
    checkRoot i = true :=
  replay_split checked2200_2204 checked2204_2208 i hl hh
private theorem checked2192_2208 (i : Nat) (hl : 2192 ≤ i) (hh : i < 2208) :
    checkRoot i = true :=
  replay_split checked2192_2200 checked2200_2208 i hl hh
private theorem checked2176_2208 (i : Nat) (hl : 2176 ≤ i) (hh : i < 2208) :
    checkRoot i = true :=
  replay_split checked2176_2192 checked2192_2208 i hl hh
private theorem checked2208_2212 (i : Nat) (hl : 2208 ≤ i) (hh : i < 2212) :
    checkRoot i = true :=
  checkBlock_sound (start := 2208) (count := 4) rfl i hl hh
private theorem checked2212_2216 (i : Nat) (hl : 2212 ≤ i) (hh : i < 2216) :
    checkRoot i = true :=
  checkBlock_sound (start := 2212) (count := 4) rfl i hl hh
private theorem checked2208_2216 (i : Nat) (hl : 2208 ≤ i) (hh : i < 2216) :
    checkRoot i = true :=
  replay_split checked2208_2212 checked2212_2216 i hl hh
private theorem checked2216_2220 (i : Nat) (hl : 2216 ≤ i) (hh : i < 2220) :
    checkRoot i = true :=
  checkBlock_sound (start := 2216) (count := 4) rfl i hl hh
private theorem checked2220_2224 (i : Nat) (hl : 2220 ≤ i) (hh : i < 2224) :
    checkRoot i = true :=
  checkBlock_sound (start := 2220) (count := 4) rfl i hl hh
private theorem checked2216_2224 (i : Nat) (hl : 2216 ≤ i) (hh : i < 2224) :
    checkRoot i = true :=
  replay_split checked2216_2220 checked2220_2224 i hl hh
private theorem checked2208_2224 (i : Nat) (hl : 2208 ≤ i) (hh : i < 2224) :
    checkRoot i = true :=
  replay_split checked2208_2216 checked2216_2224 i hl hh
private theorem checked2224_2228 (i : Nat) (hl : 2224 ≤ i) (hh : i < 2228) :
    checkRoot i = true :=
  checkBlock_sound (start := 2224) (count := 4) rfl i hl hh
private theorem checked2228_2232 (i : Nat) (hl : 2228 ≤ i) (hh : i < 2232) :
    checkRoot i = true :=
  checkBlock_sound (start := 2228) (count := 4) rfl i hl hh
private theorem checked2224_2232 (i : Nat) (hl : 2224 ≤ i) (hh : i < 2232) :
    checkRoot i = true :=
  replay_split checked2224_2228 checked2228_2232 i hl hh
private theorem checked2232_2236 (i : Nat) (hl : 2232 ≤ i) (hh : i < 2236) :
    checkRoot i = true :=
  checkBlock_sound (start := 2232) (count := 4) rfl i hl hh
private theorem checked2236_2240 (i : Nat) (hl : 2236 ≤ i) (hh : i < 2240) :
    checkRoot i = true :=
  checkBlock_sound (start := 2236) (count := 4) rfl i hl hh
private theorem checked2232_2240 (i : Nat) (hl : 2232 ≤ i) (hh : i < 2240) :
    checkRoot i = true :=
  replay_split checked2232_2236 checked2236_2240 i hl hh
private theorem checked2224_2240 (i : Nat) (hl : 2224 ≤ i) (hh : i < 2240) :
    checkRoot i = true :=
  replay_split checked2224_2232 checked2232_2240 i hl hh
private theorem checked2208_2240 (i : Nat) (hl : 2208 ≤ i) (hh : i < 2240) :
    checkRoot i = true :=
  replay_split checked2208_2224 checked2224_2240 i hl hh
private theorem checked2176_2240 (i : Nat) (hl : 2176 ≤ i) (hh : i < 2240) :
    checkRoot i = true :=
  replay_split checked2176_2208 checked2208_2240 i hl hh
private theorem checked2240_2244 (i : Nat) (hl : 2240 ≤ i) (hh : i < 2244) :
    checkRoot i = true :=
  checkBlock_sound (start := 2240) (count := 4) rfl i hl hh
private theorem checked2244_2248 (i : Nat) (hl : 2244 ≤ i) (hh : i < 2248) :
    checkRoot i = true :=
  checkBlock_sound (start := 2244) (count := 4) rfl i hl hh
private theorem checked2240_2248 (i : Nat) (hl : 2240 ≤ i) (hh : i < 2248) :
    checkRoot i = true :=
  replay_split checked2240_2244 checked2244_2248 i hl hh
private theorem checked2248_2252 (i : Nat) (hl : 2248 ≤ i) (hh : i < 2252) :
    checkRoot i = true :=
  checkBlock_sound (start := 2248) (count := 4) rfl i hl hh
private theorem checked2252_2256 (i : Nat) (hl : 2252 ≤ i) (hh : i < 2256) :
    checkRoot i = true :=
  checkBlock_sound (start := 2252) (count := 4) rfl i hl hh
private theorem checked2248_2256 (i : Nat) (hl : 2248 ≤ i) (hh : i < 2256) :
    checkRoot i = true :=
  replay_split checked2248_2252 checked2252_2256 i hl hh
private theorem checked2240_2256 (i : Nat) (hl : 2240 ≤ i) (hh : i < 2256) :
    checkRoot i = true :=
  replay_split checked2240_2248 checked2248_2256 i hl hh
private theorem checked2256_2260 (i : Nat) (hl : 2256 ≤ i) (hh : i < 2260) :
    checkRoot i = true :=
  checkBlock_sound (start := 2256) (count := 4) rfl i hl hh
private theorem checked2260_2264 (i : Nat) (hl : 2260 ≤ i) (hh : i < 2264) :
    checkRoot i = true :=
  checkBlock_sound (start := 2260) (count := 4) rfl i hl hh
private theorem checked2256_2264 (i : Nat) (hl : 2256 ≤ i) (hh : i < 2264) :
    checkRoot i = true :=
  replay_split checked2256_2260 checked2260_2264 i hl hh
private theorem checked2264_2268 (i : Nat) (hl : 2264 ≤ i) (hh : i < 2268) :
    checkRoot i = true :=
  checkBlock_sound (start := 2264) (count := 4) rfl i hl hh
private theorem checked2268_2272 (i : Nat) (hl : 2268 ≤ i) (hh : i < 2272) :
    checkRoot i = true :=
  checkBlock_sound (start := 2268) (count := 4) rfl i hl hh
private theorem checked2264_2272 (i : Nat) (hl : 2264 ≤ i) (hh : i < 2272) :
    checkRoot i = true :=
  replay_split checked2264_2268 checked2268_2272 i hl hh
private theorem checked2256_2272 (i : Nat) (hl : 2256 ≤ i) (hh : i < 2272) :
    checkRoot i = true :=
  replay_split checked2256_2264 checked2264_2272 i hl hh
private theorem checked2240_2272 (i : Nat) (hl : 2240 ≤ i) (hh : i < 2272) :
    checkRoot i = true :=
  replay_split checked2240_2256 checked2256_2272 i hl hh
private theorem checked2272_2276 (i : Nat) (hl : 2272 ≤ i) (hh : i < 2276) :
    checkRoot i = true :=
  checkBlock_sound (start := 2272) (count := 4) rfl i hl hh
private theorem checked2276_2280 (i : Nat) (hl : 2276 ≤ i) (hh : i < 2280) :
    checkRoot i = true :=
  checkBlock_sound (start := 2276) (count := 4) rfl i hl hh
private theorem checked2272_2280 (i : Nat) (hl : 2272 ≤ i) (hh : i < 2280) :
    checkRoot i = true :=
  replay_split checked2272_2276 checked2276_2280 i hl hh
private theorem checked2280_2284 (i : Nat) (hl : 2280 ≤ i) (hh : i < 2284) :
    checkRoot i = true :=
  checkBlock_sound (start := 2280) (count := 4) rfl i hl hh
private theorem checked2284_2288 (i : Nat) (hl : 2284 ≤ i) (hh : i < 2288) :
    checkRoot i = true :=
  checkBlock_sound (start := 2284) (count := 4) rfl i hl hh
private theorem checked2280_2288 (i : Nat) (hl : 2280 ≤ i) (hh : i < 2288) :
    checkRoot i = true :=
  replay_split checked2280_2284 checked2284_2288 i hl hh
private theorem checked2272_2288 (i : Nat) (hl : 2272 ≤ i) (hh : i < 2288) :
    checkRoot i = true :=
  replay_split checked2272_2280 checked2280_2288 i hl hh
private theorem checked2288_2292 (i : Nat) (hl : 2288 ≤ i) (hh : i < 2292) :
    checkRoot i = true :=
  checkBlock_sound (start := 2288) (count := 4) rfl i hl hh
private theorem checked2292_2296 (i : Nat) (hl : 2292 ≤ i) (hh : i < 2296) :
    checkRoot i = true :=
  checkBlock_sound (start := 2292) (count := 4) rfl i hl hh
private theorem checked2288_2296 (i : Nat) (hl : 2288 ≤ i) (hh : i < 2296) :
    checkRoot i = true :=
  replay_split checked2288_2292 checked2292_2296 i hl hh
private theorem checked2296_2300 (i : Nat) (hl : 2296 ≤ i) (hh : i < 2300) :
    checkRoot i = true :=
  checkBlock_sound (start := 2296) (count := 4) rfl i hl hh
private theorem checked2300_2304 (i : Nat) (hl : 2300 ≤ i) (hh : i < 2304) :
    checkRoot i = true :=
  checkBlock_sound (start := 2300) (count := 4) rfl i hl hh
private theorem checked2296_2304 (i : Nat) (hl : 2296 ≤ i) (hh : i < 2304) :
    checkRoot i = true :=
  replay_split checked2296_2300 checked2300_2304 i hl hh
private theorem checked2288_2304 (i : Nat) (hl : 2288 ≤ i) (hh : i < 2304) :
    checkRoot i = true :=
  replay_split checked2288_2296 checked2296_2304 i hl hh
private theorem checked2272_2304 (i : Nat) (hl : 2272 ≤ i) (hh : i < 2304) :
    checkRoot i = true :=
  replay_split checked2272_2288 checked2288_2304 i hl hh
private theorem checked2240_2304 (i : Nat) (hl : 2240 ≤ i) (hh : i < 2304) :
    checkRoot i = true :=
  replay_split checked2240_2272 checked2272_2304 i hl hh
private theorem checked2176_2304 (i : Nat) (hl : 2176 ≤ i) (hh : i < 2304) :
    checkRoot i = true :=
  replay_split checked2176_2240 checked2240_2304 i hl hh

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 2176 ≤ i)
    (hh : i < 2304) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked2176_2304 i hl hh)

set_option linter.style.longLine.maxLineLength 248

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots2176
