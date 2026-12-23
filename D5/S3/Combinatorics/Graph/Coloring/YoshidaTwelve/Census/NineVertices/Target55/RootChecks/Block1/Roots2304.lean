/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block1/Roots2304
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block1/Roots2304.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots2304

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 2995), (1, leaf 2996)],
  branch [(0, leaf 2992), (1, leaf 2993)],
  branch [(0, leaf 2997), (1, leaf 2998)],
  branch [(0, leaf 2904), (1, leaf 2905)],
  branch [(0, leaf 2902), (1, leaf 2903)],
  branch [(0, leaf 2891), (1, leaf 2989)],
  branch [(0, leaf 2995), (1, leaf 2996)],
  branch [(0, leaf 2999), (128, leaf 3000), (129, leaf 3001), (131, leaf 3188)],
  branch [(0, leaf 3028), (1, leaf 3029), (3, leaf 3030), (7, leaf 3031), (15, leaf 3009)],
  branch [(0, leaf 3032), (1, leaf 3033)],
  branch [(0, leaf 3034), (1, leaf 3035)],
  branch [(0, leaf 3037), (1, leaf 3038)],
  branch [(0, leaf 3026), (1, leaf 3027)],
  branch [(0, leaf 3039), (1, leaf 3040), (3, leaf 3041), (7, leaf 3042), (15, leaf 3009)],
  branch [(0, leaf 3032), (1, leaf 3033)],
  branch [(0, leaf 3034), (1, leaf 3035)],
  branch [(0, leaf 3028), (1, leaf 3029), (3, leaf 3030), (7, leaf 3031), (15, leaf 3009)],
  branch [(0, leaf 3032), (1, leaf 3033)],
  branch [(0, leaf 3034), (1, leaf 3035)],
  branch [(0, leaf 3010), (1, leaf 3011), (3, leaf 3012), (7, leaf 3013), (15, leaf 3014)],
  branch [(0, leaf 3015), (1, leaf 3016), (3, leaf 3017), (7, leaf 3018), (15, leaf 3019)],
  branch [(0, leaf 3043), (1, leaf 3044)],
  branch [(0, leaf 3037), (1, leaf 3038)],
  branch [(0, leaf 3026), (1, leaf 3027)],
  branch [(0, leaf 3045), (1, leaf 3046), (2, leaf 3047), (3, leaf 3048), (7, leaf 3049), (15, leaf 3009)],
  branch [(0, leaf 3032), (1, leaf 3033)],
  branch [(0, leaf 3034), (1, leaf 3035)],
  branch [(0, leaf 3050), (128, leaf 3051), (129, leaf 3052), (131, leaf 3189)],
  branch [(0, leaf 3061), (1, leaf 3062)],
  branch [(0, leaf 3063), (1, leaf 3064)],
  branch [(0, leaf 3054), (1, leaf 3055)],
  branch [(0, leaf 3066), (1, leaf 3067)],
  branch [(0, leaf 3061), (1, leaf 3062)],
  branch [(0, leaf 3063), (1, leaf 3064)],
  branch [(0, leaf 3054), (1, leaf 3055)],
  branch [(0, leaf 3061), (1, leaf 3062)],
  branch [(0, leaf 3063), (1, leaf 3064)],
  branch [(0, leaf 3054), (1, leaf 3055)],
  branch [(0, leaf 3063), (1, leaf 3064)],
  branch [(0, leaf 3054), (1, leaf 3055)],
  branch [(0, leaf 3058), (1, leaf 3059)],
  branch [(0, leaf 3068), (1, leaf 3069)],
  branch [(0, leaf 3066), (1, leaf 3067)],
  branch [(0, leaf 3061), (1, leaf 3062)],
  branch [(0, leaf 3063), (1, leaf 3064)],
  branch [(0, leaf 3054), (1, leaf 3055)],
  branch [(0, leaf 3070), (128, leaf 3190), (129, leaf 3072), (131, leaf 3191)],
  branch [(0, leaf 3192), (1, leaf 3193)],
  branch [(0, leaf 2982), (1, leaf 2983)],
  branch [(0, leaf 3192), (1, leaf 3193)],
  branch [(0, leaf 3194), (128, leaf 3195), (129, leaf 3196), (131, leaf 3197)],
  branch [(0, leaf 3171), (1, leaf 3172)],
  branch [(0, leaf 3164), (1, leaf 3165)],
  branch [(0, leaf 3166), (1, leaf 3167)],
  branch [(0, leaf 3168), (1, leaf 3169)],
  branch [(0, leaf 2990), (1, leaf 3170)],
  branch [(0, leaf 2982), (1, leaf 2983)],
  branch [(0, leaf 3171), (1, leaf 3172)],
  branch [(0, leaf 3164), (1, leaf 3165)],
  branch [(0, leaf 3166), (1, leaf 3167)],
  branch [(0, leaf 3168), (1, leaf 3169)],
  branch [(0, leaf 2990), (1, leaf 3170)],
  branch [(0, leaf 3173), (128, leaf 3174), (129, leaf 3175), (131, leaf 3188)],
  branch [(0, leaf 2947), (1, leaf 2948)],
  branch [(0, leaf 2949), (1, leaf 2950), (3, leaf 2951), (7, leaf 3198), (15, leaf 2918)],
  branch [(0, leaf 2953), (1, leaf 2954)],
  branch [(0, leaf 2947), (1, leaf 2948)],
  branch [(0, leaf 3199), (1, leaf 3183), (3, leaf 3184), (7, leaf 3200), (23, leaf 3201), (55, leaf 3202), (64, leaf 3203), (119, leaf 3204), (247, branch [(0, leaf 1225), (1, leaf 1226)]), (255, leaf 2918)],
  branch [(0, leaf 2960), (128, leaf 2961), (129, leaf 2962), (131, leaf 3189)],
  branch [(0, leaf 2980), (1, leaf 2981)],
  branch [(0, leaf 2964), (1, leaf 2965)],
  branch [(0, leaf 2968), (1, leaf 2969)],
  branch [(0, leaf 2970), (1, leaf 2971)],
  branch [(0, leaf 2982), (1, leaf 2983)],
  branch [(0, leaf 2980), (1, leaf 2981)],
  branch [(0, leaf 2964), (1, leaf 2965)],
  branch [(0, leaf 2968), (1, leaf 2969)],
  branch [(0, leaf 2970), (1, leaf 2971)],
  branch [(0, leaf 2984), (128, leaf 3187), (129, leaf 2986), (131, leaf 3191)],
  branch [(0, leaf 2982), (1, leaf 2983)],
  branch [(0, leaf 3205), (64, leaf 3206), (128, leaf 3207), (192, leaf 3208), (193, leaf 3209), (195, leaf 3191)],
  branch [(0, leaf 3210), (1, leaf 3211), (3, leaf 3212), (7, leaf 3213), (15, leaf 3214)],
  branch [(0, leaf 3215), (1, leaf 3216)],
  branch [(0, leaf 3217), (1, leaf 3218), (3, leaf 3219), (7, leaf 3220), (15, leaf 3221)],
  branch [(0, leaf 3222), (1, leaf 3223)],
  branch [(0, leaf 3222), (1, leaf 3224), (3, leaf 3225), (7, leaf 3226), (15, leaf 3227)],
  branch [(0, leaf 3217), (1, leaf 3218), (3, leaf 3219), (7, leaf 3220), (15, leaf 3221)],
  branch [(0, leaf 3210), (1, leaf 3211), (3, leaf 3212), (7, leaf 3213), (15, leaf 3214)],
  branch [(0, leaf 3222), (1, leaf 3223)],
  branch [(0, leaf 3228), (1, leaf 3216)],
  branch [(0, leaf 3222), (1, leaf 3224), (3, leaf 3225), (7, leaf 3226), (15, leaf 3227)],
  branch [(0, leaf 3229), (1, leaf 3230)],
  branch [(0, leaf 3231), (1, leaf 3232), (3, leaf 3233), (7, leaf 3234), (15, leaf 3235)],
  branch [(0, leaf 3236), (1, leaf 3237)],
  branch [(0, leaf 3217), (1, leaf 3218), (3, leaf 3219), (7, leaf 3220), (15, leaf 3221)],
  branch [(0, leaf 3222), (1, leaf 3223)],
  branch [(0, leaf 3238), (1, leaf 3239), (3, leaf 3240), (7, leaf 3241), (15, leaf 3235)],
  branch [(0, leaf 3236), (1, leaf 3237)],
  branch [(0, leaf 3215), (1, leaf 3216)],
  branch [(0, leaf 3217), (1, leaf 3218), (3, leaf 3219), (7, leaf 3220), (15, leaf 3221)],
  branch [(0, leaf 3222), (1, leaf 3223)],
  branch [(0, leaf 3222), (1, leaf 3224), (3, leaf 3225), (7, leaf 3226), (15, leaf 3227)],
  branch [(0, leaf 3242), (1, leaf 3243)],
  branch [(0, leaf 3244), (1, leaf 3245), (3, leaf 3246), (7, leaf 3247), (15, leaf 3235)],
  branch [(0, leaf 3236), (1, leaf 3237)],
  branch [(0, leaf 3229), (1, leaf 3230)],
  branch [(0, leaf 3231), (1, leaf 3232), (3, leaf 3233), (7, leaf 3234), (15, leaf 3235)],
  branch [(0, leaf 3236), (1, leaf 3237)],
  branch [(0, leaf 3217), (1, leaf 3218), (3, leaf 3219), (7, leaf 3220), (15, leaf 3221)],
  branch [(0, leaf 3222), (1, leaf 3223)],
  branch [(0, leaf 3248), (1, leaf 3249)],
  branch [(0, leaf 3242), (1, leaf 3243)],
  branch [(0, leaf 3250), (1, leaf 3251), (2, leaf 3252), (3, leaf 3253), (7, leaf 3254), (15, leaf 3235)],
  branch [(0, leaf 3236), (1, leaf 3237)],
  branch [(0, leaf 3255), (128, branch [(0, leaf 1227), (1, leaf 1228)]), (129, leaf 3256), (130, leaf 3257), (131, leaf 3258), (132, leaf 3259), (135, leaf 3260), (136, leaf 3261), (144, leaf 3262), (160, leaf 3263), (192, branch [(0, leaf
    1227), (1, leaf 1228)])],
  branch [(0, leaf 3264), (1, leaf 3265)],
  branch [(0, leaf 3266), (1, leaf 3267)],
  branch [(0, leaf 3268), (1, leaf 3269), (3, leaf 3270)],
  branch [(0, leaf 3271), (1, leaf 3272)],
  branch [(0, leaf 3273), (1, leaf 3274)],
  branch [(0, leaf 3266), (1, leaf 3267)],
  branch [(0, leaf 3273), (1, leaf 3274)],
  branch [(0, leaf 3264), (1, leaf 3265)],
  branch [(0, leaf 3266), (1, leaf 3267)],
  branch [(0, leaf 3268), (1, leaf 3269), (3, leaf 3270)],
  branch [(0, leaf 3275), (1, leaf 3276)],
  branch [(0, leaf 3273), (1, leaf 3274)],
  branch [(0, leaf 3271), (1, leaf 3272)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 4 8 (catalog8 i) (roots.getD (i - 2304) (leaf 0))

private theorem checked2304_2308 (i : Nat) (hl : 2304 ≤ i) (hh : i < 2308) :
    checkRoot i = true :=
  checkBlock_sound (start := 2304) (count := 4) rfl i hl hh
private theorem checked2308_2312 (i : Nat) (hl : 2308 ≤ i) (hh : i < 2312) :
    checkRoot i = true :=
  checkBlock_sound (start := 2308) (count := 4) rfl i hl hh
private theorem checked2304_2312 (i : Nat) (hl : 2304 ≤ i) (hh : i < 2312) :
    checkRoot i = true :=
  replay_split checked2304_2308 checked2308_2312 i hl hh
private theorem checked2312_2316 (i : Nat) (hl : 2312 ≤ i) (hh : i < 2316) :
    checkRoot i = true :=
  checkBlock_sound (start := 2312) (count := 4) rfl i hl hh
private theorem checked2316_2320 (i : Nat) (hl : 2316 ≤ i) (hh : i < 2320) :
    checkRoot i = true :=
  checkBlock_sound (start := 2316) (count := 4) rfl i hl hh
private theorem checked2312_2320 (i : Nat) (hl : 2312 ≤ i) (hh : i < 2320) :
    checkRoot i = true :=
  replay_split checked2312_2316 checked2316_2320 i hl hh
private theorem checked2304_2320 (i : Nat) (hl : 2304 ≤ i) (hh : i < 2320) :
    checkRoot i = true :=
  replay_split checked2304_2312 checked2312_2320 i hl hh
private theorem checked2320_2324 (i : Nat) (hl : 2320 ≤ i) (hh : i < 2324) :
    checkRoot i = true :=
  checkBlock_sound (start := 2320) (count := 4) rfl i hl hh
private theorem checked2324_2328 (i : Nat) (hl : 2324 ≤ i) (hh : i < 2328) :
    checkRoot i = true :=
  checkBlock_sound (start := 2324) (count := 4) rfl i hl hh
private theorem checked2320_2328 (i : Nat) (hl : 2320 ≤ i) (hh : i < 2328) :
    checkRoot i = true :=
  replay_split checked2320_2324 checked2324_2328 i hl hh
private theorem checked2328_2332 (i : Nat) (hl : 2328 ≤ i) (hh : i < 2332) :
    checkRoot i = true :=
  checkBlock_sound (start := 2328) (count := 4) rfl i hl hh
private theorem checked2332_2336 (i : Nat) (hl : 2332 ≤ i) (hh : i < 2336) :
    checkRoot i = true :=
  checkBlock_sound (start := 2332) (count := 4) rfl i hl hh
private theorem checked2328_2336 (i : Nat) (hl : 2328 ≤ i) (hh : i < 2336) :
    checkRoot i = true :=
  replay_split checked2328_2332 checked2332_2336 i hl hh
private theorem checked2320_2336 (i : Nat) (hl : 2320 ≤ i) (hh : i < 2336) :
    checkRoot i = true :=
  replay_split checked2320_2328 checked2328_2336 i hl hh
private theorem checked2304_2336 (i : Nat) (hl : 2304 ≤ i) (hh : i < 2336) :
    checkRoot i = true :=
  replay_split checked2304_2320 checked2320_2336 i hl hh
private theorem checked2336_2340 (i : Nat) (hl : 2336 ≤ i) (hh : i < 2340) :
    checkRoot i = true :=
  checkBlock_sound (start := 2336) (count := 4) rfl i hl hh
private theorem checked2340_2344 (i : Nat) (hl : 2340 ≤ i) (hh : i < 2344) :
    checkRoot i = true :=
  checkBlock_sound (start := 2340) (count := 4) rfl i hl hh
private theorem checked2336_2344 (i : Nat) (hl : 2336 ≤ i) (hh : i < 2344) :
    checkRoot i = true :=
  replay_split checked2336_2340 checked2340_2344 i hl hh
private theorem checked2344_2348 (i : Nat) (hl : 2344 ≤ i) (hh : i < 2348) :
    checkRoot i = true :=
  checkBlock_sound (start := 2344) (count := 4) rfl i hl hh
private theorem checked2348_2352 (i : Nat) (hl : 2348 ≤ i) (hh : i < 2352) :
    checkRoot i = true :=
  checkBlock_sound (start := 2348) (count := 4) rfl i hl hh
private theorem checked2344_2352 (i : Nat) (hl : 2344 ≤ i) (hh : i < 2352) :
    checkRoot i = true :=
  replay_split checked2344_2348 checked2348_2352 i hl hh
private theorem checked2336_2352 (i : Nat) (hl : 2336 ≤ i) (hh : i < 2352) :
    checkRoot i = true :=
  replay_split checked2336_2344 checked2344_2352 i hl hh
private theorem checked2352_2356 (i : Nat) (hl : 2352 ≤ i) (hh : i < 2356) :
    checkRoot i = true :=
  checkBlock_sound (start := 2352) (count := 4) rfl i hl hh
private theorem checked2356_2360 (i : Nat) (hl : 2356 ≤ i) (hh : i < 2360) :
    checkRoot i = true :=
  checkBlock_sound (start := 2356) (count := 4) rfl i hl hh
private theorem checked2352_2360 (i : Nat) (hl : 2352 ≤ i) (hh : i < 2360) :
    checkRoot i = true :=
  replay_split checked2352_2356 checked2356_2360 i hl hh
private theorem checked2360_2364 (i : Nat) (hl : 2360 ≤ i) (hh : i < 2364) :
    checkRoot i = true :=
  checkBlock_sound (start := 2360) (count := 4) rfl i hl hh
private theorem checked2364_2368 (i : Nat) (hl : 2364 ≤ i) (hh : i < 2368) :
    checkRoot i = true :=
  checkBlock_sound (start := 2364) (count := 4) rfl i hl hh
private theorem checked2360_2368 (i : Nat) (hl : 2360 ≤ i) (hh : i < 2368) :
    checkRoot i = true :=
  replay_split checked2360_2364 checked2364_2368 i hl hh
private theorem checked2352_2368 (i : Nat) (hl : 2352 ≤ i) (hh : i < 2368) :
    checkRoot i = true :=
  replay_split checked2352_2360 checked2360_2368 i hl hh
private theorem checked2336_2368 (i : Nat) (hl : 2336 ≤ i) (hh : i < 2368) :
    checkRoot i = true :=
  replay_split checked2336_2352 checked2352_2368 i hl hh
private theorem checked2304_2368 (i : Nat) (hl : 2304 ≤ i) (hh : i < 2368) :
    checkRoot i = true :=
  replay_split checked2304_2336 checked2336_2368 i hl hh
private theorem checked2368_2372 (i : Nat) (hl : 2368 ≤ i) (hh : i < 2372) :
    checkRoot i = true :=
  checkBlock_sound (start := 2368) (count := 4) rfl i hl hh
private theorem checked2372_2376 (i : Nat) (hl : 2372 ≤ i) (hh : i < 2376) :
    checkRoot i = true :=
  checkBlock_sound (start := 2372) (count := 4) rfl i hl hh
private theorem checked2368_2376 (i : Nat) (hl : 2368 ≤ i) (hh : i < 2376) :
    checkRoot i = true :=
  replay_split checked2368_2372 checked2372_2376 i hl hh
private theorem checked2376_2380 (i : Nat) (hl : 2376 ≤ i) (hh : i < 2380) :
    checkRoot i = true :=
  checkBlock_sound (start := 2376) (count := 4) rfl i hl hh
private theorem checked2380_2384 (i : Nat) (hl : 2380 ≤ i) (hh : i < 2384) :
    checkRoot i = true :=
  checkBlock_sound (start := 2380) (count := 4) rfl i hl hh
private theorem checked2376_2384 (i : Nat) (hl : 2376 ≤ i) (hh : i < 2384) :
    checkRoot i = true :=
  replay_split checked2376_2380 checked2380_2384 i hl hh
private theorem checked2368_2384 (i : Nat) (hl : 2368 ≤ i) (hh : i < 2384) :
    checkRoot i = true :=
  replay_split checked2368_2376 checked2376_2384 i hl hh
private theorem checked2384_2388 (i : Nat) (hl : 2384 ≤ i) (hh : i < 2388) :
    checkRoot i = true :=
  checkBlock_sound (start := 2384) (count := 4) rfl i hl hh
private theorem checked2388_2392 (i : Nat) (hl : 2388 ≤ i) (hh : i < 2392) :
    checkRoot i = true :=
  checkBlock_sound (start := 2388) (count := 4) rfl i hl hh
private theorem checked2384_2392 (i : Nat) (hl : 2384 ≤ i) (hh : i < 2392) :
    checkRoot i = true :=
  replay_split checked2384_2388 checked2388_2392 i hl hh
private theorem checked2392_2396 (i : Nat) (hl : 2392 ≤ i) (hh : i < 2396) :
    checkRoot i = true :=
  checkBlock_sound (start := 2392) (count := 4) rfl i hl hh
private theorem checked2396_2400 (i : Nat) (hl : 2396 ≤ i) (hh : i < 2400) :
    checkRoot i = true :=
  checkBlock_sound (start := 2396) (count := 4) rfl i hl hh
private theorem checked2392_2400 (i : Nat) (hl : 2392 ≤ i) (hh : i < 2400) :
    checkRoot i = true :=
  replay_split checked2392_2396 checked2396_2400 i hl hh
private theorem checked2384_2400 (i : Nat) (hl : 2384 ≤ i) (hh : i < 2400) :
    checkRoot i = true :=
  replay_split checked2384_2392 checked2392_2400 i hl hh
private theorem checked2368_2400 (i : Nat) (hl : 2368 ≤ i) (hh : i < 2400) :
    checkRoot i = true :=
  replay_split checked2368_2384 checked2384_2400 i hl hh
private theorem checked2400_2404 (i : Nat) (hl : 2400 ≤ i) (hh : i < 2404) :
    checkRoot i = true :=
  checkBlock_sound (start := 2400) (count := 4) rfl i hl hh
private theorem checked2404_2408 (i : Nat) (hl : 2404 ≤ i) (hh : i < 2408) :
    checkRoot i = true :=
  checkBlock_sound (start := 2404) (count := 4) rfl i hl hh
private theorem checked2400_2408 (i : Nat) (hl : 2400 ≤ i) (hh : i < 2408) :
    checkRoot i = true :=
  replay_split checked2400_2404 checked2404_2408 i hl hh
private theorem checked2408_2412 (i : Nat) (hl : 2408 ≤ i) (hh : i < 2412) :
    checkRoot i = true :=
  checkBlock_sound (start := 2408) (count := 4) rfl i hl hh
private theorem checked2412_2416 (i : Nat) (hl : 2412 ≤ i) (hh : i < 2416) :
    checkRoot i = true :=
  checkBlock_sound (start := 2412) (count := 4) rfl i hl hh
private theorem checked2408_2416 (i : Nat) (hl : 2408 ≤ i) (hh : i < 2416) :
    checkRoot i = true :=
  replay_split checked2408_2412 checked2412_2416 i hl hh
private theorem checked2400_2416 (i : Nat) (hl : 2400 ≤ i) (hh : i < 2416) :
    checkRoot i = true :=
  replay_split checked2400_2408 checked2408_2416 i hl hh
private theorem checked2416_2420 (i : Nat) (hl : 2416 ≤ i) (hh : i < 2420) :
    checkRoot i = true :=
  checkBlock_sound (start := 2416) (count := 4) rfl i hl hh
private theorem checked2420_2424 (i : Nat) (hl : 2420 ≤ i) (hh : i < 2424) :
    checkRoot i = true :=
  checkBlock_sound (start := 2420) (count := 4) rfl i hl hh
private theorem checked2416_2424 (i : Nat) (hl : 2416 ≤ i) (hh : i < 2424) :
    checkRoot i = true :=
  replay_split checked2416_2420 checked2420_2424 i hl hh
private theorem checked2424_2428 (i : Nat) (hl : 2424 ≤ i) (hh : i < 2428) :
    checkRoot i = true :=
  checkBlock_sound (start := 2424) (count := 4) rfl i hl hh
private theorem checked2428_2432 (i : Nat) (hl : 2428 ≤ i) (hh : i < 2432) :
    checkRoot i = true :=
  checkBlock_sound (start := 2428) (count := 4) rfl i hl hh
private theorem checked2424_2432 (i : Nat) (hl : 2424 ≤ i) (hh : i < 2432) :
    checkRoot i = true :=
  replay_split checked2424_2428 checked2428_2432 i hl hh
private theorem checked2416_2432 (i : Nat) (hl : 2416 ≤ i) (hh : i < 2432) :
    checkRoot i = true :=
  replay_split checked2416_2424 checked2424_2432 i hl hh
private theorem checked2400_2432 (i : Nat) (hl : 2400 ≤ i) (hh : i < 2432) :
    checkRoot i = true :=
  replay_split checked2400_2416 checked2416_2432 i hl hh
private theorem checked2368_2432 (i : Nat) (hl : 2368 ≤ i) (hh : i < 2432) :
    checkRoot i = true :=
  replay_split checked2368_2400 checked2400_2432 i hl hh
private theorem checked2304_2432 (i : Nat) (hl : 2304 ≤ i) (hh : i < 2432) :
    checkRoot i = true :=
  replay_split checked2304_2368 checked2368_2432 i hl hh

theorem covered (i : Nat) (hl : 2304 ≤ i)
    (hh : i < 2432) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns_checked (YoshidaTen.catalog_bound i) (checked2304_2432 i hl hh)

set_option linter.style.longLine.maxLineLength 248

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots2304
