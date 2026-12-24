/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block1/Roots2432
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block1/Roots2432.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots2432

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 3273), (1, leaf 3274)],
  branch [(0, leaf 3266), (1, leaf 3267)],
  branch [(0, leaf 3277), (1, leaf 3278)],
  branch [(0, leaf 3275), (1, leaf 3276)],
  branch [(0, leaf 3273), (1, leaf 3274)],
  branch [(0, leaf 3279), (128, branch [(0, leaf 1229), (1, leaf 1230)]), (129, leaf 3280), (130, leaf 3281), (131, leaf 3282), (132, leaf 3283), (136, leaf 3261), (144, leaf 3284), (160, leaf 3285), (192, branch [(0, leaf 1229), (1, leaf
    1230)])],
  branch [(0, leaf 3286), (1, leaf 3287), (3, leaf 3288)],
  branch [(0, leaf 3289), (1, leaf 3290), (3, leaf 3291), (7, leaf 3292), (15, leaf 3293)],
  branch [(0, leaf 3294), (1, leaf 3295), (2, leaf 3296), (3, leaf 3297)],
  branch [(0, leaf 3264), (1, leaf 3298)],
  branch [(0, leaf 3264), (1, leaf 3298)],
  branch [(0, leaf 3299), (1, leaf 3300)],
  branch [(0, leaf 3301), (1, leaf 3302)],
  branch [(0, leaf 3264), (1, leaf 3298)],
  branch [(0, leaf 3303), (1, leaf 3304)],
  branch [(0, leaf 3301), (1, leaf 3302)],
  branch [(0, leaf 3264), (1, leaf 3298)],
  branch [(0, leaf 3305), (1, leaf 3306)],
  branch [(0, leaf 3264), (1, leaf 3298)],
  branch [(0, leaf 3307), (1, leaf 3308)],
  branch [(0, leaf 3299), (1, leaf 3300)],
  branch [(0, leaf 3301), (1, leaf 3302)],
  branch [(0, leaf 3264), (1, leaf 3298)],
  branch [(0, leaf 3309), (128, branch [(0, leaf 1229), (1, leaf 1231)]), (129, leaf 3310), (130, leaf 3311), (131, leaf 3312), (132, leaf 3313), (136, leaf 3314), (144, leaf 3315), (160, leaf 3316), (192, branch [(0, leaf 1229), (1, leaf
    1231)])],
  branch [(0, leaf 3317), (1, leaf 3318)],
  branch [(0, leaf 3319), (1, leaf 3320)],
  branch [(0, leaf 3321), (1, leaf 3322), (3, leaf 3323), (7, leaf 3324), (15, leaf 3325)],
  branch [(0, leaf 3326), (1, leaf 3327)],
  branch [(0, leaf 3328), (1, leaf 3329), (3, leaf 3330), (7, leaf 3331), (15, leaf 3325)],
  branch [(0, leaf 3326), (1, leaf 3327)],
  branch [(0, leaf 3332), (1, leaf 3333), (3, leaf 3334), (7, leaf 3335), (15, leaf 3325)],
  branch [(0, leaf 3326), (1, leaf 3327)],
  branch [(0, leaf 3336), (1, leaf 3337), (3, leaf 3338), (7, leaf 3339), (15, leaf 3340)],
  branch [(0, leaf 3341), (1, leaf 3342)],
  branch [(0, leaf 3248), (1, leaf 3343)],
  branch [(0, leaf 3317), (1, leaf 3318)],
  branch [(0, leaf 3319), (1, leaf 3320)],
  branch [(0, leaf 3344), (1, leaf 3345), (2, leaf 3346), (3, leaf 3347), (7, leaf 3348), (15, leaf 3325)],
  branch [(0, leaf 3326), (1, leaf 3327)],
  branch [(0, leaf 3349), (128, branch [(0, leaf 1227), (1, leaf 1232)]), (129, leaf 3350), (130, leaf 3351), (131, leaf 3352), (132, leaf 3353), (136, leaf 3354), (144, leaf 3355), (160, leaf 3356), (192, branch [(0, leaf 1227), (1, leaf
    1232)])],
  branch [(0, leaf 3357), (1, leaf 3358)],
  branch [(0, leaf 3359), (1, leaf 3360), (3, leaf 3361), (7, leaf 3362), (15, leaf 3363)],
  branch [(0, leaf 3364), (1, leaf 3365)],
  branch [(0, leaf 3366), (1, leaf 3367)],
  branch [(0, leaf 3357), (1, leaf 3358)],
  branch [(0, leaf 3368), (1, leaf 3369)],
  branch [(0, leaf 3370), (1, leaf 3369)],
  branch [(0, leaf 3371), (1, leaf 3372)],
  branch [(0, leaf 3307), (1, leaf 3369)],
  branch [(0, leaf 3368), (1, leaf 3369)],
  branch [(0, leaf 3370), (1, leaf 3369)],
  branch [(0, leaf 3371), (1, leaf 3372)],
  branch [(0, leaf 3373), (128, branch [(0, leaf 1233), (1, leaf 1234)]), (129, leaf 3369), (130, leaf 3374), (132, leaf 3375), (136, leaf 3376), (144, leaf 3315), (160, leaf 3316), (192, branch [(0, leaf 1233), (1, leaf 1234)])],
  branch [(0, leaf 3321), (1, leaf 3377), (3, leaf 3378), (7, leaf 3379), (15, leaf 3325)],
  branch [(0, leaf 3326), (1, leaf 3327)],
  branch [(0, leaf 3248), (1, leaf 3343)],
  branch [(0, leaf 3307), (1, leaf 3369)],
  branch [(0, leaf 3380), (1, leaf 3381)],
  branch [(0, leaf 3382), (1, leaf 3383), (3, leaf 3384), (7, leaf 3385), (15, leaf 3386)],
  branch [(0, leaf 3387), (1, leaf 3388)],
  branch [(0, leaf 3389), (1, leaf 3390), (3, leaf 3391), (7, leaf 3392), (15, leaf 3386)],
  branch [(0, leaf 3387), (1, leaf 3388)],
  branch [(0, leaf 3393), (1, leaf 3394), (3, leaf 3395), (7, leaf 3396), (15, leaf 3397)],
  branch [(0, leaf 3398), (1, leaf 3388)],
  branch [(0, leaf 3399), (1, leaf 3400), (3, leaf 3401), (7, leaf 3402), (15, leaf 3403)],
  branch [(0, leaf 3393), (1, leaf 3394), (3, leaf 3395), (7, leaf 3396), (15, leaf 3397)],
  branch [(0, leaf 3404), (1, leaf 3405)],
  branch [(0, leaf 3398), (1, leaf 3388)],
  branch [(0, leaf 3404), (1, leaf 3406), (3, leaf 3407), (7, leaf 3408), (15, leaf 3409)],
  branch [(0, leaf 3398), (1, leaf 3410), (3, leaf 3411), (7, leaf 3412), (15, leaf 3397)],
  branch [(0, leaf 3413), (1, leaf 3388)],
  branch [(0, leaf 3414), (1, leaf 3415)],
  branch [(0, leaf 3380), (1, leaf 3381)],
  branch [(0, leaf 3416), (1, leaf 3417), (3, leaf 3418), (7, leaf 3419), (15, leaf 3386)],
  branch [(0, leaf 3420), (1, leaf 3421)],
  branch [(0, leaf 3387), (1, leaf 3388)],
  branch [(0, leaf 3389), (1, leaf 3390), (3, leaf 3391), (7, leaf 3392), (15, leaf 3386)],
  branch [(0, leaf 3420), (1, leaf 3421)],
  branch [(0, leaf 3387), (1, leaf 3388)],
  branch [(0, leaf 3399), (1, leaf 3400), (3, leaf 3401), (7, leaf 3402), (15, leaf 3403)],
  branch [(0, leaf 3393), (1, leaf 3394), (3, leaf 3395), (7, leaf 3396), (15, leaf 3397)],
  branch [(0, leaf 3404), (1, leaf 3405)],
  branch [(0, leaf 3398), (1, leaf 3388)],
  branch [(0, leaf 3422), (1, leaf 3423)],
  branch [(0, leaf 3380), (1, leaf 3381)],
  branch [(0, leaf 3424), (1, leaf 3425), (2, leaf 3426), (3, leaf 3427), (7, leaf 3428), (15, leaf 3386)],
  branch [(0, leaf 3420), (1, leaf 3421)],
  branch [(0, leaf 3387), (1, leaf 3388)],
  branch [(0, leaf 3429), (128, leaf 3430), (129, leaf 3431), (131, leaf 3432)],
  branch [(0, leaf 3433), (1, leaf 3434)],
  branch [(0, leaf 3435), (1, leaf 3436)],
  branch [(0, leaf 3437), (1, leaf 3438)],
  branch [(0, leaf 3439), (1, leaf 3440)],
  branch [(0, leaf 3435), (1, leaf 3436)],
  branch [(0, leaf 3441), (1, leaf 3442)],
  branch [(0, leaf 3437), (1, leaf 3438)],
  branch [(0, leaf 3439), (1, leaf 3440)],
  branch [(0, leaf 3441), (1, leaf 3442)],
  branch [(0, leaf 3439), (1, leaf 3440)],
  branch [(0, leaf 3437), (1, leaf 3443)],
  branch [(0, leaf 3444), (1, leaf 3440)],
  branch [(0, leaf 3445), (1, leaf 3446)],
  branch [(0, leaf 3437), (1, leaf 3438)],
  branch [(0, leaf 3439), (1, leaf 3440)],
  branch [(0, leaf 3445), (1, leaf 3446)],
  branch [(0, leaf 3437), (1, leaf 3447)],
  branch [(0, leaf 3444), (1, leaf 3440)],
  branch [(0, leaf 3445), (1, leaf 3446)],
  branch [(0, leaf 3448), (1, leaf 3449)],
  branch [(0, leaf 3433), (1, leaf 3434)],
  branch [(0, leaf 3435), (1, leaf 3436)],
  branch [(0, leaf 3441), (1, leaf 3442)],
  branch [(0, leaf 3437), (1, leaf 3438)],
  branch [(0, leaf 3439), (1, leaf 3440)],
  branch [(0, leaf 3435), (1, leaf 3436)],
  branch [(0, leaf 3437), (1, leaf 3438)],
  branch [(0, leaf 3439), (1, leaf 3440)],
  branch [(0, leaf 3441), (1, leaf 3442)],
  branch [(0, leaf 3437), (1, leaf 3438)],
  branch [(0, leaf 3439), (1, leaf 3440)],
  branch [(0, leaf 3445), (1, leaf 3446)],
  branch [(0, leaf 3450), (1, leaf 3451)],
  branch [(0, leaf 3433), (1, leaf 3434)],
  branch [(0, leaf 3435), (1, leaf 3436)],
  branch [(0, leaf 3437), (1, leaf 3438)],
  branch [(0, leaf 3439), (1, leaf 3440)],
  branch [(0, leaf 3452), (128, leaf 3453), (129, leaf 3454), (131, leaf 3455)],
  branch [(0, leaf 3456), (1, leaf 3457), (3, leaf 3458), (7, leaf 3459), (15, leaf 3460)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 4 8 (catalog8 i) (roots.getD (i - 2432) (leaf 0))

private theorem checked2432_2436 (i : Nat) (hl : 2432 ≤ i) (hh : i < 2436) :
    checkRoot i = true :=
  checkBlock_sound (start := 2432) (count := 4) rfl i hl hh
private theorem checked2436_2440 (i : Nat) (hl : 2436 ≤ i) (hh : i < 2440) :
    checkRoot i = true :=
  checkBlock_sound (start := 2436) (count := 4) rfl i hl hh
private theorem checked2432_2440 (i : Nat) (hl : 2432 ≤ i) (hh : i < 2440) :
    checkRoot i = true :=
  replay_split checked2432_2436 checked2436_2440 i hl hh
private theorem checked2440_2444 (i : Nat) (hl : 2440 ≤ i) (hh : i < 2444) :
    checkRoot i = true :=
  checkBlock_sound (start := 2440) (count := 4) rfl i hl hh
private theorem checked2444_2448 (i : Nat) (hl : 2444 ≤ i) (hh : i < 2448) :
    checkRoot i = true :=
  checkBlock_sound (start := 2444) (count := 4) rfl i hl hh
private theorem checked2440_2448 (i : Nat) (hl : 2440 ≤ i) (hh : i < 2448) :
    checkRoot i = true :=
  replay_split checked2440_2444 checked2444_2448 i hl hh
private theorem checked2432_2448 (i : Nat) (hl : 2432 ≤ i) (hh : i < 2448) :
    checkRoot i = true :=
  replay_split checked2432_2440 checked2440_2448 i hl hh
private theorem checked2448_2452 (i : Nat) (hl : 2448 ≤ i) (hh : i < 2452) :
    checkRoot i = true :=
  checkBlock_sound (start := 2448) (count := 4) rfl i hl hh
private theorem checked2452_2456 (i : Nat) (hl : 2452 ≤ i) (hh : i < 2456) :
    checkRoot i = true :=
  checkBlock_sound (start := 2452) (count := 4) rfl i hl hh
private theorem checked2448_2456 (i : Nat) (hl : 2448 ≤ i) (hh : i < 2456) :
    checkRoot i = true :=
  replay_split checked2448_2452 checked2452_2456 i hl hh
private theorem checked2456_2460 (i : Nat) (hl : 2456 ≤ i) (hh : i < 2460) :
    checkRoot i = true :=
  checkBlock_sound (start := 2456) (count := 4) rfl i hl hh
private theorem checked2460_2464 (i : Nat) (hl : 2460 ≤ i) (hh : i < 2464) :
    checkRoot i = true :=
  checkBlock_sound (start := 2460) (count := 4) rfl i hl hh
private theorem checked2456_2464 (i : Nat) (hl : 2456 ≤ i) (hh : i < 2464) :
    checkRoot i = true :=
  replay_split checked2456_2460 checked2460_2464 i hl hh
private theorem checked2448_2464 (i : Nat) (hl : 2448 ≤ i) (hh : i < 2464) :
    checkRoot i = true :=
  replay_split checked2448_2456 checked2456_2464 i hl hh
private theorem checked2432_2464 (i : Nat) (hl : 2432 ≤ i) (hh : i < 2464) :
    checkRoot i = true :=
  replay_split checked2432_2448 checked2448_2464 i hl hh
private theorem checked2464_2468 (i : Nat) (hl : 2464 ≤ i) (hh : i < 2468) :
    checkRoot i = true :=
  checkBlock_sound (start := 2464) (count := 4) rfl i hl hh
private theorem checked2468_2472 (i : Nat) (hl : 2468 ≤ i) (hh : i < 2472) :
    checkRoot i = true :=
  checkBlock_sound (start := 2468) (count := 4) rfl i hl hh
private theorem checked2464_2472 (i : Nat) (hl : 2464 ≤ i) (hh : i < 2472) :
    checkRoot i = true :=
  replay_split checked2464_2468 checked2468_2472 i hl hh
private theorem checked2472_2476 (i : Nat) (hl : 2472 ≤ i) (hh : i < 2476) :
    checkRoot i = true :=
  checkBlock_sound (start := 2472) (count := 4) rfl i hl hh
private theorem checked2476_2480 (i : Nat) (hl : 2476 ≤ i) (hh : i < 2480) :
    checkRoot i = true :=
  checkBlock_sound (start := 2476) (count := 4) rfl i hl hh
private theorem checked2472_2480 (i : Nat) (hl : 2472 ≤ i) (hh : i < 2480) :
    checkRoot i = true :=
  replay_split checked2472_2476 checked2476_2480 i hl hh
private theorem checked2464_2480 (i : Nat) (hl : 2464 ≤ i) (hh : i < 2480) :
    checkRoot i = true :=
  replay_split checked2464_2472 checked2472_2480 i hl hh
private theorem checked2480_2484 (i : Nat) (hl : 2480 ≤ i) (hh : i < 2484) :
    checkRoot i = true :=
  checkBlock_sound (start := 2480) (count := 4) rfl i hl hh
private theorem checked2484_2488 (i : Nat) (hl : 2484 ≤ i) (hh : i < 2488) :
    checkRoot i = true :=
  checkBlock_sound (start := 2484) (count := 4) rfl i hl hh
private theorem checked2480_2488 (i : Nat) (hl : 2480 ≤ i) (hh : i < 2488) :
    checkRoot i = true :=
  replay_split checked2480_2484 checked2484_2488 i hl hh
private theorem checked2488_2492 (i : Nat) (hl : 2488 ≤ i) (hh : i < 2492) :
    checkRoot i = true :=
  checkBlock_sound (start := 2488) (count := 4) rfl i hl hh
private theorem checked2492_2496 (i : Nat) (hl : 2492 ≤ i) (hh : i < 2496) :
    checkRoot i = true :=
  checkBlock_sound (start := 2492) (count := 4) rfl i hl hh
private theorem checked2488_2496 (i : Nat) (hl : 2488 ≤ i) (hh : i < 2496) :
    checkRoot i = true :=
  replay_split checked2488_2492 checked2492_2496 i hl hh
private theorem checked2480_2496 (i : Nat) (hl : 2480 ≤ i) (hh : i < 2496) :
    checkRoot i = true :=
  replay_split checked2480_2488 checked2488_2496 i hl hh
private theorem checked2464_2496 (i : Nat) (hl : 2464 ≤ i) (hh : i < 2496) :
    checkRoot i = true :=
  replay_split checked2464_2480 checked2480_2496 i hl hh
private theorem checked2432_2496 (i : Nat) (hl : 2432 ≤ i) (hh : i < 2496) :
    checkRoot i = true :=
  replay_split checked2432_2464 checked2464_2496 i hl hh
private theorem checked2496_2500 (i : Nat) (hl : 2496 ≤ i) (hh : i < 2500) :
    checkRoot i = true :=
  checkBlock_sound (start := 2496) (count := 4) rfl i hl hh
private theorem checked2500_2504 (i : Nat) (hl : 2500 ≤ i) (hh : i < 2504) :
    checkRoot i = true :=
  checkBlock_sound (start := 2500) (count := 4) rfl i hl hh
private theorem checked2496_2504 (i : Nat) (hl : 2496 ≤ i) (hh : i < 2504) :
    checkRoot i = true :=
  replay_split checked2496_2500 checked2500_2504 i hl hh
private theorem checked2504_2508 (i : Nat) (hl : 2504 ≤ i) (hh : i < 2508) :
    checkRoot i = true :=
  checkBlock_sound (start := 2504) (count := 4) rfl i hl hh
private theorem checked2508_2512 (i : Nat) (hl : 2508 ≤ i) (hh : i < 2512) :
    checkRoot i = true :=
  checkBlock_sound (start := 2508) (count := 4) rfl i hl hh
private theorem checked2504_2512 (i : Nat) (hl : 2504 ≤ i) (hh : i < 2512) :
    checkRoot i = true :=
  replay_split checked2504_2508 checked2508_2512 i hl hh
private theorem checked2496_2512 (i : Nat) (hl : 2496 ≤ i) (hh : i < 2512) :
    checkRoot i = true :=
  replay_split checked2496_2504 checked2504_2512 i hl hh
private theorem checked2512_2516 (i : Nat) (hl : 2512 ≤ i) (hh : i < 2516) :
    checkRoot i = true :=
  checkBlock_sound (start := 2512) (count := 4) rfl i hl hh
private theorem checked2516_2520 (i : Nat) (hl : 2516 ≤ i) (hh : i < 2520) :
    checkRoot i = true :=
  checkBlock_sound (start := 2516) (count := 4) rfl i hl hh
private theorem checked2512_2520 (i : Nat) (hl : 2512 ≤ i) (hh : i < 2520) :
    checkRoot i = true :=
  replay_split checked2512_2516 checked2516_2520 i hl hh
private theorem checked2520_2524 (i : Nat) (hl : 2520 ≤ i) (hh : i < 2524) :
    checkRoot i = true :=
  checkBlock_sound (start := 2520) (count := 4) rfl i hl hh
private theorem checked2524_2528 (i : Nat) (hl : 2524 ≤ i) (hh : i < 2528) :
    checkRoot i = true :=
  checkBlock_sound (start := 2524) (count := 4) rfl i hl hh
private theorem checked2520_2528 (i : Nat) (hl : 2520 ≤ i) (hh : i < 2528) :
    checkRoot i = true :=
  replay_split checked2520_2524 checked2524_2528 i hl hh
private theorem checked2512_2528 (i : Nat) (hl : 2512 ≤ i) (hh : i < 2528) :
    checkRoot i = true :=
  replay_split checked2512_2520 checked2520_2528 i hl hh
private theorem checked2496_2528 (i : Nat) (hl : 2496 ≤ i) (hh : i < 2528) :
    checkRoot i = true :=
  replay_split checked2496_2512 checked2512_2528 i hl hh
private theorem checked2528_2532 (i : Nat) (hl : 2528 ≤ i) (hh : i < 2532) :
    checkRoot i = true :=
  checkBlock_sound (start := 2528) (count := 4) rfl i hl hh
private theorem checked2532_2536 (i : Nat) (hl : 2532 ≤ i) (hh : i < 2536) :
    checkRoot i = true :=
  checkBlock_sound (start := 2532) (count := 4) rfl i hl hh
private theorem checked2528_2536 (i : Nat) (hl : 2528 ≤ i) (hh : i < 2536) :
    checkRoot i = true :=
  replay_split checked2528_2532 checked2532_2536 i hl hh
private theorem checked2536_2540 (i : Nat) (hl : 2536 ≤ i) (hh : i < 2540) :
    checkRoot i = true :=
  checkBlock_sound (start := 2536) (count := 4) rfl i hl hh
private theorem checked2540_2544 (i : Nat) (hl : 2540 ≤ i) (hh : i < 2544) :
    checkRoot i = true :=
  checkBlock_sound (start := 2540) (count := 4) rfl i hl hh
private theorem checked2536_2544 (i : Nat) (hl : 2536 ≤ i) (hh : i < 2544) :
    checkRoot i = true :=
  replay_split checked2536_2540 checked2540_2544 i hl hh
private theorem checked2528_2544 (i : Nat) (hl : 2528 ≤ i) (hh : i < 2544) :
    checkRoot i = true :=
  replay_split checked2528_2536 checked2536_2544 i hl hh
private theorem checked2544_2548 (i : Nat) (hl : 2544 ≤ i) (hh : i < 2548) :
    checkRoot i = true :=
  checkBlock_sound (start := 2544) (count := 4) rfl i hl hh
private theorem checked2548_2552 (i : Nat) (hl : 2548 ≤ i) (hh : i < 2552) :
    checkRoot i = true :=
  checkBlock_sound (start := 2548) (count := 4) rfl i hl hh
private theorem checked2544_2552 (i : Nat) (hl : 2544 ≤ i) (hh : i < 2552) :
    checkRoot i = true :=
  replay_split checked2544_2548 checked2548_2552 i hl hh
private theorem checked2552_2556 (i : Nat) (hl : 2552 ≤ i) (hh : i < 2556) :
    checkRoot i = true :=
  checkBlock_sound (start := 2552) (count := 4) rfl i hl hh
private theorem checked2556_2560 (i : Nat) (hl : 2556 ≤ i) (hh : i < 2560) :
    checkRoot i = true :=
  checkBlock_sound (start := 2556) (count := 4) rfl i hl hh
private theorem checked2552_2560 (i : Nat) (hl : 2552 ≤ i) (hh : i < 2560) :
    checkRoot i = true :=
  replay_split checked2552_2556 checked2556_2560 i hl hh
private theorem checked2544_2560 (i : Nat) (hl : 2544 ≤ i) (hh : i < 2560) :
    checkRoot i = true :=
  replay_split checked2544_2552 checked2552_2560 i hl hh
private theorem checked2528_2560 (i : Nat) (hl : 2528 ≤ i) (hh : i < 2560) :
    checkRoot i = true :=
  replay_split checked2528_2544 checked2544_2560 i hl hh
private theorem checked2496_2560 (i : Nat) (hl : 2496 ≤ i) (hh : i < 2560) :
    checkRoot i = true :=
  replay_split checked2496_2528 checked2528_2560 i hl hh
private theorem checked2432_2560 (i : Nat) (hl : 2432 ≤ i) (hh : i < 2560) :
    checkRoot i = true :=
  replay_split checked2432_2496 checked2496_2560 i hl hh

theorem covered (i : Nat) (hl : 2432 ≤ i)
    (hh : i < 2560) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns_checked (YoshidaTen.catalog_bound i) (checked2432_2560 i hl hh)

set_option linter.style.longLine.maxLineLength 248

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots2432
