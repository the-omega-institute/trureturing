/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block1/Roots2304
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block1/Roots2304.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Data

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots2304

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 3538), (1, leaf 3102)],
  branch [(0, leaf 3225), (1, leaf 3226)],
  branch [(0, leaf 3542), (1, leaf 3233)],
  branch [(0, leaf 3539), (1, leaf 3123)],
  branch [(0, leaf 3536), (1, leaf 3115)],
  branch [(0, leaf 3537), (1, leaf 3221)],
  branch [(0, leaf 3538), (1, leaf 3102)],
  branch [(0, leaf 3543), (128, leaf 3234), (129, leaf 3130), (131, leaf 3430)],
  branch [(0, leaf 3259), (1, leaf 3260), (3, leaf 3261), (7, leaf 3262), (15, leaf 3240)],
  branch [(0, leaf 3544), (1, leaf 3545)],
  branch [(0, leaf 3265), (1, leaf 3546)],
  branch [(0, leaf 3547), (1, leaf 3548)],
  branch [(0, leaf 3257), (1, leaf 3258)],
  branch [(0, leaf 3270), (1, leaf 3271), (3, leaf 3272), (7, leaf 3273), (15, leaf 3240)],
  branch [(0, leaf 3544), (1, leaf 3545)],
  branch [(0, leaf 3265), (1, leaf 3546)],
  branch [(0, leaf 3259), (1, leaf 3260), (3, leaf 3261), (7, leaf 3262), (15, leaf 3240)],
  branch [(0, leaf 3544), (1, leaf 3545)],
  branch [(0, leaf 3265), (1, leaf 3546)],
  branch [(0, leaf 3241), (1, leaf 3242), (3, leaf 3243), (7, leaf 3244), (15, leaf 3549)],
  branch [(0, leaf 3246), (1, leaf 3247), (3, leaf 3248), (7, leaf 3249), (15, leaf 3550)],
  branch [(0, leaf 3274), (1, leaf 3275)],
  branch [(0, leaf 3547), (1, leaf 3548)],
  branch [(0, leaf 3257), (1, leaf 3258)],
  branch [(0, leaf 3276), (1, leaf 3277), (2, leaf 3278), (3, leaf 3279), (7, leaf 3280), (15, leaf 3240)],
  branch [(0, leaf 3544), (1, leaf 3545)],
  branch [(0, leaf 3265), (1, leaf 3546)],
  branch [(0, leaf 3551), (128, leaf 3282), (129, leaf 3552), (131, leaf 3355)],
  branch [(0, leaf 3292), (1, leaf 3293)],
  branch [(0, leaf 3294), (1, leaf 3295)],
  branch [(0, leaf 3553), (1, leaf 3554)],
  branch [(0, leaf 3298), (1, leaf 3293)],
  branch [(0, leaf 3292), (1, leaf 3293)],
  branch [(0, leaf 3294), (1, leaf 3295)],
  branch [(0, leaf 3553), (1, leaf 3554)],
  branch [(0, leaf 3292), (1, leaf 3293)],
  branch [(0, leaf 3294), (1, leaf 3295)],
  branch [(0, leaf 3553), (1, leaf 3554)],
  branch [(0, leaf 3294), (1, leaf 3295)],
  branch [(0, leaf 3553), (1, leaf 3554)],
  branch [(0, leaf 3289), (1, leaf 3448)],
  branch [(0, leaf 3299), (1, leaf 3293)],
  branch [(0, leaf 3298), (1, leaf 3293)],
  branch [(0, leaf 3292), (1, leaf 3293)],
  branch [(0, leaf 3294), (1, leaf 3295)],
  branch [(0, leaf 3553), (1, leaf 3554)],
  branch [(0, leaf 3555), (128, leaf 3412), (129, leaf 3293)],
  branch [(0, leaf 3556), (1, leaf 3293)],
  branch [(0, leaf 3514), (1, leaf 3293)],
  branch [(0, leaf 3556), (1, leaf 3293)],
  branch [(0, leaf 3557), (128, leaf 3516)],
  branch [(0, leaf 3558), (1, leaf 3482)],
  branch [(0, leaf 3559), (1, leaf 3473)],
  branch [(0, leaf 3560), (1, leaf 3475)],
  branch [(0, leaf 3561), (1, leaf 3477)],
  branch [(0, leaf 3540), (1, leaf 3479)],
  branch [(0, leaf 3542), (1, leaf 3482)],
  branch [(0, leaf 3558), (1, leaf 3482)],
  branch [(0, leaf 3559), (1, leaf 3473)],
  branch [(0, leaf 3560), (1, leaf 3475)],
  branch [(0, leaf 3561), (1, leaf 3477)],
  branch [(0, leaf 3540), (1, leaf 3479)],
  branch [(0, leaf 3562), (128, leaf 3485)],
  branch [(0, leaf 3491), (1, leaf 3563)],
  branch [(0, leaf 3494), (1, leaf 3564), (3, leaf 3565), (7, leaf 3566), (15, leaf 3490)],
  branch [(0, leaf 3567), (1, leaf 3568)],
  branch [(0, leaf 3491), (1, leaf 3563)],
  branch [(0, leaf 3569), (1, leaf 3178), (3, leaf 3180), (7, leaf 3570), (23, leaf 3571), (55, leaf 3572), (64, leaf 3573), (119, leaf 3574), (247, branch [(0, leaf 1167), (1, leaf 1168)]), (255, leaf 3490)],
  branch [(0, leaf 3504), (128, leaf 3505), (129, leaf 3575), (131, leaf 3576)],
  branch [(0, leaf 3512), (1, leaf 3293)],
  branch [(0, leaf 3507), (1, leaf 3577)],
  branch [(0, leaf 3509), (1, leaf 3191)],
  branch [(0, leaf 3510), (1, leaf 3511)],
  branch [(0, leaf 3514), (1, leaf 3293)],
  branch [(0, leaf 3512), (1, leaf 3293)],
  branch [(0, leaf 3507), (1, leaf 3577)],
  branch [(0, leaf 3509), (1, leaf 3191)],
  branch [(0, leaf 3510), (1, leaf 3511)],
  branch [(0, leaf 3515), (128, leaf 3516)],
  branch [(0, leaf 3514), (1, leaf 3293)],
  branch [(0, leaf 3578), (1, leaf 3293), (64, leaf 3579), (128, leaf 3516)],
  branch [(0, leaf 3580), (1, leaf 3581), (3, leaf 3582), (7, leaf 3583), (15, leaf 3584)],
  branch [(0, leaf 3585), (1, leaf 3586)],
  branch [(0, leaf 3587), (1, leaf 3588), (3, leaf 3589), (7, leaf 3590), (15, leaf 3591)],
  branch [(0, leaf 3592), (1, leaf 3593), (3, leaf 3594)],
  branch [(0, leaf 3592), (1, leaf 3593), (3, leaf 3595), (7, leaf 3596), (15, leaf 3597)],
  branch [(0, leaf 3587), (1, leaf 3588), (3, leaf 3589), (7, leaf 3590), (15, leaf 3591)],
  branch [(0, leaf 3598), (1, leaf 3581), (3, leaf 3599), (7, leaf 3600), (15, leaf 3584)],
  branch [(0, leaf 3592), (1, leaf 3601)],
  branch [(0, leaf 3602), (1, leaf 3603)],
  branch [(0, leaf 3592), (1, leaf 3593), (3, leaf 3595), (7, leaf 3596), (15, leaf 3604)],
  branch [(0, leaf 3605), (1, leaf 3606)],
  branch [(0, leaf 3607), (1, leaf 3608), (3, leaf 3609), (7, leaf 3610), (15, leaf 3611)],
  branch [(0, leaf 3612), (1, leaf 3613)],
  branch [(0, leaf 3587), (1, leaf 3588), (3, leaf 3589), (7, leaf 3590), (15, leaf 3591)],
  branch [(0, leaf 3592), (1, leaf 3593), (3, leaf 3594)],
  branch [(0, leaf 3614), (1, leaf 3615), (3, leaf 3616), (7, leaf 3617), (15, leaf 3611)],
  branch [(0, leaf 3612), (1, leaf 3613)],
  branch [(0, leaf 3585), (1, leaf 3586)],
  branch [(0, leaf 3587), (1, leaf 3588), (3, leaf 3589), (7, leaf 3590), (15, leaf 3591)],
  branch [(0, leaf 3592), (1, leaf 3601)],
  branch [(0, leaf 3592), (1, leaf 3593), (3, leaf 3595), (7, leaf 3596), (15, leaf 3604)],
  branch [(0, leaf 3618), (1, leaf 3619)],
  branch [(0, leaf 3620), (1, leaf 3621), (3, leaf 3622), (7, leaf 3623), (15, leaf 3611)],
  branch [(0, leaf 3612), (1, leaf 3613)],
  branch [(0, leaf 3605), (1, leaf 3606)],
  branch [(0, leaf 3607), (1, leaf 3608), (3, leaf 3609), (7, leaf 3610), (15, leaf 3611)],
  branch [(0, leaf 3612), (1, leaf 3613)],
  branch [(0, leaf 3587), (1, leaf 3588), (3, leaf 3589), (7, leaf 3590), (15, leaf 3591)],
  branch [(0, leaf 3592), (1, leaf 3601)],
  branch [(0, leaf 3624), (1, leaf 3625)],
  branch [(0, leaf 3618), (1, leaf 3619)],
  branch [(0, leaf 3626), (1, leaf 3627), (2, leaf 3628), (3, leaf 3629), (7, leaf 3630), (15, leaf 3611)],
  branch [(0, leaf 3612), (1, leaf 3613)],
  branch [(0, leaf 3631), (128, branch [(0, leaf 1169), (1, leaf 1170)]), (129, leaf 3632), (130, leaf 3633), (131, leaf 3634), (132, leaf 3635), (136, leaf 3636), (144, leaf 3637), (160, leaf 3638), (192, branch [(0, leaf 1169), (1, leaf 1170)])],
  branch [(0, leaf 3639), (1, leaf 3640)],
  branch [(0, leaf 3641), (1, leaf 3642)],
  branch [(0, leaf 3643), (1, leaf 3644), (3, leaf 3645)],
  branch [(0, leaf 3646), (1, leaf 3647)],
  branch [(0, leaf 3648), (1, leaf 3649)],
  branch [(0, leaf 3641), (1, leaf 3642)],
  branch [(0, leaf 3648), (1, leaf 3649)],
  branch [(0, leaf 3639), (1, leaf 3640)],
  branch [(0, leaf 3641), (1, leaf 3642)],
  branch [(0, leaf 3643), (1, leaf 3644), (3, leaf 3645)],
  branch [(0, leaf 3650), (1, leaf 3651)],
  branch [(0, leaf 3648), (1, leaf 3649)],
  branch [(0, leaf 3646), (1, leaf 3647)]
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

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 2304 ≤ i)
    (hh : i < 2432) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked2304_2432 i hl hh)

set_option linter.style.longLine.maxLineLength 248

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots2304
