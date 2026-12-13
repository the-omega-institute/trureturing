/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block1/Roots2432
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block1/Roots2432.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Data

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots2432

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 3648), (1, leaf 3649)],
  branch [(0, leaf 3641), (1, leaf 3642)],
  branch [(0, leaf 3652), (1, leaf 3653)],
  branch [(0, leaf 3650), (1, leaf 3651)],
  branch [(0, leaf 3648), (1, leaf 3649)],
  branch [(0, leaf 3654), (128, branch [(0, leaf 1171), (1, leaf 1172)]), (129, leaf 3655), (130, leaf 3656), (131, leaf 3657), (132, leaf 3658), (136, leaf 3659), (144, leaf 3660), (160, leaf 3661), (192, branch [(0, leaf 1171), (1, leaf 1172)])],
  branch [(0, leaf 3662), (1, leaf 3663), (3, leaf 3664)],
  branch [(0, leaf 3665), (1, leaf 3666), (3, leaf 3667), (7, leaf 3668), (15, leaf 3669)],
  branch [(0, leaf 3670), (1, leaf 3671), (3, leaf 3672)],
  branch [(0, leaf 3673), (1, leaf 3674)],
  branch [(0, leaf 3673), (1, leaf 3674)],
  branch [(0, leaf 3675), (1, leaf 3676)],
  branch [(0, leaf 3677), (1, leaf 3678)],
  branch [(0, leaf 3673), (1, leaf 3674)],
  branch [(0, leaf 3679), (1, leaf 3680)],
  branch [(0, leaf 3677), (1, leaf 3678)],
  branch [(0, leaf 3673), (1, leaf 3674)],
  branch [(0, leaf 3681), (1, leaf 3682)],
  branch [(0, leaf 3673), (1, leaf 3674)],
  branch [(0, leaf 3652), (1, leaf 3676)],
  branch [(0, leaf 3675), (1, leaf 3676)],
  branch [(0, leaf 3677), (1, leaf 3678)],
  branch [(0, leaf 3673), (1, leaf 3674)],
  branch [(0, leaf 3683), (128, branch [(0, leaf 1171), (1, leaf 1173)]), (129, leaf 3676), (130, leaf 3684), (132, leaf 3685), (136, leaf 3686), (144, leaf 3687), (160, leaf 3688), (192, branch [(0, leaf 1171), (1, leaf 1173)])],
  branch [(0, leaf 3689), (1, leaf 3690)],
  branch [(0, leaf 3691), (1, leaf 3692)],
  branch [(0, leaf 3693), (1, leaf 3694), (3, leaf 3695), (7, leaf 3696), (15, leaf 3697)],
  branch [(0, leaf 3698), (1, leaf 3699)],
  branch [(0, leaf 3700), (1, leaf 3701), (3, leaf 3702), (7, leaf 3703), (15, leaf 3697)],
  branch [(0, leaf 3698), (1, leaf 3699)],
  branch [(0, leaf 3704), (1, leaf 3705), (3, leaf 3706), (7, leaf 3707), (15, leaf 3697)],
  branch [(0, leaf 3698), (1, leaf 3699)],
  branch [(0, leaf 3708), (1, leaf 3709), (3, leaf 3710), (7, leaf 3711), (15, leaf 3712)],
  branch [(0, leaf 3713), (1, leaf 3714)],
  branch [(0, leaf 3715), (1, leaf 3716)],
  branch [(0, leaf 3689), (1, leaf 3690)],
  branch [(0, leaf 3691), (1, leaf 3692)],
  branch [(0, leaf 3717), (1, leaf 3718), (2, leaf 3719), (3, leaf 3720), (7, leaf 3721), (15, leaf 3697)],
  branch [(0, leaf 3698), (1, leaf 3699)],
  branch [(0, leaf 3722), (128, branch [(0, leaf 1174), (1, leaf 1175)]), (129, leaf 3723), (130, leaf 3724), (131, leaf 3725), (132, leaf 3726), (136, leaf 3727), (144, leaf 3728), (160, leaf 3729), (192, branch [(0, leaf 1174), (1, leaf 1175)])],
  branch [(0, leaf 3730), (1, leaf 3731)],
  branch [(0, leaf 3732), (1, leaf 3733), (3, leaf 3734), (7, leaf 3735), (15, leaf 3736)],
  branch [(0, leaf 3737), (1, leaf 3738)],
  branch [(0, leaf 3739), (1, leaf 3740)],
  branch [(0, leaf 3730), (1, leaf 3731)],
  branch [(0, leaf 3741), (1, leaf 3676)],
  branch [(0, leaf 3742), (1, leaf 3743)],
  branch [(0, leaf 3744), (1, leaf 3745)],
  branch [(0, leaf 3652), (1, leaf 3676)],
  branch [(0, leaf 3741), (1, leaf 3676)],
  branch [(0, leaf 3742), (1, leaf 3743)],
  branch [(0, leaf 3744), (1, leaf 3745)],
  branch [(0, leaf 3746), (128, branch [(0, leaf 1176), (1, leaf 1173)]), (129, leaf 3676), (130, leaf 3747), (132, leaf 3748), (136, leaf 3727), (144, leaf 3687), (160, leaf 3688), (192, branch [(0, leaf 1176), (1, leaf 1173)])],
  branch [(0, leaf 3693), (1, leaf 3749), (3, leaf 3750), (7, leaf 3751), (15, leaf 3697)],
  branch [(0, leaf 3698), (1, leaf 3699)],
  branch [(0, leaf 3715), (1, leaf 3716)],
  branch [(0, leaf 3652), (1, leaf 3676)],
  branch [(0, leaf 3752), (1, leaf 3753)],
  branch [(0, leaf 3754), (1, leaf 3755), (3, leaf 3756), (7, leaf 3757), (15, leaf 3758)],
  branch [(0, leaf 3759), (1, leaf 3760)],
  branch [(0, leaf 3761), (1, leaf 3762), (3, leaf 3763), (7, leaf 3764), (15, leaf 3758)],
  branch [(0, leaf 3765), (1, leaf 3760)],
  branch [(0, leaf 3766), (1, leaf 3767), (3, leaf 3768), (7, leaf 3769), (15, leaf 3770)],
  branch [(0, leaf 3771), (1, leaf 3760)],
  branch [(0, leaf 3772), (1, leaf 3773), (3, leaf 3774), (7, leaf 3775), (15, leaf 3776)],
  branch [(0, leaf 3766), (1, leaf 3767), (3, leaf 3768), (7, leaf 3769), (15, leaf 3770)],
  branch [(0, leaf 3777), (1, leaf 3778)],
  branch [(0, leaf 3771), (1, leaf 3760)],
  branch [(0, leaf 3777), (1, leaf 3779), (3, leaf 3780), (7, leaf 3781), (15, leaf 3782)],
  branch [(0, leaf 3771), (1, leaf 3783), (3, leaf 3784), (7, leaf 3785), (15, leaf 3770)],
  branch [(0, leaf 3786), (1, leaf 3760)],
  branch [(0, leaf 3787), (1, leaf 3788)],
  branch [(0, leaf 3789), (1, leaf 3753)],
  branch [(0, leaf 3790), (1, leaf 3791), (3, leaf 3792), (7, leaf 3793), (15, leaf 3758)],
  branch [(0, leaf 3794), (1, leaf 3795)],
  branch [(0, leaf 3759), (1, leaf 3760)],
  branch [(0, leaf 3761), (1, leaf 3762), (3, leaf 3763), (7, leaf 3764), (15, leaf 3758)],
  branch [(0, leaf 3796), (1, leaf 3795)],
  branch [(0, leaf 3765), (1, leaf 3760)],
  branch [(0, leaf 3772), (1, leaf 3773), (3, leaf 3774), (7, leaf 3775), (15, leaf 3776)],
  branch [(0, leaf 3766), (1, leaf 3767), (3, leaf 3768), (7, leaf 3769), (15, leaf 3770)],
  branch [(0, leaf 3777), (1, leaf 3778)],
  branch [(0, leaf 3771), (1, leaf 3760)],
  branch [(0, leaf 3797), (1, leaf 3798)],
  branch [(0, leaf 3789), (1, leaf 3753)],
  branch [(0, leaf 3799), (1, leaf 3800), (2, leaf 3801), (3, leaf 3802), (7, leaf 3803), (15, leaf 3758)],
  branch [(0, leaf 3794), (1, leaf 3795)],
  branch [(0, leaf 3759), (1, leaf 3760)],
  branch [(0, leaf 3804), (128, leaf 3805), (129, leaf 3806), (131, leaf 3807)],
  branch [(0, leaf 3808), (1, leaf 3809)],
  branch [(0, leaf 3810), (1, leaf 3811)],
  branch [(0, leaf 3812), (1, leaf 3813)],
  branch [(0, leaf 3814), (1, leaf 3815)],
  branch [(0, leaf 3816), (1, leaf 3811)],
  branch [(0, leaf 3817), (1, leaf 3818)],
  branch [(0, leaf 3819), (1, leaf 3813)],
  branch [(0, leaf 3820), (1, leaf 3815)],
  branch [(0, leaf 3821), (1, leaf 3818)],
  branch [(0, leaf 3822), (1, leaf 3815)],
  branch [(0, leaf 3823), (1, leaf 3824)],
  branch [(0, leaf 3825), (1, leaf 3815)],
  branch [(0, leaf 3826), (1, leaf 3827)],
  branch [(0, leaf 3828), (1, leaf 3813)],
  branch [(0, leaf 3822), (1, leaf 3815)],
  branch [(0, leaf 3826), (1, leaf 3827)],
  branch [(0, leaf 3823), (1, leaf 3829)],
  branch [(0, leaf 3825), (1, leaf 3815)],
  branch [(0, leaf 3826), (1, leaf 3827)],
  branch [(0, leaf 3830), (1, leaf 3831)],
  branch [(0, leaf 3832), (1, leaf 3809)],
  branch [(0, leaf 3810), (1, leaf 3811)],
  branch [(0, leaf 3833), (1, leaf 3818)],
  branch [(0, leaf 3812), (1, leaf 3813)],
  branch [(0, leaf 3814), (1, leaf 3815)],
  branch [(0, leaf 3816), (1, leaf 3811)],
  branch [(0, leaf 3819), (1, leaf 3813)],
  branch [(0, leaf 3820), (1, leaf 3815)],
  branch [(0, leaf 3821), (1, leaf 3818)],
  branch [(0, leaf 3828), (1, leaf 3813)],
  branch [(0, leaf 3822), (1, leaf 3815)],
  branch [(0, leaf 3826), (1, leaf 3827)],
  branch [(0, leaf 3834), (1, leaf 3831)],
  branch [(0, leaf 3832), (1, leaf 3809)],
  branch [(0, leaf 3810), (1, leaf 3811)],
  branch [(0, leaf 3812), (1, leaf 3813)],
  branch [(0, leaf 3814), (1, leaf 3815)],
  branch [(0, leaf 3835), (128, leaf 3836), (129, leaf 3831)],
  branch [(0, leaf 3837), (1, leaf 3838), (3, leaf 3839), (7, leaf 3840), (15, leaf 3841)]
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

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 2432 ≤ i)
    (hh : i < 2560) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked2432_2560 i hl hh)

set_option linter.style.longLine.maxLineLength 248

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots2432
