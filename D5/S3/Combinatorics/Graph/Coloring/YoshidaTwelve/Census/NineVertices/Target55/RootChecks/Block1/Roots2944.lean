/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block1/Roots2944
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block1/Roots2944.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots2944

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 3617), (1, leaf 3618)],
  branch [(0, leaf 3615), (1, leaf 3616)],
  branch [(0, leaf 3619), (1, leaf 3620)],
  branch [(0, leaf 3621), (1, leaf 3622)],
  branch [(0, leaf 3631), (128, leaf 3682), (129, leaf 3629)],
  branch [(0, leaf 3643), (1, leaf 3644)],
  branch [(0, leaf 3645), (1, leaf 3636)],
  branch [(0, leaf 3637), (1, leaf 3638)],
  branch [(0, leaf 3637), (1, leaf 3638)],
  branch [(0, leaf 3639), (1, leaf 3640)],
  branch [(0, leaf 3645), (1, leaf 3644)],
  branch [(0, leaf 3637), (1, leaf 3638)],
  branch [(0, leaf 3661), (1, leaf 3662)],
  branch [(0, leaf 3648), (1, leaf 3649)],
  branch [(0, leaf 3650), (1, leaf 3651)],
  branch [(0, leaf 3652), (1, leaf 3653)],
  branch [(0, leaf 3648), (1, leaf 3649)],
  branch [(0, leaf 3650), (1, leaf 3651)],
  branch [(0, leaf 3652), (1, leaf 3653)],
  branch [(0, leaf 3656), (1, leaf 3657)],
  branch [(0, leaf 3652), (1, leaf 3653)],
  branch [(0, leaf 3663), (1, leaf 3664)],
  branch [(0, leaf 3661), (1, leaf 3662)],
  branch [(0, leaf 3648), (1, leaf 3649)],
  branch [(0, leaf 3650), (1, leaf 3651)],
  branch [(0, leaf 3652), (1, leaf 3653)],
  branch [(0, leaf 3665), (128, leaf 3666), (129, leaf 3667), (131, leaf 3668)],
  branch [(0, leaf 3683), (1, leaf 3680)],
  branch [(0, leaf 3630), (1, leaf 3680)],
  branch [(0, leaf 3683), (1, leaf 3680)],
  branch [(0, leaf 3684), (128, leaf 3685)],
  branch [(0, leaf 3677), (1, leaf 3644)],
  branch [(0, leaf 3630), (1, leaf 3644)],
  branch [(0, leaf 3677), (1, leaf 3644)],
  branch [(0, leaf 3671), (1, leaf 3672)],
  branch [(0, leaf 3628), (1, leaf 3680)],
  branch [(0, leaf 3630), (1, leaf 3680)],
  branch [(0, leaf 3628), (1, leaf 3680)],
  branch [(0, leaf 3615), (1, leaf 3616)],
  branch [(0, leaf 3619), (1, leaf 3620)],
  branch [(0, leaf 3631), (128, leaf 3681)],
  branch [(0, leaf 3630), (1, leaf 3680)],
  branch [(0, leaf 3686), (64, leaf 3687), (128, leaf 3685)],
  branch [(0, leaf 3688), (1, leaf 3689), (3, leaf 3690), (7, leaf 3691), (15, leaf 3692)],
  branch [(0, leaf 3693), (1, leaf 3694)],
  branch [(0, leaf 3695), (1, leaf 3696)],
  branch [(0, leaf 3697), (1, leaf 3698), (3, leaf 3699), (7, leaf 3700), (15, leaf 3692)],
  branch [(0, leaf 3695), (1, leaf 3696)],
  branch [(0, leaf 3701), (1, leaf 3702), (3, leaf 3703), (7, leaf 3704), (15, leaf 3705)],
  branch [(0, leaf 3706), (1, leaf 3707), (3, leaf 3708), (7, leaf 3709), (15, leaf 3710)],
  branch [(0, leaf 3711), (1, leaf 3712), (3, leaf 3713), (7, leaf 3714), (15, leaf 3715)],
  branch [(0, leaf 3716), (1, leaf 3696)],
  branch [(0, leaf 3717), (1, leaf 3696)],
  branch [(0, leaf 3697), (1, leaf 3698), (3, leaf 3699), (7, leaf 3700), (15, leaf 3692)],
  branch [(0, leaf 3718), (1, leaf 3719)],
  branch [(0, leaf 3701), (1, leaf 3702), (3, leaf 3703), (7, leaf 3704), (15, leaf 3705)],
  branch [(0, leaf 3706), (1, leaf 3707), (3, leaf 3708), (7, leaf 3709), (15, leaf 3710)],
  branch [(0, leaf 3711), (1, leaf 3712), (3, leaf 3713), (7, leaf 3714), (15, leaf 3715)],
  branch [(0, leaf 3720), (1, leaf 3694)],
  branch [(0, leaf 3716), (1, leaf 3696)],
  branch [(0, leaf 3717), (1, leaf 3696)],
  branch [(0, leaf 3706), (1, leaf 3707), (3, leaf 3708), (7, leaf 3709), (15, leaf 3710)],
  branch [(0, leaf 3711), (1, leaf 3712), (3, leaf 3713), (7, leaf 3714), (15, leaf 3715)],
  branch [(0, leaf 3716), (1, leaf 3696)],
  branch [(0, leaf 3717), (1, leaf 3696)],
  branch [(0, leaf 3720), (1, leaf 3721), (3, leaf 3722), (7, leaf 3723), (15, leaf 3710)],
  branch [(0, leaf 3716), (1, leaf 3724), (3, leaf 3725), (7, leaf 3726), (15, leaf 3715)],
  branch [(0, leaf 3717), (1, leaf 3727), (3, leaf 3728), (7, leaf 3729), (15, leaf 3730)],
  branch [(0, leaf 3717), (1, leaf 3696)],
  branch [(0, leaf 3731), (1, leaf 3732)],
  branch [(0, leaf 3733), (1, leaf 3734)],
  branch [(0, leaf 3735), (1, leaf 3736), (3, leaf 3737), (7, leaf 3738), (15, leaf 3692)],
  branch [(0, leaf 3718), (1, leaf 3719)],
  branch [(0, leaf 3693), (1, leaf 3694)],
  branch [(0, leaf 3695), (1, leaf 3696)],
  branch [(0, leaf 3733), (1, leaf 3734)],
  branch [(0, leaf 3688), (1, leaf 3689), (3, leaf 3690), (7, leaf 3691), (15, leaf 3692)],
  branch [(0, leaf 3718), (1, leaf 3719)],
  branch [(0, leaf 3693), (1, leaf 3694)],
  branch [(0, leaf 3695), (1, leaf 3696)],
  branch [(0, leaf 3697), (1, leaf 3698), (3, leaf 3699), (7, leaf 3700), (15, leaf 3692)],
  branch [(0, leaf 3718), (1, leaf 3719)],
  branch [(0, leaf 3693), (1, leaf 3694)],
  branch [(0, leaf 3695), (1, leaf 3696)],
  branch [(0, leaf 3701), (1, leaf 3702), (3, leaf 3703), (7, leaf 3704), (15, leaf 3705)],
  branch [(0, leaf 3706), (1, leaf 3707), (3, leaf 3708), (7, leaf 3709), (15, leaf 3710)],
  branch [(0, leaf 3711), (1, leaf 3712), (3, leaf 3713), (7, leaf 3714), (15, leaf 3715)],
  branch [(0, leaf 3720), (1, leaf 3694)],
  branch [(0, leaf 3716), (1, leaf 3696)],
  branch [(0, leaf 3717), (1, leaf 3696)],
  branch [(0, leaf 3739), (1, leaf 3740)],
  branch [(0, leaf 3731), (1, leaf 3732)],
  branch [(0, leaf 3733), (1, leaf 3734)],
  branch [(0, leaf 3741), (1, leaf 3742), (2, leaf 3743), (3, leaf 3744), (7, leaf 3745), (15, leaf 3692)],
  branch [(0, leaf 3718), (1, leaf 3719)],
  branch [(0, leaf 3693), (1, leaf 3694)],
  branch [(0, leaf 3695), (1, leaf 3696)],
  branch [(0, leaf 3746), (128, leaf 2601), (129, leaf 3747), (131, leaf 3748)],
  branch [(0, leaf 3749), (1, leaf 3750)],
  branch [(0, leaf 3751), (1, leaf 3752)],
  branch [(0, leaf 3753), (1, leaf 3754)],
  branch [(0, leaf 3749), (1, leaf 3750)],
  branch [(0, leaf 3755), (1, leaf 3756)],
  branch [(0, leaf 3753), (1, leaf 3754)],
  branch [(0, leaf 3749), (1, leaf 3750)],
  branch [(0, leaf 3757), (1, leaf 3758)],
  branch [(0, leaf 3751), (1, leaf 3752)],
  branch [(0, leaf 3755), (1, leaf 3756)],
  branch [(0, leaf 3753), (1, leaf 3754)],
  branch [(0, leaf 3757), (1, leaf 3758)],
  branch [(0, leaf 3755), (1, leaf 3756)],
  branch [(0, leaf 3753), (1, leaf 3754)],
  branch [(0, leaf 3749), (1, leaf 3750)],
  branch [(0, leaf 3757), (1, leaf 3758)],
  branch [(0, leaf 3753), (1, leaf 3759)],
  branch [(0, leaf 3749), (1, leaf 3750)],
  branch [(0, leaf 3757), (1, leaf 3758)],
  branch [(0, leaf 3760), (1, leaf 3761)],
  branch [(0, leaf 3762), (1, leaf 3763)],
  branch [(0, leaf 3751), (1, leaf 3752)],
  branch [(0, leaf 3753), (1, leaf 3754)],
  branch [(0, leaf 3749), (1, leaf 3750)],
  branch [(0, leaf 3762), (1, leaf 3763)],
  branch [(0, leaf 3751), (1, leaf 3752)],
  branch [(0, leaf 3753), (1, leaf 3754)],
  branch [(0, leaf 3749), (1, leaf 3750)],
  branch [(0, leaf 3751), (1, leaf 3752)],
  branch [(0, leaf 3753), (1, leaf 3754)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 4 8 (catalog8 i) (roots.getD (i - 2944) (leaf 0))

private theorem checked2944_2948 (i : Nat) (hl : 2944 ≤ i) (hh : i < 2948) :
    checkRoot i = true :=
  checkBlock_sound (start := 2944) (count := 4) rfl i hl hh
private theorem checked2948_2952 (i : Nat) (hl : 2948 ≤ i) (hh : i < 2952) :
    checkRoot i = true :=
  checkBlock_sound (start := 2948) (count := 4) rfl i hl hh
private theorem checked2944_2952 (i : Nat) (hl : 2944 ≤ i) (hh : i < 2952) :
    checkRoot i = true :=
  replay_split checked2944_2948 checked2948_2952 i hl hh
private theorem checked2952_2956 (i : Nat) (hl : 2952 ≤ i) (hh : i < 2956) :
    checkRoot i = true :=
  checkBlock_sound (start := 2952) (count := 4) rfl i hl hh
private theorem checked2956_2960 (i : Nat) (hl : 2956 ≤ i) (hh : i < 2960) :
    checkRoot i = true :=
  checkBlock_sound (start := 2956) (count := 4) rfl i hl hh
private theorem checked2952_2960 (i : Nat) (hl : 2952 ≤ i) (hh : i < 2960) :
    checkRoot i = true :=
  replay_split checked2952_2956 checked2956_2960 i hl hh
private theorem checked2944_2960 (i : Nat) (hl : 2944 ≤ i) (hh : i < 2960) :
    checkRoot i = true :=
  replay_split checked2944_2952 checked2952_2960 i hl hh
private theorem checked2960_2964 (i : Nat) (hl : 2960 ≤ i) (hh : i < 2964) :
    checkRoot i = true :=
  checkBlock_sound (start := 2960) (count := 4) rfl i hl hh
private theorem checked2964_2968 (i : Nat) (hl : 2964 ≤ i) (hh : i < 2968) :
    checkRoot i = true :=
  checkBlock_sound (start := 2964) (count := 4) rfl i hl hh
private theorem checked2960_2968 (i : Nat) (hl : 2960 ≤ i) (hh : i < 2968) :
    checkRoot i = true :=
  replay_split checked2960_2964 checked2964_2968 i hl hh
private theorem checked2968_2972 (i : Nat) (hl : 2968 ≤ i) (hh : i < 2972) :
    checkRoot i = true :=
  checkBlock_sound (start := 2968) (count := 4) rfl i hl hh
private theorem checked2972_2976 (i : Nat) (hl : 2972 ≤ i) (hh : i < 2976) :
    checkRoot i = true :=
  checkBlock_sound (start := 2972) (count := 4) rfl i hl hh
private theorem checked2968_2976 (i : Nat) (hl : 2968 ≤ i) (hh : i < 2976) :
    checkRoot i = true :=
  replay_split checked2968_2972 checked2972_2976 i hl hh
private theorem checked2960_2976 (i : Nat) (hl : 2960 ≤ i) (hh : i < 2976) :
    checkRoot i = true :=
  replay_split checked2960_2968 checked2968_2976 i hl hh
private theorem checked2944_2976 (i : Nat) (hl : 2944 ≤ i) (hh : i < 2976) :
    checkRoot i = true :=
  replay_split checked2944_2960 checked2960_2976 i hl hh
private theorem checked2976_2980 (i : Nat) (hl : 2976 ≤ i) (hh : i < 2980) :
    checkRoot i = true :=
  checkBlock_sound (start := 2976) (count := 4) rfl i hl hh
private theorem checked2980_2984 (i : Nat) (hl : 2980 ≤ i) (hh : i < 2984) :
    checkRoot i = true :=
  checkBlock_sound (start := 2980) (count := 4) rfl i hl hh
private theorem checked2976_2984 (i : Nat) (hl : 2976 ≤ i) (hh : i < 2984) :
    checkRoot i = true :=
  replay_split checked2976_2980 checked2980_2984 i hl hh
private theorem checked2984_2988 (i : Nat) (hl : 2984 ≤ i) (hh : i < 2988) :
    checkRoot i = true :=
  checkBlock_sound (start := 2984) (count := 4) rfl i hl hh
private theorem checked2988_2992 (i : Nat) (hl : 2988 ≤ i) (hh : i < 2992) :
    checkRoot i = true :=
  checkBlock_sound (start := 2988) (count := 4) rfl i hl hh
private theorem checked2984_2992 (i : Nat) (hl : 2984 ≤ i) (hh : i < 2992) :
    checkRoot i = true :=
  replay_split checked2984_2988 checked2988_2992 i hl hh
private theorem checked2976_2992 (i : Nat) (hl : 2976 ≤ i) (hh : i < 2992) :
    checkRoot i = true :=
  replay_split checked2976_2984 checked2984_2992 i hl hh
private theorem checked2992_2996 (i : Nat) (hl : 2992 ≤ i) (hh : i < 2996) :
    checkRoot i = true :=
  checkBlock_sound (start := 2992) (count := 4) rfl i hl hh
private theorem checked2996_3000 (i : Nat) (hl : 2996 ≤ i) (hh : i < 3000) :
    checkRoot i = true :=
  checkBlock_sound (start := 2996) (count := 4) rfl i hl hh
private theorem checked2992_3000 (i : Nat) (hl : 2992 ≤ i) (hh : i < 3000) :
    checkRoot i = true :=
  replay_split checked2992_2996 checked2996_3000 i hl hh
private theorem checked3000_3004 (i : Nat) (hl : 3000 ≤ i) (hh : i < 3004) :
    checkRoot i = true :=
  checkBlock_sound (start := 3000) (count := 4) rfl i hl hh
private theorem checked3004_3008 (i : Nat) (hl : 3004 ≤ i) (hh : i < 3008) :
    checkRoot i = true :=
  checkBlock_sound (start := 3004) (count := 4) rfl i hl hh
private theorem checked3000_3008 (i : Nat) (hl : 3000 ≤ i) (hh : i < 3008) :
    checkRoot i = true :=
  replay_split checked3000_3004 checked3004_3008 i hl hh
private theorem checked2992_3008 (i : Nat) (hl : 2992 ≤ i) (hh : i < 3008) :
    checkRoot i = true :=
  replay_split checked2992_3000 checked3000_3008 i hl hh
private theorem checked2976_3008 (i : Nat) (hl : 2976 ≤ i) (hh : i < 3008) :
    checkRoot i = true :=
  replay_split checked2976_2992 checked2992_3008 i hl hh
private theorem checked2944_3008 (i : Nat) (hl : 2944 ≤ i) (hh : i < 3008) :
    checkRoot i = true :=
  replay_split checked2944_2976 checked2976_3008 i hl hh
private theorem checked3008_3012 (i : Nat) (hl : 3008 ≤ i) (hh : i < 3012) :
    checkRoot i = true :=
  checkBlock_sound (start := 3008) (count := 4) rfl i hl hh
private theorem checked3012_3016 (i : Nat) (hl : 3012 ≤ i) (hh : i < 3016) :
    checkRoot i = true :=
  checkBlock_sound (start := 3012) (count := 4) rfl i hl hh
private theorem checked3008_3016 (i : Nat) (hl : 3008 ≤ i) (hh : i < 3016) :
    checkRoot i = true :=
  replay_split checked3008_3012 checked3012_3016 i hl hh
private theorem checked3016_3020 (i : Nat) (hl : 3016 ≤ i) (hh : i < 3020) :
    checkRoot i = true :=
  checkBlock_sound (start := 3016) (count := 4) rfl i hl hh
private theorem checked3020_3024 (i : Nat) (hl : 3020 ≤ i) (hh : i < 3024) :
    checkRoot i = true :=
  checkBlock_sound (start := 3020) (count := 4) rfl i hl hh
private theorem checked3016_3024 (i : Nat) (hl : 3016 ≤ i) (hh : i < 3024) :
    checkRoot i = true :=
  replay_split checked3016_3020 checked3020_3024 i hl hh
private theorem checked3008_3024 (i : Nat) (hl : 3008 ≤ i) (hh : i < 3024) :
    checkRoot i = true :=
  replay_split checked3008_3016 checked3016_3024 i hl hh
private theorem checked3024_3028 (i : Nat) (hl : 3024 ≤ i) (hh : i < 3028) :
    checkRoot i = true :=
  checkBlock_sound (start := 3024) (count := 4) rfl i hl hh
private theorem checked3028_3032 (i : Nat) (hl : 3028 ≤ i) (hh : i < 3032) :
    checkRoot i = true :=
  checkBlock_sound (start := 3028) (count := 4) rfl i hl hh
private theorem checked3024_3032 (i : Nat) (hl : 3024 ≤ i) (hh : i < 3032) :
    checkRoot i = true :=
  replay_split checked3024_3028 checked3028_3032 i hl hh
private theorem checked3032_3036 (i : Nat) (hl : 3032 ≤ i) (hh : i < 3036) :
    checkRoot i = true :=
  checkBlock_sound (start := 3032) (count := 4) rfl i hl hh
private theorem checked3036_3040 (i : Nat) (hl : 3036 ≤ i) (hh : i < 3040) :
    checkRoot i = true :=
  checkBlock_sound (start := 3036) (count := 4) rfl i hl hh
private theorem checked3032_3040 (i : Nat) (hl : 3032 ≤ i) (hh : i < 3040) :
    checkRoot i = true :=
  replay_split checked3032_3036 checked3036_3040 i hl hh
private theorem checked3024_3040 (i : Nat) (hl : 3024 ≤ i) (hh : i < 3040) :
    checkRoot i = true :=
  replay_split checked3024_3032 checked3032_3040 i hl hh
private theorem checked3008_3040 (i : Nat) (hl : 3008 ≤ i) (hh : i < 3040) :
    checkRoot i = true :=
  replay_split checked3008_3024 checked3024_3040 i hl hh
private theorem checked3040_3044 (i : Nat) (hl : 3040 ≤ i) (hh : i < 3044) :
    checkRoot i = true :=
  checkBlock_sound (start := 3040) (count := 4) rfl i hl hh
private theorem checked3044_3048 (i : Nat) (hl : 3044 ≤ i) (hh : i < 3048) :
    checkRoot i = true :=
  checkBlock_sound (start := 3044) (count := 4) rfl i hl hh
private theorem checked3040_3048 (i : Nat) (hl : 3040 ≤ i) (hh : i < 3048) :
    checkRoot i = true :=
  replay_split checked3040_3044 checked3044_3048 i hl hh
private theorem checked3048_3052 (i : Nat) (hl : 3048 ≤ i) (hh : i < 3052) :
    checkRoot i = true :=
  checkBlock_sound (start := 3048) (count := 4) rfl i hl hh
private theorem checked3052_3056 (i : Nat) (hl : 3052 ≤ i) (hh : i < 3056) :
    checkRoot i = true :=
  checkBlock_sound (start := 3052) (count := 4) rfl i hl hh
private theorem checked3048_3056 (i : Nat) (hl : 3048 ≤ i) (hh : i < 3056) :
    checkRoot i = true :=
  replay_split checked3048_3052 checked3052_3056 i hl hh
private theorem checked3040_3056 (i : Nat) (hl : 3040 ≤ i) (hh : i < 3056) :
    checkRoot i = true :=
  replay_split checked3040_3048 checked3048_3056 i hl hh
private theorem checked3056_3060 (i : Nat) (hl : 3056 ≤ i) (hh : i < 3060) :
    checkRoot i = true :=
  checkBlock_sound (start := 3056) (count := 4) rfl i hl hh
private theorem checked3060_3064 (i : Nat) (hl : 3060 ≤ i) (hh : i < 3064) :
    checkRoot i = true :=
  checkBlock_sound (start := 3060) (count := 4) rfl i hl hh
private theorem checked3056_3064 (i : Nat) (hl : 3056 ≤ i) (hh : i < 3064) :
    checkRoot i = true :=
  replay_split checked3056_3060 checked3060_3064 i hl hh
private theorem checked3064_3068 (i : Nat) (hl : 3064 ≤ i) (hh : i < 3068) :
    checkRoot i = true :=
  checkBlock_sound (start := 3064) (count := 4) rfl i hl hh
private theorem checked3068_3072 (i : Nat) (hl : 3068 ≤ i) (hh : i < 3072) :
    checkRoot i = true :=
  checkBlock_sound (start := 3068) (count := 4) rfl i hl hh
private theorem checked3064_3072 (i : Nat) (hl : 3064 ≤ i) (hh : i < 3072) :
    checkRoot i = true :=
  replay_split checked3064_3068 checked3068_3072 i hl hh
private theorem checked3056_3072 (i : Nat) (hl : 3056 ≤ i) (hh : i < 3072) :
    checkRoot i = true :=
  replay_split checked3056_3064 checked3064_3072 i hl hh
private theorem checked3040_3072 (i : Nat) (hl : 3040 ≤ i) (hh : i < 3072) :
    checkRoot i = true :=
  replay_split checked3040_3056 checked3056_3072 i hl hh
private theorem checked3008_3072 (i : Nat) (hl : 3008 ≤ i) (hh : i < 3072) :
    checkRoot i = true :=
  replay_split checked3008_3040 checked3040_3072 i hl hh
private theorem checked2944_3072 (i : Nat) (hl : 2944 ≤ i) (hh : i < 3072) :
    checkRoot i = true :=
  replay_split checked2944_3008 checked3008_3072 i hl hh

theorem covered (i : Nat) (hl : 2944 ≤ i)
    (hh : i < 3072) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns_checked (YoshidaTen.catalog_bound i) (checked2944_3072 i hl hh)

set_option linter.style.longLine.maxLineLength 107

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots2944
