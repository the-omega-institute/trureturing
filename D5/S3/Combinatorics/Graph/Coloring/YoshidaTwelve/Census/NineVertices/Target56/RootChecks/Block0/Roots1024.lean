/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block0/Roots1024
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block0/Roots1024.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots1024

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 3753), (1, leaf 3754), (3, leaf 3755), (7, leaf 3756), (15, leaf 3811), (31, leaf
    3758), (63, leaf 3812), (127, leaf 3760), (255, branch [(0, leaf 2702), (1, leaf 2703)])],
  branch [(0, leaf 3813), (1, leaf 3814), (2, leaf 3815), (3, leaf 3816), (6, leaf 3817), (7, leaf 3818)],
  branch [(0, leaf 3819), (1, leaf 3820), (2, leaf 3821), (3, leaf 3822), (6, leaf 3823), (7, leaf 3803)],
  branch [(0, leaf 3824), (1, leaf 3825), (2, leaf 3826), (3, leaf 3827), (6, leaf 3828), (7, leaf 3829),
    (23, leaf 3830), (55, leaf 3831), (119, leaf 3832), (247, branch [(0, leaf 2706), (1, leaf 2707)]),
    (255, leaf 3784)],
  branch [(0, leaf 3833), (1, leaf 3834), (128, branch [(0, leaf 2708), (1, leaf 2709), (3, leaf 2710),
    (7, leaf 2711)]), (129, branch [(0, leaf 2712), (1, leaf 2713)]), (130, branch [(0, leaf 2714), (1,
    leaf 2715)]), (131, branch [(0, leaf 2716), (1, leaf 2717)]), (132, leaf 3835), (133, leaf 3836),
    (135, leaf 3837), (136, leaf 3838), (137, leaf 3839), (139, leaf 3840), (143, leaf 3841), (144, branch
    [(0, leaf 2708), (1, leaf 2718)]), (145, branch [(0, leaf 2712), (1, leaf 2719)]), (146, branch [(0,
    leaf 2714), (1, leaf 2715)]), (147, branch [(0, leaf 2716), (1, leaf 2717)]), (159, leaf 3842), (160,
    branch [(0, leaf 2708), (1, leaf 2720)]), (161, branch [(0, leaf 2712), (1, leaf 2721)]), (162, branch
    [(0, leaf 2714), (1, leaf 2715)]), (163, branch [(0, leaf 2716), (1, leaf 2717)]), (176, branch [(0,
    leaf 2708), (1, leaf 2718)]), (177, branch [(0, leaf 2712), (1, leaf 2719)]), (178, branch [(0, leaf
    2714), (1, leaf 2715)]), (179, branch [(0, leaf 2716), (1, leaf 2717)]), (191, leaf 3843), (192,
    branch [(0, leaf 2708), (1, leaf 2722)]), (193, branch [(0, leaf 2712), (1, leaf 2723)]), (194, branch
    [(0, leaf 2714), (1, leaf 2715)]), (195, branch [(0, leaf 2716), (1, leaf 2717)]), (208, branch [(0,
    leaf 2708), (1, leaf 2718)]), (209, branch [(0, leaf 2712), (1, leaf 2719)]), (210, branch [(0, leaf
    2714), (1, leaf 2715)]), (211, branch [(0, leaf 2716), (1, leaf 2717)]), (224, branch [(0, leaf 2708),
    (1, leaf 2720)]), (225, branch [(0, leaf 2712), (1, leaf 2721)]), (226, branch [(0, leaf 2714), (1,
    leaf 2715)]), (227, branch [(0, leaf 2716), (1, leaf 2717)]), (240, branch [(0, leaf 2708), (1, leaf
    2718)]), (241, branch [(0, leaf 2712), (1, leaf 2719)]), (242, branch [(0, leaf 2714), (1, leaf
    2715)]), (243, branch [(0, leaf 2716), (1, leaf 2717)]), (255, leaf 3844)],
  branch [(0, leaf 3845), (1, leaf 3846), (3, leaf 3847)],
  branch [(0, leaf 3848), (1, leaf 3849), (3, leaf 3850), (7, leaf 3851), (15, leaf 3852)],
  branch [(0, leaf 3848), (1, leaf 3853)],
  branch [(0, leaf 3854), (1, leaf 3855), (3, leaf 3856)],
  branch [(0, leaf 3857), (1, leaf 3858), (3, leaf 3859), (7, leaf 3860), (15, leaf 3861)],
  branch [(0, leaf 3845), (1, leaf 3862)],
  branch [(0, leaf 3863), (1, leaf 3864)],
  branch [(0, leaf 3865), (1, leaf 3853)],
  branch [(0, leaf 3866), (1, leaf 3867), (3, leaf 3868), (7, leaf 3869), (15, leaf 3870)],
  branch [(0, leaf 3871), (1, leaf 3872), (3, leaf 3873), (7, leaf 3874), (15, leaf 3875)],
  branch [(0, leaf 3876), (1, leaf 3864)],
  branch [(0, leaf 3848), (1, leaf 3853)],
  branch [(0, leaf 3877), (1, leaf 3878), (3, leaf 3879), (7, leaf 3880), (15, leaf 3861)],
  branch [(0, leaf 3845), (1, leaf 3846), (3, leaf 3847)],
  branch [(0, leaf 3866), (1, leaf 3867), (3, leaf 3868), (7, leaf 3869), (15, leaf 3870)],
  branch [(0, leaf 3871), (1, leaf 3872), (3, leaf 3873), (7, leaf 3874), (15, leaf 3875)],
  branch [(0, leaf 3881), (1, leaf 3882), (3, leaf 3883), (7, leaf 3884), (15, leaf 3852)],
  branch [(0, leaf 3876), (1, leaf 3864)],
  branch [(0, leaf 3885), (1, leaf 3853)],
  branch [(0, leaf 3876), (1, leaf 3886), (3, leaf 3887), (7, leaf 3888), (15, leaf 3889)],
  branch [(0, leaf 3848), (1, leaf 3849), (3, leaf 3850), (7, leaf 3851), (15, leaf 3852)],
  branch [(0, leaf 3848), (1, leaf 3853)],
  branch [(0, leaf 3890), (1, leaf 3891)],
  branch [(0, leaf 3892), (1, leaf 3893), (3, leaf 3894), (7, leaf 3678), (15, leaf 3861)],
  branch [(0, leaf 3845), (1, leaf 3862)],
  branch [(0, leaf 3863), (1, leaf 3864)],
  branch [(0, leaf 3854), (1, leaf 3855), (3, leaf 3856)],
  branch [(0, leaf 3857), (1, leaf 3858), (3, leaf 3859), (7, leaf 3860), (15, leaf 3861)],
  branch [(0, leaf 3845), (1, leaf 3862)],
  branch [(0, leaf 3863), (1, leaf 3864)],
  branch [(0, leaf 3865), (1, leaf 3853)],
  branch [(0, leaf 3866), (1, leaf 3867), (3, leaf 3868), (7, leaf 3869), (15, leaf 3870)],
  branch [(0, leaf 3871), (1, leaf 3872), (3, leaf 3873), (7, leaf 3874), (15, leaf 3875)],
  branch [(0, leaf 3876), (1, leaf 3864)],
  branch [(0, leaf 3848), (1, leaf 3853)],
  branch [(0, leaf 3895), (1, leaf 3896)],
  branch [(0, leaf 3890), (1, leaf 3891)],
  branch [(0, leaf 3897), (1, leaf 3898), (2, leaf 3899), (3, leaf 3900), (7, leaf 3901), (23, leaf 3902),
    (55, leaf 3903), (119, leaf 3904), (247, branch [(0, leaf 2724), (1, leaf 2725)]), (255, leaf 3861)],
  branch [(0, leaf 3845), (1, leaf 3862)],
  branch [(0, leaf 3863), (1, leaf 3864)],
  branch [(0, leaf 3905), (128, branch [(0, leaf 2726), (1, leaf 2727)]), (129, leaf 3906), (130, leaf
    3907), (131, leaf 3908), (132, leaf 3909), (135, leaf 3910), (136, leaf 3911), (143, leaf 3912), (144,
    leaf 3913), (159, leaf 3914), (160, leaf 3915), (191, leaf 3916), (192, leaf 3917), (255, leaf 3918)],
  branch [(0, leaf 3919), (1, leaf 3920), (3, leaf 3921)],
  branch [(0, leaf 3922), (1, leaf 3923)],
  branch [(0, leaf 3924), (1, leaf 3923)],
  branch [(0, leaf 3922), (1, leaf 3920), (3, leaf 3925)],
  branch [(0, leaf 3926), (1, leaf 3927), (3, leaf 3928), (7, leaf 3929)],
  branch [(0, leaf 3930), (1, leaf 3931), (3, leaf 3932)],
  branch [(0, leaf 3933), (1, leaf 3934)],
  branch [(0, leaf 3935), (1, leaf 3936)],
  branch [(0, leaf 3937), (1, leaf 3923)],
  branch [(0, leaf 3933), (1, leaf 3938), (3, leaf 3939)],
  branch [(0, leaf 3919), (1, leaf 3920), (3, leaf 3925)],
  branch [(0, leaf 3940), (1, leaf 3941), (3, leaf 3942), (7, leaf 3943)],
  branch [(0, leaf 3922), (1, leaf 3923)],
  branch [(0, leaf 3933), (1, leaf 3938), (3, leaf 3944)],
  branch [(0, leaf 3935), (1, leaf 3945), (3, leaf 3946)],
  branch [(0, leaf 3919), (1, leaf 3920), (3, leaf 3921)],
  branch [(0, leaf 3940), (1, leaf 3941), (3, leaf 3942), (7, leaf 3943)],
  branch [(0, leaf 3935), (1, leaf 3936)],
  branch [(0, leaf 3922), (1, leaf 3923)],
  branch [(0, leaf 3924), (1, leaf 3923)],
  branch [(0, leaf 3940), (1, leaf 3941), (3, leaf 3942), (7, leaf 3943)],
  branch [(0, leaf 3922), (1, leaf 3920), (3, leaf 3925)],
  branch [(0, leaf 3926), (1, leaf 3927), (3, leaf 3928), (7, leaf 3929)],
  branch [(0, leaf 3947), (1, leaf 3948)],
  branch [(0, leaf 3930), (1, leaf 3931), (3, leaf 3949)],
  branch [(0, leaf 3933), (1, leaf 3934)],
  branch [(0, leaf 3950), (1, leaf 3923)],
  branch [(0, leaf 3930), (1, leaf 3931), (3, leaf 3932)],
  branch [(0, leaf 3933), (1, leaf 3934)],
  branch [(0, leaf 3935), (1, leaf 3936)],
  branch [(0, leaf 3937), (1, leaf 3923)],
  branch [(0, leaf 3933), (1, leaf 3938), (3, leaf 3939)],
  branch [(0, leaf 3919), (1, leaf 3920), (3, leaf 3925)],
  branch [(0, leaf 3940), (1, leaf 3941), (3, leaf 3942), (7, leaf 3943)],
  branch [(0, leaf 3922), (1, leaf 3923)],
  branch [(0, leaf 3951), (1, leaf 3952)],
  branch [(0, leaf 3947), (1, leaf 3948)],
  branch [(0, leaf 3930), (1, leaf 3931), (3, leaf 3949)],
  branch [(0, leaf 3933), (1, leaf 3934)],
  branch [(0, leaf 3920), (2, leaf 3925)],
  branch [(0, leaf 3953), (128, leaf 3954), (129, leaf 3955), (131, leaf 3956), (135, leaf 3957), (143,
    leaf 3958), (159, leaf 3959), (191, leaf 3960), (255, leaf 3961)],
  branch [(0, leaf 3962), (1, leaf 3963), (3, leaf 3964), (7, leaf 3965), (15, leaf 3966)],
  branch [(0, leaf 3967), (1, leaf 3968), (3, leaf 3969), (7, leaf 3970), (15, leaf 3971), (31, leaf
    3972), (63, leaf 3973), (127, leaf 3974), (255, branch [(0, leaf 2728), (1, leaf 2729)])],
  branch [(0, leaf 3975), (1, leaf 3976), (3, leaf 3977), (7, leaf 3978)],
  branch [(0, leaf 3979), (1, leaf 3980), (3, leaf 3981), (7, leaf 3982), (15, leaf 3966)],
  branch [(0, leaf 3983), (1, leaf 3984), (3, leaf 3985), (7, leaf 3986)],
  branch [(0, leaf 3962), (1, leaf 3963), (3, leaf 3964), (7, leaf 3965), (15, leaf 3966)],
  branch [(0, leaf 3987), (1, leaf 3988), (3, leaf 3989), (7, leaf 3986)],
  branch [(0, leaf 3990), (1, leaf 3991), (3, leaf 3992), (7, leaf 3993)],
  branch [(0, leaf 3967), (1, leaf 3968), (3, leaf 3994), (7, leaf 3995), (15, leaf 3996), (31, leaf
    3997), (63, leaf 3998), (127, leaf 3974), (255, branch [(0, leaf 2728), (1, leaf 2729)])],
  branch [(0, leaf 3999), (1, leaf 4000), (3, leaf 4001), (7, leaf 4002), (15, leaf 4003)],
  branch [(0, leaf 3967), (1, leaf 3968), (3, leaf 4004), (7, leaf 4005), (15, leaf 4006), (31, leaf
    4007), (63, leaf 4008), (127, leaf 3974), (255, branch [(0, leaf 2728), (1, leaf 2729)])],
  branch [(0, leaf 3974), (128, leaf 3967), (129, leaf 3968), (131, leaf 3969), (135, leaf 3970), (143,
    leaf 3971), (159, leaf 3972), (191, leaf 3973), (255, branch [(0, leaf 2728), (1, leaf 2729)])],
  branch [(0, leaf 4009), (1, leaf 4010), (3, leaf 4011), (7, leaf 4012), (15, leaf 4013), (31, leaf
    4014), (63, leaf 4015), (127, leaf 4016), (255, branch [(0, leaf 2730), (1, leaf 2731)])],
  branch [(0, leaf 4017), (1, leaf 4018), (3, leaf 4019), (7, leaf 4020)],
  branch [(0, leaf 4021), (1, leaf 3805), (3, leaf 4022), (7, leaf 3978)],
  branch [(0, leaf 4023), (1, leaf 3980), (3, leaf 3981), (7, leaf 3810), (15, leaf 3966)],
  branch [(0, leaf 4024), (1, leaf 4025), (3, leaf 4026), (7, leaf 3986)],
  branch [(0, leaf 3975), (1, leaf 3976), (3, leaf 3977), (7, leaf 3978)],
  branch [(0, leaf 3979), (1, leaf 4027), (3, leaf 4028), (7, leaf 4029), (15, leaf 3966)],
  branch [(0, leaf 3983), (1, leaf 3984), (3, leaf 3985), (7, leaf 3986)],
  branch [(0, leaf 3962), (1, leaf 3963), (3, leaf 3964), (7, leaf 3965), (15, leaf 3966)],
  branch [(0, leaf 3987), (1, leaf 3988), (3, leaf 3989), (7, leaf 3986)],
  branch [(0, leaf 3990), (1, leaf 3991), (3, leaf 3992), (7, leaf 3993)],
  branch [(0, leaf 3967), (1, leaf 3968), (3, leaf 4030), (7, leaf 4031), (15, leaf 4032), (31, leaf
    4007), (63, leaf 4033), (127, leaf 3974), (255, branch [(0, leaf 2728), (1, leaf 2729)])],
  branch [(0, leaf 3999), (1, leaf 4000), (3, leaf 4001), (7, leaf 4034), (15, leaf 4003)],
  branch [(0, leaf 4035), (1, leaf 4036), (2, leaf 4037), (3, leaf 4038), (6, leaf 4039), (7, leaf 4040)],
  branch [(0, leaf 4041), (1, leaf 4042), (2, leaf 4043), (3, leaf 4044), (6, leaf 4045), (7, leaf 4020)],
  branch [(0, leaf 4046), (1, leaf 4047), (2, leaf 4048), (3, leaf 4049), (6, leaf 4050), (7, leaf 3978)],
  branch [(0, leaf 4051), (1, leaf 4027), (2, leaf 4052), (3, leaf 4028), (6, leaf 4053), (7, leaf 4054),
    (23, leaf 4055), (55, leaf 4056), (119, leaf 4057), (247, branch [(0, leaf 2732), (1, leaf 2733)]),
    (255, leaf 3966)],
  branch [(0, leaf 4058), (1, leaf 4059), (2, leaf 4060), (5, leaf 3986)],
  branch [(0, leaf 4061), (1, leaf 4062), (128, branch [(0, leaf 2734), (1, leaf 2735), (3, leaf 2736),
    (7, leaf 2737)]), (129, branch [(0, leaf 2738), (1, leaf 2739)]), (130, branch [(0, leaf 2740), (1,
    leaf 2741)]), (131, branch [(0, leaf 2742), (1, leaf 2743)]), (132, leaf 4063), (133, leaf 4064),
    (135, leaf 4065), (136, leaf 4066), (137, leaf 4067), (139, leaf 4068), (143, leaf 4069), (144, branch
    [(0, leaf 2734), (1, leaf 2744)]), (145, branch [(0, leaf 2738), (1, leaf 2745)]), (146, branch [(0,
    leaf 2740), (1, leaf 2741)]), (147, branch [(0, leaf 2742), (1, leaf 2743)]), (159, leaf 4070), (160,
    branch [(0, leaf 2734), (1, leaf 2746)]), (161, branch [(0, leaf 2738), (1, leaf 2747)]), (162, branch
    [(0, leaf 2740), (1, leaf 2741)]), (163, branch [(0, leaf 2742), (1, leaf 2743)]), (176, branch [(0,
    leaf 2734), (1, leaf 2744)]), (177, branch [(0, leaf 2738), (1, leaf 2745)]), (178, branch [(0, leaf
    2740), (1, leaf 2741)]), (179, branch [(0, leaf 2742), (1, leaf 2743)]), (191, leaf 4071), (192,
    branch [(0, leaf 2734), (1, leaf 2748)]), (193, branch [(0, leaf 2738), (1, leaf 2749)]), (194, branch
    [(0, leaf 2740), (1, leaf 2741)]), (195, branch [(0, leaf 2742), (1, leaf 2743)]), (208, branch [(0,
    leaf 2734), (1, leaf 2744)]), (209, branch [(0, leaf 2738), (1, leaf 2745)]), (210, branch [(0, leaf
    2740), (1, leaf 2741)]), (211, branch [(0, leaf 2742), (1, leaf 2743)]), (224, branch [(0, leaf 2734),
    (1, leaf 2746)]), (225, branch [(0, leaf 2738), (1, leaf 2747)]), (226, branch [(0, leaf 2740), (1,
    leaf 2741)]), (227, branch [(0, leaf 2742), (1, leaf 2743)]), (240, branch [(0, leaf 2734), (1, leaf
    2744)]), (241, branch [(0, leaf 2738), (1, leaf 2745)]), (242, branch [(0, leaf 2740), (1, leaf
    2741)]), (243, branch [(0, leaf 2742), (1, leaf 2743)]), (255, leaf 4072)],
  branch [(0, leaf 4073), (1, leaf 4074), (3, leaf 3621), (7, leaf 4075), (15, leaf 3623)],
  branch [(0, leaf 4076), (1, leaf 4077)],
  branch [(0, leaf 3661), (1, leaf 4078)],
  branch [(0, leaf 3675), (1, leaf 4079), (3, leaf 3677), (7, leaf 4080), (15, leaf 4081)],
  branch [(0, leaf 3639), (1, leaf 4082)],
  branch [(0, leaf 3642), (1, leaf 4083)],
  branch [(0, leaf 4084), (1, leaf 4085), (3, leaf 4086), (7, leaf 4087), (15, leaf 4081)],
  branch [(0, leaf 3639), (1, leaf 4082)],
  branch [(0, leaf 4088), (1, leaf 4077)],
  branch [(0, leaf 3647), (1, leaf 4089), (3, leaf 3755), (7, leaf 4090), (15, leaf 4091)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 4 8 (catalog8 i) (roots.getD (i - 1024) (leaf 0))

private theorem checked1024_1028 (i : Nat) (hl : 1024 ≤ i) (hh : i < 1028) :
    checkRoot i = true :=
  checkBlock_sound (start := 1024) (count := 4) rfl i hl hh
private theorem checked1028_1032 (i : Nat) (hl : 1028 ≤ i) (hh : i < 1032) :
    checkRoot i = true :=
  checkBlock_sound (start := 1028) (count := 4) rfl i hl hh
private theorem checked1024_1032 (i : Nat) (hl : 1024 ≤ i) (hh : i < 1032) :
    checkRoot i = true :=
  replay_split checked1024_1028 checked1028_1032 i hl hh
private theorem checked1032_1036 (i : Nat) (hl : 1032 ≤ i) (hh : i < 1036) :
    checkRoot i = true :=
  checkBlock_sound (start := 1032) (count := 4) rfl i hl hh
private theorem checked1036_1040 (i : Nat) (hl : 1036 ≤ i) (hh : i < 1040) :
    checkRoot i = true :=
  checkBlock_sound (start := 1036) (count := 4) rfl i hl hh
private theorem checked1032_1040 (i : Nat) (hl : 1032 ≤ i) (hh : i < 1040) :
    checkRoot i = true :=
  replay_split checked1032_1036 checked1036_1040 i hl hh
private theorem checked1024_1040 (i : Nat) (hl : 1024 ≤ i) (hh : i < 1040) :
    checkRoot i = true :=
  replay_split checked1024_1032 checked1032_1040 i hl hh
private theorem checked1040_1044 (i : Nat) (hl : 1040 ≤ i) (hh : i < 1044) :
    checkRoot i = true :=
  checkBlock_sound (start := 1040) (count := 4) rfl i hl hh
private theorem checked1044_1048 (i : Nat) (hl : 1044 ≤ i) (hh : i < 1048) :
    checkRoot i = true :=
  checkBlock_sound (start := 1044) (count := 4) rfl i hl hh
private theorem checked1040_1048 (i : Nat) (hl : 1040 ≤ i) (hh : i < 1048) :
    checkRoot i = true :=
  replay_split checked1040_1044 checked1044_1048 i hl hh
private theorem checked1048_1052 (i : Nat) (hl : 1048 ≤ i) (hh : i < 1052) :
    checkRoot i = true :=
  checkBlock_sound (start := 1048) (count := 4) rfl i hl hh
private theorem checked1052_1056 (i : Nat) (hl : 1052 ≤ i) (hh : i < 1056) :
    checkRoot i = true :=
  checkBlock_sound (start := 1052) (count := 4) rfl i hl hh
private theorem checked1048_1056 (i : Nat) (hl : 1048 ≤ i) (hh : i < 1056) :
    checkRoot i = true :=
  replay_split checked1048_1052 checked1052_1056 i hl hh
private theorem checked1040_1056 (i : Nat) (hl : 1040 ≤ i) (hh : i < 1056) :
    checkRoot i = true :=
  replay_split checked1040_1048 checked1048_1056 i hl hh
private theorem checked1024_1056 (i : Nat) (hl : 1024 ≤ i) (hh : i < 1056) :
    checkRoot i = true :=
  replay_split checked1024_1040 checked1040_1056 i hl hh
private theorem checked1056_1060 (i : Nat) (hl : 1056 ≤ i) (hh : i < 1060) :
    checkRoot i = true :=
  checkBlock_sound (start := 1056) (count := 4) rfl i hl hh
private theorem checked1060_1064 (i : Nat) (hl : 1060 ≤ i) (hh : i < 1064) :
    checkRoot i = true :=
  checkBlock_sound (start := 1060) (count := 4) rfl i hl hh
private theorem checked1056_1064 (i : Nat) (hl : 1056 ≤ i) (hh : i < 1064) :
    checkRoot i = true :=
  replay_split checked1056_1060 checked1060_1064 i hl hh
private theorem checked1064_1068 (i : Nat) (hl : 1064 ≤ i) (hh : i < 1068) :
    checkRoot i = true :=
  checkBlock_sound (start := 1064) (count := 4) rfl i hl hh
private theorem checked1068_1072 (i : Nat) (hl : 1068 ≤ i) (hh : i < 1072) :
    checkRoot i = true :=
  checkBlock_sound (start := 1068) (count := 4) rfl i hl hh
private theorem checked1064_1072 (i : Nat) (hl : 1064 ≤ i) (hh : i < 1072) :
    checkRoot i = true :=
  replay_split checked1064_1068 checked1068_1072 i hl hh
private theorem checked1056_1072 (i : Nat) (hl : 1056 ≤ i) (hh : i < 1072) :
    checkRoot i = true :=
  replay_split checked1056_1064 checked1064_1072 i hl hh
private theorem checked1072_1076 (i : Nat) (hl : 1072 ≤ i) (hh : i < 1076) :
    checkRoot i = true :=
  checkBlock_sound (start := 1072) (count := 4) rfl i hl hh
private theorem checked1076_1080 (i : Nat) (hl : 1076 ≤ i) (hh : i < 1080) :
    checkRoot i = true :=
  checkBlock_sound (start := 1076) (count := 4) rfl i hl hh
private theorem checked1072_1080 (i : Nat) (hl : 1072 ≤ i) (hh : i < 1080) :
    checkRoot i = true :=
  replay_split checked1072_1076 checked1076_1080 i hl hh
private theorem checked1080_1084 (i : Nat) (hl : 1080 ≤ i) (hh : i < 1084) :
    checkRoot i = true :=
  checkBlock_sound (start := 1080) (count := 4) rfl i hl hh
private theorem checked1084_1088 (i : Nat) (hl : 1084 ≤ i) (hh : i < 1088) :
    checkRoot i = true :=
  checkBlock_sound (start := 1084) (count := 4) rfl i hl hh
private theorem checked1080_1088 (i : Nat) (hl : 1080 ≤ i) (hh : i < 1088) :
    checkRoot i = true :=
  replay_split checked1080_1084 checked1084_1088 i hl hh
private theorem checked1072_1088 (i : Nat) (hl : 1072 ≤ i) (hh : i < 1088) :
    checkRoot i = true :=
  replay_split checked1072_1080 checked1080_1088 i hl hh
private theorem checked1056_1088 (i : Nat) (hl : 1056 ≤ i) (hh : i < 1088) :
    checkRoot i = true :=
  replay_split checked1056_1072 checked1072_1088 i hl hh
private theorem checked1024_1088 (i : Nat) (hl : 1024 ≤ i) (hh : i < 1088) :
    checkRoot i = true :=
  replay_split checked1024_1056 checked1056_1088 i hl hh
private theorem checked1088_1092 (i : Nat) (hl : 1088 ≤ i) (hh : i < 1092) :
    checkRoot i = true :=
  checkBlock_sound (start := 1088) (count := 4) rfl i hl hh
private theorem checked1092_1096 (i : Nat) (hl : 1092 ≤ i) (hh : i < 1096) :
    checkRoot i = true :=
  checkBlock_sound (start := 1092) (count := 4) rfl i hl hh
private theorem checked1088_1096 (i : Nat) (hl : 1088 ≤ i) (hh : i < 1096) :
    checkRoot i = true :=
  replay_split checked1088_1092 checked1092_1096 i hl hh
private theorem checked1096_1100 (i : Nat) (hl : 1096 ≤ i) (hh : i < 1100) :
    checkRoot i = true :=
  checkBlock_sound (start := 1096) (count := 4) rfl i hl hh
private theorem checked1100_1104 (i : Nat) (hl : 1100 ≤ i) (hh : i < 1104) :
    checkRoot i = true :=
  checkBlock_sound (start := 1100) (count := 4) rfl i hl hh
private theorem checked1096_1104 (i : Nat) (hl : 1096 ≤ i) (hh : i < 1104) :
    checkRoot i = true :=
  replay_split checked1096_1100 checked1100_1104 i hl hh
private theorem checked1088_1104 (i : Nat) (hl : 1088 ≤ i) (hh : i < 1104) :
    checkRoot i = true :=
  replay_split checked1088_1096 checked1096_1104 i hl hh
private theorem checked1104_1108 (i : Nat) (hl : 1104 ≤ i) (hh : i < 1108) :
    checkRoot i = true :=
  checkBlock_sound (start := 1104) (count := 4) rfl i hl hh
private theorem checked1108_1112 (i : Nat) (hl : 1108 ≤ i) (hh : i < 1112) :
    checkRoot i = true :=
  checkBlock_sound (start := 1108) (count := 4) rfl i hl hh
private theorem checked1104_1112 (i : Nat) (hl : 1104 ≤ i) (hh : i < 1112) :
    checkRoot i = true :=
  replay_split checked1104_1108 checked1108_1112 i hl hh
private theorem checked1112_1116 (i : Nat) (hl : 1112 ≤ i) (hh : i < 1116) :
    checkRoot i = true :=
  checkBlock_sound (start := 1112) (count := 4) rfl i hl hh
private theorem checked1116_1120 (i : Nat) (hl : 1116 ≤ i) (hh : i < 1120) :
    checkRoot i = true :=
  checkBlock_sound (start := 1116) (count := 4) rfl i hl hh
private theorem checked1112_1120 (i : Nat) (hl : 1112 ≤ i) (hh : i < 1120) :
    checkRoot i = true :=
  replay_split checked1112_1116 checked1116_1120 i hl hh
private theorem checked1104_1120 (i : Nat) (hl : 1104 ≤ i) (hh : i < 1120) :
    checkRoot i = true :=
  replay_split checked1104_1112 checked1112_1120 i hl hh
private theorem checked1088_1120 (i : Nat) (hl : 1088 ≤ i) (hh : i < 1120) :
    checkRoot i = true :=
  replay_split checked1088_1104 checked1104_1120 i hl hh
private theorem checked1120_1124 (i : Nat) (hl : 1120 ≤ i) (hh : i < 1124) :
    checkRoot i = true :=
  checkBlock_sound (start := 1120) (count := 4) rfl i hl hh
private theorem checked1124_1128 (i : Nat) (hl : 1124 ≤ i) (hh : i < 1128) :
    checkRoot i = true :=
  checkBlock_sound (start := 1124) (count := 4) rfl i hl hh
private theorem checked1120_1128 (i : Nat) (hl : 1120 ≤ i) (hh : i < 1128) :
    checkRoot i = true :=
  replay_split checked1120_1124 checked1124_1128 i hl hh
private theorem checked1128_1132 (i : Nat) (hl : 1128 ≤ i) (hh : i < 1132) :
    checkRoot i = true :=
  checkBlock_sound (start := 1128) (count := 4) rfl i hl hh
private theorem checked1132_1136 (i : Nat) (hl : 1132 ≤ i) (hh : i < 1136) :
    checkRoot i = true :=
  checkBlock_sound (start := 1132) (count := 4) rfl i hl hh
private theorem checked1128_1136 (i : Nat) (hl : 1128 ≤ i) (hh : i < 1136) :
    checkRoot i = true :=
  replay_split checked1128_1132 checked1132_1136 i hl hh
private theorem checked1120_1136 (i : Nat) (hl : 1120 ≤ i) (hh : i < 1136) :
    checkRoot i = true :=
  replay_split checked1120_1128 checked1128_1136 i hl hh
private theorem checked1136_1140 (i : Nat) (hl : 1136 ≤ i) (hh : i < 1140) :
    checkRoot i = true :=
  checkBlock_sound (start := 1136) (count := 4) rfl i hl hh
private theorem checked1140_1144 (i : Nat) (hl : 1140 ≤ i) (hh : i < 1144) :
    checkRoot i = true :=
  checkBlock_sound (start := 1140) (count := 4) rfl i hl hh
private theorem checked1136_1144 (i : Nat) (hl : 1136 ≤ i) (hh : i < 1144) :
    checkRoot i = true :=
  replay_split checked1136_1140 checked1140_1144 i hl hh
private theorem checked1144_1148 (i : Nat) (hl : 1144 ≤ i) (hh : i < 1148) :
    checkRoot i = true :=
  checkBlock_sound (start := 1144) (count := 4) rfl i hl hh
private theorem checked1148_1152 (i : Nat) (hl : 1148 ≤ i) (hh : i < 1152) :
    checkRoot i = true :=
  checkBlock_sound (start := 1148) (count := 4) rfl i hl hh
private theorem checked1144_1152 (i : Nat) (hl : 1144 ≤ i) (hh : i < 1152) :
    checkRoot i = true :=
  replay_split checked1144_1148 checked1148_1152 i hl hh
private theorem checked1136_1152 (i : Nat) (hl : 1136 ≤ i) (hh : i < 1152) :
    checkRoot i = true :=
  replay_split checked1136_1144 checked1144_1152 i hl hh
private theorem checked1120_1152 (i : Nat) (hl : 1120 ≤ i) (hh : i < 1152) :
    checkRoot i = true :=
  replay_split checked1120_1136 checked1136_1152 i hl hh
private theorem checked1088_1152 (i : Nat) (hl : 1088 ≤ i) (hh : i < 1152) :
    checkRoot i = true :=
  replay_split checked1088_1120 checked1120_1152 i hl hh
private theorem checked1024_1152 (i : Nat) (hl : 1024 ≤ i) (hh : i < 1152) :
    checkRoot i = true :=
  replay_split checked1024_1088 checked1088_1152 i hl hh

theorem covered (i : Nat) (hl : 1024 ≤ i)
    (hh : i < 1152) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns_checked (YoshidaTen.catalog_bound i) (checked1024_1152 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots1024
