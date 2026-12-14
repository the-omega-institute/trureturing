/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block0/Roots1152
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block0/Roots1152.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots1152

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 3647), (1, leaf 4089), (3, leaf 3755), (7, leaf 4092), (15, leaf 4091)],
  branch [(0, leaf 4093), (1, leaf 4094), (3, leaf 4095), (7, leaf 4096), (15, leaf 4097)],
  branch [(0, leaf 4098), (1, leaf 4083)],
  branch [(0, leaf 3647), (1, leaf 4089), (3, leaf 3755), (7, leaf 4099), (15, leaf 4091)],
  branch [(0, leaf 4073), (1, leaf 4074), (3, leaf 3621), (7, leaf 4075), (15, leaf 3623)],
  branch [(0, leaf 4076), (1, leaf 4077)],
  branch [(0, leaf 3672), (1, leaf 4100)],
  branch [(0, leaf 3661), (1, leaf 4078)],
  branch [(0, leaf 3675), (1, leaf 4079), (3, leaf 3677), (7, leaf 4101), (15, leaf 4081)],
  branch [(0, leaf 3639), (1, leaf 4082)],
  branch [(0, leaf 3661), (1, leaf 4078)],
  branch [(0, leaf 4102), (1, leaf 4103), (2, leaf 4104), (3, leaf 4105), (6, leaf 4106), (7, leaf 4107),
    (15, leaf 4081)],
  branch [(0, leaf 3639), (1, leaf 4082)],
  branch [(0, leaf 3642), (1, leaf 4083)],
  branch [(0, leaf 4084), (1, leaf 4085), (3, leaf 4086), (7, leaf 4087), (15, leaf 4081)],
  branch [(0, leaf 3639), (1, leaf 4082)],
  branch [(0, leaf 4088), (1, leaf 4077)],
  branch [(0, leaf 3647), (1, leaf 4089), (3, leaf 3755), (7, leaf 4092), (15, leaf 4091)],
  branch [(0, leaf 3680), (1, leaf 4108)],
  branch [(0, leaf 3672), (1, leaf 4100)],
  branch [(0, leaf 3661), (1, leaf 4078)],
  branch [(0, leaf 4102), (1, leaf 4103), (2, leaf 3684), (3, leaf 4105), (7, leaf 4109), (23, leaf 4110),
    (55, leaf 3831), (119, leaf 4111), (247, branch [(0, leaf 2750), (1, leaf 2751)]), (255, leaf 4081)],
  branch [(0, leaf 3639), (1, leaf 4082)],
  branch [(0, leaf 3690), (128, branch [(0, leaf 2698), (1, leaf 2752)]), (129, leaf 4112), (130, leaf
    3692), (131, leaf 4113), (132, leaf 3694), (135, leaf 4114), (136, leaf 4115), (143, leaf 4116), (144,
    leaf 3698), (159, leaf 4117), (160, leaf 3700), (191, leaf 4118), (192, leaf 3702), (255, leaf 4119)],
  branch [(0, leaf 4120), (1, leaf 4121), (3, leaf 4122)],
  branch [(0, leaf 4123), (1, leaf 4124)],
  branch [(0, leaf 4125), (1, leaf 4126)],
  branch [(0, leaf 4127), (1, leaf 4128)],
  branch [(0, leaf 4129), (1, leaf 4130), (3, leaf 4131), (7, leaf 4132)],
  branch [(0, leaf 4125), (1, leaf 4126)],
  branch [(0, leaf 4133), (1, leaf 4128)],
  branch [(0, leaf 4134), (1, leaf 4135)],
  branch [(0, leaf 4123), (1, leaf 4124)],
  branch [(0, leaf 4125), (1, leaf 4126)],
  branch [(0, leaf 4120), (1, leaf 4121), (3, leaf 4122)],
  branch [(0, leaf 4123), (1, leaf 4124)],
  branch [(0, leaf 4125), (1, leaf 4126)],
  branch [(0, leaf 4127), (1, leaf 4128)],
  branch [(0, leaf 4129), (1, leaf 4130), (3, leaf 4131), (7, leaf 4132)],
  branch [(0, leaf 4125), (1, leaf 4126)],
  branch [(0, leaf 4133), (1, leaf 4128)],
  branch [(0, leaf 4136), (1, leaf 4137)],
  branch [(0, leaf 4134), (1, leaf 4135)],
  branch [(0, leaf 4123), (1, leaf 4124)],
  branch [(0, leaf 4125), (1, leaf 4126)],
  branch [(0, leaf 4138), (128, leaf 4139), (129, leaf 4140), (131, leaf 4141), (135, leaf 4142), (143,
    leaf 4143), (159, leaf 4144), (191, leaf 4145), (255, leaf 4146)],
  branch [(0, leaf 4147), (1, leaf 4148), (3, leaf 4149), (7, leaf 4150), (15, leaf 4151)],
  branch [(0, leaf 4152), (1, leaf 4153)],
  branch [(0, leaf 4154), (1, leaf 4155), (3, leaf 4156), (7, leaf 4157), (15, leaf 4151)],
  branch [(0, leaf 4152), (1, leaf 4153)],
  branch [(0, leaf 4158), (1, leaf 4159), (3, leaf 4149), (7, leaf 4160), (15, leaf 4161)],
  branch [(0, leaf 4162), (1, leaf 4148), (3, leaf 4163), (7, leaf 4164), (15, leaf 4165)],
  branch [(0, leaf 4166), (1, leaf 4167)],
  branch [(0, leaf 4168), (1, leaf 4169)],
  branch [(0, leaf 4170), (1, leaf 4171)],
  branch [(0, leaf 4172), (1, leaf 4148), (3, leaf 4149), (7, leaf 4101), (15, leaf 4151)],
  branch [(0, leaf 4152), (1, leaf 4153)],
  branch [(0, leaf 4173), (1, leaf 4167)],
  branch [(0, leaf 4147), (1, leaf 4174), (3, leaf 4175), (7, leaf 4176), (15, leaf 4151)],
  branch [(0, leaf 4152), (1, leaf 4153)],
  branch [(0, leaf 4154), (1, leaf 4155), (3, leaf 4156), (7, leaf 4177), (15, leaf 4151)],
  branch [(0, leaf 4152), (1, leaf 4153)],
  branch [(0, leaf 4158), (1, leaf 4178), (3, leaf 4179), (7, leaf 4180), (15, leaf 4161)],
  branch [(0, leaf 4181), (1, leaf 4174), (2, leaf 4182), (3, leaf 4183), (7, leaf 4184), (15, leaf
    4165)],
  branch [(0, leaf 4166), (1, leaf 4167)],
  branch [(0, leaf 3895), (1, leaf 4185)],
  branch [(0, leaf 4168), (1, leaf 4169)],
  branch [(0, leaf 4170), (1, leaf 4171)],
  branch [(0, leaf 4186), (1, leaf 4174), (2, leaf 4187), (3, leaf 4175), (7, leaf 4188), (23, leaf 4189),
    (55, leaf 4190), (119, leaf 4191), (247, branch [(0, leaf 2753), (1, leaf 2754)]), (255, leaf 4151)],
  branch [(0, leaf 4152), (1, leaf 4153)],
  branch [(0, leaf 4173), (1, leaf 4167)],
  branch [(0, leaf 4192), (128, branch [(0, leaf 2755), (1, leaf 2756)]), (129, leaf 4193), (130, leaf
    4194), (131, leaf 4195), (132, leaf 4196), (135, leaf 4197), (136, leaf 4198), (143, leaf 4199), (144,
    leaf 4200), (159, leaf 4201), (160, leaf 4202), (191, leaf 4203), (192, leaf 4204), (255, leaf 4205)],
  branch [(0, leaf 4206), (1, leaf 4207)],
  branch [(0, leaf 4208), (1, leaf 4209)],
  branch [(0, leaf 4206), (1, leaf 4207)],
  branch [(0, leaf 4210), (1, leaf 4211)],
  branch [(0, leaf 3940), (1, leaf 4212), (3, leaf 4213), (7, leaf 4214)],
  branch [(0, leaf 4215), (1, leaf 4216)],
  branch [(0, leaf 4217), (1, leaf 4218)],
  branch [(0, leaf 4206), (1, leaf 4207)],
  branch [(0, leaf 4206), (1, leaf 4207)],
  branch [(0, leaf 4208), (1, leaf 4209)],
  branch [(0, leaf 4206), (1, leaf 4207)],
  branch [(0, leaf 4210), (1, leaf 4211)],
  branch [(0, leaf 3940), (1, leaf 4212), (3, leaf 4213), (7, leaf 4214)],
  branch [(0, leaf 3951), (1, leaf 4219)],
  branch [(0, leaf 4215), (1, leaf 4216)],
  branch [(0, leaf 4217), (1, leaf 4218)],
  branch [(0, leaf 4206), (1, leaf 4207)],
  branch [(0, leaf 4220), (128, leaf 4221), (129, leaf 4222), (131, leaf 4223), (135, leaf 4224), (143,
    leaf 4225), (159, leaf 4226), (191, leaf 4227), (255, leaf 4228)],
  branch [(0, leaf 4229), (1, leaf 4230), (3, leaf 4231), (7, leaf 4232), (15, leaf 4233), (31, leaf
    3997), (63, leaf 3998), (127, leaf 4234), (255, branch [(0, leaf 2757), (1, leaf 2758)])],
  branch [(0, leaf 4017), (1, leaf 4018), (3, leaf 4019), (7, leaf 4020)],
  branch [(0, leaf 4023), (1, leaf 3980), (3, leaf 4235), (7, leaf 3810), (15, leaf 3966)],
  branch [(0, leaf 4236), (1, leaf 4237), (2, leaf 4238), (3, leaf 4239), (7, leaf 4240), (11, leaf 4241),
    (15, leaf 4242), (31, leaf 4007), (63, leaf 4033), (127, leaf 4243), (255, branch [(0, leaf 2759), (1,
    leaf 2758)])],
  branch [(0, leaf 4035), (1, leaf 4036), (2, leaf 4244), (3, leaf 4038), (7, leaf 4040)],
  branch [(0, leaf 4245), (1, leaf 4042), (2, leaf 4246), (3, leaf 4044), (7, leaf 4020)],
  branch [(0, leaf 4247), (1, leaf 4027), (2, leaf 4248), (3, leaf 4249), (7, leaf 4054), (23, leaf 4055),
    (55, leaf 4056), (119, leaf 4062), (247, branch [(0, leaf 2732), (1, leaf 2760)]), (255, leaf 3966)],
  branch [(0, leaf 4061), (1, leaf 4062), (128, branch [(0, leaf 2761), (1, leaf 2762), (3, leaf 2763),
    (7, leaf 2737)]), (129, branch [(0, leaf 2738), (1, leaf 2739)]), (130, branch [(0, leaf 2764), (1,
    leaf 2765)]), (131, branch [(0, leaf 2742), (1, leaf 2766)]), (132, leaf 4063), (133, leaf 4064),
    (135, leaf 4065), (136, leaf 4066), (137, leaf 4067), (139, leaf 4068), (143, leaf 4069), (144, branch
    [(0, leaf 2761), (1, leaf 2744)]), (145, branch [(0, leaf 2738), (1, leaf 2745)]), (146, branch [(0,
    leaf 2764), (1, leaf 2765)]), (147, branch [(0, leaf 2742), (1, leaf 2766)]), (159, leaf 4070), (160,
    branch [(0, leaf 2761), (1, leaf 2746)]), (161, branch [(0, leaf 2738), (1, leaf 2747)]), (162, branch
    [(0, leaf 2764), (1, leaf 2765)]), (163, branch [(0, leaf 2742), (1, leaf 2766)]), (176, branch [(0,
    leaf 2761), (1, leaf 2744)]), (177, branch [(0, leaf 2738), (1, leaf 2745)]), (178, branch [(0, leaf
    2764), (1, leaf 2765)]), (179, branch [(0, leaf 2742), (1, leaf 2766)]), (191, leaf 4071), (192,
    branch [(0, leaf 2761), (1, leaf 2748)]), (193, branch [(0, leaf 2738), (1, leaf 2749)]), (194, branch
    [(0, leaf 2764), (1, leaf 2765)]), (195, branch [(0, leaf 2742), (1, leaf 2766)]), (208, branch [(0,
    leaf 2761), (1, leaf 2744)]), (209, branch [(0, leaf 2738), (1, leaf 2745)]), (210, branch [(0, leaf
    2764), (1, leaf 2765)]), (211, branch [(0, leaf 2742), (1, leaf 2766)]), (224, branch [(0, leaf 2761),
    (1, leaf 2746)]), (225, branch [(0, leaf 2738), (1, leaf 2747)]), (226, branch [(0, leaf 2764), (1,
    leaf 2765)]), (227, branch [(0, leaf 2742), (1, leaf 2766)]), (240, branch [(0, leaf 2761), (1, leaf
    2744)]), (241, branch [(0, leaf 2738), (1, leaf 2745)]), (242, branch [(0, leaf 2764), (1, leaf
    2765)]), (243, branch [(0, leaf 2742), (1, leaf 2766)]), (255, leaf 4072)],
  branch [(0, leaf 4250), (1, leaf 4251)],
  branch [(0, leaf 4252), (1, leaf 4253)],
  branch [(0, leaf 4254), (1, leaf 4255)],
  branch [(0, leaf 4256), (1, leaf 4257)],
  branch [(0, leaf 4250), (1, leaf 4251)],
  branch [(0, leaf 4258), (64, leaf 4259), (65, leaf 4260), (67, leaf 4261), (71, leaf 4262), (79, leaf
    4263), (95, leaf 4264), (223, leaf 4265)],
  branch [(0, leaf 4266), (1, leaf 4267), (2, leaf 4268), (3, leaf 4269)],
  branch [(0, leaf 4270), (1, leaf 4271), (2, leaf 4272), (3, leaf 4273)],
  branch [(0, leaf 4274), (1, leaf 4275), (2, leaf 4276), (3, leaf 4277)],
  branch [(0, leaf 4278), (1, leaf 4279), (3, leaf 4280), (5, leaf 4281), (7, leaf 4282), (15, leaf 4283),
    (31, leaf 4284), (95, leaf 4264), (128, leaf 4285), (130, leaf 4286), (134, leaf 4287), (223, leaf
    4265)],
  branch [(0, leaf 4288), (1, leaf 4289), (2, leaf 4290), (3, leaf 4291), (7, leaf 4292), (15, leaf
    4293)],
  branch [(0, leaf 4294), (1, leaf 4295)],
  branch [(0, leaf 3895), (1, leaf 4185)],
  branch [(0, leaf 4296), (4, leaf 4297), (64, leaf 4298), (68, leaf 4299), (192, branch [(0, leaf 2767),
    (1, leaf 2768)]), (193, branch [(0, leaf 2769), (1, leaf 2770)]), (194, branch [(0, leaf 2771), (1,
    leaf 2772)]), (195, branch [(0, leaf 2773), (1, leaf 2774)]), (196, branch [(0, leaf 2767), (1, leaf
    2775)]), (197, branch [(0, leaf 2769), (1, leaf 2776)]), (198, branch [(0, leaf 2777), (1, leaf
    2772)]), (199, branch [(0, leaf 2778), (1, leaf 2774)]), (200, leaf 4300), (201, leaf 4301), (203,
    leaf 4302), (207, leaf 4303), (208, branch [(0, leaf 2767), (1, leaf 2779)]), (209, branch [(0, leaf
    2769), (1, leaf 2780)]), (210, branch [(0, leaf 2771), (1, leaf 2772)]), (211, branch [(0, leaf 2773),
    (1, leaf 2774)]), (212, branch [(0, leaf 2767), (1, leaf 2775)]), (213, branch [(0, leaf 2769), (1,
    leaf 2776)]), (214, branch [(0, leaf 2777), (1, leaf 2772)]), (215, branch [(0, leaf 2781), (1, leaf
    2774)]), (223, leaf 4304), (224, branch [(0, leaf 2767), (1, leaf 2782)]), (225, branch [(0, leaf
    2769), (1, leaf 2783)]), (226, branch [(0, leaf 2771), (1, leaf 2772)]), (227, branch [(0, leaf 2773),
    (1, leaf 2774)]), (228, branch [(0, leaf 2767), (1, leaf 2775)]), (229, branch [(0, leaf 2769), (1,
    leaf 2776)]), (230, branch [(0, leaf 2777), (1, leaf 2772)]), (231, branch [(0, leaf 2778), (1, leaf
    2774)]), (240, branch [(0, leaf 2767), (1, leaf 2779)]), (241, branch [(0, leaf 2769), (1, leaf
    2780)]), (242, branch [(0, leaf 2771), (1, leaf 2772)]), (243, branch [(0, leaf 2773), (1, leaf
    2774)]), (244, branch [(0, leaf 2767), (1, leaf 2775)]), (245, branch [(0, leaf 2769), (1, leaf
    2776)]), (246, branch [(0, leaf 2777), (1, leaf 2772)]), (247, branch [(0, leaf 2784), (64, leaf
    2785), (65, leaf 2774)]), (255, leaf 4305)],
  branch [(0, leaf 4306), (1, leaf 4307), (2, leaf 4308), (3, leaf 4309)],
  branch [(0, leaf 4310), (1, leaf 4311), (3, leaf 4312), (5, leaf 4313), (7, leaf 4314), (23, leaf 4315),
    (55, leaf 4203), (119, leaf 4316), (128, branch [(0, leaf 2786), (1, leaf 2787)]), (130, leaf 4317),
    (132, leaf 4318), (134, leaf 4319), (136, leaf 4320), (144, leaf 4321), (160, leaf 4322), (192, leaf
    4323), (247, leaf 4205)],
  branch [(0, leaf 4324), (1, leaf 4325), (2, leaf 4326), (3, leaf 4327)],
  branch [(0, branch [(0, leaf 2788), (1, leaf 2789)]), (1, leaf 4328), (2, leaf 4329), (3, leaf 4330),
    (4, leaf 4331), (8, leaf 4332), (16, leaf 4333), (32, leaf 4334), (64, leaf 4335), (65, leaf 4336),
    (67, leaf 4337), (128, leaf 4338), (192, leaf 4339), (193, leaf 4340), (195, leaf 4341)],
  branch [(0, leaf 4342), (1, leaf 4343), (3, leaf 4344), (7, leaf 4345), (15, leaf 4346)],
  branch [(0, leaf 4347), (1, leaf 4348), (3, leaf 4349), (7, leaf 4350), (15, leaf 4351)],
  branch [(0, leaf 4352), (1, leaf 4353), (3, leaf 4354)],
  branch [(0, leaf 4355), (1, leaf 4356), (3, leaf 4357)],
  branch [(0, leaf 4358), (1, leaf 4359), (3, leaf 4360), (7, leaf 4361), (15, leaf 4362)],
  branch [(0, leaf 4363), (1, leaf 4364), (3, leaf 4365), (7, leaf 4366), (15, leaf 4367)],
  branch [(0, leaf 4368), (1, leaf 4369), (3, leaf 4370), (7, leaf 4371), (15, leaf 4372)],
  branch [(0, leaf 4342), (1, leaf 4373)],
  branch [(0, leaf 4358), (1, leaf 4359), (3, leaf 4360), (7, leaf 4361), (15, leaf 4362)],
  branch [(0, leaf 4363), (1, leaf 4364), (3, leaf 4365), (7, leaf 4374), (15, leaf 4367)],
  branch [(0, leaf 4368), (1, leaf 4369), (3, leaf 4370), (7, leaf 4371), (15, leaf 4372)],
  branch [(0, leaf 4358), (1, leaf 4359), (3, leaf 4360), (7, leaf 4361), (15, leaf 4362)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 4 8 (catalog8 i) (roots.getD (i - 1152) (leaf 0))

private theorem checked1152_1156 (i : Nat) (hl : 1152 ≤ i) (hh : i < 1156) :
    checkRoot i = true :=
  checkBlock_sound (start := 1152) (count := 4) rfl i hl hh
private theorem checked1156_1160 (i : Nat) (hl : 1156 ≤ i) (hh : i < 1160) :
    checkRoot i = true :=
  checkBlock_sound (start := 1156) (count := 4) rfl i hl hh
private theorem checked1152_1160 (i : Nat) (hl : 1152 ≤ i) (hh : i < 1160) :
    checkRoot i = true :=
  replay_split checked1152_1156 checked1156_1160 i hl hh
private theorem checked1160_1164 (i : Nat) (hl : 1160 ≤ i) (hh : i < 1164) :
    checkRoot i = true :=
  checkBlock_sound (start := 1160) (count := 4) rfl i hl hh
private theorem checked1164_1168 (i : Nat) (hl : 1164 ≤ i) (hh : i < 1168) :
    checkRoot i = true :=
  checkBlock_sound (start := 1164) (count := 4) rfl i hl hh
private theorem checked1160_1168 (i : Nat) (hl : 1160 ≤ i) (hh : i < 1168) :
    checkRoot i = true :=
  replay_split checked1160_1164 checked1164_1168 i hl hh
private theorem checked1152_1168 (i : Nat) (hl : 1152 ≤ i) (hh : i < 1168) :
    checkRoot i = true :=
  replay_split checked1152_1160 checked1160_1168 i hl hh
private theorem checked1168_1172 (i : Nat) (hl : 1168 ≤ i) (hh : i < 1172) :
    checkRoot i = true :=
  checkBlock_sound (start := 1168) (count := 4) rfl i hl hh
private theorem checked1172_1176 (i : Nat) (hl : 1172 ≤ i) (hh : i < 1176) :
    checkRoot i = true :=
  checkBlock_sound (start := 1172) (count := 4) rfl i hl hh
private theorem checked1168_1176 (i : Nat) (hl : 1168 ≤ i) (hh : i < 1176) :
    checkRoot i = true :=
  replay_split checked1168_1172 checked1172_1176 i hl hh
private theorem checked1176_1180 (i : Nat) (hl : 1176 ≤ i) (hh : i < 1180) :
    checkRoot i = true :=
  checkBlock_sound (start := 1176) (count := 4) rfl i hl hh
private theorem checked1180_1184 (i : Nat) (hl : 1180 ≤ i) (hh : i < 1184) :
    checkRoot i = true :=
  checkBlock_sound (start := 1180) (count := 4) rfl i hl hh
private theorem checked1176_1184 (i : Nat) (hl : 1176 ≤ i) (hh : i < 1184) :
    checkRoot i = true :=
  replay_split checked1176_1180 checked1180_1184 i hl hh
private theorem checked1168_1184 (i : Nat) (hl : 1168 ≤ i) (hh : i < 1184) :
    checkRoot i = true :=
  replay_split checked1168_1176 checked1176_1184 i hl hh
private theorem checked1152_1184 (i : Nat) (hl : 1152 ≤ i) (hh : i < 1184) :
    checkRoot i = true :=
  replay_split checked1152_1168 checked1168_1184 i hl hh
private theorem checked1184_1188 (i : Nat) (hl : 1184 ≤ i) (hh : i < 1188) :
    checkRoot i = true :=
  checkBlock_sound (start := 1184) (count := 4) rfl i hl hh
private theorem checked1188_1192 (i : Nat) (hl : 1188 ≤ i) (hh : i < 1192) :
    checkRoot i = true :=
  checkBlock_sound (start := 1188) (count := 4) rfl i hl hh
private theorem checked1184_1192 (i : Nat) (hl : 1184 ≤ i) (hh : i < 1192) :
    checkRoot i = true :=
  replay_split checked1184_1188 checked1188_1192 i hl hh
private theorem checked1192_1196 (i : Nat) (hl : 1192 ≤ i) (hh : i < 1196) :
    checkRoot i = true :=
  checkBlock_sound (start := 1192) (count := 4) rfl i hl hh
private theorem checked1196_1200 (i : Nat) (hl : 1196 ≤ i) (hh : i < 1200) :
    checkRoot i = true :=
  checkBlock_sound (start := 1196) (count := 4) rfl i hl hh
private theorem checked1192_1200 (i : Nat) (hl : 1192 ≤ i) (hh : i < 1200) :
    checkRoot i = true :=
  replay_split checked1192_1196 checked1196_1200 i hl hh
private theorem checked1184_1200 (i : Nat) (hl : 1184 ≤ i) (hh : i < 1200) :
    checkRoot i = true :=
  replay_split checked1184_1192 checked1192_1200 i hl hh
private theorem checked1200_1204 (i : Nat) (hl : 1200 ≤ i) (hh : i < 1204) :
    checkRoot i = true :=
  checkBlock_sound (start := 1200) (count := 4) rfl i hl hh
private theorem checked1204_1208 (i : Nat) (hl : 1204 ≤ i) (hh : i < 1208) :
    checkRoot i = true :=
  checkBlock_sound (start := 1204) (count := 4) rfl i hl hh
private theorem checked1200_1208 (i : Nat) (hl : 1200 ≤ i) (hh : i < 1208) :
    checkRoot i = true :=
  replay_split checked1200_1204 checked1204_1208 i hl hh
private theorem checked1208_1212 (i : Nat) (hl : 1208 ≤ i) (hh : i < 1212) :
    checkRoot i = true :=
  checkBlock_sound (start := 1208) (count := 4) rfl i hl hh
private theorem checked1212_1216 (i : Nat) (hl : 1212 ≤ i) (hh : i < 1216) :
    checkRoot i = true :=
  checkBlock_sound (start := 1212) (count := 4) rfl i hl hh
private theorem checked1208_1216 (i : Nat) (hl : 1208 ≤ i) (hh : i < 1216) :
    checkRoot i = true :=
  replay_split checked1208_1212 checked1212_1216 i hl hh
private theorem checked1200_1216 (i : Nat) (hl : 1200 ≤ i) (hh : i < 1216) :
    checkRoot i = true :=
  replay_split checked1200_1208 checked1208_1216 i hl hh
private theorem checked1184_1216 (i : Nat) (hl : 1184 ≤ i) (hh : i < 1216) :
    checkRoot i = true :=
  replay_split checked1184_1200 checked1200_1216 i hl hh
private theorem checked1152_1216 (i : Nat) (hl : 1152 ≤ i) (hh : i < 1216) :
    checkRoot i = true :=
  replay_split checked1152_1184 checked1184_1216 i hl hh
private theorem checked1216_1220 (i : Nat) (hl : 1216 ≤ i) (hh : i < 1220) :
    checkRoot i = true :=
  checkBlock_sound (start := 1216) (count := 4) rfl i hl hh
private theorem checked1220_1224 (i : Nat) (hl : 1220 ≤ i) (hh : i < 1224) :
    checkRoot i = true :=
  checkBlock_sound (start := 1220) (count := 4) rfl i hl hh
private theorem checked1216_1224 (i : Nat) (hl : 1216 ≤ i) (hh : i < 1224) :
    checkRoot i = true :=
  replay_split checked1216_1220 checked1220_1224 i hl hh
private theorem checked1224_1228 (i : Nat) (hl : 1224 ≤ i) (hh : i < 1228) :
    checkRoot i = true :=
  checkBlock_sound (start := 1224) (count := 4) rfl i hl hh
private theorem checked1228_1232 (i : Nat) (hl : 1228 ≤ i) (hh : i < 1232) :
    checkRoot i = true :=
  checkBlock_sound (start := 1228) (count := 4) rfl i hl hh
private theorem checked1224_1232 (i : Nat) (hl : 1224 ≤ i) (hh : i < 1232) :
    checkRoot i = true :=
  replay_split checked1224_1228 checked1228_1232 i hl hh
private theorem checked1216_1232 (i : Nat) (hl : 1216 ≤ i) (hh : i < 1232) :
    checkRoot i = true :=
  replay_split checked1216_1224 checked1224_1232 i hl hh
private theorem checked1232_1236 (i : Nat) (hl : 1232 ≤ i) (hh : i < 1236) :
    checkRoot i = true :=
  checkBlock_sound (start := 1232) (count := 4) rfl i hl hh
private theorem checked1236_1240 (i : Nat) (hl : 1236 ≤ i) (hh : i < 1240) :
    checkRoot i = true :=
  checkBlock_sound (start := 1236) (count := 4) rfl i hl hh
private theorem checked1232_1240 (i : Nat) (hl : 1232 ≤ i) (hh : i < 1240) :
    checkRoot i = true :=
  replay_split checked1232_1236 checked1236_1240 i hl hh
private theorem checked1240_1244 (i : Nat) (hl : 1240 ≤ i) (hh : i < 1244) :
    checkRoot i = true :=
  checkBlock_sound (start := 1240) (count := 4) rfl i hl hh
private theorem checked1244_1248 (i : Nat) (hl : 1244 ≤ i) (hh : i < 1248) :
    checkRoot i = true :=
  checkBlock_sound (start := 1244) (count := 4) rfl i hl hh
private theorem checked1240_1248 (i : Nat) (hl : 1240 ≤ i) (hh : i < 1248) :
    checkRoot i = true :=
  replay_split checked1240_1244 checked1244_1248 i hl hh
private theorem checked1232_1248 (i : Nat) (hl : 1232 ≤ i) (hh : i < 1248) :
    checkRoot i = true :=
  replay_split checked1232_1240 checked1240_1248 i hl hh
private theorem checked1216_1248 (i : Nat) (hl : 1216 ≤ i) (hh : i < 1248) :
    checkRoot i = true :=
  replay_split checked1216_1232 checked1232_1248 i hl hh
private theorem checked1248_1252 (i : Nat) (hl : 1248 ≤ i) (hh : i < 1252) :
    checkRoot i = true :=
  checkBlock_sound (start := 1248) (count := 4) rfl i hl hh
private theorem checked1252_1256 (i : Nat) (hl : 1252 ≤ i) (hh : i < 1256) :
    checkRoot i = true :=
  checkBlock_sound (start := 1252) (count := 4) rfl i hl hh
private theorem checked1248_1256 (i : Nat) (hl : 1248 ≤ i) (hh : i < 1256) :
    checkRoot i = true :=
  replay_split checked1248_1252 checked1252_1256 i hl hh
private theorem checked1256_1260 (i : Nat) (hl : 1256 ≤ i) (hh : i < 1260) :
    checkRoot i = true :=
  checkBlock_sound (start := 1256) (count := 4) rfl i hl hh
private theorem checked1260_1264 (i : Nat) (hl : 1260 ≤ i) (hh : i < 1264) :
    checkRoot i = true :=
  checkBlock_sound (start := 1260) (count := 4) rfl i hl hh
private theorem checked1256_1264 (i : Nat) (hl : 1256 ≤ i) (hh : i < 1264) :
    checkRoot i = true :=
  replay_split checked1256_1260 checked1260_1264 i hl hh
private theorem checked1248_1264 (i : Nat) (hl : 1248 ≤ i) (hh : i < 1264) :
    checkRoot i = true :=
  replay_split checked1248_1256 checked1256_1264 i hl hh
private theorem checked1264_1268 (i : Nat) (hl : 1264 ≤ i) (hh : i < 1268) :
    checkRoot i = true :=
  checkBlock_sound (start := 1264) (count := 4) rfl i hl hh
private theorem checked1268_1272 (i : Nat) (hl : 1268 ≤ i) (hh : i < 1272) :
    checkRoot i = true :=
  checkBlock_sound (start := 1268) (count := 4) rfl i hl hh
private theorem checked1264_1272 (i : Nat) (hl : 1264 ≤ i) (hh : i < 1272) :
    checkRoot i = true :=
  replay_split checked1264_1268 checked1268_1272 i hl hh
private theorem checked1272_1276 (i : Nat) (hl : 1272 ≤ i) (hh : i < 1276) :
    checkRoot i = true :=
  checkBlock_sound (start := 1272) (count := 4) rfl i hl hh
private theorem checked1276_1280 (i : Nat) (hl : 1276 ≤ i) (hh : i < 1280) :
    checkRoot i = true :=
  checkBlock_sound (start := 1276) (count := 4) rfl i hl hh
private theorem checked1272_1280 (i : Nat) (hl : 1272 ≤ i) (hh : i < 1280) :
    checkRoot i = true :=
  replay_split checked1272_1276 checked1276_1280 i hl hh
private theorem checked1264_1280 (i : Nat) (hl : 1264 ≤ i) (hh : i < 1280) :
    checkRoot i = true :=
  replay_split checked1264_1272 checked1272_1280 i hl hh
private theorem checked1248_1280 (i : Nat) (hl : 1248 ≤ i) (hh : i < 1280) :
    checkRoot i = true :=
  replay_split checked1248_1264 checked1264_1280 i hl hh
private theorem checked1216_1280 (i : Nat) (hl : 1216 ≤ i) (hh : i < 1280) :
    checkRoot i = true :=
  replay_split checked1216_1248 checked1248_1280 i hl hh
private theorem checked1152_1280 (i : Nat) (hl : 1152 ≤ i) (hh : i < 1280) :
    checkRoot i = true :=
  replay_split checked1152_1216 checked1216_1280 i hl hh

theorem covered (i : Nat) (hl : 1152 ≤ i)
    (hh : i < 1280) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns_checked (YoshidaTen.catalog_bound i) (checked1152_1280 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots1152
