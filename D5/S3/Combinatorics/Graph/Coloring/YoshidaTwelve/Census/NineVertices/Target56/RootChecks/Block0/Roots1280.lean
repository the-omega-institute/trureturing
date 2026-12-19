/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block0/Roots1280
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block0/Roots1280.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots1280

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 4363), (1, leaf 4364), (3, leaf 4365), (7, leaf 4374), (15, leaf 4367)],
  branch [(0, leaf 4375), (1, leaf 4376), (3, leaf 4357)],
  branch [(0, leaf 4377), (1, leaf 4378), (3, leaf 4379)],
  branch [(0, leaf 4380), (1, leaf 4381), (3, leaf 4382), (7, leaf 4383), (15, leaf 4351)],
  branch [(0, leaf 4352), (1, leaf 4384)],
  branch [(0, leaf 4355), (1, leaf 4385)],
  branch [(0, leaf 4386), (1, leaf 4373)],
  branch [(0, leaf 4347), (1, leaf 4348), (3, leaf 4349), (7, leaf 4350), (15, leaf 4351)],
  branch [(0, leaf 4352), (1, leaf 4353), (3, leaf 4354)],
  branch [(0, leaf 4355), (1, leaf 4356), (3, leaf 4357)],
  branch [(0, leaf 4387), (1, leaf 4388), (3, leaf 4389)],
  branch [(0, leaf 4358), (1, leaf 4359), (3, leaf 4360), (7, leaf 4361), (15, leaf 4362)],
  branch [(0, leaf 4363), (1, leaf 4364), (3, leaf 4365), (7, leaf 4390), (15, leaf 4367)],
  branch [(0, leaf 4368), (1, leaf 4369), (3, leaf 4370), (7, leaf 4371), (15, leaf 4372)],
  branch [(0, leaf 4375), (1, leaf 4385)],
  branch [(0, leaf 4347), (1, leaf 4348), (3, leaf 4349), (7, leaf 4350), (15, leaf 4351)],
  branch [(0, leaf 4352), (1, leaf 4353), (3, leaf 4354)],
  branch [(0, leaf 4355), (1, leaf 4356), (3, leaf 4357)],
  branch [(0, leaf 4358), (1, leaf 4359), (3, leaf 4360), (7, leaf 4361), (15, leaf 4362)],
  branch [(0, leaf 4363), (1, leaf 4364), (3, leaf 4365), (7, leaf 4366), (15, leaf 4367)],
  branch [(0, leaf 4358), (1, leaf 4359), (3, leaf 4360), (7, leaf 4361), (15, leaf 4362)],
  branch [(0, leaf 4391), (1, leaf 4392)],
  branch [(0, leaf 4377), (1, leaf 4378), (3, leaf 4379)],
  branch [(0, leaf 4393), (1, leaf 4394), (3, leaf 4395), (7, leaf 4396), (15, leaf 4351)],
  branch [(0, leaf 4352), (1, leaf 4384)],
  branch [(0, leaf 4355), (1, leaf 4385)],
  branch [(0, leaf 4397), (1, leaf 4373)],
  branch [(0, leaf 4377), (1, leaf 4378), (3, leaf 4379)],
  branch [(0, leaf 4380), (1, leaf 4381), (3, leaf 4382), (7, leaf 4383), (15, leaf 4351)],
  branch [(0, leaf 4352), (1, leaf 4384)],
  branch [(0, leaf 4355), (1, leaf 4385)],
  branch [(0, leaf 4347), (1, leaf 4348), (3, leaf 4349), (7, leaf 4350), (15, leaf 4351)],
  branch [(0, leaf 4352), (1, leaf 4353), (3, leaf 4354)],
  branch [(0, leaf 4398), (1, leaf 4399)],
  branch [(0, leaf 4391), (1, leaf 4392)],
  branch [(0, leaf 4377), (1, leaf 4378), (3, leaf 4379)],
  branch [(0, leaf 4400), (1, leaf 4401), (2, leaf 4402), (3, leaf 4403), (7, leaf 4404), (23, leaf 4405),
    (55, leaf 4406), (119, leaf 4407), (247, branch [(0, leaf 2790), (1, leaf 2791)]), (255, leaf 4351)],
  branch [(0, leaf 4408), (128, branch [(0, leaf 2792), (1, leaf 2793)]), (129, leaf 4409), (130, leaf
    4410), (131, leaf 4411), (132, leaf 4412), (135, leaf 4413), (136, leaf 4414), (143, leaf 4415), (144,
    leaf 4416), (160, leaf 4417), (192, leaf 4418)],
  branch [(0, leaf 3711), (1, leaf 4419), (3, leaf 4420)],
  branch [(0, leaf 4421), (1, leaf 4422), (3, leaf 4423), (7, leaf 4424)],
  branch [(0, leaf 4425), (1, leaf 4426), (3, leaf 4427)],
  branch [(0, leaf 4428), (1, leaf 4429), (3, leaf 4430)],
  branch [(0, leaf 4431), (1, leaf 4432), (3, leaf 4420)],
  branch [(0, leaf 4433), (1, leaf 4434), (3, leaf 4435), (7, leaf 4436)],
  branch [(0, leaf 4437), (1, leaf 4438)],
  branch [(0, leaf 4428), (1, leaf 4439), (3, leaf 4430)],
  branch [(0, leaf 4433), (1, leaf 4434), (3, leaf 4435), (7, leaf 4436)],
  branch [(0, leaf 4428), (1, leaf 4439), (3, leaf 4430)],
  branch [(0, leaf 4437), (1, leaf 4432), (3, leaf 4420)],
  branch [(0, leaf 3711), (1, leaf 4419), (3, leaf 4420)],
  branch [(0, leaf 4440), (1, leaf 4441), (3, leaf 4442), (7, leaf 4443)],
  branch [(0, leaf 4421), (1, leaf 4422), (3, leaf 4423), (7, leaf 4424)],
  branch [(0, leaf 4440), (1, leaf 4441), (3, leaf 4442), (7, leaf 4444)],
  branch [(0, leaf 4445), (1, leaf 4446), (3, leaf 4447)],
  branch [(0, leaf 4425), (1, leaf 4448)],
  branch [(0, leaf 4428), (1, leaf 4449)],
  branch [(0, leaf 4450), (1, leaf 4438)],
  branch [(0, leaf 4425), (1, leaf 4426), (3, leaf 4427)],
  branch [(0, leaf 4428), (1, leaf 4429), (3, leaf 4430)],
  branch [(0, leaf 4433), (1, leaf 4434), (3, leaf 4435), (7, leaf 4436)],
  branch [(0, leaf 4425), (1, leaf 4426), (3, leaf 4427)],
  branch [(0, leaf 4428), (1, leaf 4429), (3, leaf 4430)],
  branch [(0, leaf 4431), (1, leaf 4432), (3, leaf 4420)],
  branch [(0, leaf 4433), (1, leaf 4434), (3, leaf 4435), (7, leaf 4436)],
  branch [(0, leaf 4428), (1, leaf 4449)],
  branch [(0, leaf 4437), (1, leaf 4438)],
  branch [(0, leaf 4433), (1, leaf 4434), (3, leaf 4435), (7, leaf 4436)],
  branch [(0, leaf 4428), (1, leaf 4439), (3, leaf 4430)],
  branch [(0, leaf 4451), (1, leaf 4452)],
  branch [(0, leaf 4445), (1, leaf 4446), (3, leaf 4447)],
  branch [(0, leaf 4425), (1, leaf 4448)],
  branch [(0, leaf 4445), (1, leaf 4446), (3, leaf 4447)],
  branch [(0, leaf 4425), (1, leaf 4448)],
  branch [(0, leaf 4428), (1, leaf 4449)],
  branch [(0, leaf 4450), (1, leaf 4438)],
  branch [(0, leaf 4425), (1, leaf 4426), (3, leaf 4427)],
  branch [(0, leaf 4428), (1, leaf 4429), (3, leaf 4430)],
  branch [(0, leaf 4433), (1, leaf 4434), (3, leaf 4435), (7, leaf 4436)],
  branch [(0, leaf 4453), (1, leaf 4454)],
  branch [(0, leaf 4451), (1, leaf 4452)],
  branch [(0, leaf 4445), (1, leaf 4446), (3, leaf 4447)],
  branch [(0, leaf 4425), (1, leaf 4448)],
  branch [(0, leaf 4455), (128, leaf 4456), (129, leaf 4457), (131, leaf 4458)],
  branch [(0, leaf 4459), (1, leaf 4460), (3, leaf 4461), (7, leaf 4462), (15, leaf 4463)],
  branch [(0, leaf 4464), (1, leaf 4465), (3, leaf 4360), (7, leaf 4466), (15, leaf 4467), (31, leaf
    4468), (63, leaf 4469), (127, leaf 4470), (255, branch [(0, leaf 2794), (1, leaf 2795)])],
  branch [(0, leaf 4470), (128, leaf 4464), (129, leaf 4465), (131, leaf 4360), (135, leaf 4466), (143,
    leaf 4471), (159, leaf 4472), (191, leaf 4473), (255, branch [(0, leaf 2794), (1, leaf 2795)])],
  branch [(0, leaf 4474), (1, leaf 4475), (3, leaf 4476), (7, leaf 4477)],
  branch [(0, leaf 4478), (1, leaf 4479), (3, leaf 4480), (7, leaf 4481), (15, leaf 4463)],
  branch [(0, leaf 4482), (1, leaf 4483), (3, leaf 4484), (7, leaf 4485)],
  branch [(0, leaf 4459), (1, leaf 4460), (3, leaf 4461), (7, leaf 4462), (15, leaf 4463)],
  branch [(0, leaf 4464), (1, leaf 4465), (3, leaf 4360), (7, leaf 4466), (15, leaf 4486), (31, leaf
    4487), (63, leaf 4488), (127, leaf 4470), (255, branch [(0, leaf 2794), (1, leaf 2795)])],
  branch [(0, leaf 4489), (1, leaf 4490), (3, leaf 4491), (7, leaf 4492)],
  branch [(0, leaf 4493), (1, leaf 4494), (3, leaf 4495), (7, leaf 4477)],
  branch [(0, leaf 4496), (1, leaf 4497), (3, leaf 4395), (7, leaf 4498), (15, leaf 4463)],
  branch [(0, leaf 4464), (1, leaf 4465), (3, leaf 4360), (7, leaf 4466), (15, leaf 4499), (31, leaf
    4500), (63, leaf 4501), (127, leaf 4470), (255, branch [(0, leaf 2794), (1, leaf 2795)])],
  branch [(0, leaf 4502), (1, leaf 4503), (2, leaf 4504), (3, leaf 4505), (7, leaf 4506)],
  branch [(0, leaf 4507), (1, leaf 4508), (2, leaf 4509), (3, leaf 4510), (7, leaf 4511), (23, leaf 4512),
    (55, leaf 4513), (119, leaf 4514), (247, branch [(0, leaf 2796), (1, leaf 2797)]), (255, leaf 4463)],
  branch [(0, leaf 4515), (1, leaf 4516), (128, branch [(0, leaf 2798), (1, leaf 2799), (3, leaf 2800),
    (7, leaf 2801)]), (129, branch [(0, leaf 2802), (1, leaf 2803)]), (130, branch [(0, leaf 2804), (1,
    leaf 2805)]), (131, branch [(0, leaf 2806), (1, leaf 2807)]), (132, leaf 4517), (133, leaf 4518),
    (135, leaf 4519), (136, leaf 4520), (137, leaf 4521), (139, leaf 4522), (143, leaf 4523), (144, branch
    [(0, leaf 2798), (1, leaf 2808)]), (145, branch [(0, leaf 2802), (1, leaf 2809)]), (146, branch [(0,
    leaf 2804), (1, leaf 2805)]), (147, branch [(0, leaf 2806), (1, leaf 2807)]), (159, leaf 4524), (160,
    branch [(0, leaf 2798), (1, leaf 2810)]), (161, branch [(0, leaf 2802), (1, leaf 2811)]), (162, branch
    [(0, leaf 2804), (1, leaf 2805)]), (163, branch [(0, leaf 2806), (1, leaf 2807)]), (176, branch [(0,
    leaf 2798), (1, leaf 2808)]), (177, branch [(0, leaf 2802), (1, leaf 2809)]), (178, branch [(0, leaf
    2804), (1, leaf 2805)]), (179, branch [(0, leaf 2806), (1, leaf 2807)]), (191, leaf 4525), (192,
    branch [(0, leaf 2798), (1, leaf 2812)]), (193, branch [(0, leaf 2802), (1, leaf 2813)]), (194, branch
    [(0, leaf 2804), (1, leaf 2805)]), (195, branch [(0, leaf 2806), (1, leaf 2807)]), (208, branch [(0,
    leaf 2798), (1, leaf 2808)]), (209, branch [(0, leaf 2802), (1, leaf 2809)]), (210, branch [(0, leaf
    2804), (1, leaf 2805)]), (211, branch [(0, leaf 2806), (1, leaf 2807)]), (224, branch [(0, leaf 2798),
    (1, leaf 2810)]), (225, branch [(0, leaf 2802), (1, leaf 2811)]), (226, branch [(0, leaf 2804), (1,
    leaf 2805)]), (227, branch [(0, leaf 2806), (1, leaf 2807)]), (240, branch [(0, leaf 2798), (1, leaf
    2808)]), (241, branch [(0, leaf 2802), (1, leaf 2809)]), (242, branch [(0, leaf 2804), (1, leaf
    2805)]), (243, branch [(0, leaf 2806), (1, leaf 2807)]), (255, leaf 4526)],
  branch [(0, leaf 4527), (1, leaf 4528), (3, leaf 4529)],
  branch [(0, leaf 4530), (1, leaf 4531), (3, leaf 4532), (7, leaf 4533), (15, leaf 4534)],
  branch [(0, leaf 4386), (1, leaf 4535)],
  branch [(0, leaf 4536), (1, leaf 4537), (3, leaf 4538), (7, leaf 4539), (15, leaf 4534)],
  branch [(0, leaf 4540), (1, leaf 4541), (3, leaf 4542)],
  branch [(0, leaf 4543), (1, leaf 4544), (3, leaf 4545)],
  branch [(0, leaf 4546), (1, leaf 4547), (3, leaf 4548)],
  branch [(0, leaf 4549), (1, leaf 4550), (3, leaf 4551), (7, leaf 4552), (15, leaf 4553)],
  branch [(0, leaf 4554), (1, leaf 4555), (3, leaf 4556), (7, leaf 4557), (15, leaf 4558)],
  branch [(0, leaf 4559), (1, leaf 4560), (3, leaf 4561), (7, leaf 4562), (15, leaf 4563)],
  branch [(0, leaf 4536), (1, leaf 4537), (3, leaf 4538), (7, leaf 4539), (15, leaf 4534)],
  branch [(0, leaf 4549), (1, leaf 4564), (3, leaf 4551), (7, leaf 4552), (15, leaf 4553)],
  branch [(0, leaf 4565), (1, leaf 4566)],
  branch [(0, leaf 4527), (1, leaf 4528), (3, leaf 4529)],
  branch [(0, leaf 4567), (1, leaf 4531), (3, leaf 4568), (7, leaf 4569), (15, leaf 4534)],
  branch [(0, leaf 4540), (1, leaf 4570)],
  branch [(0, leaf 4543), (1, leaf 4571)],
  branch [(0, leaf 4397), (1, leaf 4535)],
  branch [(0, leaf 4527), (1, leaf 4528), (3, leaf 4529)],
  branch [(0, leaf 4530), (1, leaf 4572), (3, leaf 4532), (7, leaf 4533), (15, leaf 4534)],
  branch [(0, leaf 4540), (1, leaf 4570)],
  branch [(0, leaf 4543), (1, leaf 4571)],
  branch [(0, leaf 4536), (1, leaf 4537), (3, leaf 4538), (7, leaf 4539), (15, leaf 4534)],
  branch [(0, leaf 4540), (1, leaf 4541), (3, leaf 4542)],
  branch [(0, leaf 4573), (1, leaf 4574)],
  branch [(0, leaf 4565), (1, leaf 4566)],
  branch [(0, leaf 4527), (1, leaf 4528), (3, leaf 4529)],
  branch [(0, leaf 4575), (1, leaf 4572), (2, leaf 4576), (3, leaf 4577), (7, leaf 4578), (23, leaf 4579),
    (55, leaf 4580), (119, leaf 4581), (247, branch [(0, leaf 2814), (1, leaf 2815)]), (255, leaf 4534)],
  branch [(0, leaf 4582), (128, branch [(0, leaf 2816), (1, leaf 2817)]), (129, leaf 4583), (130, leaf
    4584), (131, leaf 4585), (132, leaf 4586), (135, leaf 4587), (136, leaf 4588), (143, leaf 4589), (144,
    leaf 4590), (160, leaf 4591), (192, leaf 4592)],
  branch [(0, leaf 4593), (1, leaf 4594), (3, leaf 4595)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 4 8 (catalog8 i) (roots.getD (i - 1280) (leaf 0))

private theorem checked1280_1284 (i : Nat) (hl : 1280 ≤ i) (hh : i < 1284) :
    checkRoot i = true :=
  checkBlock_sound (start := 1280) (count := 4) rfl i hl hh
private theorem checked1284_1288 (i : Nat) (hl : 1284 ≤ i) (hh : i < 1288) :
    checkRoot i = true :=
  checkBlock_sound (start := 1284) (count := 4) rfl i hl hh
private theorem checked1280_1288 (i : Nat) (hl : 1280 ≤ i) (hh : i < 1288) :
    checkRoot i = true :=
  replay_split checked1280_1284 checked1284_1288 i hl hh
private theorem checked1288_1292 (i : Nat) (hl : 1288 ≤ i) (hh : i < 1292) :
    checkRoot i = true :=
  checkBlock_sound (start := 1288) (count := 4) rfl i hl hh
private theorem checked1292_1296 (i : Nat) (hl : 1292 ≤ i) (hh : i < 1296) :
    checkRoot i = true :=
  checkBlock_sound (start := 1292) (count := 4) rfl i hl hh
private theorem checked1288_1296 (i : Nat) (hl : 1288 ≤ i) (hh : i < 1296) :
    checkRoot i = true :=
  replay_split checked1288_1292 checked1292_1296 i hl hh
private theorem checked1280_1296 (i : Nat) (hl : 1280 ≤ i) (hh : i < 1296) :
    checkRoot i = true :=
  replay_split checked1280_1288 checked1288_1296 i hl hh
private theorem checked1296_1300 (i : Nat) (hl : 1296 ≤ i) (hh : i < 1300) :
    checkRoot i = true :=
  checkBlock_sound (start := 1296) (count := 4) rfl i hl hh
private theorem checked1300_1304 (i : Nat) (hl : 1300 ≤ i) (hh : i < 1304) :
    checkRoot i = true :=
  checkBlock_sound (start := 1300) (count := 4) rfl i hl hh
private theorem checked1296_1304 (i : Nat) (hl : 1296 ≤ i) (hh : i < 1304) :
    checkRoot i = true :=
  replay_split checked1296_1300 checked1300_1304 i hl hh
private theorem checked1304_1308 (i : Nat) (hl : 1304 ≤ i) (hh : i < 1308) :
    checkRoot i = true :=
  checkBlock_sound (start := 1304) (count := 4) rfl i hl hh
private theorem checked1308_1312 (i : Nat) (hl : 1308 ≤ i) (hh : i < 1312) :
    checkRoot i = true :=
  checkBlock_sound (start := 1308) (count := 4) rfl i hl hh
private theorem checked1304_1312 (i : Nat) (hl : 1304 ≤ i) (hh : i < 1312) :
    checkRoot i = true :=
  replay_split checked1304_1308 checked1308_1312 i hl hh
private theorem checked1296_1312 (i : Nat) (hl : 1296 ≤ i) (hh : i < 1312) :
    checkRoot i = true :=
  replay_split checked1296_1304 checked1304_1312 i hl hh
private theorem checked1280_1312 (i : Nat) (hl : 1280 ≤ i) (hh : i < 1312) :
    checkRoot i = true :=
  replay_split checked1280_1296 checked1296_1312 i hl hh
private theorem checked1312_1316 (i : Nat) (hl : 1312 ≤ i) (hh : i < 1316) :
    checkRoot i = true :=
  checkBlock_sound (start := 1312) (count := 4) rfl i hl hh
private theorem checked1316_1320 (i : Nat) (hl : 1316 ≤ i) (hh : i < 1320) :
    checkRoot i = true :=
  checkBlock_sound (start := 1316) (count := 4) rfl i hl hh
private theorem checked1312_1320 (i : Nat) (hl : 1312 ≤ i) (hh : i < 1320) :
    checkRoot i = true :=
  replay_split checked1312_1316 checked1316_1320 i hl hh
private theorem checked1320_1324 (i : Nat) (hl : 1320 ≤ i) (hh : i < 1324) :
    checkRoot i = true :=
  checkBlock_sound (start := 1320) (count := 4) rfl i hl hh
private theorem checked1324_1328 (i : Nat) (hl : 1324 ≤ i) (hh : i < 1328) :
    checkRoot i = true :=
  checkBlock_sound (start := 1324) (count := 4) rfl i hl hh
private theorem checked1320_1328 (i : Nat) (hl : 1320 ≤ i) (hh : i < 1328) :
    checkRoot i = true :=
  replay_split checked1320_1324 checked1324_1328 i hl hh
private theorem checked1312_1328 (i : Nat) (hl : 1312 ≤ i) (hh : i < 1328) :
    checkRoot i = true :=
  replay_split checked1312_1320 checked1320_1328 i hl hh
private theorem checked1328_1332 (i : Nat) (hl : 1328 ≤ i) (hh : i < 1332) :
    checkRoot i = true :=
  checkBlock_sound (start := 1328) (count := 4) rfl i hl hh
private theorem checked1332_1336 (i : Nat) (hl : 1332 ≤ i) (hh : i < 1336) :
    checkRoot i = true :=
  checkBlock_sound (start := 1332) (count := 4) rfl i hl hh
private theorem checked1328_1336 (i : Nat) (hl : 1328 ≤ i) (hh : i < 1336) :
    checkRoot i = true :=
  replay_split checked1328_1332 checked1332_1336 i hl hh
private theorem checked1336_1340 (i : Nat) (hl : 1336 ≤ i) (hh : i < 1340) :
    checkRoot i = true :=
  checkBlock_sound (start := 1336) (count := 4) rfl i hl hh
private theorem checked1340_1344 (i : Nat) (hl : 1340 ≤ i) (hh : i < 1344) :
    checkRoot i = true :=
  checkBlock_sound (start := 1340) (count := 4) rfl i hl hh
private theorem checked1336_1344 (i : Nat) (hl : 1336 ≤ i) (hh : i < 1344) :
    checkRoot i = true :=
  replay_split checked1336_1340 checked1340_1344 i hl hh
private theorem checked1328_1344 (i : Nat) (hl : 1328 ≤ i) (hh : i < 1344) :
    checkRoot i = true :=
  replay_split checked1328_1336 checked1336_1344 i hl hh
private theorem checked1312_1344 (i : Nat) (hl : 1312 ≤ i) (hh : i < 1344) :
    checkRoot i = true :=
  replay_split checked1312_1328 checked1328_1344 i hl hh
private theorem checked1280_1344 (i : Nat) (hl : 1280 ≤ i) (hh : i < 1344) :
    checkRoot i = true :=
  replay_split checked1280_1312 checked1312_1344 i hl hh
private theorem checked1344_1348 (i : Nat) (hl : 1344 ≤ i) (hh : i < 1348) :
    checkRoot i = true :=
  checkBlock_sound (start := 1344) (count := 4) rfl i hl hh
private theorem checked1348_1352 (i : Nat) (hl : 1348 ≤ i) (hh : i < 1352) :
    checkRoot i = true :=
  checkBlock_sound (start := 1348) (count := 4) rfl i hl hh
private theorem checked1344_1352 (i : Nat) (hl : 1344 ≤ i) (hh : i < 1352) :
    checkRoot i = true :=
  replay_split checked1344_1348 checked1348_1352 i hl hh
private theorem checked1352_1356 (i : Nat) (hl : 1352 ≤ i) (hh : i < 1356) :
    checkRoot i = true :=
  checkBlock_sound (start := 1352) (count := 4) rfl i hl hh
private theorem checked1356_1360 (i : Nat) (hl : 1356 ≤ i) (hh : i < 1360) :
    checkRoot i = true :=
  checkBlock_sound (start := 1356) (count := 4) rfl i hl hh
private theorem checked1352_1360 (i : Nat) (hl : 1352 ≤ i) (hh : i < 1360) :
    checkRoot i = true :=
  replay_split checked1352_1356 checked1356_1360 i hl hh
private theorem checked1344_1360 (i : Nat) (hl : 1344 ≤ i) (hh : i < 1360) :
    checkRoot i = true :=
  replay_split checked1344_1352 checked1352_1360 i hl hh
private theorem checked1360_1364 (i : Nat) (hl : 1360 ≤ i) (hh : i < 1364) :
    checkRoot i = true :=
  checkBlock_sound (start := 1360) (count := 4) rfl i hl hh
private theorem checked1364_1368 (i : Nat) (hl : 1364 ≤ i) (hh : i < 1368) :
    checkRoot i = true :=
  checkBlock_sound (start := 1364) (count := 4) rfl i hl hh
private theorem checked1360_1368 (i : Nat) (hl : 1360 ≤ i) (hh : i < 1368) :
    checkRoot i = true :=
  replay_split checked1360_1364 checked1364_1368 i hl hh
private theorem checked1368_1372 (i : Nat) (hl : 1368 ≤ i) (hh : i < 1372) :
    checkRoot i = true :=
  checkBlock_sound (start := 1368) (count := 4) rfl i hl hh
private theorem checked1372_1376 (i : Nat) (hl : 1372 ≤ i) (hh : i < 1376) :
    checkRoot i = true :=
  checkBlock_sound (start := 1372) (count := 4) rfl i hl hh
private theorem checked1368_1376 (i : Nat) (hl : 1368 ≤ i) (hh : i < 1376) :
    checkRoot i = true :=
  replay_split checked1368_1372 checked1372_1376 i hl hh
private theorem checked1360_1376 (i : Nat) (hl : 1360 ≤ i) (hh : i < 1376) :
    checkRoot i = true :=
  replay_split checked1360_1368 checked1368_1376 i hl hh
private theorem checked1344_1376 (i : Nat) (hl : 1344 ≤ i) (hh : i < 1376) :
    checkRoot i = true :=
  replay_split checked1344_1360 checked1360_1376 i hl hh
private theorem checked1376_1380 (i : Nat) (hl : 1376 ≤ i) (hh : i < 1380) :
    checkRoot i = true :=
  checkBlock_sound (start := 1376) (count := 4) rfl i hl hh
private theorem checked1380_1384 (i : Nat) (hl : 1380 ≤ i) (hh : i < 1384) :
    checkRoot i = true :=
  checkBlock_sound (start := 1380) (count := 4) rfl i hl hh
private theorem checked1376_1384 (i : Nat) (hl : 1376 ≤ i) (hh : i < 1384) :
    checkRoot i = true :=
  replay_split checked1376_1380 checked1380_1384 i hl hh
private theorem checked1384_1388 (i : Nat) (hl : 1384 ≤ i) (hh : i < 1388) :
    checkRoot i = true :=
  checkBlock_sound (start := 1384) (count := 4) rfl i hl hh
private theorem checked1388_1392 (i : Nat) (hl : 1388 ≤ i) (hh : i < 1392) :
    checkRoot i = true :=
  checkBlock_sound (start := 1388) (count := 4) rfl i hl hh
private theorem checked1384_1392 (i : Nat) (hl : 1384 ≤ i) (hh : i < 1392) :
    checkRoot i = true :=
  replay_split checked1384_1388 checked1388_1392 i hl hh
private theorem checked1376_1392 (i : Nat) (hl : 1376 ≤ i) (hh : i < 1392) :
    checkRoot i = true :=
  replay_split checked1376_1384 checked1384_1392 i hl hh
private theorem checked1392_1396 (i : Nat) (hl : 1392 ≤ i) (hh : i < 1396) :
    checkRoot i = true :=
  checkBlock_sound (start := 1392) (count := 4) rfl i hl hh
private theorem checked1396_1400 (i : Nat) (hl : 1396 ≤ i) (hh : i < 1400) :
    checkRoot i = true :=
  checkBlock_sound (start := 1396) (count := 4) rfl i hl hh
private theorem checked1392_1400 (i : Nat) (hl : 1392 ≤ i) (hh : i < 1400) :
    checkRoot i = true :=
  replay_split checked1392_1396 checked1396_1400 i hl hh
private theorem checked1400_1404 (i : Nat) (hl : 1400 ≤ i) (hh : i < 1404) :
    checkRoot i = true :=
  checkBlock_sound (start := 1400) (count := 4) rfl i hl hh
private theorem checked1404_1408 (i : Nat) (hl : 1404 ≤ i) (hh : i < 1408) :
    checkRoot i = true :=
  checkBlock_sound (start := 1404) (count := 4) rfl i hl hh
private theorem checked1400_1408 (i : Nat) (hl : 1400 ≤ i) (hh : i < 1408) :
    checkRoot i = true :=
  replay_split checked1400_1404 checked1404_1408 i hl hh
private theorem checked1392_1408 (i : Nat) (hl : 1392 ≤ i) (hh : i < 1408) :
    checkRoot i = true :=
  replay_split checked1392_1400 checked1400_1408 i hl hh
private theorem checked1376_1408 (i : Nat) (hl : 1376 ≤ i) (hh : i < 1408) :
    checkRoot i = true :=
  replay_split checked1376_1392 checked1392_1408 i hl hh
private theorem checked1344_1408 (i : Nat) (hl : 1344 ≤ i) (hh : i < 1408) :
    checkRoot i = true :=
  replay_split checked1344_1376 checked1376_1408 i hl hh
private theorem checked1280_1408 (i : Nat) (hl : 1280 ≤ i) (hh : i < 1408) :
    checkRoot i = true :=
  replay_split checked1280_1344 checked1344_1408 i hl hh

theorem covered (i : Nat) (hl : 1280 ≤ i)
    (hh : i < 1408) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns_checked (YoshidaTen.catalog_bound i) (checked1280_1408 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots1280
