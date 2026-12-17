/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block0/Roots1408
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block0/Roots1408.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots1408

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 4596), (1, leaf 4597)],
  branch [(0, leaf 4598), (1, leaf 4599), (3, leaf 4600)],
  branch [(0, leaf 4596), (1, leaf 4597)],
  branch [(0, leaf 4601), (1, leaf 4602), (3, leaf 4603)],
  branch [(0, leaf 4593), (1, leaf 4604)],
  branch [(0, leaf 4598), (1, leaf 4605)],
  branch [(0, leaf 4606), (1, leaf 4597)],
  branch [(0, leaf 4593), (1, leaf 4594), (3, leaf 4595)],
  branch [(0, leaf 4598), (1, leaf 4429), (3, leaf 4600)],
  branch [(0, leaf 4607), (1, leaf 4608), (3, leaf 4609)],
  branch [(0, leaf 4610), (1, leaf 4611), (3, leaf 4612), (7, leaf 4613)],
  branch [(0, leaf 4598), (1, leaf 4605)],
  branch [(0, leaf 4614), (1, leaf 4597)],
  branch [(0, leaf 4596), (1, leaf 4597)],
  branch [(0, leaf 4593), (1, leaf 4594), (3, leaf 4595)],
  branch [(0, leaf 4607), (1, leaf 4608), (3, leaf 4609)],
  branch [(0, leaf 4610), (1, leaf 4611), (3, leaf 4612), (7, leaf 4613)],
  branch [(0, leaf 4598), (1, leaf 4605)],
  branch [(0, leaf 4614), (1, leaf 4597)],
  branch [(0, leaf 4596), (1, leaf 4597)],
  branch [(0, leaf 4610), (1, leaf 4611), (3, leaf 4612), (7, leaf 4613)],
  branch [(0, leaf 4614), (1, leaf 4608), (3, leaf 4609)],
  branch [(0, leaf 4615), (1, leaf 4616), (3, leaf 4617), (7, leaf 4618)],
  branch [(0, leaf 4619), (1, leaf 4620), (3, leaf 4621), (7, leaf 4622)],
  branch [(0, leaf 4596), (1, leaf 4597)],
  branch [(0, leaf 4623), (1, leaf 4624)],
  branch [(0, leaf 4601), (1, leaf 4602), (3, leaf 4603)],
  branch [(0, leaf 4593), (1, leaf 4604)],
  branch [(0, leaf 4598), (1, leaf 4605)],
  branch [(0, leaf 4625), (1, leaf 4597)],
  branch [(0, leaf 4601), (1, leaf 4602), (3, leaf 4603)],
  branch [(0, leaf 4593), (1, leaf 4604)],
  branch [(0, leaf 4598), (1, leaf 4605)],
  branch [(0, leaf 4606), (1, leaf 4597)],
  branch [(0, leaf 4593), (1, leaf 4594), (3, leaf 4595)],
  branch [(0, leaf 4598), (1, leaf 4429), (3, leaf 4600)],
  branch [(0, leaf 4607), (1, leaf 4608), (3, leaf 4609)],
  branch [(0, leaf 4610), (1, leaf 4611), (3, leaf 4612), (7, leaf 4613)],
  branch [(0, leaf 4598), (1, leaf 4605)],
  branch [(0, leaf 4614), (1, leaf 4597)],
  branch [(0, leaf 4596), (1, leaf 4597)],
  branch [(0, leaf 4626), (1, leaf 4627)],
  branch [(0, leaf 4623), (1, leaf 4624)],
  branch [(0, leaf 4601), (1, leaf 4602), (3, leaf 4603)],
  branch [(0, leaf 4593), (1, leaf 4604)],
  branch [(0, leaf 4598), (1, leaf 4605)],
  branch [(0, leaf 4608), (2, leaf 4609)],
  branch [(0, leaf 4628), (128, leaf 4629), (129, leaf 4630), (131, leaf 4631)],
  branch [(0, leaf 4632), (1, leaf 4633), (3, leaf 4634), (7, leaf 4635), (15, leaf 4636), (31, leaf
    4637), (63, leaf 4638), (127, leaf 4639), (255, branch [(0, leaf 2818), (1, leaf 2819)])],
  branch [(0, leaf 4640), (1, leaf 4641), (3, leaf 4642), (7, leaf 4643)],
  branch [(0, leaf 4644), (1, leaf 4645), (3, leaf 4646), (7, leaf 4643)],
  branch [(0, leaf 4647), (1, leaf 4648), (3, leaf 4649), (7, leaf 4650), (15, leaf 4651), (31, leaf
    4652), (63, leaf 4653), (127, leaf 4654), (255, branch [(0, leaf 2820), (1, leaf 2821)])],
  branch [(0, leaf 4655), (1, leaf 4641), (3, leaf 4656), (7, leaf 4657), (15, leaf 4658)],
  branch [(0, leaf 4647), (1, leaf 4659), (3, leaf 4660), (7, leaf 4661), (15, leaf 4651), (31, leaf
    4662), (63, leaf 4663), (127, leaf 4664), (255, branch [(0, leaf 2820), (1, leaf 2821)])],
  branch [(0, leaf 4665), (1, leaf 4666), (3, leaf 4667), (7, leaf 4668)],
  branch [(0, leaf 4669), (1, leaf 4670), (3, leaf 4671), (7, leaf 4672)],
  branch [(0, leaf 4673), (1, leaf 4674), (3, leaf 4675), (7, leaf 4676), (15, leaf 4677)],
  branch [(0, leaf 4678), (1, leaf 4679), (3, leaf 4680), (7, leaf 4681)],
  branch [(0, leaf 4682), (1, leaf 4641), (3, leaf 4683), (7, leaf 4643)],
  branch [(0, leaf 4684), (1, leaf 4685), (3, leaf 4686), (7, leaf 4672)],
  branch [(0, leaf 4687), (1, leaf 4688), (3, leaf 4689), (7, leaf 4690), (15, leaf 4677)],
  branch [(0, leaf 4691), (1, leaf 4692), (2, leaf 4693), (3, leaf 4694), (7, leaf 4681)],
  branch [(0, leaf 4695), (1, leaf 4696), (3, leaf 4697), (7, leaf 4698), (15, leaf 4677)],
  branch [(0, leaf 4647), (1, leaf 4699), (3, leaf 4660), (5, leaf 4700), (7, leaf 4701), (15, leaf 4651),
    (31, leaf 4702), (63, leaf 4703), (127, leaf 4704), (255, branch [(0, leaf 2820), (1, leaf 2821)])],
  branch [(0, leaf 4705), (1, leaf 4706), (2, leaf 4707), (3, leaf 4708), (7, leaf 4709)],
  branch [(0, leaf 4710), (1, leaf 4711), (2, leaf 4712), (3, leaf 4713), (7, leaf 4668)],
  branch [(0, leaf 4714), (1, leaf 4685), (2, leaf 4715), (3, leaf 4716), (7, leaf 4672)],
  branch [(0, leaf 4717), (1, leaf 4688), (2, leaf 4718), (3, leaf 4689), (7, leaf 4719), (23, leaf 4720),
    (55, leaf 4721), (119, leaf 4722), (247, branch [(0, leaf 2822), (1, leaf 2823)]), (255, leaf 4677)],
  branch [(0, leaf 4723), (1, leaf 4722), (128, branch [(0, leaf 2824), (1, leaf 2825), (3, leaf 2826),
    (7, leaf 2827)]), (129, branch [(0, leaf 2828), (1, leaf 2829)]), (130, branch [(0, leaf 2830), (1,
    leaf 2831)]), (131, branch [(0, leaf 2832), (1, leaf 2833)]), (132, leaf 4724), (133, leaf 4725),
    (135, leaf 4726), (136, leaf 4727), (137, leaf 4728), (139, leaf 4729), (143, leaf 4730), (144, branch
    [(0, leaf 2824), (1, leaf 2834)]), (145, branch [(0, leaf 2828), (1, leaf 2835)]), (146, branch [(0,
    leaf 2830), (1, leaf 2831)]), (147, branch [(0, leaf 2832), (1, leaf 2833)]), (159, leaf 4731), (160,
    branch [(0, leaf 2824), (1, leaf 2836)]), (161, branch [(0, leaf 2828), (1, leaf 2837)]), (162, branch
    [(0, leaf 2830), (1, leaf 2831)]), (163, branch [(0, leaf 2832), (1, leaf 2833)]), (176, branch [(0,
    leaf 2824), (1, leaf 2834)]), (177, branch [(0, leaf 2828), (1, leaf 2835)]), (178, branch [(0, leaf
    2830), (1, leaf 2831)]), (179, branch [(0, leaf 2832), (1, leaf 2833)]), (191, leaf 4732), (192,
    branch [(0, leaf 2824), (1, leaf 2838)]), (193, branch [(0, leaf 2828), (1, leaf 2839)]), (194, branch
    [(0, leaf 2830), (1, leaf 2831)]), (195, branch [(0, leaf 2832), (1, leaf 2833)]), (208, branch [(0,
    leaf 2824), (1, leaf 2834)]), (209, branch [(0, leaf 2828), (1, leaf 2835)]), (210, branch [(0, leaf
    2830), (1, leaf 2831)]), (211, branch [(0, leaf 2832), (1, leaf 2833)]), (224, branch [(0, leaf 2824),
    (1, leaf 2836)]), (225, branch [(0, leaf 2828), (1, leaf 2837)]), (226, branch [(0, leaf 2830), (1,
    leaf 2831)]), (227, branch [(0, leaf 2832), (1, leaf 2833)]), (240, branch [(0, leaf 2824), (1, leaf
    2834)]), (241, branch [(0, leaf 2828), (1, leaf 2835)]), (242, branch [(0, leaf 2830), (1, leaf
    2831)]), (243, branch [(0, leaf 2832), (1, leaf 2833)]), (255, leaf 4733)],
  branch [(0, leaf 4734), (1, leaf 4348), (3, leaf 4349), (7, leaf 4350), (15, leaf 4735)],
  branch [(0, leaf 4358), (1, leaf 4736), (3, leaf 4360), (7, leaf 4361), (15, leaf 4737)],
  branch [(0, leaf 4738), (1, leaf 4739), (3, leaf 4740), (7, leaf 4374), (15, leaf 4741)],
  branch [(0, leaf 4377), (1, leaf 4742)],
  branch [(0, leaf 4743), (1, leaf 4497), (3, leaf 4744), (7, leaf 4745), (15, leaf 4735)],
  branch [(0, leaf 4352), (1, leaf 4746)],
  branch [(0, leaf 4355), (1, leaf 4747)],
  branch [(0, leaf 4748), (1, leaf 4749)],
  branch [(0, leaf 4734), (1, leaf 4348), (3, leaf 4349), (7, leaf 4350), (15, leaf 4735)],
  branch [(0, leaf 4352), (1, leaf 4746)],
  branch [(0, leaf 4355), (1, leaf 4747)],
  branch [(0, leaf 4358), (1, leaf 4736), (3, leaf 4360), (7, leaf 4361), (15, leaf 4737)],
  branch [(0, leaf 4358), (1, leaf 4750), (3, leaf 4360), (7, leaf 4361), (15, leaf 4737)],
  branch [(0, leaf 4751), (1, leaf 4752), (3, leaf 4370), (7, leaf 4753), (15, leaf 4372)],
  branch [(0, leaf 4754), (1, leaf 4749)],
  branch [(0, leaf 4391), (1, leaf 4755)],
  branch [(0, leaf 4377), (1, leaf 4742)],
  branch [(0, leaf 4743), (1, leaf 4497), (3, leaf 4395), (7, leaf 4396), (15, leaf 4735)],
  branch [(0, leaf 4352), (1, leaf 4746)],
  branch [(0, leaf 4377), (1, leaf 4742)],
  branch [(0, leaf 4756), (1, leaf 4757), (2, leaf 4758), (3, leaf 4744), (7, leaf 4745), (15, leaf
    4735)],
  branch [(0, leaf 4352), (1, leaf 4746)],
  branch [(0, leaf 4355), (1, leaf 4747)],
  branch [(0, leaf 4748), (1, leaf 4749)],
  branch [(0, leaf 4734), (1, leaf 4348), (3, leaf 4349), (7, leaf 4350), (15, leaf 4735)],
  branch [(0, leaf 4352), (1, leaf 4746)],
  branch [(0, leaf 4355), (1, leaf 4747)],
  branch [(0, leaf 4358), (1, leaf 4750), (3, leaf 4360), (7, leaf 4361), (15, leaf 4737)],
  branch [(0, leaf 4398), (1, leaf 4759)],
  branch [(0, leaf 4391), (1, leaf 4755)],
  branch [(0, leaf 4377), (1, leaf 4742)],
  branch [(0, leaf 4756), (1, leaf 4757), (2, leaf 4758), (3, leaf 4760), (7, leaf 4761), (23, leaf 4762),
    (55, leaf 4513), (119, leaf 4407), (247, branch [(0, leaf 2840), (1, leaf 2841)]), (255, leaf 4735)],
  branch [(0, leaf 4352), (1, leaf 4746)],
  branch [(0, leaf 4763), (128, branch [(0, leaf 2792), (1, leaf 2842)]), (129, leaf 4764), (130, leaf
    4410), (131, leaf 4765), (132, leaf 4412), (135, leaf 4766), (136, leaf 4767), (144, leaf 4416), (160,
    leaf 4417), (192, leaf 4418)],
  branch [(0, leaf 4640), (1, leaf 4768), (3, leaf 4769), (7, leaf 4643)],
  branch [(0, leaf 4770), (1, leaf 4771), (3, leaf 4772), (7, leaf 4773), (15, leaf 4658)],
  branch [(0, leaf 4774), (1, leaf 4775), (3, leaf 4776), (7, leaf 4777), (15, leaf 4778), (31, leaf
    4779), (33, leaf 4780), (35, leaf 4781), (63, leaf 4782), (97, leaf 4783), (99, leaf 4784), (127, leaf
    4785), (225, leaf 4786), (227, leaf 4787), (255, branch [(0, leaf 2843), (1, leaf 2844)])],
  branch [(0, leaf 4788), (1, leaf 4789), (3, leaf 4790), (7, leaf 4791), (15, leaf 4792)],
  branch [(0, leaf 4793), (1, leaf 4794), (3, leaf 4795), (7, leaf 4796), (15, leaf 4797), (31, leaf
    4798), (35, leaf 4799), (63, leaf 4800), (99, leaf 4801), (127, leaf 4802), (227, leaf 4803), (255,
    branch [(0, leaf 2845), (1, leaf 2846)])],
  branch [(0, leaf 4804), (1, leaf 4805), (3, leaf 4806), (7, leaf 4807), (15, leaf 4808), (31, leaf
    4809), (63, leaf 4810), (127, leaf 4811), (255, branch [(0, leaf 2847), (1, leaf 2848)])],
  branch [(0, leaf 4665), (1, leaf 4666), (3, leaf 4667), (7, leaf 4668)],
  branch [(0, leaf 4669), (1, leaf 4670), (3, leaf 4671), (7, leaf 4672)],
  branch [(0, leaf 4812), (1, leaf 4674), (3, leaf 4675), (7, leaf 4813), (15, leaf 4677)],
  branch [(0, leaf 4678), (1, leaf 4679), (3, leaf 4680), (7, leaf 4681)],
  branch [(0, leaf 4682), (1, leaf 4641), (3, leaf 4814), (7, leaf 4643)],
  branch [(0, leaf 4815), (1, leaf 4816), (2, leaf 4817), (3, leaf 4818), (7, leaf 4819), (15, leaf 4677),
    (33, leaf 4820)],
  branch [(0, leaf 4821), (1, leaf 4822), (3, leaf 4790), (7, leaf 4681)],
  branch [(0, leaf 4823), (1, leaf 4824), (3, leaf 4825), (7, leaf 4643)],
  branch [(0, leaf 4826), (1, leaf 4775), (2, leaf 4827), (3, leaf 4776), (7, leaf 4777), (15, leaf 4778),
    (31, leaf 4779), (33, leaf 4828), (35, leaf 4781), (63, leaf 4782), (97, leaf 4829), (99, leaf 4784),
    (127, leaf 4785), (225, leaf 4786), (227, leaf 4787), (255, branch [(0, leaf 2849), (1, leaf 2850)])],
  branch [(0, leaf 4788), (1, leaf 4789), (3, leaf 4790), (7, leaf 4791), (15, leaf 4792)],
  branch [(0, leaf 4770), (1, leaf 4771), (3, leaf 4772), (7, leaf 4830), (15, leaf 4658)],
  branch [(0, leaf 4831), (1, leaf 4832), (3, leaf 4833), (7, leaf 4643)],
  branch [(0, leaf 4705), (1, leaf 4834), (2, leaf 4835), (3, leaf 4836), (5, leaf 4837), (7, leaf 4709)],
  branch [(0, leaf 4714), (1, leaf 4838), (2, leaf 4839), (3, leaf 4840), (7, leaf 4672), (33, leaf
    4841)],
  branch [(0, leaf 4815), (1, leaf 4816), (2, leaf 4817), (3, leaf 4818), (7, leaf 4842), (23, leaf 4843),
    (33, leaf 4820), (55, leaf 4844), (119, leaf 4845), (247, branch [(0, leaf 2851), (1, leaf 2852)]),
    (255, leaf 4677)],
  branch [(0, leaf 4846), (1, leaf 4847), (2, leaf 4848), (3, leaf 4790), (5, leaf 4681)],
  branch [(0, leaf 4849), (1, leaf 4850), (2, leaf 4851), (3, leaf 4825), (5, leaf 4852), (6, leaf 4643)],
  branch [(0, leaf 4723), (1, leaf 4853), (3, leaf 4845), (128, branch [(0, leaf 2853), (1, leaf 2854),
    (3, leaf 2855), (7, leaf 2827)]), (129, branch [(0, leaf 2856), (1, leaf 2857), (3, leaf 2858)]),
    (130, branch [(0, leaf 2859), (1, leaf 2860)]), (131, branch [(0, leaf 2861), (1, leaf 2862)]), (132,
    leaf 4724), (133, leaf 4725), (135, leaf 4726), (136, leaf 4727), (137, leaf 4728), (139, leaf 4729),
    (143, leaf 4730), (144, branch [(0, leaf 2853), (1, leaf 2834)]), (145, branch [(0, leaf 2856), (1,
    leaf 2835)]), (146, branch [(0, leaf 2859), (1, leaf 2860)]), (147, branch [(0, leaf 2861), (1, leaf
    2862)]), (159, leaf 4731), (160, branch [(0, leaf 2853), (1, leaf 2863)]), (161, branch [(0, leaf
    2856), (1, leaf 2864)]), (162, branch [(0, leaf 2859), (1, leaf 2860)]), (163, branch [(0, leaf 2861),
    (1, leaf 2862)]), (176, branch [(0, leaf 2853), (1, leaf 2834)]), (177, branch [(0, leaf 2856), (1,
    leaf 2835)]), (178, branch [(0, leaf 2859), (1, leaf 2860)]), (179, branch [(0, leaf 2861), (1, leaf
    2862)]), (191, leaf 4732), (192, branch [(0, leaf 2853), (1, leaf 2865)]), (193, branch [(0, leaf
    2856), (1, leaf 2866)]), (194, branch [(0, leaf 2859), (1, leaf 2860)]), (195, branch [(0, leaf 2861),
    (1, leaf 2862)]), (208, branch [(0, leaf 2853), (1, leaf 2834)]), (209, branch [(0, leaf 2856), (1,
    leaf 2835)]), (210, branch [(0, leaf 2859), (1, leaf 2860)]), (211, branch [(0, leaf 2861), (1, leaf
    2862)]), (224, branch [(0, leaf 2853), (1, leaf 2863)]), (225, branch [(0, leaf 2856), (1, leaf
    2864)]), (226, branch [(0, leaf 2859), (1, leaf 2860)]), (227, branch [(0, leaf 2861), (1, leaf
    2862)]), (240, branch [(0, leaf 2853), (1, leaf 2834)]), (241, branch [(0, leaf 2856), (1, leaf
    2835)]), (242, branch [(0, leaf 2859), (1, leaf 2860)]), (243, branch [(0, leaf 2861), (1, leaf
    2862)]), (255, leaf 4733)],
  branch [(0, leaf 4854), (1, leaf 4855), (3, leaf 4856)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 4 8 (catalog8 i) (roots.getD (i - 1408) (leaf 0))

private theorem checked1408_1412 (i : Nat) (hl : 1408 ≤ i) (hh : i < 1412) :
    checkRoot i = true :=
  checkBlock_sound (start := 1408) (count := 4) rfl i hl hh
private theorem checked1412_1416 (i : Nat) (hl : 1412 ≤ i) (hh : i < 1416) :
    checkRoot i = true :=
  checkBlock_sound (start := 1412) (count := 4) rfl i hl hh
private theorem checked1408_1416 (i : Nat) (hl : 1408 ≤ i) (hh : i < 1416) :
    checkRoot i = true :=
  replay_split checked1408_1412 checked1412_1416 i hl hh
private theorem checked1416_1420 (i : Nat) (hl : 1416 ≤ i) (hh : i < 1420) :
    checkRoot i = true :=
  checkBlock_sound (start := 1416) (count := 4) rfl i hl hh
private theorem checked1420_1424 (i : Nat) (hl : 1420 ≤ i) (hh : i < 1424) :
    checkRoot i = true :=
  checkBlock_sound (start := 1420) (count := 4) rfl i hl hh
private theorem checked1416_1424 (i : Nat) (hl : 1416 ≤ i) (hh : i < 1424) :
    checkRoot i = true :=
  replay_split checked1416_1420 checked1420_1424 i hl hh
private theorem checked1408_1424 (i : Nat) (hl : 1408 ≤ i) (hh : i < 1424) :
    checkRoot i = true :=
  replay_split checked1408_1416 checked1416_1424 i hl hh
private theorem checked1424_1428 (i : Nat) (hl : 1424 ≤ i) (hh : i < 1428) :
    checkRoot i = true :=
  checkBlock_sound (start := 1424) (count := 4) rfl i hl hh
private theorem checked1428_1432 (i : Nat) (hl : 1428 ≤ i) (hh : i < 1432) :
    checkRoot i = true :=
  checkBlock_sound (start := 1428) (count := 4) rfl i hl hh
private theorem checked1424_1432 (i : Nat) (hl : 1424 ≤ i) (hh : i < 1432) :
    checkRoot i = true :=
  replay_split checked1424_1428 checked1428_1432 i hl hh
private theorem checked1432_1436 (i : Nat) (hl : 1432 ≤ i) (hh : i < 1436) :
    checkRoot i = true :=
  checkBlock_sound (start := 1432) (count := 4) rfl i hl hh
private theorem checked1436_1440 (i : Nat) (hl : 1436 ≤ i) (hh : i < 1440) :
    checkRoot i = true :=
  checkBlock_sound (start := 1436) (count := 4) rfl i hl hh
private theorem checked1432_1440 (i : Nat) (hl : 1432 ≤ i) (hh : i < 1440) :
    checkRoot i = true :=
  replay_split checked1432_1436 checked1436_1440 i hl hh
private theorem checked1424_1440 (i : Nat) (hl : 1424 ≤ i) (hh : i < 1440) :
    checkRoot i = true :=
  replay_split checked1424_1432 checked1432_1440 i hl hh
private theorem checked1408_1440 (i : Nat) (hl : 1408 ≤ i) (hh : i < 1440) :
    checkRoot i = true :=
  replay_split checked1408_1424 checked1424_1440 i hl hh
private theorem checked1440_1444 (i : Nat) (hl : 1440 ≤ i) (hh : i < 1444) :
    checkRoot i = true :=
  checkBlock_sound (start := 1440) (count := 4) rfl i hl hh
private theorem checked1444_1448 (i : Nat) (hl : 1444 ≤ i) (hh : i < 1448) :
    checkRoot i = true :=
  checkBlock_sound (start := 1444) (count := 4) rfl i hl hh
private theorem checked1440_1448 (i : Nat) (hl : 1440 ≤ i) (hh : i < 1448) :
    checkRoot i = true :=
  replay_split checked1440_1444 checked1444_1448 i hl hh
private theorem checked1448_1452 (i : Nat) (hl : 1448 ≤ i) (hh : i < 1452) :
    checkRoot i = true :=
  checkBlock_sound (start := 1448) (count := 4) rfl i hl hh
private theorem checked1452_1456 (i : Nat) (hl : 1452 ≤ i) (hh : i < 1456) :
    checkRoot i = true :=
  checkBlock_sound (start := 1452) (count := 4) rfl i hl hh
private theorem checked1448_1456 (i : Nat) (hl : 1448 ≤ i) (hh : i < 1456) :
    checkRoot i = true :=
  replay_split checked1448_1452 checked1452_1456 i hl hh
private theorem checked1440_1456 (i : Nat) (hl : 1440 ≤ i) (hh : i < 1456) :
    checkRoot i = true :=
  replay_split checked1440_1448 checked1448_1456 i hl hh
private theorem checked1456_1460 (i : Nat) (hl : 1456 ≤ i) (hh : i < 1460) :
    checkRoot i = true :=
  checkBlock_sound (start := 1456) (count := 4) rfl i hl hh
private theorem checked1460_1464 (i : Nat) (hl : 1460 ≤ i) (hh : i < 1464) :
    checkRoot i = true :=
  checkBlock_sound (start := 1460) (count := 4) rfl i hl hh
private theorem checked1456_1464 (i : Nat) (hl : 1456 ≤ i) (hh : i < 1464) :
    checkRoot i = true :=
  replay_split checked1456_1460 checked1460_1464 i hl hh
private theorem checked1464_1468 (i : Nat) (hl : 1464 ≤ i) (hh : i < 1468) :
    checkRoot i = true :=
  checkBlock_sound (start := 1464) (count := 4) rfl i hl hh
private theorem checked1468_1472 (i : Nat) (hl : 1468 ≤ i) (hh : i < 1472) :
    checkRoot i = true :=
  checkBlock_sound (start := 1468) (count := 4) rfl i hl hh
private theorem checked1464_1472 (i : Nat) (hl : 1464 ≤ i) (hh : i < 1472) :
    checkRoot i = true :=
  replay_split checked1464_1468 checked1468_1472 i hl hh
private theorem checked1456_1472 (i : Nat) (hl : 1456 ≤ i) (hh : i < 1472) :
    checkRoot i = true :=
  replay_split checked1456_1464 checked1464_1472 i hl hh
private theorem checked1440_1472 (i : Nat) (hl : 1440 ≤ i) (hh : i < 1472) :
    checkRoot i = true :=
  replay_split checked1440_1456 checked1456_1472 i hl hh
private theorem checked1408_1472 (i : Nat) (hl : 1408 ≤ i) (hh : i < 1472) :
    checkRoot i = true :=
  replay_split checked1408_1440 checked1440_1472 i hl hh
private theorem checked1472_1476 (i : Nat) (hl : 1472 ≤ i) (hh : i < 1476) :
    checkRoot i = true :=
  checkBlock_sound (start := 1472) (count := 4) rfl i hl hh
private theorem checked1476_1480 (i : Nat) (hl : 1476 ≤ i) (hh : i < 1480) :
    checkRoot i = true :=
  checkBlock_sound (start := 1476) (count := 4) rfl i hl hh
private theorem checked1472_1480 (i : Nat) (hl : 1472 ≤ i) (hh : i < 1480) :
    checkRoot i = true :=
  replay_split checked1472_1476 checked1476_1480 i hl hh
private theorem checked1480_1484 (i : Nat) (hl : 1480 ≤ i) (hh : i < 1484) :
    checkRoot i = true :=
  checkBlock_sound (start := 1480) (count := 4) rfl i hl hh
private theorem checked1484_1488 (i : Nat) (hl : 1484 ≤ i) (hh : i < 1488) :
    checkRoot i = true :=
  checkBlock_sound (start := 1484) (count := 4) rfl i hl hh
private theorem checked1480_1488 (i : Nat) (hl : 1480 ≤ i) (hh : i < 1488) :
    checkRoot i = true :=
  replay_split checked1480_1484 checked1484_1488 i hl hh
private theorem checked1472_1488 (i : Nat) (hl : 1472 ≤ i) (hh : i < 1488) :
    checkRoot i = true :=
  replay_split checked1472_1480 checked1480_1488 i hl hh
private theorem checked1488_1492 (i : Nat) (hl : 1488 ≤ i) (hh : i < 1492) :
    checkRoot i = true :=
  checkBlock_sound (start := 1488) (count := 4) rfl i hl hh
private theorem checked1492_1496 (i : Nat) (hl : 1492 ≤ i) (hh : i < 1496) :
    checkRoot i = true :=
  checkBlock_sound (start := 1492) (count := 4) rfl i hl hh
private theorem checked1488_1496 (i : Nat) (hl : 1488 ≤ i) (hh : i < 1496) :
    checkRoot i = true :=
  replay_split checked1488_1492 checked1492_1496 i hl hh
private theorem checked1496_1500 (i : Nat) (hl : 1496 ≤ i) (hh : i < 1500) :
    checkRoot i = true :=
  checkBlock_sound (start := 1496) (count := 4) rfl i hl hh
private theorem checked1500_1504 (i : Nat) (hl : 1500 ≤ i) (hh : i < 1504) :
    checkRoot i = true :=
  checkBlock_sound (start := 1500) (count := 4) rfl i hl hh
private theorem checked1496_1504 (i : Nat) (hl : 1496 ≤ i) (hh : i < 1504) :
    checkRoot i = true :=
  replay_split checked1496_1500 checked1500_1504 i hl hh
private theorem checked1488_1504 (i : Nat) (hl : 1488 ≤ i) (hh : i < 1504) :
    checkRoot i = true :=
  replay_split checked1488_1496 checked1496_1504 i hl hh
private theorem checked1472_1504 (i : Nat) (hl : 1472 ≤ i) (hh : i < 1504) :
    checkRoot i = true :=
  replay_split checked1472_1488 checked1488_1504 i hl hh
private theorem checked1504_1508 (i : Nat) (hl : 1504 ≤ i) (hh : i < 1508) :
    checkRoot i = true :=
  checkBlock_sound (start := 1504) (count := 4) rfl i hl hh
private theorem checked1508_1512 (i : Nat) (hl : 1508 ≤ i) (hh : i < 1512) :
    checkRoot i = true :=
  checkBlock_sound (start := 1508) (count := 4) rfl i hl hh
private theorem checked1504_1512 (i : Nat) (hl : 1504 ≤ i) (hh : i < 1512) :
    checkRoot i = true :=
  replay_split checked1504_1508 checked1508_1512 i hl hh
private theorem checked1512_1516 (i : Nat) (hl : 1512 ≤ i) (hh : i < 1516) :
    checkRoot i = true :=
  checkBlock_sound (start := 1512) (count := 4) rfl i hl hh
private theorem checked1516_1520 (i : Nat) (hl : 1516 ≤ i) (hh : i < 1520) :
    checkRoot i = true :=
  checkBlock_sound (start := 1516) (count := 4) rfl i hl hh
private theorem checked1512_1520 (i : Nat) (hl : 1512 ≤ i) (hh : i < 1520) :
    checkRoot i = true :=
  replay_split checked1512_1516 checked1516_1520 i hl hh
private theorem checked1504_1520 (i : Nat) (hl : 1504 ≤ i) (hh : i < 1520) :
    checkRoot i = true :=
  replay_split checked1504_1512 checked1512_1520 i hl hh
private theorem checked1520_1524 (i : Nat) (hl : 1520 ≤ i) (hh : i < 1524) :
    checkRoot i = true :=
  checkBlock_sound (start := 1520) (count := 4) rfl i hl hh
private theorem checked1524_1528 (i : Nat) (hl : 1524 ≤ i) (hh : i < 1528) :
    checkRoot i = true :=
  checkBlock_sound (start := 1524) (count := 4) rfl i hl hh
private theorem checked1520_1528 (i : Nat) (hl : 1520 ≤ i) (hh : i < 1528) :
    checkRoot i = true :=
  replay_split checked1520_1524 checked1524_1528 i hl hh
private theorem checked1528_1532 (i : Nat) (hl : 1528 ≤ i) (hh : i < 1532) :
    checkRoot i = true :=
  checkBlock_sound (start := 1528) (count := 4) rfl i hl hh
private theorem checked1532_1536 (i : Nat) (hl : 1532 ≤ i) (hh : i < 1536) :
    checkRoot i = true :=
  checkBlock_sound (start := 1532) (count := 4) rfl i hl hh
private theorem checked1528_1536 (i : Nat) (hl : 1528 ≤ i) (hh : i < 1536) :
    checkRoot i = true :=
  replay_split checked1528_1532 checked1532_1536 i hl hh
private theorem checked1520_1536 (i : Nat) (hl : 1520 ≤ i) (hh : i < 1536) :
    checkRoot i = true :=
  replay_split checked1520_1528 checked1528_1536 i hl hh
private theorem checked1504_1536 (i : Nat) (hl : 1504 ≤ i) (hh : i < 1536) :
    checkRoot i = true :=
  replay_split checked1504_1520 checked1520_1536 i hl hh
private theorem checked1472_1536 (i : Nat) (hl : 1472 ≤ i) (hh : i < 1536) :
    checkRoot i = true :=
  replay_split checked1472_1504 checked1504_1536 i hl hh
private theorem checked1408_1536 (i : Nat) (hl : 1408 ≤ i) (hh : i < 1536) :
    checkRoot i = true :=
  replay_split checked1408_1472 checked1472_1536 i hl hh

theorem covered (i : Nat) (hl : 1408 ≤ i)
    (hh : i < 1536) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns_checked (YoshidaTen.catalog_bound i) (checked1408_1536 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots1408
