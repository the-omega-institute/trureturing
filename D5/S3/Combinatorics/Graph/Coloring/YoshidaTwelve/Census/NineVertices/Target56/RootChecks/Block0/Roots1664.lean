/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block0/Roots1664
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block0/Roots1664.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots1664

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 5058), (1, leaf 5059)],
  branch [(0, leaf 5055), (1, leaf 5060), (3, leaf 5057)],
  branch [(0, leaf 5058), (1, leaf 5059)],
  branch [(0, leaf 5061), (1, leaf 5062)],
  branch [(0, leaf 5051), (1, leaf 5052)],
  branch [(0, leaf 5058), (1, leaf 5063), (3, leaf 5064)],
  branch [(0, leaf 5061), (1, leaf 5065), (3, leaf 5066)],
  branch [(0, leaf 5067), (1, leaf 5068), (3, leaf 5069), (7, leaf 5070)],
  branch [(0, leaf 5003), (1, leaf 5071)],
  branch [(0, leaf 5053), (1, leaf 5054)],
  branch [(0, leaf 5055), (1, leaf 5072), (3, leaf 5057)],
  branch [(0, leaf 5058), (1, leaf 5059)],
  branch [(0, leaf 5073), (128, leaf 5074), (129, leaf 5075), (131, leaf 5076)],
  branch [(0, leaf 4665), (1, leaf 4666), (3, leaf 4667), (7, leaf 4668)],
  branch [(0, leaf 4669), (1, leaf 4670), (3, leaf 4671), (7, leaf 4672)],
  branch [(0, leaf 4812), (1, leaf 4674), (3, leaf 4675), (7, leaf 4676), (15, leaf 4677)],
  branch [(0, leaf 5077), (1, leaf 5078), (3, leaf 5079), (7, leaf 5080), (15, leaf 5081), (31, leaf
    4702), (32, leaf 5082), (33, leaf 5083), (35, leaf 5084), (63, leaf 4703), (97, leaf 5085), (99, leaf
    5086), (127, leaf 4704), (225, leaf 5087), (227, leaf 5088), (255, branch [(0, leaf 2875), (1, leaf
    2821)])],
  branch [(0, leaf 4705), (1, leaf 4706), (2, leaf 4707), (3, leaf 4708), (7, leaf 4709)],
  branch [(0, leaf 4710), (1, leaf 4711), (2, leaf 4712), (3, leaf 4713), (7, leaf 4668)],
  branch [(0, leaf 4714), (1, leaf 4685), (2, leaf 4715), (3, leaf 4716), (7, leaf 4672)],
  branch [(0, leaf 4815), (1, leaf 4688), (2, leaf 4718), (3, leaf 5089), (7, leaf 4719), (23, leaf 4720),
    (55, leaf 4721), (119, leaf 4722), (247, branch [(0, leaf 2822), (1, leaf 2823)]), (255, leaf 4677)],
  branch [(0, leaf 4723), (1, leaf 4722), (128, branch [(0, leaf 2876), (1, leaf 2877), (3, leaf 2855),
    (7, leaf 2827)]), (129, branch [(0, leaf 2828), (1, leaf 2829)]), (130, branch [(0, leaf 2859), (1,
    leaf 2831)]), (131, branch [(0, leaf 2832), (1, leaf 2833)]), (132, leaf 4724), (133, leaf 4725),
    (135, leaf 4726), (136, leaf 4727), (137, leaf 4728), (139, leaf 4729), (143, leaf 4730), (144, branch
    [(0, leaf 2876), (1, leaf 2834)]), (145, branch [(0, leaf 2828), (1, leaf 2835)]), (146, branch [(0,
    leaf 2859), (1, leaf 2831)]), (147, branch [(0, leaf 2832), (1, leaf 2833)]), (159, leaf 4731), (160,
    branch [(0, leaf 2876), (1, leaf 2836)]), (161, branch [(0, leaf 2828), (1, leaf 2837)]), (162, branch
    [(0, leaf 2859), (1, leaf 2831)]), (163, branch [(0, leaf 2832), (1, leaf 2833)]), (176, branch [(0,
    leaf 2876), (1, leaf 2834)]), (177, branch [(0, leaf 2828), (1, leaf 2835)]), (178, branch [(0, leaf
    2859), (1, leaf 2831)]), (179, branch [(0, leaf 2832), (1, leaf 2833)]), (191, leaf 4732), (192,
    branch [(0, leaf 2876), (1, leaf 2838)]), (193, branch [(0, leaf 2828), (1, leaf 2839)]), (194, branch
    [(0, leaf 2859), (1, leaf 2831)]), (195, branch [(0, leaf 2832), (1, leaf 2833)]), (208, branch [(0,
    leaf 2876), (1, leaf 2834)]), (209, branch [(0, leaf 2828), (1, leaf 2835)]), (210, branch [(0, leaf
    2859), (1, leaf 2831)]), (211, branch [(0, leaf 2832), (1, leaf 2833)]), (224, branch [(0, leaf 2876),
    (1, leaf 2836)]), (225, branch [(0, leaf 2828), (1, leaf 2837)]), (226, branch [(0, leaf 2859), (1,
    leaf 2831)]), (227, branch [(0, leaf 2832), (1, leaf 2833)]), (240, branch [(0, leaf 2876), (1, leaf
    2834)]), (241, branch [(0, leaf 2828), (1, leaf 2835)]), (242, branch [(0, leaf 2859), (1, leaf
    2831)]), (243, branch [(0, leaf 2832), (1, leaf 2833)]), (255, leaf 4733)],
  branch [(0, leaf 5090), (1, leaf 5091)],
  branch [(0, leaf 5092), (1, leaf 5093)],
  branch [(0, leaf 5094), (1, leaf 5095)],
  branch [(0, leaf 5090), (1, leaf 5091)],
  branch [(0, leaf 5096), (64, leaf 5097), (65, leaf 5098), (67, leaf 5099)],
  branch [(0, leaf 5100), (1, leaf 5093), (2, leaf 5101)],
  branch [(0, leaf 5102), (1, leaf 5095), (2, leaf 5103)],
  branch [(0, leaf 5104), (1, leaf 5098), (3, leaf 5099), (128, leaf 5105)],
  branch [(0, leaf 5106), (1, leaf 5107)],
  branch [(0, leaf 4927), (1, leaf 5108), (3, leaf 5109)],
  branch [(0, leaf 5110), (1, leaf 5111)],
  branch [(0, leaf 5112), (1, leaf 5113)],
  branch [(0, leaf 4625), (1, leaf 5114)],
  branch [(0, leaf 4927), (1, leaf 4928)],
  branch [(0, leaf 5115), (1, leaf 5107), (2, leaf 5116)],
  branch [(0, leaf 5117), (64, leaf 5118), (65, leaf 5119), (67, leaf 5120), (71, leaf 5121), (79, leaf
    5122), (111, leaf 5123), (239, leaf 5124)],
  branch [(0, leaf 5125), (1, leaf 5126), (2, leaf 5127), (3, leaf 5128)],
  branch [(0, leaf 5129), (1, leaf 5113), (2, leaf 5130)],
  branch [(0, leaf 5131), (1, leaf 5114), (2, leaf 5132)],
  branch [(0, leaf 5133), (1, leaf 5134), (3, leaf 4932), (128, leaf 5135)],
  branch [(0, leaf 5136), (1, leaf 5137), (2, leaf 5138), (3, leaf 5139), (7, leaf 4947), (15, leaf
    5140)],
  branch [(0, leaf 5141), (1, leaf 5142)],
  branch [(0, leaf 4573), (1, leaf 4966)],
  branch [(0, leaf 5143), (1, leaf 5144), (2, leaf 5145), (3, leaf 5146)],
  branch [(0, leaf 5147), (1, leaf 5148), (2, leaf 5149)],
  branch [(0, leaf 5150), (1, leaf 5151), (3, leaf 5152), (7, leaf 5153), (15, leaf 5154)],
  branch [(0, leaf 5155), (1, leaf 5156), (3, leaf 5157)],
  branch [(0, leaf 5158), (1, leaf 5159), (3, leaf 5160), (7, leaf 5161), (15, leaf 5162)],
  branch [(0, leaf 5163), (1, leaf 5164)],
  branch [(0, leaf 5165), (1, leaf 5166), (3, leaf 5167), (7, leaf 5168), (15, leaf 5169)],
  branch [(0, leaf 5170), (1, leaf 5171), (3, leaf 5172)],
  branch [(0, leaf 5173), (1, leaf 5174), (3, leaf 5175), (7, leaf 5176), (15, leaf 5154)],
  branch [(0, leaf 5177), (1, leaf 5178)],
  branch [(0, leaf 5150), (1, leaf 5151), (3, leaf 5152), (7, leaf 5153), (15, leaf 5154)],
  branch [(0, leaf 5177), (1, leaf 5179), (3, leaf 5180)],
  branch [(0, leaf 5155), (1, leaf 5156), (3, leaf 5157)],
  branch [(0, leaf 5158), (1, leaf 5159), (3, leaf 5160), (7, leaf 5161), (15, leaf 5162)],
  branch [(0, leaf 5165), (1, leaf 5166), (3, leaf 5167), (7, leaf 5168), (15, leaf 5169)],
  branch [(0, leaf 5181), (1, leaf 5182)],
  branch [(0, leaf 5170), (1, leaf 5171), (3, leaf 5172)],
  branch [(0, leaf 5183), (1, leaf 5184), (3, leaf 5185), (7, leaf 5186), (15, leaf 5154)],
  branch [(0, leaf 5177), (1, leaf 5178)],
  branch [(0, leaf 5150), (1, leaf 5151), (3, leaf 5152), (7, leaf 5153), (15, leaf 5154)],
  branch [(0, leaf 5155), (1, leaf 5156), (3, leaf 5157)],
  branch [(0, leaf 5187), (1, leaf 5188)],
  branch [(0, leaf 5170), (1, leaf 5171), (3, leaf 5172)],
  branch [(0, leaf 5189), (1, leaf 5190), (2, leaf 5191), (3, leaf 5192), (7, leaf 5193), (23, leaf 5194),
    (55, leaf 5195), (119, leaf 5196), (247, branch [(0, leaf 2878), (1, leaf 2879)]), (255, leaf 5154)],
  branch [(0, leaf 5197), (128, branch [(0, leaf 2880), (1, leaf 2881)]), (129, leaf 5198), (130, leaf
    5199), (131, leaf 5200), (132, leaf 5201), (135, leaf 5202), (136, leaf 5203), (143, leaf 5204), (144,
    leaf 5205), (160, leaf 5206), (192, leaf 5207)],
  branch [(0, leaf 5208), (1, leaf 5209), (3, leaf 5210)],
  branch [(0, leaf 5211), (1, leaf 5212), (3, leaf 5213)],
  branch [(0, leaf 5214), (1, leaf 5215), (3, leaf 5216)],
  branch [(0, leaf 5208), (1, leaf 5217), (3, leaf 5210)],
  branch [(0, leaf 5218), (1, leaf 5219), (3, leaf 5213)],
  branch [(0, leaf 5220), (1, leaf 5221)],
  branch [(0, leaf 5208), (1, leaf 5222)],
  branch [(0, leaf 5220), (1, leaf 5223), (3, leaf 5224)],
  branch [(0, leaf 5208), (1, leaf 5209), (3, leaf 5210)],
  branch [(0, leaf 5225), (1, leaf 5226), (3, leaf 5227)],
  branch [(0, leaf 5228), (1, leaf 5219), (3, leaf 5229)],
  branch [(0, leaf 5211), (1, leaf 5212), (3, leaf 5213)],
  branch [(0, leaf 5225), (1, leaf 5222)],
  branch [(0, leaf 5225), (1, leaf 5226), (3, leaf 5230)],
  branch [(0, leaf 5228), (1, leaf 5219), (3, leaf 5231)],
  branch [(0, leaf 5211), (1, leaf 5212), (3, leaf 5213)],
  branch [(0, leaf 5232), (1, leaf 5233), (3, leaf 5234)],
  branch [(0, leaf 5214), (1, leaf 5235)],
  branch [(0, leaf 5208), (1, leaf 5222)],
  branch [(0, leaf 5214), (1, leaf 5215), (3, leaf 5216)],
  branch [(0, leaf 5220), (1, leaf 5223), (3, leaf 5224)],
  branch [(0, leaf 5208), (1, leaf 5217), (3, leaf 5210)],
  branch [(0, leaf 5218), (1, leaf 5219), (3, leaf 5213)],
  branch [(0, leaf 5220), (1, leaf 5221)],
  branch [(0, leaf 5208), (1, leaf 5222)],
  branch [(0, leaf 5225), (1, leaf 5222)],
  branch [(0, leaf 5220), (1, leaf 5223), (3, leaf 5224)],
  branch [(0, leaf 5208), (1, leaf 5209), (3, leaf 5210)],
  branch [(0, leaf 5236), (1, leaf 5219), (3, leaf 5213)],
  branch [(0, leaf 5211), (1, leaf 5212), (3, leaf 5213)],
  branch [(0, leaf 5225), (1, leaf 5222)],
  branch [(0, leaf 5237), (1, leaf 5238)],
  branch [(0, leaf 5232), (1, leaf 5233), (3, leaf 5234)],
  branch [(0, leaf 5214), (1, leaf 5235)],
  branch [(0, leaf 5220), (1, leaf 5221)],
  branch [(0, leaf 5208), (1, leaf 5222)],
  branch [(0, leaf 5214), (1, leaf 5215), (3, leaf 5216)],
  branch [(0, leaf 5208), (1, leaf 5217), (3, leaf 5210)],
  branch [(0, leaf 5218), (1, leaf 5219), (3, leaf 5213)],
  branch [(0, leaf 5220), (1, leaf 5221)],
  branch [(0, leaf 5208), (1, leaf 5222)],
  branch [(0, leaf 5239), (1, leaf 5240)],
  branch [(0, leaf 5232), (1, leaf 5233), (3, leaf 5234)],
  branch [(0, leaf 5214), (1, leaf 5235)],
  branch [(0, leaf 5208), (1, leaf 5222)],
  branch [(0, leaf 5241), (128, leaf 5242), (129, leaf 5243), (131, leaf 5244), (135, leaf 5245), (143,
    leaf 5246), (159, leaf 5247), (191, leaf 5248), (255, leaf 5249)],
  branch [(0, leaf 5250), (1, leaf 5251), (3, leaf 5252), (7, leaf 5253), (15, leaf 5254)],
  branch [(0, leaf 5255), (1, leaf 5256), (3, leaf 5257), (7, leaf 5258), (15, leaf 5259)],
  branch [(0, leaf 5255), (1, leaf 5256), (3, leaf 5257), (7, leaf 5258), (15, leaf 5259)],
  branch [(0, leaf 5260), (1, leaf 5261), (3, leaf 5262)],
  branch [(0, leaf 5260), (1, leaf 5261), (3, leaf 5263), (7, leaf 5264), (15, leaf 5265)],
  branch [(0, leaf 5266), (1, leaf 5267)],
  branch [(0, leaf 5268), (1, leaf 5269), (3, leaf 5270)],
  branch [(0, leaf 5271), (1, leaf 5272), (3, leaf 5273), (7, leaf 5274), (15, leaf 5254)],
  branch [(0, leaf 5275), (1, leaf 5276)],
  branch [(0, leaf 5277), (1, leaf 5267)],
  branch [(0, leaf 5250), (1, leaf 5251), (3, leaf 5252), (7, leaf 5253), (15, leaf 5254)],
  branch [(0, leaf 5275), (1, leaf 5278), (3, leaf 5279)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 4 8 (catalog8 i) (roots.getD (i - 1664) (leaf 0))

private theorem checked1664_1668 (i : Nat) (hl : 1664 ≤ i) (hh : i < 1668) :
    checkRoot i = true :=
  checkBlock_sound (start := 1664) (count := 4) rfl i hl hh
private theorem checked1668_1672 (i : Nat) (hl : 1668 ≤ i) (hh : i < 1672) :
    checkRoot i = true :=
  checkBlock_sound (start := 1668) (count := 4) rfl i hl hh
private theorem checked1664_1672 (i : Nat) (hl : 1664 ≤ i) (hh : i < 1672) :
    checkRoot i = true :=
  replay_split checked1664_1668 checked1668_1672 i hl hh
private theorem checked1672_1676 (i : Nat) (hl : 1672 ≤ i) (hh : i < 1676) :
    checkRoot i = true :=
  checkBlock_sound (start := 1672) (count := 4) rfl i hl hh
private theorem checked1676_1680 (i : Nat) (hl : 1676 ≤ i) (hh : i < 1680) :
    checkRoot i = true :=
  checkBlock_sound (start := 1676) (count := 4) rfl i hl hh
private theorem checked1672_1680 (i : Nat) (hl : 1672 ≤ i) (hh : i < 1680) :
    checkRoot i = true :=
  replay_split checked1672_1676 checked1676_1680 i hl hh
private theorem checked1664_1680 (i : Nat) (hl : 1664 ≤ i) (hh : i < 1680) :
    checkRoot i = true :=
  replay_split checked1664_1672 checked1672_1680 i hl hh
private theorem checked1680_1684 (i : Nat) (hl : 1680 ≤ i) (hh : i < 1684) :
    checkRoot i = true :=
  checkBlock_sound (start := 1680) (count := 4) rfl i hl hh
private theorem checked1684_1688 (i : Nat) (hl : 1684 ≤ i) (hh : i < 1688) :
    checkRoot i = true :=
  checkBlock_sound (start := 1684) (count := 4) rfl i hl hh
private theorem checked1680_1688 (i : Nat) (hl : 1680 ≤ i) (hh : i < 1688) :
    checkRoot i = true :=
  replay_split checked1680_1684 checked1684_1688 i hl hh
private theorem checked1688_1692 (i : Nat) (hl : 1688 ≤ i) (hh : i < 1692) :
    checkRoot i = true :=
  checkBlock_sound (start := 1688) (count := 4) rfl i hl hh
private theorem checked1692_1696 (i : Nat) (hl : 1692 ≤ i) (hh : i < 1696) :
    checkRoot i = true :=
  checkBlock_sound (start := 1692) (count := 4) rfl i hl hh
private theorem checked1688_1696 (i : Nat) (hl : 1688 ≤ i) (hh : i < 1696) :
    checkRoot i = true :=
  replay_split checked1688_1692 checked1692_1696 i hl hh
private theorem checked1680_1696 (i : Nat) (hl : 1680 ≤ i) (hh : i < 1696) :
    checkRoot i = true :=
  replay_split checked1680_1688 checked1688_1696 i hl hh
private theorem checked1664_1696 (i : Nat) (hl : 1664 ≤ i) (hh : i < 1696) :
    checkRoot i = true :=
  replay_split checked1664_1680 checked1680_1696 i hl hh
private theorem checked1696_1700 (i : Nat) (hl : 1696 ≤ i) (hh : i < 1700) :
    checkRoot i = true :=
  checkBlock_sound (start := 1696) (count := 4) rfl i hl hh
private theorem checked1700_1704 (i : Nat) (hl : 1700 ≤ i) (hh : i < 1704) :
    checkRoot i = true :=
  checkBlock_sound (start := 1700) (count := 4) rfl i hl hh
private theorem checked1696_1704 (i : Nat) (hl : 1696 ≤ i) (hh : i < 1704) :
    checkRoot i = true :=
  replay_split checked1696_1700 checked1700_1704 i hl hh
private theorem checked1704_1708 (i : Nat) (hl : 1704 ≤ i) (hh : i < 1708) :
    checkRoot i = true :=
  checkBlock_sound (start := 1704) (count := 4) rfl i hl hh
private theorem checked1708_1712 (i : Nat) (hl : 1708 ≤ i) (hh : i < 1712) :
    checkRoot i = true :=
  checkBlock_sound (start := 1708) (count := 4) rfl i hl hh
private theorem checked1704_1712 (i : Nat) (hl : 1704 ≤ i) (hh : i < 1712) :
    checkRoot i = true :=
  replay_split checked1704_1708 checked1708_1712 i hl hh
private theorem checked1696_1712 (i : Nat) (hl : 1696 ≤ i) (hh : i < 1712) :
    checkRoot i = true :=
  replay_split checked1696_1704 checked1704_1712 i hl hh
private theorem checked1712_1716 (i : Nat) (hl : 1712 ≤ i) (hh : i < 1716) :
    checkRoot i = true :=
  checkBlock_sound (start := 1712) (count := 4) rfl i hl hh
private theorem checked1716_1720 (i : Nat) (hl : 1716 ≤ i) (hh : i < 1720) :
    checkRoot i = true :=
  checkBlock_sound (start := 1716) (count := 4) rfl i hl hh
private theorem checked1712_1720 (i : Nat) (hl : 1712 ≤ i) (hh : i < 1720) :
    checkRoot i = true :=
  replay_split checked1712_1716 checked1716_1720 i hl hh
private theorem checked1720_1724 (i : Nat) (hl : 1720 ≤ i) (hh : i < 1724) :
    checkRoot i = true :=
  checkBlock_sound (start := 1720) (count := 4) rfl i hl hh
private theorem checked1724_1728 (i : Nat) (hl : 1724 ≤ i) (hh : i < 1728) :
    checkRoot i = true :=
  checkBlock_sound (start := 1724) (count := 4) rfl i hl hh
private theorem checked1720_1728 (i : Nat) (hl : 1720 ≤ i) (hh : i < 1728) :
    checkRoot i = true :=
  replay_split checked1720_1724 checked1724_1728 i hl hh
private theorem checked1712_1728 (i : Nat) (hl : 1712 ≤ i) (hh : i < 1728) :
    checkRoot i = true :=
  replay_split checked1712_1720 checked1720_1728 i hl hh
private theorem checked1696_1728 (i : Nat) (hl : 1696 ≤ i) (hh : i < 1728) :
    checkRoot i = true :=
  replay_split checked1696_1712 checked1712_1728 i hl hh
private theorem checked1664_1728 (i : Nat) (hl : 1664 ≤ i) (hh : i < 1728) :
    checkRoot i = true :=
  replay_split checked1664_1696 checked1696_1728 i hl hh
private theorem checked1728_1732 (i : Nat) (hl : 1728 ≤ i) (hh : i < 1732) :
    checkRoot i = true :=
  checkBlock_sound (start := 1728) (count := 4) rfl i hl hh
private theorem checked1732_1736 (i : Nat) (hl : 1732 ≤ i) (hh : i < 1736) :
    checkRoot i = true :=
  checkBlock_sound (start := 1732) (count := 4) rfl i hl hh
private theorem checked1728_1736 (i : Nat) (hl : 1728 ≤ i) (hh : i < 1736) :
    checkRoot i = true :=
  replay_split checked1728_1732 checked1732_1736 i hl hh
private theorem checked1736_1740 (i : Nat) (hl : 1736 ≤ i) (hh : i < 1740) :
    checkRoot i = true :=
  checkBlock_sound (start := 1736) (count := 4) rfl i hl hh
private theorem checked1740_1744 (i : Nat) (hl : 1740 ≤ i) (hh : i < 1744) :
    checkRoot i = true :=
  checkBlock_sound (start := 1740) (count := 4) rfl i hl hh
private theorem checked1736_1744 (i : Nat) (hl : 1736 ≤ i) (hh : i < 1744) :
    checkRoot i = true :=
  replay_split checked1736_1740 checked1740_1744 i hl hh
private theorem checked1728_1744 (i : Nat) (hl : 1728 ≤ i) (hh : i < 1744) :
    checkRoot i = true :=
  replay_split checked1728_1736 checked1736_1744 i hl hh
private theorem checked1744_1748 (i : Nat) (hl : 1744 ≤ i) (hh : i < 1748) :
    checkRoot i = true :=
  checkBlock_sound (start := 1744) (count := 4) rfl i hl hh
private theorem checked1748_1752 (i : Nat) (hl : 1748 ≤ i) (hh : i < 1752) :
    checkRoot i = true :=
  checkBlock_sound (start := 1748) (count := 4) rfl i hl hh
private theorem checked1744_1752 (i : Nat) (hl : 1744 ≤ i) (hh : i < 1752) :
    checkRoot i = true :=
  replay_split checked1744_1748 checked1748_1752 i hl hh
private theorem checked1752_1756 (i : Nat) (hl : 1752 ≤ i) (hh : i < 1756) :
    checkRoot i = true :=
  checkBlock_sound (start := 1752) (count := 4) rfl i hl hh
private theorem checked1756_1760 (i : Nat) (hl : 1756 ≤ i) (hh : i < 1760) :
    checkRoot i = true :=
  checkBlock_sound (start := 1756) (count := 4) rfl i hl hh
private theorem checked1752_1760 (i : Nat) (hl : 1752 ≤ i) (hh : i < 1760) :
    checkRoot i = true :=
  replay_split checked1752_1756 checked1756_1760 i hl hh
private theorem checked1744_1760 (i : Nat) (hl : 1744 ≤ i) (hh : i < 1760) :
    checkRoot i = true :=
  replay_split checked1744_1752 checked1752_1760 i hl hh
private theorem checked1728_1760 (i : Nat) (hl : 1728 ≤ i) (hh : i < 1760) :
    checkRoot i = true :=
  replay_split checked1728_1744 checked1744_1760 i hl hh
private theorem checked1760_1764 (i : Nat) (hl : 1760 ≤ i) (hh : i < 1764) :
    checkRoot i = true :=
  checkBlock_sound (start := 1760) (count := 4) rfl i hl hh
private theorem checked1764_1768 (i : Nat) (hl : 1764 ≤ i) (hh : i < 1768) :
    checkRoot i = true :=
  checkBlock_sound (start := 1764) (count := 4) rfl i hl hh
private theorem checked1760_1768 (i : Nat) (hl : 1760 ≤ i) (hh : i < 1768) :
    checkRoot i = true :=
  replay_split checked1760_1764 checked1764_1768 i hl hh
private theorem checked1768_1772 (i : Nat) (hl : 1768 ≤ i) (hh : i < 1772) :
    checkRoot i = true :=
  checkBlock_sound (start := 1768) (count := 4) rfl i hl hh
private theorem checked1772_1776 (i : Nat) (hl : 1772 ≤ i) (hh : i < 1776) :
    checkRoot i = true :=
  checkBlock_sound (start := 1772) (count := 4) rfl i hl hh
private theorem checked1768_1776 (i : Nat) (hl : 1768 ≤ i) (hh : i < 1776) :
    checkRoot i = true :=
  replay_split checked1768_1772 checked1772_1776 i hl hh
private theorem checked1760_1776 (i : Nat) (hl : 1760 ≤ i) (hh : i < 1776) :
    checkRoot i = true :=
  replay_split checked1760_1768 checked1768_1776 i hl hh
private theorem checked1776_1780 (i : Nat) (hl : 1776 ≤ i) (hh : i < 1780) :
    checkRoot i = true :=
  checkBlock_sound (start := 1776) (count := 4) rfl i hl hh
private theorem checked1780_1784 (i : Nat) (hl : 1780 ≤ i) (hh : i < 1784) :
    checkRoot i = true :=
  checkBlock_sound (start := 1780) (count := 4) rfl i hl hh
private theorem checked1776_1784 (i : Nat) (hl : 1776 ≤ i) (hh : i < 1784) :
    checkRoot i = true :=
  replay_split checked1776_1780 checked1780_1784 i hl hh
private theorem checked1784_1788 (i : Nat) (hl : 1784 ≤ i) (hh : i < 1788) :
    checkRoot i = true :=
  checkBlock_sound (start := 1784) (count := 4) rfl i hl hh
private theorem checked1788_1792 (i : Nat) (hl : 1788 ≤ i) (hh : i < 1792) :
    checkRoot i = true :=
  checkBlock_sound (start := 1788) (count := 4) rfl i hl hh
private theorem checked1784_1792 (i : Nat) (hl : 1784 ≤ i) (hh : i < 1792) :
    checkRoot i = true :=
  replay_split checked1784_1788 checked1788_1792 i hl hh
private theorem checked1776_1792 (i : Nat) (hl : 1776 ≤ i) (hh : i < 1792) :
    checkRoot i = true :=
  replay_split checked1776_1784 checked1784_1792 i hl hh
private theorem checked1760_1792 (i : Nat) (hl : 1760 ≤ i) (hh : i < 1792) :
    checkRoot i = true :=
  replay_split checked1760_1776 checked1776_1792 i hl hh
private theorem checked1728_1792 (i : Nat) (hl : 1728 ≤ i) (hh : i < 1792) :
    checkRoot i = true :=
  replay_split checked1728_1760 checked1760_1792 i hl hh
private theorem checked1664_1792 (i : Nat) (hl : 1664 ≤ i) (hh : i < 1792) :
    checkRoot i = true :=
  replay_split checked1664_1728 checked1728_1792 i hl hh

theorem covered (i : Nat) (hl : 1664 ≤ i)
    (hh : i < 1792) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns_checked (YoshidaTen.catalog_bound i) (checked1664_1792 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots1664
