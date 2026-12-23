/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block1/Roots2048
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block1/Roots2048.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots2048

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 5415), (1, leaf 5478)],
  branch [(0, leaf 5417), (1, leaf 5479)],
  branch [(0, leaf 5531), (2, leaf 5532)],
  branch [(0, leaf 5543), (128, branch [(0, leaf 2888), (1, leaf 2892)]), (129, leaf 5544), (130, leaf
    5442), (131, leaf 5545), (132, leaf 5444), (135, leaf 5546), (136, leaf 5547), (143, leaf 5548), (144,
    leaf 5447), (160, leaf 5448), (192, leaf 5449)],
  branch [(0, leaf 5170), (1, leaf 5171), (3, leaf 5172)],
  branch [(0, leaf 5549), (1, leaf 5174), (3, leaf 5175), (7, leaf 5550), (15, leaf 5154)],
  branch [(0, leaf 5177), (1, leaf 5178)],
  branch [(0, leaf 5183), (1, leaf 5551), (3, leaf 5552), (7, leaf 5553), (15, leaf 5154)],
  branch [(0, leaf 5177), (1, leaf 5179), (3, leaf 5180)],
  branch [(0, leaf 5170), (1, leaf 5156), (3, leaf 5157)],
  branch [(0, leaf 5554), (1, leaf 5159), (3, leaf 5555), (7, leaf 5556), (15, leaf 5162)],
  branch [(0, leaf 5557), (1, leaf 5164)],
  branch [(0, leaf 5554), (1, leaf 5159), (3, leaf 5555), (7, leaf 5558), (15, leaf 5162)],
  branch [(0, leaf 5559), (1, leaf 5560), (2, leaf 5561), (3, leaf 5562), (7, leaf 5563), (15, leaf
    5169)],
  branch [(0, leaf 5557), (1, leaf 5564), (3, leaf 5565)],
  branch [(0, leaf 5177), (1, leaf 5566), (3, leaf 5157)],
  branch [(0, leaf 5557), (1, leaf 5564), (3, leaf 5567), (7, leaf 5568), (15, leaf 5569)],
  branch [(0, leaf 5181), (1, leaf 5182)],
  branch [(0, leaf 5170), (1, leaf 5171), (3, leaf 5172)],
  branch [(0, leaf 5183), (1, leaf 5551), (3, leaf 5552), (7, leaf 5570), (15, leaf 5154)],
  branch [(0, leaf 5177), (1, leaf 5178)],
  branch [(0, leaf 5571), (1, leaf 5572), (2, leaf 5561), (3, leaf 5573), (5, leaf 5574), (7, leaf 5575),
    (15, leaf 5154)],
  branch [(0, leaf 5177), (1, leaf 5179), (3, leaf 5180)],
  branch [(0, leaf 5170), (1, leaf 5156), (3, leaf 5157)],
  branch [(0, leaf 5554), (1, leaf 5159), (3, leaf 5555), (7, leaf 5576), (15, leaf 5162)],
  branch [(0, leaf 5557), (1, leaf 5164)],
  branch [(0, leaf 5187), (1, leaf 5188)],
  branch [(0, leaf 5170), (1, leaf 5171), (3, leaf 5172)],
  branch [(0, leaf 5571), (1, leaf 5190), (2, leaf 5561), (3, leaf 5192), (7, leaf 5193), (23, leaf 5194),
    (55, leaf 5195), (119, leaf 5577), (247, branch [(0, leaf 2878), (1, leaf 2879)]), (255, leaf 5154)],
  branch [(0, leaf 5177), (1, leaf 5178)],
  branch [(0, leaf 5197), (128, branch [(0, leaf 2880), (1, leaf 2881)]), (129, leaf 5198), (130, leaf
    5199), (131, leaf 5200), (132, leaf 5201), (135, leaf 5202), (136, leaf 5203), (143, leaf 5578), (144,
    leaf 5205), (160, leaf 5206), (192, leaf 5207)],
  branch [(0, leaf 5457), (1, leaf 5579), (3, leaf 5580)],
  branch [(0, leaf 5459), (1, leaf 5581)],
  branch [(0, leaf 5450), (1, leaf 5582)],
  branch [(0, leaf 5583), (1, leaf 5584)],
  branch [(0, leaf 5459), (1, leaf 5585), (3, leaf 5586)],
  branch [(0, leaf 5450), (1, leaf 5587), (3, leaf 5588)],
  branch [(0, leaf 5461), (1, leaf 5589), (3, leaf 5590)],
  branch [(0, leaf 5450), (1, leaf 5582)],
  branch [(0, leaf 5452), (1, leaf 5584)],
  branch [(0, leaf 5454), (1, leaf 5591), (3, leaf 5592)],
  branch [(0, leaf 5593), (1, leaf 5584)],
  branch [(0, leaf 5459), (1, leaf 5585), (3, leaf 5586)],
  branch [(0, leaf 5450), (1, leaf 5587), (3, leaf 5588)],
  branch [(0, leaf 5461), (1, leaf 5589), (3, leaf 5590)],
  branch [(0, leaf 5450), (1, leaf 5582)],
  branch [(0, leaf 5452), (1, leaf 5584)],
  branch [(0, leaf 5454), (1, leaf 5591), (3, leaf 5592)],
  branch [(0, leaf 5593), (1, leaf 5584)],
  branch [(0, leaf 5450), (1, leaf 5587), (3, leaf 5588)],
  branch [(0, leaf 5454), (1, leaf 5591), (3, leaf 5592)],
  branch [(0, leaf 5454), (1, leaf 5591), (3, leaf 5594)],
  branch [(0, leaf 5593), (1, leaf 5584)],
  branch [(0, leaf 5595), (1, leaf 5596), (3, leaf 5597)],
  branch [(0, leaf 5462), (1, leaf 5598)],
  branch [(0, leaf 5457), (1, leaf 5579), (3, leaf 5580)],
  branch [(0, leaf 5459), (1, leaf 5581)],
  branch [(0, leaf 5450), (1, leaf 5582)],
  branch [(0, leaf 5599), (1, leaf 5584)],
  branch [(0, leaf 5457), (1, leaf 5579), (3, leaf 5580)],
  branch [(0, leaf 5459), (1, leaf 5581)],
  branch [(0, leaf 5450), (1, leaf 5582)],
  branch [(0, leaf 5583), (1, leaf 5584)],
  branch [(0, leaf 5459), (1, leaf 5585), (3, leaf 5586)],
  branch [(0, leaf 5450), (1, leaf 5587), (3, leaf 5588)],
  branch [(0, leaf 5461), (1, leaf 5589), (3, leaf 5590)],
  branch [(0, leaf 5450), (1, leaf 5582)],
  branch [(0, leaf 5452), (1, leaf 5584)],
  branch [(0, leaf 5454), (1, leaf 5591), (3, leaf 5592)],
  branch [(0, leaf 5593), (1, leaf 5584)],
  branch [(0, leaf 5600), (1, leaf 5601)],
  branch [(0, leaf 5462), (1, leaf 5598)],
  branch [(0, leaf 5457), (1, leaf 5579), (3, leaf 5580)],
  branch [(0, leaf 5459), (1, leaf 5581)],
  branch [(0, leaf 5450), (1, leaf 5582)],
  branch [(0, leaf 5589), (2, leaf 5590)],
  branch [(0, leaf 5602), (128, leaf 5467), (129, leaf 5603), (131, leaf 5604), (135, leaf 5605)],
  branch [(0, leaf 5232), (1, leaf 5233), (3, leaf 5234)],
  branch [(0, leaf 5214), (1, leaf 5235)],
  branch [(0, leaf 5208), (1, leaf 5222)],
  branch [(0, leaf 5214), (1, leaf 5215), (3, leaf 5216)],
  branch [(0, leaf 5220), (1, leaf 5223), (3, leaf 5224)],
  branch [(0, leaf 5208), (1, leaf 5217), (3, leaf 5210)],
  branch [(0, leaf 5232), (1, leaf 5219), (3, leaf 5213)],
  branch [(0, leaf 5220), (1, leaf 5221)],
  branch [(0, leaf 5208), (1, leaf 5222)],
  branch [(0, leaf 5225), (1, leaf 5222)],
  branch [(0, leaf 5220), (1, leaf 5223), (3, leaf 5224)],
  branch [(0, leaf 5208), (1, leaf 5209), (3, leaf 5210)],
  branch [(0, leaf 5208), (1, leaf 5212), (3, leaf 5213)],
  branch [(0, leaf 5225), (1, leaf 5222)],
  branch [(0, leaf 5237), (1, leaf 5238)],
  branch [(0, leaf 5232), (1, leaf 5233), (3, leaf 5234)],
  branch [(0, leaf 5214), (1, leaf 5235)],
  branch [(0, leaf 5220), (1, leaf 5221)],
  branch [(0, leaf 5208), (1, leaf 5222)],
  branch [(0, leaf 5214), (1, leaf 5215), (3, leaf 5216)],
  branch [(0, leaf 5208), (1, leaf 5217), (3, leaf 5210)],
  branch [(0, leaf 5232), (1, leaf 5219), (3, leaf 5213)],
  branch [(0, leaf 5220), (1, leaf 5221)],
  branch [(0, leaf 5208), (1, leaf 5222)],
  branch [(0, leaf 5239), (1, leaf 5240)],
  branch [(0, leaf 5232), (1, leaf 5233), (3, leaf 5234)],
  branch [(0, leaf 5214), (1, leaf 5235)],
  branch [(0, leaf 5208), (1, leaf 5222)],
  branch [(0, leaf 5241), (128, leaf 5242), (129, leaf 5243), (131, leaf 5606)],
  branch [(0, leaf 5607), (1, leaf 5608)],
  branch [(0, leaf 5609), (1, leaf 5610), (3, leaf 5611), (7, leaf 5612), (15, leaf 5613)],
  branch [(0, leaf 5614), (1, leaf 5615)],
  branch [(0, leaf 5616), (1, leaf 5617), (3, leaf 5618), (7, leaf 5619), (15, leaf 5613)],
  branch [(0, leaf 5620), (1, leaf 5615)],
  branch [(0, leaf 5621), (1, leaf 5622), (3, leaf 5623), (7, leaf 5624), (15, leaf 5625)],
  branch [(0, leaf 5626), (1, leaf 5627), (3, leaf 5628)],
  branch [(0, leaf 5609), (1, leaf 5617), (3, leaf 5618), (7, leaf 5619), (15, leaf 5613)],
  branch [(0, leaf 5621), (1, leaf 5629), (3, leaf 5623), (7, leaf 5624), (15, leaf 5625)],
  branch [(0, leaf 5626), (1, leaf 5627), (3, leaf 5628)],
  branch [(0, leaf 5626), (1, leaf 5627), (3, leaf 5630), (7, leaf 5631), (15, leaf 5632)],
  branch [(0, leaf 5633), (1, leaf 5634)],
  branch [(0, leaf 5635), (1, leaf 5608)],
  branch [(0, leaf 5616), (1, leaf 5636), (3, leaf 5637), (7, leaf 5638), (15, leaf 5613)],
  branch [(0, leaf 5639), (1, leaf 5615)],
  branch [(0, leaf 5607), (1, leaf 5608)],
  branch [(0, leaf 5609), (1, leaf 5610), (3, leaf 5611), (7, leaf 5612), (15, leaf 5613)],
  branch [(0, leaf 5614), (1, leaf 5615)],
  branch [(0, leaf 5640), (1, leaf 5617), (2, leaf 5641), (3, leaf 5618), (7, leaf 5619), (15, leaf
    5613)],
  branch [(0, leaf 5620), (1, leaf 5615)],
  branch [(0, leaf 5642), (1, leaf 5643)],
  branch [(0, leaf 5621), (1, leaf 5644), (3, leaf 5623), (7, leaf 5624), (15, leaf 5625)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 4 8 (catalog8 i) (roots.getD (i - 2048) (leaf 0))

private theorem checked2048_2052 (i : Nat) (hl : 2048 ≤ i) (hh : i < 2052) :
    checkRoot i = true :=
  checkBlock_sound (start := 2048) (count := 4) rfl i hl hh
private theorem checked2052_2056 (i : Nat) (hl : 2052 ≤ i) (hh : i < 2056) :
    checkRoot i = true :=
  checkBlock_sound (start := 2052) (count := 4) rfl i hl hh
private theorem checked2048_2056 (i : Nat) (hl : 2048 ≤ i) (hh : i < 2056) :
    checkRoot i = true :=
  replay_split checked2048_2052 checked2052_2056 i hl hh
private theorem checked2056_2060 (i : Nat) (hl : 2056 ≤ i) (hh : i < 2060) :
    checkRoot i = true :=
  checkBlock_sound (start := 2056) (count := 4) rfl i hl hh
private theorem checked2060_2064 (i : Nat) (hl : 2060 ≤ i) (hh : i < 2064) :
    checkRoot i = true :=
  checkBlock_sound (start := 2060) (count := 4) rfl i hl hh
private theorem checked2056_2064 (i : Nat) (hl : 2056 ≤ i) (hh : i < 2064) :
    checkRoot i = true :=
  replay_split checked2056_2060 checked2060_2064 i hl hh
private theorem checked2048_2064 (i : Nat) (hl : 2048 ≤ i) (hh : i < 2064) :
    checkRoot i = true :=
  replay_split checked2048_2056 checked2056_2064 i hl hh
private theorem checked2064_2068 (i : Nat) (hl : 2064 ≤ i) (hh : i < 2068) :
    checkRoot i = true :=
  checkBlock_sound (start := 2064) (count := 4) rfl i hl hh
private theorem checked2068_2072 (i : Nat) (hl : 2068 ≤ i) (hh : i < 2072) :
    checkRoot i = true :=
  checkBlock_sound (start := 2068) (count := 4) rfl i hl hh
private theorem checked2064_2072 (i : Nat) (hl : 2064 ≤ i) (hh : i < 2072) :
    checkRoot i = true :=
  replay_split checked2064_2068 checked2068_2072 i hl hh
private theorem checked2072_2076 (i : Nat) (hl : 2072 ≤ i) (hh : i < 2076) :
    checkRoot i = true :=
  checkBlock_sound (start := 2072) (count := 4) rfl i hl hh
private theorem checked2076_2080 (i : Nat) (hl : 2076 ≤ i) (hh : i < 2080) :
    checkRoot i = true :=
  checkBlock_sound (start := 2076) (count := 4) rfl i hl hh
private theorem checked2072_2080 (i : Nat) (hl : 2072 ≤ i) (hh : i < 2080) :
    checkRoot i = true :=
  replay_split checked2072_2076 checked2076_2080 i hl hh
private theorem checked2064_2080 (i : Nat) (hl : 2064 ≤ i) (hh : i < 2080) :
    checkRoot i = true :=
  replay_split checked2064_2072 checked2072_2080 i hl hh
private theorem checked2048_2080 (i : Nat) (hl : 2048 ≤ i) (hh : i < 2080) :
    checkRoot i = true :=
  replay_split checked2048_2064 checked2064_2080 i hl hh
private theorem checked2080_2084 (i : Nat) (hl : 2080 ≤ i) (hh : i < 2084) :
    checkRoot i = true :=
  checkBlock_sound (start := 2080) (count := 4) rfl i hl hh
private theorem checked2084_2088 (i : Nat) (hl : 2084 ≤ i) (hh : i < 2088) :
    checkRoot i = true :=
  checkBlock_sound (start := 2084) (count := 4) rfl i hl hh
private theorem checked2080_2088 (i : Nat) (hl : 2080 ≤ i) (hh : i < 2088) :
    checkRoot i = true :=
  replay_split checked2080_2084 checked2084_2088 i hl hh
private theorem checked2088_2092 (i : Nat) (hl : 2088 ≤ i) (hh : i < 2092) :
    checkRoot i = true :=
  checkBlock_sound (start := 2088) (count := 4) rfl i hl hh
private theorem checked2092_2096 (i : Nat) (hl : 2092 ≤ i) (hh : i < 2096) :
    checkRoot i = true :=
  checkBlock_sound (start := 2092) (count := 4) rfl i hl hh
private theorem checked2088_2096 (i : Nat) (hl : 2088 ≤ i) (hh : i < 2096) :
    checkRoot i = true :=
  replay_split checked2088_2092 checked2092_2096 i hl hh
private theorem checked2080_2096 (i : Nat) (hl : 2080 ≤ i) (hh : i < 2096) :
    checkRoot i = true :=
  replay_split checked2080_2088 checked2088_2096 i hl hh
private theorem checked2096_2100 (i : Nat) (hl : 2096 ≤ i) (hh : i < 2100) :
    checkRoot i = true :=
  checkBlock_sound (start := 2096) (count := 4) rfl i hl hh
private theorem checked2100_2104 (i : Nat) (hl : 2100 ≤ i) (hh : i < 2104) :
    checkRoot i = true :=
  checkBlock_sound (start := 2100) (count := 4) rfl i hl hh
private theorem checked2096_2104 (i : Nat) (hl : 2096 ≤ i) (hh : i < 2104) :
    checkRoot i = true :=
  replay_split checked2096_2100 checked2100_2104 i hl hh
private theorem checked2104_2108 (i : Nat) (hl : 2104 ≤ i) (hh : i < 2108) :
    checkRoot i = true :=
  checkBlock_sound (start := 2104) (count := 4) rfl i hl hh
private theorem checked2108_2112 (i : Nat) (hl : 2108 ≤ i) (hh : i < 2112) :
    checkRoot i = true :=
  checkBlock_sound (start := 2108) (count := 4) rfl i hl hh
private theorem checked2104_2112 (i : Nat) (hl : 2104 ≤ i) (hh : i < 2112) :
    checkRoot i = true :=
  replay_split checked2104_2108 checked2108_2112 i hl hh
private theorem checked2096_2112 (i : Nat) (hl : 2096 ≤ i) (hh : i < 2112) :
    checkRoot i = true :=
  replay_split checked2096_2104 checked2104_2112 i hl hh
private theorem checked2080_2112 (i : Nat) (hl : 2080 ≤ i) (hh : i < 2112) :
    checkRoot i = true :=
  replay_split checked2080_2096 checked2096_2112 i hl hh
private theorem checked2048_2112 (i : Nat) (hl : 2048 ≤ i) (hh : i < 2112) :
    checkRoot i = true :=
  replay_split checked2048_2080 checked2080_2112 i hl hh
private theorem checked2112_2116 (i : Nat) (hl : 2112 ≤ i) (hh : i < 2116) :
    checkRoot i = true :=
  checkBlock_sound (start := 2112) (count := 4) rfl i hl hh
private theorem checked2116_2120 (i : Nat) (hl : 2116 ≤ i) (hh : i < 2120) :
    checkRoot i = true :=
  checkBlock_sound (start := 2116) (count := 4) rfl i hl hh
private theorem checked2112_2120 (i : Nat) (hl : 2112 ≤ i) (hh : i < 2120) :
    checkRoot i = true :=
  replay_split checked2112_2116 checked2116_2120 i hl hh
private theorem checked2120_2124 (i : Nat) (hl : 2120 ≤ i) (hh : i < 2124) :
    checkRoot i = true :=
  checkBlock_sound (start := 2120) (count := 4) rfl i hl hh
private theorem checked2124_2128 (i : Nat) (hl : 2124 ≤ i) (hh : i < 2128) :
    checkRoot i = true :=
  checkBlock_sound (start := 2124) (count := 4) rfl i hl hh
private theorem checked2120_2128 (i : Nat) (hl : 2120 ≤ i) (hh : i < 2128) :
    checkRoot i = true :=
  replay_split checked2120_2124 checked2124_2128 i hl hh
private theorem checked2112_2128 (i : Nat) (hl : 2112 ≤ i) (hh : i < 2128) :
    checkRoot i = true :=
  replay_split checked2112_2120 checked2120_2128 i hl hh
private theorem checked2128_2132 (i : Nat) (hl : 2128 ≤ i) (hh : i < 2132) :
    checkRoot i = true :=
  checkBlock_sound (start := 2128) (count := 4) rfl i hl hh
private theorem checked2132_2136 (i : Nat) (hl : 2132 ≤ i) (hh : i < 2136) :
    checkRoot i = true :=
  checkBlock_sound (start := 2132) (count := 4) rfl i hl hh
private theorem checked2128_2136 (i : Nat) (hl : 2128 ≤ i) (hh : i < 2136) :
    checkRoot i = true :=
  replay_split checked2128_2132 checked2132_2136 i hl hh
private theorem checked2136_2140 (i : Nat) (hl : 2136 ≤ i) (hh : i < 2140) :
    checkRoot i = true :=
  checkBlock_sound (start := 2136) (count := 4) rfl i hl hh
private theorem checked2140_2144 (i : Nat) (hl : 2140 ≤ i) (hh : i < 2144) :
    checkRoot i = true :=
  checkBlock_sound (start := 2140) (count := 4) rfl i hl hh
private theorem checked2136_2144 (i : Nat) (hl : 2136 ≤ i) (hh : i < 2144) :
    checkRoot i = true :=
  replay_split checked2136_2140 checked2140_2144 i hl hh
private theorem checked2128_2144 (i : Nat) (hl : 2128 ≤ i) (hh : i < 2144) :
    checkRoot i = true :=
  replay_split checked2128_2136 checked2136_2144 i hl hh
private theorem checked2112_2144 (i : Nat) (hl : 2112 ≤ i) (hh : i < 2144) :
    checkRoot i = true :=
  replay_split checked2112_2128 checked2128_2144 i hl hh
private theorem checked2144_2148 (i : Nat) (hl : 2144 ≤ i) (hh : i < 2148) :
    checkRoot i = true :=
  checkBlock_sound (start := 2144) (count := 4) rfl i hl hh
private theorem checked2148_2152 (i : Nat) (hl : 2148 ≤ i) (hh : i < 2152) :
    checkRoot i = true :=
  checkBlock_sound (start := 2148) (count := 4) rfl i hl hh
private theorem checked2144_2152 (i : Nat) (hl : 2144 ≤ i) (hh : i < 2152) :
    checkRoot i = true :=
  replay_split checked2144_2148 checked2148_2152 i hl hh
private theorem checked2152_2156 (i : Nat) (hl : 2152 ≤ i) (hh : i < 2156) :
    checkRoot i = true :=
  checkBlock_sound (start := 2152) (count := 4) rfl i hl hh
private theorem checked2156_2160 (i : Nat) (hl : 2156 ≤ i) (hh : i < 2160) :
    checkRoot i = true :=
  checkBlock_sound (start := 2156) (count := 4) rfl i hl hh
private theorem checked2152_2160 (i : Nat) (hl : 2152 ≤ i) (hh : i < 2160) :
    checkRoot i = true :=
  replay_split checked2152_2156 checked2156_2160 i hl hh
private theorem checked2144_2160 (i : Nat) (hl : 2144 ≤ i) (hh : i < 2160) :
    checkRoot i = true :=
  replay_split checked2144_2152 checked2152_2160 i hl hh
private theorem checked2160_2164 (i : Nat) (hl : 2160 ≤ i) (hh : i < 2164) :
    checkRoot i = true :=
  checkBlock_sound (start := 2160) (count := 4) rfl i hl hh
private theorem checked2164_2168 (i : Nat) (hl : 2164 ≤ i) (hh : i < 2168) :
    checkRoot i = true :=
  checkBlock_sound (start := 2164) (count := 4) rfl i hl hh
private theorem checked2160_2168 (i : Nat) (hl : 2160 ≤ i) (hh : i < 2168) :
    checkRoot i = true :=
  replay_split checked2160_2164 checked2164_2168 i hl hh
private theorem checked2168_2172 (i : Nat) (hl : 2168 ≤ i) (hh : i < 2172) :
    checkRoot i = true :=
  checkBlock_sound (start := 2168) (count := 4) rfl i hl hh
private theorem checked2172_2176 (i : Nat) (hl : 2172 ≤ i) (hh : i < 2176) :
    checkRoot i = true :=
  checkBlock_sound (start := 2172) (count := 4) rfl i hl hh
private theorem checked2168_2176 (i : Nat) (hl : 2168 ≤ i) (hh : i < 2176) :
    checkRoot i = true :=
  replay_split checked2168_2172 checked2172_2176 i hl hh
private theorem checked2160_2176 (i : Nat) (hl : 2160 ≤ i) (hh : i < 2176) :
    checkRoot i = true :=
  replay_split checked2160_2168 checked2168_2176 i hl hh
private theorem checked2144_2176 (i : Nat) (hl : 2144 ≤ i) (hh : i < 2176) :
    checkRoot i = true :=
  replay_split checked2144_2160 checked2160_2176 i hl hh
private theorem checked2112_2176 (i : Nat) (hl : 2112 ≤ i) (hh : i < 2176) :
    checkRoot i = true :=
  replay_split checked2112_2144 checked2144_2176 i hl hh
private theorem checked2048_2176 (i : Nat) (hl : 2048 ≤ i) (hh : i < 2176) :
    checkRoot i = true :=
  replay_split checked2048_2112 checked2112_2176 i hl hh

theorem covered (i : Nat) (hl : 2048 ≤ i)
    (hh : i < 2176) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns_checked (YoshidaTen.catalog_bound i) (checked2048_2176 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots2048
