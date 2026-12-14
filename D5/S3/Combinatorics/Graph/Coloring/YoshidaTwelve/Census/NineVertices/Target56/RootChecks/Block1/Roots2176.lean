/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block1/Roots2176
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block1/Roots2176.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots2176

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 5626), (1, leaf 5627), (3, leaf 5628)],
  branch [(0, leaf 5645), (1, leaf 5646), (2, leaf 5647)],
  branch [(0, leaf 5648), (1, leaf 5634), (2, leaf 5649)],
  branch [(0, leaf 5650), (1, leaf 5608), (2, leaf 5651)],
  branch [(0, leaf 5640), (1, leaf 5652), (2, leaf 5641), (3, leaf 5653), (7, leaf 5654), (23, leaf 5655),
    (55, leaf 5656), (119, leaf 5657), (247, branch [(0, leaf 2893), (1, leaf 2894)]), (255, leaf 5613)],
  branch [(0, leaf 5658), (1, leaf 5615), (2, leaf 5659)],
  branch [(0, leaf 5660), (1, leaf 5661), (3, leaf 5662), (128, branch [(0, leaf 2895), (1, leaf 2896)]),
    (130, leaf 5663), (132, leaf 5664), (136, leaf 5665), (144, leaf 5666), (160, branch [(0, leaf 2895),
    (1, leaf 2896)]), (192, leaf 5667)],
  branch [(0, leaf 5668), (1, leaf 5669), (3, leaf 5670)],
  branch [(0, leaf 5671), (1, leaf 5672)],
  branch [(0, leaf 5673), (1, leaf 5674)],
  branch [(0, leaf 5675), (1, leaf 5676)],
  branch [(0, leaf 5673), (1, leaf 5674)],
  branch [(0, leaf 5677), (1, leaf 5678)],
  branch [(0, leaf 5668), (1, leaf 5669), (3, leaf 5670)],
  branch [(0, leaf 5671), (1, leaf 5672)],
  branch [(0, leaf 5673), (1, leaf 5674)],
  branch [(0, leaf 5679), (1, leaf 5676)],
  branch [(0, leaf 5668), (1, leaf 5669), (3, leaf 5670)],
  branch [(0, leaf 5671), (1, leaf 5672)],
  branch [(0, leaf 5673), (1, leaf 5674)],
  branch [(0, leaf 5675), (1, leaf 5676)],
  branch [(0, leaf 5673), (1, leaf 5674)],
  branch [(0, leaf 5680), (1, leaf 5681)],
  branch [(0, leaf 5677), (1, leaf 5678)],
  branch [(0, leaf 5668), (1, leaf 5669), (3, leaf 5670)],
  branch [(0, leaf 5671), (1, leaf 5672)],
  branch [(0, leaf 5673), (1, leaf 5674)],
  branch [(0, leaf 5682), (2, leaf 5683)],
  branch [(0, leaf 5684), (128, leaf 5685), (129, leaf 5686), (131, leaf 5687)],
  branch [(0, leaf 5688), (1, leaf 5689), (3, leaf 5690), (7, leaf 5691), (15, leaf 5692)],
  branch [(0, leaf 5693), (1, leaf 5694)],
  branch [(0, leaf 5695), (1, leaf 5696)],
  branch [(0, leaf 5697), (1, leaf 5689), (3, leaf 5690), (7, leaf 5296), (15, leaf 5692)],
  branch [(0, leaf 5698), (1, leaf 5699)],
  branch [(0, leaf 5688), (1, leaf 5700), (3, leaf 5701), (7, leaf 5702), (15, leaf 5692)],
  branch [(0, leaf 5299), (1, leaf 5703)],
  branch [(0, leaf 5693), (1, leaf 5694)],
  branch [(0, leaf 5695), (1, leaf 5696)],
  branch [(0, leaf 5704), (1, leaf 5700), (2, leaf 5705), (3, leaf 5701), (7, leaf 5706), (23, leaf 5707),
    (55, leaf 5708), (119, leaf 5308), (247, branch [(0, leaf 2897), (1, leaf 2898)]), (255, leaf 5692)],
  branch [(0, leaf 5698), (1, leaf 5699)],
  branch [(0, leaf 5709), (128, branch [(0, leaf 2899), (1, leaf 2900)]), (129, leaf 5710), (130, leaf
    5711), (131, leaf 5712), (132, leaf 5713), (135, leaf 5714), (136, leaf 5715), (144, leaf 5716), (160,
    leaf 5717), (192, leaf 5718)],
  branch [(0, leaf 5719), (1, leaf 5720)],
  branch [(0, leaf 5721), (1, leaf 5722)],
  branch [(0, leaf 5723), (1, leaf 5724)],
  branch [(0, leaf 5725), (1, leaf 5726)],
  branch [(0, leaf 5727), (1, leaf 5728)],
  branch [(0, leaf 5719), (1, leaf 5720)],
  branch [(0, leaf 5721), (1, leaf 5722)],
  branch [(0, leaf 5723), (1, leaf 5724)],
  branch [(0, leaf 5719), (1, leaf 5720)],
  branch [(0, leaf 5721), (1, leaf 5722)],
  branch [(0, leaf 5723), (1, leaf 5724)],
  branch [(0, leaf 5351), (1, leaf 5729)],
  branch [(0, leaf 5725), (1, leaf 5726)],
  branch [(0, leaf 5727), (1, leaf 5728)],
  branch [(0, leaf 5719), (1, leaf 5720)],
  branch [(0, leaf 5721), (1, leaf 5722)],
  branch [(0, leaf 5723), (1, leaf 5724)],
  branch [(0, leaf 5730), (128, leaf 5731), (129, leaf 5732), (131, leaf 5733), (135, leaf 5734)],
  branch [(0, leaf 5268), (1, leaf 5269), (3, leaf 5270)],
  branch [(0, leaf 5735), (1, leaf 5272), (3, leaf 5273), (7, leaf 5736), (15, leaf 5254)],
  branch [(0, leaf 5275), (1, leaf 5276)],
  branch [(0, leaf 5291), (1, leaf 5267)],
  branch [(0, leaf 5291), (1, leaf 5292)],
  branch [(0, leaf 5268), (1, leaf 5269), (3, leaf 5270)],
  branch [(0, leaf 5737), (1, leaf 5294), (3, leaf 5295), (7, leaf 5738), (15, leaf 5254)],
  branch [(0, leaf 5275), (1, leaf 5276)],
  branch [(0, leaf 5299), (1, leaf 5267)],
  branch [(0, leaf 5268), (1, leaf 5269), (3, leaf 5270)],
  branch [(0, leaf 5735), (1, leaf 5272), (3, leaf 5273), (7, leaf 5739), (15, leaf 5254)],
  branch [(0, leaf 5275), (1, leaf 5276)],
  branch [(0, leaf 5291), (1, leaf 5267)],
  branch [(0, leaf 5740), (1, leaf 5741), (2, leaf 5742), (3, leaf 5743), (5, leaf 5744), (7, leaf 5745),
    (15, leaf 5254)],
  branch [(0, leaf 5746), (1, leaf 5298), (2, leaf 5747), (3, leaf 5304), (7, leaf 5748), (15, leaf
    5287)],
  branch [(0, leaf 5749), (1, leaf 5750), (2, leaf 5742), (3, leaf 5751), (7, leaf 5752), (15, leaf
    5259)],
  branch [(0, leaf 5299), (1, leaf 5300)],
  branch [(0, leaf 5291), (1, leaf 5292)],
  branch [(0, leaf 5268), (1, leaf 5269), (3, leaf 5270)],
  branch [(0, leaf 5740), (1, leaf 5302), (2, leaf 5742), (3, leaf 5304), (7, leaf 5753), (23, leaf 5306),
    (55, leaf 5307), (119, leaf 5754), (247, branch [(0, leaf 2882), (1, leaf 2883)]), (255, leaf 5254)],
  branch [(0, leaf 5275), (1, leaf 5276)],
  branch [(0, leaf 5281), (2, leaf 5282)],
  branch [(0, leaf 5309), (128, branch [(0, leaf 2884), (1, leaf 2885)]), (129, leaf 5310), (130, leaf
    5311), (131, leaf 5312), (132, leaf 5313), (135, leaf 5314), (136, leaf 5315), (143, leaf 5316), (144,
    leaf 5317), (160, leaf 5318), (192, leaf 5319)],
  branch [(0, leaf 5337), (1, leaf 5338), (3, leaf 5339)],
  branch [(0, leaf 5320), (1, leaf 5340)],
  branch [(0, leaf 5325), (1, leaf 5341)],
  branch [(0, leaf 5328), (1, leaf 5336)],
  branch [(0, leaf 5342), (1, leaf 5324)],
  branch [(0, leaf 5348), (1, leaf 5349)],
  branch [(0, leaf 5337), (1, leaf 5338), (3, leaf 5339)],
  branch [(0, leaf 5320), (1, leaf 5340)],
  branch [(0, leaf 5325), (1, leaf 5341)],
  branch [(0, leaf 5328), (1, leaf 5336)],
  branch [(0, leaf 5350), (1, leaf 5324)],
  branch [(0, leaf 5337), (1, leaf 5338), (3, leaf 5339)],
  branch [(0, leaf 5320), (1, leaf 5340)],
  branch [(0, leaf 5325), (1, leaf 5341)],
  branch [(0, leaf 5328), (1, leaf 5336)],
  branch [(0, leaf 5342), (1, leaf 5324)],
  branch [(0, leaf 5320), (1, leaf 5321), (3, leaf 5322)],
  branch [(0, leaf 5325), (1, leaf 5326), (3, leaf 5327)],
  branch [(0, leaf 5328), (1, leaf 5343), (3, leaf 5330)],
  branch [(0, leaf 5325), (1, leaf 5341)],
  branch [(0, leaf 5328), (1, leaf 5336)],
  branch [(0, leaf 5320), (1, leaf 5324)],
  branch [(0, leaf 5331), (1, leaf 5336)],
  branch [(0, leaf 5347), (1, leaf 5324)],
  branch [(0, leaf 5328), (1, leaf 5324)],
  branch [(0, leaf 5351), (1, leaf 5352)],
  branch [(0, leaf 5348), (1, leaf 5349)],
  branch [(0, leaf 5337), (1, leaf 5338), (3, leaf 5339)],
  branch [(0, leaf 5320), (1, leaf 5340)],
  branch [(0, leaf 5325), (1, leaf 5341)],
  branch [(0, leaf 5328), (1, leaf 5336)],
  branch [(0, leaf 5345), (2, leaf 5335)],
  branch [(0, leaf 5353), (128, leaf 5354), (129, leaf 5355), (131, leaf 5755)],
  branch [(0, leaf 5756), (1, leaf 5374), (3, leaf 5375)],
  branch [(0, leaf 5362), (1, leaf 5376)],
  branch [(0, leaf 5377), (1, leaf 5378)],
  branch [(0, leaf 5381), (1, leaf 5382)],
  branch [(0, leaf 5757), (1, leaf 5374), (3, leaf 5375)],
  branch [(0, leaf 5362), (1, leaf 5376)],
  branch [(0, leaf 5377), (1, leaf 5378)],
  branch [(0, leaf 5756), (1, leaf 5374), (3, leaf 5375)],
  branch [(0, leaf 5362), (1, leaf 5376)],
  branch [(0, leaf 5377), (1, leaf 5378)],
  branch [(0, leaf 5362), (1, leaf 5363), (3, leaf 5364)],
  branch [(0, leaf 5377), (1, leaf 5379), (3, leaf 5380)],
  branch [(0, leaf 5758), (1, leaf 5366), (3, leaf 5367)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 4 8 (catalog8 i) (roots.getD (i - 2176) (leaf 0))

private theorem checked2176_2180 (i : Nat) (hl : 2176 ≤ i) (hh : i < 2180) :
    checkRoot i = true :=
  checkBlock_sound (start := 2176) (count := 4) rfl i hl hh
private theorem checked2180_2184 (i : Nat) (hl : 2180 ≤ i) (hh : i < 2184) :
    checkRoot i = true :=
  checkBlock_sound (start := 2180) (count := 4) rfl i hl hh
private theorem checked2176_2184 (i : Nat) (hl : 2176 ≤ i) (hh : i < 2184) :
    checkRoot i = true :=
  replay_split checked2176_2180 checked2180_2184 i hl hh
private theorem checked2184_2188 (i : Nat) (hl : 2184 ≤ i) (hh : i < 2188) :
    checkRoot i = true :=
  checkBlock_sound (start := 2184) (count := 4) rfl i hl hh
private theorem checked2188_2192 (i : Nat) (hl : 2188 ≤ i) (hh : i < 2192) :
    checkRoot i = true :=
  checkBlock_sound (start := 2188) (count := 4) rfl i hl hh
private theorem checked2184_2192 (i : Nat) (hl : 2184 ≤ i) (hh : i < 2192) :
    checkRoot i = true :=
  replay_split checked2184_2188 checked2188_2192 i hl hh
private theorem checked2176_2192 (i : Nat) (hl : 2176 ≤ i) (hh : i < 2192) :
    checkRoot i = true :=
  replay_split checked2176_2184 checked2184_2192 i hl hh
private theorem checked2192_2196 (i : Nat) (hl : 2192 ≤ i) (hh : i < 2196) :
    checkRoot i = true :=
  checkBlock_sound (start := 2192) (count := 4) rfl i hl hh
private theorem checked2196_2200 (i : Nat) (hl : 2196 ≤ i) (hh : i < 2200) :
    checkRoot i = true :=
  checkBlock_sound (start := 2196) (count := 4) rfl i hl hh
private theorem checked2192_2200 (i : Nat) (hl : 2192 ≤ i) (hh : i < 2200) :
    checkRoot i = true :=
  replay_split checked2192_2196 checked2196_2200 i hl hh
private theorem checked2200_2204 (i : Nat) (hl : 2200 ≤ i) (hh : i < 2204) :
    checkRoot i = true :=
  checkBlock_sound (start := 2200) (count := 4) rfl i hl hh
private theorem checked2204_2208 (i : Nat) (hl : 2204 ≤ i) (hh : i < 2208) :
    checkRoot i = true :=
  checkBlock_sound (start := 2204) (count := 4) rfl i hl hh
private theorem checked2200_2208 (i : Nat) (hl : 2200 ≤ i) (hh : i < 2208) :
    checkRoot i = true :=
  replay_split checked2200_2204 checked2204_2208 i hl hh
private theorem checked2192_2208 (i : Nat) (hl : 2192 ≤ i) (hh : i < 2208) :
    checkRoot i = true :=
  replay_split checked2192_2200 checked2200_2208 i hl hh
private theorem checked2176_2208 (i : Nat) (hl : 2176 ≤ i) (hh : i < 2208) :
    checkRoot i = true :=
  replay_split checked2176_2192 checked2192_2208 i hl hh
private theorem checked2208_2212 (i : Nat) (hl : 2208 ≤ i) (hh : i < 2212) :
    checkRoot i = true :=
  checkBlock_sound (start := 2208) (count := 4) rfl i hl hh
private theorem checked2212_2216 (i : Nat) (hl : 2212 ≤ i) (hh : i < 2216) :
    checkRoot i = true :=
  checkBlock_sound (start := 2212) (count := 4) rfl i hl hh
private theorem checked2208_2216 (i : Nat) (hl : 2208 ≤ i) (hh : i < 2216) :
    checkRoot i = true :=
  replay_split checked2208_2212 checked2212_2216 i hl hh
private theorem checked2216_2220 (i : Nat) (hl : 2216 ≤ i) (hh : i < 2220) :
    checkRoot i = true :=
  checkBlock_sound (start := 2216) (count := 4) rfl i hl hh
private theorem checked2220_2224 (i : Nat) (hl : 2220 ≤ i) (hh : i < 2224) :
    checkRoot i = true :=
  checkBlock_sound (start := 2220) (count := 4) rfl i hl hh
private theorem checked2216_2224 (i : Nat) (hl : 2216 ≤ i) (hh : i < 2224) :
    checkRoot i = true :=
  replay_split checked2216_2220 checked2220_2224 i hl hh
private theorem checked2208_2224 (i : Nat) (hl : 2208 ≤ i) (hh : i < 2224) :
    checkRoot i = true :=
  replay_split checked2208_2216 checked2216_2224 i hl hh
private theorem checked2224_2228 (i : Nat) (hl : 2224 ≤ i) (hh : i < 2228) :
    checkRoot i = true :=
  checkBlock_sound (start := 2224) (count := 4) rfl i hl hh
private theorem checked2228_2232 (i : Nat) (hl : 2228 ≤ i) (hh : i < 2232) :
    checkRoot i = true :=
  checkBlock_sound (start := 2228) (count := 4) rfl i hl hh
private theorem checked2224_2232 (i : Nat) (hl : 2224 ≤ i) (hh : i < 2232) :
    checkRoot i = true :=
  replay_split checked2224_2228 checked2228_2232 i hl hh
private theorem checked2232_2236 (i : Nat) (hl : 2232 ≤ i) (hh : i < 2236) :
    checkRoot i = true :=
  checkBlock_sound (start := 2232) (count := 4) rfl i hl hh
private theorem checked2236_2240 (i : Nat) (hl : 2236 ≤ i) (hh : i < 2240) :
    checkRoot i = true :=
  checkBlock_sound (start := 2236) (count := 4) rfl i hl hh
private theorem checked2232_2240 (i : Nat) (hl : 2232 ≤ i) (hh : i < 2240) :
    checkRoot i = true :=
  replay_split checked2232_2236 checked2236_2240 i hl hh
private theorem checked2224_2240 (i : Nat) (hl : 2224 ≤ i) (hh : i < 2240) :
    checkRoot i = true :=
  replay_split checked2224_2232 checked2232_2240 i hl hh
private theorem checked2208_2240 (i : Nat) (hl : 2208 ≤ i) (hh : i < 2240) :
    checkRoot i = true :=
  replay_split checked2208_2224 checked2224_2240 i hl hh
private theorem checked2176_2240 (i : Nat) (hl : 2176 ≤ i) (hh : i < 2240) :
    checkRoot i = true :=
  replay_split checked2176_2208 checked2208_2240 i hl hh
private theorem checked2240_2244 (i : Nat) (hl : 2240 ≤ i) (hh : i < 2244) :
    checkRoot i = true :=
  checkBlock_sound (start := 2240) (count := 4) rfl i hl hh
private theorem checked2244_2248 (i : Nat) (hl : 2244 ≤ i) (hh : i < 2248) :
    checkRoot i = true :=
  checkBlock_sound (start := 2244) (count := 4) rfl i hl hh
private theorem checked2240_2248 (i : Nat) (hl : 2240 ≤ i) (hh : i < 2248) :
    checkRoot i = true :=
  replay_split checked2240_2244 checked2244_2248 i hl hh
private theorem checked2248_2252 (i : Nat) (hl : 2248 ≤ i) (hh : i < 2252) :
    checkRoot i = true :=
  checkBlock_sound (start := 2248) (count := 4) rfl i hl hh
private theorem checked2252_2256 (i : Nat) (hl : 2252 ≤ i) (hh : i < 2256) :
    checkRoot i = true :=
  checkBlock_sound (start := 2252) (count := 4) rfl i hl hh
private theorem checked2248_2256 (i : Nat) (hl : 2248 ≤ i) (hh : i < 2256) :
    checkRoot i = true :=
  replay_split checked2248_2252 checked2252_2256 i hl hh
private theorem checked2240_2256 (i : Nat) (hl : 2240 ≤ i) (hh : i < 2256) :
    checkRoot i = true :=
  replay_split checked2240_2248 checked2248_2256 i hl hh
private theorem checked2256_2260 (i : Nat) (hl : 2256 ≤ i) (hh : i < 2260) :
    checkRoot i = true :=
  checkBlock_sound (start := 2256) (count := 4) rfl i hl hh
private theorem checked2260_2264 (i : Nat) (hl : 2260 ≤ i) (hh : i < 2264) :
    checkRoot i = true :=
  checkBlock_sound (start := 2260) (count := 4) rfl i hl hh
private theorem checked2256_2264 (i : Nat) (hl : 2256 ≤ i) (hh : i < 2264) :
    checkRoot i = true :=
  replay_split checked2256_2260 checked2260_2264 i hl hh
private theorem checked2264_2268 (i : Nat) (hl : 2264 ≤ i) (hh : i < 2268) :
    checkRoot i = true :=
  checkBlock_sound (start := 2264) (count := 4) rfl i hl hh
private theorem checked2268_2272 (i : Nat) (hl : 2268 ≤ i) (hh : i < 2272) :
    checkRoot i = true :=
  checkBlock_sound (start := 2268) (count := 4) rfl i hl hh
private theorem checked2264_2272 (i : Nat) (hl : 2264 ≤ i) (hh : i < 2272) :
    checkRoot i = true :=
  replay_split checked2264_2268 checked2268_2272 i hl hh
private theorem checked2256_2272 (i : Nat) (hl : 2256 ≤ i) (hh : i < 2272) :
    checkRoot i = true :=
  replay_split checked2256_2264 checked2264_2272 i hl hh
private theorem checked2240_2272 (i : Nat) (hl : 2240 ≤ i) (hh : i < 2272) :
    checkRoot i = true :=
  replay_split checked2240_2256 checked2256_2272 i hl hh
private theorem checked2272_2276 (i : Nat) (hl : 2272 ≤ i) (hh : i < 2276) :
    checkRoot i = true :=
  checkBlock_sound (start := 2272) (count := 4) rfl i hl hh
private theorem checked2276_2280 (i : Nat) (hl : 2276 ≤ i) (hh : i < 2280) :
    checkRoot i = true :=
  checkBlock_sound (start := 2276) (count := 4) rfl i hl hh
private theorem checked2272_2280 (i : Nat) (hl : 2272 ≤ i) (hh : i < 2280) :
    checkRoot i = true :=
  replay_split checked2272_2276 checked2276_2280 i hl hh
private theorem checked2280_2284 (i : Nat) (hl : 2280 ≤ i) (hh : i < 2284) :
    checkRoot i = true :=
  checkBlock_sound (start := 2280) (count := 4) rfl i hl hh
private theorem checked2284_2288 (i : Nat) (hl : 2284 ≤ i) (hh : i < 2288) :
    checkRoot i = true :=
  checkBlock_sound (start := 2284) (count := 4) rfl i hl hh
private theorem checked2280_2288 (i : Nat) (hl : 2280 ≤ i) (hh : i < 2288) :
    checkRoot i = true :=
  replay_split checked2280_2284 checked2284_2288 i hl hh
private theorem checked2272_2288 (i : Nat) (hl : 2272 ≤ i) (hh : i < 2288) :
    checkRoot i = true :=
  replay_split checked2272_2280 checked2280_2288 i hl hh
private theorem checked2288_2292 (i : Nat) (hl : 2288 ≤ i) (hh : i < 2292) :
    checkRoot i = true :=
  checkBlock_sound (start := 2288) (count := 4) rfl i hl hh
private theorem checked2292_2296 (i : Nat) (hl : 2292 ≤ i) (hh : i < 2296) :
    checkRoot i = true :=
  checkBlock_sound (start := 2292) (count := 4) rfl i hl hh
private theorem checked2288_2296 (i : Nat) (hl : 2288 ≤ i) (hh : i < 2296) :
    checkRoot i = true :=
  replay_split checked2288_2292 checked2292_2296 i hl hh
private theorem checked2296_2300 (i : Nat) (hl : 2296 ≤ i) (hh : i < 2300) :
    checkRoot i = true :=
  checkBlock_sound (start := 2296) (count := 4) rfl i hl hh
private theorem checked2300_2304 (i : Nat) (hl : 2300 ≤ i) (hh : i < 2304) :
    checkRoot i = true :=
  checkBlock_sound (start := 2300) (count := 4) rfl i hl hh
private theorem checked2296_2304 (i : Nat) (hl : 2296 ≤ i) (hh : i < 2304) :
    checkRoot i = true :=
  replay_split checked2296_2300 checked2300_2304 i hl hh
private theorem checked2288_2304 (i : Nat) (hl : 2288 ≤ i) (hh : i < 2304) :
    checkRoot i = true :=
  replay_split checked2288_2296 checked2296_2304 i hl hh
private theorem checked2272_2304 (i : Nat) (hl : 2272 ≤ i) (hh : i < 2304) :
    checkRoot i = true :=
  replay_split checked2272_2288 checked2288_2304 i hl hh
private theorem checked2240_2304 (i : Nat) (hl : 2240 ≤ i) (hh : i < 2304) :
    checkRoot i = true :=
  replay_split checked2240_2272 checked2272_2304 i hl hh
private theorem checked2176_2304 (i : Nat) (hl : 2176 ≤ i) (hh : i < 2304) :
    checkRoot i = true :=
  replay_split checked2176_2240 checked2240_2304 i hl hh

theorem covered (i : Nat) (hl : 2176 ≤ i)
    (hh : i < 2304) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns_checked (YoshidaTen.catalog_bound i) (checked2176_2304 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots2176
