/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block2/Roots5120
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block2/Roots5120.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots5120

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 5226), (1, leaf 5265)],
  branch [(0, leaf 5218), (1, leaf 5266)],
  branch [(0, leaf 5263), (1, leaf 5264)],
  branch [(0, leaf 5218), (1, leaf 5266)],
  branch [(0, leaf 5220), (1, leaf 5267)],
  branch [(0, leaf 5222), (1, leaf 5268)],
  branch [(0, leaf 5263), (1, leaf 5264)],
  branch [(0, leaf 5220), (1, leaf 5267)],
  branch [(0, leaf 5263), (1, leaf 5264)],
  branch [(0, leaf 5263), (1, leaf 5264)],
  branch [(0, leaf 5263), (1, leaf 5264)],
  branch [(0, leaf 5263), (1, leaf 5264)],
  branch [(0, leaf 5269), (1, leaf 5270)],
  branch [(0, leaf 5224), (1, leaf 5271)],
  branch [(0, leaf 5226), (1, leaf 5265)],
  branch [(0, leaf 5218), (1, leaf 5266)],
  branch [(0, leaf 5220), (1, leaf 5267)],
  branch [(0, leaf 5263), (1, leaf 5264)],
  branch [(0, leaf 5226), (1, leaf 5265)],
  branch [(0, leaf 5218), (1, leaf 5266)],
  branch [(0, leaf 5220), (1, leaf 5267)],
  branch [(0, leaf 5222), (1, leaf 5268)],
  branch [(0, leaf 5263), (1, leaf 5264)],
  branch [(0, leaf 5228), (1, leaf 5272)],
  branch [(0, leaf 5226), (1, leaf 5265)],
  branch [(0, leaf 5273), (1, leaf 5274)],
  branch [(0, leaf 5275), (1, leaf 5276)],
  branch [(0, leaf 5277), (1, leaf 5278)],
  branch [(0, leaf 5275), (1, leaf 5276)],
  branch [(0, leaf 5275), (1, leaf 5276)],
  branch [(0, leaf 5277), (1, leaf 5278)],
  branch [(0, leaf 5277), (1, leaf 5278)],
  branch [(0, leaf 5277), (1, leaf 5278)],
  branch [(0, leaf 5279), (1, leaf 5280)],
  branch [(0, leaf 5273), (1, leaf 5274)],
  branch [(0, leaf 5275), (1, leaf 5276)],
  branch [(0, leaf 5277), (1, leaf 5278)],
  branch [(0, leaf 5273), (1, leaf 5274)],
  branch [(0, leaf 5275), (1, leaf 5276)],
  branch [(0, leaf 5281), (1, leaf 5282)],
  branch [(0, leaf 5277), (1, leaf 5278)],
  branch [(0, leaf 5275), (1, leaf 5276)],
  branch [(0, leaf 5277), (1, leaf 5278)],
  branch [(0, leaf 5277), (1, leaf 5278)],
  branch [(0, leaf 5273), (1, leaf 5274)],
  branch [(0, leaf 5275), (1, leaf 5276)],
  branch [(0, leaf 5281), (1, leaf 5282)],
  branch [(0, leaf 5277), (1, leaf 5278)],
  branch [(0, leaf 5275), (1, leaf 5276)],
  branch [(0, leaf 5281), (1, leaf 5283)],
  branch [(0, leaf 5277), (1, leaf 5278)],
  branch [(0, leaf 5281), (1, leaf 5282)],
  branch [(0, leaf 5277), (1, leaf 5278)],
  branch [(0, leaf 5284), (1, leaf 5285)],
  branch [(0, leaf 5286), (1, leaf 5287)],
  branch [(0, leaf 5279), (1, leaf 5280)],
  branch [(0, leaf 5273), (1, leaf 5274)],
  branch [(0, leaf 5275), (1, leaf 5276)],
  branch [(0, leaf 5277), (1, leaf 5278)],
  branch [(0, leaf 5279), (1, leaf 5280)],
  branch [(0, leaf 5273), (1, leaf 5274)],
  branch [(0, leaf 5275), (1, leaf 5276)],
  branch [(0, leaf 5281), (1, leaf 5282)],
  branch [(0, leaf 5277), (1, leaf 5278)],
  branch [(0, leaf 5288), (1, leaf 5287)],
  branch [(0, leaf 5279), (1, leaf 5280)],
  branch [(0, leaf 5226), (1, leaf 5289)],
  branch [(0, leaf 5218), (1, leaf 5290)],
  branch [(0, leaf 5220), (1, leaf 5291)],
  branch [(0, leaf 5222), (1, leaf 5292)],
  branch [(0, leaf 5293), (1, leaf 5294)],
  branch [(0, leaf 5218), (1, leaf 5290)],
  branch [(0, leaf 5220), (1, leaf 5295)],
  branch [(0, leaf 5222), (1, leaf 5292)],
  branch [(0, leaf 5224), (1, leaf 5296)],
  branch [(0, leaf 5226), (1, leaf 5289)],
  branch [(0, leaf 5218), (1, leaf 5290)],
  branch [(0, leaf 5222), (1, leaf 5292)],
  branch [(0, leaf 5226), (1, leaf 5289)],
  branch [(0, leaf 5218), (1, leaf 5290)],
  branch [(0, leaf 5220), (1, leaf 5291)],
  branch [(0, leaf 5222), (1, leaf 5292)],
  branch [(0, leaf 5293), (1, leaf 5294)],
  branch [(0, leaf 5228), (1, leaf 5297)],
  branch [(0, leaf 5224), (1, leaf 5296)],
  branch [(0, leaf 5298), (1, leaf 5299)],
  branch [(0, leaf 5300), (1, leaf 5301)],
  branch [(0, leaf 5302), (1, leaf 5259)],
  branch [(0, leaf 5303), (1, leaf 5304)],
  branch [(0, leaf 5305), (1, leaf 5306)],
  branch [(0, leaf 5307), (1, leaf 5308)],
  branch [(0, leaf 5309), (1, leaf 5310)],
  branch [(0, leaf 5298), (1, leaf 5299)],
  branch [(0, leaf 5305), (1, leaf 5306)],
  branch [(0, leaf 5298), (1, leaf 5299)],
  branch [(0, leaf 5307), (1, leaf 5308)],
  branch [(0, leaf 5309), (1, leaf 5310)],
  branch [(0, leaf 5300), (1, leaf 5301)],
  branch [(0, leaf 5210), (1, leaf 5259)],
  branch [(0, leaf 5305), (1, leaf 5306)],
  branch [(0, leaf 5298), (1, leaf 5299)],
  branch [(0, leaf 5191), (1, leaf 5311)],
  branch [(0, leaf 5191), (1, leaf 5311)],
  branch [(0, leaf 5191), (1, leaf 5311)],
  branch [(0, leaf 5206), (1, leaf 5287)],
  branch [(0, leaf 5208), (1, leaf 5312)],
  branch [(0, leaf 5193), (1, leaf 5313)],
  branch [(0, leaf 5195), (1, leaf 5314)],
  branch [(0, leaf 5191), (1, leaf 5311)],
  branch [(0, leaf 5208), (1, leaf 5312)],
  branch [(0, leaf 5193), (1, leaf 5313)],
  branch [(0, leaf 5195), (1, leaf 5314)],
  branch [(0, leaf 5197), (1, leaf 5198)],
  branch [(0, leaf 5191), (1, leaf 5311)],
  branch [(0, leaf 5210), (1, leaf 5287)],
  branch [(0, leaf 5208), (1, leaf 5312)],
  branch [(0, leaf 5216), (1, leaf 5217)],
  branch [(0, leaf 5216), (1, leaf 5217)],
  branch [(0, leaf 5224), (1, leaf 5315)],
  branch [(0, leaf 5226), (1, leaf 5315)],
  branch [(0, leaf 5218), (1, leaf 5315)],
  branch [(0, leaf 5220), (1, leaf 5221)],
  branch [(0, leaf 5216), (1, leaf 5217)],
  branch [(0, leaf 5218), (1, leaf 5315)],
  branch [(0, leaf 5216), (1, leaf 5217)],
  branch [(0, leaf 5228), (1, leaf 5315)],
  branch [(0, leaf 5256), (1, leaf 5316)],
  branch [(0, leaf 5246), (1, leaf 5316)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 4 8 (catalog8 i) (roots.getD (i - 5120) (leaf 0))

private theorem checked5120_5124 (i : Nat) (hl : 5120 ≤ i) (hh : i < 5124) :
    checkRoot i = true :=
  checkBlock_sound (start := 5120) (count := 4) rfl i hl hh
private theorem checked5124_5128 (i : Nat) (hl : 5124 ≤ i) (hh : i < 5128) :
    checkRoot i = true :=
  checkBlock_sound (start := 5124) (count := 4) rfl i hl hh
private theorem checked5120_5128 (i : Nat) (hl : 5120 ≤ i) (hh : i < 5128) :
    checkRoot i = true :=
  replay_split checked5120_5124 checked5124_5128 i hl hh
private theorem checked5128_5132 (i : Nat) (hl : 5128 ≤ i) (hh : i < 5132) :
    checkRoot i = true :=
  checkBlock_sound (start := 5128) (count := 4) rfl i hl hh
private theorem checked5132_5136 (i : Nat) (hl : 5132 ≤ i) (hh : i < 5136) :
    checkRoot i = true :=
  checkBlock_sound (start := 5132) (count := 4) rfl i hl hh
private theorem checked5128_5136 (i : Nat) (hl : 5128 ≤ i) (hh : i < 5136) :
    checkRoot i = true :=
  replay_split checked5128_5132 checked5132_5136 i hl hh
private theorem checked5120_5136 (i : Nat) (hl : 5120 ≤ i) (hh : i < 5136) :
    checkRoot i = true :=
  replay_split checked5120_5128 checked5128_5136 i hl hh
private theorem checked5136_5140 (i : Nat) (hl : 5136 ≤ i) (hh : i < 5140) :
    checkRoot i = true :=
  checkBlock_sound (start := 5136) (count := 4) rfl i hl hh
private theorem checked5140_5144 (i : Nat) (hl : 5140 ≤ i) (hh : i < 5144) :
    checkRoot i = true :=
  checkBlock_sound (start := 5140) (count := 4) rfl i hl hh
private theorem checked5136_5144 (i : Nat) (hl : 5136 ≤ i) (hh : i < 5144) :
    checkRoot i = true :=
  replay_split checked5136_5140 checked5140_5144 i hl hh
private theorem checked5144_5148 (i : Nat) (hl : 5144 ≤ i) (hh : i < 5148) :
    checkRoot i = true :=
  checkBlock_sound (start := 5144) (count := 4) rfl i hl hh
private theorem checked5148_5152 (i : Nat) (hl : 5148 ≤ i) (hh : i < 5152) :
    checkRoot i = true :=
  checkBlock_sound (start := 5148) (count := 4) rfl i hl hh
private theorem checked5144_5152 (i : Nat) (hl : 5144 ≤ i) (hh : i < 5152) :
    checkRoot i = true :=
  replay_split checked5144_5148 checked5148_5152 i hl hh
private theorem checked5136_5152 (i : Nat) (hl : 5136 ≤ i) (hh : i < 5152) :
    checkRoot i = true :=
  replay_split checked5136_5144 checked5144_5152 i hl hh
private theorem checked5120_5152 (i : Nat) (hl : 5120 ≤ i) (hh : i < 5152) :
    checkRoot i = true :=
  replay_split checked5120_5136 checked5136_5152 i hl hh
private theorem checked5152_5156 (i : Nat) (hl : 5152 ≤ i) (hh : i < 5156) :
    checkRoot i = true :=
  checkBlock_sound (start := 5152) (count := 4) rfl i hl hh
private theorem checked5156_5160 (i : Nat) (hl : 5156 ≤ i) (hh : i < 5160) :
    checkRoot i = true :=
  checkBlock_sound (start := 5156) (count := 4) rfl i hl hh
private theorem checked5152_5160 (i : Nat) (hl : 5152 ≤ i) (hh : i < 5160) :
    checkRoot i = true :=
  replay_split checked5152_5156 checked5156_5160 i hl hh
private theorem checked5160_5164 (i : Nat) (hl : 5160 ≤ i) (hh : i < 5164) :
    checkRoot i = true :=
  checkBlock_sound (start := 5160) (count := 4) rfl i hl hh
private theorem checked5164_5168 (i : Nat) (hl : 5164 ≤ i) (hh : i < 5168) :
    checkRoot i = true :=
  checkBlock_sound (start := 5164) (count := 4) rfl i hl hh
private theorem checked5160_5168 (i : Nat) (hl : 5160 ≤ i) (hh : i < 5168) :
    checkRoot i = true :=
  replay_split checked5160_5164 checked5164_5168 i hl hh
private theorem checked5152_5168 (i : Nat) (hl : 5152 ≤ i) (hh : i < 5168) :
    checkRoot i = true :=
  replay_split checked5152_5160 checked5160_5168 i hl hh
private theorem checked5168_5172 (i : Nat) (hl : 5168 ≤ i) (hh : i < 5172) :
    checkRoot i = true :=
  checkBlock_sound (start := 5168) (count := 4) rfl i hl hh
private theorem checked5172_5176 (i : Nat) (hl : 5172 ≤ i) (hh : i < 5176) :
    checkRoot i = true :=
  checkBlock_sound (start := 5172) (count := 4) rfl i hl hh
private theorem checked5168_5176 (i : Nat) (hl : 5168 ≤ i) (hh : i < 5176) :
    checkRoot i = true :=
  replay_split checked5168_5172 checked5172_5176 i hl hh
private theorem checked5176_5180 (i : Nat) (hl : 5176 ≤ i) (hh : i < 5180) :
    checkRoot i = true :=
  checkBlock_sound (start := 5176) (count := 4) rfl i hl hh
private theorem checked5180_5184 (i : Nat) (hl : 5180 ≤ i) (hh : i < 5184) :
    checkRoot i = true :=
  checkBlock_sound (start := 5180) (count := 4) rfl i hl hh
private theorem checked5176_5184 (i : Nat) (hl : 5176 ≤ i) (hh : i < 5184) :
    checkRoot i = true :=
  replay_split checked5176_5180 checked5180_5184 i hl hh
private theorem checked5168_5184 (i : Nat) (hl : 5168 ≤ i) (hh : i < 5184) :
    checkRoot i = true :=
  replay_split checked5168_5176 checked5176_5184 i hl hh
private theorem checked5152_5184 (i : Nat) (hl : 5152 ≤ i) (hh : i < 5184) :
    checkRoot i = true :=
  replay_split checked5152_5168 checked5168_5184 i hl hh
private theorem checked5120_5184 (i : Nat) (hl : 5120 ≤ i) (hh : i < 5184) :
    checkRoot i = true :=
  replay_split checked5120_5152 checked5152_5184 i hl hh
private theorem checked5184_5188 (i : Nat) (hl : 5184 ≤ i) (hh : i < 5188) :
    checkRoot i = true :=
  checkBlock_sound (start := 5184) (count := 4) rfl i hl hh
private theorem checked5188_5192 (i : Nat) (hl : 5188 ≤ i) (hh : i < 5192) :
    checkRoot i = true :=
  checkBlock_sound (start := 5188) (count := 4) rfl i hl hh
private theorem checked5184_5192 (i : Nat) (hl : 5184 ≤ i) (hh : i < 5192) :
    checkRoot i = true :=
  replay_split checked5184_5188 checked5188_5192 i hl hh
private theorem checked5192_5196 (i : Nat) (hl : 5192 ≤ i) (hh : i < 5196) :
    checkRoot i = true :=
  checkBlock_sound (start := 5192) (count := 4) rfl i hl hh
private theorem checked5196_5200 (i : Nat) (hl : 5196 ≤ i) (hh : i < 5200) :
    checkRoot i = true :=
  checkBlock_sound (start := 5196) (count := 4) rfl i hl hh
private theorem checked5192_5200 (i : Nat) (hl : 5192 ≤ i) (hh : i < 5200) :
    checkRoot i = true :=
  replay_split checked5192_5196 checked5196_5200 i hl hh
private theorem checked5184_5200 (i : Nat) (hl : 5184 ≤ i) (hh : i < 5200) :
    checkRoot i = true :=
  replay_split checked5184_5192 checked5192_5200 i hl hh
private theorem checked5200_5204 (i : Nat) (hl : 5200 ≤ i) (hh : i < 5204) :
    checkRoot i = true :=
  checkBlock_sound (start := 5200) (count := 4) rfl i hl hh
private theorem checked5204_5208 (i : Nat) (hl : 5204 ≤ i) (hh : i < 5208) :
    checkRoot i = true :=
  checkBlock_sound (start := 5204) (count := 4) rfl i hl hh
private theorem checked5200_5208 (i : Nat) (hl : 5200 ≤ i) (hh : i < 5208) :
    checkRoot i = true :=
  replay_split checked5200_5204 checked5204_5208 i hl hh
private theorem checked5208_5212 (i : Nat) (hl : 5208 ≤ i) (hh : i < 5212) :
    checkRoot i = true :=
  checkBlock_sound (start := 5208) (count := 4) rfl i hl hh
private theorem checked5212_5216 (i : Nat) (hl : 5212 ≤ i) (hh : i < 5216) :
    checkRoot i = true :=
  checkBlock_sound (start := 5212) (count := 4) rfl i hl hh
private theorem checked5208_5216 (i : Nat) (hl : 5208 ≤ i) (hh : i < 5216) :
    checkRoot i = true :=
  replay_split checked5208_5212 checked5212_5216 i hl hh
private theorem checked5200_5216 (i : Nat) (hl : 5200 ≤ i) (hh : i < 5216) :
    checkRoot i = true :=
  replay_split checked5200_5208 checked5208_5216 i hl hh
private theorem checked5184_5216 (i : Nat) (hl : 5184 ≤ i) (hh : i < 5216) :
    checkRoot i = true :=
  replay_split checked5184_5200 checked5200_5216 i hl hh
private theorem checked5216_5220 (i : Nat) (hl : 5216 ≤ i) (hh : i < 5220) :
    checkRoot i = true :=
  checkBlock_sound (start := 5216) (count := 4) rfl i hl hh
private theorem checked5220_5224 (i : Nat) (hl : 5220 ≤ i) (hh : i < 5224) :
    checkRoot i = true :=
  checkBlock_sound (start := 5220) (count := 4) rfl i hl hh
private theorem checked5216_5224 (i : Nat) (hl : 5216 ≤ i) (hh : i < 5224) :
    checkRoot i = true :=
  replay_split checked5216_5220 checked5220_5224 i hl hh
private theorem checked5224_5228 (i : Nat) (hl : 5224 ≤ i) (hh : i < 5228) :
    checkRoot i = true :=
  checkBlock_sound (start := 5224) (count := 4) rfl i hl hh
private theorem checked5228_5232 (i : Nat) (hl : 5228 ≤ i) (hh : i < 5232) :
    checkRoot i = true :=
  checkBlock_sound (start := 5228) (count := 4) rfl i hl hh
private theorem checked5224_5232 (i : Nat) (hl : 5224 ≤ i) (hh : i < 5232) :
    checkRoot i = true :=
  replay_split checked5224_5228 checked5228_5232 i hl hh
private theorem checked5216_5232 (i : Nat) (hl : 5216 ≤ i) (hh : i < 5232) :
    checkRoot i = true :=
  replay_split checked5216_5224 checked5224_5232 i hl hh
private theorem checked5232_5236 (i : Nat) (hl : 5232 ≤ i) (hh : i < 5236) :
    checkRoot i = true :=
  checkBlock_sound (start := 5232) (count := 4) rfl i hl hh
private theorem checked5236_5240 (i : Nat) (hl : 5236 ≤ i) (hh : i < 5240) :
    checkRoot i = true :=
  checkBlock_sound (start := 5236) (count := 4) rfl i hl hh
private theorem checked5232_5240 (i : Nat) (hl : 5232 ≤ i) (hh : i < 5240) :
    checkRoot i = true :=
  replay_split checked5232_5236 checked5236_5240 i hl hh
private theorem checked5240_5244 (i : Nat) (hl : 5240 ≤ i) (hh : i < 5244) :
    checkRoot i = true :=
  checkBlock_sound (start := 5240) (count := 4) rfl i hl hh
private theorem checked5244_5248 (i : Nat) (hl : 5244 ≤ i) (hh : i < 5248) :
    checkRoot i = true :=
  checkBlock_sound (start := 5244) (count := 4) rfl i hl hh
private theorem checked5240_5248 (i : Nat) (hl : 5240 ≤ i) (hh : i < 5248) :
    checkRoot i = true :=
  replay_split checked5240_5244 checked5244_5248 i hl hh
private theorem checked5232_5248 (i : Nat) (hl : 5232 ≤ i) (hh : i < 5248) :
    checkRoot i = true :=
  replay_split checked5232_5240 checked5240_5248 i hl hh
private theorem checked5216_5248 (i : Nat) (hl : 5216 ≤ i) (hh : i < 5248) :
    checkRoot i = true :=
  replay_split checked5216_5232 checked5232_5248 i hl hh
private theorem checked5184_5248 (i : Nat) (hl : 5184 ≤ i) (hh : i < 5248) :
    checkRoot i = true :=
  replay_split checked5184_5216 checked5216_5248 i hl hh
private theorem checked5120_5248 (i : Nat) (hl : 5120 ≤ i) (hh : i < 5248) :
    checkRoot i = true :=
  replay_split checked5120_5184 checked5184_5248 i hl hh

theorem covered (i : Nat) (hl : 5120 ≤ i)
    (hh : i < 5248) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns_checked (YoshidaTen.catalog_bound i) (checked5120_5248 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots5120
