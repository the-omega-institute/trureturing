/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block2/Roots5120
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block2/Roots5120.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Data

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots5120

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 6206), (1, leaf 6207)],
  branch [(0, leaf 6208), (1, leaf 6209)],
  branch [(0, leaf 6167), (1, leaf 6205)],
  branch [(0, leaf 6208), (1, leaf 6210)],
  branch [(0, leaf 6211), (1, leaf 6212)],
  branch [(0, leaf 6213), (1, leaf 6214)],
  branch [(0, leaf 6167), (1, leaf 6205)],
  branch [(0, leaf 6215), (1, leaf 6212)],
  branch [(0, leaf 6167), (1, leaf 6205)],
  branch [(0, leaf 6167), (1, leaf 6205)],
  branch [(0, leaf 6167), (1, leaf 6205)],
  branch [(0, leaf 6167), (1, leaf 6205)],
  branch [(0, leaf 6216), (1, leaf 6217)],
  branch [(0, leaf 6218), (1, leaf 6219)],
  branch [(0, leaf 6206), (1, leaf 6207)],
  branch [(0, leaf 6208), (1, leaf 6209)],
  branch [(0, leaf 6220), (1, leaf 6212)],
  branch [(0, leaf 6167), (1, leaf 6205)],
  branch [(0, leaf 6206), (1, leaf 6207)],
  branch [(0, leaf 6208), (1, leaf 6210)],
  branch [(0, leaf 6211), (1, leaf 6212)],
  branch [(0, leaf 6213), (1, leaf 6214)],
  branch [(0, leaf 6167), (1, leaf 6205)],
  branch [(0, leaf 6221), (1, leaf 6222)],
  branch [(0, leaf 6206), (1, leaf 6207)],
  branch [(0, leaf 6223), (1, leaf 6224)],
  branch [(0, leaf 6225), (1, leaf 6226)],
  branch [(0, leaf 6227), (1, leaf 6228)],
  branch [(0, leaf 6225), (1, leaf 6226)],
  branch [(0, leaf 6225), (1, leaf 6226)],
  branch [(0, leaf 6227), (1, leaf 6228)],
  branch [(0, leaf 6229), (1, leaf 6228)],
  branch [(0, leaf 6229), (1, leaf 6228)],
  branch [(0, leaf 6230), (1, leaf 6231)],
  branch [(0, leaf 6232), (1, leaf 6233)],
  branch [(0, leaf 6225), (1, leaf 6226)],
  branch [(0, leaf 6234), (1, leaf 6228)],
  branch [(0, leaf 6223), (1, leaf 6224)],
  branch [(0, leaf 6225), (1, leaf 6226)],
  branch [(0, leaf 6235), (1, leaf 6236)],
  branch [(0, leaf 6227), (1, leaf 6228)],
  branch [(0, leaf 6225), (1, leaf 6226)],
  branch [(0, leaf 6237), (1, leaf 6228)],
  branch [(0, leaf 6229), (1, leaf 6228)],
  branch [(0, leaf 6223), (1, leaf 6224)],
  branch [(0, leaf 6225), (1, leaf 6226)],
  branch [(0, leaf 6235), (1, leaf 6236)],
  branch [(0, leaf 6227), (1, leaf 6228)],
  branch [(0, leaf 6225), (1, leaf 6226)],
  branch [(0, leaf 6235), (1, leaf 6238)],
  branch [(0, leaf 6227), (1, leaf 6228)],
  branch [(0, leaf 6235), (1, leaf 6236)],
  branch [(0, leaf 6229), (1, leaf 6228)],
  branch [(0, leaf 6239), (1, leaf 6240)],
  branch [(0, leaf 6241), (1, leaf 6242)],
  branch [(0, leaf 6230), (1, leaf 6231)],
  branch [(0, leaf 6232), (1, leaf 6233)],
  branch [(0, leaf 6225), (1, leaf 6226)],
  branch [(0, leaf 6234), (1, leaf 6228)],
  branch [(0, leaf 6230), (1, leaf 6231)],
  branch [(0, leaf 6223), (1, leaf 6224)],
  branch [(0, leaf 6225), (1, leaf 6226)],
  branch [(0, leaf 6235), (1, leaf 6236)],
  branch [(0, leaf 6227), (1, leaf 6228)],
  branch [(0, leaf 6243), (1, leaf 6244)],
  branch [(0, leaf 6230), (1, leaf 6231)],
  branch [(0, leaf 6206), (1, leaf 6245)],
  branch [(0, leaf 6246), (1, leaf 6247)],
  branch [(0, leaf 6171), (1, leaf 6248)],
  branch [(0, leaf 6249), (1, leaf 6250)],
  branch [(0, leaf 6167), (1, leaf 6251)],
  branch [(0, leaf 6246), (1, leaf 6247)],
  branch [(0, leaf 6171), (1, leaf 6252)],
  branch [(0, leaf 6249), (1, leaf 6250)],
  branch [(0, leaf 6253), (1, leaf 6254)],
  branch [(0, leaf 6206), (1, leaf 6245)],
  branch [(0, leaf 6246), (1, leaf 6247)],
  branch [(0, leaf 6249), (1, leaf 6250)],
  branch [(0, leaf 6206), (1, leaf 6245)],
  branch [(0, leaf 6246), (1, leaf 6247)],
  branch [(0, leaf 6171), (1, leaf 6248)],
  branch [(0, leaf 6249), (1, leaf 6250)],
  branch [(0, leaf 6167), (1, leaf 6251)],
  branch [(0, leaf 6255), (1, leaf 6254)],
  branch [(0, leaf 6253), (1, leaf 6254)],
  branch [(0, leaf 6256), (1, leaf 6257)],
  branch [(0, leaf 6258), (1, leaf 6259)],
  branch [(0, leaf 6260), (1, leaf 6138)],
  branch [(0, leaf 6261), (1, leaf 6262)],
  branch [(0, leaf 6263), (1, leaf 6264)],
  branch [(0, leaf 6265), (1, leaf 6266)],
  branch [(0, leaf 6267), (1, leaf 6268)],
  branch [(0, leaf 6256), (1, leaf 6257)],
  branch [(0, leaf 6263), (1, leaf 6264)],
  branch [(0, leaf 6256), (1, leaf 6257)],
  branch [(0, leaf 6265), (1, leaf 6266)],
  branch [(0, leaf 6267), (1, leaf 6268)],
  branch [(0, leaf 6258), (1, leaf 6259)],
  branch [(0, leaf 6269), (1, leaf 6138)],
  branch [(0, leaf 6263), (1, leaf 6264)],
  branch [(0, leaf 6256), (1, leaf 6257)],
  branch [(0, leaf 6270), (1, leaf 6271)],
  branch [(0, leaf 6270), (1, leaf 6271)],
  branch [(0, leaf 6270), (1, leaf 6271)],
  branch [(0, leaf 6157), (1, leaf 6272)],
  branch [(0, leaf 6159), (1, leaf 6273)],
  branch [(0, leaf 6274), (1, leaf 6275)],
  branch [(0, leaf 6146), (1, leaf 6276)],
  branch [(0, leaf 6270), (1, leaf 6271)],
  branch [(0, leaf 6159), (1, leaf 6273)],
  branch [(0, leaf 6274), (1, leaf 6275)],
  branch [(0, leaf 6146), (1, leaf 6276)],
  branch [(0, leaf 6277), (1, leaf 6278)],
  branch [(0, leaf 6270), (1, leaf 6271)],
  branch [(0, leaf 6161), (1, leaf 6244)],
  branch [(0, leaf 6159), (1, leaf 6273)],
  branch [(0, leaf 6167), (1, leaf 6168)],
  branch [(0, leaf 6167), (1, leaf 6168)],
  branch [(0, leaf 6279), (1, leaf 6280)],
  branch [(0, leaf 6177), (1, leaf 6280)],
  branch [(0, leaf 6169), (1, leaf 6281)],
  branch [(0, leaf 6282), (1, leaf 6283)],
  branch [(0, leaf 6167), (1, leaf 6168)],
  branch [(0, leaf 6169), (1, leaf 6281)],
  branch [(0, leaf 6167), (1, leaf 6168)],
  branch [(0, leaf 6284), (1, leaf 6280)],
  branch [(0, leaf 6200), (1, leaf 6285)],
  branch [(0, leaf 6286), (1, leaf 6287)]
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

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 5120 ≤ i)
    (hh : i < 5248) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked5120_5248 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots5120
