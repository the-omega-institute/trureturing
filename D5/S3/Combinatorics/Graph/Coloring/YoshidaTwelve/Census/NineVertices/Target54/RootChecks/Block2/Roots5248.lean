/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block2/Roots5248
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block2/Roots5248.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Data

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots5248

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 6196), (1, leaf 6288)],
  branch [(0, leaf 6289), (1, leaf 6290)],
  branch [(0, leaf 6286), (1, leaf 6287)],
  branch [(0, leaf 6291), (1, leaf 6292)],
  branch [(0, leaf 6196), (1, leaf 6288)],
  branch [(0, leaf 6293), (1, leaf 6285)],
  branch [(0, leaf 6200), (1, leaf 6285)],
  branch [(0, leaf 6286), (1, leaf 6287)],
  branch [(0, leaf 6200), (1, leaf 6285)],
  branch [(0, leaf 6286), (1, leaf 6287)],
  branch [(0, leaf 6291), (1, leaf 6292)],
  branch [(0, leaf 6294), (1, leaf 6285)],
  branch [(0, leaf 6200), (1, leaf 6285)],
  branch [(0, leaf 6295), (128, leaf 6296)],
  branch [(0, leaf 6157), (1, leaf 6254)],
  branch [(0, leaf 6159), (1, leaf 6297)],
  branch [(0, leaf 6144), (1, leaf 6298)],
  branch [(0, leaf 6146), (1, leaf 6147)],
  branch [(0, leaf 6148), (1, leaf 6299)],
  branch [(0, leaf 6142), (1, leaf 6300)],
  branch [(0, leaf 6161), (1, leaf 6254)],
  branch [(0, leaf 6157), (1, leaf 6254)],
  branch [(0, leaf 6189), (1, leaf 6138)],
  branch [(0, leaf 6190), (1, leaf 6191)],
  branch [(0, leaf 6185), (1, leaf 6186)],
  branch [(0, leaf 6192), (1, leaf 6138)],
  branch [(0, leaf 6218), (1, leaf 6301)],
  branch [(0, leaf 6206), (1, leaf 6301)],
  branch [(0, leaf 6208), (1, leaf 6302)],
  branch [(0, leaf 6221), (1, leaf 6301)],
  branch [(0, leaf 6303), (1, leaf 6285)],
  branch [(0, leaf 6304), (1, leaf 6285)],
  branch [(0, leaf 6305), (1, leaf 6306)],
  branch [(0, leaf 6307), (1, leaf 6308)],
  branch [(0, leaf 6309), (1, leaf 6310)],
  branch [(0, leaf 6269), (1, leaf 6285)],
  branch [(0, leaf 6309), (1, leaf 6310)],
  branch [(0, leaf 6267), (1, leaf 6268)],
  branch [(0, leaf 6159), (1, leaf 6311)],
  branch [(0, leaf 6274), (1, leaf 6275)],
  branch [(0, leaf 6146), (1, leaf 6276)],
  branch [(0, leaf 6161), (1, leaf 6311)],
  branch [(0, leaf 6269), (1, leaf 6285)],
  branch [(0, leaf 6312), (1, leaf 6313), (3, leaf 6314)],
  branch [(0, leaf 6315), (1, leaf 6316)],
  branch [(0, leaf 6317), (1, leaf 6318)],
  branch [(0, leaf 6319), (1, leaf 6320)],
  branch [(0, leaf 6317), (1, leaf 6318)],
  branch [(0, leaf 6319), (1, leaf 6320)],
  branch [(0, leaf 6321), (1, leaf 6322)],
  branch [(0, leaf 6317), (1, leaf 6318)],
  branch [(0, leaf 6323), (1, leaf 6324)],
  branch [(0, leaf 6315), (1, leaf 6316)],
  branch [(0, leaf 6317), (1, leaf 6318)],
  branch [(0, leaf 6319), (1, leaf 6320)],
  branch [(0, leaf 6315), (1, leaf 6316)],
  branch [(0, leaf 6317), (1, leaf 6318)],
  branch [(0, leaf 6321), (1, leaf 6322)],
  branch [(0, leaf 6325), (1, leaf 6326)],
  branch [(0, leaf 6323), (1, leaf 6324)],
  branch [(0, leaf 6315), (1, leaf 6316)],
  branch [(0, leaf 6325), (1, leaf 6326)],
  branch [(0, leaf 6327), (1, leaf 6328)],
  branch [(0, leaf 6329), (1, leaf 6330), (3, leaf 6331), (7, leaf 6332)],
  branch [(0, leaf 6333), (1, leaf 6334), (3, leaf 6335)],
  branch [(0, leaf 6336), (1, leaf 6337)],
  branch [(0, leaf 6338), (1, leaf 6339), (3, leaf 6340), (7, leaf 6332)],
  branch [(0, leaf 6341), (1, leaf 6342)],
  branch [(0, leaf 6343), (1, leaf 6344)],
  branch [(0, leaf 6345), (1, leaf 6346)],
  branch [(0, leaf 6343), (1, leaf 6344)],
  branch [(0, leaf 6347), (1, leaf 6348), (3, leaf 6349), (7, leaf 6350)],
  branch [(0, leaf 6345), (1, leaf 6346)],
  branch [(0, leaf 6351), (1, leaf 6352)],
  branch [(0, leaf 6351), (1, leaf 6352)],
  branch [(0, leaf 6353), (1, leaf 6354), (3, leaf 6355), (7, leaf 6356)],
  branch [(0, leaf 6357), (1, leaf 6358)],
  branch [(0, leaf 6343), (1, leaf 6344)],
  branch [(0, leaf 6343), (1, leaf 6344)],
  branch [(0, leaf 6343), (1, leaf 6344)],
  branch [(0, leaf 6347), (1, leaf 6348), (3, leaf 6349), (7, leaf 6350)],
  branch [(0, leaf 6345), (1, leaf 6346)],
  branch [(0, leaf 6351), (1, leaf 6352)],
  branch [(0, leaf 6343), (1, leaf 6344)],
  branch [(0, leaf 6359), (1, leaf 6360)],
  branch [(0, leaf 6361), (1, leaf 6362)],
  branch [(0, leaf 6363), (1, leaf 6364)],
  branch [(0, leaf 6361), (1, leaf 6362)],
  branch [(0, leaf 6363), (1, leaf 6364)],
  branch [(0, leaf 6361), (1, leaf 6362)],
  branch [(0, leaf 6363), (1, leaf 6364)],
  branch [(0, leaf 6365), (1, leaf 6366)],
  branch [(0, leaf 6367), (1, leaf 6368)],
  branch [(0, leaf 6369), (1, leaf 6370)],
  branch [(0, leaf 6369), (1, leaf 6370)],
  branch [(0, leaf 6369), (1, leaf 6370)],
  branch [(0, leaf 6361), (1, leaf 6362)],
  branch [(0, leaf 6363), (1, leaf 6364)],
  branch [(0, leaf 6369), (1, leaf 6370)],
  branch [(0, leaf 6371), (1, leaf 6372), (3, leaf 6373), (7, leaf 6374)],
  branch [(0, leaf 6375), (1, leaf 6376)],
  branch [(0, leaf 6371), (1, leaf 6372), (3, leaf 6373), (7, leaf 6377)],
  branch [(0, leaf 6378), (1, leaf 6379), (3, leaf 6380), (7, leaf 6381)],
  branch [(0, leaf 6382), (1, leaf 6383)],
  branch [(0, leaf 6375), (1, leaf 6376)],
  branch [(0, leaf 6384), (1, leaf 6385)],
  branch [(0, leaf 6386), (1, leaf 6387)],
  branch [(0, leaf 6388), (1, leaf 6389)],
  branch [(0, leaf 6390), (1, leaf 6391)],
  branch [(0, leaf 6392), (1, leaf 6393)],
  branch [(0, leaf 6394), (1, leaf 6395)],
  branch [(0, leaf 6386), (1, leaf 6387)],
  branch [(0, leaf 6396), (1, leaf 6397)],
  branch [(0, leaf 6398), (1, leaf 6395)],
  branch [(0, leaf 6394), (1, leaf 6395)],
  branch [(0, leaf 6399), (1, leaf 6400)],
  branch [(0, leaf 6401), (1, leaf 6368)],
  branch [(0, leaf 6402), (1, leaf 6403)],
  branch [(0, leaf 6402), (1, leaf 6403)],
  branch [(0, leaf 6402), (1, leaf 6403)],
  branch [(0, leaf 6404), (1, leaf 6405)],
  branch [(0, leaf 6406), (1, leaf 6407)],
  branch [(0, leaf 6399), (1, leaf 6400)],
  branch [(0, leaf 6402), (1, leaf 6403)],
  branch [(0, leaf 6408), (1, leaf 6409)],
  branch [(0, leaf 6410), (1, leaf 6409)],
  branch [(0, leaf 6411), (1, leaf 6395)],
  branch [(0, leaf 6408), (1, leaf 6409)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 4 8 (catalog8 i) (roots.getD (i - 5248) (leaf 0))

private theorem checked5248_5252 (i : Nat) (hl : 5248 ≤ i) (hh : i < 5252) :
    checkRoot i = true :=
  checkBlock_sound (start := 5248) (count := 4) rfl i hl hh
private theorem checked5252_5256 (i : Nat) (hl : 5252 ≤ i) (hh : i < 5256) :
    checkRoot i = true :=
  checkBlock_sound (start := 5252) (count := 4) rfl i hl hh
private theorem checked5248_5256 (i : Nat) (hl : 5248 ≤ i) (hh : i < 5256) :
    checkRoot i = true :=
  replay_split checked5248_5252 checked5252_5256 i hl hh
private theorem checked5256_5260 (i : Nat) (hl : 5256 ≤ i) (hh : i < 5260) :
    checkRoot i = true :=
  checkBlock_sound (start := 5256) (count := 4) rfl i hl hh
private theorem checked5260_5264 (i : Nat) (hl : 5260 ≤ i) (hh : i < 5264) :
    checkRoot i = true :=
  checkBlock_sound (start := 5260) (count := 4) rfl i hl hh
private theorem checked5256_5264 (i : Nat) (hl : 5256 ≤ i) (hh : i < 5264) :
    checkRoot i = true :=
  replay_split checked5256_5260 checked5260_5264 i hl hh
private theorem checked5248_5264 (i : Nat) (hl : 5248 ≤ i) (hh : i < 5264) :
    checkRoot i = true :=
  replay_split checked5248_5256 checked5256_5264 i hl hh
private theorem checked5264_5268 (i : Nat) (hl : 5264 ≤ i) (hh : i < 5268) :
    checkRoot i = true :=
  checkBlock_sound (start := 5264) (count := 4) rfl i hl hh
private theorem checked5268_5272 (i : Nat) (hl : 5268 ≤ i) (hh : i < 5272) :
    checkRoot i = true :=
  checkBlock_sound (start := 5268) (count := 4) rfl i hl hh
private theorem checked5264_5272 (i : Nat) (hl : 5264 ≤ i) (hh : i < 5272) :
    checkRoot i = true :=
  replay_split checked5264_5268 checked5268_5272 i hl hh
private theorem checked5272_5276 (i : Nat) (hl : 5272 ≤ i) (hh : i < 5276) :
    checkRoot i = true :=
  checkBlock_sound (start := 5272) (count := 4) rfl i hl hh
private theorem checked5276_5280 (i : Nat) (hl : 5276 ≤ i) (hh : i < 5280) :
    checkRoot i = true :=
  checkBlock_sound (start := 5276) (count := 4) rfl i hl hh
private theorem checked5272_5280 (i : Nat) (hl : 5272 ≤ i) (hh : i < 5280) :
    checkRoot i = true :=
  replay_split checked5272_5276 checked5276_5280 i hl hh
private theorem checked5264_5280 (i : Nat) (hl : 5264 ≤ i) (hh : i < 5280) :
    checkRoot i = true :=
  replay_split checked5264_5272 checked5272_5280 i hl hh
private theorem checked5248_5280 (i : Nat) (hl : 5248 ≤ i) (hh : i < 5280) :
    checkRoot i = true :=
  replay_split checked5248_5264 checked5264_5280 i hl hh
private theorem checked5280_5284 (i : Nat) (hl : 5280 ≤ i) (hh : i < 5284) :
    checkRoot i = true :=
  checkBlock_sound (start := 5280) (count := 4) rfl i hl hh
private theorem checked5284_5288 (i : Nat) (hl : 5284 ≤ i) (hh : i < 5288) :
    checkRoot i = true :=
  checkBlock_sound (start := 5284) (count := 4) rfl i hl hh
private theorem checked5280_5288 (i : Nat) (hl : 5280 ≤ i) (hh : i < 5288) :
    checkRoot i = true :=
  replay_split checked5280_5284 checked5284_5288 i hl hh
private theorem checked5288_5292 (i : Nat) (hl : 5288 ≤ i) (hh : i < 5292) :
    checkRoot i = true :=
  checkBlock_sound (start := 5288) (count := 4) rfl i hl hh
private theorem checked5292_5296 (i : Nat) (hl : 5292 ≤ i) (hh : i < 5296) :
    checkRoot i = true :=
  checkBlock_sound (start := 5292) (count := 4) rfl i hl hh
private theorem checked5288_5296 (i : Nat) (hl : 5288 ≤ i) (hh : i < 5296) :
    checkRoot i = true :=
  replay_split checked5288_5292 checked5292_5296 i hl hh
private theorem checked5280_5296 (i : Nat) (hl : 5280 ≤ i) (hh : i < 5296) :
    checkRoot i = true :=
  replay_split checked5280_5288 checked5288_5296 i hl hh
private theorem checked5296_5300 (i : Nat) (hl : 5296 ≤ i) (hh : i < 5300) :
    checkRoot i = true :=
  checkBlock_sound (start := 5296) (count := 4) rfl i hl hh
private theorem checked5300_5304 (i : Nat) (hl : 5300 ≤ i) (hh : i < 5304) :
    checkRoot i = true :=
  checkBlock_sound (start := 5300) (count := 4) rfl i hl hh
private theorem checked5296_5304 (i : Nat) (hl : 5296 ≤ i) (hh : i < 5304) :
    checkRoot i = true :=
  replay_split checked5296_5300 checked5300_5304 i hl hh
private theorem checked5304_5308 (i : Nat) (hl : 5304 ≤ i) (hh : i < 5308) :
    checkRoot i = true :=
  checkBlock_sound (start := 5304) (count := 4) rfl i hl hh
private theorem checked5308_5312 (i : Nat) (hl : 5308 ≤ i) (hh : i < 5312) :
    checkRoot i = true :=
  checkBlock_sound (start := 5308) (count := 4) rfl i hl hh
private theorem checked5304_5312 (i : Nat) (hl : 5304 ≤ i) (hh : i < 5312) :
    checkRoot i = true :=
  replay_split checked5304_5308 checked5308_5312 i hl hh
private theorem checked5296_5312 (i : Nat) (hl : 5296 ≤ i) (hh : i < 5312) :
    checkRoot i = true :=
  replay_split checked5296_5304 checked5304_5312 i hl hh
private theorem checked5280_5312 (i : Nat) (hl : 5280 ≤ i) (hh : i < 5312) :
    checkRoot i = true :=
  replay_split checked5280_5296 checked5296_5312 i hl hh
private theorem checked5248_5312 (i : Nat) (hl : 5248 ≤ i) (hh : i < 5312) :
    checkRoot i = true :=
  replay_split checked5248_5280 checked5280_5312 i hl hh
private theorem checked5312_5316 (i : Nat) (hl : 5312 ≤ i) (hh : i < 5316) :
    checkRoot i = true :=
  checkBlock_sound (start := 5312) (count := 4) rfl i hl hh
private theorem checked5316_5320 (i : Nat) (hl : 5316 ≤ i) (hh : i < 5320) :
    checkRoot i = true :=
  checkBlock_sound (start := 5316) (count := 4) rfl i hl hh
private theorem checked5312_5320 (i : Nat) (hl : 5312 ≤ i) (hh : i < 5320) :
    checkRoot i = true :=
  replay_split checked5312_5316 checked5316_5320 i hl hh
private theorem checked5320_5324 (i : Nat) (hl : 5320 ≤ i) (hh : i < 5324) :
    checkRoot i = true :=
  checkBlock_sound (start := 5320) (count := 4) rfl i hl hh
private theorem checked5324_5328 (i : Nat) (hl : 5324 ≤ i) (hh : i < 5328) :
    checkRoot i = true :=
  checkBlock_sound (start := 5324) (count := 4) rfl i hl hh
private theorem checked5320_5328 (i : Nat) (hl : 5320 ≤ i) (hh : i < 5328) :
    checkRoot i = true :=
  replay_split checked5320_5324 checked5324_5328 i hl hh
private theorem checked5312_5328 (i : Nat) (hl : 5312 ≤ i) (hh : i < 5328) :
    checkRoot i = true :=
  replay_split checked5312_5320 checked5320_5328 i hl hh
private theorem checked5328_5332 (i : Nat) (hl : 5328 ≤ i) (hh : i < 5332) :
    checkRoot i = true :=
  checkBlock_sound (start := 5328) (count := 4) rfl i hl hh
private theorem checked5332_5336 (i : Nat) (hl : 5332 ≤ i) (hh : i < 5336) :
    checkRoot i = true :=
  checkBlock_sound (start := 5332) (count := 4) rfl i hl hh
private theorem checked5328_5336 (i : Nat) (hl : 5328 ≤ i) (hh : i < 5336) :
    checkRoot i = true :=
  replay_split checked5328_5332 checked5332_5336 i hl hh
private theorem checked5336_5340 (i : Nat) (hl : 5336 ≤ i) (hh : i < 5340) :
    checkRoot i = true :=
  checkBlock_sound (start := 5336) (count := 4) rfl i hl hh
private theorem checked5340_5344 (i : Nat) (hl : 5340 ≤ i) (hh : i < 5344) :
    checkRoot i = true :=
  checkBlock_sound (start := 5340) (count := 4) rfl i hl hh
private theorem checked5336_5344 (i : Nat) (hl : 5336 ≤ i) (hh : i < 5344) :
    checkRoot i = true :=
  replay_split checked5336_5340 checked5340_5344 i hl hh
private theorem checked5328_5344 (i : Nat) (hl : 5328 ≤ i) (hh : i < 5344) :
    checkRoot i = true :=
  replay_split checked5328_5336 checked5336_5344 i hl hh
private theorem checked5312_5344 (i : Nat) (hl : 5312 ≤ i) (hh : i < 5344) :
    checkRoot i = true :=
  replay_split checked5312_5328 checked5328_5344 i hl hh
private theorem checked5344_5348 (i : Nat) (hl : 5344 ≤ i) (hh : i < 5348) :
    checkRoot i = true :=
  checkBlock_sound (start := 5344) (count := 4) rfl i hl hh
private theorem checked5348_5352 (i : Nat) (hl : 5348 ≤ i) (hh : i < 5352) :
    checkRoot i = true :=
  checkBlock_sound (start := 5348) (count := 4) rfl i hl hh
private theorem checked5344_5352 (i : Nat) (hl : 5344 ≤ i) (hh : i < 5352) :
    checkRoot i = true :=
  replay_split checked5344_5348 checked5348_5352 i hl hh
private theorem checked5352_5356 (i : Nat) (hl : 5352 ≤ i) (hh : i < 5356) :
    checkRoot i = true :=
  checkBlock_sound (start := 5352) (count := 4) rfl i hl hh
private theorem checked5356_5360 (i : Nat) (hl : 5356 ≤ i) (hh : i < 5360) :
    checkRoot i = true :=
  checkBlock_sound (start := 5356) (count := 4) rfl i hl hh
private theorem checked5352_5360 (i : Nat) (hl : 5352 ≤ i) (hh : i < 5360) :
    checkRoot i = true :=
  replay_split checked5352_5356 checked5356_5360 i hl hh
private theorem checked5344_5360 (i : Nat) (hl : 5344 ≤ i) (hh : i < 5360) :
    checkRoot i = true :=
  replay_split checked5344_5352 checked5352_5360 i hl hh
private theorem checked5360_5364 (i : Nat) (hl : 5360 ≤ i) (hh : i < 5364) :
    checkRoot i = true :=
  checkBlock_sound (start := 5360) (count := 4) rfl i hl hh
private theorem checked5364_5368 (i : Nat) (hl : 5364 ≤ i) (hh : i < 5368) :
    checkRoot i = true :=
  checkBlock_sound (start := 5364) (count := 4) rfl i hl hh
private theorem checked5360_5368 (i : Nat) (hl : 5360 ≤ i) (hh : i < 5368) :
    checkRoot i = true :=
  replay_split checked5360_5364 checked5364_5368 i hl hh
private theorem checked5368_5372 (i : Nat) (hl : 5368 ≤ i) (hh : i < 5372) :
    checkRoot i = true :=
  checkBlock_sound (start := 5368) (count := 4) rfl i hl hh
private theorem checked5372_5376 (i : Nat) (hl : 5372 ≤ i) (hh : i < 5376) :
    checkRoot i = true :=
  checkBlock_sound (start := 5372) (count := 4) rfl i hl hh
private theorem checked5368_5376 (i : Nat) (hl : 5368 ≤ i) (hh : i < 5376) :
    checkRoot i = true :=
  replay_split checked5368_5372 checked5372_5376 i hl hh
private theorem checked5360_5376 (i : Nat) (hl : 5360 ≤ i) (hh : i < 5376) :
    checkRoot i = true :=
  replay_split checked5360_5368 checked5368_5376 i hl hh
private theorem checked5344_5376 (i : Nat) (hl : 5344 ≤ i) (hh : i < 5376) :
    checkRoot i = true :=
  replay_split checked5344_5360 checked5360_5376 i hl hh
private theorem checked5312_5376 (i : Nat) (hl : 5312 ≤ i) (hh : i < 5376) :
    checkRoot i = true :=
  replay_split checked5312_5344 checked5344_5376 i hl hh
private theorem checked5248_5376 (i : Nat) (hl : 5248 ≤ i) (hh : i < 5376) :
    checkRoot i = true :=
  replay_split checked5248_5312 checked5312_5376 i hl hh

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 5248 ≤ i)
    (hh : i < 5376) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked5248_5376 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots5248
