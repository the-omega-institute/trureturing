/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block2/Roots5248
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block2/Roots5248.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots5248

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 5252), (1, leaf 5316)],
  branch [(0, leaf 5317), (1, leaf 5251)],
  branch [(0, leaf 5246), (1, leaf 5316)],
  branch [(0, leaf 5248), (1, leaf 5249)],
  branch [(0, leaf 5252), (1, leaf 5316)],
  branch [(0, leaf 5258), (1, leaf 5316)],
  branch [(0, leaf 5256), (1, leaf 5316)],
  branch [(0, leaf 5246), (1, leaf 5316)],
  branch [(0, leaf 5256), (1, leaf 5316)],
  branch [(0, leaf 5246), (1, leaf 5316)],
  branch [(0, leaf 5248), (1, leaf 5249)],
  branch [(0, leaf 5260), (1, leaf 5316)],
  branch [(0, leaf 5256), (1, leaf 5316)],
  branch [(0, leaf 5261), (128, leaf 5262), (129, leaf 5316)],
  branch [(0, leaf 5206), (1, leaf 5318)],
  branch [(0, leaf 5208), (1, leaf 5319)],
  branch [(0, leaf 5193), (1, leaf 5320)],
  branch [(0, leaf 5195), (1, leaf 5196)],
  branch [(0, leaf 5197), (1, leaf 5321)],
  branch [(0, leaf 5191), (1, leaf 5322)],
  branch [(0, leaf 5210), (1, leaf 5318)],
  branch [(0, leaf 5206), (1, leaf 5318)],
  branch [(0, leaf 5240), (1, leaf 5241)],
  branch [(0, leaf 5242), (1, leaf 5243)],
  branch [(0, leaf 5236), (1, leaf 5237)],
  branch [(0, leaf 5244), (1, leaf 5245)],
  branch [(0, leaf 5224), (1, leaf 5271)],
  branch [(0, leaf 5226), (1, leaf 5265)],
  branch [(0, leaf 5218), (1, leaf 5266)],
  branch [(0, leaf 5228), (1, leaf 5272)],
  branch [(0, leaf 5323), (1, leaf 5316)],
  branch [(0, leaf 5324), (1, leaf 5316)],
  branch [(0, leaf 5325), (1, leaf 5316)],
  branch [(0, leaf 5326), (1, leaf 5316)],
  branch [(0, leaf 5327), (1, leaf 5328)],
  branch [(0, leaf 5210), (1, leaf 5316)],
  branch [(0, leaf 5327), (1, leaf 5328)],
  branch [(0, leaf 5309), (1, leaf 5310)],
  branch [(0, leaf 5208), (1, leaf 5312)],
  branch [(0, leaf 5193), (1, leaf 5313)],
  branch [(0, leaf 5195), (1, leaf 5314)],
  branch [(0, leaf 5210), (1, leaf 5287)],
  branch [(0, leaf 5210), (1, leaf 5316)],
  branch [(0, leaf 5329), (1, leaf 5330)],
  branch [(0, leaf 5331), (1, leaf 5332)],
  branch [(0, leaf 5333), (1, leaf 5334)],
  branch [(0, leaf 5335), (1, leaf 5336)],
  branch [(0, leaf 5333), (1, leaf 5334)],
  branch [(0, leaf 5335), (1, leaf 5336)],
  branch [(0, leaf 5337), (1, leaf 5338)],
  branch [(0, leaf 5333), (1, leaf 5334)],
  branch [(0, leaf 5339), (1, leaf 5340)],
  branch [(0, leaf 5331), (1, leaf 5332)],
  branch [(0, leaf 5333), (1, leaf 5334)],
  branch [(0, leaf 5335), (1, leaf 5336)],
  branch [(0, leaf 5331), (1, leaf 5332)],
  branch [(0, leaf 5333), (1, leaf 5334)],
  branch [(0, leaf 5337), (1, leaf 5338)],
  branch [(0, leaf 5341), (1, leaf 5342)],
  branch [(0, leaf 5339), (1, leaf 5340)],
  branch [(0, leaf 5331), (1, leaf 5332)],
  branch [(0, leaf 5341), (1, leaf 5342)],
  branch [(0, leaf 5343), (1, leaf 5344)],
  branch [(0, leaf 5345), (1, leaf 5346), (3, leaf 5347), (7, leaf 5348)],
  branch [(0, leaf 5349), (1, leaf 5350)],
  branch [(0, leaf 5351), (1, leaf 5352)],
  branch [(0, leaf 5353), (1, leaf 5354), (3, leaf 5355), (7, leaf 5348)],
  branch [(0, leaf 5356), (1, leaf 5357)],
  branch [(0, leaf 5358), (1, leaf 5359)],
  branch [(0, leaf 5360), (1, leaf 5361)],
  branch [(0, leaf 5358), (1, leaf 5359)],
  branch [(0, leaf 5362), (1, leaf 5363), (3, leaf 5364), (7, leaf 5365)],
  branch [(0, leaf 5360), (1, leaf 5361)],
  branch [(0, leaf 5366), (1, leaf 5367)],
  branch [(0, leaf 5366), (1, leaf 5367)],
  branch [(0, leaf 5368), (1, leaf 5369), (3, leaf 5370), (7, leaf 5371)],
  branch [(0, leaf 5372), (1, leaf 5373)],
  branch [(0, leaf 5358), (1, leaf 5359)],
  branch [(0, leaf 5358), (1, leaf 5359)],
  branch [(0, leaf 5358), (1, leaf 5359)],
  branch [(0, leaf 5362), (1, leaf 5363), (3, leaf 5364), (7, leaf 5365)],
  branch [(0, leaf 5360), (1, leaf 5361)],
  branch [(0, leaf 5366), (1, leaf 5367)],
  branch [(0, leaf 5358), (1, leaf 5359)],
  branch [(0, leaf 5374), (1, leaf 5375)],
  branch [(0, leaf 5376), (1, leaf 5377)],
  branch [(0, leaf 5378), (1, leaf 5379)],
  branch [(0, leaf 5376), (1, leaf 5377)],
  branch [(0, leaf 5378), (1, leaf 5379)],
  branch [(0, leaf 5376), (1, leaf 5377)],
  branch [(0, leaf 5378), (1, leaf 5379)],
  branch [(0, leaf 5378), (1, leaf 5379)],
  branch [(0, leaf 5380), (1, leaf 5381)],
  branch [(0, leaf 5382), (1, leaf 5383)],
  branch [(0, leaf 5382), (1, leaf 5383)],
  branch [(0, leaf 5382), (1, leaf 5383)],
  branch [(0, leaf 5376), (1, leaf 5377)],
  branch [(0, leaf 5378), (1, leaf 5379)],
  branch [(0, leaf 5382), (1, leaf 5383)],
  branch [(0, leaf 5384), (1, leaf 5385), (3, leaf 5386), (7, leaf 5387)],
  branch [(0, leaf 5388), (1, leaf 5389)],
  branch [(0, leaf 5384), (1, leaf 5385), (3, leaf 5386), (7, leaf 5387)],
  branch [(0, leaf 5390), (1, leaf 5391), (3, leaf 5392), (7, leaf 5393)],
  branch [(0, leaf 5394), (1, leaf 5373)],
  branch [(0, leaf 5388), (1, leaf 5389)],
  branch [(0, leaf 5395), (1, leaf 5396)],
  branch [(0, leaf 5397), (1, leaf 5398)],
  branch [(0, leaf 5399), (1, leaf 5334)],
  branch [(0, leaf 5400), (1, leaf 5336)],
  branch [(0, leaf 5399), (1, leaf 5334)],
  branch [(0, leaf 5401), (1, leaf 5398)],
  branch [(0, leaf 5397), (1, leaf 5398)],
  branch [(0, leaf 5399), (1, leaf 5334)],
  branch [(0, leaf 5341), (1, leaf 5398)],
  branch [(0, leaf 5401), (1, leaf 5398)],
  branch [(0, leaf 5402), (1, leaf 5403)],
  branch [(0, leaf 5404), (1, leaf 5405)],
  branch [(0, leaf 5406), (1, leaf 5407)],
  branch [(0, leaf 5406), (1, leaf 5407)],
  branch [(0, leaf 5406), (1, leaf 5407)],
  branch [(0, leaf 5408), (1, leaf 5409)],
  branch [(0, leaf 5410), (1, leaf 5411)],
  branch [(0, leaf 5402), (1, leaf 5403)],
  branch [(0, leaf 5406), (1, leaf 5407)],
  branch [(0, leaf 5412), (1, leaf 5413)],
  branch [(0, leaf 5412), (1, leaf 5413)],
  branch [(0, leaf 5414), (1, leaf 5398)],
  branch [(0, leaf 5412), (1, leaf 5413)]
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

theorem covered (i : Nat) (hl : 5248 ≤ i)
    (hh : i < 5376) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns_checked (YoshidaTen.catalog_bound i) (checked5248_5376 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots5248
