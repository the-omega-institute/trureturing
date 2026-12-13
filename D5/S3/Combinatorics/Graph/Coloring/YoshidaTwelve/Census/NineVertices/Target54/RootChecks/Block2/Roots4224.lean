/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block2/Roots4224
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block2/Roots4224.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Data

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots4224

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 5390), (1, leaf 5376)],
  branch [(0, leaf 5375), (1, leaf 5376)],
  branch [(0, leaf 5377), (1, leaf 5378)],
  branch [(0, leaf 5379), (1, leaf 5380)],
  branch [(0, leaf 5381), (1, leaf 5382)],
  branch [(0, leaf 5372), (1, leaf 5373)],
  branch [(0, leaf 5391), (128, leaf 5392)],
  branch [(0, leaf 5393), (1, leaf 5394)],
  branch [(0, leaf 5395), (1, leaf 5396)],
  branch [(0, leaf 5397), (1, leaf 5398)],
  branch [(0, leaf 5399), (1, leaf 5398)],
  branch [(0, leaf 5400), (1, leaf 5401)],
  branch [(0, leaf 5402), (1, leaf 5286)],
  branch [(0, leaf 5403), (1, leaf 5288)],
  branch [(0, leaf 5393), (1, leaf 5394)],
  branch [(0, leaf 5403), (1, leaf 5288)],
  branch [(0, leaf 5403), (1, leaf 5288)],
  branch [(0, leaf 5404), (1, leaf 5398)],
  branch [(0, leaf 5399), (1, leaf 5398)],
  branch [(0, leaf 5393), (1, leaf 5394)],
  branch [(0, leaf 5405), (1, leaf 5406)],
  branch [(0, leaf 5407), (1, leaf 5408)],
  branch [(0, leaf 5409), (1, leaf 5410)],
  branch [(0, leaf 5411), (1, leaf 5410)],
  branch [(0, leaf 5412), (1, leaf 5410)],
  branch [(0, leaf 5413), (1, leaf 5414)],
  branch [(0, leaf 5405), (1, leaf 5406)],
  branch [(0, leaf 5413), (1, leaf 5414)],
  branch [(0, leaf 5415), (1, leaf 5410)],
  branch [(0, leaf 5409), (1, leaf 5410)],
  branch [(0, leaf 5411), (1, leaf 5410)],
  branch [(0, leaf 5413), (1, leaf 5414)],
  branch [(0, leaf 5405), (1, leaf 5406)],
  branch [(0, leaf 5416), (128, leaf 5340)],
  branch [(0, leaf 5417), (1, leaf 5418)],
  branch [(0, leaf 5419), (1, leaf 5420)],
  branch [(0, leaf 5421), (1, leaf 5422)],
  branch [(0, leaf 5423), (1, leaf 5424)],
  branch [(0, leaf 5419), (1, leaf 5420)],
  branch [(0, leaf 5421), (1, leaf 5422)],
  branch [(0, leaf 5425), (1, leaf 5426)],
  branch [(0, leaf 5427), (1, leaf 5418)],
  branch [(0, leaf 5428), (1, leaf 5418)],
  branch [(0, leaf 5417), (1, leaf 5418)],
  branch [(0, leaf 5419), (1, leaf 5420)],
  branch [(0, leaf 5421), (1, leaf 5422)],
  branch [(0, leaf 5417), (1, leaf 5418)],
  branch [(0, leaf 5419), (1, leaf 5420)],
  branch [(0, leaf 5421), (1, leaf 5422)],
  branch [(0, leaf 5419), (1, leaf 5420)],
  branch [(0, leaf 5419), (1, leaf 5420)],
  branch [(0, leaf 5425), (1, leaf 5426)],
  branch [(0, leaf 5429), (1, leaf 5418)],
  branch [(0, leaf 5427), (1, leaf 5418)],
  branch [(0, leaf 5428), (1, leaf 5418)],
  branch [(0, leaf 5417), (1, leaf 5418)],
  branch [(0, leaf 5419), (1, leaf 5420)],
  branch [(0, leaf 5421), (1, leaf 5422)],
  branch [(0, leaf 5430), (128, leaf 5371)],
  branch [(0, leaf 5431), (1, leaf 5300)],
  branch [(0, leaf 5432), (1, leaf 5276)],
  branch [(0, leaf 5433), (1, leaf 5434)],
  branch [(0, leaf 5435), (1, leaf 5286)],
  branch [(0, leaf 5436), (1, leaf 5288)],
  branch [(0, leaf 5437), (1, leaf 5438)],
  branch [(0, leaf 5432), (1, leaf 5276)],
  branch [(0, leaf 5433), (1, leaf 5434)],
  branch [(0, leaf 5435), (1, leaf 5286)],
  branch [(0, leaf 5436), (1, leaf 5288)],
  branch [(0, leaf 5437), (1, leaf 5438)],
  branch [(0, leaf 5435), (1, leaf 5286)],
  branch [(0, leaf 5439), (1, leaf 5300)],
  branch [(0, leaf 5431), (1, leaf 5300)],
  branch [(0, leaf 5437), (1, leaf 5438)],
  branch [(0, leaf 5440), (1, leaf 5333)],
  branch [(0, leaf 5441), (1, leaf 5315)],
  branch [(0, leaf 5442), (1, leaf 5443)],
  branch [(0, leaf 5444), (1, leaf 5445)],
  branch [(0, leaf 5446), (1, leaf 5333)],
  branch [(0, leaf 5447), (1, leaf 5333)],
  branch [(0, leaf 5448), (1, leaf 5346)],
  branch [(0, leaf 5449), (1, leaf 5450)],
  branch [(0, leaf 5451), (1, leaf 5452)],
  branch [(0, leaf 5453), (1, leaf 5454)],
  branch [(0, leaf 5449), (1, leaf 5450)],
  branch [(0, leaf 5455), (1, leaf 5456)],
  branch [(0, leaf 5457), (1, leaf 5333)],
  branch [(0, leaf 5449), (1, leaf 5450)],
  branch [(0, leaf 5458), (128, leaf 5459)],
  branch [(0, leaf 5460), (1, leaf 5461)],
  branch [(0, leaf 5462), (1, leaf 5461)],
  branch [(0, leaf 5463), (1, leaf 5464)],
  branch [(0, leaf 5465), (1, leaf 5466)],
  branch [(0, leaf 5467), (1, leaf 5468)],
  branch [(0, leaf 5465), (1, leaf 5466)],
  branch [(0, leaf 5439), (1, leaf 5461)],
  branch [(0, leaf 5469), (1, leaf 5410)],
  branch [(0, leaf 5470), (1, leaf 5471)],
  branch [(0, leaf 5404), (1, leaf 5410)],
  branch [(0, leaf 5469), (1, leaf 5410)],
  branch [(0, leaf 5470), (1, leaf 5471)],
  branch [(0, leaf 5472), (1, leaf 5376)],
  branch [(0, leaf 5439), (1, leaf 5376)],
  branch [(0, leaf 5472), (1, leaf 5376)],
  branch [(0, leaf 5473), (1, leaf 5373)],
  branch [(0, leaf 5397), (1, leaf 5398)],
  branch [(0, leaf 5404), (1, leaf 5398)],
  branch [(0, leaf 5446), (1, leaf 5410)],
  branch [(0, leaf 5474), (1, leaf 5418)],
  branch [(0, leaf 5475), (1, leaf 5418)],
  branch [(0, leaf 5474), (1, leaf 5418)],
  branch [(0, leaf 5404), (1, leaf 5410)],
  branch [(0, leaf 5476), (1, leaf 5477)],
  branch [(0, leaf 5478), (1, leaf 5479), (3, leaf 5480), (7, leaf 5481), (15, leaf 5482)],
  branch [(0, leaf 5483), (1, leaf 5484)],
  branch [(0, leaf 5485), (1, leaf 5486), (3, leaf 5487), (7, leaf 5488), (15, leaf 5482)],
  branch [(0, leaf 5483), (1, leaf 5484)],
  branch [(0, leaf 5489), (1, leaf 5490), (3, leaf 5491), (7, leaf 5492), (15, leaf 5493)],
  branch [(0, leaf 5494), (1, leaf 5495)],
  branch [(0, leaf 5494), (1, leaf 5496), (3, leaf 5497), (7, leaf 5498), (15, leaf 5499)],
  branch [(0, leaf 5494), (1, leaf 5500)],
  branch [(0, leaf 5501), (1, leaf 5502)],
  branch [(0, leaf 5476), (1, leaf 5477)],
  branch [(0, leaf 5478), (1, leaf 5479), (3, leaf 5480), (7, leaf 5481), (15, leaf 5482)],
  branch [(0, leaf 5483), (1, leaf 5484)],
  branch [(0, leaf 5503), (1, leaf 5504)],
  branch [(0, leaf 5494), (1, leaf 5500)],
  branch [(0, leaf 5501), (1, leaf 5502)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 4 8 (catalog8 i) (roots.getD (i - 4224) (leaf 0))

private theorem checked4224_4228 (i : Nat) (hl : 4224 ≤ i) (hh : i < 4228) :
    checkRoot i = true :=
  checkBlock_sound (start := 4224) (count := 4) rfl i hl hh
private theorem checked4228_4232 (i : Nat) (hl : 4228 ≤ i) (hh : i < 4232) :
    checkRoot i = true :=
  checkBlock_sound (start := 4228) (count := 4) rfl i hl hh
private theorem checked4224_4232 (i : Nat) (hl : 4224 ≤ i) (hh : i < 4232) :
    checkRoot i = true :=
  replay_split checked4224_4228 checked4228_4232 i hl hh
private theorem checked4232_4236 (i : Nat) (hl : 4232 ≤ i) (hh : i < 4236) :
    checkRoot i = true :=
  checkBlock_sound (start := 4232) (count := 4) rfl i hl hh
private theorem checked4236_4240 (i : Nat) (hl : 4236 ≤ i) (hh : i < 4240) :
    checkRoot i = true :=
  checkBlock_sound (start := 4236) (count := 4) rfl i hl hh
private theorem checked4232_4240 (i : Nat) (hl : 4232 ≤ i) (hh : i < 4240) :
    checkRoot i = true :=
  replay_split checked4232_4236 checked4236_4240 i hl hh
private theorem checked4224_4240 (i : Nat) (hl : 4224 ≤ i) (hh : i < 4240) :
    checkRoot i = true :=
  replay_split checked4224_4232 checked4232_4240 i hl hh
private theorem checked4240_4244 (i : Nat) (hl : 4240 ≤ i) (hh : i < 4244) :
    checkRoot i = true :=
  checkBlock_sound (start := 4240) (count := 4) rfl i hl hh
private theorem checked4244_4248 (i : Nat) (hl : 4244 ≤ i) (hh : i < 4248) :
    checkRoot i = true :=
  checkBlock_sound (start := 4244) (count := 4) rfl i hl hh
private theorem checked4240_4248 (i : Nat) (hl : 4240 ≤ i) (hh : i < 4248) :
    checkRoot i = true :=
  replay_split checked4240_4244 checked4244_4248 i hl hh
private theorem checked4248_4252 (i : Nat) (hl : 4248 ≤ i) (hh : i < 4252) :
    checkRoot i = true :=
  checkBlock_sound (start := 4248) (count := 4) rfl i hl hh
private theorem checked4252_4256 (i : Nat) (hl : 4252 ≤ i) (hh : i < 4256) :
    checkRoot i = true :=
  checkBlock_sound (start := 4252) (count := 4) rfl i hl hh
private theorem checked4248_4256 (i : Nat) (hl : 4248 ≤ i) (hh : i < 4256) :
    checkRoot i = true :=
  replay_split checked4248_4252 checked4252_4256 i hl hh
private theorem checked4240_4256 (i : Nat) (hl : 4240 ≤ i) (hh : i < 4256) :
    checkRoot i = true :=
  replay_split checked4240_4248 checked4248_4256 i hl hh
private theorem checked4224_4256 (i : Nat) (hl : 4224 ≤ i) (hh : i < 4256) :
    checkRoot i = true :=
  replay_split checked4224_4240 checked4240_4256 i hl hh
private theorem checked4256_4260 (i : Nat) (hl : 4256 ≤ i) (hh : i < 4260) :
    checkRoot i = true :=
  checkBlock_sound (start := 4256) (count := 4) rfl i hl hh
private theorem checked4260_4264 (i : Nat) (hl : 4260 ≤ i) (hh : i < 4264) :
    checkRoot i = true :=
  checkBlock_sound (start := 4260) (count := 4) rfl i hl hh
private theorem checked4256_4264 (i : Nat) (hl : 4256 ≤ i) (hh : i < 4264) :
    checkRoot i = true :=
  replay_split checked4256_4260 checked4260_4264 i hl hh
private theorem checked4264_4268 (i : Nat) (hl : 4264 ≤ i) (hh : i < 4268) :
    checkRoot i = true :=
  checkBlock_sound (start := 4264) (count := 4) rfl i hl hh
private theorem checked4268_4272 (i : Nat) (hl : 4268 ≤ i) (hh : i < 4272) :
    checkRoot i = true :=
  checkBlock_sound (start := 4268) (count := 4) rfl i hl hh
private theorem checked4264_4272 (i : Nat) (hl : 4264 ≤ i) (hh : i < 4272) :
    checkRoot i = true :=
  replay_split checked4264_4268 checked4268_4272 i hl hh
private theorem checked4256_4272 (i : Nat) (hl : 4256 ≤ i) (hh : i < 4272) :
    checkRoot i = true :=
  replay_split checked4256_4264 checked4264_4272 i hl hh
private theorem checked4272_4276 (i : Nat) (hl : 4272 ≤ i) (hh : i < 4276) :
    checkRoot i = true :=
  checkBlock_sound (start := 4272) (count := 4) rfl i hl hh
private theorem checked4276_4280 (i : Nat) (hl : 4276 ≤ i) (hh : i < 4280) :
    checkRoot i = true :=
  checkBlock_sound (start := 4276) (count := 4) rfl i hl hh
private theorem checked4272_4280 (i : Nat) (hl : 4272 ≤ i) (hh : i < 4280) :
    checkRoot i = true :=
  replay_split checked4272_4276 checked4276_4280 i hl hh
private theorem checked4280_4284 (i : Nat) (hl : 4280 ≤ i) (hh : i < 4284) :
    checkRoot i = true :=
  checkBlock_sound (start := 4280) (count := 4) rfl i hl hh
private theorem checked4284_4288 (i : Nat) (hl : 4284 ≤ i) (hh : i < 4288) :
    checkRoot i = true :=
  checkBlock_sound (start := 4284) (count := 4) rfl i hl hh
private theorem checked4280_4288 (i : Nat) (hl : 4280 ≤ i) (hh : i < 4288) :
    checkRoot i = true :=
  replay_split checked4280_4284 checked4284_4288 i hl hh
private theorem checked4272_4288 (i : Nat) (hl : 4272 ≤ i) (hh : i < 4288) :
    checkRoot i = true :=
  replay_split checked4272_4280 checked4280_4288 i hl hh
private theorem checked4256_4288 (i : Nat) (hl : 4256 ≤ i) (hh : i < 4288) :
    checkRoot i = true :=
  replay_split checked4256_4272 checked4272_4288 i hl hh
private theorem checked4224_4288 (i : Nat) (hl : 4224 ≤ i) (hh : i < 4288) :
    checkRoot i = true :=
  replay_split checked4224_4256 checked4256_4288 i hl hh
private theorem checked4288_4292 (i : Nat) (hl : 4288 ≤ i) (hh : i < 4292) :
    checkRoot i = true :=
  checkBlock_sound (start := 4288) (count := 4) rfl i hl hh
private theorem checked4292_4296 (i : Nat) (hl : 4292 ≤ i) (hh : i < 4296) :
    checkRoot i = true :=
  checkBlock_sound (start := 4292) (count := 4) rfl i hl hh
private theorem checked4288_4296 (i : Nat) (hl : 4288 ≤ i) (hh : i < 4296) :
    checkRoot i = true :=
  replay_split checked4288_4292 checked4292_4296 i hl hh
private theorem checked4296_4300 (i : Nat) (hl : 4296 ≤ i) (hh : i < 4300) :
    checkRoot i = true :=
  checkBlock_sound (start := 4296) (count := 4) rfl i hl hh
private theorem checked4300_4304 (i : Nat) (hl : 4300 ≤ i) (hh : i < 4304) :
    checkRoot i = true :=
  checkBlock_sound (start := 4300) (count := 4) rfl i hl hh
private theorem checked4296_4304 (i : Nat) (hl : 4296 ≤ i) (hh : i < 4304) :
    checkRoot i = true :=
  replay_split checked4296_4300 checked4300_4304 i hl hh
private theorem checked4288_4304 (i : Nat) (hl : 4288 ≤ i) (hh : i < 4304) :
    checkRoot i = true :=
  replay_split checked4288_4296 checked4296_4304 i hl hh
private theorem checked4304_4308 (i : Nat) (hl : 4304 ≤ i) (hh : i < 4308) :
    checkRoot i = true :=
  checkBlock_sound (start := 4304) (count := 4) rfl i hl hh
private theorem checked4308_4312 (i : Nat) (hl : 4308 ≤ i) (hh : i < 4312) :
    checkRoot i = true :=
  checkBlock_sound (start := 4308) (count := 4) rfl i hl hh
private theorem checked4304_4312 (i : Nat) (hl : 4304 ≤ i) (hh : i < 4312) :
    checkRoot i = true :=
  replay_split checked4304_4308 checked4308_4312 i hl hh
private theorem checked4312_4316 (i : Nat) (hl : 4312 ≤ i) (hh : i < 4316) :
    checkRoot i = true :=
  checkBlock_sound (start := 4312) (count := 4) rfl i hl hh
private theorem checked4316_4320 (i : Nat) (hl : 4316 ≤ i) (hh : i < 4320) :
    checkRoot i = true :=
  checkBlock_sound (start := 4316) (count := 4) rfl i hl hh
private theorem checked4312_4320 (i : Nat) (hl : 4312 ≤ i) (hh : i < 4320) :
    checkRoot i = true :=
  replay_split checked4312_4316 checked4316_4320 i hl hh
private theorem checked4304_4320 (i : Nat) (hl : 4304 ≤ i) (hh : i < 4320) :
    checkRoot i = true :=
  replay_split checked4304_4312 checked4312_4320 i hl hh
private theorem checked4288_4320 (i : Nat) (hl : 4288 ≤ i) (hh : i < 4320) :
    checkRoot i = true :=
  replay_split checked4288_4304 checked4304_4320 i hl hh
private theorem checked4320_4324 (i : Nat) (hl : 4320 ≤ i) (hh : i < 4324) :
    checkRoot i = true :=
  checkBlock_sound (start := 4320) (count := 4) rfl i hl hh
private theorem checked4324_4328 (i : Nat) (hl : 4324 ≤ i) (hh : i < 4328) :
    checkRoot i = true :=
  checkBlock_sound (start := 4324) (count := 4) rfl i hl hh
private theorem checked4320_4328 (i : Nat) (hl : 4320 ≤ i) (hh : i < 4328) :
    checkRoot i = true :=
  replay_split checked4320_4324 checked4324_4328 i hl hh
private theorem checked4328_4332 (i : Nat) (hl : 4328 ≤ i) (hh : i < 4332) :
    checkRoot i = true :=
  checkBlock_sound (start := 4328) (count := 4) rfl i hl hh
private theorem checked4332_4336 (i : Nat) (hl : 4332 ≤ i) (hh : i < 4336) :
    checkRoot i = true :=
  checkBlock_sound (start := 4332) (count := 4) rfl i hl hh
private theorem checked4328_4336 (i : Nat) (hl : 4328 ≤ i) (hh : i < 4336) :
    checkRoot i = true :=
  replay_split checked4328_4332 checked4332_4336 i hl hh
private theorem checked4320_4336 (i : Nat) (hl : 4320 ≤ i) (hh : i < 4336) :
    checkRoot i = true :=
  replay_split checked4320_4328 checked4328_4336 i hl hh
private theorem checked4336_4340 (i : Nat) (hl : 4336 ≤ i) (hh : i < 4340) :
    checkRoot i = true :=
  checkBlock_sound (start := 4336) (count := 4) rfl i hl hh
private theorem checked4340_4344 (i : Nat) (hl : 4340 ≤ i) (hh : i < 4344) :
    checkRoot i = true :=
  checkBlock_sound (start := 4340) (count := 4) rfl i hl hh
private theorem checked4336_4344 (i : Nat) (hl : 4336 ≤ i) (hh : i < 4344) :
    checkRoot i = true :=
  replay_split checked4336_4340 checked4340_4344 i hl hh
private theorem checked4344_4348 (i : Nat) (hl : 4344 ≤ i) (hh : i < 4348) :
    checkRoot i = true :=
  checkBlock_sound (start := 4344) (count := 4) rfl i hl hh
private theorem checked4348_4352 (i : Nat) (hl : 4348 ≤ i) (hh : i < 4352) :
    checkRoot i = true :=
  checkBlock_sound (start := 4348) (count := 4) rfl i hl hh
private theorem checked4344_4352 (i : Nat) (hl : 4344 ≤ i) (hh : i < 4352) :
    checkRoot i = true :=
  replay_split checked4344_4348 checked4348_4352 i hl hh
private theorem checked4336_4352 (i : Nat) (hl : 4336 ≤ i) (hh : i < 4352) :
    checkRoot i = true :=
  replay_split checked4336_4344 checked4344_4352 i hl hh
private theorem checked4320_4352 (i : Nat) (hl : 4320 ≤ i) (hh : i < 4352) :
    checkRoot i = true :=
  replay_split checked4320_4336 checked4336_4352 i hl hh
private theorem checked4288_4352 (i : Nat) (hl : 4288 ≤ i) (hh : i < 4352) :
    checkRoot i = true :=
  replay_split checked4288_4320 checked4320_4352 i hl hh
private theorem checked4224_4352 (i : Nat) (hl : 4224 ≤ i) (hh : i < 4352) :
    checkRoot i = true :=
  replay_split checked4224_4288 checked4288_4352 i hl hh

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 4224 ≤ i)
    (hh : i < 4352) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked4224_4352 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots4224
