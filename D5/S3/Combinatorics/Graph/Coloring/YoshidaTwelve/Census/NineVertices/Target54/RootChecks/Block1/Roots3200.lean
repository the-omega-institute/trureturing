/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block1/Roots3200
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block1/Roots3200.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Data

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots3200

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 4375), (1, leaf 4376)],
  branch [(0, leaf 4382), (128, leaf 4383)],
  branch [(0, leaf 4384), (1, leaf 4385)],
  branch [(0, leaf 4386), (1, leaf 4385)],
  branch [(0, leaf 4387), (1, leaf 4385)],
  branch [(0, leaf 4384), (1, leaf 4385)],
  branch [(0, leaf 4388), (1, leaf 4389)],
  branch [(0, leaf 4390), (1, leaf 4385)],
  branch [(0, leaf 4391), (1, leaf 4385)],
  branch [(0, leaf 4387), (1, leaf 4385)],
  branch [(0, leaf 4384), (1, leaf 4385)],
  branch [(0, leaf 4392), (128, leaf 4393)],
  branch [(0, leaf 4394), (1, leaf 4385)],
  branch [(0, leaf 4395), (1, leaf 4385)],
  branch [(0, leaf 4396), (1, leaf 4385)],
  branch [(0, leaf 4397), (1, leaf 4398)],
  branch [(0, leaf 4399), (1, leaf 4385)],
  branch [(0, leaf 4394), (1, leaf 4385)],
  branch [(0, leaf 4397), (1, leaf 4398)],
  branch [(0, leaf 4400), (128, leaf 4393)],
  branch [(0, leaf 4401), (1, leaf 4358)],
  branch [(0, leaf 4381), (1, leaf 4371)],
  branch [(0, leaf 4370), (1, leaf 4371)],
  branch [(0, leaf 4402), (1, leaf 3930)],
  branch [(0, leaf 4403), (1, leaf 4404), (3, leaf 4405), (7, leaf 4406), (15, leaf 4407)],
  branch [(0, leaf 4408), (1, leaf 4409), (3, leaf 4410), (7, leaf 4411), (15, leaf 4407)],
  branch [(0, leaf 4412), (1, leaf 4413)],
  branch [(0, leaf 4414), (1, leaf 4415)],
  branch [(0, leaf 4416), (1, leaf 4417)],
  branch [(0, leaf 4418), (1, leaf 4419)],
  branch [(0, leaf 4420), (1, leaf 4421)],
  branch [(0, leaf 4422), (1, leaf 4421)],
  branch [(0, leaf 4423), (1, leaf 4424)],
  branch [(0, leaf 4425), (1, leaf 4426)],
  branch [(0, leaf 4427), (1, leaf 4428)],
  branch [(0, leaf 4423), (1, leaf 4424)],
  branch [(0, leaf 4427), (1, leaf 4428)],
  branch [(0, leaf 4429), (1, leaf 4430)],
  branch [(0, leaf 4431), (1, leaf 4421)],
  branch [(0, leaf 4422), (1, leaf 4421)],
  branch [(0, leaf 4432), (1, leaf 4433)],
  branch [(0, leaf 4434), (1, leaf 4435)],
  branch [(0, leaf 4436), (1, leaf 4437)],
  branch [(0, leaf 4438), (1, leaf 4433)],
  branch [(0, leaf 4432), (1, leaf 4433)],
  branch [(0, leaf 4439), (32, leaf 4440)],
  branch [(0, leaf 4439), (32, leaf 4440)],
  branch [(0, leaf 4441), (1, leaf 4442)],
  branch [(0, leaf 4443), (1, leaf 4444)],
  branch [(0, leaf 4445), (1, leaf 4446)],
  branch [(0, leaf 4447), (1, leaf 4448)],
  branch [(0, leaf 4449), (1, leaf 4450), (3, leaf 4451), (7, leaf 4452)],
  branch [(0, leaf 4449), (1, leaf 4450), (3, leaf 4451), (7, leaf 4452)],
  branch [(0, leaf 4453), (1, leaf 4448)],
  branch [(0, leaf 4454), (1, leaf 4444)],
  branch [(0, leaf 4455), (1, leaf 4456)],
  branch [(0, leaf 4457), (1, leaf 4458)],
  branch [(0, leaf 4459), (1, leaf 4446)],
  branch [(0, leaf 4460), (1, leaf 4448)],
  branch [(0, leaf 4449), (1, leaf 4450), (3, leaf 4451), (7, leaf 4452)],
  branch [(0, leaf 4445), (1, leaf 4446)],
  branch [(0, leaf 4447), (1, leaf 4448)],
  branch [(0, leaf 4449), (1, leaf 4461)],
  branch [(0, leaf 4453), (1, leaf 4448)],
  branch [(0, leaf 4462), (1, leaf 4463)],
  branch [(0, leaf 4459), (1, leaf 4446)],
  branch [(0, leaf 4457), (1, leaf 4458)],
  branch [(0, leaf 4459), (1, leaf 4446)],
  branch [(0, leaf 4460), (1, leaf 4448)],
  branch [(0, leaf 4449), (1, leaf 4461)],
  branch [(0, leaf 4464), (1, leaf 4463)],
  branch [(0, leaf 4462), (1, leaf 4463)],
  branch [(0, leaf 4459), (1, leaf 4446)],
  branch [(0, leaf 4465), (128, leaf 4466)],
  branch [(0, leaf 4467), (1, leaf 4468)],
  branch [(0, leaf 4469), (1, leaf 4470)],
  branch [(0, leaf 4471), (1, leaf 4472)],
  branch [(0, leaf 4473), (1, leaf 4463)],
  branch [(0, leaf 4474), (1, leaf 4475)],
  branch [(0, leaf 4476), (1, leaf 4477)],
  branch [(0, leaf 4467), (1, leaf 4468)],
  branch [(0, leaf 4474), (1, leaf 4475)],
  branch [(0, leaf 4476), (1, leaf 4477)],
  branch [(0, leaf 4469), (1, leaf 4470)],
  branch [(0, leaf 4478), (1, leaf 4477)],
  branch [(0, leaf 4471), (1, leaf 4472)],
  branch [(0, leaf 4479), (1, leaf 4463)],
  branch [(0, leaf 4473), (1, leaf 4463)],
  branch [(0, leaf 4474), (1, leaf 4475)],
  branch [(0, leaf 4476), (1, leaf 4477)],
  branch [(0, leaf 4480), (128, leaf 4481)],
  branch [(0, leaf 4482), (1, leaf 4483)],
  branch [(0, leaf 4484), (1, leaf 4485)],
  branch [(0, leaf 4482), (1, leaf 4483)],
  branch [(0, leaf 4486), (1, leaf 4487), (3, leaf 4488), (7, leaf 4489), (15, leaf 4490)],
  branch [(0, leaf 4491), (1, leaf 4492)],
  branch [(0, leaf 4493), (1, leaf 4494)],
  branch [(0, leaf 4495), (1, leaf 4496), (3, leaf 4497), (7, leaf 4498), (15, leaf 4490)],
  branch [(0, leaf 4491), (1, leaf 4492)],
  branch [(0, leaf 4499), (1, leaf 4500), (3, leaf 4501), (7, leaf 4502), (15, leaf 4503)],
  branch [(0, leaf 4504), (1, leaf 4494)],
  branch [(0, leaf 4505), (1, leaf 4506)],
  branch [(0, leaf 4482), (1, leaf 4483)],
  branch [(0, leaf 4493), (1, leaf 4494)],
  branch [(0, leaf 4507), (1, leaf 4508)],
  branch [(0, leaf 4509), (1, leaf 4510)],
  branch [(0, leaf 4511), (1, leaf 4510)],
  branch [(0, leaf 4512), (1, leaf 4513)],
  branch [(0, leaf 4512), (1, leaf 4513)],
  branch [(0, leaf 4514), (1, leaf 4515)],
  branch [(0, leaf 4507), (1, leaf 4508)],
  branch [(0, leaf 4512), (1, leaf 4513)],
  branch [(0, leaf 4507), (1, leaf 4508)],
  branch [(0, leaf 4516), (1, leaf 4517)],
  branch [(0, leaf 4518), (1, leaf 4510)],
  branch [(0, leaf 4509), (1, leaf 4510)],
  branch [(0, leaf 4511), (1, leaf 4510)],
  branch [(0, leaf 4512), (1, leaf 4513)],
  branch [(0, leaf 4519), (128, leaf 4520)],
  branch [(0, leaf 4521), (1, leaf 4522), (3, leaf 4523), (7, leaf 4524), (15, leaf 4525)],
  branch [(0, leaf 4526), (1, leaf 4527)],
  branch [(0, leaf 4528), (1, leaf 4529), (3, leaf 4530), (7, leaf 4531), (15, leaf 4532)],
  branch [(0, leaf 4533), (1, leaf 4534)],
  branch [(0, leaf 4535), (1, leaf 4510)],
  branch [(0, leaf 4536), (1, leaf 4510)],
  branch [(0, leaf 4537), (1, leaf 4538)],
  branch [(0, leaf 4539), (1, leaf 4540)],
  branch [(0, leaf 4541), (1, leaf 4510)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 4 8 (catalog8 i) (roots.getD (i - 3200) (leaf 0))

private theorem checked3200_3204 (i : Nat) (hl : 3200 ≤ i) (hh : i < 3204) :
    checkRoot i = true :=
  checkBlock_sound (start := 3200) (count := 4) rfl i hl hh
private theorem checked3204_3208 (i : Nat) (hl : 3204 ≤ i) (hh : i < 3208) :
    checkRoot i = true :=
  checkBlock_sound (start := 3204) (count := 4) rfl i hl hh
private theorem checked3200_3208 (i : Nat) (hl : 3200 ≤ i) (hh : i < 3208) :
    checkRoot i = true :=
  replay_split checked3200_3204 checked3204_3208 i hl hh
private theorem checked3208_3212 (i : Nat) (hl : 3208 ≤ i) (hh : i < 3212) :
    checkRoot i = true :=
  checkBlock_sound (start := 3208) (count := 4) rfl i hl hh
private theorem checked3212_3216 (i : Nat) (hl : 3212 ≤ i) (hh : i < 3216) :
    checkRoot i = true :=
  checkBlock_sound (start := 3212) (count := 4) rfl i hl hh
private theorem checked3208_3216 (i : Nat) (hl : 3208 ≤ i) (hh : i < 3216) :
    checkRoot i = true :=
  replay_split checked3208_3212 checked3212_3216 i hl hh
private theorem checked3200_3216 (i : Nat) (hl : 3200 ≤ i) (hh : i < 3216) :
    checkRoot i = true :=
  replay_split checked3200_3208 checked3208_3216 i hl hh
private theorem checked3216_3220 (i : Nat) (hl : 3216 ≤ i) (hh : i < 3220) :
    checkRoot i = true :=
  checkBlock_sound (start := 3216) (count := 4) rfl i hl hh
private theorem checked3220_3224 (i : Nat) (hl : 3220 ≤ i) (hh : i < 3224) :
    checkRoot i = true :=
  checkBlock_sound (start := 3220) (count := 4) rfl i hl hh
private theorem checked3216_3224 (i : Nat) (hl : 3216 ≤ i) (hh : i < 3224) :
    checkRoot i = true :=
  replay_split checked3216_3220 checked3220_3224 i hl hh
private theorem checked3224_3228 (i : Nat) (hl : 3224 ≤ i) (hh : i < 3228) :
    checkRoot i = true :=
  checkBlock_sound (start := 3224) (count := 4) rfl i hl hh
private theorem checked3228_3232 (i : Nat) (hl : 3228 ≤ i) (hh : i < 3232) :
    checkRoot i = true :=
  checkBlock_sound (start := 3228) (count := 4) rfl i hl hh
private theorem checked3224_3232 (i : Nat) (hl : 3224 ≤ i) (hh : i < 3232) :
    checkRoot i = true :=
  replay_split checked3224_3228 checked3228_3232 i hl hh
private theorem checked3216_3232 (i : Nat) (hl : 3216 ≤ i) (hh : i < 3232) :
    checkRoot i = true :=
  replay_split checked3216_3224 checked3224_3232 i hl hh
private theorem checked3200_3232 (i : Nat) (hl : 3200 ≤ i) (hh : i < 3232) :
    checkRoot i = true :=
  replay_split checked3200_3216 checked3216_3232 i hl hh
private theorem checked3232_3236 (i : Nat) (hl : 3232 ≤ i) (hh : i < 3236) :
    checkRoot i = true :=
  checkBlock_sound (start := 3232) (count := 4) rfl i hl hh
private theorem checked3236_3240 (i : Nat) (hl : 3236 ≤ i) (hh : i < 3240) :
    checkRoot i = true :=
  checkBlock_sound (start := 3236) (count := 4) rfl i hl hh
private theorem checked3232_3240 (i : Nat) (hl : 3232 ≤ i) (hh : i < 3240) :
    checkRoot i = true :=
  replay_split checked3232_3236 checked3236_3240 i hl hh
private theorem checked3240_3244 (i : Nat) (hl : 3240 ≤ i) (hh : i < 3244) :
    checkRoot i = true :=
  checkBlock_sound (start := 3240) (count := 4) rfl i hl hh
private theorem checked3244_3248 (i : Nat) (hl : 3244 ≤ i) (hh : i < 3248) :
    checkRoot i = true :=
  checkBlock_sound (start := 3244) (count := 4) rfl i hl hh
private theorem checked3240_3248 (i : Nat) (hl : 3240 ≤ i) (hh : i < 3248) :
    checkRoot i = true :=
  replay_split checked3240_3244 checked3244_3248 i hl hh
private theorem checked3232_3248 (i : Nat) (hl : 3232 ≤ i) (hh : i < 3248) :
    checkRoot i = true :=
  replay_split checked3232_3240 checked3240_3248 i hl hh
private theorem checked3248_3252 (i : Nat) (hl : 3248 ≤ i) (hh : i < 3252) :
    checkRoot i = true :=
  checkBlock_sound (start := 3248) (count := 4) rfl i hl hh
private theorem checked3252_3256 (i : Nat) (hl : 3252 ≤ i) (hh : i < 3256) :
    checkRoot i = true :=
  checkBlock_sound (start := 3252) (count := 4) rfl i hl hh
private theorem checked3248_3256 (i : Nat) (hl : 3248 ≤ i) (hh : i < 3256) :
    checkRoot i = true :=
  replay_split checked3248_3252 checked3252_3256 i hl hh
private theorem checked3256_3260 (i : Nat) (hl : 3256 ≤ i) (hh : i < 3260) :
    checkRoot i = true :=
  checkBlock_sound (start := 3256) (count := 4) rfl i hl hh
private theorem checked3260_3264 (i : Nat) (hl : 3260 ≤ i) (hh : i < 3264) :
    checkRoot i = true :=
  checkBlock_sound (start := 3260) (count := 4) rfl i hl hh
private theorem checked3256_3264 (i : Nat) (hl : 3256 ≤ i) (hh : i < 3264) :
    checkRoot i = true :=
  replay_split checked3256_3260 checked3260_3264 i hl hh
private theorem checked3248_3264 (i : Nat) (hl : 3248 ≤ i) (hh : i < 3264) :
    checkRoot i = true :=
  replay_split checked3248_3256 checked3256_3264 i hl hh
private theorem checked3232_3264 (i : Nat) (hl : 3232 ≤ i) (hh : i < 3264) :
    checkRoot i = true :=
  replay_split checked3232_3248 checked3248_3264 i hl hh
private theorem checked3200_3264 (i : Nat) (hl : 3200 ≤ i) (hh : i < 3264) :
    checkRoot i = true :=
  replay_split checked3200_3232 checked3232_3264 i hl hh
private theorem checked3264_3268 (i : Nat) (hl : 3264 ≤ i) (hh : i < 3268) :
    checkRoot i = true :=
  checkBlock_sound (start := 3264) (count := 4) rfl i hl hh
private theorem checked3268_3272 (i : Nat) (hl : 3268 ≤ i) (hh : i < 3272) :
    checkRoot i = true :=
  checkBlock_sound (start := 3268) (count := 4) rfl i hl hh
private theorem checked3264_3272 (i : Nat) (hl : 3264 ≤ i) (hh : i < 3272) :
    checkRoot i = true :=
  replay_split checked3264_3268 checked3268_3272 i hl hh
private theorem checked3272_3276 (i : Nat) (hl : 3272 ≤ i) (hh : i < 3276) :
    checkRoot i = true :=
  checkBlock_sound (start := 3272) (count := 4) rfl i hl hh
private theorem checked3276_3280 (i : Nat) (hl : 3276 ≤ i) (hh : i < 3280) :
    checkRoot i = true :=
  checkBlock_sound (start := 3276) (count := 4) rfl i hl hh
private theorem checked3272_3280 (i : Nat) (hl : 3272 ≤ i) (hh : i < 3280) :
    checkRoot i = true :=
  replay_split checked3272_3276 checked3276_3280 i hl hh
private theorem checked3264_3280 (i : Nat) (hl : 3264 ≤ i) (hh : i < 3280) :
    checkRoot i = true :=
  replay_split checked3264_3272 checked3272_3280 i hl hh
private theorem checked3280_3284 (i : Nat) (hl : 3280 ≤ i) (hh : i < 3284) :
    checkRoot i = true :=
  checkBlock_sound (start := 3280) (count := 4) rfl i hl hh
private theorem checked3284_3288 (i : Nat) (hl : 3284 ≤ i) (hh : i < 3288) :
    checkRoot i = true :=
  checkBlock_sound (start := 3284) (count := 4) rfl i hl hh
private theorem checked3280_3288 (i : Nat) (hl : 3280 ≤ i) (hh : i < 3288) :
    checkRoot i = true :=
  replay_split checked3280_3284 checked3284_3288 i hl hh
private theorem checked3288_3292 (i : Nat) (hl : 3288 ≤ i) (hh : i < 3292) :
    checkRoot i = true :=
  checkBlock_sound (start := 3288) (count := 4) rfl i hl hh
private theorem checked3292_3296 (i : Nat) (hl : 3292 ≤ i) (hh : i < 3296) :
    checkRoot i = true :=
  checkBlock_sound (start := 3292) (count := 4) rfl i hl hh
private theorem checked3288_3296 (i : Nat) (hl : 3288 ≤ i) (hh : i < 3296) :
    checkRoot i = true :=
  replay_split checked3288_3292 checked3292_3296 i hl hh
private theorem checked3280_3296 (i : Nat) (hl : 3280 ≤ i) (hh : i < 3296) :
    checkRoot i = true :=
  replay_split checked3280_3288 checked3288_3296 i hl hh
private theorem checked3264_3296 (i : Nat) (hl : 3264 ≤ i) (hh : i < 3296) :
    checkRoot i = true :=
  replay_split checked3264_3280 checked3280_3296 i hl hh
private theorem checked3296_3300 (i : Nat) (hl : 3296 ≤ i) (hh : i < 3300) :
    checkRoot i = true :=
  checkBlock_sound (start := 3296) (count := 4) rfl i hl hh
private theorem checked3300_3304 (i : Nat) (hl : 3300 ≤ i) (hh : i < 3304) :
    checkRoot i = true :=
  checkBlock_sound (start := 3300) (count := 4) rfl i hl hh
private theorem checked3296_3304 (i : Nat) (hl : 3296 ≤ i) (hh : i < 3304) :
    checkRoot i = true :=
  replay_split checked3296_3300 checked3300_3304 i hl hh
private theorem checked3304_3308 (i : Nat) (hl : 3304 ≤ i) (hh : i < 3308) :
    checkRoot i = true :=
  checkBlock_sound (start := 3304) (count := 4) rfl i hl hh
private theorem checked3308_3312 (i : Nat) (hl : 3308 ≤ i) (hh : i < 3312) :
    checkRoot i = true :=
  checkBlock_sound (start := 3308) (count := 4) rfl i hl hh
private theorem checked3304_3312 (i : Nat) (hl : 3304 ≤ i) (hh : i < 3312) :
    checkRoot i = true :=
  replay_split checked3304_3308 checked3308_3312 i hl hh
private theorem checked3296_3312 (i : Nat) (hl : 3296 ≤ i) (hh : i < 3312) :
    checkRoot i = true :=
  replay_split checked3296_3304 checked3304_3312 i hl hh
private theorem checked3312_3316 (i : Nat) (hl : 3312 ≤ i) (hh : i < 3316) :
    checkRoot i = true :=
  checkBlock_sound (start := 3312) (count := 4) rfl i hl hh
private theorem checked3316_3320 (i : Nat) (hl : 3316 ≤ i) (hh : i < 3320) :
    checkRoot i = true :=
  checkBlock_sound (start := 3316) (count := 4) rfl i hl hh
private theorem checked3312_3320 (i : Nat) (hl : 3312 ≤ i) (hh : i < 3320) :
    checkRoot i = true :=
  replay_split checked3312_3316 checked3316_3320 i hl hh
private theorem checked3320_3324 (i : Nat) (hl : 3320 ≤ i) (hh : i < 3324) :
    checkRoot i = true :=
  checkBlock_sound (start := 3320) (count := 4) rfl i hl hh
private theorem checked3324_3328 (i : Nat) (hl : 3324 ≤ i) (hh : i < 3328) :
    checkRoot i = true :=
  checkBlock_sound (start := 3324) (count := 4) rfl i hl hh
private theorem checked3320_3328 (i : Nat) (hl : 3320 ≤ i) (hh : i < 3328) :
    checkRoot i = true :=
  replay_split checked3320_3324 checked3324_3328 i hl hh
private theorem checked3312_3328 (i : Nat) (hl : 3312 ≤ i) (hh : i < 3328) :
    checkRoot i = true :=
  replay_split checked3312_3320 checked3320_3328 i hl hh
private theorem checked3296_3328 (i : Nat) (hl : 3296 ≤ i) (hh : i < 3328) :
    checkRoot i = true :=
  replay_split checked3296_3312 checked3312_3328 i hl hh
private theorem checked3264_3328 (i : Nat) (hl : 3264 ≤ i) (hh : i < 3328) :
    checkRoot i = true :=
  replay_split checked3264_3296 checked3296_3328 i hl hh
private theorem checked3200_3328 (i : Nat) (hl : 3200 ≤ i) (hh : i < 3328) :
    checkRoot i = true :=
  replay_split checked3200_3264 checked3264_3328 i hl hh

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 3200 ≤ i)
    (hh : i < 3328) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked3200_3328 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots3200
