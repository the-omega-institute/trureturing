/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block2/Roots4224
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block2/Roots4224.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots4224

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 4576), (1, leaf 4595)],
  branch [(0, leaf 4611), (1, leaf 4595)],
  branch [(0, leaf 4612), (1, leaf 4595)],
  branch [(0, leaf 4613), (1, leaf 4595)],
  branch [(0, leaf 4614), (1, leaf 4615)],
  branch [(0, leaf 4609), (1, leaf 4610)],
  branch [(0, leaf 4620), (128, leaf 4593)],
  branch [(0, leaf 4566), (1, leaf 4567)],
  branch [(0, leaf 4621), (1, leaf 4573)],
  branch [(0, leaf 4622), (1, leaf 4563)],
  branch [(0, leaf 4562), (1, leaf 4563)],
  branch [(0, leaf 4564), (1, leaf 4565)],
  branch [(0, leaf 4568), (1, leaf 4569)],
  branch [(0, leaf 4570), (1, leaf 4571)],
  branch [(0, leaf 4566), (1, leaf 4567)],
  branch [(0, leaf 4570), (1, leaf 4571)],
  branch [(0, leaf 4570), (1, leaf 4571)],
  branch [(0, leaf 4576), (1, leaf 4563)],
  branch [(0, leaf 4562), (1, leaf 4563)],
  branch [(0, leaf 4566), (1, leaf 4567)],
  branch [(0, leaf 4583), (1, leaf 4584)],
  branch [(0, leaf 4623), (1, leaf 4589)],
  branch [(0, leaf 4624), (1, leaf 4580)],
  branch [(0, leaf 4579), (1, leaf 4580)],
  branch [(0, leaf 4585), (1, leaf 4580)],
  branch [(0, leaf 4581), (1, leaf 4582)],
  branch [(0, leaf 4583), (1, leaf 4584)],
  branch [(0, leaf 4581), (1, leaf 4582)],
  branch [(0, leaf 4591), (1, leaf 4580)],
  branch [(0, leaf 4624), (1, leaf 4580)],
  branch [(0, leaf 4579), (1, leaf 4580)],
  branch [(0, leaf 4581), (1, leaf 4582)],
  branch [(0, leaf 4583), (1, leaf 4584)],
  branch [(0, leaf 4592), (128, leaf 4625)],
  branch [(0, leaf 4594), (1, leaf 4595)],
  branch [(0, leaf 4596), (1, leaf 4597)],
  branch [(0, leaf 4626), (1, leaf 4600)],
  branch [(0, leaf 4601), (1, leaf 4602)],
  branch [(0, leaf 4596), (1, leaf 4597)],
  branch [(0, leaf 4626), (1, leaf 4600)],
  branch [(0, leaf 4627), (1, leaf 4604)],
  branch [(0, leaf 4605), (1, leaf 4595)],
  branch [(0, leaf 4598), (1, leaf 4595)],
  branch [(0, leaf 4594), (1, leaf 4595)],
  branch [(0, leaf 4596), (1, leaf 4597)],
  branch [(0, leaf 4626), (1, leaf 4600)],
  branch [(0, leaf 4594), (1, leaf 4595)],
  branch [(0, leaf 4596), (1, leaf 4597)],
  branch [(0, leaf 4626), (1, leaf 4600)],
  branch [(0, leaf 4596), (1, leaf 4597)],
  branch [(0, leaf 4596), (1, leaf 4597)],
  branch [(0, leaf 4627), (1, leaf 4604)],
  branch [(0, leaf 4606), (1, leaf 4595)],
  branch [(0, leaf 4605), (1, leaf 4595)],
  branch [(0, leaf 4598), (1, leaf 4595)],
  branch [(0, leaf 4594), (1, leaf 4595)],
  branch [(0, leaf 4596), (1, leaf 4597)],
  branch [(0, leaf 4626), (1, leaf 4600)],
  branch [(0, leaf 4607), (128, leaf 4628)],
  branch [(0, leaf 4575), (1, leaf 4563)],
  branch [(0, leaf 4562), (1, leaf 4563)],
  branch [(0, leaf 4564), (1, leaf 4565)],
  branch [(0, leaf 4568), (1, leaf 4569)],
  branch [(0, leaf 4570), (1, leaf 4571)],
  branch [(0, leaf 4566), (1, leaf 4567)],
  branch [(0, leaf 4562), (1, leaf 4563)],
  branch [(0, leaf 4564), (1, leaf 4565)],
  branch [(0, leaf 4568), (1, leaf 4569)],
  branch [(0, leaf 4570), (1, leaf 4571)],
  branch [(0, leaf 4566), (1, leaf 4567)],
  branch [(0, leaf 4568), (1, leaf 4569)],
  branch [(0, leaf 4576), (1, leaf 4563)],
  branch [(0, leaf 4575), (1, leaf 4563)],
  branch [(0, leaf 4566), (1, leaf 4567)],
  branch [(0, leaf 4590), (1, leaf 4580)],
  branch [(0, leaf 4585), (1, leaf 4580)],
  branch [(0, leaf 4581), (1, leaf 4582)],
  branch [(0, leaf 4586), (1, leaf 4587)],
  branch [(0, leaf 4591), (1, leaf 4580)],
  branch [(0, leaf 4605), (1, leaf 4595)],
  branch [(0, leaf 4598), (1, leaf 4595)],
  branch [(0, leaf 4594), (1, leaf 4595)],
  branch [(0, leaf 4596), (1, leaf 4597)],
  branch [(0, leaf 4599), (1, leaf 4600)],
  branch [(0, leaf 4594), (1, leaf 4595)],
  branch [(0, leaf 4601), (1, leaf 4602)],
  branch [(0, leaf 4606), (1, leaf 4595)],
  branch [(0, leaf 4594), (1, leaf 4595)],
  branch [(0, leaf 4607), (128, leaf 4608)],
  branch [(0, leaf 4629), (1, leaf 4630)],
  branch [(0, leaf 4631), (1, leaf 4630)],
  branch [(0, leaf 4632), (1, leaf 4633)],
  branch [(0, leaf 4634), (1, leaf 4635)],
  branch [(0, leaf 4636), (1, leaf 4637)],
  branch [(0, leaf 4634), (1, leaf 4635)],
  branch [(0, leaf 4638), (1, leaf 4630)],
  branch [(0, leaf 4639), (1, leaf 4595)],
  branch [(0, leaf 4640), (1, leaf 4641)],
  branch [(0, leaf 4576), (1, leaf 4595)],
  branch [(0, leaf 4639), (1, leaf 4595)],
  branch [(0, leaf 4640), (1, leaf 4641)],
  branch [(0, leaf 4611), (1, leaf 4595)],
  branch [(0, leaf 4576), (1, leaf 4595)],
  branch [(0, leaf 4611), (1, leaf 4595)],
  branch [(0, leaf 4609), (1, leaf 4610)],
  branch [(0, leaf 4622), (1, leaf 4563)],
  branch [(0, leaf 4576), (1, leaf 4563)],
  branch [(0, leaf 4591), (1, leaf 4580)],
  branch [(0, leaf 4605), (1, leaf 4595)],
  branch [(0, leaf 4606), (1, leaf 4595)],
  branch [(0, leaf 4605), (1, leaf 4595)],
  branch [(0, leaf 4576), (1, leaf 4595)],
  branch [(0, leaf 4642), (1, leaf 4643)],
  branch [(0, leaf 4644), (1, leaf 4645), (3, leaf 4646), (7, leaf 4647), (15, leaf 4648)],
  branch [(0, leaf 4649), (1, leaf 4650)],
  branch [(0, leaf 4651), (1, leaf 4652), (3, leaf 4653), (7, leaf 4654), (15, leaf 4648)],
  branch [(0, leaf 4649), (1, leaf 4650)],
  branch [(0, leaf 4655), (1, leaf 4656), (3, leaf 4657), (7, leaf 4658), (15, leaf 4659)],
  branch [(0, leaf 4660), (1, leaf 4661)],
  branch [(0, leaf 4660), (1, leaf 4662), (3, leaf 4663), (7, leaf 4664), (15, leaf 4665)],
  branch [(0, leaf 4660), (1, leaf 4661)],
  branch [(0, leaf 4666), (1, leaf 4667)],
  branch [(0, leaf 4642), (1, leaf 4643)],
  branch [(0, leaf 4644), (1, leaf 4645), (3, leaf 4646), (7, leaf 4647), (15, leaf 4648)],
  branch [(0, leaf 4649), (1, leaf 4650)],
  branch [(0, leaf 4668), (1, leaf 4669)],
  branch [(0, leaf 4660), (1, leaf 4661)],
  branch [(0, leaf 4666), (1, leaf 4667)]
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

theorem covered (i : Nat) (hl : 4224 ≤ i)
    (hh : i < 4352) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns_checked (YoshidaTen.catalog_bound i) (checked4224_4352 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots4224
