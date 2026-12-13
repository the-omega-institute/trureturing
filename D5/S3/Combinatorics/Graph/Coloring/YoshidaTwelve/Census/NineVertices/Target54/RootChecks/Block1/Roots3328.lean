/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block1/Roots3328
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block1/Roots3328.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Data

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots3328

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 4536), (1, leaf 4510)],
  branch [(0, leaf 4539), (1, leaf 4540)],
  branch [(0, leaf 4486), (1, leaf 4487), (3, leaf 4488), (7, leaf 4542), (15, leaf 4490)],
  branch [(0, leaf 4491), (1, leaf 4492)],
  branch [(0, leaf 4505), (1, leaf 4506)],
  branch [(0, leaf 4541), (1, leaf 4510)],
  branch [(0, leaf 4543), (1, leaf 4544), (3, leaf 4545), (7, leaf 4546), (15, leaf 4547)],
  branch [(0, leaf 4548), (1, leaf 4549)],
  branch [(0, leaf 4550), (1, leaf 4551), (3, leaf 4552), (7, leaf 4553), (15, leaf 4554)],
  branch [(0, leaf 4555), (1, leaf 4556), (3, leaf 4557), (7, leaf 4558), (15, leaf 4559)],
  branch [(0, leaf 4560), (1, leaf 4561)],
  branch [(0, leaf 4562), (1, leaf 4563)],
  branch [(0, leaf 4564), (1, leaf 4565), (3, leaf 4566), (7, leaf 4567), (15, leaf 4547)],
  branch [(0, leaf 4568), (1, leaf 4549)],
  branch [(0, leaf 4569), (1, leaf 4570)],
  branch [(0, leaf 4550), (1, leaf 4551), (3, leaf 4552), (7, leaf 4553), (15, leaf 4554)],
  branch [(0, leaf 4571), (1, leaf 4572), (3, leaf 4573), (7, leaf 4574), (15, leaf 4575)],
  branch [(0, leaf 4576), (1, leaf 4577)],
  branch [(0, leaf 4578), (1, leaf 4579), (3, leaf 4580), (7, leaf 4581), (15, leaf 4547)],
  branch [(0, leaf 4568), (1, leaf 4549)],
  branch [(0, leaf 4582), (1, leaf 4561)],
  branch [(0, leaf 4583), (1, leaf 4584)],
  branch [(0, leaf 4585), (1, leaf 4586), (2, leaf 4587), (3, leaf 4588), (7, leaf 4589), (15, leaf 4547)],
  branch [(0, leaf 4590), (128, leaf 4591), (129, leaf 4592), (131, leaf 4593)],
  branch [(0, leaf 4594), (1, leaf 4595)],
  branch [(0, leaf 4596), (1, leaf 4597)],
  branch [(0, leaf 4598), (1, leaf 4599)],
  branch [(0, leaf 4600), (1, leaf 4601)],
  branch [(0, leaf 4602), (1, leaf 4599)],
  branch [(0, leaf 4603), (1, leaf 4595)],
  branch [(0, leaf 4600), (1, leaf 4601)],
  branch [(0, leaf 4604), (1, leaf 4605)],
  branch [(0, leaf 4606), (1, leaf 4599)],
  branch [(0, leaf 4607), (1, leaf 4605)],
  branch [(0, leaf 4608), (1, leaf 4595)],
  branch [(0, leaf 4606), (1, leaf 4599)],
  branch [(0, leaf 4607), (1, leaf 4605)],
  branch [(0, leaf 4603), (1, leaf 4595)],
  branch [(0, leaf 4609), (1, leaf 4610)],
  branch [(0, leaf 4606), (1, leaf 4599)],
  branch [(0, leaf 4608), (1, leaf 4595)],
  branch [(0, leaf 4609), (1, leaf 4611)],
  branch [(0, leaf 4612), (1, leaf 4613)],
  branch [(0, leaf 4614), (1, leaf 4597)],
  branch [(0, leaf 4615), (1, leaf 4599)],
  branch [(0, leaf 4596), (1, leaf 4597)],
  branch [(0, leaf 4616), (1, leaf 4601)],
  branch [(0, leaf 4598), (1, leaf 4599)],
  branch [(0, leaf 4617), (1, leaf 4605)],
  branch [(0, leaf 4600), (1, leaf 4601)],
  branch [(0, leaf 4602), (1, leaf 4599)],
  branch [(0, leaf 4604), (1, leaf 4605)],
  branch [(0, leaf 4606), (1, leaf 4599)],
  branch [(0, leaf 4607), (1, leaf 4605)],
  branch [(0, leaf 4603), (1, leaf 4595)],
  branch [(0, leaf 4600), (1, leaf 4601)],
  branch [(0, leaf 4602), (1, leaf 4599)],
  branch [(0, leaf 4604), (1, leaf 4605)],
  branch [(0, leaf 4608), (1, leaf 4595)],
  branch [(0, leaf 4606), (1, leaf 4599)],
  branch [(0, leaf 4603), (1, leaf 4595)],
  branch [(0, leaf 4618), (1, leaf 4619)],
  branch [(0, leaf 4620), (1, leaf 4613)],
  branch [(0, leaf 4614), (1, leaf 4597)],
  branch [(0, leaf 4621), (1, leaf 4601)],
  branch [(0, leaf 4615), (1, leaf 4599)],
  branch [(0, leaf 4622), (1, leaf 4605)],
  branch [(0, leaf 4596), (1, leaf 4597)],
  branch [(0, leaf 4598), (1, leaf 4599)],
  branch [(0, leaf 4600), (1, leaf 4601)],
  branch [(0, leaf 4602), (1, leaf 4599)],
  branch [(0, leaf 4604), (1, leaf 4605)],
  branch [(0, leaf 4603), (1, leaf 4595)],
  branch [(0, leaf 4623), (1, leaf 4619)],
  branch [(0, leaf 4620), (1, leaf 4613)],
  branch [(0, leaf 4614), (1, leaf 4597)],
  branch [(0, leaf 4615), (1, leaf 4599)],
  branch [(0, leaf 4624), (128, leaf 4625)],
  branch [(0, leaf 4626), (1, leaf 4627)],
  branch [(0, leaf 4628), (1, leaf 4629), (3, leaf 4630), (7, leaf 4631), (15, leaf 4632)],
  branch [(0, leaf 4633), (1, leaf 4634), (3, leaf 4635), (7, leaf 4636), (15, leaf 4637)],
  branch [(0, leaf 4638), (1, leaf 4639)],
  branch [(0, leaf 4640), (1, leaf 4641), (3, leaf 4642), (7, leaf 4643), (15, leaf 4644)],
  branch [(0, leaf 4628), (1, leaf 4629), (3, leaf 4630), (7, leaf 4631), (15, leaf 4632)],
  branch [(0, leaf 4645), (1, leaf 4646), (3, leaf 4647), (7, leaf 4648), (15, leaf 4649)],
  branch [(0, leaf 4650), (1, leaf 4651)],
  branch [(0, leaf 4652), (1, leaf 4653), (3, leaf 4654), (7, leaf 4655), (15, leaf 4656)],
  branch [(0, leaf 4657), (1, leaf 4658)],
  branch [(0, leaf 4659), (1, leaf 4627)],
  branch [(0, leaf 4660), (1, leaf 4661)],
  branch [(0, leaf 4662), (1, leaf 4663), (3, leaf 4664), (7, leaf 4665), (15, leaf 4656)],
  branch [(0, leaf 4657), (1, leaf 4658)],
  branch [(0, leaf 4666), (1, leaf 4667)],
  branch [(0, leaf 4668), (1, leaf 4669)],
  branch [(0, leaf 4650), (1, leaf 4651)],
  branch [(0, leaf 4670), (1, leaf 4671), (2, leaf 4672), (3, leaf 4673), (7, leaf 4674), (15, leaf 4656)],
  branch [(0, leaf 4675), (128, leaf 4676), (129, leaf 4677), (131, leaf 4678)],
  branch [(0, leaf 4679), (1, leaf 4680)],
  branch [(0, leaf 4681), (1, leaf 4682)],
  branch [(0, leaf 4683), (1, leaf 4684)],
  branch [(0, leaf 4685), (1, leaf 4686)],
  branch [(0, leaf 4687), (1, leaf 4688)],
  branch [(0, leaf 4689), (1, leaf 4690)],
  branch [(0, leaf 4691), (1, leaf 4692)],
  branch [(0, leaf 4693), (1, leaf 4694)],
  branch [(0, leaf 4695), (1, leaf 4696)],
  branch [(0, leaf 4697), (1, leaf 4698)],
  branch [(0, leaf 4699), (1, leaf 4700)],
  branch [(0, leaf 4701), (1, leaf 4702)],
  branch [(0, leaf 4685), (1, leaf 4703)],
  branch [(0, leaf 4687), (1, leaf 4688)],
  branch [(0, leaf 4704), (1, leaf 4705)],
  branch [(0, leaf 4706), (1, leaf 4707)],
  branch [(0, leaf 4685), (1, leaf 4686)],
  branch [(0, leaf 4708), (1, leaf 4709)],
  branch [(0, leaf 4693), (1, leaf 4694)],
  branch [(0, leaf 4695), (1, leaf 4696)],
  branch [(0, leaf 4699), (1, leaf 4700)],
  branch [(0, leaf 4691), (1, leaf 4692)],
  branch [(0, leaf 4693), (1, leaf 4694)],
  branch [(0, leaf 4695), (1, leaf 4696)],
  branch [(0, leaf 4697), (1, leaf 4698)],
  branch [(0, leaf 4699), (1, leaf 4700)],
  branch [(0, leaf 4701), (1, leaf 4702)],
  branch [(0, leaf 4685), (1, leaf 4703)],
  branch [(0, leaf 4687), (1, leaf 4688)],
  branch [(0, leaf 4704), (1, leaf 4705)],
  branch [(0, leaf 4710), (1, leaf 4709)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 4 8 (catalog8 i) (roots.getD (i - 3328) (leaf 0))

private theorem checked3328_3332 (i : Nat) (hl : 3328 ≤ i) (hh : i < 3332) :
    checkRoot i = true :=
  checkBlock_sound (start := 3328) (count := 4) rfl i hl hh
private theorem checked3332_3336 (i : Nat) (hl : 3332 ≤ i) (hh : i < 3336) :
    checkRoot i = true :=
  checkBlock_sound (start := 3332) (count := 4) rfl i hl hh
private theorem checked3328_3336 (i : Nat) (hl : 3328 ≤ i) (hh : i < 3336) :
    checkRoot i = true :=
  replay_split checked3328_3332 checked3332_3336 i hl hh
private theorem checked3336_3340 (i : Nat) (hl : 3336 ≤ i) (hh : i < 3340) :
    checkRoot i = true :=
  checkBlock_sound (start := 3336) (count := 4) rfl i hl hh
private theorem checked3340_3344 (i : Nat) (hl : 3340 ≤ i) (hh : i < 3344) :
    checkRoot i = true :=
  checkBlock_sound (start := 3340) (count := 4) rfl i hl hh
private theorem checked3336_3344 (i : Nat) (hl : 3336 ≤ i) (hh : i < 3344) :
    checkRoot i = true :=
  replay_split checked3336_3340 checked3340_3344 i hl hh
private theorem checked3328_3344 (i : Nat) (hl : 3328 ≤ i) (hh : i < 3344) :
    checkRoot i = true :=
  replay_split checked3328_3336 checked3336_3344 i hl hh
private theorem checked3344_3348 (i : Nat) (hl : 3344 ≤ i) (hh : i < 3348) :
    checkRoot i = true :=
  checkBlock_sound (start := 3344) (count := 4) rfl i hl hh
private theorem checked3348_3352 (i : Nat) (hl : 3348 ≤ i) (hh : i < 3352) :
    checkRoot i = true :=
  checkBlock_sound (start := 3348) (count := 4) rfl i hl hh
private theorem checked3344_3352 (i : Nat) (hl : 3344 ≤ i) (hh : i < 3352) :
    checkRoot i = true :=
  replay_split checked3344_3348 checked3348_3352 i hl hh
private theorem checked3352_3356 (i : Nat) (hl : 3352 ≤ i) (hh : i < 3356) :
    checkRoot i = true :=
  checkBlock_sound (start := 3352) (count := 4) rfl i hl hh
private theorem checked3356_3360 (i : Nat) (hl : 3356 ≤ i) (hh : i < 3360) :
    checkRoot i = true :=
  checkBlock_sound (start := 3356) (count := 4) rfl i hl hh
private theorem checked3352_3360 (i : Nat) (hl : 3352 ≤ i) (hh : i < 3360) :
    checkRoot i = true :=
  replay_split checked3352_3356 checked3356_3360 i hl hh
private theorem checked3344_3360 (i : Nat) (hl : 3344 ≤ i) (hh : i < 3360) :
    checkRoot i = true :=
  replay_split checked3344_3352 checked3352_3360 i hl hh
private theorem checked3328_3360 (i : Nat) (hl : 3328 ≤ i) (hh : i < 3360) :
    checkRoot i = true :=
  replay_split checked3328_3344 checked3344_3360 i hl hh
private theorem checked3360_3364 (i : Nat) (hl : 3360 ≤ i) (hh : i < 3364) :
    checkRoot i = true :=
  checkBlock_sound (start := 3360) (count := 4) rfl i hl hh
private theorem checked3364_3368 (i : Nat) (hl : 3364 ≤ i) (hh : i < 3368) :
    checkRoot i = true :=
  checkBlock_sound (start := 3364) (count := 4) rfl i hl hh
private theorem checked3360_3368 (i : Nat) (hl : 3360 ≤ i) (hh : i < 3368) :
    checkRoot i = true :=
  replay_split checked3360_3364 checked3364_3368 i hl hh
private theorem checked3368_3372 (i : Nat) (hl : 3368 ≤ i) (hh : i < 3372) :
    checkRoot i = true :=
  checkBlock_sound (start := 3368) (count := 4) rfl i hl hh
private theorem checked3372_3376 (i : Nat) (hl : 3372 ≤ i) (hh : i < 3376) :
    checkRoot i = true :=
  checkBlock_sound (start := 3372) (count := 4) rfl i hl hh
private theorem checked3368_3376 (i : Nat) (hl : 3368 ≤ i) (hh : i < 3376) :
    checkRoot i = true :=
  replay_split checked3368_3372 checked3372_3376 i hl hh
private theorem checked3360_3376 (i : Nat) (hl : 3360 ≤ i) (hh : i < 3376) :
    checkRoot i = true :=
  replay_split checked3360_3368 checked3368_3376 i hl hh
private theorem checked3376_3380 (i : Nat) (hl : 3376 ≤ i) (hh : i < 3380) :
    checkRoot i = true :=
  checkBlock_sound (start := 3376) (count := 4) rfl i hl hh
private theorem checked3380_3384 (i : Nat) (hl : 3380 ≤ i) (hh : i < 3384) :
    checkRoot i = true :=
  checkBlock_sound (start := 3380) (count := 4) rfl i hl hh
private theorem checked3376_3384 (i : Nat) (hl : 3376 ≤ i) (hh : i < 3384) :
    checkRoot i = true :=
  replay_split checked3376_3380 checked3380_3384 i hl hh
private theorem checked3384_3388 (i : Nat) (hl : 3384 ≤ i) (hh : i < 3388) :
    checkRoot i = true :=
  checkBlock_sound (start := 3384) (count := 4) rfl i hl hh
private theorem checked3388_3392 (i : Nat) (hl : 3388 ≤ i) (hh : i < 3392) :
    checkRoot i = true :=
  checkBlock_sound (start := 3388) (count := 4) rfl i hl hh
private theorem checked3384_3392 (i : Nat) (hl : 3384 ≤ i) (hh : i < 3392) :
    checkRoot i = true :=
  replay_split checked3384_3388 checked3388_3392 i hl hh
private theorem checked3376_3392 (i : Nat) (hl : 3376 ≤ i) (hh : i < 3392) :
    checkRoot i = true :=
  replay_split checked3376_3384 checked3384_3392 i hl hh
private theorem checked3360_3392 (i : Nat) (hl : 3360 ≤ i) (hh : i < 3392) :
    checkRoot i = true :=
  replay_split checked3360_3376 checked3376_3392 i hl hh
private theorem checked3328_3392 (i : Nat) (hl : 3328 ≤ i) (hh : i < 3392) :
    checkRoot i = true :=
  replay_split checked3328_3360 checked3360_3392 i hl hh
private theorem checked3392_3396 (i : Nat) (hl : 3392 ≤ i) (hh : i < 3396) :
    checkRoot i = true :=
  checkBlock_sound (start := 3392) (count := 4) rfl i hl hh
private theorem checked3396_3400 (i : Nat) (hl : 3396 ≤ i) (hh : i < 3400) :
    checkRoot i = true :=
  checkBlock_sound (start := 3396) (count := 4) rfl i hl hh
private theorem checked3392_3400 (i : Nat) (hl : 3392 ≤ i) (hh : i < 3400) :
    checkRoot i = true :=
  replay_split checked3392_3396 checked3396_3400 i hl hh
private theorem checked3400_3404 (i : Nat) (hl : 3400 ≤ i) (hh : i < 3404) :
    checkRoot i = true :=
  checkBlock_sound (start := 3400) (count := 4) rfl i hl hh
private theorem checked3404_3408 (i : Nat) (hl : 3404 ≤ i) (hh : i < 3408) :
    checkRoot i = true :=
  checkBlock_sound (start := 3404) (count := 4) rfl i hl hh
private theorem checked3400_3408 (i : Nat) (hl : 3400 ≤ i) (hh : i < 3408) :
    checkRoot i = true :=
  replay_split checked3400_3404 checked3404_3408 i hl hh
private theorem checked3392_3408 (i : Nat) (hl : 3392 ≤ i) (hh : i < 3408) :
    checkRoot i = true :=
  replay_split checked3392_3400 checked3400_3408 i hl hh
private theorem checked3408_3412 (i : Nat) (hl : 3408 ≤ i) (hh : i < 3412) :
    checkRoot i = true :=
  checkBlock_sound (start := 3408) (count := 4) rfl i hl hh
private theorem checked3412_3416 (i : Nat) (hl : 3412 ≤ i) (hh : i < 3416) :
    checkRoot i = true :=
  checkBlock_sound (start := 3412) (count := 4) rfl i hl hh
private theorem checked3408_3416 (i : Nat) (hl : 3408 ≤ i) (hh : i < 3416) :
    checkRoot i = true :=
  replay_split checked3408_3412 checked3412_3416 i hl hh
private theorem checked3416_3420 (i : Nat) (hl : 3416 ≤ i) (hh : i < 3420) :
    checkRoot i = true :=
  checkBlock_sound (start := 3416) (count := 4) rfl i hl hh
private theorem checked3420_3424 (i : Nat) (hl : 3420 ≤ i) (hh : i < 3424) :
    checkRoot i = true :=
  checkBlock_sound (start := 3420) (count := 4) rfl i hl hh
private theorem checked3416_3424 (i : Nat) (hl : 3416 ≤ i) (hh : i < 3424) :
    checkRoot i = true :=
  replay_split checked3416_3420 checked3420_3424 i hl hh
private theorem checked3408_3424 (i : Nat) (hl : 3408 ≤ i) (hh : i < 3424) :
    checkRoot i = true :=
  replay_split checked3408_3416 checked3416_3424 i hl hh
private theorem checked3392_3424 (i : Nat) (hl : 3392 ≤ i) (hh : i < 3424) :
    checkRoot i = true :=
  replay_split checked3392_3408 checked3408_3424 i hl hh
private theorem checked3424_3428 (i : Nat) (hl : 3424 ≤ i) (hh : i < 3428) :
    checkRoot i = true :=
  checkBlock_sound (start := 3424) (count := 4) rfl i hl hh
private theorem checked3428_3432 (i : Nat) (hl : 3428 ≤ i) (hh : i < 3432) :
    checkRoot i = true :=
  checkBlock_sound (start := 3428) (count := 4) rfl i hl hh
private theorem checked3424_3432 (i : Nat) (hl : 3424 ≤ i) (hh : i < 3432) :
    checkRoot i = true :=
  replay_split checked3424_3428 checked3428_3432 i hl hh
private theorem checked3432_3436 (i : Nat) (hl : 3432 ≤ i) (hh : i < 3436) :
    checkRoot i = true :=
  checkBlock_sound (start := 3432) (count := 4) rfl i hl hh
private theorem checked3436_3440 (i : Nat) (hl : 3436 ≤ i) (hh : i < 3440) :
    checkRoot i = true :=
  checkBlock_sound (start := 3436) (count := 4) rfl i hl hh
private theorem checked3432_3440 (i : Nat) (hl : 3432 ≤ i) (hh : i < 3440) :
    checkRoot i = true :=
  replay_split checked3432_3436 checked3436_3440 i hl hh
private theorem checked3424_3440 (i : Nat) (hl : 3424 ≤ i) (hh : i < 3440) :
    checkRoot i = true :=
  replay_split checked3424_3432 checked3432_3440 i hl hh
private theorem checked3440_3444 (i : Nat) (hl : 3440 ≤ i) (hh : i < 3444) :
    checkRoot i = true :=
  checkBlock_sound (start := 3440) (count := 4) rfl i hl hh
private theorem checked3444_3448 (i : Nat) (hl : 3444 ≤ i) (hh : i < 3448) :
    checkRoot i = true :=
  checkBlock_sound (start := 3444) (count := 4) rfl i hl hh
private theorem checked3440_3448 (i : Nat) (hl : 3440 ≤ i) (hh : i < 3448) :
    checkRoot i = true :=
  replay_split checked3440_3444 checked3444_3448 i hl hh
private theorem checked3448_3452 (i : Nat) (hl : 3448 ≤ i) (hh : i < 3452) :
    checkRoot i = true :=
  checkBlock_sound (start := 3448) (count := 4) rfl i hl hh
private theorem checked3452_3456 (i : Nat) (hl : 3452 ≤ i) (hh : i < 3456) :
    checkRoot i = true :=
  checkBlock_sound (start := 3452) (count := 4) rfl i hl hh
private theorem checked3448_3456 (i : Nat) (hl : 3448 ≤ i) (hh : i < 3456) :
    checkRoot i = true :=
  replay_split checked3448_3452 checked3452_3456 i hl hh
private theorem checked3440_3456 (i : Nat) (hl : 3440 ≤ i) (hh : i < 3456) :
    checkRoot i = true :=
  replay_split checked3440_3448 checked3448_3456 i hl hh
private theorem checked3424_3456 (i : Nat) (hl : 3424 ≤ i) (hh : i < 3456) :
    checkRoot i = true :=
  replay_split checked3424_3440 checked3440_3456 i hl hh
private theorem checked3392_3456 (i : Nat) (hl : 3392 ≤ i) (hh : i < 3456) :
    checkRoot i = true :=
  replay_split checked3392_3424 checked3424_3456 i hl hh
private theorem checked3328_3456 (i : Nat) (hl : 3328 ≤ i) (hh : i < 3456) :
    checkRoot i = true :=
  replay_split checked3328_3392 checked3392_3456 i hl hh

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 3328 ≤ i)
    (hh : i < 3456) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked3328_3456 i hl hh)

set_option linter.style.longLine.maxLineLength 107

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots3328
