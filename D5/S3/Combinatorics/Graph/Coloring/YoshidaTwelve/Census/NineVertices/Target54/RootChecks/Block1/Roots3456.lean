/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block1/Roots3456
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block1/Roots3456.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Data

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots3456

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 4708), (1, leaf 4709)],
  branch [(0, leaf 4693), (1, leaf 4694)],
  branch [(0, leaf 4695), (1, leaf 4696)],
  branch [(0, leaf 4699), (1, leaf 4700)],
  branch [(0, leaf 4711), (128, leaf 4712)],
  branch [(0, leaf 4713), (1, leaf 4714)],
  branch [(0, leaf 4715), (1, leaf 4716), (3, leaf 4717), (7, leaf 4718), (15, leaf 4719)],
  branch [(0, leaf 4720), (1, leaf 4721)],
  branch [(0, leaf 4722), (1, leaf 4723)],
  branch [(0, leaf 4724), (1, leaf 4725)],
  branch [(0, leaf 4726), (1, leaf 4727), (3, leaf 4728), (7, leaf 4729), (15, leaf 4730)],
  branch [(0, leaf 4731), (1, leaf 4732)],
  branch [(0, leaf 4733), (1, leaf 4734), (3, leaf 4735), (7, leaf 4736), (15, leaf 4737)],
  branch [(0, leaf 4738), (1, leaf 4739)],
  branch [(0, leaf 4713), (1, leaf 4714)],
  branch [(0, leaf 4740), (1, leaf 4741), (3, leaf 4742), (7, leaf 4743), (15, leaf 4719)],
  branch [(0, leaf 4720), (1, leaf 4721)],
  branch [(0, leaf 4722), (1, leaf 4744)],
  branch [(0, leaf 4745), (1, leaf 4746)],
  branch [(0, leaf 4713), (1, leaf 4714)],
  branch [(0, leaf 4747), (1, leaf 4748), (3, leaf 4749), (7, leaf 4750), (15, leaf 4719)],
  branch [(0, leaf 4720), (1, leaf 4721)],
  branch [(0, leaf 4722), (1, leaf 4744)],
  branch [(0, leaf 4715), (1, leaf 4716), (3, leaf 4717), (7, leaf 4718), (15, leaf 4719)],
  branch [(0, leaf 4722), (1, leaf 4723)],
  branch [(0, leaf 4733), (1, leaf 4734), (3, leaf 4735), (7, leaf 4736), (15, leaf 4737)],
  branch [(0, leaf 4751), (1, leaf 4752)],
  branch [(0, leaf 4738), (1, leaf 4739)],
  branch [(0, leaf 4713), (1, leaf 4714)],
  branch [(0, leaf 4753), (1, leaf 4754), (2, leaf 4755), (3, leaf 4756), (7, leaf 4757), (15, leaf 4719)],
  branch [(0, leaf 4722), (1, leaf 4744)],
  branch [(0, leaf 4758), (128, leaf 4759), (129, leaf 4760), (131, leaf 4761)],
  branch [(0, leaf 4762), (1, leaf 4763), (3, leaf 4764), (7, leaf 4765), (15, leaf 4766)],
  branch [(0, leaf 4767), (1, leaf 4768), (3, leaf 4769), (7, leaf 4770), (15, leaf 4771)],
  branch [(0, leaf 4772), (1, leaf 4773)],
  branch [(0, leaf 4762), (1, leaf 4763), (3, leaf 4764), (7, leaf 4765), (15, leaf 4766)],
  branch [(0, leaf 4774), (1, leaf 4775)],
  branch [(0, leaf 4776), (1, leaf 4777)],
  branch [(0, leaf 4767), (1, leaf 4768), (3, leaf 4769), (7, leaf 4770), (15, leaf 4771)],
  branch [(0, leaf 4778), (1, leaf 4779), (3, leaf 4780), (7, leaf 4781), (15, leaf 4782)],
  branch [(0, leaf 4783), (1, leaf 4784)],
  branch [(0, leaf 4785), (1, leaf 4577)],
  branch [(0, leaf 4772), (1, leaf 4773)],
  branch [(0, leaf 4786), (1, leaf 4787), (3, leaf 4788), (7, leaf 4789), (15, leaf 4766)],
  branch [(0, leaf 4774), (1, leaf 4790)],
  branch [(0, leaf 4791), (1, leaf 4792)],
  branch [(0, leaf 4793), (1, leaf 4794)],
  branch [(0, leaf 4795), (1, leaf 4796), (3, leaf 4797), (7, leaf 4798), (15, leaf 4766)],
  branch [(0, leaf 4774), (1, leaf 4790)],
  branch [(0, leaf 4791), (1, leaf 4792)],
  branch [(0, leaf 4767), (1, leaf 4768), (3, leaf 4769), (7, leaf 4770), (15, leaf 4771)],
  branch [(0, leaf 4778), (1, leaf 4779), (3, leaf 4780), (7, leaf 4781), (15, leaf 4782)],
  branch [(0, leaf 4783), (1, leaf 4784)],
  branch [(0, leaf 4799), (1, leaf 4800)],
  branch [(0, leaf 4801), (1, leaf 4802)],
  branch [(0, leaf 4785), (1, leaf 4577)],
  branch [(0, leaf 4803), (1, leaf 4804), (2, leaf 4587), (3, leaf 4805), (7, leaf 4806), (15, leaf 4766)],
  branch [(0, leaf 4774), (1, leaf 4790)],
  branch [(0, leaf 4791), (1, leaf 4792)],
  branch [(0, leaf 4807), (128, leaf 4808), (129, leaf 4809), (131, leaf 4810)],
  branch [(0, leaf 4811), (1, leaf 4812)],
  branch [(0, leaf 4813), (1, leaf 4814)],
  branch [(0, leaf 4815), (1, leaf 4816)],
  branch [(0, leaf 4817), (1, leaf 4818)],
  branch [(0, leaf 4819), (1, leaf 4698)],
  branch [(0, leaf 4820), (1, leaf 4812)],
  branch [(0, leaf 4817), (1, leaf 4818)],
  branch [(0, leaf 4817), (1, leaf 4818)],
  branch [(0, leaf 4821), (1, leaf 4822)],
  branch [(0, leaf 4813), (1, leaf 4814)],
  branch [(0, leaf 4823), (1, leaf 4684)],
  branch [(0, leaf 4824), (1, leaf 4816)],
  branch [(0, leaf 4815), (1, leaf 4816)],
  branch [(0, leaf 4825), (1, leaf 4812)],
  branch [(0, leaf 4817), (1, leaf 4818)],
  branch [(0, leaf 4819), (1, leaf 4698)],
  branch [(0, leaf 4826), (1, leaf 4814)],
  branch [(0, leaf 4825), (1, leaf 4812)],
  branch [(0, leaf 4817), (1, leaf 4818)],
  branch [(0, leaf 4817), (1, leaf 4818)],
  branch [(0, leaf 4823), (1, leaf 4827)],
  branch [(0, leaf 4826), (1, leaf 4814)],
  branch [(0, leaf 4813), (1, leaf 4814)],
  branch [(0, leaf 4828), (1, leaf 4816)],
  branch [(0, leaf 4824), (1, leaf 4816)],
  branch [(0, leaf 4825), (1, leaf 4812)],
  branch [(0, leaf 4817), (1, leaf 4818)],
  branch [(0, leaf 4829), (128, leaf 4830)],
  branch [(0, leaf 4831), (1, leaf 4832)],
  branch [(0, leaf 4833), (1, leaf 4832)],
  branch [(0, leaf 4834), (1, leaf 4709)],
  branch [(0, leaf 4835), (1, leaf 4836)],
  branch [(0, leaf 4837), (1, leaf 4838)],
  branch [(0, leaf 4831), (1, leaf 4832)],
  branch [(0, leaf 4839), (1, leaf 4840)],
  branch [(0, leaf 4835), (1, leaf 4836)],
  branch [(0, leaf 4831), (1, leaf 4832)],
  branch [(0, leaf 4833), (1, leaf 4832)],
  branch [(0, leaf 4841), (1, leaf 4709)],
  branch [(0, leaf 4834), (1, leaf 4709)],
  branch [(0, leaf 4835), (1, leaf 4836)],
  branch [(0, leaf 4837), (1, leaf 4838)],
  branch [(0, leaf 4831), (1, leaf 4832)],
  branch [(0, leaf 4842), (128, leaf 4843)],
  branch [(0, leaf 4844), (1, leaf 4845)],
  branch [(0, leaf 4846), (1, leaf 4847)],
  branch [(0, leaf 4848), (1, leaf 4849)],
  branch [(0, leaf 4850), (1, leaf 4851), (3, leaf 4852), (7, leaf 4853), (15, leaf 4854)],
  branch [(0, leaf 4855), (1, leaf 4856)],
  branch [(0, leaf 4857), (1, leaf 4858)],
  branch [(0, leaf 4844), (1, leaf 4845)],
  branch [(0, leaf 4844), (1, leaf 4845)],
  branch [(0, leaf 4859), (1, leaf 4860), (3, leaf 4861), (7, leaf 4862), (15, leaf 4854)],
  branch [(0, leaf 4844), (1, leaf 4845)],
  branch [(0, leaf 4863), (1, leaf 4864), (3, leaf 4865), (7, leaf 4866), (15, leaf 4867)],
  branch [(0, leaf 4868), (1, leaf 4869)],
  branch [(0, leaf 4848), (1, leaf 4849)],
  branch [(0, leaf 4857), (1, leaf 4858)],
  branch [(0, leaf 4844), (1, leaf 4845)],
  branch [(0, leaf 4870), (1, leaf 4871)],
  branch [(0, leaf 4872), (1, leaf 4816)],
  branch [(0, leaf 4873), (1, leaf 4816)],
  branch [(0, leaf 4874), (1, leaf 4875)],
  branch [(0, leaf 4876), (1, leaf 4877)],
  branch [(0, leaf 4878), (1, leaf 4879)],
  branch [(0, leaf 4870), (1, leaf 4871)],
  branch [(0, leaf 4873), (1, leaf 4816)],
  branch [(0, leaf 4870), (1, leaf 4871)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 4 8 (catalog8 i) (roots.getD (i - 3456) (leaf 0))

private theorem checked3456_3460 (i : Nat) (hl : 3456 ≤ i) (hh : i < 3460) :
    checkRoot i = true :=
  checkBlock_sound (start := 3456) (count := 4) rfl i hl hh
private theorem checked3460_3464 (i : Nat) (hl : 3460 ≤ i) (hh : i < 3464) :
    checkRoot i = true :=
  checkBlock_sound (start := 3460) (count := 4) rfl i hl hh
private theorem checked3456_3464 (i : Nat) (hl : 3456 ≤ i) (hh : i < 3464) :
    checkRoot i = true :=
  replay_split checked3456_3460 checked3460_3464 i hl hh
private theorem checked3464_3468 (i : Nat) (hl : 3464 ≤ i) (hh : i < 3468) :
    checkRoot i = true :=
  checkBlock_sound (start := 3464) (count := 4) rfl i hl hh
private theorem checked3468_3472 (i : Nat) (hl : 3468 ≤ i) (hh : i < 3472) :
    checkRoot i = true :=
  checkBlock_sound (start := 3468) (count := 4) rfl i hl hh
private theorem checked3464_3472 (i : Nat) (hl : 3464 ≤ i) (hh : i < 3472) :
    checkRoot i = true :=
  replay_split checked3464_3468 checked3468_3472 i hl hh
private theorem checked3456_3472 (i : Nat) (hl : 3456 ≤ i) (hh : i < 3472) :
    checkRoot i = true :=
  replay_split checked3456_3464 checked3464_3472 i hl hh
private theorem checked3472_3476 (i : Nat) (hl : 3472 ≤ i) (hh : i < 3476) :
    checkRoot i = true :=
  checkBlock_sound (start := 3472) (count := 4) rfl i hl hh
private theorem checked3476_3480 (i : Nat) (hl : 3476 ≤ i) (hh : i < 3480) :
    checkRoot i = true :=
  checkBlock_sound (start := 3476) (count := 4) rfl i hl hh
private theorem checked3472_3480 (i : Nat) (hl : 3472 ≤ i) (hh : i < 3480) :
    checkRoot i = true :=
  replay_split checked3472_3476 checked3476_3480 i hl hh
private theorem checked3480_3484 (i : Nat) (hl : 3480 ≤ i) (hh : i < 3484) :
    checkRoot i = true :=
  checkBlock_sound (start := 3480) (count := 4) rfl i hl hh
private theorem checked3484_3488 (i : Nat) (hl : 3484 ≤ i) (hh : i < 3488) :
    checkRoot i = true :=
  checkBlock_sound (start := 3484) (count := 4) rfl i hl hh
private theorem checked3480_3488 (i : Nat) (hl : 3480 ≤ i) (hh : i < 3488) :
    checkRoot i = true :=
  replay_split checked3480_3484 checked3484_3488 i hl hh
private theorem checked3472_3488 (i : Nat) (hl : 3472 ≤ i) (hh : i < 3488) :
    checkRoot i = true :=
  replay_split checked3472_3480 checked3480_3488 i hl hh
private theorem checked3456_3488 (i : Nat) (hl : 3456 ≤ i) (hh : i < 3488) :
    checkRoot i = true :=
  replay_split checked3456_3472 checked3472_3488 i hl hh
private theorem checked3488_3492 (i : Nat) (hl : 3488 ≤ i) (hh : i < 3492) :
    checkRoot i = true :=
  checkBlock_sound (start := 3488) (count := 4) rfl i hl hh
private theorem checked3492_3496 (i : Nat) (hl : 3492 ≤ i) (hh : i < 3496) :
    checkRoot i = true :=
  checkBlock_sound (start := 3492) (count := 4) rfl i hl hh
private theorem checked3488_3496 (i : Nat) (hl : 3488 ≤ i) (hh : i < 3496) :
    checkRoot i = true :=
  replay_split checked3488_3492 checked3492_3496 i hl hh
private theorem checked3496_3500 (i : Nat) (hl : 3496 ≤ i) (hh : i < 3500) :
    checkRoot i = true :=
  checkBlock_sound (start := 3496) (count := 4) rfl i hl hh
private theorem checked3500_3504 (i : Nat) (hl : 3500 ≤ i) (hh : i < 3504) :
    checkRoot i = true :=
  checkBlock_sound (start := 3500) (count := 4) rfl i hl hh
private theorem checked3496_3504 (i : Nat) (hl : 3496 ≤ i) (hh : i < 3504) :
    checkRoot i = true :=
  replay_split checked3496_3500 checked3500_3504 i hl hh
private theorem checked3488_3504 (i : Nat) (hl : 3488 ≤ i) (hh : i < 3504) :
    checkRoot i = true :=
  replay_split checked3488_3496 checked3496_3504 i hl hh
private theorem checked3504_3508 (i : Nat) (hl : 3504 ≤ i) (hh : i < 3508) :
    checkRoot i = true :=
  checkBlock_sound (start := 3504) (count := 4) rfl i hl hh
private theorem checked3508_3512 (i : Nat) (hl : 3508 ≤ i) (hh : i < 3512) :
    checkRoot i = true :=
  checkBlock_sound (start := 3508) (count := 4) rfl i hl hh
private theorem checked3504_3512 (i : Nat) (hl : 3504 ≤ i) (hh : i < 3512) :
    checkRoot i = true :=
  replay_split checked3504_3508 checked3508_3512 i hl hh
private theorem checked3512_3516 (i : Nat) (hl : 3512 ≤ i) (hh : i < 3516) :
    checkRoot i = true :=
  checkBlock_sound (start := 3512) (count := 4) rfl i hl hh
private theorem checked3516_3520 (i : Nat) (hl : 3516 ≤ i) (hh : i < 3520) :
    checkRoot i = true :=
  checkBlock_sound (start := 3516) (count := 4) rfl i hl hh
private theorem checked3512_3520 (i : Nat) (hl : 3512 ≤ i) (hh : i < 3520) :
    checkRoot i = true :=
  replay_split checked3512_3516 checked3516_3520 i hl hh
private theorem checked3504_3520 (i : Nat) (hl : 3504 ≤ i) (hh : i < 3520) :
    checkRoot i = true :=
  replay_split checked3504_3512 checked3512_3520 i hl hh
private theorem checked3488_3520 (i : Nat) (hl : 3488 ≤ i) (hh : i < 3520) :
    checkRoot i = true :=
  replay_split checked3488_3504 checked3504_3520 i hl hh
private theorem checked3456_3520 (i : Nat) (hl : 3456 ≤ i) (hh : i < 3520) :
    checkRoot i = true :=
  replay_split checked3456_3488 checked3488_3520 i hl hh
private theorem checked3520_3524 (i : Nat) (hl : 3520 ≤ i) (hh : i < 3524) :
    checkRoot i = true :=
  checkBlock_sound (start := 3520) (count := 4) rfl i hl hh
private theorem checked3524_3528 (i : Nat) (hl : 3524 ≤ i) (hh : i < 3528) :
    checkRoot i = true :=
  checkBlock_sound (start := 3524) (count := 4) rfl i hl hh
private theorem checked3520_3528 (i : Nat) (hl : 3520 ≤ i) (hh : i < 3528) :
    checkRoot i = true :=
  replay_split checked3520_3524 checked3524_3528 i hl hh
private theorem checked3528_3532 (i : Nat) (hl : 3528 ≤ i) (hh : i < 3532) :
    checkRoot i = true :=
  checkBlock_sound (start := 3528) (count := 4) rfl i hl hh
private theorem checked3532_3536 (i : Nat) (hl : 3532 ≤ i) (hh : i < 3536) :
    checkRoot i = true :=
  checkBlock_sound (start := 3532) (count := 4) rfl i hl hh
private theorem checked3528_3536 (i : Nat) (hl : 3528 ≤ i) (hh : i < 3536) :
    checkRoot i = true :=
  replay_split checked3528_3532 checked3532_3536 i hl hh
private theorem checked3520_3536 (i : Nat) (hl : 3520 ≤ i) (hh : i < 3536) :
    checkRoot i = true :=
  replay_split checked3520_3528 checked3528_3536 i hl hh
private theorem checked3536_3540 (i : Nat) (hl : 3536 ≤ i) (hh : i < 3540) :
    checkRoot i = true :=
  checkBlock_sound (start := 3536) (count := 4) rfl i hl hh
private theorem checked3540_3544 (i : Nat) (hl : 3540 ≤ i) (hh : i < 3544) :
    checkRoot i = true :=
  checkBlock_sound (start := 3540) (count := 4) rfl i hl hh
private theorem checked3536_3544 (i : Nat) (hl : 3536 ≤ i) (hh : i < 3544) :
    checkRoot i = true :=
  replay_split checked3536_3540 checked3540_3544 i hl hh
private theorem checked3544_3548 (i : Nat) (hl : 3544 ≤ i) (hh : i < 3548) :
    checkRoot i = true :=
  checkBlock_sound (start := 3544) (count := 4) rfl i hl hh
private theorem checked3548_3552 (i : Nat) (hl : 3548 ≤ i) (hh : i < 3552) :
    checkRoot i = true :=
  checkBlock_sound (start := 3548) (count := 4) rfl i hl hh
private theorem checked3544_3552 (i : Nat) (hl : 3544 ≤ i) (hh : i < 3552) :
    checkRoot i = true :=
  replay_split checked3544_3548 checked3548_3552 i hl hh
private theorem checked3536_3552 (i : Nat) (hl : 3536 ≤ i) (hh : i < 3552) :
    checkRoot i = true :=
  replay_split checked3536_3544 checked3544_3552 i hl hh
private theorem checked3520_3552 (i : Nat) (hl : 3520 ≤ i) (hh : i < 3552) :
    checkRoot i = true :=
  replay_split checked3520_3536 checked3536_3552 i hl hh
private theorem checked3552_3556 (i : Nat) (hl : 3552 ≤ i) (hh : i < 3556) :
    checkRoot i = true :=
  checkBlock_sound (start := 3552) (count := 4) rfl i hl hh
private theorem checked3556_3560 (i : Nat) (hl : 3556 ≤ i) (hh : i < 3560) :
    checkRoot i = true :=
  checkBlock_sound (start := 3556) (count := 4) rfl i hl hh
private theorem checked3552_3560 (i : Nat) (hl : 3552 ≤ i) (hh : i < 3560) :
    checkRoot i = true :=
  replay_split checked3552_3556 checked3556_3560 i hl hh
private theorem checked3560_3564 (i : Nat) (hl : 3560 ≤ i) (hh : i < 3564) :
    checkRoot i = true :=
  checkBlock_sound (start := 3560) (count := 4) rfl i hl hh
private theorem checked3564_3568 (i : Nat) (hl : 3564 ≤ i) (hh : i < 3568) :
    checkRoot i = true :=
  checkBlock_sound (start := 3564) (count := 4) rfl i hl hh
private theorem checked3560_3568 (i : Nat) (hl : 3560 ≤ i) (hh : i < 3568) :
    checkRoot i = true :=
  replay_split checked3560_3564 checked3564_3568 i hl hh
private theorem checked3552_3568 (i : Nat) (hl : 3552 ≤ i) (hh : i < 3568) :
    checkRoot i = true :=
  replay_split checked3552_3560 checked3560_3568 i hl hh
private theorem checked3568_3572 (i : Nat) (hl : 3568 ≤ i) (hh : i < 3572) :
    checkRoot i = true :=
  checkBlock_sound (start := 3568) (count := 4) rfl i hl hh
private theorem checked3572_3576 (i : Nat) (hl : 3572 ≤ i) (hh : i < 3576) :
    checkRoot i = true :=
  checkBlock_sound (start := 3572) (count := 4) rfl i hl hh
private theorem checked3568_3576 (i : Nat) (hl : 3568 ≤ i) (hh : i < 3576) :
    checkRoot i = true :=
  replay_split checked3568_3572 checked3572_3576 i hl hh
private theorem checked3576_3580 (i : Nat) (hl : 3576 ≤ i) (hh : i < 3580) :
    checkRoot i = true :=
  checkBlock_sound (start := 3576) (count := 4) rfl i hl hh
private theorem checked3580_3584 (i : Nat) (hl : 3580 ≤ i) (hh : i < 3584) :
    checkRoot i = true :=
  checkBlock_sound (start := 3580) (count := 4) rfl i hl hh
private theorem checked3576_3584 (i : Nat) (hl : 3576 ≤ i) (hh : i < 3584) :
    checkRoot i = true :=
  replay_split checked3576_3580 checked3580_3584 i hl hh
private theorem checked3568_3584 (i : Nat) (hl : 3568 ≤ i) (hh : i < 3584) :
    checkRoot i = true :=
  replay_split checked3568_3576 checked3576_3584 i hl hh
private theorem checked3552_3584 (i : Nat) (hl : 3552 ≤ i) (hh : i < 3584) :
    checkRoot i = true :=
  replay_split checked3552_3568 checked3568_3584 i hl hh
private theorem checked3520_3584 (i : Nat) (hl : 3520 ≤ i) (hh : i < 3584) :
    checkRoot i = true :=
  replay_split checked3520_3552 checked3552_3584 i hl hh
private theorem checked3456_3584 (i : Nat) (hl : 3456 ≤ i) (hh : i < 3584) :
    checkRoot i = true :=
  replay_split checked3456_3520 checked3520_3584 i hl hh

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 3456 ≤ i)
    (hh : i < 3584) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked3456_3584 i hl hh)

set_option linter.style.longLine.maxLineLength 107

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots3456
