/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block2/Roots4480
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block2/Roots4480.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots4480

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 4768), (1, leaf 4769)],
  branch [(0, leaf 4764), (1, leaf 4765)],
  branch [(0, leaf 4764), (1, leaf 4765)],
  branch [(0, leaf 4766), (1, leaf 4752)],
  branch [(0, leaf 4764), (1, leaf 4765)],
  branch [(0, leaf 4716), (1, leaf 4717)],
  branch [(0, leaf 4722), (1, leaf 4723)],
  branch [(0, leaf 4704), (1, leaf 4705)],
  branch [(0, leaf 4770), (1, leaf 4771), (3, leaf 4772), (7, leaf 4773), (15, leaf 4703)],
  branch [(0, leaf 4704), (1, leaf 4705)],
  branch [(0, leaf 4722), (1, leaf 4723)],
  branch [(0, leaf 4704), (1, leaf 4705)],
  branch [(0, leaf 4747), (1, leaf 4746)],
  branch [(0, leaf 4747), (1, leaf 4746)],
  branch [(0, leaf 4734), (1, leaf 4735)],
  branch [(0, leaf 4738), (1, leaf 4739)],
  branch [(0, leaf 4734), (1, leaf 4735)],
  branch [(0, leaf 4736), (1, leaf 4737)],
  branch [(0, leaf 4747), (1, leaf 4746)],
  branch [(0, leaf 4774), (1, leaf 4775)],
  branch [(0, leaf 4774), (1, leaf 4775)],
  branch [(0, leaf 4776), (1, leaf 4777)],
  branch [(0, leaf 4778), (1, leaf 4779)],
  branch [(0, leaf 4780), (1, leaf 4781)],
  branch [(0, leaf 4782), (1, leaf 4783)],
  branch [(0, leaf 4774), (1, leaf 4775)],
  branch [(0, leaf 4782), (1, leaf 4783)],
  branch [(0, leaf 4751), (1, leaf 4752)],
  branch [(0, leaf 4784), (1, leaf 4754)],
  branch [(0, leaf 4757), (1, leaf 4758)],
  branch [(0, leaf 4784), (1, leaf 4754)],
  branch [(0, leaf 4751), (1, leaf 4752)],
  branch [(0, leaf 4785), (1, leaf 4786), (3, leaf 4787), (7, leaf 4788), (15, leaf 4789)],
  branch [(0, leaf 4790), (1, leaf 4761)],
  branch [(0, leaf 4791), (1, leaf 4792)],
  branch [(0, leaf 4793), (1, leaf 4752)],
  branch [(0, leaf 4793), (1, leaf 4752)],
  branch [(0, leaf 4794), (1, leaf 4795)],
  branch [(0, leaf 4763), (1, leaf 4752)],
  branch [(0, leaf 4796), (1, leaf 4797)],
  branch [(0, leaf 4798), (1, leaf 4799)],
  branch [(0, leaf 4796), (1, leaf 4797)],
  branch [(0, leaf 4800), (1, leaf 4801)],
  branch [(0, leaf 4802), (1, leaf 4803)],
  branch [(0, leaf 4800), (1, leaf 4801)],
  branch [(0, leaf 4796), (1, leaf 4797)],
  branch [(0, leaf 4800), (1, leaf 4801)],
  branch [(0, leaf 4802), (1, leaf 4803)],
  branch [(0, leaf 4800), (1, leaf 4801)],
  branch [(0, leaf 4802), (1, leaf 4803)],
  branch [(0, leaf 4802), (1, leaf 4803)],
  branch [(0, leaf 4371), (1, leaf 4804)],
  branch [(0, leaf 4800), (1, leaf 4801)],
  branch [(0, leaf 4802), (1, leaf 4803)],
  branch [(0, leaf 4802), (1, leaf 4803)],
  branch [(0, leaf 4371), (1, leaf 4804)],
  branch [(0, leaf 4802), (1, leaf 4803)],
  branch [(0, leaf 4371), (1, leaf 4804)],
  branch [(0, leaf 4371), (1, leaf 4805)],
  branch [(0, leaf 4806), (1, leaf 4799)],
  branch [(0, leaf 4798), (1, leaf 4799)],
  branch [(0, leaf 4796), (1, leaf 4797)],
  branch [(0, leaf 4800), (1, leaf 4801)],
  branch [(0, leaf 4802), (1, leaf 4803)],
  branch [(0, leaf 4798), (1, leaf 4799)],
  branch [(0, leaf 4796), (1, leaf 4797)],
  branch [(0, leaf 4800), (1, leaf 4801)],
  branch [(0, leaf 4802), (1, leaf 4803)],
  branch [(0, leaf 4796), (1, leaf 4797)],
  branch [(0, leaf 4800), (1, leaf 4801)],
  branch [(0, leaf 4802), (1, leaf 4803)],
  branch [(0, leaf 4800), (1, leaf 4801)],
  branch [(0, leaf 4802), (1, leaf 4803)],
  branch [(0, leaf 4802), (1, leaf 4803)],
  branch [(0, leaf 4371), (1, leaf 4804)],
  branch [(0, leaf 4807), (1, leaf 4799)],
  branch [(0, leaf 4806), (1, leaf 4799)],
  branch [(0, leaf 4798), (1, leaf 4799)],
  branch [(0, leaf 4796), (1, leaf 4797)],
  branch [(0, leaf 4800), (1, leaf 4801)],
  branch [(0, leaf 4802), (1, leaf 4803)],
  branch [(0, leaf 4808), (128, leaf 4809)],
  branch [(0, leaf 4810), (1, leaf 4811)],
  branch [(0, leaf 4812), (1, leaf 4811)],
  branch [(0, leaf 4813), (1, leaf 4814)],
  branch [(0, leaf 4815), (1, leaf 4816)],
  branch [(0, leaf 4813), (1, leaf 4814)],
  branch [(0, leaf 4817), (1, leaf 4811)],
  branch [(0, leaf 4812), (1, leaf 4811)],
  branch [(0, leaf 4810), (1, leaf 4811)],
  branch [(0, leaf 4812), (1, leaf 4811)],
  branch [(0, leaf 4813), (1, leaf 4814)],
  branch [(0, leaf 4815), (1, leaf 4816)],
  branch [(0, leaf 4813), (1, leaf 4814)],
  branch [(0, leaf 4807), (1, leaf 4811)],
  branch [(0, leaf 4817), (1, leaf 4811)],
  branch [(0, leaf 4812), (1, leaf 4811)],
  branch [(0, leaf 4818), (128, leaf 4819)],
  branch [(0, leaf 4798), (1, leaf 4799)],
  branch [(0, leaf 4796), (1, leaf 4797)],
  branch [(0, leaf 4802), (1, leaf 4803)],
  branch [(0, leaf 4796), (1, leaf 4797)],
  branch [(0, leaf 4800), (1, leaf 4801)],
  branch [(0, leaf 4802), (1, leaf 4803)],
  branch [(0, leaf 4448), (1, leaf 4804)],
  branch [(0, leaf 4807), (1, leaf 4799)],
  branch [(0, leaf 4798), (1, leaf 4799)],
  branch [(0, leaf 4820), (1, leaf 4821)],
  branch [(0, leaf 4822), (1, leaf 4821)],
  branch [(0, leaf 4823), (1, leaf 4821)],
  branch [(0, leaf 4824), (1, leaf 4825)],
  branch [(0, leaf 4826), (1, leaf 4827)],
  branch [(0, leaf 4826), (1, leaf 4827)],
  branch [(0, leaf 4823), (1, leaf 4821)],
  branch [(0, leaf 4828), (1, leaf 4821)],
  branch [(0, leaf 4822), (1, leaf 4821)],
  branch [(0, leaf 4824), (1, leaf 4825)],
  branch [(0, leaf 4826), (1, leaf 4827)],
  branch [(0, leaf 4829), (128, leaf 4819)],
  branch [(0, leaf 4830), (1, leaf 4831)],
  branch [(0, leaf 4832), (1, leaf 4833)],
  branch [(0, leaf 4834), (1, leaf 4835)],
  branch [(0, leaf 4836), (1, leaf 4831)],
  branch [(0, leaf 4820), (1, leaf 4837)],
  branch [(0, leaf 4823), (1, leaf 4838)],
  branch [(0, leaf 4839), (1, leaf 4840)],
  branch [(0, leaf 4841), (1, leaf 4827)],
  branch [(0, leaf 4841), (1, leaf 4827)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 4 8 (catalog8 i) (roots.getD (i - 4480) (leaf 0))

private theorem checked4480_4484 (i : Nat) (hl : 4480 ≤ i) (hh : i < 4484) :
    checkRoot i = true :=
  checkBlock_sound (start := 4480) (count := 4) rfl i hl hh
private theorem checked4484_4488 (i : Nat) (hl : 4484 ≤ i) (hh : i < 4488) :
    checkRoot i = true :=
  checkBlock_sound (start := 4484) (count := 4) rfl i hl hh
private theorem checked4480_4488 (i : Nat) (hl : 4480 ≤ i) (hh : i < 4488) :
    checkRoot i = true :=
  replay_split checked4480_4484 checked4484_4488 i hl hh
private theorem checked4488_4492 (i : Nat) (hl : 4488 ≤ i) (hh : i < 4492) :
    checkRoot i = true :=
  checkBlock_sound (start := 4488) (count := 4) rfl i hl hh
private theorem checked4492_4496 (i : Nat) (hl : 4492 ≤ i) (hh : i < 4496) :
    checkRoot i = true :=
  checkBlock_sound (start := 4492) (count := 4) rfl i hl hh
private theorem checked4488_4496 (i : Nat) (hl : 4488 ≤ i) (hh : i < 4496) :
    checkRoot i = true :=
  replay_split checked4488_4492 checked4492_4496 i hl hh
private theorem checked4480_4496 (i : Nat) (hl : 4480 ≤ i) (hh : i < 4496) :
    checkRoot i = true :=
  replay_split checked4480_4488 checked4488_4496 i hl hh
private theorem checked4496_4500 (i : Nat) (hl : 4496 ≤ i) (hh : i < 4500) :
    checkRoot i = true :=
  checkBlock_sound (start := 4496) (count := 4) rfl i hl hh
private theorem checked4500_4504 (i : Nat) (hl : 4500 ≤ i) (hh : i < 4504) :
    checkRoot i = true :=
  checkBlock_sound (start := 4500) (count := 4) rfl i hl hh
private theorem checked4496_4504 (i : Nat) (hl : 4496 ≤ i) (hh : i < 4504) :
    checkRoot i = true :=
  replay_split checked4496_4500 checked4500_4504 i hl hh
private theorem checked4504_4508 (i : Nat) (hl : 4504 ≤ i) (hh : i < 4508) :
    checkRoot i = true :=
  checkBlock_sound (start := 4504) (count := 4) rfl i hl hh
private theorem checked4508_4512 (i : Nat) (hl : 4508 ≤ i) (hh : i < 4512) :
    checkRoot i = true :=
  checkBlock_sound (start := 4508) (count := 4) rfl i hl hh
private theorem checked4504_4512 (i : Nat) (hl : 4504 ≤ i) (hh : i < 4512) :
    checkRoot i = true :=
  replay_split checked4504_4508 checked4508_4512 i hl hh
private theorem checked4496_4512 (i : Nat) (hl : 4496 ≤ i) (hh : i < 4512) :
    checkRoot i = true :=
  replay_split checked4496_4504 checked4504_4512 i hl hh
private theorem checked4480_4512 (i : Nat) (hl : 4480 ≤ i) (hh : i < 4512) :
    checkRoot i = true :=
  replay_split checked4480_4496 checked4496_4512 i hl hh
private theorem checked4512_4516 (i : Nat) (hl : 4512 ≤ i) (hh : i < 4516) :
    checkRoot i = true :=
  checkBlock_sound (start := 4512) (count := 4) rfl i hl hh
private theorem checked4516_4520 (i : Nat) (hl : 4516 ≤ i) (hh : i < 4520) :
    checkRoot i = true :=
  checkBlock_sound (start := 4516) (count := 4) rfl i hl hh
private theorem checked4512_4520 (i : Nat) (hl : 4512 ≤ i) (hh : i < 4520) :
    checkRoot i = true :=
  replay_split checked4512_4516 checked4516_4520 i hl hh
private theorem checked4520_4524 (i : Nat) (hl : 4520 ≤ i) (hh : i < 4524) :
    checkRoot i = true :=
  checkBlock_sound (start := 4520) (count := 4) rfl i hl hh
private theorem checked4524_4528 (i : Nat) (hl : 4524 ≤ i) (hh : i < 4528) :
    checkRoot i = true :=
  checkBlock_sound (start := 4524) (count := 4) rfl i hl hh
private theorem checked4520_4528 (i : Nat) (hl : 4520 ≤ i) (hh : i < 4528) :
    checkRoot i = true :=
  replay_split checked4520_4524 checked4524_4528 i hl hh
private theorem checked4512_4528 (i : Nat) (hl : 4512 ≤ i) (hh : i < 4528) :
    checkRoot i = true :=
  replay_split checked4512_4520 checked4520_4528 i hl hh
private theorem checked4528_4532 (i : Nat) (hl : 4528 ≤ i) (hh : i < 4532) :
    checkRoot i = true :=
  checkBlock_sound (start := 4528) (count := 4) rfl i hl hh
private theorem checked4532_4536 (i : Nat) (hl : 4532 ≤ i) (hh : i < 4536) :
    checkRoot i = true :=
  checkBlock_sound (start := 4532) (count := 4) rfl i hl hh
private theorem checked4528_4536 (i : Nat) (hl : 4528 ≤ i) (hh : i < 4536) :
    checkRoot i = true :=
  replay_split checked4528_4532 checked4532_4536 i hl hh
private theorem checked4536_4540 (i : Nat) (hl : 4536 ≤ i) (hh : i < 4540) :
    checkRoot i = true :=
  checkBlock_sound (start := 4536) (count := 4) rfl i hl hh
private theorem checked4540_4544 (i : Nat) (hl : 4540 ≤ i) (hh : i < 4544) :
    checkRoot i = true :=
  checkBlock_sound (start := 4540) (count := 4) rfl i hl hh
private theorem checked4536_4544 (i : Nat) (hl : 4536 ≤ i) (hh : i < 4544) :
    checkRoot i = true :=
  replay_split checked4536_4540 checked4540_4544 i hl hh
private theorem checked4528_4544 (i : Nat) (hl : 4528 ≤ i) (hh : i < 4544) :
    checkRoot i = true :=
  replay_split checked4528_4536 checked4536_4544 i hl hh
private theorem checked4512_4544 (i : Nat) (hl : 4512 ≤ i) (hh : i < 4544) :
    checkRoot i = true :=
  replay_split checked4512_4528 checked4528_4544 i hl hh
private theorem checked4480_4544 (i : Nat) (hl : 4480 ≤ i) (hh : i < 4544) :
    checkRoot i = true :=
  replay_split checked4480_4512 checked4512_4544 i hl hh
private theorem checked4544_4548 (i : Nat) (hl : 4544 ≤ i) (hh : i < 4548) :
    checkRoot i = true :=
  checkBlock_sound (start := 4544) (count := 4) rfl i hl hh
private theorem checked4548_4552 (i : Nat) (hl : 4548 ≤ i) (hh : i < 4552) :
    checkRoot i = true :=
  checkBlock_sound (start := 4548) (count := 4) rfl i hl hh
private theorem checked4544_4552 (i : Nat) (hl : 4544 ≤ i) (hh : i < 4552) :
    checkRoot i = true :=
  replay_split checked4544_4548 checked4548_4552 i hl hh
private theorem checked4552_4556 (i : Nat) (hl : 4552 ≤ i) (hh : i < 4556) :
    checkRoot i = true :=
  checkBlock_sound (start := 4552) (count := 4) rfl i hl hh
private theorem checked4556_4560 (i : Nat) (hl : 4556 ≤ i) (hh : i < 4560) :
    checkRoot i = true :=
  checkBlock_sound (start := 4556) (count := 4) rfl i hl hh
private theorem checked4552_4560 (i : Nat) (hl : 4552 ≤ i) (hh : i < 4560) :
    checkRoot i = true :=
  replay_split checked4552_4556 checked4556_4560 i hl hh
private theorem checked4544_4560 (i : Nat) (hl : 4544 ≤ i) (hh : i < 4560) :
    checkRoot i = true :=
  replay_split checked4544_4552 checked4552_4560 i hl hh
private theorem checked4560_4564 (i : Nat) (hl : 4560 ≤ i) (hh : i < 4564) :
    checkRoot i = true :=
  checkBlock_sound (start := 4560) (count := 4) rfl i hl hh
private theorem checked4564_4568 (i : Nat) (hl : 4564 ≤ i) (hh : i < 4568) :
    checkRoot i = true :=
  checkBlock_sound (start := 4564) (count := 4) rfl i hl hh
private theorem checked4560_4568 (i : Nat) (hl : 4560 ≤ i) (hh : i < 4568) :
    checkRoot i = true :=
  replay_split checked4560_4564 checked4564_4568 i hl hh
private theorem checked4568_4572 (i : Nat) (hl : 4568 ≤ i) (hh : i < 4572) :
    checkRoot i = true :=
  checkBlock_sound (start := 4568) (count := 4) rfl i hl hh
private theorem checked4572_4576 (i : Nat) (hl : 4572 ≤ i) (hh : i < 4576) :
    checkRoot i = true :=
  checkBlock_sound (start := 4572) (count := 4) rfl i hl hh
private theorem checked4568_4576 (i : Nat) (hl : 4568 ≤ i) (hh : i < 4576) :
    checkRoot i = true :=
  replay_split checked4568_4572 checked4572_4576 i hl hh
private theorem checked4560_4576 (i : Nat) (hl : 4560 ≤ i) (hh : i < 4576) :
    checkRoot i = true :=
  replay_split checked4560_4568 checked4568_4576 i hl hh
private theorem checked4544_4576 (i : Nat) (hl : 4544 ≤ i) (hh : i < 4576) :
    checkRoot i = true :=
  replay_split checked4544_4560 checked4560_4576 i hl hh
private theorem checked4576_4580 (i : Nat) (hl : 4576 ≤ i) (hh : i < 4580) :
    checkRoot i = true :=
  checkBlock_sound (start := 4576) (count := 4) rfl i hl hh
private theorem checked4580_4584 (i : Nat) (hl : 4580 ≤ i) (hh : i < 4584) :
    checkRoot i = true :=
  checkBlock_sound (start := 4580) (count := 4) rfl i hl hh
private theorem checked4576_4584 (i : Nat) (hl : 4576 ≤ i) (hh : i < 4584) :
    checkRoot i = true :=
  replay_split checked4576_4580 checked4580_4584 i hl hh
private theorem checked4584_4588 (i : Nat) (hl : 4584 ≤ i) (hh : i < 4588) :
    checkRoot i = true :=
  checkBlock_sound (start := 4584) (count := 4) rfl i hl hh
private theorem checked4588_4592 (i : Nat) (hl : 4588 ≤ i) (hh : i < 4592) :
    checkRoot i = true :=
  checkBlock_sound (start := 4588) (count := 4) rfl i hl hh
private theorem checked4584_4592 (i : Nat) (hl : 4584 ≤ i) (hh : i < 4592) :
    checkRoot i = true :=
  replay_split checked4584_4588 checked4588_4592 i hl hh
private theorem checked4576_4592 (i : Nat) (hl : 4576 ≤ i) (hh : i < 4592) :
    checkRoot i = true :=
  replay_split checked4576_4584 checked4584_4592 i hl hh
private theorem checked4592_4596 (i : Nat) (hl : 4592 ≤ i) (hh : i < 4596) :
    checkRoot i = true :=
  checkBlock_sound (start := 4592) (count := 4) rfl i hl hh
private theorem checked4596_4600 (i : Nat) (hl : 4596 ≤ i) (hh : i < 4600) :
    checkRoot i = true :=
  checkBlock_sound (start := 4596) (count := 4) rfl i hl hh
private theorem checked4592_4600 (i : Nat) (hl : 4592 ≤ i) (hh : i < 4600) :
    checkRoot i = true :=
  replay_split checked4592_4596 checked4596_4600 i hl hh
private theorem checked4600_4604 (i : Nat) (hl : 4600 ≤ i) (hh : i < 4604) :
    checkRoot i = true :=
  checkBlock_sound (start := 4600) (count := 4) rfl i hl hh
private theorem checked4604_4608 (i : Nat) (hl : 4604 ≤ i) (hh : i < 4608) :
    checkRoot i = true :=
  checkBlock_sound (start := 4604) (count := 4) rfl i hl hh
private theorem checked4600_4608 (i : Nat) (hl : 4600 ≤ i) (hh : i < 4608) :
    checkRoot i = true :=
  replay_split checked4600_4604 checked4604_4608 i hl hh
private theorem checked4592_4608 (i : Nat) (hl : 4592 ≤ i) (hh : i < 4608) :
    checkRoot i = true :=
  replay_split checked4592_4600 checked4600_4608 i hl hh
private theorem checked4576_4608 (i : Nat) (hl : 4576 ≤ i) (hh : i < 4608) :
    checkRoot i = true :=
  replay_split checked4576_4592 checked4592_4608 i hl hh
private theorem checked4544_4608 (i : Nat) (hl : 4544 ≤ i) (hh : i < 4608) :
    checkRoot i = true :=
  replay_split checked4544_4576 checked4576_4608 i hl hh
private theorem checked4480_4608 (i : Nat) (hl : 4480 ≤ i) (hh : i < 4608) :
    checkRoot i = true :=
  replay_split checked4480_4544 checked4544_4608 i hl hh

theorem covered (i : Nat) (hl : 4480 ≤ i)
    (hh : i < 4608) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns_checked (YoshidaTen.catalog_bound i) (checked4480_4608 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots4480
