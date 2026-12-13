/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block2/Roots4480
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block2/Roots4480.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Data

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots4480

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 5625), (1, leaf 4836)],
  branch [(0, leaf 5621), (1, leaf 4832)],
  branch [(0, leaf 5621), (1, leaf 4832)],
  branch [(0, leaf 5622), (1, leaf 5623)],
  branch [(0, leaf 5621), (1, leaf 4832)],
  branch [(0, leaf 5626), (1, leaf 4847)],
  branch [(0, leaf 5627), (1, leaf 4849)],
  branch [(0, leaf 5628), (1, leaf 4845)],
  branch [(0, leaf 5541), (1, leaf 5629), (3, leaf 5630), (7, leaf 5631), (15, leaf 4854)],
  branch [(0, leaf 5628), (1, leaf 4845)],
  branch [(0, leaf 5627), (1, leaf 4849)],
  branch [(0, leaf 5628), (1, leaf 4845)],
  branch [(0, leaf 4873), (1, leaf 5592)],
  branch [(0, leaf 4873), (1, leaf 5592)],
  branch [(0, leaf 4878), (1, leaf 5578)],
  branch [(0, leaf 5632), (1, leaf 4875)],
  branch [(0, leaf 4878), (1, leaf 5578)],
  branch [(0, leaf 5579), (1, leaf 5633)],
  branch [(0, leaf 4873), (1, leaf 5592)],
  branch [(0, leaf 5634), (1, leaf 5592)],
  branch [(0, leaf 5634), (1, leaf 5592)],
  branch [(0, leaf 5635), (1, leaf 4888)],
  branch [(0, leaf 5636), (1, leaf 5637)],
  branch [(0, leaf 5638), (1, leaf 4892)],
  branch [(0, leaf 5639), (1, leaf 5640)],
  branch [(0, leaf 5634), (1, leaf 5592)],
  branch [(0, leaf 5639), (1, leaf 5640)],
  branch [(0, leaf 5601), (1, leaf 4904)],
  branch [(0, leaf 5641), (1, leaf 5642)],
  branch [(0, leaf 5643), (1, leaf 4911)],
  branch [(0, leaf 5641), (1, leaf 5642)],
  branch [(0, leaf 5601), (1, leaf 4904)],
  branch [(0, leaf 5644), (1, leaf 5645), (3, leaf 5646), (7, leaf 5647), (15, leaf 5648)],
  branch [(0, leaf 5628), (1, leaf 5649)],
  branch [(0, leaf 5650), (1, leaf 5651)],
  branch [(0, leaf 5652), (1, leaf 5623)],
  branch [(0, leaf 5652), (1, leaf 5623)],
  branch [(0, leaf 5653), (1, leaf 4977)],
  branch [(0, leaf 5654), (1, leaf 4904)],
  branch [(0, leaf 5655), (1, leaf 5656)],
  branch [(0, leaf 5657), (1, leaf 5658)],
  branch [(0, leaf 5659), (1, leaf 5660)],
  branch [(0, leaf 5661), (1, leaf 5662)],
  branch [(0, leaf 5663), (1, leaf 5664)],
  branch [(0, leaf 5665), (1, leaf 5662)],
  branch [(0, leaf 5666), (1, leaf 5667)],
  branch [(0, leaf 5668), (1, leaf 5669)],
  branch [(0, leaf 5670), (1, leaf 5671)],
  branch [(0, leaf 5665), (1, leaf 5669)],
  branch [(0, leaf 5672), (1, leaf 5671)],
  branch [(0, leaf 5673), (1, leaf 5674)],
  branch [(0, leaf 5675), (1, leaf 5676)],
  branch [(0, leaf 5668), (1, leaf 5662)],
  branch [(0, leaf 5670), (1, leaf 5664)],
  branch [(0, leaf 5673), (1, leaf 5674)],
  branch [(0, leaf 5675), (1, leaf 5676)],
  branch [(0, leaf 5673), (1, leaf 5674)],
  branch [(0, leaf 5675), (1, leaf 5676)],
  branch [(0, leaf 5675), (1, leaf 5677)],
  branch [(0, leaf 5678), (1, leaf 5658)],
  branch [(0, leaf 5657), (1, leaf 5658)],
  branch [(0, leaf 5679), (1, leaf 4998)],
  branch [(0, leaf 5665), (1, leaf 5000)],
  branch [(0, leaf 5672), (1, leaf 5002)],
  branch [(0, leaf 5657), (1, leaf 5658)],
  branch [(0, leaf 5679), (1, leaf 4998)],
  branch [(0, leaf 5665), (1, leaf 5000)],
  branch [(0, leaf 5672), (1, leaf 5002)],
  branch [(0, leaf 5659), (1, leaf 5660)],
  branch [(0, leaf 5661), (1, leaf 5662)],
  branch [(0, leaf 5663), (1, leaf 5664)],
  branch [(0, leaf 5665), (1, leaf 5662)],
  branch [(0, leaf 5672), (1, leaf 5664)],
  branch [(0, leaf 5673), (1, leaf 5674)],
  branch [(0, leaf 5675), (1, leaf 5676)],
  branch [(0, leaf 5680), (1, leaf 5658)],
  branch [(0, leaf 5678), (1, leaf 5658)],
  branch [(0, leaf 5657), (1, leaf 5658)],
  branch [(0, leaf 5679), (1, leaf 4998)],
  branch [(0, leaf 5665), (1, leaf 5000)],
  branch [(0, leaf 5672), (1, leaf 5002)],
  branch [(0, leaf 5681), (128, leaf 5682)],
  branch [(0, leaf 5683), (1, leaf 5684)],
  branch [(0, leaf 5685), (1, leaf 5684)],
  branch [(0, leaf 5686), (1, leaf 5071)],
  branch [(0, leaf 5687), (1, leaf 5073)],
  branch [(0, leaf 5686), (1, leaf 5071)],
  branch [(0, leaf 5688), (1, leaf 5684)],
  branch [(0, leaf 5685), (1, leaf 5684)],
  branch [(0, leaf 5683), (1, leaf 5684)],
  branch [(0, leaf 5685), (1, leaf 5684)],
  branch [(0, leaf 5686), (1, leaf 5071)],
  branch [(0, leaf 5687), (1, leaf 5073)],
  branch [(0, leaf 5686), (1, leaf 5071)],
  branch [(0, leaf 5689), (1, leaf 5684)],
  branch [(0, leaf 5688), (1, leaf 5684)],
  branch [(0, leaf 5685), (1, leaf 5684)],
  branch [(0, leaf 5690), (128, leaf 5691)],
  branch [(0, leaf 5657), (1, leaf 5087)],
  branch [(0, leaf 5692), (1, leaf 5081)],
  branch [(0, leaf 5693), (1, leaf 5085)],
  branch [(0, leaf 5692), (1, leaf 5081)],
  branch [(0, leaf 5694), (1, leaf 5083)],
  branch [(0, leaf 5693), (1, leaf 5085)],
  branch [(0, leaf 5695), (1, leaf 5094)],
  branch [(0, leaf 5696), (1, leaf 5087)],
  branch [(0, leaf 5657), (1, leaf 5087)],
  branch [(0, leaf 5697), (1, leaf 5096)],
  branch [(0, leaf 5698), (1, leaf 5096)],
  branch [(0, leaf 5699), (1, leaf 5096)],
  branch [(0, leaf 5700), (1, leaf 5099)],
  branch [(0, leaf 5701), (1, leaf 5702)],
  branch [(0, leaf 5701), (1, leaf 5702)],
  branch [(0, leaf 5699), (1, leaf 5096)],
  branch [(0, leaf 5703), (1, leaf 5096)],
  branch [(0, leaf 5698), (1, leaf 5096)],
  branch [(0, leaf 5700), (1, leaf 5099)],
  branch [(0, leaf 5701), (1, leaf 5702)],
  branch [(0, leaf 5704), (128, leaf 5705)],
  branch [(0, leaf 5706), (1, leaf 5707)],
  branch [(0, leaf 5708), (1, leaf 5709)],
  branch [(0, leaf 5710), (1, leaf 5711)],
  branch [(0, leaf 5712), (1, leaf 5707)],
  branch [(0, leaf 5713), (1, leaf 5658)],
  branch [(0, leaf 5714), (1, leaf 5715)],
  branch [(0, leaf 5716), (1, leaf 5717)],
  branch [(0, leaf 5718), (1, leaf 5719)],
  branch [(0, leaf 5718), (1, leaf 5719)]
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

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 4480 ≤ i)
    (hh : i < 4608) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked4480_4608 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots4480
