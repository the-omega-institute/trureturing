/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block2/Roots4480
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block2/Roots4480.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots4480

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 8340), (1, leaf 8292)],
  branch [(0, leaf 8333), (1, leaf 8334)],
  branch [(0, leaf 8335), (1, leaf 8334)],
  branch [(0, leaf 8336), (1, leaf 8337)],
  branch [(0, leaf 8341), (2, leaf 8342)],
  branch [(0, leaf 8343), (1, leaf 8344)],
  branch [(0, leaf 8345), (1, leaf 8346)],
  branch [(0, leaf 8347), (1, leaf 8348)],
  branch [(0, leaf 8349), (1, leaf 8350), (3, leaf 8351), (7, leaf 8352), (15, leaf 8353)],
  branch [(0, leaf 8251), (1, leaf 8348)],
  branch [(0, leaf 8345), (1, leaf 8346)],
  branch [(0, leaf 8285), (2, leaf 8354)],
  branch [(0, leaf 8355), (1, leaf 8356)],
  branch [(0, leaf 8355), (1, leaf 8356)],
  branch [(0, leaf 8357), (1, leaf 8358)],
  branch [(0, leaf 8359), (1, leaf 8360)],
  branch [(0, leaf 8357), (1, leaf 8358)],
  branch [(0, leaf 8361), (1, leaf 8362)],
  branch [(0, leaf 8355), (1, leaf 8356)],
  branch [(0, leaf 8363), (1, leaf 8364)],
  branch [(0, leaf 8363), (1, leaf 8364)],
  branch [(0, leaf 8365), (1, leaf 8366)],
  branch [(0, leaf 8367), (1, leaf 8368)],
  branch [(0, leaf 8369), (1, leaf 8370)],
  branch [(0, leaf 8371), (1, leaf 8372)],
  branch [(0, leaf 8363), (1, leaf 8364)],
  branch [(0, leaf 8373), (2, leaf 8374)],
  branch [(0, leaf 8375), (1, leaf 8376)],
  branch [(0, leaf 8377), (1, leaf 8378)],
  branch [(0, leaf 8379), (1, leaf 8380)],
  branch [(0, leaf 8381), (1, leaf 8378)],
  branch [(0, leaf 8375), (1, leaf 8376)],
  branch [(0, leaf 8382), (1, leaf 8383), (2, leaf 8384), (3, leaf 8385), (7, leaf 8386), (15, leaf
    8387)],
  branch [(0, leaf 8388), (1, leaf 8389)],
  branch [(0, leaf 8388), (1, leaf 8390)],
  branch [(0, leaf 8391), (1, leaf 8392)],
  branch [(0, leaf 8391), (1, leaf 8392)],
  branch [(0, leaf 8393), (2, leaf 8394)],
  branch [(0, leaf 8329), (1, leaf 8330)],
  branch [(0, leaf 8395), (1, leaf 8396)],
  branch [(0, leaf 8397), (1, leaf 8398)],
  branch [(0, leaf 8395), (1, leaf 8396)],
  branch [(0, leaf 8399), (1, leaf 8400)],
  branch [(0, leaf 8401), (1, leaf 8402)],
  branch [(0, leaf 8399), (1, leaf 8400)],
  branch [(0, leaf 8395), (1, leaf 8396)],
  branch [(0, leaf 8399), (1, leaf 8400)],
  branch [(0, leaf 8401), (1, leaf 8402)],
  branch [(0, leaf 8399), (1, leaf 8400)],
  branch [(0, leaf 8401), (1, leaf 8402)],
  branch [(0, leaf 8401), (1, leaf 8403)],
  branch [(0, leaf 8404), (1, leaf 8405)],
  branch [(0, leaf 8399), (1, leaf 8400)],
  branch [(0, leaf 8401), (1, leaf 8402)],
  branch [(0, leaf 8401), (1, leaf 8403)],
  branch [(0, leaf 8404), (1, leaf 8405)],
  branch [(0, leaf 8401), (1, leaf 8406)],
  branch [(0, leaf 8404), (1, leaf 8405)],
  branch [(0, leaf 8404), (1, leaf 8407)],
  branch [(0, leaf 8408), (1, leaf 8409)],
  branch [(0, leaf 8397), (1, leaf 8398)],
  branch [(0, leaf 8395), (1, leaf 8396)],
  branch [(0, leaf 8399), (1, leaf 8400)],
  branch [(0, leaf 8401), (1, leaf 8402)],
  branch [(0, leaf 8397), (1, leaf 8398)],
  branch [(0, leaf 8395), (1, leaf 8396)],
  branch [(0, leaf 8399), (1, leaf 8400)],
  branch [(0, leaf 8401), (1, leaf 8402)],
  branch [(0, leaf 8395), (1, leaf 8396)],
  branch [(0, leaf 8399), (1, leaf 8400)],
  branch [(0, leaf 8401), (1, leaf 8402)],
  branch [(0, leaf 8399), (1, leaf 8400)],
  branch [(0, leaf 8401), (1, leaf 8402)],
  branch [(0, leaf 8401), (1, leaf 8403)],
  branch [(0, leaf 8404), (1, leaf 8405)],
  branch [(0, leaf 8410), (1, leaf 8411)],
  branch [(0, leaf 8408), (1, leaf 8409)],
  branch [(0, leaf 8397), (1, leaf 8398)],
  branch [(0, leaf 8395), (1, leaf 8396)],
  branch [(0, leaf 8399), (1, leaf 8400)],
  branch [(0, leaf 8401), (1, leaf 8402)],
  branch [(0, leaf 8412), (128, leaf 8413), (129, leaf 8414), (131, leaf 8415)],
  branch [(0, leaf 8416), (1, leaf 8417)],
  branch [(0, leaf 8418), (1, leaf 8419)],
  branch [(0, leaf 8420), (1, leaf 8421)],
  branch [(0, leaf 8422), (1, leaf 8423)],
  branch [(0, leaf 8420), (1, leaf 8421)],
  branch [(0, leaf 8424), (1, leaf 8425)],
  branch [(0, leaf 8418), (1, leaf 8419)],
  branch [(0, leaf 8416), (1, leaf 8417)],
  branch [(0, leaf 8418), (1, leaf 8419)],
  branch [(0, leaf 8420), (1, leaf 8421)],
  branch [(0, leaf 8422), (1, leaf 8423)],
  branch [(0, leaf 8420), (1, leaf 8421)],
  branch [(0, leaf 8426), (1, leaf 8427)],
  branch [(0, leaf 8424), (1, leaf 8425)],
  branch [(0, leaf 8418), (1, leaf 8419)],
  branch [(0, leaf 8428), (128, leaf 8429), (129, leaf 8430), (131, leaf 7781)],
  branch [(0, leaf 8431), (1, leaf 8432)],
  branch [(0, leaf 8433), (1, leaf 8434)],
  branch [(0, leaf 8401), (1, leaf 8435)],
  branch [(0, leaf 8433), (1, leaf 8434)],
  branch [(0, leaf 8436), (1, leaf 8437)],
  branch [(0, leaf 8401), (1, leaf 8435)],
  branch [(0, leaf 8404), (1, leaf 8438)],
  branch [(0, leaf 8410), (1, leaf 8411)],
  branch [(0, leaf 8431), (1, leaf 8432)],
  branch [(0, leaf 8439), (1, leaf 8440)],
  branch [(0, leaf 8441), (1, leaf 8442)],
  branch [(0, leaf 8443), (1, leaf 8444)],
  branch [(0, leaf 8445), (1, leaf 8446)],
  branch [(0, leaf 8447), (1, leaf 8448)],
  branch [(0, leaf 8449), (1, leaf 8448)],
  branch [(0, leaf 8443), (1, leaf 8444)],
  branch [(0, leaf 8450), (1, leaf 8451)],
  branch [(0, leaf 8441), (1, leaf 8442)],
  branch [(0, leaf 8445), (1, leaf 8446)],
  branch [(0, leaf 8452), (2, leaf 8453)],
  branch [(0, leaf 8454), (128, leaf 8455), (129, leaf 8456), (131, leaf 7817)],
  branch [(0, leaf 8457), (1, leaf 8458)],
  branch [(0, leaf 8459), (1, leaf 8460)],
  branch [(0, leaf 8461), (1, leaf 8462)],
  branch [(0, leaf 8463), (1, leaf 8460)],
  branch [(0, leaf 8464), (1, leaf 8465)],
  branch [(0, leaf 8466), (1, leaf 8467)],
  branch [(0, leaf 8468), (1, leaf 8469)],
  branch [(0, leaf 8470), (1, leaf 8471)],
  branch [(0, leaf 8472), (1, leaf 8471)]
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

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots4480
