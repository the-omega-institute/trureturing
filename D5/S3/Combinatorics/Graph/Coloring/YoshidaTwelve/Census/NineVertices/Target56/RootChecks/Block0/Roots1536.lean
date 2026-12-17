/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block0/Roots1536
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block0/Roots1536.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots1536

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 4857), (1, leaf 4858), (3, leaf 4859), (7, leaf 4860), (15, leaf 4861)],
  branch [(0, leaf 4862), (1, leaf 4863)],
  branch [(0, leaf 4864), (1, leaf 4865)],
  branch [(0, leaf 4866), (1, leaf 4867), (3, leaf 4868), (7, leaf 4869), (15, leaf 4861)],
  branch [(0, leaf 4870), (1, leaf 4855), (3, leaf 4871)],
  branch [(0, leaf 4872), (1, leaf 4873), (3, leaf 4871)],
  branch [(0, leaf 4874), (1, leaf 4875)],
  branch [(0, leaf 4854), (1, leaf 4855), (3, leaf 4856)],
  branch [(0, leaf 4866), (1, leaf 4867), (3, leaf 4868), (7, leaf 4876), (15, leaf 4861)],
  branch [(0, leaf 4862), (1, leaf 4863)],
  branch [(0, leaf 4877), (1, leaf 4878), (2, leaf 4879), (3, leaf 4880), (5, leaf 4881), (7, leaf 4882),
    (15, leaf 4861)],
  branch [(0, leaf 4862), (1, leaf 4883), (3, leaf 4884)],
  branch [(0, leaf 4885), (1, leaf 4886)],
  branch [(0, leaf 4854), (1, leaf 4855), (3, leaf 4856)],
  branch [(0, leaf 4877), (1, leaf 4887), (2, leaf 4879), (3, leaf 4888), (7, leaf 4889), (23, leaf 4890),
    (55, leaf 4891), (119, leaf 4892), (247, branch [(0, leaf 2867), (1, leaf 2868)]), (255, leaf 4861)],
  branch [(0, leaf 4893), (128, branch [(0, leaf 2869), (1, leaf 2870)]), (129, leaf 4894), (130, leaf
    4895), (131, leaf 4896), (132, leaf 4897), (135, leaf 4898), (136, leaf 4899), (143, leaf 4900), (144,
    leaf 4901), (159, leaf 4902), (160, leaf 4903), (191, leaf 4904), (192, leaf 4905), (255, leaf 4906)],
  branch [(0, leaf 4606), (1, leaf 4907)],
  branch [(0, leaf 4908), (1, leaf 4909), (3, leaf 4910)],
  branch [(0, leaf 4911), (1, leaf 4907)],
  branch [(0, leaf 4912), (1, leaf 4907)],
  branch [(0, leaf 4913), (1, leaf 4914)],
  branch [(0, leaf 4908), (1, leaf 4915), (3, leaf 4916)],
  branch [(0, leaf 4917), (1, leaf 4918)],
  branch [(0, leaf 4919), (1, leaf 4920)],
  branch [(0, leaf 4625), (1, leaf 4907)],
  branch [(0, leaf 4908), (1, leaf 4915), (3, leaf 4916)],
  branch [(0, leaf 4917), (1, leaf 4918)],
  branch [(0, leaf 4919), (1, leaf 4920)],
  branch [(0, leaf 4606), (1, leaf 4907)],
  branch [(0, leaf 4917), (1, leaf 4921), (3, leaf 4922)],
  branch [(0, leaf 4908), (1, leaf 4909), (3, leaf 4910)],
  branch [(0, leaf 4923), (1, leaf 4924), (3, leaf 4925), (7, leaf 4926)],
  branch [(0, leaf 4919), (1, leaf 4920)],
  branch [(0, leaf 4911), (1, leaf 4907)],
  branch [(0, leaf 4912), (1, leaf 4907)],
  branch [(0, leaf 4927), (1, leaf 4928)],
  branch [(0, leaf 4913), (1, leaf 4914)],
  branch [(0, leaf 4908), (1, leaf 4915), (3, leaf 4916)],
  branch [(0, leaf 4917), (1, leaf 4918)],
  branch [(0, leaf 4919), (1, leaf 4920)],
  branch [(0, leaf 4909), (2, leaf 4910)],
  branch [(0, leaf 4929), (128, leaf 4930), (129, leaf 4931), (131, leaf 4932)],
  branch [(0, leaf 4933), (1, leaf 4934), (3, leaf 4935), (7, leaf 4936), (15, leaf 4937)],
  branch [(0, leaf 4938), (1, leaf 4939)],
  branch [(0, leaf 4940), (1, leaf 4941)],
  branch [(0, leaf 4942), (1, leaf 4943)],
  branch [(0, leaf 4944), (1, leaf 4945), (3, leaf 4946), (7, leaf 4947), (15, leaf 4948)],
  branch [(0, leaf 4949), (1, leaf 4950)],
  branch [(0, leaf 4951), (1, leaf 4952)],
  branch [(0, leaf 4397), (1, leaf 4939)],
  branch [(0, leaf 4953), (1, leaf 4954), (3, leaf 4955), (7, leaf 4956), (15, leaf 4948)],
  branch [(0, leaf 4949), (1, leaf 4950)],
  branch [(0, leaf 4957), (1, leaf 4958), (3, leaf 4959), (7, leaf 4960), (15, leaf 4961)],
  branch [(0, leaf 4962), (1, leaf 4963), (2, leaf 4964), (3, leaf 4935), (7, leaf 4965), (15, leaf
    4937)],
  branch [(0, leaf 4938), (1, leaf 4939)],
  branch [(0, leaf 4573), (1, leaf 4966)],
  branch [(0, leaf 4940), (1, leaf 4941)],
  branch [(0, leaf 4942), (1, leaf 4943)],
  branch [(0, leaf 4967), (1, leaf 4954), (3, leaf 4955), (4, leaf 4968), (7, leaf 4969), (23, leaf 4970),
    (55, leaf 4971), (119, leaf 4972), (247, branch [(0, leaf 2871), (1, leaf 2872)]), (255, leaf 4948)],
  branch [(0, leaf 4949), (1, leaf 4950)],
  branch [(0, leaf 4951), (1, leaf 4952)],
  branch [(0, leaf 4973), (2, leaf 4974)],
  branch [(0, leaf 4975), (128, branch [(0, leaf 2873), (1, leaf 2874)]), (129, leaf 4976), (130, leaf
    4977), (131, leaf 4978), (132, leaf 4979), (135, leaf 4980), (136, leaf 4981), (144, leaf 4982), (160,
    leaf 4983), (192, leaf 4984)],
  branch [(0, leaf 4985), (1, leaf 4986)],
  branch [(0, leaf 4987), (1, leaf 4986)],
  branch [(0, leaf 4988), (1, leaf 4986)],
  branch [(0, leaf 4989), (1, leaf 4990)],
  branch [(0, leaf 4991), (1, leaf 4992)],
  branch [(0, leaf 4993), (1, leaf 4994)],
  branch [(0, leaf 4995), (1, leaf 4996)],
  branch [(0, leaf 4997), (1, leaf 4986)],
  branch [(0, leaf 4993), (1, leaf 4994)],
  branch [(0, leaf 4995), (1, leaf 4996)],
  branch [(0, leaf 4985), (1, leaf 4986)],
  branch [(0, leaf 4993), (1, leaf 4994)],
  branch [(0, leaf 4987), (1, leaf 4986)],
  branch [(0, leaf 4998), (1, leaf 4999), (2, leaf 5000), (3, leaf 5001), (7, leaf 5002)],
  branch [(0, leaf 4995), (1, leaf 4996)],
  branch [(0, leaf 4988), (1, leaf 4986)],
  branch [(0, leaf 5003), (1, leaf 5004)],
  branch [(0, leaf 4989), (1, leaf 4990)],
  branch [(0, leaf 4991), (1, leaf 4992)],
  branch [(0, leaf 4993), (1, leaf 4994)],
  branch [(0, leaf 4995), (1, leaf 4996)],
  branch [(0, leaf 5005), (2, leaf 5006)],
  branch [(0, leaf 5007), (128, leaf 5008), (129, leaf 5009), (131, leaf 5010)],
  branch [(0, leaf 5011), (1, leaf 5012)],
  branch [(0, leaf 5013), (1, leaf 5014)],
  branch [(0, leaf 5015), (1, leaf 5016), (3, leaf 4612), (7, leaf 5017)],
  branch [(0, leaf 5018), (1, leaf 5019)],
  branch [(0, leaf 5020), (1, leaf 5021)],
  branch [(0, leaf 5011), (1, leaf 5012)],
  branch [(0, leaf 5011), (1, leaf 5012)],
  branch [(0, leaf 5013), (1, leaf 5014)],
  branch [(0, leaf 5015), (1, leaf 5022), (3, leaf 4612), (7, leaf 5017)],
  branch [(0, leaf 4626), (1, leaf 5023)],
  branch [(0, leaf 5024), (1, leaf 5019), (2, leaf 5025)],
  branch [(0, leaf 5020), (1, leaf 5021)],
  branch [(0, leaf 5011), (1, leaf 5012)],
  branch [(0, leaf 5026), (128, leaf 5027), (129, leaf 5028), (131, leaf 5029)],
  branch [(0, leaf 4386), (1, leaf 4535)],
  branch [(0, leaf 4565), (1, leaf 4566)],
  branch [(0, leaf 4527), (1, leaf 4528), (3, leaf 4529)],
  branch [(0, leaf 4567), (1, leaf 4531), (3, leaf 4568), (7, leaf 4569), (15, leaf 4534)],
  branch [(0, leaf 4540), (1, leaf 4570)],
  branch [(0, leaf 4543), (1, leaf 4571)],
  branch [(0, leaf 4397), (1, leaf 4535)],
  branch [(0, leaf 4530), (1, leaf 4572), (3, leaf 5030), (7, leaf 5031), (15, leaf 4534)],
  branch [(0, leaf 4540), (1, leaf 4570)],
  branch [(0, leaf 4386), (1, leaf 4535)],
  branch [(0, leaf 4575), (1, leaf 5032), (2, leaf 5033), (3, leaf 5034), (7, leaf 5035), (15, leaf 4534),
    (33, leaf 5036)],
  branch [(0, leaf 4540), (1, leaf 4541), (3, leaf 4542)],
  branch [(0, leaf 5037), (1, leaf 5038), (2, leaf 5039), (3, leaf 4577), (7, leaf 5040), (15, leaf
    4553)],
  branch [(0, leaf 5041), (1, leaf 4572), (2, leaf 5042), (3, leaf 5043), (7, leaf 5044), (15, leaf
    4558)],
  branch [(0, leaf 5045), (1, leaf 5046), (2, leaf 5033), (3, leaf 5047), (7, leaf 5048), (15, leaf
    4563)],
  branch [(0, leaf 5049), (1, leaf 4571)],
  branch [(0, leaf 4540), (1, leaf 4535)],
  branch [(0, leaf 4573), (1, leaf 4574)],
  branch [(0, leaf 4565), (1, leaf 4566)],
  branch [(0, leaf 4527), (1, leaf 4528), (3, leaf 4529)],
  branch [(0, leaf 4575), (1, leaf 4572), (2, leaf 5033), (3, leaf 4577), (7, leaf 5050), (23, leaf 4579),
    (55, leaf 4580), (119, leaf 4581), (247, branch [(0, leaf 2814), (1, leaf 2815)]), (255, leaf 4534)],
  branch [(0, leaf 4540), (1, leaf 4570)],
  branch [(0, leaf 4543), (1, leaf 4571)],
  branch [(0, leaf 4547), (2, leaf 4548)],
  branch [(0, leaf 4582), (128, branch [(0, leaf 2816), (1, leaf 2817)]), (129, leaf 4583), (130, leaf
    4584), (131, leaf 4585), (132, leaf 4586), (135, leaf 4587), (136, leaf 4588), (143, leaf 4589), (144,
    leaf 4590), (160, leaf 4591), (192, leaf 4592)],
  branch [(0, leaf 5051), (1, leaf 5052)],
  branch [(0, leaf 5053), (1, leaf 5054)],
  branch [(0, leaf 5055), (1, leaf 5056), (3, leaf 5057)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 4 8 (catalog8 i) (roots.getD (i - 1536) (leaf 0))

private theorem checked1536_1540 (i : Nat) (hl : 1536 ≤ i) (hh : i < 1540) :
    checkRoot i = true :=
  checkBlock_sound (start := 1536) (count := 4) rfl i hl hh
private theorem checked1540_1544 (i : Nat) (hl : 1540 ≤ i) (hh : i < 1544) :
    checkRoot i = true :=
  checkBlock_sound (start := 1540) (count := 4) rfl i hl hh
private theorem checked1536_1544 (i : Nat) (hl : 1536 ≤ i) (hh : i < 1544) :
    checkRoot i = true :=
  replay_split checked1536_1540 checked1540_1544 i hl hh
private theorem checked1544_1548 (i : Nat) (hl : 1544 ≤ i) (hh : i < 1548) :
    checkRoot i = true :=
  checkBlock_sound (start := 1544) (count := 4) rfl i hl hh
private theorem checked1548_1552 (i : Nat) (hl : 1548 ≤ i) (hh : i < 1552) :
    checkRoot i = true :=
  checkBlock_sound (start := 1548) (count := 4) rfl i hl hh
private theorem checked1544_1552 (i : Nat) (hl : 1544 ≤ i) (hh : i < 1552) :
    checkRoot i = true :=
  replay_split checked1544_1548 checked1548_1552 i hl hh
private theorem checked1536_1552 (i : Nat) (hl : 1536 ≤ i) (hh : i < 1552) :
    checkRoot i = true :=
  replay_split checked1536_1544 checked1544_1552 i hl hh
private theorem checked1552_1556 (i : Nat) (hl : 1552 ≤ i) (hh : i < 1556) :
    checkRoot i = true :=
  checkBlock_sound (start := 1552) (count := 4) rfl i hl hh
private theorem checked1556_1560 (i : Nat) (hl : 1556 ≤ i) (hh : i < 1560) :
    checkRoot i = true :=
  checkBlock_sound (start := 1556) (count := 4) rfl i hl hh
private theorem checked1552_1560 (i : Nat) (hl : 1552 ≤ i) (hh : i < 1560) :
    checkRoot i = true :=
  replay_split checked1552_1556 checked1556_1560 i hl hh
private theorem checked1560_1564 (i : Nat) (hl : 1560 ≤ i) (hh : i < 1564) :
    checkRoot i = true :=
  checkBlock_sound (start := 1560) (count := 4) rfl i hl hh
private theorem checked1564_1568 (i : Nat) (hl : 1564 ≤ i) (hh : i < 1568) :
    checkRoot i = true :=
  checkBlock_sound (start := 1564) (count := 4) rfl i hl hh
private theorem checked1560_1568 (i : Nat) (hl : 1560 ≤ i) (hh : i < 1568) :
    checkRoot i = true :=
  replay_split checked1560_1564 checked1564_1568 i hl hh
private theorem checked1552_1568 (i : Nat) (hl : 1552 ≤ i) (hh : i < 1568) :
    checkRoot i = true :=
  replay_split checked1552_1560 checked1560_1568 i hl hh
private theorem checked1536_1568 (i : Nat) (hl : 1536 ≤ i) (hh : i < 1568) :
    checkRoot i = true :=
  replay_split checked1536_1552 checked1552_1568 i hl hh
private theorem checked1568_1572 (i : Nat) (hl : 1568 ≤ i) (hh : i < 1572) :
    checkRoot i = true :=
  checkBlock_sound (start := 1568) (count := 4) rfl i hl hh
private theorem checked1572_1576 (i : Nat) (hl : 1572 ≤ i) (hh : i < 1576) :
    checkRoot i = true :=
  checkBlock_sound (start := 1572) (count := 4) rfl i hl hh
private theorem checked1568_1576 (i : Nat) (hl : 1568 ≤ i) (hh : i < 1576) :
    checkRoot i = true :=
  replay_split checked1568_1572 checked1572_1576 i hl hh
private theorem checked1576_1580 (i : Nat) (hl : 1576 ≤ i) (hh : i < 1580) :
    checkRoot i = true :=
  checkBlock_sound (start := 1576) (count := 4) rfl i hl hh
private theorem checked1580_1584 (i : Nat) (hl : 1580 ≤ i) (hh : i < 1584) :
    checkRoot i = true :=
  checkBlock_sound (start := 1580) (count := 4) rfl i hl hh
private theorem checked1576_1584 (i : Nat) (hl : 1576 ≤ i) (hh : i < 1584) :
    checkRoot i = true :=
  replay_split checked1576_1580 checked1580_1584 i hl hh
private theorem checked1568_1584 (i : Nat) (hl : 1568 ≤ i) (hh : i < 1584) :
    checkRoot i = true :=
  replay_split checked1568_1576 checked1576_1584 i hl hh
private theorem checked1584_1588 (i : Nat) (hl : 1584 ≤ i) (hh : i < 1588) :
    checkRoot i = true :=
  checkBlock_sound (start := 1584) (count := 4) rfl i hl hh
private theorem checked1588_1592 (i : Nat) (hl : 1588 ≤ i) (hh : i < 1592) :
    checkRoot i = true :=
  checkBlock_sound (start := 1588) (count := 4) rfl i hl hh
private theorem checked1584_1592 (i : Nat) (hl : 1584 ≤ i) (hh : i < 1592) :
    checkRoot i = true :=
  replay_split checked1584_1588 checked1588_1592 i hl hh
private theorem checked1592_1596 (i : Nat) (hl : 1592 ≤ i) (hh : i < 1596) :
    checkRoot i = true :=
  checkBlock_sound (start := 1592) (count := 4) rfl i hl hh
private theorem checked1596_1600 (i : Nat) (hl : 1596 ≤ i) (hh : i < 1600) :
    checkRoot i = true :=
  checkBlock_sound (start := 1596) (count := 4) rfl i hl hh
private theorem checked1592_1600 (i : Nat) (hl : 1592 ≤ i) (hh : i < 1600) :
    checkRoot i = true :=
  replay_split checked1592_1596 checked1596_1600 i hl hh
private theorem checked1584_1600 (i : Nat) (hl : 1584 ≤ i) (hh : i < 1600) :
    checkRoot i = true :=
  replay_split checked1584_1592 checked1592_1600 i hl hh
private theorem checked1568_1600 (i : Nat) (hl : 1568 ≤ i) (hh : i < 1600) :
    checkRoot i = true :=
  replay_split checked1568_1584 checked1584_1600 i hl hh
private theorem checked1536_1600 (i : Nat) (hl : 1536 ≤ i) (hh : i < 1600) :
    checkRoot i = true :=
  replay_split checked1536_1568 checked1568_1600 i hl hh
private theorem checked1600_1604 (i : Nat) (hl : 1600 ≤ i) (hh : i < 1604) :
    checkRoot i = true :=
  checkBlock_sound (start := 1600) (count := 4) rfl i hl hh
private theorem checked1604_1608 (i : Nat) (hl : 1604 ≤ i) (hh : i < 1608) :
    checkRoot i = true :=
  checkBlock_sound (start := 1604) (count := 4) rfl i hl hh
private theorem checked1600_1608 (i : Nat) (hl : 1600 ≤ i) (hh : i < 1608) :
    checkRoot i = true :=
  replay_split checked1600_1604 checked1604_1608 i hl hh
private theorem checked1608_1612 (i : Nat) (hl : 1608 ≤ i) (hh : i < 1612) :
    checkRoot i = true :=
  checkBlock_sound (start := 1608) (count := 4) rfl i hl hh
private theorem checked1612_1616 (i : Nat) (hl : 1612 ≤ i) (hh : i < 1616) :
    checkRoot i = true :=
  checkBlock_sound (start := 1612) (count := 4) rfl i hl hh
private theorem checked1608_1616 (i : Nat) (hl : 1608 ≤ i) (hh : i < 1616) :
    checkRoot i = true :=
  replay_split checked1608_1612 checked1612_1616 i hl hh
private theorem checked1600_1616 (i : Nat) (hl : 1600 ≤ i) (hh : i < 1616) :
    checkRoot i = true :=
  replay_split checked1600_1608 checked1608_1616 i hl hh
private theorem checked1616_1620 (i : Nat) (hl : 1616 ≤ i) (hh : i < 1620) :
    checkRoot i = true :=
  checkBlock_sound (start := 1616) (count := 4) rfl i hl hh
private theorem checked1620_1624 (i : Nat) (hl : 1620 ≤ i) (hh : i < 1624) :
    checkRoot i = true :=
  checkBlock_sound (start := 1620) (count := 4) rfl i hl hh
private theorem checked1616_1624 (i : Nat) (hl : 1616 ≤ i) (hh : i < 1624) :
    checkRoot i = true :=
  replay_split checked1616_1620 checked1620_1624 i hl hh
private theorem checked1624_1628 (i : Nat) (hl : 1624 ≤ i) (hh : i < 1628) :
    checkRoot i = true :=
  checkBlock_sound (start := 1624) (count := 4) rfl i hl hh
private theorem checked1628_1632 (i : Nat) (hl : 1628 ≤ i) (hh : i < 1632) :
    checkRoot i = true :=
  checkBlock_sound (start := 1628) (count := 4) rfl i hl hh
private theorem checked1624_1632 (i : Nat) (hl : 1624 ≤ i) (hh : i < 1632) :
    checkRoot i = true :=
  replay_split checked1624_1628 checked1628_1632 i hl hh
private theorem checked1616_1632 (i : Nat) (hl : 1616 ≤ i) (hh : i < 1632) :
    checkRoot i = true :=
  replay_split checked1616_1624 checked1624_1632 i hl hh
private theorem checked1600_1632 (i : Nat) (hl : 1600 ≤ i) (hh : i < 1632) :
    checkRoot i = true :=
  replay_split checked1600_1616 checked1616_1632 i hl hh
private theorem checked1632_1636 (i : Nat) (hl : 1632 ≤ i) (hh : i < 1636) :
    checkRoot i = true :=
  checkBlock_sound (start := 1632) (count := 4) rfl i hl hh
private theorem checked1636_1640 (i : Nat) (hl : 1636 ≤ i) (hh : i < 1640) :
    checkRoot i = true :=
  checkBlock_sound (start := 1636) (count := 4) rfl i hl hh
private theorem checked1632_1640 (i : Nat) (hl : 1632 ≤ i) (hh : i < 1640) :
    checkRoot i = true :=
  replay_split checked1632_1636 checked1636_1640 i hl hh
private theorem checked1640_1644 (i : Nat) (hl : 1640 ≤ i) (hh : i < 1644) :
    checkRoot i = true :=
  checkBlock_sound (start := 1640) (count := 4) rfl i hl hh
private theorem checked1644_1648 (i : Nat) (hl : 1644 ≤ i) (hh : i < 1648) :
    checkRoot i = true :=
  checkBlock_sound (start := 1644) (count := 4) rfl i hl hh
private theorem checked1640_1648 (i : Nat) (hl : 1640 ≤ i) (hh : i < 1648) :
    checkRoot i = true :=
  replay_split checked1640_1644 checked1644_1648 i hl hh
private theorem checked1632_1648 (i : Nat) (hl : 1632 ≤ i) (hh : i < 1648) :
    checkRoot i = true :=
  replay_split checked1632_1640 checked1640_1648 i hl hh
private theorem checked1648_1652 (i : Nat) (hl : 1648 ≤ i) (hh : i < 1652) :
    checkRoot i = true :=
  checkBlock_sound (start := 1648) (count := 4) rfl i hl hh
private theorem checked1652_1656 (i : Nat) (hl : 1652 ≤ i) (hh : i < 1656) :
    checkRoot i = true :=
  checkBlock_sound (start := 1652) (count := 4) rfl i hl hh
private theorem checked1648_1656 (i : Nat) (hl : 1648 ≤ i) (hh : i < 1656) :
    checkRoot i = true :=
  replay_split checked1648_1652 checked1652_1656 i hl hh
private theorem checked1656_1660 (i : Nat) (hl : 1656 ≤ i) (hh : i < 1660) :
    checkRoot i = true :=
  checkBlock_sound (start := 1656) (count := 4) rfl i hl hh
private theorem checked1660_1664 (i : Nat) (hl : 1660 ≤ i) (hh : i < 1664) :
    checkRoot i = true :=
  checkBlock_sound (start := 1660) (count := 4) rfl i hl hh
private theorem checked1656_1664 (i : Nat) (hl : 1656 ≤ i) (hh : i < 1664) :
    checkRoot i = true :=
  replay_split checked1656_1660 checked1660_1664 i hl hh
private theorem checked1648_1664 (i : Nat) (hl : 1648 ≤ i) (hh : i < 1664) :
    checkRoot i = true :=
  replay_split checked1648_1656 checked1656_1664 i hl hh
private theorem checked1632_1664 (i : Nat) (hl : 1632 ≤ i) (hh : i < 1664) :
    checkRoot i = true :=
  replay_split checked1632_1648 checked1648_1664 i hl hh
private theorem checked1600_1664 (i : Nat) (hl : 1600 ≤ i) (hh : i < 1664) :
    checkRoot i = true :=
  replay_split checked1600_1632 checked1632_1664 i hl hh
private theorem checked1536_1664 (i : Nat) (hl : 1536 ≤ i) (hh : i < 1664) :
    checkRoot i = true :=
  replay_split checked1536_1600 checked1600_1664 i hl hh

theorem covered (i : Nat) (hl : 1536 ≤ i)
    (hh : i < 1664) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns_checked (YoshidaTen.catalog_bound i) (checked1536_1664 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots1536
