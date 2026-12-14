/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block2/Roots4608
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block2/Roots4608.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots4608

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 4828), (1, leaf 4842)],
  branch [(0, leaf 4843), (1, leaf 4811)],
  branch [(0, leaf 4807), (1, leaf 4811)],
  branch [(0, leaf 4843), (1, leaf 4811)],
  branch [(0, leaf 4844), (1, leaf 4845)],
  branch [(0, leaf 4846), (128, leaf 4819)],
  branch [(0, leaf 4807), (1, leaf 4799)],
  branch [(0, leaf 4807), (1, leaf 4811)],
  branch [(0, leaf 4847), (1, leaf 4848)],
  branch [(0, leaf 4849), (1, leaf 4848)],
  branch [(0, leaf 4850), (1, leaf 4848)],
  branch [(0, leaf 4850), (1, leaf 4848)],
  branch [(0, leaf 4851), (1, leaf 4852)],
  branch [(0, leaf 4853), (1, leaf 4854)],
  branch [(0, leaf 4851), (1, leaf 4852)],
  branch [(0, leaf 4855), (1, leaf 4856)],
  branch [(0, leaf 4857), (1, leaf 4848)],
  branch [(0, leaf 4849), (1, leaf 4848)],
  branch [(0, leaf 4850), (1, leaf 4848)],
  branch [(0, leaf 4851), (1, leaf 4852)],
  branch [(0, leaf 4858), (128, leaf 4859)],
  branch [(0, leaf 4860), (1, leaf 4861)],
  branch [(0, leaf 4849), (1, leaf 4861)],
  branch [(0, leaf 4857), (1, leaf 4861)],
  branch [(0, leaf 4857), (1, leaf 4848)],
  branch [(0, leaf 4862), (1, leaf 4863)],
  branch [(0, leaf 4864), (1, leaf 4863)],
  branch [(0, leaf 4865), (1, leaf 4866)],
  branch [(0, leaf 4867), (1, leaf 4868)],
  branch [(0, leaf 4865), (1, leaf 4866)],
  branch [(0, leaf 4869), (1, leaf 4870)],
  branch [(0, leaf 4871), (1, leaf 4872)],
  branch [(0, leaf 4862), (1, leaf 4863)],
  branch [(0, leaf 4864), (1, leaf 4863)],
  branch [(0, leaf 4873), (1, leaf 4874)],
  branch [(0, leaf 4875), (1, leaf 4876)],
  branch [(0, leaf 4877), (1, leaf 4878), (3, leaf 4879), (7, leaf 4880), (15, leaf 4881)],
  branch [(0, leaf 4882), (1, leaf 4883)],
  branch [(0, leaf 4884), (1, leaf 4885)],
  branch [(0, leaf 4875), (1, leaf 4876)],
  branch [(0, leaf 4886), (1, leaf 4887)],
  branch [(0, leaf 4888), (1, leaf 4889)],
  branch [(0, leaf 4890), (1, leaf 4891)],
  branch [(0, leaf 4892), (1, leaf 4893)],
  branch [(0, leaf 4894), (1, leaf 4893)],
  branch [(0, leaf 4894), (1, leaf 4893)],
  branch [(0, leaf 4895), (1, leaf 4896)],
  branch [(0, leaf 4897), (1, leaf 4898)],
  branch [(0, leaf 4899), (1, leaf 4900)],
  branch [(0, leaf 4901), (1, leaf 4902)],
  branch [(0, leaf 4895), (1, leaf 4896)],
  branch [(0, leaf 4895), (1, leaf 4896)],
  branch [(0, leaf 4903), (1, leaf 4904)],
  branch [(0, leaf 4894), (1, leaf 4893)],
  branch [(0, leaf 4895), (1, leaf 4896)],
  branch [(0, leaf 4905), (1, leaf 4863)],
  branch [(0, leaf 4905), (1, leaf 4863)],
  branch [(0, leaf 4611), (1, leaf 4906)],
  branch [(0, leaf 4907), (1, leaf 4906)],
  branch [(0, leaf 4908), (1, leaf 4909)],
  branch [(0, leaf 4907), (1, leaf 4906)],
  branch [(0, leaf 4908), (1, leaf 4909)],
  branch [(0, leaf 4910), (1, leaf 4906)],
  branch [(0, leaf 4911), (1, leaf 4912)],
  branch [(0, leaf 4908), (1, leaf 4909)],
  branch [(0, leaf 4908), (1, leaf 4909)],
  branch [(0, leaf 4913), (1, leaf 4914)],
  branch [(0, leaf 4611), (1, leaf 4906)],
  branch [(0, leaf 4907), (1, leaf 4906)],
  branch [(0, leaf 4911), (1, leaf 4912)],
  branch [(0, leaf 4908), (1, leaf 4909)],
  branch [(0, leaf 4915), (128, leaf 4916)],
  branch [(0, leaf 4917), (1, leaf 4918)],
  branch [(0, leaf 4919), (1, leaf 4918)],
  branch [(0, leaf 4920), (1, leaf 4918)],
  branch [(0, leaf 4921), (1, leaf 4922)],
  branch [(0, leaf 4923), (1, leaf 4924)],
  branch [(0, leaf 4923), (1, leaf 4924)],
  branch [(0, leaf 4925), (1, leaf 4926)],
  branch [(0, leaf 4919), (1, leaf 4918)],
  branch [(0, leaf 4923), (1, leaf 4924)],
  branch [(0, leaf 4927), (1, leaf 4906)],
  branch [(0, leaf 4928), (1, leaf 4929)],
  branch [(0, leaf 4930), (1, leaf 4906)],
  branch [(0, leaf 4931), (1, leaf 4932)],
  branch [(0, leaf 4933), (1, leaf 4934)],
  branch [(0, leaf 4935), (1, leaf 4906)],
  branch [(0, leaf 4931), (1, leaf 4932)],
  branch [(0, leaf 4936), (128, leaf 4937)],
  branch [(0, leaf 4938), (1, leaf 4906)],
  branch [(0, leaf 4938), (1, leaf 4906)],
  branch [(0, leaf 4939), (1, leaf 4940)],
  branch [(0, leaf 4935), (1, leaf 4906)],
  branch [(0, leaf 4941), (1, leaf 4942)],
  branch [(0, leaf 4943), (1, leaf 4944)],
  branch [(0, leaf 4945), (1, leaf 4946), (3, leaf 4947), (7, leaf 4948), (15, leaf 4949)],
  branch [(0, leaf 4950), (1, leaf 4951)],
  branch [(0, leaf 4952), (1, leaf 4953), (3, leaf 4954), (7, leaf 4955), (15, leaf 4956)],
  branch [(0, leaf 4957), (1, leaf 4958)],
  branch [(0, leaf 4959), (1, leaf 4960), (3, leaf 4961), (7, leaf 4962), (15, leaf 4949)],
  branch [(0, leaf 4950), (1, leaf 4951)],
  branch [(0, leaf 4963), (1, leaf 4964)],
  branch [(0, leaf 4965), (1, leaf 4966), (2, leaf 4967), (3, leaf 4968), (7, leaf 4969), (23, leaf 4970), (55, leaf 4971), (119, leaf 4972), (247, branch [(0, leaf 1235), (1, leaf 1236)]), (255, leaf 4949)],
  branch [(0, leaf 4973), (128, leaf 4974), (129, leaf 4975), (131, leaf 4976)],
  branch [(0, leaf 4977), (1, leaf 4978)],
  branch [(0, leaf 4979), (1, leaf 4980)],
  branch [(0, leaf 4981), (1, leaf 4982)],
  branch [(0, leaf 4981), (1, leaf 4982)],
  branch [(0, leaf 4983), (1, leaf 4984)],
  branch [(0, leaf 4983), (1, leaf 4984)],
  branch [(0, leaf 4985), (1, leaf 4986)],
  branch [(0, leaf 4981), (1, leaf 4982)],
  branch [(0, leaf 4981), (1, leaf 4982)],
  branch [(0, leaf 4983), (1, leaf 4984)],
  branch [(0, leaf 4983), (1, leaf 4984)],
  branch [(0, leaf 4985), (1, leaf 4986)],
  branch [(0, leaf 4983), (1, leaf 4984)],
  branch [(0, leaf 4985), (1, leaf 4986)],
  branch [(0, leaf 4985), (1, leaf 4987)],
  branch [(0, leaf 4988), (1, leaf 4978)],
  branch [(0, leaf 4979), (1, leaf 4980)],
  branch [(0, leaf 4981), (1, leaf 4982)],
  branch [(0, leaf 4983), (1, leaf 4984)],
  branch [(0, leaf 4977), (1, leaf 4978)],
  branch [(0, leaf 4979), (1, leaf 4980)],
  branch [(0, leaf 4981), (1, leaf 4982)],
  branch [(0, leaf 4983), (1, leaf 4984)],
  branch [(0, leaf 4981), (1, leaf 4982)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 4 8 (catalog8 i) (roots.getD (i - 4608) (leaf 0))

private theorem checked4608_4612 (i : Nat) (hl : 4608 ≤ i) (hh : i < 4612) :
    checkRoot i = true :=
  checkBlock_sound (start := 4608) (count := 4) rfl i hl hh
private theorem checked4612_4616 (i : Nat) (hl : 4612 ≤ i) (hh : i < 4616) :
    checkRoot i = true :=
  checkBlock_sound (start := 4612) (count := 4) rfl i hl hh
private theorem checked4608_4616 (i : Nat) (hl : 4608 ≤ i) (hh : i < 4616) :
    checkRoot i = true :=
  replay_split checked4608_4612 checked4612_4616 i hl hh
private theorem checked4616_4620 (i : Nat) (hl : 4616 ≤ i) (hh : i < 4620) :
    checkRoot i = true :=
  checkBlock_sound (start := 4616) (count := 4) rfl i hl hh
private theorem checked4620_4624 (i : Nat) (hl : 4620 ≤ i) (hh : i < 4624) :
    checkRoot i = true :=
  checkBlock_sound (start := 4620) (count := 4) rfl i hl hh
private theorem checked4616_4624 (i : Nat) (hl : 4616 ≤ i) (hh : i < 4624) :
    checkRoot i = true :=
  replay_split checked4616_4620 checked4620_4624 i hl hh
private theorem checked4608_4624 (i : Nat) (hl : 4608 ≤ i) (hh : i < 4624) :
    checkRoot i = true :=
  replay_split checked4608_4616 checked4616_4624 i hl hh
private theorem checked4624_4628 (i : Nat) (hl : 4624 ≤ i) (hh : i < 4628) :
    checkRoot i = true :=
  checkBlock_sound (start := 4624) (count := 4) rfl i hl hh
private theorem checked4628_4632 (i : Nat) (hl : 4628 ≤ i) (hh : i < 4632) :
    checkRoot i = true :=
  checkBlock_sound (start := 4628) (count := 4) rfl i hl hh
private theorem checked4624_4632 (i : Nat) (hl : 4624 ≤ i) (hh : i < 4632) :
    checkRoot i = true :=
  replay_split checked4624_4628 checked4628_4632 i hl hh
private theorem checked4632_4636 (i : Nat) (hl : 4632 ≤ i) (hh : i < 4636) :
    checkRoot i = true :=
  checkBlock_sound (start := 4632) (count := 4) rfl i hl hh
private theorem checked4636_4640 (i : Nat) (hl : 4636 ≤ i) (hh : i < 4640) :
    checkRoot i = true :=
  checkBlock_sound (start := 4636) (count := 4) rfl i hl hh
private theorem checked4632_4640 (i : Nat) (hl : 4632 ≤ i) (hh : i < 4640) :
    checkRoot i = true :=
  replay_split checked4632_4636 checked4636_4640 i hl hh
private theorem checked4624_4640 (i : Nat) (hl : 4624 ≤ i) (hh : i < 4640) :
    checkRoot i = true :=
  replay_split checked4624_4632 checked4632_4640 i hl hh
private theorem checked4608_4640 (i : Nat) (hl : 4608 ≤ i) (hh : i < 4640) :
    checkRoot i = true :=
  replay_split checked4608_4624 checked4624_4640 i hl hh
private theorem checked4640_4644 (i : Nat) (hl : 4640 ≤ i) (hh : i < 4644) :
    checkRoot i = true :=
  checkBlock_sound (start := 4640) (count := 4) rfl i hl hh
private theorem checked4644_4648 (i : Nat) (hl : 4644 ≤ i) (hh : i < 4648) :
    checkRoot i = true :=
  checkBlock_sound (start := 4644) (count := 4) rfl i hl hh
private theorem checked4640_4648 (i : Nat) (hl : 4640 ≤ i) (hh : i < 4648) :
    checkRoot i = true :=
  replay_split checked4640_4644 checked4644_4648 i hl hh
private theorem checked4648_4652 (i : Nat) (hl : 4648 ≤ i) (hh : i < 4652) :
    checkRoot i = true :=
  checkBlock_sound (start := 4648) (count := 4) rfl i hl hh
private theorem checked4652_4656 (i : Nat) (hl : 4652 ≤ i) (hh : i < 4656) :
    checkRoot i = true :=
  checkBlock_sound (start := 4652) (count := 4) rfl i hl hh
private theorem checked4648_4656 (i : Nat) (hl : 4648 ≤ i) (hh : i < 4656) :
    checkRoot i = true :=
  replay_split checked4648_4652 checked4652_4656 i hl hh
private theorem checked4640_4656 (i : Nat) (hl : 4640 ≤ i) (hh : i < 4656) :
    checkRoot i = true :=
  replay_split checked4640_4648 checked4648_4656 i hl hh
private theorem checked4656_4660 (i : Nat) (hl : 4656 ≤ i) (hh : i < 4660) :
    checkRoot i = true :=
  checkBlock_sound (start := 4656) (count := 4) rfl i hl hh
private theorem checked4660_4664 (i : Nat) (hl : 4660 ≤ i) (hh : i < 4664) :
    checkRoot i = true :=
  checkBlock_sound (start := 4660) (count := 4) rfl i hl hh
private theorem checked4656_4664 (i : Nat) (hl : 4656 ≤ i) (hh : i < 4664) :
    checkRoot i = true :=
  replay_split checked4656_4660 checked4660_4664 i hl hh
private theorem checked4664_4668 (i : Nat) (hl : 4664 ≤ i) (hh : i < 4668) :
    checkRoot i = true :=
  checkBlock_sound (start := 4664) (count := 4) rfl i hl hh
private theorem checked4668_4672 (i : Nat) (hl : 4668 ≤ i) (hh : i < 4672) :
    checkRoot i = true :=
  checkBlock_sound (start := 4668) (count := 4) rfl i hl hh
private theorem checked4664_4672 (i : Nat) (hl : 4664 ≤ i) (hh : i < 4672) :
    checkRoot i = true :=
  replay_split checked4664_4668 checked4668_4672 i hl hh
private theorem checked4656_4672 (i : Nat) (hl : 4656 ≤ i) (hh : i < 4672) :
    checkRoot i = true :=
  replay_split checked4656_4664 checked4664_4672 i hl hh
private theorem checked4640_4672 (i : Nat) (hl : 4640 ≤ i) (hh : i < 4672) :
    checkRoot i = true :=
  replay_split checked4640_4656 checked4656_4672 i hl hh
private theorem checked4608_4672 (i : Nat) (hl : 4608 ≤ i) (hh : i < 4672) :
    checkRoot i = true :=
  replay_split checked4608_4640 checked4640_4672 i hl hh
private theorem checked4672_4676 (i : Nat) (hl : 4672 ≤ i) (hh : i < 4676) :
    checkRoot i = true :=
  checkBlock_sound (start := 4672) (count := 4) rfl i hl hh
private theorem checked4676_4680 (i : Nat) (hl : 4676 ≤ i) (hh : i < 4680) :
    checkRoot i = true :=
  checkBlock_sound (start := 4676) (count := 4) rfl i hl hh
private theorem checked4672_4680 (i : Nat) (hl : 4672 ≤ i) (hh : i < 4680) :
    checkRoot i = true :=
  replay_split checked4672_4676 checked4676_4680 i hl hh
private theorem checked4680_4684 (i : Nat) (hl : 4680 ≤ i) (hh : i < 4684) :
    checkRoot i = true :=
  checkBlock_sound (start := 4680) (count := 4) rfl i hl hh
private theorem checked4684_4688 (i : Nat) (hl : 4684 ≤ i) (hh : i < 4688) :
    checkRoot i = true :=
  checkBlock_sound (start := 4684) (count := 4) rfl i hl hh
private theorem checked4680_4688 (i : Nat) (hl : 4680 ≤ i) (hh : i < 4688) :
    checkRoot i = true :=
  replay_split checked4680_4684 checked4684_4688 i hl hh
private theorem checked4672_4688 (i : Nat) (hl : 4672 ≤ i) (hh : i < 4688) :
    checkRoot i = true :=
  replay_split checked4672_4680 checked4680_4688 i hl hh
private theorem checked4688_4692 (i : Nat) (hl : 4688 ≤ i) (hh : i < 4692) :
    checkRoot i = true :=
  checkBlock_sound (start := 4688) (count := 4) rfl i hl hh
private theorem checked4692_4696 (i : Nat) (hl : 4692 ≤ i) (hh : i < 4696) :
    checkRoot i = true :=
  checkBlock_sound (start := 4692) (count := 4) rfl i hl hh
private theorem checked4688_4696 (i : Nat) (hl : 4688 ≤ i) (hh : i < 4696) :
    checkRoot i = true :=
  replay_split checked4688_4692 checked4692_4696 i hl hh
private theorem checked4696_4700 (i : Nat) (hl : 4696 ≤ i) (hh : i < 4700) :
    checkRoot i = true :=
  checkBlock_sound (start := 4696) (count := 4) rfl i hl hh
private theorem checked4700_4704 (i : Nat) (hl : 4700 ≤ i) (hh : i < 4704) :
    checkRoot i = true :=
  checkBlock_sound (start := 4700) (count := 4) rfl i hl hh
private theorem checked4696_4704 (i : Nat) (hl : 4696 ≤ i) (hh : i < 4704) :
    checkRoot i = true :=
  replay_split checked4696_4700 checked4700_4704 i hl hh
private theorem checked4688_4704 (i : Nat) (hl : 4688 ≤ i) (hh : i < 4704) :
    checkRoot i = true :=
  replay_split checked4688_4696 checked4696_4704 i hl hh
private theorem checked4672_4704 (i : Nat) (hl : 4672 ≤ i) (hh : i < 4704) :
    checkRoot i = true :=
  replay_split checked4672_4688 checked4688_4704 i hl hh
private theorem checked4704_4708 (i : Nat) (hl : 4704 ≤ i) (hh : i < 4708) :
    checkRoot i = true :=
  checkBlock_sound (start := 4704) (count := 4) rfl i hl hh
private theorem checked4708_4712 (i : Nat) (hl : 4708 ≤ i) (hh : i < 4712) :
    checkRoot i = true :=
  checkBlock_sound (start := 4708) (count := 4) rfl i hl hh
private theorem checked4704_4712 (i : Nat) (hl : 4704 ≤ i) (hh : i < 4712) :
    checkRoot i = true :=
  replay_split checked4704_4708 checked4708_4712 i hl hh
private theorem checked4712_4716 (i : Nat) (hl : 4712 ≤ i) (hh : i < 4716) :
    checkRoot i = true :=
  checkBlock_sound (start := 4712) (count := 4) rfl i hl hh
private theorem checked4716_4720 (i : Nat) (hl : 4716 ≤ i) (hh : i < 4720) :
    checkRoot i = true :=
  checkBlock_sound (start := 4716) (count := 4) rfl i hl hh
private theorem checked4712_4720 (i : Nat) (hl : 4712 ≤ i) (hh : i < 4720) :
    checkRoot i = true :=
  replay_split checked4712_4716 checked4716_4720 i hl hh
private theorem checked4704_4720 (i : Nat) (hl : 4704 ≤ i) (hh : i < 4720) :
    checkRoot i = true :=
  replay_split checked4704_4712 checked4712_4720 i hl hh
private theorem checked4720_4724 (i : Nat) (hl : 4720 ≤ i) (hh : i < 4724) :
    checkRoot i = true :=
  checkBlock_sound (start := 4720) (count := 4) rfl i hl hh
private theorem checked4724_4728 (i : Nat) (hl : 4724 ≤ i) (hh : i < 4728) :
    checkRoot i = true :=
  checkBlock_sound (start := 4724) (count := 4) rfl i hl hh
private theorem checked4720_4728 (i : Nat) (hl : 4720 ≤ i) (hh : i < 4728) :
    checkRoot i = true :=
  replay_split checked4720_4724 checked4724_4728 i hl hh
private theorem checked4728_4732 (i : Nat) (hl : 4728 ≤ i) (hh : i < 4732) :
    checkRoot i = true :=
  checkBlock_sound (start := 4728) (count := 4) rfl i hl hh
private theorem checked4732_4736 (i : Nat) (hl : 4732 ≤ i) (hh : i < 4736) :
    checkRoot i = true :=
  checkBlock_sound (start := 4732) (count := 4) rfl i hl hh
private theorem checked4728_4736 (i : Nat) (hl : 4728 ≤ i) (hh : i < 4736) :
    checkRoot i = true :=
  replay_split checked4728_4732 checked4732_4736 i hl hh
private theorem checked4720_4736 (i : Nat) (hl : 4720 ≤ i) (hh : i < 4736) :
    checkRoot i = true :=
  replay_split checked4720_4728 checked4728_4736 i hl hh
private theorem checked4704_4736 (i : Nat) (hl : 4704 ≤ i) (hh : i < 4736) :
    checkRoot i = true :=
  replay_split checked4704_4720 checked4720_4736 i hl hh
private theorem checked4672_4736 (i : Nat) (hl : 4672 ≤ i) (hh : i < 4736) :
    checkRoot i = true :=
  replay_split checked4672_4704 checked4704_4736 i hl hh
private theorem checked4608_4736 (i : Nat) (hl : 4608 ≤ i) (hh : i < 4736) :
    checkRoot i = true :=
  replay_split checked4608_4672 checked4672_4736 i hl hh

theorem covered (i : Nat) (hl : 4608 ≤ i)
    (hh : i < 4736) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns_checked (YoshidaTen.catalog_bound i) (checked4608_4736 i hl hh)

set_option linter.style.longLine.maxLineLength 208

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots4608
