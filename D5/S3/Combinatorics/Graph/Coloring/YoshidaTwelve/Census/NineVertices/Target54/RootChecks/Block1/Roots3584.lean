/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block1/Roots3584
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block1/Roots3584.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Data

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots3584

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 4874), (1, leaf 4875)],
  branch [(0, leaf 4878), (1, leaf 4879)],
  branch [(0, leaf 4870), (1, leaf 4871)],
  branch [(0, leaf 4878), (1, leaf 4879)],
  branch [(0, leaf 4870), (1, leaf 4871)],
  branch [(0, leaf 4870), (1, leaf 4871)],
  branch [(0, leaf 4880), (1, leaf 4881)],
  branch [(0, leaf 4882), (1, leaf 4816)],
  branch [(0, leaf 4873), (1, leaf 4816)],
  branch [(0, leaf 4878), (1, leaf 4879)],
  branch [(0, leaf 4870), (1, leaf 4871)],
  branch [(0, leaf 4883), (1, leaf 4884)],
  branch [(0, leaf 4885), (1, leaf 4816)],
  branch [(0, leaf 4886), (1, leaf 4816)],
  branch [(0, leaf 4887), (1, leaf 4888)],
  branch [(0, leaf 4889), (1, leaf 4890)],
  branch [(0, leaf 4891), (1, leaf 4892)],
  branch [(0, leaf 4893), (1, leaf 4884)],
  branch [(0, leaf 4886), (1, leaf 4816)],
  branch [(0, leaf 4887), (1, leaf 4888)],
  branch [(0, leaf 4889), (1, leaf 4890)],
  branch [(0, leaf 4891), (1, leaf 4892)],
  branch [(0, leaf 4893), (1, leaf 4884)],
  branch [(0, leaf 4887), (1, leaf 4888)],
  branch [(0, leaf 4889), (1, leaf 4890)],
  branch [(0, leaf 4891), (1, leaf 4892)],
  branch [(0, leaf 4883), (1, leaf 4884)],
  branch [(0, leaf 4889), (1, leaf 4890)],
  branch [(0, leaf 4894), (1, leaf 4892)],
  branch [(0, leaf 4893), (1, leaf 4884)],
  branch [(0, leaf 4895), (1, leaf 4884)],
  branch [(0, leaf 4896), (1, leaf 4897)],
  branch [(0, leaf 4898), (1, leaf 4816)],
  branch [(0, leaf 4885), (1, leaf 4816)],
  branch [(0, leaf 4886), (1, leaf 4816)],
  branch [(0, leaf 4887), (1, leaf 4888)],
  branch [(0, leaf 4889), (1, leaf 4890)],
  branch [(0, leaf 4891), (1, leaf 4892)],
  branch [(0, leaf 4893), (1, leaf 4884)],
  branch [(0, leaf 4899), (128, leaf 4900)],
  branch [(0, leaf 4901), (1, leaf 4902)],
  branch [(0, leaf 4903), (1, leaf 4904)],
  branch [(0, leaf 4905), (1, leaf 4904)],
  branch [(0, leaf 4906), (1, leaf 4907)],
  branch [(0, leaf 4908), (1, leaf 4909)],
  branch [(0, leaf 4910), (1, leaf 4911)],
  branch [(0, leaf 4912), (1, leaf 4902)],
  branch [(0, leaf 4912), (1, leaf 4902)],
  branch [(0, leaf 4901), (1, leaf 4902)],
  branch [(0, leaf 4912), (1, leaf 4902)],
  branch [(0, leaf 4913), (1, leaf 4904)],
  branch [(0, leaf 4903), (1, leaf 4904)],
  branch [(0, leaf 4905), (1, leaf 4904)],
  branch [(0, leaf 4906), (1, leaf 4907)],
  branch [(0, leaf 4908), (1, leaf 4909)],
  branch [(0, leaf 4910), (1, leaf 4911)],
  branch [(0, leaf 4912), (1, leaf 4902)],
  branch [(0, leaf 4914), (128, leaf 4915)],
  branch [(0, leaf 4916), (1, leaf 4917)],
  branch [(0, leaf 4918), (1, leaf 4919)],
  branch [(0, leaf 4920), (1, leaf 4921)],
  branch [(0, leaf 4922), (1, leaf 4923), (3, leaf 4924), (7, leaf 4925), (15, leaf 4926)],
  branch [(0, leaf 4927), (1, leaf 4928)],
  branch [(0, leaf 4929), (1, leaf 4930)],
  branch [(0, leaf 4931), (1, leaf 4917)],
  branch [(0, leaf 4920), (1, leaf 4921)],
  branch [(0, leaf 4931), (1, leaf 4917)],
  branch [(0, leaf 4932), (1, leaf 4933), (3, leaf 4934), (7, leaf 4935), (15, leaf 4926)],
  branch [(0, leaf 4931), (1, leaf 4917)],
  branch [(0, leaf 4936), (1, leaf 4917)],
  branch [(0, leaf 4916), (1, leaf 4917)],
  branch [(0, leaf 4937), (1, leaf 4938)],
  branch [(0, leaf 4920), (1, leaf 4921)],
  branch [(0, leaf 4767), (1, leaf 4768), (3, leaf 4769), (7, leaf 4770), (15, leaf 4939)],
  branch [(0, leaf 4940), (1, leaf 4941), (3, leaf 4942), (7, leaf 4943), (15, leaf 4944)],
  branch [(0, leaf 4945), (1, leaf 4946)],
  branch [(0, leaf 4786), (1, leaf 4787), (3, leaf 4788), (7, leaf 4947), (15, leaf 4766)],
  branch [(0, leaf 4774), (1, leaf 4948)],
  branch [(0, leaf 4949), (1, leaf 4950)],
  branch [(0, leaf 4951), (1, leaf 4952)],
  branch [(0, leaf 4945), (1, leaf 4946)],
  branch [(0, leaf 4953), (1, leaf 4954)],
  branch [(0, leaf 4953), (1, leaf 4954)],
  branch [(0, leaf 4955), (1, leaf 4816)],
  branch [(0, leaf 4956), (1, leaf 4957)],
  branch [(0, leaf 4889), (1, leaf 4890)],
  branch [(0, leaf 4953), (1, leaf 4954)],
  branch [(0, leaf 4886), (1, leaf 4816)],
  branch [(0, leaf 4956), (1, leaf 4957)],
  branch [(0, leaf 4889), (1, leaf 4890)],
  branch [(0, leaf 4958), (1, leaf 4959)],
  branch [(0, leaf 4953), (1, leaf 4954)],
  branch [(0, leaf 4953), (1, leaf 4954)],
  branch [(0, leaf 4953), (1, leaf 4954)],
  branch [(0, leaf 4960), (1, leaf 4816)],
  branch [(0, leaf 4955), (1, leaf 4816)],
  branch [(0, leaf 4953), (1, leaf 4954)],
  branch [(0, leaf 4905), (1, leaf 4816)],
  branch [(0, leaf 4908), (1, leaf 4961)],
  branch [(0, leaf 4962), (1, leaf 4963)],
  branch [(0, leaf 4964), (1, leaf 4816)],
  branch [(0, leaf 4905), (1, leaf 4816)],
  branch [(0, leaf 4965), (1, leaf 4966)],
  branch [(0, leaf 4908), (1, leaf 4961)],
  branch [(0, leaf 4967), (1, leaf 4968)],
  branch [(0, leaf 4969), (1, leaf 4605)],
  branch [(0, leaf 4905), (1, leaf 4816)],
  branch [(0, leaf 4965), (1, leaf 4966)],
  branch [(0, leaf 4969), (1, leaf 4605)],
  branch [(0, leaf 4965), (1, leaf 4966)],
  branch [(0, leaf 4969), (1, leaf 4605)],
  branch [(0, leaf 4969), (1, leaf 4605)],
  branch [(0, leaf 4970), (1, leaf 4605)],
  branch [(0, leaf 4962), (1, leaf 4963)],
  branch [(0, leaf 4971), (1, leaf 4816)],
  branch [(0, leaf 4964), (1, leaf 4816)],
  branch [(0, leaf 4905), (1, leaf 4816)],
  branch [(0, leaf 4967), (1, leaf 4968)],
  branch [(0, leaf 4969), (1, leaf 4605)],
  branch [(0, leaf 4972), (1, leaf 4904)],
  branch [(0, leaf 4973), (1, leaf 4904)],
  branch [(0, leaf 4974), (1, leaf 4975)],
  branch [(0, leaf 4976), (1, leaf 4977)],
  branch [(0, leaf 4882), (1, leaf 4904)],
  branch [(0, leaf 4973), (1, leaf 4904)],
  branch [(0, leaf 4976), (1, leaf 4977)],
  branch [(0, leaf 4850), (1, leaf 4851), (3, leaf 4852), (7, leaf 4978), (15, leaf 4854)],
  branch [(0, leaf 4844), (1, leaf 4845)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 4 8 (catalog8 i) (roots.getD (i - 3584) (leaf 0))

private theorem checked3584_3588 (i : Nat) (hl : 3584 ≤ i) (hh : i < 3588) :
    checkRoot i = true :=
  checkBlock_sound (start := 3584) (count := 4) rfl i hl hh
private theorem checked3588_3592 (i : Nat) (hl : 3588 ≤ i) (hh : i < 3592) :
    checkRoot i = true :=
  checkBlock_sound (start := 3588) (count := 4) rfl i hl hh
private theorem checked3584_3592 (i : Nat) (hl : 3584 ≤ i) (hh : i < 3592) :
    checkRoot i = true :=
  replay_split checked3584_3588 checked3588_3592 i hl hh
private theorem checked3592_3596 (i : Nat) (hl : 3592 ≤ i) (hh : i < 3596) :
    checkRoot i = true :=
  checkBlock_sound (start := 3592) (count := 4) rfl i hl hh
private theorem checked3596_3600 (i : Nat) (hl : 3596 ≤ i) (hh : i < 3600) :
    checkRoot i = true :=
  checkBlock_sound (start := 3596) (count := 4) rfl i hl hh
private theorem checked3592_3600 (i : Nat) (hl : 3592 ≤ i) (hh : i < 3600) :
    checkRoot i = true :=
  replay_split checked3592_3596 checked3596_3600 i hl hh
private theorem checked3584_3600 (i : Nat) (hl : 3584 ≤ i) (hh : i < 3600) :
    checkRoot i = true :=
  replay_split checked3584_3592 checked3592_3600 i hl hh
private theorem checked3600_3604 (i : Nat) (hl : 3600 ≤ i) (hh : i < 3604) :
    checkRoot i = true :=
  checkBlock_sound (start := 3600) (count := 4) rfl i hl hh
private theorem checked3604_3608 (i : Nat) (hl : 3604 ≤ i) (hh : i < 3608) :
    checkRoot i = true :=
  checkBlock_sound (start := 3604) (count := 4) rfl i hl hh
private theorem checked3600_3608 (i : Nat) (hl : 3600 ≤ i) (hh : i < 3608) :
    checkRoot i = true :=
  replay_split checked3600_3604 checked3604_3608 i hl hh
private theorem checked3608_3612 (i : Nat) (hl : 3608 ≤ i) (hh : i < 3612) :
    checkRoot i = true :=
  checkBlock_sound (start := 3608) (count := 4) rfl i hl hh
private theorem checked3612_3616 (i : Nat) (hl : 3612 ≤ i) (hh : i < 3616) :
    checkRoot i = true :=
  checkBlock_sound (start := 3612) (count := 4) rfl i hl hh
private theorem checked3608_3616 (i : Nat) (hl : 3608 ≤ i) (hh : i < 3616) :
    checkRoot i = true :=
  replay_split checked3608_3612 checked3612_3616 i hl hh
private theorem checked3600_3616 (i : Nat) (hl : 3600 ≤ i) (hh : i < 3616) :
    checkRoot i = true :=
  replay_split checked3600_3608 checked3608_3616 i hl hh
private theorem checked3584_3616 (i : Nat) (hl : 3584 ≤ i) (hh : i < 3616) :
    checkRoot i = true :=
  replay_split checked3584_3600 checked3600_3616 i hl hh
private theorem checked3616_3620 (i : Nat) (hl : 3616 ≤ i) (hh : i < 3620) :
    checkRoot i = true :=
  checkBlock_sound (start := 3616) (count := 4) rfl i hl hh
private theorem checked3620_3624 (i : Nat) (hl : 3620 ≤ i) (hh : i < 3624) :
    checkRoot i = true :=
  checkBlock_sound (start := 3620) (count := 4) rfl i hl hh
private theorem checked3616_3624 (i : Nat) (hl : 3616 ≤ i) (hh : i < 3624) :
    checkRoot i = true :=
  replay_split checked3616_3620 checked3620_3624 i hl hh
private theorem checked3624_3628 (i : Nat) (hl : 3624 ≤ i) (hh : i < 3628) :
    checkRoot i = true :=
  checkBlock_sound (start := 3624) (count := 4) rfl i hl hh
private theorem checked3628_3632 (i : Nat) (hl : 3628 ≤ i) (hh : i < 3632) :
    checkRoot i = true :=
  checkBlock_sound (start := 3628) (count := 4) rfl i hl hh
private theorem checked3624_3632 (i : Nat) (hl : 3624 ≤ i) (hh : i < 3632) :
    checkRoot i = true :=
  replay_split checked3624_3628 checked3628_3632 i hl hh
private theorem checked3616_3632 (i : Nat) (hl : 3616 ≤ i) (hh : i < 3632) :
    checkRoot i = true :=
  replay_split checked3616_3624 checked3624_3632 i hl hh
private theorem checked3632_3636 (i : Nat) (hl : 3632 ≤ i) (hh : i < 3636) :
    checkRoot i = true :=
  checkBlock_sound (start := 3632) (count := 4) rfl i hl hh
private theorem checked3636_3640 (i : Nat) (hl : 3636 ≤ i) (hh : i < 3640) :
    checkRoot i = true :=
  checkBlock_sound (start := 3636) (count := 4) rfl i hl hh
private theorem checked3632_3640 (i : Nat) (hl : 3632 ≤ i) (hh : i < 3640) :
    checkRoot i = true :=
  replay_split checked3632_3636 checked3636_3640 i hl hh
private theorem checked3640_3644 (i : Nat) (hl : 3640 ≤ i) (hh : i < 3644) :
    checkRoot i = true :=
  checkBlock_sound (start := 3640) (count := 4) rfl i hl hh
private theorem checked3644_3648 (i : Nat) (hl : 3644 ≤ i) (hh : i < 3648) :
    checkRoot i = true :=
  checkBlock_sound (start := 3644) (count := 4) rfl i hl hh
private theorem checked3640_3648 (i : Nat) (hl : 3640 ≤ i) (hh : i < 3648) :
    checkRoot i = true :=
  replay_split checked3640_3644 checked3644_3648 i hl hh
private theorem checked3632_3648 (i : Nat) (hl : 3632 ≤ i) (hh : i < 3648) :
    checkRoot i = true :=
  replay_split checked3632_3640 checked3640_3648 i hl hh
private theorem checked3616_3648 (i : Nat) (hl : 3616 ≤ i) (hh : i < 3648) :
    checkRoot i = true :=
  replay_split checked3616_3632 checked3632_3648 i hl hh
private theorem checked3584_3648 (i : Nat) (hl : 3584 ≤ i) (hh : i < 3648) :
    checkRoot i = true :=
  replay_split checked3584_3616 checked3616_3648 i hl hh
private theorem checked3648_3652 (i : Nat) (hl : 3648 ≤ i) (hh : i < 3652) :
    checkRoot i = true :=
  checkBlock_sound (start := 3648) (count := 4) rfl i hl hh
private theorem checked3652_3656 (i : Nat) (hl : 3652 ≤ i) (hh : i < 3656) :
    checkRoot i = true :=
  checkBlock_sound (start := 3652) (count := 4) rfl i hl hh
private theorem checked3648_3656 (i : Nat) (hl : 3648 ≤ i) (hh : i < 3656) :
    checkRoot i = true :=
  replay_split checked3648_3652 checked3652_3656 i hl hh
private theorem checked3656_3660 (i : Nat) (hl : 3656 ≤ i) (hh : i < 3660) :
    checkRoot i = true :=
  checkBlock_sound (start := 3656) (count := 4) rfl i hl hh
private theorem checked3660_3664 (i : Nat) (hl : 3660 ≤ i) (hh : i < 3664) :
    checkRoot i = true :=
  checkBlock_sound (start := 3660) (count := 4) rfl i hl hh
private theorem checked3656_3664 (i : Nat) (hl : 3656 ≤ i) (hh : i < 3664) :
    checkRoot i = true :=
  replay_split checked3656_3660 checked3660_3664 i hl hh
private theorem checked3648_3664 (i : Nat) (hl : 3648 ≤ i) (hh : i < 3664) :
    checkRoot i = true :=
  replay_split checked3648_3656 checked3656_3664 i hl hh
private theorem checked3664_3668 (i : Nat) (hl : 3664 ≤ i) (hh : i < 3668) :
    checkRoot i = true :=
  checkBlock_sound (start := 3664) (count := 4) rfl i hl hh
private theorem checked3668_3672 (i : Nat) (hl : 3668 ≤ i) (hh : i < 3672) :
    checkRoot i = true :=
  checkBlock_sound (start := 3668) (count := 4) rfl i hl hh
private theorem checked3664_3672 (i : Nat) (hl : 3664 ≤ i) (hh : i < 3672) :
    checkRoot i = true :=
  replay_split checked3664_3668 checked3668_3672 i hl hh
private theorem checked3672_3676 (i : Nat) (hl : 3672 ≤ i) (hh : i < 3676) :
    checkRoot i = true :=
  checkBlock_sound (start := 3672) (count := 4) rfl i hl hh
private theorem checked3676_3680 (i : Nat) (hl : 3676 ≤ i) (hh : i < 3680) :
    checkRoot i = true :=
  checkBlock_sound (start := 3676) (count := 4) rfl i hl hh
private theorem checked3672_3680 (i : Nat) (hl : 3672 ≤ i) (hh : i < 3680) :
    checkRoot i = true :=
  replay_split checked3672_3676 checked3676_3680 i hl hh
private theorem checked3664_3680 (i : Nat) (hl : 3664 ≤ i) (hh : i < 3680) :
    checkRoot i = true :=
  replay_split checked3664_3672 checked3672_3680 i hl hh
private theorem checked3648_3680 (i : Nat) (hl : 3648 ≤ i) (hh : i < 3680) :
    checkRoot i = true :=
  replay_split checked3648_3664 checked3664_3680 i hl hh
private theorem checked3680_3684 (i : Nat) (hl : 3680 ≤ i) (hh : i < 3684) :
    checkRoot i = true :=
  checkBlock_sound (start := 3680) (count := 4) rfl i hl hh
private theorem checked3684_3688 (i : Nat) (hl : 3684 ≤ i) (hh : i < 3688) :
    checkRoot i = true :=
  checkBlock_sound (start := 3684) (count := 4) rfl i hl hh
private theorem checked3680_3688 (i : Nat) (hl : 3680 ≤ i) (hh : i < 3688) :
    checkRoot i = true :=
  replay_split checked3680_3684 checked3684_3688 i hl hh
private theorem checked3688_3692 (i : Nat) (hl : 3688 ≤ i) (hh : i < 3692) :
    checkRoot i = true :=
  checkBlock_sound (start := 3688) (count := 4) rfl i hl hh
private theorem checked3692_3696 (i : Nat) (hl : 3692 ≤ i) (hh : i < 3696) :
    checkRoot i = true :=
  checkBlock_sound (start := 3692) (count := 4) rfl i hl hh
private theorem checked3688_3696 (i : Nat) (hl : 3688 ≤ i) (hh : i < 3696) :
    checkRoot i = true :=
  replay_split checked3688_3692 checked3692_3696 i hl hh
private theorem checked3680_3696 (i : Nat) (hl : 3680 ≤ i) (hh : i < 3696) :
    checkRoot i = true :=
  replay_split checked3680_3688 checked3688_3696 i hl hh
private theorem checked3696_3700 (i : Nat) (hl : 3696 ≤ i) (hh : i < 3700) :
    checkRoot i = true :=
  checkBlock_sound (start := 3696) (count := 4) rfl i hl hh
private theorem checked3700_3704 (i : Nat) (hl : 3700 ≤ i) (hh : i < 3704) :
    checkRoot i = true :=
  checkBlock_sound (start := 3700) (count := 4) rfl i hl hh
private theorem checked3696_3704 (i : Nat) (hl : 3696 ≤ i) (hh : i < 3704) :
    checkRoot i = true :=
  replay_split checked3696_3700 checked3700_3704 i hl hh
private theorem checked3704_3708 (i : Nat) (hl : 3704 ≤ i) (hh : i < 3708) :
    checkRoot i = true :=
  checkBlock_sound (start := 3704) (count := 4) rfl i hl hh
private theorem checked3708_3712 (i : Nat) (hl : 3708 ≤ i) (hh : i < 3712) :
    checkRoot i = true :=
  checkBlock_sound (start := 3708) (count := 4) rfl i hl hh
private theorem checked3704_3712 (i : Nat) (hl : 3704 ≤ i) (hh : i < 3712) :
    checkRoot i = true :=
  replay_split checked3704_3708 checked3708_3712 i hl hh
private theorem checked3696_3712 (i : Nat) (hl : 3696 ≤ i) (hh : i < 3712) :
    checkRoot i = true :=
  replay_split checked3696_3704 checked3704_3712 i hl hh
private theorem checked3680_3712 (i : Nat) (hl : 3680 ≤ i) (hh : i < 3712) :
    checkRoot i = true :=
  replay_split checked3680_3696 checked3696_3712 i hl hh
private theorem checked3648_3712 (i : Nat) (hl : 3648 ≤ i) (hh : i < 3712) :
    checkRoot i = true :=
  replay_split checked3648_3680 checked3680_3712 i hl hh
private theorem checked3584_3712 (i : Nat) (hl : 3584 ≤ i) (hh : i < 3712) :
    checkRoot i = true :=
  replay_split checked3584_3648 checked3648_3712 i hl hh

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 3584 ≤ i)
    (hh : i < 3712) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked3584_3712 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots3584
