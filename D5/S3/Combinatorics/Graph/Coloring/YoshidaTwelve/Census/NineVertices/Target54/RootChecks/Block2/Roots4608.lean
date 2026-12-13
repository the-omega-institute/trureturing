/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block2/Roots4608
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block2/Roots4608.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Data

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots4608

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 5720), (1, leaf 5658)],
  branch [(0, leaf 5721), (1, leaf 5096)],
  branch [(0, leaf 5689), (1, leaf 5096)],
  branch [(0, leaf 5721), (1, leaf 5096)],
  branch [(0, leaf 5722), (1, leaf 5128)],
  branch [(0, leaf 5723), (128, leaf 5691)],
  branch [(0, leaf 5696), (1, leaf 5087)],
  branch [(0, leaf 5689), (1, leaf 5096)],
  branch [(0, leaf 5724), (1, leaf 5725)],
  branch [(0, leaf 5726), (1, leaf 5727)],
  branch [(0, leaf 5728), (1, leaf 5729)],
  branch [(0, leaf 5730), (1, leaf 5729)],
  branch [(0, leaf 5731), (1, leaf 5732)],
  branch [(0, leaf 5733), (1, leaf 5734)],
  branch [(0, leaf 5735), (1, leaf 5732)],
  branch [(0, leaf 5736), (1, leaf 5737)],
  branch [(0, leaf 5738), (1, leaf 5725)],
  branch [(0, leaf 5726), (1, leaf 5727)],
  branch [(0, leaf 5728), (1, leaf 5729)],
  branch [(0, leaf 5739), (1, leaf 5732)],
  branch [(0, leaf 5740), (128, leaf 5741)],
  branch [(0, leaf 5742), (1, leaf 5743)],
  branch [(0, leaf 5744), (1, leaf 5743)],
  branch [(0, leaf 5745), (1, leaf 5743)],
  branch [(0, leaf 5746), (1, leaf 5725)],
  branch [(0, leaf 5747), (1, leaf 5748)],
  branch [(0, leaf 5749), (1, leaf 5748)],
  branch [(0, leaf 5750), (1, leaf 5751)],
  branch [(0, leaf 5752), (1, leaf 5753)],
  branch [(0, leaf 5750), (1, leaf 5751)],
  branch [(0, leaf 5754), (1, leaf 5755)],
  branch [(0, leaf 5756), (1, leaf 5757)],
  branch [(0, leaf 5747), (1, leaf 5748)],
  branch [(0, leaf 5749), (1, leaf 5748)],
  branch [(0, leaf 5758), (1, leaf 5759)],
  branch [(0, leaf 5760), (1, leaf 5761)],
  branch [(0, leaf 5762), (1, leaf 5763), (3, leaf 5764), (7, leaf 5765), (15, leaf 5766)],
  branch [(0, leaf 5767), (1, leaf 5768)],
  branch [(0, leaf 5769), (1, leaf 5770)],
  branch [(0, leaf 5760), (1, leaf 5761)],
  branch [(0, leaf 5771), (1, leaf 5772)],
  branch [(0, leaf 5773), (1, leaf 5774)],
  branch [(0, leaf 5775), (1, leaf 5776)],
  branch [(0, leaf 5777), (1, leaf 5778)],
  branch [(0, leaf 5779), (1, leaf 5778)],
  branch [(0, leaf 5779), (1, leaf 5778)],
  branch [(0, leaf 5780), (1, leaf 5781)],
  branch [(0, leaf 5782), (1, leaf 5783)],
  branch [(0, leaf 5784), (1, leaf 5785)],
  branch [(0, leaf 5786), (1, leaf 5787)],
  branch [(0, leaf 5780), (1, leaf 5781)],
  branch [(0, leaf 5780), (1, leaf 5781)],
  branch [(0, leaf 5788), (1, leaf 5789)],
  branch [(0, leaf 5779), (1, leaf 5778)],
  branch [(0, leaf 5780), (1, leaf 5781)],
  branch [(0, leaf 5790), (1, leaf 5748)],
  branch [(0, leaf 5790), (1, leaf 5748)],
  branch [(0, leaf 5791), (1, leaf 5792)],
  branch [(0, leaf 5793), (1, leaf 5792)],
  branch [(0, leaf 5794), (1, leaf 5795)],
  branch [(0, leaf 5793), (1, leaf 5792)],
  branch [(0, leaf 5794), (1, leaf 5795)],
  branch [(0, leaf 5796), (1, leaf 5792)],
  branch [(0, leaf 5797), (1, leaf 5798)],
  branch [(0, leaf 5794), (1, leaf 5795)],
  branch [(0, leaf 5794), (1, leaf 5795)],
  branch [(0, leaf 5799), (1, leaf 5800)],
  branch [(0, leaf 5791), (1, leaf 5792)],
  branch [(0, leaf 5793), (1, leaf 5792)],
  branch [(0, leaf 5797), (1, leaf 5798)],
  branch [(0, leaf 5794), (1, leaf 5795)],
  branch [(0, leaf 5801), (128, leaf 5802)],
  branch [(0, leaf 5803), (1, leaf 5792)],
  branch [(0, leaf 5804), (1, leaf 5792)],
  branch [(0, leaf 5805), (1, leaf 5792)],
  branch [(0, leaf 5806), (1, leaf 5807)],
  branch [(0, leaf 5808), (1, leaf 5809)],
  branch [(0, leaf 5808), (1, leaf 5809)],
  branch [(0, leaf 5810), (1, leaf 5811)],
  branch [(0, leaf 5804), (1, leaf 5792)],
  branch [(0, leaf 5808), (1, leaf 5809)],
  branch [(0, leaf 5812), (1, leaf 5813)],
  branch [(0, leaf 5814), (1, leaf 5815)],
  branch [(0, leaf 5816), (1, leaf 5813)],
  branch [(0, leaf 5817), (1, leaf 5818)],
  branch [(0, leaf 5425), (1, leaf 5819)],
  branch [(0, leaf 5820), (1, leaf 5813)],
  branch [(0, leaf 5817), (1, leaf 5818)],
  branch [(0, leaf 5821), (128, leaf 5822)],
  branch [(0, leaf 5823), (1, leaf 5792)],
  branch [(0, leaf 5823), (1, leaf 5792)],
  branch [(0, leaf 5824), (1, leaf 5825)],
  branch [(0, leaf 5820), (1, leaf 5813)],
  branch [(0, leaf 5826), (1, leaf 5827)],
  branch [(0, leaf 5828), (1, leaf 5829)],
  branch [(0, leaf 5830), (1, leaf 5831), (3, leaf 5832), (7, leaf 5833), (15, leaf 5834)],
  branch [(0, leaf 5835), (1, leaf 5836)],
  branch [(0, leaf 5837), (1, leaf 5838), (3, leaf 5839), (7, leaf 5840), (15, leaf 5841)],
  branch [(0, leaf 5842), (1, leaf 5843)],
  branch [(0, leaf 5830), (1, leaf 5844), (3, leaf 5845), (7, leaf 5846), (15, leaf 5834)],
  branch [(0, leaf 5835), (1, leaf 5836)],
  branch [(0, leaf 5847), (1, leaf 5848)],
  branch [(0, leaf 5849), (1, leaf 5850), (3, leaf 5851), (7, leaf 5852), (8, leaf 5853), (23, leaf 5854), (55, leaf 5855), (119, leaf 5856), (247, branch [(0, leaf 1177), (1, leaf 1178)]), (255, leaf 5834)],
  branch [(0, leaf 5857), (128, leaf 5858), (129, leaf 5859), (131, leaf 5860)],
  branch [(0, leaf 5861), (1, leaf 5862)],
  branch [(0, leaf 5863), (1, leaf 5864)],
  branch [(0, leaf 5865), (1, leaf 5866)],
  branch [(0, leaf 5867), (1, leaf 5866)],
  branch [(0, leaf 5868), (1, leaf 5869)],
  branch [(0, leaf 5868), (1, leaf 5870)],
  branch [(0, leaf 5871), (1, leaf 5872)],
  branch [(0, leaf 5873), (1, leaf 5866)],
  branch [(0, leaf 5867), (1, leaf 5866)],
  branch [(0, leaf 5868), (1, leaf 5874)],
  branch [(0, leaf 5868), (1, leaf 5870)],
  branch [(0, leaf 5871), (1, leaf 5875)],
  branch [(0, leaf 5868), (1, leaf 5870)],
  branch [(0, leaf 5871), (1, leaf 5872)],
  branch [(0, leaf 5871), (1, leaf 5876)],
  branch [(0, leaf 5877), (1, leaf 5878)],
  branch [(0, leaf 5863), (1, leaf 5864)],
  branch [(0, leaf 5865), (1, leaf 5866)],
  branch [(0, leaf 5868), (1, leaf 5879)],
  branch [(0, leaf 5861), (1, leaf 5862)],
  branch [(0, leaf 5863), (1, leaf 5864)],
  branch [(0, leaf 5865), (1, leaf 5866)],
  branch [(0, leaf 5868), (1, leaf 5879)],
  branch [(0, leaf 5867), (1, leaf 5866)]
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

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 4608 ≤ i)
    (hh : i < 4736) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked4608_4736 i hl hh)

set_option linter.style.longLine.maxLineLength 208

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots4608
