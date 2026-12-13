/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block2/Roots5632
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block2/Roots5632.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Data

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots5632

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 6653), (1, leaf 6654)],
  branch [(0, leaf 6653), (1, leaf 6655)],
  branch [(0, leaf 6656), (1, leaf 6657)],
  branch [(0, leaf 6644), (1, leaf 6645)],
  branch [(0, leaf 6646), (1, leaf 6647)],
  branch [(0, leaf 6658), (1, leaf 6659)],
  branch [(0, leaf 6644), (1, leaf 6645)],
  branch [(0, leaf 6648), (1, leaf 6649)],
  branch [(0, leaf 6650), (1, leaf 6660)],
  branch [(0, leaf 6646), (1, leaf 6647)],
  branch [(0, leaf 6646), (1, leaf 6647)],
  branch [(0, leaf 6648), (1, leaf 6649)],
  branch [(0, leaf 6650), (1, leaf 6651)],
  branch [(0, leaf 6646), (1, leaf 6647)],
  branch [(0, leaf 6646), (1, leaf 6647)],
  branch [(0, leaf 6653), (1, leaf 6654)],
  branch [(0, leaf 6656), (1, leaf 6657)],
  branch [(0, leaf 6646), (1, leaf 6647)],
  branch [(0, leaf 6661), (1, leaf 6662)],
  branch [(0, leaf 6663), (1, leaf 6664)],
  branch [(0, leaf 6665), (1, leaf 6666)],
  branch [(0, leaf 6661), (1, leaf 6662)],
  branch [(0, leaf 6665), (1, leaf 6666)],
  branch [(0, leaf 6667), (1, leaf 6668)],
  branch [(0, leaf 6669), (1, leaf 6670)],
  branch [(0, leaf 6671), (1, leaf 6672)],
  branch [(0, leaf 6671), (1, leaf 6672)],
  branch [(0, leaf 6661), (1, leaf 6662)],
  branch [(0, leaf 6665), (1, leaf 6666)],
  branch [(0, leaf 6673), (1, leaf 6674)],
  branch [(0, leaf 6675), (1, leaf 6676)],
  branch [(0, leaf 6673), (1, leaf 6674)],
  branch [(0, leaf 6673), (1, leaf 6674)],
  branch [(0, leaf 6677), (1, leaf 6678)],
  branch [(0, leaf 6679), (1, leaf 6680)],
  branch [(0, leaf 6681), (1, leaf 6368)],
  branch [(0, leaf 6675), (1, leaf 6682)],
  branch [(0, leaf 6673), (1, leaf 6674)],
  branch [(0, leaf 6677), (1, leaf 6678)],
  branch [(0, leaf 6683), (1, leaf 6684)],
  branch [(0, leaf 6685), (1, leaf 6686)],
  branch [(0, leaf 6687), (1, leaf 6688)],
  branch [(0, leaf 6689), (1, leaf 6690)],
  branch [(0, leaf 6685), (1, leaf 6686)],
  branch [(0, leaf 6691), (1, leaf 6692)],
  branch [(0, leaf 6693), (1, leaf 6694)],
  branch [(0, leaf 6695), (1, leaf 6696)],
  branch [(0, leaf 6697), (1, leaf 6698)],
  branch [(0, leaf 6693), (1, leaf 6694)],
  branch [(0, leaf 6699), (1, leaf 6700)],
  branch [(0, leaf 6695), (1, leaf 6696)],
  branch [(0, leaf 6691), (1, leaf 6692)],
  branch [(0, leaf 6701), (1, leaf 6702)],
  branch [(0, leaf 6703), (1, leaf 6704)],
  branch [(0, leaf 6685), (1, leaf 6686)],
  branch [(0, leaf 6689), (1, leaf 6690)],
  branch [(0, leaf 6705), (1, leaf 6706)],
  branch [(0, leaf 6685), (1, leaf 6686)],
  branch [(0, leaf 6691), (1, leaf 6692)],
  branch [(0, leaf 6707), (1, leaf 6708)],
  branch [(0, leaf 6709), (1, leaf 6710)],
  branch [(0, leaf 6711), (1, leaf 6395)],
  branch [(0, leaf 6712), (1, leaf 6713)],
  branch [(0, leaf 6707), (1, leaf 6708)],
  branch [(0, leaf 6714), (1, leaf 6715)],
  branch [(0, leaf 6716), (1, leaf 6717)],
  branch [(0, leaf 6714), (1, leaf 6715)],
  branch [(0, leaf 6718), (1, leaf 6719)],
  branch [(0, leaf 6720), (1, leaf 6395)],
  branch [(0, leaf 6707), (1, leaf 6708)],
  branch [(0, leaf 6707), (1, leaf 6708)],
  branch [(0, leaf 6260), (1, leaf 6721)],
  branch [(0, leaf 6722), (1, leaf 6723)],
  branch [(0, leaf 6724), (1, leaf 6647)],
  branch [(0, leaf 6724), (1, leaf 6647)],
  branch [(0, leaf 6724), (1, leaf 6647)],
  branch [(0, leaf 6724), (1, leaf 6647)],
  branch [(0, leaf 6725), (1, leaf 6726)],
  branch [(0, leaf 6727), (1, leaf 6728)],
  branch [(0, leaf 6724), (1, leaf 6647)],
  branch [(0, leaf 6729), (1, leaf 6726)],
  branch [(0, leaf 6730), (1, leaf 6666)],
  branch [(0, leaf 6731), (1, leaf 6732)],
  branch [(0, leaf 6733), (1, leaf 6732)],
  branch [(0, leaf 6734), (1, leaf 6735)],
  branch [(0, leaf 6685), (1, leaf 6686)],
  branch [(0, leaf 6736), (1, leaf 6737)],
  branch [(0, leaf 6738), (1, leaf 6395)],
  branch [(0, leaf 6707), (1, leaf 6708)],
  branch [(0, leaf 6739), (1, leaf 6740)],
  branch [(0, leaf 6725), (1, leaf 6726)],
  branch [(0, leaf 6741), (1, leaf 6742)],
  branch [(0, leaf 6743), (1, leaf 6744)],
  branch [(0, leaf 6745), (1, leaf 6746)],
  branch [(0, leaf 6747), (1, leaf 6748)],
  branch [(0, leaf 6749), (1, leaf 6750)],
  branch [(0, leaf 6751), (1, leaf 6752)],
  branch [(0, leaf 6753), (1, leaf 6752)],
  branch [(0, leaf 6754), (1, leaf 6755)],
  branch [(0, leaf 6756), (1, leaf 6757)],
  branch [(0, leaf 6758), (1, leaf 6755)],
  branch [(0, leaf 6759), (1, leaf 6755)],
  branch [(0, leaf 6760), (1, leaf 6761)],
  branch [(0, leaf 6762), (1, leaf 6763)],
  branch [(0, leaf 6764), (32, leaf 6765)],
  branch [(0, leaf 6766), (1, leaf 6767)],
  branch [(0, leaf 6768), (1, leaf 6769)],
  branch [(0, leaf 6768), (1, leaf 6769)],
  branch [(0, leaf 6770), (1, leaf 6771)],
  branch [(0, leaf 6772), (1, leaf 6773)],
  branch [(0, leaf 6766), (1, leaf 6767)],
  branch [(0, leaf 6768), (1, leaf 6769)],
  branch [(0, leaf 6768), (1, leaf 6769)],
  branch [(0, leaf 6774), (1, leaf 6775)],
  branch [(0, leaf 6772), (1, leaf 6773)],
  branch [(0, leaf 6766), (1, leaf 6767)],
  branch [(0, leaf 6776), (1, leaf 6777)],
  branch [(0, leaf 6778), (128, leaf 6779), (129, leaf 6777)],
  branch [(0, leaf 6780), (1, leaf 6781)],
  branch [(0, leaf 6782), (1, leaf 6783)],
  branch [(0, leaf 6784), (1, leaf 6785)],
  branch [(0, leaf 6782), (1, leaf 6783)],
  branch [(0, leaf 6786), (1, leaf 6787)],
  branch [(0, leaf 6788), (1, leaf 6789)],
  branch [(0, leaf 6790), (1, leaf 6791)],
  branch [(0, leaf 6792), (1, leaf 6793)],
  branch [(0, leaf 6794), (1, leaf 6795)],
  branch [(0, leaf 6796), (1, leaf 6797)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 4 8 (catalog8 i) (roots.getD (i - 5632) (leaf 0))

private theorem checked5632_5636 (i : Nat) (hl : 5632 ≤ i) (hh : i < 5636) :
    checkRoot i = true :=
  checkBlock_sound (start := 5632) (count := 4) rfl i hl hh
private theorem checked5636_5640 (i : Nat) (hl : 5636 ≤ i) (hh : i < 5640) :
    checkRoot i = true :=
  checkBlock_sound (start := 5636) (count := 4) rfl i hl hh
private theorem checked5632_5640 (i : Nat) (hl : 5632 ≤ i) (hh : i < 5640) :
    checkRoot i = true :=
  replay_split checked5632_5636 checked5636_5640 i hl hh
private theorem checked5640_5644 (i : Nat) (hl : 5640 ≤ i) (hh : i < 5644) :
    checkRoot i = true :=
  checkBlock_sound (start := 5640) (count := 4) rfl i hl hh
private theorem checked5644_5648 (i : Nat) (hl : 5644 ≤ i) (hh : i < 5648) :
    checkRoot i = true :=
  checkBlock_sound (start := 5644) (count := 4) rfl i hl hh
private theorem checked5640_5648 (i : Nat) (hl : 5640 ≤ i) (hh : i < 5648) :
    checkRoot i = true :=
  replay_split checked5640_5644 checked5644_5648 i hl hh
private theorem checked5632_5648 (i : Nat) (hl : 5632 ≤ i) (hh : i < 5648) :
    checkRoot i = true :=
  replay_split checked5632_5640 checked5640_5648 i hl hh
private theorem checked5648_5652 (i : Nat) (hl : 5648 ≤ i) (hh : i < 5652) :
    checkRoot i = true :=
  checkBlock_sound (start := 5648) (count := 4) rfl i hl hh
private theorem checked5652_5656 (i : Nat) (hl : 5652 ≤ i) (hh : i < 5656) :
    checkRoot i = true :=
  checkBlock_sound (start := 5652) (count := 4) rfl i hl hh
private theorem checked5648_5656 (i : Nat) (hl : 5648 ≤ i) (hh : i < 5656) :
    checkRoot i = true :=
  replay_split checked5648_5652 checked5652_5656 i hl hh
private theorem checked5656_5660 (i : Nat) (hl : 5656 ≤ i) (hh : i < 5660) :
    checkRoot i = true :=
  checkBlock_sound (start := 5656) (count := 4) rfl i hl hh
private theorem checked5660_5664 (i : Nat) (hl : 5660 ≤ i) (hh : i < 5664) :
    checkRoot i = true :=
  checkBlock_sound (start := 5660) (count := 4) rfl i hl hh
private theorem checked5656_5664 (i : Nat) (hl : 5656 ≤ i) (hh : i < 5664) :
    checkRoot i = true :=
  replay_split checked5656_5660 checked5660_5664 i hl hh
private theorem checked5648_5664 (i : Nat) (hl : 5648 ≤ i) (hh : i < 5664) :
    checkRoot i = true :=
  replay_split checked5648_5656 checked5656_5664 i hl hh
private theorem checked5632_5664 (i : Nat) (hl : 5632 ≤ i) (hh : i < 5664) :
    checkRoot i = true :=
  replay_split checked5632_5648 checked5648_5664 i hl hh
private theorem checked5664_5668 (i : Nat) (hl : 5664 ≤ i) (hh : i < 5668) :
    checkRoot i = true :=
  checkBlock_sound (start := 5664) (count := 4) rfl i hl hh
private theorem checked5668_5672 (i : Nat) (hl : 5668 ≤ i) (hh : i < 5672) :
    checkRoot i = true :=
  checkBlock_sound (start := 5668) (count := 4) rfl i hl hh
private theorem checked5664_5672 (i : Nat) (hl : 5664 ≤ i) (hh : i < 5672) :
    checkRoot i = true :=
  replay_split checked5664_5668 checked5668_5672 i hl hh
private theorem checked5672_5676 (i : Nat) (hl : 5672 ≤ i) (hh : i < 5676) :
    checkRoot i = true :=
  checkBlock_sound (start := 5672) (count := 4) rfl i hl hh
private theorem checked5676_5680 (i : Nat) (hl : 5676 ≤ i) (hh : i < 5680) :
    checkRoot i = true :=
  checkBlock_sound (start := 5676) (count := 4) rfl i hl hh
private theorem checked5672_5680 (i : Nat) (hl : 5672 ≤ i) (hh : i < 5680) :
    checkRoot i = true :=
  replay_split checked5672_5676 checked5676_5680 i hl hh
private theorem checked5664_5680 (i : Nat) (hl : 5664 ≤ i) (hh : i < 5680) :
    checkRoot i = true :=
  replay_split checked5664_5672 checked5672_5680 i hl hh
private theorem checked5680_5684 (i : Nat) (hl : 5680 ≤ i) (hh : i < 5684) :
    checkRoot i = true :=
  checkBlock_sound (start := 5680) (count := 4) rfl i hl hh
private theorem checked5684_5688 (i : Nat) (hl : 5684 ≤ i) (hh : i < 5688) :
    checkRoot i = true :=
  checkBlock_sound (start := 5684) (count := 4) rfl i hl hh
private theorem checked5680_5688 (i : Nat) (hl : 5680 ≤ i) (hh : i < 5688) :
    checkRoot i = true :=
  replay_split checked5680_5684 checked5684_5688 i hl hh
private theorem checked5688_5692 (i : Nat) (hl : 5688 ≤ i) (hh : i < 5692) :
    checkRoot i = true :=
  checkBlock_sound (start := 5688) (count := 4) rfl i hl hh
private theorem checked5692_5696 (i : Nat) (hl : 5692 ≤ i) (hh : i < 5696) :
    checkRoot i = true :=
  checkBlock_sound (start := 5692) (count := 4) rfl i hl hh
private theorem checked5688_5696 (i : Nat) (hl : 5688 ≤ i) (hh : i < 5696) :
    checkRoot i = true :=
  replay_split checked5688_5692 checked5692_5696 i hl hh
private theorem checked5680_5696 (i : Nat) (hl : 5680 ≤ i) (hh : i < 5696) :
    checkRoot i = true :=
  replay_split checked5680_5688 checked5688_5696 i hl hh
private theorem checked5664_5696 (i : Nat) (hl : 5664 ≤ i) (hh : i < 5696) :
    checkRoot i = true :=
  replay_split checked5664_5680 checked5680_5696 i hl hh
private theorem checked5632_5696 (i : Nat) (hl : 5632 ≤ i) (hh : i < 5696) :
    checkRoot i = true :=
  replay_split checked5632_5664 checked5664_5696 i hl hh
private theorem checked5696_5700 (i : Nat) (hl : 5696 ≤ i) (hh : i < 5700) :
    checkRoot i = true :=
  checkBlock_sound (start := 5696) (count := 4) rfl i hl hh
private theorem checked5700_5704 (i : Nat) (hl : 5700 ≤ i) (hh : i < 5704) :
    checkRoot i = true :=
  checkBlock_sound (start := 5700) (count := 4) rfl i hl hh
private theorem checked5696_5704 (i : Nat) (hl : 5696 ≤ i) (hh : i < 5704) :
    checkRoot i = true :=
  replay_split checked5696_5700 checked5700_5704 i hl hh
private theorem checked5704_5708 (i : Nat) (hl : 5704 ≤ i) (hh : i < 5708) :
    checkRoot i = true :=
  checkBlock_sound (start := 5704) (count := 4) rfl i hl hh
private theorem checked5708_5712 (i : Nat) (hl : 5708 ≤ i) (hh : i < 5712) :
    checkRoot i = true :=
  checkBlock_sound (start := 5708) (count := 4) rfl i hl hh
private theorem checked5704_5712 (i : Nat) (hl : 5704 ≤ i) (hh : i < 5712) :
    checkRoot i = true :=
  replay_split checked5704_5708 checked5708_5712 i hl hh
private theorem checked5696_5712 (i : Nat) (hl : 5696 ≤ i) (hh : i < 5712) :
    checkRoot i = true :=
  replay_split checked5696_5704 checked5704_5712 i hl hh
private theorem checked5712_5716 (i : Nat) (hl : 5712 ≤ i) (hh : i < 5716) :
    checkRoot i = true :=
  checkBlock_sound (start := 5712) (count := 4) rfl i hl hh
private theorem checked5716_5720 (i : Nat) (hl : 5716 ≤ i) (hh : i < 5720) :
    checkRoot i = true :=
  checkBlock_sound (start := 5716) (count := 4) rfl i hl hh
private theorem checked5712_5720 (i : Nat) (hl : 5712 ≤ i) (hh : i < 5720) :
    checkRoot i = true :=
  replay_split checked5712_5716 checked5716_5720 i hl hh
private theorem checked5720_5724 (i : Nat) (hl : 5720 ≤ i) (hh : i < 5724) :
    checkRoot i = true :=
  checkBlock_sound (start := 5720) (count := 4) rfl i hl hh
private theorem checked5724_5728 (i : Nat) (hl : 5724 ≤ i) (hh : i < 5728) :
    checkRoot i = true :=
  checkBlock_sound (start := 5724) (count := 4) rfl i hl hh
private theorem checked5720_5728 (i : Nat) (hl : 5720 ≤ i) (hh : i < 5728) :
    checkRoot i = true :=
  replay_split checked5720_5724 checked5724_5728 i hl hh
private theorem checked5712_5728 (i : Nat) (hl : 5712 ≤ i) (hh : i < 5728) :
    checkRoot i = true :=
  replay_split checked5712_5720 checked5720_5728 i hl hh
private theorem checked5696_5728 (i : Nat) (hl : 5696 ≤ i) (hh : i < 5728) :
    checkRoot i = true :=
  replay_split checked5696_5712 checked5712_5728 i hl hh
private theorem checked5728_5732 (i : Nat) (hl : 5728 ≤ i) (hh : i < 5732) :
    checkRoot i = true :=
  checkBlock_sound (start := 5728) (count := 4) rfl i hl hh
private theorem checked5732_5736 (i : Nat) (hl : 5732 ≤ i) (hh : i < 5736) :
    checkRoot i = true :=
  checkBlock_sound (start := 5732) (count := 4) rfl i hl hh
private theorem checked5728_5736 (i : Nat) (hl : 5728 ≤ i) (hh : i < 5736) :
    checkRoot i = true :=
  replay_split checked5728_5732 checked5732_5736 i hl hh
private theorem checked5736_5740 (i : Nat) (hl : 5736 ≤ i) (hh : i < 5740) :
    checkRoot i = true :=
  checkBlock_sound (start := 5736) (count := 4) rfl i hl hh
private theorem checked5740_5744 (i : Nat) (hl : 5740 ≤ i) (hh : i < 5744) :
    checkRoot i = true :=
  checkBlock_sound (start := 5740) (count := 4) rfl i hl hh
private theorem checked5736_5744 (i : Nat) (hl : 5736 ≤ i) (hh : i < 5744) :
    checkRoot i = true :=
  replay_split checked5736_5740 checked5740_5744 i hl hh
private theorem checked5728_5744 (i : Nat) (hl : 5728 ≤ i) (hh : i < 5744) :
    checkRoot i = true :=
  replay_split checked5728_5736 checked5736_5744 i hl hh
private theorem checked5744_5748 (i : Nat) (hl : 5744 ≤ i) (hh : i < 5748) :
    checkRoot i = true :=
  checkBlock_sound (start := 5744) (count := 4) rfl i hl hh
private theorem checked5748_5752 (i : Nat) (hl : 5748 ≤ i) (hh : i < 5752) :
    checkRoot i = true :=
  checkBlock_sound (start := 5748) (count := 4) rfl i hl hh
private theorem checked5744_5752 (i : Nat) (hl : 5744 ≤ i) (hh : i < 5752) :
    checkRoot i = true :=
  replay_split checked5744_5748 checked5748_5752 i hl hh
private theorem checked5752_5756 (i : Nat) (hl : 5752 ≤ i) (hh : i < 5756) :
    checkRoot i = true :=
  checkBlock_sound (start := 5752) (count := 4) rfl i hl hh
private theorem checked5756_5760 (i : Nat) (hl : 5756 ≤ i) (hh : i < 5760) :
    checkRoot i = true :=
  checkBlock_sound (start := 5756) (count := 4) rfl i hl hh
private theorem checked5752_5760 (i : Nat) (hl : 5752 ≤ i) (hh : i < 5760) :
    checkRoot i = true :=
  replay_split checked5752_5756 checked5756_5760 i hl hh
private theorem checked5744_5760 (i : Nat) (hl : 5744 ≤ i) (hh : i < 5760) :
    checkRoot i = true :=
  replay_split checked5744_5752 checked5752_5760 i hl hh
private theorem checked5728_5760 (i : Nat) (hl : 5728 ≤ i) (hh : i < 5760) :
    checkRoot i = true :=
  replay_split checked5728_5744 checked5744_5760 i hl hh
private theorem checked5696_5760 (i : Nat) (hl : 5696 ≤ i) (hh : i < 5760) :
    checkRoot i = true :=
  replay_split checked5696_5728 checked5728_5760 i hl hh
private theorem checked5632_5760 (i : Nat) (hl : 5632 ≤ i) (hh : i < 5760) :
    checkRoot i = true :=
  replay_split checked5632_5696 checked5696_5760 i hl hh

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 5632 ≤ i)
    (hh : i < 5760) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked5632_5760 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots5632
