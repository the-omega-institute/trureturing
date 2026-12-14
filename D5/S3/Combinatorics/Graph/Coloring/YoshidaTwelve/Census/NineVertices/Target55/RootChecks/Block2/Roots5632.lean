/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block2/Roots5632
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block2/Roots5632.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots5632

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 5575), (1, leaf 5576)],
  branch [(0, leaf 5575), (1, leaf 5577)],
  branch [(0, leaf 5578), (1, leaf 5579)],
  branch [(0, leaf 5567), (1, leaf 5568)],
  branch [(0, leaf 5569), (1, leaf 5570)],
  branch [(0, leaf 5580), (1, leaf 5581)],
  branch [(0, leaf 5567), (1, leaf 5568)],
  branch [(0, leaf 5571), (1, leaf 5572)],
  branch [(0, leaf 5573), (1, leaf 5574)],
  branch [(0, leaf 5569), (1, leaf 5570)],
  branch [(0, leaf 5569), (1, leaf 5570)],
  branch [(0, leaf 5571), (1, leaf 5572)],
  branch [(0, leaf 5573), (1, leaf 5574)],
  branch [(0, leaf 5569), (1, leaf 5570)],
  branch [(0, leaf 5569), (1, leaf 5570)],
  branch [(0, leaf 5575), (1, leaf 5576)],
  branch [(0, leaf 5578), (1, leaf 5579)],
  branch [(0, leaf 5569), (1, leaf 5570)],
  branch [(0, leaf 5582), (1, leaf 5583)],
  branch [(0, leaf 5584), (1, leaf 5585)],
  branch [(0, leaf 5586), (1, leaf 5587)],
  branch [(0, leaf 5582), (1, leaf 5583)],
  branch [(0, leaf 5586), (1, leaf 5587)],
  branch [(0, leaf 5588), (1, leaf 5589)],
  branch [(0, leaf 5590), (1, leaf 5591)],
  branch [(0, leaf 5592), (1, leaf 5593)],
  branch [(0, leaf 5592), (1, leaf 5593)],
  branch [(0, leaf 5582), (1, leaf 5583)],
  branch [(0, leaf 5586), (1, leaf 5587)],
  branch [(0, leaf 5594), (1, leaf 5595)],
  branch [(0, leaf 5596), (1, leaf 5597)],
  branch [(0, leaf 5594), (1, leaf 5595)],
  branch [(0, leaf 5594), (1, leaf 5595)],
  branch [(0, leaf 5598), (1, leaf 5599)],
  branch [(0, leaf 5598), (1, leaf 5599)],
  branch [(0, leaf 5600), (1, leaf 5601)],
  branch [(0, leaf 5596), (1, leaf 5597)],
  branch [(0, leaf 5594), (1, leaf 5595)],
  branch [(0, leaf 5598), (1, leaf 5599)],
  branch [(0, leaf 5586), (1, leaf 5602)],
  branch [(0, leaf 5592), (1, leaf 5603)],
  branch [(0, leaf 5584), (1, leaf 5604)],
  branch [(0, leaf 5586), (1, leaf 5602)],
  branch [(0, leaf 5592), (1, leaf 5603)],
  branch [(0, leaf 5586), (1, leaf 5602)],
  branch [(0, leaf 5584), (1, leaf 5604)],
  branch [(0, leaf 5586), (1, leaf 5602)],
  branch [(0, leaf 5586), (1, leaf 5602)],
  branch [(0, leaf 5584), (1, leaf 5604)],
  branch [(0, leaf 5582), (1, leaf 5605)],
  branch [(0, leaf 5586), (1, leaf 5602)],
  branch [(0, leaf 5586), (1, leaf 5602)],
  branch [(0, leaf 5606), (1, leaf 5589)],
  branch [(0, leaf 5590), (1, leaf 5607)],
  branch [(0, leaf 5592), (1, leaf 5603)],
  branch [(0, leaf 5586), (1, leaf 5602)],
  branch [(0, leaf 5608), (1, leaf 5609)],
  branch [(0, leaf 5592), (1, leaf 5603)],
  branch [(0, leaf 5586), (1, leaf 5602)],
  branch [(0, leaf 5610), (1, leaf 5611)],
  branch [(0, leaf 5612), (1, leaf 5613)],
  branch [(0, leaf 5614), (1, leaf 5611)],
  branch [(0, leaf 5612), (1, leaf 5613)],
  branch [(0, leaf 5610), (1, leaf 5611)],
  branch [(0, leaf 5612), (1, leaf 5613)],
  branch [(0, leaf 5615), (1, leaf 5616)],
  branch [(0, leaf 5612), (1, leaf 5613)],
  branch [(0, leaf 5617), (1, leaf 5618)],
  branch [(0, leaf 5619), (1, leaf 5611)],
  branch [(0, leaf 5610), (1, leaf 5611)],
  branch [(0, leaf 5610), (1, leaf 5611)],
  branch [(0, leaf 5620), (1, leaf 5579)],
  branch [(0, leaf 5621), (1, leaf 5622)],
  branch [(0, leaf 5569), (1, leaf 5570)],
  branch [(0, leaf 5569), (1, leaf 5570)],
  branch [(0, leaf 5569), (1, leaf 5570)],
  branch [(0, leaf 5569), (1, leaf 5570)],
  branch [(0, leaf 5578), (1, leaf 5611)],
  branch [(0, leaf 5567), (1, leaf 5611)],
  branch [(0, leaf 5569), (1, leaf 5570)],
  branch [(0, leaf 5580), (1, leaf 5611)],
  branch [(0, leaf 5586), (1, leaf 5587)],
  branch [(0, leaf 5590), (1, leaf 5623)],
  branch [(0, leaf 5592), (1, leaf 5623)],
  branch [(0, leaf 5590), (1, leaf 5607)],
  branch [(0, leaf 5592), (1, leaf 5603)],
  branch [(0, leaf 5586), (1, leaf 5602)],
  branch [(0, leaf 5619), (1, leaf 5611)],
  branch [(0, leaf 5610), (1, leaf 5611)],
  branch [(0, leaf 5624), (1, leaf 5611)],
  branch [(0, leaf 5578), (1, leaf 5611)],
  branch [(0, leaf 5625), (1, leaf 5626)],
  branch [(0, leaf 5627), (1, leaf 5628)],
  branch [(0, leaf 5629), (1, leaf 5628)],
  branch [(0, leaf 5630), (1, leaf 5631)],
  branch [(0, leaf 5632), (1, leaf 5633)],
  branch [(0, leaf 5634), (1, leaf 5635)],
  branch [(0, leaf 5636), (1, leaf 5635)],
  branch [(0, leaf 5637), (1, leaf 5638)],
  branch [(0, leaf 5639), (1, leaf 5640)],
  branch [(0, leaf 5641), (1, leaf 5638)],
  branch [(0, leaf 5642), (1, leaf 5638)],
  branch [(0, leaf 5643), (1, leaf 5644)],
  branch [(0, leaf 5645), (1, leaf 5646)],
  branch [(0, leaf 5647), (1, leaf 5648)],
  branch [(0, leaf 5649), (1, leaf 5650)],
  branch [(0, leaf 5651), (1, leaf 5652)],
  branch [(0, leaf 5651), (1, leaf 5652)],
  branch [(0, leaf 5653), (1, leaf 5654)],
  branch [(0, leaf 5655), (1, leaf 5656)],
  branch [(0, leaf 5649), (1, leaf 5650)],
  branch [(0, leaf 5651), (1, leaf 5652)],
  branch [(0, leaf 5651), (1, leaf 5652)],
  branch [(0, leaf 5657), (1, leaf 5658)],
  branch [(0, leaf 5655), (1, leaf 5656)],
  branch [(0, leaf 5649), (1, leaf 5650)],
  branch [(0, leaf 5659), (1, leaf 5660)],
  branch [(0, leaf 5661), (128, leaf 5662), (129, leaf 5660)],
  branch [(0, leaf 5663), (1, leaf 5664)],
  branch [(0, leaf 5663), (1, leaf 5664)],
  branch [(0, leaf 5665), (1, leaf 5666)],
  branch [(0, leaf 5663), (1, leaf 5664)],
  branch [(0, leaf 5667), (1, leaf 5668)],
  branch [(0, leaf 5669), (1, leaf 5670)],
  branch [(0, leaf 5671), (1, leaf 5672)],
  branch [(0, leaf 5673), (1, leaf 5674)],
  branch [(0, leaf 5663), (1, leaf 5664)],
  branch [(0, leaf 5669), (1, leaf 5670)]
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

theorem covered (i : Nat) (hl : 5632 ≤ i)
    (hh : i < 5760) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns_checked (YoshidaTen.catalog_bound i) (checked5632_5760 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots5632
