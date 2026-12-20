/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block2/Roots5632
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block2/Roots5632.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots5632

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 9486), (1, leaf 9476)],
  branch [(0, leaf 9486), (1, leaf 9483)],
  branch [(0, leaf 9489), (1, leaf 9490)],
  branch [(0, leaf 9473), (1, leaf 9474)],
  branch [(0, leaf 9491), (1, leaf 9476)],
  branch [(0, leaf 9492), (1, leaf 9493)],
  branch [(0, leaf 9473), (1, leaf 9474)],
  branch [(0, leaf 9477), (1, leaf 9478)],
  branch [(0, leaf 9479), (1, leaf 9480)],
  branch [(0, leaf 9475), (1, leaf 9476)],
  branch [(0, leaf 9484), (1, leaf 9476)],
  branch [(0, leaf 9477), (1, leaf 9478)],
  branch [(0, leaf 9479), (1, leaf 9480)],
  branch [(0, leaf 9481), (1, leaf 9476)],
  branch [(0, leaf 9482), (1, leaf 9483)],
  branch [(0, leaf 9486), (1, leaf 9476)],
  branch [(0, leaf 9489), (1, leaf 9490)],
  branch [(0, leaf 9494), (2, leaf 9495)],
  branch [(0, leaf 9496), (1, leaf 9497)],
  branch [(0, leaf 9498), (1, leaf 9499)],
  branch [(0, leaf 9500), (1, leaf 9501)],
  branch [(0, leaf 9496), (1, leaf 9502)],
  branch [(0, leaf 9503), (1, leaf 9504)],
  branch [(0, leaf 9505), (1, leaf 9501)],
  branch [(0, leaf 9506), (1, leaf 9507)],
  branch [(0, leaf 9508), (1, leaf 9509)],
  branch [(0, leaf 9508), (1, leaf 9509)],
  branch [(0, leaf 9496), (1, leaf 9497)],
  branch [(0, leaf 9500), (1, leaf 9501)],
  branch [(0, leaf 9510), (1, leaf 9199)],
  branch [(0, leaf 9511), (1, leaf 9512)],
  branch [(0, leaf 9510), (1, leaf 9199)],
  branch [(0, leaf 9510), (1, leaf 9199)],
  branch [(0, leaf 9513), (1, leaf 9514)],
  branch [(0, leaf 9515), (1, leaf 9516)],
  branch [(0, leaf 9517), (1, leaf 9518)],
  branch [(0, leaf 9511), (1, leaf 9512)],
  branch [(0, leaf 9510), (1, leaf 9199)],
  branch [(0, leaf 9513), (1, leaf 9514)],
  branch [(0, leaf 9519), (1, leaf 9520)],
  branch [(0, leaf 9521), (1, leaf 9522)],
  branch [(0, leaf 9523), (1, leaf 9524)],
  branch [(0, leaf 9525), (1, leaf 9520)],
  branch [(0, leaf 9521), (1, leaf 9522)],
  branch [(0, leaf 9526), (1, leaf 9520)],
  branch [(0, leaf 9523), (1, leaf 9524)],
  branch [(0, leaf 9527), (1, leaf 9520)],
  branch [(0, leaf 9519), (1, leaf 9520)],
  branch [(0, leaf 9523), (1, leaf 9524)],
  branch [(0, leaf 9528), (1, leaf 9529)],
  branch [(0, leaf 9527), (1, leaf 9520)],
  branch [(0, leaf 9519), (1, leaf 9520)],
  branch [(0, leaf 9530), (1, leaf 9531)],
  branch [(0, leaf 9532), (1, leaf 9533)],
  branch [(0, leaf 9521), (1, leaf 9522)],
  branch [(0, leaf 9491), (1, leaf 9520)],
  branch [(0, leaf 9534), (1, leaf 9535)],
  branch [(0, leaf 9521), (1, leaf 9522)],
  branch [(0, leaf 9526), (1, leaf 9520)],
  branch [(0, leaf 9536), (1, leaf 9537)],
  branch [(0, leaf 9538), (1, leaf 9539)],
  branch [(0, leaf 9540), (1, leaf 9541)],
  branch [(0, leaf 9538), (1, leaf 9539)],
  branch [(0, leaf 9536), (1, leaf 9537)],
  branch [(0, leaf 9538), (1, leaf 9539)],
  branch [(0, leaf 9542), (1, leaf 9543)],
  branch [(0, leaf 9538), (1, leaf 9539)],
  branch [(0, leaf 9544), (1, leaf 9545)],
  branch [(0, leaf 9546), (1, leaf 9541)],
  branch [(0, leaf 9536), (1, leaf 9537)],
  branch [(0, leaf 9536), (1, leaf 9537)],
  branch [(0, leaf 9547), (1, leaf 9548)],
  branch [(0, leaf 9549), (1, leaf 9550)],
  branch [(0, leaf 9551), (1, leaf 9552)],
  branch [(0, leaf 9484), (1, leaf 9552)],
  branch [(0, leaf 9553), (1, leaf 9552)],
  branch [(0, leaf 9482), (1, leaf 9552)],
  branch [(0, leaf 9554), (1, leaf 9555)],
  branch [(0, leaf 9556), (1, leaf 9557)],
  branch [(0, leaf 9491), (1, leaf 9552)],
  branch [(0, leaf 9558), (1, leaf 9555)],
  branch [(0, leaf 9500), (1, leaf 9559)],
  branch [(0, leaf 9560), (1, leaf 9561)],
  branch [(0, leaf 9562), (1, leaf 9561)],
  branch [(0, leaf 9532), (1, leaf 9533)],
  branch [(0, leaf 9521), (1, leaf 9522)],
  branch [(0, leaf 9491), (1, leaf 9520)],
  branch [(0, leaf 9546), (1, leaf 9541)],
  branch [(0, leaf 9563), (1, leaf 9537)],
  branch [(0, leaf 9564), (1, leaf 9565)],
  branch [(0, leaf 9566), (1, leaf 9555)],
  branch [(0, leaf 9567), (1, leaf 9568)],
  branch [(0, leaf 9569), (1, leaf 9570)],
  branch [(0, leaf 9571), (1, leaf 9572)],
  branch [(0, leaf 9573), (1, leaf 9574)],
  branch [(0, leaf 9575), (1, leaf 9576)],
  branch [(0, leaf 9577), (1, leaf 9578)],
  branch [(0, leaf 9579), (1, leaf 9578)],
  branch [(0, leaf 9580), (1, leaf 9581)],
  branch [(0, leaf 9582), (1, leaf 9583)],
  branch [(0, leaf 9584), (1, leaf 9585)],
  branch [(0, leaf 9586), (1, leaf 9585)],
  branch [(0, leaf 9587), (1, leaf 9588)],
  branch [(0, leaf 9589), (1, leaf 9590)],
  branch [(0, leaf 9591), (32, leaf 9592), (33, leaf 9593)],
  branch [(0, leaf 9594), (1, leaf 9595)],
  branch [(0, leaf 9596), (1, leaf 9597)],
  branch [(0, leaf 9596), (1, leaf 9597)],
  branch [(0, leaf 9598), (1, leaf 9599)],
  branch [(0, leaf 9600), (1, leaf 9601)],
  branch [(0, leaf 9594), (1, leaf 9595)],
  branch [(0, leaf 9596), (1, leaf 9597)],
  branch [(0, leaf 9596), (1, leaf 9597)],
  branch [(0, leaf 9602), (1, leaf 9603)],
  branch [(0, leaf 9600), (1, leaf 9601)],
  branch [(0, leaf 9594), (1, leaf 9595)],
  branch [(0, leaf 9604), (1, leaf 9603)],
  branch [(0, leaf 9605), (128, leaf 9606), (129, leaf 9603)],
  branch [(0, leaf 9607), (1, leaf 9608)],
  branch [(0, leaf 9609), (1, leaf 9608)],
  branch [(0, leaf 9610), (1, leaf 9611)],
  branch [(0, leaf 9609), (1, leaf 9608)],
  branch [(0, leaf 9612), (1, leaf 9613)],
  branch [(0, leaf 9614), (1, leaf 9615)],
  branch [(0, leaf 9616), (1, leaf 9617)],
  branch [(0, leaf 9618), (1, leaf 9619)],
  branch [(0, leaf 9620), (1, leaf 9608)],
  branch [(0, leaf 9614), (1, leaf 9615)]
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

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots5632
