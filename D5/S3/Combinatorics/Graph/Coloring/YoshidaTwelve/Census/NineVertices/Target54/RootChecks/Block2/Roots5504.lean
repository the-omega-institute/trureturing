/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block2/Roots5504
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block2/Roots5504.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Data

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots5504

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 6522), (1, leaf 6523)],
  branch [(0, leaf 6524), (1, leaf 6523)],
  branch [(0, leaf 6525), (1, leaf 6526)],
  branch [(0, leaf 6527), (1, leaf 6528)],
  branch [(0, leaf 6529), (1, leaf 6530)],
  branch [(0, leaf 6519), (1, leaf 6442)],
  branch [(0, leaf 6525), (1, leaf 6526)],
  branch [(0, leaf 6519), (1, leaf 6442)],
  branch [(0, leaf 6525), (1, leaf 6526)],
  branch [(0, leaf 6527), (1, leaf 6528)],
  branch [(0, leaf 6531), (1, leaf 6523)],
  branch [(0, leaf 6522), (1, leaf 6523)],
  branch [(0, leaf 6525), (1, leaf 6526)],
  branch [(0, leaf 6519), (1, leaf 6442)],
  branch [(0, leaf 6532), (128, leaf 6533)],
  branch [(0, leaf 6534), (1, leaf 6535)],
  branch [(0, leaf 6536), (1, leaf 6537)],
  branch [(0, leaf 6538), (1, leaf 6539)],
  branch [(0, leaf 6540), (1, leaf 6541)],
  branch [(0, leaf 6542), (1, leaf 6433)],
  branch [(0, leaf 6543), (1, leaf 6544)],
  branch [(0, leaf 6545), (1, leaf 6546)],
  branch [(0, leaf 6547), (1, leaf 6442)],
  branch [(0, leaf 6543), (1, leaf 6544)],
  branch [(0, leaf 6547), (1, leaf 6442)],
  branch [(0, leaf 6432), (1, leaf 6433)],
  branch [(0, leaf 6548), (1, leaf 6549)],
  branch [(0, leaf 6421), (1, leaf 6422)],
  branch [(0, leaf 6423), (1, leaf 6424)],
  branch [(0, leaf 6425), (1, leaf 6426)],
  branch [(0, leaf 6438), (1, leaf 6433)],
  branch [(0, leaf 6550), (1, leaf 6465)],
  branch [(0, leaf 6551), (1, leaf 6444)],
  branch [(0, leaf 6552), (1, leaf 6442)],
  branch [(0, leaf 6552), (1, leaf 6442)],
  branch [(0, leaf 6553), (1, leaf 6465)],
  branch [(0, leaf 6552), (1, leaf 6442)],
  branch [(0, leaf 6554), (1, leaf 6465)],
  branch [(0, leaf 6548), (1, leaf 6465)],
  branch [(0, leaf 6555), (1, leaf 6556)],
  branch [(0, leaf 6557), (1, leaf 6558)],
  branch [(0, leaf 6555), (1, leaf 6556)],
  branch [(0, leaf 6559), (1, leaf 6465)],
  branch [(0, leaf 6555), (1, leaf 6556)],
  branch [(0, leaf 6560), (128, leaf 6561)],
  branch [(0, leaf 6562), (1, leaf 6523)],
  branch [(0, leaf 6507), (1, leaf 6523)],
  branch [(0, leaf 6500), (1, leaf 6433)],
  branch [(0, leaf 6515), (1, leaf 6465)],
  branch [(0, leaf 6522), (1, leaf 6523)],
  branch [(0, leaf 6531), (1, leaf 6523)],
  branch [(0, leaf 6522), (1, leaf 6523)],
  branch [(0, leaf 6519), (1, leaf 6442)],
  branch [(0, leaf 6563), (1, leaf 6564)],
  branch [(0, leaf 6565), (1, leaf 6566)],
  branch [(0, leaf 6567), (1, leaf 6568)],
  branch [(0, leaf 6565), (1, leaf 6566)],
  branch [(0, leaf 6569), (1, leaf 6570)],
  branch [(0, leaf 6567), (1, leaf 6568)],
  branch [(0, leaf 6571), (1, leaf 6572)],
  branch [(0, leaf 6565), (1, leaf 6566)],
  branch [(0, leaf 6567), (1, leaf 6568)],
  branch [(0, leaf 6567), (1, leaf 6568)],
  branch [(0, leaf 6573), (1, leaf 6574)],
  branch [(0, leaf 6565), (1, leaf 6566)],
  branch [(0, leaf 6569), (1, leaf 6570)],
  branch [(0, leaf 6563), (1, leaf 6564)],
  branch [(0, leaf 6565), (1, leaf 6566)],
  branch [(0, leaf 6567), (1, leaf 6568)],
  branch [(0, leaf 6569), (1, leaf 6570)],
  branch [(0, leaf 6573), (1, leaf 6574)],
  branch [(0, leaf 6575), (1, leaf 6576)],
  branch [(0, leaf 6577), (1, leaf 6578), (3, leaf 6579), (7, leaf 6580)],
  branch [(0, leaf 6581), (1, leaf 6582)],
  branch [(0, leaf 6583), (1, leaf 6584), (3, leaf 6585), (7, leaf 6580)],
  branch [(0, leaf 6586), (1, leaf 6587)],
  branch [(0, leaf 6588), (1, leaf 6589), (3, leaf 6590), (7, leaf 6591)],
  branch [(0, leaf 6592), (1, leaf 6593)],
  branch [(0, leaf 6594), (1, leaf 6595)],
  branch [(0, leaf 6596), (1, leaf 6597)],
  branch [(0, leaf 6598), (1, leaf 6599)],
  branch [(0, leaf 6600), (1, leaf 6601)],
  branch [(0, leaf 6602), (1, leaf 6603), (3, leaf 6604), (7, leaf 6605)],
  branch [(0, leaf 6606), (1, leaf 6607)],
  branch [(0, leaf 6608), (1, leaf 6609)],
  branch [(0, leaf 6610), (1, leaf 6611)],
  branch [(0, leaf 6612), (1, leaf 6613)],
  branch [(0, leaf 6614), (1, leaf 6615)],
  branch [(0, leaf 6616), (1, leaf 6617)],
  branch [(0, leaf 6618), (1, leaf 6619)],
  branch [(0, leaf 6620), (1, leaf 6621)],
  branch [(0, leaf 6616), (1, leaf 6617)],
  branch [(0, leaf 6622), (1, leaf 6570)],
  branch [(0, leaf 6623), (1, leaf 6621)],
  branch [(0, leaf 6624), (1, leaf 6625)],
  branch [(0, leaf 6622), (1, leaf 6570)],
  branch [(0, leaf 6624), (1, leaf 6625)],
  branch [(0, leaf 6626), (1, leaf 6627)],
  branch [(0, leaf 6628), (1, leaf 6629), (3, leaf 6630), (7, leaf 6631)],
  branch [(0, leaf 6632), (1, leaf 6633)],
  branch [(0, leaf 6634), (1, leaf 6635)],
  branch [(0, leaf 6636), (1, leaf 6637)],
  branch [(0, leaf 6638), (1, leaf 6639)],
  branch [(0, leaf 6640), (1, leaf 6639)],
  branch [(0, leaf 6641), (1, leaf 6642)],
  branch [(0, leaf 6643), (1, leaf 6639)],
  branch [(0, leaf 6620), (1, leaf 6621)],
  branch [(0, leaf 6644), (1, leaf 6645)],
  branch [(0, leaf 6646), (1, leaf 6647)],
  branch [(0, leaf 6644), (1, leaf 6645)],
  branch [(0, leaf 6648), (1, leaf 6649)],
  branch [(0, leaf 6650), (1, leaf 6651)],
  branch [(0, leaf 6646), (1, leaf 6647)],
  branch [(0, leaf 6646), (1, leaf 6647)],
  branch [(0, leaf 6644), (1, leaf 6645)],
  branch [(0, leaf 6648), (1, leaf 6649)],
  branch [(0, leaf 6646), (1, leaf 6647)],
  branch [(0, leaf 6648), (1, leaf 6649)],
  branch [(0, leaf 6650), (1, leaf 6651)],
  branch [(0, leaf 6650), (1, leaf 6652)],
  branch [(0, leaf 6646), (1, leaf 6647)],
  branch [(0, leaf 6653), (1, leaf 6654)],
  branch [(0, leaf 6648), (1, leaf 6649)],
  branch [(0, leaf 6646), (1, leaf 6647)],
  branch [(0, leaf 6646), (1, leaf 6647)],
  branch [(0, leaf 6653), (1, leaf 6654)],
  branch [(0, leaf 6650), (1, leaf 6652)],
  branch [(0, leaf 6646), (1, leaf 6647)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 4 8 (catalog8 i) (roots.getD (i - 5504) (leaf 0))

private theorem checked5504_5508 (i : Nat) (hl : 5504 ≤ i) (hh : i < 5508) :
    checkRoot i = true :=
  checkBlock_sound (start := 5504) (count := 4) rfl i hl hh
private theorem checked5508_5512 (i : Nat) (hl : 5508 ≤ i) (hh : i < 5512) :
    checkRoot i = true :=
  checkBlock_sound (start := 5508) (count := 4) rfl i hl hh
private theorem checked5504_5512 (i : Nat) (hl : 5504 ≤ i) (hh : i < 5512) :
    checkRoot i = true :=
  replay_split checked5504_5508 checked5508_5512 i hl hh
private theorem checked5512_5516 (i : Nat) (hl : 5512 ≤ i) (hh : i < 5516) :
    checkRoot i = true :=
  checkBlock_sound (start := 5512) (count := 4) rfl i hl hh
private theorem checked5516_5520 (i : Nat) (hl : 5516 ≤ i) (hh : i < 5520) :
    checkRoot i = true :=
  checkBlock_sound (start := 5516) (count := 4) rfl i hl hh
private theorem checked5512_5520 (i : Nat) (hl : 5512 ≤ i) (hh : i < 5520) :
    checkRoot i = true :=
  replay_split checked5512_5516 checked5516_5520 i hl hh
private theorem checked5504_5520 (i : Nat) (hl : 5504 ≤ i) (hh : i < 5520) :
    checkRoot i = true :=
  replay_split checked5504_5512 checked5512_5520 i hl hh
private theorem checked5520_5524 (i : Nat) (hl : 5520 ≤ i) (hh : i < 5524) :
    checkRoot i = true :=
  checkBlock_sound (start := 5520) (count := 4) rfl i hl hh
private theorem checked5524_5528 (i : Nat) (hl : 5524 ≤ i) (hh : i < 5528) :
    checkRoot i = true :=
  checkBlock_sound (start := 5524) (count := 4) rfl i hl hh
private theorem checked5520_5528 (i : Nat) (hl : 5520 ≤ i) (hh : i < 5528) :
    checkRoot i = true :=
  replay_split checked5520_5524 checked5524_5528 i hl hh
private theorem checked5528_5532 (i : Nat) (hl : 5528 ≤ i) (hh : i < 5532) :
    checkRoot i = true :=
  checkBlock_sound (start := 5528) (count := 4) rfl i hl hh
private theorem checked5532_5536 (i : Nat) (hl : 5532 ≤ i) (hh : i < 5536) :
    checkRoot i = true :=
  checkBlock_sound (start := 5532) (count := 4) rfl i hl hh
private theorem checked5528_5536 (i : Nat) (hl : 5528 ≤ i) (hh : i < 5536) :
    checkRoot i = true :=
  replay_split checked5528_5532 checked5532_5536 i hl hh
private theorem checked5520_5536 (i : Nat) (hl : 5520 ≤ i) (hh : i < 5536) :
    checkRoot i = true :=
  replay_split checked5520_5528 checked5528_5536 i hl hh
private theorem checked5504_5536 (i : Nat) (hl : 5504 ≤ i) (hh : i < 5536) :
    checkRoot i = true :=
  replay_split checked5504_5520 checked5520_5536 i hl hh
private theorem checked5536_5540 (i : Nat) (hl : 5536 ≤ i) (hh : i < 5540) :
    checkRoot i = true :=
  checkBlock_sound (start := 5536) (count := 4) rfl i hl hh
private theorem checked5540_5544 (i : Nat) (hl : 5540 ≤ i) (hh : i < 5544) :
    checkRoot i = true :=
  checkBlock_sound (start := 5540) (count := 4) rfl i hl hh
private theorem checked5536_5544 (i : Nat) (hl : 5536 ≤ i) (hh : i < 5544) :
    checkRoot i = true :=
  replay_split checked5536_5540 checked5540_5544 i hl hh
private theorem checked5544_5548 (i : Nat) (hl : 5544 ≤ i) (hh : i < 5548) :
    checkRoot i = true :=
  checkBlock_sound (start := 5544) (count := 4) rfl i hl hh
private theorem checked5548_5552 (i : Nat) (hl : 5548 ≤ i) (hh : i < 5552) :
    checkRoot i = true :=
  checkBlock_sound (start := 5548) (count := 4) rfl i hl hh
private theorem checked5544_5552 (i : Nat) (hl : 5544 ≤ i) (hh : i < 5552) :
    checkRoot i = true :=
  replay_split checked5544_5548 checked5548_5552 i hl hh
private theorem checked5536_5552 (i : Nat) (hl : 5536 ≤ i) (hh : i < 5552) :
    checkRoot i = true :=
  replay_split checked5536_5544 checked5544_5552 i hl hh
private theorem checked5552_5556 (i : Nat) (hl : 5552 ≤ i) (hh : i < 5556) :
    checkRoot i = true :=
  checkBlock_sound (start := 5552) (count := 4) rfl i hl hh
private theorem checked5556_5560 (i : Nat) (hl : 5556 ≤ i) (hh : i < 5560) :
    checkRoot i = true :=
  checkBlock_sound (start := 5556) (count := 4) rfl i hl hh
private theorem checked5552_5560 (i : Nat) (hl : 5552 ≤ i) (hh : i < 5560) :
    checkRoot i = true :=
  replay_split checked5552_5556 checked5556_5560 i hl hh
private theorem checked5560_5564 (i : Nat) (hl : 5560 ≤ i) (hh : i < 5564) :
    checkRoot i = true :=
  checkBlock_sound (start := 5560) (count := 4) rfl i hl hh
private theorem checked5564_5568 (i : Nat) (hl : 5564 ≤ i) (hh : i < 5568) :
    checkRoot i = true :=
  checkBlock_sound (start := 5564) (count := 4) rfl i hl hh
private theorem checked5560_5568 (i : Nat) (hl : 5560 ≤ i) (hh : i < 5568) :
    checkRoot i = true :=
  replay_split checked5560_5564 checked5564_5568 i hl hh
private theorem checked5552_5568 (i : Nat) (hl : 5552 ≤ i) (hh : i < 5568) :
    checkRoot i = true :=
  replay_split checked5552_5560 checked5560_5568 i hl hh
private theorem checked5536_5568 (i : Nat) (hl : 5536 ≤ i) (hh : i < 5568) :
    checkRoot i = true :=
  replay_split checked5536_5552 checked5552_5568 i hl hh
private theorem checked5504_5568 (i : Nat) (hl : 5504 ≤ i) (hh : i < 5568) :
    checkRoot i = true :=
  replay_split checked5504_5536 checked5536_5568 i hl hh
private theorem checked5568_5572 (i : Nat) (hl : 5568 ≤ i) (hh : i < 5572) :
    checkRoot i = true :=
  checkBlock_sound (start := 5568) (count := 4) rfl i hl hh
private theorem checked5572_5576 (i : Nat) (hl : 5572 ≤ i) (hh : i < 5576) :
    checkRoot i = true :=
  checkBlock_sound (start := 5572) (count := 4) rfl i hl hh
private theorem checked5568_5576 (i : Nat) (hl : 5568 ≤ i) (hh : i < 5576) :
    checkRoot i = true :=
  replay_split checked5568_5572 checked5572_5576 i hl hh
private theorem checked5576_5580 (i : Nat) (hl : 5576 ≤ i) (hh : i < 5580) :
    checkRoot i = true :=
  checkBlock_sound (start := 5576) (count := 4) rfl i hl hh
private theorem checked5580_5584 (i : Nat) (hl : 5580 ≤ i) (hh : i < 5584) :
    checkRoot i = true :=
  checkBlock_sound (start := 5580) (count := 4) rfl i hl hh
private theorem checked5576_5584 (i : Nat) (hl : 5576 ≤ i) (hh : i < 5584) :
    checkRoot i = true :=
  replay_split checked5576_5580 checked5580_5584 i hl hh
private theorem checked5568_5584 (i : Nat) (hl : 5568 ≤ i) (hh : i < 5584) :
    checkRoot i = true :=
  replay_split checked5568_5576 checked5576_5584 i hl hh
private theorem checked5584_5588 (i : Nat) (hl : 5584 ≤ i) (hh : i < 5588) :
    checkRoot i = true :=
  checkBlock_sound (start := 5584) (count := 4) rfl i hl hh
private theorem checked5588_5592 (i : Nat) (hl : 5588 ≤ i) (hh : i < 5592) :
    checkRoot i = true :=
  checkBlock_sound (start := 5588) (count := 4) rfl i hl hh
private theorem checked5584_5592 (i : Nat) (hl : 5584 ≤ i) (hh : i < 5592) :
    checkRoot i = true :=
  replay_split checked5584_5588 checked5588_5592 i hl hh
private theorem checked5592_5596 (i : Nat) (hl : 5592 ≤ i) (hh : i < 5596) :
    checkRoot i = true :=
  checkBlock_sound (start := 5592) (count := 4) rfl i hl hh
private theorem checked5596_5600 (i : Nat) (hl : 5596 ≤ i) (hh : i < 5600) :
    checkRoot i = true :=
  checkBlock_sound (start := 5596) (count := 4) rfl i hl hh
private theorem checked5592_5600 (i : Nat) (hl : 5592 ≤ i) (hh : i < 5600) :
    checkRoot i = true :=
  replay_split checked5592_5596 checked5596_5600 i hl hh
private theorem checked5584_5600 (i : Nat) (hl : 5584 ≤ i) (hh : i < 5600) :
    checkRoot i = true :=
  replay_split checked5584_5592 checked5592_5600 i hl hh
private theorem checked5568_5600 (i : Nat) (hl : 5568 ≤ i) (hh : i < 5600) :
    checkRoot i = true :=
  replay_split checked5568_5584 checked5584_5600 i hl hh
private theorem checked5600_5604 (i : Nat) (hl : 5600 ≤ i) (hh : i < 5604) :
    checkRoot i = true :=
  checkBlock_sound (start := 5600) (count := 4) rfl i hl hh
private theorem checked5604_5608 (i : Nat) (hl : 5604 ≤ i) (hh : i < 5608) :
    checkRoot i = true :=
  checkBlock_sound (start := 5604) (count := 4) rfl i hl hh
private theorem checked5600_5608 (i : Nat) (hl : 5600 ≤ i) (hh : i < 5608) :
    checkRoot i = true :=
  replay_split checked5600_5604 checked5604_5608 i hl hh
private theorem checked5608_5612 (i : Nat) (hl : 5608 ≤ i) (hh : i < 5612) :
    checkRoot i = true :=
  checkBlock_sound (start := 5608) (count := 4) rfl i hl hh
private theorem checked5612_5616 (i : Nat) (hl : 5612 ≤ i) (hh : i < 5616) :
    checkRoot i = true :=
  checkBlock_sound (start := 5612) (count := 4) rfl i hl hh
private theorem checked5608_5616 (i : Nat) (hl : 5608 ≤ i) (hh : i < 5616) :
    checkRoot i = true :=
  replay_split checked5608_5612 checked5612_5616 i hl hh
private theorem checked5600_5616 (i : Nat) (hl : 5600 ≤ i) (hh : i < 5616) :
    checkRoot i = true :=
  replay_split checked5600_5608 checked5608_5616 i hl hh
private theorem checked5616_5620 (i : Nat) (hl : 5616 ≤ i) (hh : i < 5620) :
    checkRoot i = true :=
  checkBlock_sound (start := 5616) (count := 4) rfl i hl hh
private theorem checked5620_5624 (i : Nat) (hl : 5620 ≤ i) (hh : i < 5624) :
    checkRoot i = true :=
  checkBlock_sound (start := 5620) (count := 4) rfl i hl hh
private theorem checked5616_5624 (i : Nat) (hl : 5616 ≤ i) (hh : i < 5624) :
    checkRoot i = true :=
  replay_split checked5616_5620 checked5620_5624 i hl hh
private theorem checked5624_5628 (i : Nat) (hl : 5624 ≤ i) (hh : i < 5628) :
    checkRoot i = true :=
  checkBlock_sound (start := 5624) (count := 4) rfl i hl hh
private theorem checked5628_5632 (i : Nat) (hl : 5628 ≤ i) (hh : i < 5632) :
    checkRoot i = true :=
  checkBlock_sound (start := 5628) (count := 4) rfl i hl hh
private theorem checked5624_5632 (i : Nat) (hl : 5624 ≤ i) (hh : i < 5632) :
    checkRoot i = true :=
  replay_split checked5624_5628 checked5628_5632 i hl hh
private theorem checked5616_5632 (i : Nat) (hl : 5616 ≤ i) (hh : i < 5632) :
    checkRoot i = true :=
  replay_split checked5616_5624 checked5624_5632 i hl hh
private theorem checked5600_5632 (i : Nat) (hl : 5600 ≤ i) (hh : i < 5632) :
    checkRoot i = true :=
  replay_split checked5600_5616 checked5616_5632 i hl hh
private theorem checked5568_5632 (i : Nat) (hl : 5568 ≤ i) (hh : i < 5632) :
    checkRoot i = true :=
  replay_split checked5568_5600 checked5600_5632 i hl hh
private theorem checked5504_5632 (i : Nat) (hl : 5504 ≤ i) (hh : i < 5632) :
    checkRoot i = true :=
  replay_split checked5504_5568 checked5568_5632 i hl hh

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 5504 ≤ i)
    (hh : i < 5632) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked5504_5632 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots5504
