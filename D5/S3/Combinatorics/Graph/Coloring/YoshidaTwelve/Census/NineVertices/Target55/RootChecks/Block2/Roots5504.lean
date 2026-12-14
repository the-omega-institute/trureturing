/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block2/Roots5504
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block2/Roots5504.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots5504

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 5489), (1, leaf 5449)],
  branch [(0, leaf 5490), (1, leaf 5449)],
  branch [(0, leaf 5491), (1, leaf 5449)],
  branch [(0, leaf 5492), (1, leaf 5449)],
  branch [(0, leaf 5493), (1, leaf 5494)],
  branch [(0, leaf 5485), (1, leaf 5486)],
  branch [(0, leaf 5491), (1, leaf 5449)],
  branch [(0, leaf 5485), (1, leaf 5486)],
  branch [(0, leaf 5491), (1, leaf 5449)],
  branch [(0, leaf 5492), (1, leaf 5449)],
  branch [(0, leaf 5495), (1, leaf 5449)],
  branch [(0, leaf 5489), (1, leaf 5449)],
  branch [(0, leaf 5491), (1, leaf 5449)],
  branch [(0, leaf 5485), (1, leaf 5486)],
  branch [(0, leaf 5496), (128, leaf 5497)],
  branch [(0, leaf 5498), (1, leaf 5499)],
  branch [(0, leaf 5500), (1, leaf 5501)],
  branch [(0, leaf 5481), (1, leaf 5502)],
  branch [(0, leaf 5476), (1, leaf 5503)],
  branch [(0, leaf 5489), (1, leaf 5504)],
  branch [(0, leaf 5491), (1, leaf 5505)],
  branch [(0, leaf 5492), (1, leaf 5506)],
  branch [(0, leaf 5485), (1, leaf 5486)],
  branch [(0, leaf 5491), (1, leaf 5505)],
  branch [(0, leaf 5485), (1, leaf 5486)],
  branch [(0, leaf 5429), (1, leaf 5430)],
  branch [(0, leaf 5417), (1, leaf 5418)],
  branch [(0, leaf 5419), (1, leaf 5420)],
  branch [(0, leaf 5421), (1, leaf 5422)],
  branch [(0, leaf 5423), (1, leaf 5424)],
  branch [(0, leaf 5431), (1, leaf 5430)],
  branch [(0, leaf 5445), (1, leaf 5437)],
  branch [(0, leaf 5436), (1, leaf 5437)],
  branch [(0, leaf 5434), (1, leaf 5435)],
  branch [(0, leaf 5434), (1, leaf 5435)],
  branch [(0, leaf 5447), (1, leaf 5437)],
  branch [(0, leaf 5434), (1, leaf 5435)],
  branch [(0, leaf 5458), (1, leaf 5449)],
  branch [(0, leaf 5453), (1, leaf 5449)],
  branch [(0, leaf 5450), (1, leaf 5449)],
  branch [(0, leaf 5454), (1, leaf 5455)],
  branch [(0, leaf 5450), (1, leaf 5449)],
  branch [(0, leaf 5459), (1, leaf 5449)],
  branch [(0, leaf 5450), (1, leaf 5449)],
  branch [(0, leaf 5460), (128, leaf 5461)],
  branch [(0, leaf 5507), (1, leaf 5449)],
  branch [(0, leaf 5473), (1, leaf 5449)],
  branch [(0, leaf 5466), (1, leaf 5430)],
  branch [(0, leaf 5481), (1, leaf 5475)],
  branch [(0, leaf 5489), (1, leaf 5449)],
  branch [(0, leaf 5495), (1, leaf 5449)],
  branch [(0, leaf 5489), (1, leaf 5449)],
  branch [(0, leaf 5485), (1, leaf 5486)],
  branch [(0, leaf 5508), (1, leaf 5509)],
  branch [(0, leaf 5510), (1, leaf 5511)],
  branch [(0, leaf 5512), (1, leaf 5513)],
  branch [(0, leaf 5510), (1, leaf 5511)],
  branch [(0, leaf 5514), (1, leaf 5515)],
  branch [(0, leaf 5512), (1, leaf 5513)],
  branch [(0, leaf 5516), (1, leaf 5517)],
  branch [(0, leaf 5510), (1, leaf 5511)],
  branch [(0, leaf 5512), (1, leaf 5513)],
  branch [(0, leaf 5512), (1, leaf 5513)],
  branch [(0, leaf 5518), (1, leaf 5519)],
  branch [(0, leaf 5510), (1, leaf 5511)],
  branch [(0, leaf 5514), (1, leaf 5515)],
  branch [(0, leaf 5508), (1, leaf 5509)],
  branch [(0, leaf 5510), (1, leaf 5511)],
  branch [(0, leaf 5512), (1, leaf 5513)],
  branch [(0, leaf 5514), (1, leaf 5515)],
  branch [(0, leaf 5518), (1, leaf 5519)],
  branch [(0, leaf 5520), (1, leaf 5521)],
  branch [(0, leaf 5522), (1, leaf 5523), (3, leaf 5524), (7, leaf 5525)],
  branch [(0, leaf 5526), (1, leaf 5527)],
  branch [(0, leaf 5528), (1, leaf 5529), (3, leaf 5530), (7, leaf 5525)],
  branch [(0, leaf 5526), (1, leaf 5527)],
  branch [(0, leaf 5531), (1, leaf 5532), (3, leaf 5533), (7, leaf 5534)],
  branch [(0, leaf 5535), (1, leaf 5536)],
  branch [(0, leaf 5537), (1, leaf 5538)],
  branch [(0, leaf 5539), (1, leaf 5540)],
  branch [(0, leaf 5541), (1, leaf 5542)],
  branch [(0, leaf 5543), (1, leaf 5544)],
  branch [(0, leaf 5545), (1, leaf 5546), (3, leaf 5547), (7, leaf 5548)],
  branch [(0, leaf 5549), (1, leaf 5550)],
  branch [(0, leaf 5551), (1, leaf 5552)],
  branch [(0, leaf 5543), (1, leaf 5544)],
  branch [(0, leaf 5553), (1, leaf 5519)],
  branch [(0, leaf 5554), (1, leaf 5555)],
  branch [(0, leaf 5510), (1, leaf 5556)],
  branch [(0, leaf 5512), (1, leaf 5513)],
  branch [(0, leaf 5518), (1, leaf 5556)],
  branch [(0, leaf 5510), (1, leaf 5556)],
  branch [(0, leaf 5514), (1, leaf 5557)],
  branch [(0, leaf 5508), (1, leaf 5556)],
  branch [(0, leaf 5516), (1, leaf 5517)],
  branch [(0, leaf 5514), (1, leaf 5557)],
  branch [(0, leaf 5516), (1, leaf 5517)],
  branch [(0, leaf 5558), (1, leaf 5559)],
  branch [(0, leaf 5560), (1, leaf 5561), (3, leaf 5562), (7, leaf 5525)],
  branch [(0, leaf 5535), (1, leaf 5536)],
  branch [(0, leaf 5537), (1, leaf 5538)],
  branch [(0, leaf 5526), (1, leaf 5527)],
  branch [(0, leaf 5563), (1, leaf 5564)],
  branch [(0, leaf 5565), (1, leaf 5564)],
  branch [(0, leaf 5535), (1, leaf 5536)],
  branch [(0, leaf 5566), (1, leaf 5556)],
  branch [(0, leaf 5518), (1, leaf 5556)],
  branch [(0, leaf 5567), (1, leaf 5568)],
  branch [(0, leaf 5569), (1, leaf 5570)],
  branch [(0, leaf 5567), (1, leaf 5568)],
  branch [(0, leaf 5571), (1, leaf 5572)],
  branch [(0, leaf 5573), (1, leaf 5574)],
  branch [(0, leaf 5569), (1, leaf 5570)],
  branch [(0, leaf 5569), (1, leaf 5570)],
  branch [(0, leaf 5567), (1, leaf 5568)],
  branch [(0, leaf 5571), (1, leaf 5572)],
  branch [(0, leaf 5569), (1, leaf 5570)],
  branch [(0, leaf 5571), (1, leaf 5572)],
  branch [(0, leaf 5573), (1, leaf 5574)],
  branch [(0, leaf 5573), (1, leaf 5574)],
  branch [(0, leaf 5569), (1, leaf 5570)],
  branch [(0, leaf 5575), (1, leaf 5576)],
  branch [(0, leaf 5571), (1, leaf 5572)],
  branch [(0, leaf 5569), (1, leaf 5570)],
  branch [(0, leaf 5569), (1, leaf 5570)],
  branch [(0, leaf 5575), (1, leaf 5576)],
  branch [(0, leaf 5573), (1, leaf 5574)],
  branch [(0, leaf 5569), (1, leaf 5570)]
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

theorem covered (i : Nat) (hl : 5504 ≤ i)
    (hh : i < 5632) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns_checked (YoshidaTen.catalog_bound i) (checked5504_5632 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots5504
