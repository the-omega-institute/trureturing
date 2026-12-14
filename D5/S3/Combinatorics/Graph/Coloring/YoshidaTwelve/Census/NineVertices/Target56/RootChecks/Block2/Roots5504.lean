/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block2/Roots5504
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block2/Roots5504.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots5504

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 9348), (1, leaf 9349)],
  branch [(0, leaf 9350), (1, leaf 9349)],
  branch [(0, leaf 9351), (1, leaf 9352)],
  branch [(0, leaf 9353), (1, leaf 9354)],
  branch [(0, leaf 9355), (1, leaf 9356)],
  branch [(0, leaf 9357), (1, leaf 9343)],
  branch [(0, leaf 9351), (1, leaf 9352)],
  branch [(0, leaf 9279), (1, leaf 9343)],
  branch [(0, leaf 9351), (1, leaf 9352)],
  branch [(0, leaf 9353), (1, leaf 9354)],
  branch [(0, leaf 9358), (1, leaf 9349)],
  branch [(0, leaf 9348), (1, leaf 9349)],
  branch [(0, leaf 9351), (1, leaf 9352)],
  branch [(0, leaf 9359), (2, leaf 9360)],
  branch [(0, leaf 9361), (128, leaf 9362), (129, leaf 9349)],
  branch [(0, leaf 9363), (1, leaf 9364)],
  branch [(0, leaf 9365), (1, leaf 9366)],
  branch [(0, leaf 9367), (1, leaf 9368)],
  branch [(0, leaf 9369), (1, leaf 9370)],
  branch [(0, leaf 9371), (1, leaf 9372)],
  branch [(0, leaf 9373), (1, leaf 9374)],
  branch [(0, leaf 9375), (1, leaf 9376)],
  branch [(0, leaf 9357), (1, leaf 9377)],
  branch [(0, leaf 9373), (1, leaf 9374)],
  branch [(0, leaf 9378), (1, leaf 9377)],
  branch [(0, leaf 9266), (1, leaf 9267)],
  branch [(0, leaf 9379), (1, leaf 9253)],
  branch [(0, leaf 9380), (1, leaf 9255)],
  branch [(0, leaf 9256), (1, leaf 9257)],
  branch [(0, leaf 9258), (1, leaf 9259)],
  branch [(0, leaf 9270), (1, leaf 9267)],
  branch [(0, leaf 9288), (1, leaf 9289)],
  branch [(0, leaf 9275), (1, leaf 9276)],
  branch [(0, leaf 9381), (1, leaf 9274)],
  branch [(0, leaf 9273), (1, leaf 9274)],
  branch [(0, leaf 9293), (1, leaf 9294)],
  branch [(0, leaf 9295), (2, leaf 9296)],
  branch [(0, leaf 9311), (1, leaf 9304)],
  branch [(0, leaf 9303), (1, leaf 9304)],
  branch [(0, leaf 9299), (1, leaf 9300)],
  branch [(0, leaf 9382), (1, leaf 9306)],
  branch [(0, leaf 9299), (1, leaf 9300)],
  branch [(0, leaf 9312), (1, leaf 9304)],
  branch [(0, leaf 9299), (1, leaf 9300)],
  branch [(0, leaf 9313), (128, leaf 9314), (129, leaf 9304)],
  branch [(0, leaf 9383), (1, leaf 9384)],
  branch [(0, leaf 9383), (1, leaf 9384)],
  branch [(0, leaf 9385), (1, leaf 9319)],
  branch [(0, leaf 9386), (1, leaf 9387)],
  branch [(0, leaf 9388), (1, leaf 9349)],
  branch [(0, leaf 9358), (1, leaf 9349)],
  branch [(0, leaf 9388), (1, leaf 9349)],
  branch [(0, leaf 9389), (1, leaf 9390), (2, leaf 9360)],
  branch [(0, leaf 9391), (1, leaf 9392)],
  branch [(0, leaf 9393), (1, leaf 9394)],
  branch [(0, leaf 9395), (1, leaf 9396)],
  branch [(0, leaf 9393), (1, leaf 9394)],
  branch [(0, leaf 9397), (1, leaf 9398)],
  branch [(0, leaf 9395), (1, leaf 9396)],
  branch [(0, leaf 9399), (1, leaf 9400)],
  branch [(0, leaf 9393), (1, leaf 9394)],
  branch [(0, leaf 9395), (1, leaf 9396)],
  branch [(0, leaf 9395), (1, leaf 9396)],
  branch [(0, leaf 9401), (1, leaf 9402)],
  branch [(0, leaf 9393), (1, leaf 9394)],
  branch [(0, leaf 9403), (1, leaf 9398)],
  branch [(0, leaf 9391), (1, leaf 9392)],
  branch [(0, leaf 9393), (1, leaf 9394)],
  branch [(0, leaf 9395), (1, leaf 9396)],
  branch [(0, leaf 9404), (1, leaf 9398)],
  branch [(0, leaf 9401), (1, leaf 9402)],
  branch [(0, leaf 9405), (1, leaf 9406)],
  branch [(0, leaf 9407), (1, leaf 9408), (3, leaf 9409), (7, leaf 9410)],
  branch [(0, leaf 9411), (1, leaf 9412)],
  branch [(0, leaf 9413), (1, leaf 9414), (3, leaf 9415), (7, leaf 9410)],
  branch [(0, leaf 9411), (1, leaf 9412)],
  branch [(0, leaf 9416), (1, leaf 9417), (3, leaf 9418), (7, leaf 9419)],
  branch [(0, leaf 9420), (1, leaf 9421)],
  branch [(0, leaf 9422), (1, leaf 9423)],
  branch [(0, leaf 9424), (1, leaf 9425)],
  branch [(0, leaf 9426), (1, leaf 9427)],
  branch [(0, leaf 9428), (1, leaf 9429)],
  branch [(0, leaf 9430), (1, leaf 9431), (3, leaf 9432), (7, leaf 9433)],
  branch [(0, leaf 9434), (1, leaf 9435)],
  branch [(0, leaf 9436), (1, leaf 9437)],
  branch [(0, leaf 9428), (1, leaf 9429)],
  branch [(0, leaf 9438), (1, leaf 9439)],
  branch [(0, leaf 9440), (1, leaf 9441)],
  branch [(0, leaf 9442), (1, leaf 9443)],
  branch [(0, leaf 9444), (1, leaf 9445)],
  branch [(0, leaf 9446), (1, leaf 9447)],
  branch [(0, leaf 9442), (1, leaf 9443)],
  branch [(0, leaf 9403), (1, leaf 9448)],
  branch [(0, leaf 9449), (1, leaf 9450)],
  branch [(0, leaf 9451), (1, leaf 9452)],
  branch [(0, leaf 9397), (1, leaf 9448)],
  branch [(0, leaf 9451), (1, leaf 9452)],
  branch [(0, leaf 9453), (1, leaf 9454)],
  branch [(0, leaf 9455), (1, leaf 9456), (3, leaf 9457), (7, leaf 9458)],
  branch [(0, leaf 9459), (1, leaf 9460)],
  branch [(0, leaf 9461), (1, leaf 9462)],
  branch [(0, leaf 9463), (1, leaf 9464)],
  branch [(0, leaf 9465), (1, leaf 9466)],
  branch [(0, leaf 9467), (1, leaf 9468)],
  branch [(0, leaf 9420), (1, leaf 9421)],
  branch [(0, leaf 9469), (1, leaf 9470)],
  branch [(0, leaf 9471), (1, leaf 9472)],
  branch [(0, leaf 9473), (1, leaf 9474)],
  branch [(0, leaf 9475), (1, leaf 9476)],
  branch [(0, leaf 9473), (1, leaf 9474)],
  branch [(0, leaf 9477), (1, leaf 9478)],
  branch [(0, leaf 9479), (1, leaf 9480)],
  branch [(0, leaf 9481), (1, leaf 9476)],
  branch [(0, leaf 9482), (1, leaf 9483)],
  branch [(0, leaf 9473), (1, leaf 9474)],
  branch [(0, leaf 9477), (1, leaf 9478)],
  branch [(0, leaf 9484), (1, leaf 9476)],
  branch [(0, leaf 9477), (1, leaf 9478)],
  branch [(0, leaf 9479), (1, leaf 9480)],
  branch [(0, leaf 9479), (1, leaf 9485)],
  branch [(0, leaf 9482), (1, leaf 9483)],
  branch [(0, leaf 9486), (1, leaf 9476)],
  branch [(0, leaf 9477), (1, leaf 9478)],
  branch [(0, leaf 9481), (1, leaf 9476)],
  branch [(0, leaf 9482), (1, leaf 9483)],
  branch [(0, leaf 9486), (1, leaf 9476)],
  branch [(0, leaf 9479), (1, leaf 9487)],
  branch [(0, leaf 9482), (1, leaf 9488)]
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

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots5504
