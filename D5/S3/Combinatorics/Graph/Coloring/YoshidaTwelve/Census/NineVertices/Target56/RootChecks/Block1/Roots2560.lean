/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block1/Roots2560
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block1/Roots2560.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots2560

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 6118), (1, leaf 6233)],
  branch [(0, leaf 6234), (1, leaf 6235), (3, leaf 6236), (7, leaf 6237), (15, leaf 6232)],
  branch [(0, leaf 6238), (1, leaf 6239)],
  branch [(0, leaf 6228), (1, leaf 6229), (3, leaf 6230), (7, leaf 6231), (15, leaf 6232)],
  branch [(0, leaf 6240), (1, leaf 6241), (3, leaf 6242), (7, leaf 6243), (15, leaf 6244)],
  branch [(0, leaf 6245), (1, leaf 6246), (3, leaf 6247), (7, leaf 6248), (15, leaf 6249)],
  branch [(0, leaf 6250), (1, leaf 6251)],
  branch [(0, leaf 6252), (1, leaf 6253)],
  branch [(0, leaf 6250), (1, leaf 6254), (3, leaf 6255), (7, leaf 6256), (15, leaf 6257)],
  branch [(0, leaf 6258), (1, leaf 6259)],
  branch [(0, leaf 6118), (1, leaf 6233)],
  branch [(0, leaf 6234), (1, leaf 6260), (3, leaf 6261), (7, leaf 6262), (15, leaf 6232)],
  branch [(0, leaf 6238), (1, leaf 6239)],
  branch [(0, leaf 6263), (1, leaf 6253)],
  branch [(0, leaf 6228), (1, leaf 6229), (3, leaf 6230), (7, leaf 6231), (15, leaf 6232)],
  branch [(0, leaf 6238), (1, leaf 6239)],
  branch [(0, leaf 6264), (1, leaf 6253)],
  branch [(0, leaf 6240), (1, leaf 6265), (3, leaf 6242), (7, leaf 6243), (15, leaf 6244)],
  branch [(0, leaf 6250), (1, leaf 6251)],
  branch [(0, leaf 6266), (1, leaf 6267)],
  branch [(0, leaf 6118), (1, leaf 6233)],
  branch [(0, leaf 6268), (1, leaf 6269), (2, leaf 6270), (3, leaf 6271), (7, leaf 6272), (23, leaf 6273),
    (55, leaf 6274), (119, leaf 6275), (247, branch [(0, leaf 2945), (1, leaf 2946)]), (255, leaf 6232)],
  branch [(0, leaf 6238), (1, leaf 6239)],
  branch [(0, leaf 6276), (128, branch [(0, leaf 2947), (1, leaf 2948)]), (129, leaf 6277), (130, leaf
    6278), (131, leaf 6279), (132, leaf 6280), (136, leaf 6281), (144, leaf 6282), (160, leaf 6283), (192,
    leaf 6284)],
  branch [(0, leaf 6285), (1, leaf 6286)],
  branch [(0, leaf 6287), (1, leaf 6288)],
  branch [(0, leaf 6289), (1, leaf 6290)],
  branch [(0, leaf 6287), (1, leaf 6288)],
  branch [(0, leaf 6291), (1, leaf 6292)],
  branch [(0, leaf 6289), (1, leaf 6290)],
  branch [(0, leaf 6293), (1, leaf 6294)],
  branch [(0, leaf 6291), (1, leaf 6292)],
  branch [(0, leaf 6289), (1, leaf 6290)],
  branch [(0, leaf 6295), (1, leaf 6294)],
  branch [(0, leaf 6296), (1, leaf 6297)],
  branch [(0, leaf 6298), (1, leaf 6299)],
  branch [(0, leaf 6296), (1, leaf 6300)],
  branch [(0, leaf 6301), (1, leaf 6302)],
  branch [(0, leaf 6285), (1, leaf 6286)],
  branch [(0, leaf 6287), (1, leaf 6288)],
  branch [(0, leaf 6291), (1, leaf 6292)],
  branch [(0, leaf 6289), (1, leaf 6290)],
  branch [(0, leaf 6303), (1, leaf 6294)],
  branch [(0, leaf 6287), (1, leaf 6288)],
  branch [(0, leaf 6291), (1, leaf 6292)],
  branch [(0, leaf 6289), (1, leaf 6290)],
  branch [(0, leaf 6293), (1, leaf 6294)],
  branch [(0, leaf 6291), (1, leaf 6292)],
  branch [(0, leaf 6289), (1, leaf 6290)],
  branch [(0, leaf 6304), (1, leaf 6305)],
  branch [(0, leaf 6285), (1, leaf 6286)],
  branch [(0, leaf 6287), (1, leaf 6288)],
  branch [(0, leaf 6289), (1, leaf 6290)],
  branch [(0, leaf 6306), (128, leaf 6307), (129, leaf 6308), (131, leaf 6309), (135, leaf 6310)],
  branch [(0, leaf 6311), (1, leaf 6312)],
  branch [(0, leaf 6313), (1, leaf 6314)],
  branch [(0, leaf 6315), (1, leaf 6316), (3, leaf 6317)],
  branch [(0, leaf 6318), (1, leaf 6319)],
  branch [(0, leaf 6320), (1, leaf 6321)],
  branch [(0, leaf 6322), (1, leaf 6312)],
  branch [(0, leaf 6315), (1, leaf 6316), (3, leaf 6317)],
  branch [(0, leaf 6318), (1, leaf 6319)],
  branch [(0, leaf 6311), (1, leaf 6312)],
  branch [(0, leaf 6315), (1, leaf 6323), (3, leaf 6324)],
  branch [(0, leaf 6325), (1, leaf 6312)],
  branch [(0, leaf 6326), (1, leaf 6312)],
  branch [(0, leaf 6327), (1, leaf 6328)],
  branch [(0, leaf 6313), (1, leaf 6314)],
  branch [(0, leaf 6315), (1, leaf 6316), (3, leaf 6317)],
  branch [(0, leaf 6318), (1, leaf 6319)],
  branch [(0, leaf 6320), (1, leaf 6321)],
  branch [(0, leaf 6323), (2, leaf 6324)],
  branch [(0, leaf 6329), (128, leaf 6330), (129, leaf 6331), (131, leaf 6332)],
  branch [(0, leaf 6126), (1, leaf 6333)],
  branch [(0, leaf 6334), (1, leaf 6136), (3, leaf 6137), (7, leaf 6335), (15, leaf 6336)],
  branch [(0, leaf 6337), (1, leaf 6338)],
  branch [(0, leaf 6118), (1, leaf 6339)],
  branch [(0, leaf 6340), (1, leaf 6341), (3, leaf 6342), (7, leaf 6162), (15, leaf 6343)],
  branch [(0, leaf 6344), (1, leaf 6345)],
  branch [(0, leaf 6165), (1, leaf 6333)],
  branch [(0, leaf 6346), (1, leaf 6347), (3, leaf 6348), (7, leaf 6349), (15, leaf 6343)],
  branch [(0, leaf 6126), (1, leaf 6333)],
  branch [(0, leaf 6350), (1, leaf 6136), (2, leaf 6351), (3, leaf 6137), (7, leaf 6352), (15, leaf
    6336)],
  branch [(0, leaf 6171), (1, leaf 6353)],
  branch [(0, leaf 6337), (1, leaf 6338)],
  branch [(0, leaf 6118), (1, leaf 6339)],
  branch [(0, leaf 6354), (1, leaf 6347), (3, leaf 6348), (4, leaf 6355), (7, leaf 6356), (23, leaf 6357),
    (55, leaf 6358), (119, leaf 6176), (247, branch [(0, leaf 2949), (1, leaf 2950)]), (255, leaf 6343)],
  branch [(0, leaf 6344), (1, leaf 6345)],
  branch [(0, leaf 6359), (2, leaf 6360)],
  branch [(0, leaf 6361), (128, branch [(0, leaf 2951), (1, leaf 2952)]), (129, leaf 6362), (130, leaf
    6363), (131, leaf 6364), (132, leaf 6365), (136, leaf 6366), (144, leaf 6367), (160, leaf 6368), (192,
    leaf 6369)],
  branch [(0, leaf 6370), (1, leaf 6371)],
  branch [(0, leaf 6208), (1, leaf 6371)],
  branch [(0, leaf 6372), (1, leaf 6371)],
  branch [(0, leaf 6211), (1, leaf 6373)],
  branch [(0, leaf 6374), (1, leaf 6375)],
  branch [(0, leaf 6376), (1, leaf 6377)],
  branch [(0, leaf 6378), (1, leaf 6379)],
  branch [(0, leaf 6372), (1, leaf 6380)],
  branch [(0, leaf 6381), (1, leaf 6382)],
  branch [(0, leaf 6383), (1, leaf 6371)],
  branch [(0, leaf 6376), (1, leaf 6377)],
  branch [(0, leaf 6378), (1, leaf 6379)],
  branch [(0, leaf 6372), (1, leaf 6380)],
  branch [(0, leaf 6381), (1, leaf 6382)],
  branch [(0, leaf 6370), (1, leaf 6371)],
  branch [(0, leaf 6378), (1, leaf 6379)],
  branch [(0, leaf 6204), (1, leaf 6371)],
  branch [(0, leaf 6208), (1, leaf 6371)],
  branch [(0, leaf 6372), (1, leaf 6371)],
  branch [(0, leaf 6211), (1, leaf 6373)],
  branch [(0, leaf 6384), (1, leaf 6385)],
  branch [(0, leaf 6374), (1, leaf 6375)],
  branch [(0, leaf 6376), (1, leaf 6377)],
  branch [(0, leaf 6378), (1, leaf 6379)],
  branch [(0, leaf 6372), (1, leaf 6380)],
  branch [(0, leaf 6381), (1, leaf 6382)],
  branch [(0, leaf 6386), (2, leaf 6387)],
  branch [(0, leaf 6388), (128, leaf 6389), (129, leaf 6390), (131, leaf 6391), (135, leaf 6392)],
  branch [(0, leaf 6393), (1, leaf 6394)],
  branch [(0, leaf 6395), (1, leaf 6396)],
  branch [(0, leaf 6397), (1, leaf 6398)],
  branch [(0, leaf 6397), (1, leaf 6398)],
  branch [(0, leaf 6395), (1, leaf 6394)],
  branch [(0, leaf 6399), (1, leaf 6400)],
  branch [(0, leaf 6397), (1, leaf 6394)],
  branch [(0, leaf 6401), (1, leaf 6402)],
  branch [(0, leaf 6403), (1, leaf 6404)],
  branch [(0, leaf 6395), (1, leaf 6396)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 4 8 (catalog8 i) (roots.getD (i - 2560) (leaf 0))

private theorem checked2560_2564 (i : Nat) (hl : 2560 ≤ i) (hh : i < 2564) :
    checkRoot i = true :=
  checkBlock_sound (start := 2560) (count := 4) rfl i hl hh
private theorem checked2564_2568 (i : Nat) (hl : 2564 ≤ i) (hh : i < 2568) :
    checkRoot i = true :=
  checkBlock_sound (start := 2564) (count := 4) rfl i hl hh
private theorem checked2560_2568 (i : Nat) (hl : 2560 ≤ i) (hh : i < 2568) :
    checkRoot i = true :=
  replay_split checked2560_2564 checked2564_2568 i hl hh
private theorem checked2568_2572 (i : Nat) (hl : 2568 ≤ i) (hh : i < 2572) :
    checkRoot i = true :=
  checkBlock_sound (start := 2568) (count := 4) rfl i hl hh
private theorem checked2572_2576 (i : Nat) (hl : 2572 ≤ i) (hh : i < 2576) :
    checkRoot i = true :=
  checkBlock_sound (start := 2572) (count := 4) rfl i hl hh
private theorem checked2568_2576 (i : Nat) (hl : 2568 ≤ i) (hh : i < 2576) :
    checkRoot i = true :=
  replay_split checked2568_2572 checked2572_2576 i hl hh
private theorem checked2560_2576 (i : Nat) (hl : 2560 ≤ i) (hh : i < 2576) :
    checkRoot i = true :=
  replay_split checked2560_2568 checked2568_2576 i hl hh
private theorem checked2576_2580 (i : Nat) (hl : 2576 ≤ i) (hh : i < 2580) :
    checkRoot i = true :=
  checkBlock_sound (start := 2576) (count := 4) rfl i hl hh
private theorem checked2580_2584 (i : Nat) (hl : 2580 ≤ i) (hh : i < 2584) :
    checkRoot i = true :=
  checkBlock_sound (start := 2580) (count := 4) rfl i hl hh
private theorem checked2576_2584 (i : Nat) (hl : 2576 ≤ i) (hh : i < 2584) :
    checkRoot i = true :=
  replay_split checked2576_2580 checked2580_2584 i hl hh
private theorem checked2584_2588 (i : Nat) (hl : 2584 ≤ i) (hh : i < 2588) :
    checkRoot i = true :=
  checkBlock_sound (start := 2584) (count := 4) rfl i hl hh
private theorem checked2588_2592 (i : Nat) (hl : 2588 ≤ i) (hh : i < 2592) :
    checkRoot i = true :=
  checkBlock_sound (start := 2588) (count := 4) rfl i hl hh
private theorem checked2584_2592 (i : Nat) (hl : 2584 ≤ i) (hh : i < 2592) :
    checkRoot i = true :=
  replay_split checked2584_2588 checked2588_2592 i hl hh
private theorem checked2576_2592 (i : Nat) (hl : 2576 ≤ i) (hh : i < 2592) :
    checkRoot i = true :=
  replay_split checked2576_2584 checked2584_2592 i hl hh
private theorem checked2560_2592 (i : Nat) (hl : 2560 ≤ i) (hh : i < 2592) :
    checkRoot i = true :=
  replay_split checked2560_2576 checked2576_2592 i hl hh
private theorem checked2592_2596 (i : Nat) (hl : 2592 ≤ i) (hh : i < 2596) :
    checkRoot i = true :=
  checkBlock_sound (start := 2592) (count := 4) rfl i hl hh
private theorem checked2596_2600 (i : Nat) (hl : 2596 ≤ i) (hh : i < 2600) :
    checkRoot i = true :=
  checkBlock_sound (start := 2596) (count := 4) rfl i hl hh
private theorem checked2592_2600 (i : Nat) (hl : 2592 ≤ i) (hh : i < 2600) :
    checkRoot i = true :=
  replay_split checked2592_2596 checked2596_2600 i hl hh
private theorem checked2600_2604 (i : Nat) (hl : 2600 ≤ i) (hh : i < 2604) :
    checkRoot i = true :=
  checkBlock_sound (start := 2600) (count := 4) rfl i hl hh
private theorem checked2604_2608 (i : Nat) (hl : 2604 ≤ i) (hh : i < 2608) :
    checkRoot i = true :=
  checkBlock_sound (start := 2604) (count := 4) rfl i hl hh
private theorem checked2600_2608 (i : Nat) (hl : 2600 ≤ i) (hh : i < 2608) :
    checkRoot i = true :=
  replay_split checked2600_2604 checked2604_2608 i hl hh
private theorem checked2592_2608 (i : Nat) (hl : 2592 ≤ i) (hh : i < 2608) :
    checkRoot i = true :=
  replay_split checked2592_2600 checked2600_2608 i hl hh
private theorem checked2608_2612 (i : Nat) (hl : 2608 ≤ i) (hh : i < 2612) :
    checkRoot i = true :=
  checkBlock_sound (start := 2608) (count := 4) rfl i hl hh
private theorem checked2612_2616 (i : Nat) (hl : 2612 ≤ i) (hh : i < 2616) :
    checkRoot i = true :=
  checkBlock_sound (start := 2612) (count := 4) rfl i hl hh
private theorem checked2608_2616 (i : Nat) (hl : 2608 ≤ i) (hh : i < 2616) :
    checkRoot i = true :=
  replay_split checked2608_2612 checked2612_2616 i hl hh
private theorem checked2616_2620 (i : Nat) (hl : 2616 ≤ i) (hh : i < 2620) :
    checkRoot i = true :=
  checkBlock_sound (start := 2616) (count := 4) rfl i hl hh
private theorem checked2620_2624 (i : Nat) (hl : 2620 ≤ i) (hh : i < 2624) :
    checkRoot i = true :=
  checkBlock_sound (start := 2620) (count := 4) rfl i hl hh
private theorem checked2616_2624 (i : Nat) (hl : 2616 ≤ i) (hh : i < 2624) :
    checkRoot i = true :=
  replay_split checked2616_2620 checked2620_2624 i hl hh
private theorem checked2608_2624 (i : Nat) (hl : 2608 ≤ i) (hh : i < 2624) :
    checkRoot i = true :=
  replay_split checked2608_2616 checked2616_2624 i hl hh
private theorem checked2592_2624 (i : Nat) (hl : 2592 ≤ i) (hh : i < 2624) :
    checkRoot i = true :=
  replay_split checked2592_2608 checked2608_2624 i hl hh
private theorem checked2560_2624 (i : Nat) (hl : 2560 ≤ i) (hh : i < 2624) :
    checkRoot i = true :=
  replay_split checked2560_2592 checked2592_2624 i hl hh
private theorem checked2624_2628 (i : Nat) (hl : 2624 ≤ i) (hh : i < 2628) :
    checkRoot i = true :=
  checkBlock_sound (start := 2624) (count := 4) rfl i hl hh
private theorem checked2628_2632 (i : Nat) (hl : 2628 ≤ i) (hh : i < 2632) :
    checkRoot i = true :=
  checkBlock_sound (start := 2628) (count := 4) rfl i hl hh
private theorem checked2624_2632 (i : Nat) (hl : 2624 ≤ i) (hh : i < 2632) :
    checkRoot i = true :=
  replay_split checked2624_2628 checked2628_2632 i hl hh
private theorem checked2632_2636 (i : Nat) (hl : 2632 ≤ i) (hh : i < 2636) :
    checkRoot i = true :=
  checkBlock_sound (start := 2632) (count := 4) rfl i hl hh
private theorem checked2636_2640 (i : Nat) (hl : 2636 ≤ i) (hh : i < 2640) :
    checkRoot i = true :=
  checkBlock_sound (start := 2636) (count := 4) rfl i hl hh
private theorem checked2632_2640 (i : Nat) (hl : 2632 ≤ i) (hh : i < 2640) :
    checkRoot i = true :=
  replay_split checked2632_2636 checked2636_2640 i hl hh
private theorem checked2624_2640 (i : Nat) (hl : 2624 ≤ i) (hh : i < 2640) :
    checkRoot i = true :=
  replay_split checked2624_2632 checked2632_2640 i hl hh
private theorem checked2640_2644 (i : Nat) (hl : 2640 ≤ i) (hh : i < 2644) :
    checkRoot i = true :=
  checkBlock_sound (start := 2640) (count := 4) rfl i hl hh
private theorem checked2644_2648 (i : Nat) (hl : 2644 ≤ i) (hh : i < 2648) :
    checkRoot i = true :=
  checkBlock_sound (start := 2644) (count := 4) rfl i hl hh
private theorem checked2640_2648 (i : Nat) (hl : 2640 ≤ i) (hh : i < 2648) :
    checkRoot i = true :=
  replay_split checked2640_2644 checked2644_2648 i hl hh
private theorem checked2648_2652 (i : Nat) (hl : 2648 ≤ i) (hh : i < 2652) :
    checkRoot i = true :=
  checkBlock_sound (start := 2648) (count := 4) rfl i hl hh
private theorem checked2652_2656 (i : Nat) (hl : 2652 ≤ i) (hh : i < 2656) :
    checkRoot i = true :=
  checkBlock_sound (start := 2652) (count := 4) rfl i hl hh
private theorem checked2648_2656 (i : Nat) (hl : 2648 ≤ i) (hh : i < 2656) :
    checkRoot i = true :=
  replay_split checked2648_2652 checked2652_2656 i hl hh
private theorem checked2640_2656 (i : Nat) (hl : 2640 ≤ i) (hh : i < 2656) :
    checkRoot i = true :=
  replay_split checked2640_2648 checked2648_2656 i hl hh
private theorem checked2624_2656 (i : Nat) (hl : 2624 ≤ i) (hh : i < 2656) :
    checkRoot i = true :=
  replay_split checked2624_2640 checked2640_2656 i hl hh
private theorem checked2656_2660 (i : Nat) (hl : 2656 ≤ i) (hh : i < 2660) :
    checkRoot i = true :=
  checkBlock_sound (start := 2656) (count := 4) rfl i hl hh
private theorem checked2660_2664 (i : Nat) (hl : 2660 ≤ i) (hh : i < 2664) :
    checkRoot i = true :=
  checkBlock_sound (start := 2660) (count := 4) rfl i hl hh
private theorem checked2656_2664 (i : Nat) (hl : 2656 ≤ i) (hh : i < 2664) :
    checkRoot i = true :=
  replay_split checked2656_2660 checked2660_2664 i hl hh
private theorem checked2664_2668 (i : Nat) (hl : 2664 ≤ i) (hh : i < 2668) :
    checkRoot i = true :=
  checkBlock_sound (start := 2664) (count := 4) rfl i hl hh
private theorem checked2668_2672 (i : Nat) (hl : 2668 ≤ i) (hh : i < 2672) :
    checkRoot i = true :=
  checkBlock_sound (start := 2668) (count := 4) rfl i hl hh
private theorem checked2664_2672 (i : Nat) (hl : 2664 ≤ i) (hh : i < 2672) :
    checkRoot i = true :=
  replay_split checked2664_2668 checked2668_2672 i hl hh
private theorem checked2656_2672 (i : Nat) (hl : 2656 ≤ i) (hh : i < 2672) :
    checkRoot i = true :=
  replay_split checked2656_2664 checked2664_2672 i hl hh
private theorem checked2672_2676 (i : Nat) (hl : 2672 ≤ i) (hh : i < 2676) :
    checkRoot i = true :=
  checkBlock_sound (start := 2672) (count := 4) rfl i hl hh
private theorem checked2676_2680 (i : Nat) (hl : 2676 ≤ i) (hh : i < 2680) :
    checkRoot i = true :=
  checkBlock_sound (start := 2676) (count := 4) rfl i hl hh
private theorem checked2672_2680 (i : Nat) (hl : 2672 ≤ i) (hh : i < 2680) :
    checkRoot i = true :=
  replay_split checked2672_2676 checked2676_2680 i hl hh
private theorem checked2680_2684 (i : Nat) (hl : 2680 ≤ i) (hh : i < 2684) :
    checkRoot i = true :=
  checkBlock_sound (start := 2680) (count := 4) rfl i hl hh
private theorem checked2684_2688 (i : Nat) (hl : 2684 ≤ i) (hh : i < 2688) :
    checkRoot i = true :=
  checkBlock_sound (start := 2684) (count := 4) rfl i hl hh
private theorem checked2680_2688 (i : Nat) (hl : 2680 ≤ i) (hh : i < 2688) :
    checkRoot i = true :=
  replay_split checked2680_2684 checked2684_2688 i hl hh
private theorem checked2672_2688 (i : Nat) (hl : 2672 ≤ i) (hh : i < 2688) :
    checkRoot i = true :=
  replay_split checked2672_2680 checked2680_2688 i hl hh
private theorem checked2656_2688 (i : Nat) (hl : 2656 ≤ i) (hh : i < 2688) :
    checkRoot i = true :=
  replay_split checked2656_2672 checked2672_2688 i hl hh
private theorem checked2624_2688 (i : Nat) (hl : 2624 ≤ i) (hh : i < 2688) :
    checkRoot i = true :=
  replay_split checked2624_2656 checked2656_2688 i hl hh
private theorem checked2560_2688 (i : Nat) (hl : 2560 ≤ i) (hh : i < 2688) :
    checkRoot i = true :=
  replay_split checked2560_2624 checked2624_2688 i hl hh

theorem covered (i : Nat) (hl : 2560 ≤ i)
    (hh : i < 2688) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns_checked (YoshidaTen.catalog_bound i) (checked2560_2688 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots2560
