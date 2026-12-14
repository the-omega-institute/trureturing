/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block1/Roots2688
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block1/Roots2688.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots2688

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 6397), (1, leaf 6398)],
  branch [(0, leaf 6405), (1, leaf 6394)],
  branch [(0, leaf 6393), (1, leaf 6394)],
  branch [(0, leaf 6304), (1, leaf 6406)],
  branch [(0, leaf 6401), (1, leaf 6402)],
  branch [(0, leaf 6403), (1, leaf 6404)],
  branch [(0, leaf 6395), (1, leaf 6396)],
  branch [(0, leaf 6397), (1, leaf 6398)],
  branch [(0, leaf 6407), (2, leaf 6408)],
  branch [(0, leaf 6409), (128, leaf 6410), (129, leaf 6411), (131, leaf 6412)],
  branch [(0, leaf 6156), (1, leaf 6157)],
  branch [(0, leaf 6413), (1, leaf 6414), (3, leaf 6415)],
  branch [(0, leaf 6416), (1, leaf 6417), (2, leaf 6418), (3, leaf 6419), (7, leaf 6420), (15, leaf
    6421)],
  branch [(0, leaf 6171), (1, leaf 6127)],
  branch [(0, leaf 6163), (1, leaf 6167), (3, leaf 6168)],
  branch [(0, leaf 6422), (1, leaf 6169), (2, leaf 6423), (3, leaf 6424), (7, leaf 6425), (15, leaf
    6145)],
  branch [(0, leaf 6426), (1, leaf 6427), (2, leaf 6428), (3, leaf 6429), (7, leaf 6430), (15, leaf
    6139)],
  branch [(0, leaf 6146), (1, leaf 6170)],
  branch [(0, leaf 6163), (1, leaf 6127)],
  branch [(0, leaf 6171), (1, leaf 6172)],
  branch [(0, leaf 6163), (1, leaf 6164)],
  branch [(0, leaf 6133), (2, leaf 6134)],
  branch [(0, leaf 6214), (1, leaf 6215)],
  branch [(0, leaf 6188), (1, leaf 6431), (3, leaf 6432)],
  branch [(0, leaf 6191), (1, leaf 6433)],
  branch [(0, leaf 6199), (1, leaf 6434)],
  branch [(0, leaf 6193), (1, leaf 6435)],
  branch [(0, leaf 6216), (1, leaf 6196)],
  branch [(0, leaf 6193), (1, leaf 6436), (3, leaf 6203)],
  branch [(0, leaf 6199), (1, leaf 6434)],
  branch [(0, leaf 6193), (1, leaf 6435)],
  branch [(0, leaf 6193), (1, leaf 6196)],
  branch [(0, leaf 6217), (1, leaf 6218)],
  branch [(0, leaf 6188), (1, leaf 6431), (3, leaf 6432)],
  branch [(0, leaf 6191), (1, leaf 6433)],
  branch [(0, leaf 6193), (1, leaf 6435)],
  branch [(0, leaf 6205), (2, leaf 6206)],
  branch [(0, leaf 6437), (128, leaf 6220), (129, leaf 6438), (131, leaf 6439)],
  branch [(0, leaf 6440), (1, leaf 6441)],
  branch [(0, leaf 6442), (1, leaf 6443)],
  branch [(0, leaf 6444), (1, leaf 6445), (3, leaf 6446), (7, leaf 6447), (15, leaf 6448)],
  branch [(0, leaf 6449), (1, leaf 6450)],
  branch [(0, leaf 6451), (1, leaf 6452)],
  branch [(0, leaf 6453), (1, leaf 6454)],
  branch [(0, leaf 6442), (1, leaf 6443)],
  branch [(0, leaf 6455), (1, leaf 6445), (3, leaf 6456), (7, leaf 6457), (15, leaf 6448)],
  branch [(0, leaf 6449), (1, leaf 6450)],
  branch [(0, leaf 6451), (1, leaf 6452)],
  branch [(0, leaf 6458), (1, leaf 6454)],
  branch [(0, leaf 6459), (1, leaf 6460)],
  branch [(0, leaf 6440), (1, leaf 6441)],
  branch [(0, leaf 6442), (1, leaf 6443)],
  branch [(0, leaf 6461), (2, leaf 6462)],
  branch [(0, leaf 6258), (1, leaf 6259)],
  branch [(0, leaf 6463), (1, leaf 6233)],
  branch [(0, leaf 6238), (1, leaf 6239)],
  branch [(0, leaf 6464), (1, leaf 6265), (2, leaf 6465), (3, leaf 6271), (7, leaf 6466), (15, leaf
    6244)],
  branch [(0, leaf 6467), (1, leaf 6251)],
  branch [(0, leaf 6266), (1, leaf 6267)],
  branch [(0, leaf 6463), (1, leaf 6233)],
  branch [(0, leaf 6468), (1, leaf 6269), (3, leaf 6271), (7, leaf 6469), (23, leaf 6273), (55, leaf
    6274), (64, leaf 6470), (119, leaf 6471), (247, branch [(0, leaf 2953), (1, leaf 2946)]), (255, leaf
    6232)],
  branch [(0, leaf 6238), (1, leaf 6239)],
  branch [(0, leaf 6276), (128, branch [(0, leaf 2947), (1, leaf 2948)]), (129, leaf 6277), (130, leaf
    6278), (131, leaf 6279), (132, leaf 6280), (136, leaf 6281), (144, leaf 6282), (160, leaf 6283), (192,
    leaf 6284)],
  branch [(0, leaf 6472), (1, leaf 6473)],
  branch [(0, leaf 6474), (1, leaf 6475)],
  branch [(0, leaf 6476), (1, leaf 6477)],
  branch [(0, leaf 6474), (1, leaf 6475)],
  branch [(0, leaf 6478), (1, leaf 6479)],
  branch [(0, leaf 6480), (1, leaf 6481)],
  branch [(0, leaf 6478), (1, leaf 6479)],
  branch [(0, leaf 6482), (1, leaf 6483), (3, leaf 6484)],
  branch [(0, leaf 6485), (1, leaf 6486)],
  branch [(0, leaf 6472), (1, leaf 6473)],
  branch [(0, leaf 6476), (1, leaf 6477)],
  branch [(0, leaf 6487), (2, leaf 6488)],
  branch [(0, leaf 6301), (1, leaf 6302)],
  branch [(0, leaf 6285), (1, leaf 6286)],
  branch [(0, leaf 6489), (1, leaf 6292)],
  branch [(0, leaf 6490), (1, leaf 6292)],
  branch [(0, leaf 6289), (1, leaf 6290)],
  branch [(0, leaf 6304), (1, leaf 6305)],
  branch [(0, leaf 6285), (1, leaf 6286)],
  branch [(0, leaf 6287), (1, leaf 6288)],
  branch [(0, leaf 6289), (1, leaf 6290)],
  branch [(0, leaf 6491), (128, leaf 6307), (129, leaf 6308), (131, leaf 6309), (135, leaf 6310)],
  branch [(0, leaf 6492), (1, leaf 6493)],
  branch [(0, leaf 6322), (1, leaf 6494)],
  branch [(0, leaf 6492), (1, leaf 6493)],
  branch [(0, leaf 6495), (64, leaf 6496), (65, leaf 6497), (67, leaf 6498)],
  branch [(0, leaf 6499), (2, leaf 6500)],
  branch [(0, leaf 6501), (128, leaf 6502), (129, leaf 6497), (131, leaf 6498)],
  branch [(0, leaf 6503), (1, leaf 6504)],
  branch [(0, leaf 6327), (1, leaf 6328)],
  branch [(0, leaf 6503), (1, leaf 6504)],
  branch [(0, leaf 6505), (2, leaf 6506)],
  branch [(0, leaf 6507), (1, leaf 6508)],
  branch [(0, leaf 6171), (1, leaf 6353)],
  branch [(0, leaf 6507), (1, leaf 6508)],
  branch [(0, leaf 6509), (2, leaf 6510)],
  branch [(0, leaf 6511), (1, leaf 5839)],
  branch [(0, leaf 6384), (1, leaf 6512)],
  branch [(0, leaf 6511), (1, leaf 5839)],
  branch [(0, leaf 6513), (2, leaf 6514)],
  branch [(0, leaf 6304), (1, leaf 6406)],
  branch [(0, leaf 6515), (64, leaf 6516), (66, leaf 6517), (70, leaf 6518), (78, leaf 6519)],
  branch [(0, leaf 6520), (128, leaf 6521), (130, leaf 6522), (134, leaf 6523)],
  branch [(0, leaf 6524), (1, leaf 6525)],
  branch [(0, leaf 6526), (1, leaf 6527), (3, leaf 6528)],
  branch [(0, leaf 6529), (1, leaf 6530), (3, leaf 6531)],
  branch [(0, leaf 6526), (1, leaf 6532)],
  branch [(0, leaf 6533), (1, leaf 6534)],
  branch [(0, leaf 6535), (1, leaf 6536)],
  branch [(0, leaf 6537), (1, leaf 6538), (3, leaf 6539)],
  branch [(0, leaf 6540), (1, leaf 6536)],
  branch [(0, leaf 6526), (1, leaf 6527), (3, leaf 6528)],
  branch [(0, leaf 6533), (1, leaf 6541), (3, leaf 6542)],
  branch [(0, leaf 6533), (1, leaf 6534)],
  branch [(0, leaf 6540), (1, leaf 6536)],
  branch [(0, leaf 6543), (1, leaf 6544)],
  branch [(0, leaf 6545), (1, leaf 6536)],
  branch [(0, leaf 6533), (1, leaf 6541), (3, leaf 6542)],
  branch [(0, leaf 6540), (1, leaf 6538), (3, leaf 6539)],
  branch [(0, leaf 6543), (1, leaf 6546), (3, leaf 6547)],
  branch [(0, leaf 6545), (1, leaf 6538), (3, leaf 5282)],
  branch [(0, leaf 6543), (1, leaf 6544)],
  branch [(0, leaf 6545), (1, leaf 6536)],
  branch [(0, leaf 6548), (1, leaf 6536)],
  branch [(0, leaf 6549), (1, leaf 6550)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 4 8 (catalog8 i) (roots.getD (i - 2688) (leaf 0))

private theorem checked2688_2692 (i : Nat) (hl : 2688 ≤ i) (hh : i < 2692) :
    checkRoot i = true :=
  checkBlock_sound (start := 2688) (count := 4) rfl i hl hh
private theorem checked2692_2696 (i : Nat) (hl : 2692 ≤ i) (hh : i < 2696) :
    checkRoot i = true :=
  checkBlock_sound (start := 2692) (count := 4) rfl i hl hh
private theorem checked2688_2696 (i : Nat) (hl : 2688 ≤ i) (hh : i < 2696) :
    checkRoot i = true :=
  replay_split checked2688_2692 checked2692_2696 i hl hh
private theorem checked2696_2700 (i : Nat) (hl : 2696 ≤ i) (hh : i < 2700) :
    checkRoot i = true :=
  checkBlock_sound (start := 2696) (count := 4) rfl i hl hh
private theorem checked2700_2704 (i : Nat) (hl : 2700 ≤ i) (hh : i < 2704) :
    checkRoot i = true :=
  checkBlock_sound (start := 2700) (count := 4) rfl i hl hh
private theorem checked2696_2704 (i : Nat) (hl : 2696 ≤ i) (hh : i < 2704) :
    checkRoot i = true :=
  replay_split checked2696_2700 checked2700_2704 i hl hh
private theorem checked2688_2704 (i : Nat) (hl : 2688 ≤ i) (hh : i < 2704) :
    checkRoot i = true :=
  replay_split checked2688_2696 checked2696_2704 i hl hh
private theorem checked2704_2708 (i : Nat) (hl : 2704 ≤ i) (hh : i < 2708) :
    checkRoot i = true :=
  checkBlock_sound (start := 2704) (count := 4) rfl i hl hh
private theorem checked2708_2712 (i : Nat) (hl : 2708 ≤ i) (hh : i < 2712) :
    checkRoot i = true :=
  checkBlock_sound (start := 2708) (count := 4) rfl i hl hh
private theorem checked2704_2712 (i : Nat) (hl : 2704 ≤ i) (hh : i < 2712) :
    checkRoot i = true :=
  replay_split checked2704_2708 checked2708_2712 i hl hh
private theorem checked2712_2716 (i : Nat) (hl : 2712 ≤ i) (hh : i < 2716) :
    checkRoot i = true :=
  checkBlock_sound (start := 2712) (count := 4) rfl i hl hh
private theorem checked2716_2720 (i : Nat) (hl : 2716 ≤ i) (hh : i < 2720) :
    checkRoot i = true :=
  checkBlock_sound (start := 2716) (count := 4) rfl i hl hh
private theorem checked2712_2720 (i : Nat) (hl : 2712 ≤ i) (hh : i < 2720) :
    checkRoot i = true :=
  replay_split checked2712_2716 checked2716_2720 i hl hh
private theorem checked2704_2720 (i : Nat) (hl : 2704 ≤ i) (hh : i < 2720) :
    checkRoot i = true :=
  replay_split checked2704_2712 checked2712_2720 i hl hh
private theorem checked2688_2720 (i : Nat) (hl : 2688 ≤ i) (hh : i < 2720) :
    checkRoot i = true :=
  replay_split checked2688_2704 checked2704_2720 i hl hh
private theorem checked2720_2724 (i : Nat) (hl : 2720 ≤ i) (hh : i < 2724) :
    checkRoot i = true :=
  checkBlock_sound (start := 2720) (count := 4) rfl i hl hh
private theorem checked2724_2728 (i : Nat) (hl : 2724 ≤ i) (hh : i < 2728) :
    checkRoot i = true :=
  checkBlock_sound (start := 2724) (count := 4) rfl i hl hh
private theorem checked2720_2728 (i : Nat) (hl : 2720 ≤ i) (hh : i < 2728) :
    checkRoot i = true :=
  replay_split checked2720_2724 checked2724_2728 i hl hh
private theorem checked2728_2732 (i : Nat) (hl : 2728 ≤ i) (hh : i < 2732) :
    checkRoot i = true :=
  checkBlock_sound (start := 2728) (count := 4) rfl i hl hh
private theorem checked2732_2736 (i : Nat) (hl : 2732 ≤ i) (hh : i < 2736) :
    checkRoot i = true :=
  checkBlock_sound (start := 2732) (count := 4) rfl i hl hh
private theorem checked2728_2736 (i : Nat) (hl : 2728 ≤ i) (hh : i < 2736) :
    checkRoot i = true :=
  replay_split checked2728_2732 checked2732_2736 i hl hh
private theorem checked2720_2736 (i : Nat) (hl : 2720 ≤ i) (hh : i < 2736) :
    checkRoot i = true :=
  replay_split checked2720_2728 checked2728_2736 i hl hh
private theorem checked2736_2740 (i : Nat) (hl : 2736 ≤ i) (hh : i < 2740) :
    checkRoot i = true :=
  checkBlock_sound (start := 2736) (count := 4) rfl i hl hh
private theorem checked2740_2744 (i : Nat) (hl : 2740 ≤ i) (hh : i < 2744) :
    checkRoot i = true :=
  checkBlock_sound (start := 2740) (count := 4) rfl i hl hh
private theorem checked2736_2744 (i : Nat) (hl : 2736 ≤ i) (hh : i < 2744) :
    checkRoot i = true :=
  replay_split checked2736_2740 checked2740_2744 i hl hh
private theorem checked2744_2748 (i : Nat) (hl : 2744 ≤ i) (hh : i < 2748) :
    checkRoot i = true :=
  checkBlock_sound (start := 2744) (count := 4) rfl i hl hh
private theorem checked2748_2752 (i : Nat) (hl : 2748 ≤ i) (hh : i < 2752) :
    checkRoot i = true :=
  checkBlock_sound (start := 2748) (count := 4) rfl i hl hh
private theorem checked2744_2752 (i : Nat) (hl : 2744 ≤ i) (hh : i < 2752) :
    checkRoot i = true :=
  replay_split checked2744_2748 checked2748_2752 i hl hh
private theorem checked2736_2752 (i : Nat) (hl : 2736 ≤ i) (hh : i < 2752) :
    checkRoot i = true :=
  replay_split checked2736_2744 checked2744_2752 i hl hh
private theorem checked2720_2752 (i : Nat) (hl : 2720 ≤ i) (hh : i < 2752) :
    checkRoot i = true :=
  replay_split checked2720_2736 checked2736_2752 i hl hh
private theorem checked2688_2752 (i : Nat) (hl : 2688 ≤ i) (hh : i < 2752) :
    checkRoot i = true :=
  replay_split checked2688_2720 checked2720_2752 i hl hh
private theorem checked2752_2756 (i : Nat) (hl : 2752 ≤ i) (hh : i < 2756) :
    checkRoot i = true :=
  checkBlock_sound (start := 2752) (count := 4) rfl i hl hh
private theorem checked2756_2760 (i : Nat) (hl : 2756 ≤ i) (hh : i < 2760) :
    checkRoot i = true :=
  checkBlock_sound (start := 2756) (count := 4) rfl i hl hh
private theorem checked2752_2760 (i : Nat) (hl : 2752 ≤ i) (hh : i < 2760) :
    checkRoot i = true :=
  replay_split checked2752_2756 checked2756_2760 i hl hh
private theorem checked2760_2764 (i : Nat) (hl : 2760 ≤ i) (hh : i < 2764) :
    checkRoot i = true :=
  checkBlock_sound (start := 2760) (count := 4) rfl i hl hh
private theorem checked2764_2768 (i : Nat) (hl : 2764 ≤ i) (hh : i < 2768) :
    checkRoot i = true :=
  checkBlock_sound (start := 2764) (count := 4) rfl i hl hh
private theorem checked2760_2768 (i : Nat) (hl : 2760 ≤ i) (hh : i < 2768) :
    checkRoot i = true :=
  replay_split checked2760_2764 checked2764_2768 i hl hh
private theorem checked2752_2768 (i : Nat) (hl : 2752 ≤ i) (hh : i < 2768) :
    checkRoot i = true :=
  replay_split checked2752_2760 checked2760_2768 i hl hh
private theorem checked2768_2772 (i : Nat) (hl : 2768 ≤ i) (hh : i < 2772) :
    checkRoot i = true :=
  checkBlock_sound (start := 2768) (count := 4) rfl i hl hh
private theorem checked2772_2776 (i : Nat) (hl : 2772 ≤ i) (hh : i < 2776) :
    checkRoot i = true :=
  checkBlock_sound (start := 2772) (count := 4) rfl i hl hh
private theorem checked2768_2776 (i : Nat) (hl : 2768 ≤ i) (hh : i < 2776) :
    checkRoot i = true :=
  replay_split checked2768_2772 checked2772_2776 i hl hh
private theorem checked2776_2780 (i : Nat) (hl : 2776 ≤ i) (hh : i < 2780) :
    checkRoot i = true :=
  checkBlock_sound (start := 2776) (count := 4) rfl i hl hh
private theorem checked2780_2784 (i : Nat) (hl : 2780 ≤ i) (hh : i < 2784) :
    checkRoot i = true :=
  checkBlock_sound (start := 2780) (count := 4) rfl i hl hh
private theorem checked2776_2784 (i : Nat) (hl : 2776 ≤ i) (hh : i < 2784) :
    checkRoot i = true :=
  replay_split checked2776_2780 checked2780_2784 i hl hh
private theorem checked2768_2784 (i : Nat) (hl : 2768 ≤ i) (hh : i < 2784) :
    checkRoot i = true :=
  replay_split checked2768_2776 checked2776_2784 i hl hh
private theorem checked2752_2784 (i : Nat) (hl : 2752 ≤ i) (hh : i < 2784) :
    checkRoot i = true :=
  replay_split checked2752_2768 checked2768_2784 i hl hh
private theorem checked2784_2788 (i : Nat) (hl : 2784 ≤ i) (hh : i < 2788) :
    checkRoot i = true :=
  checkBlock_sound (start := 2784) (count := 4) rfl i hl hh
private theorem checked2788_2792 (i : Nat) (hl : 2788 ≤ i) (hh : i < 2792) :
    checkRoot i = true :=
  checkBlock_sound (start := 2788) (count := 4) rfl i hl hh
private theorem checked2784_2792 (i : Nat) (hl : 2784 ≤ i) (hh : i < 2792) :
    checkRoot i = true :=
  replay_split checked2784_2788 checked2788_2792 i hl hh
private theorem checked2792_2796 (i : Nat) (hl : 2792 ≤ i) (hh : i < 2796) :
    checkRoot i = true :=
  checkBlock_sound (start := 2792) (count := 4) rfl i hl hh
private theorem checked2796_2800 (i : Nat) (hl : 2796 ≤ i) (hh : i < 2800) :
    checkRoot i = true :=
  checkBlock_sound (start := 2796) (count := 4) rfl i hl hh
private theorem checked2792_2800 (i : Nat) (hl : 2792 ≤ i) (hh : i < 2800) :
    checkRoot i = true :=
  replay_split checked2792_2796 checked2796_2800 i hl hh
private theorem checked2784_2800 (i : Nat) (hl : 2784 ≤ i) (hh : i < 2800) :
    checkRoot i = true :=
  replay_split checked2784_2792 checked2792_2800 i hl hh
private theorem checked2800_2804 (i : Nat) (hl : 2800 ≤ i) (hh : i < 2804) :
    checkRoot i = true :=
  checkBlock_sound (start := 2800) (count := 4) rfl i hl hh
private theorem checked2804_2808 (i : Nat) (hl : 2804 ≤ i) (hh : i < 2808) :
    checkRoot i = true :=
  checkBlock_sound (start := 2804) (count := 4) rfl i hl hh
private theorem checked2800_2808 (i : Nat) (hl : 2800 ≤ i) (hh : i < 2808) :
    checkRoot i = true :=
  replay_split checked2800_2804 checked2804_2808 i hl hh
private theorem checked2808_2812 (i : Nat) (hl : 2808 ≤ i) (hh : i < 2812) :
    checkRoot i = true :=
  checkBlock_sound (start := 2808) (count := 4) rfl i hl hh
private theorem checked2812_2816 (i : Nat) (hl : 2812 ≤ i) (hh : i < 2816) :
    checkRoot i = true :=
  checkBlock_sound (start := 2812) (count := 4) rfl i hl hh
private theorem checked2808_2816 (i : Nat) (hl : 2808 ≤ i) (hh : i < 2816) :
    checkRoot i = true :=
  replay_split checked2808_2812 checked2812_2816 i hl hh
private theorem checked2800_2816 (i : Nat) (hl : 2800 ≤ i) (hh : i < 2816) :
    checkRoot i = true :=
  replay_split checked2800_2808 checked2808_2816 i hl hh
private theorem checked2784_2816 (i : Nat) (hl : 2784 ≤ i) (hh : i < 2816) :
    checkRoot i = true :=
  replay_split checked2784_2800 checked2800_2816 i hl hh
private theorem checked2752_2816 (i : Nat) (hl : 2752 ≤ i) (hh : i < 2816) :
    checkRoot i = true :=
  replay_split checked2752_2784 checked2784_2816 i hl hh
private theorem checked2688_2816 (i : Nat) (hl : 2688 ≤ i) (hh : i < 2816) :
    checkRoot i = true :=
  replay_split checked2688_2752 checked2752_2816 i hl hh

theorem covered (i : Nat) (hl : 2688 ≤ i)
    (hh : i < 2816) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns_checked (YoshidaTen.catalog_bound i) (checked2688_2816 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots2688
