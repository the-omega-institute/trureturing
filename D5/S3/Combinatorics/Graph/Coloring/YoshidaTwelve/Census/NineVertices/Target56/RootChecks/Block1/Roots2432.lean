/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block1/Roots2432
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block1/Roots2432.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots2432

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 5952), (1, leaf 5953)],
  branch [(0, leaf 5946), (1, leaf 5883), (3, leaf 5884), (7, leaf 5947)],
  branch [(0, leaf 5960), (1, leaf 5961), (2, leaf 5962)],
  branch [(0, leaf 5963), (1, leaf 5956), (2, leaf 5964)],
  branch [(0, leaf 5965), (1, leaf 5953), (2, leaf 5966)],
  branch [(0, leaf 5967), (1, leaf 5968), (3, leaf 5969), (128, branch [(0, leaf 2928), (1, leaf 2929)]),
    (130, leaf 5970), (132, leaf 5971), (136, leaf 5972), (144, leaf 5973), (160, leaf 5974), (192, branch
    [(0, leaf 2928), (1, leaf 2929)])],
  branch [(0, leaf 5975), (1, leaf 5976), (3, leaf 5977), (7, leaf 5978)],
  branch [(0, leaf 5979), (1, leaf 5980), (3, leaf 5981), (7, leaf 5982), (15, leaf 5983), (17, leaf
    5984), (49, leaf 5985), (113, leaf 5986), (241, leaf 5987)],
  branch [(0, leaf 5987), (2, leaf 5988), (3, leaf 5981), (7, leaf 5989)],
  branch [(0, leaf 5990), (1, leaf 5991)],
  branch [(0, leaf 5992), (1, leaf 5991)],
  branch [(0, leaf 5993), (1, leaf 5994)],
  branch [(0, leaf 5995), (1, leaf 5996)],
  branch [(0, leaf 5997), (1, leaf 5991)],
  branch [(0, leaf 5998), (1, leaf 5999)],
  branch [(0, leaf 6000), (1, leaf 5996), (2, leaf 6001)],
  branch [(0, leaf 5990), (1, leaf 5991)],
  branch [(0, leaf 6002), (1, leaf 6003), (3, leaf 6004), (7, leaf 6005)],
  branch [(0, leaf 5992), (1, leaf 5991)],
  branch [(0, leaf 6006), (1, leaf 6007), (2, leaf 6008)],
  branch [(0, leaf 6009), (1, leaf 5994), (2, leaf 6010)],
  branch [(0, leaf 6000), (1, leaf 5996), (2, leaf 6001)],
  branch [(0, leaf 6011), (1, leaf 5991), (2, leaf 6012)],
  branch [(0, leaf 6013), (1, leaf 6014), (3, leaf 6015), (128, branch [(0, leaf 2930), (1, leaf 2931)]),
    (130, leaf 6016), (132, leaf 6017), (136, leaf 6018), (144, leaf 6019), (160, leaf 6020), (192, branch
    [(0, leaf 2930), (1, leaf 2931)])],
  branch [(0, leaf 6021), (1, leaf 6022)],
  branch [(0, leaf 6023), (1, leaf 6024)],
  branch [(0, leaf 6025), (1, leaf 6026), (3, leaf 6027), (7, leaf 6028), (15, leaf 6029)],
  branch [(0, leaf 6030), (1, leaf 6031)],
  branch [(0, leaf 6032), (1, leaf 6033), (3, leaf 6034), (7, leaf 6035), (15, leaf 6029)],
  branch [(0, leaf 6036), (1, leaf 6031), (2, leaf 6037)],
  branch [(0, leaf 6038), (1, leaf 6033), (3, leaf 6034), (7, leaf 6039), (15, leaf 6029)],
  branch [(0, leaf 6040), (1, leaf 6031)],
  branch [(0, leaf 6036), (1, leaf 6041), (2, leaf 6037), (3, leaf 6034), (7, leaf 6042), (15, leaf
    6043)],
  branch [(0, leaf 6044), (1, leaf 6045), (3, leaf 6046)],
  branch [(0, leaf 6047), (1, leaf 6048), (2, leaf 6049)],
  branch [(0, leaf 6050), (1, leaf 6022), (2, leaf 6051)],
  branch [(0, leaf 6052), (1, leaf 6024), (2, leaf 6053)],
  branch [(0, leaf 6054), (1, leaf 6033), (3, leaf 6034), (7, leaf 6055), (16, leaf 6056), (23, leaf
    6057), (55, leaf 6058), (119, leaf 6059), (247, branch [(0, leaf 2932), (1, leaf 2933)]), (255, leaf
    6029)],
  branch [(0, leaf 6036), (1, leaf 6031), (2, leaf 6037)],
  branch [(0, leaf 6060), (1, leaf 6061), (3, leaf 6062), (128, branch [(0, leaf 2934), (1, leaf 2935)]),
    (130, leaf 6063), (132, leaf 6064), (136, leaf 6065), (144, leaf 6066), (160, leaf 6067), (192, branch
    [(0, leaf 2934), (1, leaf 2935)])],
  branch [(0, leaf 6068), (1, leaf 6069), (3, leaf 6070), (7, leaf 6071)],
  branch [(0, leaf 6072), (1, leaf 6073), (3, leaf 6074), (7, leaf 6075), (15, leaf 6076)],
  branch [(0, leaf 6077), (1, leaf 6073), (3, leaf 6074), (7, leaf 6078)],
  branch [(0, leaf 6079), (1, leaf 6073), (3, leaf 6074), (7, leaf 6078), (16, leaf 6080)],
  branch [(0, leaf 6081), (1, leaf 6082), (3, leaf 6083), (7, leaf 6071), (16, leaf 6084)],
  branch [(0, leaf 6047), (1, leaf 6085), (2, leaf 6086)],
  branch [(0, leaf 6087), (1, leaf 6088)],
  branch [(0, leaf 6025), (1, leaf 6089)],
  branch [(0, leaf 6047), (1, leaf 6085), (2, leaf 6086)],
  branch [(0, leaf 6090), (1, leaf 6091), (3, leaf 6092), (64, leaf 6093), (192, branch [(0, leaf 2936),
    (1, leaf 2937)]), (194, leaf 6094), (196, leaf 6095), (200, leaf 6096), (208, leaf 6097), (224, leaf
    6098)],
  branch [(0, leaf 6099), (1, leaf 6088), (64, leaf 6100), (192, leaf 6101)],
  branch [(0, leaf 6102), (1, leaf 6103), (3, leaf 6104), (64, leaf 6105), (192, leaf 6106)],
  branch [(0, leaf 6107), (64, leaf 6108), (128, branch [(0, leaf 2938), (1, leaf 2937)]), (129, leaf
    6091), (130, leaf 6094), (131, leaf 6092), (132, leaf 6095), (136, leaf 6096), (144, leaf 6097), (160,
    leaf 6098), (192, branch [(0, leaf 2939), (1, leaf 2937), (2, leaf 2940)])],
  branch [(0, leaf 6109), (1, leaf 6110), (3, leaf 6111), (7, leaf 6028), (15, leaf 6112), (16, leaf
    6113)],
  branch [(0, leaf 6030), (1, leaf 6048)],
  branch [(0, leaf 6109), (1, leaf 6048), (16, leaf 6113)],
  branch [(0, leaf 6114), (1, leaf 6115), (64, leaf 6116), (192, leaf 6117)],
  branch [(0, leaf 6118), (1, leaf 6119), (3, leaf 6120)],
  branch [(0, leaf 6121), (1, leaf 6122), (3, leaf 6123), (7, leaf 6124), (15, leaf 6125)],
  branch [(0, leaf 6126), (1, leaf 6127)],
  branch [(0, leaf 6128), (1, leaf 6129), (3, leaf 6130), (7, leaf 6131), (15, leaf 6125)],
  branch [(0, leaf 6132), (1, leaf 6133), (3, leaf 6134)],
  branch [(0, leaf 6135), (1, leaf 6136), (3, leaf 6137), (7, leaf 6138), (15, leaf 6139)],
  branch [(0, leaf 6140), (1, leaf 6127)],
  branch [(0, leaf 6141), (1, leaf 6142), (3, leaf 6143), (7, leaf 6144), (15, leaf 6145)],
  branch [(0, leaf 6135), (1, leaf 6136), (3, leaf 6137), (7, leaf 6138), (15, leaf 6139)],
  branch [(0, leaf 6146), (1, leaf 6147), (3, leaf 6148)],
  branch [(0, leaf 6140), (1, leaf 6149), (3, leaf 6134)],
  branch [(0, leaf 6146), (1, leaf 6147), (3, leaf 6150), (7, leaf 6151), (15, leaf 6152)],
  branch [(0, leaf 6140), (1, leaf 6149), (3, leaf 6153), (7, leaf 6154), (15, leaf 6139)],
  branch [(0, leaf 6155), (1, leaf 6127)],
  branch [(0, leaf 6156), (1, leaf 6157)],
  branch [(0, leaf 6118), (1, leaf 6119), (3, leaf 6120)],
  branch [(0, leaf 6158), (1, leaf 6159), (2, leaf 6160), (3, leaf 6161), (7, leaf 6162), (15, leaf
    6125)],
  branch [(0, leaf 6163), (1, leaf 6164)],
  branch [(0, leaf 6165), (1, leaf 6127)],
  branch [(0, leaf 6128), (1, leaf 6129), (3, leaf 6130), (7, leaf 6166), (15, leaf 6125)],
  branch [(0, leaf 6163), (1, leaf 6167), (3, leaf 6168)],
  branch [(0, leaf 6132), (1, leaf 6133), (3, leaf 6134)],
  branch [(0, leaf 6141), (1, leaf 6169), (3, leaf 6143), (7, leaf 6144), (15, leaf 6145)],
  branch [(0, leaf 6135), (1, leaf 6136), (3, leaf 6137), (7, leaf 6138), (15, leaf 6139)],
  branch [(0, leaf 6146), (1, leaf 6170)],
  branch [(0, leaf 6140), (1, leaf 6127)],
  branch [(0, leaf 6171), (1, leaf 6172)],
  branch [(0, leaf 6118), (1, leaf 6119), (3, leaf 6120)],
  branch [(0, leaf 6158), (1, leaf 6159), (2, leaf 6160), (3, leaf 6161), (7, leaf 6173), (23, leaf 6174),
    (55, leaf 6175), (119, leaf 6176), (247, branch [(0, leaf 2941), (1, leaf 2942)]), (255, leaf 6125)],
  branch [(0, leaf 6163), (1, leaf 6164)],
  branch [(0, leaf 6133), (2, leaf 6134)],
  branch [(0, leaf 6177), (128, branch [(0, leaf 2943), (1, leaf 2944)]), (129, leaf 6178), (130, leaf
    6179), (131, leaf 6180), (132, leaf 6181), (135, leaf 6182), (136, leaf 6183), (143, leaf 6184), (144,
    leaf 6185), (160, leaf 6186), (192, leaf 6187)],
  branch [(0, leaf 6188), (1, leaf 6189), (3, leaf 6190)],
  branch [(0, leaf 6191), (1, leaf 6192)],
  branch [(0, leaf 6193), (1, leaf 6194)],
  branch [(0, leaf 6195), (1, leaf 6196)],
  branch [(0, leaf 6191), (1, leaf 6197), (3, leaf 6198)],
  branch [(0, leaf 6199), (1, leaf 6200), (3, leaf 6201)],
  branch [(0, leaf 6193), (1, leaf 6202), (3, leaf 6203)],
  branch [(0, leaf 6204), (1, leaf 6205), (3, leaf 6206)],
  branch [(0, leaf 6199), (1, leaf 6207)],
  branch [(0, leaf 6208), (1, leaf 6196)],
  branch [(0, leaf 6209), (1, leaf 6194)],
  branch [(0, leaf 6210), (1, leaf 6196)],
  branch [(0, leaf 6211), (1, leaf 6196)],
  branch [(0, leaf 6193), (1, leaf 6212), (3, leaf 6203)],
  branch [(0, leaf 6208), (1, leaf 6205), (3, leaf 6206)],
  branch [(0, leaf 6211), (1, leaf 6213), (3, leaf 6206)],
  branch [(0, leaf 6209), (1, leaf 6194)],
  branch [(0, leaf 6210), (1, leaf 6196)],
  branch [(0, leaf 6211), (1, leaf 6196)],
  branch [(0, leaf 6214), (1, leaf 6215)],
  branch [(0, leaf 6188), (1, leaf 6189), (3, leaf 6190)],
  branch [(0, leaf 6191), (1, leaf 6192)],
  branch [(0, leaf 6199), (1, leaf 6207)],
  branch [(0, leaf 6193), (1, leaf 6194)],
  branch [(0, leaf 6216), (1, leaf 6196)],
  branch [(0, leaf 6191), (1, leaf 6197), (3, leaf 6198)],
  branch [(0, leaf 6193), (1, leaf 6202), (3, leaf 6203)],
  branch [(0, leaf 6204), (1, leaf 6205), (3, leaf 6206)],
  branch [(0, leaf 6199), (1, leaf 6207)],
  branch [(0, leaf 6193), (1, leaf 6194)],
  branch [(0, leaf 6208), (1, leaf 6196)],
  branch [(0, leaf 6211), (1, leaf 6196)],
  branch [(0, leaf 6217), (1, leaf 6218)],
  branch [(0, leaf 6188), (1, leaf 6189), (3, leaf 6190)],
  branch [(0, leaf 6191), (1, leaf 6192)],
  branch [(0, leaf 6193), (1, leaf 6194)],
  branch [(0, leaf 6205), (2, leaf 6206)],
  branch [(0, leaf 6219), (128, leaf 6220), (129, leaf 6221), (131, leaf 6222), (135, leaf 6223), (143,
    leaf 6224), (159, leaf 6225), (191, leaf 6226), (255, leaf 6227)],
  branch [(0, leaf 6228), (1, leaf 6229), (3, leaf 6230), (7, leaf 6231), (15, leaf 6232)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 4 8 (catalog8 i) (roots.getD (i - 2432) (leaf 0))

private theorem checked2432_2436 (i : Nat) (hl : 2432 ≤ i) (hh : i < 2436) :
    checkRoot i = true :=
  checkBlock_sound (start := 2432) (count := 4) rfl i hl hh
private theorem checked2436_2440 (i : Nat) (hl : 2436 ≤ i) (hh : i < 2440) :
    checkRoot i = true :=
  checkBlock_sound (start := 2436) (count := 4) rfl i hl hh
private theorem checked2432_2440 (i : Nat) (hl : 2432 ≤ i) (hh : i < 2440) :
    checkRoot i = true :=
  replay_split checked2432_2436 checked2436_2440 i hl hh
private theorem checked2440_2444 (i : Nat) (hl : 2440 ≤ i) (hh : i < 2444) :
    checkRoot i = true :=
  checkBlock_sound (start := 2440) (count := 4) rfl i hl hh
private theorem checked2444_2448 (i : Nat) (hl : 2444 ≤ i) (hh : i < 2448) :
    checkRoot i = true :=
  checkBlock_sound (start := 2444) (count := 4) rfl i hl hh
private theorem checked2440_2448 (i : Nat) (hl : 2440 ≤ i) (hh : i < 2448) :
    checkRoot i = true :=
  replay_split checked2440_2444 checked2444_2448 i hl hh
private theorem checked2432_2448 (i : Nat) (hl : 2432 ≤ i) (hh : i < 2448) :
    checkRoot i = true :=
  replay_split checked2432_2440 checked2440_2448 i hl hh
private theorem checked2448_2452 (i : Nat) (hl : 2448 ≤ i) (hh : i < 2452) :
    checkRoot i = true :=
  checkBlock_sound (start := 2448) (count := 4) rfl i hl hh
private theorem checked2452_2456 (i : Nat) (hl : 2452 ≤ i) (hh : i < 2456) :
    checkRoot i = true :=
  checkBlock_sound (start := 2452) (count := 4) rfl i hl hh
private theorem checked2448_2456 (i : Nat) (hl : 2448 ≤ i) (hh : i < 2456) :
    checkRoot i = true :=
  replay_split checked2448_2452 checked2452_2456 i hl hh
private theorem checked2456_2460 (i : Nat) (hl : 2456 ≤ i) (hh : i < 2460) :
    checkRoot i = true :=
  checkBlock_sound (start := 2456) (count := 4) rfl i hl hh
private theorem checked2460_2464 (i : Nat) (hl : 2460 ≤ i) (hh : i < 2464) :
    checkRoot i = true :=
  checkBlock_sound (start := 2460) (count := 4) rfl i hl hh
private theorem checked2456_2464 (i : Nat) (hl : 2456 ≤ i) (hh : i < 2464) :
    checkRoot i = true :=
  replay_split checked2456_2460 checked2460_2464 i hl hh
private theorem checked2448_2464 (i : Nat) (hl : 2448 ≤ i) (hh : i < 2464) :
    checkRoot i = true :=
  replay_split checked2448_2456 checked2456_2464 i hl hh
private theorem checked2432_2464 (i : Nat) (hl : 2432 ≤ i) (hh : i < 2464) :
    checkRoot i = true :=
  replay_split checked2432_2448 checked2448_2464 i hl hh
private theorem checked2464_2468 (i : Nat) (hl : 2464 ≤ i) (hh : i < 2468) :
    checkRoot i = true :=
  checkBlock_sound (start := 2464) (count := 4) rfl i hl hh
private theorem checked2468_2472 (i : Nat) (hl : 2468 ≤ i) (hh : i < 2472) :
    checkRoot i = true :=
  checkBlock_sound (start := 2468) (count := 4) rfl i hl hh
private theorem checked2464_2472 (i : Nat) (hl : 2464 ≤ i) (hh : i < 2472) :
    checkRoot i = true :=
  replay_split checked2464_2468 checked2468_2472 i hl hh
private theorem checked2472_2476 (i : Nat) (hl : 2472 ≤ i) (hh : i < 2476) :
    checkRoot i = true :=
  checkBlock_sound (start := 2472) (count := 4) rfl i hl hh
private theorem checked2476_2480 (i : Nat) (hl : 2476 ≤ i) (hh : i < 2480) :
    checkRoot i = true :=
  checkBlock_sound (start := 2476) (count := 4) rfl i hl hh
private theorem checked2472_2480 (i : Nat) (hl : 2472 ≤ i) (hh : i < 2480) :
    checkRoot i = true :=
  replay_split checked2472_2476 checked2476_2480 i hl hh
private theorem checked2464_2480 (i : Nat) (hl : 2464 ≤ i) (hh : i < 2480) :
    checkRoot i = true :=
  replay_split checked2464_2472 checked2472_2480 i hl hh
private theorem checked2480_2484 (i : Nat) (hl : 2480 ≤ i) (hh : i < 2484) :
    checkRoot i = true :=
  checkBlock_sound (start := 2480) (count := 4) rfl i hl hh
private theorem checked2484_2488 (i : Nat) (hl : 2484 ≤ i) (hh : i < 2488) :
    checkRoot i = true :=
  checkBlock_sound (start := 2484) (count := 4) rfl i hl hh
private theorem checked2480_2488 (i : Nat) (hl : 2480 ≤ i) (hh : i < 2488) :
    checkRoot i = true :=
  replay_split checked2480_2484 checked2484_2488 i hl hh
private theorem checked2488_2492 (i : Nat) (hl : 2488 ≤ i) (hh : i < 2492) :
    checkRoot i = true :=
  checkBlock_sound (start := 2488) (count := 4) rfl i hl hh
private theorem checked2492_2496 (i : Nat) (hl : 2492 ≤ i) (hh : i < 2496) :
    checkRoot i = true :=
  checkBlock_sound (start := 2492) (count := 4) rfl i hl hh
private theorem checked2488_2496 (i : Nat) (hl : 2488 ≤ i) (hh : i < 2496) :
    checkRoot i = true :=
  replay_split checked2488_2492 checked2492_2496 i hl hh
private theorem checked2480_2496 (i : Nat) (hl : 2480 ≤ i) (hh : i < 2496) :
    checkRoot i = true :=
  replay_split checked2480_2488 checked2488_2496 i hl hh
private theorem checked2464_2496 (i : Nat) (hl : 2464 ≤ i) (hh : i < 2496) :
    checkRoot i = true :=
  replay_split checked2464_2480 checked2480_2496 i hl hh
private theorem checked2432_2496 (i : Nat) (hl : 2432 ≤ i) (hh : i < 2496) :
    checkRoot i = true :=
  replay_split checked2432_2464 checked2464_2496 i hl hh
private theorem checked2496_2500 (i : Nat) (hl : 2496 ≤ i) (hh : i < 2500) :
    checkRoot i = true :=
  checkBlock_sound (start := 2496) (count := 4) rfl i hl hh
private theorem checked2500_2504 (i : Nat) (hl : 2500 ≤ i) (hh : i < 2504) :
    checkRoot i = true :=
  checkBlock_sound (start := 2500) (count := 4) rfl i hl hh
private theorem checked2496_2504 (i : Nat) (hl : 2496 ≤ i) (hh : i < 2504) :
    checkRoot i = true :=
  replay_split checked2496_2500 checked2500_2504 i hl hh
private theorem checked2504_2508 (i : Nat) (hl : 2504 ≤ i) (hh : i < 2508) :
    checkRoot i = true :=
  checkBlock_sound (start := 2504) (count := 4) rfl i hl hh
private theorem checked2508_2512 (i : Nat) (hl : 2508 ≤ i) (hh : i < 2512) :
    checkRoot i = true :=
  checkBlock_sound (start := 2508) (count := 4) rfl i hl hh
private theorem checked2504_2512 (i : Nat) (hl : 2504 ≤ i) (hh : i < 2512) :
    checkRoot i = true :=
  replay_split checked2504_2508 checked2508_2512 i hl hh
private theorem checked2496_2512 (i : Nat) (hl : 2496 ≤ i) (hh : i < 2512) :
    checkRoot i = true :=
  replay_split checked2496_2504 checked2504_2512 i hl hh
private theorem checked2512_2516 (i : Nat) (hl : 2512 ≤ i) (hh : i < 2516) :
    checkRoot i = true :=
  checkBlock_sound (start := 2512) (count := 4) rfl i hl hh
private theorem checked2516_2520 (i : Nat) (hl : 2516 ≤ i) (hh : i < 2520) :
    checkRoot i = true :=
  checkBlock_sound (start := 2516) (count := 4) rfl i hl hh
private theorem checked2512_2520 (i : Nat) (hl : 2512 ≤ i) (hh : i < 2520) :
    checkRoot i = true :=
  replay_split checked2512_2516 checked2516_2520 i hl hh
private theorem checked2520_2524 (i : Nat) (hl : 2520 ≤ i) (hh : i < 2524) :
    checkRoot i = true :=
  checkBlock_sound (start := 2520) (count := 4) rfl i hl hh
private theorem checked2524_2528 (i : Nat) (hl : 2524 ≤ i) (hh : i < 2528) :
    checkRoot i = true :=
  checkBlock_sound (start := 2524) (count := 4) rfl i hl hh
private theorem checked2520_2528 (i : Nat) (hl : 2520 ≤ i) (hh : i < 2528) :
    checkRoot i = true :=
  replay_split checked2520_2524 checked2524_2528 i hl hh
private theorem checked2512_2528 (i : Nat) (hl : 2512 ≤ i) (hh : i < 2528) :
    checkRoot i = true :=
  replay_split checked2512_2520 checked2520_2528 i hl hh
private theorem checked2496_2528 (i : Nat) (hl : 2496 ≤ i) (hh : i < 2528) :
    checkRoot i = true :=
  replay_split checked2496_2512 checked2512_2528 i hl hh
private theorem checked2528_2532 (i : Nat) (hl : 2528 ≤ i) (hh : i < 2532) :
    checkRoot i = true :=
  checkBlock_sound (start := 2528) (count := 4) rfl i hl hh
private theorem checked2532_2536 (i : Nat) (hl : 2532 ≤ i) (hh : i < 2536) :
    checkRoot i = true :=
  checkBlock_sound (start := 2532) (count := 4) rfl i hl hh
private theorem checked2528_2536 (i : Nat) (hl : 2528 ≤ i) (hh : i < 2536) :
    checkRoot i = true :=
  replay_split checked2528_2532 checked2532_2536 i hl hh
private theorem checked2536_2540 (i : Nat) (hl : 2536 ≤ i) (hh : i < 2540) :
    checkRoot i = true :=
  checkBlock_sound (start := 2536) (count := 4) rfl i hl hh
private theorem checked2540_2544 (i : Nat) (hl : 2540 ≤ i) (hh : i < 2544) :
    checkRoot i = true :=
  checkBlock_sound (start := 2540) (count := 4) rfl i hl hh
private theorem checked2536_2544 (i : Nat) (hl : 2536 ≤ i) (hh : i < 2544) :
    checkRoot i = true :=
  replay_split checked2536_2540 checked2540_2544 i hl hh
private theorem checked2528_2544 (i : Nat) (hl : 2528 ≤ i) (hh : i < 2544) :
    checkRoot i = true :=
  replay_split checked2528_2536 checked2536_2544 i hl hh
private theorem checked2544_2548 (i : Nat) (hl : 2544 ≤ i) (hh : i < 2548) :
    checkRoot i = true :=
  checkBlock_sound (start := 2544) (count := 4) rfl i hl hh
private theorem checked2548_2552 (i : Nat) (hl : 2548 ≤ i) (hh : i < 2552) :
    checkRoot i = true :=
  checkBlock_sound (start := 2548) (count := 4) rfl i hl hh
private theorem checked2544_2552 (i : Nat) (hl : 2544 ≤ i) (hh : i < 2552) :
    checkRoot i = true :=
  replay_split checked2544_2548 checked2548_2552 i hl hh
private theorem checked2552_2556 (i : Nat) (hl : 2552 ≤ i) (hh : i < 2556) :
    checkRoot i = true :=
  checkBlock_sound (start := 2552) (count := 4) rfl i hl hh
private theorem checked2556_2560 (i : Nat) (hl : 2556 ≤ i) (hh : i < 2560) :
    checkRoot i = true :=
  checkBlock_sound (start := 2556) (count := 4) rfl i hl hh
private theorem checked2552_2560 (i : Nat) (hl : 2552 ≤ i) (hh : i < 2560) :
    checkRoot i = true :=
  replay_split checked2552_2556 checked2556_2560 i hl hh
private theorem checked2544_2560 (i : Nat) (hl : 2544 ≤ i) (hh : i < 2560) :
    checkRoot i = true :=
  replay_split checked2544_2552 checked2552_2560 i hl hh
private theorem checked2528_2560 (i : Nat) (hl : 2528 ≤ i) (hh : i < 2560) :
    checkRoot i = true :=
  replay_split checked2528_2544 checked2544_2560 i hl hh
private theorem checked2496_2560 (i : Nat) (hl : 2496 ≤ i) (hh : i < 2560) :
    checkRoot i = true :=
  replay_split checked2496_2528 checked2528_2560 i hl hh
private theorem checked2432_2560 (i : Nat) (hl : 2432 ≤ i) (hh : i < 2560) :
    checkRoot i = true :=
  replay_split checked2432_2496 checked2496_2560 i hl hh

theorem covered (i : Nat) (hl : 2432 ≤ i)
    (hh : i < 2560) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns_checked (YoshidaTen.catalog_bound i) (checked2432_2560 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots2432
