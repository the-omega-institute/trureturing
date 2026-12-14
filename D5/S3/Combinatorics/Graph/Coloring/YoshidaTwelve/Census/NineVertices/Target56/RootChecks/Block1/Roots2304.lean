/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block1/Roots2304
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block1/Roots2304.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots2304

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 5377), (1, leaf 5378)],
  branch [(0, leaf 5368), (1, leaf 5369)],
  branch [(0, leaf 5383), (1, leaf 5240)],
  branch [(0, leaf 5381), (1, leaf 5382)],
  branch [(0, leaf 5759), (1, leaf 5374), (2, leaf 5760), (3, leaf 5375)],
  branch [(0, leaf 5362), (1, leaf 5376)],
  branch [(0, leaf 5377), (1, leaf 5378)],
  branch [(0, leaf 5384), (128, leaf 5385), (129, leaf 5386), (131, leaf 5761)],
  branch [(0, leaf 5762), (1, leaf 5763), (3, leaf 5764), (7, leaf 5414), (15, leaf 5392)],
  branch [(0, leaf 5415), (1, leaf 5416)],
  branch [(0, leaf 5417), (1, leaf 5418)],
  branch [(0, leaf 5425), (1, leaf 5426)],
  branch [(0, leaf 5409), (1, leaf 5410)],
  branch [(0, leaf 5521), (1, leaf 5763), (3, leaf 5764), (7, leaf 5428), (15, leaf 5392)],
  branch [(0, leaf 5415), (1, leaf 5416)],
  branch [(0, leaf 5417), (1, leaf 5418)],
  branch [(0, leaf 5762), (1, leaf 5429), (3, leaf 5765), (7, leaf 5431), (15, leaf 5392)],
  branch [(0, leaf 5415), (1, leaf 5416)],
  branch [(0, leaf 5417), (1, leaf 5418)],
  branch [(0, leaf 5482), (1, leaf 5766), (3, leaf 5767), (7, leaf 5768), (15, leaf 5397)],
  branch [(0, leaf 5769), (1, leaf 5770), (2, leaf 5423), (3, leaf 5771), (7, leaf 5424), (15, leaf
    5402)],
  branch [(0, leaf 5432), (1, leaf 5433)],
  branch [(0, leaf 5425), (1, leaf 5426)],
  branch [(0, leaf 5409), (1, leaf 5410)],
  branch [(0, leaf 5525), (1, leaf 5429), (2, leaf 5435), (3, leaf 5765), (7, leaf 5436), (23, leaf 5437),
    (55, leaf 5438), (119, leaf 5772), (247, branch [(0, leaf 2886), (1, leaf 2887)]), (255, leaf 5392)],
  branch [(0, leaf 5415), (1, leaf 5416)],
  branch [(0, leaf 5417), (1, leaf 5418)],
  branch [(0, leaf 5440), (128, branch [(0, leaf 2888), (1, leaf 2889)]), (129, leaf 5441), (130, leaf
    5442), (131, leaf 5443), (132, leaf 5444), (135, leaf 5773), (136, leaf 5446), (144, leaf 5447), (160,
    leaf 5448), (192, leaf 5449)],
  branch [(0, leaf 5457), (1, leaf 5458)],
  branch [(0, leaf 5459), (1, leaf 5460)],
  branch [(0, leaf 5450), (1, leaf 5451)],
  branch [(0, leaf 5462), (1, leaf 5463)],
  branch [(0, leaf 5457), (1, leaf 5458)],
  branch [(0, leaf 5459), (1, leaf 5460)],
  branch [(0, leaf 5450), (1, leaf 5451)],
  branch [(0, leaf 5457), (1, leaf 5458)],
  branch [(0, leaf 5459), (1, leaf 5460)],
  branch [(0, leaf 5450), (1, leaf 5451)],
  branch [(0, leaf 5459), (1, leaf 5460)],
  branch [(0, leaf 5450), (1, leaf 5451)],
  branch [(0, leaf 5454), (1, leaf 5774), (3, leaf 5456)],
  branch [(0, leaf 5464), (1, leaf 5775)],
  branch [(0, leaf 5462), (1, leaf 5463)],
  branch [(0, leaf 5457), (1, leaf 5458)],
  branch [(0, leaf 5459), (1, leaf 5460)],
  branch [(0, leaf 5450), (1, leaf 5451)],
  branch [(0, leaf 5466), (128, leaf 5467), (129, leaf 5468), (131, leaf 5469), (135, leaf 5776)],
  branch [(0, leaf 5777), (1, leaf 5778)],
  branch [(0, leaf 5777), (1, leaf 5778)],
  branch [(0, leaf 5779), (64, leaf 5780), (65, leaf 5781), (67, leaf 5782), (71, leaf 5783)],
  branch [(0, leaf 5784), (1, leaf 5781), (3, leaf 5782), (7, leaf 5783), (128, leaf 5785), (130, leaf
    5786)],
  branch [(0, leaf 5787), (1, leaf 5788)],
  branch [(0, leaf 5680), (1, leaf 5789), (3, leaf 5790)],
  branch [(0, leaf 5791), (1, leaf 5792)],
  branch [(0, leaf 5793), (1, leaf 5794)],
  branch [(0, leaf 5680), (1, leaf 5795)],
  branch [(0, leaf 5680), (1, leaf 5681)],
  branch [(0, leaf 5796), (1, leaf 5788), (2, leaf 5797)],
  branch [(0, leaf 5798), (64, leaf 5799), (65, leaf 5800), (67, leaf 5801)],
  branch [(0, leaf 5802), (1, leaf 5792), (2, leaf 5803)],
  branch [(0, leaf 5804), (1, leaf 5794), (2, leaf 5805)],
  branch [(0, leaf 5806), (1, leaf 5795), (2, leaf 5807)],
  branch [(0, leaf 5808), (1, leaf 5809), (3, leaf 5810), (128, leaf 5811), (130, leaf 5812)],
  branch [(0, leaf 5813), (1, leaf 5814)],
  branch [(0, leaf 5815), (1, leaf 5816), (2, leaf 5817), (3, leaf 5818), (7, leaf 5819), (15, leaf
    5820)],
  branch [(0, leaf 5299), (1, leaf 5703)],
  branch [(0, leaf 5821), (1, leaf 5814), (2, leaf 5822)],
  branch [(0, leaf 5823), (4, leaf 5824), (64, leaf 5825), (68, leaf 5826), (192, branch [(0, leaf 2901),
    (1, leaf 2902)]), (193, branch [(0, leaf 2903), (1, leaf 2904)]), (194, branch [(0, leaf 2905), (1,
    leaf 2906)]), (195, branch [(0, leaf 2907), (1, leaf 2908)]), (196, branch [(0, leaf 2901), (1, leaf
    2909)]), (197, branch [(0, leaf 2903), (1, leaf 2910)]), (198, branch [(0, leaf 2911), (1, leaf
    2906)]), (199, branch [(0, leaf 2912), (1, leaf 2908)]), (200, leaf 5827), (201, leaf 5828), (208,
    branch [(0, leaf 2901), (1, leaf 2913)]), (209, branch [(0, leaf 2903), (1, leaf 2914)]), (210, branch
    [(0, leaf 2905), (1, leaf 2906)]), (211, branch [(0, leaf 2907), (1, leaf 2908)]), (212, branch [(0,
    leaf 2901), (1, leaf 2909)]), (213, branch [(0, leaf 2903), (1, leaf 2910)]), (214, branch [(0, leaf
    2911), (1, leaf 2906)]), (215, branch [(0, leaf 2915), (1, leaf 2908)]), (224, branch [(0, leaf 2901),
    (1, leaf 2916)]), (225, branch [(0, leaf 2903), (1, leaf 2917)]), (226, branch [(0, leaf 2905), (1,
    leaf 2906)]), (227, branch [(0, leaf 2907), (1, leaf 2908)]), (228, branch [(0, leaf 2901), (1, leaf
    2909)]), (229, branch [(0, leaf 2903), (1, leaf 2910)]), (230, branch [(0, leaf 2911), (1, leaf
    2906)]), (231, branch [(0, leaf 2912), (1, leaf 2908)]), (240, branch [(0, leaf 2901), (1, leaf
    2913)]), (241, branch [(0, leaf 2903), (1, leaf 2914)]), (242, branch [(0, leaf 2905), (1, leaf
    2906)]), (243, branch [(0, leaf 2907), (1, leaf 2908)]), (244, branch [(0, leaf 2901), (1, leaf
    2909)]), (245, branch [(0, leaf 2903), (1, leaf 2910)]), (246, branch [(0, leaf 2911), (1, leaf
    2906)]), (247, branch [(0, leaf 2918), (64, leaf 2919)])],
  branch [(0, leaf 5829), (1, leaf 5830), (3, leaf 5831), (7, leaf 5714), (128, branch [(0, leaf 2920),
    (1, leaf 2921)]), (130, leaf 5832), (132, leaf 5833), (136, leaf 5834), (144, leaf 5835), (160, leaf
    5836), (192, leaf 5837)],
  branch [(0, leaf 5838), (1, leaf 5839)],
  branch [(0, leaf 5840), (1, leaf 5841)],
  branch [(0, leaf 5351), (1, leaf 5729)],
  branch [(0, leaf 5842), (1, leaf 5843)],
  branch [(0, leaf 5351), (1, leaf 5729)],
  branch [(0, leaf 5844), (1, leaf 5839), (2, leaf 5845)],
  branch [(0, leaf 5846), (1, leaf 5841), (2, leaf 5847)],
  branch [(0, leaf 5848), (64, leaf 5849), (65, leaf 5850), (67, leaf 5851), (75, leaf 5852)],
  branch [(0, leaf 5853), (1, leaf 5843), (2, leaf 5854)],
  branch [(0, leaf 5855), (1, leaf 5856), (3, leaf 5857), (11, leaf 5858), (128, leaf 5859), (130, leaf
    5860)],
  branch [(0, leaf 5861), (1, leaf 5862), (2, leaf 5863)],
  branch [(0, branch [(0, leaf 2922), (1, leaf 2923)]), (1, leaf 5864), (2, leaf 5865), (4, leaf 5866),
    (8, leaf 5867), (16, leaf 5868), (32, leaf 5869), (64, leaf 5870), (65, leaf 5871), (128, leaf 5872),
    (192, leaf 5873), (193, leaf 5874)],
  branch [(0, leaf 5875), (1, leaf 5876), (3, leaf 5877), (7, leaf 5878), (15, leaf 5879)],
  branch [(0, leaf 5880), (1, leaf 5881)],
  branch [(0, leaf 5882), (1, leaf 5883), (3, leaf 5884), (7, leaf 5885), (15, leaf 5886)],
  branch [(0, leaf 5887), (1, leaf 5888), (3, leaf 5889)],
  branch [(0, leaf 5887), (1, leaf 5888), (3, leaf 5890), (7, leaf 5891), (15, leaf 5892)],
  branch [(0, leaf 5882), (1, leaf 5883), (3, leaf 5884), (7, leaf 5885), (15, leaf 5886)],
  branch [(0, leaf 5875), (1, leaf 5876), (3, leaf 5877), (7, leaf 5878), (15, leaf 5879)],
  branch [(0, leaf 5887), (1, leaf 5888), (3, leaf 5889)],
  branch [(0, leaf 5893), (1, leaf 5881)],
  branch [(0, leaf 5887), (1, leaf 5888), (3, leaf 5890), (7, leaf 5891), (15, leaf 5892)],
  branch [(0, leaf 5894), (1, leaf 5895)],
  branch [(0, leaf 5896), (1, leaf 5897), (3, leaf 5898), (7, leaf 5899), (15, leaf 5900)],
  branch [(0, leaf 5901), (1, leaf 5902)],
  branch [(0, leaf 5882), (1, leaf 5883), (3, leaf 5884), (7, leaf 5885), (15, leaf 5886)],
  branch [(0, leaf 5887), (1, leaf 5888), (3, leaf 5889)],
  branch [(0, leaf 5903), (1, leaf 5904), (3, leaf 5905), (7, leaf 5906), (15, leaf 5900)],
  branch [(0, leaf 5907), (1, leaf 5902)],
  branch [(0, leaf 5880), (1, leaf 5881)],
  branch [(0, leaf 5882), (1, leaf 5883), (3, leaf 5884), (7, leaf 5885), (15, leaf 5886)],
  branch [(0, leaf 5887), (1, leaf 5888), (3, leaf 5889)],
  branch [(0, leaf 5887), (1, leaf 5888), (3, leaf 5890), (7, leaf 5891), (15, leaf 5892)],
  branch [(0, leaf 5908), (1, leaf 5909)],
  branch [(0, leaf 5910), (1, leaf 5911), (3, leaf 5912), (7, leaf 5913), (15, leaf 5900)],
  branch [(0, leaf 5914), (1, leaf 5902)],
  branch [(0, leaf 5894), (1, leaf 5895)],
  branch [(0, leaf 5896), (1, leaf 5897), (3, leaf 5898), (7, leaf 5899), (15, leaf 5900)],
  branch [(0, leaf 5901), (1, leaf 5902)],
  branch [(0, leaf 5882), (1, leaf 5883), (3, leaf 5884), (7, leaf 5885), (15, leaf 5886)],
  branch [(0, leaf 5887), (1, leaf 5888), (3, leaf 5889)],
  branch [(0, leaf 5915), (1, leaf 5916), (2, leaf 5917)],
  branch [(0, leaf 5918), (1, leaf 5909), (2, leaf 5919)],
  branch [(0, leaf 5920), (1, leaf 5921), (2, leaf 5922), (3, leaf 5923), (7, leaf 5924), (23, leaf 5925),
    (55, leaf 5926), (119, leaf 5927), (247, branch [(0, leaf 2924), (1, leaf 2925)]), (255, leaf 5900)],
  branch [(0, leaf 5928), (1, leaf 5902), (2, leaf 5929)],
  branch [(0, leaf 5930), (1, leaf 5931), (3, leaf 5932), (7, leaf 5933), (15, leaf 5934), (31, leaf
    5935), (63, leaf 5936), (127, leaf 5937), (128, branch [(0, leaf 2926), (1, leaf 2927)]), (130, leaf
    5938), (132, leaf 5939), (136, leaf 5940), (144, leaf 5941), (160, leaf 5942), (192, branch [(0, leaf
    2926), (1, leaf 2927)]), (255, leaf 5943)],
  branch [(0, leaf 5944), (1, leaf 5945)],
  branch [(0, leaf 5946), (1, leaf 5883), (3, leaf 5884), (7, leaf 5947)],
  branch [(0, leaf 5948), (1, leaf 5888), (3, leaf 5890), (7, leaf 5949)],
  branch [(0, leaf 5950), (1, leaf 5951)],
  branch [(0, leaf 5952), (1, leaf 5953)],
  branch [(0, leaf 5946), (1, leaf 5883), (3, leaf 5884), (7, leaf 5947)],
  branch [(0, leaf 5954), (1, leaf 5953)],
  branch [(0, leaf 5944), (1, leaf 5945)],
  branch [(0, leaf 5946), (1, leaf 5883), (3, leaf 5884), (7, leaf 5947)],
  branch [(0, leaf 5948), (1, leaf 5888), (3, leaf 5890), (7, leaf 5949)],
  branch [(0, leaf 5955), (1, leaf 5956)],
  branch [(0, leaf 5957), (1, leaf 5953)],
  branch [(0, leaf 5958), (1, leaf 5951), (2, leaf 5959)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 4 8 (catalog8 i) (roots.getD (i - 2304) (leaf 0))

private theorem checked2304_2308 (i : Nat) (hl : 2304 ≤ i) (hh : i < 2308) :
    checkRoot i = true :=
  checkBlock_sound (start := 2304) (count := 4) rfl i hl hh
private theorem checked2308_2312 (i : Nat) (hl : 2308 ≤ i) (hh : i < 2312) :
    checkRoot i = true :=
  checkBlock_sound (start := 2308) (count := 4) rfl i hl hh
private theorem checked2304_2312 (i : Nat) (hl : 2304 ≤ i) (hh : i < 2312) :
    checkRoot i = true :=
  replay_split checked2304_2308 checked2308_2312 i hl hh
private theorem checked2312_2316 (i : Nat) (hl : 2312 ≤ i) (hh : i < 2316) :
    checkRoot i = true :=
  checkBlock_sound (start := 2312) (count := 4) rfl i hl hh
private theorem checked2316_2320 (i : Nat) (hl : 2316 ≤ i) (hh : i < 2320) :
    checkRoot i = true :=
  checkBlock_sound (start := 2316) (count := 4) rfl i hl hh
private theorem checked2312_2320 (i : Nat) (hl : 2312 ≤ i) (hh : i < 2320) :
    checkRoot i = true :=
  replay_split checked2312_2316 checked2316_2320 i hl hh
private theorem checked2304_2320 (i : Nat) (hl : 2304 ≤ i) (hh : i < 2320) :
    checkRoot i = true :=
  replay_split checked2304_2312 checked2312_2320 i hl hh
private theorem checked2320_2324 (i : Nat) (hl : 2320 ≤ i) (hh : i < 2324) :
    checkRoot i = true :=
  checkBlock_sound (start := 2320) (count := 4) rfl i hl hh
private theorem checked2324_2328 (i : Nat) (hl : 2324 ≤ i) (hh : i < 2328) :
    checkRoot i = true :=
  checkBlock_sound (start := 2324) (count := 4) rfl i hl hh
private theorem checked2320_2328 (i : Nat) (hl : 2320 ≤ i) (hh : i < 2328) :
    checkRoot i = true :=
  replay_split checked2320_2324 checked2324_2328 i hl hh
private theorem checked2328_2332 (i : Nat) (hl : 2328 ≤ i) (hh : i < 2332) :
    checkRoot i = true :=
  checkBlock_sound (start := 2328) (count := 4) rfl i hl hh
private theorem checked2332_2336 (i : Nat) (hl : 2332 ≤ i) (hh : i < 2336) :
    checkRoot i = true :=
  checkBlock_sound (start := 2332) (count := 4) rfl i hl hh
private theorem checked2328_2336 (i : Nat) (hl : 2328 ≤ i) (hh : i < 2336) :
    checkRoot i = true :=
  replay_split checked2328_2332 checked2332_2336 i hl hh
private theorem checked2320_2336 (i : Nat) (hl : 2320 ≤ i) (hh : i < 2336) :
    checkRoot i = true :=
  replay_split checked2320_2328 checked2328_2336 i hl hh
private theorem checked2304_2336 (i : Nat) (hl : 2304 ≤ i) (hh : i < 2336) :
    checkRoot i = true :=
  replay_split checked2304_2320 checked2320_2336 i hl hh
private theorem checked2336_2340 (i : Nat) (hl : 2336 ≤ i) (hh : i < 2340) :
    checkRoot i = true :=
  checkBlock_sound (start := 2336) (count := 4) rfl i hl hh
private theorem checked2340_2344 (i : Nat) (hl : 2340 ≤ i) (hh : i < 2344) :
    checkRoot i = true :=
  checkBlock_sound (start := 2340) (count := 4) rfl i hl hh
private theorem checked2336_2344 (i : Nat) (hl : 2336 ≤ i) (hh : i < 2344) :
    checkRoot i = true :=
  replay_split checked2336_2340 checked2340_2344 i hl hh
private theorem checked2344_2348 (i : Nat) (hl : 2344 ≤ i) (hh : i < 2348) :
    checkRoot i = true :=
  checkBlock_sound (start := 2344) (count := 4) rfl i hl hh
private theorem checked2348_2352 (i : Nat) (hl : 2348 ≤ i) (hh : i < 2352) :
    checkRoot i = true :=
  checkBlock_sound (start := 2348) (count := 4) rfl i hl hh
private theorem checked2344_2352 (i : Nat) (hl : 2344 ≤ i) (hh : i < 2352) :
    checkRoot i = true :=
  replay_split checked2344_2348 checked2348_2352 i hl hh
private theorem checked2336_2352 (i : Nat) (hl : 2336 ≤ i) (hh : i < 2352) :
    checkRoot i = true :=
  replay_split checked2336_2344 checked2344_2352 i hl hh
private theorem checked2352_2356 (i : Nat) (hl : 2352 ≤ i) (hh : i < 2356) :
    checkRoot i = true :=
  checkBlock_sound (start := 2352) (count := 4) rfl i hl hh
private theorem checked2356_2360 (i : Nat) (hl : 2356 ≤ i) (hh : i < 2360) :
    checkRoot i = true :=
  checkBlock_sound (start := 2356) (count := 4) rfl i hl hh
private theorem checked2352_2360 (i : Nat) (hl : 2352 ≤ i) (hh : i < 2360) :
    checkRoot i = true :=
  replay_split checked2352_2356 checked2356_2360 i hl hh
private theorem checked2360_2364 (i : Nat) (hl : 2360 ≤ i) (hh : i < 2364) :
    checkRoot i = true :=
  checkBlock_sound (start := 2360) (count := 4) rfl i hl hh
private theorem checked2364_2368 (i : Nat) (hl : 2364 ≤ i) (hh : i < 2368) :
    checkRoot i = true :=
  checkBlock_sound (start := 2364) (count := 4) rfl i hl hh
private theorem checked2360_2368 (i : Nat) (hl : 2360 ≤ i) (hh : i < 2368) :
    checkRoot i = true :=
  replay_split checked2360_2364 checked2364_2368 i hl hh
private theorem checked2352_2368 (i : Nat) (hl : 2352 ≤ i) (hh : i < 2368) :
    checkRoot i = true :=
  replay_split checked2352_2360 checked2360_2368 i hl hh
private theorem checked2336_2368 (i : Nat) (hl : 2336 ≤ i) (hh : i < 2368) :
    checkRoot i = true :=
  replay_split checked2336_2352 checked2352_2368 i hl hh
private theorem checked2304_2368 (i : Nat) (hl : 2304 ≤ i) (hh : i < 2368) :
    checkRoot i = true :=
  replay_split checked2304_2336 checked2336_2368 i hl hh
private theorem checked2368_2372 (i : Nat) (hl : 2368 ≤ i) (hh : i < 2372) :
    checkRoot i = true :=
  checkBlock_sound (start := 2368) (count := 4) rfl i hl hh
private theorem checked2372_2376 (i : Nat) (hl : 2372 ≤ i) (hh : i < 2376) :
    checkRoot i = true :=
  checkBlock_sound (start := 2372) (count := 4) rfl i hl hh
private theorem checked2368_2376 (i : Nat) (hl : 2368 ≤ i) (hh : i < 2376) :
    checkRoot i = true :=
  replay_split checked2368_2372 checked2372_2376 i hl hh
private theorem checked2376_2380 (i : Nat) (hl : 2376 ≤ i) (hh : i < 2380) :
    checkRoot i = true :=
  checkBlock_sound (start := 2376) (count := 4) rfl i hl hh
private theorem checked2380_2384 (i : Nat) (hl : 2380 ≤ i) (hh : i < 2384) :
    checkRoot i = true :=
  checkBlock_sound (start := 2380) (count := 4) rfl i hl hh
private theorem checked2376_2384 (i : Nat) (hl : 2376 ≤ i) (hh : i < 2384) :
    checkRoot i = true :=
  replay_split checked2376_2380 checked2380_2384 i hl hh
private theorem checked2368_2384 (i : Nat) (hl : 2368 ≤ i) (hh : i < 2384) :
    checkRoot i = true :=
  replay_split checked2368_2376 checked2376_2384 i hl hh
private theorem checked2384_2388 (i : Nat) (hl : 2384 ≤ i) (hh : i < 2388) :
    checkRoot i = true :=
  checkBlock_sound (start := 2384) (count := 4) rfl i hl hh
private theorem checked2388_2392 (i : Nat) (hl : 2388 ≤ i) (hh : i < 2392) :
    checkRoot i = true :=
  checkBlock_sound (start := 2388) (count := 4) rfl i hl hh
private theorem checked2384_2392 (i : Nat) (hl : 2384 ≤ i) (hh : i < 2392) :
    checkRoot i = true :=
  replay_split checked2384_2388 checked2388_2392 i hl hh
private theorem checked2392_2396 (i : Nat) (hl : 2392 ≤ i) (hh : i < 2396) :
    checkRoot i = true :=
  checkBlock_sound (start := 2392) (count := 4) rfl i hl hh
private theorem checked2396_2400 (i : Nat) (hl : 2396 ≤ i) (hh : i < 2400) :
    checkRoot i = true :=
  checkBlock_sound (start := 2396) (count := 4) rfl i hl hh
private theorem checked2392_2400 (i : Nat) (hl : 2392 ≤ i) (hh : i < 2400) :
    checkRoot i = true :=
  replay_split checked2392_2396 checked2396_2400 i hl hh
private theorem checked2384_2400 (i : Nat) (hl : 2384 ≤ i) (hh : i < 2400) :
    checkRoot i = true :=
  replay_split checked2384_2392 checked2392_2400 i hl hh
private theorem checked2368_2400 (i : Nat) (hl : 2368 ≤ i) (hh : i < 2400) :
    checkRoot i = true :=
  replay_split checked2368_2384 checked2384_2400 i hl hh
private theorem checked2400_2404 (i : Nat) (hl : 2400 ≤ i) (hh : i < 2404) :
    checkRoot i = true :=
  checkBlock_sound (start := 2400) (count := 4) rfl i hl hh
private theorem checked2404_2408 (i : Nat) (hl : 2404 ≤ i) (hh : i < 2408) :
    checkRoot i = true :=
  checkBlock_sound (start := 2404) (count := 4) rfl i hl hh
private theorem checked2400_2408 (i : Nat) (hl : 2400 ≤ i) (hh : i < 2408) :
    checkRoot i = true :=
  replay_split checked2400_2404 checked2404_2408 i hl hh
private theorem checked2408_2412 (i : Nat) (hl : 2408 ≤ i) (hh : i < 2412) :
    checkRoot i = true :=
  checkBlock_sound (start := 2408) (count := 4) rfl i hl hh
private theorem checked2412_2416 (i : Nat) (hl : 2412 ≤ i) (hh : i < 2416) :
    checkRoot i = true :=
  checkBlock_sound (start := 2412) (count := 4) rfl i hl hh
private theorem checked2408_2416 (i : Nat) (hl : 2408 ≤ i) (hh : i < 2416) :
    checkRoot i = true :=
  replay_split checked2408_2412 checked2412_2416 i hl hh
private theorem checked2400_2416 (i : Nat) (hl : 2400 ≤ i) (hh : i < 2416) :
    checkRoot i = true :=
  replay_split checked2400_2408 checked2408_2416 i hl hh
private theorem checked2416_2420 (i : Nat) (hl : 2416 ≤ i) (hh : i < 2420) :
    checkRoot i = true :=
  checkBlock_sound (start := 2416) (count := 4) rfl i hl hh
private theorem checked2420_2424 (i : Nat) (hl : 2420 ≤ i) (hh : i < 2424) :
    checkRoot i = true :=
  checkBlock_sound (start := 2420) (count := 4) rfl i hl hh
private theorem checked2416_2424 (i : Nat) (hl : 2416 ≤ i) (hh : i < 2424) :
    checkRoot i = true :=
  replay_split checked2416_2420 checked2420_2424 i hl hh
private theorem checked2424_2428 (i : Nat) (hl : 2424 ≤ i) (hh : i < 2428) :
    checkRoot i = true :=
  checkBlock_sound (start := 2424) (count := 4) rfl i hl hh
private theorem checked2428_2432 (i : Nat) (hl : 2428 ≤ i) (hh : i < 2432) :
    checkRoot i = true :=
  checkBlock_sound (start := 2428) (count := 4) rfl i hl hh
private theorem checked2424_2432 (i : Nat) (hl : 2424 ≤ i) (hh : i < 2432) :
    checkRoot i = true :=
  replay_split checked2424_2428 checked2428_2432 i hl hh
private theorem checked2416_2432 (i : Nat) (hl : 2416 ≤ i) (hh : i < 2432) :
    checkRoot i = true :=
  replay_split checked2416_2424 checked2424_2432 i hl hh
private theorem checked2400_2432 (i : Nat) (hl : 2400 ≤ i) (hh : i < 2432) :
    checkRoot i = true :=
  replay_split checked2400_2416 checked2416_2432 i hl hh
private theorem checked2368_2432 (i : Nat) (hl : 2368 ≤ i) (hh : i < 2432) :
    checkRoot i = true :=
  replay_split checked2368_2400 checked2400_2432 i hl hh
private theorem checked2304_2432 (i : Nat) (hl : 2304 ≤ i) (hh : i < 2432) :
    checkRoot i = true :=
  replay_split checked2304_2368 checked2368_2432 i hl hh

theorem covered (i : Nat) (hl : 2304 ≤ i)
    (hh : i < 2432) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns_checked (YoshidaTen.catalog_bound i) (checked2304_2432 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots2304
