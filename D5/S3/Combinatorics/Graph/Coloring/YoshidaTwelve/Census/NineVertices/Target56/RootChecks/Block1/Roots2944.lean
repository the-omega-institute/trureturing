/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block1/Roots2944
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block1/Roots2944.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots2944

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 6632), (1, leaf 6530), (3, leaf 6531)],
  branch [(0, leaf 6631), (1, leaf 6532)],
  branch [(0, leaf 6533), (1, leaf 6534)],
  branch [(0, leaf 6538), (2, leaf 6539)],
  branch [(0, leaf 6554), (128, leaf 6555), (129, leaf 6556), (131, leaf 6635)],
  branch [(0, leaf 6571), (1, leaf 6636)],
  branch [(0, leaf 6572), (1, leaf 6637), (3, leaf 6638)],
  branch [(0, leaf 6639), (1, leaf 6636)],
  branch [(0, leaf 6639), (1, leaf 6564), (3, leaf 6565)],
  branch [(0, leaf 6640), (1, leaf 6636)],
  branch [(0, leaf 6572), (1, leaf 6636)],
  branch [(0, leaf 6639), (1, leaf 6636)],
  branch [(0, leaf 6593), (1, leaf 6594)],
  branch [(0, leaf 6641), (1, leaf 6576)],
  branch [(0, leaf 6577), (1, leaf 6578)],
  branch [(0, leaf 6579), (1, leaf 6580)],
  branch [(0, leaf 6641), (1, leaf 6576)],
  branch [(0, leaf 6577), (1, leaf 6578)],
  branch [(0, leaf 6579), (1, leaf 6580)],
  branch [(0, leaf 6583), (1, leaf 6584), (3, leaf 6642), (7, leaf 6586)],
  branch [(0, leaf 6579), (1, leaf 6580)],
  branch [(0, leaf 6595), (1, leaf 6596)],
  branch [(0, leaf 6593), (1, leaf 6594)],
  branch [(0, leaf 6641), (1, leaf 6576)],
  branch [(0, leaf 6577), (1, leaf 6578)],
  branch [(0, leaf 6579), (1, leaf 6580)],
  branch [(0, leaf 6597), (128, leaf 6598), (129, leaf 6599), (131, leaf 6600)],
  branch [(0, leaf 6643), (1, leaf 6644)],
  branch [(0, leaf 6643), (1, leaf 6644)],
  branch [(0, leaf 6645), (64, leaf 6646), (65, leaf 6647), (67, leaf 6648)],
  branch [(0, leaf 6649), (128, leaf 6650), (129, leaf 6647), (131, leaf 6648)],
  branch [(0, leaf 6651), (1, leaf 6604)],
  branch [(0, leaf 6613), (1, leaf 6604)],
  branch [(0, leaf 6651), (1, leaf 6604)],
  branch [(0, leaf 6639), (1, leaf 6604)],
  branch [(0, leaf 6652), (1, leaf 6653)],
  branch [(0, leaf 6552), (1, leaf 6626)],
  branch [(0, leaf 6652), (1, leaf 6653)],
  branch [(0, leaf 6654), (64, leaf 6655), (65, leaf 6656), (67, leaf 6657)],
  branch [(0, leaf 6658), (1, leaf 6659)],
  branch [(0, leaf 6660), (128, leaf 6661), (129, leaf 6662), (131, leaf 6630)],
  branch [(0, leaf 6663), (1, leaf 6664)],
  branch [(0, branch [(0, leaf 2954), (1, leaf 2955)]), (1, leaf 6665), (2, leaf 6666), (4, leaf 6667),
    (8, leaf 6668), (16, leaf 6669), (32, leaf 6670), (64, leaf 6671), (128, leaf 6672), (192, leaf
    6673)],
  branch [(0, leaf 4530), (1, leaf 6674), (3, leaf 4532), (7, leaf 6675), (15, leaf 6676)],
  branch [(0, leaf 6677), (1, leaf 6678)],
  branch [(0, leaf 4386), (1, leaf 6679)],
  branch [(0, leaf 4536), (1, leaf 4537), (3, leaf 6680), (7, leaf 4539), (15, leaf 6676)],
  branch [(0, leaf 4546), (1, leaf 6679)],
  branch [(0, leaf 4957), (1, leaf 6681), (3, leaf 6682), (7, leaf 4552), (15, leaf 6683)],
  branch [(0, leaf 6684), (1, leaf 4555), (2, leaf 6685), (3, leaf 6686), (7, leaf 6687), (15, leaf
    6688)],
  branch [(0, leaf 4559), (1, leaf 6689), (3, leaf 4935), (7, leaf 4562), (15, leaf 6690)],
  branch [(0, leaf 4938), (1, leaf 6679)],
  branch [(0, leaf 6691), (1, leaf 6679)],
  branch [(0, leaf 4536), (1, leaf 4537), (3, leaf 6680), (7, leaf 4539), (15, leaf 6676)],
  branch [(0, leaf 6692), (1, leaf 6693)],
  branch [(0, leaf 4957), (1, leaf 6694), (3, leaf 6682), (7, leaf 4552), (15, leaf 6683)],
  branch [(0, leaf 6695), (1, leaf 4555), (3, leaf 6696), (7, leaf 6687), (15, leaf 6688)],
  branch [(0, leaf 4559), (1, leaf 6697), (3, leaf 4935), (7, leaf 4562), (15, leaf 6690)],
  branch [(0, leaf 6698), (1, leaf 6678)],
  branch [(0, leaf 4938), (1, leaf 6679)],
  branch [(0, leaf 6691), (1, leaf 6679)],
  branch [(0, leaf 6699), (1, leaf 4555), (3, leaf 6700), (7, leaf 6701), (15, leaf 6688)],
  branch [(0, leaf 4559), (1, leaf 6702), (3, leaf 4935), (7, leaf 4562), (15, leaf 6690)],
  branch [(0, leaf 4938), (1, leaf 6679)],
  branch [(0, leaf 6691), (1, leaf 6679)],
  branch [(0, leaf 6698), (1, leaf 6703), (3, leaf 6704), (7, leaf 6705), (15, leaf 6688)],
  branch [(0, leaf 4938), (1, leaf 6706), (3, leaf 6707), (7, leaf 6708), (15, leaf 6690)],
  branch [(0, leaf 6691), (1, leaf 6709), (3, leaf 6710), (7, leaf 6711), (15, leaf 6712)],
  branch [(0, leaf 6691), (1, leaf 6679)],
  branch [(0, leaf 6713), (1, leaf 6714)],
  branch [(0, leaf 6715), (1, leaf 6716)],
  branch [(0, leaf 6717), (1, leaf 6674), (3, leaf 6718), (7, leaf 6719), (15, leaf 6676)],
  branch [(0, leaf 6692), (1, leaf 6693)],
  branch [(0, leaf 6677), (1, leaf 6678)],
  branch [(0, leaf 6720), (1, leaf 6679)],
  branch [(0, leaf 6715), (1, leaf 6716)],
  branch [(0, leaf 4530), (1, leaf 6674), (3, leaf 4532), (7, leaf 6675), (15, leaf 6676)],
  branch [(0, leaf 6692), (1, leaf 6693)],
  branch [(0, leaf 6677), (1, leaf 6678)],
  branch [(0, leaf 4386), (1, leaf 6679)],
  branch [(0, leaf 4536), (1, leaf 4537), (3, leaf 6680), (7, leaf 4539), (15, leaf 6676)],
  branch [(0, leaf 6692), (1, leaf 6693)],
  branch [(0, leaf 6677), (1, leaf 6678)],
  branch [(0, leaf 4546), (1, leaf 6679)],
  branch [(0, leaf 4957), (1, leaf 6694), (3, leaf 6682), (7, leaf 4552), (15, leaf 6683)],
  branch [(0, leaf 6684), (1, leaf 4555), (2, leaf 6685), (3, leaf 6696), (7, leaf 6687), (15, leaf
    6688)],
  branch [(0, leaf 4559), (1, leaf 6689), (3, leaf 4935), (7, leaf 4562), (15, leaf 6690)],
  branch [(0, leaf 6698), (1, leaf 6678)],
  branch [(0, leaf 4938), (1, leaf 6679)],
  branch [(0, leaf 6691), (1, leaf 6679)],
  branch [(0, leaf 4573), (1, leaf 6721)],
  branch [(0, leaf 6713), (1, leaf 6714)],
  branch [(0, leaf 6715), (1, leaf 6716)],
  branch [(0, leaf 6722), (1, leaf 6674), (2, leaf 6723), (3, leaf 6718), (7, leaf 6724), (23, leaf 6725),
    (55, leaf 6726), (119, leaf 6727), (247, branch [(0, leaf 2956), (1, leaf 2957)]), (255, leaf 6676)],
  branch [(0, leaf 6692), (1, leaf 6693)],
  branch [(0, leaf 6677), (1, leaf 6678)],
  branch [(0, leaf 6728), (2, leaf 6729)],
  branch [(0, leaf 6730), (128, branch [(0, leaf 2958), (1, leaf 2959)]), (129, leaf 6731), (130, leaf
    6732), (131, leaf 6733), (132, leaf 6734), (135, leaf 6735), (136, leaf 6736), (144, leaf 6737), (160,
    leaf 4591), (192, leaf 4592)],
  branch [(0, leaf 6738), (1, leaf 6739)],
  branch [(0, leaf 6740), (1, leaf 6741)],
  branch [(0, leaf 6742), (1, leaf 6743)],
  branch [(0, leaf 6744), (1, leaf 6739)],
  branch [(0, leaf 5067), (1, leaf 6745), (3, leaf 6746), (7, leaf 6747)],
  branch [(0, leaf 6742), (1, leaf 6743)],
  branch [(0, leaf 6748), (1, leaf 6739)],
  branch [(0, leaf 6749), (1, leaf 6739)],
  branch [(0, leaf 6740), (1, leaf 6741)],
  branch [(0, leaf 5067), (1, leaf 6750), (3, leaf 6746), (7, leaf 6747)],
  branch [(0, leaf 6742), (1, leaf 6743)],
  branch [(0, leaf 6749), (1, leaf 6739)],
  branch [(0, leaf 5067), (1, leaf 6751), (3, leaf 6746), (7, leaf 6747)],
  branch [(0, leaf 6742), (1, leaf 6743)],
  branch [(0, leaf 6748), (1, leaf 6739)],
  branch [(0, leaf 6749), (1, leaf 6739)],
  branch [(0, leaf 6752), (1, leaf 6753), (3, leaf 6754), (7, leaf 6755)],
  branch [(0, leaf 6756), (1, leaf 6757), (3, leaf 6758), (7, leaf 6759)],
  branch [(0, leaf 6749), (1, leaf 6739)],
  branch [(0, leaf 6760), (1, leaf 6761)],
  branch [(0, leaf 6762), (1, leaf 6763)],
  branch [(0, leaf 6740), (1, leaf 6741)],
  branch [(0, leaf 6742), (1, leaf 6743)],
  branch [(0, leaf 6764), (1, leaf 6739)],
  branch [(0, leaf 6762), (1, leaf 6763)],
  branch [(0, leaf 6740), (1, leaf 6741)],
  branch [(0, leaf 6742), (1, leaf 6743)],
  branch [(0, leaf 6738), (1, leaf 6739)],
  branch [(0, leaf 6740), (1, leaf 6741)],
  branch [(0, leaf 6742), (1, leaf 6743)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 4 8 (catalog8 i) (roots.getD (i - 2944) (leaf 0))

private theorem checked2944_2948 (i : Nat) (hl : 2944 ≤ i) (hh : i < 2948) :
    checkRoot i = true :=
  checkBlock_sound (start := 2944) (count := 4) rfl i hl hh
private theorem checked2948_2952 (i : Nat) (hl : 2948 ≤ i) (hh : i < 2952) :
    checkRoot i = true :=
  checkBlock_sound (start := 2948) (count := 4) rfl i hl hh
private theorem checked2944_2952 (i : Nat) (hl : 2944 ≤ i) (hh : i < 2952) :
    checkRoot i = true :=
  replay_split checked2944_2948 checked2948_2952 i hl hh
private theorem checked2952_2956 (i : Nat) (hl : 2952 ≤ i) (hh : i < 2956) :
    checkRoot i = true :=
  checkBlock_sound (start := 2952) (count := 4) rfl i hl hh
private theorem checked2956_2960 (i : Nat) (hl : 2956 ≤ i) (hh : i < 2960) :
    checkRoot i = true :=
  checkBlock_sound (start := 2956) (count := 4) rfl i hl hh
private theorem checked2952_2960 (i : Nat) (hl : 2952 ≤ i) (hh : i < 2960) :
    checkRoot i = true :=
  replay_split checked2952_2956 checked2956_2960 i hl hh
private theorem checked2944_2960 (i : Nat) (hl : 2944 ≤ i) (hh : i < 2960) :
    checkRoot i = true :=
  replay_split checked2944_2952 checked2952_2960 i hl hh
private theorem checked2960_2964 (i : Nat) (hl : 2960 ≤ i) (hh : i < 2964) :
    checkRoot i = true :=
  checkBlock_sound (start := 2960) (count := 4) rfl i hl hh
private theorem checked2964_2968 (i : Nat) (hl : 2964 ≤ i) (hh : i < 2968) :
    checkRoot i = true :=
  checkBlock_sound (start := 2964) (count := 4) rfl i hl hh
private theorem checked2960_2968 (i : Nat) (hl : 2960 ≤ i) (hh : i < 2968) :
    checkRoot i = true :=
  replay_split checked2960_2964 checked2964_2968 i hl hh
private theorem checked2968_2972 (i : Nat) (hl : 2968 ≤ i) (hh : i < 2972) :
    checkRoot i = true :=
  checkBlock_sound (start := 2968) (count := 4) rfl i hl hh
private theorem checked2972_2976 (i : Nat) (hl : 2972 ≤ i) (hh : i < 2976) :
    checkRoot i = true :=
  checkBlock_sound (start := 2972) (count := 4) rfl i hl hh
private theorem checked2968_2976 (i : Nat) (hl : 2968 ≤ i) (hh : i < 2976) :
    checkRoot i = true :=
  replay_split checked2968_2972 checked2972_2976 i hl hh
private theorem checked2960_2976 (i : Nat) (hl : 2960 ≤ i) (hh : i < 2976) :
    checkRoot i = true :=
  replay_split checked2960_2968 checked2968_2976 i hl hh
private theorem checked2944_2976 (i : Nat) (hl : 2944 ≤ i) (hh : i < 2976) :
    checkRoot i = true :=
  replay_split checked2944_2960 checked2960_2976 i hl hh
private theorem checked2976_2980 (i : Nat) (hl : 2976 ≤ i) (hh : i < 2980) :
    checkRoot i = true :=
  checkBlock_sound (start := 2976) (count := 4) rfl i hl hh
private theorem checked2980_2984 (i : Nat) (hl : 2980 ≤ i) (hh : i < 2984) :
    checkRoot i = true :=
  checkBlock_sound (start := 2980) (count := 4) rfl i hl hh
private theorem checked2976_2984 (i : Nat) (hl : 2976 ≤ i) (hh : i < 2984) :
    checkRoot i = true :=
  replay_split checked2976_2980 checked2980_2984 i hl hh
private theorem checked2984_2988 (i : Nat) (hl : 2984 ≤ i) (hh : i < 2988) :
    checkRoot i = true :=
  checkBlock_sound (start := 2984) (count := 4) rfl i hl hh
private theorem checked2988_2992 (i : Nat) (hl : 2988 ≤ i) (hh : i < 2992) :
    checkRoot i = true :=
  checkBlock_sound (start := 2988) (count := 4) rfl i hl hh
private theorem checked2984_2992 (i : Nat) (hl : 2984 ≤ i) (hh : i < 2992) :
    checkRoot i = true :=
  replay_split checked2984_2988 checked2988_2992 i hl hh
private theorem checked2976_2992 (i : Nat) (hl : 2976 ≤ i) (hh : i < 2992) :
    checkRoot i = true :=
  replay_split checked2976_2984 checked2984_2992 i hl hh
private theorem checked2992_2996 (i : Nat) (hl : 2992 ≤ i) (hh : i < 2996) :
    checkRoot i = true :=
  checkBlock_sound (start := 2992) (count := 4) rfl i hl hh
private theorem checked2996_3000 (i : Nat) (hl : 2996 ≤ i) (hh : i < 3000) :
    checkRoot i = true :=
  checkBlock_sound (start := 2996) (count := 4) rfl i hl hh
private theorem checked2992_3000 (i : Nat) (hl : 2992 ≤ i) (hh : i < 3000) :
    checkRoot i = true :=
  replay_split checked2992_2996 checked2996_3000 i hl hh
private theorem checked3000_3004 (i : Nat) (hl : 3000 ≤ i) (hh : i < 3004) :
    checkRoot i = true :=
  checkBlock_sound (start := 3000) (count := 4) rfl i hl hh
private theorem checked3004_3008 (i : Nat) (hl : 3004 ≤ i) (hh : i < 3008) :
    checkRoot i = true :=
  checkBlock_sound (start := 3004) (count := 4) rfl i hl hh
private theorem checked3000_3008 (i : Nat) (hl : 3000 ≤ i) (hh : i < 3008) :
    checkRoot i = true :=
  replay_split checked3000_3004 checked3004_3008 i hl hh
private theorem checked2992_3008 (i : Nat) (hl : 2992 ≤ i) (hh : i < 3008) :
    checkRoot i = true :=
  replay_split checked2992_3000 checked3000_3008 i hl hh
private theorem checked2976_3008 (i : Nat) (hl : 2976 ≤ i) (hh : i < 3008) :
    checkRoot i = true :=
  replay_split checked2976_2992 checked2992_3008 i hl hh
private theorem checked2944_3008 (i : Nat) (hl : 2944 ≤ i) (hh : i < 3008) :
    checkRoot i = true :=
  replay_split checked2944_2976 checked2976_3008 i hl hh
private theorem checked3008_3012 (i : Nat) (hl : 3008 ≤ i) (hh : i < 3012) :
    checkRoot i = true :=
  checkBlock_sound (start := 3008) (count := 4) rfl i hl hh
private theorem checked3012_3016 (i : Nat) (hl : 3012 ≤ i) (hh : i < 3016) :
    checkRoot i = true :=
  checkBlock_sound (start := 3012) (count := 4) rfl i hl hh
private theorem checked3008_3016 (i : Nat) (hl : 3008 ≤ i) (hh : i < 3016) :
    checkRoot i = true :=
  replay_split checked3008_3012 checked3012_3016 i hl hh
private theorem checked3016_3020 (i : Nat) (hl : 3016 ≤ i) (hh : i < 3020) :
    checkRoot i = true :=
  checkBlock_sound (start := 3016) (count := 4) rfl i hl hh
private theorem checked3020_3024 (i : Nat) (hl : 3020 ≤ i) (hh : i < 3024) :
    checkRoot i = true :=
  checkBlock_sound (start := 3020) (count := 4) rfl i hl hh
private theorem checked3016_3024 (i : Nat) (hl : 3016 ≤ i) (hh : i < 3024) :
    checkRoot i = true :=
  replay_split checked3016_3020 checked3020_3024 i hl hh
private theorem checked3008_3024 (i : Nat) (hl : 3008 ≤ i) (hh : i < 3024) :
    checkRoot i = true :=
  replay_split checked3008_3016 checked3016_3024 i hl hh
private theorem checked3024_3028 (i : Nat) (hl : 3024 ≤ i) (hh : i < 3028) :
    checkRoot i = true :=
  checkBlock_sound (start := 3024) (count := 4) rfl i hl hh
private theorem checked3028_3032 (i : Nat) (hl : 3028 ≤ i) (hh : i < 3032) :
    checkRoot i = true :=
  checkBlock_sound (start := 3028) (count := 4) rfl i hl hh
private theorem checked3024_3032 (i : Nat) (hl : 3024 ≤ i) (hh : i < 3032) :
    checkRoot i = true :=
  replay_split checked3024_3028 checked3028_3032 i hl hh
private theorem checked3032_3036 (i : Nat) (hl : 3032 ≤ i) (hh : i < 3036) :
    checkRoot i = true :=
  checkBlock_sound (start := 3032) (count := 4) rfl i hl hh
private theorem checked3036_3040 (i : Nat) (hl : 3036 ≤ i) (hh : i < 3040) :
    checkRoot i = true :=
  checkBlock_sound (start := 3036) (count := 4) rfl i hl hh
private theorem checked3032_3040 (i : Nat) (hl : 3032 ≤ i) (hh : i < 3040) :
    checkRoot i = true :=
  replay_split checked3032_3036 checked3036_3040 i hl hh
private theorem checked3024_3040 (i : Nat) (hl : 3024 ≤ i) (hh : i < 3040) :
    checkRoot i = true :=
  replay_split checked3024_3032 checked3032_3040 i hl hh
private theorem checked3008_3040 (i : Nat) (hl : 3008 ≤ i) (hh : i < 3040) :
    checkRoot i = true :=
  replay_split checked3008_3024 checked3024_3040 i hl hh
private theorem checked3040_3044 (i : Nat) (hl : 3040 ≤ i) (hh : i < 3044) :
    checkRoot i = true :=
  checkBlock_sound (start := 3040) (count := 4) rfl i hl hh
private theorem checked3044_3048 (i : Nat) (hl : 3044 ≤ i) (hh : i < 3048) :
    checkRoot i = true :=
  checkBlock_sound (start := 3044) (count := 4) rfl i hl hh
private theorem checked3040_3048 (i : Nat) (hl : 3040 ≤ i) (hh : i < 3048) :
    checkRoot i = true :=
  replay_split checked3040_3044 checked3044_3048 i hl hh
private theorem checked3048_3052 (i : Nat) (hl : 3048 ≤ i) (hh : i < 3052) :
    checkRoot i = true :=
  checkBlock_sound (start := 3048) (count := 4) rfl i hl hh
private theorem checked3052_3056 (i : Nat) (hl : 3052 ≤ i) (hh : i < 3056) :
    checkRoot i = true :=
  checkBlock_sound (start := 3052) (count := 4) rfl i hl hh
private theorem checked3048_3056 (i : Nat) (hl : 3048 ≤ i) (hh : i < 3056) :
    checkRoot i = true :=
  replay_split checked3048_3052 checked3052_3056 i hl hh
private theorem checked3040_3056 (i : Nat) (hl : 3040 ≤ i) (hh : i < 3056) :
    checkRoot i = true :=
  replay_split checked3040_3048 checked3048_3056 i hl hh
private theorem checked3056_3060 (i : Nat) (hl : 3056 ≤ i) (hh : i < 3060) :
    checkRoot i = true :=
  checkBlock_sound (start := 3056) (count := 4) rfl i hl hh
private theorem checked3060_3064 (i : Nat) (hl : 3060 ≤ i) (hh : i < 3064) :
    checkRoot i = true :=
  checkBlock_sound (start := 3060) (count := 4) rfl i hl hh
private theorem checked3056_3064 (i : Nat) (hl : 3056 ≤ i) (hh : i < 3064) :
    checkRoot i = true :=
  replay_split checked3056_3060 checked3060_3064 i hl hh
private theorem checked3064_3068 (i : Nat) (hl : 3064 ≤ i) (hh : i < 3068) :
    checkRoot i = true :=
  checkBlock_sound (start := 3064) (count := 4) rfl i hl hh
private theorem checked3068_3072 (i : Nat) (hl : 3068 ≤ i) (hh : i < 3072) :
    checkRoot i = true :=
  checkBlock_sound (start := 3068) (count := 4) rfl i hl hh
private theorem checked3064_3072 (i : Nat) (hl : 3064 ≤ i) (hh : i < 3072) :
    checkRoot i = true :=
  replay_split checked3064_3068 checked3068_3072 i hl hh
private theorem checked3056_3072 (i : Nat) (hl : 3056 ≤ i) (hh : i < 3072) :
    checkRoot i = true :=
  replay_split checked3056_3064 checked3064_3072 i hl hh
private theorem checked3040_3072 (i : Nat) (hl : 3040 ≤ i) (hh : i < 3072) :
    checkRoot i = true :=
  replay_split checked3040_3056 checked3056_3072 i hl hh
private theorem checked3008_3072 (i : Nat) (hl : 3008 ≤ i) (hh : i < 3072) :
    checkRoot i = true :=
  replay_split checked3008_3040 checked3040_3072 i hl hh
private theorem checked2944_3072 (i : Nat) (hl : 2944 ≤ i) (hh : i < 3072) :
    checkRoot i = true :=
  replay_split checked2944_3008 checked3008_3072 i hl hh

theorem covered (i : Nat) (hl : 2944 ≤ i)
    (hh : i < 3072) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns_checked (YoshidaTen.catalog_bound i) (checked2944_3072 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots2944
