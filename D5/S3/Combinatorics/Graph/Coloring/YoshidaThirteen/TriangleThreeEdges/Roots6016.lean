/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Roots6016
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen
   digest: Check the extension trees for catalog roots starting at 6016. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots6016

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

open YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 5) := #[
  branch [(0, leaf 24390), (1, leaf 24391), (2, leaf 24392), (3, leaf 24393), (7, leaf 24394)],
  branch [(0, leaf 24395), (1, leaf 24378), (2, leaf 24396), (3, leaf 24380), (7, leaf 24397), (15, leaf 24382), (31, leaf 24398)],
  branch [(0, leaf 24399), (1, leaf 24400), (2, leaf 24401), (3, leaf 24402), (7, leaf 24403), (15, leaf 24404)],
  branch [(0, leaf 24405), (1, leaf 24406), (2, leaf 24407), (3, leaf 24408)],
  branch [(0, leaf 24409), (1, leaf 24410), (2, leaf 24379), (3, leaf 24411)],
  branch [(0, leaf 24412), (1, leaf 24406), (2, leaf 24407), (3, leaf 24413)],
  branch [(0, leaf 24414), (1, leaf 24410), (2, leaf 24379), (3, leaf 24415), (7, leaf 24394)],
  branch [(0, leaf 24384), (1, leaf 24378), (2, leaf 24379), (3, leaf 24385)],
  branch [(0, leaf 24414), (1, leaf 24410), (2, leaf 24379), (3, leaf 24416)],
  branch [(0, leaf 24384), (1, leaf 24386), (2, leaf 24379), (3, leaf 24387), (7, leaf 24388), (15, leaf 24389)],
  branch [(0, leaf 24390), (1, leaf 24391), (2, leaf 24392), (3, leaf 24416)],
  branch [(0, leaf 24417), (1, leaf 24418), (2, leaf 24419), (3, leaf 24408)],
  branch [(0, leaf 24420), (1, leaf 24406), (2, leaf 24407), (3, leaf 24408)],
  branch [(0, leaf 24421), (1, leaf 24410), (2, leaf 24379), (3, leaf 24411)],
  branch [(0, leaf 24412), (1, leaf 24406), (2, leaf 24407), (3, leaf 24413)],
  branch [(0, leaf 24414), (1, leaf 24410), (2, leaf 24379), (3, leaf 24416)],
  branch [(0, leaf 24422), (1, leaf 24423), (3, leaf 24408), (128, leaf 24424)],
  branch [(0, leaf 24425), (1, leaf 24410), (3, leaf 24411), (128, leaf 24426)],
  branch [(0, leaf 24427), (1, leaf 24378), (2, leaf 24396), (3, leaf 24380), (7, leaf 24397), (15, leaf 24382), (31, leaf 24428)],
  branch [(0, leaf 24429), (1, leaf 24378), (2, leaf 24430), (3, leaf 24431)],
  branch [(0, leaf 24417), (1, leaf 24432), (2, leaf 24419), (3, leaf 24433)],
  branch [(0, leaf 24420), (1, leaf 24434), (2, leaf 24407), (3, leaf 24433)],
  branch [(0, leaf 24435), (1, leaf 24434), (3, leaf 24436), (64, leaf 24437)],
  branch [(0, leaf 24438), (1, leaf 24439), (3, leaf 24440), (64, leaf 24441)],
  branch [(0, leaf 24442), (1, leaf 24423), (3, leaf 24433), (128, leaf 24443)],
  branch [(0, leaf 24444), (1, leaf 24445), (2, leaf 24446), (3, leaf 24447), (7, leaf 24448), (15, leaf 24449)],
  branch [(0, leaf 24450), (1, leaf 24451), (2, leaf 24446), (3, leaf 24452), (7, leaf 24453), (15, leaf 24454)],
  branch [(0, leaf 24455), (1, leaf 24456), (2, leaf 24457), (3, leaf 24458)],
  branch [(0, leaf 24459), (1, leaf 24445), (2, leaf 24446), (3, leaf 24458)],
  branch [(0, leaf 24460), (1, leaf 24461), (2, leaf 24379), (3, leaf 24462)],
  branch [(0, leaf 24459), (1, leaf 24463), (2, leaf 24396), (3, leaf 24462)],
  branch [(0, leaf 24460), (1, leaf 24461), (2, leaf 24379), (3, leaf 24462)],
  branch [(0, leaf 24459), (1, leaf 24464), (2, leaf 24396), (3, leaf 24465)],
  branch [(0, leaf 24466), (1, leaf 24467), (2, leaf 24468), (3, leaf 24469), (7, leaf 24470), (15, leaf 24471), (31, leaf 24472)],
  branch [(0, leaf 24473), (1, leaf 24474), (2, leaf 24475), (3, leaf 24476), (7, leaf 24477), (15, leaf 24478)],
  branch [(0, leaf 24479), (1, leaf 24480), (2, leaf 24481), (3, leaf 24482)],
  branch [(0, leaf 24483), (1, leaf 24484), (2, leaf 24475), (3, leaf 24485), (7, leaf 24486), (15, leaf 24487)],
  branch [(0, leaf 24488), (1, leaf 24489), (2, leaf 24490), (3, leaf 24482)],
  branch [(0, leaf 24491), (1, leaf 24492), (2, leaf 24481), (3, leaf 24493)],
  branch [(0, leaf 24494), (1, leaf 24495), (2, leaf 24496), (3, leaf 24497)],
  branch [(0, leaf 24498), (1, leaf 24489), (3, leaf 24499), (16, leaf 24500)],
  branch [(0, leaf 24501), (1, leaf 24502), (2, leaf 24503), (3, leaf 24482)],
  branch [(0, leaf 24504), (1, leaf 24480), (3, leaf 24499), (16, leaf 24505)],
  branch [(0, leaf 24494), (1, leaf 24506), (2, leaf 24496), (3, leaf 24507)],
  branch [(0, leaf 24508), (1, leaf 24509), (2, leaf 24510), (3, leaf 24511), (7, leaf 24512), (15, leaf 24513), (31, leaf 24514)],
  branch [(0, leaf 24515), (1, leaf 24516), (2, leaf 24517), (3, leaf 24518)],
  branch [(0, leaf 24519), (1, leaf 24520), (2, leaf 24521), (3, leaf 24522), (7, leaf 24523), (15, leaf 24524)],
  branch [(0, leaf 24525), (1, leaf 24526), (2, leaf 24527), (3, leaf 24528)],
  branch [(0, leaf 24529), (1, leaf 24432), (2, leaf 24530), (3, leaf 24518)],
  branch [(0, leaf 24531), (1, leaf 24532), (2, leaf 24510), (3, leaf 24528)],
  branch [(0, leaf 24533), (1, leaf 24534), (2, leaf 24535), (3, leaf 24518)],
  branch [(0, leaf 24536), (1, leaf 24516), (2, leaf 24537), (3, leaf 24518)],
  branch [(0, leaf 24538), (1, leaf 24539), (2, leaf 24540), (3, leaf 24541), (7, leaf 24542), (15, leaf 24543)],
  branch [(0, leaf 24544), (1, leaf 24545), (2, leaf 24546), (3, leaf 24547)],
  branch [(0, leaf 24548), (1, leaf 24549), (2, leaf 24510), (3, leaf 24550)],
  branch [(0, leaf 24551), (1, leaf 24552), (2, leaf 24553), (3, leaf 24554)],
  branch [(0, leaf 24555), (1, leaf 24556), (2, leaf 24557), (3, leaf 24558)],
  branch [(0, leaf 24531), (1, leaf 24559), (2, leaf 24510), (3, leaf 24558)],
  branch [(0, leaf 24560), (1, leaf 24561), (2, leaf 24562), (3, leaf 24558)],
  branch [(0, leaf 24563), (1, leaf 24552), (2, leaf 24537), (3, leaf 24564)],
  branch [(0, leaf 24565), (1, leaf 24559), (2, leaf 24510), (3, leaf 24558)],
  branch [(0, leaf 24566), (1, leaf 24567), (2, leaf 24568), (3, leaf 24569)],
  branch [(0, leaf 24529), (1, leaf 24570), (2, leaf 24530), (3, leaf 24571)],
  branch [(0, leaf 24572), (1, leaf 24573), (2, leaf 24562), (3, leaf 24571)],
  branch [(0, leaf 24501), (1, leaf 24574), (2, leaf 24503), (3, leaf 24575)],
  branch [(0, leaf 24576), (1, leaf 24577), (2, leaf 24578), (3, leaf 24579), (7, leaf 24580), (15, leaf 24581), (31, leaf 24582)],
  branch [(0, leaf 24583), (1, leaf 24584), (2, leaf 24585), (3, leaf 24586), (7, leaf 24587), (15, leaf 24588)],
  branch [(0, leaf 24589), (1, leaf 24590), (2, leaf 24591), (3, leaf 24592)],
  branch [(0, leaf 24593), (1, leaf 24594), (2, leaf 24595), (3, leaf 24596)],
  branch [(0, leaf 24597), (1, leaf 24598), (2, leaf 24599), (3, leaf 24592)],
  branch [(0, leaf 24600), (1, leaf 24601), (2, leaf 24585), (3, leaf 24602), (7, leaf 24603), (15, leaf 24604)],
  branch [(0, leaf 24589), (1, leaf 24590), (2, leaf 24591), (3, leaf 24605)],
  branch [(0, leaf 24606), (1, leaf 24607), (2, leaf 24608), (3, leaf 24609)],
  branch [(0, leaf 24610), (1, leaf 24594), (2, leaf 24595), (3, leaf 24611)],
  branch [(0, leaf 24612), (1, leaf 24598), (2, leaf 24613), (3, leaf 24609)],
  branch [(0, leaf 24614), (1, leaf 24615), (2, leaf 24616), (3, leaf 24617), (7, leaf 24618), (15, leaf 24619), (31, leaf 24620)],
  branch [(0, leaf 24621), (1, leaf 24622), (2, leaf 24623), (3, leaf 24624)],
  branch [(0, leaf 24625), (1, leaf 24626), (2, leaf 24627), (3, leaf 24624)],
  branch [(0, leaf 24628), (1, leaf 24629), (2, leaf 24578), (3, leaf 24630), (7, leaf 24580), (15, leaf 24631), (31, leaf 24632)],
  branch [(0, leaf 24633), (1, leaf 24634), (2, leaf 24585), (3, leaf 24635)],
  branch [(0, leaf 24636), (1, leaf 24626), (2, leaf 24591), (3, leaf 24635)],
  branch [(0, leaf 24606), (1, leaf 24637), (2, leaf 24608), (3, leaf 24635)],
  branch [(0, leaf 24638), (1, leaf 24639), (2, leaf 24640), (3, leaf 24641)],
  branch [(0, leaf 24642), (1, leaf 24643), (2, leaf 24644), (3, leaf 24641)],
  branch [(0, leaf 24645), (1, leaf 24646), (2, leaf 24647), (3, leaf 24648)],
  branch [(0, leaf 24649), (1, leaf 24650), (2, leaf 24651), (3, leaf 24652)],
  branch [(0, leaf 24653), (1, leaf 24654), (2, leaf 24655), (3, leaf 24652)],
  branch [(0, leaf 24656), (1, leaf 24657), (2, leaf 24658), (3, leaf 24659)],
  branch [(0, leaf 24660), (1, leaf 24661), (2, leaf 24662), (3, leaf 24663)],
  branch [(0, leaf 24664), (1, leaf 24665), (2, leaf 24666), (3, leaf 24667)],
  branch [(0, leaf 24668), (1, leaf 24669), (2, leaf 24662), (3, leaf 24659)],
  branch [(0, leaf 24670), (1, leaf 24657), (2, leaf 24658), (3, leaf 24659)],
  branch [(0, leaf 24671), (1, leaf 24672), (2, leaf 24673), (3, leaf 24659)],
  branch [(0, leaf 24664), (1, leaf 24672), (2, leaf 24666), (3, leaf 24659)],
  branch [(0, leaf 24674), (1, leaf 24675), (2, leaf 24676), (3, leaf 24677)],
  branch [(0, leaf 24678), (1, leaf 24679), (2, leaf 24680), (3, leaf 24677)],
  branch [(0, leaf 24681), (1, leaf 24682), (2, leaf 24683), (3, leaf 24684)],
  branch [(0, leaf 24685), (1, leaf 24675), (2, leaf 24676), (3, leaf 24677)],
  branch [(0, leaf 24686), (1, leaf 24682), (2, leaf 24680), (3, leaf 24687)],
  branch [(0, leaf 24674), (1, leaf 24675), (2, leaf 24676), (3, leaf 24677)],
  branch [(0, leaf 24674), (1, leaf 24675), (2, leaf 24676), (3, leaf 24677)],
  branch [(0, leaf 24688), (1, leaf 24689), (2, leaf 24676), (3, leaf 24690)],
  branch [(0, leaf 24691), (1, leaf 24692), (2, leaf 24693), (3, leaf 24694)],
  branch [(0, leaf 24695), (1, leaf 24696), (2, leaf 24697), (3, leaf 24677)],
  branch [(0, leaf 24698), (1, leaf 24675), (2, leaf 24676), (3, leaf 24687)],
  branch [(0, leaf 24695), (1, leaf 24696), (2, leaf 24697), (3, leaf 24677)],
  branch [(0, leaf 24688), (1, leaf 24699), (2, leaf 24676), (3, leaf 24700)],
  branch [(0, leaf 24685), (1, leaf 24675), (2, leaf 24676), (3, leaf 24677)],
  branch [(0, leaf 24701), (1, leaf 24702), (2, leaf 24703), (3, leaf 24704)],
  branch [(0, leaf 24705), (1, leaf 24706), (2, leaf 24707), (3, leaf 24704)],
  branch [(0, leaf 24708), (1, leaf 24709), (3, leaf 24677), (128, leaf 24710)],
  branch [(0, leaf 24711), (1, leaf 24712), (2, leaf 24713), (3, leaf 24714), (7, leaf 24715), (15, leaf 24716)],
  branch [(0, leaf 24717), (1, leaf 24718), (2, leaf 24719), (3, leaf 24720), (7, leaf 24721), (15, leaf 24722)],
  branch [(0, leaf 24723), (1, leaf 24724), (2, leaf 24725), (3, leaf 24726)],
  branch [(0, leaf 24727), (1, leaf 24728), (3, leaf 24726), (128, leaf 24729)],
  branch [(0, leaf 24730), (1, leaf 24731), (2, leaf 24396), (3, leaf 24732)],
  branch [(0, leaf 24733), (1, leaf 24734), (2, leaf 24396), (3, leaf 24735), (7, leaf 24736)],
  branch [(0, leaf 24737), (1, leaf 24731), (2, leaf 24419), (3, leaf 24732)],
  branch [(0, leaf 24738), (1, leaf 24739), (2, leaf 24740), (3, leaf 24741), (7, leaf 24742)],
  branch [(0, leaf 24730), (1, leaf 24731), (2, leaf 24396), (3, leaf 24732)],
  branch [(0, leaf 24743), (1, leaf 24744), (2, leaf 24740), (3, leaf 24745), (7, leaf 24746)],
  branch [(0, leaf 24747), (1, leaf 24731), (2, leaf 24748), (3, leaf 24732), (4, leaf 24749)],
  branch [(0, leaf 24750), (1, leaf 24751), (2, leaf 24752), (3, leaf 24753), (7, leaf 24754)],
  branch [(0, leaf 24738), (1, leaf 24728), (2, leaf 24755), (3, leaf 24756)],
  branch [(0, leaf 24757), (1, leaf 24758), (2, leaf 24759), (3, leaf 24760), (7, leaf 24761), (15, leaf 24762)],
  branch [(0, leaf 24763), (1, leaf 24764), (2, leaf 24765), (3, leaf 24766)],
  branch [(0, leaf 24767), (1, leaf 24768), (2, leaf 24769), (3, leaf 24770)],
  branch [(0, leaf 24771), (1, leaf 24772), (2, leaf 24773), (3, leaf 24774), (7, leaf 24775), (15, leaf 24776)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 5 8 (catalog8 i) (roots.getD (i - 6016) (leaf 0))

private theorem checked6016_6020 (i : Nat) (hl : 6016 ≤ i) (hh : i < 6020) :
    checkRoot i = true :=
  checkBlock_sound (start := 6016) (count := 4) (by decide +kernel) i hl hh
private theorem checked6020_6024 (i : Nat) (hl : 6020 ≤ i) (hh : i < 6024) :
    checkRoot i = true :=
  checkBlock_sound (start := 6020) (count := 4) (by decide +kernel) i hl hh
private theorem checked6016_6024 (i : Nat) (hl : 6016 ≤ i) (hh : i < 6024) :
    checkRoot i = true :=
  replay_split checked6016_6020 checked6020_6024 i hl hh
private theorem checked6024_6028 (i : Nat) (hl : 6024 ≤ i) (hh : i < 6028) :
    checkRoot i = true :=
  checkBlock_sound (start := 6024) (count := 4) (by decide +kernel) i hl hh
private theorem checked6028_6032 (i : Nat) (hl : 6028 ≤ i) (hh : i < 6032) :
    checkRoot i = true :=
  checkBlock_sound (start := 6028) (count := 4) (by decide +kernel) i hl hh
private theorem checked6024_6032 (i : Nat) (hl : 6024 ≤ i) (hh : i < 6032) :
    checkRoot i = true :=
  replay_split checked6024_6028 checked6028_6032 i hl hh
private theorem checked6016_6032 (i : Nat) (hl : 6016 ≤ i) (hh : i < 6032) :
    checkRoot i = true :=
  replay_split checked6016_6024 checked6024_6032 i hl hh
private theorem checked6032_6036 (i : Nat) (hl : 6032 ≤ i) (hh : i < 6036) :
    checkRoot i = true :=
  checkBlock_sound (start := 6032) (count := 4) (by decide +kernel) i hl hh
private theorem checked6036_6040 (i : Nat) (hl : 6036 ≤ i) (hh : i < 6040) :
    checkRoot i = true :=
  checkBlock_sound (start := 6036) (count := 4) (by decide +kernel) i hl hh
private theorem checked6032_6040 (i : Nat) (hl : 6032 ≤ i) (hh : i < 6040) :
    checkRoot i = true :=
  replay_split checked6032_6036 checked6036_6040 i hl hh
private theorem checked6040_6044 (i : Nat) (hl : 6040 ≤ i) (hh : i < 6044) :
    checkRoot i = true :=
  checkBlock_sound (start := 6040) (count := 4) (by decide +kernel) i hl hh
private theorem checked6044_6048 (i : Nat) (hl : 6044 ≤ i) (hh : i < 6048) :
    checkRoot i = true :=
  checkBlock_sound (start := 6044) (count := 4) (by decide +kernel) i hl hh
private theorem checked6040_6048 (i : Nat) (hl : 6040 ≤ i) (hh : i < 6048) :
    checkRoot i = true :=
  replay_split checked6040_6044 checked6044_6048 i hl hh
private theorem checked6032_6048 (i : Nat) (hl : 6032 ≤ i) (hh : i < 6048) :
    checkRoot i = true :=
  replay_split checked6032_6040 checked6040_6048 i hl hh
private theorem checked6016_6048 (i : Nat) (hl : 6016 ≤ i) (hh : i < 6048) :
    checkRoot i = true :=
  replay_split checked6016_6032 checked6032_6048 i hl hh
private theorem checked6048_6052 (i : Nat) (hl : 6048 ≤ i) (hh : i < 6052) :
    checkRoot i = true :=
  checkBlock_sound (start := 6048) (count := 4) (by decide +kernel) i hl hh
private theorem checked6052_6056 (i : Nat) (hl : 6052 ≤ i) (hh : i < 6056) :
    checkRoot i = true :=
  checkBlock_sound (start := 6052) (count := 4) (by decide +kernel) i hl hh
private theorem checked6048_6056 (i : Nat) (hl : 6048 ≤ i) (hh : i < 6056) :
    checkRoot i = true :=
  replay_split checked6048_6052 checked6052_6056 i hl hh
private theorem checked6056_6060 (i : Nat) (hl : 6056 ≤ i) (hh : i < 6060) :
    checkRoot i = true :=
  checkBlock_sound (start := 6056) (count := 4) (by decide +kernel) i hl hh
private theorem checked6060_6064 (i : Nat) (hl : 6060 ≤ i) (hh : i < 6064) :
    checkRoot i = true :=
  checkBlock_sound (start := 6060) (count := 4) (by decide +kernel) i hl hh
private theorem checked6056_6064 (i : Nat) (hl : 6056 ≤ i) (hh : i < 6064) :
    checkRoot i = true :=
  replay_split checked6056_6060 checked6060_6064 i hl hh
private theorem checked6048_6064 (i : Nat) (hl : 6048 ≤ i) (hh : i < 6064) :
    checkRoot i = true :=
  replay_split checked6048_6056 checked6056_6064 i hl hh
private theorem checked6064_6068 (i : Nat) (hl : 6064 ≤ i) (hh : i < 6068) :
    checkRoot i = true :=
  checkBlock_sound (start := 6064) (count := 4) (by decide +kernel) i hl hh
private theorem checked6068_6072 (i : Nat) (hl : 6068 ≤ i) (hh : i < 6072) :
    checkRoot i = true :=
  checkBlock_sound (start := 6068) (count := 4) (by decide +kernel) i hl hh
private theorem checked6064_6072 (i : Nat) (hl : 6064 ≤ i) (hh : i < 6072) :
    checkRoot i = true :=
  replay_split checked6064_6068 checked6068_6072 i hl hh
private theorem checked6072_6076 (i : Nat) (hl : 6072 ≤ i) (hh : i < 6076) :
    checkRoot i = true :=
  checkBlock_sound (start := 6072) (count := 4) (by decide +kernel) i hl hh
private theorem checked6076_6080 (i : Nat) (hl : 6076 ≤ i) (hh : i < 6080) :
    checkRoot i = true :=
  checkBlock_sound (start := 6076) (count := 4) (by decide +kernel) i hl hh
private theorem checked6072_6080 (i : Nat) (hl : 6072 ≤ i) (hh : i < 6080) :
    checkRoot i = true :=
  replay_split checked6072_6076 checked6076_6080 i hl hh
private theorem checked6064_6080 (i : Nat) (hl : 6064 ≤ i) (hh : i < 6080) :
    checkRoot i = true :=
  replay_split checked6064_6072 checked6072_6080 i hl hh
private theorem checked6048_6080 (i : Nat) (hl : 6048 ≤ i) (hh : i < 6080) :
    checkRoot i = true :=
  replay_split checked6048_6064 checked6064_6080 i hl hh
private theorem checked6016_6080 (i : Nat) (hl : 6016 ≤ i) (hh : i < 6080) :
    checkRoot i = true :=
  replay_split checked6016_6048 checked6048_6080 i hl hh
private theorem checked6080_6084 (i : Nat) (hl : 6080 ≤ i) (hh : i < 6084) :
    checkRoot i = true :=
  checkBlock_sound (start := 6080) (count := 4) (by decide +kernel) i hl hh
private theorem checked6084_6088 (i : Nat) (hl : 6084 ≤ i) (hh : i < 6088) :
    checkRoot i = true :=
  checkBlock_sound (start := 6084) (count := 4) (by decide +kernel) i hl hh
private theorem checked6080_6088 (i : Nat) (hl : 6080 ≤ i) (hh : i < 6088) :
    checkRoot i = true :=
  replay_split checked6080_6084 checked6084_6088 i hl hh
private theorem checked6088_6092 (i : Nat) (hl : 6088 ≤ i) (hh : i < 6092) :
    checkRoot i = true :=
  checkBlock_sound (start := 6088) (count := 4) (by decide +kernel) i hl hh
private theorem checked6092_6096 (i : Nat) (hl : 6092 ≤ i) (hh : i < 6096) :
    checkRoot i = true :=
  checkBlock_sound (start := 6092) (count := 4) (by decide +kernel) i hl hh
private theorem checked6088_6096 (i : Nat) (hl : 6088 ≤ i) (hh : i < 6096) :
    checkRoot i = true :=
  replay_split checked6088_6092 checked6092_6096 i hl hh
private theorem checked6080_6096 (i : Nat) (hl : 6080 ≤ i) (hh : i < 6096) :
    checkRoot i = true :=
  replay_split checked6080_6088 checked6088_6096 i hl hh
private theorem checked6096_6100 (i : Nat) (hl : 6096 ≤ i) (hh : i < 6100) :
    checkRoot i = true :=
  checkBlock_sound (start := 6096) (count := 4) (by decide +kernel) i hl hh
private theorem checked6100_6104 (i : Nat) (hl : 6100 ≤ i) (hh : i < 6104) :
    checkRoot i = true :=
  checkBlock_sound (start := 6100) (count := 4) (by decide +kernel) i hl hh
private theorem checked6096_6104 (i : Nat) (hl : 6096 ≤ i) (hh : i < 6104) :
    checkRoot i = true :=
  replay_split checked6096_6100 checked6100_6104 i hl hh
private theorem checked6104_6108 (i : Nat) (hl : 6104 ≤ i) (hh : i < 6108) :
    checkRoot i = true :=
  checkBlock_sound (start := 6104) (count := 4) (by decide +kernel) i hl hh
private theorem checked6108_6112 (i : Nat) (hl : 6108 ≤ i) (hh : i < 6112) :
    checkRoot i = true :=
  checkBlock_sound (start := 6108) (count := 4) (by decide +kernel) i hl hh
private theorem checked6104_6112 (i : Nat) (hl : 6104 ≤ i) (hh : i < 6112) :
    checkRoot i = true :=
  replay_split checked6104_6108 checked6108_6112 i hl hh
private theorem checked6096_6112 (i : Nat) (hl : 6096 ≤ i) (hh : i < 6112) :
    checkRoot i = true :=
  replay_split checked6096_6104 checked6104_6112 i hl hh
private theorem checked6080_6112 (i : Nat) (hl : 6080 ≤ i) (hh : i < 6112) :
    checkRoot i = true :=
  replay_split checked6080_6096 checked6096_6112 i hl hh
private theorem checked6112_6116 (i : Nat) (hl : 6112 ≤ i) (hh : i < 6116) :
    checkRoot i = true :=
  checkBlock_sound (start := 6112) (count := 4) (by decide +kernel) i hl hh
private theorem checked6116_6120 (i : Nat) (hl : 6116 ≤ i) (hh : i < 6120) :
    checkRoot i = true :=
  checkBlock_sound (start := 6116) (count := 4) (by decide +kernel) i hl hh
private theorem checked6112_6120 (i : Nat) (hl : 6112 ≤ i) (hh : i < 6120) :
    checkRoot i = true :=
  replay_split checked6112_6116 checked6116_6120 i hl hh
private theorem checked6120_6124 (i : Nat) (hl : 6120 ≤ i) (hh : i < 6124) :
    checkRoot i = true :=
  checkBlock_sound (start := 6120) (count := 4) (by decide +kernel) i hl hh
private theorem checked6124_6128 (i : Nat) (hl : 6124 ≤ i) (hh : i < 6128) :
    checkRoot i = true :=
  checkBlock_sound (start := 6124) (count := 4) (by decide +kernel) i hl hh
private theorem checked6120_6128 (i : Nat) (hl : 6120 ≤ i) (hh : i < 6128) :
    checkRoot i = true :=
  replay_split checked6120_6124 checked6124_6128 i hl hh
private theorem checked6112_6128 (i : Nat) (hl : 6112 ≤ i) (hh : i < 6128) :
    checkRoot i = true :=
  replay_split checked6112_6120 checked6120_6128 i hl hh
private theorem checked6128_6132 (i : Nat) (hl : 6128 ≤ i) (hh : i < 6132) :
    checkRoot i = true :=
  checkBlock_sound (start := 6128) (count := 4) (by decide +kernel) i hl hh
private theorem checked6132_6136 (i : Nat) (hl : 6132 ≤ i) (hh : i < 6136) :
    checkRoot i = true :=
  checkBlock_sound (start := 6132) (count := 4) (by decide +kernel) i hl hh
private theorem checked6128_6136 (i : Nat) (hl : 6128 ≤ i) (hh : i < 6136) :
    checkRoot i = true :=
  replay_split checked6128_6132 checked6132_6136 i hl hh
private theorem checked6136_6140 (i : Nat) (hl : 6136 ≤ i) (hh : i < 6140) :
    checkRoot i = true :=
  checkBlock_sound (start := 6136) (count := 4) (by decide +kernel) i hl hh
private theorem checked6140_6144 (i : Nat) (hl : 6140 ≤ i) (hh : i < 6144) :
    checkRoot i = true :=
  checkBlock_sound (start := 6140) (count := 4) (by decide +kernel) i hl hh
private theorem checked6136_6144 (i : Nat) (hl : 6136 ≤ i) (hh : i < 6144) :
    checkRoot i = true :=
  replay_split checked6136_6140 checked6140_6144 i hl hh
private theorem checked6128_6144 (i : Nat) (hl : 6128 ≤ i) (hh : i < 6144) :
    checkRoot i = true :=
  replay_split checked6128_6136 checked6136_6144 i hl hh
private theorem checked6112_6144 (i : Nat) (hl : 6112 ≤ i) (hh : i < 6144) :
    checkRoot i = true :=
  replay_split checked6112_6128 checked6128_6144 i hl hh
private theorem checked6080_6144 (i : Nat) (hl : 6080 ≤ i) (hh : i < 6144) :
    checkRoot i = true :=
  replay_split checked6080_6112 checked6112_6144 i hl hh
private theorem checked6016_6144 (i : Nat) (hl : 6016 ≤ i) (hh : i < 6144) :
    checkRoot i = true :=
  replay_split checked6016_6080 checked6080_6144 i hl hh

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 6016 ≤ i)
    (hh : i < 6144) : AllExtensions (HasWitness edges) 8 (catalog8 i) 5 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked6016_6144 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots6016
