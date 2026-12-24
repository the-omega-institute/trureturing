/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Roots5632
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen
   digest: Check the extension trees for catalog roots starting at 5632. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots5632

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

open YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 5) := #[
  branch [(0, leaf 21453), (1, leaf 23401), (2, leaf 23411), (3, leaf 23408)],
  branch [(0, leaf 21453), (1, leaf 23413), (2, leaf 23421), (3, leaf 23422)],
  branch [(0, leaf 23423), (1, leaf 23424), (2, leaf 23425), (3, leaf 23426), (7, leaf 23427), (15, leaf 23428), (31, leaf 23363)],
  branch [(0, leaf 23429), (1, leaf 23358), (2, leaf 23359), (3, leaf 23360), (7, leaf 23361), (15, leaf 23362), (31, leaf 23363)],
  branch [(0, leaf 23430), (1, leaf 23365), (2, leaf 23431), (3, leaf 23367), (7, leaf 23368), (15, leaf 23369), (31, leaf 23370)],
  branch [(0, leaf 23432), (1, leaf 23433), (2, leaf 23434), (3, leaf 23435), (7, leaf 23436), (15, leaf 23437), (31, leaf 23393)],
  branch [(0, leaf 21401), (1, leaf 23358), (2, leaf 23359), (3, leaf 23360), (7, leaf 23361), (15, leaf 23362), (31, leaf 23363)],
  branch [(0, leaf 23438), (1, leaf 23376), (2, leaf 23377), (3, leaf 23378), (7, leaf 23379), (15, leaf 23380), (31, leaf 23363)],
  branch [(0, leaf 23439), (1, leaf 23407), (2, leaf 23381), (3, leaf 23408)],
  branch [(0, leaf 23364), (1, leaf 23365), (2, leaf 23366), (3, leaf 23367), (7, leaf 23368), (15, leaf 23369), (31, leaf 23370)],
  branch [(0, leaf 23400), (1, leaf 23413), (2, leaf 23402), (3, leaf 23414), (7, leaf 23415), (15, leaf 23416), (31, leaf 23417)],
  branch [(0, leaf 23375), (1, leaf 23376), (2, leaf 23377), (3, leaf 23378), (7, leaf 23379), (15, leaf 23380), (31, leaf 23363)],
  branch [(0, leaf 21446), (1, leaf 23407), (2, leaf 23381), (3, leaf 23408)],
  branch [(0, leaf 21451), (1, leaf 23365), (2, leaf 23385), (3, leaf 23367), (7, leaf 23368), (15, leaf 23369), (31, leaf 23370)],
  branch [(0, leaf 23386), (1, leaf 23365), (2, leaf 23387), (3, leaf 23367), (7, leaf 23368), (15, leaf 23369), (31, leaf 23388)],
  branch [(0, leaf 21453), (1, leaf 23413), (2, leaf 23411), (3, leaf 23422)],
  branch [(0, leaf 23440), (1, leaf 23424), (3, leaf 23426), (7, leaf 23427), (15, leaf 23428), (31, leaf 23363), (128, leaf 23441)],
  branch [(0, leaf 23442), (2, leaf 23443), (3, leaf 23367), (7, leaf 23368), (15, leaf 23369), (31, leaf 23370), (128, leaf 23444)],
  branch [(0, leaf 23445), (1, leaf 23446), (2, leaf 23447), (3, leaf 23448)],
  branch [(0, leaf 23449), (1, leaf 23450), (2, leaf 23451), (3, leaf 23452), (7, leaf 23453), (15, leaf 23454), (31, leaf 23455)],
  branch [(0, leaf 21550), (1, leaf 23456), (2, leaf 23457), (3, leaf 23458), (7, leaf 23459), (15, leaf 23460), (31, leaf 23461)],
  branch [(0, leaf 23462), (1, leaf 21552), (2, leaf 23447), (3, leaf 23463), (7, leaf 23464)],
  branch [(0, leaf 23465), (1, leaf 23466), (2, leaf 23467), (3, leaf 23468), (7, leaf 23469), (15, leaf 23470), (31, leaf 21549)],
  branch [(0, leaf 23471), (1, leaf 23456), (2, leaf 22388), (3, leaf 23458), (7, leaf 21584)],
  branch [(0, leaf 23423), (1, leaf 21569), (2, leaf 23472), (3, leaf 21571), (7, leaf 23473), (15, leaf 21573), (31, leaf 21527)],
  branch [(0, leaf 23474), (1, leaf 23475), (2, leaf 21523), (3, leaf 23476), (7, leaf 23477), (15, leaf 23478), (31, leaf 21527)],
  branch [(0, leaf 21521), (1, leaf 23475), (2, leaf 21523), (3, leaf 23476), (7, leaf 23477), (15, leaf 23478), (31, leaf 21527)],
  branch [(0, leaf 23462), (1, leaf 23479), (2, leaf 23447), (3, leaf 23480), (7, leaf 21584)],
  branch [(0, leaf 21550), (1, leaf 23466), (2, leaf 23457), (3, leaf 23468), (7, leaf 23469), (15, leaf 23470), (31, leaf 21527)],
  branch [(0, leaf 23481), (1, leaf 22456), (2, leaf 23482), (3, leaf 22458), (7, leaf 23483), (15, leaf 22460), (31, leaf 23484)],
  branch [(0, leaf 23485), (1, leaf 21673), (2, leaf 23486), (3, leaf 23487), (7, leaf 21675), (15, leaf 23488), (31, leaf 21625)],
  branch [(0, leaf 23489), (1, leaf 22456), (2, leaf 23482), (3, leaf 22458), (7, leaf 23483), (15, leaf 22460), (31, leaf 23484)],
  branch [(0, leaf 23489), (1, leaf 23490), (2, leaf 23482), (3, leaf 23491), (7, leaf 23492), (15, leaf 23493), (31, leaf 22477)],
  branch [(0, leaf 23494), (1, leaf 23495), (2, leaf 23496), (3, leaf 23497), (7, leaf 23498), (15, leaf 23499), (31, leaf 21625)],
  branch [(0, leaf 23500), (1, leaf 23501), (2, leaf 23502), (3, leaf 23503), (7, leaf 23504), (15, leaf 23505), (31, leaf 23506)],
  branch [(0, leaf 23507), (1, leaf 22488), (2, leaf 23508), (3, leaf 22490), (7, leaf 23509), (15, leaf 22492), (31, leaf 23484)],
  branch [(0, leaf 23485), (1, leaf 23510), (2, leaf 23486), (3, leaf 23511), (7, leaf 23512), (15, leaf 23513), (31, leaf 23484)],
  branch [(0, leaf 23489), (1, leaf 22456), (2, leaf 23482), (3, leaf 22458), (7, leaf 23483), (15, leaf 22460), (31, leaf 23484)],
  branch [(0, leaf 23494), (1, leaf 23501), (2, leaf 23496), (3, leaf 23503), (7, leaf 23504), (15, leaf 23505), (31, leaf 22471)],
  branch [(0, leaf 23514), (1, leaf 23515), (2, leaf 23516), (3, leaf 23517), (7, leaf 23518)],
  branch [(0, leaf 23519), (1, leaf 23520), (2, leaf 23521), (3, leaf 23522)],
  branch [(0, leaf 23523), (1, leaf 23524), (2, leaf 23521), (3, leaf 23525), (7, leaf 23518)],
  branch [(0, leaf 23514), (1, leaf 23526), (2, leaf 23516), (3, leaf 23522)],
  branch [(0, leaf 23527), (1, leaf 23520), (2, leaf 23528), (3, leaf 23529), (7, leaf 23530), (15, leaf 23531), (31, leaf 23532)],
  branch [(0, leaf 23533), (1, leaf 23526), (2, leaf 23534), (3, leaf 23535), (7, leaf 23536), (15, leaf 23537), (31, leaf 23532)],
  branch [(0, leaf 23523), (1, leaf 23538), (2, leaf 23521), (3, leaf 23539), (7, leaf 23540)],
  branch [(0, leaf 23514), (1, leaf 23526), (2, leaf 23516), (3, leaf 23522)],
  branch [(0, leaf 23514), (1, leaf 23515), (2, leaf 23516), (3, leaf 23517), (7, leaf 23518)],
  branch [(0, leaf 23541), (1, leaf 23538), (2, leaf 23528), (3, leaf 23542), (7, leaf 23543), (15, leaf 23544), (31, leaf 23545)],
  branch [(0, leaf 23546), (1, leaf 23547), (2, leaf 23548), (3, leaf 23549), (7, leaf 23550), (15, leaf 23551), (31, leaf 23552)],
  branch [(0, leaf 23533), (1, leaf 23526), (2, leaf 23534), (3, leaf 23535), (7, leaf 23536), (15, leaf 23537), (31, leaf 23532)],
  branch [(0, leaf 23533), (1, leaf 23515), (2, leaf 23534), (3, leaf 23517), (7, leaf 23553), (15, leaf 23554), (31, leaf 23555)],
  branch [(0, leaf 23556), (1, leaf 23526), (2, leaf 23557), (3, leaf 23535), (7, leaf 23536), (15, leaf 23537), (31, leaf 23558)],
  branch [(0, leaf 23559), (1, leaf 22555), (2, leaf 23521), (3, leaf 23522)],
  branch [(0, leaf 23519), (1, leaf 23520), (2, leaf 23521), (3, leaf 23522)],
  branch [(0, leaf 23514), (1, leaf 23526), (2, leaf 23516), (3, leaf 23522)],
  branch [(0, leaf 23560), (1, leaf 23561), (2, leaf 23528), (3, leaf 23562), (7, leaf 23563), (15, leaf 23564), (31, leaf 23532)],
  branch [(0, leaf 23527), (1, leaf 23520), (2, leaf 23528), (3, leaf 23529), (7, leaf 23530), (15, leaf 23531), (31, leaf 23532)],
  branch [(0, leaf 23533), (1, leaf 23526), (2, leaf 23534), (3, leaf 23535), (7, leaf 23536), (15, leaf 23537), (31, leaf 23532)],
  branch [(0, leaf 23565), (1, leaf 23566), (2, leaf 23567), (3, leaf 23568), (7, leaf 23569), (15, leaf 23570), (31, leaf 22574)],
  branch [(0, leaf 23571), (1, leaf 23572), (2, leaf 23567), (3, leaf 23573), (7, leaf 23574), (15, leaf 23575), (31, leaf 21907)],
  branch [(0, leaf 23576), (1, leaf 23577), (2, leaf 23567), (3, leaf 23578), (7, leaf 23579), (15, leaf 23580), (31, leaf 22574)],
  branch [(0, leaf 23581), (1, leaf 23572), (2, leaf 23582), (3, leaf 21935)],
  branch [(0, leaf 23565), (1, leaf 23566), (2, leaf 23567), (3, leaf 23568), (7, leaf 23569), (15, leaf 23570), (31, leaf 22574)],
  branch [(0, leaf 23581), (1, leaf 23583), (2, leaf 23582), (3, leaf 23584)],
  branch [(0, leaf 23585), (1, leaf 23586), (2, leaf 23587), (3, leaf 22592)],
  branch [(0, leaf 23571), (1, leaf 23588), (2, leaf 23567), (3, leaf 23589), (7, leaf 23590), (15, leaf 23591), (31, leaf 22579)],
  branch [(0, leaf 21716), (1, leaf 23592), (2, leaf 23593), (3, leaf 23594), (7, leaf 23595), (15, leaf 23596), (31, leaf 23597)],
  branch [(0, leaf 23598), (1, leaf 22595), (2, leaf 23582), (3, leaf 22592)],
  branch [(0, leaf 23599), (1, leaf 23566), (2, leaf 23582), (3, leaf 22592)],
  branch [(0, leaf 23565), (1, leaf 23566), (2, leaf 23567), (3, leaf 23568), (7, leaf 23569), (15, leaf 23570), (31, leaf 22574)],
  branch [(0, leaf 23423), (1, leaf 22603), (2, leaf 23600), (3, leaf 22605), (7, leaf 22606), (15, leaf 22607), (31, leaf 23601)],
  branch [(0, leaf 23429), (1, leaf 22609), (2, leaf 23602), (3, leaf 23603), (7, leaf 22612), (15, leaf 22613), (31, leaf 23601)],
  branch [(0, leaf 23430), (1, leaf 22636), (2, leaf 23604), (3, leaf 23605)],
  branch [(0, leaf 23400), (1, leaf 22636), (2, leaf 23606), (3, leaf 23607), (7, leaf 23608), (15, leaf 23609), (31, leaf 23610)],
  branch [(0, leaf 23430), (1, leaf 22636), (2, leaf 23604), (3, leaf 23605)],
  branch [(0, leaf 23430), (1, leaf 22050), (2, leaf 23604), (3, leaf 22061)],
  branch [(0, leaf 23611), (1, leaf 22644), (2, leaf 23612), (3, leaf 23605)],
  branch [(0, leaf 23613), (1, leaf 23614), (2, leaf 23612), (3, leaf 23605)],
  branch [(0, leaf 23430), (1, leaf 22636), (2, leaf 23604), (3, leaf 23605)],
  branch [(0, leaf 23432), (1, leaf 23615), (2, leaf 23434), (3, leaf 23616), (7, leaf 23617), (15, leaf 23618), (31, leaf 23610)],
  branch [(0, leaf 23514), (1, leaf 23619), (2, leaf 23516), (3, leaf 23522)],
  branch [(0, leaf 23559), (1, leaf 22647), (2, leaf 23620), (3, leaf 23522)],
  branch [(0, leaf 23519), (1, leaf 22651), (2, leaf 23620), (3, leaf 23522)],
  branch [(0, leaf 23559), (1, leaf 22555), (2, leaf 23521), (3, leaf 23522)],
  branch [(0, leaf 23519), (1, leaf 23520), (2, leaf 23521), (3, leaf 23522)],
  branch [(0, leaf 23514), (1, leaf 23526), (2, leaf 23516), (3, leaf 23522)],
  branch [(0, leaf 23598), (1, leaf 22595), (2, leaf 23582), (3, leaf 22592)],
  branch [(0, leaf 23599), (1, leaf 23566), (2, leaf 23582), (3, leaf 22592)],
  branch [(0, leaf 23621), (1, leaf 23622), (3, leaf 23623), (4, leaf 23624)],
  branch [(0, leaf 23611), (1, leaf 23625), (2, leaf 23612), (3, leaf 23605)],
  branch [(0, leaf 23626), (1, leaf 23627), (2, leaf 23628), (3, leaf 23629), (7, leaf 23630), (15, leaf 23631), (31, leaf 23632)],
  branch [(0, leaf 23633), (1, leaf 23634), (2, leaf 23635), (3, leaf 23636)],
  branch [(0, leaf 23637), (1, leaf 23614), (2, leaf 23635), (3, leaf 23636)],
  branch [(0, leaf 23638), (1, leaf 23639), (2, leaf 23640), (3, leaf 23636)],
  branch [(0, leaf 23641), (1, leaf 23639), (2, leaf 23642), (3, leaf 23636)],
  branch [(0, leaf 23643), (1, leaf 23338), (2, leaf 23644), (3, leaf 23645)],
  branch [(0, leaf 23637), (1, leaf 23646), (2, leaf 23644), (3, leaf 23645)],
  branch [(0, leaf 23647), (1, leaf 23648), (2, leaf 23649), (3, leaf 23650)],
  branch [(0, leaf 23651), (1, leaf 23652), (2, leaf 23653), (3, leaf 23654)],
  branch [(0, leaf 23655), (1, leaf 23354), (2, leaf 23635), (3, leaf 23656)],
  branch [(0, leaf 23637), (1, leaf 23657), (2, leaf 23635), (3, leaf 23656)],
  branch [(0, leaf 23658), (1, leaf 23659), (3, leaf 23660), (7, leaf 23661), (128, leaf 23662)],
  branch [(0, leaf 23663), (1, leaf 23664), (3, leaf 23665), (64, leaf 23666), (128, leaf 23667)],
  branch [(0, leaf 23668), (1, leaf 23669), (3, leaf 23670)],
  branch [(0, leaf 23671), (1, leaf 23672), (2, leaf 23673), (3, leaf 23674), (7, leaf 23675), (15, leaf 23676), (31, leaf 23677)],
  branch [(0, leaf 23678), (1, leaf 23679), (2, leaf 23680), (3, leaf 23681), (7, leaf 23682), (15, leaf 23683), (31, leaf 23684)],
  branch [(0, leaf 23685), (1, leaf 23686), (2, leaf 23680), (3, leaf 23687), (7, leaf 23688), (15, leaf 23689)],
  branch [(0, leaf 23690), (1, leaf 23672), (2, leaf 23691), (3, leaf 23692), (7, leaf 23693), (15, leaf 23694), (31, leaf 23695)],
  branch [(0, leaf 23696), (1, leaf 23697), (2, leaf 23698), (3, leaf 23681), (7, leaf 23675), (15, leaf 23699), (31, leaf 23684)],
  branch [(0, leaf 23700), (1, leaf 23701), (2, leaf 23673), (3, leaf 23702), (7, leaf 23703), (15, leaf 23689)],
  branch [(0, leaf 23704), (1, leaf 23686), (2, leaf 23680), (3, leaf 23705)],
  branch [(0, leaf 23678), (1, leaf 23679), (2, leaf 23680), (3, leaf 23681), (7, leaf 23706)],
  branch [(0, leaf 23707), (1, leaf 23708), (2, leaf 23709), (3, leaf 23705)],
  branch [(0, leaf 23710), (1, leaf 23711), (2, leaf 23698), (3, leaf 23712)],
  branch [(0, leaf 23713), (1, leaf 23701), (2, leaf 23673), (3, leaf 23714)],
  branch [(0, leaf 23715), (1, leaf 23716), (3, leaf 23705), (128, leaf 23717)],
  branch [(0, leaf 23718), (128, branch [(0, leaf 16873), (1, leaf 16874)]), (129, leaf 23719), (130, leaf 23720), (132, leaf 23721), (136, leaf 23722), (144, leaf 23723), (160, leaf 23724), (192, leaf 23725)],
  branch [(0, leaf 23726), (1, leaf 23727), (2, leaf 23728), (3, leaf 23729), (7, leaf 23730), (15, leaf 23731)],
  branch [(0, leaf 23732), (1, leaf 23727), (2, leaf 23733), (3, leaf 23734)],
  branch [(0, leaf 23735), (1, leaf 23736), (2, leaf 23737), (3, leaf 23738)],
  branch [(0, leaf 23732), (1, leaf 23739), (2, leaf 23733), (3, leaf 23740), (7, leaf 23741)],
  branch [(0, leaf 23742), (1, leaf 23743), (2, leaf 23744), (3, leaf 23745), (7, leaf 23746), (15, leaf 23747), (31, leaf 23748)],
  branch [(0, leaf 23749), (1, leaf 23750), (2, leaf 23751), (3, leaf 23752), (7, leaf 23753), (15, leaf 23754)],
  branch [(0, leaf 23755), (1, leaf 23756), (2, leaf 23757), (3, leaf 23734)],
  branch [(0, leaf 23758), (1, leaf 23743), (2, leaf 23759), (3, leaf 23738)],
  branch [(0, leaf 23760), (1, leaf 23727), (2, leaf 23761), (3, leaf 23734)],
  branch [(0, leaf 23762), (1, leaf 23763), (2, leaf 23751), (3, leaf 23764), (7, leaf 23765), (15, leaf 23766)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 5 8 (catalog8 i) (roots.getD (i - 5632) (leaf 0))

private theorem checked5632_5636 (i : Nat) (hl : 5632 ≤ i) (hh : i < 5636) :
    checkRoot i = true :=
  checkBlock_sound (start := 5632) (count := 4) (by decide +kernel) i hl hh
private theorem checked5636_5640 (i : Nat) (hl : 5636 ≤ i) (hh : i < 5640) :
    checkRoot i = true :=
  checkBlock_sound (start := 5636) (count := 4) (by decide +kernel) i hl hh
private theorem checked5632_5640 (i : Nat) (hl : 5632 ≤ i) (hh : i < 5640) :
    checkRoot i = true :=
  replay_split checked5632_5636 checked5636_5640 i hl hh
private theorem checked5640_5644 (i : Nat) (hl : 5640 ≤ i) (hh : i < 5644) :
    checkRoot i = true :=
  checkBlock_sound (start := 5640) (count := 4) (by decide +kernel) i hl hh
private theorem checked5644_5648 (i : Nat) (hl : 5644 ≤ i) (hh : i < 5648) :
    checkRoot i = true :=
  checkBlock_sound (start := 5644) (count := 4) (by decide +kernel) i hl hh
private theorem checked5640_5648 (i : Nat) (hl : 5640 ≤ i) (hh : i < 5648) :
    checkRoot i = true :=
  replay_split checked5640_5644 checked5644_5648 i hl hh
private theorem checked5632_5648 (i : Nat) (hl : 5632 ≤ i) (hh : i < 5648) :
    checkRoot i = true :=
  replay_split checked5632_5640 checked5640_5648 i hl hh
private theorem checked5648_5652 (i : Nat) (hl : 5648 ≤ i) (hh : i < 5652) :
    checkRoot i = true :=
  checkBlock_sound (start := 5648) (count := 4) (by decide +kernel) i hl hh
private theorem checked5652_5656 (i : Nat) (hl : 5652 ≤ i) (hh : i < 5656) :
    checkRoot i = true :=
  checkBlock_sound (start := 5652) (count := 4) (by decide +kernel) i hl hh
private theorem checked5648_5656 (i : Nat) (hl : 5648 ≤ i) (hh : i < 5656) :
    checkRoot i = true :=
  replay_split checked5648_5652 checked5652_5656 i hl hh
private theorem checked5656_5660 (i : Nat) (hl : 5656 ≤ i) (hh : i < 5660) :
    checkRoot i = true :=
  checkBlock_sound (start := 5656) (count := 4) (by decide +kernel) i hl hh
private theorem checked5660_5664 (i : Nat) (hl : 5660 ≤ i) (hh : i < 5664) :
    checkRoot i = true :=
  checkBlock_sound (start := 5660) (count := 4) (by decide +kernel) i hl hh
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
  checkBlock_sound (start := 5664) (count := 4) (by decide +kernel) i hl hh
private theorem checked5668_5672 (i : Nat) (hl : 5668 ≤ i) (hh : i < 5672) :
    checkRoot i = true :=
  checkBlock_sound (start := 5668) (count := 4) (by decide +kernel) i hl hh
private theorem checked5664_5672 (i : Nat) (hl : 5664 ≤ i) (hh : i < 5672) :
    checkRoot i = true :=
  replay_split checked5664_5668 checked5668_5672 i hl hh
private theorem checked5672_5676 (i : Nat) (hl : 5672 ≤ i) (hh : i < 5676) :
    checkRoot i = true :=
  checkBlock_sound (start := 5672) (count := 4) (by decide +kernel) i hl hh
private theorem checked5676_5680 (i : Nat) (hl : 5676 ≤ i) (hh : i < 5680) :
    checkRoot i = true :=
  checkBlock_sound (start := 5676) (count := 4) (by decide +kernel) i hl hh
private theorem checked5672_5680 (i : Nat) (hl : 5672 ≤ i) (hh : i < 5680) :
    checkRoot i = true :=
  replay_split checked5672_5676 checked5676_5680 i hl hh
private theorem checked5664_5680 (i : Nat) (hl : 5664 ≤ i) (hh : i < 5680) :
    checkRoot i = true :=
  replay_split checked5664_5672 checked5672_5680 i hl hh
private theorem checked5680_5684 (i : Nat) (hl : 5680 ≤ i) (hh : i < 5684) :
    checkRoot i = true :=
  checkBlock_sound (start := 5680) (count := 4) (by decide +kernel) i hl hh
private theorem checked5684_5688 (i : Nat) (hl : 5684 ≤ i) (hh : i < 5688) :
    checkRoot i = true :=
  checkBlock_sound (start := 5684) (count := 4) (by decide +kernel) i hl hh
private theorem checked5680_5688 (i : Nat) (hl : 5680 ≤ i) (hh : i < 5688) :
    checkRoot i = true :=
  replay_split checked5680_5684 checked5684_5688 i hl hh
private theorem checked5688_5692 (i : Nat) (hl : 5688 ≤ i) (hh : i < 5692) :
    checkRoot i = true :=
  checkBlock_sound (start := 5688) (count := 4) (by decide +kernel) i hl hh
private theorem checked5692_5696 (i : Nat) (hl : 5692 ≤ i) (hh : i < 5696) :
    checkRoot i = true :=
  checkBlock_sound (start := 5692) (count := 4) (by decide +kernel) i hl hh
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
  checkBlock_sound (start := 5696) (count := 4) (by decide +kernel) i hl hh
private theorem checked5700_5704 (i : Nat) (hl : 5700 ≤ i) (hh : i < 5704) :
    checkRoot i = true :=
  checkBlock_sound (start := 5700) (count := 4) (by decide +kernel) i hl hh
private theorem checked5696_5704 (i : Nat) (hl : 5696 ≤ i) (hh : i < 5704) :
    checkRoot i = true :=
  replay_split checked5696_5700 checked5700_5704 i hl hh
private theorem checked5704_5708 (i : Nat) (hl : 5704 ≤ i) (hh : i < 5708) :
    checkRoot i = true :=
  checkBlock_sound (start := 5704) (count := 4) (by decide +kernel) i hl hh
private theorem checked5708_5712 (i : Nat) (hl : 5708 ≤ i) (hh : i < 5712) :
    checkRoot i = true :=
  checkBlock_sound (start := 5708) (count := 4) (by decide +kernel) i hl hh
private theorem checked5704_5712 (i : Nat) (hl : 5704 ≤ i) (hh : i < 5712) :
    checkRoot i = true :=
  replay_split checked5704_5708 checked5708_5712 i hl hh
private theorem checked5696_5712 (i : Nat) (hl : 5696 ≤ i) (hh : i < 5712) :
    checkRoot i = true :=
  replay_split checked5696_5704 checked5704_5712 i hl hh
private theorem checked5712_5716 (i : Nat) (hl : 5712 ≤ i) (hh : i < 5716) :
    checkRoot i = true :=
  checkBlock_sound (start := 5712) (count := 4) (by decide +kernel) i hl hh
private theorem checked5716_5720 (i : Nat) (hl : 5716 ≤ i) (hh : i < 5720) :
    checkRoot i = true :=
  checkBlock_sound (start := 5716) (count := 4) (by decide +kernel) i hl hh
private theorem checked5712_5720 (i : Nat) (hl : 5712 ≤ i) (hh : i < 5720) :
    checkRoot i = true :=
  replay_split checked5712_5716 checked5716_5720 i hl hh
private theorem checked5720_5724 (i : Nat) (hl : 5720 ≤ i) (hh : i < 5724) :
    checkRoot i = true :=
  checkBlock_sound (start := 5720) (count := 4) (by decide +kernel) i hl hh
private theorem checked5724_5728 (i : Nat) (hl : 5724 ≤ i) (hh : i < 5728) :
    checkRoot i = true :=
  checkBlock_sound (start := 5724) (count := 4) (by decide +kernel) i hl hh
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
  checkBlock_sound (start := 5728) (count := 4) (by decide +kernel) i hl hh
private theorem checked5732_5736 (i : Nat) (hl : 5732 ≤ i) (hh : i < 5736) :
    checkRoot i = true :=
  checkBlock_sound (start := 5732) (count := 4) (by decide +kernel) i hl hh
private theorem checked5728_5736 (i : Nat) (hl : 5728 ≤ i) (hh : i < 5736) :
    checkRoot i = true :=
  replay_split checked5728_5732 checked5732_5736 i hl hh
private theorem checked5736_5740 (i : Nat) (hl : 5736 ≤ i) (hh : i < 5740) :
    checkRoot i = true :=
  checkBlock_sound (start := 5736) (count := 4) (by decide +kernel) i hl hh
private theorem checked5740_5744 (i : Nat) (hl : 5740 ≤ i) (hh : i < 5744) :
    checkRoot i = true :=
  checkBlock_sound (start := 5740) (count := 4) (by decide +kernel) i hl hh
private theorem checked5736_5744 (i : Nat) (hl : 5736 ≤ i) (hh : i < 5744) :
    checkRoot i = true :=
  replay_split checked5736_5740 checked5740_5744 i hl hh
private theorem checked5728_5744 (i : Nat) (hl : 5728 ≤ i) (hh : i < 5744) :
    checkRoot i = true :=
  replay_split checked5728_5736 checked5736_5744 i hl hh
private theorem checked5744_5748 (i : Nat) (hl : 5744 ≤ i) (hh : i < 5748) :
    checkRoot i = true :=
  checkBlock_sound (start := 5744) (count := 4) (by decide +kernel) i hl hh
private theorem checked5748_5752 (i : Nat) (hl : 5748 ≤ i) (hh : i < 5752) :
    checkRoot i = true :=
  checkBlock_sound (start := 5748) (count := 4) (by decide +kernel) i hl hh
private theorem checked5744_5752 (i : Nat) (hl : 5744 ≤ i) (hh : i < 5752) :
    checkRoot i = true :=
  replay_split checked5744_5748 checked5748_5752 i hl hh
private theorem checked5752_5756 (i : Nat) (hl : 5752 ≤ i) (hh : i < 5756) :
    checkRoot i = true :=
  checkBlock_sound (start := 5752) (count := 4) (by decide +kernel) i hl hh
private theorem checked5756_5760 (i : Nat) (hl : 5756 ≤ i) (hh : i < 5760) :
    checkRoot i = true :=
  checkBlock_sound (start := 5756) (count := 4) (by decide +kernel) i hl hh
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

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 5632 ≤ i)
    (hh : i < 5760) : AllExtensions (HasWitness edges) 8 (catalog8 i) 5 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked5632_5760 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots5632
