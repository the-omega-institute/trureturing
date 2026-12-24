/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Roots4352
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen
   digest: Check the extension trees for catalog roots starting at 4352. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots4352

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

open YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 5) := #[
  branch [(0, leaf 16360), (1, leaf 19523), (2, leaf 19524), (3, leaf 19525), (7, leaf 19526), (15, leaf 19527)],
  branch [(0, leaf 16333), (1, leaf 19528), (2, leaf 16335), (3, leaf 19529)],
  branch [(0, leaf 16453), (1, leaf 19528), (2, leaf 16455), (3, leaf 19529)],
  branch [(0, leaf 19530), (1, leaf 19531), (2, leaf 19532), (3, leaf 19533), (7, leaf 19534), (15, leaf 19535)],
  branch [(0, leaf 19536), (1, leaf 19528), (2, leaf 19537), (3, leaf 19538), (7, leaf 19539), (15, leaf 19540)],
  branch [(0, leaf 16333), (1, leaf 19528), (2, leaf 16335), (3, leaf 19529)],
  branch [(0, leaf 19541), (1, leaf 19542), (2, leaf 19524), (17, leaf 19543), (49, leaf 19544), (177, branch [(0, leaf 16641), (1, leaf 16642)]), (179, branch [(0, leaf 16641), (1, leaf 16643)]), (181, leaf 19545), (183, leaf 19546), (185, leaf 19547), (187, leaf 19548), (191, leaf 19549), (241, branch [(0, leaf 16641), (1, leaf 16642)]), (243, branch [(0, leaf 16641), (1, leaf 16643)])],
  branch [(0, leaf 16333), (1, leaf 19528), (2, leaf 16335), (3, leaf 19538), (7, leaf 19539), (15, leaf 19527)],
  branch [(0, leaf 19550), (1, leaf 19551), (2, leaf 19532), (3, leaf 19529)],
  branch [(0, leaf 19552), (1, leaf 19523), (2, leaf 19524), (3, leaf 19529)],
  branch [(0, leaf 19553), (1, leaf 19528), (2, leaf 19554), (3, leaf 19529)],
  branch [(0, leaf 19555), (1, leaf 19556), (2, leaf 19557), (3, leaf 19529)],
  branch [(0, leaf 19558), (1, leaf 19559), (2, leaf 19532), (3, leaf 19560), (7, leaf 19561), (15, leaf 19540)],
  branch [(0, leaf 19562), (1, leaf 19523), (2, leaf 19524), (3, leaf 19529)],
  branch [(0, leaf 19536), (1, leaf 19528), (2, leaf 19537), (3, leaf 19529)],
  branch [(0, leaf 16360), (1, leaf 19523), (2, leaf 19524), (3, leaf 19525), (7, leaf 19526), (15, leaf 19527)],
  branch [(0, leaf 16333), (1, leaf 19528), (2, leaf 16335), (3, leaf 19529)],
  branch [(0, leaf 19563), (1, leaf 19551), (3, leaf 19529), (128, leaf 19564)],
  branch [(0, leaf 19565), (1, leaf 19523), (3, leaf 19529), (128, leaf 19566)],
  branch [(0, leaf 19567), (1, leaf 19568), (2, leaf 19569), (3, leaf 19570), (7, leaf 19571), (15, leaf 19572)],
  branch [(0, leaf 19573), (1, leaf 19574), (2, leaf 19569), (3, leaf 19575)],
  branch [(0, leaf 16320), (1, leaf 19576), (2, leaf 19577), (3, leaf 19575)],
  branch [(0, leaf 19567), (1, leaf 19568), (2, leaf 19569), (3, leaf 19570), (7, leaf 19571), (15, leaf 19572)],
  branch [(0, leaf 19578), (1, leaf 19574), (3, leaf 19575), (128, leaf 19579)],
  branch [(0, leaf 19580), (1, leaf 19581), (2, leaf 16383), (3, leaf 19582), (7, leaf 19583), (15, leaf 19436)],
  branch [(0, leaf 16419), (1, leaf 16418), (3, leaf 19584), (7, leaf 19585), (15, leaf 19586), (28, leaf 19472), (29, leaf 19471), (31, leaf 19587), (63, leaf 19588), (127, leaf 19589), (255, leaf 19590)],
  branch [(0, leaf 19591), (1, leaf 19592), (3, leaf 19593), (7, leaf 19594), (15, leaf 19595), (16, leaf 19596)],
  branch [(0, leaf 19597), (1, leaf 19581), (3, leaf 19582), (7, leaf 19583), (15, leaf 19436), (128, leaf 19598)],
  branch [(0, leaf 19599), (1, leaf 19600), (2, leaf 19601), (3, leaf 19602)],
  branch [(0, leaf 19603), (1, leaf 19600), (3, leaf 19602), (64, leaf 16568), (128, leaf 16569)],
  branch [(0, leaf 19604), (1, leaf 19605), (2, leaf 19606), (3, leaf 19607), (5, leaf 19608), (6, leaf 19609), (7, leaf 19610), (11, leaf 19611), (13, leaf 19612), (14, leaf 19613), (15, leaf 19614), (23, leaf 19615), (31, leaf 19616), (55, leaf 19617), (119, leaf 19618), (127, leaf 19619), (183, leaf 19620), (247, branch [(0, leaf 16644), (1, leaf 16645)]), (255, leaf 19621)],
  branch [(0, leaf 19622), (1, leaf 19623), (2, leaf 19624), (3, leaf 19625), (5, leaf 19626), (6, leaf 19627), (7, leaf 19628), (11, leaf 17585), (13, leaf 17587), (14, leaf 17586), (15, leaf 19629), (31, leaf 19630), (63, leaf 19631), (71, leaf 19632), (127, leaf 19619), (199, leaf 19633), (255, leaf 19621)],
  branch [(0, leaf 19634), (1, leaf 19635), (2, leaf 19636), (3, leaf 19637), (7, leaf 19638), (15, leaf 19639)],
  branch [(0, leaf 19640), (1, leaf 19641), (2, leaf 19642), (3, leaf 19643), (5, leaf 19644), (6, leaf 19645), (7, leaf 19646), (11, leaf 19647), (13, leaf 19648), (14, leaf 19649), (15, leaf 19650), (23, leaf 19651), (31, leaf 19652), (55, leaf 19653), (63, leaf 19654), (119, leaf 19655), (127, leaf 19656), (247, leaf 19657), (255, leaf 19658)],
  branch [(0, leaf 16886), (1, leaf 19605), (2, leaf 19659), (3, leaf 19607), (5, leaf 19608), (6, leaf 19660), (7, leaf 19661), (11, leaf 19611), (13, leaf 19612), (14, leaf 19662), (15, leaf 19614), (23, leaf 19663), (31, leaf 19616), (55, leaf 19664), (63, leaf 19665), (119, leaf 19666), (127, leaf 19619), (247, leaf 19667), (255, leaf 19621)],
  branch [(0, leaf 19668), (1, leaf 19635), (2, leaf 19669), (3, leaf 19637), (7, leaf 19638), (15, leaf 19639)],
  branch [(0, leaf 19670), (1, leaf 19635), (2, leaf 19671), (3, leaf 19637), (7, leaf 19638), (15, leaf 19672)],
  branch [(0, leaf 19668), (1, leaf 19673), (2, leaf 19674), (3, leaf 19675), (5, leaf 19676), (6, leaf 19677), (7, leaf 19678), (11, leaf 19611), (13, leaf 19612), (14, leaf 19679), (15, leaf 19614), (23, leaf 19680), (31, leaf 19616), (55, leaf 19681), (63, leaf 19665), (119, leaf 19682), (127, leaf 19619), (247, leaf 19683), (255, leaf 19621)],
  branch [(0, leaf 19684), (1, leaf 19635), (2, leaf 19671), (3, leaf 19637), (7, leaf 19638), (15, leaf 19685)],
  branch [(0, leaf 19686), (1, leaf 16973), (2, leaf 19687), (3, leaf 19688), (7, leaf 19689), (15, leaf 19690)],
  branch [(0, leaf 19691), (1, leaf 19692), (2, leaf 19693), (3, leaf 19694), (6, leaf 19695), (7, leaf 19696), (15, leaf 19629), (17, leaf 19697), (19, leaf 19698), (22, leaf 19699), (23, leaf 19700), (31, leaf 19630), (49, leaf 19701), (51, leaf 19702), (54, leaf 19703), (55, leaf 19704), (63, leaf 19631), (127, leaf 19619), (177, branch [(0, leaf 16646), (1, leaf 16647)]), (179, branch [(0, leaf 16648), (1, leaf 16649)]), (181, branch [(0, leaf 16646), (1, leaf 16650)]), (182, leaf 19705), (183, branch [(0, leaf 16651), (1, leaf 16652), (2, leaf 16653)]), (241, branch [(0, leaf 16646), (1, leaf 16647)]), (243, branch [(0, leaf 16648), (1, leaf 16649)]), (245, branch [(0, leaf 16646), (1, leaf 16650)]), (247, branch [(0, leaf 16651), (1, leaf 16652), (2, leaf 16653)]), (249, leaf 19706), (251, leaf 19707), (255, leaf 19621)],
  branch [(0, leaf 19604), (1, leaf 19635), (2, leaf 19708), (3, leaf 19637), (7, leaf 19638), (15, leaf 19639)],
  branch [(0, leaf 16992), (1, leaf 16993), (2, leaf 19636), (3, leaf 19709), (7, leaf 19710), (15, leaf 19690)],
  branch [(0, leaf 19711), (1, leaf 19712), (2, leaf 19713), (3, leaf 19714), (5, leaf 19715), (6, leaf 19716), (7, leaf 19717), (13, leaf 19648), (14, leaf 19718), (15, leaf 19629), (27, leaf 19647), (31, leaf 19630), (63, leaf 19631), (71, leaf 19655), (127, leaf 19619), (199, leaf 19719), (255, leaf 19621)],
  branch [(0, leaf 17005), (1, leaf 16973), (2, leaf 19669), (3, leaf 19720), (7, leaf 19721), (15, leaf 19690)],
  branch [(0, leaf 19722), (1, leaf 16973), (2, leaf 19671), (3, leaf 19723), (7, leaf 19724), (15, leaf 19690)],
  branch [(0, leaf 16886), (1, leaf 19635), (2, leaf 19687), (3, leaf 19637), (7, leaf 19638), (15, leaf 19639)],
  branch [(0, leaf 19725), (1, leaf 19605), (2, leaf 19726), (3, leaf 19607), (5, leaf 19608), (6, leaf 19727), (7, leaf 19610), (11, leaf 19611), (13, leaf 19612), (15, leaf 19614), (22, leaf 19728), (23, leaf 19615), (31, leaf 19616), (54, leaf 19729), (55, leaf 19617), (118, leaf 19730), (119, leaf 19618), (127, leaf 19619), (183, leaf 19620), (246, branch [(0, leaf 16654), (2, leaf 16655)]), (247, branch [(0, leaf 16656), (2, leaf 16657)]), (254, leaf 19731), (255, leaf 19621)],
  branch [(0, leaf 19668), (1, leaf 19635), (2, leaf 19669), (3, leaf 19637), (7, leaf 19638), (15, leaf 19639)],
  branch [(0, leaf 19703), (1, leaf 19732), (17, leaf 19733), (19, leaf 19734), (23, leaf 19735), (31, leaf 19690), (128, leaf 19736)],
  branch [(0, leaf 17010), (1, leaf 16973), (3, leaf 19688), (7, leaf 19689), (15, leaf 19690), (128, leaf 17011)],
  branch [(0, leaf 19737), (2, leaf 19738), (3, leaf 19637), (7, leaf 19638), (15, leaf 19639), (128, leaf 19739)],
  branch [(0, leaf 19740), (1, leaf 19741), (2, leaf 19742), (17, leaf 19743), (19, leaf 19744), (23, leaf 19745)],
  branch [(0, leaf 19746), (1, leaf 19747), (2, leaf 19748), (3, leaf 19749), (7, leaf 19750)],
  branch [(0, leaf 19751), (1, leaf 19752), (2, leaf 19753), (3, leaf 19754), (7, leaf 19755), (15, leaf 19756)],
  branch [(0, leaf 19757), (1, leaf 19758), (2, leaf 19759), (3, leaf 19760), (7, leaf 19761), (15, leaf 19762)],
  branch [(0, leaf 19763), (1, leaf 19764), (2, leaf 19742), (3, leaf 19765), (7, leaf 19766), (15, leaf 19767)],
  branch [(0, leaf 17621), (1, leaf 19768), (2, leaf 19769), (3, leaf 19770), (7, leaf 19771), (15, leaf 19767)],
  branch [(0, leaf 19772), (1, leaf 19747), (2, leaf 19773), (3, leaf 19749), (7, leaf 19774), (15, leaf 17635)],
  branch [(0, leaf 19746), (1, leaf 19747), (2, leaf 19748), (3, leaf 19749), (7, leaf 19750)],
  branch [(0, leaf 19775), (1, leaf 19768), (2, leaf 19776), (3, leaf 19770), (7, leaf 19771), (15, leaf 19767)],
  branch [(0, leaf 19777), (1, leaf 19752), (2, leaf 19759), (3, leaf 19778), (7, leaf 19779), (15, leaf 19780)],
  branch [(0, leaf 19772), (1, leaf 19781), (2, leaf 19773), (3, leaf 19782), (7, leaf 19783), (15, leaf 19784)],
  branch [(0, leaf 19746), (1, leaf 19768), (2, leaf 19748), (3, leaf 19770), (7, leaf 19771), (15, leaf 19785)],
  branch [(0, leaf 19775), (1, leaf 19781), (2, leaf 19776), (3, leaf 19782), (7, leaf 19786)],
  branch [(0, leaf 19746), (1, leaf 19747), (2, leaf 19748), (3, leaf 19749), (7, leaf 19774), (15, leaf 19787)],
  branch [(0, leaf 19775), (1, leaf 19781), (2, leaf 19776), (3, leaf 19782), (7, leaf 19783), (15, leaf 17657)],
  branch [(0, leaf 19775), (1, leaf 19768), (2, leaf 19788), (3, leaf 19770), (7, leaf 19771), (15, leaf 19789)],
  branch [(0, leaf 19790), (1, leaf 19791), (2, leaf 19792), (3, leaf 19793)],
  branch [(0, leaf 19794), (1, leaf 19795), (2, leaf 19796), (3, leaf 19797), (7, leaf 19786)],
  branch [(0, leaf 19798), (1, leaf 19799), (2, leaf 19753), (3, leaf 17510), (7, leaf 19800), (15, leaf 17635)],
  branch [(0, leaf 19801), (1, leaf 19802), (2, leaf 19742), (3, leaf 19803), (7, leaf 19786)],
  branch [(0, leaf 19804), (1, leaf 19747), (2, leaf 19805), (3, leaf 19793)],
  branch [(0, leaf 19806), (1, leaf 19807), (2, leaf 19796), (3, leaf 19808), (7, leaf 19809), (15, leaf 19767)],
  branch [(0, leaf 19810), (1, leaf 19799), (2, leaf 19753), (3, leaf 17510), (7, leaf 19800), (15, leaf 17635)],
  branch [(0, leaf 19811), (1, leaf 19812), (2, leaf 19759), (3, leaf 19813), (7, leaf 19750)],
  branch [(0, leaf 19814), (1, leaf 19764), (2, leaf 19742), (3, leaf 19765), (7, leaf 19766), (15, leaf 19767)],
  branch [(0, leaf 19815), (1, leaf 19747), (2, leaf 19816), (3, leaf 19793)],
  branch [(0, leaf 19751), (1, leaf 19817), (2, leaf 19753), (3, leaf 19818), (7, leaf 19819), (15, leaf 19820)],
  branch [(0, leaf 19757), (1, leaf 19758), (2, leaf 19759), (3, leaf 19760), (7, leaf 19761), (15, leaf 19762)],
  branch [(0, leaf 19763), (1, leaf 19802), (2, leaf 19742), (3, leaf 19803), (7, leaf 19786)],
  branch [(0, leaf 17621), (1, leaf 19781), (2, leaf 19769), (3, leaf 19782), (7, leaf 19786)],
  branch [(0, leaf 19821), (1, leaf 19802), (2, leaf 19742), (3, leaf 19803), (7, leaf 19822), (15, leaf 19820)],
  branch [(0, leaf 19772), (1, leaf 19747), (2, leaf 19773), (3, leaf 19749), (7, leaf 19774), (15, leaf 17635)],
  branch [(0, leaf 19746), (1, leaf 19747), (2, leaf 19748), (3, leaf 19749), (7, leaf 19750)],
  branch [(0, leaf 19775), (1, leaf 19781), (2, leaf 19776), (3, leaf 19782), (7, leaf 19786)],
  branch [(0, leaf 19823), (1, leaf 19824), (3, leaf 19793), (128, leaf 19825)],
  branch [(0, leaf 19826), (1, leaf 19791), (3, leaf 19793), (128, leaf 19827)],
  branch [(0, leaf 19828), (1, leaf 19795), (3, leaf 19797), (7, leaf 19786), (128, leaf 19829)],
  branch [(0, leaf 19830), (1, leaf 19802), (3, leaf 19803), (7, leaf 19786), (128, leaf 19831)],
  branch [(0, leaf 19832), (2, leaf 19833), (3, leaf 19793), (128, leaf 19834)],
  branch [(0, leaf 19835), (1, leaf 17059), (2, leaf 19836), (3, leaf 19837), (7, leaf 19838), (15, leaf 19839)],
  branch [(0, leaf 17058), (1, leaf 17059), (2, leaf 19836), (3, leaf 19840)],
  branch [(0, leaf 19841), (1, leaf 17047), (2, leaf 19842), (3, leaf 17068)],
  branch [(0, leaf 19777), (1, leaf 17067), (2, leaf 19759), (3, leaf 17074), (7, leaf 17075), (15, leaf 19843)],
  branch [(0, leaf 19844), (1, leaf 17047), (2, leaf 19845), (3, leaf 17049), (7, leaf 17050), (15, leaf 16840)],
  branch [(0, leaf 19846), (1, leaf 19847), (2, leaf 19848), (17, leaf 19849), (19, leaf 19850)],
  branch [(0, leaf 19746), (1, leaf 17047), (2, leaf 19748), (3, leaf 17068)],
  branch [(0, leaf 19851), (1, leaf 17078), (2, leaf 19852), (3, leaf 17080), (7, leaf 17081), (15, leaf 17082)],
  branch [(0, leaf 19777), (1, leaf 17067), (2, leaf 19759), (3, leaf 17074), (7, leaf 17075), (15, leaf 19843)],
  branch [(0, leaf 19853), (1, leaf 17070), (2, leaf 19848), (3, leaf 19854), (7, leaf 19855), (15, leaf 19839)],
  branch [(0, leaf 19841), (1, leaf 17047), (2, leaf 19842), (3, leaf 17049), (7, leaf 17050), (15, leaf 16840)],
  branch [(0, leaf 19846), (1, leaf 17091), (2, leaf 19848), (3, leaf 17092), (7, leaf 17093), (15, leaf 19856)],
  branch [(0, leaf 19746), (1, leaf 17047), (2, leaf 19748), (3, leaf 17068)],
  branch [(0, leaf 19857), (1, leaf 17078), (2, leaf 19858), (3, leaf 17080), (7, leaf 17081), (15, leaf 17094)],
  branch [(0, leaf 19846), (1, leaf 19847), (2, leaf 19848), (17, leaf 19859), (49, leaf 19860), (177, leaf 19861), (179, leaf 17044), (183, leaf 17045), (191, leaf 17052)],
  branch [(0, leaf 19746), (1, leaf 17047), (2, leaf 19748), (3, leaf 17049), (7, leaf 17050), (15, leaf 17076)],
  branch [(0, leaf 19857), (1, leaf 17078), (2, leaf 19862), (3, leaf 17080), (7, leaf 17081), (15, leaf 17095)],
  branch [(0, leaf 19863), (1, leaf 17084), (2, leaf 19864), (3, leaf 17068)],
  branch [(0, leaf 19865), (1, leaf 17063), (2, leaf 19866), (3, leaf 17064), (7, leaf 17065), (15, leaf 19843)],
  branch [(0, leaf 19867), (1, leaf 17067), (2, leaf 19759), (3, leaf 17068)],
  branch [(0, leaf 19844), (1, leaf 17047), (2, leaf 19845), (3, leaf 17068)],
  branch [(0, leaf 17058), (1, leaf 17088), (2, leaf 19836), (3, leaf 19868), (7, leaf 17090), (15, leaf 19856)],
  branch [(0, leaf 19869), (1, leaf 17063), (2, leaf 19864), (3, leaf 17064), (7, leaf 17065), (15, leaf 19843)],
  branch [(0, leaf 17066), (1, leaf 17067), (2, leaf 19759), (3, leaf 17068)],
  branch [(0, leaf 19870), (1, leaf 17091), (2, leaf 19848), (3, leaf 17092), (7, leaf 17093), (15, leaf 19856)],
  branch [(0, leaf 19841), (1, leaf 17047), (2, leaf 19842), (3, leaf 17068)],
  branch [(0, leaf 19871), (1, leaf 17047), (2, leaf 19872), (3, leaf 17049), (7, leaf 17050), (15, leaf 16840)],
  branch [(0, leaf 19846), (1, leaf 17091), (2, leaf 19848), (3, leaf 17092), (7, leaf 17093), (15, leaf 19856)],
  branch [(0, leaf 19746), (1, leaf 17047), (2, leaf 19748), (3, leaf 17068)],
  branch [(0, leaf 19873), (1, leaf 19874), (3, leaf 17068), (128, leaf 19875)],
  branch [(0, leaf 19876), (1, leaf 17084), (3, leaf 17068), (128, leaf 19877)],
  branch [(0, leaf 19878), (2, leaf 19872), (3, leaf 17068), (128, leaf 19879)],
  branch [(0, leaf 17498), (1, leaf 17499), (2, leaf 19880), (3, leaf 17501)],
  branch [(0, leaf 19804), (1, leaf 17499), (2, leaf 19805), (3, leaf 17503), (7, leaf 17504), (15, leaf 17505)],
  branch [(0, leaf 19863), (1, leaf 17506), (2, leaf 19881), (3, leaf 17501)],
  branch [(0, leaf 19804), (1, leaf 17499), (2, leaf 19805), (3, leaf 17501)],
  branch [(0, leaf 17517), (1, leaf 17518), (2, leaf 19882), (3, leaf 17520), (7, leaf 17521), (15, leaf 19883)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 5 8 (catalog8 i) (roots.getD (i - 4352) (leaf 0))

private theorem checked4352_4356 (i : Nat) (hl : 4352 ≤ i) (hh : i < 4356) :
    checkRoot i = true :=
  checkBlock_sound (start := 4352) (count := 4) (by decide +kernel) i hl hh
private theorem checked4356_4360 (i : Nat) (hl : 4356 ≤ i) (hh : i < 4360) :
    checkRoot i = true :=
  checkBlock_sound (start := 4356) (count := 4) (by decide +kernel) i hl hh
private theorem checked4352_4360 (i : Nat) (hl : 4352 ≤ i) (hh : i < 4360) :
    checkRoot i = true :=
  replay_split checked4352_4356 checked4356_4360 i hl hh
private theorem checked4360_4364 (i : Nat) (hl : 4360 ≤ i) (hh : i < 4364) :
    checkRoot i = true :=
  checkBlock_sound (start := 4360) (count := 4) (by decide +kernel) i hl hh
private theorem checked4364_4368 (i : Nat) (hl : 4364 ≤ i) (hh : i < 4368) :
    checkRoot i = true :=
  checkBlock_sound (start := 4364) (count := 4) (by decide +kernel) i hl hh
private theorem checked4360_4368 (i : Nat) (hl : 4360 ≤ i) (hh : i < 4368) :
    checkRoot i = true :=
  replay_split checked4360_4364 checked4364_4368 i hl hh
private theorem checked4352_4368 (i : Nat) (hl : 4352 ≤ i) (hh : i < 4368) :
    checkRoot i = true :=
  replay_split checked4352_4360 checked4360_4368 i hl hh
private theorem checked4368_4372 (i : Nat) (hl : 4368 ≤ i) (hh : i < 4372) :
    checkRoot i = true :=
  checkBlock_sound (start := 4368) (count := 4) (by decide +kernel) i hl hh
private theorem checked4372_4376 (i : Nat) (hl : 4372 ≤ i) (hh : i < 4376) :
    checkRoot i = true :=
  checkBlock_sound (start := 4372) (count := 4) (by decide +kernel) i hl hh
private theorem checked4368_4376 (i : Nat) (hl : 4368 ≤ i) (hh : i < 4376) :
    checkRoot i = true :=
  replay_split checked4368_4372 checked4372_4376 i hl hh
private theorem checked4376_4380 (i : Nat) (hl : 4376 ≤ i) (hh : i < 4380) :
    checkRoot i = true :=
  checkBlock_sound (start := 4376) (count := 4) (by decide +kernel) i hl hh
private theorem checked4380_4384 (i : Nat) (hl : 4380 ≤ i) (hh : i < 4384) :
    checkRoot i = true :=
  checkBlock_sound (start := 4380) (count := 4) (by decide +kernel) i hl hh
private theorem checked4376_4384 (i : Nat) (hl : 4376 ≤ i) (hh : i < 4384) :
    checkRoot i = true :=
  replay_split checked4376_4380 checked4380_4384 i hl hh
private theorem checked4368_4384 (i : Nat) (hl : 4368 ≤ i) (hh : i < 4384) :
    checkRoot i = true :=
  replay_split checked4368_4376 checked4376_4384 i hl hh
private theorem checked4352_4384 (i : Nat) (hl : 4352 ≤ i) (hh : i < 4384) :
    checkRoot i = true :=
  replay_split checked4352_4368 checked4368_4384 i hl hh
private theorem checked4384_4388 (i : Nat) (hl : 4384 ≤ i) (hh : i < 4388) :
    checkRoot i = true :=
  checkBlock_sound (start := 4384) (count := 4) (by decide +kernel) i hl hh
private theorem checked4388_4392 (i : Nat) (hl : 4388 ≤ i) (hh : i < 4392) :
    checkRoot i = true :=
  checkBlock_sound (start := 4388) (count := 4) (by decide +kernel) i hl hh
private theorem checked4384_4392 (i : Nat) (hl : 4384 ≤ i) (hh : i < 4392) :
    checkRoot i = true :=
  replay_split checked4384_4388 checked4388_4392 i hl hh
private theorem checked4392_4396 (i : Nat) (hl : 4392 ≤ i) (hh : i < 4396) :
    checkRoot i = true :=
  checkBlock_sound (start := 4392) (count := 4) (by decide +kernel) i hl hh
private theorem checked4396_4400 (i : Nat) (hl : 4396 ≤ i) (hh : i < 4400) :
    checkRoot i = true :=
  checkBlock_sound (start := 4396) (count := 4) (by decide +kernel) i hl hh
private theorem checked4392_4400 (i : Nat) (hl : 4392 ≤ i) (hh : i < 4400) :
    checkRoot i = true :=
  replay_split checked4392_4396 checked4396_4400 i hl hh
private theorem checked4384_4400 (i : Nat) (hl : 4384 ≤ i) (hh : i < 4400) :
    checkRoot i = true :=
  replay_split checked4384_4392 checked4392_4400 i hl hh
private theorem checked4400_4404 (i : Nat) (hl : 4400 ≤ i) (hh : i < 4404) :
    checkRoot i = true :=
  checkBlock_sound (start := 4400) (count := 4) (by decide +kernel) i hl hh
private theorem checked4404_4408 (i : Nat) (hl : 4404 ≤ i) (hh : i < 4408) :
    checkRoot i = true :=
  checkBlock_sound (start := 4404) (count := 4) (by decide +kernel) i hl hh
private theorem checked4400_4408 (i : Nat) (hl : 4400 ≤ i) (hh : i < 4408) :
    checkRoot i = true :=
  replay_split checked4400_4404 checked4404_4408 i hl hh
private theorem checked4408_4412 (i : Nat) (hl : 4408 ≤ i) (hh : i < 4412) :
    checkRoot i = true :=
  checkBlock_sound (start := 4408) (count := 4) (by decide +kernel) i hl hh
private theorem checked4412_4416 (i : Nat) (hl : 4412 ≤ i) (hh : i < 4416) :
    checkRoot i = true :=
  checkBlock_sound (start := 4412) (count := 4) (by decide +kernel) i hl hh
private theorem checked4408_4416 (i : Nat) (hl : 4408 ≤ i) (hh : i < 4416) :
    checkRoot i = true :=
  replay_split checked4408_4412 checked4412_4416 i hl hh
private theorem checked4400_4416 (i : Nat) (hl : 4400 ≤ i) (hh : i < 4416) :
    checkRoot i = true :=
  replay_split checked4400_4408 checked4408_4416 i hl hh
private theorem checked4384_4416 (i : Nat) (hl : 4384 ≤ i) (hh : i < 4416) :
    checkRoot i = true :=
  replay_split checked4384_4400 checked4400_4416 i hl hh
private theorem checked4352_4416 (i : Nat) (hl : 4352 ≤ i) (hh : i < 4416) :
    checkRoot i = true :=
  replay_split checked4352_4384 checked4384_4416 i hl hh
private theorem checked4416_4420 (i : Nat) (hl : 4416 ≤ i) (hh : i < 4420) :
    checkRoot i = true :=
  checkBlock_sound (start := 4416) (count := 4) (by decide +kernel) i hl hh
private theorem checked4420_4424 (i : Nat) (hl : 4420 ≤ i) (hh : i < 4424) :
    checkRoot i = true :=
  checkBlock_sound (start := 4420) (count := 4) (by decide +kernel) i hl hh
private theorem checked4416_4424 (i : Nat) (hl : 4416 ≤ i) (hh : i < 4424) :
    checkRoot i = true :=
  replay_split checked4416_4420 checked4420_4424 i hl hh
private theorem checked4424_4428 (i : Nat) (hl : 4424 ≤ i) (hh : i < 4428) :
    checkRoot i = true :=
  checkBlock_sound (start := 4424) (count := 4) (by decide +kernel) i hl hh
private theorem checked4428_4432 (i : Nat) (hl : 4428 ≤ i) (hh : i < 4432) :
    checkRoot i = true :=
  checkBlock_sound (start := 4428) (count := 4) (by decide +kernel) i hl hh
private theorem checked4424_4432 (i : Nat) (hl : 4424 ≤ i) (hh : i < 4432) :
    checkRoot i = true :=
  replay_split checked4424_4428 checked4428_4432 i hl hh
private theorem checked4416_4432 (i : Nat) (hl : 4416 ≤ i) (hh : i < 4432) :
    checkRoot i = true :=
  replay_split checked4416_4424 checked4424_4432 i hl hh
private theorem checked4432_4436 (i : Nat) (hl : 4432 ≤ i) (hh : i < 4436) :
    checkRoot i = true :=
  checkBlock_sound (start := 4432) (count := 4) (by decide +kernel) i hl hh
private theorem checked4436_4440 (i : Nat) (hl : 4436 ≤ i) (hh : i < 4440) :
    checkRoot i = true :=
  checkBlock_sound (start := 4436) (count := 4) (by decide +kernel) i hl hh
private theorem checked4432_4440 (i : Nat) (hl : 4432 ≤ i) (hh : i < 4440) :
    checkRoot i = true :=
  replay_split checked4432_4436 checked4436_4440 i hl hh
private theorem checked4440_4444 (i : Nat) (hl : 4440 ≤ i) (hh : i < 4444) :
    checkRoot i = true :=
  checkBlock_sound (start := 4440) (count := 4) (by decide +kernel) i hl hh
private theorem checked4444_4448 (i : Nat) (hl : 4444 ≤ i) (hh : i < 4448) :
    checkRoot i = true :=
  checkBlock_sound (start := 4444) (count := 4) (by decide +kernel) i hl hh
private theorem checked4440_4448 (i : Nat) (hl : 4440 ≤ i) (hh : i < 4448) :
    checkRoot i = true :=
  replay_split checked4440_4444 checked4444_4448 i hl hh
private theorem checked4432_4448 (i : Nat) (hl : 4432 ≤ i) (hh : i < 4448) :
    checkRoot i = true :=
  replay_split checked4432_4440 checked4440_4448 i hl hh
private theorem checked4416_4448 (i : Nat) (hl : 4416 ≤ i) (hh : i < 4448) :
    checkRoot i = true :=
  replay_split checked4416_4432 checked4432_4448 i hl hh
private theorem checked4448_4452 (i : Nat) (hl : 4448 ≤ i) (hh : i < 4452) :
    checkRoot i = true :=
  checkBlock_sound (start := 4448) (count := 4) (by decide +kernel) i hl hh
private theorem checked4452_4456 (i : Nat) (hl : 4452 ≤ i) (hh : i < 4456) :
    checkRoot i = true :=
  checkBlock_sound (start := 4452) (count := 4) (by decide +kernel) i hl hh
private theorem checked4448_4456 (i : Nat) (hl : 4448 ≤ i) (hh : i < 4456) :
    checkRoot i = true :=
  replay_split checked4448_4452 checked4452_4456 i hl hh
private theorem checked4456_4460 (i : Nat) (hl : 4456 ≤ i) (hh : i < 4460) :
    checkRoot i = true :=
  checkBlock_sound (start := 4456) (count := 4) (by decide +kernel) i hl hh
private theorem checked4460_4464 (i : Nat) (hl : 4460 ≤ i) (hh : i < 4464) :
    checkRoot i = true :=
  checkBlock_sound (start := 4460) (count := 4) (by decide +kernel) i hl hh
private theorem checked4456_4464 (i : Nat) (hl : 4456 ≤ i) (hh : i < 4464) :
    checkRoot i = true :=
  replay_split checked4456_4460 checked4460_4464 i hl hh
private theorem checked4448_4464 (i : Nat) (hl : 4448 ≤ i) (hh : i < 4464) :
    checkRoot i = true :=
  replay_split checked4448_4456 checked4456_4464 i hl hh
private theorem checked4464_4468 (i : Nat) (hl : 4464 ≤ i) (hh : i < 4468) :
    checkRoot i = true :=
  checkBlock_sound (start := 4464) (count := 4) (by decide +kernel) i hl hh
private theorem checked4468_4472 (i : Nat) (hl : 4468 ≤ i) (hh : i < 4472) :
    checkRoot i = true :=
  checkBlock_sound (start := 4468) (count := 4) (by decide +kernel) i hl hh
private theorem checked4464_4472 (i : Nat) (hl : 4464 ≤ i) (hh : i < 4472) :
    checkRoot i = true :=
  replay_split checked4464_4468 checked4468_4472 i hl hh
private theorem checked4472_4476 (i : Nat) (hl : 4472 ≤ i) (hh : i < 4476) :
    checkRoot i = true :=
  checkBlock_sound (start := 4472) (count := 4) (by decide +kernel) i hl hh
private theorem checked4476_4480 (i : Nat) (hl : 4476 ≤ i) (hh : i < 4480) :
    checkRoot i = true :=
  checkBlock_sound (start := 4476) (count := 4) (by decide +kernel) i hl hh
private theorem checked4472_4480 (i : Nat) (hl : 4472 ≤ i) (hh : i < 4480) :
    checkRoot i = true :=
  replay_split checked4472_4476 checked4476_4480 i hl hh
private theorem checked4464_4480 (i : Nat) (hl : 4464 ≤ i) (hh : i < 4480) :
    checkRoot i = true :=
  replay_split checked4464_4472 checked4472_4480 i hl hh
private theorem checked4448_4480 (i : Nat) (hl : 4448 ≤ i) (hh : i < 4480) :
    checkRoot i = true :=
  replay_split checked4448_4464 checked4464_4480 i hl hh
private theorem checked4416_4480 (i : Nat) (hl : 4416 ≤ i) (hh : i < 4480) :
    checkRoot i = true :=
  replay_split checked4416_4448 checked4448_4480 i hl hh
private theorem checked4352_4480 (i : Nat) (hl : 4352 ≤ i) (hh : i < 4480) :
    checkRoot i = true :=
  replay_split checked4352_4416 checked4416_4480 i hl hh

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 4352 ≤ i)
    (hh : i < 4480) : AllExtensions (HasWitness edges) 8 (catalog8 i) 5 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked4352_4480 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots4352
