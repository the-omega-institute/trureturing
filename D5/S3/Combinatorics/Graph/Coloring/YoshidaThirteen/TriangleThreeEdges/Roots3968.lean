/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Roots3968
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen
   digest: Check the extension trees for catalog roots starting at 3968. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots3968

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

open YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 5) := #[
  branch [(0, leaf 18537), (1, leaf 18538), (2, leaf 18539), (3, leaf 18540), (7, leaf 18541), (15, leaf 18542)],
  branch [(0, leaf 18543), (1, leaf 18544), (2, leaf 18545), (3, leaf 18546), (5, leaf 18547), (6, leaf 18548), (7, leaf 18549), (13, leaf 18527), (14, leaf 18528), (15, leaf 18550), (27, leaf 18530), (31, leaf 18551), (39, leaf 18552), (63, leaf 18553), (127, leaf 18554), (255, leaf 18555)],
  branch [(0, leaf 18556), (1, leaf 18557), (2, leaf 18558), (3, leaf 18559), (5, leaf 18547), (6, leaf 18560), (7, leaf 18561), (11, leaf 18562), (13, leaf 18527), (14, leaf 18563), (15, leaf 18564), (23, leaf 16967), (31, leaf 18565), (55, leaf 18566), (63, leaf 18567), (119, leaf 18568), (127, leaf 18534), (247, leaf 18569), (255, leaf 18536)],
  branch [(0, leaf 18570), (1, leaf 18571), (2, leaf 18572), (3, leaf 18573), (5, leaf 18574), (6, leaf 18575), (7, leaf 18576), (15, leaf 18577), (31, leaf 18578), (35, leaf 18579), (37, leaf 18580), (38, leaf 18581), (39, leaf 18582), (63, leaf 18583), (99, leaf 18584), (101, leaf 18585), (102, leaf 18586), (103, leaf 18587), (127, leaf 18554), (253, leaf 18588), (254, leaf 18589), (255, leaf 18555)],
  branch [(0, leaf 18590), (1, leaf 18591), (2, leaf 18592), (3, leaf 18540), (7, leaf 18593), (15, leaf 18542)],
  branch [(0, leaf 18594), (1, leaf 18520), (2, leaf 18521), (3, leaf 18522), (7, leaf 18523), (15, leaf 18595)],
  branch [(0, leaf 18596), (1, leaf 18557), (2, leaf 18597), (3, leaf 18546), (5, leaf 18547), (6, leaf 18548), (7, leaf 18598), (13, leaf 18527), (14, leaf 18528), (15, leaf 18529), (27, leaf 18530), (31, leaf 18531), (63, leaf 18533), (127, leaf 18534), (135, leaf 18599), (255, leaf 18536)],
  branch [(0, leaf 18600), (1, leaf 18538), (2, leaf 18539), (3, leaf 18601), (7, leaf 18541), (15, leaf 18542)],
  branch [(0, leaf 18602), (1, leaf 18603), (2, leaf 18604), (3, leaf 18605), (7, leaf 18606), (15, leaf 18542)],
  branch [(0, leaf 18543), (1, leaf 18544), (2, leaf 18545), (3, leaf 18573), (5, leaf 18607), (6, leaf 18608), (7, leaf 18552), (15, leaf 18550), (31, leaf 18551), (59, leaf 18530), (61, leaf 18527), (62, leaf 18528), (63, leaf 18553), (127, leaf 18554), (255, leaf 18555)],
  branch [(0, leaf 18570), (1, leaf 18538), (2, leaf 18539), (3, leaf 18522), (7, leaf 18541), (15, leaf 18595)],
  branch [(0, leaf 18609), (1, leaf 18603), (3, leaf 18601), (7, leaf 18610), (15, leaf 18542), (128, leaf 18611)],
  branch [(0, leaf 18612), (1, leaf 18520), (3, leaf 18522), (7, leaf 18523), (15, leaf 18595), (128, leaf 18613)],
  branch [(0, leaf 18614), (1, leaf 18615), (3, leaf 18616), (7, leaf 18617), (23, leaf 18618), (55, leaf 18619), (119, leaf 18620), (148, leaf 18621), (149, leaf 18622), (151, leaf 18623), (183, leaf 18624), (247, branch [(0, leaf 16538), (1, leaf 16539), (32, leaf 16540)]), (255, leaf 18536)],
  branch [(0, leaf 18620), (128, branch [(0, leaf 16541), (1, leaf 16542), (3, leaf 16543), (7, leaf 16544), (15, leaf 16545)]), (129, branch [(0, leaf 16546), (1, leaf 16547), (3, leaf 16548), (7, leaf 16549), (15, leaf 16550)]), (130, branch [(0, leaf 16551), (1, leaf 16552), (3, leaf 16553), (7, leaf 16554), (15, leaf 16555)]), (131, branch [(0, leaf 16556), (1, leaf 16547), (3, leaf 16557), (7, leaf 16558), (15, leaf 16550)]), (132, branch [(0, leaf 16559), (1, leaf 16560), (3, leaf 16561), (7, leaf 16562), (15, leaf 16563)]), (133, branch [(0, leaf 16546), (1, leaf 16564), (3, leaf 16548), (7, leaf 16549), (15, leaf 16550)]), (134, branch [(0, leaf 16565), (1, leaf 16552), (3, leaf 16553), (7, leaf 16554), (15, leaf 16555)]), (135, branch [(0, leaf 16566), (1, leaf 16564), (3, leaf 16557), (7, leaf 16567), (15, leaf 16550)]), (136, leaf 18625), (144, branch [(0, leaf 16568), (1, leaf 16569)]), (145, leaf 18626), (146, leaf 18627), (148, branch [(0, leaf 16559), (1, leaf 16570)]), (160, branch [(0, leaf 16571), (1, leaf 16572)]), (161, leaf 18628), (162, leaf 18629), (164, leaf 18630), (176, branch [(0, leaf 16568), (1, leaf 16573)]), (192, branch [(0, leaf 16574), (1, leaf 16575)]), (193, leaf 18631), (194, leaf 18632), (196, leaf 18633), (208, branch [(0, leaf 16568), (1, leaf 16576)]), (224, branch [(0, leaf 16571), (1, leaf 16577)]), (240, branch [(0, leaf 16568), (1, leaf 16573)])],
  branch [(0, leaf 18634), (1, leaf 18635), (2, leaf 18636), (3, leaf 18637), (7, leaf 18638), (15, leaf 18639), (31, leaf 18640)],
  branch [(0, leaf 18641), (1, leaf 18642), (2, leaf 18643), (3, leaf 18644), (7, leaf 18645), (15, leaf 18646)],
  branch [(0, leaf 18647), (1, leaf 18648), (2, leaf 18643), (3, leaf 18649), (7, leaf 18650), (15, leaf 18651), (31, leaf 18652), (63, leaf 18653), (127, leaf 18654), (255, leaf 18655)],
  branch [(0, leaf 18656), (1, leaf 18657), (2, leaf 18658), (3, leaf 18637), (7, leaf 18659)],
  branch [(0, leaf 18660), (1, leaf 18657), (2, leaf 18661), (3, leaf 18662), (7, leaf 18663)],
  branch [(0, leaf 18656), (1, leaf 18657), (2, leaf 18658), (3, leaf 18664), (7, leaf 18665), (15, leaf 18666)],
  branch [(0, leaf 18667), (1, leaf 18668), (2, leaf 18669), (3, leaf 18670), (7, leaf 18671)],
  branch [(0, leaf 18660), (1, leaf 18657), (2, leaf 18661), (3, leaf 18662), (7, leaf 18672), (15, leaf 18673)],
  branch [(0, leaf 18667), (1, leaf 18668), (2, leaf 18669), (3, leaf 18670), (7, leaf 18674), (15, leaf 18675)],
  branch [(0, leaf 18676), (1, leaf 18677), (2, leaf 18678), (3, leaf 18679), (7, leaf 18680)],
  branch [(0, leaf 18681), (1, leaf 18682), (2, leaf 18636), (3, leaf 18683), (7, leaf 18671)],
  branch [(0, leaf 18684), (1, leaf 18642), (2, leaf 18643), (3, leaf 18644), (7, leaf 18645), (15, leaf 18646)],
  branch [(0, leaf 18685), (1, leaf 18686), (2, leaf 18658), (3, leaf 18687), (7, leaf 18680)],
  branch [(0, leaf 18688), (1, leaf 18689), (2, leaf 18661), (3, leaf 18690), (7, leaf 18671)],
  branch [(0, leaf 18647), (1, leaf 18648), (2, leaf 18643), (3, leaf 18649), (7, leaf 18650), (15, leaf 18691)],
  branch [(0, leaf 17652), (1, leaf 18689), (2, leaf 18661), (3, leaf 18690), (7, leaf 18671)],
  branch [(0, leaf 18692), (1, leaf 18686), (3, leaf 18687), (7, leaf 18693), (15, leaf 18694), (16, leaf 18695)],
  branch [(0, leaf 18696), (1, leaf 18689), (2, leaf 18661), (3, leaf 18690), (7, leaf 18697), (15, leaf 18675)],
  branch [(0, leaf 18667), (1, leaf 18668), (2, leaf 18669), (3, leaf 18670), (7, leaf 18671)],
  branch [(0, leaf 18698), (1, leaf 18699), (3, leaf 18700), (7, leaf 18680), (128, leaf 18701)],
  branch [(0, leaf 18702), (1, leaf 18682), (3, leaf 18683), (7, leaf 18671), (128, leaf 18703)],
  branch [(0, leaf 18704), (1, leaf 18642), (3, leaf 18644), (7, leaf 18645), (15, leaf 18646), (128, leaf 18705)],
  branch [(0, leaf 18706), (1, leaf 18689), (3, leaf 18690), (7, leaf 18671), (128, leaf 18707)],
  branch [(0, leaf 18708), (128, branch [(0, leaf 16578), (1, leaf 16579), (3, leaf 16580), (7, leaf 16581)]), (129, leaf 18709), (130, leaf 18710), (132, leaf 18711), (136, leaf 18712), (144, branch [(0, leaf 16582), (1, leaf 16583)]), (160, branch [(0, leaf 16584), (1, leaf 16585)]), (176, branch [(0, leaf 16582), (1, leaf 16583)]), (192, branch [(0, leaf 16586), (1, leaf 16587)]), (208, branch [(0, leaf 16582), (1, leaf 16583)]), (224, branch [(0, leaf 16584), (1, leaf 16585)]), (240, branch [(0, leaf 16582), (1, leaf 16583)])],
  branch [(0, leaf 18713), (1, leaf 18714), (2, leaf 18715), (3, leaf 18637), (7, leaf 18716), (15, leaf 18717), (31, leaf 18718)],
  branch [(0, leaf 18684), (1, leaf 18719), (2, leaf 17509), (3, leaf 18720), (7, leaf 18721), (15, leaf 18722)],
  branch [(0, leaf 18685), (1, leaf 18723), (2, leaf 18724), (3, leaf 18637), (7, leaf 18725)],
  branch [(0, leaf 18676), (1, leaf 18726), (2, leaf 18727), (3, leaf 18728)],
  branch [(0, leaf 18681), (1, leaf 18729), (2, leaf 18715), (3, leaf 18730)],
  branch [(0, leaf 18684), (1, leaf 18731), (2, leaf 17509), (3, leaf 18732), (7, leaf 18733), (15, leaf 18734)],
  branch [(0, leaf 18685), (1, leaf 18735), (2, leaf 18724), (3, leaf 18728)],
  branch [(0, leaf 18736), (1, leaf 18737), (2, leaf 18738), (3, leaf 18730)],
  branch [(0, leaf 18713), (1, leaf 18739), (2, leaf 18715), (3, leaf 18740), (7, leaf 18741), (15, leaf 18742)],
  branch [(0, leaf 18743), (1, leaf 18731), (3, leaf 18732), (7, leaf 18733), (15, leaf 18734), (64, leaf 17524)],
  branch [(0, leaf 18744), (1, leaf 18735), (3, leaf 18728), (64, leaf 18745)],
  branch [(0, leaf 18746), (1, leaf 18747), (3, leaf 18748), (7, leaf 18749), (15, leaf 18742), (64, leaf 18745)],
  branch [(0, leaf 18750), (1, leaf 18735), (3, leaf 18751), (7, leaf 18752), (15, leaf 18734), (64, leaf 18745)],
  branch [(0, leaf 18753), (1, leaf 18754), (2, leaf 18738), (3, leaf 18755), (7, leaf 18756), (15, leaf 18742)],
  branch [(0, leaf 18757), (1, leaf 18758), (3, leaf 18728), (128, leaf 18759)],
  branch [(0, leaf 18760), (1, leaf 18726), (3, leaf 18728), (128, leaf 18761)],
  branch [(0, leaf 18762), (1, leaf 18729), (3, leaf 18730), (128, leaf 18763)],
  branch [(0, leaf 18764), (1, leaf 18731), (3, leaf 18732), (7, leaf 18733), (15, leaf 18734), (64, leaf 17524), (128, leaf 18765)],
  branch [(0, leaf 18766), (1, leaf 18735), (3, leaf 18728), (64, leaf 18745), (128, leaf 18767)],
  branch [(0, leaf 18768), (1, leaf 18737), (3, leaf 18730), (128, leaf 18769)],
  branch [(0, leaf 18770), (128, branch [(0, leaf 16588), (1, leaf 16589)]), (129, leaf 18771), (130, leaf 18772), (132, leaf 18773), (136, leaf 18774), (144, branch [(0, leaf 16590), (1, leaf 16591)]), (160, branch [(0, leaf 16592), (1, leaf 16593)]), (176, branch [(0, leaf 16590), (1, leaf 16591)]), (192, branch [(0, leaf 16594), (1, leaf 16595)]), (208, branch [(0, leaf 16590), (1, leaf 16591)]), (224, branch [(0, leaf 16592), (1, leaf 16593)]), (240, branch [(0, leaf 16590), (1, leaf 16591)])],
  branch [(0, leaf 18519), (1, leaf 18775), (2, leaf 18521), (3, leaf 18776), (7, leaf 18777), (15, leaf 18778)],
  branch [(0, leaf 17579), (1, leaf 18779), (2, leaf 18780), (3, leaf 18781), (5, leaf 18782), (6, leaf 18783), (7, leaf 18549), (11, leaf 18784), (13, leaf 18785), (14, leaf 18786), (15, leaf 18787), (31, leaf 18788), (39, leaf 18789), (63, leaf 18790), (127, leaf 18791), (255, leaf 18792)],
  branch [(0, leaf 18793), (1, leaf 18794), (2, leaf 18795), (3, leaf 18796), (7, leaf 18797), (15, leaf 18778)],
  branch [(0, leaf 18594), (1, leaf 18775), (2, leaf 18521), (3, leaf 18776), (7, leaf 18777), (15, leaf 18778)],
  branch [(0, leaf 18798), (1, leaf 18799), (2, leaf 18800), (3, leaf 18801), (5, leaf 18802), (6, leaf 18803), (7, leaf 18598), (13, leaf 18804), (14, leaf 18805), (15, leaf 18787), (27, leaf 18806), (31, leaf 18788), (63, leaf 18790), (127, leaf 18791), (135, leaf 18807), (255, leaf 18792)],
  branch [(0, leaf 18808), (1, leaf 17570), (2, leaf 18795), (3, leaf 17571), (7, leaf 17572), (15, leaf 18778)],
  branch [(0, leaf 17204), (1, leaf 18809), (2, leaf 18604), (3, leaf 17574), (7, leaf 18810), (15, leaf 18778)],
  branch [(0, leaf 18811), (1, leaf 17570), (2, leaf 18521), (3, leaf 17571), (7, leaf 17572), (15, leaf 18778)],
  branch [(0, leaf 18609), (1, leaf 18812), (3, leaf 18813), (7, leaf 18814), (15, leaf 18778), (128, leaf 18611)],
  branch [(0, leaf 18612), (1, leaf 18775), (3, leaf 18776), (7, leaf 18777), (15, leaf 18778), (128, leaf 18613)],
  branch [(0, leaf 18634), (1, leaf 18815), (2, leaf 18636), (3, leaf 18816)],
  branch [(0, leaf 18817), (1, leaf 17648), (2, leaf 18636), (3, leaf 17649), (7, leaf 17650), (15, leaf 18818)],
  branch [(0, leaf 18819), (1, leaf 17637), (2, leaf 18636), (3, leaf 18820), (7, leaf 18821)],
  branch [(0, leaf 18822), (1, leaf 17626), (2, leaf 18823), (3, leaf 18816)],
  branch [(0, leaf 18681), (1, leaf 18815), (2, leaf 18636), (3, leaf 18816)],
  branch [(0, leaf 18824), (1, leaf 17632), (2, leaf 18823), (3, leaf 17633), (7, leaf 17634), (15, leaf 18646)],
  branch [(0, leaf 18825), (1, leaf 17637), (2, leaf 18823), (3, leaf 18820), (7, leaf 18821)],
  branch [(0, leaf 18826), (1, leaf 17641), (2, leaf 18661), (3, leaf 18816)],
  branch [(0, leaf 18827), (1, leaf 18828), (3, leaf 18816), (128, leaf 18829)],
  branch [(0, leaf 18702), (1, leaf 18815), (3, leaf 18816), (128, leaf 18703)],
  branch [(0, leaf 18830), (1, leaf 18831), (2, leaf 18832), (3, leaf 18833), (7, leaf 18834), (15, leaf 18835)],
  branch [(0, leaf 18736), (1, leaf 18836), (2, leaf 18837), (3, leaf 18838)],
  branch [(0, leaf 18839), (1, leaf 17680), (2, leaf 18840), (3, leaf 18841)],
  branch [(0, leaf 18842), (1, leaf 18843), (2, leaf 18844), (3, leaf 18838)],
  branch [(0, leaf 18845), (1, leaf 18846), (2, leaf 18847), (3, leaf 17688), (7, leaf 18848), (15, leaf 18849)],
  branch [(0, leaf 18850), (1, leaf 17692), (2, leaf 18851), (3, leaf 18841)],
  branch [(0, leaf 18736), (1, leaf 18852), (2, leaf 18853), (3, leaf 18838)],
  branch [(0, leaf 18830), (1, leaf 18831), (2, leaf 18832), (3, leaf 18841)],
  branch [(0, leaf 18854), (1, leaf 18855), (2, leaf 18844), (3, leaf 18856), (7, leaf 18857), (15, leaf 18858)],
  branch [(0, leaf 18859), (1, leaf 18846), (2, leaf 18840), (3, leaf 17688), (7, leaf 18848), (15, leaf 18849)],
  branch [(0, leaf 18860), (1, leaf 17692), (2, leaf 18851), (3, leaf 18841)],
  branch [(0, leaf 18861), (1, leaf 18862), (3, leaf 17709), (4, leaf 18863), (7, leaf 18864), (15, leaf 18858)],
  branch [(0, leaf 18865), (1, leaf 18831), (3, leaf 18841), (4, leaf 18866)],
  branch [(0, leaf 18867), (1, leaf 18868), (2, leaf 18844), (3, leaf 17717), (7, leaf 18869), (15, leaf 18870)],
  branch [(0, leaf 17720), (1, leaf 17721), (2, leaf 18851), (3, leaf 17722), (7, leaf 17723), (15, leaf 18858)],
  branch [(0, leaf 18871), (1, leaf 18862), (2, leaf 18853), (3, leaf 17709), (7, leaf 18864), (15, leaf 18858)],
  branch [(0, leaf 18872), (1, leaf 18831), (2, leaf 18873), (3, leaf 18841)],
  branch [(0, leaf 18874), (1, leaf 18875), (3, leaf 18841), (128, leaf 18876)],
  branch [(0, leaf 18877), (1, leaf 17680), (3, leaf 18841), (128, leaf 18878)],
  branch [(0, leaf 18879), (1, leaf 18843), (3, leaf 18838), (128, leaf 18880)],
  branch [(0, leaf 18881), (2, leaf 17754), (3, leaf 18841), (128, leaf 18882)],
  branch [(0, leaf 18590), (1, leaf 18883), (2, leaf 18592), (3, leaf 18884), (7, leaf 18885), (15, leaf 18886)],
  branch [(0, leaf 18887), (1, leaf 18888), (2, leaf 18795), (3, leaf 18889), (7, leaf 18890), (15, leaf 18886)],
  branch [(0, leaf 18891), (1, leaf 18892), (2, leaf 18893), (3, leaf 18894), (5, leaf 18895), (6, leaf 18896), (7, leaf 18897), (15, leaf 18898), (31, leaf 18899), (59, leaf 18900), (61, leaf 18804), (62, leaf 18805), (63, leaf 18901), (127, leaf 18902), (255, leaf 18903)],
  branch [(0, leaf 18904), (1, leaf 18905), (2, leaf 18795), (3, leaf 18906), (7, leaf 18907), (15, leaf 18908)],
  branch [(0, leaf 18609), (1, leaf 18909), (3, leaf 18910), (7, leaf 18890), (15, leaf 18886), (128, leaf 18611)],
  branch [(0, leaf 18676), (1, leaf 18677), (2, leaf 18678), (3, leaf 18911)],
  branch [(0, leaf 18912), (1, leaf 18642), (2, leaf 18823), (3, leaf 18644), (7, leaf 18645), (15, leaf 18646)],
  branch [(0, leaf 18698), (1, leaf 18699), (3, leaf 18911), (128, leaf 18701)],
  branch [(0, leaf 18913), (1, leaf 18914), (2, leaf 18915), (3, leaf 18916)],
  branch [(0, leaf 18917), (1, leaf 18918), (2, leaf 18915), (3, leaf 18919)],
  branch [(0, leaf 18920), (1, leaf 18921), (3, leaf 18916), (128, leaf 18922)],
  branch [(0, leaf 18676), (1, leaf 18923), (2, leaf 18924), (3, leaf 18925)],
  branch [(0, leaf 18757), (1, leaf 18926), (3, leaf 18925), (128, leaf 18759)],
  branch [(0, leaf 18927), (1, leaf 18923), (3, leaf 18925), (64, leaf 18928), (128, leaf 18929)],
  branch [(0, leaf 18793), (1, leaf 18930), (2, leaf 18795), (3, leaf 18931), (7, leaf 18932), (15, leaf 18778)],
  branch [(0, leaf 18609), (1, leaf 18812), (3, leaf 18813), (7, leaf 18814), (15, leaf 18778), (128, leaf 18611)],
  branch [(0, leaf 18827), (1, leaf 18828), (3, leaf 18816), (128, leaf 18829)],
  branch [(0, leaf 18839), (1, leaf 18933), (2, leaf 18934), (3, leaf 18935)],
  branch [(0, leaf 18874), (1, leaf 18936), (3, leaf 18935), (128, leaf 18876)],
  branch [(0, leaf 18937), (4, leaf 18938), (5, leaf 18939), (7, leaf 18935)],
  branch [(0, leaf 18940), (1, leaf 18921), (3, leaf 18941), (64, leaf 18942), (128, leaf 18943)],
  branch [(0, leaf 18944), (1, leaf 18945), (2, leaf 18946), (3, leaf 18947), (7, leaf 18948), (15, leaf 18949), (31, leaf 18950)],
  branch [(0, leaf 18079), (1, leaf 18951), (2, leaf 18952), (3, leaf 18953), (7, leaf 18954), (15, leaf 18955)],
  branch [(0, leaf 18956), (1, leaf 18957), (2, leaf 18958), (3, leaf 18959)],
  branch [(0, leaf 18960), (1, leaf 18961), (2, leaf 18952), (3, leaf 18962), (7, leaf 18948), (15, leaf 18963)],
  branch [(0, leaf 18964), (1, leaf 18965), (2, leaf 18966), (3, leaf 18967), (7, leaf 18968), (15, leaf 18969)],
  branch [(0, leaf 18970), (1, leaf 18971), (2, leaf 18972), (3, leaf 18973), (7, leaf 18974), (15, leaf 18955)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 5 8 (catalog8 i) (roots.getD (i - 3968) (leaf 0))

private theorem checked3968_3972 (i : Nat) (hl : 3968 ≤ i) (hh : i < 3972) :
    checkRoot i = true :=
  checkBlock_sound (start := 3968) (count := 4) (by decide +kernel) i hl hh
private theorem checked3972_3976 (i : Nat) (hl : 3972 ≤ i) (hh : i < 3976) :
    checkRoot i = true :=
  checkBlock_sound (start := 3972) (count := 4) (by decide +kernel) i hl hh
private theorem checked3968_3976 (i : Nat) (hl : 3968 ≤ i) (hh : i < 3976) :
    checkRoot i = true :=
  replay_split checked3968_3972 checked3972_3976 i hl hh
private theorem checked3976_3980 (i : Nat) (hl : 3976 ≤ i) (hh : i < 3980) :
    checkRoot i = true :=
  checkBlock_sound (start := 3976) (count := 4) (by decide +kernel) i hl hh
private theorem checked3980_3984 (i : Nat) (hl : 3980 ≤ i) (hh : i < 3984) :
    checkRoot i = true :=
  checkBlock_sound (start := 3980) (count := 4) (by decide +kernel) i hl hh
private theorem checked3976_3984 (i : Nat) (hl : 3976 ≤ i) (hh : i < 3984) :
    checkRoot i = true :=
  replay_split checked3976_3980 checked3980_3984 i hl hh
private theorem checked3968_3984 (i : Nat) (hl : 3968 ≤ i) (hh : i < 3984) :
    checkRoot i = true :=
  replay_split checked3968_3976 checked3976_3984 i hl hh
private theorem checked3984_3988 (i : Nat) (hl : 3984 ≤ i) (hh : i < 3988) :
    checkRoot i = true :=
  checkBlock_sound (start := 3984) (count := 4) (by decide +kernel) i hl hh
private theorem checked3988_3992 (i : Nat) (hl : 3988 ≤ i) (hh : i < 3992) :
    checkRoot i = true :=
  checkBlock_sound (start := 3988) (count := 4) (by decide +kernel) i hl hh
private theorem checked3984_3992 (i : Nat) (hl : 3984 ≤ i) (hh : i < 3992) :
    checkRoot i = true :=
  replay_split checked3984_3988 checked3988_3992 i hl hh
private theorem checked3992_3996 (i : Nat) (hl : 3992 ≤ i) (hh : i < 3996) :
    checkRoot i = true :=
  checkBlock_sound (start := 3992) (count := 4) (by decide +kernel) i hl hh
private theorem checked3996_4000 (i : Nat) (hl : 3996 ≤ i) (hh : i < 4000) :
    checkRoot i = true :=
  checkBlock_sound (start := 3996) (count := 4) (by decide +kernel) i hl hh
private theorem checked3992_4000 (i : Nat) (hl : 3992 ≤ i) (hh : i < 4000) :
    checkRoot i = true :=
  replay_split checked3992_3996 checked3996_4000 i hl hh
private theorem checked3984_4000 (i : Nat) (hl : 3984 ≤ i) (hh : i < 4000) :
    checkRoot i = true :=
  replay_split checked3984_3992 checked3992_4000 i hl hh
private theorem checked3968_4000 (i : Nat) (hl : 3968 ≤ i) (hh : i < 4000) :
    checkRoot i = true :=
  replay_split checked3968_3984 checked3984_4000 i hl hh
private theorem checked4000_4004 (i : Nat) (hl : 4000 ≤ i) (hh : i < 4004) :
    checkRoot i = true :=
  checkBlock_sound (start := 4000) (count := 4) (by decide +kernel) i hl hh
private theorem checked4004_4008 (i : Nat) (hl : 4004 ≤ i) (hh : i < 4008) :
    checkRoot i = true :=
  checkBlock_sound (start := 4004) (count := 4) (by decide +kernel) i hl hh
private theorem checked4000_4008 (i : Nat) (hl : 4000 ≤ i) (hh : i < 4008) :
    checkRoot i = true :=
  replay_split checked4000_4004 checked4004_4008 i hl hh
private theorem checked4008_4012 (i : Nat) (hl : 4008 ≤ i) (hh : i < 4012) :
    checkRoot i = true :=
  checkBlock_sound (start := 4008) (count := 4) (by decide +kernel) i hl hh
private theorem checked4012_4016 (i : Nat) (hl : 4012 ≤ i) (hh : i < 4016) :
    checkRoot i = true :=
  checkBlock_sound (start := 4012) (count := 4) (by decide +kernel) i hl hh
private theorem checked4008_4016 (i : Nat) (hl : 4008 ≤ i) (hh : i < 4016) :
    checkRoot i = true :=
  replay_split checked4008_4012 checked4012_4016 i hl hh
private theorem checked4000_4016 (i : Nat) (hl : 4000 ≤ i) (hh : i < 4016) :
    checkRoot i = true :=
  replay_split checked4000_4008 checked4008_4016 i hl hh
private theorem checked4016_4020 (i : Nat) (hl : 4016 ≤ i) (hh : i < 4020) :
    checkRoot i = true :=
  checkBlock_sound (start := 4016) (count := 4) (by decide +kernel) i hl hh
private theorem checked4020_4024 (i : Nat) (hl : 4020 ≤ i) (hh : i < 4024) :
    checkRoot i = true :=
  checkBlock_sound (start := 4020) (count := 4) (by decide +kernel) i hl hh
private theorem checked4016_4024 (i : Nat) (hl : 4016 ≤ i) (hh : i < 4024) :
    checkRoot i = true :=
  replay_split checked4016_4020 checked4020_4024 i hl hh
private theorem checked4024_4028 (i : Nat) (hl : 4024 ≤ i) (hh : i < 4028) :
    checkRoot i = true :=
  checkBlock_sound (start := 4024) (count := 4) (by decide +kernel) i hl hh
private theorem checked4028_4032 (i : Nat) (hl : 4028 ≤ i) (hh : i < 4032) :
    checkRoot i = true :=
  checkBlock_sound (start := 4028) (count := 4) (by decide +kernel) i hl hh
private theorem checked4024_4032 (i : Nat) (hl : 4024 ≤ i) (hh : i < 4032) :
    checkRoot i = true :=
  replay_split checked4024_4028 checked4028_4032 i hl hh
private theorem checked4016_4032 (i : Nat) (hl : 4016 ≤ i) (hh : i < 4032) :
    checkRoot i = true :=
  replay_split checked4016_4024 checked4024_4032 i hl hh
private theorem checked4000_4032 (i : Nat) (hl : 4000 ≤ i) (hh : i < 4032) :
    checkRoot i = true :=
  replay_split checked4000_4016 checked4016_4032 i hl hh
private theorem checked3968_4032 (i : Nat) (hl : 3968 ≤ i) (hh : i < 4032) :
    checkRoot i = true :=
  replay_split checked3968_4000 checked4000_4032 i hl hh
private theorem checked4032_4036 (i : Nat) (hl : 4032 ≤ i) (hh : i < 4036) :
    checkRoot i = true :=
  checkBlock_sound (start := 4032) (count := 4) (by decide +kernel) i hl hh
private theorem checked4036_4040 (i : Nat) (hl : 4036 ≤ i) (hh : i < 4040) :
    checkRoot i = true :=
  checkBlock_sound (start := 4036) (count := 4) (by decide +kernel) i hl hh
private theorem checked4032_4040 (i : Nat) (hl : 4032 ≤ i) (hh : i < 4040) :
    checkRoot i = true :=
  replay_split checked4032_4036 checked4036_4040 i hl hh
private theorem checked4040_4044 (i : Nat) (hl : 4040 ≤ i) (hh : i < 4044) :
    checkRoot i = true :=
  checkBlock_sound (start := 4040) (count := 4) (by decide +kernel) i hl hh
private theorem checked4044_4048 (i : Nat) (hl : 4044 ≤ i) (hh : i < 4048) :
    checkRoot i = true :=
  checkBlock_sound (start := 4044) (count := 4) (by decide +kernel) i hl hh
private theorem checked4040_4048 (i : Nat) (hl : 4040 ≤ i) (hh : i < 4048) :
    checkRoot i = true :=
  replay_split checked4040_4044 checked4044_4048 i hl hh
private theorem checked4032_4048 (i : Nat) (hl : 4032 ≤ i) (hh : i < 4048) :
    checkRoot i = true :=
  replay_split checked4032_4040 checked4040_4048 i hl hh
private theorem checked4048_4052 (i : Nat) (hl : 4048 ≤ i) (hh : i < 4052) :
    checkRoot i = true :=
  checkBlock_sound (start := 4048) (count := 4) (by decide +kernel) i hl hh
private theorem checked4052_4056 (i : Nat) (hl : 4052 ≤ i) (hh : i < 4056) :
    checkRoot i = true :=
  checkBlock_sound (start := 4052) (count := 4) (by decide +kernel) i hl hh
private theorem checked4048_4056 (i : Nat) (hl : 4048 ≤ i) (hh : i < 4056) :
    checkRoot i = true :=
  replay_split checked4048_4052 checked4052_4056 i hl hh
private theorem checked4056_4060 (i : Nat) (hl : 4056 ≤ i) (hh : i < 4060) :
    checkRoot i = true :=
  checkBlock_sound (start := 4056) (count := 4) (by decide +kernel) i hl hh
private theorem checked4060_4064 (i : Nat) (hl : 4060 ≤ i) (hh : i < 4064) :
    checkRoot i = true :=
  checkBlock_sound (start := 4060) (count := 4) (by decide +kernel) i hl hh
private theorem checked4056_4064 (i : Nat) (hl : 4056 ≤ i) (hh : i < 4064) :
    checkRoot i = true :=
  replay_split checked4056_4060 checked4060_4064 i hl hh
private theorem checked4048_4064 (i : Nat) (hl : 4048 ≤ i) (hh : i < 4064) :
    checkRoot i = true :=
  replay_split checked4048_4056 checked4056_4064 i hl hh
private theorem checked4032_4064 (i : Nat) (hl : 4032 ≤ i) (hh : i < 4064) :
    checkRoot i = true :=
  replay_split checked4032_4048 checked4048_4064 i hl hh
private theorem checked4064_4068 (i : Nat) (hl : 4064 ≤ i) (hh : i < 4068) :
    checkRoot i = true :=
  checkBlock_sound (start := 4064) (count := 4) (by decide +kernel) i hl hh
private theorem checked4068_4072 (i : Nat) (hl : 4068 ≤ i) (hh : i < 4072) :
    checkRoot i = true :=
  checkBlock_sound (start := 4068) (count := 4) (by decide +kernel) i hl hh
private theorem checked4064_4072 (i : Nat) (hl : 4064 ≤ i) (hh : i < 4072) :
    checkRoot i = true :=
  replay_split checked4064_4068 checked4068_4072 i hl hh
private theorem checked4072_4076 (i : Nat) (hl : 4072 ≤ i) (hh : i < 4076) :
    checkRoot i = true :=
  checkBlock_sound (start := 4072) (count := 4) (by decide +kernel) i hl hh
private theorem checked4076_4080 (i : Nat) (hl : 4076 ≤ i) (hh : i < 4080) :
    checkRoot i = true :=
  checkBlock_sound (start := 4076) (count := 4) (by decide +kernel) i hl hh
private theorem checked4072_4080 (i : Nat) (hl : 4072 ≤ i) (hh : i < 4080) :
    checkRoot i = true :=
  replay_split checked4072_4076 checked4076_4080 i hl hh
private theorem checked4064_4080 (i : Nat) (hl : 4064 ≤ i) (hh : i < 4080) :
    checkRoot i = true :=
  replay_split checked4064_4072 checked4072_4080 i hl hh
private theorem checked4080_4084 (i : Nat) (hl : 4080 ≤ i) (hh : i < 4084) :
    checkRoot i = true :=
  checkBlock_sound (start := 4080) (count := 4) (by decide +kernel) i hl hh
private theorem checked4084_4088 (i : Nat) (hl : 4084 ≤ i) (hh : i < 4088) :
    checkRoot i = true :=
  checkBlock_sound (start := 4084) (count := 4) (by decide +kernel) i hl hh
private theorem checked4080_4088 (i : Nat) (hl : 4080 ≤ i) (hh : i < 4088) :
    checkRoot i = true :=
  replay_split checked4080_4084 checked4084_4088 i hl hh
private theorem checked4088_4092 (i : Nat) (hl : 4088 ≤ i) (hh : i < 4092) :
    checkRoot i = true :=
  checkBlock_sound (start := 4088) (count := 4) (by decide +kernel) i hl hh
private theorem checked4092_4096 (i : Nat) (hl : 4092 ≤ i) (hh : i < 4096) :
    checkRoot i = true :=
  checkBlock_sound (start := 4092) (count := 4) (by decide +kernel) i hl hh
private theorem checked4088_4096 (i : Nat) (hl : 4088 ≤ i) (hh : i < 4096) :
    checkRoot i = true :=
  replay_split checked4088_4092 checked4092_4096 i hl hh
private theorem checked4080_4096 (i : Nat) (hl : 4080 ≤ i) (hh : i < 4096) :
    checkRoot i = true :=
  replay_split checked4080_4088 checked4088_4096 i hl hh
private theorem checked4064_4096 (i : Nat) (hl : 4064 ≤ i) (hh : i < 4096) :
    checkRoot i = true :=
  replay_split checked4064_4080 checked4080_4096 i hl hh
private theorem checked4032_4096 (i : Nat) (hl : 4032 ≤ i) (hh : i < 4096) :
    checkRoot i = true :=
  replay_split checked4032_4064 checked4064_4096 i hl hh
private theorem checked3968_4096 (i : Nat) (hl : 3968 ≤ i) (hh : i < 4096) :
    checkRoot i = true :=
  replay_split checked3968_4032 checked4032_4096 i hl hh

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 3968 ≤ i)
    (hh : i < 4096) : AllExtensions (HasWitness edges) 8 (catalog8 i) 5 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked3968_4096 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots3968
