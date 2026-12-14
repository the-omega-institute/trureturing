/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Roots4736
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen
   digest: Check the extension trees for catalog roots starting at 4736. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots4736

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

open YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 5) := #[
  branch [(0, leaf 20437), (1, leaf 20438), (2, leaf 20439), (3, leaf 20440), (7, leaf 20441), (15, leaf 20442)],
  branch [(0, leaf 20443), (1, leaf 20455), (2, leaf 20439), (3, leaf 20456), (7, leaf 20457), (15, leaf 20454)],
  branch [(0, leaf 20446), (1, leaf 20447), (2, leaf 20448), (3, leaf 20449)],
  branch [(0, leaf 20481), (1, leaf 20482), (3, leaf 20433), (128, leaf 20483)],
  branch [(0, leaf 20484), (1, leaf 20470), (3, leaf 20433), (128, leaf 20485)],
  branch [(0, leaf 20486), (1, leaf 20425), (3, leaf 20427), (7, leaf 20428), (15, leaf 20429), (128, leaf 20487)],
  branch [(0, leaf 20488), (1, leaf 20431), (3, leaf 20433), (128, leaf 20489)],
  branch [(0, leaf 20490), (1, leaf 20438), (3, leaf 20449), (128, leaf 20491)],
  branch [(0, leaf 20492), (128, branch [(0, leaf 16741), (1, leaf 16742)]), (129, leaf 20493), (130, leaf 20494), (132, leaf 20495), (136, leaf 20496), (144, branch [(0, leaf 16743), (1, leaf 16744)]), (160, branch [(0, leaf 16745), (1, leaf 16746)]), (176, branch [(0, leaf 16743), (1, leaf 16744)]), (192, branch [(0, leaf 16747), (1, leaf 16748)]), (208, branch [(0, leaf 16743), (1, leaf 16744)]), (224, branch [(0, leaf 16745), (1, leaf 16746)]), (240, branch [(0, leaf 16743), (1, leaf 16744)])],
  branch [(0, leaf 20497), (1, leaf 20498), (2, leaf 20499), (3, leaf 20420), (7, leaf 20500), (15, leaf 20501), (31, leaf 20502)],
  branch [(0, leaf 20472), (1, leaf 20503), (2, leaf 20504), (3, leaf 20505), (7, leaf 20506), (15, leaf 20507)],
  branch [(0, leaf 20434), (1, leaf 20508), (2, leaf 20509), (3, leaf 20510), (7, leaf 20511), (15, leaf 20507)],
  branch [(0, leaf 20512), (1, leaf 20513), (2, leaf 20514), (3, leaf 20515)],
  branch [(0, leaf 20472), (1, leaf 20503), (2, leaf 20504), (3, leaf 20505), (7, leaf 20516), (15, leaf 20507)],
  branch [(0, leaf 20434), (1, leaf 20508), (2, leaf 20509), (3, leaf 20515)],
  branch [(0, leaf 20497), (1, leaf 20517), (2, leaf 20499), (3, leaf 20518), (7, leaf 20519), (15, leaf 20520)],
  branch [(0, leaf 20521), (1, leaf 20503), (3, leaf 20505), (7, leaf 20506), (15, leaf 20507), (64, leaf 20522)],
  branch [(0, leaf 20523), (1, leaf 20524), (3, leaf 20515), (128, leaf 20525)],
  branch [(0, leaf 20526), (1, leaf 20513), (3, leaf 20515), (128, leaf 20527)],
  branch [(0, leaf 20528), (1, leaf 20503), (3, leaf 20505), (7, leaf 20529), (23, leaf 20530), (55, leaf 20531), (119, leaf 20532), (247, leaf 20533)],
  branch [(0, leaf 20534), (1, leaf 20508), (3, leaf 20515)],
  branch [(0, leaf 20535), (128, branch [(0, leaf 16749), (1, leaf 16750)]), (129, leaf 20536), (130, leaf 20537), (132, leaf 20538), (136, leaf 20539), (144, branch [(0, leaf 16751), (1, leaf 16752)]), (160, branch [(0, leaf 16753), (1, leaf 16754)]), (176, branch [(0, leaf 16751), (1, leaf 16752)]), (192, branch [(0, leaf 16755), (1, leaf 16756)]), (208, branch [(0, leaf 16751), (1, leaf 16752)]), (224, branch [(0, leaf 16753), (1, leaf 16754)]), (240, branch [(0, leaf 16751), (1, leaf 16752)])],
  branch [(0, leaf 20540), (1, leaf 20541), (2, leaf 20542), (3, leaf 20543), (5, leaf 20544), (6, leaf 20545), (7, leaf 20546), (11, leaf 20547), (13, leaf 20548), (14, leaf 20549), (15, leaf 20550), (31, leaf 20551), (63, leaf 20552), (127, leaf 20553), (255, leaf 20554)],
  branch [(0, leaf 20555), (1, leaf 20556), (2, leaf 20342), (3, leaf 20557), (7, leaf 20558), (15, leaf 20559)],
  branch [(0, leaf 20560), (1, leaf 20561), (2, leaf 20562), (3, leaf 20563), (5, leaf 20564), (6, leaf 20565), (7, leaf 20566), (15, leaf 20550), (27, leaf 20567), (29, leaf 20568), (30, leaf 20569), (31, leaf 20570), (63, leaf 20552), (127, leaf 20553), (255, leaf 20554)],
  branch [(0, leaf 20571), (1, leaf 20572), (3, leaf 20573), (7, leaf 20574), (15, leaf 20559), (128, leaf 20575)],
  branch [(0, leaf 20576), (1, leaf 20577), (2, leaf 20578), (3, leaf 20579)],
  branch [(0, leaf 20580), (1, leaf 20581), (3, leaf 20579), (128, leaf 20582)],
  branch [(0, leaf 20583), (1, leaf 20577), (3, leaf 20579)],
  branch [(0, leaf 20584), (1, leaf 20585), (3, leaf 20586), (7, leaf 20587), (15, leaf 20588), (31, leaf 20570), (63, leaf 20589), (127, leaf 20590), (255, leaf 20591)],
  branch [(0, leaf 20592), (1, leaf 20593), (3, leaf 20594), (7, leaf 20595), (15, leaf 20559), (16, leaf 20596)],
  branch [(0, leaf 20584), (1, leaf 20572), (3, leaf 20573), (7, leaf 20597), (15, leaf 20559)],
  branch [(0, leaf 20598), (1, leaf 20599), (3, leaf 20600), (16, leaf 20601)],
  branch [(0, leaf 20481), (1, leaf 20602), (3, leaf 20600), (128, leaf 20483)],
  branch [(0, leaf 20603), (1, leaf 20581), (3, leaf 20604)],
  branch [(0, leaf 20605), (1, leaf 20606), (2, leaf 20607), (3, leaf 20608), (7, leaf 20609), (15, leaf 20610), (31, leaf 20611)],
  branch [(0, leaf 20612), (1, leaf 20613), (2, leaf 20614), (3, leaf 20615), (7, leaf 20616), (15, leaf 20617), (31, leaf 20618)],
  branch [(0, leaf 20619), (1, leaf 20620), (2, leaf 20621), (3, leaf 20622)],
  branch [(0, leaf 20623), (1, leaf 20624), (2, leaf 20625), (3, leaf 20626)],
  branch [(0, leaf 20627), (1, leaf 20628), (2, leaf 20629), (3, leaf 20630)],
  branch [(0, leaf 20631), (1, leaf 20620), (2, leaf 20632), (3, leaf 20622)],
  branch [(0, leaf 20633), (1, leaf 20634), (2, leaf 20635), (3, leaf 20636)],
  branch [(0, leaf 20637), (1, leaf 20638), (3, leaf 20639), (16, leaf 20640)],
  branch [(0, leaf 20641), (1, leaf 20620), (2, leaf 20642), (3, leaf 20643)],
  branch [(0, leaf 20644), (1, leaf 20645), (2, leaf 20646), (3, leaf 20626)],
  branch [(0, leaf 20647), (1, leaf 20648), (2, leaf 20649), (3, leaf 20626)],
  branch [(0, leaf 20627), (1, leaf 20628), (2, leaf 20629), (3, leaf 20630)],
  branch [(0, leaf 20650), (1, leaf 20620), (2, leaf 20651), (3, leaf 20622)],
  branch [(0, leaf 20652), (1, leaf 20624), (3, leaf 20626), (16, leaf 20653)],
  branch [(0, leaf 20631), (1, leaf 20620), (2, leaf 20632), (3, leaf 20622)],
  branch [(0, leaf 20654), (1, leaf 20655), (3, leaf 20626), (128, leaf 20656)],
  branch [(0, leaf 20657), (1, leaf 20648), (3, leaf 20626), (128, leaf 20658)],
  branch [(0, leaf 20659), (2, leaf 20660), (3, leaf 20622), (128, leaf 20661)],
  branch [(0, leaf 20662), (128, branch [(0, leaf 16757), (1, leaf 16758)]), (129, leaf 20663), (130, leaf 20664), (132, leaf 20665), (136, leaf 20666), (144, branch [(0, leaf 16759), (1, leaf 16760)]), (160, branch [(0, leaf 16761), (1, leaf 16762)]), (176, branch [(0, leaf 16759), (1, leaf 16760)]), (192, branch [(0, leaf 16763), (1, leaf 16764)]), (208, branch [(0, leaf 16759), (1, leaf 16760)]), (224, branch [(0, leaf 16761), (1, leaf 16762)]), (240, branch [(0, leaf 16759), (1, leaf 16760)])],
  branch [(0, leaf 20667), (1, leaf 20668), (2, leaf 20669), (3, leaf 20670), (7, leaf 20671), (15, leaf 20672), (31, leaf 20673)],
  branch [(0, leaf 20674), (1, leaf 20675), (2, leaf 20676), (3, leaf 20677)],
  branch [(0, leaf 20674), (1, leaf 20675), (2, leaf 20676), (3, leaf 20677)],
  branch [(0, leaf 20678), (1, leaf 20679), (2, leaf 20680), (3, leaf 20681)],
  branch [(0, leaf 20644), (1, leaf 20682), (2, leaf 20683), (3, leaf 20677)],
  branch [(0, leaf 20684), (1, leaf 20685), (2, leaf 20686), (3, leaf 20677)],
  branch [(0, leaf 20678), (1, leaf 20687), (2, leaf 20688), (3, leaf 20681)],
  branch [(0, leaf 20667), (1, leaf 20689), (2, leaf 20669), (3, leaf 20690)],
  branch [(0, leaf 20691), (1, leaf 20685), (3, leaf 20677), (64, leaf 20692)],
  branch [(0, leaf 20693), (1, leaf 20675), (3, leaf 20677), (64, leaf 20694)],
  branch [(0, leaf 20695), (1, leaf 20675), (3, leaf 20677), (64, leaf 20694)],
  branch [(0, leaf 20696), (1, leaf 20697), (3, leaf 20677), (128, leaf 20698)],
  branch [(0, leaf 20699), (1, leaf 20682), (3, leaf 20677), (128, leaf 20700)],
  branch [(0, leaf 20701), (1, leaf 20685), (3, leaf 20677), (64, leaf 20692), (128, leaf 20702)],
  branch [(0, leaf 20703), (1, leaf 20687), (3, leaf 20681), (64, leaf 20704), (128, leaf 20705)],
  branch [(0, leaf 20706), (128, branch [(0, leaf 16765), (1, leaf 16766)]), (129, leaf 20707), (130, leaf 20708), (132, leaf 20709), (136, leaf 20710), (144, branch [(0, leaf 16767), (1, leaf 16768)]), (160, branch [(0, leaf 16769), (1, leaf 16770)]), (176, branch [(0, leaf 16767), (1, leaf 16768)]), (192, branch [(0, leaf 16771), (1, leaf 16772)]), (208, branch [(0, leaf 16767), (1, leaf 16768)]), (224, branch [(0, leaf 16769), (1, leaf 16770)]), (240, branch [(0, leaf 16767), (1, leaf 16768)])],
  branch [(0, leaf 20711), (1, leaf 20712), (2, leaf 20713), (3, leaf 20714), (7, leaf 20715)],
  branch [(0, leaf 20716), (1, leaf 20717), (2, leaf 20718), (3, leaf 20719), (7, leaf 20715)],
  branch [(0, leaf 20720), (1, leaf 20721), (3, leaf 20722), (7, leaf 20715), (128, leaf 20723)],
  branch [(0, leaf 20724), (1, leaf 20725), (2, leaf 20726), (3, leaf 20727)],
  branch [(0, leaf 20711), (1, leaf 20728), (2, leaf 20729), (3, leaf 20727)],
  branch [(0, leaf 20730), (1, leaf 20731), (2, leaf 20726), (3, leaf 20727)],
  branch [(0, leaf 20716), (1, leaf 20732), (2, leaf 20726), (3, leaf 20733), (7, leaf 20734)],
  branch [(0, leaf 20735), (1, leaf 20736), (2, leaf 20737), (3, leaf 20727)],
  branch [(0, leaf 20738), (1, leaf 20731), (2, leaf 20729), (3, leaf 20727)],
  branch [(0, leaf 20739), (1, leaf 20732), (2, leaf 20729), (3, leaf 20733), (7, leaf 20734)],
  branch [(0, leaf 20740), (1, leaf 20741), (3, leaf 20727), (128, leaf 20742)],
  branch [(0, leaf 20743), (1, leaf 20728), (3, leaf 20727), (128, leaf 20744)],
  branch [(0, leaf 20605), (1, leaf 20745), (2, leaf 20607), (3, leaf 20746)],
  branch [(0, leaf 20747), (1, leaf 20748), (2, leaf 20749), (3, leaf 20746)],
  branch [(0, leaf 20711), (1, leaf 20750), (2, leaf 20614), (3, leaf 20746)],
  branch [(0, leaf 20730), (1, leaf 20751), (2, leaf 20749), (3, leaf 20746)],
  branch [(0, leaf 20752), (1, leaf 20753), (2, leaf 20749), (3, leaf 20754), (7, leaf 20755)],
  branch [(0, leaf 20756), (1, leaf 20757), (2, leaf 20749), (3, leaf 20758)],
  branch [(0, leaf 20650), (1, leaf 20745), (2, leaf 20651), (3, leaf 20746)],
  branch [(0, leaf 20759), (1, leaf 20745), (2, leaf 20760), (3, leaf 20746), (4, leaf 20761)],
  branch [(0, leaf 20654), (1, leaf 20762), (3, leaf 20746), (128, leaf 20656)],
  branch [(0, leaf 20711), (1, leaf 20763), (2, leaf 20669), (3, leaf 20764)],
  branch [(0, leaf 20765), (1, leaf 20766), (3, leaf 20764), (128, leaf 20767)],
  branch [(0, leaf 20768), (1, leaf 20763), (3, leaf 20764), (64, leaf 20769), (128, leaf 20770)],
  branch [(0, leaf 20771), (1, leaf 20772), (3, leaf 20773), (7, leaf 20715), (16, leaf 20774)],
  branch [(0, leaf 20720), (1, leaf 20721), (3, leaf 20775), (128, leaf 20723)],
  branch [(0, leaf 20776), (1, leaf 20777), (3, leaf 20746), (16, leaf 20778)],
  branch [(0, leaf 20779), (1, leaf 20780), (3, leaf 20781), (16, leaf 20778)],
  branch [(0, leaf 20650), (1, leaf 20782), (2, leaf 20651), (3, leaf 20746)],
  branch [(0, leaf 20654), (1, leaf 20762), (3, leaf 20746), (128, leaf 20656)],
  branch [(0, leaf 20783), (4, leaf 20761), (5, leaf 20782), (7, leaf 20746), (8, leaf 20784), (64, leaf 20785), (128, leaf 20786)],
  branch [(0, leaf 20787), (1, leaf 20788), (3, leaf 20789), (64, leaf 20790), (128, leaf 20767)],
  branch [(0, leaf 20791), (1, leaf 20792), (2, leaf 20793), (3, leaf 20794), (7, leaf 20795), (15, leaf 20796), (31, leaf 20797)],
  branch [(0, leaf 20798), (1, leaf 20682), (2, leaf 20799), (3, leaf 20800)],
  branch [(0, leaf 20801), (1, leaf 20802), (2, leaf 20793), (3, leaf 20803)],
  branch [(0, leaf 20804), (1, leaf 20805), (3, leaf 20803), (32, leaf 20806), (64, leaf 20807)],
  branch [(0, leaf 20808), (1, leaf 20809), (3, leaf 20803), (32, leaf 20810), (64, leaf 20811)],
  branch [(0, leaf 20812), (1, leaf 20813), (3, leaf 20800)],
  branch [(0, leaf 20814), (1, leaf 20815), (3, leaf 20816), (32, leaf 20817), (64, leaf 20818)],
  branch [(0, leaf 20819), (1, leaf 20820), (3, leaf 20800), (128, leaf 20821)],
  branch [(0, leaf 20822), (1, leaf 20802), (3, leaf 20803)],
  branch [(0, leaf 20823), (1, leaf 20824), (3, leaf 20800)],
  branch [(0, leaf 20812), (1, leaf 20813), (3, leaf 20800)],
  branch [(0, leaf 20825), (128, branch [(0, leaf 16773), (1, leaf 16774)]), (129, leaf 20826), (130, leaf 20827), (132, leaf 20828), (136, leaf 20829), (144, branch [(0, leaf 16775), (1, leaf 16776)]), (160, branch [(0, leaf 16777), (1, leaf 16778)]), (176, branch [(0, leaf 16775), (1, leaf 16776)]), (192, branch [(0, leaf 16779), (1, leaf 16780)]), (208, branch [(0, leaf 16775), (1, leaf 16776)]), (224, branch [(0, leaf 16777), (1, leaf 16778)]), (240, branch [(0, leaf 16775), (1, leaf 16776)])],
  branch [(0, leaf 20801), (1, leaf 20830), (2, leaf 20793), (3, leaf 20831)],
  branch [(0, leaf 20832), (1, leaf 20833), (2, leaf 20834), (3, leaf 20831)],
  branch [(0, leaf 20835), (1, leaf 20836), (2, leaf 20834), (3, leaf 20831)],
  branch [(0, leaf 20819), (1, leaf 20837), (3, leaf 20831), (128, leaf 20821)],
  branch [(0, leaf 20838), (1, leaf 20830), (3, leaf 20831)],
  branch [(0, leaf 20839), (1, leaf 20840), (2, leaf 20514), (3, leaf 20841)],
  branch [(0, leaf 20497), (1, leaf 20842), (2, leaf 20499), (3, leaf 20841)],
  branch [(0, leaf 20843), (1, leaf 20844), (2, leaf 20514), (3, leaf 20845), (7, leaf 20846), (15, leaf 20847)],
  branch [(0, leaf 20848), (1, leaf 20849), (2, leaf 20514), (3, leaf 20841)],
  branch [(0, leaf 20850), (1, leaf 20840), (3, leaf 20841), (128, leaf 20851)],
  branch [(0, leaf 20852), (1, leaf 20853), (3, leaf 20854)],
  branch [(0, leaf 20855), (1, leaf 20856), (2, leaf 20857), (3, leaf 20858)],
  branch [(0, leaf 20859), (1, leaf 20860), (2, leaf 20861), (3, leaf 20858)],
  branch [(0, leaf 20862), (1, leaf 20863), (2, leaf 20857), (3, leaf 20858)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 5 8 (catalog8 i) (roots.getD (i - 4736) (leaf 0))

private theorem checked4736_4740 (i : Nat) (hl : 4736 ≤ i) (hh : i < 4740) :
    checkRoot i = true :=
  checkBlock_sound (start := 4736) (count := 4) (by decide +kernel) i hl hh
private theorem checked4740_4744 (i : Nat) (hl : 4740 ≤ i) (hh : i < 4744) :
    checkRoot i = true :=
  checkBlock_sound (start := 4740) (count := 4) (by decide +kernel) i hl hh
private theorem checked4736_4744 (i : Nat) (hl : 4736 ≤ i) (hh : i < 4744) :
    checkRoot i = true :=
  replay_split checked4736_4740 checked4740_4744 i hl hh
private theorem checked4744_4748 (i : Nat) (hl : 4744 ≤ i) (hh : i < 4748) :
    checkRoot i = true :=
  checkBlock_sound (start := 4744) (count := 4) (by decide +kernel) i hl hh
private theorem checked4748_4752 (i : Nat) (hl : 4748 ≤ i) (hh : i < 4752) :
    checkRoot i = true :=
  checkBlock_sound (start := 4748) (count := 4) (by decide +kernel) i hl hh
private theorem checked4744_4752 (i : Nat) (hl : 4744 ≤ i) (hh : i < 4752) :
    checkRoot i = true :=
  replay_split checked4744_4748 checked4748_4752 i hl hh
private theorem checked4736_4752 (i : Nat) (hl : 4736 ≤ i) (hh : i < 4752) :
    checkRoot i = true :=
  replay_split checked4736_4744 checked4744_4752 i hl hh
private theorem checked4752_4756 (i : Nat) (hl : 4752 ≤ i) (hh : i < 4756) :
    checkRoot i = true :=
  checkBlock_sound (start := 4752) (count := 4) (by decide +kernel) i hl hh
private theorem checked4756_4760 (i : Nat) (hl : 4756 ≤ i) (hh : i < 4760) :
    checkRoot i = true :=
  checkBlock_sound (start := 4756) (count := 4) (by decide +kernel) i hl hh
private theorem checked4752_4760 (i : Nat) (hl : 4752 ≤ i) (hh : i < 4760) :
    checkRoot i = true :=
  replay_split checked4752_4756 checked4756_4760 i hl hh
private theorem checked4760_4764 (i : Nat) (hl : 4760 ≤ i) (hh : i < 4764) :
    checkRoot i = true :=
  checkBlock_sound (start := 4760) (count := 4) (by decide +kernel) i hl hh
private theorem checked4764_4768 (i : Nat) (hl : 4764 ≤ i) (hh : i < 4768) :
    checkRoot i = true :=
  checkBlock_sound (start := 4764) (count := 4) (by decide +kernel) i hl hh
private theorem checked4760_4768 (i : Nat) (hl : 4760 ≤ i) (hh : i < 4768) :
    checkRoot i = true :=
  replay_split checked4760_4764 checked4764_4768 i hl hh
private theorem checked4752_4768 (i : Nat) (hl : 4752 ≤ i) (hh : i < 4768) :
    checkRoot i = true :=
  replay_split checked4752_4760 checked4760_4768 i hl hh
private theorem checked4736_4768 (i : Nat) (hl : 4736 ≤ i) (hh : i < 4768) :
    checkRoot i = true :=
  replay_split checked4736_4752 checked4752_4768 i hl hh
private theorem checked4768_4772 (i : Nat) (hl : 4768 ≤ i) (hh : i < 4772) :
    checkRoot i = true :=
  checkBlock_sound (start := 4768) (count := 4) (by decide +kernel) i hl hh
private theorem checked4772_4776 (i : Nat) (hl : 4772 ≤ i) (hh : i < 4776) :
    checkRoot i = true :=
  checkBlock_sound (start := 4772) (count := 4) (by decide +kernel) i hl hh
private theorem checked4768_4776 (i : Nat) (hl : 4768 ≤ i) (hh : i < 4776) :
    checkRoot i = true :=
  replay_split checked4768_4772 checked4772_4776 i hl hh
private theorem checked4776_4780 (i : Nat) (hl : 4776 ≤ i) (hh : i < 4780) :
    checkRoot i = true :=
  checkBlock_sound (start := 4776) (count := 4) (by decide +kernel) i hl hh
private theorem checked4780_4784 (i : Nat) (hl : 4780 ≤ i) (hh : i < 4784) :
    checkRoot i = true :=
  checkBlock_sound (start := 4780) (count := 4) (by decide +kernel) i hl hh
private theorem checked4776_4784 (i : Nat) (hl : 4776 ≤ i) (hh : i < 4784) :
    checkRoot i = true :=
  replay_split checked4776_4780 checked4780_4784 i hl hh
private theorem checked4768_4784 (i : Nat) (hl : 4768 ≤ i) (hh : i < 4784) :
    checkRoot i = true :=
  replay_split checked4768_4776 checked4776_4784 i hl hh
private theorem checked4784_4788 (i : Nat) (hl : 4784 ≤ i) (hh : i < 4788) :
    checkRoot i = true :=
  checkBlock_sound (start := 4784) (count := 4) (by decide +kernel) i hl hh
private theorem checked4788_4792 (i : Nat) (hl : 4788 ≤ i) (hh : i < 4792) :
    checkRoot i = true :=
  checkBlock_sound (start := 4788) (count := 4) (by decide +kernel) i hl hh
private theorem checked4784_4792 (i : Nat) (hl : 4784 ≤ i) (hh : i < 4792) :
    checkRoot i = true :=
  replay_split checked4784_4788 checked4788_4792 i hl hh
private theorem checked4792_4796 (i : Nat) (hl : 4792 ≤ i) (hh : i < 4796) :
    checkRoot i = true :=
  checkBlock_sound (start := 4792) (count := 4) (by decide +kernel) i hl hh
private theorem checked4796_4800 (i : Nat) (hl : 4796 ≤ i) (hh : i < 4800) :
    checkRoot i = true :=
  checkBlock_sound (start := 4796) (count := 4) (by decide +kernel) i hl hh
private theorem checked4792_4800 (i : Nat) (hl : 4792 ≤ i) (hh : i < 4800) :
    checkRoot i = true :=
  replay_split checked4792_4796 checked4796_4800 i hl hh
private theorem checked4784_4800 (i : Nat) (hl : 4784 ≤ i) (hh : i < 4800) :
    checkRoot i = true :=
  replay_split checked4784_4792 checked4792_4800 i hl hh
private theorem checked4768_4800 (i : Nat) (hl : 4768 ≤ i) (hh : i < 4800) :
    checkRoot i = true :=
  replay_split checked4768_4784 checked4784_4800 i hl hh
private theorem checked4736_4800 (i : Nat) (hl : 4736 ≤ i) (hh : i < 4800) :
    checkRoot i = true :=
  replay_split checked4736_4768 checked4768_4800 i hl hh
private theorem checked4800_4804 (i : Nat) (hl : 4800 ≤ i) (hh : i < 4804) :
    checkRoot i = true :=
  checkBlock_sound (start := 4800) (count := 4) (by decide +kernel) i hl hh
private theorem checked4804_4808 (i : Nat) (hl : 4804 ≤ i) (hh : i < 4808) :
    checkRoot i = true :=
  checkBlock_sound (start := 4804) (count := 4) (by decide +kernel) i hl hh
private theorem checked4800_4808 (i : Nat) (hl : 4800 ≤ i) (hh : i < 4808) :
    checkRoot i = true :=
  replay_split checked4800_4804 checked4804_4808 i hl hh
private theorem checked4808_4812 (i : Nat) (hl : 4808 ≤ i) (hh : i < 4812) :
    checkRoot i = true :=
  checkBlock_sound (start := 4808) (count := 4) (by decide +kernel) i hl hh
private theorem checked4812_4816 (i : Nat) (hl : 4812 ≤ i) (hh : i < 4816) :
    checkRoot i = true :=
  checkBlock_sound (start := 4812) (count := 4) (by decide +kernel) i hl hh
private theorem checked4808_4816 (i : Nat) (hl : 4808 ≤ i) (hh : i < 4816) :
    checkRoot i = true :=
  replay_split checked4808_4812 checked4812_4816 i hl hh
private theorem checked4800_4816 (i : Nat) (hl : 4800 ≤ i) (hh : i < 4816) :
    checkRoot i = true :=
  replay_split checked4800_4808 checked4808_4816 i hl hh
private theorem checked4816_4820 (i : Nat) (hl : 4816 ≤ i) (hh : i < 4820) :
    checkRoot i = true :=
  checkBlock_sound (start := 4816) (count := 4) (by decide +kernel) i hl hh
private theorem checked4820_4824 (i : Nat) (hl : 4820 ≤ i) (hh : i < 4824) :
    checkRoot i = true :=
  checkBlock_sound (start := 4820) (count := 4) (by decide +kernel) i hl hh
private theorem checked4816_4824 (i : Nat) (hl : 4816 ≤ i) (hh : i < 4824) :
    checkRoot i = true :=
  replay_split checked4816_4820 checked4820_4824 i hl hh
private theorem checked4824_4828 (i : Nat) (hl : 4824 ≤ i) (hh : i < 4828) :
    checkRoot i = true :=
  checkBlock_sound (start := 4824) (count := 4) (by decide +kernel) i hl hh
private theorem checked4828_4832 (i : Nat) (hl : 4828 ≤ i) (hh : i < 4832) :
    checkRoot i = true :=
  checkBlock_sound (start := 4828) (count := 4) (by decide +kernel) i hl hh
private theorem checked4824_4832 (i : Nat) (hl : 4824 ≤ i) (hh : i < 4832) :
    checkRoot i = true :=
  replay_split checked4824_4828 checked4828_4832 i hl hh
private theorem checked4816_4832 (i : Nat) (hl : 4816 ≤ i) (hh : i < 4832) :
    checkRoot i = true :=
  replay_split checked4816_4824 checked4824_4832 i hl hh
private theorem checked4800_4832 (i : Nat) (hl : 4800 ≤ i) (hh : i < 4832) :
    checkRoot i = true :=
  replay_split checked4800_4816 checked4816_4832 i hl hh
private theorem checked4832_4836 (i : Nat) (hl : 4832 ≤ i) (hh : i < 4836) :
    checkRoot i = true :=
  checkBlock_sound (start := 4832) (count := 4) (by decide +kernel) i hl hh
private theorem checked4836_4840 (i : Nat) (hl : 4836 ≤ i) (hh : i < 4840) :
    checkRoot i = true :=
  checkBlock_sound (start := 4836) (count := 4) (by decide +kernel) i hl hh
private theorem checked4832_4840 (i : Nat) (hl : 4832 ≤ i) (hh : i < 4840) :
    checkRoot i = true :=
  replay_split checked4832_4836 checked4836_4840 i hl hh
private theorem checked4840_4844 (i : Nat) (hl : 4840 ≤ i) (hh : i < 4844) :
    checkRoot i = true :=
  checkBlock_sound (start := 4840) (count := 4) (by decide +kernel) i hl hh
private theorem checked4844_4848 (i : Nat) (hl : 4844 ≤ i) (hh : i < 4848) :
    checkRoot i = true :=
  checkBlock_sound (start := 4844) (count := 4) (by decide +kernel) i hl hh
private theorem checked4840_4848 (i : Nat) (hl : 4840 ≤ i) (hh : i < 4848) :
    checkRoot i = true :=
  replay_split checked4840_4844 checked4844_4848 i hl hh
private theorem checked4832_4848 (i : Nat) (hl : 4832 ≤ i) (hh : i < 4848) :
    checkRoot i = true :=
  replay_split checked4832_4840 checked4840_4848 i hl hh
private theorem checked4848_4852 (i : Nat) (hl : 4848 ≤ i) (hh : i < 4852) :
    checkRoot i = true :=
  checkBlock_sound (start := 4848) (count := 4) (by decide +kernel) i hl hh
private theorem checked4852_4856 (i : Nat) (hl : 4852 ≤ i) (hh : i < 4856) :
    checkRoot i = true :=
  checkBlock_sound (start := 4852) (count := 4) (by decide +kernel) i hl hh
private theorem checked4848_4856 (i : Nat) (hl : 4848 ≤ i) (hh : i < 4856) :
    checkRoot i = true :=
  replay_split checked4848_4852 checked4852_4856 i hl hh
private theorem checked4856_4860 (i : Nat) (hl : 4856 ≤ i) (hh : i < 4860) :
    checkRoot i = true :=
  checkBlock_sound (start := 4856) (count := 4) (by decide +kernel) i hl hh
private theorem checked4860_4864 (i : Nat) (hl : 4860 ≤ i) (hh : i < 4864) :
    checkRoot i = true :=
  checkBlock_sound (start := 4860) (count := 4) (by decide +kernel) i hl hh
private theorem checked4856_4864 (i : Nat) (hl : 4856 ≤ i) (hh : i < 4864) :
    checkRoot i = true :=
  replay_split checked4856_4860 checked4860_4864 i hl hh
private theorem checked4848_4864 (i : Nat) (hl : 4848 ≤ i) (hh : i < 4864) :
    checkRoot i = true :=
  replay_split checked4848_4856 checked4856_4864 i hl hh
private theorem checked4832_4864 (i : Nat) (hl : 4832 ≤ i) (hh : i < 4864) :
    checkRoot i = true :=
  replay_split checked4832_4848 checked4848_4864 i hl hh
private theorem checked4800_4864 (i : Nat) (hl : 4800 ≤ i) (hh : i < 4864) :
    checkRoot i = true :=
  replay_split checked4800_4832 checked4832_4864 i hl hh
private theorem checked4736_4864 (i : Nat) (hl : 4736 ≤ i) (hh : i < 4864) :
    checkRoot i = true :=
  replay_split checked4736_4800 checked4800_4864 i hl hh

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 4736 ≤ i)
    (hh : i < 4864) : AllExtensions (HasWitness edges) 8 (catalog8 i) 5 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked4736_4864 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots4736
