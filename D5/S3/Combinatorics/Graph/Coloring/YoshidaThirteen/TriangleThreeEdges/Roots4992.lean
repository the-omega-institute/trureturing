/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Roots4992
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen
   digest: Check the extension trees for catalog roots starting at 4992. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots4992

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

open YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 5) := #[
  branch [(0, leaf 21451), (1, leaf 21395), (2, leaf 21403), (3, leaf 21397), (7, leaf 21398), (15, leaf 21399), (31, leaf 21407)],
  branch [(0, leaf 21452), (1, leaf 21408), (2, leaf 21416), (3, leaf 21417), (7, leaf 21418), (15, leaf 21450)],
  branch [(0, leaf 21394), (1, leaf 21421), (2, leaf 21409), (3, leaf 21423), (7, leaf 21424), (15, leaf 21399), (31, leaf 21413)],
  branch [(0, leaf 21453), (1, leaf 21421), (2, leaf 21416), (3, leaf 21423), (7, leaf 21424), (15, leaf 21454)],
  branch [(0, leaf 21425), (1, leaf 21455), (2, leaf 21456), (3, leaf 21457), (7, leaf 21458), (15, leaf 21459), (31, leaf 21460)],
  branch [(0, leaf 21443), (1, leaf 21444), (2, leaf 21396), (3, leaf 21404), (7, leaf 21445), (15, leaf 21412), (31, leaf 21461), (63, leaf 21462), (127, leaf 21463), (255, leaf 21464)],
  branch [(0, leaf 21446), (1, leaf 21402), (2, leaf 21447), (3, leaf 21448), (7, leaf 21449), (15, leaf 21465)],
  branch [(0, leaf 21451), (1, leaf 21466), (2, leaf 21427), (3, leaf 21467), (7, leaf 21468), (15, leaf 21441), (31, leaf 21442)],
  branch [(0, leaf 21394), (1, leaf 21421), (2, leaf 21409), (3, leaf 21423), (7, leaf 21424), (15, leaf 21469), (31, leaf 21470)],
  branch [(0, leaf 21453), (1, leaf 21421), (2, leaf 21416), (3, leaf 21423), (7, leaf 21424), (15, leaf 21441), (31, leaf 21471)],
  branch [(0, leaf 21453), (1, leaf 21395), (2, leaf 21447), (3, leaf 21397), (7, leaf 21398), (15, leaf 21454)],
  branch [(0, leaf 21453), (1, leaf 21421), (2, leaf 21416), (3, leaf 21423), (7, leaf 21424), (15, leaf 21419)],
  branch [(0, leaf 21472), (1, leaf 21415), (2, leaf 21422), (3, leaf 21410), (7, leaf 21473), (15, leaf 21474), (31, leaf 21407)],
  branch [(0, leaf 21475), (1, leaf 21436), (2, leaf 21440), (3, leaf 21433), (7, leaf 21476), (15, leaf 21477), (31, leaf 21431)],
  branch [(0, leaf 21478), (1, leaf 21402), (2, leaf 21403), (3, leaf 21404), (7, leaf 21479), (15, leaf 21406), (31, leaf 21407)],
  branch [(0, leaf 21480), (1, leaf 21408), (2, leaf 21409), (3, leaf 21481), (7, leaf 21411), (15, leaf 21412), (31, leaf 21413)],
  branch [(0, leaf 21482), (1, leaf 21483), (2, leaf 21416), (3, leaf 21417), (7, leaf 21418), (15, leaf 21450)],
  branch [(0, leaf 21484), (1, leaf 21421), (2, leaf 21485), (3, leaf 21423), (7, leaf 21424), (15, leaf 21399), (31, leaf 21407)],
  branch [(0, leaf 21486), (1, leaf 21436), (2, leaf 21440), (3, leaf 21433), (7, leaf 21476), (15, leaf 21487), (31, leaf 21460)],
  branch [(0, leaf 21401), (1, leaf 21402), (2, leaf 21403), (3, leaf 21404), (7, leaf 21405), (15, leaf 21406), (31, leaf 21407)],
  branch [(0, leaf 21017), (1, leaf 21408), (2, leaf 21409), (3, leaf 21410), (7, leaf 21411), (15, leaf 21412), (31, leaf 21413)],
  branch [(0, leaf 21414), (1, leaf 21415), (2, leaf 21416), (3, leaf 21417), (7, leaf 21418), (15, leaf 21465)],
  branch [(0, leaf 21420), (1, leaf 21421), (2, leaf 21422), (3, leaf 21423), (7, leaf 21424), (15, leaf 21399), (31, leaf 21407)],
  branch [(0, leaf 21425), (1, leaf 21426), (2, leaf 21427), (3, leaf 21428), (7, leaf 21429), (15, leaf 21430), (31, leaf 21431)],
  branch [(0, leaf 21432), (1, leaf 21408), (2, leaf 21409), (3, leaf 21433), (7, leaf 21411), (15, leaf 21434), (31, leaf 21431)],
  branch [(0, leaf 21435), (1, leaf 21436), (2, leaf 21416), (3, leaf 21417), (7, leaf 21418), (15, leaf 21437), (31, leaf 21438)],
  branch [(0, leaf 21439), (1, leaf 21421), (2, leaf 21440), (3, leaf 21423), (7, leaf 21424), (15, leaf 21441), (31, leaf 21442)],
  branch [(0, leaf 21443), (1, leaf 21444), (2, leaf 21396), (3, leaf 21404), (7, leaf 21445), (15, leaf 21412), (31, leaf 21400)],
  branch [(0, leaf 21446), (1, leaf 21402), (2, leaf 21447), (3, leaf 21448), (7, leaf 21449), (15, leaf 21450)],
  branch [(0, leaf 21451), (1, leaf 21395), (2, leaf 21403), (3, leaf 21397), (7, leaf 21398), (15, leaf 21399), (31, leaf 21407)],
  branch [(0, leaf 21452), (1, leaf 21408), (2, leaf 21416), (3, leaf 21417), (7, leaf 21418), (15, leaf 21450)],
  branch [(0, leaf 21394), (1, leaf 21421), (2, leaf 21409), (3, leaf 21423), (7, leaf 21424), (15, leaf 21399), (31, leaf 21413)],
  branch [(0, leaf 21453), (1, leaf 21421), (2, leaf 21416), (3, leaf 21423), (7, leaf 21424), (15, leaf 21454)],
  branch [(0, leaf 21488), (1, leaf 21483), (3, leaf 21481), (7, leaf 21489), (15, leaf 21490), (31, leaf 21407), (128, leaf 21491)],
  branch [(0, leaf 21492), (1, leaf 21415), (3, leaf 21410), (7, leaf 21473), (15, leaf 21474), (31, leaf 21407), (128, leaf 21493)],
  branch [(0, leaf 21494), (1, leaf 21436), (3, leaf 21433), (7, leaf 21476), (15, leaf 21477), (31, leaf 21431), (128, leaf 21495)],
  branch [(0, leaf 21496), (1, leaf 21402), (3, leaf 21404), (7, leaf 21497), (23, leaf 21498), (31, leaf 21407), (128, leaf 21499)],
  branch [(0, leaf 21500), (1, leaf 21408), (3, leaf 21411), (11, leaf 21501), (15, leaf 21412), (31, leaf 21413), (128, leaf 21502)],
  branch [(0, leaf 21503), (1, leaf 21417), (5, leaf 21418), (13, leaf 21450), (128, leaf 21504)],
  branch [(0, leaf 21505), (2, leaf 21506), (6, leaf 21507), (14, leaf 21508), (15, leaf 21399), (31, leaf 21407), (128, leaf 21509)],
  branch [(0, leaf 21510), (128, branch [(0, leaf 16828), (1, leaf 16829), (3, leaf 16830), (7, leaf 16831), (15, leaf 16832)]), (129, branch [(0, leaf 16833), (1, leaf 16834), (3, leaf 16835), (7, leaf 16836), (15, leaf 16837)]), (130, branch [(0, leaf 16838), (1, leaf 16839), (3, leaf 16840), (7, leaf 16841), (15, leaf 16842)]), (131, branch [(0, leaf 16843), (1, leaf 16834), (3, leaf 16844), (7, leaf 16845), (15, leaf 16842)]), (132, branch [(0, leaf 16846), (1, leaf 16847), (3, leaf 16848), (7, leaf 16849), (15, leaf 16850)]), (133, branch [(0, leaf 16833), (1, leaf 16851), (3, leaf 16835), (7, leaf 16836), (15, leaf 16850)]), (134, branch [(0, leaf 16852), (1, leaf 16839), (3, leaf 16840), (7, leaf 16841), (15, leaf 16842)]), (135, branch [(0, leaf 16853), (1, leaf 16851), (3, leaf 16844), (7, leaf 16854), (15, leaf 16842)]), (136, leaf 21464), (144, leaf 21511), (160, leaf 21512), (192, leaf 21513)],
  branch [(0, leaf 21514), (1, leaf 21515), (2, leaf 21516), (3, leaf 21517), (7, leaf 21518), (15, leaf 21519), (31, leaf 21520)],
  branch [(0, leaf 21521), (1, leaf 21522), (2, leaf 21523), (3, leaf 21524), (7, leaf 21525), (15, leaf 21526), (31, leaf 21527)],
  branch [(0, leaf 21528), (1, leaf 21529), (2, leaf 21530), (3, leaf 21531), (7, leaf 21532), (15, leaf 21533), (31, leaf 21534)],
  branch [(0, leaf 21535), (1, leaf 21536), (2, leaf 21537), (3, leaf 21538), (7, leaf 21539), (15, leaf 21540), (31, leaf 21527)],
  branch [(0, leaf 21541), (1, leaf 21542), (2, leaf 21543), (3, leaf 21544), (7, leaf 21545), (15, leaf 21546), (31, leaf 21547)],
  branch [(0, leaf 21548), (1, leaf 21529), (2, leaf 21530), (3, leaf 21531), (7, leaf 21532), (15, leaf 21533), (31, leaf 21549)],
  branch [(0, leaf 21550), (1, leaf 21536), (2, leaf 21551), (3, leaf 21538), (7, leaf 21539), (15, leaf 21540), (31, leaf 21527)],
  branch [(0, leaf 21078), (1, leaf 21552), (2, leaf 21523), (3, leaf 21553), (7, leaf 21554), (15, leaf 21555), (31, leaf 21556)],
  branch [(0, leaf 21548), (1, leaf 21529), (2, leaf 21530), (3, leaf 21531), (7, leaf 21532), (15, leaf 21533), (31, leaf 21557), (63, leaf 21558), (127, leaf 21559), (255, leaf 21560)],
  branch [(0, leaf 21561), (1, leaf 21552), (2, leaf 21562), (3, leaf 21563), (7, leaf 21564), (15, leaf 21565)],
  branch [(0, leaf 21548), (1, leaf 21552), (2, leaf 21530), (3, leaf 21553), (7, leaf 21566), (15, leaf 21567), (31, leaf 21568)],
  branch [(0, leaf 21472), (1, leaf 21569), (2, leaf 21570), (3, leaf 21571), (7, leaf 21572), (15, leaf 21573), (31, leaf 21527)],
  branch [(0, leaf 21574), (1, leaf 21575), (2, leaf 21576), (3, leaf 21577), (7, leaf 21578), (15, leaf 21579), (31, leaf 21547)],
  branch [(0, leaf 21580), (1, leaf 21522), (2, leaf 21523), (3, leaf 21524), (7, leaf 21525), (15, leaf 21526), (31, leaf 21527)],
  branch [(0, leaf 21480), (1, leaf 21529), (2, leaf 21530), (3, leaf 21531), (7, leaf 21532), (15, leaf 21533), (31, leaf 21534)],
  branch [(0, leaf 21581), (1, leaf 21582), (2, leaf 21562), (3, leaf 21583), (7, leaf 21584)],
  branch [(0, leaf 21585), (1, leaf 21536), (2, leaf 21586), (3, leaf 21538), (7, leaf 21539), (15, leaf 21540), (31, leaf 21527)],
  branch [(0, leaf 21521), (1, leaf 21522), (2, leaf 21523), (3, leaf 21524), (7, leaf 21525), (15, leaf 21526), (31, leaf 21527)],
  branch [(0, leaf 21078), (1, leaf 21587), (2, leaf 21523), (3, leaf 21588), (7, leaf 21589), (15, leaf 21590), (31, leaf 21591), (63, leaf 21592), (127, leaf 21593), (255, leaf 21594)],
  branch [(0, leaf 21595), (1, leaf 21596), (3, leaf 21597), (7, leaf 21598), (15, leaf 21599), (31, leaf 21527), (128, leaf 21600)],
  branch [(0, leaf 21601), (1, leaf 21522), (3, leaf 21524), (7, leaf 21525), (15, leaf 21526), (31, leaf 21527), (128, leaf 21602)],
  branch [(0, leaf 21603), (1, leaf 21604), (2, leaf 21605), (3, leaf 21606), (7, leaf 21607), (15, leaf 21608), (31, leaf 21609)],
  branch [(0, leaf 21610), (1, leaf 21611), (2, leaf 21612), (3, leaf 21613), (7, leaf 21614), (15, leaf 21615), (31, leaf 21616)],
  branch [(0, leaf 21617), (1, leaf 21618), (2, leaf 21619), (3, leaf 21620), (7, leaf 21621), (15, leaf 21622), (31, leaf 21609)],
  branch [(0, leaf 21623), (1, leaf 21604), (2, leaf 21624), (3, leaf 21606), (7, leaf 21607), (15, leaf 21608), (31, leaf 21625)],
  branch [(0, leaf 21626), (1, leaf 21611), (2, leaf 21627), (3, leaf 21613), (7, leaf 21614), (15, leaf 21615), (31, leaf 21628)],
  branch [(0, leaf 21629), (1, leaf 21630), (2, leaf 21631), (3, leaf 21632), (7, leaf 21633), (15, leaf 21634), (31, leaf 21635)],
  branch [(0, leaf 21636), (1, leaf 21637), (2, leaf 21638), (3, leaf 21639), (7, leaf 21640), (15, leaf 21641), (31, leaf 21642), (63, leaf 21643), (127, leaf 21644), (255, leaf 21645)],
  branch [(0, leaf 21646), (1, leaf 21618), (2, leaf 21619), (3, leaf 21620), (7, leaf 21621), (15, leaf 21622), (31, leaf 21647), (63, leaf 21648), (127, leaf 21649), (255, leaf 21650)],
  branch [(0, leaf 21651), (1, leaf 21652), (2, leaf 21653), (3, leaf 21654), (7, leaf 21655), (15, leaf 21656), (31, leaf 21616)],
  branch [(0, leaf 21475), (1, leaf 21657), (2, leaf 21658), (3, leaf 21659), (7, leaf 21660), (15, leaf 21661), (31, leaf 21625)],
  branch [(0, leaf 21662), (1, leaf 21663), (2, leaf 21631), (3, leaf 21664), (7, leaf 21665), (15, leaf 21666), (31, leaf 21628)],
  branch [(0, leaf 21667), (1, leaf 21637), (2, leaf 21638), (3, leaf 21639), (7, leaf 21640), (15, leaf 21641), (31, leaf 21616)],
  branch [(0, leaf 21668), (1, leaf 21611), (2, leaf 21669), (3, leaf 21613), (7, leaf 21614), (15, leaf 21615), (31, leaf 21616)],
  branch [(0, leaf 21670), (1, leaf 21663), (2, leaf 21631), (3, leaf 21664), (7, leaf 21665), (15, leaf 21666), (31, leaf 21671), (63, leaf 21672), (127, leaf 21644), (255, leaf 21645)],
  branch [(0, leaf 21629), (1, leaf 21673), (2, leaf 21631), (3, leaf 21674), (7, leaf 21675), (15, leaf 21676), (31, leaf 21625)],
  branch [(0, leaf 21677), (1, leaf 21678), (3, leaf 21679), (7, leaf 21680), (15, leaf 21681), (31, leaf 21616), (128, leaf 21682)],
  branch [(0, leaf 21683), (1, leaf 21663), (3, leaf 21664), (7, leaf 21665), (15, leaf 21666), (31, leaf 21628), (128, leaf 21684)],
  branch [(0, leaf 21685), (1, leaf 21309), (2, leaf 21686), (3, leaf 21687), (7, leaf 21312), (15, leaf 21313), (31, leaf 21688), (63, leaf 21315), (127, leaf 21689), (255, leaf 21690)],
  branch [(0, leaf 21691), (1, leaf 21692), (2, leaf 21328), (3, leaf 21693), (7, leaf 21330), (15, leaf 21694), (31, leaf 21695)],
  branch [(0, leaf 21696), (1, leaf 21697), (2, leaf 21698), (3, leaf 21699), (7, leaf 21700), (15, leaf 21701), (31, leaf 21702), (63, leaf 21703), (127, leaf 21704), (255, leaf 21705)],
  branch [(0, leaf 21706), (1, leaf 21707), (2, leaf 21708), (3, leaf 21709), (7, leaf 21710), (15, leaf 21711), (31, leaf 21712), (63, leaf 21713), (127, leaf 21714), (255, leaf 21715)],
  branch [(0, leaf 21716), (1, leaf 21309), (2, leaf 21328), (3, leaf 21693), (7, leaf 21330), (15, leaf 21717)],
  branch [(0, leaf 21718), (1, leaf 21719), (2, leaf 21720), (3, leaf 21721), (7, leaf 21722), (15, leaf 21717)],
  branch [(0, leaf 21706), (1, leaf 21723), (2, leaf 21708), (3, leaf 21687), (7, leaf 21724), (15, leaf 21725), (31, leaf 21726)],
  branch [(0, leaf 21727), (1, leaf 21723), (2, leaf 21328), (3, leaf 21693), (7, leaf 21728)],
  branch [(0, leaf 21729), (1, leaf 21692), (2, leaf 21344), (3, leaf 21730), (7, leaf 21312), (15, leaf 21694), (31, leaf 21695)],
  branch [(0, leaf 21731), (1, leaf 21732), (2, leaf 21686), (3, leaf 21733), (7, leaf 21734), (15, leaf 21735), (31, leaf 21736)],
  branch [(0, leaf 21737), (1, leaf 21707), (2, leaf 21708), (3, leaf 21709), (7, leaf 21710), (15, leaf 21711), (31, leaf 21738)],
  branch [(0, leaf 21739), (1, leaf 21692), (2, leaf 21328), (3, leaf 21693), (7, leaf 21330), (15, leaf 21717)],
  branch [(0, leaf 21740), (1, leaf 21741), (2, leaf 21742), (3, leaf 21743), (7, leaf 21744), (15, leaf 21745), (31, leaf 21736)],
  branch [(0, leaf 21685), (1, leaf 21746), (2, leaf 21686), (3, leaf 21747), (7, leaf 21748), (15, leaf 21749), (31, leaf 21366)],
  branch [(0, leaf 21691), (1, leaf 21750), (2, leaf 21328), (3, leaf 21751), (7, leaf 21752), (15, leaf 21753), (31, leaf 21754)],
  branch [(0, leaf 21706), (1, leaf 21707), (2, leaf 21708), (3, leaf 21709), (7, leaf 21710), (15, leaf 21711), (31, leaf 21755)],
  branch [(0, leaf 21716), (1, leaf 21750), (2, leaf 21328), (3, leaf 21756)],
  branch [(0, leaf 21685), (1, leaf 21309), (2, leaf 21686), (3, leaf 21687), (7, leaf 21312), (15, leaf 21757), (31, leaf 21758)],
  branch [(0, leaf 21759), (1, leaf 21760), (2, leaf 21708), (3, leaf 21761), (7, leaf 21762), (15, leaf 21763), (31, leaf 21764)],
  branch [(0, leaf 21691), (1, leaf 21765), (2, leaf 21328), (3, leaf 21766), (7, leaf 21767), (15, leaf 21768), (31, leaf 21769)],
  branch [(0, leaf 21696), (1, leaf 21770), (2, leaf 21698), (3, leaf 21771), (7, leaf 21772), (15, leaf 21773), (31, leaf 21764)],
  branch [(0, leaf 21706), (1, leaf 21707), (2, leaf 21708), (3, leaf 21709), (7, leaf 21710), (15, leaf 21711), (31, leaf 21712), (63, leaf 21713), (127, leaf 21714), (255, leaf 21715)],
  branch [(0, leaf 21716), (1, leaf 21309), (2, leaf 21328), (3, leaf 21693), (7, leaf 21330), (15, leaf 21774)],
  branch [(0, leaf 21727), (1, leaf 21765), (2, leaf 21328), (3, leaf 21775)],
  branch [(0, leaf 21718), (1, leaf 21770), (2, leaf 21720), (3, leaf 21775)],
  branch [(0, leaf 21706), (1, leaf 21723), (2, leaf 21708), (3, leaf 21687), (7, leaf 21724), (15, leaf 21725), (31, leaf 21726)],
  branch [(0, leaf 21716), (1, leaf 21750), (2, leaf 21328), (3, leaf 21751), (7, leaf 21752), (15, leaf 21753), (31, leaf 21776), (63, leaf 21340), (127, leaf 21777), (255, leaf 21778)],
  branch [(0, leaf 21727), (1, leaf 21723), (2, leaf 21328), (3, leaf 21693), (7, leaf 21728)],
  branch [(0, leaf 21779), (1, leaf 21780), (2, leaf 21781), (3, leaf 21782), (7, leaf 21783), (15, leaf 21784), (31, leaf 21736)],
  branch [(0, leaf 21374), (1, leaf 21785), (2, leaf 21344), (3, leaf 21786), (7, leaf 21787), (15, leaf 21788), (31, leaf 21366)],
  branch [(0, leaf 21789), (1, leaf 21732), (2, leaf 21686), (3, leaf 21733), (7, leaf 21734), (15, leaf 21735), (31, leaf 21736)],
  branch [(0, leaf 21790), (1, leaf 21750), (2, leaf 21328), (3, leaf 21756)],
  branch [(0, leaf 21729), (1, leaf 21791), (2, leaf 21344), (3, leaf 21792), (7, leaf 21793), (15, leaf 21794), (31, leaf 21764)],
  branch [(0, leaf 21731), (1, leaf 21732), (2, leaf 21686), (3, leaf 21733), (7, leaf 21734), (15, leaf 21735), (31, leaf 21736)],
  branch [(0, leaf 21737), (1, leaf 21707), (2, leaf 21708), (3, leaf 21709), (7, leaf 21710), (15, leaf 21711), (31, leaf 21738)],
  branch [(0, leaf 21739), (1, leaf 21765), (2, leaf 21328), (3, leaf 21775)],
  branch [(0, leaf 21740), (1, leaf 21741), (2, leaf 21742), (3, leaf 21743), (7, leaf 21744), (15, leaf 21745), (31, leaf 21736)],
  branch [(0, leaf 21685), (1, leaf 21746), (2, leaf 21686), (3, leaf 21747), (7, leaf 21748), (15, leaf 21749), (31, leaf 21366)],
  branch [(0, leaf 21691), (1, leaf 21750), (2, leaf 21328), (3, leaf 21751), (7, leaf 21752), (15, leaf 21753), (31, leaf 21754)],
  branch [(0, leaf 21706), (1, leaf 21707), (2, leaf 21708), (3, leaf 21709), (7, leaf 21710), (15, leaf 21711), (31, leaf 21755)],
  branch [(0, leaf 21716), (1, leaf 21750), (2, leaf 21328), (3, leaf 21756)],
  branch [(0, leaf 21795), (1, leaf 21382), (3, leaf 21383), (7, leaf 21384), (15, leaf 21385), (31, leaf 21736), (128, leaf 21796)],
  branch [(0, leaf 21797), (1, leaf 21780), (3, leaf 21782), (7, leaf 21783), (15, leaf 21784), (31, leaf 21736), (128, leaf 21798)],
  branch [(0, leaf 21799), (1, leaf 21785), (3, leaf 21786), (7, leaf 21787), (15, leaf 21788), (31, leaf 21366), (128, leaf 21800)],
  branch [(0, leaf 21801), (1, leaf 21732), (3, leaf 21733), (7, leaf 21734), (15, leaf 21735), (31, leaf 21736), (128, leaf 21802)],
  branch [(0, leaf 21803), (1, leaf 21750), (3, leaf 21756), (128, leaf 21804)],
  branch [(0, leaf 21805), (128, branch [(0, leaf 16855), (1, leaf 16856), (3, leaf 16823)]), (129, leaf 21715), (130, branch [(0, leaf 16857), (1, leaf 16856), (3, leaf 16825)]), (132, leaf 21806), (136, leaf 21807), (144, leaf 21808), (160, leaf 21809), (192, leaf 21810)],
  branch [(0, leaf 21811), (1, leaf 21812), (2, leaf 21813), (3, leaf 21814), (7, leaf 21815), (15, leaf 21816), (31, leaf 21817), (63, leaf 21818), (127, leaf 21819), (255, leaf 21820)],
  branch [(0, leaf 21585), (1, leaf 21812), (2, leaf 21821), (3, leaf 21822), (7, leaf 21823), (15, leaf 21824)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 5 8 (catalog8 i) (roots.getD (i - 4992) (leaf 0))

private theorem checked4992_4996 (i : Nat) (hl : 4992 ≤ i) (hh : i < 4996) :
    checkRoot i = true :=
  checkBlock_sound (start := 4992) (count := 4) (by decide +kernel) i hl hh
private theorem checked4996_5000 (i : Nat) (hl : 4996 ≤ i) (hh : i < 5000) :
    checkRoot i = true :=
  checkBlock_sound (start := 4996) (count := 4) (by decide +kernel) i hl hh
private theorem checked4992_5000 (i : Nat) (hl : 4992 ≤ i) (hh : i < 5000) :
    checkRoot i = true :=
  replay_split checked4992_4996 checked4996_5000 i hl hh
private theorem checked5000_5004 (i : Nat) (hl : 5000 ≤ i) (hh : i < 5004) :
    checkRoot i = true :=
  checkBlock_sound (start := 5000) (count := 4) (by decide +kernel) i hl hh
private theorem checked5004_5008 (i : Nat) (hl : 5004 ≤ i) (hh : i < 5008) :
    checkRoot i = true :=
  checkBlock_sound (start := 5004) (count := 4) (by decide +kernel) i hl hh
private theorem checked5000_5008 (i : Nat) (hl : 5000 ≤ i) (hh : i < 5008) :
    checkRoot i = true :=
  replay_split checked5000_5004 checked5004_5008 i hl hh
private theorem checked4992_5008 (i : Nat) (hl : 4992 ≤ i) (hh : i < 5008) :
    checkRoot i = true :=
  replay_split checked4992_5000 checked5000_5008 i hl hh
private theorem checked5008_5012 (i : Nat) (hl : 5008 ≤ i) (hh : i < 5012) :
    checkRoot i = true :=
  checkBlock_sound (start := 5008) (count := 4) (by decide +kernel) i hl hh
private theorem checked5012_5016 (i : Nat) (hl : 5012 ≤ i) (hh : i < 5016) :
    checkRoot i = true :=
  checkBlock_sound (start := 5012) (count := 4) (by decide +kernel) i hl hh
private theorem checked5008_5016 (i : Nat) (hl : 5008 ≤ i) (hh : i < 5016) :
    checkRoot i = true :=
  replay_split checked5008_5012 checked5012_5016 i hl hh
private theorem checked5016_5020 (i : Nat) (hl : 5016 ≤ i) (hh : i < 5020) :
    checkRoot i = true :=
  checkBlock_sound (start := 5016) (count := 4) (by decide +kernel) i hl hh
private theorem checked5020_5024 (i : Nat) (hl : 5020 ≤ i) (hh : i < 5024) :
    checkRoot i = true :=
  checkBlock_sound (start := 5020) (count := 4) (by decide +kernel) i hl hh
private theorem checked5016_5024 (i : Nat) (hl : 5016 ≤ i) (hh : i < 5024) :
    checkRoot i = true :=
  replay_split checked5016_5020 checked5020_5024 i hl hh
private theorem checked5008_5024 (i : Nat) (hl : 5008 ≤ i) (hh : i < 5024) :
    checkRoot i = true :=
  replay_split checked5008_5016 checked5016_5024 i hl hh
private theorem checked4992_5024 (i : Nat) (hl : 4992 ≤ i) (hh : i < 5024) :
    checkRoot i = true :=
  replay_split checked4992_5008 checked5008_5024 i hl hh
private theorem checked5024_5028 (i : Nat) (hl : 5024 ≤ i) (hh : i < 5028) :
    checkRoot i = true :=
  checkBlock_sound (start := 5024) (count := 4) (by decide +kernel) i hl hh
private theorem checked5028_5032 (i : Nat) (hl : 5028 ≤ i) (hh : i < 5032) :
    checkRoot i = true :=
  checkBlock_sound (start := 5028) (count := 4) (by decide +kernel) i hl hh
private theorem checked5024_5032 (i : Nat) (hl : 5024 ≤ i) (hh : i < 5032) :
    checkRoot i = true :=
  replay_split checked5024_5028 checked5028_5032 i hl hh
private theorem checked5032_5036 (i : Nat) (hl : 5032 ≤ i) (hh : i < 5036) :
    checkRoot i = true :=
  checkBlock_sound (start := 5032) (count := 4) (by decide +kernel) i hl hh
private theorem checked5036_5040 (i : Nat) (hl : 5036 ≤ i) (hh : i < 5040) :
    checkRoot i = true :=
  checkBlock_sound (start := 5036) (count := 4) (by decide +kernel) i hl hh
private theorem checked5032_5040 (i : Nat) (hl : 5032 ≤ i) (hh : i < 5040) :
    checkRoot i = true :=
  replay_split checked5032_5036 checked5036_5040 i hl hh
private theorem checked5024_5040 (i : Nat) (hl : 5024 ≤ i) (hh : i < 5040) :
    checkRoot i = true :=
  replay_split checked5024_5032 checked5032_5040 i hl hh
private theorem checked5040_5044 (i : Nat) (hl : 5040 ≤ i) (hh : i < 5044) :
    checkRoot i = true :=
  checkBlock_sound (start := 5040) (count := 4) (by decide +kernel) i hl hh
private theorem checked5044_5048 (i : Nat) (hl : 5044 ≤ i) (hh : i < 5048) :
    checkRoot i = true :=
  checkBlock_sound (start := 5044) (count := 4) (by decide +kernel) i hl hh
private theorem checked5040_5048 (i : Nat) (hl : 5040 ≤ i) (hh : i < 5048) :
    checkRoot i = true :=
  replay_split checked5040_5044 checked5044_5048 i hl hh
private theorem checked5048_5052 (i : Nat) (hl : 5048 ≤ i) (hh : i < 5052) :
    checkRoot i = true :=
  checkBlock_sound (start := 5048) (count := 4) (by decide +kernel) i hl hh
private theorem checked5052_5056 (i : Nat) (hl : 5052 ≤ i) (hh : i < 5056) :
    checkRoot i = true :=
  checkBlock_sound (start := 5052) (count := 4) (by decide +kernel) i hl hh
private theorem checked5048_5056 (i : Nat) (hl : 5048 ≤ i) (hh : i < 5056) :
    checkRoot i = true :=
  replay_split checked5048_5052 checked5052_5056 i hl hh
private theorem checked5040_5056 (i : Nat) (hl : 5040 ≤ i) (hh : i < 5056) :
    checkRoot i = true :=
  replay_split checked5040_5048 checked5048_5056 i hl hh
private theorem checked5024_5056 (i : Nat) (hl : 5024 ≤ i) (hh : i < 5056) :
    checkRoot i = true :=
  replay_split checked5024_5040 checked5040_5056 i hl hh
private theorem checked4992_5056 (i : Nat) (hl : 4992 ≤ i) (hh : i < 5056) :
    checkRoot i = true :=
  replay_split checked4992_5024 checked5024_5056 i hl hh
private theorem checked5056_5060 (i : Nat) (hl : 5056 ≤ i) (hh : i < 5060) :
    checkRoot i = true :=
  checkBlock_sound (start := 5056) (count := 4) (by decide +kernel) i hl hh
private theorem checked5060_5064 (i : Nat) (hl : 5060 ≤ i) (hh : i < 5064) :
    checkRoot i = true :=
  checkBlock_sound (start := 5060) (count := 4) (by decide +kernel) i hl hh
private theorem checked5056_5064 (i : Nat) (hl : 5056 ≤ i) (hh : i < 5064) :
    checkRoot i = true :=
  replay_split checked5056_5060 checked5060_5064 i hl hh
private theorem checked5064_5068 (i : Nat) (hl : 5064 ≤ i) (hh : i < 5068) :
    checkRoot i = true :=
  checkBlock_sound (start := 5064) (count := 4) (by decide +kernel) i hl hh
private theorem checked5068_5072 (i : Nat) (hl : 5068 ≤ i) (hh : i < 5072) :
    checkRoot i = true :=
  checkBlock_sound (start := 5068) (count := 4) (by decide +kernel) i hl hh
private theorem checked5064_5072 (i : Nat) (hl : 5064 ≤ i) (hh : i < 5072) :
    checkRoot i = true :=
  replay_split checked5064_5068 checked5068_5072 i hl hh
private theorem checked5056_5072 (i : Nat) (hl : 5056 ≤ i) (hh : i < 5072) :
    checkRoot i = true :=
  replay_split checked5056_5064 checked5064_5072 i hl hh
private theorem checked5072_5076 (i : Nat) (hl : 5072 ≤ i) (hh : i < 5076) :
    checkRoot i = true :=
  checkBlock_sound (start := 5072) (count := 4) (by decide +kernel) i hl hh
private theorem checked5076_5080 (i : Nat) (hl : 5076 ≤ i) (hh : i < 5080) :
    checkRoot i = true :=
  checkBlock_sound (start := 5076) (count := 4) (by decide +kernel) i hl hh
private theorem checked5072_5080 (i : Nat) (hl : 5072 ≤ i) (hh : i < 5080) :
    checkRoot i = true :=
  replay_split checked5072_5076 checked5076_5080 i hl hh
private theorem checked5080_5084 (i : Nat) (hl : 5080 ≤ i) (hh : i < 5084) :
    checkRoot i = true :=
  checkBlock_sound (start := 5080) (count := 4) (by decide +kernel) i hl hh
private theorem checked5084_5088 (i : Nat) (hl : 5084 ≤ i) (hh : i < 5088) :
    checkRoot i = true :=
  checkBlock_sound (start := 5084) (count := 4) (by decide +kernel) i hl hh
private theorem checked5080_5088 (i : Nat) (hl : 5080 ≤ i) (hh : i < 5088) :
    checkRoot i = true :=
  replay_split checked5080_5084 checked5084_5088 i hl hh
private theorem checked5072_5088 (i : Nat) (hl : 5072 ≤ i) (hh : i < 5088) :
    checkRoot i = true :=
  replay_split checked5072_5080 checked5080_5088 i hl hh
private theorem checked5056_5088 (i : Nat) (hl : 5056 ≤ i) (hh : i < 5088) :
    checkRoot i = true :=
  replay_split checked5056_5072 checked5072_5088 i hl hh
private theorem checked5088_5092 (i : Nat) (hl : 5088 ≤ i) (hh : i < 5092) :
    checkRoot i = true :=
  checkBlock_sound (start := 5088) (count := 4) (by decide +kernel) i hl hh
private theorem checked5092_5096 (i : Nat) (hl : 5092 ≤ i) (hh : i < 5096) :
    checkRoot i = true :=
  checkBlock_sound (start := 5092) (count := 4) (by decide +kernel) i hl hh
private theorem checked5088_5096 (i : Nat) (hl : 5088 ≤ i) (hh : i < 5096) :
    checkRoot i = true :=
  replay_split checked5088_5092 checked5092_5096 i hl hh
private theorem checked5096_5100 (i : Nat) (hl : 5096 ≤ i) (hh : i < 5100) :
    checkRoot i = true :=
  checkBlock_sound (start := 5096) (count := 4) (by decide +kernel) i hl hh
private theorem checked5100_5104 (i : Nat) (hl : 5100 ≤ i) (hh : i < 5104) :
    checkRoot i = true :=
  checkBlock_sound (start := 5100) (count := 4) (by decide +kernel) i hl hh
private theorem checked5096_5104 (i : Nat) (hl : 5096 ≤ i) (hh : i < 5104) :
    checkRoot i = true :=
  replay_split checked5096_5100 checked5100_5104 i hl hh
private theorem checked5088_5104 (i : Nat) (hl : 5088 ≤ i) (hh : i < 5104) :
    checkRoot i = true :=
  replay_split checked5088_5096 checked5096_5104 i hl hh
private theorem checked5104_5108 (i : Nat) (hl : 5104 ≤ i) (hh : i < 5108) :
    checkRoot i = true :=
  checkBlock_sound (start := 5104) (count := 4) (by decide +kernel) i hl hh
private theorem checked5108_5112 (i : Nat) (hl : 5108 ≤ i) (hh : i < 5112) :
    checkRoot i = true :=
  checkBlock_sound (start := 5108) (count := 4) (by decide +kernel) i hl hh
private theorem checked5104_5112 (i : Nat) (hl : 5104 ≤ i) (hh : i < 5112) :
    checkRoot i = true :=
  replay_split checked5104_5108 checked5108_5112 i hl hh
private theorem checked5112_5116 (i : Nat) (hl : 5112 ≤ i) (hh : i < 5116) :
    checkRoot i = true :=
  checkBlock_sound (start := 5112) (count := 4) (by decide +kernel) i hl hh
private theorem checked5116_5120 (i : Nat) (hl : 5116 ≤ i) (hh : i < 5120) :
    checkRoot i = true :=
  checkBlock_sound (start := 5116) (count := 4) (by decide +kernel) i hl hh
private theorem checked5112_5120 (i : Nat) (hl : 5112 ≤ i) (hh : i < 5120) :
    checkRoot i = true :=
  replay_split checked5112_5116 checked5116_5120 i hl hh
private theorem checked5104_5120 (i : Nat) (hl : 5104 ≤ i) (hh : i < 5120) :
    checkRoot i = true :=
  replay_split checked5104_5112 checked5112_5120 i hl hh
private theorem checked5088_5120 (i : Nat) (hl : 5088 ≤ i) (hh : i < 5120) :
    checkRoot i = true :=
  replay_split checked5088_5104 checked5104_5120 i hl hh
private theorem checked5056_5120 (i : Nat) (hl : 5056 ≤ i) (hh : i < 5120) :
    checkRoot i = true :=
  replay_split checked5056_5088 checked5088_5120 i hl hh
private theorem checked4992_5120 (i : Nat) (hl : 4992 ≤ i) (hh : i < 5120) :
    checkRoot i = true :=
  replay_split checked4992_5056 checked5056_5120 i hl hh

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 4992 ≤ i)
    (hh : i < 5120) : AllExtensions (HasWitness edges) 8 (catalog8 i) 5 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked4992_5120 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots4992
