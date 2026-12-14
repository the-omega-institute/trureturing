/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Roots3072
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen
   digest: Check the extension trees for catalog roots starting at 3072. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots3072

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

open YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 5) := #[
  branch [(0, leaf 7404), (1, leaf 13083), (2, leaf 15492), (3, leaf 15493), (7, leaf 15494), (15, leaf 15495), (31, leaf 15491)],
  branch [(0, leaf 15496), (1, leaf 15497), (2, leaf 15498), (17, leaf 15499), (49, leaf 15500), (177, branch [(0, leaf 16023), (1, leaf 16024)]), (179, branch [(0, leaf 16023), (1, leaf 16025)]), (181, leaf 15501), (183, leaf 15502), (185, leaf 15503), (187, leaf 15504), (191, leaf 15505), (241, branch [(0, leaf 16023), (1, leaf 16024)]), (243, branch [(0, leaf 16023), (1, leaf 16025)])],
  branch [(0, leaf 7900), (1, leaf 15506), (2, leaf 15487), (17, leaf 10260), (19, leaf 15488), (23, leaf 15489), (31, leaf 15507)],
  branch [(0, leaf 15508), (1, leaf 13083), (2, leaf 15509), (3, leaf 15493), (7, leaf 15494), (15, leaf 15507)],
  branch [(0, leaf 7901), (1, leaf 15510), (2, leaf 15511), (3, leaf 15477)],
  branch [(0, leaf 15549), (1, leaf 15550), (17, leaf 15551), (19, leaf 15477), (128, leaf 15552)],
  branch [(0, leaf 15553), (1, leaf 15512), (3, leaf 15477), (128, leaf 15554)],
  branch [(0, leaf 15555), (1, leaf 15479), (3, leaf 15539), (7, leaf 15540), (15, leaf 15541), (31, leaf 15491), (128, leaf 15556)],
  branch [(0, leaf 15557), (1, leaf 15543), (17, leaf 15544), (19, leaf 15481), (23, leaf 15482), (31, leaf 15507), (128, leaf 15558)],
  branch [(0, leaf 15559), (1, leaf 15506), (17, leaf 10260), (19, leaf 15477), (128, leaf 15560)],
  branch [(0, leaf 15561), (2, leaf 15562), (3, leaf 15477), (128, leaf 15563)],
  branch [(0, leaf 15564), (128, branch [(0, leaf 16029), (1, leaf 16030), (3, leaf 16031)]), (129, branch [(0, leaf 15252), (1, leaf 16032), (3, leaf 16033)]), (130, leaf 15521), (132, leaf 15565), (136, leaf 15566), (144, branch [(0, leaf 13777), (1, leaf 14030), (3, leaf 13848)]), (145, leaf 15567), (160, branch [(0, leaf 13781), (1, leaf 13782), (3, leaf 16031)]), (161, branch [(0, leaf 15252), (1, leaf 16032), (3, leaf 16033)]), (176, branch [(0, leaf 13777), (1, leaf 14030), (3, leaf 13848)]), (192, branch [(0, leaf 16034), (1, leaf 16035), (3, leaf 16031)]), (193, branch [(0, leaf 15252), (1, leaf 16032), (3, leaf 16033)]), (208, branch [(0, leaf 13777), (1, leaf 14030), (3, leaf 13848)]), (224, branch [(0, leaf 13781), (1, leaf 13782), (3, leaf 16031)]), (225, branch [(0, leaf 15252), (1, leaf 16032), (3, leaf 16033)]), (240, branch [(0, leaf 13777), (1, leaf 14030), (3, leaf 13848)])],
  branch [(0, leaf 15568), (1, leaf 15569), (2, leaf 15570), (3, leaf 15571), (6, leaf 15572), (7, leaf 15573), (14, leaf 15574), (15, leaf 15575), (17, leaf 15576), (19, leaf 15577), (23, leaf 15578), (31, leaf 15579), (49, leaf 15580), (51, leaf 15581), (55, leaf 15582), (63, leaf 15583), (177, branch [(0, leaf 16036), (1, leaf 16037), (17, leaf 16038), (49, leaf 16039), (177, leaf 16040), (433, branch [(0, leaf 7540), (1, leaf 7541)]), (435, branch [(0, leaf 7540), (1, leaf 7542)]), (437, leaf 16041), (441, leaf 16042), (497, branch [(0, leaf 7540), (1, leaf 7541)]), (499, branch [(0, leaf 7540), (1, leaf 7542)])]), (179, branch [(0, leaf 16043), (1, leaf 16044), (17, leaf 16045), (49, leaf 16046), (177, leaf 16047), (433, branch [(0, leaf 7543), (1, leaf 7544)]), (435, branch [(0, leaf 7543), (1, leaf 7545)]), (437, leaf 16048), (441, leaf 16049), (497, branch [(0, leaf 7543), (1, leaf 7544)]), (499, branch [(0, leaf 7543), (1, leaf 7545)])]), (181, branch [(0, leaf 16036), (1, leaf 16050)]), (183, branch [(0, leaf 16051), (1, leaf 16052)]), (185, branch [(0, leaf 16036), (1, leaf 16053)]), (187, branch [(0, leaf 16043), (1, leaf 16054)]), (189, branch [(0, leaf 16036), (1, leaf 16050)]), (191, branch [(0, leaf 16055), (1, leaf 16056)]), (241, branch [(0, leaf 16036), (1, leaf 16037), (17, leaf 16038), (49, leaf 16039), (177, leaf 16040), (433, branch [(0, leaf 7540), (1, leaf 7546)]), (435, branch [(0, leaf 7540), (1, leaf 7547)]), (437, leaf 16041), (441, leaf 16042), (497, branch [(0, leaf 7540), (1, leaf 7546)]), (499, branch [(0, leaf 7540), (1, leaf 7547)])]), (243, branch [(0, leaf 16043), (1, leaf 16044), (17, leaf 16045), (49, leaf 16046), (177, leaf 16047), (433, branch [(0, leaf 7543), (1, leaf 7548)]), (435, branch [(0, leaf 7543), (1, leaf 7549)]), (437, leaf 16048), (441, leaf 16049), (497, branch [(0, leaf 7543), (1, leaf 7548)]), (499, branch [(0, leaf 7543), (1, leaf 7549)])]), (245, branch [(0, leaf 16036), (1, leaf 16050)]), (247, branch [(0, leaf 16051), (1, leaf 16052)]), (249, branch [(0, leaf 16036), (1, leaf 16053)]), (251, branch [(0, leaf 16043), (1, leaf 16054)]), (253, branch [(0, leaf 16036), (1, leaf 16050)]), (255, branch [(0, leaf 16055), (1, leaf 16057), (3, leaf 16058)])],
  branch [(0, leaf 15584), (1, leaf 15585), (2, leaf 15586), (3, leaf 15587), (6, leaf 15588), (7, leaf 15589), (14, leaf 15574), (15, leaf 15575), (29, leaf 15590), (31, leaf 15591), (35, leaf 15592), (39, leaf 15593), (63, leaf 15594), (99, leaf 15595), (103, leaf 15596), (127, leaf 15583), (227, leaf 9267), (231, leaf 9268), (255, branch [(0, leaf 16055), (1, leaf 16057), (3, leaf 16058)])],
  branch [(0, leaf 15597), (1, leaf 15598), (2, leaf 15599), (3, leaf 15600), (5, leaf 15601), (6, leaf 15602), (7, leaf 15603), (11, leaf 9243), (13, leaf 15604), (14, leaf 9245), (15, leaf 15605), (23, leaf 15606), (31, leaf 15607), (55, leaf 15608), (63, leaf 15609), (119, leaf 15610), (127, leaf 15611), (247, leaf 15612), (255, leaf 15613)],
  branch [(0, leaf 15614), (1, leaf 15615), (2, leaf 15616), (3, leaf 15617), (7, leaf 15618), (15, leaf 15619)],
  branch [(0, leaf 15620), (1, leaf 15621), (2, leaf 15622), (3, leaf 15623), (7, leaf 15624), (15, leaf 15619)],
  branch [(0, leaf 15625), (1, leaf 15626), (2, leaf 15627), (3, leaf 15628), (7, leaf 15629), (15, leaf 15619)],
  branch [(0, leaf 15630), (1, leaf 15631), (2, leaf 15632), (3, leaf 15633), (6, leaf 15634), (7, leaf 15635), (14, leaf 9245), (15, leaf 15636), (17, leaf 15637), (19, leaf 15638), (23, leaf 15639), (31, leaf 15640), (49, leaf 15641), (51, leaf 15642), (55, leaf 15643), (63, leaf 15644), (127, leaf 15611), (177, branch [(0, leaf 16059), (1, leaf 16060)]), (179, branch [(0, leaf 16061), (1, leaf 16062)]), (181, branch [(0, leaf 16059), (1, leaf 16063)]), (183, branch [(0, leaf 16064), (1, leaf 16065)]), (241, branch [(0, leaf 16059), (1, leaf 16060)]), (243, branch [(0, leaf 16061), (1, leaf 16062)]), (245, branch [(0, leaf 16059), (1, leaf 16063)]), (247, branch [(0, leaf 16064), (1, leaf 16065)]), (249, leaf 15645), (251, leaf 15646), (255, leaf 15613)],
  branch [(0, leaf 15647), (1, leaf 15648), (2, leaf 15616), (17, leaf 15649), (49, leaf 15650), (177, branch [(0, leaf 16066), (1, leaf 16067)]), (179, branch [(0, leaf 16066), (1, leaf 16068)]), (181, leaf 15651), (183, leaf 15652), (185, leaf 15653), (187, leaf 15654), (191, leaf 15619), (241, branch [(0, leaf 16066), (1, leaf 16067)]), (243, branch [(0, leaf 16066), (1, leaf 16068)])],
  branch [(0, leaf 15655), (1, leaf 15656), (2, leaf 15657), (3, leaf 9323), (6, leaf 15602), (7, leaf 9326), (14, leaf 9245), (15, leaf 15636), (29, leaf 15658), (31, leaf 15640), (35, leaf 9328), (39, leaf 9329), (63, leaf 15644), (99, leaf 9330), (103, leaf 9331), (127, leaf 15611), (227, leaf 15659), (231, leaf 15660), (255, leaf 15613)],
  branch [(0, leaf 15661), (1, leaf 15626), (2, leaf 15616), (3, leaf 15628), (7, leaf 15652), (15, leaf 15619)],
  branch [(0, leaf 9209), (1, leaf 15615), (2, leaf 15627), (3, leaf 15617), (7, leaf 15618), (15, leaf 15619)],
  branch [(0, leaf 15662), (1, leaf 15663), (17, leaf 15649), (49, leaf 15650), (128, leaf 15664), (177, branch [(0, leaf 16069), (1, leaf 16070)]), (179, branch [(0, leaf 16069), (1, leaf 16071)]), (181, leaf 15665), (183, leaf 15666), (185, leaf 15667), (187, leaf 15668), (191, leaf 15619), (241, branch [(0, leaf 16069), (1, leaf 16070)]), (243, branch [(0, leaf 16069), (1, leaf 16071)])],
  branch [(0, leaf 15669), (1, leaf 15626), (3, leaf 15628), (7, leaf 15629), (15, leaf 15619), (128, leaf 15670)],
  branch [(0, leaf 15671), (1, leaf 15672), (2, leaf 15673), (3, leaf 15674), (7, leaf 15675), (15, leaf 15676)],
  branch [(0, leaf 15677), (1, leaf 15678), (2, leaf 15679), (3, leaf 15680), (6, leaf 15681), (7, leaf 15682), (14, leaf 15683), (15, leaf 15684), (17, leaf 15685), (19, leaf 15686), (23, leaf 15687), (31, leaf 15688), (49, leaf 15689), (51, leaf 15690), (55, leaf 15691), (63, leaf 15692), (127, leaf 15693), (177, branch [(0, leaf 16072), (1, leaf 16073)]), (179, branch [(0, leaf 16074), (1, leaf 16075)]), (181, branch [(0, leaf 16072), (1, leaf 16076)]), (183, branch [(0, leaf 16077), (1, leaf 16078)]), (241, branch [(0, leaf 16072), (1, leaf 16079)]), (243, branch [(0, leaf 16074), (1, leaf 16075)]), (245, branch [(0, leaf 16072), (1, leaf 16080)]), (247, branch [(0, leaf 16077), (1, leaf 16078)]), (249, leaf 15694), (251, leaf 15695), (255, leaf 15696)],
  branch [(0, leaf 15697), (1, leaf 15698), (2, leaf 15699), (3, leaf 15700), (6, leaf 15701), (7, leaf 15702), (14, leaf 15703), (15, leaf 15704), (17, leaf 15705), (19, leaf 15706), (23, leaf 15707), (31, leaf 15708), (49, leaf 15709), (51, leaf 15710), (55, leaf 15711), (63, leaf 15712), (113, leaf 15713), (115, leaf 15714), (119, leaf 15715), (127, leaf 15716), (241, leaf 15717), (243, leaf 15718), (247, leaf 15719), (255, leaf 15720)],
  branch [(0, leaf 15721), (1, leaf 15722), (2, leaf 15723), (3, leaf 15724), (5, leaf 15725), (6, leaf 15726), (7, leaf 15727), (11, leaf 15728), (13, leaf 15729), (14, leaf 15730), (15, leaf 15731), (23, leaf 15732), (31, leaf 15733), (55, leaf 15734), (63, leaf 15735), (119, leaf 15736), (127, leaf 15716), (247, leaf 15737), (255, leaf 15720)],
  branch [(0, leaf 15738), (1, leaf 15672), (2, leaf 15739), (3, leaf 15740), (7, leaf 15741), (15, leaf 15742)],
  branch [(0, leaf 15743), (1, leaf 15744), (2, leaf 15745), (3, leaf 15746), (7, leaf 15747), (15, leaf 15748), (31, leaf 15749), (63, leaf 15750), (127, leaf 15751), (255, leaf 15752)],
  branch [(0, leaf 15753), (1, leaf 15754), (16, leaf 15755), (17, leaf 15756), (33, leaf 15757), (48, leaf 15758), (49, leaf 15759), (81, leaf 15760), (97, leaf 15761), (112, leaf 15762), (113, leaf 15763), (145, leaf 15764), (177, branch [(0, leaf 16081), (1, leaf 16073)]), (179, branch [(0, leaf 16081), (1, leaf 16075)]), (181, branch [(0, leaf 16081), (1, leaf 16082)]), (183, branch [(0, leaf 16081), (1, leaf 16078)]), (185, leaf 15765), (187, leaf 15766), (191, leaf 15767), (209, branch [(0, leaf 16083), (1, leaf 16073)]), (211, branch [(0, leaf 16083), (1, leaf 16075)]), (213, branch [(0, leaf 16083), (1, leaf 16082)]), (215, branch [(0, leaf 16083), (1, leaf 16078)]), (223, leaf 15768), (225, leaf 15769), (240, leaf 15770), (241, branch [(0, leaf 16084), (1, leaf 16073), (16, leaf 16085)]), (243, branch [(0, leaf 16084), (1, leaf 16075), (16, leaf 16085)]), (245, branch [(0, leaf 16084), (1, leaf 16082), (16, leaf 16085)]), (247, branch [(0, leaf 16084), (1, leaf 16078), (16, leaf 16085)]), (255, leaf 15771)],
  branch [(0, leaf 15772), (1, leaf 15773), (2, leaf 9670), (3, leaf 15774), (7, leaf 15775), (15, leaf 15676)],
  branch [(0, leaf 15776), (1, leaf 15672), (2, leaf 15673), (3, leaf 15674), (7, leaf 15675), (15, leaf 15676)],
  branch [(0, leaf 15777), (1, leaf 15433), (2, leaf 15778), (3, leaf 15435), (6, leaf 15779), (7, leaf 15437), (14, leaf 15780), (15, leaf 15781), (17, leaf 15685), (19, leaf 15782), (23, leaf 15783), (31, leaf 15784), (49, leaf 15689), (51, leaf 15690), (55, leaf 15691), (63, leaf 15785), (127, leaf 15716), (177, branch [(0, leaf 16086), (1, leaf 16087)]), (179, branch [(0, leaf 16088), (1, leaf 16089)]), (181, branch [(0, leaf 16086), (1, leaf 16090)]), (183, branch [(0, leaf 16091), (1, leaf 16092)]), (241, branch [(0, leaf 16086), (1, leaf 16087)]), (243, branch [(0, leaf 16088), (1, leaf 16089)]), (245, branch [(0, leaf 16086), (1, leaf 16090)]), (247, branch [(0, leaf 16091), (1, leaf 16092)]), (249, leaf 15786), (251, leaf 15787), (255, leaf 15720)],
  branch [(0, leaf 15788), (1, leaf 15789), (2, leaf 15745), (17, leaf 15790), (19, leaf 15791), (23, leaf 15792), (31, leaf 15742)],
  branch [(0, leaf 15677), (1, leaf 15793), (2, leaf 15739), (17, leaf 15794), (19, leaf 15740), (23, leaf 15741), (31, leaf 15676)],
  branch [(0, leaf 15795), (1, leaf 15796), (2, leaf 15797), (3, leaf 15798), (6, leaf 15799), (7, leaf 15800), (14, leaf 15780), (15, leaf 15781), (17, leaf 15801), (19, leaf 15802), (23, leaf 15803), (31, leaf 15784), (49, leaf 15804), (51, leaf 15805), (55, leaf 8950), (63, leaf 15785), (113, leaf 15713), (115, leaf 15714), (119, leaf 15715), (127, leaf 15716), (241, leaf 15717), (243, leaf 15718), (247, leaf 15719), (255, leaf 15720)],
  branch [(0, leaf 15697), (1, leaf 15672), (2, leaf 15745), (3, leaf 15791), (7, leaf 15792), (15, leaf 15742)],
  branch [(0, leaf 15806), (1, leaf 15744), (2, leaf 15673), (3, leaf 15746), (7, leaf 15747), (15, leaf 15676)],
  branch [(0, leaf 15753), (1, leaf 15793), (16, leaf 15807), (17, leaf 15794), (19, leaf 15740), (23, leaf 15741), (31, leaf 15742)],
  branch [(0, leaf 15808), (1, leaf 15809), (17, leaf 15810), (19, leaf 15811), (23, leaf 15812), (31, leaf 15676), (128, leaf 15813)],
  branch [(0, leaf 15814), (1, leaf 15672), (3, leaf 15674), (7, leaf 15675), (15, leaf 15676), (128, leaf 15815)],
  branch [(0, leaf 9774), (1, leaf 13083), (2, leaf 9775), (3, leaf 15816)],
  branch [(0, leaf 15817), (1, leaf 15818), (2, leaf 15819), (3, leaf 15816)],
  branch [(0, leaf 15820), (1, leaf 15821), (2, leaf 15822), (3, leaf 15823), (7, leaf 15824), (15, leaf 15825), (31, leaf 15826)],
  branch [(0, leaf 9800), (1, leaf 15827), (2, leaf 15828), (17, leaf 15829), (19, leaf 15830), (23, leaf 15831), (31, leaf 15832)],
  branch [(0, leaf 15545), (1, leaf 15833), (2, leaf 15487), (17, leaf 15834), (19, leaf 15816)],
  branch [(0, leaf 9810), (1, leaf 13083), (2, leaf 15835), (3, leaf 15816)],
  branch [(0, leaf 9813), (1, leaf 15821), (2, leaf 15822), (3, leaf 15823), (7, leaf 15824), (15, leaf 15825), (31, leaf 15826)],
  branch [(0, leaf 9817), (1, leaf 15818), (2, leaf 15828), (3, leaf 15830), (7, leaf 15831), (15, leaf 15832)],
  branch [(0, leaf 7876), (1, leaf 15836), (2, leaf 15487), (3, leaf 15816)],
  branch [(0, leaf 9774), (1, leaf 13083), (2, leaf 9775), (3, leaf 15816)],
  branch [(0, leaf 15485), (1, leaf 9796), (2, leaf 15487), (3, leaf 15837), (7, leaf 15838), (15, leaf 15839), (31, leaf 15826)],
  branch [(0, leaf 9826), (1, leaf 15840), (2, leaf 15841), (17, leaf 15842), (49, leaf 15843), (177, branch [(0, leaf 16093), (1, leaf 16094)]), (179, branch [(0, leaf 16093), (1, leaf 16095)]), (181, leaf 15844), (183, leaf 15845), (185, leaf 15846), (187, leaf 15847), (191, leaf 15848), (241, branch [(0, leaf 16093), (1, leaf 16094)]), (243, branch [(0, leaf 16093), (1, leaf 16095)])],
  branch [(0, leaf 7900), (1, leaf 15833), (2, leaf 15487), (17, leaf 15834), (19, leaf 15837), (23, leaf 15838), (31, leaf 15832)],
  branch [(0, leaf 7901), (1, leaf 15510), (2, leaf 15511), (3, leaf 15816)],
  branch [(0, leaf 15849), (1, leaf 15850), (17, leaf 15851), (19, leaf 15816), (128, leaf 15852)],
  branch [(0, leaf 9840), (1, leaf 15818), (3, leaf 15816), (128, leaf 9841)],
  branch [(0, leaf 15853), (1, leaf 15821), (3, leaf 15823), (7, leaf 15824), (15, leaf 15825), (31, leaf 15826), (128, leaf 15854)],
  branch [(0, leaf 9844), (1, leaf 15827), (17, leaf 15829), (19, leaf 15830), (23, leaf 15831), (31, leaf 15832), (128, leaf 9845)],
  branch [(0, leaf 15559), (1, leaf 15833), (17, leaf 15834), (19, leaf 15816), (128, leaf 15560)],
  branch [(0, leaf 15561), (2, leaf 15855), (3, leaf 15816), (128, leaf 15563)],
  branch [(0, leaf 15856), (128, branch [(0, leaf 16029), (1, leaf 16030), (3, leaf 16096)]), (129, branch [(0, leaf 15252), (1, leaf 16097), (3, leaf 16098)]), (130, leaf 15857), (132, leaf 15858), (136, leaf 15859), (144, branch [(0, leaf 13777), (1, leaf 13778), (3, leaf 13779)]), (145, leaf 15860), (160, branch [(0, leaf 13781), (1, leaf 13782), (3, leaf 16096)]), (161, branch [(0, leaf 15252), (1, leaf 16097), (3, leaf 16098)]), (176, branch [(0, leaf 13777), (1, leaf 13785)]), (192, branch [(0, leaf 16034), (1, leaf 16035), (3, leaf 16096)]), (193, branch [(0, leaf 15252), (1, leaf 16097), (3, leaf 16098)]), (208, branch [(0, leaf 13777), (1, leaf 13778), (3, leaf 13779)]), (224, branch [(0, leaf 13781), (1, leaf 13782), (3, leaf 16096)]), (225, branch [(0, leaf 15252), (1, leaf 16097), (3, leaf 16098)]), (240, branch [(0, leaf 13777), (1, leaf 13785)])],
  branch [(0, leaf 15861), (1, leaf 15862), (2, leaf 9876), (3, leaf 15863), (7, leaf 15864), (15, leaf 15865)],
  branch [(0, leaf 15428), (1, leaf 8906), (2, leaf 8907), (3, leaf 15866), (7, leaf 15867), (15, leaf 15865)],
  branch [(0, leaf 15777), (1, leaf 15433), (2, leaf 15778), (3, leaf 15435), (6, leaf 15779), (7, leaf 15437), (14, leaf 8923), (15, leaf 15868), (17, leaf 15685), (19, leaf 15782), (23, leaf 15783), (31, leaf 15869), (49, leaf 15689), (51, leaf 15690), (55, leaf 15691), (63, leaf 15870), (127, leaf 15871), (177, branch [(0, leaf 16086), (1, leaf 16099)]), (179, branch [(0, leaf 16088), (1, leaf 16100)]), (181, branch [(0, leaf 16086), (1, leaf 16101)]), (183, branch [(0, leaf 16091), (1, leaf 16102)]), (241, branch [(0, leaf 16086), (1, leaf 16099)]), (243, branch [(0, leaf 16088), (1, leaf 16100)]), (245, branch [(0, leaf 16086), (1, leaf 16101)]), (247, branch [(0, leaf 16091), (1, leaf 16102)]), (249, leaf 15872), (251, leaf 15873), (255, leaf 15874)],
  branch [(0, leaf 15788), (1, leaf 9913), (2, leaf 8958), (17, leaf 15875), (19, leaf 15876), (23, leaf 15877), (31, leaf 15878)],
  branch [(0, leaf 15677), (1, leaf 8966), (2, leaf 15879), (17, leaf 15880), (19, leaf 15881), (23, leaf 15882), (31, leaf 15865)],
  branch [(0, leaf 9894), (1, leaf 9895), (2, leaf 9896), (3, leaf 9897), (6, leaf 9898), (7, leaf 9899), (17, leaf 15883), (19, leaf 15884), (22, leaf 9902), (23, leaf 15885), (31, leaf 15869), (63, leaf 15870), (71, leaf 9068), (81, leaf 15886), (83, leaf 15887), (86, leaf 9905), (87, leaf 15888), (127, leaf 15871), (199, leaf 15465), (209, branch [(0, leaf 13789), (1, leaf 16103)]), (211, branch [(0, leaf 13791), (1, leaf 16104)]), (213, branch [(0, leaf 13789), (1, leaf 16105)]), (214, leaf 15889), (215, branch [(0, leaf 13794), (1, leaf 16106), (2, leaf 16005)]), (241, branch [(0, leaf 13789), (1, leaf 16103)]), (243, branch [(0, leaf 13791), (1, leaf 16104)]), (245, branch [(0, leaf 13789), (1, leaf 16105)]), (247, branch [(0, leaf 13794), (1, leaf 16106), (2, leaf 16005)]), (249, leaf 15872), (251, leaf 15873), (255, leaf 15874)],
  branch [(0, leaf 9912), (1, leaf 9913), (2, leaf 8958), (17, leaf 15875), (19, leaf 15876), (23, leaf 15890), (31, leaf 15878)],
  branch [(0, leaf 15891), (1, leaf 8966), (2, leaf 15879), (17, leaf 15880), (19, leaf 15881), (23, leaf 15882), (31, leaf 15865)],
  branch [(0, leaf 15892), (1, leaf 8906), (2, leaf 15879), (3, leaf 15881), (7, leaf 15882), (15, leaf 15865)],
  branch [(0, leaf 15893), (1, leaf 15458), (17, leaf 15459), (19, leaf 15460), (23, leaf 15894), (31, leaf 15865), (128, leaf 15462)],
  branch [(0, leaf 9942), (1, leaf 9943), (17, leaf 9944), (19, leaf 15863), (23, leaf 15864), (31, leaf 15865), (128, leaf 9946)],
  branch [(0, leaf 9064), (1, leaf 8906), (3, leaf 15866), (7, leaf 15867), (15, leaf 15865), (128, leaf 9065)],
  branch [(0, leaf 9960), (1, leaf 15895), (2, leaf 15896), (3, leaf 15897)],
  branch [(0, leaf 15537), (1, leaf 15479), (2, leaf 15538), (3, leaf 15897)],
  branch [(0, leaf 9800), (1, leaf 15543), (2, leaf 15898), (17, leaf 15899), (19, leaf 15900), (23, leaf 15901), (31, leaf 15902)],
  branch [(0, leaf 15903), (1, leaf 15506), (2, leaf 15904), (17, leaf 9991), (19, leaf 15897)],
  branch [(0, leaf 9988), (1, leaf 15506), (4, leaf 9990), (17, leaf 9991), (19, leaf 15897)],
  branch [(0, leaf 15905), (1, leaf 15550), (17, leaf 15551), (19, leaf 15897), (128, leaf 15906)],
  branch [(0, leaf 15907), (1, leaf 15908), (17, leaf 10012), (19, leaf 15897), (128, leaf 15909)],
  branch [(0, leaf 15555), (1, leaf 15479), (3, leaf 15897), (128, leaf 15556)],
  branch [(0, leaf 15620), (1, leaf 15910), (2, leaf 15622), (17, leaf 15649), (49, leaf 15911), (113, branch [(0, leaf 16107), (1, leaf 14112)]), (115, branch [(0, leaf 16107), (1, leaf 16108)]), (117, leaf 15912), (119, leaf 15913), (121, leaf 15914), (123, leaf 15915), (127, leaf 15619), (241, branch [(0, leaf 16107), (1, leaf 14112)]), (243, branch [(0, leaf 16107), (1, leaf 16108)])],
  branch [(0, leaf 15772), (1, leaf 9640), (2, leaf 9670), (17, leaf 15916), (19, leaf 15774), (23, leaf 15775), (31, leaf 15676)],
  branch [(0, leaf 10335), (1, leaf 15917), (2, leaf 15918), (3, leaf 15919)],
  branch [(0, leaf 15903), (1, leaf 15920), (2, leaf 15921), (17, leaf 15922), (19, leaf 15919)],
  branch [(0, leaf 15923), (1, leaf 15924), (17, leaf 15925), (19, leaf 15919), (128, leaf 15926)],
  branch [(0, leaf 15927), (64, leaf 15928), (128, leaf 15929), (192, branch [(0, leaf 16109), (1, leaf 16110), (3, leaf 16111)]), (193, branch [(0, leaf 16112), (1, leaf 16113), (3, leaf 16114)]), (194, leaf 15930), (195, leaf 15919), (196, leaf 15931), (197, leaf 15932), (200, leaf 15933), (201, leaf 15934), (208, branch [(0, leaf 14176), (1, leaf 16115)]), (209, leaf 15935), (224, branch [(0, leaf 16116), (1, leaf 16117), (3, leaf 16111)]), (225, branch [(0, leaf 16112), (1, leaf 16113), (3, leaf 16114)]), (240, branch [(0, leaf 14176), (1, leaf 16115)])],
  branch [(0, leaf 15817), (1, leaf 15936), (2, leaf 15937), (3, leaf 15816)],
  branch [(0, leaf 15849), (1, leaf 15850), (17, leaf 15851), (19, leaf 15816), (128, leaf 15852)],
  branch [(0, leaf 15938), (1, leaf 15936), (3, leaf 15816), (64, leaf 15939), (128, leaf 15940)],
  branch [(0, leaf 15941), (2, leaf 15942), (3, leaf 15816)],
  branch [(0, leaf 15861), (1, leaf 15943), (2, leaf 15944), (17, leaf 15945), (19, leaf 15946), (23, leaf 15947), (31, leaf 15865)],
  branch [(0, leaf 15948), (1, leaf 15949), (2, leaf 15950), (3, leaf 15951), (7, leaf 15952), (15, leaf 15953), (31, leaf 15954)],
  branch [(0, leaf 15955), (1, leaf 15956), (2, leaf 15957), (3, leaf 15958), (7, leaf 15959), (15, leaf 15960), (31, leaf 15961)],
  branch [(0, leaf 15962), (1, leaf 15963), (2, leaf 15964), (3, leaf 15965), (7, leaf 15966), (15, leaf 15967), (31, leaf 15968)],
  branch [(0, leaf 15969), (1, leaf 15949), (2, leaf 15970), (3, leaf 15971)],
  branch [(0, leaf 15972), (1, leaf 14989), (3, leaf 15973), (7, leaf 15974), (15, leaf 15975), (31, leaf 15968), (32, leaf 15976)],
  branch [(0, leaf 15977), (1, leaf 15949), (3, leaf 15978), (7, leaf 15979), (15, leaf 15980), (31, leaf 15981)],
  branch [(0, leaf 15982), (1, leaf 15013), (2, leaf 15983), (3, leaf 15984), (7, leaf 15985), (15, leaf 15986), (31, leaf 15961)],
  branch [(0, leaf 15987), (1, leaf 15949), (2, leaf 15988), (3, leaf 15971)],
  branch [(0, leaf 15989), (1, leaf 15990), (3, leaf 15991), (7, leaf 15992), (15, leaf 15993), (31, leaf 15961), (128, leaf 15994)],
  branch [(0, leaf 14883), (1, leaf 15963), (3, leaf 15965), (7, leaf 15966), (15, leaf 15967), (31, leaf 15968)],
  branch [(0, leaf 15995), (1, leaf 14989), (3, leaf 15996), (7, leaf 15997), (15, leaf 15998), (31, leaf 15961), (128, leaf 15999)],
  branch [(0, leaf 16000), (2, leaf 16001), (3, leaf 15971), (128, leaf 16002)],
  branch [(0, leaf 16003), (128, branch [(0, leaf 16118), (1, leaf 16119), (3, leaf 16120)]), (129, branch [(0, leaf 16121), (1, leaf 15856), (3, leaf 16122)]), (130, leaf 16004), (132, leaf 16005), (136, leaf 16006), (144, branch [(0, leaf 15858), (1, leaf 16123)]), (145, leaf 15211), (160, branch [(0, leaf 16124), (1, leaf 16125), (3, leaf 16126)]), (161, branch [(0, leaf 16121), (1, leaf 15856), (3, leaf 16122)]), (176, branch [(0, leaf 15858), (1, leaf 16127)]), (192, branch [(0, leaf 16128), (1, leaf 16129), (3, leaf 16130)]), (193, branch [(0, leaf 16121), (1, leaf 15856), (3, leaf 16122)]), (208, branch [(0, leaf 15858), (1, leaf 16131)]), (224, branch [(0, leaf 16124), (1, leaf 16125), (3, leaf 16126)]), (225, branch [(0, leaf 16121), (1, leaf 15856), (3, leaf 16122)]), (240, branch [(0, leaf 15858), (1, leaf 16127)])],
  branch [(0, leaf 16007), (1, leaf 15990), (2, leaf 16008), (3, leaf 16009)],
  branch [(0, leaf 15962), (1, leaf 16010), (2, leaf 16011), (3, leaf 16012), (7, leaf 16013), (15, leaf 16014), (31, leaf 16015)],
  branch [(0, leaf 16016), (1, leaf 15990), (2, leaf 16017), (3, leaf 16018), (7, leaf 16019), (15, leaf 16020)],
  branch [(0, leaf 15969), (1, leaf 16021), (2, leaf 15970), (3, leaf 16009)],
  branch [(0, leaf 16022), (1, leaf 16010), (2, leaf 16011), (3, leaf 16012), (7, leaf 16013), (15, leaf 16014), (31, leaf 16015)],
  branch [(0, leaf 16023), (1, leaf 16024), (2, leaf 16017), (17, leaf 16025), (19, leaf 16018), (23, leaf 16019), (31, leaf 16020)],
  branch [(0, leaf 16026), (1, leaf 16027), (2, leaf 16028), (17, leaf 16029), (19, leaf 16030)],
  branch [(0, leaf 16031), (1, leaf 16021), (2, leaf 16032), (3, leaf 16009)],
  branch [(0, leaf 16033), (1, leaf 16010), (2, leaf 16017), (3, leaf 16018), (7, leaf 16019), (15, leaf 16034), (31, leaf 16035)],
  branch [(0, leaf 16036), (1, leaf 16010), (2, leaf 16028), (3, leaf 16037), (7, leaf 16038), (15, leaf 16039), (31, leaf 16040)],
  branch [(0, leaf 16041), (1, leaf 16021), (2, leaf 16042), (3, leaf 16043), (7, leaf 16044), (15, leaf 16045), (31, leaf 16015)],
  branch [(0, leaf 16046), (1, leaf 16027), (2, leaf 16028), (17, leaf 16029), (19, leaf 16047), (23, leaf 16048), (31, leaf 16049)],
  branch [(0, leaf 16050), (1, leaf 16021), (2, leaf 16051), (3, leaf 16043), (7, leaf 16044), (15, leaf 16020)],
  branch [(0, leaf 16052), (1, leaf 16053), (2, leaf 16054), (17, leaf 16055), (19, leaf 16030)],
  branch [(0, leaf 16056), (1, leaf 16021), (2, leaf 16057), (3, leaf 16030)],
  branch [(0, leaf 15989), (1, leaf 15990), (3, leaf 16009), (128, leaf 15994)],
  branch [(0, leaf 16058), (1, leaf 16059), (17, leaf 16060), (19, leaf 16009), (128, leaf 16061)],
  branch [(0, leaf 16062), (1, leaf 16010), (3, leaf 16012), (7, leaf 16013), (15, leaf 16014), (31, leaf 16015), (128, leaf 16063)],
  branch [(0, leaf 16064), (1, leaf 16024), (17, leaf 16025), (19, leaf 16018), (23, leaf 16019), (31, leaf 16020), (128, leaf 16065)],
  branch [(0, leaf 16066), (1, leaf 16027), (17, leaf 16029), (19, leaf 16030), (128, leaf 16067)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 5 8 (catalog8 i) (roots.getD (i - 3072) (leaf 0))

private theorem checked3072_3076 (i : Nat) (hl : 3072 ≤ i) (hh : i < 3076) :
    checkRoot i = true :=
  checkBlock_sound (start := 3072) (count := 4) (by decide +kernel) i hl hh
private theorem checked3076_3080 (i : Nat) (hl : 3076 ≤ i) (hh : i < 3080) :
    checkRoot i = true :=
  checkBlock_sound (start := 3076) (count := 4) (by decide +kernel) i hl hh
private theorem checked3072_3080 (i : Nat) (hl : 3072 ≤ i) (hh : i < 3080) :
    checkRoot i = true :=
  replay_split checked3072_3076 checked3076_3080 i hl hh
private theorem checked3080_3084 (i : Nat) (hl : 3080 ≤ i) (hh : i < 3084) :
    checkRoot i = true :=
  checkBlock_sound (start := 3080) (count := 4) (by decide +kernel) i hl hh
private theorem checked3084_3088 (i : Nat) (hl : 3084 ≤ i) (hh : i < 3088) :
    checkRoot i = true :=
  checkBlock_sound (start := 3084) (count := 4) (by decide +kernel) i hl hh
private theorem checked3080_3088 (i : Nat) (hl : 3080 ≤ i) (hh : i < 3088) :
    checkRoot i = true :=
  replay_split checked3080_3084 checked3084_3088 i hl hh
private theorem checked3072_3088 (i : Nat) (hl : 3072 ≤ i) (hh : i < 3088) :
    checkRoot i = true :=
  replay_split checked3072_3080 checked3080_3088 i hl hh
private theorem checked3088_3092 (i : Nat) (hl : 3088 ≤ i) (hh : i < 3092) :
    checkRoot i = true :=
  checkBlock_sound (start := 3088) (count := 4) (by decide +kernel) i hl hh
private theorem checked3092_3096 (i : Nat) (hl : 3092 ≤ i) (hh : i < 3096) :
    checkRoot i = true :=
  checkBlock_sound (start := 3092) (count := 4) (by decide +kernel) i hl hh
private theorem checked3088_3096 (i : Nat) (hl : 3088 ≤ i) (hh : i < 3096) :
    checkRoot i = true :=
  replay_split checked3088_3092 checked3092_3096 i hl hh
private theorem checked3096_3100 (i : Nat) (hl : 3096 ≤ i) (hh : i < 3100) :
    checkRoot i = true :=
  checkBlock_sound (start := 3096) (count := 4) (by decide +kernel) i hl hh
private theorem checked3100_3104 (i : Nat) (hl : 3100 ≤ i) (hh : i < 3104) :
    checkRoot i = true :=
  checkBlock_sound (start := 3100) (count := 4) (by decide +kernel) i hl hh
private theorem checked3096_3104 (i : Nat) (hl : 3096 ≤ i) (hh : i < 3104) :
    checkRoot i = true :=
  replay_split checked3096_3100 checked3100_3104 i hl hh
private theorem checked3088_3104 (i : Nat) (hl : 3088 ≤ i) (hh : i < 3104) :
    checkRoot i = true :=
  replay_split checked3088_3096 checked3096_3104 i hl hh
private theorem checked3072_3104 (i : Nat) (hl : 3072 ≤ i) (hh : i < 3104) :
    checkRoot i = true :=
  replay_split checked3072_3088 checked3088_3104 i hl hh
private theorem checked3104_3108 (i : Nat) (hl : 3104 ≤ i) (hh : i < 3108) :
    checkRoot i = true :=
  checkBlock_sound (start := 3104) (count := 4) (by decide +kernel) i hl hh
private theorem checked3108_3112 (i : Nat) (hl : 3108 ≤ i) (hh : i < 3112) :
    checkRoot i = true :=
  checkBlock_sound (start := 3108) (count := 4) (by decide +kernel) i hl hh
private theorem checked3104_3112 (i : Nat) (hl : 3104 ≤ i) (hh : i < 3112) :
    checkRoot i = true :=
  replay_split checked3104_3108 checked3108_3112 i hl hh
private theorem checked3112_3116 (i : Nat) (hl : 3112 ≤ i) (hh : i < 3116) :
    checkRoot i = true :=
  checkBlock_sound (start := 3112) (count := 4) (by decide +kernel) i hl hh
private theorem checked3116_3120 (i : Nat) (hl : 3116 ≤ i) (hh : i < 3120) :
    checkRoot i = true :=
  checkBlock_sound (start := 3116) (count := 4) (by decide +kernel) i hl hh
private theorem checked3112_3120 (i : Nat) (hl : 3112 ≤ i) (hh : i < 3120) :
    checkRoot i = true :=
  replay_split checked3112_3116 checked3116_3120 i hl hh
private theorem checked3104_3120 (i : Nat) (hl : 3104 ≤ i) (hh : i < 3120) :
    checkRoot i = true :=
  replay_split checked3104_3112 checked3112_3120 i hl hh
private theorem checked3120_3124 (i : Nat) (hl : 3120 ≤ i) (hh : i < 3124) :
    checkRoot i = true :=
  checkBlock_sound (start := 3120) (count := 4) (by decide +kernel) i hl hh
private theorem checked3124_3128 (i : Nat) (hl : 3124 ≤ i) (hh : i < 3128) :
    checkRoot i = true :=
  checkBlock_sound (start := 3124) (count := 4) (by decide +kernel) i hl hh
private theorem checked3120_3128 (i : Nat) (hl : 3120 ≤ i) (hh : i < 3128) :
    checkRoot i = true :=
  replay_split checked3120_3124 checked3124_3128 i hl hh
private theorem checked3128_3132 (i : Nat) (hl : 3128 ≤ i) (hh : i < 3132) :
    checkRoot i = true :=
  checkBlock_sound (start := 3128) (count := 4) (by decide +kernel) i hl hh
private theorem checked3132_3136 (i : Nat) (hl : 3132 ≤ i) (hh : i < 3136) :
    checkRoot i = true :=
  checkBlock_sound (start := 3132) (count := 4) (by decide +kernel) i hl hh
private theorem checked3128_3136 (i : Nat) (hl : 3128 ≤ i) (hh : i < 3136) :
    checkRoot i = true :=
  replay_split checked3128_3132 checked3132_3136 i hl hh
private theorem checked3120_3136 (i : Nat) (hl : 3120 ≤ i) (hh : i < 3136) :
    checkRoot i = true :=
  replay_split checked3120_3128 checked3128_3136 i hl hh
private theorem checked3104_3136 (i : Nat) (hl : 3104 ≤ i) (hh : i < 3136) :
    checkRoot i = true :=
  replay_split checked3104_3120 checked3120_3136 i hl hh
private theorem checked3072_3136 (i : Nat) (hl : 3072 ≤ i) (hh : i < 3136) :
    checkRoot i = true :=
  replay_split checked3072_3104 checked3104_3136 i hl hh
private theorem checked3136_3140 (i : Nat) (hl : 3136 ≤ i) (hh : i < 3140) :
    checkRoot i = true :=
  checkBlock_sound (start := 3136) (count := 4) (by decide +kernel) i hl hh
private theorem checked3140_3144 (i : Nat) (hl : 3140 ≤ i) (hh : i < 3144) :
    checkRoot i = true :=
  checkBlock_sound (start := 3140) (count := 4) (by decide +kernel) i hl hh
private theorem checked3136_3144 (i : Nat) (hl : 3136 ≤ i) (hh : i < 3144) :
    checkRoot i = true :=
  replay_split checked3136_3140 checked3140_3144 i hl hh
private theorem checked3144_3148 (i : Nat) (hl : 3144 ≤ i) (hh : i < 3148) :
    checkRoot i = true :=
  checkBlock_sound (start := 3144) (count := 4) (by decide +kernel) i hl hh
private theorem checked3148_3152 (i : Nat) (hl : 3148 ≤ i) (hh : i < 3152) :
    checkRoot i = true :=
  checkBlock_sound (start := 3148) (count := 4) (by decide +kernel) i hl hh
private theorem checked3144_3152 (i : Nat) (hl : 3144 ≤ i) (hh : i < 3152) :
    checkRoot i = true :=
  replay_split checked3144_3148 checked3148_3152 i hl hh
private theorem checked3136_3152 (i : Nat) (hl : 3136 ≤ i) (hh : i < 3152) :
    checkRoot i = true :=
  replay_split checked3136_3144 checked3144_3152 i hl hh
private theorem checked3152_3156 (i : Nat) (hl : 3152 ≤ i) (hh : i < 3156) :
    checkRoot i = true :=
  checkBlock_sound (start := 3152) (count := 4) (by decide +kernel) i hl hh
private theorem checked3156_3160 (i : Nat) (hl : 3156 ≤ i) (hh : i < 3160) :
    checkRoot i = true :=
  checkBlock_sound (start := 3156) (count := 4) (by decide +kernel) i hl hh
private theorem checked3152_3160 (i : Nat) (hl : 3152 ≤ i) (hh : i < 3160) :
    checkRoot i = true :=
  replay_split checked3152_3156 checked3156_3160 i hl hh
private theorem checked3160_3164 (i : Nat) (hl : 3160 ≤ i) (hh : i < 3164) :
    checkRoot i = true :=
  checkBlock_sound (start := 3160) (count := 4) (by decide +kernel) i hl hh
private theorem checked3164_3168 (i : Nat) (hl : 3164 ≤ i) (hh : i < 3168) :
    checkRoot i = true :=
  checkBlock_sound (start := 3164) (count := 4) (by decide +kernel) i hl hh
private theorem checked3160_3168 (i : Nat) (hl : 3160 ≤ i) (hh : i < 3168) :
    checkRoot i = true :=
  replay_split checked3160_3164 checked3164_3168 i hl hh
private theorem checked3152_3168 (i : Nat) (hl : 3152 ≤ i) (hh : i < 3168) :
    checkRoot i = true :=
  replay_split checked3152_3160 checked3160_3168 i hl hh
private theorem checked3136_3168 (i : Nat) (hl : 3136 ≤ i) (hh : i < 3168) :
    checkRoot i = true :=
  replay_split checked3136_3152 checked3152_3168 i hl hh
private theorem checked3168_3172 (i : Nat) (hl : 3168 ≤ i) (hh : i < 3172) :
    checkRoot i = true :=
  checkBlock_sound (start := 3168) (count := 4) (by decide +kernel) i hl hh
private theorem checked3172_3176 (i : Nat) (hl : 3172 ≤ i) (hh : i < 3176) :
    checkRoot i = true :=
  checkBlock_sound (start := 3172) (count := 4) (by decide +kernel) i hl hh
private theorem checked3168_3176 (i : Nat) (hl : 3168 ≤ i) (hh : i < 3176) :
    checkRoot i = true :=
  replay_split checked3168_3172 checked3172_3176 i hl hh
private theorem checked3176_3180 (i : Nat) (hl : 3176 ≤ i) (hh : i < 3180) :
    checkRoot i = true :=
  checkBlock_sound (start := 3176) (count := 4) (by decide +kernel) i hl hh
private theorem checked3180_3184 (i : Nat) (hl : 3180 ≤ i) (hh : i < 3184) :
    checkRoot i = true :=
  checkBlock_sound (start := 3180) (count := 4) (by decide +kernel) i hl hh
private theorem checked3176_3184 (i : Nat) (hl : 3176 ≤ i) (hh : i < 3184) :
    checkRoot i = true :=
  replay_split checked3176_3180 checked3180_3184 i hl hh
private theorem checked3168_3184 (i : Nat) (hl : 3168 ≤ i) (hh : i < 3184) :
    checkRoot i = true :=
  replay_split checked3168_3176 checked3176_3184 i hl hh
private theorem checked3184_3188 (i : Nat) (hl : 3184 ≤ i) (hh : i < 3188) :
    checkRoot i = true :=
  checkBlock_sound (start := 3184) (count := 4) (by decide +kernel) i hl hh
private theorem checked3188_3192 (i : Nat) (hl : 3188 ≤ i) (hh : i < 3192) :
    checkRoot i = true :=
  checkBlock_sound (start := 3188) (count := 4) (by decide +kernel) i hl hh
private theorem checked3184_3192 (i : Nat) (hl : 3184 ≤ i) (hh : i < 3192) :
    checkRoot i = true :=
  replay_split checked3184_3188 checked3188_3192 i hl hh
private theorem checked3192_3196 (i : Nat) (hl : 3192 ≤ i) (hh : i < 3196) :
    checkRoot i = true :=
  checkBlock_sound (start := 3192) (count := 4) (by decide +kernel) i hl hh
private theorem checked3196_3200 (i : Nat) (hl : 3196 ≤ i) (hh : i < 3200) :
    checkRoot i = true :=
  checkBlock_sound (start := 3196) (count := 4) (by decide +kernel) i hl hh
private theorem checked3192_3200 (i : Nat) (hl : 3192 ≤ i) (hh : i < 3200) :
    checkRoot i = true :=
  replay_split checked3192_3196 checked3196_3200 i hl hh
private theorem checked3184_3200 (i : Nat) (hl : 3184 ≤ i) (hh : i < 3200) :
    checkRoot i = true :=
  replay_split checked3184_3192 checked3192_3200 i hl hh
private theorem checked3168_3200 (i : Nat) (hl : 3168 ≤ i) (hh : i < 3200) :
    checkRoot i = true :=
  replay_split checked3168_3184 checked3184_3200 i hl hh
private theorem checked3136_3200 (i : Nat) (hl : 3136 ≤ i) (hh : i < 3200) :
    checkRoot i = true :=
  replay_split checked3136_3168 checked3168_3200 i hl hh
private theorem checked3072_3200 (i : Nat) (hl : 3072 ≤ i) (hh : i < 3200) :
    checkRoot i = true :=
  replay_split checked3072_3136 checked3136_3200 i hl hh

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 3072 ≤ i)
    (hh : i < 3200) : AllExtensions (HasWitness edges) 8 (catalog8 i) 5 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked3072_3200 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots3072
