/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Roots3200
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen
   digest: Check the extension trees for catalog roots starting at 3200. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots3200

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

open YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 5) := #[
  branch [(0, leaf 16068), (2, leaf 16069), (3, leaf 16009), (128, leaf 16070)],
  branch [(0, leaf 16071), (128, branch [(0, leaf 16132), (1, leaf 16133), (3, leaf 16134)]), (129, branch [(0, leaf 16135), (1, leaf 16136), (3, leaf 16137)]), (130, leaf 16072), (132, leaf 16073), (136, leaf 16074), (144, branch [(0, leaf 16138), (1, leaf 16139)]), (145, leaf 16075), (160, branch [(0, leaf 16140), (1, leaf 16141), (3, leaf 16134)]), (161, branch [(0, leaf 16135), (1, leaf 16136), (3, leaf 16137)]), (176, branch [(0, leaf 16138), (1, leaf 16142)]), (192, branch [(0, leaf 16143), (1, leaf 16144), (3, leaf 16134)]), (193, branch [(0, leaf 16135), (1, leaf 16136), (3, leaf 16137)]), (208, branch [(0, leaf 16138), (1, leaf 16145)]), (224, branch [(0, leaf 16140), (1, leaf 16141), (3, leaf 16134)]), (225, branch [(0, leaf 16135), (1, leaf 16136), (3, leaf 16137)]), (240, branch [(0, leaf 16138), (1, leaf 16142)])],
  branch [(0, leaf 16076), (1, leaf 16077), (2, leaf 16078), (3, leaf 16079)],
  branch [(0, leaf 16080), (1, leaf 16077), (2, leaf 16081), (3, leaf 16079)],
  branch [(0, leaf 15962), (1, leaf 16082), (2, leaf 15964), (3, leaf 16083)],
  branch [(0, leaf 16084), (1, leaf 16082), (2, leaf 16078), (3, leaf 16083)],
  branch [(0, leaf 15977), (1, leaf 16085), (3, leaf 16083)],
  branch [(0, leaf 16086), (1, leaf 16087), (2, leaf 16088), (3, leaf 16079)],
  branch [(0, leaf 16089), (1, leaf 16090), (3, leaf 16079), (128, leaf 16091)],
  branch [(0, leaf 14883), (1, leaf 16082), (3, leaf 16083)],
  branch [(0, leaf 16092), (1, leaf 16093), (3, leaf 16079), (5, leaf 16094), (128, leaf 16095)],
  branch [(0, leaf 16096), (128, branch [(0, leaf 16146), (1, leaf 16147), (3, leaf 16148)]), (129, branch [(0, leaf 16149), (1, leaf 16150), (3, leaf 16151)]), (130, leaf 16097), (132, leaf 16098), (136, leaf 16099), (144, branch [(0, leaf 16152), (1, leaf 16153)]), (145, leaf 16100), (160, branch [(0, leaf 16154), (1, leaf 16155), (3, leaf 16148)]), (161, branch [(0, leaf 16149), (1, leaf 16150), (3, leaf 16151)]), (176, branch [(0, leaf 16152), (1, leaf 16156)]), (192, branch [(0, leaf 16157), (1, leaf 16158), (3, leaf 16148)]), (193, branch [(0, leaf 16149), (1, leaf 16150), (3, leaf 16151)]), (208, branch [(0, leaf 16152), (1, leaf 16159)]), (224, branch [(0, leaf 16154), (1, leaf 16155), (3, leaf 16148)]), (225, branch [(0, leaf 16149), (1, leaf 16150), (3, leaf 16151)]), (240, branch [(0, leaf 16152), (1, leaf 16156)])],
  branch [(0, leaf 16101), (1, leaf 15990), (2, leaf 16081), (3, leaf 15197)],
  branch [(0, leaf 15962), (1, leaf 15963), (2, leaf 15964), (3, leaf 16102), (7, leaf 16103), (15, leaf 16104), (31, leaf 16105)],
  branch [(0, leaf 16016), (1, leaf 15990), (2, leaf 16106), (3, leaf 15197)],
  branch [(0, leaf 15969), (1, leaf 16107), (2, leaf 15970), (3, leaf 15197)],
  branch [(0, leaf 15989), (1, leaf 15990), (3, leaf 15197), (128, leaf 15994)],
  branch [(0, leaf 16108), (64, leaf 15199), (128, leaf 16109), (192, branch [(0, leaf 15905), (1, leaf 15906), (3, leaf 15907)]), (193, branch [(0, leaf 15908), (1, leaf 15909), (3, leaf 15910)]), (194, leaf 15201), (195, leaf 15197), (196, leaf 15202), (197, leaf 15203), (200, leaf 15204), (201, leaf 15205), (208, branch [(0, leaf 15858), (1, leaf 15911)]), (209, leaf 15206), (224, branch [(0, leaf 15912), (1, leaf 15913), (3, leaf 15907)]), (225, branch [(0, leaf 15908), (1, leaf 15909), (3, leaf 15910)]), (240, branch [(0, leaf 15858), (1, leaf 15911)])],
  branch [(0, leaf 16110), (2, leaf 16111), (3, leaf 15197), (64, leaf 16112), (128, leaf 16113)],
  branch [(0, leaf 15207), (128, branch [(0, leaf 15914), (1, leaf 15915), (3, leaf 15916)]), (129, branch [(0, leaf 15908), (1, leaf 15909), (3, leaf 15910)]), (130, leaf 15208), (132, leaf 15209), (136, leaf 15210), (144, branch [(0, leaf 15858), (1, leaf 15917)]), (145, leaf 15211), (160, branch [(0, leaf 15912), (1, leaf 15913), (3, leaf 15916)]), (161, branch [(0, leaf 15908), (1, leaf 15909), (3, leaf 15910)]), (176, branch [(0, leaf 15858), (1, leaf 15918)]), (192, branch [(0, leaf 15905), (1, leaf 15906), (3, leaf 15916)]), (193, branch [(0, leaf 15908), (1, leaf 15909), (3, leaf 15910)]), (208, branch [(0, leaf 15858), (1, leaf 15919)]), (224, branch [(0, leaf 15912), (1, leaf 15913), (3, leaf 15916)]), (225, branch [(0, leaf 15908), (1, leaf 15909), (3, leaf 15910)]), (240, branch [(0, leaf 15858), (1, leaf 15918)])],
  branch [(0, leaf 15215), (1, leaf 16114), (3, leaf 16115)],
  branch [(0, leaf 16116), (1, leaf 16117), (3, leaf 16009), (32, leaf 16118), (128, leaf 16119)],
  branch [(0, leaf 16120), (1, leaf 15228), (17, leaf 15229), (19, leaf 16009), (64, leaf 15230), (128, leaf 15231)],
  branch [(0, leaf 16121), (1, leaf 16122), (2, leaf 16123), (3, leaf 16124), (7, leaf 16125), (15, leaf 16126)],
  branch [(0, leaf 16127), (1, leaf 16128), (2, leaf 16129), (3, leaf 16130), (6, leaf 16131), (7, leaf 16132), (17, leaf 16133), (19, leaf 16134), (22, leaf 16135), (23, leaf 16136), (31, leaf 16137), (39, leaf 16138), (49, leaf 16139), (51, leaf 16140), (54, leaf 16141), (55, leaf 16142), (63, leaf 16143), (127, leaf 16144), (177, branch [(0, leaf 16160), (1, leaf 16161)]), (179, branch [(0, leaf 16162), (1, leaf 16163)]), (181, branch [(0, leaf 16160), (1, leaf 16164)]), (183, branch [(0, leaf 16165), (1, leaf 15564), (2, leaf 16166)]), (241, branch [(0, leaf 16160), (1, leaf 16161)]), (243, branch [(0, leaf 16162), (1, leaf 16163)]), (245, branch [(0, leaf 16160), (1, leaf 16164)]), (247, branch [(0, leaf 16165), (1, leaf 15564), (2, leaf 16166)]), (249, leaf 16145), (251, leaf 16146), (255, leaf 16147)],
  branch [(0, leaf 16148), (1, leaf 16149), (2, leaf 16150), (3, leaf 16151), (6, leaf 16152), (7, leaf 16153), (15, leaf 16154), (31, leaf 16137), (57, leaf 16155), (59, leaf 16156), (62, leaf 16157), (63, leaf 16143), (127, leaf 16144), (255, leaf 16147)],
  branch [(0, leaf 16158), (1, leaf 16159), (2, leaf 16160), (3, leaf 16161), (7, leaf 16162), (15, leaf 16126)],
  branch [(0, leaf 13472), (1, leaf 16163), (2, leaf 13430), (3, leaf 16164), (7, leaf 16165), (15, leaf 16166)],
  branch [(0, leaf 16167), (1, leaf 16168), (17, leaf 16169), (19, leaf 16170), (23, leaf 16171), (31, leaf 16126), (128, leaf 16172)],
  branch [(0, leaf 13601), (1, leaf 16159), (3, leaf 16173), (7, leaf 16174), (15, leaf 16126), (128, leaf 13603)],
  branch [(0, leaf 16175), (1, leaf 16176), (2, leaf 14150), (3, leaf 16177)],
  branch [(0, leaf 16178), (1, leaf 16179), (2, leaf 16180), (3, leaf 16177)],
  branch [(0, leaf 16181), (1, leaf 16182), (2, leaf 16183), (17, leaf 16184), (19, leaf 16185), (23, leaf 16186), (31, leaf 16187)],
  branch [(0, leaf 16188), (1, leaf 16189), (2, leaf 16190), (17, leaf 16191), (19, leaf 14158), (23, leaf 16192)],
  branch [(0, leaf 16193), (1, leaf 16194), (2, leaf 16195), (17, leaf 16196), (19, leaf 16177)],
  branch [(0, leaf 13653), (1, leaf 16179), (2, leaf 16183), (3, leaf 16185), (7, leaf 16186), (15, leaf 16187)],
  branch [(0, leaf 16197), (1, leaf 16198), (2, leaf 16195), (3, leaf 16177)],
  branch [(0, leaf 16199), (1, leaf 16200), (2, leaf 16201), (3, leaf 16177)],
  branch [(0, leaf 16202), (1, leaf 16203), (17, leaf 16204), (19, leaf 16177), (128, leaf 16205)],
  branch [(0, leaf 16206), (1, leaf 16179), (3, leaf 16177), (128, leaf 16207)],
  branch [(0, leaf 16208), (1, leaf 16209), (2, leaf 16210), (3, leaf 16211)],
  branch [(0, leaf 16181), (1, leaf 16212), (2, leaf 16213), (17, leaf 16214), (19, leaf 16185), (23, leaf 16215), (31, leaf 16216)],
  branch [(0, leaf 16188), (1, leaf 16217), (2, leaf 16218), (17, leaf 16219), (19, leaf 16220)],
  branch [(0, leaf 16202), (1, leaf 16203), (17, leaf 16204), (19, leaf 16211), (128, leaf 16205)],
  branch [(0, leaf 16221), (64, leaf 16222), (128, leaf 16223), (192, branch [(0, leaf 16167), (1, leaf 16168), (3, leaf 16169)]), (193, branch [(0, leaf 16170), (1, leaf 16171), (3, leaf 16172)]), (194, leaf 16224), (195, leaf 16211), (196, leaf 16225), (197, leaf 16226), (200, leaf 16227), (201, leaf 15934), (208, branch [(0, leaf 15777), (1, leaf 14912)]), (209, leaf 16228), (224, branch [(0, leaf 16173), (1, leaf 16174), (3, leaf 16169)]), (225, branch [(0, leaf 16170), (1, leaf 16171), (3, leaf 16172)]), (240, branch [(0, leaf 15777), (1, leaf 14912)])],
  branch [(0, leaf 16229), (1, leaf 16230), (3, leaf 16231)],
  branch [(0, leaf 16232), (32, leaf 16233), (128, leaf 16234), (160, branch [(0, leaf 16175), (1, leaf 16176), (3, leaf 16177)]), (161, branch [(0, leaf 16178), (1, leaf 16179), (3, leaf 16180)]), (162, leaf 16235), (163, leaf 16231), (164, leaf 16236), (165, leaf 16237), (168, leaf 16238), (169, leaf 16239), (176, branch [(0, leaf 15858), (1, leaf 16181)]), (177, leaf 16240), (224, branch [(0, leaf 16175), (1, leaf 16176), (3, leaf 16177)]), (225, branch [(0, leaf 16178), (1, leaf 16179), (3, leaf 16180)]), (240, branch [(0, leaf 15858), (1, leaf 16181)])],
  branch [(0, leaf 16241), (1, leaf 16242), (3, leaf 16231)],
  branch [(0, leaf 16243), (1, leaf 16244), (2, leaf 16245), (3, leaf 16246), (7, leaf 16247), (15, leaf 16248), (31, leaf 16249)],
  branch [(0, leaf 16250), (1, leaf 16251), (2, leaf 16252), (3, leaf 16253), (7, leaf 16254), (15, leaf 16255), (31, leaf 16256)],
  branch [(0, leaf 16257), (1, leaf 16258), (2, leaf 16245), (3, leaf 16259), (7, leaf 16260), (15, leaf 16261), (31, leaf 16249)],
  branch [(0, leaf 16262), (1, leaf 16263), (2, leaf 16264), (3, leaf 16265), (7, leaf 16266), (15, leaf 16267)],
  branch [(0, leaf 16262), (1, leaf 16268), (2, leaf 16269), (3, leaf 16270), (5, leaf 16271), (6, leaf 16272), (7, leaf 16273), (11, leaf 16274), (15, leaf 16275), (31, leaf 16276), (63, leaf 16277), (127, leaf 16278), (255, branch [(0, leaf 16182), (1, leaf 16183), (3, leaf 16184), (7, leaf 16185)])],
  branch [(0, leaf 16279), (1, leaf 16251), (2, leaf 16245), (3, leaf 16259), (7, leaf 16260), (15, leaf 16280)],
  branch [(0, leaf 16243), (1, leaf 16244), (2, leaf 16245), (3, leaf 16246), (7, leaf 16281), (15, leaf 16282)],
  branch [(0, leaf 16283), (1, leaf 16263), (2, leaf 16284), (3, leaf 16285), (7, leaf 16286), (15, leaf 16287)],
  branch [(0, leaf 16288), (1, leaf 16258), (2, leaf 16289), (3, leaf 16290), (7, leaf 16254), (15, leaf 16291), (31, leaf 16249)],
  branch [(0, leaf 16292), (1, leaf 16251), (2, leaf 16252), (3, leaf 16253), (7, leaf 16293), (15, leaf 16267)],
  branch [(0, leaf 16294), (1, leaf 16295), (2, leaf 16245), (3, leaf 16259), (7, leaf 16296)],
  branch [(0, leaf 16262), (1, leaf 16263), (2, leaf 16264), (3, leaf 16265), (7, leaf 16266), (15, leaf 16267)],
  branch [(0, leaf 16250), (1, leaf 16251), (2, leaf 16252), (3, leaf 16253), (7, leaf 16254), (15, leaf 16280)],
  branch [(0, leaf 16257), (1, leaf 16258), (2, leaf 16245), (3, leaf 16259), (7, leaf 16297), (15, leaf 16298)],
  branch [(0, leaf 16262), (1, leaf 16263), (2, leaf 16264), (3, leaf 16265), (7, leaf 16266), (15, leaf 16267)],
  branch [(0, leaf 16279), (1, leaf 16251), (2, leaf 16245), (3, leaf 16259), (7, leaf 16286), (15, leaf 16299)],
  branch [(0, leaf 16300), (1, leaf 16295), (2, leaf 16301), (3, leaf 16302), (7, leaf 16296)],
  branch [(0, leaf 16303), (1, leaf 16251), (2, leaf 16252), (3, leaf 16253), (7, leaf 16293), (15, leaf 16267)],
  branch [(0, leaf 16288), (1, leaf 16258), (2, leaf 16289), (3, leaf 16290), (7, leaf 16304), (15, leaf 16298)],
  branch [(0, leaf 16292), (1, leaf 16251), (2, leaf 16252), (3, leaf 16253), (7, leaf 16293), (15, leaf 16267)],
  branch [(0, leaf 16294), (1, leaf 16295), (2, leaf 16245), (3, leaf 16259), (7, leaf 16296)],
  branch [(0, leaf 16262), (1, leaf 16263), (2, leaf 16264), (3, leaf 16265), (7, leaf 16266), (15, leaf 16267)],
  branch [(0, leaf 16305), (1, leaf 16306), (3, leaf 16307), (7, leaf 16296), (128, leaf 16308)],
  branch [(0, leaf 16309), (1, leaf 16295), (3, leaf 16302), (7, leaf 16296), (128, leaf 16310)],
  branch [(0, leaf 16311), (1, leaf 16251), (3, leaf 16253), (7, leaf 16293), (15, leaf 16267), (128, leaf 16312)],
  branch [(0, leaf 16313), (128, branch [(0, leaf 16186), (1, leaf 16187), (3, leaf 16188), (7, leaf 16189)]), (129, branch [(0, leaf 16190), (1, leaf 16191), (3, leaf 16192), (7, leaf 16193)]), (130, branch [(0, leaf 16194), (1, leaf 16195), (3, leaf 16196), (7, leaf 16197)]), (131, branch [(0, leaf 16198), (1, leaf 16191), (3, leaf 16199), (7, leaf 16193)]), (132, leaf 16314), (136, leaf 16315), (144, branch [(0, leaf 16200), (1, leaf 16201)]), (145, leaf 16316), (146, leaf 16317), (160, branch [(0, leaf 16202), (1, leaf 16203)]), (161, leaf 16318), (162, leaf 16319), (176, branch [(0, leaf 16200), (1, leaf 16204)]), (192, branch [(0, leaf 16205), (1, leaf 16206), (3, leaf 16207), (7, leaf 16208)]), (193, branch [(0, leaf 16190), (1, leaf 16191), (3, leaf 16192), (7, leaf 16193)]), (194, branch [(0, leaf 16194), (1, leaf 16195), (3, leaf 16196), (7, leaf 16197)]), (195, branch [(0, leaf 16198), (1, leaf 16191), (3, leaf 16199), (7, leaf 16193)]), (208, branch [(0, leaf 16200), (1, leaf 16209)]), (224, branch [(0, leaf 16202), (1, leaf 16210)]), (240, branch [(0, leaf 16200), (1, leaf 16204)])],
  branch [(0, leaf 16320), (1, leaf 16321), (2, leaf 16322), (3, leaf 16323), (7, leaf 16324), (15, leaf 16325), (31, leaf 16326)],
  branch [(0, leaf 16327), (1, leaf 16328), (2, leaf 16329), (3, leaf 16330), (7, leaf 16331), (15, leaf 16332)],
  branch [(0, leaf 16333), (1, leaf 16334), (2, leaf 16335), (3, leaf 16336), (7, leaf 16337), (15, leaf 16338), (31, leaf 16326)],
  branch [(0, leaf 16339), (1, leaf 16340), (2, leaf 16341), (3, leaf 16342), (7, leaf 16343)],
  branch [(0, leaf 16344), (1, leaf 16345), (2, leaf 16346), (3, leaf 16347), (7, leaf 16348), (15, leaf 16332)],
  branch [(0, leaf 16349), (1, leaf 16350), (2, leaf 16335), (3, leaf 16351), (7, leaf 16343)],
  branch [(0, leaf 16320), (1, leaf 16321), (2, leaf 16322), (3, leaf 16323), (7, leaf 16352), (15, leaf 16353)],
  branch [(0, leaf 16354), (1, leaf 16345), (3, leaf 16347), (7, leaf 16348), (15, leaf 16332), (64, leaf 16355)],
  branch [(0, leaf 16356), (1, leaf 16340), (2, leaf 16335), (3, leaf 16351), (7, leaf 16343)],
  branch [(0, leaf 16357), (1, leaf 16328), (3, leaf 16358), (7, leaf 16331), (15, leaf 16332), (64, leaf 16359)],
  branch [(0, leaf 16360), (1, leaf 16345), (2, leaf 16335), (3, leaf 16351), (7, leaf 16361), (15, leaf 16362)],
  branch [(0, leaf 16333), (1, leaf 16334), (2, leaf 16335), (3, leaf 16336), (7, leaf 16363), (15, leaf 16364)],
  branch [(0, leaf 16365), (1, leaf 16350), (3, leaf 16366), (7, leaf 16343), (128, leaf 16367)],
  branch [(0, leaf 16368), (1, leaf 16340), (3, leaf 16342), (7, leaf 16343), (128, leaf 16369)],
  branch [(0, leaf 16370), (1, leaf 16345), (3, leaf 16347), (7, leaf 16348), (15, leaf 16332), (64, leaf 16355), (128, leaf 16371)],
  branch [(0, leaf 16372), (1, leaf 16351), (5, leaf 16343), (128, leaf 16373)],
  branch [(0, leaf 16374), (128, branch [(0, leaf 16211), (1, leaf 16212), (3, leaf 16213), (7, leaf 16214)]), (129, branch [(0, leaf 16215), (1, leaf 16216), (3, leaf 16217), (7, leaf 16218)]), (130, branch [(0, leaf 16219), (1, leaf 16220), (3, leaf 16221), (7, leaf 16222)]), (131, branch [(0, leaf 16223), (1, leaf 16216), (3, leaf 16224), (7, leaf 16218)]), (132, leaf 16375), (136, leaf 16376), (144, branch [(0, leaf 16225), (1, leaf 16226)]), (145, leaf 16377), (146, leaf 16378), (160, branch [(0, leaf 16227), (1, leaf 16228)]), (161, leaf 16379), (162, leaf 16380), (176, branch [(0, leaf 16225), (1, leaf 16229)]), (192, branch [(0, leaf 16230), (1, leaf 16231), (3, leaf 16232), (7, leaf 16233)]), (193, branch [(0, leaf 16215), (1, leaf 16216), (3, leaf 16217), (7, leaf 16218)]), (194, branch [(0, leaf 16219), (1, leaf 16220), (3, leaf 16221), (7, leaf 16222)]), (195, branch [(0, leaf 16223), (1, leaf 16216), (3, leaf 16224), (7, leaf 16218)]), (208, branch [(0, leaf 16225), (1, leaf 16234)]), (224, branch [(0, leaf 16227), (1, leaf 16235)]), (240, branch [(0, leaf 16225), (1, leaf 16229)])],
  branch [(0, leaf 16381), (1, leaf 16382), (2, leaf 16383), (3, leaf 16384), (7, leaf 16385), (15, leaf 16386)],
  branch [(0, leaf 16387), (1, leaf 16388), (2, leaf 16389), (3, leaf 16390), (7, leaf 16391), (15, leaf 16386)],
  branch [(0, leaf 16392), (1, leaf 16382), (2, leaf 16383), (3, leaf 16384), (7, leaf 16385), (15, leaf 16386)],
  branch [(0, leaf 16393), (1, leaf 16394), (2, leaf 16395), (3, leaf 16396), (5, leaf 16397), (6, leaf 16398), (7, leaf 16399), (13, leaf 16400), (14, leaf 16401), (15, leaf 16402), (27, leaf 16403), (31, leaf 16404), (63, leaf 16405), (127, leaf 16406), (135, leaf 16407), (255, leaf 16408)],
  branch [(0, leaf 16409), (1, leaf 16388), (2, leaf 16389), (3, leaf 16390), (7, leaf 16410), (15, leaf 16386)],
  branch [(0, leaf 16411), (1, leaf 16388), (2, leaf 16412), (3, leaf 16390), (7, leaf 16413), (15, leaf 16386)],
  branch [(0, leaf 16414), (1, leaf 16415), (2, leaf 16416), (3, leaf 16417), (5, leaf 16418), (6, leaf 16419), (7, leaf 16420), (15, leaf 16402), (29, leaf 16421), (30, leaf 16422), (31, leaf 16404), (63, leaf 16405), (123, leaf 16423), (127, leaf 16406), (255, leaf 16408)],
  branch [(0, leaf 16424), (1, leaf 16382), (2, leaf 16383), (3, leaf 16384), (7, leaf 16410), (15, leaf 16386)],
  branch [(0, leaf 16425), (1, leaf 16426), (5, leaf 16427), (17, leaf 16428), (18, leaf 16429), (19, leaf 16430), (22, leaf 16431), (23, leaf 16432), (31, leaf 16433), (47, leaf 16434), (63, leaf 16435), (81, leaf 16436), (83, leaf 16437), (87, leaf 16438), (127, leaf 16406), (209, branch [(0, leaf 16236), (1, leaf 16237)]), (211, branch [(0, leaf 16238), (1, leaf 16239)]), (213, branch [(0, leaf 16236), (1, leaf 16240)]), (214, leaf 16439), (215, branch [(0, leaf 16241), (1, leaf 16242), (2, leaf 16243)]), (229, leaf 16440), (241, branch [(0, leaf 16236), (1, leaf 16237)]), (243, branch [(0, leaf 16238), (1, leaf 16239)]), (245, branch [(0, leaf 16236), (1, leaf 16240)]), (247, branch [(0, leaf 16241), (1, leaf 16242), (2, leaf 16243)]), (249, leaf 16441), (251, leaf 16442), (255, leaf 16408)],
  branch [(0, leaf 16443), (1, leaf 16444), (2, leaf 16412), (17, leaf 16445), (19, leaf 16446), (23, leaf 16413), (31, leaf 16386)],
  branch [(0, leaf 16447), (1, leaf 16388), (3, leaf 16390), (7, leaf 16448), (15, leaf 16386), (128, leaf 16449)],
  branch [(0, leaf 16450), (1, leaf 16382), (3, leaf 16384), (7, leaf 16385), (15, leaf 16386), (128, leaf 16451)],
  branch [(0, leaf 16431), (1, leaf 16444), (17, leaf 16445), (19, leaf 16446), (23, leaf 16413), (31, leaf 16386), (128, leaf 16452)],
  branch [(0, leaf 16453), (1, leaf 16454), (2, leaf 16455), (3, leaf 16456), (7, leaf 16457)],
  branch [(0, leaf 16458), (1, leaf 16459), (2, leaf 16460), (3, leaf 16461), (7, leaf 16457)],
  branch [(0, leaf 16462), (1, leaf 16463), (2, leaf 16455), (3, leaf 16464), (7, leaf 16457)],
  branch [(0, leaf 16465), (1, leaf 16459), (2, leaf 16466), (3, leaf 16461), (7, leaf 16467), (15, leaf 16468)],
  branch [(0, leaf 16469), (1, leaf 16470), (2, leaf 16466), (17, leaf 16471), (19, leaf 16472), (23, leaf 16467), (31, leaf 16468)],
  branch [(0, leaf 16473), (1, leaf 16474), (4, leaf 16475), (17, leaf 16476), (19, leaf 16477)],
  branch [(0, leaf 16478), (1, leaf 16454), (3, leaf 16456), (4, leaf 16479), (7, leaf 16457)],
  branch [(0, leaf 16480), (1, leaf 16463), (2, leaf 16466), (3, leaf 16464), (7, leaf 16481), (15, leaf 16482)],
  branch [(0, leaf 16453), (1, leaf 16454), (2, leaf 16455), (3, leaf 16456), (7, leaf 16457)],
  branch [(0, leaf 16483), (1, leaf 16484), (2, leaf 16485), (17, leaf 16486), (81, leaf 16487), (209, branch [(0, leaf 16244), (1, leaf 16245)]), (211, branch [(0, leaf 16244), (1, leaf 16246)]), (213, leaf 16488), (215, leaf 16489), (217, leaf 16490), (219, leaf 16491), (223, leaf 16468), (241, branch [(0, leaf 16244), (1, leaf 16245)]), (243, branch [(0, leaf 16244), (1, leaf 16246)])],
  branch [(0, leaf 16492), (1, leaf 16459), (3, leaf 16461), (7, leaf 16457), (128, leaf 16493)],
  branch [(0, leaf 16494), (1, leaf 16495), (17, leaf 16496), (19, leaf 16477), (128, leaf 16497)],
  branch [(0, leaf 16498), (1, leaf 16463), (3, leaf 16464), (7, leaf 16457), (128, leaf 16499)],
  branch [(0, leaf 16500), (1, leaf 16470), (17, leaf 16471), (19, leaf 16472), (23, leaf 16467), (31, leaf 16468), (128, leaf 16501)],
  branch [(0, leaf 16502), (128, branch [(0, leaf 16247), (1, leaf 16248), (3, leaf 16249), (7, leaf 16250)]), (129, branch [(0, leaf 16251), (1, leaf 16252), (3, leaf 16253), (7, leaf 16254)]), (130, branch [(0, leaf 16255), (1, leaf 16256), (3, leaf 16257), (7, leaf 16258)]), (131, branch [(0, leaf 16259), (1, leaf 16252), (3, leaf 16253), (7, leaf 16254)]), (132, leaf 16503), (136, leaf 16504), (144, branch [(0, leaf 16260), (1, leaf 16261)]), (145, leaf 16505), (146, leaf 16506), (160, branch [(0, leaf 16262), (1, leaf 16263)]), (161, leaf 16507), (162, leaf 16508), (176, branch [(0, leaf 16260), (1, leaf 16264)]), (192, branch [(0, leaf 16265), (1, leaf 16266), (3, leaf 16267), (7, leaf 16268)]), (193, branch [(0, leaf 16251), (1, leaf 16252), (3, leaf 16253), (7, leaf 16254)]), (194, branch [(0, leaf 16255), (1, leaf 16256), (3, leaf 16257), (7, leaf 16258)]), (195, branch [(0, leaf 16259), (1, leaf 16252), (3, leaf 16253), (7, leaf 16254)]), (208, branch [(0, leaf 16260), (1, leaf 16269)]), (224, branch [(0, leaf 16262), (1, leaf 16270)]), (240, branch [(0, leaf 16260), (1, leaf 16264)])],
  branch [(0, leaf 16509), (1, leaf 16510), (2, leaf 16511), (3, leaf 16512), (7, leaf 16513), (15, leaf 16514), (16, leaf 16515), (17, leaf 16516), (18, leaf 16517), (31, leaf 16518), (48, leaf 16519), (49, leaf 16520), (50, leaf 16521), (63, leaf 16522), (112, leaf 16523), (113, leaf 16524), (114, leaf 16525), (127, leaf 16526), (240, leaf 16527), (241, leaf 16528), (255, branch [(0, leaf 16271), (1, leaf 16272), (3, leaf 16273)])],
  branch [(0, leaf 16529), (1, leaf 16530), (2, leaf 16531), (3, leaf 16532), (7, leaf 16533), (15, leaf 16534)],
  branch [(0, leaf 16535), (1, leaf 16536), (3, leaf 16537), (7, leaf 16538), (15, leaf 16539), (16, leaf 16540), (29, leaf 16541), (31, leaf 16542), (48, leaf 16543), (63, leaf 16544), (112, leaf 16545), (127, leaf 16546), (240, leaf 16547), (255, leaf 16548)],
  branch [(0, leaf 16545), (1, leaf 16530), (3, leaf 16549), (7, leaf 16550), (15, leaf 16534), (128, leaf 16547)],
  branch [(0, leaf 16551), (1, leaf 16552), (2, leaf 16553), (3, leaf 16554), (7, leaf 16555)],
  branch [(0, leaf 16556), (1, leaf 16557), (2, leaf 16558), (3, leaf 16559), (7, leaf 16555)],
  branch [(0, leaf 16560), (1, leaf 16552), (2, leaf 16553), (3, leaf 16554), (7, leaf 16561), (15, leaf 16562)],
  branch [(0, leaf 16563), (1, leaf 16552), (2, leaf 16564), (3, leaf 16554), (7, leaf 16555)],
  branch [(0, leaf 16565), (1, leaf 16552), (3, leaf 16554), (7, leaf 16555), (128, leaf 16566)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 5 8 (catalog8 i) (roots.getD (i - 3200) (leaf 0))

private theorem checked3200_3204 (i : Nat) (hl : 3200 ≤ i) (hh : i < 3204) :
    checkRoot i = true :=
  checkBlock_sound (start := 3200) (count := 4) (by decide +kernel) i hl hh
private theorem checked3204_3208 (i : Nat) (hl : 3204 ≤ i) (hh : i < 3208) :
    checkRoot i = true :=
  checkBlock_sound (start := 3204) (count := 4) (by decide +kernel) i hl hh
private theorem checked3200_3208 (i : Nat) (hl : 3200 ≤ i) (hh : i < 3208) :
    checkRoot i = true :=
  replay_split checked3200_3204 checked3204_3208 i hl hh
private theorem checked3208_3212 (i : Nat) (hl : 3208 ≤ i) (hh : i < 3212) :
    checkRoot i = true :=
  checkBlock_sound (start := 3208) (count := 4) (by decide +kernel) i hl hh
private theorem checked3212_3216 (i : Nat) (hl : 3212 ≤ i) (hh : i < 3216) :
    checkRoot i = true :=
  checkBlock_sound (start := 3212) (count := 4) (by decide +kernel) i hl hh
private theorem checked3208_3216 (i : Nat) (hl : 3208 ≤ i) (hh : i < 3216) :
    checkRoot i = true :=
  replay_split checked3208_3212 checked3212_3216 i hl hh
private theorem checked3200_3216 (i : Nat) (hl : 3200 ≤ i) (hh : i < 3216) :
    checkRoot i = true :=
  replay_split checked3200_3208 checked3208_3216 i hl hh
private theorem checked3216_3220 (i : Nat) (hl : 3216 ≤ i) (hh : i < 3220) :
    checkRoot i = true :=
  checkBlock_sound (start := 3216) (count := 4) (by decide +kernel) i hl hh
private theorem checked3220_3224 (i : Nat) (hl : 3220 ≤ i) (hh : i < 3224) :
    checkRoot i = true :=
  checkBlock_sound (start := 3220) (count := 4) (by decide +kernel) i hl hh
private theorem checked3216_3224 (i : Nat) (hl : 3216 ≤ i) (hh : i < 3224) :
    checkRoot i = true :=
  replay_split checked3216_3220 checked3220_3224 i hl hh
private theorem checked3224_3228 (i : Nat) (hl : 3224 ≤ i) (hh : i < 3228) :
    checkRoot i = true :=
  checkBlock_sound (start := 3224) (count := 4) (by decide +kernel) i hl hh
private theorem checked3228_3232 (i : Nat) (hl : 3228 ≤ i) (hh : i < 3232) :
    checkRoot i = true :=
  checkBlock_sound (start := 3228) (count := 4) (by decide +kernel) i hl hh
private theorem checked3224_3232 (i : Nat) (hl : 3224 ≤ i) (hh : i < 3232) :
    checkRoot i = true :=
  replay_split checked3224_3228 checked3228_3232 i hl hh
private theorem checked3216_3232 (i : Nat) (hl : 3216 ≤ i) (hh : i < 3232) :
    checkRoot i = true :=
  replay_split checked3216_3224 checked3224_3232 i hl hh
private theorem checked3200_3232 (i : Nat) (hl : 3200 ≤ i) (hh : i < 3232) :
    checkRoot i = true :=
  replay_split checked3200_3216 checked3216_3232 i hl hh
private theorem checked3232_3236 (i : Nat) (hl : 3232 ≤ i) (hh : i < 3236) :
    checkRoot i = true :=
  checkBlock_sound (start := 3232) (count := 4) (by decide +kernel) i hl hh
private theorem checked3236_3240 (i : Nat) (hl : 3236 ≤ i) (hh : i < 3240) :
    checkRoot i = true :=
  checkBlock_sound (start := 3236) (count := 4) (by decide +kernel) i hl hh
private theorem checked3232_3240 (i : Nat) (hl : 3232 ≤ i) (hh : i < 3240) :
    checkRoot i = true :=
  replay_split checked3232_3236 checked3236_3240 i hl hh
private theorem checked3240_3244 (i : Nat) (hl : 3240 ≤ i) (hh : i < 3244) :
    checkRoot i = true :=
  checkBlock_sound (start := 3240) (count := 4) (by decide +kernel) i hl hh
private theorem checked3244_3248 (i : Nat) (hl : 3244 ≤ i) (hh : i < 3248) :
    checkRoot i = true :=
  checkBlock_sound (start := 3244) (count := 4) (by decide +kernel) i hl hh
private theorem checked3240_3248 (i : Nat) (hl : 3240 ≤ i) (hh : i < 3248) :
    checkRoot i = true :=
  replay_split checked3240_3244 checked3244_3248 i hl hh
private theorem checked3232_3248 (i : Nat) (hl : 3232 ≤ i) (hh : i < 3248) :
    checkRoot i = true :=
  replay_split checked3232_3240 checked3240_3248 i hl hh
private theorem checked3248_3252 (i : Nat) (hl : 3248 ≤ i) (hh : i < 3252) :
    checkRoot i = true :=
  checkBlock_sound (start := 3248) (count := 4) (by decide +kernel) i hl hh
private theorem checked3252_3256 (i : Nat) (hl : 3252 ≤ i) (hh : i < 3256) :
    checkRoot i = true :=
  checkBlock_sound (start := 3252) (count := 4) (by decide +kernel) i hl hh
private theorem checked3248_3256 (i : Nat) (hl : 3248 ≤ i) (hh : i < 3256) :
    checkRoot i = true :=
  replay_split checked3248_3252 checked3252_3256 i hl hh
private theorem checked3256_3260 (i : Nat) (hl : 3256 ≤ i) (hh : i < 3260) :
    checkRoot i = true :=
  checkBlock_sound (start := 3256) (count := 4) (by decide +kernel) i hl hh
private theorem checked3260_3264 (i : Nat) (hl : 3260 ≤ i) (hh : i < 3264) :
    checkRoot i = true :=
  checkBlock_sound (start := 3260) (count := 4) (by decide +kernel) i hl hh
private theorem checked3256_3264 (i : Nat) (hl : 3256 ≤ i) (hh : i < 3264) :
    checkRoot i = true :=
  replay_split checked3256_3260 checked3260_3264 i hl hh
private theorem checked3248_3264 (i : Nat) (hl : 3248 ≤ i) (hh : i < 3264) :
    checkRoot i = true :=
  replay_split checked3248_3256 checked3256_3264 i hl hh
private theorem checked3232_3264 (i : Nat) (hl : 3232 ≤ i) (hh : i < 3264) :
    checkRoot i = true :=
  replay_split checked3232_3248 checked3248_3264 i hl hh
private theorem checked3200_3264 (i : Nat) (hl : 3200 ≤ i) (hh : i < 3264) :
    checkRoot i = true :=
  replay_split checked3200_3232 checked3232_3264 i hl hh
private theorem checked3264_3268 (i : Nat) (hl : 3264 ≤ i) (hh : i < 3268) :
    checkRoot i = true :=
  checkBlock_sound (start := 3264) (count := 4) (by decide +kernel) i hl hh
private theorem checked3268_3272 (i : Nat) (hl : 3268 ≤ i) (hh : i < 3272) :
    checkRoot i = true :=
  checkBlock_sound (start := 3268) (count := 4) (by decide +kernel) i hl hh
private theorem checked3264_3272 (i : Nat) (hl : 3264 ≤ i) (hh : i < 3272) :
    checkRoot i = true :=
  replay_split checked3264_3268 checked3268_3272 i hl hh
private theorem checked3272_3276 (i : Nat) (hl : 3272 ≤ i) (hh : i < 3276) :
    checkRoot i = true :=
  checkBlock_sound (start := 3272) (count := 4) (by decide +kernel) i hl hh
private theorem checked3276_3280 (i : Nat) (hl : 3276 ≤ i) (hh : i < 3280) :
    checkRoot i = true :=
  checkBlock_sound (start := 3276) (count := 4) (by decide +kernel) i hl hh
private theorem checked3272_3280 (i : Nat) (hl : 3272 ≤ i) (hh : i < 3280) :
    checkRoot i = true :=
  replay_split checked3272_3276 checked3276_3280 i hl hh
private theorem checked3264_3280 (i : Nat) (hl : 3264 ≤ i) (hh : i < 3280) :
    checkRoot i = true :=
  replay_split checked3264_3272 checked3272_3280 i hl hh
private theorem checked3280_3284 (i : Nat) (hl : 3280 ≤ i) (hh : i < 3284) :
    checkRoot i = true :=
  checkBlock_sound (start := 3280) (count := 4) (by decide +kernel) i hl hh
private theorem checked3284_3288 (i : Nat) (hl : 3284 ≤ i) (hh : i < 3288) :
    checkRoot i = true :=
  checkBlock_sound (start := 3284) (count := 4) (by decide +kernel) i hl hh
private theorem checked3280_3288 (i : Nat) (hl : 3280 ≤ i) (hh : i < 3288) :
    checkRoot i = true :=
  replay_split checked3280_3284 checked3284_3288 i hl hh
private theorem checked3288_3292 (i : Nat) (hl : 3288 ≤ i) (hh : i < 3292) :
    checkRoot i = true :=
  checkBlock_sound (start := 3288) (count := 4) (by decide +kernel) i hl hh
private theorem checked3292_3296 (i : Nat) (hl : 3292 ≤ i) (hh : i < 3296) :
    checkRoot i = true :=
  checkBlock_sound (start := 3292) (count := 4) (by decide +kernel) i hl hh
private theorem checked3288_3296 (i : Nat) (hl : 3288 ≤ i) (hh : i < 3296) :
    checkRoot i = true :=
  replay_split checked3288_3292 checked3292_3296 i hl hh
private theorem checked3280_3296 (i : Nat) (hl : 3280 ≤ i) (hh : i < 3296) :
    checkRoot i = true :=
  replay_split checked3280_3288 checked3288_3296 i hl hh
private theorem checked3264_3296 (i : Nat) (hl : 3264 ≤ i) (hh : i < 3296) :
    checkRoot i = true :=
  replay_split checked3264_3280 checked3280_3296 i hl hh
private theorem checked3296_3300 (i : Nat) (hl : 3296 ≤ i) (hh : i < 3300) :
    checkRoot i = true :=
  checkBlock_sound (start := 3296) (count := 4) (by decide +kernel) i hl hh
private theorem checked3300_3304 (i : Nat) (hl : 3300 ≤ i) (hh : i < 3304) :
    checkRoot i = true :=
  checkBlock_sound (start := 3300) (count := 4) (by decide +kernel) i hl hh
private theorem checked3296_3304 (i : Nat) (hl : 3296 ≤ i) (hh : i < 3304) :
    checkRoot i = true :=
  replay_split checked3296_3300 checked3300_3304 i hl hh
private theorem checked3304_3308 (i : Nat) (hl : 3304 ≤ i) (hh : i < 3308) :
    checkRoot i = true :=
  checkBlock_sound (start := 3304) (count := 4) (by decide +kernel) i hl hh
private theorem checked3308_3312 (i : Nat) (hl : 3308 ≤ i) (hh : i < 3312) :
    checkRoot i = true :=
  checkBlock_sound (start := 3308) (count := 4) (by decide +kernel) i hl hh
private theorem checked3304_3312 (i : Nat) (hl : 3304 ≤ i) (hh : i < 3312) :
    checkRoot i = true :=
  replay_split checked3304_3308 checked3308_3312 i hl hh
private theorem checked3296_3312 (i : Nat) (hl : 3296 ≤ i) (hh : i < 3312) :
    checkRoot i = true :=
  replay_split checked3296_3304 checked3304_3312 i hl hh
private theorem checked3312_3316 (i : Nat) (hl : 3312 ≤ i) (hh : i < 3316) :
    checkRoot i = true :=
  checkBlock_sound (start := 3312) (count := 4) (by decide +kernel) i hl hh
private theorem checked3316_3320 (i : Nat) (hl : 3316 ≤ i) (hh : i < 3320) :
    checkRoot i = true :=
  checkBlock_sound (start := 3316) (count := 4) (by decide +kernel) i hl hh
private theorem checked3312_3320 (i : Nat) (hl : 3312 ≤ i) (hh : i < 3320) :
    checkRoot i = true :=
  replay_split checked3312_3316 checked3316_3320 i hl hh
private theorem checked3320_3324 (i : Nat) (hl : 3320 ≤ i) (hh : i < 3324) :
    checkRoot i = true :=
  checkBlock_sound (start := 3320) (count := 4) (by decide +kernel) i hl hh
private theorem checked3324_3328 (i : Nat) (hl : 3324 ≤ i) (hh : i < 3328) :
    checkRoot i = true :=
  checkBlock_sound (start := 3324) (count := 4) (by decide +kernel) i hl hh
private theorem checked3320_3328 (i : Nat) (hl : 3320 ≤ i) (hh : i < 3328) :
    checkRoot i = true :=
  replay_split checked3320_3324 checked3324_3328 i hl hh
private theorem checked3312_3328 (i : Nat) (hl : 3312 ≤ i) (hh : i < 3328) :
    checkRoot i = true :=
  replay_split checked3312_3320 checked3320_3328 i hl hh
private theorem checked3296_3328 (i : Nat) (hl : 3296 ≤ i) (hh : i < 3328) :
    checkRoot i = true :=
  replay_split checked3296_3312 checked3312_3328 i hl hh
private theorem checked3264_3328 (i : Nat) (hl : 3264 ≤ i) (hh : i < 3328) :
    checkRoot i = true :=
  replay_split checked3264_3296 checked3296_3328 i hl hh
private theorem checked3200_3328 (i : Nat) (hl : 3200 ≤ i) (hh : i < 3328) :
    checkRoot i = true :=
  replay_split checked3200_3264 checked3264_3328 i hl hh

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 3200 ≤ i)
    (hh : i < 3328) : AllExtensions (HasWitness edges) 8 (catalog8 i) 5 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked3200_3328 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots3200
