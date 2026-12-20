/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Roots3456
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen
   digest: Check the extension trees for catalog roots starting at 3456. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots3456

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

open YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 5) := #[
  branch [(0, leaf 17098), (1, leaf 17084), (3, leaf 17068), (128, leaf 17099)],
  branch [(0, leaf 17100), (1, leaf 17063), (3, leaf 17064), (7, leaf 17065), (15, leaf 16840), (128, leaf 17101)],
  branch [(0, leaf 17102), (1, leaf 17067), (3, leaf 17068), (128, leaf 17103)],
  branch [(0, leaf 17104), (2, leaf 17105), (3, leaf 17068), (128, leaf 17106)],
  branch [(0, leaf 17107), (128, branch [(0, leaf 16376), (1, leaf 16377), (3, leaf 16378)]), (129, leaf 17108), (130, leaf 17109), (132, leaf 16884), (136, leaf 17110), (144, branch [(0, leaf 16379), (1, leaf 16380)]), (160, branch [(0, leaf 16381), (1, leaf 16382)]), (176, branch [(0, leaf 16379), (1, leaf 16380)]), (192, branch [(0, leaf 16383), (1, leaf 16377), (3, leaf 16378)]), (208, branch [(0, leaf 16379), (1, leaf 16380)]), (224, branch [(0, leaf 16381), (1, leaf 16382)]), (240, branch [(0, leaf 16379), (1, leaf 16380)])],
  branch [(0, leaf 17111), (1, leaf 17112), (2, leaf 17113), (3, leaf 17114), (7, leaf 17115), (15, leaf 17116)],
  branch [(0, leaf 17117), (1, leaf 17118), (2, leaf 17119), (3, leaf 17120), (5, leaf 17121), (6, leaf 17122), (7, leaf 17123), (11, leaf 17124), (13, leaf 17125), (14, leaf 17126), (15, leaf 17127), (23, leaf 17128), (31, leaf 17129), (55, leaf 16942), (63, leaf 17130), (119, leaf 17131), (127, leaf 17132), (247, leaf 17133), (255, leaf 17134)],
  branch [(0, leaf 17135), (1, leaf 17112), (2, leaf 17136), (3, leaf 17137), (7, leaf 17138), (15, leaf 17116)],
  branch [(0, leaf 17139), (1, leaf 17112), (2, leaf 17140), (3, leaf 17141), (7, leaf 17142), (15, leaf 17116)],
  branch [(0, leaf 17143), (1, leaf 17144), (2, leaf 17113), (3, leaf 17145), (7, leaf 17146), (15, leaf 17147)],
  branch [(0, leaf 17148), (1, leaf 17149), (2, leaf 17150), (3, leaf 17151), (5, leaf 17152), (6, leaf 17153), (7, leaf 17154), (11, leaf 17155), (13, leaf 17156), (14, leaf 17157), (15, leaf 17158), (23, leaf 17159), (31, leaf 17160), (55, leaf 17161), (63, leaf 17162), (119, leaf 17163), (127, leaf 17132), (247, leaf 17164), (255, leaf 17165)],
  branch [(0, leaf 17166), (1, leaf 17144), (2, leaf 17140), (3, leaf 17145), (7, leaf 17146), (15, leaf 17167)],
  branch [(0, leaf 17168), (1, leaf 17169), (2, leaf 17170), (3, leaf 17171), (5, leaf 17172), (6, leaf 17173), (7, leaf 17174), (11, leaf 17124), (14, leaf 17175), (15, leaf 17176), (31, leaf 17177), (37, leaf 17178), (39, leaf 17179), (63, leaf 17180), (101, leaf 17181), (103, leaf 17131), (127, leaf 17182), (229, leaf 17183), (231, leaf 17184), (255, leaf 17185)],
  branch [(0, leaf 17186), (1, leaf 17187), (2, leaf 17188), (3, leaf 17189), (7, leaf 17190), (15, leaf 17116)],
  branch [(0, leaf 17191), (1, leaf 17112), (2, leaf 17113), (3, leaf 17114), (7, leaf 17115), (15, leaf 17116)],
  branch [(0, leaf 17192), (1, leaf 17193), (2, leaf 17194), (3, leaf 17195), (5, leaf 17196), (6, leaf 17122), (7, leaf 17197), (13, leaf 17198), (14, leaf 17126), (15, leaf 17127), (27, leaf 17199), (31, leaf 17129), (39, leaf 17200), (63, leaf 17130), (103, leaf 17201), (127, leaf 17132), (231, leaf 17202), (255, leaf 17134)],
  branch [(0, leaf 17203), (1, leaf 17187), (2, leaf 17136), (3, leaf 17137), (7, leaf 17138), (15, leaf 17116)],
  branch [(0, leaf 17204), (1, leaf 17187), (2, leaf 17140), (3, leaf 17141), (7, leaf 17142), (15, leaf 17116)],
  branch [(0, leaf 17205), (1, leaf 17144), (2, leaf 17206), (3, leaf 17145), (7, leaf 17146), (15, leaf 17147)],
  branch [(0, leaf 17111), (1, leaf 17112), (2, leaf 17113), (3, leaf 17114), (7, leaf 17115), (15, leaf 17116)],
  branch [(0, leaf 17207), (1, leaf 17208), (2, leaf 17209), (3, leaf 17210), (6, leaf 17211), (7, leaf 17212), (15, leaf 17127), (17, leaf 17213), (19, leaf 17214), (22, leaf 17215), (23, leaf 17216), (31, leaf 17129), (63, leaf 17130), (81, leaf 17217), (83, leaf 17218), (86, leaf 17219), (87, leaf 17220), (127, leaf 17132), (209, branch [(0, leaf 16384), (1, leaf 16385)]), (211, branch [(0, leaf 16386), (1, leaf 16387)]), (213, branch [(0, leaf 16384), (1, leaf 16385)]), (214, leaf 17221), (215, branch [(0, leaf 16388), (1, leaf 16389), (2, leaf 16390)]), (241, branch [(0, leaf 16384), (1, leaf 16391)]), (243, branch [(0, leaf 16386), (1, leaf 16387)]), (245, branch [(0, leaf 16384), (1, leaf 16391)]), (247, branch [(0, leaf 16388), (1, leaf 16389), (2, leaf 16390)]), (249, leaf 17222), (251, leaf 17223), (255, leaf 17134)],
  branch [(0, leaf 17224), (1, leaf 17225), (2, leaf 17136), (17, leaf 17226), (81, leaf 17227), (83, leaf 17137), (87, leaf 17138), (95, leaf 17116)],
  branch [(0, leaf 17228), (1, leaf 17229), (2, leaf 17140), (17, leaf 17230), (81, leaf 17231), (83, leaf 17141), (87, leaf 17142), (95, leaf 17116)],
  branch [(0, leaf 17117), (1, leaf 17118), (2, leaf 17119), (3, leaf 17120), (5, leaf 17232), (6, leaf 17233), (7, leaf 17128), (11, leaf 17124), (15, leaf 17127), (31, leaf 17129), (37, leaf 17234), (38, leaf 17235), (39, leaf 16942), (63, leaf 17130), (101, leaf 17181), (102, leaf 17219), (103, leaf 17131), (127, leaf 17132), (229, leaf 17236), (230, leaf 17221), (231, leaf 17133), (255, leaf 17134)],
  branch [(0, leaf 17139), (1, leaf 17112), (2, leaf 17140), (3, leaf 17141), (7, leaf 17142), (15, leaf 17116)],
  branch [(0, leaf 17168), (1, leaf 17237), (5, leaf 17238), (17, leaf 17239), (18, leaf 17170), (19, leaf 17240), (22, leaf 17173), (23, leaf 17241), (30, leaf 17175), (31, leaf 17177), (47, leaf 17176), (63, leaf 17180), (81, leaf 17217), (83, leaf 17242), (87, leaf 17243), (127, leaf 17182), (209, branch [(0, leaf 16392), (1, leaf 16393)]), (211, branch [(0, leaf 16394), (1, leaf 16395)]), (213, branch [(0, leaf 16392), (1, leaf 16393)]), (215, branch [(0, leaf 16396), (1, leaf 16397)]), (229, leaf 17244), (241, branch [(0, leaf 16392), (1, leaf 16398)]), (243, branch [(0, leaf 16394), (1, leaf 16395)]), (245, branch [(0, leaf 16392), (1, leaf 16398)]), (247, branch [(0, leaf 16396), (1, leaf 16397)]), (249, leaf 17245), (251, leaf 17246), (255, leaf 17185)],
  branch [(0, leaf 17247), (1, leaf 17187), (3, leaf 17248), (7, leaf 17249), (15, leaf 17116), (128, leaf 17250)],
  branch [(0, leaf 17251), (1, leaf 17252), (17, leaf 17253), (81, leaf 17254), (83, leaf 17189), (87, leaf 17190), (95, leaf 17116), (128, leaf 17255)],
  branch [(0, leaf 17256), (1, leaf 17112), (3, leaf 17114), (7, leaf 17115), (15, leaf 17116), (128, leaf 17257)],
  branch [(0, leaf 17219), (1, leaf 17258), (17, leaf 17259), (81, leaf 17217), (83, leaf 17218), (87, leaf 17220), (95, leaf 17129), (127, leaf 17132), (128, leaf 17221), (129, leaf 17260), (145, leaf 17261), (209, branch [(0, leaf 16399), (1, leaf 16385), (2, leaf 16390)]), (211, branch [(0, leaf 16400), (1, leaf 16401), (2, leaf 16390)]), (213, branch [(0, leaf 16399), (1, leaf 16385), (2, leaf 16390)]), (215, branch [(0, leaf 16402), (1, leaf 16403), (2, leaf 16390)]), (241, branch [(0, leaf 16399), (1, leaf 16391), (2, leaf 16390)]), (243, branch [(0, leaf 16400), (1, leaf 16401), (2, leaf 16390)]), (245, branch [(0, leaf 16399), (1, leaf 16391), (2, leaf 16390)]), (247, branch [(0, leaf 16402), (1, leaf 16403), (2, leaf 16390)]), (249, leaf 17222), (251, leaf 17223), (255, leaf 17134)],
  branch [(0, leaf 17262), (1, leaf 17229), (17, leaf 17230), (81, leaf 17231), (83, leaf 17141), (87, leaf 17142), (95, leaf 17116), (128, leaf 17263)],
  branch [(0, leaf 17264), (128, branch [(0, leaf 16404), (1, leaf 16405), (3, leaf 16406)]), (129, branch [(0, leaf 16407), (1, leaf 16408), (3, leaf 16409)]), (130, leaf 17265), (132, branch [(0, leaf 16410), (1, leaf 16411), (3, leaf 16412)]), (133, branch [(0, leaf 16407), (1, leaf 16408), (3, leaf 16409)]), (136, leaf 17266), (144, branch [(0, leaf 16413), (1, leaf 16414), (3, leaf 16415)]), (145, branch [(0, leaf 16407), (1, leaf 16416), (3, leaf 16409)]), (148, branch [(0, leaf 16410), (1, leaf 16411), (3, leaf 16412)]), (149, branch [(0, leaf 16407), (1, leaf 16416), (3, leaf 16409)]), (160, branch [(0, leaf 16417), (1, leaf 16418), (3, leaf 16419)]), (161, leaf 17267), (164, leaf 17268), (176, branch [(0, leaf 16413), (1, leaf 16418), (3, leaf 16419)]), (192, branch [(0, leaf 16420), (1, leaf 16421), (3, leaf 16422)]), (193, leaf 17269), (196, leaf 17270), (208, branch [(0, leaf 16413), (1, leaf 16421), (3, leaf 16422)]), (224, branch [(0, leaf 16417), (1, leaf 16418), (3, leaf 16419)]), (240, branch [(0, leaf 16413), (1, leaf 16418), (3, leaf 16419)])],
  branch [(0, leaf 17271), (1, leaf 17272), (2, leaf 17273), (3, leaf 17274), (5, leaf 17275), (6, leaf 17276), (7, leaf 16601), (11, leaf 17277), (13, leaf 17278), (14, leaf 17279), (15, leaf 17280), (23, leaf 17281), (31, leaf 17282), (55, leaf 16608), (63, leaf 17283), (119, leaf 16610), (127, leaf 17284), (247, leaf 16612), (255, leaf 17285)],
  branch [(0, leaf 17286), (1, leaf 17287), (2, leaf 17288), (3, leaf 17289), (5, leaf 17290), (6, leaf 17291), (7, leaf 17292), (11, leaf 17277), (13, leaf 17293), (14, leaf 17279), (15, leaf 17294), (23, leaf 17295), (31, leaf 17296), (55, leaf 17297), (63, leaf 17298), (119, leaf 16610), (127, leaf 17284), (247, leaf 16612), (255, leaf 17285)],
  branch [(0, leaf 16660), (1, leaf 17299), (2, leaf 16662), (3, leaf 17300), (7, leaf 17301), (15, leaf 17302)],
  branch [(0, leaf 17271), (1, leaf 17272), (2, leaf 17273), (3, leaf 17274), (5, leaf 17275), (6, leaf 17276), (7, leaf 16601), (11, leaf 17277), (13, leaf 17278), (14, leaf 17279), (15, leaf 17280), (23, leaf 17281), (31, leaf 17282), (55, leaf 16608), (63, leaf 17283), (119, leaf 16610), (127, leaf 17284), (247, leaf 16612), (255, leaf 17285)],
  branch [(0, leaf 17286), (1, leaf 17303), (2, leaf 16662), (3, leaf 17304), (7, leaf 17305), (15, leaf 17302)],
  branch [(0, leaf 17306), (1, leaf 17307), (2, leaf 16655), (3, leaf 17308), (7, leaf 17309), (15, leaf 17310)],
  branch [(0, leaf 17311), (1, leaf 17287), (2, leaf 17312), (3, leaf 17313), (5, leaf 17290), (6, leaf 17314), (7, leaf 17315), (11, leaf 17316), (13, leaf 17293), (14, leaf 17317), (15, leaf 17294), (23, leaf 17318), (31, leaf 17296), (55, leaf 17319), (63, leaf 17298), (119, leaf 17320), (127, leaf 17284), (247, leaf 17321), (255, leaf 17285)],
  branch [(0, leaf 17322), (1, leaf 17323), (2, leaf 17324), (3, leaf 17325), (5, leaf 17326), (6, leaf 17327), (7, leaf 17328), (11, leaf 17329), (13, leaf 17330), (14, leaf 16645), (15, leaf 17331), (23, leaf 17332), (31, leaf 17333), (63, leaf 17334), (87, leaf 17335), (127, leaf 17284), (215, leaf 17336), (255, leaf 17285)],
  branch [(0, leaf 17337), (1, leaf 17307), (2, leaf 16655), (3, leaf 17308), (7, leaf 17309), (15, leaf 17338)],
  branch [(0, leaf 17339), (1, leaf 17340), (2, leaf 16723), (3, leaf 17341), (7, leaf 17342), (15, leaf 17302)],
  branch [(0, leaf 17343), (1, leaf 17299), (2, leaf 16662), (3, leaf 17300), (7, leaf 17301), (15, leaf 17302)],
  branch [(0, leaf 17344), (1, leaf 17345), (2, leaf 17346), (3, leaf 17347), (5, leaf 17348), (6, leaf 17349), (7, leaf 16715), (11, leaf 17316), (13, leaf 17350), (14, leaf 17317), (15, leaf 17280), (23, leaf 17351), (31, leaf 17282), (55, leaf 16717), (63, leaf 17283), (119, leaf 17320), (127, leaf 17284), (247, leaf 17321), (255, leaf 17285)],
  branch [(0, leaf 17311), (1, leaf 17303), (2, leaf 16723), (3, leaf 17304), (7, leaf 17305), (15, leaf 17302)],
  branch [(0, leaf 17352), (1, leaf 17307), (2, leaf 16655), (3, leaf 17308), (7, leaf 17309), (15, leaf 17338)],
  branch [(0, leaf 17353), (1, leaf 17354), (2, leaf 16723), (3, leaf 17355), (7, leaf 17356), (15, leaf 17302)],
  branch [(0, leaf 17357), (1, leaf 17358), (2, leaf 17359), (3, leaf 17360), (5, leaf 17361), (7, leaf 17362), (15, leaf 17280), (18, leaf 17363), (19, leaf 17364), (21, leaf 17365), (23, leaf 17366), (31, leaf 17282), (63, leaf 17283), (82, leaf 17367), (83, leaf 17368), (85, leaf 17369), (87, leaf 17370), (210, branch [(0, leaf 16423), (2, leaf 16424)]), (211, branch [(0, leaf 16425), (2, leaf 16426)]), (213, leaf 17371), (214, branch [(0, leaf 16423), (2, leaf 16427)]), (215, branch [(0, leaf 16428), (1, leaf 16429), (2, leaf 16430)]), (242, branch [(0, leaf 16423), (2, leaf 16424)]), (243, branch [(0, leaf 16425), (2, leaf 16426)]), (246, branch [(0, leaf 16423), (2, leaf 16427)]), (247, branch [(0, leaf 16428), (1, leaf 16429), (2, leaf 16430)]), (250, leaf 17372), (251, leaf 17373), (255, leaf 17285)],
  branch [(0, leaf 17374), (1, leaf 17303), (2, leaf 17375), (3, leaf 17304), (7, leaf 17305), (15, leaf 17302), (18, leaf 17376)],
  branch [(0, leaf 17377), (1, leaf 17307), (2, leaf 16655), (3, leaf 17308), (7, leaf 17309), (15, leaf 17338)],
  branch [(0, leaf 17378), (1, leaf 17287), (2, leaf 17379), (3, leaf 17380), (5, leaf 17290), (7, leaf 17381), (13, leaf 17293), (15, leaf 17294), (18, leaf 17382), (19, leaf 17383), (23, leaf 17384), (31, leaf 17296), (63, leaf 17298), (82, leaf 17385), (83, leaf 17386), (87, leaf 17387), (127, leaf 17284), (210, branch [(0, leaf 16431), (2, leaf 16432)]), (211, branch [(0, leaf 16433), (2, leaf 16434)]), (214, branch [(0, leaf 16431), (2, leaf 16435)]), (215, branch [(0, leaf 16436), (2, leaf 16437)]), (242, branch [(0, leaf 16431), (2, leaf 16432)]), (243, branch [(0, leaf 16433), (2, leaf 16434)]), (246, branch [(0, leaf 16431), (2, leaf 16435)]), (247, branch [(0, leaf 16436), (2, leaf 16437)]), (250, leaf 17388), (251, leaf 17389), (255, leaf 17285)],
  branch [(0, leaf 17322), (1, leaf 17390), (2, leaf 17324), (3, leaf 17325), (5, leaf 17391), (6, leaf 17327), (7, leaf 17392), (11, leaf 17329), (14, leaf 16645), (15, leaf 17331), (21, leaf 17393), (23, leaf 17394), (53, leaf 17395), (55, leaf 17396), (63, leaf 17334), (87, leaf 17397), (117, leaf 17398), (119, leaf 17399), (127, leaf 17284), (215, leaf 17400), (245, branch [(0, leaf 16438), (1, leaf 16439)]), (247, branch [(0, leaf 16440), (1, leaf 16441)]), (253, leaf 17401), (255, leaf 17285)],
  branch [(0, leaf 17337), (1, leaf 17307), (2, leaf 16655), (3, leaf 17308), (7, leaf 17309), (15, leaf 17338)],
  branch [(0, leaf 17402), (1, leaf 17354), (2, leaf 17403), (3, leaf 17355), (7, leaf 17356), (15, leaf 17302), (18, leaf 17404)],
  branch [(0, leaf 17405), (1, leaf 17406), (3, leaf 17407), (7, leaf 17408), (15, leaf 17302), (128, leaf 16728)],
  branch [(0, leaf 17369), (2, leaf 17409), (18, leaf 17410), (19, leaf 17341), (23, leaf 17342), (31, leaf 17302), (128, leaf 17411)],
  branch [(0, leaf 17412), (1, leaf 17413), (2, leaf 16732), (18, leaf 17414), (82, leaf 17367), (83, leaf 17368), (85, leaf 17415), (87, leaf 17370), (128, leaf 17416), (129, leaf 17417), (130, leaf 16739), (146, leaf 17418), (210, branch [(0, leaf 16442), (2, leaf 16443)]), (211, branch [(0, leaf 16444), (2, leaf 16445)]), (213, leaf 17419), (214, branch [(0, leaf 16446), (2, leaf 16447)]), (215, branch [(0, leaf 16448), (1, leaf 16449), (2, leaf 16450)]), (218, leaf 17372), (219, leaf 17373), (223, leaf 17282), (242, branch [(0, leaf 16442), (2, leaf 16443)]), (243, branch [(0, leaf 16444), (2, leaf 16445)]), (245, branch [(0, leaf 16451), (1, leaf 16452)]), (246, branch [(0, leaf 16446), (2, leaf 16447)]), (247, branch [(0, leaf 16453), (1, leaf 16449), (2, leaf 16450), (4, leaf 16454)]), (253, leaf 17420), (255, leaf 17285)],
  branch [(0, leaf 17421), (2, leaf 17422), (18, leaf 17376), (19, leaf 17304), (23, leaf 17305), (31, leaf 17302), (128, leaf 17423)],
  branch [(0, leaf 17424), (1, leaf 17307), (3, leaf 17308), (7, leaf 17309), (15, leaf 17338), (128, leaf 17425)],
  branch [(0, leaf 17370), (128, branch [(0, leaf 16282), (1, leaf 16455), (3, leaf 16456)]), (129, leaf 17426), (130, branch [(0, leaf 16457), (1, leaf 16455), (3, leaf 16458)]), (132, leaf 17427), (136, leaf 17285), (144, branch [(0, leaf 16309), (1, leaf 16455), (3, leaf 16459)]), (146, leaf 17428), (160, branch [(0, leaf 16312), (1, leaf 16455), (3, leaf 16460)]), (162, branch [(0, leaf 16457), (1, leaf 16455), (3, leaf 16458)]), (176, branch [(0, leaf 16309), (1, leaf 16455), (3, leaf 16459)]), (192, branch [(0, leaf 16316), (1, leaf 16455), (3, leaf 16461)]), (194, leaf 17429), (208, branch [(0, leaf 16309), (1, leaf 16455), (3, leaf 16459)]), (224, branch [(0, leaf 16312), (1, leaf 16455), (3, leaf 16460)]), (240, branch [(0, leaf 16309), (1, leaf 16455), (3, leaf 16459)])],
  branch [(0, leaf 17430), (1, leaf 17059), (2, leaf 17431), (3, leaf 17432), (7, leaf 17034), (15, leaf 17035), (31, leaf 17036)],
  branch [(0, leaf 17433), (1, leaf 17434), (2, leaf 17435), (3, leaf 17436), (7, leaf 17437), (15, leaf 17438), (31, leaf 17041)],
  branch [(0, leaf 17439), (1, leaf 17059), (2, leaf 17060), (3, leaf 17440), (7, leaf 17034), (15, leaf 17441), (31, leaf 17041)],
  branch [(0, leaf 17442), (1, leaf 17443), (2, leaf 17444), (3, leaf 17068)],
  branch [(0, leaf 17445), (1, leaf 17446), (2, leaf 17447), (3, leaf 17071)],
  branch [(0, leaf 17430), (1, leaf 17448), (2, leaf 17431), (3, leaf 17449), (7, leaf 17450), (15, leaf 17451)],
  branch [(0, leaf 17452), (1, leaf 17453), (2, leaf 17444), (3, leaf 17440), (7, leaf 17454)],
  branch [(0, leaf 17455), (1, leaf 17443), (2, leaf 17444), (3, leaf 17456), (7, leaf 17457), (15, leaf 17458)],
  branch [(0, leaf 17051), (1, leaf 17453), (2, leaf 17447), (3, leaf 17071)],
  branch [(0, leaf 17433), (1, leaf 17459), (2, leaf 17435), (3, leaf 17068)],
  branch [(0, leaf 17042), (1, leaf 17446), (2, leaf 17447), (3, leaf 17460), (7, leaf 17461), (15, leaf 17462)],
  branch [(0, leaf 17463), (1, leaf 17464), (2, leaf 17465), (3, leaf 17068)],
  branch [(0, leaf 17466), (1, leaf 17467), (2, leaf 17060), (3, leaf 17468)],
  branch [(0, leaf 17469), (1, leaf 17470), (2, leaf 17431), (3, leaf 17471), (7, leaf 17472), (15, leaf 17473)],
  branch [(0, leaf 17474), (1, leaf 17443), (2, leaf 17444), (3, leaf 17068)],
  branch [(0, leaf 17445), (1, leaf 17475), (2, leaf 17447), (3, leaf 17468)],
  branch [(0, leaf 17476), (1, leaf 17459), (3, leaf 17068), (4, leaf 17477)],
  branch [(0, leaf 17478), (1, leaf 17470), (2, leaf 17431), (3, leaf 17471), (7, leaf 17472), (15, leaf 17473)],
  branch [(0, leaf 17442), (1, leaf 17443), (2, leaf 17444), (3, leaf 17068)],
  branch [(0, leaf 17455), (1, leaf 17443), (2, leaf 17444), (3, leaf 17456), (7, leaf 17457), (15, leaf 17458)],
  branch [(0, leaf 17042), (1, leaf 17475), (2, leaf 17447), (3, leaf 17479), (7, leaf 17480), (15, leaf 17481)],
  branch [(0, leaf 17482), (1, leaf 17459), (2, leaf 17483), (3, leaf 17484), (7, leaf 17485), (15, leaf 17473)],
  branch [(0, leaf 17433), (1, leaf 17459), (2, leaf 17435), (3, leaf 17068)],
  branch [(0, leaf 17486), (1, leaf 16874), (3, leaf 17068), (128, leaf 17487)],
  branch [(0, leaf 17488), (1, leaf 17464), (3, leaf 17068), (128, leaf 17489)],
  branch [(0, leaf 17490), (1, leaf 17470), (3, leaf 17471), (7, leaf 17472), (15, leaf 17473), (128, leaf 17491)],
  branch [(0, leaf 17492), (1, leaf 17443), (3, leaf 17068), (128, leaf 17493)],
  branch [(0, leaf 17494), (128, branch [(0, leaf 16462), (1, leaf 16463), (3, leaf 16378)]), (129, leaf 17495), (130, leaf 17109), (132, leaf 17496), (136, leaf 17497), (144, branch [(0, leaf 16379), (1, leaf 16463), (3, leaf 16378)]), (160, branch [(0, leaf 16381), (1, leaf 16463), (3, leaf 16378)]), (176, branch [(0, leaf 16379), (1, leaf 16463), (3, leaf 16378)]), (192, branch [(0, leaf 16383), (1, leaf 16463), (3, leaf 16378)]), (208, branch [(0, leaf 16379), (1, leaf 16463), (3, leaf 16378)]), (224, branch [(0, leaf 16381), (1, leaf 16463), (3, leaf 16378)]), (240, branch [(0, leaf 16379), (1, leaf 16463), (3, leaf 16378)])],
  branch [(0, leaf 17498), (1, leaf 17499), (2, leaf 17500), (3, leaf 17501)],
  branch [(0, leaf 17085), (1, leaf 17499), (2, leaf 17502), (3, leaf 17503), (7, leaf 17504), (15, leaf 17505)],
  branch [(0, leaf 17083), (1, leaf 17506), (2, leaf 17507), (3, leaf 17501)],
  branch [(0, leaf 17085), (1, leaf 17508), (2, leaf 17509), (3, leaf 17510), (7, leaf 17511), (15, leaf 17505)],
  branch [(0, leaf 17512), (1, leaf 17513), (2, leaf 17514), (3, leaf 17501)],
  branch [(0, leaf 17515), (1, leaf 17499), (2, leaf 17516), (3, leaf 17501)],
  branch [(0, leaf 17517), (1, leaf 17518), (2, leaf 17519), (3, leaf 17520), (7, leaf 17521), (15, leaf 17522)],
  branch [(0, leaf 17523), (1, leaf 17508), (3, leaf 17510), (7, leaf 17511), (15, leaf 17505), (64, leaf 17524)],
  branch [(0, leaf 17498), (1, leaf 17499), (2, leaf 17500), (3, leaf 17501)],
  branch [(0, leaf 17525), (1, leaf 17499), (3, leaf 17503), (7, leaf 17504), (15, leaf 17505), (64, leaf 17526)],
  branch [(0, leaf 17527), (1, leaf 17528), (3, leaf 17501), (128, leaf 17529)],
  branch [(0, leaf 17530), (1, leaf 17506), (3, leaf 17501), (128, leaf 17531)],
  branch [(0, leaf 17532), (1, leaf 17508), (3, leaf 17510), (7, leaf 17511), (15, leaf 17505), (64, leaf 17524), (128, leaf 17533)],
  branch [(0, leaf 17534), (1, leaf 17513), (3, leaf 17501), (128, leaf 17535)],
  branch [(0, leaf 17536), (2, leaf 17537), (3, leaf 17501), (128, leaf 17538)],
  branch [(0, leaf 17539), (128, branch [(0, leaf 16464), (1, leaf 16465), (3, leaf 16466)]), (129, leaf 17540), (130, leaf 17541), (132, leaf 17542), (136, leaf 17543), (144, branch [(0, leaf 16467), (1, leaf 16468)]), (160, branch [(0, leaf 16469), (1, leaf 16470)]), (176, branch [(0, leaf 16467), (1, leaf 16468)]), (192, branch [(0, leaf 16471), (1, leaf 16465), (3, leaf 16466)]), (208, branch [(0, leaf 16467), (1, leaf 16468)]), (224, branch [(0, leaf 16469), (1, leaf 16470)]), (240, branch [(0, leaf 16467), (1, leaf 16468)])],
  branch [(0, leaf 17544), (1, leaf 17545), (2, leaf 16994), (3, leaf 17546), (7, leaf 17547), (15, leaf 17548)],
  branch [(0, leaf 17549), (1, leaf 17550), (2, leaf 16991), (3, leaf 17551), (7, leaf 17552), (15, leaf 17548)],
  branch [(0, leaf 17343), (1, leaf 17553), (2, leaf 16994), (3, leaf 17554), (7, leaf 17555), (15, leaf 17548)],
  branch [(0, leaf 17556), (1, leaf 17193), (2, leaf 17557), (3, leaf 17558), (5, leaf 17196), (6, leaf 17559), (7, leaf 16981), (13, leaf 17560), (15, leaf 17561), (27, leaf 17562), (30, leaf 17563), (31, leaf 17564), (63, leaf 17565), (71, leaf 16985), (127, leaf 17566), (199, leaf 17567), (255, leaf 17568)],
  branch [(0, leaf 17569), (1, leaf 17570), (2, leaf 16991), (3, leaf 17571), (7, leaf 17572), (15, leaf 17548)],
  branch [(0, leaf 17204), (1, leaf 17573), (2, leaf 16932), (3, leaf 17574), (7, leaf 17575), (15, leaf 17576)],
  branch [(0, leaf 17205), (1, leaf 17545), (2, leaf 16991), (3, leaf 17546), (7, leaf 17547), (15, leaf 17548)],
  branch [(0, leaf 17577), (1, leaf 17545), (2, leaf 17578), (3, leaf 17546), (7, leaf 17547), (15, leaf 17548)],
  branch [(0, leaf 17579), (1, leaf 17580), (2, leaf 17581), (3, leaf 17582), (5, leaf 17583), (6, leaf 17584), (7, leaf 16942), (15, leaf 17561), (27, leaf 17585), (30, leaf 17586), (31, leaf 17564), (61, leaf 17587), (63, leaf 17565), (71, leaf 16948), (127, leaf 17566), (199, leaf 17588), (255, leaf 17568)],
  branch [(0, leaf 17544), (1, leaf 17545), (2, leaf 16994), (3, leaf 17546), (7, leaf 17547), (15, leaf 17548)],
  branch [(0, leaf 17589), (1, leaf 17590), (2, leaf 17591), (3, leaf 17592), (5, leaf 17593), (7, leaf 17594), (18, leaf 17595), (19, leaf 17596), (21, leaf 17597), (23, leaf 17598), (82, leaf 17599), (83, leaf 17600), (85, leaf 17601), (87, leaf 17602), (95, leaf 17603), (111, leaf 17604), (127, leaf 17605), (151, leaf 17606), (210, branch [(0, leaf 16472), (2, leaf 16473)]), (211, branch [(0, leaf 16474), (2, leaf 16475)]), (213, leaf 17607), (214, branch [(0, leaf 16472), (2, leaf 16476)]), (215, branch [(0, leaf 16477), (1, leaf 16478), (2, leaf 16479)]), (231, leaf 17608), (242, branch [(0, leaf 16472), (2, leaf 16473)]), (243, branch [(0, leaf 16474), (2, leaf 16475)]), (246, branch [(0, leaf 16472), (2, leaf 16476)]), (247, branch [(0, leaf 16477), (1, leaf 16478), (2, leaf 16479)]), (250, leaf 17609), (251, leaf 17610), (255, leaf 17611)],
  branch [(0, leaf 17612), (1, leaf 17613), (3, leaf 17614), (7, leaf 17615), (15, leaf 17548), (128, leaf 17009)],
  branch [(0, leaf 17616), (1, leaf 17553), (3, leaf 17554), (7, leaf 17555), (15, leaf 17548), (128, leaf 17617)],
  branch [(0, leaf 17618), (1, leaf 17573), (3, leaf 17574), (7, leaf 17575), (15, leaf 17576), (128, leaf 17619)],
  branch [(0, leaf 17601), (2, leaf 17578), (3, leaf 17546), (7, leaf 17547), (15, leaf 17548), (128, leaf 17620)],
  branch [(0, leaf 17621), (1, leaf 17622), (2, leaf 17623), (3, leaf 17624)],
  branch [(0, leaf 17625), (1, leaf 17626), (2, leaf 17627), (3, leaf 17624)],
  branch [(0, leaf 17628), (1, leaf 17629), (2, leaf 17630), (3, leaf 17624)],
  branch [(0, leaf 17631), (1, leaf 17632), (2, leaf 17627), (3, leaf 17633), (7, leaf 17634), (15, leaf 17635)],
  branch [(0, leaf 17636), (1, leaf 17637), (2, leaf 17627), (3, leaf 17638), (7, leaf 17639)],
  branch [(0, leaf 17640), (1, leaf 17641), (2, leaf 17642), (3, leaf 17624)],
  branch [(0, leaf 16871), (1, leaf 17622), (2, leaf 17643), (3, leaf 17624)],
  branch [(0, leaf 17644), (1, leaf 17629), (2, leaf 17630), (3, leaf 17624)],
  branch [(0, leaf 17645), (1, leaf 17622), (2, leaf 17646), (3, leaf 17624)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 5 8 (catalog8 i) (roots.getD (i - 3456) (leaf 0))

private theorem checked3456_3460 (i : Nat) (hl : 3456 ≤ i) (hh : i < 3460) :
    checkRoot i = true :=
  checkBlock_sound (start := 3456) (count := 4) (by decide +kernel) i hl hh
private theorem checked3460_3464 (i : Nat) (hl : 3460 ≤ i) (hh : i < 3464) :
    checkRoot i = true :=
  checkBlock_sound (start := 3460) (count := 4) (by decide +kernel) i hl hh
private theorem checked3456_3464 (i : Nat) (hl : 3456 ≤ i) (hh : i < 3464) :
    checkRoot i = true :=
  replay_split checked3456_3460 checked3460_3464 i hl hh
private theorem checked3464_3468 (i : Nat) (hl : 3464 ≤ i) (hh : i < 3468) :
    checkRoot i = true :=
  checkBlock_sound (start := 3464) (count := 4) (by decide +kernel) i hl hh
private theorem checked3468_3472 (i : Nat) (hl : 3468 ≤ i) (hh : i < 3472) :
    checkRoot i = true :=
  checkBlock_sound (start := 3468) (count := 4) (by decide +kernel) i hl hh
private theorem checked3464_3472 (i : Nat) (hl : 3464 ≤ i) (hh : i < 3472) :
    checkRoot i = true :=
  replay_split checked3464_3468 checked3468_3472 i hl hh
private theorem checked3456_3472 (i : Nat) (hl : 3456 ≤ i) (hh : i < 3472) :
    checkRoot i = true :=
  replay_split checked3456_3464 checked3464_3472 i hl hh
private theorem checked3472_3476 (i : Nat) (hl : 3472 ≤ i) (hh : i < 3476) :
    checkRoot i = true :=
  checkBlock_sound (start := 3472) (count := 4) (by decide +kernel) i hl hh
private theorem checked3476_3480 (i : Nat) (hl : 3476 ≤ i) (hh : i < 3480) :
    checkRoot i = true :=
  checkBlock_sound (start := 3476) (count := 4) (by decide +kernel) i hl hh
private theorem checked3472_3480 (i : Nat) (hl : 3472 ≤ i) (hh : i < 3480) :
    checkRoot i = true :=
  replay_split checked3472_3476 checked3476_3480 i hl hh
private theorem checked3480_3484 (i : Nat) (hl : 3480 ≤ i) (hh : i < 3484) :
    checkRoot i = true :=
  checkBlock_sound (start := 3480) (count := 4) (by decide +kernel) i hl hh
private theorem checked3484_3488 (i : Nat) (hl : 3484 ≤ i) (hh : i < 3488) :
    checkRoot i = true :=
  checkBlock_sound (start := 3484) (count := 4) (by decide +kernel) i hl hh
private theorem checked3480_3488 (i : Nat) (hl : 3480 ≤ i) (hh : i < 3488) :
    checkRoot i = true :=
  replay_split checked3480_3484 checked3484_3488 i hl hh
private theorem checked3472_3488 (i : Nat) (hl : 3472 ≤ i) (hh : i < 3488) :
    checkRoot i = true :=
  replay_split checked3472_3480 checked3480_3488 i hl hh
private theorem checked3456_3488 (i : Nat) (hl : 3456 ≤ i) (hh : i < 3488) :
    checkRoot i = true :=
  replay_split checked3456_3472 checked3472_3488 i hl hh
private theorem checked3488_3492 (i : Nat) (hl : 3488 ≤ i) (hh : i < 3492) :
    checkRoot i = true :=
  checkBlock_sound (start := 3488) (count := 4) (by decide +kernel) i hl hh
private theorem checked3492_3496 (i : Nat) (hl : 3492 ≤ i) (hh : i < 3496) :
    checkRoot i = true :=
  checkBlock_sound (start := 3492) (count := 4) (by decide +kernel) i hl hh
private theorem checked3488_3496 (i : Nat) (hl : 3488 ≤ i) (hh : i < 3496) :
    checkRoot i = true :=
  replay_split checked3488_3492 checked3492_3496 i hl hh
private theorem checked3496_3500 (i : Nat) (hl : 3496 ≤ i) (hh : i < 3500) :
    checkRoot i = true :=
  checkBlock_sound (start := 3496) (count := 4) (by decide +kernel) i hl hh
private theorem checked3500_3504 (i : Nat) (hl : 3500 ≤ i) (hh : i < 3504) :
    checkRoot i = true :=
  checkBlock_sound (start := 3500) (count := 4) (by decide +kernel) i hl hh
private theorem checked3496_3504 (i : Nat) (hl : 3496 ≤ i) (hh : i < 3504) :
    checkRoot i = true :=
  replay_split checked3496_3500 checked3500_3504 i hl hh
private theorem checked3488_3504 (i : Nat) (hl : 3488 ≤ i) (hh : i < 3504) :
    checkRoot i = true :=
  replay_split checked3488_3496 checked3496_3504 i hl hh
private theorem checked3504_3508 (i : Nat) (hl : 3504 ≤ i) (hh : i < 3508) :
    checkRoot i = true :=
  checkBlock_sound (start := 3504) (count := 4) (by decide +kernel) i hl hh
private theorem checked3508_3512 (i : Nat) (hl : 3508 ≤ i) (hh : i < 3512) :
    checkRoot i = true :=
  checkBlock_sound (start := 3508) (count := 4) (by decide +kernel) i hl hh
private theorem checked3504_3512 (i : Nat) (hl : 3504 ≤ i) (hh : i < 3512) :
    checkRoot i = true :=
  replay_split checked3504_3508 checked3508_3512 i hl hh
private theorem checked3512_3516 (i : Nat) (hl : 3512 ≤ i) (hh : i < 3516) :
    checkRoot i = true :=
  checkBlock_sound (start := 3512) (count := 4) (by decide +kernel) i hl hh
private theorem checked3516_3520 (i : Nat) (hl : 3516 ≤ i) (hh : i < 3520) :
    checkRoot i = true :=
  checkBlock_sound (start := 3516) (count := 4) (by decide +kernel) i hl hh
private theorem checked3512_3520 (i : Nat) (hl : 3512 ≤ i) (hh : i < 3520) :
    checkRoot i = true :=
  replay_split checked3512_3516 checked3516_3520 i hl hh
private theorem checked3504_3520 (i : Nat) (hl : 3504 ≤ i) (hh : i < 3520) :
    checkRoot i = true :=
  replay_split checked3504_3512 checked3512_3520 i hl hh
private theorem checked3488_3520 (i : Nat) (hl : 3488 ≤ i) (hh : i < 3520) :
    checkRoot i = true :=
  replay_split checked3488_3504 checked3504_3520 i hl hh
private theorem checked3456_3520 (i : Nat) (hl : 3456 ≤ i) (hh : i < 3520) :
    checkRoot i = true :=
  replay_split checked3456_3488 checked3488_3520 i hl hh
private theorem checked3520_3524 (i : Nat) (hl : 3520 ≤ i) (hh : i < 3524) :
    checkRoot i = true :=
  checkBlock_sound (start := 3520) (count := 4) (by decide +kernel) i hl hh
private theorem checked3524_3528 (i : Nat) (hl : 3524 ≤ i) (hh : i < 3528) :
    checkRoot i = true :=
  checkBlock_sound (start := 3524) (count := 4) (by decide +kernel) i hl hh
private theorem checked3520_3528 (i : Nat) (hl : 3520 ≤ i) (hh : i < 3528) :
    checkRoot i = true :=
  replay_split checked3520_3524 checked3524_3528 i hl hh
private theorem checked3528_3532 (i : Nat) (hl : 3528 ≤ i) (hh : i < 3532) :
    checkRoot i = true :=
  checkBlock_sound (start := 3528) (count := 4) (by decide +kernel) i hl hh
private theorem checked3532_3536 (i : Nat) (hl : 3532 ≤ i) (hh : i < 3536) :
    checkRoot i = true :=
  checkBlock_sound (start := 3532) (count := 4) (by decide +kernel) i hl hh
private theorem checked3528_3536 (i : Nat) (hl : 3528 ≤ i) (hh : i < 3536) :
    checkRoot i = true :=
  replay_split checked3528_3532 checked3532_3536 i hl hh
private theorem checked3520_3536 (i : Nat) (hl : 3520 ≤ i) (hh : i < 3536) :
    checkRoot i = true :=
  replay_split checked3520_3528 checked3528_3536 i hl hh
private theorem checked3536_3540 (i : Nat) (hl : 3536 ≤ i) (hh : i < 3540) :
    checkRoot i = true :=
  checkBlock_sound (start := 3536) (count := 4) (by decide +kernel) i hl hh
private theorem checked3540_3544 (i : Nat) (hl : 3540 ≤ i) (hh : i < 3544) :
    checkRoot i = true :=
  checkBlock_sound (start := 3540) (count := 4) (by decide +kernel) i hl hh
private theorem checked3536_3544 (i : Nat) (hl : 3536 ≤ i) (hh : i < 3544) :
    checkRoot i = true :=
  replay_split checked3536_3540 checked3540_3544 i hl hh
private theorem checked3544_3548 (i : Nat) (hl : 3544 ≤ i) (hh : i < 3548) :
    checkRoot i = true :=
  checkBlock_sound (start := 3544) (count := 4) (by decide +kernel) i hl hh
private theorem checked3548_3552 (i : Nat) (hl : 3548 ≤ i) (hh : i < 3552) :
    checkRoot i = true :=
  checkBlock_sound (start := 3548) (count := 4) (by decide +kernel) i hl hh
private theorem checked3544_3552 (i : Nat) (hl : 3544 ≤ i) (hh : i < 3552) :
    checkRoot i = true :=
  replay_split checked3544_3548 checked3548_3552 i hl hh
private theorem checked3536_3552 (i : Nat) (hl : 3536 ≤ i) (hh : i < 3552) :
    checkRoot i = true :=
  replay_split checked3536_3544 checked3544_3552 i hl hh
private theorem checked3520_3552 (i : Nat) (hl : 3520 ≤ i) (hh : i < 3552) :
    checkRoot i = true :=
  replay_split checked3520_3536 checked3536_3552 i hl hh
private theorem checked3552_3556 (i : Nat) (hl : 3552 ≤ i) (hh : i < 3556) :
    checkRoot i = true :=
  checkBlock_sound (start := 3552) (count := 4) (by decide +kernel) i hl hh
private theorem checked3556_3560 (i : Nat) (hl : 3556 ≤ i) (hh : i < 3560) :
    checkRoot i = true :=
  checkBlock_sound (start := 3556) (count := 4) (by decide +kernel) i hl hh
private theorem checked3552_3560 (i : Nat) (hl : 3552 ≤ i) (hh : i < 3560) :
    checkRoot i = true :=
  replay_split checked3552_3556 checked3556_3560 i hl hh
private theorem checked3560_3564 (i : Nat) (hl : 3560 ≤ i) (hh : i < 3564) :
    checkRoot i = true :=
  checkBlock_sound (start := 3560) (count := 4) (by decide +kernel) i hl hh
private theorem checked3564_3568 (i : Nat) (hl : 3564 ≤ i) (hh : i < 3568) :
    checkRoot i = true :=
  checkBlock_sound (start := 3564) (count := 4) (by decide +kernel) i hl hh
private theorem checked3560_3568 (i : Nat) (hl : 3560 ≤ i) (hh : i < 3568) :
    checkRoot i = true :=
  replay_split checked3560_3564 checked3564_3568 i hl hh
private theorem checked3552_3568 (i : Nat) (hl : 3552 ≤ i) (hh : i < 3568) :
    checkRoot i = true :=
  replay_split checked3552_3560 checked3560_3568 i hl hh
private theorem checked3568_3572 (i : Nat) (hl : 3568 ≤ i) (hh : i < 3572) :
    checkRoot i = true :=
  checkBlock_sound (start := 3568) (count := 4) (by decide +kernel) i hl hh
private theorem checked3572_3576 (i : Nat) (hl : 3572 ≤ i) (hh : i < 3576) :
    checkRoot i = true :=
  checkBlock_sound (start := 3572) (count := 4) (by decide +kernel) i hl hh
private theorem checked3568_3576 (i : Nat) (hl : 3568 ≤ i) (hh : i < 3576) :
    checkRoot i = true :=
  replay_split checked3568_3572 checked3572_3576 i hl hh
private theorem checked3576_3580 (i : Nat) (hl : 3576 ≤ i) (hh : i < 3580) :
    checkRoot i = true :=
  checkBlock_sound (start := 3576) (count := 4) (by decide +kernel) i hl hh
private theorem checked3580_3584 (i : Nat) (hl : 3580 ≤ i) (hh : i < 3584) :
    checkRoot i = true :=
  checkBlock_sound (start := 3580) (count := 4) (by decide +kernel) i hl hh
private theorem checked3576_3584 (i : Nat) (hl : 3576 ≤ i) (hh : i < 3584) :
    checkRoot i = true :=
  replay_split checked3576_3580 checked3580_3584 i hl hh
private theorem checked3568_3584 (i : Nat) (hl : 3568 ≤ i) (hh : i < 3584) :
    checkRoot i = true :=
  replay_split checked3568_3576 checked3576_3584 i hl hh
private theorem checked3552_3584 (i : Nat) (hl : 3552 ≤ i) (hh : i < 3584) :
    checkRoot i = true :=
  replay_split checked3552_3568 checked3568_3584 i hl hh
private theorem checked3520_3584 (i : Nat) (hl : 3520 ≤ i) (hh : i < 3584) :
    checkRoot i = true :=
  replay_split checked3520_3552 checked3552_3584 i hl hh
private theorem checked3456_3584 (i : Nat) (hl : 3456 ≤ i) (hh : i < 3584) :
    checkRoot i = true :=
  replay_split checked3456_3520 checked3520_3584 i hl hh

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 3456 ≤ i)
    (hh : i < 3584) : AllExtensions (HasWitness edges) 8 (catalog8 i) 5 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked3456_3584 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots3456
