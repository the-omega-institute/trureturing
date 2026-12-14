/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Roots2176
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen
   digest: Check the extension trees for catalog roots starting at 2176. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots2176

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

open YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 5) := #[
  branch [(0, leaf 12103), (1, leaf 11494), (2, leaf 11981), (17, leaf 11495), (81, leaf 11496), (209, branch [(0, leaf 14462), (1, leaf 14660)]), (211, leaf 11443), (213, leaf 11497), (215, leaf 11444), (217, branch [(0, leaf 14462), (1, leaf 14464)]), (223, leaf 12104), (241, branch [(0, leaf 14462), (1, leaf 14660)]), (249, branch [(0, leaf 14462), (1, leaf 14464)]), (255, leaf 11519)],
  branch [(0, leaf 11506), (1, leaf 11488), (3, leaf 12165), (7, leaf 12166), (15, leaf 12167), (31, leaf 12168), (63, leaf 12169), (127, leaf 12054), (128, leaf 12170), (255, leaf 11519)],
  branch [(0, leaf 12171), (1, leaf 12172), (17, leaf 12173), (81, leaf 11496), (128, leaf 12174), (209, branch [(0, leaf 14687), (1, leaf 14688)]), (211, leaf 12134), (213, leaf 12175), (215, leaf 12135), (217, leaf 12176), (223, leaf 12137), (241, branch [(0, leaf 14687), (1, leaf 14688)]), (255, leaf 11519)],
  branch [(0, leaf 12177), (1, leaf 11441), (3, leaf 11457), (7, leaf 11458), (15, leaf 11459), (31, leaf 12052), (63, leaf 12053), (127, leaf 12054), (128, leaf 12178), (255, leaf 11519)],
  branch [(0, leaf 12159), (1, leaf 12179), (17, leaf 12180), (81, leaf 12149), (83, leaf 12150), (87, leaf 12151), (95, leaf 12066), (127, leaf 12070), (128, leaf 12160), (129, leaf 12181), (145, leaf 12182), (209, branch [(0, leaf 14689), (1, leaf 14679), (2, leaf 14690)]), (211, branch [(0, leaf 14691), (1, leaf 14692), (2, leaf 14690)]), (213, branch [(0, leaf 14689), (1, leaf 14693), (2, leaf 14690)]), (215, branch [(0, leaf 14694), (1, leaf 14695), (2, leaf 14690)]), (241, branch [(0, leaf 14689), (1, leaf 14679), (2, leaf 14690)]), (243, branch [(0, leaf 14691), (1, leaf 14692), (2, leaf 14690)]), (245, branch [(0, leaf 14689), (1, leaf 14693), (2, leaf 14690)]), (247, branch [(0, leaf 14694), (1, leaf 14695), (2, leaf 14690)]), (249, leaf 12152), (251, leaf 12153), (255, leaf 11521)],
  branch [(0, leaf 12183), (1, leaf 12154), (17, leaf 12155), (81, leaf 11496), (128, leaf 12184), (209, branch [(0, leaf 14685), (1, leaf 14654)]), (211, leaf 11468), (213, leaf 12156), (215, leaf 11475), (217, leaf 12116), (223, leaf 12074), (241, branch [(0, leaf 14685), (1, leaf 14654)]), (255, leaf 11519)],
  branch [(0, leaf 12185), (128, branch [(0, leaf 14696), (1, leaf 14697), (2, leaf 14698), (3, leaf 14699), (7, leaf 14700), (15, leaf 14701), (31, leaf 14702), (63, leaf 14703), (127, leaf 14704), (255, leaf 14705), (511, leaf 14706)]), (129, branch [(0, leaf 14707), (1, leaf 14708), (3, leaf 14709), (7, leaf 14710)]), (130, leaf 11519), (132, leaf 11520), (136, leaf 11521), (144, branch [(0, leaf 14711), (1, leaf 14712), (3, leaf 14713)]), (145, branch [(0, leaf 14707), (1, leaf 14714), (3, leaf 14713)]), (160, branch [(0, leaf 14696), (1, leaf 14697), (2, leaf 14698), (3, leaf 14699), (7, leaf 14700), (15, leaf 14701), (31, leaf 14702), (63, leaf 14703), (127, leaf 14704), (255, leaf 14705), (511, leaf 14706)]), (161, branch [(0, leaf 14707), (1, leaf 14708), (3, leaf 14709), (7, leaf 14710)]), (176, branch [(0, leaf 14711), (1, leaf 14712), (3, leaf 14713)]), (177, branch [(0, leaf 14707), (1, leaf 14714), (3, leaf 14713)]), (192, branch [(0, leaf 14715), (1, leaf 14716), (3, leaf 14717)]), (193, branch [(0, leaf 14707), (1, leaf 14708), (3, leaf 14717)]), (208, branch [(0, leaf 14711), (1, leaf 14718), (3, leaf 14719)]), (209, branch [(0, leaf 14707), (1, leaf 14720), (3, leaf 14719)]), (224, branch [(0, leaf 14715), (1, leaf 14716), (3, leaf 14717)]), (225, branch [(0, leaf 14707), (1, leaf 14708), (3, leaf 14717)]), (240, branch [(0, leaf 14711), (1, leaf 14718), (3, leaf 14719)]), (241, branch [(0, leaf 14707), (1, leaf 14720), (3, leaf 14719)])],
  branch [(0, leaf 12186), (1, leaf 12187), (2, leaf 12188), (3, leaf 12189), (7, leaf 12190), (15, leaf 12191), (31, leaf 12192), (63, leaf 12193), (127, leaf 12194), (255, leaf 12195)],
  branch [(0, leaf 12196), (1, leaf 12197), (2, leaf 12198), (3, leaf 12199), (7, leaf 12200), (15, leaf 12201), (31, leaf 12202)],
  branch [(0, leaf 12203), (1, leaf 12204), (2, leaf 12205), (3, leaf 12206), (7, leaf 12207), (15, leaf 12208), (31, leaf 12209)],
  branch [(0, leaf 12210), (1, leaf 12211), (2, leaf 12212), (3, leaf 12213), (7, leaf 12214), (15, leaf 12215), (31, leaf 12216)],
  branch [(0, leaf 12217), (1, leaf 12204), (2, leaf 12205), (3, leaf 12206), (7, leaf 12207), (15, leaf 12208), (31, leaf 12218), (63, leaf 12219), (127, leaf 12220), (255, leaf 12221)],
  branch [(0, leaf 12222), (1, leaf 12223), (2, leaf 12224), (3, leaf 12225), (7, leaf 12226), (15, leaf 12227), (31, leaf 12209)],
  branch [(0, leaf 12228), (1, leaf 12187), (2, leaf 12188), (3, leaf 12229), (7, leaf 12230), (15, leaf 12231), (31, leaf 12232)],
  branch [(0, leaf 12233), (1, leaf 12197), (2, leaf 12198), (3, leaf 12199), (7, leaf 12200), (15, leaf 12201), (31, leaf 12202)],
  branch [(0, leaf 12234), (1, leaf 12204), (2, leaf 12205), (3, leaf 12206), (7, leaf 12207), (15, leaf 12208), (31, leaf 12209)],
  branch [(0, leaf 12235), (1, leaf 12211), (2, leaf 12236), (3, leaf 12237)],
  branch [(0, leaf 12186), (1, leaf 12187), (2, leaf 12188), (3, leaf 12238), (7, leaf 12239), (15, leaf 12240), (31, leaf 12241)],
  branch [(0, leaf 12196), (1, leaf 12197), (2, leaf 12198), (3, leaf 12199), (7, leaf 12200), (15, leaf 12201), (31, leaf 12202)],
  branch [(0, leaf 12203), (1, leaf 12204), (2, leaf 12205), (3, leaf 12206), (7, leaf 12207), (15, leaf 12208), (31, leaf 12209)],
  branch [(0, leaf 12210), (1, leaf 12211), (2, leaf 12212), (3, leaf 12242), (7, leaf 12243), (15, leaf 12244)],
  branch [(0, leaf 12217), (1, leaf 12204), (2, leaf 12205), (3, leaf 12206), (7, leaf 12207), (15, leaf 12208), (31, leaf 12218), (63, leaf 12219), (127, leaf 12220), (255, leaf 12221)],
  branch [(0, leaf 12245), (1, leaf 12246), (3, leaf 12247), (7, leaf 12248), (15, leaf 12249), (31, leaf 12209), (128, leaf 12250)],
  branch [(0, leaf 12251), (1, leaf 12223), (3, leaf 12225), (7, leaf 12226), (15, leaf 12227), (31, leaf 12209), (128, leaf 12252)],
  branch [(0, leaf 12253), (1, leaf 12187), (3, leaf 12229), (7, leaf 12230), (15, leaf 12231), (31, leaf 12232), (128, leaf 12254)],
  branch [(0, leaf 12255), (1, leaf 12197), (3, leaf 12199), (7, leaf 12200), (15, leaf 12201), (31, leaf 12202), (128, leaf 12256)],
  branch [(0, leaf 12257), (1, leaf 12204), (3, leaf 12206), (7, leaf 12207), (15, leaf 12208), (31, leaf 12209), (128, leaf 12258)],
  branch [(0, leaf 12259), (2, leaf 12260), (3, leaf 12237), (128, leaf 12261)],
  branch [(0, leaf 12262), (128, branch [(0, leaf 14721), (1, leaf 14722), (3, leaf 14723)]), (129, branch [(0, leaf 14724), (1, leaf 14725), (3, leaf 14726)]), (130, leaf 12221), (132, leaf 12263), (136, leaf 12264), (144, branch [(0, leaf 14727), (1, leaf 14728)]), (145, leaf 12195), (160, branch [(0, leaf 14729), (1, leaf 14730), (3, leaf 14731)]), (161, branch [(0, leaf 14724), (1, leaf 14725), (3, leaf 14726)]), (176, branch [(0, leaf 14727), (1, leaf 12524)]), (192, branch [(0, leaf 14732), (1, leaf 14733), (3, leaf 14734)]), (193, branch [(0, leaf 14724), (1, leaf 14725), (3, leaf 14726)]), (208, branch [(0, leaf 14727), (1, leaf 14735)]), (224, branch [(0, leaf 14729), (1, leaf 14730), (3, leaf 14731)]), (225, branch [(0, leaf 14724), (1, leaf 14725), (3, leaf 14726)]), (240, branch [(0, leaf 14727), (1, leaf 12524)])],
  branch [(0, leaf 12265), (1, leaf 12266), (2, leaf 12267), (3, leaf 12268), (5, leaf 12269), (6, leaf 12270), (7, leaf 10931), (11, leaf 12271), (13, leaf 12272), (14, leaf 10791), (15, leaf 12273), (23, leaf 10933), (31, leaf 12274), (63, leaf 12275), (87, leaf 10934), (127, leaf 12276), (215, leaf 12277), (255, leaf 12278)],
  branch [(0, leaf 12279), (1, leaf 10947), (2, leaf 12280), (3, leaf 12281), (7, leaf 12282), (15, leaf 12283)],
  branch [(0, leaf 10924), (1, leaf 10859), (2, leaf 10860), (3, leaf 12284), (7, leaf 12285), (15, leaf 12286), (31, leaf 12287)],
  branch [(0, leaf 10926), (1, leaf 12266), (2, leaf 10928), (3, leaf 12268), (5, leaf 12269), (6, leaf 12270), (7, leaf 10931), (11, leaf 12271), (13, leaf 12272), (14, leaf 10791), (15, leaf 12273), (23, leaf 10933), (31, leaf 12274), (63, leaf 12275), (87, leaf 10934), (127, leaf 12276), (215, leaf 12277), (255, leaf 12278)],
  branch [(0, leaf 10935), (1, leaf 10947), (2, leaf 10880), (3, leaf 12288), (7, leaf 12289), (15, leaf 12283)],
  branch [(0, leaf 12265), (1, leaf 12290), (2, leaf 12267), (3, leaf 12291), (6, leaf 12292), (7, leaf 12293), (17, leaf 12294), (19, leaf 12295), (22, leaf 12296), (23, leaf 10959), (71, leaf 10957), (81, leaf 12297), (83, leaf 12298), (86, leaf 12299), (87, leaf 12300), (151, leaf 12301), (199, leaf 12302), (209, branch [(0, leaf 14736), (1, leaf 14737)]), (211, branch [(0, leaf 14738), (1, leaf 14739)]), (213, branch [(0, leaf 14736), (1, leaf 12534)]), (214, leaf 12303), (215, branch [(0, leaf 14740), (1, leaf 14741), (2, leaf 14742)]), (217, leaf 12304), (219, leaf 12305), (223, leaf 12274), (241, branch [(0, leaf 14736), (1, leaf 14737)]), (243, branch [(0, leaf 14738), (1, leaf 14739)]), (245, branch [(0, leaf 14736), (1, leaf 12534)]), (247, branch [(0, leaf 14740), (1, leaf 14741), (2, leaf 14742)]), (255, leaf 12278)],
  branch [(0, leaf 12306), (1, leaf 10947), (3, leaf 12307), (7, leaf 12308), (15, leaf 12283), (128, leaf 10950)],
  branch [(0, leaf 12309), (1, leaf 12310), (17, leaf 12311), (19, leaf 12281), (23, leaf 12282), (31, leaf 12283), (128, leaf 12312)],
  branch [(0, leaf 12313), (1, leaf 10859), (3, leaf 12284), (7, leaf 12285), (15, leaf 12286), (31, leaf 12287), (128, leaf 10954)],
  branch [(0, leaf 12299), (1, leaf 10957), (17, leaf 10959), (81, leaf 12297), (83, leaf 12298), (87, leaf 12300), (128, leaf 12303), (129, leaf 12302), (145, leaf 12301), (209, branch [(0, leaf 14743), (1, leaf 12555), (2, leaf 14742)]), (211, branch [(0, leaf 14744), (1, leaf 14745), (2, leaf 14742)]), (213, branch [(0, leaf 14743), (1, leaf 12558), (2, leaf 14742)]), (215, branch [(0, leaf 14746), (1, leaf 14747), (2, leaf 14742)]), (217, leaf 12304), (219, leaf 12305), (223, leaf 12274), (241, branch [(0, leaf 14743), (1, leaf 12555), (2, leaf 14742)]), (243, branch [(0, leaf 14744), (1, leaf 14745), (2, leaf 14742)]), (245, branch [(0, leaf 14743), (1, leaf 12558), (2, leaf 14742)]), (247, branch [(0, leaf 14746), (1, leaf 14747), (2, leaf 14742)]), (255, leaf 12278)],
  branch [(0, leaf 12314), (1, leaf 12315), (17, leaf 12316), (19, leaf 12288), (23, leaf 12289), (31, leaf 12283), (128, leaf 10968)],
  branch [(0, leaf 12300), (128, branch [(0, leaf 14328), (1, leaf 14329), (3, leaf 14748)]), (129, branch [(0, leaf 14333), (1, leaf 14749), (3, leaf 14750)]), (130, leaf 12317), (132, leaf 12318), (136, leaf 12278), (144, branch [(0, leaf 14355), (1, leaf 14356)]), (145, leaf 12319), (160, branch [(0, leaf 14359), (1, leaf 14360), (3, leaf 14751)]), (161, branch [(0, leaf 14333), (1, leaf 14749), (3, leaf 14750)]), (176, branch [(0, leaf 14355), (1, leaf 14363)]), (192, branch [(0, leaf 14364), (1, leaf 14365), (3, leaf 14752)]), (193, branch [(0, leaf 14333), (1, leaf 14749), (3, leaf 14750)]), (208, branch [(0, leaf 14355), (1, leaf 14368)]), (224, branch [(0, leaf 14359), (1, leaf 14360), (3, leaf 14751)]), (225, branch [(0, leaf 14333), (1, leaf 14749), (3, leaf 14750)]), (240, branch [(0, leaf 14355), (1, leaf 14363)])],
  branch [(0, leaf 11044), (1, leaf 11120), (2, leaf 10980), (3, leaf 12320), (7, leaf 12321), (15, leaf 12322)],
  branch [(0, leaf 11049), (1, leaf 11120), (2, leaf 10996), (3, leaf 12323), (7, leaf 12324)],
  branch [(0, leaf 12325), (1, leaf 11113), (2, leaf 12326), (3, leaf 12327)],
  branch [(0, leaf 11101), (1, leaf 11120), (2, leaf 12328), (3, leaf 12327)],
  branch [(0, leaf 11107), (1, leaf 12329), (2, leaf 11039), (3, leaf 12330), (7, leaf 12331), (15, leaf 12332), (31, leaf 12333)],
  branch [(0, leaf 11111), (1, leaf 11120), (2, leaf 10980), (3, leaf 12320), (7, leaf 12321), (15, leaf 12322)],
  branch [(0, leaf 11112), (1, leaf 11120), (2, leaf 10996), (3, leaf 12323), (7, leaf 12324)],
  branch [(0, leaf 10762), (1, leaf 11113), (2, leaf 12326), (3, leaf 12327)],
  branch [(0, leaf 11044), (1, leaf 10983), (2, leaf 10980), (17, leaf 12334), (19, leaf 12320), (23, leaf 12321), (31, leaf 12322)],
  branch [(0, leaf 11049), (1, leaf 12335), (2, leaf 10996), (17, leaf 12336), (19, leaf 12323), (23, leaf 12324)],
  branch [(0, leaf 12325), (1, leaf 12337), (2, leaf 12326), (17, leaf 12338), (19, leaf 12327)],
  branch [(0, leaf 11119), (1, leaf 11120), (3, leaf 12327), (128, leaf 11124)],
  branch [(0, leaf 12339), (1, leaf 12340), (17, leaf 12341), (19, leaf 12327), (128, leaf 12342)],
  branch [(0, leaf 11127), (1, leaf 12329), (3, leaf 12330), (7, leaf 12331), (15, leaf 12332), (31, leaf 12333), (128, leaf 11128)],
  branch [(0, leaf 11129), (1, leaf 10983), (17, leaf 12334), (19, leaf 12320), (23, leaf 12321), (31, leaf 12322), (128, leaf 11130)],
  branch [(0, leaf 11131), (1, leaf 12335), (17, leaf 12336), (19, leaf 12323), (23, leaf 12324), (128, leaf 11132)],
  branch [(0, leaf 12343), (1, leaf 12337), (17, leaf 12338), (19, leaf 12327), (128, leaf 12344)],
  branch [(0, leaf 12345), (128, branch [(0, leaf 14753), (1, leaf 14754), (3, leaf 14755)]), (129, branch [(0, leaf 14756), (1, leaf 14757), (3, leaf 14758)]), (130, leaf 12346), (132, leaf 12347), (136, leaf 12348), (144, branch [(0, leaf 14759), (1, leaf 14379)]), (145, leaf 12349), (160, branch [(0, leaf 14760), (1, leaf 14761), (3, leaf 14755)]), (161, branch [(0, leaf 14756), (1, leaf 14757), (3, leaf 14758)]), (176, branch [(0, leaf 14759), (1, leaf 14383)]), (192, branch [(0, leaf 14762), (1, leaf 14763), (3, leaf 14755)]), (193, branch [(0, leaf 14756), (1, leaf 14757), (3, leaf 14758)]), (208, branch [(0, leaf 14759), (1, leaf 14387)]), (224, branch [(0, leaf 14760), (1, leaf 14761), (3, leaf 14755)]), (225, branch [(0, leaf 14756), (1, leaf 14757), (3, leaf 14758)]), (240, branch [(0, leaf 14759), (1, leaf 14383)])],
  branch [(0, leaf 12350), (1, leaf 10921), (2, leaf 10886), (3, leaf 12351), (7, leaf 12352), (15, leaf 12353), (31, leaf 12354)],
  branch [(0, leaf 12355), (1, leaf 12356), (2, leaf 12357), (3, leaf 12358), (5, leaf 12359), (6, leaf 11767), (7, leaf 12360), (11, leaf 12361), (13, leaf 12362), (14, leaf 12363), (15, leaf 12364), (23, leaf 10873), (31, leaf 12365), (55, leaf 12366), (63, leaf 12367), (119, leaf 12368), (127, leaf 12369), (247, leaf 12370), (255, leaf 12371)],
  branch [(0, leaf 12372), (1, leaf 10825), (2, leaf 10886), (3, leaf 12373), (7, leaf 12374), (15, leaf 12375)],
  branch [(0, leaf 12376), (1, leaf 10921), (2, leaf 10886), (3, leaf 12377), (7, leaf 12378), (15, leaf 12379)],
  branch [(0, leaf 10920), (1, leaf 10921), (2, leaf 10886), (3, leaf 12380), (7, leaf 12381), (15, leaf 12379)],
  branch [(0, leaf 12382), (1, leaf 10947), (2, leaf 10938), (3, leaf 12351), (7, leaf 12352), (15, leaf 12353), (31, leaf 12354)],
  branch [(0, leaf 12383), (1, leaf 12384), (2, leaf 12385), (3, leaf 12386), (5, leaf 12387), (6, leaf 12388), (7, leaf 10932), (15, leaf 12364), (31, leaf 12365), (35, leaf 12389), (37, leaf 12390), (38, leaf 12391), (39, leaf 10933), (63, leaf 12367), (99, leaf 12392), (101, leaf 12393), (102, leaf 10946), (103, leaf 10934), (127, leaf 12369), (227, leaf 12394), (229, leaf 12395), (230, leaf 12396), (231, leaf 12397), (255, leaf 12371)],
  branch [(0, leaf 12398), (1, leaf 10825), (2, leaf 10938), (3, leaf 12373), (7, leaf 12374), (15, leaf 12375)],
  branch [(0, leaf 10937), (1, leaf 10947), (2, leaf 10938), (3, leaf 12377), (7, leaf 12378), (15, leaf 12379)],
  branch [(0, leaf 12350), (1, leaf 10921), (2, leaf 10886), (3, leaf 12351), (7, leaf 12352), (15, leaf 12353), (31, leaf 12354)],
  branch [(0, leaf 12355), (1, leaf 12356), (2, leaf 12357), (3, leaf 12399), (5, leaf 12400), (6, leaf 12401), (7, leaf 12366), (15, leaf 12364), (27, leaf 12361), (29, leaf 12362), (31, leaf 12365), (62, leaf 12363), (63, leaf 12367), (71, leaf 12368), (127, leaf 12369), (199, leaf 12370), (255, leaf 12371)],
  branch [(0, leaf 12372), (1, leaf 10825), (2, leaf 10886), (3, leaf 12373), (7, leaf 12374), (15, leaf 12375)],
  branch [(0, leaf 12376), (1, leaf 10921), (2, leaf 10886), (3, leaf 12377), (7, leaf 12378), (15, leaf 12379)],
  branch [(0, leaf 12402), (2, leaf 12403), (4, leaf 12404), (6, leaf 12405), (32, leaf 12406), (34, leaf 12407), (36, leaf 12408), (38, leaf 10959), (70, leaf 12409), (96, leaf 12410), (98, leaf 12411), (100, leaf 12412), (102, leaf 12413), (166, leaf 12414), (198, leaf 12415), (224, leaf 12416), (226, branch [(0, leaf 14764), (2, leaf 14765)]), (227, branch [(0, leaf 14766), (1, leaf 14767), (2, leaf 14768)]), (228, branch [(0, leaf 14769), (4, leaf 14770)]), (229, branch [(0, leaf 14771), (1, leaf 14772), (4, leaf 14773)]), (230, branch [(0, leaf 14774), (2, leaf 14775), (4, leaf 14776), (32, leaf 14777)]), (231, branch [(0, leaf 14774), (2, leaf 14778), (4, leaf 14779), (32, leaf 14780)]), (234, leaf 12417), (235, leaf 12418), (237, leaf 12419), (239, leaf 12364), (242, branch [(0, leaf 14764), (2, leaf 14781)]), (243, branch [(0, leaf 14766), (1, leaf 14782), (2, leaf 14783)]), (244, branch [(0, leaf 14769), (4, leaf 14784)]), (245, branch [(0, leaf 14771), (1, leaf 14785), (4, leaf 14786)]), (246, branch [(0, leaf 14774), (2, leaf 14775), (4, leaf 14776), (32, leaf 14777)]), (247, branch [(0, leaf 14774), (2, leaf 14778), (4, leaf 14779), (32, leaf 14780)]), (255, leaf 12371)],
  branch [(0, leaf 12420), (1, leaf 12421), (2, leaf 12422), (3, leaf 12423), (5, leaf 12424), (7, leaf 12425), (23, leaf 12426), (34, leaf 12427), (35, leaf 12428), (37, leaf 12429), (39, leaf 12430), (87, leaf 12431), (98, leaf 12432), (99, leaf 12433), (101, leaf 12434), (103, leaf 12435), (111, leaf 12436), (127, leaf 12369), (167, leaf 12437), (215, leaf 12438), (226, branch [(0, leaf 14787), (2, leaf 14788)]), (227, branch [(0, leaf 14789), (2, leaf 14790)]), (229, leaf 12439), (230, branch [(0, leaf 14787), (2, leaf 14791)]), (231, branch [(0, leaf 14792), (1, leaf 14793), (2, leaf 14794)]), (242, branch [(0, leaf 14787), (2, leaf 14795)]), (243, branch [(0, leaf 14789), (2, leaf 14790)]), (246, branch [(0, leaf 14787), (2, leaf 14791)]), (247, branch [(0, leaf 14792), (1, leaf 14793), (2, leaf 14794)]), (250, leaf 12440), (251, leaf 12441), (255, leaf 12371)],
  branch [(0, leaf 12442), (2, leaf 12443), (4, leaf 12444), (6, leaf 11837), (32, leaf 12445), (34, leaf 12446), (36, leaf 12447), (38, leaf 12448), (70, leaf 12449), (96, leaf 12450), (98, leaf 12451), (100, leaf 12452), (102, leaf 12413), (166, leaf 12453), (198, leaf 12454), (224, leaf 12455), (226, branch [(0, leaf 14796), (2, leaf 14797)]), (227, branch [(0, leaf 14798), (2, leaf 14799)]), (228, branch [(0, leaf 14800), (4, leaf 14801)]), (229, branch [(0, leaf 14802), (4, leaf 14803)]), (230, branch [(0, leaf 14804), (2, leaf 14805), (4, leaf 14806), (32, leaf 14807)]), (231, branch [(0, leaf 14804), (2, leaf 14808), (4, leaf 14809), (32, leaf 14810)]), (234, leaf 12456), (235, leaf 12457), (237, leaf 12458), (239, leaf 12459), (242, branch [(0, leaf 14796), (2, leaf 14811)]), (243, branch [(0, leaf 14798), (2, leaf 14799)]), (244, branch [(0, leaf 14800), (4, leaf 14812)]), (245, branch [(0, leaf 14802), (4, leaf 14803)]), (246, branch [(0, leaf 14804), (2, leaf 14805), (4, leaf 14806), (32, leaf 14807)]), (247, branch [(0, leaf 14804), (2, leaf 14808), (4, leaf 14809), (32, leaf 14810)]), (255, leaf 12371)],
  branch [(0, leaf 10946), (1, leaf 10947), (3, leaf 12460), (7, leaf 12461), (15, leaf 12379), (128, leaf 10950)],
  branch [(0, leaf 12462), (1, leaf 10921), (3, leaf 12380), (7, leaf 12381), (15, leaf 12379), (128, leaf 10952)],
  branch [(0, leaf 12463), (2, leaf 12464), (3, leaf 12351), (4, leaf 12465), (5, leaf 12466), (7, leaf 12352), (15, leaf 12353), (31, leaf 12354), (128, leaf 12467)],
  branch [(0, leaf 12410), (2, leaf 12409), (34, leaf 10959), (98, leaf 12411), (100, leaf 12412), (102, leaf 12413), (128, leaf 12416), (130, leaf 12415), (162, leaf 12414), (226, branch [(0, leaf 14764), (2, leaf 14813)]), (227, branch [(0, leaf 14766), (1, leaf 14814), (2, leaf 14815)]), (228, branch [(0, leaf 14769), (4, leaf 14816)]), (229, branch [(0, leaf 14771), (1, leaf 14817), (4, leaf 14818)]), (230, branch [(0, leaf 14819), (2, leaf 14820), (4, leaf 14821), (32, leaf 14777)]), (231, branch [(0, leaf 14822), (2, leaf 14823), (4, leaf 14824), (32, leaf 14780)]), (234, leaf 12417), (235, leaf 12418), (237, leaf 12419), (239, leaf 12364), (242, branch [(0, leaf 14764), (2, leaf 14781)]), (243, branch [(0, leaf 14766), (1, leaf 14814), (2, leaf 14815)]), (244, branch [(0, leaf 14769), (4, leaf 14784)]), (245, branch [(0, leaf 14771), (1, leaf 14817), (4, leaf 14818)]), (246, branch [(0, leaf 14819), (2, leaf 14820), (4, leaf 14821), (32, leaf 14777)]), (247, branch [(0, leaf 14822), (2, leaf 14823), (4, leaf 14824), (32, leaf 14780)]), (255, leaf 12371)],
  branch [(0, leaf 12434), (2, leaf 12468), (3, leaf 12373), (7, leaf 12374), (15, leaf 12375), (128, leaf 12469)],
  branch [(0, leaf 12450), (2, leaf 12470), (3, leaf 12377), (4, leaf 12471), (5, leaf 12472), (7, leaf 12378), (15, leaf 12379), (128, leaf 12473)],
  branch [(0, leaf 12413), (128, branch [(0, leaf 14825), (1, leaf 14826), (3, leaf 14827), (7, leaf 14828)]), (129, branch [(0, leaf 14829), (1, leaf 14334), (3, leaf 14830), (7, leaf 14831)]), (130, leaf 12474), (132, leaf 12475), (136, leaf 12371), (144, branch [(0, leaf 14832), (1, leaf 14833), (3, leaf 14834), (7, leaf 14835)]), (145, leaf 10833), (160, branch [(0, leaf 14836), (1, leaf 14837), (3, leaf 14838)]), (161, branch [(0, leaf 14829), (1, leaf 14334), (3, leaf 14838)]), (176, branch [(0, leaf 14832), (1, leaf 14839)]), (192, branch [(0, leaf 14840), (1, leaf 14841), (3, leaf 14842)]), (193, branch [(0, leaf 14829), (1, leaf 14334), (3, leaf 14842)]), (208, branch [(0, leaf 14832), (1, leaf 14843)]), (224, branch [(0, leaf 14836), (1, leaf 14837), (3, leaf 14838)]), (225, branch [(0, leaf 14829), (1, leaf 14334), (3, leaf 14838)]), (240, branch [(0, leaf 14832), (1, leaf 14839)])],
  branch [(0, leaf 12476), (1, leaf 11038), (2, leaf 11103), (3, leaf 12477), (7, leaf 12478), (15, leaf 12479), (31, leaf 12480)],
  branch [(0, leaf 12481), (1, leaf 12482), (2, leaf 11103), (3, leaf 11045), (7, leaf 11046), (15, leaf 11047), (31, leaf 11048)],
  branch [(0, leaf 12483), (1, leaf 10995), (2, leaf 11103), (3, leaf 11050), (7, leaf 11051), (15, leaf 11052), (31, leaf 11053)],
  branch [(0, leaf 11054), (1, leaf 11055), (2, leaf 11002), (3, leaf 11023), (7, leaf 11024), (15, leaf 11025), (31, leaf 11056)],
  branch [(0, leaf 11057), (1, leaf 11058), (2, leaf 11059), (3, leaf 12477), (7, leaf 12484)],
  branch [(0, leaf 11101), (1, leaf 11102), (2, leaf 11103), (3, leaf 11104), (7, leaf 11105), (15, leaf 11106), (31, leaf 11056)],
  branch [(0, leaf 12485), (1, leaf 11038), (2, leaf 12486), (3, leaf 11108), (7, leaf 11109), (15, leaf 11110), (31, leaf 11021)],
  branch [(0, leaf 12487), (1, leaf 12482), (2, leaf 12486), (3, leaf 11045), (7, leaf 11046), (15, leaf 11047), (31, leaf 11048)],
  branch [(0, leaf 12488), (1, leaf 10995), (2, leaf 12486), (3, leaf 11050), (7, leaf 11051), (15, leaf 11052), (31, leaf 11053)],
  branch [(0, leaf 10762), (1, leaf 11113), (2, leaf 11002), (3, leaf 11023), (7, leaf 11024), (15, leaf 11025), (31, leaf 11056)],
  branch [(0, leaf 11114), (1, leaf 11058), (2, leaf 11115), (3, leaf 11018), (7, leaf 11082)],
  branch [(0, leaf 12476), (1, leaf 11038), (2, leaf 11103), (3, leaf 11116), (7, leaf 11117), (15, leaf 11118), (31, leaf 11095)],
  branch [(0, leaf 12481), (1, leaf 12482), (2, leaf 11103), (3, leaf 11045), (7, leaf 11046), (15, leaf 11047), (31, leaf 11048)],
  branch [(0, leaf 12483), (1, leaf 10995), (2, leaf 11103), (3, leaf 11050), (7, leaf 11051), (15, leaf 11052), (31, leaf 11053)],
  branch [(0, leaf 11054), (1, leaf 11055), (2, leaf 11002), (3, leaf 11023), (7, leaf 11024), (15, leaf 11025), (31, leaf 11056)],
  branch [(0, leaf 11057), (1, leaf 11058), (2, leaf 11059), (3, leaf 11097), (7, leaf 11098), (15, leaf 11100)],
  branch [(0, leaf 12489), (2, leaf 12490), (3, leaf 11064), (7, leaf 11065), (15, leaf 11066), (31, leaf 11067), (63, leaf 11068), (64, leaf 12491), (127, leaf 11008), (255, leaf 11009)],
  branch [(0, leaf 12492), (1, leaf 10995), (2, leaf 12493), (3, leaf 11085), (7, leaf 11086), (15, leaf 11087), (31, leaf 11088), (63, leaf 11089), (127, leaf 11090), (255, leaf 11091)],
  branch [(0, leaf 11071), (1, leaf 11072), (2, leaf 11002), (3, leaf 11003), (7, leaf 11004), (15, leaf 11005), (31, leaf 11021)],
  branch [(0, leaf 12494), (1, leaf 10995), (2, leaf 12495), (3, leaf 11050), (7, leaf 11051), (15, leaf 11052), (31, leaf 11075), (63, leaf 11076), (127, leaf 11028), (255, leaf 11029)],
  branch [(0, leaf 11000), (1, leaf 12496), (2, leaf 11002), (3, leaf 11023), (7, leaf 11024), (15, leaf 11025), (31, leaf 11048)],
  branch [(0, leaf 12497), (1, leaf 11058), (2, leaf 11138), (3, leaf 11018), (7, leaf 11019), (15, leaf 11030)],
  branch [(0, leaf 10693), (1, leaf 11010), (2, leaf 11002), (3, leaf 11023), (7, leaf 11024), (15, leaf 11025), (31, leaf 11053)],
  branch [(0, leaf 12498), (1, leaf 11058), (2, leaf 12499), (3, leaf 11097), (7, leaf 11098), (15, leaf 11099)],
  branch [(0, leaf 10640), (1, leaf 10988), (2, leaf 10989), (3, leaf 11018), (7, leaf 11082)],
  branch [(0, leaf 11119), (1, leaf 11120), (3, leaf 11121), (7, leaf 11122), (15, leaf 11123), (31, leaf 11056), (128, leaf 11124)],
  branch [(0, leaf 11125), (1, leaf 11102), (3, leaf 11104), (7, leaf 11105), (15, leaf 11106), (31, leaf 11056), (128, leaf 11126)],
  branch [(0, leaf 12500), (2, leaf 12501), (3, leaf 11108), (7, leaf 11109), (15, leaf 11110), (31, leaf 11021), (128, leaf 12502)],
  branch [(0, leaf 12503), (2, leaf 12504), (3, leaf 11045), (7, leaf 11046), (15, leaf 11047), (31, leaf 11048), (64, leaf 12505), (128, leaf 12506), (129, leaf 12482)],
  branch [(0, leaf 12507), (2, leaf 12495), (3, leaf 11050), (7, leaf 11051), (15, leaf 11052), (31, leaf 11053), (128, leaf 12508)],
  branch [(0, leaf 11133), (1, leaf 11134), (5, leaf 12509), (7, leaf 11024), (15, leaf 11025), (31, leaf 11056), (128, leaf 11136)],
  branch [(0, leaf 11137), (2, leaf 11138), (3, leaf 11018), (7, leaf 11082), (128, leaf 11139)],
  branch [(0, leaf 11140), (128, branch [(0, leaf 14370), (1, leaf 14371), (3, leaf 14372), (7, leaf 14373)]), (129, branch [(0, leaf 14374), (1, leaf 14375), (3, leaf 14376), (7, leaf 14377)]), (130, leaf 11029), (132, leaf 12510), (136, leaf 12511), (144, branch [(0, leaf 14378), (1, leaf 14844)]), (145, leaf 10987), (160, branch [(0, leaf 14380), (1, leaf 14381), (3, leaf 14382)]), (161, branch [(0, leaf 14374), (1, leaf 14375), (3, leaf 14382)]), (176, branch [(0, leaf 14378), (1, leaf 14845)]), (192, branch [(0, leaf 14384), (1, leaf 14385), (3, leaf 14386)]), (193, branch [(0, leaf 14374), (1, leaf 14375), (3, leaf 14386)]), (208, branch [(0, leaf 14378), (1, leaf 14846)]), (224, branch [(0, leaf 14380), (1, leaf 14381), (3, leaf 14382)]), (225, branch [(0, leaf 14374), (1, leaf 14375), (3, leaf 14382)]), (240, branch [(0, leaf 14378), (1, leaf 14845)])],
  branch [(0, leaf 12512), (1, leaf 11214), (2, leaf 11215), (3, leaf 12513), (7, leaf 12514), (15, leaf 12515), (31, leaf 12516)],
  branch [(0, leaf 12517), (1, leaf 11214), (2, leaf 11215), (3, leaf 11181), (7, leaf 11182), (15, leaf 11183), (31, leaf 11184), (63, leaf 10737), (127, leaf 11174), (255, leaf 11175)],
  branch [(0, leaf 12518), (1, leaf 11186), (2, leaf 11215), (3, leaf 12519), (7, leaf 12520)],
  branch [(0, leaf 11213), (1, leaf 11214), (2, leaf 11215), (3, leaf 12521)],
  branch [(0, leaf 12522), (1, leaf 10765), (2, leaf 12017), (3, leaf 12513), (7, leaf 12514), (15, leaf 12515), (31, leaf 12516)],
  branch [(0, leaf 12523), (1, leaf 10765), (2, leaf 12017), (3, leaf 11181), (7, leaf 11182), (15, leaf 11183), (31, leaf 11184), (63, leaf 10737), (127, leaf 11174), (255, leaf 11175)],
  branch [(0, leaf 12524), (1, leaf 11186), (2, leaf 12017), (3, leaf 12519), (7, leaf 12520)],
  branch [(0, leaf 12512), (1, leaf 11214), (2, leaf 11215), (3, leaf 12513), (7, leaf 12514), (15, leaf 12515), (31, leaf 12516)],
  branch [(0, leaf 12517), (1, leaf 11214), (2, leaf 11215), (3, leaf 11181), (7, leaf 11182), (15, leaf 11183), (31, leaf 11184), (63, leaf 10737), (127, leaf 11174), (255, leaf 11175)],
  branch [(0, leaf 12518), (1, leaf 11186), (2, leaf 11215), (3, leaf 12519), (7, leaf 12520)],
  branch [(0, leaf 12525), (2, leaf 12526), (3, leaf 11190), (4, leaf 12527), (5, leaf 12528), (7, leaf 11191), (15, leaf 11192), (31, leaf 11193), (32, leaf 12529)],
  branch [(0, leaf 12530), (2, leaf 12531), (3, leaf 12519), (4, leaf 12532), (7, leaf 12533), (15, leaf 12534), (31, leaf 12535)],
  branch [(0, leaf 12536), (2, leaf 12537), (3, leaf 12538), (4, leaf 12539), (5, leaf 12540), (7, leaf 12541), (15, leaf 12542), (31, leaf 12543), (32, leaf 12544)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 5 8 (catalog8 i) (roots.getD (i - 2176) (leaf 0))

private theorem checked2176_2180 (i : Nat) (hl : 2176 ≤ i) (hh : i < 2180) :
    checkRoot i = true :=
  checkBlock_sound (start := 2176) (count := 4) (by decide +kernel) i hl hh
private theorem checked2180_2184 (i : Nat) (hl : 2180 ≤ i) (hh : i < 2184) :
    checkRoot i = true :=
  checkBlock_sound (start := 2180) (count := 4) (by decide +kernel) i hl hh
private theorem checked2176_2184 (i : Nat) (hl : 2176 ≤ i) (hh : i < 2184) :
    checkRoot i = true :=
  replay_split checked2176_2180 checked2180_2184 i hl hh
private theorem checked2184_2188 (i : Nat) (hl : 2184 ≤ i) (hh : i < 2188) :
    checkRoot i = true :=
  checkBlock_sound (start := 2184) (count := 4) (by decide +kernel) i hl hh
private theorem checked2188_2192 (i : Nat) (hl : 2188 ≤ i) (hh : i < 2192) :
    checkRoot i = true :=
  checkBlock_sound (start := 2188) (count := 4) (by decide +kernel) i hl hh
private theorem checked2184_2192 (i : Nat) (hl : 2184 ≤ i) (hh : i < 2192) :
    checkRoot i = true :=
  replay_split checked2184_2188 checked2188_2192 i hl hh
private theorem checked2176_2192 (i : Nat) (hl : 2176 ≤ i) (hh : i < 2192) :
    checkRoot i = true :=
  replay_split checked2176_2184 checked2184_2192 i hl hh
private theorem checked2192_2196 (i : Nat) (hl : 2192 ≤ i) (hh : i < 2196) :
    checkRoot i = true :=
  checkBlock_sound (start := 2192) (count := 4) (by decide +kernel) i hl hh
private theorem checked2196_2200 (i : Nat) (hl : 2196 ≤ i) (hh : i < 2200) :
    checkRoot i = true :=
  checkBlock_sound (start := 2196) (count := 4) (by decide +kernel) i hl hh
private theorem checked2192_2200 (i : Nat) (hl : 2192 ≤ i) (hh : i < 2200) :
    checkRoot i = true :=
  replay_split checked2192_2196 checked2196_2200 i hl hh
private theorem checked2200_2204 (i : Nat) (hl : 2200 ≤ i) (hh : i < 2204) :
    checkRoot i = true :=
  checkBlock_sound (start := 2200) (count := 4) (by decide +kernel) i hl hh
private theorem checked2204_2208 (i : Nat) (hl : 2204 ≤ i) (hh : i < 2208) :
    checkRoot i = true :=
  checkBlock_sound (start := 2204) (count := 4) (by decide +kernel) i hl hh
private theorem checked2200_2208 (i : Nat) (hl : 2200 ≤ i) (hh : i < 2208) :
    checkRoot i = true :=
  replay_split checked2200_2204 checked2204_2208 i hl hh
private theorem checked2192_2208 (i : Nat) (hl : 2192 ≤ i) (hh : i < 2208) :
    checkRoot i = true :=
  replay_split checked2192_2200 checked2200_2208 i hl hh
private theorem checked2176_2208 (i : Nat) (hl : 2176 ≤ i) (hh : i < 2208) :
    checkRoot i = true :=
  replay_split checked2176_2192 checked2192_2208 i hl hh
private theorem checked2208_2212 (i : Nat) (hl : 2208 ≤ i) (hh : i < 2212) :
    checkRoot i = true :=
  checkBlock_sound (start := 2208) (count := 4) (by decide +kernel) i hl hh
private theorem checked2212_2216 (i : Nat) (hl : 2212 ≤ i) (hh : i < 2216) :
    checkRoot i = true :=
  checkBlock_sound (start := 2212) (count := 4) (by decide +kernel) i hl hh
private theorem checked2208_2216 (i : Nat) (hl : 2208 ≤ i) (hh : i < 2216) :
    checkRoot i = true :=
  replay_split checked2208_2212 checked2212_2216 i hl hh
private theorem checked2216_2220 (i : Nat) (hl : 2216 ≤ i) (hh : i < 2220) :
    checkRoot i = true :=
  checkBlock_sound (start := 2216) (count := 4) (by decide +kernel) i hl hh
private theorem checked2220_2224 (i : Nat) (hl : 2220 ≤ i) (hh : i < 2224) :
    checkRoot i = true :=
  checkBlock_sound (start := 2220) (count := 4) (by decide +kernel) i hl hh
private theorem checked2216_2224 (i : Nat) (hl : 2216 ≤ i) (hh : i < 2224) :
    checkRoot i = true :=
  replay_split checked2216_2220 checked2220_2224 i hl hh
private theorem checked2208_2224 (i : Nat) (hl : 2208 ≤ i) (hh : i < 2224) :
    checkRoot i = true :=
  replay_split checked2208_2216 checked2216_2224 i hl hh
private theorem checked2224_2228 (i : Nat) (hl : 2224 ≤ i) (hh : i < 2228) :
    checkRoot i = true :=
  checkBlock_sound (start := 2224) (count := 4) (by decide +kernel) i hl hh
private theorem checked2228_2232 (i : Nat) (hl : 2228 ≤ i) (hh : i < 2232) :
    checkRoot i = true :=
  checkBlock_sound (start := 2228) (count := 4) (by decide +kernel) i hl hh
private theorem checked2224_2232 (i : Nat) (hl : 2224 ≤ i) (hh : i < 2232) :
    checkRoot i = true :=
  replay_split checked2224_2228 checked2228_2232 i hl hh
private theorem checked2232_2236 (i : Nat) (hl : 2232 ≤ i) (hh : i < 2236) :
    checkRoot i = true :=
  checkBlock_sound (start := 2232) (count := 4) (by decide +kernel) i hl hh
private theorem checked2236_2240 (i : Nat) (hl : 2236 ≤ i) (hh : i < 2240) :
    checkRoot i = true :=
  checkBlock_sound (start := 2236) (count := 4) (by decide +kernel) i hl hh
private theorem checked2232_2240 (i : Nat) (hl : 2232 ≤ i) (hh : i < 2240) :
    checkRoot i = true :=
  replay_split checked2232_2236 checked2236_2240 i hl hh
private theorem checked2224_2240 (i : Nat) (hl : 2224 ≤ i) (hh : i < 2240) :
    checkRoot i = true :=
  replay_split checked2224_2232 checked2232_2240 i hl hh
private theorem checked2208_2240 (i : Nat) (hl : 2208 ≤ i) (hh : i < 2240) :
    checkRoot i = true :=
  replay_split checked2208_2224 checked2224_2240 i hl hh
private theorem checked2176_2240 (i : Nat) (hl : 2176 ≤ i) (hh : i < 2240) :
    checkRoot i = true :=
  replay_split checked2176_2208 checked2208_2240 i hl hh
private theorem checked2240_2244 (i : Nat) (hl : 2240 ≤ i) (hh : i < 2244) :
    checkRoot i = true :=
  checkBlock_sound (start := 2240) (count := 4) (by decide +kernel) i hl hh
private theorem checked2244_2248 (i : Nat) (hl : 2244 ≤ i) (hh : i < 2248) :
    checkRoot i = true :=
  checkBlock_sound (start := 2244) (count := 4) (by decide +kernel) i hl hh
private theorem checked2240_2248 (i : Nat) (hl : 2240 ≤ i) (hh : i < 2248) :
    checkRoot i = true :=
  replay_split checked2240_2244 checked2244_2248 i hl hh
private theorem checked2248_2252 (i : Nat) (hl : 2248 ≤ i) (hh : i < 2252) :
    checkRoot i = true :=
  checkBlock_sound (start := 2248) (count := 4) (by decide +kernel) i hl hh
private theorem checked2252_2256 (i : Nat) (hl : 2252 ≤ i) (hh : i < 2256) :
    checkRoot i = true :=
  checkBlock_sound (start := 2252) (count := 4) (by decide +kernel) i hl hh
private theorem checked2248_2256 (i : Nat) (hl : 2248 ≤ i) (hh : i < 2256) :
    checkRoot i = true :=
  replay_split checked2248_2252 checked2252_2256 i hl hh
private theorem checked2240_2256 (i : Nat) (hl : 2240 ≤ i) (hh : i < 2256) :
    checkRoot i = true :=
  replay_split checked2240_2248 checked2248_2256 i hl hh
private theorem checked2256_2260 (i : Nat) (hl : 2256 ≤ i) (hh : i < 2260) :
    checkRoot i = true :=
  checkBlock_sound (start := 2256) (count := 4) (by decide +kernel) i hl hh
private theorem checked2260_2264 (i : Nat) (hl : 2260 ≤ i) (hh : i < 2264) :
    checkRoot i = true :=
  checkBlock_sound (start := 2260) (count := 4) (by decide +kernel) i hl hh
private theorem checked2256_2264 (i : Nat) (hl : 2256 ≤ i) (hh : i < 2264) :
    checkRoot i = true :=
  replay_split checked2256_2260 checked2260_2264 i hl hh
private theorem checked2264_2268 (i : Nat) (hl : 2264 ≤ i) (hh : i < 2268) :
    checkRoot i = true :=
  checkBlock_sound (start := 2264) (count := 4) (by decide +kernel) i hl hh
private theorem checked2268_2272 (i : Nat) (hl : 2268 ≤ i) (hh : i < 2272) :
    checkRoot i = true :=
  checkBlock_sound (start := 2268) (count := 4) (by decide +kernel) i hl hh
private theorem checked2264_2272 (i : Nat) (hl : 2264 ≤ i) (hh : i < 2272) :
    checkRoot i = true :=
  replay_split checked2264_2268 checked2268_2272 i hl hh
private theorem checked2256_2272 (i : Nat) (hl : 2256 ≤ i) (hh : i < 2272) :
    checkRoot i = true :=
  replay_split checked2256_2264 checked2264_2272 i hl hh
private theorem checked2240_2272 (i : Nat) (hl : 2240 ≤ i) (hh : i < 2272) :
    checkRoot i = true :=
  replay_split checked2240_2256 checked2256_2272 i hl hh
private theorem checked2272_2276 (i : Nat) (hl : 2272 ≤ i) (hh : i < 2276) :
    checkRoot i = true :=
  checkBlock_sound (start := 2272) (count := 4) (by decide +kernel) i hl hh
private theorem checked2276_2280 (i : Nat) (hl : 2276 ≤ i) (hh : i < 2280) :
    checkRoot i = true :=
  checkBlock_sound (start := 2276) (count := 4) (by decide +kernel) i hl hh
private theorem checked2272_2280 (i : Nat) (hl : 2272 ≤ i) (hh : i < 2280) :
    checkRoot i = true :=
  replay_split checked2272_2276 checked2276_2280 i hl hh
private theorem checked2280_2284 (i : Nat) (hl : 2280 ≤ i) (hh : i < 2284) :
    checkRoot i = true :=
  checkBlock_sound (start := 2280) (count := 4) (by decide +kernel) i hl hh
private theorem checked2284_2288 (i : Nat) (hl : 2284 ≤ i) (hh : i < 2288) :
    checkRoot i = true :=
  checkBlock_sound (start := 2284) (count := 4) (by decide +kernel) i hl hh
private theorem checked2280_2288 (i : Nat) (hl : 2280 ≤ i) (hh : i < 2288) :
    checkRoot i = true :=
  replay_split checked2280_2284 checked2284_2288 i hl hh
private theorem checked2272_2288 (i : Nat) (hl : 2272 ≤ i) (hh : i < 2288) :
    checkRoot i = true :=
  replay_split checked2272_2280 checked2280_2288 i hl hh
private theorem checked2288_2292 (i : Nat) (hl : 2288 ≤ i) (hh : i < 2292) :
    checkRoot i = true :=
  checkBlock_sound (start := 2288) (count := 4) (by decide +kernel) i hl hh
private theorem checked2292_2296 (i : Nat) (hl : 2292 ≤ i) (hh : i < 2296) :
    checkRoot i = true :=
  checkBlock_sound (start := 2292) (count := 4) (by decide +kernel) i hl hh
private theorem checked2288_2296 (i : Nat) (hl : 2288 ≤ i) (hh : i < 2296) :
    checkRoot i = true :=
  replay_split checked2288_2292 checked2292_2296 i hl hh
private theorem checked2296_2300 (i : Nat) (hl : 2296 ≤ i) (hh : i < 2300) :
    checkRoot i = true :=
  checkBlock_sound (start := 2296) (count := 4) (by decide +kernel) i hl hh
private theorem checked2300_2304 (i : Nat) (hl : 2300 ≤ i) (hh : i < 2304) :
    checkRoot i = true :=
  checkBlock_sound (start := 2300) (count := 4) (by decide +kernel) i hl hh
private theorem checked2296_2304 (i : Nat) (hl : 2296 ≤ i) (hh : i < 2304) :
    checkRoot i = true :=
  replay_split checked2296_2300 checked2300_2304 i hl hh
private theorem checked2288_2304 (i : Nat) (hl : 2288 ≤ i) (hh : i < 2304) :
    checkRoot i = true :=
  replay_split checked2288_2296 checked2296_2304 i hl hh
private theorem checked2272_2304 (i : Nat) (hl : 2272 ≤ i) (hh : i < 2304) :
    checkRoot i = true :=
  replay_split checked2272_2288 checked2288_2304 i hl hh
private theorem checked2240_2304 (i : Nat) (hl : 2240 ≤ i) (hh : i < 2304) :
    checkRoot i = true :=
  replay_split checked2240_2272 checked2272_2304 i hl hh
private theorem checked2176_2304 (i : Nat) (hl : 2176 ≤ i) (hh : i < 2304) :
    checkRoot i = true :=
  replay_split checked2176_2240 checked2240_2304 i hl hh

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 2176 ≤ i)
    (hh : i < 2304) : AllExtensions (HasWitness edges) 8 (catalog8 i) 5 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked2176_2304 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots2176
