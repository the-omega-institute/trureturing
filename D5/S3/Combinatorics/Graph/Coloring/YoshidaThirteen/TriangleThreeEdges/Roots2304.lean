/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Roots2304
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen
   digest: Check the extension trees for catalog roots starting at 2304. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots2304

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

open YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 5) := #[
  branch [(0, leaf 12545), (1, leaf 11186), (2, leaf 12546), (3, leaf 11187), (7, leaf 11188), (15, leaf 11189), (31, leaf 11199), (63, leaf 10675), (127, leaf 11174), (255, leaf 11175)],
  branch [(0, leaf 12547), (1, leaf 11153), (3, leaf 12548), (7, leaf 12520), (128, leaf 12549)],
  branch [(0, leaf 11226), (1, leaf 10765), (3, leaf 12521), (128, leaf 10771)],
  branch [(0, leaf 11227), (1, leaf 11214), (3, leaf 12521), (128, leaf 11228)],
  branch [(0, leaf 12550), (2, leaf 12551), (3, leaf 12513), (4, leaf 12552), (5, leaf 12553), (7, leaf 12514), (15, leaf 12515), (31, leaf 12516), (128, leaf 12554)],
  branch [(0, leaf 12555), (2, leaf 12556), (3, leaf 11181), (4, leaf 12557), (5, leaf 12558), (7, leaf 11182), (15, leaf 11183), (31, leaf 11184), (63, leaf 10737), (127, leaf 11174), (128, leaf 12559), (255, leaf 11175)],
  branch [(0, leaf 12560), (2, leaf 12531), (3, leaf 12519), (7, leaf 12520), (128, leaf 12561)],
  branch [(0, leaf 12562), (128, branch [(0, leaf 14847), (1, leaf 14848), (3, leaf 14849)]), (129, branch [(0, leaf 14850), (1, leaf 14392), (3, leaf 14851)]), (130, leaf 12563), (132, leaf 12564), (136, leaf 12565), (144, branch [(0, leaf 14852), (1, leaf 14853)]), (145, leaf 11148), (160, branch [(0, leaf 14854), (1, leaf 14855), (3, leaf 14849)]), (161, branch [(0, leaf 14850), (1, leaf 14392), (3, leaf 14851)]), (176, branch [(0, leaf 14852), (1, leaf 14856)]), (192, branch [(0, leaf 14857), (1, leaf 14858), (3, leaf 14849)]), (193, branch [(0, leaf 14850), (1, leaf 14392), (3, leaf 14851)]), (208, branch [(0, leaf 14852), (1, leaf 14859)]), (224, branch [(0, leaf 14854), (1, leaf 14855), (3, leaf 14849)]), (225, branch [(0, leaf 14850), (1, leaf 14392), (3, leaf 14851)]), (240, branch [(0, leaf 14852), (1, leaf 14856)])],
  branch [(0, leaf 12566), (1, leaf 11320), (2, leaf 12567), (3, leaf 12568), (5, leaf 11323), (6, leaf 12569), (7, leaf 11325), (11, leaf 11300), (13, leaf 11301), (14, leaf 11538), (15, leaf 11246), (23, leaf 11326), (31, leaf 11248), (55, leaf 11327), (63, leaf 11250), (119, leaf 11307), (127, leaf 11252), (247, leaf 11309), (255, leaf 11254)],
  branch [(0, leaf 12570), (1, leaf 11329), (2, leaf 11374), (3, leaf 11331), (7, leaf 11332), (15, leaf 11333), (31, leaf 11334), (63, leaf 11335), (127, leaf 11291), (255, leaf 11292)],
  branch [(0, leaf 12571), (1, leaf 11329), (2, leaf 11285), (3, leaf 11337), (7, leaf 11338), (15, leaf 11339), (31, leaf 11340), (63, leaf 11341), (127, leaf 11291), (255, leaf 11292)],
  branch [(0, leaf 11373), (1, leaf 11329), (2, leaf 11374), (3, leaf 11375), (7, leaf 11376), (15, leaf 11377), (31, leaf 11378), (63, leaf 11379), (127, leaf 11291), (255, leaf 11292)],
  branch [(0, leaf 11683), (1, leaf 11312), (2, leaf 11600), (3, leaf 11314), (7, leaf 11315), (15, leaf 11316), (31, leaf 11317), (63, leaf 11318), (127, leaf 11291), (255, leaf 11292)],
  branch [(0, leaf 11684), (1, leaf 11320), (2, leaf 12572), (3, leaf 12568), (5, leaf 11323), (6, leaf 12573), (7, leaf 11325), (11, leaf 11300), (13, leaf 11301), (14, leaf 11564), (15, leaf 11246), (23, leaf 11326), (31, leaf 11248), (55, leaf 11327), (63, leaf 11250), (119, leaf 11307), (127, leaf 11252), (247, leaf 11309), (255, leaf 11254)],
  branch [(0, leaf 11557), (1, leaf 11329), (2, leaf 11600), (3, leaf 11331), (7, leaf 11332), (15, leaf 11333), (31, leaf 11334), (63, leaf 11335), (127, leaf 11291), (255, leaf 11292)],
  branch [(0, leaf 11690), (1, leaf 11329), (2, leaf 11285), (3, leaf 11337), (7, leaf 11338), (15, leaf 11339), (31, leaf 11340), (63, leaf 11341), (127, leaf 11291), (255, leaf 11292)],
  branch [(0, leaf 12566), (1, leaf 12574), (2, leaf 12567), (3, leaf 12575), (6, leaf 12576), (7, leaf 12577), (17, leaf 11386), (19, leaf 11387), (22, leaf 12578), (23, leaf 11388), (31, leaf 11248), (47, leaf 11246), (62, leaf 11538), (63, leaf 11250), (81, leaf 12579), (83, leaf 12580), (87, leaf 12581), (127, leaf 11252), (209, branch [(0, leaf 14860), (1, leaf 14861)]), (211, branch [(0, leaf 14862), (1, leaf 14420)]), (213, branch [(0, leaf 14860), (1, leaf 14863)]), (215, branch [(0, leaf 14864), (1, leaf 14423)]), (231, leaf 12582), (241, branch [(0, leaf 14860), (1, leaf 14861)]), (243, branch [(0, leaf 14862), (1, leaf 14420)]), (245, branch [(0, leaf 14860), (1, leaf 14863)]), (246, leaf 12583), (247, branch [(0, leaf 14865), (1, leaf 14423), (2, leaf 14866)]), (249, leaf 11392), (251, leaf 11393), (255, leaf 11254)],
  branch [(0, leaf 12570), (1, leaf 11406), (2, leaf 11374), (17, leaf 11395), (19, leaf 11331), (23, leaf 11332), (31, leaf 11334), (63, leaf 11335), (127, leaf 11291), (255, leaf 11292)],
  branch [(0, leaf 12571), (1, leaf 11396), (2, leaf 11285), (17, leaf 11397), (19, leaf 11337), (23, leaf 11338), (31, leaf 11340), (63, leaf 11341), (127, leaf 11291), (255, leaf 11292)],
  branch [(0, leaf 12584), (1, leaf 12585), (2, leaf 12586), (3, leaf 12587), (4, leaf 12588), (5, leaf 12589), (6, leaf 12590), (7, leaf 12591), (12, leaf 12592), (13, leaf 11360), (14, leaf 12593), (15, leaf 11263), (17, leaf 12594), (19, leaf 12595), (23, leaf 12596), (31, leaf 11265), (63, leaf 11267), (81, leaf 12597), (83, leaf 12598), (87, leaf 12599), (127, leaf 11252), (209, branch [(0, leaf 14867), (1, leaf 14404)]), (211, branch [(0, leaf 14868), (1, leaf 14406)]), (213, branch [(0, leaf 14869), (1, leaf 14870)]), (215, branch [(0, leaf 14871), (1, leaf 14409)]), (226, branch [(0, leaf 14872), (2, leaf 14507)]), (227, branch [(0, leaf 14873), (2, leaf 14874)]), (230, branch [(0, leaf 14875), (2, leaf 12651)]), (231, branch [(0, leaf 14876), (2, leaf 14877)]), (241, branch [(0, leaf 14867), (1, leaf 14404)]), (242, branch [(0, leaf 14872), (2, leaf 14485)]), (243, branch [(0, leaf 14878), (1, leaf 14406), (2, leaf 14874)]), (245, branch [(0, leaf 14869), (1, leaf 14870)]), (246, branch [(0, leaf 14875), (2, leaf 12651)]), (247, branch [(0, leaf 14879), (1, leaf 14409), (2, leaf 14877)]), (251, leaf 11361), (255, leaf 11254)],
  branch [(0, leaf 11568), (1, leaf 12600), (2, leaf 11570), (3, leaf 12601), (6, leaf 12602), (7, leaf 12603), (17, leaf 11365), (19, leaf 11366), (22, leaf 12604), (23, leaf 11367), (31, leaf 11278), (47, leaf 11276), (62, leaf 11275), (63, leaf 11280), (81, leaf 12605), (83, leaf 12606), (87, leaf 12607), (127, leaf 11281), (209, branch [(0, leaf 14880), (1, leaf 14881)]), (211, branch [(0, leaf 14882), (1, leaf 14426)]), (213, branch [(0, leaf 14880), (1, leaf 14883)]), (215, branch [(0, leaf 14884), (1, leaf 14427)]), (231, leaf 12608), (241, branch [(0, leaf 14880), (1, leaf 14881)]), (243, branch [(0, leaf 14882), (1, leaf 14426)]), (245, branch [(0, leaf 14880), (1, leaf 14883)]), (246, leaf 12609), (247, branch [(0, leaf 14885), (1, leaf 14427), (2, leaf 14886)]), (249, leaf 11371), (251, leaf 11372), (255, leaf 11282)],
  branch [(0, leaf 11398), (1, leaf 11329), (3, leaf 11399), (7, leaf 11400), (15, leaf 11401), (31, leaf 11402), (63, leaf 11403), (127, leaf 11291), (128, leaf 11404), (255, leaf 11292)],
  branch [(0, leaf 12610), (1, leaf 11406), (17, leaf 11407), (19, leaf 11375), (23, leaf 11376), (31, leaf 11378), (63, leaf 11379), (127, leaf 11291), (128, leaf 11408), (255, leaf 11292)],
  branch [(0, leaf 12611), (2, leaf 12612), (3, leaf 11314), (7, leaf 11315), (15, leaf 11316), (31, leaf 11317), (63, leaf 11318), (127, leaf 11291), (128, leaf 12613), (255, leaf 11292)],
  branch [(0, leaf 12614), (1, leaf 12615), (2, leaf 12616), (3, leaf 12617), (17, leaf 11413), (81, leaf 12579), (83, leaf 12580), (87, leaf 12618), (102, leaf 12619), (103, leaf 11421), (128, leaf 12620), (129, leaf 12621), (130, leaf 12622), (131, leaf 12623), (145, leaf 11416), (209, branch [(0, leaf 14887), (1, leaf 14861)]), (211, branch [(0, leaf 14888), (1, leaf 14432)]), (213, branch [(0, leaf 14889), (1, leaf 14863)]), (215, branch [(0, leaf 14890), (1, leaf 14435), (2, leaf 14891)]), (217, leaf 11392), (219, leaf 11393), (223, leaf 11248), (226, branch [(0, leaf 14892), (2, leaf 14893)]), (227, branch [(0, leaf 14894), (2, leaf 14895)]), (230, branch [(0, leaf 14896), (2, leaf 14524)]), (231, branch [(0, leaf 14897), (1, leaf 14435), (2, leaf 14898)]), (238, leaf 12624), (239, leaf 11246), (241, branch [(0, leaf 14887), (1, leaf 14861)]), (242, branch [(0, leaf 14892), (2, leaf 14504)]), (243, branch [(0, leaf 14899), (1, leaf 14432), (2, leaf 14895), (4, leaf 12687)]), (245, branch [(0, leaf 14900), (1, leaf 14863), (2, leaf 14901)]), (246, branch [(0, leaf 14902), (2, leaf 14524), (4, leaf 14903)]), (247, branch [(0, leaf 14904), (1, leaf 14435), (2, leaf 14898), (4, leaf 12687)]), (255, leaf 11254)],
  branch [(0, leaf 12625), (1, leaf 12626), (2, leaf 12627), (3, leaf 11331), (7, leaf 11332), (15, leaf 11333), (17, leaf 11395), (31, leaf 11334), (63, leaf 11335), (127, leaf 11291), (128, leaf 12628), (255, leaf 11292)],
  branch [(0, leaf 11747), (1, leaf 11396), (17, leaf 11397), (19, leaf 11337), (23, leaf 11338), (31, leaf 11340), (63, leaf 11341), (127, leaf 11291), (128, leaf 11420), (255, leaf 11292)],
  branch [(0, leaf 11421), (128, branch [(0, leaf 14436), (1, leaf 14437), (3, leaf 14438), (7, leaf 14439), (15, leaf 14440), (31, leaf 14441), (63, leaf 14442), (127, leaf 14443), (255, leaf 14444), (511, leaf 14445)]), (129, branch [(0, leaf 14446), (1, leaf 14447), (3, leaf 14448), (7, leaf 14449)]), (130, leaf 11292), (132, leaf 11422), (136, leaf 11254), (144, branch [(0, leaf 14450), (1, leaf 14541), (3, leaf 14542)]), (145, leaf 11423), (160, branch [(0, leaf 14454), (1, leaf 14455), (3, leaf 14456)]), (161, branch [(0, leaf 14446), (1, leaf 14447), (3, leaf 14456)]), (176, branch [(0, leaf 14450), (1, leaf 14541), (3, leaf 14542)]), (192, branch [(0, leaf 14458), (1, leaf 14459), (3, leaf 14460)]), (193, branch [(0, leaf 14446), (1, leaf 14447), (3, leaf 14460)]), (208, branch [(0, leaf 14450), (1, leaf 14554)]), (224, branch [(0, leaf 14454), (1, leaf 14455), (3, leaf 14456)]), (225, branch [(0, leaf 14446), (1, leaf 14447), (3, leaf 14456)]), (240, branch [(0, leaf 14450), (1, leaf 14554)])],
  branch [(0, leaf 11501), (1, leaf 11425), (2, leaf 12629), (3, leaf 11457), (7, leaf 11458), (15, leaf 11459), (31, leaf 11460)],
  branch [(0, leaf 11502), (1, leaf 11462), (2, leaf 12630), (3, leaf 11464), (7, leaf 11465), (15, leaf 11466)],
  branch [(0, leaf 11467), (1, leaf 11462), (2, leaf 11426), (3, leaf 11468), (7, leaf 11469)],
  branch [(0, leaf 11498), (1, leaf 11462), (2, leaf 11499), (3, leaf 11500)],
  branch [(0, leaf 11501), (1, leaf 11425), (2, leaf 12629), (3, leaf 11457), (7, leaf 11458), (15, leaf 11459), (31, leaf 11460)],
  branch [(0, leaf 11502), (1, leaf 11462), (2, leaf 12630), (3, leaf 11464), (7, leaf 11465), (15, leaf 11466)],
  branch [(0, leaf 11503), (1, leaf 11462), (2, leaf 11426), (3, leaf 11468), (7, leaf 11469)],
  branch [(0, leaf 12631), (1, leaf 11425), (3, leaf 11457), (7, leaf 11458), (15, leaf 11459), (31, leaf 11460), (64, leaf 12632)],
  branch [(0, leaf 12633), (1, leaf 12634), (17, leaf 11505), (19, leaf 11464), (23, leaf 11465), (31, leaf 11466), (64, leaf 12635)],
  branch [(0, leaf 11467), (1, leaf 11492), (2, leaf 11426), (17, leaf 11493), (19, leaf 11468), (23, leaf 11469)],
  branch [(0, leaf 12636), (1, leaf 11425), (3, leaf 11471), (7, leaf 11472), (15, leaf 11473), (64, leaf 12635)],
  branch [(0, leaf 11424), (1, leaf 11492), (2, leaf 11426), (17, leaf 11493), (19, leaf 11483), (23, leaf 11484), (31, leaf 11486), (63, leaf 11487), (127, leaf 11453), (255, leaf 11454)],
  branch [(0, leaf 12637), (1, leaf 11494), (8, leaf 12123), (17, leaf 11495), (81, leaf 11496), (209, branch [(0, leaf 14462), (1, leaf 14463)]), (211, leaf 11443), (213, leaf 11497), (215, leaf 11469), (217, branch [(0, leaf 14462), (1, leaf 14464)]), (241, branch [(0, leaf 14462), (1, leaf 14463)]), (249, branch [(0, leaf 14462), (1, leaf 14464)])],
  branch [(0, leaf 11506), (1, leaf 11462), (3, leaf 11500), (128, leaf 11507)],
  branch [(0, leaf 11508), (1, leaf 11509), (17, leaf 11510), (19, leaf 11500), (128, leaf 11511)],
  branch [(0, leaf 12638), (1, leaf 11425), (3, leaf 11457), (7, leaf 11458), (15, leaf 11459), (31, leaf 11460), (64, leaf 12632), (128, leaf 12639)],
  branch [(0, leaf 12640), (1, leaf 12634), (17, leaf 11505), (19, leaf 11464), (23, leaf 11465), (31, leaf 11466), (64, leaf 12635), (128, leaf 12641)],
  branch [(0, leaf 11516), (1, leaf 11492), (17, leaf 11493), (19, leaf 11468), (23, leaf 11469), (128, leaf 11517)],
  branch [(0, leaf 11518), (128, branch [(0, leaf 14465), (1, leaf 14466), (3, leaf 14467)]), (129, branch [(0, leaf 14468), (1, leaf 14469), (3, leaf 14470)]), (130, leaf 11519), (132, leaf 11520), (136, leaf 11521), (144, branch [(0, leaf 14471), (1, leaf 14472), (3, leaf 14473)]), (145, leaf 11522), (160, branch [(0, leaf 14474), (1, leaf 14475), (3, leaf 14467)]), (161, branch [(0, leaf 14468), (1, leaf 14469), (3, leaf 14470)]), (176, branch [(0, leaf 14471), (1, leaf 14472), (3, leaf 14473)]), (192, branch [(0, leaf 14476), (1, leaf 14477), (3, leaf 14467)]), (193, branch [(0, leaf 14468), (1, leaf 14469), (3, leaf 14470)]), (208, branch [(0, leaf 14471), (1, leaf 14472), (3, leaf 14473)]), (224, branch [(0, leaf 14474), (1, leaf 14475), (3, leaf 14467)]), (225, branch [(0, leaf 14468), (1, leaf 14469), (3, leaf 14470)]), (240, branch [(0, leaf 14471), (1, leaf 14472), (3, leaf 14473)])],
  branch [(0, leaf 12642), (1, leaf 12643), (2, leaf 12644), (3, leaf 12645)],
  branch [(0, leaf 12646), (1, leaf 12643), (3, leaf 12645), (128, leaf 12647)],
  branch [(0, leaf 12648), (64, leaf 12649), (128, leaf 12650), (192, branch [(0, leaf 14905), (1, leaf 14906), (3, leaf 14907)]), (193, branch [(0, leaf 14908), (1, leaf 14909), (3, leaf 14910)]), (194, leaf 12651), (195, leaf 12645), (196, leaf 12652), (197, leaf 12653), (200, leaf 12654), (201, leaf 12655), (208, branch [(0, leaf 14911), (1, leaf 14912)]), (209, leaf 12656), (224, branch [(0, leaf 14913), (1, leaf 14914), (3, leaf 14907)]), (225, branch [(0, leaf 14908), (1, leaf 14909), (3, leaf 14910)]), (240, branch [(0, leaf 14911), (1, leaf 14912)])],
  branch [(0, leaf 12657), (128, branch [(0, leaf 14915), (1, leaf 14916), (3, leaf 14917)]), (129, branch [(0, leaf 14908), (1, leaf 14909), (3, leaf 14910)]), (130, leaf 12658), (132, leaf 12659), (136, leaf 12660), (144, branch [(0, leaf 14911), (1, leaf 14918)]), (145, leaf 12661), (160, branch [(0, leaf 14913), (1, leaf 14914), (3, leaf 14917)]), (161, branch [(0, leaf 14908), (1, leaf 14909), (3, leaf 14910)]), (176, branch [(0, leaf 14911), (1, leaf 12775)]), (192, branch [(0, leaf 14905), (1, leaf 14906), (3, leaf 14917)]), (193, branch [(0, leaf 14908), (1, leaf 14909), (3, leaf 14910)]), (208, branch [(0, leaf 14911), (1, leaf 14919)]), (224, branch [(0, leaf 14913), (1, leaf 14914), (3, leaf 14917)]), (225, branch [(0, leaf 14908), (1, leaf 14909), (3, leaf 14910)]), (240, branch [(0, leaf 14911), (1, leaf 12775)])],
  branch [(0, leaf 12222), (1, leaf 12662), (2, leaf 12663), (3, leaf 12664)],
  branch [(0, leaf 12665), (1, leaf 12246), (2, leaf 12666), (3, leaf 12667), (7, leaf 12668), (15, leaf 12669), (31, leaf 12670)],
  branch [(0, leaf 12671), (1, leaf 12246), (2, leaf 12666), (3, leaf 12672), (7, leaf 12673), (15, leaf 12674), (31, leaf 12202)],
  branch [(0, leaf 12675), (1, leaf 12676), (2, leaf 12666), (3, leaf 12677), (7, leaf 12678)],
  branch [(0, leaf 12235), (1, leaf 12246), (2, leaf 12236), (3, leaf 12664)],
  branch [(0, leaf 12245), (1, leaf 12246), (3, leaf 12664), (128, leaf 12250)],
  branch [(0, leaf 12679), (1, leaf 12662), (3, leaf 12664), (64, leaf 12680), (128, leaf 12681), (130, leaf 12663)],
  branch [(0, leaf 12682), (64, leaf 12683), (128, leaf 12684), (192, branch [(0, leaf 14920), (1, leaf 14921), (3, leaf 14922)]), (193, branch [(0, leaf 14923), (1, leaf 14924), (3, leaf 14925)]), (194, leaf 12685), (195, leaf 12667), (196, leaf 12686), (197, leaf 12687), (199, leaf 12668), (200, leaf 12688), (201, leaf 12689), (207, leaf 12690), (208, branch [(0, leaf 14926), (1, leaf 14927)]), (209, leaf 12691), (224, branch [(0, leaf 14928), (1, leaf 14929), (3, leaf 14922)]), (225, branch [(0, leaf 14923), (1, leaf 14924), (3, leaf 14925)]), (239, leaf 12692), (240, branch [(0, leaf 14926), (1, leaf 14927)])],
  branch [(0, leaf 12693), (2, leaf 12694), (3, leaf 12695), (4, leaf 12696), (5, leaf 12697), (6, leaf 12698), (7, leaf 12699), (15, leaf 12700), (31, leaf 12202), (64, leaf 12701), (128, leaf 12702), (129, leaf 12703)],
  branch [(0, leaf 12704), (2, leaf 12705), (3, leaf 12677), (7, leaf 12678), (64, leaf 12706), (128, leaf 12707), (129, leaf 12676)],
  branch [(0, leaf 12708), (2, leaf 12709), (3, leaf 12664), (4, leaf 12710), (5, leaf 12711), (64, leaf 12712), (128, leaf 12713), (129, leaf 12714)],
  branch [(0, leaf 12715), (128, branch [(0, leaf 14930), (1, leaf 14931), (3, leaf 14932)]), (129, branch [(0, leaf 14923), (1, leaf 14924), (3, leaf 14933)]), (130, leaf 12692), (132, leaf 12716), (136, leaf 12717), (144, branch [(0, leaf 14926), (1, leaf 14934)]), (145, leaf 12718), (160, branch [(0, leaf 14928), (1, leaf 14929), (3, leaf 14932)]), (161, branch [(0, leaf 14923), (1, leaf 14924), (3, leaf 14933)]), (176, branch [(0, leaf 14926), (1, leaf 14935)]), (192, branch [(0, leaf 14920), (1, leaf 14921), (3, leaf 14932)]), (193, branch [(0, leaf 14923), (1, leaf 14924), (3, leaf 14933)]), (208, branch [(0, leaf 14926), (1, leaf 14936)]), (224, branch [(0, leaf 14928), (1, leaf 14929), (3, leaf 14932)]), (225, branch [(0, leaf 14923), (1, leaf 14924), (3, leaf 14933)]), (240, branch [(0, leaf 14926), (1, leaf 14935)])],
  branch [(0, leaf 12719), (1, leaf 10947), (2, leaf 12720), (3, leaf 12721), (7, leaf 12722), (15, leaf 12283)],
  branch [(0, leaf 12723), (1, leaf 12724), (2, leaf 12725), (3, leaf 12726), (5, leaf 12727), (6, leaf 12728), (7, leaf 10933), (15, leaf 12729), (31, leaf 12730), (59, leaf 12271), (61, leaf 12272), (63, leaf 12275), (70, leaf 12306), (71, leaf 10934), (127, leaf 12731), (198, leaf 12732), (199, leaf 12733), (255, leaf 12734)],
  branch [(0, leaf 12306), (1, leaf 10947), (3, leaf 12307), (7, leaf 12308), (15, leaf 12283), (128, leaf 10950)],
  branch [(0, leaf 12735), (1, leaf 12736), (17, leaf 12737), (19, leaf 12721), (23, leaf 12722), (31, leaf 12283), (64, leaf 12738), (128, leaf 12739)],
  branch [(0, leaf 10959), (64, leaf 12740), (128, leaf 12741), (192, branch [(0, leaf 14937), (1, leaf 14938), (2, leaf 14939), (3, leaf 14940)]), (193, branch [(0, leaf 14941), (1, leaf 14942), (2, leaf 14943), (3, leaf 14944)]), (194, branch [(0, leaf 14945), (1, leaf 14946), (2, leaf 14947)]), (195, branch [(0, leaf 14948), (1, leaf 14949), (2, leaf 14950)]), (196, branch [(0, leaf 14945), (1, leaf 14951), (2, leaf 14952)]), (197, branch [(0, leaf 14953), (1, leaf 14954), (2, leaf 14950)]), (198, branch [(0, leaf 14945), (1, leaf 14946), (2, leaf 14947)]), (199, branch [(0, leaf 14955), (1, leaf 14956), (2, leaf 14950)]), (200, leaf 12742), (201, leaf 12743), (203, leaf 12744), (207, leaf 12729), (208, branch [(0, leaf 14937), (1, leaf 14957), (2, leaf 14958)]), (209, branch [(0, leaf 14941), (1, leaf 14959), (2, leaf 14943)]), (210, branch [(0, leaf 14945), (1, leaf 14946), (2, leaf 14947)]), (211, branch [(0, leaf 14948), (1, leaf 14949), (2, leaf 14950)]), (212, branch [(0, leaf 14945), (1, leaf 14951), (2, leaf 14952)]), (213, branch [(0, leaf 14953), (1, leaf 14954), (2, leaf 14950)]), (214, branch [(0, leaf 14945), (1, leaf 14946), (2, leaf 14947)]), (215, branch [(0, leaf 14955), (1, leaf 14960), (2, leaf 14950)]), (223, leaf 12730), (224, branch [(0, leaf 14937), (1, leaf 14961), (2, leaf 14962), (3, leaf 14963)]), (225, branch [(0, leaf 14941), (1, leaf 14942), (2, leaf 14943), (3, leaf 14944)]), (226, branch [(0, leaf 14964), (1, leaf 14946), (2, leaf 14963)]), (227, branch [(0, leaf 14965), (1, leaf 14949), (2, leaf 14966)]), (228, branch [(0, leaf 14967), (1, leaf 14951), (4, leaf 14968)]), (229, branch [(0, leaf 14969), (1, leaf 14954), (4, leaf 14970)]), (230, branch [(0, leaf 14971), (2, leaf 14972), (4, leaf 14973), (32, leaf 14974)]), (231, branch [(0, leaf 14975), (2, leaf 14976), (4, leaf 14977), (32, leaf 14978)]), (240, branch [(0, leaf 14937), (1, leaf 14957), (2, leaf 14958)]), (241, branch [(0, leaf 14941), (1, leaf 14959), (2, leaf 14943)]), (242, branch [(0, leaf 14979), (2, leaf 14980), (4, leaf 14981)]), (243, branch [(0, leaf 14982), (1, leaf 14949), (2, leaf 14966), (4, leaf 14983)]), (244, branch [(0, leaf 14984), (2, leaf 14972), (4, leaf 14985)]), (245, branch [(0, leaf 14986), (1, leaf 14954), (2, leaf 14944), (4, leaf 14970)]), (246, branch [(0, leaf 14971), (2, leaf 14972), (4, leaf 14973), (32, leaf 14974)]), (247, branch [(0, leaf 14987), (2, leaf 14988), (3, leaf 14989), (64, leaf 14990), (65, leaf 14991)]), (255, leaf 12734)],
  branch [(0, leaf 12745), (128, branch [(0, leaf 14992), (1, leaf 14993), (3, leaf 14748)]), (129, branch [(0, leaf 14994), (1, leaf 14995), (3, leaf 14750)]), (130, leaf 12746), (132, leaf 12747), (136, leaf 12748), (144, branch [(0, leaf 14996), (1, leaf 14997), (3, leaf 14998), (7, leaf 14835)]), (145, leaf 12749), (160, branch [(0, leaf 14999), (1, leaf 15000), (3, leaf 14751)]), (161, branch [(0, leaf 14994), (1, leaf 14995), (3, leaf 14750)]), (176, branch [(0, leaf 14996), (1, leaf 14839)]), (192, branch [(0, leaf 15001), (1, leaf 15002), (3, leaf 14752)]), (193, branch [(0, leaf 14994), (1, leaf 14995), (3, leaf 14750)]), (208, branch [(0, leaf 14996), (1, leaf 14843)]), (224, branch [(0, leaf 14999), (1, leaf 15000), (3, leaf 14751)]), (225, branch [(0, leaf 14994), (1, leaf 14995), (3, leaf 14750)]), (240, branch [(0, leaf 14996), (1, leaf 14839)])],
  branch [(0, leaf 11101), (1, leaf 11120), (2, leaf 12750), (3, leaf 12327)],
  branch [(0, leaf 12487), (1, leaf 11120), (2, leaf 12486), (3, leaf 12751), (7, leaf 12752), (15, leaf 12322)],
  branch [(0, leaf 12488), (1, leaf 11120), (2, leaf 12486), (3, leaf 11399), (7, leaf 12324)],
  branch [(0, leaf 10762), (1, leaf 11113), (2, leaf 12753), (3, leaf 12327)],
  branch [(0, leaf 11119), (1, leaf 11120), (3, leaf 12327), (128, leaf 11124)],
  branch [(0, leaf 12754), (1, leaf 12755), (17, leaf 12756), (19, leaf 12327), (64, leaf 12757), (128, leaf 12758), (130, leaf 12750)],
  branch [(0, leaf 12759), (1, leaf 12760), (2, leaf 12761), (3, leaf 12751), (7, leaf 12752), (15, leaf 12322), (17, leaf 12762), (64, leaf 12763), (128, leaf 12764), (132, leaf 12765)],
  branch [(0, leaf 12766), (64, leaf 12767), (128, leaf 12768), (192, branch [(0, leaf 15003), (1, leaf 15004), (3, leaf 15005)]), (193, branch [(0, leaf 15006), (1, leaf 15007), (3, leaf 15008)]), (194, leaf 12769), (195, leaf 12770), (196, leaf 12771), (197, leaf 12772), (200, leaf 12773), (201, leaf 12774), (203, leaf 12775), (208, branch [(0, leaf 15009), (1, leaf 15010)]), (209, leaf 12776), (219, leaf 12777), (224, branch [(0, leaf 15011), (1, leaf 15012), (3, leaf 15005)]), (225, branch [(0, leaf 15006), (1, leaf 15007), (3, leaf 15008)]), (240, branch [(0, leaf 15009), (1, leaf 15010)]), (251, leaf 12778)],
  branch [(0, leaf 12779), (1, leaf 12780), (17, leaf 12781), (19, leaf 12327), (64, leaf 12782), (128, leaf 12783), (130, leaf 12753)],
  branch [(0, leaf 12784), (128, branch [(0, leaf 15013), (1, leaf 15014), (3, leaf 14755)]), (129, branch [(0, leaf 15015), (1, leaf 15016), (3, leaf 14758)]), (130, leaf 12785), (132, leaf 12786), (136, leaf 12787), (144, branch [(0, leaf 15017), (1, leaf 14844)]), (145, leaf 12788), (160, branch [(0, leaf 15018), (1, leaf 15019), (3, leaf 14755)]), (161, branch [(0, leaf 15015), (1, leaf 15016), (3, leaf 14758)]), (176, branch [(0, leaf 15017), (1, leaf 14845)]), (192, branch [(0, leaf 15020), (1, leaf 15021), (3, leaf 14755)]), (193, branch [(0, leaf 15015), (1, leaf 15016), (3, leaf 14758)]), (208, branch [(0, leaf 15017), (1, leaf 14846)]), (224, branch [(0, leaf 15018), (1, leaf 15019), (3, leaf 14755)]), (225, branch [(0, leaf 15015), (1, leaf 15016), (3, leaf 14758)]), (240, branch [(0, leaf 15017), (1, leaf 14845)])],
  branch [(0, leaf 12789), (1, leaf 12790), (3, leaf 12791), (64, leaf 12792), (128, leaf 12793), (130, leaf 12794)],
  branch [(0, branch [(0, leaf 15022), (1, leaf 15023), (2, leaf 15024), (3, leaf 15025)]), (1, branch [(0, leaf 15026), (1, leaf 15027), (3, leaf 15028)]), (2, leaf 12795), (4, leaf 12796), (8, leaf 12797), (16, branch [(0, leaf 15029), (1, leaf 15030)]), (17, leaf 12798), (32, branch [(0, leaf 15031), (1, leaf 15032), (3, leaf 15025)]), (33, branch [(0, leaf 15026), (1, leaf 15027), (3, leaf 15028)]), (48, branch [(0, leaf 15029), (1, leaf 15033)]), (64, branch [(0, leaf 15034), (1, leaf 15035), (3, leaf 15036)]), (65, branch [(0, leaf 15037), (1, leaf 15038), (3, leaf 15028)]), (66, leaf 12799), (67, leaf 12800), (68, leaf 12801), (69, leaf 12802), (71, leaf 12803), (72, leaf 12804), (73, leaf 12805), (80, branch [(0, leaf 15039), (1, leaf 15040)]), (81, leaf 12806), (96, branch [(0, leaf 15041), (1, leaf 15042), (3, leaf 15036)]), (97, branch [(0, leaf 15037), (1, leaf 15038), (3, leaf 15028)]), (112, branch [(0, leaf 15039), (1, leaf 15033)]), (128, branch [(0, leaf 15043), (1, leaf 15044), (3, leaf 15036)]), (129, branch [(0, leaf 15026), (1, leaf 15027), (3, leaf 15028)]), (144, branch [(0, leaf 15029), (1, leaf 15045)]), (160, branch [(0, leaf 15031), (1, leaf 15032), (3, leaf 15036)]), (161, branch [(0, leaf 15026), (1, leaf 15027), (3, leaf 15028)]), (176, branch [(0, leaf 15029), (1, leaf 15033)]), (192, branch [(0, leaf 15046), (64, leaf 15047), (192, branch [(0, leaf 7495), (1, leaf 7496), (3, leaf 7497)]), (193, branch [(0, leaf 7495), (1, leaf 7498), (3, leaf 7499)]), (194, leaf 15048), (196, leaf 15049), (200, leaf 15050), (208, branch [(0, leaf 7495), (1, leaf 7500)]), (209, leaf 15051), (224, branch [(0, leaf 7495), (1, leaf 7496), (3, leaf 7497)]), (225, branch [(0, leaf 7495), (1, leaf 7498), (3, leaf 7499)]), (240, branch [(0, leaf 7495), (1, leaf 7500)]), (448, leaf 15052)]), (193, branch [(0, leaf 15053), (64, leaf 15054), (192, branch [(0, leaf 7501), (1, leaf 7502), (3, leaf 7503)]), (193, branch [(0, leaf 7501), (1, leaf 7504), (3, leaf 7503)]), (194, leaf 15028), (196, leaf 15055), (200, leaf 15056), (208, leaf 15057), (224, branch [(0, leaf 7501), (1, leaf 7502), (3, leaf 7503)]), (225, branch [(0, leaf 7501), (1, leaf 7504), (3, leaf 7503)]), (448, leaf 15058)]), (208, branch [(0, leaf 15059), (64, leaf 15060), (192, branch [(0, leaf 7505), (1, leaf 7506)]), (193, leaf 15040), (194, leaf 15061), (196, leaf 15062), (200, leaf 15063), (208, branch [(0, leaf 7505), (1, leaf 7506)]), (224, branch [(0, leaf 7505), (1, leaf 7506)]), (240, branch [(0, leaf 7505), (1, leaf 7506)]), (448, leaf 15064)]), (224, branch [(0, leaf 15065), (64, leaf 15066), (192, branch [(0, leaf 7507), (1, leaf 7508), (3, leaf 7497)]), (193, branch [(0, leaf 7507), (1, leaf 7509), (3, leaf 7499)]), (194, leaf 15048), (196, leaf 15049), (200, leaf 15050), (208, branch [(0, leaf 7507), (1, leaf 7510)]), (209, leaf 15051), (224, branch [(0, leaf 7507), (1, leaf 7508), (3, leaf 7497)]), (225, branch [(0, leaf 7507), (1, leaf 7509), (3, leaf 7499)]), (240, branch [(0, leaf 7507), (1, leaf 7510)]), (448, leaf 15052)]), (225, branch [(0, leaf 15053), (64, leaf 15054), (192, branch [(0, leaf 7501), (1, leaf 7502), (3, leaf 7503)]), (193, branch [(0, leaf 7501), (1, leaf 7504), (3, leaf 7503)]), (194, leaf 15028), (196, leaf 15055), (200, leaf 15056), (208, leaf 15067), (224, branch [(0, leaf 7501), (1, leaf 7502), (3, leaf 7503)]), (225, branch [(0, leaf 7501), (1, leaf 7504), (3, leaf 7503)]), (448, leaf 15058)]), (240, branch [(0, leaf 15059), (64, leaf 15060), (192, branch [(0, leaf 7505), (1, leaf 7511)]), (193, leaf 15033), (194, leaf 15061), (196, leaf 15062), (200, leaf 15063), (208, branch [(0, leaf 7505), (1, leaf 7511)]), (224, branch [(0, leaf 7505), (1, leaf 7511)]), (240, branch [(0, leaf 7505), (1, leaf 7511)]), (448, leaf 15064)])],
  branch [(0, leaf 12807), (1, leaf 12808), (2, leaf 12809), (3, leaf 12810), (5, leaf 12811), (6, leaf 12812), (7, leaf 12813), (11, leaf 12814), (13, leaf 12815), (14, leaf 12816), (15, leaf 12817), (23, leaf 12818), (31, leaf 12819), (55, leaf 12820), (63, leaf 12821), (119, leaf 12822), (127, leaf 12823), (247, leaf 12824), (255, leaf 12825)],
  branch [(0, leaf 12826), (1, leaf 12827), (2, leaf 12828), (3, leaf 12829), (7, leaf 12830), (15, leaf 12831), (31, leaf 12832), (63, leaf 12833), (127, leaf 12834), (255, leaf 12835)],
  branch [(0, leaf 12836), (1, leaf 12837), (2, leaf 12838), (3, leaf 12839), (5, leaf 12840), (6, leaf 12841), (7, leaf 12842), (11, leaf 12843), (13, leaf 12844), (14, leaf 12845), (15, leaf 12846), (23, leaf 12847), (31, leaf 12848), (55, leaf 12849), (63, leaf 12850), (119, leaf 12851), (127, leaf 12823), (247, leaf 12852), (255, leaf 12825)],
  branch [(0, leaf 12853), (1, leaf 12854), (2, leaf 12855), (3, leaf 12856), (7, leaf 12857), (15, leaf 12858), (31, leaf 12859), (63, leaf 12860), (127, leaf 12834), (255, leaf 12835)],
  branch [(0, leaf 12853), (1, leaf 12861), (2, leaf 12862), (3, leaf 12863), (6, leaf 12864), (7, leaf 12865), (14, leaf 12866), (15, leaf 12867), (17, leaf 12868), (19, leaf 12869), (23, leaf 12870), (31, leaf 12871), (49, leaf 12872), (51, leaf 12873), (55, leaf 12874), (63, leaf 12875), (177, branch [(0, leaf 15068), (1, leaf 15069), (17, leaf 15070), (49, leaf 15071), (177, leaf 15072), (433, branch [(0, leaf 7512), (1, leaf 7513)]), (435, leaf 15073), (437, leaf 15074), (441, leaf 15075), (497, branch [(0, leaf 7512), (1, leaf 7513)])]), (179, branch [(0, leaf 15076), (1, leaf 15077)]), (181, branch [(0, leaf 15068), (1, leaf 15078)]), (183, branch [(0, leaf 15079), (1, leaf 15080)]), (185, branch [(0, leaf 15068), (1, leaf 15081)]), (187, branch [(0, leaf 15076), (1, leaf 15077)]), (189, branch [(0, leaf 15068), (1, leaf 15078)]), (191, branch [(0, leaf 15082), (1, leaf 15083)]), (241, branch [(0, leaf 15068), (1, leaf 15069), (17, leaf 15070), (49, leaf 15071), (177, leaf 15072), (433, branch [(0, leaf 7512), (1, leaf 7513)]), (435, leaf 15073), (437, leaf 15074), (441, leaf 15075), (497, branch [(0, leaf 7512), (1, leaf 7513)])]), (243, branch [(0, leaf 15076), (1, leaf 15077)]), (245, branch [(0, leaf 15068), (1, leaf 15078)]), (247, branch [(0, leaf 15079), (1, leaf 15080)]), (249, branch [(0, leaf 15068), (1, leaf 15081)]), (251, branch [(0, leaf 15076), (1, leaf 15077)]), (253, branch [(0, leaf 15068), (1, leaf 15078)]), (255, branch [(0, leaf 15082), (1, leaf 15084), (3, leaf 15085), (7, leaf 15086)])],
  branch [(0, leaf 12836), (1, leaf 12876), (2, leaf 12838), (3, leaf 12877), (5, leaf 12878), (6, leaf 12841), (7, leaf 12879), (11, leaf 12880), (13, leaf 12881), (14, leaf 12845), (15, leaf 12846), (23, leaf 12882), (31, leaf 12848), (55, leaf 12883), (63, leaf 12850), (119, leaf 12884), (127, leaf 12823), (247, leaf 12885), (255, leaf 12825)],
  branch [(0, leaf 12807), (1, leaf 12808), (2, leaf 12809), (3, leaf 12810), (5, leaf 12811), (6, leaf 12812), (7, leaf 12813), (11, leaf 12814), (13, leaf 12815), (14, leaf 12816), (15, leaf 12817), (23, leaf 12818), (31, leaf 12819), (55, leaf 12820), (63, leaf 12821), (119, leaf 12822), (127, leaf 12823), (247, leaf 12824), (255, leaf 12825)],
  branch [(0, leaf 12853), (1, leaf 12886), (2, leaf 12855), (3, leaf 12856), (7, leaf 12857), (15, leaf 12858), (31, leaf 12859), (63, leaf 12860), (127, leaf 12834), (255, leaf 12835)],
  branch [(0, leaf 12887), (1, leaf 12827), (2, leaf 12888), (3, leaf 12829), (7, leaf 12830), (15, leaf 12831), (31, leaf 12832), (63, leaf 12833), (127, leaf 12834), (255, leaf 12835)],
  branch [(0, leaf 12853), (1, leaf 12889), (2, leaf 12862), (3, leaf 12890), (5, leaf 12891), (6, leaf 12864), (7, leaf 12892), (11, leaf 12843), (13, leaf 12844), (14, leaf 12866), (15, leaf 12867), (23, leaf 12893), (31, leaf 12871), (55, leaf 12894), (63, leaf 12895), (119, leaf 12851), (127, leaf 12875), (247, leaf 12852), (255, branch [(0, leaf 15082), (1, leaf 15087), (3, leaf 15088)])],
  branch [(0, leaf 12852), (8, leaf 12896), (9, leaf 12886), (10, leaf 12828), (11, leaf 12897), (15, leaf 12898), (31, leaf 12899), (63, leaf 12900), (127, leaf 12834), (255, leaf 12835)],
  branch [(0, leaf 12901), (1, leaf 12902), (2, leaf 12903), (3, leaf 12904), (5, leaf 12905), (6, leaf 12906), (7, leaf 12907), (11, leaf 12843), (13, leaf 12844), (14, leaf 12908), (15, leaf 12909), (23, leaf 12910), (31, leaf 12911), (55, leaf 12912), (63, leaf 12913), (119, leaf 12851), (127, leaf 12823), (247, leaf 12852), (255, leaf 12825)],
  branch [(0, leaf 12914), (1, leaf 12854), (2, leaf 12888), (3, leaf 12915), (7, leaf 12916), (15, leaf 12917), (31, leaf 12918), (63, leaf 12919), (127, leaf 12834), (255, leaf 12835)],
  branch [(0, leaf 12836), (1, leaf 12920), (2, leaf 12838), (3, leaf 12921), (6, leaf 12841), (7, leaf 12922), (14, leaf 12845), (15, leaf 12846), (17, leaf 12923), (19, leaf 12924), (23, leaf 12925), (31, leaf 12848), (49, leaf 12926), (51, leaf 12927), (55, leaf 12928), (63, leaf 12850), (127, leaf 12823), (177, branch [(0, leaf 15089), (1, leaf 15090)]), (179, branch [(0, leaf 15091), (1, leaf 15092)]), (181, branch [(0, leaf 15089), (1, leaf 15093)]), (183, branch [(0, leaf 15094), (1, leaf 15095)]), (241, branch [(0, leaf 15089), (1, leaf 15090)]), (243, branch [(0, leaf 15091), (1, leaf 15092)]), (245, branch [(0, leaf 15089), (1, leaf 15093)]), (247, branch [(0, leaf 15094), (1, leaf 15095)]), (249, leaf 12929), (251, leaf 12930), (255, leaf 12825)],
  branch [(0, leaf 12853), (1, leaf 12931), (2, leaf 12855), (17, leaf 12932), (49, leaf 12933), (177, branch [(0, leaf 15096), (1, leaf 15097)]), (179, leaf 12856), (181, leaf 12934), (183, leaf 12857), (185, branch [(0, leaf 15096), (1, leaf 15081)]), (191, leaf 12860), (241, branch [(0, leaf 15096), (1, leaf 15097)]), (249, branch [(0, leaf 15096), (1, leaf 15081)]), (255, leaf 12835)],
  branch [(0, leaf 12935), (1, leaf 12936), (2, leaf 12937), (3, leaf 12938), (5, leaf 12939), (6, leaf 12940), (7, leaf 12941), (11, leaf 12880), (13, leaf 12881), (14, leaf 12908), (15, leaf 12909), (23, leaf 12942), (31, leaf 12911), (55, leaf 12943), (63, leaf 12913), (119, leaf 12884), (127, leaf 12823), (247, leaf 12885), (255, leaf 12825)],
  branch [(0, leaf 12944), (1, leaf 12886), (2, leaf 12888), (3, leaf 12915), (7, leaf 12916), (15, leaf 12917), (31, leaf 12918), (63, leaf 12919), (127, leaf 12834), (255, leaf 12835)],
  branch [(0, leaf 12826), (1, leaf 12827), (2, leaf 12828), (3, leaf 12829), (7, leaf 12830), (15, leaf 12831), (31, leaf 12832), (63, leaf 12833), (127, leaf 12834), (255, leaf 12835)],
  branch [(0, leaf 12836), (1, leaf 12837), (2, leaf 12838), (3, leaf 12839), (5, leaf 12840), (6, leaf 12841), (7, leaf 12842), (11, leaf 12843), (13, leaf 12844), (14, leaf 12845), (15, leaf 12846), (23, leaf 12847), (31, leaf 12848), (55, leaf 12849), (63, leaf 12850), (119, leaf 12851), (127, leaf 12823), (247, leaf 12852), (255, leaf 12825)],
  branch [(0, leaf 12853), (1, leaf 12854), (2, leaf 12855), (3, leaf 12856), (7, leaf 12857), (15, leaf 12858), (31, leaf 12859), (63, leaf 12860), (127, leaf 12834), (255, leaf 12835)],
  branch [(0, leaf 12853), (1, leaf 12861), (2, leaf 12862), (3, leaf 12863), (6, leaf 12864), (7, leaf 12865), (14, leaf 12866), (15, leaf 12867), (17, leaf 12868), (19, leaf 12869), (23, leaf 12870), (31, leaf 12871), (49, leaf 12872), (51, leaf 12873), (55, leaf 12874), (63, leaf 12875), (177, branch [(0, leaf 15068), (1, leaf 15069), (17, leaf 15070), (49, leaf 15071), (177, leaf 15072), (433, branch [(0, leaf 7512), (1, leaf 7513)]), (435, leaf 15073), (437, leaf 15074), (441, leaf 15075), (497, branch [(0, leaf 7512), (1, leaf 7513)])]), (179, branch [(0, leaf 15076), (1, leaf 15077)]), (181, branch [(0, leaf 15068), (1, leaf 15078)]), (183, branch [(0, leaf 15079), (1, leaf 15080)]), (185, branch [(0, leaf 15068), (1, leaf 15081)]), (187, branch [(0, leaf 15076), (1, leaf 15077)]), (189, branch [(0, leaf 15068), (1, leaf 15078)]), (191, branch [(0, leaf 15082), (1, leaf 15083)]), (241, branch [(0, leaf 15068), (1, leaf 15069), (17, leaf 15070), (49, leaf 15071), (177, leaf 15072), (433, branch [(0, leaf 7512), (1, leaf 7513)]), (435, leaf 15073), (437, leaf 15074), (441, leaf 15075), (497, branch [(0, leaf 7512), (1, leaf 7513)])]), (243, branch [(0, leaf 15076), (1, leaf 15077)]), (245, branch [(0, leaf 15068), (1, leaf 15078)]), (247, branch [(0, leaf 15079), (1, leaf 15080)]), (249, branch [(0, leaf 15068), (1, leaf 15081)]), (251, branch [(0, leaf 15076), (1, leaf 15077)]), (253, branch [(0, leaf 15068), (1, leaf 15078)]), (255, branch [(0, leaf 15082), (1, leaf 15084), (3, leaf 15098)])],
  branch [(0, leaf 12945), (1, leaf 12854), (2, leaf 12946), (3, leaf 12947), (7, leaf 12948), (15, leaf 12949), (31, leaf 12950), (63, leaf 12951), (127, leaf 12834), (255, leaf 12835)],
  branch [(0, leaf 12952), (1, leaf 12953), (2, leaf 12954), (3, leaf 12955), (6, leaf 12956), (7, leaf 12957), (14, leaf 12908), (15, leaf 12909), (17, leaf 12958), (19, leaf 12959), (23, leaf 12960), (31, leaf 12911), (49, leaf 12961), (51, leaf 12962), (55, leaf 12963), (63, leaf 12913), (127, leaf 12823), (177, branch [(0, leaf 15099), (1, leaf 15100)]), (179, branch [(0, leaf 15101), (1, leaf 15102)]), (181, branch [(0, leaf 15099), (1, leaf 15103)]), (183, branch [(0, leaf 15104), (1, leaf 15105)]), (241, branch [(0, leaf 15099), (1, leaf 15100)]), (243, branch [(0, leaf 15101), (1, leaf 15102)]), (245, branch [(0, leaf 15099), (1, leaf 15103)]), (247, branch [(0, leaf 15104), (1, leaf 15105)]), (249, leaf 12964), (251, leaf 12965), (255, leaf 12825)],
  branch [(0, leaf 12966), (1, leaf 12967), (2, leaf 12888), (17, leaf 12968), (49, leaf 12933), (177, branch [(0, leaf 15106), (1, leaf 15090)]), (179, leaf 12915), (181, leaf 12969), (183, leaf 12916), (185, leaf 12929), (191, leaf 12919), (241, branch [(0, leaf 15106), (1, leaf 15090)]), (255, leaf 12835)],
  branch [(0, leaf 12896), (1, leaf 12886), (2, leaf 12828), (3, leaf 12897), (7, leaf 12970), (15, leaf 12898), (31, leaf 12899), (63, leaf 12900), (127, leaf 12834), (255, leaf 12835)],
  branch [(0, leaf 12901), (1, leaf 12902), (2, leaf 12903), (3, leaf 12904), (5, leaf 12905), (6, leaf 12906), (7, leaf 12907), (11, leaf 12843), (13, leaf 12844), (14, leaf 12908), (15, leaf 12909), (23, leaf 12910), (31, leaf 12911), (55, leaf 12912), (63, leaf 12913), (119, leaf 12851), (127, leaf 12823), (247, leaf 12852), (255, leaf 12825)],
  branch [(0, leaf 12914), (1, leaf 12854), (2, leaf 12888), (3, leaf 12915), (7, leaf 12916), (15, leaf 12917), (31, leaf 12918), (63, leaf 12919), (127, leaf 12834), (255, leaf 12835)],
  branch [(0, leaf 12836), (1, leaf 12920), (2, leaf 12838), (3, leaf 12921), (6, leaf 12841), (7, leaf 12922), (14, leaf 12845), (15, leaf 12846), (17, leaf 12923), (19, leaf 12924), (23, leaf 12925), (31, leaf 12848), (49, leaf 12926), (51, leaf 12927), (55, leaf 12928), (63, leaf 12850), (127, leaf 12823), (177, branch [(0, leaf 15089), (1, leaf 15090)]), (179, branch [(0, leaf 15091), (1, leaf 15092)]), (181, branch [(0, leaf 15089), (1, leaf 15093)]), (183, branch [(0, leaf 15094), (1, leaf 15095)]), (241, branch [(0, leaf 15089), (1, leaf 15090)]), (243, branch [(0, leaf 15091), (1, leaf 15092)]), (245, branch [(0, leaf 15089), (1, leaf 15093)]), (247, branch [(0, leaf 15094), (1, leaf 15095)]), (249, leaf 12929), (251, leaf 12930), (255, leaf 12825)],
  branch [(0, leaf 12853), (1, leaf 12931), (2, leaf 12855), (17, leaf 12932), (49, leaf 12933), (177, branch [(0, leaf 15096), (1, leaf 15097)]), (179, leaf 12856), (181, leaf 12934), (183, leaf 12857), (185, branch [(0, leaf 15096), (1, leaf 15081)]), (191, leaf 12860), (241, branch [(0, leaf 15096), (1, leaf 15097)]), (249, branch [(0, leaf 15096), (1, leaf 15081)]), (255, leaf 12835)],
  branch [(0, leaf 12971), (1, leaf 12972), (17, leaf 12973), (49, leaf 12933), (128, leaf 12974), (177, branch [(0, leaf 15107), (1, leaf 15108)]), (179, leaf 12975), (181, leaf 12976), (183, leaf 12977), (185, leaf 12978), (191, leaf 12979), (241, branch [(0, leaf 15107), (1, leaf 15108)]), (255, leaf 12835)],
  branch [(0, leaf 12980), (1, leaf 12854), (3, leaf 12947), (7, leaf 12948), (15, leaf 12949), (31, leaf 12950), (63, leaf 12951), (127, leaf 12834), (128, leaf 12981), (255, leaf 12835)],
  branch [(0, leaf 12982), (1, leaf 12983), (17, leaf 12984), (49, leaf 12961), (51, leaf 12962), (55, leaf 12963), (63, leaf 12913), (127, leaf 12823), (128, leaf 12985), (129, leaf 12986), (145, leaf 12987), (177, branch [(0, leaf 15109), (1, leaf 15100), (2, leaf 15110)]), (179, branch [(0, leaf 15111), (1, leaf 15102), (2, leaf 15110)]), (181, branch [(0, leaf 15109), (1, leaf 15103), (2, leaf 15110)]), (183, branch [(0, leaf 15112), (1, leaf 15105), (2, leaf 15110)]), (241, branch [(0, leaf 15109), (1, leaf 15100), (2, leaf 15110)]), (243, branch [(0, leaf 15111), (1, leaf 15102), (2, leaf 15110)]), (245, branch [(0, leaf 15109), (1, leaf 15103), (2, leaf 15110)]), (247, branch [(0, leaf 15112), (1, leaf 15105), (2, leaf 15110)]), (249, leaf 12964), (251, leaf 12965), (255, leaf 12825)],
  branch [(0, leaf 12988), (1, leaf 12967), (17, leaf 12968), (49, leaf 12933), (128, leaf 12989), (177, branch [(0, leaf 15106), (1, leaf 15090)]), (179, leaf 12915), (181, leaf 12969), (183, leaf 12916), (185, leaf 12929), (191, leaf 12919), (241, branch [(0, leaf 15106), (1, leaf 15090)]), (255, leaf 12835)],
  branch [(0, leaf 12990), (128, branch [(0, leaf 15113), (1, leaf 15114), (2, leaf 15115), (3, leaf 15116), (7, leaf 15117), (15, leaf 15118), (31, leaf 15119), (63, leaf 15120), (127, leaf 15121), (255, leaf 15122), (511, leaf 15123)]), (129, branch [(0, leaf 15124), (1, leaf 15125), (3, leaf 15126), (7, leaf 15127)]), (130, leaf 12835), (132, leaf 12991), (136, leaf 12825), (144, branch [(0, leaf 15128), (1, leaf 15129), (3, leaf 15130)]), (145, branch [(0, leaf 15124), (1, leaf 15131), (3, leaf 15130)]), (160, branch [(0, leaf 15132), (1, leaf 15133), (3, leaf 15134)]), (161, branch [(0, leaf 15124), (1, leaf 15125), (3, leaf 15134)]), (176, branch [(0, leaf 15128), (1, leaf 15135), (3, leaf 15136), (7, leaf 15137)]), (177, branch [(0, leaf 15124), (1, leaf 15138), (3, leaf 15139), (7, leaf 15137)]), (192, branch [(0, leaf 15113), (1, leaf 15114), (2, leaf 15115), (3, leaf 15116), (7, leaf 15117), (15, leaf 15118), (31, leaf 15119), (63, leaf 15120), (127, leaf 15121), (255, leaf 15122), (511, leaf 15123)]), (193, branch [(0, leaf 15124), (1, leaf 15125), (3, leaf 15126), (7, leaf 15127)]), (208, branch [(0, leaf 15128), (1, leaf 15129), (3, leaf 15130)]), (209, branch [(0, leaf 15124), (1, leaf 15131), (3, leaf 15130)]), (224, branch [(0, leaf 15132), (1, leaf 15133), (3, leaf 15134)]), (225, branch [(0, leaf 15124), (1, leaf 15125), (3, leaf 15134)]), (240, branch [(0, leaf 15128), (1, leaf 15135), (3, leaf 15140)]), (241, branch [(0, leaf 15124), (1, leaf 15138), (3, leaf 15140)])],
  branch [(0, leaf 12992), (1, leaf 12993), (2, leaf 12994), (3, leaf 12995), (7, leaf 12996), (15, leaf 12997), (31, leaf 12998), (63, leaf 12999), (127, leaf 13000), (255, leaf 13001)],
  branch [(0, leaf 12836), (1, leaf 13002), (2, leaf 13003), (3, leaf 13004), (7, leaf 13005), (15, leaf 13006), (31, leaf 13007), (63, leaf 13008), (127, leaf 13009), (255, leaf 13010)],
  branch [(0, leaf 12853), (1, leaf 12861), (2, leaf 13011), (3, leaf 13012), (17, leaf 13013), (19, leaf 13014), (49, leaf 13015), (51, leaf 13016), (177, branch [(0, leaf 15068), (1, leaf 15069), (17, leaf 15141), (49, leaf 15142), (177, leaf 15143), (433, branch [(0, leaf 7512), (1, leaf 7514)]), (435, leaf 15144), (437, leaf 15145), (441, leaf 15146), (497, branch [(0, leaf 7512), (1, leaf 7514)])]), (179, branch [(0, leaf 15147), (1, leaf 15148)]), (181, branch [(0, leaf 15068), (1, leaf 15149)]), (183, branch [(0, leaf 15147), (1, leaf 15150)]), (185, branch [(0, leaf 15068), (1, leaf 15151)]), (187, branch [(0, leaf 15147), (1, leaf 15148)]), (189, branch [(0, leaf 15068), (1, leaf 15149)]), (191, branch [(0, leaf 15147), (1, leaf 15083)]), (241, branch [(0, leaf 15068), (1, leaf 15069), (17, leaf 15141), (49, leaf 15142), (177, leaf 15143), (433, branch [(0, leaf 7512), (1, leaf 7514)]), (435, leaf 15144), (437, leaf 15145), (441, leaf 15146), (497, branch [(0, leaf 7512), (1, leaf 7514)])]), (243, branch [(0, leaf 15147), (1, leaf 15148)]), (245, branch [(0, leaf 15068), (1, leaf 15149)]), (247, branch [(0, leaf 15147), (1, leaf 15150)]), (249, branch [(0, leaf 15068), (1, leaf 15151)]), (251, branch [(0, leaf 15147), (1, leaf 15148)]), (253, branch [(0, leaf 15068), (1, leaf 15149)]), (255, branch [(0, leaf 15147), (1, leaf 15152), (3, leaf 15153)])],
  branch [(0, leaf 13017), (1, leaf 13018), (2, leaf 13019), (3, leaf 13020), (7, leaf 13021), (15, leaf 13022), (31, leaf 13023), (63, leaf 13024), (127, leaf 13000), (255, leaf 13001)],
  branch [(0, leaf 13025), (1, leaf 13002), (2, leaf 13026), (3, leaf 13027), (7, leaf 13028), (15, leaf 13029), (31, leaf 13030), (63, leaf 13031), (127, leaf 13000), (255, leaf 13001)],
  branch [(0, leaf 12836), (1, leaf 13032), (2, leaf 13003), (17, leaf 13033), (49, leaf 13034), (177, branch [(0, leaf 15154), (1, leaf 15155)]), (179, branch [(0, leaf 15154), (1, leaf 15156)]), (181, leaf 13035), (183, leaf 13005), (185, leaf 13036), (187, leaf 13037), (191, leaf 13008), (241, branch [(0, leaf 15154), (1, leaf 15155)]), (243, branch [(0, leaf 15154), (1, leaf 15156)]), (255, leaf 13010)],
  branch [(0, leaf 12935), (1, leaf 13018), (2, leaf 13026), (3, leaf 13027), (7, leaf 13028), (15, leaf 13029), (31, leaf 13030), (63, leaf 13031), (127, leaf 13000), (255, leaf 13001)],
  branch [(0, leaf 12992), (1, leaf 12993), (2, leaf 12994), (3, leaf 12995), (7, leaf 12996), (15, leaf 12997), (31, leaf 12998), (63, leaf 12999), (127, leaf 13000), (255, leaf 13001)],
  branch [(0, leaf 12836), (1, leaf 13002), (2, leaf 13003), (3, leaf 13004), (7, leaf 13005), (15, leaf 13006), (31, leaf 13007), (63, leaf 13008), (127, leaf 13009), (255, leaf 13010)],
  branch [(0, leaf 12853), (1, leaf 12861), (2, leaf 13011), (3, leaf 13012), (17, leaf 13013), (19, leaf 13014), (49, leaf 13015), (51, leaf 13016), (177, branch [(0, leaf 15068), (1, leaf 15069), (17, leaf 15141), (49, leaf 15142), (177, leaf 15143), (433, branch [(0, leaf 7512), (1, leaf 7514)]), (435, leaf 15144), (437, leaf 15145), (441, leaf 15146), (497, branch [(0, leaf 7512), (1, leaf 7514)])]), (179, branch [(0, leaf 15147), (1, leaf 15148)]), (181, branch [(0, leaf 15068), (1, leaf 15149)]), (183, branch [(0, leaf 15147), (1, leaf 15150)]), (185, branch [(0, leaf 15068), (1, leaf 15151)]), (187, branch [(0, leaf 15147), (1, leaf 15148)]), (189, branch [(0, leaf 15068), (1, leaf 15149)]), (191, branch [(0, leaf 15147), (1, leaf 15083)]), (241, branch [(0, leaf 15068), (1, leaf 15069), (17, leaf 15141), (49, leaf 15142), (177, leaf 15143), (433, branch [(0, leaf 7512), (1, leaf 7514)]), (435, leaf 15144), (437, leaf 15145), (441, leaf 15146), (497, branch [(0, leaf 7512), (1, leaf 7514)])]), (243, branch [(0, leaf 15147), (1, leaf 15148)]), (245, branch [(0, leaf 15068), (1, leaf 15149)]), (247, branch [(0, leaf 15147), (1, leaf 15150)]), (249, branch [(0, leaf 15068), (1, leaf 15151)]), (251, branch [(0, leaf 15147), (1, leaf 15148)]), (253, branch [(0, leaf 15068), (1, leaf 15149)]), (255, branch [(0, leaf 15147), (1, leaf 15152), (3, leaf 15153)])],
  branch [(0, leaf 13038), (1, leaf 13002), (2, leaf 13039), (3, leaf 13040), (7, leaf 13041), (15, leaf 13042), (31, leaf 13043), (63, leaf 13044), (127, leaf 13000), (255, leaf 13001)],
  branch [(0, leaf 12952), (1, leaf 13045), (2, leaf 13026), (17, leaf 13046), (49, leaf 13034), (177, branch [(0, leaf 15157), (1, leaf 15158)]), (179, leaf 13027), (181, leaf 13047), (183, leaf 13028), (185, leaf 13048), (191, leaf 13031), (241, branch [(0, leaf 15157), (1, leaf 15158)]), (255, leaf 13001)],
  branch [(0, leaf 13017), (1, leaf 13018), (2, leaf 13019), (3, leaf 13020), (7, leaf 13021), (15, leaf 13022), (31, leaf 13023), (63, leaf 13024), (127, leaf 13000), (255, leaf 13001)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 5 8 (catalog8 i) (roots.getD (i - 2304) (leaf 0))

private theorem checked2304_2308 (i : Nat) (hl : 2304 ≤ i) (hh : i < 2308) :
    checkRoot i = true :=
  checkBlock_sound (start := 2304) (count := 4) (by decide +kernel) i hl hh
private theorem checked2308_2312 (i : Nat) (hl : 2308 ≤ i) (hh : i < 2312) :
    checkRoot i = true :=
  checkBlock_sound (start := 2308) (count := 4) (by decide +kernel) i hl hh
private theorem checked2304_2312 (i : Nat) (hl : 2304 ≤ i) (hh : i < 2312) :
    checkRoot i = true :=
  replay_split checked2304_2308 checked2308_2312 i hl hh
private theorem checked2312_2316 (i : Nat) (hl : 2312 ≤ i) (hh : i < 2316) :
    checkRoot i = true :=
  checkBlock_sound (start := 2312) (count := 4) (by decide +kernel) i hl hh
private theorem checked2316_2320 (i : Nat) (hl : 2316 ≤ i) (hh : i < 2320) :
    checkRoot i = true :=
  checkBlock_sound (start := 2316) (count := 4) (by decide +kernel) i hl hh
private theorem checked2312_2320 (i : Nat) (hl : 2312 ≤ i) (hh : i < 2320) :
    checkRoot i = true :=
  replay_split checked2312_2316 checked2316_2320 i hl hh
private theorem checked2304_2320 (i : Nat) (hl : 2304 ≤ i) (hh : i < 2320) :
    checkRoot i = true :=
  replay_split checked2304_2312 checked2312_2320 i hl hh
private theorem checked2320_2324 (i : Nat) (hl : 2320 ≤ i) (hh : i < 2324) :
    checkRoot i = true :=
  checkBlock_sound (start := 2320) (count := 4) (by decide +kernel) i hl hh
private theorem checked2324_2328 (i : Nat) (hl : 2324 ≤ i) (hh : i < 2328) :
    checkRoot i = true :=
  checkBlock_sound (start := 2324) (count := 4) (by decide +kernel) i hl hh
private theorem checked2320_2328 (i : Nat) (hl : 2320 ≤ i) (hh : i < 2328) :
    checkRoot i = true :=
  replay_split checked2320_2324 checked2324_2328 i hl hh
private theorem checked2328_2332 (i : Nat) (hl : 2328 ≤ i) (hh : i < 2332) :
    checkRoot i = true :=
  checkBlock_sound (start := 2328) (count := 4) (by decide +kernel) i hl hh
private theorem checked2332_2336 (i : Nat) (hl : 2332 ≤ i) (hh : i < 2336) :
    checkRoot i = true :=
  checkBlock_sound (start := 2332) (count := 4) (by decide +kernel) i hl hh
private theorem checked2328_2336 (i : Nat) (hl : 2328 ≤ i) (hh : i < 2336) :
    checkRoot i = true :=
  replay_split checked2328_2332 checked2332_2336 i hl hh
private theorem checked2320_2336 (i : Nat) (hl : 2320 ≤ i) (hh : i < 2336) :
    checkRoot i = true :=
  replay_split checked2320_2328 checked2328_2336 i hl hh
private theorem checked2304_2336 (i : Nat) (hl : 2304 ≤ i) (hh : i < 2336) :
    checkRoot i = true :=
  replay_split checked2304_2320 checked2320_2336 i hl hh
private theorem checked2336_2340 (i : Nat) (hl : 2336 ≤ i) (hh : i < 2340) :
    checkRoot i = true :=
  checkBlock_sound (start := 2336) (count := 4) (by decide +kernel) i hl hh
private theorem checked2340_2344 (i : Nat) (hl : 2340 ≤ i) (hh : i < 2344) :
    checkRoot i = true :=
  checkBlock_sound (start := 2340) (count := 4) (by decide +kernel) i hl hh
private theorem checked2336_2344 (i : Nat) (hl : 2336 ≤ i) (hh : i < 2344) :
    checkRoot i = true :=
  replay_split checked2336_2340 checked2340_2344 i hl hh
private theorem checked2344_2348 (i : Nat) (hl : 2344 ≤ i) (hh : i < 2348) :
    checkRoot i = true :=
  checkBlock_sound (start := 2344) (count := 4) (by decide +kernel) i hl hh
private theorem checked2348_2352 (i : Nat) (hl : 2348 ≤ i) (hh : i < 2352) :
    checkRoot i = true :=
  checkBlock_sound (start := 2348) (count := 4) (by decide +kernel) i hl hh
private theorem checked2344_2352 (i : Nat) (hl : 2344 ≤ i) (hh : i < 2352) :
    checkRoot i = true :=
  replay_split checked2344_2348 checked2348_2352 i hl hh
private theorem checked2336_2352 (i : Nat) (hl : 2336 ≤ i) (hh : i < 2352) :
    checkRoot i = true :=
  replay_split checked2336_2344 checked2344_2352 i hl hh
private theorem checked2352_2356 (i : Nat) (hl : 2352 ≤ i) (hh : i < 2356) :
    checkRoot i = true :=
  checkBlock_sound (start := 2352) (count := 4) (by decide +kernel) i hl hh
private theorem checked2356_2360 (i : Nat) (hl : 2356 ≤ i) (hh : i < 2360) :
    checkRoot i = true :=
  checkBlock_sound (start := 2356) (count := 4) (by decide +kernel) i hl hh
private theorem checked2352_2360 (i : Nat) (hl : 2352 ≤ i) (hh : i < 2360) :
    checkRoot i = true :=
  replay_split checked2352_2356 checked2356_2360 i hl hh
private theorem checked2360_2364 (i : Nat) (hl : 2360 ≤ i) (hh : i < 2364) :
    checkRoot i = true :=
  checkBlock_sound (start := 2360) (count := 4) (by decide +kernel) i hl hh
private theorem checked2364_2368 (i : Nat) (hl : 2364 ≤ i) (hh : i < 2368) :
    checkRoot i = true :=
  checkBlock_sound (start := 2364) (count := 4) (by decide +kernel) i hl hh
private theorem checked2360_2368 (i : Nat) (hl : 2360 ≤ i) (hh : i < 2368) :
    checkRoot i = true :=
  replay_split checked2360_2364 checked2364_2368 i hl hh
private theorem checked2352_2368 (i : Nat) (hl : 2352 ≤ i) (hh : i < 2368) :
    checkRoot i = true :=
  replay_split checked2352_2360 checked2360_2368 i hl hh
private theorem checked2336_2368 (i : Nat) (hl : 2336 ≤ i) (hh : i < 2368) :
    checkRoot i = true :=
  replay_split checked2336_2352 checked2352_2368 i hl hh
private theorem checked2304_2368 (i : Nat) (hl : 2304 ≤ i) (hh : i < 2368) :
    checkRoot i = true :=
  replay_split checked2304_2336 checked2336_2368 i hl hh
private theorem checked2368_2372 (i : Nat) (hl : 2368 ≤ i) (hh : i < 2372) :
    checkRoot i = true :=
  checkBlock_sound (start := 2368) (count := 4) (by decide +kernel) i hl hh
private theorem checked2372_2376 (i : Nat) (hl : 2372 ≤ i) (hh : i < 2376) :
    checkRoot i = true :=
  checkBlock_sound (start := 2372) (count := 4) (by decide +kernel) i hl hh
private theorem checked2368_2376 (i : Nat) (hl : 2368 ≤ i) (hh : i < 2376) :
    checkRoot i = true :=
  replay_split checked2368_2372 checked2372_2376 i hl hh
private theorem checked2376_2380 (i : Nat) (hl : 2376 ≤ i) (hh : i < 2380) :
    checkRoot i = true :=
  checkBlock_sound (start := 2376) (count := 4) (by decide +kernel) i hl hh
private theorem checked2380_2384 (i : Nat) (hl : 2380 ≤ i) (hh : i < 2384) :
    checkRoot i = true :=
  checkBlock_sound (start := 2380) (count := 4) (by decide +kernel) i hl hh
private theorem checked2376_2384 (i : Nat) (hl : 2376 ≤ i) (hh : i < 2384) :
    checkRoot i = true :=
  replay_split checked2376_2380 checked2380_2384 i hl hh
private theorem checked2368_2384 (i : Nat) (hl : 2368 ≤ i) (hh : i < 2384) :
    checkRoot i = true :=
  replay_split checked2368_2376 checked2376_2384 i hl hh
private theorem checked2384_2388 (i : Nat) (hl : 2384 ≤ i) (hh : i < 2388) :
    checkRoot i = true :=
  checkBlock_sound (start := 2384) (count := 4) (by decide +kernel) i hl hh
private theorem checked2388_2392 (i : Nat) (hl : 2388 ≤ i) (hh : i < 2392) :
    checkRoot i = true :=
  checkBlock_sound (start := 2388) (count := 4) (by decide +kernel) i hl hh
private theorem checked2384_2392 (i : Nat) (hl : 2384 ≤ i) (hh : i < 2392) :
    checkRoot i = true :=
  replay_split checked2384_2388 checked2388_2392 i hl hh
private theorem checked2392_2396 (i : Nat) (hl : 2392 ≤ i) (hh : i < 2396) :
    checkRoot i = true :=
  checkBlock_sound (start := 2392) (count := 4) (by decide +kernel) i hl hh
private theorem checked2396_2400 (i : Nat) (hl : 2396 ≤ i) (hh : i < 2400) :
    checkRoot i = true :=
  checkBlock_sound (start := 2396) (count := 4) (by decide +kernel) i hl hh
private theorem checked2392_2400 (i : Nat) (hl : 2392 ≤ i) (hh : i < 2400) :
    checkRoot i = true :=
  replay_split checked2392_2396 checked2396_2400 i hl hh
private theorem checked2384_2400 (i : Nat) (hl : 2384 ≤ i) (hh : i < 2400) :
    checkRoot i = true :=
  replay_split checked2384_2392 checked2392_2400 i hl hh
private theorem checked2368_2400 (i : Nat) (hl : 2368 ≤ i) (hh : i < 2400) :
    checkRoot i = true :=
  replay_split checked2368_2384 checked2384_2400 i hl hh
private theorem checked2400_2404 (i : Nat) (hl : 2400 ≤ i) (hh : i < 2404) :
    checkRoot i = true :=
  checkBlock_sound (start := 2400) (count := 4) (by decide +kernel) i hl hh
private theorem checked2404_2408 (i : Nat) (hl : 2404 ≤ i) (hh : i < 2408) :
    checkRoot i = true :=
  checkBlock_sound (start := 2404) (count := 4) (by decide +kernel) i hl hh
private theorem checked2400_2408 (i : Nat) (hl : 2400 ≤ i) (hh : i < 2408) :
    checkRoot i = true :=
  replay_split checked2400_2404 checked2404_2408 i hl hh
private theorem checked2408_2412 (i : Nat) (hl : 2408 ≤ i) (hh : i < 2412) :
    checkRoot i = true :=
  checkBlock_sound (start := 2408) (count := 4) (by decide +kernel) i hl hh
private theorem checked2412_2416 (i : Nat) (hl : 2412 ≤ i) (hh : i < 2416) :
    checkRoot i = true :=
  checkBlock_sound (start := 2412) (count := 4) (by decide +kernel) i hl hh
private theorem checked2408_2416 (i : Nat) (hl : 2408 ≤ i) (hh : i < 2416) :
    checkRoot i = true :=
  replay_split checked2408_2412 checked2412_2416 i hl hh
private theorem checked2400_2416 (i : Nat) (hl : 2400 ≤ i) (hh : i < 2416) :
    checkRoot i = true :=
  replay_split checked2400_2408 checked2408_2416 i hl hh
private theorem checked2416_2420 (i : Nat) (hl : 2416 ≤ i) (hh : i < 2420) :
    checkRoot i = true :=
  checkBlock_sound (start := 2416) (count := 4) (by decide +kernel) i hl hh
private theorem checked2420_2424 (i : Nat) (hl : 2420 ≤ i) (hh : i < 2424) :
    checkRoot i = true :=
  checkBlock_sound (start := 2420) (count := 4) (by decide +kernel) i hl hh
private theorem checked2416_2424 (i : Nat) (hl : 2416 ≤ i) (hh : i < 2424) :
    checkRoot i = true :=
  replay_split checked2416_2420 checked2420_2424 i hl hh
private theorem checked2424_2428 (i : Nat) (hl : 2424 ≤ i) (hh : i < 2428) :
    checkRoot i = true :=
  checkBlock_sound (start := 2424) (count := 4) (by decide +kernel) i hl hh
private theorem checked2428_2432 (i : Nat) (hl : 2428 ≤ i) (hh : i < 2432) :
    checkRoot i = true :=
  checkBlock_sound (start := 2428) (count := 4) (by decide +kernel) i hl hh
private theorem checked2424_2432 (i : Nat) (hl : 2424 ≤ i) (hh : i < 2432) :
    checkRoot i = true :=
  replay_split checked2424_2428 checked2428_2432 i hl hh
private theorem checked2416_2432 (i : Nat) (hl : 2416 ≤ i) (hh : i < 2432) :
    checkRoot i = true :=
  replay_split checked2416_2424 checked2424_2432 i hl hh
private theorem checked2400_2432 (i : Nat) (hl : 2400 ≤ i) (hh : i < 2432) :
    checkRoot i = true :=
  replay_split checked2400_2416 checked2416_2432 i hl hh
private theorem checked2368_2432 (i : Nat) (hl : 2368 ≤ i) (hh : i < 2432) :
    checkRoot i = true :=
  replay_split checked2368_2400 checked2400_2432 i hl hh
private theorem checked2304_2432 (i : Nat) (hl : 2304 ≤ i) (hh : i < 2432) :
    checkRoot i = true :=
  replay_split checked2304_2368 checked2368_2432 i hl hh

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 2304 ≤ i)
    (hh : i < 2432) : AllExtensions (HasWitness edges) 8 (catalog8 i) 5 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked2304_2432 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots2304
