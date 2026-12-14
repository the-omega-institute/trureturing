/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Roots2944
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen
   digest: Check the extension trees for catalog roots starting at 2944. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots2944

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

open YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 5) := #[
  branch [(0, leaf 15123), (2, leaf 15124), (3, leaf 15088), (4, leaf 15125), (5, leaf 15126), (7, leaf 15089), (15, leaf 15090), (31, leaf 15091), (128, leaf 15127)],
  branch [(0, leaf 15128), (2, leaf 15129), (3, leaf 14701), (4, leaf 15130), (5, leaf 15131), (7, leaf 14702), (15, leaf 14703), (31, leaf 14704), (128, leaf 15132)],
  branch [(0, leaf 15133), (2, leaf 15103), (3, leaf 15095), (7, leaf 15096), (64, leaf 15107), (128, leaf 15134)],
  branch [(0, leaf 15135), (2, leaf 12470), (3, leaf 15084), (4, leaf 12471), (5, leaf 15136), (128, leaf 15137)],
  branch [(0, leaf 15138), (128, branch [(0, leaf 15871), (1, leaf 15872), (3, leaf 15873)]), (129, branch [(0, leaf 15874), (1, leaf 15875), (3, leaf 15876)]), (130, leaf 15139), (132, leaf 15140), (136, leaf 15141), (144, branch [(0, leaf 15877), (1, leaf 15878)]), (145, leaf 14692), (160, branch [(0, leaf 15879), (1, leaf 15880), (3, leaf 15873)]), (161, branch [(0, leaf 15874), (1, leaf 15875), (3, leaf 15876)]), (176, branch [(0, leaf 15877), (1, leaf 15881)]), (192, branch [(0, leaf 15882), (1, leaf 15883), (3, leaf 15873)]), (193, branch [(0, leaf 15874), (1, leaf 15875), (3, leaf 15876)]), (208, branch [(0, leaf 15877), (1, leaf 15884)]), (224, branch [(0, leaf 15879), (1, leaf 15880), (3, leaf 15873)]), (225, branch [(0, leaf 15874), (1, leaf 15875), (3, leaf 15876)]), (240, branch [(0, leaf 15877), (1, leaf 15881)])],
  branch [(0, leaf 14863), (1, leaf 14864), (2, leaf 15142), (3, leaf 15143)],
  branch [(0, leaf 15144), (1, leaf 14878), (3, leaf 15145), (7, leaf 15146), (15, leaf 15147), (31, leaf 15148)],
  branch [(0, leaf 15149), (1, leaf 14878), (2, leaf 15150), (3, leaf 15151), (7, leaf 15152), (15, leaf 15153)],
  branch [(0, leaf 15154), (2, leaf 15155), (3, leaf 15151), (4, leaf 15156), (5, leaf 15157), (7, leaf 15152), (15, leaf 15158), (31, leaf 15159), (32, leaf 15160)],
  branch [(0, leaf 15161), (2, leaf 15162), (3, leaf 14844), (7, leaf 14845), (15, leaf 14846), (31, leaf 14832), (128, leaf 15163)],
  branch [(0, leaf 15144), (1, leaf 14878), (3, leaf 15143)],
  branch [(0, leaf 15164), (2, leaf 15155), (3, leaf 15151), (4, leaf 15156), (5, leaf 15157), (7, leaf 15152), (15, leaf 15153), (128, leaf 15165)],
  branch [(0, leaf 14957), (1, leaf 14897), (2, leaf 14958), (3, leaf 14905)],
  branch [(0, leaf 15166), (1, leaf 15167), (2, leaf 15168), (3, leaf 14892), (7, leaf 14893), (15, leaf 14894), (31, leaf 14895)],
  branch [(0, leaf 15169), (1, leaf 14897), (2, leaf 15168), (3, leaf 14899), (7, leaf 14900), (15, leaf 14901)],
  branch [(0, leaf 14959), (1, leaf 14903), (2, leaf 15170), (3, leaf 14905)],
  branch [(0, leaf 15171), (1, leaf 15167), (2, leaf 14958), (3, leaf 14892), (7, leaf 14893), (15, leaf 14894), (31, leaf 14895)],
  branch [(0, leaf 15172), (1, leaf 14965), (2, leaf 14958), (17, leaf 14961), (19, leaf 14899), (23, leaf 14900), (31, leaf 14901)],
  branch [(0, leaf 15173), (1, leaf 15174), (17, leaf 14934), (19, leaf 14905), (64, leaf 15175)],
  branch [(0, leaf 15176), (1, leaf 15177), (2, leaf 15178), (3, leaf 15179), (4, leaf 15180), (17, leaf 14928), (34, leaf 15181), (81, leaf 14929), (98, leaf 15182), (209, branch [(0, leaf 15885), (1, leaf 15832)]), (211, branch [(0, leaf 15886), (1, leaf 15833)]), (213, leaf 14930), (215, leaf 14924), (217, leaf 14931), (219, leaf 14932), (223, leaf 14925), (226, branch [(0, leaf 15887), (2, leaf 15888)]), (227, branch [(0, leaf 15889), (2, leaf 15890)]), (241, branch [(0, leaf 15885), (1, leaf 15832)]), (242, branch [(0, leaf 15887), (2, leaf 15891)]), (243, branch [(0, leaf 15892), (1, leaf 15833), (2, leaf 15890)])],
  branch [(0, leaf 15183), (1, leaf 15174), (17, leaf 14934), (19, leaf 14911), (23, leaf 14912), (31, leaf 14901), (64, leaf 15175)],
  branch [(0, leaf 14962), (1, leaf 14897), (3, leaf 14905), (128, leaf 14963)],
  branch [(0, leaf 14964), (1, leaf 14965), (17, leaf 14966), (19, leaf 14905), (128, leaf 14967)],
  branch [(0, leaf 15184), (2, leaf 15185), (3, leaf 14892), (7, leaf 14893), (15, leaf 14894), (31, leaf 14895), (64, leaf 15186), (128, leaf 15187)],
  branch [(0, leaf 15188), (1, leaf 15189), (2, leaf 15190), (3, leaf 14899), (7, leaf 14900), (15, leaf 14901), (17, leaf 14961), (128, leaf 15191)],
  branch [(0, leaf 15192), (1, leaf 15174), (17, leaf 14934), (19, leaf 14905), (64, leaf 15175), (128, leaf 15193)],
  branch [(0, leaf 14974), (128, branch [(0, leaf 15893), (1, leaf 15894), (3, leaf 15839)]), (129, branch [(0, leaf 15895), (1, leaf 15896), (3, leaf 15842)]), (130, leaf 14943), (132, leaf 14975), (136, leaf 14976), (144, branch [(0, leaf 15897), (1, leaf 15898), (3, leaf 15899)]), (145, leaf 14977), (160, branch [(0, leaf 15900), (1, leaf 15901), (3, leaf 15839)]), (161, branch [(0, leaf 15895), (1, leaf 15896), (3, leaf 15842)]), (176, branch [(0, leaf 15897), (1, leaf 15898), (3, leaf 15899)]), (192, branch [(0, leaf 15902), (1, leaf 15903), (3, leaf 15839)]), (193, branch [(0, leaf 15895), (1, leaf 15896), (3, leaf 15842)]), (208, branch [(0, leaf 15897), (1, leaf 15904)]), (224, branch [(0, leaf 15900), (1, leaf 15901), (3, leaf 15839)]), (225, branch [(0, leaf 15895), (1, leaf 15896), (3, leaf 15842)]), (240, branch [(0, leaf 15897), (1, leaf 15904)])],
  branch [(0, leaf 15194), (1, leaf 15195), (2, leaf 15196), (3, leaf 15197)],
  branch [(0, leaf 15033), (1, leaf 15195), (3, leaf 15197), (128, leaf 15038)],
  branch [(0, leaf 15198), (64, leaf 15199), (128, leaf 15200), (192, branch [(0, leaf 15905), (1, leaf 15906), (3, leaf 15907)]), (193, branch [(0, leaf 15908), (1, leaf 15909), (3, leaf 15910)]), (194, leaf 15201), (195, leaf 15197), (196, leaf 15202), (197, leaf 15203), (200, leaf 15204), (201, leaf 15205), (208, branch [(0, leaf 15858), (1, leaf 15911)]), (209, leaf 15206), (224, branch [(0, leaf 15912), (1, leaf 15913), (3, leaf 15907)]), (225, branch [(0, leaf 15908), (1, leaf 15909), (3, leaf 15910)]), (240, branch [(0, leaf 15858), (1, leaf 15911)])],
  branch [(0, leaf 15207), (128, branch [(0, leaf 15914), (1, leaf 15915), (3, leaf 15916)]), (129, branch [(0, leaf 15908), (1, leaf 15909), (3, leaf 15910)]), (130, leaf 15208), (132, leaf 15209), (136, leaf 15210), (144, branch [(0, leaf 15858), (1, leaf 15917)]), (145, leaf 15211), (160, branch [(0, leaf 15912), (1, leaf 15913), (3, leaf 15916)]), (161, branch [(0, leaf 15908), (1, leaf 15909), (3, leaf 15910)]), (176, branch [(0, leaf 15858), (1, leaf 15918)]), (192, branch [(0, leaf 15905), (1, leaf 15906), (3, leaf 15916)]), (193, branch [(0, leaf 15908), (1, leaf 15909), (3, leaf 15910)]), (208, branch [(0, leaf 15858), (1, leaf 15919)]), (224, branch [(0, leaf 15912), (1, leaf 15913), (3, leaf 15916)]), (225, branch [(0, leaf 15908), (1, leaf 15909), (3, leaf 15910)]), (240, branch [(0, leaf 15858), (1, leaf 15918)])],
  branch [(0, leaf 14863), (1, leaf 15212), (2, leaf 15213), (3, leaf 15214)],
  branch [(0, leaf 15215), (1, leaf 15034), (3, leaf 15214)],
  branch [(0, leaf 15216), (1, leaf 15212), (3, leaf 15214)],
  branch [(0, leaf 15217), (2, leaf 15218), (3, leaf 15219), (4, leaf 15220), (5, leaf 15221), (7, leaf 15222), (15, leaf 15223), (64, leaf 15224), (128, leaf 15225)],
  branch [(0, leaf 14767), (1, leaf 14790), (2, leaf 15226), (3, leaf 15067)],
  branch [(0, leaf 14789), (1, leaf 14790), (3, leaf 15067), (128, leaf 14794)],
  branch [(0, leaf 15227), (1, leaf 15228), (17, leaf 15229), (19, leaf 15067), (64, leaf 15230), (128, leaf 15231)],
  branch [(0, leaf 15232), (64, leaf 15233), (128, leaf 15234), (192, branch [(0, leaf 15920), (1, leaf 15921), (3, leaf 15922)]), (193, branch [(0, leaf 15923), (1, leaf 15924), (3, leaf 15925)]), (194, leaf 15235), (195, leaf 15236), (196, leaf 15237), (197, leaf 15238), (199, leaf 15239), (200, leaf 15240), (201, leaf 15241), (208, branch [(0, leaf 15926), (1, leaf 15927)]), (209, leaf 15242), (215, leaf 15243), (224, branch [(0, leaf 15928), (1, leaf 15929), (3, leaf 15922)]), (225, branch [(0, leaf 15923), (1, leaf 15924), (3, leaf 15925)]), (240, branch [(0, leaf 15926), (1, leaf 15927)]), (247, leaf 15244)],
  branch [(0, leaf 15245), (1, leaf 15246), (2, leaf 15247), (3, leaf 15053), (17, leaf 15248), (64, leaf 15249), (128, leaf 15250)],
  branch [(0, leaf 15251), (128, branch [(0, leaf 15930), (1, leaf 15931), (3, leaf 15868)]), (129, branch [(0, leaf 15923), (1, leaf 15924), (3, leaf 15870)]), (130, leaf 15252), (132, leaf 15253), (136, leaf 15254), (144, branch [(0, leaf 15926), (1, leaf 15878)]), (145, leaf 15255), (160, branch [(0, leaf 15928), (1, leaf 15929), (3, leaf 15868)]), (161, branch [(0, leaf 15923), (1, leaf 15924), (3, leaf 15870)]), (176, branch [(0, leaf 15926), (1, leaf 15881)]), (192, branch [(0, leaf 15920), (1, leaf 15921), (3, leaf 15868)]), (193, branch [(0, leaf 15923), (1, leaf 15924), (3, leaf 15870)]), (208, branch [(0, leaf 15926), (1, leaf 15884)]), (224, branch [(0, leaf 15928), (1, leaf 15929), (3, leaf 15868)]), (225, branch [(0, leaf 15923), (1, leaf 15924), (3, leaf 15870)]), (240, branch [(0, leaf 15926), (1, leaf 15881)])],
  branch [(0, leaf 15256), (1, leaf 15257), (3, leaf 15258)],
  branch [(0, branch [(0, leaf 15932), (1, leaf 15933), (2, leaf 15934), (3, leaf 15935)]), (1, branch [(0, leaf 15936), (1, leaf 15937), (3, leaf 15938)]), (2, leaf 15259), (4, leaf 15260), (8, leaf 15261), (16, branch [(0, leaf 15939), (1, leaf 15940)]), (17, leaf 15262), (32, branch [(0, leaf 15941), (1, leaf 15942), (3, leaf 15935)]), (33, branch [(0, leaf 15936), (1, leaf 15937), (3, leaf 15938)]), (48, branch [(0, leaf 15939), (1, leaf 15943)]), (64, branch [(0, leaf 15944), (1, leaf 15945), (3, leaf 15946)]), (65, branch [(0, leaf 15947), (1, leaf 15948), (3, leaf 15938)]), (66, leaf 15263), (67, leaf 15264), (68, leaf 15265), (69, leaf 15266), (71, leaf 15267), (72, leaf 15268), (73, leaf 15269), (80, branch [(0, leaf 15949), (1, leaf 15950)]), (81, leaf 15270), (96, branch [(0, leaf 15951), (1, leaf 15952), (3, leaf 15946)]), (97, branch [(0, leaf 15947), (1, leaf 15948), (3, leaf 15938)]), (112, branch [(0, leaf 15949), (1, leaf 15943)]), (128, branch [(0, leaf 15953), (1, leaf 15954), (3, leaf 15946)]), (129, branch [(0, leaf 15936), (1, leaf 15937), (3, leaf 15938)]), (144, branch [(0, leaf 15939), (1, leaf 15955)]), (160, branch [(0, leaf 15941), (1, leaf 15942), (3, leaf 15946)]), (161, branch [(0, leaf 15936), (1, leaf 15937), (3, leaf 15938)]), (176, branch [(0, leaf 15939), (1, leaf 15943)]), (192, branch [(0, leaf 15956), (64, leaf 15957), (192, branch [(0, leaf 7523), (1, leaf 7524), (3, leaf 7525)]), (193, branch [(0, leaf 7523), (1, leaf 7526), (3, leaf 7527)]), (194, leaf 15958), (196, leaf 15959), (200, leaf 15960), (208, branch [(0, leaf 7523), (1, leaf 7528)]), (209, leaf 15961), (224, branch [(0, leaf 7523), (1, leaf 7524), (3, leaf 7525)]), (225, branch [(0, leaf 7523), (1, leaf 7526), (3, leaf 7527)]), (240, branch [(0, leaf 7523), (1, leaf 7528)]), (448, leaf 15962)]), (193, branch [(0, leaf 15963), (64, leaf 15964), (192, branch [(0, leaf 7529), (1, leaf 7530), (3, leaf 7531)]), (193, branch [(0, leaf 7529), (1, leaf 7532), (3, leaf 7531)]), (194, leaf 15938), (196, leaf 15965), (200, leaf 15966), (208, leaf 15967), (224, branch [(0, leaf 7529), (1, leaf 7530), (3, leaf 7531)]), (225, branch [(0, leaf 7529), (1, leaf 7532), (3, leaf 7531)]), (448, leaf 15968)]), (208, branch [(0, leaf 15969), (64, leaf 15970), (192, branch [(0, leaf 7533), (1, leaf 7534)]), (193, leaf 15950), (194, leaf 15971), (196, leaf 15972), (200, leaf 15973), (208, branch [(0, leaf 7533), (1, leaf 7534)]), (224, branch [(0, leaf 7533), (1, leaf 7534)]), (240, branch [(0, leaf 7533), (1, leaf 7534)]), (448, leaf 15974)]), (224, branch [(0, leaf 15975), (64, leaf 15976), (192, branch [(0, leaf 7535), (1, leaf 7536), (3, leaf 7525)]), (193, branch [(0, leaf 7535), (1, leaf 7537), (3, leaf 7527)]), (194, leaf 15958), (196, leaf 15959), (200, leaf 15960), (208, branch [(0, leaf 7535), (1, leaf 7538)]), (209, leaf 15961), (224, branch [(0, leaf 7535), (1, leaf 7536), (3, leaf 7525)]), (225, branch [(0, leaf 7535), (1, leaf 7537), (3, leaf 7527)]), (240, branch [(0, leaf 7535), (1, leaf 7538)]), (448, leaf 15962)]), (225, branch [(0, leaf 15963), (64, leaf 15964), (192, branch [(0, leaf 7529), (1, leaf 7530), (3, leaf 7531)]), (193, branch [(0, leaf 7529), (1, leaf 7532), (3, leaf 7531)]), (194, leaf 15938), (196, leaf 15965), (200, leaf 15966), (208, leaf 15977), (224, branch [(0, leaf 7529), (1, leaf 7530), (3, leaf 7531)]), (225, branch [(0, leaf 7529), (1, leaf 7532), (3, leaf 7531)]), (448, leaf 15968)]), (240, branch [(0, leaf 15969), (64, leaf 15970), (192, branch [(0, leaf 7533), (1, leaf 7539)]), (193, leaf 15943), (194, leaf 15971), (196, leaf 15972), (200, leaf 15973), (208, branch [(0, leaf 7533), (1, leaf 7539)]), (224, branch [(0, leaf 7533), (1, leaf 7539)]), (240, branch [(0, leaf 7533), (1, leaf 7539)]), (448, leaf 15974)])],
  branch [(0, leaf 15271), (1, leaf 15272), (2, leaf 15273), (3, leaf 15274), (5, leaf 15275), (6, leaf 8919), (7, leaf 8920), (11, leaf 10093), (13, leaf 10092), (14, leaf 8923), (15, leaf 15276), (23, leaf 8925), (31, leaf 15277), (55, leaf 8927), (63, leaf 15278), (119, leaf 8929), (127, leaf 15279), (247, leaf 15280), (255, leaf 15281)],
  branch [(0, leaf 15282), (1, leaf 9032), (2, leaf 15283), (3, leaf 15284), (7, leaf 15285), (15, leaf 15286)],
  branch [(0, leaf 15287), (1, leaf 15288), (2, leaf 8935), (3, leaf 15289), (7, leaf 15290), (15, leaf 15286)],
  branch [(0, leaf 15291), (1, leaf 15292), (2, leaf 15293), (3, leaf 15294), (5, leaf 15295), (6, leaf 15296), (7, leaf 8946), (11, leaf 15297), (13, leaf 15298), (14, leaf 8923), (15, leaf 15276), (23, leaf 8948), (31, leaf 15277), (55, leaf 8950), (63, leaf 15278), (119, leaf 8952), (127, leaf 15279), (247, leaf 15299), (255, leaf 15281)],
  branch [(0, leaf 15300), (1, leaf 15288), (2, leaf 8907), (3, leaf 15289), (7, leaf 15290), (15, leaf 15301), (31, leaf 15302)],
  branch [(0, leaf 15303), (1, leaf 15304), (2, leaf 15305), (3, leaf 15306), (6, leaf 15307), (7, leaf 15308), (14, leaf 8979), (15, leaf 15309), (17, leaf 15310), (19, leaf 15311), (23, leaf 15312), (31, leaf 15313), (49, leaf 15314), (51, leaf 15315), (55, leaf 15316), (63, leaf 15317), (127, leaf 15279), (177, branch [(0, leaf 15978), (1, leaf 15979)]), (179, branch [(0, leaf 15980), (1, leaf 15981)]), (181, branch [(0, leaf 15978), (1, leaf 15982)]), (183, branch [(0, leaf 15983), (1, leaf 15984)]), (241, branch [(0, leaf 15978), (1, leaf 15979)]), (243, branch [(0, leaf 15980), (1, leaf 15981)]), (245, branch [(0, leaf 15978), (1, leaf 15982)]), (247, branch [(0, leaf 15983), (1, leaf 15984)]), (249, leaf 15318), (251, leaf 15319), (255, leaf 15281)],
  branch [(0, leaf 15320), (1, leaf 15321), (2, leaf 15322), (3, leaf 15323), (6, leaf 15324), (7, leaf 15325), (14, leaf 15326), (15, leaf 15327), (17, leaf 15328), (19, leaf 15329), (23, leaf 15330), (31, leaf 15331), (49, leaf 15332), (51, leaf 15333), (55, leaf 15334), (63, leaf 15335), (127, leaf 15336), (177, branch [(0, leaf 15985), (1, leaf 15986)]), (179, branch [(0, leaf 15987), (1, leaf 15988)]), (181, branch [(0, leaf 15985), (1, leaf 15989)]), (183, branch [(0, leaf 15990), (1, leaf 15991)]), (241, branch [(0, leaf 15985), (1, leaf 15986)]), (243, branch [(0, leaf 15987), (1, leaf 15988)]), (245, branch [(0, leaf 15985), (1, leaf 15989)]), (247, branch [(0, leaf 15990), (1, leaf 15991)]), (249, leaf 15337), (251, leaf 15338), (255, leaf 15339)],
  branch [(0, leaf 15340), (1, leaf 15341), (2, leaf 15342), (3, leaf 15343), (5, leaf 15344), (6, leaf 15345), (7, leaf 15346), (11, leaf 9008), (13, leaf 15347), (14, leaf 9010), (15, leaf 15348), (23, leaf 9011), (31, leaf 15349), (55, leaf 15350), (63, leaf 15351), (119, leaf 15352), (127, leaf 15279), (247, leaf 15353), (255, leaf 15281)],
  branch [(0, leaf 15354), (1, leaf 15288), (2, leaf 8958), (3, leaf 15289), (7, leaf 15290), (15, leaf 15355)],
  branch [(0, leaf 15356), (1, leaf 15288), (2, leaf 15283), (3, leaf 15289), (7, leaf 15290), (15, leaf 15286)],
  branch [(0, leaf 15291), (1, leaf 15292), (2, leaf 15293), (3, leaf 15357), (5, leaf 15295), (6, leaf 15296), (7, leaf 8950), (11, leaf 15297), (13, leaf 15298), (14, leaf 8923), (15, leaf 15276), (31, leaf 15277), (63, leaf 15278), (71, leaf 8952), (127, leaf 15279), (199, leaf 15299), (255, leaf 15281)],
  branch [(0, leaf 15358), (1, leaf 8906), (2, leaf 8958), (3, leaf 15359), (7, leaf 15360), (15, leaf 15361), (31, leaf 15362), (63, leaf 15363), (127, leaf 15364), (255, leaf 15365)],
  branch [(0, leaf 15303), (1, leaf 15366), (2, leaf 15305), (3, leaf 15367), (5, leaf 15368), (6, leaf 15307), (7, leaf 15369), (11, leaf 10093), (13, leaf 10092), (14, leaf 8979), (15, leaf 15309), (23, leaf 15370), (31, leaf 15313), (55, leaf 15371), (63, leaf 15317), (119, leaf 8929), (127, leaf 15279), (247, leaf 15280), (255, leaf 15281)],
  branch [(0, leaf 15320), (1, leaf 15372), (2, leaf 15322), (3, leaf 15373), (5, leaf 15374), (6, leaf 15324), (7, leaf 15375), (11, leaf 10093), (13, leaf 10092), (14, leaf 15326), (15, leaf 15327), (23, leaf 15376), (31, leaf 15331), (55, leaf 15377), (63, leaf 15335), (119, leaf 8929), (127, leaf 15336), (247, leaf 15378), (255, leaf 15339)],
  branch [(0, leaf 15340), (1, leaf 15341), (2, leaf 15342), (3, leaf 15343), (5, leaf 15344), (6, leaf 15345), (7, leaf 15346), (11, leaf 9008), (13, leaf 15347), (14, leaf 9010), (15, leaf 15348), (23, leaf 9011), (31, leaf 15349), (55, leaf 15350), (63, leaf 15351), (119, leaf 15352), (127, leaf 15279), (247, leaf 15353), (255, leaf 15281)],
  branch [(0, leaf 15379), (1, leaf 9032), (2, leaf 15283), (3, leaf 15284), (7, leaf 15285), (15, leaf 15355)],
  branch [(0, leaf 15354), (1, leaf 15288), (2, leaf 8958), (3, leaf 15289), (7, leaf 15290), (15, leaf 15355)],
  branch [(0, leaf 15356), (1, leaf 15288), (2, leaf 15283), (3, leaf 15289), (7, leaf 15290), (15, leaf 15286)],
  branch [(0, leaf 15320), (1, leaf 15380), (2, leaf 15322), (3, leaf 15381), (5, leaf 15382), (6, leaf 15324), (7, leaf 15383), (11, leaf 15297), (13, leaf 15298), (14, leaf 15326), (15, leaf 15327), (23, leaf 15384), (31, leaf 15331), (55, leaf 15385), (63, leaf 15335), (119, leaf 8952), (127, leaf 15336), (247, leaf 15386), (255, leaf 15339)],
  branch [(0, leaf 15340), (1, leaf 15341), (2, leaf 15342), (3, leaf 15343), (5, leaf 15344), (6, leaf 15345), (7, leaf 15346), (11, leaf 9008), (13, leaf 15347), (14, leaf 9010), (15, leaf 15348), (23, leaf 9011), (31, leaf 15349), (55, leaf 15350), (63, leaf 15351), (119, leaf 15352), (127, leaf 15279), (247, leaf 15353), (255, leaf 15281)],
  branch [(0, leaf 15354), (1, leaf 15288), (2, leaf 8958), (3, leaf 15289), (7, leaf 15290), (15, leaf 15301), (31, leaf 15387), (63, leaf 15388), (127, leaf 15364), (255, leaf 15365)],
  branch [(0, leaf 15356), (1, leaf 15288), (2, leaf 15283), (3, leaf 15289), (7, leaf 15290), (15, leaf 15301), (31, leaf 15302)],
  branch [(0, leaf 15379), (1, leaf 15389), (2, leaf 15390), (3, leaf 15391), (6, leaf 15392), (7, leaf 15393), (14, leaf 15326), (15, leaf 8994), (17, leaf 15394), (19, leaf 15395), (23, leaf 15396), (31, leaf 8996), (49, leaf 15332), (51, leaf 15333), (55, leaf 15334), (63, leaf 8998), (127, leaf 8930), (177, branch [(0, leaf 15992), (1, leaf 15993)]), (179, branch [(0, leaf 15994), (1, leaf 15988)]), (181, branch [(0, leaf 15992), (1, leaf 15989)]), (183, branch [(0, leaf 15995), (1, leaf 15991)]), (241, branch [(0, leaf 15992), (1, leaf 15993)]), (243, branch [(0, leaf 15994), (1, leaf 15988)]), (245, branch [(0, leaf 15992), (1, leaf 15989)]), (247, branch [(0, leaf 15995), (1, leaf 15991)]), (249, leaf 15397), (251, leaf 15398), (255, leaf 15399)],
  branch [(0, leaf 15354), (1, leaf 15400), (2, leaf 15401), (3, leaf 15402), (5, leaf 15403), (6, leaf 15404), (7, leaf 15405), (11, leaf 9008), (13, leaf 15347), (14, leaf 15406), (15, leaf 15348), (23, leaf 15407), (31, leaf 15349), (55, leaf 15408), (63, leaf 15351), (119, leaf 15352), (127, leaf 15279), (247, leaf 15353), (255, leaf 15281)],
  branch [(0, leaf 15356), (1, leaf 15409), (2, leaf 15410), (3, leaf 15411), (5, leaf 15412), (6, leaf 15413), (7, leaf 15414), (11, leaf 15415), (13, leaf 15416), (14, leaf 15417), (15, leaf 15418), (23, leaf 15419), (31, leaf 15420), (55, leaf 15421), (63, leaf 15422), (119, leaf 15352), (127, leaf 15336), (247, leaf 15423), (255, leaf 15339)],
  branch [(0, leaf 15424), (1, leaf 15288), (2, leaf 15283), (3, leaf 15289), (7, leaf 15290), (15, leaf 15355)],
  branch [(0, leaf 15425), (1, leaf 9032), (2, leaf 8935), (3, leaf 15426), (7, leaf 15427), (15, leaf 15286)],
  branch [(0, leaf 15428), (1, leaf 8906), (2, leaf 8907), (3, leaf 15429), (7, leaf 15430), (15, leaf 15431), (31, leaf 15302)],
  branch [(0, leaf 15432), (1, leaf 15433), (2, leaf 15434), (3, leaf 15435), (6, leaf 15436), (7, leaf 15437), (14, leaf 8923), (15, leaf 15276), (17, leaf 15438), (19, leaf 15439), (23, leaf 15440), (31, leaf 15277), (49, leaf 15441), (51, leaf 15315), (55, leaf 15442), (63, leaf 15278), (127, leaf 15279), (177, branch [(0, leaf 15996), (1, leaf 15997)]), (179, branch [(0, leaf 15998), (1, leaf 15999)]), (181, branch [(0, leaf 15996), (1, leaf 16000)]), (183, branch [(0, leaf 16001), (1, leaf 16002)]), (241, branch [(0, leaf 15996), (1, leaf 15997)]), (243, branch [(0, leaf 15998), (1, leaf 15999)]), (245, branch [(0, leaf 15996), (1, leaf 16000)]), (247, branch [(0, leaf 16001), (1, leaf 16002)]), (249, leaf 15443), (251, leaf 15444), (255, leaf 15281)],
  branch [(0, leaf 15445), (1, leaf 9913), (2, leaf 8958), (17, leaf 15446), (19, leaf 15359), (23, leaf 15360), (31, leaf 15355)],
  branch [(0, leaf 15447), (1, leaf 8966), (2, leaf 15283), (17, leaf 15448), (19, leaf 15284), (23, leaf 15285), (31, leaf 15286)],
  branch [(0, leaf 15449), (1, leaf 15288), (2, leaf 15450), (3, leaf 15289), (7, leaf 15290), (15, leaf 15286)],
  branch [(0, leaf 8905), (1, leaf 8906), (2, leaf 8907), (3, leaf 15429), (7, leaf 15430), (15, leaf 15431), (31, leaf 15302)],
  branch [(0, leaf 15271), (1, leaf 15272), (2, leaf 15273), (3, leaf 15274), (5, leaf 15275), (6, leaf 8919), (7, leaf 8927), (11, leaf 10093), (13, leaf 10092), (14, leaf 8923), (15, leaf 15276), (31, leaf 15277), (63, leaf 15278), (71, leaf 8929), (127, leaf 15279), (199, leaf 15280), (255, leaf 15281)],
  branch [(0, leaf 15451), (1, leaf 9032), (2, leaf 8958), (3, leaf 15359), (7, leaf 15360), (15, leaf 15355)],
  branch [(0, leaf 15282), (1, leaf 9032), (2, leaf 15283), (3, leaf 15284), (7, leaf 15285), (15, leaf 15286)],
  branch [(0, leaf 15287), (1, leaf 15288), (2, leaf 8935), (3, leaf 15289), (7, leaf 15290), (15, leaf 15286)],
  branch [(0, leaf 15291), (1, leaf 15292), (2, leaf 15293), (3, leaf 15452), (5, leaf 15295), (6, leaf 15296), (7, leaf 8950), (13, leaf 15298), (14, leaf 8923), (15, leaf 15276), (31, leaf 15277), (59, leaf 15297), (63, leaf 15278), (71, leaf 8952), (127, leaf 15279), (199, leaf 15299), (255, leaf 15281)],
  branch [(0, leaf 15358), (1, leaf 8906), (2, leaf 8958), (3, leaf 15359), (7, leaf 15360), (15, leaf 15361), (31, leaf 15362), (63, leaf 15363), (127, leaf 15364), (255, leaf 15365)],
  branch [(0, leaf 15453), (1, leaf 8906), (2, leaf 15283), (3, leaf 15284), (7, leaf 15285), (15, leaf 15454), (31, leaf 15302)],
  branch [(0, leaf 15300), (1, leaf 15288), (2, leaf 8907), (3, leaf 15289), (7, leaf 15290), (15, leaf 15301), (31, leaf 15302)],
  branch [(0, leaf 15303), (1, leaf 15304), (2, leaf 15305), (3, leaf 9919), (17, leaf 15310), (19, leaf 15311), (22, leaf 15307), (23, leaf 15312), (30, leaf 8979), (31, leaf 15313), (35, leaf 15455), (49, leaf 15314), (51, leaf 15315), (55, leaf 15316), (63, leaf 15317), (111, leaf 15309), (127, leaf 15279), (177, branch [(0, leaf 15978), (1, leaf 15979)]), (179, branch [(0, leaf 15980), (1, leaf 15981)]), (181, branch [(0, leaf 15978), (1, leaf 15982)]), (183, branch [(0, leaf 15983), (1, leaf 15984)]), (227, leaf 15456), (241, branch [(0, leaf 15978), (1, leaf 15979)]), (243, branch [(0, leaf 15980), (1, leaf 15981)]), (245, branch [(0, leaf 15978), (1, leaf 15982)]), (247, branch [(0, leaf 15983), (1, leaf 15984)]), (249, leaf 15318), (251, leaf 15319), (255, leaf 15281)],
  branch [(0, leaf 15320), (1, leaf 15321), (2, leaf 15322), (3, leaf 15323), (6, leaf 15324), (7, leaf 15325), (14, leaf 15326), (15, leaf 15327), (17, leaf 15328), (19, leaf 15329), (23, leaf 15330), (31, leaf 15331), (49, leaf 15332), (51, leaf 15333), (55, leaf 15334), (63, leaf 15335), (127, leaf 15336), (177, branch [(0, leaf 15985), (1, leaf 16003)]), (179, branch [(0, leaf 15987), (1, leaf 15988)]), (181, branch [(0, leaf 15985), (1, leaf 15989)]), (183, branch [(0, leaf 15990), (1, leaf 15991)]), (241, branch [(0, leaf 15985), (1, leaf 16003)]), (243, branch [(0, leaf 15987), (1, leaf 15988)]), (245, branch [(0, leaf 15985), (1, leaf 15989)]), (247, branch [(0, leaf 15990), (1, leaf 15991)]), (249, leaf 15337), (251, leaf 15338), (255, leaf 15339)],
  branch [(0, leaf 15340), (1, leaf 15341), (2, leaf 15342), (3, leaf 15343), (5, leaf 15344), (6, leaf 15345), (7, leaf 15346), (11, leaf 9008), (13, leaf 15347), (14, leaf 9010), (15, leaf 15348), (23, leaf 9011), (31, leaf 15349), (55, leaf 15350), (63, leaf 15351), (119, leaf 15352), (127, leaf 15279), (247, leaf 15353), (255, leaf 15281)],
  branch [(0, leaf 15379), (1, leaf 8966), (2, leaf 15283), (17, leaf 15448), (19, leaf 15284), (23, leaf 15285), (31, leaf 15355)],
  branch [(0, leaf 15354), (1, leaf 15288), (2, leaf 8958), (3, leaf 15289), (7, leaf 15290), (15, leaf 15355)],
  branch [(0, leaf 15356), (1, leaf 15288), (2, leaf 15283), (3, leaf 15289), (7, leaf 15290), (15, leaf 15286)],
  branch [(0, leaf 15457), (1, leaf 15458), (17, leaf 15459), (19, leaf 15460), (23, leaf 15461), (31, leaf 15286), (128, leaf 15462)],
  branch [(0, leaf 9062), (1, leaf 9032), (3, leaf 15426), (7, leaf 15427), (15, leaf 15286), (128, leaf 9063)],
  branch [(0, leaf 9064), (1, leaf 8906), (3, leaf 15429), (7, leaf 15430), (15, leaf 15431), (31, leaf 15302), (128, leaf 9065)],
  branch [(0, leaf 15463), (1, leaf 9068), (17, leaf 9069), (49, leaf 15441), (51, leaf 15315), (55, leaf 15442), (63, leaf 15278), (127, leaf 15279), (128, leaf 15464), (129, leaf 15465), (145, leaf 15466), (177, branch [(0, leaf 16004), (1, leaf 15997), (2, leaf 16005)]), (179, branch [(0, leaf 16006), (1, leaf 15999), (2, leaf 16005)]), (181, branch [(0, leaf 16004), (1, leaf 16000), (2, leaf 16005)]), (183, branch [(0, leaf 16007), (1, leaf 16002), (2, leaf 16005)]), (241, branch [(0, leaf 16004), (1, leaf 15997), (2, leaf 16005)]), (243, branch [(0, leaf 16006), (1, leaf 15999), (2, leaf 16005)]), (245, branch [(0, leaf 16004), (1, leaf 16000), (2, leaf 16005)]), (247, branch [(0, leaf 16007), (1, leaf 16002), (2, leaf 16005)]), (249, leaf 15443), (251, leaf 15444), (255, leaf 15281)],
  branch [(0, leaf 15467), (1, leaf 9913), (17, leaf 15446), (19, leaf 15359), (23, leaf 15360), (31, leaf 15355), (128, leaf 9948)],
  branch [(0, leaf 15468), (1, leaf 8966), (17, leaf 15448), (19, leaf 15284), (23, leaf 15285), (31, leaf 15286), (128, leaf 15469)],
  branch [(0, leaf 15470), (2, leaf 15471), (3, leaf 15289), (7, leaf 15290), (15, leaf 15286), (128, leaf 15472)],
  branch [(0, leaf 15473), (128, branch [(0, leaf 16008), (1, leaf 16009), (3, leaf 16010), (7, leaf 16011)]), (129, branch [(0, leaf 16012), (1, leaf 13817), (3, leaf 16013), (7, leaf 16014)]), (130, leaf 15365), (132, leaf 15474), (136, leaf 15281), (144, branch [(0, leaf 16015), (1, leaf 13232), (3, leaf 16016)]), (145, leaf 15475), (160, branch [(0, leaf 16017), (1, leaf 16018), (3, leaf 16019)]), (161, branch [(0, leaf 16012), (1, leaf 13817), (3, leaf 16019)]), (176, branch [(0, leaf 16015), (1, leaf 13243)]), (192, branch [(0, leaf 16020), (1, leaf 16021), (3, leaf 16022)]), (193, branch [(0, leaf 16012), (1, leaf 13817), (3, leaf 16022)]), (208, branch [(0, leaf 16015), (1, leaf 13232), (3, leaf 16016)]), (224, branch [(0, leaf 16017), (1, leaf 16018), (3, leaf 16019)]), (225, branch [(0, leaf 16012), (1, leaf 13817), (3, leaf 16019)]), (240, branch [(0, leaf 16015), (1, leaf 13243)])],
  branch [(0, leaf 10211), (1, leaf 13083), (2, leaf 15476), (3, leaf 15477)],
  branch [(0, leaf 15478), (1, leaf 15479), (2, leaf 15480), (3, leaf 15481), (7, leaf 15482), (15, leaf 15483), (31, leaf 15484)],
  branch [(0, leaf 15485), (1, leaf 15486), (2, leaf 15487), (3, leaf 15488), (7, leaf 15489), (15, leaf 15490), (31, leaf 15491)],
  branch [(0, leaf 7404), (1, leaf 13083), (2, leaf 15492), (3, leaf 15493), (7, leaf 15494), (15, leaf 15495), (31, leaf 15491)],
  branch [(0, leaf 15496), (1, leaf 15497), (2, leaf 15498), (17, leaf 15499), (49, leaf 15500), (177, branch [(0, leaf 16023), (1, leaf 16024)]), (179, branch [(0, leaf 16023), (1, leaf 16025)]), (181, leaf 15501), (183, leaf 15502), (185, leaf 15503), (187, leaf 15504), (191, leaf 15505), (241, branch [(0, leaf 16023), (1, leaf 16024)]), (243, branch [(0, leaf 16023), (1, leaf 16025)])],
  branch [(0, leaf 7900), (1, leaf 15506), (2, leaf 15487), (17, leaf 10260), (19, leaf 15488), (23, leaf 15489), (31, leaf 15507)],
  branch [(0, leaf 15508), (1, leaf 13083), (2, leaf 15509), (3, leaf 15493), (7, leaf 15494), (15, leaf 15507)],
  branch [(0, leaf 7901), (1, leaf 15510), (2, leaf 15511), (3, leaf 15477)],
  branch [(0, leaf 15478), (1, leaf 15479), (2, leaf 15480), (3, leaf 15481), (7, leaf 15482), (15, leaf 15483), (31, leaf 15484)],
  branch [(0, leaf 15496), (1, leaf 15512), (2, leaf 15498), (3, leaf 15513), (7, leaf 15502), (15, leaf 15505)],
  branch [(0, leaf 7900), (1, leaf 15514), (2, leaf 15487), (3, leaf 15488), (7, leaf 15489), (15, leaf 15507)],
  branch [(0, leaf 7901), (1, leaf 15510), (2, leaf 15511), (3, leaf 15477)],
  branch [(0, leaf 15496), (1, leaf 15479), (2, leaf 15498), (3, leaf 15515), (7, leaf 15502), (15, leaf 15516), (31, leaf 15517)],
  branch [(0, leaf 7900), (1, leaf 15486), (2, leaf 15487), (3, leaf 15488), (7, leaf 15489), (15, leaf 15490), (31, leaf 15484)],
  branch [(0, leaf 15508), (1, leaf 13083), (2, leaf 15509), (3, leaf 15493), (7, leaf 15494), (15, leaf 15495), (31, leaf 15518), (63, leaf 15519), (127, leaf 15520), (255, leaf 15521)],
  branch [(0, leaf 7901), (1, leaf 15510), (2, leaf 15511), (3, leaf 15493), (7, leaf 15494), (15, leaf 15495), (31, leaf 15491)],
  branch [(0, leaf 15522), (1, leaf 15523), (2, leaf 15487), (17, leaf 15524), (49, leaf 15525), (177, branch [(0, leaf 16026), (1, leaf 16027)]), (179, branch [(0, leaf 16026), (1, leaf 16028)]), (181, leaf 15526), (183, leaf 15527), (185, leaf 15528), (187, leaf 15529), (191, leaf 15530), (241, branch [(0, leaf 16026), (1, leaf 16027)]), (243, branch [(0, leaf 16026), (1, leaf 16028)]), (255, leaf 15531)],
  branch [(0, leaf 15532), (1, leaf 13083), (2, leaf 15533), (3, leaf 15534), (7, leaf 15535), (15, leaf 15505)],
  branch [(0, leaf 7901), (1, leaf 15510), (2, leaf 15511), (3, leaf 15493), (7, leaf 15494), (15, leaf 15507)],
  branch [(0, leaf 9960), (1, leaf 15512), (2, leaf 15536), (3, leaf 15477)],
  branch [(0, leaf 15537), (1, leaf 15479), (2, leaf 15538), (3, leaf 15539), (7, leaf 15540), (15, leaf 15541), (31, leaf 15491)],
  branch [(0, leaf 15542), (1, leaf 15543), (2, leaf 15480), (17, leaf 15544), (19, leaf 15481), (23, leaf 15482), (31, leaf 15507)],
  branch [(0, leaf 15545), (1, leaf 15506), (2, leaf 15487), (17, leaf 10260), (19, leaf 15477)],
  branch [(0, leaf 15546), (1, leaf 13083), (2, leaf 15547), (3, leaf 15477)],
  branch [(0, leaf 7428), (1, leaf 15479), (2, leaf 15538), (3, leaf 15539), (7, leaf 15540), (15, leaf 15541), (31, leaf 15491)],
  branch [(0, leaf 15548), (1, leaf 15512), (2, leaf 15480), (3, leaf 15481), (7, leaf 15482), (15, leaf 15507)],
  branch [(0, leaf 7444), (1, leaf 15514), (2, leaf 15487), (3, leaf 15477)],
  branch [(0, leaf 10211), (1, leaf 13083), (2, leaf 15476), (3, leaf 15477)],
  branch [(0, leaf 15478), (1, leaf 15479), (2, leaf 15480), (3, leaf 15481), (7, leaf 15482), (15, leaf 15483), (31, leaf 15484)],
  branch [(0, leaf 15485), (1, leaf 15486), (2, leaf 15487), (3, leaf 15488), (7, leaf 15489), (15, leaf 15490), (31, leaf 15491)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 5 8 (catalog8 i) (roots.getD (i - 2944) (leaf 0))

private theorem checked2944_2948 (i : Nat) (hl : 2944 ≤ i) (hh : i < 2948) :
    checkRoot i = true :=
  checkBlock_sound (start := 2944) (count := 4) (by decide +kernel) i hl hh
private theorem checked2948_2952 (i : Nat) (hl : 2948 ≤ i) (hh : i < 2952) :
    checkRoot i = true :=
  checkBlock_sound (start := 2948) (count := 4) (by decide +kernel) i hl hh
private theorem checked2944_2952 (i : Nat) (hl : 2944 ≤ i) (hh : i < 2952) :
    checkRoot i = true :=
  replay_split checked2944_2948 checked2948_2952 i hl hh
private theorem checked2952_2956 (i : Nat) (hl : 2952 ≤ i) (hh : i < 2956) :
    checkRoot i = true :=
  checkBlock_sound (start := 2952) (count := 4) (by decide +kernel) i hl hh
private theorem checked2956_2960 (i : Nat) (hl : 2956 ≤ i) (hh : i < 2960) :
    checkRoot i = true :=
  checkBlock_sound (start := 2956) (count := 4) (by decide +kernel) i hl hh
private theorem checked2952_2960 (i : Nat) (hl : 2952 ≤ i) (hh : i < 2960) :
    checkRoot i = true :=
  replay_split checked2952_2956 checked2956_2960 i hl hh
private theorem checked2944_2960 (i : Nat) (hl : 2944 ≤ i) (hh : i < 2960) :
    checkRoot i = true :=
  replay_split checked2944_2952 checked2952_2960 i hl hh
private theorem checked2960_2964 (i : Nat) (hl : 2960 ≤ i) (hh : i < 2964) :
    checkRoot i = true :=
  checkBlock_sound (start := 2960) (count := 4) (by decide +kernel) i hl hh
private theorem checked2964_2968 (i : Nat) (hl : 2964 ≤ i) (hh : i < 2968) :
    checkRoot i = true :=
  checkBlock_sound (start := 2964) (count := 4) (by decide +kernel) i hl hh
private theorem checked2960_2968 (i : Nat) (hl : 2960 ≤ i) (hh : i < 2968) :
    checkRoot i = true :=
  replay_split checked2960_2964 checked2964_2968 i hl hh
private theorem checked2968_2972 (i : Nat) (hl : 2968 ≤ i) (hh : i < 2972) :
    checkRoot i = true :=
  checkBlock_sound (start := 2968) (count := 4) (by decide +kernel) i hl hh
private theorem checked2972_2976 (i : Nat) (hl : 2972 ≤ i) (hh : i < 2976) :
    checkRoot i = true :=
  checkBlock_sound (start := 2972) (count := 4) (by decide +kernel) i hl hh
private theorem checked2968_2976 (i : Nat) (hl : 2968 ≤ i) (hh : i < 2976) :
    checkRoot i = true :=
  replay_split checked2968_2972 checked2972_2976 i hl hh
private theorem checked2960_2976 (i : Nat) (hl : 2960 ≤ i) (hh : i < 2976) :
    checkRoot i = true :=
  replay_split checked2960_2968 checked2968_2976 i hl hh
private theorem checked2944_2976 (i : Nat) (hl : 2944 ≤ i) (hh : i < 2976) :
    checkRoot i = true :=
  replay_split checked2944_2960 checked2960_2976 i hl hh
private theorem checked2976_2980 (i : Nat) (hl : 2976 ≤ i) (hh : i < 2980) :
    checkRoot i = true :=
  checkBlock_sound (start := 2976) (count := 4) (by decide +kernel) i hl hh
private theorem checked2980_2984 (i : Nat) (hl : 2980 ≤ i) (hh : i < 2984) :
    checkRoot i = true :=
  checkBlock_sound (start := 2980) (count := 4) (by decide +kernel) i hl hh
private theorem checked2976_2984 (i : Nat) (hl : 2976 ≤ i) (hh : i < 2984) :
    checkRoot i = true :=
  replay_split checked2976_2980 checked2980_2984 i hl hh
private theorem checked2984_2988 (i : Nat) (hl : 2984 ≤ i) (hh : i < 2988) :
    checkRoot i = true :=
  checkBlock_sound (start := 2984) (count := 4) (by decide +kernel) i hl hh
private theorem checked2988_2992 (i : Nat) (hl : 2988 ≤ i) (hh : i < 2992) :
    checkRoot i = true :=
  checkBlock_sound (start := 2988) (count := 4) (by decide +kernel) i hl hh
private theorem checked2984_2992 (i : Nat) (hl : 2984 ≤ i) (hh : i < 2992) :
    checkRoot i = true :=
  replay_split checked2984_2988 checked2988_2992 i hl hh
private theorem checked2976_2992 (i : Nat) (hl : 2976 ≤ i) (hh : i < 2992) :
    checkRoot i = true :=
  replay_split checked2976_2984 checked2984_2992 i hl hh
private theorem checked2992_2996 (i : Nat) (hl : 2992 ≤ i) (hh : i < 2996) :
    checkRoot i = true :=
  checkBlock_sound (start := 2992) (count := 4) (by decide +kernel) i hl hh
private theorem checked2996_3000 (i : Nat) (hl : 2996 ≤ i) (hh : i < 3000) :
    checkRoot i = true :=
  checkBlock_sound (start := 2996) (count := 4) (by decide +kernel) i hl hh
private theorem checked2992_3000 (i : Nat) (hl : 2992 ≤ i) (hh : i < 3000) :
    checkRoot i = true :=
  replay_split checked2992_2996 checked2996_3000 i hl hh
private theorem checked3000_3004 (i : Nat) (hl : 3000 ≤ i) (hh : i < 3004) :
    checkRoot i = true :=
  checkBlock_sound (start := 3000) (count := 4) (by decide +kernel) i hl hh
private theorem checked3004_3008 (i : Nat) (hl : 3004 ≤ i) (hh : i < 3008) :
    checkRoot i = true :=
  checkBlock_sound (start := 3004) (count := 4) (by decide +kernel) i hl hh
private theorem checked3000_3008 (i : Nat) (hl : 3000 ≤ i) (hh : i < 3008) :
    checkRoot i = true :=
  replay_split checked3000_3004 checked3004_3008 i hl hh
private theorem checked2992_3008 (i : Nat) (hl : 2992 ≤ i) (hh : i < 3008) :
    checkRoot i = true :=
  replay_split checked2992_3000 checked3000_3008 i hl hh
private theorem checked2976_3008 (i : Nat) (hl : 2976 ≤ i) (hh : i < 3008) :
    checkRoot i = true :=
  replay_split checked2976_2992 checked2992_3008 i hl hh
private theorem checked2944_3008 (i : Nat) (hl : 2944 ≤ i) (hh : i < 3008) :
    checkRoot i = true :=
  replay_split checked2944_2976 checked2976_3008 i hl hh
private theorem checked3008_3012 (i : Nat) (hl : 3008 ≤ i) (hh : i < 3012) :
    checkRoot i = true :=
  checkBlock_sound (start := 3008) (count := 4) (by decide +kernel) i hl hh
private theorem checked3012_3016 (i : Nat) (hl : 3012 ≤ i) (hh : i < 3016) :
    checkRoot i = true :=
  checkBlock_sound (start := 3012) (count := 4) (by decide +kernel) i hl hh
private theorem checked3008_3016 (i : Nat) (hl : 3008 ≤ i) (hh : i < 3016) :
    checkRoot i = true :=
  replay_split checked3008_3012 checked3012_3016 i hl hh
private theorem checked3016_3020 (i : Nat) (hl : 3016 ≤ i) (hh : i < 3020) :
    checkRoot i = true :=
  checkBlock_sound (start := 3016) (count := 4) (by decide +kernel) i hl hh
private theorem checked3020_3024 (i : Nat) (hl : 3020 ≤ i) (hh : i < 3024) :
    checkRoot i = true :=
  checkBlock_sound (start := 3020) (count := 4) (by decide +kernel) i hl hh
private theorem checked3016_3024 (i : Nat) (hl : 3016 ≤ i) (hh : i < 3024) :
    checkRoot i = true :=
  replay_split checked3016_3020 checked3020_3024 i hl hh
private theorem checked3008_3024 (i : Nat) (hl : 3008 ≤ i) (hh : i < 3024) :
    checkRoot i = true :=
  replay_split checked3008_3016 checked3016_3024 i hl hh
private theorem checked3024_3028 (i : Nat) (hl : 3024 ≤ i) (hh : i < 3028) :
    checkRoot i = true :=
  checkBlock_sound (start := 3024) (count := 4) (by decide +kernel) i hl hh
private theorem checked3028_3032 (i : Nat) (hl : 3028 ≤ i) (hh : i < 3032) :
    checkRoot i = true :=
  checkBlock_sound (start := 3028) (count := 4) (by decide +kernel) i hl hh
private theorem checked3024_3032 (i : Nat) (hl : 3024 ≤ i) (hh : i < 3032) :
    checkRoot i = true :=
  replay_split checked3024_3028 checked3028_3032 i hl hh
private theorem checked3032_3036 (i : Nat) (hl : 3032 ≤ i) (hh : i < 3036) :
    checkRoot i = true :=
  checkBlock_sound (start := 3032) (count := 4) (by decide +kernel) i hl hh
private theorem checked3036_3040 (i : Nat) (hl : 3036 ≤ i) (hh : i < 3040) :
    checkRoot i = true :=
  checkBlock_sound (start := 3036) (count := 4) (by decide +kernel) i hl hh
private theorem checked3032_3040 (i : Nat) (hl : 3032 ≤ i) (hh : i < 3040) :
    checkRoot i = true :=
  replay_split checked3032_3036 checked3036_3040 i hl hh
private theorem checked3024_3040 (i : Nat) (hl : 3024 ≤ i) (hh : i < 3040) :
    checkRoot i = true :=
  replay_split checked3024_3032 checked3032_3040 i hl hh
private theorem checked3008_3040 (i : Nat) (hl : 3008 ≤ i) (hh : i < 3040) :
    checkRoot i = true :=
  replay_split checked3008_3024 checked3024_3040 i hl hh
private theorem checked3040_3044 (i : Nat) (hl : 3040 ≤ i) (hh : i < 3044) :
    checkRoot i = true :=
  checkBlock_sound (start := 3040) (count := 4) (by decide +kernel) i hl hh
private theorem checked3044_3048 (i : Nat) (hl : 3044 ≤ i) (hh : i < 3048) :
    checkRoot i = true :=
  checkBlock_sound (start := 3044) (count := 4) (by decide +kernel) i hl hh
private theorem checked3040_3048 (i : Nat) (hl : 3040 ≤ i) (hh : i < 3048) :
    checkRoot i = true :=
  replay_split checked3040_3044 checked3044_3048 i hl hh
private theorem checked3048_3052 (i : Nat) (hl : 3048 ≤ i) (hh : i < 3052) :
    checkRoot i = true :=
  checkBlock_sound (start := 3048) (count := 4) (by decide +kernel) i hl hh
private theorem checked3052_3056 (i : Nat) (hl : 3052 ≤ i) (hh : i < 3056) :
    checkRoot i = true :=
  checkBlock_sound (start := 3052) (count := 4) (by decide +kernel) i hl hh
private theorem checked3048_3056 (i : Nat) (hl : 3048 ≤ i) (hh : i < 3056) :
    checkRoot i = true :=
  replay_split checked3048_3052 checked3052_3056 i hl hh
private theorem checked3040_3056 (i : Nat) (hl : 3040 ≤ i) (hh : i < 3056) :
    checkRoot i = true :=
  replay_split checked3040_3048 checked3048_3056 i hl hh
private theorem checked3056_3060 (i : Nat) (hl : 3056 ≤ i) (hh : i < 3060) :
    checkRoot i = true :=
  checkBlock_sound (start := 3056) (count := 4) (by decide +kernel) i hl hh
private theorem checked3060_3064 (i : Nat) (hl : 3060 ≤ i) (hh : i < 3064) :
    checkRoot i = true :=
  checkBlock_sound (start := 3060) (count := 4) (by decide +kernel) i hl hh
private theorem checked3056_3064 (i : Nat) (hl : 3056 ≤ i) (hh : i < 3064) :
    checkRoot i = true :=
  replay_split checked3056_3060 checked3060_3064 i hl hh
private theorem checked3064_3068 (i : Nat) (hl : 3064 ≤ i) (hh : i < 3068) :
    checkRoot i = true :=
  checkBlock_sound (start := 3064) (count := 4) (by decide +kernel) i hl hh
private theorem checked3068_3072 (i : Nat) (hl : 3068 ≤ i) (hh : i < 3072) :
    checkRoot i = true :=
  checkBlock_sound (start := 3068) (count := 4) (by decide +kernel) i hl hh
private theorem checked3064_3072 (i : Nat) (hl : 3064 ≤ i) (hh : i < 3072) :
    checkRoot i = true :=
  replay_split checked3064_3068 checked3068_3072 i hl hh
private theorem checked3056_3072 (i : Nat) (hl : 3056 ≤ i) (hh : i < 3072) :
    checkRoot i = true :=
  replay_split checked3056_3064 checked3064_3072 i hl hh
private theorem checked3040_3072 (i : Nat) (hl : 3040 ≤ i) (hh : i < 3072) :
    checkRoot i = true :=
  replay_split checked3040_3056 checked3056_3072 i hl hh
private theorem checked3008_3072 (i : Nat) (hl : 3008 ≤ i) (hh : i < 3072) :
    checkRoot i = true :=
  replay_split checked3008_3040 checked3040_3072 i hl hh
private theorem checked2944_3072 (i : Nat) (hl : 2944 ≤ i) (hh : i < 3072) :
    checkRoot i = true :=
  replay_split checked2944_3008 checked3008_3072 i hl hh

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 2944 ≤ i)
    (hh : i < 3072) : AllExtensions (HasWitness edges) 8 (catalog8 i) 5 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked2944_3072 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots2944
