/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Roots2688
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen
   digest: Check the extension trees for catalog roots starting at 2688. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots2688

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

open YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 5) := #[
  branch [(0, leaf 13871), (1, leaf 13941), (2, leaf 13942), (3, leaf 14204)],
  branch [(0, leaf 13977), (1, leaf 14183), (2, leaf 13978), (3, leaf 14210)],
  branch [(0, leaf 14213), (2, leaf 14214), (3, leaf 14215), (4, leaf 14216), (7, leaf 14217), (15, leaf 14218)],
  branch [(0, leaf 14219), (1, leaf 13984), (3, leaf 14204), (128, leaf 14220)],
  branch [(0, leaf 14221), (2, leaf 14222), (3, leaf 14204), (128, leaf 14223)],
  branch [(0, leaf 14224), (1, leaf 14189), (3, leaf 14210), (128, leaf 13987)],
  branch [(0, leaf 14225), (1, leaf 14226), (3, leaf 14211), (5, leaf 14227), (7, leaf 14212), (15, leaf 14197), (128, leaf 13989)],
  branch [(0, leaf 14228), (1, leaf 13941), (3, leaf 14204), (128, leaf 14229)],
  branch [(0, leaf 14230), (2, leaf 14231), (3, leaf 14210), (128, leaf 14232)],
  branch [(0, leaf 14233), (128, branch [(0, leaf 15573), (1, leaf 15574), (3, leaf 15575)]), (129, branch [(0, leaf 15576), (1, leaf 15532), (3, leaf 15577)]), (130, leaf 14234), (132, leaf 14235), (136, leaf 14236), (144, branch [(0, leaf 15578), (1, leaf 15579)]), (145, leaf 14237), (160, branch [(0, leaf 15580), (1, leaf 15581), (3, leaf 15575)]), (161, branch [(0, leaf 15576), (1, leaf 15532), (3, leaf 15577)]), (176, branch [(0, leaf 15578), (1, leaf 15582)]), (192, branch [(0, leaf 15583), (1, leaf 15584), (3, leaf 15575)]), (193, branch [(0, leaf 15576), (1, leaf 15532), (3, leaf 15577)]), (208, branch [(0, leaf 15578), (1, leaf 15530)]), (224, branch [(0, leaf 15580), (1, leaf 15581), (3, leaf 15575)]), (225, branch [(0, leaf 15576), (1, leaf 15532), (3, leaf 15577)]), (240, branch [(0, leaf 15578), (1, leaf 15582)])],
  branch [(0, leaf 13565), (1, leaf 13566), (2, leaf 13454), (3, leaf 14238), (7, leaf 14239), (15, leaf 14240)],
  branch [(0, leaf 14241), (1, leaf 13597), (2, leaf 13584), (3, leaf 14242), (7, leaf 14243), (15, leaf 14244), (31, leaf 14245)],
  branch [(0, leaf 14246), (1, leaf 14247), (2, leaf 14248), (3, leaf 14249), (5, leaf 14250), (6, leaf 14251), (7, leaf 14252), (15, leaf 14253), (31, leaf 14254), (59, leaf 14100), (61, leaf 14101), (62, leaf 14255), (63, leaf 14256), (127, leaf 14257), (255, leaf 14258)],
  branch [(0, leaf 14259), (1, leaf 13597), (2, leaf 13584), (3, leaf 14260), (7, leaf 14261), (15, leaf 14240)],
  branch [(0, leaf 14262), (1, leaf 14263), (2, leaf 14264), (32, leaf 14265), (33, leaf 14266), (97, leaf 14267), (225, branch [(0, leaf 15585), (1, leaf 15586), (33, leaf 15587), (97, leaf 15588), (225, leaf 15589), (481, leaf 15590)]), (227, leaf 14268), (229, leaf 14269), (231, leaf 14270), (233, leaf 14271), (239, leaf 14272), (241, leaf 14273), (255, leaf 14274)],
  branch [(0, leaf 14275), (1, leaf 14276), (2, leaf 14277), (3, leaf 14278), (32, leaf 14279), (33, leaf 14280), (34, leaf 14281), (35, leaf 14282), (67, leaf 14283), (96, leaf 14284), (97, leaf 14285), (98, leaf 14286), (99, leaf 14287), (163, leaf 14288), (195, leaf 14289), (224, leaf 14290), (225, branch [(0, leaf 15591), (1, leaf 15592), (33, leaf 15593), (97, leaf 15594), (225, leaf 15595), (481, leaf 15590)]), (226, branch [(0, leaf 15596), (1, leaf 15597), (2, leaf 15598)]), (227, branch [(0, leaf 15599), (1, leaf 15600), (2, leaf 15601), (32, leaf 15602)]), (229, branch [(0, leaf 15603), (1, leaf 15604), (2, leaf 15605)]), (230, branch [(0, leaf 15606), (1, leaf 15597), (2, leaf 15607)]), (231, branch [(0, leaf 15599), (1, leaf 15608), (2, leaf 15609), (32, leaf 15602)]), (233, leaf 14271), (234, leaf 14291), (235, leaf 14292), (239, leaf 14293), (241, branch [(0, leaf 15591), (1, leaf 15610), (2, leaf 15605)]), (242, branch [(0, leaf 15596), (1, leaf 15597), (2, leaf 15611)]), (243, branch [(0, leaf 15599), (1, leaf 15600), (2, leaf 15601), (32, leaf 15602)]), (245, branch [(0, leaf 15603), (1, leaf 15604), (2, leaf 15605)]), (246, branch [(0, leaf 15606), (1, leaf 15597), (2, leaf 15607)]), (247, branch [(0, leaf 15599), (1, leaf 15608), (2, leaf 15609), (32, leaf 15602)]), (255, leaf 14294)],
  branch [(0, leaf 12442), (2, leaf 14295), (4, leaf 14296), (6, leaf 14297), (32, leaf 14298), (34, leaf 14299), (36, leaf 14300), (38, leaf 14301), (70, leaf 14302), (96, leaf 14303), (98, leaf 14304), (100, leaf 14305), (102, leaf 14306), (166, leaf 14307), (198, leaf 14308), (224, leaf 14309), (226, branch [(0, leaf 15612), (1, leaf 15613), (2, leaf 15614)]), (227, branch [(0, leaf 15615), (1, leaf 15616), (2, leaf 15617)]), (228, branch [(0, leaf 15618), (1, leaf 15619), (4, leaf 15620)]), (229, branch [(0, leaf 15621), (1, leaf 15622), (4, leaf 15623)]), (230, branch [(0, leaf 14804), (2, leaf 15624), (4, leaf 15625), (32, leaf 15626)]), (231, branch [(0, leaf 14804), (2, leaf 15627), (4, leaf 15628), (32, leaf 15629)]), (234, leaf 14310), (235, leaf 14311), (237, leaf 14312), (239, leaf 14313), (242, branch [(0, leaf 15612), (1, leaf 15613), (2, leaf 15630)]), (243, branch [(0, leaf 15615), (1, leaf 15616), (2, leaf 15617)]), (244, branch [(0, leaf 15618), (1, leaf 15619), (4, leaf 15631)]), (245, branch [(0, leaf 15621), (1, leaf 15622), (4, leaf 15623)]), (246, branch [(0, leaf 14804), (2, leaf 15624), (4, leaf 15625), (32, leaf 15626)]), (247, branch [(0, leaf 14804), (2, leaf 15627), (4, leaf 15628), (32, leaf 15629)]), (255, leaf 14314)],
  branch [(0, leaf 14315), (1, leaf 14316), (33, leaf 14317), (97, leaf 14318), (128, leaf 14319), (225, branch [(0, leaf 15632), (1, leaf 15633), (33, leaf 15634), (97, leaf 15635), (225, leaf 15636), (481, leaf 15637)]), (227, leaf 14320), (229, leaf 14321), (231, leaf 14322), (233, leaf 14323), (239, leaf 14324), (241, leaf 14325)],
  branch [(0, leaf 14326), (2, leaf 14327), (3, leaf 14260), (7, leaf 14261), (15, leaf 14324), (128, leaf 14328)],
  branch [(0, leaf 13596), (1, leaf 13597), (3, leaf 14329), (7, leaf 14243), (15, leaf 14240), (128, leaf 13600)],
  branch [(0, leaf 14284), (1, leaf 14263), (2, leaf 14264), (33, leaf 14266), (97, leaf 14267), (128, leaf 14330), (225, branch [(0, leaf 15638), (1, leaf 15586), (33, leaf 15587), (97, leaf 15588), (225, leaf 15589), (481, leaf 15590)]), (227, leaf 14268), (229, leaf 14269), (231, leaf 14270), (233, leaf 14271), (239, leaf 14324), (241, leaf 14273)],
  branch [(0, leaf 14303), (2, leaf 14327), (3, leaf 14260), (4, leaf 14331), (5, leaf 14332), (7, leaf 14261), (15, leaf 14240), (128, leaf 14333)],
  branch [(0, leaf 13710), (1, leaf 13711), (2, leaf 13712), (3, leaf 13713), (7, leaf 13714), (15, leaf 13715), (31, leaf 13645)],
  branch [(0, leaf 14334), (1, leaf 13727), (2, leaf 14335), (3, leaf 13717), (7, leaf 13718), (15, leaf 13719), (31, leaf 13672)],
  branch [(0, leaf 14336), (1, leaf 13727), (2, leaf 14335), (3, leaf 13636), (7, leaf 13637), (15, leaf 13638), (31, leaf 13639)],
  branch [(0, leaf 14337), (1, leaf 13727), (2, leaf 14335), (3, leaf 13679), (7, leaf 13680), (15, leaf 13681), (31, leaf 13691)],
  branch [(0, leaf 14338), (1, leaf 13723), (3, leaf 14339), (7, leaf 13643), (15, leaf 13644), (31, leaf 13645), (32, leaf 14340)],
  branch [(0, leaf 13724), (1, leaf 14341), (2, leaf 13725), (3, leaf 13675), (7, leaf 13698)],
  branch [(0, leaf 14342), (1, leaf 14343), (32, leaf 14340), (33, leaf 14344), (97, leaf 14345), (225, branch [(0, leaf 15639), (1, leaf 15640), (33, leaf 15641), (97, leaf 15642), (225, leaf 15643), (481, leaf 15644)]), (227, leaf 14346), (229, leaf 14347), (231, leaf 13670), (233, leaf 14348), (239, leaf 13671), (241, leaf 14349), (255, leaf 13672)],
  branch [(0, leaf 14350), (1, leaf 14351), (2, leaf 14352), (32, leaf 14353), (33, leaf 14354), (97, leaf 14355), (225, branch [(0, leaf 15645), (1, leaf 15646), (33, leaf 15647), (97, leaf 15648), (225, leaf 15649), (481, leaf 15650)]), (227, leaf 13679), (229, leaf 14356), (231, leaf 13680), (233, leaf 14357), (239, leaf 13681), (241, leaf 14358), (255, leaf 14359)],
  branch [(0, leaf 14360), (1, leaf 14343), (32, leaf 14361), (33, leaf 14344), (97, leaf 14345), (225, branch [(0, leaf 15651), (1, leaf 15640), (33, leaf 15641), (97, leaf 15642), (225, leaf 15643), (481, leaf 15644)]), (227, leaf 14339), (229, leaf 13738), (231, leaf 13643), (233, leaf 14348), (239, leaf 13644), (241, leaf 14349), (255, leaf 13639)],
  branch [(0, leaf 14362), (1, leaf 14363), (3, leaf 13675), (7, leaf 13698), (32, leaf 14364)],
  branch [(0, leaf 13726), (1, leaf 13727), (3, leaf 13728), (7, leaf 13729), (15, leaf 13730), (31, leaf 13645), (128, leaf 13731)],
  branch [(0, leaf 14365), (1, leaf 14366), (2, leaf 14367), (33, leaf 14368), (97, leaf 14355), (128, leaf 14369), (225, branch [(0, leaf 15652), (1, leaf 15653), (33, leaf 15654), (97, leaf 15648), (225, leaf 15649), (481, leaf 15655)]), (227, leaf 13717), (229, leaf 14370), (231, leaf 13718), (233, leaf 14371), (239, leaf 13719), (241, leaf 14372), (255, leaf 13672)],
  branch [(0, leaf 14373), (1, leaf 14374), (2, leaf 14375), (33, leaf 14376), (97, leaf 14355), (128, leaf 14377), (225, branch [(0, leaf 15656), (1, leaf 15657), (33, leaf 15658), (97, leaf 15648), (225, leaf 15649), (481, leaf 15659)]), (227, leaf 13636), (229, leaf 14378), (231, leaf 13637), (233, leaf 14379), (241, leaf 14380)],
  branch [(0, leaf 14381), (1, leaf 14343), (32, leaf 14340), (33, leaf 14344), (97, leaf 14345), (128, leaf 14382), (225, branch [(0, leaf 15639), (1, leaf 15640), (33, leaf 15641), (97, leaf 15642), (225, leaf 15643), (481, leaf 15644)]), (227, leaf 14339), (229, leaf 14347), (231, leaf 13643), (233, leaf 14348), (239, leaf 13644), (241, leaf 14349), (255, leaf 13645)],
  branch [(0, leaf 14383), (2, leaf 13741), (3, leaf 13675), (7, leaf 13698), (32, leaf 14384), (128, leaf 14385)],
  branch [(0, leaf 14386), (128, branch [(0, leaf 15660), (1, leaf 15661), (3, leaf 15471), (7, leaf 15472)]), (129, branch [(0, leaf 15652), (1, leaf 15662), (3, leaf 15663), (7, leaf 15476)]), (130, leaf 14359), (132, leaf 14387), (136, leaf 14388), (144, branch [(0, leaf 15664), (1, leaf 15665)]), (145, leaf 14389), (160, branch [(0, leaf 15666), (1, leaf 15667), (3, leaf 15480)]), (161, branch [(0, leaf 15652), (1, leaf 15668), (3, leaf 15480)]), (176, branch [(0, leaf 15664), (1, leaf 15669)]), (192, branch [(0, leaf 15670), (1, leaf 15671), (3, leaf 15484)]), (193, branch [(0, leaf 15652), (1, leaf 15662), (3, leaf 15484)]), (208, branch [(0, leaf 15664), (1, leaf 15672)]), (224, branch [(0, leaf 15666), (1, leaf 15667), (3, leaf 15480)]), (225, branch [(0, leaf 15652), (1, leaf 15673), (33, leaf 15674), (97, leaf 15648), (225, leaf 15649), (481, leaf 15659)]), (240, branch [(0, leaf 15664), (1, leaf 15669)])],
  branch [(0, leaf 14390), (1, leaf 14391), (2, leaf 14392), (3, leaf 14393), (7, leaf 14394), (15, leaf 14395)],
  branch [(0, leaf 14396), (1, leaf 14391), (2, leaf 14397), (3, leaf 14398), (7, leaf 14399), (15, leaf 14400), (31, leaf 14401)],
  branch [(0, leaf 14402), (1, leaf 14403), (2, leaf 14404), (3, leaf 14405), (6, leaf 14406), (7, leaf 14407), (14, leaf 14408), (15, leaf 14409), (29, leaf 14410), (31, leaf 14411), (35, leaf 14412), (39, leaf 14413), (63, leaf 14414), (123, leaf 14415), (127, leaf 14416), (167, leaf 14417), (255, leaf 14418)],
  branch [(0, leaf 14419), (1, leaf 14391), (2, leaf 14397), (3, leaf 14420), (7, leaf 14421), (15, leaf 14422)],
  branch [(0, leaf 14423), (1, leaf 14391), (3, leaf 14424), (7, leaf 14425), (15, leaf 14395), (32, leaf 14426)],
  branch [(0, leaf 14427), (1, leaf 14428), (2, leaf 14397), (3, leaf 14429), (7, leaf 14430), (15, leaf 14395)],
  branch [(0, leaf 14431), (1, leaf 14432), (2, leaf 14392), (3, leaf 14398), (7, leaf 14399), (15, leaf 14400), (31, leaf 14401)],
  branch [(0, leaf 14433), (1, leaf 14434), (2, leaf 14435), (3, leaf 14436), (17, leaf 14437), (19, leaf 14438), (22, leaf 14439), (23, leaf 14440), (31, leaf 14411), (46, leaf 14441), (47, leaf 14409), (63, leaf 14414), (81, leaf 14442), (83, leaf 14443), (87, leaf 14444), (127, leaf 14416), (209, branch [(0, leaf 15675), (1, leaf 15676)]), (211, branch [(0, leaf 15677), (1, leaf 15678)]), (213, branch [(0, leaf 15675), (1, leaf 15679)]), (215, branch [(0, leaf 15680), (1, leaf 15681)]), (227, leaf 14445), (241, branch [(0, leaf 15675), (1, leaf 15676)]), (243, branch [(0, leaf 15677), (1, leaf 15678)]), (245, branch [(0, leaf 15675), (1, leaf 15679)]), (246, leaf 14446), (247, branch [(0, leaf 15682), (1, leaf 15681), (2, leaf 15683)]), (249, leaf 14447), (251, leaf 14448), (255, leaf 14418)],
  branch [(0, leaf 14449), (1, leaf 14450), (2, leaf 14392), (17, leaf 14451), (19, leaf 14420), (23, leaf 14421), (31, leaf 14422)],
  branch [(0, leaf 12571), (1, leaf 14450), (2, leaf 14452), (17, leaf 14453), (19, leaf 14424), (23, leaf 14425), (31, leaf 14395)],
  branch [(0, leaf 14454), (1, leaf 14428), (2, leaf 14392), (3, leaf 14429), (7, leaf 14430), (15, leaf 14395)],
  branch [(0, leaf 14455), (1, leaf 14391), (3, leaf 14456), (7, leaf 14457), (15, leaf 14395), (128, leaf 14458)],
  branch [(0, leaf 14459), (1, leaf 14450), (17, leaf 14460), (19, leaf 14393), (23, leaf 14394), (31, leaf 14395), (128, leaf 14461)],
  branch [(0, leaf 14462), (1, leaf 14463), (2, leaf 14464), (33, leaf 14465), (97, leaf 14466), (128, leaf 14467), (225, branch [(0, leaf 15684), (1, leaf 15685), (33, leaf 15686), (97, leaf 15687), (225, leaf 15688), (481, leaf 15689)]), (227, leaf 14398), (229, leaf 14468), (231, leaf 14399), (233, leaf 14469), (239, leaf 14400), (241, leaf 14470), (255, leaf 14401)],
  branch [(0, leaf 14471), (2, leaf 14472), (3, leaf 14429), (7, leaf 14430), (15, leaf 14395), (32, leaf 14473), (128, leaf 14474)],
  branch [(0, leaf 13857), (1, leaf 13858), (2, leaf 13859), (3, leaf 14475), (7, leaf 14476), (15, leaf 14477)],
  branch [(0, leaf 14478), (1, leaf 13892), (2, leaf 13875), (3, leaf 14479), (7, leaf 14480), (15, leaf 14477)],
  branch [(0, leaf 14481), (2, leaf 14482), (3, leaf 14483), (7, leaf 14484), (15, leaf 14485), (32, leaf 14486)],
  branch [(0, leaf 14487), (2, leaf 14488), (3, leaf 14489), (7, leaf 14490), (32, leaf 14491), (34, leaf 14492), (38, leaf 14493), (54, leaf 14494), (71, leaf 14495), (98, leaf 14496), (99, leaf 14497), (103, leaf 14498), (111, leaf 14499), (127, leaf 14500), (182, leaf 14501), (199, leaf 14502), (226, branch [(0, leaf 15690), (1, leaf 15691), (2, leaf 15692)]), (227, branch [(0, leaf 15690), (1, leaf 15693), (2, leaf 15694)]), (230, branch [(0, leaf 15695), (1, leaf 15691), (2, leaf 15696)]), (231, branch [(0, leaf 15695), (1, leaf 15697), (2, leaf 15698)]), (242, branch [(0, leaf 15690), (1, leaf 15691), (2, leaf 15699)]), (243, branch [(0, leaf 15690), (1, leaf 15693), (2, leaf 15694)]), (246, branch [(0, leaf 15700), (2, leaf 15696), (4, leaf 15701)]), (247, branch [(0, leaf 15702), (2, leaf 15698), (32, leaf 15703)]), (250, leaf 14503), (251, leaf 14504), (255, leaf 14505)],
  branch [(0, leaf 14506), (1, leaf 14507), (3, leaf 14508), (7, leaf 14509), (15, leaf 14485), (128, leaf 14510)],
  branch [(0, leaf 14511), (1, leaf 13892), (3, leaf 14512), (7, leaf 14513), (15, leaf 14477), (128, leaf 13893)],
  branch [(0, leaf 14514), (2, leaf 14515), (3, leaf 14479), (4, leaf 14516), (5, leaf 14517), (7, leaf 14480), (15, leaf 14477), (128, leaf 14518)],
  branch [(0, leaf 14519), (2, leaf 13899), (34, leaf 14520), (98, leaf 14521), (100, leaf 14522), (102, leaf 14523), (128, leaf 14524), (130, leaf 14525), (162, leaf 14526), (226, branch [(0, leaf 15704), (1, leaf 15705), (2, leaf 15706)]), (227, branch [(0, leaf 15704), (1, leaf 15707), (2, leaf 15708)]), (228, branch [(0, leaf 15709), (1, leaf 15710), (4, leaf 15711)]), (229, branch [(0, leaf 15709), (1, leaf 15712), (4, leaf 15713)]), (230, branch [(0, leaf 15714), (2, leaf 15715), (4, leaf 15716), (32, leaf 15717)]), (231, branch [(0, leaf 15718), (2, leaf 15719), (4, leaf 15720), (32, leaf 15721)]), (234, leaf 14527), (235, leaf 14528), (237, leaf 14529), (239, leaf 14530), (242, branch [(0, leaf 15722), (2, leaf 15723), (4, leaf 15724)]), (243, branch [(0, leaf 15725), (2, leaf 15708), (32, leaf 15726)]), (244, branch [(0, leaf 15727), (2, leaf 15715), (4, leaf 15728)]), (245, branch [(0, leaf 15729), (4, leaf 15713), (32, leaf 15730)]), (246, branch [(0, leaf 15714), (2, leaf 15715), (4, leaf 15716), (32, leaf 15717)]), (247, branch [(0, leaf 15718), (2, leaf 15719), (4, leaf 15720), (32, leaf 15721)]), (255, leaf 14505)],
  branch [(0, leaf 14531), (2, leaf 14482), (3, leaf 14483), (7, leaf 14484), (15, leaf 14485), (32, leaf 14486), (128, leaf 14532)],
  branch [(0, leaf 14523), (128, branch [(0, leaf 15731), (1, leaf 15732), (3, leaf 15733)]), (129, branch [(0, leaf 15734), (1, leaf 15735), (3, leaf 15736)]), (130, leaf 14533), (132, leaf 14534), (136, leaf 14505), (144, branch [(0, leaf 15737), (1, leaf 15738), (3, leaf 15739)]), (145, leaf 13916), (160, branch [(0, leaf 15740), (1, leaf 15741), (3, leaf 15742)]), (161, branch [(0, leaf 15734), (1, leaf 15735), (3, leaf 15736)]), (176, branch [(0, leaf 15737), (1, leaf 15743)]), (192, branch [(0, leaf 15744), (1, leaf 15745), (3, leaf 15746)]), (193, branch [(0, leaf 15734), (1, leaf 15735), (3, leaf 15736)]), (208, branch [(0, leaf 15737), (1, leaf 15747)]), (224, branch [(0, leaf 15740), (1, leaf 15741), (3, leaf 15742)]), (225, branch [(0, leaf 15734), (1, leaf 15735), (3, leaf 15736)]), (240, branch [(0, leaf 15737), (1, leaf 15743)])],
  branch [(0, leaf 14535), (1, leaf 14536), (2, leaf 14537), (3, leaf 14538)],
  branch [(0, leaf 14539), (1, leaf 14536), (2, leaf 14540), (3, leaf 14541), (7, leaf 14542), (15, leaf 14543)],
  branch [(0, leaf 14544), (1, leaf 14545), (3, leaf 14546), (7, leaf 14547), (15, leaf 14548), (31, leaf 14549), (64, leaf 14550)],
  branch [(0, leaf 14551), (1, leaf 14552), (17, leaf 14553), (19, leaf 14541), (23, leaf 14542), (31, leaf 14543), (64, leaf 14554)],
  branch [(0, leaf 11467), (1, leaf 14552), (2, leaf 14555), (17, leaf 14556), (19, leaf 14557), (23, leaf 14558)],
  branch [(0, leaf 14559), (1, leaf 14560), (2, leaf 14561), (3, leaf 14538)],
  branch [(0, leaf 14562), (1, leaf 14563), (17, leaf 14556), (19, leaf 14564), (23, leaf 14565), (31, leaf 14566), (32, leaf 14567), (33, leaf 14568), (97, leaf 14569), (225, branch [(0, leaf 15748), (1, leaf 15749), (33, leaf 15750), (97, leaf 15751), (225, leaf 15752), (481, leaf 15753)]), (229, leaf 14570), (233, leaf 14571)],
  branch [(0, leaf 14572), (1, leaf 14573), (17, leaf 14574), (32, leaf 14575), (81, leaf 14576), (209, branch [(0, leaf 15754), (1, leaf 15755)]), (211, leaf 14577), (213, leaf 14578), (215, leaf 14558), (217, branch [(0, leaf 15754), (1, leaf 15756)]), (225, branch [(0, leaf 15754), (1, leaf 15757), (33, leaf 15758), (97, leaf 15759), (225, leaf 15760), (481, leaf 15761)]), (233, branch [(0, leaf 15754), (1, leaf 15756)]), (241, branch [(0, leaf 15754), (1, leaf 15755)]), (249, branch [(0, leaf 15754), (1, leaf 15756)])],
  branch [(0, leaf 14579), (1, leaf 14536), (3, leaf 14538), (128, leaf 14580)],
  branch [(0, leaf 14581), (1, leaf 14552), (17, leaf 14582), (19, leaf 14538), (128, leaf 14583)],
  branch [(0, leaf 14584), (1, leaf 14585), (33, leaf 14586), (64, leaf 14550), (97, leaf 14569), (128, leaf 14587), (225, branch [(0, leaf 15762), (1, leaf 15763), (33, leaf 15764), (97, leaf 15751), (225, leaf 15752), (481, leaf 15765)]), (227, leaf 14546), (229, leaf 14588), (231, leaf 14547), (233, leaf 14589), (239, leaf 14548), (241, leaf 14590), (255, leaf 14549)],
  branch [(0, leaf 14591), (2, leaf 14592), (3, leaf 14538), (32, leaf 14593), (128, leaf 14594)],
  branch [(0, leaf 13970), (1, leaf 13971), (2, leaf 13972), (3, leaf 13935)],
  branch [(0, leaf 14595), (1, leaf 14596), (2, leaf 14209), (3, leaf 13973), (7, leaf 13946)],
  branch [(0, leaf 14597), (1, leaf 14598), (2, leaf 14209), (3, leaf 13974), (7, leaf 13975)],
  branch [(0, leaf 14599), (2, leaf 14600), (3, leaf 13974), (7, leaf 13981), (15, leaf 13982), (32, leaf 14601)],
  branch [(0, leaf 14602), (1, leaf 14603), (3, leaf 13963), (7, leaf 13964), (15, leaf 13933), (32, leaf 14604)],
  branch [(0, leaf 13983), (1, leaf 13984), (3, leaf 13935), (128, leaf 13985)],
  branch [(0, leaf 14605), (2, leaf 14606), (3, leaf 13973), (7, leaf 13946), (64, leaf 14607), (128, leaf 14608)],
  branch [(0, leaf 14609), (2, leaf 14610), (3, leaf 13931), (7, leaf 13932), (15, leaf 13933), (64, leaf 14611), (128, leaf 14612)],
  branch [(0, leaf 14613), (1, leaf 14614), (5, leaf 14615), (7, leaf 13935), (32, leaf 14604), (128, leaf 14616)],
  branch [(0, leaf 13992), (128, branch [(0, leaf 15766), (1, leaf 15767), (3, leaf 15531)]), (129, branch [(0, leaf 15768), (1, leaf 15769), (3, leaf 15533)]), (130, leaf 13969), (132, leaf 14617), (136, leaf 14618), (144, branch [(0, leaf 15664), (1, leaf 15770)]), (145, leaf 13995), (160, branch [(0, leaf 15771), (1, leaf 15772), (3, leaf 15531)]), (161, branch [(0, leaf 15768), (1, leaf 15769), (3, leaf 15533)]), (176, branch [(0, leaf 15664), (1, leaf 15773)]), (192, branch [(0, leaf 15774), (1, leaf 15775), (3, leaf 15531)]), (193, branch [(0, leaf 15768), (1, leaf 15769), (3, leaf 15533)]), (208, branch [(0, leaf 15664), (1, leaf 15776)]), (224, branch [(0, leaf 15771), (1, leaf 15772), (3, leaf 15531)]), (225, branch [(0, leaf 15768), (1, leaf 15769), (3, leaf 15533)]), (240, branch [(0, leaf 15664), (1, leaf 15773)])],
  branch [(0, leaf 14619), (1, leaf 14620), (2, leaf 14621), (3, leaf 12645)],
  branch [(0, leaf 14622), (1, leaf 14623), (2, leaf 14624), (3, leaf 12645)],
  branch [(0, leaf 14625), (1, leaf 14620), (3, leaf 12645), (128, leaf 14626)],
  branch [(0, leaf 14627), (64, leaf 12649), (128, leaf 14628), (192, branch [(0, leaf 14905), (1, leaf 14906), (3, leaf 14907)]), (193, branch [(0, leaf 14908), (1, leaf 14909), (3, leaf 14910)]), (194, leaf 12651), (195, leaf 12645), (196, leaf 12652), (197, leaf 12653), (200, leaf 12654), (201, leaf 12655), (208, branch [(0, leaf 15777), (1, leaf 14912)]), (209, leaf 12656), (224, branch [(0, leaf 14913), (1, leaf 14914), (3, leaf 14907)]), (225, branch [(0, leaf 14908), (1, leaf 14909), (3, leaf 14910)]), (240, branch [(0, leaf 15777), (1, leaf 14912)])],
  branch [(0, leaf 14629), (2, leaf 14630), (3, leaf 12645), (64, leaf 14631), (128, leaf 14632)],
  branch [(0, leaf 12657), (128, branch [(0, leaf 15778), (1, leaf 15779), (3, leaf 14917)]), (129, branch [(0, leaf 14908), (1, leaf 14909), (3, leaf 14910)]), (130, leaf 12658), (132, leaf 12659), (136, leaf 12660), (144, branch [(0, leaf 15777), (1, leaf 14918)]), (145, leaf 12661), (160, branch [(0, leaf 14913), (1, leaf 14914), (3, leaf 14917)]), (161, branch [(0, leaf 14908), (1, leaf 14909), (3, leaf 14910)]), (176, branch [(0, leaf 15777), (1, leaf 12775)]), (192, branch [(0, leaf 14905), (1, leaf 14906), (3, leaf 14917)]), (193, branch [(0, leaf 14908), (1, leaf 14909), (3, leaf 14910)]), (208, branch [(0, leaf 15777), (1, leaf 14919)]), (224, branch [(0, leaf 14913), (1, leaf 14914), (3, leaf 14917)]), (225, branch [(0, leaf 14908), (1, leaf 14909), (3, leaf 14910)]), (240, branch [(0, leaf 15777), (1, leaf 12775)])],
  branch [(0, leaf 14003), (1, leaf 14633), (2, leaf 14634), (3, leaf 14635)],
  branch [(0, leaf 14052), (1, leaf 14053), (3, leaf 14635), (128, leaf 14057)],
  branch [(0, leaf 14636), (1, leaf 14633), (3, leaf 14635), (64, leaf 14637), (128, leaf 14638)],
  branch [(0, leaf 14639), (2, leaf 14640), (3, leaf 14635), (4, leaf 14641), (5, leaf 14642), (64, leaf 14643), (128, leaf 14644)],
  branch [(0, leaf 14645), (1, leaf 13597), (2, leaf 12720), (3, leaf 14646), (7, leaf 14647), (15, leaf 14078)],
  branch [(0, leaf 13596), (1, leaf 13597), (3, leaf 14129), (7, leaf 14130), (15, leaf 14078), (128, leaf 13600)],
  branch [(0, leaf 14648), (1, leaf 12736), (17, leaf 12737), (19, leaf 14646), (23, leaf 14647), (31, leaf 14078), (64, leaf 14649), (128, leaf 12739)],
  branch [(0, leaf 14650), (2, leaf 14651), (3, leaf 14652), (4, leaf 14653), (5, leaf 14654), (7, leaf 14655), (15, leaf 14078), (64, leaf 14656), (128, leaf 14657)],
  branch [(0, leaf 13710), (1, leaf 14149), (2, leaf 14658), (3, leaf 14143)],
  branch [(0, leaf 13726), (1, leaf 14149), (3, leaf 14143), (128, leaf 13731)],
  branch [(0, leaf 14659), (1, leaf 14660), (17, leaf 14661), (19, leaf 14143), (64, leaf 14662), (128, leaf 14663)],
  branch [(0, leaf 14664), (2, leaf 14665), (3, leaf 14143)],
  branch [(0, leaf 14219), (1, leaf 13984), (3, leaf 14666), (128, leaf 14220)],
  branch [(0, leaf 14667), (64, leaf 14668), (128, leaf 14669), (192, branch [(0, leaf 15780), (2, leaf 15781)]), (193, branch [(0, leaf 15769), (2, leaf 15782)]), (194, leaf 14670), (196, leaf 14671), (198, leaf 14672), (200, leaf 14673), (208, branch [(0, leaf 15783), (2, leaf 15781)]), (209, leaf 14674), (224, branch [(0, leaf 15784), (2, leaf 15781)]), (225, branch [(0, leaf 15769), (2, leaf 15782)]), (240, branch [(0, leaf 15783), (2, leaf 15781)])],
  branch [(0, leaf 14675), (128, branch [(0, leaf 15785), (1, leaf 15786), (3, leaf 15787)]), (129, branch [(0, leaf 15788), (1, leaf 15789), (3, leaf 15782)]), (130, leaf 14676), (132, leaf 14677), (136, leaf 14678), (144, branch [(0, leaf 15790), (1, leaf 15791)]), (145, leaf 14679), (160, branch [(0, leaf 15792), (1, leaf 15793), (3, leaf 15787)]), (161, branch [(0, leaf 15788), (1, leaf 15789), (3, leaf 15782)]), (176, branch [(0, leaf 15790), (1, leaf 15794)]), (192, branch [(0, leaf 15795), (2, leaf 15796), (3, leaf 15787)]), (193, branch [(0, leaf 15789), (2, leaf 15782)]), (208, branch [(0, leaf 15797), (2, leaf 15798)]), (224, branch [(0, leaf 15793), (2, leaf 15796), (3, leaf 15787)]), (225, branch [(0, leaf 15789), (2, leaf 15782)]), (240, branch [(0, leaf 15797), (2, leaf 15798)])],
  branch [(0, leaf 14680), (1, leaf 14681), (3, leaf 12791), (64, leaf 12792), (128, leaf 14682)],
  branch [(0, leaf 14683), (1, leaf 14684), (2, leaf 14685), (3, leaf 14686), (7, leaf 14687), (15, leaf 14688), (31, leaf 14689), (63, leaf 14690), (127, leaf 14691), (255, leaf 14692)],
  branch [(0, leaf 14693), (1, leaf 14694), (2, leaf 14695), (3, leaf 14696), (7, leaf 14687), (15, leaf 14697), (31, leaf 14698), (63, leaf 14699), (127, leaf 14691), (255, leaf 14692)],
  branch [(0, leaf 14700), (1, leaf 14684), (2, leaf 14685), (3, leaf 14701), (7, leaf 14702), (15, leaf 14703), (31, leaf 14704)],
  branch [(0, leaf 14705), (1, leaf 14706), (2, leaf 14707), (3, leaf 14708), (7, leaf 14709), (15, leaf 14710), (31, leaf 14711)],
  branch [(0, leaf 14712), (1, leaf 14713), (2, leaf 14714), (3, leaf 14715), (7, leaf 14716), (15, leaf 14717), (31, leaf 14718)],
  branch [(0, leaf 14719), (1, leaf 14713), (2, leaf 14720), (3, leaf 14721), (7, leaf 14722), (15, leaf 14723), (31, leaf 14724)],
  branch [(0, leaf 14725), (1, leaf 14713), (2, leaf 14726), (3, leaf 14715), (7, leaf 14716), (15, leaf 14727)],
  branch [(0, leaf 14683), (1, leaf 14684), (2, leaf 14685), (3, leaf 14728), (7, leaf 14729), (15, leaf 14730), (31, leaf 14731)],
  branch [(0, leaf 14732), (1, leaf 14706), (2, leaf 14707), (3, leaf 14696), (7, leaf 14733), (15, leaf 14734), (31, leaf 14735)],
  branch [(0, leaf 14736), (1, leaf 14706), (2, leaf 14707), (3, leaf 14708), (7, leaf 14709), (15, leaf 14710), (31, leaf 14704)],
  branch [(0, leaf 14725), (1, leaf 14713), (2, leaf 14726), (3, leaf 14737), (7, leaf 14738), (15, leaf 14739)],
  branch [(0, leaf 14740), (1, leaf 14741), (2, leaf 14742), (3, leaf 14743), (7, leaf 14744), (15, leaf 14745), (31, leaf 14711)],
  branch [(0, leaf 14746), (1, leaf 14713), (2, leaf 14747), (3, leaf 14715), (7, leaf 14748)],
  branch [(0, leaf 14736), (1, leaf 14706), (2, leaf 14707), (3, leaf 14686), (7, leaf 14733), (15, leaf 14734), (31, leaf 14749)],
  branch [(0, leaf 14725), (1, leaf 14713), (2, leaf 14726), (3, leaf 14737), (7, leaf 14738), (15, leaf 14750), (31, leaf 14751)],
  branch [(0, leaf 14740), (1, leaf 14741), (2, leaf 14742), (3, leaf 14752), (7, leaf 14753), (15, leaf 14754), (31, leaf 14755)],
  branch [(0, leaf 14746), (1, leaf 14713), (2, leaf 14747), (3, leaf 14721), (7, leaf 14722), (15, leaf 14723), (31, leaf 14724)],
  branch [(0, leaf 14740), (1, leaf 14756), (2, leaf 14742), (3, leaf 14743), (7, leaf 14744), (15, leaf 14745), (31, leaf 14757), (63, leaf 14758), (127, leaf 14759), (255, leaf 14760)],
  branch [(0, leaf 14746), (1, leaf 14713), (2, leaf 14747), (3, leaf 14715), (7, leaf 14761), (15, leaf 14762)],
  branch [(0, leaf 14763), (1, leaf 14764), (2, leaf 14765), (3, leaf 14721), (7, leaf 14722), (15, leaf 14766)],
  branch [(0, leaf 14767), (1, leaf 14768), (2, leaf 14769), (3, leaf 14770), (7, leaf 14771), (15, leaf 14772), (31, leaf 14711)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 5 8 (catalog8 i) (roots.getD (i - 2688) (leaf 0))

private theorem checked2688_2692 (i : Nat) (hl : 2688 ≤ i) (hh : i < 2692) :
    checkRoot i = true :=
  checkBlock_sound (start := 2688) (count := 4) (by decide +kernel) i hl hh
private theorem checked2692_2696 (i : Nat) (hl : 2692 ≤ i) (hh : i < 2696) :
    checkRoot i = true :=
  checkBlock_sound (start := 2692) (count := 4) (by decide +kernel) i hl hh
private theorem checked2688_2696 (i : Nat) (hl : 2688 ≤ i) (hh : i < 2696) :
    checkRoot i = true :=
  replay_split checked2688_2692 checked2692_2696 i hl hh
private theorem checked2696_2700 (i : Nat) (hl : 2696 ≤ i) (hh : i < 2700) :
    checkRoot i = true :=
  checkBlock_sound (start := 2696) (count := 4) (by decide +kernel) i hl hh
private theorem checked2700_2704 (i : Nat) (hl : 2700 ≤ i) (hh : i < 2704) :
    checkRoot i = true :=
  checkBlock_sound (start := 2700) (count := 4) (by decide +kernel) i hl hh
private theorem checked2696_2704 (i : Nat) (hl : 2696 ≤ i) (hh : i < 2704) :
    checkRoot i = true :=
  replay_split checked2696_2700 checked2700_2704 i hl hh
private theorem checked2688_2704 (i : Nat) (hl : 2688 ≤ i) (hh : i < 2704) :
    checkRoot i = true :=
  replay_split checked2688_2696 checked2696_2704 i hl hh
private theorem checked2704_2708 (i : Nat) (hl : 2704 ≤ i) (hh : i < 2708) :
    checkRoot i = true :=
  checkBlock_sound (start := 2704) (count := 4) (by decide +kernel) i hl hh
private theorem checked2708_2712 (i : Nat) (hl : 2708 ≤ i) (hh : i < 2712) :
    checkRoot i = true :=
  checkBlock_sound (start := 2708) (count := 4) (by decide +kernel) i hl hh
private theorem checked2704_2712 (i : Nat) (hl : 2704 ≤ i) (hh : i < 2712) :
    checkRoot i = true :=
  replay_split checked2704_2708 checked2708_2712 i hl hh
private theorem checked2712_2716 (i : Nat) (hl : 2712 ≤ i) (hh : i < 2716) :
    checkRoot i = true :=
  checkBlock_sound (start := 2712) (count := 4) (by decide +kernel) i hl hh
private theorem checked2716_2720 (i : Nat) (hl : 2716 ≤ i) (hh : i < 2720) :
    checkRoot i = true :=
  checkBlock_sound (start := 2716) (count := 4) (by decide +kernel) i hl hh
private theorem checked2712_2720 (i : Nat) (hl : 2712 ≤ i) (hh : i < 2720) :
    checkRoot i = true :=
  replay_split checked2712_2716 checked2716_2720 i hl hh
private theorem checked2704_2720 (i : Nat) (hl : 2704 ≤ i) (hh : i < 2720) :
    checkRoot i = true :=
  replay_split checked2704_2712 checked2712_2720 i hl hh
private theorem checked2688_2720 (i : Nat) (hl : 2688 ≤ i) (hh : i < 2720) :
    checkRoot i = true :=
  replay_split checked2688_2704 checked2704_2720 i hl hh
private theorem checked2720_2724 (i : Nat) (hl : 2720 ≤ i) (hh : i < 2724) :
    checkRoot i = true :=
  checkBlock_sound (start := 2720) (count := 4) (by decide +kernel) i hl hh
private theorem checked2724_2728 (i : Nat) (hl : 2724 ≤ i) (hh : i < 2728) :
    checkRoot i = true :=
  checkBlock_sound (start := 2724) (count := 4) (by decide +kernel) i hl hh
private theorem checked2720_2728 (i : Nat) (hl : 2720 ≤ i) (hh : i < 2728) :
    checkRoot i = true :=
  replay_split checked2720_2724 checked2724_2728 i hl hh
private theorem checked2728_2732 (i : Nat) (hl : 2728 ≤ i) (hh : i < 2732) :
    checkRoot i = true :=
  checkBlock_sound (start := 2728) (count := 4) (by decide +kernel) i hl hh
private theorem checked2732_2736 (i : Nat) (hl : 2732 ≤ i) (hh : i < 2736) :
    checkRoot i = true :=
  checkBlock_sound (start := 2732) (count := 4) (by decide +kernel) i hl hh
private theorem checked2728_2736 (i : Nat) (hl : 2728 ≤ i) (hh : i < 2736) :
    checkRoot i = true :=
  replay_split checked2728_2732 checked2732_2736 i hl hh
private theorem checked2720_2736 (i : Nat) (hl : 2720 ≤ i) (hh : i < 2736) :
    checkRoot i = true :=
  replay_split checked2720_2728 checked2728_2736 i hl hh
private theorem checked2736_2740 (i : Nat) (hl : 2736 ≤ i) (hh : i < 2740) :
    checkRoot i = true :=
  checkBlock_sound (start := 2736) (count := 4) (by decide +kernel) i hl hh
private theorem checked2740_2744 (i : Nat) (hl : 2740 ≤ i) (hh : i < 2744) :
    checkRoot i = true :=
  checkBlock_sound (start := 2740) (count := 4) (by decide +kernel) i hl hh
private theorem checked2736_2744 (i : Nat) (hl : 2736 ≤ i) (hh : i < 2744) :
    checkRoot i = true :=
  replay_split checked2736_2740 checked2740_2744 i hl hh
private theorem checked2744_2748 (i : Nat) (hl : 2744 ≤ i) (hh : i < 2748) :
    checkRoot i = true :=
  checkBlock_sound (start := 2744) (count := 4) (by decide +kernel) i hl hh
private theorem checked2748_2752 (i : Nat) (hl : 2748 ≤ i) (hh : i < 2752) :
    checkRoot i = true :=
  checkBlock_sound (start := 2748) (count := 4) (by decide +kernel) i hl hh
private theorem checked2744_2752 (i : Nat) (hl : 2744 ≤ i) (hh : i < 2752) :
    checkRoot i = true :=
  replay_split checked2744_2748 checked2748_2752 i hl hh
private theorem checked2736_2752 (i : Nat) (hl : 2736 ≤ i) (hh : i < 2752) :
    checkRoot i = true :=
  replay_split checked2736_2744 checked2744_2752 i hl hh
private theorem checked2720_2752 (i : Nat) (hl : 2720 ≤ i) (hh : i < 2752) :
    checkRoot i = true :=
  replay_split checked2720_2736 checked2736_2752 i hl hh
private theorem checked2688_2752 (i : Nat) (hl : 2688 ≤ i) (hh : i < 2752) :
    checkRoot i = true :=
  replay_split checked2688_2720 checked2720_2752 i hl hh
private theorem checked2752_2756 (i : Nat) (hl : 2752 ≤ i) (hh : i < 2756) :
    checkRoot i = true :=
  checkBlock_sound (start := 2752) (count := 4) (by decide +kernel) i hl hh
private theorem checked2756_2760 (i : Nat) (hl : 2756 ≤ i) (hh : i < 2760) :
    checkRoot i = true :=
  checkBlock_sound (start := 2756) (count := 4) (by decide +kernel) i hl hh
private theorem checked2752_2760 (i : Nat) (hl : 2752 ≤ i) (hh : i < 2760) :
    checkRoot i = true :=
  replay_split checked2752_2756 checked2756_2760 i hl hh
private theorem checked2760_2764 (i : Nat) (hl : 2760 ≤ i) (hh : i < 2764) :
    checkRoot i = true :=
  checkBlock_sound (start := 2760) (count := 4) (by decide +kernel) i hl hh
private theorem checked2764_2768 (i : Nat) (hl : 2764 ≤ i) (hh : i < 2768) :
    checkRoot i = true :=
  checkBlock_sound (start := 2764) (count := 4) (by decide +kernel) i hl hh
private theorem checked2760_2768 (i : Nat) (hl : 2760 ≤ i) (hh : i < 2768) :
    checkRoot i = true :=
  replay_split checked2760_2764 checked2764_2768 i hl hh
private theorem checked2752_2768 (i : Nat) (hl : 2752 ≤ i) (hh : i < 2768) :
    checkRoot i = true :=
  replay_split checked2752_2760 checked2760_2768 i hl hh
private theorem checked2768_2772 (i : Nat) (hl : 2768 ≤ i) (hh : i < 2772) :
    checkRoot i = true :=
  checkBlock_sound (start := 2768) (count := 4) (by decide +kernel) i hl hh
private theorem checked2772_2776 (i : Nat) (hl : 2772 ≤ i) (hh : i < 2776) :
    checkRoot i = true :=
  checkBlock_sound (start := 2772) (count := 4) (by decide +kernel) i hl hh
private theorem checked2768_2776 (i : Nat) (hl : 2768 ≤ i) (hh : i < 2776) :
    checkRoot i = true :=
  replay_split checked2768_2772 checked2772_2776 i hl hh
private theorem checked2776_2780 (i : Nat) (hl : 2776 ≤ i) (hh : i < 2780) :
    checkRoot i = true :=
  checkBlock_sound (start := 2776) (count := 4) (by decide +kernel) i hl hh
private theorem checked2780_2784 (i : Nat) (hl : 2780 ≤ i) (hh : i < 2784) :
    checkRoot i = true :=
  checkBlock_sound (start := 2780) (count := 4) (by decide +kernel) i hl hh
private theorem checked2776_2784 (i : Nat) (hl : 2776 ≤ i) (hh : i < 2784) :
    checkRoot i = true :=
  replay_split checked2776_2780 checked2780_2784 i hl hh
private theorem checked2768_2784 (i : Nat) (hl : 2768 ≤ i) (hh : i < 2784) :
    checkRoot i = true :=
  replay_split checked2768_2776 checked2776_2784 i hl hh
private theorem checked2752_2784 (i : Nat) (hl : 2752 ≤ i) (hh : i < 2784) :
    checkRoot i = true :=
  replay_split checked2752_2768 checked2768_2784 i hl hh
private theorem checked2784_2788 (i : Nat) (hl : 2784 ≤ i) (hh : i < 2788) :
    checkRoot i = true :=
  checkBlock_sound (start := 2784) (count := 4) (by decide +kernel) i hl hh
private theorem checked2788_2792 (i : Nat) (hl : 2788 ≤ i) (hh : i < 2792) :
    checkRoot i = true :=
  checkBlock_sound (start := 2788) (count := 4) (by decide +kernel) i hl hh
private theorem checked2784_2792 (i : Nat) (hl : 2784 ≤ i) (hh : i < 2792) :
    checkRoot i = true :=
  replay_split checked2784_2788 checked2788_2792 i hl hh
private theorem checked2792_2796 (i : Nat) (hl : 2792 ≤ i) (hh : i < 2796) :
    checkRoot i = true :=
  checkBlock_sound (start := 2792) (count := 4) (by decide +kernel) i hl hh
private theorem checked2796_2800 (i : Nat) (hl : 2796 ≤ i) (hh : i < 2800) :
    checkRoot i = true :=
  checkBlock_sound (start := 2796) (count := 4) (by decide +kernel) i hl hh
private theorem checked2792_2800 (i : Nat) (hl : 2792 ≤ i) (hh : i < 2800) :
    checkRoot i = true :=
  replay_split checked2792_2796 checked2796_2800 i hl hh
private theorem checked2784_2800 (i : Nat) (hl : 2784 ≤ i) (hh : i < 2800) :
    checkRoot i = true :=
  replay_split checked2784_2792 checked2792_2800 i hl hh
private theorem checked2800_2804 (i : Nat) (hl : 2800 ≤ i) (hh : i < 2804) :
    checkRoot i = true :=
  checkBlock_sound (start := 2800) (count := 4) (by decide +kernel) i hl hh
private theorem checked2804_2808 (i : Nat) (hl : 2804 ≤ i) (hh : i < 2808) :
    checkRoot i = true :=
  checkBlock_sound (start := 2804) (count := 4) (by decide +kernel) i hl hh
private theorem checked2800_2808 (i : Nat) (hl : 2800 ≤ i) (hh : i < 2808) :
    checkRoot i = true :=
  replay_split checked2800_2804 checked2804_2808 i hl hh
private theorem checked2808_2812 (i : Nat) (hl : 2808 ≤ i) (hh : i < 2812) :
    checkRoot i = true :=
  checkBlock_sound (start := 2808) (count := 4) (by decide +kernel) i hl hh
private theorem checked2812_2816 (i : Nat) (hl : 2812 ≤ i) (hh : i < 2816) :
    checkRoot i = true :=
  checkBlock_sound (start := 2812) (count := 4) (by decide +kernel) i hl hh
private theorem checked2808_2816 (i : Nat) (hl : 2808 ≤ i) (hh : i < 2816) :
    checkRoot i = true :=
  replay_split checked2808_2812 checked2812_2816 i hl hh
private theorem checked2800_2816 (i : Nat) (hl : 2800 ≤ i) (hh : i < 2816) :
    checkRoot i = true :=
  replay_split checked2800_2808 checked2808_2816 i hl hh
private theorem checked2784_2816 (i : Nat) (hl : 2784 ≤ i) (hh : i < 2816) :
    checkRoot i = true :=
  replay_split checked2784_2800 checked2800_2816 i hl hh
private theorem checked2752_2816 (i : Nat) (hl : 2752 ≤ i) (hh : i < 2816) :
    checkRoot i = true :=
  replay_split checked2752_2784 checked2784_2816 i hl hh
private theorem checked2688_2816 (i : Nat) (hl : 2688 ≤ i) (hh : i < 2816) :
    checkRoot i = true :=
  replay_split checked2688_2752 checked2752_2816 i hl hh

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 2688 ≤ i)
    (hh : i < 2816) : AllExtensions (HasWitness edges) 8 (catalog8 i) 5 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked2688_2816 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots2688
