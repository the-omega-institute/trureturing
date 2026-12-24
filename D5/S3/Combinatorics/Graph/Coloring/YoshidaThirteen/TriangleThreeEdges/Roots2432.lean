/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Roots2432
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen
   digest: Check the extension trees for catalog roots starting at 2432. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots2432

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

open YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 5) := #[
  branch [(0, leaf 13025), (1, leaf 13002), (2, leaf 13026), (3, leaf 13027), (7, leaf 13028), (15, leaf 13029), (31, leaf 13030), (63, leaf 13031), (127, leaf 13000), (255, leaf 13001)],
  branch [(0, leaf 12836), (1, leaf 13032), (2, leaf 13003), (17, leaf 13033), (49, leaf 13034), (177, branch [(0, leaf 15154), (1, leaf 15155)]), (179, branch [(0, leaf 15154), (1, leaf 15156)]), (181, leaf 13035), (183, leaf 13005), (185, leaf 13036), (187, leaf 13037), (191, leaf 13008), (241, branch [(0, leaf 15154), (1, leaf 15155)]), (243, branch [(0, leaf 15154), (1, leaf 15156)]), (255, leaf 13010)],
  branch [(0, leaf 12971), (1, leaf 13049), (17, leaf 13050), (49, leaf 13034), (128, leaf 13051), (177, branch [(0, leaf 15159), (1, leaf 15108)]), (179, leaf 13052), (181, leaf 13053), (183, leaf 13054), (185, leaf 12978), (191, leaf 13055), (241, branch [(0, leaf 15159), (1, leaf 15108)]), (255, leaf 13001)],
  branch [(0, leaf 13056), (1, leaf 13002), (3, leaf 13040), (7, leaf 13041), (15, leaf 13042), (31, leaf 13043), (63, leaf 13044), (127, leaf 13000), (128, leaf 13057), (255, leaf 13001)],
  branch [(0, leaf 12982), (1, leaf 13045), (17, leaf 13046), (49, leaf 13034), (128, leaf 12985), (177, branch [(0, leaf 15157), (1, leaf 15158)]), (179, leaf 13027), (181, leaf 13047), (183, leaf 13028), (185, leaf 13048), (191, leaf 13031), (241, branch [(0, leaf 15157), (1, leaf 15158)]), (255, leaf 13001)],
  branch [(0, leaf 13058), (128, branch [(0, leaf 15160), (1, leaf 15161), (2, leaf 15162), (3, leaf 15163), (7, leaf 15164), (15, leaf 15165), (31, leaf 15166), (63, leaf 15167), (127, leaf 15168), (255, leaf 15169), (511, leaf 15170)]), (129, branch [(0, leaf 15171), (1, leaf 15172), (3, leaf 15173), (7, leaf 15174)]), (130, leaf 13001), (132, leaf 13010), (136, leaf 13059), (144, branch [(0, leaf 15175), (1, leaf 15176), (3, leaf 15177)]), (145, branch [(0, leaf 15171), (1, leaf 15178), (3, leaf 15177)]), (160, branch [(0, leaf 15179), (1, leaf 15180), (3, leaf 15181)]), (161, branch [(0, leaf 15171), (1, leaf 15172), (3, leaf 15181)]), (176, branch [(0, leaf 15175), (1, leaf 15182), (3, leaf 15183)]), (177, branch [(0, leaf 15171), (1, leaf 15184), (3, leaf 15183)]), (192, branch [(0, leaf 15160), (1, leaf 15161), (2, leaf 15162), (3, leaf 15163), (7, leaf 15164), (15, leaf 15165), (31, leaf 15166), (63, leaf 15167), (127, leaf 15168), (255, leaf 15169), (511, leaf 15170)]), (193, branch [(0, leaf 15171), (1, leaf 15172), (3, leaf 15173), (7, leaf 15174)]), (208, branch [(0, leaf 15175), (1, leaf 15176), (3, leaf 15177)]), (209, branch [(0, leaf 15171), (1, leaf 15178), (3, leaf 15177)]), (224, branch [(0, leaf 15179), (1, leaf 15180), (3, leaf 15181)]), (225, branch [(0, leaf 15171), (1, leaf 15172), (3, leaf 15181)]), (240, branch [(0, leaf 15175), (1, leaf 15182), (3, leaf 15183)]), (241, branch [(0, leaf 15171), (1, leaf 15184), (3, leaf 15183)])],
  branch [(0, leaf 13060), (1, leaf 13061), (2, leaf 13062), (3, leaf 13063), (17, leaf 13064), (19, leaf 13065), (49, leaf 13066), (51, leaf 13067), (113, branch [(0, leaf 15185), (1, leaf 15186), (17, leaf 15187), (49, leaf 15188), (113, leaf 15189), (369, branch [(0, leaf 7515), (1, leaf 7516)]), (371, leaf 15190), (373, leaf 15191), (377, leaf 15192), (497, branch [(0, leaf 7515), (1, leaf 7516)])]), (115, branch [(0, leaf 15193), (1, leaf 15194)]), (117, branch [(0, leaf 15185), (1, leaf 15195)]), (119, branch [(0, leaf 15193), (1, leaf 15196)]), (121, branch [(0, leaf 15185), (1, leaf 15197)]), (123, branch [(0, leaf 15193), (1, leaf 15194)]), (125, branch [(0, leaf 15185), (1, leaf 15195)]), (127, branch [(0, leaf 15193), (1, leaf 15198)]), (241, branch [(0, leaf 15185), (1, leaf 15186), (17, leaf 15187), (49, leaf 15188), (113, leaf 15189), (369, branch [(0, leaf 7515), (1, leaf 7516)]), (371, leaf 15190), (373, leaf 15191), (377, leaf 15192), (497, branch [(0, leaf 7515), (1, leaf 7516)])]), (243, branch [(0, leaf 15193), (1, leaf 15194)]), (245, branch [(0, leaf 15185), (1, leaf 15195)]), (247, branch [(0, leaf 15193), (1, leaf 15196)]), (249, branch [(0, leaf 15185), (1, leaf 15197)]), (251, branch [(0, leaf 15193), (1, leaf 15194)]), (253, branch [(0, leaf 15185), (1, leaf 15195)]), (255, branch [(0, leaf 15193), (1, leaf 15199), (3, leaf 15200)])],
  branch [(0, leaf 13068), (1, leaf 13069), (16, leaf 13070), (17, leaf 13071), (33, leaf 13072), (48, leaf 13073), (49, leaf 13074), (81, leaf 13075), (97, leaf 13076), (112, leaf 13077), (113, branch [(0, leaf 15201), (1, leaf 15202), (17, leaf 15203), (49, leaf 15204), (113, leaf 15205), (369, branch [(0, leaf 7517), (1, leaf 7518)]), (371, leaf 15206), (373, leaf 15207), (377, leaf 15208), (497, branch [(0, leaf 7517), (1, leaf 7518)])]), (115, branch [(0, leaf 15201), (1, leaf 15209)]), (117, branch [(0, leaf 15201), (1, leaf 15210)]), (119, branch [(0, leaf 15201), (1, leaf 15211)]), (121, branch [(0, leaf 15212), (1, leaf 15213)]), (123, branch [(0, leaf 15212), (1, leaf 15209)]), (125, branch [(0, leaf 15212), (1, leaf 15210)]), (127, branch [(0, leaf 15212), (1, leaf 15198)]), (177, branch [(0, leaf 15214), (1, leaf 15215), (17, leaf 15216), (49, leaf 15217), (177, leaf 15218), (433, branch [(0, leaf 7519), (1, leaf 7520)]), (435, leaf 15206), (437, leaf 15207), (441, leaf 15208), (497, branch [(0, leaf 7519), (1, leaf 7521)])]), (179, branch [(0, leaf 15214), (1, leaf 15209)]), (181, branch [(0, leaf 15214), (1, leaf 15210)]), (183, branch [(0, leaf 15214), (1, leaf 15211)]), (185, branch [(0, leaf 15212), (1, leaf 15213)]), (187, branch [(0, leaf 15212), (1, leaf 15209)]), (189, branch [(0, leaf 15212), (1, leaf 15210)]), (191, branch [(0, leaf 15212), (1, leaf 15219)]), (209, leaf 13078), (225, leaf 13079), (240, leaf 13080), (241, branch [(0, leaf 15220), (1, leaf 15221), (16, leaf 15222), (17, leaf 15223), (49, leaf 15224), (113, leaf 15225), (369, branch [(0, leaf 7522), (1, leaf 7518)]), (371, leaf 15206), (373, leaf 15207), (377, leaf 15208), (433, branch [(0, leaf 7522), (1, leaf 7518)]), (497, branch [(0, leaf 7522), (1, leaf 7518)])]), (243, branch [(0, leaf 15220), (1, leaf 15209), (16, leaf 15222)]), (245, branch [(0, leaf 15220), (1, leaf 15210), (16, leaf 15222)]), (247, branch [(0, leaf 15220), (1, leaf 15211), (16, leaf 15222)]), (249, branch [(0, leaf 15212), (1, leaf 15213)]), (251, branch [(0, leaf 15212), (1, leaf 15209)]), (253, branch [(0, leaf 15212), (1, leaf 15210)]), (255, branch [(0, leaf 15212), (1, leaf 15226), (3, leaf 15227)])],
  branch [(0, leaf 13077), (1, leaf 13076), (17, leaf 13075), (49, leaf 13074), (113, branch [(0, leaf 15201), (1, leaf 15202), (17, leaf 15203), (49, leaf 15204), (113, leaf 15205), (369, branch [(0, leaf 7517), (1, leaf 7518)]), (371, leaf 15206), (373, leaf 15207), (377, leaf 15208), (497, branch [(0, leaf 7517), (1, leaf 7518)])]), (115, branch [(0, leaf 15228), (1, leaf 15209)]), (117, branch [(0, leaf 15229), (1, leaf 15210)]), (119, branch [(0, leaf 15228), (1, leaf 15211)]), (121, branch [(0, leaf 15212), (1, leaf 15213)]), (123, branch [(0, leaf 15228), (1, leaf 15209)]), (125, branch [(0, leaf 15229), (1, leaf 15210)]), (127, branch [(0, leaf 15228), (1, leaf 15198)]), (128, leaf 13081), (129, leaf 13079), (144, leaf 13080), (145, leaf 13078), (177, branch [(0, leaf 15230), (1, leaf 15221), (2, leaf 15231), (17, leaf 15223), (49, leaf 15217), (177, leaf 15225), (433, branch [(0, leaf 7522), (1, leaf 7520)]), (435, leaf 15206), (437, leaf 15207), (441, leaf 15208), (497, branch [(0, leaf 7522), (1, leaf 7521)])]), (179, branch [(0, leaf 15228), (1, leaf 15209)]), (181, branch [(0, leaf 15229), (1, leaf 15210)]), (183, branch [(0, leaf 15228), (1, leaf 15211)]), (185, branch [(0, leaf 15212), (1, leaf 15213)]), (187, branch [(0, leaf 15228), (1, leaf 15209)]), (189, branch [(0, leaf 15229), (1, leaf 15210)]), (191, branch [(0, leaf 15228), (1, leaf 15232)]), (241, branch [(0, leaf 15233), (1, leaf 15221), (16, leaf 15222), (17, leaf 15223), (49, leaf 15224), (113, leaf 15225), (369, branch [(0, leaf 7522), (1, leaf 7518)]), (371, leaf 15206), (373, leaf 15207), (377, leaf 15208), (433, branch [(0, leaf 7522), (1, leaf 7518)]), (497, branch [(0, leaf 7522), (1, leaf 7518)])]), (243, branch [(0, leaf 15228), (1, leaf 15209)]), (245, branch [(0, leaf 15229), (1, leaf 15210)]), (247, branch [(0, leaf 15228), (1, leaf 15211)]), (249, branch [(0, leaf 15212), (1, leaf 15213)]), (251, branch [(0, leaf 15228), (1, leaf 15209)]), (253, branch [(0, leaf 15229), (1, leaf 15210)]), (255, branch [(0, leaf 15228), (1, leaf 15226), (3, leaf 15200)])],
  branch [(0, leaf 13082), (1, leaf 13083), (2, leaf 13084), (3, leaf 13085), (7, leaf 13086), (15, leaf 13087), (31, leaf 13088), (63, leaf 13089), (127, leaf 13090), (255, leaf 13091)],
  branch [(0, leaf 13092), (1, leaf 13083), (2, leaf 13093), (3, leaf 13085), (7, leaf 13086), (15, leaf 13087), (31, leaf 13088), (63, leaf 13089), (127, leaf 13090), (255, leaf 13091)],
  branch [(0, leaf 13094), (1, leaf 13095), (2, leaf 13096), (3, leaf 13097), (7, leaf 13098), (15, leaf 13099), (31, leaf 13100), (63, leaf 13101), (127, leaf 13090), (255, leaf 13091)],
  branch [(0, leaf 13102), (1, leaf 13103), (2, leaf 13104), (17, leaf 13105), (49, leaf 13106), (177, branch [(0, leaf 15234), (1, leaf 15235)]), (179, leaf 13107), (181, leaf 13108), (183, leaf 13109), (185, leaf 13110), (191, leaf 13111), (241, branch [(0, leaf 15234), (1, leaf 15235)]), (255, leaf 13091)],
  branch [(0, leaf 13112), (1, leaf 13083), (2, leaf 13113), (3, leaf 13085), (7, leaf 13086), (15, leaf 13087), (31, leaf 13088), (63, leaf 13089), (127, leaf 13090), (255, leaf 13091)],
  branch [(0, leaf 13114), (1, leaf 13115), (2, leaf 13116), (3, leaf 13117), (7, leaf 13118), (15, leaf 13119), (31, leaf 13120), (63, leaf 13121), (127, leaf 13090), (255, leaf 13091)],
  branch [(0, leaf 13122), (1, leaf 13095), (2, leaf 13104), (3, leaf 13107), (7, leaf 13109), (15, leaf 13123), (31, leaf 13124), (63, leaf 13111), (127, leaf 13090), (255, leaf 13091)],
  branch [(0, leaf 13082), (1, leaf 13083), (2, leaf 13084), (3, leaf 13085), (7, leaf 13086), (15, leaf 13087), (31, leaf 13088), (63, leaf 13089), (127, leaf 13090), (255, leaf 13091)],
  branch [(0, leaf 13125), (1, leaf 13126), (2, leaf 13127), (17, leaf 13128), (49, leaf 13106), (177, branch [(0, leaf 15236), (1, leaf 15237)]), (179, branch [(0, leaf 15236), (1, leaf 15238)]), (181, leaf 13129), (183, leaf 13130), (185, leaf 13131), (187, leaf 13132), (191, leaf 13133), (241, branch [(0, leaf 15236), (1, leaf 15237)]), (243, branch [(0, leaf 15236), (1, leaf 15238)]), (255, leaf 13134)],
  branch [(0, leaf 13092), (1, leaf 13083), (2, leaf 13093), (3, leaf 13085), (7, leaf 13086), (15, leaf 13087), (31, leaf 13088), (63, leaf 13089), (127, leaf 13090), (255, leaf 13091)],
  branch [(0, leaf 13135), (1, leaf 13136), (17, leaf 13137), (49, leaf 13106), (128, leaf 13138), (177, branch [(0, leaf 15239), (1, leaf 15240)]), (179, leaf 13139), (181, leaf 13140), (183, leaf 13141), (185, leaf 13142), (191, leaf 13143), (241, branch [(0, leaf 15239), (1, leaf 15240)]), (255, leaf 13091)],
  branch [(0, leaf 13144), (1, leaf 13095), (3, leaf 13097), (7, leaf 13098), (15, leaf 13099), (31, leaf 13100), (63, leaf 13101), (127, leaf 13090), (128, leaf 13145), (255, leaf 13091)],
  branch [(0, leaf 13146), (1, leaf 13103), (17, leaf 13105), (49, leaf 13106), (128, leaf 13147), (177, branch [(0, leaf 15234), (1, leaf 15235)]), (179, leaf 13107), (181, leaf 13108), (183, leaf 13109), (185, leaf 13110), (191, leaf 13111), (241, branch [(0, leaf 15234), (1, leaf 15235)]), (255, leaf 13091)],
  branch [(0, leaf 13148), (2, leaf 13149), (3, leaf 13085), (7, leaf 13086), (15, leaf 13087), (31, leaf 13088), (63, leaf 13089), (127, leaf 13090), (128, leaf 13150), (255, leaf 13091)],
  branch [(0, leaf 13151), (128, branch [(0, leaf 15241), (1, leaf 15242), (2, leaf 15243), (3, leaf 15244), (7, leaf 15245), (15, leaf 15246), (31, leaf 15247), (63, leaf 15248), (127, leaf 15249), (255, leaf 15250), (511, leaf 15251)]), (129, branch [(0, leaf 15252), (1, leaf 15253), (3, leaf 15254), (7, leaf 15255)]), (130, leaf 13091), (132, leaf 13134), (136, leaf 13152), (144, branch [(0, leaf 15256), (1, leaf 15257), (3, leaf 15258)]), (145, branch [(0, leaf 15252), (1, leaf 15259), (3, leaf 15258)]), (160, branch [(0, leaf 15260), (1, leaf 15261), (3, leaf 15262)]), (161, branch [(0, leaf 15252), (1, leaf 15253), (3, leaf 15262)]), (176, branch [(0, leaf 15256), (1, leaf 15263), (3, leaf 15264)]), (177, branch [(0, leaf 15252), (1, leaf 15265), (3, leaf 15264)]), (192, branch [(0, leaf 15241), (1, leaf 15242), (2, leaf 15243), (3, leaf 15244), (7, leaf 15245), (15, leaf 15246), (31, leaf 15247), (63, leaf 15248), (127, leaf 15249), (255, leaf 15250), (511, leaf 15251)]), (193, branch [(0, leaf 15252), (1, leaf 15253), (3, leaf 15254), (7, leaf 15255)]), (208, branch [(0, leaf 15256), (1, leaf 15257), (3, leaf 15258)]), (209, branch [(0, leaf 15252), (1, leaf 15259), (3, leaf 15258)]), (224, branch [(0, leaf 15260), (1, leaf 15261), (3, leaf 15262)]), (225, branch [(0, leaf 15252), (1, leaf 15253), (3, leaf 15262)]), (240, branch [(0, leaf 15256), (1, leaf 15263), (3, leaf 15264)]), (241, branch [(0, leaf 15252), (1, leaf 15265), (3, leaf 15264)])],
  branch [(0, leaf 13153), (1, leaf 13154), (2, leaf 13155), (3, leaf 13156), (7, leaf 13157), (15, leaf 13158), (31, leaf 13159), (63, leaf 13160), (127, leaf 13161), (255, leaf 13162)],
  branch [(0, leaf 13163), (1, leaf 13164), (2, leaf 13165), (3, leaf 13166), (7, leaf 13167), (15, leaf 13168), (31, leaf 13169), (63, leaf 13170), (127, leaf 13161), (255, leaf 13162)],
  branch [(0, leaf 13171), (1, leaf 13172), (2, leaf 13173), (3, leaf 13174), (6, leaf 13175), (7, leaf 13176), (14, leaf 13177), (15, leaf 13178), (17, leaf 13179), (19, leaf 13180), (23, leaf 13181), (31, leaf 13182), (49, leaf 13183), (51, leaf 13184), (55, leaf 13185), (63, leaf 13186), (127, leaf 13187), (177, branch [(0, leaf 15266), (1, leaf 15267)]), (179, branch [(0, leaf 15268), (1, leaf 15269)]), (181, branch [(0, leaf 15266), (1, leaf 15270)]), (183, branch [(0, leaf 15271), (1, leaf 15272)]), (241, branch [(0, leaf 15266), (1, leaf 15267)]), (243, branch [(0, leaf 15268), (1, leaf 15269)]), (245, branch [(0, leaf 15266), (1, leaf 15270)]), (247, branch [(0, leaf 15271), (1, leaf 15272)]), (249, leaf 13188), (251, leaf 13189), (255, leaf 13190)],
  branch [(0, leaf 13191), (1, leaf 13192), (2, leaf 13193), (17, leaf 13194), (49, leaf 13195), (177, branch [(0, leaf 15273), (1, leaf 15274)]), (179, leaf 13196), (181, leaf 13197), (183, leaf 13198), (185, leaf 13199), (191, leaf 13200), (241, branch [(0, leaf 15273), (1, leaf 15274)]), (255, leaf 13162)],
  branch [(0, leaf 13201), (1, leaf 13202), (2, leaf 13203), (3, leaf 13204), (6, leaf 13205), (7, leaf 13206), (17, leaf 13207), (19, leaf 13208), (22, leaf 13209), (23, leaf 13210), (31, leaf 13182), (63, leaf 13186), (71, leaf 13211), (81, leaf 13212), (83, leaf 13213), (86, leaf 13214), (87, leaf 13215), (127, leaf 13187), (199, leaf 13216), (209, branch [(0, leaf 15275), (1, leaf 15276), (17, leaf 15277), (81, leaf 15278), (209, leaf 15279), (465, leaf 15280)]), (211, branch [(0, leaf 15281), (1, leaf 15282)]), (213, branch [(0, leaf 15275), (1, leaf 15283)]), (214, leaf 13217), (215, branch [(0, leaf 15284), (1, leaf 15285), (2, leaf 15286)]), (241, branch [(0, leaf 15275), (1, leaf 15267)]), (243, branch [(0, leaf 15281), (1, leaf 15282)]), (245, branch [(0, leaf 15275), (1, leaf 15283)]), (247, branch [(0, leaf 15284), (1, leaf 15285), (2, leaf 15286)]), (249, leaf 13188), (251, leaf 13189), (255, leaf 13190)],
  branch [(0, leaf 13218), (1, leaf 13192), (2, leaf 13193), (17, leaf 13219), (81, leaf 13195), (209, branch [(0, leaf 15273), (1, leaf 15287), (17, leaf 15288), (81, leaf 15289), (209, leaf 15290), (465, leaf 15291)]), (211, leaf 13196), (213, leaf 13197), (215, leaf 13198), (217, leaf 13199), (223, leaf 13220), (241, branch [(0, leaf 15273), (1, leaf 15274)]), (255, leaf 13162)],
  branch [(0, leaf 13221), (1, leaf 13222), (2, leaf 13223), (3, leaf 13224), (6, leaf 13225), (7, leaf 13226), (14, leaf 13177), (15, leaf 13178), (25, leaf 13227), (27, leaf 13228), (31, leaf 13182), (63, leaf 13186), (71, leaf 13229), (127, leaf 13187), (199, leaf 13230), (255, leaf 13190)],
  branch [(0, leaf 13231), (1, leaf 13164), (2, leaf 13193), (3, leaf 13196), (7, leaf 13198), (15, leaf 13232), (31, leaf 13220), (63, leaf 13200), (127, leaf 13161), (255, leaf 13162)],
  branch [(0, leaf 13233), (1, leaf 13234), (16, leaf 13235), (17, leaf 13236), (33, leaf 13237), (48, leaf 13238), (49, leaf 13239), (81, leaf 13240), (97, leaf 13241), (112, leaf 13242), (113, leaf 13243), (145, leaf 13244), (177, branch [(0, leaf 15292), (1, leaf 15274)]), (179, branch [(0, leaf 15292), (1, leaf 15293)]), (181, branch [(0, leaf 15292), (1, leaf 15294)]), (183, branch [(0, leaf 15292), (1, leaf 15295)]), (185, leaf 13199), (187, leaf 13245), (191, leaf 13246), (209, branch [(0, leaf 15296), (1, leaf 15297), (17, leaf 15298), (81, leaf 15299), (209, leaf 15300), (465, leaf 15291)]), (211, branch [(0, leaf 15296), (1, leaf 15293)]), (213, branch [(0, leaf 15296), (1, leaf 15294)]), (215, branch [(0, leaf 15296), (1, leaf 15295)]), (223, leaf 13247), (225, leaf 13248), (240, leaf 13249), (241, branch [(0, leaf 15301), (1, leaf 15274), (16, leaf 15302)]), (243, branch [(0, leaf 15301), (1, leaf 15293), (16, leaf 15302)]), (245, branch [(0, leaf 15301), (1, leaf 15294), (16, leaf 15302)]), (247, branch [(0, leaf 15301), (1, leaf 15295), (16, leaf 15302)]), (255, leaf 13190)],
  branch [(0, leaf 13250), (1, leaf 13251), (16, leaf 13252), (17, leaf 13253), (49, leaf 13195), (177, branch [(0, leaf 15303), (1, leaf 15304)]), (179, leaf 13254), (181, leaf 13255), (183, leaf 13256), (185, branch [(0, leaf 15303), (1, leaf 15305)]), (191, leaf 13257), (209, branch [(0, leaf 15303), (1, leaf 15306), (17, leaf 15307), (81, leaf 15289), (209, leaf 15290), (465, leaf 15308)]), (217, branch [(0, leaf 15303), (1, leaf 15305)]), (223, leaf 13258), (241, branch [(0, leaf 15303), (1, leaf 15304)]), (249, branch [(0, leaf 15303), (1, leaf 15305)]), (255, leaf 13162)],
  branch [(0, leaf 13259), (1, leaf 13260), (17, leaf 13194), (49, leaf 13195), (128, leaf 13261), (177, branch [(0, leaf 15309), (1, leaf 15310)]), (179, leaf 13262), (181, leaf 13263), (183, leaf 13264), (185, leaf 13265), (191, leaf 13266), (241, branch [(0, leaf 15309), (1, leaf 15310)]), (255, leaf 13162)],
  branch [(0, leaf 13267), (1, leaf 13268), (17, leaf 13219), (81, leaf 13195), (128, leaf 13269), (209, branch [(0, leaf 15311), (1, leaf 15312), (17, leaf 15288), (81, leaf 15289), (209, leaf 15290), (465, leaf 15313)]), (211, leaf 13156), (213, leaf 13270), (215, leaf 13157), (217, leaf 13271), (223, leaf 13159), (241, branch [(0, leaf 15311), (1, leaf 15314)]), (255, leaf 13162)],
  branch [(0, leaf 13272), (1, leaf 13164), (3, leaf 13166), (7, leaf 13167), (15, leaf 13168), (31, leaf 13169), (63, leaf 13170), (127, leaf 13161), (128, leaf 13273), (255, leaf 13162)],
  branch [(0, leaf 13214), (1, leaf 13211), (17, leaf 13274), (49, leaf 13275), (81, leaf 13276), (113, leaf 13243), (128, leaf 13217), (129, leaf 13216), (145, leaf 13277), (177, branch [(0, leaf 15315), (1, leaf 15267), (2, leaf 15286)]), (179, branch [(0, leaf 15315), (1, leaf 15269), (2, leaf 15286)]), (181, branch [(0, leaf 15315), (1, leaf 15270), (2, leaf 15286)]), (183, branch [(0, leaf 15315), (1, leaf 15272), (2, leaf 15286)]), (185, leaf 13188), (187, leaf 13189), (191, leaf 13186), (209, branch [(0, leaf 15316), (1, leaf 15317), (2, leaf 15286), (17, leaf 15318), (81, leaf 15319), (209, leaf 15320), (465, leaf 15280)]), (211, branch [(0, leaf 15316), (1, leaf 15269), (2, leaf 15286)]), (213, branch [(0, leaf 15316), (1, leaf 15270), (2, leaf 15286)]), (215, branch [(0, leaf 15316), (1, leaf 15272), (2, leaf 15286)]), (223, leaf 13182), (241, branch [(0, leaf 15321), (1, leaf 15267), (16, leaf 15322)]), (243, branch [(0, leaf 15323), (1, leaf 15269), (16, leaf 15322)]), (245, branch [(0, leaf 15321), (1, leaf 15270), (16, leaf 15322)]), (247, branch [(0, leaf 15324), (1, leaf 15272), (16, leaf 15322)]), (255, leaf 13190)],
  branch [(0, leaf 13242), (1, leaf 13192), (17, leaf 13278), (49, leaf 13195), (128, leaf 13249), (177, branch [(0, leaf 15273), (1, leaf 15274)]), (179, leaf 13196), (181, leaf 13197), (183, leaf 13198), (185, leaf 13199), (191, leaf 13200), (209, branch [(0, leaf 15273), (1, leaf 15287), (17, leaf 15307), (81, leaf 15289), (209, leaf 15290), (465, leaf 15291)]), (223, leaf 13220), (241, branch [(0, leaf 15273), (1, leaf 15274)]), (255, leaf 13162)],
  branch [(0, leaf 13243), (128, branch [(0, leaf 15325), (1, leaf 15326), (2, leaf 15327), (3, leaf 15328), (7, leaf 15329), (15, leaf 15330), (31, leaf 15331), (63, leaf 15332), (127, leaf 15333), (255, leaf 15334), (511, leaf 15335)]), (129, branch [(0, leaf 15336), (1, leaf 15337), (3, leaf 15338), (7, leaf 15339)]), (130, leaf 13162), (132, leaf 13279), (136, leaf 13190), (144, branch [(0, leaf 15340), (1, leaf 15341), (3, leaf 15342)]), (145, branch [(0, leaf 15336), (1, leaf 15343), (3, leaf 15342)]), (160, branch [(0, leaf 15344), (1, leaf 15345), (3, leaf 15346)]), (161, branch [(0, leaf 15336), (1, leaf 15337), (3, leaf 15346)]), (176, branch [(0, leaf 15340), (1, leaf 15347), (3, leaf 15348)]), (177, branch [(0, leaf 15336), (1, leaf 15349), (3, leaf 15348)]), (192, branch [(0, leaf 15325), (1, leaf 15326), (2, leaf 15327), (3, leaf 15328), (7, leaf 15329), (15, leaf 15330), (31, leaf 15331), (63, leaf 15332), (127, leaf 15333), (255, leaf 15334), (511, leaf 15335)]), (193, branch [(0, leaf 15336), (1, leaf 15337), (3, leaf 15338), (7, leaf 15339)]), (208, branch [(0, leaf 15340), (1, leaf 15341), (3, leaf 15342)]), (209, branch [(0, leaf 15336), (1, leaf 15350), (17, leaf 15307), (81, leaf 15289), (209, leaf 15290), (465, leaf 15351)]), (224, branch [(0, leaf 15344), (1, leaf 15345), (3, leaf 15346)]), (225, branch [(0, leaf 15336), (1, leaf 15337), (3, leaf 15346)]), (240, branch [(0, leaf 15340), (1, leaf 15347), (3, leaf 15348)]), (241, branch [(0, leaf 15336), (1, leaf 15349), (3, leaf 15348)])],
  branch [(0, leaf 13280), (1, leaf 13281), (2, leaf 13282), (17, leaf 13283), (49, leaf 13284), (113, branch [(0, leaf 15352), (1, leaf 15353)]), (115, branch [(0, leaf 15352), (1, leaf 15354)]), (117, leaf 13285), (119, leaf 13286), (121, leaf 13287), (123, leaf 13288), (127, leaf 13289), (241, branch [(0, leaf 15352), (1, leaf 15353)]), (243, branch [(0, leaf 15352), (1, leaf 15354)]), (255, leaf 13290)],
  branch [(0, leaf 13291), (1, leaf 13292), (16, leaf 13293), (17, leaf 13294), (33, leaf 13295), (48, leaf 13296), (49, leaf 13297), (81, leaf 13298), (97, leaf 13299), (112, leaf 13300), (113, branch [(0, leaf 15355), (1, leaf 15356)]), (115, branch [(0, leaf 15355), (1, leaf 15357)]), (117, branch [(0, leaf 15355), (1, leaf 15358)]), (119, branch [(0, leaf 15355), (1, leaf 15359)]), (121, leaf 13301), (123, leaf 13302), (127, leaf 13303), (177, branch [(0, leaf 15360), (1, leaf 15356)]), (179, branch [(0, leaf 15360), (1, leaf 15357)]), (181, branch [(0, leaf 15360), (1, leaf 15358)]), (183, branch [(0, leaf 15360), (1, leaf 15359)]), (191, leaf 13304), (209, leaf 13305), (225, leaf 13306), (240, leaf 13307), (241, branch [(0, leaf 15361), (1, leaf 15356), (16, leaf 15362)]), (243, branch [(0, leaf 15361), (1, leaf 15357), (16, leaf 15362)]), (245, branch [(0, leaf 15361), (1, leaf 15358), (16, leaf 15362)]), (247, branch [(0, leaf 15361), (1, leaf 15359), (16, leaf 15362)]), (255, leaf 13308)],
  branch [(0, leaf 13309), (1, leaf 13310), (16, leaf 13311), (17, leaf 13283), (49, leaf 13312), (113, branch [(0, leaf 15363), (1, leaf 15356)]), (115, branch [(0, leaf 15363), (1, leaf 15357)]), (117, leaf 13313), (119, leaf 13314), (121, leaf 13301), (123, leaf 13302), (127, leaf 13289), (177, branch [(0, leaf 15363), (1, leaf 15356)]), (179, branch [(0, leaf 15363), (1, leaf 15357)]), (191, leaf 13315), (241, branch [(0, leaf 15363), (1, leaf 15356)]), (243, branch [(0, leaf 15363), (1, leaf 15357)]), (255, leaf 13316)],
  branch [(0, leaf 13300), (1, leaf 13310), (17, leaf 13283), (49, leaf 13312), (113, branch [(0, leaf 15363), (1, leaf 15356)]), (115, branch [(0, leaf 15363), (1, leaf 15357)]), (117, leaf 13313), (119, leaf 13314), (121, leaf 13301), (123, leaf 13302), (127, leaf 13289), (128, leaf 13307), (177, branch [(0, leaf 15363), (1, leaf 15356)]), (179, branch [(0, leaf 15363), (1, leaf 15357)]), (191, leaf 13317), (241, branch [(0, leaf 15363), (1, leaf 15356)]), (243, branch [(0, leaf 15363), (1, leaf 15357)]), (255, leaf 13316)],
  branch [(0, leaf 13318), (1, leaf 13281), (17, leaf 13284), (81, leaf 13319), (113, branch [(0, leaf 15352), (1, leaf 15353)]), (115, branch [(0, leaf 15352), (1, leaf 15354)]), (117, leaf 13285), (119, leaf 13286), (121, leaf 13287), (123, leaf 13288), (127, leaf 13289), (128, leaf 13320), (209, branch [(0, leaf 15352), (1, leaf 15364), (17, leaf 15365), (81, leaf 15366), (209, leaf 15367), (465, leaf 15368)]), (211, branch [(0, leaf 15352), (1, leaf 15354)]), (223, leaf 13321), (241, branch [(0, leaf 15352), (1, leaf 15353)]), (243, branch [(0, leaf 15352), (1, leaf 15354)]), (255, leaf 13290)],
  branch [(0, leaf 13322), (1, leaf 13323), (3, leaf 13324), (4, leaf 13325), (7, leaf 13326), (15, leaf 13327), (31, leaf 13328), (63, leaf 13329), (127, leaf 13330), (255, leaf 13331)],
  branch [(0, leaf 13332), (1, leaf 13333), (2, leaf 13334), (3, leaf 13335), (7, leaf 13336), (15, leaf 13337), (31, leaf 13338), (63, leaf 13339), (127, leaf 13340), (255, leaf 13341)],
  branch [(0, leaf 13171), (1, leaf 13342), (2, leaf 13343), (17, leaf 13344), (49, leaf 13345), (177, branch [(0, leaf 15369), (1, leaf 15370)]), (179, leaf 13346), (181, leaf 13347), (183, leaf 13348), (185, leaf 13349), (191, leaf 13350), (241, branch [(0, leaf 15369), (1, leaf 15370)]), (255, leaf 13351)],
  branch [(0, leaf 13352), (1, leaf 13353), (17, leaf 13344), (49, leaf 13345), (128, leaf 13354), (177, branch [(0, leaf 15371), (1, leaf 15372)]), (179, leaf 13355), (181, leaf 13356), (183, leaf 13357), (185, leaf 13358), (191, leaf 13359), (241, branch [(0, leaf 15371), (1, leaf 15372)]), (255, leaf 13360)],
  branch [(0, leaf 13361), (64, leaf 13362), (128, leaf 13363), (192, branch [(0, leaf 15373), (1, leaf 15374), (2, leaf 15375), (3, leaf 15376)]), (193, branch [(0, leaf 15377), (1, leaf 15378), (3, leaf 15379)]), (194, leaf 13364), (195, leaf 13365), (196, leaf 13366), (197, leaf 13367), (198, leaf 13368), (199, leaf 13369), (200, leaf 13370), (201, leaf 13371), (207, leaf 13372), (208, branch [(0, leaf 15380), (1, leaf 15381), (3, leaf 15376)]), (209, branch [(0, leaf 15377), (1, leaf 15382), (17, leaf 15383), (81, leaf 15384), (209, leaf 15385), (465, leaf 15386)]), (223, leaf 13331), (224, branch [(0, leaf 15387), (1, leaf 15388), (3, leaf 15376)]), (225, branch [(0, leaf 15377), (1, leaf 15378), (3, leaf 15379)]), (240, branch [(0, leaf 15380), (1, leaf 15389)]), (241, branch [(0, leaf 15377), (1, leaf 15390)])],
  branch [(0, leaf 13373), (1, leaf 13333), (3, leaf 13374), (7, leaf 13375), (15, leaf 13376), (31, leaf 13377), (63, leaf 13339), (64, leaf 13378), (66, leaf 13334), (127, leaf 13340), (255, leaf 13341)],
  branch [(0, leaf 13379), (1, leaf 13342), (17, leaf 13380), (49, leaf 13345), (64, leaf 13381), (66, leaf 13343), (177, branch [(0, leaf 15369), (1, leaf 15370)]), (179, leaf 13382), (181, leaf 13383), (183, leaf 13384), (185, leaf 13385), (191, leaf 13350), (209, branch [(0, leaf 15369), (1, leaf 15391), (17, leaf 15392), (81, leaf 15384), (209, leaf 15385), (465, leaf 15393)]), (223, leaf 13386), (241, branch [(0, leaf 15369), (1, leaf 15370)]), (255, leaf 13351)],
  branch [(0, leaf 13387), (1, leaf 13345), (128, branch [(0, leaf 15394), (1, leaf 15374), (2, leaf 15375), (3, leaf 15395), (7, leaf 15396), (15, leaf 15397), (31, leaf 15398), (63, leaf 15399), (127, leaf 15400), (255, leaf 15401), (511, leaf 15402)]), (129, branch [(0, leaf 15377), (1, leaf 15378), (3, leaf 15403), (7, leaf 15404)]), (130, leaf 13388), (131, leaf 13389), (132, leaf 13390), (133, leaf 13391), (136, leaf 13392), (137, leaf 13393), (144, branch [(0, leaf 15380), (1, leaf 15381), (3, leaf 15405)]), (145, branch [(0, leaf 15377), (1, leaf 15406), (3, leaf 15405)]), (160, branch [(0, leaf 15387), (1, leaf 15388), (3, leaf 15407)]), (161, branch [(0, leaf 15377), (1, leaf 15378), (3, leaf 15407)]), (176, branch [(0, leaf 15380), (1, leaf 15408), (3, leaf 15409)]), (177, branch [(0, leaf 15377), (1, leaf 15410), (3, leaf 15409)]), (192, branch [(0, leaf 15411), (1, leaf 15374), (3, leaf 15395), (7, leaf 15396), (15, leaf 15397), (31, leaf 15398), (63, leaf 15399), (64, leaf 15412), (127, leaf 15400), (192, leaf 15413), (255, leaf 15401), (511, leaf 15402)]), (193, branch [(0, leaf 15377), (1, leaf 15378), (3, leaf 15403), (7, leaf 15404)]), (208, branch [(0, leaf 15380), (1, leaf 15381), (3, leaf 15405)]), (209, branch [(0, leaf 15377), (1, leaf 15382), (17, leaf 15392), (81, leaf 15384), (209, leaf 15385), (465, leaf 15414)]), (224, branch [(0, leaf 15387), (1, leaf 15388), (3, leaf 15407)]), (225, branch [(0, leaf 15377), (1, leaf 15378), (3, leaf 15407)]), (240, branch [(0, leaf 15380), (1, leaf 15408), (3, leaf 15409)]), (241, branch [(0, leaf 15377), (1, leaf 15410), (3, leaf 15409)])],
  branch [(0, leaf 13394), (1, leaf 13395), (16, leaf 13396), (17, leaf 13397), (33, leaf 13398), (48, leaf 13399), (49, leaf 13400), (81, leaf 13401), (97, leaf 13402), (112, leaf 13259), (113, branch [(0, leaf 15415), (1, leaf 15310)]), (115, branch [(0, leaf 15415), (1, leaf 15416)]), (117, branch [(0, leaf 15415), (1, leaf 15417)]), (119, branch [(0, leaf 15415), (1, leaf 15418)]), (121, leaf 13265), (123, leaf 13403), (127, leaf 13404), (177, branch [(0, leaf 15419), (1, leaf 15310)]), (179, branch [(0, leaf 15419), (1, leaf 15416)]), (181, branch [(0, leaf 15419), (1, leaf 15417)]), (183, branch [(0, leaf 15419), (1, leaf 15418)]), (191, leaf 13186), (209, leaf 13405), (225, leaf 13406), (240, leaf 13407), (241, branch [(0, leaf 15420), (1, leaf 15310), (16, leaf 15421)]), (243, branch [(0, leaf 15420), (1, leaf 15416), (16, leaf 15421)]), (245, branch [(0, leaf 15420), (1, leaf 15417), (16, leaf 15421)]), (247, branch [(0, leaf 15420), (1, leaf 15418), (16, leaf 15421)]), (255, leaf 13408)],
  branch [(0, leaf 13409), (1, leaf 13260), (16, leaf 13410), (17, leaf 13194), (49, leaf 13411), (113, branch [(0, leaf 15309), (1, leaf 15310)]), (115, leaf 13262), (117, leaf 13263), (119, leaf 13264), (121, leaf 13265), (127, leaf 13412), (177, branch [(0, leaf 15309), (1, leaf 15310)]), (191, leaf 13200), (241, branch [(0, leaf 15309), (1, leaf 15310)]), (255, leaf 13413)],
  branch [(0, leaf 13259), (1, leaf 13260), (17, leaf 13194), (49, leaf 13411), (113, branch [(0, leaf 15309), (1, leaf 15310)]), (115, leaf 13262), (117, leaf 13263), (119, leaf 13264), (121, leaf 13265), (127, leaf 13414), (128, leaf 13407), (177, branch [(0, leaf 15309), (1, leaf 15310)]), (191, leaf 13266), (241, branch [(0, leaf 15309), (1, leaf 15310)]), (255, leaf 13413)],
  branch [(0, leaf 13415), (1, leaf 13416), (17, leaf 13417), (49, leaf 13418), (64, leaf 13419), (66, leaf 13420), (113, branch [(0, leaf 15422), (1, leaf 15423)]), (115, leaf 13421), (117, leaf 13422), (119, leaf 13423), (121, leaf 13424), (127, leaf 13425), (177, branch [(0, leaf 15422), (1, leaf 15423)]), (191, leaf 13426), (241, branch [(0, leaf 15422), (1, leaf 15423)]), (255, leaf 13427)],
  branch [(0, leaf 13428), (1, leaf 13429), (2, leaf 13430), (3, leaf 13431), (7, leaf 13432), (15, leaf 13433), (31, leaf 13434), (63, leaf 13435), (127, leaf 13436), (255, leaf 13437)],
  branch [(0, leaf 13438), (1, leaf 10867), (2, leaf 13439), (3, leaf 10869), (5, leaf 10870), (6, leaf 13440), (7, leaf 13441), (11, leaf 13442), (13, leaf 13443), (14, leaf 13444), (15, leaf 13445), (31, leaf 13446), (39, leaf 13447), (63, leaf 13448), (127, leaf 13449), (167, leaf 13450), (255, leaf 13451)],
  branch [(0, leaf 13452), (1, leaf 13453), (2, leaf 13454), (3, leaf 13455), (7, leaf 13456), (15, leaf 13457), (31, leaf 13458)],
  branch [(0, leaf 13459), (1, leaf 13460), (2, leaf 13461), (3, leaf 13462), (5, leaf 13463), (6, leaf 13464), (7, leaf 13465), (11, leaf 13442), (13, leaf 13443), (14, leaf 13444), (15, leaf 13466), (31, leaf 13467), (39, leaf 13468), (63, leaf 13469), (127, leaf 13470), (255, leaf 13471)],
  branch [(0, leaf 13472), (1, leaf 13453), (2, leaf 13430), (3, leaf 13455), (7, leaf 13456), (15, leaf 13473), (31, leaf 13474)],
  branch [(0, leaf 13475), (1, leaf 13476), (2, leaf 13477), (3, leaf 13478), (5, leaf 13479), (6, leaf 13480), (7, leaf 13481), (11, leaf 13482), (13, leaf 13483), (14, leaf 13484), (15, leaf 13473), (23, leaf 13485), (31, leaf 13486), (55, leaf 13487), (63, leaf 13488), (119, leaf 13489), (127, leaf 13470), (247, leaf 13490), (255, leaf 13471)],
  branch [(0, leaf 13491), (1, leaf 13453), (2, leaf 13492), (3, leaf 13455), (7, leaf 13456), (15, leaf 13493)],
  branch [(0, leaf 13494), (1, leaf 13495), (2, leaf 13496), (3, leaf 13497), (5, leaf 13498), (6, leaf 13499), (7, leaf 10903), (15, leaf 13500), (31, leaf 13501), (35, leaf 13502), (37, leaf 13503), (38, leaf 13504), (39, leaf 13505), (63, leaf 13506), (99, leaf 13507), (101, leaf 13508), (102, leaf 13509), (103, leaf 13510), (127, leaf 13470), (227, leaf 13511), (229, leaf 13512), (230, leaf 13513), (231, leaf 13514), (255, leaf 13471)],
  branch [(0, leaf 13475), (1, leaf 13476), (2, leaf 13477), (3, leaf 13515), (5, leaf 13516), (6, leaf 13517), (7, leaf 13485), (15, leaf 13473), (31, leaf 13486), (35, leaf 13518), (37, leaf 13519), (38, leaf 13520), (39, leaf 13487), (63, leaf 13488), (99, leaf 13521), (101, leaf 13522), (102, leaf 13523), (103, leaf 13489), (127, leaf 13470), (227, leaf 13524), (229, leaf 13525), (230, leaf 13526), (231, leaf 13490), (255, leaf 13471)],
  branch [(0, leaf 13527), (1, leaf 13528), (2, leaf 13529), (3, leaf 13530), (7, leaf 13531), (15, leaf 13532), (31, leaf 13533), (63, leaf 13534), (127, leaf 13436), (255, leaf 13437)],
  branch [(0, leaf 13491), (1, leaf 13453), (2, leaf 13492), (3, leaf 13455), (7, leaf 13456), (15, leaf 13473), (31, leaf 13474)],
  branch [(0, leaf 13527), (1, leaf 13535), (2, leaf 13536), (3, leaf 13537), (6, leaf 13538), (7, leaf 13539), (14, leaf 13540), (15, leaf 13541), (17, leaf 13542), (19, leaf 13543), (23, leaf 10844), (31, leaf 13544), (49, leaf 13545), (51, leaf 13546), (55, leaf 13547), (63, leaf 13548), (113, leaf 13508), (115, leaf 13549), (119, leaf 13550), (127, leaf 13449), (241, leaf 13551), (243, leaf 13552), (247, leaf 13553), (255, leaf 13451)],
  branch [(0, leaf 13491), (1, leaf 13554), (2, leaf 13555), (3, leaf 13556), (5, leaf 13557), (6, leaf 13558), (7, leaf 13559), (11, leaf 13482), (13, leaf 13483), (14, leaf 13560), (15, leaf 13473), (23, leaf 13561), (31, leaf 13486), (55, leaf 13562), (63, leaf 13488), (119, leaf 13489), (127, leaf 13470), (247, leaf 13563), (255, leaf 13471)],
  branch [(0, leaf 13564), (1, leaf 13453), (2, leaf 13529), (3, leaf 13455), (7, leaf 13456), (15, leaf 13457), (31, leaf 13458)],
  branch [(0, leaf 13565), (1, leaf 13566), (2, leaf 13454), (3, leaf 13567), (7, leaf 13568), (15, leaf 13569), (31, leaf 13570)],
  branch [(0, leaf 13571), (1, leaf 13429), (2, leaf 13430), (3, leaf 13431), (7, leaf 13572), (15, leaf 13573), (31, leaf 13474)],
  branch [(0, leaf 13574), (1, leaf 13575), (2, leaf 13576), (3, leaf 13462), (5, leaf 13463), (6, leaf 13464), (7, leaf 13577), (11, leaf 13442), (13, leaf 13443), (14, leaf 13444), (15, leaf 13445), (31, leaf 13446), (63, leaf 13448), (127, leaf 13449), (135, leaf 13578), (255, leaf 13451)],
  branch [(0, leaf 13579), (1, leaf 13528), (2, leaf 13492), (3, leaf 13580), (7, leaf 13581), (15, leaf 13582), (31, leaf 13570)],
  branch [(0, leaf 13583), (1, leaf 13453), (2, leaf 13584), (3, leaf 13455), (7, leaf 13456), (15, leaf 13493)],
  branch [(0, leaf 13459), (1, leaf 13460), (2, leaf 13461), (3, leaf 13585), (5, leaf 13586), (6, leaf 13587), (7, leaf 13588), (15, leaf 13466), (31, leaf 13467), (38, leaf 13589), (59, leaf 13442), (61, leaf 13443), (63, leaf 13469), (102, leaf 13590), (127, leaf 13470), (230, leaf 13526), (255, leaf 13471)],
  branch [(0, leaf 13591), (1, leaf 13528), (2, leaf 13492), (3, leaf 13431), (7, leaf 13581), (15, leaf 13500), (31, leaf 13474)],
  branch [(0, leaf 13472), (1, leaf 13453), (2, leaf 13430), (3, leaf 13455), (7, leaf 13456), (15, leaf 13473), (31, leaf 13474)],
  branch [(0, leaf 13494), (1, leaf 13498), (2, leaf 13496), (3, leaf 13497), (6, leaf 13499), (7, leaf 10903), (15, leaf 13582), (31, leaf 13592), (33, leaf 13503), (35, leaf 13502), (38, leaf 13504), (39, leaf 13505), (63, leaf 13593), (97, leaf 13508), (99, leaf 13507), (102, leaf 13509), (103, leaf 13510), (127, leaf 13449), (225, leaf 13551), (227, leaf 13594), (230, leaf 13513), (231, leaf 13595), (255, leaf 13451)],
  branch [(0, leaf 13475), (1, leaf 13476), (2, leaf 13477), (3, leaf 13515), (5, leaf 13516), (6, leaf 13517), (7, leaf 13485), (15, leaf 13473), (31, leaf 13486), (35, leaf 13518), (37, leaf 13519), (38, leaf 13520), (39, leaf 13487), (63, leaf 13488), (99, leaf 13521), (101, leaf 13522), (102, leaf 13523), (103, leaf 13489), (127, leaf 13470), (227, leaf 13524), (229, leaf 13525), (230, leaf 13526), (231, leaf 13490), (255, leaf 13471)],
  branch [(0, leaf 13527), (1, leaf 13528), (2, leaf 13529), (3, leaf 13530), (7, leaf 13531), (15, leaf 13541), (31, leaf 13570)],
  branch [(0, leaf 13491), (1, leaf 13453), (2, leaf 13492), (3, leaf 13455), (7, leaf 13456), (15, leaf 13493)],
  branch [(0, leaf 13596), (1, leaf 13597), (3, leaf 13580), (7, leaf 13598), (15, leaf 13599), (31, leaf 13570), (128, leaf 13600)],
  branch [(0, leaf 13601), (1, leaf 13429), (3, leaf 13431), (7, leaf 13602), (15, leaf 13573), (31, leaf 13474), (128, leaf 13603)],
  branch [(0, leaf 13590), (1, leaf 13604), (3, leaf 13507), (7, leaf 13605), (23, leaf 13606), (55, leaf 13607), (119, leaf 13608), (128, leaf 13609), (145, leaf 13610), (147, leaf 13594), (151, leaf 13611), (183, leaf 13612), (247, branch [(0, leaf 15424), (1, leaf 15425), (2, leaf 15426)]), (255, leaf 13451)],
  branch [(0, leaf 13509), (1, leaf 13528), (3, leaf 13581), (11, leaf 13613), (15, leaf 13582), (31, leaf 13570), (128, leaf 13614)],
  branch [(0, leaf 13522), (2, leaf 13615), (6, leaf 13616), (14, leaf 13617), (15, leaf 13493), (128, leaf 13618)],
  branch [(0, leaf 13608), (128, branch [(0, leaf 15427), (1, leaf 15428), (3, leaf 15429), (7, leaf 15430), (15, leaf 15431)]), (129, branch [(0, leaf 15432), (1, leaf 15433), (3, leaf 15434), (7, leaf 15435), (15, leaf 15436)]), (130, branch [(0, leaf 15437), (1, leaf 15438), (3, leaf 15439), (7, leaf 15440), (15, leaf 15441)]), (131, branch [(0, leaf 15442), (1, leaf 15433), (3, leaf 15443), (7, leaf 15444), (15, leaf 15436)]), (132, branch [(0, leaf 15445), (1, leaf 15446), (3, leaf 15447), (7, leaf 15448), (15, leaf 15449)]), (133, branch [(0, leaf 15432), (1, leaf 15450), (3, leaf 15434), (7, leaf 15435), (15, leaf 15436)]), (134, branch [(0, leaf 15451), (1, leaf 15438), (3, leaf 15439), (7, leaf 15440), (15, leaf 15441)]), (135, branch [(0, leaf 15452), (1, leaf 15450), (3, leaf 15443), (7, leaf 15453), (15, leaf 15436)]), (136, leaf 13451), (144, branch [(0, leaf 15454), (1, leaf 15455)]), (145, leaf 13437), (146, branch [(0, leaf 15437), (1, leaf 15456)]), (148, branch [(0, leaf 15445), (1, leaf 15457)]), (150, branch [(0, leaf 15451), (1, leaf 15456)]), (160, branch [(0, leaf 15458), (1, leaf 15459), (3, leaf 15460)]), (161, branch [(0, leaf 15432), (1, leaf 15433), (3, leaf 15461)]), (162, leaf 13619), (164, leaf 13620), (176, branch [(0, leaf 15454), (1, leaf 15462)]), (192, branch [(0, leaf 15463), (1, leaf 15464), (3, leaf 15465)]), (193, branch [(0, leaf 15432), (1, leaf 15433), (3, leaf 15466)]), (194, leaf 13621), (196, leaf 13622), (208, branch [(0, leaf 15454), (1, leaf 15467)]), (224, branch [(0, leaf 15458), (1, leaf 15459), (3, leaf 15468)]), (225, branch [(0, leaf 15432), (1, leaf 15433), (3, leaf 15461)]), (240, branch [(0, leaf 15454), (1, leaf 15462)])],
  branch [(0, leaf 13623), (1, leaf 13624), (2, leaf 13625), (3, leaf 13626), (7, leaf 13627), (15, leaf 13628), (31, leaf 13629), (63, leaf 13630), (127, leaf 13631), (255, leaf 13632)],
  branch [(0, leaf 13633), (1, leaf 13634), (2, leaf 13635), (3, leaf 13636), (7, leaf 13637), (15, leaf 13638), (31, leaf 13639)],
  branch [(0, leaf 11054), (1, leaf 13640), (2, leaf 13641), (3, leaf 13642), (7, leaf 13643), (15, leaf 13644), (31, leaf 13645)],
  branch [(0, leaf 13646), (1, leaf 13647), (2, leaf 13648), (3, leaf 13649), (7, leaf 13650), (15, leaf 13651), (31, leaf 13652)],
  branch [(0, leaf 13653), (1, leaf 13634), (2, leaf 13635), (3, leaf 13654), (7, leaf 13655), (15, leaf 13656), (31, leaf 13657), (63, leaf 13658), (127, leaf 13659), (255, leaf 13660)],
  branch [(0, leaf 13661), (1, leaf 13662), (2, leaf 13663), (3, leaf 13626), (7, leaf 13664), (15, leaf 13665), (31, leaf 13666)],
  branch [(0, leaf 13667), (1, leaf 13668), (2, leaf 13641), (3, leaf 13669), (7, leaf 13670), (15, leaf 13671), (31, leaf 13672)],
  branch [(0, leaf 13673), (1, leaf 13647), (2, leaf 13674), (3, leaf 13675), (7, leaf 13676), (15, leaf 13677), (31, leaf 13672)],
  branch [(0, leaf 13678), (1, leaf 13662), (2, leaf 13663), (3, leaf 13679), (7, leaf 13680), (15, leaf 13681), (31, leaf 13682), (63, leaf 13683), (127, leaf 13684), (255, leaf 13685)],
  branch [(0, leaf 13686), (1, leaf 13647), (2, leaf 13687), (3, leaf 13675), (7, leaf 13676), (15, leaf 13688)],
  branch [(0, leaf 13689), (1, leaf 13690), (2, leaf 13641), (3, leaf 13642), (7, leaf 13643), (15, leaf 13644), (31, leaf 13691)],
  branch [(0, leaf 13692), (1, leaf 13647), (2, leaf 13693), (3, leaf 13649), (7, leaf 13694)],
  branch [(0, leaf 13695), (1, leaf 13696), (2, leaf 13697), (3, leaf 13675), (7, leaf 13698)],
  branch [(0, leaf 13699), (1, leaf 13700), (2, leaf 13641), (3, leaf 13669), (7, leaf 13670), (15, leaf 13671), (31, leaf 13701), (63, leaf 13702), (127, leaf 13659), (255, leaf 13660)],
  branch [(0, leaf 13686), (1, leaf 13647), (2, leaf 13687), (3, leaf 13675), (7, leaf 13676), (15, leaf 13677), (31, leaf 13703), (63, leaf 13704), (127, leaf 13659), (255, leaf 13660)],
  branch [(0, leaf 13695), (1, leaf 13696), (2, leaf 13697), (3, leaf 13675), (7, leaf 13676), (15, leaf 13677), (31, leaf 13672)],
  branch [(0, leaf 13689), (1, leaf 13705), (2, leaf 13641), (3, leaf 13642), (7, leaf 13643), (15, leaf 13644), (31, leaf 13706), (63, leaf 13707), (127, leaf 13684), (255, leaf 13685)],
  branch [(0, leaf 13692), (1, leaf 13647), (2, leaf 13693), (3, leaf 13649), (7, leaf 13708), (15, leaf 13709)],
  branch [(0, leaf 13695), (1, leaf 13696), (2, leaf 13697), (3, leaf 13675), (7, leaf 13676), (15, leaf 13688)],
  branch [(0, leaf 13710), (1, leaf 13711), (2, leaf 13712), (3, leaf 13713), (7, leaf 13714), (15, leaf 13715), (31, leaf 13645)],
  branch [(0, leaf 13716), (1, leaf 13624), (2, leaf 13625), (3, leaf 13717), (7, leaf 13718), (15, leaf 13719), (31, leaf 13672)],
  branch [(0, leaf 13720), (1, leaf 13634), (2, leaf 13635), (3, leaf 13636), (7, leaf 13637), (15, leaf 13638), (31, leaf 13639)],
  branch [(0, leaf 13721), (1, leaf 13662), (2, leaf 13663), (3, leaf 13679), (7, leaf 13680), (15, leaf 13681), (31, leaf 13691)],
  branch [(0, leaf 13722), (1, leaf 13723), (2, leaf 13641), (3, leaf 13642), (7, leaf 13643), (15, leaf 13644), (31, leaf 13645)],
  branch [(0, leaf 13724), (1, leaf 13647), (2, leaf 13725), (3, leaf 13675), (7, leaf 13698)],
  branch [(0, leaf 13653), (1, leaf 13634), (2, leaf 13635), (3, leaf 13654), (7, leaf 13655), (15, leaf 13656), (31, leaf 13657), (63, leaf 13658), (127, leaf 13659), (255, leaf 13660)],
  branch [(0, leaf 13667), (1, leaf 13668), (2, leaf 13641), (3, leaf 13669), (7, leaf 13670), (15, leaf 13671), (31, leaf 13672)],
  branch [(0, leaf 13673), (1, leaf 13647), (2, leaf 13674), (3, leaf 13675), (7, leaf 13676), (15, leaf 13677), (31, leaf 13672)],
  branch [(0, leaf 13678), (1, leaf 13662), (2, leaf 13663), (3, leaf 13679), (7, leaf 13680), (15, leaf 13681), (31, leaf 13682), (63, leaf 13683), (127, leaf 13684), (255, leaf 13685)],
  branch [(0, leaf 13699), (1, leaf 13700), (2, leaf 13641), (3, leaf 13642), (7, leaf 13643), (15, leaf 13644), (31, leaf 13639)],
  branch [(0, leaf 13686), (1, leaf 13647), (2, leaf 13687), (3, leaf 13675), (7, leaf 13676), (15, leaf 13688)],
  branch [(0, leaf 13695), (1, leaf 13696), (2, leaf 13697), (3, leaf 13675), (7, leaf 13698)],
  branch [(0, leaf 13726), (1, leaf 13727), (3, leaf 13728), (7, leaf 13729), (15, leaf 13730), (31, leaf 13645), (128, leaf 13731)],
  branch [(0, leaf 13732), (1, leaf 13624), (3, leaf 13717), (7, leaf 13718), (15, leaf 13719), (31, leaf 13672), (128, leaf 13733)],
  branch [(0, leaf 13734), (1, leaf 13634), (3, leaf 13636), (7, leaf 13637), (15, leaf 13638), (31, leaf 13639), (128, leaf 13735)],
  branch [(0, leaf 13736), (1, leaf 13737), (5, leaf 13738), (7, leaf 13643), (15, leaf 13644), (31, leaf 13645), (128, leaf 13739)],
  branch [(0, leaf 13740), (2, leaf 13741), (3, leaf 13675), (7, leaf 13698), (128, leaf 13742)],
  branch [(0, leaf 13743), (128, branch [(0, leaf 15469), (1, leaf 15470), (3, leaf 15471), (7, leaf 15472)]), (129, branch [(0, leaf 15473), (1, leaf 15474), (3, leaf 15475), (7, leaf 15476)]), (130, leaf 13685), (132, leaf 13744), (136, leaf 13745), (144, branch [(0, leaf 14759), (1, leaf 15477)]), (145, leaf 13632), (160, branch [(0, leaf 15478), (1, leaf 15479), (3, leaf 15480)]), (161, branch [(0, leaf 15473), (1, leaf 15474), (3, leaf 15480)]), (176, branch [(0, leaf 14759), (1, leaf 15481)]), (192, branch [(0, leaf 15482), (1, leaf 15483), (3, leaf 15484)]), (193, branch [(0, leaf 15473), (1, leaf 15474), (3, leaf 15484)]), (208, branch [(0, leaf 14759), (1, leaf 15485)]), (224, branch [(0, leaf 15478), (1, leaf 15479), (3, leaf 15480)]), (225, branch [(0, leaf 15473), (1, leaf 15474), (3, leaf 15480)]), (240, branch [(0, leaf 14759), (1, leaf 15481)])],
  branch [(0, leaf 13746), (1, leaf 13747), (2, leaf 13748), (3, leaf 13749), (5, leaf 13750), (6, leaf 13751), (7, leaf 13752), (11, leaf 13753), (13, leaf 13754), (14, leaf 13755), (15, leaf 13756), (23, leaf 13757), (31, leaf 13758), (55, leaf 13759), (63, leaf 13760), (119, leaf 13761), (127, leaf 13762), (247, leaf 13763), (255, branch [(0, leaf 15486), (1, leaf 15487)])]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 5 8 (catalog8 i) (roots.getD (i - 2432) (leaf 0))

private theorem checked2432_2436 (i : Nat) (hl : 2432 ≤ i) (hh : i < 2436) :
    checkRoot i = true :=
  checkBlock_sound (start := 2432) (count := 4) (by decide +kernel) i hl hh
private theorem checked2436_2440 (i : Nat) (hl : 2436 ≤ i) (hh : i < 2440) :
    checkRoot i = true :=
  checkBlock_sound (start := 2436) (count := 4) (by decide +kernel) i hl hh
private theorem checked2432_2440 (i : Nat) (hl : 2432 ≤ i) (hh : i < 2440) :
    checkRoot i = true :=
  replay_split checked2432_2436 checked2436_2440 i hl hh
private theorem checked2440_2444 (i : Nat) (hl : 2440 ≤ i) (hh : i < 2444) :
    checkRoot i = true :=
  checkBlock_sound (start := 2440) (count := 4) (by decide +kernel) i hl hh
private theorem checked2444_2448 (i : Nat) (hl : 2444 ≤ i) (hh : i < 2448) :
    checkRoot i = true :=
  checkBlock_sound (start := 2444) (count := 4) (by decide +kernel) i hl hh
private theorem checked2440_2448 (i : Nat) (hl : 2440 ≤ i) (hh : i < 2448) :
    checkRoot i = true :=
  replay_split checked2440_2444 checked2444_2448 i hl hh
private theorem checked2432_2448 (i : Nat) (hl : 2432 ≤ i) (hh : i < 2448) :
    checkRoot i = true :=
  replay_split checked2432_2440 checked2440_2448 i hl hh
private theorem checked2448_2452 (i : Nat) (hl : 2448 ≤ i) (hh : i < 2452) :
    checkRoot i = true :=
  checkBlock_sound (start := 2448) (count := 4) (by decide +kernel) i hl hh
private theorem checked2452_2456 (i : Nat) (hl : 2452 ≤ i) (hh : i < 2456) :
    checkRoot i = true :=
  checkBlock_sound (start := 2452) (count := 4) (by decide +kernel) i hl hh
private theorem checked2448_2456 (i : Nat) (hl : 2448 ≤ i) (hh : i < 2456) :
    checkRoot i = true :=
  replay_split checked2448_2452 checked2452_2456 i hl hh
private theorem checked2456_2460 (i : Nat) (hl : 2456 ≤ i) (hh : i < 2460) :
    checkRoot i = true :=
  checkBlock_sound (start := 2456) (count := 4) (by decide +kernel) i hl hh
private theorem checked2460_2464 (i : Nat) (hl : 2460 ≤ i) (hh : i < 2464) :
    checkRoot i = true :=
  checkBlock_sound (start := 2460) (count := 4) (by decide +kernel) i hl hh
private theorem checked2456_2464 (i : Nat) (hl : 2456 ≤ i) (hh : i < 2464) :
    checkRoot i = true :=
  replay_split checked2456_2460 checked2460_2464 i hl hh
private theorem checked2448_2464 (i : Nat) (hl : 2448 ≤ i) (hh : i < 2464) :
    checkRoot i = true :=
  replay_split checked2448_2456 checked2456_2464 i hl hh
private theorem checked2432_2464 (i : Nat) (hl : 2432 ≤ i) (hh : i < 2464) :
    checkRoot i = true :=
  replay_split checked2432_2448 checked2448_2464 i hl hh
private theorem checked2464_2468 (i : Nat) (hl : 2464 ≤ i) (hh : i < 2468) :
    checkRoot i = true :=
  checkBlock_sound (start := 2464) (count := 4) (by decide +kernel) i hl hh
private theorem checked2468_2472 (i : Nat) (hl : 2468 ≤ i) (hh : i < 2472) :
    checkRoot i = true :=
  checkBlock_sound (start := 2468) (count := 4) (by decide +kernel) i hl hh
private theorem checked2464_2472 (i : Nat) (hl : 2464 ≤ i) (hh : i < 2472) :
    checkRoot i = true :=
  replay_split checked2464_2468 checked2468_2472 i hl hh
private theorem checked2472_2476 (i : Nat) (hl : 2472 ≤ i) (hh : i < 2476) :
    checkRoot i = true :=
  checkBlock_sound (start := 2472) (count := 4) (by decide +kernel) i hl hh
private theorem checked2476_2480 (i : Nat) (hl : 2476 ≤ i) (hh : i < 2480) :
    checkRoot i = true :=
  checkBlock_sound (start := 2476) (count := 4) (by decide +kernel) i hl hh
private theorem checked2472_2480 (i : Nat) (hl : 2472 ≤ i) (hh : i < 2480) :
    checkRoot i = true :=
  replay_split checked2472_2476 checked2476_2480 i hl hh
private theorem checked2464_2480 (i : Nat) (hl : 2464 ≤ i) (hh : i < 2480) :
    checkRoot i = true :=
  replay_split checked2464_2472 checked2472_2480 i hl hh
private theorem checked2480_2484 (i : Nat) (hl : 2480 ≤ i) (hh : i < 2484) :
    checkRoot i = true :=
  checkBlock_sound (start := 2480) (count := 4) (by decide +kernel) i hl hh
private theorem checked2484_2488 (i : Nat) (hl : 2484 ≤ i) (hh : i < 2488) :
    checkRoot i = true :=
  checkBlock_sound (start := 2484) (count := 4) (by decide +kernel) i hl hh
private theorem checked2480_2488 (i : Nat) (hl : 2480 ≤ i) (hh : i < 2488) :
    checkRoot i = true :=
  replay_split checked2480_2484 checked2484_2488 i hl hh
private theorem checked2488_2492 (i : Nat) (hl : 2488 ≤ i) (hh : i < 2492) :
    checkRoot i = true :=
  checkBlock_sound (start := 2488) (count := 4) (by decide +kernel) i hl hh
private theorem checked2492_2496 (i : Nat) (hl : 2492 ≤ i) (hh : i < 2496) :
    checkRoot i = true :=
  checkBlock_sound (start := 2492) (count := 4) (by decide +kernel) i hl hh
private theorem checked2488_2496 (i : Nat) (hl : 2488 ≤ i) (hh : i < 2496) :
    checkRoot i = true :=
  replay_split checked2488_2492 checked2492_2496 i hl hh
private theorem checked2480_2496 (i : Nat) (hl : 2480 ≤ i) (hh : i < 2496) :
    checkRoot i = true :=
  replay_split checked2480_2488 checked2488_2496 i hl hh
private theorem checked2464_2496 (i : Nat) (hl : 2464 ≤ i) (hh : i < 2496) :
    checkRoot i = true :=
  replay_split checked2464_2480 checked2480_2496 i hl hh
private theorem checked2432_2496 (i : Nat) (hl : 2432 ≤ i) (hh : i < 2496) :
    checkRoot i = true :=
  replay_split checked2432_2464 checked2464_2496 i hl hh
private theorem checked2496_2500 (i : Nat) (hl : 2496 ≤ i) (hh : i < 2500) :
    checkRoot i = true :=
  checkBlock_sound (start := 2496) (count := 4) (by decide +kernel) i hl hh
private theorem checked2500_2504 (i : Nat) (hl : 2500 ≤ i) (hh : i < 2504) :
    checkRoot i = true :=
  checkBlock_sound (start := 2500) (count := 4) (by decide +kernel) i hl hh
private theorem checked2496_2504 (i : Nat) (hl : 2496 ≤ i) (hh : i < 2504) :
    checkRoot i = true :=
  replay_split checked2496_2500 checked2500_2504 i hl hh
private theorem checked2504_2508 (i : Nat) (hl : 2504 ≤ i) (hh : i < 2508) :
    checkRoot i = true :=
  checkBlock_sound (start := 2504) (count := 4) (by decide +kernel) i hl hh
private theorem checked2508_2512 (i : Nat) (hl : 2508 ≤ i) (hh : i < 2512) :
    checkRoot i = true :=
  checkBlock_sound (start := 2508) (count := 4) (by decide +kernel) i hl hh
private theorem checked2504_2512 (i : Nat) (hl : 2504 ≤ i) (hh : i < 2512) :
    checkRoot i = true :=
  replay_split checked2504_2508 checked2508_2512 i hl hh
private theorem checked2496_2512 (i : Nat) (hl : 2496 ≤ i) (hh : i < 2512) :
    checkRoot i = true :=
  replay_split checked2496_2504 checked2504_2512 i hl hh
private theorem checked2512_2516 (i : Nat) (hl : 2512 ≤ i) (hh : i < 2516) :
    checkRoot i = true :=
  checkBlock_sound (start := 2512) (count := 4) (by decide +kernel) i hl hh
private theorem checked2516_2520 (i : Nat) (hl : 2516 ≤ i) (hh : i < 2520) :
    checkRoot i = true :=
  checkBlock_sound (start := 2516) (count := 4) (by decide +kernel) i hl hh
private theorem checked2512_2520 (i : Nat) (hl : 2512 ≤ i) (hh : i < 2520) :
    checkRoot i = true :=
  replay_split checked2512_2516 checked2516_2520 i hl hh
private theorem checked2520_2524 (i : Nat) (hl : 2520 ≤ i) (hh : i < 2524) :
    checkRoot i = true :=
  checkBlock_sound (start := 2520) (count := 4) (by decide +kernel) i hl hh
private theorem checked2524_2528 (i : Nat) (hl : 2524 ≤ i) (hh : i < 2528) :
    checkRoot i = true :=
  checkBlock_sound (start := 2524) (count := 4) (by decide +kernel) i hl hh
private theorem checked2520_2528 (i : Nat) (hl : 2520 ≤ i) (hh : i < 2528) :
    checkRoot i = true :=
  replay_split checked2520_2524 checked2524_2528 i hl hh
private theorem checked2512_2528 (i : Nat) (hl : 2512 ≤ i) (hh : i < 2528) :
    checkRoot i = true :=
  replay_split checked2512_2520 checked2520_2528 i hl hh
private theorem checked2496_2528 (i : Nat) (hl : 2496 ≤ i) (hh : i < 2528) :
    checkRoot i = true :=
  replay_split checked2496_2512 checked2512_2528 i hl hh
private theorem checked2528_2532 (i : Nat) (hl : 2528 ≤ i) (hh : i < 2532) :
    checkRoot i = true :=
  checkBlock_sound (start := 2528) (count := 4) (by decide +kernel) i hl hh
private theorem checked2532_2536 (i : Nat) (hl : 2532 ≤ i) (hh : i < 2536) :
    checkRoot i = true :=
  checkBlock_sound (start := 2532) (count := 4) (by decide +kernel) i hl hh
private theorem checked2528_2536 (i : Nat) (hl : 2528 ≤ i) (hh : i < 2536) :
    checkRoot i = true :=
  replay_split checked2528_2532 checked2532_2536 i hl hh
private theorem checked2536_2540 (i : Nat) (hl : 2536 ≤ i) (hh : i < 2540) :
    checkRoot i = true :=
  checkBlock_sound (start := 2536) (count := 4) (by decide +kernel) i hl hh
private theorem checked2540_2544 (i : Nat) (hl : 2540 ≤ i) (hh : i < 2544) :
    checkRoot i = true :=
  checkBlock_sound (start := 2540) (count := 4) (by decide +kernel) i hl hh
private theorem checked2536_2544 (i : Nat) (hl : 2536 ≤ i) (hh : i < 2544) :
    checkRoot i = true :=
  replay_split checked2536_2540 checked2540_2544 i hl hh
private theorem checked2528_2544 (i : Nat) (hl : 2528 ≤ i) (hh : i < 2544) :
    checkRoot i = true :=
  replay_split checked2528_2536 checked2536_2544 i hl hh
private theorem checked2544_2548 (i : Nat) (hl : 2544 ≤ i) (hh : i < 2548) :
    checkRoot i = true :=
  checkBlock_sound (start := 2544) (count := 4) (by decide +kernel) i hl hh
private theorem checked2548_2552 (i : Nat) (hl : 2548 ≤ i) (hh : i < 2552) :
    checkRoot i = true :=
  checkBlock_sound (start := 2548) (count := 4) (by decide +kernel) i hl hh
private theorem checked2544_2552 (i : Nat) (hl : 2544 ≤ i) (hh : i < 2552) :
    checkRoot i = true :=
  replay_split checked2544_2548 checked2548_2552 i hl hh
private theorem checked2552_2556 (i : Nat) (hl : 2552 ≤ i) (hh : i < 2556) :
    checkRoot i = true :=
  checkBlock_sound (start := 2552) (count := 4) (by decide +kernel) i hl hh
private theorem checked2556_2560 (i : Nat) (hl : 2556 ≤ i) (hh : i < 2560) :
    checkRoot i = true :=
  checkBlock_sound (start := 2556) (count := 4) (by decide +kernel) i hl hh
private theorem checked2552_2560 (i : Nat) (hl : 2552 ≤ i) (hh : i < 2560) :
    checkRoot i = true :=
  replay_split checked2552_2556 checked2556_2560 i hl hh
private theorem checked2544_2560 (i : Nat) (hl : 2544 ≤ i) (hh : i < 2560) :
    checkRoot i = true :=
  replay_split checked2544_2552 checked2552_2560 i hl hh
private theorem checked2528_2560 (i : Nat) (hl : 2528 ≤ i) (hh : i < 2560) :
    checkRoot i = true :=
  replay_split checked2528_2544 checked2544_2560 i hl hh
private theorem checked2496_2560 (i : Nat) (hl : 2496 ≤ i) (hh : i < 2560) :
    checkRoot i = true :=
  replay_split checked2496_2528 checked2528_2560 i hl hh
private theorem checked2432_2560 (i : Nat) (hl : 2432 ≤ i) (hh : i < 2560) :
    checkRoot i = true :=
  replay_split checked2432_2496 checked2496_2560 i hl hh

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 2432 ≤ i)
    (hh : i < 2560) : AllExtensions (HasWitness edges) 8 (catalog8 i) 5 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked2432_2560 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots2432
