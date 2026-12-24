/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Roots1664
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen
   digest: Check the extension trees for catalog roots starting at 1664. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots1664

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

open YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 5) := #[
  branch [(0, leaf 8753), (1, leaf 9973), (2, leaf 10227), (3, leaf 9974), (7, leaf 10228), (15, leaf 10229), (31, leaf 10230)],
  branch [(0, leaf 7428), (1, leaf 10218), (2, leaf 10223), (3, leaf 10219), (7, leaf 10231), (15, leaf 10232), (31, leaf 10233)],
  branch [(0, leaf 7435), (1, leaf 10218), (2, leaf 10227), (3, leaf 10219), (7, leaf 10228), (15, leaf 10229), (31, leaf 10230)],
  branch [(0, leaf 7444), (1, leaf 10218), (2, leaf 10234), (3, leaf 10219), (7, leaf 10235), (15, leaf 10236), (31, leaf 10237)],
  branch [(0, leaf 10211), (1, leaf 10212), (2, leaf 10213), (3, leaf 10214), (7, leaf 10238), (15, leaf 10239)],
  branch [(0, leaf 10240), (1, leaf 10241), (2, leaf 10227), (33, leaf 10242), (97, leaf 10243), (225, branch [(0, leaf 13992), (1, leaf 13993), (33, leaf 13994), (97, leaf 13995), (225, leaf 13996), (481, leaf 13997)]), (227, leaf 10244), (229, leaf 10245), (231, leaf 10246), (233, leaf 10247), (239, leaf 10248), (241, leaf 10249), (255, leaf 10250)],
  branch [(0, leaf 10251), (1, leaf 10252), (4, leaf 10253), (33, leaf 10254), (97, leaf 10243), (225, branch [(0, leaf 13998), (1, leaf 13999), (33, leaf 14000), (97, leaf 13995), (225, leaf 13996), (481, leaf 14001)]), (227, leaf 10255), (229, leaf 10256), (231, leaf 10257), (233, leaf 10258), (239, leaf 10259), (241, leaf 10260), (255, leaf 10261)],
  branch [(0, leaf 10262), (1, leaf 10263), (2, leaf 10264), (33, leaf 9998), (97, leaf 10265), (225, branch [(0, leaf 14002), (1, leaf 14003), (33, leaf 14004), (97, leaf 14005), (225, leaf 14006), (481, leaf 14007)]), (227, branch [(0, leaf 14002), (1, leaf 14008)]), (229, leaf 10266), (231, leaf 10267), (233, leaf 10268), (235, leaf 10269), (239, leaf 10270), (241, branch [(0, leaf 14002), (1, leaf 14009)]), (243, branch [(0, leaf 14002), (1, leaf 14010)]), (255, leaf 10230)],
  branch [(0, leaf 10008), (1, leaf 9973), (3, leaf 9974), (7, leaf 10271), (15, leaf 10272), (31, leaf 10222), (128, leaf 10009)],
  branch [(0, leaf 10273), (1, leaf 10218), (3, leaf 10219), (7, leaf 10220), (15, leaf 10221), (31, leaf 10222), (128, leaf 10274)],
  branch [(0, leaf 10275), (1, leaf 10276), (33, leaf 10277), (97, leaf 10243), (128, leaf 10278), (225, branch [(0, leaf 14011), (1, leaf 14012), (33, leaf 14013), (97, leaf 13995), (225, leaf 13996), (481, leaf 14014)]), (227, leaf 10279), (229, leaf 10280), (231, leaf 10224), (233, leaf 10281), (239, leaf 10225), (241, leaf 10282), (255, leaf 10226)],
  branch [(0, leaf 10283), (1, leaf 10241), (33, leaf 10242), (97, leaf 10243), (128, leaf 10284), (225, branch [(0, leaf 13992), (1, leaf 13993), (33, leaf 13994), (97, leaf 13995), (225, leaf 13996), (481, leaf 14015)]), (227, leaf 10244), (229, leaf 10285), (231, leaf 10228), (233, leaf 10286), (239, leaf 10229), (241, leaf 10249), (255, leaf 10230)],
  branch [(0, leaf 10287), (128, branch [(0, leaf 14016), (1, leaf 14017), (3, leaf 14018), (7, leaf 14019)]), (129, branch [(0, leaf 14020), (1, leaf 14021), (3, leaf 14022), (7, leaf 14023)]), (130, branch [(0, leaf 14024), (1, leaf 14025), (3, leaf 14026), (7, leaf 14027)]), (131, branch [(0, leaf 14028), (1, leaf 14021), (3, leaf 14022), (7, leaf 14027)]), (132, leaf 10288), (136, leaf 10289), (144, branch [(0, leaf 14029), (1, leaf 14030), (3, leaf 13848)]), (145, leaf 10290), (146, branch [(0, leaf 14024), (1, leaf 13849)]), (160, branch [(0, leaf 14031), (1, leaf 14032), (3, leaf 14033)]), (161, branch [(0, leaf 14020), (1, leaf 14034), (3, leaf 14035)]), (162, leaf 10291), (176, branch [(0, leaf 14029), (1, leaf 14030), (3, leaf 13848)]), (192, branch [(0, leaf 14036), (1, leaf 14037), (3, leaf 14038), (7, leaf 14039)]), (193, branch [(0, leaf 14020), (1, leaf 14021), (3, leaf 14022), (7, leaf 14023)]), (194, branch [(0, leaf 14024), (1, leaf 14025), (3, leaf 14026), (7, leaf 14027)]), (195, branch [(0, leaf 14028), (1, leaf 14021), (3, leaf 14022), (7, leaf 14027)]), (208, branch [(0, leaf 14029), (1, leaf 14030), (3, leaf 13848)]), (210, branch [(0, leaf 14024), (1, leaf 13849)]), (224, branch [(0, leaf 14031), (1, leaf 14032), (3, leaf 14040)]), (225, branch [(0, leaf 14020), (1, leaf 14041), (33, leaf 14042), (97, leaf 13995), (225, leaf 13996), (481, leaf 14043)]), (240, branch [(0, leaf 14029), (1, leaf 14030), (3, leaf 13848)])],
  branch [(0, leaf 9269), (1, leaf 9270), (2, leaf 9206), (3, leaf 9271), (7, leaf 9272), (15, leaf 9208)],
  branch [(0, leaf 9529), (1, leaf 9270), (2, leaf 9297), (3, leaf 9271), (7, leaf 9276), (15, leaf 9277), (31, leaf 9213)],
  branch [(0, leaf 10292), (1, leaf 10293), (2, leaf 10294), (3, leaf 9541), (6, leaf 10295), (7, leaf 9284), (14, leaf 9447), (15, leaf 9287), (29, leaf 9286), (31, leaf 9288), (35, leaf 9546), (39, leaf 9289), (63, leaf 9290), (99, leaf 9548), (103, leaf 9291), (127, leaf 9251), (227, leaf 10296), (231, leaf 10297), (255, leaf 9253)],
  branch [(0, leaf 10298), (1, leaf 10299), (2, leaf 10300), (16, leaf 10301), (17, leaf 10302), (18, leaf 10303), (32, leaf 10304), (33, leaf 10305), (48, leaf 10306), (65, leaf 10307), (81, leaf 10308), (82, leaf 10309), (96, leaf 10310), (97, leaf 9596), (112, leaf 10311), (161, leaf 9597), (193, leaf 10312), (209, branch [(0, leaf 14044), (1, leaf 14045), (17, leaf 14046), (81, leaf 14047), (209, leaf 14048), (465, branch [(0, leaf 7465), (1, leaf 7398)]), (467, branch [(0, leaf 7465), (1, leaf 7426)]), (469, leaf 13548), (473, leaf 13549), (497, branch [(0, leaf 7465), (1, leaf 7398)]), (499, branch [(0, leaf 7465), (1, leaf 7426)])]), (210, branch [(0, leaf 14049), (1, leaf 14050), (3, leaf 14051), (19, leaf 14052), (51, leaf 14053), (115, leaf 14054), (243, leaf 14055), (499, branch [(0, leaf 7466), (1, leaf 7467)]), (503, leaf 13550), (507, leaf 13551)]), (211, branch [(0, leaf 14056), (1, leaf 14057), (3, leaf 14058), (17, leaf 14046), (81, leaf 14047), (209, leaf 14048), (465, branch [(0, leaf 7468), (1, leaf 7423)]), (467, branch [(0, leaf 7468), (1, leaf 7431)]), (469, leaf 13560), (473, leaf 13561), (483, leaf 14059), (497, branch [(0, leaf 7468), (1, leaf 7423)]), (499, branch [(0, leaf 7468), (1, leaf 7431)])]), (213, branch [(0, leaf 14059), (16, leaf 14044), (17, leaf 13562)]), (214, branch [(0, leaf 14049), (1, leaf 14060)]), (215, branch [(0, leaf 14061), (1, leaf 13564)]), (217, branch [(0, leaf 14044), (1, leaf 13566)]), (218, branch [(0, leaf 14049), (1, leaf 14062)]), (219, branch [(0, leaf 14056), (1, leaf 13568)]), (221, branch [(0, leaf 14063), (1, leaf 13562)]), (222, branch [(0, leaf 14049), (1, leaf 14060)]), (223, branch [(0, leaf 14064), (1, leaf 14065)]), (224, leaf 10313), (225, branch [(0, leaf 14066), (1, leaf 14067), (33, leaf 14068), (35, leaf 14069), (51, leaf 14070), (97, leaf 14071), (99, leaf 14072), (115, leaf 14073), (179, leaf 14074), (225, leaf 14075), (227, leaf 14076), (243, leaf 13555), (371, leaf 13556), (435, leaf 13557), (481, branch [(0, leaf 7469), (1, leaf 7456)]), (483, branch [(0, leaf 7469), (1, leaf 7404)]), (485, leaf 13548), (489, leaf 13549), (497, branch [(0, leaf 7469), (1, leaf 7403)]), (499, branch [(0, leaf 7469), (1, leaf 7404)])]), (226, branch [(0, leaf 14077), (2, leaf 14052), (34, leaf 14053), (98, leaf 14054), (226, leaf 14055), (482, branch [(0, leaf 7470), (2, leaf 7458)]), (483, branch [(0, leaf 7470), (2, leaf 7471)]), (486, leaf 13550), (490, leaf 13551), (498, branch [(0, leaf 7470), (2, leaf 7413)]), (499, branch [(0, leaf 7470), (2, leaf 7471)])]), (227, branch [(0, leaf 14078), (1, leaf 14079), (2, leaf 14080), (3, leaf 14081), (32, leaf 14082), (33, leaf 14068), (34, leaf 14083), (35, leaf 14070), (67, leaf 14084), (96, leaf 14085), (97, leaf 14071), (98, leaf 14086), (99, leaf 14073), (163, leaf 14074), (195, leaf 14087), (224, leaf 14088), (225, leaf 14075), (226, leaf 14089), (227, leaf 13555), (355, leaf 13556), (419, leaf 13557), (451, leaf 14090), (480, leaf 13559), (481, branch [(0, leaf 7472), (1, leaf 7473)]), (482, branch [(0, leaf 7474), (2, leaf 7475)]), (483, branch [(0, leaf 7476), (1, leaf 7406), (2, leaf 7477), (32, leaf 7478)]), (485, leaf 13560), (489, leaf 13561), (497, branch [(0, leaf 7472), (1, leaf 7423)]), (498, branch [(0, leaf 7474), (2, leaf 7424)]), (499, branch [(0, leaf 7476), (1, leaf 7406), (2, leaf 7477), (32, leaf 7478)])]), (229, branch [(0, leaf 14066), (1, leaf 13562)]), (230, branch [(0, leaf 14077), (2, leaf 13563)]), (231, branch [(0, leaf 14078), (1, leaf 13564), (2, leaf 13565), (32, leaf 13431)]), (233, branch [(0, leaf 14066), (1, leaf 13566)]), (234, branch [(0, leaf 14077), (2, leaf 13567)]), (235, branch [(0, leaf 14078), (1, leaf 13568), (2, leaf 13569), (32, leaf 13437)]), (237, branch [(0, leaf 14063), (1, leaf 13562)]), (238, branch [(0, leaf 14091), (2, leaf 13563)]), (239, branch [(0, leaf 14092), (1, leaf 13570), (2, leaf 13571)]), (241, branch [(0, leaf 14093), (1, leaf 14094), (16, leaf 14095), (17, leaf 14096), (33, leaf 14069), (48, leaf 14097), (49, leaf 14070), (65, leaf 14098), (81, leaf 14099), (97, leaf 14072), (112, leaf 14100), (113, leaf 14073), (177, leaf 14074), (193, leaf 14101), (209, leaf 14102), (225, leaf 14076), (240, leaf 14103), (241, leaf 13555), (369, leaf 13556), (433, leaf 13557), (449, leaf 14104), (465, branch [(0, leaf 7479), (1, leaf 7403)]), (467, branch [(0, leaf 7479), (1, leaf 7426)]), (469, leaf 13548), (473, leaf 13549), (481, branch [(0, leaf 7480), (1, leaf 7425)]), (483, branch [(0, leaf 7480), (1, leaf 7426)]), (496, leaf 14105), (497, branch [(0, leaf 7481), (1, leaf 7403), (16, leaf 7482)]), (499, branch [(0, leaf 7481), (1, leaf 7426), (16, leaf 7482)])]), (242, branch [(0, leaf 14106), (1, leaf 14107), (2, leaf 14052), (34, leaf 14053), (98, leaf 14054), (226, leaf 14055), (482, branch [(0, leaf 7483), (2, leaf 7427)]), (483, branch [(0, leaf 7484), (2, leaf 7428)]), (486, leaf 13550), (490, leaf 13551), (497, leaf 14108), (498, branch [(0, leaf 7483), (2, leaf 7413)]), (499, branch [(0, leaf 7485), (1, leaf 7467), (2, leaf 7428)])]), (243, branch [(0, leaf 14078), (1, leaf 14094), (17, leaf 14096), (32, leaf 14082), (33, leaf 14070), (65, leaf 14098), (81, leaf 14099), (96, leaf 14085), (97, leaf 14073), (161, leaf 14074), (193, leaf 14101), (209, leaf 14102), (224, leaf 14088), (225, leaf 13555), (353, leaf 13556), (417, leaf 13557), (449, leaf 14104), (465, branch [(0, leaf 7486), (1, leaf 7423)]), (466, branch [(0, leaf 7487), (1, leaf 7431)]), (467, branch [(0, leaf 7487), (1, leaf 7431)]), (469, leaf 13560), (473, leaf 13561), (480, leaf 13559), (481, branch [(0, leaf 7488), (1, leaf 7473)]), (482, branch [(0, leaf 7489), (2, leaf 7475)]), (483, branch [(0, leaf 7476), (1, leaf 7431), (2, leaf 7432), (32, leaf 7478)]), (497, branch [(0, leaf 7490), (1, leaf 7423), (16, leaf 7491)]), (498, branch [(0, leaf 7492), (1, leaf 7431), (2, leaf 7424)]), (499, branch [(0, leaf 7476), (1, leaf 7431), (2, leaf 7432), (32, leaf 7478)])]), (245, branch [(0, leaf 13559), (1, leaf 13562), (2, leaf 14109)]), (246, branch [(0, leaf 14106), (1, leaf 14060), (2, leaf 13563)]), (247, branch [(0, leaf 14078), (1, leaf 13564), (2, leaf 13565), (32, leaf 13431)]), (249, branch [(0, leaf 14093), (1, leaf 13566), (16, leaf 14110)]), (250, branch [(0, leaf 14106), (1, leaf 14062), (2, leaf 13567)]), (251, branch [(0, leaf 14078), (1, leaf 13568), (2, leaf 13569), (32, leaf 13437)]), (253, branch [(0, leaf 14063), (1, leaf 13562)]), (254, branch [(0, leaf 14091), (2, leaf 13563)]), (255, branch [(0, leaf 14092), (1, leaf 13572), (2, leaf 13573), (3, leaf 14111)])],
  branch [(0, leaf 9347), (1, leaf 9270), (3, leaf 9271), (7, leaf 9348), (15, leaf 9208), (128, leaf 9349)],
  branch [(0, leaf 10314), (1, leaf 9351), (17, leaf 9352), (81, leaf 9316), (128, leaf 9353), (209, branch [(0, leaf 13303), (1, leaf 14112)]), (211, branch [(0, leaf 13303), (1, leaf 14113)]), (213, leaf 9354), (215, leaf 9272), (217, leaf 9355), (219, leaf 9356), (223, leaf 9208), (241, branch [(0, leaf 13303), (1, leaf 14112)]), (243, branch [(0, leaf 13303), (1, leaf 14113)])],
  branch [(0, leaf 10315), (1, leaf 10316), (2, leaf 10317), (33, leaf 10318), (34, leaf 10319), (97, leaf 9316), (98, leaf 10320), (128, leaf 10321), (225, branch [(0, leaf 13319), (1, leaf 14114), (33, leaf 14115), (97, leaf 14116), (225, leaf 14117), (481, leaf 14118)]), (226, branch [(0, leaf 13324), (2, leaf 14119)]), (227, branch [(0, leaf 14120), (1, leaf 14121), (2, leaf 14122)]), (229, leaf 10322), (230, leaf 10323), (231, leaf 9276), (233, leaf 10324), (234, leaf 10325), (235, leaf 10326), (239, leaf 9277), (241, branch [(0, leaf 13319), (1, leaf 13588)]), (242, branch [(0, leaf 13324), (2, leaf 13589)]), (243, branch [(0, leaf 14120), (1, leaf 13590), (2, leaf 13591)]), (255, leaf 9213)],
  branch [(0, leaf 10327), (1, leaf 10328), (17, leaf 9361), (81, leaf 10329), (97, leaf 10330), (128, leaf 10331), (129, leaf 10332), (145, leaf 10333), (209, branch [(0, leaf 12672), (1, leaf 13530)]), (210, branch [(0, leaf 14123), (1, leaf 14124)]), (211, branch [(0, leaf 14125), (1, leaf 13532)]), (213, branch [(0, leaf 12672), (1, leaf 13595)]), (214, branch [(0, leaf 14123), (1, leaf 14126)]), (215, branch [(0, leaf 14127), (1, leaf 13598), (2, leaf 14128)]), (217, leaf 9311), (218, leaf 10334), (219, leaf 9312), (223, leaf 9288), (225, branch [(0, leaf 14129), (1, leaf 14130), (33, leaf 14131), (97, leaf 14132), (225, leaf 14133), (481, leaf 14134)]), (226, branch [(0, leaf 14135), (2, leaf 14136)]), (227, branch [(0, leaf 14137), (1, leaf 13275), (2, leaf 14138), (32, leaf 13522)]), (229, branch [(0, leaf 14129), (1, leaf 13595)]), (230, branch [(0, leaf 14135), (2, leaf 13596)]), (231, branch [(0, leaf 14139), (1, leaf 13598), (2, leaf 13599), (32, leaf 13522)]), (239, leaf 9287), (241, branch [(0, leaf 14140), (1, leaf 13530), (16, leaf 14141)]), (242, branch [(0, leaf 12690), (1, leaf 14124), (2, leaf 13531)]), (243, branch [(0, leaf 14137), (1, leaf 13532), (2, leaf 13533), (32, leaf 13522)]), (245, branch [(0, leaf 14140), (1, leaf 13595), (16, leaf 14141)]), (246, branch [(0, leaf 12690), (1, leaf 14126), (2, leaf 13596)]), (247, branch [(0, leaf 14139), (1, leaf 13598), (2, leaf 13599), (32, leaf 13522)]), (255, leaf 9253)],
  branch [(0, leaf 10330), (128, branch [(0, leaf 13604), (1, leaf 13314), (2, leaf 13315), (3, leaf 14142), (7, leaf 13317), (15, leaf 13318)]), (129, branch [(0, leaf 13319), (1, leaf 14143), (3, leaf 14144), (7, leaf 14145)]), (130, branch [(0, leaf 14146), (1, leaf 13324), (3, leaf 14147), (7, leaf 14148)]), (131, branch [(0, leaf 14149), (1, leaf 14143), (3, leaf 14144), (7, leaf 14148)]), (132, leaf 9366), (136, leaf 9253), (144, branch [(0, leaf 13328), (1, leaf 13629), (3, leaf 14150)]), (145, branch [(0, leaf 13319), (1, leaf 13638), (3, leaf 14151)]), (146, branch [(0, leaf 14146), (1, leaf 13629), (3, leaf 14152)]), (147, branch [(0, leaf 14149), (1, leaf 13645), (3, leaf 14151)]), (160, branch [(0, leaf 13334), (1, leaf 13335), (3, leaf 13336), (7, leaf 13337)]), (161, branch [(0, leaf 13319), (1, leaf 13332), (3, leaf 13338), (7, leaf 13337)]), (162, branch [(0, leaf 14153), (1, leaf 13339), (3, leaf 14154)]), (163, branch [(0, leaf 14155), (1, leaf 13342), (3, leaf 14156)]), (176, branch [(0, leaf 13328), (1, leaf 13629), (3, leaf 13654)]), (177, branch [(0, leaf 13319), (1, leaf 13638), (3, leaf 14151)]), (178, branch [(0, leaf 14153), (1, leaf 13629), (3, leaf 14152)]), (179, branch [(0, leaf 14155), (1, leaf 13645), (3, leaf 14151)]), (192, branch [(0, leaf 13346), (1, leaf 13347), (3, leaf 13655), (7, leaf 13349)]), (193, branch [(0, leaf 13319), (1, leaf 14143), (3, leaf 14144), (7, leaf 14145)]), (194, branch [(0, leaf 14146), (1, leaf 13324), (3, leaf 14147), (7, leaf 14148)]), (195, branch [(0, leaf 14149), (1, leaf 14143), (3, leaf 14144), (7, leaf 14148)]), (208, branch [(0, leaf 13328), (1, leaf 13629), (3, leaf 13659)]), (209, branch [(0, leaf 13319), (1, leaf 13638), (3, leaf 14151)]), (210, branch [(0, leaf 14146), (1, leaf 13629), (3, leaf 14152)]), (211, branch [(0, leaf 14149), (1, leaf 13645), (3, leaf 14151)]), (224, branch [(0, leaf 13334), (1, leaf 13335), (3, leaf 13357)]), (225, branch [(0, leaf 13319), (1, leaf 14157), (33, leaf 14158), (97, leaf 14116), (225, leaf 14117), (481, leaf 14159)]), (226, branch [(0, leaf 13324), (2, leaf 14160), (3, leaf 13358)]), (227, branch [(0, leaf 14161), (1, leaf 13342), (2, leaf 14162), (3, leaf 14156)]), (240, branch [(0, leaf 13328), (1, leaf 13629), (3, leaf 13654)]), (241, branch [(0, leaf 13319), (1, leaf 13638), (3, leaf 14151)]), (242, branch [(0, leaf 13324), (2, leaf 13674), (3, leaf 14152)]), (243, branch [(0, leaf 14161), (1, leaf 13645), (2, leaf 13675), (3, leaf 14151)])],
  branch [(0, leaf 10335), (1, leaf 10336), (2, leaf 10337), (3, leaf 10338), (7, leaf 10339)],
  branch [(0, leaf 9800), (1, leaf 10336), (2, leaf 10340), (3, leaf 10338), (7, leaf 10341), (15, leaf 10342)],
  branch [(0, leaf 10343), (1, leaf 10344), (2, leaf 10337), (3, leaf 10345), (7, leaf 10339)],
  branch [(0, leaf 10346), (1, leaf 10336), (3, leaf 10338), (7, leaf 10339), (128, leaf 10347)],
  branch [(0, leaf 10348), (64, leaf 10349), (128, leaf 10350), (192, branch [(0, leaf 14163), (1, leaf 14164), (3, leaf 14165), (7, leaf 14166)]), (193, branch [(0, leaf 14167), (1, leaf 14168), (3, leaf 14169), (7, leaf 14170)]), (194, branch [(0, leaf 14171), (1, leaf 14172), (3, leaf 14173), (7, leaf 14166)]), (195, branch [(0, leaf 14174), (1, leaf 14168), (3, leaf 14169), (7, leaf 14175)]), (196, leaf 10351), (197, leaf 10352), (199, leaf 10339), (200, leaf 10353), (201, leaf 10354), (203, leaf 10355), (208, branch [(0, leaf 14176), (1, leaf 14177)]), (209, leaf 10356), (210, branch [(0, leaf 14171), (1, leaf 14177)]), (211, leaf 10357), (224, branch [(0, leaf 14178), (1, leaf 14179), (3, leaf 12748)]), (225, branch [(0, leaf 14167), (1, leaf 14168), (3, leaf 12749)]), (226, leaf 10358), (227, leaf 10359), (240, branch [(0, leaf 14176), (1, leaf 14177)])],
  branch [(0, leaf 10360), (1, leaf 10361), (17, leaf 10362), (19, leaf 10363), (23, leaf 10341), (31, leaf 10342), (64, leaf 10364), (128, leaf 10365)],
  branch [(0, leaf 10366), (2, leaf 10367), (6, leaf 10368), (7, leaf 10339), (64, leaf 10369), (128, leaf 10370)],
  branch [(0, leaf 10371), (128, branch [(0, leaf 14180), (1, leaf 14181), (3, leaf 14182), (7, leaf 14183)]), (129, branch [(0, leaf 14167), (1, leaf 14168), (3, leaf 14169), (7, leaf 14183)]), (130, branch [(0, leaf 14171), (1, leaf 14172), (3, leaf 14173), (7, leaf 14175)]), (131, branch [(0, leaf 14174), (1, leaf 14168), (3, leaf 14169), (7, leaf 14175)]), (132, leaf 10372), (136, leaf 10373), (144, branch [(0, leaf 14176), (1, leaf 14184), (3, leaf 14185)]), (145, leaf 10374), (146, branch [(0, leaf 14171), (1, leaf 14186)]), (160, branch [(0, leaf 14178), (1, leaf 14179), (3, leaf 12774)]), (161, branch [(0, leaf 14167), (1, leaf 14168), (3, leaf 12749)]), (162, leaf 10375), (176, branch [(0, leaf 14176), (1, leaf 12775)]), (192, branch [(0, leaf 14163), (1, leaf 14164), (3, leaf 14165), (7, leaf 14183)]), (193, branch [(0, leaf 14167), (1, leaf 14168), (3, leaf 14169), (7, leaf 14183)]), (194, branch [(0, leaf 14171), (1, leaf 14172), (3, leaf 14173), (7, leaf 14175)]), (195, branch [(0, leaf 14174), (1, leaf 14168), (3, leaf 14169), (7, leaf 14175)]), (208, branch [(0, leaf 14176), (1, leaf 14184), (3, leaf 14185)]), (210, branch [(0, leaf 14171), (1, leaf 14186)]), (224, branch [(0, leaf 14178), (1, leaf 14179), (3, leaf 12774)]), (225, branch [(0, leaf 14167), (1, leaf 14168), (3, leaf 12749)]), (240, branch [(0, leaf 14176), (1, leaf 12775)])],
  branch [(0, leaf 9789), (1, leaf 10376), (2, leaf 10377), (3, leaf 10378), (7, leaf 10379)],
  branch [(0, leaf 10380), (1, leaf 9806), (2, leaf 9811), (3, leaf 9836), (7, leaf 10381), (15, leaf 10382), (31, leaf 10383)],
  branch [(0, leaf 10384), (1, leaf 9806), (2, leaf 9811), (3, leaf 9836), (7, leaf 10385), (15, leaf 10386), (31, leaf 9805)],
  branch [(0, leaf 9154), (1, leaf 9806), (2, leaf 10387), (3, leaf 9836), (7, leaf 10379)],
  branch [(0, leaf 9810), (1, leaf 10388), (2, leaf 9811), (3, leaf 9836), (7, leaf 10379)],
  branch [(0, leaf 9835), (1, leaf 9806), (3, leaf 9836), (7, leaf 10379), (128, leaf 9839)],
  branch [(0, leaf 10389), (1, leaf 10376), (3, leaf 10378), (7, leaf 10379), (64, leaf 10390), (128, leaf 10391)],
  branch [(0, leaf 10392), (64, leaf 10393), (128, leaf 10394), (192, branch [(0, leaf 14187), (1, leaf 14188), (3, leaf 14189), (7, leaf 14190)]), (193, branch [(0, leaf 14191), (1, leaf 14192), (3, leaf 14193), (7, leaf 14194)]), (194, branch [(0, leaf 14195), (1, leaf 14196), (3, leaf 14197), (7, leaf 14190)]), (195, branch [(0, leaf 14198), (1, leaf 14192), (3, leaf 14193), (7, leaf 14199)]), (196, leaf 10395), (197, leaf 10396), (199, leaf 10381), (200, leaf 10397), (201, leaf 10398), (203, leaf 10399), (207, leaf 10400), (208, branch [(0, leaf 14200), (1, leaf 14201)]), (209, leaf 10401), (210, branch [(0, leaf 14195), (1, leaf 14201)]), (211, leaf 10402), (224, branch [(0, leaf 14202), (1, leaf 14203), (3, leaf 14204)]), (225, branch [(0, leaf 14191), (1, leaf 14205), (33, leaf 14206), (97, leaf 14207), (225, leaf 14208), (481, leaf 14209)]), (226, leaf 10403), (227, leaf 10404), (239, leaf 10405), (240, branch [(0, leaf 14200), (1, leaf 14201)])],
  branch [(0, leaf 10406), (1, leaf 10407), (2, leaf 10408), (33, leaf 10409), (34, leaf 10410), (64, leaf 10411), (97, leaf 10412), (128, leaf 10413), (225, branch [(0, leaf 14210), (1, leaf 14211), (33, leaf 14212), (97, leaf 14213), (225, leaf 14214), (481, leaf 14215)]), (227, leaf 10414), (229, leaf 10415), (231, leaf 10416), (233, leaf 10417), (239, leaf 10418), (241, leaf 10419), (255, leaf 9805)],
  branch [(0, leaf 10420), (1, leaf 10421), (33, leaf 10422), (64, leaf 10423), (97, leaf 10424), (128, leaf 10425), (225, branch [(0, leaf 14216), (1, leaf 14217), (33, leaf 14218), (97, leaf 14219), (225, leaf 14220), (481, leaf 14221)]), (227, leaf 10426), (229, leaf 10427), (231, leaf 10379), (233, leaf 10428), (241, leaf 10429)],
  branch [(0, leaf 10430), (2, leaf 10431), (34, leaf 10432), (35, leaf 10433), (39, leaf 10379), (64, leaf 10434), (128, leaf 10435)],
  branch [(0, leaf 10436), (128, branch [(0, leaf 14222), (1, leaf 14223), (3, leaf 14224), (7, leaf 14225)]), (129, branch [(0, leaf 14191), (1, leaf 14192), (3, leaf 14193), (7, leaf 14225)]), (130, branch [(0, leaf 14195), (1, leaf 14196), (3, leaf 14197), (7, leaf 14226)]), (131, branch [(0, leaf 14198), (1, leaf 14192), (3, leaf 14193), (7, leaf 14226)]), (132, leaf 10405), (136, leaf 10437), (144, branch [(0, leaf 14200), (1, leaf 14227), (3, leaf 14228)]), (145, leaf 10438), (146, branch [(0, leaf 14195), (1, leaf 14229)]), (160, branch [(0, leaf 14202), (1, leaf 14203), (3, leaf 13783)]), (161, branch [(0, leaf 14191), (1, leaf 14230), (3, leaf 13784)]), (162, leaf 10439), (176, branch [(0, leaf 14200), (1, leaf 14231)]), (192, branch [(0, leaf 14187), (1, leaf 14188), (3, leaf 14189), (7, leaf 14225)]), (193, branch [(0, leaf 14191), (1, leaf 14192), (3, leaf 14193), (7, leaf 14225)]), (194, branch [(0, leaf 14195), (1, leaf 14196), (3, leaf 14197), (7, leaf 14226)]), (195, branch [(0, leaf 14198), (1, leaf 14192), (3, leaf 14193), (7, leaf 14226)]), (208, branch [(0, leaf 14200), (1, leaf 14227), (3, leaf 14228)]), (210, branch [(0, leaf 14195), (1, leaf 14229)]), (224, branch [(0, leaf 14202), (1, leaf 14203), (3, leaf 13788)]), (225, branch [(0, leaf 14191), (1, leaf 14205), (33, leaf 14232), (97, leaf 14207), (225, leaf 14208), (481, leaf 14233)]), (240, branch [(0, leaf 14200), (1, leaf 14231)])],
  branch [(0, leaf 10440), (1, leaf 10441), (2, leaf 10442), (3, leaf 10071), (6, leaf 10443), (7, leaf 9042), (15, leaf 10444), (29, leaf 9885), (31, leaf 10445), (59, leaf 9884), (62, leaf 10075), (63, leaf 9888), (71, leaf 9043), (127, leaf 10446), (199, leaf 9889), (255, leaf 10447)],
  branch [(0, leaf 10448), (1, leaf 9049), (2, leaf 9051), (3, leaf 9046), (7, leaf 10449), (15, leaf 9874)],
  branch [(0, leaf 10450), (1, leaf 9049), (3, leaf 9046), (7, leaf 9941), (15, leaf 9874), (128, leaf 9061)],
  branch [(0, leaf 10451), (1, leaf 10452), (2, leaf 10453), (3, leaf 10454), (17, leaf 10455), (18, leaf 10456), (21, leaf 10457), (33, leaf 10117), (64, leaf 10458), (82, leaf 10459), (97, leaf 10460), (128, leaf 10461), (210, branch [(0, leaf 14234), (1, leaf 14235)]), (211, leaf 10462), (214, leaf 10463), (215, leaf 10449), (218, leaf 10464), (223, leaf 9874), (225, branch [(0, leaf 14236), (1, leaf 14237), (33, leaf 13904), (97, leaf 14238), (225, leaf 14239), (481, leaf 14240)]), (226, leaf 10465), (227, leaf 10466), (233, leaf 10467)],
  branch [(0, leaf 10468), (1, leaf 10469), (3, leaf 10470), (7, leaf 10471), (64, leaf 10472), (128, leaf 10473)],
  branch [(0, leaf 10474), (1, leaf 10475), (2, leaf 10476), (3, leaf 10477), (5, leaf 10478), (6, leaf 10479), (7, leaf 10480), (11, leaf 10481), (13, leaf 10482), (14, leaf 10483), (15, leaf 10484), (23, leaf 10485), (31, leaf 10486), (55, leaf 10487), (63, leaf 10488), (119, leaf 10489), (127, leaf 10490), (247, leaf 10491), (255, branch [(0, leaf 14241), (1, leaf 14242), (3, leaf 14243), (7, leaf 14244), (15, leaf 14245)])],
  branch [(0, leaf 10492), (1, leaf 10493), (2, leaf 10494), (3, leaf 10495), (7, leaf 10496), (15, leaf 10497), (31, leaf 10498), (63, leaf 10499), (127, leaf 10500), (255, leaf 10501)],
  branch [(0, leaf 10502), (1, leaf 10503), (2, leaf 10504), (3, leaf 10505), (5, leaf 10506), (6, leaf 10507), (7, leaf 10508), (11, leaf 10481), (13, leaf 10509), (14, leaf 10510), (15, leaf 10511), (23, leaf 10512), (31, leaf 10513), (55, leaf 10514), (63, leaf 10515), (119, leaf 10516), (127, leaf 10517), (247, leaf 10518), (255, leaf 10519)],
  branch [(0, leaf 10520), (1, leaf 10521), (2, leaf 10522), (3, leaf 10523), (7, leaf 10524), (15, leaf 10525), (31, leaf 10526)],
  branch [(0, leaf 10527), (1, leaf 10528), (2, leaf 10529), (3, leaf 10530), (5, leaf 10531), (6, leaf 10532), (7, leaf 10533), (11, leaf 10534), (13, leaf 10535), (14, leaf 10536), (15, leaf 10537), (23, leaf 10538), (31, leaf 10539), (55, leaf 10540), (63, leaf 10541), (119, leaf 10542), (127, leaf 10543), (247, leaf 10544), (255, leaf 10545)],
  branch [(0, leaf 10546), (1, leaf 10547), (2, leaf 10494), (3, leaf 10548), (7, leaf 10549), (15, leaf 10550), (31, leaf 10551), (63, leaf 10552), (127, leaf 10500), (255, leaf 10501)],
  branch [(0, leaf 10553), (1, leaf 10554), (2, leaf 10555), (3, leaf 10477), (5, leaf 10478), (6, leaf 10479), (7, leaf 10556), (11, leaf 10481), (13, leaf 10482), (14, leaf 10483), (15, leaf 10557), (23, leaf 10558), (31, leaf 10559), (55, leaf 10560), (63, leaf 10561), (119, leaf 10562), (127, leaf 10517), (247, leaf 10563), (255, leaf 10519)],
  branch [(0, leaf 10564), (1, leaf 10521), (2, leaf 10565), (3, leaf 10566), (7, leaf 10567), (15, leaf 10511), (31, leaf 10526)],
  branch [(0, leaf 10474), (1, leaf 10475), (2, leaf 10476), (3, leaf 10568), (5, leaf 10569), (6, leaf 10532), (7, leaf 10570), (11, leaf 10481), (13, leaf 10482), (14, leaf 10483), (15, leaf 10571), (23, leaf 10485), (31, leaf 10572), (55, leaf 10487), (63, leaf 10573), (119, leaf 10489), (127, leaf 10543), (247, leaf 10574), (255, leaf 10545)],
  branch [(0, leaf 10575), (1, leaf 10521), (2, leaf 10565), (3, leaf 10548), (7, leaf 10567), (15, leaf 10576), (31, leaf 10577)],
  branch [(0, leaf 10492), (1, leaf 10493), (2, leaf 10494), (3, leaf 10495), (7, leaf 10496), (15, leaf 10537), (31, leaf 10578)],
  branch [(0, leaf 10502), (1, leaf 10503), (2, leaf 10504), (3, leaf 10505), (5, leaf 10506), (6, leaf 10507), (7, leaf 10579), (11, leaf 10481), (13, leaf 10509), (14, leaf 10510), (15, leaf 10511), (23, leaf 10512), (31, leaf 10513), (55, leaf 10514), (63, leaf 10515), (119, leaf 10516), (127, leaf 10517), (247, leaf 10518), (255, leaf 10519)],
  branch [(0, leaf 10527), (1, leaf 10528), (2, leaf 10529), (3, leaf 10530), (5, leaf 10531), (6, leaf 10580), (7, leaf 10538), (11, leaf 10534), (13, leaf 10535), (15, leaf 10537), (31, leaf 10539), (38, leaf 10581), (39, leaf 10540), (63, leaf 10541), (102, leaf 10582), (103, leaf 10542), (127, leaf 10543), (230, leaf 10583), (231, leaf 10544), (255, leaf 10545)],
  branch [(0, leaf 10584), (1, leaf 10585), (2, leaf 10586), (3, leaf 10566), (7, leaf 10587), (15, leaf 10588), (31, leaf 10526)],
  branch [(0, leaf 10589), (1, leaf 10547), (2, leaf 10494), (3, leaf 10548), (7, leaf 10549), (15, leaf 10590), (31, leaf 10577)],
  branch [(0, leaf 10591), (1, leaf 10592), (2, leaf 10593), (3, leaf 10568), (5, leaf 10569), (6, leaf 10532), (7, leaf 10594), (11, leaf 10481), (13, leaf 10482), (14, leaf 10483), (15, leaf 10557), (23, leaf 10595), (31, leaf 10559), (55, leaf 10596), (63, leaf 10561), (119, leaf 10597), (127, leaf 10517), (247, leaf 10598), (255, leaf 10519)],
  branch [(0, leaf 10599), (1, leaf 10521), (2, leaf 10565), (3, leaf 10600), (7, leaf 10567), (15, leaf 10511), (31, leaf 10526)],
  branch [(0, leaf 10474), (1, leaf 10475), (2, leaf 10476), (3, leaf 10601), (5, leaf 10602), (6, leaf 10603), (7, leaf 10485), (15, leaf 10571), (31, leaf 10572), (35, leaf 10604), (37, leaf 10605), (38, leaf 10606), (39, leaf 10487), (63, leaf 10573), (99, leaf 10607), (101, leaf 10608), (102, leaf 10582), (103, leaf 10489), (127, leaf 10543), (227, leaf 10609), (229, leaf 10610), (230, leaf 10583), (231, leaf 10574), (255, leaf 10545)],
  branch [(0, leaf 10492), (1, leaf 10493), (2, leaf 10494), (3, leaf 10495), (7, leaf 10496), (15, leaf 10537), (31, leaf 10578)],
  branch [(0, leaf 10611), (1, leaf 10612), (3, leaf 10600), (7, leaf 10613), (15, leaf 10614), (31, leaf 10526), (128, leaf 10615)],
  branch [(0, leaf 10616), (1, leaf 10547), (3, leaf 10548), (7, leaf 10549), (15, leaf 10590), (31, leaf 10577), (128, leaf 10617)],
  branch [(0, leaf 10582), (1, leaf 10608), (3, leaf 10607), (7, leaf 10618), (23, leaf 10619), (55, leaf 10620), (119, leaf 10621), (128, leaf 10622), (129, leaf 10610), (131, leaf 10609), (135, leaf 10623), (151, leaf 10624), (183, leaf 10625), (247, branch [(0, leaf 14246), (1, leaf 14247), (2, leaf 14248)]), (255, leaf 10519)],
  branch [(0, leaf 10621), (128, branch [(0, leaf 14249), (1, leaf 14250), (3, leaf 14251), (7, leaf 14252), (15, leaf 14253)]), (129, branch [(0, leaf 14254), (1, leaf 14255), (3, leaf 14256), (7, leaf 14257), (15, leaf 14258)]), (130, branch [(0, leaf 14259), (1, leaf 14260), (3, leaf 14261), (7, leaf 14262), (15, leaf 14263)]), (131, branch [(0, leaf 14264), (1, leaf 14255), (3, leaf 14265), (7, leaf 14266), (15, leaf 14258)]), (132, branch [(0, leaf 14267), (1, leaf 14268), (3, leaf 14269), (7, leaf 14270), (15, leaf 14271)]), (133, branch [(0, leaf 14254), (1, leaf 14272), (3, leaf 14256), (7, leaf 14257), (15, leaf 14258)]), (134, branch [(0, leaf 14273), (1, leaf 14260), (3, leaf 14261), (7, leaf 14262), (15, leaf 14263)]), (135, branch [(0, leaf 14274), (1, leaf 14272), (3, leaf 14265), (7, leaf 14275), (15, leaf 14258)]), (136, leaf 10519), (144, branch [(0, leaf 14276), (1, leaf 14277)]), (145, leaf 10501), (146, branch [(0, leaf 14259), (1, leaf 14278)]), (148, branch [(0, leaf 14267), (1, leaf 14279)]), (150, branch [(0, leaf 14273), (1, leaf 14278)]), (160, branch [(0, leaf 14280), (1, leaf 14281), (3, leaf 14282)]), (161, branch [(0, leaf 14254), (1, leaf 14255), (3, leaf 14283)]), (162, leaf 10626), (164, leaf 10627), (176, branch [(0, leaf 14276), (1, leaf 14284)]), (192, branch [(0, leaf 14285), (1, leaf 14286), (3, leaf 14287)]), (193, branch [(0, leaf 14254), (1, leaf 14255), (3, leaf 14288)]), (194, leaf 10628), (196, leaf 10629), (208, branch [(0, leaf 14276), (1, leaf 14289)]), (224, branch [(0, leaf 14280), (1, leaf 14281), (3, leaf 14290)]), (225, branch [(0, leaf 14254), (1, leaf 14255), (3, leaf 14283)]), (240, branch [(0, leaf 14276), (1, leaf 14284)])],
  branch [(0, leaf 10630), (1, leaf 10631), (2, leaf 10632), (3, leaf 10633), (7, leaf 10634), (15, leaf 10635), (31, leaf 10636), (63, leaf 10637), (127, leaf 10638), (255, leaf 10639)],
  branch [(0, leaf 10640), (1, leaf 10641), (2, leaf 10642), (3, leaf 10643), (7, leaf 10644), (15, leaf 10645), (31, leaf 10646), (63, leaf 10647), (127, leaf 10638), (255, leaf 10639)],
  branch [(0, leaf 10648), (1, leaf 10649), (2, leaf 10650), (3, leaf 10651), (7, leaf 10652), (15, leaf 10653), (31, leaf 10654), (63, leaf 10655), (127, leaf 10656), (255, leaf 10657)],
  branch [(0, leaf 10658), (1, leaf 10659), (2, leaf 10632), (3, leaf 10633), (7, leaf 10634), (15, leaf 10635), (31, leaf 10636), (63, leaf 10637), (127, leaf 10638), (255, leaf 10639)],
  branch [(0, leaf 10660), (1, leaf 10661), (2, leaf 10662), (3, leaf 10663), (7, leaf 10664), (15, leaf 10665), (31, leaf 10666), (63, leaf 10667), (127, leaf 10656), (255, leaf 10657)],
  branch [(0, leaf 10668), (1, leaf 10669), (2, leaf 10670), (3, leaf 10671), (7, leaf 10672), (15, leaf 10673), (31, leaf 10674), (63, leaf 10675), (127, leaf 10676), (255, leaf 10677)],
  branch [(0, leaf 10630), (1, leaf 10631), (2, leaf 10632), (3, leaf 10678), (7, leaf 10679), (15, leaf 10680), (31, leaf 10681), (63, leaf 10682), (127, leaf 10676), (255, leaf 10677)],
  branch [(0, leaf 10668), (1, leaf 10669), (2, leaf 10670), (3, leaf 10651), (7, leaf 10683), (15, leaf 10684), (31, leaf 10685)],
  branch [(0, leaf 10630), (1, leaf 10631), (2, leaf 10632), (3, leaf 10686), (7, leaf 10687), (15, leaf 10688), (31, leaf 10689), (63, leaf 10690), (127, leaf 10691), (255, leaf 10692)],
  branch [(0, leaf 10693), (1, leaf 10694), (2, leaf 10632), (3, leaf 10695), (7, leaf 10696), (15, leaf 10697), (31, leaf 10698), (63, leaf 10699), (127, leaf 10700), (255, leaf 10701)],
  branch [(0, leaf 10702), (1, leaf 10661), (2, leaf 10703), (3, leaf 10663), (7, leaf 10704), (15, leaf 10705), (31, leaf 10706)],
  branch [(0, leaf 10640), (1, leaf 10641), (2, leaf 10642), (3, leaf 10707), (7, leaf 10708), (15, leaf 10709), (31, leaf 10710), (63, leaf 10711), (127, leaf 10691), (255, leaf 10692)],
  branch [(0, leaf 10693), (1, leaf 10712), (2, leaf 10632), (3, leaf 10678), (7, leaf 10679), (15, leaf 10680), (31, leaf 10681), (63, leaf 10682), (127, leaf 10676), (255, leaf 10677)],
  branch [(0, leaf 10693), (1, leaf 10713), (2, leaf 10632), (3, leaf 10714), (5, leaf 10715), (7, leaf 10716), (15, leaf 10717), (31, leaf 10718), (63, leaf 10719), (127, leaf 10720), (255, branch [(0, leaf 14291), (1, leaf 14292), (3, leaf 14293)])],
  branch [(0, leaf 10702), (1, leaf 10661), (2, leaf 10703), (3, leaf 10663), (7, leaf 10704), (15, leaf 10705), (31, leaf 10721), (63, leaf 10722), (127, leaf 10723), (255, leaf 10724)],
  branch [(0, leaf 10640), (1, leaf 10641), (2, leaf 10642), (3, leaf 10707), (7, leaf 10708), (15, leaf 10709), (31, leaf 10710), (63, leaf 10711), (127, leaf 10691), (255, leaf 10692)],
  branch [(0, leaf 10725), (1, leaf 10726), (2, leaf 10727), (3, leaf 10728), (7, leaf 10652), (15, leaf 10729), (31, leaf 10730), (63, leaf 10731), (127, leaf 10656), (255, leaf 10657)],
  branch [(0, leaf 10732), (1, leaf 10649), (2, leaf 10650), (3, leaf 10733), (7, leaf 10734), (15, leaf 10735), (31, leaf 10736), (63, leaf 10737), (127, leaf 10676), (255, leaf 10677)],
  branch [(0, leaf 10738), (1, leaf 10739), (2, leaf 10632), (3, leaf 10678), (7, leaf 10679), (15, leaf 10680), (31, leaf 10681), (63, leaf 10682), (127, leaf 10676), (255, leaf 10677)],
  branch [(0, leaf 10648), (1, leaf 10649), (2, leaf 10650), (3, leaf 10740), (7, leaf 10741), (15, leaf 10742), (31, leaf 10743), (63, leaf 10744), (127, leaf 10691), (255, leaf 10692)],
  branch [(0, leaf 10745), (1, leaf 10669), (2, leaf 10670), (3, leaf 10728), (7, leaf 10683), (15, leaf 10684), (31, leaf 10746)],
  branch [(0, leaf 10658), (1, leaf 10659), (2, leaf 10632), (3, leaf 10686), (7, leaf 10687), (15, leaf 10688), (31, leaf 10689), (63, leaf 10690), (127, leaf 10691), (255, leaf 10692)],
  branch [(0, leaf 10660), (1, leaf 10661), (2, leaf 10662), (3, leaf 10707), (7, leaf 10708), (15, leaf 10709), (31, leaf 10710), (63, leaf 10711), (127, leaf 10691), (255, leaf 10692)],
  branch [(0, leaf 10668), (1, leaf 10669), (2, leaf 10670), (3, leaf 10671), (7, leaf 10672), (15, leaf 10673), (31, leaf 10674), (63, leaf 10675), (127, leaf 10676), (255, leaf 10677)],
  branch [(0, leaf 10630), (1, leaf 10631), (2, leaf 10632), (3, leaf 10678), (7, leaf 10679), (15, leaf 10680), (31, leaf 10681), (63, leaf 10682), (127, leaf 10676), (255, leaf 10677)],
  branch [(0, leaf 10693), (1, leaf 10694), (2, leaf 10632), (3, leaf 10678), (7, leaf 10679), (15, leaf 10680), (31, leaf 10681), (63, leaf 10682), (127, leaf 10676), (255, leaf 10677)],
  branch [(0, leaf 10668), (1, leaf 10669), (2, leaf 10670), (3, leaf 10651), (7, leaf 10683), (15, leaf 10684), (31, leaf 10685)],
  branch [(0, leaf 10630), (1, leaf 10631), (2, leaf 10632), (3, leaf 10686), (7, leaf 10687), (15, leaf 10688), (31, leaf 10689), (63, leaf 10690), (127, leaf 10691), (255, leaf 10692)],
  branch [(0, leaf 10747), (1, leaf 10661), (2, leaf 10748), (3, leaf 10707), (7, leaf 10708), (15, leaf 10709), (31, leaf 10710), (63, leaf 10711), (127, leaf 10691), (255, leaf 10692)],
  branch [(0, leaf 10640), (1, leaf 10641), (2, leaf 10642), (3, leaf 10707), (7, leaf 10708), (15, leaf 10709), (31, leaf 10710), (63, leaf 10711), (127, leaf 10691), (255, leaf 10692)],
  branch [(0, leaf 10693), (1, leaf 10712), (2, leaf 10632), (3, leaf 10678), (7, leaf 10679), (15, leaf 10680), (31, leaf 10681), (63, leaf 10682), (127, leaf 10676), (255, leaf 10677)],
  branch [(0, leaf 10749), (1, leaf 10750), (2, leaf 10751), (3, leaf 10752), (7, leaf 10753), (15, leaf 10754), (31, leaf 10755), (63, leaf 10756), (127, leaf 10676), (255, leaf 10677)],
  branch [(0, leaf 10589), (1, leaf 10726), (2, leaf 10727), (3, leaf 10757), (7, leaf 10758), (15, leaf 10759), (31, leaf 10760), (63, leaf 10761), (127, leaf 10691), (255, leaf 10692)],
  branch [(0, leaf 10591), (1, leaf 10649), (2, leaf 10650), (3, leaf 10733), (7, leaf 10734), (15, leaf 10735), (31, leaf 10736), (63, leaf 10737), (127, leaf 10676), (255, leaf 10677)],
  branch [(0, leaf 10599), (1, leaf 10669), (2, leaf 10670), (3, leaf 10671), (7, leaf 10672), (15, leaf 10673), (31, leaf 10674), (63, leaf 10675), (127, leaf 10676), (255, leaf 10677)],
  branch [(0, leaf 10762), (1, leaf 10763), (2, leaf 10632), (3, leaf 10678), (7, leaf 10679), (15, leaf 10680), (31, leaf 10681), (63, leaf 10682), (127, leaf 10676), (255, leaf 10677)],
  branch [(0, leaf 10648), (1, leaf 10649), (2, leaf 10650), (3, leaf 10740), (7, leaf 10741), (15, leaf 10742), (31, leaf 10743), (63, leaf 10744), (127, leaf 10691), (255, leaf 10692)],
  branch [(0, leaf 10658), (1, leaf 10659), (2, leaf 10632), (3, leaf 10686), (7, leaf 10687), (15, leaf 10688), (31, leaf 10689), (63, leaf 10690), (127, leaf 10691), (255, leaf 10692)],
  branch [(0, leaf 10660), (1, leaf 10661), (2, leaf 10662), (3, leaf 10707), (7, leaf 10708), (15, leaf 10709), (31, leaf 10710), (63, leaf 10711), (127, leaf 10691), (255, leaf 10692)],
  branch [(0, leaf 10668), (1, leaf 10669), (2, leaf 10670), (3, leaf 10671), (7, leaf 10672), (15, leaf 10673), (31, leaf 10674), (63, leaf 10675), (127, leaf 10676), (255, leaf 10677)],
  branch [(0, leaf 10630), (1, leaf 10631), (2, leaf 10632), (3, leaf 10678), (7, leaf 10679), (15, leaf 10680), (31, leaf 10681), (63, leaf 10682), (127, leaf 10676), (255, leaf 10677)],
  branch [(0, leaf 10764), (1, leaf 10765), (3, leaf 10766), (7, leaf 10767), (15, leaf 10768), (31, leaf 10769), (63, leaf 10770), (127, leaf 10676), (128, leaf 10771), (255, leaf 10677)],
  branch [(0, leaf 10772), (1, leaf 10726), (3, leaf 10757), (7, leaf 10758), (15, leaf 10759), (31, leaf 10760), (63, leaf 10761), (127, leaf 10691), (128, leaf 10773), (255, leaf 10692)],
  branch [(0, leaf 10774), (1, leaf 10649), (3, leaf 10733), (7, leaf 10734), (15, leaf 10735), (31, leaf 10736), (63, leaf 10737), (127, leaf 10676), (128, leaf 10775), (255, leaf 10677)],
  branch [(0, leaf 10776), (1, leaf 10633), (5, leaf 10777), (7, leaf 10679), (15, leaf 10680), (31, leaf 10681), (63, leaf 10682), (127, leaf 10676), (128, leaf 10778), (255, leaf 10677)],
  branch [(0, leaf 10779), (128, branch [(0, leaf 14294), (1, leaf 14295), (3, leaf 14296), (7, leaf 14297), (15, leaf 14298), (31, leaf 14299), (63, leaf 14300), (127, leaf 14301), (255, leaf 14302), (511, leaf 14303)]), (129, branch [(0, leaf 14304), (1, leaf 14305), (3, leaf 14306), (7, leaf 14307)]), (130, leaf 10677), (132, leaf 10780), (136, leaf 10781), (144, branch [(0, leaf 14308), (1, leaf 14309)]), (145, leaf 10657), (160, branch [(0, leaf 14310), (1, leaf 14311), (3, leaf 14312)]), (161, branch [(0, leaf 14304), (1, leaf 14305), (3, leaf 14312)]), (176, branch [(0, leaf 14308), (1, leaf 14313)]), (192, branch [(0, leaf 14314), (1, leaf 14315), (3, leaf 14316)]), (193, branch [(0, leaf 14304), (1, leaf 14305), (3, leaf 14316)]), (208, branch [(0, leaf 14308), (1, leaf 14317)]), (224, branch [(0, leaf 14310), (1, leaf 14311), (3, leaf 14312)]), (225, branch [(0, leaf 14304), (1, leaf 14305), (3, leaf 14312)]), (240, branch [(0, leaf 14308), (1, leaf 14313)])],
  branch [(0, leaf 10782), (1, leaf 10783), (2, leaf 10784), (3, leaf 10785), (5, leaf 10786), (6, leaf 10787), (7, leaf 10788), (11, leaf 10789), (13, leaf 10790), (14, leaf 10791), (15, leaf 10792), (23, leaf 10793), (31, leaf 10794), (55, leaf 10795), (63, leaf 10796), (119, leaf 10797), (127, leaf 10798), (247, leaf 10799), (255, branch [(0, leaf 14318), (1, leaf 14319), (3, leaf 14320), (7, leaf 14321), (15, leaf 14322)])],
  branch [(0, leaf 10800), (1, leaf 10801), (2, leaf 10802), (3, leaf 10803), (5, leaf 10804), (6, leaf 10805), (7, leaf 10806), (11, leaf 10807), (13, leaf 10808), (14, leaf 10809), (15, leaf 10810), (23, leaf 10811), (31, leaf 10812), (55, leaf 10540), (63, leaf 10813), (119, leaf 10814), (127, leaf 10815), (247, leaf 10816), (255, branch [(0, leaf 14323), (1, leaf 14324)])],
  branch [(0, leaf 10800), (1, leaf 10801), (2, leaf 10802), (3, leaf 10803), (5, leaf 10804), (6, leaf 10532), (7, leaf 10817), (11, leaf 10807), (13, leaf 10808), (14, leaf 10809), (15, leaf 10818), (23, leaf 10811), (31, leaf 10819), (55, leaf 10540), (63, leaf 10820), (119, leaf 10814), (127, leaf 10821), (247, leaf 10822), (255, leaf 10823)],
  branch [(0, leaf 10824), (1, leaf 10825), (2, leaf 10826), (3, leaf 10827), (7, leaf 10828), (15, leaf 10829), (31, leaf 10830), (63, leaf 10831), (127, leaf 10832), (255, leaf 10833)],
  branch [(0, leaf 10824), (1, leaf 10834), (2, leaf 10835), (3, leaf 10836), (5, leaf 10837), (6, leaf 10838), (7, leaf 10839), (11, leaf 10840), (13, leaf 10841), (14, leaf 10842), (15, leaf 10843), (23, leaf 10844), (31, leaf 10845), (55, leaf 10846), (63, leaf 10847), (119, leaf 10848), (127, leaf 10849), (247, leaf 10850), (255, leaf 10851)],
  branch [(0, leaf 10852), (1, leaf 10853), (2, leaf 10826), (3, leaf 10854), (7, leaf 10855), (15, leaf 10856), (31, leaf 10857)],
  branch [(0, leaf 10858), (1, leaf 10859), (2, leaf 10860), (3, leaf 10861), (7, leaf 10862), (15, leaf 10863), (31, leaf 10864), (63, leaf 10865), (127, leaf 10832), (255, leaf 10833)],
  branch [(0, leaf 10866), (1, leaf 10867), (2, leaf 10868), (3, leaf 10869), (5, leaf 10870), (6, leaf 10787), (7, leaf 10871), (11, leaf 10789), (13, leaf 10790), (14, leaf 10791), (15, leaf 10872), (23, leaf 10873), (31, leaf 10874), (55, leaf 10875), (63, leaf 10876), (119, leaf 10877), (127, leaf 10849), (247, leaf 10878), (255, leaf 10851)],
  branch [(0, leaf 10879), (1, leaf 10825), (2, leaf 10880), (3, leaf 10881), (7, leaf 10882), (15, leaf 10883), (31, leaf 10884)],
  branch [(0, leaf 10885), (1, leaf 10853), (2, leaf 10886), (3, leaf 10854), (7, leaf 10855), (15, leaf 10856), (31, leaf 10857)],
  branch [(0, leaf 10782), (1, leaf 10783), (2, leaf 10784), (3, leaf 10785), (5, leaf 10786), (6, leaf 10532), (7, leaf 10788), (11, leaf 10789), (13, leaf 10790), (14, leaf 10791), (15, leaf 10887), (23, leaf 10793), (31, leaf 10888), (55, leaf 10795), (63, leaf 10889), (119, leaf 10797), (127, leaf 10821), (247, leaf 10890), (255, leaf 10823)],
  branch [(0, leaf 10891), (1, leaf 10825), (2, leaf 10880), (3, leaf 10861), (7, leaf 10882), (15, leaf 10892), (31, leaf 10893)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 5 8 (catalog8 i) (roots.getD (i - 1664) (leaf 0))

private theorem checked1664_1668 (i : Nat) (hl : 1664 ≤ i) (hh : i < 1668) :
    checkRoot i = true :=
  checkBlock_sound (start := 1664) (count := 4) (by decide +kernel) i hl hh
private theorem checked1668_1672 (i : Nat) (hl : 1668 ≤ i) (hh : i < 1672) :
    checkRoot i = true :=
  checkBlock_sound (start := 1668) (count := 4) (by decide +kernel) i hl hh
private theorem checked1664_1672 (i : Nat) (hl : 1664 ≤ i) (hh : i < 1672) :
    checkRoot i = true :=
  replay_split checked1664_1668 checked1668_1672 i hl hh
private theorem checked1672_1676 (i : Nat) (hl : 1672 ≤ i) (hh : i < 1676) :
    checkRoot i = true :=
  checkBlock_sound (start := 1672) (count := 4) (by decide +kernel) i hl hh
private theorem checked1676_1680 (i : Nat) (hl : 1676 ≤ i) (hh : i < 1680) :
    checkRoot i = true :=
  checkBlock_sound (start := 1676) (count := 4) (by decide +kernel) i hl hh
private theorem checked1672_1680 (i : Nat) (hl : 1672 ≤ i) (hh : i < 1680) :
    checkRoot i = true :=
  replay_split checked1672_1676 checked1676_1680 i hl hh
private theorem checked1664_1680 (i : Nat) (hl : 1664 ≤ i) (hh : i < 1680) :
    checkRoot i = true :=
  replay_split checked1664_1672 checked1672_1680 i hl hh
private theorem checked1680_1684 (i : Nat) (hl : 1680 ≤ i) (hh : i < 1684) :
    checkRoot i = true :=
  checkBlock_sound (start := 1680) (count := 4) (by decide +kernel) i hl hh
private theorem checked1684_1688 (i : Nat) (hl : 1684 ≤ i) (hh : i < 1688) :
    checkRoot i = true :=
  checkBlock_sound (start := 1684) (count := 4) (by decide +kernel) i hl hh
private theorem checked1680_1688 (i : Nat) (hl : 1680 ≤ i) (hh : i < 1688) :
    checkRoot i = true :=
  replay_split checked1680_1684 checked1684_1688 i hl hh
private theorem checked1688_1692 (i : Nat) (hl : 1688 ≤ i) (hh : i < 1692) :
    checkRoot i = true :=
  checkBlock_sound (start := 1688) (count := 4) (by decide +kernel) i hl hh
private theorem checked1692_1696 (i : Nat) (hl : 1692 ≤ i) (hh : i < 1696) :
    checkRoot i = true :=
  checkBlock_sound (start := 1692) (count := 4) (by decide +kernel) i hl hh
private theorem checked1688_1696 (i : Nat) (hl : 1688 ≤ i) (hh : i < 1696) :
    checkRoot i = true :=
  replay_split checked1688_1692 checked1692_1696 i hl hh
private theorem checked1680_1696 (i : Nat) (hl : 1680 ≤ i) (hh : i < 1696) :
    checkRoot i = true :=
  replay_split checked1680_1688 checked1688_1696 i hl hh
private theorem checked1664_1696 (i : Nat) (hl : 1664 ≤ i) (hh : i < 1696) :
    checkRoot i = true :=
  replay_split checked1664_1680 checked1680_1696 i hl hh
private theorem checked1696_1700 (i : Nat) (hl : 1696 ≤ i) (hh : i < 1700) :
    checkRoot i = true :=
  checkBlock_sound (start := 1696) (count := 4) (by decide +kernel) i hl hh
private theorem checked1700_1704 (i : Nat) (hl : 1700 ≤ i) (hh : i < 1704) :
    checkRoot i = true :=
  checkBlock_sound (start := 1700) (count := 4) (by decide +kernel) i hl hh
private theorem checked1696_1704 (i : Nat) (hl : 1696 ≤ i) (hh : i < 1704) :
    checkRoot i = true :=
  replay_split checked1696_1700 checked1700_1704 i hl hh
private theorem checked1704_1708 (i : Nat) (hl : 1704 ≤ i) (hh : i < 1708) :
    checkRoot i = true :=
  checkBlock_sound (start := 1704) (count := 4) (by decide +kernel) i hl hh
private theorem checked1708_1712 (i : Nat) (hl : 1708 ≤ i) (hh : i < 1712) :
    checkRoot i = true :=
  checkBlock_sound (start := 1708) (count := 4) (by decide +kernel) i hl hh
private theorem checked1704_1712 (i : Nat) (hl : 1704 ≤ i) (hh : i < 1712) :
    checkRoot i = true :=
  replay_split checked1704_1708 checked1708_1712 i hl hh
private theorem checked1696_1712 (i : Nat) (hl : 1696 ≤ i) (hh : i < 1712) :
    checkRoot i = true :=
  replay_split checked1696_1704 checked1704_1712 i hl hh
private theorem checked1712_1716 (i : Nat) (hl : 1712 ≤ i) (hh : i < 1716) :
    checkRoot i = true :=
  checkBlock_sound (start := 1712) (count := 4) (by decide +kernel) i hl hh
private theorem checked1716_1720 (i : Nat) (hl : 1716 ≤ i) (hh : i < 1720) :
    checkRoot i = true :=
  checkBlock_sound (start := 1716) (count := 4) (by decide +kernel) i hl hh
private theorem checked1712_1720 (i : Nat) (hl : 1712 ≤ i) (hh : i < 1720) :
    checkRoot i = true :=
  replay_split checked1712_1716 checked1716_1720 i hl hh
private theorem checked1720_1724 (i : Nat) (hl : 1720 ≤ i) (hh : i < 1724) :
    checkRoot i = true :=
  checkBlock_sound (start := 1720) (count := 4) (by decide +kernel) i hl hh
private theorem checked1724_1728 (i : Nat) (hl : 1724 ≤ i) (hh : i < 1728) :
    checkRoot i = true :=
  checkBlock_sound (start := 1724) (count := 4) (by decide +kernel) i hl hh
private theorem checked1720_1728 (i : Nat) (hl : 1720 ≤ i) (hh : i < 1728) :
    checkRoot i = true :=
  replay_split checked1720_1724 checked1724_1728 i hl hh
private theorem checked1712_1728 (i : Nat) (hl : 1712 ≤ i) (hh : i < 1728) :
    checkRoot i = true :=
  replay_split checked1712_1720 checked1720_1728 i hl hh
private theorem checked1696_1728 (i : Nat) (hl : 1696 ≤ i) (hh : i < 1728) :
    checkRoot i = true :=
  replay_split checked1696_1712 checked1712_1728 i hl hh
private theorem checked1664_1728 (i : Nat) (hl : 1664 ≤ i) (hh : i < 1728) :
    checkRoot i = true :=
  replay_split checked1664_1696 checked1696_1728 i hl hh
private theorem checked1728_1732 (i : Nat) (hl : 1728 ≤ i) (hh : i < 1732) :
    checkRoot i = true :=
  checkBlock_sound (start := 1728) (count := 4) (by decide +kernel) i hl hh
private theorem checked1732_1736 (i : Nat) (hl : 1732 ≤ i) (hh : i < 1736) :
    checkRoot i = true :=
  checkBlock_sound (start := 1732) (count := 4) (by decide +kernel) i hl hh
private theorem checked1728_1736 (i : Nat) (hl : 1728 ≤ i) (hh : i < 1736) :
    checkRoot i = true :=
  replay_split checked1728_1732 checked1732_1736 i hl hh
private theorem checked1736_1740 (i : Nat) (hl : 1736 ≤ i) (hh : i < 1740) :
    checkRoot i = true :=
  checkBlock_sound (start := 1736) (count := 4) (by decide +kernel) i hl hh
private theorem checked1740_1744 (i : Nat) (hl : 1740 ≤ i) (hh : i < 1744) :
    checkRoot i = true :=
  checkBlock_sound (start := 1740) (count := 4) (by decide +kernel) i hl hh
private theorem checked1736_1744 (i : Nat) (hl : 1736 ≤ i) (hh : i < 1744) :
    checkRoot i = true :=
  replay_split checked1736_1740 checked1740_1744 i hl hh
private theorem checked1728_1744 (i : Nat) (hl : 1728 ≤ i) (hh : i < 1744) :
    checkRoot i = true :=
  replay_split checked1728_1736 checked1736_1744 i hl hh
private theorem checked1744_1748 (i : Nat) (hl : 1744 ≤ i) (hh : i < 1748) :
    checkRoot i = true :=
  checkBlock_sound (start := 1744) (count := 4) (by decide +kernel) i hl hh
private theorem checked1748_1752 (i : Nat) (hl : 1748 ≤ i) (hh : i < 1752) :
    checkRoot i = true :=
  checkBlock_sound (start := 1748) (count := 4) (by decide +kernel) i hl hh
private theorem checked1744_1752 (i : Nat) (hl : 1744 ≤ i) (hh : i < 1752) :
    checkRoot i = true :=
  replay_split checked1744_1748 checked1748_1752 i hl hh
private theorem checked1752_1756 (i : Nat) (hl : 1752 ≤ i) (hh : i < 1756) :
    checkRoot i = true :=
  checkBlock_sound (start := 1752) (count := 4) (by decide +kernel) i hl hh
private theorem checked1756_1760 (i : Nat) (hl : 1756 ≤ i) (hh : i < 1760) :
    checkRoot i = true :=
  checkBlock_sound (start := 1756) (count := 4) (by decide +kernel) i hl hh
private theorem checked1752_1760 (i : Nat) (hl : 1752 ≤ i) (hh : i < 1760) :
    checkRoot i = true :=
  replay_split checked1752_1756 checked1756_1760 i hl hh
private theorem checked1744_1760 (i : Nat) (hl : 1744 ≤ i) (hh : i < 1760) :
    checkRoot i = true :=
  replay_split checked1744_1752 checked1752_1760 i hl hh
private theorem checked1728_1760 (i : Nat) (hl : 1728 ≤ i) (hh : i < 1760) :
    checkRoot i = true :=
  replay_split checked1728_1744 checked1744_1760 i hl hh
private theorem checked1760_1764 (i : Nat) (hl : 1760 ≤ i) (hh : i < 1764) :
    checkRoot i = true :=
  checkBlock_sound (start := 1760) (count := 4) (by decide +kernel) i hl hh
private theorem checked1764_1768 (i : Nat) (hl : 1764 ≤ i) (hh : i < 1768) :
    checkRoot i = true :=
  checkBlock_sound (start := 1764) (count := 4) (by decide +kernel) i hl hh
private theorem checked1760_1768 (i : Nat) (hl : 1760 ≤ i) (hh : i < 1768) :
    checkRoot i = true :=
  replay_split checked1760_1764 checked1764_1768 i hl hh
private theorem checked1768_1772 (i : Nat) (hl : 1768 ≤ i) (hh : i < 1772) :
    checkRoot i = true :=
  checkBlock_sound (start := 1768) (count := 4) (by decide +kernel) i hl hh
private theorem checked1772_1776 (i : Nat) (hl : 1772 ≤ i) (hh : i < 1776) :
    checkRoot i = true :=
  checkBlock_sound (start := 1772) (count := 4) (by decide +kernel) i hl hh
private theorem checked1768_1776 (i : Nat) (hl : 1768 ≤ i) (hh : i < 1776) :
    checkRoot i = true :=
  replay_split checked1768_1772 checked1772_1776 i hl hh
private theorem checked1760_1776 (i : Nat) (hl : 1760 ≤ i) (hh : i < 1776) :
    checkRoot i = true :=
  replay_split checked1760_1768 checked1768_1776 i hl hh
private theorem checked1776_1780 (i : Nat) (hl : 1776 ≤ i) (hh : i < 1780) :
    checkRoot i = true :=
  checkBlock_sound (start := 1776) (count := 4) (by decide +kernel) i hl hh
private theorem checked1780_1784 (i : Nat) (hl : 1780 ≤ i) (hh : i < 1784) :
    checkRoot i = true :=
  checkBlock_sound (start := 1780) (count := 4) (by decide +kernel) i hl hh
private theorem checked1776_1784 (i : Nat) (hl : 1776 ≤ i) (hh : i < 1784) :
    checkRoot i = true :=
  replay_split checked1776_1780 checked1780_1784 i hl hh
private theorem checked1784_1788 (i : Nat) (hl : 1784 ≤ i) (hh : i < 1788) :
    checkRoot i = true :=
  checkBlock_sound (start := 1784) (count := 4) (by decide +kernel) i hl hh
private theorem checked1788_1792 (i : Nat) (hl : 1788 ≤ i) (hh : i < 1792) :
    checkRoot i = true :=
  checkBlock_sound (start := 1788) (count := 4) (by decide +kernel) i hl hh
private theorem checked1784_1792 (i : Nat) (hl : 1784 ≤ i) (hh : i < 1792) :
    checkRoot i = true :=
  replay_split checked1784_1788 checked1788_1792 i hl hh
private theorem checked1776_1792 (i : Nat) (hl : 1776 ≤ i) (hh : i < 1792) :
    checkRoot i = true :=
  replay_split checked1776_1784 checked1784_1792 i hl hh
private theorem checked1760_1792 (i : Nat) (hl : 1760 ≤ i) (hh : i < 1792) :
    checkRoot i = true :=
  replay_split checked1760_1776 checked1776_1792 i hl hh
private theorem checked1728_1792 (i : Nat) (hl : 1728 ≤ i) (hh : i < 1792) :
    checkRoot i = true :=
  replay_split checked1728_1760 checked1760_1792 i hl hh
private theorem checked1664_1792 (i : Nat) (hl : 1664 ≤ i) (hh : i < 1792) :
    checkRoot i = true :=
  replay_split checked1664_1728 checked1728_1792 i hl hh

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 1664 ≤ i)
    (hh : i < 1792) : AllExtensions (HasWitness edges) 8 (catalog8 i) 5 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked1664_1792 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots1664
