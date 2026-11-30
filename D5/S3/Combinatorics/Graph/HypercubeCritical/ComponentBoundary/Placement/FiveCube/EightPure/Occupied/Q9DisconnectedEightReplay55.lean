/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/EightPure/Occupied/Q9DisconnectedEightReplay55
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact integer refutation for a disconnected eight-pure representative. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9IntegerProfileReplay
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9DisconnectedRowCatalogue
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.EightPure.Occupied.Q9DisconnectedEightReplay55.Part01

-- Generated from disconnected-exact.jsonl line 55 by generate.py.
-- Pure false masks [7, 11] and pure true masks [0, 1, 2, 12, 13, 14].
-- Row comments name the source and its explicit colour, mask and axis arguments.
-- Lean checks the annotations against the exact sparse rows and layout.

/-! Verified row and integer certificates for a transverse orbit representative. -/

set_option autoImplicit false

namespace Q9DisconnectedEightReplay55
open D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9IntegerProfileReplay
open private rows node7 node7_checked from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.EightPure.Occupied.Q9DisconnectedEightReplay55.Part01

private def node20 : Refutation 314 :=
  (.combination [
    (0, 1791176), (1, 945756), (2, 945756), (3, 2190888), (4, 751440), (6, 1157292),
    (7, 87840), (10, 21168), (12, 21168), (13, 8112), (14, 8112), (20, 37392),
    (21, 37392), (27, 58560), (28, 58560), (33, 58560), (34, 58560), (36, 100956),
    (37, 100956), (39, 79788), (40, 79788), (41, 29280), (44, 29280), (49, 8112),
    (52, 50448), (57, 8112), (60, 50448), (65, 109068), (66, 109068), (67, 138348),
    (68, 138348), (69, 16224), (71, 29280), (74, 29280), (79, 8112), (82, 50448),
    (87, 8112), (90, 50448), (95, 109068), (96, 109068), (97, 138348), (98, 138348),
    (100, 16224), (107, 37392), (108, 37392), (114, 58560), (115, 58560), (121, 58560),
    (122, 58560), (124, 100956), (125, 117180), (127, 79788), (128, 79788), (131, 492360),
    (132, 74844), (133, 30928), (134, 30928), (135, 30928), (139, 30928), (141, 30928),
    (144, 30928), (147, 30928), (149, 30928), (151, 30928), (154, 30928), (157, 30928),
    (159, 30928), (161, 30928), (164, 30928), (167, 30928), (170, 30928), (172, 30928),
    (175, 30928), (178, 30928), (180, 1918108), (182, 167628), (183, 167628), (184, 167628),
    (186, 4824876), (187, 854424), (188, 492360), (189, 51492), (190, 4844448), (191, 1245132),
    (192, 585144), (194, 7076727), (195, 1308636), (196, 1018899), (197, 74844), (198, 7076727),
    (199, 1308636), (200, 1018899), (201, 74844), (203, 292572), (204, 4844448), (205, 1245132),
    (206, 585144), (208, 7076727), (209, 1308636), (210, 1018899), (211, 74844), (212, 7076727),
    (213, 1308636), (214, 1018899), (215, 74844), (217, 292572), (218, 50940), (219, 116688),
    (220, 167628), (222, 167628), (223, 5986236), (224, 854424), (225, 724632), (226, 167628),
    (233, 942624), (235, 157104), (236, 634860), (238, 105810), (241, 1031940), (242, 171990),
    (243, 1248264), (245, 208044), (246, 397080), (247, 1031940), (249, 238170), (250, 1031940),
    (253, 171990), (273, 116136), (274, 74844), (275, 42336), (277, 42336), (279, 74844),
    (281, 42336), (283, 42336), (286, 16224), (287, 122472), (288, 122472), (291, 218922),
    (292, 152742), (295, 86562), (296, 152742), (316, 433755), (317, 433755), (319, 433755),
    (320, 433755), (322, 232272), (323, 79788), (326, 79788), (329, 462672), (330, 462672),
    (337, 21168), (338, 21168), (339, 21168), (340, 122124), (341, 122124), (342, 21168),
    (345, 21168), (346, 21168), (347, 138348), (348, 138348), (352, 21168), (353, 21168),
    (354, 138348), (355, 138348), (358, 21168), (359, 21168), (360, 21168), (361, 138348),
    (362, 138348), (363, 21168), (370, 61856), (371, 61856), (372, 61856), (373, 61856),
    (374, 61856), (375, 61856), (378, 61856), (379, 61856), (380, 61856), (381, 61856),
    (382, 61856), (383, 61856), (384, 61856), (385, 61856), (388, 61856), (389, 61856),
    (394, 1660488), (395, 1219620), (396, 778752), (397, 389376), (398, 973692), (399, 532824),
    (400, 286896), (401, 2340576), (402, 1755432), (403, 1170288), (404, 585144), (405, 1170288),
    (406, 585144), (410, 3626532), (411, 2682477), (412, 1738422), (413, 869211), (414, 2392740),
    (415, 1448685), (416, 1158948), (418, 3626532), (419, 2682477), (420, 1738422), (421, 869211),
    (422, 2392740), (423, 1448685), (424, 1158948), (426, 2340576), (427, 1755432), (428, 1170288),
    (429, 585144), (430, 1170288), (431, 585144), (435, 3626532), (436, 2682477), (437, 1738422),
    (438, 869211), (439, 2392740), (440, 1448685), (441, 1158948), (443, 3626532), (444, 2682477),
    (445, 1738422), (446, 869211), (447, 2392740), (448, 1448685), (449, 1158948), (451, 1892760),
    (452, 1335756), (453, 778752), (454, 389376), (456, 1205964), (457, 648960), (458, 519168),
    (460, 896820), (461, 1106784), (462, 1106784), (463, 947760), (464, 1106784), (465, 1106784)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node20_checked : check (⟨[(224, -1)], -19⟩ :: ⟨[(274, 1)], 0⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 19⟩ :: rows) node20 = true :=
  by decide +kernel

private def node6 : Refutation 314 :=
  .split 224 18 node7 node20

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node6_checked : check (⟨[(274, 1)], 0⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 19⟩ :: rows) node6 = true :=
  Bool.and_eq_true_iff.mpr ⟨node7_checked, node20_checked⟩

private def node21 : Refutation 314 :=
  (.combination [
    (0, 2551327), (3, 124296), (5, 636244), (6, 284165), (7, 2058), (8, 13377),
    (10, 13377), (12, 48999), (13, 46941), (17, 13377), (18, 13377), (19, 48999),
    (20, 64434), (21, 13377), (25, 35622), (26, 35622), (27, 35622), (28, 13377),
    (30, 35622), (32, 35622), (33, 35622), (34, 33564), (37, 35622), (41, 2058),
    (44, 15435), (45, 15435), (46, 51057), (47, 48999), (49, 2058), (53, 15435),
    (54, 51057), (55, 48999), (57, 2058), (61, 15435), (62, 51057), (63, 48999),
    (64, 17493), (65, 15435), (66, 30870), (67, 30870), (68, 102114), (69, 97998),
    (70, 15435), (73, 17493), (76, 33564), (77, 31506), (81, 2058), (82, 30870),
    (84, 48999), (85, 46941), (89, 2058), (90, 30870), (92, 48999), (93, 46941),
    (94, 15435), (95, 13377), (96, 30870), (97, 30870), (98, 97998), (99, 97998),
    (104, 13377), (105, 13377), (106, 66492), (107, 46941), (108, 13377), (112, 33564),
    (113, 37680), (114, 33564), (115, 13377), (117, 33564), (120, 37680), (121, 33564),
    (122, 31506), (125, 33564), (128, 4116), (130, 612640), (131, 346449), (132, 5810),
    (133, 5810), (134, 5810), (135, 22153), (136, 22153), (137, 22153), (138, 27963),
    (139, 22153), (140, 27963), (141, 42869), (142, 22153), (143, 27963), (144, 42869),
    (147, 14906), (148, 5810), (150, 5810), (152, 15979), (153, 5810), (155, 15979),
    (156, 21789), (157, 15979), (158, 5810), (160, 5810), (162, 22153), (163, 5810),
    (165, 22153), (166, 27963), (167, 22153), (168, 22153), (169, 27963), (170, 22153),
    (171, 27963), (172, 62899), (173, 22153), (174, 27963), (175, 62899), (178, 34936),
    (179, 2873631), (180, 430338), (182, 344367), (183, 355714), (185, 7085274), (186, 736936),
    (187, 674788), (188, 306320), (189, 6929875), (190, 661484), (191, 630070), (192, 315035),
    (193, 6615735), (194, 630070), (195, 630070), (196, 315035), (197, 2615928), (198, 249136),
    (199, 249136), (200, 124568), (201, 140003), (203, 6950940), (204, 682549), (205, 630070),
    (207, 2834013), (208, 287546), (209, 250502), (210, 119077), (211, 6819477), (212, 667114),
    (213, 630070), (214, 308861), (215, 134512), (217, 430338), (219, 326525), (221, 314495),
    (222, 7716219), (223, 734878), (224, 734878), (225, 367439), (253, 29872), (254, 20203),
    (255, 85971), (256, 103813), (261, 74624), (263, 115843), (265, 31414), (266, 31414),
    (268, 12892), (269, 12892), (272, 31074), (273, 31414), (278, 346449), (281, 24696),
    (283, 24696), (289, 115843), (291, 21016), (292, 115843), (294, 12030), (296, 20716),
    (301, 40746), (312, 544), (322, 63610), (323, 34798), (324, 34798), (325, 63610),
    (326, 34798), (327, 34798), (330, 2058), (331, 15435), (332, 15435), (333, 2058),
    (334, 15435), (335, 15435), (342, 20187), (343, 20187), (363, 18129), (364, 18129),
    (365, 22153), (366, 22153), (367, 6174), (369, 55926), (370, 55926), (371, 55926),
    (372, 55926), (373, 55926), (374, 55926), (375, 15979), (376, 15979), (377, 29036),
    (378, 9006), (379, 55926), (380, 55926), (381, 55926), (382, 55926), (383, 55926),
    (384, 55926), (385, 22153), (386, 22153), (387, 15180), (388, 35210), (389, 22153),
    (390, 22153), (392, 6174), (393, 799084), (394, 430616), (395, 62148), (397, 399542),
    (398, 31074), (400, 630070), (401, 315035), (404, 315035), (407, 94242), (408, 62828),
    (409, 630070), (410, 315035), (413, 315035), (417, 249136), (418, 124568), (421, 124568),
    (425, 2520280), (426, 1890210), (427, 1260140), (428, 630070), (429, 2184180), (430, 1554110),
    (431, 1848080), (433, 1868778), (434, 287546), (435, 156121), (436, 24696), (437, 12348),
    (438, 143773), (439, 12348), (441, 49392), (442, 667114), (443, 345905), (444, 24696),
    (445, 12348), (446, 333557), (447, 12348), (449, 49392), (450, 734878), (451, 367439),
    (454, 122238), (455, 367439), (459, 319339), (460, 266932), (461, 278279), (462, 319339),
    (463, 247032), (464, 235002), (465, 157070), (466, 182449)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node21_checked : check (⟨[(274, -1)], -1⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 19⟩ :: rows) node21 = true :=
  by decide +kernel

private def node5 : Refutation 314 :=
  .split 274 0 node6 node21

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node5_checked : check (⟨[(244, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 19⟩ :: rows) node5 = true :=
  Bool.and_eq_true_iff.mpr ⟨node6_checked, node21_checked⟩

private def node22 : Refutation 314 :=
  (.combination [
    (0, 2551327), (2, 124296), (4, 636244), (5, 284165), (6, 2058), (7, 13377),
    (9, 13377), (11, 46941), (12, 48999), (16, 13377), (17, 13377), (18, 64434),
    (19, 48999), (20, 13377), (24, 35622), (25, 35622), (26, 35622), (27, 13377),
    (29, 35622), (31, 35622), (32, 35622), (33, 33564), (36, 35622), (39, 15435),
    (42, 17493), (45, 31506), (46, 33564), (50, 2058), (51, 30870), (53, 46941),
    (54, 48999), (58, 2058), (59, 30870), (61, 46941), (62, 48999), (63, 15435),
    (64, 13377), (65, 30870), (66, 30870), (67, 97998), (68, 97998), (70, 2058),
    (73, 15435), (74, 15435), (75, 48999), (76, 51057), (78, 2058), (82, 15435),
    (83, 48999), (84, 51057), (86, 2058), (90, 15435), (91, 48999), (92, 51057),
    (93, 17493), (94, 15435), (95, 30870), (96, 30870), (97, 97998), (98, 102114),
    (103, 13377), (104, 13377), (105, 46941), (106, 66492), (107, 13377), (111, 33564),
    (112, 33564), (113, 37680), (114, 13377), (116, 33564), (119, 33564), (120, 37680),
    (121, 31506), (124, 33564), (128, 4116), (129, 612640), (130, 346449), (131, 5810),
    (132, 5810), (133, 5810), (134, 22153), (135, 22153), (136, 22153), (137, 27963),
    (138, 22153), (139, 27963), (140, 42869), (141, 22153), (142, 27963), (143, 42869),
    (146, 14906), (147, 5810), (149, 5810), (151, 22153), (152, 5810), (154, 22153),
    (155, 27963), (156, 22153), (157, 5810), (159, 5810), (161, 15979), (162, 5810),
    (164, 15979), (165, 21789), (166, 15979), (167, 22153), (168, 27963), (169, 22153),
    (170, 27963), (171, 62899), (172, 22153), (173, 27963), (174, 62899), (177, 34936),
    (178, 2873631), (179, 430338), (181, 385586), (182, 314495), (184, 7085274), (185, 736936),
    (186, 674788), (187, 306320), (188, 6950940), (189, 682549), (190, 630070), (192, 6647844),
    (193, 650768), (194, 613724), (195, 300688), (196, 1954071), (197, 203742), (198, 166698),
    (199, 77175), (200, 84437), (202, 6929875), (203, 661484), (204, 630070), (205, 315035),
    (206, 3667503), (207, 349286), (208, 349286), (209, 174643), (210, 6615735), (211, 630070),
    (212, 630070), (213, 315035), (214, 190078), (216, 430338), (218, 326525), (220, 314495),
    (221, 7716219), (222, 734878), (223, 734878), (224, 367439), (252, 50075), (254, 44752),
    (255, 95640), (260, 115843), (261, 8173), (262, 115843), (264, 12892), (265, 12892),
    (267, 31414), (268, 31414), (271, 31074), (272, 346449), (274, 24696), (276, 24696),
    (277, 31414), (287, 115843), (289, 21016), (292, 115843), (293, 12030), (295, 20716),
    (300, 40746), (312, 544), (321, 63610), (322, 34798), (323, 34798), (324, 63610),
    (325, 34798), (326, 34798), (329, 2058), (330, 15435), (331, 15435), (332, 2058),
    (333, 15435), (334, 15435), (341, 20187), (342, 20187), (362, 18129), (363, 18129),
    (364, 22153), (365, 22153), (367, 6174), (368, 55926), (369, 55926), (370, 55926),
    (371, 55926), (372, 55926), (373, 55926), (374, 22153), (375, 22153), (376, 35210),
    (377, 15180), (378, 55926), (379, 55926), (380, 55926), (381, 55926), (382, 55926),
    (383, 55926), (384, 15979), (385, 15979), (386, 9006), (387, 29036), (388, 22153),
    (389, 22153), (390, 6174), (392, 799084), (393, 430616), (394, 62148), (396, 399542),
    (397, 31074), (399, 2520280), (400, 1890210), (401, 1260140), (402, 630070), (403, 2184180),
    (404, 1554110), (405, 1848080), (407, 1868778), (408, 650768), (409, 337732), (410, 24696),
    (411, 12348), (412, 325384), (413, 12348), (415, 49392), (416, 203742), (417, 114219),
    (418, 24696), (419, 12348), (420, 101871), (421, 12348), (423, 49392), (424, 630070),
    (425, 315035), (428, 315035), (431, 94242), (432, 62828), (433, 349286), (434, 174643),
    (437, 174643), (441, 630070), (442, 315035), (445, 315035), (449, 734878), (450, 367439),
    (453, 122238), (454, 367439), (458, 319339), (459, 308151), (460, 237060), (461, 319339),
    (462, 247032), (463, 235002), (464, 132374), (465, 207145)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node22_checked : check (⟨[(244, -1)], -1⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 19⟩ :: rows) node22 = true :=
  by decide +kernel

private def node4 : Refutation 314 :=
  .split 244 0 node5 node22

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node4_checked : check (⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 19⟩ :: rows) node4 = true :=
  Bool.and_eq_true_iff.mpr ⟨node5_checked, node22_checked⟩

private def node23 : Refutation 314 :=
  (.combination [
    (0, 12), (3, 2), (4, 1), (128, 2), (129, 1), (177, 9),
    (178, 1), (182, 1), (183, 21), (184, 2), (185, 2), (186, 1),
    (187, 21), (188, 2), (189, 2), (190, 1), (191, 21), (192, 2),
    (193, 2), (194, 1), (201, 21), (202, 2), (203, 2), (204, 1),
    (209, 21), (210, 2), (211, 2), (212, 1), (215, 1), (218, 1),
    (220, 21), (221, 2), (222, 2), (223, 1), (231, 6), (232, 1),
    (241, 6), (242, 1), (253, 1), (261, 1), (391, 2), (392, 1),
    (395, 1), (398, 2), (399, 1), (402, 1), (407, 2), (408, 1),
    (411, 1), (423, 2), (424, 1), (427, 1), (440, 2), (441, 1),
    (444, 1), (448, 2), (449, 1), (453, 1), (457, 1), (460, 1)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node23_checked : check (⟨[(245, -1)], -1⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 19⟩ :: rows) node23 = true :=
  by decide +kernel

private def node3 : Refutation 314 :=
  .split 245 0 node4 node23

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node3_checked : check (⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 19⟩ :: rows) node3 = true :=
  Bool.and_eq_true_iff.mpr ⟨node4_checked, node23_checked⟩

private def node24 : Refutation 314 :=
  (.combination [
    (0, 12), (2, 2), (3, 1), (127, 2), (128, 1), (176, 9),
    (178, 1), (179, 1), (180, 1), (182, 21), (183, 2), (184, 2),
    (185, 1), (186, 21), (187, 2), (188, 2), (189, 1), (190, 21),
    (191, 2), (192, 2), (193, 1), (200, 21), (201, 2), (202, 2),
    (203, 1), (208, 21), (209, 2), (210, 2), (211, 1), (215, 1),
    (219, 21), (220, 2), (221, 2), (222, 1), (233, 6), (234, 1),
    (236, 6), (238, 1), (253, 1), (260, 1), (390, 2), (391, 1),
    (394, 1), (397, 2), (398, 1), (401, 1), (406, 2), (407, 1),
    (410, 1), (422, 2), (423, 1), (426, 1), (439, 2), (440, 1),
    (443, 1), (447, 2), (448, 1), (452, 1), (457, 1), (458, 1)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node24_checked : check (⟨[(235, -1)], -1⟩ :: ⟨[(224, 1)], 19⟩ :: rows) node24 = true :=
  by decide +kernel

private def node2 : Refutation 314 :=
  .split 235 0 node3 node24

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node2_checked : check (⟨[(224, 1)], 19⟩ :: rows) node2 = true :=
  Bool.and_eq_true_iff.mpr ⟨node3_checked, node24_checked⟩

private def node25 : Refutation 314 :=
  (.combination [
    (0, 33), (1, 30), (2, 5), (31, 4), (32, 4), (34, 4),
    (35, 4), (60, 4), (61, 4), (62, 4), (63, 4), (90, 4),
    (91, 4), (92, 4), (93, 4), (119, 4), (120, 4), (122, 4),
    (123, 4), (126, 15), (127, 9), (175, 72), (176, 9), (178, 9),
    (179, 9), (181, 189), (182, 18), (183, 18), (184, 9), (185, 186),
    (186, 30), (187, 15), (188, 3), (189, 246), (190, 30), (191, 27),
    (192, 9), (193, 246), (194, 30), (195, 27), (196, 9), (197, 16),
    (199, 186), (200, 30), (201, 15), (202, 3), (203, 246), (204, 30),
    (205, 27), (206, 9), (207, 246), (208, 30), (209, 27), (210, 9),
    (211, 16), (213, 9), (215, 9), (217, 9), (218, 189), (219, 18),
    (220, 18), (221, 9), (229, 24), (230, 4), (231, 12), (233, 2),
    (236, 12), (237, 2), (238, 24), (240, 4), (242, 12), (244, 2),
    (245, 12), (248, 2), (269, 6), (274, 6), (282, 1), (283, 1),
    (285, 2), (286, 4), (287, 4), (289, 2), (290, 4), (291, 4),
    (310, 3), (311, 12), (312, 12), (313, 1), (314, 12), (315, 12),
    (316, 1), (317, 3), (318, 4), (321, 4), (324, 9), (325, 9),
    (335, 4), (336, 4), (342, 4), (343, 4), (349, 4), (350, 4),
    (356, 4), (357, 4), (389, 18), (390, 9), (393, 9), (396, 42),
    (397, 30), (398, 18), (399, 9), (400, 21), (401, 9), (405, 54),
    (406, 36), (407, 18), (408, 9), (409, 33), (410, 15), (411, 12),
    (413, 54), (414, 36), (415, 18), (416, 9), (417, 33), (418, 15),
    (419, 12), (421, 42), (422, 30), (423, 18), (424, 9), (425, 21),
    (426, 9), (430, 54), (431, 36), (432, 18), (433, 9), (434, 33),
    (435, 15), (436, 12), (438, 54), (439, 36), (440, 18), (441, 9),
    (442, 33), (443, 15), (444, 12), (446, 18), (447, 9), (451, 9),
    (455, 21), (456, 21), (457, 21), (458, 21), (459, 21), (460, 21)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node25_checked : check (⟨[(224, -1)], -20⟩ :: rows) node25 = true :=
  by decide +kernel

private def certificate : Refutation 314 :=
  .split 224 19 node2 node25

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem checked : check (rows) certificate = true :=
  Bool.and_eq_true_iff.mpr ⟨node2_checked, node25_checked⟩

private theorem no_profile (x : Fin 314 → ℤ) (h : ∀ r ∈ rows, lhs x r ≤ r.rhs) : False :=
  false_of_checked x rows certificate checked h

open D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
open Q9DisconnectedRowCatalogue

def layout : Bool → Finset Q9MonochromaticProfiles.Mask
  | false => {7, 11}
  | true => {0, 1, 2, 12, 13, 14}

private def exposures : List (Bool × Q9MonochromaticProfiles.Mask) := [(false, 11), (false, 7), (true, 0), (true, 1), (true, 2), (true, 12), (true, 13), (true, 14)]

private def columns : Vector Q9ProfileRows.Variable 314 :=
  ⟨profileColumns layout exposures, by decide +kernel⟩

private def specs : List Spec := [
  .chosenSum false true,
  .oppositeSum false true,
  .freeSum false false,
  .edgeSum false 0 true,
  .edgeSum false 0 false,
  .edgeSum false 1 true,
  .edgeSum false 1 false,
  .edgeSum false 2 true,
  .edgeSum false 3 true,
  .chosenDegree false 0 true,
  .oppositeDegree false 0 false,
  .edgeSource false 0 0,
  .edgeTarget false 0 0,
  .edgeTarget false 0 1,
  .edgeSource false 0 2,
  .edgeSource false 0 3,
  .chosenDegree false 1 true,
  .oppositeDegree false 1 true,
  .oppositeDegree false 1 false,
  .edgeTarget false 1 0,
  .edgeSource false 1 1,
  .edgeSource false 1 2,
  .edgeSource false 1 3,
  .chosenDegree false 2 true,
  .oppositeDegree false 2 false,
  .edgeSource false 2 0,
  .edgeTarget false 2 1,
  .edgeSource false 2 2,
  .edgeSource false 2 3,
  .chosenDegree false 3 true,
  .chosenDegree false 3 false,
  .oppositeDegree false 3 true,
  .oppositeDegree false 3 false,
  .edgeTarget false 3 0,
  .edgeTarget false 3 1,
  .chosenDegree false 4 true,
  .chosenDegree false 4 false,
  .oppositeDegree false 4 true,
  .oppositeDegree false 4 false,
  .edgeSource false 4 0,
  .edgeSource false 4 1,
  .edgeTarget false 4 2,
  .edgeTarget false 4 3,
  .chosenDegree false 5 true,
  .chosenDegree false 5 false,
  .oppositeDegree false 5 true,
  .oppositeDegree false 5 false,
  .edgeSource false 5 0,
  .edgeTarget false 5 0,
  .edgeTarget false 5 2,
  .edgeTarget false 5 3,
  .chosenDegree false 6 true,
  .chosenDegree false 6 false,
  .oppositeDegree false 6 true,
  .oppositeDegree false 6 false,
  .edgeSource false 6 1,
  .edgeTarget false 6 1,
  .edgeTarget false 6 2,
  .edgeTarget false 6 3,
  .chosenDegree false 7 false,
  .oppositeDegree false 7 true,
  .edgeTarget false 7 0,
  .edgeTarget false 7 1,
  .edgeTarget false 7 2,
  .edgeTarget false 7 3,
  .chosenDegree false 8 true,
  .chosenDegree false 8 false,
  .oppositeDegree false 8 true,
  .oppositeDegree false 8 false,
  .edgeSource false 8 0,
  .edgeSource false 8 1,
  .edgeTarget false 8 2,
  .edgeTarget false 8 3,
  .chosenDegree false 9 true,
  .chosenDegree false 9 false,
  .oppositeDegree false 9 true,
  .oppositeDegree false 9 false,
  .edgeSource false 9 0,
  .edgeTarget false 9 0,
  .edgeTarget false 9 2,
  .edgeTarget false 9 3,
  .chosenDegree false 10 true,
  .chosenDegree false 10 false,
  .oppositeDegree false 10 true,
  .oppositeDegree false 10 false,
  .edgeSource false 10 1,
  .edgeTarget false 10 1,
  .edgeTarget false 10 2,
  .edgeTarget false 10 3,
  .chosenDegree false 11 false,
  .oppositeDegree false 11 true,
  .edgeTarget false 11 0,
  .edgeTarget false 11 1,
  .edgeTarget false 11 2,
  .edgeTarget false 11 3,
  .chosenDegree false 12 true,
  .oppositeDegree false 12 true,
  .oppositeDegree false 12 false,
  .edgeSource false 12 0,
  .edgeTarget false 12 0,
  .edgeTarget false 12 1,
  .edgeSource false 12 2,
  .edgeSource false 12 3,
  .chosenDegree false 13 true,
  .oppositeDegree false 13 true,
  .oppositeDegree false 13 false,
  .edgeTarget false 13 0,
  .edgeSource false 13 1,
  .edgeSource false 13 2,
  .edgeSource false 13 3,
  .chosenDegree false 14 true,
  .oppositeDegree false 14 false,
  .edgeSource false 14 0,
  .edgeSource false 14 1,
  .edgeTarget false 14 1,
  .edgeSource false 14 2,
  .edgeSource false 14 3,
  .chosenDegree false 15 true,
  .chosenDegree false 15 false,
  .oppositeDegree false 15 true,
  .oppositeDegree false 15 false,
  .edgeTarget false 15 0,
  .edgeTarget false 15 1,
  .edgeSource false 15 2,
  .edgeSource false 15 3,
  .chosenSum true true,
  .oppositeSum true true,
  .freeSum true true,
  .edgeSum true 0 true,
  .edgeSum true 1 true,
  .edgeSum true 2 false,
  .edgeSum true 3 false,
  .chosenDegree true 0 false,
  .oppositeDegree true 0 true,
  .chosenDegree true 1 false,
  .oppositeDegree true 1 true,
  .edgeTarget true 1 1,
  .chosenDegree true 2 false,
  .oppositeDegree true 2 true,
  .edgeTarget true 2 0,
  .chosenDegree true 3 true,
  .oppositeDegree true 3 true,
  .oppositeDegree true 3 false,
  .chosenDegree true 4 true,
  .chosenDegree true 4 false,
  .chosenDegree true 5 true,
  .oppositeDegree true 5 true,
  .edgeTarget true 5 1,
  .chosenDegree true 6 true,
  .oppositeDegree true 6 true,
  .edgeTarget true 6 0,
  .chosenDegree true 7 true,
  .oppositeDegree true 7 false,
  .chosenDegree true 8 true,
  .chosenDegree true 8 false,
  .chosenDegree true 9 true,
  .oppositeDegree true 9 true,
  .edgeTarget true 9 1,
  .chosenDegree true 10 true,
  .oppositeDegree true 10 true,
  .edgeTarget true 10 0,
  .chosenDegree true 11 true,
  .oppositeDegree true 11 false,
  .chosenDegree true 12 false,
  .oppositeDegree true 12 true,
  .chosenDegree true 13 false,
  .oppositeDegree true 13 true,
  .edgeTarget true 13 1,
  .chosenDegree true 14 false,
  .oppositeDegree true 14 true,
  .edgeTarget true 14 0,
  .chosenDegree true 15 true,
  .oppositeDegree true 15 true,
  .oppositeDegree true 15 false,
  .directionSum true,
  .totalCap 0,
  .exposedJoint true 0,
  .totalCap 1,
  .totalCap 2,
  .exposedJoint true 2,
  .mixedOneHot 3 false,
  .mixedChosen false 3 false,
  .mixedChosen true 3 false,
  .mixedOpposite 3,
  .mixedOneHot 4 false,
  .mixedChosen false 4 false,
  .mixedChosen true 4 false,
  .mixedOpposite 4,
  .mixedOneHot 5 false,
  .mixedChosen false 5 false,
  .mixedChosen true 5 false,
  .mixedOpposite 5,
  .mixedOneHot 6 false,
  .mixedChosen false 6 false,
  .mixedChosen true 6 false,
  .mixedOpposite 6,
  .totalCap 7,
  .exposedJoint false 7,
  .mixedOneHot 8 false,
  .mixedChosen false 8 false,
  .mixedChosen true 8 false,
  .mixedOpposite 8,
  .mixedOneHot 9 false,
  .mixedChosen false 9 false,
  .mixedChosen true 9 false,
  .mixedOpposite 9,
  .mixedOneHot 10 false,
  .mixedChosen false 10 false,
  .mixedChosen true 10 false,
  .mixedOpposite 10,
  .totalCap 11,
  .exposedJoint false 11,
  .totalCap 12,
  .exposedJoint true 12,
  .totalCap 13,
  .exposedJoint true 13,
  .totalCap 14,
  .mixedOneHot 15 false,
  .mixedChosen false 15 false,
  .mixedChosen true 15 false,
  .mixedOpposite 15,
  .exposureLink false 11 1,
  .exposureLink false 11 0,
  .exposureCap false 11,
  .exposureLink false 7 1,
  .exposureLink false 7 0,
  .exposureCap false 7,
  .exposureLink true 0 3,
  .exposureLink true 0 2,
  .exposureCap true 0,
  .exposureLink true 1 3,
  .exposureLink true 1 1,
  .exposureCap true 1,
  .exposureLink true 2 3,
  .exposureLink true 2 0,
  .exposureLink true 2 2,
  .exposureCap true 2,
  .exposureLink true 12 2,
  .exposureLink true 12 3,
  .exposureCap true 12,
  .exposureLink true 13 2,
  .exposureLink true 13 3,
  .exposureLink true 13 1,
  .exposureCap true 13,
  .exposureLink true 14 2,
  .exposureLink true 14 3,
  .exposureLink true 14 0,
  .exposureCap true 14,
  .midpointBank 11 1 3 3 1,
  .midpointBank 11 2 3 3 0,
  .midpointJoint 11 1 9 1 3,
  .midpointJoint 11 13 9 1 2,
  .midpointJoint 11 14 15 2 0,
  .midpointJoint 7 1 3 2 1,
  .midpointJoint 7 1 5 1 2,
  .midpointJoint 7 2 3 2 0,
  .midpointJoint 7 2 6 0 2,
  .midpointJoint 7 13 5 1 3,
  .midpointJoint 7 14 6 0 3,
  .midpointJoint 7 14 15 3 0,
  .crossOpposite false 7 0,
  .crossOpposite false 7 1,
  .crossOpposite false 7 3,
  .crossOpposite false 11 0,
  .crossOpposite false 11 1,
  .crossOpposite false 11 2,
  .crossOpposite false 11 3,
  .receiver false 3,
  .receiver false 4,
  .mixedFree false 5,
  .receiver false 5,
  .mixedFree false 6,
  .receiver false 6,
  .receiver false 8,
  .mixedFiveFree false 8,
  .mixedFree false 9,
  .receiver false 9,
  .mixedFree false 10,
  .receiver false 10,
  .receiver false 15,
  .mixedFiveOpposite false 15,
  .exposedForeign false 11 0,
  .exposedForeign false 7 0,
  .crossOpposite true 0 2,
  .crossOpposite true 0 3,
  .crossOpposite true 1 1,
  .crossOpposite true 2 0,
  .crossOpposite true 12 2,
  .crossOpposite true 12 3,
  .crossOpposite true 13 1,
  .crossOpposite true 14 0,
  .mixedFree true 3,
  .mixedFree true 4,
  .mixedFiveOpposite true 4,
  .mixedFree true 8,
  .mixedFiveOpposite true 8,
  .mixedFree true 15,
  .oppositeZero true 0,
  .exposedFree true 1 1,
  .exposedForeign true 1 1,
  .exposedFree true 2 0,
  .exposedForeign true 2 0,
  .oppositeZero true 12,
  .exposedFree true 13 1,
  .exposedForeign true 13 1,
  .exposedFree true 14 0,
  .exposedForeign true 14 0,
  .chosenLowerMixed false 4,
  .chosenLowerMixed false 8,
  .chosenLowerMixed true 3,
  .chosenLowerMixed true 5,
  .chosenLowerMixed true 6,
  .nonneg (.chosen true 7),
  .chosenLowerMixed true 9,
  .chosenLowerMixed true 10,
  .nonneg (.chosen true 11),
  .chosenLowerMixed true 15,
  .nonneg (.opposite false 0),
  .nonneg (.opposite false 1),
  .nonneg (.opposite false 2),
  .nonneg (.opposite false 12),
  .nonneg (.opposite false 13),
  .nonneg (.opposite false 14),
  .nonneg (.opposite true 7),
  .nonneg (.opposite true 11),
  .nonneg (.free false 0),
  .nonneg (.free false 1),
  .nonneg (.free false 2),
  .nonneg (.free false 12),
  .nonneg (.free false 13),
  .nonneg (.free false 14),
  .nonneg (.edge false 0 0),
  .nonneg (.edge false 0 1),
  .nonneg (.edge false 1 0),
  .nonneg (.edge false 1 1),
  .nonneg (.edge false 2 0),
  .nonneg (.edge false 2 1),
  .nonneg (.edge false 3 0),
  .nonneg (.edge false 3 1),
  .nonneg (.edge false 4 2),
  .nonneg (.edge false 4 3),
  .nonneg (.edge false 5 1),
  .nonneg (.edge false 6 0),
  .nonneg (.edge false 6 1),
  .nonneg (.edge false 6 2),
  .nonneg (.edge false 6 3),
  .nonneg (.edge false 8 2),
  .nonneg (.edge false 8 3),
  .nonneg (.edge false 9 1),
  .nonneg (.edge false 10 0),
  .nonneg (.edge false 10 2),
  .nonneg (.edge false 10 3),
  .nonneg (.edge false 12 0),
  .nonneg (.edge false 12 1),
  .nonneg (.edge false 13 0),
  .nonneg (.edge false 13 1),
  .nonneg (.edge false 14 0),
  .nonneg (.edge false 14 1),
  .nonneg (.edge false 15 0),
  .nonneg (.edge false 15 1),
  .nonneg (.edge true 3 0),
  .nonneg (.edge true 3 1),
  .nonneg (.edge true 3 2),
  .nonneg (.edge true 3 3),
  .nonneg (.edge true 4 2),
  .nonneg (.edge true 4 3),
  .nonneg (.edge true 5 2),
  .nonneg (.edge true 5 3),
  .nonneg (.edge true 6 2),
  .nonneg (.edge true 6 3),
  .nonneg (.edge true 7 0),
  .nonneg (.edge true 7 1),
  .nonneg (.edge true 7 2),
  .nonneg (.edge true 7 3),
  .nonneg (.edge true 8 2),
  .nonneg (.edge true 8 3),
  .nonneg (.edge true 9 2),
  .nonneg (.edge true 9 3),
  .nonneg (.edge true 10 2),
  .nonneg (.edge true 10 3),
  .nonneg (.edge true 11 0),
  .nonneg (.edge true 11 1),
  .nonneg (.edge true 11 2),
  .nonneg (.edge true 11 3),
  .nonneg (.edge true 15 0),
  .nonneg (.edge true 15 1),
  .nonneg (.edge true 15 2),
  .nonneg (.edge true 15 3),
  .nonneg (.mix 3 1 1),
  .nonneg (.mix 3 1 2),
  .nonneg (.mix 3 1 3),
  .nonneg (.mix 3 1 4),
  .nonneg (.mix 3 2 1),
  .nonneg (.mix 3 2 2),
  .nonneg (.mix 3 3 1),
  .nonneg (.mix 4 1 1),
  .nonneg (.mix 4 1 2),
  .nonneg (.mix 4 1 3),
  .nonneg (.mix 4 1 4),
  .nonneg (.mix 4 2 1),
  .nonneg (.mix 4 2 2),
  .nonneg (.mix 4 3 1),
  .nonneg (.mix 4 4 1),
  .nonneg (.mix 4 5 1),
  .nonneg (.mix 5 1 1),
  .nonneg (.mix 5 1 2),
  .nonneg (.mix 5 1 3),
  .nonneg (.mix 5 1 4),
  .nonneg (.mix 5 2 1),
  .nonneg (.mix 5 2 2),
  .nonneg (.mix 5 3 1),
  .nonneg (.mix 5 4 1),
  .nonneg (.mix 6 1 1),
  .nonneg (.mix 6 1 2),
  .nonneg (.mix 6 1 3),
  .nonneg (.mix 6 1 4),
  .nonneg (.mix 6 2 1),
  .nonneg (.mix 6 2 2),
  .nonneg (.mix 6 3 1),
  .nonneg (.mix 6 4 1),
  .nonneg (.mix 8 1 1),
  .nonneg (.mix 8 1 2),
  .nonneg (.mix 8 1 3),
  .nonneg (.mix 8 1 4),
  .nonneg (.mix 8 2 1),
  .nonneg (.mix 8 2 2),
  .nonneg (.mix 8 3 1),
  .nonneg (.mix 8 4 1),
  .nonneg (.mix 8 5 1),
  .nonneg (.mix 9 1 1),
  .nonneg (.mix 9 1 2),
  .nonneg (.mix 9 1 3),
  .nonneg (.mix 9 1 4),
  .nonneg (.mix 9 2 1),
  .nonneg (.mix 9 2 2),
  .nonneg (.mix 9 3 1),
  .nonneg (.mix 9 4 1),
  .nonneg (.mix 10 1 1),
  .nonneg (.mix 10 1 2),
  .nonneg (.mix 10 1 3),
  .nonneg (.mix 10 1 4),
  .nonneg (.mix 10 2 1),
  .nonneg (.mix 10 2 2),
  .nonneg (.mix 10 3 1),
  .nonneg (.mix 10 4 1),
  .nonneg (.mix 15 1 1),
  .nonneg (.mix 15 1 2),
  .nonneg (.mix 15 1 3),
  .nonneg (.mix 15 1 4),
  .nonneg (.mix 15 1 5),
  .nonneg (.mix 15 2 1),
  .nonneg (.mix 15 2 2),
  .nonneg (.mix 15 3 1),
  .nonneg (.mix 15 4 1),
  .chosenZero false 0,
  .chosenZero false 1,
  .chosenZero false 2,
  .chosenZero false 12,
  .chosenZero false 13,
  .chosenZero false 14,
  .chosenZero true 7,
  .chosenZero true 11
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem rows_checked : checkExposures layout exposures = true ∧
    checkRows layout columns.get rows specs = true := by
  constructor <;> decide +kernel

theorem no_admissible_profile {K : Q9SevenPureNumericalProfile.Counts}
    (ha : Q9SevenPureNumericalProfile.Admissible K layout false)
    (hb : Q9DisconnectedProfileCaps.Caps K layout) : False :=
  no_profile (fun i => Q9ProfileRows.eval K layout (columns.get i))
    (checkRows_sound ha hb columns.get rows specs rows_checked.2)

end Q9DisconnectedEightReplay55
