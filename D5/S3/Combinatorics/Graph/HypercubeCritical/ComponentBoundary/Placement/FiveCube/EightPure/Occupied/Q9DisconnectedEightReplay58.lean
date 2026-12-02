/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/EightPure/Occupied/Q9DisconnectedEightReplay58
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact integer refutation for a disconnected eight-pure representative. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9IntegerProfileReplay
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9DisconnectedRowCatalogue

-- Generated from disconnected-exact.jsonl line 58 by generate.py.
-- Pure false masks [0] and pure true masks [3, 5, 6, 9, 10, 12, 15].
-- Row comments name the source and its explicit colour, mask and axis arguments.
-- Lean checks the annotations against the exact sparse rows and layout.

/-! Verified row and integer certificates for a transverse orbit representative. -/

set_option autoImplicit false

namespace Q9DisconnectedEightReplay58
open D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9IntegerProfileReplay

private def rows : List (Row 314) := [
  -- 0 matrix[0] lower · Q9ProfileRows.chosen_sum(false) [equality, right ≤ left]
  ⟨[(0, -1), (1, -1), (2, -1), (3, -1), (4, -1), (5, -1), (6, -1), (7, -1), (8, -1), (9, -1), (10, -1), (11, -1), (12, -1), (13, -1), (14, -1), (15, -1), (224, 3)], 0⟩,
  -- 1 matrix[2] upper · Q9ProfileRows.free_sum(false) [equality, left ≤ right]
  ⟨[(64, 1), (65, 1), (66, 1), (67, 1), (68, 1), (69, 1), (70, 1), (71, 1), (72, 1), (73, 1), (74, 1), (75, 1), (76, 1), (77, 1), (78, 1), (79, 1), (224, -5)], 0⟩,
  -- 2 matrix[3] lower · Q9ProfileRows.edge_sum(false, 0) [equality, right ≤ left]
  ⟨[(96, -1), (100, -1), (104, -1), (108, -1), (112, -1), (116, -1), (120, -1), (124, -1), (128, -1), (132, -1), (136, -1), (140, -1), (144, -1), (148, -1), (152, -1), (156, -1), (224, 1)], 0⟩,
  -- 3 matrix[4] lower · Q9ProfileRows.edge_sum(false, 1) [equality, right ≤ left]
  ⟨[(97, -1), (101, -1), (105, -1), (109, -1), (113, -1), (117, -1), (121, -1), (125, -1), (129, -1), (133, -1), (137, -1), (141, -1), (145, -1), (149, -1), (153, -1), (157, -1), (224, 1)], 0⟩,
  -- 4 matrix[5] lower · Q9ProfileRows.edge_sum(false, 2) [equality, right ≤ left]
  ⟨[(98, -1), (102, -1), (106, -1), (110, -1), (114, -1), (118, -1), (122, -1), (126, -1), (130, -1), (134, -1), (138, -1), (142, -1), (146, -1), (150, -1), (154, -1), (158, -1), (224, 1)], 0⟩,
  -- 5 matrix[6] lower · Q9ProfileRows.edge_sum(false, 3) [equality, right ≤ left]
  ⟨[(99, -1), (103, -1), (107, -1), (111, -1), (115, -1), (119, -1), (123, -1), (127, -1), (131, -1), (135, -1), (139, -1), (143, -1), (147, -1), (151, -1), (155, -1), (159, -1), (224, 1)], 0⟩,
  -- 6 matrix[7] upper · Q9ProfileRows.chosen_degree(false, 0) [equality, left ≤ right]
  ⟨[(0, 3), (64, -1), (96, -1), (97, -1), (98, -1), (99, -1)], 0⟩,
  -- 7 matrix[8] lower · Q9ProfileRows.opposite_degree(false, 0) [equality, right ≤ left]
  ⟨[(32, -3), (64, 1), (100, 1), (105, 1), (114, 1), (131, 1)], 0⟩,
  -- 8 matrix[10] upper · Q9ProfileRows.edge_target(false, 0, 0)
  ⟨[(33, -1), (96, 1)], 0⟩,
  -- 9 matrix[14] upper · Q9ProfileRows.edge_target(false, 0, 1)
  ⟨[(34, -1), (97, 1)], 0⟩,
  -- 10 matrix[18] upper · Q9ProfileRows.edge_target(false, 0, 2)
  ⟨[(36, -1), (98, 1)], 0⟩,
  -- 11 matrix[22] upper · Q9ProfileRows.edge_target(false, 0, 3)
  ⟨[(40, -1), (99, 1)], 0⟩,
  -- 12 matrix[26] upper · Q9ProfileRows.opposite_degree(false, 1) [equality, left ≤ right]
  ⟨[(33, 3), (65, -1), (96, -1), (109, -1), (118, -1), (135, -1)], 0⟩,
  -- 13 matrix[44] upper · Q9ProfileRows.opposite_degree(false, 2) [equality, left ≤ right]
  ⟨[(34, 3), (66, -1), (97, -1), (108, -1), (122, -1), (139, -1)], 0⟩,
  -- 14 matrix[61] lower · Q9ProfileRows.chosen_degree(false, 3) [equality, right ≤ left]
  ⟨[(3, -3), (67, 1), (108, 1), (109, 1), (110, 1), (111, 1)], 0⟩,
  -- 15 matrix[62] lower · Q9ProfileRows.opposite_degree(false, 3) [equality, right ≤ left]
  ⟨[(35, -3), (67, 1), (101, 1), (104, 1), (126, 1), (143, 1)], 0⟩,
  -- 16 matrix[63] upper · Q9ProfileRows.edge_source(false, 3, 0)
  ⟨[(3, -1), (108, 1)], 0⟩,
  -- 17 matrix[67] upper · Q9ProfileRows.edge_source(false, 3, 1)
  ⟨[(3, -1), (109, 1)], 0⟩,
  -- 18 matrix[80] upper · Q9ProfileRows.opposite_degree(false, 4) [equality, left ≤ right]
  ⟨[(36, 3), (68, -1), (98, -1), (116, -1), (121, -1), (147, -1)], 0⟩,
  -- 19 matrix[97] lower · Q9ProfileRows.chosen_degree(false, 5) [equality, right ≤ left]
  ⟨[(5, -3), (69, 1), (116, 1), (117, 1), (118, 1), (119, 1)], 0⟩,
  -- 20 matrix[98] lower · Q9ProfileRows.opposite_degree(false, 5) [equality, right ≤ left]
  ⟨[(37, -3), (69, 1), (102, 1), (112, 1), (125, 1), (151, 1)], 0⟩,
  -- 21 matrix[99] upper · Q9ProfileRows.edge_source(false, 5, 0)
  ⟨[(5, -1), (116, 1)], 0⟩,
  -- 22 matrix[107] upper · Q9ProfileRows.edge_source(false, 5, 2)
  ⟨[(5, -1), (118, 1)], 0⟩,
  -- 23 matrix[115] lower · Q9ProfileRows.chosen_degree(false, 6) [equality, right ≤ left]
  ⟨[(6, -3), (70, 1), (120, 1), (121, 1), (122, 1), (123, 1)], 0⟩,
  -- 24 matrix[116] lower · Q9ProfileRows.opposite_degree(false, 6) [equality, right ≤ left]
  ⟨[(38, -3), (70, 1), (106, 1), (113, 1), (124, 1), (155, 1)], 0⟩,
  -- 25 matrix[121] upper · Q9ProfileRows.edge_source(false, 6, 1)
  ⟨[(6, -1), (121, 1)], 0⟩,
  -- 26 matrix[125] upper · Q9ProfileRows.edge_source(false, 6, 2)
  ⟨[(6, -1), (122, 1)], 0⟩,
  -- 27 matrix[133] upper · Q9ProfileRows.chosen_degree(false, 7) [equality, left ≤ right]
  ⟨[(7, 3), (71, -1), (124, -1), (125, -1), (126, -1), (127, -1)], 0⟩,
  -- 28 matrix[136] upper · Q9ProfileRows.edge_target(false, 7, 0)
  ⟨[(38, -1), (124, 1)], 0⟩,
  -- 29 matrix[140] upper · Q9ProfileRows.edge_target(false, 7, 1)
  ⟨[(37, -1), (125, 1)], 0⟩,
  -- 30 matrix[144] upper · Q9ProfileRows.edge_target(false, 7, 2)
  ⟨[(35, -1), (126, 1)], 0⟩,
  -- 31 matrix[152] upper · Q9ProfileRows.opposite_degree(false, 8) [equality, left ≤ right]
  ⟨[(40, 3), (72, -1), (99, -1), (132, -1), (137, -1), (146, -1)], 0⟩,
  -- 32 matrix[169] lower · Q9ProfileRows.chosen_degree(false, 9) [equality, right ≤ left]
  ⟨[(9, -3), (73, 1), (132, 1), (133, 1), (134, 1), (135, 1)], 0⟩,
  -- 33 matrix[170] lower · Q9ProfileRows.opposite_degree(false, 9) [equality, right ≤ left]
  ⟨[(41, -3), (73, 1), (103, 1), (128, 1), (141, 1), (150, 1)], 0⟩,
  -- 34 matrix[171] upper · Q9ProfileRows.edge_source(false, 9, 0)
  ⟨[(9, -1), (132, 1)], 0⟩,
  -- 35 matrix[183] upper · Q9ProfileRows.edge_source(false, 9, 3)
  ⟨[(9, -1), (135, 1)], 0⟩,
  -- 36 matrix[187] lower · Q9ProfileRows.chosen_degree(false, 10) [equality, right ≤ left]
  ⟨[(10, -3), (74, 1), (136, 1), (137, 1), (138, 1), (139, 1)], 0⟩,
  -- 37 matrix[188] lower · Q9ProfileRows.opposite_degree(false, 10) [equality, right ≤ left]
  ⟨[(42, -3), (74, 1), (107, 1), (129, 1), (140, 1), (154, 1)], 0⟩,
  -- 38 matrix[193] upper · Q9ProfileRows.edge_source(false, 10, 1)
  ⟨[(10, -1), (137, 1)], 0⟩,
  -- 39 matrix[201] upper · Q9ProfileRows.edge_source(false, 10, 3)
  ⟨[(10, -1), (139, 1)], 0⟩,
  -- 40 matrix[205] upper · Q9ProfileRows.chosen_degree(false, 11) [equality, left ≤ right]
  ⟨[(11, 3), (75, -1), (140, -1), (141, -1), (142, -1), (143, -1)], 0⟩,
  -- 41 matrix[208] upper · Q9ProfileRows.edge_target(false, 11, 0)
  ⟨[(42, -1), (140, 1)], 0⟩,
  -- 42 matrix[212] upper · Q9ProfileRows.edge_target(false, 11, 1)
  ⟨[(41, -1), (141, 1)], 0⟩,
  -- 43 matrix[220] upper · Q9ProfileRows.edge_target(false, 11, 3)
  ⟨[(35, -1), (143, 1)], 0⟩,
  -- 44 matrix[223] lower · Q9ProfileRows.chosen_degree(false, 12) [equality, right ≤ left]
  ⟨[(12, -3), (76, 1), (144, 1), (145, 1), (146, 1), (147, 1)], 0⟩,
  -- 45 matrix[224] lower · Q9ProfileRows.opposite_degree(false, 12) [equality, right ≤ left]
  ⟨[(44, -3), (76, 1), (115, 1), (130, 1), (148, 1), (153, 1)], 0⟩,
  -- 46 matrix[233] upper · Q9ProfileRows.edge_source(false, 12, 2)
  ⟨[(12, -1), (146, 1)], 0⟩,
  -- 47 matrix[237] upper · Q9ProfileRows.edge_source(false, 12, 3)
  ⟨[(12, -1), (147, 1)], 0⟩,
  -- 48 matrix[241] upper · Q9ProfileRows.chosen_degree(false, 13) [equality, left ≤ right]
  ⟨[(13, 3), (77, -1), (148, -1), (149, -1), (150, -1), (151, -1)], 0⟩,
  -- 49 matrix[244] upper · Q9ProfileRows.edge_target(false, 13, 0)
  ⟨[(44, -1), (148, 1)], 0⟩,
  -- 50 matrix[252] upper · Q9ProfileRows.edge_target(false, 13, 2)
  ⟨[(41, -1), (150, 1)], 0⟩,
  -- 51 matrix[256] upper · Q9ProfileRows.edge_target(false, 13, 3)
  ⟨[(37, -1), (151, 1)], 0⟩,
  -- 52 matrix[259] upper · Q9ProfileRows.chosen_degree(false, 14) [equality, left ≤ right]
  ⟨[(14, 3), (78, -1), (152, -1), (153, -1), (154, -1), (155, -1)], 0⟩,
  -- 53 matrix[266] upper · Q9ProfileRows.edge_target(false, 14, 1)
  ⟨[(44, -1), (153, 1)], 0⟩,
  -- 54 matrix[270] upper · Q9ProfileRows.edge_target(false, 14, 2)
  ⟨[(42, -1), (154, 1)], 0⟩,
  -- 55 matrix[274] upper · Q9ProfileRows.edge_target(false, 14, 3)
  ⟨[(38, -1), (155, 1)], 0⟩,
  -- 56 matrix[277] lower · Q9ProfileRows.chosen_degree(false, 15) [equality, right ≤ left]
  ⟨[(15, -3), (79, 1), (156, 1), (157, 1), (158, 1), (159, 1)], 0⟩,
  -- 57 matrix[278] lower · Q9ProfileRows.opposite_degree(false, 15) [equality, right ≤ left]
  ⟨[(47, -3), (79, 1), (127, 1), (142, 1), (149, 1), (152, 1)], 0⟩,
  -- 58 matrix[295] lower · Q9ProfileRows.chosen_sum(true) [equality, right ≤ left]
  ⟨[(16, -1), (17, -1), (18, -1), (19, -1), (20, -1), (21, -1), (22, -1), (23, -1), (24, -1), (25, -1), (26, -1), (27, -1), (28, -1), (29, -1), (30, -1), (31, -1), (225, 3)], 0⟩,
  -- 59 matrix[296] lower · Q9ProfileRows.opposite_sum(true) [equality, right ≤ left]
  ⟨[(48, -1), (49, -1), (50, -1), (51, -1), (52, -1), (53, -1), (54, -1), (55, -1), (56, -1), (57, -1), (58, -1), (59, -1), (60, -1), (61, -1), (62, -1), (63, -1), (225, 3)], 0⟩,
  -- 60 matrix[590] lower · Q9ProfileRows.direction_sum() [equality, right ≤ left]
  ⟨[(224, -1), (225, -1)], -43⟩,
  -- 61 matrix[595] upper · Q9ProfileRows.mixed_one_hot(1) [equality, left ≤ right]
  ⟨[(226, 1), (227, 1), (228, 1), (229, 1), (230, 1), (231, 1), (232, 1), (233, 1), (234, 1), (235, 1)], 1⟩,
  -- 62 matrix[596] upper · Q9ProfileRows.mixed_chosen(false, 1) [equality, left ≤ right]
  ⟨[(1, 1), (226, -1), (227, -1), (228, -1), (229, -1), (230, -1), (231, -2), (232, -2), (233, -3), (234, -4), (235, -5)], 0⟩,
  -- 63 matrix[597] upper · Q9ProfileRows.mixed_chosen(true, 1) [equality, left ≤ right]
  ⟨[(17, 1), (226, -1), (227, -2), (228, -3), (229, -4), (230, -5), (231, -1), (232, -2), (233, -1), (234, -1), (235, -1)], 0⟩,
  -- 64 matrix[600] upper · Q9ProfileRows.mixed_one_hot(2) [equality, left ≤ right]
  ⟨[(236, 1), (237, 1), (238, 1), (239, 1), (240, 1), (241, 1), (242, 1), (243, 1), (244, 1), (245, 1)], 1⟩,
  -- 65 matrix[601] upper · Q9ProfileRows.mixed_chosen(false, 2) [equality, left ≤ right]
  ⟨[(2, 1), (236, -1), (237, -1), (238, -1), (239, -1), (240, -1), (241, -2), (242, -2), (243, -3), (244, -4), (245, -5)], 0⟩,
  -- 66 matrix[602] upper · Q9ProfileRows.mixed_chosen(true, 2) [equality, left ≤ right]
  ⟨[(18, 1), (236, -1), (237, -2), (238, -3), (239, -4), (240, -5), (241, -1), (242, -2), (243, -1), (244, -1), (245, -1)], 0⟩,
  -- 67 matrix[604] upper · Q9ProfileRows.total_cap(3)
  ⟨[(3, 1), (19, 1), (35, 1), (51, 1)], 17⟩,
  -- 68 matrix[608] upper · Q9ProfileRows.mixed_one_hot(4) [equality, left ≤ right]
  ⟨[(246, 1), (247, 1), (248, 1), (249, 1), (250, 1), (251, 1), (252, 1), (253, 1), (254, 1), (255, 1)], 1⟩,
  -- 69 matrix[609] upper · Q9ProfileRows.mixed_chosen(false, 4) [equality, left ≤ right]
  ⟨[(4, 1), (246, -1), (247, -1), (248, -1), (249, -1), (250, -1), (251, -2), (252, -2), (253, -3), (254, -4), (255, -5)], 0⟩,
  -- 70 matrix[610] upper · Q9ProfileRows.mixed_chosen(true, 4) [equality, left ≤ right]
  ⟨[(20, 1), (246, -1), (247, -2), (248, -3), (249, -4), (250, -5), (251, -1), (252, -2), (253, -1), (254, -1), (255, -1)], 0⟩,
  -- 71 matrix[612] upper · Q9ProfileRows.total_cap(5)
  ⟨[(5, 1), (21, 1), (37, 1), (53, 1)], 17⟩,
  -- 72 matrix[615] upper · Q9ProfileRows.total_cap(6)
  ⟨[(6, 1), (22, 1), (38, 1), (54, 1)], 17⟩,
  -- 73 matrix[619] upper · Q9ProfileRows.mixed_one_hot(7) [equality, left ≤ right]
  ⟨[(256, 1), (257, 1), (258, 1), (259, 1), (260, 1), (261, 1), (262, 1), (263, 1), (264, 1), (265, 1)], 1⟩,
  -- 74 matrix[620] upper · Q9ProfileRows.mixed_chosen(false, 7) [equality, left ≤ right]
  ⟨[(7, 1), (256, -1), (257, -1), (258, -1), (259, -1), (260, -1), (261, -2), (262, -2), (263, -3), (264, -4), (265, -5)], 0⟩,
  -- 75 matrix[621] upper · Q9ProfileRows.mixed_chosen(true, 7) [equality, left ≤ right]
  ⟨[(23, 1), (256, -1), (257, -2), (258, -3), (259, -4), (260, -5), (261, -1), (262, -2), (263, -1), (264, -1), (265, -1)], 0⟩,
  -- 76 matrix[624] upper · Q9ProfileRows.mixed_one_hot(8) [equality, left ≤ right]
  ⟨[(266, 1), (267, 1), (268, 1), (269, 1), (270, 1), (271, 1), (272, 1), (273, 1), (274, 1), (275, 1)], 1⟩,
  -- 77 matrix[625] upper · Q9ProfileRows.mixed_chosen(false, 8) [equality, left ≤ right]
  ⟨[(8, 1), (266, -1), (267, -1), (268, -1), (269, -1), (270, -1), (271, -2), (272, -2), (273, -3), (274, -4), (275, -5)], 0⟩,
  -- 78 matrix[626] upper · Q9ProfileRows.mixed_chosen(true, 8) [equality, left ≤ right]
  ⟨[(24, 1), (266, -1), (267, -2), (268, -3), (269, -4), (270, -5), (271, -1), (272, -2), (273, -1), (274, -1), (275, -1)], 0⟩,
  -- 79 matrix[628] upper · Q9ProfileRows.total_cap(9)
  ⟨[(9, 1), (25, 1), (41, 1), (57, 1)], 17⟩,
  -- 80 matrix[631] upper · Q9ProfileRows.total_cap(10)
  ⟨[(10, 1), (26, 1), (42, 1), (58, 1)], 17⟩,
  -- 81 matrix[635] upper · Q9ProfileRows.mixed_one_hot(11) [equality, left ≤ right]
  ⟨[(276, 1), (277, 1), (278, 1), (279, 1), (280, 1), (281, 1), (282, 1), (283, 1), (284, 1), (285, 1)], 1⟩,
  -- 82 matrix[636] upper · Q9ProfileRows.mixed_chosen(false, 11) [equality, left ≤ right]
  ⟨[(11, 1), (276, -1), (277, -1), (278, -1), (279, -1), (280, -1), (281, -2), (282, -2), (283, -3), (284, -4), (285, -5)], 0⟩,
  -- 83 matrix[637] upper · Q9ProfileRows.mixed_chosen(true, 11) [equality, left ≤ right]
  ⟨[(27, 1), (276, -1), (277, -2), (278, -3), (279, -4), (280, -5), (281, -1), (282, -2), (283, -1), (284, -1), (285, -1)], 0⟩,
  -- 84 matrix[639] upper · Q9ProfileRows.total_cap(12)
  ⟨[(12, 1), (28, 1), (44, 1), (60, 1)], 17⟩,
  -- 85 matrix[643] upper · Q9ProfileRows.mixed_one_hot(13) [equality, left ≤ right]
  ⟨[(286, 1), (287, 1), (288, 1), (289, 1), (290, 1), (291, 1), (292, 1), (293, 1), (294, 1), (295, 1)], 1⟩,
  -- 86 matrix[644] upper · Q9ProfileRows.mixed_chosen(false, 13) [equality, left ≤ right]
  ⟨[(13, 1), (286, -1), (287, -1), (288, -1), (289, -1), (290, -1), (291, -2), (292, -2), (293, -3), (294, -4), (295, -5)], 0⟩,
  -- 87 matrix[645] upper · Q9ProfileRows.mixed_chosen(true, 13) [equality, left ≤ right]
  ⟨[(29, 1), (286, -1), (287, -2), (288, -3), (289, -4), (290, -5), (291, -1), (292, -2), (293, -1), (294, -1), (295, -1)], 0⟩,
  -- 88 matrix[648] upper · Q9ProfileRows.mixed_one_hot(14) [equality, left ≤ right]
  ⟨[(296, 1), (297, 1), (298, 1), (299, 1), (300, 1), (301, 1), (302, 1), (303, 1), (304, 1), (305, 1)], 1⟩,
  -- 89 matrix[649] upper · Q9ProfileRows.mixed_chosen(false, 14) [equality, left ≤ right]
  ⟨[(14, 1), (296, -1), (297, -1), (298, -1), (299, -1), (300, -1), (301, -2), (302, -2), (303, -3), (304, -4), (305, -5)], 0⟩,
  -- 90 matrix[650] upper · Q9ProfileRows.mixed_chosen(true, 14) [equality, left ≤ right]
  ⟨[(30, 1), (296, -1), (297, -2), (298, -3), (299, -4), (300, -5), (301, -1), (302, -2), (303, -1), (304, -1), (305, -1)], 0⟩,
  -- 91 matrix[652] upper · Q9ProfileRows.total_cap(15)
  ⟨[(15, 1), (31, 1), (47, 1), (63, 1)], 17⟩,
  -- 92 matrix[653] upper · Q9ProfileRows.exposed_joint_cap(true, 15)
  ⟨[(15, 2), (31, 2), (47, 1), (63, 1)], 29⟩,
  -- 93 matrix[660] upper · Q9ProfileRows.exposure_link(true, 3, 1)
  ⟨[(235, 1), (307, -1)], 0⟩,
  -- 94 matrix[661] upper · Q9ProfileRows.exposure_link(true, 3, 0)
  ⟨[(245, 1), (307, -1)], 0⟩,
  -- 95 matrix[664] upper · Q9ProfileRows.exposure_cap(true, 3)
  ⟨[(19, 1), (307, 6)], 14⟩,
  -- 96 matrix[665] upper · Q9ProfileRows.exposure_link(true, 5, 2)
  ⟨[(235, 1), (308, -1)], 0⟩,
  -- 97 matrix[669] upper · Q9ProfileRows.exposure_cap(true, 5)
  ⟨[(21, 1), (308, 6)], 14⟩,
  -- 98 matrix[670] upper · Q9ProfileRows.exposure_link(true, 6, 2)
  ⟨[(245, 1), (309, -1)], 0⟩,
  -- 99 matrix[671] upper · Q9ProfileRows.exposure_link(true, 6, 1)
  ⟨[(255, 1), (309, -1)], 0⟩,
  -- 100 matrix[674] upper · Q9ProfileRows.exposure_cap(true, 6)
  ⟨[(22, 1), (309, 6)], 14⟩,
  -- 101 matrix[675] upper · Q9ProfileRows.exposure_link(true, 9, 0)
  ⟨[(275, 1), (310, -1)], 0⟩,
  -- 102 matrix[679] upper · Q9ProfileRows.exposure_cap(true, 9)
  ⟨[(25, 1), (310, 6)], 14⟩,
  -- 103 matrix[680] upper · Q9ProfileRows.exposure_link(true, 10, 1)
  ⟨[(275, 1), (311, -1)], 0⟩,
  -- 104 matrix[681] upper · Q9ProfileRows.exposure_link(true, 10, 3)
  ⟨[(245, 1), (311, -1)], 0⟩,
  -- 105 matrix[684] upper · Q9ProfileRows.exposure_cap(true, 10)
  ⟨[(26, 1), (311, 6)], 14⟩,
  -- 106 matrix[686] upper · Q9ProfileRows.exposure_link(true, 12, 3)
  ⟨[(255, 1), (312, -1)], 0⟩,
  -- 107 matrix[689] upper · Q9ProfileRows.exposure_cap(true, 12)
  ⟨[(28, 1), (312, 6)], 14⟩,
  -- 108 matrix[708] upper · Q9ProfileRows.midpoint_caps.2(0, 3, 2, 1, 0)
  ⟨[(0, 2), (2, 2), (3, 2), (16, 2), (18, 2), (19, 2), (32, 1), (34, 1), (35, 1), (48, 1), (50, 1), (51, 1)], 76⟩,
  -- 109 matrix[709] upper · Q9ProfileRows.midpoint_caps.2(0, 5, 1, 0, 2)
  ⟨[(0, 2), (1, 2), (5, 2), (16, 2), (17, 2), (21, 2), (32, 1), (33, 1), (37, 1), (48, 1), (49, 1), (53, 1)], 76⟩,
  -- 110 matrix[712] upper · Q9ProfileRows.midpoint_caps.2(0, 6, 4, 2, 1)
  ⟨[(0, 2), (4, 2), (6, 2), (16, 2), (20, 2), (22, 2), (32, 1), (36, 1), (38, 1), (48, 1), (52, 1), (54, 1)], 76⟩,
  -- 111 matrix[713] upper · Q9ProfileRows.midpoint_caps.2(0, 9, 8, 3, 0)
  ⟨[(0, 2), (8, 2), (9, 2), (16, 2), (24, 2), (25, 2), (32, 1), (40, 1), (41, 1), (48, 1), (56, 1), (57, 1)], 76⟩,
  -- 112 matrix[911] upper · Q9ProfileRows.mixed_free_selector(false, 1)
  ⟨[(1, -3), (65, 1), (235, 3)], 0⟩,
  -- 113 matrix[912] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 1)
  ⟨[(49, 1), (226, -9), (227, -9), (228, -9), (229, -9), (230, -9), (231, -8), (232, -8), (233, -7), (234, -3), (235, -3)], 0⟩,
  -- 114 matrix[915] upper · Q9ProfileRows.mixed_free_selector(false, 2)
  ⟨[(2, -3), (66, 1), (245, 3)], 0⟩,
  -- 115 matrix[916] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 2)
  ⟨[(50, 1), (236, -9), (237, -9), (238, -9), (239, -9), (240, -9), (241, -8), (242, -8), (243, -7), (244, -3), (245, -3)], 0⟩,
  -- 116 matrix[919] upper · Q9ProfileRows.mixed_free_selector(false, 4)
  ⟨[(4, -3), (68, 1), (255, 3)], 0⟩,
  -- 117 matrix[920] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 4)
  ⟨[(52, 1), (246, -9), (247, -9), (248, -9), (249, -9), (250, -9), (251, -8), (252, -8), (253, -7), (254, -3), (255, -3)], 0⟩,
  -- 118 matrix[924] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 7)
  ⟨[(55, 1), (256, -9), (257, -9), (258, -9), (259, -9), (260, -9), (261, -8), (262, -8), (263, -7), (264, -3), (265, -3)], 0⟩,
  -- 119 matrix[927] upper · Q9ProfileRows.mixed_free_selector(false, 8)
  ⟨[(8, -3), (72, 1), (275, 3)], 0⟩,
  -- 120 matrix[928] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 8)
  ⟨[(56, 1), (266, -9), (267, -9), (268, -9), (269, -9), (270, -9), (271, -8), (272, -8), (273, -7), (274, -3), (275, -3)], 0⟩,
  -- 121 matrix[932] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 11)
  ⟨[(59, 1), (276, -9), (277, -9), (278, -9), (279, -9), (280, -9), (281, -8), (282, -8), (283, -7), (284, -3), (285, -3)], 0⟩,
  -- 122 matrix[936] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 13)
  ⟨[(61, 1), (286, -9), (287, -9), (288, -9), (289, -9), (290, -9), (291, -8), (292, -8), (293, -7), (294, -3), (295, -3)], 0⟩,
  -- 123 matrix[940] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 14)
  ⟨[(62, 1), (296, -9), (297, -9), (298, -9), (299, -9), (300, -9), (301, -8), (302, -8), (303, -7), (304, -3), (305, -3)], 0⟩,
  -- 124 matrix[944] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.2(false, 0, 0)
  ⟨[(0, 2), (32, 1), (48, 2)], 29⟩,
  -- 125 matrix[1149] upper · Q9ProfileRows.mixed_free_selector(true, 7)
  ⟨[(23, -3), (87, 1), (260, 3)], 0⟩,
  -- 126 matrix[1152] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 7)
  ⟨[(55, 2), (87, -1), (260, 32)], 32⟩,
  -- 127 matrix[1157] upper · Q9ProfileRows.mixed_free_selector(true, 11)
  ⟨[(27, -3), (91, 1), (280, 3)], 0⟩,
  -- 128 matrix[1160] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 11)
  ⟨[(59, 2), (91, -1), (280, 32)], 32⟩,
  -- 129 matrix[1161] upper · Q9ProfileRows.mixed_free_selector(true, 13)
  ⟨[(29, -3), (93, 1), (290, 3)], 0⟩,
  -- 130 matrix[1164] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 13)
  ⟨[(61, 2), (93, -1), (290, 32)], 32⟩,
  -- 131 matrix[1165] upper · Q9ProfileRows.mixed_free_selector(true, 14)
  ⟨[(30, -3), (94, 1), (300, 3)], 0⟩,
  -- 132 matrix[1168] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 14)
  ⟨[(62, 2), (94, -1), (300, 32)], 32⟩,
  -- 133 matrix[1182] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.2(true, 15, 0)
  ⟨[(31, 2), (47, 2), (63, 1)], 29⟩,
  -- 134 root lower column 67 · Q9ProfileRows.eval_nonneg for .free false 3
  ⟨[(67, -1)], 0⟩,
  -- 135 root lower column 69 · Q9ProfileRows.eval_nonneg for .free false 5
  ⟨[(69, -1)], 0⟩,
  -- 136 root lower column 70 · Q9ProfileRows.eval_nonneg for .free false 6
  ⟨[(70, -1)], 0⟩,
  -- 137 root lower column 71 · Q9ProfileRows.eval_nonneg for .free false 7
  ⟨[(71, -1)], 0⟩,
  -- 138 root lower column 73 · Q9ProfileRows.eval_nonneg for .free false 9
  ⟨[(73, -1)], 0⟩,
  -- 139 root lower column 74 · Q9ProfileRows.eval_nonneg for .free false 10
  ⟨[(74, -1)], 0⟩,
  -- 140 root lower column 75 · Q9ProfileRows.eval_nonneg for .free false 11
  ⟨[(75, -1)], 0⟩,
  -- 141 root lower column 76 · Q9ProfileRows.eval_nonneg for .free false 12
  ⟨[(76, -1)], 0⟩,
  -- 142 root lower column 77 · Q9ProfileRows.eval_nonneg for .free false 13
  ⟨[(77, -1)], 0⟩,
  -- 143 root lower column 78 · Q9ProfileRows.eval_nonneg for .free false 14
  ⟨[(78, -1)], 0⟩,
  -- 144 root lower column 79 · Q9ProfileRows.eval_nonneg for .free false 15
  ⟨[(79, -1)], 0⟩,
  -- 145 root lower column 224 · Q9ProfileRows.direction_lower for .direction false
  ⟨[(224, -1)], -11⟩,
  -- 146 root lower column 226 · Q9ProfileRows.eval_nonneg for .mix 1 1 1
  ⟨[(226, -1)], 0⟩,
  -- 147 root lower column 227 · Q9ProfileRows.eval_nonneg for .mix 1 1 2
  ⟨[(227, -1)], 0⟩,
  -- 148 root lower column 228 · Q9ProfileRows.eval_nonneg for .mix 1 1 3
  ⟨[(228, -1)], 0⟩,
  -- 149 root lower column 229 · Q9ProfileRows.eval_nonneg for .mix 1 1 4
  ⟨[(229, -1)], 0⟩,
  -- 150 root lower column 231 · Q9ProfileRows.eval_nonneg for .mix 1 2 1
  ⟨[(231, -1)], 0⟩,
  -- 151 root lower column 232 · Q9ProfileRows.eval_nonneg for .mix 1 2 2
  ⟨[(232, -1)], 0⟩,
  -- 152 root lower column 234 · Q9ProfileRows.eval_nonneg for .mix 1 4 1
  ⟨[(234, -1)], 0⟩,
  -- 153 root lower column 236 · Q9ProfileRows.eval_nonneg for .mix 2 1 1
  ⟨[(236, -1)], 0⟩,
  -- 154 root lower column 237 · Q9ProfileRows.eval_nonneg for .mix 2 1 2
  ⟨[(237, -1)], 0⟩,
  -- 155 root lower column 238 · Q9ProfileRows.eval_nonneg for .mix 2 1 3
  ⟨[(238, -1)], 0⟩,
  -- 156 root lower column 239 · Q9ProfileRows.eval_nonneg for .mix 2 1 4
  ⟨[(239, -1)], 0⟩,
  -- 157 root lower column 241 · Q9ProfileRows.eval_nonneg for .mix 2 2 1
  ⟨[(241, -1)], 0⟩,
  -- 158 root lower column 242 · Q9ProfileRows.eval_nonneg for .mix 2 2 2
  ⟨[(242, -1)], 0⟩,
  -- 159 root lower column 244 · Q9ProfileRows.eval_nonneg for .mix 2 4 1
  ⟨[(244, -1)], 0⟩,
  -- 160 root lower column 246 · Q9ProfileRows.eval_nonneg for .mix 4 1 1
  ⟨[(246, -1)], 0⟩,
  -- 161 root lower column 247 · Q9ProfileRows.eval_nonneg for .mix 4 1 2
  ⟨[(247, -1)], 0⟩,
  -- 162 root lower column 248 · Q9ProfileRows.eval_nonneg for .mix 4 1 3
  ⟨[(248, -1)], 0⟩,
  -- 163 root lower column 249 · Q9ProfileRows.eval_nonneg for .mix 4 1 4
  ⟨[(249, -1)], 0⟩,
  -- 164 root lower column 251 · Q9ProfileRows.eval_nonneg for .mix 4 2 1
  ⟨[(251, -1)], 0⟩,
  -- 165 root lower column 252 · Q9ProfileRows.eval_nonneg for .mix 4 2 2
  ⟨[(252, -1)], 0⟩,
  -- 166 root lower column 254 · Q9ProfileRows.eval_nonneg for .mix 4 4 1
  ⟨[(254, -1)], 0⟩,
  -- 167 root lower column 256 · Q9ProfileRows.eval_nonneg for .mix 7 1 1
  ⟨[(256, -1)], 0⟩,
  -- 168 root lower column 257 · Q9ProfileRows.eval_nonneg for .mix 7 1 2
  ⟨[(257, -1)], 0⟩,
  -- 169 root lower column 258 · Q9ProfileRows.eval_nonneg for .mix 7 1 3
  ⟨[(258, -1)], 0⟩,
  -- 170 root lower column 261 · Q9ProfileRows.eval_nonneg for .mix 7 2 1
  ⟨[(261, -1)], 0⟩,
  -- 171 root lower column 262 · Q9ProfileRows.eval_nonneg for .mix 7 2 2
  ⟨[(262, -1)], 0⟩,
  -- 172 root lower column 263 · Q9ProfileRows.eval_nonneg for .mix 7 3 1
  ⟨[(263, -1)], 0⟩,
  -- 173 root lower column 264 · Q9ProfileRows.eval_nonneg for .mix 7 4 1
  ⟨[(264, -1)], 0⟩,
  -- 174 root lower column 266 · Q9ProfileRows.eval_nonneg for .mix 8 1 1
  ⟨[(266, -1)], 0⟩,
  -- 175 root lower column 267 · Q9ProfileRows.eval_nonneg for .mix 8 1 2
  ⟨[(267, -1)], 0⟩,
  -- 176 root lower column 268 · Q9ProfileRows.eval_nonneg for .mix 8 1 3
  ⟨[(268, -1)], 0⟩,
  -- 177 root lower column 269 · Q9ProfileRows.eval_nonneg for .mix 8 1 4
  ⟨[(269, -1)], 0⟩,
  -- 178 root lower column 271 · Q9ProfileRows.eval_nonneg for .mix 8 2 1
  ⟨[(271, -1)], 0⟩,
  -- 179 root lower column 272 · Q9ProfileRows.eval_nonneg for .mix 8 2 2
  ⟨[(272, -1)], 0⟩,
  -- 180 root lower column 274 · Q9ProfileRows.eval_nonneg for .mix 8 4 1
  ⟨[(274, -1)], 0⟩,
  -- 181 root lower column 276 · Q9ProfileRows.eval_nonneg for .mix 11 1 1
  ⟨[(276, -1)], 0⟩,
  -- 182 root lower column 277 · Q9ProfileRows.eval_nonneg for .mix 11 1 2
  ⟨[(277, -1)], 0⟩,
  -- 183 root lower column 278 · Q9ProfileRows.eval_nonneg for .mix 11 1 3
  ⟨[(278, -1)], 0⟩,
  -- 184 root lower column 281 · Q9ProfileRows.eval_nonneg for .mix 11 2 1
  ⟨[(281, -1)], 0⟩,
  -- 185 root lower column 282 · Q9ProfileRows.eval_nonneg for .mix 11 2 2
  ⟨[(282, -1)], 0⟩,
  -- 186 root lower column 283 · Q9ProfileRows.eval_nonneg for .mix 11 3 1
  ⟨[(283, -1)], 0⟩,
  -- 187 root lower column 284 · Q9ProfileRows.eval_nonneg for .mix 11 4 1
  ⟨[(284, -1)], 0⟩,
  -- 188 root lower column 286 · Q9ProfileRows.eval_nonneg for .mix 13 1 1
  ⟨[(286, -1)], 0⟩,
  -- 189 root lower column 287 · Q9ProfileRows.eval_nonneg for .mix 13 1 2
  ⟨[(287, -1)], 0⟩,
  -- 190 root lower column 288 · Q9ProfileRows.eval_nonneg for .mix 13 1 3
  ⟨[(288, -1)], 0⟩,
  -- 191 root lower column 291 · Q9ProfileRows.eval_nonneg for .mix 13 2 1
  ⟨[(291, -1)], 0⟩,
  -- 192 root lower column 292 · Q9ProfileRows.eval_nonneg for .mix 13 2 2
  ⟨[(292, -1)], 0⟩,
  -- 193 root lower column 293 · Q9ProfileRows.eval_nonneg for .mix 13 3 1
  ⟨[(293, -1)], 0⟩,
  -- 194 root lower column 294 · Q9ProfileRows.eval_nonneg for .mix 13 4 1
  ⟨[(294, -1)], 0⟩,
  -- 195 root lower column 296 · Q9ProfileRows.eval_nonneg for .mix 14 1 1
  ⟨[(296, -1)], 0⟩,
  -- 196 root lower column 297 · Q9ProfileRows.eval_nonneg for .mix 14 1 2
  ⟨[(297, -1)], 0⟩,
  -- 197 root lower column 298 · Q9ProfileRows.eval_nonneg for .mix 14 1 3
  ⟨[(298, -1)], 0⟩,
  -- 198 root lower column 301 · Q9ProfileRows.eval_nonneg for .mix 14 2 1
  ⟨[(301, -1)], 0⟩,
  -- 199 root lower column 302 · Q9ProfileRows.eval_nonneg for .mix 14 2 2
  ⟨[(302, -1)], 0⟩,
  -- 200 root lower column 303 · Q9ProfileRows.eval_nonneg for .mix 14 3 1
  ⟨[(303, -1)], 0⟩,
  -- 201 root lower column 304 · Q9ProfileRows.eval_nonneg for .mix 14 4 1
  ⟨[(304, -1)], 0⟩,
  -- 202 root upper column 3 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 3
  ⟨[(3, 1)], 0⟩,
  -- 203 root upper column 5 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 5
  ⟨[(5, 1)], 0⟩,
  -- 204 root upper column 6 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 6
  ⟨[(6, 1)], 0⟩,
  -- 205 root upper column 9 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 9
  ⟨[(9, 1)], 0⟩,
  -- 206 root upper column 10 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 10
  ⟨[(10, 1)], 0⟩,
  -- 207 root upper column 12 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 12
  ⟨[(12, 1)], 0⟩,
  -- 208 root upper column 15 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 15
  ⟨[(15, 1)], 0⟩,
  -- 209 root upper column 16 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 0
  ⟨[(16, 1)], 0⟩
]

private def certificate : Refutation 314 :=
  (.combination [
    (0, 11997), (1, 447), (2, 1184), (3, 1184), (4, 1184), (5, 1184),
    (6, 1631), (7, 1184), (8, 3882), (9, 3882), (10, 3882), (11, 3882),
    (12, 1067), (13, 1067), (14, 1184), (15, 1184), (16, 1067), (17, 1067),
    (18, 1067), (19, 1184), (20, 1184), (21, 1067), (22, 1067), (23, 1184),
    (24, 1184), (25, 1067), (26, 1067), (27, 414), (28, 414), (29, 414),
    (30, 414), (31, 1067), (32, 1184), (33, 1184), (34, 1067), (35, 1067),
    (36, 1184), (37, 1184), (38, 1067), (39, 1067), (40, 414), (41, 414),
    (42, 414), (43, 414), (44, 1184), (45, 1184), (46, 1067), (47, 1067),
    (48, 414), (49, 414), (50, 414), (51, 414), (52, 414), (53, 414),
    (54, 414), (55, 414), (56, 1184), (57, 1598), (58, 5760), (59, 4380),
    (60, 30420), (61, 67776), (62, 12495), (63, 4398), (64, 67776), (65, 12495),
    (66, 4398), (67, 3699), (68, 67776), (69, 12495), (70, 4398), (71, 3699),
    (72, 3699), (73, 72135), (74, 10755), (75, 6300), (76, 67776), (77, 12495),
    (78, 4398), (79, 3699), (80, 4380), (81, 72135), (82, 10755), (83, 6300),
    (84, 4380), (85, 72135), (86, 10755), (87, 6300), (88, 72135), (89, 10755),
    (90, 6300), (91, 3000), (92, 966), (93, 4140), (94, 54), (95, 699),
    (96, 4194), (97, 699), (98, 4140), (99, 54), (100, 699), (101, 4194),
    (102, 699), (103, 4140), (104, 4140), (105, 1380), (106, 8280), (107, 1380),
    (108, 681), (109, 681), (110, 681), (111, 681), (112, 620), (113, 3699),
    (114, 620), (115, 3699), (116, 620), (117, 3699), (118, 4020), (119, 620),
    (120, 3699), (121, 4020), (122, 4020), (123, 4020), (124, 828), (125, 180),
    (126, 180), (127, 180), (128, 180), (129, 180), (130, 180), (131, 180),
    (132, 180), (133, 414), (134, 2815), (135, 2815), (136, 2815), (137, 33),
    (138, 2815), (139, 2815), (140, 33), (141, 2815), (142, 33), (143, 33),
    (144, 3229), (145, 8072), (146, 17592), (147, 13194), (148, 8796), (149, 4398),
    (150, 8796), (151, 4398), (152, 2301), (153, 17592), (154, 13194), (155, 8796),
    (156, 4398), (157, 8796), (158, 4398), (159, 2301), (160, 17592), (161, 13194),
    (162, 8796), (163, 4398), (164, 8796), (165, 4398), (166, 2301), (167, 18900),
    (168, 12600), (169, 6300), (170, 12165), (171, 5865), (172, 5430), (173, 10755),
    (174, 17592), (175, 13194), (176, 8796), (177, 4398), (178, 8796), (179, 4398),
    (180, 2301), (181, 18900), (182, 12600), (183, 6300), (184, 12165), (185, 5865),
    (186, 5430), (187, 10755), (188, 18900), (189, 12600), (190, 6300), (191, 12165),
    (192, 5865), (193, 5430), (194, 10755), (195, 18900), (196, 12600), (197, 6300),
    (198, 12165), (199, 5865), (200, 5430), (201, 10755), (202, 12622), (203, 12622),
    (204, 12622), (205, 12622), (206, 13303), (207, 13303), (208, 10617), (209, 312)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem checked : check rows certificate = true := by decide +kernel

private theorem no_profile (x : Fin 314 → ℤ) (h : ∀ r ∈ rows, lhs x r ≤ r.rhs) : False :=
  false_of_checked x rows certificate checked h

open D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
open Q9DisconnectedRowCatalogue

def layout : Bool → Finset Q9MonochromaticProfiles.Mask
  | false => {0}
  | true => {3, 5, 6, 9, 10, 12, 15}

private def exposures : List (Bool × Q9MonochromaticProfiles.Mask) := [(false, 0), (true, 3), (true, 5), (true, 6), (true, 9), (true, 10), (true, 12), (true, 15)]

private def columns : Vector Q9ProfileRows.Variable 314 :=
  ⟨profileColumns layout exposures, by decide +kernel⟩

private def specs : List Spec := [
  .chosenSum false true,
  .freeSum false false,
  .edgeSum false 0 true,
  .edgeSum false 1 true,
  .edgeSum false 2 true,
  .edgeSum false 3 true,
  .chosenDegree false 0 false,
  .oppositeDegree false 0 true,
  .edgeTarget false 0 0,
  .edgeTarget false 0 1,
  .edgeTarget false 0 2,
  .edgeTarget false 0 3,
  .oppositeDegree false 1 false,
  .oppositeDegree false 2 false,
  .chosenDegree false 3 true,
  .oppositeDegree false 3 true,
  .edgeSource false 3 0,
  .edgeSource false 3 1,
  .oppositeDegree false 4 false,
  .chosenDegree false 5 true,
  .oppositeDegree false 5 true,
  .edgeSource false 5 0,
  .edgeSource false 5 2,
  .chosenDegree false 6 true,
  .oppositeDegree false 6 true,
  .edgeSource false 6 1,
  .edgeSource false 6 2,
  .chosenDegree false 7 false,
  .edgeTarget false 7 0,
  .edgeTarget false 7 1,
  .edgeTarget false 7 2,
  .oppositeDegree false 8 false,
  .chosenDegree false 9 true,
  .oppositeDegree false 9 true,
  .edgeSource false 9 0,
  .edgeSource false 9 3,
  .chosenDegree false 10 true,
  .oppositeDegree false 10 true,
  .edgeSource false 10 1,
  .edgeSource false 10 3,
  .chosenDegree false 11 false,
  .edgeTarget false 11 0,
  .edgeTarget false 11 1,
  .edgeTarget false 11 3,
  .chosenDegree false 12 true,
  .oppositeDegree false 12 true,
  .edgeSource false 12 2,
  .edgeSource false 12 3,
  .chosenDegree false 13 false,
  .edgeTarget false 13 0,
  .edgeTarget false 13 2,
  .edgeTarget false 13 3,
  .chosenDegree false 14 false,
  .edgeTarget false 14 1,
  .edgeTarget false 14 2,
  .edgeTarget false 14 3,
  .chosenDegree false 15 true,
  .oppositeDegree false 15 true,
  .chosenSum true true,
  .oppositeSum true true,
  .directionSum true,
  .mixedOneHot 1 false,
  .mixedChosen false 1 false,
  .mixedChosen true 1 false,
  .mixedOneHot 2 false,
  .mixedChosen false 2 false,
  .mixedChosen true 2 false,
  .totalCap 3,
  .mixedOneHot 4 false,
  .mixedChosen false 4 false,
  .mixedChosen true 4 false,
  .totalCap 5,
  .totalCap 6,
  .mixedOneHot 7 false,
  .mixedChosen false 7 false,
  .mixedChosen true 7 false,
  .mixedOneHot 8 false,
  .mixedChosen false 8 false,
  .mixedChosen true 8 false,
  .totalCap 9,
  .totalCap 10,
  .mixedOneHot 11 false,
  .mixedChosen false 11 false,
  .mixedChosen true 11 false,
  .totalCap 12,
  .mixedOneHot 13 false,
  .mixedChosen false 13 false,
  .mixedChosen true 13 false,
  .mixedOneHot 14 false,
  .mixedChosen false 14 false,
  .mixedChosen true 14 false,
  .totalCap 15,
  .exposedJoint true 15,
  .exposureLink true 3 1,
  .exposureLink true 3 0,
  .exposureCap true 3,
  .exposureLink true 5 2,
  .exposureCap true 5,
  .exposureLink true 6 2,
  .exposureLink true 6 1,
  .exposureCap true 6,
  .exposureLink true 9 0,
  .exposureCap true 9,
  .exposureLink true 10 1,
  .exposureLink true 10 3,
  .exposureCap true 10,
  .exposureLink true 12 3,
  .exposureCap true 12,
  .midpointJoint 0 3 2 1 0,
  .midpointJoint 0 5 1 0 2,
  .midpointJoint 0 6 4 2 1,
  .midpointJoint 0 9 8 3 0,
  .mixedFree false 1,
  .receiver false 1,
  .mixedFree false 2,
  .receiver false 2,
  .mixedFree false 4,
  .receiver false 4,
  .receiver false 7,
  .mixedFree false 8,
  .receiver false 8,
  .receiver false 11,
  .receiver false 13,
  .receiver false 14,
  .exposedForeign false 0 0,
  .mixedFree true 7,
  .mixedFiveOpposite true 7,
  .mixedFree true 11,
  .mixedFiveOpposite true 11,
  .mixedFree true 13,
  .mixedFiveOpposite true 13,
  .mixedFree true 14,
  .mixedFiveOpposite true 14,
  .exposedForeign true 15 0,
  .nonneg (.free false 3),
  .nonneg (.free false 5),
  .nonneg (.free false 6),
  .nonneg (.free false 7),
  .nonneg (.free false 9),
  .nonneg (.free false 10),
  .nonneg (.free false 11),
  .nonneg (.free false 12),
  .nonneg (.free false 13),
  .nonneg (.free false 14),
  .nonneg (.free false 15),
  .directionLower false,
  .nonneg (.mix 1 1 1),
  .nonneg (.mix 1 1 2),
  .nonneg (.mix 1 1 3),
  .nonneg (.mix 1 1 4),
  .nonneg (.mix 1 2 1),
  .nonneg (.mix 1 2 2),
  .nonneg (.mix 1 4 1),
  .nonneg (.mix 2 1 1),
  .nonneg (.mix 2 1 2),
  .nonneg (.mix 2 1 3),
  .nonneg (.mix 2 1 4),
  .nonneg (.mix 2 2 1),
  .nonneg (.mix 2 2 2),
  .nonneg (.mix 2 4 1),
  .nonneg (.mix 4 1 1),
  .nonneg (.mix 4 1 2),
  .nonneg (.mix 4 1 3),
  .nonneg (.mix 4 1 4),
  .nonneg (.mix 4 2 1),
  .nonneg (.mix 4 2 2),
  .nonneg (.mix 4 4 1),
  .nonneg (.mix 7 1 1),
  .nonneg (.mix 7 1 2),
  .nonneg (.mix 7 1 3),
  .nonneg (.mix 7 2 1),
  .nonneg (.mix 7 2 2),
  .nonneg (.mix 7 3 1),
  .nonneg (.mix 7 4 1),
  .nonneg (.mix 8 1 1),
  .nonneg (.mix 8 1 2),
  .nonneg (.mix 8 1 3),
  .nonneg (.mix 8 1 4),
  .nonneg (.mix 8 2 1),
  .nonneg (.mix 8 2 2),
  .nonneg (.mix 8 4 1),
  .nonneg (.mix 11 1 1),
  .nonneg (.mix 11 1 2),
  .nonneg (.mix 11 1 3),
  .nonneg (.mix 11 2 1),
  .nonneg (.mix 11 2 2),
  .nonneg (.mix 11 3 1),
  .nonneg (.mix 11 4 1),
  .nonneg (.mix 13 1 1),
  .nonneg (.mix 13 1 2),
  .nonneg (.mix 13 1 3),
  .nonneg (.mix 13 2 1),
  .nonneg (.mix 13 2 2),
  .nonneg (.mix 13 3 1),
  .nonneg (.mix 13 4 1),
  .nonneg (.mix 14 1 1),
  .nonneg (.mix 14 1 2),
  .nonneg (.mix 14 1 3),
  .nonneg (.mix 14 2 1),
  .nonneg (.mix 14 2 2),
  .nonneg (.mix 14 3 1),
  .nonneg (.mix 14 4 1),
  .chosenZero false 3,
  .chosenZero false 5,
  .chosenZero false 6,
  .chosenZero false 9,
  .chosenZero false 10,
  .chosenZero false 12,
  .chosenZero false 15,
  .chosenZero true 0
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

end Q9DisconnectedEightReplay58
