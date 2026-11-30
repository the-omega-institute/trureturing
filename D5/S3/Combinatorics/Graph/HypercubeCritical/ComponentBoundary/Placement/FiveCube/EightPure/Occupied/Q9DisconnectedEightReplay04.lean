/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/EightPure/Occupied/Q9DisconnectedEightReplay04
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact integer refutation for a disconnected eight-pure representative. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9IntegerProfileReplay
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9DisconnectedRowCatalogue

-- Generated from disconnected-exact.jsonl line 4 by generate.py.
-- Pure false masks [0, 1, 2, 3, 4, 5, 10] and pure true masks [15].
-- Row comments name the source and its explicit colour, mask and axis arguments.
-- Lean checks the annotations against the exact sparse rows and layout.

/-! Verified row and integer certificates for a transverse orbit representative. -/

set_option autoImplicit false

namespace Q9DisconnectedEightReplay04
open D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9IntegerProfileReplay

private def rows : List (Row 314) := [
  -- 0 matrix[0] lower · Q9ProfileRows.chosen_sum(false) [equality, right ≤ left]
  ⟨[(0, -1), (1, -1), (2, -1), (3, -1), (4, -1), (5, -1), (6, -1), (7, -1), (8, -1), (9, -1), (10, -1), (11, -1), (12, -1), (13, -1), (14, -1), (15, -1), (224, 3)], 0⟩,
  -- 1 matrix[1] lower · Q9ProfileRows.opposite_sum(false) [equality, right ≤ left]
  ⟨[(32, -1), (33, -1), (34, -1), (35, -1), (36, -1), (37, -1), (38, -1), (39, -1), (40, -1), (41, -1), (42, -1), (43, -1), (44, -1), (45, -1), (46, -1), (47, -1), (224, 3)], 0⟩,
  -- 2 matrix[6] upper · Q9ProfileRows.edge_sum(false, 3) [equality, left ≤ right]
  ⟨[(99, 1), (103, 1), (107, 1), (111, 1), (115, 1), (119, 1), (123, 1), (127, 1), (131, 1), (135, 1), (139, 1), (143, 1), (147, 1), (151, 1), (155, 1), (159, 1), (224, -1)], 0⟩,
  -- 3 matrix[7] upper · Q9ProfileRows.chosen_degree(false, 0) [equality, left ≤ right]
  ⟨[(0, 3), (64, -1), (96, -1), (97, -1), (98, -1), (99, -1)], 0⟩,
  -- 4 matrix[8] lower · Q9ProfileRows.opposite_degree(false, 0) [equality, right ≤ left]
  ⟨[(32, -3), (64, 1), (100, 1), (105, 1), (114, 1), (131, 1)], 0⟩,
  -- 5 matrix[25] upper · Q9ProfileRows.chosen_degree(false, 1) [equality, left ≤ right]
  ⟨[(1, 3), (65, -1), (100, -1), (101, -1), (102, -1), (103, -1)], 0⟩,
  -- 6 matrix[26] lower · Q9ProfileRows.opposite_degree(false, 1) [equality, right ≤ left]
  ⟨[(33, -3), (65, 1), (96, 1), (109, 1), (118, 1), (135, 1)], 0⟩,
  -- 7 matrix[43] upper · Q9ProfileRows.chosen_degree(false, 2) [equality, left ≤ right]
  ⟨[(2, 3), (66, -1), (104, -1), (105, -1), (106, -1), (107, -1)], 0⟩,
  -- 8 matrix[44] lower · Q9ProfileRows.opposite_degree(false, 2) [equality, right ≤ left]
  ⟨[(34, -3), (66, 1), (97, 1), (108, 1), (122, 1), (139, 1)], 0⟩,
  -- 9 matrix[54] upper · Q9ProfileRows.edge_target(false, 2, 2)
  ⟨[(38, -1), (106, 1)], 0⟩,
  -- 10 matrix[61] upper · Q9ProfileRows.chosen_degree(false, 3) [equality, left ≤ right]
  ⟨[(3, 3), (67, -1), (108, -1), (109, -1), (110, -1), (111, -1)], 0⟩,
  -- 11 matrix[62] lower · Q9ProfileRows.opposite_degree(false, 3) [equality, right ≤ left]
  ⟨[(35, -3), (67, 1), (101, 1), (104, 1), (126, 1), (143, 1)], 0⟩,
  -- 12 matrix[72] upper · Q9ProfileRows.edge_target(false, 3, 2)
  ⟨[(39, -1), (110, 1)], 0⟩,
  -- 13 matrix[79] upper · Q9ProfileRows.chosen_degree(false, 4) [equality, left ≤ right]
  ⟨[(4, 3), (68, -1), (112, -1), (113, -1), (114, -1), (115, -1)], 0⟩,
  -- 14 matrix[80] lower · Q9ProfileRows.opposite_degree(false, 4) [equality, right ≤ left]
  ⟨[(36, -3), (68, 1), (98, 1), (116, 1), (121, 1), (147, 1)], 0⟩,
  -- 15 matrix[86] upper · Q9ProfileRows.edge_target(false, 4, 1)
  ⟨[(38, -1), (113, 1)], 0⟩,
  -- 16 matrix[97] upper · Q9ProfileRows.chosen_degree(false, 5) [equality, left ≤ right]
  ⟨[(5, 3), (69, -1), (116, -1), (117, -1), (118, -1), (119, -1)], 0⟩,
  -- 17 matrix[98] lower · Q9ProfileRows.opposite_degree(false, 5) [equality, right ≤ left]
  ⟨[(37, -3), (69, 1), (102, 1), (112, 1), (125, 1), (151, 1)], 0⟩,
  -- 18 matrix[104] upper · Q9ProfileRows.edge_target(false, 5, 1)
  ⟨[(39, -1), (117, 1)], 0⟩,
  -- 19 matrix[115] upper · Q9ProfileRows.chosen_degree(false, 6) [equality, left ≤ right]
  ⟨[(6, 3), (70, -1), (120, -1), (121, -1), (122, -1), (123, -1)], 0⟩,
  -- 20 matrix[116] lower · Q9ProfileRows.opposite_degree(false, 6) [equality, right ≤ left]
  ⟨[(38, -3), (70, 1), (106, 1), (113, 1), (124, 1), (155, 1)], 0⟩,
  -- 21 matrix[133] upper · Q9ProfileRows.chosen_degree(false, 7) [equality, left ≤ right]
  ⟨[(7, 3), (71, -1), (124, -1), (125, -1), (126, -1), (127, -1)], 0⟩,
  -- 22 matrix[134] lower · Q9ProfileRows.opposite_degree(false, 7) [equality, right ≤ left]
  ⟨[(39, -3), (71, 1), (110, 1), (117, 1), (120, 1), (159, 1)], 0⟩,
  -- 23 matrix[295] lower · Q9ProfileRows.chosen_sum(true) [equality, right ≤ left]
  ⟨[(16, -1), (17, -1), (18, -1), (19, -1), (20, -1), (21, -1), (22, -1), (23, -1), (24, -1), (25, -1), (26, -1), (27, -1), (28, -1), (29, -1), (30, -1), (31, -1), (225, 3)], 0⟩,
  -- 24 matrix[296] lower · Q9ProfileRows.opposite_sum(true) [equality, right ≤ left]
  ⟨[(48, -1), (49, -1), (50, -1), (51, -1), (52, -1), (53, -1), (54, -1), (55, -1), (56, -1), (57, -1), (58, -1), (59, -1), (60, -1), (61, -1), (62, -1), (63, -1), (225, 3)], 0⟩,
  -- 25 matrix[301] lower · Q9ProfileRows.edge_sum(true, 3) [equality, right ≤ left]
  ⟨[(163, -1), (167, -1), (171, -1), (175, -1), (179, -1), (183, -1), (187, -1), (191, -1), (195, -1), (199, -1), (203, -1), (207, -1), (211, -1), (215, -1), (219, -1), (223, -1), (225, 1)], 0⟩,
  -- 26 matrix[316] upper · Q9ProfileRows.edge_source(true, 0, 3)
  ⟨[(16, -1), (163, 1)], 0⟩,
  -- 27 matrix[334] upper · Q9ProfileRows.edge_source(true, 1, 3)
  ⟨[(17, -1), (167, 1)], 0⟩,
  -- 28 matrix[348] upper · Q9ProfileRows.edge_source(true, 2, 2)
  ⟨[(18, -1), (170, 1)], 0⟩,
  -- 29 matrix[352] upper · Q9ProfileRows.edge_source(true, 2, 3)
  ⟨[(18, -1), (171, 1)], 0⟩,
  -- 30 matrix[366] upper · Q9ProfileRows.edge_source(true, 3, 2)
  ⟨[(19, -1), (174, 1)], 0⟩,
  -- 31 matrix[370] upper · Q9ProfileRows.edge_source(true, 3, 3)
  ⟨[(19, -1), (175, 1)], 0⟩,
  -- 32 matrix[380] upper · Q9ProfileRows.edge_source(true, 4, 1)
  ⟨[(20, -1), (177, 1)], 0⟩,
  -- 33 matrix[388] upper · Q9ProfileRows.edge_source(true, 4, 3)
  ⟨[(20, -1), (179, 1)], 0⟩,
  -- 34 matrix[398] upper · Q9ProfileRows.edge_source(true, 5, 1)
  ⟨[(21, -1), (181, 1)], 0⟩,
  -- 35 matrix[406] upper · Q9ProfileRows.edge_source(true, 5, 3)
  ⟨[(21, -1), (183, 1)], 0⟩,
  -- 36 matrix[410] lower · Q9ProfileRows.chosen_degree(true, 6) [equality, right ≤ left]
  ⟨[(22, -3), (86, 1), (184, 1), (185, 1), (186, 1), (187, 1)], 0⟩,
  -- 37 matrix[411] upper · Q9ProfileRows.opposite_degree(true, 6) [equality, left ≤ right]
  ⟨[(54, 3), (86, -1), (170, -1), (177, -1), (188, -1), (219, -1)], 0⟩,
  -- 38 matrix[428] lower · Q9ProfileRows.chosen_degree(true, 7) [equality, right ≤ left]
  ⟨[(23, -3), (87, 1), (188, 1), (189, 1), (190, 1), (191, 1)], 0⟩,
  -- 39 matrix[429] upper · Q9ProfileRows.opposite_degree(true, 7) [equality, left ≤ right]
  ⟨[(55, 3), (87, -1), (174, -1), (181, -1), (184, -1), (223, -1)], 0⟩,
  -- 40 matrix[461] upper · Q9ProfileRows.edge_target(true, 8, 3)
  ⟨[(48, -1), (195, 1)], 0⟩,
  -- 41 matrix[479] upper · Q9ProfileRows.edge_target(true, 9, 3)
  ⟨[(49, -1), (199, 1)], 0⟩,
  -- 42 matrix[497] upper · Q9ProfileRows.edge_target(true, 10, 3)
  ⟨[(50, -1), (203, 1)], 0⟩,
  -- 43 matrix[515] upper · Q9ProfileRows.edge_target(true, 11, 3)
  ⟨[(51, -1), (207, 1)], 0⟩,
  -- 44 matrix[533] upper · Q9ProfileRows.edge_target(true, 12, 3)
  ⟨[(52, -1), (211, 1)], 0⟩,
  -- 45 matrix[551] upper · Q9ProfileRows.edge_target(true, 13, 3)
  ⟨[(53, -1), (215, 1)], 0⟩,
  -- 46 matrix[569] upper · Q9ProfileRows.edge_target(true, 14, 3)
  ⟨[(54, -1), (219, 1)], 0⟩,
  -- 47 matrix[587] upper · Q9ProfileRows.edge_target(true, 15, 3)
  ⟨[(55, -1), (223, 1)], 0⟩,
  -- 48 matrix[590] lower · Q9ProfileRows.direction_sum() [equality, right ≤ left]
  ⟨[(224, -1), (225, -1)], -43⟩,
  -- 49 matrix[591] upper · Q9ProfileRows.total_cap(0)
  ⟨[(0, 1), (16, 1), (32, 1), (48, 1)], 17⟩,
  -- 50 matrix[594] upper · Q9ProfileRows.total_cap(1)
  ⟨[(1, 1), (17, 1), (33, 1), (49, 1)], 17⟩,
  -- 51 matrix[597] upper · Q9ProfileRows.total_cap(2)
  ⟨[(2, 1), (18, 1), (34, 1), (50, 1)], 17⟩,
  -- 52 matrix[600] upper · Q9ProfileRows.total_cap(3)
  ⟨[(3, 1), (19, 1), (35, 1), (51, 1)], 17⟩,
  -- 53 matrix[603] upper · Q9ProfileRows.total_cap(4)
  ⟨[(4, 1), (20, 1), (36, 1), (52, 1)], 17⟩,
  -- 54 matrix[606] upper · Q9ProfileRows.total_cap(5)
  ⟨[(5, 1), (21, 1), (37, 1), (53, 1)], 17⟩,
  -- 55 matrix[610] upper · Q9ProfileRows.mixed_one_hot(6) [equality, left ≤ right]
  ⟨[(226, 1), (227, 1), (228, 1), (229, 1), (230, 1), (231, 1), (232, 1), (233, 1), (234, 1), (235, 1)], 1⟩,
  -- 56 matrix[611] upper · Q9ProfileRows.mixed_chosen(false, 6) [equality, left ≤ right]
  ⟨[(6, 1), (226, -1), (227, -1), (228, -1), (229, -1), (230, -1), (231, -2), (232, -2), (233, -3), (234, -4), (235, -5)], 0⟩,
  -- 57 matrix[612] upper · Q9ProfileRows.mixed_chosen(true, 6) [equality, left ≤ right]
  ⟨[(22, 1), (226, -1), (227, -2), (228, -3), (229, -4), (230, -5), (231, -1), (232, -2), (233, -1), (234, -1), (235, -1)], 0⟩,
  -- 58 matrix[613] upper · Q9ProfileRows.mixed_opposite_cap(6)
  ⟨[(38, 1), (54, 1), (226, -15), (227, -14), (228, -13), (229, -11), (230, -9), (231, -14), (232, -13), (233, -13), (234, -11), (235, -9)], 0⟩,
  -- 59 matrix[615] upper · Q9ProfileRows.mixed_one_hot(7) [equality, left ≤ right]
  ⟨[(236, 1), (237, 1), (238, 1), (239, 1), (240, 1), (241, 1), (242, 1), (243, 1), (244, 1), (245, 1)], 1⟩,
  -- 60 matrix[616] upper · Q9ProfileRows.mixed_chosen(false, 7) [equality, left ≤ right]
  ⟨[(7, 1), (236, -1), (237, -1), (238, -1), (239, -1), (240, -1), (241, -2), (242, -2), (243, -3), (244, -4), (245, -5)], 0⟩,
  -- 61 matrix[617] upper · Q9ProfileRows.mixed_chosen(true, 7) [equality, left ≤ right]
  ⟨[(23, 1), (236, -1), (237, -2), (238, -3), (239, -4), (240, -5), (241, -1), (242, -2), (243, -1), (244, -1), (245, -1)], 0⟩,
  -- 62 matrix[618] upper · Q9ProfileRows.mixed_opposite_cap(7)
  ⟨[(39, 1), (55, 1), (236, -15), (237, -14), (238, -13), (239, -11), (240, -9), (241, -14), (242, -13), (243, -13), (244, -11), (245, -9)], 0⟩,
  -- 63 matrix[620] upper · Q9ProfileRows.mixed_one_hot(8) [equality, left ≤ right]
  ⟨[(246, 1), (247, 1), (248, 1), (249, 1), (250, 1), (251, 1), (252, 1), (253, 1), (254, 1), (255, 1)], 1⟩,
  -- 64 matrix[621] upper · Q9ProfileRows.mixed_chosen(false, 8) [equality, left ≤ right]
  ⟨[(8, 1), (246, -1), (247, -1), (248, -1), (249, -1), (250, -1), (251, -2), (252, -2), (253, -3), (254, -4), (255, -5)], 0⟩,
  -- 65 matrix[622] upper · Q9ProfileRows.mixed_chosen(true, 8) [equality, left ≤ right]
  ⟨[(24, 1), (246, -1), (247, -2), (248, -3), (249, -4), (250, -5), (251, -1), (252, -2), (253, -1), (254, -1), (255, -1)], 0⟩,
  -- 66 matrix[623] upper · Q9ProfileRows.mixed_opposite_cap(8)
  ⟨[(40, 1), (56, 1), (246, -15), (247, -14), (248, -13), (249, -11), (250, -9), (251, -14), (252, -13), (253, -13), (254, -11), (255, -9)], 0⟩,
  -- 67 matrix[625] upper · Q9ProfileRows.mixed_one_hot(9) [equality, left ≤ right]
  ⟨[(256, 1), (257, 1), (258, 1), (259, 1), (260, 1), (261, 1), (262, 1), (263, 1), (264, 1), (265, 1)], 1⟩,
  -- 68 matrix[626] upper · Q9ProfileRows.mixed_chosen(false, 9) [equality, left ≤ right]
  ⟨[(9, 1), (256, -1), (257, -1), (258, -1), (259, -1), (260, -1), (261, -2), (262, -2), (263, -3), (264, -4), (265, -5)], 0⟩,
  -- 69 matrix[627] upper · Q9ProfileRows.mixed_chosen(true, 9) [equality, left ≤ right]
  ⟨[(25, 1), (256, -1), (257, -2), (258, -3), (259, -4), (260, -5), (261, -1), (262, -2), (263, -1), (264, -1), (265, -1)], 0⟩,
  -- 70 matrix[628] upper · Q9ProfileRows.mixed_opposite_cap(9)
  ⟨[(41, 1), (57, 1), (256, -15), (257, -14), (258, -13), (259, -11), (260, -9), (261, -14), (262, -13), (263, -13), (264, -11), (265, -9)], 0⟩,
  -- 71 matrix[633] upper · Q9ProfileRows.mixed_one_hot(11) [equality, left ≤ right]
  ⟨[(266, 1), (267, 1), (268, 1), (269, 1), (270, 1), (271, 1), (272, 1), (273, 1), (274, 1), (275, 1)], 1⟩,
  -- 72 matrix[634] upper · Q9ProfileRows.mixed_chosen(false, 11) [equality, left ≤ right]
  ⟨[(11, 1), (266, -1), (267, -1), (268, -1), (269, -1), (270, -1), (271, -2), (272, -2), (273, -3), (274, -4), (275, -5)], 0⟩,
  -- 73 matrix[635] upper · Q9ProfileRows.mixed_chosen(true, 11) [equality, left ≤ right]
  ⟨[(27, 1), (266, -1), (267, -2), (268, -3), (269, -4), (270, -5), (271, -1), (272, -2), (273, -1), (274, -1), (275, -1)], 0⟩,
  -- 74 matrix[636] upper · Q9ProfileRows.mixed_opposite_cap(11)
  ⟨[(43, 1), (59, 1), (266, -15), (267, -14), (268, -13), (269, -11), (270, -9), (271, -14), (272, -13), (273, -13), (274, -11), (275, -9)], 0⟩,
  -- 75 matrix[638] upper · Q9ProfileRows.mixed_one_hot(12) [equality, left ≤ right]
  ⟨[(276, 1), (277, 1), (278, 1), (279, 1), (280, 1), (281, 1), (282, 1), (283, 1), (284, 1), (285, 1)], 1⟩,
  -- 76 matrix[639] upper · Q9ProfileRows.mixed_chosen(false, 12) [equality, left ≤ right]
  ⟨[(12, 1), (276, -1), (277, -1), (278, -1), (279, -1), (280, -1), (281, -2), (282, -2), (283, -3), (284, -4), (285, -5)], 0⟩,
  -- 77 matrix[640] upper · Q9ProfileRows.mixed_chosen(true, 12) [equality, left ≤ right]
  ⟨[(28, 1), (276, -1), (277, -2), (278, -3), (279, -4), (280, -5), (281, -1), (282, -2), (283, -1), (284, -1), (285, -1)], 0⟩,
  -- 78 matrix[641] upper · Q9ProfileRows.mixed_opposite_cap(12)
  ⟨[(44, 1), (60, 1), (276, -15), (277, -14), (278, -13), (279, -11), (280, -9), (281, -14), (282, -13), (283, -13), (284, -11), (285, -9)], 0⟩,
  -- 79 matrix[643] upper · Q9ProfileRows.mixed_one_hot(13) [equality, left ≤ right]
  ⟨[(286, 1), (287, 1), (288, 1), (289, 1), (290, 1), (291, 1), (292, 1), (293, 1), (294, 1), (295, 1)], 1⟩,
  -- 80 matrix[644] upper · Q9ProfileRows.mixed_chosen(false, 13) [equality, left ≤ right]
  ⟨[(13, 1), (286, -1), (287, -1), (288, -1), (289, -1), (290, -1), (291, -2), (292, -2), (293, -3), (294, -4), (295, -5)], 0⟩,
  -- 81 matrix[645] upper · Q9ProfileRows.mixed_chosen(true, 13) [equality, left ≤ right]
  ⟨[(29, 1), (286, -1), (287, -2), (288, -3), (289, -4), (290, -5), (291, -1), (292, -2), (293, -1), (294, -1), (295, -1)], 0⟩,
  -- 82 matrix[646] upper · Q9ProfileRows.mixed_opposite_cap(13)
  ⟨[(45, 1), (61, 1), (286, -15), (287, -14), (288, -13), (289, -11), (290, -9), (291, -14), (292, -13), (293, -13), (294, -11), (295, -9)], 0⟩,
  -- 83 matrix[690] upper · Q9ProfileRows.midpoint_caps.2(10, 15, 14, 2, 0)
  ⟨[(10, 2), (14, 2), (15, 2), (26, 2), (30, 2), (31, 2), (42, 1), (46, 1), (47, 1), (58, 1), (62, 1), (63, 1)], 76⟩,
  -- 84 matrix[1128] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 6)
  ⟨[(38, 1), (226, -9), (227, -8), (228, -7), (229, -3), (230, -3), (231, -9), (232, -8), (233, -9), (234, -9), (235, -9)], 0⟩,
  -- 85 matrix[1132] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 7)
  ⟨[(39, 1), (236, -9), (237, -8), (238, -7), (239, -3), (240, -3), (241, -9), (242, -8), (243, -9), (244, -9), (245, -9)], 0⟩,
  -- 86 root lower column 48 · Q9ProfileRows.eval_nonneg for .opposite true 0
  ⟨[(48, -1)], 0⟩,
  -- 87 root lower column 49 · Q9ProfileRows.eval_nonneg for .opposite true 1
  ⟨[(49, -1)], 0⟩,
  -- 88 root lower column 50 · Q9ProfileRows.eval_nonneg for .opposite true 2
  ⟨[(50, -1)], 0⟩,
  -- 89 root lower column 51 · Q9ProfileRows.eval_nonneg for .opposite true 3
  ⟨[(51, -1)], 0⟩,
  -- 90 root lower column 52 · Q9ProfileRows.eval_nonneg for .opposite true 4
  ⟨[(52, -1)], 0⟩,
  -- 91 root lower column 53 · Q9ProfileRows.eval_nonneg for .opposite true 5
  ⟨[(53, -1)], 0⟩,
  -- 92 root lower column 121 · Q9ProfileRows.eval_nonneg for .edge false 6 1
  ⟨[(121, -1)], 0⟩,
  -- 93 root lower column 122 · Q9ProfileRows.eval_nonneg for .edge false 6 2
  ⟨[(122, -1)], 0⟩,
  -- 94 root lower column 123 · Q9ProfileRows.eval_nonneg for .edge false 6 3
  ⟨[(123, -1)], 0⟩,
  -- 95 root lower column 125 · Q9ProfileRows.eval_nonneg for .edge false 7 1
  ⟨[(125, -1)], 0⟩,
  -- 96 root lower column 126 · Q9ProfileRows.eval_nonneg for .edge false 7 2
  ⟨[(126, -1)], 0⟩,
  -- 97 root lower column 127 · Q9ProfileRows.eval_nonneg for .edge false 7 3
  ⟨[(127, -1)], 0⟩,
  -- 98 root lower column 131 · Q9ProfileRows.eval_nonneg for .edge false 8 3
  ⟨[(131, -1)], 0⟩,
  -- 99 root lower column 135 · Q9ProfileRows.eval_nonneg for .edge false 9 3
  ⟨[(135, -1)], 0⟩,
  -- 100 root lower column 139 · Q9ProfileRows.eval_nonneg for .edge false 10 3
  ⟨[(139, -1)], 0⟩,
  -- 101 root lower column 143 · Q9ProfileRows.eval_nonneg for .edge false 11 3
  ⟨[(143, -1)], 0⟩,
  -- 102 root lower column 147 · Q9ProfileRows.eval_nonneg for .edge false 12 3
  ⟨[(147, -1)], 0⟩,
  -- 103 root lower column 151 · Q9ProfileRows.eval_nonneg for .edge false 13 3
  ⟨[(151, -1)], 0⟩,
  -- 104 root lower column 155 · Q9ProfileRows.eval_nonneg for .edge false 14 3
  ⟨[(155, -1)], 0⟩,
  -- 105 root lower column 159 · Q9ProfileRows.eval_nonneg for .edge false 15 3
  ⟨[(159, -1)], 0⟩,
  -- 106 root lower column 185 · Q9ProfileRows.eval_nonneg for .edge true 6 1
  ⟨[(185, -1)], 0⟩,
  -- 107 root lower column 186 · Q9ProfileRows.eval_nonneg for .edge true 6 2
  ⟨[(186, -1)], 0⟩,
  -- 108 root lower column 189 · Q9ProfileRows.eval_nonneg for .edge true 7 1
  ⟨[(189, -1)], 0⟩,
  -- 109 root lower column 190 · Q9ProfileRows.eval_nonneg for .edge true 7 2
  ⟨[(190, -1)], 0⟩,
  -- 110 root lower column 225 · Q9ProfileRows.direction_lower for .direction true
  ⟨[(225, -1)], -11⟩,
  -- 111 root lower column 226 · Q9ProfileRows.eval_nonneg for .mix 6 1 1
  ⟨[(226, -1)], 0⟩,
  -- 112 root lower column 227 · Q9ProfileRows.eval_nonneg for .mix 6 1 2
  ⟨[(227, -1)], 0⟩,
  -- 113 root lower column 229 · Q9ProfileRows.eval_nonneg for .mix 6 1 4
  ⟨[(229, -1)], 0⟩,
  -- 114 root lower column 231 · Q9ProfileRows.eval_nonneg for .mix 6 2 1
  ⟨[(231, -1)], 0⟩,
  -- 115 root lower column 232 · Q9ProfileRows.eval_nonneg for .mix 6 2 2
  ⟨[(232, -1)], 0⟩,
  -- 116 root lower column 233 · Q9ProfileRows.eval_nonneg for .mix 6 3 1
  ⟨[(233, -1)], 0⟩,
  -- 117 root lower column 234 · Q9ProfileRows.eval_nonneg for .mix 6 4 1
  ⟨[(234, -1)], 0⟩,
  -- 118 root lower column 236 · Q9ProfileRows.eval_nonneg for .mix 7 1 1
  ⟨[(236, -1)], 0⟩,
  -- 119 root lower column 237 · Q9ProfileRows.eval_nonneg for .mix 7 1 2
  ⟨[(237, -1)], 0⟩,
  -- 120 root lower column 239 · Q9ProfileRows.eval_nonneg for .mix 7 1 4
  ⟨[(239, -1)], 0⟩,
  -- 121 root lower column 241 · Q9ProfileRows.eval_nonneg for .mix 7 2 1
  ⟨[(241, -1)], 0⟩,
  -- 122 root lower column 242 · Q9ProfileRows.eval_nonneg for .mix 7 2 2
  ⟨[(242, -1)], 0⟩,
  -- 123 root lower column 243 · Q9ProfileRows.eval_nonneg for .mix 7 3 1
  ⟨[(243, -1)], 0⟩,
  -- 124 root lower column 244 · Q9ProfileRows.eval_nonneg for .mix 7 4 1
  ⟨[(244, -1)], 0⟩,
  -- 125 root lower column 246 · Q9ProfileRows.eval_nonneg for .mix 8 1 1
  ⟨[(246, -1)], 0⟩,
  -- 126 root lower column 247 · Q9ProfileRows.eval_nonneg for .mix 8 1 2
  ⟨[(247, -1)], 0⟩,
  -- 127 root lower column 251 · Q9ProfileRows.eval_nonneg for .mix 8 2 1
  ⟨[(251, -1)], 0⟩,
  -- 128 root lower column 256 · Q9ProfileRows.eval_nonneg for .mix 9 1 1
  ⟨[(256, -1)], 0⟩,
  -- 129 root lower column 257 · Q9ProfileRows.eval_nonneg for .mix 9 1 2
  ⟨[(257, -1)], 0⟩,
  -- 130 root lower column 261 · Q9ProfileRows.eval_nonneg for .mix 9 2 1
  ⟨[(261, -1)], 0⟩,
  -- 131 root lower column 266 · Q9ProfileRows.eval_nonneg for .mix 11 1 1
  ⟨[(266, -1)], 0⟩,
  -- 132 root lower column 267 · Q9ProfileRows.eval_nonneg for .mix 11 1 2
  ⟨[(267, -1)], 0⟩,
  -- 133 root lower column 271 · Q9ProfileRows.eval_nonneg for .mix 11 2 1
  ⟨[(271, -1)], 0⟩,
  -- 134 root lower column 276 · Q9ProfileRows.eval_nonneg for .mix 12 1 1
  ⟨[(276, -1)], 0⟩,
  -- 135 root lower column 277 · Q9ProfileRows.eval_nonneg for .mix 12 1 2
  ⟨[(277, -1)], 0⟩,
  -- 136 root lower column 281 · Q9ProfileRows.eval_nonneg for .mix 12 2 1
  ⟨[(281, -1)], 0⟩,
  -- 137 root lower column 286 · Q9ProfileRows.eval_nonneg for .mix 13 1 1
  ⟨[(286, -1)], 0⟩,
  -- 138 root lower column 287 · Q9ProfileRows.eval_nonneg for .mix 13 1 2
  ⟨[(287, -1)], 0⟩,
  -- 139 root lower column 291 · Q9ProfileRows.eval_nonneg for .mix 13 2 1
  ⟨[(291, -1)], 0⟩,
  -- 140 root upper column 16 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 0
  ⟨[(16, 1)], 0⟩,
  -- 141 root upper column 17 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 1
  ⟨[(17, 1)], 0⟩,
  -- 142 root upper column 18 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 2
  ⟨[(18, 1)], 0⟩,
  -- 143 root upper column 19 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 3
  ⟨[(19, 1)], 0⟩,
  -- 144 root upper column 20 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 4
  ⟨[(20, 1)], 0⟩,
  -- 145 root upper column 21 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 5
  ⟨[(21, 1)], 0⟩
]

private def certificate : Refutation 314 :=
  (.combination [
    (0, 60), (1, 30), (2, 5), (3, 5), (4, 5), (5, 5),
    (6, 5), (7, 5), (8, 5), (9, 3), (10, 5), (11, 5),
    (12, 3), (13, 5), (14, 5), (15, 3), (16, 5), (17, 5),
    (18, 3), (19, 2), (20, 2), (21, 2), (22, 2), (23, 60),
    (24, 30), (25, 8), (26, 8), (27, 8), (28, 8), (29, 8),
    (30, 8), (31, 8), (32, 8), (33, 8), (34, 8), (35, 8),
    (36, 8), (37, 8), (38, 8), (39, 8), (40, 8), (41, 8),
    (42, 8), (43, 8), (44, 8), (45, 8), (46, 16), (47, 16),
    (48, 265), (49, 45), (50, 45), (51, 45), (52, 45), (53, 45),
    (54, 45), (55, 732), (56, 54), (57, 84), (58, 22), (59, 732),
    (60, 54), (61, 84), (62, 22), (63, 630), (64, 60), (65, 60),
    (66, 30), (67, 630), (68, 60), (69, 60), (70, 30), (71, 630),
    (72, 60), (73, 60), (74, 30), (75, 630), (76, 60), (77, 60),
    (78, 30), (79, 630), (80, 60), (81, 60), (82, 30), (83, 30),
    (84, 20), (85, 20), (86, 7), (87, 7), (88, 7), (89, 7),
    (90, 7), (91, 7), (92, 3), (93, 3), (94, 3), (95, 3),
    (96, 3), (97, 3), (98, 10), (99, 10), (100, 10), (101, 10),
    (102, 10), (103, 10), (104, 7), (105, 7), (106, 8), (107, 8),
    (108, 8), (109, 8), (110, 13), (111, 84), (112, 42), (113, 40),
    (114, 52), (115, 10), (116, 20), (117, 10), (118, 84), (119, 42),
    (120, 40), (121, 52), (122, 10), (123, 20), (124, 10), (125, 60),
    (126, 30), (127, 30), (128, 60), (129, 30), (130, 30), (131, 60),
    (132, 30), (133, 30), (134, 60), (135, 30), (136, 30), (137, 60),
    (138, 30), (139, 30), (140, 23), (141, 23), (142, 31), (143, 31),
    (144, 31), (145, 31)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem checked : check rows certificate = true := by decide +kernel

private theorem no_profile (x : Fin 314 → ℤ) (h : ∀ r ∈ rows, lhs x r ≤ r.rhs) : False :=
  false_of_checked x rows certificate checked h

open D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
open Q9DisconnectedRowCatalogue

def layout : Bool → Finset Q9MonochromaticProfiles.Mask
  | false => {0, 1, 2, 3, 4, 5, 10}
  | true => {15}

private def exposures : List (Bool × Q9MonochromaticProfiles.Mask) := [(false, 0), (false, 1), (false, 2), (false, 3), (false, 4), (false, 5), (false, 10), (true, 15)]

private def columns : Vector Q9ProfileRows.Variable 314 :=
  ⟨profileColumns layout exposures, by decide +kernel⟩

private def specs : List Spec := [
  .chosenSum false true,
  .oppositeSum false true,
  .edgeSum false 3 false,
  .chosenDegree false 0 false,
  .oppositeDegree false 0 true,
  .chosenDegree false 1 false,
  .oppositeDegree false 1 true,
  .chosenDegree false 2 false,
  .oppositeDegree false 2 true,
  .edgeTarget false 2 2,
  .chosenDegree false 3 false,
  .oppositeDegree false 3 true,
  .edgeTarget false 3 2,
  .chosenDegree false 4 false,
  .oppositeDegree false 4 true,
  .edgeTarget false 4 1,
  .chosenDegree false 5 false,
  .oppositeDegree false 5 true,
  .edgeTarget false 5 1,
  .chosenDegree false 6 false,
  .oppositeDegree false 6 true,
  .chosenDegree false 7 false,
  .oppositeDegree false 7 true,
  .chosenSum true true,
  .oppositeSum true true,
  .edgeSum true 3 true,
  .edgeSource true 0 3,
  .edgeSource true 1 3,
  .edgeSource true 2 2,
  .edgeSource true 2 3,
  .edgeSource true 3 2,
  .edgeSource true 3 3,
  .edgeSource true 4 1,
  .edgeSource true 4 3,
  .edgeSource true 5 1,
  .edgeSource true 5 3,
  .chosenDegree true 6 true,
  .oppositeDegree true 6 false,
  .chosenDegree true 7 true,
  .oppositeDegree true 7 false,
  .edgeTarget true 8 3,
  .edgeTarget true 9 3,
  .edgeTarget true 10 3,
  .edgeTarget true 11 3,
  .edgeTarget true 12 3,
  .edgeTarget true 13 3,
  .edgeTarget true 14 3,
  .edgeTarget true 15 3,
  .directionSum true,
  .totalCap 0,
  .totalCap 1,
  .totalCap 2,
  .totalCap 3,
  .totalCap 4,
  .totalCap 5,
  .mixedOneHot 6 false,
  .mixedChosen false 6 false,
  .mixedChosen true 6 false,
  .mixedOpposite 6,
  .mixedOneHot 7 false,
  .mixedChosen false 7 false,
  .mixedChosen true 7 false,
  .mixedOpposite 7,
  .mixedOneHot 8 false,
  .mixedChosen false 8 false,
  .mixedChosen true 8 false,
  .mixedOpposite 8,
  .mixedOneHot 9 false,
  .mixedChosen false 9 false,
  .mixedChosen true 9 false,
  .mixedOpposite 9,
  .mixedOneHot 11 false,
  .mixedChosen false 11 false,
  .mixedChosen true 11 false,
  .mixedOpposite 11,
  .mixedOneHot 12 false,
  .mixedChosen false 12 false,
  .mixedChosen true 12 false,
  .mixedOpposite 12,
  .mixedOneHot 13 false,
  .mixedChosen false 13 false,
  .mixedChosen true 13 false,
  .mixedOpposite 13,
  .midpointJoint 10 15 14 2 0,
  .receiver true 6,
  .receiver true 7,
  .nonneg (.opposite true 0),
  .nonneg (.opposite true 1),
  .nonneg (.opposite true 2),
  .nonneg (.opposite true 3),
  .nonneg (.opposite true 4),
  .nonneg (.opposite true 5),
  .nonneg (.edge false 6 1),
  .nonneg (.edge false 6 2),
  .nonneg (.edge false 6 3),
  .nonneg (.edge false 7 1),
  .nonneg (.edge false 7 2),
  .nonneg (.edge false 7 3),
  .nonneg (.edge false 8 3),
  .nonneg (.edge false 9 3),
  .nonneg (.edge false 10 3),
  .nonneg (.edge false 11 3),
  .nonneg (.edge false 12 3),
  .nonneg (.edge false 13 3),
  .nonneg (.edge false 14 3),
  .nonneg (.edge false 15 3),
  .nonneg (.edge true 6 1),
  .nonneg (.edge true 6 2),
  .nonneg (.edge true 7 1),
  .nonneg (.edge true 7 2),
  .directionLower true,
  .nonneg (.mix 6 1 1),
  .nonneg (.mix 6 1 2),
  .nonneg (.mix 6 1 4),
  .nonneg (.mix 6 2 1),
  .nonneg (.mix 6 2 2),
  .nonneg (.mix 6 3 1),
  .nonneg (.mix 6 4 1),
  .nonneg (.mix 7 1 1),
  .nonneg (.mix 7 1 2),
  .nonneg (.mix 7 1 4),
  .nonneg (.mix 7 2 1),
  .nonneg (.mix 7 2 2),
  .nonneg (.mix 7 3 1),
  .nonneg (.mix 7 4 1),
  .nonneg (.mix 8 1 1),
  .nonneg (.mix 8 1 2),
  .nonneg (.mix 8 2 1),
  .nonneg (.mix 9 1 1),
  .nonneg (.mix 9 1 2),
  .nonneg (.mix 9 2 1),
  .nonneg (.mix 11 1 1),
  .nonneg (.mix 11 1 2),
  .nonneg (.mix 11 2 1),
  .nonneg (.mix 12 1 1),
  .nonneg (.mix 12 1 2),
  .nonneg (.mix 12 2 1),
  .nonneg (.mix 13 1 1),
  .nonneg (.mix 13 1 2),
  .nonneg (.mix 13 2 1),
  .chosenZero true 0,
  .chosenZero true 1,
  .chosenZero true 2,
  .chosenZero true 3,
  .chosenZero true 4,
  .chosenZero true 5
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

end Q9DisconnectedEightReplay04
