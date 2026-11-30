/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/EightPure/Occupied/Q9DisconnectedEightReplay36
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact integer refutation for a disconnected eight-pure representative. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9IntegerProfileReplay
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9DisconnectedRowCatalogue

-- Generated from disconnected-exact.jsonl line 36 by generate.py.
-- Pure false masks [11] and pure true masks [0, 1, 2, 4, 7, 13, 14].
-- Row comments name the source and its explicit colour, mask and axis arguments.
-- Lean checks the annotations against the exact sparse rows and layout.

/-! Verified row and integer certificates for a transverse orbit representative. -/

set_option autoImplicit false

namespace Q9DisconnectedEightReplay36
open D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9IntegerProfileReplay

private def rows : List (Row 314) := [
  -- 0 matrix[0] lower · Q9ProfileRows.chosen_sum(false) [equality, right ≤ left]
  ⟨[(0, -1), (1, -1), (2, -1), (3, -1), (4, -1), (5, -1), (6, -1), (7, -1), (8, -1), (9, -1), (10, -1), (11, -1), (12, -1), (13, -1), (14, -1), (15, -1), (224, 3)], 0⟩,
  -- 1 matrix[1] lower · Q9ProfileRows.opposite_sum(false) [equality, right ≤ left]
  ⟨[(32, -1), (33, -1), (34, -1), (35, -1), (36, -1), (37, -1), (38, -1), (39, -1), (40, -1), (41, -1), (42, -1), (43, -1), (44, -1), (45, -1), (46, -1), (47, -1), (224, 3)], 0⟩,
  -- 2 matrix[2] upper · Q9ProfileRows.free_sum(false) [equality, left ≤ right]
  ⟨[(64, 1), (65, 1), (66, 1), (67, 1), (68, 1), (69, 1), (70, 1), (71, 1), (72, 1), (73, 1), (74, 1), (75, 1), (76, 1), (77, 1), (78, 1), (79, 1), (224, -5)], 0⟩,
  -- 3 matrix[5] lower · Q9ProfileRows.edge_sum(false, 2) [equality, right ≤ left]
  ⟨[(98, -1), (102, -1), (106, -1), (110, -1), (114, -1), (118, -1), (122, -1), (126, -1), (130, -1), (134, -1), (138, -1), (142, -1), (146, -1), (150, -1), (154, -1), (158, -1), (224, 1)], 0⟩,
  -- 4 matrix[6] lower · Q9ProfileRows.edge_sum(false, 3) [equality, right ≤ left]
  ⟨[(99, -1), (103, -1), (107, -1), (111, -1), (115, -1), (119, -1), (123, -1), (127, -1), (131, -1), (135, -1), (139, -1), (143, -1), (147, -1), (151, -1), (155, -1), (159, -1), (224, 1)], 0⟩,
  -- 5 matrix[7] upper · Q9ProfileRows.chosen_degree(false, 0) [equality, left ≤ right]
  ⟨[(0, 3), (64, -1), (96, -1), (97, -1), (98, -1), (99, -1)], 0⟩,
  -- 6 matrix[10] upper · Q9ProfileRows.edge_target(false, 0, 0)
  ⟨[(33, -1), (96, 1)], 0⟩,
  -- 7 matrix[14] upper · Q9ProfileRows.edge_target(false, 0, 1)
  ⟨[(34, -1), (97, 1)], 0⟩,
  -- 8 matrix[18] upper · Q9ProfileRows.edge_target(false, 0, 2)
  ⟨[(36, -1), (98, 1)], 0⟩,
  -- 9 matrix[21] upper · Q9ProfileRows.edge_source(false, 0, 3)
  ⟨[(0, -1), (99, 1)], 0⟩,
  -- 10 matrix[31] upper · Q9ProfileRows.edge_source(false, 1, 1)
  ⟨[(1, -1), (101, 1)], 0⟩,
  -- 11 matrix[35] upper · Q9ProfileRows.edge_source(false, 1, 2)
  ⟨[(1, -1), (102, 1)], 0⟩,
  -- 12 matrix[39] upper · Q9ProfileRows.edge_source(false, 1, 3)
  ⟨[(1, -1), (103, 1)], 0⟩,
  -- 13 matrix[45] upper · Q9ProfileRows.edge_source(false, 2, 0)
  ⟨[(2, -1), (104, 1)], 0⟩,
  -- 14 matrix[53] upper · Q9ProfileRows.edge_source(false, 2, 2)
  ⟨[(2, -1), (106, 1)], 0⟩,
  -- 15 matrix[57] upper · Q9ProfileRows.edge_source(false, 2, 3)
  ⟨[(2, -1), (107, 1)], 0⟩,
  -- 16 matrix[61] lower · Q9ProfileRows.chosen_degree(false, 3) [equality, right ≤ left]
  ⟨[(3, -3), (67, 1), (108, 1), (109, 1), (110, 1), (111, 1)], 0⟩,
  -- 17 matrix[62] upper · Q9ProfileRows.opposite_degree(false, 3) [equality, left ≤ right]
  ⟨[(35, 3), (67, -1), (101, -1), (104, -1), (126, -1), (143, -1)], 0⟩,
  -- 18 matrix[79] lower · Q9ProfileRows.chosen_degree(false, 4) [equality, right ≤ left]
  ⟨[(4, -3), (68, 1), (112, 1), (113, 1), (114, 1), (115, 1)], 0⟩,
  -- 19 matrix[81] upper · Q9ProfileRows.edge_source(false, 4, 0)
  ⟨[(4, -1), (112, 1)], 0⟩,
  -- 20 matrix[85] upper · Q9ProfileRows.edge_source(false, 4, 1)
  ⟨[(4, -1), (113, 1)], 0⟩,
  -- 21 matrix[93] upper · Q9ProfileRows.edge_source(false, 4, 3)
  ⟨[(4, -1), (115, 1)], 0⟩,
  -- 22 matrix[97] lower · Q9ProfileRows.chosen_degree(false, 5) [equality, right ≤ left]
  ⟨[(5, -3), (69, 1), (116, 1), (117, 1), (118, 1), (119, 1)], 0⟩,
  -- 23 matrix[98] upper · Q9ProfileRows.opposite_degree(false, 5) [equality, left ≤ right]
  ⟨[(37, 3), (69, -1), (102, -1), (112, -1), (125, -1), (151, -1)], 0⟩,
  -- 24 matrix[112] upper · Q9ProfileRows.edge_target(false, 5, 3)
  ⟨[(45, -1), (119, 1)], 0⟩,
  -- 25 matrix[115] lower · Q9ProfileRows.chosen_degree(false, 6) [equality, right ≤ left]
  ⟨[(6, -3), (70, 1), (120, 1), (121, 1), (122, 1), (123, 1)], 0⟩,
  -- 26 matrix[116] upper · Q9ProfileRows.opposite_degree(false, 6) [equality, left ≤ right]
  ⟨[(38, 3), (70, -1), (106, -1), (113, -1), (124, -1), (155, -1)], 0⟩,
  -- 27 matrix[130] upper · Q9ProfileRows.edge_target(false, 6, 3)
  ⟨[(46, -1), (123, 1)], 0⟩,
  -- 28 matrix[133] lower · Q9ProfileRows.chosen_degree(false, 7) [equality, right ≤ left]
  ⟨[(7, -3), (71, 1), (124, 1), (125, 1), (126, 1), (127, 1)], 0⟩,
  -- 29 matrix[143] upper · Q9ProfileRows.edge_source(false, 7, 2)
  ⟨[(7, -1), (126, 1)], 0⟩,
  -- 30 matrix[147] upper · Q9ProfileRows.edge_source(false, 7, 3)
  ⟨[(7, -1), (127, 1)], 0⟩,
  -- 31 matrix[151] upper · Q9ProfileRows.chosen_degree(false, 8) [equality, left ≤ right]
  ⟨[(8, 3), (72, -1), (128, -1), (129, -1), (130, -1), (131, -1)], 0⟩,
  -- 32 matrix[152] lower · Q9ProfileRows.opposite_degree(false, 8) [equality, right ≤ left]
  ⟨[(40, -3), (72, 1), (99, 1), (132, 1), (137, 1), (146, 1)], 0⟩,
  -- 33 matrix[153] upper · Q9ProfileRows.edge_source(false, 8, 0)
  ⟨[(8, -1), (128, 1)], 0⟩,
  -- 34 matrix[157] upper · Q9ProfileRows.edge_source(false, 8, 1)
  ⟨[(8, -1), (129, 1)], 0⟩,
  -- 35 matrix[162] upper · Q9ProfileRows.edge_target(false, 8, 2)
  ⟨[(44, -1), (130, 1)], 0⟩,
  -- 36 matrix[166] upper · Q9ProfileRows.edge_target(false, 8, 3)
  ⟨[(32, -1), (131, 1)], 0⟩,
  -- 37 matrix[169] upper · Q9ProfileRows.chosen_degree(false, 9) [equality, left ≤ right]
  ⟨[(9, 3), (73, -1), (132, -1), (133, -1), (134, -1), (135, -1)], 0⟩,
  -- 38 matrix[170] lower · Q9ProfileRows.opposite_degree(false, 9) [equality, right ≤ left]
  ⟨[(41, -3), (73, 1), (103, 1), (128, 1), (141, 1), (150, 1)], 0⟩,
  -- 39 matrix[172] upper · Q9ProfileRows.edge_target(false, 9, 0)
  ⟨[(40, -1), (132, 1)], 0⟩,
  -- 40 matrix[180] upper · Q9ProfileRows.edge_target(false, 9, 2)
  ⟨[(45, -1), (134, 1)], 0⟩,
  -- 41 matrix[184] upper · Q9ProfileRows.edge_target(false, 9, 3)
  ⟨[(33, -1), (135, 1)], 0⟩,
  -- 42 matrix[187] upper · Q9ProfileRows.chosen_degree(false, 10) [equality, left ≤ right]
  ⟨[(10, 3), (74, -1), (136, -1), (137, -1), (138, -1), (139, -1)], 0⟩,
  -- 43 matrix[188] lower · Q9ProfileRows.opposite_degree(false, 10) [equality, right ≤ left]
  ⟨[(42, -3), (74, 1), (107, 1), (129, 1), (140, 1), (154, 1)], 0⟩,
  -- 44 matrix[194] upper · Q9ProfileRows.edge_target(false, 10, 1)
  ⟨[(40, -1), (137, 1)], 0⟩,
  -- 45 matrix[198] upper · Q9ProfileRows.edge_target(false, 10, 2)
  ⟨[(46, -1), (138, 1)], 0⟩,
  -- 46 matrix[202] upper · Q9ProfileRows.edge_target(false, 10, 3)
  ⟨[(34, -1), (139, 1)], 0⟩,
  -- 47 matrix[205] upper · Q9ProfileRows.chosen_degree(false, 11) [equality, left ≤ right]
  ⟨[(11, 3), (75, -1), (140, -1), (141, -1), (142, -1), (143, -1)], 0⟩,
  -- 48 matrix[206] lower · Q9ProfileRows.opposite_degree(false, 11) [equality, right ≤ left]
  ⟨[(43, -3), (75, 1), (111, 1), (133, 1), (136, 1), (158, 1)], 0⟩,
  -- 49 matrix[208] upper · Q9ProfileRows.edge_target(false, 11, 0)
  ⟨[(42, -1), (140, 1)], 0⟩,
  -- 50 matrix[212] upper · Q9ProfileRows.edge_target(false, 11, 1)
  ⟨[(41, -1), (141, 1)], 0⟩,
  -- 51 matrix[216] upper · Q9ProfileRows.edge_target(false, 11, 2)
  ⟨[(47, -1), (142, 1)], 0⟩,
  -- 52 matrix[220] upper · Q9ProfileRows.edge_target(false, 11, 3)
  ⟨[(35, -1), (143, 1)], 0⟩,
  -- 53 matrix[223] upper · Q9ProfileRows.chosen_degree(false, 12) [equality, left ≤ right]
  ⟨[(12, 3), (76, -1), (144, -1), (145, -1), (146, -1), (147, -1)], 0⟩,
  -- 54 matrix[233] upper · Q9ProfileRows.edge_source(false, 12, 2)
  ⟨[(12, -1), (146, 1)], 0⟩,
  -- 55 matrix[238] upper · Q9ProfileRows.edge_target(false, 12, 3)
  ⟨[(36, -1), (147, 1)], 0⟩,
  -- 56 matrix[242] lower · Q9ProfileRows.opposite_degree(false, 13) [equality, right ≤ left]
  ⟨[(45, -3), (77, 1), (119, 1), (134, 1), (144, 1), (157, 1)], 0⟩,
  -- 57 matrix[251] upper · Q9ProfileRows.edge_source(false, 13, 2)
  ⟨[(13, -1), (150, 1)], 0⟩,
  -- 58 matrix[255] upper · Q9ProfileRows.edge_source(false, 13, 3)
  ⟨[(13, -1), (151, 1)], 0⟩,
  -- 59 matrix[260] lower · Q9ProfileRows.opposite_degree(false, 14) [equality, right ≤ left]
  ⟨[(46, -3), (78, 1), (123, 1), (138, 1), (145, 1), (156, 1)], 0⟩,
  -- 60 matrix[269] upper · Q9ProfileRows.edge_source(false, 14, 2)
  ⟨[(14, -1), (154, 1)], 0⟩,
  -- 61 matrix[273] upper · Q9ProfileRows.edge_source(false, 14, 3)
  ⟨[(14, -1), (155, 1)], 0⟩,
  -- 62 matrix[277] upper · Q9ProfileRows.chosen_degree(false, 15) [equality, left ≤ right]
  ⟨[(15, 3), (79, -1), (156, -1), (157, -1), (158, -1), (159, -1)], 0⟩,
  -- 63 matrix[292] upper · Q9ProfileRows.edge_target(false, 15, 3)
  ⟨[(39, -1), (159, 1)], 0⟩,
  -- 64 matrix[295] lower · Q9ProfileRows.chosen_sum(true) [equality, right ≤ left]
  ⟨[(16, -1), (17, -1), (18, -1), (19, -1), (20, -1), (21, -1), (22, -1), (23, -1), (24, -1), (25, -1), (26, -1), (27, -1), (28, -1), (29, -1), (30, -1), (31, -1), (225, 3)], 0⟩,
  -- 65 matrix[296] lower · Q9ProfileRows.opposite_sum(true) [equality, right ≤ left]
  ⟨[(48, -1), (49, -1), (50, -1), (51, -1), (52, -1), (53, -1), (54, -1), (55, -1), (56, -1), (57, -1), (58, -1), (59, -1), (60, -1), (61, -1), (62, -1), (63, -1), (225, 3)], 0⟩,
  -- 66 matrix[301] upper · Q9ProfileRows.edge_sum(true, 3) [equality, left ≤ right]
  ⟨[(163, 1), (167, 1), (171, 1), (175, 1), (179, 1), (183, 1), (187, 1), (191, 1), (195, 1), (199, 1), (203, 1), (207, 1), (211, 1), (215, 1), (219, 1), (223, 1), (225, -1)], 0⟩,
  -- 67 matrix[302] upper · Q9ProfileRows.chosen_degree(true, 0) [equality, left ≤ right]
  ⟨[(16, 3), (80, -1), (160, -1), (161, -1), (162, -1), (163, -1)], 0⟩,
  -- 68 matrix[303] lower · Q9ProfileRows.opposite_degree(true, 0) [equality, right ≤ left]
  ⟨[(48, -3), (80, 1), (164, 1), (169, 1), (178, 1), (195, 1)], 0⟩,
  -- 69 matrix[320] upper · Q9ProfileRows.chosen_degree(true, 1) [equality, left ≤ right]
  ⟨[(17, 3), (81, -1), (164, -1), (165, -1), (166, -1), (167, -1)], 0⟩,
  -- 70 matrix[321] lower · Q9ProfileRows.opposite_degree(true, 1) [equality, right ≤ left]
  ⟨[(49, -3), (81, 1), (160, 1), (173, 1), (182, 1), (199, 1)], 0⟩,
  -- 71 matrix[338] upper · Q9ProfileRows.chosen_degree(true, 2) [equality, left ≤ right]
  ⟨[(18, 3), (82, -1), (168, -1), (169, -1), (170, -1), (171, -1)], 0⟩,
  -- 72 matrix[339] lower · Q9ProfileRows.opposite_degree(true, 2) [equality, right ≤ left]
  ⟨[(50, -3), (82, 1), (161, 1), (172, 1), (186, 1), (203, 1)], 0⟩,
  -- 73 matrix[356] upper · Q9ProfileRows.chosen_degree(true, 3) [equality, left ≤ right]
  ⟨[(19, 3), (83, -1), (172, -1), (173, -1), (174, -1), (175, -1)], 0⟩,
  -- 74 matrix[357] lower · Q9ProfileRows.opposite_degree(true, 3) [equality, right ≤ left]
  ⟨[(51, -3), (83, 1), (165, 1), (168, 1), (190, 1), (207, 1)], 0⟩,
  -- 75 matrix[374] upper · Q9ProfileRows.chosen_degree(true, 4) [equality, left ≤ right]
  ⟨[(20, 3), (84, -1), (176, -1), (177, -1), (178, -1), (179, -1)], 0⟩,
  -- 76 matrix[375] lower · Q9ProfileRows.opposite_degree(true, 4) [equality, right ≤ left]
  ⟨[(52, -3), (84, 1), (162, 1), (180, 1), (185, 1), (211, 1)], 0⟩,
  -- 77 matrix[392] upper · Q9ProfileRows.chosen_degree(true, 5) [equality, left ≤ right]
  ⟨[(21, 3), (85, -1), (180, -1), (181, -1), (182, -1), (183, -1)], 0⟩,
  -- 78 matrix[393] lower · Q9ProfileRows.opposite_degree(true, 5) [equality, right ≤ left]
  ⟨[(53, -3), (85, 1), (166, 1), (176, 1), (189, 1), (215, 1)], 0⟩,
  -- 79 matrix[410] upper · Q9ProfileRows.chosen_degree(true, 6) [equality, left ≤ right]
  ⟨[(22, 3), (86, -1), (184, -1), (185, -1), (186, -1), (187, -1)], 0⟩,
  -- 80 matrix[411] lower · Q9ProfileRows.opposite_degree(true, 6) [equality, right ≤ left]
  ⟨[(54, -3), (86, 1), (170, 1), (177, 1), (188, 1), (219, 1)], 0⟩,
  -- 81 matrix[428] upper · Q9ProfileRows.chosen_degree(true, 7) [equality, left ≤ right]
  ⟨[(23, 3), (87, -1), (188, -1), (189, -1), (190, -1), (191, -1)], 0⟩,
  -- 82 matrix[429] lower · Q9ProfileRows.opposite_degree(true, 7) [equality, right ≤ left]
  ⟨[(55, -3), (87, 1), (174, 1), (181, 1), (184, 1), (223, 1)], 0⟩,
  -- 83 matrix[590] lower · Q9ProfileRows.direction_sum() [equality, right ≤ left]
  ⟨[(224, -1), (225, -1)], -43⟩,
  -- 84 matrix[591] upper · Q9ProfileRows.total_cap(0)
  ⟨[(0, 1), (16, 1), (32, 1), (48, 1)], 17⟩,
  -- 85 matrix[592] upper · Q9ProfileRows.exposed_joint_cap(true, 0)
  ⟨[(0, 2), (16, 2), (32, 1), (48, 1)], 29⟩,
  -- 86 matrix[594] upper · Q9ProfileRows.total_cap(1)
  ⟨[(1, 1), (17, 1), (33, 1), (49, 1)], 17⟩,
  -- 87 matrix[597] upper · Q9ProfileRows.total_cap(2)
  ⟨[(2, 1), (18, 1), (34, 1), (50, 1)], 17⟩,
  -- 88 matrix[601] upper · Q9ProfileRows.mixed_one_hot(3) [equality, left ≤ right]
  ⟨[(226, 1), (227, 1), (228, 1), (229, 1), (230, 1), (231, 1), (232, 1), (233, 1), (234, 1), (235, 1)], 1⟩,
  -- 89 matrix[602] upper · Q9ProfileRows.mixed_chosen(false, 3) [equality, left ≤ right]
  ⟨[(3, 1), (226, -1), (227, -1), (228, -1), (229, -1), (230, -1), (231, -2), (232, -2), (233, -3), (234, -4), (235, -5)], 0⟩,
  -- 90 matrix[603] upper · Q9ProfileRows.mixed_chosen(true, 3) [equality, left ≤ right]
  ⟨[(19, 1), (226, -1), (227, -2), (228, -3), (229, -4), (230, -5), (231, -1), (232, -2), (233, -1), (234, -1), (235, -1)], 0⟩,
  -- 91 matrix[604] upper · Q9ProfileRows.mixed_opposite_cap(3)
  ⟨[(35, 1), (51, 1), (226, -15), (227, -14), (228, -13), (229, -11), (230, -9), (231, -14), (232, -13), (233, -13), (234, -11), (235, -9)], 0⟩,
  -- 92 matrix[605] upper · Q9ProfileRows.total_cap(4)
  ⟨[(4, 1), (20, 1), (36, 1), (52, 1)], 17⟩,
  -- 93 matrix[606] upper · Q9ProfileRows.exposed_joint_cap(true, 4)
  ⟨[(4, 2), (20, 2), (36, 1), (52, 1)], 29⟩,
  -- 94 matrix[609] upper · Q9ProfileRows.mixed_one_hot(5) [equality, left ≤ right]
  ⟨[(236, 1), (237, 1), (238, 1), (239, 1), (240, 1), (241, 1), (242, 1), (243, 1), (244, 1), (245, 1)], 1⟩,
  -- 95 matrix[610] upper · Q9ProfileRows.mixed_chosen(false, 5) [equality, left ≤ right]
  ⟨[(5, 1), (236, -1), (237, -1), (238, -1), (239, -1), (240, -1), (241, -2), (242, -2), (243, -3), (244, -4), (245, -5)], 0⟩,
  -- 96 matrix[611] upper · Q9ProfileRows.mixed_chosen(true, 5) [equality, left ≤ right]
  ⟨[(21, 1), (236, -1), (237, -2), (238, -3), (239, -4), (240, -5), (241, -1), (242, -2), (243, -1), (244, -1), (245, -1)], 0⟩,
  -- 97 matrix[612] upper · Q9ProfileRows.mixed_opposite_cap(5)
  ⟨[(37, 1), (53, 1), (236, -15), (237, -14), (238, -13), (239, -11), (240, -9), (241, -14), (242, -13), (243, -13), (244, -11), (245, -9)], 0⟩,
  -- 98 matrix[614] upper · Q9ProfileRows.mixed_one_hot(6) [equality, left ≤ right]
  ⟨[(246, 1), (247, 1), (248, 1), (249, 1), (250, 1), (251, 1), (252, 1), (253, 1), (254, 1), (255, 1)], 1⟩,
  -- 99 matrix[615] upper · Q9ProfileRows.mixed_chosen(false, 6) [equality, left ≤ right]
  ⟨[(6, 1), (246, -1), (247, -1), (248, -1), (249, -1), (250, -1), (251, -2), (252, -2), (253, -3), (254, -4), (255, -5)], 0⟩,
  -- 100 matrix[616] upper · Q9ProfileRows.mixed_chosen(true, 6) [equality, left ≤ right]
  ⟨[(22, 1), (246, -1), (247, -2), (248, -3), (249, -4), (250, -5), (251, -1), (252, -2), (253, -1), (254, -1), (255, -1)], 0⟩,
  -- 101 matrix[617] upper · Q9ProfileRows.mixed_opposite_cap(6)
  ⟨[(38, 1), (54, 1), (246, -15), (247, -14), (248, -13), (249, -11), (250, -9), (251, -14), (252, -13), (253, -13), (254, -11), (255, -9)], 0⟩,
  -- 102 matrix[618] upper · Q9ProfileRows.total_cap(7)
  ⟨[(7, 1), (23, 1), (39, 1), (55, 1)], 17⟩,
  -- 103 matrix[622] upper · Q9ProfileRows.mixed_one_hot(8) [equality, left ≤ right]
  ⟨[(256, 1), (257, 1), (258, 1), (259, 1), (260, 1), (261, 1), (262, 1), (263, 1), (264, 1), (265, 1)], 1⟩,
  -- 104 matrix[623] upper · Q9ProfileRows.mixed_chosen(false, 8) [equality, left ≤ right]
  ⟨[(8, 1), (256, -1), (257, -1), (258, -1), (259, -1), (260, -1), (261, -2), (262, -2), (263, -3), (264, -4), (265, -5)], 0⟩,
  -- 105 matrix[624] upper · Q9ProfileRows.mixed_chosen(true, 8) [equality, left ≤ right]
  ⟨[(24, 1), (256, -1), (257, -2), (258, -3), (259, -4), (260, -5), (261, -1), (262, -2), (263, -1), (264, -1), (265, -1)], 0⟩,
  -- 106 matrix[625] upper · Q9ProfileRows.mixed_opposite_cap(8)
  ⟨[(40, 1), (56, 1), (256, -15), (257, -14), (258, -13), (259, -11), (260, -9), (261, -14), (262, -13), (263, -13), (264, -11), (265, -9)], 0⟩,
  -- 107 matrix[627] upper · Q9ProfileRows.mixed_one_hot(9) [equality, left ≤ right]
  ⟨[(266, 1), (267, 1), (268, 1), (269, 1), (270, 1), (271, 1), (272, 1), (273, 1), (274, 1), (275, 1)], 1⟩,
  -- 108 matrix[628] upper · Q9ProfileRows.mixed_chosen(false, 9) [equality, left ≤ right]
  ⟨[(9, 1), (266, -1), (267, -1), (268, -1), (269, -1), (270, -1), (271, -2), (272, -2), (273, -3), (274, -4), (275, -5)], 0⟩,
  -- 109 matrix[629] upper · Q9ProfileRows.mixed_chosen(true, 9) [equality, left ≤ right]
  ⟨[(25, 1), (266, -1), (267, -2), (268, -3), (269, -4), (270, -5), (271, -1), (272, -2), (273, -1), (274, -1), (275, -1)], 0⟩,
  -- 110 matrix[630] upper · Q9ProfileRows.mixed_opposite_cap(9)
  ⟨[(41, 1), (57, 1), (266, -15), (267, -14), (268, -13), (269, -11), (270, -9), (271, -14), (272, -13), (273, -13), (274, -11), (275, -9)], 0⟩,
  -- 111 matrix[632] upper · Q9ProfileRows.mixed_one_hot(10) [equality, left ≤ right]
  ⟨[(276, 1), (277, 1), (278, 1), (279, 1), (280, 1), (281, 1), (282, 1), (283, 1), (284, 1), (285, 1)], 1⟩,
  -- 112 matrix[633] upper · Q9ProfileRows.mixed_chosen(false, 10) [equality, left ≤ right]
  ⟨[(10, 1), (276, -1), (277, -1), (278, -1), (279, -1), (280, -1), (281, -2), (282, -2), (283, -3), (284, -4), (285, -5)], 0⟩,
  -- 113 matrix[634] upper · Q9ProfileRows.mixed_chosen(true, 10) [equality, left ≤ right]
  ⟨[(26, 1), (276, -1), (277, -2), (278, -3), (279, -4), (280, -5), (281, -1), (282, -2), (283, -1), (284, -1), (285, -1)], 0⟩,
  -- 114 matrix[635] upper · Q9ProfileRows.mixed_opposite_cap(10)
  ⟨[(42, 1), (58, 1), (276, -15), (277, -14), (278, -13), (279, -11), (280, -9), (281, -14), (282, -13), (283, -13), (284, -11), (285, -9)], 0⟩,
  -- 115 matrix[636] upper · Q9ProfileRows.total_cap(11)
  ⟨[(11, 1), (27, 1), (43, 1), (59, 1)], 17⟩,
  -- 116 matrix[640] upper · Q9ProfileRows.mixed_one_hot(12) [equality, left ≤ right]
  ⟨[(286, 1), (287, 1), (288, 1), (289, 1), (290, 1), (291, 1), (292, 1), (293, 1), (294, 1), (295, 1)], 1⟩,
  -- 117 matrix[641] upper · Q9ProfileRows.mixed_chosen(false, 12) [equality, left ≤ right]
  ⟨[(12, 1), (286, -1), (287, -1), (288, -1), (289, -1), (290, -1), (291, -2), (292, -2), (293, -3), (294, -4), (295, -5)], 0⟩,
  -- 118 matrix[642] upper · Q9ProfileRows.mixed_chosen(true, 12) [equality, left ≤ right]
  ⟨[(28, 1), (286, -1), (287, -2), (288, -3), (289, -4), (290, -5), (291, -1), (292, -2), (293, -1), (294, -1), (295, -1)], 0⟩,
  -- 119 matrix[643] upper · Q9ProfileRows.mixed_opposite_cap(12)
  ⟨[(44, 1), (60, 1), (286, -15), (287, -14), (288, -13), (289, -11), (290, -9), (291, -14), (292, -13), (293, -13), (294, -11), (295, -9)], 0⟩,
  -- 120 matrix[644] upper · Q9ProfileRows.total_cap(13)
  ⟨[(13, 1), (29, 1), (45, 1), (61, 1)], 17⟩,
  -- 121 matrix[647] upper · Q9ProfileRows.total_cap(14)
  ⟨[(14, 1), (30, 1), (46, 1), (62, 1)], 17⟩,
  -- 122 matrix[651] upper · Q9ProfileRows.mixed_one_hot(15) [equality, left ≤ right]
  ⟨[(296, 1), (297, 1), (298, 1), (299, 1), (300, 1), (301, 1), (302, 1), (303, 1), (304, 1), (305, 1)], 1⟩,
  -- 123 matrix[652] upper · Q9ProfileRows.mixed_chosen(false, 15) [equality, left ≤ right]
  ⟨[(15, 1), (296, -1), (297, -1), (298, -1), (299, -1), (300, -1), (301, -2), (302, -2), (303, -3), (304, -4), (305, -5)], 0⟩,
  -- 124 matrix[653] upper · Q9ProfileRows.mixed_chosen(true, 15) [equality, left ≤ right]
  ⟨[(31, 1), (296, -1), (297, -2), (298, -3), (299, -4), (300, -5), (301, -1), (302, -2), (303, -1), (304, -1), (305, -1)], 0⟩,
  -- 125 matrix[654] upper · Q9ProfileRows.mixed_opposite_cap(15)
  ⟨[(47, 1), (63, 1), (296, -15), (297, -14), (298, -13), (299, -11), (300, -9), (301, -14), (302, -13), (303, -13), (304, -11), (305, -9)], 0⟩,
  -- 126 matrix[663] upper · Q9ProfileRows.exposure_link(true, 1, 1)
  ⟨[(235, 1), (308, -1)], 0⟩,
  -- 127 matrix[665] upper · Q9ProfileRows.exposure_cap(true, 1)
  ⟨[(17, 1), (308, 6)], 14⟩,
  -- 128 matrix[667] upper · Q9ProfileRows.exposure_link(true, 2, 0)
  ⟨[(235, 1), (309, -1)], 0⟩,
  -- 129 matrix[669] upper · Q9ProfileRows.exposure_cap(true, 2)
  ⟨[(18, 1), (309, 6)], 14⟩,
  -- 130 matrix[674] upper · Q9ProfileRows.exposure_link(true, 7, 2)
  ⟨[(235, 1), (311, -1)], 0⟩,
  -- 131 matrix[678] upper · Q9ProfileRows.exposure_cap(true, 7)
  ⟨[(23, 1), (311, 6)], 14⟩,
  -- 132 matrix[687] upper · Q9ProfileRows.exposure_link(true, 14, 0)
  ⟨[(305, 1), (313, -1)], 0⟩,
  -- 133 matrix[688] upper · Q9ProfileRows.exposure_cap(true, 14)
  ⟨[(30, 1), (313, 6)], 14⟩,
  -- 134 matrix[706] upper · Q9ProfileRows.midpoint_caps.2(11, 13, 15, 2, 1)
  ⟨[(11, 2), (13, 2), (15, 2), (27, 2), (29, 2), (31, 2), (43, 1), (45, 1), (47, 1), (59, 1), (61, 1), (63, 1)], 76⟩,
  -- 135 matrix[708] upper · Q9ProfileRows.midpoint_caps.2(11, 14, 15, 2, 0)
  ⟨[(11, 2), (14, 2), (15, 2), (27, 2), (30, 2), (31, 2), (43, 1), (46, 1), (47, 1), (59, 1), (62, 1), (63, 1)], 76⟩,
  -- 136 matrix[843] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 11, 0)
  ⟨[(11, 1), (58, 1)], 16⟩,
  -- 137 matrix[846] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 11, 1)
  ⟨[(11, 1), (57, 1)], 16⟩,
  -- 138 matrix[901] upper · Q9ProfileRows.mixed_free_selector(false, 3)
  ⟨[(3, -3), (67, 1), (235, 3)], 0⟩,
  -- 139 matrix[902] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 3)
  ⟨[(51, 1), (226, -9), (227, -9), (228, -9), (229, -9), (230, -9), (231, -8), (232, -8), (233, -7), (234, -3), (235, -3)], 0⟩,
  -- 140 matrix[906] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 5)
  ⟨[(53, 1), (236, -9), (237, -9), (238, -9), (239, -9), (240, -9), (241, -8), (242, -8), (243, -7), (244, -3), (245, -3)], 0⟩,
  -- 141 matrix[910] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 6)
  ⟨[(54, 1), (246, -9), (247, -9), (248, -9), (249, -9), (250, -9), (251, -8), (252, -8), (253, -7), (254, -3), (255, -3)], 0⟩,
  -- 142 matrix[914] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 8)
  ⟨[(56, 1), (256, -9), (257, -9), (258, -9), (259, -9), (260, -9), (261, -8), (262, -8), (263, -7), (264, -3), (265, -3)], 0⟩,
  -- 143 matrix[918] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 9)
  ⟨[(57, 1), (266, -9), (267, -9), (268, -9), (269, -9), (270, -9), (271, -8), (272, -8), (273, -7), (274, -3), (275, -3)], 0⟩,
  -- 144 matrix[922] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 10)
  ⟨[(58, 1), (276, -9), (277, -9), (278, -9), (279, -9), (280, -9), (281, -8), (282, -8), (283, -7), (284, -3), (285, -3)], 0⟩,
  -- 145 matrix[926] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 12)
  ⟨[(60, 1), (286, -9), (287, -9), (288, -9), (289, -9), (290, -9), (291, -8), (292, -8), (293, -7), (294, -3), (295, -3)], 0⟩,
  -- 146 matrix[930] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 15)
  ⟨[(63, 1), (296, -9), (297, -9), (298, -9), (299, -9), (300, -9), (301, -8), (302, -8), (303, -7), (304, -3), (305, -3)], 0⟩,
  -- 147 matrix[1100] upper · Q9ProfileRows.edge_overlap(true, 13, 3)
  ⟨[(29, 1), (53, 1), (215, -1)], 16⟩,
  -- 148 matrix[1112] upper · Q9ProfileRows.edge_overlap(true, 14, 3)
  ⟨[(30, 1), (54, 1), (219, -1)], 16⟩,
  -- 149 matrix[1171] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.2(true, 13, 0)
  ⟨[(29, 2), (45, 2), (61, 1)], 29⟩,
  -- 150 matrix[1173] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.2(true, 14, 0)
  ⟨[(30, 2), (46, 2), (62, 1)], 29⟩,
  -- 151 root lower column 32 · Q9ProfileRows.eval_nonneg for .opposite false 0
  ⟨[(32, -1)], 0⟩,
  -- 152 root lower column 33 · Q9ProfileRows.eval_nonneg for .opposite false 1
  ⟨[(33, -1)], 0⟩,
  -- 153 root lower column 34 · Q9ProfileRows.eval_nonneg for .opposite false 2
  ⟨[(34, -1)], 0⟩,
  -- 154 root lower column 36 · Q9ProfileRows.eval_nonneg for .opposite false 4
  ⟨[(36, -1)], 0⟩,
  -- 155 root lower column 39 · Q9ProfileRows.eval_nonneg for .opposite false 7
  ⟨[(39, -1)], 0⟩,
  -- 156 root lower column 65 · Q9ProfileRows.eval_nonneg for .free false 1
  ⟨[(65, -1)], 0⟩,
  -- 157 root lower column 66 · Q9ProfileRows.eval_nonneg for .free false 2
  ⟨[(66, -1)], 0⟩,
  -- 158 root lower column 68 · Q9ProfileRows.eval_nonneg for .free false 4
  ⟨[(68, -1)], 0⟩,
  -- 159 root lower column 71 · Q9ProfileRows.eval_nonneg for .free false 7
  ⟨[(71, -1)], 0⟩,
  -- 160 root lower column 77 · Q9ProfileRows.eval_nonneg for .free false 13
  ⟨[(77, -1)], 0⟩,
  -- 161 root lower column 78 · Q9ProfileRows.eval_nonneg for .free false 14
  ⟨[(78, -1)], 0⟩,
  -- 162 root lower column 108 · Q9ProfileRows.eval_nonneg for .edge false 3 0
  ⟨[(108, -1)], 0⟩,
  -- 163 root lower column 109 · Q9ProfileRows.eval_nonneg for .edge false 3 1
  ⟨[(109, -1)], 0⟩,
  -- 164 root lower column 110 · Q9ProfileRows.eval_nonneg for .edge false 3 2
  ⟨[(110, -1)], 0⟩,
  -- 165 root lower column 116 · Q9ProfileRows.eval_nonneg for .edge false 5 0
  ⟨[(116, -1)], 0⟩,
  -- 166 root lower column 117 · Q9ProfileRows.eval_nonneg for .edge false 5 1
  ⟨[(117, -1)], 0⟩,
  -- 167 root lower column 118 · Q9ProfileRows.eval_nonneg for .edge false 5 2
  ⟨[(118, -1)], 0⟩,
  -- 168 root lower column 120 · Q9ProfileRows.eval_nonneg for .edge false 6 0
  ⟨[(120, -1)], 0⟩,
  -- 169 root lower column 121 · Q9ProfileRows.eval_nonneg for .edge false 6 1
  ⟨[(121, -1)], 0⟩,
  -- 170 root lower column 122 · Q9ProfileRows.eval_nonneg for .edge false 6 2
  ⟨[(122, -1)], 0⟩,
  -- 171 root lower column 133 · Q9ProfileRows.eval_nonneg for .edge false 9 1
  ⟨[(133, -1)], 0⟩,
  -- 172 root lower column 136 · Q9ProfileRows.eval_nonneg for .edge false 10 0
  ⟨[(136, -1)], 0⟩,
  -- 173 root lower column 195 · Q9ProfileRows.eval_nonneg for .edge true 8 3
  ⟨[(195, -1)], 0⟩,
  -- 174 root lower column 199 · Q9ProfileRows.eval_nonneg for .edge true 9 3
  ⟨[(199, -1)], 0⟩,
  -- 175 root lower column 203 · Q9ProfileRows.eval_nonneg for .edge true 10 3
  ⟨[(203, -1)], 0⟩,
  -- 176 root lower column 207 · Q9ProfileRows.eval_nonneg for .edge true 11 3
  ⟨[(207, -1)], 0⟩,
  -- 177 root lower column 211 · Q9ProfileRows.eval_nonneg for .edge true 12 3
  ⟨[(211, -1)], 0⟩,
  -- 178 root lower column 223 · Q9ProfileRows.eval_nonneg for .edge true 15 3
  ⟨[(223, -1)], 0⟩,
  -- 179 root lower column 224 · Q9ProfileRows.direction_lower for .direction false
  ⟨[(224, -1)], -11⟩,
  -- 180 root lower column 226 · Q9ProfileRows.eval_nonneg for .mix 3 1 1
  ⟨[(226, -1)], 0⟩,
  -- 181 root lower column 227 · Q9ProfileRows.eval_nonneg for .mix 3 1 2
  ⟨[(227, -1)], 0⟩,
  -- 182 root lower column 228 · Q9ProfileRows.eval_nonneg for .mix 3 1 3
  ⟨[(228, -1)], 0⟩,
  -- 183 root lower column 229 · Q9ProfileRows.eval_nonneg for .mix 3 1 4
  ⟨[(229, -1)], 0⟩,
  -- 184 root lower column 231 · Q9ProfileRows.eval_nonneg for .mix 3 2 1
  ⟨[(231, -1)], 0⟩,
  -- 185 root lower column 232 · Q9ProfileRows.eval_nonneg for .mix 3 2 2
  ⟨[(232, -1)], 0⟩,
  -- 186 root lower column 234 · Q9ProfileRows.eval_nonneg for .mix 3 4 1
  ⟨[(234, -1)], 0⟩,
  -- 187 root lower column 236 · Q9ProfileRows.eval_nonneg for .mix 5 1 1
  ⟨[(236, -1)], 0⟩,
  -- 188 root lower column 237 · Q9ProfileRows.eval_nonneg for .mix 5 1 2
  ⟨[(237, -1)], 0⟩,
  -- 189 root lower column 238 · Q9ProfileRows.eval_nonneg for .mix 5 1 3
  ⟨[(238, -1)], 0⟩,
  -- 190 root lower column 239 · Q9ProfileRows.eval_nonneg for .mix 5 1 4
  ⟨[(239, -1)], 0⟩,
  -- 191 root lower column 241 · Q9ProfileRows.eval_nonneg for .mix 5 2 1
  ⟨[(241, -1)], 0⟩,
  -- 192 root lower column 242 · Q9ProfileRows.eval_nonneg for .mix 5 2 2
  ⟨[(242, -1)], 0⟩,
  -- 193 root lower column 244 · Q9ProfileRows.eval_nonneg for .mix 5 4 1
  ⟨[(244, -1)], 0⟩,
  -- 194 root lower column 246 · Q9ProfileRows.eval_nonneg for .mix 6 1 1
  ⟨[(246, -1)], 0⟩,
  -- 195 root lower column 247 · Q9ProfileRows.eval_nonneg for .mix 6 1 2
  ⟨[(247, -1)], 0⟩,
  -- 196 root lower column 248 · Q9ProfileRows.eval_nonneg for .mix 6 1 3
  ⟨[(248, -1)], 0⟩,
  -- 197 root lower column 249 · Q9ProfileRows.eval_nonneg for .mix 6 1 4
  ⟨[(249, -1)], 0⟩,
  -- 198 root lower column 251 · Q9ProfileRows.eval_nonneg for .mix 6 2 1
  ⟨[(251, -1)], 0⟩,
  -- 199 root lower column 252 · Q9ProfileRows.eval_nonneg for .mix 6 2 2
  ⟨[(252, -1)], 0⟩,
  -- 200 root lower column 254 · Q9ProfileRows.eval_nonneg for .mix 6 4 1
  ⟨[(254, -1)], 0⟩,
  -- 201 root lower column 256 · Q9ProfileRows.eval_nonneg for .mix 8 1 1
  ⟨[(256, -1)], 0⟩,
  -- 202 root lower column 257 · Q9ProfileRows.eval_nonneg for .mix 8 1 2
  ⟨[(257, -1)], 0⟩,
  -- 203 root lower column 258 · Q9ProfileRows.eval_nonneg for .mix 8 1 3
  ⟨[(258, -1)], 0⟩,
  -- 204 root lower column 259 · Q9ProfileRows.eval_nonneg for .mix 8 1 4
  ⟨[(259, -1)], 0⟩,
  -- 205 root lower column 261 · Q9ProfileRows.eval_nonneg for .mix 8 2 1
  ⟨[(261, -1)], 0⟩,
  -- 206 root lower column 262 · Q9ProfileRows.eval_nonneg for .mix 8 2 2
  ⟨[(262, -1)], 0⟩,
  -- 207 root lower column 264 · Q9ProfileRows.eval_nonneg for .mix 8 4 1
  ⟨[(264, -1)], 0⟩,
  -- 208 root lower column 266 · Q9ProfileRows.eval_nonneg for .mix 9 1 1
  ⟨[(266, -1)], 0⟩,
  -- 209 root lower column 267 · Q9ProfileRows.eval_nonneg for .mix 9 1 2
  ⟨[(267, -1)], 0⟩,
  -- 210 root lower column 268 · Q9ProfileRows.eval_nonneg for .mix 9 1 3
  ⟨[(268, -1)], 0⟩,
  -- 211 root lower column 269 · Q9ProfileRows.eval_nonneg for .mix 9 1 4
  ⟨[(269, -1)], 0⟩,
  -- 212 root lower column 271 · Q9ProfileRows.eval_nonneg for .mix 9 2 1
  ⟨[(271, -1)], 0⟩,
  -- 213 root lower column 272 · Q9ProfileRows.eval_nonneg for .mix 9 2 2
  ⟨[(272, -1)], 0⟩,
  -- 214 root lower column 274 · Q9ProfileRows.eval_nonneg for .mix 9 4 1
  ⟨[(274, -1)], 0⟩,
  -- 215 root lower column 276 · Q9ProfileRows.eval_nonneg for .mix 10 1 1
  ⟨[(276, -1)], 0⟩,
  -- 216 root lower column 277 · Q9ProfileRows.eval_nonneg for .mix 10 1 2
  ⟨[(277, -1)], 0⟩,
  -- 217 root lower column 278 · Q9ProfileRows.eval_nonneg for .mix 10 1 3
  ⟨[(278, -1)], 0⟩,
  -- 218 root lower column 279 · Q9ProfileRows.eval_nonneg for .mix 10 1 4
  ⟨[(279, -1)], 0⟩,
  -- 219 root lower column 281 · Q9ProfileRows.eval_nonneg for .mix 10 2 1
  ⟨[(281, -1)], 0⟩,
  -- 220 root lower column 282 · Q9ProfileRows.eval_nonneg for .mix 10 2 2
  ⟨[(282, -1)], 0⟩,
  -- 221 root lower column 284 · Q9ProfileRows.eval_nonneg for .mix 10 4 1
  ⟨[(284, -1)], 0⟩,
  -- 222 root lower column 286 · Q9ProfileRows.eval_nonneg for .mix 12 1 1
  ⟨[(286, -1)], 0⟩,
  -- 223 root lower column 287 · Q9ProfileRows.eval_nonneg for .mix 12 1 2
  ⟨[(287, -1)], 0⟩,
  -- 224 root lower column 288 · Q9ProfileRows.eval_nonneg for .mix 12 1 3
  ⟨[(288, -1)], 0⟩,
  -- 225 root lower column 289 · Q9ProfileRows.eval_nonneg for .mix 12 1 4
  ⟨[(289, -1)], 0⟩,
  -- 226 root lower column 291 · Q9ProfileRows.eval_nonneg for .mix 12 2 1
  ⟨[(291, -1)], 0⟩,
  -- 227 root lower column 292 · Q9ProfileRows.eval_nonneg for .mix 12 2 2
  ⟨[(292, -1)], 0⟩,
  -- 228 root lower column 293 · Q9ProfileRows.eval_nonneg for .mix 12 3 1
  ⟨[(293, -1)], 0⟩,
  -- 229 root lower column 294 · Q9ProfileRows.eval_nonneg for .mix 12 4 1
  ⟨[(294, -1)], 0⟩,
  -- 230 root lower column 296 · Q9ProfileRows.eval_nonneg for .mix 15 1 1
  ⟨[(296, -1)], 0⟩,
  -- 231 root lower column 297 · Q9ProfileRows.eval_nonneg for .mix 15 1 2
  ⟨[(297, -1)], 0⟩,
  -- 232 root lower column 298 · Q9ProfileRows.eval_nonneg for .mix 15 1 3
  ⟨[(298, -1)], 0⟩,
  -- 233 root lower column 299 · Q9ProfileRows.eval_nonneg for .mix 15 1 4
  ⟨[(299, -1)], 0⟩,
  -- 234 root lower column 301 · Q9ProfileRows.eval_nonneg for .mix 15 2 1
  ⟨[(301, -1)], 0⟩,
  -- 235 root lower column 302 · Q9ProfileRows.eval_nonneg for .mix 15 2 2
  ⟨[(302, -1)], 0⟩,
  -- 236 root lower column 304 · Q9ProfileRows.eval_nonneg for .mix 15 4 1
  ⟨[(304, -1)], 0⟩,
  -- 237 root upper column 0 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 0
  ⟨[(0, 1)], 0⟩,
  -- 238 root upper column 1 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 1
  ⟨[(1, 1)], 0⟩,
  -- 239 root upper column 2 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 2
  ⟨[(2, 1)], 0⟩,
  -- 240 root upper column 4 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 4
  ⟨[(4, 1)], 0⟩,
  -- 241 root upper column 7 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 7
  ⟨[(7, 1)], 0⟩,
  -- 242 root upper column 13 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 13
  ⟨[(13, 1)], 0⟩,
  -- 243 root upper column 14 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 14
  ⟨[(14, 1)], 0⟩,
  -- 244 root upper column 27 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 11
  ⟨[(27, 1)], 0⟩
]

private def certificate : Refutation 314 :=
  (.combination [
    (0, 7111), (1, 3128), (2, 45), (3, 65), (4, 1104), (5, 45),
    (6, 45), (7, 45), (8, 110), (9, 1099), (10, 1579), (11, 405),
    (12, 1054), (13, 1579), (14, 405), (15, 1054), (16, 994), (17, 1579),
    (18, 65), (19, 275), (20, 275), (21, 1039), (22, 295), (23, 340),
    (24, 764), (25, 295), (26, 340), (27, 764), (28, 340), (29, 1304),
    (30, 764), (31, 95), (32, 50), (33, 45), (34, 45), (35, 160),
    (36, 1199), (37, 95), (38, 50), (39, 45), (40, 115), (41, 1199),
    (42, 95), (43, 50), (44, 45), (45, 115), (46, 1199), (47, 155),
    (48, 110), (49, 105), (50, 105), (51, 220), (52, 2838), (53, 45),
    (54, 60), (55, 1149), (56, 45), (57, 15), (58, 1444), (59, 45),
    (60, 15), (61, 1444), (62, 45), (63, 1149), (64, 6781), (65, 3458),
    (66, 540), (67, 540), (68, 540), (69, 540), (70, 540), (71, 540),
    (72, 540), (73, 540), (74, 540), (75, 540), (76, 540), (77, 540),
    (78, 540), (79, 540), (80, 540), (81, 540), (82, 540), (83, 30177),
    (84, 4995), (85, 83), (86, 5078), (87, 5078), (88, 83220), (89, 11713),
    (90, 5161), (91, 1229), (92, 4995), (93, 83), (94, 69783), (95, 7996),
    (96, 5161), (97, 2108), (98, 69783), (99, 7996), (100, 5161), (101, 2108),
    (102, 5078), (103, 71943), (104, 6916), (105, 6781), (106, 3368), (107, 71448),
    (108, 6826), (109, 6781), (110, 3383), (111, 71448), (112, 6826), (113, 6781),
    (114, 3383), (115, 360), (116, 72063), (117, 7036), (118, 6781), (119, 3288),
    (120, 1215), (121, 1235), (122, 6945), (123, 780), (124, 585), (125, 250),
    (126, 498), (127, 83), (128, 498), (129, 83), (130, 498), (131, 83),
    (132, 120), (133, 20), (134, 1559), (135, 1539), (136, 45), (137, 45),
    (138, 540), (139, 3849), (140, 1890), (141, 1890), (142, 90), (143, 30),
    (144, 30), (145, 170), (146, 110), (147, 1080), (148, 1080), (149, 684),
    (150, 684), (151, 751), (152, 706), (153, 706), (154, 691), (155, 801),
    (156, 45), (157, 45), (158, 110), (159, 385), (160, 90), (161, 90),
    (162, 994), (163, 994), (164, 929), (165, 295), (166, 295), (167, 230),
    (168, 295), (169, 295), (170, 230), (171, 15), (172, 15), (173, 1080),
    (174, 1080), (175, 1080), (176, 1080), (177, 1080), (178, 1080), (179, 1484),
    (180, 13270), (181, 9338), (182, 5406), (183, 2703), (184, 6635), (185, 2703),
    (186, 6141), (187, 7996), (188, 4943), (189, 1890), (190, 945), (191, 3998),
    (192, 945), (193, 3780), (194, 7996), (195, 4943), (196, 1890), (197, 945),
    (198, 3998), (199, 945), (200, 3780), (201, 6916), (202, 3503), (203, 90),
    (204, 45), (205, 3458), (206, 45), (207, 180), (208, 6826), (209, 3428),
    (210, 30), (211, 15), (212, 3413), (213, 15), (214, 60), (215, 6826),
    (216, 3428), (217, 30), (218, 15), (219, 3413), (220, 15), (221, 60),
    (222, 7396), (223, 3903), (224, 410), (225, 205), (226, 3818), (227, 325),
    (228, 240), (229, 460), (230, 840), (231, 505), (232, 170), (233, 85),
    (234, 420), (235, 85), (236, 160), (237, 2914), (238, 5071), (239, 5071),
    (240, 3734), (241, 5121), (242, 4237), (243, 4257), (244, 225)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem checked : check rows certificate = true := by decide +kernel

private theorem no_profile (x : Fin 314 → ℤ) (h : ∀ r ∈ rows, lhs x r ≤ r.rhs) : False :=
  false_of_checked x rows certificate checked h

open D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
open Q9DisconnectedRowCatalogue

def layout : Bool → Finset Q9MonochromaticProfiles.Mask
  | false => {11}
  | true => {0, 1, 2, 4, 7, 13, 14}

private def exposures : List (Bool × Q9MonochromaticProfiles.Mask) := [(false, 11), (true, 0), (true, 1), (true, 2), (true, 4), (true, 7), (true, 13), (true, 14)]

private def columns : Vector Q9ProfileRows.Variable 314 :=
  ⟨profileColumns layout exposures, by decide +kernel⟩

private def specs : List Spec := [
  .chosenSum false true,
  .oppositeSum false true,
  .freeSum false false,
  .edgeSum false 2 true,
  .edgeSum false 3 true,
  .chosenDegree false 0 false,
  .edgeTarget false 0 0,
  .edgeTarget false 0 1,
  .edgeTarget false 0 2,
  .edgeSource false 0 3,
  .edgeSource false 1 1,
  .edgeSource false 1 2,
  .edgeSource false 1 3,
  .edgeSource false 2 0,
  .edgeSource false 2 2,
  .edgeSource false 2 3,
  .chosenDegree false 3 true,
  .oppositeDegree false 3 false,
  .chosenDegree false 4 true,
  .edgeSource false 4 0,
  .edgeSource false 4 1,
  .edgeSource false 4 3,
  .chosenDegree false 5 true,
  .oppositeDegree false 5 false,
  .edgeTarget false 5 3,
  .chosenDegree false 6 true,
  .oppositeDegree false 6 false,
  .edgeTarget false 6 3,
  .chosenDegree false 7 true,
  .edgeSource false 7 2,
  .edgeSource false 7 3,
  .chosenDegree false 8 false,
  .oppositeDegree false 8 true,
  .edgeSource false 8 0,
  .edgeSource false 8 1,
  .edgeTarget false 8 2,
  .edgeTarget false 8 3,
  .chosenDegree false 9 false,
  .oppositeDegree false 9 true,
  .edgeTarget false 9 0,
  .edgeTarget false 9 2,
  .edgeTarget false 9 3,
  .chosenDegree false 10 false,
  .oppositeDegree false 10 true,
  .edgeTarget false 10 1,
  .edgeTarget false 10 2,
  .edgeTarget false 10 3,
  .chosenDegree false 11 false,
  .oppositeDegree false 11 true,
  .edgeTarget false 11 0,
  .edgeTarget false 11 1,
  .edgeTarget false 11 2,
  .edgeTarget false 11 3,
  .chosenDegree false 12 false,
  .edgeSource false 12 2,
  .edgeTarget false 12 3,
  .oppositeDegree false 13 true,
  .edgeSource false 13 2,
  .edgeSource false 13 3,
  .oppositeDegree false 14 true,
  .edgeSource false 14 2,
  .edgeSource false 14 3,
  .chosenDegree false 15 false,
  .edgeTarget false 15 3,
  .chosenSum true true,
  .oppositeSum true true,
  .edgeSum true 3 false,
  .chosenDegree true 0 false,
  .oppositeDegree true 0 true,
  .chosenDegree true 1 false,
  .oppositeDegree true 1 true,
  .chosenDegree true 2 false,
  .oppositeDegree true 2 true,
  .chosenDegree true 3 false,
  .oppositeDegree true 3 true,
  .chosenDegree true 4 false,
  .oppositeDegree true 4 true,
  .chosenDegree true 5 false,
  .oppositeDegree true 5 true,
  .chosenDegree true 6 false,
  .oppositeDegree true 6 true,
  .chosenDegree true 7 false,
  .oppositeDegree true 7 true,
  .directionSum true,
  .totalCap 0,
  .exposedJoint true 0,
  .totalCap 1,
  .totalCap 2,
  .mixedOneHot 3 false,
  .mixedChosen false 3 false,
  .mixedChosen true 3 false,
  .mixedOpposite 3,
  .totalCap 4,
  .exposedJoint true 4,
  .mixedOneHot 5 false,
  .mixedChosen false 5 false,
  .mixedChosen true 5 false,
  .mixedOpposite 5,
  .mixedOneHot 6 false,
  .mixedChosen false 6 false,
  .mixedChosen true 6 false,
  .mixedOpposite 6,
  .totalCap 7,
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
  .mixedOneHot 12 false,
  .mixedChosen false 12 false,
  .mixedChosen true 12 false,
  .mixedOpposite 12,
  .totalCap 13,
  .totalCap 14,
  .mixedOneHot 15 false,
  .mixedChosen false 15 false,
  .mixedChosen true 15 false,
  .mixedOpposite 15,
  .exposureLink true 1 1,
  .exposureCap true 1,
  .exposureLink true 2 0,
  .exposureCap true 2,
  .exposureLink true 7 2,
  .exposureCap true 7,
  .exposureLink true 14 0,
  .exposureCap true 14,
  .midpointJoint 11 13 15 2 1,
  .midpointJoint 11 14 15 2 0,
  .crossOpposite false 11 0,
  .crossOpposite false 11 1,
  .mixedFree false 3,
  .receiver false 3,
  .receiver false 5,
  .receiver false 6,
  .receiver false 8,
  .receiver false 9,
  .receiver false 10,
  .receiver false 12,
  .receiver false 15,
  .edgeOverlap true 13 3,
  .edgeOverlap true 14 3,
  .exposedForeign true 13 0,
  .exposedForeign true 14 0,
  .nonneg (.opposite false 0),
  .nonneg (.opposite false 1),
  .nonneg (.opposite false 2),
  .nonneg (.opposite false 4),
  .nonneg (.opposite false 7),
  .nonneg (.free false 1),
  .nonneg (.free false 2),
  .nonneg (.free false 4),
  .nonneg (.free false 7),
  .nonneg (.free false 13),
  .nonneg (.free false 14),
  .nonneg (.edge false 3 0),
  .nonneg (.edge false 3 1),
  .nonneg (.edge false 3 2),
  .nonneg (.edge false 5 0),
  .nonneg (.edge false 5 1),
  .nonneg (.edge false 5 2),
  .nonneg (.edge false 6 0),
  .nonneg (.edge false 6 1),
  .nonneg (.edge false 6 2),
  .nonneg (.edge false 9 1),
  .nonneg (.edge false 10 0),
  .nonneg (.edge true 8 3),
  .nonneg (.edge true 9 3),
  .nonneg (.edge true 10 3),
  .nonneg (.edge true 11 3),
  .nonneg (.edge true 12 3),
  .nonneg (.edge true 15 3),
  .directionLower false,
  .nonneg (.mix 3 1 1),
  .nonneg (.mix 3 1 2),
  .nonneg (.mix 3 1 3),
  .nonneg (.mix 3 1 4),
  .nonneg (.mix 3 2 1),
  .nonneg (.mix 3 2 2),
  .nonneg (.mix 3 4 1),
  .nonneg (.mix 5 1 1),
  .nonneg (.mix 5 1 2),
  .nonneg (.mix 5 1 3),
  .nonneg (.mix 5 1 4),
  .nonneg (.mix 5 2 1),
  .nonneg (.mix 5 2 2),
  .nonneg (.mix 5 4 1),
  .nonneg (.mix 6 1 1),
  .nonneg (.mix 6 1 2),
  .nonneg (.mix 6 1 3),
  .nonneg (.mix 6 1 4),
  .nonneg (.mix 6 2 1),
  .nonneg (.mix 6 2 2),
  .nonneg (.mix 6 4 1),
  .nonneg (.mix 8 1 1),
  .nonneg (.mix 8 1 2),
  .nonneg (.mix 8 1 3),
  .nonneg (.mix 8 1 4),
  .nonneg (.mix 8 2 1),
  .nonneg (.mix 8 2 2),
  .nonneg (.mix 8 4 1),
  .nonneg (.mix 9 1 1),
  .nonneg (.mix 9 1 2),
  .nonneg (.mix 9 1 3),
  .nonneg (.mix 9 1 4),
  .nonneg (.mix 9 2 1),
  .nonneg (.mix 9 2 2),
  .nonneg (.mix 9 4 1),
  .nonneg (.mix 10 1 1),
  .nonneg (.mix 10 1 2),
  .nonneg (.mix 10 1 3),
  .nonneg (.mix 10 1 4),
  .nonneg (.mix 10 2 1),
  .nonneg (.mix 10 2 2),
  .nonneg (.mix 10 4 1),
  .nonneg (.mix 12 1 1),
  .nonneg (.mix 12 1 2),
  .nonneg (.mix 12 1 3),
  .nonneg (.mix 12 1 4),
  .nonneg (.mix 12 2 1),
  .nonneg (.mix 12 2 2),
  .nonneg (.mix 12 3 1),
  .nonneg (.mix 12 4 1),
  .nonneg (.mix 15 1 1),
  .nonneg (.mix 15 1 2),
  .nonneg (.mix 15 1 3),
  .nonneg (.mix 15 1 4),
  .nonneg (.mix 15 2 1),
  .nonneg (.mix 15 2 2),
  .nonneg (.mix 15 4 1),
  .chosenZero false 0,
  .chosenZero false 1,
  .chosenZero false 2,
  .chosenZero false 4,
  .chosenZero false 7,
  .chosenZero false 13,
  .chosenZero false 14,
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

end Q9DisconnectedEightReplay36
