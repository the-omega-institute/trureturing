/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9DisconnectedEightReplay26
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact integer refutation for a disconnected eight-pure representative. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9IntegerProfileReplay
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9DisconnectedRowCatalogue

-- Generated from disconnected-exact.jsonl line 26 by generate.py.
-- Pure false masks [7] and pure true masks [0, 1, 2, 4, 9, 10, 13].
-- Row comments name the source and its explicit colour, mask and axis arguments.
-- Lean checks the annotations against the exact sparse rows and layout.

/-! Verified row and integer certificates for a transverse orbit representative. -/

set_option autoImplicit false

namespace Q9DisconnectedEightReplay26
open D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9IntegerProfileReplay

private def rows : List (Row 314) := [
  -- 0 matrix[0] lower · Q9ProfileRows.chosen_sum(false) [equality, right ≤ left]
  ⟨[(0, -1), (1, -1), (2, -1), (3, -1), (4, -1), (5, -1), (6, -1), (7, -1), (8, -1), (9, -1), (10, -1), (11, -1), (12, -1), (13, -1), (14, -1), (15, -1), (224, 3)], 0⟩,
  -- 1 matrix[1] lower · Q9ProfileRows.opposite_sum(false) [equality, right ≤ left]
  ⟨[(32, -1), (33, -1), (34, -1), (35, -1), (36, -1), (37, -1), (38, -1), (39, -1), (40, -1), (41, -1), (42, -1), (43, -1), (44, -1), (45, -1), (46, -1), (47, -1), (224, 3)], 0⟩,
  -- 2 matrix[2] upper · Q9ProfileRows.free_sum(false) [equality, left ≤ right]
  ⟨[(64, 1), (65, 1), (66, 1), (67, 1), (68, 1), (69, 1), (70, 1), (71, 1), (72, 1), (73, 1), (74, 1), (75, 1), (76, 1), (77, 1), (78, 1), (79, 1), (224, -5)], 0⟩,
  -- 3 matrix[3] lower · Q9ProfileRows.edge_sum(false, 0) [equality, right ≤ left]
  ⟨[(96, -1), (100, -1), (104, -1), (108, -1), (112, -1), (116, -1), (120, -1), (124, -1), (128, -1), (132, -1), (136, -1), (140, -1), (144, -1), (148, -1), (152, -1), (156, -1), (224, 1)], 0⟩,
  -- 4 matrix[4] lower · Q9ProfileRows.edge_sum(false, 1) [equality, right ≤ left]
  ⟨[(97, -1), (101, -1), (105, -1), (109, -1), (113, -1), (117, -1), (121, -1), (125, -1), (129, -1), (133, -1), (137, -1), (141, -1), (145, -1), (149, -1), (153, -1), (157, -1), (224, 1)], 0⟩,
  -- 5 matrix[5] lower · Q9ProfileRows.edge_sum(false, 2) [equality, right ≤ left]
  ⟨[(98, -1), (102, -1), (106, -1), (110, -1), (114, -1), (118, -1), (122, -1), (126, -1), (130, -1), (134, -1), (138, -1), (142, -1), (146, -1), (150, -1), (154, -1), (158, -1), (224, 1)], 0⟩,
  -- 6 matrix[7] upper · Q9ProfileRows.chosen_degree(false, 0) [equality, left ≤ right]
  ⟨[(0, 3), (64, -1), (96, -1), (97, -1), (98, -1), (99, -1)], 0⟩,
  -- 7 matrix[8] lower · Q9ProfileRows.opposite_degree(false, 0) [equality, right ≤ left]
  ⟨[(32, -3), (64, 1), (100, 1), (105, 1), (114, 1), (131, 1)], 0⟩,
  -- 8 matrix[10] upper · Q9ProfileRows.edge_target(false, 0, 0)
  ⟨[(33, -1), (96, 1)], 0⟩,
  -- 9 matrix[13] upper · Q9ProfileRows.edge_source(false, 0, 1)
  ⟨[(0, -1), (97, 1)], 0⟩,
  -- 10 matrix[14] upper · Q9ProfileRows.edge_target(false, 0, 1)
  ⟨[(34, -1), (97, 1)], 0⟩,
  -- 11 matrix[17] upper · Q9ProfileRows.edge_source(false, 0, 2)
  ⟨[(0, -1), (98, 1)], 0⟩,
  -- 12 matrix[18] upper · Q9ProfileRows.edge_target(false, 0, 2)
  ⟨[(36, -1), (98, 1)], 0⟩,
  -- 13 matrix[21] upper · Q9ProfileRows.edge_source(false, 0, 3)
  ⟨[(0, -1), (99, 1)], 0⟩,
  -- 14 matrix[26] lower · Q9ProfileRows.opposite_degree(false, 1) [equality, right ≤ left]
  ⟨[(33, -3), (65, 1), (96, 1), (109, 1), (118, 1), (135, 1)], 0⟩,
  -- 15 matrix[28] upper · Q9ProfileRows.edge_target(false, 1, 0)
  ⟨[(32, -1), (100, 1)], 0⟩,
  -- 16 matrix[31] upper · Q9ProfileRows.edge_source(false, 1, 1)
  ⟨[(1, -1), (101, 1)], 0⟩,
  -- 17 matrix[35] upper · Q9ProfileRows.edge_source(false, 1, 2)
  ⟨[(1, -1), (102, 1)], 0⟩,
  -- 18 matrix[43] upper · Q9ProfileRows.chosen_degree(false, 2) [equality, left ≤ right]
  ⟨[(2, 3), (66, -1), (104, -1), (105, -1), (106, -1), (107, -1)], 0⟩,
  -- 19 matrix[45] upper · Q9ProfileRows.edge_source(false, 2, 0)
  ⟨[(2, -1), (104, 1)], 0⟩,
  -- 20 matrix[50] upper · Q9ProfileRows.edge_target(false, 2, 1)
  ⟨[(32, -1), (105, 1)], 0⟩,
  -- 21 matrix[53] upper · Q9ProfileRows.edge_source(false, 2, 2)
  ⟨[(2, -1), (106, 1)], 0⟩,
  -- 22 matrix[61] lower · Q9ProfileRows.chosen_degree(false, 3) [equality, right ≤ left]
  ⟨[(3, -3), (67, 1), (108, 1), (109, 1), (110, 1), (111, 1)], 0⟩,
  -- 23 matrix[61] upper · Q9ProfileRows.chosen_degree(false, 3) [equality, left ≤ right]
  ⟨[(3, 3), (67, -1), (108, -1), (109, -1), (110, -1), (111, -1)], 0⟩,
  -- 24 matrix[62] upper · Q9ProfileRows.opposite_degree(false, 3) [equality, left ≤ right]
  ⟨[(35, 3), (67, -1), (101, -1), (104, -1), (126, -1), (143, -1)], 0⟩,
  -- 25 matrix[64] upper · Q9ProfileRows.edge_target(false, 3, 0)
  ⟨[(34, -1), (108, 1)], 0⟩,
  -- 26 matrix[68] upper · Q9ProfileRows.edge_target(false, 3, 1)
  ⟨[(33, -1), (109, 1)], 0⟩,
  -- 27 matrix[76] upper · Q9ProfileRows.edge_target(false, 3, 3)
  ⟨[(43, -1), (111, 1)], 0⟩,
  -- 28 matrix[79] lower · Q9ProfileRows.chosen_degree(false, 4) [equality, right ≤ left]
  ⟨[(4, -3), (68, 1), (112, 1), (113, 1), (114, 1), (115, 1)], 0⟩,
  -- 29 matrix[80] upper · Q9ProfileRows.opposite_degree(false, 4) [equality, left ≤ right]
  ⟨[(36, 3), (68, -1), (98, -1), (116, -1), (121, -1), (147, -1)], 0⟩,
  -- 30 matrix[81] upper · Q9ProfileRows.edge_source(false, 4, 0)
  ⟨[(4, -1), (112, 1)], 0⟩,
  -- 31 matrix[85] upper · Q9ProfileRows.edge_source(false, 4, 1)
  ⟨[(4, -1), (113, 1)], 0⟩,
  -- 32 matrix[93] upper · Q9ProfileRows.edge_source(false, 4, 3)
  ⟨[(4, -1), (115, 1)], 0⟩,
  -- 33 matrix[97] lower · Q9ProfileRows.chosen_degree(false, 5) [equality, right ≤ left]
  ⟨[(5, -3), (69, 1), (116, 1), (117, 1), (118, 1), (119, 1)], 0⟩,
  -- 34 matrix[97] upper · Q9ProfileRows.chosen_degree(false, 5) [equality, left ≤ right]
  ⟨[(5, 3), (69, -1), (116, -1), (117, -1), (118, -1), (119, -1)], 0⟩,
  -- 35 matrix[98] upper · Q9ProfileRows.opposite_degree(false, 5) [equality, left ≤ right]
  ⟨[(37, 3), (69, -1), (102, -1), (112, -1), (125, -1), (151, -1)], 0⟩,
  -- 36 matrix[100] upper · Q9ProfileRows.edge_target(false, 5, 0)
  ⟨[(36, -1), (116, 1)], 0⟩,
  -- 37 matrix[108] upper · Q9ProfileRows.edge_target(false, 5, 2)
  ⟨[(33, -1), (118, 1)], 0⟩,
  -- 38 matrix[112] upper · Q9ProfileRows.edge_target(false, 5, 3)
  ⟨[(45, -1), (119, 1)], 0⟩,
  -- 39 matrix[115] lower · Q9ProfileRows.chosen_degree(false, 6) [equality, right ≤ left]
  ⟨[(6, -3), (70, 1), (120, 1), (121, 1), (122, 1), (123, 1)], 0⟩,
  -- 40 matrix[115] upper · Q9ProfileRows.chosen_degree(false, 6) [equality, left ≤ right]
  ⟨[(6, 3), (70, -1), (120, -1), (121, -1), (122, -1), (123, -1)], 0⟩,
  -- 41 matrix[116] lower · Q9ProfileRows.opposite_degree(false, 6) [equality, right ≤ left]
  ⟨[(38, -3), (70, 1), (106, 1), (113, 1), (124, 1), (155, 1)], 0⟩,
  -- 42 matrix[116] upper · Q9ProfileRows.opposite_degree(false, 6) [equality, left ≤ right]
  ⟨[(38, 3), (70, -1), (106, -1), (113, -1), (124, -1), (155, -1)], 0⟩,
  -- 43 matrix[122] upper · Q9ProfileRows.edge_target(false, 6, 1)
  ⟨[(36, -1), (121, 1)], 0⟩,
  -- 44 matrix[126] upper · Q9ProfileRows.edge_target(false, 6, 2)
  ⟨[(34, -1), (122, 1)], 0⟩,
  -- 45 matrix[130] upper · Q9ProfileRows.edge_target(false, 6, 3)
  ⟨[(46, -1), (123, 1)], 0⟩,
  -- 46 matrix[133] upper · Q9ProfileRows.chosen_degree(false, 7) [equality, left ≤ right]
  ⟨[(7, 3), (71, -1), (124, -1), (125, -1), (126, -1), (127, -1)], 0⟩,
  -- 47 matrix[134] lower · Q9ProfileRows.opposite_degree(false, 7) [equality, right ≤ left]
  ⟨[(39, -3), (71, 1), (110, 1), (117, 1), (120, 1), (159, 1)], 0⟩,
  -- 48 matrix[136] upper · Q9ProfileRows.edge_target(false, 7, 0)
  ⟨[(38, -1), (124, 1)], 0⟩,
  -- 49 matrix[140] upper · Q9ProfileRows.edge_target(false, 7, 1)
  ⟨[(37, -1), (125, 1)], 0⟩,
  -- 50 matrix[144] upper · Q9ProfileRows.edge_target(false, 7, 2)
  ⟨[(35, -1), (126, 1)], 0⟩,
  -- 51 matrix[148] upper · Q9ProfileRows.edge_target(false, 7, 3)
  ⟨[(47, -1), (127, 1)], 0⟩,
  -- 52 matrix[151] lower · Q9ProfileRows.chosen_degree(false, 8) [equality, right ≤ left]
  ⟨[(8, -3), (72, 1), (128, 1), (129, 1), (130, 1), (131, 1)], 0⟩,
  -- 53 matrix[151] upper · Q9ProfileRows.chosen_degree(false, 8) [equality, left ≤ right]
  ⟨[(8, 3), (72, -1), (128, -1), (129, -1), (130, -1), (131, -1)], 0⟩,
  -- 54 matrix[152] lower · Q9ProfileRows.opposite_degree(false, 8) [equality, right ≤ left]
  ⟨[(40, -3), (72, 1), (99, 1), (132, 1), (137, 1), (146, 1)], 0⟩,
  -- 55 matrix[152] upper · Q9ProfileRows.opposite_degree(false, 8) [equality, left ≤ right]
  ⟨[(40, 3), (72, -1), (99, -1), (132, -1), (137, -1), (146, -1)], 0⟩,
  -- 56 matrix[154] upper · Q9ProfileRows.edge_target(false, 8, 0)
  ⟨[(41, -1), (128, 1)], 0⟩,
  -- 57 matrix[158] upper · Q9ProfileRows.edge_target(false, 8, 1)
  ⟨[(42, -1), (129, 1)], 0⟩,
  -- 58 matrix[161] upper · Q9ProfileRows.edge_source(false, 8, 2)
  ⟨[(8, -1), (130, 1)], 0⟩,
  -- 59 matrix[169] upper · Q9ProfileRows.chosen_degree(false, 9) [equality, left ≤ right]
  ⟨[(9, 3), (73, -1), (132, -1), (133, -1), (134, -1), (135, -1)], 0⟩,
  -- 60 matrix[171] upper · Q9ProfileRows.edge_source(false, 9, 0)
  ⟨[(9, -1), (132, 1)], 0⟩,
  -- 61 matrix[175] upper · Q9ProfileRows.edge_source(false, 9, 1)
  ⟨[(9, -1), (133, 1)], 0⟩,
  -- 62 matrix[179] upper · Q9ProfileRows.edge_source(false, 9, 2)
  ⟨[(9, -1), (134, 1)], 0⟩,
  -- 63 matrix[180] upper · Q9ProfileRows.edge_target(false, 9, 2)
  ⟨[(45, -1), (134, 1)], 0⟩,
  -- 64 matrix[188] lower · Q9ProfileRows.opposite_degree(false, 10) [equality, right ≤ left]
  ⟨[(42, -3), (74, 1), (107, 1), (129, 1), (140, 1), (154, 1)], 0⟩,
  -- 65 matrix[189] upper · Q9ProfileRows.edge_source(false, 10, 0)
  ⟨[(10, -1), (136, 1)], 0⟩,
  -- 66 matrix[193] upper · Q9ProfileRows.edge_source(false, 10, 1)
  ⟨[(10, -1), (137, 1)], 0⟩,
  -- 67 matrix[197] upper · Q9ProfileRows.edge_source(false, 10, 2)
  ⟨[(10, -1), (138, 1)], 0⟩,
  -- 68 matrix[205] lower · Q9ProfileRows.chosen_degree(false, 11) [equality, right ≤ left]
  ⟨[(11, -3), (75, 1), (140, 1), (141, 1), (142, 1), (143, 1)], 0⟩,
  -- 69 matrix[206] upper · Q9ProfileRows.opposite_degree(false, 11) [equality, left ≤ right]
  ⟨[(43, 3), (75, -1), (111, -1), (133, -1), (136, -1), (158, -1)], 0⟩,
  -- 70 matrix[208] upper · Q9ProfileRows.edge_target(false, 11, 0)
  ⟨[(42, -1), (140, 1)], 0⟩,
  -- 71 matrix[212] upper · Q9ProfileRows.edge_target(false, 11, 1)
  ⟨[(41, -1), (141, 1)], 0⟩,
  -- 72 matrix[215] upper · Q9ProfileRows.edge_source(false, 11, 2)
  ⟨[(11, -1), (142, 1)], 0⟩,
  -- 73 matrix[219] upper · Q9ProfileRows.edge_source(false, 11, 3)
  ⟨[(11, -1), (143, 1)], 0⟩,
  -- 74 matrix[223] lower · Q9ProfileRows.chosen_degree(false, 12) [equality, right ≤ left]
  ⟨[(12, -3), (76, 1), (144, 1), (145, 1), (146, 1), (147, 1)], 0⟩,
  -- 75 matrix[224] upper · Q9ProfileRows.opposite_degree(false, 12) [equality, left ≤ right]
  ⟨[(44, 3), (76, -1), (115, -1), (130, -1), (148, -1), (153, -1)], 0⟩,
  -- 76 matrix[229] upper · Q9ProfileRows.edge_source(false, 12, 1)
  ⟨[(12, -1), (145, 1)], 0⟩,
  -- 77 matrix[234] upper · Q9ProfileRows.edge_target(false, 12, 2)
  ⟨[(40, -1), (146, 1)], 0⟩,
  -- 78 matrix[241] lower · Q9ProfileRows.chosen_degree(false, 13) [equality, right ≤ left]
  ⟨[(13, -3), (77, 1), (148, 1), (149, 1), (150, 1), (151, 1)], 0⟩,
  -- 79 matrix[243] upper · Q9ProfileRows.edge_source(false, 13, 0)
  ⟨[(13, -1), (148, 1)], 0⟩,
  -- 80 matrix[247] upper · Q9ProfileRows.edge_source(false, 13, 1)
  ⟨[(13, -1), (149, 1)], 0⟩,
  -- 81 matrix[252] upper · Q9ProfileRows.edge_target(false, 13, 2)
  ⟨[(41, -1), (150, 1)], 0⟩,
  -- 82 matrix[255] upper · Q9ProfileRows.edge_source(false, 13, 3)
  ⟨[(13, -1), (151, 1)], 0⟩,
  -- 83 matrix[259] lower · Q9ProfileRows.chosen_degree(false, 14) [equality, right ≤ left]
  ⟨[(14, -3), (78, 1), (152, 1), (153, 1), (154, 1), (155, 1)], 0⟩,
  -- 84 matrix[259] upper · Q9ProfileRows.chosen_degree(false, 14) [equality, left ≤ right]
  ⟨[(14, 3), (78, -1), (152, -1), (153, -1), (154, -1), (155, -1)], 0⟩,
  -- 85 matrix[260] lower · Q9ProfileRows.opposite_degree(false, 14) [equality, right ≤ left]
  ⟨[(46, -3), (78, 1), (123, 1), (138, 1), (145, 1), (156, 1)], 0⟩,
  -- 86 matrix[260] upper · Q9ProfileRows.opposite_degree(false, 14) [equality, left ≤ right]
  ⟨[(46, 3), (78, -1), (123, -1), (138, -1), (145, -1), (156, -1)], 0⟩,
  -- 87 matrix[261] upper · Q9ProfileRows.edge_source(false, 14, 0)
  ⟨[(14, -1), (152, 1)], 0⟩,
  -- 88 matrix[265] upper · Q9ProfileRows.edge_source(false, 14, 1)
  ⟨[(14, -1), (153, 1)], 0⟩,
  -- 89 matrix[266] upper · Q9ProfileRows.edge_target(false, 14, 1)
  ⟨[(44, -1), (153, 1)], 0⟩,
  -- 90 matrix[270] upper · Q9ProfileRows.edge_target(false, 14, 2)
  ⟨[(42, -1), (154, 1)], 0⟩,
  -- 91 matrix[277] lower · Q9ProfileRows.chosen_degree(false, 15) [equality, right ≤ left]
  ⟨[(15, -3), (79, 1), (156, 1), (157, 1), (158, 1), (159, 1)], 0⟩,
  -- 92 matrix[277] upper · Q9ProfileRows.chosen_degree(false, 15) [equality, left ≤ right]
  ⟨[(15, 3), (79, -1), (156, -1), (157, -1), (158, -1), (159, -1)], 0⟩,
  -- 93 matrix[278] lower · Q9ProfileRows.opposite_degree(false, 15) [equality, right ≤ left]
  ⟨[(47, -3), (79, 1), (127, 1), (142, 1), (149, 1), (152, 1)], 0⟩,
  -- 94 matrix[279] upper · Q9ProfileRows.edge_source(false, 15, 0)
  ⟨[(15, -1), (156, 1)], 0⟩,
  -- 95 matrix[280] upper · Q9ProfileRows.edge_target(false, 15, 0)
  ⟨[(46, -1), (156, 1)], 0⟩,
  -- 96 matrix[284] upper · Q9ProfileRows.edge_target(false, 15, 1)
  ⟨[(45, -1), (157, 1)], 0⟩,
  -- 97 matrix[288] upper · Q9ProfileRows.edge_target(false, 15, 2)
  ⟨[(43, -1), (158, 1)], 0⟩,
  -- 98 matrix[295] lower · Q9ProfileRows.chosen_sum(true) [equality, right ≤ left]
  ⟨[(16, -1), (17, -1), (18, -1), (19, -1), (20, -1), (21, -1), (22, -1), (23, -1), (24, -1), (25, -1), (26, -1), (27, -1), (28, -1), (29, -1), (30, -1), (31, -1), (225, 3)], 0⟩,
  -- 99 matrix[296] lower · Q9ProfileRows.opposite_sum(true) [equality, right ≤ left]
  ⟨[(48, -1), (49, -1), (50, -1), (51, -1), (52, -1), (53, -1), (54, -1), (55, -1), (56, -1), (57, -1), (58, -1), (59, -1), (60, -1), (61, -1), (62, -1), (63, -1), (225, 3)], 0⟩,
  -- 100 matrix[297] lower · Q9ProfileRows.free_sum(true) [equality, right ≤ left]
  ⟨[(80, -1), (81, -1), (82, -1), (83, -1), (84, -1), (85, -1), (86, -1), (87, -1), (88, -1), (89, -1), (90, -1), (91, -1), (92, -1), (93, -1), (94, -1), (95, -1), (225, 5)], 0⟩,
  -- 101 matrix[299] upper · Q9ProfileRows.edge_sum(true, 1) [equality, left ≤ right]
  ⟨[(161, 1), (165, 1), (169, 1), (173, 1), (177, 1), (181, 1), (185, 1), (189, 1), (193, 1), (197, 1), (201, 1), (205, 1), (209, 1), (213, 1), (217, 1), (221, 1), (225, -1)], 0⟩,
  -- 102 matrix[300] upper · Q9ProfileRows.edge_sum(true, 2) [equality, left ≤ right]
  ⟨[(162, 1), (166, 1), (170, 1), (174, 1), (178, 1), (182, 1), (186, 1), (190, 1), (194, 1), (198, 1), (202, 1), (206, 1), (210, 1), (214, 1), (218, 1), (222, 1), (225, -1)], 0⟩,
  -- 103 matrix[301] lower · Q9ProfileRows.edge_sum(true, 3) [equality, right ≤ left]
  ⟨[(163, -1), (167, -1), (171, -1), (175, -1), (179, -1), (183, -1), (187, -1), (191, -1), (195, -1), (199, -1), (203, -1), (207, -1), (211, -1), (215, -1), (219, -1), (223, -1), (225, 1)], 0⟩,
  -- 104 matrix[302] upper · Q9ProfileRows.chosen_degree(true, 0) [equality, left ≤ right]
  ⟨[(16, 3), (80, -1), (160, -1), (161, -1), (162, -1), (163, -1)], 0⟩,
  -- 105 matrix[303] lower · Q9ProfileRows.opposite_degree(true, 0) [equality, right ≤ left]
  ⟨[(48, -3), (80, 1), (164, 1), (169, 1), (178, 1), (195, 1)], 0⟩,
  -- 106 matrix[317] upper · Q9ProfileRows.edge_target(true, 0, 3)
  ⟨[(56, -1), (163, 1)], 0⟩,
  -- 107 matrix[320] upper · Q9ProfileRows.chosen_degree(true, 1) [equality, left ≤ right]
  ⟨[(17, 3), (81, -1), (164, -1), (165, -1), (166, -1), (167, -1)], 0⟩,
  -- 108 matrix[321] lower · Q9ProfileRows.opposite_degree(true, 1) [equality, right ≤ left]
  ⟨[(49, -3), (81, 1), (160, 1), (173, 1), (182, 1), (199, 1)], 0⟩,
  -- 109 matrix[327] upper · Q9ProfileRows.edge_target(true, 1, 1)
  ⟨[(51, -1), (165, 1)], 0⟩,
  -- 110 matrix[338] lower · Q9ProfileRows.chosen_degree(true, 2) [equality, right ≤ left]
  ⟨[(18, -3), (82, 1), (168, 1), (169, 1), (170, 1), (171, 1)], 0⟩,
  -- 111 matrix[338] upper · Q9ProfileRows.chosen_degree(true, 2) [equality, left ≤ right]
  ⟨[(18, 3), (82, -1), (168, -1), (169, -1), (170, -1), (171, -1)], 0⟩,
  -- 112 matrix[339] lower · Q9ProfileRows.opposite_degree(true, 2) [equality, right ≤ left]
  ⟨[(50, -3), (82, 1), (161, 1), (172, 1), (186, 1), (203, 1)], 0⟩,
  -- 113 matrix[341] upper · Q9ProfileRows.edge_target(true, 2, 0)
  ⟨[(51, -1), (168, 1)], 0⟩,
  -- 114 matrix[349] upper · Q9ProfileRows.edge_target(true, 2, 2)
  ⟨[(54, -1), (170, 1)], 0⟩,
  -- 115 matrix[356] lower · Q9ProfileRows.chosen_degree(true, 3) [equality, right ≤ left]
  ⟨[(19, -3), (83, 1), (172, 1), (173, 1), (174, 1), (175, 1)], 0⟩,
  -- 116 matrix[356] upper · Q9ProfileRows.chosen_degree(true, 3) [equality, left ≤ right]
  ⟨[(19, 3), (83, -1), (172, -1), (173, -1), (174, -1), (175, -1)], 0⟩,
  -- 117 matrix[357] lower · Q9ProfileRows.opposite_degree(true, 3) [equality, right ≤ left]
  ⟨[(51, -3), (83, 1), (165, 1), (168, 1), (190, 1), (207, 1)], 0⟩,
  -- 118 matrix[357] upper · Q9ProfileRows.opposite_degree(true, 3) [equality, left ≤ right]
  ⟨[(51, 3), (83, -1), (165, -1), (168, -1), (190, -1), (207, -1)], 0⟩,
  -- 119 matrix[367] upper · Q9ProfileRows.edge_target(true, 3, 2)
  ⟨[(55, -1), (174, 1)], 0⟩,
  -- 120 matrix[374] upper · Q9ProfileRows.chosen_degree(true, 4) [equality, left ≤ right]
  ⟨[(20, 3), (84, -1), (176, -1), (177, -1), (178, -1), (179, -1)], 0⟩,
  -- 121 matrix[375] lower · Q9ProfileRows.opposite_degree(true, 4) [equality, right ≤ left]
  ⟨[(52, -3), (84, 1), (162, 1), (180, 1), (185, 1), (211, 1)], 0⟩,
  -- 122 matrix[381] upper · Q9ProfileRows.edge_target(true, 4, 1)
  ⟨[(54, -1), (177, 1)], 0⟩,
  -- 123 matrix[389] upper · Q9ProfileRows.edge_target(true, 4, 3)
  ⟨[(60, -1), (179, 1)], 0⟩,
  -- 124 matrix[392] upper · Q9ProfileRows.chosen_degree(true, 5) [equality, left ≤ right]
  ⟨[(21, 3), (85, -1), (180, -1), (181, -1), (182, -1), (183, -1)], 0⟩,
  -- 125 matrix[393] lower · Q9ProfileRows.opposite_degree(true, 5) [equality, right ≤ left]
  ⟨[(53, -3), (85, 1), (166, 1), (176, 1), (189, 1), (215, 1)], 0⟩,
  -- 126 matrix[398] upper · Q9ProfileRows.edge_source(true, 5, 1)
  ⟨[(21, -1), (181, 1)], 0⟩,
  -- 127 matrix[399] upper · Q9ProfileRows.edge_target(true, 5, 1)
  ⟨[(55, -1), (181, 1)], 0⟩,
  -- 128 matrix[410] lower · Q9ProfileRows.chosen_degree(true, 6) [equality, right ≤ left]
  ⟨[(22, -3), (86, 1), (184, 1), (185, 1), (186, 1), (187, 1)], 0⟩,
  -- 129 matrix[411] upper · Q9ProfileRows.opposite_degree(true, 6) [equality, left ≤ right]
  ⟨[(54, 3), (86, -1), (170, -1), (177, -1), (188, -1), (219, -1)], 0⟩,
  -- 130 matrix[413] upper · Q9ProfileRows.edge_target(true, 6, 0)
  ⟨[(55, -1), (184, 1)], 0⟩,
  -- 131 matrix[428] lower · Q9ProfileRows.chosen_degree(true, 7) [equality, right ≤ left]
  ⟨[(23, -3), (87, 1), (188, 1), (189, 1), (190, 1), (191, 1)], 0⟩,
  -- 132 matrix[429] upper · Q9ProfileRows.opposite_degree(true, 7) [equality, left ≤ right]
  ⟨[(55, 3), (87, -1), (174, -1), (181, -1), (184, -1), (223, -1)], 0⟩,
  -- 133 matrix[430] upper · Q9ProfileRows.edge_source(true, 7, 0)
  ⟨[(23, -1), (188, 1)], 0⟩,
  -- 134 matrix[438] upper · Q9ProfileRows.edge_source(true, 7, 2)
  ⟨[(23, -1), (190, 1)], 0⟩,
  -- 135 matrix[442] upper · Q9ProfileRows.edge_source(true, 7, 3)
  ⟨[(23, -1), (191, 1)], 0⟩,
  -- 136 matrix[446] upper · Q9ProfileRows.chosen_degree(true, 8) [equality, left ≤ right]
  ⟨[(24, 3), (88, -1), (192, -1), (193, -1), (194, -1), (195, -1)], 0⟩,
  -- 137 matrix[447] lower · Q9ProfileRows.opposite_degree(true, 8) [equality, right ≤ left]
  ⟨[(56, -3), (88, 1), (163, 1), (196, 1), (201, 1), (210, 1)], 0⟩,
  -- 138 matrix[464] upper · Q9ProfileRows.chosen_degree(true, 9) [equality, left ≤ right]
  ⟨[(25, 3), (89, -1), (196, -1), (197, -1), (198, -1), (199, -1)], 0⟩,
  -- 139 matrix[465] lower · Q9ProfileRows.opposite_degree(true, 9) [equality, right ≤ left]
  ⟨[(57, -3), (89, 1), (167, 1), (192, 1), (205, 1), (214, 1)], 0⟩,
  -- 140 matrix[471] upper · Q9ProfileRows.edge_target(true, 9, 1)
  ⟨[(59, -1), (197, 1)], 0⟩,
  -- 141 matrix[482] lower · Q9ProfileRows.chosen_degree(true, 10) [equality, right ≤ left]
  ⟨[(26, -3), (90, 1), (200, 1), (201, 1), (202, 1), (203, 1)], 0⟩,
  -- 142 matrix[482] upper · Q9ProfileRows.chosen_degree(true, 10) [equality, left ≤ right]
  ⟨[(26, 3), (90, -1), (200, -1), (201, -1), (202, -1), (203, -1)], 0⟩,
  -- 143 matrix[483] lower · Q9ProfileRows.opposite_degree(true, 10) [equality, right ≤ left]
  ⟨[(58, -3), (90, 1), (171, 1), (193, 1), (204, 1), (218, 1)], 0⟩,
  -- 144 matrix[483] upper · Q9ProfileRows.opposite_degree(true, 10) [equality, left ≤ right]
  ⟨[(58, 3), (90, -1), (171, -1), (193, -1), (204, -1), (218, -1)], 0⟩,
  -- 145 matrix[485] upper · Q9ProfileRows.edge_target(true, 10, 0)
  ⟨[(59, -1), (200, 1)], 0⟩,
  -- 146 matrix[493] upper · Q9ProfileRows.edge_target(true, 10, 2)
  ⟨[(62, -1), (202, 1)], 0⟩,
  -- 147 matrix[500] lower · Q9ProfileRows.chosen_degree(true, 11) [equality, right ≤ left]
  ⟨[(27, -3), (91, 1), (204, 1), (205, 1), (206, 1), (207, 1)], 0⟩,
  -- 148 matrix[500] upper · Q9ProfileRows.chosen_degree(true, 11) [equality, left ≤ right]
  ⟨[(27, 3), (91, -1), (204, -1), (205, -1), (206, -1), (207, -1)], 0⟩,
  -- 149 matrix[501] lower · Q9ProfileRows.opposite_degree(true, 11) [equality, right ≤ left]
  ⟨[(59, -3), (91, 1), (175, 1), (197, 1), (200, 1), (222, 1)], 0⟩,
  -- 150 matrix[501] upper · Q9ProfileRows.opposite_degree(true, 11) [equality, left ≤ right]
  ⟨[(59, 3), (91, -1), (175, -1), (197, -1), (200, -1), (222, -1)], 0⟩,
  -- 151 matrix[510] upper · Q9ProfileRows.edge_source(true, 11, 2)
  ⟨[(27, -1), (206, 1)], 0⟩,
  -- 152 matrix[518] upper · Q9ProfileRows.chosen_degree(true, 12) [equality, left ≤ right]
  ⟨[(28, 3), (92, -1), (208, -1), (209, -1), (210, -1), (211, -1)], 0⟩,
  -- 153 matrix[519] lower · Q9ProfileRows.opposite_degree(true, 12) [equality, right ≤ left]
  ⟨[(60, -3), (92, 1), (179, 1), (194, 1), (212, 1), (217, 1)], 0⟩,
  -- 154 matrix[524] upper · Q9ProfileRows.edge_source(true, 12, 1)
  ⟨[(28, -1), (209, 1)], 0⟩,
  -- 155 matrix[536] upper · Q9ProfileRows.chosen_degree(true, 13) [equality, left ≤ right]
  ⟨[(29, 3), (93, -1), (212, -1), (213, -1), (214, -1), (215, -1)], 0⟩,
  -- 156 matrix[537] lower · Q9ProfileRows.opposite_degree(true, 13) [equality, right ≤ left]
  ⟨[(61, -3), (93, 1), (183, 1), (198, 1), (208, 1), (221, 1)], 0⟩,
  -- 157 matrix[543] upper · Q9ProfileRows.edge_target(true, 13, 1)
  ⟨[(63, -1), (213, 1)], 0⟩,
  -- 158 matrix[554] lower · Q9ProfileRows.chosen_degree(true, 14) [equality, right ≤ left]
  ⟨[(30, -3), (94, 1), (216, 1), (217, 1), (218, 1), (219, 1)], 0⟩,
  -- 159 matrix[555] upper · Q9ProfileRows.opposite_degree(true, 14) [equality, left ≤ right]
  ⟨[(62, 3), (94, -1), (187, -1), (202, -1), (209, -1), (220, -1)], 0⟩,
  -- 160 matrix[572] lower · Q9ProfileRows.chosen_degree(true, 15) [equality, right ≤ left]
  ⟨[(31, -3), (95, 1), (220, 1), (221, 1), (222, 1), (223, 1)], 0⟩,
  -- 161 matrix[573] upper · Q9ProfileRows.opposite_degree(true, 15) [equality, left ≤ right]
  ⟨[(63, 3), (95, -1), (191, -1), (206, -1), (213, -1), (216, -1)], 0⟩,
  -- 162 matrix[590] lower · Q9ProfileRows.direction_sum() [equality, right ≤ left]
  ⟨[(224, -1), (225, -1)], -43⟩,
  -- 163 matrix[591] upper · Q9ProfileRows.total_cap(0)
  ⟨[(0, 1), (16, 1), (32, 1), (48, 1)], 17⟩,
  -- 164 matrix[592] upper · Q9ProfileRows.exposed_joint_cap(true, 0)
  ⟨[(0, 2), (16, 2), (32, 1), (48, 1)], 29⟩,
  -- 165 matrix[594] upper · Q9ProfileRows.total_cap(1)
  ⟨[(1, 1), (17, 1), (33, 1), (49, 1)], 17⟩,
  -- 166 matrix[597] upper · Q9ProfileRows.total_cap(2)
  ⟨[(2, 1), (18, 1), (34, 1), (50, 1)], 17⟩,
  -- 167 matrix[601] upper · Q9ProfileRows.mixed_one_hot(3) [equality, left ≤ right]
  ⟨[(226, 1), (227, 1), (228, 1), (229, 1), (230, 1), (231, 1), (232, 1), (233, 1), (234, 1), (235, 1)], 1⟩,
  -- 168 matrix[602] upper · Q9ProfileRows.mixed_chosen(false, 3) [equality, left ≤ right]
  ⟨[(3, 1), (226, -1), (227, -1), (228, -1), (229, -1), (230, -1), (231, -2), (232, -2), (233, -3), (234, -4), (235, -5)], 0⟩,
  -- 169 matrix[603] upper · Q9ProfileRows.mixed_chosen(true, 3) [equality, left ≤ right]
  ⟨[(19, 1), (226, -1), (227, -2), (228, -3), (229, -4), (230, -5), (231, -1), (232, -2), (233, -1), (234, -1), (235, -1)], 0⟩,
  -- 170 matrix[604] upper · Q9ProfileRows.mixed_opposite_cap(3)
  ⟨[(35, 1), (51, 1), (226, -15), (227, -14), (228, -13), (229, -11), (230, -9), (231, -14), (232, -13), (233, -13), (234, -11), (235, -9)], 0⟩,
  -- 171 matrix[605] upper · Q9ProfileRows.total_cap(4)
  ⟨[(4, 1), (20, 1), (36, 1), (52, 1)], 17⟩,
  -- 172 matrix[609] upper · Q9ProfileRows.mixed_one_hot(5) [equality, left ≤ right]
  ⟨[(236, 1), (237, 1), (238, 1), (239, 1), (240, 1), (241, 1), (242, 1), (243, 1), (244, 1), (245, 1)], 1⟩,
  -- 173 matrix[610] upper · Q9ProfileRows.mixed_chosen(false, 5) [equality, left ≤ right]
  ⟨[(5, 1), (236, -1), (237, -1), (238, -1), (239, -1), (240, -1), (241, -2), (242, -2), (243, -3), (244, -4), (245, -5)], 0⟩,
  -- 174 matrix[611] upper · Q9ProfileRows.mixed_chosen(true, 5) [equality, left ≤ right]
  ⟨[(21, 1), (236, -1), (237, -2), (238, -3), (239, -4), (240, -5), (241, -1), (242, -2), (243, -1), (244, -1), (245, -1)], 0⟩,
  -- 175 matrix[612] upper · Q9ProfileRows.mixed_opposite_cap(5)
  ⟨[(37, 1), (53, 1), (236, -15), (237, -14), (238, -13), (239, -11), (240, -9), (241, -14), (242, -13), (243, -13), (244, -11), (245, -9)], 0⟩,
  -- 176 matrix[614] upper · Q9ProfileRows.mixed_one_hot(6) [equality, left ≤ right]
  ⟨[(246, 1), (247, 1), (248, 1), (249, 1), (250, 1), (251, 1), (252, 1), (253, 1), (254, 1), (255, 1)], 1⟩,
  -- 177 matrix[615] upper · Q9ProfileRows.mixed_chosen(false, 6) [equality, left ≤ right]
  ⟨[(6, 1), (246, -1), (247, -1), (248, -1), (249, -1), (250, -1), (251, -2), (252, -2), (253, -3), (254, -4), (255, -5)], 0⟩,
  -- 178 matrix[616] upper · Q9ProfileRows.mixed_chosen(true, 6) [equality, left ≤ right]
  ⟨[(22, 1), (246, -1), (247, -2), (248, -3), (249, -4), (250, -5), (251, -1), (252, -2), (253, -1), (254, -1), (255, -1)], 0⟩,
  -- 179 matrix[617] upper · Q9ProfileRows.mixed_opposite_cap(6)
  ⟨[(38, 1), (54, 1), (246, -15), (247, -14), (248, -13), (249, -11), (250, -9), (251, -14), (252, -13), (253, -13), (254, -11), (255, -9)], 0⟩,
  -- 180 matrix[618] upper · Q9ProfileRows.total_cap(7)
  ⟨[(7, 1), (23, 1), (39, 1), (55, 1)], 17⟩,
  -- 181 matrix[619] upper · Q9ProfileRows.exposed_joint_cap(false, 7)
  ⟨[(7, 2), (23, 2), (39, 1), (55, 1)], 29⟩,
  -- 182 matrix[622] upper · Q9ProfileRows.mixed_one_hot(8) [equality, left ≤ right]
  ⟨[(256, 1), (257, 1), (258, 1), (259, 1), (260, 1), (261, 1), (262, 1), (263, 1), (264, 1), (265, 1)], 1⟩,
  -- 183 matrix[623] upper · Q9ProfileRows.mixed_chosen(false, 8) [equality, left ≤ right]
  ⟨[(8, 1), (256, -1), (257, -1), (258, -1), (259, -1), (260, -1), (261, -2), (262, -2), (263, -3), (264, -4), (265, -5)], 0⟩,
  -- 184 matrix[624] upper · Q9ProfileRows.mixed_chosen(true, 8) [equality, left ≤ right]
  ⟨[(24, 1), (256, -1), (257, -2), (258, -3), (259, -4), (260, -5), (261, -1), (262, -2), (263, -1), (264, -1), (265, -1)], 0⟩,
  -- 185 matrix[625] upper · Q9ProfileRows.mixed_opposite_cap(8)
  ⟨[(40, 1), (56, 1), (256, -15), (257, -14), (258, -13), (259, -11), (260, -9), (261, -14), (262, -13), (263, -13), (264, -11), (265, -9)], 0⟩,
  -- 186 matrix[626] upper · Q9ProfileRows.total_cap(9)
  ⟨[(9, 1), (25, 1), (41, 1), (57, 1)], 17⟩,
  -- 187 matrix[627] upper · Q9ProfileRows.exposed_joint_cap(true, 9)
  ⟨[(9, 2), (25, 2), (41, 1), (57, 1)], 29⟩,
  -- 188 matrix[629] upper · Q9ProfileRows.total_cap(10)
  ⟨[(10, 1), (26, 1), (42, 1), (58, 1)], 17⟩,
  -- 189 matrix[630] upper · Q9ProfileRows.exposed_joint_cap(true, 10)
  ⟨[(10, 2), (26, 2), (42, 1), (58, 1)], 29⟩,
  -- 190 matrix[633] upper · Q9ProfileRows.mixed_one_hot(11) [equality, left ≤ right]
  ⟨[(266, 1), (267, 1), (268, 1), (269, 1), (270, 1), (271, 1), (272, 1), (273, 1), (274, 1), (275, 1)], 1⟩,
  -- 191 matrix[634] upper · Q9ProfileRows.mixed_chosen(false, 11) [equality, left ≤ right]
  ⟨[(11, 1), (266, -1), (267, -1), (268, -1), (269, -1), (270, -1), (271, -2), (272, -2), (273, -3), (274, -4), (275, -5)], 0⟩,
  -- 192 matrix[635] upper · Q9ProfileRows.mixed_chosen(true, 11) [equality, left ≤ right]
  ⟨[(27, 1), (266, -1), (267, -2), (268, -3), (269, -4), (270, -5), (271, -1), (272, -2), (273, -1), (274, -1), (275, -1)], 0⟩,
  -- 193 matrix[636] upper · Q9ProfileRows.mixed_opposite_cap(11)
  ⟨[(43, 1), (59, 1), (266, -15), (267, -14), (268, -13), (269, -11), (270, -9), (271, -14), (272, -13), (273, -13), (274, -11), (275, -9)], 0⟩,
  -- 194 matrix[638] upper · Q9ProfileRows.mixed_one_hot(12) [equality, left ≤ right]
  ⟨[(276, 1), (277, 1), (278, 1), (279, 1), (280, 1), (281, 1), (282, 1), (283, 1), (284, 1), (285, 1)], 1⟩,
  -- 195 matrix[639] upper · Q9ProfileRows.mixed_chosen(false, 12) [equality, left ≤ right]
  ⟨[(12, 1), (276, -1), (277, -1), (278, -1), (279, -1), (280, -1), (281, -2), (282, -2), (283, -3), (284, -4), (285, -5)], 0⟩,
  -- 196 matrix[640] upper · Q9ProfileRows.mixed_chosen(true, 12) [equality, left ≤ right]
  ⟨[(28, 1), (276, -1), (277, -2), (278, -3), (279, -4), (280, -5), (281, -1), (282, -2), (283, -1), (284, -1), (285, -1)], 0⟩,
  -- 197 matrix[641] upper · Q9ProfileRows.mixed_opposite_cap(12)
  ⟨[(44, 1), (60, 1), (276, -15), (277, -14), (278, -13), (279, -11), (280, -9), (281, -14), (282, -13), (283, -13), (284, -11), (285, -9)], 0⟩,
  -- 198 matrix[642] upper · Q9ProfileRows.total_cap(13)
  ⟨[(13, 1), (29, 1), (45, 1), (61, 1)], 17⟩,
  -- 199 matrix[646] upper · Q9ProfileRows.mixed_one_hot(14) [equality, left ≤ right]
  ⟨[(286, 1), (287, 1), (288, 1), (289, 1), (290, 1), (291, 1), (292, 1), (293, 1), (294, 1), (295, 1)], 1⟩,
  -- 200 matrix[647] upper · Q9ProfileRows.mixed_chosen(false, 14) [equality, left ≤ right]
  ⟨[(14, 1), (286, -1), (287, -1), (288, -1), (289, -1), (290, -1), (291, -2), (292, -2), (293, -3), (294, -4), (295, -5)], 0⟩,
  -- 201 matrix[648] upper · Q9ProfileRows.mixed_chosen(true, 14) [equality, left ≤ right]
  ⟨[(30, 1), (286, -1), (287, -2), (288, -3), (289, -4), (290, -5), (291, -1), (292, -2), (293, -1), (294, -1), (295, -1)], 0⟩,
  -- 202 matrix[649] upper · Q9ProfileRows.mixed_opposite_cap(14)
  ⟨[(46, 1), (62, 1), (286, -15), (287, -14), (288, -13), (289, -11), (290, -9), (291, -14), (292, -13), (293, -13), (294, -11), (295, -9)], 0⟩,
  -- 203 matrix[651] upper · Q9ProfileRows.mixed_one_hot(15) [equality, left ≤ right]
  ⟨[(296, 1), (297, 1), (298, 1), (299, 1), (300, 1), (301, 1), (302, 1), (303, 1), (304, 1), (305, 1)], 1⟩,
  -- 204 matrix[652] upper · Q9ProfileRows.mixed_chosen(false, 15) [equality, left ≤ right]
  ⟨[(15, 1), (296, -1), (297, -1), (298, -1), (299, -1), (300, -1), (301, -2), (302, -2), (303, -3), (304, -4), (305, -5)], 0⟩,
  -- 205 matrix[653] upper · Q9ProfileRows.mixed_chosen(true, 15) [equality, left ≤ right]
  ⟨[(31, 1), (296, -1), (297, -2), (298, -3), (299, -4), (300, -5), (301, -1), (302, -2), (303, -1), (304, -1), (305, -1)], 0⟩,
  -- 206 matrix[654] upper · Q9ProfileRows.mixed_opposite_cap(15)
  ⟨[(47, 1), (63, 1), (296, -15), (297, -14), (298, -13), (299, -11), (300, -9), (301, -14), (302, -13), (303, -13), (304, -11), (305, -9)], 0⟩,
  -- 207 matrix[658] upper · Q9ProfileRows.exposure_link(false, 7, 3)
  ⟨[(300, 1), (306, -1)], 0⟩,
  -- 208 matrix[659] upper · Q9ProfileRows.exposure_cap(false, 7)
  ⟨[(7, 1), (306, 6)], 14⟩,
  -- 209 matrix[660] upper · Q9ProfileRows.exposure_link(true, 0, 3)
  ⟨[(265, 1), (307, -1)], 0⟩,
  -- 210 matrix[661] upper · Q9ProfileRows.exposure_cap(true, 0)
  ⟨[(16, 1), (307, 6)], 14⟩,
  -- 211 matrix[663] upper · Q9ProfileRows.exposure_link(true, 1, 2)
  ⟨[(245, 1), (308, -1)], 0⟩,
  -- 212 matrix[664] upper · Q9ProfileRows.exposure_cap(true, 1)
  ⟨[(17, 1), (308, 6)], 14⟩,
  -- 213 matrix[666] upper · Q9ProfileRows.exposure_link(true, 2, 2)
  ⟨[(255, 1), (309, -1)], 0⟩,
  -- 214 matrix[667] upper · Q9ProfileRows.exposure_cap(true, 2)
  ⟨[(18, 1), (309, 6)], 14⟩,
  -- 215 matrix[669] upper · Q9ProfileRows.exposure_link(true, 4, 0)
  ⟨[(245, 1), (310, -1)], 0⟩,
  -- 216 matrix[670] upper · Q9ProfileRows.exposure_link(true, 4, 1)
  ⟨[(255, 1), (310, -1)], 0⟩,
  -- 217 matrix[671] upper · Q9ProfileRows.exposure_cap(true, 4)
  ⟨[(20, 1), (310, 6)], 14⟩,
  -- 218 matrix[677] upper · Q9ProfileRows.exposure_link(true, 10, 2)
  ⟨[(295, 1), (312, -1)], 0⟩,
  -- 219 matrix[678] upper · Q9ProfileRows.exposure_cap(true, 10)
  ⟨[(26, 1), (312, 6)], 14⟩,
  -- 220 matrix[680] upper · Q9ProfileRows.exposure_link(true, 13, 3)
  ⟨[(245, 1), (313, -1)], 0⟩,
  -- 221 matrix[682] upper · Q9ProfileRows.exposure_cap(true, 13)
  ⟨[(29, 1), (313, 6)], 14⟩,
  -- 222 matrix[692] upper · Q9ProfileRows.midpoint_caps.2(7, 1, 5, 1, 2)
  ⟨[(1, 2), (5, 2), (7, 2), (17, 2), (21, 2), (23, 2), (33, 1), (37, 1), (39, 1), (49, 1), (53, 1), (55, 1)], 76⟩,
  -- 223 matrix[694] upper · Q9ProfileRows.midpoint_caps.2(7, 2, 6, 0, 2)
  ⟨[(2, 2), (6, 2), (7, 2), (18, 2), (22, 2), (23, 2), (34, 1), (38, 1), (39, 1), (50, 1), (54, 1), (55, 1)], 76⟩,
  -- 224 matrix[696] upper · Q9ProfileRows.midpoint_caps.2(7, 4, 6, 0, 1)
  ⟨[(4, 2), (6, 2), (7, 2), (20, 2), (22, 2), (23, 2), (36, 1), (38, 1), (39, 1), (52, 1), (54, 1), (55, 1)], 76⟩,
  -- 225 matrix[698] upper · Q9ProfileRows.midpoint_caps.2(7, 13, 15, 3, 1)
  ⟨[(7, 2), (13, 2), (15, 2), (23, 2), (29, 2), (31, 2), (39, 1), (45, 1), (47, 1), (55, 1), (61, 1), (63, 1)], 76⟩,
  -- 226 matrix[785] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 7, 0)
  ⟨[(7, 1), (54, 1)], 16⟩,
  -- 227 matrix[788] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 7, 1)
  ⟨[(7, 1), (53, 1)], 16⟩,
  -- 228 matrix[791] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 7, 2)
  ⟨[(7, 1), (51, 1)], 16⟩,
  -- 229 matrix[794] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 7, 3)
  ⟨[(7, 1), (63, 1)], 16⟩,
  -- 230 matrix[891] upper · Q9ProfileRows.mixed_free_selector(false, 3)
  ⟨[(3, -3), (67, 1), (235, 3)], 0⟩,
  -- 231 matrix[892] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 3)
  ⟨[(51, 1), (226, -9), (227, -9), (228, -9), (229, -9), (230, -9), (231, -8), (232, -8), (233, -7), (234, -3), (235, -3)], 0⟩,
  -- 232 matrix[895] upper · Q9ProfileRows.mixed_free_selector(false, 5)
  ⟨[(5, -3), (69, 1), (245, 3)], 0⟩,
  -- 233 matrix[896] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 5)
  ⟨[(53, 1), (236, -9), (237, -9), (238, -9), (239, -9), (240, -9), (241, -8), (242, -8), (243, -7), (244, -3), (245, -3)], 0⟩,
  -- 234 matrix[899] upper · Q9ProfileRows.mixed_free_selector(false, 6)
  ⟨[(6, -3), (70, 1), (255, 3)], 0⟩,
  -- 235 matrix[900] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 6)
  ⟨[(54, 1), (246, -9), (247, -9), (248, -9), (249, -9), (250, -9), (251, -8), (252, -8), (253, -7), (254, -3), (255, -3)], 0⟩,
  -- 236 matrix[904] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 8)
  ⟨[(56, 1), (256, -9), (257, -9), (258, -9), (259, -9), (260, -9), (261, -8), (262, -8), (263, -7), (264, -3), (265, -3)], 0⟩,
  -- 237 matrix[908] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 11)
  ⟨[(59, 1), (266, -9), (267, -9), (268, -9), (269, -9), (270, -9), (271, -8), (272, -8), (273, -7), (274, -3), (275, -3)], 0⟩,
  -- 238 matrix[912] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 12)
  ⟨[(60, 1), (276, -9), (277, -9), (278, -9), (279, -9), (280, -9), (281, -8), (282, -8), (283, -7), (284, -3), (285, -3)], 0⟩,
  -- 239 matrix[916] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 14)
  ⟨[(62, 1), (286, -9), (287, -9), (288, -9), (289, -9), (290, -9), (291, -8), (292, -8), (293, -7), (294, -3), (295, -3)], 0⟩,
  -- 240 matrix[922] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 15)
  ⟨[(47, 2), (79, -1), (305, 32)], 32⟩,
  -- 241 matrix[924] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.2(false, 7, 0)
  ⟨[(7, 2), (39, 1), (55, 2)], 29⟩,
  -- 242 matrix[928] upper · Q9ProfileRows.edge_overlap(true, 0, 1)
  ⟨[(16, 1), (50, 1), (161, -1)], 16⟩,
  -- 243 matrix[952] upper · Q9ProfileRows.edge_overlap(true, 2, 1)
  ⟨[(18, 1), (48, 1), (169, -1)], 16⟩,
  -- 244 matrix[1048] upper · Q9ProfileRows.edge_overlap(true, 10, 1)
  ⟨[(26, 1), (56, 1), (201, -1)], 16⟩,
  -- 245 matrix[1054] upper · Q9ProfileRows.edge_overlap(true, 10, 3)
  ⟨[(26, 1), (50, 1), (203, -1)], 16⟩,
  -- 246 matrix[1087] upper · Q9ProfileRows.edge_overlap(true, 13, 2)
  ⟨[(29, 1), (57, 1), (214, -1)], 16⟩,
  -- 247 matrix[1117] upper · Q9ProfileRows.mixed_free_selector(true, 3)
  ⟨[(19, -3), (83, 1), (230, 3)], 0⟩,
  -- 248 matrix[1133] upper · Q9ProfileRows.mixed_free_selector(true, 11)
  ⟨[(27, -3), (91, 1), (270, 3)], 0⟩,
  -- 249 matrix[1136] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 11)
  ⟨[(59, 2), (91, -1), (270, 32)], 32⟩,
  -- 250 matrix[1137] upper · Q9ProfileRows.mixed_free_selector(true, 12)
  ⟨[(28, -3), (92, 1), (280, 3)], 0⟩,
  -- 251 matrix[1140] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 12)
  ⟨[(60, 2), (92, -1), (280, 32)], 32⟩,
  -- 252 matrix[1150] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.1(true, 0, 3)
  ⟨[(16, 5), (80, 1)], 74⟩,
  -- 253 matrix[1161] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.1(true, 9, 0)
  ⟨[(25, 5), (89, 1)], 74⟩,
  -- 254 root lower column 19 · Q9ProfileRows.chosen_lower_mixed for .chosen true 3
  ⟨[(19, -1)], -1⟩,
  -- 255 root lower column 21 · Q9ProfileRows.chosen_lower_mixed for .chosen true 5
  ⟨[(21, -1)], -1⟩,
  -- 256 root lower column 31 · Q9ProfileRows.chosen_lower_mixed for .chosen true 15
  ⟨[(31, -1)], -1⟩,
  -- 257 root lower column 32 · Q9ProfileRows.eval_nonneg for .opposite false 0
  ⟨[(32, -1)], 0⟩,
  -- 258 root lower column 33 · Q9ProfileRows.eval_nonneg for .opposite false 1
  ⟨[(33, -1)], 0⟩,
  -- 259 root lower column 34 · Q9ProfileRows.eval_nonneg for .opposite false 2
  ⟨[(34, -1)], 0⟩,
  -- 260 root lower column 36 · Q9ProfileRows.eval_nonneg for .opposite false 4
  ⟨[(36, -1)], 0⟩,
  -- 261 root lower column 41 · Q9ProfileRows.eval_nonneg for .opposite false 9
  ⟨[(41, -1)], 0⟩,
  -- 262 root lower column 42 · Q9ProfileRows.eval_nonneg for .opposite false 10
  ⟨[(42, -1)], 0⟩,
  -- 263 root lower column 45 · Q9ProfileRows.eval_nonneg for .opposite false 13
  ⟨[(45, -1)], 0⟩,
  -- 264 root lower column 55 · Q9ProfileRows.eval_nonneg for .opposite true 7
  ⟨[(55, -1)], 0⟩,
  -- 265 root lower column 65 · Q9ProfileRows.eval_nonneg for .free false 1
  ⟨[(65, -1)], 0⟩,
  -- 266 root lower column 68 · Q9ProfileRows.eval_nonneg for .free false 4
  ⟨[(68, -1)], 0⟩,
  -- 267 root lower column 74 · Q9ProfileRows.eval_nonneg for .free false 10
  ⟨[(74, -1)], 0⟩,
  -- 268 root lower column 77 · Q9ProfileRows.eval_nonneg for .free false 13
  ⟨[(77, -1)], 0⟩,
  -- 269 root lower column 78 · Q9ProfileRows.eval_nonneg for .free false 14
  ⟨[(78, -1)], 0⟩,
  -- 270 root lower column 107 · Q9ProfileRows.eval_nonneg for .edge false 2 3
  ⟨[(107, -1)], 0⟩,
  -- 271 root lower column 110 · Q9ProfileRows.eval_nonneg for .edge false 3 2
  ⟨[(110, -1)], 0⟩,
  -- 272 root lower column 114 · Q9ProfileRows.eval_nonneg for .edge false 4 2
  ⟨[(114, -1)], 0⟩,
  -- 273 root lower column 116 · Q9ProfileRows.eval_nonneg for .edge false 5 0
  ⟨[(116, -1)], 0⟩,
  -- 274 root lower column 118 · Q9ProfileRows.eval_nonneg for .edge false 5 2
  ⟨[(118, -1)], 0⟩,
  -- 275 root lower column 119 · Q9ProfileRows.eval_nonneg for .edge false 5 3
  ⟨[(119, -1)], 0⟩,
  -- 276 root lower column 120 · Q9ProfileRows.eval_nonneg for .edge false 6 0
  ⟨[(120, -1)], 0⟩,
  -- 277 root lower column 121 · Q9ProfileRows.eval_nonneg for .edge false 6 1
  ⟨[(121, -1)], 0⟩,
  -- 278 root lower column 122 · Q9ProfileRows.eval_nonneg for .edge false 6 2
  ⟨[(122, -1)], 0⟩,
  -- 279 root lower column 128 · Q9ProfileRows.eval_nonneg for .edge false 8 0
  ⟨[(128, -1)], 0⟩,
  -- 280 root lower column 129 · Q9ProfileRows.eval_nonneg for .edge false 8 1
  ⟨[(129, -1)], 0⟩,
  -- 281 root lower column 131 · Q9ProfileRows.eval_nonneg for .edge false 8 3
  ⟨[(131, -1)], 0⟩,
  -- 282 root lower column 143 · Q9ProfileRows.eval_nonneg for .edge false 11 3
  ⟨[(143, -1)], 0⟩,
  -- 283 root lower column 144 · Q9ProfileRows.eval_nonneg for .edge false 12 0
  ⟨[(144, -1)], 0⟩,
  -- 284 root lower column 146 · Q9ProfileRows.eval_nonneg for .edge false 12 2
  ⟨[(146, -1)], 0⟩,
  -- 285 root lower column 147 · Q9ProfileRows.eval_nonneg for .edge false 12 3
  ⟨[(147, -1)], 0⟩,
  -- 286 root lower column 154 · Q9ProfileRows.eval_nonneg for .edge false 14 2
  ⟨[(154, -1)], 0⟩,
  -- 287 root lower column 159 · Q9ProfileRows.eval_nonneg for .edge false 15 3
  ⟨[(159, -1)], 0⟩,
  -- 288 root lower column 169 · Q9ProfileRows.eval_nonneg for .edge true 2 1
  ⟨[(169, -1)], 0⟩,
  -- 289 root lower column 172 · Q9ProfileRows.eval_nonneg for .edge true 3 0
  ⟨[(172, -1)], 0⟩,
  -- 290 root lower column 173 · Q9ProfileRows.eval_nonneg for .edge true 3 1
  ⟨[(173, -1)], 0⟩,
  -- 291 root lower column 174 · Q9ProfileRows.eval_nonneg for .edge true 3 2
  ⟨[(174, -1)], 0⟩,
  -- 292 root lower column 175 · Q9ProfileRows.eval_nonneg for .edge true 3 3
  ⟨[(175, -1)], 0⟩,
  -- 293 root lower column 178 · Q9ProfileRows.eval_nonneg for .edge true 4 2
  ⟨[(178, -1)], 0⟩,
  -- 294 root lower column 180 · Q9ProfileRows.eval_nonneg for .edge true 5 0
  ⟨[(180, -1)], 0⟩,
  -- 295 root lower column 182 · Q9ProfileRows.eval_nonneg for .edge true 5 2
  ⟨[(182, -1)], 0⟩,
  -- 296 root lower column 183 · Q9ProfileRows.eval_nonneg for .edge true 5 3
  ⟨[(183, -1)], 0⟩,
  -- 297 root lower column 184 · Q9ProfileRows.eval_nonneg for .edge true 6 0
  ⟨[(184, -1)], 0⟩,
  -- 298 root lower column 185 · Q9ProfileRows.eval_nonneg for .edge true 6 1
  ⟨[(185, -1)], 0⟩,
  -- 299 root lower column 186 · Q9ProfileRows.eval_nonneg for .edge true 6 2
  ⟨[(186, -1)], 0⟩,
  -- 300 root lower column 188 · Q9ProfileRows.eval_nonneg for .edge true 7 0
  ⟨[(188, -1)], 0⟩,
  -- 301 root lower column 189 · Q9ProfileRows.eval_nonneg for .edge true 7 1
  ⟨[(189, -1)], 0⟩,
  -- 302 root lower column 190 · Q9ProfileRows.eval_nonneg for .edge true 7 2
  ⟨[(190, -1)], 0⟩,
  -- 303 root lower column 191 · Q9ProfileRows.eval_nonneg for .edge true 7 3
  ⟨[(191, -1)], 0⟩,
  -- 304 root lower column 192 · Q9ProfileRows.eval_nonneg for .edge true 8 0
  ⟨[(192, -1)], 0⟩,
  -- 305 root lower column 193 · Q9ProfileRows.eval_nonneg for .edge true 8 1
  ⟨[(193, -1)], 0⟩,
  -- 306 root lower column 204 · Q9ProfileRows.eval_nonneg for .edge true 11 0
  ⟨[(204, -1)], 0⟩,
  -- 307 root lower column 205 · Q9ProfileRows.eval_nonneg for .edge true 11 1
  ⟨[(205, -1)], 0⟩,
  -- 308 root lower column 207 · Q9ProfileRows.eval_nonneg for .edge true 11 3
  ⟨[(207, -1)], 0⟩,
  -- 309 root lower column 208 · Q9ProfileRows.eval_nonneg for .edge true 12 0
  ⟨[(208, -1)], 0⟩,
  -- 310 root lower column 210 · Q9ProfileRows.eval_nonneg for .edge true 12 2
  ⟨[(210, -1)], 0⟩,
  -- 311 root lower column 211 · Q9ProfileRows.eval_nonneg for .edge true 12 3
  ⟨[(211, -1)], 0⟩,
  -- 312 root lower column 214 · Q9ProfileRows.eval_nonneg for .edge true 13 2
  ⟨[(214, -1)], 0⟩,
  -- 313 root lower column 217 · Q9ProfileRows.eval_nonneg for .edge true 14 1
  ⟨[(217, -1)], 0⟩,
  -- 314 root lower column 218 · Q9ProfileRows.eval_nonneg for .edge true 14 2
  ⟨[(218, -1)], 0⟩,
  -- 315 root lower column 219 · Q9ProfileRows.eval_nonneg for .edge true 14 3
  ⟨[(219, -1)], 0⟩,
  -- 316 root lower column 220 · Q9ProfileRows.eval_nonneg for .edge true 15 0
  ⟨[(220, -1)], 0⟩,
  -- 317 root lower column 221 · Q9ProfileRows.eval_nonneg for .edge true 15 1
  ⟨[(221, -1)], 0⟩,
  -- 318 root lower column 222 · Q9ProfileRows.eval_nonneg for .edge true 15 2
  ⟨[(222, -1)], 0⟩,
  -- 319 root lower column 223 · Q9ProfileRows.eval_nonneg for .edge true 15 3
  ⟨[(223, -1)], 0⟩,
  -- 320 root lower column 224 · Q9ProfileRows.direction_lower for .direction false
  ⟨[(224, -1)], -11⟩,
  -- 321 root lower column 226 · Q9ProfileRows.eval_nonneg for .mix 3 1 1
  ⟨[(226, -1)], 0⟩,
  -- 322 root lower column 227 · Q9ProfileRows.eval_nonneg for .mix 3 1 2
  ⟨[(227, -1)], 0⟩,
  -- 323 root lower column 228 · Q9ProfileRows.eval_nonneg for .mix 3 1 3
  ⟨[(228, -1)], 0⟩,
  -- 324 root lower column 229 · Q9ProfileRows.eval_nonneg for .mix 3 1 4
  ⟨[(229, -1)], 0⟩,
  -- 325 root lower column 231 · Q9ProfileRows.eval_nonneg for .mix 3 2 1
  ⟨[(231, -1)], 0⟩,
  -- 326 root lower column 232 · Q9ProfileRows.eval_nonneg for .mix 3 2 2
  ⟨[(232, -1)], 0⟩,
  -- 327 root lower column 233 · Q9ProfileRows.eval_nonneg for .mix 3 3 1
  ⟨[(233, -1)], 0⟩,
  -- 328 root lower column 234 · Q9ProfileRows.eval_nonneg for .mix 3 4 1
  ⟨[(234, -1)], 0⟩,
  -- 329 root lower column 236 · Q9ProfileRows.eval_nonneg for .mix 5 1 1
  ⟨[(236, -1)], 0⟩,
  -- 330 root lower column 237 · Q9ProfileRows.eval_nonneg for .mix 5 1 2
  ⟨[(237, -1)], 0⟩,
  -- 331 root lower column 238 · Q9ProfileRows.eval_nonneg for .mix 5 1 3
  ⟨[(238, -1)], 0⟩,
  -- 332 root lower column 239 · Q9ProfileRows.eval_nonneg for .mix 5 1 4
  ⟨[(239, -1)], 0⟩,
  -- 333 root lower column 241 · Q9ProfileRows.eval_nonneg for .mix 5 2 1
  ⟨[(241, -1)], 0⟩,
  -- 334 root lower column 242 · Q9ProfileRows.eval_nonneg for .mix 5 2 2
  ⟨[(242, -1)], 0⟩,
  -- 335 root lower column 243 · Q9ProfileRows.eval_nonneg for .mix 5 3 1
  ⟨[(243, -1)], 0⟩,
  -- 336 root lower column 244 · Q9ProfileRows.eval_nonneg for .mix 5 4 1
  ⟨[(244, -1)], 0⟩,
  -- 337 root lower column 246 · Q9ProfileRows.eval_nonneg for .mix 6 1 1
  ⟨[(246, -1)], 0⟩,
  -- 338 root lower column 247 · Q9ProfileRows.eval_nonneg for .mix 6 1 2
  ⟨[(247, -1)], 0⟩,
  -- 339 root lower column 248 · Q9ProfileRows.eval_nonneg for .mix 6 1 3
  ⟨[(248, -1)], 0⟩,
  -- 340 root lower column 249 · Q9ProfileRows.eval_nonneg for .mix 6 1 4
  ⟨[(249, -1)], 0⟩,
  -- 341 root lower column 251 · Q9ProfileRows.eval_nonneg for .mix 6 2 1
  ⟨[(251, -1)], 0⟩,
  -- 342 root lower column 252 · Q9ProfileRows.eval_nonneg for .mix 6 2 2
  ⟨[(252, -1)], 0⟩,
  -- 343 root lower column 253 · Q9ProfileRows.eval_nonneg for .mix 6 3 1
  ⟨[(253, -1)], 0⟩,
  -- 344 root lower column 254 · Q9ProfileRows.eval_nonneg for .mix 6 4 1
  ⟨[(254, -1)], 0⟩,
  -- 345 root lower column 256 · Q9ProfileRows.eval_nonneg for .mix 8 1 1
  ⟨[(256, -1)], 0⟩,
  -- 346 root lower column 257 · Q9ProfileRows.eval_nonneg for .mix 8 1 2
  ⟨[(257, -1)], 0⟩,
  -- 347 root lower column 258 · Q9ProfileRows.eval_nonneg for .mix 8 1 3
  ⟨[(258, -1)], 0⟩,
  -- 348 root lower column 259 · Q9ProfileRows.eval_nonneg for .mix 8 1 4
  ⟨[(259, -1)], 0⟩,
  -- 349 root lower column 261 · Q9ProfileRows.eval_nonneg for .mix 8 2 1
  ⟨[(261, -1)], 0⟩,
  -- 350 root lower column 262 · Q9ProfileRows.eval_nonneg for .mix 8 2 2
  ⟨[(262, -1)], 0⟩,
  -- 351 root lower column 263 · Q9ProfileRows.eval_nonneg for .mix 8 3 1
  ⟨[(263, -1)], 0⟩,
  -- 352 root lower column 264 · Q9ProfileRows.eval_nonneg for .mix 8 4 1
  ⟨[(264, -1)], 0⟩,
  -- 353 root lower column 266 · Q9ProfileRows.eval_nonneg for .mix 11 1 1
  ⟨[(266, -1)], 0⟩,
  -- 354 root lower column 267 · Q9ProfileRows.eval_nonneg for .mix 11 1 2
  ⟨[(267, -1)], 0⟩,
  -- 355 root lower column 268 · Q9ProfileRows.eval_nonneg for .mix 11 1 3
  ⟨[(268, -1)], 0⟩,
  -- 356 root lower column 269 · Q9ProfileRows.eval_nonneg for .mix 11 1 4
  ⟨[(269, -1)], 0⟩,
  -- 357 root lower column 271 · Q9ProfileRows.eval_nonneg for .mix 11 2 1
  ⟨[(271, -1)], 0⟩,
  -- 358 root lower column 272 · Q9ProfileRows.eval_nonneg for .mix 11 2 2
  ⟨[(272, -1)], 0⟩,
  -- 359 root lower column 273 · Q9ProfileRows.eval_nonneg for .mix 11 3 1
  ⟨[(273, -1)], 0⟩,
  -- 360 root lower column 274 · Q9ProfileRows.eval_nonneg for .mix 11 4 1
  ⟨[(274, -1)], 0⟩,
  -- 361 root lower column 276 · Q9ProfileRows.eval_nonneg for .mix 12 1 1
  ⟨[(276, -1)], 0⟩,
  -- 362 root lower column 277 · Q9ProfileRows.eval_nonneg for .mix 12 1 2
  ⟨[(277, -1)], 0⟩,
  -- 363 root lower column 278 · Q9ProfileRows.eval_nonneg for .mix 12 1 3
  ⟨[(278, -1)], 0⟩,
  -- 364 root lower column 279 · Q9ProfileRows.eval_nonneg for .mix 12 1 4
  ⟨[(279, -1)], 0⟩,
  -- 365 root lower column 281 · Q9ProfileRows.eval_nonneg for .mix 12 2 1
  ⟨[(281, -1)], 0⟩,
  -- 366 root lower column 282 · Q9ProfileRows.eval_nonneg for .mix 12 2 2
  ⟨[(282, -1)], 0⟩,
  -- 367 root lower column 283 · Q9ProfileRows.eval_nonneg for .mix 12 3 1
  ⟨[(283, -1)], 0⟩,
  -- 368 root lower column 284 · Q9ProfileRows.eval_nonneg for .mix 12 4 1
  ⟨[(284, -1)], 0⟩,
  -- 369 root lower column 286 · Q9ProfileRows.eval_nonneg for .mix 14 1 1
  ⟨[(286, -1)], 0⟩,
  -- 370 root lower column 287 · Q9ProfileRows.eval_nonneg for .mix 14 1 2
  ⟨[(287, -1)], 0⟩,
  -- 371 root lower column 288 · Q9ProfileRows.eval_nonneg for .mix 14 1 3
  ⟨[(288, -1)], 0⟩,
  -- 372 root lower column 289 · Q9ProfileRows.eval_nonneg for .mix 14 1 4
  ⟨[(289, -1)], 0⟩,
  -- 373 root lower column 291 · Q9ProfileRows.eval_nonneg for .mix 14 2 1
  ⟨[(291, -1)], 0⟩,
  -- 374 root lower column 292 · Q9ProfileRows.eval_nonneg for .mix 14 2 2
  ⟨[(292, -1)], 0⟩,
  -- 375 root lower column 293 · Q9ProfileRows.eval_nonneg for .mix 14 3 1
  ⟨[(293, -1)], 0⟩,
  -- 376 root lower column 294 · Q9ProfileRows.eval_nonneg for .mix 14 4 1
  ⟨[(294, -1)], 0⟩,
  -- 377 root lower column 296 · Q9ProfileRows.eval_nonneg for .mix 15 1 1
  ⟨[(296, -1)], 0⟩,
  -- 378 root lower column 297 · Q9ProfileRows.eval_nonneg for .mix 15 1 2
  ⟨[(297, -1)], 0⟩,
  -- 379 root lower column 298 · Q9ProfileRows.eval_nonneg for .mix 15 1 3
  ⟨[(298, -1)], 0⟩,
  -- 380 root lower column 299 · Q9ProfileRows.eval_nonneg for .mix 15 1 4
  ⟨[(299, -1)], 0⟩,
  -- 381 root lower column 301 · Q9ProfileRows.eval_nonneg for .mix 15 2 1
  ⟨[(301, -1)], 0⟩,
  -- 382 root lower column 302 · Q9ProfileRows.eval_nonneg for .mix 15 2 2
  ⟨[(302, -1)], 0⟩,
  -- 383 root lower column 303 · Q9ProfileRows.eval_nonneg for .mix 15 3 1
  ⟨[(303, -1)], 0⟩,
  -- 384 root lower column 304 · Q9ProfileRows.eval_nonneg for .mix 15 4 1
  ⟨[(304, -1)], 0⟩,
  -- 385 root upper column 0 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 0
  ⟨[(0, 1)], 0⟩,
  -- 386 root upper column 1 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 1
  ⟨[(1, 1)], 0⟩,
  -- 387 root upper column 2 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 2
  ⟨[(2, 1)], 0⟩,
  -- 388 root upper column 4 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 4
  ⟨[(4, 1)], 0⟩,
  -- 389 root upper column 9 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 9
  ⟨[(9, 1)], 0⟩,
  -- 390 root upper column 10 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 10
  ⟨[(10, 1)], 0⟩,
  -- 391 root upper column 13 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 13
  ⟨[(13, 1)], 0⟩,
  -- 392 root upper column 23 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 7
  ⟨[(23, 1)], 0⟩
]

private def node5 : Refutation 314 :=
  (.combination [
    (0, 1957548032), (1, 138581716), (2, 885239696), (4, 1284851408), (5, 348335056), (7, 38544744),
    (8, 300335784), (9, 91101270), (12, 38544744), (13, 81581904), (14, 218753880), (16, 91101270),
    (17, 38544744), (19, 38544744), (20, 315333478), (21, 453488478), (23, 53542438), (24, 300335784),
    (25, 53542438), (26, 14997694), (28, 14997694), (29, 23547050), (30, 285338090), (32, 91101270),
    (34, 309830682), (35, 171675682), (36, 90010392), (37, 224232208), (39, 362387208), (44, 37558832),
    (45, 37558832), (47, 337894616), (48, 128660102), (50, 76103576), (51, 76103576), (52, 77089488),
    (53, 738826568), (54, 182202540), (55, 3276900), (56, 38544744), (59, 38544744), (61, 238243990),
    (62, 233668188), (64, 77089488), (65, 315333478), (67, 91101270), (68, 23547050), (69, 53542438),
    (70, 338880528), (71, 53542438), (72, 14997694), (73, 14997694), (75, 285338090), (76, 3276900),
    (78, 181111662), (79, 181111662), (80, 81665290), (82, 91101270), (83, 128555136), (84, 136407838),
    (86, 271285938), (88, 37558832), (89, 37558832), (91, 3276900), (92, 324006348), (93, 194999930),
    (94, 105113052), (96, 72826676), (97, 72826676), (98, 73812588), (100, 373162460), (101, 178925640),
    (102, 923282168), (103, 765259592), (104, 5852688), (105, 73276048), (107, 4877240), (108, 29263440),
    (109, 23410752), (110, 9754480), (111, 23410752), (112, 29263440), (114, 5852688), (117, 44012608),
    (118, 53767088), (119, 55717984), (122, 49865296), (123, 11705376), (124, 23410752), (125, 29263440),
    (126, 9754480), (127, 9754480), (128, 17558064), (129, 23410752), (130, 11705376), (132, 65472464),
    (133, 59619776), (134, 1950896), (135, 73276048), (136, 67423360), (140, 18533512), (141, 24386200),
    (142, 24386200), (143, 28287992), (144, 1950896), (145, 6828136), (148, 975448), (149, 44012608),
    (150, 53767088), (151, 56693432), (154, 50840744), (155, 9754480), (156, 12680824), (157, 18533512),
    (159, 18533512), (160, 24386200), (161, 11705376), (162, 66447912), (163, 60595224), (164, 72300600),
    (165, 66447912), (166, 5026489912), (167, 732952360), (169, 853049912), (170, 600291432), (171, 12588375936),
    (172, 1329844490), (173, 1090436120), (174, 485544514), (175, 853049912), (176, 12156566789), (177, 2372013032),
    (178, 889504887), (180, 9429336408), (181, 934165600), (182, 881690248), (183, 419096384), (184, 438132168),
    (186, 12665702580), (187, 1634153828), (188, 867681632), (189, 232700824), (190, 840369088), (192, 762333248),
    (194, 12638432170), (195, 1333121390), (196, 1103116944), (197, 482267614), (198, 12926341940), (199, 1909851684),
    (200, 885239696), (202, 818909232), (203, 12847756752), (204, 1499458160), (205, 1122625904), (206, 461011552),
    (207, 11562243504), (208, 1101166048), (209, 1101166048), (210, 550583024), (222, 449952288), (223, 74992048),
    (227, 119004656), (229, 19508960), (230, 76837224), (231, 242488590), (232, 14526218), (233, 7529248),
    (235, 159605580), (236, 138155000), (237, 593003258), (239, 34983568), (240, 510981464), (241, 176433250),
    (242, 830614608), (243, 176229456), (246, 44012608), (247, 102539488), (248, 104490384), (249, 1950896),
    (250, 9754480), (256, 11705376), (257, 1950896), (259, 7191535), (261, 45736776), (262, 180832022),
    (264, 75718970), (265, 206695942), (267, 25819406), (270, 91101270), (271, 23547050), (272, 91101270),
    (274, 23547050), (277, 185687464), (278, 133130938), (279, 224232208), (285, 38544744), (287, 142566918),
    (288, 51465648), (289, 181111662), (291, 3276900), (293, 55717984), (294, 158257472), (298, 11705376),
    (299, 11705376), (300, 1950896), (302, 168011952), (303, 65472464), (304, 13656272), (305, 169962848),
    (306, 23410752), (307, 1950896), (308, 9754480), (309, 53767088), (310, 55717984), (311, 158257472),
    (312, 1950896), (313, 11705376), (314, 11705376), (315, 11705376), (317, 158257472), (318, 65472464),
    (319, 1950896), (320, 11705376), (321, 169962848), (322, 21459856), (324, 303051278), (325, 1448477396),
    (326, 843585790), (327, 238694184), (328, 119347092), (329, 763783000), (330, 158891394), (331, 79088604),
    (332, 358755462), (333, 3558019548), (334, 2668514661), (335, 1779009774), (336, 889504887), (337, 1779009774),
    (338, 889504887), (341, 1012182688), (342, 549588824), (343, 86994960), (344, 43497480), (345, 532097040),
    (346, 69503176), (347, 52011392), (348, 95972832), (349, 2074521584), (350, 1439540776), (351, 804559968),
    (352, 402279984), (353, 1184050044), (354, 549069236), (355, 293578504), (356, 1168752180), (357, 1380280376),
    (358, 759431046), (359, 138581716), (361, 705859850), (362, 85010520), (363, 31439324), (364, 368586162),
    (365, 2655719088), (366, 1770479392), (367, 885239696), (369, 1576482012), (370, 691242316), (371, 497244936),
    (372, 1909851684), (373, 1724434304), (374, 1062819952), (375, 401205600), (376, 200602800), (377, 862217152),
    (378, 200602800), (380, 127482768), (381, 1101166048), (382, 550583024), (385, 550583024), (389, 672025696),
    (390, 1200623452), (391, 553635540), (392, 1276622062), (393, 836905286), (394, 968483564), (395, 1236476978),
    (396, 427950912)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node5_checked : check (⟨[(245, 1)], 0⟩ :: ⟨[(270, 1)], 0⟩ :: ⟨[(280, 1)], 0⟩ :: ⟨[(224, 1)], 13⟩ :: rows) node5 = true :=
  by decide +kernel

private def node6 : Refutation 314 :=
  (.combination [
    (0, 3539265), (1, 71280), (2, 345840), (3, 14170), (4, 336600), (5, 77220),
    (7, 25740), (8, 16410), (9, 25740), (10, 12276), (11, 12276), (12, 38016),
    (14, 28686), (15, 63756), (19, 13464), (20, 16410), (21, 33945), (23, 25740),
    (24, 4134), (25, 38610), (29, 25740), (30, 16410), (32, 25740), (33, 25740),
    (34, 8205), (35, 3540), (38, 9330), (39, 8205), (40, 60810), (41, 35070),
    (42, 9330), (46, 12870), (47, 42150), (48, 25740), (49, 9330), (50, 25740),
    (51, 25740), (52, 64350), (53, 50355), (54, 51480), (55, 25740), (57, 12276),
    (58, 12276), (60, 38016), (61, 15816), (62, 63756), (64, 13464), (65, 16410),
    (66, 25740), (68, 12870), (69, 25740), (70, 4134), (71, 35070), (74, 12870),
    (75, 16410), (76, 25740), (78, 25740), (79, 25740), (82, 8205), (83, 43275),
    (84, 8205), (85, 17535), (87, 12870), (90, 9330), (91, 12870), (92, 29280),
    (99, 35070), (100, 16410), (101, 25740), (102, 345840), (103, 102960), (106, 22880),
    (108, 22880), (109, 22880), (111, 22880), (112, 22880), (115, 22880), (116, 22880),
    (120, 22880), (121, 22880), (140, 22880), (141, 22880), (142, 22880), (143, 22880),
    (146, 22880), (147, 22880), (152, 22880), (153, 22880), (166, 1323520), (167, 66000),
    (168, 105600), (169, 171600), (170, 79145), (171, 3237300), (172, 336600), (173, 277200),
    (174, 128700), (175, 102960), (176, 3017055), (177, 361215), (178, 345840), (179, 102960),
    (180, 1089495), (181, 190300), (182, 160930), (183, 10505), (184, 58960), (185, 3025),
    (186, 3293928), (187, 363528), (188, 277200), (189, 114048), (190, 66000), (191, 105600),
    (192, 104350), (193, 67250), (194, 3221460), (195, 362340), (196, 277200), (197, 102960),
    (198, 2723820), (199, 413820), (200, 345840), (202, 102960), (203, 3073200), (204, 417360),
    (205, 345840), (206, 93630), (207, 2955480), (208, 336600), (209, 345840), (210, 102960),
    (211, 36960), (212, 6160), (215, 633600), (216, 105600), (217, 78870), (218, 13145),
    (219, 1457280), (221, 242880), (222, 230100), (223, 38350), (224, 1457280), (225, 242880),
    (227, 92455), (232, 3300), (235, 39600), (236, 17535), (238, 12870), (240, 57552),
    (241, 68640), (242, 102960), (243, 9330), (261, 39954), (262, 4884), (263, 14214),
    (265, 22419), (266, 27084), (268, 51480), (271, 12870), (272, 8205), (273, 3540),
    (274, 12870), (276, 12276), (288, 12276), (291, 25740), (297, 45760), (299, 45760),
    (303, 45760), (306, 45760), (314, 45760), (316, 45760), (318, 45760), (322, 45760),
    (325, 336600), (326, 188100), (327, 39600), (328, 19800), (329, 168300), (330, 19800),
    (332, 79200), (333, 765600), (334, 522720), (335, 279840), (336, 139920), (337, 507345),
    (338, 264465), (339, 249090), (340, 93795), (341, 580690), (342, 430265), (343, 279840),
    (344, 139920), (345, 400895), (346, 250470), (347, 221100), (348, 51810), (349, 424512),
    (350, 261360), (351, 98208), (352, 49104), (353, 232584), (354, 69432), (355, 40656),
    (356, 135432), (357, 419760), (358, 245520), (359, 71280), (361, 229020), (362, 54780),
    (363, 38280), (364, 156420), (365, 1037520), (366, 691680), (367, 345840), (369, 726660),
    (370, 380820), (371, 415800), (372, 413820), (373, 821580), (374, 569370), (375, 317160),
    (376, 158580), (377, 507180), (378, 254970), (379, 192780), (381, 728640), (382, 485760),
    (383, 242880), (384, 102960), (385, 495000), (386, 252120), (387, 261360), (388, 130680),
    (389, 86328), (390, 215355), (391, 136895), (392, 322605), (393, 115014), (394, 162694),
    (395, 309735), (396, 95920)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node6_checked : check (⟨[(245, -1)], -1⟩ :: ⟨[(270, 1)], 0⟩ :: ⟨[(280, 1)], 0⟩ :: ⟨[(224, 1)], 13⟩ :: rows) node6 = true :=
  by decide +kernel

private def node4 : Refutation 314 :=
  .split 245 0 node5 node6

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node4_checked : check (⟨[(270, 1)], 0⟩ :: ⟨[(280, 1)], 0⟩ :: ⟨[(224, 1)], 13⟩ :: rows) node4 = true :=
  Bool.and_eq_true_iff.mpr ⟨node5_checked, node6_checked⟩

private def node7 : Refutation 314 :=
  (.combination [
    (0, 961280), (1, 93882), (3, 132552), (4, 24363), (6, 16380), (7, 20421),
    (8, 21393), (9, 9801), (10, 9801), (11, 26181), (13, 30222), (15, 31194),
    (16, 9801), (18, 6579), (19, 27761), (20, 40206), (22, 23720), (23, 10620),
    (24, 23175), (25, 7340), (27, 7340), (28, 9040), (29, 13081), (30, 7249),
    (31, 11592), (33, 23601), (34, 10611), (35, 9801), (36, 5823), (38, 18813),
    (39, 10557), (40, 15570), (42, 1782), (45, 1782), (46, 18639), (47, 19611),
    (49, 14598), (50, 14598), (51, 32760), (52, 53832), (53, 43331), (54, 7794),
    (59, 16380), (60, 18630), (61, 42786), (63, 16380), (64, 35010), (66, 21393),
    (67, 1791), (68, 30969), (69, 20421), (70, 23175), (71, 14589), (72, 14589),
    (74, 5832), (77, 21393), (78, 21393), (79, 810), (81, 13617), (82, 24156),
    (84, 7776), (85, 5196), (86, 1782), (89, 1782), (90, 7794), (91, 216),
    (92, 39816), (93, 17820), (95, 6804), (96, 6804), (98, 24966), (99, 27225),
    (100, 42786), (101, 84753), (102, 84753), (112, 7467), (116, 7467), (117, 9129),
    (118, 7467), (121, 7467), (122, 1662), (125, 9129), (130, 9129), (131, 9129),
    (132, 9129), (134, 9129), (135, 9129), (149, 9129), (150, 9129), (157, 9129),
    (160, 9129), (161, 9129), (162, 9129), (163, 9129), (164, 9129), (165, 508518),
    (166, 84753), (168, 84753), (169, 84753), (170, 1385916), (171, 154572), (172, 107154),
    (173, 45674), (174, 84753), (175, 1375533), (176, 188991), (177, 84753), (178, 21756),
    (179, 1319139), (180, 137898), (181, 112140), (182, 51777), (183, 68157), (185, 1361880),
    (186, 175338), (187, 84753), (188, 24363), (189, 84753), (191, 84753), (193, 1323210),
    (194, 176319), (195, 165936), (196, 30631), (197, 1335846), (198, 197541), (199, 93882),
    (201, 84753), (202, 1305063), (203, 145908), (204, 112140), (205, 43983), (206, 1145961),
    (207, 112140), (208, 112140), (209, 52569), (229, 6675), (232, 13926), (234, 31612),
    (235, 12990), (236, 62997), (238, 17172), (239, 60390), (241, 84753), (242, 22512),
    (251, 17932), (252, 27061), (260, 13788), (261, 5558), (262, 1517), (264, 30402),
    (265, 18567), (266, 11772), (269, 11592), (270, 1791), (271, 13617), (273, 1791),
    (274, 545), (278, 5823), (284, 9801), (285, 7249), (286, 5013), (288, 21393),
    (290, 7794), (292, 7467), (293, 7467), (295, 7467), (301, 9129), (302, 9129),
    (304, 9129), (305, 1662), (309, 9129), (310, 9129), (311, 1662), (316, 9129),
    (317, 9129), (320, 9129), (321, 9129), (323, 20421), (324, 154572), (325, 93092),
    (326, 31612), (327, 15806), (328, 77286), (329, 15806), (331, 63224), (332, 208476),
    (333, 145479), (334, 82482), (335, 41241), (336, 104238), (337, 41241), (339, 106509),
    (340, 137898), (341, 77535), (342, 17172), (343, 8586), (344, 68949), (345, 8586),
    (347, 34344), (348, 192834), (349, 132444), (350, 72054), (351, 36027), (352, 102249),
    (353, 41859), (354, 11664), (355, 126612), (356, 521490), (357, 386185), (358, 250880),
    (359, 146206), (360, 375802), (361, 240497), (362, 230114), (363, 115057), (364, 281646),
    (365, 187764), (366, 93882), (368, 168858), (369, 74976), (370, 56070), (371, 197541),
    (372, 184662), (373, 116505), (374, 48348), (375, 24174), (376, 105249), (377, 37092),
    (378, 25836), (379, 57942), (380, 133146), (381, 73575), (382, 14004), (383, 7002),
    (384, 73575), (385, 14004), (386, 14004), (387, 7002), (388, 28197), (389, 115766),
    (390, 94694), (391, 126588), (392, 99189), (393, 122364), (394, 118002), (395, 43983)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node7_checked : check (⟨[(270, -1)], -1⟩ :: ⟨[(280, 1)], 0⟩ :: ⟨[(224, 1)], 13⟩ :: rows) node7 = true :=
  by decide +kernel

private def node3 : Refutation 314 :=
  .split 270 0 node4 node7

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node3_checked : check (⟨[(280, 1)], 0⟩ :: ⟨[(224, 1)], 13⟩ :: rows) node3 = true :=
  Bool.and_eq_true_iff.mpr ⟨node4_checked, node7_checked⟩

private def node8 : Refutation 314 :=
  (.combination [
    (0, 6744860), (2, 615840), (3, 112430), (4, 1650), (5, 83820), (6, 106180),
    (7, 70230), (8, 13600), (9, 11950), (10, 95770), (12, 119780), (14, 83830),
    (15, 10984), (16, 1650), (17, 71870), (18, 118620), (19, 157240), (20, 1650),
    (21, 97910), (22, 95880), (23, 91810), (24, 4690), (26, 12440), (27, 79130),
    (28, 99840), (30, 58280), (32, 112550), (33, 67830), (34, 39505), (35, 40640),
    (37, 87010), (38, 43180), (39, 27940), (41, 18280), (44, 19930), (45, 87900),
    (46, 51950), (47, 3300), (48, 67190), (49, 65540), (50, 170940), (51, 260380),
    (52, 149860), (53, 31240), (55, 4266), (56, 2616), (58, 88086), (59, 60146),
    (60, 172281), (61, 1650), (62, 82854), (63, 112520), (65, 71880), (66, 50300),
    (67, 88510), (68, 103564), (69, 91810), (70, 3040), (71, 4690), (72, 30480),
    (73, 103140), (74, 31240), (75, 9400), (76, 96135), (77, 97785), (78, 31625),
    (80, 70230), (81, 111375), (84, 16780), (85, 19930), (88, 21580), (89, 27940),
    (90, 3110), (91, 180925), (94, 37600), (95, 35950), (97, 143000), (98, 143780),
    (99, 112520), (100, 419190), (101, 385650), (103, 27950), (106, 5590), (107, 5590),
    (109, 5590), (110, 5590), (111, 5590), (115, 27950), (116, 27950), (117, 26290),
    (120, 27950), (121, 1660), (122, 5590), (123, 5590), (124, 5590), (126, 5590),
    (127, 5590), (129, 5590), (130, 27950), (131, 27950), (133, 27950), (134, 27950),
    (138, 5590), (139, 5590), (140, 5590), (141, 5590), (142, 3050), (147, 25410),
    (148, 27950), (149, 27950), (152, 25410), (155, 5590), (157, 5590), (158, 5590),
    (159, 5590), (160, 27950), (161, 27950), (162, 27950), (163, 27950), (164, 2386570),
    (165, 380060), (167, 402420), (168, 329750), (169, 6034200), (170, 648210), (171, 503040),
    (172, 224970), (173, 402420), (174, 6505800), (175, 871920), (176, 402420), (177, 111780),
    (178, 5499600), (179, 603600), (180, 435960), (181, 190040), (182, 275510), (184, 6107343),
    (185, 775323), (186, 402420), (187, 120278), (188, 402420), (190, 385650), (192, 6094720),
    (193, 665600), (194, 503040), (195, 210880), (196, 5685400), (197, 935870), (198, 1006050),
    (200, 402420), (201, 6189630), (202, 706680), (203, 503040), (204, 193990), (205, 5281920),
    (206, 503040), (207, 503040), (208, 251520), (225, 33540), (230, 15810), (231, 55870),
    (232, 6100), (233, 94560), (234, 44720), (235, 290640), (237, 111760), (238, 248602),
    (239, 121920), (241, 135760), (244, 22360), (245, 22360), (246, 33540), (249, 1660),
    (251, 2540), (252, 195620), (253, 201210), (259, 64030), (260, 61490), (262, 75080),
    (263, 98764), (264, 31694), (265, 74330), (267, 3300), (268, 59930), (269, 51950),
    (270, 71880), (272, 48650), (277, 40640), (283, 7684), (285, 12315), (286, 28521),
    (287, 96135), (289, 27940), (290, 11180), (291, 26290), (292, 59830), (294, 880),
    (300, 61490), (301, 27950), (303, 61490), (307, 22360), (308, 27950), (309, 61490),
    (311, 5590), (312, 5590), (313, 5590), (315, 61490), (316, 27950), (319, 61490),
    (320, 2540), (322, 50220), (323, 657360), (324, 379290), (325, 101220), (326, 48120),
    (327, 328680), (328, 50610), (330, 179970), (331, 939000), (332, 648360), (333, 357720),
    (334, 178860), (335, 469500), (336, 178860), (338, 514200), (339, 603600), (340, 357680),
    (341, 111760), (342, 55880), (343, 301800), (344, 55880), (346, 223520), (347, 888012),
    (348, 605870), (349, 323728), (350, 161864), (351, 481569), (352, 199427), (353, 75126),
    (354, 534767), (355, 665600), (356, 373440), (357, 81280), (359, 332800), (360, 40640),
    (362, 243840), (363, 3743480), (364, 2737430), (365, 1731380), (366, 725330), (367, 2807610),
    (368, 1801560), (369, 1871740), (370, 935870), (371, 848220), (372, 539170), (373, 230120),
    (374, 115060), (375, 471290), (376, 162240), (377, 94360), (378, 318700), (379, 503040),
    (380, 251520), (383, 251520), (387, 205964), (388, 489280), (389, 403780), (390, 608145),
    (391, 403844), (392, 514074), (393, 552265), (394, 160450)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node8_checked : check (⟨[(280, -1)], -1⟩ :: ⟨[(224, 1)], 13⟩ :: rows) node8 = true :=
  by decide +kernel

private def node2 : Refutation 314 :=
  .split 280 0 node3 node8

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node2_checked : check (⟨[(224, 1)], 13⟩ :: rows) node2 = true :=
  Bool.and_eq_true_iff.mpr ⟨node3_checked, node8_checked⟩

private def node9 : Refutation 314 :=
  (.combination [
    (0, 22390244), (1, 38989016), (2, 14677396), (4, 1412328), (5, 559056), (6, 147000),
    (7, 147000), (8, 147000), (9, 1559328), (11, 706056), (13, 294000), (14, 2118384),
    (16, 1265328), (17, 559056), (18, 4866736), (20, 1412328), (21, 412056), (22, 1412328),
    (24, 658912), (26, 2071240), (27, 1217968), (28, 658912), (31, 6132064), (32, 1824384),
    (33, 1824384), (35, 456504), (36, 4719736), (37, 1868832), (38, 603504), (39, 456504),
    (40, 1265328), (43, 1265328), (47, 1015560), (48, 1015560), (49, 3693216), (50, 6294352),
    (51, 1162560), (52, 868560), (53, 1971384), (56, 1971384), (61, 3383712), (62, 559056),
    (64, 147000), (66, 1412328), (67, 2530440), (68, 1412328), (71, 1412328), (72, 559056),
    (75, 1824384), (76, 1824384), (78, 294000), (79, 147000), (80, 3089712), (81, 265056),
    (83, 4572736), (84, 1265328), (87, 1265328), (90, 1118112), (92, 147000), (94, 147000),
    (95, 775896), (96, 1754760), (97, 412056), (99, 26508836), (100, 20568172), (103, 503648),
    (105, 503648), (106, 503648), (108, 503648), (109, 503648), (110, 2584608), (112, 503648),
    (113, 503648), (114, 2584608), (115, 2584608), (116, 2080960), (119, 2080960), (123, 2584608),
    (128, 873851), (129, 2584608), (130, 2584608), (132, 873851), (133, 873851), (134, 1710757),
    (135, 703461), (136, 1710757), (137, 503648), (138, 503648), (139, 503648), (140, 503648),
    (141, 2584608), (143, 503648), (144, 503648), (146, 2584608), (147, 2584608), (148, 2080960),
    (151, 2080960), (155, 2584608), (158, 2584608), (159, 2584608), (160, 2584608), (161, 2584608),
    (162, 2584608), (163, 140727376), (164, 19408652), (165, 2670464), (166, 19160340), (167, 19160340),
    (168, 378763332), (169, 38989016), (170, 33754280), (171, 15839956), (172, 18315972), (173, 309511656),
    (174, 47310672), (175, 20671284), (176, 3893764), (177, 267359880), (178, 32443048), (179, 23920708),
    (180, 9403652), (182, 2597266), (183, 368604672), (184, 44903168), (185, 24997892), (186, 9057244),
    (187, 19160340), (188, 2918776), (189, 22079116), (191, 378198168), (192, 38989016), (193, 32751716),
    (194, 15336308), (195, 375042936), (196, 44462168), (197, 29093444), (198, 10322356), (199, 14627508),
    (200, 352688904), (201, 42785000), (202, 34262660), (203, 12636172), (204, 243312132), (205, 28324584),
    (206, 25972584), (207, 9458292), (210, 1489872), (211, 248312), (216, 8495040), (217, 13635744),
    (218, 3688464), (219, 17512656), (220, 2918776), (223, 2918776), (224, 2918776), (225, 2252200),
    (226, 5940664), (229, 494184), (231, 658912), (232, 3160368), (233, 5176240), (234, 13755632),
    (236, 3408936), (237, 13021872), (238, 4158200), (239, 10245816), (240, 2762784), (241, 294000),
    (242, 1096394), (255, 1002564), (257, 3591252), (258, 5283336), (259, 4020920), (260, 4624424),
    (261, 3727944), (262, 6842664), (263, 5989392), (264, 4875216), (269, 147000), (272, 209648),
    (277, 868560), (278, 706272), (279, 1118328), (280, 559056), (281, 1412328), (282, 2118384),
    (284, 412056), (286, 1824384), (287, 1118328), (288, 1162560), (290, 2584608), (291, 2584608),
    (292, 1710757), (294, 1007296), (296, 1007296), (298, 1710757), (299, 2584608), (300, 3591904),
    (302, 873851), (307, 2584608), (308, 2584608), (311, 1007296), (313, 1007296), (314, 2584608),
    (315, 3591904), (318, 2584608), (319, 1007296), (320, 1710757), (322, 39977384), (323, 22063060),
    (324, 4148736), (325, 2074368), (326, 19988692), (327, 2074368), (329, 5332368), (330, 59322552),
    (331, 42545032), (332, 25767512), (333, 12883756), (334, 29661276), (335, 12883756), (337, 15499384),
    (338, 39260920), (339, 24743864), (340, 10226808), (341, 5113404), (342, 19630460), (343, 5113404),
    (346, 45648104), (347, 29707456), (348, 13766808), (349, 6883404), (350, 22824052), (351, 6883404),
    (353, 25298808), (354, 38989016), (355, 21573608), (356, 4158200), (357, 2079100), (358, 19494508),
    (359, 2079100), (361, 8316400), (362, 54439640), (363, 35668552), (364, 16897464), (365, 8448732),
    (366, 30545644), (367, 11774556), (368, 6651648), (369, 23817456), (370, 61233608), (371, 39607120),
    (372, 17980632), (373, 8990316), (374, 33847564), (375, 12221076), (376, 6461520), (378, 47140584),
    (379, 30626292), (380, 14112000), (381, 7056000), (382, 28274292), (383, 11760000), (384, 9408000),
    (386, 15916820), (387, 19416916), (388, 16815780), (389, 25949476), (390, 17933892), (391, 22264996),
    (392, 20848684)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node9_checked : check (⟨[(224, -1)], -14⟩ :: rows) node9 = true :=
  by decide +kernel

private def certificate : Refutation 314 :=
  .split 224 13 node2 node9

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem checked : check (rows) certificate = true :=
  Bool.and_eq_true_iff.mpr ⟨node2_checked, node9_checked⟩

private theorem no_profile (x : Fin 314 → ℤ) (h : ∀ r ∈ rows, lhs x r ≤ r.rhs) : False :=
  false_of_checked x rows certificate checked h

open D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
open Q9DisconnectedRowCatalogue

def layout : Bool → Finset Q9MonochromaticProfiles.Mask
  | false => {7}
  | true => {0, 1, 2, 4, 9, 10, 13}

private def exposures : List (Bool × Q9MonochromaticProfiles.Mask) := [(false, 7), (true, 0), (true, 1), (true, 2), (true, 4), (true, 9), (true, 10), (true, 13)]

private def columns : Vector Q9ProfileRows.Variable 314 :=
  ⟨profileColumns layout exposures, by decide +kernel⟩

private def specs : List Spec := [
  .chosenSum false true,
  .oppositeSum false true,
  .freeSum false false,
  .edgeSum false 0 true,
  .edgeSum false 1 true,
  .edgeSum false 2 true,
  .chosenDegree false 0 false,
  .oppositeDegree false 0 true,
  .edgeTarget false 0 0,
  .edgeSource false 0 1,
  .edgeTarget false 0 1,
  .edgeSource false 0 2,
  .edgeTarget false 0 2,
  .edgeSource false 0 3,
  .oppositeDegree false 1 true,
  .edgeTarget false 1 0,
  .edgeSource false 1 1,
  .edgeSource false 1 2,
  .chosenDegree false 2 false,
  .edgeSource false 2 0,
  .edgeTarget false 2 1,
  .edgeSource false 2 2,
  .chosenDegree false 3 true,
  .chosenDegree false 3 false,
  .oppositeDegree false 3 false,
  .edgeTarget false 3 0,
  .edgeTarget false 3 1,
  .edgeTarget false 3 3,
  .chosenDegree false 4 true,
  .oppositeDegree false 4 false,
  .edgeSource false 4 0,
  .edgeSource false 4 1,
  .edgeSource false 4 3,
  .chosenDegree false 5 true,
  .chosenDegree false 5 false,
  .oppositeDegree false 5 false,
  .edgeTarget false 5 0,
  .edgeTarget false 5 2,
  .edgeTarget false 5 3,
  .chosenDegree false 6 true,
  .chosenDegree false 6 false,
  .oppositeDegree false 6 true,
  .oppositeDegree false 6 false,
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
  .edgeTarget false 8 0,
  .edgeTarget false 8 1,
  .edgeSource false 8 2,
  .chosenDegree false 9 false,
  .edgeSource false 9 0,
  .edgeSource false 9 1,
  .edgeSource false 9 2,
  .edgeTarget false 9 2,
  .oppositeDegree false 10 true,
  .edgeSource false 10 0,
  .edgeSource false 10 1,
  .edgeSource false 10 2,
  .chosenDegree false 11 true,
  .oppositeDegree false 11 false,
  .edgeTarget false 11 0,
  .edgeTarget false 11 1,
  .edgeSource false 11 2,
  .edgeSource false 11 3,
  .chosenDegree false 12 true,
  .oppositeDegree false 12 false,
  .edgeSource false 12 1,
  .edgeTarget false 12 2,
  .chosenDegree false 13 true,
  .edgeSource false 13 0,
  .edgeSource false 13 1,
  .edgeTarget false 13 2,
  .edgeSource false 13 3,
  .chosenDegree false 14 true,
  .chosenDegree false 14 false,
  .oppositeDegree false 14 true,
  .oppositeDegree false 14 false,
  .edgeSource false 14 0,
  .edgeSource false 14 1,
  .edgeTarget false 14 1,
  .edgeTarget false 14 2,
  .chosenDegree false 15 true,
  .chosenDegree false 15 false,
  .oppositeDegree false 15 true,
  .edgeSource false 15 0,
  .edgeTarget false 15 0,
  .edgeTarget false 15 1,
  .edgeTarget false 15 2,
  .chosenSum true true,
  .oppositeSum true true,
  .freeSum true true,
  .edgeSum true 1 false,
  .edgeSum true 2 false,
  .edgeSum true 3 true,
  .chosenDegree true 0 false,
  .oppositeDegree true 0 true,
  .edgeTarget true 0 3,
  .chosenDegree true 1 false,
  .oppositeDegree true 1 true,
  .edgeTarget true 1 1,
  .chosenDegree true 2 true,
  .chosenDegree true 2 false,
  .oppositeDegree true 2 true,
  .edgeTarget true 2 0,
  .edgeTarget true 2 2,
  .chosenDegree true 3 true,
  .chosenDegree true 3 false,
  .oppositeDegree true 3 true,
  .oppositeDegree true 3 false,
  .edgeTarget true 3 2,
  .chosenDegree true 4 false,
  .oppositeDegree true 4 true,
  .edgeTarget true 4 1,
  .edgeTarget true 4 3,
  .chosenDegree true 5 false,
  .oppositeDegree true 5 true,
  .edgeSource true 5 1,
  .edgeTarget true 5 1,
  .chosenDegree true 6 true,
  .oppositeDegree true 6 false,
  .edgeTarget true 6 0,
  .chosenDegree true 7 true,
  .oppositeDegree true 7 false,
  .edgeSource true 7 0,
  .edgeSource true 7 2,
  .edgeSource true 7 3,
  .chosenDegree true 8 false,
  .oppositeDegree true 8 true,
  .chosenDegree true 9 false,
  .oppositeDegree true 9 true,
  .edgeTarget true 9 1,
  .chosenDegree true 10 true,
  .chosenDegree true 10 false,
  .oppositeDegree true 10 true,
  .oppositeDegree true 10 false,
  .edgeTarget true 10 0,
  .edgeTarget true 10 2,
  .chosenDegree true 11 true,
  .chosenDegree true 11 false,
  .oppositeDegree true 11 true,
  .oppositeDegree true 11 false,
  .edgeSource true 11 2,
  .chosenDegree true 12 false,
  .oppositeDegree true 12 true,
  .edgeSource true 12 1,
  .chosenDegree true 13 false,
  .oppositeDegree true 13 true,
  .edgeTarget true 13 1,
  .chosenDegree true 14 true,
  .oppositeDegree true 14 false,
  .chosenDegree true 15 true,
  .oppositeDegree true 15 false,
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
  .totalCap 9,
  .exposedJoint true 9,
  .totalCap 10,
  .exposedJoint true 10,
  .mixedOneHot 11 false,
  .mixedChosen false 11 false,
  .mixedChosen true 11 false,
  .mixedOpposite 11,
  .mixedOneHot 12 false,
  .mixedChosen false 12 false,
  .mixedChosen true 12 false,
  .mixedOpposite 12,
  .totalCap 13,
  .mixedOneHot 14 false,
  .mixedChosen false 14 false,
  .mixedChosen true 14 false,
  .mixedOpposite 14,
  .mixedOneHot 15 false,
  .mixedChosen false 15 false,
  .mixedChosen true 15 false,
  .mixedOpposite 15,
  .exposureLink false 7 3,
  .exposureCap false 7,
  .exposureLink true 0 3,
  .exposureCap true 0,
  .exposureLink true 1 2,
  .exposureCap true 1,
  .exposureLink true 2 2,
  .exposureCap true 2,
  .exposureLink true 4 0,
  .exposureLink true 4 1,
  .exposureCap true 4,
  .exposureLink true 10 2,
  .exposureCap true 10,
  .exposureLink true 13 3,
  .exposureCap true 13,
  .midpointJoint 7 1 5 1 2,
  .midpointJoint 7 2 6 0 2,
  .midpointJoint 7 4 6 0 1,
  .midpointJoint 7 13 15 3 1,
  .crossOpposite false 7 0,
  .crossOpposite false 7 1,
  .crossOpposite false 7 2,
  .crossOpposite false 7 3,
  .mixedFree false 3,
  .receiver false 3,
  .mixedFree false 5,
  .receiver false 5,
  .mixedFree false 6,
  .receiver false 6,
  .receiver false 8,
  .receiver false 11,
  .receiver false 12,
  .receiver false 14,
  .mixedFiveOpposite false 15,
  .exposedForeign false 7 0,
  .edgeOverlap true 0 1,
  .edgeOverlap true 2 1,
  .edgeOverlap true 10 1,
  .edgeOverlap true 10 3,
  .edgeOverlap true 13 2,
  .mixedFree true 3,
  .mixedFree true 11,
  .mixedFiveOpposite true 11,
  .mixedFree true 12,
  .mixedFiveOpposite true 12,
  .exposedFree true 0 3,
  .exposedFree true 9 0,
  .chosenLowerMixed true 3,
  .chosenLowerMixed true 5,
  .chosenLowerMixed true 15,
  .nonneg (.opposite false 0),
  .nonneg (.opposite false 1),
  .nonneg (.opposite false 2),
  .nonneg (.opposite false 4),
  .nonneg (.opposite false 9),
  .nonneg (.opposite false 10),
  .nonneg (.opposite false 13),
  .nonneg (.opposite true 7),
  .nonneg (.free false 1),
  .nonneg (.free false 4),
  .nonneg (.free false 10),
  .nonneg (.free false 13),
  .nonneg (.free false 14),
  .nonneg (.edge false 2 3),
  .nonneg (.edge false 3 2),
  .nonneg (.edge false 4 2),
  .nonneg (.edge false 5 0),
  .nonneg (.edge false 5 2),
  .nonneg (.edge false 5 3),
  .nonneg (.edge false 6 0),
  .nonneg (.edge false 6 1),
  .nonneg (.edge false 6 2),
  .nonneg (.edge false 8 0),
  .nonneg (.edge false 8 1),
  .nonneg (.edge false 8 3),
  .nonneg (.edge false 11 3),
  .nonneg (.edge false 12 0),
  .nonneg (.edge false 12 2),
  .nonneg (.edge false 12 3),
  .nonneg (.edge false 14 2),
  .nonneg (.edge false 15 3),
  .nonneg (.edge true 2 1),
  .nonneg (.edge true 3 0),
  .nonneg (.edge true 3 1),
  .nonneg (.edge true 3 2),
  .nonneg (.edge true 3 3),
  .nonneg (.edge true 4 2),
  .nonneg (.edge true 5 0),
  .nonneg (.edge true 5 2),
  .nonneg (.edge true 5 3),
  .nonneg (.edge true 6 0),
  .nonneg (.edge true 6 1),
  .nonneg (.edge true 6 2),
  .nonneg (.edge true 7 0),
  .nonneg (.edge true 7 1),
  .nonneg (.edge true 7 2),
  .nonneg (.edge true 7 3),
  .nonneg (.edge true 8 0),
  .nonneg (.edge true 8 1),
  .nonneg (.edge true 11 0),
  .nonneg (.edge true 11 1),
  .nonneg (.edge true 11 3),
  .nonneg (.edge true 12 0),
  .nonneg (.edge true 12 2),
  .nonneg (.edge true 12 3),
  .nonneg (.edge true 13 2),
  .nonneg (.edge true 14 1),
  .nonneg (.edge true 14 2),
  .nonneg (.edge true 14 3),
  .nonneg (.edge true 15 0),
  .nonneg (.edge true 15 1),
  .nonneg (.edge true 15 2),
  .nonneg (.edge true 15 3),
  .directionLower false,
  .nonneg (.mix 3 1 1),
  .nonneg (.mix 3 1 2),
  .nonneg (.mix 3 1 3),
  .nonneg (.mix 3 1 4),
  .nonneg (.mix 3 2 1),
  .nonneg (.mix 3 2 2),
  .nonneg (.mix 3 3 1),
  .nonneg (.mix 3 4 1),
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
  .nonneg (.mix 11 1 1),
  .nonneg (.mix 11 1 2),
  .nonneg (.mix 11 1 3),
  .nonneg (.mix 11 1 4),
  .nonneg (.mix 11 2 1),
  .nonneg (.mix 11 2 2),
  .nonneg (.mix 11 3 1),
  .nonneg (.mix 11 4 1),
  .nonneg (.mix 12 1 1),
  .nonneg (.mix 12 1 2),
  .nonneg (.mix 12 1 3),
  .nonneg (.mix 12 1 4),
  .nonneg (.mix 12 2 1),
  .nonneg (.mix 12 2 2),
  .nonneg (.mix 12 3 1),
  .nonneg (.mix 12 4 1),
  .nonneg (.mix 14 1 1),
  .nonneg (.mix 14 1 2),
  .nonneg (.mix 14 1 3),
  .nonneg (.mix 14 1 4),
  .nonneg (.mix 14 2 1),
  .nonneg (.mix 14 2 2),
  .nonneg (.mix 14 3 1),
  .nonneg (.mix 14 4 1),
  .nonneg (.mix 15 1 1),
  .nonneg (.mix 15 1 2),
  .nonneg (.mix 15 1 3),
  .nonneg (.mix 15 1 4),
  .nonneg (.mix 15 2 1),
  .nonneg (.mix 15 2 2),
  .nonneg (.mix 15 3 1),
  .nonneg (.mix 15 4 1),
  .chosenZero false 0,
  .chosenZero false 1,
  .chosenZero false 2,
  .chosenZero false 4,
  .chosenZero false 9,
  .chosenZero false 10,
  .chosenZero false 13,
  .chosenZero true 7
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

end Q9DisconnectedEightReplay26
