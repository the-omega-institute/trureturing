/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9DisconnectedEightReplay20
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact integer refutation for a disconnected eight-pure representative. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9IntegerProfileReplay
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9DisconnectedRowCatalogue

-- Generated from disconnected-exact.jsonl line 20 by generate.py.
-- Pure false masks [7] and pure true masks [0, 1, 2, 4, 8, 11, 13].
-- Row comments name the source and its explicit colour, mask and axis arguments.
-- Lean checks the annotations against the exact sparse rows and layout.

/-! Verified row and integer certificates for a transverse orbit representative. -/

set_option autoImplicit false

namespace Q9DisconnectedEightReplay20
open D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9IntegerProfileReplay

private def rows : List (Row 313) := [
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
  -- 6 matrix[6] lower · Q9ProfileRows.edge_sum(false, 3) [equality, right ≤ left]
  ⟨[(99, -1), (103, -1), (107, -1), (111, -1), (115, -1), (119, -1), (123, -1), (127, -1), (131, -1), (135, -1), (139, -1), (143, -1), (147, -1), (151, -1), (155, -1), (159, -1), (224, 1)], 0⟩,
  -- 7 matrix[7] upper · Q9ProfileRows.chosen_degree(false, 0) [equality, left ≤ right]
  ⟨[(0, 3), (64, -1), (96, -1), (97, -1), (98, -1), (99, -1)], 0⟩,
  -- 8 matrix[8] lower · Q9ProfileRows.opposite_degree(false, 0) [equality, right ≤ left]
  ⟨[(32, -3), (64, 1), (100, 1), (105, 1), (114, 1), (131, 1)], 0⟩,
  -- 9 matrix[10] upper · Q9ProfileRows.edge_target(false, 0, 0)
  ⟨[(33, -1), (96, 1)], 0⟩,
  -- 10 matrix[14] upper · Q9ProfileRows.edge_target(false, 0, 1)
  ⟨[(34, -1), (97, 1)], 0⟩,
  -- 11 matrix[17] upper · Q9ProfileRows.edge_source(false, 0, 2)
  ⟨[(0, -1), (98, 1)], 0⟩,
  -- 12 matrix[18] upper · Q9ProfileRows.edge_target(false, 0, 2)
  ⟨[(36, -1), (98, 1)], 0⟩,
  -- 13 matrix[22] upper · Q9ProfileRows.edge_target(false, 0, 3)
  ⟨[(40, -1), (99, 1)], 0⟩,
  -- 14 matrix[26] lower · Q9ProfileRows.opposite_degree(false, 1) [equality, right ≤ left]
  ⟨[(33, -3), (65, 1), (96, 1), (109, 1), (118, 1), (135, 1)], 0⟩,
  -- 15 matrix[31] upper · Q9ProfileRows.edge_source(false, 1, 1)
  ⟨[(1, -1), (101, 1)], 0⟩,
  -- 16 matrix[35] upper · Q9ProfileRows.edge_source(false, 1, 2)
  ⟨[(1, -1), (102, 1)], 0⟩,
  -- 17 matrix[39] upper · Q9ProfileRows.edge_source(false, 1, 3)
  ⟨[(1, -1), (103, 1)], 0⟩,
  -- 18 matrix[43] lower · Q9ProfileRows.chosen_degree(false, 2) [equality, right ≤ left]
  ⟨[(2, -3), (66, 1), (104, 1), (105, 1), (106, 1), (107, 1)], 0⟩,
  -- 19 matrix[44] upper · Q9ProfileRows.opposite_degree(false, 2) [equality, left ≤ right]
  ⟨[(34, 3), (66, -1), (97, -1), (108, -1), (122, -1), (139, -1)], 0⟩,
  -- 20 matrix[45] upper · Q9ProfileRows.edge_source(false, 2, 0)
  ⟨[(2, -1), (104, 1)], 0⟩,
  -- 21 matrix[50] upper · Q9ProfileRows.edge_target(false, 2, 1)
  ⟨[(32, -1), (105, 1)], 0⟩,
  -- 22 matrix[53] upper · Q9ProfileRows.edge_source(false, 2, 2)
  ⟨[(2, -1), (106, 1)], 0⟩,
  -- 23 matrix[57] upper · Q9ProfileRows.edge_source(false, 2, 3)
  ⟨[(2, -1), (107, 1)], 0⟩,
  -- 24 matrix[61] lower · Q9ProfileRows.chosen_degree(false, 3) [equality, right ≤ left]
  ⟨[(3, -3), (67, 1), (108, 1), (109, 1), (110, 1), (111, 1)], 0⟩,
  -- 25 matrix[62] upper · Q9ProfileRows.opposite_degree(false, 3) [equality, left ≤ right]
  ⟨[(35, 3), (67, -1), (101, -1), (104, -1), (126, -1), (143, -1)], 0⟩,
  -- 26 matrix[68] upper · Q9ProfileRows.edge_target(false, 3, 1)
  ⟨[(33, -1), (109, 1)], 0⟩,
  -- 27 matrix[79] lower · Q9ProfileRows.chosen_degree(false, 4) [equality, right ≤ left]
  ⟨[(4, -3), (68, 1), (112, 1), (113, 1), (114, 1), (115, 1)], 0⟩,
  -- 28 matrix[79] upper · Q9ProfileRows.chosen_degree(false, 4) [equality, left ≤ right]
  ⟨[(4, 3), (68, -1), (112, -1), (113, -1), (114, -1), (115, -1)], 0⟩,
  -- 29 matrix[80] lower · Q9ProfileRows.opposite_degree(false, 4) [equality, right ≤ left]
  ⟨[(36, -3), (68, 1), (98, 1), (116, 1), (121, 1), (147, 1)], 0⟩,
  -- 30 matrix[80] upper · Q9ProfileRows.opposite_degree(false, 4) [equality, left ≤ right]
  ⟨[(36, 3), (68, -1), (98, -1), (116, -1), (121, -1), (147, -1)], 0⟩,
  -- 31 matrix[81] upper · Q9ProfileRows.edge_source(false, 4, 0)
  ⟨[(4, -1), (112, 1)], 0⟩,
  -- 32 matrix[85] upper · Q9ProfileRows.edge_source(false, 4, 1)
  ⟨[(4, -1), (113, 1)], 0⟩,
  -- 33 matrix[90] upper · Q9ProfileRows.edge_target(false, 4, 2)
  ⟨[(32, -1), (114, 1)], 0⟩,
  -- 34 matrix[93] upper · Q9ProfileRows.edge_source(false, 4, 3)
  ⟨[(4, -1), (115, 1)], 0⟩,
  -- 35 matrix[97] lower · Q9ProfileRows.chosen_degree(false, 5) [equality, right ≤ left]
  ⟨[(5, -3), (69, 1), (116, 1), (117, 1), (118, 1), (119, 1)], 0⟩,
  -- 36 matrix[97] upper · Q9ProfileRows.chosen_degree(false, 5) [equality, left ≤ right]
  ⟨[(5, 3), (69, -1), (116, -1), (117, -1), (118, -1), (119, -1)], 0⟩,
  -- 37 matrix[98] lower · Q9ProfileRows.opposite_degree(false, 5) [equality, right ≤ left]
  ⟨[(37, -3), (69, 1), (102, 1), (112, 1), (125, 1), (151, 1)], 0⟩,
  -- 38 matrix[98] upper · Q9ProfileRows.opposite_degree(false, 5) [equality, left ≤ right]
  ⟨[(37, 3), (69, -1), (102, -1), (112, -1), (125, -1), (151, -1)], 0⟩,
  -- 39 matrix[108] upper · Q9ProfileRows.edge_target(false, 5, 2)
  ⟨[(33, -1), (118, 1)], 0⟩,
  -- 40 matrix[112] upper · Q9ProfileRows.edge_target(false, 5, 3)
  ⟨[(45, -1), (119, 1)], 0⟩,
  -- 41 matrix[115] upper · Q9ProfileRows.chosen_degree(false, 6) [equality, left ≤ right]
  ⟨[(6, 3), (70, -1), (120, -1), (121, -1), (122, -1), (123, -1)], 0⟩,
  -- 42 matrix[116] lower · Q9ProfileRows.opposite_degree(false, 6) [equality, right ≤ left]
  ⟨[(38, -3), (70, 1), (106, 1), (113, 1), (124, 1), (155, 1)], 0⟩,
  -- 43 matrix[122] upper · Q9ProfileRows.edge_target(false, 6, 1)
  ⟨[(36, -1), (121, 1)], 0⟩,
  -- 44 matrix[126] upper · Q9ProfileRows.edge_target(false, 6, 2)
  ⟨[(34, -1), (122, 1)], 0⟩,
  -- 45 matrix[129] upper · Q9ProfileRows.edge_source(false, 6, 3)
  ⟨[(6, -1), (123, 1)], 0⟩,
  -- 46 matrix[130] upper · Q9ProfileRows.edge_target(false, 6, 3)
  ⟨[(46, -1), (123, 1)], 0⟩,
  -- 47 matrix[133] upper · Q9ProfileRows.chosen_degree(false, 7) [equality, left ≤ right]
  ⟨[(7, 3), (71, -1), (124, -1), (125, -1), (126, -1), (127, -1)], 0⟩,
  -- 48 matrix[134] lower · Q9ProfileRows.opposite_degree(false, 7) [equality, right ≤ left]
  ⟨[(39, -3), (71, 1), (110, 1), (117, 1), (120, 1), (159, 1)], 0⟩,
  -- 49 matrix[136] upper · Q9ProfileRows.edge_target(false, 7, 0)
  ⟨[(38, -1), (124, 1)], 0⟩,
  -- 50 matrix[140] upper · Q9ProfileRows.edge_target(false, 7, 1)
  ⟨[(37, -1), (125, 1)], 0⟩,
  -- 51 matrix[144] upper · Q9ProfileRows.edge_target(false, 7, 2)
  ⟨[(35, -1), (126, 1)], 0⟩,
  -- 52 matrix[148] upper · Q9ProfileRows.edge_target(false, 7, 3)
  ⟨[(47, -1), (127, 1)], 0⟩,
  -- 53 matrix[151] lower · Q9ProfileRows.chosen_degree(false, 8) [equality, right ≤ left]
  ⟨[(8, -3), (72, 1), (128, 1), (129, 1), (130, 1), (131, 1)], 0⟩,
  -- 54 matrix[153] upper · Q9ProfileRows.edge_source(false, 8, 0)
  ⟨[(8, -1), (128, 1)], 0⟩,
  -- 55 matrix[157] upper · Q9ProfileRows.edge_source(false, 8, 1)
  ⟨[(8, -1), (129, 1)], 0⟩,
  -- 56 matrix[161] upper · Q9ProfileRows.edge_source(false, 8, 2)
  ⟨[(8, -1), (130, 1)], 0⟩,
  -- 57 matrix[169] lower · Q9ProfileRows.chosen_degree(false, 9) [equality, right ≤ left]
  ⟨[(9, -3), (73, 1), (132, 1), (133, 1), (134, 1), (135, 1)], 0⟩,
  -- 58 matrix[169] upper · Q9ProfileRows.chosen_degree(false, 9) [equality, left ≤ right]
  ⟨[(9, 3), (73, -1), (132, -1), (133, -1), (134, -1), (135, -1)], 0⟩,
  -- 59 matrix[170] lower · Q9ProfileRows.opposite_degree(false, 9) [equality, right ≤ left]
  ⟨[(41, -3), (73, 1), (103, 1), (128, 1), (141, 1), (150, 1)], 0⟩,
  -- 60 matrix[170] upper · Q9ProfileRows.opposite_degree(false, 9) [equality, left ≤ right]
  ⟨[(41, 3), (73, -1), (103, -1), (128, -1), (141, -1), (150, -1)], 0⟩,
  -- 61 matrix[172] upper · Q9ProfileRows.edge_target(false, 9, 0)
  ⟨[(40, -1), (132, 1)], 0⟩,
  -- 62 matrix[176] upper · Q9ProfileRows.edge_target(false, 9, 1)
  ⟨[(43, -1), (133, 1)], 0⟩,
  -- 63 matrix[180] upper · Q9ProfileRows.edge_target(false, 9, 2)
  ⟨[(45, -1), (134, 1)], 0⟩,
  -- 64 matrix[184] upper · Q9ProfileRows.edge_target(false, 9, 3)
  ⟨[(33, -1), (135, 1)], 0⟩,
  -- 65 matrix[187] lower · Q9ProfileRows.chosen_degree(false, 10) [equality, right ≤ left]
  ⟨[(10, -3), (74, 1), (136, 1), (137, 1), (138, 1), (139, 1)], 0⟩,
  -- 66 matrix[188] upper · Q9ProfileRows.opposite_degree(false, 10) [equality, left ≤ right]
  ⟨[(42, 3), (74, -1), (107, -1), (129, -1), (140, -1), (154, -1)], 0⟩,
  -- 67 matrix[194] upper · Q9ProfileRows.edge_target(false, 10, 1)
  ⟨[(40, -1), (137, 1)], 0⟩,
  -- 68 matrix[197] upper · Q9ProfileRows.edge_source(false, 10, 2)
  ⟨[(10, -1), (138, 1)], 0⟩,
  -- 69 matrix[205] lower · Q9ProfileRows.chosen_degree(false, 11) [equality, right ≤ left]
  ⟨[(11, -3), (75, 1), (140, 1), (141, 1), (142, 1), (143, 1)], 0⟩,
  -- 70 matrix[206] upper · Q9ProfileRows.opposite_degree(false, 11) [equality, left ≤ right]
  ⟨[(43, 3), (75, -1), (111, -1), (133, -1), (136, -1), (158, -1)], 0⟩,
  -- 71 matrix[207] upper · Q9ProfileRows.edge_source(false, 11, 0)
  ⟨[(11, -1), (140, 1)], 0⟩,
  -- 72 matrix[211] upper · Q9ProfileRows.edge_source(false, 11, 1)
  ⟨[(11, -1), (141, 1)], 0⟩,
  -- 73 matrix[219] upper · Q9ProfileRows.edge_source(false, 11, 3)
  ⟨[(11, -1), (143, 1)], 0⟩,
  -- 74 matrix[223] lower · Q9ProfileRows.chosen_degree(false, 12) [equality, right ≤ left]
  ⟨[(12, -3), (76, 1), (144, 1), (145, 1), (146, 1), (147, 1)], 0⟩,
  -- 75 matrix[223] upper · Q9ProfileRows.chosen_degree(false, 12) [equality, left ≤ right]
  ⟨[(12, 3), (76, -1), (144, -1), (145, -1), (146, -1), (147, -1)], 0⟩,
  -- 76 matrix[224] upper · Q9ProfileRows.opposite_degree(false, 12) [equality, left ≤ right]
  ⟨[(44, 3), (76, -1), (115, -1), (130, -1), (148, -1), (153, -1)], 0⟩,
  -- 77 matrix[234] upper · Q9ProfileRows.edge_target(false, 12, 2)
  ⟨[(40, -1), (146, 1)], 0⟩,
  -- 78 matrix[241] lower · Q9ProfileRows.chosen_degree(false, 13) [equality, right ≤ left]
  ⟨[(13, -3), (77, 1), (148, 1), (149, 1), (150, 1), (151, 1)], 0⟩,
  -- 79 matrix[242] lower · Q9ProfileRows.opposite_degree(false, 13) [equality, right ≤ left]
  ⟨[(45, -3), (77, 1), (119, 1), (134, 1), (144, 1), (157, 1)], 0⟩,
  -- 80 matrix[242] upper · Q9ProfileRows.opposite_degree(false, 13) [equality, left ≤ right]
  ⟨[(45, 3), (77, -1), (119, -1), (134, -1), (144, -1), (157, -1)], 0⟩,
  -- 81 matrix[243] upper · Q9ProfileRows.edge_source(false, 13, 0)
  ⟨[(13, -1), (148, 1)], 0⟩,
  -- 82 matrix[247] upper · Q9ProfileRows.edge_source(false, 13, 1)
  ⟨[(13, -1), (149, 1)], 0⟩,
  -- 83 matrix[251] upper · Q9ProfileRows.edge_source(false, 13, 2)
  ⟨[(13, -1), (150, 1)], 0⟩,
  -- 84 matrix[255] upper · Q9ProfileRows.edge_source(false, 13, 3)
  ⟨[(13, -1), (151, 1)], 0⟩,
  -- 85 matrix[259] upper · Q9ProfileRows.chosen_degree(false, 14) [equality, left ≤ right]
  ⟨[(14, 3), (78, -1), (152, -1), (153, -1), (154, -1), (155, -1)], 0⟩,
  -- 86 matrix[260] lower · Q9ProfileRows.opposite_degree(false, 14) [equality, right ≤ left]
  ⟨[(46, -3), (78, 1), (123, 1), (138, 1), (145, 1), (156, 1)], 0⟩,
  -- 87 matrix[266] upper · Q9ProfileRows.edge_target(false, 14, 1)
  ⟨[(44, -1), (153, 1)], 0⟩,
  -- 88 matrix[270] upper · Q9ProfileRows.edge_target(false, 14, 2)
  ⟨[(42, -1), (154, 1)], 0⟩,
  -- 89 matrix[277] upper · Q9ProfileRows.chosen_degree(false, 15) [equality, left ≤ right]
  ⟨[(15, 3), (79, -1), (156, -1), (157, -1), (158, -1), (159, -1)], 0⟩,
  -- 90 matrix[278] lower · Q9ProfileRows.opposite_degree(false, 15) [equality, right ≤ left]
  ⟨[(47, -3), (79, 1), (127, 1), (142, 1), (149, 1), (152, 1)], 0⟩,
  -- 91 matrix[279] upper · Q9ProfileRows.edge_source(false, 15, 0)
  ⟨[(15, -1), (156, 1)], 0⟩,
  -- 92 matrix[284] upper · Q9ProfileRows.edge_target(false, 15, 1)
  ⟨[(45, -1), (157, 1)], 0⟩,
  -- 93 matrix[288] upper · Q9ProfileRows.edge_target(false, 15, 2)
  ⟨[(43, -1), (158, 1)], 0⟩,
  -- 94 matrix[295] lower · Q9ProfileRows.chosen_sum(true) [equality, right ≤ left]
  ⟨[(16, -1), (17, -1), (18, -1), (19, -1), (20, -1), (21, -1), (22, -1), (23, -1), (24, -1), (25, -1), (26, -1), (27, -1), (28, -1), (29, -1), (30, -1), (31, -1), (225, 3)], 0⟩,
  -- 95 matrix[296] lower · Q9ProfileRows.opposite_sum(true) [equality, right ≤ left]
  ⟨[(48, -1), (49, -1), (50, -1), (51, -1), (52, -1), (53, -1), (54, -1), (55, -1), (56, -1), (57, -1), (58, -1), (59, -1), (60, -1), (61, -1), (62, -1), (63, -1), (225, 3)], 0⟩,
  -- 96 matrix[297] lower · Q9ProfileRows.free_sum(true) [equality, right ≤ left]
  ⟨[(80, -1), (81, -1), (82, -1), (83, -1), (84, -1), (85, -1), (86, -1), (87, -1), (88, -1), (89, -1), (90, -1), (91, -1), (92, -1), (93, -1), (94, -1), (95, -1), (225, 5)], 0⟩,
  -- 97 matrix[299] upper · Q9ProfileRows.edge_sum(true, 1) [equality, left ≤ right]
  ⟨[(161, 1), (165, 1), (169, 1), (173, 1), (177, 1), (181, 1), (185, 1), (189, 1), (193, 1), (197, 1), (201, 1), (205, 1), (209, 1), (213, 1), (217, 1), (221, 1), (225, -1)], 0⟩,
  -- 98 matrix[300] upper · Q9ProfileRows.edge_sum(true, 2) [equality, left ≤ right]
  ⟨[(162, 1), (166, 1), (170, 1), (174, 1), (178, 1), (182, 1), (186, 1), (190, 1), (194, 1), (198, 1), (202, 1), (206, 1), (210, 1), (214, 1), (218, 1), (222, 1), (225, -1)], 0⟩,
  -- 99 matrix[302] upper · Q9ProfileRows.chosen_degree(true, 0) [equality, left ≤ right]
  ⟨[(16, 3), (80, -1), (160, -1), (161, -1), (162, -1), (163, -1)], 0⟩,
  -- 100 matrix[303] lower · Q9ProfileRows.opposite_degree(true, 0) [equality, right ≤ left]
  ⟨[(48, -3), (80, 1), (164, 1), (169, 1), (178, 1), (195, 1)], 0⟩,
  -- 101 matrix[305] upper · Q9ProfileRows.edge_target(true, 0, 0)
  ⟨[(49, -1), (160, 1)], 0⟩,
  -- 102 matrix[313] upper · Q9ProfileRows.edge_target(true, 0, 2)
  ⟨[(52, -1), (162, 1)], 0⟩,
  -- 103 matrix[320] upper · Q9ProfileRows.chosen_degree(true, 1) [equality, left ≤ right]
  ⟨[(17, 3), (81, -1), (164, -1), (165, -1), (166, -1), (167, -1)], 0⟩,
  -- 104 matrix[321] lower · Q9ProfileRows.opposite_degree(true, 1) [equality, right ≤ left]
  ⟨[(49, -3), (81, 1), (160, 1), (173, 1), (182, 1), (199, 1)], 0⟩,
  -- 105 matrix[338] upper · Q9ProfileRows.chosen_degree(true, 2) [equality, left ≤ right]
  ⟨[(18, 3), (82, -1), (168, -1), (169, -1), (170, -1), (171, -1)], 0⟩,
  -- 106 matrix[339] lower · Q9ProfileRows.opposite_degree(true, 2) [equality, right ≤ left]
  ⟨[(50, -3), (82, 1), (161, 1), (172, 1), (186, 1), (203, 1)], 0⟩,
  -- 107 matrix[341] upper · Q9ProfileRows.edge_target(true, 2, 0)
  ⟨[(51, -1), (168, 1)], 0⟩,
  -- 108 matrix[349] upper · Q9ProfileRows.edge_target(true, 2, 2)
  ⟨[(54, -1), (170, 1)], 0⟩,
  -- 109 matrix[356] upper · Q9ProfileRows.chosen_degree(true, 3) [equality, left ≤ right]
  ⟨[(19, 3), (83, -1), (172, -1), (173, -1), (174, -1), (175, -1)], 0⟩,
  -- 110 matrix[357] lower · Q9ProfileRows.opposite_degree(true, 3) [equality, right ≤ left]
  ⟨[(51, -3), (83, 1), (165, 1), (168, 1), (190, 1), (207, 1)], 0⟩,
  -- 111 matrix[367] upper · Q9ProfileRows.edge_target(true, 3, 2)
  ⟨[(55, -1), (174, 1)], 0⟩,
  -- 112 matrix[374] lower · Q9ProfileRows.chosen_degree(true, 4) [equality, right ≤ left]
  ⟨[(20, -3), (84, 1), (176, 1), (177, 1), (178, 1), (179, 1)], 0⟩,
  -- 113 matrix[375] lower · Q9ProfileRows.opposite_degree(true, 4) [equality, right ≤ left]
  ⟨[(52, -3), (84, 1), (162, 1), (180, 1), (185, 1), (211, 1)], 0⟩,
  -- 114 matrix[381] upper · Q9ProfileRows.edge_target(true, 4, 1)
  ⟨[(54, -1), (177, 1)], 0⟩,
  -- 115 matrix[392] lower · Q9ProfileRows.chosen_degree(true, 5) [equality, right ≤ left]
  ⟨[(21, -3), (85, 1), (180, 1), (181, 1), (182, 1), (183, 1)], 0⟩,
  -- 116 matrix[393] upper · Q9ProfileRows.opposite_degree(true, 5) [equality, left ≤ right]
  ⟨[(53, 3), (85, -1), (166, -1), (176, -1), (189, -1), (215, -1)], 0⟩,
  -- 117 matrix[399] upper · Q9ProfileRows.edge_target(true, 5, 1)
  ⟨[(55, -1), (181, 1)], 0⟩,
  -- 118 matrix[410] lower · Q9ProfileRows.chosen_degree(true, 6) [equality, right ≤ left]
  ⟨[(22, -3), (86, 1), (184, 1), (185, 1), (186, 1), (187, 1)], 0⟩,
  -- 119 matrix[411] upper · Q9ProfileRows.opposite_degree(true, 6) [equality, left ≤ right]
  ⟨[(54, 3), (86, -1), (170, -1), (177, -1), (188, -1), (219, -1)], 0⟩,
  -- 120 matrix[428] lower · Q9ProfileRows.chosen_degree(true, 7) [equality, right ≤ left]
  ⟨[(23, -3), (87, 1), (188, 1), (189, 1), (190, 1), (191, 1)], 0⟩,
  -- 121 matrix[429] upper · Q9ProfileRows.opposite_degree(true, 7) [equality, left ≤ right]
  ⟨[(55, 3), (87, -1), (174, -1), (181, -1), (184, -1), (223, -1)], 0⟩,
  -- 122 matrix[430] upper · Q9ProfileRows.edge_source(true, 7, 0)
  ⟨[(23, -1), (188, 1)], 0⟩,
  -- 123 matrix[442] upper · Q9ProfileRows.edge_source(true, 7, 3)
  ⟨[(23, -1), (191, 1)], 0⟩,
  -- 124 matrix[446] upper · Q9ProfileRows.chosen_degree(true, 8) [equality, left ≤ right]
  ⟨[(24, 3), (88, -1), (192, -1), (193, -1), (194, -1), (195, -1)], 0⟩,
  -- 125 matrix[447] lower · Q9ProfileRows.opposite_degree(true, 8) [equality, right ≤ left]
  ⟨[(56, -3), (88, 1), (163, 1), (196, 1), (201, 1), (210, 1)], 0⟩,
  -- 126 matrix[449] upper · Q9ProfileRows.edge_target(true, 8, 0)
  ⟨[(57, -1), (192, 1)], 0⟩,
  -- 127 matrix[457] upper · Q9ProfileRows.edge_target(true, 8, 2)
  ⟨[(60, -1), (194, 1)], 0⟩,
  -- 128 matrix[464] upper · Q9ProfileRows.chosen_degree(true, 9) [equality, left ≤ right]
  ⟨[(25, 3), (89, -1), (196, -1), (197, -1), (198, -1), (199, -1)], 0⟩,
  -- 129 matrix[465] lower · Q9ProfileRows.opposite_degree(true, 9) [equality, right ≤ left]
  ⟨[(57, -3), (89, 1), (167, 1), (192, 1), (205, 1), (214, 1)], 0⟩,
  -- 130 matrix[482] upper · Q9ProfileRows.chosen_degree(true, 10) [equality, left ≤ right]
  ⟨[(26, 3), (90, -1), (200, -1), (201, -1), (202, -1), (203, -1)], 0⟩,
  -- 131 matrix[483] lower · Q9ProfileRows.opposite_degree(true, 10) [equality, right ≤ left]
  ⟨[(58, -3), (90, 1), (171, 1), (193, 1), (204, 1), (218, 1)], 0⟩,
  -- 132 matrix[492] upper · Q9ProfileRows.edge_source(true, 10, 2)
  ⟨[(26, -1), (202, 1)], 0⟩,
  -- 133 matrix[500] upper · Q9ProfileRows.chosen_degree(true, 11) [equality, left ≤ right]
  ⟨[(27, 3), (91, -1), (204, -1), (205, -1), (206, -1), (207, -1)], 0⟩,
  -- 134 matrix[501] lower · Q9ProfileRows.opposite_degree(true, 11) [equality, right ≤ left]
  ⟨[(59, -3), (91, 1), (175, 1), (197, 1), (200, 1), (222, 1)], 0⟩,
  -- 135 matrix[511] upper · Q9ProfileRows.edge_target(true, 11, 2)
  ⟨[(63, -1), (206, 1)], 0⟩,
  -- 136 matrix[518] lower · Q9ProfileRows.chosen_degree(true, 12) [equality, right ≤ left]
  ⟨[(28, -3), (92, 1), (208, 1), (209, 1), (210, 1), (211, 1)], 0⟩,
  -- 137 matrix[519] upper · Q9ProfileRows.opposite_degree(true, 12) [equality, left ≤ right]
  ⟨[(60, 3), (92, -1), (179, -1), (194, -1), (212, -1), (217, -1)], 0⟩,
  -- 138 matrix[524] upper · Q9ProfileRows.edge_source(true, 12, 1)
  ⟨[(28, -1), (209, 1)], 0⟩,
  -- 139 matrix[536] lower · Q9ProfileRows.chosen_degree(true, 13) [equality, right ≤ left]
  ⟨[(29, -3), (93, 1), (212, 1), (213, 1), (214, 1), (215, 1)], 0⟩,
  -- 140 matrix[537] lower · Q9ProfileRows.opposite_degree(true, 13) [equality, right ≤ left]
  ⟨[(61, -3), (93, 1), (183, 1), (198, 1), (208, 1), (221, 1)], 0⟩,
  -- 141 matrix[543] upper · Q9ProfileRows.edge_target(true, 13, 1)
  ⟨[(63, -1), (213, 1)], 0⟩,
  -- 142 matrix[554] lower · Q9ProfileRows.chosen_degree(true, 14) [equality, right ≤ left]
  ⟨[(30, -3), (94, 1), (216, 1), (217, 1), (218, 1), (219, 1)], 0⟩,
  -- 143 matrix[555] upper · Q9ProfileRows.opposite_degree(true, 14) [equality, left ≤ right]
  ⟨[(62, 3), (94, -1), (187, -1), (202, -1), (209, -1), (220, -1)], 0⟩,
  -- 144 matrix[572] lower · Q9ProfileRows.chosen_degree(true, 15) [equality, right ≤ left]
  ⟨[(31, -3), (95, 1), (220, 1), (221, 1), (222, 1), (223, 1)], 0⟩,
  -- 145 matrix[573] upper · Q9ProfileRows.opposite_degree(true, 15) [equality, left ≤ right]
  ⟨[(63, 3), (95, -1), (191, -1), (206, -1), (213, -1), (216, -1)], 0⟩,
  -- 146 matrix[590] lower · Q9ProfileRows.direction_sum() [equality, right ≤ left]
  ⟨[(224, -1), (225, -1)], -43⟩,
  -- 147 matrix[591] upper · Q9ProfileRows.total_cap(0)
  ⟨[(0, 1), (16, 1), (32, 1), (48, 1)], 17⟩,
  -- 148 matrix[592] upper · Q9ProfileRows.interior_joint_cap(true, 0)
  ⟨[(0, 2), (16, 2), (32, 1), (48, 1)], 30⟩,
  -- 149 matrix[593] upper · Q9ProfileRows.total_cap(1)
  ⟨[(1, 1), (17, 1), (33, 1), (49, 1)], 17⟩,
  -- 150 matrix[596] upper · Q9ProfileRows.total_cap(2)
  ⟨[(2, 1), (18, 1), (34, 1), (50, 1)], 17⟩,
  -- 151 matrix[600] upper · Q9ProfileRows.mixed_one_hot(3) [equality, left ≤ right]
  ⟨[(226, 1), (227, 1), (228, 1), (229, 1), (230, 1), (231, 1), (232, 1), (233, 1), (234, 1), (235, 1)], 1⟩,
  -- 152 matrix[601] upper · Q9ProfileRows.mixed_chosen(false, 3) [equality, left ≤ right]
  ⟨[(3, 1), (226, -1), (227, -1), (228, -1), (229, -1), (230, -1), (231, -2), (232, -2), (233, -3), (234, -4), (235, -5)], 0⟩,
  -- 153 matrix[602] upper · Q9ProfileRows.mixed_chosen(true, 3) [equality, left ≤ right]
  ⟨[(19, 1), (226, -1), (227, -2), (228, -3), (229, -4), (230, -5), (231, -1), (232, -2), (233, -1), (234, -1), (235, -1)], 0⟩,
  -- 154 matrix[603] upper · Q9ProfileRows.mixed_opposite_cap(3)
  ⟨[(35, 1), (51, 1), (226, -15), (227, -14), (228, -13), (229, -11), (230, -9), (231, -14), (232, -13), (233, -13), (234, -11), (235, -9)], 0⟩,
  -- 155 matrix[604] upper · Q9ProfileRows.total_cap(4)
  ⟨[(4, 1), (20, 1), (36, 1), (52, 1)], 17⟩,
  -- 156 matrix[608] upper · Q9ProfileRows.mixed_one_hot(5) [equality, left ≤ right]
  ⟨[(236, 1), (237, 1), (238, 1), (239, 1), (240, 1), (241, 1), (242, 1), (243, 1), (244, 1), (245, 1)], 1⟩,
  -- 157 matrix[609] upper · Q9ProfileRows.mixed_chosen(false, 5) [equality, left ≤ right]
  ⟨[(5, 1), (236, -1), (237, -1), (238, -1), (239, -1), (240, -1), (241, -2), (242, -2), (243, -3), (244, -4), (245, -5)], 0⟩,
  -- 158 matrix[610] upper · Q9ProfileRows.mixed_chosen(true, 5) [equality, left ≤ right]
  ⟨[(21, 1), (236, -1), (237, -2), (238, -3), (239, -4), (240, -5), (241, -1), (242, -2), (243, -1), (244, -1), (245, -1)], 0⟩,
  -- 159 matrix[611] upper · Q9ProfileRows.mixed_opposite_cap(5)
  ⟨[(37, 1), (53, 1), (236, -15), (237, -14), (238, -13), (239, -11), (240, -9), (241, -14), (242, -13), (243, -13), (244, -11), (245, -9)], 0⟩,
  -- 160 matrix[613] upper · Q9ProfileRows.mixed_one_hot(6) [equality, left ≤ right]
  ⟨[(246, 1), (247, 1), (248, 1), (249, 1), (250, 1), (251, 1), (252, 1), (253, 1), (254, 1), (255, 1)], 1⟩,
  -- 161 matrix[614] upper · Q9ProfileRows.mixed_chosen(false, 6) [equality, left ≤ right]
  ⟨[(6, 1), (246, -1), (247, -1), (248, -1), (249, -1), (250, -1), (251, -2), (252, -2), (253, -3), (254, -4), (255, -5)], 0⟩,
  -- 162 matrix[615] upper · Q9ProfileRows.mixed_chosen(true, 6) [equality, left ≤ right]
  ⟨[(22, 1), (246, -1), (247, -2), (248, -3), (249, -4), (250, -5), (251, -1), (252, -2), (253, -1), (254, -1), (255, -1)], 0⟩,
  -- 163 matrix[616] upper · Q9ProfileRows.mixed_opposite_cap(6)
  ⟨[(38, 1), (54, 1), (246, -15), (247, -14), (248, -13), (249, -11), (250, -9), (251, -14), (252, -13), (253, -13), (254, -11), (255, -9)], 0⟩,
  -- 164 matrix[617] upper · Q9ProfileRows.total_cap(7)
  ⟨[(7, 1), (23, 1), (39, 1), (55, 1)], 17⟩,
  -- 165 matrix[620] upper · Q9ProfileRows.total_cap(8)
  ⟨[(8, 1), (24, 1), (40, 1), (56, 1)], 17⟩,
  -- 166 matrix[621] upper · Q9ProfileRows.exposed_joint_cap(true, 8)
  ⟨[(8, 2), (24, 2), (40, 1), (56, 1)], 29⟩,
  -- 167 matrix[624] upper · Q9ProfileRows.mixed_one_hot(9) [equality, left ≤ right]
  ⟨[(256, 1), (257, 1), (258, 1), (259, 1), (260, 1), (261, 1), (262, 1), (263, 1), (264, 1), (265, 1)], 1⟩,
  -- 168 matrix[625] upper · Q9ProfileRows.mixed_chosen(false, 9) [equality, left ≤ right]
  ⟨[(9, 1), (256, -1), (257, -1), (258, -1), (259, -1), (260, -1), (261, -2), (262, -2), (263, -3), (264, -4), (265, -5)], 0⟩,
  -- 169 matrix[626] upper · Q9ProfileRows.mixed_chosen(true, 9) [equality, left ≤ right]
  ⟨[(25, 1), (256, -1), (257, -2), (258, -3), (259, -4), (260, -5), (261, -1), (262, -2), (263, -1), (264, -1), (265, -1)], 0⟩,
  -- 170 matrix[627] upper · Q9ProfileRows.mixed_opposite_cap(9)
  ⟨[(41, 1), (57, 1), (256, -15), (257, -14), (258, -13), (259, -11), (260, -9), (261, -14), (262, -13), (263, -13), (264, -11), (265, -9)], 0⟩,
  -- 171 matrix[629] upper · Q9ProfileRows.mixed_one_hot(10) [equality, left ≤ right]
  ⟨[(266, 1), (267, 1), (268, 1), (269, 1), (270, 1), (271, 1), (272, 1), (273, 1), (274, 1), (275, 1)], 1⟩,
  -- 172 matrix[630] upper · Q9ProfileRows.mixed_chosen(false, 10) [equality, left ≤ right]
  ⟨[(10, 1), (266, -1), (267, -1), (268, -1), (269, -1), (270, -1), (271, -2), (272, -2), (273, -3), (274, -4), (275, -5)], 0⟩,
  -- 173 matrix[631] upper · Q9ProfileRows.mixed_chosen(true, 10) [equality, left ≤ right]
  ⟨[(26, 1), (266, -1), (267, -2), (268, -3), (269, -4), (270, -5), (271, -1), (272, -2), (273, -1), (274, -1), (275, -1)], 0⟩,
  -- 174 matrix[632] upper · Q9ProfileRows.mixed_opposite_cap(10)
  ⟨[(42, 1), (58, 1), (266, -15), (267, -14), (268, -13), (269, -11), (270, -9), (271, -14), (272, -13), (273, -13), (274, -11), (275, -9)], 0⟩,
  -- 175 matrix[633] upper · Q9ProfileRows.total_cap(11)
  ⟨[(11, 1), (27, 1), (43, 1), (59, 1)], 17⟩,
  -- 176 matrix[637] upper · Q9ProfileRows.mixed_one_hot(12) [equality, left ≤ right]
  ⟨[(276, 1), (277, 1), (278, 1), (279, 1), (280, 1), (281, 1), (282, 1), (283, 1), (284, 1), (285, 1)], 1⟩,
  -- 177 matrix[638] upper · Q9ProfileRows.mixed_chosen(false, 12) [equality, left ≤ right]
  ⟨[(12, 1), (276, -1), (277, -1), (278, -1), (279, -1), (280, -1), (281, -2), (282, -2), (283, -3), (284, -4), (285, -5)], 0⟩,
  -- 178 matrix[639] upper · Q9ProfileRows.mixed_chosen(true, 12) [equality, left ≤ right]
  ⟨[(28, 1), (276, -1), (277, -2), (278, -3), (279, -4), (280, -5), (281, -1), (282, -2), (283, -1), (284, -1), (285, -1)], 0⟩,
  -- 179 matrix[640] upper · Q9ProfileRows.mixed_opposite_cap(12)
  ⟨[(44, 1), (60, 1), (276, -15), (277, -14), (278, -13), (279, -11), (280, -9), (281, -14), (282, -13), (283, -13), (284, -11), (285, -9)], 0⟩,
  -- 180 matrix[641] upper · Q9ProfileRows.total_cap(13)
  ⟨[(13, 1), (29, 1), (45, 1), (61, 1)], 17⟩,
  -- 181 matrix[645] upper · Q9ProfileRows.mixed_one_hot(14) [equality, left ≤ right]
  ⟨[(286, 1), (287, 1), (288, 1), (289, 1), (290, 1), (291, 1), (292, 1), (293, 1), (294, 1), (295, 1)], 1⟩,
  -- 182 matrix[646] upper · Q9ProfileRows.mixed_chosen(false, 14) [equality, left ≤ right]
  ⟨[(14, 1), (286, -1), (287, -1), (288, -1), (289, -1), (290, -1), (291, -2), (292, -2), (293, -3), (294, -4), (295, -5)], 0⟩,
  -- 183 matrix[647] upper · Q9ProfileRows.mixed_chosen(true, 14) [equality, left ≤ right]
  ⟨[(30, 1), (286, -1), (287, -2), (288, -3), (289, -4), (290, -5), (291, -1), (292, -2), (293, -1), (294, -1), (295, -1)], 0⟩,
  -- 184 matrix[648] upper · Q9ProfileRows.mixed_opposite_cap(14)
  ⟨[(46, 1), (62, 1), (286, -15), (287, -14), (288, -13), (289, -11), (290, -9), (291, -14), (292, -13), (293, -13), (294, -11), (295, -9)], 0⟩,
  -- 185 matrix[650] upper · Q9ProfileRows.mixed_one_hot(15) [equality, left ≤ right]
  ⟨[(296, 1), (297, 1), (298, 1), (299, 1), (300, 1), (301, 1), (302, 1), (303, 1), (304, 1), (305, 1)], 1⟩,
  -- 186 matrix[651] upper · Q9ProfileRows.mixed_chosen(false, 15) [equality, left ≤ right]
  ⟨[(15, 1), (296, -1), (297, -1), (298, -1), (299, -1), (300, -1), (301, -2), (302, -2), (303, -3), (304, -4), (305, -5)], 0⟩,
  -- 187 matrix[652] upper · Q9ProfileRows.mixed_chosen(true, 15) [equality, left ≤ right]
  ⟨[(31, 1), (296, -1), (297, -2), (298, -3), (299, -4), (300, -5), (301, -1), (302, -2), (303, -1), (304, -1), (305, -1)], 0⟩,
  -- 188 matrix[653] upper · Q9ProfileRows.mixed_opposite_cap(15)
  ⟨[(47, 1), (63, 1), (296, -15), (297, -14), (298, -13), (299, -11), (300, -9), (301, -14), (302, -13), (303, -13), (304, -11), (305, -9)], 0⟩,
  -- 189 matrix[656] upper · Q9ProfileRows.exposure_link(false, 7, 0)
  ⟨[(250, 1), (306, -1)], 0⟩,
  -- 190 matrix[657] upper · Q9ProfileRows.exposure_link(false, 7, 3)
  ⟨[(300, 1), (306, -1)], 0⟩,
  -- 191 matrix[658] upper · Q9ProfileRows.exposure_cap(false, 7)
  ⟨[(7, 1), (306, 6)], 14⟩,
  -- 192 matrix[661] upper · Q9ProfileRows.exposure_link(true, 1, 2)
  ⟨[(245, 1), (307, -1)], 0⟩,
  -- 193 matrix[662] upper · Q9ProfileRows.exposure_cap(true, 1)
  ⟨[(17, 1), (307, 6)], 14⟩,
  -- 194 matrix[664] upper · Q9ProfileRows.exposure_link(true, 2, 0)
  ⟨[(235, 1), (308, -1)], 0⟩,
  -- 195 matrix[665] upper · Q9ProfileRows.exposure_link(true, 2, 2)
  ⟨[(255, 1), (308, -1)], 0⟩,
  -- 196 matrix[666] upper · Q9ProfileRows.exposure_cap(true, 2)
  ⟨[(18, 1), (308, 6)], 14⟩,
  -- 197 matrix[667] upper · Q9ProfileRows.exposure_link(true, 4, 3)
  ⟨[(285, 1), (309, -1)], 0⟩,
  -- 198 matrix[668] upper · Q9ProfileRows.exposure_link(true, 4, 0)
  ⟨[(245, 1), (309, -1)], 0⟩,
  -- 199 matrix[670] upper · Q9ProfileRows.exposure_cap(true, 4)
  ⟨[(20, 1), (309, 6)], 14⟩,
  -- 200 matrix[677] upper · Q9ProfileRows.exposure_link(true, 11, 3)
  ⟨[(235, 1), (311, -1)], 0⟩,
  -- 201 matrix[678] upper · Q9ProfileRows.exposure_link(true, 11, 2)
  ⟨[(305, 1), (311, -1)], 0⟩,
  -- 202 matrix[679] upper · Q9ProfileRows.exposure_cap(true, 11)
  ⟨[(27, 1), (311, 6)], 14⟩,
  -- 203 matrix[681] upper · Q9ProfileRows.exposure_link(true, 13, 0)
  ⟨[(285, 1), (312, -1)], 0⟩,
  -- 204 matrix[682] upper · Q9ProfileRows.exposure_link(true, 13, 3)
  ⟨[(245, 1), (312, -1)], 0⟩,
  -- 205 matrix[684] upper · Q9ProfileRows.exposure_cap(true, 13)
  ⟨[(29, 1), (312, 6)], 14⟩,
  -- 206 matrix[697] upper · Q9ProfileRows.midpoint_caps.2(7, 2, 3, 2, 0)
  ⟨[(2, 2), (3, 2), (7, 2), (18, 2), (19, 2), (23, 2), (34, 1), (35, 1), (39, 1), (50, 1), (51, 1), (55, 1)], 76⟩,
  -- 207 matrix[699] upper · Q9ProfileRows.midpoint_caps.2(7, 4, 5, 1, 0)
  ⟨[(4, 2), (5, 2), (7, 2), (20, 2), (21, 2), (23, 2), (36, 1), (37, 1), (39, 1), (52, 1), (53, 1), (55, 1)], 76⟩,
  -- 208 matrix[702] upper · Q9ProfileRows.midpoint_caps.2(7, 11, 15, 3, 2)
  ⟨[(7, 2), (11, 2), (15, 2), (23, 2), (27, 2), (31, 2), (39, 1), (43, 1), (47, 1), (55, 1), (59, 1), (63, 1)], 76⟩,
  -- 209 matrix[703] upper · Q9ProfileRows.midpoint_caps.2(7, 13, 5, 1, 3)
  ⟨[(5, 2), (7, 2), (13, 2), (21, 2), (23, 2), (29, 2), (37, 1), (39, 1), (45, 1), (53, 1), (55, 1), (61, 1)], 76⟩,
  -- 210 matrix[704] upper · Q9ProfileRows.midpoint_caps.2(7, 13, 15, 3, 1)
  ⟨[(7, 2), (13, 2), (15, 2), (23, 2), (29, 2), (31, 2), (39, 1), (45, 1), (47, 1), (55, 1), (61, 1), (63, 1)], 76⟩,
  -- 211 matrix[791] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 7, 0)
  ⟨[(7, 1), (54, 1)], 16⟩,
  -- 212 matrix[794] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 7, 1)
  ⟨[(7, 1), (53, 1)], 16⟩,
  -- 213 matrix[797] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 7, 2)
  ⟨[(7, 1), (51, 1)], 16⟩,
  -- 214 matrix[800] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 7, 3)
  ⟨[(7, 1), (63, 1)], 16⟩,
  -- 215 matrix[897] upper · Q9ProfileRows.mixed_free_selector(false, 3)
  ⟨[(3, -3), (67, 1), (235, 3)], 0⟩,
  -- 216 matrix[898] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 3)
  ⟨[(51, 1), (226, -9), (227, -9), (228, -9), (229, -9), (230, -9), (231, -8), (232, -8), (233, -7), (234, -3), (235, -3)], 0⟩,
  -- 217 matrix[901] upper · Q9ProfileRows.mixed_free_selector(false, 5)
  ⟨[(5, -3), (69, 1), (245, 3)], 0⟩,
  -- 218 matrix[902] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 5)
  ⟨[(53, 1), (236, -9), (237, -9), (238, -9), (239, -9), (240, -9), (241, -8), (242, -8), (243, -7), (244, -3), (245, -3)], 0⟩,
  -- 219 matrix[906] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 6)
  ⟨[(54, 1), (246, -9), (247, -9), (248, -9), (249, -9), (250, -9), (251, -8), (252, -8), (253, -7), (254, -3), (255, -3)], 0⟩,
  -- 220 matrix[910] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 9)
  ⟨[(57, 1), (256, -9), (257, -9), (258, -9), (259, -9), (260, -9), (261, -8), (262, -8), (263, -7), (264, -3), (265, -3)], 0⟩,
  -- 221 matrix[914] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 10)
  ⟨[(58, 1), (266, -9), (267, -9), (268, -9), (269, -9), (270, -9), (271, -8), (272, -8), (273, -7), (274, -3), (275, -3)], 0⟩,
  -- 222 matrix[918] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 12)
  ⟨[(60, 1), (276, -9), (277, -9), (278, -9), (279, -9), (280, -9), (281, -8), (282, -8), (283, -7), (284, -3), (285, -3)], 0⟩,
  -- 223 matrix[922] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 14)
  ⟨[(62, 1), (286, -9), (287, -9), (288, -9), (289, -9), (290, -9), (291, -8), (292, -8), (293, -7), (294, -3), (295, -3)], 0⟩,
  -- 224 matrix[924] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 14)
  ⟨[(46, 2), (78, -1), (295, 32)], 32⟩,
  -- 225 matrix[926] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 15)
  ⟨[(63, 1), (296, -9), (297, -9), (298, -9), (299, -9), (300, -9), (301, -8), (302, -8), (303, -7), (304, -3), (305, -3)], 0⟩,
  -- 226 matrix[985] upper · Q9ProfileRows.edge_overlap(true, 4, 2)
  ⟨[(20, 1), (48, 1), (178, -1)], 16⟩,
  -- 227 matrix[1063] upper · Q9ProfileRows.edge_overlap(true, 11, 0)
  ⟨[(27, 1), (58, 1), (204, -1)], 16⟩,
  -- 228 matrix[1066] upper · Q9ProfileRows.edge_overlap(true, 11, 1)
  ⟨[(27, 1), (57, 1), (205, -1)], 16⟩,
  -- 229 matrix[1093] upper · Q9ProfileRows.edge_overlap(true, 13, 2)
  ⟨[(29, 1), (57, 1), (214, -1)], 16⟩,
  -- 230 matrix[1135] upper · Q9ProfileRows.mixed_free_selector(true, 9)
  ⟨[(25, -3), (89, 1), (260, 3)], 0⟩,
  -- 231 matrix[1142] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 10)
  ⟨[(58, 2), (90, -1), (270, 32)], 32⟩,
  -- 232 matrix[1143] upper · Q9ProfileRows.mixed_free_selector(true, 12)
  ⟨[(28, -3), (92, 1), (280, 3)], 0⟩,
  -- 233 matrix[1146] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 12)
  ⟨[(60, 2), (92, -1), (280, 32)], 32⟩,
  -- 234 matrix[1147] upper · Q9ProfileRows.mixed_free_selector(true, 14)
  ⟨[(30, -3), (94, 1), (290, 3)], 0⟩,
  -- 235 root lower column 32 · Q9ProfileRows.eval_nonneg for .opposite false 0
  ⟨[(32, -1)], 0⟩,
  -- 236 root lower column 33 · Q9ProfileRows.eval_nonneg for .opposite false 1
  ⟨[(33, -1)], 0⟩,
  -- 237 root lower column 34 · Q9ProfileRows.eval_nonneg for .opposite false 2
  ⟨[(34, -1)], 0⟩,
  -- 238 root lower column 36 · Q9ProfileRows.eval_nonneg for .opposite false 4
  ⟨[(36, -1)], 0⟩,
  -- 239 root lower column 40 · Q9ProfileRows.eval_nonneg for .opposite false 8
  ⟨[(40, -1)], 0⟩,
  -- 240 root lower column 43 · Q9ProfileRows.eval_nonneg for .opposite false 11
  ⟨[(43, -1)], 0⟩,
  -- 241 root lower column 45 · Q9ProfileRows.eval_nonneg for .opposite false 13
  ⟨[(45, -1)], 0⟩,
  -- 242 root lower column 55 · Q9ProfileRows.eval_nonneg for .opposite true 7
  ⟨[(55, -1)], 0⟩,
  -- 243 root lower column 65 · Q9ProfileRows.eval_nonneg for .free false 1
  ⟨[(65, -1)], 0⟩,
  -- 244 root lower column 66 · Q9ProfileRows.eval_nonneg for .free false 2
  ⟨[(66, -1)], 0⟩,
  -- 245 root lower column 68 · Q9ProfileRows.eval_nonneg for .free false 4
  ⟨[(68, -1)], 0⟩,
  -- 246 root lower column 72 · Q9ProfileRows.eval_nonneg for .free false 8
  ⟨[(72, -1)], 0⟩,
  -- 247 root lower column 75 · Q9ProfileRows.eval_nonneg for .free false 11
  ⟨[(75, -1)], 0⟩,
  -- 248 root lower column 77 · Q9ProfileRows.eval_nonneg for .free false 13
  ⟨[(77, -1)], 0⟩,
  -- 249 root lower column 78 · Q9ProfileRows.eval_nonneg for .free false 14
  ⟨[(78, -1)], 0⟩,
  -- 250 root lower column 100 · Q9ProfileRows.eval_nonneg for .edge false 1 0
  ⟨[(100, -1)], 0⟩,
  -- 251 root lower column 108 · Q9ProfileRows.eval_nonneg for .edge false 3 0
  ⟨[(108, -1)], 0⟩,
  -- 252 root lower column 109 · Q9ProfileRows.eval_nonneg for .edge false 3 1
  ⟨[(109, -1)], 0⟩,
  -- 253 root lower column 111 · Q9ProfileRows.eval_nonneg for .edge false 3 3
  ⟨[(111, -1)], 0⟩,
  -- 254 root lower column 116 · Q9ProfileRows.eval_nonneg for .edge false 5 0
  ⟨[(116, -1)], 0⟩,
  -- 255 root lower column 119 · Q9ProfileRows.eval_nonneg for .edge false 5 3
  ⟨[(119, -1)], 0⟩,
  -- 256 root lower column 131 · Q9ProfileRows.eval_nonneg for .edge false 8 3
  ⟨[(131, -1)], 0⟩,
  -- 257 root lower column 132 · Q9ProfileRows.eval_nonneg for .edge false 9 0
  ⟨[(132, -1)], 0⟩,
  -- 258 root lower column 133 · Q9ProfileRows.eval_nonneg for .edge false 9 1
  ⟨[(133, -1)], 0⟩,
  -- 259 root lower column 135 · Q9ProfileRows.eval_nonneg for .edge false 9 3
  ⟨[(135, -1)], 0⟩,
  -- 260 root lower column 136 · Q9ProfileRows.eval_nonneg for .edge false 10 0
  ⟨[(136, -1)], 0⟩,
  -- 261 root lower column 137 · Q9ProfileRows.eval_nonneg for .edge false 10 1
  ⟨[(137, -1)], 0⟩,
  -- 262 root lower column 139 · Q9ProfileRows.eval_nonneg for .edge false 10 3
  ⟨[(139, -1)], 0⟩,
  -- 263 root lower column 144 · Q9ProfileRows.eval_nonneg for .edge false 12 0
  ⟨[(144, -1)], 0⟩,
  -- 264 root lower column 146 · Q9ProfileRows.eval_nonneg for .edge false 12 2
  ⟨[(146, -1)], 0⟩,
  -- 265 root lower column 147 · Q9ProfileRows.eval_nonneg for .edge false 12 3
  ⟨[(147, -1)], 0⟩,
  -- 266 root lower column 164 · Q9ProfileRows.eval_nonneg for .edge true 1 0
  ⟨[(164, -1)], 0⟩,
  -- 267 root lower column 169 · Q9ProfileRows.eval_nonneg for .edge true 2 1
  ⟨[(169, -1)], 0⟩,
  -- 268 root lower column 172 · Q9ProfileRows.eval_nonneg for .edge true 3 0
  ⟨[(172, -1)], 0⟩,
  -- 269 root lower column 173 · Q9ProfileRows.eval_nonneg for .edge true 3 1
  ⟨[(173, -1)], 0⟩,
  -- 270 root lower column 175 · Q9ProfileRows.eval_nonneg for .edge true 3 3
  ⟨[(175, -1)], 0⟩,
  -- 271 root lower column 178 · Q9ProfileRows.eval_nonneg for .edge true 4 2
  ⟨[(178, -1)], 0⟩,
  -- 272 root lower column 180 · Q9ProfileRows.eval_nonneg for .edge true 5 0
  ⟨[(180, -1)], 0⟩,
  -- 273 root lower column 182 · Q9ProfileRows.eval_nonneg for .edge true 5 2
  ⟨[(182, -1)], 0⟩,
  -- 274 root lower column 183 · Q9ProfileRows.eval_nonneg for .edge true 5 3
  ⟨[(183, -1)], 0⟩,
  -- 275 root lower column 184 · Q9ProfileRows.eval_nonneg for .edge true 6 0
  ⟨[(184, -1)], 0⟩,
  -- 276 root lower column 185 · Q9ProfileRows.eval_nonneg for .edge true 6 1
  ⟨[(185, -1)], 0⟩,
  -- 277 root lower column 186 · Q9ProfileRows.eval_nonneg for .edge true 6 2
  ⟨[(186, -1)], 0⟩,
  -- 278 root lower column 188 · Q9ProfileRows.eval_nonneg for .edge true 7 0
  ⟨[(188, -1)], 0⟩,
  -- 279 root lower column 189 · Q9ProfileRows.eval_nonneg for .edge true 7 1
  ⟨[(189, -1)], 0⟩,
  -- 280 root lower column 190 · Q9ProfileRows.eval_nonneg for .edge true 7 2
  ⟨[(190, -1)], 0⟩,
  -- 281 root lower column 191 · Q9ProfileRows.eval_nonneg for .edge true 7 3
  ⟨[(191, -1)], 0⟩,
  -- 282 root lower column 195 · Q9ProfileRows.eval_nonneg for .edge true 8 3
  ⟨[(195, -1)], 0⟩,
  -- 283 root lower column 196 · Q9ProfileRows.eval_nonneg for .edge true 9 0
  ⟨[(196, -1)], 0⟩,
  -- 284 root lower column 200 · Q9ProfileRows.eval_nonneg for .edge true 10 0
  ⟨[(200, -1)], 0⟩,
  -- 285 root lower column 201 · Q9ProfileRows.eval_nonneg for .edge true 10 1
  ⟨[(201, -1)], 0⟩,
  -- 286 root lower column 203 · Q9ProfileRows.eval_nonneg for .edge true 10 3
  ⟨[(203, -1)], 0⟩,
  -- 287 root lower column 208 · Q9ProfileRows.eval_nonneg for .edge true 12 0
  ⟨[(208, -1)], 0⟩,
  -- 288 root lower column 210 · Q9ProfileRows.eval_nonneg for .edge true 12 2
  ⟨[(210, -1)], 0⟩,
  -- 289 root lower column 211 · Q9ProfileRows.eval_nonneg for .edge true 12 3
  ⟨[(211, -1)], 0⟩,
  -- 290 root lower column 214 · Q9ProfileRows.eval_nonneg for .edge true 13 2
  ⟨[(214, -1)], 0⟩,
  -- 291 root lower column 217 · Q9ProfileRows.eval_nonneg for .edge true 14 1
  ⟨[(217, -1)], 0⟩,
  -- 292 root lower column 218 · Q9ProfileRows.eval_nonneg for .edge true 14 2
  ⟨[(218, -1)], 0⟩,
  -- 293 root lower column 221 · Q9ProfileRows.eval_nonneg for .edge true 15 1
  ⟨[(221, -1)], 0⟩,
  -- 294 root lower column 222 · Q9ProfileRows.eval_nonneg for .edge true 15 2
  ⟨[(222, -1)], 0⟩,
  -- 295 root lower column 223 · Q9ProfileRows.eval_nonneg for .edge true 15 3
  ⟨[(223, -1)], 0⟩,
  -- 296 root lower column 224 · Q9ProfileRows.direction_lower for .direction false
  ⟨[(224, -1)], -11⟩,
  -- 297 root lower column 226 · Q9ProfileRows.eval_nonneg for .mix 3 1 1
  ⟨[(226, -1)], 0⟩,
  -- 298 root lower column 227 · Q9ProfileRows.eval_nonneg for .mix 3 1 2
  ⟨[(227, -1)], 0⟩,
  -- 299 root lower column 228 · Q9ProfileRows.eval_nonneg for .mix 3 1 3
  ⟨[(228, -1)], 0⟩,
  -- 300 root lower column 229 · Q9ProfileRows.eval_nonneg for .mix 3 1 4
  ⟨[(229, -1)], 0⟩,
  -- 301 root lower column 231 · Q9ProfileRows.eval_nonneg for .mix 3 2 1
  ⟨[(231, -1)], 0⟩,
  -- 302 root lower column 232 · Q9ProfileRows.eval_nonneg for .mix 3 2 2
  ⟨[(232, -1)], 0⟩,
  -- 303 root lower column 234 · Q9ProfileRows.eval_nonneg for .mix 3 4 1
  ⟨[(234, -1)], 0⟩,
  -- 304 root lower column 236 · Q9ProfileRows.eval_nonneg for .mix 5 1 1
  ⟨[(236, -1)], 0⟩,
  -- 305 root lower column 237 · Q9ProfileRows.eval_nonneg for .mix 5 1 2
  ⟨[(237, -1)], 0⟩,
  -- 306 root lower column 238 · Q9ProfileRows.eval_nonneg for .mix 5 1 3
  ⟨[(238, -1)], 0⟩,
  -- 307 root lower column 239 · Q9ProfileRows.eval_nonneg for .mix 5 1 4
  ⟨[(239, -1)], 0⟩,
  -- 308 root lower column 241 · Q9ProfileRows.eval_nonneg for .mix 5 2 1
  ⟨[(241, -1)], 0⟩,
  -- 309 root lower column 242 · Q9ProfileRows.eval_nonneg for .mix 5 2 2
  ⟨[(242, -1)], 0⟩,
  -- 310 root lower column 243 · Q9ProfileRows.eval_nonneg for .mix 5 3 1
  ⟨[(243, -1)], 0⟩,
  -- 311 root lower column 244 · Q9ProfileRows.eval_nonneg for .mix 5 4 1
  ⟨[(244, -1)], 0⟩,
  -- 312 root lower column 246 · Q9ProfileRows.eval_nonneg for .mix 6 1 1
  ⟨[(246, -1)], 0⟩,
  -- 313 root lower column 247 · Q9ProfileRows.eval_nonneg for .mix 6 1 2
  ⟨[(247, -1)], 0⟩,
  -- 314 root lower column 248 · Q9ProfileRows.eval_nonneg for .mix 6 1 3
  ⟨[(248, -1)], 0⟩,
  -- 315 root lower column 249 · Q9ProfileRows.eval_nonneg for .mix 6 1 4
  ⟨[(249, -1)], 0⟩,
  -- 316 root lower column 251 · Q9ProfileRows.eval_nonneg for .mix 6 2 1
  ⟨[(251, -1)], 0⟩,
  -- 317 root lower column 252 · Q9ProfileRows.eval_nonneg for .mix 6 2 2
  ⟨[(252, -1)], 0⟩,
  -- 318 root lower column 253 · Q9ProfileRows.eval_nonneg for .mix 6 3 1
  ⟨[(253, -1)], 0⟩,
  -- 319 root lower column 254 · Q9ProfileRows.eval_nonneg for .mix 6 4 1
  ⟨[(254, -1)], 0⟩,
  -- 320 root lower column 256 · Q9ProfileRows.eval_nonneg for .mix 9 1 1
  ⟨[(256, -1)], 0⟩,
  -- 321 root lower column 257 · Q9ProfileRows.eval_nonneg for .mix 9 1 2
  ⟨[(257, -1)], 0⟩,
  -- 322 root lower column 258 · Q9ProfileRows.eval_nonneg for .mix 9 1 3
  ⟨[(258, -1)], 0⟩,
  -- 323 root lower column 259 · Q9ProfileRows.eval_nonneg for .mix 9 1 4
  ⟨[(259, -1)], 0⟩,
  -- 324 root lower column 261 · Q9ProfileRows.eval_nonneg for .mix 9 2 1
  ⟨[(261, -1)], 0⟩,
  -- 325 root lower column 262 · Q9ProfileRows.eval_nonneg for .mix 9 2 2
  ⟨[(262, -1)], 0⟩,
  -- 326 root lower column 264 · Q9ProfileRows.eval_nonneg for .mix 9 4 1
  ⟨[(264, -1)], 0⟩,
  -- 327 root lower column 265 · Q9ProfileRows.eval_nonneg for .mix 9 5 1
  ⟨[(265, -1)], 0⟩,
  -- 328 root lower column 266 · Q9ProfileRows.eval_nonneg for .mix 10 1 1
  ⟨[(266, -1)], 0⟩,
  -- 329 root lower column 267 · Q9ProfileRows.eval_nonneg for .mix 10 1 2
  ⟨[(267, -1)], 0⟩,
  -- 330 root lower column 268 · Q9ProfileRows.eval_nonneg for .mix 10 1 3
  ⟨[(268, -1)], 0⟩,
  -- 331 root lower column 269 · Q9ProfileRows.eval_nonneg for .mix 10 1 4
  ⟨[(269, -1)], 0⟩,
  -- 332 root lower column 271 · Q9ProfileRows.eval_nonneg for .mix 10 2 1
  ⟨[(271, -1)], 0⟩,
  -- 333 root lower column 272 · Q9ProfileRows.eval_nonneg for .mix 10 2 2
  ⟨[(272, -1)], 0⟩,
  -- 334 root lower column 274 · Q9ProfileRows.eval_nonneg for .mix 10 4 1
  ⟨[(274, -1)], 0⟩,
  -- 335 root lower column 275 · Q9ProfileRows.eval_nonneg for .mix 10 5 1
  ⟨[(275, -1)], 0⟩,
  -- 336 root lower column 276 · Q9ProfileRows.eval_nonneg for .mix 12 1 1
  ⟨[(276, -1)], 0⟩,
  -- 337 root lower column 277 · Q9ProfileRows.eval_nonneg for .mix 12 1 2
  ⟨[(277, -1)], 0⟩,
  -- 338 root lower column 278 · Q9ProfileRows.eval_nonneg for .mix 12 1 3
  ⟨[(278, -1)], 0⟩,
  -- 339 root lower column 279 · Q9ProfileRows.eval_nonneg for .mix 12 1 4
  ⟨[(279, -1)], 0⟩,
  -- 340 root lower column 281 · Q9ProfileRows.eval_nonneg for .mix 12 2 1
  ⟨[(281, -1)], 0⟩,
  -- 341 root lower column 282 · Q9ProfileRows.eval_nonneg for .mix 12 2 2
  ⟨[(282, -1)], 0⟩,
  -- 342 root lower column 283 · Q9ProfileRows.eval_nonneg for .mix 12 3 1
  ⟨[(283, -1)], 0⟩,
  -- 343 root lower column 284 · Q9ProfileRows.eval_nonneg for .mix 12 4 1
  ⟨[(284, -1)], 0⟩,
  -- 344 root lower column 286 · Q9ProfileRows.eval_nonneg for .mix 14 1 1
  ⟨[(286, -1)], 0⟩,
  -- 345 root lower column 287 · Q9ProfileRows.eval_nonneg for .mix 14 1 2
  ⟨[(287, -1)], 0⟩,
  -- 346 root lower column 288 · Q9ProfileRows.eval_nonneg for .mix 14 1 3
  ⟨[(288, -1)], 0⟩,
  -- 347 root lower column 289 · Q9ProfileRows.eval_nonneg for .mix 14 1 4
  ⟨[(289, -1)], 0⟩,
  -- 348 root lower column 291 · Q9ProfileRows.eval_nonneg for .mix 14 2 1
  ⟨[(291, -1)], 0⟩,
  -- 349 root lower column 292 · Q9ProfileRows.eval_nonneg for .mix 14 2 2
  ⟨[(292, -1)], 0⟩,
  -- 350 root lower column 293 · Q9ProfileRows.eval_nonneg for .mix 14 3 1
  ⟨[(293, -1)], 0⟩,
  -- 351 root lower column 294 · Q9ProfileRows.eval_nonneg for .mix 14 4 1
  ⟨[(294, -1)], 0⟩,
  -- 352 root lower column 296 · Q9ProfileRows.eval_nonneg for .mix 15 1 1
  ⟨[(296, -1)], 0⟩,
  -- 353 root lower column 297 · Q9ProfileRows.eval_nonneg for .mix 15 1 2
  ⟨[(297, -1)], 0⟩,
  -- 354 root lower column 298 · Q9ProfileRows.eval_nonneg for .mix 15 1 3
  ⟨[(298, -1)], 0⟩,
  -- 355 root lower column 299 · Q9ProfileRows.eval_nonneg for .mix 15 1 4
  ⟨[(299, -1)], 0⟩,
  -- 356 root lower column 301 · Q9ProfileRows.eval_nonneg for .mix 15 2 1
  ⟨[(301, -1)], 0⟩,
  -- 357 root lower column 302 · Q9ProfileRows.eval_nonneg for .mix 15 2 2
  ⟨[(302, -1)], 0⟩,
  -- 358 root lower column 303 · Q9ProfileRows.eval_nonneg for .mix 15 3 1
  ⟨[(303, -1)], 0⟩,
  -- 359 root lower column 304 · Q9ProfileRows.eval_nonneg for .mix 15 4 1
  ⟨[(304, -1)], 0⟩,
  -- 360 root upper column 0 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 0
  ⟨[(0, 1)], 0⟩,
  -- 361 root upper column 1 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 1
  ⟨[(1, 1)], 0⟩,
  -- 362 root upper column 2 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 2
  ⟨[(2, 1)], 0⟩,
  -- 363 root upper column 4 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 4
  ⟨[(4, 1)], 0⟩,
  -- 364 root upper column 8 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 8
  ⟨[(8, 1)], 0⟩,
  -- 365 root upper column 11 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 11
  ⟨[(11, 1)], 0⟩,
  -- 366 root upper column 13 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 13
  ⟨[(13, 1)], 0⟩,
  -- 367 root upper column 23 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 7
  ⟨[(23, 1)], 0⟩
]

private def node3 : Refutation 313 :=
  (.combination [
    (0, 53050692), (2, 41407428), (3, 8398224), (5, 1305996), (6, 7608828), (7, 5149282),
    (8, 1305996), (9, 1305996), (10, 1305996), (11, 1343798), (12, 9030370), (14, 7246046),
    (15, 2611992), (16, 1268194), (17, 13290014), (18, 15016678), (20, 2727538), (21, 115546),
    (22, 4259644), (23, 3575294), (25, 242463), (26, 1421542), (27, 5681186), (28, 4919092),
    (29, 3843286), (32, 790768), (33, 7330106), (34, 1343798), (36, 3752498), (37, 3881088),
    (40, 9867396), (43, 2421744), (44, 2421744), (45, 10821340), (46, 7686572), (47, 2408700),
    (49, 3727740), (50, 3727740), (51, 2611992), (52, 21203964), (53, 14558208), (54, 2611992),
    (57, 9272833), (58, 11439070), (60, 1305996), (61, 1305996), (63, 2611992), (64, 9030370),
    (65, 7246046), (66, 1343798), (67, 1664005), (68, 1664005), (69, 5944823), (70, 2166237),
    (71, 2727538), (72, 115546), (73, 242463), (74, 3575294), (75, 4259644), (76, 6289788),
    (78, 6289788), (80, 3843286), (82, 790768), (83, 3752498), (84, 1343798), (86, 7330106),
    (87, 1115748), (88, 1319040), (89, 15014364), (90, 7929035), (91, 2421744), (92, 2421744),
    (93, 2408700), (94, 10821340), (95, 7686572), (96, 25953384), (97, 23797152), (98, 161896),
    (99, 116528), (100, 341602), (101, 440320), (102, 602216), (105, 278424), (106, 440320),
    (107, 161896), (108, 323792), (110, 3190902), (112, 161896), (113, 3190902), (114, 63178),
    (115, 98718), (116, 3190902), (117, 225074), (118, 63178), (119, 3190902), (120, 3532504),
    (121, 3370608), (122, 3694400), (123, 3532504), (126, 278424), (127, 440320), (130, 440320),
    (131, 278424), (133, 161896), (134, 3190902), (135, 161896), (136, 323792), (137, 3190902),
    (138, 225074), (139, 63178), (140, 3190902), (141, 63178), (142, 98718), (143, 3190902),
    (144, 3370608), (145, 3532504), (146, 3532504), (147, 3370608), (148, 149602958), (149, 24632424),
    (151, 25118112), (152, 24768528), (153, 406763466), (154, 58450986), (155, 25953384), (156, 5912874),
    (157, 24093306), (158, 363924282), (159, 71009616), (160, 26628606), (162, 383784408), (163, 36550896),
    (164, 36550896), (165, 18275448), (166, 18377262), (167, 25118112), (169, 377982540), (170, 37489440),
    (171, 25603800), (172, 12316212), (173, 412832670), (174, 48565680), (175, 29144286), (176, 11335244),
    (177, 24768528), (178, 421842894), (179, 60276792), (180, 29819508), (181, 4543224), (182, 22889124),
    (183, 341068488), (184, 38060184), (185, 37036584), (186, 12355344), (187, 358496586), (188, 34142532),
    (189, 34142532), (190, 17071266), (196, 4195008), (198, 699168), (199, 6469416), (201, 1078236),
    (202, 2796672), (204, 466112), (205, 973356), (207, 162226), (212, 1204182), (213, 1791684),
    (214, 5855214), (216, 1791684), (217, 4259644), (218, 18369966), (219, 5986308), (220, 17752404),
    (222, 11399952), (223, 12947596), (224, 19064394), (225, 844296), (228, 971376), (230, 233056),
    (231, 683204), (232, 323792), (236, 323792), (237, 8740918), (238, 5308618), (241, 5551081),
    (245, 1268194), (246, 2611992), (247, 3052518), (249, 2611992), (250, 3052518), (251, 203292),
    (256, 1784324), (257, 1784324), (262, 242463), (264, 242463), (265, 4193024), (266, 1140506),
    (267, 4193024), (268, 323792), (269, 556848), (270, 323792), (271, 556848), (272, 323792),
    (273, 35620), (274, 323792), (275, 1006996), (276, 323792), (278, 3747750), (279, 4197898),
    (280, 323792), (281, 3747750), (282, 4197898), (283, 323792), (284, 323792), (286, 323792),
    (287, 556848), (288, 323792), (289, 323792), (290, 1006996), (291, 323792), (293, 3423958),
    (294, 3874106), (295, 3747750), (296, 4197898), (298, 15184100), (299, 68336292), (300, 48295782),
    (301, 28255272), (302, 14127636), (303, 34168146), (304, 14127636), (305, 26854626), (306, 106514424),
    (307, 79885818), (308, 53257212), (309, 26628606), (310, 53257212), (311, 26628606), (314, 36550896),
    (315, 18275448), (318, 18275448), (322, 27546552), (323, 14258964), (324, 971376), (326, 13773276),
    (327, 485688), (328, 32742792), (329, 19885776), (330, 48565680), (331, 30756638), (332, 12947596),
    (333, 6473798), (334, 24282840), (335, 6473798), (336, 25895192), (338, 92018688), (339, 66742404),
    (340, 41466120), (341, 20733060), (342, 55349514), (343, 30073230), (344, 18680340), (345, 43747572),
    (346, 73042896), (347, 48361656), (348, 23680416), (349, 11354520), (350, 48182352), (351, 23501112),
    (352, 23321808), (353, 13349496), (354, 34142532), (355, 17071266), (358, 17071266), (362, 12857016),
    (363, 44596008), (364, 29323621), (365, 41270382), (366, 37001219), (367, 32898915), (368, 40066200),
    (369, 16250958)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node3_checked : check (⟨[(245, 1)], 0⟩ :: ⟨[(224, 1)], 12⟩ :: rows) node3 = true :=
  by decide +kernel

private def node4 : Refutation 313 :=
  (.combination [
    (0, 37834650), (2, 4996950), (3, 2126565), (4, 20965), (7, 74235), (8, 1260),
    (9, 20965), (11, 20965), (12, 20965), (13, 72975), (15, 22225), (17, 227815),
    (18, 72975), (19, 75495), (22, 227815), (24, 72975), (25, 75495), (26, 52010),
    (27, 227815), (30, 1260), (31, 22225), (35, 75495), (36, 2520), (38, 22225),
    (39, 1260), (41, 96460), (42, 2520), (43, 22225), (44, 1260), (46, 96460),
    (48, 2520), (49, 43190), (50, 22225), (51, 41930), (52, 41930), (53, 345240),
    (54, 44450), (55, 1260), (56, 72975), (57, 72975), (58, 72975), (59, 53270),
    (62, 74235), (67, 53270), (68, 74235), (71, 74235), (75, 154840), (77, 20965),
    (79, 95200), (81, 20965), (85, 148470), (88, 20965), (90, 148470), (91, 20965),
    (95, 95200), (96, 4996950), (97, 2191980), (100, 283990), (101, 285250), (102, 285250),
    (103, 1260), (104, 1260), (105, 283990), (106, 283990), (107, 285250), (108, 285250),
    (109, 1260), (110, 1260), (111, 283990), (112, 283990), (126, 285250), (127, 285250),
    (128, 1260), (129, 1260), (130, 283990), (131, 283990), (132, 283990), (133, 285250),
    (135, 283990), (136, 283990), (148, 21282800), (149, 1954260), (150, 1093470), (151, 3045210),
    (152, 1954260), (153, 27613110), (154, 3430560), (155, 1958040), (156, 694890), (157, 2193240),
    (158, 49642845), (159, 4930275), (160, 4996950), (161, 2172275), (162, 49198800), (163, 4930275),
    (164, 4996950), (165, 2172275), (167, 1954260), (168, 1093470), (169, 49087080), (170, 5156760),
    (171, 4144980), (172, 1903860), (173, 53236890), (174, 5156760), (175, 4144980), (176, 2052330),
    (177, 1944180), (178, 48950481), (179, 4934055), (180, 5052804), (181, 2126565), (182, 2191980),
    (183, 49709520), (184, 4996950), (185, 4996950), (186, 2191980), (187, 26111190), (188, 2734515),
    (189, 2797410), (190, 1071245), (191, 266700), (192, 251580), (193, 86380), (194, 6598620),
    (195, 1099770), (200, 16822260), (201, 2803710), (206, 14028840), (207, 2338140), (208, 1093470),
    (210, 1099770), (213, 20965), (215, 352590), (216, 20965), (217, 154840), (218, 904260),
    (220, 19705), (222, 674520), (223, 991620), (224, 29439), (229, 1260), (231, 466830),
    (233, 1260), (234, 18618), (235, 18618), (237, 845670), (238, 801220), (239, 803740),
    (241, 803740), (242, 822185), (244, 1260), (245, 20965), (246, 20965), (247, 41930),
    (248, 22225), (249, 95200), (250, 41930), (251, 41930), (253, 52010), (254, 52010),
    (255, 50750), (259, 53270), (260, 53270), (261, 52010), (262, 53270), (263, 53270),
    (264, 52010), (268, 1260), (270, 1260), (273, 569240), (275, 567980), (279, 569240),
    (282, 567980), (285, 1260), (287, 1260), (288, 1260), (290, 569240), (292, 101150),
    (294, 569240), (296, 567980), (298, 58415), (299, 3662820), (300, 2399670), (301, 1136520),
    (302, 568260), (303, 1831410), (304, 568260), (305, 1576260), (306, 6954150), (307, 4129475),
    (308, 1304800), (309, 652400), (310, 4215855), (311, 1391180), (312, 1477560), (313, 970655),
    (314, 6687450), (315, 3862775), (316, 1038100), (317, 385700), (318, 3929450), (319, 1104775),
    (320, 1171450), (321, 585725), (322, 5156760), (323, 2915640), (324, 674520), (325, 337260),
    (326, 2578380), (327, 337260), (328, 1349040), (330, 4225620), (331, 2132970), (332, 40320),
    (334, 2112810), (335, 20160), (336, 2914380), (337, 1862280), (338, 6800196), (339, 3873957),
    (340, 947718), (341, 148044), (342, 4022145), (343, 1095906), (344, 1244094), (345, 680925),
    (346, 6835920), (347, 4030950), (348, 1225980), (349, 612990), (350, 4030950), (351, 1225980),
    (352, 1225980), (353, 612990), (354, 4510590), (355, 2784425), (356, 1058260), (357, 403340),
    (358, 2847320), (359, 1121155), (360, 1184050), (361, 592025), (362, 865830), (363, 2328025),
    (364, 1232035), (365, 2802450), (366, 1078455), (367, 1230775), (368, 2953440), (369, 610470)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node4_checked : check (⟨[(245, -1)], -1⟩ :: ⟨[(224, 1)], 12⟩ :: rows) node4 = true :=
  by decide +kernel

private def node2 : Refutation 313 :=
  .split 245 0 node3 node4

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node2_checked : check (⟨[(224, 1)], 12⟩ :: rows) node2 = true :=
  Bool.and_eq_true_iff.mpr ⟨node3_checked, node4_checked⟩

private def node5 : Refutation 313 :=
  (.combination [
    (0, 109782), (1, 327114), (2, 96138), (3, 5022), (5, 15180), (6, 15180),
    (8, 15180), (9, 10158), (10, 15180), (11, 30360), (13, 30360), (14, 15180),
    (16, 47088), (17, 47088), (18, 6509), (19, 5022), (21, 26886), (24, 7866),
    (26, 31908), (27, 15180), (28, 5022), (32, 26886), (35, 7866), (39, 31908),
    (40, 15180), (42, 15180), (43, 10158), (44, 30360), (45, 30360), (46, 7866),
    (48, 20202), (49, 15180), (50, 10044), (51, 67290), (52, 67290), (53, 10044),
    (55, 6509), (56, 28068), (57, 28068), (58, 1487), (61, 6509), (63, 13693),
    (64, 13693), (66, 7866), (67, 12888), (68, 7314), (70, 5022), (72, 7866),
    (73, 16667), (74, 26886), (75, 7866), (77, 12888), (78, 7314), (79, 5022),
    (82, 7866), (84, 16667), (85, 26886), (86, 10158), (87, 7314), (88, 38226),
    (89, 38226), (90, 15180), (91, 10158), (92, 7866), (93, 30360), (94, 30360),
    (95, 217764), (96, 175356), (98, 7068), (99, 7068), (100, 7068), (101, 7068),
    (104, 7068), (105, 7068), (109, 13464), (112, 12474), (115, 13464), (118, 12474),
    (119, 20532), (120, 20532), (121, 19542), (122, 19542), (123, 990), (124, 990),
    (125, 7068), (126, 7068), (129, 7068), (130, 7068), (133, 13464), (136, 13464),
    (139, 13464), (142, 13464), (143, 20532), (144, 20532), (145, 20532), (146, 20532),
    (147, 1165224), (148, 196560), (150, 196560), (151, 141213), (152, 2357793), (153, 339486),
    (154, 149478), (155, 33561), (156, 138525), (157, 1707633), (158, 277566), (159, 87558),
    (160, 2601), (161, 2952432), (162, 289440), (163, 279360), (164, 136656), (165, 16848),
    (166, 196560), (168, 2828967), (169, 331575), (170, 196560), (171, 76611), (172, 3085056),
    (173, 350712), (174, 231228), (175, 95700), (176, 149772), (177, 3085056), (178, 350712),
    (179, 231228), (180, 95700), (181, 147084), (182, 2717280), (183, 296640), (184, 279360),
    (185, 113760), (186, 2415168), (187, 238272), (188, 228192), (189, 111072), (195, 33462),
    (196, 16128), (197, 8265), (199, 33462), (200, 5577), (202, 16128), (203, 2688),
    (207, 34143), (208, 36831), (209, 25584), (210, 28272), (216, 26886), (217, 107652),
    (218, 26886), (219, 107652), (220, 4032), (221, 91677), (222, 79656), (223, 79656),
    (225, 2160), (226, 4032), (229, 14136), (230, 14136), (236, 69948), (237, 54882),
    (238, 18498), (239, 18498), (240, 70614), (241, 35165), (242, 35165), (244, 5022),
    (245, 10044), (246, 10044), (247, 5022), (248, 10044), (249, 10044), (250, 18),
    (251, 10158), (257, 10158), (258, 1487), (260, 1487), (261, 7866), (263, 7866),
    (264, 7866), (266, 7866), (268, 14136), (270, 14136), (272, 14136), (274, 14136),
    (276, 990), (277, 27600), (278, 27600), (280, 26610), (281, 26610), (286, 14136),
    (289, 14136), (292, 27600), (293, 27600), (294, 27600), (295, 27600), (296, 990),
    (298, 396546), (299, 280629), (300, 164712), (301, 82356), (302, 198273), (303, 82356),
    (304, 158244), (305, 334626), (306, 249669), (307, 164712), (308, 82356), (309, 167313),
    (310, 82356), (312, 158244), (313, 297504), (314, 154800), (315, 12096), (316, 6048),
    (317, 148752), (318, 6048), (321, 326574), (322, 206625), (323, 86676), (324, 43338),
    (325, 163287), (326, 43338), (327, 188355), (328, 10002), (329, 350712), (330, 215184),
    (331, 79656), (332, 39828), (333, 175356), (334, 39828), (335, 159312), (337, 350712),
    (338, 215184), (339, 79656), (340, 39828), (341, 175356), (342, 39828), (344, 159312),
    (345, 434880), (346, 269280), (347, 103680), (348, 51840), (349, 252000), (350, 86400),
    (351, 69120), (353, 246336), (354, 129216), (355, 12096), (356, 6048), (357, 123168),
    (358, 6048), (361, 85014), (362, 231239), (363, 167433), (364, 164745), (365, 193199),
    (366, 192659), (367, 189971), (368, 11862)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node5_checked : check (⟨[(224, -1)], -13⟩ :: rows) node5 = true :=
  by decide +kernel

private def certificate : Refutation 313 :=
  .split 224 12 node2 node5

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem checked : check (rows) certificate = true :=
  Bool.and_eq_true_iff.mpr ⟨node2_checked, node5_checked⟩

private theorem no_profile (x : Fin 313 → ℤ) (h : ∀ r ∈ rows, lhs x r ≤ r.rhs) : False :=
  false_of_checked x rows certificate checked h

open D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
open Q9DisconnectedRowCatalogue

def layout : Bool → Finset Q9MonochromaticProfiles.Mask
  | false => {7}
  | true => {0, 1, 2, 4, 8, 11, 13}

private def exposures : List (Bool × Q9MonochromaticProfiles.Mask) := [(false, 7), (true, 1), (true, 2), (true, 4), (true, 8), (true, 11), (true, 13)]

private def columns : Vector Q9ProfileRows.Variable 313 :=
  ⟨profileColumns layout exposures, by decide +kernel⟩

private def specs : List Spec := [
  .chosenSum false true,
  .oppositeSum false true,
  .freeSum false false,
  .edgeSum false 0 true,
  .edgeSum false 1 true,
  .edgeSum false 2 true,
  .edgeSum false 3 true,
  .chosenDegree false 0 false,
  .oppositeDegree false 0 true,
  .edgeTarget false 0 0,
  .edgeTarget false 0 1,
  .edgeSource false 0 2,
  .edgeTarget false 0 2,
  .edgeTarget false 0 3,
  .oppositeDegree false 1 true,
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
  .oppositeDegree false 3 false,
  .edgeTarget false 3 1,
  .chosenDegree false 4 true,
  .chosenDegree false 4 false,
  .oppositeDegree false 4 true,
  .oppositeDegree false 4 false,
  .edgeSource false 4 0,
  .edgeSource false 4 1,
  .edgeTarget false 4 2,
  .edgeSource false 4 3,
  .chosenDegree false 5 true,
  .chosenDegree false 5 false,
  .oppositeDegree false 5 true,
  .oppositeDegree false 5 false,
  .edgeTarget false 5 2,
  .edgeTarget false 5 3,
  .chosenDegree false 6 false,
  .oppositeDegree false 6 true,
  .edgeTarget false 6 1,
  .edgeTarget false 6 2,
  .edgeSource false 6 3,
  .edgeTarget false 6 3,
  .chosenDegree false 7 false,
  .oppositeDegree false 7 true,
  .edgeTarget false 7 0,
  .edgeTarget false 7 1,
  .edgeTarget false 7 2,
  .edgeTarget false 7 3,
  .chosenDegree false 8 true,
  .edgeSource false 8 0,
  .edgeSource false 8 1,
  .edgeSource false 8 2,
  .chosenDegree false 9 true,
  .chosenDegree false 9 false,
  .oppositeDegree false 9 true,
  .oppositeDegree false 9 false,
  .edgeTarget false 9 0,
  .edgeTarget false 9 1,
  .edgeTarget false 9 2,
  .edgeTarget false 9 3,
  .chosenDegree false 10 true,
  .oppositeDegree false 10 false,
  .edgeTarget false 10 1,
  .edgeSource false 10 2,
  .chosenDegree false 11 true,
  .oppositeDegree false 11 false,
  .edgeSource false 11 0,
  .edgeSource false 11 1,
  .edgeSource false 11 3,
  .chosenDegree false 12 true,
  .chosenDegree false 12 false,
  .oppositeDegree false 12 false,
  .edgeTarget false 12 2,
  .chosenDegree false 13 true,
  .oppositeDegree false 13 true,
  .oppositeDegree false 13 false,
  .edgeSource false 13 0,
  .edgeSource false 13 1,
  .edgeSource false 13 2,
  .edgeSource false 13 3,
  .chosenDegree false 14 false,
  .oppositeDegree false 14 true,
  .edgeTarget false 14 1,
  .edgeTarget false 14 2,
  .chosenDegree false 15 false,
  .oppositeDegree false 15 true,
  .edgeSource false 15 0,
  .edgeTarget false 15 1,
  .edgeTarget false 15 2,
  .chosenSum true true,
  .oppositeSum true true,
  .freeSum true true,
  .edgeSum true 1 false,
  .edgeSum true 2 false,
  .chosenDegree true 0 false,
  .oppositeDegree true 0 true,
  .edgeTarget true 0 0,
  .edgeTarget true 0 2,
  .chosenDegree true 1 false,
  .oppositeDegree true 1 true,
  .chosenDegree true 2 false,
  .oppositeDegree true 2 true,
  .edgeTarget true 2 0,
  .edgeTarget true 2 2,
  .chosenDegree true 3 false,
  .oppositeDegree true 3 true,
  .edgeTarget true 3 2,
  .chosenDegree true 4 true,
  .oppositeDegree true 4 true,
  .edgeTarget true 4 1,
  .chosenDegree true 5 true,
  .oppositeDegree true 5 false,
  .edgeTarget true 5 1,
  .chosenDegree true 6 true,
  .oppositeDegree true 6 false,
  .chosenDegree true 7 true,
  .oppositeDegree true 7 false,
  .edgeSource true 7 0,
  .edgeSource true 7 3,
  .chosenDegree true 8 false,
  .oppositeDegree true 8 true,
  .edgeTarget true 8 0,
  .edgeTarget true 8 2,
  .chosenDegree true 9 false,
  .oppositeDegree true 9 true,
  .chosenDegree true 10 false,
  .oppositeDegree true 10 true,
  .edgeSource true 10 2,
  .chosenDegree true 11 false,
  .oppositeDegree true 11 true,
  .edgeTarget true 11 2,
  .chosenDegree true 12 true,
  .oppositeDegree true 12 false,
  .edgeSource true 12 1,
  .chosenDegree true 13 true,
  .oppositeDegree true 13 true,
  .edgeTarget true 13 1,
  .chosenDegree true 14 true,
  .oppositeDegree true 14 false,
  .chosenDegree true 15 true,
  .oppositeDegree true 15 false,
  .directionSum true,
  .totalCap 0,
  .interiorJoint true 0,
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
  .totalCap 8,
  .exposedJoint true 8,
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
  .mixedOneHot 14 false,
  .mixedChosen false 14 false,
  .mixedChosen true 14 false,
  .mixedOpposite 14,
  .mixedOneHot 15 false,
  .mixedChosen false 15 false,
  .mixedChosen true 15 false,
  .mixedOpposite 15,
  .exposureLink false 7 0,
  .exposureLink false 7 3,
  .exposureCap false 7,
  .exposureLink true 1 2,
  .exposureCap true 1,
  .exposureLink true 2 0,
  .exposureLink true 2 2,
  .exposureCap true 2,
  .exposureLink true 4 3,
  .exposureLink true 4 0,
  .exposureCap true 4,
  .exposureLink true 11 3,
  .exposureLink true 11 2,
  .exposureCap true 11,
  .exposureLink true 13 0,
  .exposureLink true 13 3,
  .exposureCap true 13,
  .midpointJoint 7 2 3 2 0,
  .midpointJoint 7 4 5 1 0,
  .midpointJoint 7 11 15 3 2,
  .midpointJoint 7 13 5 1 3,
  .midpointJoint 7 13 15 3 1,
  .crossOpposite false 7 0,
  .crossOpposite false 7 1,
  .crossOpposite false 7 2,
  .crossOpposite false 7 3,
  .mixedFree false 3,
  .receiver false 3,
  .mixedFree false 5,
  .receiver false 5,
  .receiver false 6,
  .receiver false 9,
  .receiver false 10,
  .receiver false 12,
  .receiver false 14,
  .mixedFiveOpposite false 14,
  .receiver false 15,
  .edgeOverlap true 4 2,
  .edgeOverlap true 11 0,
  .edgeOverlap true 11 1,
  .edgeOverlap true 13 2,
  .mixedFree true 9,
  .mixedFiveOpposite true 10,
  .mixedFree true 12,
  .mixedFiveOpposite true 12,
  .mixedFree true 14,
  .nonneg (.opposite false 0),
  .nonneg (.opposite false 1),
  .nonneg (.opposite false 2),
  .nonneg (.opposite false 4),
  .nonneg (.opposite false 8),
  .nonneg (.opposite false 11),
  .nonneg (.opposite false 13),
  .nonneg (.opposite true 7),
  .nonneg (.free false 1),
  .nonneg (.free false 2),
  .nonneg (.free false 4),
  .nonneg (.free false 8),
  .nonneg (.free false 11),
  .nonneg (.free false 13),
  .nonneg (.free false 14),
  .nonneg (.edge false 1 0),
  .nonneg (.edge false 3 0),
  .nonneg (.edge false 3 1),
  .nonneg (.edge false 3 3),
  .nonneg (.edge false 5 0),
  .nonneg (.edge false 5 3),
  .nonneg (.edge false 8 3),
  .nonneg (.edge false 9 0),
  .nonneg (.edge false 9 1),
  .nonneg (.edge false 9 3),
  .nonneg (.edge false 10 0),
  .nonneg (.edge false 10 1),
  .nonneg (.edge false 10 3),
  .nonneg (.edge false 12 0),
  .nonneg (.edge false 12 2),
  .nonneg (.edge false 12 3),
  .nonneg (.edge true 1 0),
  .nonneg (.edge true 2 1),
  .nonneg (.edge true 3 0),
  .nonneg (.edge true 3 1),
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
  .nonneg (.edge true 8 3),
  .nonneg (.edge true 9 0),
  .nonneg (.edge true 10 0),
  .nonneg (.edge true 10 1),
  .nonneg (.edge true 10 3),
  .nonneg (.edge true 12 0),
  .nonneg (.edge true 12 2),
  .nonneg (.edge true 12 3),
  .nonneg (.edge true 13 2),
  .nonneg (.edge true 14 1),
  .nonneg (.edge true 14 2),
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
  .nonneg (.mix 9 1 1),
  .nonneg (.mix 9 1 2),
  .nonneg (.mix 9 1 3),
  .nonneg (.mix 9 1 4),
  .nonneg (.mix 9 2 1),
  .nonneg (.mix 9 2 2),
  .nonneg (.mix 9 4 1),
  .nonneg (.mix 9 5 1),
  .nonneg (.mix 10 1 1),
  .nonneg (.mix 10 1 2),
  .nonneg (.mix 10 1 3),
  .nonneg (.mix 10 1 4),
  .nonneg (.mix 10 2 1),
  .nonneg (.mix 10 2 2),
  .nonneg (.mix 10 4 1),
  .nonneg (.mix 10 5 1),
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
  .chosenZero false 8,
  .chosenZero false 11,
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

end Q9DisconnectedEightReplay20
