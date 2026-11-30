/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9DisconnectedEightReplay38
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact integer refutation for a disconnected eight-pure representative. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9IntegerProfileReplay
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9DisconnectedRowCatalogue

-- Generated from disconnected-exact.jsonl line 38 by generate.py.
-- Pure false masks [7, 11] and pure true masks [0, 1, 2, 4, 13, 14].
-- Row comments name the source and its explicit colour, mask and axis arguments.
-- Lean checks the annotations against the exact sparse rows and layout.

/-! Verified row and integer certificates for a transverse orbit representative. -/

set_option autoImplicit false

namespace Q9DisconnectedEightReplay38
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
  -- 6 matrix[6] lower · Q9ProfileRows.edge_sum(false, 3) [equality, right ≤ left]
  ⟨[(99, -1), (103, -1), (107, -1), (111, -1), (115, -1), (119, -1), (123, -1), (127, -1), (131, -1), (135, -1), (139, -1), (143, -1), (147, -1), (151, -1), (155, -1), (159, -1), (224, 1)], 0⟩,
  -- 7 matrix[7] upper · Q9ProfileRows.chosen_degree(false, 0) [equality, left ≤ right]
  ⟨[(0, 3), (64, -1), (96, -1), (97, -1), (98, -1), (99, -1)], 0⟩,
  -- 8 matrix[8] lower · Q9ProfileRows.opposite_degree(false, 0) [equality, right ≤ left]
  ⟨[(32, -3), (64, 1), (100, 1), (105, 1), (114, 1), (131, 1)], 0⟩,
  -- 9 matrix[9] upper · Q9ProfileRows.edge_source(false, 0, 0)
  ⟨[(0, -1), (96, 1)], 0⟩,
  -- 10 matrix[10] upper · Q9ProfileRows.edge_target(false, 0, 0)
  ⟨[(33, -1), (96, 1)], 0⟩,
  -- 11 matrix[13] upper · Q9ProfileRows.edge_source(false, 0, 1)
  ⟨[(0, -1), (97, 1)], 0⟩,
  -- 12 matrix[14] upper · Q9ProfileRows.edge_target(false, 0, 1)
  ⟨[(34, -1), (97, 1)], 0⟩,
  -- 13 matrix[18] upper · Q9ProfileRows.edge_target(false, 0, 2)
  ⟨[(36, -1), (98, 1)], 0⟩,
  -- 14 matrix[21] upper · Q9ProfileRows.edge_source(false, 0, 3)
  ⟨[(0, -1), (99, 1)], 0⟩,
  -- 15 matrix[25] lower · Q9ProfileRows.chosen_degree(false, 1) [equality, right ≤ left]
  ⟨[(1, -3), (65, 1), (100, 1), (101, 1), (102, 1), (103, 1)], 0⟩,
  -- 16 matrix[25] upper · Q9ProfileRows.chosen_degree(false, 1) [equality, left ≤ right]
  ⟨[(1, 3), (65, -1), (100, -1), (101, -1), (102, -1), (103, -1)], 0⟩,
  -- 17 matrix[26] lower · Q9ProfileRows.opposite_degree(false, 1) [equality, right ≤ left]
  ⟨[(33, -3), (65, 1), (96, 1), (109, 1), (118, 1), (135, 1)], 0⟩,
  -- 18 matrix[26] upper · Q9ProfileRows.opposite_degree(false, 1) [equality, left ≤ right]
  ⟨[(33, 3), (65, -1), (96, -1), (109, -1), (118, -1), (135, -1)], 0⟩,
  -- 19 matrix[28] upper · Q9ProfileRows.edge_target(false, 1, 0)
  ⟨[(32, -1), (100, 1)], 0⟩,
  -- 20 matrix[31] upper · Q9ProfileRows.edge_source(false, 1, 1)
  ⟨[(1, -1), (101, 1)], 0⟩,
  -- 21 matrix[35] upper · Q9ProfileRows.edge_source(false, 1, 2)
  ⟨[(1, -1), (102, 1)], 0⟩,
  -- 22 matrix[39] upper · Q9ProfileRows.edge_source(false, 1, 3)
  ⟨[(1, -1), (103, 1)], 0⟩,
  -- 23 matrix[43] lower · Q9ProfileRows.chosen_degree(false, 2) [equality, right ≤ left]
  ⟨[(2, -3), (66, 1), (104, 1), (105, 1), (106, 1), (107, 1)], 0⟩,
  -- 24 matrix[44] upper · Q9ProfileRows.opposite_degree(false, 2) [equality, left ≤ right]
  ⟨[(34, 3), (66, -1), (97, -1), (108, -1), (122, -1), (139, -1)], 0⟩,
  -- 25 matrix[45] upper · Q9ProfileRows.edge_source(false, 2, 0)
  ⟨[(2, -1), (104, 1)], 0⟩,
  -- 26 matrix[50] upper · Q9ProfileRows.edge_target(false, 2, 1)
  ⟨[(32, -1), (105, 1)], 0⟩,
  -- 27 matrix[53] upper · Q9ProfileRows.edge_source(false, 2, 2)
  ⟨[(2, -1), (106, 1)], 0⟩,
  -- 28 matrix[57] upper · Q9ProfileRows.edge_source(false, 2, 3)
  ⟨[(2, -1), (107, 1)], 0⟩,
  -- 29 matrix[61] upper · Q9ProfileRows.chosen_degree(false, 3) [equality, left ≤ right]
  ⟨[(3, 3), (67, -1), (108, -1), (109, -1), (110, -1), (111, -1)], 0⟩,
  -- 30 matrix[62] lower · Q9ProfileRows.opposite_degree(false, 3) [equality, right ≤ left]
  ⟨[(35, -3), (67, 1), (101, 1), (104, 1), (126, 1), (143, 1)], 0⟩,
  -- 31 matrix[62] upper · Q9ProfileRows.opposite_degree(false, 3) [equality, left ≤ right]
  ⟨[(35, 3), (67, -1), (101, -1), (104, -1), (126, -1), (143, -1)], 0⟩,
  -- 32 matrix[64] upper · Q9ProfileRows.edge_target(false, 3, 0)
  ⟨[(34, -1), (108, 1)], 0⟩,
  -- 33 matrix[68] upper · Q9ProfileRows.edge_target(false, 3, 1)
  ⟨[(33, -1), (109, 1)], 0⟩,
  -- 34 matrix[79] lower · Q9ProfileRows.chosen_degree(false, 4) [equality, right ≤ left]
  ⟨[(4, -3), (68, 1), (112, 1), (113, 1), (114, 1), (115, 1)], 0⟩,
  -- 35 matrix[79] upper · Q9ProfileRows.chosen_degree(false, 4) [equality, left ≤ right]
  ⟨[(4, 3), (68, -1), (112, -1), (113, -1), (114, -1), (115, -1)], 0⟩,
  -- 36 matrix[80] lower · Q9ProfileRows.opposite_degree(false, 4) [equality, right ≤ left]
  ⟨[(36, -3), (68, 1), (98, 1), (116, 1), (121, 1), (147, 1)], 0⟩,
  -- 37 matrix[81] upper · Q9ProfileRows.edge_source(false, 4, 0)
  ⟨[(4, -1), (112, 1)], 0⟩,
  -- 38 matrix[85] upper · Q9ProfileRows.edge_source(false, 4, 1)
  ⟨[(4, -1), (113, 1)], 0⟩,
  -- 39 matrix[93] upper · Q9ProfileRows.edge_source(false, 4, 3)
  ⟨[(4, -1), (115, 1)], 0⟩,
  -- 40 matrix[97] lower · Q9ProfileRows.chosen_degree(false, 5) [equality, right ≤ left]
  ⟨[(5, -3), (69, 1), (116, 1), (117, 1), (118, 1), (119, 1)], 0⟩,
  -- 41 matrix[97] upper · Q9ProfileRows.chosen_degree(false, 5) [equality, left ≤ right]
  ⟨[(5, 3), (69, -1), (116, -1), (117, -1), (118, -1), (119, -1)], 0⟩,
  -- 42 matrix[98] lower · Q9ProfileRows.opposite_degree(false, 5) [equality, right ≤ left]
  ⟨[(37, -3), (69, 1), (102, 1), (112, 1), (125, 1), (151, 1)], 0⟩,
  -- 43 matrix[98] upper · Q9ProfileRows.opposite_degree(false, 5) [equality, left ≤ right]
  ⟨[(37, 3), (69, -1), (102, -1), (112, -1), (125, -1), (151, -1)], 0⟩,
  -- 44 matrix[100] upper · Q9ProfileRows.edge_target(false, 5, 0)
  ⟨[(36, -1), (116, 1)], 0⟩,
  -- 45 matrix[108] upper · Q9ProfileRows.edge_target(false, 5, 2)
  ⟨[(33, -1), (118, 1)], 0⟩,
  -- 46 matrix[112] upper · Q9ProfileRows.edge_target(false, 5, 3)
  ⟨[(45, -1), (119, 1)], 0⟩,
  -- 47 matrix[115] lower · Q9ProfileRows.chosen_degree(false, 6) [equality, right ≤ left]
  ⟨[(6, -3), (70, 1), (120, 1), (121, 1), (122, 1), (123, 1)], 0⟩,
  -- 48 matrix[115] upper · Q9ProfileRows.chosen_degree(false, 6) [equality, left ≤ right]
  ⟨[(6, 3), (70, -1), (120, -1), (121, -1), (122, -1), (123, -1)], 0⟩,
  -- 49 matrix[116] lower · Q9ProfileRows.opposite_degree(false, 6) [equality, right ≤ left]
  ⟨[(38, -3), (70, 1), (106, 1), (113, 1), (124, 1), (155, 1)], 0⟩,
  -- 50 matrix[116] upper · Q9ProfileRows.opposite_degree(false, 6) [equality, left ≤ right]
  ⟨[(38, 3), (70, -1), (106, -1), (113, -1), (124, -1), (155, -1)], 0⟩,
  -- 51 matrix[122] upper · Q9ProfileRows.edge_target(false, 6, 1)
  ⟨[(36, -1), (121, 1)], 0⟩,
  -- 52 matrix[126] upper · Q9ProfileRows.edge_target(false, 6, 2)
  ⟨[(34, -1), (122, 1)], 0⟩,
  -- 53 matrix[130] upper · Q9ProfileRows.edge_target(false, 6, 3)
  ⟨[(46, -1), (123, 1)], 0⟩,
  -- 54 matrix[133] upper · Q9ProfileRows.chosen_degree(false, 7) [equality, left ≤ right]
  ⟨[(7, 3), (71, -1), (124, -1), (125, -1), (126, -1), (127, -1)], 0⟩,
  -- 55 matrix[134] lower · Q9ProfileRows.opposite_degree(false, 7) [equality, right ≤ left]
  ⟨[(39, -3), (71, 1), (110, 1), (117, 1), (120, 1), (159, 1)], 0⟩,
  -- 56 matrix[136] upper · Q9ProfileRows.edge_target(false, 7, 0)
  ⟨[(38, -1), (124, 1)], 0⟩,
  -- 57 matrix[140] upper · Q9ProfileRows.edge_target(false, 7, 1)
  ⟨[(37, -1), (125, 1)], 0⟩,
  -- 58 matrix[144] upper · Q9ProfileRows.edge_target(false, 7, 2)
  ⟨[(35, -1), (126, 1)], 0⟩,
  -- 59 matrix[148] upper · Q9ProfileRows.edge_target(false, 7, 3)
  ⟨[(47, -1), (127, 1)], 0⟩,
  -- 60 matrix[151] lower · Q9ProfileRows.chosen_degree(false, 8) [equality, right ≤ left]
  ⟨[(8, -3), (72, 1), (128, 1), (129, 1), (130, 1), (131, 1)], 0⟩,
  -- 61 matrix[151] upper · Q9ProfileRows.chosen_degree(false, 8) [equality, left ≤ right]
  ⟨[(8, 3), (72, -1), (128, -1), (129, -1), (130, -1), (131, -1)], 0⟩,
  -- 62 matrix[152] lower · Q9ProfileRows.opposite_degree(false, 8) [equality, right ≤ left]
  ⟨[(40, -3), (72, 1), (99, 1), (132, 1), (137, 1), (146, 1)], 0⟩,
  -- 63 matrix[152] upper · Q9ProfileRows.opposite_degree(false, 8) [equality, left ≤ right]
  ⟨[(40, 3), (72, -1), (99, -1), (132, -1), (137, -1), (146, -1)], 0⟩,
  -- 64 matrix[153] upper · Q9ProfileRows.edge_source(false, 8, 0)
  ⟨[(8, -1), (128, 1)], 0⟩,
  -- 65 matrix[154] upper · Q9ProfileRows.edge_target(false, 8, 0)
  ⟨[(41, -1), (128, 1)], 0⟩,
  -- 66 matrix[157] upper · Q9ProfileRows.edge_source(false, 8, 1)
  ⟨[(8, -1), (129, 1)], 0⟩,
  -- 67 matrix[158] upper · Q9ProfileRows.edge_target(false, 8, 1)
  ⟨[(42, -1), (129, 1)], 0⟩,
  -- 68 matrix[161] upper · Q9ProfileRows.edge_source(false, 8, 2)
  ⟨[(8, -1), (130, 1)], 0⟩,
  -- 69 matrix[162] upper · Q9ProfileRows.edge_target(false, 8, 2)
  ⟨[(44, -1), (130, 1)], 0⟩,
  -- 70 matrix[166] upper · Q9ProfileRows.edge_target(false, 8, 3)
  ⟨[(32, -1), (131, 1)], 0⟩,
  -- 71 matrix[169] lower · Q9ProfileRows.chosen_degree(false, 9) [equality, right ≤ left]
  ⟨[(9, -3), (73, 1), (132, 1), (133, 1), (134, 1), (135, 1)], 0⟩,
  -- 72 matrix[170] lower · Q9ProfileRows.opposite_degree(false, 9) [equality, right ≤ left]
  ⟨[(41, -3), (73, 1), (103, 1), (128, 1), (141, 1), (150, 1)], 0⟩,
  -- 73 matrix[170] upper · Q9ProfileRows.opposite_degree(false, 9) [equality, left ≤ right]
  ⟨[(41, 3), (73, -1), (103, -1), (128, -1), (141, -1), (150, -1)], 0⟩,
  -- 74 matrix[171] upper · Q9ProfileRows.edge_source(false, 9, 0)
  ⟨[(9, -1), (132, 1)], 0⟩,
  -- 75 matrix[172] upper · Q9ProfileRows.edge_target(false, 9, 0)
  ⟨[(40, -1), (132, 1)], 0⟩,
  -- 76 matrix[187] lower · Q9ProfileRows.chosen_degree(false, 10) [equality, right ≤ left]
  ⟨[(10, -3), (74, 1), (136, 1), (137, 1), (138, 1), (139, 1)], 0⟩,
  -- 77 matrix[187] upper · Q9ProfileRows.chosen_degree(false, 10) [equality, left ≤ right]
  ⟨[(10, 3), (74, -1), (136, -1), (137, -1), (138, -1), (139, -1)], 0⟩,
  -- 78 matrix[188] lower · Q9ProfileRows.opposite_degree(false, 10) [equality, right ≤ left]
  ⟨[(42, -3), (74, 1), (107, 1), (129, 1), (140, 1), (154, 1)], 0⟩,
  -- 79 matrix[188] upper · Q9ProfileRows.opposite_degree(false, 10) [equality, left ≤ right]
  ⟨[(42, 3), (74, -1), (107, -1), (129, -1), (140, -1), (154, -1)], 0⟩,
  -- 80 matrix[189] upper · Q9ProfileRows.edge_source(false, 10, 0)
  ⟨[(10, -1), (136, 1)], 0⟩,
  -- 81 matrix[193] upper · Q9ProfileRows.edge_source(false, 10, 1)
  ⟨[(10, -1), (137, 1)], 0⟩,
  -- 82 matrix[194] upper · Q9ProfileRows.edge_target(false, 10, 1)
  ⟨[(40, -1), (137, 1)], 0⟩,
  -- 83 matrix[198] upper · Q9ProfileRows.edge_target(false, 10, 2)
  ⟨[(46, -1), (138, 1)], 0⟩,
  -- 84 matrix[202] upper · Q9ProfileRows.edge_target(false, 10, 3)
  ⟨[(34, -1), (139, 1)], 0⟩,
  -- 85 matrix[205] upper · Q9ProfileRows.chosen_degree(false, 11) [equality, left ≤ right]
  ⟨[(11, 3), (75, -1), (140, -1), (141, -1), (142, -1), (143, -1)], 0⟩,
  -- 86 matrix[206] lower · Q9ProfileRows.opposite_degree(false, 11) [equality, right ≤ left]
  ⟨[(43, -3), (75, 1), (111, 1), (133, 1), (136, 1), (158, 1)], 0⟩,
  -- 87 matrix[208] upper · Q9ProfileRows.edge_target(false, 11, 0)
  ⟨[(42, -1), (140, 1)], 0⟩,
  -- 88 matrix[212] upper · Q9ProfileRows.edge_target(false, 11, 1)
  ⟨[(41, -1), (141, 1)], 0⟩,
  -- 89 matrix[216] upper · Q9ProfileRows.edge_target(false, 11, 2)
  ⟨[(47, -1), (142, 1)], 0⟩,
  -- 90 matrix[220] upper · Q9ProfileRows.edge_target(false, 11, 3)
  ⟨[(35, -1), (143, 1)], 0⟩,
  -- 91 matrix[223] lower · Q9ProfileRows.chosen_degree(false, 12) [equality, right ≤ left]
  ⟨[(12, -3), (76, 1), (144, 1), (145, 1), (146, 1), (147, 1)], 0⟩,
  -- 92 matrix[223] upper · Q9ProfileRows.chosen_degree(false, 12) [equality, left ≤ right]
  ⟨[(12, 3), (76, -1), (144, -1), (145, -1), (146, -1), (147, -1)], 0⟩,
  -- 93 matrix[224] lower · Q9ProfileRows.opposite_degree(false, 12) [equality, right ≤ left]
  ⟨[(44, -3), (76, 1), (115, 1), (130, 1), (148, 1), (153, 1)], 0⟩,
  -- 94 matrix[224] upper · Q9ProfileRows.opposite_degree(false, 12) [equality, left ≤ right]
  ⟨[(44, 3), (76, -1), (115, -1), (130, -1), (148, -1), (153, -1)], 0⟩,
  -- 95 matrix[226] upper · Q9ProfileRows.edge_target(false, 12, 0)
  ⟨[(45, -1), (144, 1)], 0⟩,
  -- 96 matrix[229] upper · Q9ProfileRows.edge_source(false, 12, 1)
  ⟨[(12, -1), (145, 1)], 0⟩,
  -- 97 matrix[230] upper · Q9ProfileRows.edge_target(false, 12, 1)
  ⟨[(46, -1), (145, 1)], 0⟩,
  -- 98 matrix[233] upper · Q9ProfileRows.edge_source(false, 12, 2)
  ⟨[(12, -1), (146, 1)], 0⟩,
  -- 99 matrix[238] upper · Q9ProfileRows.edge_target(false, 12, 3)
  ⟨[(36, -1), (147, 1)], 0⟩,
  -- 100 matrix[241] lower · Q9ProfileRows.chosen_degree(false, 13) [equality, right ≤ left]
  ⟨[(13, -3), (77, 1), (148, 1), (149, 1), (150, 1), (151, 1)], 0⟩,
  -- 101 matrix[242] lower · Q9ProfileRows.opposite_degree(false, 13) [equality, right ≤ left]
  ⟨[(45, -3), (77, 1), (119, 1), (134, 1), (144, 1), (157, 1)], 0⟩,
  -- 102 matrix[242] upper · Q9ProfileRows.opposite_degree(false, 13) [equality, left ≤ right]
  ⟨[(45, 3), (77, -1), (119, -1), (134, -1), (144, -1), (157, -1)], 0⟩,
  -- 103 matrix[243] upper · Q9ProfileRows.edge_source(false, 13, 0)
  ⟨[(13, -1), (148, 1)], 0⟩,
  -- 104 matrix[247] upper · Q9ProfileRows.edge_source(false, 13, 1)
  ⟨[(13, -1), (149, 1)], 0⟩,
  -- 105 matrix[251] upper · Q9ProfileRows.edge_source(false, 13, 2)
  ⟨[(13, -1), (150, 1)], 0⟩,
  -- 106 matrix[255] upper · Q9ProfileRows.edge_source(false, 13, 3)
  ⟨[(13, -1), (151, 1)], 0⟩,
  -- 107 matrix[259] lower · Q9ProfileRows.chosen_degree(false, 14) [equality, right ≤ left]
  ⟨[(14, -3), (78, 1), (152, 1), (153, 1), (154, 1), (155, 1)], 0⟩,
  -- 108 matrix[260] upper · Q9ProfileRows.opposite_degree(false, 14) [equality, left ≤ right]
  ⟨[(46, 3), (78, -1), (123, -1), (138, -1), (145, -1), (156, -1)], 0⟩,
  -- 109 matrix[261] upper · Q9ProfileRows.edge_source(false, 14, 0)
  ⟨[(14, -1), (152, 1)], 0⟩,
  -- 110 matrix[265] upper · Q9ProfileRows.edge_source(false, 14, 1)
  ⟨[(14, -1), (153, 1)], 0⟩,
  -- 111 matrix[269] upper · Q9ProfileRows.edge_source(false, 14, 2)
  ⟨[(14, -1), (154, 1)], 0⟩,
  -- 112 matrix[273] upper · Q9ProfileRows.edge_source(false, 14, 3)
  ⟨[(14, -1), (155, 1)], 0⟩,
  -- 113 matrix[277] upper · Q9ProfileRows.chosen_degree(false, 15) [equality, left ≤ right]
  ⟨[(15, 3), (79, -1), (156, -1), (157, -1), (158, -1), (159, -1)], 0⟩,
  -- 114 matrix[278] lower · Q9ProfileRows.opposite_degree(false, 15) [equality, right ≤ left]
  ⟨[(47, -3), (79, 1), (127, 1), (142, 1), (149, 1), (152, 1)], 0⟩,
  -- 115 matrix[278] upper · Q9ProfileRows.opposite_degree(false, 15) [equality, left ≤ right]
  ⟨[(47, 3), (79, -1), (127, -1), (142, -1), (149, -1), (152, -1)], 0⟩,
  -- 116 matrix[280] upper · Q9ProfileRows.edge_target(false, 15, 0)
  ⟨[(46, -1), (156, 1)], 0⟩,
  -- 117 matrix[284] upper · Q9ProfileRows.edge_target(false, 15, 1)
  ⟨[(45, -1), (157, 1)], 0⟩,
  -- 118 matrix[287] upper · Q9ProfileRows.edge_source(false, 15, 2)
  ⟨[(15, -1), (158, 1)], 0⟩,
  -- 119 matrix[291] upper · Q9ProfileRows.edge_source(false, 15, 3)
  ⟨[(15, -1), (159, 1)], 0⟩,
  -- 120 matrix[295] lower · Q9ProfileRows.chosen_sum(true) [equality, right ≤ left]
  ⟨[(16, -1), (17, -1), (18, -1), (19, -1), (20, -1), (21, -1), (22, -1), (23, -1), (24, -1), (25, -1), (26, -1), (27, -1), (28, -1), (29, -1), (30, -1), (31, -1), (225, 3)], 0⟩,
  -- 121 matrix[296] lower · Q9ProfileRows.opposite_sum(true) [equality, right ≤ left]
  ⟨[(48, -1), (49, -1), (50, -1), (51, -1), (52, -1), (53, -1), (54, -1), (55, -1), (56, -1), (57, -1), (58, -1), (59, -1), (60, -1), (61, -1), (62, -1), (63, -1), (225, 3)], 0⟩,
  -- 122 matrix[297] lower · Q9ProfileRows.free_sum(true) [equality, right ≤ left]
  ⟨[(80, -1), (81, -1), (82, -1), (83, -1), (84, -1), (85, -1), (86, -1), (87, -1), (88, -1), (89, -1), (90, -1), (91, -1), (92, -1), (93, -1), (94, -1), (95, -1), (225, 5)], 0⟩,
  -- 123 matrix[298] upper · Q9ProfileRows.edge_sum(true, 0) [equality, left ≤ right]
  ⟨[(160, 1), (164, 1), (168, 1), (172, 1), (176, 1), (180, 1), (184, 1), (188, 1), (192, 1), (196, 1), (200, 1), (204, 1), (208, 1), (212, 1), (216, 1), (220, 1), (225, -1)], 0⟩,
  -- 124 matrix[299] upper · Q9ProfileRows.edge_sum(true, 1) [equality, left ≤ right]
  ⟨[(161, 1), (165, 1), (169, 1), (173, 1), (177, 1), (181, 1), (185, 1), (189, 1), (193, 1), (197, 1), (201, 1), (205, 1), (209, 1), (213, 1), (217, 1), (221, 1), (225, -1)], 0⟩,
  -- 125 matrix[300] lower · Q9ProfileRows.edge_sum(true, 2) [equality, right ≤ left]
  ⟨[(162, -1), (166, -1), (170, -1), (174, -1), (178, -1), (182, -1), (186, -1), (190, -1), (194, -1), (198, -1), (202, -1), (206, -1), (210, -1), (214, -1), (218, -1), (222, -1), (225, 1)], 0⟩,
  -- 126 matrix[300] upper · Q9ProfileRows.edge_sum(true, 2) [equality, left ≤ right]
  ⟨[(162, 1), (166, 1), (170, 1), (174, 1), (178, 1), (182, 1), (186, 1), (190, 1), (194, 1), (198, 1), (202, 1), (206, 1), (210, 1), (214, 1), (218, 1), (222, 1), (225, -1)], 0⟩,
  -- 127 matrix[301] upper · Q9ProfileRows.edge_sum(true, 3) [equality, left ≤ right]
  ⟨[(163, 1), (167, 1), (171, 1), (175, 1), (179, 1), (183, 1), (187, 1), (191, 1), (195, 1), (199, 1), (203, 1), (207, 1), (211, 1), (215, 1), (219, 1), (223, 1), (225, -1)], 0⟩,
  -- 128 matrix[302] upper · Q9ProfileRows.chosen_degree(true, 0) [equality, left ≤ right]
  ⟨[(16, 3), (80, -1), (160, -1), (161, -1), (162, -1), (163, -1)], 0⟩,
  -- 129 matrix[303] lower · Q9ProfileRows.opposite_degree(true, 0) [equality, right ≤ left]
  ⟨[(48, -3), (80, 1), (164, 1), (169, 1), (178, 1), (195, 1)], 0⟩,
  -- 130 matrix[313] upper · Q9ProfileRows.edge_target(true, 0, 2)
  ⟨[(52, -1), (162, 1)], 0⟩,
  -- 131 matrix[317] upper · Q9ProfileRows.edge_target(true, 0, 3)
  ⟨[(56, -1), (163, 1)], 0⟩,
  -- 132 matrix[320] upper · Q9ProfileRows.chosen_degree(true, 1) [equality, left ≤ right]
  ⟨[(17, 3), (81, -1), (164, -1), (165, -1), (166, -1), (167, -1)], 0⟩,
  -- 133 matrix[321] lower · Q9ProfileRows.opposite_degree(true, 1) [equality, right ≤ left]
  ⟨[(49, -3), (81, 1), (160, 1), (173, 1), (182, 1), (199, 1)], 0⟩,
  -- 134 matrix[327] upper · Q9ProfileRows.edge_target(true, 1, 1)
  ⟨[(51, -1), (165, 1)], 0⟩,
  -- 135 matrix[331] upper · Q9ProfileRows.edge_target(true, 1, 2)
  ⟨[(53, -1), (166, 1)], 0⟩,
  -- 136 matrix[335] upper · Q9ProfileRows.edge_target(true, 1, 3)
  ⟨[(57, -1), (167, 1)], 0⟩,
  -- 137 matrix[338] upper · Q9ProfileRows.chosen_degree(true, 2) [equality, left ≤ right]
  ⟨[(18, 3), (82, -1), (168, -1), (169, -1), (170, -1), (171, -1)], 0⟩,
  -- 138 matrix[339] lower · Q9ProfileRows.opposite_degree(true, 2) [equality, right ≤ left]
  ⟨[(50, -3), (82, 1), (161, 1), (172, 1), (186, 1), (203, 1)], 0⟩,
  -- 139 matrix[341] upper · Q9ProfileRows.edge_target(true, 2, 0)
  ⟨[(51, -1), (168, 1)], 0⟩,
  -- 140 matrix[349] upper · Q9ProfileRows.edge_target(true, 2, 2)
  ⟨[(54, -1), (170, 1)], 0⟩,
  -- 141 matrix[353] upper · Q9ProfileRows.edge_target(true, 2, 3)
  ⟨[(58, -1), (171, 1)], 0⟩,
  -- 142 matrix[356] lower · Q9ProfileRows.chosen_degree(true, 3) [equality, right ≤ left]
  ⟨[(19, -3), (83, 1), (172, 1), (173, 1), (174, 1), (175, 1)], 0⟩,
  -- 143 matrix[356] upper · Q9ProfileRows.chosen_degree(true, 3) [equality, left ≤ right]
  ⟨[(19, 3), (83, -1), (172, -1), (173, -1), (174, -1), (175, -1)], 0⟩,
  -- 144 matrix[357] lower · Q9ProfileRows.opposite_degree(true, 3) [equality, right ≤ left]
  ⟨[(51, -3), (83, 1), (165, 1), (168, 1), (190, 1), (207, 1)], 0⟩,
  -- 145 matrix[357] upper · Q9ProfileRows.opposite_degree(true, 3) [equality, left ≤ right]
  ⟨[(51, 3), (83, -1), (165, -1), (168, -1), (190, -1), (207, -1)], 0⟩,
  -- 146 matrix[367] upper · Q9ProfileRows.edge_target(true, 3, 2)
  ⟨[(55, -1), (174, 1)], 0⟩,
  -- 147 matrix[371] upper · Q9ProfileRows.edge_target(true, 3, 3)
  ⟨[(59, -1), (175, 1)], 0⟩,
  -- 148 matrix[374] upper · Q9ProfileRows.chosen_degree(true, 4) [equality, left ≤ right]
  ⟨[(20, 3), (84, -1), (176, -1), (177, -1), (178, -1), (179, -1)], 0⟩,
  -- 149 matrix[375] lower · Q9ProfileRows.opposite_degree(true, 4) [equality, right ≤ left]
  ⟨[(52, -3), (84, 1), (162, 1), (180, 1), (185, 1), (211, 1)], 0⟩,
  -- 150 matrix[377] upper · Q9ProfileRows.edge_target(true, 4, 0)
  ⟨[(53, -1), (176, 1)], 0⟩,
  -- 151 matrix[381] upper · Q9ProfileRows.edge_target(true, 4, 1)
  ⟨[(54, -1), (177, 1)], 0⟩,
  -- 152 matrix[389] upper · Q9ProfileRows.edge_target(true, 4, 3)
  ⟨[(60, -1), (179, 1)], 0⟩,
  -- 153 matrix[392] lower · Q9ProfileRows.chosen_degree(true, 5) [equality, right ≤ left]
  ⟨[(21, -3), (85, 1), (180, 1), (181, 1), (182, 1), (183, 1)], 0⟩,
  -- 154 matrix[392] upper · Q9ProfileRows.chosen_degree(true, 5) [equality, left ≤ right]
  ⟨[(21, 3), (85, -1), (180, -1), (181, -1), (182, -1), (183, -1)], 0⟩,
  -- 155 matrix[393] lower · Q9ProfileRows.opposite_degree(true, 5) [equality, right ≤ left]
  ⟨[(53, -3), (85, 1), (166, 1), (176, 1), (189, 1), (215, 1)], 0⟩,
  -- 156 matrix[399] upper · Q9ProfileRows.edge_target(true, 5, 1)
  ⟨[(55, -1), (181, 1)], 0⟩,
  -- 157 matrix[410] lower · Q9ProfileRows.chosen_degree(true, 6) [equality, right ≤ left]
  ⟨[(22, -3), (86, 1), (184, 1), (185, 1), (186, 1), (187, 1)], 0⟩,
  -- 158 matrix[410] upper · Q9ProfileRows.chosen_degree(true, 6) [equality, left ≤ right]
  ⟨[(22, 3), (86, -1), (184, -1), (185, -1), (186, -1), (187, -1)], 0⟩,
  -- 159 matrix[411] lower · Q9ProfileRows.opposite_degree(true, 6) [equality, right ≤ left]
  ⟨[(54, -3), (86, 1), (170, 1), (177, 1), (188, 1), (219, 1)], 0⟩,
  -- 160 matrix[411] upper · Q9ProfileRows.opposite_degree(true, 6) [equality, left ≤ right]
  ⟨[(54, 3), (86, -1), (170, -1), (177, -1), (188, -1), (219, -1)], 0⟩,
  -- 161 matrix[412] upper · Q9ProfileRows.edge_source(true, 6, 0)
  ⟨[(22, -1), (184, 1)], 0⟩,
  -- 162 matrix[413] upper · Q9ProfileRows.edge_target(true, 6, 0)
  ⟨[(55, -1), (184, 1)], 0⟩,
  -- 163 matrix[428] lower · Q9ProfileRows.chosen_degree(true, 7) [equality, right ≤ left]
  ⟨[(23, -3), (87, 1), (188, 1), (189, 1), (190, 1), (191, 1)], 0⟩,
  -- 164 matrix[429] upper · Q9ProfileRows.opposite_degree(true, 7) [equality, left ≤ right]
  ⟨[(55, 3), (87, -1), (174, -1), (181, -1), (184, -1), (223, -1)], 0⟩,
  -- 165 matrix[438] upper · Q9ProfileRows.edge_source(true, 7, 2)
  ⟨[(23, -1), (190, 1)], 0⟩,
  -- 166 matrix[442] upper · Q9ProfileRows.edge_source(true, 7, 3)
  ⟨[(23, -1), (191, 1)], 0⟩,
  -- 167 matrix[446] lower · Q9ProfileRows.chosen_degree(true, 8) [equality, right ≤ left]
  ⟨[(24, -3), (88, 1), (192, 1), (193, 1), (194, 1), (195, 1)], 0⟩,
  -- 168 matrix[446] upper · Q9ProfileRows.chosen_degree(true, 8) [equality, left ≤ right]
  ⟨[(24, 3), (88, -1), (192, -1), (193, -1), (194, -1), (195, -1)], 0⟩,
  -- 169 matrix[447] lower · Q9ProfileRows.opposite_degree(true, 8) [equality, right ≤ left]
  ⟨[(56, -3), (88, 1), (163, 1), (196, 1), (201, 1), (210, 1)], 0⟩,
  -- 170 matrix[447] upper · Q9ProfileRows.opposite_degree(true, 8) [equality, left ≤ right]
  ⟨[(56, 3), (88, -1), (163, -1), (196, -1), (201, -1), (210, -1)], 0⟩,
  -- 171 matrix[464] lower · Q9ProfileRows.chosen_degree(true, 9) [equality, right ≤ left]
  ⟨[(25, -3), (89, 1), (196, 1), (197, 1), (198, 1), (199, 1)], 0⟩,
  -- 172 matrix[464] upper · Q9ProfileRows.chosen_degree(true, 9) [equality, left ≤ right]
  ⟨[(25, 3), (89, -1), (196, -1), (197, -1), (198, -1), (199, -1)], 0⟩,
  -- 173 matrix[465] lower · Q9ProfileRows.opposite_degree(true, 9) [equality, right ≤ left]
  ⟨[(57, -3), (89, 1), (167, 1), (192, 1), (205, 1), (214, 1)], 0⟩,
  -- 174 matrix[465] upper · Q9ProfileRows.opposite_degree(true, 9) [equality, left ≤ right]
  ⟨[(57, 3), (89, -1), (167, -1), (192, -1), (205, -1), (214, -1)], 0⟩,
  -- 175 matrix[466] upper · Q9ProfileRows.edge_source(true, 9, 0)
  ⟨[(25, -1), (196, 1)], 0⟩,
  -- 176 matrix[471] upper · Q9ProfileRows.edge_target(true, 9, 1)
  ⟨[(59, -1), (197, 1)], 0⟩,
  -- 177 matrix[482] lower · Q9ProfileRows.chosen_degree(true, 10) [equality, right ≤ left]
  ⟨[(26, -3), (90, 1), (200, 1), (201, 1), (202, 1), (203, 1)], 0⟩,
  -- 178 matrix[482] upper · Q9ProfileRows.chosen_degree(true, 10) [equality, left ≤ right]
  ⟨[(26, 3), (90, -1), (200, -1), (201, -1), (202, -1), (203, -1)], 0⟩,
  -- 179 matrix[483] lower · Q9ProfileRows.opposite_degree(true, 10) [equality, right ≤ left]
  ⟨[(58, -3), (90, 1), (171, 1), (193, 1), (204, 1), (218, 1)], 0⟩,
  -- 180 matrix[483] upper · Q9ProfileRows.opposite_degree(true, 10) [equality, left ≤ right]
  ⟨[(58, 3), (90, -1), (171, -1), (193, -1), (204, -1), (218, -1)], 0⟩,
  -- 181 matrix[485] upper · Q9ProfileRows.edge_target(true, 10, 0)
  ⟨[(59, -1), (200, 1)], 0⟩,
  -- 182 matrix[488] upper · Q9ProfileRows.edge_source(true, 10, 1)
  ⟨[(26, -1), (201, 1)], 0⟩,
  -- 183 matrix[500] lower · Q9ProfileRows.chosen_degree(true, 11) [equality, right ≤ left]
  ⟨[(27, -3), (91, 1), (204, 1), (205, 1), (206, 1), (207, 1)], 0⟩,
  -- 184 matrix[501] upper · Q9ProfileRows.opposite_degree(true, 11) [equality, left ≤ right]
  ⟨[(59, 3), (91, -1), (175, -1), (197, -1), (200, -1), (222, -1)], 0⟩,
  -- 185 matrix[502] upper · Q9ProfileRows.edge_source(true, 11, 0)
  ⟨[(27, -1), (204, 1)], 0⟩,
  -- 186 matrix[506] upper · Q9ProfileRows.edge_source(true, 11, 1)
  ⟨[(27, -1), (205, 1)], 0⟩,
  -- 187 matrix[510] upper · Q9ProfileRows.edge_source(true, 11, 2)
  ⟨[(27, -1), (206, 1)], 0⟩,
  -- 188 matrix[514] upper · Q9ProfileRows.edge_source(true, 11, 3)
  ⟨[(27, -1), (207, 1)], 0⟩,
  -- 189 matrix[518] lower · Q9ProfileRows.chosen_degree(true, 12) [equality, right ≤ left]
  ⟨[(28, -3), (92, 1), (208, 1), (209, 1), (210, 1), (211, 1)], 0⟩,
  -- 190 matrix[518] upper · Q9ProfileRows.chosen_degree(true, 12) [equality, left ≤ right]
  ⟨[(28, 3), (92, -1), (208, -1), (209, -1), (210, -1), (211, -1)], 0⟩,
  -- 191 matrix[519] lower · Q9ProfileRows.opposite_degree(true, 12) [equality, right ≤ left]
  ⟨[(60, -3), (92, 1), (179, 1), (194, 1), (212, 1), (217, 1)], 0⟩,
  -- 192 matrix[519] upper · Q9ProfileRows.opposite_degree(true, 12) [equality, left ≤ right]
  ⟨[(60, 3), (92, -1), (179, -1), (194, -1), (212, -1), (217, -1)], 0⟩,
  -- 193 matrix[528] upper · Q9ProfileRows.edge_source(true, 12, 2)
  ⟨[(28, -1), (210, 1)], 0⟩,
  -- 194 matrix[536] lower · Q9ProfileRows.chosen_degree(true, 13) [equality, right ≤ left]
  ⟨[(29, -3), (93, 1), (212, 1), (213, 1), (214, 1), (215, 1)], 0⟩,
  -- 195 matrix[536] upper · Q9ProfileRows.chosen_degree(true, 13) [equality, left ≤ right]
  ⟨[(29, 3), (93, -1), (212, -1), (213, -1), (214, -1), (215, -1)], 0⟩,
  -- 196 matrix[537] lower · Q9ProfileRows.opposite_degree(true, 13) [equality, right ≤ left]
  ⟨[(61, -3), (93, 1), (183, 1), (198, 1), (208, 1), (221, 1)], 0⟩,
  -- 197 matrix[537] upper · Q9ProfileRows.opposite_degree(true, 13) [equality, left ≤ right]
  ⟨[(61, 3), (93, -1), (183, -1), (198, -1), (208, -1), (221, -1)], 0⟩,
  -- 198 matrix[543] upper · Q9ProfileRows.edge_target(true, 13, 1)
  ⟨[(63, -1), (213, 1)], 0⟩,
  -- 199 matrix[547] upper · Q9ProfileRows.edge_target(true, 13, 2)
  ⟨[(57, -1), (214, 1)], 0⟩,
  -- 200 matrix[554] lower · Q9ProfileRows.chosen_degree(true, 14) [equality, right ≤ left]
  ⟨[(30, -3), (94, 1), (216, 1), (217, 1), (218, 1), (219, 1)], 0⟩,
  -- 201 matrix[554] upper · Q9ProfileRows.chosen_degree(true, 14) [equality, left ≤ right]
  ⟨[(30, 3), (94, -1), (216, -1), (217, -1), (218, -1), (219, -1)], 0⟩,
  -- 202 matrix[555] lower · Q9ProfileRows.opposite_degree(true, 14) [equality, right ≤ left]
  ⟨[(62, -3), (94, 1), (187, 1), (202, 1), (209, 1), (220, 1)], 0⟩,
  -- 203 matrix[555] upper · Q9ProfileRows.opposite_degree(true, 14) [equality, left ≤ right]
  ⟨[(62, 3), (94, -1), (187, -1), (202, -1), (209, -1), (220, -1)], 0⟩,
  -- 204 matrix[557] upper · Q9ProfileRows.edge_target(true, 14, 0)
  ⟨[(63, -1), (216, 1)], 0⟩,
  -- 205 matrix[565] upper · Q9ProfileRows.edge_target(true, 14, 2)
  ⟨[(58, -1), (218, 1)], 0⟩,
  -- 206 matrix[572] lower · Q9ProfileRows.chosen_degree(true, 15) [equality, right ≤ left]
  ⟨[(31, -3), (95, 1), (220, 1), (221, 1), (222, 1), (223, 1)], 0⟩,
  -- 207 matrix[573] upper · Q9ProfileRows.opposite_degree(true, 15) [equality, left ≤ right]
  ⟨[(63, 3), (95, -1), (191, -1), (206, -1), (213, -1), (216, -1)], 0⟩,
  -- 208 matrix[583] upper · Q9ProfileRows.edge_target(true, 15, 2)
  ⟨[(59, -1), (222, 1)], 0⟩,
  -- 209 matrix[590] lower · Q9ProfileRows.direction_sum() [equality, right ≤ left]
  ⟨[(224, -1), (225, -1)], -43⟩,
  -- 210 matrix[591] upper · Q9ProfileRows.total_cap(0)
  ⟨[(0, 1), (16, 1), (32, 1), (48, 1)], 17⟩,
  -- 211 matrix[592] upper · Q9ProfileRows.exposed_joint_cap(true, 0)
  ⟨[(0, 2), (16, 2), (32, 1), (48, 1)], 29⟩,
  -- 212 matrix[594] upper · Q9ProfileRows.total_cap(1)
  ⟨[(1, 1), (17, 1), (33, 1), (49, 1)], 17⟩,
  -- 213 matrix[597] upper · Q9ProfileRows.total_cap(2)
  ⟨[(2, 1), (18, 1), (34, 1), (50, 1)], 17⟩,
  -- 214 matrix[601] upper · Q9ProfileRows.mixed_one_hot(3) [equality, left ≤ right]
  ⟨[(226, 1), (227, 1), (228, 1), (229, 1), (230, 1), (231, 1), (232, 1), (233, 1), (234, 1), (235, 1)], 1⟩,
  -- 215 matrix[602] upper · Q9ProfileRows.mixed_chosen(false, 3) [equality, left ≤ right]
  ⟨[(3, 1), (226, -1), (227, -1), (228, -1), (229, -1), (230, -1), (231, -2), (232, -2), (233, -3), (234, -4), (235, -5)], 0⟩,
  -- 216 matrix[603] upper · Q9ProfileRows.mixed_chosen(true, 3) [equality, left ≤ right]
  ⟨[(19, 1), (226, -1), (227, -2), (228, -3), (229, -4), (230, -5), (231, -1), (232, -2), (233, -1), (234, -1), (235, -1)], 0⟩,
  -- 217 matrix[604] upper · Q9ProfileRows.mixed_opposite_cap(3)
  ⟨[(35, 1), (51, 1), (226, -15), (227, -14), (228, -13), (229, -11), (230, -9), (231, -14), (232, -13), (233, -13), (234, -11), (235, -9)], 0⟩,
  -- 218 matrix[605] upper · Q9ProfileRows.total_cap(4)
  ⟨[(4, 1), (20, 1), (36, 1), (52, 1)], 17⟩,
  -- 219 matrix[606] upper · Q9ProfileRows.exposed_joint_cap(true, 4)
  ⟨[(4, 2), (20, 2), (36, 1), (52, 1)], 29⟩,
  -- 220 matrix[609] upper · Q9ProfileRows.mixed_one_hot(5) [equality, left ≤ right]
  ⟨[(236, 1), (237, 1), (238, 1), (239, 1), (240, 1), (241, 1), (242, 1), (243, 1), (244, 1), (245, 1)], 1⟩,
  -- 221 matrix[610] upper · Q9ProfileRows.mixed_chosen(false, 5) [equality, left ≤ right]
  ⟨[(5, 1), (236, -1), (237, -1), (238, -1), (239, -1), (240, -1), (241, -2), (242, -2), (243, -3), (244, -4), (245, -5)], 0⟩,
  -- 222 matrix[611] upper · Q9ProfileRows.mixed_chosen(true, 5) [equality, left ≤ right]
  ⟨[(21, 1), (236, -1), (237, -2), (238, -3), (239, -4), (240, -5), (241, -1), (242, -2), (243, -1), (244, -1), (245, -1)], 0⟩,
  -- 223 matrix[612] upper · Q9ProfileRows.mixed_opposite_cap(5)
  ⟨[(37, 1), (53, 1), (236, -15), (237, -14), (238, -13), (239, -11), (240, -9), (241, -14), (242, -13), (243, -13), (244, -11), (245, -9)], 0⟩,
  -- 224 matrix[614] upper · Q9ProfileRows.mixed_one_hot(6) [equality, left ≤ right]
  ⟨[(246, 1), (247, 1), (248, 1), (249, 1), (250, 1), (251, 1), (252, 1), (253, 1), (254, 1), (255, 1)], 1⟩,
  -- 225 matrix[615] upper · Q9ProfileRows.mixed_chosen(false, 6) [equality, left ≤ right]
  ⟨[(6, 1), (246, -1), (247, -1), (248, -1), (249, -1), (250, -1), (251, -2), (252, -2), (253, -3), (254, -4), (255, -5)], 0⟩,
  -- 226 matrix[616] upper · Q9ProfileRows.mixed_chosen(true, 6) [equality, left ≤ right]
  ⟨[(22, 1), (246, -1), (247, -2), (248, -3), (249, -4), (250, -5), (251, -1), (252, -2), (253, -1), (254, -1), (255, -1)], 0⟩,
  -- 227 matrix[617] upper · Q9ProfileRows.mixed_opposite_cap(6)
  ⟨[(38, 1), (54, 1), (246, -15), (247, -14), (248, -13), (249, -11), (250, -9), (251, -14), (252, -13), (253, -13), (254, -11), (255, -9)], 0⟩,
  -- 228 matrix[618] upper · Q9ProfileRows.total_cap(7)
  ⟨[(7, 1), (23, 1), (39, 1), (55, 1)], 17⟩,
  -- 229 matrix[622] upper · Q9ProfileRows.mixed_one_hot(8) [equality, left ≤ right]
  ⟨[(256, 1), (257, 1), (258, 1), (259, 1), (260, 1), (261, 1), (262, 1), (263, 1), (264, 1), (265, 1)], 1⟩,
  -- 230 matrix[623] upper · Q9ProfileRows.mixed_chosen(false, 8) [equality, left ≤ right]
  ⟨[(8, 1), (256, -1), (257, -1), (258, -1), (259, -1), (260, -1), (261, -2), (262, -2), (263, -3), (264, -4), (265, -5)], 0⟩,
  -- 231 matrix[624] upper · Q9ProfileRows.mixed_chosen(true, 8) [equality, left ≤ right]
  ⟨[(24, 1), (256, -1), (257, -2), (258, -3), (259, -4), (260, -5), (261, -1), (262, -2), (263, -1), (264, -1), (265, -1)], 0⟩,
  -- 232 matrix[625] upper · Q9ProfileRows.mixed_opposite_cap(8)
  ⟨[(40, 1), (56, 1), (256, -15), (257, -14), (258, -13), (259, -11), (260, -9), (261, -14), (262, -13), (263, -13), (264, -11), (265, -9)], 0⟩,
  -- 233 matrix[627] upper · Q9ProfileRows.mixed_one_hot(9) [equality, left ≤ right]
  ⟨[(266, 1), (267, 1), (268, 1), (269, 1), (270, 1), (271, 1), (272, 1), (273, 1), (274, 1), (275, 1)], 1⟩,
  -- 234 matrix[628] upper · Q9ProfileRows.mixed_chosen(false, 9) [equality, left ≤ right]
  ⟨[(9, 1), (266, -1), (267, -1), (268, -1), (269, -1), (270, -1), (271, -2), (272, -2), (273, -3), (274, -4), (275, -5)], 0⟩,
  -- 235 matrix[629] upper · Q9ProfileRows.mixed_chosen(true, 9) [equality, left ≤ right]
  ⟨[(25, 1), (266, -1), (267, -2), (268, -3), (269, -4), (270, -5), (271, -1), (272, -2), (273, -1), (274, -1), (275, -1)], 0⟩,
  -- 236 matrix[630] upper · Q9ProfileRows.mixed_opposite_cap(9)
  ⟨[(41, 1), (57, 1), (266, -15), (267, -14), (268, -13), (269, -11), (270, -9), (271, -14), (272, -13), (273, -13), (274, -11), (275, -9)], 0⟩,
  -- 237 matrix[632] upper · Q9ProfileRows.mixed_one_hot(10) [equality, left ≤ right]
  ⟨[(276, 1), (277, 1), (278, 1), (279, 1), (280, 1), (281, 1), (282, 1), (283, 1), (284, 1), (285, 1)], 1⟩,
  -- 238 matrix[633] upper · Q9ProfileRows.mixed_chosen(false, 10) [equality, left ≤ right]
  ⟨[(10, 1), (276, -1), (277, -1), (278, -1), (279, -1), (280, -1), (281, -2), (282, -2), (283, -3), (284, -4), (285, -5)], 0⟩,
  -- 239 matrix[634] upper · Q9ProfileRows.mixed_chosen(true, 10) [equality, left ≤ right]
  ⟨[(26, 1), (276, -1), (277, -2), (278, -3), (279, -4), (280, -5), (281, -1), (282, -2), (283, -1), (284, -1), (285, -1)], 0⟩,
  -- 240 matrix[635] upper · Q9ProfileRows.mixed_opposite_cap(10)
  ⟨[(42, 1), (58, 1), (276, -15), (277, -14), (278, -13), (279, -11), (280, -9), (281, -14), (282, -13), (283, -13), (284, -11), (285, -9)], 0⟩,
  -- 241 matrix[636] upper · Q9ProfileRows.total_cap(11)
  ⟨[(11, 1), (27, 1), (43, 1), (59, 1)], 17⟩,
  -- 242 matrix[640] upper · Q9ProfileRows.mixed_one_hot(12) [equality, left ≤ right]
  ⟨[(286, 1), (287, 1), (288, 1), (289, 1), (290, 1), (291, 1), (292, 1), (293, 1), (294, 1), (295, 1)], 1⟩,
  -- 243 matrix[641] upper · Q9ProfileRows.mixed_chosen(false, 12) [equality, left ≤ right]
  ⟨[(12, 1), (286, -1), (287, -1), (288, -1), (289, -1), (290, -1), (291, -2), (292, -2), (293, -3), (294, -4), (295, -5)], 0⟩,
  -- 244 matrix[642] upper · Q9ProfileRows.mixed_chosen(true, 12) [equality, left ≤ right]
  ⟨[(28, 1), (286, -1), (287, -2), (288, -3), (289, -4), (290, -5), (291, -1), (292, -2), (293, -1), (294, -1), (295, -1)], 0⟩,
  -- 245 matrix[643] upper · Q9ProfileRows.mixed_opposite_cap(12)
  ⟨[(44, 1), (60, 1), (286, -15), (287, -14), (288, -13), (289, -11), (290, -9), (291, -14), (292, -13), (293, -13), (294, -11), (295, -9)], 0⟩,
  -- 246 matrix[644] upper · Q9ProfileRows.total_cap(13)
  ⟨[(13, 1), (29, 1), (45, 1), (61, 1)], 17⟩,
  -- 247 matrix[647] upper · Q9ProfileRows.total_cap(14)
  ⟨[(14, 1), (30, 1), (46, 1), (62, 1)], 17⟩,
  -- 248 matrix[651] upper · Q9ProfileRows.mixed_one_hot(15) [equality, left ≤ right]
  ⟨[(296, 1), (297, 1), (298, 1), (299, 1), (300, 1), (301, 1), (302, 1), (303, 1), (304, 1), (305, 1)], 1⟩,
  -- 249 matrix[652] upper · Q9ProfileRows.mixed_chosen(false, 15) [equality, left ≤ right]
  ⟨[(15, 1), (296, -1), (297, -1), (298, -1), (299, -1), (300, -1), (301, -2), (302, -2), (303, -3), (304, -4), (305, -5)], 0⟩,
  -- 250 matrix[653] upper · Q9ProfileRows.mixed_chosen(true, 15) [equality, left ≤ right]
  ⟨[(31, 1), (296, -1), (297, -2), (298, -3), (299, -4), (300, -5), (301, -1), (302, -2), (303, -1), (304, -1), (305, -1)], 0⟩,
  -- 251 matrix[654] upper · Q9ProfileRows.mixed_opposite_cap(15)
  ⟨[(47, 1), (63, 1), (296, -15), (297, -14), (298, -13), (299, -11), (300, -9), (301, -14), (302, -13), (303, -13), (304, -11), (305, -9)], 0⟩,
  -- 252 matrix[655] upper · Q9ProfileRows.exposure_link(false, 11, 1)
  ⟨[(270, 1), (306, -1)], 0⟩,
  -- 253 matrix[657] upper · Q9ProfileRows.exposure_link(false, 11, 3)
  ⟨[(230, 1), (306, -1)], 0⟩,
  -- 254 matrix[659] upper · Q9ProfileRows.exposure_cap(false, 11)
  ⟨[(11, 1), (306, 6)], 14⟩,
  -- 255 matrix[661] upper · Q9ProfileRows.exposure_link(false, 7, 1)
  ⟨[(240, 1), (307, -1)], 0⟩,
  -- 256 matrix[663] upper · Q9ProfileRows.exposure_link(false, 7, 3)
  ⟨[(300, 1), (307, -1)], 0⟩,
  -- 257 matrix[664] upper · Q9ProfileRows.exposure_cap(false, 7)
  ⟨[(7, 1), (307, 6)], 14⟩,
  -- 258 matrix[665] upper · Q9ProfileRows.exposure_link(true, 0, 3)
  ⟨[(265, 1), (308, -1)], 0⟩,
  -- 259 matrix[666] upper · Q9ProfileRows.exposure_cap(true, 0)
  ⟨[(16, 1), (308, 6)], 14⟩,
  -- 260 matrix[667] upper · Q9ProfileRows.exposure_link(true, 1, 3)
  ⟨[(275, 1), (309, -1)], 0⟩,
  -- 261 matrix[668] upper · Q9ProfileRows.exposure_link(true, 1, 1)
  ⟨[(235, 1), (309, -1)], 0⟩,
  -- 262 matrix[669] upper · Q9ProfileRows.exposure_link(true, 1, 2)
  ⟨[(245, 1), (309, -1)], 0⟩,
  -- 263 matrix[670] upper · Q9ProfileRows.exposure_cap(true, 1)
  ⟨[(17, 1), (309, 6)], 14⟩,
  -- 264 matrix[671] upper · Q9ProfileRows.exposure_link(true, 2, 3)
  ⟨[(285, 1), (310, -1)], 0⟩,
  -- 265 matrix[672] upper · Q9ProfileRows.exposure_link(true, 2, 0)
  ⟨[(235, 1), (310, -1)], 0⟩,
  -- 266 matrix[673] upper · Q9ProfileRows.exposure_link(true, 2, 2)
  ⟨[(255, 1), (310, -1)], 0⟩,
  -- 267 matrix[674] upper · Q9ProfileRows.exposure_cap(true, 2)
  ⟨[(18, 1), (310, 6)], 14⟩,
  -- 268 matrix[675] upper · Q9ProfileRows.exposure_link(true, 4, 3)
  ⟨[(295, 1), (311, -1)], 0⟩,
  -- 269 matrix[676] upper · Q9ProfileRows.exposure_link(true, 4, 0)
  ⟨[(245, 1), (311, -1)], 0⟩,
  -- 270 matrix[677] upper · Q9ProfileRows.exposure_link(true, 4, 1)
  ⟨[(255, 1), (311, -1)], 0⟩,
  -- 271 matrix[678] upper · Q9ProfileRows.exposure_cap(true, 4)
  ⟨[(20, 1), (311, 6)], 14⟩,
  -- 272 matrix[679] upper · Q9ProfileRows.exposure_link(true, 13, 2)
  ⟨[(275, 1), (312, -1)], 0⟩,
  -- 273 matrix[680] upper · Q9ProfileRows.exposure_link(true, 13, 0)
  ⟨[(295, 1), (312, -1)], 0⟩,
  -- 274 matrix[681] upper · Q9ProfileRows.exposure_link(true, 13, 3)
  ⟨[(245, 1), (312, -1)], 0⟩,
  -- 275 matrix[682] upper · Q9ProfileRows.exposure_link(true, 13, 1)
  ⟨[(305, 1), (312, -1)], 0⟩,
  -- 276 matrix[683] upper · Q9ProfileRows.exposure_cap(true, 13)
  ⟨[(29, 1), (312, 6)], 14⟩,
  -- 277 matrix[684] upper · Q9ProfileRows.exposure_link(true, 14, 2)
  ⟨[(285, 1), (313, -1)], 0⟩,
  -- 278 matrix[685] upper · Q9ProfileRows.exposure_link(true, 14, 1)
  ⟨[(295, 1), (313, -1)], 0⟩,
  -- 279 matrix[686] upper · Q9ProfileRows.exposure_link(true, 14, 3)
  ⟨[(255, 1), (313, -1)], 0⟩,
  -- 280 matrix[687] upper · Q9ProfileRows.exposure_link(true, 14, 0)
  ⟨[(305, 1), (313, -1)], 0⟩,
  -- 281 matrix[688] upper · Q9ProfileRows.exposure_cap(true, 14)
  ⟨[(30, 1), (313, 6)], 14⟩,
  -- 282 matrix[689] upper · Q9ProfileRows.midpoint_caps.1(7, 1, 3, 2, 1)
  ⟨[(7, 1), (17, 1), (35, 1), (51, 1)], 32⟩,
  -- 283 matrix[693] upper · Q9ProfileRows.midpoint_caps.1(7, 4, 5, 1, 0)
  ⟨[(7, 1), (20, 1), (37, 1), (53, 1)], 32⟩,
  -- 284 matrix[694] upper · Q9ProfileRows.midpoint_caps.1(7, 4, 6, 0, 1)
  ⟨[(7, 1), (20, 1), (38, 1), (54, 1)], 32⟩,
  -- 285 matrix[700] upper · Q9ProfileRows.midpoint_caps.1(11, 1, 3, 3, 1)
  ⟨[(11, 1), (17, 1), (35, 1), (51, 1)], 32⟩,
  -- 286 matrix[702] upper · Q9ProfileRows.midpoint_caps.1(11, 2, 3, 3, 0)
  ⟨[(11, 1), (18, 1), (35, 1), (51, 1)], 32⟩,
  -- 287 matrix[707] upper · Q9ProfileRows.midpoint_caps.2(11, 1, 9, 1, 3)
  ⟨[(1, 2), (9, 2), (11, 2), (17, 2), (25, 2), (27, 2), (33, 1), (41, 1), (43, 1), (49, 1), (57, 1), (59, 1)], 76⟩,
  -- 288 matrix[708] upper · Q9ProfileRows.midpoint_caps.2(11, 1, 3, 3, 1)
  ⟨[(1, 2), (3, 2), (11, 2), (17, 2), (19, 2), (27, 2), (33, 1), (35, 1), (43, 1), (49, 1), (51, 1), (59, 1)], 76⟩,
  -- 289 matrix[709] upper · Q9ProfileRows.midpoint_caps.2(11, 2, 10, 0, 3)
  ⟨[(2, 2), (10, 2), (11, 2), (18, 2), (26, 2), (27, 2), (34, 1), (42, 1), (43, 1), (50, 1), (58, 1), (59, 1)], 76⟩,
  -- 290 matrix[711] upper · Q9ProfileRows.midpoint_caps.2(11, 13, 9, 1, 2)
  ⟨[(9, 2), (11, 2), (13, 2), (25, 2), (27, 2), (29, 2), (41, 1), (43, 1), (45, 1), (57, 1), (59, 1), (61, 1)], 76⟩,
  -- 291 matrix[712] upper · Q9ProfileRows.midpoint_caps.2(11, 13, 15, 2, 1)
  ⟨[(11, 2), (13, 2), (15, 2), (27, 2), (29, 2), (31, 2), (43, 1), (45, 1), (47, 1), (59, 1), (61, 1), (63, 1)], 76⟩,
  -- 292 matrix[713] upper · Q9ProfileRows.midpoint_caps.2(11, 14, 10, 0, 2)
  ⟨[(10, 2), (11, 2), (14, 2), (26, 2), (27, 2), (30, 2), (42, 1), (43, 1), (46, 1), (58, 1), (59, 1), (62, 1)], 76⟩,
  -- 293 matrix[714] upper · Q9ProfileRows.midpoint_caps.2(11, 14, 15, 2, 0)
  ⟨[(11, 2), (14, 2), (15, 2), (27, 2), (30, 2), (31, 2), (43, 1), (46, 1), (47, 1), (59, 1), (62, 1), (63, 1)], 76⟩,
  -- 294 matrix[715] upper · Q9ProfileRows.midpoint_caps.2(7, 1, 3, 2, 1)
  ⟨[(1, 2), (3, 2), (7, 2), (17, 2), (19, 2), (23, 2), (33, 1), (35, 1), (39, 1), (49, 1), (51, 1), (55, 1)], 76⟩,
  -- 295 matrix[716] upper · Q9ProfileRows.midpoint_caps.2(7, 1, 5, 1, 2)
  ⟨[(1, 2), (5, 2), (7, 2), (17, 2), (21, 2), (23, 2), (33, 1), (37, 1), (39, 1), (49, 1), (53, 1), (55, 1)], 76⟩,
  -- 296 matrix[717] upper · Q9ProfileRows.midpoint_caps.2(7, 2, 3, 2, 0)
  ⟨[(2, 2), (3, 2), (7, 2), (18, 2), (19, 2), (23, 2), (34, 1), (35, 1), (39, 1), (50, 1), (51, 1), (55, 1)], 76⟩,
  -- 297 matrix[718] upper · Q9ProfileRows.midpoint_caps.2(7, 2, 6, 0, 2)
  ⟨[(2, 2), (6, 2), (7, 2), (18, 2), (22, 2), (23, 2), (34, 1), (38, 1), (39, 1), (50, 1), (54, 1), (55, 1)], 76⟩,
  -- 298 matrix[719] upper · Q9ProfileRows.midpoint_caps.2(7, 4, 5, 1, 0)
  ⟨[(4, 2), (5, 2), (7, 2), (20, 2), (21, 2), (23, 2), (36, 1), (37, 1), (39, 1), (52, 1), (53, 1), (55, 1)], 76⟩,
  -- 299 matrix[720] upper · Q9ProfileRows.midpoint_caps.2(7, 4, 6, 0, 1)
  ⟨[(4, 2), (6, 2), (7, 2), (20, 2), (22, 2), (23, 2), (36, 1), (38, 1), (39, 1), (52, 1), (54, 1), (55, 1)], 76⟩,
  -- 300 matrix[721] upper · Q9ProfileRows.midpoint_caps.2(7, 13, 5, 1, 3)
  ⟨[(5, 2), (7, 2), (13, 2), (21, 2), (23, 2), (29, 2), (37, 1), (39, 1), (45, 1), (53, 1), (55, 1), (61, 1)], 76⟩,
  -- 301 matrix[722] upper · Q9ProfileRows.midpoint_caps.2(7, 13, 15, 3, 1)
  ⟨[(7, 2), (13, 2), (15, 2), (23, 2), (29, 2), (31, 2), (39, 1), (45, 1), (47, 1), (55, 1), (61, 1), (63, 1)], 76⟩,
  -- 302 matrix[724] upper · Q9ProfileRows.midpoint_caps.2(7, 14, 15, 3, 0)
  ⟨[(7, 2), (14, 2), (15, 2), (23, 2), (30, 2), (31, 2), (39, 1), (46, 1), (47, 1), (55, 1), (62, 1), (63, 1)], 76⟩,
  -- 303 matrix[811] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 7, 0)
  ⟨[(7, 1), (54, 1)], 16⟩,
  -- 304 matrix[814] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 7, 1)
  ⟨[(7, 1), (53, 1)], 16⟩,
  -- 305 matrix[817] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 7, 2)
  ⟨[(7, 1), (51, 1)], 16⟩,
  -- 306 matrix[820] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 7, 3)
  ⟨[(7, 1), (63, 1)], 16⟩,
  -- 307 matrix[859] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 11, 0)
  ⟨[(11, 1), (58, 1)], 16⟩,
  -- 308 matrix[862] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 11, 1)
  ⟨[(11, 1), (57, 1)], 16⟩,
  -- 309 matrix[865] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 11, 2)
  ⟨[(11, 1), (63, 1)], 16⟩,
  -- 310 matrix[868] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 11, 3)
  ⟨[(11, 1), (51, 1)], 16⟩,
  -- 311 matrix[918] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 3)
  ⟨[(51, 1), (226, -9), (227, -9), (228, -9), (229, -9), (230, -9), (231, -8), (232, -8), (233, -7), (234, -3), (235, -3)], 0⟩,
  -- 312 matrix[921] upper · Q9ProfileRows.mixed_free_selector(false, 5)
  ⟨[(5, -3), (69, 1), (245, 3)], 0⟩,
  -- 313 matrix[922] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 5)
  ⟨[(53, 1), (236, -9), (237, -9), (238, -9), (239, -9), (240, -9), (241, -8), (242, -8), (243, -7), (244, -3), (245, -3)], 0⟩,
  -- 314 matrix[925] upper · Q9ProfileRows.mixed_free_selector(false, 6)
  ⟨[(6, -3), (70, 1), (255, 3)], 0⟩,
  -- 315 matrix[926] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 6)
  ⟨[(54, 1), (246, -9), (247, -9), (248, -9), (249, -9), (250, -9), (251, -8), (252, -8), (253, -7), (254, -3), (255, -3)], 0⟩,
  -- 316 matrix[930] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 8)
  ⟨[(56, 1), (256, -9), (257, -9), (258, -9), (259, -9), (260, -9), (261, -8), (262, -8), (263, -7), (264, -3), (265, -3)], 0⟩,
  -- 317 matrix[934] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 9)
  ⟨[(57, 1), (266, -9), (267, -9), (268, -9), (269, -9), (270, -9), (271, -8), (272, -8), (273, -7), (274, -3), (275, -3)], 0⟩,
  -- 318 matrix[936] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 9)
  ⟨[(41, 2), (73, -1), (275, 32)], 32⟩,
  -- 319 matrix[938] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 10)
  ⟨[(58, 1), (276, -9), (277, -9), (278, -9), (279, -9), (280, -9), (281, -8), (282, -8), (283, -7), (284, -3), (285, -3)], 0⟩,
  -- 320 matrix[940] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 10)
  ⟨[(42, 2), (74, -1), (285, 32)], 32⟩,
  -- 321 matrix[942] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 12)
  ⟨[(60, 1), (286, -9), (287, -9), (288, -9), (289, -9), (290, -9), (291, -8), (292, -8), (293, -7), (294, -3), (295, -3)], 0⟩,
  -- 322 matrix[943] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and free_upper/eval_nonneg(false, 12)
  ⟨[(44, -2), (76, 1), (295, 48)], 48⟩,
  -- 323 matrix[946] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 15)
  ⟨[(63, 1), (296, -9), (297, -9), (298, -9), (299, -9), (300, -9), (301, -8), (302, -8), (303, -7), (304, -3), (305, -3)], 0⟩,
  -- 324 matrix[950] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.2(false, 11, 0)
  ⟨[(11, 2), (43, 1), (59, 2)], 29⟩,
  -- 325 matrix[952] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.2(false, 7, 0)
  ⟨[(7, 2), (39, 1), (55, 2)], 29⟩,
  -- 326 matrix[964] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 0, 3)
  ⟨[(16, 1), (40, 1)], 16⟩,
  -- 327 matrix[965] upper · Q9ProfileRows.edge_overlap(true, 1, 0)
  ⟨[(17, 1), (48, 1), (164, -1)], 16⟩,
  -- 328 matrix[970] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 1, 1)
  ⟨[(17, 1), (35, 1)], 16⟩,
  -- 329 matrix[979] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 2, 0)
  ⟨[(18, 1), (35, 1)], 16⟩,
  -- 330 matrix[980] upper · Q9ProfileRows.edge_overlap(true, 2, 1)
  ⟨[(18, 1), (48, 1), (169, -1)], 16⟩,
  -- 331 matrix[1003] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 4, 0)
  ⟨[(20, 1), (37, 1)], 16⟩,
  -- 332 matrix[1007] upper · Q9ProfileRows.edge_overlap(true, 4, 2)
  ⟨[(20, 1), (48, 1), (178, -1)], 16⟩,
  -- 333 matrix[1109] upper · Q9ProfileRows.edge_overlap(true, 13, 0)
  ⟨[(29, 1), (60, 1), (212, -1)], 16⟩,
  -- 334 matrix[1114] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 13, 1)
  ⟨[(29, 1), (47, 1)], 16⟩,
  -- 335 matrix[1117] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 13, 2)
  ⟨[(29, 1), (41, 1)], 16⟩,
  -- 336 matrix[1118] upper · Q9ProfileRows.edge_overlap(true, 13, 3)
  ⟨[(29, 1), (53, 1), (215, -1)], 16⟩,
  -- 337 matrix[1123] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 14, 0)
  ⟨[(30, 1), (47, 1)], 16⟩,
  -- 338 matrix[1124] upper · Q9ProfileRows.edge_overlap(true, 14, 1)
  ⟨[(30, 1), (60, 1), (217, -1)], 16⟩,
  -- 339 matrix[1129] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 14, 2)
  ⟨[(30, 1), (42, 1)], 16⟩,
  -- 340 matrix[1130] upper · Q9ProfileRows.edge_overlap(true, 14, 3)
  ⟨[(30, 1), (54, 1), (219, -1)], 16⟩,
  -- 341 matrix[1132] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 14, 3)
  ⟨[(30, 1), (38, 1)], 16⟩,
  -- 342 matrix[1145] upper · Q9ProfileRows.mixed_free_selector(true, 3)
  ⟨[(19, -3), (83, 1), (230, 3)], 0⟩,
  -- 343 matrix[1149] upper · Q9ProfileRows.mixed_free_selector(true, 5)
  ⟨[(21, -3), (85, 1), (240, 3)], 0⟩,
  -- 344 matrix[1156] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 6)
  ⟨[(54, 2), (86, -1), (250, 32)], 32⟩,
  -- 345 matrix[1157] upper · Q9ProfileRows.mixed_free_selector(true, 8)
  ⟨[(24, -3), (88, 1), (260, 3)], 0⟩,
  -- 346 matrix[1160] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 8)
  ⟨[(56, 2), (88, -1), (260, 32)], 32⟩,
  -- 347 matrix[1161] upper · Q9ProfileRows.mixed_free_selector(true, 9)
  ⟨[(25, -3), (89, 1), (270, 3)], 0⟩,
  -- 348 matrix[1164] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 9)
  ⟨[(57, 2), (89, -1), (270, 32)], 32⟩,
  -- 349 matrix[1169] upper · Q9ProfileRows.mixed_free_selector(true, 12)
  ⟨[(28, -3), (92, 1), (290, 3)], 0⟩,
  -- 350 matrix[1172] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 12)
  ⟨[(60, 2), (92, -1), (290, 32)], 32⟩,
  -- 351 matrix[1173] upper · Q9ProfileRows.mixed_free_selector(true, 15)
  ⟨[(31, -3), (95, 1), (300, 3)], 0⟩,
  -- 352 matrix[1178] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.1(true, 0, 3)
  ⟨[(16, 5), (80, 1)], 74⟩,
  -- 353 matrix[1186] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.1(true, 13, 0)
  ⟨[(29, 5), (93, 1)], 74⟩,
  -- 354 matrix[1187] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.2(true, 13, 0)
  ⟨[(29, 2), (45, 2), (61, 1)], 29⟩,
  -- 355 matrix[1188] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.1(true, 14, 0)
  ⟨[(30, 5), (94, 1)], 74⟩,
  -- 356 matrix[1189] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.2(true, 14, 0)
  ⟨[(30, 2), (46, 2), (62, 1)], 29⟩,
  -- 357 root lower column 12 · Q9ProfileRows.chosen_lower_mixed for .chosen false 12
  ⟨[(12, -1)], -1⟩,
  -- 358 root lower column 19 · Q9ProfileRows.chosen_lower_mixed for .chosen true 3
  ⟨[(19, -1)], -1⟩,
  -- 359 root lower column 23 · Q9ProfileRows.eval_nonneg for .chosen true 7
  ⟨[(23, -1)], 0⟩,
  -- 360 root lower column 25 · Q9ProfileRows.chosen_lower_mixed for .chosen true 9
  ⟨[(25, -1)], -1⟩,
  -- 361 root lower column 26 · Q9ProfileRows.chosen_lower_mixed for .chosen true 10
  ⟨[(26, -1)], -1⟩,
  -- 362 root lower column 27 · Q9ProfileRows.eval_nonneg for .chosen true 11
  ⟨[(27, -1)], 0⟩,
  -- 363 root lower column 31 · Q9ProfileRows.chosen_lower_mixed for .chosen true 15
  ⟨[(31, -1)], -1⟩,
  -- 364 root lower column 32 · Q9ProfileRows.eval_nonneg for .opposite false 0
  ⟨[(32, -1)], 0⟩,
  -- 365 root lower column 33 · Q9ProfileRows.eval_nonneg for .opposite false 1
  ⟨[(33, -1)], 0⟩,
  -- 366 root lower column 34 · Q9ProfileRows.eval_nonneg for .opposite false 2
  ⟨[(34, -1)], 0⟩,
  -- 367 root lower column 36 · Q9ProfileRows.eval_nonneg for .opposite false 4
  ⟨[(36, -1)], 0⟩,
  -- 368 root lower column 45 · Q9ProfileRows.eval_nonneg for .opposite false 13
  ⟨[(45, -1)], 0⟩,
  -- 369 root lower column 46 · Q9ProfileRows.eval_nonneg for .opposite false 14
  ⟨[(46, -1)], 0⟩,
  -- 370 root lower column 55 · Q9ProfileRows.eval_nonneg for .opposite true 7
  ⟨[(55, -1)], 0⟩,
  -- 371 root lower column 59 · Q9ProfileRows.eval_nonneg for .opposite true 11
  ⟨[(59, -1)], 0⟩,
  -- 372 root lower column 64 · Q9ProfileRows.eval_nonneg for .free false 0
  ⟨[(64, -1)], 0⟩,
  -- 373 root lower column 65 · Q9ProfileRows.eval_nonneg for .free false 1
  ⟨[(65, -1)], 0⟩,
  -- 374 root lower column 66 · Q9ProfileRows.eval_nonneg for .free false 2
  ⟨[(66, -1)], 0⟩,
  -- 375 root lower column 68 · Q9ProfileRows.eval_nonneg for .free false 4
  ⟨[(68, -1)], 0⟩,
  -- 376 root lower column 77 · Q9ProfileRows.eval_nonneg for .free false 13
  ⟨[(77, -1)], 0⟩,
  -- 377 root lower column 78 · Q9ProfileRows.eval_nonneg for .free false 14
  ⟨[(78, -1)], 0⟩,
  -- 378 root lower column 100 · Q9ProfileRows.eval_nonneg for .edge false 1 0
  ⟨[(100, -1)], 0⟩,
  -- 379 root lower column 101 · Q9ProfileRows.eval_nonneg for .edge false 1 1
  ⟨[(101, -1)], 0⟩,
  -- 380 root lower column 104 · Q9ProfileRows.eval_nonneg for .edge false 2 0
  ⟨[(104, -1)], 0⟩,
  -- 381 root lower column 105 · Q9ProfileRows.eval_nonneg for .edge false 2 1
  ⟨[(105, -1)], 0⟩,
  -- 382 root lower column 107 · Q9ProfileRows.eval_nonneg for .edge false 2 3
  ⟨[(107, -1)], 0⟩,
  -- 383 root lower column 110 · Q9ProfileRows.eval_nonneg for .edge false 3 2
  ⟨[(110, -1)], 0⟩,
  -- 384 root lower column 114 · Q9ProfileRows.eval_nonneg for .edge false 4 2
  ⟨[(114, -1)], 0⟩,
  -- 385 root lower column 115 · Q9ProfileRows.eval_nonneg for .edge false 4 3
  ⟨[(115, -1)], 0⟩,
  -- 386 root lower column 116 · Q9ProfileRows.eval_nonneg for .edge false 5 0
  ⟨[(116, -1)], 0⟩,
  -- 387 root lower column 117 · Q9ProfileRows.eval_nonneg for .edge false 5 1
  ⟨[(117, -1)], 0⟩,
  -- 388 root lower column 118 · Q9ProfileRows.eval_nonneg for .edge false 5 2
  ⟨[(118, -1)], 0⟩,
  -- 389 root lower column 119 · Q9ProfileRows.eval_nonneg for .edge false 5 3
  ⟨[(119, -1)], 0⟩,
  -- 390 root lower column 120 · Q9ProfileRows.eval_nonneg for .edge false 6 0
  ⟨[(120, -1)], 0⟩,
  -- 391 root lower column 121 · Q9ProfileRows.eval_nonneg for .edge false 6 1
  ⟨[(121, -1)], 0⟩,
  -- 392 root lower column 122 · Q9ProfileRows.eval_nonneg for .edge false 6 2
  ⟨[(122, -1)], 0⟩,
  -- 393 root lower column 123 · Q9ProfileRows.eval_nonneg for .edge false 6 3
  ⟨[(123, -1)], 0⟩,
  -- 394 root lower column 130 · Q9ProfileRows.eval_nonneg for .edge false 8 2
  ⟨[(130, -1)], 0⟩,
  -- 395 root lower column 131 · Q9ProfileRows.eval_nonneg for .edge false 8 3
  ⟨[(131, -1)], 0⟩,
  -- 396 root lower column 133 · Q9ProfileRows.eval_nonneg for .edge false 9 1
  ⟨[(133, -1)], 0⟩,
  -- 397 root lower column 134 · Q9ProfileRows.eval_nonneg for .edge false 9 2
  ⟨[(134, -1)], 0⟩,
  -- 398 root lower column 135 · Q9ProfileRows.eval_nonneg for .edge false 9 3
  ⟨[(135, -1)], 0⟩,
  -- 399 root lower column 136 · Q9ProfileRows.eval_nonneg for .edge false 10 0
  ⟨[(136, -1)], 0⟩,
  -- 400 root lower column 138 · Q9ProfileRows.eval_nonneg for .edge false 10 2
  ⟨[(138, -1)], 0⟩,
  -- 401 root lower column 139 · Q9ProfileRows.eval_nonneg for .edge false 10 3
  ⟨[(139, -1)], 0⟩,
  -- 402 root lower column 144 · Q9ProfileRows.eval_nonneg for .edge false 12 0
  ⟨[(144, -1)], 0⟩,
  -- 403 root lower column 145 · Q9ProfileRows.eval_nonneg for .edge false 12 1
  ⟨[(145, -1)], 0⟩,
  -- 404 root lower column 147 · Q9ProfileRows.eval_nonneg for .edge false 12 3
  ⟨[(147, -1)], 0⟩,
  -- 405 root lower column 148 · Q9ProfileRows.eval_nonneg for .edge false 13 0
  ⟨[(148, -1)], 0⟩,
  -- 406 root lower column 149 · Q9ProfileRows.eval_nonneg for .edge false 13 1
  ⟨[(149, -1)], 0⟩,
  -- 407 root lower column 150 · Q9ProfileRows.eval_nonneg for .edge false 13 2
  ⟨[(150, -1)], 0⟩,
  -- 408 root lower column 152 · Q9ProfileRows.eval_nonneg for .edge false 14 0
  ⟨[(152, -1)], 0⟩,
  -- 409 root lower column 153 · Q9ProfileRows.eval_nonneg for .edge false 14 1
  ⟨[(153, -1)], 0⟩,
  -- 410 root lower column 154 · Q9ProfileRows.eval_nonneg for .edge false 14 2
  ⟨[(154, -1)], 0⟩,
  -- 411 root lower column 164 · Q9ProfileRows.eval_nonneg for .edge true 1 0
  ⟨[(164, -1)], 0⟩,
  -- 412 root lower column 169 · Q9ProfileRows.eval_nonneg for .edge true 2 1
  ⟨[(169, -1)], 0⟩,
  -- 413 root lower column 172 · Q9ProfileRows.eval_nonneg for .edge true 3 0
  ⟨[(172, -1)], 0⟩,
  -- 414 root lower column 173 · Q9ProfileRows.eval_nonneg for .edge true 3 1
  ⟨[(173, -1)], 0⟩,
  -- 415 root lower column 175 · Q9ProfileRows.eval_nonneg for .edge true 3 3
  ⟨[(175, -1)], 0⟩,
  -- 416 root lower column 178 · Q9ProfileRows.eval_nonneg for .edge true 4 2
  ⟨[(178, -1)], 0⟩,
  -- 417 root lower column 180 · Q9ProfileRows.eval_nonneg for .edge true 5 0
  ⟨[(180, -1)], 0⟩,
  -- 418 root lower column 182 · Q9ProfileRows.eval_nonneg for .edge true 5 2
  ⟨[(182, -1)], 0⟩,
  -- 419 root lower column 183 · Q9ProfileRows.eval_nonneg for .edge true 5 3
  ⟨[(183, -1)], 0⟩,
  -- 420 root lower column 185 · Q9ProfileRows.eval_nonneg for .edge true 6 1
  ⟨[(185, -1)], 0⟩,
  -- 421 root lower column 186 · Q9ProfileRows.eval_nonneg for .edge true 6 2
  ⟨[(186, -1)], 0⟩,
  -- 422 root lower column 187 · Q9ProfileRows.eval_nonneg for .edge true 6 3
  ⟨[(187, -1)], 0⟩,
  -- 423 root lower column 188 · Q9ProfileRows.eval_nonneg for .edge true 7 0
  ⟨[(188, -1)], 0⟩,
  -- 424 root lower column 189 · Q9ProfileRows.eval_nonneg for .edge true 7 1
  ⟨[(189, -1)], 0⟩,
  -- 425 root lower column 190 · Q9ProfileRows.eval_nonneg for .edge true 7 2
  ⟨[(190, -1)], 0⟩,
  -- 426 root lower column 191 · Q9ProfileRows.eval_nonneg for .edge true 7 3
  ⟨[(191, -1)], 0⟩,
  -- 427 root lower column 192 · Q9ProfileRows.eval_nonneg for .edge true 8 0
  ⟨[(192, -1)], 0⟩,
  -- 428 root lower column 194 · Q9ProfileRows.eval_nonneg for .edge true 8 2
  ⟨[(194, -1)], 0⟩,
  -- 429 root lower column 195 · Q9ProfileRows.eval_nonneg for .edge true 8 3
  ⟨[(195, -1)], 0⟩,
  -- 430 root lower column 196 · Q9ProfileRows.eval_nonneg for .edge true 9 0
  ⟨[(196, -1)], 0⟩,
  -- 431 root lower column 197 · Q9ProfileRows.eval_nonneg for .edge true 9 1
  ⟨[(197, -1)], 0⟩,
  -- 432 root lower column 198 · Q9ProfileRows.eval_nonneg for .edge true 9 2
  ⟨[(198, -1)], 0⟩,
  -- 433 root lower column 199 · Q9ProfileRows.eval_nonneg for .edge true 9 3
  ⟨[(199, -1)], 0⟩,
  -- 434 root lower column 200 · Q9ProfileRows.eval_nonneg for .edge true 10 0
  ⟨[(200, -1)], 0⟩,
  -- 435 root lower column 201 · Q9ProfileRows.eval_nonneg for .edge true 10 1
  ⟨[(201, -1)], 0⟩,
  -- 436 root lower column 202 · Q9ProfileRows.eval_nonneg for .edge true 10 2
  ⟨[(202, -1)], 0⟩,
  -- 437 root lower column 203 · Q9ProfileRows.eval_nonneg for .edge true 10 3
  ⟨[(203, -1)], 0⟩,
  -- 438 root lower column 204 · Q9ProfileRows.eval_nonneg for .edge true 11 0
  ⟨[(204, -1)], 0⟩,
  -- 439 root lower column 205 · Q9ProfileRows.eval_nonneg for .edge true 11 1
  ⟨[(205, -1)], 0⟩,
  -- 440 root lower column 206 · Q9ProfileRows.eval_nonneg for .edge true 11 2
  ⟨[(206, -1)], 0⟩,
  -- 441 root lower column 207 · Q9ProfileRows.eval_nonneg for .edge true 11 3
  ⟨[(207, -1)], 0⟩,
  -- 442 root lower column 208 · Q9ProfileRows.eval_nonneg for .edge true 12 0
  ⟨[(208, -1)], 0⟩,
  -- 443 root lower column 209 · Q9ProfileRows.eval_nonneg for .edge true 12 1
  ⟨[(209, -1)], 0⟩,
  -- 444 root lower column 211 · Q9ProfileRows.eval_nonneg for .edge true 12 3
  ⟨[(211, -1)], 0⟩,
  -- 445 root lower column 215 · Q9ProfileRows.eval_nonneg for .edge true 13 3
  ⟨[(215, -1)], 0⟩,
  -- 446 root lower column 217 · Q9ProfileRows.eval_nonneg for .edge true 14 1
  ⟨[(217, -1)], 0⟩,
  -- 447 root lower column 219 · Q9ProfileRows.eval_nonneg for .edge true 14 3
  ⟨[(219, -1)], 0⟩,
  -- 448 root lower column 220 · Q9ProfileRows.eval_nonneg for .edge true 15 0
  ⟨[(220, -1)], 0⟩,
  -- 449 root lower column 221 · Q9ProfileRows.eval_nonneg for .edge true 15 1
  ⟨[(221, -1)], 0⟩,
  -- 450 root lower column 222 · Q9ProfileRows.eval_nonneg for .edge true 15 2
  ⟨[(222, -1)], 0⟩,
  -- 451 root lower column 223 · Q9ProfileRows.eval_nonneg for .edge true 15 3
  ⟨[(223, -1)], 0⟩,
  -- 452 root lower column 224 · Q9ProfileRows.direction_lower for .direction false
  ⟨[(224, -1)], -11⟩,
  -- 453 root lower column 226 · Q9ProfileRows.eval_nonneg for .mix 3 1 1
  ⟨[(226, -1)], 0⟩,
  -- 454 root lower column 227 · Q9ProfileRows.eval_nonneg for .mix 3 1 2
  ⟨[(227, -1)], 0⟩,
  -- 455 root lower column 228 · Q9ProfileRows.eval_nonneg for .mix 3 1 3
  ⟨[(228, -1)], 0⟩,
  -- 456 root lower column 229 · Q9ProfileRows.eval_nonneg for .mix 3 1 4
  ⟨[(229, -1)], 0⟩,
  -- 457 root lower column 230 · Q9ProfileRows.eval_nonneg for .mix 3 1 5
  ⟨[(230, -1)], 0⟩,
  -- 458 root lower column 231 · Q9ProfileRows.eval_nonneg for .mix 3 2 1
  ⟨[(231, -1)], 0⟩,
  -- 459 root lower column 232 · Q9ProfileRows.eval_nonneg for .mix 3 2 2
  ⟨[(232, -1)], 0⟩,
  -- 460 root lower column 233 · Q9ProfileRows.eval_nonneg for .mix 3 3 1
  ⟨[(233, -1)], 0⟩,
  -- 461 root lower column 235 · Q9ProfileRows.eval_nonneg for .mix 3 5 1
  ⟨[(235, -1)], 0⟩,
  -- 462 root lower column 236 · Q9ProfileRows.eval_nonneg for .mix 5 1 1
  ⟨[(236, -1)], 0⟩,
  -- 463 root lower column 237 · Q9ProfileRows.eval_nonneg for .mix 5 1 2
  ⟨[(237, -1)], 0⟩,
  -- 464 root lower column 238 · Q9ProfileRows.eval_nonneg for .mix 5 1 3
  ⟨[(238, -1)], 0⟩,
  -- 465 root lower column 239 · Q9ProfileRows.eval_nonneg for .mix 5 1 4
  ⟨[(239, -1)], 0⟩,
  -- 466 root lower column 241 · Q9ProfileRows.eval_nonneg for .mix 5 2 1
  ⟨[(241, -1)], 0⟩,
  -- 467 root lower column 242 · Q9ProfileRows.eval_nonneg for .mix 5 2 2
  ⟨[(242, -1)], 0⟩,
  -- 468 root lower column 243 · Q9ProfileRows.eval_nonneg for .mix 5 3 1
  ⟨[(243, -1)], 0⟩,
  -- 469 root lower column 246 · Q9ProfileRows.eval_nonneg for .mix 6 1 1
  ⟨[(246, -1)], 0⟩,
  -- 470 root lower column 247 · Q9ProfileRows.eval_nonneg for .mix 6 1 2
  ⟨[(247, -1)], 0⟩,
  -- 471 root lower column 248 · Q9ProfileRows.eval_nonneg for .mix 6 1 3
  ⟨[(248, -1)], 0⟩,
  -- 472 root lower column 249 · Q9ProfileRows.eval_nonneg for .mix 6 1 4
  ⟨[(249, -1)], 0⟩,
  -- 473 root lower column 251 · Q9ProfileRows.eval_nonneg for .mix 6 2 1
  ⟨[(251, -1)], 0⟩,
  -- 474 root lower column 252 · Q9ProfileRows.eval_nonneg for .mix 6 2 2
  ⟨[(252, -1)], 0⟩,
  -- 475 root lower column 253 · Q9ProfileRows.eval_nonneg for .mix 6 3 1
  ⟨[(253, -1)], 0⟩,
  -- 476 root lower column 255 · Q9ProfileRows.eval_nonneg for .mix 6 5 1
  ⟨[(255, -1)], 0⟩,
  -- 477 root lower column 256 · Q9ProfileRows.eval_nonneg for .mix 8 1 1
  ⟨[(256, -1)], 0⟩,
  -- 478 root lower column 257 · Q9ProfileRows.eval_nonneg for .mix 8 1 2
  ⟨[(257, -1)], 0⟩,
  -- 479 root lower column 258 · Q9ProfileRows.eval_nonneg for .mix 8 1 3
  ⟨[(258, -1)], 0⟩,
  -- 480 root lower column 259 · Q9ProfileRows.eval_nonneg for .mix 8 1 4
  ⟨[(259, -1)], 0⟩,
  -- 481 root lower column 261 · Q9ProfileRows.eval_nonneg for .mix 8 2 1
  ⟨[(261, -1)], 0⟩,
  -- 482 root lower column 262 · Q9ProfileRows.eval_nonneg for .mix 8 2 2
  ⟨[(262, -1)], 0⟩,
  -- 483 root lower column 263 · Q9ProfileRows.eval_nonneg for .mix 8 3 1
  ⟨[(263, -1)], 0⟩,
  -- 484 root lower column 264 · Q9ProfileRows.eval_nonneg for .mix 8 4 1
  ⟨[(264, -1)], 0⟩,
  -- 485 root lower column 265 · Q9ProfileRows.eval_nonneg for .mix 8 5 1
  ⟨[(265, -1)], 0⟩,
  -- 486 root lower column 266 · Q9ProfileRows.eval_nonneg for .mix 9 1 1
  ⟨[(266, -1)], 0⟩,
  -- 487 root lower column 267 · Q9ProfileRows.eval_nonneg for .mix 9 1 2
  ⟨[(267, -1)], 0⟩,
  -- 488 root lower column 268 · Q9ProfileRows.eval_nonneg for .mix 9 1 3
  ⟨[(268, -1)], 0⟩,
  -- 489 root lower column 269 · Q9ProfileRows.eval_nonneg for .mix 9 1 4
  ⟨[(269, -1)], 0⟩,
  -- 490 root lower column 271 · Q9ProfileRows.eval_nonneg for .mix 9 2 1
  ⟨[(271, -1)], 0⟩,
  -- 491 root lower column 272 · Q9ProfileRows.eval_nonneg for .mix 9 2 2
  ⟨[(272, -1)], 0⟩,
  -- 492 root lower column 273 · Q9ProfileRows.eval_nonneg for .mix 9 3 1
  ⟨[(273, -1)], 0⟩,
  -- 493 root lower column 274 · Q9ProfileRows.eval_nonneg for .mix 9 4 1
  ⟨[(274, -1)], 0⟩,
  -- 494 root lower column 276 · Q9ProfileRows.eval_nonneg for .mix 10 1 1
  ⟨[(276, -1)], 0⟩,
  -- 495 root lower column 277 · Q9ProfileRows.eval_nonneg for .mix 10 1 2
  ⟨[(277, -1)], 0⟩,
  -- 496 root lower column 278 · Q9ProfileRows.eval_nonneg for .mix 10 1 3
  ⟨[(278, -1)], 0⟩,
  -- 497 root lower column 279 · Q9ProfileRows.eval_nonneg for .mix 10 1 4
  ⟨[(279, -1)], 0⟩,
  -- 498 root lower column 281 · Q9ProfileRows.eval_nonneg for .mix 10 2 1
  ⟨[(281, -1)], 0⟩,
  -- 499 root lower column 282 · Q9ProfileRows.eval_nonneg for .mix 10 2 2
  ⟨[(282, -1)], 0⟩,
  -- 500 root lower column 283 · Q9ProfileRows.eval_nonneg for .mix 10 3 1
  ⟨[(283, -1)], 0⟩,
  -- 501 root lower column 284 · Q9ProfileRows.eval_nonneg for .mix 10 4 1
  ⟨[(284, -1)], 0⟩,
  -- 502 root lower column 286 · Q9ProfileRows.eval_nonneg for .mix 12 1 1
  ⟨[(286, -1)], 0⟩,
  -- 503 root lower column 287 · Q9ProfileRows.eval_nonneg for .mix 12 1 2
  ⟨[(287, -1)], 0⟩,
  -- 504 root lower column 288 · Q9ProfileRows.eval_nonneg for .mix 12 1 3
  ⟨[(288, -1)], 0⟩,
  -- 505 root lower column 289 · Q9ProfileRows.eval_nonneg for .mix 12 1 4
  ⟨[(289, -1)], 0⟩,
  -- 506 root lower column 291 · Q9ProfileRows.eval_nonneg for .mix 12 2 1
  ⟨[(291, -1)], 0⟩,
  -- 507 root lower column 292 · Q9ProfileRows.eval_nonneg for .mix 12 2 2
  ⟨[(292, -1)], 0⟩,
  -- 508 root lower column 293 · Q9ProfileRows.eval_nonneg for .mix 12 3 1
  ⟨[(293, -1)], 0⟩,
  -- 509 root lower column 294 · Q9ProfileRows.eval_nonneg for .mix 12 4 1
  ⟨[(294, -1)], 0⟩,
  -- 510 root lower column 295 · Q9ProfileRows.eval_nonneg for .mix 12 5 1
  ⟨[(295, -1)], 0⟩,
  -- 511 root lower column 296 · Q9ProfileRows.eval_nonneg for .mix 15 1 1
  ⟨[(296, -1)], 0⟩,
  -- 512 root lower column 297 · Q9ProfileRows.eval_nonneg for .mix 15 1 2
  ⟨[(297, -1)], 0⟩,
  -- 513 root lower column 298 · Q9ProfileRows.eval_nonneg for .mix 15 1 3
  ⟨[(298, -1)], 0⟩,
  -- 514 root lower column 299 · Q9ProfileRows.eval_nonneg for .mix 15 1 4
  ⟨[(299, -1)], 0⟩,
  -- 515 root lower column 300 · Q9ProfileRows.eval_nonneg for .mix 15 1 5
  ⟨[(300, -1)], 0⟩,
  -- 516 root lower column 301 · Q9ProfileRows.eval_nonneg for .mix 15 2 1
  ⟨[(301, -1)], 0⟩,
  -- 517 root lower column 302 · Q9ProfileRows.eval_nonneg for .mix 15 2 2
  ⟨[(302, -1)], 0⟩,
  -- 518 root lower column 303 · Q9ProfileRows.eval_nonneg for .mix 15 3 1
  ⟨[(303, -1)], 0⟩,
  -- 519 root lower column 304 · Q9ProfileRows.eval_nonneg for .mix 15 4 1
  ⟨[(304, -1)], 0⟩,
  -- 520 root lower column 305 · Q9ProfileRows.eval_nonneg for .mix 15 5 1
  ⟨[(305, -1)], 0⟩,
  -- 521 root upper column 0 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 0
  ⟨[(0, 1)], 0⟩,
  -- 522 root upper column 1 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 1
  ⟨[(1, 1)], 0⟩,
  -- 523 root upper column 2 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 2
  ⟨[(2, 1)], 0⟩,
  -- 524 root upper column 4 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 4
  ⟨[(4, 1)], 0⟩,
  -- 525 root upper column 13 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 13
  ⟨[(13, 1)], 0⟩,
  -- 526 root upper column 14 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 14
  ⟨[(14, 1)], 0⟩,
  -- 527 root upper column 23 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 7
  ⟨[(23, 1)], 0⟩,
  -- 528 root upper column 27 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 11
  ⟨[(27, 1)], 0⟩
]

private def node18 : Refutation 314 :=
  (.combination [
    (0, 158454314188), (1, 249280710798), (3, 51755826018), (4, 47241362262), (5, 135269401876), (7, 149659018146),
    (9, 240254440044), (10, 450062099916), (12, 51495482208), (13, 103511652036), (15, 54119976652), (17, 181287598750),
    (18, 28768367328), (19, 3649583902), (20, 16924028934), (22, 8839394410), (23, 7334573158), (24, 15249476382),
    (25, 11599892480), (27, 32173505316), (29, 15249476382), (30, 24088870792), (31, 32173505316), (32, 3649583902),
    (36, 1674552552), (39, 23561251450), (42, 20573612836), (44, 36740053396), (45, 20573612836), (48, 3649583902),
    (49, 16924028934), (52, 2760498070), (54, 14494716496), (55, 30661157056), (58, 8839394410), (59, 5189810508),
    (61, 25763423344), (62, 17678788820), (63, 16173967568), (64, 8084634524), (67, 27900658986), (69, 754759886),
    (71, 12488978312), (72, 8839394410), (73, 57313666232), (74, 7299167804), (75, 24977956624), (76, 21968314120),
    (77, 5939871874), (80, 9589455776), (81, 30860419254), (83, 7299167804), (88, 16226678292), (90, 19876262194),
    (91, 10286806418), (93, 9589455776), (96, 13239039678), (102, 10984157060), (103, 7334573158), (104, 41147225672),
    (105, 30860419254), (106, 21968314120), (107, 21968314120), (109, 13744655130), (110, 10095071228), (112, 30668684064),
    (114, 14494716496), (115, 32173505316), (116, 21079228288), (117, 2144762650), (120, 4684195056), (122, 26570893954),
    (125, 750061366), (126, 19068791584), (128, 22078434088), (129, 35235232144), (130, 1504821252), (132, 2144762650),
    (133, 19178911552), (134, 1504821252), (135, 3009642504), (137, 137253688048), (138, 68254993790), (139, 7066875380),
    (140, 661428724), (141, 661428724), (144, 5519589740), (145, 13247893844), (146, 19538690694), (148, 15456608208),
    (149, 5519589740), (150, 12586465120), (151, 3843284867), (154, 5519589740), (155, 12586465120), (156, 3843284867),
    (159, 6051999231), (161, 1014876149), (165, 6181018464), (166, 13247893844), (170, 1547285640), (172, 5519589740),
    (173, 3843284867), (174, 4046300913), (176, 5519589740), (179, 1344269594), (180, 13118874611), (181, 6051999231),
    (185, 661428724), (187, 7728304104), (188, 7066875380), (194, 7066875380), (200, 14795179484), (201, 7728304104),
    (206, 7728304104), (208, 661428724), (213, 2953615474), (220, 2687727504), (223, 2026298780), (224, 661428724),
    (225, 5702005324), (226, 645017975226), (227, 86798049182), (229, 106014389150), (230, 106014389150), (231, 1541229004749),
    (232, 181287598750), (233, 155409685741), (234, 64765886366), (235, 107998675322), (237, 1328979840264), (238, 154769415520),
    (239, 141895544968), (240, 51636966656), (241, 942455798619), (242, 254040824002), (243, 149392590787), (244, 2380056602),
    (245, 55286550558), (246, 1508563914604), (247, 237266801430), (248, 181639226500), (250, 1242172263148), (251, 240254440044),
    (252, 158454314188), (254, 1359235186833), (255, 210055966078), (256, 158454314188), (257, 30198473966), (258, 23382870756),
    (259, 1516619353670), (260, 172227138676), (261, 160438600360), (262, 59053581012), (263, 65653449588), (264, 44264985856),
    (265, 986132594922), (266, 125004345406), (267, 105660168268), (268, 38881491572), (275, 40989388104), (276, 6831564684),
    (292, 94482724524), (293, 15747120754), (308, 11462390624), (310, 15926825422), (320, 66396496382), (321, 22137616874),
    (324, 28598588255), (325, 27354930862), (327, 14220305605), (331, 16166440560), (333, 60526689686), (334, 40900062928),
    (336, 9457931569), (338, 5894269158), (344, 14680529678), (347, 14680529678), (349, 10711957334), (350, 1322857448),
    (353, 11039179480), (355, 1322857448), (357, 11039179480), (361, 2499015273), (362, 15456608208), (367, 1322857448),
    (368, 5702005324), (369, 776078530), (370, 4113259906), (372, 9754602884), (381, 21555451862), (382, 27393727686),
    (383, 44317756620), (384, 8298785570), (390, 7299167804), (391, 3649583902), (392, 889085832), (393, 5794346552),
    (394, 2899522536), (398, 11599892480), (408, 8084634524), (411, 7195548692), (412, 10205191196), (413, 23561251450),
    (414, 7387283882), (415, 8892105134), (418, 2254882618), (426, 10095071228), (430, 19299893075), (431, 19299893075),
    (432, 3843284867), (433, 2645714896), (434, 15456608208), (435, 14133750760), (436, 10020490854), (437, 17955623481),
    (438, 16632766033), (439, 6878163149), (440, 19299893075), (441, 19299893075), (442, 14133750760), (443, 17977035627),
    (446, 24396851710), (449, 10020490854), (450, 25172930240), (453, 4379147876), (454, 25172930240), (455, 15456608208),
    (456, 15456608208), (457, 14133750760), (458, 21329645373), (459, 11343348302), (460, 5702005324), (461, 26495787688),
    (466, 5641342978), (468, 1493889289), (470, 233043424768), (471, 142399625393), (472, 51755826018), (473, 25877913009),
    (475, 116521712384), (476, 25877913009), (479, 257760379936), (480, 167501801624), (481, 77243223312), (482, 38621611656),
    (483, 154627931072), (484, 64369352760), (485, 51495482208), (486, 503321534800), (487, 356309000615), (488, 209296466430),
    (489, 64663988847), (490, 251660767400), (491, 104648233215), (494, 544917679500), (495, 363278453000), (496, 181639226500),
    (498, 368177567756), (499, 186538341256), (500, 191437456012), (501, 196277413326), (503, 475362942564), (504, 316908628376),
    (505, 158454314188), (507, 276008565448), (508, 117554251260), (509, 76654188332), (511, 452626412956), (512, 324370572734),
    (513, 196114732512), (514, 98057366256), (515, 282226852413), (516, 153971012191), (517, 111827291870), (519, 245101477032),
    (520, 143716457684), (521, 42331438336), (523, 137822188526), (524, 36437169178), (525, 30542900020), (528, 172245707668),
    (529, 105467030972), (530, 38688354276), (531, 10791169152), (533, 86122853834), (534, 19344177138), (538, 80914625738),
    (539, 109783212756), (540, 153160488668), (541, 110163302770), (542, 130398744874), (543, 181551419866), (544, 121323761323),
    (545, 103477923652)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node18_checked : check (⟨[(270, 1)], 0⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(224, 1)], 13⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(260, 1)], 0⟩ :: ⟨[(224, 1)], 14⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(224, 1)], 15⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 16⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 17⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 18⟩ :: rows) node18 = true :=
  by decide +kernel

private def node19 : Refutation 314 :=
  (.combination [
    (0, 10766787306), (1, 1577248608), (3, 337971480), (4, 32092872), (5, 670355628), (7, 911960982),
    (9, 1604524272), (10, 2848816248), (12, 417928176), (13, 675942960), (15, 521185216), (17, 1003928736),
    (18, 245974128), (19, 10962184), (20, 118207136), (21, 28994168), (22, 21772576), (24, 40920680),
    (25, 29958496), (27, 159127816), (29, 69914848), (30, 62693256), (31, 122912056), (32, 32734760),
    (36, 55513880), (39, 178425936), (42, 121947728), (44, 223841384), (45, 121947728), (46, 7221592),
    (48, 3740592), (49, 125428728), (50, 36215760), (52, 8185920), (54, 137355240), (55, 239248896),
    (60, 10962184), (61, 118207136), (62, 21772576), (64, 89212968), (67, 202068808), (71, 39956352),
    (72, 28994168), (73, 360232296), (74, 79912704), (75, 65469520), (77, 71029192), (80, 81991376),
    (81, 129169320), (82, 129169320), (83, 5920095), (84, 73992609), (88, 200198512), (90, 211160696),
    (93, 110985544), (96, 121947728), (102, 18183776), (103, 7221592), (104, 258338640), (105, 258338640),
    (107, 21924368), (109, 19148104), (110, 8185920), (112, 137355240), (114, 109174620), (115, 122912056),
    (116, 19148104), (120, 110021216), (122, 232933272), (123, 10962184), (124, 50070164), (125, 61032348),
    (126, 28180620), (128, 93650140), (129, 151998644), (130, 50918536), (131, 39956352), (133, 230158020),
    (134, 79912704), (135, 65469520), (136, 21924368), (137, 678707400), (138, 402209724), (139, 44561084),
    (141, 3079780), (145, 55562980), (146, 100124064), (148, 97340140), (149, 11001896), (150, 55562980),
    (151, 8217972), (154, 7922116), (155, 52483200), (156, 8217972), (158, 8217972), (159, 44856940),
    (162, 295856), (165, 11001896), (166, 55562980), (171, 15322596), (172, 11001896), (173, 57099756),
    (174, 36638968), (176, 7922116), (179, 8217972), (180, 89418024), (181, 44856940), (185, 2783924),
    (187, 41777160), (188, 41777160), (190, 11001896), (194, 44856940), (197, 295856), (200, 89418024),
    (201, 44856940), (206, 41777160), (208, 11001896), (212, 11001896), (213, 20344116), (215, 8217972),
    (217, 295856), (223, 44856940), (224, 295856), (226, 3462477012), (227, 453694092), (229, 568898664),
    (230, 559659324), (231, 7947971220), (232, 982263960), (233, 813278220), (234, 322146240), (235, 568898664),
    (237, 8331549120), (238, 1003928736), (239, 779384964), (240, 293000280), (241, 5520370128), (242, 1577248608),
    (243, 788624304), (245, 332956632), (246, 8470959711), (247, 1352105727), (248, 937722132), (250, 7850305170),
    (251, 1604524272), (252, 1432208082), (254, 9089137620), (255, 1336885368), (256, 813278220), (257, 212462193),
    (258, 267638904), (259, 8466233200), (260, 1069396480), (261, 804038880), (262, 270531888), (263, 463242072),
    (264, 402209724), (265, 8690819268), (266, 938567016), (267, 813278220), (268, 365843184), (269, 4090431024),
    (271, 681738504), (275, 349946208), (276, 58324368), (292, 38191920), (293, 6365320), (297, 200781600),
    (298, 33463600), (320, 417758100), (321, 37733088), (322, 95611860), (330, 104482044), (331, 101893656),
    (333, 374218384), (336, 197077935), (338, 133870048), (340, 43696944), (344, 76803048), (347, 95281728),
    (349, 76803048), (355, 14377532), (357, 8217972), (360, 48881784), (362, 89122168), (364, 209389734),
    (365, 217607706), (367, 8217972), (370, 35218864), (372, 44265228), (381, 62330596), (382, 105808384),
    (383, 118341620), (384, 122876040), (390, 43696944), (391, 10962184), (392, 2776264), (393, 10962184),
    (398, 964328), (408, 60218800), (409, 67440392), (410, 28180620), (411, 57442536), (412, 100987688),
    (413, 178425936), (414, 178425936), (415, 200198512), (417, 28180620), (418, 110985544), (423, 10962184),
    (426, 29261916), (428, 12319120), (430, 97340140), (431, 103499700), (433, 12319120), (434, 40240384),
    (435, 40240384), (436, 5021520), (437, 95281728), (438, 89122168), (439, 36638968), (440, 97340140),
    (441, 103499700), (442, 89122168), (443, 89122168), (444, 8217972), (445, 8217972), (446, 97340140),
    (449, 62121276), (450, 97340140), (452, 6159560), (453, 44856940), (454, 97340140), (455, 89122168),
    (456, 103499700), (457, 89122168), (458, 89122168), (459, 62121276), (460, 44856940), (461, 97340140),
    (465, 44856940), (466, 68280836), (469, 401394540), (470, 1320235440), (471, 829103460), (472, 337971480),
    (473, 168985740), (475, 660117720), (476, 168985740), (479, 1212892824), (480, 726508140), (481, 240123456),
    (482, 46739052), (483, 606446412), (484, 120061728), (486, 3154497216), (487, 2365872912), (488, 1577248608),
    (489, 788624304), (490, 1577248608), (491, 788624304), (494, 2813166396), (495, 1875444264), (496, 937722132),
    (498, 1835279053), (499, 897556921), (500, 857391710), (501, 1002159519), (503, 4813572816), (504, 3381364734),
    (505, 1949156652), (506, 516948570), (507, 3209048544), (508, 1776840462), (509, 1604524272), (511, 1978339722),
    (512, 1377523695), (513, 776707668), (514, 388353834), (515, 1050994482), (516, 450178455), (517, 123649242),
    (519, 1329989088), (520, 796482096), (521, 262975104), (523, 664994544), (524, 131487552), (526, 7147488),
    (528, 1058053776), (529, 610618740), (530, 163183704), (531, 81591852), (533, 529026888), (534, 81591852),
    (538, 550384660), (539, 711660288), (540, 912006252), (541, 787076448), (542, 894603336), (543, 1025758908),
    (544, 614004840), (545, 679322568)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node19_checked : check (⟨[(270, -1)], -1⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(224, 1)], 13⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(260, 1)], 0⟩ :: ⟨[(224, 1)], 14⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(224, 1)], 15⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 16⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 17⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 18⟩ :: rows) node19 = true :=
  by decide +kernel

private def node17 : Refutation 314 :=
  .split 270 0 node18 node19

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node17_checked : check (⟨[(254, 1)], 0⟩ :: ⟨[(224, 1)], 13⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(260, 1)], 0⟩ :: ⟨[(224, 1)], 14⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(224, 1)], 15⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 16⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 17⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 18⟩ :: rows) node17 = true :=
  Bool.and_eq_true_iff.mpr ⟨node18_checked, node19_checked⟩

private def node20 : Refutation 314 :=
  (.combination [
    (0, 17887430), (1, 221243), (4, 3139972), (6, 3353724), (8, 2346894), (11, 3676134),
    (14, 1484545), (16, 3139972), (17, 1165362), (20, 489610), (21, 101156), (22, 101156),
    (23, 8051), (24, 8051), (26, 8051), (28, 497661), (29, 109207), (30, 497661),
    (36, 489610), (37, 821920), (38, 489610), (42, 481559), (44, 412610), (49, 489610),
    (50, 93105), (53, 627659), (54, 295349), (56, 388454), (59, 720764), (64, 101156),
    (65, 101156), (67, 590766), (68, 202312), (69, 202312), (70, 101156), (71, 101156),
    (73, 1311530), (74, 202312), (75, 202312), (76, 388454), (79, 388454), (82, 412610),
    (87, 388454), (89, 388454), (92, 311454), (95, 311454), (97, 566610), (101, 101156),
    (102, 101156), (103, 412610), (104, 979220), (105, 202312), (106, 202312), (108, 8051),
    (109, 8051), (111, 95764), (112, 250095), (113, 247566), (114, 497661), (115, 109207),
    (116, 87713), (118, 87713), (120, 401897), (121, 401897), (122, 734207), (126, 481559),
    (127, 412610), (133, 577323), (136, 3124000), (137, 1559338), (138, 5324), (139, 2662),
    (142, 2662), (143, 242143), (144, 263439), (145, 268763), (147, 31944), (148, 255453),
    (149, 260777), (150, 255453), (152, 15972), (153, 258115), (154, 263439), (155, 255453),
    (156, 484286), (157, 21296), (158, 5324), (162, 239481), (164, 255453), (165, 260777),
    (167, 484286), (170, 247467), (171, 252791), (172, 494934), (173, 234157), (176, 228833),
    (177, 10648), (179, 252791), (180, 247467), (183, 5324), (186, 10648), (187, 7986),
    (190, 2662), (192, 5324), (193, 10648), (196, 5324), (199, 18634), (200, 13310),
    (205, 7986), (207, 13310), (212, 5324), (217, 13310), (218, 18634), (220, 10648),
    (221, 15972), (222, 5324), (224, 5324), (225, 13829167), (226, 2333683), (228, 2341669),
    (229, 2349655), (230, 32969706), (231, 3139972), (232, 3139972), (233, 1569986), (234, 2341669),
    (236, 23949453), (237, 4673064), (238, 1752399), (240, 38594798), (241, 2836504), (242, 3837119),
    (244, 941325), (245, 31439650), (246, 4717944), (247, 3171916), (249, 32282019), (250, 4305334),
    (251, 3147958), (252, 979220), (253, 30092568), (254, 4640944), (255, 3155944), (256, 643610),
    (257, 814803), (258, 32748263), (259, 3863575), (260, 3172129), (261, 1189515), (262, 537526),
    (263, 1615240), (264, 17782842), (265, 1693604), (266, 1693604), (267, 846802), (307, 592801),
    (316, 314600), (317, 130383), (320, 339911), (321, 500258), (323, 505978), (324, 207669),
    (328, 332310), (329, 1168266), (331, 1841411), (332, 1559338), (333, 380435), (335, 431046),
    (337, 345723), (340, 61226), (341, 82522), (343, 15972), (348, 15972), (349, 15972),
    (352, 494934), (357, 1468830), (361, 10648), (365, 8057), (366, 24029), (380, 662609),
    (381, 678646), (382, 484320), (383, 367127), (391, 93105), (394, 8051), (402, 388454),
    (404, 287298), (405, 199585), (410, 295349), (411, 295349), (413, 199585), (414, 287298),
    (415, 412610), (416, 210298), (417, 210298), (421, 95764), (428, 10648), (429, 271425),
    (430, 266101), (431, 234157), (433, 15972), (434, 15972), (436, 494934), (437, 500258),
    (438, 494934), (439, 26620), (440, 505582), (441, 255453), (442, 494934), (443, 5324),
    (444, 21296), (445, 516230), (448, 15972), (449, 510906), (452, 31944), (453, 516230),
    (454, 15972), (455, 15972), (456, 21296), (457, 260777), (458, 15972), (459, 26620),
    (460, 510906), (464, 26620), (465, 10648), (469, 3139972), (470, 1569986), (474, 1569986),
    (478, 7009596), (479, 5257197), (480, 3504798), (481, 1752399), (482, 3504798), (483, 1752399),
    (485, 15348476), (486, 11511357), (487, 7674238), (488, 3837119), (489, 14353383), (490, 10516264),
    (491, 13358290), (492, 15050926), (493, 9515748), (494, 6343832), (495, 3171916), (497, 6357142),
    (498, 3185226), (499, 3198536), (500, 4717944), (502, 6716512), (503, 4547774), (504, 2379036),
    (505, 1189518), (506, 3770833), (507, 1602095), (508, 825154), (510, 8762116), (511, 6249782),
    (512, 3737448), (513, 1868724), (514, 5195828), (515, 2683494), (516, 1629540), (518, 4758327),
    (519, 2775713), (520, 793099), (522, 2429990), (523, 447376), (524, 101653), (527, 1693604),
    (528, 846802), (532, 846802), (537, 1279797), (538, 2599443), (539, 1202927), (540, 2000626),
    (541, 2328018), (542, 2418901), (543, 2051082), (544, 1179497)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node20_checked : check (⟨[(254, -1)], -1⟩ :: ⟨[(224, 1)], 13⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(260, 1)], 0⟩ :: ⟨[(224, 1)], 14⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(224, 1)], 15⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 16⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 17⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 18⟩ :: rows) node20 = true :=
  by decide +kernel

private def node16 : Refutation 314 :=
  .split 254 0 node17 node20

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node16_checked : check (⟨[(224, 1)], 13⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(260, 1)], 0⟩ :: ⟨[(224, 1)], 14⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(224, 1)], 15⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 16⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 17⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 18⟩ :: rows) node16 = true :=
  Bool.and_eq_true_iff.mpr ⟨node17_checked, node20_checked⟩

private def node21 : Refutation 314 :=
  (.combination [
    (0, 14248353770), (1, 13572174504), (2, 5471063892), (3, 13375833072), (5, 19295062500), (7, 21120180060),
    (8, 13496412504), (10, 12366577824), (11, 27144349008), (13, 18842692316), (15, 17683077720), (16, 5021371404),
    (18, 405581680), (19, 202790840), (21, 132298264), (25, 405581680), (27, 202790840), (29, 1806088732),
    (34, 405581680), (36, 1715097228), (37, 2211670412), (38, 202790840), (42, 1744067348), (43, 1806088732),
    (44, 202790840), (45, 202790840), (47, 608372520), (48, 405581680), (52, 2120678908), (53, 2149649028),
    (54, 1323369131), (56, 264596528), (58, 1715097228), (59, 670178208), (60, 264596528), (61, 396894792),
    (63, 61805688), (65, 1946858188), (66, 264596528), (67, 61805688), (68, 194103952), (69, 467387368),
    (70, 467387368), (71, 2819827236), (72, 2385275436), (73, 264596528), (74, 264596528), (75, 1673790468),
    (78, 1673790468), (79, 811163360), (81, 405581680), (86, 2079372148), (88, 2079372148), (91, 1876581308),
    (94, 1876581308), (100, 335089104), (101, 335089104), (102, 2617252092), (103, 2617252092), (105, 264596528),
    (106, 1191070867), (109, 1191070867), (113, 482719601), (118, 1596652547), (120, 2079372148), (121, 1847395492),
    (122, 70492576), (125, 1323369131), (126, 1806088732), (127, 2008663876), (128, 335089104), (129, 335089104),
    (131, 740670784), (132, 537879944), (135, 11832225510), (136, 6541174570), (141, 514535854), (143, 514535854),
    (144, 514535854), (146, 1029071708), (147, 514535854), (148, 514535854), (151, 1029071708), (152, 514535854),
    (153, 514535854), (156, 1029071708), (158, 514535854), (159, 514535854), (162, 1029071708), (181, 937801312),
    (182, 514535854), (185, 514535854), (186, 514535854), (189, 514535854), (192, 514535854), (195, 514535854),
    (198, 514535854), (199, 514535854), (213, 937801312), (219, 937801312), (222, 937801312), (224, 54605664386),
    (225, 7055710424), (227, 8084782132), (228, 8084782132), (229, 84279183072), (230, 17074705200), (231, 10288617948),
    (232, 1751265348), (233, 2279195338), (235, 93371609808), (236, 18305659092), (237, 7309515198), (239, 99542245368),
    (240, 19522404132), (241, 7830977358), (244, 131664274896), (245, 23921194164), (246, 13375833072), (248, 125372538354),
    (249, 23004595964), (250, 12459234872), (251, 942207952), (252, 96764769822), (253, 19295062500), (254, 9358073928),
    (257, 129159317966), (258, 21739009922), (259, 12669966876), (260, 1448158803), (261, 3761673580), (262, 1250123630),
    (263, 19852074606), (264, 5471063892), (265, 3438882930), (273, 19397445144), (274, 3232907524), (290, 10942127784),
    (291, 1823687964), (297, 2203835816), (301, 2203835816), (305, 458299100), (306, 277288676), (307, 2008879572),
    (308, 3282171368), (313, 2261355156), (314, 2000624076), (316, 2043913214), (320, 1230012784), (322, 608943846),
    (323, 1115920946), (325, 695832368), (327, 1979693756), (328, 4279819414), (329, 2008663876), (330, 4540550494),
    (331, 6026638716), (332, 3510210718), (334, 3408815298), (336, 4534521523), (340, 117641062), (347, 1029071708),
    (349, 687861986), (364, 279247122), (365, 279247122), (366, 937801312), (379, 1628757340), (380, 1987650840),
    (381, 2190441680), (382, 585028430), (383, 585028430), (384, 585028430), (389, 202790840), (392, 70492576),
    (398, 264596528), (409, 482719601), (410, 1541492204), (411, 2211670412), (412, 2079372148), (413, 1947073884),
    (414, 1806088732), (415, 1876581308), (416, 1744283044), (417, 785489187), (418, 988280027), (419, 1058772603),
    (421, 132298264), (433, 1029071708), (436, 1029071708), (440, 1029071708), (443, 1029071708), (444, 1029071708),
    (447, 1029071708), (448, 1029071708), (451, 1029071708), (452, 1029071708), (455, 91270396), (456, 1029071708),
    (468, 30646879704), (469, 22109527104), (470, 13572174504), (471, 6786087252), (473, 15323439852), (474, 6786087252),
    (477, 29238060792), (478, 21928545594), (479, 14619030396), (480, 7309515198), (481, 15212221114), (482, 7902705916),
    (483, 1186381436), (484, 31323909432), (485, 23492932074), (486, 15661954716), (487, 7830977358), (488, 16342055794),
    (489, 8511078436), (490, 1360202156), (492, 40127499216), (493, 26751666144), (494, 13375833072), (496, 22232943768),
    (497, 8857110696), (498, 4338388320), (499, 4523749020), (501, 44183691776), (502, 32666664856), (503, 21149637936),
    (504, 10574818968), (505, 25631514482), (506, 14114487562), (507, 7079337188), (509, 37432295712), (510, 28074221784),
    (511, 18716147856), (512, 9358073928), (513, 21546048510), (514, 12187974582), (515, 5659801308), (517, 32217265416),
    (518, 20995457343), (519, 9773649270), (521, 16460935820), (522, 5239127747), (523, 704606224), (526, 10942127784),
    (527, 7503244854), (528, 4064361924), (529, 625478994), (531, 5471063892), (532, 2032180962), (536, 12433456028),
    (537, 13525063228), (538, 13756824188), (539, 12473620985), (540, 13885822347), (541, 11200451677), (542, 158241930),
    (543, 1322555640)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node21_checked : check (⟨[(224, -1)], -14⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(260, 1)], 0⟩ :: ⟨[(224, 1)], 14⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(224, 1)], 15⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 16⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 17⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 18⟩ :: rows) node21 = true :=
  by decide +kernel

private def node15 : Refutation 314 :=
  .split 224 13 node16 node21

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node15_checked : check (⟨[(234, 1)], 0⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(260, 1)], 0⟩ :: ⟨[(224, 1)], 14⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(224, 1)], 15⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 16⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 17⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 18⟩ :: rows) node15 = true :=
  Bool.and_eq_true_iff.mpr ⟨node16_checked, node21_checked⟩

private def node22 : Refutation 314 :=
  (.combination [
    (0, 590602584), (2, 121213326), (4, 104701080), (6, 104701080), (7, 87297432), (9, 87297432),
    (12, 12872268), (14, 162527040), (15, 8422524), (17, 14596140), (18, 14596140), (21, 14596140),
    (22, 14596140), (24, 29192280), (26, 29192280), (28, 17403648), (43, 14596140), (44, 14596140),
    (46, 29192280), (47, 29192280), (49, 14596140), (50, 14596140), (51, 29192280), (52, 29192280),
    (68, 14596140), (69, 14596140), (70, 29192280), (71, 29192280), (74, 2807508), (77, 2807508),
    (78, 11788632), (80, 11788632), (88, 17403648), (95, 17403648), (99, 14596140), (100, 14596140),
    (101, 29192280), (102, 29192280), (106, 16952154), (107, 16952154), (109, 31548294), (111, 31548294),
    (112, 19759662), (113, 2356014), (127, 14596140), (128, 14596140), (130, 29192280), (131, 29192280),
    (134, 115804029), (135, 61720878), (136, 2568945), (139, 1803099), (141, 5181573), (142, 5947419),
    (143, 6984672), (145, 5137890), (146, 3378474), (147, 5947419), (148, 10363146), (151, 3378474),
    (152, 5947419), (153, 10363146), (156, 9553617), (159, 6984672), (162, 5181573), (163, 7750518),
    (168, 2612628), (169, 5181573), (170, 10363146), (172, 2612628), (173, 5181573), (176, 10363146),
    (177, 10319463), (178, 7750518), (181, 1803099), (184, 4372044), (185, 4372044), (188, 1803099),
    (191, 4372044), (194, 1803099), (197, 6940989), (198, 4372044), (203, 2854248), (207, 3320895),
    (210, 2480740), (213, 3606198), (216, 2480740), (219, 3606198), (220, 2568945), (222, 3606198),
    (223, 542040972), (224, 82674894), (226, 79563135), (227, 79563135), (228, 1394501406), (229, 118738620),
    (230, 144464880), (232, 69685554), (234, 447399339), (235, 87297432), (236, 32736537), (238, 1237310223),
    (239, 162527040), (240, 107966145), (241, 37614804), (242, 7611468), (243, 1224718536), (244, 194526828),
    (245, 136626996), (247, 1312076271), (248, 179930688), (249, 128920161), (250, 37614804), (251, 1312076271),
    (252, 179930688), (253, 128920161), (254, 37614804), (255, 2865350), (256, 1311091332), (257, 131430240),
    (258, 127687668), (259, 59278986), (260, 33326338), (261, 33326338), (262, 150844986), (263, 20047432),
    (264, 24819676), (265, 2865350), (270, 19088976), (271, 3181496), (272, 45770508), (273, 7628418),
    (305, 13508834), (307, 35836760), (312, 15286878), (314, 22327926), (317, 7463289), (318, 7463289),
    (320, 3820126), (321, 5746137), (322, 5746137), (323, 5689808), (325, 61493154), (327, 21824358),
    (329, 21824358), (330, 53742636), (331, 16556838), (333, 16556838), (335, 1871286), (339, 6984672),
    (342, 26105472), (343, 26105472), (350, 10363146), (354, 10363146), (359, 5137890), (364, 285303),
    (366, 1531692), (367, 88205), (369, 88205), (378, 30463950), (379, 12756051), (380, 12756051),
    (381, 30405474), (399, 2356014), (408, 19759662), (409, 17403648), (419, 2356014), (423, 2356014),
    (425, 3606198), (426, 3606198), (427, 15501036), (428, 15501036), (429, 10363146), (431, 5137890),
    (432, 1531692), (433, 5049685), (434, 5137890), (435, 1531692), (436, 5049685), (437, 15501036),
    (438, 15501036), (439, 1531692), (440, 15501036), (443, 13969344), (446, 5049685), (447, 15501036),
    (450, 5049685), (451, 15501036), (452, 5137890), (453, 5137890), (454, 5137890), (455, 5137890),
    (456, 5334988), (457, 5334988), (458, 15786339), (462, 5049685), (463, 5049685), (467, 577859520),
    (468, 433394640), (469, 288929760), (470, 144464880), (472, 520614054), (473, 376149174), (474, 463368588),
    (475, 471863964), (476, 130946148), (477, 98209611), (478, 65473074), (479, 32736537), (480, 65473074),
    (481, 32736537), (483, 206175756), (484, 135824415), (485, 65473074), (486, 32736537), (487, 103087878),
    (488, 32736537), (491, 409880988), (492, 273253992), (493, 136626996), (495, 269096796), (496, 132469800),
    (497, 128312604), (498, 148756320), (500, 289991820), (501, 198686463), (502, 107381106), (503, 53690553),
    (504, 164232774), (505, 72927417), (506, 38473728), (508, 289991820), (509, 198686463), (510, 107381106),
    (511, 53690553), (512, 164232774), (513, 72927417), (514, 38473728), (516, 145947060), (517, 77538378),
    (518, 9129696), (520, 75667092), (521, 7258410), (522, 5387124), (525, 62997628), (526, 41043302),
    (527, 19088976), (530, 45815546), (531, 23861220), (532, 28633464), (533, 14316732), (535, 53467374),
    (536, 82963905), (537, 82963905), (538, 76863870), (539, 57527182), (540, 57527182), (541, 63921342),
    (542, 35070458)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node22_checked : check (⟨[(234, -1)], -1⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(260, 1)], 0⟩ :: ⟨[(224, 1)], 14⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(224, 1)], 15⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 16⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 17⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 18⟩ :: rows) node22 = true :=
  by decide +kernel

private def node14 : Refutation 314 :=
  .split 234 0 node15 node22

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node14_checked : check (⟨[(304, 1)], 0⟩ :: ⟨[(260, 1)], 0⟩ :: ⟨[(224, 1)], 14⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(224, 1)], 15⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 16⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 17⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 18⟩ :: rows) node14 = true :=
  Bool.and_eq_true_iff.mpr ⟨node15_checked, node22_checked⟩

private def node23 : Refutation 314 :=
  (.combination [
    (0, 5546434740), (1, 1257841194), (3, 1193773082), (5, 1193773082), (6, 1147172646), (8, 1147172646),
    (13, 1712367534), (14, 31728786), (16, 183212218), (17, 183212218), (20, 183212218), (21, 183212218),
    (23, 366424436), (25, 366424436), (26, 13987252), (27, 193788480), (34, 47287450), (35, 13987252),
    (40, 47287450), (41, 13987252), (42, 183212218), (43, 183212218), (45, 366424436), (46, 366424436),
    (48, 169224966), (49, 169224966), (50, 399724634), (51, 399724634), (53, 13987252), (56, 47287450),
    (60, 13987252), (63, 47287450), (67, 183212218), (68, 183212218), (69, 413711886), (70, 413711886),
    (73, 10576262), (76, 10576262), (77, 186623208), (79, 186623208), (84, 13987252), (86, 13987252),
    (87, 179801228), (89, 13987252), (92, 13987252), (94, 179801228), (98, 183212218), (99, 183212218),
    (100, 380411688), (101, 380411688), (105, 174893053), (106, 174893053), (108, 372092523), (110, 372092523),
    (111, 185469315), (112, 5668087), (113, 13987252), (115, 13987252), (119, 33300198), (120, 13987252),
    (121, 13987252), (125, 33300198), (126, 183212218), (127, 183212218), (129, 380411688), (130, 380411688),
    (133, 1153768731), (134, 725233746), (135, 5679165), (139, 34690821), (140, 31999039), (141, 72369025),
    (142, 78048190), (144, 80739972), (145, 66689860), (146, 72369025), (147, 63998078), (149, 69381642),
    (150, 66689860), (151, 72369025), (152, 63998078), (154, 69381642), (155, 2987383), (157, 2691782),
    (160, 5383564), (161, 31999039), (162, 37678204), (167, 26319874), (168, 31999039), (169, 63998078),
    (171, 26319874), (172, 31999039), (175, 63998078), (176, 43357369), (177, 37678204), (180, 34690821),
    (183, 40369986), (184, 40369986), (187, 34690821), (190, 40369986), (193, 34690821), (196, 46049151),
    (197, 40369986), (202, 5679165), (209, 5679165), (215, 5679165), (219, 5679165), (222, 5598713396),
    (223, 855921684), (225, 942340821), (226, 942340821), (227, 12208674240), (228, 1162730880), (229, 1162730880),
    (230, 581365440), (231, 699505074), (233, 9852366153), (234, 1576703316), (235, 797282541), (236, 164815038),
    (237, 12766395117), (238, 1854229884), (239, 1074809109), (240, 303578322), (241, 283772306), (242, 13448781312),
    (243, 2117342736), (244, 1291916184), (246, 13804983776), (247, 1934130518), (248, 1274878689), (249, 370178718),
    (250, 11418682712), (251, 1706863750), (252, 1047611921), (253, 256545334), (254, 439590144), (255, 13685429010),
    (256, 1373157690), (257, 1176242820), (258, 556407945), (259, 742271241), (260, 628637857), (261, 13543865724),
    (262, 1162730880), (263, 1170806226), (271, 484439832), (272, 80739972), (305, 113633384), (311, 138763284),
    (316, 141886153), (317, 141886153), (320, 79825168), (321, 79825168), (323, 279939808), (325, 33300198),
    (326, 311768310), (327, 33300198), (328, 311768310), (329, 684863760), (330, 240539039), (332, 240539039),
    (334, 165201405), (336, 725233746), (337, 28141912), (338, 158829850), (340, 11358330), (343, 11358330),
    (345, 80739972), (347, 347499412), (349, 63998078), (350, 233866028), (353, 63998078), (358, 11358330),
    (362, 1812198), (363, 1812198), (377, 274556244), (378, 177763163), (379, 177763163), (380, 279209335),
    (397, 13987252), (398, 5668087), (400, 13987252), (401, 13987252), (403, 13987252), (405, 13987252),
    (407, 185469315), (408, 193788480), (409, 13987252), (411, 13987252), (412, 13987252), (414, 13987252),
    (418, 5668087), (419, 13987252), (421, 13987252), (422, 5668087), (426, 75356408), (427, 75356408),
    (430, 11358330), (431, 80739972), (432, 11358330), (433, 11358330), (434, 80739972), (435, 11358330),
    (436, 75356408), (437, 75356408), (438, 80739972), (439, 75356408), (441, 69381642), (442, 144738050),
    (445, 80739972), (446, 144738050), (449, 80739972), (450, 144738050), (451, 11358330), (452, 11358330),
    (453, 80739972), (454, 80739972), (455, 11358330), (456, 11358330), (457, 75356408), (461, 11358330),
    (462, 11358330), (466, 1162730880), (467, 581365440), (471, 581365440), (475, 2200239936), (476, 1567772433),
    (477, 935304930), (478, 467652465), (479, 1100119968), (480, 467652465), (482, 2477766504), (483, 1706535717),
    (484, 935304930), (485, 467652465), (486, 1238883252), (487, 467652465), (490, 3875748552), (491, 2583832368),
    (492, 1291916184), (494, 2443269576), (495, 1151353392), (496, 1010790600), (497, 1632902904), (499, 2878442448),
    (500, 1973742477), (501, 1069042506), (502, 534521253), (503, 1555029687), (504, 650329716), (505, 231616926),
    (507, 2651175680), (508, 1860109093), (509, 1069042506), (510, 534521253), (511, 1441396303), (512, 650329716),
    (513, 231616926), (515, 1303096680), (516, 683261805), (517, 63426930), (519, 651548340), (520, 31713465),
    (522, 400463820), (523, 140122020), (524, 4683224904), (525, 3512418678), (526, 2341612452), (527, 1170806226),
    (529, 4245727770), (530, 3074921544), (531, 3808230636), (533, 4383703860), (534, 500597676), (535, 831301415),
    (536, 831301415), (537, 1027110262), (538, 1045358247), (539, 931724863), (540, 722541964), (541, 625059272)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node23_checked : check (⟨[(304, -1)], -1⟩ :: ⟨[(260, 1)], 0⟩ :: ⟨[(224, 1)], 14⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(224, 1)], 15⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 16⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 17⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 18⟩ :: rows) node23 = true :=
  by decide +kernel

private def node13 : Refutation 314 :=
  .split 304 0 node14 node23

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node13_checked : check (⟨[(260, 1)], 0⟩ :: ⟨[(224, 1)], 14⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(224, 1)], 15⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 16⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 17⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 18⟩ :: rows) node13 = true :=
  Bool.and_eq_true_iff.mpr ⟨node14_checked, node23_checked⟩

private def node24 : Refutation 314 :=
  (.combination [
    (0, 786336), (2, 93696), (4, 93696), (5, 93696), (7, 93696), (10, 43258),
    (12, 67200), (14, 4224), (15, 15360), (16, 15360), (20, 2048), (22, 20736),
    (24, 20736), (26, 13056), (27, 13056), (30, 5376), (31, 256), (35, 13056),
    (36, 5376), (38, 256), (41, 6528), (42, 2304), (44, 27264), (45, 27264),
    (47, 2048), (49, 30464), (50, 30464), (52, 8832), (55, 13056), (56, 6528),
    (59, 8832), (62, 13056), (63, 6528), (66, 10752), (67, 6528), (68, 39168),
    (69, 39168), (70, 8448), (71, 8448), (72, 8832), (75, 13056), (76, 19584),
    (78, 19584), (83, 8832), (85, 13056), (87, 19584), (88, 8832), (91, 13056),
    (94, 19584), (97, 10752), (98, 6528), (99, 39168), (100, 39168), (101, 8448),
    (102, 8448), (104, 6272), (105, 2048), (107, 30464), (109, 30464), (110, 19328),
    (111, 6272), (112, 13056), (114, 8832), (115, 256), (119, 13056), (120, 8832),
    (122, 256), (125, 6528), (126, 2304), (128, 30720), (129, 30720), (132, 36096),
    (133, 27648), (134, 1408), (135, 704), (136, 704), (140, 2112), (141, 3520),
    (145, 1408), (146, 1728), (150, 1408), (151, 1728), (154, 3840), (157, 2432),
    (160, 704), (161, 2112), (165, 1408), (168, 1728), (169, 1408), (174, 1728),
    (175, 5248), (176, 3840), (180, 704), (181, 2112), (183, 1408), (188, 1728),
    (189, 1408), (193, 1728), (195, 5248), (196, 3840), (202, 2112), (203, 704),
    (208, 1408), (210, 1728), (214, 1408), (216, 1728), (218, 3840), (219, 2432),
    (221, 196864), (222, 29760), (224, 31872), (225, 31872), (226, 499968), (227, 47616),
    (228, 47616), (229, 23808), (230, 33984), (232, 475008), (233, 93696), (234, 40320),
    (236, 475008), (237, 93696), (238, 40320), (240, 19584), (241, 749280), (242, 132864),
    (243, 84960), (245, 475008), (246, 93696), (247, 40320), (249, 475008), (250, 93696),
    (251, 40320), (253, 19584), (254, 477673), (255, 73333), (256, 39846), (257, 6144),
    (258, 29056), (259, 29056), (260, 499968), (261, 47616), (262, 47616), (263, 23808),
    (315, 7680), (316, 7680), (319, 7680), (320, 7680), (325, 19968), (327, 19968),
    (329, 19968), (331, 19968), (333, 19708), (339, 4224), (342, 4224), (345, 1408),
    (350, 1408), (357, 16992), (358, 16992), (361, 3362), (362, 546), (366, 2816),
    (368, 2816), (369, 5621), (376, 23104), (379, 14656), (384, 6272), (385, 11904),
    (386, 11904), (387, 2176), (388, 8448), (389, 8448), (400, 3456), (404, 3456),
    (406, 10880), (407, 10880), (410, 3456), (413, 3456), (425, 5952), (426, 5952),
    (428, 2816), (429, 4224), (430, 2816), (431, 2816), (432, 4224), (433, 2816),
    (434, 2816), (435, 5952), (436, 5952), (437, 2816), (438, 2816), (441, 2816),
    (442, 4224), (444, 2816), (445, 2816), (447, 4224), (448, 2816), (449, 2816),
    (450, 5952), (451, 5952), (452, 2816), (453, 2816), (460, 5952), (461, 5952),
    (464, 14336), (465, 47616), (466, 23808), (470, 23808), (474, 161280), (475, 120960),
    (476, 80640), (477, 40320), (478, 87552), (479, 47232), (480, 13824), (481, 161280),
    (482, 120960), (483, 80640), (484, 40320), (485, 87552), (486, 47232), (487, 13824),
    (489, 531456), (490, 446496), (491, 361536), (492, 276576), (493, 398592), (494, 313632),
    (495, 265728), (496, 132864), (498, 161280), (499, 120960), (500, 80640), (501, 40320),
    (502, 87552), (503, 47232), (504, 13824), (506, 161280), (507, 120960), (508, 80640),
    (509, 40320), (510, 87552), (511, 47232), (512, 13824), (514, 94962), (515, 61260),
    (516, 27558), (518, 47481), (519, 13779), (521, 17787), (523, 47616), (524, 23808),
    (528, 23808), (533, 50496), (534, 74496), (535, 74496), (536, 88000), (537, 77568),
    (538, 77568), (539, 32256), (540, 32256)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node24_checked : check (⟨[(260, -1)], -1⟩ :: ⟨[(224, 1)], 14⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(224, 1)], 15⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 16⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 17⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 18⟩ :: rows) node24 = true :=
  by decide +kernel

private def node12 : Refutation 314 :=
  .split 260 0 node13 node24

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node12_checked : check (⟨[(224, 1)], 14⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(224, 1)], 15⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 16⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 17⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 18⟩ :: rows) node12 = true :=
  Bool.and_eq_true_iff.mpr ⟨node13_checked, node24_checked⟩

private def node25 : Refutation 314 :=
  (.combination [
    (0, 41473935360), (1, 70441302360), (3, 70441302360), (4, 49348174590), (6, 44458907922), (7, 17717851008),
    (9, 44236107520), (11, 55405390040), (12, 7969395720), (14, 4126482360), (15, 4126482360), (21, 4126482360),
    (23, 4126482360), (25, 2656465240), (30, 4126482360), (32, 3852189770), (33, 6782947600), (37, 4126482360),
    (38, 6568449030), (39, 6782947600), (40, 4126482360), (41, 4126482360), (43, 8252964720), (44, 8252964720),
    (48, 7978672130), (49, 10694931390), (50, 1000799000), (54, 3852189770), (55, 4126482360), (61, 6568449030),
    (62, 4126482360), (65, 4126482360), (66, 4126482360), (67, 14821413750), (68, 12105154490), (71, 2656465240),
    (74, 2656465240), (75, 8252964720), (77, 8252964720), (82, 6782947600), (84, 6782947600), (87, 6782947600),
    (90, 6782947600), (96, 4126482360), (97, 4126482360), (98, 15035912320), (99, 15035912320), (102, 1000799000),
    (105, 1000799000), (106, 3125683360), (108, 3125683360), (109, 1655666240), (114, 5127281360), (116, 6782947600),
    (117, 3852189770), (121, 5127281360), (122, 6782947600), (123, 6568449030), (124, 4126482360), (125, 4126482360),
    (127, 8252964720), (128, 8252964720), (131, 31952286080), (132, 20348842800), (177, 1718596880), (198, 1718596880),
    (209, 1718596880), (215, 1718596880), (218, 1718596880), (220, 156903386640), (221, 20348842800), (223, 16440196344),
    (224, 8745399520), (225, 122695846416), (226, 20755171008), (227, 9681514128), (228, 1518660000), (229, 11846994016),
    (231, 287079320814), (232, 56015477232), (233, 21005803962), (235, 353899298610), (236, 69053521680), (237, 25895070630),
    (240, 422781730800), (241, 79880715200), (242, 31952286080), (244, 360787807380), (245, 70441302360), (246, 26639355600),
    (248, 360787807380), (249, 70441302360), (250, 26639355600), (253, 376817751120), (254, 60063453280), (255, 34016500640),
    (256, 4966998720), (257, 15268539000), (258, 8745399520), (259, 60384821640), (260, 11530902240), (261, 5613036000),
    (269, 69620659680), (270, 11603443280), (286, 11530902240), (287, 1921817040), (293, 1399670272), (294, 871732433),
    (295, 56854655), (296, 1865663800), (298, 1720238520), (299, 2188407936), (300, 2656465240), (301, 936226720),
    (302, 1244061104), (304, 11603443280), (307, 8946978040), (309, 5473241059), (310, 3028607725), (312, 2900015976),
    (318, 231296780), (319, 231296780), (322, 4429462752), (323, 3852189770), (324, 14003869308), (325, 6568449030),
    (326, 17263380420), (327, 20348842800), (328, 17461080780), (330, 17461080780), (332, 14005701040), (334, 2882725560),
    (339, 4429462752), (342, 2173007408), (345, 4601322440), (360, 688071520), (361, 688071520), (362, 1718596880),
    (370, 7026802640), (373, 7026802640), (375, 4126482360), (378, 4126482360), (379, 1000799000), (380, 1000799000),
    (405, 1655666240), (406, 2656465240), (407, 6782947600), (408, 6782947600), (409, 6782947600), (410, 6782947600),
    (411, 6782947600), (412, 6782947600), (415, 1000799000), (464, 29614096512), (465, 21451242384), (466, 13288388256),
    (467, 6644194128), (469, 14807048256), (470, 6644194128), (473, 84023215848), (474, 63017411886), (475, 42011607924),
    (476, 21005803962), (477, 42011607924), (478, 21005803962), (480, 103580282520), (481, 77685211890), (482, 51790141260),
    (483, 25895070630), (484, 51790141260), (485, 25895070630), (488, 127809144320), (489, 95856858240), (490, 63904572160),
    (491, 31952286080), (492, 68277271920), (493, 36324985840), (494, 8745399520), (495, 10260055520), (497, 106557422400),
    (498, 79918066800), (499, 53278711200), (500, 26639355600), (501, 53577200820), (502, 26937845220), (503, 596979240),
    (505, 106557422400), (506, 79918066800), (507, 53278711200), (508, 26639355600), (509, 53577200820), (510, 26937845220),
    (511, 596979240), (513, 82181507040), (514, 53132005120), (515, 24082503200), (517, 41090753520), (518, 12041251600),
    (520, 5893348320), (522, 17296353360), (523, 11683317360), (524, 6070281360), (525, 457245360), (527, 8648176680),
    (528, 3035140680), (532, 37713012480), (533, 41783038154), (534, 36804500590), (535, 46229100976), (536, 45738662170),
    (537, 41931781950)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node25_checked : check (⟨[(224, -1)], -15⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(224, 1)], 15⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 16⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 17⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 18⟩ :: rows) node25 = true :=
  by decide +kernel

private def node11 : Refutation 314 :=
  .split 224 14 node12 node25

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node11_checked : check (⟨[(285, 1)], 0⟩ :: ⟨[(224, 1)], 15⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 16⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 17⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 18⟩ :: rows) node11 = true :=
  Bool.and_eq_true_iff.mpr ⟨node12_checked, node25_checked⟩

private def node26 : Refutation 314 :=
  (.combination [
    (0, 1713810), (2, 110880), (3, 101760), (5, 110880), (6, 48096), (8, 84256),
    (10, 115936), (11, 12752), (12, 2848), (13, 11264), (14, 13088), (15, 2784),
    (16, 2784), (17, 1024), (20, 12288), (21, 8480), (22, 8480), (25, 11264),
    (30, 1824), (31, 1824), (32, 1824), (34, 2848), (35, 11264), (36, 13088),
    (37, 11264), (39, 2848), (42, 16960), (43, 15936), (44, 2784), (46, 3808),
    (47, 18784), (48, 18784), (49, 1824), (50, 7456), (53, 10304), (57, 5632),
    (60, 8480), (61, 3648), (64, 8480), (65, 5632), (66, 28224), (67, 31872),
    (68, 11264), (69, 11264), (71, 6656), (72, 3808), (74, 28224), (79, 11264),
    (80, 9440), (81, 7456), (83, 10304), (86, 5632), (88, 19744), (92, 3648),
    (95, 8480), (96, 5632), (98, 31872), (99, 11264), (100, 11264), (102, 1024),
    (104, 1824), (105, 12288), (106, 8480), (107, 8480), (110, 13088), (118, 2848),
    (119, 11264), (120, 14912), (122, 11264), (123, 2848), (126, 16960), (127, 15936),
    (130, 107392), (131, 29648), (134, 9376), (138, 9376), (139, 9376), (142, 9376),
    (143, 9376), (158, 9376), (159, 9376), (164, 9376), (165, 9376), (178, 9376),
    (179, 9376), (182, 9376), (183, 9376), (200, 9376), (201, 9376), (205, 9376),
    (206, 9376), (219, 401744), (220, 36288), (221, 21488), (222, 41920), (223, 29648),
    (224, 861408), (225, 107232), (226, 107232), (227, 29568), (228, 36288), (230, 558000),
    (231, 110880), (232, 51840), (234, 602976), (235, 113152), (236, 87712), (237, 5696),
    (238, 6096), (239, 1040496), (240, 124192), (241, 79264), (242, 27824), (243, 558000),
    (244, 110880), (245, 51840), (247, 936624), (248, 132832), (249, 107392), (250, 15536),
    (252, 829767), (253, 121344), (254, 83218), (255, 18544), (256, 41920), (257, 29648),
    (258, 578208), (259, 75680), (260, 75680), (261, 13792), (263, 48096), (264, 8016),
    (274, 466464), (277, 77744), (287, 361266), (291, 60211), (297, 13712), (298, 80),
    (301, 15856), (305, 2064), (308, 11648), (309, 9840), (313, 14112), (314, 23184),
    (318, 23184), (323, 20880), (326, 29952), (327, 20880), (329, 14112), (330, 28224),
    (331, 19063), (338, 5632), (344, 5632), (348, 17533), (359, 1318), (360, 1318),
    (374, 22496), (375, 16800), (377, 29952), (378, 16800), (382, 1824), (383, 14112),
    (385, 9440), (386, 15936), (392, 16960), (398, 4672), (399, 4672), (407, 4672),
    (408, 4672), (420, 16960), (422, 18752), (424, 18752), (430, 18752), (434, 18752),
    (445, 18752), (449, 18752), (456, 1219), (459, 18752), (463, 203424), (464, 125760),
    (465, 48096), (468, 125760), (469, 48096), (470, 48096), (472, 207360), (473, 155520),
    (474, 103680), (475, 51840), (476, 117360), (477, 65520), (478, 27360), (479, 316672),
    (480, 234656), (481, 152640), (482, 76320), (483, 209216), (484, 127200), (485, 101760),
    (487, 150112), (488, 98672), (489, 47232), (490, 23616), (491, 83696), (492, 32256),
    (493, 17280), (494, 68544), (496, 207360), (497, 155520), (498, 103680), (499, 51840),
    (500, 117360), (501, 65520), (502, 27360), (504, 336352), (505, 244496), (506, 152640),
    (507, 76320), (508, 233168), (509, 141312), (510, 129984), (511, 84672), (512, 175478),
    (513, 110804), (514, 46130), (516, 91741), (517, 27067), (518, 8004), (521, 219968),
    (522, 158080), (523, 96192), (524, 48096), (526, 158080), (527, 96192), (528, 96192),
    (529, 48096), (531, 42080), (532, 81568), (533, 108816), (534, 84416), (535, 81568),
    (536, 123728), (537, 54192), (538, 48096)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node26_checked : check (⟨[(285, -1)], -1⟩ :: ⟨[(224, 1)], 15⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 16⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 17⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 18⟩ :: rows) node26 = true :=
  by decide +kernel

private def node10 : Refutation 314 :=
  .split 285 0 node11 node26

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node10_checked : check (⟨[(224, 1)], 15⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 16⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 17⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 18⟩ :: rows) node10 = true :=
  Bool.and_eq_true_iff.mpr ⟨node11_checked, node26_checked⟩

private def node27 : Refutation 314 :=
  (.combination [
    (0, 1207082861460), (1, 2511706840524), (2, 1382081988699), (4, 1392226509591), (5, 553601498688), (7, 1562650868940),
    (9, 1749127704471), (10, 256957526091), (12, 121393542060), (13, 125338633518), (16, 33103886424), (17, 33103886424),
    (19, 154497428484), (21, 158442519942), (22, 33103886424), (23, 165903389715), (28, 88289655636), (30, 164967746631),
    (31, 254193045351), (35, 92234747094), (36, 160459070679), (37, 7460869773), (38, 126089931093), (39, 126089931093),
    (41, 247483473153), (42, 251428564611), (46, 286361288691), (47, 285797704197), (48, 24329839170), (52, 164967746631),
    (53, 121393542060), (59, 160459070679), (60, 125338633518), (63, 126089931093), (64, 126089931093), (65, 407942543832),
    (66, 416396311242), (69, 132799503291), (72, 132799503291), (73, 242787084120), (80, 254193045351), (82, 254193045351),
    (85, 7460869773), (88, 7460869773), (91, 250677267036), (94, 126089931093), (95, 126089931093), (96, 254944342926),
    (97, 505621609962), (100, 24329839170), (103, 24329839170), (104, 97063702890), (106, 101008794348), (107, 108469664121),
    (112, 145723381230), (114, 254193045351), (115, 164967746631), (119, 149668472688), (120, 7460869773), (121, 160459070679),
    (122, 126089931093), (123, 126089931093), (125, 247483473153), (126, 251428564611), (129, 1066341274236), (130, 621399219462),
    (136, 5316475290), (137, 13828099908), (138, 13828099908), (140, 13828099908), (141, 13828099908), (142, 13828099908),
    (144, 13828099908), (145, 13828099908), (146, 13828099908), (147, 13828099908), (149, 13828099908), (150, 13828099908),
    (152, 13828099908), (153, 13828099908), (155, 13828099908), (156, 8511624618), (157, 13828099908), (158, 13828099908),
    (159, 13828099908), (160, 13828099908), (161, 13828099908), (175, 18656696016), (176, 5316475290), (179, 5316475290),
    (180, 5316475290), (183, 5316475290), (186, 5316475290), (189, 5316475290), (194, 5316475290), (195, 5316475290),
    (196, 23973171306), (198, 5316475290), (201, 5316475290), (203, 5316475290), (206, 5316475290), (207, 18656696016),
    (209, 5316475290), (212, 5316475290), (213, 18656696016), (215, 5316475290), (216, 23973171306), (218, 5057905005804),
    (219, 662883519186), (221, 527509176978), (222, 377933917536), (223, 8575538825700), (224, 1100109226776), (225, 754108290096),
    (226, 273253864044), (227, 300910063860), (229, 9669773542806), (230, 1887129749484), (231, 709440079356), (233, 9549730045584),
    (234, 1863459200736), (235, 699295558464), (238, 13375267840494), (239, 2390313298464), (240, 1082290700106), (241, 109236283254),
    (242, 12732096922776), (243, 2511706840524), (244, 1082290700106), (246, 6772523221170), (247, 1201611110490), (248, 512391496806),
    (249, 52500058324), (251, 12067245242136), (252, 1930586886102), (253, 1149261451632), (254, 183968008581), (255, 341436205572),
    (256, 381306142056), (257, 2036027611422), (258, 394543432080), (259, 161946309042), (267, 2171840731956), (268, 361973455326),
    (273, 462143122056), (276, 77023853676), (284, 394543432080), (285, 65757238680), (286, 603765931524), (290, 100627655254),
    (291, 100403272452), (294, 15451665810), (297, 126134066184), (298, 284949601650), (302, 224143651536), (303, 9240276024),
    (307, 178450597440), (308, 183522857886), (310, 264013588020), (317, 84951606642), (320, 138400374672), (321, 164967746631),
    (322, 470604821838), (323, 160459070679), (324, 465532561392), (325, 510041610246), (326, 534326286858), (328, 281828233526),
    (330, 390662717235), (332, 98635858020), (337, 110744174856), (343, 147070079814), (348, 152069599724), (358, 22323583842),
    (359, 22323583842), (360, 18656696016), (368, 185456668488), (371, 169507242618), (373, 126089931093), (376, 126089931093),
    (380, 5316475290), (388, 751297575), (389, 4696389033), (393, 33103886424), (396, 751297575), (399, 4696389033),
    (403, 108469664121), (404, 165903389715), (405, 254944342926), (406, 254193045351), (407, 254193045351), (408, 12157258806),
    (409, 7460869773), (410, 7460869773), (413, 24329839170), (415, 751297575), (417, 4696389033), (426, 13828099908),
    (427, 13828099908), (429, 13828099908), (430, 13828099908), (434, 13828099908), (438, 24461050488), (440, 5316475290),
    (442, 24461050488), (443, 5316475290), (446, 24461050488), (450, 19144575198), (453, 24461050488), (454, 10632950580),
    (456, 10632950580), (459, 5316475290), (460, 10632950580), (462, 1376909976120), (463, 896055550068), (464, 415201124016),
    (465, 207600562008), (467, 688454988060), (468, 207600562008), (471, 2837760317424), (472, 2128320238068), (473, 1418880158712),
    (474, 709440079356), (475, 1421235389778), (476, 711795310422), (477, 4710462132), (478, 2797182233856), (479, 2097886675392),
    (480, 1398591116928), (481, 699295558464), (482, 1399255594512), (483, 699960036048), (484, 1328955168), (486, 3673745100900),
    (487, 2700690684048), (488, 1727636267196), (489, 863818133598), (490, 1902709695936), (491, 929655279084), (492, 131674290972),
    (495, 4329162800424), (496, 3246872100318), (497, 2164581400212), (498, 1082290700106), (499, 2351782246758), (500, 1269491546652),
    (501, 374401693092), (503, 1734565637280), (504, 1274674198798), (505, 814782760316), (506, 407391380158), (507, 867282818640),
    (508, 407391380158), (510, 30701940262), (511, 2711912320572), (512, 1746618877521), (513, 781325434470), (515, 1355956160286),
    (516, 390662717235), (520, 591815148120), (521, 429868839078), (522, 267922530036), (523, 105976220994), (525, 295907574060),
    (526, 133961265018), (530, 1152835915728), (531, 1370030635059), (532, 969214524087), (533, 1320759562017), (534, 1444548496071),
    (535, 1237122672483)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node27_checked : check (⟨[(224, -1)], -16⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 16⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 17⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 18⟩ :: rows) node27 = true :=
  by decide +kernel

private def node9 : Refutation 314 :=
  .split 224 15 node10 node27

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node9_checked : check (⟨[(275, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 16⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 17⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 18⟩ :: rows) node9 = true :=
  Bool.and_eq_true_iff.mpr ⟨node10_checked, node27_checked⟩

private def node28 : Refutation 314 :=
  (.combination [
    (0, 732702924), (1, 25424790), (3, 24922560), (4, 18038424), (6, 25749732), (8, 83109038),
    (9, 32233969), (10, 3341622), (11, 200892), (12, 100446), (13, 100446), (14, 100446),
    (17, 100446), (20, 100446), (21, 100446), (22, 100446), (24, 3442068), (25, 100446),
    (27, 3642960), (28, 6884136), (29, 6884136), (31, 100446), (33, 3442068), (35, 3442068),
    (36, 3007419), (39, 3341622), (40, 200892), (42, 100446), (45, 3442068), (46, 3442068),
    (47, 3442068), (51, 3341622), (52, 200892), (55, 100446), (58, 3442068), (62, 3442068),
    (63, 100446), (64, 7085028), (65, 6884136), (66, 6884136), (67, 6884136), (69, 3341622),
    (74, 6449487), (76, 1016352), (77, 5867784), (78, 3442068), (80, 3542514), (83, 200892),
    (85, 334203), (87, 3007419), (88, 434649), (90, 434649), (91, 434649), (92, 434649),
    (93, 3442068), (94, 100446), (95, 6650379), (97, 6884136), (98, 6884136), (99, 100446),
    (102, 3442068), (109, 100446), (111, 3642960), (112, 3442068), (114, 3442068), (115, 3107865),
    (117, 434649), (118, 434649), (120, 434649), (123, 3341622), (124, 200892), (128, 78599432),
    (129, 32535307), (131, 3581076), (136, 3581076), (137, 3581076), (139, 424314), (145, 3581076),
    (146, 3581076), (156, 3581076), (157, 3581076), (166, 3581076), (167, 3581076), (176, 3581076),
    (177, 3156762), (186, 3581076), (187, 3581076), (190, 424314), (198, 3156762), (199, 3581076),
    (209, 3581076), (210, 3581076), (217, 329823141), (218, 18700866), (219, 24577669), (220, 32535307),
    (221, 25945750), (222, 768923961), (223, 83109038), (224, 78599432), (225, 32535307), (226, 18700866),
    (228, 214930164), (229, 33953700), (230, 29444094), (231, 4515570), (232, 677354205), (233, 77557026),
    (234, 62002854), (235, 26066118), (236, 5030963), (237, 804277806), (238, 80550011), (239, 69327632),
    (240, 32869510), (241, 768923961), (242, 83109038), (243, 78599432), (244, 29093239), (245, 441512193),
    (246, 53728858), (247, 39468298), (248, 15455981), (250, 732887853), (251, 83410376), (252, 69129146),
    (253, 27775549), (254, 32535307), (255, 25149338), (256, 388210824), (257, 46850644), (258, 42341038),
    (259, 14406110), (263, 6884136), (265, 1147356), (268, 276384750), (271, 46064125), (272, 22816896),
    (275, 3802816), (280, 233411838), (284, 38901973), (288, 18038424), (289, 3006404), (297, 14406110),
    (301, 18129197), (305, 2926675), (306, 24577669), (311, 8153759), (312, 3442068), (315, 7712220),
    (323, 6131983), (324, 9428073), (325, 3442068), (326, 6884136), (327, 5704224), (329, 7492206),
    (337, 3442068), (341, 7162152), (345, 3442068), (353, 490476), (354, 66162), (358, 424314),
    (372, 3959538), (374, 10308579), (375, 10743228), (377, 10409025), (380, 3341622), (382, 3442068),
    (383, 3442068), (384, 3442068), (385, 6449487), (415, 3442068), (419, 7162152), (421, 7162152),
    (425, 7162152), (431, 7162152), (438, 6737838), (446, 7162152), (450, 424314), (451, 424314),
    (452, 424314), (456, 7162152), (461, 119185886), (462, 73121761), (463, 27057636), (464, 13528818),
    (466, 68612155), (467, 22548030), (468, 18038424), (470, 83798820), (471, 58870296), (472, 33941772),
    (473, 13528818), (474, 54360690), (475, 29432166), (476, 24922560), (477, 91614708), (478, 55677972),
    (479, 19741236), (480, 9870618), (481, 46255783), (482, 10319047), (483, 896858), (485, 76504856),
    (486, 40046734), (487, 3588612), (489, 38252428), (490, 1794306), (492, 22901301), (493, 8090310),
    (494, 139838294), (495, 90332101), (496, 40825908), (497, 20412954), (498, 89264563), (499, 39758370),
    (500, 38690832), (501, 27536544), (502, 65137306), (503, 41124989), (504, 17112672), (505, 8556336),
    (506, 32568653), (507, 8556336), (510, 96285242), (511, 54931645), (512, 13578048), (514, 48142621),
    (515, 6789024), (517, 2109546), (519, 82927492), (520, 54992564), (521, 27057636), (522, 13528818),
    (524, 50482958), (525, 22548030), (526, 18038424), (529, 15453726), (530, 54015799), (531, 32690611),
    (532, 25880376), (533, 61100827), (534, 32328848), (535, 18559781), (536, 13528818)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node28_checked : check (⟨[(275, -1)], -1⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 16⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 17⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 18⟩ :: rows) node28 = true :=
  by decide +kernel

private def node8 : Refutation 314 :=
  .split 275 0 node9 node28

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node8_checked : check (⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 16⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 17⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 18⟩ :: rows) node8 = true :=
  Bool.and_eq_true_iff.mpr ⟨node9_checked, node28_checked⟩

private def node29 : Refutation 314 :=
  (.combination [
    (0, 18), (7, 2), (8, 1), (127, 2), (128, 1), (216, 9),
    (218, 1), (220, 1), (221, 21), (222, 2), (223, 2), (224, 1),
    (225, 1), (231, 21), (232, 2), (233, 2), (234, 1), (236, 21),
    (237, 2), (238, 2), (239, 1), (240, 21), (241, 2), (242, 2),
    (243, 1), (244, 21), (245, 2), (246, 2), (247, 1), (249, 21),
    (250, 2), (251, 2), (252, 1), (254, 1), (273, 6), (274, 1),
    (277, 6), (278, 1), (286, 6), (288, 1), (298, 1), (302, 1),
    (460, 2), (461, 1), (465, 1), (476, 2), (477, 1), (480, 1),
    (484, 2), (485, 1), (488, 1), (493, 2), (494, 1), (497, 1),
    (501, 2), (502, 1), (505, 1), (509, 2), (510, 1), (513, 1),
    (530, 1), (531, 1), (533, 1)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node29_checked : check (⟨[(255, -1)], -1⟩ :: ⟨[(224, 1)], 16⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 17⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 18⟩ :: rows) node29 = true :=
  by decide +kernel

private def node7 : Refutation 314 :=
  .split 255 0 node8 node29

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node7_checked : check (⟨[(224, 1)], 16⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 17⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 18⟩ :: rows) node7 = true :=
  Bool.and_eq_true_iff.mpr ⟨node8_checked, node29_checked⟩

private def node30 : Refutation 314 :=
  (.combination [
    (0, 591171396), (1, 885944424), (2, 384211536), (4, 530984640), (6, 885944424), (7, 338510592),
    (10, 11607936), (18, 11607936), (20, 35784600), (27, 180863232), (28, 35784600), (32, 11607936),
    (33, 59274984), (34, 24176664), (35, 11607936), (36, 11607936), (38, 11607936), (39, 23215872),
    (43, 180863232), (44, 70882920), (45, 35784600), (49, 180863232), (52, 24176664), (54, 11607936),
    (56, 59274984), (57, 23215872), (58, 11607936), (59, 35784600), (60, 11607936), (61, 11607936),
    (62, 70882920), (63, 204079104), (66, 35784600), (69, 35784600), (77, 35784600), (79, 35784600),
    (82, 24176664), (85, 24176664), (88, 23215872), (91, 11607936), (92, 11607936), (93, 35784600),
    (94, 59000472), (97, 35784600), (100, 35784600), (106, 24176664), (108, 24176664), (109, 11607936),
    (111, 11607936), (112, 156686568), (113, 24176664), (114, 24176664), (116, 23215872), (118, 35098320),
    (119, 11607936), (120, 11607936), (122, 35784600), (123, 47392536), (126, 693717396), (127, 337549800),
    (134, 35784600), (135, 35784600), (136, 30954496), (137, 35784600), (138, 35784600), (139, 35784600),
    (140, 10944360), (141, 35784600), (142, 35784600), (143, 35784600), (144, 35784600), (145, 10944360),
    (146, 35784600), (147, 35784600), (149, 35784600), (150, 24840240), (152, 35784600), (153, 35784600),
    (154, 4830104), (155, 4830104), (156, 4830104), (157, 4830104), (158, 4830104), (215, 3093801588),
    (216, 384202420), (217, 60701180), (218, 444903600), (219, 393403188), (220, 6879837732), (221, 851120616),
    (222, 619196676), (223, 233454540), (224, 151426048), (226, 7163220264), (227, 1428534120), (228, 693717396),
    (230, 3072897132), (231, 600632256), (232, 230580276), (234, 21923892), (235, 7821894804), (236, 993298224),
    (237, 693717396), (238, 254372664), (239, 7821894804), (240, 993298224), (241, 693717396), (242, 254372664),
    (243, 3328234845), (244, 533823354), (245, 269066334), (246, 55106061), (248, 7543304340), (249, 993298224),
    (250, 693717396), (251, 231156792), (252, 217707852), (253, 15715812), (254, 1459788639), (255, 289418982),
    (256, 132015762), (264, 484552896), (265, 80758816), (266, 125627088), (269, 20937848), (270, 423611232),
    (273, 70601872), (276, 387983496), (277, 64663916), (278, 358925808), (281, 289418982), (282, 108057465),
    (291, 85094104), (292, 19357712), (295, 51500412), (298, 160825119), (299, 161008869), (305, 231568560),
    (307, 119841948), (310, 126375708), (317, 96052884), (318, 180863232), (319, 251788796), (320, 70882920),
    (321, 146595944), (322, 118961736), (323, 118961736), (325, 105902808), (327, 111223112), (329, 56698983),
    (334, 35428044), (340, 92483583), (341, 35784600), (345, 34333608), (348, 10944360), (365, 31027512),
    (368, 52951404), (370, 94785072), (371, 83177136), (372, 71569200), (373, 21268144), (386, 11607936),
    (401, 35784600), (402, 35784600), (403, 11607936), (404, 35784600), (405, 35784600), (407, 24176664),
    (408, 11607936), (410, 35784600), (412, 24176664), (414, 35784600), (422, 30954496), (423, 4830104),
    (424, 35784600), (426, 4830104), (427, 35784600), (431, 24840240), (435, 35784600), (439, 35784600),
    (443, 35784600), (447, 24840240), (450, 4830104), (459, 1043226384), (460, 657484248), (461, 271742112),
    (462, 119454516), (464, 521613192), (465, 135871056), (468, 2774869584), (469, 2081152188), (470, 1387434792),
    (471, 693717396), (472, 1598124260), (473, 904406864), (474, 421378936), (475, 922321104), (476, 691740828),
    (477, 461160552), (478, 230580276), (479, 468284792), (480, 237704516), (481, 14248480), (483, 1248633600),
    (484, 809288868), (485, 369944136), (486, 184972068), (487, 628669776), (488, 189325044), (489, 8705952),
    (492, 1248633600), (493, 809288868), (494, 369944136), (495, 184972068), (496, 628669776), (497, 189325044),
    (498, 8705952), (500, 745628970), (501, 531668697), (502, 317708424), (503, 158854212), (504, 372814485),
    (505, 158854212), (508, 1387928832), (509, 925368228), (510, 462807624), (511, 231403812), (512, 737010512),
    (513, 274449908), (514, 86092192), (517, 528063048), (518, 396047286), (519, 264031524), (520, 132015762),
    (522, 295343049), (523, 163327287), (524, 62623050), (527, 416124244), (528, 657688656), (529, 472992060),
    (530, 558912008), (531, 680985108), (532, 357404820)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node30_checked : check (⟨[(224, -1)], -17⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 17⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 18⟩ :: rows) node30 = true :=
  by decide +kernel

private def node6 : Refutation 314 :=
  .split 224 16 node7 node30

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node6_checked : check (⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 17⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 18⟩ :: rows) node6 = true :=
  Bool.and_eq_true_iff.mpr ⟨node7_checked, node30_checked⟩

private def node31 : Refutation 314 :=
  (.combination [
    (0, 18), (5, 2), (6, 1), (125, 2), (126, 1), (214, 9),
    (216, 1), (217, 1), (219, 21), (220, 2), (221, 2), (222, 1),
    (223, 1), (225, 21), (226, 2), (227, 2), (228, 1), (234, 21),
    (235, 2), (236, 2), (237, 1), (238, 21), (239, 2), (240, 2),
    (241, 1), (242, 21), (243, 2), (244, 2), (245, 1), (247, 21),
    (248, 2), (249, 2), (250, 1), (251, 1), (267, 6), (268, 1),
    (274, 6), (276, 1), (279, 6), (281, 1), (298, 1), (302, 1),
    (458, 2), (459, 1), (463, 1), (467, 2), (468, 1), (471, 1),
    (482, 2), (483, 1), (486, 1), (491, 2), (492, 1), (495, 1),
    (499, 2), (500, 1), (503, 1), (507, 2), (508, 1), (511, 1),
    (527, 1), (529, 1), (530, 1)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node31_checked : check (⟨[(245, -1)], -1⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 17⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 18⟩ :: rows) node31 = true :=
  by decide +kernel

private def node5 : Refutation 314 :=
  .split 245 0 node6 node31

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node5_checked : check (⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 17⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 18⟩ :: rows) node5 = true :=
  Bool.and_eq_true_iff.mpr ⟨node6_checked, node31_checked⟩

private def node32 : Refutation 314 :=
  (.combination [
    (0, 12), (4, 2), (5, 1), (124, 2), (125, 1), (213, 9),
    (215, 1), (216, 1), (217, 1), (218, 21), (219, 2), (220, 2),
    (221, 1), (223, 1), (228, 21), (229, 2), (230, 2), (231, 1),
    (233, 21), (234, 2), (235, 2), (236, 1), (237, 21), (238, 2),
    (239, 2), (240, 1), (241, 21), (242, 2), (243, 2), (244, 1),
    (246, 21), (247, 2), (248, 2), (249, 1), (265, 6), (267, 1),
    (269, 6), (271, 1), (297, 1), (304, 1), (457, 2), (458, 1),
    (462, 1), (473, 2), (474, 1), (477, 1), (481, 2), (482, 1),
    (485, 1), (490, 2), (491, 1), (494, 1), (498, 2), (499, 1),
    (502, 1), (506, 2), (507, 1), (510, 1), (526, 1), (527, 1)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node32_checked : check (⟨[(235, -1)], -1⟩ :: ⟨[(224, 1)], 17⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 18⟩ :: rows) node32 = true :=
  by decide +kernel

private def node4 : Refutation 314 :=
  .split 235 0 node5 node32

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node4_checked : check (⟨[(224, 1)], 17⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 18⟩ :: rows) node4 = true :=
  Bool.and_eq_true_iff.mpr ⟨node5_checked, node32_checked⟩

private def node33 : Refutation 314 :=
  (.combination [
    (0, 7182), (1, 6384), (3, 12076), (4, 2846), (24, 912), (30, 912),
    (32, 798), (33, 798), (35, 798), (36, 798), (40, 912), (41, 912),
    (44, 798), (46, 912), (47, 798), (48, 798), (49, 798), (51, 798),
    (53, 912), (54, 798), (55, 798), (56, 798), (57, 798), (58, 798),
    (59, 1710), (60, 1710), (88, 798), (89, 798), (90, 798), (91, 798),
    (109, 912), (115, 912), (116, 798), (117, 798), (119, 798), (120, 798),
    (123, 8086), (124, 4442), (137, 126), (142, 126), (148, 126), (168, 126),
    (169, 126), (190, 126), (191, 126), (201, 126), (207, 126), (210, 126),
    (212, 37584), (213, 1862), (214, 2580), (215, 4442), (216, 1986), (217, 90468),
    (218, 9682), (219, 8464), (220, 3791), (221, 1805), (223, 57000), (224, 11172),
    (225, 4446), (227, 60003), (228, 11458), (229, 4732), (230, 143), (231, 798),
    (232, 92484), (233, 12076), (234, 8086), (235, 2846), (236, 92484), (237, 12076),
    (238, 8086), (239, 2846), (240, 58968), (241, 8884), (242, 4894), (243, 1250),
    (244, 798), (245, 92484), (246, 12076), (247, 8086), (248, 2846), (249, 3497),
    (250, 1596), (251, 10857), (252, 2100), (253, 882), (261, 6384), (262, 1064),
    (263, 5772), (264, 2100), (265, 6042), (266, 2319), (267, 6384), (270, 1064),
    (273, 6042), (274, 1007), (275, 612), (278, 2100), (279, 452), (292, 1596),
    (296, 2846), (300, 860), (301, 1820), (302, 817), (304, 945), (314, 525),
    (315, 1710), (316, 2622), (317, 1710), (318, 2622), (319, 1596), (320, 1596),
    (322, 1596), (324, 1596), (326, 525), (331, 1325), (332, 124), (337, 1449),
    (338, 798), (342, 798), (345, 126), (354, 126), (362, 1344), (365, 1344),
    (367, 1596), (373, 798), (374, 798), (382, 798), (383, 798), (399, 798),
    (402, 798), (409, 798), (411, 798), (456, 10732), (457, 6059), (458, 1386),
    (459, 504), (461, 5366), (462, 693), (465, 17784), (466, 13338), (467, 8892),
    (468, 4446), (469, 9234), (470, 4788), (471, 684), (472, 18070), (473, 13481),
    (474, 8892), (475, 4446), (476, 9377), (477, 4788), (478, 684), (480, 15268),
    (481, 10028), (482, 4788), (483, 2394), (484, 7634), (485, 2394), (489, 15268),
    (490, 10028), (491, 4788), (492, 2394), (493, 7634), (494, 2394), (497, 12076),
    (498, 8432), (499, 4788), (500, 2394), (501, 6038), (502, 2394), (505, 15268),
    (506, 10028), (507, 4788), (508, 2394), (509, 7634), (510, 2394), (514, 3150),
    (515, 2268), (516, 1386), (517, 504), (519, 1575), (520, 693), (524, 5054),
    (525, 8546), (526, 6090), (527, 6821), (528, 7601), (529, 5700)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node33_checked : check (⟨[(224, -1)], -18⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 18⟩ :: rows) node33 = true :=
  by decide +kernel

private def node3 : Refutation 314 :=
  .split 224 17 node4 node33

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node3_checked : check (⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 18⟩ :: rows) node3 = true :=
  Bool.and_eq_true_iff.mpr ⟨node4_checked, node33_checked⟩

private def node34 : Refutation 314 :=
  (.combination [
    (0, 1728), (2, 48), (3, 24), (41, 24), (70, 24), (96, 24),
    (105, 24), (112, 24), (122, 48), (123, 24), (211, 216), (212, 16),
    (213, 8), (216, 504), (217, 48), (218, 48), (219, 24), (220, 24),
    (226, 504), (227, 48), (228, 48), (229, 24), (231, 528), (232, 72),
    (233, 48), (234, 15), (235, 504), (236, 48), (237, 48), (238, 24),
    (244, 504), (245, 48), (246, 48), (248, 24), (249, 24), (250, 504),
    (251, 48), (252, 48), (253, 24), (260, 42), (261, 7), (270, 144),
    (273, 24), (275, 144), (278, 24), (280, 144), (283, 24), (291, 24),
    (297, 24), (318, 9), (323, 24), (324, 24), (328, 9), (455, 48),
    (456, 24), (460, 24), (471, 48), (472, 24), (475, 24), (479, 102),
    (480, 69), (481, 36), (482, 18), (483, 54), (484, 21), (485, 6),
    (488, 48), (489, 24), (492, 24), (504, 192), (505, 144), (506, 96),
    (507, 48), (508, 168), (509, 120), (510, 144), (511, 192), (513, 48),
    (514, 24), (518, 24), (523, 16), (526, 48), (527, 48), (528, 48)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node34_checked : check (⟨[(295, -1)], -1⟩ :: ⟨[(224, 1)], 18⟩ :: rows) node34 = true :=
  by decide +kernel

private def node2 : Refutation 314 :=
  .split 295 0 node3 node34

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node2_checked : check (⟨[(224, 1)], 18⟩ :: rows) node2 = true :=
  Bool.and_eq_true_iff.mpr ⟨node3_checked, node34_checked⟩

private def node35 : Refutation 314 :=
  (.combination [
    (0, 5508), (1, 8180), (2, 940), (22, 684), (28, 684), (30, 936),
    (31, 936), (33, 936), (34, 936), (38, 684), (39, 684), (42, 936),
    (44, 684), (45, 936), (46, 936), (47, 936), (49, 936), (51, 684),
    (52, 936), (53, 936), (54, 936), (55, 936), (56, 936), (57, 1620),
    (58, 1620), (86, 936), (87, 936), (88, 936), (89, 936), (107, 684),
    (113, 684), (114, 936), (115, 936), (117, 936), (118, 936), (121, 4472),
    (122, 2812), (132, 900), (135, 126), (140, 126), (146, 126), (166, 126),
    (167, 126), (171, 900), (176, 900), (183, 900), (188, 126), (189, 126),
    (194, 900), (199, 126), (205, 126), (208, 126), (210, 21852), (211, 2202),
    (212, 610), (213, 2812), (214, 2756), (215, 56406), (216, 5372), (217, 5372),
    (218, 2686), (219, 1878), (221, 47232), (222, 9216), (223, 3456), (225, 47778),
    (226, 9268), (227, 3508), (228, 26), (229, 2124), (230, 50448), (231, 8180),
    (232, 7172), (233, 940), (234, 61833), (235, 8180), (236, 5669), (237, 1876),
    (238, 61833), (239, 8180), (240, 5669), (241, 1876), (242, 2124), (243, 60348),
    (244, 8180), (245, 5372), (246, 940), (247, 2214), (248, 1152), (249, 8988),
    (250, 856), (251, 856), (252, 428), (259, 6300), (260, 1050), (261, 4428),
    (263, 4356), (264, 1464), (265, 4428), (268, 738), (271, 4356), (272, 726),
    (294, 1624), (298, 56), (299, 508), (300, 426), (302, 598), (303, 36),
    (313, 1620), (314, 2304), (315, 1620), (316, 2304), (317, 72), (318, 936),
    (320, 936), (322, 1872), (329, 196), (330, 866), (335, 1062), (343, 126),
    (346, 900), (352, 126), (359, 522), (360, 648), (361, 297), (362, 297),
    (363, 648), (364, 522), (365, 1872), (371, 936), (372, 936), (380, 936),
    (381, 936), (397, 936), (400, 936), (407, 936), (409, 936), (454, 5372),
    (455, 2686), (458, 378), (459, 2686), (463, 13824), (464, 10368), (465, 6912),
    (466, 3456), (467, 6912), (468, 3456), (470, 13876), (471, 10394), (472, 6912),
    (473, 3456), (474, 6938), (475, 3456), (478, 20348), (479, 14116), (480, 7884),
    (481, 2592), (482, 13180), (483, 6948), (484, 6012), (487, 11420), (488, 7627),
    (489, 3834), (490, 1917), (491, 6052), (492, 2259), (493, 684), (495, 11420),
    (496, 7627), (497, 3834), (498, 1917), (499, 6052), (500, 2259), (501, 684),
    (503, 15848), (504, 11416), (505, 6984), (506, 3492), (507, 10480), (508, 6048),
    (509, 5112), (510, 6300), (512, 856), (513, 428), (516, 378), (517, 428),
    (522, 4758), (523, 6052), (524, 5996), (525, 5802), (526, 5454), (527, 4392)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node35_checked : check (⟨[(224, -1)], -19⟩ :: rows) node35 = true :=
  by decide +kernel

private def certificate : Refutation 314 :=
  .split 224 18 node2 node35

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem checked : check (rows) certificate = true :=
  Bool.and_eq_true_iff.mpr ⟨node2_checked, node35_checked⟩

private theorem no_profile (x : Fin 314 → ℤ) (h : ∀ r ∈ rows, lhs x r ≤ r.rhs) : False :=
  false_of_checked x rows certificate checked h

open D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
open Q9DisconnectedRowCatalogue

def layout : Bool → Finset Q9MonochromaticProfiles.Mask
  | false => {7, 11}
  | true => {0, 1, 2, 4, 13, 14}

private def exposures : List (Bool × Q9MonochromaticProfiles.Mask) := [(false, 11), (false, 7), (true, 0), (true, 1), (true, 2), (true, 4), (true, 13), (true, 14)]

private def columns : Vector Q9ProfileRows.Variable 314 :=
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
  .edgeSource false 0 0,
  .edgeTarget false 0 0,
  .edgeSource false 0 1,
  .edgeTarget false 0 1,
  .edgeTarget false 0 2,
  .edgeSource false 0 3,
  .chosenDegree false 1 true,
  .chosenDegree false 1 false,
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
  .chosenDegree false 3 false,
  .oppositeDegree false 3 true,
  .oppositeDegree false 3 false,
  .edgeTarget false 3 0,
  .edgeTarget false 3 1,
  .chosenDegree false 4 true,
  .chosenDegree false 4 false,
  .oppositeDegree false 4 true,
  .edgeSource false 4 0,
  .edgeSource false 4 1,
  .edgeSource false 4 3,
  .chosenDegree false 5 true,
  .chosenDegree false 5 false,
  .oppositeDegree false 5 true,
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
  .edgeSource false 8 0,
  .edgeTarget false 8 0,
  .edgeSource false 8 1,
  .edgeTarget false 8 1,
  .edgeSource false 8 2,
  .edgeTarget false 8 2,
  .edgeTarget false 8 3,
  .chosenDegree false 9 true,
  .oppositeDegree false 9 true,
  .oppositeDegree false 9 false,
  .edgeSource false 9 0,
  .edgeTarget false 9 0,
  .chosenDegree false 10 true,
  .chosenDegree false 10 false,
  .oppositeDegree false 10 true,
  .oppositeDegree false 10 false,
  .edgeSource false 10 0,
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
  .chosenDegree false 12 false,
  .oppositeDegree false 12 true,
  .oppositeDegree false 12 false,
  .edgeTarget false 12 0,
  .edgeSource false 12 1,
  .edgeTarget false 12 1,
  .edgeSource false 12 2,
  .edgeTarget false 12 3,
  .chosenDegree false 13 true,
  .oppositeDegree false 13 true,
  .oppositeDegree false 13 false,
  .edgeSource false 13 0,
  .edgeSource false 13 1,
  .edgeSource false 13 2,
  .edgeSource false 13 3,
  .chosenDegree false 14 true,
  .oppositeDegree false 14 false,
  .edgeSource false 14 0,
  .edgeSource false 14 1,
  .edgeSource false 14 2,
  .edgeSource false 14 3,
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
  .edgeSum true 0 false,
  .edgeSum true 1 false,
  .edgeSum true 2 true,
  .edgeSum true 2 false,
  .edgeSum true 3 false,
  .chosenDegree true 0 false,
  .oppositeDegree true 0 true,
  .edgeTarget true 0 2,
  .edgeTarget true 0 3,
  .chosenDegree true 1 false,
  .oppositeDegree true 1 true,
  .edgeTarget true 1 1,
  .edgeTarget true 1 2,
  .edgeTarget true 1 3,
  .chosenDegree true 2 false,
  .oppositeDegree true 2 true,
  .edgeTarget true 2 0,
  .edgeTarget true 2 2,
  .edgeTarget true 2 3,
  .chosenDegree true 3 true,
  .chosenDegree true 3 false,
  .oppositeDegree true 3 true,
  .oppositeDegree true 3 false,
  .edgeTarget true 3 2,
  .edgeTarget true 3 3,
  .chosenDegree true 4 false,
  .oppositeDegree true 4 true,
  .edgeTarget true 4 0,
  .edgeTarget true 4 1,
  .edgeTarget true 4 3,
  .chosenDegree true 5 true,
  .chosenDegree true 5 false,
  .oppositeDegree true 5 true,
  .edgeTarget true 5 1,
  .chosenDegree true 6 true,
  .chosenDegree true 6 false,
  .oppositeDegree true 6 true,
  .oppositeDegree true 6 false,
  .edgeSource true 6 0,
  .edgeTarget true 6 0,
  .chosenDegree true 7 true,
  .oppositeDegree true 7 false,
  .edgeSource true 7 2,
  .edgeSource true 7 3,
  .chosenDegree true 8 true,
  .chosenDegree true 8 false,
  .oppositeDegree true 8 true,
  .oppositeDegree true 8 false,
  .chosenDegree true 9 true,
  .chosenDegree true 9 false,
  .oppositeDegree true 9 true,
  .oppositeDegree true 9 false,
  .edgeSource true 9 0,
  .edgeTarget true 9 1,
  .chosenDegree true 10 true,
  .chosenDegree true 10 false,
  .oppositeDegree true 10 true,
  .oppositeDegree true 10 false,
  .edgeTarget true 10 0,
  .edgeSource true 10 1,
  .chosenDegree true 11 true,
  .oppositeDegree true 11 false,
  .edgeSource true 11 0,
  .edgeSource true 11 1,
  .edgeSource true 11 2,
  .edgeSource true 11 3,
  .chosenDegree true 12 true,
  .chosenDegree true 12 false,
  .oppositeDegree true 12 true,
  .oppositeDegree true 12 false,
  .edgeSource true 12 2,
  .chosenDegree true 13 true,
  .chosenDegree true 13 false,
  .oppositeDegree true 13 true,
  .oppositeDegree true 13 false,
  .edgeTarget true 13 1,
  .edgeTarget true 13 2,
  .chosenDegree true 14 true,
  .chosenDegree true 14 false,
  .oppositeDegree true 14 true,
  .oppositeDegree true 14 false,
  .edgeTarget true 14 0,
  .edgeTarget true 14 2,
  .chosenDegree true 15 true,
  .oppositeDegree true 15 false,
  .edgeTarget true 15 2,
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
  .exposureLink false 11 1,
  .exposureLink false 11 3,
  .exposureCap false 11,
  .exposureLink false 7 1,
  .exposureLink false 7 3,
  .exposureCap false 7,
  .exposureLink true 0 3,
  .exposureCap true 0,
  .exposureLink true 1 3,
  .exposureLink true 1 1,
  .exposureLink true 1 2,
  .exposureCap true 1,
  .exposureLink true 2 3,
  .exposureLink true 2 0,
  .exposureLink true 2 2,
  .exposureCap true 2,
  .exposureLink true 4 3,
  .exposureLink true 4 0,
  .exposureLink true 4 1,
  .exposureCap true 4,
  .exposureLink true 13 2,
  .exposureLink true 13 0,
  .exposureLink true 13 3,
  .exposureLink true 13 1,
  .exposureCap true 13,
  .exposureLink true 14 2,
  .exposureLink true 14 1,
  .exposureLink true 14 3,
  .exposureLink true 14 0,
  .exposureCap true 14,
  .midpointBank 7 1 3 2 1,
  .midpointBank 7 4 5 1 0,
  .midpointBank 7 4 6 0 1,
  .midpointBank 11 1 3 3 1,
  .midpointBank 11 2 3 3 0,
  .midpointJoint 11 1 9 1 3,
  .midpointJoint 11 1 3 3 1,
  .midpointJoint 11 2 10 0 3,
  .midpointJoint 11 13 9 1 2,
  .midpointJoint 11 13 15 2 1,
  .midpointJoint 11 14 10 0 2,
  .midpointJoint 11 14 15 2 0,
  .midpointJoint 7 1 3 2 1,
  .midpointJoint 7 1 5 1 2,
  .midpointJoint 7 2 3 2 0,
  .midpointJoint 7 2 6 0 2,
  .midpointJoint 7 4 5 1 0,
  .midpointJoint 7 4 6 0 1,
  .midpointJoint 7 13 5 1 3,
  .midpointJoint 7 13 15 3 1,
  .midpointJoint 7 14 15 3 0,
  .crossOpposite false 7 0,
  .crossOpposite false 7 1,
  .crossOpposite false 7 2,
  .crossOpposite false 7 3,
  .crossOpposite false 11 0,
  .crossOpposite false 11 1,
  .crossOpposite false 11 2,
  .crossOpposite false 11 3,
  .receiver false 3,
  .mixedFree false 5,
  .receiver false 5,
  .mixedFree false 6,
  .receiver false 6,
  .receiver false 8,
  .receiver false 9,
  .mixedFiveOpposite false 9,
  .receiver false 10,
  .mixedFiveOpposite false 10,
  .receiver false 12,
  .mixedFiveFree false 12,
  .receiver false 15,
  .exposedForeign false 11 0,
  .exposedForeign false 7 0,
  .crossOpposite true 0 3,
  .edgeOverlap true 1 0,
  .crossOpposite true 1 1,
  .crossOpposite true 2 0,
  .edgeOverlap true 2 1,
  .crossOpposite true 4 0,
  .edgeOverlap true 4 2,
  .edgeOverlap true 13 0,
  .crossOpposite true 13 1,
  .crossOpposite true 13 2,
  .edgeOverlap true 13 3,
  .crossOpposite true 14 0,
  .edgeOverlap true 14 1,
  .crossOpposite true 14 2,
  .edgeOverlap true 14 3,
  .crossOpposite true 14 3,
  .mixedFree true 3,
  .mixedFree true 5,
  .mixedFiveOpposite true 6,
  .mixedFree true 8,
  .mixedFiveOpposite true 8,
  .mixedFree true 9,
  .mixedFiveOpposite true 9,
  .mixedFree true 12,
  .mixedFiveOpposite true 12,
  .mixedFree true 15,
  .exposedFree true 0 3,
  .exposedFree true 13 0,
  .exposedForeign true 13 0,
  .exposedFree true 14 0,
  .exposedForeign true 14 0,
  .chosenLowerMixed false 12,
  .chosenLowerMixed true 3,
  .nonneg (.chosen true 7),
  .chosenLowerMixed true 9,
  .chosenLowerMixed true 10,
  .nonneg (.chosen true 11),
  .chosenLowerMixed true 15,
  .nonneg (.opposite false 0),
  .nonneg (.opposite false 1),
  .nonneg (.opposite false 2),
  .nonneg (.opposite false 4),
  .nonneg (.opposite false 13),
  .nonneg (.opposite false 14),
  .nonneg (.opposite true 7),
  .nonneg (.opposite true 11),
  .nonneg (.free false 0),
  .nonneg (.free false 1),
  .nonneg (.free false 2),
  .nonneg (.free false 4),
  .nonneg (.free false 13),
  .nonneg (.free false 14),
  .nonneg (.edge false 1 0),
  .nonneg (.edge false 1 1),
  .nonneg (.edge false 2 0),
  .nonneg (.edge false 2 1),
  .nonneg (.edge false 2 3),
  .nonneg (.edge false 3 2),
  .nonneg (.edge false 4 2),
  .nonneg (.edge false 4 3),
  .nonneg (.edge false 5 0),
  .nonneg (.edge false 5 1),
  .nonneg (.edge false 5 2),
  .nonneg (.edge false 5 3),
  .nonneg (.edge false 6 0),
  .nonneg (.edge false 6 1),
  .nonneg (.edge false 6 2),
  .nonneg (.edge false 6 3),
  .nonneg (.edge false 8 2),
  .nonneg (.edge false 8 3),
  .nonneg (.edge false 9 1),
  .nonneg (.edge false 9 2),
  .nonneg (.edge false 9 3),
  .nonneg (.edge false 10 0),
  .nonneg (.edge false 10 2),
  .nonneg (.edge false 10 3),
  .nonneg (.edge false 12 0),
  .nonneg (.edge false 12 1),
  .nonneg (.edge false 12 3),
  .nonneg (.edge false 13 0),
  .nonneg (.edge false 13 1),
  .nonneg (.edge false 13 2),
  .nonneg (.edge false 14 0),
  .nonneg (.edge false 14 1),
  .nonneg (.edge false 14 2),
  .nonneg (.edge true 1 0),
  .nonneg (.edge true 2 1),
  .nonneg (.edge true 3 0),
  .nonneg (.edge true 3 1),
  .nonneg (.edge true 3 3),
  .nonneg (.edge true 4 2),
  .nonneg (.edge true 5 0),
  .nonneg (.edge true 5 2),
  .nonneg (.edge true 5 3),
  .nonneg (.edge true 6 1),
  .nonneg (.edge true 6 2),
  .nonneg (.edge true 6 3),
  .nonneg (.edge true 7 0),
  .nonneg (.edge true 7 1),
  .nonneg (.edge true 7 2),
  .nonneg (.edge true 7 3),
  .nonneg (.edge true 8 0),
  .nonneg (.edge true 8 2),
  .nonneg (.edge true 8 3),
  .nonneg (.edge true 9 0),
  .nonneg (.edge true 9 1),
  .nonneg (.edge true 9 2),
  .nonneg (.edge true 9 3),
  .nonneg (.edge true 10 0),
  .nonneg (.edge true 10 1),
  .nonneg (.edge true 10 2),
  .nonneg (.edge true 10 3),
  .nonneg (.edge true 11 0),
  .nonneg (.edge true 11 1),
  .nonneg (.edge true 11 2),
  .nonneg (.edge true 11 3),
  .nonneg (.edge true 12 0),
  .nonneg (.edge true 12 1),
  .nonneg (.edge true 12 3),
  .nonneg (.edge true 13 3),
  .nonneg (.edge true 14 1),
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
  .nonneg (.mix 3 1 5),
  .nonneg (.mix 3 2 1),
  .nonneg (.mix 3 2 2),
  .nonneg (.mix 3 3 1),
  .nonneg (.mix 3 5 1),
  .nonneg (.mix 5 1 1),
  .nonneg (.mix 5 1 2),
  .nonneg (.mix 5 1 3),
  .nonneg (.mix 5 1 4),
  .nonneg (.mix 5 2 1),
  .nonneg (.mix 5 2 2),
  .nonneg (.mix 5 3 1),
  .nonneg (.mix 6 1 1),
  .nonneg (.mix 6 1 2),
  .nonneg (.mix 6 1 3),
  .nonneg (.mix 6 1 4),
  .nonneg (.mix 6 2 1),
  .nonneg (.mix 6 2 2),
  .nonneg (.mix 6 3 1),
  .nonneg (.mix 6 5 1),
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
  .nonneg (.mix 12 1 1),
  .nonneg (.mix 12 1 2),
  .nonneg (.mix 12 1 3),
  .nonneg (.mix 12 1 4),
  .nonneg (.mix 12 2 1),
  .nonneg (.mix 12 2 2),
  .nonneg (.mix 12 3 1),
  .nonneg (.mix 12 4 1),
  .nonneg (.mix 12 5 1),
  .nonneg (.mix 15 1 1),
  .nonneg (.mix 15 1 2),
  .nonneg (.mix 15 1 3),
  .nonneg (.mix 15 1 4),
  .nonneg (.mix 15 1 5),
  .nonneg (.mix 15 2 1),
  .nonneg (.mix 15 2 2),
  .nonneg (.mix 15 3 1),
  .nonneg (.mix 15 4 1),
  .nonneg (.mix 15 5 1),
  .chosenZero false 0,
  .chosenZero false 1,
  .chosenZero false 2,
  .chosenZero false 4,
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

end Q9DisconnectedEightReplay38
