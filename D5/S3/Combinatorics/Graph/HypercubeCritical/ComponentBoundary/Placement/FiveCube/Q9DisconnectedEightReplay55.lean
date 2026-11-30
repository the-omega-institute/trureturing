/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9DisconnectedEightReplay55
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact integer refutation for a disconnected eight-pure representative. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9IntegerProfileReplay
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9DisconnectedRowCatalogue

-- Generated from disconnected-exact.jsonl line 55 by generate.py.
-- Pure false masks [7, 11] and pure true masks [0, 1, 2, 12, 13, 14].
-- Row comments name the source and its explicit colour, mask and axis arguments.
-- Lean checks the annotations against the exact sparse rows and layout.

/-! Verified row and integer certificates for a transverse orbit representative. -/

set_option autoImplicit false

namespace Q9DisconnectedEightReplay55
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
  -- 4 matrix[3] upper · Q9ProfileRows.edge_sum(false, 0) [equality, left ≤ right]
  ⟨[(96, 1), (100, 1), (104, 1), (108, 1), (112, 1), (116, 1), (120, 1), (124, 1), (128, 1), (132, 1), (136, 1), (140, 1), (144, 1), (148, 1), (152, 1), (156, 1), (224, -1)], 0⟩,
  -- 5 matrix[4] lower · Q9ProfileRows.edge_sum(false, 1) [equality, right ≤ left]
  ⟨[(97, -1), (101, -1), (105, -1), (109, -1), (113, -1), (117, -1), (121, -1), (125, -1), (129, -1), (133, -1), (137, -1), (141, -1), (145, -1), (149, -1), (153, -1), (157, -1), (224, 1)], 0⟩,
  -- 6 matrix[4] upper · Q9ProfileRows.edge_sum(false, 1) [equality, left ≤ right]
  ⟨[(97, 1), (101, 1), (105, 1), (109, 1), (113, 1), (117, 1), (121, 1), (125, 1), (129, 1), (133, 1), (137, 1), (141, 1), (145, 1), (149, 1), (153, 1), (157, 1), (224, -1)], 0⟩,
  -- 7 matrix[5] lower · Q9ProfileRows.edge_sum(false, 2) [equality, right ≤ left]
  ⟨[(98, -1), (102, -1), (106, -1), (110, -1), (114, -1), (118, -1), (122, -1), (126, -1), (130, -1), (134, -1), (138, -1), (142, -1), (146, -1), (150, -1), (154, -1), (158, -1), (224, 1)], 0⟩,
  -- 8 matrix[6] lower · Q9ProfileRows.edge_sum(false, 3) [equality, right ≤ left]
  ⟨[(99, -1), (103, -1), (107, -1), (111, -1), (115, -1), (119, -1), (123, -1), (127, -1), (131, -1), (135, -1), (139, -1), (143, -1), (147, -1), (151, -1), (155, -1), (159, -1), (224, 1)], 0⟩,
  -- 9 matrix[7] lower · Q9ProfileRows.chosen_degree(false, 0) [equality, right ≤ left]
  ⟨[(0, -3), (64, 1), (96, 1), (97, 1), (98, 1), (99, 1)], 0⟩,
  -- 10 matrix[8] upper · Q9ProfileRows.opposite_degree(false, 0) [equality, left ≤ right]
  ⟨[(32, 3), (64, -1), (100, -1), (105, -1), (114, -1), (131, -1)], 0⟩,
  -- 11 matrix[9] upper · Q9ProfileRows.edge_source(false, 0, 0)
  ⟨[(0, -1), (96, 1)], 0⟩,
  -- 12 matrix[10] upper · Q9ProfileRows.edge_target(false, 0, 0)
  ⟨[(33, -1), (96, 1)], 0⟩,
  -- 13 matrix[14] upper · Q9ProfileRows.edge_target(false, 0, 1)
  ⟨[(34, -1), (97, 1)], 0⟩,
  -- 14 matrix[17] upper · Q9ProfileRows.edge_source(false, 0, 2)
  ⟨[(0, -1), (98, 1)], 0⟩,
  -- 15 matrix[21] upper · Q9ProfileRows.edge_source(false, 0, 3)
  ⟨[(0, -1), (99, 1)], 0⟩,
  -- 16 matrix[25] lower · Q9ProfileRows.chosen_degree(false, 1) [equality, right ≤ left]
  ⟨[(1, -3), (65, 1), (100, 1), (101, 1), (102, 1), (103, 1)], 0⟩,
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
  -- 29 matrix[61] lower · Q9ProfileRows.chosen_degree(false, 3) [equality, right ≤ left]
  ⟨[(3, -3), (67, 1), (108, 1), (109, 1), (110, 1), (111, 1)], 0⟩,
  -- 30 matrix[61] upper · Q9ProfileRows.chosen_degree(false, 3) [equality, left ≤ right]
  ⟨[(3, 3), (67, -1), (108, -1), (109, -1), (110, -1), (111, -1)], 0⟩,
  -- 31 matrix[62] lower · Q9ProfileRows.opposite_degree(false, 3) [equality, right ≤ left]
  ⟨[(35, -3), (67, 1), (101, 1), (104, 1), (126, 1), (143, 1)], 0⟩,
  -- 32 matrix[62] upper · Q9ProfileRows.opposite_degree(false, 3) [equality, left ≤ right]
  ⟨[(35, 3), (67, -1), (101, -1), (104, -1), (126, -1), (143, -1)], 0⟩,
  -- 33 matrix[64] upper · Q9ProfileRows.edge_target(false, 3, 0)
  ⟨[(34, -1), (108, 1)], 0⟩,
  -- 34 matrix[68] upper · Q9ProfileRows.edge_target(false, 3, 1)
  ⟨[(33, -1), (109, 1)], 0⟩,
  -- 35 matrix[79] lower · Q9ProfileRows.chosen_degree(false, 4) [equality, right ≤ left]
  ⟨[(4, -3), (68, 1), (112, 1), (113, 1), (114, 1), (115, 1)], 0⟩,
  -- 36 matrix[79] upper · Q9ProfileRows.chosen_degree(false, 4) [equality, left ≤ right]
  ⟨[(4, 3), (68, -1), (112, -1), (113, -1), (114, -1), (115, -1)], 0⟩,
  -- 37 matrix[80] lower · Q9ProfileRows.opposite_degree(false, 4) [equality, right ≤ left]
  ⟨[(36, -3), (68, 1), (98, 1), (116, 1), (121, 1), (147, 1)], 0⟩,
  -- 38 matrix[80] upper · Q9ProfileRows.opposite_degree(false, 4) [equality, left ≤ right]
  ⟨[(36, 3), (68, -1), (98, -1), (116, -1), (121, -1), (147, -1)], 0⟩,
  -- 39 matrix[81] upper · Q9ProfileRows.edge_source(false, 4, 0)
  ⟨[(4, -1), (112, 1)], 0⟩,
  -- 40 matrix[85] upper · Q9ProfileRows.edge_source(false, 4, 1)
  ⟨[(4, -1), (113, 1)], 0⟩,
  -- 41 matrix[90] upper · Q9ProfileRows.edge_target(false, 4, 2)
  ⟨[(32, -1), (114, 1)], 0⟩,
  -- 42 matrix[94] upper · Q9ProfileRows.edge_target(false, 4, 3)
  ⟨[(44, -1), (115, 1)], 0⟩,
  -- 43 matrix[97] lower · Q9ProfileRows.chosen_degree(false, 5) [equality, right ≤ left]
  ⟨[(5, -3), (69, 1), (116, 1), (117, 1), (118, 1), (119, 1)], 0⟩,
  -- 44 matrix[97] upper · Q9ProfileRows.chosen_degree(false, 5) [equality, left ≤ right]
  ⟨[(5, 3), (69, -1), (116, -1), (117, -1), (118, -1), (119, -1)], 0⟩,
  -- 45 matrix[98] lower · Q9ProfileRows.opposite_degree(false, 5) [equality, right ≤ left]
  ⟨[(37, -3), (69, 1), (102, 1), (112, 1), (125, 1), (151, 1)], 0⟩,
  -- 46 matrix[98] upper · Q9ProfileRows.opposite_degree(false, 5) [equality, left ≤ right]
  ⟨[(37, 3), (69, -1), (102, -1), (112, -1), (125, -1), (151, -1)], 0⟩,
  -- 47 matrix[99] upper · Q9ProfileRows.edge_source(false, 5, 0)
  ⟨[(5, -1), (116, 1)], 0⟩,
  -- 48 matrix[100] upper · Q9ProfileRows.edge_target(false, 5, 0)
  ⟨[(36, -1), (116, 1)], 0⟩,
  -- 49 matrix[108] upper · Q9ProfileRows.edge_target(false, 5, 2)
  ⟨[(33, -1), (118, 1)], 0⟩,
  -- 50 matrix[112] upper · Q9ProfileRows.edge_target(false, 5, 3)
  ⟨[(45, -1), (119, 1)], 0⟩,
  -- 51 matrix[115] lower · Q9ProfileRows.chosen_degree(false, 6) [equality, right ≤ left]
  ⟨[(6, -3), (70, 1), (120, 1), (121, 1), (122, 1), (123, 1)], 0⟩,
  -- 52 matrix[115] upper · Q9ProfileRows.chosen_degree(false, 6) [equality, left ≤ right]
  ⟨[(6, 3), (70, -1), (120, -1), (121, -1), (122, -1), (123, -1)], 0⟩,
  -- 53 matrix[116] lower · Q9ProfileRows.opposite_degree(false, 6) [equality, right ≤ left]
  ⟨[(38, -3), (70, 1), (106, 1), (113, 1), (124, 1), (155, 1)], 0⟩,
  -- 54 matrix[116] upper · Q9ProfileRows.opposite_degree(false, 6) [equality, left ≤ right]
  ⟨[(38, 3), (70, -1), (106, -1), (113, -1), (124, -1), (155, -1)], 0⟩,
  -- 55 matrix[121] upper · Q9ProfileRows.edge_source(false, 6, 1)
  ⟨[(6, -1), (121, 1)], 0⟩,
  -- 56 matrix[122] upper · Q9ProfileRows.edge_target(false, 6, 1)
  ⟨[(36, -1), (121, 1)], 0⟩,
  -- 57 matrix[126] upper · Q9ProfileRows.edge_target(false, 6, 2)
  ⟨[(34, -1), (122, 1)], 0⟩,
  -- 58 matrix[130] upper · Q9ProfileRows.edge_target(false, 6, 3)
  ⟨[(46, -1), (123, 1)], 0⟩,
  -- 59 matrix[133] upper · Q9ProfileRows.chosen_degree(false, 7) [equality, left ≤ right]
  ⟨[(7, 3), (71, -1), (124, -1), (125, -1), (126, -1), (127, -1)], 0⟩,
  -- 60 matrix[134] lower · Q9ProfileRows.opposite_degree(false, 7) [equality, right ≤ left]
  ⟨[(39, -3), (71, 1), (110, 1), (117, 1), (120, 1), (159, 1)], 0⟩,
  -- 61 matrix[136] upper · Q9ProfileRows.edge_target(false, 7, 0)
  ⟨[(38, -1), (124, 1)], 0⟩,
  -- 62 matrix[140] upper · Q9ProfileRows.edge_target(false, 7, 1)
  ⟨[(37, -1), (125, 1)], 0⟩,
  -- 63 matrix[144] upper · Q9ProfileRows.edge_target(false, 7, 2)
  ⟨[(35, -1), (126, 1)], 0⟩,
  -- 64 matrix[148] upper · Q9ProfileRows.edge_target(false, 7, 3)
  ⟨[(47, -1), (127, 1)], 0⟩,
  -- 65 matrix[151] lower · Q9ProfileRows.chosen_degree(false, 8) [equality, right ≤ left]
  ⟨[(8, -3), (72, 1), (128, 1), (129, 1), (130, 1), (131, 1)], 0⟩,
  -- 66 matrix[151] upper · Q9ProfileRows.chosen_degree(false, 8) [equality, left ≤ right]
  ⟨[(8, 3), (72, -1), (128, -1), (129, -1), (130, -1), (131, -1)], 0⟩,
  -- 67 matrix[152] lower · Q9ProfileRows.opposite_degree(false, 8) [equality, right ≤ left]
  ⟨[(40, -3), (72, 1), (99, 1), (132, 1), (137, 1), (146, 1)], 0⟩,
  -- 68 matrix[152] upper · Q9ProfileRows.opposite_degree(false, 8) [equality, left ≤ right]
  ⟨[(40, 3), (72, -1), (99, -1), (132, -1), (137, -1), (146, -1)], 0⟩,
  -- 69 matrix[153] upper · Q9ProfileRows.edge_source(false, 8, 0)
  ⟨[(8, -1), (128, 1)], 0⟩,
  -- 70 matrix[157] upper · Q9ProfileRows.edge_source(false, 8, 1)
  ⟨[(8, -1), (129, 1)], 0⟩,
  -- 71 matrix[162] upper · Q9ProfileRows.edge_target(false, 8, 2)
  ⟨[(44, -1), (130, 1)], 0⟩,
  -- 72 matrix[166] upper · Q9ProfileRows.edge_target(false, 8, 3)
  ⟨[(32, -1), (131, 1)], 0⟩,
  -- 73 matrix[169] lower · Q9ProfileRows.chosen_degree(false, 9) [equality, right ≤ left]
  ⟨[(9, -3), (73, 1), (132, 1), (133, 1), (134, 1), (135, 1)], 0⟩,
  -- 74 matrix[169] upper · Q9ProfileRows.chosen_degree(false, 9) [equality, left ≤ right]
  ⟨[(9, 3), (73, -1), (132, -1), (133, -1), (134, -1), (135, -1)], 0⟩,
  -- 75 matrix[170] lower · Q9ProfileRows.opposite_degree(false, 9) [equality, right ≤ left]
  ⟨[(41, -3), (73, 1), (103, 1), (128, 1), (141, 1), (150, 1)], 0⟩,
  -- 76 matrix[170] upper · Q9ProfileRows.opposite_degree(false, 9) [equality, left ≤ right]
  ⟨[(41, 3), (73, -1), (103, -1), (128, -1), (141, -1), (150, -1)], 0⟩,
  -- 77 matrix[171] upper · Q9ProfileRows.edge_source(false, 9, 0)
  ⟨[(9, -1), (132, 1)], 0⟩,
  -- 78 matrix[172] upper · Q9ProfileRows.edge_target(false, 9, 0)
  ⟨[(40, -1), (132, 1)], 0⟩,
  -- 79 matrix[180] upper · Q9ProfileRows.edge_target(false, 9, 2)
  ⟨[(45, -1), (134, 1)], 0⟩,
  -- 80 matrix[184] upper · Q9ProfileRows.edge_target(false, 9, 3)
  ⟨[(33, -1), (135, 1)], 0⟩,
  -- 81 matrix[187] lower · Q9ProfileRows.chosen_degree(false, 10) [equality, right ≤ left]
  ⟨[(10, -3), (74, 1), (136, 1), (137, 1), (138, 1), (139, 1)], 0⟩,
  -- 82 matrix[187] upper · Q9ProfileRows.chosen_degree(false, 10) [equality, left ≤ right]
  ⟨[(10, 3), (74, -1), (136, -1), (137, -1), (138, -1), (139, -1)], 0⟩,
  -- 83 matrix[188] lower · Q9ProfileRows.opposite_degree(false, 10) [equality, right ≤ left]
  ⟨[(42, -3), (74, 1), (107, 1), (129, 1), (140, 1), (154, 1)], 0⟩,
  -- 84 matrix[188] upper · Q9ProfileRows.opposite_degree(false, 10) [equality, left ≤ right]
  ⟨[(42, 3), (74, -1), (107, -1), (129, -1), (140, -1), (154, -1)], 0⟩,
  -- 85 matrix[193] upper · Q9ProfileRows.edge_source(false, 10, 1)
  ⟨[(10, -1), (137, 1)], 0⟩,
  -- 86 matrix[194] upper · Q9ProfileRows.edge_target(false, 10, 1)
  ⟨[(40, -1), (137, 1)], 0⟩,
  -- 87 matrix[198] upper · Q9ProfileRows.edge_target(false, 10, 2)
  ⟨[(46, -1), (138, 1)], 0⟩,
  -- 88 matrix[202] upper · Q9ProfileRows.edge_target(false, 10, 3)
  ⟨[(34, -1), (139, 1)], 0⟩,
  -- 89 matrix[205] upper · Q9ProfileRows.chosen_degree(false, 11) [equality, left ≤ right]
  ⟨[(11, 3), (75, -1), (140, -1), (141, -1), (142, -1), (143, -1)], 0⟩,
  -- 90 matrix[206] lower · Q9ProfileRows.opposite_degree(false, 11) [equality, right ≤ left]
  ⟨[(43, -3), (75, 1), (111, 1), (133, 1), (136, 1), (158, 1)], 0⟩,
  -- 91 matrix[208] upper · Q9ProfileRows.edge_target(false, 11, 0)
  ⟨[(42, -1), (140, 1)], 0⟩,
  -- 92 matrix[212] upper · Q9ProfileRows.edge_target(false, 11, 1)
  ⟨[(41, -1), (141, 1)], 0⟩,
  -- 93 matrix[216] upper · Q9ProfileRows.edge_target(false, 11, 2)
  ⟨[(47, -1), (142, 1)], 0⟩,
  -- 94 matrix[220] upper · Q9ProfileRows.edge_target(false, 11, 3)
  ⟨[(35, -1), (143, 1)], 0⟩,
  -- 95 matrix[223] lower · Q9ProfileRows.chosen_degree(false, 12) [equality, right ≤ left]
  ⟨[(12, -3), (76, 1), (144, 1), (145, 1), (146, 1), (147, 1)], 0⟩,
  -- 96 matrix[224] lower · Q9ProfileRows.opposite_degree(false, 12) [equality, right ≤ left]
  ⟨[(44, -3), (76, 1), (115, 1), (130, 1), (148, 1), (153, 1)], 0⟩,
  -- 97 matrix[224] upper · Q9ProfileRows.opposite_degree(false, 12) [equality, left ≤ right]
  ⟨[(44, 3), (76, -1), (115, -1), (130, -1), (148, -1), (153, -1)], 0⟩,
  -- 98 matrix[225] upper · Q9ProfileRows.edge_source(false, 12, 0)
  ⟨[(12, -1), (144, 1)], 0⟩,
  -- 99 matrix[226] upper · Q9ProfileRows.edge_target(false, 12, 0)
  ⟨[(45, -1), (144, 1)], 0⟩,
  -- 100 matrix[230] upper · Q9ProfileRows.edge_target(false, 12, 1)
  ⟨[(46, -1), (145, 1)], 0⟩,
  -- 101 matrix[233] upper · Q9ProfileRows.edge_source(false, 12, 2)
  ⟨[(12, -1), (146, 1)], 0⟩,
  -- 102 matrix[237] upper · Q9ProfileRows.edge_source(false, 12, 3)
  ⟨[(12, -1), (147, 1)], 0⟩,
  -- 103 matrix[241] lower · Q9ProfileRows.chosen_degree(false, 13) [equality, right ≤ left]
  ⟨[(13, -3), (77, 1), (148, 1), (149, 1), (150, 1), (151, 1)], 0⟩,
  -- 104 matrix[242] lower · Q9ProfileRows.opposite_degree(false, 13) [equality, right ≤ left]
  ⟨[(45, -3), (77, 1), (119, 1), (134, 1), (144, 1), (157, 1)], 0⟩,
  -- 105 matrix[242] upper · Q9ProfileRows.opposite_degree(false, 13) [equality, left ≤ right]
  ⟨[(45, 3), (77, -1), (119, -1), (134, -1), (144, -1), (157, -1)], 0⟩,
  -- 106 matrix[244] upper · Q9ProfileRows.edge_target(false, 13, 0)
  ⟨[(44, -1), (148, 1)], 0⟩,
  -- 107 matrix[247] upper · Q9ProfileRows.edge_source(false, 13, 1)
  ⟨[(13, -1), (149, 1)], 0⟩,
  -- 108 matrix[251] upper · Q9ProfileRows.edge_source(false, 13, 2)
  ⟨[(13, -1), (150, 1)], 0⟩,
  -- 109 matrix[255] upper · Q9ProfileRows.edge_source(false, 13, 3)
  ⟨[(13, -1), (151, 1)], 0⟩,
  -- 110 matrix[259] lower · Q9ProfileRows.chosen_degree(false, 14) [equality, right ≤ left]
  ⟨[(14, -3), (78, 1), (152, 1), (153, 1), (154, 1), (155, 1)], 0⟩,
  -- 111 matrix[260] upper · Q9ProfileRows.opposite_degree(false, 14) [equality, left ≤ right]
  ⟨[(46, 3), (78, -1), (123, -1), (138, -1), (145, -1), (156, -1)], 0⟩,
  -- 112 matrix[261] upper · Q9ProfileRows.edge_source(false, 14, 0)
  ⟨[(14, -1), (152, 1)], 0⟩,
  -- 113 matrix[265] upper · Q9ProfileRows.edge_source(false, 14, 1)
  ⟨[(14, -1), (153, 1)], 0⟩,
  -- 114 matrix[266] upper · Q9ProfileRows.edge_target(false, 14, 1)
  ⟨[(44, -1), (153, 1)], 0⟩,
  -- 115 matrix[269] upper · Q9ProfileRows.edge_source(false, 14, 2)
  ⟨[(14, -1), (154, 1)], 0⟩,
  -- 116 matrix[273] upper · Q9ProfileRows.edge_source(false, 14, 3)
  ⟨[(14, -1), (155, 1)], 0⟩,
  -- 117 matrix[277] lower · Q9ProfileRows.chosen_degree(false, 15) [equality, right ≤ left]
  ⟨[(15, -3), (79, 1), (156, 1), (157, 1), (158, 1), (159, 1)], 0⟩,
  -- 118 matrix[277] upper · Q9ProfileRows.chosen_degree(false, 15) [equality, left ≤ right]
  ⟨[(15, 3), (79, -1), (156, -1), (157, -1), (158, -1), (159, -1)], 0⟩,
  -- 119 matrix[278] lower · Q9ProfileRows.opposite_degree(false, 15) [equality, right ≤ left]
  ⟨[(47, -3), (79, 1), (127, 1), (142, 1), (149, 1), (152, 1)], 0⟩,
  -- 120 matrix[278] upper · Q9ProfileRows.opposite_degree(false, 15) [equality, left ≤ right]
  ⟨[(47, 3), (79, -1), (127, -1), (142, -1), (149, -1), (152, -1)], 0⟩,
  -- 121 matrix[280] upper · Q9ProfileRows.edge_target(false, 15, 0)
  ⟨[(46, -1), (156, 1)], 0⟩,
  -- 122 matrix[284] upper · Q9ProfileRows.edge_target(false, 15, 1)
  ⟨[(45, -1), (157, 1)], 0⟩,
  -- 123 matrix[287] upper · Q9ProfileRows.edge_source(false, 15, 2)
  ⟨[(15, -1), (158, 1)], 0⟩,
  -- 124 matrix[291] upper · Q9ProfileRows.edge_source(false, 15, 3)
  ⟨[(15, -1), (159, 1)], 0⟩,
  -- 125 matrix[295] lower · Q9ProfileRows.chosen_sum(true) [equality, right ≤ left]
  ⟨[(16, -1), (17, -1), (18, -1), (19, -1), (20, -1), (21, -1), (22, -1), (23, -1), (24, -1), (25, -1), (26, -1), (27, -1), (28, -1), (29, -1), (30, -1), (31, -1), (225, 3)], 0⟩,
  -- 126 matrix[296] lower · Q9ProfileRows.opposite_sum(true) [equality, right ≤ left]
  ⟨[(48, -1), (49, -1), (50, -1), (51, -1), (52, -1), (53, -1), (54, -1), (55, -1), (56, -1), (57, -1), (58, -1), (59, -1), (60, -1), (61, -1), (62, -1), (63, -1), (225, 3)], 0⟩,
  -- 127 matrix[297] lower · Q9ProfileRows.free_sum(true) [equality, right ≤ left]
  ⟨[(80, -1), (81, -1), (82, -1), (83, -1), (84, -1), (85, -1), (86, -1), (87, -1), (88, -1), (89, -1), (90, -1), (91, -1), (92, -1), (93, -1), (94, -1), (95, -1), (225, 5)], 0⟩,
  -- 128 matrix[298] lower · Q9ProfileRows.edge_sum(true, 0) [equality, right ≤ left]
  ⟨[(160, -1), (164, -1), (168, -1), (172, -1), (176, -1), (180, -1), (184, -1), (188, -1), (192, -1), (196, -1), (200, -1), (204, -1), (208, -1), (212, -1), (216, -1), (220, -1), (225, 1)], 0⟩,
  -- 129 matrix[299] lower · Q9ProfileRows.edge_sum(true, 1) [equality, right ≤ left]
  ⟨[(161, -1), (165, -1), (169, -1), (173, -1), (177, -1), (181, -1), (185, -1), (189, -1), (193, -1), (197, -1), (201, -1), (205, -1), (209, -1), (213, -1), (217, -1), (221, -1), (225, 1)], 0⟩,
  -- 130 matrix[300] upper · Q9ProfileRows.edge_sum(true, 2) [equality, left ≤ right]
  ⟨[(162, 1), (166, 1), (170, 1), (174, 1), (178, 1), (182, 1), (186, 1), (190, 1), (194, 1), (198, 1), (202, 1), (206, 1), (210, 1), (214, 1), (218, 1), (222, 1), (225, -1)], 0⟩,
  -- 131 matrix[301] upper · Q9ProfileRows.edge_sum(true, 3) [equality, left ≤ right]
  ⟨[(163, 1), (167, 1), (171, 1), (175, 1), (179, 1), (183, 1), (187, 1), (191, 1), (195, 1), (199, 1), (203, 1), (207, 1), (211, 1), (215, 1), (219, 1), (223, 1), (225, -1)], 0⟩,
  -- 132 matrix[302] upper · Q9ProfileRows.chosen_degree(true, 0) [equality, left ≤ right]
  ⟨[(16, 3), (80, -1), (160, -1), (161, -1), (162, -1), (163, -1)], 0⟩,
  -- 133 matrix[303] lower · Q9ProfileRows.opposite_degree(true, 0) [equality, right ≤ left]
  ⟨[(48, -3), (80, 1), (164, 1), (169, 1), (178, 1), (195, 1)], 0⟩,
  -- 134 matrix[320] upper · Q9ProfileRows.chosen_degree(true, 1) [equality, left ≤ right]
  ⟨[(17, 3), (81, -1), (164, -1), (165, -1), (166, -1), (167, -1)], 0⟩,
  -- 135 matrix[321] lower · Q9ProfileRows.opposite_degree(true, 1) [equality, right ≤ left]
  ⟨[(49, -3), (81, 1), (160, 1), (173, 1), (182, 1), (199, 1)], 0⟩,
  -- 136 matrix[327] upper · Q9ProfileRows.edge_target(true, 1, 1)
  ⟨[(51, -1), (165, 1)], 0⟩,
  -- 137 matrix[338] upper · Q9ProfileRows.chosen_degree(true, 2) [equality, left ≤ right]
  ⟨[(18, 3), (82, -1), (168, -1), (169, -1), (170, -1), (171, -1)], 0⟩,
  -- 138 matrix[339] lower · Q9ProfileRows.opposite_degree(true, 2) [equality, right ≤ left]
  ⟨[(50, -3), (82, 1), (161, 1), (172, 1), (186, 1), (203, 1)], 0⟩,
  -- 139 matrix[341] upper · Q9ProfileRows.edge_target(true, 2, 0)
  ⟨[(51, -1), (168, 1)], 0⟩,
  -- 140 matrix[356] lower · Q9ProfileRows.chosen_degree(true, 3) [equality, right ≤ left]
  ⟨[(19, -3), (83, 1), (172, 1), (173, 1), (174, 1), (175, 1)], 0⟩,
  -- 141 matrix[357] lower · Q9ProfileRows.opposite_degree(true, 3) [equality, right ≤ left]
  ⟨[(51, -3), (83, 1), (165, 1), (168, 1), (190, 1), (207, 1)], 0⟩,
  -- 142 matrix[357] upper · Q9ProfileRows.opposite_degree(true, 3) [equality, left ≤ right]
  ⟨[(51, 3), (83, -1), (165, -1), (168, -1), (190, -1), (207, -1)], 0⟩,
  -- 143 matrix[374] lower · Q9ProfileRows.chosen_degree(true, 4) [equality, right ≤ left]
  ⟨[(20, -3), (84, 1), (176, 1), (177, 1), (178, 1), (179, 1)], 0⟩,
  -- 144 matrix[374] upper · Q9ProfileRows.chosen_degree(true, 4) [equality, left ≤ right]
  ⟨[(20, 3), (84, -1), (176, -1), (177, -1), (178, -1), (179, -1)], 0⟩,
  -- 145 matrix[392] lower · Q9ProfileRows.chosen_degree(true, 5) [equality, right ≤ left]
  ⟨[(21, -3), (85, 1), (180, 1), (181, 1), (182, 1), (183, 1)], 0⟩,
  -- 146 matrix[393] lower · Q9ProfileRows.opposite_degree(true, 5) [equality, right ≤ left]
  ⟨[(53, -3), (85, 1), (166, 1), (176, 1), (189, 1), (215, 1)], 0⟩,
  -- 147 matrix[399] upper · Q9ProfileRows.edge_target(true, 5, 1)
  ⟨[(55, -1), (181, 1)], 0⟩,
  -- 148 matrix[410] lower · Q9ProfileRows.chosen_degree(true, 6) [equality, right ≤ left]
  ⟨[(22, -3), (86, 1), (184, 1), (185, 1), (186, 1), (187, 1)], 0⟩,
  -- 149 matrix[411] lower · Q9ProfileRows.opposite_degree(true, 6) [equality, right ≤ left]
  ⟨[(54, -3), (86, 1), (170, 1), (177, 1), (188, 1), (219, 1)], 0⟩,
  -- 150 matrix[413] upper · Q9ProfileRows.edge_target(true, 6, 0)
  ⟨[(55, -1), (184, 1)], 0⟩,
  -- 151 matrix[428] lower · Q9ProfileRows.chosen_degree(true, 7) [equality, right ≤ left]
  ⟨[(23, -3), (87, 1), (188, 1), (189, 1), (190, 1), (191, 1)], 0⟩,
  -- 152 matrix[429] upper · Q9ProfileRows.opposite_degree(true, 7) [equality, left ≤ right]
  ⟨[(55, 3), (87, -1), (174, -1), (181, -1), (184, -1), (223, -1)], 0⟩,
  -- 153 matrix[446] lower · Q9ProfileRows.chosen_degree(true, 8) [equality, right ≤ left]
  ⟨[(24, -3), (88, 1), (192, 1), (193, 1), (194, 1), (195, 1)], 0⟩,
  -- 154 matrix[446] upper · Q9ProfileRows.chosen_degree(true, 8) [equality, left ≤ right]
  ⟨[(24, 3), (88, -1), (192, -1), (193, -1), (194, -1), (195, -1)], 0⟩,
  -- 155 matrix[464] lower · Q9ProfileRows.chosen_degree(true, 9) [equality, right ≤ left]
  ⟨[(25, -3), (89, 1), (196, 1), (197, 1), (198, 1), (199, 1)], 0⟩,
  -- 156 matrix[465] lower · Q9ProfileRows.opposite_degree(true, 9) [equality, right ≤ left]
  ⟨[(57, -3), (89, 1), (167, 1), (192, 1), (205, 1), (214, 1)], 0⟩,
  -- 157 matrix[471] upper · Q9ProfileRows.edge_target(true, 9, 1)
  ⟨[(59, -1), (197, 1)], 0⟩,
  -- 158 matrix[482] lower · Q9ProfileRows.chosen_degree(true, 10) [equality, right ≤ left]
  ⟨[(26, -3), (90, 1), (200, 1), (201, 1), (202, 1), (203, 1)], 0⟩,
  -- 159 matrix[483] lower · Q9ProfileRows.opposite_degree(true, 10) [equality, right ≤ left]
  ⟨[(58, -3), (90, 1), (171, 1), (193, 1), (204, 1), (218, 1)], 0⟩,
  -- 160 matrix[485] upper · Q9ProfileRows.edge_target(true, 10, 0)
  ⟨[(59, -1), (200, 1)], 0⟩,
  -- 161 matrix[500] lower · Q9ProfileRows.chosen_degree(true, 11) [equality, right ≤ left]
  ⟨[(27, -3), (91, 1), (204, 1), (205, 1), (206, 1), (207, 1)], 0⟩,
  -- 162 matrix[501] upper · Q9ProfileRows.opposite_degree(true, 11) [equality, left ≤ right]
  ⟨[(59, 3), (91, -1), (175, -1), (197, -1), (200, -1), (222, -1)], 0⟩,
  -- 163 matrix[518] upper · Q9ProfileRows.chosen_degree(true, 12) [equality, left ≤ right]
  ⟨[(28, 3), (92, -1), (208, -1), (209, -1), (210, -1), (211, -1)], 0⟩,
  -- 164 matrix[519] lower · Q9ProfileRows.opposite_degree(true, 12) [equality, right ≤ left]
  ⟨[(60, -3), (92, 1), (179, 1), (194, 1), (212, 1), (217, 1)], 0⟩,
  -- 165 matrix[536] upper · Q9ProfileRows.chosen_degree(true, 13) [equality, left ≤ right]
  ⟨[(29, 3), (93, -1), (212, -1), (213, -1), (214, -1), (215, -1)], 0⟩,
  -- 166 matrix[537] lower · Q9ProfileRows.opposite_degree(true, 13) [equality, right ≤ left]
  ⟨[(61, -3), (93, 1), (183, 1), (198, 1), (208, 1), (221, 1)], 0⟩,
  -- 167 matrix[543] upper · Q9ProfileRows.edge_target(true, 13, 1)
  ⟨[(63, -1), (213, 1)], 0⟩,
  -- 168 matrix[554] upper · Q9ProfileRows.chosen_degree(true, 14) [equality, left ≤ right]
  ⟨[(30, 3), (94, -1), (216, -1), (217, -1), (218, -1), (219, -1)], 0⟩,
  -- 169 matrix[555] lower · Q9ProfileRows.opposite_degree(true, 14) [equality, right ≤ left]
  ⟨[(62, -3), (94, 1), (187, 1), (202, 1), (209, 1), (220, 1)], 0⟩,
  -- 170 matrix[557] upper · Q9ProfileRows.edge_target(true, 14, 0)
  ⟨[(63, -1), (216, 1)], 0⟩,
  -- 171 matrix[572] lower · Q9ProfileRows.chosen_degree(true, 15) [equality, right ≤ left]
  ⟨[(31, -3), (95, 1), (220, 1), (221, 1), (222, 1), (223, 1)], 0⟩,
  -- 172 matrix[573] lower · Q9ProfileRows.opposite_degree(true, 15) [equality, right ≤ left]
  ⟨[(63, -3), (95, 1), (191, 1), (206, 1), (213, 1), (216, 1)], 0⟩,
  -- 173 matrix[573] upper · Q9ProfileRows.opposite_degree(true, 15) [equality, left ≤ right]
  ⟨[(63, 3), (95, -1), (191, -1), (206, -1), (213, -1), (216, -1)], 0⟩,
  -- 174 matrix[590] lower · Q9ProfileRows.direction_sum() [equality, right ≤ left]
  ⟨[(224, -1), (225, -1)], -43⟩,
  -- 175 matrix[591] upper · Q9ProfileRows.total_cap(0)
  ⟨[(0, 1), (16, 1), (32, 1), (48, 1)], 17⟩,
  -- 176 matrix[592] upper · Q9ProfileRows.exposed_joint_cap(true, 0)
  ⟨[(0, 2), (16, 2), (32, 1), (48, 1)], 29⟩,
  -- 177 matrix[594] upper · Q9ProfileRows.total_cap(1)
  ⟨[(1, 1), (17, 1), (33, 1), (49, 1)], 17⟩,
  -- 178 matrix[597] upper · Q9ProfileRows.total_cap(2)
  ⟨[(2, 1), (18, 1), (34, 1), (50, 1)], 17⟩,
  -- 179 matrix[598] upper · Q9ProfileRows.exposed_joint_cap(true, 2)
  ⟨[(2, 2), (18, 2), (34, 1), (50, 1)], 29⟩,
  -- 180 matrix[601] upper · Q9ProfileRows.mixed_one_hot(3) [equality, left ≤ right]
  ⟨[(226, 1), (227, 1), (228, 1), (229, 1), (230, 1), (231, 1), (232, 1), (233, 1), (234, 1), (235, 1)], 1⟩,
  -- 181 matrix[602] upper · Q9ProfileRows.mixed_chosen(false, 3) [equality, left ≤ right]
  ⟨[(3, 1), (226, -1), (227, -1), (228, -1), (229, -1), (230, -1), (231, -2), (232, -2), (233, -3), (234, -4), (235, -5)], 0⟩,
  -- 182 matrix[603] upper · Q9ProfileRows.mixed_chosen(true, 3) [equality, left ≤ right]
  ⟨[(19, 1), (226, -1), (227, -2), (228, -3), (229, -4), (230, -5), (231, -1), (232, -2), (233, -1), (234, -1), (235, -1)], 0⟩,
  -- 183 matrix[604] upper · Q9ProfileRows.mixed_opposite_cap(3)
  ⟨[(35, 1), (51, 1), (226, -15), (227, -14), (228, -13), (229, -11), (230, -9), (231, -14), (232, -13), (233, -13), (234, -11), (235, -9)], 0⟩,
  -- 184 matrix[606] upper · Q9ProfileRows.mixed_one_hot(4) [equality, left ≤ right]
  ⟨[(236, 1), (237, 1), (238, 1), (239, 1), (240, 1), (241, 1), (242, 1), (243, 1), (244, 1), (245, 1)], 1⟩,
  -- 185 matrix[607] upper · Q9ProfileRows.mixed_chosen(false, 4) [equality, left ≤ right]
  ⟨[(4, 1), (236, -1), (237, -1), (238, -1), (239, -1), (240, -1), (241, -2), (242, -2), (243, -3), (244, -4), (245, -5)], 0⟩,
  -- 186 matrix[608] upper · Q9ProfileRows.mixed_chosen(true, 4) [equality, left ≤ right]
  ⟨[(20, 1), (236, -1), (237, -2), (238, -3), (239, -4), (240, -5), (241, -1), (242, -2), (243, -1), (244, -1), (245, -1)], 0⟩,
  -- 187 matrix[609] upper · Q9ProfileRows.mixed_opposite_cap(4)
  ⟨[(36, 1), (52, 1), (236, -15), (237, -14), (238, -13), (239, -11), (240, -9), (241, -14), (242, -13), (243, -13), (244, -11), (245, -9)], 0⟩,
  -- 188 matrix[611] upper · Q9ProfileRows.mixed_one_hot(5) [equality, left ≤ right]
  ⟨[(246, 1), (247, 1), (248, 1), (249, 1), (250, 1), (251, 1), (252, 1), (253, 1), (254, 1), (255, 1)], 1⟩,
  -- 189 matrix[612] upper · Q9ProfileRows.mixed_chosen(false, 5) [equality, left ≤ right]
  ⟨[(5, 1), (246, -1), (247, -1), (248, -1), (249, -1), (250, -1), (251, -2), (252, -2), (253, -3), (254, -4), (255, -5)], 0⟩,
  -- 190 matrix[613] upper · Q9ProfileRows.mixed_chosen(true, 5) [equality, left ≤ right]
  ⟨[(21, 1), (246, -1), (247, -2), (248, -3), (249, -4), (250, -5), (251, -1), (252, -2), (253, -1), (254, -1), (255, -1)], 0⟩,
  -- 191 matrix[614] upper · Q9ProfileRows.mixed_opposite_cap(5)
  ⟨[(37, 1), (53, 1), (246, -15), (247, -14), (248, -13), (249, -11), (250, -9), (251, -14), (252, -13), (253, -13), (254, -11), (255, -9)], 0⟩,
  -- 192 matrix[616] upper · Q9ProfileRows.mixed_one_hot(6) [equality, left ≤ right]
  ⟨[(256, 1), (257, 1), (258, 1), (259, 1), (260, 1), (261, 1), (262, 1), (263, 1), (264, 1), (265, 1)], 1⟩,
  -- 193 matrix[617] upper · Q9ProfileRows.mixed_chosen(false, 6) [equality, left ≤ right]
  ⟨[(6, 1), (256, -1), (257, -1), (258, -1), (259, -1), (260, -1), (261, -2), (262, -2), (263, -3), (264, -4), (265, -5)], 0⟩,
  -- 194 matrix[618] upper · Q9ProfileRows.mixed_chosen(true, 6) [equality, left ≤ right]
  ⟨[(22, 1), (256, -1), (257, -2), (258, -3), (259, -4), (260, -5), (261, -1), (262, -2), (263, -1), (264, -1), (265, -1)], 0⟩,
  -- 195 matrix[619] upper · Q9ProfileRows.mixed_opposite_cap(6)
  ⟨[(38, 1), (54, 1), (256, -15), (257, -14), (258, -13), (259, -11), (260, -9), (261, -14), (262, -13), (263, -13), (264, -11), (265, -9)], 0⟩,
  -- 196 matrix[620] upper · Q9ProfileRows.total_cap(7)
  ⟨[(7, 1), (23, 1), (39, 1), (55, 1)], 17⟩,
  -- 197 matrix[621] upper · Q9ProfileRows.exposed_joint_cap(false, 7)
  ⟨[(7, 2), (23, 2), (39, 1), (55, 1)], 29⟩,
  -- 198 matrix[624] upper · Q9ProfileRows.mixed_one_hot(8) [equality, left ≤ right]
  ⟨[(266, 1), (267, 1), (268, 1), (269, 1), (270, 1), (271, 1), (272, 1), (273, 1), (274, 1), (275, 1)], 1⟩,
  -- 199 matrix[625] upper · Q9ProfileRows.mixed_chosen(false, 8) [equality, left ≤ right]
  ⟨[(8, 1), (266, -1), (267, -1), (268, -1), (269, -1), (270, -1), (271, -2), (272, -2), (273, -3), (274, -4), (275, -5)], 0⟩,
  -- 200 matrix[626] upper · Q9ProfileRows.mixed_chosen(true, 8) [equality, left ≤ right]
  ⟨[(24, 1), (266, -1), (267, -2), (268, -3), (269, -4), (270, -5), (271, -1), (272, -2), (273, -1), (274, -1), (275, -1)], 0⟩,
  -- 201 matrix[627] upper · Q9ProfileRows.mixed_opposite_cap(8)
  ⟨[(40, 1), (56, 1), (266, -15), (267, -14), (268, -13), (269, -11), (270, -9), (271, -14), (272, -13), (273, -13), (274, -11), (275, -9)], 0⟩,
  -- 202 matrix[629] upper · Q9ProfileRows.mixed_one_hot(9) [equality, left ≤ right]
  ⟨[(276, 1), (277, 1), (278, 1), (279, 1), (280, 1), (281, 1), (282, 1), (283, 1), (284, 1), (285, 1)], 1⟩,
  -- 203 matrix[630] upper · Q9ProfileRows.mixed_chosen(false, 9) [equality, left ≤ right]
  ⟨[(9, 1), (276, -1), (277, -1), (278, -1), (279, -1), (280, -1), (281, -2), (282, -2), (283, -3), (284, -4), (285, -5)], 0⟩,
  -- 204 matrix[631] upper · Q9ProfileRows.mixed_chosen(true, 9) [equality, left ≤ right]
  ⟨[(25, 1), (276, -1), (277, -2), (278, -3), (279, -4), (280, -5), (281, -1), (282, -2), (283, -1), (284, -1), (285, -1)], 0⟩,
  -- 205 matrix[632] upper · Q9ProfileRows.mixed_opposite_cap(9)
  ⟨[(41, 1), (57, 1), (276, -15), (277, -14), (278, -13), (279, -11), (280, -9), (281, -14), (282, -13), (283, -13), (284, -11), (285, -9)], 0⟩,
  -- 206 matrix[634] upper · Q9ProfileRows.mixed_one_hot(10) [equality, left ≤ right]
  ⟨[(286, 1), (287, 1), (288, 1), (289, 1), (290, 1), (291, 1), (292, 1), (293, 1), (294, 1), (295, 1)], 1⟩,
  -- 207 matrix[635] upper · Q9ProfileRows.mixed_chosen(false, 10) [equality, left ≤ right]
  ⟨[(10, 1), (286, -1), (287, -1), (288, -1), (289, -1), (290, -1), (291, -2), (292, -2), (293, -3), (294, -4), (295, -5)], 0⟩,
  -- 208 matrix[636] upper · Q9ProfileRows.mixed_chosen(true, 10) [equality, left ≤ right]
  ⟨[(26, 1), (286, -1), (287, -2), (288, -3), (289, -4), (290, -5), (291, -1), (292, -2), (293, -1), (294, -1), (295, -1)], 0⟩,
  -- 209 matrix[637] upper · Q9ProfileRows.mixed_opposite_cap(10)
  ⟨[(42, 1), (58, 1), (286, -15), (287, -14), (288, -13), (289, -11), (290, -9), (291, -14), (292, -13), (293, -13), (294, -11), (295, -9)], 0⟩,
  -- 210 matrix[638] upper · Q9ProfileRows.total_cap(11)
  ⟨[(11, 1), (27, 1), (43, 1), (59, 1)], 17⟩,
  -- 211 matrix[639] upper · Q9ProfileRows.exposed_joint_cap(false, 11)
  ⟨[(11, 2), (27, 2), (43, 1), (59, 1)], 29⟩,
  -- 212 matrix[641] upper · Q9ProfileRows.total_cap(12)
  ⟨[(12, 1), (28, 1), (44, 1), (60, 1)], 17⟩,
  -- 213 matrix[642] upper · Q9ProfileRows.exposed_joint_cap(true, 12)
  ⟨[(12, 2), (28, 2), (44, 1), (60, 1)], 29⟩,
  -- 214 matrix[644] upper · Q9ProfileRows.total_cap(13)
  ⟨[(13, 1), (29, 1), (45, 1), (61, 1)], 17⟩,
  -- 215 matrix[645] upper · Q9ProfileRows.exposed_joint_cap(true, 13)
  ⟨[(13, 2), (29, 2), (45, 1), (61, 1)], 29⟩,
  -- 216 matrix[647] upper · Q9ProfileRows.total_cap(14)
  ⟨[(14, 1), (30, 1), (46, 1), (62, 1)], 17⟩,
  -- 217 matrix[651] upper · Q9ProfileRows.mixed_one_hot(15) [equality, left ≤ right]
  ⟨[(296, 1), (297, 1), (298, 1), (299, 1), (300, 1), (301, 1), (302, 1), (303, 1), (304, 1), (305, 1)], 1⟩,
  -- 218 matrix[652] upper · Q9ProfileRows.mixed_chosen(false, 15) [equality, left ≤ right]
  ⟨[(15, 1), (296, -1), (297, -1), (298, -1), (299, -1), (300, -1), (301, -2), (302, -2), (303, -3), (304, -4), (305, -5)], 0⟩,
  -- 219 matrix[653] upper · Q9ProfileRows.mixed_chosen(true, 15) [equality, left ≤ right]
  ⟨[(31, 1), (296, -1), (297, -2), (298, -3), (299, -4), (300, -5), (301, -1), (302, -2), (303, -1), (304, -1), (305, -1)], 0⟩,
  -- 220 matrix[654] upper · Q9ProfileRows.mixed_opposite_cap(15)
  ⟨[(47, 1), (63, 1), (296, -15), (297, -14), (298, -13), (299, -11), (300, -9), (301, -14), (302, -13), (303, -13), (304, -11), (305, -9)], 0⟩,
  -- 221 matrix[655] upper · Q9ProfileRows.exposure_link(false, 11, 1)
  ⟨[(280, 1), (306, -1)], 0⟩,
  -- 222 matrix[656] upper · Q9ProfileRows.exposure_link(false, 11, 0)
  ⟨[(290, 1), (306, -1)], 0⟩,
  -- 223 matrix[659] upper · Q9ProfileRows.exposure_cap(false, 11)
  ⟨[(11, 1), (306, 6)], 14⟩,
  -- 224 matrix[661] upper · Q9ProfileRows.exposure_link(false, 7, 1)
  ⟨[(250, 1), (307, -1)], 0⟩,
  -- 225 matrix[662] upper · Q9ProfileRows.exposure_link(false, 7, 0)
  ⟨[(260, 1), (307, -1)], 0⟩,
  -- 226 matrix[664] upper · Q9ProfileRows.exposure_cap(false, 7)
  ⟨[(7, 1), (307, 6)], 14⟩,
  -- 227 matrix[665] upper · Q9ProfileRows.exposure_link(true, 0, 3)
  ⟨[(275, 1), (308, -1)], 0⟩,
  -- 228 matrix[666] upper · Q9ProfileRows.exposure_link(true, 0, 2)
  ⟨[(245, 1), (308, -1)], 0⟩,
  -- 229 matrix[667] upper · Q9ProfileRows.exposure_cap(true, 0)
  ⟨[(16, 1), (308, 6)], 14⟩,
  -- 230 matrix[668] upper · Q9ProfileRows.exposure_link(true, 1, 3)
  ⟨[(285, 1), (309, -1)], 0⟩,
  -- 231 matrix[669] upper · Q9ProfileRows.exposure_link(true, 1, 1)
  ⟨[(235, 1), (309, -1)], 0⟩,
  -- 232 matrix[671] upper · Q9ProfileRows.exposure_cap(true, 1)
  ⟨[(17, 1), (309, 6)], 14⟩,
  -- 233 matrix[672] upper · Q9ProfileRows.exposure_link(true, 2, 3)
  ⟨[(295, 1), (310, -1)], 0⟩,
  -- 234 matrix[673] upper · Q9ProfileRows.exposure_link(true, 2, 0)
  ⟨[(235, 1), (310, -1)], 0⟩,
  -- 235 matrix[674] upper · Q9ProfileRows.exposure_link(true, 2, 2)
  ⟨[(265, 1), (310, -1)], 0⟩,
  -- 236 matrix[675] upper · Q9ProfileRows.exposure_cap(true, 2)
  ⟨[(18, 1), (310, 6)], 14⟩,
  -- 237 matrix[676] upper · Q9ProfileRows.exposure_link(true, 12, 2)
  ⟨[(275, 1), (311, -1)], 0⟩,
  -- 238 matrix[677] upper · Q9ProfileRows.exposure_link(true, 12, 3)
  ⟨[(245, 1), (311, -1)], 0⟩,
  -- 239 matrix[678] upper · Q9ProfileRows.exposure_cap(true, 12)
  ⟨[(28, 1), (311, 6)], 14⟩,
  -- 240 matrix[679] upper · Q9ProfileRows.exposure_link(true, 13, 2)
  ⟨[(285, 1), (312, -1)], 0⟩,
  -- 241 matrix[680] upper · Q9ProfileRows.exposure_link(true, 13, 3)
  ⟨[(255, 1), (312, -1)], 0⟩,
  -- 242 matrix[681] upper · Q9ProfileRows.exposure_link(true, 13, 1)
  ⟨[(305, 1), (312, -1)], 0⟩,
  -- 243 matrix[682] upper · Q9ProfileRows.exposure_cap(true, 13)
  ⟨[(29, 1), (312, 6)], 14⟩,
  -- 244 matrix[683] upper · Q9ProfileRows.exposure_link(true, 14, 2)
  ⟨[(295, 1), (313, -1)], 0⟩,
  -- 245 matrix[684] upper · Q9ProfileRows.exposure_link(true, 14, 3)
  ⟨[(265, 1), (313, -1)], 0⟩,
  -- 246 matrix[685] upper · Q9ProfileRows.exposure_link(true, 14, 0)
  ⟨[(305, 1), (313, -1)], 0⟩,
  -- 247 matrix[686] upper · Q9ProfileRows.exposure_cap(true, 14)
  ⟨[(30, 1), (313, 6)], 14⟩,
  -- 248 matrix[696] upper · Q9ProfileRows.midpoint_caps.1(11, 1, 3, 3, 1)
  ⟨[(11, 1), (17, 1), (35, 1), (51, 1)], 32⟩,
  -- 249 matrix[698] upper · Q9ProfileRows.midpoint_caps.1(11, 2, 3, 3, 0)
  ⟨[(11, 1), (18, 1), (35, 1), (51, 1)], 32⟩,
  -- 250 matrix[703] upper · Q9ProfileRows.midpoint_caps.2(11, 1, 9, 1, 3)
  ⟨[(1, 2), (9, 2), (11, 2), (17, 2), (25, 2), (27, 2), (33, 1), (41, 1), (43, 1), (49, 1), (57, 1), (59, 1)], 76⟩,
  -- 251 matrix[707] upper · Q9ProfileRows.midpoint_caps.2(11, 13, 9, 1, 2)
  ⟨[(9, 2), (11, 2), (13, 2), (25, 2), (27, 2), (29, 2), (41, 1), (43, 1), (45, 1), (57, 1), (59, 1), (61, 1)], 76⟩,
  -- 252 matrix[710] upper · Q9ProfileRows.midpoint_caps.2(11, 14, 15, 2, 0)
  ⟨[(11, 2), (14, 2), (15, 2), (27, 2), (30, 2), (31, 2), (43, 1), (46, 1), (47, 1), (59, 1), (62, 1), (63, 1)], 76⟩,
  -- 253 matrix[711] upper · Q9ProfileRows.midpoint_caps.2(7, 1, 3, 2, 1)
  ⟨[(1, 2), (3, 2), (7, 2), (17, 2), (19, 2), (23, 2), (33, 1), (35, 1), (39, 1), (49, 1), (51, 1), (55, 1)], 76⟩,
  -- 254 matrix[712] upper · Q9ProfileRows.midpoint_caps.2(7, 1, 5, 1, 2)
  ⟨[(1, 2), (5, 2), (7, 2), (17, 2), (21, 2), (23, 2), (33, 1), (37, 1), (39, 1), (49, 1), (53, 1), (55, 1)], 76⟩,
  -- 255 matrix[713] upper · Q9ProfileRows.midpoint_caps.2(7, 2, 3, 2, 0)
  ⟨[(2, 2), (3, 2), (7, 2), (18, 2), (19, 2), (23, 2), (34, 1), (35, 1), (39, 1), (50, 1), (51, 1), (55, 1)], 76⟩,
  -- 256 matrix[714] upper · Q9ProfileRows.midpoint_caps.2(7, 2, 6, 0, 2)
  ⟨[(2, 2), (6, 2), (7, 2), (18, 2), (22, 2), (23, 2), (34, 1), (38, 1), (39, 1), (50, 1), (54, 1), (55, 1)], 76⟩,
  -- 257 matrix[715] upper · Q9ProfileRows.midpoint_caps.2(7, 13, 5, 1, 3)
  ⟨[(5, 2), (7, 2), (13, 2), (21, 2), (23, 2), (29, 2), (37, 1), (39, 1), (45, 1), (53, 1), (55, 1), (61, 1)], 76⟩,
  -- 258 matrix[717] upper · Q9ProfileRows.midpoint_caps.2(7, 14, 6, 0, 3)
  ⟨[(6, 2), (7, 2), (14, 2), (22, 2), (23, 2), (30, 2), (38, 1), (39, 1), (46, 1), (54, 1), (55, 1), (62, 1)], 76⟩,
  -- 259 matrix[718] upper · Q9ProfileRows.midpoint_caps.2(7, 14, 15, 3, 0)
  ⟨[(7, 2), (14, 2), (15, 2), (23, 2), (30, 2), (31, 2), (39, 1), (46, 1), (47, 1), (55, 1), (62, 1), (63, 1)], 76⟩,
  -- 260 matrix[805] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 7, 0)
  ⟨[(7, 1), (54, 1)], 16⟩,
  -- 261 matrix[808] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 7, 1)
  ⟨[(7, 1), (53, 1)], 16⟩,
  -- 262 matrix[814] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 7, 3)
  ⟨[(7, 1), (63, 1)], 16⟩,
  -- 263 matrix[853] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 11, 0)
  ⟨[(11, 1), (58, 1)], 16⟩,
  -- 264 matrix[856] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 11, 1)
  ⟨[(11, 1), (57, 1)], 16⟩,
  -- 265 matrix[859] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 11, 2)
  ⟨[(11, 1), (63, 1)], 16⟩,
  -- 266 matrix[862] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 11, 3)
  ⟨[(11, 1), (51, 1)], 16⟩,
  -- 267 matrix[912] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 3)
  ⟨[(51, 1), (226, -9), (227, -9), (228, -9), (229, -9), (230, -9), (231, -8), (232, -8), (233, -7), (234, -3), (235, -3)], 0⟩,
  -- 268 matrix[916] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 4)
  ⟨[(52, 1), (236, -9), (237, -9), (238, -9), (239, -9), (240, -9), (241, -8), (242, -8), (243, -7), (244, -3), (245, -3)], 0⟩,
  -- 269 matrix[919] upper · Q9ProfileRows.mixed_free_selector(false, 5)
  ⟨[(5, -3), (69, 1), (255, 3)], 0⟩,
  -- 270 matrix[920] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 5)
  ⟨[(53, 1), (246, -9), (247, -9), (248, -9), (249, -9), (250, -9), (251, -8), (252, -8), (253, -7), (254, -3), (255, -3)], 0⟩,
  -- 271 matrix[923] upper · Q9ProfileRows.mixed_free_selector(false, 6)
  ⟨[(6, -3), (70, 1), (265, 3)], 0⟩,
  -- 272 matrix[924] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 6)
  ⟨[(54, 1), (256, -9), (257, -9), (258, -9), (259, -9), (260, -9), (261, -8), (262, -8), (263, -7), (264, -3), (265, -3)], 0⟩,
  -- 273 matrix[928] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 8)
  ⟨[(56, 1), (266, -9), (267, -9), (268, -9), (269, -9), (270, -9), (271, -8), (272, -8), (273, -7), (274, -3), (275, -3)], 0⟩,
  -- 274 matrix[929] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and free_upper/eval_nonneg(false, 8)
  ⟨[(40, -2), (72, 1), (275, 48)], 48⟩,
  -- 275 matrix[931] upper · Q9ProfileRows.mixed_free_selector(false, 9)
  ⟨[(9, -3), (73, 1), (285, 3)], 0⟩,
  -- 276 matrix[932] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 9)
  ⟨[(57, 1), (276, -9), (277, -9), (278, -9), (279, -9), (280, -9), (281, -8), (282, -8), (283, -7), (284, -3), (285, -3)], 0⟩,
  -- 277 matrix[935] upper · Q9ProfileRows.mixed_free_selector(false, 10)
  ⟨[(10, -3), (74, 1), (295, 3)], 0⟩,
  -- 278 matrix[936] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 10)
  ⟨[(58, 1), (286, -9), (287, -9), (288, -9), (289, -9), (290, -9), (291, -8), (292, -8), (293, -7), (294, -3), (295, -3)], 0⟩,
  -- 279 matrix[940] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 15)
  ⟨[(63, 1), (296, -9), (297, -9), (298, -9), (299, -9), (300, -9), (301, -8), (302, -8), (303, -7), (304, -3), (305, -3)], 0⟩,
  -- 280 matrix[942] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 15)
  ⟨[(47, 2), (79, -1), (305, 32)], 32⟩,
  -- 281 matrix[944] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.2(false, 11, 0)
  ⟨[(11, 2), (43, 1), (59, 2)], 29⟩,
  -- 282 matrix[946] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.2(false, 7, 0)
  ⟨[(7, 2), (39, 1), (55, 2)], 29⟩,
  -- 283 matrix[955] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 0, 2)
  ⟨[(16, 1), (36, 1)], 16⟩,
  -- 284 matrix[958] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 0, 3)
  ⟨[(16, 1), (40, 1)], 16⟩,
  -- 285 matrix[964] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 1, 1)
  ⟨[(17, 1), (35, 1)], 16⟩,
  -- 286 matrix[973] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 2, 0)
  ⟨[(18, 1), (35, 1)], 16⟩,
  -- 287 matrix[1099] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 12, 2)
  ⟨[(28, 1), (40, 1)], 16⟩,
  -- 288 matrix[1102] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 12, 3)
  ⟨[(28, 1), (36, 1)], 16⟩,
  -- 289 matrix[1108] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 13, 1)
  ⟨[(29, 1), (47, 1)], 16⟩,
  -- 290 matrix[1117] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 14, 0)
  ⟨[(30, 1), (47, 1)], 16⟩,
  -- 291 matrix[1139] upper · Q9ProfileRows.mixed_free_selector(true, 3)
  ⟨[(19, -3), (83, 1), (230, 3)], 0⟩,
  -- 292 matrix[1143] upper · Q9ProfileRows.mixed_free_selector(true, 4)
  ⟨[(20, -3), (84, 1), (240, 3)], 0⟩,
  -- 293 matrix[1146] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 4)
  ⟨[(52, 2), (84, -1), (240, 32)], 32⟩,
  -- 294 matrix[1155] upper · Q9ProfileRows.mixed_free_selector(true, 8)
  ⟨[(24, -3), (88, 1), (270, 3)], 0⟩,
  -- 295 matrix[1158] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 8)
  ⟨[(56, 2), (88, -1), (270, 32)], 32⟩,
  -- 296 matrix[1167] upper · Q9ProfileRows.mixed_free_selector(true, 15)
  ⟨[(31, -3), (95, 1), (300, 3)], 0⟩,
  -- 297 matrix[1171] upper · Q9ProfileRows.opposite_zero_of_mixed_degree_le_two(true, 0)
  ⟨[(32, 1)], 0⟩,
  -- 298 matrix[1174] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.1(true, 1, 1)
  ⟨[(17, 5), (81, 1)], 74⟩,
  -- 299 matrix[1175] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.2(true, 1, 1)
  ⟨[(17, 2), (33, 2), (49, 1)], 29⟩,
  -- 300 matrix[1176] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.1(true, 2, 0)
  ⟨[(18, 5), (82, 1)], 74⟩,
  -- 301 matrix[1177] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.2(true, 2, 0)
  ⟨[(18, 2), (34, 2), (50, 1)], 29⟩,
  -- 302 matrix[1178] upper · Q9ProfileRows.opposite_zero_of_mixed_degree_le_two(true, 12)
  ⟨[(44, 1)], 0⟩,
  -- 303 matrix[1181] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.1(true, 13, 1)
  ⟨[(29, 5), (93, 1)], 74⟩,
  -- 304 matrix[1182] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.2(true, 13, 1)
  ⟨[(29, 2), (45, 2), (61, 1)], 29⟩,
  -- 305 matrix[1183] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.1(true, 14, 0)
  ⟨[(30, 5), (94, 1)], 74⟩,
  -- 306 matrix[1184] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.2(true, 14, 0)
  ⟨[(30, 2), (46, 2), (62, 1)], 29⟩,
  -- 307 root lower column 4 · Q9ProfileRows.chosen_lower_mixed for .chosen false 4
  ⟨[(4, -1)], -1⟩,
  -- 308 root lower column 8 · Q9ProfileRows.chosen_lower_mixed for .chosen false 8
  ⟨[(8, -1)], -1⟩,
  -- 309 root lower column 19 · Q9ProfileRows.chosen_lower_mixed for .chosen true 3
  ⟨[(19, -1)], -1⟩,
  -- 310 root lower column 21 · Q9ProfileRows.chosen_lower_mixed for .chosen true 5
  ⟨[(21, -1)], -1⟩,
  -- 311 root lower column 22 · Q9ProfileRows.chosen_lower_mixed for .chosen true 6
  ⟨[(22, -1)], -1⟩,
  -- 312 root lower column 23 · Q9ProfileRows.eval_nonneg for .chosen true 7
  ⟨[(23, -1)], 0⟩,
  -- 313 root lower column 25 · Q9ProfileRows.chosen_lower_mixed for .chosen true 9
  ⟨[(25, -1)], -1⟩,
  -- 314 root lower column 26 · Q9ProfileRows.chosen_lower_mixed for .chosen true 10
  ⟨[(26, -1)], -1⟩,
  -- 315 root lower column 27 · Q9ProfileRows.eval_nonneg for .chosen true 11
  ⟨[(27, -1)], 0⟩,
  -- 316 root lower column 31 · Q9ProfileRows.chosen_lower_mixed for .chosen true 15
  ⟨[(31, -1)], -1⟩,
  -- 317 root lower column 32 · Q9ProfileRows.eval_nonneg for .opposite false 0
  ⟨[(32, -1)], 0⟩,
  -- 318 root lower column 33 · Q9ProfileRows.eval_nonneg for .opposite false 1
  ⟨[(33, -1)], 0⟩,
  -- 319 root lower column 34 · Q9ProfileRows.eval_nonneg for .opposite false 2
  ⟨[(34, -1)], 0⟩,
  -- 320 root lower column 44 · Q9ProfileRows.eval_nonneg for .opposite false 12
  ⟨[(44, -1)], 0⟩,
  -- 321 root lower column 45 · Q9ProfileRows.eval_nonneg for .opposite false 13
  ⟨[(45, -1)], 0⟩,
  -- 322 root lower column 46 · Q9ProfileRows.eval_nonneg for .opposite false 14
  ⟨[(46, -1)], 0⟩,
  -- 323 root lower column 55 · Q9ProfileRows.eval_nonneg for .opposite true 7
  ⟨[(55, -1)], 0⟩,
  -- 324 root lower column 59 · Q9ProfileRows.eval_nonneg for .opposite true 11
  ⟨[(59, -1)], 0⟩,
  -- 325 root lower column 64 · Q9ProfileRows.eval_nonneg for .free false 0
  ⟨[(64, -1)], 0⟩,
  -- 326 root lower column 65 · Q9ProfileRows.eval_nonneg for .free false 1
  ⟨[(65, -1)], 0⟩,
  -- 327 root lower column 66 · Q9ProfileRows.eval_nonneg for .free false 2
  ⟨[(66, -1)], 0⟩,
  -- 328 root lower column 76 · Q9ProfileRows.eval_nonneg for .free false 12
  ⟨[(76, -1)], 0⟩,
  -- 329 root lower column 77 · Q9ProfileRows.eval_nonneg for .free false 13
  ⟨[(77, -1)], 0⟩,
  -- 330 root lower column 78 · Q9ProfileRows.eval_nonneg for .free false 14
  ⟨[(78, -1)], 0⟩,
  -- 331 root lower column 96 · Q9ProfileRows.eval_nonneg for .edge false 0 0
  ⟨[(96, -1)], 0⟩,
  -- 332 root lower column 97 · Q9ProfileRows.eval_nonneg for .edge false 0 1
  ⟨[(97, -1)], 0⟩,
  -- 333 root lower column 100 · Q9ProfileRows.eval_nonneg for .edge false 1 0
  ⟨[(100, -1)], 0⟩,
  -- 334 root lower column 101 · Q9ProfileRows.eval_nonneg for .edge false 1 1
  ⟨[(101, -1)], 0⟩,
  -- 335 root lower column 104 · Q9ProfileRows.eval_nonneg for .edge false 2 0
  ⟨[(104, -1)], 0⟩,
  -- 336 root lower column 105 · Q9ProfileRows.eval_nonneg for .edge false 2 1
  ⟨[(105, -1)], 0⟩,
  -- 337 root lower column 108 · Q9ProfileRows.eval_nonneg for .edge false 3 0
  ⟨[(108, -1)], 0⟩,
  -- 338 root lower column 109 · Q9ProfileRows.eval_nonneg for .edge false 3 1
  ⟨[(109, -1)], 0⟩,
  -- 339 root lower column 114 · Q9ProfileRows.eval_nonneg for .edge false 4 2
  ⟨[(114, -1)], 0⟩,
  -- 340 root lower column 115 · Q9ProfileRows.eval_nonneg for .edge false 4 3
  ⟨[(115, -1)], 0⟩,
  -- 341 root lower column 117 · Q9ProfileRows.eval_nonneg for .edge false 5 1
  ⟨[(117, -1)], 0⟩,
  -- 342 root lower column 120 · Q9ProfileRows.eval_nonneg for .edge false 6 0
  ⟨[(120, -1)], 0⟩,
  -- 343 root lower column 121 · Q9ProfileRows.eval_nonneg for .edge false 6 1
  ⟨[(121, -1)], 0⟩,
  -- 344 root lower column 122 · Q9ProfileRows.eval_nonneg for .edge false 6 2
  ⟨[(122, -1)], 0⟩,
  -- 345 root lower column 123 · Q9ProfileRows.eval_nonneg for .edge false 6 3
  ⟨[(123, -1)], 0⟩,
  -- 346 root lower column 130 · Q9ProfileRows.eval_nonneg for .edge false 8 2
  ⟨[(130, -1)], 0⟩,
  -- 347 root lower column 131 · Q9ProfileRows.eval_nonneg for .edge false 8 3
  ⟨[(131, -1)], 0⟩,
  -- 348 root lower column 133 · Q9ProfileRows.eval_nonneg for .edge false 9 1
  ⟨[(133, -1)], 0⟩,
  -- 349 root lower column 136 · Q9ProfileRows.eval_nonneg for .edge false 10 0
  ⟨[(136, -1)], 0⟩,
  -- 350 root lower column 138 · Q9ProfileRows.eval_nonneg for .edge false 10 2
  ⟨[(138, -1)], 0⟩,
  -- 351 root lower column 139 · Q9ProfileRows.eval_nonneg for .edge false 10 3
  ⟨[(139, -1)], 0⟩,
  -- 352 root lower column 144 · Q9ProfileRows.eval_nonneg for .edge false 12 0
  ⟨[(144, -1)], 0⟩,
  -- 353 root lower column 145 · Q9ProfileRows.eval_nonneg for .edge false 12 1
  ⟨[(145, -1)], 0⟩,
  -- 354 root lower column 148 · Q9ProfileRows.eval_nonneg for .edge false 13 0
  ⟨[(148, -1)], 0⟩,
  -- 355 root lower column 149 · Q9ProfileRows.eval_nonneg for .edge false 13 1
  ⟨[(149, -1)], 0⟩,
  -- 356 root lower column 152 · Q9ProfileRows.eval_nonneg for .edge false 14 0
  ⟨[(152, -1)], 0⟩,
  -- 357 root lower column 153 · Q9ProfileRows.eval_nonneg for .edge false 14 1
  ⟨[(153, -1)], 0⟩,
  -- 358 root lower column 156 · Q9ProfileRows.eval_nonneg for .edge false 15 0
  ⟨[(156, -1)], 0⟩,
  -- 359 root lower column 157 · Q9ProfileRows.eval_nonneg for .edge false 15 1
  ⟨[(157, -1)], 0⟩,
  -- 360 root lower column 172 · Q9ProfileRows.eval_nonneg for .edge true 3 0
  ⟨[(172, -1)], 0⟩,
  -- 361 root lower column 173 · Q9ProfileRows.eval_nonneg for .edge true 3 1
  ⟨[(173, -1)], 0⟩,
  -- 362 root lower column 174 · Q9ProfileRows.eval_nonneg for .edge true 3 2
  ⟨[(174, -1)], 0⟩,
  -- 363 root lower column 175 · Q9ProfileRows.eval_nonneg for .edge true 3 3
  ⟨[(175, -1)], 0⟩,
  -- 364 root lower column 178 · Q9ProfileRows.eval_nonneg for .edge true 4 2
  ⟨[(178, -1)], 0⟩,
  -- 365 root lower column 179 · Q9ProfileRows.eval_nonneg for .edge true 4 3
  ⟨[(179, -1)], 0⟩,
  -- 366 root lower column 182 · Q9ProfileRows.eval_nonneg for .edge true 5 2
  ⟨[(182, -1)], 0⟩,
  -- 367 root lower column 183 · Q9ProfileRows.eval_nonneg for .edge true 5 3
  ⟨[(183, -1)], 0⟩,
  -- 368 root lower column 186 · Q9ProfileRows.eval_nonneg for .edge true 6 2
  ⟨[(186, -1)], 0⟩,
  -- 369 root lower column 187 · Q9ProfileRows.eval_nonneg for .edge true 6 3
  ⟨[(187, -1)], 0⟩,
  -- 370 root lower column 188 · Q9ProfileRows.eval_nonneg for .edge true 7 0
  ⟨[(188, -1)], 0⟩,
  -- 371 root lower column 189 · Q9ProfileRows.eval_nonneg for .edge true 7 1
  ⟨[(189, -1)], 0⟩,
  -- 372 root lower column 190 · Q9ProfileRows.eval_nonneg for .edge true 7 2
  ⟨[(190, -1)], 0⟩,
  -- 373 root lower column 191 · Q9ProfileRows.eval_nonneg for .edge true 7 3
  ⟨[(191, -1)], 0⟩,
  -- 374 root lower column 194 · Q9ProfileRows.eval_nonneg for .edge true 8 2
  ⟨[(194, -1)], 0⟩,
  -- 375 root lower column 195 · Q9ProfileRows.eval_nonneg for .edge true 8 3
  ⟨[(195, -1)], 0⟩,
  -- 376 root lower column 198 · Q9ProfileRows.eval_nonneg for .edge true 9 2
  ⟨[(198, -1)], 0⟩,
  -- 377 root lower column 199 · Q9ProfileRows.eval_nonneg for .edge true 9 3
  ⟨[(199, -1)], 0⟩,
  -- 378 root lower column 202 · Q9ProfileRows.eval_nonneg for .edge true 10 2
  ⟨[(202, -1)], 0⟩,
  -- 379 root lower column 203 · Q9ProfileRows.eval_nonneg for .edge true 10 3
  ⟨[(203, -1)], 0⟩,
  -- 380 root lower column 204 · Q9ProfileRows.eval_nonneg for .edge true 11 0
  ⟨[(204, -1)], 0⟩,
  -- 381 root lower column 205 · Q9ProfileRows.eval_nonneg for .edge true 11 1
  ⟨[(205, -1)], 0⟩,
  -- 382 root lower column 206 · Q9ProfileRows.eval_nonneg for .edge true 11 2
  ⟨[(206, -1)], 0⟩,
  -- 383 root lower column 207 · Q9ProfileRows.eval_nonneg for .edge true 11 3
  ⟨[(207, -1)], 0⟩,
  -- 384 root lower column 220 · Q9ProfileRows.eval_nonneg for .edge true 15 0
  ⟨[(220, -1)], 0⟩,
  -- 385 root lower column 221 · Q9ProfileRows.eval_nonneg for .edge true 15 1
  ⟨[(221, -1)], 0⟩,
  -- 386 root lower column 222 · Q9ProfileRows.eval_nonneg for .edge true 15 2
  ⟨[(222, -1)], 0⟩,
  -- 387 root lower column 223 · Q9ProfileRows.eval_nonneg for .edge true 15 3
  ⟨[(223, -1)], 0⟩,
  -- 388 root lower column 226 · Q9ProfileRows.eval_nonneg for .mix 3 1 1
  ⟨[(226, -1)], 0⟩,
  -- 389 root lower column 227 · Q9ProfileRows.eval_nonneg for .mix 3 1 2
  ⟨[(227, -1)], 0⟩,
  -- 390 root lower column 228 · Q9ProfileRows.eval_nonneg for .mix 3 1 3
  ⟨[(228, -1)], 0⟩,
  -- 391 root lower column 229 · Q9ProfileRows.eval_nonneg for .mix 3 1 4
  ⟨[(229, -1)], 0⟩,
  -- 392 root lower column 231 · Q9ProfileRows.eval_nonneg for .mix 3 2 1
  ⟨[(231, -1)], 0⟩,
  -- 393 root lower column 232 · Q9ProfileRows.eval_nonneg for .mix 3 2 2
  ⟨[(232, -1)], 0⟩,
  -- 394 root lower column 233 · Q9ProfileRows.eval_nonneg for .mix 3 3 1
  ⟨[(233, -1)], 0⟩,
  -- 395 root lower column 236 · Q9ProfileRows.eval_nonneg for .mix 4 1 1
  ⟨[(236, -1)], 0⟩,
  -- 396 root lower column 237 · Q9ProfileRows.eval_nonneg for .mix 4 1 2
  ⟨[(237, -1)], 0⟩,
  -- 397 root lower column 238 · Q9ProfileRows.eval_nonneg for .mix 4 1 3
  ⟨[(238, -1)], 0⟩,
  -- 398 root lower column 239 · Q9ProfileRows.eval_nonneg for .mix 4 1 4
  ⟨[(239, -1)], 0⟩,
  -- 399 root lower column 241 · Q9ProfileRows.eval_nonneg for .mix 4 2 1
  ⟨[(241, -1)], 0⟩,
  -- 400 root lower column 242 · Q9ProfileRows.eval_nonneg for .mix 4 2 2
  ⟨[(242, -1)], 0⟩,
  -- 401 root lower column 243 · Q9ProfileRows.eval_nonneg for .mix 4 3 1
  ⟨[(243, -1)], 0⟩,
  -- 402 root lower column 244 · Q9ProfileRows.eval_nonneg for .mix 4 4 1
  ⟨[(244, -1)], 0⟩,
  -- 403 root lower column 245 · Q9ProfileRows.eval_nonneg for .mix 4 5 1
  ⟨[(245, -1)], 0⟩,
  -- 404 root lower column 246 · Q9ProfileRows.eval_nonneg for .mix 5 1 1
  ⟨[(246, -1)], 0⟩,
  -- 405 root lower column 247 · Q9ProfileRows.eval_nonneg for .mix 5 1 2
  ⟨[(247, -1)], 0⟩,
  -- 406 root lower column 248 · Q9ProfileRows.eval_nonneg for .mix 5 1 3
  ⟨[(248, -1)], 0⟩,
  -- 407 root lower column 249 · Q9ProfileRows.eval_nonneg for .mix 5 1 4
  ⟨[(249, -1)], 0⟩,
  -- 408 root lower column 251 · Q9ProfileRows.eval_nonneg for .mix 5 2 1
  ⟨[(251, -1)], 0⟩,
  -- 409 root lower column 252 · Q9ProfileRows.eval_nonneg for .mix 5 2 2
  ⟨[(252, -1)], 0⟩,
  -- 410 root lower column 253 · Q9ProfileRows.eval_nonneg for .mix 5 3 1
  ⟨[(253, -1)], 0⟩,
  -- 411 root lower column 254 · Q9ProfileRows.eval_nonneg for .mix 5 4 1
  ⟨[(254, -1)], 0⟩,
  -- 412 root lower column 256 · Q9ProfileRows.eval_nonneg for .mix 6 1 1
  ⟨[(256, -1)], 0⟩,
  -- 413 root lower column 257 · Q9ProfileRows.eval_nonneg for .mix 6 1 2
  ⟨[(257, -1)], 0⟩,
  -- 414 root lower column 258 · Q9ProfileRows.eval_nonneg for .mix 6 1 3
  ⟨[(258, -1)], 0⟩,
  -- 415 root lower column 259 · Q9ProfileRows.eval_nonneg for .mix 6 1 4
  ⟨[(259, -1)], 0⟩,
  -- 416 root lower column 261 · Q9ProfileRows.eval_nonneg for .mix 6 2 1
  ⟨[(261, -1)], 0⟩,
  -- 417 root lower column 262 · Q9ProfileRows.eval_nonneg for .mix 6 2 2
  ⟨[(262, -1)], 0⟩,
  -- 418 root lower column 263 · Q9ProfileRows.eval_nonneg for .mix 6 3 1
  ⟨[(263, -1)], 0⟩,
  -- 419 root lower column 264 · Q9ProfileRows.eval_nonneg for .mix 6 4 1
  ⟨[(264, -1)], 0⟩,
  -- 420 root lower column 266 · Q9ProfileRows.eval_nonneg for .mix 8 1 1
  ⟨[(266, -1)], 0⟩,
  -- 421 root lower column 267 · Q9ProfileRows.eval_nonneg for .mix 8 1 2
  ⟨[(267, -1)], 0⟩,
  -- 422 root lower column 268 · Q9ProfileRows.eval_nonneg for .mix 8 1 3
  ⟨[(268, -1)], 0⟩,
  -- 423 root lower column 269 · Q9ProfileRows.eval_nonneg for .mix 8 1 4
  ⟨[(269, -1)], 0⟩,
  -- 424 root lower column 271 · Q9ProfileRows.eval_nonneg for .mix 8 2 1
  ⟨[(271, -1)], 0⟩,
  -- 425 root lower column 272 · Q9ProfileRows.eval_nonneg for .mix 8 2 2
  ⟨[(272, -1)], 0⟩,
  -- 426 root lower column 273 · Q9ProfileRows.eval_nonneg for .mix 8 3 1
  ⟨[(273, -1)], 0⟩,
  -- 427 root lower column 274 · Q9ProfileRows.eval_nonneg for .mix 8 4 1
  ⟨[(274, -1)], 0⟩,
  -- 428 root lower column 275 · Q9ProfileRows.eval_nonneg for .mix 8 5 1
  ⟨[(275, -1)], 0⟩,
  -- 429 root lower column 276 · Q9ProfileRows.eval_nonneg for .mix 9 1 1
  ⟨[(276, -1)], 0⟩,
  -- 430 root lower column 277 · Q9ProfileRows.eval_nonneg for .mix 9 1 2
  ⟨[(277, -1)], 0⟩,
  -- 431 root lower column 278 · Q9ProfileRows.eval_nonneg for .mix 9 1 3
  ⟨[(278, -1)], 0⟩,
  -- 432 root lower column 279 · Q9ProfileRows.eval_nonneg for .mix 9 1 4
  ⟨[(279, -1)], 0⟩,
  -- 433 root lower column 281 · Q9ProfileRows.eval_nonneg for .mix 9 2 1
  ⟨[(281, -1)], 0⟩,
  -- 434 root lower column 282 · Q9ProfileRows.eval_nonneg for .mix 9 2 2
  ⟨[(282, -1)], 0⟩,
  -- 435 root lower column 283 · Q9ProfileRows.eval_nonneg for .mix 9 3 1
  ⟨[(283, -1)], 0⟩,
  -- 436 root lower column 284 · Q9ProfileRows.eval_nonneg for .mix 9 4 1
  ⟨[(284, -1)], 0⟩,
  -- 437 root lower column 286 · Q9ProfileRows.eval_nonneg for .mix 10 1 1
  ⟨[(286, -1)], 0⟩,
  -- 438 root lower column 287 · Q9ProfileRows.eval_nonneg for .mix 10 1 2
  ⟨[(287, -1)], 0⟩,
  -- 439 root lower column 288 · Q9ProfileRows.eval_nonneg for .mix 10 1 3
  ⟨[(288, -1)], 0⟩,
  -- 440 root lower column 289 · Q9ProfileRows.eval_nonneg for .mix 10 1 4
  ⟨[(289, -1)], 0⟩,
  -- 441 root lower column 291 · Q9ProfileRows.eval_nonneg for .mix 10 2 1
  ⟨[(291, -1)], 0⟩,
  -- 442 root lower column 292 · Q9ProfileRows.eval_nonneg for .mix 10 2 2
  ⟨[(292, -1)], 0⟩,
  -- 443 root lower column 293 · Q9ProfileRows.eval_nonneg for .mix 10 3 1
  ⟨[(293, -1)], 0⟩,
  -- 444 root lower column 294 · Q9ProfileRows.eval_nonneg for .mix 10 4 1
  ⟨[(294, -1)], 0⟩,
  -- 445 root lower column 296 · Q9ProfileRows.eval_nonneg for .mix 15 1 1
  ⟨[(296, -1)], 0⟩,
  -- 446 root lower column 297 · Q9ProfileRows.eval_nonneg for .mix 15 1 2
  ⟨[(297, -1)], 0⟩,
  -- 447 root lower column 298 · Q9ProfileRows.eval_nonneg for .mix 15 1 3
  ⟨[(298, -1)], 0⟩,
  -- 448 root lower column 299 · Q9ProfileRows.eval_nonneg for .mix 15 1 4
  ⟨[(299, -1)], 0⟩,
  -- 449 root lower column 300 · Q9ProfileRows.eval_nonneg for .mix 15 1 5
  ⟨[(300, -1)], 0⟩,
  -- 450 root lower column 301 · Q9ProfileRows.eval_nonneg for .mix 15 2 1
  ⟨[(301, -1)], 0⟩,
  -- 451 root lower column 302 · Q9ProfileRows.eval_nonneg for .mix 15 2 2
  ⟨[(302, -1)], 0⟩,
  -- 452 root lower column 303 · Q9ProfileRows.eval_nonneg for .mix 15 3 1
  ⟨[(303, -1)], 0⟩,
  -- 453 root lower column 304 · Q9ProfileRows.eval_nonneg for .mix 15 4 1
  ⟨[(304, -1)], 0⟩,
  -- 454 root upper column 0 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 0
  ⟨[(0, 1)], 0⟩,
  -- 455 root upper column 1 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 1
  ⟨[(1, 1)], 0⟩,
  -- 456 root upper column 2 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 2
  ⟨[(2, 1)], 0⟩,
  -- 457 root upper column 12 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 12
  ⟨[(12, 1)], 0⟩,
  -- 458 root upper column 13 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 13
  ⟨[(13, 1)], 0⟩,
  -- 459 root upper column 14 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 14
  ⟨[(14, 1)], 0⟩,
  -- 460 root upper column 23 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 7
  ⟨[(23, 1)], 0⟩,
  -- 461 root upper column 27 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 11
  ⟨[(27, 1)], 0⟩
]

private def node13 : Refutation 314 :=
  (.combination [
    (0, 9480852), (1, 4006800), (2, 705324), (4, 7054194), (5, 7054194), (7, 2200878),
    (8, 3369213), (9, 10035042), (10, 705324), (12, 3583542), (13, 931104), (15, 1269774),
    (17, 112890), (24, 1269774), (25, 112890), (26, 988899), (27, 1156884), (31, 1269774),
    (35, 112890), (37, 1043994), (39, 1043994), (40, 1043994), (42, 112890), (43, 112890),
    (45, 1382664), (46, 225780), (47, 988899), (50, 988899), (51, 280875), (52, 280875),
    (60, 2258673), (63, 1156884), (66, 1156884), (71, 112890), (72, 112890), (73, 2539548),
    (74, 225780), (77, 1156884), (80, 1156884), (81, 112890), (82, 112890), (90, 2426658),
    (93, 1156884), (96, 1156884), (98, 112890), (101, 112890), (102, 112890), (103, 2539548),
    (104, 225780), (111, 1269774), (112, 112890), (113, 1156884), (114, 988899), (118, 1269774),
    (122, 112890), (124, 1043994), (127, 1043994), (128, 1043994), (130, 112890), (131, 112890),
    (133, 1382664), (134, 225780), (137, 2652120), (138, 1269774), (139, 451560), (140, 451560),
    (141, 451560), (145, 451560), (147, 451560), (148, 67522), (150, 451560), (151, 67522),
    (153, 384038), (155, 451560), (157, 451560), (160, 451560), (163, 451560), (165, 451560),
    (167, 451560), (170, 451560), (173, 451560), (176, 451560), (178, 451560), (179, 67522),
    (181, 451560), (182, 67522), (184, 384038), (186, 14926602), (187, 2596788), (188, 27666),
    (189, 2596788), (190, 2596788), (192, 29749695), (193, 3189540), (194, 2799354), (195, 1242108),
    (196, 34345695), (197, 7111989), (198, 4340610), (199, 223080), (200, 31174494), (201, 3472878),
    (202, 3896136), (203, 1101552), (204, 34791267), (205, 7054194), (206, 4006800), (208, 1186776),
    (210, 34735140), (211, 7279974), (212, 4006800), (214, 32336466), (215, 3583542), (216, 4006800),
    (217, 1156884), (218, 34791267), (219, 7054194), (220, 4006800), (222, 1242108), (224, 2596788),
    (225, 27666), (226, 2596788), (228, 2596788), (229, 29749695), (230, 3189540), (231, 2799354),
    (232, 1242108), (233, 1693032), (235, 282172), (236, 1693032), (238, 282172), (264, 27666),
    (266, 27666), (267, 27666), (269, 27666), (272, 413877), (273, 112890), (274, 1083161),
    (275, 413877), (276, 112890), (277, 27666), (278, 1110827), (279, 176331), (280, 824154),
    (284, 855897), (285, 1269774), (290, 855897), (291, 176331), (303, 67522), (304, 111270),
    (305, 111270), (308, 67522), (329, 423576), (330, 197796), (331, 197796), (332, 423576),
    (333, 197796), (334, 197796), (339, 112890), (342, 112890), (351, 988899), (352, 988899),
    (355, 55095), (356, 1156884), (357, 1156884), (358, 1156884), (359, 1156884), (362, 1156884),
    (363, 1156884), (376, 903120), (377, 903120), (378, 903120), (379, 903120), (380, 903120),
    (381, 903120), (384, 835598), (385, 835598), (386, 903120), (387, 903120), (388, 903120),
    (389, 903120), (390, 903120), (391, 903120), (394, 835598), (395, 835598), (400, 3542202),
    (401, 1984956), (402, 427710), (403, 112572), (404, 1771101), (405, 213855), (407, 12129510),
    (408, 8011980), (409, 3894450), (411, 6064755), (412, 1947225), (416, 7282200), (417, 4487616),
    (418, 1693032), (420, 4910874), (421, 2116290), (422, 2539548), (423, 1269774), (424, 16027200),
    (425, 12020400), (426, 8013600), (427, 4006800), (428, 9828903), (429, 5822103), (430, 3630606),
    (432, 12020400), (433, 8013600), (434, 4006800), (436, 6010200), (437, 2003400), (441, 7392864),
    (442, 4542948), (443, 1693032), (445, 4966206), (446, 2116290), (447, 2539548), (448, 1269774),
    (449, 16027200), (450, 12020400), (451, 8013600), (452, 4006800), (453, 9828903), (454, 5822103),
    (455, 3630606), (457, 3542202), (458, 1984956), (459, 427710), (460, 112572), (462, 1771101),
    (463, 213855), (466, 3077205), (467, 931422), (468, 4402074), (469, 3077205), (470, 931422),
    (471, 4402074), (472, 2654028), (473, 2709360)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node13_checked : check (⟨[(275, 1)], 0⟩ :: ⟨[(270, 1)], 0⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(224, 1)], 17⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(224, 1)], 18⟩ :: ⟨[(274, 1)], 0⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 19⟩ :: rows) node13 = true :=
  by decide +kernel

private def node14 : Refutation 314 :=
  (.combination [
    (0, 702970212), (1, 47792388), (2, 47090820), (4, 24349080), (5, 14429520), (9, 11776317),
    (10, 47090820), (12, 65145360), (14, 1683444), (15, 1030680), (19, 8914360), (20, 8914360),
    (21, 1301888), (22, 2985332), (23, 2061360), (26, 1842507), (27, 11980920), (28, 4016012),
    (30, 2332568), (35, 2985332), (36, 1301888), (37, 2061360), (39, 2061360), (40, 2061360),
    (41, 2332568), (44, 4016012), (48, 7453409), (49, 5769965), (51, 3585741), (52, 3585741),
    (53, 19353101), (54, 19353101), (56, 6581792), (57, 4898348), (60, 1842507), (61, 17828720),
    (62, 17828720), (64, 5551112), (65, 3867668), (69, 15767360), (70, 15767360), (71, 8265236),
    (72, 6581792), (73, 5428248), (74, 3366888), (75, 21195608), (76, 21195608), (78, 3867668),
    (80, 4368448), (83, 15767360), (84, 15767360), (86, 6581792), (87, 4898348), (89, 11980920),
    (91, 17828720), (92, 17828720), (94, 5551112), (95, 3867668), (97, 9919560), (99, 15767360),
    (100, 15767360), (101, 8265236), (102, 6581792), (103, 5428248), (104, 3366888), (105, 21195608),
    (106, 21195608), (107, 1301888), (109, 2985332), (110, 2061360), (113, 11980920), (114, 1842507),
    (115, 4016012), (117, 2332568), (122, 2985332), (123, 1301888), (124, 2061360), (127, 2061360),
    (128, 2061360), (129, 2332568), (132, 4016012), (137, 48492024), (138, 19745376), (139, 233212),
    (145, 233212), (146, 233212), (149, 233212), (153, 233212), (156, 233212), (158, 233212),
    (161, 233212), (163, 233212), (166, 233212), (168, 233212), (171, 233212), (173, 233212),
    (176, 233212), (177, 233212), (180, 233212), (184, 233212), (186, 205878260), (187, 20445012),
    (190, 9420866), (192, 498608292), (193, 72143064), (194, 48492024), (195, 12526122), (196, 461082027),
    (197, 50081121), (198, 50081121), (199, 19152402), (200, 438049332), (201, 45399984), (202, 48492024),
    (203, 18061932), (204, 212639616), (205, 27809712), (206, 27809712), (207, 6690096), (208, 9404220),
    (210, 428017380), (211, 53542356), (212, 49191660), (214, 104545560), (215, 21257040), (216, 12368160),
    (218, 477146712), (219, 58411584), (220, 48492024), (221, 17031252), (224, 20445012), (226, 3600100),
    (228, 2277926), (229, 463255968), (230, 68776176), (231, 45125136), (232, 10842678), (236, 12368160),
    (237, 14429520), (238, 4466280), (239, 168282072), (241, 28047012), (242, 21257040), (244, 3542840),
    (249, 168282072), (251, 28047012), (262, 10831016), (263, 7230916), (264, 1683444), (268, 2440830),
    (270, 7900326), (272, 3413760), (273, 2383080), (275, 858900), (279, 7918890), (285, 19745376),
    (286, 6552672), (288, 2383080), (290, 2554860), (291, 7918890), (297, 2426676), (298, 15390382),
    (301, 9569616), (302, 8247442), (304, 762911), (305, 296487), (306, 466424), (309, 5719453),
    (310, 466424), (311, 8914360), (312, 466424), (313, 7883680), (314, 5719453), (315, 466424),
    (316, 8914360), (317, 466424), (318, 7883680), (319, 124506), (338, 3366888), (339, 3366888),
    (341, 3366888), (342, 3366888), (355, 218853), (382, 466424), (383, 466424), (384, 466424),
    (385, 466424), (392, 466424), (393, 466424), (394, 466424), (395, 466424), (400, 118811364),
    (401, 82845462), (402, 46879560), (403, 23439780), (404, 67113312), (405, 31147410), (406, 15415260),
    (407, 73633755), (408, 42705036), (409, 11776317), (411, 42705036), (412, 11776317), (413, 11776317),
    (416, 73228344), (417, 42798252), (418, 12368160), (420, 45890292), (421, 15460200), (422, 18552240),
    (423, 9276120), (424, 56668752), (425, 35549136), (426, 14429520), (428, 35549136), (429, 14429520),
    (430, 14429520), (432, 147574980), (433, 98383320), (434, 49191660), (436, 113778000), (437, 64586340),
    (438, 79981020), (439, 105420168), (441, 49472640), (442, 37104480), (443, 24736320), (444, 12368160),
    (445, 30598680), (446, 18230520), (447, 11724720), (449, 91780584), (450, 60319812), (451, 28859040),
    (452, 14429520), (453, 52955112), (454, 21494340), (455, 14129640), (457, 115444476), (458, 81162018),
    (459, 46879560), (460, 23439780), (462, 65429868), (463, 31147410), (464, 15415260), (466, 64490799),
    (467, 55531364), (468, 65982910), (469, 64490799), (470, 59131464), (471, 58839970), (472, 19105128),
    (473, 9700908)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node14_checked : check (⟨[(275, -1)], -1⟩ :: ⟨[(270, 1)], 0⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(224, 1)], 17⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(224, 1)], 18⟩ :: ⟨[(274, 1)], 0⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 19⟩ :: rows) node14 = true :=
  by decide +kernel

private def node12 : Refutation 314 :=
  .split 275 0 node13 node14

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node12_checked : check (⟨[(270, 1)], 0⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(224, 1)], 17⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(224, 1)], 18⟩ :: ⟨[(274, 1)], 0⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 19⟩ :: rows) node12 = true :=
  Bool.and_eq_true_iff.mpr ⟨node13_checked, node14_checked⟩

private def node15 : Refutation 314 :=
  (.combination [
    (0, 5006718), (3, 813132), (4, 729000), (8, 614636), (11, 568890), (12, 20304),
    (13, 14094), (14, 143856), (18, 46656), (19, 46656), (21, 14094), (22, 49842),
    (23, 79920), (25, 129762), (26, 157950), (28, 14094), (30, 157950), (34, 14094),
    (36, 129762), (38, 129762), (39, 139239), (41, 14094), (44, 157950), (46, 69012),
    (49, 83106), (50, 28188), (51, 28188), (55, 60750), (56, 46656), (59, 287712),
    (60, 93312), (61, 93312), (62, 83106), (65, 97200), (70, 74844), (71, 60750),
    (72, 315900), (73, 28188), (74, 121500), (75, 121500), (76, 97200), (79, 111294),
    (81, 9477), (85, 60750), (86, 46656), (88, 3240), (89, 312660), (90, 93312),
    (91, 93312), (92, 92583), (95, 106677), (96, 17793), (97, 918), (100, 74844),
    (101, 60750), (102, 325377), (103, 28188), (104, 121500), (105, 121500), (109, 49842),
    (110, 79920), (112, 157950), (113, 129762), (115, 14094), (117, 143856), (123, 143856),
    (126, 153333), (127, 143856), (129, 14094), (132, 157950), (136, 389880), (137, 268380),
    (141, 20250), (142, 20250), (143, 20250), (144, 20250), (145, 20250), (146, 20250),
    (147, 65826), (148, 20250), (149, 20250), (150, 65826), (151, 45576), (153, 45576),
    (158, 65826), (161, 65826), (162, 65826), (163, 65826), (168, 65826), (171, 65826),
    (172, 65826), (173, 65826), (174, 20250), (175, 20250), (176, 20250), (177, 20250),
    (178, 65826), (179, 20250), (180, 20250), (181, 65826), (182, 45576), (184, 45576),
    (185, 1934280), (186, 329130), (188, 329130), (189, 329130), (191, 5529384), (192, 526608),
    (193, 526608), (194, 263304), (195, 5085250), (196, 832302), (197, 398712), (198, 58698),
    (199, 4019220), (200, 386640), (201, 389880), (202, 188460), (203, 4645512), (204, 818208),
    (205, 389880), (206, 44604), (207, 202554), (209, 5142285), (210, 869967), (211, 792450),
    (213, 4035420), (214, 389880), (215, 389880), (216, 188460), (217, 4672296), (218, 864432),
    (219, 389880), (220, 25650), (221, 202554), (223, 329130), (225, 329130), (227, 329130),
    (228, 5529384), (229, 526608), (230, 526608), (231, 263304), (235, 12960), (237, 2160),
    (271, 59724), (272, 79920), (274, 61884), (275, 79920), (279, 203794), (283, 164052),
    (289, 180846), (303, 2944), (304, 2944), (305, 134190), (306, 134190), (328, 193158),
    (330, 150876), (331, 164970), (333, 150876), (337, 28188), (338, 28188), (339, 14094),
    (340, 28188), (341, 14094), (350, 8262), (351, 22356), (355, 36450), (356, 36450),
    (357, 50544), (358, 36450), (360, 9477), (361, 45927), (362, 45927), (371, 65826),
    (372, 65826), (375, 40500), (376, 40500), (377, 40500), (378, 40500), (379, 40500),
    (380, 40500), (381, 65826), (382, 65826), (383, 40500), (384, 40500), (385, 40500),
    (386, 40500), (387, 40500), (388, 40500), (389, 40500), (390, 40500), (391, 65826),
    (392, 65826), (393, 40500), (394, 40500), (395, 65826), (396, 65826), (399, 526608),
    (400, 263304), (403, 263304), (406, 1139620), (407, 799606), (408, 459592), (409, 178276),
    (410, 569810), (411, 229796), (413, 100270), (415, 415800), (416, 214380), (417, 12960),
    (419, 217620), (420, 16200), (421, 19440), (422, 9720), (423, 1291896), (424, 946620),
    (425, 601344), (426, 300672), (427, 682344), (428, 337068), (429, 72792), (431, 3479868),
    (432, 2687418), (433, 1894968), (434, 1102518), (435, 2609901), (436, 1817451), (437, 1739934),
    (438, 869967), (440, 428760), (441, 227340), (442, 25920), (443, 12960), (444, 227340),
    (445, 25920), (446, 25920), (447, 12960), (448, 1405620), (449, 1041390), (450, 677160),
    (451, 338580), (452, 747684), (453, 383454), (454, 89748), (456, 526608), (457, 263304),
    (461, 263304), (465, 577314), (466, 239760), (467, 680805), (468, 577314), (469, 239760),
    (470, 680805), (471, 384804), (472, 384804)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node15_checked : check (⟨[(270, -1)], -1⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(224, 1)], 17⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(224, 1)], 18⟩ :: ⟨[(274, 1)], 0⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 19⟩ :: rows) node15 = true :=
  by decide +kernel

private def node11 : Refutation 314 :=
  .split 270 0 node12 node15

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node11_checked : check (⟨[(305, 1)], 0⟩ :: ⟨[(224, 1)], 17⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(224, 1)], 18⟩ :: ⟨[(274, 1)], 0⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 19⟩ :: rows) node11 = true :=
  Bool.and_eq_true_iff.mpr ⟨node12_checked, node15_checked⟩

private def node16 : Refutation 314 :=
  (.combination [
    (0, 23187840), (2, 559350), (3, 559350), (6, 332640), (7, 665280), (8, 1169856),
    (10, 1261014), (11, 16113), (12, 71058), (13, 43008), (15, 21702), (17, 249438),
    (18, 249438), (19, 114066), (20, 185124), (21, 42612), (24, 15822), (25, 42612),
    (26, 228132), (28, 113670), (33, 206826), (34, 71058), (35, 42612), (37, 42612),
    (38, 42612), (39, 135372), (42, 206430), (46, 190608), (47, 119550), (49, 212310),
    (50, 212310), (51, 625170), (52, 439650), (54, 92364), (55, 21306), (58, 15822),
    (59, 455472), (60, 455472), (62, 71058), (67, 391554), (68, 391554), (69, 185124),
    (70, 114066), (71, 228132), (72, 185520), (73, 640992), (76, 163818), (77, 92760),
    (79, 185520), (80, 185520), (81, 412860), (82, 598380), (84, 92364), (85, 21306),
    (88, 42612), (89, 455472), (90, 455472), (92, 71058), (97, 391554), (98, 391554),
    (99, 185124), (100, 114066), (101, 228132), (102, 185520), (104, 640992), (105, 92760),
    (106, 396), (108, 63918), (111, 63918), (112, 37128), (113, 42612), (115, 113670),
    (118, 185520), (119, 185520), (121, 71058), (123, 21306), (125, 249438), (126, 249438),
    (127, 135372), (129, 434562), (135, 935970), (136, 403257), (137, 15984), (138, 15984),
    (139, 15984), (140, 44946), (141, 44946), (142, 44946), (143, 60930), (144, 44946),
    (145, 60930), (146, 44946), (147, 44946), (148, 60930), (149, 44946), (151, 15984),
    (153, 15984), (155, 15984), (157, 44946), (158, 15984), (160, 44946), (161, 60930),
    (162, 44946), (163, 15984), (165, 15984), (167, 44946), (168, 15984), (170, 44946),
    (171, 60930), (172, 44946), (173, 44946), (174, 60930), (175, 44946), (176, 60930),
    (177, 44946), (178, 44946), (179, 60930), (180, 44946), (182, 15984), (184, 4039677),
    (185, 370962), (186, 215085), (187, 586047), (188, 586047), (190, 11216889), (191, 1667130),
    (192, 935970), (193, 248637), (194, 9421965), (195, 1113810), (196, 1002930), (197, 390585),
    (198, 8293491), (199, 983922), (200, 983922), (201, 265551), (202, 7861977), (203, 1047840),
    (204, 983922), (205, 244245), (206, 358311), (208, 9689523), (209, 1140600), (210, 983922),
    (211, 337005), (212, 8293491), (213, 983922), (214, 983922), (215, 265551), (216, 7861977),
    (217, 1047840), (218, 983922), (219, 244245), (220, 358311), (222, 409162), (223, 176885),
    (224, 586047), (226, 586047), (227, 11216889), (228, 1667130), (229, 935970), (230, 37815),
    (232, 303678), (233, 50613), (235, 303678), (236, 50613), (247, 229200), (249, 38200),
    (252, 1290510), (253, 215085), (256, 1290510), (257, 215085), (270, 159012), (271, 137706),
    (273, 159012), (274, 137706), (277, 292464), (283, 66252), (289, 503286), (290, 640992),
    (295, 215085), (296, 215085), (302, 6336), (303, 6336), (307, 98244), (312, 283764),
    (336, 185520), (337, 206826), (338, 164214), (342, 21306), (347, 21306), (353, 26790),
    (365, 455472), (366, 391554), (368, 21306), (370, 44946), (371, 44946), (374, 121860),
    (375, 121860), (376, 121860), (377, 121860), (378, 121860), (379, 121860), (380, 44946),
    (381, 44946), (382, 121860), (383, 121860), (384, 121860), (385, 121860), (386, 121860),
    (387, 121860), (388, 121860), (389, 121860), (390, 44946), (391, 44946), (392, 121860),
    (393, 121860), (394, 44946), (395, 44946), (398, 2252058), (399, 1564725), (400, 877392),
    (401, 438696), (402, 1126029), (403, 438696), (405, 1446450), (406, 834105), (407, 221760),
    (409, 723225), (410, 110880), (414, 2342382), (415, 1624011), (416, 905640), (417, 452820),
    (418, 1624011), (419, 905640), (420, 905640), (421, 452820), (422, 2166540), (423, 1426863),
    (424, 687186), (425, 191754), (426, 1362945), (427, 623268), (428, 559350), (430, 1913658),
    (431, 1266741), (432, 619824), (433, 309912), (434, 1176315), (435, 529398), (436, 438972),
    (437, 237390), (439, 2342382), (440, 1624011), (441, 905640), (442, 452820), (443, 1624011),
    (444, 905640), (445, 905640), (446, 452820), (447, 2166540), (448, 1426863), (449, 687186),
    (450, 191754), (451, 1362945), (452, 623268), (453, 559350), (455, 3516990), (456, 2618835),
    (457, 1720680), (458, 860340), (460, 2390961), (461, 1492806), (462, 1264932), (463, 1686576),
    (464, 903126), (465, 1359363), (466, 1423281), (467, 941326), (468, 1173843), (469, 1195149),
    (470, 760449), (471, 760449)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node16_checked : check (⟨[(305, -1)], -1⟩ :: ⟨[(224, 1)], 17⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(224, 1)], 18⟩ :: ⟨[(274, 1)], 0⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 19⟩ :: rows) node16 = true :=
  by decide +kernel

private def node10 : Refutation 314 :=
  .split 305 0 node11 node16

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node10_checked : check (⟨[(224, 1)], 17⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(224, 1)], 18⟩ :: ⟨[(274, 1)], 0⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 19⟩ :: rows) node10 = true :=
  Bool.and_eq_true_iff.mpr ⟨node11_checked, node16_checked⟩

private def node17 : Refutation 314 :=
  (.combination [
    (0, 762858), (1, 1051704), (2, 1179360), (5, 290140), (6, 1388824), (7, 294840),
    (9, 971028), (10, 39852), (14, 26892), (22, 26892), (23, 42552), (30, 42552),
    (35, 26892), (36, 69444), (37, 69444), (39, 99036), (40, 99036), (42, 99036),
    (43, 125928), (44, 42552), (47, 42552), (49, 53784), (53, 72144), (55, 42552),
    (57, 114696), (58, 72144), (59, 72144), (60, 69444), (63, 69444), (68, 99036),
    (69, 99036), (70, 168480), (71, 168480), (79, 96336), (90, 26892), (93, 69444),
    (98, 99036), (99, 99036), (100, 168480), (101, 125928), (109, 26892), (111, 42552),
    (118, 42552), (123, 26892), (124, 69444), (125, 69444), (127, 99036), (128, 99036),
    (130, 99036), (131, 125928), (134, 527634), (135, 237924), (183, 2296674), (185, 237924),
    (186, 54792), (187, 95634), (189, 1473066), (190, 294840), (191, 148554), (193, 5762930),
    (194, 1152468), (195, 540978), (196, 26892), (197, 4688199), (198, 937332), (199, 467127),
    (201, 5958846), (202, 1179360), (203, 527634), (207, 5846850), (208, 1067364), (209, 527634),
    (210, 39852), (211, 3145689), (212, 639468), (213, 371385), (215, 5958846), (216, 1179360),
    (217, 527634), (221, 58176), (222, 179748), (223, 127350), (226, 940842), (227, 198072),
    (228, 148554), (236, 310716), (238, 51786), (239, 639468), (241, 106578), (246, 659772),
    (248, 109962), (250, 593244), (251, 198072), (252, 131886), (259, 135882), (260, 29898),
    (261, 171180), (262, 47250), (264, 142290), (266, 80676), (268, 66744), (276, 48384),
    (277, 202136), (278, 114696), (279, 157248), (281, 237924), (282, 198072), (285, 72144),
    (286, 42552), (287, 237924), (295, 147420), (298, 47250), (299, 51786), (301, 4448),
    (302, 4448), (319, 100845), (321, 146286), (322, 175311), (324, 146286), (325, 96768),
    (326, 171180), (328, 72144), (329, 171180), (331, 72144), (332, 99036), (333, 99036),
    (343, 72144), (344, 99036), (348, 42552), (349, 42552), (351, 168480), (353, 69444),
    (354, 69444), (357, 72144), (358, 125928), (359, 26892), (360, 26892), (364, 72144),
    (365, 99036), (397, 594216), (398, 445662), (399, 297108), (400, 148554), (401, 347760),
    (402, 199206), (403, 101304), (404, 1846880), (405, 1332794), (406, 818708), (407, 331514),
    (408, 923440), (409, 409354), (413, 1868508), (414, 1401381), (415, 934254), (416, 467127),
    (417, 1088424), (418, 621297), (419, 308340), (421, 2110536), (422, 1582902), (423, 1055268),
    (424, 527634), (425, 1169100), (426, 641466), (427, 227664), (429, 1871424), (430, 1383642),
    (431, 895860), (432, 447930), (433, 1041984), (434, 554202), (435, 212544), (436, 17172),
    (438, 1485540), (439, 1114155), (440, 742770), (441, 371385), (442, 918216), (443, 546831),
    (444, 350892), (446, 2110536), (447, 1582902), (448, 1055268), (449, 527634), (450, 1169100),
    (451, 641466), (452, 227664), (454, 594216), (455, 445662), (456, 297108), (457, 148554),
    (459, 396144), (460, 247590), (461, 198072), (463, 537732), (464, 592524), (465, 729702),
    (466, 595908), (467, 665082), (468, 634068)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node17_checked : check (⟨[(224, -1)], -18⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(224, 1)], 18⟩ :: ⟨[(274, 1)], 0⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 19⟩ :: rows) node17 = true :=
  by decide +kernel

private def node9 : Refutation 314 :=
  .split 224 17 node10 node17

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node9_checked : check (⟨[(295, 1)], 0⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(224, 1)], 18⟩ :: ⟨[(274, 1)], 0⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 19⟩ :: rows) node9 = true :=
  Bool.and_eq_true_iff.mpr ⟨node10_checked, node17_checked⟩

private def node18 : Refutation 314 :=
  (.combination [
    (0, 12), (8, 2), (9, 1), (133, 2), (134, 1), (182, 9),
    (184, 1), (186, 1), (188, 21), (189, 2), (190, 2), (191, 1),
    (192, 21), (193, 2), (194, 2), (195, 1), (200, 21), (201, 2),
    (202, 2), (203, 1), (206, 21), (207, 2), (208, 2), (209, 1),
    (214, 21), (215, 2), (216, 2), (217, 1), (221, 1), (224, 1),
    (225, 21), (226, 2), (227, 2), (228, 1), (241, 6), (244, 1),
    (252, 6), (255, 1), (258, 1), (265, 1), (396, 2), (397, 1),
    (400, 1), (403, 2), (404, 1), (407, 1), (420, 2), (421, 1),
    (424, 1), (428, 2), (429, 1), (432, 1), (445, 2), (446, 1),
    (449, 1), (453, 2), (454, 1), (458, 1), (464, 1), (467, 1)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node18_checked : check (⟨[(295, -1)], -1⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(224, 1)], 18⟩ :: ⟨[(274, 1)], 0⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 19⟩ :: rows) node18 = true :=
  by decide +kernel

private def node8 : Refutation 314 :=
  .split 295 0 node9 node18

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node8_checked : check (⟨[(265, 1)], 0⟩ :: ⟨[(224, 1)], 18⟩ :: ⟨[(274, 1)], 0⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 19⟩ :: rows) node8 = true :=
  Bool.and_eq_true_iff.mpr ⟨node9_checked, node18_checked⟩

private def node19 : Refutation 314 :=
  (.combination [
    (0, 12), (7, 2), (8, 1), (132, 2), (133, 1), (181, 9),
    (183, 1), (185, 1), (187, 21), (188, 2), (189, 2), (190, 1),
    (191, 21), (192, 2), (193, 2), (194, 1), (199, 21), (200, 2),
    (201, 2), (202, 1), (205, 21), (206, 2), (207, 2), (208, 1),
    (213, 21), (214, 2), (215, 2), (216, 1), (220, 1), (223, 1),
    (224, 21), (225, 2), (226, 2), (227, 1), (242, 6), (243, 1),
    (252, 6), (254, 1), (257, 1), (264, 1), (395, 2), (396, 1),
    (399, 1), (402, 2), (403, 1), (406, 1), (419, 2), (420, 1),
    (423, 1), (427, 2), (428, 1), (431, 1), (444, 2), (445, 1),
    (448, 1), (452, 2), (453, 1), (457, 1), (463, 1), (466, 1)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node19_checked : check (⟨[(265, -1)], -1⟩ :: ⟨[(224, 1)], 18⟩ :: ⟨[(274, 1)], 0⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 19⟩ :: rows) node19 = true :=
  by decide +kernel

private def node7 : Refutation 314 :=
  .split 265 0 node8 node19

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node7_checked : check (⟨[(224, 1)], 18⟩ :: ⟨[(274, 1)], 0⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 19⟩ :: rows) node7 = true :=
  Bool.and_eq_true_iff.mpr ⟨node8_checked, node19_checked⟩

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
