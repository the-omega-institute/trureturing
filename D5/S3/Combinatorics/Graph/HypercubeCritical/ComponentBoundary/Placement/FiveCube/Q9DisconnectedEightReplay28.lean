/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9DisconnectedEightReplay28
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact integer refutation for a disconnected eight-pure representative. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9IntegerProfileReplay
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9DisconnectedRowCatalogue

-- Generated from disconnected-exact.jsonl line 28 by generate.py.
-- Pure false masks [7] and pure true masks [0, 1, 2, 4, 9, 11, 13].
-- Row comments name the source and its explicit colour, mask and axis arguments.
-- Lean checks the annotations against the exact sparse rows and layout.

/-! Verified row and integer certificates for a transverse orbit representative. -/

set_option autoImplicit false

namespace Q9DisconnectedEightReplay28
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
  -- 9 matrix[10] upper · Q9ProfileRows.edge_target(false, 0, 0)
  ⟨[(33, -1), (96, 1)], 0⟩,
  -- 10 matrix[13] upper · Q9ProfileRows.edge_source(false, 0, 1)
  ⟨[(0, -1), (97, 1)], 0⟩,
  -- 11 matrix[14] upper · Q9ProfileRows.edge_target(false, 0, 1)
  ⟨[(34, -1), (97, 1)], 0⟩,
  -- 12 matrix[17] upper · Q9ProfileRows.edge_source(false, 0, 2)
  ⟨[(0, -1), (98, 1)], 0⟩,
  -- 13 matrix[18] upper · Q9ProfileRows.edge_target(false, 0, 2)
  ⟨[(36, -1), (98, 1)], 0⟩,
  -- 14 matrix[21] upper · Q9ProfileRows.edge_source(false, 0, 3)
  ⟨[(0, -1), (99, 1)], 0⟩,
  -- 15 matrix[25] upper · Q9ProfileRows.chosen_degree(false, 1) [equality, left ≤ right]
  ⟨[(1, 3), (65, -1), (100, -1), (101, -1), (102, -1), (103, -1)], 0⟩,
  -- 16 matrix[26] lower · Q9ProfileRows.opposite_degree(false, 1) [equality, right ≤ left]
  ⟨[(33, -3), (65, 1), (96, 1), (109, 1), (118, 1), (135, 1)], 0⟩,
  -- 17 matrix[28] upper · Q9ProfileRows.edge_target(false, 1, 0)
  ⟨[(32, -1), (100, 1)], 0⟩,
  -- 18 matrix[31] upper · Q9ProfileRows.edge_source(false, 1, 1)
  ⟨[(1, -1), (101, 1)], 0⟩,
  -- 19 matrix[35] upper · Q9ProfileRows.edge_source(false, 1, 2)
  ⟨[(1, -1), (102, 1)], 0⟩,
  -- 20 matrix[40] upper · Q9ProfileRows.edge_target(false, 1, 3)
  ⟨[(41, -1), (103, 1)], 0⟩,
  -- 21 matrix[43] upper · Q9ProfileRows.chosen_degree(false, 2) [equality, left ≤ right]
  ⟨[(2, 3), (66, -1), (104, -1), (105, -1), (106, -1), (107, -1)], 0⟩,
  -- 22 matrix[44] lower · Q9ProfileRows.opposite_degree(false, 2) [equality, right ≤ left]
  ⟨[(34, -3), (66, 1), (97, 1), (108, 1), (122, 1), (139, 1)], 0⟩,
  -- 23 matrix[45] upper · Q9ProfileRows.edge_source(false, 2, 0)
  ⟨[(2, -1), (104, 1)], 0⟩,
  -- 24 matrix[50] upper · Q9ProfileRows.edge_target(false, 2, 1)
  ⟨[(32, -1), (105, 1)], 0⟩,
  -- 25 matrix[53] upper · Q9ProfileRows.edge_source(false, 2, 2)
  ⟨[(2, -1), (106, 1)], 0⟩,
  -- 26 matrix[57] upper · Q9ProfileRows.edge_source(false, 2, 3)
  ⟨[(2, -1), (107, 1)], 0⟩,
  -- 27 matrix[61] lower · Q9ProfileRows.chosen_degree(false, 3) [equality, right ≤ left]
  ⟨[(3, -3), (67, 1), (108, 1), (109, 1), (110, 1), (111, 1)], 0⟩,
  -- 28 matrix[61] upper · Q9ProfileRows.chosen_degree(false, 3) [equality, left ≤ right]
  ⟨[(3, 3), (67, -1), (108, -1), (109, -1), (110, -1), (111, -1)], 0⟩,
  -- 29 matrix[62] upper · Q9ProfileRows.opposite_degree(false, 3) [equality, left ≤ right]
  ⟨[(35, 3), (67, -1), (101, -1), (104, -1), (126, -1), (143, -1)], 0⟩,
  -- 30 matrix[64] upper · Q9ProfileRows.edge_target(false, 3, 0)
  ⟨[(34, -1), (108, 1)], 0⟩,
  -- 31 matrix[68] upper · Q9ProfileRows.edge_target(false, 3, 1)
  ⟨[(33, -1), (109, 1)], 0⟩,
  -- 32 matrix[76] upper · Q9ProfileRows.edge_target(false, 3, 3)
  ⟨[(43, -1), (111, 1)], 0⟩,
  -- 33 matrix[79] lower · Q9ProfileRows.chosen_degree(false, 4) [equality, right ≤ left]
  ⟨[(4, -3), (68, 1), (112, 1), (113, 1), (114, 1), (115, 1)], 0⟩,
  -- 34 matrix[80] lower · Q9ProfileRows.opposite_degree(false, 4) [equality, right ≤ left]
  ⟨[(36, -3), (68, 1), (98, 1), (116, 1), (121, 1), (147, 1)], 0⟩,
  -- 35 matrix[80] upper · Q9ProfileRows.opposite_degree(false, 4) [equality, left ≤ right]
  ⟨[(36, 3), (68, -1), (98, -1), (116, -1), (121, -1), (147, -1)], 0⟩,
  -- 36 matrix[81] upper · Q9ProfileRows.edge_source(false, 4, 0)
  ⟨[(4, -1), (112, 1)], 0⟩,
  -- 37 matrix[85] upper · Q9ProfileRows.edge_source(false, 4, 1)
  ⟨[(4, -1), (113, 1)], 0⟩,
  -- 38 matrix[90] upper · Q9ProfileRows.edge_target(false, 4, 2)
  ⟨[(32, -1), (114, 1)], 0⟩,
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
  -- 53 matrix[129] upper · Q9ProfileRows.edge_source(false, 6, 3)
  ⟨[(6, -1), (123, 1)], 0⟩,
  -- 54 matrix[130] upper · Q9ProfileRows.edge_target(false, 6, 3)
  ⟨[(46, -1), (123, 1)], 0⟩,
  -- 55 matrix[133] upper · Q9ProfileRows.chosen_degree(false, 7) [equality, left ≤ right]
  ⟨[(7, 3), (71, -1), (124, -1), (125, -1), (126, -1), (127, -1)], 0⟩,
  -- 56 matrix[134] lower · Q9ProfileRows.opposite_degree(false, 7) [equality, right ≤ left]
  ⟨[(39, -3), (71, 1), (110, 1), (117, 1), (120, 1), (159, 1)], 0⟩,
  -- 57 matrix[136] upper · Q9ProfileRows.edge_target(false, 7, 0)
  ⟨[(38, -1), (124, 1)], 0⟩,
  -- 58 matrix[140] upper · Q9ProfileRows.edge_target(false, 7, 1)
  ⟨[(37, -1), (125, 1)], 0⟩,
  -- 59 matrix[144] upper · Q9ProfileRows.edge_target(false, 7, 2)
  ⟨[(35, -1), (126, 1)], 0⟩,
  -- 60 matrix[148] upper · Q9ProfileRows.edge_target(false, 7, 3)
  ⟨[(47, -1), (127, 1)], 0⟩,
  -- 61 matrix[151] lower · Q9ProfileRows.chosen_degree(false, 8) [equality, right ≤ left]
  ⟨[(8, -3), (72, 1), (128, 1), (129, 1), (130, 1), (131, 1)], 0⟩,
  -- 62 matrix[151] upper · Q9ProfileRows.chosen_degree(false, 8) [equality, left ≤ right]
  ⟨[(8, 3), (72, -1), (128, -1), (129, -1), (130, -1), (131, -1)], 0⟩,
  -- 63 matrix[152] lower · Q9ProfileRows.opposite_degree(false, 8) [equality, right ≤ left]
  ⟨[(40, -3), (72, 1), (99, 1), (132, 1), (137, 1), (146, 1)], 0⟩,
  -- 64 matrix[152] upper · Q9ProfileRows.opposite_degree(false, 8) [equality, left ≤ right]
  ⟨[(40, 3), (72, -1), (99, -1), (132, -1), (137, -1), (146, -1)], 0⟩,
  -- 65 matrix[154] upper · Q9ProfileRows.edge_target(false, 8, 0)
  ⟨[(41, -1), (128, 1)], 0⟩,
  -- 66 matrix[157] upper · Q9ProfileRows.edge_source(false, 8, 1)
  ⟨[(8, -1), (129, 1)], 0⟩,
  -- 67 matrix[161] upper · Q9ProfileRows.edge_source(false, 8, 2)
  ⟨[(8, -1), (130, 1)], 0⟩,
  -- 68 matrix[162] upper · Q9ProfileRows.edge_target(false, 8, 2)
  ⟨[(44, -1), (130, 1)], 0⟩,
  -- 69 matrix[166] upper · Q9ProfileRows.edge_target(false, 8, 3)
  ⟨[(32, -1), (131, 1)], 0⟩,
  -- 70 matrix[169] upper · Q9ProfileRows.chosen_degree(false, 9) [equality, left ≤ right]
  ⟨[(9, 3), (73, -1), (132, -1), (133, -1), (134, -1), (135, -1)], 0⟩,
  -- 71 matrix[170] lower · Q9ProfileRows.opposite_degree(false, 9) [equality, right ≤ left]
  ⟨[(41, -3), (73, 1), (103, 1), (128, 1), (141, 1), (150, 1)], 0⟩,
  -- 72 matrix[171] upper · Q9ProfileRows.edge_source(false, 9, 0)
  ⟨[(9, -1), (132, 1)], 0⟩,
  -- 73 matrix[175] upper · Q9ProfileRows.edge_source(false, 9, 1)
  ⟨[(9, -1), (133, 1)], 0⟩,
  -- 74 matrix[176] upper · Q9ProfileRows.edge_target(false, 9, 1)
  ⟨[(43, -1), (133, 1)], 0⟩,
  -- 75 matrix[179] upper · Q9ProfileRows.edge_source(false, 9, 2)
  ⟨[(9, -1), (134, 1)], 0⟩,
  -- 76 matrix[180] upper · Q9ProfileRows.edge_target(false, 9, 2)
  ⟨[(45, -1), (134, 1)], 0⟩,
  -- 77 matrix[184] upper · Q9ProfileRows.edge_target(false, 9, 3)
  ⟨[(33, -1), (135, 1)], 0⟩,
  -- 78 matrix[187] lower · Q9ProfileRows.chosen_degree(false, 10) [equality, right ≤ left]
  ⟨[(10, -3), (74, 1), (136, 1), (137, 1), (138, 1), (139, 1)], 0⟩,
  -- 79 matrix[187] upper · Q9ProfileRows.chosen_degree(false, 10) [equality, left ≤ right]
  ⟨[(10, 3), (74, -1), (136, -1), (137, -1), (138, -1), (139, -1)], 0⟩,
  -- 80 matrix[188] lower · Q9ProfileRows.opposite_degree(false, 10) [equality, right ≤ left]
  ⟨[(42, -3), (74, 1), (107, 1), (129, 1), (140, 1), (154, 1)], 0⟩,
  -- 81 matrix[188] upper · Q9ProfileRows.opposite_degree(false, 10) [equality, left ≤ right]
  ⟨[(42, 3), (74, -1), (107, -1), (129, -1), (140, -1), (154, -1)], 0⟩,
  -- 82 matrix[190] upper · Q9ProfileRows.edge_target(false, 10, 0)
  ⟨[(43, -1), (136, 1)], 0⟩,
  -- 83 matrix[193] upper · Q9ProfileRows.edge_source(false, 10, 1)
  ⟨[(10, -1), (137, 1)], 0⟩,
  -- 84 matrix[194] upper · Q9ProfileRows.edge_target(false, 10, 1)
  ⟨[(40, -1), (137, 1)], 0⟩,
  -- 85 matrix[197] upper · Q9ProfileRows.edge_source(false, 10, 2)
  ⟨[(10, -1), (138, 1)], 0⟩,
  -- 86 matrix[202] upper · Q9ProfileRows.edge_target(false, 10, 3)
  ⟨[(34, -1), (139, 1)], 0⟩,
  -- 87 matrix[205] upper · Q9ProfileRows.chosen_degree(false, 11) [equality, left ≤ right]
  ⟨[(11, 3), (75, -1), (140, -1), (141, -1), (142, -1), (143, -1)], 0⟩,
  -- 88 matrix[206] lower · Q9ProfileRows.opposite_degree(false, 11) [equality, right ≤ left]
  ⟨[(43, -3), (75, 1), (111, 1), (133, 1), (136, 1), (158, 1)], 0⟩,
  -- 89 matrix[207] upper · Q9ProfileRows.edge_source(false, 11, 0)
  ⟨[(11, -1), (140, 1)], 0⟩,
  -- 90 matrix[212] upper · Q9ProfileRows.edge_target(false, 11, 1)
  ⟨[(41, -1), (141, 1)], 0⟩,
  -- 91 matrix[215] upper · Q9ProfileRows.edge_source(false, 11, 2)
  ⟨[(11, -1), (142, 1)], 0⟩,
  -- 92 matrix[219] upper · Q9ProfileRows.edge_source(false, 11, 3)
  ⟨[(11, -1), (143, 1)], 0⟩,
  -- 93 matrix[223] lower · Q9ProfileRows.chosen_degree(false, 12) [equality, right ≤ left]
  ⟨[(12, -3), (76, 1), (144, 1), (145, 1), (146, 1), (147, 1)], 0⟩,
  -- 94 matrix[224] upper · Q9ProfileRows.opposite_degree(false, 12) [equality, left ≤ right]
  ⟨[(44, 3), (76, -1), (115, -1), (130, -1), (148, -1), (153, -1)], 0⟩,
  -- 95 matrix[233] upper · Q9ProfileRows.edge_source(false, 12, 2)
  ⟨[(12, -1), (146, 1)], 0⟩,
  -- 96 matrix[241] lower · Q9ProfileRows.chosen_degree(false, 13) [equality, right ≤ left]
  ⟨[(13, -3), (77, 1), (148, 1), (149, 1), (150, 1), (151, 1)], 0⟩,
  -- 97 matrix[242] lower · Q9ProfileRows.opposite_degree(false, 13) [equality, right ≤ left]
  ⟨[(45, -3), (77, 1), (119, 1), (134, 1), (144, 1), (157, 1)], 0⟩,
  -- 98 matrix[242] upper · Q9ProfileRows.opposite_degree(false, 13) [equality, left ≤ right]
  ⟨[(45, 3), (77, -1), (119, -1), (134, -1), (144, -1), (157, -1)], 0⟩,
  -- 99 matrix[243] upper · Q9ProfileRows.edge_source(false, 13, 0)
  ⟨[(13, -1), (148, 1)], 0⟩,
  -- 100 matrix[247] upper · Q9ProfileRows.edge_source(false, 13, 1)
  ⟨[(13, -1), (149, 1)], 0⟩,
  -- 101 matrix[252] upper · Q9ProfileRows.edge_target(false, 13, 2)
  ⟨[(41, -1), (150, 1)], 0⟩,
  -- 102 matrix[255] upper · Q9ProfileRows.edge_source(false, 13, 3)
  ⟨[(13, -1), (151, 1)], 0⟩,
  -- 103 matrix[259] lower · Q9ProfileRows.chosen_degree(false, 14) [equality, right ≤ left]
  ⟨[(14, -3), (78, 1), (152, 1), (153, 1), (154, 1), (155, 1)], 0⟩,
  -- 104 matrix[260] upper · Q9ProfileRows.opposite_degree(false, 14) [equality, left ≤ right]
  ⟨[(46, 3), (78, -1), (123, -1), (138, -1), (145, -1), (156, -1)], 0⟩,
  -- 105 matrix[266] upper · Q9ProfileRows.edge_target(false, 14, 1)
  ⟨[(44, -1), (153, 1)], 0⟩,
  -- 106 matrix[270] upper · Q9ProfileRows.edge_target(false, 14, 2)
  ⟨[(42, -1), (154, 1)], 0⟩,
  -- 107 matrix[277] lower · Q9ProfileRows.chosen_degree(false, 15) [equality, right ≤ left]
  ⟨[(15, -3), (79, 1), (156, 1), (157, 1), (158, 1), (159, 1)], 0⟩,
  -- 108 matrix[277] upper · Q9ProfileRows.chosen_degree(false, 15) [equality, left ≤ right]
  ⟨[(15, 3), (79, -1), (156, -1), (157, -1), (158, -1), (159, -1)], 0⟩,
  -- 109 matrix[278] lower · Q9ProfileRows.opposite_degree(false, 15) [equality, right ≤ left]
  ⟨[(47, -3), (79, 1), (127, 1), (142, 1), (149, 1), (152, 1)], 0⟩,
  -- 110 matrix[278] upper · Q9ProfileRows.opposite_degree(false, 15) [equality, left ≤ right]
  ⟨[(47, 3), (79, -1), (127, -1), (142, -1), (149, -1), (152, -1)], 0⟩,
  -- 111 matrix[279] upper · Q9ProfileRows.edge_source(false, 15, 0)
  ⟨[(15, -1), (156, 1)], 0⟩,
  -- 112 matrix[280] upper · Q9ProfileRows.edge_target(false, 15, 0)
  ⟨[(46, -1), (156, 1)], 0⟩,
  -- 113 matrix[284] upper · Q9ProfileRows.edge_target(false, 15, 1)
  ⟨[(45, -1), (157, 1)], 0⟩,
  -- 114 matrix[288] upper · Q9ProfileRows.edge_target(false, 15, 2)
  ⟨[(43, -1), (158, 1)], 0⟩,
  -- 115 matrix[295] lower · Q9ProfileRows.chosen_sum(true) [equality, right ≤ left]
  ⟨[(16, -1), (17, -1), (18, -1), (19, -1), (20, -1), (21, -1), (22, -1), (23, -1), (24, -1), (25, -1), (26, -1), (27, -1), (28, -1), (29, -1), (30, -1), (31, -1), (225, 3)], 0⟩,
  -- 116 matrix[296] lower · Q9ProfileRows.opposite_sum(true) [equality, right ≤ left]
  ⟨[(48, -1), (49, -1), (50, -1), (51, -1), (52, -1), (53, -1), (54, -1), (55, -1), (56, -1), (57, -1), (58, -1), (59, -1), (60, -1), (61, -1), (62, -1), (63, -1), (225, 3)], 0⟩,
  -- 117 matrix[297] lower · Q9ProfileRows.free_sum(true) [equality, right ≤ left]
  ⟨[(80, -1), (81, -1), (82, -1), (83, -1), (84, -1), (85, -1), (86, -1), (87, -1), (88, -1), (89, -1), (90, -1), (91, -1), (92, -1), (93, -1), (94, -1), (95, -1), (225, 5)], 0⟩,
  -- 118 matrix[298] upper · Q9ProfileRows.edge_sum(true, 0) [equality, left ≤ right]
  ⟨[(160, 1), (164, 1), (168, 1), (172, 1), (176, 1), (180, 1), (184, 1), (188, 1), (192, 1), (196, 1), (200, 1), (204, 1), (208, 1), (212, 1), (216, 1), (220, 1), (225, -1)], 0⟩,
  -- 119 matrix[299] lower · Q9ProfileRows.edge_sum(true, 1) [equality, right ≤ left]
  ⟨[(161, -1), (165, -1), (169, -1), (173, -1), (177, -1), (181, -1), (185, -1), (189, -1), (193, -1), (197, -1), (201, -1), (205, -1), (209, -1), (213, -1), (217, -1), (221, -1), (225, 1)], 0⟩,
  -- 120 matrix[299] upper · Q9ProfileRows.edge_sum(true, 1) [equality, left ≤ right]
  ⟨[(161, 1), (165, 1), (169, 1), (173, 1), (177, 1), (181, 1), (185, 1), (189, 1), (193, 1), (197, 1), (201, 1), (205, 1), (209, 1), (213, 1), (217, 1), (221, 1), (225, -1)], 0⟩,
  -- 121 matrix[300] lower · Q9ProfileRows.edge_sum(true, 2) [equality, right ≤ left]
  ⟨[(162, -1), (166, -1), (170, -1), (174, -1), (178, -1), (182, -1), (186, -1), (190, -1), (194, -1), (198, -1), (202, -1), (206, -1), (210, -1), (214, -1), (218, -1), (222, -1), (225, 1)], 0⟩,
  -- 122 matrix[300] upper · Q9ProfileRows.edge_sum(true, 2) [equality, left ≤ right]
  ⟨[(162, 1), (166, 1), (170, 1), (174, 1), (178, 1), (182, 1), (186, 1), (190, 1), (194, 1), (198, 1), (202, 1), (206, 1), (210, 1), (214, 1), (218, 1), (222, 1), (225, -1)], 0⟩,
  -- 123 matrix[301] upper · Q9ProfileRows.edge_sum(true, 3) [equality, left ≤ right]
  ⟨[(163, 1), (167, 1), (171, 1), (175, 1), (179, 1), (183, 1), (187, 1), (191, 1), (195, 1), (199, 1), (203, 1), (207, 1), (211, 1), (215, 1), (219, 1), (223, 1), (225, -1)], 0⟩,
  -- 124 matrix[302] upper · Q9ProfileRows.chosen_degree(true, 0) [equality, left ≤ right]
  ⟨[(16, 3), (80, -1), (160, -1), (161, -1), (162, -1), (163, -1)], 0⟩,
  -- 125 matrix[303] lower · Q9ProfileRows.opposite_degree(true, 0) [equality, right ≤ left]
  ⟨[(48, -3), (80, 1), (164, 1), (169, 1), (178, 1), (195, 1)], 0⟩,
  -- 126 matrix[320] upper · Q9ProfileRows.chosen_degree(true, 1) [equality, left ≤ right]
  ⟨[(17, 3), (81, -1), (164, -1), (165, -1), (166, -1), (167, -1)], 0⟩,
  -- 127 matrix[321] lower · Q9ProfileRows.opposite_degree(true, 1) [equality, right ≤ left]
  ⟨[(49, -3), (81, 1), (160, 1), (173, 1), (182, 1), (199, 1)], 0⟩,
  -- 128 matrix[327] upper · Q9ProfileRows.edge_target(true, 1, 1)
  ⟨[(51, -1), (165, 1)], 0⟩,
  -- 129 matrix[331] upper · Q9ProfileRows.edge_target(true, 1, 2)
  ⟨[(53, -1), (166, 1)], 0⟩,
  -- 130 matrix[338] lower · Q9ProfileRows.chosen_degree(true, 2) [equality, right ≤ left]
  ⟨[(18, -3), (82, 1), (168, 1), (169, 1), (170, 1), (171, 1)], 0⟩,
  -- 131 matrix[338] upper · Q9ProfileRows.chosen_degree(true, 2) [equality, left ≤ right]
  ⟨[(18, 3), (82, -1), (168, -1), (169, -1), (170, -1), (171, -1)], 0⟩,
  -- 132 matrix[339] lower · Q9ProfileRows.opposite_degree(true, 2) [equality, right ≤ left]
  ⟨[(50, -3), (82, 1), (161, 1), (172, 1), (186, 1), (203, 1)], 0⟩,
  -- 133 matrix[349] upper · Q9ProfileRows.edge_target(true, 2, 2)
  ⟨[(54, -1), (170, 1)], 0⟩,
  -- 134 matrix[356] upper · Q9ProfileRows.chosen_degree(true, 3) [equality, left ≤ right]
  ⟨[(19, 3), (83, -1), (172, -1), (173, -1), (174, -1), (175, -1)], 0⟩,
  -- 135 matrix[357] lower · Q9ProfileRows.opposite_degree(true, 3) [equality, right ≤ left]
  ⟨[(51, -3), (83, 1), (165, 1), (168, 1), (190, 1), (207, 1)], 0⟩,
  -- 136 matrix[357] upper · Q9ProfileRows.opposite_degree(true, 3) [equality, left ≤ right]
  ⟨[(51, 3), (83, -1), (165, -1), (168, -1), (190, -1), (207, -1)], 0⟩,
  -- 137 matrix[367] upper · Q9ProfileRows.edge_target(true, 3, 2)
  ⟨[(55, -1), (174, 1)], 0⟩,
  -- 138 matrix[374] lower · Q9ProfileRows.chosen_degree(true, 4) [equality, right ≤ left]
  ⟨[(20, -3), (84, 1), (176, 1), (177, 1), (178, 1), (179, 1)], 0⟩,
  -- 139 matrix[374] upper · Q9ProfileRows.chosen_degree(true, 4) [equality, left ≤ right]
  ⟨[(20, 3), (84, -1), (176, -1), (177, -1), (178, -1), (179, -1)], 0⟩,
  -- 140 matrix[375] lower · Q9ProfileRows.opposite_degree(true, 4) [equality, right ≤ left]
  ⟨[(52, -3), (84, 1), (162, 1), (180, 1), (185, 1), (211, 1)], 0⟩,
  -- 141 matrix[381] upper · Q9ProfileRows.edge_target(true, 4, 1)
  ⟨[(54, -1), (177, 1)], 0⟩,
  -- 142 matrix[392] lower · Q9ProfileRows.chosen_degree(true, 5) [equality, right ≤ left]
  ⟨[(21, -3), (85, 1), (180, 1), (181, 1), (182, 1), (183, 1)], 0⟩,
  -- 143 matrix[392] upper · Q9ProfileRows.chosen_degree(true, 5) [equality, left ≤ right]
  ⟨[(21, 3), (85, -1), (180, -1), (181, -1), (182, -1), (183, -1)], 0⟩,
  -- 144 matrix[393] lower · Q9ProfileRows.opposite_degree(true, 5) [equality, right ≤ left]
  ⟨[(53, -3), (85, 1), (166, 1), (176, 1), (189, 1), (215, 1)], 0⟩,
  -- 145 matrix[393] upper · Q9ProfileRows.opposite_degree(true, 5) [equality, left ≤ right]
  ⟨[(53, 3), (85, -1), (166, -1), (176, -1), (189, -1), (215, -1)], 0⟩,
  -- 146 matrix[399] upper · Q9ProfileRows.edge_target(true, 5, 1)
  ⟨[(55, -1), (181, 1)], 0⟩,
  -- 147 matrix[410] lower · Q9ProfileRows.chosen_degree(true, 6) [equality, right ≤ left]
  ⟨[(22, -3), (86, 1), (184, 1), (185, 1), (186, 1), (187, 1)], 0⟩,
  -- 148 matrix[411] upper · Q9ProfileRows.opposite_degree(true, 6) [equality, left ≤ right]
  ⟨[(54, 3), (86, -1), (170, -1), (177, -1), (188, -1), (219, -1)], 0⟩,
  -- 149 matrix[424] upper · Q9ProfileRows.edge_source(true, 6, 3)
  ⟨[(22, -1), (187, 1)], 0⟩,
  -- 150 matrix[428] lower · Q9ProfileRows.chosen_degree(true, 7) [equality, right ≤ left]
  ⟨[(23, -3), (87, 1), (188, 1), (189, 1), (190, 1), (191, 1)], 0⟩,
  -- 151 matrix[429] upper · Q9ProfileRows.opposite_degree(true, 7) [equality, left ≤ right]
  ⟨[(55, 3), (87, -1), (174, -1), (181, -1), (184, -1), (223, -1)], 0⟩,
  -- 152 matrix[438] upper · Q9ProfileRows.edge_source(true, 7, 2)
  ⟨[(23, -1), (190, 1)], 0⟩,
  -- 153 matrix[446] lower · Q9ProfileRows.chosen_degree(true, 8) [equality, right ≤ left]
  ⟨[(24, -3), (88, 1), (192, 1), (193, 1), (194, 1), (195, 1)], 0⟩,
  -- 154 matrix[446] upper · Q9ProfileRows.chosen_degree(true, 8) [equality, left ≤ right]
  ⟨[(24, 3), (88, -1), (192, -1), (193, -1), (194, -1), (195, -1)], 0⟩,
  -- 155 matrix[447] lower · Q9ProfileRows.opposite_degree(true, 8) [equality, right ≤ left]
  ⟨[(56, -3), (88, 1), (163, 1), (196, 1), (201, 1), (210, 1)], 0⟩,
  -- 156 matrix[447] upper · Q9ProfileRows.opposite_degree(true, 8) [equality, left ≤ right]
  ⟨[(56, 3), (88, -1), (163, -1), (196, -1), (201, -1), (210, -1)], 0⟩,
  -- 157 matrix[464] upper · Q9ProfileRows.chosen_degree(true, 9) [equality, left ≤ right]
  ⟨[(25, 3), (89, -1), (196, -1), (197, -1), (198, -1), (199, -1)], 0⟩,
  -- 158 matrix[465] lower · Q9ProfileRows.opposite_degree(true, 9) [equality, right ≤ left]
  ⟨[(57, -3), (89, 1), (167, 1), (192, 1), (205, 1), (214, 1)], 0⟩,
  -- 159 matrix[482] lower · Q9ProfileRows.chosen_degree(true, 10) [equality, right ≤ left]
  ⟨[(26, -3), (90, 1), (200, 1), (201, 1), (202, 1), (203, 1)], 0⟩,
  -- 160 matrix[482] upper · Q9ProfileRows.chosen_degree(true, 10) [equality, left ≤ right]
  ⟨[(26, 3), (90, -1), (200, -1), (201, -1), (202, -1), (203, -1)], 0⟩,
  -- 161 matrix[483] lower · Q9ProfileRows.opposite_degree(true, 10) [equality, right ≤ left]
  ⟨[(58, -3), (90, 1), (171, 1), (193, 1), (204, 1), (218, 1)], 0⟩,
  -- 162 matrix[483] upper · Q9ProfileRows.opposite_degree(true, 10) [equality, left ≤ right]
  ⟨[(58, 3), (90, -1), (171, -1), (193, -1), (204, -1), (218, -1)], 0⟩,
  -- 163 matrix[492] upper · Q9ProfileRows.edge_source(true, 10, 2)
  ⟨[(26, -1), (202, 1)], 0⟩,
  -- 164 matrix[493] upper · Q9ProfileRows.edge_target(true, 10, 2)
  ⟨[(62, -1), (202, 1)], 0⟩,
  -- 165 matrix[500] lower · Q9ProfileRows.chosen_degree(true, 11) [equality, right ≤ left]
  ⟨[(27, -3), (91, 1), (204, 1), (205, 1), (206, 1), (207, 1)], 0⟩,
  -- 166 matrix[500] upper · Q9ProfileRows.chosen_degree(true, 11) [equality, left ≤ right]
  ⟨[(27, 3), (91, -1), (204, -1), (205, -1), (206, -1), (207, -1)], 0⟩,
  -- 167 matrix[501] lower · Q9ProfileRows.opposite_degree(true, 11) [equality, right ≤ left]
  ⟨[(59, -3), (91, 1), (175, 1), (197, 1), (200, 1), (222, 1)], 0⟩,
  -- 168 matrix[511] upper · Q9ProfileRows.edge_target(true, 11, 2)
  ⟨[(63, -1), (206, 1)], 0⟩,
  -- 169 matrix[518] lower · Q9ProfileRows.chosen_degree(true, 12) [equality, right ≤ left]
  ⟨[(28, -3), (92, 1), (208, 1), (209, 1), (210, 1), (211, 1)], 0⟩,
  -- 170 matrix[518] upper · Q9ProfileRows.chosen_degree(true, 12) [equality, left ≤ right]
  ⟨[(28, 3), (92, -1), (208, -1), (209, -1), (210, -1), (211, -1)], 0⟩,
  -- 171 matrix[519] lower · Q9ProfileRows.opposite_degree(true, 12) [equality, right ≤ left]
  ⟨[(60, -3), (92, 1), (179, 1), (194, 1), (212, 1), (217, 1)], 0⟩,
  -- 172 matrix[519] upper · Q9ProfileRows.opposite_degree(true, 12) [equality, left ≤ right]
  ⟨[(60, 3), (92, -1), (179, -1), (194, -1), (212, -1), (217, -1)], 0⟩,
  -- 173 matrix[524] upper · Q9ProfileRows.edge_source(true, 12, 1)
  ⟨[(28, -1), (209, 1)], 0⟩,
  -- 174 matrix[525] upper · Q9ProfileRows.edge_target(true, 12, 1)
  ⟨[(62, -1), (209, 1)], 0⟩,
  -- 175 matrix[536] lower · Q9ProfileRows.chosen_degree(true, 13) [equality, right ≤ left]
  ⟨[(29, -3), (93, 1), (212, 1), (213, 1), (214, 1), (215, 1)], 0⟩,
  -- 176 matrix[536] upper · Q9ProfileRows.chosen_degree(true, 13) [equality, left ≤ right]
  ⟨[(29, 3), (93, -1), (212, -1), (213, -1), (214, -1), (215, -1)], 0⟩,
  -- 177 matrix[537] lower · Q9ProfileRows.opposite_degree(true, 13) [equality, right ≤ left]
  ⟨[(61, -3), (93, 1), (183, 1), (198, 1), (208, 1), (221, 1)], 0⟩,
  -- 178 matrix[543] upper · Q9ProfileRows.edge_target(true, 13, 1)
  ⟨[(63, -1), (213, 1)], 0⟩,
  -- 179 matrix[554] lower · Q9ProfileRows.chosen_degree(true, 14) [equality, right ≤ left]
  ⟨[(30, -3), (94, 1), (216, 1), (217, 1), (218, 1), (219, 1)], 0⟩,
  -- 180 matrix[555] upper · Q9ProfileRows.opposite_degree(true, 14) [equality, left ≤ right]
  ⟨[(62, 3), (94, -1), (187, -1), (202, -1), (209, -1), (220, -1)], 0⟩,
  -- 181 matrix[572] lower · Q9ProfileRows.chosen_degree(true, 15) [equality, right ≤ left]
  ⟨[(31, -3), (95, 1), (220, 1), (221, 1), (222, 1), (223, 1)], 0⟩,
  -- 182 matrix[573] upper · Q9ProfileRows.opposite_degree(true, 15) [equality, left ≤ right]
  ⟨[(63, 3), (95, -1), (191, -1), (206, -1), (213, -1), (216, -1)], 0⟩,
  -- 183 matrix[574] upper · Q9ProfileRows.edge_source(true, 15, 0)
  ⟨[(31, -1), (220, 1)], 0⟩,
  -- 184 matrix[590] lower · Q9ProfileRows.direction_sum() [equality, right ≤ left]
  ⟨[(224, -1), (225, -1)], -43⟩,
  -- 185 matrix[591] upper · Q9ProfileRows.total_cap(0)
  ⟨[(0, 1), (16, 1), (32, 1), (48, 1)], 17⟩,
  -- 186 matrix[592] upper · Q9ProfileRows.exposed_joint_cap(true, 0)
  ⟨[(0, 2), (16, 2), (32, 1), (48, 1)], 29⟩,
  -- 187 matrix[594] upper · Q9ProfileRows.total_cap(1)
  ⟨[(1, 1), (17, 1), (33, 1), (49, 1)], 17⟩,
  -- 188 matrix[597] upper · Q9ProfileRows.total_cap(2)
  ⟨[(2, 1), (18, 1), (34, 1), (50, 1)], 17⟩,
  -- 189 matrix[601] upper · Q9ProfileRows.mixed_one_hot(3) [equality, left ≤ right]
  ⟨[(226, 1), (227, 1), (228, 1), (229, 1), (230, 1), (231, 1), (232, 1), (233, 1), (234, 1), (235, 1)], 1⟩,
  -- 190 matrix[602] upper · Q9ProfileRows.mixed_chosen(false, 3) [equality, left ≤ right]
  ⟨[(3, 1), (226, -1), (227, -1), (228, -1), (229, -1), (230, -1), (231, -2), (232, -2), (233, -3), (234, -4), (235, -5)], 0⟩,
  -- 191 matrix[603] upper · Q9ProfileRows.mixed_chosen(true, 3) [equality, left ≤ right]
  ⟨[(19, 1), (226, -1), (227, -2), (228, -3), (229, -4), (230, -5), (231, -1), (232, -2), (233, -1), (234, -1), (235, -1)], 0⟩,
  -- 192 matrix[604] upper · Q9ProfileRows.mixed_opposite_cap(3)
  ⟨[(35, 1), (51, 1), (226, -15), (227, -14), (228, -13), (229, -11), (230, -9), (231, -14), (232, -13), (233, -13), (234, -11), (235, -9)], 0⟩,
  -- 193 matrix[605] upper · Q9ProfileRows.total_cap(4)
  ⟨[(4, 1), (20, 1), (36, 1), (52, 1)], 17⟩,
  -- 194 matrix[609] upper · Q9ProfileRows.mixed_one_hot(5) [equality, left ≤ right]
  ⟨[(236, 1), (237, 1), (238, 1), (239, 1), (240, 1), (241, 1), (242, 1), (243, 1), (244, 1), (245, 1)], 1⟩,
  -- 195 matrix[610] upper · Q9ProfileRows.mixed_chosen(false, 5) [equality, left ≤ right]
  ⟨[(5, 1), (236, -1), (237, -1), (238, -1), (239, -1), (240, -1), (241, -2), (242, -2), (243, -3), (244, -4), (245, -5)], 0⟩,
  -- 196 matrix[611] upper · Q9ProfileRows.mixed_chosen(true, 5) [equality, left ≤ right]
  ⟨[(21, 1), (236, -1), (237, -2), (238, -3), (239, -4), (240, -5), (241, -1), (242, -2), (243, -1), (244, -1), (245, -1)], 0⟩,
  -- 197 matrix[612] upper · Q9ProfileRows.mixed_opposite_cap(5)
  ⟨[(37, 1), (53, 1), (236, -15), (237, -14), (238, -13), (239, -11), (240, -9), (241, -14), (242, -13), (243, -13), (244, -11), (245, -9)], 0⟩,
  -- 198 matrix[614] upper · Q9ProfileRows.mixed_one_hot(6) [equality, left ≤ right]
  ⟨[(246, 1), (247, 1), (248, 1), (249, 1), (250, 1), (251, 1), (252, 1), (253, 1), (254, 1), (255, 1)], 1⟩,
  -- 199 matrix[615] upper · Q9ProfileRows.mixed_chosen(false, 6) [equality, left ≤ right]
  ⟨[(6, 1), (246, -1), (247, -1), (248, -1), (249, -1), (250, -1), (251, -2), (252, -2), (253, -3), (254, -4), (255, -5)], 0⟩,
  -- 200 matrix[616] upper · Q9ProfileRows.mixed_chosen(true, 6) [equality, left ≤ right]
  ⟨[(22, 1), (246, -1), (247, -2), (248, -3), (249, -4), (250, -5), (251, -1), (252, -2), (253, -1), (254, -1), (255, -1)], 0⟩,
  -- 201 matrix[617] upper · Q9ProfileRows.mixed_opposite_cap(6)
  ⟨[(38, 1), (54, 1), (246, -15), (247, -14), (248, -13), (249, -11), (250, -9), (251, -14), (252, -13), (253, -13), (254, -11), (255, -9)], 0⟩,
  -- 202 matrix[618] upper · Q9ProfileRows.total_cap(7)
  ⟨[(7, 1), (23, 1), (39, 1), (55, 1)], 17⟩,
  -- 203 matrix[622] upper · Q9ProfileRows.mixed_one_hot(8) [equality, left ≤ right]
  ⟨[(256, 1), (257, 1), (258, 1), (259, 1), (260, 1), (261, 1), (262, 1), (263, 1), (264, 1), (265, 1)], 1⟩,
  -- 204 matrix[623] upper · Q9ProfileRows.mixed_chosen(false, 8) [equality, left ≤ right]
  ⟨[(8, 1), (256, -1), (257, -1), (258, -1), (259, -1), (260, -1), (261, -2), (262, -2), (263, -3), (264, -4), (265, -5)], 0⟩,
  -- 205 matrix[624] upper · Q9ProfileRows.mixed_chosen(true, 8) [equality, left ≤ right]
  ⟨[(24, 1), (256, -1), (257, -2), (258, -3), (259, -4), (260, -5), (261, -1), (262, -2), (263, -1), (264, -1), (265, -1)], 0⟩,
  -- 206 matrix[625] upper · Q9ProfileRows.mixed_opposite_cap(8)
  ⟨[(40, 1), (56, 1), (256, -15), (257, -14), (258, -13), (259, -11), (260, -9), (261, -14), (262, -13), (263, -13), (264, -11), (265, -9)], 0⟩,
  -- 207 matrix[626] upper · Q9ProfileRows.total_cap(9)
  ⟨[(9, 1), (25, 1), (41, 1), (57, 1)], 17⟩,
  -- 208 matrix[627] upper · Q9ProfileRows.exposed_joint_cap(true, 9)
  ⟨[(9, 2), (25, 2), (41, 1), (57, 1)], 29⟩,
  -- 209 matrix[630] upper · Q9ProfileRows.mixed_one_hot(10) [equality, left ≤ right]
  ⟨[(266, 1), (267, 1), (268, 1), (269, 1), (270, 1), (271, 1), (272, 1), (273, 1), (274, 1), (275, 1)], 1⟩,
  -- 210 matrix[631] upper · Q9ProfileRows.mixed_chosen(false, 10) [equality, left ≤ right]
  ⟨[(10, 1), (266, -1), (267, -1), (268, -1), (269, -1), (270, -1), (271, -2), (272, -2), (273, -3), (274, -4), (275, -5)], 0⟩,
  -- 211 matrix[632] upper · Q9ProfileRows.mixed_chosen(true, 10) [equality, left ≤ right]
  ⟨[(26, 1), (266, -1), (267, -2), (268, -3), (269, -4), (270, -5), (271, -1), (272, -2), (273, -1), (274, -1), (275, -1)], 0⟩,
  -- 212 matrix[633] upper · Q9ProfileRows.mixed_opposite_cap(10)
  ⟨[(42, 1), (58, 1), (266, -15), (267, -14), (268, -13), (269, -11), (270, -9), (271, -14), (272, -13), (273, -13), (274, -11), (275, -9)], 0⟩,
  -- 213 matrix[634] upper · Q9ProfileRows.total_cap(11)
  ⟨[(11, 1), (27, 1), (43, 1), (59, 1)], 17⟩,
  -- 214 matrix[638] upper · Q9ProfileRows.mixed_one_hot(12) [equality, left ≤ right]
  ⟨[(276, 1), (277, 1), (278, 1), (279, 1), (280, 1), (281, 1), (282, 1), (283, 1), (284, 1), (285, 1)], 1⟩,
  -- 215 matrix[639] upper · Q9ProfileRows.mixed_chosen(false, 12) [equality, left ≤ right]
  ⟨[(12, 1), (276, -1), (277, -1), (278, -1), (279, -1), (280, -1), (281, -2), (282, -2), (283, -3), (284, -4), (285, -5)], 0⟩,
  -- 216 matrix[640] upper · Q9ProfileRows.mixed_chosen(true, 12) [equality, left ≤ right]
  ⟨[(28, 1), (276, -1), (277, -2), (278, -3), (279, -4), (280, -5), (281, -1), (282, -2), (283, -1), (284, -1), (285, -1)], 0⟩,
  -- 217 matrix[641] upper · Q9ProfileRows.mixed_opposite_cap(12)
  ⟨[(44, 1), (60, 1), (276, -15), (277, -14), (278, -13), (279, -11), (280, -9), (281, -14), (282, -13), (283, -13), (284, -11), (285, -9)], 0⟩,
  -- 218 matrix[642] upper · Q9ProfileRows.total_cap(13)
  ⟨[(13, 1), (29, 1), (45, 1), (61, 1)], 17⟩,
  -- 219 matrix[646] upper · Q9ProfileRows.mixed_one_hot(14) [equality, left ≤ right]
  ⟨[(286, 1), (287, 1), (288, 1), (289, 1), (290, 1), (291, 1), (292, 1), (293, 1), (294, 1), (295, 1)], 1⟩,
  -- 220 matrix[647] upper · Q9ProfileRows.mixed_chosen(false, 14) [equality, left ≤ right]
  ⟨[(14, 1), (286, -1), (287, -1), (288, -1), (289, -1), (290, -1), (291, -2), (292, -2), (293, -3), (294, -4), (295, -5)], 0⟩,
  -- 221 matrix[648] upper · Q9ProfileRows.mixed_chosen(true, 14) [equality, left ≤ right]
  ⟨[(30, 1), (286, -1), (287, -2), (288, -3), (289, -4), (290, -5), (291, -1), (292, -2), (293, -1), (294, -1), (295, -1)], 0⟩,
  -- 222 matrix[649] upper · Q9ProfileRows.mixed_opposite_cap(14)
  ⟨[(46, 1), (62, 1), (286, -15), (287, -14), (288, -13), (289, -11), (290, -9), (291, -14), (292, -13), (293, -13), (294, -11), (295, -9)], 0⟩,
  -- 223 matrix[651] upper · Q9ProfileRows.mixed_one_hot(15) [equality, left ≤ right]
  ⟨[(296, 1), (297, 1), (298, 1), (299, 1), (300, 1), (301, 1), (302, 1), (303, 1), (304, 1), (305, 1)], 1⟩,
  -- 224 matrix[652] upper · Q9ProfileRows.mixed_chosen(false, 15) [equality, left ≤ right]
  ⟨[(15, 1), (296, -1), (297, -1), (298, -1), (299, -1), (300, -1), (301, -2), (302, -2), (303, -3), (304, -4), (305, -5)], 0⟩,
  -- 225 matrix[653] upper · Q9ProfileRows.mixed_chosen(true, 15) [equality, left ≤ right]
  ⟨[(31, 1), (296, -1), (297, -2), (298, -3), (299, -4), (300, -5), (301, -1), (302, -2), (303, -1), (304, -1), (305, -1)], 0⟩,
  -- 226 matrix[654] upper · Q9ProfileRows.mixed_opposite_cap(15)
  ⟨[(47, 1), (63, 1), (296, -15), (297, -14), (298, -13), (299, -11), (300, -9), (301, -14), (302, -13), (303, -13), (304, -11), (305, -9)], 0⟩,
  -- 227 matrix[656] upper · Q9ProfileRows.exposure_link(false, 7, 1)
  ⟨[(240, 1), (306, -1)], 0⟩,
  -- 228 matrix[657] upper · Q9ProfileRows.exposure_link(false, 7, 0)
  ⟨[(250, 1), (306, -1)], 0⟩,
  -- 229 matrix[658] upper · Q9ProfileRows.exposure_link(false, 7, 3)
  ⟨[(300, 1), (306, -1)], 0⟩,
  -- 230 matrix[659] upper · Q9ProfileRows.exposure_cap(false, 7)
  ⟨[(7, 1), (306, 6)], 14⟩,
  -- 231 matrix[660] upper · Q9ProfileRows.exposure_link(true, 0, 3)
  ⟨[(265, 1), (307, -1)], 0⟩,
  -- 232 matrix[661] upper · Q9ProfileRows.exposure_cap(true, 0)
  ⟨[(16, 1), (307, 6)], 14⟩,
  -- 233 matrix[662] upper · Q9ProfileRows.exposure_link(true, 1, 1)
  ⟨[(235, 1), (308, -1)], 0⟩,
  -- 234 matrix[663] upper · Q9ProfileRows.exposure_link(true, 1, 2)
  ⟨[(245, 1), (308, -1)], 0⟩,
  -- 235 matrix[664] upper · Q9ProfileRows.exposure_cap(true, 1)
  ⟨[(17, 1), (308, 6)], 14⟩,
  -- 236 matrix[666] upper · Q9ProfileRows.exposure_link(true, 2, 0)
  ⟨[(235, 1), (309, -1)], 0⟩,
  -- 237 matrix[667] upper · Q9ProfileRows.exposure_link(true, 2, 2)
  ⟨[(255, 1), (309, -1)], 0⟩,
  -- 238 matrix[668] upper · Q9ProfileRows.exposure_cap(true, 2)
  ⟨[(18, 1), (309, 6)], 14⟩,
  -- 239 matrix[669] upper · Q9ProfileRows.exposure_link(true, 4, 3)
  ⟨[(285, 1), (310, -1)], 0⟩,
  -- 240 matrix[670] upper · Q9ProfileRows.exposure_link(true, 4, 0)
  ⟨[(245, 1), (310, -1)], 0⟩,
  -- 241 matrix[671] upper · Q9ProfileRows.exposure_link(true, 4, 1)
  ⟨[(255, 1), (310, -1)], 0⟩,
  -- 242 matrix[672] upper · Q9ProfileRows.exposure_cap(true, 4)
  ⟨[(20, 1), (310, 6)], 14⟩,
  -- 243 matrix[673] upper · Q9ProfileRows.exposure_link(true, 9, 0)
  ⟨[(265, 1), (311, -1)], 0⟩,
  -- 244 matrix[674] upper · Q9ProfileRows.exposure_cap(true, 9)
  ⟨[(25, 1), (311, 6)], 14⟩,
  -- 245 matrix[676] upper · Q9ProfileRows.exposure_link(true, 11, 3)
  ⟨[(235, 1), (312, -1)], 0⟩,
  -- 246 matrix[677] upper · Q9ProfileRows.exposure_link(true, 11, 2)
  ⟨[(305, 1), (312, -1)], 0⟩,
  -- 247 matrix[678] upper · Q9ProfileRows.exposure_cap(true, 11)
  ⟨[(27, 1), (312, 6)], 14⟩,
  -- 248 matrix[679] upper · Q9ProfileRows.exposure_link(true, 13, 0)
  ⟨[(285, 1), (313, -1)], 0⟩,
  -- 249 matrix[680] upper · Q9ProfileRows.exposure_link(true, 13, 3)
  ⟨[(245, 1), (313, -1)], 0⟩,
  -- 250 matrix[681] upper · Q9ProfileRows.exposure_link(true, 13, 1)
  ⟨[(305, 1), (313, -1)], 0⟩,
  -- 251 matrix[682] upper · Q9ProfileRows.exposure_cap(true, 13)
  ⟨[(29, 1), (313, 6)], 14⟩,
  -- 252 matrix[687] upper · Q9ProfileRows.midpoint_caps.1(7, 4, 5, 1, 0)
  ⟨[(7, 1), (20, 1), (37, 1), (53, 1)], 32⟩,
  -- 253 matrix[694] upper · Q9ProfileRows.midpoint_caps.2(7, 1, 5, 1, 2)
  ⟨[(1, 2), (5, 2), (7, 2), (17, 2), (21, 2), (23, 2), (33, 1), (37, 1), (39, 1), (49, 1), (53, 1), (55, 1)], 76⟩,
  -- 254 matrix[696] upper · Q9ProfileRows.midpoint_caps.2(7, 2, 6, 0, 2)
  ⟨[(2, 2), (6, 2), (7, 2), (18, 2), (22, 2), (23, 2), (34, 1), (38, 1), (39, 1), (50, 1), (54, 1), (55, 1)], 76⟩,
  -- 255 matrix[697] upper · Q9ProfileRows.midpoint_caps.2(7, 4, 5, 1, 0)
  ⟨[(4, 2), (5, 2), (7, 2), (20, 2), (21, 2), (23, 2), (36, 1), (37, 1), (39, 1), (52, 1), (53, 1), (55, 1)], 76⟩,
  -- 256 matrix[698] upper · Q9ProfileRows.midpoint_caps.2(7, 4, 6, 0, 1)
  ⟨[(4, 2), (6, 2), (7, 2), (20, 2), (22, 2), (23, 2), (36, 1), (38, 1), (39, 1), (52, 1), (54, 1), (55, 1)], 76⟩,
  -- 257 matrix[700] upper · Q9ProfileRows.midpoint_caps.2(7, 11, 15, 3, 2)
  ⟨[(7, 2), (11, 2), (15, 2), (23, 2), (27, 2), (31, 2), (39, 1), (43, 1), (47, 1), (55, 1), (59, 1), (63, 1)], 76⟩,
  -- 258 matrix[702] upper · Q9ProfileRows.midpoint_caps.2(7, 13, 15, 3, 1)
  ⟨[(7, 2), (13, 2), (15, 2), (23, 2), (29, 2), (31, 2), (39, 1), (45, 1), (47, 1), (55, 1), (61, 1), (63, 1)], 76⟩,
  -- 259 matrix[789] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 7, 0)
  ⟨[(7, 1), (54, 1)], 16⟩,
  -- 260 matrix[792] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 7, 1)
  ⟨[(7, 1), (53, 1)], 16⟩,
  -- 261 matrix[795] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 7, 2)
  ⟨[(7, 1), (51, 1)], 16⟩,
  -- 262 matrix[798] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 7, 3)
  ⟨[(7, 1), (63, 1)], 16⟩,
  -- 263 matrix[895] upper · Q9ProfileRows.mixed_free_selector(false, 3)
  ⟨[(3, -3), (67, 1), (235, 3)], 0⟩,
  -- 264 matrix[896] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 3)
  ⟨[(51, 1), (226, -9), (227, -9), (228, -9), (229, -9), (230, -9), (231, -8), (232, -8), (233, -7), (234, -3), (235, -3)], 0⟩,
  -- 265 matrix[899] upper · Q9ProfileRows.mixed_free_selector(false, 5)
  ⟨[(5, -3), (69, 1), (245, 3)], 0⟩,
  -- 266 matrix[900] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 5)
  ⟨[(53, 1), (236, -9), (237, -9), (238, -9), (239, -9), (240, -9), (241, -8), (242, -8), (243, -7), (244, -3), (245, -3)], 0⟩,
  -- 267 matrix[904] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 6)
  ⟨[(54, 1), (246, -9), (247, -9), (248, -9), (249, -9), (250, -9), (251, -8), (252, -8), (253, -7), (254, -3), (255, -3)], 0⟩,
  -- 268 matrix[908] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 8)
  ⟨[(56, 1), (256, -9), (257, -9), (258, -9), (259, -9), (260, -9), (261, -8), (262, -8), (263, -7), (264, -3), (265, -3)], 0⟩,
  -- 269 matrix[912] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 10)
  ⟨[(58, 1), (266, -9), (267, -9), (268, -9), (269, -9), (270, -9), (271, -8), (272, -8), (273, -7), (274, -3), (275, -3)], 0⟩,
  -- 270 matrix[916] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 12)
  ⟨[(60, 1), (276, -9), (277, -9), (278, -9), (279, -9), (280, -9), (281, -8), (282, -8), (283, -7), (284, -3), (285, -3)], 0⟩,
  -- 271 matrix[920] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 14)
  ⟨[(62, 1), (286, -9), (287, -9), (288, -9), (289, -9), (290, -9), (291, -8), (292, -8), (293, -7), (294, -3), (295, -3)], 0⟩,
  -- 272 matrix[922] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 14)
  ⟨[(46, 2), (78, -1), (295, 32)], 32⟩,
  -- 273 matrix[924] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 15)
  ⟨[(63, 1), (296, -9), (297, -9), (298, -9), (299, -9), (300, -9), (301, -8), (302, -8), (303, -7), (304, -3), (305, -3)], 0⟩,
  -- 274 matrix[928] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.2(false, 7, 0)
  ⟨[(7, 2), (39, 1), (55, 2)], 29⟩,
  -- 275 matrix[929] upper · Q9ProfileRows.edge_overlap(true, 0, 0)
  ⟨[(16, 1), (49, 1), (160, -1)], 16⟩,
  -- 276 matrix[983] upper · Q9ProfileRows.edge_overlap(true, 4, 2)
  ⟨[(20, 1), (48, 1), (178, -1)], 16⟩,
  -- 277 matrix[1046] upper · Q9ProfileRows.edge_overlap(true, 9, 3)
  ⟨[(25, 1), (49, 1), (199, -1)], 16⟩,
  -- 278 matrix[1091] upper · Q9ProfileRows.edge_overlap(true, 13, 2)
  ⟨[(29, 1), (57, 1), (214, -1)], 16⟩,
  -- 279 matrix[1121] upper · Q9ProfileRows.mixed_free_selector(true, 3)
  ⟨[(19, -3), (83, 1), (230, 3)], 0⟩,
  -- 280 matrix[1125] upper · Q9ProfileRows.mixed_free_selector(true, 5)
  ⟨[(21, -3), (85, 1), (240, 3)], 0⟩,
  -- 281 matrix[1133] upper · Q9ProfileRows.mixed_free_selector(true, 8)
  ⟨[(24, -3), (88, 1), (260, 3)], 0⟩,
  -- 282 matrix[1136] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 8)
  ⟨[(56, 2), (88, -1), (260, 32)], 32⟩,
  -- 283 matrix[1140] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 10)
  ⟨[(58, 2), (90, -1), (270, 32)], 32⟩,
  -- 284 matrix[1141] upper · Q9ProfileRows.mixed_free_selector(true, 12)
  ⟨[(28, -3), (92, 1), (280, 3)], 0⟩,
  -- 285 matrix[1144] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 12)
  ⟨[(60, 2), (92, -1), (280, 32)], 32⟩,
  -- 286 matrix[1145] upper · Q9ProfileRows.mixed_free_selector(true, 14)
  ⟨[(30, -3), (94, 1), (290, 3)], 0⟩,
  -- 287 matrix[1154] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.1(true, 0, 3)
  ⟨[(16, 5), (80, 1)], 74⟩,
  -- 288 matrix[1164] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.1(true, 9, 0)
  ⟨[(25, 5), (89, 1)], 74⟩,
  -- 289 root lower column 32 · Q9ProfileRows.eval_nonneg for .opposite false 0
  ⟨[(32, -1)], 0⟩,
  -- 290 root lower column 33 · Q9ProfileRows.eval_nonneg for .opposite false 1
  ⟨[(33, -1)], 0⟩,
  -- 291 root lower column 34 · Q9ProfileRows.eval_nonneg for .opposite false 2
  ⟨[(34, -1)], 0⟩,
  -- 292 root lower column 36 · Q9ProfileRows.eval_nonneg for .opposite false 4
  ⟨[(36, -1)], 0⟩,
  -- 293 root lower column 41 · Q9ProfileRows.eval_nonneg for .opposite false 9
  ⟨[(41, -1)], 0⟩,
  -- 294 root lower column 43 · Q9ProfileRows.eval_nonneg for .opposite false 11
  ⟨[(43, -1)], 0⟩,
  -- 295 root lower column 45 · Q9ProfileRows.eval_nonneg for .opposite false 13
  ⟨[(45, -1)], 0⟩,
  -- 296 root lower column 55 · Q9ProfileRows.eval_nonneg for .opposite true 7
  ⟨[(55, -1)], 0⟩,
  -- 297 root lower column 65 · Q9ProfileRows.eval_nonneg for .free false 1
  ⟨[(65, -1)], 0⟩,
  -- 298 root lower column 66 · Q9ProfileRows.eval_nonneg for .free false 2
  ⟨[(66, -1)], 0⟩,
  -- 299 root lower column 68 · Q9ProfileRows.eval_nonneg for .free false 4
  ⟨[(68, -1)], 0⟩,
  -- 300 root lower column 73 · Q9ProfileRows.eval_nonneg for .free false 9
  ⟨[(73, -1)], 0⟩,
  -- 301 root lower column 75 · Q9ProfileRows.eval_nonneg for .free false 11
  ⟨[(75, -1)], 0⟩,
  -- 302 root lower column 77 · Q9ProfileRows.eval_nonneg for .free false 13
  ⟨[(77, -1)], 0⟩,
  -- 303 root lower column 105 · Q9ProfileRows.eval_nonneg for .edge false 2 1
  ⟨[(105, -1)], 0⟩,
  -- 304 root lower column 106 · Q9ProfileRows.eval_nonneg for .edge false 2 2
  ⟨[(106, -1)], 0⟩,
  -- 305 root lower column 108 · Q9ProfileRows.eval_nonneg for .edge false 3 0
  ⟨[(108, -1)], 0⟩,
  -- 306 root lower column 109 · Q9ProfileRows.eval_nonneg for .edge false 3 1
  ⟨[(109, -1)], 0⟩,
  -- 307 root lower column 111 · Q9ProfileRows.eval_nonneg for .edge false 3 3
  ⟨[(111, -1)], 0⟩,
  -- 308 root lower column 112 · Q9ProfileRows.eval_nonneg for .edge false 4 0
  ⟨[(112, -1)], 0⟩,
  -- 309 root lower column 116 · Q9ProfileRows.eval_nonneg for .edge false 5 0
  ⟨[(116, -1)], 0⟩,
  -- 310 root lower column 118 · Q9ProfileRows.eval_nonneg for .edge false 5 2
  ⟨[(118, -1)], 0⟩,
  -- 311 root lower column 119 · Q9ProfileRows.eval_nonneg for .edge false 5 3
  ⟨[(119, -1)], 0⟩,
  -- 312 root lower column 120 · Q9ProfileRows.eval_nonneg for .edge false 6 0
  ⟨[(120, -1)], 0⟩,
  -- 313 root lower column 121 · Q9ProfileRows.eval_nonneg for .edge false 6 1
  ⟨[(121, -1)], 0⟩,
  -- 314 root lower column 128 · Q9ProfileRows.eval_nonneg for .edge false 8 0
  ⟨[(128, -1)], 0⟩,
  -- 315 root lower column 131 · Q9ProfileRows.eval_nonneg for .edge false 8 3
  ⟨[(131, -1)], 0⟩,
  -- 316 root lower column 141 · Q9ProfileRows.eval_nonneg for .edge false 11 1
  ⟨[(141, -1)], 0⟩,
  -- 317 root lower column 144 · Q9ProfileRows.eval_nonneg for .edge false 12 0
  ⟨[(144, -1)], 0⟩,
  -- 318 root lower column 145 · Q9ProfileRows.eval_nonneg for .edge false 12 1
  ⟨[(145, -1)], 0⟩,
  -- 319 root lower column 146 · Q9ProfileRows.eval_nonneg for .edge false 12 2
  ⟨[(146, -1)], 0⟩,
  -- 320 root lower column 147 · Q9ProfileRows.eval_nonneg for .edge false 12 3
  ⟨[(147, -1)], 0⟩,
  -- 321 root lower column 151 · Q9ProfileRows.eval_nonneg for .edge false 13 3
  ⟨[(151, -1)], 0⟩,
  -- 322 root lower column 157 · Q9ProfileRows.eval_nonneg for .edge false 15 1
  ⟨[(157, -1)], 0⟩,
  -- 323 root lower column 159 · Q9ProfileRows.eval_nonneg for .edge false 15 3
  ⟨[(159, -1)], 0⟩,
  -- 324 root lower column 164 · Q9ProfileRows.eval_nonneg for .edge true 1 0
  ⟨[(164, -1)], 0⟩,
  -- 325 root lower column 167 · Q9ProfileRows.eval_nonneg for .edge true 1 3
  ⟨[(167, -1)], 0⟩,
  -- 326 root lower column 169 · Q9ProfileRows.eval_nonneg for .edge true 2 1
  ⟨[(169, -1)], 0⟩,
  -- 327 root lower column 172 · Q9ProfileRows.eval_nonneg for .edge true 3 0
  ⟨[(172, -1)], 0⟩,
  -- 328 root lower column 173 · Q9ProfileRows.eval_nonneg for .edge true 3 1
  ⟨[(173, -1)], 0⟩,
  -- 329 root lower column 175 · Q9ProfileRows.eval_nonneg for .edge true 3 3
  ⟨[(175, -1)], 0⟩,
  -- 330 root lower column 178 · Q9ProfileRows.eval_nonneg for .edge true 4 2
  ⟨[(178, -1)], 0⟩,
  -- 331 root lower column 180 · Q9ProfileRows.eval_nonneg for .edge true 5 0
  ⟨[(180, -1)], 0⟩,
  -- 332 root lower column 181 · Q9ProfileRows.eval_nonneg for .edge true 5 1
  ⟨[(181, -1)], 0⟩,
  -- 333 root lower column 182 · Q9ProfileRows.eval_nonneg for .edge true 5 2
  ⟨[(182, -1)], 0⟩,
  -- 334 root lower column 183 · Q9ProfileRows.eval_nonneg for .edge true 5 3
  ⟨[(183, -1)], 0⟩,
  -- 335 root lower column 184 · Q9ProfileRows.eval_nonneg for .edge true 6 0
  ⟨[(184, -1)], 0⟩,
  -- 336 root lower column 185 · Q9ProfileRows.eval_nonneg for .edge true 6 1
  ⟨[(185, -1)], 0⟩,
  -- 337 root lower column 186 · Q9ProfileRows.eval_nonneg for .edge true 6 2
  ⟨[(186, -1)], 0⟩,
  -- 338 root lower column 187 · Q9ProfileRows.eval_nonneg for .edge true 6 3
  ⟨[(187, -1)], 0⟩,
  -- 339 root lower column 188 · Q9ProfileRows.eval_nonneg for .edge true 7 0
  ⟨[(188, -1)], 0⟩,
  -- 340 root lower column 189 · Q9ProfileRows.eval_nonneg for .edge true 7 1
  ⟨[(189, -1)], 0⟩,
  -- 341 root lower column 190 · Q9ProfileRows.eval_nonneg for .edge true 7 2
  ⟨[(190, -1)], 0⟩,
  -- 342 root lower column 191 · Q9ProfileRows.eval_nonneg for .edge true 7 3
  ⟨[(191, -1)], 0⟩,
  -- 343 root lower column 192 · Q9ProfileRows.eval_nonneg for .edge true 8 0
  ⟨[(192, -1)], 0⟩,
  -- 344 root lower column 195 · Q9ProfileRows.eval_nonneg for .edge true 8 3
  ⟨[(195, -1)], 0⟩,
  -- 345 root lower column 200 · Q9ProfileRows.eval_nonneg for .edge true 10 0
  ⟨[(200, -1)], 0⟩,
  -- 346 root lower column 201 · Q9ProfileRows.eval_nonneg for .edge true 10 1
  ⟨[(201, -1)], 0⟩,
  -- 347 root lower column 203 · Q9ProfileRows.eval_nonneg for .edge true 10 3
  ⟨[(203, -1)], 0⟩,
  -- 348 root lower column 205 · Q9ProfileRows.eval_nonneg for .edge true 11 1
  ⟨[(205, -1)], 0⟩,
  -- 349 root lower column 208 · Q9ProfileRows.eval_nonneg for .edge true 12 0
  ⟨[(208, -1)], 0⟩,
  -- 350 root lower column 210 · Q9ProfileRows.eval_nonneg for .edge true 12 2
  ⟨[(210, -1)], 0⟩,
  -- 351 root lower column 211 · Q9ProfileRows.eval_nonneg for .edge true 12 3
  ⟨[(211, -1)], 0⟩,
  -- 352 root lower column 214 · Q9ProfileRows.eval_nonneg for .edge true 13 2
  ⟨[(214, -1)], 0⟩,
  -- 353 root lower column 216 · Q9ProfileRows.eval_nonneg for .edge true 14 0
  ⟨[(216, -1)], 0⟩,
  -- 354 root lower column 217 · Q9ProfileRows.eval_nonneg for .edge true 14 1
  ⟨[(217, -1)], 0⟩,
  -- 355 root lower column 218 · Q9ProfileRows.eval_nonneg for .edge true 14 2
  ⟨[(218, -1)], 0⟩,
  -- 356 root lower column 219 · Q9ProfileRows.eval_nonneg for .edge true 14 3
  ⟨[(219, -1)], 0⟩,
  -- 357 root lower column 220 · Q9ProfileRows.eval_nonneg for .edge true 15 0
  ⟨[(220, -1)], 0⟩,
  -- 358 root lower column 221 · Q9ProfileRows.eval_nonneg for .edge true 15 1
  ⟨[(221, -1)], 0⟩,
  -- 359 root lower column 222 · Q9ProfileRows.eval_nonneg for .edge true 15 2
  ⟨[(222, -1)], 0⟩,
  -- 360 root lower column 223 · Q9ProfileRows.eval_nonneg for .edge true 15 3
  ⟨[(223, -1)], 0⟩,
  -- 361 root lower column 224 · Q9ProfileRows.direction_lower for .direction false
  ⟨[(224, -1)], -11⟩,
  -- 362 root lower column 226 · Q9ProfileRows.eval_nonneg for .mix 3 1 1
  ⟨[(226, -1)], 0⟩,
  -- 363 root lower column 227 · Q9ProfileRows.eval_nonneg for .mix 3 1 2
  ⟨[(227, -1)], 0⟩,
  -- 364 root lower column 228 · Q9ProfileRows.eval_nonneg for .mix 3 1 3
  ⟨[(228, -1)], 0⟩,
  -- 365 root lower column 229 · Q9ProfileRows.eval_nonneg for .mix 3 1 4
  ⟨[(229, -1)], 0⟩,
  -- 366 root lower column 231 · Q9ProfileRows.eval_nonneg for .mix 3 2 1
  ⟨[(231, -1)], 0⟩,
  -- 367 root lower column 232 · Q9ProfileRows.eval_nonneg for .mix 3 2 2
  ⟨[(232, -1)], 0⟩,
  -- 368 root lower column 233 · Q9ProfileRows.eval_nonneg for .mix 3 3 1
  ⟨[(233, -1)], 0⟩,
  -- 369 root lower column 234 · Q9ProfileRows.eval_nonneg for .mix 3 4 1
  ⟨[(234, -1)], 0⟩,
  -- 370 root lower column 236 · Q9ProfileRows.eval_nonneg for .mix 5 1 1
  ⟨[(236, -1)], 0⟩,
  -- 371 root lower column 237 · Q9ProfileRows.eval_nonneg for .mix 5 1 2
  ⟨[(237, -1)], 0⟩,
  -- 372 root lower column 238 · Q9ProfileRows.eval_nonneg for .mix 5 1 3
  ⟨[(238, -1)], 0⟩,
  -- 373 root lower column 239 · Q9ProfileRows.eval_nonneg for .mix 5 1 4
  ⟨[(239, -1)], 0⟩,
  -- 374 root lower column 241 · Q9ProfileRows.eval_nonneg for .mix 5 2 1
  ⟨[(241, -1)], 0⟩,
  -- 375 root lower column 242 · Q9ProfileRows.eval_nonneg for .mix 5 2 2
  ⟨[(242, -1)], 0⟩,
  -- 376 root lower column 243 · Q9ProfileRows.eval_nonneg for .mix 5 3 1
  ⟨[(243, -1)], 0⟩,
  -- 377 root lower column 244 · Q9ProfileRows.eval_nonneg for .mix 5 4 1
  ⟨[(244, -1)], 0⟩,
  -- 378 root lower column 246 · Q9ProfileRows.eval_nonneg for .mix 6 1 1
  ⟨[(246, -1)], 0⟩,
  -- 379 root lower column 247 · Q9ProfileRows.eval_nonneg for .mix 6 1 2
  ⟨[(247, -1)], 0⟩,
  -- 380 root lower column 248 · Q9ProfileRows.eval_nonneg for .mix 6 1 3
  ⟨[(248, -1)], 0⟩,
  -- 381 root lower column 249 · Q9ProfileRows.eval_nonneg for .mix 6 1 4
  ⟨[(249, -1)], 0⟩,
  -- 382 root lower column 251 · Q9ProfileRows.eval_nonneg for .mix 6 2 1
  ⟨[(251, -1)], 0⟩,
  -- 383 root lower column 252 · Q9ProfileRows.eval_nonneg for .mix 6 2 2
  ⟨[(252, -1)], 0⟩,
  -- 384 root lower column 253 · Q9ProfileRows.eval_nonneg for .mix 6 3 1
  ⟨[(253, -1)], 0⟩,
  -- 385 root lower column 254 · Q9ProfileRows.eval_nonneg for .mix 6 4 1
  ⟨[(254, -1)], 0⟩,
  -- 386 root lower column 256 · Q9ProfileRows.eval_nonneg for .mix 8 1 1
  ⟨[(256, -1)], 0⟩,
  -- 387 root lower column 257 · Q9ProfileRows.eval_nonneg for .mix 8 1 2
  ⟨[(257, -1)], 0⟩,
  -- 388 root lower column 258 · Q9ProfileRows.eval_nonneg for .mix 8 1 3
  ⟨[(258, -1)], 0⟩,
  -- 389 root lower column 259 · Q9ProfileRows.eval_nonneg for .mix 8 1 4
  ⟨[(259, -1)], 0⟩,
  -- 390 root lower column 261 · Q9ProfileRows.eval_nonneg for .mix 8 2 1
  ⟨[(261, -1)], 0⟩,
  -- 391 root lower column 262 · Q9ProfileRows.eval_nonneg for .mix 8 2 2
  ⟨[(262, -1)], 0⟩,
  -- 392 root lower column 263 · Q9ProfileRows.eval_nonneg for .mix 8 3 1
  ⟨[(263, -1)], 0⟩,
  -- 393 root lower column 264 · Q9ProfileRows.eval_nonneg for .mix 8 4 1
  ⟨[(264, -1)], 0⟩,
  -- 394 root lower column 265 · Q9ProfileRows.eval_nonneg for .mix 8 5 1
  ⟨[(265, -1)], 0⟩,
  -- 395 root lower column 266 · Q9ProfileRows.eval_nonneg for .mix 10 1 1
  ⟨[(266, -1)], 0⟩,
  -- 396 root lower column 267 · Q9ProfileRows.eval_nonneg for .mix 10 1 2
  ⟨[(267, -1)], 0⟩,
  -- 397 root lower column 268 · Q9ProfileRows.eval_nonneg for .mix 10 1 3
  ⟨[(268, -1)], 0⟩,
  -- 398 root lower column 269 · Q9ProfileRows.eval_nonneg for .mix 10 1 4
  ⟨[(269, -1)], 0⟩,
  -- 399 root lower column 271 · Q9ProfileRows.eval_nonneg for .mix 10 2 1
  ⟨[(271, -1)], 0⟩,
  -- 400 root lower column 272 · Q9ProfileRows.eval_nonneg for .mix 10 2 2
  ⟨[(272, -1)], 0⟩,
  -- 401 root lower column 273 · Q9ProfileRows.eval_nonneg for .mix 10 3 1
  ⟨[(273, -1)], 0⟩,
  -- 402 root lower column 274 · Q9ProfileRows.eval_nonneg for .mix 10 4 1
  ⟨[(274, -1)], 0⟩,
  -- 403 root lower column 275 · Q9ProfileRows.eval_nonneg for .mix 10 5 1
  ⟨[(275, -1)], 0⟩,
  -- 404 root lower column 276 · Q9ProfileRows.eval_nonneg for .mix 12 1 1
  ⟨[(276, -1)], 0⟩,
  -- 405 root lower column 277 · Q9ProfileRows.eval_nonneg for .mix 12 1 2
  ⟨[(277, -1)], 0⟩,
  -- 406 root lower column 278 · Q9ProfileRows.eval_nonneg for .mix 12 1 3
  ⟨[(278, -1)], 0⟩,
  -- 407 root lower column 279 · Q9ProfileRows.eval_nonneg for .mix 12 1 4
  ⟨[(279, -1)], 0⟩,
  -- 408 root lower column 281 · Q9ProfileRows.eval_nonneg for .mix 12 2 1
  ⟨[(281, -1)], 0⟩,
  -- 409 root lower column 282 · Q9ProfileRows.eval_nonneg for .mix 12 2 2
  ⟨[(282, -1)], 0⟩,
  -- 410 root lower column 283 · Q9ProfileRows.eval_nonneg for .mix 12 3 1
  ⟨[(283, -1)], 0⟩,
  -- 411 root lower column 284 · Q9ProfileRows.eval_nonneg for .mix 12 4 1
  ⟨[(284, -1)], 0⟩,
  -- 412 root lower column 285 · Q9ProfileRows.eval_nonneg for .mix 12 5 1
  ⟨[(285, -1)], 0⟩,
  -- 413 root lower column 286 · Q9ProfileRows.eval_nonneg for .mix 14 1 1
  ⟨[(286, -1)], 0⟩,
  -- 414 root lower column 287 · Q9ProfileRows.eval_nonneg for .mix 14 1 2
  ⟨[(287, -1)], 0⟩,
  -- 415 root lower column 288 · Q9ProfileRows.eval_nonneg for .mix 14 1 3
  ⟨[(288, -1)], 0⟩,
  -- 416 root lower column 289 · Q9ProfileRows.eval_nonneg for .mix 14 1 4
  ⟨[(289, -1)], 0⟩,
  -- 417 root lower column 291 · Q9ProfileRows.eval_nonneg for .mix 14 2 1
  ⟨[(291, -1)], 0⟩,
  -- 418 root lower column 292 · Q9ProfileRows.eval_nonneg for .mix 14 2 2
  ⟨[(292, -1)], 0⟩,
  -- 419 root lower column 293 · Q9ProfileRows.eval_nonneg for .mix 14 3 1
  ⟨[(293, -1)], 0⟩,
  -- 420 root lower column 294 · Q9ProfileRows.eval_nonneg for .mix 14 4 1
  ⟨[(294, -1)], 0⟩,
  -- 421 root lower column 296 · Q9ProfileRows.eval_nonneg for .mix 15 1 1
  ⟨[(296, -1)], 0⟩,
  -- 422 root lower column 297 · Q9ProfileRows.eval_nonneg for .mix 15 1 2
  ⟨[(297, -1)], 0⟩,
  -- 423 root lower column 298 · Q9ProfileRows.eval_nonneg for .mix 15 1 3
  ⟨[(298, -1)], 0⟩,
  -- 424 root lower column 299 · Q9ProfileRows.eval_nonneg for .mix 15 1 4
  ⟨[(299, -1)], 0⟩,
  -- 425 root lower column 301 · Q9ProfileRows.eval_nonneg for .mix 15 2 1
  ⟨[(301, -1)], 0⟩,
  -- 426 root lower column 302 · Q9ProfileRows.eval_nonneg for .mix 15 2 2
  ⟨[(302, -1)], 0⟩,
  -- 427 root lower column 303 · Q9ProfileRows.eval_nonneg for .mix 15 3 1
  ⟨[(303, -1)], 0⟩,
  -- 428 root lower column 304 · Q9ProfileRows.eval_nonneg for .mix 15 4 1
  ⟨[(304, -1)], 0⟩,
  -- 429 root upper column 0 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 0
  ⟨[(0, 1)], 0⟩,
  -- 430 root upper column 1 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 1
  ⟨[(1, 1)], 0⟩,
  -- 431 root upper column 2 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 2
  ⟨[(2, 1)], 0⟩,
  -- 432 root upper column 4 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 4
  ⟨[(4, 1)], 0⟩,
  -- 433 root upper column 9 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 9
  ⟨[(9, 1)], 0⟩,
  -- 434 root upper column 11 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 11
  ⟨[(11, 1)], 0⟩,
  -- 435 root upper column 13 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 13
  ⟨[(13, 1)], 0⟩,
  -- 436 root upper column 23 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 7
  ⟨[(23, 1)], 0⟩,
  -- 437 root upper column 279 · Q9ProfileRows.mix_upper for .mix 12 1 4
  ⟨[(279, 1)], 1⟩
]

private def node7 : Refutation 314 :=
  (.combination [
    (0, 407828700), (1, 298228332), (3, 302921280), (4, 211658922), (6, 347320452), (7, 95394516),
    (8, 12232484), (9, 4131556), (10, 36533456), (12, 4131556), (13, 12232484), (15, 16364040),
    (17, 36533456), (19, 12232484), (20, 69261536), (23, 4131556), (24, 98528976), (25, 80262248),
    (26, 4131556), (28, 12232484), (29, 66127076), (30, 36533456), (32, 8263112), (34, 16364040),
    (35, 61995520), (36, 8263112), (37, 52897496), (38, 8263112), (42, 84393804), (43, 36533456),
    (45, 69261536), (46, 20169416), (49, 80262248), (54, 12232484), (57, 48765940), (59, 32728080),
    (61, 28596524), (62, 16364040), (63, 32728080), (64, 145392228), (65, 90592044), (66, 32728080),
    (67, 40665012), (70, 52897496), (73, 10753017), (74, 13711951), (76, 12232484), (78, 69261536),
    (80, 36533456), (82, 12232484), (83, 16364040), (85, 8100928), (87, 4131556), (89, 34233908),
    (90, 63297972), (91, 24464968), (94, 12232484), (95, 8263112), (96, 36533456), (98, 66127076),
    (99, 52897496), (100, 65129980), (105, 69261536), (106, 36533456), (108, 84393804), (109, 4131556),
    (110, 16364040), (111, 97531880), (114, 12232484), (117, 32728080), (119, 48765940), (121, 201861570),
    (122, 179734692), (123, 819514), (128, 4097570), (130, 4097570), (131, 3278056), (132, 3278056),
    (133, 4097570), (137, 3278056), (138, 4097570), (139, 27377082), (140, 2458542), (141, 3278056),
    (143, 27377082), (144, 819514), (147, 27377082), (148, 1639028), (151, 819514), (152, 27377082),
    (153, 29016110), (154, 28196596), (156, 29835624), (157, 29016110), (160, 3278056), (161, 4097570),
    (163, 4097570), (164, 3278056), (166, 2458542), (167, 3278056), (169, 27377082), (172, 3278056),
    (173, 4097570), (174, 27377082), (175, 1639028), (178, 819514), (179, 27377082), (181, 819514),
    (184, 27377082), (185, 28196596), (186, 29016110), (187, 29016110), (188, 28196596), (190, 1144788786),
    (191, 181373720), (193, 192027402), (194, 192027402), (195, 2536866636), (196, 496609560), (197, 194485944),
    (199, 177862060), (200, 2825974938), (201, 551409744), (202, 206778654), (204, 3097666920), (205, 339605816),
    (206, 285164636), (207, 126249964), (208, 137787482), (209, 3168452133), (210, 480068505), (211, 192027402),
    (213, 181373720), (215, 3197151414), (216, 381716544), (217, 221863026), (218, 82999848), (219, 192027402),
    (220, 3060618048), (221, 506012940), (222, 234155736), (223, 11248407), (224, 177862060), (225, 2645817504),
    (226, 359715120), (227, 291368442), (228, 46302396), (229, 3097666920), (230, 339605816), (231, 285164636),
    (232, 126249964), (247, 87105888), (248, 14517648), (256, 87105888), (257, 14517648), (262, 1872632),
    (264, 1872632), (266, 39423714), (267, 70921376), (269, 66127076), (270, 118647484), (271, 47860348),
    (272, 137852436), (273, 21776472), (274, 192027402), (275, 106569012), (276, 166027743), (277, 46383966),
    (279, 21776472), (280, 2953890), (282, 8195140), (284, 8195140), (292, 1639028), (293, 1639028),
    (294, 1639028), (295, 45314192), (296, 11007310), (297, 15138866), (298, 23341752), (299, 45314192),
    (300, 15138866), (301, 23341752), (303, 12232484), (304, 24464968), (305, 12232484), (307, 24464968),
    (308, 12232484), (315, 16037860), (316, 20169416), (317, 16037860), (320, 36533456), (321, 36533456),
    (323, 48765940), (326, 48765940), (333, 1639028), (334, 1639028), (335, 1639028), (337, 1639028),
    (339, 9834168), (340, 1639028), (342, 29016110), (343, 37211250), (345, 1639028), (346, 29016110),
    (347, 37211250), (348, 1639028), (351, 1639028), (352, 1639028), (353, 1639028), (355, 1639028),
    (356, 9834168), (357, 1639028), (360, 27377082), (361, 35572222), (364, 29016110), (365, 37211250),
    (367, 166990266), (368, 777943776), (369, 583457832), (370, 388971888), (371, 194485944), (372, 399981700),
    (373, 205495756), (374, 22019624), (376, 827114616), (377, 620335962), (378, 413557308), (379, 206778654),
    (380, 413557308), (381, 206778654), (384, 383158760), (385, 224244088), (386, 65329416), (387, 32664708),
    (388, 191579380), (389, 32664708), (392, 768109608), (393, 576082206), (394, 384054804), (395, 192027402),
    (396, 480068505), (397, 288041103), (398, 192027402), (399, 480068505), (401, 389453016), (402, 250589838),
    (403, 111726660), (404, 55863330), (405, 197305332), (406, 58442154), (407, 5157648), (408, 215716848),
    (410, 657473580), (411, 434566251), (412, 211658922), (414, 328736790), (415, 105829461), (417, 180594846),
    (419, 882742308), (420, 637676262), (421, 392610216), (422, 193846566), (423, 615713550), (424, 370647504),
    (425, 348684792), (426, 267110328), (427, 383158760), (428, 224244088), (429, 65329416), (430, 32664708),
    (431, 191579380), (432, 32664708), (435, 198510816), (436, 334084274), (437, 229683238), (438, 355901924),
    (439, 198510816), (440, 229683238), (441, 355901924), (442, 146090432)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node7_checked : check (⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 12⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(280, 1)], 0⟩ :: ⟨[(224, 1)], 13⟩ :: rows) node7 = true :=
  by decide +kernel

private def node8 : Refutation 314 :=
  (.combination [
    (0, 1276980), (1, 125448), (3, 110190), (4, 174510), (6, 96162), (7, 19986),
    (9, 2680), (11, 9762), (12, 2680), (13, 1082), (14, 1082), (15, 3762),
    (18, 14164), (23, 1598), (24, 14874), (25, 11742), (27, 1082), (28, 1082),
    (29, 18636), (31, 14164), (33, 9762), (35, 14874), (39, 3320), (41, 3320),
    (42, 1340), (44, 5360), (45, 5360), (49, 1980), (50, 6000), (51, 9762),
    (52, 6000), (53, 3320), (56, 3320), (58, 5360), (60, 5360), (63, 6000),
    (64, 1980), (65, 24636), (66, 6000), (68, 3762), (69, 3762), (71, 3762),
    (73, 19524), (75, 5360), (76, 1082), (77, 2680), (81, 14164), (83, 3762),
    (85, 3762), (86, 3762), (88, 5360), (91, 19524), (92, 5360), (93, 1082),
    (94, 1082), (97, 14164), (98, 18636), (99, 6000), (100, 6000), (102, 3320),
    (104, 3320), (105, 5360), (107, 3762), (108, 1340), (109, 6000), (110, 6000),
    (113, 3320), (116, 3320), (118, 5360), (120, 5360), (121, 109182), (122, 16026),
    (128, 12058), (130, 12058), (131, 12058), (132, 12058), (133, 12058), (137, 12058),
    (138, 12058), (140, 12058), (141, 12058), (160, 12058), (161, 12058), (163, 12058),
    (164, 12058), (166, 12058), (167, 12058), (172, 12058), (173, 12058), (190, 363566),
    (191, 31392), (192, 20808), (193, 52200), (194, 42207), (195, 701304), (196, 140784),
    (197, 73008), (199, 16026), (200, 792246), (201, 102102), (202, 109182), (203, 16026),
    (204, 509283), (205, 86136), (206, 89196), (207, 6033), (209, 939240), (210, 104400),
    (211, 73008), (212, 31272), (213, 31392), (214, 20808), (215, 939240), (216, 104400),
    (217, 73008), (218, 31272), (219, 42207), (220, 629796), (221, 114162), (222, 109182),
    (223, 1986), (224, 16026), (225, 804306), (226, 114162), (227, 109182), (228, 12706),
    (229, 509283), (230, 86136), (231, 89196), (232, 6033), (234, 77130), (235, 77130),
    (236, 25710), (240, 124848), (241, 20808), (243, 64890), (244, 10815), (246, 558936),
    (248, 93156), (252, 64890), (253, 10815), (255, 558936), (257, 93156), (260, 9993),
    (263, 9993), (267, 30480), (269, 5112), (270, 21720), (271, 1980), (274, 20928),
    (275, 20928), (276, 14040), (277, 3320), (295, 16650), (296, 14928), (297, 18248),
    (299, 16650), (300, 18248), (302, 3960), (306, 1598), (311, 8164), (312, 9762),
    (313, 8164), (318, 640), (322, 1598), (329, 640), (336, 24116), (339, 24116),
    (343, 24116), (347, 24116), (356, 24116), (358, 24116), (361, 24116), (365, 24116),
    (368, 292032), (369, 219024), (370, 146016), (371, 73008), (372, 172968), (373, 99960),
    (374, 53904), (376, 340572), (377, 247416), (378, 154260), (379, 77130), (380, 254496),
    (381, 161340), (382, 168420), (383, 98370), (384, 243456), (385, 160293), (386, 77130),
    (388, 163353), (389, 80190), (390, 83250), (391, 9180), (392, 104400), (393, 62664),
    (394, 20928), (395, 10464), (396, 52200), (397, 10464), (399, 41856), (401, 104400),
    (402, 62664), (403, 20928), (404, 10464), (405, 52200), (406, 10464), (408, 41856),
    (410, 250302), (411, 143106), (412, 35910), (414, 152166), (415, 44970), (416, 54030),
    (419, 360492), (420, 264016), (421, 167540), (422, 83770), (423, 262356), (424, 165880),
    (425, 164220), (426, 88750), (427, 243456), (428, 160293), (429, 77130), (431, 163353),
    (432, 80190), (433, 83250), (434, 9180), (435, 34072), (436, 70578), (437, 63523),
    (438, 96796), (439, 34072), (440, 63523), (441, 96796), (442, 69210), (443, 69300)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node8_checked : check (⟨[(245, -1)], -1⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 12⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(280, 1)], 0⟩ :: ⟨[(224, 1)], 13⟩ :: rows) node8 = true :=
  by decide +kernel

private def node6 : Refutation 314 :=
  .split 245 0 node7 node8

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node6_checked : check (⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 12⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(280, 1)], 0⟩ :: ⟨[(224, 1)], 13⟩ :: rows) node6 = true :=
  Bool.and_eq_true_iff.mpr ⟨node7_checked, node8_checked⟩

private def node9 : Refutation 314 :=
  (.combination [
    (0, 495600), (3, 5724), (5, 60524), (6, 24997), (8, 390), (9, 1431),
    (11, 390), (14, 390), (15, 1041), (19, 1686), (22, 390), (23, 1821),
    (24, 651), (25, 390), (27, 390), (28, 780), (29, 1431), (31, 390),
    (33, 780), (34, 390), (35, 780), (36, 2211), (37, 780), (41, 1041),
    (42, 1041), (44, 1821), (45, 651), (48, 651), (53, 390), (54, 390),
    (56, 1821), (58, 780), (60, 780), (61, 780), (62, 780), (63, 2862),
    (64, 1170), (65, 780), (66, 1296), (69, 1296), (71, 135), (72, 135),
    (77, 1686), (78, 1041), (82, 390), (89, 2727), (92, 390), (93, 390),
    (94, 780), (95, 1821), (97, 1170), (98, 1431), (99, 1431), (104, 1821),
    (105, 1041), (107, 1041), (110, 2862), (113, 390), (114, 390), (116, 780),
    (118, 1821), (120, 56624), (121, 26947), (122, 650), (125, 1906), (126, 650),
    (129, 1906), (130, 2556), (131, 1256), (132, 1906), (135, 650), (141, 650),
    (142, 780), (144, 1906), (145, 2556), (148, 1256), (149, 1906), (152, 650),
    (155, 780), (156, 130), (157, 520), (159, 1256), (160, 1906), (162, 1906),
    (163, 2556), (164, 1300), (167, 650), (170, 650), (175, 1256), (176, 1906),
    (181, 1906), (182, 2556), (184, 1300), (185, 650), (186, 650), (189, 252707),
    (190, 18324), (191, 16291), (192, 32665), (193, 26947), (194, 585387), (195, 61694),
    (196, 60524), (197, 24997), (198, 22529), (199, 335346), (200, 38305), (201, 28684),
    (202, 12044), (203, 595527), (204, 60134), (205, 58574), (206, 26947), (208, 616791),
    (209, 64682), (210, 53342), (211, 23836), (212, 18324), (213, 16291), (214, 588117),
    (215, 60524), (216, 60524), (217, 24997), (218, 26947), (219, 617358), (220, 64817),
    (221, 52856), (222, 23566), (223, 19364), (224, 588117), (225, 60524), (226, 60524),
    (227, 24997), (228, 275256), (229, 29632), (230, 28072), (231, 11696), (238, 121146),
    (240, 20191), (241, 189762), (243, 31627), (245, 8334), (246, 6240), (247, 2429),
    (250, 189762), (252, 31627), (255, 6240), (256, 1040), (257, 1776), (260, 12086),
    (263, 15251), (265, 1734), (268, 1170), (271, 5025), (273, 8505), (275, 9099),
    (284, 1300), (286, 162), (287, 162), (294, 7797), (295, 4677), (297, 7797),
    (298, 7407), (300, 7797), (303, 390), (309, 390), (314, 261), (315, 651),
    (316, 261), (319, 906), (320, 906), (322, 1041), (324, 135), (325, 1041),
    (329, 1300), (330, 1300), (331, 5112), (333, 3812), (336, 1300), (337, 520),
    (339, 1300), (340, 520), (341, 5112), (344, 780), (345, 4592), (347, 780),
    (348, 1300), (349, 1300), (350, 1300), (351, 5112), (352, 1300), (353, 5112),
    (354, 1300), (356, 1300), (358, 1300), (359, 5112), (361, 1300), (363, 5112),
    (365, 520), (366, 6067), (367, 88214), (368, 52687), (369, 17160), (370, 6630),
    (371, 51517), (372, 15990), (373, 14820), (374, 3120), (375, 42472), (376, 25832),
    (377, 9192), (378, 4596), (379, 21236), (380, 4596), (382, 5883), (383, 72614),
    (384, 40987), (385, 9360), (386, 4680), (387, 39427), (388, 7800), (389, 6240),
    (391, 64682), (392, 35176), (393, 5670), (395, 32341), (396, 2835), (398, 17010),
    (400, 92114), (401, 56587), (402, 21060), (403, 10530), (404, 56587), (405, 21060),
    (406, 21060), (407, 10530), (409, 64304), (410, 35014), (411, 5724), (413, 32152),
    (414, 2862), (416, 18711), (417, 1026), (418, 92114), (419, 56587), (420, 21060),
    (421, 10530), (422, 56587), (423, 21060), (424, 21060), (425, 10530), (426, 42112),
    (427, 25736), (428, 9360), (429, 4680), (430, 24176), (431, 7800), (432, 6240),
    (434, 12345), (435, 30331), (436, 34747), (437, 17726), (438, 12345), (439, 34357),
    (440, 14561), (441, 4810)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node9_checked : check (⟨[(235, -1)], -1⟩ :: ⟨[(224, 1)], 12⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(280, 1)], 0⟩ :: ⟨[(224, 1)], 13⟩ :: rows) node9 = true :=
  by decide +kernel

private def node5 : Refutation 314 :=
  .split 235 0 node6 node9

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node5_checked : check (⟨[(224, 1)], 12⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(280, 1)], 0⟩ :: ⟨[(224, 1)], 13⟩ :: rows) node5 = true :=
  Bool.and_eq_true_iff.mpr ⟨node6_checked, node9_checked⟩

private def node10 : Refutation 314 :=
  (.combination [
    (0, 6304056), (1, 11331903), (2, 9061887), (4, 11723289), (5, 621879), (7, 75003),
    (9, 35469), (10, 75003), (11, 35469), (12, 35469), (15, 35469), (17, 70938),
    (18, 185475), (19, 48666), (20, 110472), (21, 88200), (22, 86078), (24, 88200),
    (27, 112415), (29, 70938), (30, 150006), (32, 1196865), (33, 37412), (34, 1271868),
    (35, 1086393), (36, 1271868), (41, 35469), (43, 185475), (45, 1232334), (46, 84135),
    (48, 1307337), (49, 1157331), (50, 1307337), (51, 35469), (54, 35469), (57, 79068),
    (59, 1232334), (60, 1232334), (61, 1342806), (62, 1148199), (63, 1305215), (64, 1342806),
    (65, 75003), (68, 75003), (72, 70938), (74, 35469), (75, 35469), (76, 185475),
    (78, 35469), (80, 70938), (82, 75003), (85, 75003), (93, 150006), (95, 70938),
    (96, 112415), (97, 110472), (98, 110472), (103, 185475), (104, 35469), (107, 110472),
    (108, 39534), (111, 35469), (114, 35469), (115, 79068), (119, 5760033), (120, 3906330),
    (121, 342867), (122, 69684), (123, 342867), (127, 69684), (129, 342867), (130, 412551),
    (131, 755418), (132, 825102), (133, 825102), (136, 342867), (138, 412551), (140, 69684),
    (141, 825102), (142, 342867), (147, 69684), (149, 412551), (150, 825102), (151, 342867),
    (154, 755418), (155, 412551), (157, 412551), (160, 69684), (162, 342867), (163, 412551),
    (166, 69684), (171, 342867), (173, 755418), (176, 412551), (179, 342867), (183, 755418),
    (184, 412551), (185, 342867), (188, 30916923), (189, 4934931), (191, 4522380), (192, 4934931),
    (193, 85050069), (194, 11835525), (195, 6997686), (196, 1814858), (197, 2057202), (198, 41739336),
    (199, 7772628), (200, 4328031), (201, 173355), (202, 81008904), (203, 11908764), (204, 6788634),
    (205, 1858278), (206, 611475), (207, 80212230), (208, 11948298), (209, 6997686), (210, 396870),
    (211, 4934931), (213, 80212230), (214, 11948298), (215, 6997686), (216, 396870), (217, 4934931),
    (218, 67142346), (219, 12054705), (220, 8026287), (221, 361401), (222, 2048052), (223, 76204233),
    (224, 12054705), (225, 8026287), (226, 361401), (227, 41985066), (228, 8192208), (229, 3072078),
    (240, 1878699), (241, 3071913), (242, 825102), (244, 1078761), (245, 5120295), (246, 1033176),
    (250, 4950612), (251, 825102), (253, 2902560), (254, 3241596), (255, 1024026), (259, 1849128),
    (262, 1858278), (267, 1234277), (268, 2707522), (269, 1148199), (270, 1471296), (271, 2048052),
    (272, 3300408), (273, 3300408), (274, 2307276), (275, 2307276), (276, 70938), (277, 2048052),
    (279, 825102), (281, 825102), (283, 825102), (284, 825102), (293, 4118445), (294, 1325361),
    (295, 3005715), (296, 1906176), (297, 4118445), (298, 3005715), (299, 1906176), (301, 61806),
    (307, 35469), (312, 9132), (316, 1192800), (317, 35469), (318, 35469), (319, 35469),
    (320, 35469), (321, 35469), (322, 70938), (324, 35469), (325, 9132), (326, 35469),
    (327, 1192800), (334, 685734), (337, 685734), (341, 685734), (343, 825102), (345, 685734),
    (346, 825102), (347, 825102), (348, 825102), (349, 825102), (351, 825102), (353, 825102),
    (354, 685734), (355, 825102), (356, 685734), (357, 825102), (359, 685734), (360, 825102),
    (363, 685734), (366, 14626290), (367, 9443462), (368, 4260634), (369, 892664), (370, 7313145),
    (371, 2130317), (373, 2624279), (374, 13796688), (375, 9642012), (376, 5487336), (377, 1506015),
    (378, 7668711), (379, 3514035), (380, 1540734), (382, 16004868), (383, 11074512), (384, 6144156),
    (385, 3072078), (386, 8002434), (387, 3072078), (390, 25609524), (391, 19008708), (392, 12407892),
    (393, 6203946), (394, 17358504), (395, 10757688), (396, 9107484), (397, 11154558), (399, 25609524),
    (400, 19008708), (401, 12407892), (402, 6203946), (403, 17358504), (404, 10757688), (405, 9107484),
    (406, 11154558), (408, 20874855), (409, 13209969), (410, 5545083), (412, 11488827), (413, 3823941),
    (414, 2102799), (417, 29936742), (418, 22271856), (419, 14606970), (420, 7303485), (421, 20550714),
    (422, 12885828), (423, 11164686), (424, 9061887), (425, 12288312), (426, 9216234), (427, 6144156),
    (428, 3072078), (429, 6144156), (430, 3072078), (433, 6867426), (434, 7140989), (435, 7121717),
    (436, 6188775), (437, 6867426), (438, 7121717), (439, 6179625), (441, 1758402)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node10_checked : check (⟨[(224, -1)], -13⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(280, 1)], 0⟩ :: ⟨[(224, 1)], 13⟩ :: rows) node10 = true :=
  by decide +kernel

private def node4 : Refutation 314 :=
  .split 224 12 node5 node10

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node4_checked : check (⟨[(285, 1)], 0⟩ :: ⟨[(280, 1)], 0⟩ :: ⟨[(224, 1)], 13⟩ :: rows) node4 = true :=
  Bool.and_eq_true_iff.mpr ⟨node5_checked, node10_checked⟩

private def node11 : Refutation 314 :=
  (.combination [
    (0, 2125582146), (1, 263856474), (3, 269655246), (4, 52661502), (6, 17553834), (8, 25576416),
    (9, 17553834), (12, 17553834), (15, 25576416), (17, 9531252), (20, 17553834), (21, 8022582),
    (22, 18033714), (26, 25576416), (28, 25576416), (29, 9531252), (30, 8022582), (32, 8022582),
    (33, 9531252), (35, 9531252), (39, 10011132), (41, 25576416), (42, 35107668), (44, 17553834),
    (45, 7542702), (47, 35107668), (48, 43130250), (49, 35107668), (55, 25576416), (56, 23640606),
    (57, 11467062), (58, 17553834), (59, 17553834), (60, 35107668), (61, 10011132), (62, 51152832),
    (63, 35107668), (65, 8022582), (66, 8022582), (68, 8022582), (70, 51152832), (72, 25576416),
    (74, 17553834), (75, 9531252), (78, 25576416), (80, 17553834), (82, 8022582), (83, 8022582),
    (85, 25576416), (88, 51152832), (89, 25576416), (92, 9531252), (94, 25576416), (95, 25576416),
    (96, 17553834), (97, 17553834), (102, 35107668), (104, 8022582), (105, 10011132), (106, 17553834),
    (107, 17553834), (114, 737109), (115, 34370559), (117, 25576416), (118, 262491228), (119, 87769170),
    (125, 23146866), (127, 23146866), (128, 23146866), (129, 23146866), (130, 23146866), (134, 23146866),
    (135, 23146866), (137, 23146866), (138, 23146866), (152, 1365246), (157, 23146866), (158, 23146866),
    (160, 23146866), (161, 23146866), (163, 21781620), (164, 23146866), (169, 23146866), (170, 23146866),
    (176, 1365246), (183, 1365246), (186, 1365246), (187, 1027634328), (188, 121368906), (189, 35840862),
    (190, 121368906), (191, 140995158), (192, 2580729606), (193, 293722992), (194, 193050630), (195, 79746588),
    (196, 87769170), (197, 1482642090), (198, 175345416), (199, 190809504), (200, 49459878), (201, 2061993942),
    (202, 260866632), (203, 231427254), (204, 71554560), (205, 21783924), (206, 2630766418), (207, 296740332),
    (208, 196691286), (209, 76729248), (210, 121368906), (211, 35840862), (212, 2629097784), (213, 296740332),
    (214, 197146368), (215, 76729248), (216, 125726160), (217, 2167665174), (218, 322316748), (219, 263856474),
    (221, 87769170), (222, 2404216728), (223, 322316748), (224, 266586966), (225, 45837621), (226, 1718441487),
    (227, 207425139), (228, 200889258), (229, 56285562), (230, 91889748), (233, 15314958), (240, 117757512),
    (241, 19626252), (242, 1048332348), (245, 174722058), (249, 26143524), (250, 4357254), (251, 1048332348),
    (254, 174722058), (256, 35840862), (257, 16214610), (260, 31483608), (263, 2468430), (264, 10348272),
    (267, 67114908), (268, 10011132), (271, 78053416), (272, 77750028), (273, 87769170), (274, 37835811),
    (284, 1213552), (285, 1213552), (286, 1365246), (289, 1365246), (292, 35841600), (293, 26310348),
    (294, 43864182), (296, 35841600), (297, 43864182), (299, 17553834), (303, 17553834), (309, 8022582),
    (319, 17553834), (333, 46293732), (336, 46293732), (340, 46293732), (344, 46293732), (348, 1365246),
    (349, 1365246), (350, 1365246), (353, 46293732), (355, 46293732), (358, 46293732), (362, 46293732),
    (365, 293722992), (366, 180418950), (367, 67114908), (368, 33557454), (369, 146861496), (370, 33557454),
    (372, 134229816), (373, 374589000), (374, 233239374), (375, 91889748), (377, 248703462), (378, 107353836),
    (379, 122817924), (380, 46392264), (381, 496381656), (382, 336508962), (383, 176636268), (384, 88318134),
    (385, 307069584), (386, 147196890), (387, 117757512), (389, 283915336), (390, 163953298), (391, 43991260),
    (392, 758470), (393, 141957668), (394, 21995630), (396, 168931828), (397, 25649992), (398, 284522112),
    (399, 164104992), (400, 43687872), (402, 142261056), (403, 21843936), (405, 167718276), (406, 24436440),
    (407, 791569422), (408, 527712948), (409, 263856474), (411, 557021844), (412, 293165370), (413, 322474266),
    (414, 351234198), (416, 787226400), (417, 566477055), (418, 345727710), (419, 170815986), (420, 548583084),
    (421, 327833739), (422, 309939768), (423, 230641506), (424, 465843660), (425, 321239964), (426, 176636268),
    (427, 88318134), (428, 314704083), (429, 170100387), (430, 163564506), (431, 68710491), (432, 111712284),
    (433, 102660912), (434, 156914952), (435, 227004876), (436, 111712284), (437, 141645954), (438, 227004876),
    (439, 73629144)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node11_checked : check (⟨[(285, -1)], -1⟩ :: ⟨[(280, 1)], 0⟩ :: ⟨[(224, 1)], 13⟩ :: rows) node11 = true :=
  by decide +kernel

private def node3 : Refutation 314 :=
  .split 285 0 node4 node11

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node3_checked : check (⟨[(280, 1)], 0⟩ :: ⟨[(224, 1)], 13⟩ :: rows) node3 = true :=
  Bool.and_eq_true_iff.mpr ⟨node4_checked, node11_checked⟩

private def node12 : Refutation 314 :=
  (.combination [
    (0, 4544838), (2, 448788), (3, 151056), (4, 7062), (5, 20930), (7, 35193),
    (8, 20930), (9, 12246), (10, 5184), (11, 33176), (15, 47439), (16, 55984),
    (19, 15746), (20, 68861), (21, 90471), (22, 15746), (24, 12246), (25, 89791),
    (27, 35193), (28, 36676), (29, 7201), (31, 68861), (32, 1483), (34, 1483),
    (38, 76208), (40, 30009), (41, 85993), (43, 27992), (45, 55278), (46, 48922),
    (47, 63185), (48, 48922), (50, 7062), (53, 7062), (54, 30009), (55, 41070),
    (56, 14914), (57, 35054), (58, 27992), (59, 55984), (60, 90332), (61, 139108),
    (62, 55984), (63, 15746), (66, 22808), (69, 84510), (72, 12246), (73, 5184),
    (74, 55984), (78, 47439), (79, 33176), (80, 8684), (83, 15746), (86, 14124),
    (87, 54501), (90, 12246), (91, 36676), (93, 35193), (94, 89791), (95, 58001),
    (96, 65063), (101, 85993), (103, 30009), (104, 76208), (105, 20930), (106, 27992),
    (107, 44133), (108, 30009), (110, 7062), (113, 41070), (114, 14914), (115, 7062),
    (116, 30009), (117, 304392), (118, 276144), (122, 4708), (126, 4708), (127, 4708),
    (128, 4708), (129, 4708), (135, 41112), (139, 41112), (141, 4708), (142, 4708),
    (143, 41112), (145, 4708), (146, 4708), (148, 41112), (149, 41112), (150, 41112),
    (152, 41112), (153, 41112), (156, 4708), (157, 4708), (159, 4708), (160, 4708),
    (161, 2595), (165, 38517), (170, 41112), (171, 36404), (173, 4708), (178, 4708),
    (179, 4708), (180, 41112), (181, 41112), (182, 41112), (183, 41112), (184, 41112),
    (186, 1736900), (187, 290268), (189, 290268), (190, 247896), (191, 4641441), (192, 634185),
    (193, 304392), (194, 83581), (195, 290268), (196, 4200834), (197, 593436), (198, 290268),
    (199, 75554), (200, 4123128), (201, 412176), (202, 371232), (203, 178792), (204, 178536),
    (205, 4644288), (206, 580536), (207, 290268), (208, 96756), (209, 290268), (211, 4638357),
    (212, 529341), (213, 350694), (214, 133827), (215, 247896), (216, 3839625), (217, 622791),
    (218, 725670), (220, 290268), (221, 4025490), (222, 511578), (223, 427728), (224, 96908),
    (225, 4123128), (226, 412176), (227, 371232), (228, 178792), (256, 28248), (259, 28248),
    (261, 696), (262, 50706), (264, 696), (265, 54598), (266, 192563), (267, 76208),
    (268, 164008), (269, 27296), (270, 193512), (271, 137127), (273, 55900), (275, 27296),
    (285, 2595), (286, 104022), (287, 145134), (291, 77905), (292, 9675), (293, 56858),
    (294, 35789), (295, 77905), (296, 56858), (297, 35789), (299, 7062), (300, 19308),
    (301, 7062), (303, 19308), (304, 7062), (305, 5184), (308, 7201), (318, 5184),
    (319, 37071), (320, 30009), (322, 37071), (328, 9416), (330, 9416), (338, 50528),
    (339, 41112), (342, 50528), (343, 41112), (347, 2595), (348, 12011), (349, 2595),
    (350, 9416), (351, 41112), (352, 41112), (353, 41112), (356, 50528), (357, 41112),
    (360, 50528), (361, 41112), (363, 104375), (364, 716082), (365, 495271), (366, 274460),
    (367, 137230), (368, 358041), (369, 137230), (371, 303229), (372, 707748), (373, 493034),
    (374, 278320), (375, 139160), (376, 353874), (377, 139160), (379, 213704), (380, 412176),
    (381, 219736), (382, 27296), (383, 13648), (384, 206088), (385, 13648), (387, 54592),
    (388, 580536), (389, 387024), (390, 193512), (391, 96756), (392, 290268), (393, 96756),
    (395, 387024), (397, 516774), (398, 299907), (399, 83040), (401, 258387), (402, 41520),
    (404, 286821), (405, 25134), (406, 2491164), (407, 1765494), (408, 1039824), (409, 314154),
    (410, 1868373), (411, 1142703), (412, 1245582), (413, 622791), (415, 1129464), (416, 798644),
    (417, 467824), (418, 233912), (419, 770694), (420, 439874), (421, 411924), (422, 317762),
    (423, 412176), (424, 219736), (425, 27296), (426, 13648), (427, 206088), (428, 13648),
    (430, 54592), (431, 177766), (432, 317852), (433, 306056), (434, 320721), (435, 177766),
    (436, 306056), (437, 320721), (438, 136200)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node12_checked : check (⟨[(280, -1)], -1⟩ :: ⟨[(224, 1)], 13⟩ :: rows) node12 = true :=
  by decide +kernel

private def node2 : Refutation 314 :=
  .split 280 0 node3 node12

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node2_checked : check (⟨[(224, 1)], 13⟩ :: rows) node2 = true :=
  Bool.and_eq_true_iff.mpr ⟨node3_checked, node12_checked⟩

private def node13 : Refutation 314 :=
  (.combination [
    (0, 207203280), (1, 442665406), (2, 192178952), (3, 2588514), (4, 11353374), (7, 11353374),
    (8, 2588514), (15, 27883776), (17, 13941888), (18, 11353374), (19, 54707288), (20, 54707288),
    (21, 11353374), (23, 2588514), (24, 66060662), (27, 22706748), (29, 15936666), (30, 54707288),
    (31, 24701526), (32, 1994778), (33, 24701526), (35, 2588514), (37, 66060662), (40, 22706748),
    (42, 15936666), (44, 54707288), (45, 24701526), (46, 1994778), (47, 24701526), (49, 2588514),
    (54, 22706748), (56, 18525180), (57, 15936666), (58, 29878554), (59, 73232468), (60, 73232468),
    (61, 29878554), (62, 11353374), (65, 13941888), (71, 2588514), (73, 27883776), (79, 8764860),
    (82, 11353374), (84, 5177028), (89, 2588514), (90, 22706748), (93, 66060662), (94, 8764860),
    (95, 11353374), (96, 5177028), (98, 2588514), (100, 22706748), (103, 66060662), (104, 11353374),
    (105, 8764860), (109, 2588514), (112, 22706748), (116, 305372740), (117, 229688648), (118, 14558544),
    (120, 14558544), (122, 14558544), (126, 14558544), (127, 14558544), (128, 29117088), (129, 29117088),
    (130, 29117088), (133, 14558544), (134, 47933874), (135, 14558544), (138, 77050962), (141, 14558544),
    (142, 47933874), (144, 14558544), (147, 77050962), (148, 47933874), (149, 33375330), (151, 62492418),
    (152, 47933874), (154, 14558544), (159, 14558544), (160, 14558544), (164, 17733915), (165, 1082871),
    (168, 14558544), (169, 47933874), (170, 14558544), (174, 17733915), (175, 1082871), (178, 14558544),
    (179, 47933874), (180, 33375330), (181, 18816786), (182, 47933874), (183, 33375330), (185, 1707093972),
    (186, 273364280), (188, 255914364), (189, 243604420), (190, 4493135880), (191, 599021728), (192, 349048372),
    (193, 101289556), (194, 241355820), (195, 3760239408), (196, 529222064), (197, 279248708), (198, 66389724),
    (199, 4107395016), (200, 398086892), (201, 389654642), (202, 192297646), (203, 113560938), (204, 4289165220),
    (205, 476725528), (206, 349048372), (207, 150353288), (208, 273364280), (210, 4375246281), (211, 474137014),
    (212, 366782287), (213, 158118830), (214, 243604420), (215, 4375246281), (216, 474137014), (217, 366782287),
    (218, 158118830), (219, 241355820), (220, 4082855466), (221, 476725528), (222, 405498730), (223, 155530316),
    (224, 3435217356), (225, 334069972), (226, 325637722), (227, 160289186), (232, 17348232), (233, 2891372),
    (238, 13491600), (239, 2248600), (244, 17348232), (245, 2891372), (247, 13491600), (248, 2248600),
    (254, 2891372), (255, 29759860), (256, 32008460), (258, 29759860), (259, 32008460), (261, 10336452),
    (262, 10336452), (264, 68055440), (265, 147179728), (266, 68055440), (267, 147179728), (268, 3372900),
    (269, 79335360), (270, 71569818), (271, 71569818), (272, 19873716), (273, 5177028), (274, 3372900),
    (276, 29117088), (278, 29117088), (280, 29117088), (281, 29117088), (290, 69831954), (291, 20811564),
    (292, 48718260), (293, 48718260), (294, 69831954), (295, 48718260), (296, 48718260), (298, 16530402),
    (299, 5177028), (300, 5177028), (302, 5177028), (303, 5177028), (313, 1994778), (324, 1994778),
    (337, 47933874), (338, 47933874), (339, 29117088), (340, 29117088), (341, 47933874), (342, 47933874),
    (343, 29117088), (344, 29117088), (345, 29117088), (346, 29117088), (348, 29117088), (350, 29117088),
    (352, 29117088), (355, 18816786), (356, 18816786), (358, 29117088), (359, 47933874), (360, 47933874),
    (363, 701104888), (364, 453346072), (365, 205587256), (366, 59117996), (367, 350552444), (368, 102793628),
    (370, 192276296), (371, 631305224), (372, 418446240), (373, 205587256), (374, 59117996), (375, 315652612),
    (376, 102793628), (378, 192276296), (379, 404832692), (380, 207475696), (381, 10118700), (382, 5059350),
    (383, 202416346), (384, 5059350), (387, 494073760), (388, 295378676), (389, 96683592), (390, 48341796),
    (391, 247036880), (392, 48341796), (394, 141322488), (396, 518416168), (397, 309752711), (398, 101089254),
    (399, 50544627), (400, 273967802), (401, 65304345), (402, 29519436), (403, 157899354), (405, 518416168),
    (406, 309752711), (407, 101089254), (408, 50544627), (409, 273967802), (410, 65304345), (411, 29519436),
    (412, 157899354), (414, 688813024), (415, 438844610), (416, 188876196), (417, 94438098), (418, 387491528),
    (419, 137523114), (420, 86170032), (422, 340815772), (423, 175467236), (424, 10118700), (425, 5059350),
    (426, 170407886), (427, 5059350), (430, 189419360), (431, 290382874), (432, 228308676), (433, 226060076),
    (434, 189419360), (435, 228308676), (436, 226060076), (437, 126433032)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node13_checked : check (⟨[(224, -1)], -14⟩ :: rows) node13 = true :=
  by decide +kernel

private def certificate : Refutation 314 :=
  .split 224 13 node2 node13

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem checked : check (rows) certificate = true :=
  Bool.and_eq_true_iff.mpr ⟨node2_checked, node13_checked⟩

private theorem no_profile (x : Fin 314 → ℤ) (h : ∀ r ∈ rows, lhs x r ≤ r.rhs) : False :=
  false_of_checked x rows certificate checked h

open D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
open Q9DisconnectedRowCatalogue

def layout : Bool → Finset Q9MonochromaticProfiles.Mask
  | false => {7}
  | true => {0, 1, 2, 4, 9, 11, 13}

private def exposures : List (Bool × Q9MonochromaticProfiles.Mask) := [(false, 7), (true, 0), (true, 1), (true, 2), (true, 4), (true, 9), (true, 11), (true, 13)]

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
  .edgeTarget false 0 0,
  .edgeSource false 0 1,
  .edgeTarget false 0 1,
  .edgeSource false 0 2,
  .edgeTarget false 0 2,
  .edgeSource false 0 3,
  .chosenDegree false 1 false,
  .oppositeDegree false 1 true,
  .edgeTarget false 1 0,
  .edgeSource false 1 1,
  .edgeSource false 1 2,
  .edgeTarget false 1 3,
  .chosenDegree false 2 false,
  .oppositeDegree false 2 true,
  .edgeSource false 2 0,
  .edgeTarget false 2 1,
  .edgeSource false 2 2,
  .edgeSource false 2 3,
  .chosenDegree false 3 true,
  .chosenDegree false 3 false,
  .oppositeDegree false 3 false,
  .edgeTarget false 3 0,
  .edgeTarget false 3 1,
  .edgeTarget false 3 3,
  .chosenDegree false 4 true,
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
  .edgeTarget false 5 0,
  .edgeTarget false 5 2,
  .edgeTarget false 5 3,
  .chosenDegree false 6 true,
  .chosenDegree false 6 false,
  .oppositeDegree false 6 true,
  .oppositeDegree false 6 false,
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
  .chosenDegree false 8 false,
  .oppositeDegree false 8 true,
  .oppositeDegree false 8 false,
  .edgeTarget false 8 0,
  .edgeSource false 8 1,
  .edgeSource false 8 2,
  .edgeTarget false 8 2,
  .edgeTarget false 8 3,
  .chosenDegree false 9 false,
  .oppositeDegree false 9 true,
  .edgeSource false 9 0,
  .edgeSource false 9 1,
  .edgeTarget false 9 1,
  .edgeSource false 9 2,
  .edgeTarget false 9 2,
  .edgeTarget false 9 3,
  .chosenDegree false 10 true,
  .chosenDegree false 10 false,
  .oppositeDegree false 10 true,
  .oppositeDegree false 10 false,
  .edgeTarget false 10 0,
  .edgeSource false 10 1,
  .edgeTarget false 10 1,
  .edgeSource false 10 2,
  .edgeTarget false 10 3,
  .chosenDegree false 11 false,
  .oppositeDegree false 11 true,
  .edgeSource false 11 0,
  .edgeTarget false 11 1,
  .edgeSource false 11 2,
  .edgeSource false 11 3,
  .chosenDegree false 12 true,
  .oppositeDegree false 12 false,
  .edgeSource false 12 2,
  .chosenDegree false 13 true,
  .oppositeDegree false 13 true,
  .oppositeDegree false 13 false,
  .edgeSource false 13 0,
  .edgeSource false 13 1,
  .edgeTarget false 13 2,
  .edgeSource false 13 3,
  .chosenDegree false 14 true,
  .oppositeDegree false 14 false,
  .edgeTarget false 14 1,
  .edgeTarget false 14 2,
  .chosenDegree false 15 true,
  .chosenDegree false 15 false,
  .oppositeDegree false 15 true,
  .oppositeDegree false 15 false,
  .edgeSource false 15 0,
  .edgeTarget false 15 0,
  .edgeTarget false 15 1,
  .edgeTarget false 15 2,
  .chosenSum true true,
  .oppositeSum true true,
  .freeSum true true,
  .edgeSum true 0 false,
  .edgeSum true 1 true,
  .edgeSum true 1 false,
  .edgeSum true 2 true,
  .edgeSum true 2 false,
  .edgeSum true 3 false,
  .chosenDegree true 0 false,
  .oppositeDegree true 0 true,
  .chosenDegree true 1 false,
  .oppositeDegree true 1 true,
  .edgeTarget true 1 1,
  .edgeTarget true 1 2,
  .chosenDegree true 2 true,
  .chosenDegree true 2 false,
  .oppositeDegree true 2 true,
  .edgeTarget true 2 2,
  .chosenDegree true 3 false,
  .oppositeDegree true 3 true,
  .oppositeDegree true 3 false,
  .edgeTarget true 3 2,
  .chosenDegree true 4 true,
  .chosenDegree true 4 false,
  .oppositeDegree true 4 true,
  .edgeTarget true 4 1,
  .chosenDegree true 5 true,
  .chosenDegree true 5 false,
  .oppositeDegree true 5 true,
  .oppositeDegree true 5 false,
  .edgeTarget true 5 1,
  .chosenDegree true 6 true,
  .oppositeDegree true 6 false,
  .edgeSource true 6 3,
  .chosenDegree true 7 true,
  .oppositeDegree true 7 false,
  .edgeSource true 7 2,
  .chosenDegree true 8 true,
  .chosenDegree true 8 false,
  .oppositeDegree true 8 true,
  .oppositeDegree true 8 false,
  .chosenDegree true 9 false,
  .oppositeDegree true 9 true,
  .chosenDegree true 10 true,
  .chosenDegree true 10 false,
  .oppositeDegree true 10 true,
  .oppositeDegree true 10 false,
  .edgeSource true 10 2,
  .edgeTarget true 10 2,
  .chosenDegree true 11 true,
  .chosenDegree true 11 false,
  .oppositeDegree true 11 true,
  .edgeTarget true 11 2,
  .chosenDegree true 12 true,
  .chosenDegree true 12 false,
  .oppositeDegree true 12 true,
  .oppositeDegree true 12 false,
  .edgeSource true 12 1,
  .edgeTarget true 12 1,
  .chosenDegree true 13 true,
  .chosenDegree true 13 false,
  .oppositeDegree true 13 true,
  .edgeTarget true 13 1,
  .chosenDegree true 14 true,
  .oppositeDegree true 14 false,
  .chosenDegree true 15 true,
  .oppositeDegree true 15 false,
  .edgeSource true 15 0,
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
  .mixedOneHot 8 false,
  .mixedChosen false 8 false,
  .mixedChosen true 8 false,
  .mixedOpposite 8,
  .totalCap 9,
  .exposedJoint true 9,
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
  .exposureLink false 7 1,
  .exposureLink false 7 0,
  .exposureLink false 7 3,
  .exposureCap false 7,
  .exposureLink true 0 3,
  .exposureCap true 0,
  .exposureLink true 1 1,
  .exposureLink true 1 2,
  .exposureCap true 1,
  .exposureLink true 2 0,
  .exposureLink true 2 2,
  .exposureCap true 2,
  .exposureLink true 4 3,
  .exposureLink true 4 0,
  .exposureLink true 4 1,
  .exposureCap true 4,
  .exposureLink true 9 0,
  .exposureCap true 9,
  .exposureLink true 11 3,
  .exposureLink true 11 2,
  .exposureCap true 11,
  .exposureLink true 13 0,
  .exposureLink true 13 3,
  .exposureLink true 13 1,
  .exposureCap true 13,
  .midpointBank 7 4 5 1 0,
  .midpointJoint 7 1 5 1 2,
  .midpointJoint 7 2 6 0 2,
  .midpointJoint 7 4 5 1 0,
  .midpointJoint 7 4 6 0 1,
  .midpointJoint 7 11 15 3 2,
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
  .receiver false 8,
  .receiver false 10,
  .receiver false 12,
  .receiver false 14,
  .mixedFiveOpposite false 14,
  .receiver false 15,
  .exposedForeign false 7 0,
  .edgeOverlap true 0 0,
  .edgeOverlap true 4 2,
  .edgeOverlap true 9 3,
  .edgeOverlap true 13 2,
  .mixedFree true 3,
  .mixedFree true 5,
  .mixedFree true 8,
  .mixedFiveOpposite true 8,
  .mixedFiveOpposite true 10,
  .mixedFree true 12,
  .mixedFiveOpposite true 12,
  .mixedFree true 14,
  .exposedFree true 0 3,
  .exposedFree true 9 0,
  .nonneg (.opposite false 0),
  .nonneg (.opposite false 1),
  .nonneg (.opposite false 2),
  .nonneg (.opposite false 4),
  .nonneg (.opposite false 9),
  .nonneg (.opposite false 11),
  .nonneg (.opposite false 13),
  .nonneg (.opposite true 7),
  .nonneg (.free false 1),
  .nonneg (.free false 2),
  .nonneg (.free false 4),
  .nonneg (.free false 9),
  .nonneg (.free false 11),
  .nonneg (.free false 13),
  .nonneg (.edge false 2 1),
  .nonneg (.edge false 2 2),
  .nonneg (.edge false 3 0),
  .nonneg (.edge false 3 1),
  .nonneg (.edge false 3 3),
  .nonneg (.edge false 4 0),
  .nonneg (.edge false 5 0),
  .nonneg (.edge false 5 2),
  .nonneg (.edge false 5 3),
  .nonneg (.edge false 6 0),
  .nonneg (.edge false 6 1),
  .nonneg (.edge false 8 0),
  .nonneg (.edge false 8 3),
  .nonneg (.edge false 11 1),
  .nonneg (.edge false 12 0),
  .nonneg (.edge false 12 1),
  .nonneg (.edge false 12 2),
  .nonneg (.edge false 12 3),
  .nonneg (.edge false 13 3),
  .nonneg (.edge false 15 1),
  .nonneg (.edge false 15 3),
  .nonneg (.edge true 1 0),
  .nonneg (.edge true 1 3),
  .nonneg (.edge true 2 1),
  .nonneg (.edge true 3 0),
  .nonneg (.edge true 3 1),
  .nonneg (.edge true 3 3),
  .nonneg (.edge true 4 2),
  .nonneg (.edge true 5 0),
  .nonneg (.edge true 5 1),
  .nonneg (.edge true 5 2),
  .nonneg (.edge true 5 3),
  .nonneg (.edge true 6 0),
  .nonneg (.edge true 6 1),
  .nonneg (.edge true 6 2),
  .nonneg (.edge true 6 3),
  .nonneg (.edge true 7 0),
  .nonneg (.edge true 7 1),
  .nonneg (.edge true 7 2),
  .nonneg (.edge true 7 3),
  .nonneg (.edge true 8 0),
  .nonneg (.edge true 8 3),
  .nonneg (.edge true 10 0),
  .nonneg (.edge true 10 1),
  .nonneg (.edge true 10 3),
  .nonneg (.edge true 11 1),
  .nonneg (.edge true 12 0),
  .nonneg (.edge true 12 2),
  .nonneg (.edge true 12 3),
  .nonneg (.edge true 13 2),
  .nonneg (.edge true 14 0),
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
  .nonneg (.mix 8 5 1),
  .nonneg (.mix 10 1 1),
  .nonneg (.mix 10 1 2),
  .nonneg (.mix 10 1 3),
  .nonneg (.mix 10 1 4),
  .nonneg (.mix 10 2 1),
  .nonneg (.mix 10 2 2),
  .nonneg (.mix 10 3 1),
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
  .nonneg (.mix 12 5 1),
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
  .chosenZero false 11,
  .chosenZero false 13,
  .chosenZero true 7,
  .mixUpper 12 1 4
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

end Q9DisconnectedEightReplay28
