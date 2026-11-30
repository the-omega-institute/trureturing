/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9DisconnectedEightReplay25
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact integer refutation for a disconnected eight-pure representative. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9IntegerProfileReplay
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9DisconnectedRowCatalogue

-- Generated from disconnected-exact.jsonl line 25 by generate.py.
-- Pure false masks [7] and pure true masks [0, 1, 2, 4, 9, 10, 12].
-- Row comments name the source and its explicit colour, mask and axis arguments.
-- Lean checks the annotations against the exact sparse rows and layout.

/-! Verified row and integer certificates for a transverse orbit representative. -/

set_option autoImplicit false

namespace Q9DisconnectedEightReplay25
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
  -- 7 matrix[6] upper · Q9ProfileRows.edge_sum(false, 3) [equality, left ≤ right]
  ⟨[(99, 1), (103, 1), (107, 1), (111, 1), (115, 1), (119, 1), (123, 1), (127, 1), (131, 1), (135, 1), (139, 1), (143, 1), (147, 1), (151, 1), (155, 1), (159, 1), (224, -1)], 0⟩,
  -- 8 matrix[7] lower · Q9ProfileRows.chosen_degree(false, 0) [equality, right ≤ left]
  ⟨[(0, -3), (64, 1), (96, 1), (97, 1), (98, 1), (99, 1)], 0⟩,
  -- 9 matrix[7] upper · Q9ProfileRows.chosen_degree(false, 0) [equality, left ≤ right]
  ⟨[(0, 3), (64, -1), (96, -1), (97, -1), (98, -1), (99, -1)], 0⟩,
  -- 10 matrix[8] lower · Q9ProfileRows.opposite_degree(false, 0) [equality, right ≤ left]
  ⟨[(32, -3), (64, 1), (100, 1), (105, 1), (114, 1), (131, 1)], 0⟩,
  -- 11 matrix[10] upper · Q9ProfileRows.edge_target(false, 0, 0)
  ⟨[(33, -1), (96, 1)], 0⟩,
  -- 12 matrix[13] upper · Q9ProfileRows.edge_source(false, 0, 1)
  ⟨[(0, -1), (97, 1)], 0⟩,
  -- 13 matrix[14] upper · Q9ProfileRows.edge_target(false, 0, 1)
  ⟨[(34, -1), (97, 1)], 0⟩,
  -- 14 matrix[17] upper · Q9ProfileRows.edge_source(false, 0, 2)
  ⟨[(0, -1), (98, 1)], 0⟩,
  -- 15 matrix[18] upper · Q9ProfileRows.edge_target(false, 0, 2)
  ⟨[(36, -1), (98, 1)], 0⟩,
  -- 16 matrix[21] upper · Q9ProfileRows.edge_source(false, 0, 3)
  ⟨[(0, -1), (99, 1)], 0⟩,
  -- 17 matrix[25] upper · Q9ProfileRows.chosen_degree(false, 1) [equality, left ≤ right]
  ⟨[(1, 3), (65, -1), (100, -1), (101, -1), (102, -1), (103, -1)], 0⟩,
  -- 18 matrix[26] lower · Q9ProfileRows.opposite_degree(false, 1) [equality, right ≤ left]
  ⟨[(33, -3), (65, 1), (96, 1), (109, 1), (118, 1), (135, 1)], 0⟩,
  -- 19 matrix[28] upper · Q9ProfileRows.edge_target(false, 1, 0)
  ⟨[(32, -1), (100, 1)], 0⟩,
  -- 20 matrix[31] upper · Q9ProfileRows.edge_source(false, 1, 1)
  ⟨[(1, -1), (101, 1)], 0⟩,
  -- 21 matrix[35] upper · Q9ProfileRows.edge_source(false, 1, 2)
  ⟨[(1, -1), (102, 1)], 0⟩,
  -- 22 matrix[40] upper · Q9ProfileRows.edge_target(false, 1, 3)
  ⟨[(41, -1), (103, 1)], 0⟩,
  -- 23 matrix[43] lower · Q9ProfileRows.chosen_degree(false, 2) [equality, right ≤ left]
  ⟨[(2, -3), (66, 1), (104, 1), (105, 1), (106, 1), (107, 1)], 0⟩,
  -- 24 matrix[43] upper · Q9ProfileRows.chosen_degree(false, 2) [equality, left ≤ right]
  ⟨[(2, 3), (66, -1), (104, -1), (105, -1), (106, -1), (107, -1)], 0⟩,
  -- 25 matrix[44] lower · Q9ProfileRows.opposite_degree(false, 2) [equality, right ≤ left]
  ⟨[(34, -3), (66, 1), (97, 1), (108, 1), (122, 1), (139, 1)], 0⟩,
  -- 26 matrix[44] upper · Q9ProfileRows.opposite_degree(false, 2) [equality, left ≤ right]
  ⟨[(34, 3), (66, -1), (97, -1), (108, -1), (122, -1), (139, -1)], 0⟩,
  -- 27 matrix[45] upper · Q9ProfileRows.edge_source(false, 2, 0)
  ⟨[(2, -1), (104, 1)], 0⟩,
  -- 28 matrix[50] upper · Q9ProfileRows.edge_target(false, 2, 1)
  ⟨[(32, -1), (105, 1)], 0⟩,
  -- 29 matrix[53] upper · Q9ProfileRows.edge_source(false, 2, 2)
  ⟨[(2, -1), (106, 1)], 0⟩,
  -- 30 matrix[61] lower · Q9ProfileRows.chosen_degree(false, 3) [equality, right ≤ left]
  ⟨[(3, -3), (67, 1), (108, 1), (109, 1), (110, 1), (111, 1)], 0⟩,
  -- 31 matrix[61] upper · Q9ProfileRows.chosen_degree(false, 3) [equality, left ≤ right]
  ⟨[(3, 3), (67, -1), (108, -1), (109, -1), (110, -1), (111, -1)], 0⟩,
  -- 32 matrix[62] lower · Q9ProfileRows.opposite_degree(false, 3) [equality, right ≤ left]
  ⟨[(35, -3), (67, 1), (101, 1), (104, 1), (126, 1), (143, 1)], 0⟩,
  -- 33 matrix[62] upper · Q9ProfileRows.opposite_degree(false, 3) [equality, left ≤ right]
  ⟨[(35, 3), (67, -1), (101, -1), (104, -1), (126, -1), (143, -1)], 0⟩,
  -- 34 matrix[64] upper · Q9ProfileRows.edge_target(false, 3, 0)
  ⟨[(34, -1), (108, 1)], 0⟩,
  -- 35 matrix[68] upper · Q9ProfileRows.edge_target(false, 3, 1)
  ⟨[(33, -1), (109, 1)], 0⟩,
  -- 36 matrix[76] upper · Q9ProfileRows.edge_target(false, 3, 3)
  ⟨[(43, -1), (111, 1)], 0⟩,
  -- 37 matrix[79] lower · Q9ProfileRows.chosen_degree(false, 4) [equality, right ≤ left]
  ⟨[(4, -3), (68, 1), (112, 1), (113, 1), (114, 1), (115, 1)], 0⟩,
  -- 38 matrix[79] upper · Q9ProfileRows.chosen_degree(false, 4) [equality, left ≤ right]
  ⟨[(4, 3), (68, -1), (112, -1), (113, -1), (114, -1), (115, -1)], 0⟩,
  -- 39 matrix[80] lower · Q9ProfileRows.opposite_degree(false, 4) [equality, right ≤ left]
  ⟨[(36, -3), (68, 1), (98, 1), (116, 1), (121, 1), (147, 1)], 0⟩,
  -- 40 matrix[80] upper · Q9ProfileRows.opposite_degree(false, 4) [equality, left ≤ right]
  ⟨[(36, 3), (68, -1), (98, -1), (116, -1), (121, -1), (147, -1)], 0⟩,
  -- 41 matrix[81] upper · Q9ProfileRows.edge_source(false, 4, 0)
  ⟨[(4, -1), (112, 1)], 0⟩,
  -- 42 matrix[85] upper · Q9ProfileRows.edge_source(false, 4, 1)
  ⟨[(4, -1), (113, 1)], 0⟩,
  -- 43 matrix[90] upper · Q9ProfileRows.edge_target(false, 4, 2)
  ⟨[(32, -1), (114, 1)], 0⟩,
  -- 44 matrix[97] lower · Q9ProfileRows.chosen_degree(false, 5) [equality, right ≤ left]
  ⟨[(5, -3), (69, 1), (116, 1), (117, 1), (118, 1), (119, 1)], 0⟩,
  -- 45 matrix[97] upper · Q9ProfileRows.chosen_degree(false, 5) [equality, left ≤ right]
  ⟨[(5, 3), (69, -1), (116, -1), (117, -1), (118, -1), (119, -1)], 0⟩,
  -- 46 matrix[98] lower · Q9ProfileRows.opposite_degree(false, 5) [equality, right ≤ left]
  ⟨[(37, -3), (69, 1), (102, 1), (112, 1), (125, 1), (151, 1)], 0⟩,
  -- 47 matrix[98] upper · Q9ProfileRows.opposite_degree(false, 5) [equality, left ≤ right]
  ⟨[(37, 3), (69, -1), (102, -1), (112, -1), (125, -1), (151, -1)], 0⟩,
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
  -- 55 matrix[122] upper · Q9ProfileRows.edge_target(false, 6, 1)
  ⟨[(36, -1), (121, 1)], 0⟩,
  -- 56 matrix[126] upper · Q9ProfileRows.edge_target(false, 6, 2)
  ⟨[(34, -1), (122, 1)], 0⟩,
  -- 57 matrix[130] upper · Q9ProfileRows.edge_target(false, 6, 3)
  ⟨[(46, -1), (123, 1)], 0⟩,
  -- 58 matrix[133] upper · Q9ProfileRows.chosen_degree(false, 7) [equality, left ≤ right]
  ⟨[(7, 3), (71, -1), (124, -1), (125, -1), (126, -1), (127, -1)], 0⟩,
  -- 59 matrix[134] lower · Q9ProfileRows.opposite_degree(false, 7) [equality, right ≤ left]
  ⟨[(39, -3), (71, 1), (110, 1), (117, 1), (120, 1), (159, 1)], 0⟩,
  -- 60 matrix[136] upper · Q9ProfileRows.edge_target(false, 7, 0)
  ⟨[(38, -1), (124, 1)], 0⟩,
  -- 61 matrix[140] upper · Q9ProfileRows.edge_target(false, 7, 1)
  ⟨[(37, -1), (125, 1)], 0⟩,
  -- 62 matrix[144] upper · Q9ProfileRows.edge_target(false, 7, 2)
  ⟨[(35, -1), (126, 1)], 0⟩,
  -- 63 matrix[148] upper · Q9ProfileRows.edge_target(false, 7, 3)
  ⟨[(47, -1), (127, 1)], 0⟩,
  -- 64 matrix[151] lower · Q9ProfileRows.chosen_degree(false, 8) [equality, right ≤ left]
  ⟨[(8, -3), (72, 1), (128, 1), (129, 1), (130, 1), (131, 1)], 0⟩,
  -- 65 matrix[151] upper · Q9ProfileRows.chosen_degree(false, 8) [equality, left ≤ right]
  ⟨[(8, 3), (72, -1), (128, -1), (129, -1), (130, -1), (131, -1)], 0⟩,
  -- 66 matrix[152] lower · Q9ProfileRows.opposite_degree(false, 8) [equality, right ≤ left]
  ⟨[(40, -3), (72, 1), (99, 1), (132, 1), (137, 1), (146, 1)], 0⟩,
  -- 67 matrix[152] upper · Q9ProfileRows.opposite_degree(false, 8) [equality, left ≤ right]
  ⟨[(40, 3), (72, -1), (99, -1), (132, -1), (137, -1), (146, -1)], 0⟩,
  -- 68 matrix[154] upper · Q9ProfileRows.edge_target(false, 8, 0)
  ⟨[(41, -1), (128, 1)], 0⟩,
  -- 69 matrix[157] upper · Q9ProfileRows.edge_source(false, 8, 1)
  ⟨[(8, -1), (129, 1)], 0⟩,
  -- 70 matrix[158] upper · Q9ProfileRows.edge_target(false, 8, 1)
  ⟨[(42, -1), (129, 1)], 0⟩,
  -- 71 matrix[161] upper · Q9ProfileRows.edge_source(false, 8, 2)
  ⟨[(8, -1), (130, 1)], 0⟩,
  -- 72 matrix[162] upper · Q9ProfileRows.edge_target(false, 8, 2)
  ⟨[(44, -1), (130, 1)], 0⟩,
  -- 73 matrix[166] upper · Q9ProfileRows.edge_target(false, 8, 3)
  ⟨[(32, -1), (131, 1)], 0⟩,
  -- 74 matrix[169] upper · Q9ProfileRows.chosen_degree(false, 9) [equality, left ≤ right]
  ⟨[(9, 3), (73, -1), (132, -1), (133, -1), (134, -1), (135, -1)], 0⟩,
  -- 75 matrix[170] lower · Q9ProfileRows.opposite_degree(false, 9) [equality, right ≤ left]
  ⟨[(41, -3), (73, 1), (103, 1), (128, 1), (141, 1), (150, 1)], 0⟩,
  -- 76 matrix[171] upper · Q9ProfileRows.edge_source(false, 9, 0)
  ⟨[(9, -1), (132, 1)], 0⟩,
  -- 77 matrix[175] upper · Q9ProfileRows.edge_source(false, 9, 1)
  ⟨[(9, -1), (133, 1)], 0⟩,
  -- 78 matrix[179] upper · Q9ProfileRows.edge_source(false, 9, 2)
  ⟨[(9, -1), (134, 1)], 0⟩,
  -- 79 matrix[184] upper · Q9ProfileRows.edge_target(false, 9, 3)
  ⟨[(33, -1), (135, 1)], 0⟩,
  -- 80 matrix[187] lower · Q9ProfileRows.chosen_degree(false, 10) [equality, right ≤ left]
  ⟨[(10, -3), (74, 1), (136, 1), (137, 1), (138, 1), (139, 1)], 0⟩,
  -- 81 matrix[188] lower · Q9ProfileRows.opposite_degree(false, 10) [equality, right ≤ left]
  ⟨[(42, -3), (74, 1), (107, 1), (129, 1), (140, 1), (154, 1)], 0⟩,
  -- 82 matrix[188] upper · Q9ProfileRows.opposite_degree(false, 10) [equality, left ≤ right]
  ⟨[(42, 3), (74, -1), (107, -1), (129, -1), (140, -1), (154, -1)], 0⟩,
  -- 83 matrix[189] upper · Q9ProfileRows.edge_source(false, 10, 0)
  ⟨[(10, -1), (136, 1)], 0⟩,
  -- 84 matrix[193] upper · Q9ProfileRows.edge_source(false, 10, 1)
  ⟨[(10, -1), (137, 1)], 0⟩,
  -- 85 matrix[197] upper · Q9ProfileRows.edge_source(false, 10, 2)
  ⟨[(10, -1), (138, 1)], 0⟩,
  -- 86 matrix[205] lower · Q9ProfileRows.chosen_degree(false, 11) [equality, right ≤ left]
  ⟨[(11, -3), (75, 1), (140, 1), (141, 1), (142, 1), (143, 1)], 0⟩,
  -- 87 matrix[206] lower · Q9ProfileRows.opposite_degree(false, 11) [equality, right ≤ left]
  ⟨[(43, -3), (75, 1), (111, 1), (133, 1), (136, 1), (158, 1)], 0⟩,
  -- 88 matrix[206] upper · Q9ProfileRows.opposite_degree(false, 11) [equality, left ≤ right]
  ⟨[(43, 3), (75, -1), (111, -1), (133, -1), (136, -1), (158, -1)], 0⟩,
  -- 89 matrix[208] upper · Q9ProfileRows.edge_target(false, 11, 0)
  ⟨[(42, -1), (140, 1)], 0⟩,
  -- 90 matrix[212] upper · Q9ProfileRows.edge_target(false, 11, 1)
  ⟨[(41, -1), (141, 1)], 0⟩,
  -- 91 matrix[215] upper · Q9ProfileRows.edge_source(false, 11, 2)
  ⟨[(11, -1), (142, 1)], 0⟩,
  -- 92 matrix[223] lower · Q9ProfileRows.chosen_degree(false, 12) [equality, right ≤ left]
  ⟨[(12, -3), (76, 1), (144, 1), (145, 1), (146, 1), (147, 1)], 0⟩,
  -- 93 matrix[224] lower · Q9ProfileRows.opposite_degree(false, 12) [equality, right ≤ left]
  ⟨[(44, -3), (76, 1), (115, 1), (130, 1), (148, 1), (153, 1)], 0⟩,
  -- 94 matrix[224] upper · Q9ProfileRows.opposite_degree(false, 12) [equality, left ≤ right]
  ⟨[(44, 3), (76, -1), (115, -1), (130, -1), (148, -1), (153, -1)], 0⟩,
  -- 95 matrix[225] upper · Q9ProfileRows.edge_source(false, 12, 0)
  ⟨[(12, -1), (144, 1)], 0⟩,
  -- 96 matrix[229] upper · Q9ProfileRows.edge_source(false, 12, 1)
  ⟨[(12, -1), (145, 1)], 0⟩,
  -- 97 matrix[233] upper · Q9ProfileRows.edge_source(false, 12, 2)
  ⟨[(12, -1), (146, 1)], 0⟩,
  -- 98 matrix[241] lower · Q9ProfileRows.chosen_degree(false, 13) [equality, right ≤ left]
  ⟨[(13, -3), (77, 1), (148, 1), (149, 1), (150, 1), (151, 1)], 0⟩,
  -- 99 matrix[241] upper · Q9ProfileRows.chosen_degree(false, 13) [equality, left ≤ right]
  ⟨[(13, 3), (77, -1), (148, -1), (149, -1), (150, -1), (151, -1)], 0⟩,
  -- 100 matrix[242] lower · Q9ProfileRows.opposite_degree(false, 13) [equality, right ≤ left]
  ⟨[(45, -3), (77, 1), (119, 1), (134, 1), (144, 1), (157, 1)], 0⟩,
  -- 101 matrix[242] upper · Q9ProfileRows.opposite_degree(false, 13) [equality, left ≤ right]
  ⟨[(45, 3), (77, -1), (119, -1), (134, -1), (144, -1), (157, -1)], 0⟩,
  -- 102 matrix[244] upper · Q9ProfileRows.edge_target(false, 13, 0)
  ⟨[(44, -1), (148, 1)], 0⟩,
  -- 103 matrix[247] upper · Q9ProfileRows.edge_source(false, 13, 1)
  ⟨[(13, -1), (149, 1)], 0⟩,
  -- 104 matrix[252] upper · Q9ProfileRows.edge_target(false, 13, 2)
  ⟨[(41, -1), (150, 1)], 0⟩,
  -- 105 matrix[259] lower · Q9ProfileRows.chosen_degree(false, 14) [equality, right ≤ left]
  ⟨[(14, -3), (78, 1), (152, 1), (153, 1), (154, 1), (155, 1)], 0⟩,
  -- 106 matrix[259] upper · Q9ProfileRows.chosen_degree(false, 14) [equality, left ≤ right]
  ⟨[(14, 3), (78, -1), (152, -1), (153, -1), (154, -1), (155, -1)], 0⟩,
  -- 107 matrix[260] lower · Q9ProfileRows.opposite_degree(false, 14) [equality, right ≤ left]
  ⟨[(46, -3), (78, 1), (123, 1), (138, 1), (145, 1), (156, 1)], 0⟩,
  -- 108 matrix[260] upper · Q9ProfileRows.opposite_degree(false, 14) [equality, left ≤ right]
  ⟨[(46, 3), (78, -1), (123, -1), (138, -1), (145, -1), (156, -1)], 0⟩,
  -- 109 matrix[261] upper · Q9ProfileRows.edge_source(false, 14, 0)
  ⟨[(14, -1), (152, 1)], 0⟩,
  -- 110 matrix[266] upper · Q9ProfileRows.edge_target(false, 14, 1)
  ⟨[(44, -1), (153, 1)], 0⟩,
  -- 111 matrix[270] upper · Q9ProfileRows.edge_target(false, 14, 2)
  ⟨[(42, -1), (154, 1)], 0⟩,
  -- 112 matrix[277] lower · Q9ProfileRows.chosen_degree(false, 15) [equality, right ≤ left]
  ⟨[(15, -3), (79, 1), (156, 1), (157, 1), (158, 1), (159, 1)], 0⟩,
  -- 113 matrix[277] upper · Q9ProfileRows.chosen_degree(false, 15) [equality, left ≤ right]
  ⟨[(15, 3), (79, -1), (156, -1), (157, -1), (158, -1), (159, -1)], 0⟩,
  -- 114 matrix[278] lower · Q9ProfileRows.opposite_degree(false, 15) [equality, right ≤ left]
  ⟨[(47, -3), (79, 1), (127, 1), (142, 1), (149, 1), (152, 1)], 0⟩,
  -- 115 matrix[278] upper · Q9ProfileRows.opposite_degree(false, 15) [equality, left ≤ right]
  ⟨[(47, 3), (79, -1), (127, -1), (142, -1), (149, -1), (152, -1)], 0⟩,
  -- 116 matrix[280] upper · Q9ProfileRows.edge_target(false, 15, 0)
  ⟨[(46, -1), (156, 1)], 0⟩,
  -- 117 matrix[283] upper · Q9ProfileRows.edge_source(false, 15, 1)
  ⟨[(15, -1), (157, 1)], 0⟩,
  -- 118 matrix[284] upper · Q9ProfileRows.edge_target(false, 15, 1)
  ⟨[(45, -1), (157, 1)], 0⟩,
  -- 119 matrix[287] upper · Q9ProfileRows.edge_source(false, 15, 2)
  ⟨[(15, -1), (158, 1)], 0⟩,
  -- 120 matrix[288] upper · Q9ProfileRows.edge_target(false, 15, 2)
  ⟨[(43, -1), (158, 1)], 0⟩,
  -- 121 matrix[295] lower · Q9ProfileRows.chosen_sum(true) [equality, right ≤ left]
  ⟨[(16, -1), (17, -1), (18, -1), (19, -1), (20, -1), (21, -1), (22, -1), (23, -1), (24, -1), (25, -1), (26, -1), (27, -1), (28, -1), (29, -1), (30, -1), (31, -1), (225, 3)], 0⟩,
  -- 122 matrix[296] lower · Q9ProfileRows.opposite_sum(true) [equality, right ≤ left]
  ⟨[(48, -1), (49, -1), (50, -1), (51, -1), (52, -1), (53, -1), (54, -1), (55, -1), (56, -1), (57, -1), (58, -1), (59, -1), (60, -1), (61, -1), (62, -1), (63, -1), (225, 3)], 0⟩,
  -- 123 matrix[297] lower · Q9ProfileRows.free_sum(true) [equality, right ≤ left]
  ⟨[(80, -1), (81, -1), (82, -1), (83, -1), (84, -1), (85, -1), (86, -1), (87, -1), (88, -1), (89, -1), (90, -1), (91, -1), (92, -1), (93, -1), (94, -1), (95, -1), (225, 5)], 0⟩,
  -- 124 matrix[298] upper · Q9ProfileRows.edge_sum(true, 0) [equality, left ≤ right]
  ⟨[(160, 1), (164, 1), (168, 1), (172, 1), (176, 1), (180, 1), (184, 1), (188, 1), (192, 1), (196, 1), (200, 1), (204, 1), (208, 1), (212, 1), (216, 1), (220, 1), (225, -1)], 0⟩,
  -- 125 matrix[299] upper · Q9ProfileRows.edge_sum(true, 1) [equality, left ≤ right]
  ⟨[(161, 1), (165, 1), (169, 1), (173, 1), (177, 1), (181, 1), (185, 1), (189, 1), (193, 1), (197, 1), (201, 1), (205, 1), (209, 1), (213, 1), (217, 1), (221, 1), (225, -1)], 0⟩,
  -- 126 matrix[300] lower · Q9ProfileRows.edge_sum(true, 2) [equality, right ≤ left]
  ⟨[(162, -1), (166, -1), (170, -1), (174, -1), (178, -1), (182, -1), (186, -1), (190, -1), (194, -1), (198, -1), (202, -1), (206, -1), (210, -1), (214, -1), (218, -1), (222, -1), (225, 1)], 0⟩,
  -- 127 matrix[300] upper · Q9ProfileRows.edge_sum(true, 2) [equality, left ≤ right]
  ⟨[(162, 1), (166, 1), (170, 1), (174, 1), (178, 1), (182, 1), (186, 1), (190, 1), (194, 1), (198, 1), (202, 1), (206, 1), (210, 1), (214, 1), (218, 1), (222, 1), (225, -1)], 0⟩,
  -- 128 matrix[301] lower · Q9ProfileRows.edge_sum(true, 3) [equality, right ≤ left]
  ⟨[(163, -1), (167, -1), (171, -1), (175, -1), (179, -1), (183, -1), (187, -1), (191, -1), (195, -1), (199, -1), (203, -1), (207, -1), (211, -1), (215, -1), (219, -1), (223, -1), (225, 1)], 0⟩,
  -- 129 matrix[301] upper · Q9ProfileRows.edge_sum(true, 3) [equality, left ≤ right]
  ⟨[(163, 1), (167, 1), (171, 1), (175, 1), (179, 1), (183, 1), (187, 1), (191, 1), (195, 1), (199, 1), (203, 1), (207, 1), (211, 1), (215, 1), (219, 1), (223, 1), (225, -1)], 0⟩,
  -- 130 matrix[302] upper · Q9ProfileRows.chosen_degree(true, 0) [equality, left ≤ right]
  ⟨[(16, 3), (80, -1), (160, -1), (161, -1), (162, -1), (163, -1)], 0⟩,
  -- 131 matrix[303] lower · Q9ProfileRows.opposite_degree(true, 0) [equality, right ≤ left]
  ⟨[(48, -3), (80, 1), (164, 1), (169, 1), (178, 1), (195, 1)], 0⟩,
  -- 132 matrix[320] upper · Q9ProfileRows.chosen_degree(true, 1) [equality, left ≤ right]
  ⟨[(17, 3), (81, -1), (164, -1), (165, -1), (166, -1), (167, -1)], 0⟩,
  -- 133 matrix[321] lower · Q9ProfileRows.opposite_degree(true, 1) [equality, right ≤ left]
  ⟨[(49, -3), (81, 1), (160, 1), (173, 1), (182, 1), (199, 1)], 0⟩,
  -- 134 matrix[327] upper · Q9ProfileRows.edge_target(true, 1, 1)
  ⟨[(51, -1), (165, 1)], 0⟩,
  -- 135 matrix[331] upper · Q9ProfileRows.edge_target(true, 1, 2)
  ⟨[(53, -1), (166, 1)], 0⟩,
  -- 136 matrix[338] lower · Q9ProfileRows.chosen_degree(true, 2) [equality, right ≤ left]
  ⟨[(18, -3), (82, 1), (168, 1), (169, 1), (170, 1), (171, 1)], 0⟩,
  -- 137 matrix[338] upper · Q9ProfileRows.chosen_degree(true, 2) [equality, left ≤ right]
  ⟨[(18, 3), (82, -1), (168, -1), (169, -1), (170, -1), (171, -1)], 0⟩,
  -- 138 matrix[339] lower · Q9ProfileRows.opposite_degree(true, 2) [equality, right ≤ left]
  ⟨[(50, -3), (82, 1), (161, 1), (172, 1), (186, 1), (203, 1)], 0⟩,
  -- 139 matrix[341] upper · Q9ProfileRows.edge_target(true, 2, 0)
  ⟨[(51, -1), (168, 1)], 0⟩,
  -- 140 matrix[349] upper · Q9ProfileRows.edge_target(true, 2, 2)
  ⟨[(54, -1), (170, 1)], 0⟩,
  -- 141 matrix[356] lower · Q9ProfileRows.chosen_degree(true, 3) [equality, right ≤ left]
  ⟨[(19, -3), (83, 1), (172, 1), (173, 1), (174, 1), (175, 1)], 0⟩,
  -- 142 matrix[357] upper · Q9ProfileRows.opposite_degree(true, 3) [equality, left ≤ right]
  ⟨[(51, 3), (83, -1), (165, -1), (168, -1), (190, -1), (207, -1)], 0⟩,
  -- 143 matrix[367] upper · Q9ProfileRows.edge_target(true, 3, 2)
  ⟨[(55, -1), (174, 1)], 0⟩,
  -- 144 matrix[374] upper · Q9ProfileRows.chosen_degree(true, 4) [equality, left ≤ right]
  ⟨[(20, 3), (84, -1), (176, -1), (177, -1), (178, -1), (179, -1)], 0⟩,
  -- 145 matrix[375] lower · Q9ProfileRows.opposite_degree(true, 4) [equality, right ≤ left]
  ⟨[(52, -3), (84, 1), (162, 1), (180, 1), (185, 1), (211, 1)], 0⟩,
  -- 146 matrix[377] upper · Q9ProfileRows.edge_target(true, 4, 0)
  ⟨[(53, -1), (176, 1)], 0⟩,
  -- 147 matrix[381] upper · Q9ProfileRows.edge_target(true, 4, 1)
  ⟨[(54, -1), (177, 1)], 0⟩,
  -- 148 matrix[392] lower · Q9ProfileRows.chosen_degree(true, 5) [equality, right ≤ left]
  ⟨[(21, -3), (85, 1), (180, 1), (181, 1), (182, 1), (183, 1)], 0⟩,
  -- 149 matrix[392] upper · Q9ProfileRows.chosen_degree(true, 5) [equality, left ≤ right]
  ⟨[(21, 3), (85, -1), (180, -1), (181, -1), (182, -1), (183, -1)], 0⟩,
  -- 150 matrix[393] lower · Q9ProfileRows.opposite_degree(true, 5) [equality, right ≤ left]
  ⟨[(53, -3), (85, 1), (166, 1), (176, 1), (189, 1), (215, 1)], 0⟩,
  -- 151 matrix[393] upper · Q9ProfileRows.opposite_degree(true, 5) [equality, left ≤ right]
  ⟨[(53, 3), (85, -1), (166, -1), (176, -1), (189, -1), (215, -1)], 0⟩,
  -- 152 matrix[410] lower · Q9ProfileRows.chosen_degree(true, 6) [equality, right ≤ left]
  ⟨[(22, -3), (86, 1), (184, 1), (185, 1), (186, 1), (187, 1)], 0⟩,
  -- 153 matrix[411] lower · Q9ProfileRows.opposite_degree(true, 6) [equality, right ≤ left]
  ⟨[(54, -3), (86, 1), (170, 1), (177, 1), (188, 1), (219, 1)], 0⟩,
  -- 154 matrix[411] upper · Q9ProfileRows.opposite_degree(true, 6) [equality, left ≤ right]
  ⟨[(54, 3), (86, -1), (170, -1), (177, -1), (188, -1), (219, -1)], 0⟩,
  -- 155 matrix[428] lower · Q9ProfileRows.chosen_degree(true, 7) [equality, right ≤ left]
  ⟨[(23, -3), (87, 1), (188, 1), (189, 1), (190, 1), (191, 1)], 0⟩,
  -- 156 matrix[429] lower · Q9ProfileRows.opposite_degree(true, 7) [equality, right ≤ left]
  ⟨[(55, -3), (87, 1), (174, 1), (181, 1), (184, 1), (223, 1)], 0⟩,
  -- 157 matrix[429] upper · Q9ProfileRows.opposite_degree(true, 7) [equality, left ≤ right]
  ⟨[(55, 3), (87, -1), (174, -1), (181, -1), (184, -1), (223, -1)], 0⟩,
  -- 158 matrix[438] upper · Q9ProfileRows.edge_source(true, 7, 2)
  ⟨[(23, -1), (190, 1)], 0⟩,
  -- 159 matrix[442] upper · Q9ProfileRows.edge_source(true, 7, 3)
  ⟨[(23, -1), (191, 1)], 0⟩,
  -- 160 matrix[446] upper · Q9ProfileRows.chosen_degree(true, 8) [equality, left ≤ right]
  ⟨[(24, 3), (88, -1), (192, -1), (193, -1), (194, -1), (195, -1)], 0⟩,
  -- 161 matrix[447] lower · Q9ProfileRows.opposite_degree(true, 8) [equality, right ≤ left]
  ⟨[(56, -3), (88, 1), (163, 1), (196, 1), (201, 1), (210, 1)], 0⟩,
  -- 162 matrix[464] lower · Q9ProfileRows.chosen_degree(true, 9) [equality, right ≤ left]
  ⟨[(25, -3), (89, 1), (196, 1), (197, 1), (198, 1), (199, 1)], 0⟩,
  -- 163 matrix[464] upper · Q9ProfileRows.chosen_degree(true, 9) [equality, left ≤ right]
  ⟨[(25, 3), (89, -1), (196, -1), (197, -1), (198, -1), (199, -1)], 0⟩,
  -- 164 matrix[465] lower · Q9ProfileRows.opposite_degree(true, 9) [equality, right ≤ left]
  ⟨[(57, -3), (89, 1), (167, 1), (192, 1), (205, 1), (214, 1)], 0⟩,
  -- 165 matrix[471] upper · Q9ProfileRows.edge_target(true, 9, 1)
  ⟨[(59, -1), (197, 1)], 0⟩,
  -- 166 matrix[475] upper · Q9ProfileRows.edge_target(true, 9, 2)
  ⟨[(61, -1), (198, 1)], 0⟩,
  -- 167 matrix[482] lower · Q9ProfileRows.chosen_degree(true, 10) [equality, right ≤ left]
  ⟨[(26, -3), (90, 1), (200, 1), (201, 1), (202, 1), (203, 1)], 0⟩,
  -- 168 matrix[482] upper · Q9ProfileRows.chosen_degree(true, 10) [equality, left ≤ right]
  ⟨[(26, 3), (90, -1), (200, -1), (201, -1), (202, -1), (203, -1)], 0⟩,
  -- 169 matrix[483] lower · Q9ProfileRows.opposite_degree(true, 10) [equality, right ≤ left]
  ⟨[(58, -3), (90, 1), (171, 1), (193, 1), (204, 1), (218, 1)], 0⟩,
  -- 170 matrix[485] upper · Q9ProfileRows.edge_target(true, 10, 0)
  ⟨[(59, -1), (200, 1)], 0⟩,
  -- 171 matrix[493] upper · Q9ProfileRows.edge_target(true, 10, 2)
  ⟨[(62, -1), (202, 1)], 0⟩,
  -- 172 matrix[500] lower · Q9ProfileRows.chosen_degree(true, 11) [equality, right ≤ left]
  ⟨[(27, -3), (91, 1), (204, 1), (205, 1), (206, 1), (207, 1)], 0⟩,
  -- 173 matrix[501] upper · Q9ProfileRows.opposite_degree(true, 11) [equality, left ≤ right]
  ⟨[(59, 3), (91, -1), (175, -1), (197, -1), (200, -1), (222, -1)], 0⟩,
  -- 174 matrix[510] upper · Q9ProfileRows.edge_source(true, 11, 2)
  ⟨[(27, -1), (206, 1)], 0⟩,
  -- 175 matrix[518] upper · Q9ProfileRows.chosen_degree(true, 12) [equality, left ≤ right]
  ⟨[(28, 3), (92, -1), (208, -1), (209, -1), (210, -1), (211, -1)], 0⟩,
  -- 176 matrix[519] lower · Q9ProfileRows.opposite_degree(true, 12) [equality, right ≤ left]
  ⟨[(60, -3), (92, 1), (179, 1), (194, 1), (212, 1), (217, 1)], 0⟩,
  -- 177 matrix[521] upper · Q9ProfileRows.edge_target(true, 12, 0)
  ⟨[(61, -1), (208, 1)], 0⟩,
  -- 178 matrix[525] upper · Q9ProfileRows.edge_target(true, 12, 1)
  ⟨[(62, -1), (209, 1)], 0⟩,
  -- 179 matrix[536] lower · Q9ProfileRows.chosen_degree(true, 13) [equality, right ≤ left]
  ⟨[(29, -3), (93, 1), (212, 1), (213, 1), (214, 1), (215, 1)], 0⟩,
  -- 180 matrix[536] upper · Q9ProfileRows.chosen_degree(true, 13) [equality, left ≤ right]
  ⟨[(29, 3), (93, -1), (212, -1), (213, -1), (214, -1), (215, -1)], 0⟩,
  -- 181 matrix[537] lower · Q9ProfileRows.opposite_degree(true, 13) [equality, right ≤ left]
  ⟨[(61, -3), (93, 1), (183, 1), (198, 1), (208, 1), (221, 1)], 0⟩,
  -- 182 matrix[537] upper · Q9ProfileRows.opposite_degree(true, 13) [equality, left ≤ right]
  ⟨[(61, 3), (93, -1), (183, -1), (198, -1), (208, -1), (221, -1)], 0⟩,
  -- 183 matrix[554] lower · Q9ProfileRows.chosen_degree(true, 14) [equality, right ≤ left]
  ⟨[(30, -3), (94, 1), (216, 1), (217, 1), (218, 1), (219, 1)], 0⟩,
  -- 184 matrix[555] upper · Q9ProfileRows.opposite_degree(true, 14) [equality, left ≤ right]
  ⟨[(62, 3), (94, -1), (187, -1), (202, -1), (209, -1), (220, -1)], 0⟩,
  -- 185 matrix[572] lower · Q9ProfileRows.chosen_degree(true, 15) [equality, right ≤ left]
  ⟨[(31, -3), (95, 1), (220, 1), (221, 1), (222, 1), (223, 1)], 0⟩,
  -- 186 matrix[573] upper · Q9ProfileRows.opposite_degree(true, 15) [equality, left ≤ right]
  ⟨[(63, 3), (95, -1), (191, -1), (206, -1), (213, -1), (216, -1)], 0⟩,
  -- 187 matrix[587] upper · Q9ProfileRows.edge_target(true, 15, 3)
  ⟨[(55, -1), (223, 1)], 0⟩,
  -- 188 matrix[590] lower · Q9ProfileRows.direction_sum() [equality, right ≤ left]
  ⟨[(224, -1), (225, -1)], -43⟩,
  -- 189 matrix[591] upper · Q9ProfileRows.total_cap(0)
  ⟨[(0, 1), (16, 1), (32, 1), (48, 1)], 17⟩,
  -- 190 matrix[592] upper · Q9ProfileRows.exposed_joint_cap(true, 0)
  ⟨[(0, 2), (16, 2), (32, 1), (48, 1)], 29⟩,
  -- 191 matrix[594] upper · Q9ProfileRows.total_cap(1)
  ⟨[(1, 1), (17, 1), (33, 1), (49, 1)], 17⟩,
  -- 192 matrix[597] upper · Q9ProfileRows.total_cap(2)
  ⟨[(2, 1), (18, 1), (34, 1), (50, 1)], 17⟩,
  -- 193 matrix[601] upper · Q9ProfileRows.mixed_one_hot(3) [equality, left ≤ right]
  ⟨[(226, 1), (227, 1), (228, 1), (229, 1), (230, 1), (231, 1), (232, 1), (233, 1), (234, 1), (235, 1)], 1⟩,
  -- 194 matrix[602] upper · Q9ProfileRows.mixed_chosen(false, 3) [equality, left ≤ right]
  ⟨[(3, 1), (226, -1), (227, -1), (228, -1), (229, -1), (230, -1), (231, -2), (232, -2), (233, -3), (234, -4), (235, -5)], 0⟩,
  -- 195 matrix[603] upper · Q9ProfileRows.mixed_chosen(true, 3) [equality, left ≤ right]
  ⟨[(19, 1), (226, -1), (227, -2), (228, -3), (229, -4), (230, -5), (231, -1), (232, -2), (233, -1), (234, -1), (235, -1)], 0⟩,
  -- 196 matrix[604] upper · Q9ProfileRows.mixed_opposite_cap(3)
  ⟨[(35, 1), (51, 1), (226, -15), (227, -14), (228, -13), (229, -11), (230, -9), (231, -14), (232, -13), (233, -13), (234, -11), (235, -9)], 0⟩,
  -- 197 matrix[605] upper · Q9ProfileRows.total_cap(4)
  ⟨[(4, 1), (20, 1), (36, 1), (52, 1)], 17⟩,
  -- 198 matrix[609] upper · Q9ProfileRows.mixed_one_hot(5) [equality, left ≤ right]
  ⟨[(236, 1), (237, 1), (238, 1), (239, 1), (240, 1), (241, 1), (242, 1), (243, 1), (244, 1), (245, 1)], 1⟩,
  -- 199 matrix[610] upper · Q9ProfileRows.mixed_chosen(false, 5) [equality, left ≤ right]
  ⟨[(5, 1), (236, -1), (237, -1), (238, -1), (239, -1), (240, -1), (241, -2), (242, -2), (243, -3), (244, -4), (245, -5)], 0⟩,
  -- 200 matrix[611] upper · Q9ProfileRows.mixed_chosen(true, 5) [equality, left ≤ right]
  ⟨[(21, 1), (236, -1), (237, -2), (238, -3), (239, -4), (240, -5), (241, -1), (242, -2), (243, -1), (244, -1), (245, -1)], 0⟩,
  -- 201 matrix[612] upper · Q9ProfileRows.mixed_opposite_cap(5)
  ⟨[(37, 1), (53, 1), (236, -15), (237, -14), (238, -13), (239, -11), (240, -9), (241, -14), (242, -13), (243, -13), (244, -11), (245, -9)], 0⟩,
  -- 202 matrix[614] upper · Q9ProfileRows.mixed_one_hot(6) [equality, left ≤ right]
  ⟨[(246, 1), (247, 1), (248, 1), (249, 1), (250, 1), (251, 1), (252, 1), (253, 1), (254, 1), (255, 1)], 1⟩,
  -- 203 matrix[615] upper · Q9ProfileRows.mixed_chosen(false, 6) [equality, left ≤ right]
  ⟨[(6, 1), (246, -1), (247, -1), (248, -1), (249, -1), (250, -1), (251, -2), (252, -2), (253, -3), (254, -4), (255, -5)], 0⟩,
  -- 204 matrix[616] upper · Q9ProfileRows.mixed_chosen(true, 6) [equality, left ≤ right]
  ⟨[(22, 1), (246, -1), (247, -2), (248, -3), (249, -4), (250, -5), (251, -1), (252, -2), (253, -1), (254, -1), (255, -1)], 0⟩,
  -- 205 matrix[617] upper · Q9ProfileRows.mixed_opposite_cap(6)
  ⟨[(38, 1), (54, 1), (246, -15), (247, -14), (248, -13), (249, -11), (250, -9), (251, -14), (252, -13), (253, -13), (254, -11), (255, -9)], 0⟩,
  -- 206 matrix[618] upper · Q9ProfileRows.total_cap(7)
  ⟨[(7, 1), (23, 1), (39, 1), (55, 1)], 17⟩,
  -- 207 matrix[619] upper · Q9ProfileRows.exposed_joint_cap(false, 7)
  ⟨[(7, 2), (23, 2), (39, 1), (55, 1)], 29⟩,
  -- 208 matrix[622] upper · Q9ProfileRows.mixed_one_hot(8) [equality, left ≤ right]
  ⟨[(256, 1), (257, 1), (258, 1), (259, 1), (260, 1), (261, 1), (262, 1), (263, 1), (264, 1), (265, 1)], 1⟩,
  -- 209 matrix[623] upper · Q9ProfileRows.mixed_chosen(false, 8) [equality, left ≤ right]
  ⟨[(8, 1), (256, -1), (257, -1), (258, -1), (259, -1), (260, -1), (261, -2), (262, -2), (263, -3), (264, -4), (265, -5)], 0⟩,
  -- 210 matrix[624] upper · Q9ProfileRows.mixed_chosen(true, 8) [equality, left ≤ right]
  ⟨[(24, 1), (256, -1), (257, -2), (258, -3), (259, -4), (260, -5), (261, -1), (262, -2), (263, -1), (264, -1), (265, -1)], 0⟩,
  -- 211 matrix[625] upper · Q9ProfileRows.mixed_opposite_cap(8)
  ⟨[(40, 1), (56, 1), (256, -15), (257, -14), (258, -13), (259, -11), (260, -9), (261, -14), (262, -13), (263, -13), (264, -11), (265, -9)], 0⟩,
  -- 212 matrix[626] upper · Q9ProfileRows.total_cap(9)
  ⟨[(9, 1), (25, 1), (41, 1), (57, 1)], 17⟩,
  -- 213 matrix[627] upper · Q9ProfileRows.exposed_joint_cap(true, 9)
  ⟨[(9, 2), (25, 2), (41, 1), (57, 1)], 29⟩,
  -- 214 matrix[629] upper · Q9ProfileRows.total_cap(10)
  ⟨[(10, 1), (26, 1), (42, 1), (58, 1)], 17⟩,
  -- 215 matrix[633] upper · Q9ProfileRows.mixed_one_hot(11) [equality, left ≤ right]
  ⟨[(266, 1), (267, 1), (268, 1), (269, 1), (270, 1), (271, 1), (272, 1), (273, 1), (274, 1), (275, 1)], 1⟩,
  -- 216 matrix[634] upper · Q9ProfileRows.mixed_chosen(false, 11) [equality, left ≤ right]
  ⟨[(11, 1), (266, -1), (267, -1), (268, -1), (269, -1), (270, -1), (271, -2), (272, -2), (273, -3), (274, -4), (275, -5)], 0⟩,
  -- 217 matrix[635] upper · Q9ProfileRows.mixed_chosen(true, 11) [equality, left ≤ right]
  ⟨[(27, 1), (266, -1), (267, -2), (268, -3), (269, -4), (270, -5), (271, -1), (272, -2), (273, -1), (274, -1), (275, -1)], 0⟩,
  -- 218 matrix[636] upper · Q9ProfileRows.mixed_opposite_cap(11)
  ⟨[(43, 1), (59, 1), (266, -15), (267, -14), (268, -13), (269, -11), (270, -9), (271, -14), (272, -13), (273, -13), (274, -11), (275, -9)], 0⟩,
  -- 219 matrix[637] upper · Q9ProfileRows.total_cap(12)
  ⟨[(12, 1), (28, 1), (44, 1), (60, 1)], 17⟩,
  -- 220 matrix[638] upper · Q9ProfileRows.exposed_joint_cap(true, 12)
  ⟨[(12, 2), (28, 2), (44, 1), (60, 1)], 29⟩,
  -- 221 matrix[641] upper · Q9ProfileRows.mixed_one_hot(13) [equality, left ≤ right]
  ⟨[(276, 1), (277, 1), (278, 1), (279, 1), (280, 1), (281, 1), (282, 1), (283, 1), (284, 1), (285, 1)], 1⟩,
  -- 222 matrix[642] upper · Q9ProfileRows.mixed_chosen(false, 13) [equality, left ≤ right]
  ⟨[(13, 1), (276, -1), (277, -1), (278, -1), (279, -1), (280, -1), (281, -2), (282, -2), (283, -3), (284, -4), (285, -5)], 0⟩,
  -- 223 matrix[643] upper · Q9ProfileRows.mixed_chosen(true, 13) [equality, left ≤ right]
  ⟨[(29, 1), (276, -1), (277, -2), (278, -3), (279, -4), (280, -5), (281, -1), (282, -2), (283, -1), (284, -1), (285, -1)], 0⟩,
  -- 224 matrix[644] upper · Q9ProfileRows.mixed_opposite_cap(13)
  ⟨[(45, 1), (61, 1), (276, -15), (277, -14), (278, -13), (279, -11), (280, -9), (281, -14), (282, -13), (283, -13), (284, -11), (285, -9)], 0⟩,
  -- 225 matrix[646] upper · Q9ProfileRows.mixed_one_hot(14) [equality, left ≤ right]
  ⟨[(286, 1), (287, 1), (288, 1), (289, 1), (290, 1), (291, 1), (292, 1), (293, 1), (294, 1), (295, 1)], 1⟩,
  -- 226 matrix[647] upper · Q9ProfileRows.mixed_chosen(false, 14) [equality, left ≤ right]
  ⟨[(14, 1), (286, -1), (287, -1), (288, -1), (289, -1), (290, -1), (291, -2), (292, -2), (293, -3), (294, -4), (295, -5)], 0⟩,
  -- 227 matrix[648] upper · Q9ProfileRows.mixed_chosen(true, 14) [equality, left ≤ right]
  ⟨[(30, 1), (286, -1), (287, -2), (288, -3), (289, -4), (290, -5), (291, -1), (292, -2), (293, -1), (294, -1), (295, -1)], 0⟩,
  -- 228 matrix[649] upper · Q9ProfileRows.mixed_opposite_cap(14)
  ⟨[(46, 1), (62, 1), (286, -15), (287, -14), (288, -13), (289, -11), (290, -9), (291, -14), (292, -13), (293, -13), (294, -11), (295, -9)], 0⟩,
  -- 229 matrix[651] upper · Q9ProfileRows.mixed_one_hot(15) [equality, left ≤ right]
  ⟨[(296, 1), (297, 1), (298, 1), (299, 1), (300, 1), (301, 1), (302, 1), (303, 1), (304, 1), (305, 1)], 1⟩,
  -- 230 matrix[652] upper · Q9ProfileRows.mixed_chosen(false, 15) [equality, left ≤ right]
  ⟨[(15, 1), (296, -1), (297, -1), (298, -1), (299, -1), (300, -1), (301, -2), (302, -2), (303, -3), (304, -4), (305, -5)], 0⟩,
  -- 231 matrix[653] upper · Q9ProfileRows.mixed_chosen(true, 15) [equality, left ≤ right]
  ⟨[(31, 1), (296, -1), (297, -2), (298, -3), (299, -4), (300, -5), (301, -1), (302, -2), (303, -1), (304, -1), (305, -1)], 0⟩,
  -- 232 matrix[654] upper · Q9ProfileRows.mixed_opposite_cap(15)
  ⟨[(47, 1), (63, 1), (296, -15), (297, -14), (298, -13), (299, -11), (300, -9), (301, -14), (302, -13), (303, -13), (304, -11), (305, -9)], 0⟩,
  -- 233 matrix[658] upper · Q9ProfileRows.exposure_link(false, 7, 3)
  ⟨[(300, 1), (306, -1)], 0⟩,
  -- 234 matrix[659] upper · Q9ProfileRows.exposure_cap(false, 7)
  ⟨[(7, 1), (306, 6)], 14⟩,
  -- 235 matrix[662] upper · Q9ProfileRows.exposure_link(true, 1, 1)
  ⟨[(235, 1), (308, -1)], 0⟩,
  -- 236 matrix[663] upper · Q9ProfileRows.exposure_link(true, 1, 2)
  ⟨[(245, 1), (308, -1)], 0⟩,
  -- 237 matrix[664] upper · Q9ProfileRows.exposure_cap(true, 1)
  ⟨[(17, 1), (308, 6)], 14⟩,
  -- 238 matrix[665] upper · Q9ProfileRows.exposure_link(true, 2, 0)
  ⟨[(235, 1), (309, -1)], 0⟩,
  -- 239 matrix[666] upper · Q9ProfileRows.exposure_link(true, 2, 2)
  ⟨[(255, 1), (309, -1)], 0⟩,
  -- 240 matrix[667] upper · Q9ProfileRows.exposure_cap(true, 2)
  ⟨[(18, 1), (309, 6)], 14⟩,
  -- 241 matrix[668] upper · Q9ProfileRows.exposure_link(true, 4, 0)
  ⟨[(245, 1), (310, -1)], 0⟩,
  -- 242 matrix[669] upper · Q9ProfileRows.exposure_link(true, 4, 1)
  ⟨[(255, 1), (310, -1)], 0⟩,
  -- 243 matrix[670] upper · Q9ProfileRows.exposure_cap(true, 4)
  ⟨[(20, 1), (310, 6)], 14⟩,
  -- 244 matrix[672] upper · Q9ProfileRows.exposure_link(true, 9, 1)
  ⟨[(275, 1), (311, -1)], 0⟩,
  -- 245 matrix[673] upper · Q9ProfileRows.exposure_link(true, 9, 2)
  ⟨[(285, 1), (311, -1)], 0⟩,
  -- 246 matrix[674] upper · Q9ProfileRows.exposure_cap(true, 9)
  ⟨[(25, 1), (311, 6)], 14⟩,
  -- 247 matrix[676] upper · Q9ProfileRows.exposure_link(true, 10, 0)
  ⟨[(275, 1), (312, -1)], 0⟩,
  -- 248 matrix[677] upper · Q9ProfileRows.exposure_link(true, 10, 2)
  ⟨[(295, 1), (312, -1)], 0⟩,
  -- 249 matrix[678] upper · Q9ProfileRows.exposure_cap(true, 10)
  ⟨[(26, 1), (312, 6)], 14⟩,
  -- 250 matrix[680] upper · Q9ProfileRows.exposure_link(true, 12, 0)
  ⟨[(285, 1), (313, -1)], 0⟩,
  -- 251 matrix[681] upper · Q9ProfileRows.exposure_link(true, 12, 1)
  ⟨[(295, 1), (313, -1)], 0⟩,
  -- 252 matrix[682] upper · Q9ProfileRows.exposure_cap(true, 12)
  ⟨[(28, 1), (313, 6)], 14⟩,
  -- 253 matrix[690] upper · Q9ProfileRows.midpoint_caps.2(7, 1, 5, 1, 2)
  ⟨[(1, 2), (5, 2), (7, 2), (17, 2), (21, 2), (23, 2), (33, 1), (37, 1), (39, 1), (49, 1), (53, 1), (55, 1)], 76⟩,
  -- 254 matrix[692] upper · Q9ProfileRows.midpoint_caps.2(7, 2, 6, 0, 2)
  ⟨[(2, 2), (6, 2), (7, 2), (18, 2), (22, 2), (23, 2), (34, 1), (38, 1), (39, 1), (50, 1), (54, 1), (55, 1)], 76⟩,
  -- 255 matrix[694] upper · Q9ProfileRows.midpoint_caps.2(7, 4, 6, 0, 1)
  ⟨[(4, 2), (6, 2), (7, 2), (20, 2), (22, 2), (23, 2), (36, 1), (38, 1), (39, 1), (52, 1), (54, 1), (55, 1)], 76⟩,
  -- 256 matrix[781] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 7, 0)
  ⟨[(7, 1), (54, 1)], 16⟩,
  -- 257 matrix[784] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 7, 1)
  ⟨[(7, 1), (53, 1)], 16⟩,
  -- 258 matrix[787] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 7, 2)
  ⟨[(7, 1), (51, 1)], 16⟩,
  -- 259 matrix[790] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 7, 3)
  ⟨[(7, 1), (63, 1)], 16⟩,
  -- 260 matrix[888] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 3)
  ⟨[(51, 1), (226, -9), (227, -9), (228, -9), (229, -9), (230, -9), (231, -8), (232, -8), (233, -7), (234, -3), (235, -3)], 0⟩,
  -- 261 matrix[890] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 3)
  ⟨[(35, 2), (67, -1), (235, 32)], 32⟩,
  -- 262 matrix[891] upper · Q9ProfileRows.mixed_free_selector(false, 5)
  ⟨[(5, -3), (69, 1), (245, 3)], 0⟩,
  -- 263 matrix[892] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 5)
  ⟨[(53, 1), (236, -9), (237, -9), (238, -9), (239, -9), (240, -9), (241, -8), (242, -8), (243, -7), (244, -3), (245, -3)], 0⟩,
  -- 264 matrix[894] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 5)
  ⟨[(37, 2), (69, -1), (245, 32)], 32⟩,
  -- 265 matrix[896] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 6)
  ⟨[(54, 1), (246, -9), (247, -9), (248, -9), (249, -9), (250, -9), (251, -8), (252, -8), (253, -7), (254, -3), (255, -3)], 0⟩,
  -- 266 matrix[899] upper · Q9ProfileRows.mixed_free_selector(false, 8)
  ⟨[(8, -3), (72, 1), (265, 3)], 0⟩,
  -- 267 matrix[900] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 8)
  ⟨[(56, 1), (256, -9), (257, -9), (258, -9), (259, -9), (260, -9), (261, -8), (262, -8), (263, -7), (264, -3), (265, -3)], 0⟩,
  -- 268 matrix[904] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 11)
  ⟨[(59, 1), (266, -9), (267, -9), (268, -9), (269, -9), (270, -9), (271, -8), (272, -8), (273, -7), (274, -3), (275, -3)], 0⟩,
  -- 269 matrix[906] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 11)
  ⟨[(43, 2), (75, -1), (275, 32)], 32⟩,
  -- 270 matrix[908] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 13)
  ⟨[(61, 1), (276, -9), (277, -9), (278, -9), (279, -9), (280, -9), (281, -8), (282, -8), (283, -7), (284, -3), (285, -3)], 0⟩,
  -- 271 matrix[912] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 14)
  ⟨[(62, 1), (286, -9), (287, -9), (288, -9), (289, -9), (290, -9), (291, -8), (292, -8), (293, -7), (294, -3), (295, -3)], 0⟩,
  -- 272 matrix[916] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 15)
  ⟨[(63, 1), (296, -9), (297, -9), (298, -9), (299, -9), (300, -9), (301, -8), (302, -8), (303, -7), (304, -3), (305, -3)], 0⟩,
  -- 273 matrix[918] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 15)
  ⟨[(47, 2), (79, -1), (305, 32)], 32⟩,
  -- 274 matrix[920] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.2(false, 7, 0)
  ⟨[(7, 2), (39, 1), (55, 2)], 29⟩,
  -- 275 matrix[927] upper · Q9ProfileRows.edge_overlap(true, 0, 2)
  ⟨[(16, 1), (52, 1), (162, -1)], 16⟩,
  -- 276 matrix[930] upper · Q9ProfileRows.edge_overlap(true, 0, 3)
  ⟨[(16, 1), (56, 1), (163, -1)], 16⟩,
  -- 277 matrix[933] upper · Q9ProfileRows.edge_overlap(true, 1, 0)
  ⟨[(17, 1), (48, 1), (164, -1)], 16⟩,
  -- 278 matrix[948] upper · Q9ProfileRows.edge_overlap(true, 2, 1)
  ⟨[(18, 1), (48, 1), (169, -1)], 16⟩,
  -- 279 matrix[975] upper · Q9ProfileRows.edge_overlap(true, 4, 2)
  ⟨[(20, 1), (48, 1), (178, -1)], 16⟩,
  -- 280 matrix[1029] upper · Q9ProfileRows.edge_overlap(true, 9, 0)
  ⟨[(25, 1), (56, 1), (196, -1)], 16⟩,
  -- 281 matrix[1044] upper · Q9ProfileRows.edge_overlap(true, 10, 1)
  ⟨[(26, 1), (56, 1), (201, -1)], 16⟩,
  -- 282 matrix[1071] upper · Q9ProfileRows.edge_overlap(true, 12, 2)
  ⟨[(28, 1), (56, 1), (210, -1)], 16⟩,
  -- 283 matrix[1074] upper · Q9ProfileRows.edge_overlap(true, 12, 3)
  ⟨[(28, 1), (52, 1), (211, -1)], 16⟩,
  -- 284 matrix[1125] upper · Q9ProfileRows.mixed_free_selector(true, 8)
  ⟨[(24, -3), (88, 1), (260, 3)], 0⟩,
  -- 285 matrix[1128] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 8)
  ⟨[(56, 2), (88, -1), (260, 32)], 32⟩,
  -- 286 matrix[1129] upper · Q9ProfileRows.mixed_free_selector(true, 11)
  ⟨[(27, -3), (91, 1), (270, 3)], 0⟩,
  -- 287 matrix[1132] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 11)
  ⟨[(59, 2), (91, -1), (270, 32)], 32⟩,
  -- 288 matrix[1133] upper · Q9ProfileRows.mixed_free_selector(true, 13)
  ⟨[(29, -3), (93, 1), (280, 3)], 0⟩,
  -- 289 matrix[1136] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 13)
  ⟨[(61, 2), (93, -1), (280, 32)], 32⟩,
  -- 290 matrix[1140] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 14)
  ⟨[(62, 2), (94, -1), (290, 32)], 32⟩,
  -- 291 matrix[1141] upper · Q9ProfileRows.mixed_free_selector(true, 15)
  ⟨[(31, -3), (95, 1), (300, 3)], 0⟩,
  -- 292 matrix[1146] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.1(true, 0, 3)
  ⟨[(16, 5), (80, 1)], 74⟩,
  -- 293 matrix[1160] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.2(true, 10, 0)
  ⟨[(26, 2), (42, 2), (58, 1)], 29⟩,
  -- 294 matrix[1162] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.2(true, 12, 0)
  ⟨[(28, 2), (44, 2), (60, 1)], 29⟩,
  -- 295 root lower column 8 · Q9ProfileRows.chosen_lower_mixed for .chosen false 8
  ⟨[(8, -1)], -1⟩,
  -- 296 root lower column 19 · Q9ProfileRows.chosen_lower_mixed for .chosen true 3
  ⟨[(19, -1)], -1⟩,
  -- 297 root lower column 21 · Q9ProfileRows.chosen_lower_mixed for .chosen true 5
  ⟨[(21, -1)], -1⟩,
  -- 298 root lower column 22 · Q9ProfileRows.chosen_lower_mixed for .chosen true 6
  ⟨[(22, -1)], -1⟩,
  -- 299 root lower column 31 · Q9ProfileRows.chosen_lower_mixed for .chosen true 15
  ⟨[(31, -1)], -1⟩,
  -- 300 root lower column 32 · Q9ProfileRows.eval_nonneg for .opposite false 0
  ⟨[(32, -1)], 0⟩,
  -- 301 root lower column 33 · Q9ProfileRows.eval_nonneg for .opposite false 1
  ⟨[(33, -1)], 0⟩,
  -- 302 root lower column 34 · Q9ProfileRows.eval_nonneg for .opposite false 2
  ⟨[(34, -1)], 0⟩,
  -- 303 root lower column 36 · Q9ProfileRows.eval_nonneg for .opposite false 4
  ⟨[(36, -1)], 0⟩,
  -- 304 root lower column 41 · Q9ProfileRows.eval_nonneg for .opposite false 9
  ⟨[(41, -1)], 0⟩,
  -- 305 root lower column 42 · Q9ProfileRows.eval_nonneg for .opposite false 10
  ⟨[(42, -1)], 0⟩,
  -- 306 root lower column 44 · Q9ProfileRows.eval_nonneg for .opposite false 12
  ⟨[(44, -1)], 0⟩,
  -- 307 root lower column 55 · Q9ProfileRows.eval_nonneg for .opposite true 7
  ⟨[(55, -1)], 0⟩,
  -- 308 root lower column 64 · Q9ProfileRows.eval_nonneg for .free false 0
  ⟨[(64, -1)], 0⟩,
  -- 309 root lower column 65 · Q9ProfileRows.eval_nonneg for .free false 1
  ⟨[(65, -1)], 0⟩,
  -- 310 root lower column 66 · Q9ProfileRows.eval_nonneg for .free false 2
  ⟨[(66, -1)], 0⟩,
  -- 311 root lower column 68 · Q9ProfileRows.eval_nonneg for .free false 4
  ⟨[(68, -1)], 0⟩,
  -- 312 root lower column 73 · Q9ProfileRows.eval_nonneg for .free false 9
  ⟨[(73, -1)], 0⟩,
  -- 313 root lower column 74 · Q9ProfileRows.eval_nonneg for .free false 10
  ⟨[(74, -1)], 0⟩,
  -- 314 root lower column 76 · Q9ProfileRows.eval_nonneg for .free false 12
  ⟨[(76, -1)], 0⟩,
  -- 315 root lower column 103 · Q9ProfileRows.eval_nonneg for .edge false 1 3
  ⟨[(103, -1)], 0⟩,
  -- 316 root lower column 107 · Q9ProfileRows.eval_nonneg for .edge false 2 3
  ⟨[(107, -1)], 0⟩,
  -- 317 root lower column 108 · Q9ProfileRows.eval_nonneg for .edge false 3 0
  ⟨[(108, -1)], 0⟩,
  -- 318 root lower column 109 · Q9ProfileRows.eval_nonneg for .edge false 3 1
  ⟨[(109, -1)], 0⟩,
  -- 319 root lower column 115 · Q9ProfileRows.eval_nonneg for .edge false 4 3
  ⟨[(115, -1)], 0⟩,
  -- 320 root lower column 116 · Q9ProfileRows.eval_nonneg for .edge false 5 0
  ⟨[(116, -1)], 0⟩,
  -- 321 root lower column 117 · Q9ProfileRows.eval_nonneg for .edge false 5 1
  ⟨[(117, -1)], 0⟩,
  -- 322 root lower column 118 · Q9ProfileRows.eval_nonneg for .edge false 5 2
  ⟨[(118, -1)], 0⟩,
  -- 323 root lower column 131 · Q9ProfileRows.eval_nonneg for .edge false 8 3
  ⟨[(131, -1)], 0⟩,
  -- 324 root lower column 135 · Q9ProfileRows.eval_nonneg for .edge false 9 3
  ⟨[(135, -1)], 0⟩,
  -- 325 root lower column 139 · Q9ProfileRows.eval_nonneg for .edge false 10 3
  ⟨[(139, -1)], 0⟩,
  -- 326 root lower column 140 · Q9ProfileRows.eval_nonneg for .edge false 11 0
  ⟨[(140, -1)], 0⟩,
  -- 327 root lower column 141 · Q9ProfileRows.eval_nonneg for .edge false 11 1
  ⟨[(141, -1)], 0⟩,
  -- 328 root lower column 143 · Q9ProfileRows.eval_nonneg for .edge false 11 3
  ⟨[(143, -1)], 0⟩,
  -- 329 root lower column 147 · Q9ProfileRows.eval_nonneg for .edge false 12 3
  ⟨[(147, -1)], 0⟩,
  -- 330 root lower column 148 · Q9ProfileRows.eval_nonneg for .edge false 13 0
  ⟨[(148, -1)], 0⟩,
  -- 331 root lower column 150 · Q9ProfileRows.eval_nonneg for .edge false 13 2
  ⟨[(150, -1)], 0⟩,
  -- 332 root lower column 151 · Q9ProfileRows.eval_nonneg for .edge false 13 3
  ⟨[(151, -1)], 0⟩,
  -- 333 root lower column 159 · Q9ProfileRows.eval_nonneg for .edge false 15 3
  ⟨[(159, -1)], 0⟩,
  -- 334 root lower column 164 · Q9ProfileRows.eval_nonneg for .edge true 1 0
  ⟨[(164, -1)], 0⟩,
  -- 335 root lower column 169 · Q9ProfileRows.eval_nonneg for .edge true 2 1
  ⟨[(169, -1)], 0⟩,
  -- 336 root lower column 172 · Q9ProfileRows.eval_nonneg for .edge true 3 0
  ⟨[(172, -1)], 0⟩,
  -- 337 root lower column 173 · Q9ProfileRows.eval_nonneg for .edge true 3 1
  ⟨[(173, -1)], 0⟩,
  -- 338 root lower column 174 · Q9ProfileRows.eval_nonneg for .edge true 3 2
  ⟨[(174, -1)], 0⟩,
  -- 339 root lower column 175 · Q9ProfileRows.eval_nonneg for .edge true 3 3
  ⟨[(175, -1)], 0⟩,
  -- 340 root lower column 178 · Q9ProfileRows.eval_nonneg for .edge true 4 2
  ⟨[(178, -1)], 0⟩,
  -- 341 root lower column 180 · Q9ProfileRows.eval_nonneg for .edge true 5 0
  ⟨[(180, -1)], 0⟩,
  -- 342 root lower column 181 · Q9ProfileRows.eval_nonneg for .edge true 5 1
  ⟨[(181, -1)], 0⟩,
  -- 343 root lower column 182 · Q9ProfileRows.eval_nonneg for .edge true 5 2
  ⟨[(182, -1)], 0⟩,
  -- 344 root lower column 183 · Q9ProfileRows.eval_nonneg for .edge true 5 3
  ⟨[(183, -1)], 0⟩,
  -- 345 root lower column 184 · Q9ProfileRows.eval_nonneg for .edge true 6 0
  ⟨[(184, -1)], 0⟩,
  -- 346 root lower column 185 · Q9ProfileRows.eval_nonneg for .edge true 6 1
  ⟨[(185, -1)], 0⟩,
  -- 347 root lower column 186 · Q9ProfileRows.eval_nonneg for .edge true 6 2
  ⟨[(186, -1)], 0⟩,
  -- 348 root lower column 187 · Q9ProfileRows.eval_nonneg for .edge true 6 3
  ⟨[(187, -1)], 0⟩,
  -- 349 root lower column 188 · Q9ProfileRows.eval_nonneg for .edge true 7 0
  ⟨[(188, -1)], 0⟩,
  -- 350 root lower column 189 · Q9ProfileRows.eval_nonneg for .edge true 7 1
  ⟨[(189, -1)], 0⟩,
  -- 351 root lower column 190 · Q9ProfileRows.eval_nonneg for .edge true 7 2
  ⟨[(190, -1)], 0⟩,
  -- 352 root lower column 194 · Q9ProfileRows.eval_nonneg for .edge true 8 2
  ⟨[(194, -1)], 0⟩,
  -- 353 root lower column 195 · Q9ProfileRows.eval_nonneg for .edge true 8 3
  ⟨[(195, -1)], 0⟩,
  -- 354 root lower column 199 · Q9ProfileRows.eval_nonneg for .edge true 9 3
  ⟨[(199, -1)], 0⟩,
  -- 355 root lower column 203 · Q9ProfileRows.eval_nonneg for .edge true 10 3
  ⟨[(203, -1)], 0⟩,
  -- 356 root lower column 204 · Q9ProfileRows.eval_nonneg for .edge true 11 0
  ⟨[(204, -1)], 0⟩,
  -- 357 root lower column 205 · Q9ProfileRows.eval_nonneg for .edge true 11 1
  ⟨[(205, -1)], 0⟩,
  -- 358 root lower column 207 · Q9ProfileRows.eval_nonneg for .edge true 11 3
  ⟨[(207, -1)], 0⟩,
  -- 359 root lower column 212 · Q9ProfileRows.eval_nonneg for .edge true 13 0
  ⟨[(212, -1)], 0⟩,
  -- 360 root lower column 214 · Q9ProfileRows.eval_nonneg for .edge true 13 2
  ⟨[(214, -1)], 0⟩,
  -- 361 root lower column 215 · Q9ProfileRows.eval_nonneg for .edge true 13 3
  ⟨[(215, -1)], 0⟩,
  -- 362 root lower column 217 · Q9ProfileRows.eval_nonneg for .edge true 14 1
  ⟨[(217, -1)], 0⟩,
  -- 363 root lower column 218 · Q9ProfileRows.eval_nonneg for .edge true 14 2
  ⟨[(218, -1)], 0⟩,
  -- 364 root lower column 219 · Q9ProfileRows.eval_nonneg for .edge true 14 3
  ⟨[(219, -1)], 0⟩,
  -- 365 root lower column 220 · Q9ProfileRows.eval_nonneg for .edge true 15 0
  ⟨[(220, -1)], 0⟩,
  -- 366 root lower column 221 · Q9ProfileRows.eval_nonneg for .edge true 15 1
  ⟨[(221, -1)], 0⟩,
  -- 367 root lower column 222 · Q9ProfileRows.eval_nonneg for .edge true 15 2
  ⟨[(222, -1)], 0⟩,
  -- 368 root lower column 223 · Q9ProfileRows.eval_nonneg for .edge true 15 3
  ⟨[(223, -1)], 0⟩,
  -- 369 root lower column 224 · Q9ProfileRows.direction_lower for .direction false
  ⟨[(224, -1)], -11⟩,
  -- 370 root lower column 226 · Q9ProfileRows.eval_nonneg for .mix 3 1 1
  ⟨[(226, -1)], 0⟩,
  -- 371 root lower column 227 · Q9ProfileRows.eval_nonneg for .mix 3 1 2
  ⟨[(227, -1)], 0⟩,
  -- 372 root lower column 228 · Q9ProfileRows.eval_nonneg for .mix 3 1 3
  ⟨[(228, -1)], 0⟩,
  -- 373 root lower column 229 · Q9ProfileRows.eval_nonneg for .mix 3 1 4
  ⟨[(229, -1)], 0⟩,
  -- 374 root lower column 231 · Q9ProfileRows.eval_nonneg for .mix 3 2 1
  ⟨[(231, -1)], 0⟩,
  -- 375 root lower column 232 · Q9ProfileRows.eval_nonneg for .mix 3 2 2
  ⟨[(232, -1)], 0⟩,
  -- 376 root lower column 233 · Q9ProfileRows.eval_nonneg for .mix 3 3 1
  ⟨[(233, -1)], 0⟩,
  -- 377 root lower column 234 · Q9ProfileRows.eval_nonneg for .mix 3 4 1
  ⟨[(234, -1)], 0⟩,
  -- 378 root lower column 236 · Q9ProfileRows.eval_nonneg for .mix 5 1 1
  ⟨[(236, -1)], 0⟩,
  -- 379 root lower column 237 · Q9ProfileRows.eval_nonneg for .mix 5 1 2
  ⟨[(237, -1)], 0⟩,
  -- 380 root lower column 238 · Q9ProfileRows.eval_nonneg for .mix 5 1 3
  ⟨[(238, -1)], 0⟩,
  -- 381 root lower column 239 · Q9ProfileRows.eval_nonneg for .mix 5 1 4
  ⟨[(239, -1)], 0⟩,
  -- 382 root lower column 241 · Q9ProfileRows.eval_nonneg for .mix 5 2 1
  ⟨[(241, -1)], 0⟩,
  -- 383 root lower column 242 · Q9ProfileRows.eval_nonneg for .mix 5 2 2
  ⟨[(242, -1)], 0⟩,
  -- 384 root lower column 243 · Q9ProfileRows.eval_nonneg for .mix 5 3 1
  ⟨[(243, -1)], 0⟩,
  -- 385 root lower column 244 · Q9ProfileRows.eval_nonneg for .mix 5 4 1
  ⟨[(244, -1)], 0⟩,
  -- 386 root lower column 246 · Q9ProfileRows.eval_nonneg for .mix 6 1 1
  ⟨[(246, -1)], 0⟩,
  -- 387 root lower column 247 · Q9ProfileRows.eval_nonneg for .mix 6 1 2
  ⟨[(247, -1)], 0⟩,
  -- 388 root lower column 248 · Q9ProfileRows.eval_nonneg for .mix 6 1 3
  ⟨[(248, -1)], 0⟩,
  -- 389 root lower column 249 · Q9ProfileRows.eval_nonneg for .mix 6 1 4
  ⟨[(249, -1)], 0⟩,
  -- 390 root lower column 251 · Q9ProfileRows.eval_nonneg for .mix 6 2 1
  ⟨[(251, -1)], 0⟩,
  -- 391 root lower column 252 · Q9ProfileRows.eval_nonneg for .mix 6 2 2
  ⟨[(252, -1)], 0⟩,
  -- 392 root lower column 253 · Q9ProfileRows.eval_nonneg for .mix 6 3 1
  ⟨[(253, -1)], 0⟩,
  -- 393 root lower column 254 · Q9ProfileRows.eval_nonneg for .mix 6 4 1
  ⟨[(254, -1)], 0⟩,
  -- 394 root lower column 256 · Q9ProfileRows.eval_nonneg for .mix 8 1 1
  ⟨[(256, -1)], 0⟩,
  -- 395 root lower column 257 · Q9ProfileRows.eval_nonneg for .mix 8 1 2
  ⟨[(257, -1)], 0⟩,
  -- 396 root lower column 258 · Q9ProfileRows.eval_nonneg for .mix 8 1 3
  ⟨[(258, -1)], 0⟩,
  -- 397 root lower column 259 · Q9ProfileRows.eval_nonneg for .mix 8 1 4
  ⟨[(259, -1)], 0⟩,
  -- 398 root lower column 261 · Q9ProfileRows.eval_nonneg for .mix 8 2 1
  ⟨[(261, -1)], 0⟩,
  -- 399 root lower column 262 · Q9ProfileRows.eval_nonneg for .mix 8 2 2
  ⟨[(262, -1)], 0⟩,
  -- 400 root lower column 263 · Q9ProfileRows.eval_nonneg for .mix 8 3 1
  ⟨[(263, -1)], 0⟩,
  -- 401 root lower column 264 · Q9ProfileRows.eval_nonneg for .mix 8 4 1
  ⟨[(264, -1)], 0⟩,
  -- 402 root lower column 265 · Q9ProfileRows.eval_nonneg for .mix 8 5 1
  ⟨[(265, -1)], 0⟩,
  -- 403 root lower column 266 · Q9ProfileRows.eval_nonneg for .mix 11 1 1
  ⟨[(266, -1)], 0⟩,
  -- 404 root lower column 267 · Q9ProfileRows.eval_nonneg for .mix 11 1 2
  ⟨[(267, -1)], 0⟩,
  -- 405 root lower column 268 · Q9ProfileRows.eval_nonneg for .mix 11 1 3
  ⟨[(268, -1)], 0⟩,
  -- 406 root lower column 269 · Q9ProfileRows.eval_nonneg for .mix 11 1 4
  ⟨[(269, -1)], 0⟩,
  -- 407 root lower column 271 · Q9ProfileRows.eval_nonneg for .mix 11 2 1
  ⟨[(271, -1)], 0⟩,
  -- 408 root lower column 272 · Q9ProfileRows.eval_nonneg for .mix 11 2 2
  ⟨[(272, -1)], 0⟩,
  -- 409 root lower column 273 · Q9ProfileRows.eval_nonneg for .mix 11 3 1
  ⟨[(273, -1)], 0⟩,
  -- 410 root lower column 274 · Q9ProfileRows.eval_nonneg for .mix 11 4 1
  ⟨[(274, -1)], 0⟩,
  -- 411 root lower column 276 · Q9ProfileRows.eval_nonneg for .mix 13 1 1
  ⟨[(276, -1)], 0⟩,
  -- 412 root lower column 277 · Q9ProfileRows.eval_nonneg for .mix 13 1 2
  ⟨[(277, -1)], 0⟩,
  -- 413 root lower column 278 · Q9ProfileRows.eval_nonneg for .mix 13 1 3
  ⟨[(278, -1)], 0⟩,
  -- 414 root lower column 279 · Q9ProfileRows.eval_nonneg for .mix 13 1 4
  ⟨[(279, -1)], 0⟩,
  -- 415 root lower column 280 · Q9ProfileRows.eval_nonneg for .mix 13 1 5
  ⟨[(280, -1)], 0⟩,
  -- 416 root lower column 281 · Q9ProfileRows.eval_nonneg for .mix 13 2 1
  ⟨[(281, -1)], 0⟩,
  -- 417 root lower column 282 · Q9ProfileRows.eval_nonneg for .mix 13 2 2
  ⟨[(282, -1)], 0⟩,
  -- 418 root lower column 283 · Q9ProfileRows.eval_nonneg for .mix 13 3 1
  ⟨[(283, -1)], 0⟩,
  -- 419 root lower column 284 · Q9ProfileRows.eval_nonneg for .mix 13 4 1
  ⟨[(284, -1)], 0⟩,
  -- 420 root lower column 286 · Q9ProfileRows.eval_nonneg for .mix 14 1 1
  ⟨[(286, -1)], 0⟩,
  -- 421 root lower column 287 · Q9ProfileRows.eval_nonneg for .mix 14 1 2
  ⟨[(287, -1)], 0⟩,
  -- 422 root lower column 288 · Q9ProfileRows.eval_nonneg for .mix 14 1 3
  ⟨[(288, -1)], 0⟩,
  -- 423 root lower column 289 · Q9ProfileRows.eval_nonneg for .mix 14 1 4
  ⟨[(289, -1)], 0⟩,
  -- 424 root lower column 291 · Q9ProfileRows.eval_nonneg for .mix 14 2 1
  ⟨[(291, -1)], 0⟩,
  -- 425 root lower column 292 · Q9ProfileRows.eval_nonneg for .mix 14 2 2
  ⟨[(292, -1)], 0⟩,
  -- 426 root lower column 293 · Q9ProfileRows.eval_nonneg for .mix 14 3 1
  ⟨[(293, -1)], 0⟩,
  -- 427 root lower column 294 · Q9ProfileRows.eval_nonneg for .mix 14 4 1
  ⟨[(294, -1)], 0⟩,
  -- 428 root lower column 296 · Q9ProfileRows.eval_nonneg for .mix 15 1 1
  ⟨[(296, -1)], 0⟩,
  -- 429 root lower column 297 · Q9ProfileRows.eval_nonneg for .mix 15 1 2
  ⟨[(297, -1)], 0⟩,
  -- 430 root lower column 298 · Q9ProfileRows.eval_nonneg for .mix 15 1 3
  ⟨[(298, -1)], 0⟩,
  -- 431 root lower column 299 · Q9ProfileRows.eval_nonneg for .mix 15 1 4
  ⟨[(299, -1)], 0⟩,
  -- 432 root lower column 301 · Q9ProfileRows.eval_nonneg for .mix 15 2 1
  ⟨[(301, -1)], 0⟩,
  -- 433 root lower column 302 · Q9ProfileRows.eval_nonneg for .mix 15 2 2
  ⟨[(302, -1)], 0⟩,
  -- 434 root lower column 303 · Q9ProfileRows.eval_nonneg for .mix 15 3 1
  ⟨[(303, -1)], 0⟩,
  -- 435 root lower column 304 · Q9ProfileRows.eval_nonneg for .mix 15 4 1
  ⟨[(304, -1)], 0⟩,
  -- 436 root upper column 0 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 0
  ⟨[(0, 1)], 0⟩,
  -- 437 root upper column 1 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 1
  ⟨[(1, 1)], 0⟩,
  -- 438 root upper column 2 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 2
  ⟨[(2, 1)], 0⟩,
  -- 439 root upper column 3 · Q9ProfileRows.chosen_upper_mixed for .chosen false 3
  ⟨[(3, 1)], 5⟩,
  -- 440 root upper column 4 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 4
  ⟨[(4, 1)], 0⟩,
  -- 441 root upper column 5 · Q9ProfileRows.chosen_upper_mixed for .chosen false 5
  ⟨[(5, 1)], 5⟩,
  -- 442 root upper column 9 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 9
  ⟨[(9, 1)], 0⟩,
  -- 443 root upper column 10 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 10
  ⟨[(10, 1)], 0⟩,
  -- 444 root upper column 12 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 12
  ⟨[(12, 1)], 0⟩,
  -- 445 root upper column 23 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 7
  ⟨[(23, 1)], 0⟩
]

private def node6 : Refutation 314 :=
  (.combination [
    (0, 7675668), (1, 15351336), (3, 9295286), (5, 9873864), (6, 1733589), (7, 589875),
    (8, 1079364), (9, 738309), (10, 1800084), (12, 589875), (14, 860127), (15, 270252),
    (16, 1939491), (18, 1598436), (19, 115812), (20, 2544399), (24, 809112), (25, 2066493),
    (26, 2792361), (32, 2407548), (33, 468057), (34, 2407548), (35, 738309), (38, 1328184),
    (39, 341055), (46, 2071641), (47, 1345773), (48, 1529832), (49, 402402), (52, 992277),
    (53, 676962), (54, 1397682), (56, 17589), (59, 607464), (60, 720720), (61, 1782495),
    (63, 1651650), (64, 1061775), (65, 3338478), (66, 3382236), (67, 4779918), (68, 725868),
    (70, 860127), (71, 270252), (73, 1939491), (75, 1598436), (76, 115812), (77, 2544399),
    (81, 809112), (82, 2066493), (83, 2792361), (88, 2407548), (89, 468057), (90, 2407548),
    (91, 738309), (93, 1328184), (94, 341055), (96, 725868), (100, 2071641), (101, 1345773),
    (102, 1529832), (103, 402402), (106, 992277), (107, 676962), (109, 1397682), (110, 17589),
    (113, 607464), (114, 725868), (115, 720720), (116, 1782495), (118, 867867), (119, 335907),
    (121, 2554695), (122, 1355211), (123, 1243242), (125, 3996135), (126, 6702696), (127, 4702698),
    (128, 198198), (129, 252252), (130, 126126), (132, 126126), (133, 198198), (135, 450450),
    (136, 648648), (138, 198198), (142, 126126), (143, 324324), (146, 324324), (147, 126126),
    (149, 126126), (150, 324324), (153, 324324), (156, 126126), (157, 198198), (160, 189189),
    (161, 9009), (164, 459459), (165, 450450), (166, 648648), (169, 198198), (173, 126126),
    (174, 324324), (177, 324324), (178, 126126), (180, 126126), (181, 324324), (184, 324324),
    (187, 126126), (188, 198198), (191, 450450), (192, 189189), (193, 34900866), (194, 5351346),
    (196, 5297292), (197, 5675670), (198, 89386011), (199, 12088791), (200, 7675668), (201, 2528955),
    (202, 5675670), (203, 88378290), (204, 11081070), (205, 7675668), (206, 2138994), (207, 89683308),
    (208, 9926631), (209, 7486479), (210, 3249675), (211, 4918914), (213, 73908135), (214, 7409295),
    (215, 5375970), (216, 2544345), (217, 5297292), (219, 5675670), (220, 85536451), (221, 12814659),
    (222, 8036886), (223, 1745172), (224, 5675670), (226, 73026954), (227, 11081070), (228, 7675668),
    (230, 89463231), (231, 10652499), (232, 7297290), (233, 2465892), (234, 80084862), (235, 8625474),
    (236, 8648640), (237, 3351348), (240, 6880302), (241, 509652), (242, 1231659), (244, 1042470),
    (245, 173745), (250, 3027024), (251, 504504), (265, 1795365), (268, 2185326), (270, 1453023),
    (272, 1889685), (273, 2338336), (275, 4324320), (276, 2236806), (278, 57915), (282, 173745),
    (283, 474903), (284, 648648), (285, 900900), (286, 648648), (287, 648648), (289, 8208),
    (290, 8208), (291, 120406), (292, 120406), (296, 648648), (303, 189189), (306, 226530),
    (307, 220095), (309, 226530), (310, 220095), (314, 589875), (315, 589875), (316, 589875),
    (317, 589875), (318, 589875), (319, 589875), (320, 589875), (321, 589875), (324, 589875),
    (326, 725868), (329, 589875), (330, 589875), (334, 589875), (338, 783783), (339, 727155),
    (340, 173745), (341, 900900), (342, 648648), (343, 459459), (346, 900900), (347, 459459),
    (348, 648648), (350, 459459), (351, 648648), (352, 648648), (354, 441441), (355, 189189),
    (356, 189189), (361, 900900), (362, 648648), (364, 900900), (365, 648648), (367, 648648),
    (368, 648648), (370, 252252), (375, 15528942), (376, 10382229), (377, 5235516), (378, 2617758),
    (379, 7764471), (380, 2617758), (382, 150579), (383, 17868708), (384, 12332034), (385, 6795360),
    (386, 3397680), (387, 11111958), (388, 5575284), (389, 4355208), (390, 6293430), (391, 10447866),
    (392, 6211062), (393, 1974258), (394, 987129), (395, 5223933), (396, 987129), (398, 2384811),
    (399, 5950530), (400, 3118905), (401, 287280), (403, 2975265), (404, 143640), (406, 5238135),
    (407, 2917530), (408, 17462302), (409, 11170588), (410, 4878874), (411, 332332), (412, 8731151),
    (413, 2439437), (415, 29029), (416, 15351336), (417, 7675668), (421, 8594586), (422, 918918),
    (423, 1837836), (424, 8054046), (425, 14393808), (426, 9562410), (427, 4731012), (428, 2365506),
    (429, 8444007), (430, 3612609), (431, 2494206), (432, 5720715), (433, 12540528), (434, 7243236),
    (435, 1945944), (437, 7266402), (438, 1969110), (439, 1992276), (440, 69498), (441, 2057949),
    (442, 9435426), (443, 9013290), (445, 7615608), (447, 10244538), (448, 9481347), (449, 9145440),
    (450, 2810808)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node6_checked : check (⟨[(279, 1)], 0⟩ :: ⟨[(280, 1)], 0⟩ :: ⟨[(224, 1)], 13⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 14⟩ :: rows) node6 = true :=
  by decide +kernel

private def node7 : Refutation 314 :=
  (.combination [
    (0, 22890194876), (3, 8400573008), (5, 9968155980), (6, 406762306), (7, 374303678), (8, 464779592),
    (9, 3059592180), (10, 1342627100), (11, 129240152), (14, 389374528), (15, 464779592), (16, 854154120),
    (17, 1504934250), (18, 1944032458), (19, 370775110), (20, 2055998786), (25, 3433895858), (26, 3481058598),
    (27, 129240152), (28, 168004390), (32, 671078880), (33, 2426808198), (34, 671078880), (38, 374303678),
    (39, 464779592), (40, 3059592180), (41, 1007087660), (42, 877847508), (45, 694772268), (46, 1725363582),
    (47, 1678200842), (49, 1716965080), (52, 2138431498), (55, 1054250400), (57, 877847508), (58, 503543830),
    (60, 4632211956), (61, 2220474608), (62, 1007087660), (63, 1716930778), (64, 1342627100), (65, 1678166540),
    (66, 6914954456), (67, 3433861556), (68, 1457128838), (70, 892918358), (71, 518614680), (73, 1357697950),
    (74, 526060682), (75, 3465214094), (77, 2984152814), (78, 557378918), (79, 53835088), (82, 3991274776),
    (83, 4038437516), (84, 183075240), (85, 129240152), (87, 38764238), (88, 1213386948), (89, 2411737348),
    (90, 1213386948), (91, 503543830), (93, 877847508), (95, 2556048350), (96, 450041178), (97, 824012420),
    (99, 748607356), (100, 2282742500), (101, 2235579760), (103, 2267671650), (106, 2641975328), (108, 402878438),
    (111, 374303678), (114, 450041178), (115, 4182503214), (116, 1755695016), (118, 763345770), (119, 389042092),
    (121, 1228125362), (123, 6464913278), (125, 2983820378), (126, 6237174456), (127, 4046229552), (128, 321475564),
    (129, 8464240), (130, 8464240), (132, 16928480), (133, 321475564), (135, 338404044), (136, 659879608),
    (137, 8464240), (138, 329939804), (142, 8464240), (143, 329939804), (146, 321475564), (150, 321475564),
    (153, 329939804), (156, 8464240), (157, 329939804), (159, 8464240), (160, 288006319), (161, 33469245),
    (164, 371873289), (165, 338404044), (166, 700403034), (168, 8464240), (169, 329939804), (173, 8464240),
    (174, 329939804), (177, 321475564), (181, 321475564), (184, 329939804), (187, 8464240), (188, 329939804),
    (189, 8464240), (191, 338404044), (192, 288006319), (193, 32745208448), (194, 5181438898), (196, 5036048964),
    (197, 5036048964), (198, 82392227688), (199, 9968155980), (200, 7201601148), (201, 2717712828), (202, 5010656244),
    (203, 87583040268), (204, 15260539440), (205, 7226993868), (206, 906422268), (207, 76475343348), (208, 7334613456),
    (209, 7226993868), (210, 3595560336), (211, 4434643606), (213, 67798100722), (214, 7815461588), (215, 5221962324),
    (216, 1962606346), (217, 4560719226), (218, 475329738), (219, 4560719226), (220, 80895689236), (221, 11928828648),
    (222, 7474538868), (223, 1764127820), (224, 4501469546), (225, 192246676), (226, 105159751204), (227, 17174049368),
    (228, 7226993868), (230, 81617786952), (231, 9295286124), (232, 7226993868), (233, 2641975328), (234, 73886563410),
    (235, 7678118670), (236, 8216813280), (237, 3031017420), (238, 175139616), (239, 29189936), (241, 7054396632),
    (242, 1175732772), (243, 3095118984), (245, 515853164), (246, 6251810052), (248, 1041968342), (261, 353530104),
    (265, 1328516724), (267, 47162740), (268, 3114414564), (270, 71746392), (272, 1945124448), (273, 2100143252),
    (275, 4020836832), (276, 1378861504), (281, 40523426), (283, 659879608), (284, 184549870), (285, 700403034),
    (286, 700403034), (287, 717331514), (290, 40523426), (291, 90979240), (292, 90979240), (296, 659879608),
    (298, 475329738), (299, 316940022), (305, 396150700), (306, 532465118), (309, 586300206), (313, 449708742),
    (314, 374303678), (315, 542308068), (316, 557378918), (317, 320468590), (318, 464779592), (319, 449708742),
    (325, 557413220), (327, 374337980), (335, 1054284702), (336, 925044550), (338, 450041178), (339, 659879608),
    (341, 659879608), (342, 659879608), (343, 371873289), (345, 492258218), (346, 659879608), (347, 371873289),
    (348, 676808088), (350, 371873289), (351, 659879608), (352, 676808088), (354, 288006319), (355, 288006319),
    (356, 304934799), (361, 659879608), (362, 659879608), (364, 659879608), (365, 676808088), (367, 659879608),
    (368, 676808088), (372, 16928480), (374, 1504267044), (375, 12500127624), (376, 8016239304), (377, 3532350984),
    (378, 1766175492), (379, 6578201196), (380, 2094312876), (381, 656274768), (382, 1437611340), (383, 23469441864),
    (384, 17148870264), (385, 10828298664), (386, 5414149332), (387, 12229739256), (388, 5909167656), (389, 990036648),
    (391, 7334613456), (392, 3703179924), (393, 71746392), (394, 35873196), (395, 3667306728), (396, 35873196),
    (398, 143492784), (399, 7815461588), (400, 4556105610), (401, 1296749632), (403, 3907730794), (404, 648374816),
    (406, 3890248896), (408, 16129115152), (409, 10418704104), (410, 4708293056), (411, 762009828), (412, 8064557576),
    (413, 2354146528), (416, 44571176480), (417, 37344182612), (418, 30117188744), (420, 15663201008), (421, 31417963944),
    (422, 24190970076), (423, 18264751408), (424, 17174049368), (425, 13056123504), (426, 8471104964), (427, 3886086424),
    (428, 1943043212), (429, 7781674212), (430, 3196655672), (431, 2507224920), (432, 4011335468), (433, 12526370160),
    (434, 7340574300), (435, 2154778440), (437, 7879268910), (438, 2693473050), (439, 3232167660), (440, 1616083830),
    (441, 5494302858), (442, 11847061472), (443, 6778277946), (445, 10994606684), (447, 12324984306), (448, 10633668454),
    (449, 12072552602), (450, 3038423096)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node7_checked : check (⟨[(279, -1)], -1⟩ :: ⟨[(280, 1)], 0⟩ :: ⟨[(224, 1)], 13⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 14⟩ :: rows) node7 = true :=
  by decide +kernel

private def node5 : Refutation 314 :=
  .split 279 0 node6 node7

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node5_checked : check (⟨[(280, 1)], 0⟩ :: ⟨[(224, 1)], 13⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 14⟩ :: rows) node5 = true :=
  Bool.and_eq_true_iff.mpr ⟨node6_checked, node7_checked⟩

private def node8 : Refutation 314 :=
  (.combination [
    (0, 538740756504), (2, 56346016384), (4, 49547351376), (7, 3620716848), (8, 16440985152), (9, 12407783472),
    (13, 3429469296), (14, 3429469296), (15, 7050186144), (16, 12595267152), (17, 9281920032), (18, 1950008256),
    (19, 19927178928), (23, 191247552), (24, 22068434736), (25, 21059440929), (27, 2006732736), (30, 2006732736),
    (31, 7241433696), (32, 11004783120), (33, 7241433696), (34, 5627449584), (37, 5627449584), (39, 10813535568),
    (41, 7989942672), (44, 6039934416), (45, 4282431633), (46, 5291425440), (47, 988371504), (48, 9660651264),
    (51, 8651657457), (53, 2747132208), (54, 1950008256), (56, 3159617040), (57, 3159617040), (59, 25640536608),
    (60, 17574133248), (62, 6780333888), (63, 6780333888), (64, 7241433696), (65, 31872976497), (66, 24815566944),
    (67, 1950008256), (69, 3429469296), (70, 3429469296), (72, 7050186144), (73, 3779190864), (74, 18097996320),
    (76, 23827195440), (80, 191247552), (81, 22068434736), (82, 24018442992), (84, 2006732736), (86, 2006732736),
    (87, 7241433696), (88, 11004783120), (89, 7241433696), (90, 5627449584), (92, 5627449584), (94, 10813535568),
    (95, 1950008256), (96, 7989942672), (98, 7989942672), (99, 7241433696), (100, 5291425440), (101, 988371504),
    (102, 11610659520), (105, 11610659520), (108, 797123952), (110, 3159617040), (111, 3159617040), (113, 1950008256),
    (114, 27590544864), (115, 17574133248), (117, 4830325632), (118, 4830325632), (120, 5291425440), (122, 32881970304),
    (124, 22865558688), (125, 34220326176), (126, 20835855072), (127, 59376240), (129, 2204019072), (132, 59376240),
    (134, 2204019072), (135, 2263395312), (136, 2144642832), (137, 2204019072), (138, 83692224), (139, 173656224),
    (140, 59376240), (143, 83692224), (144, 173656224), (145, 202444704), (146, 143068464), (147, 89964000),
    (148, 2144642832), (149, 2204019072), (150, 173656224), (151, 173656224), (153, 1911610368), (154, 1970986608),
    (156, 292408704), (158, 233032464), (159, 351784944), (161, 292408704), (164, 2204019072), (165, 2483128224),
    (167, 2144642832), (168, 2204019072), (171, 59376240), (176, 292408704), (177, 59376240), (179, 2144642832),
    (180, 2204019072), (184, 1911610368), (185, 2144642832), (187, 292408704), (188, 59376240), (189, 59376240),
    (190, 292408704), (191, 292408704), (192, 163320782112), (193, 27388536048), (195, 27447912288), (196, 15937970832),
    (197, 425734308720), (198, 66429700128), (199, 34827660288), (200, 7933218192), (201, 27447912288), (202, 458659689408),
    (203, 72367067952), (204, 28485495072), (205, 3900016512), (206, 293008943808), (207, 30272731776), (208, 25301783808),
    (209, 11822400576), (210, 15443117424), (212, 373870946160), (213, 43038134352), (214, 27608268960), (215, 10288407888),
    (216, 27447912288), (218, 12019778784), (219, 417169983440), (220, 68379708384), (221, 35408148000), (222, 5983209936),
    (223, 27447912288), (225, 490765851432), (226, 84379329936), (227, 68869201752), (229, 394742995920), (230, 42018508512),
    (231, 35097552288), (232, 14770276560), (233, 358526419776), (234, 35056374480), (235, 35275681008), (236, 16440985152),
    (240, 2030912352), (241, 338485392), (242, 50563263744), (244, 8427210624), (245, 2030912352), (247, 338485392),
    (258, 4897884240), (260, 449820000), (263, 3517643808), (264, 12640815936), (267, 23196110832), (268, 1008993807),
    (269, 3313965312), (271, 11914138800), (272, 14120140160), (275, 5540137344), (280, 219732912), (282, 237504960),
    (284, 338485392), (285, 4746523536), (286, 338485392), (289, 219732912), (290, 103531904), (291, 277188128),
    (292, 13461235560), (293, 13634891784), (294, 173656224), (295, 292408704), (297, 8816076288), (304, 4915725984),
    (305, 6837058368), (308, 8787066624), (315, 1950008256), (333, 1950008256), (336, 2959002063), (337, 1950008256),
    (338, 118752480), (339, 4289285664), (340, 202444704), (341, 4610482848), (343, 83692224), (344, 118752480),
    (345, 292408704), (347, 292408704), (348, 173656224), (350, 4700446848), (351, 292408704), (352, 173656224),
    (353, 118752480), (354, 4526790624), (355, 208716480), (360, 292408704), (361, 4700446848), (362, 89964000),
    (363, 292408704), (364, 292408704), (366, 4700446848), (367, 292408704), (370, 4408038144), (373, 17790757488),
    (374, 91711332000), (375, 64816889904), (376, 37922447808), (377, 18961223904), (378, 45855666000), (379, 18961223904),
    (382, 90541881216), (383, 65956402656), (384, 41370924096), (385, 20685462048), (386, 45270940608), (387, 20685462048),
    (389, 28217408400), (390, 30272731776), (391, 16793348544), (392, 3313965312), (393, 1656982656), (394, 15136365888),
    (395, 1656982656), (397, 6627930624), (398, 41671175328), (399, 24351314256), (400, 7031453184), (402, 20835587664),
    (403, 3515726592), (405, 25195236624), (406, 2733918048), (407, 96552716576), (408, 67127778512), (409, 37702840448),
    (410, 14261112320), (411, 48276358288), (412, 18851420224), (414, 67272128), (415, 337517319744), (416, 268648117992),
    (417, 199778916240), (418, 130909714488), (420, 253137989808), (421, 184268788056), (422, 168758659872), (423, 84379329936),
    (424, 46211550624), (425, 25884274896), (426, 5556999168), (428, 24503456016), (429, 4176180288), (430, 2795361408),
    (431, 12477955392), (432, 41579587008), (433, 22744891152), (434, 3910195296), (435, 1516484592), (436, 22964197680),
    (437, 4129501824), (438, 4348808352), (439, 2174404176), (440, 26415682848), (441, 65227314753), (442, 44316677664),
    (444, 55643124177), (445, 6162237216), (446, 68377564368), (447, 69035421312), (448, 59590497744), (449, 10036795104)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node8_checked : check (⟨[(280, -1)], -1⟩ :: ⟨[(224, 1)], 13⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 14⟩ :: rows) node8 = true :=
  by decide +kernel

private def node4 : Refutation 314 :=
  .split 280 0 node5 node8

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node4_checked : check (⟨[(224, 1)], 13⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 14⟩ :: rows) node4 = true :=
  Bool.and_eq_true_iff.mpr ⟨node5_checked, node8_checked⟩

private def node9 : Refutation 314 :=
  (.combination [
    (0, 1889220), (1, 3601120), (3, 2369284), (4, 453584), (5, 21640), (6, 97400),
    (7, 97400), (8, 566152), (10, 21640), (11, 48092), (14, 49308), (16, 49308),
    (17, 122460), (18, 395600), (19, 49308), (22, 97400), (23, 529155), (24, 529948),
    (30, 529155), (31, 97400), (32, 529948), (33, 410908), (36, 431755), (44, 61196),
    (45, 61196), (46, 566152), (48, 57844), (49, 36204), (51, 155244), (52, 623996),
    (55, 57844), (56, 36204), (58, 155244), (59, 623996), (61, 176884), (62, 155244),
    (63, 238080), (64, 238080), (65, 1174791), (66, 186000), (67, 97400), (70, 119040),
    (75, 468752), (79, 216440), (80, 529948), (81, 529948), (86, 529948), (87, 216440),
    (88, 529948), (89, 410908), (91, 432548), (94, 186000), (98, 61196), (99, 61196),
    (100, 685192), (102, 57844), (103, 36204), (105, 155244), (106, 186000), (107, 623996),
    (109, 57844), (110, 36204), (112, 186000), (113, 155244), (114, 623996), (115, 61196),
    (118, 30756), (123, 937504), (124, 1351084), (125, 990340), (126, 29216), (129, 10928),
    (131, 29216), (133, 45516), (134, 74732), (135, 16300), (136, 45516), (137, 45516),
    (138, 56444), (140, 16300), (141, 45516), (142, 45516), (143, 56444), (144, 58432),
    (145, 29216), (147, 27228), (148, 56444), (149, 56444), (150, 56444), (151, 58432),
    (154, 29216), (155, 58432), (157, 29216), (158, 29216), (161, 10928), (162, 58432),
    (163, 45516), (164, 74732), (166, 16300), (167, 45516), (168, 45516), (169, 56444),
    (171, 16300), (172, 45516), (173, 45516), (174, 56444), (175, 58432), (176, 29216),
    (177, 10928), (178, 27228), (179, 56444), (180, 56444), (181, 56444), (182, 58432),
    (185, 29216), (186, 58432), (187, 29216), (188, 40144), (189, 58432), (191, 7210496),
    (192, 1214536), (194, 1126888), (195, 1126888), (196, 19627328), (197, 3051912), (198, 1526380),
    (199, 331524), (200, 1159672), (201, 20288472), (202, 2195752), (203, 1790500), (204, 800276),
    (205, 20288472), (206, 2195752), (207, 1790500), (208, 800276), (210, 754046), (211, 18284028),
    (212, 2661484), (213, 1214536), (214, 96464), (215, 1126888), (217, 1126888), (218, 20418064),
    (219, 3788008), (220, 1537308), (221, 93444), (222, 1086520), (224, 19153872), (225, 2381752),
    (226, 1526380), (227, 562196), (228, 19153872), (229, 2381752), (230, 1526380), (231, 562196),
    (232, 17815896), (233, 2552872), (234, 1614028), (235, 443156), (238, 1051776), (240, 175296),
    (241, 1051776), (243, 175296), (244, 329184), (245, 329184), (246, 109728), (248, 701184),
    (249, 116864), (251, 701184), (252, 116864), (263, 662200), (264, 793), (266, 215304),
    (268, 215304), (270, 964632), (271, 900280), (273, 453384), (274, 453384), (275, 371888),
    (276, 52080), (277, 165270), (283, 58432), (284, 58432), (285, 36576), (294, 47504),
    (297, 73152), (300, 264120), (301, 264120), (307, 49308), (308, 49308), (310, 94246),
    (311, 69732), (312, 21640), (313, 21640), (314, 21640), (315, 21640), (316, 21640),
    (317, 21640), (318, 21640), (319, 21640), (320, 313508), (321, 313508), (322, 21640),
    (326, 119040), (327, 21640), (328, 21640), (329, 313508), (330, 313508), (331, 793),
    (332, 21640), (336, 238080), (337, 58432), (338, 58432), (339, 103948), (340, 103948),
    (341, 47504), (343, 36576), (344, 114876), (345, 58432), (346, 93020), (348, 58432),
    (349, 114876), (350, 93020), (359, 103948), (360, 103948), (362, 114876), (363, 93020),
    (365, 114876), (366, 93020), (368, 10928), (369, 10928), (371, 10928), (373, 4116376),
    (374, 2921520), (375, 1726664), (376, 863332), (377, 2058188), (378, 863332), (380, 259936),
    (381, 2360344), (382, 1370120), (383, 379896), (384, 189948), (385, 1180172), (386, 189948),
    (388, 266016), (389, 2360344), (390, 1370120), (391, 379896), (392, 189948), (393, 1180172),
    (394, 189948), (396, 266016), (397, 4279360), (398, 3161288), (399, 2043216), (400, 1021608),
    (401, 2678972), (402, 1560900), (403, 1078584), (404, 2468556), (406, 5588568), (407, 4144704),
    (408, 2700840), (409, 1350420), (410, 2794284), (411, 1350420), (414, 2732344), (415, 1768160),
    (416, 803976), (417, 401988), (419, 1366172), (420, 401988), (422, 556176), (423, 2732344),
    (424, 1768160), (425, 803976), (426, 401988), (427, 1366172), (428, 401988), (430, 556176),
    (431, 3654664), (432, 2483792), (433, 1312920), (434, 585204), (435, 1916836), (436, 745964),
    (437, 179008), (439, 1470792), (440, 2301499), (441, 2301499), (442, 550096), (443, 1332004),
    (445, 2518732), (446, 2518732), (447, 2090348)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node9_checked : check (⟨[(224, -1)], -14⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 14⟩ :: rows) node9 = true :=
  by decide +kernel

private def node3 : Refutation 314 :=
  .split 224 13 node4 node9

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node3_checked : check (⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 14⟩ :: rows) node3 = true :=
  Bool.and_eq_true_iff.mpr ⟨node4_checked, node9_checked⟩

private def node10 : Refutation 314 :=
  (.combination [
    (0, 23263974), (2, 5825406), (3, 1519320), (4, 77201), (5, 731416), (6, 731416),
    (7, 310564), (9, 77201), (11, 387765), (12, 310564), (13, 1119181), (15, 1119181),
    (17, 698329), (18, 117550), (21, 420852), (22, 698329), (23, 698329), (29, 698329),
    (30, 420852), (31, 698329), (33, 110288), (34, 33087), (36, 841704), (37, 841704),
    (43, 1119181), (44, 1119181), (46, 310564), (49, 387765), (50, 420852), (53, 310564),
    (56, 387765), (57, 420852), (60, 498053), (61, 420852), (62, 1617234), (63, 1617234),
    (64, 775530), (65, 128340), (67, 270215), (68, 193014), (70, 1001631), (72, 1001631),
    (74, 580779), (78, 538402), (79, 698329), (80, 698329), (85, 698329), (86, 538402),
    (87, 698329), (88, 18052), (89, 33087), (91, 713364), (92, 713364), (97, 1119181),
    (98, 1119181), (99, 117550), (100, 310564), (103, 387765), (104, 420852), (105, 128340),
    (107, 310564), (110, 387765), (111, 128340), (112, 420852), (115, 364583), (116, 292512),
    (118, 1483764), (120, 1483764), (121, 642060), (123, 4512363), (124, 3234315), (125, 67290),
    (126, 105213), (127, 105213), (131, 21690), (132, 194193), (133, 225447), (134, 21690),
    (135, 88980), (139, 21690), (140, 88980), (143, 150813), (144, 83523), (146, 225447),
    (147, 292737), (148, 98544), (149, 98544), (150, 45600), (152, 21690), (154, 45600),
    (155, 21690), (157, 218103), (159, 150813), (162, 105213), (163, 172503), (164, 67290),
    (169, 67290), (174, 239793), (175, 172503), (177, 136467), (178, 203757), (179, 98544),
    (180, 98544), (181, 134580), (184, 67290), (185, 134580), (186, 67290), (187, 172503),
    (188, 239793), (190, 23344368), (191, 2934372), (192, 358344), (193, 2864187), (194, 2864187),
    (195, 55043991), (196, 5494542), (197, 4964802), (198, 2394111), (199, 3836022), (200, 47031426),
    (201, 5482962), (202, 3375027), (203, 1336191), (204, 47031426), (205, 5482962), (206, 3375027),
    (207, 1336191), (208, 1507740), (210, 53339742), (211, 5124138), (212, 4196724), (213, 2098362),
    (214, 3234315), (216, 3234315), (217, 56489526), (218, 5879562), (219, 5231742), (220, 1361901),
    (221, 3845586), (223, 59644854), (224, 6885438), (225, 4916103), (226, 1839789), (227, 59644854),
    (228, 6885438), (229, 4916103), (230, 1839789), (231, 54772461), (232, 5373717), (233, 5433612),
    (234, 2514936), (246, 6809472), (248, 1134912), (249, 6809472), (251, 1134912), (252, 130140),
    (253, 130140), (254, 43380), (255, 637068), (256, 637068), (258, 19380), (259, 19380),
    (260, 236475), (262, 353160), (265, 1405290), (267, 1405290), (269, 927414), (270, 1354905),
    (271, 128340), (272, 1291200), (273, 1291200), (275, 5130), (277, 98544), (279, 308970),
    (280, 308970), (282, 345006), (283, 345006), (284, 36036), (285, 177960), (293, 134580),
    (294, 36036), (297, 109377), (303, 21050), (304, 21050), (305, 776669), (308, 903783),
    (311, 77201), (312, 77201), (313, 77201), (314, 77201), (315, 77201), (316, 77201),
    (317, 77201), (318, 77201), (321, 77201), (325, 117550), (326, 77201), (327, 77201),
    (330, 128340), (331, 77201), (335, 133470), (338, 345006), (339, 345006), (343, 443550),
    (345, 134580), (348, 443550), (349, 134580), (351, 345006), (352, 345006), (353, 134580),
    (354, 98544), (355, 141924), (356, 177960), (357, 177960), (358, 345006), (359, 345006),
    (360, 177960), (361, 443550), (362, 134580), (363, 177960), (364, 443550), (365, 134580),
    (366, 177960), (367, 210426), (368, 210426), (370, 43380), (372, 5494542), (373, 2923851),
    (374, 353160), (375, 176580), (376, 2747271), (377, 176580), (379, 706320), (380, 5482962),
    (381, 3444126), (382, 1405290), (383, 702645), (384, 2741481), (385, 702645), (387, 2810580),
    (388, 5482962), (389, 3444126), (390, 1405290), (391, 702645), (392, 2741481), (393, 702645),
    (395, 2810580), (396, 4196724), (397, 2098362), (400, 2098362), (403, 2782242), (404, 1854828),
    (405, 12755562), (406, 8885721), (407, 5015880), (408, 2507940), (409, 9592806), (410, 5722965),
    (411, 6430050), (412, 8693910), (413, 8625678), (414, 5549364), (415, 2473050), (416, 1236525),
    (418, 4871229), (419, 1794915), (420, 1116780), (421, 3075720), (422, 8625678), (423, 5549364),
    (424, 2473050), (425, 1236525), (426, 4871229), (427, 1794915), (428, 1116780), (429, 3075720),
    (430, 6241092), (431, 3322416), (432, 403740), (434, 3382311), (435, 463635), (436, 523530),
    (437, 179685), (438, 1128601), (439, 3083741), (440, 3083741), (442, 4227746), (444, 4526151),
    (445, 4526151), (446, 4335732), (447, 1110660)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node10_checked : check (⟨[(275, -1)], -1⟩ :: ⟨[(224, 1)], 14⟩ :: rows) node10 = true :=
  by decide +kernel

private def node2 : Refutation 314 :=
  .split 275 0 node3 node10

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node2_checked : check (⟨[(224, 1)], 14⟩ :: rows) node2 = true :=
  Bool.and_eq_true_iff.mpr ⟨node3_checked, node10_checked⟩

private def node11 : Refutation 314 :=
  (.combination [
    (0, 15750), (1, 18148), (2, 5618), (4, 768), (5, 768), (6, 768),
    (10, 1044), (11, 1044), (12, 1536), (14, 1536), (16, 1536), (17, 1944),
    (18, 276), (19, 276), (21, 1044), (22, 1044), (25, 276), (26, 276),
    (28, 1044), (30, 1044), (35, 492), (36, 492), (39, 276), (40, 276),
    (42, 1044), (43, 1044), (49, 492), (50, 492), (56, 492), (57, 492),
    (59, 768), (60, 768), (61, 1536), (62, 1536), (63, 1536), (64, 1200),
    (66, 1044), (68, 900), (69, 1536), (71, 1536), (73, 1536), (76, 276),
    (77, 1668), (78, 768), (79, 768), (82, 276), (84, 768), (85, 1668),
    (86, 768), (90, 492), (91, 492), (92, 1200), (94, 276), (96, 768),
    (97, 768), (98, 1668), (103, 492), (104, 1200), (105, 492), (110, 1200),
    (111, 492), (112, 492), (113, 768), (116, 432), (122, 14278), (123, 5006),
    (131, 1320), (132, 1320), (133, 1320), (134, 1320), (135, 1320), (136, 1320),
    (138, 1320), (139, 1320), (140, 1320), (141, 1320), (145, 1320), (146, 1320),
    (147, 1320), (148, 1320), (161, 1320), (162, 1320), (164, 1320), (165, 1320),
    (166, 1320), (167, 1320), (169, 1320), (170, 1320), (171, 1320), (172, 1320),
    (176, 1320), (177, 1320), (178, 1320), (179, 1320), (189, 57852), (190, 7614),
    (191, 1352), (192, 8894), (193, 8254), (194, 169212), (195, 18148), (196, 16450),
    (197, 7154), (198, 7614), (199, 167700), (200, 18004), (201, 16306), (202, 7082),
    (203, 125868), (204, 14020), (205, 12322), (206, 5090), (208, 5003), (209, 153132),
    (210, 20848), (211, 10318), (212, 2918), (213, 8966), (215, 8966), (216, 159552),
    (217, 19348), (218, 14278), (219, 5618), (220, 8966), (222, 159552), (223, 19348),
    (224, 14278), (225, 5618), (226, 159552), (227, 19348), (228, 14278), (229, 5618),
    (230, 153156), (231, 20452), (232, 17530), (233, 4850), (236, 3840), (237, 3840),
    (238, 1280), (240, 3840), (241, 640), (245, 8112), (247, 1352), (249, 8112),
    (250, 1352), (251, 8112), (253, 1352), (254, 72), (255, 712), (256, 1352),
    (261, 492), (264, 492), (266, 492), (267, 1944), (268, 6048), (269, 2028),
    (271, 2028), (272, 2028), (273, 156), (274, 336), (275, 783), (297, 2172),
    (298, 2172), (299, 2172), (300, 3252), (301, 216), (308, 3699), (313, 276),
    (314, 276), (315, 276), (325, 276), (326, 276), (330, 276), (334, 1536),
    (337, 1320), (338, 1320), (342, 1320), (344, 1320), (347, 1320), (348, 1320),
    (357, 1320), (358, 1320), (360, 1320), (361, 1320), (363, 1320), (364, 1320),
    (371, 22876), (372, 13580), (373, 4284), (374, 2142), (375, 12374), (376, 3078),
    (377, 1872), (379, 22732), (380, 13508), (381, 4284), (382, 2142), (383, 12302),
    (384, 3078), (385, 1872), (387, 18748), (388, 11516), (389, 4284), (390, 2142),
    (391, 10310), (392, 3078), (393, 1872), (395, 23764), (396, 16364), (397, 8964),
    (398, 4482), (399, 11882), (400, 4482), (402, 9180), (404, 23404), (405, 14744),
    (406, 6084), (407, 3042), (408, 11702), (409, 3042), (412, 23404), (413, 14744),
    (414, 6084), (415, 3042), (417, 11702), (418, 3042), (421, 23404), (422, 14744),
    (423, 6084), (424, 3042), (425, 11702), (426, 3042), (429, 41020), (430, 28340),
    (431, 15660), (432, 7830), (433, 25574), (434, 12894), (435, 10128), (437, 6642),
    (438, 10370), (439, 9730), (441, 9090), (443, 12386), (444, 12386), (445, 12386)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node11_checked : check (⟨[(224, -1)], -15⟩ :: rows) node11 = true :=
  by decide +kernel

private def certificate : Refutation 314 :=
  .split 224 14 node2 node11

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem checked : check (rows) certificate = true :=
  Bool.and_eq_true_iff.mpr ⟨node2_checked, node11_checked⟩

private theorem no_profile (x : Fin 314 → ℤ) (h : ∀ r ∈ rows, lhs x r ≤ r.rhs) : False :=
  false_of_checked x rows certificate checked h

open D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
open Q9DisconnectedRowCatalogue

def layout : Bool → Finset Q9MonochromaticProfiles.Mask
  | false => {7}
  | true => {0, 1, 2, 4, 9, 10, 12}

private def exposures : List (Bool × Q9MonochromaticProfiles.Mask) := [(false, 7), (true, 0), (true, 1), (true, 2), (true, 4), (true, 9), (true, 10), (true, 12)]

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
  .edgeSum false 3 false,
  .chosenDegree false 0 true,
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
  .chosenDegree false 2 true,
  .chosenDegree false 2 false,
  .oppositeDegree false 2 true,
  .oppositeDegree false 2 false,
  .edgeSource false 2 0,
  .edgeTarget false 2 1,
  .edgeSource false 2 2,
  .chosenDegree false 3 true,
  .chosenDegree false 3 false,
  .oppositeDegree false 3 true,
  .oppositeDegree false 3 false,
  .edgeTarget false 3 0,
  .edgeTarget false 3 1,
  .edgeTarget false 3 3,
  .chosenDegree false 4 true,
  .chosenDegree false 4 false,
  .oppositeDegree false 4 true,
  .oppositeDegree false 4 false,
  .edgeSource false 4 0,
  .edgeSource false 4 1,
  .edgeTarget false 4 2,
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
  .edgeTarget false 8 0,
  .edgeSource false 8 1,
  .edgeTarget false 8 1,
  .edgeSource false 8 2,
  .edgeTarget false 8 2,
  .edgeTarget false 8 3,
  .chosenDegree false 9 false,
  .oppositeDegree false 9 true,
  .edgeSource false 9 0,
  .edgeSource false 9 1,
  .edgeSource false 9 2,
  .edgeTarget false 9 3,
  .chosenDegree false 10 true,
  .oppositeDegree false 10 true,
  .oppositeDegree false 10 false,
  .edgeSource false 10 0,
  .edgeSource false 10 1,
  .edgeSource false 10 2,
  .chosenDegree false 11 true,
  .oppositeDegree false 11 true,
  .oppositeDegree false 11 false,
  .edgeTarget false 11 0,
  .edgeTarget false 11 1,
  .edgeSource false 11 2,
  .chosenDegree false 12 true,
  .oppositeDegree false 12 true,
  .oppositeDegree false 12 false,
  .edgeSource false 12 0,
  .edgeSource false 12 1,
  .edgeSource false 12 2,
  .chosenDegree false 13 true,
  .chosenDegree false 13 false,
  .oppositeDegree false 13 true,
  .oppositeDegree false 13 false,
  .edgeTarget false 13 0,
  .edgeSource false 13 1,
  .edgeTarget false 13 2,
  .chosenDegree false 14 true,
  .chosenDegree false 14 false,
  .oppositeDegree false 14 true,
  .oppositeDegree false 14 false,
  .edgeSource false 14 0,
  .edgeTarget false 14 1,
  .edgeTarget false 14 2,
  .chosenDegree false 15 true,
  .chosenDegree false 15 false,
  .oppositeDegree false 15 true,
  .oppositeDegree false 15 false,
  .edgeTarget false 15 0,
  .edgeSource false 15 1,
  .edgeTarget false 15 1,
  .edgeSource false 15 2,
  .edgeTarget false 15 2,
  .chosenSum true true,
  .oppositeSum true true,
  .freeSum true true,
  .edgeSum true 0 false,
  .edgeSum true 1 false,
  .edgeSum true 2 true,
  .edgeSum true 2 false,
  .edgeSum true 3 true,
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
  .edgeTarget true 2 0,
  .edgeTarget true 2 2,
  .chosenDegree true 3 true,
  .oppositeDegree true 3 false,
  .edgeTarget true 3 2,
  .chosenDegree true 4 false,
  .oppositeDegree true 4 true,
  .edgeTarget true 4 0,
  .edgeTarget true 4 1,
  .chosenDegree true 5 true,
  .chosenDegree true 5 false,
  .oppositeDegree true 5 true,
  .oppositeDegree true 5 false,
  .chosenDegree true 6 true,
  .oppositeDegree true 6 true,
  .oppositeDegree true 6 false,
  .chosenDegree true 7 true,
  .oppositeDegree true 7 true,
  .oppositeDegree true 7 false,
  .edgeSource true 7 2,
  .edgeSource true 7 3,
  .chosenDegree true 8 false,
  .oppositeDegree true 8 true,
  .chosenDegree true 9 true,
  .chosenDegree true 9 false,
  .oppositeDegree true 9 true,
  .edgeTarget true 9 1,
  .edgeTarget true 9 2,
  .chosenDegree true 10 true,
  .chosenDegree true 10 false,
  .oppositeDegree true 10 true,
  .edgeTarget true 10 0,
  .edgeTarget true 10 2,
  .chosenDegree true 11 true,
  .oppositeDegree true 11 false,
  .edgeSource true 11 2,
  .chosenDegree true 12 false,
  .oppositeDegree true 12 true,
  .edgeTarget true 12 0,
  .edgeTarget true 12 1,
  .chosenDegree true 13 true,
  .chosenDegree true 13 false,
  .oppositeDegree true 13 true,
  .oppositeDegree true 13 false,
  .chosenDegree true 14 true,
  .oppositeDegree true 14 false,
  .chosenDegree true 15 true,
  .oppositeDegree true 15 false,
  .edgeTarget true 15 3,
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
  .mixedOneHot 11 false,
  .mixedChosen false 11 false,
  .mixedChosen true 11 false,
  .mixedOpposite 11,
  .totalCap 12,
  .exposedJoint true 12,
  .mixedOneHot 13 false,
  .mixedChosen false 13 false,
  .mixedChosen true 13 false,
  .mixedOpposite 13,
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
  .exposureLink true 1 1,
  .exposureLink true 1 2,
  .exposureCap true 1,
  .exposureLink true 2 0,
  .exposureLink true 2 2,
  .exposureCap true 2,
  .exposureLink true 4 0,
  .exposureLink true 4 1,
  .exposureCap true 4,
  .exposureLink true 9 1,
  .exposureLink true 9 2,
  .exposureCap true 9,
  .exposureLink true 10 0,
  .exposureLink true 10 2,
  .exposureCap true 10,
  .exposureLink true 12 0,
  .exposureLink true 12 1,
  .exposureCap true 12,
  .midpointJoint 7 1 5 1 2,
  .midpointJoint 7 2 6 0 2,
  .midpointJoint 7 4 6 0 1,
  .crossOpposite false 7 0,
  .crossOpposite false 7 1,
  .crossOpposite false 7 2,
  .crossOpposite false 7 3,
  .receiver false 3,
  .mixedFiveOpposite false 3,
  .mixedFree false 5,
  .receiver false 5,
  .mixedFiveOpposite false 5,
  .receiver false 6,
  .mixedFree false 8,
  .receiver false 8,
  .receiver false 11,
  .mixedFiveOpposite false 11,
  .receiver false 13,
  .receiver false 14,
  .receiver false 15,
  .mixedFiveOpposite false 15,
  .exposedForeign false 7 0,
  .edgeOverlap true 0 2,
  .edgeOverlap true 0 3,
  .edgeOverlap true 1 0,
  .edgeOverlap true 2 1,
  .edgeOverlap true 4 2,
  .edgeOverlap true 9 0,
  .edgeOverlap true 10 1,
  .edgeOverlap true 12 2,
  .edgeOverlap true 12 3,
  .mixedFree true 8,
  .mixedFiveOpposite true 8,
  .mixedFree true 11,
  .mixedFiveOpposite true 11,
  .mixedFree true 13,
  .mixedFiveOpposite true 13,
  .mixedFiveOpposite true 14,
  .mixedFree true 15,
  .exposedFree true 0 3,
  .exposedForeign true 10 0,
  .exposedForeign true 12 0,
  .chosenLowerMixed false 8,
  .chosenLowerMixed true 3,
  .chosenLowerMixed true 5,
  .chosenLowerMixed true 6,
  .chosenLowerMixed true 15,
  .nonneg (.opposite false 0),
  .nonneg (.opposite false 1),
  .nonneg (.opposite false 2),
  .nonneg (.opposite false 4),
  .nonneg (.opposite false 9),
  .nonneg (.opposite false 10),
  .nonneg (.opposite false 12),
  .nonneg (.opposite true 7),
  .nonneg (.free false 0),
  .nonneg (.free false 1),
  .nonneg (.free false 2),
  .nonneg (.free false 4),
  .nonneg (.free false 9),
  .nonneg (.free false 10),
  .nonneg (.free false 12),
  .nonneg (.edge false 1 3),
  .nonneg (.edge false 2 3),
  .nonneg (.edge false 3 0),
  .nonneg (.edge false 3 1),
  .nonneg (.edge false 4 3),
  .nonneg (.edge false 5 0),
  .nonneg (.edge false 5 1),
  .nonneg (.edge false 5 2),
  .nonneg (.edge false 8 3),
  .nonneg (.edge false 9 3),
  .nonneg (.edge false 10 3),
  .nonneg (.edge false 11 0),
  .nonneg (.edge false 11 1),
  .nonneg (.edge false 11 3),
  .nonneg (.edge false 12 3),
  .nonneg (.edge false 13 0),
  .nonneg (.edge false 13 2),
  .nonneg (.edge false 13 3),
  .nonneg (.edge false 15 3),
  .nonneg (.edge true 1 0),
  .nonneg (.edge true 2 1),
  .nonneg (.edge true 3 0),
  .nonneg (.edge true 3 1),
  .nonneg (.edge true 3 2),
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
  .nonneg (.edge true 8 2),
  .nonneg (.edge true 8 3),
  .nonneg (.edge true 9 3),
  .nonneg (.edge true 10 3),
  .nonneg (.edge true 11 0),
  .nonneg (.edge true 11 1),
  .nonneg (.edge true 11 3),
  .nonneg (.edge true 13 0),
  .nonneg (.edge true 13 2),
  .nonneg (.edge true 13 3),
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
  .nonneg (.mix 11 1 1),
  .nonneg (.mix 11 1 2),
  .nonneg (.mix 11 1 3),
  .nonneg (.mix 11 1 4),
  .nonneg (.mix 11 2 1),
  .nonneg (.mix 11 2 2),
  .nonneg (.mix 11 3 1),
  .nonneg (.mix 11 4 1),
  .nonneg (.mix 13 1 1),
  .nonneg (.mix 13 1 2),
  .nonneg (.mix 13 1 3),
  .nonneg (.mix 13 1 4),
  .nonneg (.mix 13 1 5),
  .nonneg (.mix 13 2 1),
  .nonneg (.mix 13 2 2),
  .nonneg (.mix 13 3 1),
  .nonneg (.mix 13 4 1),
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
  .chosenUpperMixed false 3,
  .chosenZero false 4,
  .chosenUpperMixed false 5,
  .chosenZero false 9,
  .chosenZero false 10,
  .chosenZero false 12,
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

end Q9DisconnectedEightReplay25
