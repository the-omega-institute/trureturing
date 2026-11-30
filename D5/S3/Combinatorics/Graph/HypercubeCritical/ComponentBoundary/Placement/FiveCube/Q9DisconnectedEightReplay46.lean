/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9DisconnectedEightReplay46
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact integer refutation for a disconnected eight-pure representative. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9IntegerProfileReplay
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9DisconnectedRowCatalogue

-- Generated from disconnected-exact.jsonl line 46 by generate.py.
-- Pure false masks [11] and pure true masks [0, 1, 2, 5, 6, 12, 13].
-- Row comments name the source and its explicit colour, mask and axis arguments.
-- Lean checks the annotations against the exact sparse rows and layout.

/-! Verified row and integer certificates for a transverse orbit representative. -/

set_option autoImplicit false

namespace Q9DisconnectedEightReplay46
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
  -- 7 matrix[7] lower · Q9ProfileRows.chosen_degree(false, 0) [equality, right ≤ left]
  ⟨[(0, -3), (64, 1), (96, 1), (97, 1), (98, 1), (99, 1)], 0⟩,
  -- 8 matrix[7] upper · Q9ProfileRows.chosen_degree(false, 0) [equality, left ≤ right]
  ⟨[(0, 3), (64, -1), (96, -1), (97, -1), (98, -1), (99, -1)], 0⟩,
  -- 9 matrix[8] lower · Q9ProfileRows.opposite_degree(false, 0) [equality, right ≤ left]
  ⟨[(32, -3), (64, 1), (100, 1), (105, 1), (114, 1), (131, 1)], 0⟩,
  -- 10 matrix[8] upper · Q9ProfileRows.opposite_degree(false, 0) [equality, left ≤ right]
  ⟨[(32, 3), (64, -1), (100, -1), (105, -1), (114, -1), (131, -1)], 0⟩,
  -- 11 matrix[9] upper · Q9ProfileRows.edge_source(false, 0, 0)
  ⟨[(0, -1), (96, 1)], 0⟩,
  -- 12 matrix[10] upper · Q9ProfileRows.edge_target(false, 0, 0)
  ⟨[(33, -1), (96, 1)], 0⟩,
  -- 13 matrix[13] upper · Q9ProfileRows.edge_source(false, 0, 1)
  ⟨[(0, -1), (97, 1)], 0⟩,
  -- 14 matrix[14] upper · Q9ProfileRows.edge_target(false, 0, 1)
  ⟨[(34, -1), (97, 1)], 0⟩,
  -- 15 matrix[17] upper · Q9ProfileRows.edge_source(false, 0, 2)
  ⟨[(0, -1), (98, 1)], 0⟩,
  -- 16 matrix[21] upper · Q9ProfileRows.edge_source(false, 0, 3)
  ⟨[(0, -1), (99, 1)], 0⟩,
  -- 17 matrix[25] lower · Q9ProfileRows.chosen_degree(false, 1) [equality, right ≤ left]
  ⟨[(1, -3), (65, 1), (100, 1), (101, 1), (102, 1), (103, 1)], 0⟩,
  -- 18 matrix[26] lower · Q9ProfileRows.opposite_degree(false, 1) [equality, right ≤ left]
  ⟨[(33, -3), (65, 1), (96, 1), (109, 1), (118, 1), (135, 1)], 0⟩,
  -- 19 matrix[26] upper · Q9ProfileRows.opposite_degree(false, 1) [equality, left ≤ right]
  ⟨[(33, 3), (65, -1), (96, -1), (109, -1), (118, -1), (135, -1)], 0⟩,
  -- 20 matrix[28] upper · Q9ProfileRows.edge_target(false, 1, 0)
  ⟨[(32, -1), (100, 1)], 0⟩,
  -- 21 matrix[31] upper · Q9ProfileRows.edge_source(false, 1, 1)
  ⟨[(1, -1), (101, 1)], 0⟩,
  -- 22 matrix[36] upper · Q9ProfileRows.edge_target(false, 1, 2)
  ⟨[(37, -1), (102, 1)], 0⟩,
  -- 23 matrix[39] upper · Q9ProfileRows.edge_source(false, 1, 3)
  ⟨[(1, -1), (103, 1)], 0⟩,
  -- 24 matrix[43] lower · Q9ProfileRows.chosen_degree(false, 2) [equality, right ≤ left]
  ⟨[(2, -3), (66, 1), (104, 1), (105, 1), (106, 1), (107, 1)], 0⟩,
  -- 25 matrix[43] upper · Q9ProfileRows.chosen_degree(false, 2) [equality, left ≤ right]
  ⟨[(2, 3), (66, -1), (104, -1), (105, -1), (106, -1), (107, -1)], 0⟩,
  -- 26 matrix[44] lower · Q9ProfileRows.opposite_degree(false, 2) [equality, right ≤ left]
  ⟨[(34, -3), (66, 1), (97, 1), (108, 1), (122, 1), (139, 1)], 0⟩,
  -- 27 matrix[45] upper · Q9ProfileRows.edge_source(false, 2, 0)
  ⟨[(2, -1), (104, 1)], 0⟩,
  -- 28 matrix[50] upper · Q9ProfileRows.edge_target(false, 2, 1)
  ⟨[(32, -1), (105, 1)], 0⟩,
  -- 29 matrix[53] upper · Q9ProfileRows.edge_source(false, 2, 2)
  ⟨[(2, -1), (106, 1)], 0⟩,
  -- 30 matrix[54] upper · Q9ProfileRows.edge_target(false, 2, 2)
  ⟨[(38, -1), (106, 1)], 0⟩,
  -- 31 matrix[57] upper · Q9ProfileRows.edge_source(false, 2, 3)
  ⟨[(2, -1), (107, 1)], 0⟩,
  -- 32 matrix[61] lower · Q9ProfileRows.chosen_degree(false, 3) [equality, right ≤ left]
  ⟨[(3, -3), (67, 1), (108, 1), (109, 1), (110, 1), (111, 1)], 0⟩,
  -- 33 matrix[61] upper · Q9ProfileRows.chosen_degree(false, 3) [equality, left ≤ right]
  ⟨[(3, 3), (67, -1), (108, -1), (109, -1), (110, -1), (111, -1)], 0⟩,
  -- 34 matrix[62] lower · Q9ProfileRows.opposite_degree(false, 3) [equality, right ≤ left]
  ⟨[(35, -3), (67, 1), (101, 1), (104, 1), (126, 1), (143, 1)], 0⟩,
  -- 35 matrix[62] upper · Q9ProfileRows.opposite_degree(false, 3) [equality, left ≤ right]
  ⟨[(35, 3), (67, -1), (101, -1), (104, -1), (126, -1), (143, -1)], 0⟩,
  -- 36 matrix[64] upper · Q9ProfileRows.edge_target(false, 3, 0)
  ⟨[(34, -1), (108, 1)], 0⟩,
  -- 37 matrix[68] upper · Q9ProfileRows.edge_target(false, 3, 1)
  ⟨[(33, -1), (109, 1)], 0⟩,
  -- 38 matrix[72] upper · Q9ProfileRows.edge_target(false, 3, 2)
  ⟨[(39, -1), (110, 1)], 0⟩,
  -- 39 matrix[79] lower · Q9ProfileRows.chosen_degree(false, 4) [equality, right ≤ left]
  ⟨[(4, -3), (68, 1), (112, 1), (113, 1), (114, 1), (115, 1)], 0⟩,
  -- 40 matrix[79] upper · Q9ProfileRows.chosen_degree(false, 4) [equality, left ≤ right]
  ⟨[(4, 3), (68, -1), (112, -1), (113, -1), (114, -1), (115, -1)], 0⟩,
  -- 41 matrix[80] lower · Q9ProfileRows.opposite_degree(false, 4) [equality, right ≤ left]
  ⟨[(36, -3), (68, 1), (98, 1), (116, 1), (121, 1), (147, 1)], 0⟩,
  -- 42 matrix[80] upper · Q9ProfileRows.opposite_degree(false, 4) [equality, left ≤ right]
  ⟨[(36, 3), (68, -1), (98, -1), (116, -1), (121, -1), (147, -1)], 0⟩,
  -- 43 matrix[82] upper · Q9ProfileRows.edge_target(false, 4, 0)
  ⟨[(37, -1), (112, 1)], 0⟩,
  -- 44 matrix[86] upper · Q9ProfileRows.edge_target(false, 4, 1)
  ⟨[(38, -1), (113, 1)], 0⟩,
  -- 45 matrix[90] upper · Q9ProfileRows.edge_target(false, 4, 2)
  ⟨[(32, -1), (114, 1)], 0⟩,
  -- 46 matrix[94] upper · Q9ProfileRows.edge_target(false, 4, 3)
  ⟨[(44, -1), (115, 1)], 0⟩,
  -- 47 matrix[97] lower · Q9ProfileRows.chosen_degree(false, 5) [equality, right ≤ left]
  ⟨[(5, -3), (69, 1), (116, 1), (117, 1), (118, 1), (119, 1)], 0⟩,
  -- 48 matrix[98] lower · Q9ProfileRows.opposite_degree(false, 5) [equality, right ≤ left]
  ⟨[(37, -3), (69, 1), (102, 1), (112, 1), (125, 1), (151, 1)], 0⟩,
  -- 49 matrix[98] upper · Q9ProfileRows.opposite_degree(false, 5) [equality, left ≤ right]
  ⟨[(37, 3), (69, -1), (102, -1), (112, -1), (125, -1), (151, -1)], 0⟩,
  -- 50 matrix[99] upper · Q9ProfileRows.edge_source(false, 5, 0)
  ⟨[(5, -1), (116, 1)], 0⟩,
  -- 51 matrix[103] upper · Q9ProfileRows.edge_source(false, 5, 1)
  ⟨[(5, -1), (117, 1)], 0⟩,
  -- 52 matrix[108] upper · Q9ProfileRows.edge_target(false, 5, 2)
  ⟨[(33, -1), (118, 1)], 0⟩,
  -- 53 matrix[111] upper · Q9ProfileRows.edge_source(false, 5, 3)
  ⟨[(5, -1), (119, 1)], 0⟩,
  -- 54 matrix[112] upper · Q9ProfileRows.edge_target(false, 5, 3)
  ⟨[(45, -1), (119, 1)], 0⟩,
  -- 55 matrix[115] lower · Q9ProfileRows.chosen_degree(false, 6) [equality, right ≤ left]
  ⟨[(6, -3), (70, 1), (120, 1), (121, 1), (122, 1), (123, 1)], 0⟩,
  -- 56 matrix[116] lower · Q9ProfileRows.opposite_degree(false, 6) [equality, right ≤ left]
  ⟨[(38, -3), (70, 1), (106, 1), (113, 1), (124, 1), (155, 1)], 0⟩,
  -- 57 matrix[116] upper · Q9ProfileRows.opposite_degree(false, 6) [equality, left ≤ right]
  ⟨[(38, 3), (70, -1), (106, -1), (113, -1), (124, -1), (155, -1)], 0⟩,
  -- 58 matrix[117] upper · Q9ProfileRows.edge_source(false, 6, 0)
  ⟨[(6, -1), (120, 1)], 0⟩,
  -- 59 matrix[121] upper · Q9ProfileRows.edge_source(false, 6, 1)
  ⟨[(6, -1), (121, 1)], 0⟩,
  -- 60 matrix[126] upper · Q9ProfileRows.edge_target(false, 6, 2)
  ⟨[(34, -1), (122, 1)], 0⟩,
  -- 61 matrix[129] upper · Q9ProfileRows.edge_source(false, 6, 3)
  ⟨[(6, -1), (123, 1)], 0⟩,
  -- 62 matrix[133] lower · Q9ProfileRows.chosen_degree(false, 7) [equality, right ≤ left]
  ⟨[(7, -3), (71, 1), (124, 1), (125, 1), (126, 1), (127, 1)], 0⟩,
  -- 63 matrix[133] upper · Q9ProfileRows.chosen_degree(false, 7) [equality, left ≤ right]
  ⟨[(7, 3), (71, -1), (124, -1), (125, -1), (126, -1), (127, -1)], 0⟩,
  -- 64 matrix[134] lower · Q9ProfileRows.opposite_degree(false, 7) [equality, right ≤ left]
  ⟨[(39, -3), (71, 1), (110, 1), (117, 1), (120, 1), (159, 1)], 0⟩,
  -- 65 matrix[134] upper · Q9ProfileRows.opposite_degree(false, 7) [equality, left ≤ right]
  ⟨[(39, 3), (71, -1), (110, -1), (117, -1), (120, -1), (159, -1)], 0⟩,
  -- 66 matrix[136] upper · Q9ProfileRows.edge_target(false, 7, 0)
  ⟨[(38, -1), (124, 1)], 0⟩,
  -- 67 matrix[140] upper · Q9ProfileRows.edge_target(false, 7, 1)
  ⟨[(37, -1), (125, 1)], 0⟩,
  -- 68 matrix[143] upper · Q9ProfileRows.edge_source(false, 7, 2)
  ⟨[(7, -1), (126, 1)], 0⟩,
  -- 69 matrix[147] upper · Q9ProfileRows.edge_source(false, 7, 3)
  ⟨[(7, -1), (127, 1)], 0⟩,
  -- 70 matrix[151] lower · Q9ProfileRows.chosen_degree(false, 8) [equality, right ≤ left]
  ⟨[(8, -3), (72, 1), (128, 1), (129, 1), (130, 1), (131, 1)], 0⟩,
  -- 71 matrix[152] upper · Q9ProfileRows.opposite_degree(false, 8) [equality, left ≤ right]
  ⟨[(40, 3), (72, -1), (99, -1), (132, -1), (137, -1), (146, -1)], 0⟩,
  -- 72 matrix[157] upper · Q9ProfileRows.edge_source(false, 8, 1)
  ⟨[(8, -1), (129, 1)], 0⟩,
  -- 73 matrix[166] upper · Q9ProfileRows.edge_target(false, 8, 3)
  ⟨[(32, -1), (131, 1)], 0⟩,
  -- 74 matrix[169] lower · Q9ProfileRows.chosen_degree(false, 9) [equality, right ≤ left]
  ⟨[(9, -3), (73, 1), (132, 1), (133, 1), (134, 1), (135, 1)], 0⟩,
  -- 75 matrix[170] upper · Q9ProfileRows.opposite_degree(false, 9) [equality, left ≤ right]
  ⟨[(41, 3), (73, -1), (103, -1), (128, -1), (141, -1), (150, -1)], 0⟩,
  -- 76 matrix[172] upper · Q9ProfileRows.edge_target(false, 9, 0)
  ⟨[(40, -1), (132, 1)], 0⟩,
  -- 77 matrix[184] upper · Q9ProfileRows.edge_target(false, 9, 3)
  ⟨[(33, -1), (135, 1)], 0⟩,
  -- 78 matrix[187] lower · Q9ProfileRows.chosen_degree(false, 10) [equality, right ≤ left]
  ⟨[(10, -3), (74, 1), (136, 1), (137, 1), (138, 1), (139, 1)], 0⟩,
  -- 79 matrix[187] upper · Q9ProfileRows.chosen_degree(false, 10) [equality, left ≤ right]
  ⟨[(10, 3), (74, -1), (136, -1), (137, -1), (138, -1), (139, -1)], 0⟩,
  -- 80 matrix[188] lower · Q9ProfileRows.opposite_degree(false, 10) [equality, right ≤ left]
  ⟨[(42, -3), (74, 1), (107, 1), (129, 1), (140, 1), (154, 1)], 0⟩,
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
  -- 92 matrix[224] upper · Q9ProfileRows.opposite_degree(false, 12) [equality, left ≤ right]
  ⟨[(44, 3), (76, -1), (115, -1), (130, -1), (148, -1), (153, -1)], 0⟩,
  -- 93 matrix[229] upper · Q9ProfileRows.edge_source(false, 12, 1)
  ⟨[(12, -1), (145, 1)], 0⟩,
  -- 94 matrix[233] upper · Q9ProfileRows.edge_source(false, 12, 2)
  ⟨[(12, -1), (146, 1)], 0⟩,
  -- 95 matrix[237] upper · Q9ProfileRows.edge_source(false, 12, 3)
  ⟨[(12, -1), (147, 1)], 0⟩,
  -- 96 matrix[241] lower · Q9ProfileRows.chosen_degree(false, 13) [equality, right ≤ left]
  ⟨[(13, -3), (77, 1), (148, 1), (149, 1), (150, 1), (151, 1)], 0⟩,
  -- 97 matrix[242] upper · Q9ProfileRows.opposite_degree(false, 13) [equality, left ≤ right]
  ⟨[(45, 3), (77, -1), (119, -1), (134, -1), (144, -1), (157, -1)], 0⟩,
  -- 98 matrix[243] upper · Q9ProfileRows.edge_source(false, 13, 0)
  ⟨[(13, -1), (148, 1)], 0⟩,
  -- 99 matrix[244] upper · Q9ProfileRows.edge_target(false, 13, 0)
  ⟨[(44, -1), (148, 1)], 0⟩,
  -- 100 matrix[247] upper · Q9ProfileRows.edge_source(false, 13, 1)
  ⟨[(13, -1), (149, 1)], 0⟩,
  -- 101 matrix[251] upper · Q9ProfileRows.edge_source(false, 13, 2)
  ⟨[(13, -1), (150, 1)], 0⟩,
  -- 102 matrix[256] upper · Q9ProfileRows.edge_target(false, 13, 3)
  ⟨[(37, -1), (151, 1)], 0⟩,
  -- 103 matrix[259] upper · Q9ProfileRows.chosen_degree(false, 14) [equality, left ≤ right]
  ⟨[(14, 3), (78, -1), (152, -1), (153, -1), (154, -1), (155, -1)], 0⟩,
  -- 104 matrix[260] lower · Q9ProfileRows.opposite_degree(false, 14) [equality, right ≤ left]
  ⟨[(46, -3), (78, 1), (123, 1), (138, 1), (145, 1), (156, 1)], 0⟩,
  -- 105 matrix[260] upper · Q9ProfileRows.opposite_degree(false, 14) [equality, left ≤ right]
  ⟨[(46, 3), (78, -1), (123, -1), (138, -1), (145, -1), (156, -1)], 0⟩,
  -- 106 matrix[261] upper · Q9ProfileRows.edge_source(false, 14, 0)
  ⟨[(14, -1), (152, 1)], 0⟩,
  -- 107 matrix[266] upper · Q9ProfileRows.edge_target(false, 14, 1)
  ⟨[(44, -1), (153, 1)], 0⟩,
  -- 108 matrix[269] upper · Q9ProfileRows.edge_source(false, 14, 2)
  ⟨[(14, -1), (154, 1)], 0⟩,
  -- 109 matrix[273] upper · Q9ProfileRows.edge_source(false, 14, 3)
  ⟨[(14, -1), (155, 1)], 0⟩,
  -- 110 matrix[274] upper · Q9ProfileRows.edge_target(false, 14, 3)
  ⟨[(38, -1), (155, 1)], 0⟩,
  -- 111 matrix[277] lower · Q9ProfileRows.chosen_degree(false, 15) [equality, right ≤ left]
  ⟨[(15, -3), (79, 1), (156, 1), (157, 1), (158, 1), (159, 1)], 0⟩,
  -- 112 matrix[277] upper · Q9ProfileRows.chosen_degree(false, 15) [equality, left ≤ right]
  ⟨[(15, 3), (79, -1), (156, -1), (157, -1), (158, -1), (159, -1)], 0⟩,
  -- 113 matrix[278] lower · Q9ProfileRows.opposite_degree(false, 15) [equality, right ≤ left]
  ⟨[(47, -3), (79, 1), (127, 1), (142, 1), (149, 1), (152, 1)], 0⟩,
  -- 114 matrix[280] upper · Q9ProfileRows.edge_target(false, 15, 0)
  ⟨[(46, -1), (156, 1)], 0⟩,
  -- 115 matrix[284] upper · Q9ProfileRows.edge_target(false, 15, 1)
  ⟨[(45, -1), (157, 1)], 0⟩,
  -- 116 matrix[291] upper · Q9ProfileRows.edge_source(false, 15, 3)
  ⟨[(15, -1), (159, 1)], 0⟩,
  -- 117 matrix[292] upper · Q9ProfileRows.edge_target(false, 15, 3)
  ⟨[(39, -1), (159, 1)], 0⟩,
  -- 118 matrix[295] lower · Q9ProfileRows.chosen_sum(true) [equality, right ≤ left]
  ⟨[(16, -1), (17, -1), (18, -1), (19, -1), (20, -1), (21, -1), (22, -1), (23, -1), (24, -1), (25, -1), (26, -1), (27, -1), (28, -1), (29, -1), (30, -1), (31, -1), (225, 3)], 0⟩,
  -- 119 matrix[296] lower · Q9ProfileRows.opposite_sum(true) [equality, right ≤ left]
  ⟨[(48, -1), (49, -1), (50, -1), (51, -1), (52, -1), (53, -1), (54, -1), (55, -1), (56, -1), (57, -1), (58, -1), (59, -1), (60, -1), (61, -1), (62, -1), (63, -1), (225, 3)], 0⟩,
  -- 120 matrix[297] lower · Q9ProfileRows.free_sum(true) [equality, right ≤ left]
  ⟨[(80, -1), (81, -1), (82, -1), (83, -1), (84, -1), (85, -1), (86, -1), (87, -1), (88, -1), (89, -1), (90, -1), (91, -1), (92, -1), (93, -1), (94, -1), (95, -1), (225, 5)], 0⟩,
  -- 121 matrix[298] lower · Q9ProfileRows.edge_sum(true, 0) [equality, right ≤ left]
  ⟨[(160, -1), (164, -1), (168, -1), (172, -1), (176, -1), (180, -1), (184, -1), (188, -1), (192, -1), (196, -1), (200, -1), (204, -1), (208, -1), (212, -1), (216, -1), (220, -1), (225, 1)], 0⟩,
  -- 122 matrix[298] upper · Q9ProfileRows.edge_sum(true, 0) [equality, left ≤ right]
  ⟨[(160, 1), (164, 1), (168, 1), (172, 1), (176, 1), (180, 1), (184, 1), (188, 1), (192, 1), (196, 1), (200, 1), (204, 1), (208, 1), (212, 1), (216, 1), (220, 1), (225, -1)], 0⟩,
  -- 123 matrix[299] upper · Q9ProfileRows.edge_sum(true, 1) [equality, left ≤ right]
  ⟨[(161, 1), (165, 1), (169, 1), (173, 1), (177, 1), (181, 1), (185, 1), (189, 1), (193, 1), (197, 1), (201, 1), (205, 1), (209, 1), (213, 1), (217, 1), (221, 1), (225, -1)], 0⟩,
  -- 124 matrix[300] lower · Q9ProfileRows.edge_sum(true, 2) [equality, right ≤ left]
  ⟨[(162, -1), (166, -1), (170, -1), (174, -1), (178, -1), (182, -1), (186, -1), (190, -1), (194, -1), (198, -1), (202, -1), (206, -1), (210, -1), (214, -1), (218, -1), (222, -1), (225, 1)], 0⟩,
  -- 125 matrix[301] upper · Q9ProfileRows.edge_sum(true, 3) [equality, left ≤ right]
  ⟨[(163, 1), (167, 1), (171, 1), (175, 1), (179, 1), (183, 1), (187, 1), (191, 1), (195, 1), (199, 1), (203, 1), (207, 1), (211, 1), (215, 1), (219, 1), (223, 1), (225, -1)], 0⟩,
  -- 126 matrix[302] upper · Q9ProfileRows.chosen_degree(true, 0) [equality, left ≤ right]
  ⟨[(16, 3), (80, -1), (160, -1), (161, -1), (162, -1), (163, -1)], 0⟩,
  -- 127 matrix[303] lower · Q9ProfileRows.opposite_degree(true, 0) [equality, right ≤ left]
  ⟨[(48, -3), (80, 1), (164, 1), (169, 1), (178, 1), (195, 1)], 0⟩,
  -- 128 matrix[317] upper · Q9ProfileRows.edge_target(true, 0, 3)
  ⟨[(56, -1), (163, 1)], 0⟩,
  -- 129 matrix[320] upper · Q9ProfileRows.chosen_degree(true, 1) [equality, left ≤ right]
  ⟨[(17, 3), (81, -1), (164, -1), (165, -1), (166, -1), (167, -1)], 0⟩,
  -- 130 matrix[321] lower · Q9ProfileRows.opposite_degree(true, 1) [equality, right ≤ left]
  ⟨[(49, -3), (81, 1), (160, 1), (173, 1), (182, 1), (199, 1)], 0⟩,
  -- 131 matrix[327] upper · Q9ProfileRows.edge_target(true, 1, 1)
  ⟨[(51, -1), (165, 1)], 0⟩,
  -- 132 matrix[335] upper · Q9ProfileRows.edge_target(true, 1, 3)
  ⟨[(57, -1), (167, 1)], 0⟩,
  -- 133 matrix[338] lower · Q9ProfileRows.chosen_degree(true, 2) [equality, right ≤ left]
  ⟨[(18, -3), (82, 1), (168, 1), (169, 1), (170, 1), (171, 1)], 0⟩,
  -- 134 matrix[338] upper · Q9ProfileRows.chosen_degree(true, 2) [equality, left ≤ right]
  ⟨[(18, 3), (82, -1), (168, -1), (169, -1), (170, -1), (171, -1)], 0⟩,
  -- 135 matrix[339] lower · Q9ProfileRows.opposite_degree(true, 2) [equality, right ≤ left]
  ⟨[(50, -3), (82, 1), (161, 1), (172, 1), (186, 1), (203, 1)], 0⟩,
  -- 136 matrix[341] upper · Q9ProfileRows.edge_target(true, 2, 0)
  ⟨[(51, -1), (168, 1)], 0⟩,
  -- 137 matrix[353] upper · Q9ProfileRows.edge_target(true, 2, 3)
  ⟨[(58, -1), (171, 1)], 0⟩,
  -- 138 matrix[356] lower · Q9ProfileRows.chosen_degree(true, 3) [equality, right ≤ left]
  ⟨[(19, -3), (83, 1), (172, 1), (173, 1), (174, 1), (175, 1)], 0⟩,
  -- 139 matrix[356] upper · Q9ProfileRows.chosen_degree(true, 3) [equality, left ≤ right]
  ⟨[(19, 3), (83, -1), (172, -1), (173, -1), (174, -1), (175, -1)], 0⟩,
  -- 140 matrix[357] lower · Q9ProfileRows.opposite_degree(true, 3) [equality, right ≤ left]
  ⟨[(51, -3), (83, 1), (165, 1), (168, 1), (190, 1), (207, 1)], 0⟩,
  -- 141 matrix[357] upper · Q9ProfileRows.opposite_degree(true, 3) [equality, left ≤ right]
  ⟨[(51, 3), (83, -1), (165, -1), (168, -1), (190, -1), (207, -1)], 0⟩,
  -- 142 matrix[371] upper · Q9ProfileRows.edge_target(true, 3, 3)
  ⟨[(59, -1), (175, 1)], 0⟩,
  -- 143 matrix[374] upper · Q9ProfileRows.chosen_degree(true, 4) [equality, left ≤ right]
  ⟨[(20, 3), (84, -1), (176, -1), (177, -1), (178, -1), (179, -1)], 0⟩,
  -- 144 matrix[375] lower · Q9ProfileRows.opposite_degree(true, 4) [equality, right ≤ left]
  ⟨[(52, -3), (84, 1), (162, 1), (180, 1), (185, 1), (211, 1)], 0⟩,
  -- 145 matrix[392] upper · Q9ProfileRows.chosen_degree(true, 5) [equality, left ≤ right]
  ⟨[(21, 3), (85, -1), (180, -1), (181, -1), (182, -1), (183, -1)], 0⟩,
  -- 146 matrix[393] lower · Q9ProfileRows.opposite_degree(true, 5) [equality, right ≤ left]
  ⟨[(53, -3), (85, 1), (166, 1), (176, 1), (189, 1), (215, 1)], 0⟩,
  -- 147 matrix[399] upper · Q9ProfileRows.edge_target(true, 5, 1)
  ⟨[(55, -1), (181, 1)], 0⟩,
  -- 148 matrix[410] lower · Q9ProfileRows.chosen_degree(true, 6) [equality, right ≤ left]
  ⟨[(22, -3), (86, 1), (184, 1), (185, 1), (186, 1), (187, 1)], 0⟩,
  -- 149 matrix[410] upper · Q9ProfileRows.chosen_degree(true, 6) [equality, left ≤ right]
  ⟨[(22, 3), (86, -1), (184, -1), (185, -1), (186, -1), (187, -1)], 0⟩,
  -- 150 matrix[411] lower · Q9ProfileRows.opposite_degree(true, 6) [equality, right ≤ left]
  ⟨[(54, -3), (86, 1), (170, 1), (177, 1), (188, 1), (219, 1)], 0⟩,
  -- 151 matrix[413] upper · Q9ProfileRows.edge_target(true, 6, 0)
  ⟨[(55, -1), (184, 1)], 0⟩,
  -- 152 matrix[425] upper · Q9ProfileRows.edge_target(true, 6, 3)
  ⟨[(62, -1), (187, 1)], 0⟩,
  -- 153 matrix[428] lower · Q9ProfileRows.chosen_degree(true, 7) [equality, right ≤ left]
  ⟨[(23, -3), (87, 1), (188, 1), (189, 1), (190, 1), (191, 1)], 0⟩,
  -- 154 matrix[428] upper · Q9ProfileRows.chosen_degree(true, 7) [equality, left ≤ right]
  ⟨[(23, 3), (87, -1), (188, -1), (189, -1), (190, -1), (191, -1)], 0⟩,
  -- 155 matrix[429] lower · Q9ProfileRows.opposite_degree(true, 7) [equality, right ≤ left]
  ⟨[(55, -3), (87, 1), (174, 1), (181, 1), (184, 1), (223, 1)], 0⟩,
  -- 156 matrix[429] upper · Q9ProfileRows.opposite_degree(true, 7) [equality, left ≤ right]
  ⟨[(55, 3), (87, -1), (174, -1), (181, -1), (184, -1), (223, -1)], 0⟩,
  -- 157 matrix[446] lower · Q9ProfileRows.chosen_degree(true, 8) [equality, right ≤ left]
  ⟨[(24, -3), (88, 1), (192, 1), (193, 1), (194, 1), (195, 1)], 0⟩,
  -- 158 matrix[446] upper · Q9ProfileRows.chosen_degree(true, 8) [equality, left ≤ right]
  ⟨[(24, 3), (88, -1), (192, -1), (193, -1), (194, -1), (195, -1)], 0⟩,
  -- 159 matrix[447] lower · Q9ProfileRows.opposite_degree(true, 8) [equality, right ≤ left]
  ⟨[(56, -3), (88, 1), (163, 1), (196, 1), (201, 1), (210, 1)], 0⟩,
  -- 160 matrix[447] upper · Q9ProfileRows.opposite_degree(true, 8) [equality, left ≤ right]
  ⟨[(56, 3), (88, -1), (163, -1), (196, -1), (201, -1), (210, -1)], 0⟩,
  -- 161 matrix[464] lower · Q9ProfileRows.chosen_degree(true, 9) [equality, right ≤ left]
  ⟨[(25, -3), (89, 1), (196, 1), (197, 1), (198, 1), (199, 1)], 0⟩,
  -- 162 matrix[464] upper · Q9ProfileRows.chosen_degree(true, 9) [equality, left ≤ right]
  ⟨[(25, 3), (89, -1), (196, -1), (197, -1), (198, -1), (199, -1)], 0⟩,
  -- 163 matrix[465] lower · Q9ProfileRows.opposite_degree(true, 9) [equality, right ≤ left]
  ⟨[(57, -3), (89, 1), (167, 1), (192, 1), (205, 1), (214, 1)], 0⟩,
  -- 164 matrix[465] upper · Q9ProfileRows.opposite_degree(true, 9) [equality, left ≤ right]
  ⟨[(57, 3), (89, -1), (167, -1), (192, -1), (205, -1), (214, -1)], 0⟩,
  -- 165 matrix[482] lower · Q9ProfileRows.chosen_degree(true, 10) [equality, right ≤ left]
  ⟨[(26, -3), (90, 1), (200, 1), (201, 1), (202, 1), (203, 1)], 0⟩,
  -- 166 matrix[483] upper · Q9ProfileRows.opposite_degree(true, 10) [equality, left ≤ right]
  ⟨[(58, 3), (90, -1), (171, -1), (193, -1), (204, -1), (218, -1)], 0⟩,
  -- 167 matrix[500] lower · Q9ProfileRows.chosen_degree(true, 11) [equality, right ≤ left]
  ⟨[(27, -3), (91, 1), (204, 1), (205, 1), (206, 1), (207, 1)], 0⟩,
  -- 168 matrix[501] upper · Q9ProfileRows.opposite_degree(true, 11) [equality, left ≤ right]
  ⟨[(59, 3), (91, -1), (175, -1), (197, -1), (200, -1), (222, -1)], 0⟩,
  -- 169 matrix[502] upper · Q9ProfileRows.edge_source(true, 11, 0)
  ⟨[(27, -1), (204, 1)], 0⟩,
  -- 170 matrix[506] upper · Q9ProfileRows.edge_source(true, 11, 1)
  ⟨[(27, -1), (205, 1)], 0⟩,
  -- 171 matrix[510] upper · Q9ProfileRows.edge_source(true, 11, 2)
  ⟨[(27, -1), (206, 1)], 0⟩,
  -- 172 matrix[518] lower · Q9ProfileRows.chosen_degree(true, 12) [equality, right ≤ left]
  ⟨[(28, -3), (92, 1), (208, 1), (209, 1), (210, 1), (211, 1)], 0⟩,
  -- 173 matrix[518] upper · Q9ProfileRows.chosen_degree(true, 12) [equality, left ≤ right]
  ⟨[(28, 3), (92, -1), (208, -1), (209, -1), (210, -1), (211, -1)], 0⟩,
  -- 174 matrix[519] lower · Q9ProfileRows.opposite_degree(true, 12) [equality, right ≤ left]
  ⟨[(60, -3), (92, 1), (179, 1), (194, 1), (212, 1), (217, 1)], 0⟩,
  -- 175 matrix[519] upper · Q9ProfileRows.opposite_degree(true, 12) [equality, left ≤ right]
  ⟨[(60, 3), (92, -1), (179, -1), (194, -1), (212, -1), (217, -1)], 0⟩,
  -- 176 matrix[525] upper · Q9ProfileRows.edge_target(true, 12, 1)
  ⟨[(62, -1), (209, 1)], 0⟩,
  -- 177 matrix[529] upper · Q9ProfileRows.edge_target(true, 12, 2)
  ⟨[(56, -1), (210, 1)], 0⟩,
  -- 178 matrix[536] lower · Q9ProfileRows.chosen_degree(true, 13) [equality, right ≤ left]
  ⟨[(29, -3), (93, 1), (212, 1), (213, 1), (214, 1), (215, 1)], 0⟩,
  -- 179 matrix[536] upper · Q9ProfileRows.chosen_degree(true, 13) [equality, left ≤ right]
  ⟨[(29, 3), (93, -1), (212, -1), (213, -1), (214, -1), (215, -1)], 0⟩,
  -- 180 matrix[537] lower · Q9ProfileRows.opposite_degree(true, 13) [equality, right ≤ left]
  ⟨[(61, -3), (93, 1), (183, 1), (198, 1), (208, 1), (221, 1)], 0⟩,
  -- 181 matrix[543] upper · Q9ProfileRows.edge_target(true, 13, 1)
  ⟨[(63, -1), (213, 1)], 0⟩,
  -- 182 matrix[547] upper · Q9ProfileRows.edge_target(true, 13, 2)
  ⟨[(57, -1), (214, 1)], 0⟩,
  -- 183 matrix[554] lower · Q9ProfileRows.chosen_degree(true, 14) [equality, right ≤ left]
  ⟨[(30, -3), (94, 1), (216, 1), (217, 1), (218, 1), (219, 1)], 0⟩,
  -- 184 matrix[555] upper · Q9ProfileRows.opposite_degree(true, 14) [equality, left ≤ right]
  ⟨[(62, 3), (94, -1), (187, -1), (202, -1), (209, -1), (220, -1)], 0⟩,
  -- 185 matrix[565] upper · Q9ProfileRows.edge_target(true, 14, 2)
  ⟨[(58, -1), (218, 1)], 0⟩,
  -- 186 matrix[572] lower · Q9ProfileRows.chosen_degree(true, 15) [equality, right ≤ left]
  ⟨[(31, -3), (95, 1), (220, 1), (221, 1), (222, 1), (223, 1)], 0⟩,
  -- 187 matrix[573] upper · Q9ProfileRows.opposite_degree(true, 15) [equality, left ≤ right]
  ⟨[(63, 3), (95, -1), (191, -1), (206, -1), (213, -1), (216, -1)], 0⟩,
  -- 188 matrix[583] upper · Q9ProfileRows.edge_target(true, 15, 2)
  ⟨[(59, -1), (222, 1)], 0⟩,
  -- 189 matrix[590] lower · Q9ProfileRows.direction_sum() [equality, right ≤ left]
  ⟨[(224, -1), (225, -1)], -43⟩,
  -- 190 matrix[591] upper · Q9ProfileRows.total_cap(0)
  ⟨[(0, 1), (16, 1), (32, 1), (48, 1)], 17⟩,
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
  -- 197 matrix[606] upper · Q9ProfileRows.mixed_one_hot(4) [equality, left ≤ right]
  ⟨[(236, 1), (237, 1), (238, 1), (239, 1), (240, 1), (241, 1), (242, 1), (243, 1), (244, 1), (245, 1)], 1⟩,
  -- 198 matrix[607] upper · Q9ProfileRows.mixed_chosen(false, 4) [equality, left ≤ right]
  ⟨[(4, 1), (236, -1), (237, -1), (238, -1), (239, -1), (240, -1), (241, -2), (242, -2), (243, -3), (244, -4), (245, -5)], 0⟩,
  -- 199 matrix[608] upper · Q9ProfileRows.mixed_chosen(true, 4) [equality, left ≤ right]
  ⟨[(20, 1), (236, -1), (237, -2), (238, -3), (239, -4), (240, -5), (241, -1), (242, -2), (243, -1), (244, -1), (245, -1)], 0⟩,
  -- 200 matrix[609] upper · Q9ProfileRows.mixed_opposite_cap(4)
  ⟨[(36, 1), (52, 1), (236, -15), (237, -14), (238, -13), (239, -11), (240, -9), (241, -14), (242, -13), (243, -13), (244, -11), (245, -9)], 0⟩,
  -- 201 matrix[610] upper · Q9ProfileRows.total_cap(5)
  ⟨[(5, 1), (21, 1), (37, 1), (53, 1)], 17⟩,
  -- 202 matrix[611] upper · Q9ProfileRows.exposed_joint_cap(true, 5)
  ⟨[(5, 2), (21, 2), (37, 1), (53, 1)], 29⟩,
  -- 203 matrix[613] upper · Q9ProfileRows.total_cap(6)
  ⟨[(6, 1), (22, 1), (38, 1), (54, 1)], 17⟩,
  -- 204 matrix[614] upper · Q9ProfileRows.exposed_joint_cap(true, 6)
  ⟨[(6, 2), (22, 2), (38, 1), (54, 1)], 29⟩,
  -- 205 matrix[617] upper · Q9ProfileRows.mixed_one_hot(7) [equality, left ≤ right]
  ⟨[(246, 1), (247, 1), (248, 1), (249, 1), (250, 1), (251, 1), (252, 1), (253, 1), (254, 1), (255, 1)], 1⟩,
  -- 206 matrix[618] upper · Q9ProfileRows.mixed_chosen(false, 7) [equality, left ≤ right]
  ⟨[(7, 1), (246, -1), (247, -1), (248, -1), (249, -1), (250, -1), (251, -2), (252, -2), (253, -3), (254, -4), (255, -5)], 0⟩,
  -- 207 matrix[619] upper · Q9ProfileRows.mixed_chosen(true, 7) [equality, left ≤ right]
  ⟨[(23, 1), (246, -1), (247, -2), (248, -3), (249, -4), (250, -5), (251, -1), (252, -2), (253, -1), (254, -1), (255, -1)], 0⟩,
  -- 208 matrix[620] upper · Q9ProfileRows.mixed_opposite_cap(7)
  ⟨[(39, 1), (55, 1), (246, -15), (247, -14), (248, -13), (249, -11), (250, -9), (251, -14), (252, -13), (253, -13), (254, -11), (255, -9)], 0⟩,
  -- 209 matrix[622] upper · Q9ProfileRows.mixed_one_hot(8) [equality, left ≤ right]
  ⟨[(256, 1), (257, 1), (258, 1), (259, 1), (260, 1), (261, 1), (262, 1), (263, 1), (264, 1), (265, 1)], 1⟩,
  -- 210 matrix[623] upper · Q9ProfileRows.mixed_chosen(false, 8) [equality, left ≤ right]
  ⟨[(8, 1), (256, -1), (257, -1), (258, -1), (259, -1), (260, -1), (261, -2), (262, -2), (263, -3), (264, -4), (265, -5)], 0⟩,
  -- 211 matrix[624] upper · Q9ProfileRows.mixed_chosen(true, 8) [equality, left ≤ right]
  ⟨[(24, 1), (256, -1), (257, -2), (258, -3), (259, -4), (260, -5), (261, -1), (262, -2), (263, -1), (264, -1), (265, -1)], 0⟩,
  -- 212 matrix[625] upper · Q9ProfileRows.mixed_opposite_cap(8)
  ⟨[(40, 1), (56, 1), (256, -15), (257, -14), (258, -13), (259, -11), (260, -9), (261, -14), (262, -13), (263, -13), (264, -11), (265, -9)], 0⟩,
  -- 213 matrix[627] upper · Q9ProfileRows.mixed_one_hot(9) [equality, left ≤ right]
  ⟨[(266, 1), (267, 1), (268, 1), (269, 1), (270, 1), (271, 1), (272, 1), (273, 1), (274, 1), (275, 1)], 1⟩,
  -- 214 matrix[628] upper · Q9ProfileRows.mixed_chosen(false, 9) [equality, left ≤ right]
  ⟨[(9, 1), (266, -1), (267, -1), (268, -1), (269, -1), (270, -1), (271, -2), (272, -2), (273, -3), (274, -4), (275, -5)], 0⟩,
  -- 215 matrix[629] upper · Q9ProfileRows.mixed_chosen(true, 9) [equality, left ≤ right]
  ⟨[(25, 1), (266, -1), (267, -2), (268, -3), (269, -4), (270, -5), (271, -1), (272, -2), (273, -1), (274, -1), (275, -1)], 0⟩,
  -- 216 matrix[630] upper · Q9ProfileRows.mixed_opposite_cap(9)
  ⟨[(41, 1), (57, 1), (266, -15), (267, -14), (268, -13), (269, -11), (270, -9), (271, -14), (272, -13), (273, -13), (274, -11), (275, -9)], 0⟩,
  -- 217 matrix[632] upper · Q9ProfileRows.mixed_one_hot(10) [equality, left ≤ right]
  ⟨[(276, 1), (277, 1), (278, 1), (279, 1), (280, 1), (281, 1), (282, 1), (283, 1), (284, 1), (285, 1)], 1⟩,
  -- 218 matrix[633] upper · Q9ProfileRows.mixed_chosen(false, 10) [equality, left ≤ right]
  ⟨[(10, 1), (276, -1), (277, -1), (278, -1), (279, -1), (280, -1), (281, -2), (282, -2), (283, -3), (284, -4), (285, -5)], 0⟩,
  -- 219 matrix[634] upper · Q9ProfileRows.mixed_chosen(true, 10) [equality, left ≤ right]
  ⟨[(26, 1), (276, -1), (277, -2), (278, -3), (279, -4), (280, -5), (281, -1), (282, -2), (283, -1), (284, -1), (285, -1)], 0⟩,
  -- 220 matrix[635] upper · Q9ProfileRows.mixed_opposite_cap(10)
  ⟨[(42, 1), (58, 1), (276, -15), (277, -14), (278, -13), (279, -11), (280, -9), (281, -14), (282, -13), (283, -13), (284, -11), (285, -9)], 0⟩,
  -- 221 matrix[636] upper · Q9ProfileRows.total_cap(11)
  ⟨[(11, 1), (27, 1), (43, 1), (59, 1)], 17⟩,
  -- 222 matrix[637] upper · Q9ProfileRows.exposed_joint_cap(false, 11)
  ⟨[(11, 2), (27, 2), (43, 1), (59, 1)], 29⟩,
  -- 223 matrix[639] upper · Q9ProfileRows.total_cap(12)
  ⟨[(12, 1), (28, 1), (44, 1), (60, 1)], 17⟩,
  -- 224 matrix[640] upper · Q9ProfileRows.exposed_joint_cap(true, 12)
  ⟨[(12, 2), (28, 2), (44, 1), (60, 1)], 29⟩,
  -- 225 matrix[642] upper · Q9ProfileRows.total_cap(13)
  ⟨[(13, 1), (29, 1), (45, 1), (61, 1)], 17⟩,
  -- 226 matrix[646] upper · Q9ProfileRows.mixed_one_hot(14) [equality, left ≤ right]
  ⟨[(286, 1), (287, 1), (288, 1), (289, 1), (290, 1), (291, 1), (292, 1), (293, 1), (294, 1), (295, 1)], 1⟩,
  -- 227 matrix[647] upper · Q9ProfileRows.mixed_chosen(false, 14) [equality, left ≤ right]
  ⟨[(14, 1), (286, -1), (287, -1), (288, -1), (289, -1), (290, -1), (291, -2), (292, -2), (293, -3), (294, -4), (295, -5)], 0⟩,
  -- 228 matrix[648] upper · Q9ProfileRows.mixed_chosen(true, 14) [equality, left ≤ right]
  ⟨[(30, 1), (286, -1), (287, -2), (288, -3), (289, -4), (290, -5), (291, -1), (292, -2), (293, -1), (294, -1), (295, -1)], 0⟩,
  -- 229 matrix[649] upper · Q9ProfileRows.mixed_opposite_cap(14)
  ⟨[(46, 1), (62, 1), (286, -15), (287, -14), (288, -13), (289, -11), (290, -9), (291, -14), (292, -13), (293, -13), (294, -11), (295, -9)], 0⟩,
  -- 230 matrix[651] upper · Q9ProfileRows.mixed_one_hot(15) [equality, left ≤ right]
  ⟨[(296, 1), (297, 1), (298, 1), (299, 1), (300, 1), (301, 1), (302, 1), (303, 1), (304, 1), (305, 1)], 1⟩,
  -- 231 matrix[652] upper · Q9ProfileRows.mixed_chosen(false, 15) [equality, left ≤ right]
  ⟨[(15, 1), (296, -1), (297, -1), (298, -1), (299, -1), (300, -1), (301, -2), (302, -2), (303, -3), (304, -4), (305, -5)], 0⟩,
  -- 232 matrix[653] upper · Q9ProfileRows.mixed_chosen(true, 15) [equality, left ≤ right]
  ⟨[(31, 1), (296, -1), (297, -2), (298, -3), (299, -4), (300, -5), (301, -1), (302, -2), (303, -1), (304, -1), (305, -1)], 0⟩,
  -- 233 matrix[654] upper · Q9ProfileRows.mixed_opposite_cap(15)
  ⟨[(47, 1), (63, 1), (296, -15), (297, -14), (298, -13), (299, -11), (300, -9), (301, -14), (302, -13), (303, -13), (304, -11), (305, -9)], 0⟩,
  -- 234 matrix[658] upper · Q9ProfileRows.exposure_link(false, 11, 2)
  ⟨[(300, 1), (306, -1)], 0⟩,
  -- 235 matrix[659] upper · Q9ProfileRows.exposure_cap(false, 11)
  ⟨[(11, 1), (306, 6)], 14⟩,
  -- 236 matrix[660] upper · Q9ProfileRows.exposure_link(true, 0, 3)
  ⟨[(265, 1), (307, -1)], 0⟩,
  -- 237 matrix[662] upper · Q9ProfileRows.exposure_cap(true, 0)
  ⟨[(16, 1), (307, 6)], 14⟩,
  -- 238 matrix[663] upper · Q9ProfileRows.exposure_link(true, 1, 3)
  ⟨[(275, 1), (308, -1)], 0⟩,
  -- 239 matrix[664] upper · Q9ProfileRows.exposure_link(true, 1, 1)
  ⟨[(235, 1), (308, -1)], 0⟩,
  -- 240 matrix[665] upper · Q9ProfileRows.exposure_cap(true, 1)
  ⟨[(17, 1), (308, 6)], 14⟩,
  -- 241 matrix[666] upper · Q9ProfileRows.exposure_link(true, 2, 3)
  ⟨[(285, 1), (309, -1)], 0⟩,
  -- 242 matrix[667] upper · Q9ProfileRows.exposure_link(true, 2, 0)
  ⟨[(235, 1), (309, -1)], 0⟩,
  -- 243 matrix[668] upper · Q9ProfileRows.exposure_cap(true, 2)
  ⟨[(18, 1), (309, 6)], 14⟩,
  -- 244 matrix[670] upper · Q9ProfileRows.exposure_link(true, 5, 1)
  ⟨[(255, 1), (310, -1)], 0⟩,
  -- 245 matrix[671] upper · Q9ProfileRows.exposure_cap(true, 5)
  ⟨[(21, 1), (310, 6)], 14⟩,
  -- 246 matrix[673] upper · Q9ProfileRows.exposure_link(true, 6, 3)
  ⟨[(295, 1), (311, -1)], 0⟩,
  -- 247 matrix[674] upper · Q9ProfileRows.exposure_link(true, 6, 0)
  ⟨[(255, 1), (311, -1)], 0⟩,
  -- 248 matrix[675] upper · Q9ProfileRows.exposure_cap(true, 6)
  ⟨[(22, 1), (311, 6)], 14⟩,
  -- 249 matrix[676] upper · Q9ProfileRows.exposure_link(true, 12, 2)
  ⟨[(265, 1), (312, -1)], 0⟩,
  -- 250 matrix[678] upper · Q9ProfileRows.exposure_link(true, 12, 1)
  ⟨[(295, 1), (312, -1)], 0⟩,
  -- 251 matrix[679] upper · Q9ProfileRows.exposure_cap(true, 12)
  ⟨[(28, 1), (312, 6)], 14⟩,
  -- 252 matrix[680] upper · Q9ProfileRows.exposure_link(true, 13, 2)
  ⟨[(275, 1), (313, -1)], 0⟩,
  -- 253 matrix[681] upper · Q9ProfileRows.exposure_link(true, 13, 1)
  ⟨[(305, 1), (313, -1)], 0⟩,
  -- 254 matrix[682] upper · Q9ProfileRows.exposure_cap(true, 13)
  ⟨[(29, 1), (313, 6)], 14⟩,
  -- 255 matrix[690] upper · Q9ProfileRows.midpoint_caps.2(11, 1, 3, 3, 1)
  ⟨[(1, 2), (3, 2), (11, 2), (17, 2), (19, 2), (27, 2), (33, 1), (35, 1), (43, 1), (49, 1), (51, 1), (59, 1)], 76⟩,
  -- 256 matrix[692] upper · Q9ProfileRows.midpoint_caps.2(11, 2, 3, 3, 0)
  ⟨[(2, 2), (3, 2), (11, 2), (18, 2), (19, 2), (27, 2), (34, 1), (35, 1), (43, 1), (50, 1), (51, 1), (59, 1)], 76⟩,
  -- 257 matrix[693] upper · Q9ProfileRows.midpoint_caps.2(11, 13, 9, 1, 2)
  ⟨[(9, 2), (11, 2), (13, 2), (25, 2), (27, 2), (29, 2), (41, 1), (43, 1), (45, 1), (57, 1), (59, 1), (61, 1)], 76⟩,
  -- 258 matrix[694] upper · Q9ProfileRows.midpoint_caps.2(11, 13, 15, 2, 1)
  ⟨[(11, 2), (13, 2), (15, 2), (27, 2), (29, 2), (31, 2), (43, 1), (45, 1), (47, 1), (59, 1), (61, 1), (63, 1)], 76⟩,
  -- 259 matrix[829] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 11, 0)
  ⟨[(11, 1), (58, 1)], 16⟩,
  -- 260 matrix[832] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 11, 1)
  ⟨[(11, 1), (57, 1)], 16⟩,
  -- 261 matrix[835] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 11, 2)
  ⟨[(11, 1), (63, 1)], 16⟩,
  -- 262 matrix[838] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 11, 3)
  ⟨[(11, 1), (51, 1)], 16⟩,
  -- 263 matrix[888] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 3)
  ⟨[(51, 1), (226, -9), (227, -9), (228, -9), (229, -9), (230, -9), (231, -8), (232, -8), (233, -7), (234, -3), (235, -3)], 0⟩,
  -- 264 matrix[891] upper · Q9ProfileRows.mixed_free_selector(false, 4)
  ⟨[(4, -3), (68, 1), (245, 3)], 0⟩,
  -- 265 matrix[892] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 4)
  ⟨[(52, 1), (236, -9), (237, -9), (238, -9), (239, -9), (240, -9), (241, -8), (242, -8), (243, -7), (244, -3), (245, -3)], 0⟩,
  -- 266 matrix[896] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 7)
  ⟨[(55, 1), (246, -9), (247, -9), (248, -9), (249, -9), (250, -9), (251, -8), (252, -8), (253, -7), (254, -3), (255, -3)], 0⟩,
  -- 267 matrix[900] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 8)
  ⟨[(56, 1), (256, -9), (257, -9), (258, -9), (259, -9), (260, -9), (261, -8), (262, -8), (263, -7), (264, -3), (265, -3)], 0⟩,
  -- 268 matrix[902] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 8)
  ⟨[(40, 2), (72, -1), (265, 32)], 32⟩,
  -- 269 matrix[904] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 9)
  ⟨[(57, 1), (266, -9), (267, -9), (268, -9), (269, -9), (270, -9), (271, -8), (272, -8), (273, -7), (274, -3), (275, -3)], 0⟩,
  -- 270 matrix[906] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 9)
  ⟨[(41, 2), (73, -1), (275, 32)], 32⟩,
  -- 271 matrix[908] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 10)
  ⟨[(58, 1), (276, -9), (277, -9), (278, -9), (279, -9), (280, -9), (281, -8), (282, -8), (283, -7), (284, -3), (285, -3)], 0⟩,
  -- 272 matrix[910] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 10)
  ⟨[(42, 2), (74, -1), (285, 32)], 32⟩,
  -- 273 matrix[911] upper · Q9ProfileRows.mixed_free_selector(false, 14)
  ⟨[(14, -3), (78, 1), (295, 3)], 0⟩,
  -- 274 matrix[912] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 14)
  ⟨[(62, 1), (286, -9), (287, -9), (288, -9), (289, -9), (290, -9), (291, -8), (292, -8), (293, -7), (294, -3), (295, -3)], 0⟩,
  -- 275 matrix[916] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 15)
  ⟨[(63, 1), (296, -9), (297, -9), (298, -9), (299, -9), (300, -9), (301, -8), (302, -8), (303, -7), (304, -3), (305, -3)], 0⟩,
  -- 276 matrix[918] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 15)
  ⟨[(47, 2), (79, -1), (305, 32)], 32⟩,
  -- 277 matrix[919] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.1(false, 11, 0)
  ⟨[(11, 5), (75, 1)], 74⟩,
  -- 278 matrix[920] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.2(false, 11, 0)
  ⟨[(11, 2), (43, 1), (59, 2)], 29⟩,
  -- 279 matrix[924] upper · Q9ProfileRows.edge_overlap(true, 0, 1)
  ⟨[(16, 1), (50, 1), (161, -1)], 16⟩,
  -- 280 matrix[927] upper · Q9ProfileRows.edge_overlap(true, 0, 2)
  ⟨[(16, 1), (52, 1), (162, -1)], 16⟩,
  -- 281 matrix[948] upper · Q9ProfileRows.edge_overlap(true, 2, 1)
  ⟨[(18, 1), (48, 1), (169, -1)], 16⟩,
  -- 282 matrix[981] upper · Q9ProfileRows.edge_overlap(true, 5, 0)
  ⟨[(21, 1), (52, 1), (180, -1)], 16⟩,
  -- 283 matrix[990] upper · Q9ProfileRows.edge_overlap(true, 5, 3)
  ⟨[(21, 1), (61, 1), (183, -1)], 16⟩,
  -- 284 matrix[996] upper · Q9ProfileRows.edge_overlap(true, 6, 1)
  ⟨[(22, 1), (52, 1), (185, -1)], 16⟩,
  -- 285 matrix[999] upper · Q9ProfileRows.edge_overlap(true, 6, 2)
  ⟨[(22, 1), (50, 1), (186, -1)], 16⟩,
  -- 286 matrix[1073] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 12, 2)
  ⟨[(28, 1), (40, 1)], 16⟩,
  -- 287 matrix[1074] upper · Q9ProfileRows.edge_overlap(true, 12, 3)
  ⟨[(28, 1), (52, 1), (211, -1)], 16⟩,
  -- 288 matrix[1086] upper · Q9ProfileRows.edge_overlap(true, 13, 3)
  ⟨[(29, 1), (53, 1), (215, -1)], 16⟩,
  -- 289 matrix[1113] upper · Q9ProfileRows.mixed_free_selector(true, 3)
  ⟨[(19, -3), (83, 1), (230, 3)], 0⟩,
  -- 290 matrix[1117] upper · Q9ProfileRows.mixed_free_selector(true, 4)
  ⟨[(20, -3), (84, 1), (240, 3)], 0⟩,
  -- 291 matrix[1120] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 4)
  ⟨[(52, 2), (84, -1), (240, 32)], 32⟩,
  -- 292 matrix[1124] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 7)
  ⟨[(55, 2), (87, -1), (250, 32)], 32⟩,
  -- 293 matrix[1125] upper · Q9ProfileRows.mixed_free_selector(true, 8)
  ⟨[(24, -3), (88, 1), (260, 3)], 0⟩,
  -- 294 matrix[1128] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 8)
  ⟨[(56, 2), (88, -1), (260, 32)], 32⟩,
  -- 295 matrix[1133] upper · Q9ProfileRows.mixed_free_selector(true, 10)
  ⟨[(26, -3), (90, 1), (280, 3)], 0⟩,
  -- 296 matrix[1137] upper · Q9ProfileRows.mixed_free_selector(true, 14)
  ⟨[(30, -3), (94, 1), (290, 3)], 0⟩,
  -- 297 matrix[1140] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 14)
  ⟨[(62, 2), (94, -1), (290, 32)], 32⟩,
  -- 298 matrix[1141] upper · Q9ProfileRows.mixed_free_selector(true, 15)
  ⟨[(31, -3), (95, 1), (300, 3)], 0⟩,
  -- 299 matrix[1145] upper · Q9ProfileRows.opposite_zero_of_mixed_degree_le_two(true, 0)
  ⟨[(32, 1)], 0⟩,
  -- 300 matrix[1154] upper · Q9ProfileRows.opposite_zero_of_mixed_degree_le_two(true, 5)
  ⟨[(37, 1)], 0⟩,
  -- 301 matrix[1158] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.2(true, 6, 0)
  ⟨[(22, 2), (38, 2), (54, 1)], 29⟩,
  -- 302 matrix[1160] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.2(true, 12, 1)
  ⟨[(28, 2), (44, 2), (60, 1)], 29⟩,
  -- 303 matrix[1161] upper · Q9ProfileRows.opposite_zero_of_mixed_degree_le_two(true, 13)
  ⟨[(45, 1)], 0⟩,
  -- 304 root lower column 14 · Q9ProfileRows.chosen_lower_mixed for .chosen false 14
  ⟨[(14, -1)], -1⟩,
  -- 305 root lower column 19 · Q9ProfileRows.chosen_lower_mixed for .chosen true 3
  ⟨[(19, -1)], -1⟩,
  -- 306 root lower column 25 · Q9ProfileRows.chosen_lower_mixed for .chosen true 9
  ⟨[(25, -1)], -1⟩,
  -- 307 root lower column 26 · Q9ProfileRows.chosen_lower_mixed for .chosen true 10
  ⟨[(26, -1)], -1⟩,
  -- 308 root lower column 31 · Q9ProfileRows.chosen_lower_mixed for .chosen true 15
  ⟨[(31, -1)], -1⟩,
  -- 309 root lower column 32 · Q9ProfileRows.eval_nonneg for .opposite false 0
  ⟨[(32, -1)], 0⟩,
  -- 310 root lower column 33 · Q9ProfileRows.eval_nonneg for .opposite false 1
  ⟨[(33, -1)], 0⟩,
  -- 311 root lower column 34 · Q9ProfileRows.eval_nonneg for .opposite false 2
  ⟨[(34, -1)], 0⟩,
  -- 312 root lower column 37 · Q9ProfileRows.eval_nonneg for .opposite false 5
  ⟨[(37, -1)], 0⟩,
  -- 313 root lower column 38 · Q9ProfileRows.eval_nonneg for .opposite false 6
  ⟨[(38, -1)], 0⟩,
  -- 314 root lower column 44 · Q9ProfileRows.eval_nonneg for .opposite false 12
  ⟨[(44, -1)], 0⟩,
  -- 315 root lower column 45 · Q9ProfileRows.eval_nonneg for .opposite false 13
  ⟨[(45, -1)], 0⟩,
  -- 316 root lower column 59 · Q9ProfileRows.eval_nonneg for .opposite true 11
  ⟨[(59, -1)], 0⟩,
  -- 317 root lower column 64 · Q9ProfileRows.eval_nonneg for .free false 0
  ⟨[(64, -1)], 0⟩,
  -- 318 root lower column 65 · Q9ProfileRows.eval_nonneg for .free false 1
  ⟨[(65, -1)], 0⟩,
  -- 319 root lower column 66 · Q9ProfileRows.eval_nonneg for .free false 2
  ⟨[(66, -1)], 0⟩,
  -- 320 root lower column 69 · Q9ProfileRows.eval_nonneg for .free false 5
  ⟨[(69, -1)], 0⟩,
  -- 321 root lower column 70 · Q9ProfileRows.eval_nonneg for .free false 6
  ⟨[(70, -1)], 0⟩,
  -- 322 root lower column 76 · Q9ProfileRows.eval_nonneg for .free false 12
  ⟨[(76, -1)], 0⟩,
  -- 323 root lower column 77 · Q9ProfileRows.eval_nonneg for .free false 13
  ⟨[(77, -1)], 0⟩,
  -- 324 root lower column 96 · Q9ProfileRows.eval_nonneg for .edge false 0 0
  ⟨[(96, -1)], 0⟩,
  -- 325 root lower column 98 · Q9ProfileRows.eval_nonneg for .edge false 0 2
  ⟨[(98, -1)], 0⟩,
  -- 326 root lower column 108 · Q9ProfileRows.eval_nonneg for .edge false 3 0
  ⟨[(108, -1)], 0⟩,
  -- 327 root lower column 109 · Q9ProfileRows.eval_nonneg for .edge false 3 1
  ⟨[(109, -1)], 0⟩,
  -- 328 root lower column 112 · Q9ProfileRows.eval_nonneg for .edge false 4 0
  ⟨[(112, -1)], 0⟩,
  -- 329 root lower column 114 · Q9ProfileRows.eval_nonneg for .edge false 4 2
  ⟨[(114, -1)], 0⟩,
  -- 330 root lower column 115 · Q9ProfileRows.eval_nonneg for .edge false 4 3
  ⟨[(115, -1)], 0⟩,
  -- 331 root lower column 116 · Q9ProfileRows.eval_nonneg for .edge false 5 0
  ⟨[(116, -1)], 0⟩,
  -- 332 root lower column 122 · Q9ProfileRows.eval_nonneg for .edge false 6 2
  ⟨[(122, -1)], 0⟩,
  -- 333 root lower column 123 · Q9ProfileRows.eval_nonneg for .edge false 6 3
  ⟨[(123, -1)], 0⟩,
  -- 334 root lower column 124 · Q9ProfileRows.eval_nonneg for .edge false 7 0
  ⟨[(124, -1)], 0⟩,
  -- 335 root lower column 125 · Q9ProfileRows.eval_nonneg for .edge false 7 1
  ⟨[(125, -1)], 0⟩,
  -- 336 root lower column 128 · Q9ProfileRows.eval_nonneg for .edge false 8 0
  ⟨[(128, -1)], 0⟩,
  -- 337 root lower column 130 · Q9ProfileRows.eval_nonneg for .edge false 8 2
  ⟨[(130, -1)], 0⟩,
  -- 338 root lower column 131 · Q9ProfileRows.eval_nonneg for .edge false 8 3
  ⟨[(131, -1)], 0⟩,
  -- 339 root lower column 134 · Q9ProfileRows.eval_nonneg for .edge false 9 2
  ⟨[(134, -1)], 0⟩,
  -- 340 root lower column 135 · Q9ProfileRows.eval_nonneg for .edge false 9 3
  ⟨[(135, -1)], 0⟩,
  -- 341 root lower column 136 · Q9ProfileRows.eval_nonneg for .edge false 10 0
  ⟨[(136, -1)], 0⟩,
  -- 342 root lower column 144 · Q9ProfileRows.eval_nonneg for .edge false 12 0
  ⟨[(144, -1)], 0⟩,
  -- 343 root lower column 146 · Q9ProfileRows.eval_nonneg for .edge false 12 2
  ⟨[(146, -1)], 0⟩,
  -- 344 root lower column 147 · Q9ProfileRows.eval_nonneg for .edge false 12 3
  ⟨[(147, -1)], 0⟩,
  -- 345 root lower column 154 · Q9ProfileRows.eval_nonneg for .edge false 14 2
  ⟨[(154, -1)], 0⟩,
  -- 346 root lower column 156 · Q9ProfileRows.eval_nonneg for .edge false 15 0
  ⟨[(156, -1)], 0⟩,
  -- 347 root lower column 158 · Q9ProfileRows.eval_nonneg for .edge false 15 2
  ⟨[(158, -1)], 0⟩,
  -- 348 root lower column 160 · Q9ProfileRows.eval_nonneg for .edge true 0 0
  ⟨[(160, -1)], 0⟩,
  -- 349 root lower column 161 · Q9ProfileRows.eval_nonneg for .edge true 0 1
  ⟨[(161, -1)], 0⟩,
  -- 350 root lower column 164 · Q9ProfileRows.eval_nonneg for .edge true 1 0
  ⟨[(164, -1)], 0⟩,
  -- 351 root lower column 166 · Q9ProfileRows.eval_nonneg for .edge true 1 2
  ⟨[(166, -1)], 0⟩,
  -- 352 root lower column 169 · Q9ProfileRows.eval_nonneg for .edge true 2 1
  ⟨[(169, -1)], 0⟩,
  -- 353 root lower column 172 · Q9ProfileRows.eval_nonneg for .edge true 3 0
  ⟨[(172, -1)], 0⟩,
  -- 354 root lower column 173 · Q9ProfileRows.eval_nonneg for .edge true 3 1
  ⟨[(173, -1)], 0⟩,
  -- 355 root lower column 174 · Q9ProfileRows.eval_nonneg for .edge true 3 2
  ⟨[(174, -1)], 0⟩,
  -- 356 root lower column 175 · Q9ProfileRows.eval_nonneg for .edge true 3 3
  ⟨[(175, -1)], 0⟩,
  -- 357 root lower column 176 · Q9ProfileRows.eval_nonneg for .edge true 4 0
  ⟨[(176, -1)], 0⟩,
  -- 358 root lower column 177 · Q9ProfileRows.eval_nonneg for .edge true 4 1
  ⟨[(177, -1)], 0⟩,
  -- 359 root lower column 179 · Q9ProfileRows.eval_nonneg for .edge true 4 3
  ⟨[(179, -1)], 0⟩,
  -- 360 root lower column 188 · Q9ProfileRows.eval_nonneg for .edge true 7 0
  ⟨[(188, -1)], 0⟩,
  -- 361 root lower column 189 · Q9ProfileRows.eval_nonneg for .edge true 7 1
  ⟨[(189, -1)], 0⟩,
  -- 362 root lower column 191 · Q9ProfileRows.eval_nonneg for .edge true 7 3
  ⟨[(191, -1)], 0⟩,
  -- 363 root lower column 192 · Q9ProfileRows.eval_nonneg for .edge true 8 0
  ⟨[(192, -1)], 0⟩,
  -- 364 root lower column 193 · Q9ProfileRows.eval_nonneg for .edge true 8 1
  ⟨[(193, -1)], 0⟩,
  -- 365 root lower column 194 · Q9ProfileRows.eval_nonneg for .edge true 8 2
  ⟨[(194, -1)], 0⟩,
  -- 366 root lower column 195 · Q9ProfileRows.eval_nonneg for .edge true 8 3
  ⟨[(195, -1)], 0⟩,
  -- 367 root lower column 196 · Q9ProfileRows.eval_nonneg for .edge true 9 0
  ⟨[(196, -1)], 0⟩,
  -- 368 root lower column 197 · Q9ProfileRows.eval_nonneg for .edge true 9 1
  ⟨[(197, -1)], 0⟩,
  -- 369 root lower column 198 · Q9ProfileRows.eval_nonneg for .edge true 9 2
  ⟨[(198, -1)], 0⟩,
  -- 370 root lower column 199 · Q9ProfileRows.eval_nonneg for .edge true 9 3
  ⟨[(199, -1)], 0⟩,
  -- 371 root lower column 200 · Q9ProfileRows.eval_nonneg for .edge true 10 0
  ⟨[(200, -1)], 0⟩,
  -- 372 root lower column 201 · Q9ProfileRows.eval_nonneg for .edge true 10 1
  ⟨[(201, -1)], 0⟩,
  -- 373 root lower column 202 · Q9ProfileRows.eval_nonneg for .edge true 10 2
  ⟨[(202, -1)], 0⟩,
  -- 374 root lower column 203 · Q9ProfileRows.eval_nonneg for .edge true 10 3
  ⟨[(203, -1)], 0⟩,
  -- 375 root lower column 204 · Q9ProfileRows.eval_nonneg for .edge true 11 0
  ⟨[(204, -1)], 0⟩,
  -- 376 root lower column 205 · Q9ProfileRows.eval_nonneg for .edge true 11 1
  ⟨[(205, -1)], 0⟩,
  -- 377 root lower column 206 · Q9ProfileRows.eval_nonneg for .edge true 11 2
  ⟨[(206, -1)], 0⟩,
  -- 378 root lower column 207 · Q9ProfileRows.eval_nonneg for .edge true 11 3
  ⟨[(207, -1)], 0⟩,
  -- 379 root lower column 208 · Q9ProfileRows.eval_nonneg for .edge true 12 0
  ⟨[(208, -1)], 0⟩,
  -- 380 root lower column 212 · Q9ProfileRows.eval_nonneg for .edge true 13 0
  ⟨[(212, -1)], 0⟩,
  -- 381 root lower column 215 · Q9ProfileRows.eval_nonneg for .edge true 13 3
  ⟨[(215, -1)], 0⟩,
  -- 382 root lower column 216 · Q9ProfileRows.eval_nonneg for .edge true 14 0
  ⟨[(216, -1)], 0⟩,
  -- 383 root lower column 217 · Q9ProfileRows.eval_nonneg for .edge true 14 1
  ⟨[(217, -1)], 0⟩,
  -- 384 root lower column 219 · Q9ProfileRows.eval_nonneg for .edge true 14 3
  ⟨[(219, -1)], 0⟩,
  -- 385 root lower column 220 · Q9ProfileRows.eval_nonneg for .edge true 15 0
  ⟨[(220, -1)], 0⟩,
  -- 386 root lower column 221 · Q9ProfileRows.eval_nonneg for .edge true 15 1
  ⟨[(221, -1)], 0⟩,
  -- 387 root lower column 223 · Q9ProfileRows.eval_nonneg for .edge true 15 3
  ⟨[(223, -1)], 0⟩,
  -- 388 root lower column 224 · Q9ProfileRows.direction_lower for .direction false
  ⟨[(224, -1)], -11⟩,
  -- 389 root lower column 226 · Q9ProfileRows.eval_nonneg for .mix 3 1 1
  ⟨[(226, -1)], 0⟩,
  -- 390 root lower column 227 · Q9ProfileRows.eval_nonneg for .mix 3 1 2
  ⟨[(227, -1)], 0⟩,
  -- 391 root lower column 228 · Q9ProfileRows.eval_nonneg for .mix 3 1 3
  ⟨[(228, -1)], 0⟩,
  -- 392 root lower column 229 · Q9ProfileRows.eval_nonneg for .mix 3 1 4
  ⟨[(229, -1)], 0⟩,
  -- 393 root lower column 231 · Q9ProfileRows.eval_nonneg for .mix 3 2 1
  ⟨[(231, -1)], 0⟩,
  -- 394 root lower column 232 · Q9ProfileRows.eval_nonneg for .mix 3 2 2
  ⟨[(232, -1)], 0⟩,
  -- 395 root lower column 233 · Q9ProfileRows.eval_nonneg for .mix 3 3 1
  ⟨[(233, -1)], 0⟩,
  -- 396 root lower column 234 · Q9ProfileRows.eval_nonneg for .mix 3 4 1
  ⟨[(234, -1)], 0⟩,
  -- 397 root lower column 236 · Q9ProfileRows.eval_nonneg for .mix 4 1 1
  ⟨[(236, -1)], 0⟩,
  -- 398 root lower column 237 · Q9ProfileRows.eval_nonneg for .mix 4 1 2
  ⟨[(237, -1)], 0⟩,
  -- 399 root lower column 238 · Q9ProfileRows.eval_nonneg for .mix 4 1 3
  ⟨[(238, -1)], 0⟩,
  -- 400 root lower column 239 · Q9ProfileRows.eval_nonneg for .mix 4 1 4
  ⟨[(239, -1)], 0⟩,
  -- 401 root lower column 241 · Q9ProfileRows.eval_nonneg for .mix 4 2 1
  ⟨[(241, -1)], 0⟩,
  -- 402 root lower column 242 · Q9ProfileRows.eval_nonneg for .mix 4 2 2
  ⟨[(242, -1)], 0⟩,
  -- 403 root lower column 243 · Q9ProfileRows.eval_nonneg for .mix 4 3 1
  ⟨[(243, -1)], 0⟩,
  -- 404 root lower column 244 · Q9ProfileRows.eval_nonneg for .mix 4 4 1
  ⟨[(244, -1)], 0⟩,
  -- 405 root lower column 245 · Q9ProfileRows.eval_nonneg for .mix 4 5 1
  ⟨[(245, -1)], 0⟩,
  -- 406 root lower column 246 · Q9ProfileRows.eval_nonneg for .mix 7 1 1
  ⟨[(246, -1)], 0⟩,
  -- 407 root lower column 247 · Q9ProfileRows.eval_nonneg for .mix 7 1 2
  ⟨[(247, -1)], 0⟩,
  -- 408 root lower column 248 · Q9ProfileRows.eval_nonneg for .mix 7 1 3
  ⟨[(248, -1)], 0⟩,
  -- 409 root lower column 249 · Q9ProfileRows.eval_nonneg for .mix 7 1 4
  ⟨[(249, -1)], 0⟩,
  -- 410 root lower column 251 · Q9ProfileRows.eval_nonneg for .mix 7 2 1
  ⟨[(251, -1)], 0⟩,
  -- 411 root lower column 252 · Q9ProfileRows.eval_nonneg for .mix 7 2 2
  ⟨[(252, -1)], 0⟩,
  -- 412 root lower column 254 · Q9ProfileRows.eval_nonneg for .mix 7 4 1
  ⟨[(254, -1)], 0⟩,
  -- 413 root lower column 256 · Q9ProfileRows.eval_nonneg for .mix 8 1 1
  ⟨[(256, -1)], 0⟩,
  -- 414 root lower column 257 · Q9ProfileRows.eval_nonneg for .mix 8 1 2
  ⟨[(257, -1)], 0⟩,
  -- 415 root lower column 258 · Q9ProfileRows.eval_nonneg for .mix 8 1 3
  ⟨[(258, -1)], 0⟩,
  -- 416 root lower column 259 · Q9ProfileRows.eval_nonneg for .mix 8 1 4
  ⟨[(259, -1)], 0⟩,
  -- 417 root lower column 261 · Q9ProfileRows.eval_nonneg for .mix 8 2 1
  ⟨[(261, -1)], 0⟩,
  -- 418 root lower column 262 · Q9ProfileRows.eval_nonneg for .mix 8 2 2
  ⟨[(262, -1)], 0⟩,
  -- 419 root lower column 263 · Q9ProfileRows.eval_nonneg for .mix 8 3 1
  ⟨[(263, -1)], 0⟩,
  -- 420 root lower column 264 · Q9ProfileRows.eval_nonneg for .mix 8 4 1
  ⟨[(264, -1)], 0⟩,
  -- 421 root lower column 265 · Q9ProfileRows.eval_nonneg for .mix 8 5 1
  ⟨[(265, -1)], 0⟩,
  -- 422 root lower column 266 · Q9ProfileRows.eval_nonneg for .mix 9 1 1
  ⟨[(266, -1)], 0⟩,
  -- 423 root lower column 267 · Q9ProfileRows.eval_nonneg for .mix 9 1 2
  ⟨[(267, -1)], 0⟩,
  -- 424 root lower column 268 · Q9ProfileRows.eval_nonneg for .mix 9 1 3
  ⟨[(268, -1)], 0⟩,
  -- 425 root lower column 269 · Q9ProfileRows.eval_nonneg for .mix 9 1 4
  ⟨[(269, -1)], 0⟩,
  -- 426 root lower column 271 · Q9ProfileRows.eval_nonneg for .mix 9 2 1
  ⟨[(271, -1)], 0⟩,
  -- 427 root lower column 272 · Q9ProfileRows.eval_nonneg for .mix 9 2 2
  ⟨[(272, -1)], 0⟩,
  -- 428 root lower column 273 · Q9ProfileRows.eval_nonneg for .mix 9 3 1
  ⟨[(273, -1)], 0⟩,
  -- 429 root lower column 274 · Q9ProfileRows.eval_nonneg for .mix 9 4 1
  ⟨[(274, -1)], 0⟩,
  -- 430 root lower column 276 · Q9ProfileRows.eval_nonneg for .mix 10 1 1
  ⟨[(276, -1)], 0⟩,
  -- 431 root lower column 277 · Q9ProfileRows.eval_nonneg for .mix 10 1 2
  ⟨[(277, -1)], 0⟩,
  -- 432 root lower column 278 · Q9ProfileRows.eval_nonneg for .mix 10 1 3
  ⟨[(278, -1)], 0⟩,
  -- 433 root lower column 279 · Q9ProfileRows.eval_nonneg for .mix 10 1 4
  ⟨[(279, -1)], 0⟩,
  -- 434 root lower column 281 · Q9ProfileRows.eval_nonneg for .mix 10 2 1
  ⟨[(281, -1)], 0⟩,
  -- 435 root lower column 282 · Q9ProfileRows.eval_nonneg for .mix 10 2 2
  ⟨[(282, -1)], 0⟩,
  -- 436 root lower column 283 · Q9ProfileRows.eval_nonneg for .mix 10 3 1
  ⟨[(283, -1)], 0⟩,
  -- 437 root lower column 284 · Q9ProfileRows.eval_nonneg for .mix 10 4 1
  ⟨[(284, -1)], 0⟩,
  -- 438 root lower column 286 · Q9ProfileRows.eval_nonneg for .mix 14 1 1
  ⟨[(286, -1)], 0⟩,
  -- 439 root lower column 287 · Q9ProfileRows.eval_nonneg for .mix 14 1 2
  ⟨[(287, -1)], 0⟩,
  -- 440 root lower column 288 · Q9ProfileRows.eval_nonneg for .mix 14 1 3
  ⟨[(288, -1)], 0⟩,
  -- 441 root lower column 289 · Q9ProfileRows.eval_nonneg for .mix 14 1 4
  ⟨[(289, -1)], 0⟩,
  -- 442 root lower column 291 · Q9ProfileRows.eval_nonneg for .mix 14 2 1
  ⟨[(291, -1)], 0⟩,
  -- 443 root lower column 292 · Q9ProfileRows.eval_nonneg for .mix 14 2 2
  ⟨[(292, -1)], 0⟩,
  -- 444 root lower column 293 · Q9ProfileRows.eval_nonneg for .mix 14 3 1
  ⟨[(293, -1)], 0⟩,
  -- 445 root lower column 294 · Q9ProfileRows.eval_nonneg for .mix 14 4 1
  ⟨[(294, -1)], 0⟩,
  -- 446 root lower column 295 · Q9ProfileRows.eval_nonneg for .mix 14 5 1
  ⟨[(295, -1)], 0⟩,
  -- 447 root lower column 296 · Q9ProfileRows.eval_nonneg for .mix 15 1 1
  ⟨[(296, -1)], 0⟩,
  -- 448 root lower column 297 · Q9ProfileRows.eval_nonneg for .mix 15 1 2
  ⟨[(297, -1)], 0⟩,
  -- 449 root lower column 298 · Q9ProfileRows.eval_nonneg for .mix 15 1 3
  ⟨[(298, -1)], 0⟩,
  -- 450 root lower column 299 · Q9ProfileRows.eval_nonneg for .mix 15 1 4
  ⟨[(299, -1)], 0⟩,
  -- 451 root lower column 301 · Q9ProfileRows.eval_nonneg for .mix 15 2 1
  ⟨[(301, -1)], 0⟩,
  -- 452 root lower column 302 · Q9ProfileRows.eval_nonneg for .mix 15 2 2
  ⟨[(302, -1)], 0⟩,
  -- 453 root lower column 303 · Q9ProfileRows.eval_nonneg for .mix 15 3 1
  ⟨[(303, -1)], 0⟩,
  -- 454 root lower column 304 · Q9ProfileRows.eval_nonneg for .mix 15 4 1
  ⟨[(304, -1)], 0⟩,
  -- 455 root upper column 0 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 0
  ⟨[(0, 1)], 0⟩,
  -- 456 root upper column 1 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 1
  ⟨[(1, 1)], 0⟩,
  -- 457 root upper column 2 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 2
  ⟨[(2, 1)], 0⟩,
  -- 458 root upper column 5 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 5
  ⟨[(5, 1)], 0⟩,
  -- 459 root upper column 6 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 6
  ⟨[(6, 1)], 0⟩,
  -- 460 root upper column 9 · Q9ProfileRows.chosen_upper_mixed for .chosen false 9
  ⟨[(9, 1)], 5⟩,
  -- 461 root upper column 12 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 12
  ⟨[(12, 1)], 0⟩,
  -- 462 root upper column 13 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 13
  ⟨[(13, 1)], 0⟩,
  -- 463 root upper column 20 · Q9ProfileRows.chosen_upper_mixed for .chosen true 4
  ⟨[(20, 1)], 5⟩,
  -- 464 root upper column 27 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 11
  ⟨[(27, 1)], 0⟩,
  -- 465 root upper column 239 · Q9ProfileRows.mix_upper for .mix 4 1 4
  ⟨[(239, 1)], 1⟩
]

private def node8 : Refutation 314 :=
  (.combination [
    (0, 28494), (1, 121338), (3, 73278), (5, 175050), (7, 107676), (8, 5532),
    (9, 240), (11, 33636), (12, 1620), (13, 11178), (20, 5736), (21, 27660),
    (22, 3464), (23, 33876), (28, 33636), (30, 33636), (33, 240), (35, 33636),
    (36, 3240), (40, 240), (44, 33876), (45, 3720), (47, 4566), (49, 1844),
    (50, 2946), (51, 39822), (52, 6186), (53, 25242), (55, 1620), (57, 1844),
    (58, 35496), (59, 1620), (61, 20436), (62, 1380), (64, 1620), (65, 480),
    (66, 34100), (69, 1620), (72, 1860), (74, 30396), (77, 22458), (78, 22698),
    (81, 22218), (82, 22458), (83, 480), (86, 11418), (87, 11178), (88, 5670),
    (89, 62082), (90, 2550), (91, 22356), (92, 11658), (93, 11418), (94, 480),
    (95, 67752), (96, 3720), (97, 22836), (98, 9258), (99, 9498), (100, 13890),
    (101, 15060), (102, 3764), (103, 9498), (104, 9258), (107, 14580), (108, 14580),
    (109, 60), (110, 10728), (111, 10488), (113, 1170), (114, 53862), (115, 1170),
    (117, 23526), (119, 9798), (120, 9558), (122, 52692), (124, 22836), (125, 67896),
    (126, 50886), (127, 1794), (128, 1794), (130, 144), (131, 1794), (132, 1938),
    (133, 1938), (134, 3732), (136, 1938), (137, 3732), (142, 1794), (147, 1794),
    (150, 1938), (151, 3732), (152, 1938), (153, 3732), (157, 1794), (162, 1794),
    (164, 1794), (168, 1794), (172, 3732), (173, 1938), (174, 3732), (175, 1938),
    (179, 1794), (185, 1794), (190, 3732), (191, 1938), (193, 3732), (194, 1938),
    (196, 366822), (197, 62082), (198, 62082), (199, 44640), (200, 690525), (201, 83700),
    (202, 46035), (203, 16740), (204, 758238), (205, 112488), (206, 62082), (208, 62082),
    (210, 48516), (212, 958428), (213, 112536), (214, 67896), (215, 26508), (216, 926136),
    (217, 175050), (218, 73278), (220, 998694), (221, 174330), (222, 73278), (223, 5910),
    (224, 830466), (225, 79092), (226, 79092), (227, 39546), (228, 22872), (230, 35958),
    (231, 9672), (232, 50886), (233, 885726), (234, 84618), (235, 79092), (236, 39546),
    (237, 811836), (238, 78282), (239, 79092), (240, 37926), (241, 3240), (242, 540),
    (259, 134352), (261, 22392), (263, 11628), (266, 5526), (268, 7146), (269, 2790),
    (270, 25110), (271, 6170), (272, 50742), (273, 29760), (274, 50886), (276, 44976),
    (281, 5526), (285, 5286), (291, 3876), (294, 7464), (308, 7752), (309, 5256),
    (311, 6786), (312, 1395), (316, 16728), (317, 21054), (319, 18288), (324, 240),
    (325, 240), (326, 480), (327, 1860), (330, 480), (340, 690), (344, 11340),
    (345, 11280), (346, 11340), (347, 11040), (353, 690), (359, 3876), (361, 3876),
    (368, 3876), (373, 7464), (377, 7464), (379, 3876), (381, 7464), (383, 3876),
    (385, 7464), (388, 7464), (390, 3876), (391, 7464), (393, 3876), (394, 7464),
    (395, 18036), (396, 83700), (397, 54405), (398, 25110), (399, 12555), (400, 41850),
    (401, 12555), (403, 50220), (404, 126990), (405, 64908), (406, 2826), (408, 65244),
    (409, 3162), (410, 3498), (411, 93978), (413, 112536), (414, 71148), (415, 29760),
    (416, 14880), (417, 56268), (418, 14880), (419, 59520), (420, 219834), (421, 146556),
    (422, 73278), (424, 95670), (425, 22392), (429, 257652), (430, 190284), (431, 122916),
    (432, 61458), (433, 134208), (434, 66840), (435, 10764), (436, 28158), (437, 79092),
    (438, 39546), (441, 39546), (445, 79092), (446, 39546), (449, 39546), (452, 16578),
    (453, 11052), (454, 85572), (455, 44406), (456, 3240), (458, 45216), (459, 4050),
    (460, 4860), (461, 2430), (462, 88670), (463, 112866), (464, 43020), (465, 82934),
    (466, 97880), (468, 112862), (469, 114444), (471, 32964), (472, 59256)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node8_checked : check (⟨[(263, 1)], 0⟩ :: ⟨[(240, 1)], 0⟩ :: ⟨[(224, 1)], 12⟩ :: ⟨[(260, 1)], 0⟩ :: ⟨[(224, 1)], 13⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(224, 1)], 14⟩ :: rows) node8 = true :=
  by decide +kernel

private def node9 : Refutation 314 :=
  (.combination [
    (0, 18071151), (1, 7304715), (3, 10096167), (7, 9883623), (8, 2751963), (11, 452889),
    (12, 70848), (13, 1153908), (21, 452889), (22, 988169), (23, 1224756), (28, 1224756),
    (29, 70848), (30, 1224756), (34, 771867), (35, 452889), (37, 70848), (38, 771867),
    (39, 771867), (42, 771867), (45, 141696), (46, 59484), (49, 917321), (51, 393405),
    (52, 11364), (53, 1094424), (54, 70848), (57, 846473), (58, 1224756), (60, 46029),
    (61, 1037031), (62, 70848), (65, 771867), (66, 1299362), (68, 771867), (69, 842715),
    (72, 842715), (77, 70848), (78, 70848), (80, 1083060), (81, 70848), (82, 70848),
    (84, 1083060), (86, 382041), (87, 382041), (88, 905778), (90, 141696), (91, 1535949),
    (92, 382041), (93, 382041), (95, 905778), (96, 141696), (97, 2307816), (100, 141696),
    (101, 141696), (102, 2071229), (107, 141696), (108, 141696), (109, 1153908), (110, 311193),
    (111, 311193), (114, 764082), (117, 1465101), (119, 311193), (120, 311193), (122, 764082),
    (124, 2307816), (125, 8003964), (126, 4610469), (127, 202665), (128, 202665), (131, 167241),
    (132, 557067), (133, 464250), (134, 666915), (135, 401919), (136, 464250), (137, 666915),
    (139, 401919), (141, 428826), (142, 631491), (143, 167241), (144, 163830), (146, 332433),
    (147, 464250), (149, 25026), (150, 499674), (151, 702339), (152, 499674), (153, 702339),
    (156, 393402), (157, 596067), (158, 96393), (159, 39000), (161, 297009), (162, 499674),
    (164, 697401), (167, 494736), (168, 697401), (171, 494736), (172, 494736), (173, 292071),
    (174, 452325), (175, 249660), (176, 42411), (177, 42411), (179, 202665), (184, 459312),
    (185, 202665), (188, 53982), (189, 459312), (190, 459312), (191, 202665), (193, 405330),
    (194, 256647), (195, 11571), (196, 38669463), (197, 6373125), (198, 6611214), (199, 6157713),
    (200, 100687293), (201, 11980944), (202, 7000929), (203, 2635038), (204, 81736251), (205, 12635586),
    (206, 6504942), (208, 6447549), (210, 6353367), (211, 45303), (212, 103829409), (213, 12411768),
    (214, 7112937), (215, 2673330), (216, 86368263), (217, 10096167), (218, 10096167), (220, 19234638),
    (221, 3205773), (222, 3205773), (224, 92166912), (225, 9643278), (226, 9488172), (227, 3898086),
    (230, 4610469), (232, 764130), (233, 89693118), (234, 9109452), (235, 9381900), (236, 3827238),
    (237, 81358533), (238, 8262546), (239, 8694402), (240, 3483489), (241, 1565478), (242, 260913),
    (248, 620424), (250, 103404), (263, 109140), (264, 3445197), (265, 343749), (267, 542295),
    (268, 67272), (269, 70848), (270, 3355434), (271, 857837), (272, 4875630), (273, 3532554),
    (274, 3987492), (281, 106272), (286, 167241), (287, 70848), (288, 238089), (290, 57393),
    (291, 308937), (292, 70848), (293, 2539419), (294, 1462071), (295, 269937), (296, 70848),
    (304, 53982), (305, 53982), (311, 159408), (316, 2073849), (317, 2776191), (318, 1526052),
    (319, 2470830), (320, 1717353), (327, 70848), (328, 70848), (333, 771867), (334, 318978),
    (335, 59484), (341, 842715), (342, 389826), (358, 70848), (360, 96393), (361, 334482),
    (365, 96393), (366, 57393), (367, 96393), (368, 405330), (369, 3411), (371, 405330),
    (372, 530160), (373, 1921383), (375, 447741), (376, 530160), (377, 1921383), (378, 42411),
    (380, 124830), (381, 1683294), (384, 28437), (385, 1473642), (388, 1192134), (390, 459312),
    (391, 1612446), (393, 405330), (394, 1462071), (395, 914940), (396, 11980944), (397, 7615053),
    (398, 3249162), (399, 1518309), (400, 5990472), (401, 1624581), (403, 6710868), (404, 18715053),
    (405, 12210111), (406, 5705169), (408, 10955097), (409, 4450155), (410, 3195141), (411, 10062075),
    (413, 12411768), (414, 7972161), (415, 3532554), (416, 1766277), (417, 6205884), (418, 1766277),
    (419, 7065108), (420, 30288501), (421, 20192334), (422, 10096167), (424, 24179826), (425, 14083659),
    (427, 23924952), (428, 13828785), (429, 12823092), (430, 9617319), (431, 6411546), (432, 3205773),
    (433, 9617319), (434, 6411546), (435, 6411546), (436, 3205773), (437, 14564172), (438, 8974086),
    (439, 3384000), (440, 1692000), (441, 8818980), (442, 3228894), (443, 3073788), (444, 1226682),
    (445, 12836748), (446, 7282086), (447, 1727424), (449, 7660806), (450, 2106144), (451, 2484864),
    (452, 1454976), (454, 12149250), (455, 6938337), (456, 1727424), (458, 7370193), (459, 2159280),
    (460, 2591136), (461, 1295568), (462, 5723423), (463, 5721921), (464, 5051364), (465, 5765876),
    (466, 6495290), (468, 7627775), (469, 1824993), (471, 1649589), (472, 799773)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node9_checked : check (⟨[(263, -1)], -1⟩ :: ⟨[(240, 1)], 0⟩ :: ⟨[(224, 1)], 12⟩ :: ⟨[(260, 1)], 0⟩ :: ⟨[(224, 1)], 13⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(224, 1)], 14⟩ :: rows) node9 = true :=
  by decide +kernel

private def node7 : Refutation 314 :=
  .split 263 0 node8 node9

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node7_checked : check (⟨[(240, 1)], 0⟩ :: ⟨[(224, 1)], 12⟩ :: ⟨[(260, 1)], 0⟩ :: ⟨[(224, 1)], 13⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(224, 1)], 14⟩ :: rows) node7 = true :=
  Bool.and_eq_true_iff.mpr ⟨node8_checked, node9_checked⟩

private def node10 : Refutation 314 :=
  (.combination [
    (0, 105259589), (2, 9892632), (4, 17053848), (6, 13759356), (10, 4161828), (11, 397560),
    (12, 1814328), (20, 4161828), (21, 397560), (22, 4229016), (27, 4229016), (29, 4229016),
    (30, 67188), (34, 4094640), (35, 556584), (37, 147552), (38, 67188), (41, 67188),
    (43, 4094640), (44, 556584), (46, 651342), (49, 253782), (50, 5039382), (51, 1048902),
    (52, 3127920), (54, 397560), (57, 4388040), (58, 397560), (60, 2476578), (61, 226212),
    (63, 226212), (65, 3935616), (66, 171348), (67, 238536), (68, 226212), (71, 226212),
    (73, 3538056), (74, 238536), (75, 238536), (76, 2414688), (77, 2414688), (78, 147552),
    (80, 2414688), (81, 2414688), (85, 1599588), (86, 1599588), (87, 932040), (88, 7244064),
    (89, 647568), (90, 3413916), (91, 1747140), (92, 1747140), (93, 147552), (94, 8323656),
    (95, 795120), (96, 3628656), (97, 662250), (98, 662250), (99, 2149998), (100, 2149998),
    (101, 1152078), (102, 662250), (103, 662250), (106, 2149998), (107, 2149998), (108, 754518),
    (109, 1349580), (110, 1349580), (113, 6173658), (114, 147552), (116, 3390120), (118, 1349580),
    (119, 1349580), (121, 6173658), (123, 3390120), (124, 8838246), (125, 6663486), (131, 362460),
    (132, 362460), (133, 362460), (134, 351462), (135, 362460), (136, 362460), (137, 293334),
    (138, 351462), (140, 362460), (141, 362460), (142, 293334), (143, 351462), (145, 69126),
    (146, 69126), (148, 58128), (149, 362460), (150, 362460), (151, 362460), (152, 362460),
    (153, 293334), (155, 362460), (156, 362460), (157, 293334), (158, 283158), (160, 69126),
    (161, 69126), (163, 351462), (166, 351462), (167, 351462), (170, 351462), (171, 351462),
    (172, 351462), (173, 351462), (174, 351462), (182, 283158), (183, 351462), (187, 293334),
    (188, 351462), (189, 293334), (190, 283158), (191, 58128), (192, 283158), (193, 293334),
    (194, 68304), (195, 46142736), (196, 7750866), (197, 7750866), (198, 7750866), (199, 119939400),
    (200, 13960920), (201, 8630868), (202, 3427092), (203, 84537220), (204, 13759356), (205, 17694466),
    (207, 7750866), (209, 7750866), (211, 125187192), (212, 14915064), (213, 8630868), (214, 3268068),
    (215, 117529716), (216, 21150972), (217, 9892632), (219, 127274796), (220, 21003420), (221, 9892632),
    (222, 1079592), (223, 103872636), (224, 9892632), (225, 9892632), (226, 4946316), (227, 4747308),
    (229, 5213646), (230, 798498), (231, 6663486), (232, 117050124), (233, 11544732), (234, 9718248),
    (235, 4696308), (236, 101866068), (237, 9710616), (238, 9718248), (239, 4843860), (258, 13048560),
    (260, 2174760), (265, 1072374), (267, 1232958), (268, 477072), (269, 3553368), (270, 651342),
    (272, 4189464), (273, 6312024), (275, 5232432), (280, 1663668), (284, 494112), (293, 724920),
    (296, 3512973), (297, 3512973), (303, 10176), (304, 10176), (308, 651342), (310, 1686564),
    (315, 2607324), (316, 3258666), (317, 3774), (318, 2011830), (325, 67188), (326, 397560),
    (332, 67188), (343, 1354878), (344, 600360), (345, 1354878), (346, 600360), (347, 147552),
    (359, 293334), (360, 293334), (366, 293334), (367, 293334), (371, 351462), (372, 1076382),
    (375, 351462), (376, 1076382), (379, 68304), (380, 1076382), (383, 58128), (384, 783048),
    (387, 724920), (389, 293334), (390, 1018254), (392, 283158), (393, 714744), (394, 1509048),
    (395, 13960920), (396, 8757144), (397, 3553368), (398, 1776684), (399, 6980460), (400, 1776684),
    (402, 7106736), (403, 53083398), (404, 35388932), (405, 17694466), (407, 39324042), (408, 21629576),
    (409, 25564686), (410, 11805330), (412, 14915064), (413, 9552264), (414, 4189464), (415, 2094732),
    (416, 7457532), (417, 2094732), (418, 8378928), (419, 29677896), (420, 19785264), (421, 9892632),
    (423, 14838948), (424, 4946316), (426, 4097124), (428, 33092976), (429, 24279936), (430, 15466896),
    (431, 7733448), (432, 18401580), (433, 9588540), (434, 3710184), (435, 5795676), (436, 9892632),
    (437, 4946316), (440, 4946316), (444, 10369512), (445, 5347572), (446, 325632), (448, 5184756),
    (449, 162816), (451, 4502556), (452, 2350440), (453, 9779304), (454, 4904916), (455, 30528),
    (457, 4912548), (458, 38160), (459, 45792), (460, 22896), (461, 10635066), (462, 14466522),
    (463, 6914190), (464, 10396530), (465, 10861278), (467, 14387538), (468, 13382616), (469, 595319),
    (470, 5145324)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node10_checked : check (⟨[(240, -1)], -1⟩ :: ⟨[(224, 1)], 12⟩ :: ⟨[(260, 1)], 0⟩ :: ⟨[(224, 1)], 13⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(224, 1)], 14⟩ :: rows) node10 = true :=
  by decide +kernel

private def node6 : Refutation 314 :=
  .split 240 0 node7 node10

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node6_checked : check (⟨[(224, 1)], 12⟩ :: ⟨[(260, 1)], 0⟩ :: ⟨[(224, 1)], 13⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(224, 1)], 14⟩ :: rows) node6 = true :=
  Bool.and_eq_true_iff.mpr ⟨node7_checked, node10_checked⟩

private def node11 : Refutation 314 :=
  (.combination [
    (0, 5830016), (1, 9569280), (3, 19138560), (5, 12246528), (6, 1578752), (9, 3187200),
    (11, 889856), (18, 23424), (19, 3163776), (21, 3187200), (26, 3187200), (28, 3187200),
    (33, 3187200), (42, 3187200), (45, 342016), (46, 342016), (48, 342016), (49, 3529216),
    (50, 342016), (51, 1980672), (56, 3187200), (58, 547584), (59, 1091072), (64, 2845184),
    (72, 3187200), (75, 2297344), (76, 2297344), (79, 2297344), (80, 2297344), (84, 889856),
    (85, 889856), (87, 6374400), (89, 1779712), (90, 1024896), (91, 889856), (92, 135040),
    (93, 6509440), (94, 135040), (95, 1914752), (96, 748800), (97, 748800), (98, 1548544),
    (99, 1548544), (101, 748800), (102, 748800), (105, 1548544), (106, 1548544), (107, 141056),
    (108, 889856), (109, 889856), (112, 4825856), (114, 112000), (115, 1667712), (117, 889856),
    (118, 889856), (120, 4825856), (122, 1779712), (123, 8099328), (124, 5249280), (125, 25344),
    (126, 25344), (128, 38016), (129, 25344), (130, 462336), (131, 462336), (132, 487680),
    (133, 464640), (134, 462336), (135, 487680), (136, 398976), (137, 464640), (139, 398976),
    (140, 424320), (141, 398976), (142, 337920), (145, 25344), (148, 462336), (149, 487680),
    (150, 462336), (151, 487680), (152, 398976), (154, 398976), (155, 424320), (156, 398976),
    (157, 310340), (160, 25344), (162, 489984), (165, 464640), (166, 489984), (169, 464640),
    (170, 426624), (171, 401280), (172, 399044), (173, 373700), (174, 27580), (175, 27580),
    (176, 27580), (177, 25344), (181, 310340), (182, 464640), (183, 25344), (186, 337920),
    (187, 464640), (188, 426624), (189, 373700), (191, 399044), (192, 401280), (194, 39722880),
    (195, 6712320), (196, 6712320), (197, 6273920), (198, 103650624), (199, 11749888), (200, 7805248),
    (201, 3245184), (202, 95274240), (203, 11220480), (204, 6712320), (205, 2604800), (206, 6712320),
    (208, 6268800), (210, 107852544), (211, 12246528), (212, 8099328), (213, 3358464), (214, 100477440),
    (215, 19138560), (216, 9569280), (218, 110046720), (219, 19138560), (220, 9569280), (221, 1196160),
    (222, 95923200), (223, 9576960), (224, 9379200), (225, 4383360), (227, 4000000), (228, 4359680),
    (230, 5249280), (231, 98083370), (232, 9826630), (233, 9379200), (234, 4248320), (235, 95919885),
    (236, 9576960), (237, 9395085), (238, 4383360), (246, 791040), (248, 131840), (257, 16746240),
    (258, 810240), (259, 2926080), (261, 248320), (268, 2629760), (270, 3005440), (271, 2764800),
    (272, 4784640), (274, 3588480), (279, 445380), (282, 135040), (289, 126720), (291, 1061120),
    (292, 975360), (302, 27580), (303, 27580), (306, 253440), (307, 889600), (309, 137670),
    (310, 202560), (313, 15885), (314, 1604352), (315, 1946368), (317, 1463296), (321, 120140),
    (330, 342016), (336, 342016), (342, 1548544), (343, 1407488), (344, 1548544), (345, 1407488),
    (349, 200960), (357, 126720), (358, 398976), (359, 525696), (361, 88636), (365, 398976),
    (366, 525696), (367, 61056), (369, 126720), (370, 464640), (371, 1440000), (373, 154300),
    (374, 464640), (375, 1440000), (376, 27580), (378, 27580), (379, 1313280), (383, 886724),
    (386, 975360), (388, 464640), (389, 1313280), (391, 437060), (392, 886724), (394, 11749888),
    (395, 7189824), (396, 2629760), (397, 1314880), (398, 5874944), (399, 1314880), (401, 5259520),
    (402, 11220480), (403, 7112960), (404, 3005440), (405, 1502720), (406, 5610240), (407, 1502720),
    (409, 6010880), (411, 12246528), (412, 7505664), (413, 2764800), (414, 1382400), (415, 6123264),
    (416, 1382400), (417, 5529600), (418, 28707840), (419, 19138560), (420, 9569280), (422, 14353920),
    (423, 4784640), (427, 31100160), (428, 22727040), (429, 14353920), (430, 7176960), (431, 16746240),
    (432, 8373120), (433, 2392320), (435, 11216640), (436, 6220800), (437, 1224960), (438, 612480),
    (439, 6023040), (440, 1027200), (441, 829440), (442, 19200), (443, 11144320), (444, 6013440),
    (445, 882560), (447, 6011390), (448, 880510), (449, 878460), (450, 1329990), (452, 11197440),
    (453, 6185715), (454, 1173990), (455, 545625), (456, 6003840), (457, 992115), (458, 810240),
    (460, 8744832), (461, 11908608), (462, 5475968), (463, 9268992), (464, 8822912), (466, 13230336),
    (467, 12340736), (469, 882560)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node11_checked : check (⟨[(224, -1)], -13⟩ :: ⟨[(260, 1)], 0⟩ :: ⟨[(224, 1)], 13⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(224, 1)], 14⟩ :: rows) node11 = true :=
  by decide +kernel

private def node5 : Refutation 314 :=
  .split 224 12 node6 node11

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node5_checked : check (⟨[(260, 1)], 0⟩ :: ⟨[(224, 1)], 13⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(224, 1)], 14⟩ :: rows) node5 = true :=
  Bool.and_eq_true_iff.mpr ⟨node6_checked, node11_checked⟩

private def node12 : Refutation 314 :=
  (.combination [
    (0, 5081100), (2, 907260), (4, 475392), (5, 191984), (6, 1664), (7, 3600),
    (8, 176188), (10, 3600), (11, 19200), (14, 17536), (15, 2224), (16, 4976),
    (17, 137216), (18, 19772), (20, 156988), (21, 21136), (23, 22800), (25, 149788),
    (27, 138343), (29, 1664), (32, 195388), (37, 6928), (38, 5264), (40, 10528),
    (41, 205916), (42, 3328), (43, 17536), (46, 19200), (47, 7200), (48, 156988),
    (50, 11088), (51, 22800), (53, 21136), (55, 149788), (57, 560), (60, 1664),
    (63, 195388), (67, 5264), (68, 3600), (70, 7200), (71, 202588), (74, 170924),
    (75, 172588), (78, 165660), (79, 155879), (80, 10528), (83, 6928), (84, 5264),
    (86, 355704), (87, 3328), (88, 10528), (89, 12192), (90, 10528), (91, 10528),
    (92, 344259), (93, 3328), (94, 10528), (95, 23360), (96, 25024), (97, 149228),
    (98, 149228), (100, 24736), (101, 19760), (102, 3888), (104, 142588), (105, 131143),
    (107, 5264), (108, 3600), (111, 206476), (114, 7200), (116, 10528), (117, 8864),
    (118, 10528), (119, 206476), (121, 10528), (122, 435240), (123, 232812), (124, 900),
    (127, 33888), (128, 900), (130, 33888), (131, 34788), (133, 32988), (134, 33888),
    (135, 156), (136, 156), (137, 900), (140, 156), (141, 156), (142, 1956),
    (145, 1056), (147, 33888), (148, 34788), (149, 32988), (150, 33888), (152, 900),
    (157, 1956), (160, 900), (162, 32832), (163, 33888), (166, 31932), (167, 32832),
    (169, 1956), (170, 1056), (171, 2856), (172, 1956), (177, 32988), (178, 33888),
    (183, 32088), (184, 32988), (185, 156), (186, 156), (187, 1956), (188, 900),
    (190, 2856), (191, 1956), (193, 1975668), (194, 333576), (195, 334476), (196, 31284),
    (197, 473796), (198, 51552), (199, 38052), (200, 16776), (201, 4571880), (202, 528000),
    (203, 333576), (204, 134384), (205, 334476), (207, 97260), (209, 4728348), (210, 459600),
    (211, 441108), (212, 216640), (213, 5174940), (214, 988164), (215, 777312), (216, 40452),
    (217, 5555160), (218, 873360), (219, 339444), (220, 45716), (221, 4705884), (222, 454608),
    (223, 441108), (224, 218304), (225, 18664), (227, 334476), (229, 331776), (230, 4728348),
    (231, 459600), (232, 441108), (233, 216640), (234, 4659984), (235, 443808), (236, 443808),
    (237, 221904), (242, 10800), (244, 1800), (256, 43200), (258, 7200), (260, 201528),
    (263, 2496), (265, 5196), (266, 2652), (267, 9000), (269, 129616), (270, 13160),
    (273, 285904), (274, 11445), (275, 9000), (278, 13160), (282, 3376), (285, 3600),
    (286, 1800), (288, 69576), (291, 1800), (296, 156), (297, 146856), (298, 147012),
    (301, 156), (303, 1188), (304, 3888), (305, 135552), (307, 7404), (321, 3328),
    (324, 3328), (325, 3328), (327, 6640), (340, 11445), (341, 145900), (342, 149788),
    (343, 145900), (344, 139260), (348, 560), (354, 1800), (356, 65976), (357, 1956),
    (358, 69732), (359, 156), (364, 1956), (365, 69732), (369, 156), (370, 1956),
    (371, 1956), (373, 156), (374, 1956), (376, 69732), (377, 156), (378, 1956),
    (379, 1800), (380, 69576), (382, 1800), (384, 1800), (385, 1800), (387, 69732),
    (388, 1956), (389, 1956), (390, 69732), (391, 1956), (392, 201528), (393, 51552),
    (394, 30276), (395, 9000), (396, 4500), (397, 25776), (398, 4500), (400, 18000),
    (401, 528000), (402, 328808), (403, 129616), (404, 64808), (405, 264000), (406, 64808),
    (408, 259232), (410, 459600), (411, 235132), (412, 10664), (413, 2836), (414, 229800),
    (415, 5332), (416, 26320), (417, 2802684), (418, 2065824), (419, 1328964), (420, 632556),
    (421, 1854972), (422, 1118112), (423, 907260), (426, 1083480), (427, 789752), (428, 496024),
    (429, 248012), (430, 541740), (431, 248012), (433, 361688), (434, 454608), (435, 231804),
    (436, 9000), (437, 4500), (438, 227304), (439, 4500), (441, 18000), (442, 459600),
    (443, 235132), (444, 10664), (445, 2836), (446, 229800), (447, 5332), (449, 26320),
    (451, 443808), (452, 221904), (455, 221904), (459, 495844), (460, 492455), (461, 36060),
    (462, 359664), (463, 573520), (464, 99012), (465, 509452), (466, 495443), (468, 22088)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node12_checked : check (⟨[(260, -1)], -1⟩ :: ⟨[(224, 1)], 13⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(224, 1)], 14⟩ :: rows) node12 = true :=
  by decide +kernel

private def node4 : Refutation 314 :=
  .split 260 0 node5 node12

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node4_checked : check (⟨[(224, 1)], 13⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(224, 1)], 14⟩ :: rows) node4 = true :=
  Bool.and_eq_true_iff.mpr ⟨node5_checked, node12_checked⟩

private def node13 : Refutation 314 :=
  (.combination [
    (0, 3941704), (1, 6973440), (3, 4360352), (4, 1472048), (6, 15360), (7, 1191520),
    (9, 28224), (10, 132644), (13, 132644), (16, 151652), (17, 880824), (18, 151652),
    (19, 1028156), (20, 106244), (22, 106244), (23, 41760), (24, 1069916), (26, 888191),
    (28, 26400), (29, 26400), (30, 26400), (31, 1350564), (36, 15360), (37, 15360),
    (39, 4320), (40, 1313124), (42, 284296), (45, 284296), (47, 880824), (50, 106244),
    (52, 106244), (53, 193412), (54, 1069916), (56, 21624), (57, 34824), (59, 26400),
    (62, 1475816), (66, 15360), (67, 15360), (69, 4320), (70, 1313124), (73, 1132576),
    (74, 1132576), (75, 4320), (77, 1147936), (78, 966211), (82, 28224), (83, 54624),
    (85, 2352320), (87, 30048), (88, 171584), (89, 43584), (90, 132320), (91, 2329315),
    (92, 128000), (93, 184448), (94, 149828), (95, 130364), (96, 1013468), (97, 982748),
    (98, 162692), (99, 134468), (100, 134468), (102, 11256), (103, 1013468), (104, 831743),
    (106, 28224), (107, 28224), (110, 1350108), (113, 30048), (115, 12864), (116, 43584),
    (118, 1338852), (120, 25728), (121, 3394352), (122, 1538528), (128, 8040), (129, 309304),
    (130, 309304), (131, 304480), (132, 309304), (133, 309304), (134, 309304), (135, 304480),
    (137, 309304), (138, 309304), (139, 309304), (140, 304480), (146, 309304), (147, 309304),
    (148, 309304), (149, 309304), (150, 309304), (152, 309304), (153, 309304), (154, 309304),
    (155, 304480), (160, 3216), (163, 3216), (164, 3216), (167, 3216), (168, 3216),
    (169, 3216), (170, 3216), (171, 3216), (176, 301264), (177, 301264), (179, 304480),
    (180, 304480), (182, 301264), (183, 301264), (184, 304480), (185, 304480), (186, 3216),
    (187, 3216), (189, 3216), (190, 3216), (192, 14790600), (193, 2466440), (194, 2466440),
    (195, 2466440), (196, 41890656), (197, 4314272), (198, 3632432), (199, 1702576), (200, 39598680),
    (201, 5213240), (202, 2466440), (203, 619160), (204, 2466440), (206, 2466440), (208, 40700256),
    (209, 4314272), (210, 3394352), (211, 1543856), (212, 44022960), (213, 7762400), (214, 3404000),
    (215, 394480), (216, 43588560), (217, 7328000), (218, 3404000), (219, 539280), (220, 40213920),
    (221, 4275680), (222, 3887600), (223, 1715440), (225, 1602800), (226, 2442320), (228, 2442320),
    (229, 40536240), (230, 4275680), (231, 3404000), (232, 1556720), (233, 39972000), (234, 4321760),
    (235, 3830000), (236, 1669360), (255, 289440), (257, 48240), (266, 454560), (268, 1831200),
    (269, 613280), (270, 1743360), (272, 1598560), (273, 181725), (274, 117920), (275, 26400),
    (277, 581120), (278, 164000), (279, 30720), (280, 128000), (289, 32160), (290, 16080),
    (308, 238080), (310, 483600), (311, 426000), (319, 73920), (324, 26400), (325, 19464),
    (327, 11040), (331, 162692), (332, 151652), (333, 125708), (335, 26400), (339, 151005),
    (340, 1002212), (341, 971708), (342, 1013468), (343, 1013468), (348, 26400), (350, 30720),
    (356, 309304), (357, 309304), (359, 4824), (363, 309304), (364, 309304), (365, 4824),
    (368, 304480), (369, 320560), (372, 304480), (373, 320560), (377, 320560), (381, 11256),
    (384, 16080), (386, 304480), (387, 320560), (389, 304480), (390, 11256), (392, 4314272),
    (393, 2384416), (394, 454560), (395, 227280), (396, 2157136), (397, 227280), (399, 909120),
    (400, 6150800), (401, 4303520), (402, 2456240), (403, 1228120), (404, 3387920), (405, 1540640),
    (406, 625040), (407, 3974920), (409, 4314272), (410, 2463776), (411, 613280), (412, 306640),
    (413, 2157136), (414, 306640), (415, 1226560), (416, 11249120), (417, 8239600), (418, 5230080),
    (419, 2615040), (420, 5624560), (421, 2615040), (425, 10380320), (426, 7515600), (427, 4650880),
    (428, 2325440), (429, 5190160), (430, 2325440), (432, 144800), (433, 5257760), (434, 3085600),
    (435, 913440), (436, 456720), (437, 2815440), (438, 643280), (439, 373120), (441, 4275680),
    (442, 2428400), (443, 581120), (444, 290560), (445, 2137840), (446, 290560), (448, 1162240),
    (450, 5303840), (451, 3143200), (452, 982560), (453, 491280), (454, 2815440), (455, 654800),
    (456, 327040), (458, 3623304), (459, 4170751), (460, 1841112), (461, 3497596), (462, 3369728),
    (463, 476160), (464, 4526424), (465, 4166647), (467, 198400)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node13_checked : check (⟨[(224, -1)], -14⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(224, 1)], 14⟩ :: rows) node13 = true :=
  by decide +kernel

private def node3 : Refutation 314 :=
  .split 224 13 node4 node13

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node3_checked : check (⟨[(265, 1)], 0⟩ :: ⟨[(224, 1)], 14⟩ :: rows) node3 = true :=
  Bool.and_eq_true_iff.mpr ⟨node4_checked, node13_checked⟩

private def node14 : Refutation 314 :=
  (.combination [
    (0, 762329604), (2, 112833206), (3, 41792629), (4, 905184), (5, 2452896), (6, 9909492),
    (7, 328824), (8, 7800324), (10, 1671672), (11, 766488), (14, 3795744), (16, 11581164),
    (18, 13570512), (20, 328824), (22, 1686408), (23, 15256920), (25, 15256920), (29, 7800324),
    (30, 9143004), (32, 328824), (33, 7800324), (34, 4442244), (37, 5347428), (39, 5138424),
    (42, 2905680), (43, 2000496), (45, 5029752), (46, 12815172), (47, 2468016), (48, 20286672),
    (50, 328824), (52, 452400), (53, 14022912), (56, 7800324), (57, 328824), (60, 6237492),
    (61, 7580172), (63, 8376684), (64, 3208236), (67, 4113420), (69, 6372432), (70, 2468016),
    (71, 2468016), (72, 9909492), (73, 4098516), (76, 6551412), (77, 7456596), (79, 920088),
    (81, 905184), (83, 14913192), (85, 2139192), (86, 8705508), (87, 4263264), (88, 3358080),
    (89, 6716160), (90, 21629352), (91, 2468016), (92, 17411016), (93, 8675484), (94, 9580668),
    (95, 2139192), (98, 7471500), (100, 4562064), (102, 313920), (103, 313920), (107, 905184),
    (108, 328824), (109, 19490160), (110, 328824), (112, 7800324), (114, 3029256), (115, 2124072),
    (116, 6387336), (117, 12938748), (118, 1645344), (119, 13297656), (120, 95588234), (121, 62617441),
    (122, 231264), (124, 3322548), (125, 3553812), (126, 231264), (127, 3263328), (129, 231264),
    (130, 266796), (131, 3553812), (132, 3785076), (134, 266796), (136, 3785076), (137, 4016340),
    (138, 462528), (139, 7836948), (140, 231264), (144, 266796), (146, 231264), (147, 3553812),
    (148, 3785076), (151, 3785076), (152, 4016340), (153, 462528), (154, 7570152), (155, 231264),
    (159, 3761388), (162, 3530124), (163, 207576), (165, 23688), (167, 7279668), (168, 7315200),
    (169, 3992652), (170, 3761388), (174, 3494592), (177, 3263328), (179, 266796), (181, 59220),
    (182, 290484), (184, 266796), (185, 7546464), (186, 7048404), (188, 3725856), (189, 3494592),
    (190, 266796), (191, 465864921), (192, 63311233), (193, 63018540), (194, 69768794), (195, 842402073),
    (196, 94456346), (197, 64578434), (198, 27309565), (199, 1088955777), (200, 104116166), (201, 95588234),
    (202, 47794117), (203, 63018540), (204, 10954129), (205, 65511252), (206, 9155209), (207, 1176523797),
    (208, 127393946), (209, 96282026), (210, 42750025), (211, 1149969621), (212, 142561682), (213, 106872398),
    (214, 16064761), (215, 554488560), (216, 72672912), (217, 36396432), (218, 11144928), (219, 1151947689),
    (220, 125030846), (221, 118227626), (222, 48508789), (223, 6107808), (225, 52827457), (227, 33581628),
    (228, 1115472117), (229, 113490854), (230, 119585402), (231, 47603605), (232, 1089415461), (233, 105390782),
    (234, 106765802), (235, 50632861), (236, 5500080), (237, 916680), (238, 193662006), (239, 32277001),
    (243, 28013268), (245, 4668878), (249, 2468016), (250, 411336), (251, 277532214), (253, 46255369),
    (254, 12086496), (256, 2014416), (257, 10954129), (258, 4897667), (259, 29907265), (263, 1500804),
    (265, 19918608), (267, 8527932), (268, 20329944), (269, 36495900), (270, 6716160), (271, 22169904),
    (289, 6989184), (297, 266796), (298, 452592), (299, 719388), (311, 5921712), (312, 21339312),
    (313, 12587160), (314, 19791384), (315, 11929512), (317, 957192), (320, 1234008), (321, 905184),
    (322, 1234008), (323, 1234008), (325, 8376684), (328, 1989348), (336, 755340), (340, 2875656),
    (341, 6222588), (344, 6222588), (345, 4248144), (346, 2875656), (350, 7107624), (351, 7570152),
    (355, 7570152), (356, 7570152), (359, 7107624), (360, 7570152), (362, 7570152), (363, 7570152),
    (365, 7107624), (367, 266796), (368, 7255980), (371, 266796), (372, 7255980), (373, 6840828),
    (374, 7303356), (376, 14559336), (378, 7570152), (379, 266796), (380, 7255980), (381, 7107624),
    (383, 6989184), (384, 7374420), (385, 7836948), (386, 14826132), (388, 7570152), (389, 6989184),
    (390, 13978200), (391, 94456346), (392, 57187477), (393, 19918608), (394, 9959304), (395, 47228173),
    (396, 9959304), (398, 39837216), (399, 95588234), (400, 47794117), (403, 47794117), (406, 25583796),
    (407, 17055864), (408, 128627954), (409, 75095953), (410, 21563952), (411, 10781976), (412, 64313977),
    (413, 10781976), (414, 39425880), (415, 331101026), (416, 240293389), (417, 149485752), (418, 74742876),
    (419, 241100005), (420, 150292368), (421, 151098984), (422, 186650424), (424, 78716160), (425, 53464656),
    (426, 28213152), (427, 14106576), (428, 39358080), (429, 14106576), (431, 38296560), (432, 181057382),
    (433, 111338545), (434, 41619708), (435, 20409660), (436, 104535325), (437, 34816488), (438, 28013268),
    (440, 168341786), (441, 96359989), (442, 24378192), (444, 102454537), (445, 30472740), (446, 36567288),
    (447, 18283644), (449, 117765962), (450, 61633021), (451, 5500080), (453, 63008041), (454, 6875100),
    (455, 8250120), (456, 4125060), (457, 58077469), (458, 58420248), (459, 48869726), (460, 42381720),
    (461, 52192356), (463, 88171393), (464, 47041452), (466, 9940260)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node14_checked : check (⟨[(265, -1)], -1⟩ :: ⟨[(224, 1)], 14⟩ :: rows) node14 = true :=
  by decide +kernel

private def node2 : Refutation 314 :=
  .split 265 0 node3 node14

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node2_checked : check (⟨[(224, 1)], 14⟩ :: rows) node2 = true :=
  Bool.and_eq_true_iff.mpr ⟨node3_checked, node14_checked⟩

private def node15 : Refutation 314 :=
  (.combination [
    (0, 11493), (1, 11886), (2, 3255), (5, 72), (7, 72), (15, 72),
    (16, 707), (17, 144), (22, 144), (24, 144), (28, 72), (29, 72),
    (32, 72), (33, 72), (36, 72), (41, 1555), (43, 707), (44, 1555),
    (45, 1627), (46, 1555), (47, 1627), (51, 707), (52, 144), (55, 72),
    (59, 72), (60, 779), (62, 144), (63, 72), (66, 72), (71, 72),
    (72, 72), (75, 72), (76, 72), (79, 72), (82, 72), (86, 672),
    (88, 672), (89, 816), (90, 672), (91, 816), (94, 144), (95, 72),
    (96, 779), (101, 72), (102, 72), (103, 72), (106, 72), (108, 72),
    (111, 72), (112, 72), (117, 72), (119, 8337), (120, 3021), (127, 762),
    (128, 762), (129, 762), (130, 762), (131, 762), (132, 762), (133, 762),
    (135, 762), (136, 762), (137, 762), (138, 762), (144, 762), (145, 762),
    (146, 762), (147, 762), (148, 762), (150, 762), (151, 762), (152, 762),
    (153, 762), (174, 762), (175, 762), (177, 762), (178, 762), (180, 762),
    (181, 762), (182, 762), (183, 762), (190, 34074), (191, 5307), (192, 5307),
    (193, 5307), (194, 102852), (195, 12102), (196, 9969), (197, 3855), (198, 92025),
    (199, 14007), (200, 6051), (201, 1134), (202, 5307), (204, 5307), (206, 94692),
    (207, 12102), (208, 8337), (209, 3039), (210, 94692), (211, 12102), (212, 8337),
    (213, 3039), (214, 102852), (215, 12102), (216, 9969), (217, 3855), (218, 101331),
    (219, 12174), (220, 11022), (221, 3783), (223, 3255), (224, 5307), (226, 5307),
    (227, 94692), (228, 12102), (229, 8337), (230, 3039), (231, 101331), (232, 12174),
    (233, 11022), (234, 3783), (237, 4464), (238, 744), (239, 2232), (240, 2232),
    (241, 744), (242, 2304), (243, 2160), (244, 744), (245, 4464), (246, 744),
    (247, 2904), (248, 1560), (249, 744), (250, 1560), (251, 2904), (252, 744),
    (253, 2160), (254, 2304), (255, 744), (264, 690), (265, 2262), (266, 4173),
    (267, 1506), (268, 1506), (270, 690), (273, 72), (274, 72), (275, 1506),
    (277, 72), (278, 672), (306, 1632), (307, 1632), (308, 2685), (309, 2685),
    (310, 425), (311, 2052), (312, 1980), (313, 425), (314, 353), (315, 353),
    (316, 1980), (317, 234), (327, 72), (335, 72), (338, 72), (340, 72),
    (342, 72), (348, 72), (354, 762), (355, 762), (361, 762), (362, 762),
    (366, 762), (367, 762), (370, 762), (371, 762), (375, 762), (384, 762),
    (385, 762), (387, 762), (390, 16746), (391, 10632), (392, 4518), (393, 2259),
    (394, 9189), (395, 3075), (396, 1632), (398, 17400), (399, 12483), (400, 7566),
    (401, 3783), (402, 8700), (403, 3783), (405, 4953), (407, 15114), (408, 9816),
    (409, 4518), (410, 2259), (411, 7557), (412, 2259), (414, 15114), (415, 9816),
    (416, 4518), (417, 2259), (418, 7557), (419, 2259), (423, 16746), (424, 10632),
    (425, 4518), (426, 2259), (427, 9189), (428, 3075), (429, 1632), (431, 21390),
    (432, 14151), (433, 6912), (434, 3456), (435, 12999), (436, 5760), (437, 4608),
    (439, 15114), (440, 9816), (441, 4518), (442, 2259), (443, 7557), (444, 2259),
    (448, 21390), (449, 14151), (450, 6912), (451, 3456), (452, 12999), (453, 5760),
    (454, 4608), (456, 7430), (457, 6867), (458, 6723), (459, 7430), (460, 7574),
    (462, 7574), (463, 6723), (465, 1827)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node15_checked : check (⟨[(224, -1)], -15⟩ :: rows) node15 = true :=
  by decide +kernel

private def certificate : Refutation 314 :=
  .split 224 14 node2 node15

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem checked : check (rows) certificate = true :=
  Bool.and_eq_true_iff.mpr ⟨node2_checked, node15_checked⟩

private theorem no_profile (x : Fin 314 → ℤ) (h : ∀ r ∈ rows, lhs x r ≤ r.rhs) : False :=
  false_of_checked x rows certificate checked h

open D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
open Q9DisconnectedRowCatalogue

def layout : Bool → Finset Q9MonochromaticProfiles.Mask
  | false => {11}
  | true => {0, 1, 2, 5, 6, 12, 13}

private def exposures : List (Bool × Q9MonochromaticProfiles.Mask) := [(false, 11), (true, 0), (true, 1), (true, 2), (true, 5), (true, 6), (true, 12), (true, 13)]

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
  .chosenDegree false 0 true,
  .chosenDegree false 0 false,
  .oppositeDegree false 0 true,
  .oppositeDegree false 0 false,
  .edgeSource false 0 0,
  .edgeTarget false 0 0,
  .edgeSource false 0 1,
  .edgeTarget false 0 1,
  .edgeSource false 0 2,
  .edgeSource false 0 3,
  .chosenDegree false 1 true,
  .oppositeDegree false 1 true,
  .oppositeDegree false 1 false,
  .edgeTarget false 1 0,
  .edgeSource false 1 1,
  .edgeTarget false 1 2,
  .edgeSource false 1 3,
  .chosenDegree false 2 true,
  .chosenDegree false 2 false,
  .oppositeDegree false 2 true,
  .edgeSource false 2 0,
  .edgeTarget false 2 1,
  .edgeSource false 2 2,
  .edgeTarget false 2 2,
  .edgeSource false 2 3,
  .chosenDegree false 3 true,
  .chosenDegree false 3 false,
  .oppositeDegree false 3 true,
  .oppositeDegree false 3 false,
  .edgeTarget false 3 0,
  .edgeTarget false 3 1,
  .edgeTarget false 3 2,
  .chosenDegree false 4 true,
  .chosenDegree false 4 false,
  .oppositeDegree false 4 true,
  .oppositeDegree false 4 false,
  .edgeTarget false 4 0,
  .edgeTarget false 4 1,
  .edgeTarget false 4 2,
  .edgeTarget false 4 3,
  .chosenDegree false 5 true,
  .oppositeDegree false 5 true,
  .oppositeDegree false 5 false,
  .edgeSource false 5 0,
  .edgeSource false 5 1,
  .edgeTarget false 5 2,
  .edgeSource false 5 3,
  .edgeTarget false 5 3,
  .chosenDegree false 6 true,
  .oppositeDegree false 6 true,
  .oppositeDegree false 6 false,
  .edgeSource false 6 0,
  .edgeSource false 6 1,
  .edgeTarget false 6 2,
  .edgeSource false 6 3,
  .chosenDegree false 7 true,
  .chosenDegree false 7 false,
  .oppositeDegree false 7 true,
  .oppositeDegree false 7 false,
  .edgeTarget false 7 0,
  .edgeTarget false 7 1,
  .edgeSource false 7 2,
  .edgeSource false 7 3,
  .chosenDegree false 8 true,
  .oppositeDegree false 8 false,
  .edgeSource false 8 1,
  .edgeTarget false 8 3,
  .chosenDegree false 9 true,
  .oppositeDegree false 9 false,
  .edgeTarget false 9 0,
  .edgeTarget false 9 3,
  .chosenDegree false 10 true,
  .chosenDegree false 10 false,
  .oppositeDegree false 10 true,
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
  .oppositeDegree false 12 false,
  .edgeSource false 12 1,
  .edgeSource false 12 2,
  .edgeSource false 12 3,
  .chosenDegree false 13 true,
  .oppositeDegree false 13 false,
  .edgeSource false 13 0,
  .edgeTarget false 13 0,
  .edgeSource false 13 1,
  .edgeSource false 13 2,
  .edgeTarget false 13 3,
  .chosenDegree false 14 false,
  .oppositeDegree false 14 true,
  .oppositeDegree false 14 false,
  .edgeSource false 14 0,
  .edgeTarget false 14 1,
  .edgeSource false 14 2,
  .edgeSource false 14 3,
  .edgeTarget false 14 3,
  .chosenDegree false 15 true,
  .chosenDegree false 15 false,
  .oppositeDegree false 15 true,
  .edgeTarget false 15 0,
  .edgeTarget false 15 1,
  .edgeSource false 15 3,
  .edgeTarget false 15 3,
  .chosenSum true true,
  .oppositeSum true true,
  .freeSum true true,
  .edgeSum true 0 true,
  .edgeSum true 0 false,
  .edgeSum true 1 false,
  .edgeSum true 2 true,
  .edgeSum true 3 false,
  .chosenDegree true 0 false,
  .oppositeDegree true 0 true,
  .edgeTarget true 0 3,
  .chosenDegree true 1 false,
  .oppositeDegree true 1 true,
  .edgeTarget true 1 1,
  .edgeTarget true 1 3,
  .chosenDegree true 2 true,
  .chosenDegree true 2 false,
  .oppositeDegree true 2 true,
  .edgeTarget true 2 0,
  .edgeTarget true 2 3,
  .chosenDegree true 3 true,
  .chosenDegree true 3 false,
  .oppositeDegree true 3 true,
  .oppositeDegree true 3 false,
  .edgeTarget true 3 3,
  .chosenDegree true 4 false,
  .oppositeDegree true 4 true,
  .chosenDegree true 5 false,
  .oppositeDegree true 5 true,
  .edgeTarget true 5 1,
  .chosenDegree true 6 true,
  .chosenDegree true 6 false,
  .oppositeDegree true 6 true,
  .edgeTarget true 6 0,
  .edgeTarget true 6 3,
  .chosenDegree true 7 true,
  .chosenDegree true 7 false,
  .oppositeDegree true 7 true,
  .oppositeDegree true 7 false,
  .chosenDegree true 8 true,
  .chosenDegree true 8 false,
  .oppositeDegree true 8 true,
  .oppositeDegree true 8 false,
  .chosenDegree true 9 true,
  .chosenDegree true 9 false,
  .oppositeDegree true 9 true,
  .oppositeDegree true 9 false,
  .chosenDegree true 10 true,
  .oppositeDegree true 10 false,
  .chosenDegree true 11 true,
  .oppositeDegree true 11 false,
  .edgeSource true 11 0,
  .edgeSource true 11 1,
  .edgeSource true 11 2,
  .chosenDegree true 12 true,
  .chosenDegree true 12 false,
  .oppositeDegree true 12 true,
  .oppositeDegree true 12 false,
  .edgeTarget true 12 1,
  .edgeTarget true 12 2,
  .chosenDegree true 13 true,
  .chosenDegree true 13 false,
  .oppositeDegree true 13 true,
  .edgeTarget true 13 1,
  .edgeTarget true 13 2,
  .chosenDegree true 14 true,
  .oppositeDegree true 14 false,
  .edgeTarget true 14 2,
  .chosenDegree true 15 true,
  .oppositeDegree true 15 false,
  .edgeTarget true 15 2,
  .directionSum true,
  .totalCap 0,
  .totalCap 1,
  .totalCap 2,
  .mixedOneHot 3 false,
  .mixedChosen false 3 false,
  .mixedChosen true 3 false,
  .mixedOpposite 3,
  .mixedOneHot 4 false,
  .mixedChosen false 4 false,
  .mixedChosen true 4 false,
  .mixedOpposite 4,
  .totalCap 5,
  .exposedJoint true 5,
  .totalCap 6,
  .exposedJoint true 6,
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
  .mixedOneHot 10 false,
  .mixedChosen false 10 false,
  .mixedChosen true 10 false,
  .mixedOpposite 10,
  .totalCap 11,
  .exposedJoint false 11,
  .totalCap 12,
  .exposedJoint true 12,
  .totalCap 13,
  .mixedOneHot 14 false,
  .mixedChosen false 14 false,
  .mixedChosen true 14 false,
  .mixedOpposite 14,
  .mixedOneHot 15 false,
  .mixedChosen false 15 false,
  .mixedChosen true 15 false,
  .mixedOpposite 15,
  .exposureLink false 11 2,
  .exposureCap false 11,
  .exposureLink true 0 3,
  .exposureCap true 0,
  .exposureLink true 1 3,
  .exposureLink true 1 1,
  .exposureCap true 1,
  .exposureLink true 2 3,
  .exposureLink true 2 0,
  .exposureCap true 2,
  .exposureLink true 5 1,
  .exposureCap true 5,
  .exposureLink true 6 3,
  .exposureLink true 6 0,
  .exposureCap true 6,
  .exposureLink true 12 2,
  .exposureLink true 12 1,
  .exposureCap true 12,
  .exposureLink true 13 2,
  .exposureLink true 13 1,
  .exposureCap true 13,
  .midpointJoint 11 1 3 3 1,
  .midpointJoint 11 2 3 3 0,
  .midpointJoint 11 13 9 1 2,
  .midpointJoint 11 13 15 2 1,
  .crossOpposite false 11 0,
  .crossOpposite false 11 1,
  .crossOpposite false 11 2,
  .crossOpposite false 11 3,
  .receiver false 3,
  .mixedFree false 4,
  .receiver false 4,
  .receiver false 7,
  .receiver false 8,
  .mixedFiveOpposite false 8,
  .receiver false 9,
  .mixedFiveOpposite false 9,
  .receiver false 10,
  .mixedFiveOpposite false 10,
  .mixedFree false 14,
  .receiver false 14,
  .receiver false 15,
  .mixedFiveOpposite false 15,
  .exposedFree false 11 0,
  .exposedForeign false 11 0,
  .edgeOverlap true 0 1,
  .edgeOverlap true 0 2,
  .edgeOverlap true 2 1,
  .edgeOverlap true 5 0,
  .edgeOverlap true 5 3,
  .edgeOverlap true 6 1,
  .edgeOverlap true 6 2,
  .crossOpposite true 12 2,
  .edgeOverlap true 12 3,
  .edgeOverlap true 13 3,
  .mixedFree true 3,
  .mixedFree true 4,
  .mixedFiveOpposite true 4,
  .mixedFiveOpposite true 7,
  .mixedFree true 8,
  .mixedFiveOpposite true 8,
  .mixedFree true 10,
  .mixedFree true 14,
  .mixedFiveOpposite true 14,
  .mixedFree true 15,
  .oppositeZero true 0,
  .oppositeZero true 5,
  .exposedForeign true 6 0,
  .exposedForeign true 12 1,
  .oppositeZero true 13,
  .chosenLowerMixed false 14,
  .chosenLowerMixed true 3,
  .chosenLowerMixed true 9,
  .chosenLowerMixed true 10,
  .chosenLowerMixed true 15,
  .nonneg (.opposite false 0),
  .nonneg (.opposite false 1),
  .nonneg (.opposite false 2),
  .nonneg (.opposite false 5),
  .nonneg (.opposite false 6),
  .nonneg (.opposite false 12),
  .nonneg (.opposite false 13),
  .nonneg (.opposite true 11),
  .nonneg (.free false 0),
  .nonneg (.free false 1),
  .nonneg (.free false 2),
  .nonneg (.free false 5),
  .nonneg (.free false 6),
  .nonneg (.free false 12),
  .nonneg (.free false 13),
  .nonneg (.edge false 0 0),
  .nonneg (.edge false 0 2),
  .nonneg (.edge false 3 0),
  .nonneg (.edge false 3 1),
  .nonneg (.edge false 4 0),
  .nonneg (.edge false 4 2),
  .nonneg (.edge false 4 3),
  .nonneg (.edge false 5 0),
  .nonneg (.edge false 6 2),
  .nonneg (.edge false 6 3),
  .nonneg (.edge false 7 0),
  .nonneg (.edge false 7 1),
  .nonneg (.edge false 8 0),
  .nonneg (.edge false 8 2),
  .nonneg (.edge false 8 3),
  .nonneg (.edge false 9 2),
  .nonneg (.edge false 9 3),
  .nonneg (.edge false 10 0),
  .nonneg (.edge false 12 0),
  .nonneg (.edge false 12 2),
  .nonneg (.edge false 12 3),
  .nonneg (.edge false 14 2),
  .nonneg (.edge false 15 0),
  .nonneg (.edge false 15 2),
  .nonneg (.edge true 0 0),
  .nonneg (.edge true 0 1),
  .nonneg (.edge true 1 0),
  .nonneg (.edge true 1 2),
  .nonneg (.edge true 2 1),
  .nonneg (.edge true 3 0),
  .nonneg (.edge true 3 1),
  .nonneg (.edge true 3 2),
  .nonneg (.edge true 3 3),
  .nonneg (.edge true 4 0),
  .nonneg (.edge true 4 1),
  .nonneg (.edge true 4 3),
  .nonneg (.edge true 7 0),
  .nonneg (.edge true 7 1),
  .nonneg (.edge true 7 3),
  .nonneg (.edge true 8 0),
  .nonneg (.edge true 8 1),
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
  .nonneg (.edge true 13 0),
  .nonneg (.edge true 13 3),
  .nonneg (.edge true 14 0),
  .nonneg (.edge true 14 1),
  .nonneg (.edge true 14 3),
  .nonneg (.edge true 15 0),
  .nonneg (.edge true 15 1),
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
  .nonneg (.mix 4 1 1),
  .nonneg (.mix 4 1 2),
  .nonneg (.mix 4 1 3),
  .nonneg (.mix 4 1 4),
  .nonneg (.mix 4 2 1),
  .nonneg (.mix 4 2 2),
  .nonneg (.mix 4 3 1),
  .nonneg (.mix 4 4 1),
  .nonneg (.mix 4 5 1),
  .nonneg (.mix 7 1 1),
  .nonneg (.mix 7 1 2),
  .nonneg (.mix 7 1 3),
  .nonneg (.mix 7 1 4),
  .nonneg (.mix 7 2 1),
  .nonneg (.mix 7 2 2),
  .nonneg (.mix 7 4 1),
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
  .nonneg (.mix 14 1 1),
  .nonneg (.mix 14 1 2),
  .nonneg (.mix 14 1 3),
  .nonneg (.mix 14 1 4),
  .nonneg (.mix 14 2 1),
  .nonneg (.mix 14 2 2),
  .nonneg (.mix 14 3 1),
  .nonneg (.mix 14 4 1),
  .nonneg (.mix 14 5 1),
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
  .chosenZero false 5,
  .chosenZero false 6,
  .chosenUpperMixed false 9,
  .chosenZero false 12,
  .chosenZero false 13,
  .chosenUpperMixed true 4,
  .chosenZero true 11,
  .mixUpper 4 1 4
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

end Q9DisconnectedEightReplay46
