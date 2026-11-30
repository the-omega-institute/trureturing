/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9DisconnectedEightReplay50
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact integer refutation for a disconnected eight-pure representative. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9IntegerProfileReplay
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9DisconnectedRowCatalogue

-- Generated from disconnected-exact.jsonl line 50 by generate.py.
-- Pure false masks [11] and pure true masks [0, 1, 2, 5, 6, 13, 14].
-- Row comments name the source and its explicit colour, mask and axis arguments.
-- Lean checks the annotations against the exact sparse rows and layout.

/-! Verified row and integer certificates for a transverse orbit representative. -/

set_option autoImplicit false

namespace Q9DisconnectedEightReplay50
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
  -- 8 matrix[7] upper · Q9ProfileRows.chosen_degree(false, 0) [equality, left ≤ right]
  ⟨[(0, 3), (64, -1), (96, -1), (97, -1), (98, -1), (99, -1)], 0⟩,
  -- 9 matrix[8] lower · Q9ProfileRows.opposite_degree(false, 0) [equality, right ≤ left]
  ⟨[(32, -3), (64, 1), (100, 1), (105, 1), (114, 1), (131, 1)], 0⟩,
  -- 10 matrix[10] upper · Q9ProfileRows.edge_target(false, 0, 0)
  ⟨[(33, -1), (96, 1)], 0⟩,
  -- 11 matrix[13] upper · Q9ProfileRows.edge_source(false, 0, 1)
  ⟨[(0, -1), (97, 1)], 0⟩,
  -- 12 matrix[14] upper · Q9ProfileRows.edge_target(false, 0, 1)
  ⟨[(34, -1), (97, 1)], 0⟩,
  -- 13 matrix[17] upper · Q9ProfileRows.edge_source(false, 0, 2)
  ⟨[(0, -1), (98, 1)], 0⟩,
  -- 14 matrix[21] upper · Q9ProfileRows.edge_source(false, 0, 3)
  ⟨[(0, -1), (99, 1)], 0⟩,
  -- 15 matrix[25] upper · Q9ProfileRows.chosen_degree(false, 1) [equality, left ≤ right]
  ⟨[(1, 3), (65, -1), (100, -1), (101, -1), (102, -1), (103, -1)], 0⟩,
  -- 16 matrix[26] lower · Q9ProfileRows.opposite_degree(false, 1) [equality, right ≤ left]
  ⟨[(33, -3), (65, 1), (96, 1), (109, 1), (118, 1), (135, 1)], 0⟩,
  -- 17 matrix[26] upper · Q9ProfileRows.opposite_degree(false, 1) [equality, left ≤ right]
  ⟨[(33, 3), (65, -1), (96, -1), (109, -1), (118, -1), (135, -1)], 0⟩,
  -- 18 matrix[28] upper · Q9ProfileRows.edge_target(false, 1, 0)
  ⟨[(32, -1), (100, 1)], 0⟩,
  -- 19 matrix[31] upper · Q9ProfileRows.edge_source(false, 1, 1)
  ⟨[(1, -1), (101, 1)], 0⟩,
  -- 20 matrix[36] upper · Q9ProfileRows.edge_target(false, 1, 2)
  ⟨[(37, -1), (102, 1)], 0⟩,
  -- 21 matrix[39] upper · Q9ProfileRows.edge_source(false, 1, 3)
  ⟨[(1, -1), (103, 1)], 0⟩,
  -- 22 matrix[43] upper · Q9ProfileRows.chosen_degree(false, 2) [equality, left ≤ right]
  ⟨[(2, 3), (66, -1), (104, -1), (105, -1), (106, -1), (107, -1)], 0⟩,
  -- 23 matrix[44] lower · Q9ProfileRows.opposite_degree(false, 2) [equality, right ≤ left]
  ⟨[(34, -3), (66, 1), (97, 1), (108, 1), (122, 1), (139, 1)], 0⟩,
  -- 24 matrix[45] upper · Q9ProfileRows.edge_source(false, 2, 0)
  ⟨[(2, -1), (104, 1)], 0⟩,
  -- 25 matrix[49] upper · Q9ProfileRows.edge_source(false, 2, 1)
  ⟨[(2, -1), (105, 1)], 0⟩,
  -- 26 matrix[50] upper · Q9ProfileRows.edge_target(false, 2, 1)
  ⟨[(32, -1), (105, 1)], 0⟩,
  -- 27 matrix[54] upper · Q9ProfileRows.edge_target(false, 2, 2)
  ⟨[(38, -1), (106, 1)], 0⟩,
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
  -- 35 matrix[71] upper · Q9ProfileRows.edge_source(false, 3, 2)
  ⟨[(3, -1), (110, 1)], 0⟩,
  -- 36 matrix[72] upper · Q9ProfileRows.edge_target(false, 3, 2)
  ⟨[(39, -1), (110, 1)], 0⟩,
  -- 37 matrix[79] lower · Q9ProfileRows.chosen_degree(false, 4) [equality, right ≤ left]
  ⟨[(4, -3), (68, 1), (112, 1), (113, 1), (114, 1), (115, 1)], 0⟩,
  -- 38 matrix[79] upper · Q9ProfileRows.chosen_degree(false, 4) [equality, left ≤ right]
  ⟨[(4, 3), (68, -1), (112, -1), (113, -1), (114, -1), (115, -1)], 0⟩,
  -- 39 matrix[80] lower · Q9ProfileRows.opposite_degree(false, 4) [equality, right ≤ left]
  ⟨[(36, -3), (68, 1), (98, 1), (116, 1), (121, 1), (147, 1)], 0⟩,
  -- 40 matrix[80] upper · Q9ProfileRows.opposite_degree(false, 4) [equality, left ≤ right]
  ⟨[(36, 3), (68, -1), (98, -1), (116, -1), (121, -1), (147, -1)], 0⟩,
  -- 41 matrix[82] upper · Q9ProfileRows.edge_target(false, 4, 0)
  ⟨[(37, -1), (112, 1)], 0⟩,
  -- 42 matrix[86] upper · Q9ProfileRows.edge_target(false, 4, 1)
  ⟨[(38, -1), (113, 1)], 0⟩,
  -- 43 matrix[90] upper · Q9ProfileRows.edge_target(false, 4, 2)
  ⟨[(32, -1), (114, 1)], 0⟩,
  -- 44 matrix[93] upper · Q9ProfileRows.edge_source(false, 4, 3)
  ⟨[(4, -1), (115, 1)], 0⟩,
  -- 45 matrix[94] upper · Q9ProfileRows.edge_target(false, 4, 3)
  ⟨[(44, -1), (115, 1)], 0⟩,
  -- 46 matrix[97] lower · Q9ProfileRows.chosen_degree(false, 5) [equality, right ≤ left]
  ⟨[(5, -3), (69, 1), (116, 1), (117, 1), (118, 1), (119, 1)], 0⟩,
  -- 47 matrix[99] upper · Q9ProfileRows.edge_source(false, 5, 0)
  ⟨[(5, -1), (116, 1)], 0⟩,
  -- 48 matrix[103] upper · Q9ProfileRows.edge_source(false, 5, 1)
  ⟨[(5, -1), (117, 1)], 0⟩,
  -- 49 matrix[108] upper · Q9ProfileRows.edge_target(false, 5, 2)
  ⟨[(33, -1), (118, 1)], 0⟩,
  -- 50 matrix[111] upper · Q9ProfileRows.edge_source(false, 5, 3)
  ⟨[(5, -1), (119, 1)], 0⟩,
  -- 51 matrix[112] upper · Q9ProfileRows.edge_target(false, 5, 3)
  ⟨[(45, -1), (119, 1)], 0⟩,
  -- 52 matrix[115] lower · Q9ProfileRows.chosen_degree(false, 6) [equality, right ≤ left]
  ⟨[(6, -3), (70, 1), (120, 1), (121, 1), (122, 1), (123, 1)], 0⟩,
  -- 53 matrix[117] upper · Q9ProfileRows.edge_source(false, 6, 0)
  ⟨[(6, -1), (120, 1)], 0⟩,
  -- 54 matrix[121] upper · Q9ProfileRows.edge_source(false, 6, 1)
  ⟨[(6, -1), (121, 1)], 0⟩,
  -- 55 matrix[126] upper · Q9ProfileRows.edge_target(false, 6, 2)
  ⟨[(34, -1), (122, 1)], 0⟩,
  -- 56 matrix[129] upper · Q9ProfileRows.edge_source(false, 6, 3)
  ⟨[(6, -1), (123, 1)], 0⟩,
  -- 57 matrix[130] upper · Q9ProfileRows.edge_target(false, 6, 3)
  ⟨[(46, -1), (123, 1)], 0⟩,
  -- 58 matrix[133] lower · Q9ProfileRows.chosen_degree(false, 7) [equality, right ≤ left]
  ⟨[(7, -3), (71, 1), (124, 1), (125, 1), (126, 1), (127, 1)], 0⟩,
  -- 59 matrix[133] upper · Q9ProfileRows.chosen_degree(false, 7) [equality, left ≤ right]
  ⟨[(7, 3), (71, -1), (124, -1), (125, -1), (126, -1), (127, -1)], 0⟩,
  -- 60 matrix[134] lower · Q9ProfileRows.opposite_degree(false, 7) [equality, right ≤ left]
  ⟨[(39, -3), (71, 1), (110, 1), (117, 1), (120, 1), (159, 1)], 0⟩,
  -- 61 matrix[134] upper · Q9ProfileRows.opposite_degree(false, 7) [equality, left ≤ right]
  ⟨[(39, 3), (71, -1), (110, -1), (117, -1), (120, -1), (159, -1)], 0⟩,
  -- 62 matrix[136] upper · Q9ProfileRows.edge_target(false, 7, 0)
  ⟨[(38, -1), (124, 1)], 0⟩,
  -- 63 matrix[140] upper · Q9ProfileRows.edge_target(false, 7, 1)
  ⟨[(37, -1), (125, 1)], 0⟩,
  -- 64 matrix[143] upper · Q9ProfileRows.edge_source(false, 7, 2)
  ⟨[(7, -1), (126, 1)], 0⟩,
  -- 65 matrix[147] upper · Q9ProfileRows.edge_source(false, 7, 3)
  ⟨[(7, -1), (127, 1)], 0⟩,
  -- 66 matrix[151] lower · Q9ProfileRows.chosen_degree(false, 8) [equality, right ≤ left]
  ⟨[(8, -3), (72, 1), (128, 1), (129, 1), (130, 1), (131, 1)], 0⟩,
  -- 67 matrix[151] upper · Q9ProfileRows.chosen_degree(false, 8) [equality, left ≤ right]
  ⟨[(8, 3), (72, -1), (128, -1), (129, -1), (130, -1), (131, -1)], 0⟩,
  -- 68 matrix[152] lower · Q9ProfileRows.opposite_degree(false, 8) [equality, right ≤ left]
  ⟨[(40, -3), (72, 1), (99, 1), (132, 1), (137, 1), (146, 1)], 0⟩,
  -- 69 matrix[152] upper · Q9ProfileRows.opposite_degree(false, 8) [equality, left ≤ right]
  ⟨[(40, 3), (72, -1), (99, -1), (132, -1), (137, -1), (146, -1)], 0⟩,
  -- 70 matrix[157] upper · Q9ProfileRows.edge_source(false, 8, 1)
  ⟨[(8, -1), (129, 1)], 0⟩,
  -- 71 matrix[161] upper · Q9ProfileRows.edge_source(false, 8, 2)
  ⟨[(8, -1), (130, 1)], 0⟩,
  -- 72 matrix[162] upper · Q9ProfileRows.edge_target(false, 8, 2)
  ⟨[(44, -1), (130, 1)], 0⟩,
  -- 73 matrix[166] upper · Q9ProfileRows.edge_target(false, 8, 3)
  ⟨[(32, -1), (131, 1)], 0⟩,
  -- 74 matrix[169] lower · Q9ProfileRows.chosen_degree(false, 9) [equality, right ≤ left]
  ⟨[(9, -3), (73, 1), (132, 1), (133, 1), (134, 1), (135, 1)], 0⟩,
  -- 75 matrix[169] upper · Q9ProfileRows.chosen_degree(false, 9) [equality, left ≤ right]
  ⟨[(9, 3), (73, -1), (132, -1), (133, -1), (134, -1), (135, -1)], 0⟩,
  -- 76 matrix[170] lower · Q9ProfileRows.opposite_degree(false, 9) [equality, right ≤ left]
  ⟨[(41, -3), (73, 1), (103, 1), (128, 1), (141, 1), (150, 1)], 0⟩,
  -- 77 matrix[170] upper · Q9ProfileRows.opposite_degree(false, 9) [equality, left ≤ right]
  ⟨[(41, 3), (73, -1), (103, -1), (128, -1), (141, -1), (150, -1)], 0⟩,
  -- 78 matrix[171] upper · Q9ProfileRows.edge_source(false, 9, 0)
  ⟨[(9, -1), (132, 1)], 0⟩,
  -- 79 matrix[172] upper · Q9ProfileRows.edge_target(false, 9, 0)
  ⟨[(40, -1), (132, 1)], 0⟩,
  -- 80 matrix[180] upper · Q9ProfileRows.edge_target(false, 9, 2)
  ⟨[(45, -1), (134, 1)], 0⟩,
  -- 81 matrix[184] upper · Q9ProfileRows.edge_target(false, 9, 3)
  ⟨[(33, -1), (135, 1)], 0⟩,
  -- 82 matrix[187] lower · Q9ProfileRows.chosen_degree(false, 10) [equality, right ≤ left]
  ⟨[(10, -3), (74, 1), (136, 1), (137, 1), (138, 1), (139, 1)], 0⟩,
  -- 83 matrix[187] upper · Q9ProfileRows.chosen_degree(false, 10) [equality, left ≤ right]
  ⟨[(10, 3), (74, -1), (136, -1), (137, -1), (138, -1), (139, -1)], 0⟩,
  -- 84 matrix[188] lower · Q9ProfileRows.opposite_degree(false, 10) [equality, right ≤ left]
  ⟨[(42, -3), (74, 1), (107, 1), (129, 1), (140, 1), (154, 1)], 0⟩,
  -- 85 matrix[188] upper · Q9ProfileRows.opposite_degree(false, 10) [equality, left ≤ right]
  ⟨[(42, 3), (74, -1), (107, -1), (129, -1), (140, -1), (154, -1)], 0⟩,
  -- 86 matrix[193] upper · Q9ProfileRows.edge_source(false, 10, 1)
  ⟨[(10, -1), (137, 1)], 0⟩,
  -- 87 matrix[194] upper · Q9ProfileRows.edge_target(false, 10, 1)
  ⟨[(40, -1), (137, 1)], 0⟩,
  -- 88 matrix[198] upper · Q9ProfileRows.edge_target(false, 10, 2)
  ⟨[(46, -1), (138, 1)], 0⟩,
  -- 89 matrix[202] upper · Q9ProfileRows.edge_target(false, 10, 3)
  ⟨[(34, -1), (139, 1)], 0⟩,
  -- 90 matrix[205] upper · Q9ProfileRows.chosen_degree(false, 11) [equality, left ≤ right]
  ⟨[(11, 3), (75, -1), (140, -1), (141, -1), (142, -1), (143, -1)], 0⟩,
  -- 91 matrix[206] lower · Q9ProfileRows.opposite_degree(false, 11) [equality, right ≤ left]
  ⟨[(43, -3), (75, 1), (111, 1), (133, 1), (136, 1), (158, 1)], 0⟩,
  -- 92 matrix[208] upper · Q9ProfileRows.edge_target(false, 11, 0)
  ⟨[(42, -1), (140, 1)], 0⟩,
  -- 93 matrix[212] upper · Q9ProfileRows.edge_target(false, 11, 1)
  ⟨[(41, -1), (141, 1)], 0⟩,
  -- 94 matrix[216] upper · Q9ProfileRows.edge_target(false, 11, 2)
  ⟨[(47, -1), (142, 1)], 0⟩,
  -- 95 matrix[220] upper · Q9ProfileRows.edge_target(false, 11, 3)
  ⟨[(35, -1), (143, 1)], 0⟩,
  -- 96 matrix[223] lower · Q9ProfileRows.chosen_degree(false, 12) [equality, right ≤ left]
  ⟨[(12, -3), (76, 1), (144, 1), (145, 1), (146, 1), (147, 1)], 0⟩,
  -- 97 matrix[223] upper · Q9ProfileRows.chosen_degree(false, 12) [equality, left ≤ right]
  ⟨[(12, 3), (76, -1), (144, -1), (145, -1), (146, -1), (147, -1)], 0⟩,
  -- 98 matrix[224] lower · Q9ProfileRows.opposite_degree(false, 12) [equality, right ≤ left]
  ⟨[(44, -3), (76, 1), (115, 1), (130, 1), (148, 1), (153, 1)], 0⟩,
  -- 99 matrix[224] upper · Q9ProfileRows.opposite_degree(false, 12) [equality, left ≤ right]
  ⟨[(44, 3), (76, -1), (115, -1), (130, -1), (148, -1), (153, -1)], 0⟩,
  -- 100 matrix[225] upper · Q9ProfileRows.edge_source(false, 12, 0)
  ⟨[(12, -1), (144, 1)], 0⟩,
  -- 101 matrix[226] upper · Q9ProfileRows.edge_target(false, 12, 0)
  ⟨[(45, -1), (144, 1)], 0⟩,
  -- 102 matrix[230] upper · Q9ProfileRows.edge_target(false, 12, 1)
  ⟨[(46, -1), (145, 1)], 0⟩,
  -- 103 matrix[233] upper · Q9ProfileRows.edge_source(false, 12, 2)
  ⟨[(12, -1), (146, 1)], 0⟩,
  -- 104 matrix[237] upper · Q9ProfileRows.edge_source(false, 12, 3)
  ⟨[(12, -1), (147, 1)], 0⟩,
  -- 105 matrix[238] upper · Q9ProfileRows.edge_target(false, 12, 3)
  ⟨[(36, -1), (147, 1)], 0⟩,
  -- 106 matrix[241] lower · Q9ProfileRows.chosen_degree(false, 13) [equality, right ≤ left]
  ⟨[(13, -3), (77, 1), (148, 1), (149, 1), (150, 1), (151, 1)], 0⟩,
  -- 107 matrix[242] upper · Q9ProfileRows.opposite_degree(false, 13) [equality, left ≤ right]
  ⟨[(45, 3), (77, -1), (119, -1), (134, -1), (144, -1), (157, -1)], 0⟩,
  -- 108 matrix[243] upper · Q9ProfileRows.edge_source(false, 13, 0)
  ⟨[(13, -1), (148, 1)], 0⟩,
  -- 109 matrix[247] upper · Q9ProfileRows.edge_source(false, 13, 1)
  ⟨[(13, -1), (149, 1)], 0⟩,
  -- 110 matrix[251] upper · Q9ProfileRows.edge_source(false, 13, 2)
  ⟨[(13, -1), (150, 1)], 0⟩,
  -- 111 matrix[256] upper · Q9ProfileRows.edge_target(false, 13, 3)
  ⟨[(37, -1), (151, 1)], 0⟩,
  -- 112 matrix[259] lower · Q9ProfileRows.chosen_degree(false, 14) [equality, right ≤ left]
  ⟨[(14, -3), (78, 1), (152, 1), (153, 1), (154, 1), (155, 1)], 0⟩,
  -- 113 matrix[259] upper · Q9ProfileRows.chosen_degree(false, 14) [equality, left ≤ right]
  ⟨[(14, 3), (78, -1), (152, -1), (153, -1), (154, -1), (155, -1)], 0⟩,
  -- 114 matrix[260] lower · Q9ProfileRows.opposite_degree(false, 14) [equality, right ≤ left]
  ⟨[(46, -3), (78, 1), (123, 1), (138, 1), (145, 1), (156, 1)], 0⟩,
  -- 115 matrix[260] upper · Q9ProfileRows.opposite_degree(false, 14) [equality, left ≤ right]
  ⟨[(46, 3), (78, -1), (123, -1), (138, -1), (145, -1), (156, -1)], 0⟩,
  -- 116 matrix[261] upper · Q9ProfileRows.edge_source(false, 14, 0)
  ⟨[(14, -1), (152, 1)], 0⟩,
  -- 117 matrix[265] upper · Q9ProfileRows.edge_source(false, 14, 1)
  ⟨[(14, -1), (153, 1)], 0⟩,
  -- 118 matrix[269] upper · Q9ProfileRows.edge_source(false, 14, 2)
  ⟨[(14, -1), (154, 1)], 0⟩,
  -- 119 matrix[274] upper · Q9ProfileRows.edge_target(false, 14, 3)
  ⟨[(38, -1), (155, 1)], 0⟩,
  -- 120 matrix[277] lower · Q9ProfileRows.chosen_degree(false, 15) [equality, right ≤ left]
  ⟨[(15, -3), (79, 1), (156, 1), (157, 1), (158, 1), (159, 1)], 0⟩,
  -- 121 matrix[277] upper · Q9ProfileRows.chosen_degree(false, 15) [equality, left ≤ right]
  ⟨[(15, 3), (79, -1), (156, -1), (157, -1), (158, -1), (159, -1)], 0⟩,
  -- 122 matrix[278] lower · Q9ProfileRows.opposite_degree(false, 15) [equality, right ≤ left]
  ⟨[(47, -3), (79, 1), (127, 1), (142, 1), (149, 1), (152, 1)], 0⟩,
  -- 123 matrix[278] upper · Q9ProfileRows.opposite_degree(false, 15) [equality, left ≤ right]
  ⟨[(47, 3), (79, -1), (127, -1), (142, -1), (149, -1), (152, -1)], 0⟩,
  -- 124 matrix[280] upper · Q9ProfileRows.edge_target(false, 15, 0)
  ⟨[(46, -1), (156, 1)], 0⟩,
  -- 125 matrix[284] upper · Q9ProfileRows.edge_target(false, 15, 1)
  ⟨[(45, -1), (157, 1)], 0⟩,
  -- 126 matrix[291] upper · Q9ProfileRows.edge_source(false, 15, 3)
  ⟨[(15, -1), (159, 1)], 0⟩,
  -- 127 matrix[292] upper · Q9ProfileRows.edge_target(false, 15, 3)
  ⟨[(39, -1), (159, 1)], 0⟩,
  -- 128 matrix[295] lower · Q9ProfileRows.chosen_sum(true) [equality, right ≤ left]
  ⟨[(16, -1), (17, -1), (18, -1), (19, -1), (20, -1), (21, -1), (22, -1), (23, -1), (24, -1), (25, -1), (26, -1), (27, -1), (28, -1), (29, -1), (30, -1), (31, -1), (225, 3)], 0⟩,
  -- 129 matrix[296] lower · Q9ProfileRows.opposite_sum(true) [equality, right ≤ left]
  ⟨[(48, -1), (49, -1), (50, -1), (51, -1), (52, -1), (53, -1), (54, -1), (55, -1), (56, -1), (57, -1), (58, -1), (59, -1), (60, -1), (61, -1), (62, -1), (63, -1), (225, 3)], 0⟩,
  -- 130 matrix[297] lower · Q9ProfileRows.free_sum(true) [equality, right ≤ left]
  ⟨[(80, -1), (81, -1), (82, -1), (83, -1), (84, -1), (85, -1), (86, -1), (87, -1), (88, -1), (89, -1), (90, -1), (91, -1), (92, -1), (93, -1), (94, -1), (95, -1), (225, 5)], 0⟩,
  -- 131 matrix[298] lower · Q9ProfileRows.edge_sum(true, 0) [equality, right ≤ left]
  ⟨[(160, -1), (164, -1), (168, -1), (172, -1), (176, -1), (180, -1), (184, -1), (188, -1), (192, -1), (196, -1), (200, -1), (204, -1), (208, -1), (212, -1), (216, -1), (220, -1), (225, 1)], 0⟩,
  -- 132 matrix[298] upper · Q9ProfileRows.edge_sum(true, 0) [equality, left ≤ right]
  ⟨[(160, 1), (164, 1), (168, 1), (172, 1), (176, 1), (180, 1), (184, 1), (188, 1), (192, 1), (196, 1), (200, 1), (204, 1), (208, 1), (212, 1), (216, 1), (220, 1), (225, -1)], 0⟩,
  -- 133 matrix[299] upper · Q9ProfileRows.edge_sum(true, 1) [equality, left ≤ right]
  ⟨[(161, 1), (165, 1), (169, 1), (173, 1), (177, 1), (181, 1), (185, 1), (189, 1), (193, 1), (197, 1), (201, 1), (205, 1), (209, 1), (213, 1), (217, 1), (221, 1), (225, -1)], 0⟩,
  -- 134 matrix[300] lower · Q9ProfileRows.edge_sum(true, 2) [equality, right ≤ left]
  ⟨[(162, -1), (166, -1), (170, -1), (174, -1), (178, -1), (182, -1), (186, -1), (190, -1), (194, -1), (198, -1), (202, -1), (206, -1), (210, -1), (214, -1), (218, -1), (222, -1), (225, 1)], 0⟩,
  -- 135 matrix[301] lower · Q9ProfileRows.edge_sum(true, 3) [equality, right ≤ left]
  ⟨[(163, -1), (167, -1), (171, -1), (175, -1), (179, -1), (183, -1), (187, -1), (191, -1), (195, -1), (199, -1), (203, -1), (207, -1), (211, -1), (215, -1), (219, -1), (223, -1), (225, 1)], 0⟩,
  -- 136 matrix[301] upper · Q9ProfileRows.edge_sum(true, 3) [equality, left ≤ right]
  ⟨[(163, 1), (167, 1), (171, 1), (175, 1), (179, 1), (183, 1), (187, 1), (191, 1), (195, 1), (199, 1), (203, 1), (207, 1), (211, 1), (215, 1), (219, 1), (223, 1), (225, -1)], 0⟩,
  -- 137 matrix[302] lower · Q9ProfileRows.chosen_degree(true, 0) [equality, right ≤ left]
  ⟨[(16, -3), (80, 1), (160, 1), (161, 1), (162, 1), (163, 1)], 0⟩,
  -- 138 matrix[302] upper · Q9ProfileRows.chosen_degree(true, 0) [equality, left ≤ right]
  ⟨[(16, 3), (80, -1), (160, -1), (161, -1), (162, -1), (163, -1)], 0⟩,
  -- 139 matrix[303] lower · Q9ProfileRows.opposite_degree(true, 0) [equality, right ≤ left]
  ⟨[(48, -3), (80, 1), (164, 1), (169, 1), (178, 1), (195, 1)], 0⟩,
  -- 140 matrix[303] upper · Q9ProfileRows.opposite_degree(true, 0) [equality, left ≤ right]
  ⟨[(48, 3), (80, -1), (164, -1), (169, -1), (178, -1), (195, -1)], 0⟩,
  -- 141 matrix[317] upper · Q9ProfileRows.edge_target(true, 0, 3)
  ⟨[(56, -1), (163, 1)], 0⟩,
  -- 142 matrix[320] upper · Q9ProfileRows.chosen_degree(true, 1) [equality, left ≤ right]
  ⟨[(17, 3), (81, -1), (164, -1), (165, -1), (166, -1), (167, -1)], 0⟩,
  -- 143 matrix[321] lower · Q9ProfileRows.opposite_degree(true, 1) [equality, right ≤ left]
  ⟨[(49, -3), (81, 1), (160, 1), (173, 1), (182, 1), (199, 1)], 0⟩,
  -- 144 matrix[327] upper · Q9ProfileRows.edge_target(true, 1, 1)
  ⟨[(51, -1), (165, 1)], 0⟩,
  -- 145 matrix[335] upper · Q9ProfileRows.edge_target(true, 1, 3)
  ⟨[(57, -1), (167, 1)], 0⟩,
  -- 146 matrix[338] upper · Q9ProfileRows.chosen_degree(true, 2) [equality, left ≤ right]
  ⟨[(18, 3), (82, -1), (168, -1), (169, -1), (170, -1), (171, -1)], 0⟩,
  -- 147 matrix[339] lower · Q9ProfileRows.opposite_degree(true, 2) [equality, right ≤ left]
  ⟨[(50, -3), (82, 1), (161, 1), (172, 1), (186, 1), (203, 1)], 0⟩,
  -- 148 matrix[341] upper · Q9ProfileRows.edge_target(true, 2, 0)
  ⟨[(51, -1), (168, 1)], 0⟩,
  -- 149 matrix[353] upper · Q9ProfileRows.edge_target(true, 2, 3)
  ⟨[(58, -1), (171, 1)], 0⟩,
  -- 150 matrix[356] lower · Q9ProfileRows.chosen_degree(true, 3) [equality, right ≤ left]
  ⟨[(19, -3), (83, 1), (172, 1), (173, 1), (174, 1), (175, 1)], 0⟩,
  -- 151 matrix[356] upper · Q9ProfileRows.chosen_degree(true, 3) [equality, left ≤ right]
  ⟨[(19, 3), (83, -1), (172, -1), (173, -1), (174, -1), (175, -1)], 0⟩,
  -- 152 matrix[357] lower · Q9ProfileRows.opposite_degree(true, 3) [equality, right ≤ left]
  ⟨[(51, -3), (83, 1), (165, 1), (168, 1), (190, 1), (207, 1)], 0⟩,
  -- 153 matrix[357] upper · Q9ProfileRows.opposite_degree(true, 3) [equality, left ≤ right]
  ⟨[(51, 3), (83, -1), (165, -1), (168, -1), (190, -1), (207, -1)], 0⟩,
  -- 154 matrix[370] upper · Q9ProfileRows.edge_source(true, 3, 3)
  ⟨[(19, -1), (175, 1)], 0⟩,
  -- 155 matrix[371] upper · Q9ProfileRows.edge_target(true, 3, 3)
  ⟨[(59, -1), (175, 1)], 0⟩,
  -- 156 matrix[374] lower · Q9ProfileRows.chosen_degree(true, 4) [equality, right ≤ left]
  ⟨[(20, -3), (84, 1), (176, 1), (177, 1), (178, 1), (179, 1)], 0⟩,
  -- 157 matrix[374] upper · Q9ProfileRows.chosen_degree(true, 4) [equality, left ≤ right]
  ⟨[(20, 3), (84, -1), (176, -1), (177, -1), (178, -1), (179, -1)], 0⟩,
  -- 158 matrix[375] lower · Q9ProfileRows.opposite_degree(true, 4) [equality, right ≤ left]
  ⟨[(52, -3), (84, 1), (162, 1), (180, 1), (185, 1), (211, 1)], 0⟩,
  -- 159 matrix[375] upper · Q9ProfileRows.opposite_degree(true, 4) [equality, left ≤ right]
  ⟨[(52, 3), (84, -1), (162, -1), (180, -1), (185, -1), (211, -1)], 0⟩,
  -- 160 matrix[392] upper · Q9ProfileRows.chosen_degree(true, 5) [equality, left ≤ right]
  ⟨[(21, 3), (85, -1), (180, -1), (181, -1), (182, -1), (183, -1)], 0⟩,
  -- 161 matrix[393] lower · Q9ProfileRows.opposite_degree(true, 5) [equality, right ≤ left]
  ⟨[(53, -3), (85, 1), (166, 1), (176, 1), (189, 1), (215, 1)], 0⟩,
  -- 162 matrix[399] upper · Q9ProfileRows.edge_target(true, 5, 1)
  ⟨[(55, -1), (181, 1)], 0⟩,
  -- 163 matrix[410] upper · Q9ProfileRows.chosen_degree(true, 6) [equality, left ≤ right]
  ⟨[(22, 3), (86, -1), (184, -1), (185, -1), (186, -1), (187, -1)], 0⟩,
  -- 164 matrix[411] lower · Q9ProfileRows.opposite_degree(true, 6) [equality, right ≤ left]
  ⟨[(54, -3), (86, 1), (170, 1), (177, 1), (188, 1), (219, 1)], 0⟩,
  -- 165 matrix[413] upper · Q9ProfileRows.edge_target(true, 6, 0)
  ⟨[(55, -1), (184, 1)], 0⟩,
  -- 166 matrix[428] lower · Q9ProfileRows.chosen_degree(true, 7) [equality, right ≤ left]
  ⟨[(23, -3), (87, 1), (188, 1), (189, 1), (190, 1), (191, 1)], 0⟩,
  -- 167 matrix[428] upper · Q9ProfileRows.chosen_degree(true, 7) [equality, left ≤ right]
  ⟨[(23, 3), (87, -1), (188, -1), (189, -1), (190, -1), (191, -1)], 0⟩,
  -- 168 matrix[429] lower · Q9ProfileRows.opposite_degree(true, 7) [equality, right ≤ left]
  ⟨[(55, -3), (87, 1), (174, 1), (181, 1), (184, 1), (223, 1)], 0⟩,
  -- 169 matrix[429] upper · Q9ProfileRows.opposite_degree(true, 7) [equality, left ≤ right]
  ⟨[(55, 3), (87, -1), (174, -1), (181, -1), (184, -1), (223, -1)], 0⟩,
  -- 170 matrix[446] lower · Q9ProfileRows.chosen_degree(true, 8) [equality, right ≤ left]
  ⟨[(24, -3), (88, 1), (192, 1), (193, 1), (194, 1), (195, 1)], 0⟩,
  -- 171 matrix[447] upper · Q9ProfileRows.opposite_degree(true, 8) [equality, left ≤ right]
  ⟨[(56, 3), (88, -1), (163, -1), (196, -1), (201, -1), (210, -1)], 0⟩,
  -- 172 matrix[464] lower · Q9ProfileRows.chosen_degree(true, 9) [equality, right ≤ left]
  ⟨[(25, -3), (89, 1), (196, 1), (197, 1), (198, 1), (199, 1)], 0⟩,
  -- 173 matrix[465] upper · Q9ProfileRows.opposite_degree(true, 9) [equality, left ≤ right]
  ⟨[(57, 3), (89, -1), (167, -1), (192, -1), (205, -1), (214, -1)], 0⟩,
  -- 174 matrix[482] lower · Q9ProfileRows.chosen_degree(true, 10) [equality, right ≤ left]
  ⟨[(26, -3), (90, 1), (200, 1), (201, 1), (202, 1), (203, 1)], 0⟩,
  -- 175 matrix[483] upper · Q9ProfileRows.opposite_degree(true, 10) [equality, left ≤ right]
  ⟨[(58, 3), (90, -1), (171, -1), (193, -1), (204, -1), (218, -1)], 0⟩,
  -- 176 matrix[485] upper · Q9ProfileRows.edge_target(true, 10, 0)
  ⟨[(59, -1), (200, 1)], 0⟩,
  -- 177 matrix[500] lower · Q9ProfileRows.chosen_degree(true, 11) [equality, right ≤ left]
  ⟨[(27, -3), (91, 1), (204, 1), (205, 1), (206, 1), (207, 1)], 0⟩,
  -- 178 matrix[501] upper · Q9ProfileRows.opposite_degree(true, 11) [equality, left ≤ right]
  ⟨[(59, 3), (91, -1), (175, -1), (197, -1), (200, -1), (222, -1)], 0⟩,
  -- 179 matrix[502] upper · Q9ProfileRows.edge_source(true, 11, 0)
  ⟨[(27, -1), (204, 1)], 0⟩,
  -- 180 matrix[506] upper · Q9ProfileRows.edge_source(true, 11, 1)
  ⟨[(27, -1), (205, 1)], 0⟩,
  -- 181 matrix[510] upper · Q9ProfileRows.edge_source(true, 11, 2)
  ⟨[(27, -1), (206, 1)], 0⟩,
  -- 182 matrix[514] upper · Q9ProfileRows.edge_source(true, 11, 3)
  ⟨[(27, -1), (207, 1)], 0⟩,
  -- 183 matrix[518] lower · Q9ProfileRows.chosen_degree(true, 12) [equality, right ≤ left]
  ⟨[(28, -3), (92, 1), (208, 1), (209, 1), (210, 1), (211, 1)], 0⟩,
  -- 184 matrix[519] upper · Q9ProfileRows.opposite_degree(true, 12) [equality, left ≤ right]
  ⟨[(60, 3), (92, -1), (179, -1), (194, -1), (212, -1), (217, -1)], 0⟩,
  -- 185 matrix[528] upper · Q9ProfileRows.edge_source(true, 12, 2)
  ⟨[(28, -1), (210, 1)], 0⟩,
  -- 186 matrix[536] lower · Q9ProfileRows.chosen_degree(true, 13) [equality, right ≤ left]
  ⟨[(29, -3), (93, 1), (212, 1), (213, 1), (214, 1), (215, 1)], 0⟩,
  -- 187 matrix[536] upper · Q9ProfileRows.chosen_degree(true, 13) [equality, left ≤ right]
  ⟨[(29, 3), (93, -1), (212, -1), (213, -1), (214, -1), (215, -1)], 0⟩,
  -- 188 matrix[537] lower · Q9ProfileRows.opposite_degree(true, 13) [equality, right ≤ left]
  ⟨[(61, -3), (93, 1), (183, 1), (198, 1), (208, 1), (221, 1)], 0⟩,
  -- 189 matrix[537] upper · Q9ProfileRows.opposite_degree(true, 13) [equality, left ≤ right]
  ⟨[(61, 3), (93, -1), (183, -1), (198, -1), (208, -1), (221, -1)], 0⟩,
  -- 190 matrix[543] upper · Q9ProfileRows.edge_target(true, 13, 1)
  ⟨[(63, -1), (213, 1)], 0⟩,
  -- 191 matrix[547] upper · Q9ProfileRows.edge_target(true, 13, 2)
  ⟨[(57, -1), (214, 1)], 0⟩,
  -- 192 matrix[554] lower · Q9ProfileRows.chosen_degree(true, 14) [equality, right ≤ left]
  ⟨[(30, -3), (94, 1), (216, 1), (217, 1), (218, 1), (219, 1)], 0⟩,
  -- 193 matrix[554] upper · Q9ProfileRows.chosen_degree(true, 14) [equality, left ≤ right]
  ⟨[(30, 3), (94, -1), (216, -1), (217, -1), (218, -1), (219, -1)], 0⟩,
  -- 194 matrix[555] lower · Q9ProfileRows.opposite_degree(true, 14) [equality, right ≤ left]
  ⟨[(62, -3), (94, 1), (187, 1), (202, 1), (209, 1), (220, 1)], 0⟩,
  -- 195 matrix[557] upper · Q9ProfileRows.edge_target(true, 14, 0)
  ⟨[(63, -1), (216, 1)], 0⟩,
  -- 196 matrix[565] upper · Q9ProfileRows.edge_target(true, 14, 2)
  ⟨[(58, -1), (218, 1)], 0⟩,
  -- 197 matrix[572] lower · Q9ProfileRows.chosen_degree(true, 15) [equality, right ≤ left]
  ⟨[(31, -3), (95, 1), (220, 1), (221, 1), (222, 1), (223, 1)], 0⟩,
  -- 198 matrix[573] upper · Q9ProfileRows.opposite_degree(true, 15) [equality, left ≤ right]
  ⟨[(63, 3), (95, -1), (191, -1), (206, -1), (213, -1), (216, -1)], 0⟩,
  -- 199 matrix[583] upper · Q9ProfileRows.edge_target(true, 15, 2)
  ⟨[(59, -1), (222, 1)], 0⟩,
  -- 200 matrix[590] lower · Q9ProfileRows.direction_sum() [equality, right ≤ left]
  ⟨[(224, -1), (225, -1)], -43⟩,
  -- 201 matrix[591] upper · Q9ProfileRows.total_cap(0)
  ⟨[(0, 1), (16, 1), (32, 1), (48, 1)], 17⟩,
  -- 202 matrix[592] upper · Q9ProfileRows.exposed_joint_cap(true, 0)
  ⟨[(0, 2), (16, 2), (32, 1), (48, 1)], 29⟩,
  -- 203 matrix[594] upper · Q9ProfileRows.total_cap(1)
  ⟨[(1, 1), (17, 1), (33, 1), (49, 1)], 17⟩,
  -- 204 matrix[597] upper · Q9ProfileRows.total_cap(2)
  ⟨[(2, 1), (18, 1), (34, 1), (50, 1)], 17⟩,
  -- 205 matrix[601] upper · Q9ProfileRows.mixed_one_hot(3) [equality, left ≤ right]
  ⟨[(226, 1), (227, 1), (228, 1), (229, 1), (230, 1), (231, 1), (232, 1), (233, 1), (234, 1), (235, 1)], 1⟩,
  -- 206 matrix[602] upper · Q9ProfileRows.mixed_chosen(false, 3) [equality, left ≤ right]
  ⟨[(3, 1), (226, -1), (227, -1), (228, -1), (229, -1), (230, -1), (231, -2), (232, -2), (233, -3), (234, -4), (235, -5)], 0⟩,
  -- 207 matrix[603] upper · Q9ProfileRows.mixed_chosen(true, 3) [equality, left ≤ right]
  ⟨[(19, 1), (226, -1), (227, -2), (228, -3), (229, -4), (230, -5), (231, -1), (232, -2), (233, -1), (234, -1), (235, -1)], 0⟩,
  -- 208 matrix[604] upper · Q9ProfileRows.mixed_opposite_cap(3)
  ⟨[(35, 1), (51, 1), (226, -15), (227, -14), (228, -13), (229, -11), (230, -9), (231, -14), (232, -13), (233, -13), (234, -11), (235, -9)], 0⟩,
  -- 209 matrix[606] upper · Q9ProfileRows.mixed_one_hot(4) [equality, left ≤ right]
  ⟨[(236, 1), (237, 1), (238, 1), (239, 1), (240, 1), (241, 1), (242, 1), (243, 1), (244, 1), (245, 1)], 1⟩,
  -- 210 matrix[607] upper · Q9ProfileRows.mixed_chosen(false, 4) [equality, left ≤ right]
  ⟨[(4, 1), (236, -1), (237, -1), (238, -1), (239, -1), (240, -1), (241, -2), (242, -2), (243, -3), (244, -4), (245, -5)], 0⟩,
  -- 211 matrix[608] upper · Q9ProfileRows.mixed_chosen(true, 4) [equality, left ≤ right]
  ⟨[(20, 1), (236, -1), (237, -2), (238, -3), (239, -4), (240, -5), (241, -1), (242, -2), (243, -1), (244, -1), (245, -1)], 0⟩,
  -- 212 matrix[609] upper · Q9ProfileRows.mixed_opposite_cap(4)
  ⟨[(36, 1), (52, 1), (236, -15), (237, -14), (238, -13), (239, -11), (240, -9), (241, -14), (242, -13), (243, -13), (244, -11), (245, -9)], 0⟩,
  -- 213 matrix[610] upper · Q9ProfileRows.total_cap(5)
  ⟨[(5, 1), (21, 1), (37, 1), (53, 1)], 17⟩,
  -- 214 matrix[611] upper · Q9ProfileRows.exposed_joint_cap(true, 5)
  ⟨[(5, 2), (21, 2), (37, 1), (53, 1)], 29⟩,
  -- 215 matrix[613] upper · Q9ProfileRows.total_cap(6)
  ⟨[(6, 1), (22, 1), (38, 1), (54, 1)], 17⟩,
  -- 216 matrix[614] upper · Q9ProfileRows.exposed_joint_cap(true, 6)
  ⟨[(6, 2), (22, 2), (38, 1), (54, 1)], 29⟩,
  -- 217 matrix[617] upper · Q9ProfileRows.mixed_one_hot(7) [equality, left ≤ right]
  ⟨[(246, 1), (247, 1), (248, 1), (249, 1), (250, 1), (251, 1), (252, 1), (253, 1), (254, 1), (255, 1)], 1⟩,
  -- 218 matrix[618] upper · Q9ProfileRows.mixed_chosen(false, 7) [equality, left ≤ right]
  ⟨[(7, 1), (246, -1), (247, -1), (248, -1), (249, -1), (250, -1), (251, -2), (252, -2), (253, -3), (254, -4), (255, -5)], 0⟩,
  -- 219 matrix[619] upper · Q9ProfileRows.mixed_chosen(true, 7) [equality, left ≤ right]
  ⟨[(23, 1), (246, -1), (247, -2), (248, -3), (249, -4), (250, -5), (251, -1), (252, -2), (253, -1), (254, -1), (255, -1)], 0⟩,
  -- 220 matrix[620] upper · Q9ProfileRows.mixed_opposite_cap(7)
  ⟨[(39, 1), (55, 1), (246, -15), (247, -14), (248, -13), (249, -11), (250, -9), (251, -14), (252, -13), (253, -13), (254, -11), (255, -9)], 0⟩,
  -- 221 matrix[622] upper · Q9ProfileRows.mixed_one_hot(8) [equality, left ≤ right]
  ⟨[(256, 1), (257, 1), (258, 1), (259, 1), (260, 1), (261, 1), (262, 1), (263, 1), (264, 1), (265, 1)], 1⟩,
  -- 222 matrix[623] upper · Q9ProfileRows.mixed_chosen(false, 8) [equality, left ≤ right]
  ⟨[(8, 1), (256, -1), (257, -1), (258, -1), (259, -1), (260, -1), (261, -2), (262, -2), (263, -3), (264, -4), (265, -5)], 0⟩,
  -- 223 matrix[624] upper · Q9ProfileRows.mixed_chosen(true, 8) [equality, left ≤ right]
  ⟨[(24, 1), (256, -1), (257, -2), (258, -3), (259, -4), (260, -5), (261, -1), (262, -2), (263, -1), (264, -1), (265, -1)], 0⟩,
  -- 224 matrix[625] upper · Q9ProfileRows.mixed_opposite_cap(8)
  ⟨[(40, 1), (56, 1), (256, -15), (257, -14), (258, -13), (259, -11), (260, -9), (261, -14), (262, -13), (263, -13), (264, -11), (265, -9)], 0⟩,
  -- 225 matrix[627] upper · Q9ProfileRows.mixed_one_hot(9) [equality, left ≤ right]
  ⟨[(266, 1), (267, 1), (268, 1), (269, 1), (270, 1), (271, 1), (272, 1), (273, 1), (274, 1), (275, 1)], 1⟩,
  -- 226 matrix[628] upper · Q9ProfileRows.mixed_chosen(false, 9) [equality, left ≤ right]
  ⟨[(9, 1), (266, -1), (267, -1), (268, -1), (269, -1), (270, -1), (271, -2), (272, -2), (273, -3), (274, -4), (275, -5)], 0⟩,
  -- 227 matrix[629] upper · Q9ProfileRows.mixed_chosen(true, 9) [equality, left ≤ right]
  ⟨[(25, 1), (266, -1), (267, -2), (268, -3), (269, -4), (270, -5), (271, -1), (272, -2), (273, -1), (274, -1), (275, -1)], 0⟩,
  -- 228 matrix[630] upper · Q9ProfileRows.mixed_opposite_cap(9)
  ⟨[(41, 1), (57, 1), (266, -15), (267, -14), (268, -13), (269, -11), (270, -9), (271, -14), (272, -13), (273, -13), (274, -11), (275, -9)], 0⟩,
  -- 229 matrix[632] upper · Q9ProfileRows.mixed_one_hot(10) [equality, left ≤ right]
  ⟨[(276, 1), (277, 1), (278, 1), (279, 1), (280, 1), (281, 1), (282, 1), (283, 1), (284, 1), (285, 1)], 1⟩,
  -- 230 matrix[633] upper · Q9ProfileRows.mixed_chosen(false, 10) [equality, left ≤ right]
  ⟨[(10, 1), (276, -1), (277, -1), (278, -1), (279, -1), (280, -1), (281, -2), (282, -2), (283, -3), (284, -4), (285, -5)], 0⟩,
  -- 231 matrix[634] upper · Q9ProfileRows.mixed_chosen(true, 10) [equality, left ≤ right]
  ⟨[(26, 1), (276, -1), (277, -2), (278, -3), (279, -4), (280, -5), (281, -1), (282, -2), (283, -1), (284, -1), (285, -1)], 0⟩,
  -- 232 matrix[635] upper · Q9ProfileRows.mixed_opposite_cap(10)
  ⟨[(42, 1), (58, 1), (276, -15), (277, -14), (278, -13), (279, -11), (280, -9), (281, -14), (282, -13), (283, -13), (284, -11), (285, -9)], 0⟩,
  -- 233 matrix[636] upper · Q9ProfileRows.total_cap(11)
  ⟨[(11, 1), (27, 1), (43, 1), (59, 1)], 17⟩,
  -- 234 matrix[637] upper · Q9ProfileRows.exposed_joint_cap(false, 11)
  ⟨[(11, 2), (27, 2), (43, 1), (59, 1)], 29⟩,
  -- 235 matrix[640] upper · Q9ProfileRows.mixed_one_hot(12) [equality, left ≤ right]
  ⟨[(286, 1), (287, 1), (288, 1), (289, 1), (290, 1), (291, 1), (292, 1), (293, 1), (294, 1), (295, 1)], 1⟩,
  -- 236 matrix[641] upper · Q9ProfileRows.mixed_chosen(false, 12) [equality, left ≤ right]
  ⟨[(12, 1), (286, -1), (287, -1), (288, -1), (289, -1), (290, -1), (291, -2), (292, -2), (293, -3), (294, -4), (295, -5)], 0⟩,
  -- 237 matrix[642] upper · Q9ProfileRows.mixed_chosen(true, 12) [equality, left ≤ right]
  ⟨[(28, 1), (286, -1), (287, -2), (288, -3), (289, -4), (290, -5), (291, -1), (292, -2), (293, -1), (294, -1), (295, -1)], 0⟩,
  -- 238 matrix[643] upper · Q9ProfileRows.mixed_opposite_cap(12)
  ⟨[(44, 1), (60, 1), (286, -15), (287, -14), (288, -13), (289, -11), (290, -9), (291, -14), (292, -13), (293, -13), (294, -11), (295, -9)], 0⟩,
  -- 239 matrix[644] upper · Q9ProfileRows.total_cap(13)
  ⟨[(13, 1), (29, 1), (45, 1), (61, 1)], 17⟩,
  -- 240 matrix[647] upper · Q9ProfileRows.total_cap(14)
  ⟨[(14, 1), (30, 1), (46, 1), (62, 1)], 17⟩,
  -- 241 matrix[651] upper · Q9ProfileRows.mixed_one_hot(15) [equality, left ≤ right]
  ⟨[(296, 1), (297, 1), (298, 1), (299, 1), (300, 1), (301, 1), (302, 1), (303, 1), (304, 1), (305, 1)], 1⟩,
  -- 242 matrix[652] upper · Q9ProfileRows.mixed_chosen(false, 15) [equality, left ≤ right]
  ⟨[(15, 1), (296, -1), (297, -1), (298, -1), (299, -1), (300, -1), (301, -2), (302, -2), (303, -3), (304, -4), (305, -5)], 0⟩,
  -- 243 matrix[653] upper · Q9ProfileRows.mixed_chosen(true, 15) [equality, left ≤ right]
  ⟨[(31, 1), (296, -1), (297, -2), (298, -3), (299, -4), (300, -5), (301, -1), (302, -2), (303, -1), (304, -1), (305, -1)], 0⟩,
  -- 244 matrix[654] upper · Q9ProfileRows.mixed_opposite_cap(15)
  ⟨[(47, 1), (63, 1), (296, -15), (297, -14), (298, -13), (299, -11), (300, -9), (301, -14), (302, -13), (303, -13), (304, -11), (305, -9)], 0⟩,
  -- 245 matrix[658] upper · Q9ProfileRows.exposure_link(false, 11, 2)
  ⟨[(300, 1), (306, -1)], 0⟩,
  -- 246 matrix[659] upper · Q9ProfileRows.exposure_cap(false, 11)
  ⟨[(11, 1), (306, 6)], 14⟩,
  -- 247 matrix[660] upper · Q9ProfileRows.exposure_link(true, 0, 3)
  ⟨[(265, 1), (307, -1)], 0⟩,
  -- 248 matrix[662] upper · Q9ProfileRows.exposure_cap(true, 0)
  ⟨[(16, 1), (307, 6)], 14⟩,
  -- 249 matrix[663] upper · Q9ProfileRows.exposure_link(true, 1, 3)
  ⟨[(275, 1), (308, -1)], 0⟩,
  -- 250 matrix[664] upper · Q9ProfileRows.exposure_link(true, 1, 1)
  ⟨[(235, 1), (308, -1)], 0⟩,
  -- 251 matrix[665] upper · Q9ProfileRows.exposure_cap(true, 1)
  ⟨[(17, 1), (308, 6)], 14⟩,
  -- 252 matrix[666] upper · Q9ProfileRows.exposure_link(true, 2, 3)
  ⟨[(285, 1), (309, -1)], 0⟩,
  -- 253 matrix[667] upper · Q9ProfileRows.exposure_link(true, 2, 0)
  ⟨[(235, 1), (309, -1)], 0⟩,
  -- 254 matrix[668] upper · Q9ProfileRows.exposure_cap(true, 2)
  ⟨[(18, 1), (309, 6)], 14⟩,
  -- 255 matrix[669] upper · Q9ProfileRows.exposure_link(true, 5, 0)
  ⟨[(245, 1), (310, -1)], 0⟩,
  -- 256 matrix[670] upper · Q9ProfileRows.exposure_link(true, 5, 1)
  ⟨[(255, 1), (310, -1)], 0⟩,
  -- 257 matrix[671] upper · Q9ProfileRows.exposure_cap(true, 5)
  ⟨[(21, 1), (310, 6)], 14⟩,
  -- 258 matrix[673] upper · Q9ProfileRows.exposure_link(true, 6, 0)
  ⟨[(255, 1), (311, -1)], 0⟩,
  -- 259 matrix[674] upper · Q9ProfileRows.exposure_cap(true, 6)
  ⟨[(22, 1), (311, 6)], 14⟩,
  -- 260 matrix[675] upper · Q9ProfileRows.exposure_link(true, 13, 2)
  ⟨[(275, 1), (312, -1)], 0⟩,
  -- 261 matrix[676] upper · Q9ProfileRows.exposure_link(true, 13, 0)
  ⟨[(295, 1), (312, -1)], 0⟩,
  -- 262 matrix[678] upper · Q9ProfileRows.exposure_cap(true, 13)
  ⟨[(29, 1), (312, 6)], 14⟩,
  -- 263 matrix[679] upper · Q9ProfileRows.exposure_link(true, 14, 2)
  ⟨[(285, 1), (313, -1)], 0⟩,
  -- 264 matrix[680] upper · Q9ProfileRows.exposure_link(true, 14, 1)
  ⟨[(295, 1), (313, -1)], 0⟩,
  -- 265 matrix[681] upper · Q9ProfileRows.exposure_link(true, 14, 0)
  ⟨[(305, 1), (313, -1)], 0⟩,
  -- 266 matrix[682] upper · Q9ProfileRows.exposure_cap(true, 14)
  ⟨[(30, 1), (313, 6)], 14⟩,
  -- 267 matrix[692] upper · Q9ProfileRows.midpoint_caps.2(11, 1, 3, 3, 1)
  ⟨[(1, 2), (3, 2), (11, 2), (17, 2), (19, 2), (27, 2), (33, 1), (35, 1), (43, 1), (49, 1), (51, 1), (59, 1)], 76⟩,
  -- 268 matrix[693] upper · Q9ProfileRows.midpoint_caps.2(11, 2, 10, 0, 3)
  ⟨[(2, 2), (10, 2), (11, 2), (18, 2), (26, 2), (27, 2), (34, 1), (42, 1), (43, 1), (50, 1), (58, 1), (59, 1)], 76⟩,
  -- 269 matrix[695] upper · Q9ProfileRows.midpoint_caps.2(11, 13, 9, 1, 2)
  ⟨[(9, 2), (11, 2), (13, 2), (25, 2), (27, 2), (29, 2), (41, 1), (43, 1), (45, 1), (57, 1), (59, 1), (61, 1)], 76⟩,
  -- 270 matrix[696] upper · Q9ProfileRows.midpoint_caps.2(11, 13, 15, 2, 1)
  ⟨[(11, 2), (13, 2), (15, 2), (27, 2), (29, 2), (31, 2), (43, 1), (45, 1), (47, 1), (59, 1), (61, 1), (63, 1)], 76⟩,
  -- 271 matrix[698] upper · Q9ProfileRows.midpoint_caps.2(11, 14, 15, 2, 0)
  ⟨[(11, 2), (14, 2), (15, 2), (27, 2), (30, 2), (31, 2), (43, 1), (46, 1), (47, 1), (59, 1), (62, 1), (63, 1)], 76⟩,
  -- 272 matrix[833] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 11, 0)
  ⟨[(11, 1), (58, 1)], 16⟩,
  -- 273 matrix[836] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 11, 1)
  ⟨[(11, 1), (57, 1)], 16⟩,
  -- 274 matrix[839] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 11, 2)
  ⟨[(11, 1), (63, 1)], 16⟩,
  -- 275 matrix[842] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 11, 3)
  ⟨[(11, 1), (51, 1)], 16⟩,
  -- 276 matrix[892] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 3)
  ⟨[(51, 1), (226, -9), (227, -9), (228, -9), (229, -9), (230, -9), (231, -8), (232, -8), (233, -7), (234, -3), (235, -3)], 0⟩,
  -- 277 matrix[895] upper · Q9ProfileRows.mixed_free_selector(false, 4)
  ⟨[(4, -3), (68, 1), (245, 3)], 0⟩,
  -- 278 matrix[896] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 4)
  ⟨[(52, 1), (236, -9), (237, -9), (238, -9), (239, -9), (240, -9), (241, -8), (242, -8), (243, -7), (244, -3), (245, -3)], 0⟩,
  -- 279 matrix[900] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 7)
  ⟨[(55, 1), (246, -9), (247, -9), (248, -9), (249, -9), (250, -9), (251, -8), (252, -8), (253, -7), (254, -3), (255, -3)], 0⟩,
  -- 280 matrix[904] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 8)
  ⟨[(56, 1), (256, -9), (257, -9), (258, -9), (259, -9), (260, -9), (261, -8), (262, -8), (263, -7), (264, -3), (265, -3)], 0⟩,
  -- 281 matrix[906] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 8)
  ⟨[(40, 2), (72, -1), (265, 32)], 32⟩,
  -- 282 matrix[908] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 9)
  ⟨[(57, 1), (266, -9), (267, -9), (268, -9), (269, -9), (270, -9), (271, -8), (272, -8), (273, -7), (274, -3), (275, -3)], 0⟩,
  -- 283 matrix[910] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 9)
  ⟨[(41, 2), (73, -1), (275, 32)], 32⟩,
  -- 284 matrix[912] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 10)
  ⟨[(58, 1), (276, -9), (277, -9), (278, -9), (279, -9), (280, -9), (281, -8), (282, -8), (283, -7), (284, -3), (285, -3)], 0⟩,
  -- 285 matrix[916] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 12)
  ⟨[(60, 1), (286, -9), (287, -9), (288, -9), (289, -9), (290, -9), (291, -8), (292, -8), (293, -7), (294, -3), (295, -3)], 0⟩,
  -- 286 matrix[917] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and free_upper/eval_nonneg(false, 12)
  ⟨[(44, -2), (76, 1), (295, 48)], 48⟩,
  -- 287 matrix[920] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 15)
  ⟨[(63, 1), (296, -9), (297, -9), (298, -9), (299, -9), (300, -9), (301, -8), (302, -8), (303, -7), (304, -3), (305, -3)], 0⟩,
  -- 288 matrix[924] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.2(false, 11, 0)
  ⟨[(11, 2), (43, 1), (59, 2)], 29⟩,
  -- 289 matrix[925] upper · Q9ProfileRows.edge_overlap(true, 0, 0)
  ⟨[(16, 1), (49, 1), (160, -1)], 16⟩,
  -- 290 matrix[928] upper · Q9ProfileRows.edge_overlap(true, 0, 1)
  ⟨[(16, 1), (50, 1), (161, -1)], 16⟩,
  -- 291 matrix[936] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 0, 3)
  ⟨[(16, 1), (40, 1)], 16⟩,
  -- 292 matrix[990] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 5, 1)
  ⟨[(21, 1), (39, 1)], 16⟩,
  -- 293 matrix[991] upper · Q9ProfileRows.edge_overlap(true, 5, 2)
  ⟨[(21, 1), (49, 1), (182, -1)], 16⟩,
  -- 294 matrix[999] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 6, 0)
  ⟨[(22, 1), (39, 1)], 16⟩,
  -- 295 matrix[1003] upper · Q9ProfileRows.edge_overlap(true, 6, 2)
  ⟨[(22, 1), (50, 1), (186, -1)], 16⟩,
  -- 296 matrix[1090] upper · Q9ProfileRows.edge_overlap(true, 13, 3)
  ⟨[(29, 1), (53, 1), (215, -1)], 16⟩,
  -- 297 matrix[1095] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 14, 0)
  ⟨[(30, 1), (47, 1)], 16⟩,
  -- 298 matrix[1102] upper · Q9ProfileRows.edge_overlap(true, 14, 3)
  ⟨[(30, 1), (54, 1), (219, -1)], 16⟩,
  -- 299 matrix[1117] upper · Q9ProfileRows.mixed_free_selector(true, 3)
  ⟨[(19, -3), (83, 1), (230, 3)], 0⟩,
  -- 300 matrix[1121] upper · Q9ProfileRows.mixed_free_selector(true, 4)
  ⟨[(20, -3), (84, 1), (240, 3)], 0⟩,
  -- 301 matrix[1124] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 4)
  ⟨[(52, 2), (84, -1), (240, 32)], 32⟩,
  -- 302 matrix[1125] upper · Q9ProfileRows.mixed_free_selector(true, 7)
  ⟨[(23, -3), (87, 1), (250, 3)], 0⟩,
  -- 303 matrix[1128] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 7)
  ⟨[(55, 2), (87, -1), (250, 32)], 32⟩,
  -- 304 matrix[1129] upper · Q9ProfileRows.mixed_free_selector(true, 8)
  ⟨[(24, -3), (88, 1), (260, 3)], 0⟩,
  -- 305 matrix[1133] upper · Q9ProfileRows.mixed_free_selector(true, 9)
  ⟨[(25, -3), (89, 1), (270, 3)], 0⟩,
  -- 306 matrix[1137] upper · Q9ProfileRows.mixed_free_selector(true, 10)
  ⟨[(26, -3), (90, 1), (280, 3)], 0⟩,
  -- 307 matrix[1141] upper · Q9ProfileRows.mixed_free_selector(true, 12)
  ⟨[(28, -3), (92, 1), (290, 3)], 0⟩,
  -- 308 matrix[1144] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 12)
  ⟨[(60, 2), (92, -1), (290, 32)], 32⟩,
  -- 309 matrix[1145] upper · Q9ProfileRows.mixed_free_selector(true, 15)
  ⟨[(31, -3), (95, 1), (300, 3)], 0⟩,
  -- 310 root lower column 12 · Q9ProfileRows.chosen_lower_mixed for .chosen false 12
  ⟨[(12, -1)], -1⟩,
  -- 311 root lower column 19 · Q9ProfileRows.chosen_lower_mixed for .chosen true 3
  ⟨[(19, -1)], -1⟩,
  -- 312 root lower column 25 · Q9ProfileRows.chosen_lower_mixed for .chosen true 9
  ⟨[(25, -1)], -1⟩,
  -- 313 root lower column 26 · Q9ProfileRows.chosen_lower_mixed for .chosen true 10
  ⟨[(26, -1)], -1⟩,
  -- 314 root lower column 27 · Q9ProfileRows.eval_nonneg for .chosen true 11
  ⟨[(27, -1)], 0⟩,
  -- 315 root lower column 31 · Q9ProfileRows.chosen_lower_mixed for .chosen true 15
  ⟨[(31, -1)], -1⟩,
  -- 316 root lower column 32 · Q9ProfileRows.eval_nonneg for .opposite false 0
  ⟨[(32, -1)], 0⟩,
  -- 317 root lower column 33 · Q9ProfileRows.eval_nonneg for .opposite false 1
  ⟨[(33, -1)], 0⟩,
  -- 318 root lower column 34 · Q9ProfileRows.eval_nonneg for .opposite false 2
  ⟨[(34, -1)], 0⟩,
  -- 319 root lower column 37 · Q9ProfileRows.eval_nonneg for .opposite false 5
  ⟨[(37, -1)], 0⟩,
  -- 320 root lower column 38 · Q9ProfileRows.eval_nonneg for .opposite false 6
  ⟨[(38, -1)], 0⟩,
  -- 321 root lower column 45 · Q9ProfileRows.eval_nonneg for .opposite false 13
  ⟨[(45, -1)], 0⟩,
  -- 322 root lower column 46 · Q9ProfileRows.eval_nonneg for .opposite false 14
  ⟨[(46, -1)], 0⟩,
  -- 323 root lower column 59 · Q9ProfileRows.eval_nonneg for .opposite true 11
  ⟨[(59, -1)], 0⟩,
  -- 324 root lower column 64 · Q9ProfileRows.eval_nonneg for .free false 0
  ⟨[(64, -1)], 0⟩,
  -- 325 root lower column 65 · Q9ProfileRows.eval_nonneg for .free false 1
  ⟨[(65, -1)], 0⟩,
  -- 326 root lower column 66 · Q9ProfileRows.eval_nonneg for .free false 2
  ⟨[(66, -1)], 0⟩,
  -- 327 root lower column 69 · Q9ProfileRows.eval_nonneg for .free false 5
  ⟨[(69, -1)], 0⟩,
  -- 328 root lower column 70 · Q9ProfileRows.eval_nonneg for .free false 6
  ⟨[(70, -1)], 0⟩,
  -- 329 root lower column 77 · Q9ProfileRows.eval_nonneg for .free false 13
  ⟨[(77, -1)], 0⟩,
  -- 330 root lower column 78 · Q9ProfileRows.eval_nonneg for .free false 14
  ⟨[(78, -1)], 0⟩,
  -- 331 root lower column 99 · Q9ProfileRows.eval_nonneg for .edge false 0 3
  ⟨[(99, -1)], 0⟩,
  -- 332 root lower column 103 · Q9ProfileRows.eval_nonneg for .edge false 1 3
  ⟨[(103, -1)], 0⟩,
  -- 333 root lower column 107 · Q9ProfileRows.eval_nonneg for .edge false 2 3
  ⟨[(107, -1)], 0⟩,
  -- 334 root lower column 108 · Q9ProfileRows.eval_nonneg for .edge false 3 0
  ⟨[(108, -1)], 0⟩,
  -- 335 root lower column 109 · Q9ProfileRows.eval_nonneg for .edge false 3 1
  ⟨[(109, -1)], 0⟩,
  -- 336 root lower column 111 · Q9ProfileRows.eval_nonneg for .edge false 3 3
  ⟨[(111, -1)], 0⟩,
  -- 337 root lower column 112 · Q9ProfileRows.eval_nonneg for .edge false 4 0
  ⟨[(112, -1)], 0⟩,
  -- 338 root lower column 113 · Q9ProfileRows.eval_nonneg for .edge false 4 1
  ⟨[(113, -1)], 0⟩,
  -- 339 root lower column 114 · Q9ProfileRows.eval_nonneg for .edge false 4 2
  ⟨[(114, -1)], 0⟩,
  -- 340 root lower column 124 · Q9ProfileRows.eval_nonneg for .edge false 7 0
  ⟨[(124, -1)], 0⟩,
  -- 341 root lower column 125 · Q9ProfileRows.eval_nonneg for .edge false 7 1
  ⟨[(125, -1)], 0⟩,
  -- 342 root lower column 127 · Q9ProfileRows.eval_nonneg for .edge false 7 3
  ⟨[(127, -1)], 0⟩,
  -- 343 root lower column 130 · Q9ProfileRows.eval_nonneg for .edge false 8 2
  ⟨[(130, -1)], 0⟩,
  -- 344 root lower column 131 · Q9ProfileRows.eval_nonneg for .edge false 8 3
  ⟨[(131, -1)], 0⟩,
  -- 345 root lower column 133 · Q9ProfileRows.eval_nonneg for .edge false 9 1
  ⟨[(133, -1)], 0⟩,
  -- 346 root lower column 134 · Q9ProfileRows.eval_nonneg for .edge false 9 2
  ⟨[(134, -1)], 0⟩,
  -- 347 root lower column 135 · Q9ProfileRows.eval_nonneg for .edge false 9 3
  ⟨[(135, -1)], 0⟩,
  -- 348 root lower column 136 · Q9ProfileRows.eval_nonneg for .edge false 10 0
  ⟨[(136, -1)], 0⟩,
  -- 349 root lower column 138 · Q9ProfileRows.eval_nonneg for .edge false 10 2
  ⟨[(138, -1)], 0⟩,
  -- 350 root lower column 139 · Q9ProfileRows.eval_nonneg for .edge false 10 3
  ⟨[(139, -1)], 0⟩,
  -- 351 root lower column 144 · Q9ProfileRows.eval_nonneg for .edge false 12 0
  ⟨[(144, -1)], 0⟩,
  -- 352 root lower column 145 · Q9ProfileRows.eval_nonneg for .edge false 12 1
  ⟨[(145, -1)], 0⟩,
  -- 353 root lower column 146 · Q9ProfileRows.eval_nonneg for .edge false 12 2
  ⟨[(146, -1)], 0⟩,
  -- 354 root lower column 150 · Q9ProfileRows.eval_nonneg for .edge false 13 2
  ⟨[(150, -1)], 0⟩,
  -- 355 root lower column 151 · Q9ProfileRows.eval_nonneg for .edge false 13 3
  ⟨[(151, -1)], 0⟩,
  -- 356 root lower column 154 · Q9ProfileRows.eval_nonneg for .edge false 14 2
  ⟨[(154, -1)], 0⟩,
  -- 357 root lower column 155 · Q9ProfileRows.eval_nonneg for .edge false 14 3
  ⟨[(155, -1)], 0⟩,
  -- 358 root lower column 156 · Q9ProfileRows.eval_nonneg for .edge false 15 0
  ⟨[(156, -1)], 0⟩,
  -- 359 root lower column 157 · Q9ProfileRows.eval_nonneg for .edge false 15 1
  ⟨[(157, -1)], 0⟩,
  -- 360 root lower column 158 · Q9ProfileRows.eval_nonneg for .edge false 15 2
  ⟨[(158, -1)], 0⟩,
  -- 361 root lower column 160 · Q9ProfileRows.eval_nonneg for .edge true 0 0
  ⟨[(160, -1)], 0⟩,
  -- 362 root lower column 161 · Q9ProfileRows.eval_nonneg for .edge true 0 1
  ⟨[(161, -1)], 0⟩,
  -- 363 root lower column 172 · Q9ProfileRows.eval_nonneg for .edge true 3 0
  ⟨[(172, -1)], 0⟩,
  -- 364 root lower column 173 · Q9ProfileRows.eval_nonneg for .edge true 3 1
  ⟨[(173, -1)], 0⟩,
  -- 365 root lower column 174 · Q9ProfileRows.eval_nonneg for .edge true 3 2
  ⟨[(174, -1)], 0⟩,
  -- 366 root lower column 175 · Q9ProfileRows.eval_nonneg for .edge true 3 3
  ⟨[(175, -1)], 0⟩,
  -- 367 root lower column 176 · Q9ProfileRows.eval_nonneg for .edge true 4 0
  ⟨[(176, -1)], 0⟩,
  -- 368 root lower column 177 · Q9ProfileRows.eval_nonneg for .edge true 4 1
  ⟨[(177, -1)], 0⟩,
  -- 369 root lower column 178 · Q9ProfileRows.eval_nonneg for .edge true 4 2
  ⟨[(178, -1)], 0⟩,
  -- 370 root lower column 188 · Q9ProfileRows.eval_nonneg for .edge true 7 0
  ⟨[(188, -1)], 0⟩,
  -- 371 root lower column 189 · Q9ProfileRows.eval_nonneg for .edge true 7 1
  ⟨[(189, -1)], 0⟩,
  -- 372 root lower column 190 · Q9ProfileRows.eval_nonneg for .edge true 7 2
  ⟨[(190, -1)], 0⟩,
  -- 373 root lower column 191 · Q9ProfileRows.eval_nonneg for .edge true 7 3
  ⟨[(191, -1)], 0⟩,
  -- 374 root lower column 192 · Q9ProfileRows.eval_nonneg for .edge true 8 0
  ⟨[(192, -1)], 0⟩,
  -- 375 root lower column 193 · Q9ProfileRows.eval_nonneg for .edge true 8 1
  ⟨[(193, -1)], 0⟩,
  -- 376 root lower column 194 · Q9ProfileRows.eval_nonneg for .edge true 8 2
  ⟨[(194, -1)], 0⟩,
  -- 377 root lower column 195 · Q9ProfileRows.eval_nonneg for .edge true 8 3
  ⟨[(195, -1)], 0⟩,
  -- 378 root lower column 197 · Q9ProfileRows.eval_nonneg for .edge true 9 1
  ⟨[(197, -1)], 0⟩,
  -- 379 root lower column 198 · Q9ProfileRows.eval_nonneg for .edge true 9 2
  ⟨[(198, -1)], 0⟩,
  -- 380 root lower column 199 · Q9ProfileRows.eval_nonneg for .edge true 9 3
  ⟨[(199, -1)], 0⟩,
  -- 381 root lower column 200 · Q9ProfileRows.eval_nonneg for .edge true 10 0
  ⟨[(200, -1)], 0⟩,
  -- 382 root lower column 202 · Q9ProfileRows.eval_nonneg for .edge true 10 2
  ⟨[(202, -1)], 0⟩,
  -- 383 root lower column 203 · Q9ProfileRows.eval_nonneg for .edge true 10 3
  ⟨[(203, -1)], 0⟩,
  -- 384 root lower column 204 · Q9ProfileRows.eval_nonneg for .edge true 11 0
  ⟨[(204, -1)], 0⟩,
  -- 385 root lower column 205 · Q9ProfileRows.eval_nonneg for .edge true 11 1
  ⟨[(205, -1)], 0⟩,
  -- 386 root lower column 206 · Q9ProfileRows.eval_nonneg for .edge true 11 2
  ⟨[(206, -1)], 0⟩,
  -- 387 root lower column 207 · Q9ProfileRows.eval_nonneg for .edge true 11 3
  ⟨[(207, -1)], 0⟩,
  -- 388 root lower column 208 · Q9ProfileRows.eval_nonneg for .edge true 12 0
  ⟨[(208, -1)], 0⟩,
  -- 389 root lower column 209 · Q9ProfileRows.eval_nonneg for .edge true 12 1
  ⟨[(209, -1)], 0⟩,
  -- 390 root lower column 211 · Q9ProfileRows.eval_nonneg for .edge true 12 3
  ⟨[(211, -1)], 0⟩,
  -- 391 root lower column 215 · Q9ProfileRows.eval_nonneg for .edge true 13 3
  ⟨[(215, -1)], 0⟩,
  -- 392 root lower column 219 · Q9ProfileRows.eval_nonneg for .edge true 14 3
  ⟨[(219, -1)], 0⟩,
  -- 393 root lower column 220 · Q9ProfileRows.eval_nonneg for .edge true 15 0
  ⟨[(220, -1)], 0⟩,
  -- 394 root lower column 221 · Q9ProfileRows.eval_nonneg for .edge true 15 1
  ⟨[(221, -1)], 0⟩,
  -- 395 root lower column 222 · Q9ProfileRows.eval_nonneg for .edge true 15 2
  ⟨[(222, -1)], 0⟩,
  -- 396 root lower column 223 · Q9ProfileRows.eval_nonneg for .edge true 15 3
  ⟨[(223, -1)], 0⟩,
  -- 397 root lower column 224 · Q9ProfileRows.direction_lower for .direction false
  ⟨[(224, -1)], -11⟩,
  -- 398 root lower column 226 · Q9ProfileRows.eval_nonneg for .mix 3 1 1
  ⟨[(226, -1)], 0⟩,
  -- 399 root lower column 227 · Q9ProfileRows.eval_nonneg for .mix 3 1 2
  ⟨[(227, -1)], 0⟩,
  -- 400 root lower column 228 · Q9ProfileRows.eval_nonneg for .mix 3 1 3
  ⟨[(228, -1)], 0⟩,
  -- 401 root lower column 229 · Q9ProfileRows.eval_nonneg for .mix 3 1 4
  ⟨[(229, -1)], 0⟩,
  -- 402 root lower column 231 · Q9ProfileRows.eval_nonneg for .mix 3 2 1
  ⟨[(231, -1)], 0⟩,
  -- 403 root lower column 232 · Q9ProfileRows.eval_nonneg for .mix 3 2 2
  ⟨[(232, -1)], 0⟩,
  -- 404 root lower column 234 · Q9ProfileRows.eval_nonneg for .mix 3 4 1
  ⟨[(234, -1)], 0⟩,
  -- 405 root lower column 236 · Q9ProfileRows.eval_nonneg for .mix 4 1 1
  ⟨[(236, -1)], 0⟩,
  -- 406 root lower column 237 · Q9ProfileRows.eval_nonneg for .mix 4 1 2
  ⟨[(237, -1)], 0⟩,
  -- 407 root lower column 238 · Q9ProfileRows.eval_nonneg for .mix 4 1 3
  ⟨[(238, -1)], 0⟩,
  -- 408 root lower column 239 · Q9ProfileRows.eval_nonneg for .mix 4 1 4
  ⟨[(239, -1)], 0⟩,
  -- 409 root lower column 241 · Q9ProfileRows.eval_nonneg for .mix 4 2 1
  ⟨[(241, -1)], 0⟩,
  -- 410 root lower column 242 · Q9ProfileRows.eval_nonneg for .mix 4 2 2
  ⟨[(242, -1)], 0⟩,
  -- 411 root lower column 243 · Q9ProfileRows.eval_nonneg for .mix 4 3 1
  ⟨[(243, -1)], 0⟩,
  -- 412 root lower column 244 · Q9ProfileRows.eval_nonneg for .mix 4 4 1
  ⟨[(244, -1)], 0⟩,
  -- 413 root lower column 246 · Q9ProfileRows.eval_nonneg for .mix 7 1 1
  ⟨[(246, -1)], 0⟩,
  -- 414 root lower column 247 · Q9ProfileRows.eval_nonneg for .mix 7 1 2
  ⟨[(247, -1)], 0⟩,
  -- 415 root lower column 248 · Q9ProfileRows.eval_nonneg for .mix 7 1 3
  ⟨[(248, -1)], 0⟩,
  -- 416 root lower column 249 · Q9ProfileRows.eval_nonneg for .mix 7 1 4
  ⟨[(249, -1)], 0⟩,
  -- 417 root lower column 251 · Q9ProfileRows.eval_nonneg for .mix 7 2 1
  ⟨[(251, -1)], 0⟩,
  -- 418 root lower column 252 · Q9ProfileRows.eval_nonneg for .mix 7 2 2
  ⟨[(252, -1)], 0⟩,
  -- 419 root lower column 253 · Q9ProfileRows.eval_nonneg for .mix 7 3 1
  ⟨[(253, -1)], 0⟩,
  -- 420 root lower column 254 · Q9ProfileRows.eval_nonneg for .mix 7 4 1
  ⟨[(254, -1)], 0⟩,
  -- 421 root lower column 255 · Q9ProfileRows.eval_nonneg for .mix 7 5 1
  ⟨[(255, -1)], 0⟩,
  -- 422 root lower column 256 · Q9ProfileRows.eval_nonneg for .mix 8 1 1
  ⟨[(256, -1)], 0⟩,
  -- 423 root lower column 257 · Q9ProfileRows.eval_nonneg for .mix 8 1 2
  ⟨[(257, -1)], 0⟩,
  -- 424 root lower column 258 · Q9ProfileRows.eval_nonneg for .mix 8 1 3
  ⟨[(258, -1)], 0⟩,
  -- 425 root lower column 259 · Q9ProfileRows.eval_nonneg for .mix 8 1 4
  ⟨[(259, -1)], 0⟩,
  -- 426 root lower column 261 · Q9ProfileRows.eval_nonneg for .mix 8 2 1
  ⟨[(261, -1)], 0⟩,
  -- 427 root lower column 262 · Q9ProfileRows.eval_nonneg for .mix 8 2 2
  ⟨[(262, -1)], 0⟩,
  -- 428 root lower column 263 · Q9ProfileRows.eval_nonneg for .mix 8 3 1
  ⟨[(263, -1)], 0⟩,
  -- 429 root lower column 264 · Q9ProfileRows.eval_nonneg for .mix 8 4 1
  ⟨[(264, -1)], 0⟩,
  -- 430 root lower column 266 · Q9ProfileRows.eval_nonneg for .mix 9 1 1
  ⟨[(266, -1)], 0⟩,
  -- 431 root lower column 267 · Q9ProfileRows.eval_nonneg for .mix 9 1 2
  ⟨[(267, -1)], 0⟩,
  -- 432 root lower column 268 · Q9ProfileRows.eval_nonneg for .mix 9 1 3
  ⟨[(268, -1)], 0⟩,
  -- 433 root lower column 269 · Q9ProfileRows.eval_nonneg for .mix 9 1 4
  ⟨[(269, -1)], 0⟩,
  -- 434 root lower column 270 · Q9ProfileRows.eval_nonneg for .mix 9 1 5
  ⟨[(270, -1)], 0⟩,
  -- 435 root lower column 271 · Q9ProfileRows.eval_nonneg for .mix 9 2 1
  ⟨[(271, -1)], 0⟩,
  -- 436 root lower column 272 · Q9ProfileRows.eval_nonneg for .mix 9 2 2
  ⟨[(272, -1)], 0⟩,
  -- 437 root lower column 273 · Q9ProfileRows.eval_nonneg for .mix 9 3 1
  ⟨[(273, -1)], 0⟩,
  -- 438 root lower column 274 · Q9ProfileRows.eval_nonneg for .mix 9 4 1
  ⟨[(274, -1)], 0⟩,
  -- 439 root lower column 276 · Q9ProfileRows.eval_nonneg for .mix 10 1 1
  ⟨[(276, -1)], 0⟩,
  -- 440 root lower column 277 · Q9ProfileRows.eval_nonneg for .mix 10 1 2
  ⟨[(277, -1)], 0⟩,
  -- 441 root lower column 278 · Q9ProfileRows.eval_nonneg for .mix 10 1 3
  ⟨[(278, -1)], 0⟩,
  -- 442 root lower column 279 · Q9ProfileRows.eval_nonneg for .mix 10 1 4
  ⟨[(279, -1)], 0⟩,
  -- 443 root lower column 280 · Q9ProfileRows.eval_nonneg for .mix 10 1 5
  ⟨[(280, -1)], 0⟩,
  -- 444 root lower column 281 · Q9ProfileRows.eval_nonneg for .mix 10 2 1
  ⟨[(281, -1)], 0⟩,
  -- 445 root lower column 282 · Q9ProfileRows.eval_nonneg for .mix 10 2 2
  ⟨[(282, -1)], 0⟩,
  -- 446 root lower column 283 · Q9ProfileRows.eval_nonneg for .mix 10 3 1
  ⟨[(283, -1)], 0⟩,
  -- 447 root lower column 284 · Q9ProfileRows.eval_nonneg for .mix 10 4 1
  ⟨[(284, -1)], 0⟩,
  -- 448 root lower column 286 · Q9ProfileRows.eval_nonneg for .mix 12 1 1
  ⟨[(286, -1)], 0⟩,
  -- 449 root lower column 287 · Q9ProfileRows.eval_nonneg for .mix 12 1 2
  ⟨[(287, -1)], 0⟩,
  -- 450 root lower column 288 · Q9ProfileRows.eval_nonneg for .mix 12 1 3
  ⟨[(288, -1)], 0⟩,
  -- 451 root lower column 289 · Q9ProfileRows.eval_nonneg for .mix 12 1 4
  ⟨[(289, -1)], 0⟩,
  -- 452 root lower column 291 · Q9ProfileRows.eval_nonneg for .mix 12 2 1
  ⟨[(291, -1)], 0⟩,
  -- 453 root lower column 292 · Q9ProfileRows.eval_nonneg for .mix 12 2 2
  ⟨[(292, -1)], 0⟩,
  -- 454 root lower column 293 · Q9ProfileRows.eval_nonneg for .mix 12 3 1
  ⟨[(293, -1)], 0⟩,
  -- 455 root lower column 294 · Q9ProfileRows.eval_nonneg for .mix 12 4 1
  ⟨[(294, -1)], 0⟩,
  -- 456 root lower column 296 · Q9ProfileRows.eval_nonneg for .mix 15 1 1
  ⟨[(296, -1)], 0⟩,
  -- 457 root lower column 297 · Q9ProfileRows.eval_nonneg for .mix 15 1 2
  ⟨[(297, -1)], 0⟩,
  -- 458 root lower column 298 · Q9ProfileRows.eval_nonneg for .mix 15 1 3
  ⟨[(298, -1)], 0⟩,
  -- 459 root lower column 299 · Q9ProfileRows.eval_nonneg for .mix 15 1 4
  ⟨[(299, -1)], 0⟩,
  -- 460 root lower column 301 · Q9ProfileRows.eval_nonneg for .mix 15 2 1
  ⟨[(301, -1)], 0⟩,
  -- 461 root lower column 302 · Q9ProfileRows.eval_nonneg for .mix 15 2 2
  ⟨[(302, -1)], 0⟩,
  -- 462 root lower column 303 · Q9ProfileRows.eval_nonneg for .mix 15 3 1
  ⟨[(303, -1)], 0⟩,
  -- 463 root lower column 304 · Q9ProfileRows.eval_nonneg for .mix 15 4 1
  ⟨[(304, -1)], 0⟩,
  -- 464 root upper column 0 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 0
  ⟨[(0, 1)], 0⟩,
  -- 465 root upper column 1 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 1
  ⟨[(1, 1)], 0⟩,
  -- 466 root upper column 2 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 2
  ⟨[(2, 1)], 0⟩,
  -- 467 root upper column 5 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 5
  ⟨[(5, 1)], 0⟩,
  -- 468 root upper column 6 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 6
  ⟨[(6, 1)], 0⟩,
  -- 469 root upper column 13 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 13
  ⟨[(13, 1)], 0⟩,
  -- 470 root upper column 14 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 14
  ⟨[(14, 1)], 0⟩,
  -- 471 root upper column 27 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 11
  ⟨[(27, 1)], 0⟩,
  -- 472 root upper column 239 · Q9ProfileRows.mix_upper for .mix 4 1 4
  ⟨[(239, 1)], 1⟩
]

private def node9 : Refutation 314 :=
  (.combination [
    (0, 164196864), (2, 164196864), (3, 14935296), (5, 83179008), (6, 120831978), (8, 88610304),
    (9, 15792384), (12, 29897088), (13, 1708800), (14, 1851648), (19, 6553216), (20, 21635072),
    (21, 6972928), (22, 27047168), (27, 28188288), (28, 1708800), (29, 27047168), (30, 1708800),
    (31, 1708800), (34, 31605888), (35, 3417600), (38, 1708800), (39, 1708800), (42, 31605888),
    (44, 3417600), (45, 5264128), (48, 5264128), (50, 24632960), (53, 2319552), (54, 1708800),
    (55, 3555328), (56, 28188288), (59, 142848), (62, 35161216), (71, 29897088), (74, 25195520),
    (77, 25195520), (82, 25195520), (85, 25195520), (91, 4701568), (92, 4701568), (95, 59794176),
    (96, 4558720), (97, 4844416), (98, 4701568), (99, 4701568), (101, 59794176), (102, 4558720),
    (103, 4844416), (104, 5732032), (107, 5732032), (110, 22313408), (111, 21172288), (112, 1383744),
    (114, 1851648), (116, 3880384), (117, 26193792), (118, 25052672), (121, 1851648), (122, 1851648),
    (125, 37480768), (127, 3703296), (129, 1851648), (130, 1851648), (133, 31748736), (134, 1011072),
    (135, 2692224), (136, 56422656), (137, 43529088), (138, 1031040), (140, 1031040), (141, 1031040),
    (143, 273728), (146, 258688), (147, 1289728), (149, 3280512), (150, 2320768), (151, 3351808),
    (152, 1289728), (153, 3280512), (154, 2320768), (155, 3351808), (156, 1289728), (157, 4124160),
    (158, 1031040), (163, 1990784), (164, 772352), (166, 258688), (168, 1289728), (169, 2320768),
    (171, 1289728), (172, 2320768), (174, 772352), (176, 258688), (178, 498624), (179, 2748096),
    (180, 1717056), (181, 686016), (182, 1717056), (183, 1529664), (185, 3779136), (186, 2748096),
    (191, 2748096), (192, 498624), (195, 532416), (196, 1563456), (199, 1218432), (201, 532416),
    (202, 1563456), (204, 2062080), (205, 15040), (206, 498624), (207, 2733056), (208, 303222080),
    (209, 47398272), (211, 45336192), (212, 45336192), (213, 713436672), (214, 79359744), (215, 55391616),
    (216, 23701120), (217, 713668608), (218, 104402688), (219, 58739712), (221, 50491392), (223, 50491392),
    (225, 766119936), (226, 88610304), (227, 58739712), (228, 21902208), (229, 840243456), (230, 164196864),
    (231, 67760064), (233, 841508928), (234, 164196864), (235, 61573824), (237, 684470016), (238, 70381440),
    (239, 59980608), (240, 27835008), (241, 2449472), (243, 749023617), (244, 136628013), (245, 66902454),
    (246, 915840), (247, 41613504), (248, 41613504), (249, 485429760), (250, 57642624), (251, 34587840),
    (252, 12694144), (275, 2062080), (276, 2062080), (278, 6605952), (279, 6605952), (280, 7873536),
    (281, 4920768), (283, 4366592), (284, 15978752), (286, 44305152), (287, 22402944), (288, 38565312),
    (290, 41049216), (292, 7355712), (293, 37190172), (295, 16127168), (296, 10111552), (297, 4124160),
    (298, 4124160), (301, 2062080), (303, 2062080), (312, 3280512), (314, 843648), (315, 745170),
    (316, 1963602), (317, 1514624), (318, 8265581), (327, 3093120), (328, 2945152), (329, 535488),
    (335, 1708800), (337, 1851648), (341, 1141120), (344, 1141120), (345, 5264128), (347, 3555328),
    (351, 17754688), (352, 23343872), (354, 23486720), (355, 23343872), (359, 5732032), (364, 1141120),
    (368, 1141120), (371, 5413888), (372, 5413888), (373, 1289728), (375, 4124160), (376, 4124160),
    (377, 2062080), (378, 4124160), (379, 4124160), (380, 772352), (382, 843648), (385, 1514624),
    (387, 3280512), (388, 4795136), (390, 3280512), (391, 4795136), (392, 3280512), (393, 4124160),
    (394, 3280512), (395, 3505408), (396, 5342592), (397, 5342592), (398, 2733056), (399, 1514624),
    (400, 1514624), (401, 2609536), (402, 2609536), (405, 43443520), (406, 79359744), (407, 47669248),
    (408, 15978752), (409, 7989376), (410, 39679872), (411, 7989376), (412, 31957504), (413, 151779840),
    (414, 93040128), (415, 34300416), (417, 91682304), (418, 32942592), (419, 31584768), (420, 104402688),
    (421, 88610304), (422, 51772800), (423, 14935296), (425, 44305152), (426, 7467648), (428, 44805888),
    (430, 261198720), (431, 193438656), (432, 125678592), (433, 57918528), (434, 135567168), (435, 67807104),
    (436, 9935616), (438, 246295296), (439, 184721472), (440, 123147648), (441, 61573824), (443, 123147648),
    (444, 61573824), (447, 70381440), (448, 38235840), (449, 6090240), (450, 1779648), (452, 35190720),
    (453, 3045120), (455, 14711424), (456, 197044002), (457, 131057388), (458, 65070774), (460, 98522001),
    (461, 32535387), (463, 13964355), (464, 57642624), (465, 35748928), (466, 13855232), (467, 4655680),
    (468, 28821312), (469, 6927616), (471, 32254336), (472, 81785344), (473, 94385408), (474, 34023552),
    (475, 74988928), (476, 73280128), (477, 94466688), (478, 65710720), (479, 30638464), (480, 24439296)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node9_checked : check (⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 12⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(250, 1)], 0⟩ :: ⟨[(224, 1)], 13⟩ :: ⟨[(240, 1)], 0⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 14⟩ :: rows) node9 = true :=
  by decide +kernel

private def node10 : Refutation 314 :=
  (.combination [
    (0, 4061568), (2, 179584), (3, 40704), (5, 323136), (6, 206079), (8, 266400),
    (9, 24768), (10, 8256), (11, 42432), (12, 29696), (13, 12064), (15, 6016),
    (17, 12064), (18, 44160), (19, 5696), (20, 24000), (21, 20320), (23, 6528),
    (25, 1728), (26, 36896), (27, 15904), (28, 18592), (32, 22112), (34, 17632),
    (35, 12064), (36, 22112), (38, 28576), (39, 20320), (41, 71008), (42, 60000),
    (44, 40640), (48, 8256), (49, 42432), (50, 29696), (53, 4480), (54, 13792),
    (55, 36896), (56, 15904), (58, 736), (60, 1792), (61, 40640), (62, 36160),
    (63, 10272), (67, 8256), (70, 50688), (71, 37952), (75, 18080), (76, 9824),
    (78, 75904), (80, 40640), (82, 32608), (84, 60512), (90, 19872), (93, 28128),
    (98, 30816), (99, 22560), (100, 101376), (102, 40640), (103, 4480), (104, 2240),
    (107, 10496), (108, 6176), (109, 54560), (110, 35264), (114, 12288), (115, 20544),
    (116, 40640), (117, 15168), (123, 7808), (124, 40192), (125, 40192), (126, 40192),
    (129, 10496), (130, 2240), (132, 60736), (133, 60736), (135, 4480), (136, 180480),
    (137, 97344), (138, 2496), (139, 2496), (141, 3808), (142, 2496), (144, 12608),
    (146, 6304), (147, 8800), (150, 6304), (151, 8800), (154, 12608), (155, 15104),
    (156, 12608), (160, 2496), (165, 6304), (166, 8800), (168, 6304), (169, 8800),
    (171, 12608), (172, 15104), (173, 12608), (176, 2496), (178, 8800), (179, 6304),
    (180, 8800), (181, 6304), (182, 2496), (184, 4896), (185, 7392), (186, 4896),
    (189, 7712), (191, 8800), (192, 6304), (194, 8800), (197, 6304), (200, 2496),
    (203, 12608), (205, 2496), (206, 12608), (207, 4896), (208, 834528), (209, 98528),
    (210, 25216), (211, 123744), (212, 117440), (213, 1896096), (214, 180672), (215, 180480),
    (216, 90208), (217, 1864800), (218, 266400), (219, 161568), (221, 85920), (222, 37824),
    (223, 142656), (225, 2160288), (226, 241632), (227, 180480), (228, 69888), (229, 2028352),
    (230, 288064), (231, 206880), (232, 54240), (233, 2104512), (234, 364224), (235, 206880),
    (236, 3552), (237, 1877184), (238, 300800), (239, 162752), (240, 29152), (241, 38048),
    (243, 1868697), (244, 282879), (245, 219075), (246, 38400), (247, 78432), (248, 55552),
    (249, 1097568), (250, 151328), (251, 142208), (252, 30336), (257, 226944), (259, 37824),
    (268, 770688), (270, 128448), (271, 218688), (273, 74304), (274, 48832), (276, 12608),
    (279, 41792), (283, 27104), (284, 128), (286, 123744), (287, 47552), (288, 24192),
    (290, 74880), (291, 101376), (292, 55584), (293, 31902), (298, 12608), (315, 4065),
    (316, 4065), (317, 12608), (318, 3583), (324, 8256), (328, 25440), (332, 20320),
    (334, 8256), (335, 22048), (336, 10048), (338, 448), (339, 15840), (340, 60000),
    (353, 25472), (355, 36896), (358, 25888), (362, 60736), (363, 18304), (365, 6016),
    (371, 12608), (372, 12608), (374, 7712), (376, 12608), (378, 12608), (379, 12608),
    (383, 12608), (385, 30208), (386, 7712), (388, 30208), (391, 30208), (392, 4896),
    (393, 4896), (395, 22496), (397, 12608), (398, 30208), (399, 30208), (400, 30208),
    (404, 17600), (405, 75872), (406, 180672), (407, 90400), (408, 128), (409, 64),
    (410, 90336), (411, 64), (412, 256), (413, 323136), (414, 161568), (417, 180480),
    (418, 18912), (419, 37824), (420, 266400), (421, 261888), (422, 151296), (423, 40704),
    (425, 137696), (426, 27104), (427, 13504), (428, 101856), (430, 502080), (431, 349440),
    (432, 196800), (433, 98400), (434, 292448), (435, 139808), (436, 82816), (438, 806208),
    (439, 602880), (440, 399552), (441, 199776), (443, 520416), (444, 317088), (445, 234624),
    (446, 177024), (447, 476096), (448, 342496), (449, 208896), (450, 104448), (452, 260032),
    (453, 126432), (454, 43968), (455, 23808), (456, 503625), (457, 322950), (458, 142275),
    (460, 291048), (461, 110373), (462, 78471), (464, 348992), (465, 237120), (466, 125248),
    (467, 43712), (468, 228000), (469, 116128), (470, 107008), (471, 16352), (472, 143456),
    (473, 138976), (474, 167968), (475, 199744), (476, 205920), (477, 280640), (478, 247840),
    (479, 63520), (480, 161568)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node10_checked : check (⟨[(275, -1)], -1⟩ :: ⟨[(224, 1)], 12⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(250, 1)], 0⟩ :: ⟨[(224, 1)], 13⟩ :: ⟨[(240, 1)], 0⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 14⟩ :: rows) node10 = true :=
  by decide +kernel

private def node8 : Refutation 314 :=
  .split 275 0 node9 node10

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node8_checked : check (⟨[(224, 1)], 12⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(250, 1)], 0⟩ :: ⟨[(224, 1)], 13⟩ :: ⟨[(240, 1)], 0⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 14⟩ :: rows) node8 = true :=
  Bool.and_eq_true_iff.mpr ⟨node9_checked, node10_checked⟩

private def node11 : Refutation 314 :=
  (.combination [
    (0, 3723004486), (1, 9602305092), (2, 1231572120), (4, 3447534912), (5, 7633558596), (7, 6048620226),
    (8, 923855922), (10, 657457236), (11, 657457236), (17, 657457236), (19, 657457236), (20, 307951974),
    (21, 1184561622), (25, 657457236), (26, 596082078), (28, 527104386), (31, 596082078), (33, 657457236),
    (35, 527104386), (37, 61375158), (38, 61375158), (40, 718832394), (41, 718832394), (44, 277162374),
    (47, 307951974), (48, 380294862), (49, 380294862), (54, 965409210), (55, 596082078), (60, 596082078),
    (61, 965409210), (66, 61375158), (67, 61375158), (69, 718832394), (70, 718832394), (73, 1184561622),
    (76, 1184561622), (81, 527104386), (84, 527104386), (86, 1314914472), (89, 527104386), (92, 527104386),
    (94, 1314914472), (97, 438568146), (98, 438568146), (99, 1623129768), (100, 1623129768), (101, 377192988),
    (102, 377192988), (103, 277162374), (106, 277162374), (108, 380294862), (109, 380294862), (110, 907399248),
    (111, 30789600), (115, 934619610), (116, 596082078), (117, 527104386), (123, 596082078), (124, 934619610),
    (125, 527104386), (128, 61375158), (129, 61375158), (131, 718832394), (132, 718832394), (135, 4107921066),
    (136, 2022983178), (137, 75261948), (141, 35706624), (143, 295390666), (145, 259684042), (146, 334945990),
    (148, 229964274), (149, 334945990), (150, 410207938), (151, 79110648), (152, 229964274), (153, 334945990),
    (154, 410207938), (155, 79110648), (156, 229964274), (158, 259684042), (159, 255835342), (164, 220128718),
    (165, 295390666), (167, 295390666), (168, 370652614), (170, 295390666), (171, 370652614), (174, 220128718),
    (175, 295390666), (177, 190408950), (178, 265670898), (179, 265670898), (180, 190408950), (181, 265670898),
    (182, 190408950), (184, 75261948), (186, 115147002), (187, 115147002), (188, 35706624), (190, 301377522),
    (191, 75261948), (193, 75261948), (198, 150853626), (199, 75261948), (203, 150853626), (205, 75261948),
    (206, 35706624), (207, 18509338430), (208, 3027821148), (210, 3023972448), (211, 3023972448), (212, 49240822806),
    (213, 5864494752), (214, 3871884222), (215, 1485174384), (216, 46945012380), (217, 6972476148), (218, 3447534912),
    (220, 3134941020), (222, 3134941020), (224, 48052993776), (225, 5864494752), (226, 3447534912), (227, 1107981396),
    (228, 47907744246), (229, 9602305092), (230, 5130719604), (232, 32805664740), (233, 6121161432), (234, 3396161808),
    (235, 211286556), (236, 48647770236), (237, 7629933384), (238, 4904933760), (239, 965672532), (242, 41510659062),
    (243, 7818296196), (244, 5012053632), (245, 92368800), (246, 662024166), (247, 1144381830), (248, 14328120771),
    (249, 2894145984), (250, 1815467985), (257, 474663888), (258, 79110648), (260, 474663888), (261, 79110648),
    (263, 46184400), (264, 7697400), (265, 46184400), (266, 7697400), (267, 5698588320), (269, 949764720),
    (270, 5698588320), (272, 2894145984), (273, 1432122384), (276, 754385976), (277, 606573036), (278, 878601348),
    (282, 253795068), (283, 1209741048), (284, 30789600), (285, 2909155176), (286, 1801173780), (287, 1455934758),
    (289, 866901696), (291, 866901696), (292, 1403121282), (294, 312022950), (296, 150523896), (297, 150523896),
    (300, 79110648), (302, 79110648), (306, 79110648), (311, 150523896), (315, 150853626), (316, 150523896),
    (318, 305683338), (322, 226323999), (323, 789050754), (324, 723826896), (325, 723826896), (326, 1111957842),
    (327, 1111957842), (330, 180870558), (343, 377192988), (346, 277162374), (350, 907399248), (351, 1184561622),
    (352, 308215296), (353, 527104386), (354, 527104386), (355, 308215296), (356, 527104386), (357, 527104386),
    (367, 377192988), (370, 150523896), (371, 150523896), (373, 35706624), (374, 150523896), (375, 150523896),
    (376, 79110648), (377, 150523896), (378, 150523896), (383, 79440378), (384, 820745606), (385, 265670898),
    (386, 229964274), (387, 971269502), (388, 265670898), (389, 229964274), (390, 971269502), (394, 626487956),
    (395, 301377522), (396, 301377522), (397, 892158854), (398, 741305228), (399, 741305228), (403, 590781332),
    (405, 6339158640), (406, 3952448802), (407, 1565738964), (408, 664203510), (409, 3169579320), (410, 782869482),
    (411, 1944818208), (412, 10342604736), (413, 6895069824), (414, 3447534912), (416, 6279283764), (417, 2831748852),
    (418, 2215962792), (419, 6880107348), (420, 5910679152), (421, 3571125636), (422, 1231572120), (424, 2955339576),
    (425, 615786060), (427, 3556163160), (429, 20071306728), (430, 14940587124), (431, 9809867520), (432, 4679147916),
    (433, 11924936394), (434, 6794216790), (435, 3778566060), (437, 12316927896), (438, 9132052644), (439, 5947177392),
    (440, 2973588696), (442, 7273954716), (443, 4089079464), (444, 2230981536), (446, 13825699848), (447, 9886438620),
    (448, 5947177392), (449, 2973588696), (451, 8028340692), (452, 4089079464), (453, 2230981536), (455, 14666685696),
    (456, 9747000864), (457, 4827316032), (459, 8343879582), (460, 3424194750), (461, 2021073468), (463, 6810300252),
    (464, 4994832267), (465, 3179364282), (466, 1363896297), (467, 4228177218), (468, 2412709233), (469, 1646054184),
    (471, 4513312674), (472, 4147834242), (473, 4147834242), (474, 4475170494), (475, 4475170494), (476, 4722484110),
    (477, 5204841774), (478, 120586818)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node11_checked : check (⟨[(224, -1)], -13⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(250, 1)], 0⟩ :: ⟨[(224, 1)], 13⟩ :: ⟨[(240, 1)], 0⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 14⟩ :: rows) node11 = true :=
  by decide +kernel

private def node7 : Refutation 314 :=
  .split 224 12 node8 node11

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node7_checked : check (⟨[(265, 1)], 0⟩ :: ⟨[(250, 1)], 0⟩ :: ⟨[(224, 1)], 13⟩ :: ⟨[(240, 1)], 0⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 14⟩ :: rows) node7 = true :=
  Bool.and_eq_true_iff.mpr ⟨node8_checked, node11_checked⟩

private def node12 : Refutation 314 :=
  (.combination [
    (0, 17256384), (1, 432012), (3, 2669652), (4, 331056), (6, 1578762), (7, 496230),
    (8, 92574), (9, 100914), (10, 100914), (14, 92574), (16, 193488), (18, 193488),
    (19, 257984), (24, 100914), (25, 100914), (27, 100914), (30, 100914), (31, 50324),
    (32, 50590), (34, 100914), (36, 92574), (39, 193488), (40, 193488), (41, 61716),
    (42, 123432), (44, 33644), (46, 165410), (47, 134558), (48, 134558), (49, 33644),
    (53, 266324), (54, 193488), (59, 193488), (60, 266324), (67, 92574), (68, 100914),
    (69, 100914), (72, 201828), (74, 92574), (80, 8340), (83, 100914), (88, 8340),
    (91, 100914), (96, 185148), (97, 92574), (98, 386976), (99, 386976), (100, 185148),
    (101, 185148), (103, 126218), (104, 33644), (107, 227132), (108, 227132), (109, 33644),
    (110, 291628), (114, 67270), (115, 100914), (116, 100914), (122, 100914), (123, 67270),
    (124, 100914), (127, 92574), (130, 193488), (131, 193488), (132, 61716), (133, 123432),
    (134, 1039491), (135, 735588), (136, 89685), (138, 23878), (139, 23878), (140, 89685),
    (141, 89685), (143, 107755), (146, 18070), (147, 5808), (148, 5808), (149, 95493),
    (151, 95493), (152, 5808), (153, 95493), (155, 95493), (156, 107755), (159, 18070),
    (162, 107755), (165, 18070), (166, 5808), (167, 95493), (169, 5808), (170, 95493),
    (172, 107755), (175, 18070), (176, 107755), (177, 23878), (183, 89685), (187, 18070),
    (188, 18070), (189, 113563), (190, 18070), (193, 5808), (194, 95493), (197, 95493),
    (199, 5808), (200, 95493), (202, 95493), (203, 107755), (204, 18070), (206, 5905276),
    (207, 681378), (209, 1022067), (210, 1022067), (211, 14308938), (212, 1362756), (213, 1362756),
    (214, 681378), (215, 12073800), (216, 1797270), (217, 1362756), (219, 1022067), (221, 1022067),
    (223, 14092932), (224, 1578762), (225, 1362756), (226, 465372), (227, 15095580), (228, 2184246),
    (229, 1380180), (231, 15215913), (232, 1603782), (233, 1308546), (234, 580464), (235, 15215913),
    (236, 1603782), (237, 1308546), (238, 580464), (239, 773952), (241, 14268282), (242, 1525380),
    (243, 1380180), (244, 597162), (245, 1022067), (246, 1022067), (247, 14308938), (248, 1362756),
    (249, 1362756), (250, 681378), (253, 4088268), (254, 681378), (278, 124683), (279, 124683),
    (283, 106480), (284, 681378), (285, 216006), (286, 669762), (287, 386976), (288, 221427),
    (290, 221427), (291, 72600), (310, 5808), (311, 89685), (312, 89685), (314, 5808),
    (323, 138861), (324, 138861), (325, 290365), (326, 290365), (327, 105217), (328, 105217),
    (329, 38364), (331, 92574), (332, 92574), (333, 92574), (334, 92574), (335, 92574),
    (336, 92574), (349, 235472), (350, 201828), (352, 8340), (353, 8340), (355, 8340),
    (356, 8340), (367, 227126), (368, 227126), (369, 227126), (370, 227126), (372, 18070),
    (373, 227126), (374, 227126), (376, 227126), (377, 227126), (380, 131633), (381, 131633),
    (384, 23878), (385, 5808), (386, 5808), (387, 23878), (388, 5808), (389, 5808),
    (390, 113563), (391, 113563), (394, 232934), (395, 232934), (396, 5808), (399, 227126),
    (400, 227126), (401, 18070), (403, 58658), (404, 1362756), (405, 681378), (408, 681378),
    (411, 2781372), (412, 1418616), (413, 55860), (415, 1665480), (416, 302724), (417, 549588),
    (418, 1477830), (419, 2226780), (420, 1329396), (421, 432012), (423, 1329396), (424, 432012),
    (425, 432012), (426, 648018), (428, 5503296), (429, 4123116), (430, 2742936), (431, 1362756),
    (432, 3988812), (433, 2608632), (434, 2474328), (435, 2969130), (436, 1603782), (437, 875700),
    (438, 147618), (440, 121437), (441, 801891), (442, 73809), (444, 442854), (445, 1603782),
    (446, 875700), (447, 147618), (449, 121437), (450, 801891), (451, 73809), (453, 442854),
    (454, 1751892), (455, 968874), (456, 185856), (458, 896274), (459, 113256), (460, 40656),
    (462, 1362756), (463, 681378), (466, 681378), (470, 877646), (471, 758523), (472, 808847),
    (473, 1016507), (474, 1016507), (475, 825793), (476, 825793), (477, 570734), (478, 1306896)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node12_checked : check (⟨[(265, -1)], -1⟩ :: ⟨[(250, 1)], 0⟩ :: ⟨[(224, 1)], 13⟩ :: ⟨[(240, 1)], 0⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 14⟩ :: rows) node12 = true :=
  by decide +kernel

private def node6 : Refutation 314 :=
  .split 265 0 node7 node12

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node6_checked : check (⟨[(250, 1)], 0⟩ :: ⟨[(224, 1)], 13⟩ :: ⟨[(240, 1)], 0⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 14⟩ :: rows) node6 = true :=
  Bool.and_eq_true_iff.mpr ⟨node7_checked, node12_checked⟩

private def node13 : Refutation 314 :=
  (.combination [
    (0, 380305784), (2, 19822944), (3, 33664752), (5, 37032777), (6, 3631527), (8, 140022),
    (9, 140022), (10, 6150780), (11, 1955952), (13, 1028367), (14, 1308411), (18, 8389656),
    (20, 1168389), (21, 1168389), (24, 2168152), (25, 7319169), (27, 1168389), (28, 1168389),
    (29, 2168152), (32, 7319169), (34, 859741), (37, 859741), (41, 12247960), (42, 1210509),
    (45, 1210509), (48, 3631860), (49, 3911904), (52, 1350531), (53, 7096943), (54, 4982391),
    (56, 1955952), (58, 7096943), (59, 1350531), (60, 4982391), (62, 1955952), (63, 6956921),
    (66, 6956921), (69, 53600), (72, 2984319), (73, 2984319), (77, 12301560), (78, 3631860),
    (80, 3124341), (81, 3124341), (83, 249714), (84, 30330), (85, 9275121), (86, 3911904),
    (88, 3124341), (89, 3124341), (91, 249714), (92, 30330), (93, 9275121), (94, 3911904),
    (95, 3264363), (96, 3264363), (97, 280044), (98, 280044), (99, 13336740), (100, 6080056),
    (101, 3166461), (104, 3166461), (111, 1955952), (113, 1350531), (114, 2105667), (115, 1070487),
    (117, 1955952), (121, 2105667), (122, 1350531), (123, 1070487), (125, 3921597), (128, 3921597),
    (132, 4991276), (133, 24753636), (134, 14862600), (135, 4236), (139, 4236), (141, 1647800),
    (143, 1643564), (144, 1647800), (146, 712638), (147, 1647800), (148, 1652036), (150, 712638),
    (151, 1647800), (152, 1652036), (154, 712638), (156, 1643564), (157, 1647800), (159, 712638),
    (162, 1643564), (163, 1647800), (165, 1647800), (166, 1652036), (168, 1647800), (169, 1652036),
    (172, 1643564), (173, 1647800), (175, 712638), (176, 716874), (177, 716874), (178, 712638),
    (179, 716874), (180, 712638), (182, 721110), (183, 716874), (188, 8472), (189, 4236),
    (190, 712638), (191, 4236), (196, 712638), (197, 4236), (201, 712638), (202, 8472),
    (203, 4236), (204, 712638), (205, 117226324), (206, 19806000), (208, 19810236), (209, 19810236),
    (210, 320873700), (211, 39612000), (212, 20601540), (213, 7132360), (214, 302121984), (215, 44576208),
    (216, 19822944), (218, 19810236), (220, 19810236), (222, 339317644), (223, 57957140), (224, 49531944),
    (226, 283460778), (227, 28079820), (228, 26916966), (229, 12645144), (230, 115379424), (231, 11467188),
    (232, 10461978), (233, 5063454), (234, 288023364), (235, 27909468), (236, 26904258), (237, 13284594),
    (240, 307639638), (241, 46532160), (242, 25491690), (243, 6433704), (244, 4967328), (245, 11333256),
    (246, 197068860), (247, 38390616), (248, 14372100), (270, 38195568), (271, 6365928), (274, 8221140),
    (275, 1674132), (276, 3529344), (277, 195228), (278, 195228), (281, 12673640), (283, 19806000),
    (285, 779472), (287, 670140), (289, 670140), (290, 8416188), (292, 9646416), (294, 8472),
    (295, 8472), (301, 8472), (303, 8472), (307, 9903000), (308, 9903000), (309, 8472),
    (316, 65958), (321, 4985520), (322, 3779247), (323, 3779247), (324, 8859540), (325, 8859540),
    (329, 280044), (334, 1955952), (335, 1955952), (339, 1888108), (340, 1888108), (341, 2168152),
    (342, 1070487), (343, 1070487), (345, 6816899), (346, 6816899), (347, 1079372), (356, 3026439),
    (357, 3026439), (363, 3781575), (364, 3781575), (365, 1035180), (368, 8472), (369, 8472),
    (372, 8472), (373, 8472), (375, 8472), (376, 8472), (381, 704166), (382, 4008238),
    (384, 712638), (385, 4016710), (387, 712638), (388, 4016710), (389, 8472), (390, 8472),
    (391, 712638), (392, 4016710), (393, 8472), (394, 8472), (395, 3304072), (396, 3295600),
    (397, 3295600), (398, 8472), (399, 8472), (401, 3304072), (402, 13153364), (403, 39612000),
    (404, 26142820), (405, 12673640), (406, 6336820), (407, 19806000), (408, 6336820), (409, 25347280),
    (410, 59468832), (411, 39645888), (412, 19822944), (414, 34698624), (415, 14875680), (416, 9928416),
    (417, 44576208), (418, 231828560), (419, 182296616), (420, 132764672), (421, 83232728), (422, 173871420),
    (423, 124339476), (424, 115914280), (425, 57957140), (427, 31771584), (428, 17499762), (429, 3227940),
    (430, 1601262), (431, 17116380), (432, 2844558), (433, 2461176), (434, 2789532), (435, 11467188),
    (436, 6068664), (437, 670140), (438, 335070), (440, 5733594), (441, 335070), (443, 1340280),
    (444, 27909468), (445, 14289804), (446, 670140), (447, 335070), (449, 13954734), (450, 335070),
    (452, 1340280), (453, 63364536), (454, 44306550), (455, 25248564), (456, 12624282), (457, 31682268),
    (458, 12624282), (461, 57488400), (462, 43116300), (463, 28744200), (464, 14372100), (465, 28744200),
    (466, 14372100), (468, 195048), (469, 22531332), (470, 15885526), (471, 15885526), (472, 25670015),
    (473, 25670015), (474, 22669446), (475, 29035374), (476, 67734)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node13_checked : check (⟨[(250, -1)], -1⟩ :: ⟨[(224, 1)], 13⟩ :: ⟨[(240, 1)], 0⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 14⟩ :: rows) node13 = true :=
  by decide +kernel

private def node5 : Refutation 314 :=
  .split 250 0 node6 node13

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node5_checked : check (⟨[(224, 1)], 13⟩ :: ⟨[(240, 1)], 0⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 14⟩ :: rows) node5 = true :=
  Bool.and_eq_true_iff.mpr ⟨node6_checked, node13_checked⟩

private def node14 : Refutation 314 :=
  (.combination [
    (0, 734874880), (1, 852630558), (2, 857699172), (4, 1390072176), (5, 364500846), (7, 9523332),
    (8, 9523332), (14, 9523332), (16, 9523332), (17, 121500282), (18, 9523332), (22, 9523332),
    (23, 20835276), (28, 20835276), (30, 9523332), (33, 11311944), (36, 11311944), (41, 9523332),
    (44, 121500282), (51, 131023614), (52, 20835276), (57, 20835276), (58, 131023614), (62, 11311944),
    (65, 11311944), (70, 9523332), (73, 9523332), (83, 19046664), (91, 19046664), (94, 59435934),
    (95, 59435934), (96, 68959266), (97, 68959266), (98, 70747878), (99, 70747878), (100, 9523332),
    (103, 9523332), (108, 111976950), (112, 19046664), (113, 20835276), (120, 20835276), (121, 19046664),
    (124, 11311944), (127, 11311944), (132, 908977392), (133, 590974764), (134, 13363332), (138, 13363332),
    (140, 32145610), (142, 18782278), (143, 32145610), (145, 4606068), (146, 32145610), (147, 45508942),
    (148, 4606068), (149, 26726664), (150, 32145610), (151, 45508942), (152, 4606068), (153, 26726664),
    (155, 14176210), (156, 27539542), (161, 18782278), (162, 32145610), (164, 32145610), (165, 45508942),
    (166, 4606068), (167, 32145610), (168, 45508942), (169, 4606068), (171, 14176210), (172, 27539542),
    (174, 26726664), (175, 17969400), (176, 17969400), (177, 26726664), (178, 17969400), (179, 26726664),
    (181, 31332732), (182, 17969400), (187, 26726664), (188, 13363332), (189, 4606068), (190, 13363332),
    (195, 26726664), (196, 13363332), (200, 26726664), (201, 25590648), (202, 13363332), (203, 5742084),
    (204, 4547890850), (205, 687411594), (207, 700774926), (208, 667999350), (209, 11612154630), (210, 1424008008),
    (211, 1035644118), (212, 401312892), (213, 11351799600), (214, 1754573022), (215, 852630558), (217, 642462618),
    (218, 85038972), (219, 661928270), (220, 65573320), (221, 11901501552), (222, 1424008008), (223, 866448762),
    (224, 330565014), (225, 11294755596), (226, 1418642172), (227, 1002975588), (228, 374024178), (229, 9274788213),
    (230, 1149537096), (231, 839157573), (232, 313192572), (233, 11112119457), (234, 1324521024), (235, 1014141501),
    (236, 400684536), (239, 11457399294), (240, 1530619122), (241, 993763452), (242, 335930850), (243, 232882140),
    (244, 439034316), (245, 3303796350), (246, 644476944), (247, 242530866), (251, 670593816), (252, 111765636),
    (253, 523151952), (254, 147441864), (255, 111765636), (257, 473940360), (258, 78990060), (262, 116793912),
    (263, 19465652), (267, 523151952), (269, 644476944), (270, 194604816), (272, 32775576), (273, 120267540),
    (274, 237825084), (275, 151940448), (279, 126147078), (280, 155345556), (281, 111976950), (282, 687411594),
    (283, 352240512), (284, 167648454), (286, 130787988), (288, 130787988), (289, 214953918), (291, 161119236),
    (293, 26726664), (294, 26726664), (301, 11547360), (308, 4606068), (309, 22120596), (310, 22120596),
    (313, 1136016), (315, 169195356), (316, 50445273), (317, 50445273), (318, 82641708), (319, 32904546),
    (320, 303864084), (321, 326750748), (322, 326750748), (323, 363000744), (324, 363000744), (325, 226473918),
    (326, 226473918), (338, 1788612), (339, 1788612), (340, 70747878), (343, 9523332), (344, 1788612),
    (345, 1788612), (348, 9523332), (349, 49912602), (352, 49912602), (362, 1788612), (363, 1788612),
    (364, 70747878), (367, 31332732), (368, 31332732), (371, 26726664), (372, 26726664), (374, 31332732),
    (375, 31332732), (377, 4606068), (381, 91017884), (383, 4606068), (384, 95623952), (386, 4606068),
    (387, 95623952), (388, 4606068), (389, 4606068), (390, 4606068), (391, 91017884), (392, 26726664),
    (393, 26726664), (394, 91017884), (395, 91017884), (396, 91017884), (397, 25590648), (398, 25590648),
    (400, 85275800), (402, 1734699120), (403, 1100367894), (404, 466036668), (405, 233018334), (406, 867349560),
    (407, 233018334), (409, 2557891674), (410, 1705261116), (411, 852630558), (413, 1490730246), (414, 638099688),
    (415, 423568818), (416, 1418642172), (417, 1482404964), (418, 946521216), (419, 410637468), (420, 205318734),
    (421, 741202482), (422, 205318734), (424, 646084068), (426, 1753939080), (427, 1124987670), (428, 496036260),
    (429, 241109028), (430, 876969540), (431, 248018130), (434, 1411113072), (435, 885148071), (436, 359183070),
    (437, 146410641), (439, 705556536), (440, 179591535), (443, 1586097000), (444, 972640035), (445, 359183070),
    (446, 146410641), (448, 793048500), (449, 179591535), (452, 1959468708), (453, 1301636106), (454, 643803504),
    (455, 321901752), (456, 979734354), (457, 321901752), (459, 1058250), (460, 966715416), (461, 724184550),
    (462, 481653684), (463, 239122818), (464, 483357708), (465, 240826842), (468, 833684196), (469, 710132526),
    (470, 677356950), (471, 729390504), (472, 748856156), (473, 480886728), (474, 687038904)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node14_checked : check (⟨[(224, -1)], -14⟩ :: ⟨[(240, 1)], 0⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 14⟩ :: rows) node14 = true :=
  by decide +kernel

private def node4 : Refutation 314 :=
  .split 224 13 node5 node14

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node4_checked : check (⟨[(240, 1)], 0⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 14⟩ :: rows) node4 = true :=
  Bool.and_eq_true_iff.mpr ⟨node5_checked, node14_checked⟩

private def node15 : Refutation 314 :=
  (.combination [
    (0, 427546095), (1, 20200136), (3, 39028008), (4, 15694680), (5, 98208), (8, 388368),
    (9, 2733208), (16, 6892345), (17, 2443048), (22, 3317992), (23, 388368), (24, 2344840),
    (27, 3317992), (30, 388368), (31, 2344840), (32, 3219784), (35, 3317992), (39, 243288),
    (40, 6405769), (43, 6503977), (50, 6503977), (51, 3074704), (52, 388368), (54, 2733208),
    (56, 3074704), (57, 6503977), (58, 388368), (60, 2733208), (61, 2976496), (64, 3074704),
    (67, 729864), (70, 388368), (71, 290160), (75, 4449297), (76, 3121576), (78, 486576),
    (79, 388368), (81, 196416), (83, 874944), (84, 3219784), (86, 486576), (87, 388368),
    (89, 196416), (91, 874944), (92, 3219784), (93, 584784), (94, 486576), (95, 196416),
    (96, 196416), (97, 1216440), (98, 6635984), (99, 3574353), (102, 3672561), (107, 1845581),
    (108, 3817251), (111, 3672561), (112, 243288), (114, 2733208), (119, 243288), (120, 3672561),
    (122, 2733208), (123, 145080), (126, 243288), (130, 5662832), (131, 30230580), (132, 21653376),
    (139, 1429534), (141, 1429534), (142, 1429534), (144, 1598298), (145, 1429534), (146, 1429534),
    (147, 1598298), (148, 1598298), (149, 1429534), (150, 1429534), (151, 1598298), (152, 1598298),
    (153, 168764), (156, 168764), (160, 1429534), (161, 1429534), (163, 1429534), (164, 1429534),
    (165, 1598298), (166, 1429534), (167, 1429534), (168, 1598298), (169, 168764), (172, 168764),
    (173, 1598298), (174, 1598298), (175, 1598298), (176, 1598298), (177, 1598298), (178, 1598298),
    (180, 1598298), (181, 1598298), (186, 452543), (188, 1145755), (193, 1302372), (194, 1598298),
    (198, 1302372), (199, 1598298), (200, 1302372), (201, 1302372), (202, 295926), (203, 154222334),
    (204, 25941978), (206, 25941978), (207, 25941978), (208, 421464840), (209, 48687360), (210, 30736872),
    (211, 12376688), (212, 356081520), (213, 58245315), (214, 64854945), (216, 25941978), (218, 25941978),
    (220, 421464840), (221, 48687360), (222, 30736872), (223, 12376688), (224, 379101294), (225, 37862904),
    (226, 35025474), (227, 16565160), (228, 362397006), (229, 35818392), (230, 33079170), (231, 16083048),
    (232, 382833198), (233, 37764696), (234, 35025474), (235, 17056200), (238, 387519702), (239, 51596648),
    (240, 32733964), (241, 9126294), (242, 13076172), (243, 13076172), (244, 47929968), (245, 7100736),
    (246, 1775184), (272, 973152), (273, 7604052), (274, 8577204), (275, 1172730), (276, 1172730),
    (277, 619380), (279, 11966992), (282, 11966992), (283, 1891620), (285, 1826148), (287, 1826148),
    (288, 11621996), (290, 3550368), (303, 12970989), (304, 12970989), (311, 452543), (319, 7125722),
    (320, 6639146), (321, 6639146), (322, 7125722), (323, 7125722), (324, 2350544), (325, 2350544),
    (327, 98208), (328, 98208), (329, 98208), (330, 98208), (331, 98208), (332, 98208),
    (333, 98208), (337, 3219784), (338, 3219784), (339, 973152), (340, 6405769), (341, 6405769),
    (342, 6017401), (343, 2976496), (344, 2976496), (354, 3574353), (355, 3574353), (356, 3476145),
    (361, 145080), (362, 145080), (363, 243288), (366, 1598298), (367, 1598298), (373, 1598298),
    (374, 1598298), (376, 295926), (379, 1598298), (380, 4457366), (382, 1598298), (383, 4457366),
    (385, 1598298), (386, 4457366), (389, 295926), (390, 2859068), (391, 452543), (392, 452543),
    (393, 3311611), (394, 2859068), (395, 2859068), (396, 1302372), (397, 1302372), (399, 2563142),
    (400, 12576266), (401, 48687360), (402, 30327176), (403, 11966992), (404, 5983496), (405, 24343680),
    (406, 5983496), (407, 23933984), (408, 232981260), (409, 168126315), (410, 103271370), (411, 38416425),
    (412, 174735945), (413, 109881000), (414, 116490630), (415, 58245315), (416, 48687360), (417, 30327176),
    (418, 11966992), (419, 5983496), (420, 24343680), (421, 5983496), (423, 23933984), (425, 40710936),
    (426, 22250622), (427, 3790308), (428, 1895154), (429, 21304812), (430, 2844498), (431, 1898688),
    (432, 4732584), (433, 35818392), (434, 18822270), (435, 1826148), (436, 913074), (438, 17909196),
    (439, 913074), (441, 3652296), (442, 37764696), (443, 19795422), (444, 1826148), (445, 913074),
    (447, 18882348), (448, 913074), (450, 3652296), (451, 61696716), (452, 38089046), (453, 14481376),
    (455, 30848358), (456, 7240688), (458, 13143924), (459, 7100736), (460, 5325552), (461, 3550368),
    (462, 1775184), (463, 3550368), (464, 1775184), (466, 7100736), (467, 22421423), (468, 18748862),
    (469, 18748862), (470, 22664711), (471, 22664711), (472, 12713277), (473, 12713277), (474, 716658)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node15_checked : check (⟨[(240, -1)], -1⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 14⟩ :: rows) node15 = true :=
  by decide +kernel

private def node3 : Refutation 314 :=
  .split 240 0 node4 node15

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node3_checked : check (⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 14⟩ :: rows) node3 = true :=
  Bool.and_eq_true_iff.mpr ⟨node4_checked, node15_checked⟩

private def node16 : Refutation 314 :=
  (.combination [
    (0, 117972672), (2, 10288200), (3, 2657328), (5, 659712), (6, 659712), (8, 708792),
    (10, 49080), (11, 49080), (12, 708792), (14, 708792), (16, 1417584), (20, 610632),
    (21, 708792), (23, 708792), (26, 708792), (28, 610632), (30, 708792), (31, 49080),
    (34, 49080), (35, 610632), (36, 610632), (40, 49080), (41, 49080), (43, 708792),
    (44, 708792), (46, 2095776), (49, 610632), (50, 708792), (52, 350844), (53, 357948),
    (55, 708792), (56, 610632), (58, 350844), (59, 357948), (60, 49080), (63, 49080),
    (64, 610632), (65, 610632), (67, 357948), (68, 659712), (71, 659712), (73, 678192),
    (81, 1319424), (83, 708792), (89, 1319424), (91, 708792), (92, 659712), (93, 659712),
    (94, 1319424), (95, 1319424), (96, 357948), (97, 1417584), (98, 659712), (101, 1337904),
    (110, 1997616), (111, 357948), (113, 708792), (118, 357948), (119, 1997616), (121, 708792),
    (123, 301764), (124, 301764), (126, 961476), (127, 961476), (129, 1059636), (130, 9896832),
    (131, 3976752), (138, 755952), (140, 755952), (141, 755952), (144, 755952), (145, 755952),
    (148, 755952), (149, 755952), (153, 755952), (154, 755952), (159, 755952), (160, 755952),
    (162, 755952), (163, 755952), (165, 755952), (166, 755952), (169, 755952), (170, 755952),
    (202, 40864800), (203, 6232992), (204, 11616), (205, 5121152), (206, 5121152), (207, 76304184),
    (208, 8188528), (209, 6253456), (210, 2804216), (211, 104184528), (212, 12236736), (213, 7818336),
    (214, 2804568), (215, 4860240), (216, 1384368), (217, 4860240), (218, 1384368), (219, 105139740),
    (220, 10793388), (221, 7628976), (222, 3569724), (223, 98220456), (224, 12945528), (225, 9896832),
    (226, 3076407), (227, 95563128), (228, 10288200), (229, 9896832), (230, 3976752), (231, 71970552),
    (232, 8041288), (233, 7649920), (234, 2853296), (235, 2389552), (237, 97542264), (238, 12267336),
    (239, 9896832), (241, 3976752), (242, 3976752), (243, 92096484), (244, 9382908), (245, 9896832),
    (246, 3920568), (247, 2055696), (248, 342616), (249, 6792714), (250, 1132119), (251, 1565472),
    (253, 260912), (254, 1565472), (256, 260912), (263, 35520480), (264, 5920080), (266, 35520480),
    (268, 5920080), (269, 1123456), (270, 1123456), (276, 56184), (277, 1026888), (278, 1290048),
    (280, 3313800), (281, 2674884), (282, 900345), (287, 3976752), (288, 678192), (293, 240633),
    (302, 63120), (303, 63120), (313, 871392), (318, 2218776), (319, 1559064), (320, 1559064),
    (321, 1559064), (322, 1559064), (325, 659712), (362, 357948), (379, 1511904), (382, 1511904),
    (385, 1511904), (389, 1511904), (392, 1511904), (393, 1511904), (394, 1511904), (398, 1511904),
    (400, 8188528), (401, 4739288), (402, 1290048), (403, 645024), (404, 4094264), (405, 645024),
    (406, 2580096), (407, 12236736), (408, 7222968), (409, 2209200), (411, 6118368), (412, 1104600),
    (414, 6627600), (415, 9097560), (416, 5038308), (417, 979056), (418, 489528), (419, 4548780),
    (420, 489528), (422, 7045596), (423, 3391656), (424, 21128886), (425, 14308461), (426, 7488036),
    (427, 3744018), (428, 12160110), (429, 5339685), (430, 3191334), (432, 15726816), (433, 9806736),
    (434, 3886656), (435, 1943328), (437, 9415368), (438, 3495288), (439, 3103920), (440, 769224),
    (441, 13479904), (442, 8683280), (443, 3886656), (444, 1943328), (446, 8291912), (447, 3495288),
    (448, 3103920), (449, 769224), (450, 39587328), (451, 29690496), (452, 19793664), (453, 9896832),
    (454, 31296744), (455, 21399912), (456, 23006160), (457, 26645832), (458, 14008224), (459, 8031960),
    (460, 2055696), (462, 8545884), (463, 2569620), (464, 3083544), (465, 1541772), (466, 5302320),
    (467, 4337720), (468, 4337720), (469, 4329492), (470, 4329492), (471, 8667012), (472, 8667012),
    (473, 3013456)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node16_checked : check (⟨[(295, -1)], -1⟩ :: ⟨[(224, 1)], 14⟩ :: rows) node16 = true :=
  by decide +kernel

private def node2 : Refutation 314 :=
  .split 295 0 node3 node16

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node2_checked : check (⟨[(224, 1)], 14⟩ :: rows) node2 = true :=
  Bool.and_eq_true_iff.mpr ⟨node3_checked, node16_checked⟩

private def node17 : Refutation 314 :=
  (.combination [
    (0, 888), (1, 1112), (2, 340), (4, 48), (5, 48), (11, 48),
    (13, 48), (14, 48), (15, 48), (19, 48), (27, 48), (31, 48),
    (32, 48), (34, 96), (35, 96), (38, 48), (41, 48), (48, 96),
    (55, 96), (60, 48), (61, 48), (63, 96), (64, 96), (67, 48),
    (70, 48), (79, 36), (80, 60), (87, 96), (91, 48), (92, 48),
    (93, 96), (94, 96), (97, 48), (100, 48), (109, 96), (118, 96),
    (122, 48), (123, 48), (125, 96), (126, 96), (129, 656), (130, 532),
    (142, 96), (145, 48), (146, 96), (149, 48), (150, 96), (151, 48),
    (154, 48), (163, 48), (166, 48), (167, 48), (170, 48), (171, 96),
    (172, 96), (173, 96), (174, 96), (175, 96), (176, 96), (178, 48),
    (179, 48), (180, 48), (181, 48), (186, 96), (191, 48), (192, 96),
    (196, 48), (197, 96), (198, 48), (199, 48), (201, 3564), (202, 532),
    (204, 454), (205, 408), (206, 8526), (207, 812), (208, 812), (209, 406),
    (210, 9324), (211, 1256), (212, 656), (213, 196), (214, 532), (216, 460),
    (217, 72), (218, 9324), (219, 968), (220, 800), (221, 372), (222, 9036),
    (223, 1256), (224, 944), (225, 256), (226, 10467), (227, 1148), (228, 1079),
    (229, 436), (230, 8148), (231, 960), (232, 876), (233, 312), (235, 54),
    (236, 9804), (237, 1256), (238, 752), (239, 196), (240, 408), (241, 464),
    (242, 6132), (243, 584), (244, 584), (245, 292), (248, 744), (249, 124),
    (250, 276), (252, 46), (256, 384), (258, 64), (264, 336), (267, 56),
    (268, 78), (269, 124), (271, 124), (272, 68), (279, 336), (280, 112),
    (281, 84), (286, 336), (289, 36), (293, 60), (295, 52), (312, 168),
    (313, 135), (314, 180), (316, 168), (317, 96), (318, 48), (319, 48),
    (320, 96), (321, 96), (322, 96), (323, 96), (324, 132), (340, 48),
    (345, 48), (364, 48), (365, 48), (371, 48), (372, 48), (377, 96),
    (378, 96), (379, 48), (380, 96), (381, 96), (382, 48), (383, 96),
    (384, 96), (394, 48), (395, 48), (399, 812), (400, 406), (403, 406),
    (406, 1448), (407, 988), (408, 528), (409, 264), (410, 724), (411, 264),
    (413, 480), (414, 968), (415, 540), (416, 112), (417, 56), (418, 484),
    (419, 56), (421, 224), (423, 2240), (424, 1552), (425, 864), (426, 432),
    (427, 1324), (428, 636), (429, 408), (431, 1700), (432, 1057), (433, 414),
    (434, 207), (436, 988), (437, 345), (438, 276), (440, 1632), (441, 1068),
    (442, 504), (443, 252), (445, 984), (446, 420), (447, 336), (449, 1832),
    (450, 1276), (451, 720), (452, 360), (453, 1108), (454, 552), (455, 384),
    (456, 864), (457, 584), (458, 292), (461, 292), (465, 676), (466, 502),
    (467, 456), (468, 676), (469, 604), (470, 552), (471, 608)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node17_checked : check (⟨[(224, -1)], -15⟩ :: rows) node17 = true :=
  by decide +kernel

private def certificate : Refutation 314 :=
  .split 224 14 node2 node17

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem checked : check (rows) certificate = true :=
  Bool.and_eq_true_iff.mpr ⟨node2_checked, node17_checked⟩

private theorem no_profile (x : Fin 314 → ℤ) (h : ∀ r ∈ rows, lhs x r ≤ r.rhs) : False :=
  false_of_checked x rows certificate checked h

open D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
open Q9DisconnectedRowCatalogue

def layout : Bool → Finset Q9MonochromaticProfiles.Mask
  | false => {11}
  | true => {0, 1, 2, 5, 6, 13, 14}

private def exposures : List (Bool × Q9MonochromaticProfiles.Mask) := [(false, 11), (true, 0), (true, 1), (true, 2), (true, 5), (true, 6), (true, 13), (true, 14)]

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
  .chosenDegree false 0 false,
  .oppositeDegree false 0 true,
  .edgeTarget false 0 0,
  .edgeSource false 0 1,
  .edgeTarget false 0 1,
  .edgeSource false 0 2,
  .edgeSource false 0 3,
  .chosenDegree false 1 false,
  .oppositeDegree false 1 true,
  .oppositeDegree false 1 false,
  .edgeTarget false 1 0,
  .edgeSource false 1 1,
  .edgeTarget false 1 2,
  .edgeSource false 1 3,
  .chosenDegree false 2 false,
  .oppositeDegree false 2 true,
  .edgeSource false 2 0,
  .edgeSource false 2 1,
  .edgeTarget false 2 1,
  .edgeTarget false 2 2,
  .edgeSource false 2 3,
  .chosenDegree false 3 true,
  .chosenDegree false 3 false,
  .oppositeDegree false 3 true,
  .oppositeDegree false 3 false,
  .edgeTarget false 3 0,
  .edgeTarget false 3 1,
  .edgeSource false 3 2,
  .edgeTarget false 3 2,
  .chosenDegree false 4 true,
  .chosenDegree false 4 false,
  .oppositeDegree false 4 true,
  .oppositeDegree false 4 false,
  .edgeTarget false 4 0,
  .edgeTarget false 4 1,
  .edgeTarget false 4 2,
  .edgeSource false 4 3,
  .edgeTarget false 4 3,
  .chosenDegree false 5 true,
  .edgeSource false 5 0,
  .edgeSource false 5 1,
  .edgeTarget false 5 2,
  .edgeSource false 5 3,
  .edgeTarget false 5 3,
  .chosenDegree false 6 true,
  .edgeSource false 6 0,
  .edgeSource false 6 1,
  .edgeTarget false 6 2,
  .edgeSource false 6 3,
  .edgeTarget false 6 3,
  .chosenDegree false 7 true,
  .chosenDegree false 7 false,
  .oppositeDegree false 7 true,
  .oppositeDegree false 7 false,
  .edgeTarget false 7 0,
  .edgeTarget false 7 1,
  .edgeSource false 7 2,
  .edgeSource false 7 3,
  .chosenDegree false 8 true,
  .chosenDegree false 8 false,
  .oppositeDegree false 8 true,
  .oppositeDegree false 8 false,
  .edgeSource false 8 1,
  .edgeSource false 8 2,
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
  .chosenDegree false 12 false,
  .oppositeDegree false 12 true,
  .oppositeDegree false 12 false,
  .edgeSource false 12 0,
  .edgeTarget false 12 0,
  .edgeTarget false 12 1,
  .edgeSource false 12 2,
  .edgeSource false 12 3,
  .edgeTarget false 12 3,
  .chosenDegree false 13 true,
  .oppositeDegree false 13 false,
  .edgeSource false 13 0,
  .edgeSource false 13 1,
  .edgeSource false 13 2,
  .edgeTarget false 13 3,
  .chosenDegree false 14 true,
  .chosenDegree false 14 false,
  .oppositeDegree false 14 true,
  .oppositeDegree false 14 false,
  .edgeSource false 14 0,
  .edgeSource false 14 1,
  .edgeSource false 14 2,
  .edgeTarget false 14 3,
  .chosenDegree false 15 true,
  .chosenDegree false 15 false,
  .oppositeDegree false 15 true,
  .oppositeDegree false 15 false,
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
  .edgeSum true 3 true,
  .edgeSum true 3 false,
  .chosenDegree true 0 true,
  .chosenDegree true 0 false,
  .oppositeDegree true 0 true,
  .oppositeDegree true 0 false,
  .edgeTarget true 0 3,
  .chosenDegree true 1 false,
  .oppositeDegree true 1 true,
  .edgeTarget true 1 1,
  .edgeTarget true 1 3,
  .chosenDegree true 2 false,
  .oppositeDegree true 2 true,
  .edgeTarget true 2 0,
  .edgeTarget true 2 3,
  .chosenDegree true 3 true,
  .chosenDegree true 3 false,
  .oppositeDegree true 3 true,
  .oppositeDegree true 3 false,
  .edgeSource true 3 3,
  .edgeTarget true 3 3,
  .chosenDegree true 4 true,
  .chosenDegree true 4 false,
  .oppositeDegree true 4 true,
  .oppositeDegree true 4 false,
  .chosenDegree true 5 false,
  .oppositeDegree true 5 true,
  .edgeTarget true 5 1,
  .chosenDegree true 6 false,
  .oppositeDegree true 6 true,
  .edgeTarget true 6 0,
  .chosenDegree true 7 true,
  .chosenDegree true 7 false,
  .oppositeDegree true 7 true,
  .oppositeDegree true 7 false,
  .chosenDegree true 8 true,
  .oppositeDegree true 8 false,
  .chosenDegree true 9 true,
  .oppositeDegree true 9 false,
  .chosenDegree true 10 true,
  .oppositeDegree true 10 false,
  .edgeTarget true 10 0,
  .chosenDegree true 11 true,
  .oppositeDegree true 11 false,
  .edgeSource true 11 0,
  .edgeSource true 11 1,
  .edgeSource true 11 2,
  .edgeSource true 11 3,
  .chosenDegree true 12 true,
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
  .exposureLink true 5 0,
  .exposureLink true 5 1,
  .exposureCap true 5,
  .exposureLink true 6 0,
  .exposureCap true 6,
  .exposureLink true 13 2,
  .exposureLink true 13 0,
  .exposureCap true 13,
  .exposureLink true 14 2,
  .exposureLink true 14 1,
  .exposureLink true 14 0,
  .exposureCap true 14,
  .midpointJoint 11 1 3 3 1,
  .midpointJoint 11 2 10 0 3,
  .midpointJoint 11 13 9 1 2,
  .midpointJoint 11 13 15 2 1,
  .midpointJoint 11 14 15 2 0,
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
  .receiver false 12,
  .mixedFiveFree false 12,
  .receiver false 15,
  .exposedForeign false 11 0,
  .edgeOverlap true 0 0,
  .edgeOverlap true 0 1,
  .crossOpposite true 0 3,
  .crossOpposite true 5 1,
  .edgeOverlap true 5 2,
  .crossOpposite true 6 0,
  .edgeOverlap true 6 2,
  .edgeOverlap true 13 3,
  .crossOpposite true 14 0,
  .edgeOverlap true 14 3,
  .mixedFree true 3,
  .mixedFree true 4,
  .mixedFiveOpposite true 4,
  .mixedFree true 7,
  .mixedFiveOpposite true 7,
  .mixedFree true 8,
  .mixedFree true 9,
  .mixedFree true 10,
  .mixedFree true 12,
  .mixedFiveOpposite true 12,
  .mixedFree true 15,
  .chosenLowerMixed false 12,
  .chosenLowerMixed true 3,
  .chosenLowerMixed true 9,
  .chosenLowerMixed true 10,
  .nonneg (.chosen true 11),
  .chosenLowerMixed true 15,
  .nonneg (.opposite false 0),
  .nonneg (.opposite false 1),
  .nonneg (.opposite false 2),
  .nonneg (.opposite false 5),
  .nonneg (.opposite false 6),
  .nonneg (.opposite false 13),
  .nonneg (.opposite false 14),
  .nonneg (.opposite true 11),
  .nonneg (.free false 0),
  .nonneg (.free false 1),
  .nonneg (.free false 2),
  .nonneg (.free false 5),
  .nonneg (.free false 6),
  .nonneg (.free false 13),
  .nonneg (.free false 14),
  .nonneg (.edge false 0 3),
  .nonneg (.edge false 1 3),
  .nonneg (.edge false 2 3),
  .nonneg (.edge false 3 0),
  .nonneg (.edge false 3 1),
  .nonneg (.edge false 3 3),
  .nonneg (.edge false 4 0),
  .nonneg (.edge false 4 1),
  .nonneg (.edge false 4 2),
  .nonneg (.edge false 7 0),
  .nonneg (.edge false 7 1),
  .nonneg (.edge false 7 3),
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
  .nonneg (.edge false 12 2),
  .nonneg (.edge false 13 2),
  .nonneg (.edge false 13 3),
  .nonneg (.edge false 14 2),
  .nonneg (.edge false 14 3),
  .nonneg (.edge false 15 0),
  .nonneg (.edge false 15 1),
  .nonneg (.edge false 15 2),
  .nonneg (.edge true 0 0),
  .nonneg (.edge true 0 1),
  .nonneg (.edge true 3 0),
  .nonneg (.edge true 3 1),
  .nonneg (.edge true 3 2),
  .nonneg (.edge true 3 3),
  .nonneg (.edge true 4 0),
  .nonneg (.edge true 4 1),
  .nonneg (.edge true 4 2),
  .nonneg (.edge true 7 0),
  .nonneg (.edge true 7 1),
  .nonneg (.edge true 7 2),
  .nonneg (.edge true 7 3),
  .nonneg (.edge true 8 0),
  .nonneg (.edge true 8 1),
  .nonneg (.edge true 8 2),
  .nonneg (.edge true 8 3),
  .nonneg (.edge true 9 1),
  .nonneg (.edge true 9 2),
  .nonneg (.edge true 9 3),
  .nonneg (.edge true 10 0),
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
  .nonneg (.mix 3 4 1),
  .nonneg (.mix 4 1 1),
  .nonneg (.mix 4 1 2),
  .nonneg (.mix 4 1 3),
  .nonneg (.mix 4 1 4),
  .nonneg (.mix 4 2 1),
  .nonneg (.mix 4 2 2),
  .nonneg (.mix 4 3 1),
  .nonneg (.mix 4 4 1),
  .nonneg (.mix 7 1 1),
  .nonneg (.mix 7 1 2),
  .nonneg (.mix 7 1 3),
  .nonneg (.mix 7 1 4),
  .nonneg (.mix 7 2 1),
  .nonneg (.mix 7 2 2),
  .nonneg (.mix 7 3 1),
  .nonneg (.mix 7 4 1),
  .nonneg (.mix 7 5 1),
  .nonneg (.mix 8 1 1),
  .nonneg (.mix 8 1 2),
  .nonneg (.mix 8 1 3),
  .nonneg (.mix 8 1 4),
  .nonneg (.mix 8 2 1),
  .nonneg (.mix 8 2 2),
  .nonneg (.mix 8 3 1),
  .nonneg (.mix 8 4 1),
  .nonneg (.mix 9 1 1),
  .nonneg (.mix 9 1 2),
  .nonneg (.mix 9 1 3),
  .nonneg (.mix 9 1 4),
  .nonneg (.mix 9 1 5),
  .nonneg (.mix 9 2 1),
  .nonneg (.mix 9 2 2),
  .nonneg (.mix 9 3 1),
  .nonneg (.mix 9 4 1),
  .nonneg (.mix 10 1 1),
  .nonneg (.mix 10 1 2),
  .nonneg (.mix 10 1 3),
  .nonneg (.mix 10 1 4),
  .nonneg (.mix 10 1 5),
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
  .chosenZero false 13,
  .chosenZero false 14,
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

end Q9DisconnectedEightReplay50
