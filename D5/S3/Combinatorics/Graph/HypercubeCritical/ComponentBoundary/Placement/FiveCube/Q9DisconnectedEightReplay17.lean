/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9DisconnectedEightReplay17
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact integer refutation for a disconnected eight-pure representative. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9IntegerProfileReplay
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9DisconnectedRowCatalogue

-- Generated from disconnected-exact.jsonl line 17 by generate.py.
-- Pure false masks [13] and pure true masks [0, 1, 2, 3, 4, 11, 14].
-- Row comments name the source and its explicit colour, mask and axis arguments.
-- Lean checks the annotations against the exact sparse rows and layout.

/-! Verified row and integer certificates for a transverse orbit representative. -/

set_option autoImplicit false

namespace Q9DisconnectedEightReplay17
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
  -- 4 matrix[5] lower · Q9ProfileRows.edge_sum(false, 2) [equality, right ≤ left]
  ⟨[(98, -1), (102, -1), (106, -1), (110, -1), (114, -1), (118, -1), (122, -1), (126, -1), (130, -1), (134, -1), (138, -1), (142, -1), (146, -1), (150, -1), (154, -1), (158, -1), (224, 1)], 0⟩,
  -- 5 matrix[6] lower · Q9ProfileRows.edge_sum(false, 3) [equality, right ≤ left]
  ⟨[(99, -1), (103, -1), (107, -1), (111, -1), (115, -1), (119, -1), (123, -1), (127, -1), (131, -1), (135, -1), (139, -1), (143, -1), (147, -1), (151, -1), (155, -1), (159, -1), (224, 1)], 0⟩,
  -- 6 matrix[7] lower · Q9ProfileRows.chosen_degree(false, 0) [equality, right ≤ left]
  ⟨[(0, -3), (64, 1), (96, 1), (97, 1), (98, 1), (99, 1)], 0⟩,
  -- 7 matrix[7] upper · Q9ProfileRows.chosen_degree(false, 0) [equality, left ≤ right]
  ⟨[(0, 3), (64, -1), (96, -1), (97, -1), (98, -1), (99, -1)], 0⟩,
  -- 8 matrix[8] upper · Q9ProfileRows.opposite_degree(false, 0) [equality, left ≤ right]
  ⟨[(32, 3), (64, -1), (100, -1), (105, -1), (114, -1), (131, -1)], 0⟩,
  -- 9 matrix[10] upper · Q9ProfileRows.edge_target(false, 0, 0)
  ⟨[(33, -1), (96, 1)], 0⟩,
  -- 10 matrix[14] upper · Q9ProfileRows.edge_target(false, 0, 1)
  ⟨[(34, -1), (97, 1)], 0⟩,
  -- 11 matrix[17] upper · Q9ProfileRows.edge_source(false, 0, 2)
  ⟨[(0, -1), (98, 1)], 0⟩,
  -- 12 matrix[18] upper · Q9ProfileRows.edge_target(false, 0, 2)
  ⟨[(36, -1), (98, 1)], 0⟩,
  -- 13 matrix[21] upper · Q9ProfileRows.edge_source(false, 0, 3)
  ⟨[(0, -1), (99, 1)], 0⟩,
  -- 14 matrix[25] lower · Q9ProfileRows.chosen_degree(false, 1) [equality, right ≤ left]
  ⟨[(1, -3), (65, 1), (100, 1), (101, 1), (102, 1), (103, 1)], 0⟩,
  -- 15 matrix[26] upper · Q9ProfileRows.opposite_degree(false, 1) [equality, left ≤ right]
  ⟨[(33, 3), (65, -1), (96, -1), (109, -1), (118, -1), (135, -1)], 0⟩,
  -- 16 matrix[28] upper · Q9ProfileRows.edge_target(false, 1, 0)
  ⟨[(32, -1), (100, 1)], 0⟩,
  -- 17 matrix[35] upper · Q9ProfileRows.edge_source(false, 1, 2)
  ⟨[(1, -1), (102, 1)], 0⟩,
  -- 18 matrix[39] upper · Q9ProfileRows.edge_source(false, 1, 3)
  ⟨[(1, -1), (103, 1)], 0⟩,
  -- 19 matrix[43] lower · Q9ProfileRows.chosen_degree(false, 2) [equality, right ≤ left]
  ⟨[(2, -3), (66, 1), (104, 1), (105, 1), (106, 1), (107, 1)], 0⟩,
  -- 20 matrix[44] upper · Q9ProfileRows.opposite_degree(false, 2) [equality, left ≤ right]
  ⟨[(34, 3), (66, -1), (97, -1), (108, -1), (122, -1), (139, -1)], 0⟩,
  -- 21 matrix[53] upper · Q9ProfileRows.edge_source(false, 2, 2)
  ⟨[(2, -1), (106, 1)], 0⟩,
  -- 22 matrix[57] upper · Q9ProfileRows.edge_source(false, 2, 3)
  ⟨[(2, -1), (107, 1)], 0⟩,
  -- 23 matrix[61] lower · Q9ProfileRows.chosen_degree(false, 3) [equality, right ≤ left]
  ⟨[(3, -3), (67, 1), (108, 1), (109, 1), (110, 1), (111, 1)], 0⟩,
  -- 24 matrix[62] upper · Q9ProfileRows.opposite_degree(false, 3) [equality, left ≤ right]
  ⟨[(35, 3), (67, -1), (101, -1), (104, -1), (126, -1), (143, -1)], 0⟩,
  -- 25 matrix[64] upper · Q9ProfileRows.edge_target(false, 3, 0)
  ⟨[(34, -1), (108, 1)], 0⟩,
  -- 26 matrix[71] upper · Q9ProfileRows.edge_source(false, 3, 2)
  ⟨[(3, -1), (110, 1)], 0⟩,
  -- 27 matrix[75] upper · Q9ProfileRows.edge_source(false, 3, 3)
  ⟨[(3, -1), (111, 1)], 0⟩,
  -- 28 matrix[76] upper · Q9ProfileRows.edge_target(false, 3, 3)
  ⟨[(43, -1), (111, 1)], 0⟩,
  -- 29 matrix[79] lower · Q9ProfileRows.chosen_degree(false, 4) [equality, right ≤ left]
  ⟨[(4, -3), (68, 1), (112, 1), (113, 1), (114, 1), (115, 1)], 0⟩,
  -- 30 matrix[81] upper · Q9ProfileRows.edge_source(false, 4, 0)
  ⟨[(4, -1), (112, 1)], 0⟩,
  -- 31 matrix[85] upper · Q9ProfileRows.edge_source(false, 4, 1)
  ⟨[(4, -1), (113, 1)], 0⟩,
  -- 32 matrix[90] upper · Q9ProfileRows.edge_target(false, 4, 2)
  ⟨[(32, -1), (114, 1)], 0⟩,
  -- 33 matrix[93] upper · Q9ProfileRows.edge_source(false, 4, 3)
  ⟨[(4, -1), (115, 1)], 0⟩,
  -- 34 matrix[97] lower · Q9ProfileRows.chosen_degree(false, 5) [equality, right ≤ left]
  ⟨[(5, -3), (69, 1), (116, 1), (117, 1), (118, 1), (119, 1)], 0⟩,
  -- 35 matrix[97] upper · Q9ProfileRows.chosen_degree(false, 5) [equality, left ≤ right]
  ⟨[(5, 3), (69, -1), (116, -1), (117, -1), (118, -1), (119, -1)], 0⟩,
  -- 36 matrix[98] lower · Q9ProfileRows.opposite_degree(false, 5) [equality, right ≤ left]
  ⟨[(37, -3), (69, 1), (102, 1), (112, 1), (125, 1), (151, 1)], 0⟩,
  -- 37 matrix[98] upper · Q9ProfileRows.opposite_degree(false, 5) [equality, left ≤ right]
  ⟨[(37, 3), (69, -1), (102, -1), (112, -1), (125, -1), (151, -1)], 0⟩,
  -- 38 matrix[100] upper · Q9ProfileRows.edge_target(false, 5, 0)
  ⟨[(36, -1), (116, 1)], 0⟩,
  -- 39 matrix[108] upper · Q9ProfileRows.edge_target(false, 5, 2)
  ⟨[(33, -1), (118, 1)], 0⟩,
  -- 40 matrix[115] lower · Q9ProfileRows.chosen_degree(false, 6) [equality, right ≤ left]
  ⟨[(6, -3), (70, 1), (120, 1), (121, 1), (122, 1), (123, 1)], 0⟩,
  -- 41 matrix[116] upper · Q9ProfileRows.opposite_degree(false, 6) [equality, left ≤ right]
  ⟨[(38, 3), (70, -1), (106, -1), (113, -1), (124, -1), (155, -1)], 0⟩,
  -- 42 matrix[118] upper · Q9ProfileRows.edge_target(false, 6, 0)
  ⟨[(39, -1), (120, 1)], 0⟩,
  -- 43 matrix[126] upper · Q9ProfileRows.edge_target(false, 6, 2)
  ⟨[(34, -1), (122, 1)], 0⟩,
  -- 44 matrix[130] upper · Q9ProfileRows.edge_target(false, 6, 3)
  ⟨[(46, -1), (123, 1)], 0⟩,
  -- 45 matrix[133] lower · Q9ProfileRows.chosen_degree(false, 7) [equality, right ≤ left]
  ⟨[(7, -3), (71, 1), (124, 1), (125, 1), (126, 1), (127, 1)], 0⟩,
  -- 46 matrix[133] upper · Q9ProfileRows.chosen_degree(false, 7) [equality, left ≤ right]
  ⟨[(7, 3), (71, -1), (124, -1), (125, -1), (126, -1), (127, -1)], 0⟩,
  -- 47 matrix[134] lower · Q9ProfileRows.opposite_degree(false, 7) [equality, right ≤ left]
  ⟨[(39, -3), (71, 1), (110, 1), (117, 1), (120, 1), (159, 1)], 0⟩,
  -- 48 matrix[134] upper · Q9ProfileRows.opposite_degree(false, 7) [equality, left ≤ right]
  ⟨[(39, 3), (71, -1), (110, -1), (117, -1), (120, -1), (159, -1)], 0⟩,
  -- 49 matrix[136] upper · Q9ProfileRows.edge_target(false, 7, 0)
  ⟨[(38, -1), (124, 1)], 0⟩,
  -- 50 matrix[139] upper · Q9ProfileRows.edge_source(false, 7, 1)
  ⟨[(7, -1), (125, 1)], 0⟩,
  -- 51 matrix[144] upper · Q9ProfileRows.edge_target(false, 7, 2)
  ⟨[(35, -1), (126, 1)], 0⟩,
  -- 52 matrix[147] upper · Q9ProfileRows.edge_source(false, 7, 3)
  ⟨[(7, -1), (127, 1)], 0⟩,
  -- 53 matrix[151] lower · Q9ProfileRows.chosen_degree(false, 8) [equality, right ≤ left]
  ⟨[(8, -3), (72, 1), (128, 1), (129, 1), (130, 1), (131, 1)], 0⟩,
  -- 54 matrix[151] upper · Q9ProfileRows.chosen_degree(false, 8) [equality, left ≤ right]
  ⟨[(8, 3), (72, -1), (128, -1), (129, -1), (130, -1), (131, -1)], 0⟩,
  -- 55 matrix[152] upper · Q9ProfileRows.opposite_degree(false, 8) [equality, left ≤ right]
  ⟨[(40, 3), (72, -1), (99, -1), (132, -1), (137, -1), (146, -1)], 0⟩,
  -- 56 matrix[153] upper · Q9ProfileRows.edge_source(false, 8, 0)
  ⟨[(8, -1), (128, 1)], 0⟩,
  -- 57 matrix[157] upper · Q9ProfileRows.edge_source(false, 8, 1)
  ⟨[(8, -1), (129, 1)], 0⟩,
  -- 58 matrix[158] upper · Q9ProfileRows.edge_target(false, 8, 1)
  ⟨[(42, -1), (129, 1)], 0⟩,
  -- 59 matrix[161] upper · Q9ProfileRows.edge_source(false, 8, 2)
  ⟨[(8, -1), (130, 1)], 0⟩,
  -- 60 matrix[166] upper · Q9ProfileRows.edge_target(false, 8, 3)
  ⟨[(32, -1), (131, 1)], 0⟩,
  -- 61 matrix[169] lower · Q9ProfileRows.chosen_degree(false, 9) [equality, right ≤ left]
  ⟨[(9, -3), (73, 1), (132, 1), (133, 1), (134, 1), (135, 1)], 0⟩,
  -- 62 matrix[170] lower · Q9ProfileRows.opposite_degree(false, 9) [equality, right ≤ left]
  ⟨[(41, -3), (73, 1), (103, 1), (128, 1), (141, 1), (150, 1)], 0⟩,
  -- 63 matrix[170] upper · Q9ProfileRows.opposite_degree(false, 9) [equality, left ≤ right]
  ⟨[(41, 3), (73, -1), (103, -1), (128, -1), (141, -1), (150, -1)], 0⟩,
  -- 64 matrix[184] upper · Q9ProfileRows.edge_target(false, 9, 3)
  ⟨[(33, -1), (135, 1)], 0⟩,
  -- 65 matrix[187] lower · Q9ProfileRows.chosen_degree(false, 10) [equality, right ≤ left]
  ⟨[(10, -3), (74, 1), (136, 1), (137, 1), (138, 1), (139, 1)], 0⟩,
  -- 66 matrix[188] upper · Q9ProfileRows.opposite_degree(false, 10) [equality, left ≤ right]
  ⟨[(42, 3), (74, -1), (107, -1), (129, -1), (140, -1), (154, -1)], 0⟩,
  -- 67 matrix[193] upper · Q9ProfileRows.edge_source(false, 10, 1)
  ⟨[(10, -1), (137, 1)], 0⟩,
  -- 68 matrix[198] upper · Q9ProfileRows.edge_target(false, 10, 2)
  ⟨[(46, -1), (138, 1)], 0⟩,
  -- 69 matrix[202] upper · Q9ProfileRows.edge_target(false, 10, 3)
  ⟨[(34, -1), (139, 1)], 0⟩,
  -- 70 matrix[205] lower · Q9ProfileRows.chosen_degree(false, 11) [equality, right ≤ left]
  ⟨[(11, -3), (75, 1), (140, 1), (141, 1), (142, 1), (143, 1)], 0⟩,
  -- 71 matrix[205] upper · Q9ProfileRows.chosen_degree(false, 11) [equality, left ≤ right]
  ⟨[(11, 3), (75, -1), (140, -1), (141, -1), (142, -1), (143, -1)], 0⟩,
  -- 72 matrix[206] upper · Q9ProfileRows.opposite_degree(false, 11) [equality, left ≤ right]
  ⟨[(43, 3), (75, -1), (111, -1), (133, -1), (136, -1), (158, -1)], 0⟩,
  -- 73 matrix[207] upper · Q9ProfileRows.edge_source(false, 11, 0)
  ⟨[(11, -1), (140, 1)], 0⟩,
  -- 74 matrix[211] upper · Q9ProfileRows.edge_source(false, 11, 1)
  ⟨[(11, -1), (141, 1)], 0⟩,
  -- 75 matrix[215] upper · Q9ProfileRows.edge_source(false, 11, 2)
  ⟨[(11, -1), (142, 1)], 0⟩,
  -- 76 matrix[220] upper · Q9ProfileRows.edge_target(false, 11, 3)
  ⟨[(35, -1), (143, 1)], 0⟩,
  -- 77 matrix[223] lower · Q9ProfileRows.chosen_degree(false, 12) [equality, right ≤ left]
  ⟨[(12, -3), (76, 1), (144, 1), (145, 1), (146, 1), (147, 1)], 0⟩,
  -- 78 matrix[223] upper · Q9ProfileRows.chosen_degree(false, 12) [equality, left ≤ right]
  ⟨[(12, 3), (76, -1), (144, -1), (145, -1), (146, -1), (147, -1)], 0⟩,
  -- 79 matrix[224] lower · Q9ProfileRows.opposite_degree(false, 12) [equality, right ≤ left]
  ⟨[(44, -3), (76, 1), (115, 1), (130, 1), (148, 1), (153, 1)], 0⟩,
  -- 80 matrix[224] upper · Q9ProfileRows.opposite_degree(false, 12) [equality, left ≤ right]
  ⟨[(44, 3), (76, -1), (115, -1), (130, -1), (148, -1), (153, -1)], 0⟩,
  -- 81 matrix[233] upper · Q9ProfileRows.edge_source(false, 12, 2)
  ⟨[(12, -1), (146, 1)], 0⟩,
  -- 82 matrix[234] upper · Q9ProfileRows.edge_target(false, 12, 2)
  ⟨[(40, -1), (146, 1)], 0⟩,
  -- 83 matrix[238] upper · Q9ProfileRows.edge_target(false, 12, 3)
  ⟨[(36, -1), (147, 1)], 0⟩,
  -- 84 matrix[241] upper · Q9ProfileRows.chosen_degree(false, 13) [equality, left ≤ right]
  ⟨[(13, 3), (77, -1), (148, -1), (149, -1), (150, -1), (151, -1)], 0⟩,
  -- 85 matrix[242] lower · Q9ProfileRows.opposite_degree(false, 13) [equality, right ≤ left]
  ⟨[(45, -3), (77, 1), (119, 1), (134, 1), (144, 1), (157, 1)], 0⟩,
  -- 86 matrix[244] upper · Q9ProfileRows.edge_target(false, 13, 0)
  ⟨[(44, -1), (148, 1)], 0⟩,
  -- 87 matrix[248] upper · Q9ProfileRows.edge_target(false, 13, 1)
  ⟨[(47, -1), (149, 1)], 0⟩,
  -- 88 matrix[252] upper · Q9ProfileRows.edge_target(false, 13, 2)
  ⟨[(41, -1), (150, 1)], 0⟩,
  -- 89 matrix[256] upper · Q9ProfileRows.edge_target(false, 13, 3)
  ⟨[(37, -1), (151, 1)], 0⟩,
  -- 90 matrix[259] lower · Q9ProfileRows.chosen_degree(false, 14) [equality, right ≤ left]
  ⟨[(14, -3), (78, 1), (152, 1), (153, 1), (154, 1), (155, 1)], 0⟩,
  -- 91 matrix[259] upper · Q9ProfileRows.chosen_degree(false, 14) [equality, left ≤ right]
  ⟨[(14, 3), (78, -1), (152, -1), (153, -1), (154, -1), (155, -1)], 0⟩,
  -- 92 matrix[260] lower · Q9ProfileRows.opposite_degree(false, 14) [equality, right ≤ left]
  ⟨[(46, -3), (78, 1), (123, 1), (138, 1), (145, 1), (156, 1)], 0⟩,
  -- 93 matrix[265] upper · Q9ProfileRows.edge_source(false, 14, 1)
  ⟨[(14, -1), (153, 1)], 0⟩,
  -- 94 matrix[269] upper · Q9ProfileRows.edge_source(false, 14, 2)
  ⟨[(14, -1), (154, 1)], 0⟩,
  -- 95 matrix[273] upper · Q9ProfileRows.edge_source(false, 14, 3)
  ⟨[(14, -1), (155, 1)], 0⟩,
  -- 96 matrix[277] upper · Q9ProfileRows.chosen_degree(false, 15) [equality, left ≤ right]
  ⟨[(15, 3), (79, -1), (156, -1), (157, -1), (158, -1), (159, -1)], 0⟩,
  -- 97 matrix[278] lower · Q9ProfileRows.opposite_degree(false, 15) [equality, right ≤ left]
  ⟨[(47, -3), (79, 1), (127, 1), (142, 1), (149, 1), (152, 1)], 0⟩,
  -- 98 matrix[278] upper · Q9ProfileRows.opposite_degree(false, 15) [equality, left ≤ right]
  ⟨[(47, 3), (79, -1), (127, -1), (142, -1), (149, -1), (152, -1)], 0⟩,
  -- 99 matrix[280] upper · Q9ProfileRows.edge_target(false, 15, 0)
  ⟨[(46, -1), (156, 1)], 0⟩,
  -- 100 matrix[288] upper · Q9ProfileRows.edge_target(false, 15, 2)
  ⟨[(43, -1), (158, 1)], 0⟩,
  -- 101 matrix[292] upper · Q9ProfileRows.edge_target(false, 15, 3)
  ⟨[(39, -1), (159, 1)], 0⟩,
  -- 102 matrix[295] lower · Q9ProfileRows.chosen_sum(true) [equality, right ≤ left]
  ⟨[(16, -1), (17, -1), (18, -1), (19, -1), (20, -1), (21, -1), (22, -1), (23, -1), (24, -1), (25, -1), (26, -1), (27, -1), (28, -1), (29, -1), (30, -1), (31, -1), (225, 3)], 0⟩,
  -- 103 matrix[296] lower · Q9ProfileRows.opposite_sum(true) [equality, right ≤ left]
  ⟨[(48, -1), (49, -1), (50, -1), (51, -1), (52, -1), (53, -1), (54, -1), (55, -1), (56, -1), (57, -1), (58, -1), (59, -1), (60, -1), (61, -1), (62, -1), (63, -1), (225, 3)], 0⟩,
  -- 104 matrix[297] lower · Q9ProfileRows.free_sum(true) [equality, right ≤ left]
  ⟨[(80, -1), (81, -1), (82, -1), (83, -1), (84, -1), (85, -1), (86, -1), (87, -1), (88, -1), (89, -1), (90, -1), (91, -1), (92, -1), (93, -1), (94, -1), (95, -1), (225, 5)], 0⟩,
  -- 105 matrix[298] lower · Q9ProfileRows.edge_sum(true, 0) [equality, right ≤ left]
  ⟨[(160, -1), (164, -1), (168, -1), (172, -1), (176, -1), (180, -1), (184, -1), (188, -1), (192, -1), (196, -1), (200, -1), (204, -1), (208, -1), (212, -1), (216, -1), (220, -1), (225, 1)], 0⟩,
  -- 106 matrix[299] lower · Q9ProfileRows.edge_sum(true, 1) [equality, right ≤ left]
  ⟨[(161, -1), (165, -1), (169, -1), (173, -1), (177, -1), (181, -1), (185, -1), (189, -1), (193, -1), (197, -1), (201, -1), (205, -1), (209, -1), (213, -1), (217, -1), (221, -1), (225, 1)], 0⟩,
  -- 107 matrix[300] upper · Q9ProfileRows.edge_sum(true, 2) [equality, left ≤ right]
  ⟨[(162, 1), (166, 1), (170, 1), (174, 1), (178, 1), (182, 1), (186, 1), (190, 1), (194, 1), (198, 1), (202, 1), (206, 1), (210, 1), (214, 1), (218, 1), (222, 1), (225, -1)], 0⟩,
  -- 108 matrix[301] upper · Q9ProfileRows.edge_sum(true, 3) [equality, left ≤ right]
  ⟨[(163, 1), (167, 1), (171, 1), (175, 1), (179, 1), (183, 1), (187, 1), (191, 1), (195, 1), (199, 1), (203, 1), (207, 1), (211, 1), (215, 1), (219, 1), (223, 1), (225, -1)], 0⟩,
  -- 109 matrix[302] upper · Q9ProfileRows.chosen_degree(true, 0) [equality, left ≤ right]
  ⟨[(16, 3), (80, -1), (160, -1), (161, -1), (162, -1), (163, -1)], 0⟩,
  -- 110 matrix[303] lower · Q9ProfileRows.opposite_degree(true, 0) [equality, right ≤ left]
  ⟨[(48, -3), (80, 1), (164, 1), (169, 1), (178, 1), (195, 1)], 0⟩,
  -- 111 matrix[313] upper · Q9ProfileRows.edge_target(true, 0, 2)
  ⟨[(52, -1), (162, 1)], 0⟩,
  -- 112 matrix[317] upper · Q9ProfileRows.edge_target(true, 0, 3)
  ⟨[(56, -1), (163, 1)], 0⟩,
  -- 113 matrix[320] upper · Q9ProfileRows.chosen_degree(true, 1) [equality, left ≤ right]
  ⟨[(17, 3), (81, -1), (164, -1), (165, -1), (166, -1), (167, -1)], 0⟩,
  -- 114 matrix[321] lower · Q9ProfileRows.opposite_degree(true, 1) [equality, right ≤ left]
  ⟨[(49, -3), (81, 1), (160, 1), (173, 1), (182, 1), (199, 1)], 0⟩,
  -- 115 matrix[331] upper · Q9ProfileRows.edge_target(true, 1, 2)
  ⟨[(53, -1), (166, 1)], 0⟩,
  -- 116 matrix[335] upper · Q9ProfileRows.edge_target(true, 1, 3)
  ⟨[(57, -1), (167, 1)], 0⟩,
  -- 117 matrix[338] upper · Q9ProfileRows.chosen_degree(true, 2) [equality, left ≤ right]
  ⟨[(18, 3), (82, -1), (168, -1), (169, -1), (170, -1), (171, -1)], 0⟩,
  -- 118 matrix[339] lower · Q9ProfileRows.opposite_degree(true, 2) [equality, right ≤ left]
  ⟨[(50, -3), (82, 1), (161, 1), (172, 1), (186, 1), (203, 1)], 0⟩,
  -- 119 matrix[349] upper · Q9ProfileRows.edge_target(true, 2, 2)
  ⟨[(54, -1), (170, 1)], 0⟩,
  -- 120 matrix[353] upper · Q9ProfileRows.edge_target(true, 2, 3)
  ⟨[(58, -1), (171, 1)], 0⟩,
  -- 121 matrix[356] upper · Q9ProfileRows.chosen_degree(true, 3) [equality, left ≤ right]
  ⟨[(19, 3), (83, -1), (172, -1), (173, -1), (174, -1), (175, -1)], 0⟩,
  -- 122 matrix[357] lower · Q9ProfileRows.opposite_degree(true, 3) [equality, right ≤ left]
  ⟨[(51, -3), (83, 1), (165, 1), (168, 1), (190, 1), (207, 1)], 0⟩,
  -- 123 matrix[367] upper · Q9ProfileRows.edge_target(true, 3, 2)
  ⟨[(55, -1), (174, 1)], 0⟩,
  -- 124 matrix[371] upper · Q9ProfileRows.edge_target(true, 3, 3)
  ⟨[(59, -1), (175, 1)], 0⟩,
  -- 125 matrix[374] upper · Q9ProfileRows.chosen_degree(true, 4) [equality, left ≤ right]
  ⟨[(20, 3), (84, -1), (176, -1), (177, -1), (178, -1), (179, -1)], 0⟩,
  -- 126 matrix[375] lower · Q9ProfileRows.opposite_degree(true, 4) [equality, right ≤ left]
  ⟨[(52, -3), (84, 1), (162, 1), (180, 1), (185, 1), (211, 1)], 0⟩,
  -- 127 matrix[377] upper · Q9ProfileRows.edge_target(true, 4, 0)
  ⟨[(53, -1), (176, 1)], 0⟩,
  -- 128 matrix[381] upper · Q9ProfileRows.edge_target(true, 4, 1)
  ⟨[(54, -1), (177, 1)], 0⟩,
  -- 129 matrix[389] upper · Q9ProfileRows.edge_target(true, 4, 3)
  ⟨[(60, -1), (179, 1)], 0⟩,
  -- 130 matrix[392] lower · Q9ProfileRows.chosen_degree(true, 5) [equality, right ≤ left]
  ⟨[(21, -3), (85, 1), (180, 1), (181, 1), (182, 1), (183, 1)], 0⟩,
  -- 131 matrix[392] upper · Q9ProfileRows.chosen_degree(true, 5) [equality, left ≤ right]
  ⟨[(21, 3), (85, -1), (180, -1), (181, -1), (182, -1), (183, -1)], 0⟩,
  -- 132 matrix[393] lower · Q9ProfileRows.opposite_degree(true, 5) [equality, right ≤ left]
  ⟨[(53, -3), (85, 1), (166, 1), (176, 1), (189, 1), (215, 1)], 0⟩,
  -- 133 matrix[393] upper · Q9ProfileRows.opposite_degree(true, 5) [equality, left ≤ right]
  ⟨[(53, 3), (85, -1), (166, -1), (176, -1), (189, -1), (215, -1)], 0⟩,
  -- 134 matrix[398] upper · Q9ProfileRows.edge_source(true, 5, 1)
  ⟨[(21, -1), (181, 1)], 0⟩,
  -- 135 matrix[410] lower · Q9ProfileRows.chosen_degree(true, 6) [equality, right ≤ left]
  ⟨[(22, -3), (86, 1), (184, 1), (185, 1), (186, 1), (187, 1)], 0⟩,
  -- 136 matrix[410] upper · Q9ProfileRows.chosen_degree(true, 6) [equality, left ≤ right]
  ⟨[(22, 3), (86, -1), (184, -1), (185, -1), (186, -1), (187, -1)], 0⟩,
  -- 137 matrix[411] lower · Q9ProfileRows.opposite_degree(true, 6) [equality, right ≤ left]
  ⟨[(54, -3), (86, 1), (170, 1), (177, 1), (188, 1), (219, 1)], 0⟩,
  -- 138 matrix[412] upper · Q9ProfileRows.edge_source(true, 6, 0)
  ⟨[(22, -1), (184, 1)], 0⟩,
  -- 139 matrix[428] lower · Q9ProfileRows.chosen_degree(true, 7) [equality, right ≤ left]
  ⟨[(23, -3), (87, 1), (188, 1), (189, 1), (190, 1), (191, 1)], 0⟩,
  -- 140 matrix[428] upper · Q9ProfileRows.chosen_degree(true, 7) [equality, left ≤ right]
  ⟨[(23, 3), (87, -1), (188, -1), (189, -1), (190, -1), (191, -1)], 0⟩,
  -- 141 matrix[429] upper · Q9ProfileRows.opposite_degree(true, 7) [equality, left ≤ right]
  ⟨[(55, 3), (87, -1), (174, -1), (181, -1), (184, -1), (223, -1)], 0⟩,
  -- 142 matrix[446] lower · Q9ProfileRows.chosen_degree(true, 8) [equality, right ≤ left]
  ⟨[(24, -3), (88, 1), (192, 1), (193, 1), (194, 1), (195, 1)], 0⟩,
  -- 143 matrix[446] upper · Q9ProfileRows.chosen_degree(true, 8) [equality, left ≤ right]
  ⟨[(24, 3), (88, -1), (192, -1), (193, -1), (194, -1), (195, -1)], 0⟩,
  -- 144 matrix[447] lower · Q9ProfileRows.opposite_degree(true, 8) [equality, right ≤ left]
  ⟨[(56, -3), (88, 1), (163, 1), (196, 1), (201, 1), (210, 1)], 0⟩,
  -- 145 matrix[447] upper · Q9ProfileRows.opposite_degree(true, 8) [equality, left ≤ right]
  ⟨[(56, 3), (88, -1), (163, -1), (196, -1), (201, -1), (210, -1)], 0⟩,
  -- 146 matrix[464] lower · Q9ProfileRows.chosen_degree(true, 9) [equality, right ≤ left]
  ⟨[(25, -3), (89, 1), (196, 1), (197, 1), (198, 1), (199, 1)], 0⟩,
  -- 147 matrix[464] upper · Q9ProfileRows.chosen_degree(true, 9) [equality, left ≤ right]
  ⟨[(25, 3), (89, -1), (196, -1), (197, -1), (198, -1), (199, -1)], 0⟩,
  -- 148 matrix[465] lower · Q9ProfileRows.opposite_degree(true, 9) [equality, right ≤ left]
  ⟨[(57, -3), (89, 1), (167, 1), (192, 1), (205, 1), (214, 1)], 0⟩,
  -- 149 matrix[465] upper · Q9ProfileRows.opposite_degree(true, 9) [equality, left ≤ right]
  ⟨[(57, 3), (89, -1), (167, -1), (192, -1), (205, -1), (214, -1)], 0⟩,
  -- 150 matrix[482] lower · Q9ProfileRows.chosen_degree(true, 10) [equality, right ≤ left]
  ⟨[(26, -3), (90, 1), (200, 1), (201, 1), (202, 1), (203, 1)], 0⟩,
  -- 151 matrix[482] upper · Q9ProfileRows.chosen_degree(true, 10) [equality, left ≤ right]
  ⟨[(26, 3), (90, -1), (200, -1), (201, -1), (202, -1), (203, -1)], 0⟩,
  -- 152 matrix[483] lower · Q9ProfileRows.opposite_degree(true, 10) [equality, right ≤ left]
  ⟨[(58, -3), (90, 1), (171, 1), (193, 1), (204, 1), (218, 1)], 0⟩,
  -- 153 matrix[488] upper · Q9ProfileRows.edge_source(true, 10, 1)
  ⟨[(26, -1), (201, 1)], 0⟩,
  -- 154 matrix[489] upper · Q9ProfileRows.edge_target(true, 10, 1)
  ⟨[(56, -1), (201, 1)], 0⟩,
  -- 155 matrix[500] lower · Q9ProfileRows.chosen_degree(true, 11) [equality, right ≤ left]
  ⟨[(27, -3), (91, 1), (204, 1), (205, 1), (206, 1), (207, 1)], 0⟩,
  -- 156 matrix[500] upper · Q9ProfileRows.chosen_degree(true, 11) [equality, left ≤ right]
  ⟨[(27, 3), (91, -1), (204, -1), (205, -1), (206, -1), (207, -1)], 0⟩,
  -- 157 matrix[501] lower · Q9ProfileRows.opposite_degree(true, 11) [equality, right ≤ left]
  ⟨[(59, -3), (91, 1), (175, 1), (197, 1), (200, 1), (222, 1)], 0⟩,
  -- 158 matrix[507] upper · Q9ProfileRows.edge_target(true, 11, 1)
  ⟨[(57, -1), (205, 1)], 0⟩,
  -- 159 matrix[511] upper · Q9ProfileRows.edge_target(true, 11, 2)
  ⟨[(63, -1), (206, 1)], 0⟩,
  -- 160 matrix[518] lower · Q9ProfileRows.chosen_degree(true, 12) [equality, right ≤ left]
  ⟨[(28, -3), (92, 1), (208, 1), (209, 1), (210, 1), (211, 1)], 0⟩,
  -- 161 matrix[519] upper · Q9ProfileRows.opposite_degree(true, 12) [equality, left ≤ right]
  ⟨[(60, 3), (92, -1), (179, -1), (194, -1), (212, -1), (217, -1)], 0⟩,
  -- 162 matrix[521] upper · Q9ProfileRows.edge_target(true, 12, 0)
  ⟨[(61, -1), (208, 1)], 0⟩,
  -- 163 matrix[536] lower · Q9ProfileRows.chosen_degree(true, 13) [equality, right ≤ left]
  ⟨[(29, -3), (93, 1), (212, 1), (213, 1), (214, 1), (215, 1)], 0⟩,
  -- 164 matrix[537] upper · Q9ProfileRows.opposite_degree(true, 13) [equality, left ≤ right]
  ⟨[(61, 3), (93, -1), (183, -1), (198, -1), (208, -1), (221, -1)], 0⟩,
  -- 165 matrix[538] upper · Q9ProfileRows.edge_source(true, 13, 0)
  ⟨[(29, -1), (212, 1)], 0⟩,
  -- 166 matrix[542] upper · Q9ProfileRows.edge_source(true, 13, 1)
  ⟨[(29, -1), (213, 1)], 0⟩,
  -- 167 matrix[554] lower · Q9ProfileRows.chosen_degree(true, 14) [equality, right ≤ left]
  ⟨[(30, -3), (94, 1), (216, 1), (217, 1), (218, 1), (219, 1)], 0⟩,
  -- 168 matrix[554] upper · Q9ProfileRows.chosen_degree(true, 14) [equality, left ≤ right]
  ⟨[(30, 3), (94, -1), (216, -1), (217, -1), (218, -1), (219, -1)], 0⟩,
  -- 169 matrix[555] lower · Q9ProfileRows.opposite_degree(true, 14) [equality, right ≤ left]
  ⟨[(62, -3), (94, 1), (187, 1), (202, 1), (209, 1), (220, 1)], 0⟩,
  -- 170 matrix[557] upper · Q9ProfileRows.edge_target(true, 14, 0)
  ⟨[(63, -1), (216, 1)], 0⟩,
  -- 171 matrix[561] upper · Q9ProfileRows.edge_target(true, 14, 1)
  ⟨[(60, -1), (217, 1)], 0⟩,
  -- 172 matrix[572] lower · Q9ProfileRows.chosen_degree(true, 15) [equality, right ≤ left]
  ⟨[(31, -3), (95, 1), (220, 1), (221, 1), (222, 1), (223, 1)], 0⟩,
  -- 173 matrix[573] upper · Q9ProfileRows.opposite_degree(true, 15) [equality, left ≤ right]
  ⟨[(63, 3), (95, -1), (191, -1), (206, -1), (213, -1), (216, -1)], 0⟩,
  -- 174 matrix[579] upper · Q9ProfileRows.edge_target(true, 15, 1)
  ⟨[(61, -1), (221, 1)], 0⟩,
  -- 175 matrix[590] lower · Q9ProfileRows.direction_sum() [equality, right ≤ left]
  ⟨[(224, -1), (225, -1)], -43⟩,
  -- 176 matrix[591] upper · Q9ProfileRows.total_cap(0)
  ⟨[(0, 1), (16, 1), (32, 1), (48, 1)], 17⟩,
  -- 177 matrix[594] upper · Q9ProfileRows.total_cap(1)
  ⟨[(1, 1), (17, 1), (33, 1), (49, 1)], 17⟩,
  -- 178 matrix[597] upper · Q9ProfileRows.total_cap(2)
  ⟨[(2, 1), (18, 1), (34, 1), (50, 1)], 17⟩,
  -- 179 matrix[600] upper · Q9ProfileRows.total_cap(3)
  ⟨[(3, 1), (19, 1), (35, 1), (51, 1)], 17⟩,
  -- 180 matrix[603] upper · Q9ProfileRows.total_cap(4)
  ⟨[(4, 1), (20, 1), (36, 1), (52, 1)], 17⟩,
  -- 181 matrix[607] upper · Q9ProfileRows.mixed_one_hot(5) [equality, left ≤ right]
  ⟨[(226, 1), (227, 1), (228, 1), (229, 1), (230, 1), (231, 1), (232, 1), (233, 1), (234, 1), (235, 1)], 1⟩,
  -- 182 matrix[608] upper · Q9ProfileRows.mixed_chosen(false, 5) [equality, left ≤ right]
  ⟨[(5, 1), (226, -1), (227, -1), (228, -1), (229, -1), (230, -1), (231, -2), (232, -2), (233, -3), (234, -4), (235, -5)], 0⟩,
  -- 183 matrix[609] upper · Q9ProfileRows.mixed_chosen(true, 5) [equality, left ≤ right]
  ⟨[(21, 1), (226, -1), (227, -2), (228, -3), (229, -4), (230, -5), (231, -1), (232, -2), (233, -1), (234, -1), (235, -1)], 0⟩,
  -- 184 matrix[610] upper · Q9ProfileRows.mixed_opposite_cap(5)
  ⟨[(37, 1), (53, 1), (226, -15), (227, -14), (228, -13), (229, -11), (230, -9), (231, -14), (232, -13), (233, -13), (234, -11), (235, -9)], 0⟩,
  -- 185 matrix[612] upper · Q9ProfileRows.mixed_one_hot(6) [equality, left ≤ right]
  ⟨[(236, 1), (237, 1), (238, 1), (239, 1), (240, 1), (241, 1), (242, 1), (243, 1), (244, 1), (245, 1)], 1⟩,
  -- 186 matrix[613] upper · Q9ProfileRows.mixed_chosen(false, 6) [equality, left ≤ right]
  ⟨[(6, 1), (236, -1), (237, -1), (238, -1), (239, -1), (240, -1), (241, -2), (242, -2), (243, -3), (244, -4), (245, -5)], 0⟩,
  -- 187 matrix[614] upper · Q9ProfileRows.mixed_chosen(true, 6) [equality, left ≤ right]
  ⟨[(22, 1), (236, -1), (237, -2), (238, -3), (239, -4), (240, -5), (241, -1), (242, -2), (243, -1), (244, -1), (245, -1)], 0⟩,
  -- 188 matrix[615] upper · Q9ProfileRows.mixed_opposite_cap(6)
  ⟨[(38, 1), (54, 1), (236, -15), (237, -14), (238, -13), (239, -11), (240, -9), (241, -14), (242, -13), (243, -13), (244, -11), (245, -9)], 0⟩,
  -- 189 matrix[617] upper · Q9ProfileRows.mixed_one_hot(7) [equality, left ≤ right]
  ⟨[(246, 1), (247, 1), (248, 1), (249, 1), (250, 1), (251, 1), (252, 1), (253, 1), (254, 1), (255, 1)], 1⟩,
  -- 190 matrix[618] upper · Q9ProfileRows.mixed_chosen(false, 7) [equality, left ≤ right]
  ⟨[(7, 1), (246, -1), (247, -1), (248, -1), (249, -1), (250, -1), (251, -2), (252, -2), (253, -3), (254, -4), (255, -5)], 0⟩,
  -- 191 matrix[619] upper · Q9ProfileRows.mixed_chosen(true, 7) [equality, left ≤ right]
  ⟨[(23, 1), (246, -1), (247, -2), (248, -3), (249, -4), (250, -5), (251, -1), (252, -2), (253, -1), (254, -1), (255, -1)], 0⟩,
  -- 192 matrix[620] upper · Q9ProfileRows.mixed_opposite_cap(7)
  ⟨[(39, 1), (55, 1), (246, -15), (247, -14), (248, -13), (249, -11), (250, -9), (251, -14), (252, -13), (253, -13), (254, -11), (255, -9)], 0⟩,
  -- 193 matrix[622] upper · Q9ProfileRows.mixed_one_hot(8) [equality, left ≤ right]
  ⟨[(256, 1), (257, 1), (258, 1), (259, 1), (260, 1), (261, 1), (262, 1), (263, 1), (264, 1), (265, 1)], 1⟩,
  -- 194 matrix[623] upper · Q9ProfileRows.mixed_chosen(false, 8) [equality, left ≤ right]
  ⟨[(8, 1), (256, -1), (257, -1), (258, -1), (259, -1), (260, -1), (261, -2), (262, -2), (263, -3), (264, -4), (265, -5)], 0⟩,
  -- 195 matrix[624] upper · Q9ProfileRows.mixed_chosen(true, 8) [equality, left ≤ right]
  ⟨[(24, 1), (256, -1), (257, -2), (258, -3), (259, -4), (260, -5), (261, -1), (262, -2), (263, -1), (264, -1), (265, -1)], 0⟩,
  -- 196 matrix[625] upper · Q9ProfileRows.mixed_opposite_cap(8)
  ⟨[(40, 1), (56, 1), (256, -15), (257, -14), (258, -13), (259, -11), (260, -9), (261, -14), (262, -13), (263, -13), (264, -11), (265, -9)], 0⟩,
  -- 197 matrix[627] upper · Q9ProfileRows.mixed_one_hot(9) [equality, left ≤ right]
  ⟨[(266, 1), (267, 1), (268, 1), (269, 1), (270, 1), (271, 1), (272, 1), (273, 1), (274, 1), (275, 1)], 1⟩,
  -- 198 matrix[628] upper · Q9ProfileRows.mixed_chosen(false, 9) [equality, left ≤ right]
  ⟨[(9, 1), (266, -1), (267, -1), (268, -1), (269, -1), (270, -1), (271, -2), (272, -2), (273, -3), (274, -4), (275, -5)], 0⟩,
  -- 199 matrix[629] upper · Q9ProfileRows.mixed_chosen(true, 9) [equality, left ≤ right]
  ⟨[(25, 1), (266, -1), (267, -2), (268, -3), (269, -4), (270, -5), (271, -1), (272, -2), (273, -1), (274, -1), (275, -1)], 0⟩,
  -- 200 matrix[630] upper · Q9ProfileRows.mixed_opposite_cap(9)
  ⟨[(41, 1), (57, 1), (266, -15), (267, -14), (268, -13), (269, -11), (270, -9), (271, -14), (272, -13), (273, -13), (274, -11), (275, -9)], 0⟩,
  -- 201 matrix[632] upper · Q9ProfileRows.mixed_one_hot(10) [equality, left ≤ right]
  ⟨[(276, 1), (277, 1), (278, 1), (279, 1), (280, 1), (281, 1), (282, 1), (283, 1), (284, 1), (285, 1)], 1⟩,
  -- 202 matrix[633] upper · Q9ProfileRows.mixed_chosen(false, 10) [equality, left ≤ right]
  ⟨[(10, 1), (276, -1), (277, -1), (278, -1), (279, -1), (280, -1), (281, -2), (282, -2), (283, -3), (284, -4), (285, -5)], 0⟩,
  -- 203 matrix[634] upper · Q9ProfileRows.mixed_chosen(true, 10) [equality, left ≤ right]
  ⟨[(26, 1), (276, -1), (277, -2), (278, -3), (279, -4), (280, -5), (281, -1), (282, -2), (283, -1), (284, -1), (285, -1)], 0⟩,
  -- 204 matrix[635] upper · Q9ProfileRows.mixed_opposite_cap(10)
  ⟨[(42, 1), (58, 1), (276, -15), (277, -14), (278, -13), (279, -11), (280, -9), (281, -14), (282, -13), (283, -13), (284, -11), (285, -9)], 0⟩,
  -- 205 matrix[636] upper · Q9ProfileRows.total_cap(11)
  ⟨[(11, 1), (27, 1), (43, 1), (59, 1)], 17⟩,
  -- 206 matrix[640] upper · Q9ProfileRows.mixed_one_hot(12) [equality, left ≤ right]
  ⟨[(286, 1), (287, 1), (288, 1), (289, 1), (290, 1), (291, 1), (292, 1), (293, 1), (294, 1), (295, 1)], 1⟩,
  -- 207 matrix[641] upper · Q9ProfileRows.mixed_chosen(false, 12) [equality, left ≤ right]
  ⟨[(12, 1), (286, -1), (287, -1), (288, -1), (289, -1), (290, -1), (291, -2), (292, -2), (293, -3), (294, -4), (295, -5)], 0⟩,
  -- 208 matrix[642] upper · Q9ProfileRows.mixed_chosen(true, 12) [equality, left ≤ right]
  ⟨[(28, 1), (286, -1), (287, -2), (288, -3), (289, -4), (290, -5), (291, -1), (292, -2), (293, -1), (294, -1), (295, -1)], 0⟩,
  -- 209 matrix[643] upper · Q9ProfileRows.mixed_opposite_cap(12)
  ⟨[(44, 1), (60, 1), (286, -15), (287, -14), (288, -13), (289, -11), (290, -9), (291, -14), (292, -13), (293, -13), (294, -11), (295, -9)], 0⟩,
  -- 210 matrix[644] upper · Q9ProfileRows.total_cap(13)
  ⟨[(13, 1), (29, 1), (45, 1), (61, 1)], 17⟩,
  -- 211 matrix[647] upper · Q9ProfileRows.total_cap(14)
  ⟨[(14, 1), (30, 1), (46, 1), (62, 1)], 17⟩,
  -- 212 matrix[651] upper · Q9ProfileRows.mixed_one_hot(15) [equality, left ≤ right]
  ⟨[(296, 1), (297, 1), (298, 1), (299, 1), (300, 1), (301, 1), (302, 1), (303, 1), (304, 1), (305, 1)], 1⟩,
  -- 213 matrix[652] upper · Q9ProfileRows.mixed_chosen(false, 15) [equality, left ≤ right]
  ⟨[(15, 1), (296, -1), (297, -1), (298, -1), (299, -1), (300, -1), (301, -2), (302, -2), (303, -3), (304, -4), (305, -5)], 0⟩,
  -- 214 matrix[653] upper · Q9ProfileRows.mixed_chosen(true, 15) [equality, left ≤ right]
  ⟨[(31, 1), (296, -1), (297, -2), (298, -3), (299, -4), (300, -5), (301, -1), (302, -2), (303, -1), (304, -1), (305, -1)], 0⟩,
  -- 215 matrix[654] upper · Q9ProfileRows.mixed_opposite_cap(15)
  ⟨[(47, 1), (63, 1), (296, -15), (297, -14), (298, -13), (299, -11), (300, -9), (301, -14), (302, -13), (303, -13), (304, -11), (305, -9)], 0⟩,
  -- 216 matrix[660] upper · Q9ProfileRows.exposure_link(true, 0, 3)
  ⟨[(265, 1), (307, -1)], 0⟩,
  -- 217 matrix[661] upper · Q9ProfileRows.exposure_cap(true, 0)
  ⟨[(16, 1), (307, 6)], 14⟩,
  -- 218 matrix[668] upper · Q9ProfileRows.exposure_link(true, 3, 2)
  ⟨[(255, 1), (310, -1)], 0⟩,
  -- 219 matrix[669] upper · Q9ProfileRows.exposure_cap(true, 3)
  ⟨[(19, 1), (310, 6)], 14⟩,
  -- 220 matrix[670] upper · Q9ProfileRows.exposure_link(true, 4, 3)
  ⟨[(295, 1), (311, -1)], 0⟩,
  -- 221 matrix[671] upper · Q9ProfileRows.exposure_link(true, 4, 0)
  ⟨[(235, 1), (311, -1)], 0⟩,
  -- 222 matrix[673] upper · Q9ProfileRows.exposure_cap(true, 4)
  ⟨[(20, 1), (311, 6)], 14⟩,
  -- 223 matrix[674] upper · Q9ProfileRows.exposure_link(true, 11, 1)
  ⟨[(275, 1), (312, -1)], 0⟩,
  -- 224 matrix[676] upper · Q9ProfileRows.exposure_link(true, 11, 2)
  ⟨[(305, 1), (312, -1)], 0⟩,
  -- 225 matrix[677] upper · Q9ProfileRows.exposure_cap(true, 11)
  ⟨[(27, 1), (312, 6)], 14⟩,
  -- 226 matrix[681] upper · Q9ProfileRows.exposure_link(true, 14, 0)
  ⟨[(305, 1), (313, -1)], 0⟩,
  -- 227 matrix[682] upper · Q9ProfileRows.exposure_cap(true, 14)
  ⟨[(30, 1), (313, 6)], 14⟩,
  -- 228 matrix[693] upper · Q9ProfileRows.midpoint_caps.2(13, 4, 12, 0, 3)
  ⟨[(4, 2), (12, 2), (13, 2), (20, 2), (28, 2), (29, 2), (36, 1), (44, 1), (45, 1), (52, 1), (60, 1), (61, 1)], 76⟩,
  -- 229 matrix[696] upper · Q9ProfileRows.midpoint_caps.2(13, 11, 15, 1, 2)
  ⟨[(11, 2), (13, 2), (15, 2), (27, 2), (29, 2), (31, 2), (43, 1), (45, 1), (47, 1), (59, 1), (61, 1), (63, 1)], 76⟩,
  -- 230 matrix[698] upper · Q9ProfileRows.midpoint_caps.2(13, 14, 15, 1, 0)
  ⟨[(13, 2), (14, 2), (15, 2), (29, 2), (30, 2), (31, 2), (45, 1), (46, 1), (47, 1), (61, 1), (62, 1), (63, 1)], 76⟩,
  -- 231 matrix[857] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 13, 0)
  ⟨[(13, 1), (60, 1)], 16⟩,
  -- 232 matrix[860] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 13, 1)
  ⟨[(13, 1), (63, 1)], 16⟩,
  -- 233 matrix[863] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 13, 2)
  ⟨[(13, 1), (57, 1)], 16⟩,
  -- 234 matrix[866] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 13, 3)
  ⟨[(13, 1), (53, 1)], 16⟩,
  -- 235 matrix[892] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 5)
  ⟨[(53, 1), (226, -9), (227, -9), (228, -9), (229, -9), (230, -9), (231, -8), (232, -8), (233, -7), (234, -3), (235, -3)], 0⟩,
  -- 236 matrix[896] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 6)
  ⟨[(54, 1), (236, -9), (237, -9), (238, -9), (239, -9), (240, -9), (241, -8), (242, -8), (243, -7), (244, -3), (245, -3)], 0⟩,
  -- 237 matrix[900] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 7)
  ⟨[(55, 1), (246, -9), (247, -9), (248, -9), (249, -9), (250, -9), (251, -8), (252, -8), (253, -7), (254, -3), (255, -3)], 0⟩,
  -- 238 matrix[904] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 8)
  ⟨[(56, 1), (256, -9), (257, -9), (258, -9), (259, -9), (260, -9), (261, -8), (262, -8), (263, -7), (264, -3), (265, -3)], 0⟩,
  -- 239 matrix[908] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 9)
  ⟨[(57, 1), (266, -9), (267, -9), (268, -9), (269, -9), (270, -9), (271, -8), (272, -8), (273, -7), (274, -3), (275, -3)], 0⟩,
  -- 240 matrix[910] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 9)
  ⟨[(41, 2), (73, -1), (275, 32)], 32⟩,
  -- 241 matrix[912] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 10)
  ⟨[(58, 1), (276, -9), (277, -9), (278, -9), (279, -9), (280, -9), (281, -8), (282, -8), (283, -7), (284, -3), (285, -3)], 0⟩,
  -- 242 matrix[916] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 12)
  ⟨[(60, 1), (286, -9), (287, -9), (288, -9), (289, -9), (290, -9), (291, -8), (292, -8), (293, -7), (294, -3), (295, -3)], 0⟩,
  -- 243 matrix[920] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 15)
  ⟨[(63, 1), (296, -9), (297, -9), (298, -9), (299, -9), (300, -9), (301, -8), (302, -8), (303, -7), (304, -3), (305, -3)], 0⟩,
  -- 244 matrix[924] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.2(false, 13, 0)
  ⟨[(13, 2), (45, 1), (61, 2)], 29⟩,
  -- 245 matrix[979] upper · Q9ProfileRows.edge_overlap(true, 4, 2)
  ⟨[(20, 1), (48, 1), (178, -1)], 16⟩,
  -- 246 matrix[984] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 4, 3)
  ⟨[(20, 1), (44, 1)], 16⟩,
  -- 247 matrix[1065] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 11, 2)
  ⟨[(27, 1), (47, 1)], 16⟩,
  -- 248 matrix[1066] upper · Q9ProfileRows.edge_overlap(true, 11, 3)
  ⟨[(27, 1), (51, 1), (207, -1)], 16⟩,
  -- 249 matrix[1095] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 14, 0)
  ⟨[(30, 1), (47, 1)], 16⟩,
  -- 250 matrix[1099] upper · Q9ProfileRows.edge_overlap(true, 14, 2)
  ⟨[(30, 1), (58, 1), (218, -1)], 16⟩,
  -- 251 matrix[1102] upper · Q9ProfileRows.edge_overlap(true, 14, 3)
  ⟨[(30, 1), (54, 1), (219, -1)], 16⟩,
  -- 252 matrix[1124] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 6)
  ⟨[(54, 2), (86, -1), (240, 32)], 32⟩,
  -- 253 matrix[1125] upper · Q9ProfileRows.mixed_free_selector(true, 7)
  ⟨[(23, -3), (87, 1), (250, 3)], 0⟩,
  -- 254 matrix[1129] upper · Q9ProfileRows.mixed_free_selector(true, 8)
  ⟨[(24, -3), (88, 1), (260, 3)], 0⟩,
  -- 255 matrix[1137] upper · Q9ProfileRows.mixed_free_selector(true, 10)
  ⟨[(26, -3), (90, 1), (280, 3)], 0⟩,
  -- 256 matrix[1140] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 10)
  ⟨[(58, 2), (90, -1), (280, 32)], 32⟩,
  -- 257 matrix[1141] upper · Q9ProfileRows.mixed_free_selector(true, 12)
  ⟨[(28, -3), (92, 1), (290, 3)], 0⟩,
  -- 258 matrix[1145] upper · Q9ProfileRows.mixed_free_selector(true, 15)
  ⟨[(31, -3), (95, 1), (300, 3)], 0⟩,
  -- 259 matrix[1149] upper · Q9ProfileRows.opposite_zero_of_mixed_degree_le_two(true, 0)
  ⟨[(32, 1)], 0⟩,
  -- 260 matrix[1152] upper · Q9ProfileRows.opposite_zero_of_mixed_degree_le_two(true, 1)
  ⟨[(33, 1)], 0⟩,
  -- 261 matrix[1158] upper · Q9ProfileRows.opposite_zero_of_mixed_degree_le_two(true, 3)
  ⟨[(35, 1)], 0⟩,
  -- 262 root lower column 29 · Q9ProfileRows.eval_nonneg for .chosen true 13
  ⟨[(29, -1)], 0⟩,
  -- 263 root lower column 32 · Q9ProfileRows.eval_nonneg for .opposite false 0
  ⟨[(32, -1)], 0⟩,
  -- 264 root lower column 33 · Q9ProfileRows.eval_nonneg for .opposite false 1
  ⟨[(33, -1)], 0⟩,
  -- 265 root lower column 34 · Q9ProfileRows.eval_nonneg for .opposite false 2
  ⟨[(34, -1)], 0⟩,
  -- 266 root lower column 35 · Q9ProfileRows.eval_nonneg for .opposite false 3
  ⟨[(35, -1)], 0⟩,
  -- 267 root lower column 36 · Q9ProfileRows.eval_nonneg for .opposite false 4
  ⟨[(36, -1)], 0⟩,
  -- 268 root lower column 43 · Q9ProfileRows.eval_nonneg for .opposite false 11
  ⟨[(43, -1)], 0⟩,
  -- 269 root lower column 46 · Q9ProfileRows.eval_nonneg for .opposite false 14
  ⟨[(46, -1)], 0⟩,
  -- 270 root lower column 65 · Q9ProfileRows.eval_nonneg for .free false 1
  ⟨[(65, -1)], 0⟩,
  -- 271 root lower column 66 · Q9ProfileRows.eval_nonneg for .free false 2
  ⟨[(66, -1)], 0⟩,
  -- 272 root lower column 67 · Q9ProfileRows.eval_nonneg for .free false 3
  ⟨[(67, -1)], 0⟩,
  -- 273 root lower column 68 · Q9ProfileRows.eval_nonneg for .free false 4
  ⟨[(68, -1)], 0⟩,
  -- 274 root lower column 75 · Q9ProfileRows.eval_nonneg for .free false 11
  ⟨[(75, -1)], 0⟩,
  -- 275 root lower column 78 · Q9ProfileRows.eval_nonneg for .free false 14
  ⟨[(78, -1)], 0⟩,
  -- 276 root lower column 97 · Q9ProfileRows.eval_nonneg for .edge false 0 1
  ⟨[(97, -1)], 0⟩,
  -- 277 root lower column 116 · Q9ProfileRows.eval_nonneg for .edge false 5 0
  ⟨[(116, -1)], 0⟩,
  -- 278 root lower column 118 · Q9ProfileRows.eval_nonneg for .edge false 5 2
  ⟨[(118, -1)], 0⟩,
  -- 279 root lower column 119 · Q9ProfileRows.eval_nonneg for .edge false 5 3
  ⟨[(119, -1)], 0⟩,
  -- 280 root lower column 121 · Q9ProfileRows.eval_nonneg for .edge false 6 1
  ⟨[(121, -1)], 0⟩,
  -- 281 root lower column 122 · Q9ProfileRows.eval_nonneg for .edge false 6 2
  ⟨[(122, -1)], 0⟩,
  -- 282 root lower column 126 · Q9ProfileRows.eval_nonneg for .edge false 7 2
  ⟨[(126, -1)], 0⟩,
  -- 283 root lower column 129 · Q9ProfileRows.eval_nonneg for .edge false 8 1
  ⟨[(129, -1)], 0⟩,
  -- 284 root lower column 131 · Q9ProfileRows.eval_nonneg for .edge false 8 3
  ⟨[(131, -1)], 0⟩,
  -- 285 root lower column 133 · Q9ProfileRows.eval_nonneg for .edge false 9 1
  ⟨[(133, -1)], 0⟩,
  -- 286 root lower column 134 · Q9ProfileRows.eval_nonneg for .edge false 9 2
  ⟨[(134, -1)], 0⟩,
  -- 287 root lower column 135 · Q9ProfileRows.eval_nonneg for .edge false 9 3
  ⟨[(135, -1)], 0⟩,
  -- 288 root lower column 136 · Q9ProfileRows.eval_nonneg for .edge false 10 0
  ⟨[(136, -1)], 0⟩,
  -- 289 root lower column 139 · Q9ProfileRows.eval_nonneg for .edge false 10 3
  ⟨[(139, -1)], 0⟩,
  -- 290 root lower column 143 · Q9ProfileRows.eval_nonneg for .edge false 11 3
  ⟨[(143, -1)], 0⟩,
  -- 291 root lower column 144 · Q9ProfileRows.eval_nonneg for .edge false 12 0
  ⟨[(144, -1)], 0⟩,
  -- 292 root lower column 145 · Q9ProfileRows.eval_nonneg for .edge false 12 1
  ⟨[(145, -1)], 0⟩,
  -- 293 root lower column 152 · Q9ProfileRows.eval_nonneg for .edge false 14 0
  ⟨[(152, -1)], 0⟩,
  -- 294 root lower column 157 · Q9ProfileRows.eval_nonneg for .edge false 15 1
  ⟨[(157, -1)], 0⟩,
  -- 295 root lower column 164 · Q9ProfileRows.eval_nonneg for .edge true 1 0
  ⟨[(164, -1)], 0⟩,
  -- 296 root lower column 165 · Q9ProfileRows.eval_nonneg for .edge true 1 1
  ⟨[(165, -1)], 0⟩,
  -- 297 root lower column 168 · Q9ProfileRows.eval_nonneg for .edge true 2 0
  ⟨[(168, -1)], 0⟩,
  -- 298 root lower column 169 · Q9ProfileRows.eval_nonneg for .edge true 2 1
  ⟨[(169, -1)], 0⟩,
  -- 299 root lower column 178 · Q9ProfileRows.eval_nonneg for .edge true 4 2
  ⟨[(178, -1)], 0⟩,
  -- 300 root lower column 180 · Q9ProfileRows.eval_nonneg for .edge true 5 0
  ⟨[(180, -1)], 0⟩,
  -- 301 root lower column 182 · Q9ProfileRows.eval_nonneg for .edge true 5 2
  ⟨[(182, -1)], 0⟩,
  -- 302 root lower column 183 · Q9ProfileRows.eval_nonneg for .edge true 5 3
  ⟨[(183, -1)], 0⟩,
  -- 303 root lower column 185 · Q9ProfileRows.eval_nonneg for .edge true 6 1
  ⟨[(185, -1)], 0⟩,
  -- 304 root lower column 186 · Q9ProfileRows.eval_nonneg for .edge true 6 2
  ⟨[(186, -1)], 0⟩,
  -- 305 root lower column 187 · Q9ProfileRows.eval_nonneg for .edge true 6 3
  ⟨[(187, -1)], 0⟩,
  -- 306 root lower column 188 · Q9ProfileRows.eval_nonneg for .edge true 7 0
  ⟨[(188, -1)], 0⟩,
  -- 307 root lower column 190 · Q9ProfileRows.eval_nonneg for .edge true 7 2
  ⟨[(190, -1)], 0⟩,
  -- 308 root lower column 191 · Q9ProfileRows.eval_nonneg for .edge true 7 3
  ⟨[(191, -1)], 0⟩,
  -- 309 root lower column 193 · Q9ProfileRows.eval_nonneg for .edge true 8 1
  ⟨[(193, -1)], 0⟩,
  -- 310 root lower column 194 · Q9ProfileRows.eval_nonneg for .edge true 8 2
  ⟨[(194, -1)], 0⟩,
  -- 311 root lower column 195 · Q9ProfileRows.eval_nonneg for .edge true 8 3
  ⟨[(195, -1)], 0⟩,
  -- 312 root lower column 197 · Q9ProfileRows.eval_nonneg for .edge true 9 1
  ⟨[(197, -1)], 0⟩,
  -- 313 root lower column 198 · Q9ProfileRows.eval_nonneg for .edge true 9 2
  ⟨[(198, -1)], 0⟩,
  -- 314 root lower column 199 · Q9ProfileRows.eval_nonneg for .edge true 9 3
  ⟨[(199, -1)], 0⟩,
  -- 315 root lower column 200 · Q9ProfileRows.eval_nonneg for .edge true 10 0
  ⟨[(200, -1)], 0⟩,
  -- 316 root lower column 202 · Q9ProfileRows.eval_nonneg for .edge true 10 2
  ⟨[(202, -1)], 0⟩,
  -- 317 root lower column 203 · Q9ProfileRows.eval_nonneg for .edge true 10 3
  ⟨[(203, -1)], 0⟩,
  -- 318 root lower column 207 · Q9ProfileRows.eval_nonneg for .edge true 11 3
  ⟨[(207, -1)], 0⟩,
  -- 319 root lower column 209 · Q9ProfileRows.eval_nonneg for .edge true 12 1
  ⟨[(209, -1)], 0⟩,
  -- 320 root lower column 210 · Q9ProfileRows.eval_nonneg for .edge true 12 2
  ⟨[(210, -1)], 0⟩,
  -- 321 root lower column 211 · Q9ProfileRows.eval_nonneg for .edge true 12 3
  ⟨[(211, -1)], 0⟩,
  -- 322 root lower column 212 · Q9ProfileRows.eval_nonneg for .edge true 13 0
  ⟨[(212, -1)], 0⟩,
  -- 323 root lower column 213 · Q9ProfileRows.eval_nonneg for .edge true 13 1
  ⟨[(213, -1)], 0⟩,
  -- 324 root lower column 214 · Q9ProfileRows.eval_nonneg for .edge true 13 2
  ⟨[(214, -1)], 0⟩,
  -- 325 root lower column 215 · Q9ProfileRows.eval_nonneg for .edge true 13 3
  ⟨[(215, -1)], 0⟩,
  -- 326 root lower column 220 · Q9ProfileRows.eval_nonneg for .edge true 15 0
  ⟨[(220, -1)], 0⟩,
  -- 327 root lower column 222 · Q9ProfileRows.eval_nonneg for .edge true 15 2
  ⟨[(222, -1)], 0⟩,
  -- 328 root lower column 223 · Q9ProfileRows.eval_nonneg for .edge true 15 3
  ⟨[(223, -1)], 0⟩,
  -- 329 root lower column 224 · Q9ProfileRows.direction_lower for .direction false
  ⟨[(224, -1)], -11⟩,
  -- 330 root lower column 226 · Q9ProfileRows.eval_nonneg for .mix 5 1 1
  ⟨[(226, -1)], 0⟩,
  -- 331 root lower column 227 · Q9ProfileRows.eval_nonneg for .mix 5 1 2
  ⟨[(227, -1)], 0⟩,
  -- 332 root lower column 228 · Q9ProfileRows.eval_nonneg for .mix 5 1 3
  ⟨[(228, -1)], 0⟩,
  -- 333 root lower column 229 · Q9ProfileRows.eval_nonneg for .mix 5 1 4
  ⟨[(229, -1)], 0⟩,
  -- 334 root lower column 231 · Q9ProfileRows.eval_nonneg for .mix 5 2 1
  ⟨[(231, -1)], 0⟩,
  -- 335 root lower column 232 · Q9ProfileRows.eval_nonneg for .mix 5 2 2
  ⟨[(232, -1)], 0⟩,
  -- 336 root lower column 234 · Q9ProfileRows.eval_nonneg for .mix 5 4 1
  ⟨[(234, -1)], 0⟩,
  -- 337 root lower column 236 · Q9ProfileRows.eval_nonneg for .mix 6 1 1
  ⟨[(236, -1)], 0⟩,
  -- 338 root lower column 237 · Q9ProfileRows.eval_nonneg for .mix 6 1 2
  ⟨[(237, -1)], 0⟩,
  -- 339 root lower column 238 · Q9ProfileRows.eval_nonneg for .mix 6 1 3
  ⟨[(238, -1)], 0⟩,
  -- 340 root lower column 239 · Q9ProfileRows.eval_nonneg for .mix 6 1 4
  ⟨[(239, -1)], 0⟩,
  -- 341 root lower column 241 · Q9ProfileRows.eval_nonneg for .mix 6 2 1
  ⟨[(241, -1)], 0⟩,
  -- 342 root lower column 242 · Q9ProfileRows.eval_nonneg for .mix 6 2 2
  ⟨[(242, -1)], 0⟩,
  -- 343 root lower column 244 · Q9ProfileRows.eval_nonneg for .mix 6 4 1
  ⟨[(244, -1)], 0⟩,
  -- 344 root lower column 245 · Q9ProfileRows.eval_nonneg for .mix 6 5 1
  ⟨[(245, -1)], 0⟩,
  -- 345 root lower column 246 · Q9ProfileRows.eval_nonneg for .mix 7 1 1
  ⟨[(246, -1)], 0⟩,
  -- 346 root lower column 247 · Q9ProfileRows.eval_nonneg for .mix 7 1 2
  ⟨[(247, -1)], 0⟩,
  -- 347 root lower column 248 · Q9ProfileRows.eval_nonneg for .mix 7 1 3
  ⟨[(248, -1)], 0⟩,
  -- 348 root lower column 249 · Q9ProfileRows.eval_nonneg for .mix 7 1 4
  ⟨[(249, -1)], 0⟩,
  -- 349 root lower column 251 · Q9ProfileRows.eval_nonneg for .mix 7 2 1
  ⟨[(251, -1)], 0⟩,
  -- 350 root lower column 252 · Q9ProfileRows.eval_nonneg for .mix 7 2 2
  ⟨[(252, -1)], 0⟩,
  -- 351 root lower column 253 · Q9ProfileRows.eval_nonneg for .mix 7 3 1
  ⟨[(253, -1)], 0⟩,
  -- 352 root lower column 254 · Q9ProfileRows.eval_nonneg for .mix 7 4 1
  ⟨[(254, -1)], 0⟩,
  -- 353 root lower column 256 · Q9ProfileRows.eval_nonneg for .mix 8 1 1
  ⟨[(256, -1)], 0⟩,
  -- 354 root lower column 257 · Q9ProfileRows.eval_nonneg for .mix 8 1 2
  ⟨[(257, -1)], 0⟩,
  -- 355 root lower column 258 · Q9ProfileRows.eval_nonneg for .mix 8 1 3
  ⟨[(258, -1)], 0⟩,
  -- 356 root lower column 259 · Q9ProfileRows.eval_nonneg for .mix 8 1 4
  ⟨[(259, -1)], 0⟩,
  -- 357 root lower column 261 · Q9ProfileRows.eval_nonneg for .mix 8 2 1
  ⟨[(261, -1)], 0⟩,
  -- 358 root lower column 262 · Q9ProfileRows.eval_nonneg for .mix 8 2 2
  ⟨[(262, -1)], 0⟩,
  -- 359 root lower column 263 · Q9ProfileRows.eval_nonneg for .mix 8 3 1
  ⟨[(263, -1)], 0⟩,
  -- 360 root lower column 264 · Q9ProfileRows.eval_nonneg for .mix 8 4 1
  ⟨[(264, -1)], 0⟩,
  -- 361 root lower column 266 · Q9ProfileRows.eval_nonneg for .mix 9 1 1
  ⟨[(266, -1)], 0⟩,
  -- 362 root lower column 267 · Q9ProfileRows.eval_nonneg for .mix 9 1 2
  ⟨[(267, -1)], 0⟩,
  -- 363 root lower column 268 · Q9ProfileRows.eval_nonneg for .mix 9 1 3
  ⟨[(268, -1)], 0⟩,
  -- 364 root lower column 269 · Q9ProfileRows.eval_nonneg for .mix 9 1 4
  ⟨[(269, -1)], 0⟩,
  -- 365 root lower column 271 · Q9ProfileRows.eval_nonneg for .mix 9 2 1
  ⟨[(271, -1)], 0⟩,
  -- 366 root lower column 272 · Q9ProfileRows.eval_nonneg for .mix 9 2 2
  ⟨[(272, -1)], 0⟩,
  -- 367 root lower column 273 · Q9ProfileRows.eval_nonneg for .mix 9 3 1
  ⟨[(273, -1)], 0⟩,
  -- 368 root lower column 274 · Q9ProfileRows.eval_nonneg for .mix 9 4 1
  ⟨[(274, -1)], 0⟩,
  -- 369 root lower column 276 · Q9ProfileRows.eval_nonneg for .mix 10 1 1
  ⟨[(276, -1)], 0⟩,
  -- 370 root lower column 277 · Q9ProfileRows.eval_nonneg for .mix 10 1 2
  ⟨[(277, -1)], 0⟩,
  -- 371 root lower column 278 · Q9ProfileRows.eval_nonneg for .mix 10 1 3
  ⟨[(278, -1)], 0⟩,
  -- 372 root lower column 279 · Q9ProfileRows.eval_nonneg for .mix 10 1 4
  ⟨[(279, -1)], 0⟩,
  -- 373 root lower column 281 · Q9ProfileRows.eval_nonneg for .mix 10 2 1
  ⟨[(281, -1)], 0⟩,
  -- 374 root lower column 282 · Q9ProfileRows.eval_nonneg for .mix 10 2 2
  ⟨[(282, -1)], 0⟩,
  -- 375 root lower column 283 · Q9ProfileRows.eval_nonneg for .mix 10 3 1
  ⟨[(283, -1)], 0⟩,
  -- 376 root lower column 284 · Q9ProfileRows.eval_nonneg for .mix 10 4 1
  ⟨[(284, -1)], 0⟩,
  -- 377 root lower column 286 · Q9ProfileRows.eval_nonneg for .mix 12 1 1
  ⟨[(286, -1)], 0⟩,
  -- 378 root lower column 287 · Q9ProfileRows.eval_nonneg for .mix 12 1 2
  ⟨[(287, -1)], 0⟩,
  -- 379 root lower column 288 · Q9ProfileRows.eval_nonneg for .mix 12 1 3
  ⟨[(288, -1)], 0⟩,
  -- 380 root lower column 289 · Q9ProfileRows.eval_nonneg for .mix 12 1 4
  ⟨[(289, -1)], 0⟩,
  -- 381 root lower column 291 · Q9ProfileRows.eval_nonneg for .mix 12 2 1
  ⟨[(291, -1)], 0⟩,
  -- 382 root lower column 292 · Q9ProfileRows.eval_nonneg for .mix 12 2 2
  ⟨[(292, -1)], 0⟩,
  -- 383 root lower column 293 · Q9ProfileRows.eval_nonneg for .mix 12 3 1
  ⟨[(293, -1)], 0⟩,
  -- 384 root lower column 294 · Q9ProfileRows.eval_nonneg for .mix 12 4 1
  ⟨[(294, -1)], 0⟩,
  -- 385 root lower column 296 · Q9ProfileRows.eval_nonneg for .mix 15 1 1
  ⟨[(296, -1)], 0⟩,
  -- 386 root lower column 297 · Q9ProfileRows.eval_nonneg for .mix 15 1 2
  ⟨[(297, -1)], 0⟩,
  -- 387 root lower column 298 · Q9ProfileRows.eval_nonneg for .mix 15 1 3
  ⟨[(298, -1)], 0⟩,
  -- 388 root lower column 299 · Q9ProfileRows.eval_nonneg for .mix 15 1 4
  ⟨[(299, -1)], 0⟩,
  -- 389 root lower column 300 · Q9ProfileRows.eval_nonneg for .mix 15 1 5
  ⟨[(300, -1)], 0⟩,
  -- 390 root lower column 301 · Q9ProfileRows.eval_nonneg for .mix 15 2 1
  ⟨[(301, -1)], 0⟩,
  -- 391 root lower column 302 · Q9ProfileRows.eval_nonneg for .mix 15 2 2
  ⟨[(302, -1)], 0⟩,
  -- 392 root lower column 303 · Q9ProfileRows.eval_nonneg for .mix 15 3 1
  ⟨[(303, -1)], 0⟩,
  -- 393 root lower column 304 · Q9ProfileRows.eval_nonneg for .mix 15 4 1
  ⟨[(304, -1)], 0⟩,
  -- 394 root upper column 0 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 0
  ⟨[(0, 1)], 0⟩,
  -- 395 root upper column 1 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 1
  ⟨[(1, 1)], 0⟩,
  -- 396 root upper column 2 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 2
  ⟨[(2, 1)], 0⟩,
  -- 397 root upper column 3 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 3
  ⟨[(3, 1)], 0⟩,
  -- 398 root upper column 4 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 4
  ⟨[(4, 1)], 0⟩,
  -- 399 root upper column 11 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 11
  ⟨[(11, 1)], 0⟩,
  -- 400 root upper column 14 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 14
  ⟨[(14, 1)], 0⟩,
  -- 401 root upper column 29 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 13
  ⟨[(29, 1)], 0⟩
]

private def node5 : Refutation 314 :=
  (.combination [
    (0, 128552762160), (2, 127396999896), (4, 63158178120), (5, 20879645928), (7, 622913160), (8, 22521457440),
    (9, 951997456), (10, 2146841607), (12, 2146841607), (15, 10275433199), (16, 10099182634), (17, 20374615833),
    (18, 1523928447), (19, 1523928447), (20, 1245826320), (21, 20374615833), (22, 21620442153), (23, 2146841607),
    (24, 1947965097), (25, 20374615833), (26, 5765037825), (27, 1523928447), (28, 1523928447), (29, 1046949810),
    (30, 20374615833), (31, 2977384023), (32, 2787653802), (36, 24668299047), (39, 622913160), (40, 622913160),
    (42, 1245826320), (43, 24668299047), (47, 24469422537), (50, 622913160), (51, 622913160), (53, 1245826320),
    (55, 24668299047), (57, 21569459984), (59, 21569459984), (60, 1245826320), (65, 22192373144), (67, 22192373144),
    (69, 6959881976), (70, 6959881976), (71, 14609578008), (72, 14609578008), (74, 6336968816), (76, 6336968816),
    (77, 1245826320), (78, 15855404328), (79, 14609578008), (82, 951997456), (83, 951997456), (85, 356488608),
    (86, 44686426272), (87, 1903994912), (88, 1574910616), (89, 1574910616), (90, 1245826320), (92, 46288741200),
    (93, 1903994912), (95, 951997456), (96, 951997456), (98, 30433336872), (99, 1903994912), (100, 1574910616),
    (101, 1574910616), (103, 1245826320), (104, 30433336872), (105, 1903994912), (106, 46975596174), (107, 31714424766),
    (108, 804741676), (109, 738449506), (110, 738449506), (111, 1402708224), (112, 1082348104), (113, 2207449900),
    (114, 3012191576), (116, 1191393966), (117, 2141157730), (118, 2945899406), (119, 1708819152), (120, 1058809626),
    (121, 2141157730), (122, 2945899406), (125, 2207449900), (126, 3012191576), (127, 1841403492), (130, 804741676),
    (131, 1708819152), (134, 1775111322), (137, 970369646), (139, 220703748), (141, 738449506), (142, 1554407574),
    (143, 1708819152), (145, 1036661816), (146, 738449506), (149, 66292170), (150, 804741676), (155, 254067950),
    (156, 1058809626), (157, 1058809626), (160, 320360120), (161, 1125101796), (162, 1058809626), (163, 126020906),
    (164, 1887089780), (165, 1082348104), (166, 1058809626), (167, 3012191576), (168, 2207449900), (172, 1820797610),
    (173, 2625539286), (174, 3767616126), (175, 3641595220), (176, 2013110686), (177, 1208369010), (178, 932788720),
    (179, 239085613884), (180, 40353246474), (181, 40552122984), (182, 40552122984), (183, 40220662134), (184, 21679456434),
    (185, 598596563220), (186, 61289438640), (187, 52300930140), (188, 24652380320), (189, 606766133736), (190, 63158178120),
    (191, 49192114992), (192, 22125472248), (193, 597403304160), (194, 61289438640), (195, 52499806650), (196, 24652380320),
    (197, 671020599930), (198, 129112384392), (199, 49588697712), (200, 857692248), (201, 671249527686), (202, 129735297552),
    (203, 49389821202), (204, 591267696), (205, 643259612442), (206, 98647402056), (207, 47272201950), (209, 24695281854),
    (210, 335373975990), (211, 35760287640), (212, 27738478794), (213, 12532271256), (215, 38309602144), (216, 341264931276),
    (217, 35081668712), (218, 29663150672), (219, 13928488996), (222, 795506040), (223, 132584340), (232, 12449193360),
    (233, 10394448300), (234, 1281440480), (235, 1779638494), (236, 2766231632), (237, 1102585782), (238, 1576234812),
    (239, 5992339000), (240, 11495477880), (241, 5793462490), (242, 31849249974), (243, 32138190540), (245, 34250133404),
    (246, 5347872564), (247, 3612345360), (248, 1479295636), (249, 397753020), (252, 530337360), (254, 640720240),
    (256, 154411578), (257, 132584340), (258, 132584340), (264, 424036650), (265, 755497500), (275, 198876510),
    (280, 198876510), (287, 14609578008), (288, 18470620921), (289, 15855404328), (290, 1245826320), (291, 19716447241),
    (293, 4059919423), (294, 3861042913), (299, 132584340), (300, 132584340), (301, 132584340), (302, 132584340),
    (303, 4017146780), (304, 1841403492), (305, 6123718952), (306, 650009526), (307, 286995918), (308, 4569311378),
    (309, 3928591138), (310, 1708819152), (311, 6123718952), (312, 1582798246), (313, 1058809626), (314, 1058809626),
    (315, 4832989186), (316, 1191393966), (318, 4832989186), (319, 132584340), (320, 3774179560), (321, 3774179560),
    (322, 3243842200), (323, 3774179560), (324, 3223505834), (325, 3774179560), (326, 1191393966), (327, 1065373060),
    (328, 4414899800), (329, 3124170034), (330, 3900200466), (331, 4540920706), (332, 2058796974), (333, 37124226316),
    (334, 61289438640), (335, 33640888820), (336, 5992339000), (337, 2996169500), (338, 30644719320), (339, 2996169500),
    (340, 11984678000), (341, 59074455984), (342, 32007813240), (343, 4941170496), (345, 29537227992), (346, 2470585248),
    (347, 27074677896), (348, 8167444272), (349, 61687191660), (350, 33839765330), (351, 5992339000), (352, 2797292990),
    (353, 30843595830), (354, 2996169500), (356, 11189171960), (357, 192810884340), (358, 144079878876), (359, 95348873412),
    (360, 47475560196), (361, 96405442170), (362, 47674436706), (365, 194011678632), (366, 145213125126), (367, 96414571620),
    (368, 48207285810), (369, 97005839316), (370, 48207285810), (373, 189088807800), (374, 141816605850), (375, 94544403900),
    (376, 47272201950), (377, 124691539148), (378, 77419337198), (379, 60294270496), (380, 98647402056), (381, 35760287640),
    (382, 20554080102), (383, 5347872564), (384, 2673936282), (385, 17880143820), (386, 2673936282), (388, 10695745128),
    (389, 35081668712), (390, 19347007036), (391, 3612345360), (392, 1806172680), (394, 17540834356), (395, 1806172680),
    (397, 7224690720), (398, 59895505499), (399, 69172898463), (400, 55186233615), (401, 50861301183), (402, 16580334966),
    (403, 68395714770), (404, 51767034432), (405, 7762006622)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node5_checked : check (⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 12⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(224, 1)], 13⟩ :: rows) node5 = true :=
  by decide +kernel

private def node6 : Refutation 314 :=
  (.combination [
    (0, 4343563980), (4, 1210575345), (5, 599935140), (6, 11239620), (9, 52383555), (11, 11239620),
    (13, 11239620), (14, 11239620), (16, 11239620), (17, 63623175), (21, 63623175), (22, 41143935),
    (25, 60402195), (26, 63623175), (30, 52383555), (31, 52383555), (34, 63623175), (35, 60402195),
    (37, 63623175), (38, 52383555), (41, 63623175), (44, 49162575), (45, 60402195), (46, 3220980),
    (48, 3220980), (49, 41143935), (52, 52383555), (53, 19258260), (54, 22479240), (56, 22479240),
    (58, 11239620), (61, 534555), (62, 21944685), (63, 22479240), (64, 63623175), (66, 11239620),
    (68, 52383555), (70, 11239620), (73, 52383555), (75, 11239620), (77, 22479240), (79, 22479240),
    (80, 63623175), (84, 11239620), (87, 52383555), (88, 11239620), (90, 22479240), (91, 22479240),
    (93, 127246350), (94, 11239620), (99, 101546130), (102, 11239620), (105, 104767110), (106, 1183742490),
    (107, 597593010), (108, 5375930), (109, 5375930), (110, 5375930), (112, 92661485), (113, 95003615),
    (114, 100379545), (115, 2342130), (116, 2342130), (117, 95003615), (118, 100379545), (119, 62228565),
    (120, 2342130), (121, 95003615), (122, 100379545), (123, 2342130), (124, 2342130), (125, 95003615),
    (126, 100379545), (127, 107082885), (128, 2342130), (129, 87285555), (130, 92661485), (131, 59886435),
    (135, 27399120), (136, 32775050), (138, 44854320), (140, 82263790), (141, 92661485), (142, 99718990),
    (144, 27399120), (145, 12079270), (146, 5375930), (150, 5375930), (154, 5375930), (159, 5375930),
    (164, 3521560), (165, 5375930), (166, 3220980), (167, 6742540), (168, 1366610), (169, 4009320),
    (170, 4009320), (171, 3521560), (173, 1854370), (174, 7230300), (175, 7230300), (176, 3521560),
    (177, 5375930), (178, 3220980), (179, 5288976525), (180, 898731645), (181, 898731645), (182, 898731645),
    (183, 898731645), (184, 833953365), (185, 13254490305), (186, 1367726010), (187, 1146399450), (188, 536311965),
    (189, 12492000955), (190, 1358063070), (191, 1036670110), (192, 437986815), (193, 13440885885), (194, 1378965630),
    (195, 1236108090), (196, 550772565), (197, 12598637940), (198, 1199870280), (199, 1199870280), (200, 599935140),
    (201, 12609343005), (202, 1210575345), (203, 1199870280), (204, 588695520), (205, 12570379641), (206, 1210575345),
    (207, 1200444174), (208, 588160965), (209, 599935140), (210, 11643843645), (211, 1122642885), (212, 1128065610),
    (213, 544729290), (214, 157183950), (215, 204371160), (216, 4192650315), (217, 413005425), (218, 418428150),
    (219, 189910560), (227, 3599610840), (229, 599935140), (232, 43966230), (234, 398784960), (238, 134170155),
    (239, 147551040), (240, 241044720), (241, 117665520), (243, 11239620), (244, 22479240), (245, 7870019),
    (254, 3521560), (255, 188844530), (256, 5021765), (257, 44854320), (259, 191298), (260, 191298),
    (261, 7230300), (262, 7230300), (267, 235173330), (268, 235173330), (269, 235173330), (270, 235173330),
    (271, 214361280), (274, 11239620), (275, 11239620), (276, 11239620), (277, 11239620), (279, 22479240),
    (281, 52383555), (282, 52383555), (284, 49162575), (285, 49162575), (286, 41143935), (303, 13093990),
    (304, 59886435), (305, 72980425), (306, 63895755), (307, 5021765), (308, 18115755), (309, 12252065),
    (310, 59886435), (311, 72980425), (312, 59886435), (315, 198416960), (317, 4009320), (318, 198416960),
    (320, 7230300), (321, 198416960), (322, 198416960), (324, 3521560), (325, 188844530), (328, 6742540),
    (329, 132179075), (331, 3521560), (332, 84103775), (333, 138740385), (334, 1367726010), (335, 757638525),
    (336, 147551040), (337, 73775520), (338, 683863005), (339, 73775520), (340, 295102080), (341, 1358063070),
    (342, 759379775), (343, 160696480), (345, 679031535), (346, 80348240), (347, 482089440), (349, 1505234010),
    (350, 819898485), (351, 134562960), (353, 794706465), (354, 109370940), (355, 84178920), (356, 277420500),
    (357, 1199870280), (358, 599935140), (361, 599935140), (365, 1267308000), (366, 656133240), (367, 44958480),
    (368, 22479240), (369, 656667795), (370, 45493035), (371, 46027590), (372, 57801765), (373, 1266115476),
    (374, 653832267), (375, 41549058), (376, 17426814), (377, 651571115), (378, 39287906), (379, 37026754),
    (380, 34253415), (381, 1222195800), (382, 638859480), (383, 55523160), (384, 16916130), (385, 644282205),
    (386, 60945885), (387, 66368610), (388, 33184305), (389, 512558340), (390, 284040750), (391, 55523160),
    (392, 16916130), (394, 289463475), (395, 60945885), (396, 66368610), (397, 33184305), (398, 341748015),
    (399, 416610810), (400, 435869070), (401, 416610810), (402, 476338065), (403, 621879825), (404, 343899255),
    (405, 169302420)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node6_checked : check (⟨[(275, -1)], -1⟩ :: ⟨[(224, 1)], 12⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(224, 1)], 13⟩ :: rows) node6 = true :=
  by decide +kernel

private def node4 : Refutation 314 :=
  .split 275 0 node5 node6

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node4_checked : check (⟨[(224, 1)], 12⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(224, 1)], 13⟩ :: rows) node4 = true :=
  Bool.and_eq_true_iff.mpr ⟨node5_checked, node6_checked⟩

private def node7 : Refutation 314 :=
  (.combination [
    (0, 55733784), (1, 115850496), (3, 126021144), (4, 48441168), (7, 20303658), (8, 2654754),
    (14, 2233030), (15, 18070628), (16, 20303658), (20, 20303658), (21, 20303658), (24, 20303658),
    (25, 18801810), (29, 20303658), (31, 2654754), (35, 20303658), (36, 3028728), (42, 20303658),
    (46, 20303658), (47, 2654754), (54, 20303658), (56, 17648904), (58, 17648904), (62, 3028728),
    (64, 17648904), (66, 17648904), (68, 16147056), (69, 16147056), (70, 1501848), (71, 4156602),
    (73, 2654754), (76, 13492302), (77, 14994150), (78, 14994150), (80, 373974), (83, 373974),
    (85, 37578588), (86, 2280780), (87, 2654754), (88, 2654754), (89, 3028728), (91, 40607316),
    (92, 5309508), (96, 373974), (97, 36450714), (98, 2654754), (99, 2654754), (100, 2654754),
    (102, 2654754), (103, 22958412), (104, 5309508), (105, 99027420), (106, 57907278), (107, 2877846),
    (108, 2877846), (109, 2877846), (110, 337452), (112, 5414434), (113, 8292280), (114, 2172824),
    (115, 6057456), (116, 5414434), (117, 8292280), (118, 7338754), (119, 6057456), (120, 5414434),
    (121, 8292280), (122, 2199136), (124, 5414434), (125, 8292280), (126, 7338754), (128, 26312),
    (129, 2904158), (130, 5165930), (131, 26312), (132, 1160470), (133, 5139618), (136, 2261772),
    (140, 2877846), (141, 5139618), (142, 5139618), (144, 2261772), (145, 3520868), (148, 643022),
    (149, 3520868), (152, 643022), (154, 337452), (155, 5414434), (156, 3858320), (159, 2536588),
    (160, 5414434), (161, 6057456), (162, 4709510), (163, 2877846), (164, 1134158), (165, 750924),
    (166, 3628770), (167, 750924), (168, 383234), (169, 1759450), (170, 2877846), (173, 2510374),
    (174, 1134158), (175, 3628770), (176, 2510374), (178, 490611564), (179, 82784118), (180, 82784118),
    (181, 82784118), (182, 79777578), (183, 46558677), (184, 1223678130), (185, 126021144), (186, 114446274),
    (187, 53750676), (188, 1213951482), (189, 126021144), (190, 104167038), (191, 48441168), (192, 1224398958),
    (193, 126021144), (194, 114446274), (195, 53750676), (196, 1288267716), (197, 181996584), (198, 109590024),
    (199, 33073044), (200, 1339756092), (201, 178967856), (202, 109590024), (203, 36101772), (204, 1165061912),
    (205, 175964160), (206, 101873384), (208, 74150580), (209, 723340761), (210, 82675268), (211, 66595634),
    (212, 27793432), (214, 23735747), (215, 491914689), (216, 49713820), (217, 46849018), (218, 21992108),
    (221, 18039240), (222, 3006540), (223, 27088404), (224, 18519792), (225, 7601366), (226, 85563216),
    (228, 14260536), (229, 5729604), (230, 954934), (231, 22233899), (233, 34171531), (237, 5246022),
    (238, 4629948), (239, 14569404), (240, 4710040), (241, 28962624), (242, 31991352), (244, 61122576),
    (245, 6772101), (246, 1432401), (249, 320643), (251, 3006540), (252, 241791), (253, 8629732),
    (254, 5755692), (259, 2199136), (260, 1134158), (261, 1759450), (265, 754446), (266, 14039292),
    (267, 14039292), (268, 14039292), (269, 11032752), (271, 96246), (277, 2654754), (286, 1501848),
    (287, 14994150), (288, 17648904), (290, 14994150), (291, 16147056), (292, 13492302), (294, 3028728),
    (295, 373974), (296, 2654754), (302, 8603420), (303, 5165930), (304, 13769350), (305, 4388694),
    (306, 26312), (307, 8629732), (309, 5139618), (310, 13769350), (311, 2629244), (312, 6057456),
    (313, 2724162), (314, 11813148), (315, 6057456), (316, 3107396), (317, 11813148), (318, 2199136),
    (320, 7954828), (321, 2749152), (323, 2572276), (324, 5782004), (327, 3323200), (328, 1366998),
    (329, 750924), (330, 9380656), (331, 1366998), (333, 135281040), (334, 74585442), (335, 13889844),
    (336, 6944922), (337, 67640520), (338, 6944922), (340, 126021144), (341, 70295274), (342, 14569404),
    (343, 7284702), (344, 63010572), (345, 7284702), (346, 29138808), (348, 135281040), (349, 74585442),
    (350, 13889844), (351, 6944922), (352, 67720612), (353, 7025014), (354, 160184), (355, 480552),
    (356, 239921832), (357, 163404852), (358, 86887872), (359, 43443936), (360, 119960916), (361, 43443936),
    (364, 221749464), (365, 148261212), (366, 74772960), (367, 37386480), (368, 110874732), (369, 37386480),
    (371, 21201096), (372, 337121184), (373, 235247800), (374, 133374416), (375, 31501032), (376, 222279600),
    (377, 120406216), (378, 107438016), (379, 175964160), (380, 96219470), (381, 57417268), (382, 18615066),
    (383, 7606296), (384, 48109735), (385, 9307533), (388, 52578622), (389, 27721712), (390, 2864802),
    (392, 2413548), (393, 26289311), (394, 1432401), (397, 65773714), (398, 83844342), (399, 82342494),
    (400, 66547224), (401, 38023397), (402, 103315428), (403, 73421777)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node7_checked : check (⟨[(224, -1)], -13⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(224, 1)], 13⟩ :: rows) node7 = true :=
  by decide +kernel

private def node3 : Refutation 314 :=
  .split 224 12 node4 node7

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node3_checked : check (⟨[(265, 1)], 0⟩ :: ⟨[(224, 1)], 13⟩ :: rows) node3 = true :=
  Bool.and_eq_true_iff.mpr ⟨node4_checked, node7_checked⟩

private def node8 : Refutation 314 :=
  (.combination [
    (0, 15054), (2, 5952), (3, 2976), (6, 768), (13, 768), (15, 768),
    (19, 768), (20, 768), (23, 768), (24, 768), (28, 768), (34, 768),
    (41, 768), (45, 768), (53, 768), (55, 768), (57, 768), (63, 768),
    (65, 768), (67, 768), (68, 768), (75, 768), (76, 768), (77, 768),
    (83, 1536), (90, 1536), (96, 1536), (102, 768), (104, 5952), (105, 2976),
    (109, 496), (111, 496), (112, 496), (114, 304), (115, 496), (116, 496),
    (118, 304), (119, 496), (120, 496), (123, 496), (124, 496), (145, 192),
    (146, 192), (149, 192), (150, 192), (153, 445), (154, 496), (156, 253),
    (158, 496), (159, 496), (160, 304), (177, 26288), (178, 3472), (179, 4464),
    (180, 4464), (181, 4464), (182, 2016), (183, 62496), (184, 5952), (185, 5952),
    (186, 2976), (187, 62496), (188, 5952), (189, 5952), (190, 2976), (191, 62496),
    (192, 5952), (193, 5952), (194, 2976), (195, 72117), (196, 8256), (197, 5376),
    (198, 672), (199, 72288), (200, 8256), (201, 5376), (202, 2208), (203, 60039),
    (204, 8256), (205, 4617), (206, 672), (207, 4464), (208, 43872), (209, 5568),
    (210, 4032), (211, 1440), (212, 32), (213, 992), (214, 20832), (215, 1984),
    (216, 1984), (217, 992), (218, 5952), (219, 992), (222, 2688), (224, 448),
    (230, 960), (232, 1984), (235, 32), (240, 3437), (241, 1920), (243, 2698),
    (244, 576), (247, 992), (248, 576), (252, 992), (258, 51), (261, 272),
    (266, 720), (267, 720), (268, 720), (270, 720), (286, 768), (287, 768),
    (289, 768), (290, 768), (291, 768), (303, 992), (306, 992), (309, 992),
    (311, 304), (312, 304), (313, 304), (314, 304), (315, 304), (316, 304),
    (317, 51), (318, 51), (319, 51), (322, 688), (326, 688), (329, 992),
    (331, 1264), (332, 5952), (333, 2976), (336, 2976), (339, 5952), (340, 2976),
    (343, 2976), (347, 5952), (348, 2976), (351, 2976), (355, 17472), (356, 12768),
    (357, 8064), (358, 4032), (359, 13325), (360, 8621), (361, 9178), (362, 16014),
    (363, 8256), (364, 5088), (365, 1920), (366, 960), (367, 4128), (368, 960),
    (370, 3840), (371, 12804), (372, 8859), (373, 4914), (374, 1641), (375, 7918),
    (376, 3973), (377, 3032), (378, 6912), (379, 7488), (380, 4896), (381, 2304),
    (382, 1152), (383, 3936), (384, 1344), (385, 384), (387, 1984), (388, 992),
    (392, 992), (396, 4016), (397, 3024), (398, 3024), (399, 2256), (400, 2016),
    (401, 3792), (402, 2528), (403, 32)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node8_checked : check (⟨[(265, -1)], -1⟩ :: ⟨[(224, 1)], 13⟩ :: rows) node8 = true :=
  by decide +kernel

private def node2 : Refutation 314 :=
  .split 265 0 node3 node8

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node2_checked : check (⟨[(224, 1)], 13⟩ :: rows) node2 = true :=
  Bool.and_eq_true_iff.mpr ⟨node3_checked, node8_checked⟩

private def node9 : Refutation 314 :=
  (.combination [
    (0, 93898), (1, 234050), (2, 103760), (5, 5362), (6, 5362), (13, 5362),
    (14, 10724), (18, 10724), (19, 10724), (22, 10724), (23, 10724), (27, 10724),
    (29, 5362), (30, 5362), (35, 5362), (38, 5362), (41, 5362), (42, 5362),
    (46, 5362), (49, 5362), (54, 5362), (56, 5362), (62, 5362), (64, 5362),
    (66, 5362), (67, 5362), (71, 5362), (83, 10724), (84, 5362), (85, 498),
    (86, 498), (87, 498), (88, 498), (89, 11222), (90, 11222), (95, 10724),
    (96, 10724), (101, 5362), (102, 10724), (103, 182357), (104, 116498), (105, 4813),
    (106, 4813), (107, 4813), (110, 8570), (111, 13383), (112, 3757), (113, 15445),
    (114, 8570), (115, 13383), (116, 15445), (117, 15445), (118, 8570), (119, 13383),
    (120, 3757), (121, 3757), (122, 8570), (123, 13383), (124, 15445), (125, 3757),
    (127, 4813), (128, 11688), (130, 7240), (131, 11688), (134, 6875), (138, 4813),
    (139, 11688), (140, 11688), (142, 6875), (143, 11688), (146, 6875), (147, 11688),
    (150, 6875), (153, 4813), (154, 11688), (158, 4813), (159, 11688), (160, 7240),
    (161, 6875), (162, 7240), (163, 5058), (164, 11933), (165, 7120), (166, 120),
    (167, 120), (168, 4813), (171, 7240), (172, 7240), (173, 6875), (174, 7240),
    (175, 5058), (176, 930256), (177, 147757), (178, 156647), (179, 156647), (180, 147757),
    (181, 112590), (182, 2345079), (183, 250136), (184, 217421), (185, 98896), (186, 2345973),
    (187, 250136), (188, 194045), (189, 87674), (190, 2339103), (191, 250136), (192, 217421),
    (193, 98398), (194, 2339103), (195, 250136), (196, 217421), (197, 98398), (198, 2345079),
    (199, 250136), (200, 217421), (201, 98896), (202, 2345973), (203, 250136), (204, 194045),
    (205, 87674), (206, 112590), (207, 1830234), (208, 189842), (209, 174308), (210, 79387),
    (212, 55452), (213, 548268), (214, 67750), (215, 52216), (216, 18341), (217, 53340),
    (218, 8890), (219, 53340), (220, 8890), (221, 31068), (222, 52344), (223, 13902),
    (224, 52344), (225, 31068), (226, 13902), (229, 22104), (230, 22104), (231, 61046),
    (234, 11024), (235, 11024), (236, 13086), (237, 37394), (238, 12920), (239, 12920),
    (240, 13086), (242, 37394), (243, 7767), (244, 7767), (246, 8890), (247, 2767),
    (248, 2767), (249, 8890), (251, 9626), (252, 9626), (258, 5178), (259, 5178),
    (264, 43997), (265, 52887), (266, 52887), (267, 43997), (268, 20210), (269, 20210),
    (270, 12738), (274, 5362), (275, 5362), (278, 5362), (280, 498), (281, 5362),
    (286, 5362), (287, 498), (289, 5362), (292, 498), (295, 498), (300, 4493),
    (301, 11688), (302, 25071), (303, 4568), (305, 13383), (307, 11688), (308, 25071),
    (309, 4448), (310, 11688), (311, 4448), (312, 25071), (313, 11688), (314, 4568),
    (315, 25071), (318, 13383), (319, 4493), (320, 2062), (322, 11688), (325, 5058),
    (326, 5058), (327, 2062), (328, 11688), (331, 276308), (332, 157783), (333, 39258),
    (334, 19629), (335, 138154), (336, 19629), (338, 250136), (339, 143765), (340, 37394),
    (341, 18697), (342, 125068), (343, 18697), (344, 74788), (346, 279296), (347, 160273),
    (348, 41250), (349, 20625), (350, 140478), (351, 21455), (352, 1660), (354, 279296),
    (355, 160273), (356, 41250), (357, 20625), (358, 140478), (359, 21455), (360, 1660),
    (362, 276308), (363, 157783), (364, 39258), (365, 19629), (366, 138154), (367, 19629),
    (370, 250136), (371, 143765), (372, 37394), (373, 18697), (374, 125068), (375, 18697),
    (377, 74788), (378, 205376), (379, 110455), (380, 15534), (382, 102688), (383, 7767),
    (386, 83284), (387, 49409), (388, 15534), (391, 41642), (392, 7767), (395, 97017),
    (396, 98851), (397, 98851), (398, 97017), (399, 93338), (400, 93338), (401, 77954),
    (402, 7888)])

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
  | false => {13}
  | true => {0, 1, 2, 3, 4, 11, 14}

private def exposures : List (Bool × Q9MonochromaticProfiles.Mask) := [(false, 13), (true, 0), (true, 1), (true, 2), (true, 3), (true, 4), (true, 11), (true, 14)]

private def columns : Vector Q9ProfileRows.Variable 314 :=
  ⟨profileColumns layout exposures, by decide +kernel⟩

private def specs : List Spec := [
  .chosenSum false true,
  .oppositeSum false true,
  .freeSum false false,
  .edgeSum false 0 true,
  .edgeSum false 2 true,
  .edgeSum false 3 true,
  .chosenDegree false 0 true,
  .chosenDegree false 0 false,
  .oppositeDegree false 0 false,
  .edgeTarget false 0 0,
  .edgeTarget false 0 1,
  .edgeSource false 0 2,
  .edgeTarget false 0 2,
  .edgeSource false 0 3,
  .chosenDegree false 1 true,
  .oppositeDegree false 1 false,
  .edgeTarget false 1 0,
  .edgeSource false 1 2,
  .edgeSource false 1 3,
  .chosenDegree false 2 true,
  .oppositeDegree false 2 false,
  .edgeSource false 2 2,
  .edgeSource false 2 3,
  .chosenDegree false 3 true,
  .oppositeDegree false 3 false,
  .edgeTarget false 3 0,
  .edgeSource false 3 2,
  .edgeSource false 3 3,
  .edgeTarget false 3 3,
  .chosenDegree false 4 true,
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
  .chosenDegree false 6 true,
  .oppositeDegree false 6 false,
  .edgeTarget false 6 0,
  .edgeTarget false 6 2,
  .edgeTarget false 6 3,
  .chosenDegree false 7 true,
  .chosenDegree false 7 false,
  .oppositeDegree false 7 true,
  .oppositeDegree false 7 false,
  .edgeTarget false 7 0,
  .edgeSource false 7 1,
  .edgeTarget false 7 2,
  .edgeSource false 7 3,
  .chosenDegree false 8 true,
  .chosenDegree false 8 false,
  .oppositeDegree false 8 false,
  .edgeSource false 8 0,
  .edgeSource false 8 1,
  .edgeTarget false 8 1,
  .edgeSource false 8 2,
  .edgeTarget false 8 3,
  .chosenDegree false 9 true,
  .oppositeDegree false 9 true,
  .oppositeDegree false 9 false,
  .edgeTarget false 9 3,
  .chosenDegree false 10 true,
  .oppositeDegree false 10 false,
  .edgeSource false 10 1,
  .edgeTarget false 10 2,
  .edgeTarget false 10 3,
  .chosenDegree false 11 true,
  .chosenDegree false 11 false,
  .oppositeDegree false 11 false,
  .edgeSource false 11 0,
  .edgeSource false 11 1,
  .edgeSource false 11 2,
  .edgeTarget false 11 3,
  .chosenDegree false 12 true,
  .chosenDegree false 12 false,
  .oppositeDegree false 12 true,
  .oppositeDegree false 12 false,
  .edgeSource false 12 2,
  .edgeTarget false 12 2,
  .edgeTarget false 12 3,
  .chosenDegree false 13 false,
  .oppositeDegree false 13 true,
  .edgeTarget false 13 0,
  .edgeTarget false 13 1,
  .edgeTarget false 13 2,
  .edgeTarget false 13 3,
  .chosenDegree false 14 true,
  .chosenDegree false 14 false,
  .oppositeDegree false 14 true,
  .edgeSource false 14 1,
  .edgeSource false 14 2,
  .edgeSource false 14 3,
  .chosenDegree false 15 false,
  .oppositeDegree false 15 true,
  .oppositeDegree false 15 false,
  .edgeTarget false 15 0,
  .edgeTarget false 15 2,
  .edgeTarget false 15 3,
  .chosenSum true true,
  .oppositeSum true true,
  .freeSum true true,
  .edgeSum true 0 true,
  .edgeSum true 1 true,
  .edgeSum true 2 false,
  .edgeSum true 3 false,
  .chosenDegree true 0 false,
  .oppositeDegree true 0 true,
  .edgeTarget true 0 2,
  .edgeTarget true 0 3,
  .chosenDegree true 1 false,
  .oppositeDegree true 1 true,
  .edgeTarget true 1 2,
  .edgeTarget true 1 3,
  .chosenDegree true 2 false,
  .oppositeDegree true 2 true,
  .edgeTarget true 2 2,
  .edgeTarget true 2 3,
  .chosenDegree true 3 false,
  .oppositeDegree true 3 true,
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
  .oppositeDegree true 5 false,
  .edgeSource true 5 1,
  .chosenDegree true 6 true,
  .chosenDegree true 6 false,
  .oppositeDegree true 6 true,
  .edgeSource true 6 0,
  .chosenDegree true 7 true,
  .chosenDegree true 7 false,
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
  .chosenDegree true 10 false,
  .oppositeDegree true 10 true,
  .edgeSource true 10 1,
  .edgeTarget true 10 1,
  .chosenDegree true 11 true,
  .chosenDegree true 11 false,
  .oppositeDegree true 11 true,
  .edgeTarget true 11 1,
  .edgeTarget true 11 2,
  .chosenDegree true 12 true,
  .oppositeDegree true 12 false,
  .edgeTarget true 12 0,
  .chosenDegree true 13 true,
  .oppositeDegree true 13 false,
  .edgeSource true 13 0,
  .edgeSource true 13 1,
  .chosenDegree true 14 true,
  .chosenDegree true 14 false,
  .oppositeDegree true 14 true,
  .edgeTarget true 14 0,
  .edgeTarget true 14 1,
  .chosenDegree true 15 true,
  .oppositeDegree true 15 false,
  .edgeTarget true 15 1,
  .directionSum true,
  .totalCap 0,
  .totalCap 1,
  .totalCap 2,
  .totalCap 3,
  .totalCap 4,
  .mixedOneHot 5 false,
  .mixedChosen false 5 false,
  .mixedChosen true 5 false,
  .mixedOpposite 5,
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
  .exposureLink true 0 3,
  .exposureCap true 0,
  .exposureLink true 3 2,
  .exposureCap true 3,
  .exposureLink true 4 3,
  .exposureLink true 4 0,
  .exposureCap true 4,
  .exposureLink true 11 1,
  .exposureLink true 11 2,
  .exposureCap true 11,
  .exposureLink true 14 0,
  .exposureCap true 14,
  .midpointJoint 13 4 12 0 3,
  .midpointJoint 13 11 15 1 2,
  .midpointJoint 13 14 15 1 0,
  .crossOpposite false 13 0,
  .crossOpposite false 13 1,
  .crossOpposite false 13 2,
  .crossOpposite false 13 3,
  .receiver false 5,
  .receiver false 6,
  .receiver false 7,
  .receiver false 8,
  .receiver false 9,
  .mixedFiveOpposite false 9,
  .receiver false 10,
  .receiver false 12,
  .receiver false 15,
  .exposedForeign false 13 0,
  .edgeOverlap true 4 2,
  .crossOpposite true 4 3,
  .crossOpposite true 11 2,
  .edgeOverlap true 11 3,
  .crossOpposite true 14 0,
  .edgeOverlap true 14 2,
  .edgeOverlap true 14 3,
  .mixedFiveOpposite true 6,
  .mixedFree true 7,
  .mixedFree true 8,
  .mixedFree true 10,
  .mixedFiveOpposite true 10,
  .mixedFree true 12,
  .mixedFree true 15,
  .oppositeZero true 0,
  .oppositeZero true 1,
  .oppositeZero true 3,
  .nonneg (.chosen true 13),
  .nonneg (.opposite false 0),
  .nonneg (.opposite false 1),
  .nonneg (.opposite false 2),
  .nonneg (.opposite false 3),
  .nonneg (.opposite false 4),
  .nonneg (.opposite false 11),
  .nonneg (.opposite false 14),
  .nonneg (.free false 1),
  .nonneg (.free false 2),
  .nonneg (.free false 3),
  .nonneg (.free false 4),
  .nonneg (.free false 11),
  .nonneg (.free false 14),
  .nonneg (.edge false 0 1),
  .nonneg (.edge false 5 0),
  .nonneg (.edge false 5 2),
  .nonneg (.edge false 5 3),
  .nonneg (.edge false 6 1),
  .nonneg (.edge false 6 2),
  .nonneg (.edge false 7 2),
  .nonneg (.edge false 8 1),
  .nonneg (.edge false 8 3),
  .nonneg (.edge false 9 1),
  .nonneg (.edge false 9 2),
  .nonneg (.edge false 9 3),
  .nonneg (.edge false 10 0),
  .nonneg (.edge false 10 3),
  .nonneg (.edge false 11 3),
  .nonneg (.edge false 12 0),
  .nonneg (.edge false 12 1),
  .nonneg (.edge false 14 0),
  .nonneg (.edge false 15 1),
  .nonneg (.edge true 1 0),
  .nonneg (.edge true 1 1),
  .nonneg (.edge true 2 0),
  .nonneg (.edge true 2 1),
  .nonneg (.edge true 4 2),
  .nonneg (.edge true 5 0),
  .nonneg (.edge true 5 2),
  .nonneg (.edge true 5 3),
  .nonneg (.edge true 6 1),
  .nonneg (.edge true 6 2),
  .nonneg (.edge true 6 3),
  .nonneg (.edge true 7 0),
  .nonneg (.edge true 7 2),
  .nonneg (.edge true 7 3),
  .nonneg (.edge true 8 1),
  .nonneg (.edge true 8 2),
  .nonneg (.edge true 8 3),
  .nonneg (.edge true 9 1),
  .nonneg (.edge true 9 2),
  .nonneg (.edge true 9 3),
  .nonneg (.edge true 10 0),
  .nonneg (.edge true 10 2),
  .nonneg (.edge true 10 3),
  .nonneg (.edge true 11 3),
  .nonneg (.edge true 12 1),
  .nonneg (.edge true 12 2),
  .nonneg (.edge true 12 3),
  .nonneg (.edge true 13 0),
  .nonneg (.edge true 13 1),
  .nonneg (.edge true 13 2),
  .nonneg (.edge true 13 3),
  .nonneg (.edge true 15 0),
  .nonneg (.edge true 15 2),
  .nonneg (.edge true 15 3),
  .directionLower false,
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
  .nonneg (.mix 6 5 1),
  .nonneg (.mix 7 1 1),
  .nonneg (.mix 7 1 2),
  .nonneg (.mix 7 1 3),
  .nonneg (.mix 7 1 4),
  .nonneg (.mix 7 2 1),
  .nonneg (.mix 7 2 2),
  .nonneg (.mix 7 3 1),
  .nonneg (.mix 7 4 1),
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
  .chosenZero false 3,
  .chosenZero false 4,
  .chosenZero false 11,
  .chosenZero false 14,
  .chosenZero true 13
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

end Q9DisconnectedEightReplay17
