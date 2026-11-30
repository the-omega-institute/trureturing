/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9DisconnectedEightReplay21
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact integer refutation for a disconnected eight-pure representative. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9IntegerProfileReplay
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9DisconnectedRowCatalogue

-- Generated from disconnected-exact.jsonl line 21 by generate.py.
-- Pure false masks [0, 1, 2, 4, 8] and pure true masks [7, 11, 13].
-- Row comments name the source and its explicit colour, mask and axis arguments.
-- Lean checks the annotations against the exact sparse rows and layout.

/-! Verified row and integer certificates for a transverse orbit representative. -/

set_option autoImplicit false

namespace Q9DisconnectedEightReplay21
open D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9IntegerProfileReplay

private def rows : List (Row 313) := [
  -- 0 matrix[0] lower · Q9ProfileRows.chosen_sum(false) [equality, right ≤ left]
  ⟨[(0, -1), (1, -1), (2, -1), (3, -1), (4, -1), (5, -1), (6, -1), (7, -1), (8, -1), (9, -1), (10, -1), (11, -1), (12, -1), (13, -1), (14, -1), (15, -1), (224, 3)], 0⟩,
  -- 1 matrix[1] lower · Q9ProfileRows.opposite_sum(false) [equality, right ≤ left]
  ⟨[(32, -1), (33, -1), (34, -1), (35, -1), (36, -1), (37, -1), (38, -1), (39, -1), (40, -1), (41, -1), (42, -1), (43, -1), (44, -1), (45, -1), (46, -1), (47, -1), (224, 3)], 0⟩,
  -- 2 matrix[2] lower · Q9ProfileRows.free_sum(false) [equality, right ≤ left]
  ⟨[(64, -1), (65, -1), (66, -1), (67, -1), (68, -1), (69, -1), (70, -1), (71, -1), (72, -1), (73, -1), (74, -1), (75, -1), (76, -1), (77, -1), (78, -1), (79, -1), (224, 5)], 0⟩,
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
  -- 8 matrix[5] upper · Q9ProfileRows.edge_sum(false, 2) [equality, left ≤ right]
  ⟨[(98, 1), (102, 1), (106, 1), (110, 1), (114, 1), (118, 1), (122, 1), (126, 1), (130, 1), (134, 1), (138, 1), (142, 1), (146, 1), (150, 1), (154, 1), (158, 1), (224, -1)], 0⟩,
  -- 9 matrix[6] lower · Q9ProfileRows.edge_sum(false, 3) [equality, right ≤ left]
  ⟨[(99, -1), (103, -1), (107, -1), (111, -1), (115, -1), (119, -1), (123, -1), (127, -1), (131, -1), (135, -1), (139, -1), (143, -1), (147, -1), (151, -1), (155, -1), (159, -1), (224, 1)], 0⟩,
  -- 10 matrix[6] upper · Q9ProfileRows.edge_sum(false, 3) [equality, left ≤ right]
  ⟨[(99, 1), (103, 1), (107, 1), (111, 1), (115, 1), (119, 1), (123, 1), (127, 1), (131, 1), (135, 1), (139, 1), (143, 1), (147, 1), (151, 1), (155, 1), (159, 1), (224, -1)], 0⟩,
  -- 11 matrix[7] upper · Q9ProfileRows.chosen_degree(false, 0) [equality, left ≤ right]
  ⟨[(0, 3), (64, -1), (96, -1), (97, -1), (98, -1), (99, -1)], 0⟩,
  -- 12 matrix[8] lower · Q9ProfileRows.opposite_degree(false, 0) [equality, right ≤ left]
  ⟨[(32, -3), (64, 1), (100, 1), (105, 1), (114, 1), (131, 1)], 0⟩,
  -- 13 matrix[10] upper · Q9ProfileRows.edge_target(false, 0, 0)
  ⟨[(33, -1), (96, 1)], 0⟩,
  -- 14 matrix[14] upper · Q9ProfileRows.edge_target(false, 0, 1)
  ⟨[(34, -1), (97, 1)], 0⟩,
  -- 15 matrix[18] upper · Q9ProfileRows.edge_target(false, 0, 2)
  ⟨[(36, -1), (98, 1)], 0⟩,
  -- 16 matrix[22] upper · Q9ProfileRows.edge_target(false, 0, 3)
  ⟨[(40, -1), (99, 1)], 0⟩,
  -- 17 matrix[25] upper · Q9ProfileRows.chosen_degree(false, 1) [equality, left ≤ right]
  ⟨[(1, 3), (65, -1), (100, -1), (101, -1), (102, -1), (103, -1)], 0⟩,
  -- 18 matrix[26] lower · Q9ProfileRows.opposite_degree(false, 1) [equality, right ≤ left]
  ⟨[(33, -3), (65, 1), (96, 1), (109, 1), (118, 1), (135, 1)], 0⟩,
  -- 19 matrix[32] upper · Q9ProfileRows.edge_target(false, 1, 1)
  ⟨[(35, -1), (101, 1)], 0⟩,
  -- 20 matrix[36] upper · Q9ProfileRows.edge_target(false, 1, 2)
  ⟨[(37, -1), (102, 1)], 0⟩,
  -- 21 matrix[40] upper · Q9ProfileRows.edge_target(false, 1, 3)
  ⟨[(41, -1), (103, 1)], 0⟩,
  -- 22 matrix[43] lower · Q9ProfileRows.chosen_degree(false, 2) [equality, right ≤ left]
  ⟨[(2, -3), (66, 1), (104, 1), (105, 1), (106, 1), (107, 1)], 0⟩,
  -- 23 matrix[43] upper · Q9ProfileRows.chosen_degree(false, 2) [equality, left ≤ right]
  ⟨[(2, 3), (66, -1), (104, -1), (105, -1), (106, -1), (107, -1)], 0⟩,
  -- 24 matrix[44] lower · Q9ProfileRows.opposite_degree(false, 2) [equality, right ≤ left]
  ⟨[(34, -3), (66, 1), (97, 1), (108, 1), (122, 1), (139, 1)], 0⟩,
  -- 25 matrix[44] upper · Q9ProfileRows.opposite_degree(false, 2) [equality, left ≤ right]
  ⟨[(34, 3), (66, -1), (97, -1), (108, -1), (122, -1), (139, -1)], 0⟩,
  -- 26 matrix[46] upper · Q9ProfileRows.edge_target(false, 2, 0)
  ⟨[(35, -1), (104, 1)], 0⟩,
  -- 27 matrix[54] upper · Q9ProfileRows.edge_target(false, 2, 2)
  ⟨[(38, -1), (106, 1)], 0⟩,
  -- 28 matrix[58] upper · Q9ProfileRows.edge_target(false, 2, 3)
  ⟨[(42, -1), (107, 1)], 0⟩,
  -- 29 matrix[61] lower · Q9ProfileRows.chosen_degree(false, 3) [equality, right ≤ left]
  ⟨[(3, -3), (67, 1), (108, 1), (109, 1), (110, 1), (111, 1)], 0⟩,
  -- 30 matrix[61] upper · Q9ProfileRows.chosen_degree(false, 3) [equality, left ≤ right]
  ⟨[(3, 3), (67, -1), (108, -1), (109, -1), (110, -1), (111, -1)], 0⟩,
  -- 31 matrix[62] lower · Q9ProfileRows.opposite_degree(false, 3) [equality, right ≤ left]
  ⟨[(35, -3), (67, 1), (101, 1), (104, 1), (126, 1), (143, 1)], 0⟩,
  -- 32 matrix[62] upper · Q9ProfileRows.opposite_degree(false, 3) [equality, left ≤ right]
  ⟨[(35, 3), (67, -1), (101, -1), (104, -1), (126, -1), (143, -1)], 0⟩,
  -- 33 matrix[72] upper · Q9ProfileRows.edge_target(false, 3, 2)
  ⟨[(39, -1), (110, 1)], 0⟩,
  -- 34 matrix[76] upper · Q9ProfileRows.edge_target(false, 3, 3)
  ⟨[(43, -1), (111, 1)], 0⟩,
  -- 35 matrix[79] upper · Q9ProfileRows.chosen_degree(false, 4) [equality, left ≤ right]
  ⟨[(4, 3), (68, -1), (112, -1), (113, -1), (114, -1), (115, -1)], 0⟩,
  -- 36 matrix[80] lower · Q9ProfileRows.opposite_degree(false, 4) [equality, right ≤ left]
  ⟨[(36, -3), (68, 1), (98, 1), (116, 1), (121, 1), (147, 1)], 0⟩,
  -- 37 matrix[82] upper · Q9ProfileRows.edge_target(false, 4, 0)
  ⟨[(37, -1), (112, 1)], 0⟩,
  -- 38 matrix[86] upper · Q9ProfileRows.edge_target(false, 4, 1)
  ⟨[(38, -1), (113, 1)], 0⟩,
  -- 39 matrix[94] upper · Q9ProfileRows.edge_target(false, 4, 3)
  ⟨[(44, -1), (115, 1)], 0⟩,
  -- 40 matrix[97] lower · Q9ProfileRows.chosen_degree(false, 5) [equality, right ≤ left]
  ⟨[(5, -3), (69, 1), (116, 1), (117, 1), (118, 1), (119, 1)], 0⟩,
  -- 41 matrix[97] upper · Q9ProfileRows.chosen_degree(false, 5) [equality, left ≤ right]
  ⟨[(5, 3), (69, -1), (116, -1), (117, -1), (118, -1), (119, -1)], 0⟩,
  -- 42 matrix[98] lower · Q9ProfileRows.opposite_degree(false, 5) [equality, right ≤ left]
  ⟨[(37, -3), (69, 1), (102, 1), (112, 1), (125, 1), (151, 1)], 0⟩,
  -- 43 matrix[104] upper · Q9ProfileRows.edge_target(false, 5, 1)
  ⟨[(39, -1), (117, 1)], 0⟩,
  -- 44 matrix[111] upper · Q9ProfileRows.edge_source(false, 5, 3)
  ⟨[(5, -1), (119, 1)], 0⟩,
  -- 45 matrix[112] upper · Q9ProfileRows.edge_target(false, 5, 3)
  ⟨[(45, -1), (119, 1)], 0⟩,
  -- 46 matrix[115] lower · Q9ProfileRows.chosen_degree(false, 6) [equality, right ≤ left]
  ⟨[(6, -3), (70, 1), (120, 1), (121, 1), (122, 1), (123, 1)], 0⟩,
  -- 47 matrix[116] lower · Q9ProfileRows.opposite_degree(false, 6) [equality, right ≤ left]
  ⟨[(38, -3), (70, 1), (106, 1), (113, 1), (124, 1), (155, 1)], 0⟩,
  -- 48 matrix[116] upper · Q9ProfileRows.opposite_degree(false, 6) [equality, left ≤ right]
  ⟨[(38, 3), (70, -1), (106, -1), (113, -1), (124, -1), (155, -1)], 0⟩,
  -- 49 matrix[118] upper · Q9ProfileRows.edge_target(false, 6, 0)
  ⟨[(39, -1), (120, 1)], 0⟩,
  -- 50 matrix[129] upper · Q9ProfileRows.edge_source(false, 6, 3)
  ⟨[(6, -1), (123, 1)], 0⟩,
  -- 51 matrix[133] lower · Q9ProfileRows.chosen_degree(false, 7) [equality, right ≤ left]
  ⟨[(7, -3), (71, 1), (124, 1), (125, 1), (126, 1), (127, 1)], 0⟩,
  -- 52 matrix[134] upper · Q9ProfileRows.opposite_degree(false, 7) [equality, left ≤ right]
  ⟨[(39, 3), (71, -1), (110, -1), (117, -1), (120, -1), (159, -1)], 0⟩,
  -- 53 matrix[135] upper · Q9ProfileRows.edge_source(false, 7, 0)
  ⟨[(7, -1), (124, 1)], 0⟩,
  -- 54 matrix[143] upper · Q9ProfileRows.edge_source(false, 7, 2)
  ⟨[(7, -1), (126, 1)], 0⟩,
  -- 55 matrix[147] upper · Q9ProfileRows.edge_source(false, 7, 3)
  ⟨[(7, -1), (127, 1)], 0⟩,
  -- 56 matrix[151] upper · Q9ProfileRows.chosen_degree(false, 8) [equality, left ≤ right]
  ⟨[(8, 3), (72, -1), (128, -1), (129, -1), (130, -1), (131, -1)], 0⟩,
  -- 57 matrix[152] lower · Q9ProfileRows.opposite_degree(false, 8) [equality, right ≤ left]
  ⟨[(40, -3), (72, 1), (99, 1), (132, 1), (137, 1), (146, 1)], 0⟩,
  -- 58 matrix[154] upper · Q9ProfileRows.edge_target(false, 8, 0)
  ⟨[(41, -1), (128, 1)], 0⟩,
  -- 59 matrix[158] upper · Q9ProfileRows.edge_target(false, 8, 1)
  ⟨[(42, -1), (129, 1)], 0⟩,
  -- 60 matrix[162] upper · Q9ProfileRows.edge_target(false, 8, 2)
  ⟨[(44, -1), (130, 1)], 0⟩,
  -- 61 matrix[169] lower · Q9ProfileRows.chosen_degree(false, 9) [equality, right ≤ left]
  ⟨[(9, -3), (73, 1), (132, 1), (133, 1), (134, 1), (135, 1)], 0⟩,
  -- 62 matrix[169] upper · Q9ProfileRows.chosen_degree(false, 9) [equality, left ≤ right]
  ⟨[(9, 3), (73, -1), (132, -1), (133, -1), (134, -1), (135, -1)], 0⟩,
  -- 63 matrix[170] lower · Q9ProfileRows.opposite_degree(false, 9) [equality, right ≤ left]
  ⟨[(41, -3), (73, 1), (103, 1), (128, 1), (141, 1), (150, 1)], 0⟩,
  -- 64 matrix[176] upper · Q9ProfileRows.edge_target(false, 9, 1)
  ⟨[(43, -1), (133, 1)], 0⟩,
  -- 65 matrix[179] upper · Q9ProfileRows.edge_source(false, 9, 2)
  ⟨[(9, -1), (134, 1)], 0⟩,
  -- 66 matrix[180] upper · Q9ProfileRows.edge_target(false, 9, 2)
  ⟨[(45, -1), (134, 1)], 0⟩,
  -- 67 matrix[187] lower · Q9ProfileRows.chosen_degree(false, 10) [equality, right ≤ left]
  ⟨[(10, -3), (74, 1), (136, 1), (137, 1), (138, 1), (139, 1)], 0⟩,
  -- 68 matrix[188] lower · Q9ProfileRows.opposite_degree(false, 10) [equality, right ≤ left]
  ⟨[(42, -3), (74, 1), (107, 1), (129, 1), (140, 1), (154, 1)], 0⟩,
  -- 69 matrix[188] upper · Q9ProfileRows.opposite_degree(false, 10) [equality, left ≤ right]
  ⟨[(42, 3), (74, -1), (107, -1), (129, -1), (140, -1), (154, -1)], 0⟩,
  -- 70 matrix[190] upper · Q9ProfileRows.edge_target(false, 10, 0)
  ⟨[(43, -1), (136, 1)], 0⟩,
  -- 71 matrix[197] upper · Q9ProfileRows.edge_source(false, 10, 2)
  ⟨[(10, -1), (138, 1)], 0⟩,
  -- 72 matrix[205] lower · Q9ProfileRows.chosen_degree(false, 11) [equality, right ≤ left]
  ⟨[(11, -3), (75, 1), (140, 1), (141, 1), (142, 1), (143, 1)], 0⟩,
  -- 73 matrix[206] upper · Q9ProfileRows.opposite_degree(false, 11) [equality, left ≤ right]
  ⟨[(43, 3), (75, -1), (111, -1), (133, -1), (136, -1), (158, -1)], 0⟩,
  -- 74 matrix[207] upper · Q9ProfileRows.edge_source(false, 11, 0)
  ⟨[(11, -1), (140, 1)], 0⟩,
  -- 75 matrix[215] upper · Q9ProfileRows.edge_source(false, 11, 2)
  ⟨[(11, -1), (142, 1)], 0⟩,
  -- 76 matrix[219] upper · Q9ProfileRows.edge_source(false, 11, 3)
  ⟨[(11, -1), (143, 1)], 0⟩,
  -- 77 matrix[223] lower · Q9ProfileRows.chosen_degree(false, 12) [equality, right ≤ left]
  ⟨[(12, -3), (76, 1), (144, 1), (145, 1), (146, 1), (147, 1)], 0⟩,
  -- 78 matrix[224] lower · Q9ProfileRows.opposite_degree(false, 12) [equality, right ≤ left]
  ⟨[(44, -3), (76, 1), (115, 1), (130, 1), (148, 1), (153, 1)], 0⟩,
  -- 79 matrix[224] upper · Q9ProfileRows.opposite_degree(false, 12) [equality, left ≤ right]
  ⟨[(44, 3), (76, -1), (115, -1), (130, -1), (148, -1), (153, -1)], 0⟩,
  -- 80 matrix[226] upper · Q9ProfileRows.edge_target(false, 12, 0)
  ⟨[(45, -1), (144, 1)], 0⟩,
  -- 81 matrix[229] upper · Q9ProfileRows.edge_source(false, 12, 1)
  ⟨[(12, -1), (145, 1)], 0⟩,
  -- 82 matrix[230] upper · Q9ProfileRows.edge_target(false, 12, 1)
  ⟨[(46, -1), (145, 1)], 0⟩,
  -- 83 matrix[241] lower · Q9ProfileRows.chosen_degree(false, 13) [equality, right ≤ left]
  ⟨[(13, -3), (77, 1), (148, 1), (149, 1), (150, 1), (151, 1)], 0⟩,
  -- 84 matrix[242] upper · Q9ProfileRows.opposite_degree(false, 13) [equality, left ≤ right]
  ⟨[(45, 3), (77, -1), (119, -1), (134, -1), (144, -1), (157, -1)], 0⟩,
  -- 85 matrix[243] upper · Q9ProfileRows.edge_source(false, 13, 0)
  ⟨[(13, -1), (148, 1)], 0⟩,
  -- 86 matrix[247] upper · Q9ProfileRows.edge_source(false, 13, 1)
  ⟨[(13, -1), (149, 1)], 0⟩,
  -- 87 matrix[259] lower · Q9ProfileRows.chosen_degree(false, 14) [equality, right ≤ left]
  ⟨[(14, -3), (78, 1), (152, 1), (153, 1), (154, 1), (155, 1)], 0⟩,
  -- 88 matrix[260] upper · Q9ProfileRows.opposite_degree(false, 14) [equality, left ≤ right]
  ⟨[(46, 3), (78, -1), (123, -1), (138, -1), (145, -1), (156, -1)], 0⟩,
  -- 89 matrix[261] upper · Q9ProfileRows.edge_source(false, 14, 0)
  ⟨[(14, -1), (152, 1)], 0⟩,
  -- 90 matrix[262] upper · Q9ProfileRows.edge_target(false, 14, 0)
  ⟨[(47, -1), (152, 1)], 0⟩,
  -- 91 matrix[277] lower · Q9ProfileRows.chosen_degree(false, 15) [equality, right ≤ left]
  ⟨[(15, -3), (79, 1), (156, 1), (157, 1), (158, 1), (159, 1)], 0⟩,
  -- 92 matrix[278] upper · Q9ProfileRows.opposite_degree(false, 15) [equality, left ≤ right]
  ⟨[(47, 3), (79, -1), (127, -1), (142, -1), (149, -1), (152, -1)], 0⟩,
  -- 93 matrix[279] upper · Q9ProfileRows.edge_source(false, 15, 0)
  ⟨[(15, -1), (156, 1)], 0⟩,
  -- 94 matrix[292] upper · Q9ProfileRows.edge_target(false, 15, 3)
  ⟨[(39, -1), (159, 1)], 0⟩,
  -- 95 matrix[295] lower · Q9ProfileRows.chosen_sum(true) [equality, right ≤ left]
  ⟨[(16, -1), (17, -1), (18, -1), (19, -1), (20, -1), (21, -1), (22, -1), (23, -1), (24, -1), (25, -1), (26, -1), (27, -1), (28, -1), (29, -1), (30, -1), (31, -1), (225, 3)], 0⟩,
  -- 96 matrix[296] lower · Q9ProfileRows.opposite_sum(true) [equality, right ≤ left]
  ⟨[(48, -1), (49, -1), (50, -1), (51, -1), (52, -1), (53, -1), (54, -1), (55, -1), (56, -1), (57, -1), (58, -1), (59, -1), (60, -1), (61, -1), (62, -1), (63, -1), (225, 3)], 0⟩,
  -- 97 matrix[298] lower · Q9ProfileRows.edge_sum(true, 0) [equality, right ≤ left]
  ⟨[(160, -1), (164, -1), (168, -1), (172, -1), (176, -1), (180, -1), (184, -1), (188, -1), (192, -1), (196, -1), (200, -1), (204, -1), (208, -1), (212, -1), (216, -1), (220, -1), (225, 1)], 0⟩,
  -- 98 matrix[298] upper · Q9ProfileRows.edge_sum(true, 0) [equality, left ≤ right]
  ⟨[(160, 1), (164, 1), (168, 1), (172, 1), (176, 1), (180, 1), (184, 1), (188, 1), (192, 1), (196, 1), (200, 1), (204, 1), (208, 1), (212, 1), (216, 1), (220, 1), (225, -1)], 0⟩,
  -- 99 matrix[299] lower · Q9ProfileRows.edge_sum(true, 1) [equality, right ≤ left]
  ⟨[(161, -1), (165, -1), (169, -1), (173, -1), (177, -1), (181, -1), (185, -1), (189, -1), (193, -1), (197, -1), (201, -1), (205, -1), (209, -1), (213, -1), (217, -1), (221, -1), (225, 1)], 0⟩,
  -- 100 matrix[300] lower · Q9ProfileRows.edge_sum(true, 2) [equality, right ≤ left]
  ⟨[(162, -1), (166, -1), (170, -1), (174, -1), (178, -1), (182, -1), (186, -1), (190, -1), (194, -1), (198, -1), (202, -1), (206, -1), (210, -1), (214, -1), (218, -1), (222, -1), (225, 1)], 0⟩,
  -- 101 matrix[301] lower · Q9ProfileRows.edge_sum(true, 3) [equality, right ≤ left]
  ⟨[(163, -1), (167, -1), (171, -1), (175, -1), (179, -1), (183, -1), (187, -1), (191, -1), (195, -1), (199, -1), (203, -1), (207, -1), (211, -1), (215, -1), (219, -1), (223, -1), (225, 1)], 0⟩,
  -- 102 matrix[302] lower · Q9ProfileRows.chosen_degree(true, 0) [equality, right ≤ left]
  ⟨[(16, -3), (80, 1), (160, 1), (161, 1), (162, 1), (163, 1)], 0⟩,
  -- 103 matrix[302] upper · Q9ProfileRows.chosen_degree(true, 0) [equality, left ≤ right]
  ⟨[(16, 3), (80, -1), (160, -1), (161, -1), (162, -1), (163, -1)], 0⟩,
  -- 104 matrix[303] lower · Q9ProfileRows.opposite_degree(true, 0) [equality, right ≤ left]
  ⟨[(48, -3), (80, 1), (164, 1), (169, 1), (178, 1), (195, 1)], 0⟩,
  -- 105 matrix[303] upper · Q9ProfileRows.opposite_degree(true, 0) [equality, left ≤ right]
  ⟨[(48, 3), (80, -1), (164, -1), (169, -1), (178, -1), (195, -1)], 0⟩,
  -- 106 matrix[304] upper · Q9ProfileRows.edge_source(true, 0, 0)
  ⟨[(16, -1), (160, 1)], 0⟩,
  -- 107 matrix[305] upper · Q9ProfileRows.edge_target(true, 0, 0)
  ⟨[(49, -1), (160, 1)], 0⟩,
  -- 108 matrix[308] upper · Q9ProfileRows.edge_source(true, 0, 1)
  ⟨[(16, -1), (161, 1)], 0⟩,
  -- 109 matrix[309] upper · Q9ProfileRows.edge_target(true, 0, 1)
  ⟨[(50, -1), (161, 1)], 0⟩,
  -- 110 matrix[313] upper · Q9ProfileRows.edge_target(true, 0, 2)
  ⟨[(52, -1), (162, 1)], 0⟩,
  -- 111 matrix[317] upper · Q9ProfileRows.edge_target(true, 0, 3)
  ⟨[(56, -1), (163, 1)], 0⟩,
  -- 112 matrix[320] upper · Q9ProfileRows.chosen_degree(true, 1) [equality, left ≤ right]
  ⟨[(17, 3), (81, -1), (164, -1), (165, -1), (166, -1), (167, -1)], 0⟩,
  -- 113 matrix[321] lower · Q9ProfileRows.opposite_degree(true, 1) [equality, right ≤ left]
  ⟨[(49, -3), (81, 1), (160, 1), (173, 1), (182, 1), (199, 1)], 0⟩,
  -- 114 matrix[323] upper · Q9ProfileRows.edge_target(true, 1, 0)
  ⟨[(48, -1), (164, 1)], 0⟩,
  -- 115 matrix[326] upper · Q9ProfileRows.edge_source(true, 1, 1)
  ⟨[(17, -1), (165, 1)], 0⟩,
  -- 116 matrix[330] upper · Q9ProfileRows.edge_source(true, 1, 2)
  ⟨[(17, -1), (166, 1)], 0⟩,
  -- 117 matrix[334] upper · Q9ProfileRows.edge_source(true, 1, 3)
  ⟨[(17, -1), (167, 1)], 0⟩,
  -- 118 matrix[338] lower · Q9ProfileRows.chosen_degree(true, 2) [equality, right ≤ left]
  ⟨[(18, -3), (82, 1), (168, 1), (169, 1), (170, 1), (171, 1)], 0⟩,
  -- 119 matrix[339] upper · Q9ProfileRows.opposite_degree(true, 2) [equality, left ≤ right]
  ⟨[(50, 3), (82, -1), (161, -1), (172, -1), (186, -1), (203, -1)], 0⟩,
  -- 120 matrix[340] upper · Q9ProfileRows.edge_source(true, 2, 0)
  ⟨[(18, -1), (168, 1)], 0⟩,
  -- 121 matrix[348] upper · Q9ProfileRows.edge_source(true, 2, 2)
  ⟨[(18, -1), (170, 1)], 0⟩,
  -- 122 matrix[352] upper · Q9ProfileRows.edge_source(true, 2, 3)
  ⟨[(18, -1), (171, 1)], 0⟩,
  -- 123 matrix[356] upper · Q9ProfileRows.chosen_degree(true, 3) [equality, left ≤ right]
  ⟨[(19, 3), (83, -1), (172, -1), (173, -1), (174, -1), (175, -1)], 0⟩,
  -- 124 matrix[357] lower · Q9ProfileRows.opposite_degree(true, 3) [equality, right ≤ left]
  ⟨[(51, -3), (83, 1), (165, 1), (168, 1), (190, 1), (207, 1)], 0⟩,
  -- 125 matrix[357] upper · Q9ProfileRows.opposite_degree(true, 3) [equality, left ≤ right]
  ⟨[(51, 3), (83, -1), (165, -1), (168, -1), (190, -1), (207, -1)], 0⟩,
  -- 126 matrix[359] upper · Q9ProfileRows.edge_target(true, 3, 0)
  ⟨[(50, -1), (172, 1)], 0⟩,
  -- 127 matrix[363] upper · Q9ProfileRows.edge_target(true, 3, 1)
  ⟨[(49, -1), (173, 1)], 0⟩,
  -- 128 matrix[374] lower · Q9ProfileRows.chosen_degree(true, 4) [equality, right ≤ left]
  ⟨[(20, -3), (84, 1), (176, 1), (177, 1), (178, 1), (179, 1)], 0⟩,
  -- 129 matrix[374] upper · Q9ProfileRows.chosen_degree(true, 4) [equality, left ≤ right]
  ⟨[(20, 3), (84, -1), (176, -1), (177, -1), (178, -1), (179, -1)], 0⟩,
  -- 130 matrix[375] lower · Q9ProfileRows.opposite_degree(true, 4) [equality, right ≤ left]
  ⟨[(52, -3), (84, 1), (162, 1), (180, 1), (185, 1), (211, 1)], 0⟩,
  -- 131 matrix[375] upper · Q9ProfileRows.opposite_degree(true, 4) [equality, left ≤ right]
  ⟨[(52, 3), (84, -1), (162, -1), (180, -1), (185, -1), (211, -1)], 0⟩,
  -- 132 matrix[376] upper · Q9ProfileRows.edge_source(true, 4, 0)
  ⟨[(20, -1), (176, 1)], 0⟩,
  -- 133 matrix[380] upper · Q9ProfileRows.edge_source(true, 4, 1)
  ⟨[(20, -1), (177, 1)], 0⟩,
  -- 134 matrix[388] upper · Q9ProfileRows.edge_source(true, 4, 3)
  ⟨[(20, -1), (179, 1)], 0⟩,
  -- 135 matrix[392] upper · Q9ProfileRows.chosen_degree(true, 5) [equality, left ≤ right]
  ⟨[(21, 3), (85, -1), (180, -1), (181, -1), (182, -1), (183, -1)], 0⟩,
  -- 136 matrix[393] lower · Q9ProfileRows.opposite_degree(true, 5) [equality, right ≤ left]
  ⟨[(53, -3), (85, 1), (166, 1), (176, 1), (189, 1), (215, 1)], 0⟩,
  -- 137 matrix[395] upper · Q9ProfileRows.edge_target(true, 5, 0)
  ⟨[(52, -1), (180, 1)], 0⟩,
  -- 138 matrix[403] upper · Q9ProfileRows.edge_target(true, 5, 2)
  ⟨[(49, -1), (182, 1)], 0⟩,
  -- 139 matrix[410] lower · Q9ProfileRows.chosen_degree(true, 6) [equality, right ≤ left]
  ⟨[(22, -3), (86, 1), (184, 1), (185, 1), (186, 1), (187, 1)], 0⟩,
  -- 140 matrix[411] upper · Q9ProfileRows.opposite_degree(true, 6) [equality, left ≤ right]
  ⟨[(54, 3), (86, -1), (170, -1), (177, -1), (188, -1), (219, -1)], 0⟩,
  -- 141 matrix[421] upper · Q9ProfileRows.edge_target(true, 6, 2)
  ⟨[(50, -1), (186, 1)], 0⟩,
  -- 142 matrix[428] upper · Q9ProfileRows.chosen_degree(true, 7) [equality, left ≤ right]
  ⟨[(23, 3), (87, -1), (188, -1), (189, -1), (190, -1), (191, -1)], 0⟩,
  -- 143 matrix[429] lower · Q9ProfileRows.opposite_degree(true, 7) [equality, right ≤ left]
  ⟨[(55, -3), (87, 1), (174, 1), (181, 1), (184, 1), (223, 1)], 0⟩,
  -- 144 matrix[431] upper · Q9ProfileRows.edge_target(true, 7, 0)
  ⟨[(54, -1), (188, 1)], 0⟩,
  -- 145 matrix[435] upper · Q9ProfileRows.edge_target(true, 7, 1)
  ⟨[(53, -1), (189, 1)], 0⟩,
  -- 146 matrix[439] upper · Q9ProfileRows.edge_target(true, 7, 2)
  ⟨[(51, -1), (190, 1)], 0⟩,
  -- 147 matrix[443] upper · Q9ProfileRows.edge_target(true, 7, 3)
  ⟨[(63, -1), (191, 1)], 0⟩,
  -- 148 matrix[446] lower · Q9ProfileRows.chosen_degree(true, 8) [equality, right ≤ left]
  ⟨[(24, -3), (88, 1), (192, 1), (193, 1), (194, 1), (195, 1)], 0⟩,
  -- 149 matrix[447] upper · Q9ProfileRows.opposite_degree(true, 8) [equality, left ≤ right]
  ⟨[(56, 3), (88, -1), (163, -1), (196, -1), (201, -1), (210, -1)], 0⟩,
  -- 150 matrix[448] upper · Q9ProfileRows.edge_source(true, 8, 0)
  ⟨[(24, -1), (192, 1)], 0⟩,
  -- 151 matrix[452] upper · Q9ProfileRows.edge_source(true, 8, 1)
  ⟨[(24, -1), (193, 1)], 0⟩,
  -- 152 matrix[456] upper · Q9ProfileRows.edge_source(true, 8, 2)
  ⟨[(24, -1), (194, 1)], 0⟩,
  -- 153 matrix[464] lower · Q9ProfileRows.chosen_degree(true, 9) [equality, right ≤ left]
  ⟨[(25, -3), (89, 1), (196, 1), (197, 1), (198, 1), (199, 1)], 0⟩,
  -- 154 matrix[464] upper · Q9ProfileRows.chosen_degree(true, 9) [equality, left ≤ right]
  ⟨[(25, 3), (89, -1), (196, -1), (197, -1), (198, -1), (199, -1)], 0⟩,
  -- 155 matrix[465] lower · Q9ProfileRows.opposite_degree(true, 9) [equality, right ≤ left]
  ⟨[(57, -3), (89, 1), (167, 1), (192, 1), (205, 1), (214, 1)], 0⟩,
  -- 156 matrix[465] upper · Q9ProfileRows.opposite_degree(true, 9) [equality, left ≤ right]
  ⟨[(57, 3), (89, -1), (167, -1), (192, -1), (205, -1), (214, -1)], 0⟩,
  -- 157 matrix[467] upper · Q9ProfileRows.edge_target(true, 9, 0)
  ⟨[(56, -1), (196, 1)], 0⟩,
  -- 158 matrix[479] upper · Q9ProfileRows.edge_target(true, 9, 3)
  ⟨[(49, -1), (199, 1)], 0⟩,
  -- 159 matrix[482] lower · Q9ProfileRows.chosen_degree(true, 10) [equality, right ≤ left]
  ⟨[(26, -3), (90, 1), (200, 1), (201, 1), (202, 1), (203, 1)], 0⟩,
  -- 160 matrix[483] upper · Q9ProfileRows.opposite_degree(true, 10) [equality, left ≤ right]
  ⟨[(58, 3), (90, -1), (171, -1), (193, -1), (204, -1), (218, -1)], 0⟩,
  -- 161 matrix[500] upper · Q9ProfileRows.chosen_degree(true, 11) [equality, left ≤ right]
  ⟨[(27, 3), (91, -1), (204, -1), (205, -1), (206, -1), (207, -1)], 0⟩,
  -- 162 matrix[501] lower · Q9ProfileRows.opposite_degree(true, 11) [equality, right ≤ left]
  ⟨[(59, -3), (91, 1), (175, 1), (197, 1), (200, 1), (222, 1)], 0⟩,
  -- 163 matrix[503] upper · Q9ProfileRows.edge_target(true, 11, 0)
  ⟨[(58, -1), (204, 1)], 0⟩,
  -- 164 matrix[507] upper · Q9ProfileRows.edge_target(true, 11, 1)
  ⟨[(57, -1), (205, 1)], 0⟩,
  -- 165 matrix[515] upper · Q9ProfileRows.edge_target(true, 11, 3)
  ⟨[(51, -1), (207, 1)], 0⟩,
  -- 166 matrix[518] lower · Q9ProfileRows.chosen_degree(true, 12) [equality, right ≤ left]
  ⟨[(28, -3), (92, 1), (208, 1), (209, 1), (210, 1), (211, 1)], 0⟩,
  -- 167 matrix[518] upper · Q9ProfileRows.chosen_degree(true, 12) [equality, left ≤ right]
  ⟨[(28, 3), (92, -1), (208, -1), (209, -1), (210, -1), (211, -1)], 0⟩,
  -- 168 matrix[519] lower · Q9ProfileRows.opposite_degree(true, 12) [equality, right ≤ left]
  ⟨[(60, -3), (92, 1), (179, 1), (194, 1), (212, 1), (217, 1)], 0⟩,
  -- 169 matrix[519] upper · Q9ProfileRows.opposite_degree(true, 12) [equality, left ≤ right]
  ⟨[(60, 3), (92, -1), (179, -1), (194, -1), (212, -1), (217, -1)], 0⟩,
  -- 170 matrix[520] upper · Q9ProfileRows.edge_source(true, 12, 0)
  ⟨[(28, -1), (208, 1)], 0⟩,
  -- 171 matrix[524] upper · Q9ProfileRows.edge_source(true, 12, 1)
  ⟨[(28, -1), (209, 1)], 0⟩,
  -- 172 matrix[529] upper · Q9ProfileRows.edge_target(true, 12, 2)
  ⟨[(56, -1), (210, 1)], 0⟩,
  -- 173 matrix[536] upper · Q9ProfileRows.chosen_degree(true, 13) [equality, left ≤ right]
  ⟨[(29, 3), (93, -1), (212, -1), (213, -1), (214, -1), (215, -1)], 0⟩,
  -- 174 matrix[537] lower · Q9ProfileRows.opposite_degree(true, 13) [equality, right ≤ left]
  ⟨[(61, -3), (93, 1), (183, 1), (198, 1), (208, 1), (221, 1)], 0⟩,
  -- 175 matrix[539] upper · Q9ProfileRows.edge_target(true, 13, 0)
  ⟨[(60, -1), (212, 1)], 0⟩,
  -- 176 matrix[547] upper · Q9ProfileRows.edge_target(true, 13, 2)
  ⟨[(57, -1), (214, 1)], 0⟩,
  -- 177 matrix[551] upper · Q9ProfileRows.edge_target(true, 13, 3)
  ⟨[(53, -1), (215, 1)], 0⟩,
  -- 178 matrix[554] lower · Q9ProfileRows.chosen_degree(true, 14) [equality, right ≤ left]
  ⟨[(30, -3), (94, 1), (216, 1), (217, 1), (218, 1), (219, 1)], 0⟩,
  -- 179 matrix[555] upper · Q9ProfileRows.opposite_degree(true, 14) [equality, left ≤ right]
  ⟨[(62, 3), (94, -1), (187, -1), (202, -1), (209, -1), (220, -1)], 0⟩,
  -- 180 matrix[564] upper · Q9ProfileRows.edge_source(true, 14, 2)
  ⟨[(30, -1), (218, 1)], 0⟩,
  -- 181 matrix[565] upper · Q9ProfileRows.edge_target(true, 14, 2)
  ⟨[(58, -1), (218, 1)], 0⟩,
  -- 182 matrix[568] upper · Q9ProfileRows.edge_source(true, 14, 3)
  ⟨[(30, -1), (219, 1)], 0⟩,
  -- 183 matrix[572] lower · Q9ProfileRows.chosen_degree(true, 15) [equality, right ≤ left]
  ⟨[(31, -3), (95, 1), (220, 1), (221, 1), (222, 1), (223, 1)], 0⟩,
  -- 184 matrix[572] upper · Q9ProfileRows.chosen_degree(true, 15) [equality, left ≤ right]
  ⟨[(31, 3), (95, -1), (220, -1), (221, -1), (222, -1), (223, -1)], 0⟩,
  -- 185 matrix[573] lower · Q9ProfileRows.opposite_degree(true, 15) [equality, right ≤ left]
  ⟨[(63, -3), (95, 1), (191, 1), (206, 1), (213, 1), (216, 1)], 0⟩,
  -- 186 matrix[574] upper · Q9ProfileRows.edge_source(true, 15, 0)
  ⟨[(31, -1), (220, 1)], 0⟩,
  -- 187 matrix[575] upper · Q9ProfileRows.edge_target(true, 15, 0)
  ⟨[(62, -1), (220, 1)], 0⟩,
  -- 188 matrix[586] upper · Q9ProfileRows.edge_source(true, 15, 3)
  ⟨[(31, -1), (223, 1)], 0⟩,
  -- 189 matrix[590] lower · Q9ProfileRows.direction_sum() [equality, right ≤ left]
  ⟨[(224, -1), (225, -1)], -43⟩,
  -- 190 matrix[591] upper · Q9ProfileRows.total_cap(0)
  ⟨[(0, 1), (16, 1), (32, 1), (48, 1)], 17⟩,
  -- 191 matrix[592] upper · Q9ProfileRows.interior_joint_cap(false, 0)
  ⟨[(0, 2), (16, 2), (32, 1), (48, 1)], 30⟩,
  -- 192 matrix[593] upper · Q9ProfileRows.total_cap(1)
  ⟨[(1, 1), (17, 1), (33, 1), (49, 1)], 17⟩,
  -- 193 matrix[596] upper · Q9ProfileRows.total_cap(2)
  ⟨[(2, 1), (18, 1), (34, 1), (50, 1)], 17⟩,
  -- 194 matrix[600] upper · Q9ProfileRows.mixed_one_hot(3) [equality, left ≤ right]
  ⟨[(226, 1), (227, 1), (228, 1), (229, 1), (230, 1), (231, 1), (232, 1), (233, 1), (234, 1), (235, 1)], 1⟩,
  -- 195 matrix[601] upper · Q9ProfileRows.mixed_chosen(false, 3) [equality, left ≤ right]
  ⟨[(3, 1), (226, -1), (227, -1), (228, -1), (229, -1), (230, -1), (231, -2), (232, -2), (233, -3), (234, -4), (235, -5)], 0⟩,
  -- 196 matrix[602] upper · Q9ProfileRows.mixed_chosen(true, 3) [equality, left ≤ right]
  ⟨[(19, 1), (226, -1), (227, -2), (228, -3), (229, -4), (230, -5), (231, -1), (232, -2), (233, -1), (234, -1), (235, -1)], 0⟩,
  -- 197 matrix[603] upper · Q9ProfileRows.mixed_opposite_cap(3)
  ⟨[(35, 1), (51, 1), (226, -15), (227, -14), (228, -13), (229, -11), (230, -9), (231, -14), (232, -13), (233, -13), (234, -11), (235, -9)], 0⟩,
  -- 198 matrix[604] upper · Q9ProfileRows.total_cap(4)
  ⟨[(4, 1), (20, 1), (36, 1), (52, 1)], 17⟩,
  -- 199 matrix[608] upper · Q9ProfileRows.mixed_one_hot(5) [equality, left ≤ right]
  ⟨[(236, 1), (237, 1), (238, 1), (239, 1), (240, 1), (241, 1), (242, 1), (243, 1), (244, 1), (245, 1)], 1⟩,
  -- 200 matrix[609] upper · Q9ProfileRows.mixed_chosen(false, 5) [equality, left ≤ right]
  ⟨[(5, 1), (236, -1), (237, -1), (238, -1), (239, -1), (240, -1), (241, -2), (242, -2), (243, -3), (244, -4), (245, -5)], 0⟩,
  -- 201 matrix[610] upper · Q9ProfileRows.mixed_chosen(true, 5) [equality, left ≤ right]
  ⟨[(21, 1), (236, -1), (237, -2), (238, -3), (239, -4), (240, -5), (241, -1), (242, -2), (243, -1), (244, -1), (245, -1)], 0⟩,
  -- 202 matrix[611] upper · Q9ProfileRows.mixed_opposite_cap(5)
  ⟨[(37, 1), (53, 1), (236, -15), (237, -14), (238, -13), (239, -11), (240, -9), (241, -14), (242, -13), (243, -13), (244, -11), (245, -9)], 0⟩,
  -- 203 matrix[613] upper · Q9ProfileRows.mixed_one_hot(6) [equality, left ≤ right]
  ⟨[(246, 1), (247, 1), (248, 1), (249, 1), (250, 1), (251, 1), (252, 1), (253, 1), (254, 1), (255, 1)], 1⟩,
  -- 204 matrix[614] upper · Q9ProfileRows.mixed_chosen(false, 6) [equality, left ≤ right]
  ⟨[(6, 1), (246, -1), (247, -1), (248, -1), (249, -1), (250, -1), (251, -2), (252, -2), (253, -3), (254, -4), (255, -5)], 0⟩,
  -- 205 matrix[615] upper · Q9ProfileRows.mixed_chosen(true, 6) [equality, left ≤ right]
  ⟨[(22, 1), (246, -1), (247, -2), (248, -3), (249, -4), (250, -5), (251, -1), (252, -2), (253, -1), (254, -1), (255, -1)], 0⟩,
  -- 206 matrix[616] upper · Q9ProfileRows.mixed_opposite_cap(6)
  ⟨[(38, 1), (54, 1), (246, -15), (247, -14), (248, -13), (249, -11), (250, -9), (251, -14), (252, -13), (253, -13), (254, -11), (255, -9)], 0⟩,
  -- 207 matrix[617] upper · Q9ProfileRows.total_cap(7)
  ⟨[(7, 1), (23, 1), (39, 1), (55, 1)], 17⟩,
  -- 208 matrix[618] upper · Q9ProfileRows.exposed_joint_cap(true, 7)
  ⟨[(7, 2), (23, 2), (39, 1), (55, 1)], 29⟩,
  -- 209 matrix[620] upper · Q9ProfileRows.total_cap(8)
  ⟨[(8, 1), (24, 1), (40, 1), (56, 1)], 17⟩,
  -- 210 matrix[624] upper · Q9ProfileRows.mixed_one_hot(9) [equality, left ≤ right]
  ⟨[(256, 1), (257, 1), (258, 1), (259, 1), (260, 1), (261, 1), (262, 1), (263, 1), (264, 1), (265, 1)], 1⟩,
  -- 211 matrix[625] upper · Q9ProfileRows.mixed_chosen(false, 9) [equality, left ≤ right]
  ⟨[(9, 1), (256, -1), (257, -1), (258, -1), (259, -1), (260, -1), (261, -2), (262, -2), (263, -3), (264, -4), (265, -5)], 0⟩,
  -- 212 matrix[626] upper · Q9ProfileRows.mixed_chosen(true, 9) [equality, left ≤ right]
  ⟨[(25, 1), (256, -1), (257, -2), (258, -3), (259, -4), (260, -5), (261, -1), (262, -2), (263, -1), (264, -1), (265, -1)], 0⟩,
  -- 213 matrix[627] upper · Q9ProfileRows.mixed_opposite_cap(9)
  ⟨[(41, 1), (57, 1), (256, -15), (257, -14), (258, -13), (259, -11), (260, -9), (261, -14), (262, -13), (263, -13), (264, -11), (265, -9)], 0⟩,
  -- 214 matrix[629] upper · Q9ProfileRows.mixed_one_hot(10) [equality, left ≤ right]
  ⟨[(266, 1), (267, 1), (268, 1), (269, 1), (270, 1), (271, 1), (272, 1), (273, 1), (274, 1), (275, 1)], 1⟩,
  -- 215 matrix[630] upper · Q9ProfileRows.mixed_chosen(false, 10) [equality, left ≤ right]
  ⟨[(10, 1), (266, -1), (267, -1), (268, -1), (269, -1), (270, -1), (271, -2), (272, -2), (273, -3), (274, -4), (275, -5)], 0⟩,
  -- 216 matrix[631] upper · Q9ProfileRows.mixed_chosen(true, 10) [equality, left ≤ right]
  ⟨[(26, 1), (266, -1), (267, -2), (268, -3), (269, -4), (270, -5), (271, -1), (272, -2), (273, -1), (274, -1), (275, -1)], 0⟩,
  -- 217 matrix[632] upper · Q9ProfileRows.mixed_opposite_cap(10)
  ⟨[(42, 1), (58, 1), (266, -15), (267, -14), (268, -13), (269, -11), (270, -9), (271, -14), (272, -13), (273, -13), (274, -11), (275, -9)], 0⟩,
  -- 218 matrix[633] upper · Q9ProfileRows.total_cap(11)
  ⟨[(11, 1), (27, 1), (43, 1), (59, 1)], 17⟩,
  -- 219 matrix[634] upper · Q9ProfileRows.exposed_joint_cap(true, 11)
  ⟨[(11, 2), (27, 2), (43, 1), (59, 1)], 29⟩,
  -- 220 matrix[637] upper · Q9ProfileRows.mixed_one_hot(12) [equality, left ≤ right]
  ⟨[(276, 1), (277, 1), (278, 1), (279, 1), (280, 1), (281, 1), (282, 1), (283, 1), (284, 1), (285, 1)], 1⟩,
  -- 221 matrix[638] upper · Q9ProfileRows.mixed_chosen(false, 12) [equality, left ≤ right]
  ⟨[(12, 1), (276, -1), (277, -1), (278, -1), (279, -1), (280, -1), (281, -2), (282, -2), (283, -3), (284, -4), (285, -5)], 0⟩,
  -- 222 matrix[639] upper · Q9ProfileRows.mixed_chosen(true, 12) [equality, left ≤ right]
  ⟨[(28, 1), (276, -1), (277, -2), (278, -3), (279, -4), (280, -5), (281, -1), (282, -2), (283, -1), (284, -1), (285, -1)], 0⟩,
  -- 223 matrix[640] upper · Q9ProfileRows.mixed_opposite_cap(12)
  ⟨[(44, 1), (60, 1), (276, -15), (277, -14), (278, -13), (279, -11), (280, -9), (281, -14), (282, -13), (283, -13), (284, -11), (285, -9)], 0⟩,
  -- 224 matrix[641] upper · Q9ProfileRows.total_cap(13)
  ⟨[(13, 1), (29, 1), (45, 1), (61, 1)], 17⟩,
  -- 225 matrix[642] upper · Q9ProfileRows.exposed_joint_cap(true, 13)
  ⟨[(13, 2), (29, 2), (45, 1), (61, 1)], 29⟩,
  -- 226 matrix[645] upper · Q9ProfileRows.mixed_one_hot(14) [equality, left ≤ right]
  ⟨[(286, 1), (287, 1), (288, 1), (289, 1), (290, 1), (291, 1), (292, 1), (293, 1), (294, 1), (295, 1)], 1⟩,
  -- 227 matrix[646] upper · Q9ProfileRows.mixed_chosen(false, 14) [equality, left ≤ right]
  ⟨[(14, 1), (286, -1), (287, -1), (288, -1), (289, -1), (290, -1), (291, -2), (292, -2), (293, -3), (294, -4), (295, -5)], 0⟩,
  -- 228 matrix[647] upper · Q9ProfileRows.mixed_chosen(true, 14) [equality, left ≤ right]
  ⟨[(30, 1), (286, -1), (287, -2), (288, -3), (289, -4), (290, -5), (291, -1), (292, -2), (293, -1), (294, -1), (295, -1)], 0⟩,
  -- 229 matrix[648] upper · Q9ProfileRows.mixed_opposite_cap(14)
  ⟨[(46, 1), (62, 1), (286, -15), (287, -14), (288, -13), (289, -11), (290, -9), (291, -14), (292, -13), (293, -13), (294, -11), (295, -9)], 0⟩,
  -- 230 matrix[650] upper · Q9ProfileRows.mixed_one_hot(15) [equality, left ≤ right]
  ⟨[(296, 1), (297, 1), (298, 1), (299, 1), (300, 1), (301, 1), (302, 1), (303, 1), (304, 1), (305, 1)], 1⟩,
  -- 231 matrix[651] upper · Q9ProfileRows.mixed_chosen(false, 15) [equality, left ≤ right]
  ⟨[(15, 1), (296, -1), (297, -1), (298, -1), (299, -1), (300, -1), (301, -2), (302, -2), (303, -3), (304, -4), (305, -5)], 0⟩,
  -- 232 matrix[652] upper · Q9ProfileRows.mixed_chosen(true, 15) [equality, left ≤ right]
  ⟨[(31, 1), (296, -1), (297, -2), (298, -3), (299, -4), (300, -5), (301, -1), (302, -2), (303, -1), (304, -1), (305, -1)], 0⟩,
  -- 233 matrix[653] upper · Q9ProfileRows.mixed_opposite_cap(15)
  ⟨[(47, 1), (63, 1), (296, -15), (297, -14), (298, -13), (299, -11), (300, -9), (301, -14), (302, -13), (303, -13), (304, -11), (305, -9)], 0⟩,
  -- 234 matrix[655] upper · Q9ProfileRows.exposure_link(false, 1, 1)
  ⟨[(230, 1), (306, -1)], 0⟩,
  -- 235 matrix[657] upper · Q9ProfileRows.exposure_cap(false, 1)
  ⟨[(1, 1), (306, 6)], 14⟩,
  -- 236 matrix[658] upper · Q9ProfileRows.exposure_link(false, 2, 3)
  ⟨[(270, 1), (307, -1)], 0⟩,
  -- 237 matrix[659] upper · Q9ProfileRows.exposure_link(false, 2, 0)
  ⟨[(230, 1), (307, -1)], 0⟩,
  -- 238 matrix[660] upper · Q9ProfileRows.exposure_link(false, 2, 2)
  ⟨[(250, 1), (307, -1)], 0⟩,
  -- 239 matrix[661] upper · Q9ProfileRows.exposure_cap(false, 2)
  ⟨[(2, 1), (307, 6)], 14⟩,
  -- 240 matrix[662] upper · Q9ProfileRows.exposure_link(false, 4, 3)
  ⟨[(280, 1), (308, -1)], 0⟩,
  -- 241 matrix[663] upper · Q9ProfileRows.exposure_link(false, 4, 0)
  ⟨[(240, 1), (308, -1)], 0⟩,
  -- 242 matrix[664] upper · Q9ProfileRows.exposure_link(false, 4, 1)
  ⟨[(250, 1), (308, -1)], 0⟩,
  -- 243 matrix[665] upper · Q9ProfileRows.exposure_cap(false, 4)
  ⟨[(4, 1), (308, 6)], 14⟩,
  -- 244 matrix[667] upper · Q9ProfileRows.exposure_link(false, 8, 1)
  ⟨[(270, 1), (309, -1)], 0⟩,
  -- 245 matrix[668] upper · Q9ProfileRows.exposure_link(false, 8, 2)
  ⟨[(280, 1), (309, -1)], 0⟩,
  -- 246 matrix[669] upper · Q9ProfileRows.exposure_cap(false, 8)
  ⟨[(8, 1), (309, 6)], 14⟩,
  -- 247 matrix[670] upper · Q9ProfileRows.exposure_link(true, 11, 1)
  ⟨[(265, 1), (310, -1)], 0⟩,
  -- 248 matrix[671] upper · Q9ProfileRows.exposure_link(true, 11, 0)
  ⟨[(275, 1), (310, -1)], 0⟩,
  -- 249 matrix[672] upper · Q9ProfileRows.exposure_link(true, 11, 3)
  ⟨[(235, 1), (310, -1)], 0⟩,
  -- 250 matrix[673] upper · Q9ProfileRows.exposure_link(true, 11, 2)
  ⟨[(305, 1), (310, -1)], 0⟩,
  -- 251 matrix[674] upper · Q9ProfileRows.exposure_cap(true, 11)
  ⟨[(27, 1), (310, 6)], 14⟩,
  -- 252 matrix[675] upper · Q9ProfileRows.exposure_link(true, 13, 2)
  ⟨[(265, 1), (311, -1)], 0⟩,
  -- 253 matrix[676] upper · Q9ProfileRows.exposure_link(true, 13, 0)
  ⟨[(285, 1), (311, -1)], 0⟩,
  -- 254 matrix[677] upper · Q9ProfileRows.exposure_link(true, 13, 3)
  ⟨[(245, 1), (311, -1)], 0⟩,
  -- 255 matrix[678] upper · Q9ProfileRows.exposure_link(true, 13, 1)
  ⟨[(305, 1), (311, -1)], 0⟩,
  -- 256 matrix[679] upper · Q9ProfileRows.exposure_cap(true, 13)
  ⟨[(29, 1), (311, 6)], 14⟩,
  -- 257 matrix[680] upper · Q9ProfileRows.exposure_link(true, 7, 2)
  ⟨[(235, 1), (312, -1)], 0⟩,
  -- 258 matrix[681] upper · Q9ProfileRows.exposure_link(true, 7, 1)
  ⟨[(245, 1), (312, -1)], 0⟩,
  -- 259 matrix[682] upper · Q9ProfileRows.exposure_link(true, 7, 0)
  ⟨[(255, 1), (312, -1)], 0⟩,
  -- 260 matrix[683] upper · Q9ProfileRows.exposure_link(true, 7, 3)
  ⟨[(305, 1), (312, -1)], 0⟩,
  -- 261 matrix[684] upper · Q9ProfileRows.exposure_cap(true, 7)
  ⟨[(23, 1), (312, 6)], 14⟩,
  -- 262 matrix[685] upper · Q9ProfileRows.midpoint_caps.1(1, 7, 3, 1, 2)
  ⟨[(1, 1), (23, 1), (35, 1), (51, 1)], 32⟩,
  -- 263 matrix[686] upper · Q9ProfileRows.midpoint_caps.1(1, 7, 5, 2, 1)
  ⟨[(1, 1), (23, 1), (37, 1), (53, 1)], 32⟩,
  -- 264 matrix[689] upper · Q9ProfileRows.midpoint_caps.1(1, 13, 9, 3, 2)
  ⟨[(1, 1), (29, 1), (41, 1), (57, 1)], 32⟩,
  -- 265 matrix[691] upper · Q9ProfileRows.midpoint_caps.1(2, 7, 3, 0, 2)
  ⟨[(2, 1), (23, 1), (35, 1), (51, 1)], 32⟩,
  -- 266 matrix[694] upper · Q9ProfileRows.midpoint_caps.1(2, 11, 3, 0, 3)
  ⟨[(2, 1), (27, 1), (35, 1), (51, 1)], 32⟩,
  -- 267 matrix[695] upper · Q9ProfileRows.midpoint_caps.1(4, 7, 5, 0, 1)
  ⟨[(4, 1), (23, 1), (37, 1), (53, 1)], 32⟩,
  -- 268 matrix[698] upper · Q9ProfileRows.midpoint_caps.1(4, 13, 5, 0, 3)
  ⟨[(4, 1), (29, 1), (37, 1), (53, 1)], 32⟩,
  -- 269 matrix[699] upper · Q9ProfileRows.midpoint_caps.1(8, 11, 9, 0, 1)
  ⟨[(8, 1), (27, 1), (41, 1), (57, 1)], 32⟩,
  -- 270 matrix[703] upper · Q9ProfileRows.midpoint_caps.2(1, 11, 9, 3, 1)
  ⟨[(1, 2), (9, 2), (11, 2), (17, 2), (25, 2), (27, 2), (33, 1), (41, 1), (43, 1), (49, 1), (57, 1), (59, 1)], 76⟩,
  -- 271 matrix[705] upper · Q9ProfileRows.midpoint_caps.2(1, 13, 9, 3, 2)
  ⟨[(1, 2), (9, 2), (13, 2), (17, 2), (25, 2), (29, 2), (33, 1), (41, 1), (45, 1), (49, 1), (57, 1), (61, 1)], 76⟩,
  -- 272 matrix[708] upper · Q9ProfileRows.midpoint_caps.2(1, 7, 5, 2, 1)
  ⟨[(1, 2), (5, 2), (7, 2), (17, 2), (21, 2), (23, 2), (33, 1), (37, 1), (39, 1), (49, 1), (53, 1), (55, 1)], 76⟩,
  -- 273 matrix[709] upper · Q9ProfileRows.midpoint_caps.2(2, 11, 10, 3, 0)
  ⟨[(2, 2), (10, 2), (11, 2), (18, 2), (26, 2), (27, 2), (34, 1), (42, 1), (43, 1), (50, 1), (58, 1), (59, 1)], 76⟩,
  -- 274 matrix[711] upper · Q9ProfileRows.midpoint_caps.2(2, 7, 3, 0, 2)
  ⟨[(2, 2), (3, 2), (7, 2), (18, 2), (19, 2), (23, 2), (34, 1), (35, 1), (39, 1), (50, 1), (51, 1), (55, 1)], 76⟩,
  -- 275 matrix[714] upper · Q9ProfileRows.midpoint_caps.2(4, 13, 5, 0, 3)
  ⟨[(4, 2), (5, 2), (13, 2), (20, 2), (21, 2), (29, 2), (36, 1), (37, 1), (45, 1), (52, 1), (53, 1), (61, 1)], 76⟩,
  -- 276 matrix[715] upper · Q9ProfileRows.midpoint_caps.2(4, 7, 5, 0, 1)
  ⟨[(4, 2), (5, 2), (7, 2), (20, 2), (21, 2), (23, 2), (36, 1), (37, 1), (39, 1), (52, 1), (53, 1), (55, 1)], 76⟩,
  -- 277 matrix[716] upper · Q9ProfileRows.midpoint_caps.2(4, 7, 6, 1, 0)
  ⟨[(4, 2), (6, 2), (7, 2), (20, 2), (22, 2), (23, 2), (36, 1), (38, 1), (39, 1), (52, 1), (54, 1), (55, 1)], 76⟩,
  -- 278 matrix[717] upper · Q9ProfileRows.midpoint_caps.2(8, 11, 9, 0, 1)
  ⟨[(8, 2), (9, 2), (11, 2), (24, 2), (25, 2), (27, 2), (40, 1), (41, 1), (43, 1), (56, 1), (57, 1), (59, 1)], 76⟩,
  -- 279 matrix[719] upper · Q9ProfileRows.midpoint_caps.2(8, 13, 9, 0, 2)
  ⟨[(8, 2), (9, 2), (13, 2), (24, 2), (25, 2), (29, 2), (40, 1), (41, 1), (45, 1), (56, 1), (57, 1), (61, 1)], 76⟩,
  -- 280 matrix[733] upper · Q9ProfileRows.edge_overlap(false, 1, 0)
  ⟨[(1, 1), (32, 1), (100, -1)], 16⟩,
  -- 281 matrix[738] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 1, 1)
  ⟨[(1, 1), (51, 1)], 16⟩,
  -- 282 matrix[747] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 2, 0)
  ⟨[(2, 1), (51, 1)], 16⟩,
  -- 283 matrix[748] upper · Q9ProfileRows.edge_overlap(false, 2, 1)
  ⟨[(2, 1), (32, 1), (105, -1)], 16⟩,
  -- 284 matrix[774] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 4, 1)
  ⟨[(4, 1), (54, 1)], 16⟩,
  -- 285 matrix[775] upper · Q9ProfileRows.edge_overlap(false, 4, 2)
  ⟨[(4, 1), (32, 1), (114, -1)], 16⟩,
  -- 286 matrix[826] upper · Q9ProfileRows.edge_overlap(false, 8, 3)
  ⟨[(8, 1), (32, 1), (131, -1)], 16⟩,
  -- 287 matrix[913] upper · Q9ProfileRows.mixed_free_selector(false, 3)
  ⟨[(3, -3), (67, 1), (235, 3)], 0⟩,
  -- 288 matrix[914] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 3)
  ⟨[(51, 1), (226, -9), (227, -9), (228, -9), (229, -9), (230, -9), (231, -8), (232, -8), (233, -7), (234, -3), (235, -3)], 0⟩,
  -- 289 matrix[916] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 3)
  ⟨[(35, 2), (67, -1), (235, 32)], 32⟩,
  -- 290 matrix[917] upper · Q9ProfileRows.mixed_free_selector(false, 5)
  ⟨[(5, -3), (69, 1), (245, 3)], 0⟩,
  -- 291 matrix[918] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 5)
  ⟨[(53, 1), (236, -9), (237, -9), (238, -9), (239, -9), (240, -9), (241, -8), (242, -8), (243, -7), (244, -3), (245, -3)], 0⟩,
  -- 292 matrix[920] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 5)
  ⟨[(37, 2), (69, -1), (245, 32)], 32⟩,
  -- 293 matrix[921] upper · Q9ProfileRows.mixed_free_selector(false, 6)
  ⟨[(6, -3), (70, 1), (255, 3)], 0⟩,
  -- 294 matrix[922] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 6)
  ⟨[(54, 1), (246, -9), (247, -9), (248, -9), (249, -9), (250, -9), (251, -8), (252, -8), (253, -7), (254, -3), (255, -3)], 0⟩,
  -- 295 matrix[924] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 6)
  ⟨[(38, 2), (70, -1), (255, 32)], 32⟩,
  -- 296 matrix[925] upper · Q9ProfileRows.mixed_free_selector(false, 9)
  ⟨[(9, -3), (73, 1), (265, 3)], 0⟩,
  -- 297 matrix[926] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 9)
  ⟨[(57, 1), (256, -9), (257, -9), (258, -9), (259, -9), (260, -9), (261, -8), (262, -8), (263, -7), (264, -3), (265, -3)], 0⟩,
  -- 298 matrix[928] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 9)
  ⟨[(41, 2), (73, -1), (265, 32)], 32⟩,
  -- 299 matrix[929] upper · Q9ProfileRows.mixed_free_selector(false, 10)
  ⟨[(10, -3), (74, 1), (275, 3)], 0⟩,
  -- 300 matrix[930] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 10)
  ⟨[(58, 1), (266, -9), (267, -9), (268, -9), (269, -9), (270, -9), (271, -8), (272, -8), (273, -7), (274, -3), (275, -3)], 0⟩,
  -- 301 matrix[932] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 10)
  ⟨[(42, 2), (74, -1), (275, 32)], 32⟩,
  -- 302 matrix[936] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 12)
  ⟨[(44, 2), (76, -1), (285, 32)], 32⟩,
  -- 303 matrix[937] upper · Q9ProfileRows.mixed_free_selector(false, 14)
  ⟨[(14, -3), (78, 1), (295, 3)], 0⟩,
  -- 304 matrix[938] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 14)
  ⟨[(62, 1), (286, -9), (287, -9), (288, -9), (289, -9), (290, -9), (291, -8), (292, -8), (293, -7), (294, -3), (295, -3)], 0⟩,
  -- 305 matrix[939] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and free_upper/eval_nonneg(false, 14)
  ⟨[(46, -2), (78, 1), (295, 48)], 48⟩,
  -- 306 matrix[940] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 14)
  ⟨[(46, 2), (78, -1), (295, 32)], 32⟩,
  -- 307 matrix[941] upper · Q9ProfileRows.mixed_free_selector(false, 15)
  ⟨[(15, -3), (79, 1), (305, 3)], 0⟩,
  -- 308 matrix[942] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 15)
  ⟨[(63, 1), (296, -9), (297, -9), (298, -9), (299, -9), (300, -9), (301, -8), (302, -8), (303, -7), (304, -3), (305, -3)], 0⟩,
  -- 309 matrix[1040] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 7, 0)
  ⟨[(23, 1), (38, 1)], 16⟩,
  -- 310 matrix[1043] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 7, 1)
  ⟨[(23, 1), (37, 1)], 16⟩,
  -- 311 matrix[1046] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 7, 2)
  ⟨[(23, 1), (35, 1)], 16⟩,
  -- 312 matrix[1088] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 11, 0)
  ⟨[(27, 1), (42, 1)], 16⟩,
  -- 313 matrix[1091] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 11, 1)
  ⟨[(27, 1), (41, 1)], 16⟩,
  -- 314 matrix[1097] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 11, 3)
  ⟨[(27, 1), (35, 1)], 16⟩,
  -- 315 matrix[1112] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 13, 0)
  ⟨[(29, 1), (44, 1)], 16⟩,
  -- 316 matrix[1118] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 13, 2)
  ⟨[(29, 1), (41, 1)], 16⟩,
  -- 317 matrix[1121] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 13, 3)
  ⟨[(29, 1), (37, 1)], 16⟩,
  -- 318 matrix[1146] upper · Q9ProfileRows.mixed_free_selector(true, 3)
  ⟨[(19, -3), (83, 1), (230, 3)], 0⟩,
  -- 319 matrix[1147] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 3)
  ⟨[(35, 1), (226, -9), (227, -8), (228, -7), (229, -3), (230, -3), (231, -9), (232, -8), (233, -9), (234, -9), (235, -9)], 0⟩,
  -- 320 matrix[1149] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 3)
  ⟨[(51, 2), (83, -1), (230, 32)], 32⟩,
  -- 321 matrix[1151] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 5)
  ⟨[(37, 1), (236, -9), (237, -8), (238, -7), (239, -3), (240, -3), (241, -9), (242, -8), (243, -9), (244, -9), (245, -9)], 0⟩,
  -- 322 matrix[1154] upper · Q9ProfileRows.mixed_free_selector(true, 6)
  ⟨[(22, -3), (86, 1), (250, 3)], 0⟩,
  -- 323 matrix[1155] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 6)
  ⟨[(38, 1), (246, -9), (247, -8), (248, -7), (249, -3), (250, -3), (251, -9), (252, -8), (253, -9), (254, -9), (255, -9)], 0⟩,
  -- 324 matrix[1159] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 9)
  ⟨[(41, 1), (256, -9), (257, -8), (258, -7), (259, -3), (260, -3), (261, -9), (262, -8), (263, -9), (264, -9), (265, -9)], 0⟩,
  -- 325 matrix[1162] upper · Q9ProfileRows.mixed_free_selector(true, 10)
  ⟨[(26, -3), (90, 1), (270, 3)], 0⟩,
  -- 326 matrix[1163] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 10)
  ⟨[(42, 1), (266, -9), (267, -8), (268, -7), (269, -3), (270, -3), (271, -9), (272, -8), (273, -9), (274, -9), (275, -9)], 0⟩,
  -- 327 matrix[1166] upper · Q9ProfileRows.mixed_free_selector(true, 12)
  ⟨[(28, -3), (92, 1), (280, 3)], 0⟩,
  -- 328 matrix[1167] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 12)
  ⟨[(44, 1), (276, -9), (277, -8), (278, -7), (279, -3), (280, -3), (281, -9), (282, -8), (283, -9), (284, -9), (285, -9)], 0⟩,
  -- 329 matrix[1173] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 14)
  ⟨[(62, 2), (94, -1), (290, 32)], 32⟩,
  -- 330 matrix[1177] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 15)
  ⟨[(63, 2), (95, -1), (300, 32)], 32⟩,
  -- 331 matrix[1179] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.2(true, 11, 0)
  ⟨[(27, 2), (43, 2), (59, 1)], 29⟩,
  -- 332 matrix[1181] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.2(true, 13, 0)
  ⟨[(29, 2), (45, 2), (61, 1)], 29⟩,
  -- 333 matrix[1183] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.2(true, 7, 0)
  ⟨[(23, 2), (39, 2), (55, 1)], 29⟩,
  -- 334 root lower column 16 · Q9ProfileRows.eval_nonneg for .chosen true 0
  ⟨[(16, -1)], 0⟩,
  -- 335 root lower column 30 · Q9ProfileRows.chosen_lower_mixed for .chosen true 14
  ⟨[(30, -1)], -1⟩,
  -- 336 root lower column 39 · Q9ProfileRows.eval_nonneg for .opposite false 7
  ⟨[(39, -1)], 0⟩,
  -- 337 root lower column 43 · Q9ProfileRows.eval_nonneg for .opposite false 11
  ⟨[(43, -1)], 0⟩,
  -- 338 root lower column 45 · Q9ProfileRows.eval_nonneg for .opposite false 13
  ⟨[(45, -1)], 0⟩,
  -- 339 root lower column 48 · Q9ProfileRows.eval_nonneg for .opposite true 0
  ⟨[(48, -1)], 0⟩,
  -- 340 root lower column 49 · Q9ProfileRows.eval_nonneg for .opposite true 1
  ⟨[(49, -1)], 0⟩,
  -- 341 root lower column 50 · Q9ProfileRows.eval_nonneg for .opposite true 2
  ⟨[(50, -1)], 0⟩,
  -- 342 root lower column 52 · Q9ProfileRows.eval_nonneg for .opposite true 4
  ⟨[(52, -1)], 0⟩,
  -- 343 root lower column 56 · Q9ProfileRows.eval_nonneg for .opposite true 8
  ⟨[(56, -1)], 0⟩,
  -- 344 root lower column 71 · Q9ProfileRows.eval_nonneg for .free false 7
  ⟨[(71, -1)], 0⟩,
  -- 345 root lower column 75 · Q9ProfileRows.eval_nonneg for .free false 11
  ⟨[(75, -1)], 0⟩,
  -- 346 root lower column 77 · Q9ProfileRows.eval_nonneg for .free false 13
  ⟨[(77, -1)], 0⟩,
  -- 347 root lower column 88 · Q9ProfileRows.eval_nonneg for .free true 8
  ⟨[(88, -1)], 0⟩,
  -- 348 root lower column 100 · Q9ProfileRows.eval_nonneg for .edge false 1 0
  ⟨[(100, -1)], 0⟩,
  -- 349 root lower column 105 · Q9ProfileRows.eval_nonneg for .edge false 2 1
  ⟨[(105, -1)], 0⟩,
  -- 350 root lower column 108 · Q9ProfileRows.eval_nonneg for .edge false 3 0
  ⟨[(108, -1)], 0⟩,
  -- 351 root lower column 109 · Q9ProfileRows.eval_nonneg for .edge false 3 1
  ⟨[(109, -1)], 0⟩,
  -- 352 root lower column 110 · Q9ProfileRows.eval_nonneg for .edge false 3 2
  ⟨[(110, -1)], 0⟩,
  -- 353 root lower column 111 · Q9ProfileRows.eval_nonneg for .edge false 3 3
  ⟨[(111, -1)], 0⟩,
  -- 354 root lower column 114 · Q9ProfileRows.eval_nonneg for .edge false 4 2
  ⟨[(114, -1)], 0⟩,
  -- 355 root lower column 116 · Q9ProfileRows.eval_nonneg for .edge false 5 0
  ⟨[(116, -1)], 0⟩,
  -- 356 root lower column 117 · Q9ProfileRows.eval_nonneg for .edge false 5 1
  ⟨[(117, -1)], 0⟩,
  -- 357 root lower column 118 · Q9ProfileRows.eval_nonneg for .edge false 5 2
  ⟨[(118, -1)], 0⟩,
  -- 358 root lower column 119 · Q9ProfileRows.eval_nonneg for .edge false 5 3
  ⟨[(119, -1)], 0⟩,
  -- 359 root lower column 120 · Q9ProfileRows.eval_nonneg for .edge false 6 0
  ⟨[(120, -1)], 0⟩,
  -- 360 root lower column 121 · Q9ProfileRows.eval_nonneg for .edge false 6 1
  ⟨[(121, -1)], 0⟩,
  -- 361 root lower column 122 · Q9ProfileRows.eval_nonneg for .edge false 6 2
  ⟨[(122, -1)], 0⟩,
  -- 362 root lower column 123 · Q9ProfileRows.eval_nonneg for .edge false 6 3
  ⟨[(123, -1)], 0⟩,
  -- 363 root lower column 124 · Q9ProfileRows.eval_nonneg for .edge false 7 0
  ⟨[(124, -1)], 0⟩,
  -- 364 root lower column 125 · Q9ProfileRows.eval_nonneg for .edge false 7 1
  ⟨[(125, -1)], 0⟩,
  -- 365 root lower column 126 · Q9ProfileRows.eval_nonneg for .edge false 7 2
  ⟨[(126, -1)], 0⟩,
  -- 366 root lower column 127 · Q9ProfileRows.eval_nonneg for .edge false 7 3
  ⟨[(127, -1)], 0⟩,
  -- 367 root lower column 131 · Q9ProfileRows.eval_nonneg for .edge false 8 3
  ⟨[(131, -1)], 0⟩,
  -- 368 root lower column 132 · Q9ProfileRows.eval_nonneg for .edge false 9 0
  ⟨[(132, -1)], 0⟩,
  -- 369 root lower column 133 · Q9ProfileRows.eval_nonneg for .edge false 9 1
  ⟨[(133, -1)], 0⟩,
  -- 370 root lower column 134 · Q9ProfileRows.eval_nonneg for .edge false 9 2
  ⟨[(134, -1)], 0⟩,
  -- 371 root lower column 135 · Q9ProfileRows.eval_nonneg for .edge false 9 3
  ⟨[(135, -1)], 0⟩,
  -- 372 root lower column 136 · Q9ProfileRows.eval_nonneg for .edge false 10 0
  ⟨[(136, -1)], 0⟩,
  -- 373 root lower column 137 · Q9ProfileRows.eval_nonneg for .edge false 10 1
  ⟨[(137, -1)], 0⟩,
  -- 374 root lower column 138 · Q9ProfileRows.eval_nonneg for .edge false 10 2
  ⟨[(138, -1)], 0⟩,
  -- 375 root lower column 139 · Q9ProfileRows.eval_nonneg for .edge false 10 3
  ⟨[(139, -1)], 0⟩,
  -- 376 root lower column 140 · Q9ProfileRows.eval_nonneg for .edge false 11 0
  ⟨[(140, -1)], 0⟩,
  -- 377 root lower column 141 · Q9ProfileRows.eval_nonneg for .edge false 11 1
  ⟨[(141, -1)], 0⟩,
  -- 378 root lower column 142 · Q9ProfileRows.eval_nonneg for .edge false 11 2
  ⟨[(142, -1)], 0⟩,
  -- 379 root lower column 143 · Q9ProfileRows.eval_nonneg for .edge false 11 3
  ⟨[(143, -1)], 0⟩,
  -- 380 root lower column 144 · Q9ProfileRows.eval_nonneg for .edge false 12 0
  ⟨[(144, -1)], 0⟩,
  -- 381 root lower column 146 · Q9ProfileRows.eval_nonneg for .edge false 12 2
  ⟨[(146, -1)], 0⟩,
  -- 382 root lower column 147 · Q9ProfileRows.eval_nonneg for .edge false 12 3
  ⟨[(147, -1)], 0⟩,
  -- 383 root lower column 148 · Q9ProfileRows.eval_nonneg for .edge false 13 0
  ⟨[(148, -1)], 0⟩,
  -- 384 root lower column 149 · Q9ProfileRows.eval_nonneg for .edge false 13 1
  ⟨[(149, -1)], 0⟩,
  -- 385 root lower column 150 · Q9ProfileRows.eval_nonneg for .edge false 13 2
  ⟨[(150, -1)], 0⟩,
  -- 386 root lower column 151 · Q9ProfileRows.eval_nonneg for .edge false 13 3
  ⟨[(151, -1)], 0⟩,
  -- 387 root lower column 152 · Q9ProfileRows.eval_nonneg for .edge false 14 0
  ⟨[(152, -1)], 0⟩,
  -- 388 root lower column 153 · Q9ProfileRows.eval_nonneg for .edge false 14 1
  ⟨[(153, -1)], 0⟩,
  -- 389 root lower column 154 · Q9ProfileRows.eval_nonneg for .edge false 14 2
  ⟨[(154, -1)], 0⟩,
  -- 390 root lower column 155 · Q9ProfileRows.eval_nonneg for .edge false 14 3
  ⟨[(155, -1)], 0⟩,
  -- 391 root lower column 157 · Q9ProfileRows.eval_nonneg for .edge false 15 1
  ⟨[(157, -1)], 0⟩,
  -- 392 root lower column 158 · Q9ProfileRows.eval_nonneg for .edge false 15 2
  ⟨[(158, -1)], 0⟩,
  -- 393 root lower column 159 · Q9ProfileRows.eval_nonneg for .edge false 15 3
  ⟨[(159, -1)], 0⟩,
  -- 394 root lower column 160 · Q9ProfileRows.eval_nonneg for .edge true 0 0
  ⟨[(160, -1)], 0⟩,
  -- 395 root lower column 164 · Q9ProfileRows.eval_nonneg for .edge true 1 0
  ⟨[(164, -1)], 0⟩,
  -- 396 root lower column 168 · Q9ProfileRows.eval_nonneg for .edge true 2 0
  ⟨[(168, -1)], 0⟩,
  -- 397 root lower column 169 · Q9ProfileRows.eval_nonneg for .edge true 2 1
  ⟨[(169, -1)], 0⟩,
  -- 398 root lower column 172 · Q9ProfileRows.eval_nonneg for .edge true 3 0
  ⟨[(172, -1)], 0⟩,
  -- 399 root lower column 174 · Q9ProfileRows.eval_nonneg for .edge true 3 2
  ⟨[(174, -1)], 0⟩,
  -- 400 root lower column 175 · Q9ProfileRows.eval_nonneg for .edge true 3 3
  ⟨[(175, -1)], 0⟩,
  -- 401 root lower column 176 · Q9ProfileRows.eval_nonneg for .edge true 4 0
  ⟨[(176, -1)], 0⟩,
  -- 402 root lower column 178 · Q9ProfileRows.eval_nonneg for .edge true 4 2
  ⟨[(178, -1)], 0⟩,
  -- 403 root lower column 180 · Q9ProfileRows.eval_nonneg for .edge true 5 0
  ⟨[(180, -1)], 0⟩,
  -- 404 root lower column 181 · Q9ProfileRows.eval_nonneg for .edge true 5 1
  ⟨[(181, -1)], 0⟩,
  -- 405 root lower column 183 · Q9ProfileRows.eval_nonneg for .edge true 5 3
  ⟨[(183, -1)], 0⟩,
  -- 406 root lower column 184 · Q9ProfileRows.eval_nonneg for .edge true 6 0
  ⟨[(184, -1)], 0⟩,
  -- 407 root lower column 185 · Q9ProfileRows.eval_nonneg for .edge true 6 1
  ⟨[(185, -1)], 0⟩,
  -- 408 root lower column 186 · Q9ProfileRows.eval_nonneg for .edge true 6 2
  ⟨[(186, -1)], 0⟩,
  -- 409 root lower column 192 · Q9ProfileRows.eval_nonneg for .edge true 8 0
  ⟨[(192, -1)], 0⟩,
  -- 410 root lower column 195 · Q9ProfileRows.eval_nonneg for .edge true 8 3
  ⟨[(195, -1)], 0⟩,
  -- 411 root lower column 196 · Q9ProfileRows.eval_nonneg for .edge true 9 0
  ⟨[(196, -1)], 0⟩,
  -- 412 root lower column 197 · Q9ProfileRows.eval_nonneg for .edge true 9 1
  ⟨[(197, -1)], 0⟩,
  -- 413 root lower column 198 · Q9ProfileRows.eval_nonneg for .edge true 9 2
  ⟨[(198, -1)], 0⟩,
  -- 414 root lower column 199 · Q9ProfileRows.eval_nonneg for .edge true 9 3
  ⟨[(199, -1)], 0⟩,
  -- 415 root lower column 200 · Q9ProfileRows.eval_nonneg for .edge true 10 0
  ⟨[(200, -1)], 0⟩,
  -- 416 root lower column 201 · Q9ProfileRows.eval_nonneg for .edge true 10 1
  ⟨[(201, -1)], 0⟩,
  -- 417 root lower column 203 · Q9ProfileRows.eval_nonneg for .edge true 10 3
  ⟨[(203, -1)], 0⟩,
  -- 418 root lower column 208 · Q9ProfileRows.eval_nonneg for .edge true 12 0
  ⟨[(208, -1)], 0⟩,
  -- 419 root lower column 210 · Q9ProfileRows.eval_nonneg for .edge true 12 2
  ⟨[(210, -1)], 0⟩,
  -- 420 root lower column 211 · Q9ProfileRows.eval_nonneg for .edge true 12 3
  ⟨[(211, -1)], 0⟩,
  -- 421 root lower column 216 · Q9ProfileRows.eval_nonneg for .edge true 14 0
  ⟨[(216, -1)], 0⟩,
  -- 422 root lower column 221 · Q9ProfileRows.eval_nonneg for .edge true 15 1
  ⟨[(221, -1)], 0⟩,
  -- 423 root lower column 222 · Q9ProfileRows.eval_nonneg for .edge true 15 2
  ⟨[(222, -1)], 0⟩,
  -- 424 root lower column 223 · Q9ProfileRows.eval_nonneg for .edge true 15 3
  ⟨[(223, -1)], 0⟩,
  -- 425 root lower column 226 · Q9ProfileRows.eval_nonneg for .mix 3 1 1
  ⟨[(226, -1)], 0⟩,
  -- 426 root lower column 227 · Q9ProfileRows.eval_nonneg for .mix 3 1 2
  ⟨[(227, -1)], 0⟩,
  -- 427 root lower column 228 · Q9ProfileRows.eval_nonneg for .mix 3 1 3
  ⟨[(228, -1)], 0⟩,
  -- 428 root lower column 229 · Q9ProfileRows.eval_nonneg for .mix 3 1 4
  ⟨[(229, -1)], 0⟩,
  -- 429 root lower column 231 · Q9ProfileRows.eval_nonneg for .mix 3 2 1
  ⟨[(231, -1)], 0⟩,
  -- 430 root lower column 232 · Q9ProfileRows.eval_nonneg for .mix 3 2 2
  ⟨[(232, -1)], 0⟩,
  -- 431 root lower column 233 · Q9ProfileRows.eval_nonneg for .mix 3 3 1
  ⟨[(233, -1)], 0⟩,
  -- 432 root lower column 234 · Q9ProfileRows.eval_nonneg for .mix 3 4 1
  ⟨[(234, -1)], 0⟩,
  -- 433 root lower column 235 · Q9ProfileRows.eval_nonneg for .mix 3 5 1
  ⟨[(235, -1)], 0⟩,
  -- 434 root lower column 236 · Q9ProfileRows.eval_nonneg for .mix 5 1 1
  ⟨[(236, -1)], 0⟩,
  -- 435 root lower column 237 · Q9ProfileRows.eval_nonneg for .mix 5 1 2
  ⟨[(237, -1)], 0⟩,
  -- 436 root lower column 238 · Q9ProfileRows.eval_nonneg for .mix 5 1 3
  ⟨[(238, -1)], 0⟩,
  -- 437 root lower column 239 · Q9ProfileRows.eval_nonneg for .mix 5 1 4
  ⟨[(239, -1)], 0⟩,
  -- 438 root lower column 241 · Q9ProfileRows.eval_nonneg for .mix 5 2 1
  ⟨[(241, -1)], 0⟩,
  -- 439 root lower column 242 · Q9ProfileRows.eval_nonneg for .mix 5 2 2
  ⟨[(242, -1)], 0⟩,
  -- 440 root lower column 243 · Q9ProfileRows.eval_nonneg for .mix 5 3 1
  ⟨[(243, -1)], 0⟩,
  -- 441 root lower column 244 · Q9ProfileRows.eval_nonneg for .mix 5 4 1
  ⟨[(244, -1)], 0⟩,
  -- 442 root lower column 246 · Q9ProfileRows.eval_nonneg for .mix 6 1 1
  ⟨[(246, -1)], 0⟩,
  -- 443 root lower column 247 · Q9ProfileRows.eval_nonneg for .mix 6 1 2
  ⟨[(247, -1)], 0⟩,
  -- 444 root lower column 248 · Q9ProfileRows.eval_nonneg for .mix 6 1 3
  ⟨[(248, -1)], 0⟩,
  -- 445 root lower column 249 · Q9ProfileRows.eval_nonneg for .mix 6 1 4
  ⟨[(249, -1)], 0⟩,
  -- 446 root lower column 251 · Q9ProfileRows.eval_nonneg for .mix 6 2 1
  ⟨[(251, -1)], 0⟩,
  -- 447 root lower column 252 · Q9ProfileRows.eval_nonneg for .mix 6 2 2
  ⟨[(252, -1)], 0⟩,
  -- 448 root lower column 253 · Q9ProfileRows.eval_nonneg for .mix 6 3 1
  ⟨[(253, -1)], 0⟩,
  -- 449 root lower column 254 · Q9ProfileRows.eval_nonneg for .mix 6 4 1
  ⟨[(254, -1)], 0⟩,
  -- 450 root lower column 255 · Q9ProfileRows.eval_nonneg for .mix 6 5 1
  ⟨[(255, -1)], 0⟩,
  -- 451 root lower column 256 · Q9ProfileRows.eval_nonneg for .mix 9 1 1
  ⟨[(256, -1)], 0⟩,
  -- 452 root lower column 257 · Q9ProfileRows.eval_nonneg for .mix 9 1 2
  ⟨[(257, -1)], 0⟩,
  -- 453 root lower column 258 · Q9ProfileRows.eval_nonneg for .mix 9 1 3
  ⟨[(258, -1)], 0⟩,
  -- 454 root lower column 259 · Q9ProfileRows.eval_nonneg for .mix 9 1 4
  ⟨[(259, -1)], 0⟩,
  -- 455 root lower column 261 · Q9ProfileRows.eval_nonneg for .mix 9 2 1
  ⟨[(261, -1)], 0⟩,
  -- 456 root lower column 262 · Q9ProfileRows.eval_nonneg for .mix 9 2 2
  ⟨[(262, -1)], 0⟩,
  -- 457 root lower column 263 · Q9ProfileRows.eval_nonneg for .mix 9 3 1
  ⟨[(263, -1)], 0⟩,
  -- 458 root lower column 264 · Q9ProfileRows.eval_nonneg for .mix 9 4 1
  ⟨[(264, -1)], 0⟩,
  -- 459 root lower column 266 · Q9ProfileRows.eval_nonneg for .mix 10 1 1
  ⟨[(266, -1)], 0⟩,
  -- 460 root lower column 267 · Q9ProfileRows.eval_nonneg for .mix 10 1 2
  ⟨[(267, -1)], 0⟩,
  -- 461 root lower column 268 · Q9ProfileRows.eval_nonneg for .mix 10 1 3
  ⟨[(268, -1)], 0⟩,
  -- 462 root lower column 269 · Q9ProfileRows.eval_nonneg for .mix 10 1 4
  ⟨[(269, -1)], 0⟩,
  -- 463 root lower column 271 · Q9ProfileRows.eval_nonneg for .mix 10 2 1
  ⟨[(271, -1)], 0⟩,
  -- 464 root lower column 272 · Q9ProfileRows.eval_nonneg for .mix 10 2 2
  ⟨[(272, -1)], 0⟩,
  -- 465 root lower column 273 · Q9ProfileRows.eval_nonneg for .mix 10 3 1
  ⟨[(273, -1)], 0⟩,
  -- 466 root lower column 274 · Q9ProfileRows.eval_nonneg for .mix 10 4 1
  ⟨[(274, -1)], 0⟩,
  -- 467 root lower column 275 · Q9ProfileRows.eval_nonneg for .mix 10 5 1
  ⟨[(275, -1)], 0⟩,
  -- 468 root lower column 276 · Q9ProfileRows.eval_nonneg for .mix 12 1 1
  ⟨[(276, -1)], 0⟩,
  -- 469 root lower column 277 · Q9ProfileRows.eval_nonneg for .mix 12 1 2
  ⟨[(277, -1)], 0⟩,
  -- 470 root lower column 278 · Q9ProfileRows.eval_nonneg for .mix 12 1 3
  ⟨[(278, -1)], 0⟩,
  -- 471 root lower column 279 · Q9ProfileRows.eval_nonneg for .mix 12 1 4
  ⟨[(279, -1)], 0⟩,
  -- 472 root lower column 281 · Q9ProfileRows.eval_nonneg for .mix 12 2 1
  ⟨[(281, -1)], 0⟩,
  -- 473 root lower column 282 · Q9ProfileRows.eval_nonneg for .mix 12 2 2
  ⟨[(282, -1)], 0⟩,
  -- 474 root lower column 283 · Q9ProfileRows.eval_nonneg for .mix 12 3 1
  ⟨[(283, -1)], 0⟩,
  -- 475 root lower column 284 · Q9ProfileRows.eval_nonneg for .mix 12 4 1
  ⟨[(284, -1)], 0⟩,
  -- 476 root lower column 286 · Q9ProfileRows.eval_nonneg for .mix 14 1 1
  ⟨[(286, -1)], 0⟩,
  -- 477 root lower column 287 · Q9ProfileRows.eval_nonneg for .mix 14 1 2
  ⟨[(287, -1)], 0⟩,
  -- 478 root lower column 288 · Q9ProfileRows.eval_nonneg for .mix 14 1 3
  ⟨[(288, -1)], 0⟩,
  -- 479 root lower column 289 · Q9ProfileRows.eval_nonneg for .mix 14 1 4
  ⟨[(289, -1)], 0⟩,
  -- 480 root lower column 291 · Q9ProfileRows.eval_nonneg for .mix 14 2 1
  ⟨[(291, -1)], 0⟩,
  -- 481 root lower column 292 · Q9ProfileRows.eval_nonneg for .mix 14 2 2
  ⟨[(292, -1)], 0⟩,
  -- 482 root lower column 293 · Q9ProfileRows.eval_nonneg for .mix 14 3 1
  ⟨[(293, -1)], 0⟩,
  -- 483 root lower column 294 · Q9ProfileRows.eval_nonneg for .mix 14 4 1
  ⟨[(294, -1)], 0⟩,
  -- 484 root lower column 296 · Q9ProfileRows.eval_nonneg for .mix 15 1 1
  ⟨[(296, -1)], 0⟩,
  -- 485 root lower column 297 · Q9ProfileRows.eval_nonneg for .mix 15 1 2
  ⟨[(297, -1)], 0⟩,
  -- 486 root lower column 298 · Q9ProfileRows.eval_nonneg for .mix 15 1 3
  ⟨[(298, -1)], 0⟩,
  -- 487 root lower column 299 · Q9ProfileRows.eval_nonneg for .mix 15 1 4
  ⟨[(299, -1)], 0⟩,
  -- 488 root lower column 301 · Q9ProfileRows.eval_nonneg for .mix 15 2 1
  ⟨[(301, -1)], 0⟩,
  -- 489 root lower column 302 · Q9ProfileRows.eval_nonneg for .mix 15 2 2
  ⟨[(302, -1)], 0⟩,
  -- 490 root lower column 303 · Q9ProfileRows.eval_nonneg for .mix 15 3 1
  ⟨[(303, -1)], 0⟩,
  -- 491 root lower column 304 · Q9ProfileRows.eval_nonneg for .mix 15 4 1
  ⟨[(304, -1)], 0⟩,
  -- 492 root upper column 3 · Q9ProfileRows.chosen_upper_mixed for .chosen false 3
  ⟨[(3, 1)], 5⟩,
  -- 493 root upper column 5 · Q9ProfileRows.chosen_upper_mixed for .chosen false 5
  ⟨[(5, 1)], 5⟩,
  -- 494 root upper column 6 · Q9ProfileRows.chosen_upper_mixed for .chosen false 6
  ⟨[(6, 1)], 5⟩,
  -- 495 root upper column 7 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 7
  ⟨[(7, 1)], 0⟩,
  -- 496 root upper column 11 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 11
  ⟨[(11, 1)], 0⟩,
  -- 497 root upper column 13 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 13
  ⟨[(13, 1)], 0⟩,
  -- 498 root upper column 16 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 0
  ⟨[(16, 1)], 0⟩,
  -- 499 root upper column 17 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 1
  ⟨[(17, 1)], 0⟩,
  -- 500 root upper column 18 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 2
  ⟨[(18, 1)], 0⟩,
  -- 501 root upper column 19 · Q9ProfileRows.chosen_upper_mixed for .chosen true 3
  ⟨[(19, 1)], 5⟩,
  -- 502 root upper column 20 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 4
  ⟨[(20, 1)], 0⟩,
  -- 503 root upper column 24 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 8
  ⟨[(24, 1)], 0⟩,
  -- 504 root upper column 299 · Q9ProfileRows.mix_upper for .mix 15 1 4
  ⟨[(299, 1)], 1⟩
]

private def node19 : Refutation 313 :=
  (.combination [
    (0, 122844), (1, 98472), (3, 152832), (4, 98472), (7, 121944), (9, 243888),
    (11, 121944), (12, 295416), (14, 243888), (16, 391881), (18, 98472), (19, 47898),
    (22, 26), (29, 695), (30, 695), (35, 669), (36, 669), (37, 33493),
    (38, 669), (39, 669), (41, 695), (42, 695), (44, 33493), (45, 16687),
    (46, 16687), (48, 669), (50, 32824), (51, 669), (52, 669), (53, 695),
    (54, 695), (55, 669), (56, 16687), (57, 2023), (64, 15992), (66, 15992),
    (71, 15966), (72, 32824), (73, 15966), (74, 695), (75, 695), (76, 669),
    (77, 16687), (78, 2023), (85, 15992), (87, 15992), (92, 15966), (93, 15966),
    (94, 32824), (95, 1328), (97, 1328), (99, 14586), (100, 78), (103, 1302),
    (104, 15966), (105, 15992), (106, 15992), (109, 15966), (110, 15966), (113, 98472),
    (114, 49236), (116, 4040), (121, 249), (122, 249), (127, 249), (128, 249),
    (129, 249), (139, 16472), (140, 16472), (151, 16472), (152, 16472), (157, 16292),
    (158, 16472), (162, 12432), (169, 16472), (170, 16472), (177, 16292), (178, 16472),
    (181, 12432), (184, 16292), (187, 16472), (193, 12432), (196, 16472), (197, 16292),
    (204, 12252), (207, 439084), (208, 3579), (209, 46404), (210, 47073), (211, 49983),
    (212, 590832), (213, 196944), (214, 98472), (216, 3631), (217, 60564), (218, 5768),
    (219, 5768), (220, 2884), (221, 935904), (222, 146448), (223, 147888), (224, 12252),
    (225, 16412), (227, 3579), (232, 935904), (233, 146448), (234, 147888), (235, 12252),
    (238, 843366), (239, 117042), (240, 147888), (241, 12252), (242, 35708), (244, 880128),
    (245, 146448), (246, 147888), (248, 990282), (249, 146370), (250, 110724), (254, 122844),
    (256, 122532), (257, 40896), (260, 312), (261, 52), (280, 16412), (288, 2832),
    (293, 13528), (294, 32824), (296, 46404), (299, 27316), (300, 5508), (305, 33493),
    (326, 49236), (333, 35708), (340, 180), (341, 21044), (343, 180), (344, 21044),
    (345, 180), (347, 180), (354, 669), (355, 669), (356, 1338), (358, 669),
    (359, 498), (360, 498), (361, 498), (366, 52), (368, 52), (373, 721),
    (375, 669), (377, 16018), (378, 16687), (379, 16687), (386, 721), (389, 669),
    (390, 16018), (391, 16687), (393, 16687), (398, 1354), (399, 2023), (400, 2023),
    (405, 52), (406, 14664), (409, 15966), (410, 15966), (411, 15966), (412, 3791),
    (413, 4289), (414, 4040), (415, 249), (416, 4040), (419, 4040), (420, 249),
    (421, 4040), (424, 20332), (425, 16292), (426, 16292), (427, 4040), (428, 249),
    (429, 4040), (433, 20332), (434, 16292), (435, 16292), (436, 20332), (437, 16292),
    (438, 16292), (439, 20512), (443, 295416), (444, 196944), (445, 98472), (447, 98472),
    (452, 5768), (453, 2884), (456, 2884), (460, 268392), (461, 153800), (462, 39208),
    (464, 134196), (465, 19604), (477, 268392), (478, 153800), (479, 39208), (481, 134196),
    (482, 19604), (486, 394656), (487, 259020), (488, 123384), (490, 289866), (491, 154230),
    (492, 185076), (493, 92538), (494, 585792), (495, 437904), (496, 290016), (497, 142128),
    (498, 439344), (499, 291456), (500, 292896), (501, 146448), (502, 290064), (503, 179340),
    (504, 68616), (506, 192930), (507, 82206), (508, 95796), (509, 146370), (513, 81168),
    (514, 64756), (515, 52976), (516, 1338), (517, 45735), (518, 81433), (520, 35081),
    (521, 35029), (522, 42108)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node19_checked : check (⟨[(280, 1)], 0⟩ :: ⟨[(230, 1)], 0⟩ :: ⟨[(224, 1)], 23⟩ :: ⟨[(300, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(274, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(224, 1)], 27⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: rows) node19 = true :=
  by decide +kernel

private def node20 : Refutation 313 :=
  (.combination [
    (0, 17736), (1, 2742), (3, 2850), (4, 2742), (6, 120), (7, 126),
    (9, 444), (11, 126), (12, 8226), (14, 444), (15, 120), (16, 11034),
    (18, 2808), (19, 1296), (23, 24), (25, 24), (27, 24), (29, 24),
    (30, 24), (32, 48), (33, 48), (34, 48), (35, 24), (36, 24),
    (37, 940), (38, 48), (39, 48), (44, 892), (45, 54), (46, 54),
    (50, 892), (51, 24), (52, 24), (56, 54), (57, 54), (61, 24),
    (63, 24), (64, 30), (66, 30), (68, 48), (69, 24), (71, 6),
    (72, 892), (73, 600), (77, 54), (78, 54), (82, 24), (84, 24),
    (85, 30), (87, 30), (89, 48), (90, 24), (92, 6), (93, 600),
    (94, 892), (95, 30), (97, 30), (99, 48), (101, 24), (103, 6),
    (104, 600), (105, 54), (106, 54), (107, 42), (108, 504), (109, 54),
    (110, 600), (113, 2742), (114, 1368), (115, 54), (120, 39), (123, 39),
    (124, 15), (132, 93), (136, 39), (137, 39), (138, 15), (139, 15),
    (140, 15), (144, 93), (146, 39), (149, 39), (150, 15), (151, 15),
    (152, 15), (155, 93), (157, 54), (158, 54), (162, 108), (166, 54),
    (167, 39), (175, 93), (177, 54), (178, 54), (181, 108), (184, 54),
    (187, 54), (193, 108), (196, 54), (197, 54), (204, 108), (207, 12384),
    (209, 1368), (210, 20), (211, 1320), (212, 16452), (213, 5484), (214, 2742),
    (216, 1344), (217, 28746), (218, 2800), (219, 2734), (220, 1340), (221, 29016),
    (222, 2946), (223, 2904), (224, 1314), (225, 440), (226, 924), (227, 1344),
    (228, 606), (229, 120), (230, 54), (232, 28512), (233, 2898), (234, 2856),
    (235, 1290), (238, 29460), (239, 2946), (240, 2904), (241, 1314), (243, 1368),
    (244, 28386), (245, 3012), (246, 2904), (247, 1134), (248, 28320), (249, 4608),
    (250, 2850), (254, 276), (256, 276), (257, 92), (258, 8784), (261, 1464),
    (263, 8784), (264, 1464), (273, 36), (274, 6), (280, 20), (283, 426),
    (284, 6), (288, 1344), (290, 4), (291, 24), (300, 916), (305, 892),
    (309, 24), (315, 24), (322, 72), (325, 546), (326, 1368), (354, 24),
    (355, 24), (356, 24), (357, 24), (362, 24), (363, 24), (364, 24),
    (365, 15), (377, 30), (378, 6), (379, 6), (390, 30), (391, 6),
    (393, 6), (398, 30), (399, 6), (400, 6), (409, 30), (410, 30),
    (411, 30), (425, 15), (426, 15), (428, 15), (434, 15), (435, 15),
    (437, 15), (438, 15), (443, 8226), (444, 5484), (445, 2742), (447, 2742),
    (452, 2896), (453, 1502), (454, 108), (455, 54), (456, 1460), (457, 66),
    (458, 24), (460, 3456), (461, 1866), (462, 276), (464, 1824), (465, 234),
    (466, 192), (469, 216), (470, 162), (471, 108), (472, 54), (473, 120),
    (474, 66), (475, 24), (477, 3408), (478, 1842), (479, 276), (481, 1800),
    (482, 234), (483, 192), (486, 3900), (487, 2310), (488, 720), (489, 444),
    (490, 2268), (491, 678), (492, 636), (493, 318), (494, 4812), (495, 3042),
    (496, 1272), (497, 636), (498, 3006), (499, 1236), (500, 1200), (501, 744),
    (502, 8550), (503, 5700), (504, 2850), (506, 5310), (507, 2460), (508, 2070),
    (509, 2934), (513, 2082), (514, 1642), (515, 750), (516, 138), (517, 26),
    (518, 1536), (520, 1560), (521, 1560)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node20_checked : check (⟨[(280, -1)], -1⟩ :: ⟨[(230, 1)], 0⟩ :: ⟨[(224, 1)], 23⟩ :: ⟨[(300, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(274, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(224, 1)], 27⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: rows) node20 = true :=
  by decide +kernel

private def node18 : Refutation 313 :=
  .split 280 0 node19 node20

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node18_checked : check (⟨[(230, 1)], 0⟩ :: ⟨[(224, 1)], 23⟩ :: ⟨[(300, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(274, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(224, 1)], 27⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: rows) node18 = true :=
  Bool.and_eq_true_iff.mpr ⟨node19_checked, node20_checked⟩

private def node21 : Refutation 313 :=
  (.combination [
    (0, 450), (2, 84), (3, 15), (8, 30), (11, 45), (13, 30),
    (15, 75), (17, 36), (18, 18), (22, 6), (31, 12), (36, 12),
    (39, 6), (42, 6), (46, 6), (49, 6), (55, 12), (60, 9),
    (63, 6), (65, 6), (68, 6), (69, 3), (76, 12), (81, 9),
    (84, 6), (86, 6), (89, 6), (90, 3), (98, 12), (103, 12),
    (104, 6), (105, 6), (108, 6), (109, 6), (112, 36), (113, 18),
    (114, 6), (119, 3), (122, 3), (123, 3), (125, 3), (131, 9),
    (135, 6), (136, 6), (143, 12), (145, 3), (148, 3), (149, 3),
    (150, 3), (151, 3), (154, 9), (156, 6), (157, 6), (161, 12),
    (165, 6), (166, 3), (174, 9), (176, 6), (177, 6), (180, 12),
    (183, 6), (186, 6), (192, 12), (195, 6), (196, 6), (203, 12),
    (206, 168), (208, 18), (209, 18), (210, 12), (211, 342), (212, 54),
    (213, 39), (214, 12), (215, 5), (216, 105), (217, 10), (218, 10),
    (219, 5), (220, 402), (221, 54), (222, 54), (223, 12), (225, 5),
    (226, 5), (227, 105), (228, 10), (229, 10), (230, 5), (231, 402),
    (232, 54), (233, 54), (234, 12), (236, 5), (237, 438), (238, 48),
    (239, 54), (240, 12), (241, 2), (242, 16), (243, 324), (244, 54),
    (245, 54), (247, 372), (248, 54), (249, 48), (251, 108), (252, 18),
    (254, 252), (256, 42), (259, 30), (260, 5), (261, 30), (263, 5),
    (293, 13), (295, 13), (325, 18), (332, 2), (335, 3), (337, 3),
    (345, 4), (361, 3), (362, 3), (364, 3), (369, 3), (370, 3),
    (376, 3), (389, 3), (409, 3), (410, 3), (414, 3), (424, 3),
    (427, 3), (433, 3), (436, 3), (437, 3), (442, 69), (443, 42),
    (444, 15), (446, 27), (451, 10), (452, 5), (455, 5), (459, 114),
    (460, 72), (461, 30), (463, 72), (464, 30), (465, 30), (468, 10),
    (469, 5), (472, 5), (476, 114), (477, 72), (478, 30), (480, 72),
    (481, 30), (482, 30), (485, 120), (486, 82), (487, 44), (488, 30),
    (489, 84), (490, 46), (491, 48), (492, 24), (493, 216), (494, 162),
    (495, 108), (496, 54), (497, 162), (498, 108), (499, 108), (500, 54),
    (501, 108), (502, 60), (503, 12), (505, 72), (506, 24), (507, 36),
    (508, 54), (512, 18), (513, 18), (514, 14), (515, 15), (516, 18),
    (517, 42), (518, 6), (519, 23), (520, 23), (521, 36)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node21_checked : check (⟨[(230, -1)], -1⟩ :: ⟨[(224, 1)], 23⟩ :: ⟨[(300, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(274, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(224, 1)], 27⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: rows) node21 = true :=
  by decide +kernel

private def node17 : Refutation 313 :=
  .split 230 0 node18 node21

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node17_checked : check (⟨[(224, 1)], 23⟩ :: ⟨[(300, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(274, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(224, 1)], 27⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: rows) node17 = true :=
  Bool.and_eq_true_iff.mpr ⟨node18_checked, node21_checked⟩

private def node22 : Refutation 313 :=
  (.combination [
    (0, 6665), (1, 9240), (2, 15024), (4, 360), (5, 13389), (7, 26778),
    (9, 11445), (10, 37560), (12, 22890), (13, 360), (14, 46371), (16, 12297),
    (17, 894), (18, 298), (19, 298), (23, 298), (25, 298), (27, 1565),
    (28, 1863), (33, 1565), (34, 1863), (35, 4680), (39, 1267), (40, 1565),
    (42, 4680), (43, 1863), (44, 1863), (46, 1162), (48, 3115), (49, 1758),
    (50, 1758), (51, 1565), (52, 1863), (54, 1863), (55, 1863), (57, 1565),
    (58, 1863), (59, 1863), (61, 1863), (62, 596), (64, 298), (67, 596),
    (68, 298), (70, 2817), (72, 1565), (73, 1863), (75, 1863), (76, 1863),
    (78, 1565), (79, 1863), (80, 1863), (82, 1863), (83, 596), (85, 298),
    (88, 596), (89, 298), (92, 2817), (93, 298), (99, 298), (103, 596),
    (104, 298), (107, 596), (108, 298), (111, 7512), (112, 3621), (113, 1893),
    (123, 1893), (130, 1893), (136, 1893), (137, 2097), (138, 2583), (142, 1893),
    (148, 1893), (149, 2097), (150, 1893), (153, 1893), (155, 1893), (156, 2097),
    (160, 3990), (164, 1893), (167, 690), (173, 1893), (175, 1893), (176, 2583),
    (179, 4476), (182, 1893), (185, 1893), (191, 3786), (194, 1893), (195, 1893),
    (196, 690), (198, 204), (202, 1728), (203, 2058), (205, 35292), (206, 5364),
    (207, 1119), (208, 6483), (209, 5589), (210, 60096), (211, 22536), (212, 7512),
    (214, 6483), (215, 77751), (216, 7602), (217, 7512), (218, 3621), (219, 94872),
    (220, 14085), (221, 13803), (222, 1320), (223, 3621), (225, 6483), (226, 77751),
    (227, 7602), (228, 7512), (229, 3621), (230, 92442), (231, 14085), (232, 15261),
    (233, 348), (234, 3621), (236, 94698), (237, 13191), (238, 13191), (239, 1728),
    (240, 2622), (242, 84510), (243, 14085), (244, 14085), (246, 83634), (247, 14085),
    (248, 9240), (252, 2430), (255, 405), (258, 6714), (259, 1119), (260, 6714),
    (262, 1119), (266, 6174), (267, 1029), (276, 720), (277, 120), (278, 909),
    (297, 210), (298, 2502), (303, 4575), (324, 3621), (326, 2862), (329, 2862),
    (331, 2892), (338, 204), (339, 2406), (341, 690), (342, 3378), (348, 999),
    (350, 90), (355, 969), (356, 969), (357, 75), (358, 969), (359, 969),
    (363, 1893), (365, 596), (366, 105), (367, 701), (376, 2459), (377, 1863),
    (380, 2459), (389, 2459), (391, 1863), (393, 2459), (397, 1863), (398, 1863),
    (401, 1863), (402, 1863), (404, 596), (407, 596), (423, 1893), (424, 1893),
    (426, 1893), (432, 1893), (433, 1893), (435, 1893), (436, 1893), (441, 30048),
    (442, 22536), (443, 15024), (444, 7512), (445, 7512), (450, 8322), (451, 4431),
    (452, 540), (453, 270), (454, 4341), (455, 450), (456, 360), (458, 25530),
    (459, 15453), (460, 5376), (461, 3837), (462, 12765), (463, 2688), (467, 8322),
    (468, 4431), (469, 540), (470, 270), (471, 4341), (472, 450), (473, 360),
    (475, 27474), (476, 15939), (477, 4404), (478, 3351), (479, 13737), (480, 2202),
    (484, 42396), (485, 30933), (486, 19470), (487, 9735), (488, 30933), (489, 19470),
    (490, 19470), (491, 9735), (492, 56340), (493, 42255), (494, 28170), (495, 14085),
    (496, 42255), (497, 28170), (498, 28170), (499, 14085), (500, 27720), (501, 18480),
    (502, 9240), (504, 17256), (505, 8016), (506, 6792), (507, 7191), (511, 13281),
    (512, 13281), (513, 10569), (515, 1029), (516, 8496), (518, 6912), (519, 7398)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node22_checked : check (⟨[(224, -1)], -24⟩ :: ⟨[(300, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(274, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(224, 1)], 27⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: rows) node22 = true :=
  by decide +kernel

private def node16 : Refutation 313 :=
  .split 224 23 node17 node22

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node16_checked : check (⟨[(300, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(274, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(224, 1)], 27⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: rows) node16 = true :=
  Bool.and_eq_true_iff.mpr ⟨node17_checked, node22_checked⟩

private def node23 : Refutation 313 :=
  (.combination [
    (0, 52946), (1, 492), (4, 3468), (6, 6936), (8, 3468), (9, 1230),
    (11, 6936), (13, 1956), (15, 5754), (16, 3536), (17, 4), (19, 42),
    (20, 4), (22, 4), (24, 4), (26, 206), (27, 210), (32, 160),
    (33, 164), (34, 164), (38, 206), (39, 210), (41, 164), (42, 1296),
    (43, 1296), (48, 4), (49, 4), (50, 206), (51, 210), (53, 1296),
    (54, 810), (56, 160), (57, 164), (58, 164), (60, 324), (61, 1090),
    (63, 1086), (66, 4), (68, 1040), (70, 1202), (71, 206), (72, 210),
    (74, 1296), (75, 810), (77, 160), (78, 164), (79, 164), (81, 324),
    (82, 1090), (84, 1086), (87, 4), (89, 1040), (90, 1202), (92, 604),
    (94, 600), (96, 486), (98, 164), (99, 160), (100, 394), (101, 1042),
    (102, 1090), (103, 1086), (105, 70), (106, 1044), (107, 1202), (110, 5970),
    (111, 3008), (112, 926), (121, 370), (122, 324), (127, 232), (128, 232),
    (129, 1158), (135, 694), (136, 694), (137, 694), (138, 232), (139, 232),
    (141, 1158), (147, 694), (148, 694), (149, 694), (150, 232), (151, 232),
    (152, 1158), (154, 694), (155, 694), (157, 232), (158, 232), (159, 1852),
    (163, 694), (169, 232), (170, 232), (172, 1158), (174, 694), (175, 694),
    (176, 232), (177, 232), (178, 1852), (181, 694), (184, 694), (188, 232),
    (189, 232), (190, 1852), (193, 694), (194, 694), (198, 1620), (200, 232),
    (204, 27860), (205, 3196), (206, 970), (207, 4028), (208, 4166), (209, 54762),
    (210, 5766), (211, 5274), (212, 2514), (213, 4166), (214, 55377), (215, 5274),
    (216, 5274), (217, 2637), (218, 72066), (219, 9024), (220, 8052), (221, 2778),
    (222, 3704), (224, 4166), (225, 55377), (226, 5274), (227, 5274), (228, 2637),
    (229, 72066), (230, 9024), (231, 8052), (232, 2778), (233, 3704), (235, 73314),
    (236, 8052), (237, 8052), (238, 2778), (239, 3704), (241, 57618), (242, 9024),
    (243, 8052), (244, 278), (245, 57204), (246, 9372), (247, 10830), (251, 2496),
    (253, 2496), (254, 832), (277, 1052), (278, 97), (279, 97), (280, 22),
    (281, 116), (282, 75), (283, 895), (284, 970), (302, 4), (319, 648),
    (322, 162), (325, 324), (328, 324), (329, 160), (330, 578), (338, 92),
    (341, 92), (345, 1852), (362, 694), (363, 92), (365, 252), (366, 160),
    (370, 92), (374, 1132), (375, 1296), (376, 1296), (379, 164), (383, 92),
    (387, 1132), (388, 1296), (390, 1296), (392, 164), (395, 486), (396, 810),
    (397, 810), (400, 324), (401, 324), (403, 486), (406, 880), (407, 1040),
    (408, 1040), (422, 694), (423, 694), (425, 694), (431, 694), (432, 694),
    (434, 694), (435, 694), (437, 1852), (438, 1852), (439, 1852), (440, 6012),
    (441, 3252), (442, 492), (443, 246), (444, 2760), (449, 5274), (450, 2637),
    (453, 2637), (457, 12492), (458, 7310), (459, 2128), (461, 6246), (462, 1064),
    (466, 5274), (467, 2637), (470, 2637), (474, 12492), (475, 7310), (476, 2128),
    (478, 6246), (479, 1064), (483, 15540), (484, 10266), (485, 4992), (486, 2496),
    (487, 10266), (488, 4992), (489, 4992), (490, 2496), (491, 30540), (492, 22766),
    (493, 14992), (494, 7496), (495, 22442), (496, 14668), (497, 14344), (498, 8468),
    (499, 37002), (500, 26172), (501, 15342), (502, 4512), (503, 27630), (504, 16800),
    (505, 18258), (506, 8886), (510, 4304), (511, 4304), (512, 3978), (513, 1204),
    (514, 1246), (515, 3886), (517, 3886), (518, 3886)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node23_checked : check (⟨[(300, -1)], -1⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(274, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(224, 1)], 27⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: rows) node23 = true :=
  by decide +kernel

private def node15 : Refutation 313 :=
  .split 300 0 node16 node23

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node15_checked : check (⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(274, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(224, 1)], 27⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: rows) node15 = true :=
  Bool.and_eq_true_iff.mpr ⟨node16_checked, node23_checked⟩

private def node24 : Refutation 313 :=
  (.combination [
    (0, 1902696), (1, 8506), (2, 2196), (3, 22746), (5, 45492), (7, 22746),
    (10, 45492), (11, 2196), (14, 278118), (15, 139200), (16, 4526), (17, 1086),
    (20, 3356), (25, 20890), (26, 25416), (31, 17450), (32, 21976), (34, 14094),
    (35, 14094), (37, 13008), (38, 17534), (41, 14094), (42, 14094), (44, 9568),
    (45, 14094), (47, 14094), (48, 14094), (49, 16364), (50, 20890), (51, 14094),
    (52, 14094), (53, 11922), (54, 1170), (56, 3356), (60, 5612), (62, 1086),
    (65, 9052), (66, 4526), (70, 16364), (71, 20890), (72, 14094), (73, 14094),
    (74, 11922), (75, 1170), (77, 3356), (81, 5612), (83, 1086), (86, 9052),
    (87, 4526), (91, 84), (92, 4442), (94, 1245), (97, 4769), (98, 243),
    (101, 1086), (102, 3440), (105, 4526), (109, 286020), (110, 139716), (111, 3612),
    (117, 3612), (118, 3612), (121, 7224), (123, 3612), (124, 3612), (125, 3612),
    (129, 139716), (134, 143328), (135, 3612), (136, 3612), (139, 139716), (140, 3612),
    (146, 3612), (147, 3612), (148, 3612), (151, 3612), (153, 3612), (154, 3612),
    (158, 7224), (160, 139716), (162, 3612), (171, 3612), (173, 3612), (174, 3612),
    (177, 7224), (179, 139716), (180, 3612), (183, 3612), (189, 7224), (192, 3612),
    (193, 3612), (197, 258), (200, 6966), (203, 1280820), (204, 215448), (206, 184488),
    (207, 144510), (208, 3356106), (209, 249414), (210, 705168), (212, 174714), (213, 2408778),
    (214, 227316), (215, 231708), (216, 112560), (217, 3030720), (218, 294954), (219, 296856),
    (220, 136104), (221, 139716), (223, 174714), (224, 1975338), (225, 186036), (226, 190428),
    (227, 91920), (228, 2037588), (229, 200370), (230, 202272), (231, 88812), (232, 66942),
    (234, 3024558), (235, 278370), (236, 296856), (237, 136104), (238, 90246), (240, 2946216),
    (241, 302016), (242, 296856), (243, 128880), (244, 3005040), (245, 291696), (246, 293760),
    (247, 139200), (285, 20640), (287, 47292), (289, 27156), (292, 25482), (293, 1674),
    (317, 6880), (323, 19176), (325, 127128), (326, 19176), (328, 54354), (329, 27942),
    (330, 34446), (331, 34446), (332, 139716), (335, 3294), (337, 8850), (338, 3294),
    (340, 8850), (342, 12324), (344, 258), (353, 64896), (354, 58188), (355, 44862),
    (356, 54930), (357, 54930), (361, 3612), (362, 6880), (363, 15764), (364, 6880),
    (365, 15764), (368, 9052), (369, 20974), (371, 23146), (372, 927), (374, 29858),
    (375, 23146), (376, 2172), (377, 6880), (378, 15764), (379, 23146), (380, 9052),
    (381, 9052), (382, 20974), (384, 927), (385, 23146), (387, 29858), (388, 2172),
    (389, 23146), (390, 6880), (391, 15764), (392, 9052), (393, 23146), (395, 20974),
    (396, 20974), (397, 8125), (398, 8125), (399, 8125), (400, 8125), (402, 8884),
    (405, 7639), (411, 3612), (416, 3612), (421, 3612), (422, 3612), (424, 7224),
    (430, 3612), (431, 3612), (433, 3612), (434, 3612), (436, 258), (437, 258),
    (438, 258), (439, 2401524), (440, 1696356), (441, 991188), (442, 286020), (443, 2152110),
    (444, 1446942), (446, 1653282), (447, 1403868), (448, 231708), (449, 115854), (451, 6588),
    (452, 116952), (453, 1098), (454, 2196), (456, 317700), (457, 165798), (458, 13896),
    (459, 24648), (460, 158850), (461, 6948), (465, 190428), (466, 95214), (468, 6588),
    (469, 96312), (470, 1098), (471, 2196), (473, 223116), (474, 118506), (475, 13896),
    (476, 24648), (477, 111558), (478, 6948), (482, 296856), (483, 148428), (485, 24648),
    (486, 154590), (487, 6162), (488, 12324), (489, 6162), (490, 414144), (491, 246168),
    (492, 78192), (493, 39096), (494, 241008), (495, 73032), (496, 67872), (497, 23616),
    (498, 331584), (499, 177024), (500, 22464), (501, 7104), (502, 179088), (503, 24528),
    (504, 26592), (505, 13296), (509, 165558), (510, 92784), (511, 103239), (512, 59736),
    (513, 199968), (514, 197478), (516, 67830), (517, 67830)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node24_checked : check (⟨[(233, -1)], -1⟩ :: ⟨[(224, 1)], 24⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(274, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(224, 1)], 27⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: rows) node24 = true :=
  by decide +kernel

private def node14 : Refutation 313 :=
  .split 233 0 node15 node24

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node14_checked : check (⟨[(224, 1)], 24⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(274, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(224, 1)], 27⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: rows) node14 = true :=
  Bool.and_eq_true_iff.mpr ⟨node15_checked, node24_checked⟩

private def node25 : Refutation 313 :=
  (.combination [
    (0, 54864), (1, 10464), (2, 98190), (4, 196380), (6, 90414), (7, 34296),
    (9, 180828), (10, 10464), (11, 68592), (13, 78564), (14, 31614), (15, 864),
    (20, 432), (22, 432), (24, 7393), (25, 8257), (30, 6529), (31, 7393),
    (32, 5665), (33, 1253), (34, 1253), (36, 6529), (37, 7393), (39, 5665),
    (40, 17067), (41, 17067), (44, 864), (46, 10538), (47, 10538), (48, 6961),
    (49, 7825), (50, 1253), (51, 17067), (52, 17067), (54, 4844), (55, 5708),
    (56, 14950), (58, 15814), (59, 10970), (61, 10106), (64, 10970), (65, 10106),
    (69, 6961), (70, 7825), (71, 1253), (72, 17067), (73, 17067), (75, 4844),
    (76, 5708), (77, 14950), (79, 15814), (80, 10970), (82, 10106), (85, 10970),
    (86, 10106), (90, 10538), (92, 9674), (96, 11402), (97, 10538), (100, 10538),
    (101, 10538), (104, 10538), (105, 10538), (108, 61416), (109, 26784), (110, 16254),
    (116, 1677), (117, 1677), (120, 17931), (122, 1677), (123, 1677), (124, 1677),
    (127, 14577), (133, 16254), (134, 16254), (135, 18198), (139, 16254), (145, 16254),
    (146, 16254), (147, 16254), (150, 16254), (152, 16254), (153, 16254), (157, 32508),
    (161, 16254), (164, 1944), (170, 16254), (172, 16254), (173, 18198), (176, 34452),
    (179, 16254), (182, 16254), (188, 32508), (191, 16254), (192, 16254), (193, 1944),
    (199, 10530), (200, 21978), (202, 280854), (203, 56385), (205, 53259), (206, 53793),
    (207, 584850), (208, 78564), (209, 61416), (210, 22134), (211, 55089), (212, 612168),
    (213, 64032), (214, 61416), (215, 26784), (216, 805590), (217, 111474), (218, 110178),
    (219, 10530), (220, 26784), (222, 55089), (223, 600954), (224, 62964), (225, 60348),
    (226, 26250), (227, 795870), (228, 111474), (229, 116010), (230, 6642), (231, 26250),
    (233, 755838), (234, 110178), (235, 110178), (236, 10530), (237, 21940), (239, 673380),
    (240, 112770), (241, 112122), (243, 713556), (244, 112770), (245, 71946), (249, 20412),
    (251, 10692), (252, 5184), (255, 15552), (256, 2592), (257, 15552), (259, 2592),
    (275, 4650), (283, 534), (316, 864), (320, 864), (321, 26784), (323, 24460),
    (324, 5522), (326, 20868), (327, 13230), (328, 26196), (329, 3592), (336, 24900),
    (338, 1944), (339, 28788), (345, 4844), (352, 9993), (353, 9078), (354, 9078),
    (355, 10374), (356, 10374), (360, 16254), (361, 1728), (362, 1728), (363, 7393),
    (364, 7393), (367, 864), (368, 2981), (370, 2117), (372, 864), (373, 18795),
    (374, 17931), (376, 864), (377, 16678), (378, 11402), (380, 864), (381, 2981),
    (384, 2117), (385, 864), (386, 18795), (388, 17931), (389, 864), (390, 16678),
    (392, 11402), (394, 17931), (395, 17931), (396, 1728), (397, 864), (398, 16678),
    (399, 16678), (401, 864), (410, 1677), (415, 1677), (420, 16254), (421, 16254),
    (423, 17931), (429, 16254), (430, 16254), (432, 16254), (433, 16254), (438, 112860),
    (439, 73578), (440, 34296), (441, 17148), (442, 56430), (443, 17148), (447, 84960),
    (448, 50328), (449, 15696), (450, 7848), (451, 47712), (452, 13080), (453, 10464),
    (455, 201888), (456, 127140), (457, 52392), (458, 62874), (459, 100944), (460, 26196),
    (464, 83892), (465, 49794), (466, 15696), (467, 7848), (468, 47178), (469, 13080),
    (470, 10464), (472, 209664), (473, 129084), (474, 48504), (475, 60930), (476, 104832),
    (477, 24252), (481, 377532), (482, 277884), (483, 178236), (484, 89118), (485, 277884),
    (486, 178236), (487, 178236), (488, 89118), (489, 448488), (490, 336366), (491, 224244),
    (492, 112122), (493, 335718), (494, 223596), (495, 222948), (496, 110178), (497, 287784),
    (498, 215838), (499, 143892), (500, 71946), (501, 201798), (502, 129852), (503, 115812),
    (504, 110178), (508, 84690), (509, 84156), (510, 90830), (512, 7089), (513, 58329),
    (515, 55089), (516, 57033)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node25_checked : check (⟨[(224, -1)], -25⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(274, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(224, 1)], 27⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: rows) node25 = true :=
  by decide +kernel

private def node13 : Refutation 313 :=
  .split 224 24 node14 node25

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node13_checked : check (⟨[(265, 1)], 0⟩ :: ⟨[(274, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(224, 1)], 27⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: rows) node13 = true :=
  Bool.and_eq_true_iff.mpr ⟨node14_checked, node25_checked⟩

private def node26 : Refutation 313 :=
  (.combination [
    (0, 15918279381), (1, 776497818), (3, 1552995636), (5, 672824172), (6, 646343106), (8, 1345648344),
    (9, 611705088), (10, 1292686212), (12, 890747148), (13, 148448064), (14, 147240), (15, 147240),
    (18, 16844568), (20, 31356084), (23, 123642894), (24, 123790134), (27, 56457052), (29, 123642894),
    (30, 123790134), (31, 126714144), (32, 92139570), (35, 106651086), (36, 106798326), (38, 126714144),
    (39, 84001590), (40, 126714144), (41, 20063058), (44, 19915818), (47, 35682518), (48, 35829758),
    (49, 35682518), (50, 27544538), (51, 15815918), (54, 147240), (56, 25551156), (58, 8853828),
    (60, 8706588), (62, 8201424), (63, 147240), (65, 8706588), (67, 8412108), (68, 123495654),
    (69, 123642894), (71, 126714144), (72, 72272970), (74, 5804928), (75, 123642894), (76, 9023418),
    (79, 20210298), (81, 20063058), (84, 20210298), (85, 20063058), (89, 210684), (90, 19866600),
    (92, 25487712), (95, 25698396), (96, 25551156), (99, 8706588), (100, 17055252), (103, 8706588),
    (104, 8559348), (105, 8495904), (107, 916298304), (108, 97282308), (109, 9842196), (111, 9842196),
    (112, 9842196), (115, 19684392), (116, 19684392), (119, 29526588), (121, 29526588), (122, 19684392),
    (123, 19684392), (127, 9842196), (128, 9842196), (129, 9842196), (132, 9842196), (133, 9842196),
    (134, 9842196), (138, 9842196), (139, 9842196), (141, 9842196), (142, 9842196), (144, 19684392),
    (145, 19684392), (150, 9842196), (153, 9842196), (154, 45172104), (155, 45172104), (156, 55014300),
    (157, 55014300), (158, 55014300), (159, 35329908), (162, 19684392), (163, 19684392), (165, 9842196),
    (168, 9842196), (171, 9842196), (172, 9842196), (175, 19684392), (176, 19684392), (179, 9842196),
    (180, 9842196), (182, 19684392), (183, 19684392), (184, 19684392), (188, 19684392), (192, 19684392),
    (195, 9842196), (197, 9842196), (201, 3070268424), (202, 519818466), (204, 519818466), (205, 468843042),
    (206, 6562606752), (207, 950936322), (208, 916298304), (209, 152296608), (210, 79595770), (211, 3058525440),
    (212, 611705088), (213, 611705088), (215, 4612527840), (216, 764506032), (217, 755294280), (218, 45840930),
    (221, 519376746), (222, 6831883545), (223, 1138638549), (224, 945824892), (225, 107124504), (226, 7224904068),
    (227, 951378042), (228, 945824892), (229, 87440112), (230, 97282308), (232, 7051765068), (233, 891379200),
    (234, 926140500), (235, 126808896), (236, 97282308), (238, 6497808876), (239, 942354624), (240, 935982696),
    (241, 97282308), (242, 6129516912), (243, 925362816), (244, 945824892), (245, 122770020), (249, 611705088),
    (251, 101950848), (253, 611705088), (254, 663612420), (255, 212552918), (256, 5300640), (258, 883440),
    (259, 4914095976), (263, 819015996), (264, 4914095976), (268, 819015996), (272, 548052240), (273, 91342040),
    (288, 152296608), (289, 80502012), (296, 25953666), (308, 88435395), (310, 206126121), (314, 19930044),
    (315, 8495904), (322, 124415264), (323, 99427448), (331, 90404842), (335, 107531486), (338, 254247066),
    (340, 129467768), (342, 19684392), (348, 84350556), (351, 363482982), (352, 373325178), (353, 322349754),
    (354, 165901102), (355, 382725654), (361, 33983616), (362, 126714144), (363, 160697760), (364, 51419142),
    (366, 119463700), (367, 35682518), (368, 16844568), (369, 155146218), (371, 8706588), (372, 61528154),
    (373, 147008238), (376, 17139048), (377, 11587506), (379, 294480), (380, 117690726), (383, 117985206),
    (385, 160697760), (386, 34511130), (387, 127008624), (389, 160697760), (390, 43007034), (391, 294480),
    (393, 155209662), (394, 36040442), (395, 45417756), (396, 33983616), (397, 180697374), (398, 25845636),
    (400, 45417756), (401, 19999614), (404, 19999614), (405, 8706588), (407, 9842196), (409, 9842196),
    (411, 35329908), (416, 35329908), (418, 35329908), (422, 19684392), (426, 9842196), (429, 9842196),
    (436, 55014300), (437, 1597279428), (438, 923682574), (439, 250085720), (441, 798639714), (442, 125042860),
    (446, 1835115264), (447, 1223410176), (448, 611705088), (450, 1223410176), (451, 611705088), (452, 611705088),
    (454, 1437330204), (455, 835408340), (456, 233486476), (458, 718665102), (459, 116743238), (463, 3140552544),
    (464, 2301852156), (465, 1463151768), (466, 731575884), (467, 2109038499), (468, 1270338111), (469, 1077524454),
    (470, 153134913), (471, 1727875860), (472, 1123738146), (473, 519600432), (474, 765644028), (475, 863937930),
    (476, 259800216), (480, 2166902016), (481, 1497038180), (482, 827174344), (483, 672522708), (484, 1402331712),
    (485, 732467876), (486, 637761408), (488, 3160236936), (489, 2321536548), (490, 1482836160), (491, 741418080),
    (492, 2315164620), (493, 1476464232), (494, 1470092304), (495, 722302296), (496, 2416778904), (497, 1593724032),
    (498, 770669160), (499, 70384308), (500, 1614186108), (501, 791131236), (502, 811593312), (503, 131770536),
    (507, 442710324), (508, 854095734), (509, 870560028), (510, 337426662), (511, 426006426), (512, 476981850),
    (514, 380947490), (515, 436290342)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node26_checked : check (⟨[(265, -1)], -1⟩ :: ⟨[(274, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(224, 1)], 27⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: rows) node26 = true :=
  by decide +kernel

private def node12 : Refutation 313 :=
  .split 265 0 node13 node26

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node12_checked : check (⟨[(274, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(224, 1)], 27⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: rows) node12 = true :=
  Bool.and_eq_true_iff.mpr ⟨node13_checked, node26_checked⟩

private def node27 : Refutation 313 :=
  (.combination [
    (0, 3360930), (4, 175368), (5, 50376), (7, 350736), (8, 22428), (9, 58758),
    (11, 785448), (12, 428652), (13, 23104), (17, 18498), (19, 9182), (22, 47914),
    (23, 71018), (28, 24810), (29, 47914), (32, 7802), (34, 6312), (35, 29416),
    (38, 11794), (40, 2794), (42, 6312), (45, 13773), (46, 15628), (47, 38732),
    (49, 11794), (50, 11794), (51, 7476), (53, 15628), (56, 11794), (57, 37768),
    (59, 14664), (62, 35080), (63, 11976), (67, 24810), (68, 47914), (69, 7802),
    (71, 11794), (74, 17008), (77, 10088), (78, 16792), (79, 6312), (82, 11794),
    (83, 39671), (84, 16567), (88, 19270), (89, 3834), (94, 42374), (95, 19270),
    (98, 14664), (99, 37768), (102, 37768), (103, 14664), (106, 840312), (107, 392724),
    (108, 31032), (114, 31032), (115, 31032), (118, 62064), (120, 31032), (121, 31032),
    (122, 31032), (131, 31032), (132, 31032), (133, 31032), (137, 31032), (143, 31032),
    (144, 31032), (145, 31032), (148, 31032), (150, 31032), (151, 31032), (155, 62064),
    (159, 31032), (168, 31032), (170, 31032), (171, 31032), (174, 62064), (177, 31032),
    (180, 31032), (186, 62064), (189, 31032), (190, 31032), (197, 46344), (198, 15720),
    (200, 3730140), (201, 641706), (203, 433770), (204, 302292), (205, 4124484), (206, 406608),
    (207, 411096), (208, 178116), (209, 351132), (210, 4552002), (211, 420444), (212, 452880),
    (213, 199008), (214, 8750664), (215, 898752), (216, 933408), (217, 361692), (218, 37666),
    (220, 433770), (221, 2799900), (222, 249240), (223, 285816), (224, 115476), (225, 8769886),
    (226, 847618), (227, 933408), (229, 392724), (231, 8945826), (232, 843258), (233, 933408),
    (234, 361692), (235, 62210), (237, 8473236), (238, 968064), (239, 933408), (240, 315348),
    (241, 8866548), (242, 898752), (243, 886656), (244, 384660), (249, 210024), (250, 35004),
    (282, 138624), (285, 214608), (286, 53266), (287, 140450), (290, 138624), (298, 13998),
    (307, 6096), (311, 361692), (314, 46208), (319, 8064), (321, 57450), (322, 35080),
    (323, 447588), (326, 41950), (327, 75124), (330, 19784), (332, 25362), (334, 46556),
    (335, 27432), (339, 60100), (350, 155886), (351, 117606), (352, 62112), (353, 90060),
    (354, 117606), (358, 31032), (359, 46208), (360, 83204), (361, 32210), (362, 69206),
    (365, 64572), (366, 46208), (367, 13998), (368, 64572), (370, 25792), (371, 94998),
    (372, 76366), (374, 20416), (375, 69206), (376, 50574), (377, 20416), (378, 46208),
    (379, 47914), (380, 1931), (382, 47914), (383, 225), (384, 83204), (386, 46208),
    (387, 45983), (388, 75177), (389, 34189), (390, 45983), (392, 76366), (393, 58002),
    (394, 46208), (395, 46208), (396, 68564), (397, 58002), (399, 36996), (400, 30158),
    (402, 36996), (403, 30383), (404, 25792), (408, 31032), (413, 31032), (418, 31032),
    (419, 31032), (421, 62064), (427, 31032), (428, 31032), (430, 31032), (431, 31032),
    (436, 456984), (437, 243788), (438, 30592), (439, 54864), (440, 228492), (441, 15296),
    (445, 465300), (446, 236790), (447, 8280), (448, 54864), (449, 243864), (450, 15354),
    (451, 22428), (453, 1074120), (454, 548960), (455, 23800), (457, 537060), (458, 11900),
    (462, 285816), (463, 142908), (465, 54864), (466, 152052), (467, 9144), (468, 18288),
    (470, 3733632), (471, 2800224), (472, 1866816), (473, 933408), (474, 3247706), (475, 2314298),
    (476, 2761780), (478, 2513312), (479, 1202880), (480, 691264), (481, 179648), (482, 210024),
    (483, 721314), (484, 209698), (485, 239748), (486, 119874), (487, 1841544), (488, 1223484),
    (489, 605424), (490, 302712), (491, 1188828), (492, 570768), (493, 536112), (494, 198744),
    (495, 1238664), (496, 736668), (497, 234672), (498, 117336), (499, 732636), (500, 230640),
    (501, 226608), (502, 129432), (506, 142906), (507, 511737), (508, 189332), (509, 105510),
    (510, 129294), (511, 201900), (513, 194844), (514, 222390)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node27_checked : check (⟨[(274, -1)], -1⟩ :: ⟨[(224, 1)], 25⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(224, 1)], 27⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: rows) node27 = true :=
  by decide +kernel

private def node11 : Refutation 313 :=
  .split 274 0 node12 node27

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node11_checked : check (⟨[(224, 1)], 25⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(224, 1)], 27⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: rows) node11 = true :=
  Bool.and_eq_true_iff.mpr ⟨node12_checked, node27_checked⟩

private def node28 : Refutation 313 :=
  (.combination [
    (0, 724731), (1, 1130256), (3, 1462578), (4, 410838), (6, 2925156), (7, 182076),
    (8, 821676), (10, 1026912), (11, 396888), (12, 25852), (16, 1276), (19, 12926),
    (21, 105004), (22, 130856), (27, 79152), (28, 105004), (29, 52024), (33, 77876),
    (34, 103728), (36, 52024), (37, 197246), (38, 197246), (41, 25852), (43, 106444),
    (44, 145222), (45, 79152), (46, 105004), (48, 197246), (49, 197246), (51, 53300),
    (52, 79152), (53, 158468), (55, 197246), (56, 145222), (58, 119370), (61, 132296),
    (62, 106444), (65, 12926), (66, 92078), (67, 117930), (69, 197246), (70, 197246),
    (72, 66226), (73, 92078), (74, 197246), (76, 197246), (77, 132296), (79, 106444),
    (82, 158148), (83, 132296), (87, 131020), (89, 105168), (93, 156872), (94, 131020),
    (97, 132296), (98, 132296), (101, 132296), (102, 132296), (105, 821493), (106, 342468),
    (107, 195696), (113, 36531), (114, 36531), (117, 232227), (119, 36531), (120, 36531),
    (121, 36531), (124, 159165), (130, 195696), (131, 269082), (132, 195696), (136, 195696),
    (142, 195696), (143, 269082), (144, 195696), (147, 195696), (149, 195696), (150, 269082),
    (154, 464778), (158, 195696), (167, 195696), (169, 195696), (170, 195696), (173, 391392),
    (176, 195696), (179, 195696), (185, 391392), (188, 195696), (189, 195696), (192, 73386),
    (196, 146772), (197, 244620), (199, 3687579), (200, 711900), (202, 711900), (203, 708072),
    (204, 7906710), (205, 1026912), (206, 821493), (207, 308037), (208, 711900), (209, 8056689),
    (210, 867012), (211, 821493), (212, 342468), (213, 9915903), (214, 1462578), (215, 1628739),
    (217, 342468), (219, 750678), (220, 8017911), (221, 828234), (222, 821493), (223, 342468),
    (224, 10322343), (225, 1423800), (226, 1408581), (227, 146772), (228, 342468), (230, 9783825),
    (231, 1419972), (232, 1408581), (233, 146772), (234, 286616), (236, 8911191), (237, 1501356),
    (238, 1481967), (240, 9424893), (241, 1501356), (242, 968265), (248, 511272), (249, 85212),
    (252, 258750), (253, 43125), (257, 26964), (261, 4494), (263, 45564), (266, 7594),
    (272, 34431), (290, 43125), (295, 34431), (313, 25852), (317, 25852), (318, 342468),
    (320, 291876), (321, 152718), (322, 147046), (323, 244179), (324, 83306), (325, 329104),
    (326, 86475), (332, 73386), (333, 433270), (336, 178230), (342, 55852), (349, 100674),
    (350, 137205), (351, 133377), (352, 137205), (353, 175983), (357, 195696), (358, 8579),
    (359, 54256), (360, 103728), (361, 106280), (364, 17273), (365, 51704), (367, 51704),
    (369, 38778), (370, 251502), (371, 248950), (373, 12926), (374, 212724), (375, 158148),
    (377, 25852), (378, 51704), (381, 25852), (383, 251502), (385, 223098), (386, 51704),
    (387, 251502), (388, 25852), (389, 171074), (391, 248950), (392, 223098), (393, 51704),
    (394, 25852), (395, 248950), (396, 223098), (398, 28404), (399, 25852), (401, 2552),
    (403, 12926), (407, 36531), (412, 36531), (417, 195696), (418, 195696), (420, 232227),
    (426, 195696), (427, 195696), (429, 195696), (430, 195696), (435, 1437750), (436, 924294),
    (437, 410838), (438, 205419), (439, 718875), (440, 205419), (444, 1231164), (445, 752139),
    (446, 273114), (447, 136557), (448, 706620), (449, 227595), (450, 182076), (452, 2925156),
    (453, 1729687), (454, 534218), (455, 638559), (456, 1462578), (457, 267109), (461, 1231164),
    (462, 752139), (463, 273114), (464, 136557), (465, 745398), (466, 266373), (467, 259632),
    (468, 116334), (469, 3684312), (470, 2600733), (471, 1517154), (472, 1115037), (473, 2407284),
    (474, 1323705), (475, 1130256), (478, 4753692), (479, 3491883), (480, 2230074), (481, 1115037),
    (482, 3480492), (483, 2218683), (484, 2207292), (485, 1080864), (486, 5927868), (487, 4445901),
    (488, 2963934), (489, 1481967), (490, 4426512), (491, 2944545), (492, 2925156), (493, 1423800),
    (494, 3873060), (495, 2904795), (496, 1936530), (497, 968265), (498, 2714172), (499, 1745907),
    (500, 1555284), (501, 1423800), (505, 1094258), (506, 1158888), (507, 1210912), (509, 109593),
    (510, 773895), (512, 770067), (513, 657903)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node28_checked : check (⟨[(224, -1)], -26⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(224, 1)], 27⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: rows) node28 = true :=
  by decide +kernel

private def node10 : Refutation 313 :=
  .split 224 25 node11 node28

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node10_checked : check (⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(224, 1)], 27⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: rows) node10 = true :=
  Bool.and_eq_true_iff.mpr ⟨node11_checked, node28_checked⟩

private def node29 : Refutation 313 :=
  (.combination [
    (0, 16809222), (2, 941682), (3, 743904), (5, 1883364), (6, 142200), (7, 1487808),
    (9, 2144806), (10, 742952), (17, 72696), (20, 180498), (21, 180498), (26, 180498),
    (27, 180498), (28, 263232), (30, 46260), (32, 180498), (33, 180498), (35, 263232),
    (36, 180498), (38, 82734), (41, 82734), (44, 107802), (45, 107802), (47, 180498),
    (48, 180498), (50, 107802), (51, 107802), (52, 113379), (54, 180498), (55, 72696),
    (57, 72696), (60, 5577), (61, 5577), (62, 67119), (63, 4461), (64, 67119),
    (65, 180498), (66, 180498), (67, 46260), (69, 180498), (71, 134238), (72, 134238),
    (73, 216972), (75, 134238), (77, 180498), (79, 82734), (81, 82734), (82, 82734),
    (86, 72696), (88, 72696), (92, 72696), (93, 72696), (96, 72696), (97, 72696),
    (100, 72696), (101, 72696), (104, 2021056), (105, 794456), (106, 128994), (109, 15048),
    (112, 112812), (113, 112812), (116, 241806), (118, 112812), (119, 127860), (120, 112812),
    (123, 16182), (129, 128994), (130, 128994), (131, 128994), (135, 128994), (141, 113946),
    (142, 113946), (143, 113946), (144, 15048), (145, 15048), (146, 144042), (147, 30096),
    (148, 113946), (149, 113946), (151, 15048), (152, 15048), (153, 257988), (155, 30096),
    (157, 128994), (166, 128994), (168, 128994), (169, 128994), (172, 257988), (175, 113946),
    (178, 113946), (182, 15048), (183, 15048), (184, 257988), (185, 30096), (187, 113946),
    (188, 113946), (190, 30096), (192, 15048), (194, 15048), (195, 155646), (196, 72246),
    (198, 8590578), (199, 965580), (200, 318866), (201, 965580), (202, 1104220), (203, 16134510),
    (204, 2032556), (205, 1660604), (206, 644326), (207, 311316), (208, 3781602), (209, 311316),
    (210, 465828), (211, 84558), (212, 20266740), (213, 2362894), (214, 2362894), (215, 710606),
    (218, 965580), (219, 6433896), (220, 466628), (221, 745592), (222, 186820), (223, 20786856),
    (224, 2486644), (225, 2408038), (226, 695558), (227, 794456), (229, 20572818), (230, 2362894),
    (231, 2362894), (232, 710606), (233, 106200), (235, 18901140), (236, 2362894), (237, 2362894),
    (238, 524864), (239, 19523724), (240, 2362894), (241, 2221846), (242, 524864), (247, 831840),
    (248, 138640), (257, 7359600), (260, 1226600), (280, 318866), (283, 180226), (284, 95668),
    (285, 659374), (288, 318866), (308, 113946), (310, 294444), (317, 254544), (319, 100050),
    (320, 196662), (324, 175254), (325, 227658), (330, 126708), (332, 175254), (333, 185976),
    (339, 30096), (348, 135372), (349, 218088), (350, 248184), (352, 248184), (356, 128994),
    (359, 263232), (360, 263232), (361, 149853), (363, 145392), (366, 145392), (368, 67119),
    (369, 180498), (370, 325890), (373, 113379), (377, 46260), (380, 46260), (382, 180498),
    (384, 180498), (385, 263232), (386, 216972), (387, 82734), (390, 325890), (391, 180498),
    (394, 279630), (395, 180498), (398, 325890), (401, 62658), (402, 67119), (406, 112812),
    (411, 97764), (416, 113946), (417, 98898), (419, 241806), (425, 128994), (426, 128994),
    (428, 98898), (429, 113946), (431, 30096), (433, 30096), (434, 2776460), (435, 1760182),
    (436, 743904), (437, 371952), (438, 1388230), (439, 371952), (443, 595716), (444, 341154),
    (445, 86592), (446, 296712), (447, 368958), (448, 114396), (449, 142200), (451, 3304576),
    (452, 1827542), (453, 350508), (454, 109842), (455, 1652288), (456, 175254), (460, 745592),
    (461, 372796), (463, 371952), (464, 465784), (465, 92988), (466, 185976), (467, 92988),
    (468, 5458804), (469, 3746324), (470, 2033844), (471, 1016922), (472, 3667718), (473, 1955238),
    (474, 1876632), (475, 781104), (477, 5187940), (478, 3535652), (479, 1883364), (480, 941682),
    (481, 3535652), (482, 1883364), (483, 1883364), (484, 941682), (485, 6302392), (486, 4464362),
    (487, 2626332), (488, 1313166), (489, 4464362), (490, 2626332), (491, 2626332), (492, 1313166),
    (493, 4775128), (494, 3078146), (495, 1381164), (496, 209046), (497, 3191642), (498, 1494660),
    (499, 1608156), (500, 1313166), (504, 621036), (505, 1598552), (506, 789894), (507, 79308),
    (508, 417744), (509, 943366), (511, 541494), (512, 804726)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node29_checked : check (⟨[(275, -1)], -1⟩ :: ⟨[(224, 1)], 26⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(224, 1)], 27⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: rows) node29 = true :=
  by decide +kernel

private def node9 : Refutation 313 :=
  .split 275 0 node10 node29

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node9_checked : check (⟨[(224, 1)], 26⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(224, 1)], 27⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: rows) node9 = true :=
  Bool.and_eq_true_iff.mpr ⟨node10_checked, node29_checked⟩

private def node30 : Refutation 313 :=
  (.combination [
    (0, 265985159), (1, 306403518), (2, 244284288), (4, 612807036), (5, 175416576), (6, 488568576),
    (8, 250481442), (9, 62821080), (10, 15933474), (16, 4315212), (17, 3061304), (19, 36182160),
    (20, 52115634), (25, 20248686), (26, 36182160), (27, 27271116), (31, 20248686), (32, 36182160),
    (34, 27271116), (35, 18640692), (36, 18640692), (37, 22955904), (40, 7022430), (43, 15933474),
    (44, 31866948), (46, 18640692), (47, 18640692), (50, 15933474), (51, 15783337), (53, 18640692),
    (54, 18640692), (56, 2707218), (59, 31716811), (60, 15783337), (64, 23309990), (65, 39243464),
    (67, 18640692), (68, 18640692), (70, 7376516), (71, 23309990), (72, 27271116), (74, 18640692),
    (75, 11264176), (76, 4669298), (78, 8630424), (80, 35828074), (81, 19894600), (85, 15579388),
    (86, 354086), (91, 31512862), (92, 15579388), (95, 20940360), (96, 15579388), (99, 15579388),
    (100, 20940360), (102, 3265253), (103, 206627298), (104, 34519659), (105, 27388611), (109, 1506387),
    (111, 21564112), (112, 21564112), (115, 48952723), (117, 21564112), (118, 21564112), (119, 23070499),
    (122, 5824499), (128, 27388611), (129, 30954135), (130, 27388611), (134, 27388611), (140, 27388611),
    (141, 30954135), (142, 27388611), (145, 27388611), (147, 27388611), (148, 30954135), (152, 58342746),
    (156, 25882224), (162, 1506387), (163, 1506387), (165, 28894998), (166, 3012774), (167, 25882224),
    (168, 25882224), (169, 1506387), (170, 1506387), (171, 54777222), (173, 3012774), (174, 25882224),
    (177, 25882224), (181, 1506387), (182, 1506387), (183, 54777222), (185, 3012774), (186, 25882224),
    (187, 25882224), (190, 6578298), (192, 1506387), (193, 1506387), (194, 11650209), (195, 43127013),
    (196, 3012774), (197, 752335869), (198, 141934962), (200, 171367560), (201, 171367560), (202, 1709118117),
    (203, 319349154), (204, 206627298), (205, 37532433), (206, 158421924), (207, 1621409829), (208, 250481442),
    (209, 206627298), (210, 37532433), (211, 2046527547), (212, 306403518), (213, 299489703), (215, 34519659),
    (217, 180551472), (218, 1590241959), (219, 228351894), (220, 202108137), (221, 39038820), (222, 1810495701),
    (223, 284273970), (224, 284273970), (225, 11650209), (226, 39038820), (228, 1823441337), (229, 297219606),
    (230, 284273970), (231, 11650209), (232, 24713340), (234, 1823405742), (235, 369144402), (236, 290852268),
    (238, 1796307924), (239, 361102944), (240, 216771120), (250, 22570344), (251, 3761724), (255, 104975028),
    (259, 17495838), (261, 51782544), (264, 8630424), (268, 279211038), (269, 46535173), (288, 18367824),
    (291, 18367824), (293, 40497372), (311, 18613960), (314, 8041458), (315, 21294446), (316, 39038820),
    (318, 73089069), (319, 52483397), (320, 102460149), (321, 43113330), (323, 89514513), (324, 50598900),
    (327, 6280192), (330, 3565524), (331, 91980810), (340, 14325480), (347, 36898468), (348, 84882404),
    (349, 87895178), (350, 74949542), (351, 94066316), (355, 25882224), (356, 13499124), (357, 13499124),
    (358, 59138064), (359, 59138064), (360, 11487779), (363, 31866948), (365, 40497372), (367, 2857355),
    (368, 50507640), (369, 59138064), (371, 29009593), (372, 47650285), (373, 29009593), (374, 7715147),
    (375, 25744340), (376, 31866948), (379, 25744340), (381, 50507640), (383, 44385032), (384, 40497372),
    (385, 59138064), (386, 19202926), (387, 25744340), (389, 59138064), (390, 44385032), (391, 31866948),
    (392, 10572502), (393, 59138064), (394, 44385032), (396, 21294446), (397, 29924870), (398, 15171838),
    (405, 21564112), (410, 21564112), (415, 27388611), (416, 27388611), (418, 45939949), (424, 25882224),
    (425, 24375837), (427, 25882224), (428, 24375837), (433, 563633442), (434, 400818769), (435, 238004096),
    (436, 131562432), (437, 281816721), (438, 119002048), (442, 601314594), (443, 432219729), (444, 263124864),
    (445, 131562432), (446, 388365585), (447, 219270720), (448, 175416576), (450, 612807036), (451, 405298143),
    (452, 197789250), (453, 266222787), (454, 306403518), (455, 98894625), (459, 574199628), (460, 411130311),
    (461, 248060994), (462, 124030497), (463, 384886554), (464, 221817237), (465, 195573480), (466, 45299226),
    (467, 1067194626), (468, 794570865), (469, 521947104), (470, 260973552), (471, 794570865), (472, 521947104),
    (473, 521947104), (474, 260973552), (476, 1067194626), (477, 794570865), (478, 521947104), (479, 260973552),
    (480, 781625229), (481, 509001468), (482, 496055832), (483, 222136644), (484, 1163409072), (485, 872556804),
    (486, 581704536), (487, 290852268), (488, 794264670), (489, 503412402), (490, 425120268), (491, 55975866),
    (492, 867084480), (493, 650313360), (494, 433542240), (495, 216771120), (496, 545020356), (497, 328249236),
    (498, 222956232), (499, 18008568), (503, 311112216), (504, 318926844), (505, 320306688), (507, 35259738),
    (508, 120991095), (510, 133936731), (511, 103722498)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node30_checked : check (⟨[(224, -1)], -27⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(224, 1)], 27⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: rows) node30 = true :=
  by decide +kernel

private def node8 : Refutation 313 :=
  .split 224 26 node9 node30

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node8_checked : check (⟨[(254, 1)], 0⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(224, 1)], 27⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: rows) node8 = true :=
  Bool.and_eq_true_iff.mpr ⟨node9_checked, node30_checked⟩

private def node31 : Refutation 313 :=
  (.combination [
    (0, 62775), (1, 1902), (4, 354), (5, 3804), (7, 15300), (8, 8481),
    (9, 297), (10, 275), (13, 178), (15, 436), (17, 255), (18, 988),
    (19, 1285), (24, 966), (25, 1263), (26, 1125), (27, 351), (28, 532),
    (30, 513), (31, 810), (33, 1125), (36, 634), (39, 337), (42, 255),
    (43, 552), (44, 351), (47, 118), (49, 179), (50, 294), (52, 63),
    (53, 220), (54, 77), (56, 645), (58, 887), (59, 590), (63, 436),
    (64, 733), (65, 532), (70, 179), (71, 711), (74, 39), (75, 258),
    (77, 1125), (79, 1186), (80, 889), (84, 297), (87, 414), (90, 733),
    (91, 436), (94, 728), (95, 475), (98, 750), (99, 453), (102, 16362),
    (103, 7650), (104, 198), (110, 198), (111, 198), (114, 396), (116, 198),
    (117, 198), (118, 198), (127, 198), (128, 825), (129, 198), (133, 198),
    (139, 198), (140, 825), (141, 198), (144, 198), (146, 198), (147, 825),
    (151, 1023), (155, 198), (164, 198), (166, 198), (167, 198), (170, 396),
    (173, 198), (176, 198), (182, 396), (185, 198), (186, 198), (189, 627),
    (193, 396), (196, 72234), (197, 12336), (199, 12138), (200, 8061), (201, 168084),
    (202, 17202), (203, 16362), (204, 7650), (205, 5739), (206, 75549), (207, 6858),
    (208, 7566), (209, 3252), (210, 164046), (211, 15960), (212, 18837), (214, 7650),
    (216, 7368), (217, 95583), (218, 8766), (219, 9474), (220, 4206), (221, 110493),
    (222, 9717), (223, 11256), (224, 4602), (225, 1711), (227, 169569), (228, 16191),
    (229, 16956), (230, 7452), (231, 2897), (233, 169035), (234, 17616), (235, 17583),
    (236, 7056), (237, 170190), (238, 17550), (239, 16758), (240, 7122), (277, 132),
    (280, 2850), (282, 4398), (285, 2957), (286, 355), (301, 6198), (303, 118),
    (310, 44), (315, 528), (316, 8712), (319, 777), (321, 1996), (322, 519),
    (323, 1901), (324, 1539), (326, 74), (328, 531), (329, 627), (331, 531),
    (333, 1026), (335, 510), (346, 4092), (347, 4224), (348, 2865), (349, 2091),
    (350, 2634), (354, 198), (355, 44), (356, 950), (357, 1169), (358, 2075),
    (359, 480), (361, 1466), (362, 395), (364, 1817), (367, 950), (368, 1466),
    (370, 689), (371, 1244), (372, 986), (373, 689), (374, 1104), (375, 458),
    (378, 1518), (380, 950), (382, 1104), (383, 1169), (384, 1543), (385, 1169),
    (386, 1104), (388, 1466), (389, 1104), (390, 458), (391, 458), (392, 1348),
    (393, 1167), (395, 906), (396, 1422), (397, 1060), (398, 492), (399, 297),
    (400, 415), (404, 198), (409, 198), (414, 198), (415, 198), (417, 396),
    (423, 198), (424, 198), (426, 198), (427, 198), (432, 19104), (433, 10466),
    (434, 1828), (435, 1062), (436, 9552), (437, 914), (441, 7566), (442, 3783),
    (444, 1062), (445, 3960), (446, 177), (447, 354), (449, 73467), (450, 54630),
    (451, 35793), (452, 16956), (453, 63705), (454, 44868), (455, 53943), (457, 46815),
    (458, 9474), (459, 4737), (461, 1062), (462, 4914), (463, 177), (464, 354),
    (466, 11256), (467, 5628), (469, 2052), (470, 6141), (471, 513), (472, 1026),
    (473, 513), (475, 20052), (476, 11058), (477, 2064), (478, 2052), (479, 11313),
    (480, 2319), (481, 2574), (482, 1287), (483, 27996), (484, 17469), (485, 6942),
    (486, 3471), (487, 17436), (488, 6909), (489, 6876), (490, 3372), (491, 24300),
    (492, 14664), (493, 5028), (494, 2514), (495, 14400), (496, 4764), (497, 4500),
    (498, 3306), (502, 10311), (503, 5269), (504, 5096), (505, 3432), (506, 3960),
    (507, 3822), (509, 3048), (510, 2964)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node31_checked : check (⟨[(254, -1)], -1⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(224, 1)], 27⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: rows) node31 = true :=
  by decide +kernel

private def node7 : Refutation 313 :=
  .split 254 0 node8 node31

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node7_checked : check (⟨[(234, 1)], 0⟩ :: ⟨[(224, 1)], 27⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: rows) node7 = true :=
  Bool.and_eq_true_iff.mpr ⟨node8_checked, node31_checked⟩

private def node32 : Refutation 313 :=
  (.combination [
    (0, 27961), (2, 234), (6, 6124), (7, 3152), (8, 90), (12, 54),
    (17, 511), (18, 601), (23, 421), (24, 511), (26, 367), (27, 367),
    (29, 367), (30, 457), (33, 367), (34, 367), (36, 277), (37, 367),
    (39, 367), (40, 367), (41, 421), (42, 511), (43, 367), (44, 367),
    (45, 367), (46, 36), (48, 54), (52, 90), (57, 180), (58, 90),
    (62, 421), (63, 511), (64, 367), (65, 367), (66, 367), (67, 36),
    (69, 54), (73, 90), (78, 180), (79, 90), (83, 36), (84, 54),
    (89, 90), (94, 90), (97, 90), (101, 6232), (102, 3152), (103, 72),
    (109, 72), (110, 72), (113, 144), (115, 72), (116, 72), (117, 72),
    (126, 72), (127, 72), (128, 72), (132, 72), (138, 72), (139, 72),
    (140, 72), (143, 72), (145, 72), (146, 72), (150, 144), (154, 72),
    (163, 72), (165, 72), (166, 72), (169, 144), (172, 72), (175, 72),
    (181, 144), (184, 72), (185, 72), (192, 144), (195, 28224), (196, 4591),
    (198, 4545), (199, 4311), (200, 64821), (201, 5293), (202, 6232), (204, 4621),
    (205, 64092), (206, 6104), (207, 6104), (208, 3052), (209, 66579), (210, 6394),
    (211, 6448), (212, 3080), (213, 3055), (215, 4509), (216, 58800), (217, 5600),
    (218, 5600), (219, 2800), (220, 62010), (221, 5970), (222, 6024), (223, 2868),
    (224, 2843), (226, 66624), (227, 6232), (228, 6448), (229, 3080), (230, 2772),
    (232, 65328), (233, 6664), (234, 6448), (235, 2882), (236, 66642), (237, 6394),
    (238, 6376), (239, 3152), (261, 72), (262, 12), (270, 36), (274, 36),
    (277, 140), (279, 212), (281, 64), (285, 176), (289, 288), (291, 76),
    (294, 3152), (309, 180), (310, 54), (315, 731), (317, 2252), (318, 770),
    (320, 2001), (321, 824), (322, 896), (323, 896), (329, 75), (332, 36),
    (334, 144), (337, 97), (339, 97), (345, 1223), (346, 1389), (347, 1227),
    (348, 1389), (349, 1389), (353, 72), (354, 180), (356, 180), (357, 288),
    (360, 104), (361, 547), (363, 547), (364, 36), (366, 655), (367, 547),
    (369, 180), (370, 288), (371, 547), (372, 180), (373, 180), (374, 547),
    (376, 36), (377, 547), (379, 655), (381, 547), (382, 180), (383, 288),
    (384, 180), (385, 547), (386, 36), (387, 547), (388, 547), (389, 144),
    (390, 144), (391, 144), (392, 144), (394, 108), (397, 144), (403, 72),
    (408, 72), (413, 72), (414, 72), (416, 144), (422, 72), (423, 72),
    (425, 72), (426, 72), (431, 24928), (432, 18696), (433, 12464), (434, 6232),
    (435, 22787), (436, 16555), (437, 20646), (439, 22668), (440, 6104), (441, 3052),
    (444, 3052), (448, 6862), (449, 3569), (450, 276), (451, 288), (452, 3548),
    (453, 255), (454, 234), (457, 5600), (458, 2800), (461, 2800), (465, 6672),
    (466, 3552), (467, 432), (468, 288), (469, 3570), (470, 450), (471, 468),
    (472, 234), (474, 6448), (475, 3224), (477, 288), (478, 3296), (479, 72),
    (480, 144), (481, 72), (482, 8500), (483, 4934), (484, 1368), (485, 684),
    (486, 4772), (487, 1206), (488, 1044), (489, 360), (490, 6592), (491, 3368),
    (492, 144), (493, 72), (494, 3350), (495, 126), (496, 108), (497, 18),
    (501, 3609), (502, 3397), (503, 2862), (504, 1425), (505, 1407), (506, 1713),
    (508, 1699), (509, 1587)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node32_checked : check (⟨[(234, -1)], -1⟩ :: ⟨[(224, 1)], 27⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: rows) node32 = true :=
  by decide +kernel

private def node6 : Refutation 313 :=
  .split 234 0 node7 node32

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node6_checked : check (⟨[(224, 1)], 27⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: rows) node6 = true :=
  Bool.and_eq_true_iff.mpr ⟨node7_checked, node32_checked⟩

private def node33 : Refutation 313 :=
  (.combination [
    (0, 4689544), (1, 5150208), (2, 3227472), (3, 3227472), (5, 4197384), (6, 1395000),
    (7, 311376), (11, 155688), (13, 155688), (16, 622752), (17, 934128), (22, 311376),
    (23, 622752), (28, 155688), (29, 467064), (32, 6232), (33, 6232), (34, 155688),
    (36, 155688), (38, 6232), (39, 6232), (40, 155688), (41, 467064), (43, 6232),
    (44, 6232), (45, 155688), (47, 155688), (48, 6232), (50, 6232), (51, 317608),
    (53, 6232), (56, 628984), (57, 317608), (61, 311376), (62, 622752), (64, 6232),
    (65, 6232), (68, 311376), (69, 6232), (71, 6232), (72, 161920), (73, 149456),
    (77, 473296), (78, 161920), (82, 161920), (83, 149456), (88, 473296), (89, 161920),
    (92, 465000), (93, 317608), (96, 317608), (97, 465000), (100, 3786288), (101, 454640),
    (102, 454640), (106, 155688), (108, 454640), (109, 454640), (112, 909280), (114, 454640),
    (115, 454640), (116, 610328), (125, 454640), (126, 454640), (127, 454640), (131, 454640),
    (137, 454640), (138, 454640), (139, 454640), (142, 454640), (144, 454640), (145, 454640),
    (149, 909280), (153, 298952), (159, 155688), (160, 155688), (162, 610328), (163, 311376),
    (164, 298952), (165, 298952), (166, 155688), (167, 155688), (168, 909280), (170, 311376),
    (171, 298952), (174, 298952), (178, 155688), (179, 155688), (180, 909280), (182, 311376),
    (183, 298952), (184, 298952), (187, 311376), (189, 155688), (190, 155688), (191, 361176),
    (192, 548104), (193, 311376), (194, 13333112), (195, 2329128), (197, 3263256), (198, 2796192),
    (199, 30490032), (200, 4664448), (201, 3786288), (202, 718488), (203, 2796192), (204, 30490032),
    (205, 4664448), (206, 3786288), (207, 718488), (208, 33476352), (209, 5150208), (210, 5150208),
    (212, 454640), (214, 3263256), (215, 29088840), (216, 4197384), (217, 3319224), (218, 776871),
    (219, 32302440), (220, 4683144), (221, 4683144), (222, 467064), (223, 921704), (225, 32302440),
    (226, 4683144), (227, 4683144), (228, 467064), (229, 921704), (231, 32514360), (232, 6588768),
    (233, 4994520), (234, 105888), (235, 34780728), (236, 6526512), (237, 3991776), (257, 2643642),
    (260, 147840), (261, 465247), (265, 3084576), (266, 514096), (288, 934128), (290, 934128),
    (293, 47528), (296, 47528), (302, 144833), (308, 332128), (311, 168144), (312, 458768),
    (313, 921704), (314, 530400), (315, 1143576), (316, 1143576), (317, 1388768), (318, 1008752),
    (320, 1388768), (321, 543505), (328, 858368), (344, 510568), (345, 1587960), (346, 1432272),
    (347, 1432272), (348, 1587960), (352, 298952), (353, 622752), (355, 622752), (356, 934128),
    (360, 622752), (362, 934128), (365, 940360), (366, 940360), (368, 622752), (369, 940360),
    (370, 940360), (371, 163984), (372, 622752), (373, 622752), (376, 622752), (378, 940360),
    (380, 628984), (381, 622752), (382, 940360), (383, 163984), (384, 628984), (386, 940360),
    (387, 628984), (388, 622752), (389, 163984), (390, 940360), (391, 628984), (393, 770144),
    (394, 770144), (395, 458768), (396, 311376), (397, 311376), (402, 454640), (407, 454640),
    (412, 454640), (413, 454640), (415, 597904), (421, 298952), (422, 143264), (424, 298952),
    (425, 143264), (430, 10834224), (431, 7766424), (432, 4698624), (433, 2349312), (434, 6935792),
    (435, 3867992), (436, 3037360), (439, 10834224), (440, 7766424), (441, 4698624), (442, 2349312),
    (443, 6935792), (444, 3867992), (445, 3037360), (447, 15450624), (448, 11158784), (449, 6866944),
    (450, 5150208), (451, 10300416), (452, 6008576), (453, 5150208), (456, 8615670), (457, 6073317),
    (458, 3530964), (459, 1765482), (460, 5339990), (461, 2797637), (462, 2064310), (464, 15930192),
    (465, 11714112), (466, 7498032), (467, 3749016), (468, 11714112), (469, 7498032), (470, 7498032),
    (471, 3749016), (473, 15930192), (474, 11714112), (475, 7498032), (476, 3749016), (477, 11714112),
    (478, 7498032), (479, 7498032), (480, 3749016), (481, 19342752), (482, 14454120), (483, 9565488),
    (484, 4782744), (485, 12859872), (486, 7971240), (487, 6376992), (489, 15967104), (490, 11975328),
    (491, 7983552), (492, 3991776), (493, 10362296), (494, 6370520), (495, 4757488), (496, 1917792),
    (500, 5629696), (501, 4695568), (502, 4695568), (503, 93240), (504, 523032), (505, 2354016),
    (507, 2354016), (508, 1419888)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node33_checked : check (⟨[(224, -1)], -28⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: rows) node33 = true :=
  by decide +kernel

private def node5 : Refutation 313 :=
  .split 224 27 node6 node33

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node5_checked : check (⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: rows) node5 = true :=
  Bool.and_eq_true_iff.mpr ⟨node6_checked, node33_checked⟩

private def node34 : Refutation 313 :=
  (.combination [
    (0, 171), (4, 24), (5, 12), (15, 2), (16, 2), (17, 2),
    (27, 2), (28, 2), (30, 2), (32, 2), (39, 2), (40, 2),
    (41, 2), (43, 2), (51, 2), (60, 2), (61, 2), (62, 2),
    (63, 2), (64, 2), (99, 24), (100, 12), (193, 108), (194, 18),
    (196, 4), (197, 18), (198, 252), (199, 24), (200, 24), (201, 12),
    (202, 18), (203, 252), (204, 24), (205, 24), (206, 12), (207, 252),
    (208, 24), (209, 24), (210, 12), (211, 12), (213, 18), (214, 42),
    (215, 4), (216, 4), (217, 2), (218, 252), (219, 24), (220, 24),
    (221, 12), (222, 6), (224, 252), (225, 24), (226, 24), (227, 12),
    (228, 8), (230, 252), (231, 24), (232, 24), (233, 12), (234, 252),
    (235, 24), (236, 24), (237, 12), (263, 72), (265, 12), (274, 6),
    (275, 4), (297, 1), (299, 3), (316, 4), (318, 2), (319, 4),
    (320, 2), (321, 2), (343, 6), (344, 2), (345, 6), (346, 6),
    (347, 6), (352, 2), (354, 2), (359, 2), (364, 2), (365, 2),
    (367, 2), (372, 2), (377, 2), (379, 2), (385, 2), (386, 2),
    (394, 2), (429, 24), (430, 12), (433, 12), (438, 24), (439, 12),
    (442, 12), (446, 24), (447, 12), (450, 12), (455, 4), (456, 2),
    (459, 2), (463, 24), (464, 12), (467, 12), (472, 24), (473, 12),
    (476, 12), (480, 24), (481, 12), (484, 12), (488, 24), (489, 12),
    (492, 12), (498, 3), (499, 12), (500, 6), (501, 8), (502, 6),
    (504, 6), (506, 6), (507, 6)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node34_checked : check (⟨[(255, -1)], -1⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: rows) node34 = true :=
  by decide +kernel

private def node4 : Refutation 313 :=
  .split 255 0 node5 node34

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node4_checked : check (⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: rows) node4 = true :=
  Bool.and_eq_true_iff.mpr ⟨node5_checked, node34_checked⟩

private def node35 : Refutation 313 :=
  (.combination [
    (0, 436935999), (1, 1912224), (2, 3520826), (3, 39185895), (4, 22831593), (5, 538404),
    (9, 1648909), (11, 269202), (13, 1648909), (14, 2994919), (15, 3533323), (20, 2456515),
    (21, 2994919), (22, 520297), (24, 281269), (26, 807606), (27, 1346010), (29, 520297),
    (32, 251095), (34, 287309), (36, 2777521), (38, 2187313), (39, 2725717), (43, 1648909),
    (45, 2187313), (50, 538404), (52, 3297818), (54, 3836222), (55, 3297818), (59, 807606),
    (60, 1346010), (61, 281269), (64, 12067), (66, 526337), (68, 239028), (69, 2777521),
    (70, 1379707), (72, 841303), (75, 1811109), (76, 1272705), (81, 538404), (83, 3297818),
    (86, 3836222), (87, 3297818), (90, 1272705), (91, 1648909), (94, 1648909), (95, 1272705),
    (98, 43763628), (99, 19013478), (100, 366972), (106, 366972), (107, 366972), (110, 733944),
    (112, 366972), (113, 366972), (114, 366972), (123, 366972), (124, 366972), (125, 366972),
    (129, 366972), (135, 366972), (136, 366972), (137, 366972), (140, 366972), (142, 366972),
    (143, 366972), (147, 733944), (151, 366972), (160, 366972), (162, 366972), (163, 366972),
    (166, 733944), (169, 366972), (172, 366972), (178, 733944), (181, 366972), (182, 366972),
    (189, 733944), (192, 188698290), (193, 30201138), (195, 31816350), (196, 18591381), (197, 438483630),
    (198, 39939180), (199, 43763628), (200, 19013478), (201, 31008744), (202, 435615294), (203, 45675852),
    (204, 43763628), (205, 19013478), (206, 442684467), (207, 39185895), (208, 44864544), (209, 18646506),
    (210, 19013478), (212, 16976169), (213, 230243040), (214, 19674216), (215, 23976720), (216, 9120024),
    (217, 264702264), (218, 26768532), (219, 28308060), (220, 10368264), (221, 841782), (223, 442684467),
    (224, 39185895), (225, 44864544), (226, 18646506), (227, 19013478), (229, 431242068), (230, 45706290),
    (231, 44864544), (232, 17912562), (233, 438228384), (234, 44619222), (235, 44497572), (236, 19013478),
    (257, 136413702), (259, 22735617), (261, 136413702), (264, 22735617), (276, 8278242), (281, 9893454),
    (286, 1615212), (288, 1615212), (293, 1892209), (295, 5190027), (306, 900760), (308, 13848),
    (310, 162200), (312, 2014533), (315, 634826), (316, 3091328), (317, 2852300), (318, 2014533),
    (322, 2868336), (326, 3785766), (327, 2868336), (329, 1026352), (331, 3785766), (342, 10086744),
    (343, 12068928), (344, 7122201), (345, 11261322), (346, 7122201), (350, 366972), (351, 1076808),
    (352, 2759414), (353, 1597105), (354, 4894923), (356, 627299), (358, 4374626), (360, 4913030),
    (363, 4374626), (364, 1615212), (366, 4374626), (367, 7672444), (368, 4392733), (369, 4212426),
    (370, 4374626), (371, 1358077), (372, 388271), (374, 4655895), (375, 107002), (376, 4374626),
    (378, 4374626), (379, 969806), (380, 3986355), (381, 807606), (382, 3747327), (384, 1615212),
    (385, 4374626), (386, 4374626), (387, 4212426), (388, 4631761), (389, 7672444), (391, 3460018),
    (392, 700604), (393, 3460018), (395, 645406), (400, 366972), (405, 366972), (410, 366972),
    (411, 366972), (413, 733944), (419, 366972), (420, 366972), (422, 366972), (423, 366972),
    (428, 43763628), (429, 21881814), (431, 5736672), (432, 22837926), (433, 956112), (434, 1912224),
    (437, 60973644), (438, 36223494), (439, 11473344), (440, 5736672), (441, 34311270), (442, 9561120),
    (443, 7648896), (445, 44864544), (446, 22432272), (448, 7571532), (449, 24325155), (450, 1892883),
    (451, 3785766), (452, 1892883), (454, 23976720), (455, 11988360), (457, 5736672), (458, 13422528),
    (459, 1434168), (460, 2868336), (461, 1434168), (462, 44864544), (463, 27951100), (464, 11037656),
    (465, 7571532), (466, 28464276), (467, 11550832), (468, 12064008), (469, 6032004), (471, 44864544),
    (472, 22432272), (474, 7571532), (475, 24325155), (476, 1892883), (477, 3785766), (478, 1892883),
    (479, 71982804), (480, 45030822), (481, 18078840), (482, 9039420), (483, 44189076), (484, 17237094),
    (485, 16395348), (486, 6514182), (487, 63909420), (488, 38425326), (489, 12941232), (490, 6470616),
    (491, 38303676), (492, 12819582), (493, 12697932), (494, 6105666), (496, 4133397), (498, 31681083),
    (499, 7434048), (500, 31681083), (501, 12461574), (502, 11947278), (503, 9716679), (505, 13855800),
    (506, 8101467)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node35_checked : check (⟨[(245, -1)], -1⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: rows) node35 = true :=
  by decide +kernel

private def node3 : Refutation 313 :=
  .split 245 0 node4 node35

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node3_checked : check (⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: rows) node3 = true :=
  Bool.and_eq_true_iff.mpr ⟨node4_checked, node35_checked⟩

private def node36 : Refutation 313 :=
  (.combination [
    (0, 75574825), (1, 599850), (2, 6859389), (3, 3971739), (4, 98604), (8, 49302),
    (10, 284067), (12, 284067), (13, 530577), (14, 629181), (19, 431973), (20, 530577),
    (22, 66951), (23, 66951), (25, 382671), (26, 481275), (31, 284067), (33, 382671),
    (37, 147906), (38, 246510), (39, 66951), (42, 17649), (44, 80955), (45, 501183),
    (49, 98604), (51, 568134), (53, 666738), (54, 568134), (58, 147906), (59, 246510),
    (60, 66951), (63, 17649), (65, 80955), (66, 501183), (70, 98604), (72, 568134),
    (74, 666738), (75, 568134), (79, 234765), (81, 136161), (85, 310299), (86, 211695),
    (89, 211695), (90, 284067), (93, 284067), (94, 211695), (97, 7629420), (98, 3336654),
    (99, 70596), (105, 70596), (106, 70596), (109, 141192), (111, 70596), (112, 70596),
    (113, 70596), (122, 70596), (123, 70596), (124, 70596), (128, 70596), (134, 70596),
    (135, 70596), (136, 70596), (139, 70596), (141, 70596), (142, 70596), (146, 141192),
    (150, 70596), (159, 70596), (161, 70596), (162, 70596), (165, 141192), (168, 70596),
    (171, 70596), (177, 141192), (180, 70596), (181, 70596), (188, 141192), (191, 32968818),
    (192, 5267658), (194, 5563470), (195, 5415564), (196, 76125110), (197, 7948124), (198, 7629420),
    (199, 3336654), (200, 3302679), (201, 46943100), (202, 4095156), (203, 4812240), (204, 1928064),
    (205, 77423589), (206, 6859389), (207, 7841208), (208, 3266058), (209, 3336654), (211, 3006867),
    (212, 40731048), (213, 3503532), (214, 4220616), (215, 1632252), (216, 77423589), (217, 6859389),
    (218, 7841208), (219, 3266058), (220, 3336654), (222, 76719294), (223, 7563684), (224, 7841208),
    (225, 3266058), (226, 223662), (228, 75329244), (229, 7999410), (230, 7841208), (231, 3124866),
    (232, 76673232), (233, 7790286), (234, 7770612), (235, 3336654), (251, 23674914), (253, 3945819),
    (259, 23674914), (263, 3945819), (277, 1408590), (281, 1704402), (285, 295812), (287, 295812),
    (289, 323415), (291, 891549), (305, 168312), (307, 2664), (309, 26232), (311, 346947),
    (314, 346947), (317, 112182), (318, 533796), (319, 533796), (323, 478056), (325, 654546),
    (326, 478056), (328, 654546), (330, 185016), (341, 1719216), (342, 2085624), (343, 1937718),
    (344, 1233423), (345, 1233423), (349, 70596), (350, 197208), (352, 765342), (353, 863946),
    (356, 469530), (357, 264159), (359, 832293), (360, 90021), (362, 295812), (363, 765342),
    (365, 765342), (366, 796995), (367, 1333476), (368, 739110), (369, 765342), (370, 264159),
    (372, 90021), (373, 832293), (375, 295812), (377, 765342), (378, 765342), (379, 796995),
    (380, 739110), (381, 1333476), (382, 23070), (383, 765342), (384, 765342), (385, 174138),
    (386, 147906), (387, 675321), (388, 675321), (390, 124836), (391, 594366), (392, 594366),
    (393, 121674), (399, 70596), (404, 70596), (409, 70596), (410, 70596), (412, 141192),
    (418, 70596), (419, 70596), (421, 70596), (422, 70596), (427, 10497756), (428, 6204990),
    (429, 1912224), (430, 956112), (431, 5886286), (432, 1593520), (433, 1274816), (436, 4812240),
    (437, 2406120), (439, 956112), (440, 2645148), (441, 239028), (442, 478056), (443, 239028),
    (444, 7841208), (445, 3920604), (447, 1309092), (448, 4247877), (449, 327273), (450, 654546),
    (451, 327273), (453, 4220616), (454, 2110308), (456, 956112), (457, 2349336), (458, 239028),
    (459, 478056), (460, 239028), (461, 7841208), (462, 3920604), (464, 1309092), (465, 4247877),
    (466, 327273), (467, 654546), (468, 327273), (470, 10658388), (471, 6268254), (472, 1878120),
    (473, 1309092), (474, 6360762), (475, 1970628), (476, 2063136), (477, 1031568), (478, 12615636),
    (479, 7899294), (480, 3182952), (481, 1591476), (482, 7741092), (483, 3024750), (484, 2866548),
    (485, 1116870), (486, 11062524), (487, 6628566), (488, 2194608), (489, 1097304), (490, 6608892),
    (491, 2174934), (492, 2155260), (493, 1038282), (494, 733711), (497, 5522949), (498, 5522949),
    (499, 1340640), (500, 2149974), (501, 2065950), (502, 2425644), (504, 1721349), (505, 1425537)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node36_checked : check (⟨[(235, -1)], -1⟩ :: ⟨[(224, 1)], 28⟩ :: rows) node36 = true :=
  by decide +kernel

private def node2 : Refutation 313 :=
  .split 235 0 node3 node36

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node2_checked : check (⟨[(224, 1)], 28⟩ :: rows) node2 = true :=
  Bool.and_eq_true_iff.mpr ⟨node3_checked, node36_checked⟩

private def node37 : Refutation 313 :=
  (.combination [
    (0, 946100), (1, 1697012), (2, 1163306), (3, 70290), (7, 23430), (9, 23430),
    (11, 23430), (12, 124096), (13, 194386), (18, 53806), (19, 124096), (24, 30376),
    (25, 100666), (28, 6946), (29, 6946), (30, 39914), (32, 30376), (34, 6946),
    (35, 6946), (36, 30376), (37, 100666), (39, 6946), (40, 6946), (41, 39914),
    (43, 30376), (44, 6946), (46, 6946), (47, 70290), (52, 140580), (53, 70290),
    (56, 16990), (57, 30376), (58, 100666), (60, 6946), (61, 6946), (62, 39914),
    (64, 30376), (65, 6946), (67, 6946), (68, 70290), (73, 140580), (74, 70290),
    (76, 16990), (78, 70290), (84, 140580), (85, 70290), (87, 16990), (88, 181000),
    (89, 93720), (92, 93720), (93, 181000), (96, 1816754), (97, 792475), (98, 88327),
    (104, 88327), (105, 88327), (108, 176654), (110, 88327), (111, 88327), (112, 88327),
    (121, 88327), (122, 30376), (123, 30376), (127, 88327), (133, 88327), (134, 30376),
    (135, 30376), (138, 88327), (140, 30376), (141, 30376), (143, 57951), (144, 57951),
    (145, 176654), (146, 57951), (147, 57951), (149, 30376), (151, 57951), (158, 88327),
    (160, 30376), (161, 30376), (162, 57951), (163, 57951), (164, 176654), (165, 57951),
    (166, 57951), (167, 30376), (170, 30376), (174, 57951), (175, 57951), (176, 176654),
    (177, 57951), (178, 57951), (179, 30376), (180, 30376), (185, 57951), (186, 57951),
    (187, 29835), (188, 146819), (190, 7916014), (191, 1324724), (193, 1535594), (194, 1465304),
    (195, 19075917), (196, 1816754), (197, 1816754), (198, 908377), (199, 1465304), (200, 19075917),
    (201, 1816754), (202, 1816754), (203, 908377), (204, 19349301), (205, 1907882), (206, 1907882),
    (207, 878001), (208, 966328), (210, 1465304), (211, 19075917), (212, 1816754), (213, 1816754),
    (214, 908377), (215, 19349301), (216, 1907882), (217, 1907882), (218, 878001), (219, 966328),
    (221, 19349301), (222, 1907882), (223, 1907882), (224, 878001), (225, 966328), (227, 20393966),
    (228, 2240012), (229, 2104092), (230, 848166), (231, 19511514), (232, 2450882), (233, 1672736),
    (234, 620306), (256, 563742), (257, 93957), (284, 140580), (286, 140580), (287, 140580),
    (307, 16990), (308, 157570), (309, 346022), (310, 299197), (311, 346057), (312, 31319),
    (313, 299197), (314, 62638), (315, 314738), (316, 299197), (317, 283419), (336, 196210),
    (340, 267268), (341, 566465), (342, 496175), (343, 496175), (344, 496175), (348, 30376),
    (349, 140580), (350, 46860), (351, 140580), (352, 187440), (355, 46860), (356, 140580),
    (358, 187440), (361, 194386), (362, 194386), (364, 140580), (365, 194386), (366, 194386),
    (368, 46860), (369, 140580), (372, 187440), (374, 194386), (376, 194386), (377, 140580),
    (378, 194386), (380, 194386), (382, 194386), (383, 194386), (384, 140580), (386, 194386),
    (387, 194386), (389, 204430), (390, 204430), (391, 204430), (392, 46860), (393, 46860),
    (394, 46860), (398, 88327), (400, 57951), (401, 57951), (403, 88327), (405, 57951),
    (406, 57951), (408, 30376), (409, 30376), (411, 118703), (413, 57951), (414, 57951),
    (417, 30376), (418, 30376), (420, 30376), (421, 30376), (426, 1816754), (427, 908377),
    (430, 908377), (435, 1816754), (436, 908377), (439, 908377), (443, 2363522), (444, 1333641),
    (445, 303760), (446, 151880), (447, 1333641), (448, 303760), (449, 303760), (450, 151880),
    (452, 1816754), (453, 908377), (456, 908377), (460, 2363522), (461, 1333641), (462, 303760),
    (463, 151880), (464, 1333641), (465, 303760), (466, 303760), (467, 151880), (469, 2363522),
    (470, 1333641), (471, 303760), (472, 151880), (473, 1333641), (474, 303760), (475, 303760),
    (476, 151880), (477, 3327372), (478, 2071446), (479, 815520), (480, 407760), (481, 1935526),
    (482, 679600), (483, 543680), (485, 2969108), (486, 1916678), (487, 864248), (488, 432124),
    (489, 1484554), (490, 432124), (492, 173818), (496, 1169414), (497, 1169414), (498, 1169414),
    (499, 227049), (500, 281160), (501, 500529), (503, 500529), (504, 500529)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node37_checked : check (⟨[(224, -1)], -29⟩ :: rows) node37 = true :=
  by decide +kernel

private def certificate : Refutation 313 :=
  .split 224 28 node2 node37

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem checked : check (rows) certificate = true :=
  Bool.and_eq_true_iff.mpr ⟨node2_checked, node37_checked⟩

private theorem no_profile (x : Fin 313 → ℤ) (h : ∀ r ∈ rows, lhs x r ≤ r.rhs) : False :=
  false_of_checked x rows certificate checked h

open D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
open Q9DisconnectedRowCatalogue

def layout : Bool → Finset Q9MonochromaticProfiles.Mask
  | false => {0, 1, 2, 4, 8}
  | true => {7, 11, 13}

private def exposures : List (Bool × Q9MonochromaticProfiles.Mask) := [(false, 1), (false, 2), (false, 4), (false, 8), (true, 11), (true, 13), (true, 7)]

private def columns : Vector Q9ProfileRows.Variable 313 :=
  ⟨profileColumns layout exposures, by decide +kernel⟩

private def specs : List Spec := [
  .chosenSum false true,
  .oppositeSum false true,
  .freeSum false true,
  .edgeSum false 0 true,
  .edgeSum false 0 false,
  .edgeSum false 1 true,
  .edgeSum false 1 false,
  .edgeSum false 2 true,
  .edgeSum false 2 false,
  .edgeSum false 3 true,
  .edgeSum false 3 false,
  .chosenDegree false 0 false,
  .oppositeDegree false 0 true,
  .edgeTarget false 0 0,
  .edgeTarget false 0 1,
  .edgeTarget false 0 2,
  .edgeTarget false 0 3,
  .chosenDegree false 1 false,
  .oppositeDegree false 1 true,
  .edgeTarget false 1 1,
  .edgeTarget false 1 2,
  .edgeTarget false 1 3,
  .chosenDegree false 2 true,
  .chosenDegree false 2 false,
  .oppositeDegree false 2 true,
  .oppositeDegree false 2 false,
  .edgeTarget false 2 0,
  .edgeTarget false 2 2,
  .edgeTarget false 2 3,
  .chosenDegree false 3 true,
  .chosenDegree false 3 false,
  .oppositeDegree false 3 true,
  .oppositeDegree false 3 false,
  .edgeTarget false 3 2,
  .edgeTarget false 3 3,
  .chosenDegree false 4 false,
  .oppositeDegree false 4 true,
  .edgeTarget false 4 0,
  .edgeTarget false 4 1,
  .edgeTarget false 4 3,
  .chosenDegree false 5 true,
  .chosenDegree false 5 false,
  .oppositeDegree false 5 true,
  .edgeTarget false 5 1,
  .edgeSource false 5 3,
  .edgeTarget false 5 3,
  .chosenDegree false 6 true,
  .oppositeDegree false 6 true,
  .oppositeDegree false 6 false,
  .edgeTarget false 6 0,
  .edgeSource false 6 3,
  .chosenDegree false 7 true,
  .oppositeDegree false 7 false,
  .edgeSource false 7 0,
  .edgeSource false 7 2,
  .edgeSource false 7 3,
  .chosenDegree false 8 false,
  .oppositeDegree false 8 true,
  .edgeTarget false 8 0,
  .edgeTarget false 8 1,
  .edgeTarget false 8 2,
  .chosenDegree false 9 true,
  .chosenDegree false 9 false,
  .oppositeDegree false 9 true,
  .edgeTarget false 9 1,
  .edgeSource false 9 2,
  .edgeTarget false 9 2,
  .chosenDegree false 10 true,
  .oppositeDegree false 10 true,
  .oppositeDegree false 10 false,
  .edgeTarget false 10 0,
  .edgeSource false 10 2,
  .chosenDegree false 11 true,
  .oppositeDegree false 11 false,
  .edgeSource false 11 0,
  .edgeSource false 11 2,
  .edgeSource false 11 3,
  .chosenDegree false 12 true,
  .oppositeDegree false 12 true,
  .oppositeDegree false 12 false,
  .edgeTarget false 12 0,
  .edgeSource false 12 1,
  .edgeTarget false 12 1,
  .chosenDegree false 13 true,
  .oppositeDegree false 13 false,
  .edgeSource false 13 0,
  .edgeSource false 13 1,
  .chosenDegree false 14 true,
  .oppositeDegree false 14 false,
  .edgeSource false 14 0,
  .edgeTarget false 14 0,
  .chosenDegree false 15 true,
  .oppositeDegree false 15 false,
  .edgeSource false 15 0,
  .edgeTarget false 15 3,
  .chosenSum true true,
  .oppositeSum true true,
  .edgeSum true 0 true,
  .edgeSum true 0 false,
  .edgeSum true 1 true,
  .edgeSum true 2 true,
  .edgeSum true 3 true,
  .chosenDegree true 0 true,
  .chosenDegree true 0 false,
  .oppositeDegree true 0 true,
  .oppositeDegree true 0 false,
  .edgeSource true 0 0,
  .edgeTarget true 0 0,
  .edgeSource true 0 1,
  .edgeTarget true 0 1,
  .edgeTarget true 0 2,
  .edgeTarget true 0 3,
  .chosenDegree true 1 false,
  .oppositeDegree true 1 true,
  .edgeTarget true 1 0,
  .edgeSource true 1 1,
  .edgeSource true 1 2,
  .edgeSource true 1 3,
  .chosenDegree true 2 true,
  .oppositeDegree true 2 false,
  .edgeSource true 2 0,
  .edgeSource true 2 2,
  .edgeSource true 2 3,
  .chosenDegree true 3 false,
  .oppositeDegree true 3 true,
  .oppositeDegree true 3 false,
  .edgeTarget true 3 0,
  .edgeTarget true 3 1,
  .chosenDegree true 4 true,
  .chosenDegree true 4 false,
  .oppositeDegree true 4 true,
  .oppositeDegree true 4 false,
  .edgeSource true 4 0,
  .edgeSource true 4 1,
  .edgeSource true 4 3,
  .chosenDegree true 5 false,
  .oppositeDegree true 5 true,
  .edgeTarget true 5 0,
  .edgeTarget true 5 2,
  .chosenDegree true 6 true,
  .oppositeDegree true 6 false,
  .edgeTarget true 6 2,
  .chosenDegree true 7 false,
  .oppositeDegree true 7 true,
  .edgeTarget true 7 0,
  .edgeTarget true 7 1,
  .edgeTarget true 7 2,
  .edgeTarget true 7 3,
  .chosenDegree true 8 true,
  .oppositeDegree true 8 false,
  .edgeSource true 8 0,
  .edgeSource true 8 1,
  .edgeSource true 8 2,
  .chosenDegree true 9 true,
  .chosenDegree true 9 false,
  .oppositeDegree true 9 true,
  .oppositeDegree true 9 false,
  .edgeTarget true 9 0,
  .edgeTarget true 9 3,
  .chosenDegree true 10 true,
  .oppositeDegree true 10 false,
  .chosenDegree true 11 false,
  .oppositeDegree true 11 true,
  .edgeTarget true 11 0,
  .edgeTarget true 11 1,
  .edgeTarget true 11 3,
  .chosenDegree true 12 true,
  .chosenDegree true 12 false,
  .oppositeDegree true 12 true,
  .oppositeDegree true 12 false,
  .edgeSource true 12 0,
  .edgeSource true 12 1,
  .edgeTarget true 12 2,
  .chosenDegree true 13 false,
  .oppositeDegree true 13 true,
  .edgeTarget true 13 0,
  .edgeTarget true 13 2,
  .edgeTarget true 13 3,
  .chosenDegree true 14 true,
  .oppositeDegree true 14 false,
  .edgeSource true 14 2,
  .edgeTarget true 14 2,
  .edgeSource true 14 3,
  .chosenDegree true 15 true,
  .chosenDegree true 15 false,
  .oppositeDegree true 15 true,
  .edgeSource true 15 0,
  .edgeTarget true 15 0,
  .edgeSource true 15 3,
  .directionSum true,
  .totalCap 0,
  .interiorJoint false 0,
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
  .exposedJoint true 7,
  .totalCap 8,
  .mixedOneHot 9 false,
  .mixedChosen false 9 false,
  .mixedChosen true 9 false,
  .mixedOpposite 9,
  .mixedOneHot 10 false,
  .mixedChosen false 10 false,
  .mixedChosen true 10 false,
  .mixedOpposite 10,
  .totalCap 11,
  .exposedJoint true 11,
  .mixedOneHot 12 false,
  .mixedChosen false 12 false,
  .mixedChosen true 12 false,
  .mixedOpposite 12,
  .totalCap 13,
  .exposedJoint true 13,
  .mixedOneHot 14 false,
  .mixedChosen false 14 false,
  .mixedChosen true 14 false,
  .mixedOpposite 14,
  .mixedOneHot 15 false,
  .mixedChosen false 15 false,
  .mixedChosen true 15 false,
  .mixedOpposite 15,
  .exposureLink false 1 1,
  .exposureCap false 1,
  .exposureLink false 2 3,
  .exposureLink false 2 0,
  .exposureLink false 2 2,
  .exposureCap false 2,
  .exposureLink false 4 3,
  .exposureLink false 4 0,
  .exposureLink false 4 1,
  .exposureCap false 4,
  .exposureLink false 8 1,
  .exposureLink false 8 2,
  .exposureCap false 8,
  .exposureLink true 11 1,
  .exposureLink true 11 0,
  .exposureLink true 11 3,
  .exposureLink true 11 2,
  .exposureCap true 11,
  .exposureLink true 13 2,
  .exposureLink true 13 0,
  .exposureLink true 13 3,
  .exposureLink true 13 1,
  .exposureCap true 13,
  .exposureLink true 7 2,
  .exposureLink true 7 1,
  .exposureLink true 7 0,
  .exposureLink true 7 3,
  .exposureCap true 7,
  .midpointBank 1 7 3 1 2,
  .midpointBank 1 7 5 2 1,
  .midpointBank 1 13 9 3 2,
  .midpointBank 2 7 3 0 2,
  .midpointBank 2 11 3 0 3,
  .midpointBank 4 7 5 0 1,
  .midpointBank 4 13 5 0 3,
  .midpointBank 8 11 9 0 1,
  .midpointJoint 1 11 9 3 1,
  .midpointJoint 1 13 9 3 2,
  .midpointJoint 1 7 5 2 1,
  .midpointJoint 2 11 10 3 0,
  .midpointJoint 2 7 3 0 2,
  .midpointJoint 4 13 5 0 3,
  .midpointJoint 4 7 5 0 1,
  .midpointJoint 4 7 6 1 0,
  .midpointJoint 8 11 9 0 1,
  .midpointJoint 8 13 9 0 2,
  .edgeOverlap false 1 0,
  .crossOpposite false 1 1,
  .crossOpposite false 2 0,
  .edgeOverlap false 2 1,
  .crossOpposite false 4 1,
  .edgeOverlap false 4 2,
  .edgeOverlap false 8 3,
  .mixedFree false 3,
  .receiver false 3,
  .mixedFiveOpposite false 3,
  .mixedFree false 5,
  .receiver false 5,
  .mixedFiveOpposite false 5,
  .mixedFree false 6,
  .receiver false 6,
  .mixedFiveOpposite false 6,
  .mixedFree false 9,
  .receiver false 9,
  .mixedFiveOpposite false 9,
  .mixedFree false 10,
  .receiver false 10,
  .mixedFiveOpposite false 10,
  .mixedFiveOpposite false 12,
  .mixedFree false 14,
  .receiver false 14,
  .mixedFiveFree false 14,
  .mixedFiveOpposite false 14,
  .mixedFree false 15,
  .receiver false 15,
  .crossOpposite true 7 0,
  .crossOpposite true 7 1,
  .crossOpposite true 7 2,
  .crossOpposite true 11 0,
  .crossOpposite true 11 1,
  .crossOpposite true 11 3,
  .crossOpposite true 13 0,
  .crossOpposite true 13 2,
  .crossOpposite true 13 3,
  .mixedFree true 3,
  .receiver true 3,
  .mixedFiveOpposite true 3,
  .receiver true 5,
  .mixedFree true 6,
  .receiver true 6,
  .receiver true 9,
  .mixedFree true 10,
  .receiver true 10,
  .mixedFree true 12,
  .receiver true 12,
  .mixedFiveOpposite true 14,
  .mixedFiveOpposite true 15,
  .exposedForeign true 11 0,
  .exposedForeign true 13 0,
  .exposedForeign true 7 0,
  .nonneg (.chosen true 0),
  .chosenLowerMixed true 14,
  .nonneg (.opposite false 7),
  .nonneg (.opposite false 11),
  .nonneg (.opposite false 13),
  .nonneg (.opposite true 0),
  .nonneg (.opposite true 1),
  .nonneg (.opposite true 2),
  .nonneg (.opposite true 4),
  .nonneg (.opposite true 8),
  .nonneg (.free false 7),
  .nonneg (.free false 11),
  .nonneg (.free false 13),
  .nonneg (.free true 8),
  .nonneg (.edge false 1 0),
  .nonneg (.edge false 2 1),
  .nonneg (.edge false 3 0),
  .nonneg (.edge false 3 1),
  .nonneg (.edge false 3 2),
  .nonneg (.edge false 3 3),
  .nonneg (.edge false 4 2),
  .nonneg (.edge false 5 0),
  .nonneg (.edge false 5 1),
  .nonneg (.edge false 5 2),
  .nonneg (.edge false 5 3),
  .nonneg (.edge false 6 0),
  .nonneg (.edge false 6 1),
  .nonneg (.edge false 6 2),
  .nonneg (.edge false 6 3),
  .nonneg (.edge false 7 0),
  .nonneg (.edge false 7 1),
  .nonneg (.edge false 7 2),
  .nonneg (.edge false 7 3),
  .nonneg (.edge false 8 3),
  .nonneg (.edge false 9 0),
  .nonneg (.edge false 9 1),
  .nonneg (.edge false 9 2),
  .nonneg (.edge false 9 3),
  .nonneg (.edge false 10 0),
  .nonneg (.edge false 10 1),
  .nonneg (.edge false 10 2),
  .nonneg (.edge false 10 3),
  .nonneg (.edge false 11 0),
  .nonneg (.edge false 11 1),
  .nonneg (.edge false 11 2),
  .nonneg (.edge false 11 3),
  .nonneg (.edge false 12 0),
  .nonneg (.edge false 12 2),
  .nonneg (.edge false 12 3),
  .nonneg (.edge false 13 0),
  .nonneg (.edge false 13 1),
  .nonneg (.edge false 13 2),
  .nonneg (.edge false 13 3),
  .nonneg (.edge false 14 0),
  .nonneg (.edge false 14 1),
  .nonneg (.edge false 14 2),
  .nonneg (.edge false 14 3),
  .nonneg (.edge false 15 1),
  .nonneg (.edge false 15 2),
  .nonneg (.edge false 15 3),
  .nonneg (.edge true 0 0),
  .nonneg (.edge true 1 0),
  .nonneg (.edge true 2 0),
  .nonneg (.edge true 2 1),
  .nonneg (.edge true 3 0),
  .nonneg (.edge true 3 2),
  .nonneg (.edge true 3 3),
  .nonneg (.edge true 4 0),
  .nonneg (.edge true 4 2),
  .nonneg (.edge true 5 0),
  .nonneg (.edge true 5 1),
  .nonneg (.edge true 5 3),
  .nonneg (.edge true 6 0),
  .nonneg (.edge true 6 1),
  .nonneg (.edge true 6 2),
  .nonneg (.edge true 8 0),
  .nonneg (.edge true 8 3),
  .nonneg (.edge true 9 0),
  .nonneg (.edge true 9 1),
  .nonneg (.edge true 9 2),
  .nonneg (.edge true 9 3),
  .nonneg (.edge true 10 0),
  .nonneg (.edge true 10 1),
  .nonneg (.edge true 10 3),
  .nonneg (.edge true 12 0),
  .nonneg (.edge true 12 2),
  .nonneg (.edge true 12 3),
  .nonneg (.edge true 14 0),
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
  .nonneg (.mix 3 4 1),
  .nonneg (.mix 3 5 1),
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
  .nonneg (.mix 6 5 1),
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
  .chosenUpperMixed false 3,
  .chosenUpperMixed false 5,
  .chosenUpperMixed false 6,
  .chosenZero false 7,
  .chosenZero false 11,
  .chosenZero false 13,
  .chosenZero true 0,
  .chosenZero true 1,
  .chosenZero true 2,
  .chosenUpperMixed true 3,
  .chosenZero true 4,
  .chosenZero true 8,
  .mixUpper 15 1 4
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

end Q9DisconnectedEightReplay21
