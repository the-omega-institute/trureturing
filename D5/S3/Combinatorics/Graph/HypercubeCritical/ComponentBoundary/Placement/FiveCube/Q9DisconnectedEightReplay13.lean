/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9DisconnectedEightReplay13
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact integer refutation for a disconnected eight-pure representative. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9IntegerProfileReplay
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9DisconnectedRowCatalogue

-- Generated from disconnected-exact.jsonl line 13 by generate.py.
-- Pure false masks [0, 1, 2, 3, 4, 8] and pure true masks [13, 15].
-- Row comments name the source and its explicit colour, mask and axis arguments.
-- Lean checks the annotations against the exact sparse rows and layout.

/-! Verified row and integer certificates for a transverse orbit representative. -/

set_option autoImplicit false

namespace Q9DisconnectedEightReplay13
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
  -- 7 matrix[5] upper · Q9ProfileRows.edge_sum(false, 2) [equality, left ≤ right]
  ⟨[(98, 1), (102, 1), (106, 1), (110, 1), (114, 1), (118, 1), (122, 1), (126, 1), (130, 1), (134, 1), (138, 1), (142, 1), (146, 1), (150, 1), (154, 1), (158, 1), (224, -1)], 0⟩,
  -- 8 matrix[6] lower · Q9ProfileRows.edge_sum(false, 3) [equality, right ≤ left]
  ⟨[(99, -1), (103, -1), (107, -1), (111, -1), (115, -1), (119, -1), (123, -1), (127, -1), (131, -1), (135, -1), (139, -1), (143, -1), (147, -1), (151, -1), (155, -1), (159, -1), (224, 1)], 0⟩,
  -- 9 matrix[6] upper · Q9ProfileRows.edge_sum(false, 3) [equality, left ≤ right]
  ⟨[(99, 1), (103, 1), (107, 1), (111, 1), (115, 1), (119, 1), (123, 1), (127, 1), (131, 1), (135, 1), (139, 1), (143, 1), (147, 1), (151, 1), (155, 1), (159, 1), (224, -1)], 0⟩,
  -- 10 matrix[7] upper · Q9ProfileRows.chosen_degree(false, 0) [equality, left ≤ right]
  ⟨[(0, 3), (64, -1), (96, -1), (97, -1), (98, -1), (99, -1)], 0⟩,
  -- 11 matrix[8] lower · Q9ProfileRows.opposite_degree(false, 0) [equality, right ≤ left]
  ⟨[(32, -3), (64, 1), (100, 1), (105, 1), (114, 1), (131, 1)], 0⟩,
  -- 12 matrix[10] upper · Q9ProfileRows.edge_target(false, 0, 0)
  ⟨[(33, -1), (96, 1)], 0⟩,
  -- 13 matrix[14] upper · Q9ProfileRows.edge_target(false, 0, 1)
  ⟨[(34, -1), (97, 1)], 0⟩,
  -- 14 matrix[18] upper · Q9ProfileRows.edge_target(false, 0, 2)
  ⟨[(36, -1), (98, 1)], 0⟩,
  -- 15 matrix[22] upper · Q9ProfileRows.edge_target(false, 0, 3)
  ⟨[(40, -1), (99, 1)], 0⟩,
  -- 16 matrix[25] upper · Q9ProfileRows.chosen_degree(false, 1) [equality, left ≤ right]
  ⟨[(1, 3), (65, -1), (100, -1), (101, -1), (102, -1), (103, -1)], 0⟩,
  -- 17 matrix[26] lower · Q9ProfileRows.opposite_degree(false, 1) [equality, right ≤ left]
  ⟨[(33, -3), (65, 1), (96, 1), (109, 1), (118, 1), (135, 1)], 0⟩,
  -- 18 matrix[36] upper · Q9ProfileRows.edge_target(false, 1, 2)
  ⟨[(37, -1), (102, 1)], 0⟩,
  -- 19 matrix[40] upper · Q9ProfileRows.edge_target(false, 1, 3)
  ⟨[(41, -1), (103, 1)], 0⟩,
  -- 20 matrix[43] upper · Q9ProfileRows.chosen_degree(false, 2) [equality, left ≤ right]
  ⟨[(2, 3), (66, -1), (104, -1), (105, -1), (106, -1), (107, -1)], 0⟩,
  -- 21 matrix[44] lower · Q9ProfileRows.opposite_degree(false, 2) [equality, right ≤ left]
  ⟨[(34, -3), (66, 1), (97, 1), (108, 1), (122, 1), (139, 1)], 0⟩,
  -- 22 matrix[54] upper · Q9ProfileRows.edge_target(false, 2, 2)
  ⟨[(38, -1), (106, 1)], 0⟩,
  -- 23 matrix[58] upper · Q9ProfileRows.edge_target(false, 2, 3)
  ⟨[(42, -1), (107, 1)], 0⟩,
  -- 24 matrix[61] lower · Q9ProfileRows.chosen_degree(false, 3) [equality, right ≤ left]
  ⟨[(3, -3), (67, 1), (108, 1), (109, 1), (110, 1), (111, 1)], 0⟩,
  -- 25 matrix[61] upper · Q9ProfileRows.chosen_degree(false, 3) [equality, left ≤ right]
  ⟨[(3, 3), (67, -1), (108, -1), (109, -1), (110, -1), (111, -1)], 0⟩,
  -- 26 matrix[62] lower · Q9ProfileRows.opposite_degree(false, 3) [equality, right ≤ left]
  ⟨[(35, -3), (67, 1), (101, 1), (104, 1), (126, 1), (143, 1)], 0⟩,
  -- 27 matrix[72] upper · Q9ProfileRows.edge_target(false, 3, 2)
  ⟨[(39, -1), (110, 1)], 0⟩,
  -- 28 matrix[76] upper · Q9ProfileRows.edge_target(false, 3, 3)
  ⟨[(43, -1), (111, 1)], 0⟩,
  -- 29 matrix[79] lower · Q9ProfileRows.chosen_degree(false, 4) [equality, right ≤ left]
  ⟨[(4, -3), (68, 1), (112, 1), (113, 1), (114, 1), (115, 1)], 0⟩,
  -- 30 matrix[79] upper · Q9ProfileRows.chosen_degree(false, 4) [equality, left ≤ right]
  ⟨[(4, 3), (68, -1), (112, -1), (113, -1), (114, -1), (115, -1)], 0⟩,
  -- 31 matrix[80] lower · Q9ProfileRows.opposite_degree(false, 4) [equality, right ≤ left]
  ⟨[(36, -3), (68, 1), (98, 1), (116, 1), (121, 1), (147, 1)], 0⟩,
  -- 32 matrix[80] upper · Q9ProfileRows.opposite_degree(false, 4) [equality, left ≤ right]
  ⟨[(36, 3), (68, -1), (98, -1), (116, -1), (121, -1), (147, -1)], 0⟩,
  -- 33 matrix[82] upper · Q9ProfileRows.edge_target(false, 4, 0)
  ⟨[(37, -1), (112, 1)], 0⟩,
  -- 34 matrix[86] upper · Q9ProfileRows.edge_target(false, 4, 1)
  ⟨[(38, -1), (113, 1)], 0⟩,
  -- 35 matrix[94] upper · Q9ProfileRows.edge_target(false, 4, 3)
  ⟨[(44, -1), (115, 1)], 0⟩,
  -- 36 matrix[97] lower · Q9ProfileRows.chosen_degree(false, 5) [equality, right ≤ left]
  ⟨[(5, -3), (69, 1), (116, 1), (117, 1), (118, 1), (119, 1)], 0⟩,
  -- 37 matrix[97] upper · Q9ProfileRows.chosen_degree(false, 5) [equality, left ≤ right]
  ⟨[(5, 3), (69, -1), (116, -1), (117, -1), (118, -1), (119, -1)], 0⟩,
  -- 38 matrix[98] lower · Q9ProfileRows.opposite_degree(false, 5) [equality, right ≤ left]
  ⟨[(37, -3), (69, 1), (102, 1), (112, 1), (125, 1), (151, 1)], 0⟩,
  -- 39 matrix[98] upper · Q9ProfileRows.opposite_degree(false, 5) [equality, left ≤ right]
  ⟨[(37, 3), (69, -1), (102, -1), (112, -1), (125, -1), (151, -1)], 0⟩,
  -- 40 matrix[115] lower · Q9ProfileRows.chosen_degree(false, 6) [equality, right ≤ left]
  ⟨[(6, -3), (70, 1), (120, 1), (121, 1), (122, 1), (123, 1)], 0⟩,
  -- 41 matrix[115] upper · Q9ProfileRows.chosen_degree(false, 6) [equality, left ≤ right]
  ⟨[(6, 3), (70, -1), (120, -1), (121, -1), (122, -1), (123, -1)], 0⟩,
  -- 42 matrix[116] lower · Q9ProfileRows.opposite_degree(false, 6) [equality, right ≤ left]
  ⟨[(38, -3), (70, 1), (106, 1), (113, 1), (124, 1), (155, 1)], 0⟩,
  -- 43 matrix[116] upper · Q9ProfileRows.opposite_degree(false, 6) [equality, left ≤ right]
  ⟨[(38, 3), (70, -1), (106, -1), (113, -1), (124, -1), (155, -1)], 0⟩,
  -- 44 matrix[117] upper · Q9ProfileRows.edge_source(false, 6, 0)
  ⟨[(6, -1), (120, 1)], 0⟩,
  -- 45 matrix[129] upper · Q9ProfileRows.edge_source(false, 6, 3)
  ⟨[(6, -1), (123, 1)], 0⟩,
  -- 46 matrix[133] lower · Q9ProfileRows.chosen_degree(false, 7) [equality, right ≤ left]
  ⟨[(7, -3), (71, 1), (124, 1), (125, 1), (126, 1), (127, 1)], 0⟩,
  -- 47 matrix[133] upper · Q9ProfileRows.chosen_degree(false, 7) [equality, left ≤ right]
  ⟨[(7, 3), (71, -1), (124, -1), (125, -1), (126, -1), (127, -1)], 0⟩,
  -- 48 matrix[134] lower · Q9ProfileRows.opposite_degree(false, 7) [equality, right ≤ left]
  ⟨[(39, -3), (71, 1), (110, 1), (117, 1), (120, 1), (159, 1)], 0⟩,
  -- 49 matrix[134] upper · Q9ProfileRows.opposite_degree(false, 7) [equality, left ≤ right]
  ⟨[(39, 3), (71, -1), (110, -1), (117, -1), (120, -1), (159, -1)], 0⟩,
  -- 50 matrix[148] upper · Q9ProfileRows.edge_target(false, 7, 3)
  ⟨[(47, -1), (127, 1)], 0⟩,
  -- 51 matrix[151] lower · Q9ProfileRows.chosen_degree(false, 8) [equality, right ≤ left]
  ⟨[(8, -3), (72, 1), (128, 1), (129, 1), (130, 1), (131, 1)], 0⟩,
  -- 52 matrix[151] upper · Q9ProfileRows.chosen_degree(false, 8) [equality, left ≤ right]
  ⟨[(8, 3), (72, -1), (128, -1), (129, -1), (130, -1), (131, -1)], 0⟩,
  -- 53 matrix[152] lower · Q9ProfileRows.opposite_degree(false, 8) [equality, right ≤ left]
  ⟨[(40, -3), (72, 1), (99, 1), (132, 1), (137, 1), (146, 1)], 0⟩,
  -- 54 matrix[154] upper · Q9ProfileRows.edge_target(false, 8, 0)
  ⟨[(41, -1), (128, 1)], 0⟩,
  -- 55 matrix[158] upper · Q9ProfileRows.edge_target(false, 8, 1)
  ⟨[(42, -1), (129, 1)], 0⟩,
  -- 56 matrix[162] upper · Q9ProfileRows.edge_target(false, 8, 2)
  ⟨[(44, -1), (130, 1)], 0⟩,
  -- 57 matrix[169] lower · Q9ProfileRows.chosen_degree(false, 9) [equality, right ≤ left]
  ⟨[(9, -3), (73, 1), (132, 1), (133, 1), (134, 1), (135, 1)], 0⟩,
  -- 58 matrix[169] upper · Q9ProfileRows.chosen_degree(false, 9) [equality, left ≤ right]
  ⟨[(9, 3), (73, -1), (132, -1), (133, -1), (134, -1), (135, -1)], 0⟩,
  -- 59 matrix[170] lower · Q9ProfileRows.opposite_degree(false, 9) [equality, right ≤ left]
  ⟨[(41, -3), (73, 1), (103, 1), (128, 1), (141, 1), (150, 1)], 0⟩,
  -- 60 matrix[170] upper · Q9ProfileRows.opposite_degree(false, 9) [equality, left ≤ right]
  ⟨[(41, 3), (73, -1), (103, -1), (128, -1), (141, -1), (150, -1)], 0⟩,
  -- 61 matrix[175] upper · Q9ProfileRows.edge_source(false, 9, 1)
  ⟨[(9, -1), (133, 1)], 0⟩,
  -- 62 matrix[180] upper · Q9ProfileRows.edge_target(false, 9, 2)
  ⟨[(45, -1), (134, 1)], 0⟩,
  -- 63 matrix[187] lower · Q9ProfileRows.chosen_degree(false, 10) [equality, right ≤ left]
  ⟨[(10, -3), (74, 1), (136, 1), (137, 1), (138, 1), (139, 1)], 0⟩,
  -- 64 matrix[187] upper · Q9ProfileRows.chosen_degree(false, 10) [equality, left ≤ right]
  ⟨[(10, 3), (74, -1), (136, -1), (137, -1), (138, -1), (139, -1)], 0⟩,
  -- 65 matrix[188] lower · Q9ProfileRows.opposite_degree(false, 10) [equality, right ≤ left]
  ⟨[(42, -3), (74, 1), (107, 1), (129, 1), (140, 1), (154, 1)], 0⟩,
  -- 66 matrix[188] upper · Q9ProfileRows.opposite_degree(false, 10) [equality, left ≤ right]
  ⟨[(42, 3), (74, -1), (107, -1), (129, -1), (140, -1), (154, -1)], 0⟩,
  -- 67 matrix[189] upper · Q9ProfileRows.edge_source(false, 10, 0)
  ⟨[(10, -1), (136, 1)], 0⟩,
  -- 68 matrix[190] upper · Q9ProfileRows.edge_target(false, 10, 0)
  ⟨[(43, -1), (136, 1)], 0⟩,
  -- 69 matrix[198] upper · Q9ProfileRows.edge_target(false, 10, 2)
  ⟨[(46, -1), (138, 1)], 0⟩,
  -- 70 matrix[205] lower · Q9ProfileRows.chosen_degree(false, 11) [equality, right ≤ left]
  ⟨[(11, -3), (75, 1), (140, 1), (141, 1), (142, 1), (143, 1)], 0⟩,
  -- 71 matrix[205] upper · Q9ProfileRows.chosen_degree(false, 11) [equality, left ≤ right]
  ⟨[(11, 3), (75, -1), (140, -1), (141, -1), (142, -1), (143, -1)], 0⟩,
  -- 72 matrix[206] lower · Q9ProfileRows.opposite_degree(false, 11) [equality, right ≤ left]
  ⟨[(43, -3), (75, 1), (111, 1), (133, 1), (136, 1), (158, 1)], 0⟩,
  -- 73 matrix[206] upper · Q9ProfileRows.opposite_degree(false, 11) [equality, left ≤ right]
  ⟨[(43, 3), (75, -1), (111, -1), (133, -1), (136, -1), (158, -1)], 0⟩,
  -- 74 matrix[216] upper · Q9ProfileRows.edge_target(false, 11, 2)
  ⟨[(47, -1), (142, 1)], 0⟩,
  -- 75 matrix[223] lower · Q9ProfileRows.chosen_degree(false, 12) [equality, right ≤ left]
  ⟨[(12, -3), (76, 1), (144, 1), (145, 1), (146, 1), (147, 1)], 0⟩,
  -- 76 matrix[224] lower · Q9ProfileRows.opposite_degree(false, 12) [equality, right ≤ left]
  ⟨[(44, -3), (76, 1), (115, 1), (130, 1), (148, 1), (153, 1)], 0⟩,
  -- 77 matrix[224] upper · Q9ProfileRows.opposite_degree(false, 12) [equality, left ≤ right]
  ⟨[(44, 3), (76, -1), (115, -1), (130, -1), (148, -1), (153, -1)], 0⟩,
  -- 78 matrix[226] upper · Q9ProfileRows.edge_target(false, 12, 0)
  ⟨[(45, -1), (144, 1)], 0⟩,
  -- 79 matrix[229] upper · Q9ProfileRows.edge_source(false, 12, 1)
  ⟨[(12, -1), (145, 1)], 0⟩,
  -- 80 matrix[230] upper · Q9ProfileRows.edge_target(false, 12, 1)
  ⟨[(46, -1), (145, 1)], 0⟩,
  -- 81 matrix[241] lower · Q9ProfileRows.chosen_degree(false, 13) [equality, right ≤ left]
  ⟨[(13, -3), (77, 1), (148, 1), (149, 1), (150, 1), (151, 1)], 0⟩,
  -- 82 matrix[242] upper · Q9ProfileRows.opposite_degree(false, 13) [equality, left ≤ right]
  ⟨[(45, 3), (77, -1), (119, -1), (134, -1), (144, -1), (157, -1)], 0⟩,
  -- 83 matrix[243] upper · Q9ProfileRows.edge_source(false, 13, 0)
  ⟨[(13, -1), (148, 1)], 0⟩,
  -- 84 matrix[247] upper · Q9ProfileRows.edge_source(false, 13, 1)
  ⟨[(13, -1), (149, 1)], 0⟩,
  -- 85 matrix[251] upper · Q9ProfileRows.edge_source(false, 13, 2)
  ⟨[(13, -1), (150, 1)], 0⟩,
  -- 86 matrix[255] upper · Q9ProfileRows.edge_source(false, 13, 3)
  ⟨[(13, -1), (151, 1)], 0⟩,
  -- 87 matrix[259] lower · Q9ProfileRows.chosen_degree(false, 14) [equality, right ≤ left]
  ⟨[(14, -3), (78, 1), (152, 1), (153, 1), (154, 1), (155, 1)], 0⟩,
  -- 88 matrix[260] upper · Q9ProfileRows.opposite_degree(false, 14) [equality, left ≤ right]
  ⟨[(46, 3), (78, -1), (123, -1), (138, -1), (145, -1), (156, -1)], 0⟩,
  -- 89 matrix[262] upper · Q9ProfileRows.edge_target(false, 14, 0)
  ⟨[(47, -1), (152, 1)], 0⟩,
  -- 90 matrix[265] upper · Q9ProfileRows.edge_source(false, 14, 1)
  ⟨[(14, -1), (153, 1)], 0⟩,
  -- 91 matrix[273] upper · Q9ProfileRows.edge_source(false, 14, 3)
  ⟨[(14, -1), (155, 1)], 0⟩,
  -- 92 matrix[277] lower · Q9ProfileRows.chosen_degree(false, 15) [equality, right ≤ left]
  ⟨[(15, -3), (79, 1), (156, 1), (157, 1), (158, 1), (159, 1)], 0⟩,
  -- 93 matrix[278] lower · Q9ProfileRows.opposite_degree(false, 15) [equality, right ≤ left]
  ⟨[(47, -3), (79, 1), (127, 1), (142, 1), (149, 1), (152, 1)], 0⟩,
  -- 94 matrix[278] upper · Q9ProfileRows.opposite_degree(false, 15) [equality, left ≤ right]
  ⟨[(47, 3), (79, -1), (127, -1), (142, -1), (149, -1), (152, -1)], 0⟩,
  -- 95 matrix[279] upper · Q9ProfileRows.edge_source(false, 15, 0)
  ⟨[(15, -1), (156, 1)], 0⟩,
  -- 96 matrix[287] upper · Q9ProfileRows.edge_source(false, 15, 2)
  ⟨[(15, -1), (158, 1)], 0⟩,
  -- 97 matrix[291] upper · Q9ProfileRows.edge_source(false, 15, 3)
  ⟨[(15, -1), (159, 1)], 0⟩,
  -- 98 matrix[295] lower · Q9ProfileRows.chosen_sum(true) [equality, right ≤ left]
  ⟨[(16, -1), (17, -1), (18, -1), (19, -1), (20, -1), (21, -1), (22, -1), (23, -1), (24, -1), (25, -1), (26, -1), (27, -1), (28, -1), (29, -1), (30, -1), (31, -1), (225, 3)], 0⟩,
  -- 99 matrix[296] lower · Q9ProfileRows.opposite_sum(true) [equality, right ≤ left]
  ⟨[(48, -1), (49, -1), (50, -1), (51, -1), (52, -1), (53, -1), (54, -1), (55, -1), (56, -1), (57, -1), (58, -1), (59, -1), (60, -1), (61, -1), (62, -1), (63, -1), (225, 3)], 0⟩,
  -- 100 matrix[297] upper · Q9ProfileRows.free_sum(true) [equality, left ≤ right]
  ⟨[(80, 1), (81, 1), (82, 1), (83, 1), (84, 1), (85, 1), (86, 1), (87, 1), (88, 1), (89, 1), (90, 1), (91, 1), (92, 1), (93, 1), (94, 1), (95, 1), (225, -5)], 0⟩,
  -- 101 matrix[298] lower · Q9ProfileRows.edge_sum(true, 0) [equality, right ≤ left]
  ⟨[(160, -1), (164, -1), (168, -1), (172, -1), (176, -1), (180, -1), (184, -1), (188, -1), (192, -1), (196, -1), (200, -1), (204, -1), (208, -1), (212, -1), (216, -1), (220, -1), (225, 1)], 0⟩,
  -- 102 matrix[299] upper · Q9ProfileRows.edge_sum(true, 1) [equality, left ≤ right]
  ⟨[(161, 1), (165, 1), (169, 1), (173, 1), (177, 1), (181, 1), (185, 1), (189, 1), (193, 1), (197, 1), (201, 1), (205, 1), (209, 1), (213, 1), (217, 1), (221, 1), (225, -1)], 0⟩,
  -- 103 matrix[300] lower · Q9ProfileRows.edge_sum(true, 2) [equality, right ≤ left]
  ⟨[(162, -1), (166, -1), (170, -1), (174, -1), (178, -1), (182, -1), (186, -1), (190, -1), (194, -1), (198, -1), (202, -1), (206, -1), (210, -1), (214, -1), (218, -1), (222, -1), (225, 1)], 0⟩,
  -- 104 matrix[301] lower · Q9ProfileRows.edge_sum(true, 3) [equality, right ≤ left]
  ⟨[(163, -1), (167, -1), (171, -1), (175, -1), (179, -1), (183, -1), (187, -1), (191, -1), (195, -1), (199, -1), (203, -1), (207, -1), (211, -1), (215, -1), (219, -1), (223, -1), (225, 1)], 0⟩,
  -- 105 matrix[302] upper · Q9ProfileRows.chosen_degree(true, 0) [equality, left ≤ right]
  ⟨[(16, 3), (80, -1), (160, -1), (161, -1), (162, -1), (163, -1)], 0⟩,
  -- 106 matrix[303] lower · Q9ProfileRows.opposite_degree(true, 0) [equality, right ≤ left]
  ⟨[(48, -3), (80, 1), (164, 1), (169, 1), (178, 1), (195, 1)], 0⟩,
  -- 107 matrix[305] upper · Q9ProfileRows.edge_target(true, 0, 0)
  ⟨[(49, -1), (160, 1)], 0⟩,
  -- 108 matrix[309] upper · Q9ProfileRows.edge_target(true, 0, 1)
  ⟨[(50, -1), (161, 1)], 0⟩,
  -- 109 matrix[312] upper · Q9ProfileRows.edge_source(true, 0, 2)
  ⟨[(16, -1), (162, 1)], 0⟩,
  -- 110 matrix[313] upper · Q9ProfileRows.edge_target(true, 0, 2)
  ⟨[(52, -1), (162, 1)], 0⟩,
  -- 111 matrix[316] upper · Q9ProfileRows.edge_source(true, 0, 3)
  ⟨[(16, -1), (163, 1)], 0⟩,
  -- 112 matrix[317] upper · Q9ProfileRows.edge_target(true, 0, 3)
  ⟨[(56, -1), (163, 1)], 0⟩,
  -- 113 matrix[320] upper · Q9ProfileRows.chosen_degree(true, 1) [equality, left ≤ right]
  ⟨[(17, 3), (81, -1), (164, -1), (165, -1), (166, -1), (167, -1)], 0⟩,
  -- 114 matrix[321] lower · Q9ProfileRows.opposite_degree(true, 1) [equality, right ≤ left]
  ⟨[(49, -3), (81, 1), (160, 1), (173, 1), (182, 1), (199, 1)], 0⟩,
  -- 115 matrix[323] upper · Q9ProfileRows.edge_target(true, 1, 0)
  ⟨[(48, -1), (164, 1)], 0⟩,
  -- 116 matrix[330] upper · Q9ProfileRows.edge_source(true, 1, 2)
  ⟨[(17, -1), (166, 1)], 0⟩,
  -- 117 matrix[334] upper · Q9ProfileRows.edge_source(true, 1, 3)
  ⟨[(17, -1), (167, 1)], 0⟩,
  -- 118 matrix[338] upper · Q9ProfileRows.chosen_degree(true, 2) [equality, left ≤ right]
  ⟨[(18, 3), (82, -1), (168, -1), (169, -1), (170, -1), (171, -1)], 0⟩,
  -- 119 matrix[339] lower · Q9ProfileRows.opposite_degree(true, 2) [equality, right ≤ left]
  ⟨[(50, -3), (82, 1), (161, 1), (172, 1), (186, 1), (203, 1)], 0⟩,
  -- 120 matrix[341] upper · Q9ProfileRows.edge_target(true, 2, 0)
  ⟨[(51, -1), (168, 1)], 0⟩,
  -- 121 matrix[348] upper · Q9ProfileRows.edge_source(true, 2, 2)
  ⟨[(18, -1), (170, 1)], 0⟩,
  -- 122 matrix[352] upper · Q9ProfileRows.edge_source(true, 2, 3)
  ⟨[(18, -1), (171, 1)], 0⟩,
  -- 123 matrix[356] upper · Q9ProfileRows.chosen_degree(true, 3) [equality, left ≤ right]
  ⟨[(19, 3), (83, -1), (172, -1), (173, -1), (174, -1), (175, -1)], 0⟩,
  -- 124 matrix[357] lower · Q9ProfileRows.opposite_degree(true, 3) [equality, right ≤ left]
  ⟨[(51, -3), (83, 1), (165, 1), (168, 1), (190, 1), (207, 1)], 0⟩,
  -- 125 matrix[359] upper · Q9ProfileRows.edge_target(true, 3, 0)
  ⟨[(50, -1), (172, 1)], 0⟩,
  -- 126 matrix[366] upper · Q9ProfileRows.edge_source(true, 3, 2)
  ⟨[(19, -1), (174, 1)], 0⟩,
  -- 127 matrix[370] upper · Q9ProfileRows.edge_source(true, 3, 3)
  ⟨[(19, -1), (175, 1)], 0⟩,
  -- 128 matrix[374] lower · Q9ProfileRows.chosen_degree(true, 4) [equality, right ≤ left]
  ⟨[(20, -3), (84, 1), (176, 1), (177, 1), (178, 1), (179, 1)], 0⟩,
  -- 129 matrix[375] upper · Q9ProfileRows.opposite_degree(true, 4) [equality, left ≤ right]
  ⟨[(52, 3), (84, -1), (162, -1), (180, -1), (185, -1), (211, -1)], 0⟩,
  -- 130 matrix[376] upper · Q9ProfileRows.edge_source(true, 4, 0)
  ⟨[(20, -1), (176, 1)], 0⟩,
  -- 131 matrix[380] upper · Q9ProfileRows.edge_source(true, 4, 1)
  ⟨[(20, -1), (177, 1)], 0⟩,
  -- 132 matrix[384] upper · Q9ProfileRows.edge_source(true, 4, 2)
  ⟨[(20, -1), (178, 1)], 0⟩,
  -- 133 matrix[385] upper · Q9ProfileRows.edge_target(true, 4, 2)
  ⟨[(48, -1), (178, 1)], 0⟩,
  -- 134 matrix[388] upper · Q9ProfileRows.edge_source(true, 4, 3)
  ⟨[(20, -1), (179, 1)], 0⟩,
  -- 135 matrix[392] lower · Q9ProfileRows.chosen_degree(true, 5) [equality, right ≤ left]
  ⟨[(21, -3), (85, 1), (180, 1), (181, 1), (182, 1), (183, 1)], 0⟩,
  -- 136 matrix[393] upper · Q9ProfileRows.opposite_degree(true, 5) [equality, left ≤ right]
  ⟨[(53, 3), (85, -1), (166, -1), (176, -1), (189, -1), (215, -1)], 0⟩,
  -- 137 matrix[395] upper · Q9ProfileRows.edge_target(true, 5, 0)
  ⟨[(52, -1), (180, 1)], 0⟩,
  -- 138 matrix[398] upper · Q9ProfileRows.edge_source(true, 5, 1)
  ⟨[(21, -1), (181, 1)], 0⟩,
  -- 139 matrix[403] upper · Q9ProfileRows.edge_target(true, 5, 2)
  ⟨[(49, -1), (182, 1)], 0⟩,
  -- 140 matrix[406] upper · Q9ProfileRows.edge_source(true, 5, 3)
  ⟨[(21, -1), (183, 1)], 0⟩,
  -- 141 matrix[410] lower · Q9ProfileRows.chosen_degree(true, 6) [equality, right ≤ left]
  ⟨[(22, -3), (86, 1), (184, 1), (185, 1), (186, 1), (187, 1)], 0⟩,
  -- 142 matrix[410] upper · Q9ProfileRows.chosen_degree(true, 6) [equality, left ≤ right]
  ⟨[(22, 3), (86, -1), (184, -1), (185, -1), (186, -1), (187, -1)], 0⟩,
  -- 143 matrix[411] lower · Q9ProfileRows.opposite_degree(true, 6) [equality, right ≤ left]
  ⟨[(54, -3), (86, 1), (170, 1), (177, 1), (188, 1), (219, 1)], 0⟩,
  -- 144 matrix[411] upper · Q9ProfileRows.opposite_degree(true, 6) [equality, left ≤ right]
  ⟨[(54, 3), (86, -1), (170, -1), (177, -1), (188, -1), (219, -1)], 0⟩,
  -- 145 matrix[412] upper · Q9ProfileRows.edge_source(true, 6, 0)
  ⟨[(22, -1), (184, 1)], 0⟩,
  -- 146 matrix[413] upper · Q9ProfileRows.edge_target(true, 6, 0)
  ⟨[(55, -1), (184, 1)], 0⟩,
  -- 147 matrix[421] upper · Q9ProfileRows.edge_target(true, 6, 2)
  ⟨[(50, -1), (186, 1)], 0⟩,
  -- 148 matrix[424] upper · Q9ProfileRows.edge_source(true, 6, 3)
  ⟨[(22, -1), (187, 1)], 0⟩,
  -- 149 matrix[428] lower · Q9ProfileRows.chosen_degree(true, 7) [equality, right ≤ left]
  ⟨[(23, -3), (87, 1), (188, 1), (189, 1), (190, 1), (191, 1)], 0⟩,
  -- 150 matrix[429] upper · Q9ProfileRows.opposite_degree(true, 7) [equality, left ≤ right]
  ⟨[(55, 3), (87, -1), (174, -1), (181, -1), (184, -1), (223, -1)], 0⟩,
  -- 151 matrix[430] upper · Q9ProfileRows.edge_source(true, 7, 0)
  ⟨[(23, -1), (188, 1)], 0⟩,
  -- 152 matrix[431] upper · Q9ProfileRows.edge_target(true, 7, 0)
  ⟨[(54, -1), (188, 1)], 0⟩,
  -- 153 matrix[439] upper · Q9ProfileRows.edge_target(true, 7, 2)
  ⟨[(51, -1), (190, 1)], 0⟩,
  -- 154 matrix[446] lower · Q9ProfileRows.chosen_degree(true, 8) [equality, right ≤ left]
  ⟨[(24, -3), (88, 1), (192, 1), (193, 1), (194, 1), (195, 1)], 0⟩,
  -- 155 matrix[447] lower · Q9ProfileRows.opposite_degree(true, 8) [equality, right ≤ left]
  ⟨[(56, -3), (88, 1), (163, 1), (196, 1), (201, 1), (210, 1)], 0⟩,
  -- 156 matrix[448] upper · Q9ProfileRows.edge_source(true, 8, 0)
  ⟨[(24, -1), (192, 1)], 0⟩,
  -- 157 matrix[452] upper · Q9ProfileRows.edge_source(true, 8, 1)
  ⟨[(24, -1), (193, 1)], 0⟩,
  -- 158 matrix[456] upper · Q9ProfileRows.edge_source(true, 8, 2)
  ⟨[(24, -1), (194, 1)], 0⟩,
  -- 159 matrix[460] upper · Q9ProfileRows.edge_source(true, 8, 3)
  ⟨[(24, -1), (195, 1)], 0⟩,
  -- 160 matrix[461] upper · Q9ProfileRows.edge_target(true, 8, 3)
  ⟨[(48, -1), (195, 1)], 0⟩,
  -- 161 matrix[464] lower · Q9ProfileRows.chosen_degree(true, 9) [equality, right ≤ left]
  ⟨[(25, -3), (89, 1), (196, 1), (197, 1), (198, 1), (199, 1)], 0⟩,
  -- 162 matrix[464] upper · Q9ProfileRows.chosen_degree(true, 9) [equality, left ≤ right]
  ⟨[(25, 3), (89, -1), (196, -1), (197, -1), (198, -1), (199, -1)], 0⟩,
  -- 163 matrix[465] lower · Q9ProfileRows.opposite_degree(true, 9) [equality, right ≤ left]
  ⟨[(57, -3), (89, 1), (167, 1), (192, 1), (205, 1), (214, 1)], 0⟩,
  -- 164 matrix[465] upper · Q9ProfileRows.opposite_degree(true, 9) [equality, left ≤ right]
  ⟨[(57, 3), (89, -1), (167, -1), (192, -1), (205, -1), (214, -1)], 0⟩,
  -- 165 matrix[467] upper · Q9ProfileRows.edge_target(true, 9, 0)
  ⟨[(56, -1), (196, 1)], 0⟩,
  -- 166 matrix[470] upper · Q9ProfileRows.edge_source(true, 9, 1)
  ⟨[(25, -1), (197, 1)], 0⟩,
  -- 167 matrix[474] upper · Q9ProfileRows.edge_source(true, 9, 2)
  ⟨[(25, -1), (198, 1)], 0⟩,
  -- 168 matrix[479] upper · Q9ProfileRows.edge_target(true, 9, 3)
  ⟨[(49, -1), (199, 1)], 0⟩,
  -- 169 matrix[482] lower · Q9ProfileRows.chosen_degree(true, 10) [equality, right ≤ left]
  ⟨[(26, -3), (90, 1), (200, 1), (201, 1), (202, 1), (203, 1)], 0⟩,
  -- 170 matrix[482] upper · Q9ProfileRows.chosen_degree(true, 10) [equality, left ≤ right]
  ⟨[(26, 3), (90, -1), (200, -1), (201, -1), (202, -1), (203, -1)], 0⟩,
  -- 171 matrix[483] lower · Q9ProfileRows.opposite_degree(true, 10) [equality, right ≤ left]
  ⟨[(58, -3), (90, 1), (171, 1), (193, 1), (204, 1), (218, 1)], 0⟩,
  -- 172 matrix[483] upper · Q9ProfileRows.opposite_degree(true, 10) [equality, left ≤ right]
  ⟨[(58, 3), (90, -1), (171, -1), (193, -1), (204, -1), (218, -1)], 0⟩,
  -- 173 matrix[484] upper · Q9ProfileRows.edge_source(true, 10, 0)
  ⟨[(26, -1), (200, 1)], 0⟩,
  -- 174 matrix[489] upper · Q9ProfileRows.edge_target(true, 10, 1)
  ⟨[(56, -1), (201, 1)], 0⟩,
  -- 175 matrix[492] upper · Q9ProfileRows.edge_source(true, 10, 2)
  ⟨[(26, -1), (202, 1)], 0⟩,
  -- 176 matrix[497] upper · Q9ProfileRows.edge_target(true, 10, 3)
  ⟨[(50, -1), (203, 1)], 0⟩,
  -- 177 matrix[500] lower · Q9ProfileRows.chosen_degree(true, 11) [equality, right ≤ left]
  ⟨[(27, -3), (91, 1), (204, 1), (205, 1), (206, 1), (207, 1)], 0⟩,
  -- 178 matrix[500] upper · Q9ProfileRows.chosen_degree(true, 11) [equality, left ≤ right]
  ⟨[(27, 3), (91, -1), (204, -1), (205, -1), (206, -1), (207, -1)], 0⟩,
  -- 179 matrix[501] lower · Q9ProfileRows.opposite_degree(true, 11) [equality, right ≤ left]
  ⟨[(59, -3), (91, 1), (175, 1), (197, 1), (200, 1), (222, 1)], 0⟩,
  -- 180 matrix[501] upper · Q9ProfileRows.opposite_degree(true, 11) [equality, left ≤ right]
  ⟨[(59, 3), (91, -1), (175, -1), (197, -1), (200, -1), (222, -1)], 0⟩,
  -- 181 matrix[503] upper · Q9ProfileRows.edge_target(true, 11, 0)
  ⟨[(58, -1), (204, 1)], 0⟩,
  -- 182 matrix[506] upper · Q9ProfileRows.edge_source(true, 11, 1)
  ⟨[(27, -1), (205, 1)], 0⟩,
  -- 183 matrix[510] upper · Q9ProfileRows.edge_source(true, 11, 2)
  ⟨[(27, -1), (206, 1)], 0⟩,
  -- 184 matrix[515] upper · Q9ProfileRows.edge_target(true, 11, 3)
  ⟨[(51, -1), (207, 1)], 0⟩,
  -- 185 matrix[518] lower · Q9ProfileRows.chosen_degree(true, 12) [equality, right ≤ left]
  ⟨[(28, -3), (92, 1), (208, 1), (209, 1), (210, 1), (211, 1)], 0⟩,
  -- 186 matrix[518] upper · Q9ProfileRows.chosen_degree(true, 12) [equality, left ≤ right]
  ⟨[(28, 3), (92, -1), (208, -1), (209, -1), (210, -1), (211, -1)], 0⟩,
  -- 187 matrix[519] lower · Q9ProfileRows.opposite_degree(true, 12) [equality, right ≤ left]
  ⟨[(60, -3), (92, 1), (179, 1), (194, 1), (212, 1), (217, 1)], 0⟩,
  -- 188 matrix[519] upper · Q9ProfileRows.opposite_degree(true, 12) [equality, left ≤ right]
  ⟨[(60, 3), (92, -1), (179, -1), (194, -1), (212, -1), (217, -1)], 0⟩,
  -- 189 matrix[520] upper · Q9ProfileRows.edge_source(true, 12, 0)
  ⟨[(28, -1), (208, 1)], 0⟩,
  -- 190 matrix[524] upper · Q9ProfileRows.edge_source(true, 12, 1)
  ⟨[(28, -1), (209, 1)], 0⟩,
  -- 191 matrix[529] upper · Q9ProfileRows.edge_target(true, 12, 2)
  ⟨[(56, -1), (210, 1)], 0⟩,
  -- 192 matrix[533] upper · Q9ProfileRows.edge_target(true, 12, 3)
  ⟨[(52, -1), (211, 1)], 0⟩,
  -- 193 matrix[536] upper · Q9ProfileRows.chosen_degree(true, 13) [equality, left ≤ right]
  ⟨[(29, 3), (93, -1), (212, -1), (213, -1), (214, -1), (215, -1)], 0⟩,
  -- 194 matrix[537] lower · Q9ProfileRows.opposite_degree(true, 13) [equality, right ≤ left]
  ⟨[(61, -3), (93, 1), (183, 1), (198, 1), (208, 1), (221, 1)], 0⟩,
  -- 195 matrix[539] upper · Q9ProfileRows.edge_target(true, 13, 0)
  ⟨[(60, -1), (212, 1)], 0⟩,
  -- 196 matrix[543] upper · Q9ProfileRows.edge_target(true, 13, 1)
  ⟨[(63, -1), (213, 1)], 0⟩,
  -- 197 matrix[547] upper · Q9ProfileRows.edge_target(true, 13, 2)
  ⟨[(57, -1), (214, 1)], 0⟩,
  -- 198 matrix[551] upper · Q9ProfileRows.edge_target(true, 13, 3)
  ⟨[(53, -1), (215, 1)], 0⟩,
  -- 199 matrix[554] lower · Q9ProfileRows.chosen_degree(true, 14) [equality, right ≤ left]
  ⟨[(30, -3), (94, 1), (216, 1), (217, 1), (218, 1), (219, 1)], 0⟩,
  -- 200 matrix[554] upper · Q9ProfileRows.chosen_degree(true, 14) [equality, left ≤ right]
  ⟨[(30, 3), (94, -1), (216, -1), (217, -1), (218, -1), (219, -1)], 0⟩,
  -- 201 matrix[555] lower · Q9ProfileRows.opposite_degree(true, 14) [equality, right ≤ left]
  ⟨[(62, -3), (94, 1), (187, 1), (202, 1), (209, 1), (220, 1)], 0⟩,
  -- 202 matrix[555] upper · Q9ProfileRows.opposite_degree(true, 14) [equality, left ≤ right]
  ⟨[(62, 3), (94, -1), (187, -1), (202, -1), (209, -1), (220, -1)], 0⟩,
  -- 203 matrix[564] upper · Q9ProfileRows.edge_source(true, 14, 2)
  ⟨[(30, -1), (218, 1)], 0⟩,
  -- 204 matrix[565] upper · Q9ProfileRows.edge_target(true, 14, 2)
  ⟨[(58, -1), (218, 1)], 0⟩,
  -- 205 matrix[568] upper · Q9ProfileRows.edge_source(true, 14, 3)
  ⟨[(30, -1), (219, 1)], 0⟩,
  -- 206 matrix[569] upper · Q9ProfileRows.edge_target(true, 14, 3)
  ⟨[(54, -1), (219, 1)], 0⟩,
  -- 207 matrix[572] upper · Q9ProfileRows.chosen_degree(true, 15) [equality, left ≤ right]
  ⟨[(31, 3), (95, -1), (220, -1), (221, -1), (222, -1), (223, -1)], 0⟩,
  -- 208 matrix[573] lower · Q9ProfileRows.opposite_degree(true, 15) [equality, right ≤ left]
  ⟨[(63, -3), (95, 1), (191, 1), (206, 1), (213, 1), (216, 1)], 0⟩,
  -- 209 matrix[575] upper · Q9ProfileRows.edge_target(true, 15, 0)
  ⟨[(62, -1), (220, 1)], 0⟩,
  -- 210 matrix[583] upper · Q9ProfileRows.edge_target(true, 15, 2)
  ⟨[(59, -1), (222, 1)], 0⟩,
  -- 211 matrix[587] upper · Q9ProfileRows.edge_target(true, 15, 3)
  ⟨[(55, -1), (223, 1)], 0⟩,
  -- 212 matrix[590] lower · Q9ProfileRows.direction_sum() [equality, right ≤ left]
  ⟨[(224, -1), (225, -1)], -43⟩,
  -- 213 matrix[591] upper · Q9ProfileRows.total_cap(0)
  ⟨[(0, 1), (16, 1), (32, 1), (48, 1)], 17⟩,
  -- 214 matrix[592] upper · Q9ProfileRows.interior_joint_cap(false, 0)
  ⟨[(0, 2), (16, 2), (32, 1), (48, 1)], 30⟩,
  -- 215 matrix[593] upper · Q9ProfileRows.total_cap(1)
  ⟨[(1, 1), (17, 1), (33, 1), (49, 1)], 17⟩,
  -- 216 matrix[596] upper · Q9ProfileRows.total_cap(2)
  ⟨[(2, 1), (18, 1), (34, 1), (50, 1)], 17⟩,
  -- 217 matrix[597] upper · Q9ProfileRows.exposed_joint_cap(false, 2)
  ⟨[(2, 2), (18, 2), (34, 1), (50, 1)], 29⟩,
  -- 218 matrix[599] upper · Q9ProfileRows.total_cap(3)
  ⟨[(3, 1), (19, 1), (35, 1), (51, 1)], 17⟩,
  -- 219 matrix[600] upper · Q9ProfileRows.exposed_joint_cap(false, 3)
  ⟨[(3, 2), (19, 2), (35, 1), (51, 1)], 29⟩,
  -- 220 matrix[602] upper · Q9ProfileRows.total_cap(4)
  ⟨[(4, 1), (20, 1), (36, 1), (52, 1)], 17⟩,
  -- 221 matrix[603] upper · Q9ProfileRows.exposed_joint_cap(false, 4)
  ⟨[(4, 2), (20, 2), (36, 1), (52, 1)], 29⟩,
  -- 222 matrix[606] upper · Q9ProfileRows.mixed_one_hot(5) [equality, left ≤ right]
  ⟨[(226, 1), (227, 1), (228, 1), (229, 1), (230, 1), (231, 1), (232, 1), (233, 1), (234, 1), (235, 1)], 1⟩,
  -- 223 matrix[607] upper · Q9ProfileRows.mixed_chosen(false, 5) [equality, left ≤ right]
  ⟨[(5, 1), (226, -1), (227, -1), (228, -1), (229, -1), (230, -1), (231, -2), (232, -2), (233, -3), (234, -4), (235, -5)], 0⟩,
  -- 224 matrix[608] upper · Q9ProfileRows.mixed_chosen(true, 5) [equality, left ≤ right]
  ⟨[(21, 1), (226, -1), (227, -2), (228, -3), (229, -4), (230, -5), (231, -1), (232, -2), (233, -1), (234, -1), (235, -1)], 0⟩,
  -- 225 matrix[609] upper · Q9ProfileRows.mixed_opposite_cap(5)
  ⟨[(37, 1), (53, 1), (226, -15), (227, -14), (228, -13), (229, -11), (230, -9), (231, -14), (232, -13), (233, -13), (234, -11), (235, -9)], 0⟩,
  -- 226 matrix[611] upper · Q9ProfileRows.mixed_one_hot(6) [equality, left ≤ right]
  ⟨[(236, 1), (237, 1), (238, 1), (239, 1), (240, 1), (241, 1), (242, 1), (243, 1), (244, 1), (245, 1)], 1⟩,
  -- 227 matrix[612] upper · Q9ProfileRows.mixed_chosen(false, 6) [equality, left ≤ right]
  ⟨[(6, 1), (236, -1), (237, -1), (238, -1), (239, -1), (240, -1), (241, -2), (242, -2), (243, -3), (244, -4), (245, -5)], 0⟩,
  -- 228 matrix[613] upper · Q9ProfileRows.mixed_chosen(true, 6) [equality, left ≤ right]
  ⟨[(22, 1), (236, -1), (237, -2), (238, -3), (239, -4), (240, -5), (241, -1), (242, -2), (243, -1), (244, -1), (245, -1)], 0⟩,
  -- 229 matrix[614] upper · Q9ProfileRows.mixed_opposite_cap(6)
  ⟨[(38, 1), (54, 1), (236, -15), (237, -14), (238, -13), (239, -11), (240, -9), (241, -14), (242, -13), (243, -13), (244, -11), (245, -9)], 0⟩,
  -- 230 matrix[616] upper · Q9ProfileRows.mixed_one_hot(7) [equality, left ≤ right]
  ⟨[(246, 1), (247, 1), (248, 1), (249, 1), (250, 1), (251, 1), (252, 1), (253, 1), (254, 1), (255, 1)], 1⟩,
  -- 231 matrix[617] upper · Q9ProfileRows.mixed_chosen(false, 7) [equality, left ≤ right]
  ⟨[(7, 1), (246, -1), (247, -1), (248, -1), (249, -1), (250, -1), (251, -2), (252, -2), (253, -3), (254, -4), (255, -5)], 0⟩,
  -- 232 matrix[618] upper · Q9ProfileRows.mixed_chosen(true, 7) [equality, left ≤ right]
  ⟨[(23, 1), (246, -1), (247, -2), (248, -3), (249, -4), (250, -5), (251, -1), (252, -2), (253, -1), (254, -1), (255, -1)], 0⟩,
  -- 233 matrix[619] upper · Q9ProfileRows.mixed_opposite_cap(7)
  ⟨[(39, 1), (55, 1), (246, -15), (247, -14), (248, -13), (249, -11), (250, -9), (251, -14), (252, -13), (253, -13), (254, -11), (255, -9)], 0⟩,
  -- 234 matrix[620] upper · Q9ProfileRows.total_cap(8)
  ⟨[(8, 1), (24, 1), (40, 1), (56, 1)], 17⟩,
  -- 235 matrix[621] upper · Q9ProfileRows.exposed_joint_cap(false, 8)
  ⟨[(8, 2), (24, 2), (40, 1), (56, 1)], 29⟩,
  -- 236 matrix[624] upper · Q9ProfileRows.mixed_one_hot(9) [equality, left ≤ right]
  ⟨[(256, 1), (257, 1), (258, 1), (259, 1), (260, 1), (261, 1), (262, 1), (263, 1), (264, 1), (265, 1)], 1⟩,
  -- 237 matrix[625] upper · Q9ProfileRows.mixed_chosen(false, 9) [equality, left ≤ right]
  ⟨[(9, 1), (256, -1), (257, -1), (258, -1), (259, -1), (260, -1), (261, -2), (262, -2), (263, -3), (264, -4), (265, -5)], 0⟩,
  -- 238 matrix[626] upper · Q9ProfileRows.mixed_chosen(true, 9) [equality, left ≤ right]
  ⟨[(25, 1), (256, -1), (257, -2), (258, -3), (259, -4), (260, -5), (261, -1), (262, -2), (263, -1), (264, -1), (265, -1)], 0⟩,
  -- 239 matrix[627] upper · Q9ProfileRows.mixed_opposite_cap(9)
  ⟨[(41, 1), (57, 1), (256, -15), (257, -14), (258, -13), (259, -11), (260, -9), (261, -14), (262, -13), (263, -13), (264, -11), (265, -9)], 0⟩,
  -- 240 matrix[629] upper · Q9ProfileRows.mixed_one_hot(10) [equality, left ≤ right]
  ⟨[(266, 1), (267, 1), (268, 1), (269, 1), (270, 1), (271, 1), (272, 1), (273, 1), (274, 1), (275, 1)], 1⟩,
  -- 241 matrix[630] upper · Q9ProfileRows.mixed_chosen(false, 10) [equality, left ≤ right]
  ⟨[(10, 1), (266, -1), (267, -1), (268, -1), (269, -1), (270, -1), (271, -2), (272, -2), (273, -3), (274, -4), (275, -5)], 0⟩,
  -- 242 matrix[631] upper · Q9ProfileRows.mixed_chosen(true, 10) [equality, left ≤ right]
  ⟨[(26, 1), (266, -1), (267, -2), (268, -3), (269, -4), (270, -5), (271, -1), (272, -2), (273, -1), (274, -1), (275, -1)], 0⟩,
  -- 243 matrix[632] upper · Q9ProfileRows.mixed_opposite_cap(10)
  ⟨[(42, 1), (58, 1), (266, -15), (267, -14), (268, -13), (269, -11), (270, -9), (271, -14), (272, -13), (273, -13), (274, -11), (275, -9)], 0⟩,
  -- 244 matrix[634] upper · Q9ProfileRows.mixed_one_hot(11) [equality, left ≤ right]
  ⟨[(276, 1), (277, 1), (278, 1), (279, 1), (280, 1), (281, 1), (282, 1), (283, 1), (284, 1), (285, 1)], 1⟩,
  -- 245 matrix[635] upper · Q9ProfileRows.mixed_chosen(false, 11) [equality, left ≤ right]
  ⟨[(11, 1), (276, -1), (277, -1), (278, -1), (279, -1), (280, -1), (281, -2), (282, -2), (283, -3), (284, -4), (285, -5)], 0⟩,
  -- 246 matrix[636] upper · Q9ProfileRows.mixed_chosen(true, 11) [equality, left ≤ right]
  ⟨[(27, 1), (276, -1), (277, -2), (278, -3), (279, -4), (280, -5), (281, -1), (282, -2), (283, -1), (284, -1), (285, -1)], 0⟩,
  -- 247 matrix[637] upper · Q9ProfileRows.mixed_opposite_cap(11)
  ⟨[(43, 1), (59, 1), (276, -15), (277, -14), (278, -13), (279, -11), (280, -9), (281, -14), (282, -13), (283, -13), (284, -11), (285, -9)], 0⟩,
  -- 248 matrix[639] upper · Q9ProfileRows.mixed_one_hot(12) [equality, left ≤ right]
  ⟨[(286, 1), (287, 1), (288, 1), (289, 1), (290, 1), (291, 1), (292, 1), (293, 1), (294, 1), (295, 1)], 1⟩,
  -- 249 matrix[640] upper · Q9ProfileRows.mixed_chosen(false, 12) [equality, left ≤ right]
  ⟨[(12, 1), (286, -1), (287, -1), (288, -1), (289, -1), (290, -1), (291, -2), (292, -2), (293, -3), (294, -4), (295, -5)], 0⟩,
  -- 250 matrix[641] upper · Q9ProfileRows.mixed_chosen(true, 12) [equality, left ≤ right]
  ⟨[(28, 1), (286, -1), (287, -2), (288, -3), (289, -4), (290, -5), (291, -1), (292, -2), (293, -1), (294, -1), (295, -1)], 0⟩,
  -- 251 matrix[642] upper · Q9ProfileRows.mixed_opposite_cap(12)
  ⟨[(44, 1), (60, 1), (286, -15), (287, -14), (288, -13), (289, -11), (290, -9), (291, -14), (292, -13), (293, -13), (294, -11), (295, -9)], 0⟩,
  -- 252 matrix[643] upper · Q9ProfileRows.total_cap(13)
  ⟨[(13, 1), (29, 1), (45, 1), (61, 1)], 17⟩,
  -- 253 matrix[647] upper · Q9ProfileRows.mixed_one_hot(14) [equality, left ≤ right]
  ⟨[(296, 1), (297, 1), (298, 1), (299, 1), (300, 1), (301, 1), (302, 1), (303, 1), (304, 1), (305, 1)], 1⟩,
  -- 254 matrix[648] upper · Q9ProfileRows.mixed_chosen(false, 14) [equality, left ≤ right]
  ⟨[(14, 1), (296, -1), (297, -1), (298, -1), (299, -1), (300, -1), (301, -2), (302, -2), (303, -3), (304, -4), (305, -5)], 0⟩,
  -- 255 matrix[649] upper · Q9ProfileRows.mixed_chosen(true, 14) [equality, left ≤ right]
  ⟨[(30, 1), (296, -1), (297, -2), (298, -3), (299, -4), (300, -5), (301, -1), (302, -2), (303, -1), (304, -1), (305, -1)], 0⟩,
  -- 256 matrix[650] upper · Q9ProfileRows.mixed_opposite_cap(14)
  ⟨[(46, 1), (62, 1), (296, -15), (297, -14), (298, -13), (299, -11), (300, -9), (301, -14), (302, -13), (303, -13), (304, -11), (305, -9)], 0⟩,
  -- 257 matrix[651] upper · Q9ProfileRows.total_cap(15)
  ⟨[(15, 1), (31, 1), (47, 1), (63, 1)], 17⟩,
  -- 258 matrix[652] upper · Q9ProfileRows.exposed_joint_cap(true, 15)
  ⟨[(15, 2), (31, 2), (47, 1), (63, 1)], 29⟩,
  -- 259 matrix[655] upper · Q9ProfileRows.exposure_link(false, 1, 2)
  ⟨[(230, 1), (306, -1)], 0⟩,
  -- 260 matrix[656] upper · Q9ProfileRows.exposure_cap(false, 1)
  ⟨[(1, 1), (306, 6)], 14⟩,
  -- 261 matrix[658] upper · Q9ProfileRows.exposure_link(false, 2, 2)
  ⟨[(240, 1), (307, -1)], 0⟩,
  -- 262 matrix[659] upper · Q9ProfileRows.exposure_cap(false, 2)
  ⟨[(2, 1), (307, 6)], 14⟩,
  -- 263 matrix[660] upper · Q9ProfileRows.exposure_link(false, 3, 3)
  ⟨[(280, 1), (308, -1)], 0⟩,
  -- 264 matrix[661] upper · Q9ProfileRows.exposure_link(false, 3, 2)
  ⟨[(250, 1), (308, -1)], 0⟩,
  -- 265 matrix[662] upper · Q9ProfileRows.exposure_cap(false, 3)
  ⟨[(3, 1), (308, 6)], 14⟩,
  -- 266 matrix[664] upper · Q9ProfileRows.exposure_link(false, 4, 0)
  ⟨[(230, 1), (309, -1)], 0⟩,
  -- 267 matrix[665] upper · Q9ProfileRows.exposure_link(false, 4, 1)
  ⟨[(240, 1), (309, -1)], 0⟩,
  -- 268 matrix[666] upper · Q9ProfileRows.exposure_cap(false, 4)
  ⟨[(4, 1), (309, 6)], 14⟩,
  -- 269 matrix[667] upper · Q9ProfileRows.exposure_link(false, 8, 0)
  ⟨[(260, 1), (310, -1)], 0⟩,
  -- 270 matrix[669] upper · Q9ProfileRows.exposure_link(false, 8, 2)
  ⟨[(290, 1), (310, -1)], 0⟩,
  -- 271 matrix[670] upper · Q9ProfileRows.exposure_cap(false, 8)
  ⟨[(8, 1), (310, 6)], 14⟩,
  -- 272 matrix[671] upper · Q9ProfileRows.exposure_link(true, 13, 2)
  ⟨[(265, 1), (311, -1)], 0⟩,
  -- 273 matrix[672] upper · Q9ProfileRows.exposure_link(true, 13, 0)
  ⟨[(295, 1), (311, -1)], 0⟩,
  -- 274 matrix[673] upper · Q9ProfileRows.exposure_link(true, 13, 3)
  ⟨[(235, 1), (311, -1)], 0⟩,
  -- 275 matrix[674] upper · Q9ProfileRows.exposure_cap(true, 13)
  ⟨[(29, 1), (311, 6)], 14⟩,
  -- 276 matrix[676] upper · Q9ProfileRows.exposure_link(true, 15, 0)
  ⟨[(305, 1), (312, -1)], 0⟩,
  -- 277 matrix[677] upper · Q9ProfileRows.exposure_link(true, 15, 3)
  ⟨[(255, 1), (312, -1)], 0⟩,
  -- 278 matrix[678] upper · Q9ProfileRows.exposure_cap(true, 15)
  ⟨[(31, 1), (312, 6)], 14⟩,
  -- 279 matrix[684] upper · Q9ProfileRows.midpoint_caps.1(4, 13, 5, 0, 3)
  ⟨[(4, 1), (29, 1), (37, 1), (53, 1)], 32⟩,
  -- 280 matrix[690] upper · Q9ProfileRows.midpoint_caps.2(3, 15, 7, 2, 3)
  ⟨[(3, 2), (7, 2), (15, 2), (19, 2), (23, 2), (31, 2), (35, 1), (39, 1), (47, 1), (51, 1), (55, 1), (63, 1)], 76⟩,
  -- 281 matrix[692] upper · Q9ProfileRows.midpoint_caps.2(4, 13, 5, 0, 3)
  ⟨[(4, 2), (5, 2), (13, 2), (20, 2), (21, 2), (29, 2), (36, 1), (37, 1), (45, 1), (52, 1), (53, 1), (61, 1)], 76⟩,
  -- 282 matrix[693] upper · Q9ProfileRows.midpoint_caps.2(8, 13, 9, 0, 2)
  ⟨[(8, 2), (9, 2), (13, 2), (24, 2), (25, 2), (29, 2), (40, 1), (41, 1), (45, 1), (56, 1), (57, 1), (61, 1)], 76⟩,
  -- 283 matrix[694] upper · Q9ProfileRows.midpoint_caps.2(8, 13, 12, 2, 0)
  ⟨[(8, 2), (12, 2), (13, 2), (24, 2), (28, 2), (29, 2), (40, 1), (44, 1), (45, 1), (56, 1), (60, 1), (61, 1)], 76⟩,
  -- 284 matrix[710] upper · Q9ProfileRows.edge_overlap(false, 1, 1)
  ⟨[(1, 1), (35, 1), (101, -1)], 16⟩,
  -- 285 matrix[719] upper · Q9ProfileRows.edge_overlap(false, 2, 0)
  ⟨[(2, 1), (35, 1), (104, -1)], 16⟩,
  -- 286 matrix[722] upper · Q9ProfileRows.edge_overlap(false, 2, 1)
  ⟨[(2, 1), (32, 1), (105, -1)], 16⟩,
  -- 287 matrix[731] upper · Q9ProfileRows.edge_overlap(false, 3, 0)
  ⟨[(3, 1), (34, 1), (108, -1)], 16⟩,
  -- 288 matrix[734] upper · Q9ProfileRows.edge_overlap(false, 3, 1)
  ⟨[(3, 1), (33, 1), (109, -1)], 16⟩,
  -- 289 matrix[739] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 3, 2)
  ⟨[(3, 1), (55, 1)], 16⟩,
  -- 290 matrix[745] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 4, 0)
  ⟨[(4, 1), (53, 1)], 16⟩,
  -- 291 matrix[749] upper · Q9ProfileRows.edge_overlap(false, 4, 2)
  ⟨[(4, 1), (32, 1), (114, -1)], 16⟩,
  -- 292 matrix[800] upper · Q9ProfileRows.edge_overlap(false, 8, 3)
  ⟨[(8, 1), (32, 1), (131, -1)], 16⟩,
  -- 293 matrix[887] upper · Q9ProfileRows.mixed_free_selector(false, 5)
  ⟨[(5, -3), (69, 1), (235, 3)], 0⟩,
  -- 294 matrix[888] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 5)
  ⟨[(53, 1), (226, -9), (227, -9), (228, -9), (229, -9), (230, -9), (231, -8), (232, -8), (233, -7), (234, -3), (235, -3)], 0⟩,
  -- 295 matrix[890] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 5)
  ⟨[(37, 2), (69, -1), (235, 32)], 32⟩,
  -- 296 matrix[891] upper · Q9ProfileRows.mixed_free_selector(false, 6)
  ⟨[(6, -3), (70, 1), (245, 3)], 0⟩,
  -- 297 matrix[894] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 6)
  ⟨[(38, 2), (70, -1), (245, 32)], 32⟩,
  -- 298 matrix[895] upper · Q9ProfileRows.mixed_free_selector(false, 7)
  ⟨[(7, -3), (71, 1), (255, 3)], 0⟩,
  -- 299 matrix[896] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 7)
  ⟨[(55, 1), (246, -9), (247, -9), (248, -9), (249, -9), (250, -9), (251, -8), (252, -8), (253, -7), (254, -3), (255, -3)], 0⟩,
  -- 300 matrix[898] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 7)
  ⟨[(39, 2), (71, -1), (255, 32)], 32⟩,
  -- 301 matrix[899] upper · Q9ProfileRows.mixed_free_selector(false, 9)
  ⟨[(9, -3), (73, 1), (265, 3)], 0⟩,
  -- 302 matrix[902] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 9)
  ⟨[(41, 2), (73, -1), (265, 32)], 32⟩,
  -- 303 matrix[903] upper · Q9ProfileRows.mixed_free_selector(false, 10)
  ⟨[(10, -3), (74, 1), (275, 3)], 0⟩,
  -- 304 matrix[906] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 10)
  ⟨[(42, 2), (74, -1), (275, 32)], 32⟩,
  -- 305 matrix[907] upper · Q9ProfileRows.mixed_free_selector(false, 11)
  ⟨[(11, -3), (75, 1), (285, 3)], 0⟩,
  -- 306 matrix[910] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 11)
  ⟨[(43, 2), (75, -1), (285, 32)], 32⟩,
  -- 307 matrix[911] upper · Q9ProfileRows.mixed_free_selector(false, 12)
  ⟨[(12, -3), (76, 1), (295, 3)], 0⟩,
  -- 308 matrix[914] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 12)
  ⟨[(44, 2), (76, -1), (295, 32)], 32⟩,
  -- 309 matrix[915] upper · Q9ProfileRows.mixed_free_selector(false, 14)
  ⟨[(14, -3), (78, 1), (305, 3)], 0⟩,
  -- 310 matrix[916] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 14)
  ⟨[(62, 1), (296, -9), (297, -9), (298, -9), (299, -9), (300, -9), (301, -8), (302, -8), (303, -7), (304, -3), (305, -3)], 0⟩,
  -- 311 matrix[917] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and free_upper/eval_nonneg(false, 14)
  ⟨[(46, -2), (78, 1), (305, 48)], 48⟩,
  -- 312 matrix[919] upper · Q9ProfileRows.opposite_zero_of_mixed_degree_le_two(false, 0)
  ⟨[(48, 1)], 0⟩,
  -- 313 matrix[1091] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 13, 0)
  ⟨[(29, 1), (44, 1)], 16⟩,
  -- 314 matrix[1097] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 13, 2)
  ⟨[(29, 1), (41, 1)], 16⟩,
  -- 315 matrix[1100] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 13, 3)
  ⟨[(29, 1), (37, 1)], 16⟩,
  -- 316 matrix[1115] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 15, 0)
  ⟨[(31, 1), (46, 1)], 16⟩,
  -- 317 matrix[1121] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 15, 2)
  ⟨[(31, 1), (43, 1)], 16⟩,
  -- 318 matrix[1124] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 15, 3)
  ⟨[(31, 1), (39, 1)], 16⟩,
  -- 319 matrix[1125] upper · Q9ProfileRows.mixed_free_selector(true, 5)
  ⟨[(21, -3), (85, 1), (230, 3)], 0⟩,
  -- 320 matrix[1126] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 5)
  ⟨[(37, 1), (226, -9), (227, -8), (228, -7), (229, -3), (230, -3), (231, -9), (232, -8), (233, -9), (234, -9), (235, -9)], 0⟩,
  -- 321 matrix[1128] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 5)
  ⟨[(53, 2), (85, -1), (230, 32)], 32⟩,
  -- 322 matrix[1130] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 6)
  ⟨[(38, 1), (236, -9), (237, -8), (238, -7), (239, -3), (240, -3), (241, -9), (242, -8), (243, -9), (244, -9), (245, -9)], 0⟩,
  -- 323 matrix[1133] upper · Q9ProfileRows.mixed_free_selector(true, 7)
  ⟨[(23, -3), (87, 1), (250, 3)], 0⟩,
  -- 324 matrix[1134] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 7)
  ⟨[(39, 1), (246, -9), (247, -8), (248, -7), (249, -3), (250, -3), (251, -9), (252, -8), (253, -9), (254, -9), (255, -9)], 0⟩,
  -- 325 matrix[1136] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 7)
  ⟨[(55, 2), (87, -1), (250, 32)], 32⟩,
  -- 326 matrix[1137] upper · Q9ProfileRows.mixed_free_selector(true, 9)
  ⟨[(25, -3), (89, 1), (260, 3)], 0⟩,
  -- 327 matrix[1138] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 9)
  ⟨[(41, 1), (256, -9), (257, -8), (258, -7), (259, -3), (260, -3), (261, -9), (262, -8), (263, -9), (264, -9), (265, -9)], 0⟩,
  -- 328 matrix[1142] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 10)
  ⟨[(42, 1), (266, -9), (267, -8), (268, -7), (269, -3), (270, -3), (271, -9), (272, -8), (273, -9), (274, -9), (275, -9)], 0⟩,
  -- 329 matrix[1146] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 11)
  ⟨[(43, 1), (276, -9), (277, -8), (278, -7), (279, -3), (280, -3), (281, -9), (282, -8), (283, -9), (284, -9), (285, -9)], 0⟩,
  -- 330 matrix[1148] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 11)
  ⟨[(59, 2), (91, -1), (280, 32)], 32⟩,
  -- 331 matrix[1149] upper · Q9ProfileRows.mixed_free_selector(true, 12)
  ⟨[(28, -3), (92, 1), (290, 3)], 0⟩,
  -- 332 matrix[1150] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 12)
  ⟨[(44, 1), (286, -9), (287, -8), (288, -7), (289, -3), (290, -3), (291, -9), (292, -8), (293, -9), (294, -9), (295, -9)], 0⟩,
  -- 333 matrix[1153] upper · Q9ProfileRows.mixed_free_selector(true, 14)
  ⟨[(30, -3), (94, 1), (300, 3)], 0⟩,
  -- 334 matrix[1154] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 14)
  ⟨[(46, 1), (296, -9), (297, -8), (298, -7), (299, -3), (300, -3), (301, -9), (302, -8), (303, -9), (304, -9), (305, -9)], 0⟩,
  -- 335 matrix[1156] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 14)
  ⟨[(62, 2), (94, -1), (300, 32)], 32⟩,
  -- 336 matrix[1160] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.2(true, 15, 0)
  ⟨[(31, 2), (47, 2), (63, 1)], 29⟩,
  -- 337 root lower column 9 · Q9ProfileRows.chosen_lower_mixed for .chosen false 9
  ⟨[(9, -1)], -1⟩,
  -- 338 root lower column 26 · Q9ProfileRows.chosen_lower_mixed for .chosen true 10
  ⟨[(26, -1)], -1⟩,
  -- 339 root lower column 28 · Q9ProfileRows.chosen_lower_mixed for .chosen true 12
  ⟨[(28, -1)], -1⟩,
  -- 340 root lower column 45 · Q9ProfileRows.eval_nonneg for .opposite false 13
  ⟨[(45, -1)], 0⟩,
  -- 341 root lower column 47 · Q9ProfileRows.eval_nonneg for .opposite false 15
  ⟨[(47, -1)], 0⟩,
  -- 342 root lower column 48 · Q9ProfileRows.eval_nonneg for .opposite true 0
  ⟨[(48, -1)], 0⟩,
  -- 343 root lower column 49 · Q9ProfileRows.eval_nonneg for .opposite true 1
  ⟨[(49, -1)], 0⟩,
  -- 344 root lower column 50 · Q9ProfileRows.eval_nonneg for .opposite true 2
  ⟨[(50, -1)], 0⟩,
  -- 345 root lower column 51 · Q9ProfileRows.eval_nonneg for .opposite true 3
  ⟨[(51, -1)], 0⟩,
  -- 346 root lower column 52 · Q9ProfileRows.eval_nonneg for .opposite true 4
  ⟨[(52, -1)], 0⟩,
  -- 347 root lower column 56 · Q9ProfileRows.eval_nonneg for .opposite true 8
  ⟨[(56, -1)], 0⟩,
  -- 348 root lower column 80 · Q9ProfileRows.eval_nonneg for .free true 0
  ⟨[(80, -1)], 0⟩,
  -- 349 root lower column 81 · Q9ProfileRows.eval_nonneg for .free true 1
  ⟨[(81, -1)], 0⟩,
  -- 350 root lower column 82 · Q9ProfileRows.eval_nonneg for .free true 2
  ⟨[(82, -1)], 0⟩,
  -- 351 root lower column 84 · Q9ProfileRows.eval_nonneg for .free true 4
  ⟨[(84, -1)], 0⟩,
  -- 352 root lower column 88 · Q9ProfileRows.eval_nonneg for .free true 8
  ⟨[(88, -1)], 0⟩,
  -- 353 root lower column 100 · Q9ProfileRows.eval_nonneg for .edge false 1 0
  ⟨[(100, -1)], 0⟩,
  -- 354 root lower column 105 · Q9ProfileRows.eval_nonneg for .edge false 2 1
  ⟨[(105, -1)], 0⟩,
  -- 355 root lower column 108 · Q9ProfileRows.eval_nonneg for .edge false 3 0
  ⟨[(108, -1)], 0⟩,
  -- 356 root lower column 109 · Q9ProfileRows.eval_nonneg for .edge false 3 1
  ⟨[(109, -1)], 0⟩,
  -- 357 root lower column 114 · Q9ProfileRows.eval_nonneg for .edge false 4 2
  ⟨[(114, -1)], 0⟩,
  -- 358 root lower column 116 · Q9ProfileRows.eval_nonneg for .edge false 5 0
  ⟨[(116, -1)], 0⟩,
  -- 359 root lower column 118 · Q9ProfileRows.eval_nonneg for .edge false 5 2
  ⟨[(118, -1)], 0⟩,
  -- 360 root lower column 119 · Q9ProfileRows.eval_nonneg for .edge false 5 3
  ⟨[(119, -1)], 0⟩,
  -- 361 root lower column 121 · Q9ProfileRows.eval_nonneg for .edge false 6 1
  ⟨[(121, -1)], 0⟩,
  -- 362 root lower column 122 · Q9ProfileRows.eval_nonneg for .edge false 6 2
  ⟨[(122, -1)], 0⟩,
  -- 363 root lower column 123 · Q9ProfileRows.eval_nonneg for .edge false 6 3
  ⟨[(123, -1)], 0⟩,
  -- 364 root lower column 124 · Q9ProfileRows.eval_nonneg for .edge false 7 0
  ⟨[(124, -1)], 0⟩,
  -- 365 root lower column 125 · Q9ProfileRows.eval_nonneg for .edge false 7 1
  ⟨[(125, -1)], 0⟩,
  -- 366 root lower column 126 · Q9ProfileRows.eval_nonneg for .edge false 7 2
  ⟨[(126, -1)], 0⟩,
  -- 367 root lower column 127 · Q9ProfileRows.eval_nonneg for .edge false 7 3
  ⟨[(127, -1)], 0⟩,
  -- 368 root lower column 131 · Q9ProfileRows.eval_nonneg for .edge false 8 3
  ⟨[(131, -1)], 0⟩,
  -- 369 root lower column 132 · Q9ProfileRows.eval_nonneg for .edge false 9 0
  ⟨[(132, -1)], 0⟩,
  -- 370 root lower column 134 · Q9ProfileRows.eval_nonneg for .edge false 9 2
  ⟨[(134, -1)], 0⟩,
  -- 371 root lower column 135 · Q9ProfileRows.eval_nonneg for .edge false 9 3
  ⟨[(135, -1)], 0⟩,
  -- 372 root lower column 137 · Q9ProfileRows.eval_nonneg for .edge false 10 1
  ⟨[(137, -1)], 0⟩,
  -- 373 root lower column 139 · Q9ProfileRows.eval_nonneg for .edge false 10 3
  ⟨[(139, -1)], 0⟩,
  -- 374 root lower column 140 · Q9ProfileRows.eval_nonneg for .edge false 11 0
  ⟨[(140, -1)], 0⟩,
  -- 375 root lower column 141 · Q9ProfileRows.eval_nonneg for .edge false 11 1
  ⟨[(141, -1)], 0⟩,
  -- 376 root lower column 142 · Q9ProfileRows.eval_nonneg for .edge false 11 2
  ⟨[(142, -1)], 0⟩,
  -- 377 root lower column 143 · Q9ProfileRows.eval_nonneg for .edge false 11 3
  ⟨[(143, -1)], 0⟩,
  -- 378 root lower column 144 · Q9ProfileRows.eval_nonneg for .edge false 12 0
  ⟨[(144, -1)], 0⟩,
  -- 379 root lower column 145 · Q9ProfileRows.eval_nonneg for .edge false 12 1
  ⟨[(145, -1)], 0⟩,
  -- 380 root lower column 146 · Q9ProfileRows.eval_nonneg for .edge false 12 2
  ⟨[(146, -1)], 0⟩,
  -- 381 root lower column 147 · Q9ProfileRows.eval_nonneg for .edge false 12 3
  ⟨[(147, -1)], 0⟩,
  -- 382 root lower column 148 · Q9ProfileRows.eval_nonneg for .edge false 13 0
  ⟨[(148, -1)], 0⟩,
  -- 383 root lower column 149 · Q9ProfileRows.eval_nonneg for .edge false 13 1
  ⟨[(149, -1)], 0⟩,
  -- 384 root lower column 150 · Q9ProfileRows.eval_nonneg for .edge false 13 2
  ⟨[(150, -1)], 0⟩,
  -- 385 root lower column 151 · Q9ProfileRows.eval_nonneg for .edge false 13 3
  ⟨[(151, -1)], 0⟩,
  -- 386 root lower column 152 · Q9ProfileRows.eval_nonneg for .edge false 14 0
  ⟨[(152, -1)], 0⟩,
  -- 387 root lower column 153 · Q9ProfileRows.eval_nonneg for .edge false 14 1
  ⟨[(153, -1)], 0⟩,
  -- 388 root lower column 154 · Q9ProfileRows.eval_nonneg for .edge false 14 2
  ⟨[(154, -1)], 0⟩,
  -- 389 root lower column 155 · Q9ProfileRows.eval_nonneg for .edge false 14 3
  ⟨[(155, -1)], 0⟩,
  -- 390 root lower column 156 · Q9ProfileRows.eval_nonneg for .edge false 15 0
  ⟨[(156, -1)], 0⟩,
  -- 391 root lower column 157 · Q9ProfileRows.eval_nonneg for .edge false 15 1
  ⟨[(157, -1)], 0⟩,
  -- 392 root lower column 158 · Q9ProfileRows.eval_nonneg for .edge false 15 2
  ⟨[(158, -1)], 0⟩,
  -- 393 root lower column 159 · Q9ProfileRows.eval_nonneg for .edge false 15 3
  ⟨[(159, -1)], 0⟩,
  -- 394 root lower column 161 · Q9ProfileRows.eval_nonneg for .edge true 0 1
  ⟨[(161, -1)], 0⟩,
  -- 395 root lower column 164 · Q9ProfileRows.eval_nonneg for .edge true 1 0
  ⟨[(164, -1)], 0⟩,
  -- 396 root lower column 165 · Q9ProfileRows.eval_nonneg for .edge true 1 1
  ⟨[(165, -1)], 0⟩,
  -- 397 root lower column 169 · Q9ProfileRows.eval_nonneg for .edge true 2 1
  ⟨[(169, -1)], 0⟩,
  -- 398 root lower column 173 · Q9ProfileRows.eval_nonneg for .edge true 3 1
  ⟨[(173, -1)], 0⟩,
  -- 399 root lower column 177 · Q9ProfileRows.eval_nonneg for .edge true 4 1
  ⟨[(177, -1)], 0⟩,
  -- 400 root lower column 178 · Q9ProfileRows.eval_nonneg for .edge true 4 2
  ⟨[(178, -1)], 0⟩,
  -- 401 root lower column 180 · Q9ProfileRows.eval_nonneg for .edge true 5 0
  ⟨[(180, -1)], 0⟩,
  -- 402 root lower column 181 · Q9ProfileRows.eval_nonneg for .edge true 5 1
  ⟨[(181, -1)], 0⟩,
  -- 403 root lower column 182 · Q9ProfileRows.eval_nonneg for .edge true 5 2
  ⟨[(182, -1)], 0⟩,
  -- 404 root lower column 183 · Q9ProfileRows.eval_nonneg for .edge true 5 3
  ⟨[(183, -1)], 0⟩,
  -- 405 root lower column 184 · Q9ProfileRows.eval_nonneg for .edge true 6 0
  ⟨[(184, -1)], 0⟩,
  -- 406 root lower column 185 · Q9ProfileRows.eval_nonneg for .edge true 6 1
  ⟨[(185, -1)], 0⟩,
  -- 407 root lower column 186 · Q9ProfileRows.eval_nonneg for .edge true 6 2
  ⟨[(186, -1)], 0⟩,
  -- 408 root lower column 188 · Q9ProfileRows.eval_nonneg for .edge true 7 0
  ⟨[(188, -1)], 0⟩,
  -- 409 root lower column 189 · Q9ProfileRows.eval_nonneg for .edge true 7 1
  ⟨[(189, -1)], 0⟩,
  -- 410 root lower column 190 · Q9ProfileRows.eval_nonneg for .edge true 7 2
  ⟨[(190, -1)], 0⟩,
  -- 411 root lower column 191 · Q9ProfileRows.eval_nonneg for .edge true 7 3
  ⟨[(191, -1)], 0⟩,
  -- 412 root lower column 193 · Q9ProfileRows.eval_nonneg for .edge true 8 1
  ⟨[(193, -1)], 0⟩,
  -- 413 root lower column 195 · Q9ProfileRows.eval_nonneg for .edge true 8 3
  ⟨[(195, -1)], 0⟩,
  -- 414 root lower column 196 · Q9ProfileRows.eval_nonneg for .edge true 9 0
  ⟨[(196, -1)], 0⟩,
  -- 415 root lower column 197 · Q9ProfileRows.eval_nonneg for .edge true 9 1
  ⟨[(197, -1)], 0⟩,
  -- 416 root lower column 198 · Q9ProfileRows.eval_nonneg for .edge true 9 2
  ⟨[(198, -1)], 0⟩,
  -- 417 root lower column 199 · Q9ProfileRows.eval_nonneg for .edge true 9 3
  ⟨[(199, -1)], 0⟩,
  -- 418 root lower column 201 · Q9ProfileRows.eval_nonneg for .edge true 10 1
  ⟨[(201, -1)], 0⟩,
  -- 419 root lower column 203 · Q9ProfileRows.eval_nonneg for .edge true 10 3
  ⟨[(203, -1)], 0⟩,
  -- 420 root lower column 204 · Q9ProfileRows.eval_nonneg for .edge true 11 0
  ⟨[(204, -1)], 0⟩,
  -- 421 root lower column 205 · Q9ProfileRows.eval_nonneg for .edge true 11 1
  ⟨[(205, -1)], 0⟩,
  -- 422 root lower column 206 · Q9ProfileRows.eval_nonneg for .edge true 11 2
  ⟨[(206, -1)], 0⟩,
  -- 423 root lower column 207 · Q9ProfileRows.eval_nonneg for .edge true 11 3
  ⟨[(207, -1)], 0⟩,
  -- 424 root lower column 208 · Q9ProfileRows.eval_nonneg for .edge true 12 0
  ⟨[(208, -1)], 0⟩,
  -- 425 root lower column 210 · Q9ProfileRows.eval_nonneg for .edge true 12 2
  ⟨[(210, -1)], 0⟩,
  -- 426 root lower column 211 · Q9ProfileRows.eval_nonneg for .edge true 12 3
  ⟨[(211, -1)], 0⟩,
  -- 427 root lower column 213 · Q9ProfileRows.eval_nonneg for .edge true 13 1
  ⟨[(213, -1)], 0⟩,
  -- 428 root lower column 216 · Q9ProfileRows.eval_nonneg for .edge true 14 0
  ⟨[(216, -1)], 0⟩,
  -- 429 root lower column 217 · Q9ProfileRows.eval_nonneg for .edge true 14 1
  ⟨[(217, -1)], 0⟩,
  -- 430 root lower column 221 · Q9ProfileRows.eval_nonneg for .edge true 15 1
  ⟨[(221, -1)], 0⟩,
  -- 431 root lower column 226 · Q9ProfileRows.eval_nonneg for .mix 5 1 1
  ⟨[(226, -1)], 0⟩,
  -- 432 root lower column 227 · Q9ProfileRows.eval_nonneg for .mix 5 1 2
  ⟨[(227, -1)], 0⟩,
  -- 433 root lower column 228 · Q9ProfileRows.eval_nonneg for .mix 5 1 3
  ⟨[(228, -1)], 0⟩,
  -- 434 root lower column 229 · Q9ProfileRows.eval_nonneg for .mix 5 1 4
  ⟨[(229, -1)], 0⟩,
  -- 435 root lower column 230 · Q9ProfileRows.eval_nonneg for .mix 5 1 5
  ⟨[(230, -1)], 0⟩,
  -- 436 root lower column 231 · Q9ProfileRows.eval_nonneg for .mix 5 2 1
  ⟨[(231, -1)], 0⟩,
  -- 437 root lower column 232 · Q9ProfileRows.eval_nonneg for .mix 5 2 2
  ⟨[(232, -1)], 0⟩,
  -- 438 root lower column 233 · Q9ProfileRows.eval_nonneg for .mix 5 3 1
  ⟨[(233, -1)], 0⟩,
  -- 439 root lower column 234 · Q9ProfileRows.eval_nonneg for .mix 5 4 1
  ⟨[(234, -1)], 0⟩,
  -- 440 root lower column 235 · Q9ProfileRows.eval_nonneg for .mix 5 5 1
  ⟨[(235, -1)], 0⟩,
  -- 441 root lower column 236 · Q9ProfileRows.eval_nonneg for .mix 6 1 1
  ⟨[(236, -1)], 0⟩,
  -- 442 root lower column 237 · Q9ProfileRows.eval_nonneg for .mix 6 1 2
  ⟨[(237, -1)], 0⟩,
  -- 443 root lower column 238 · Q9ProfileRows.eval_nonneg for .mix 6 1 3
  ⟨[(238, -1)], 0⟩,
  -- 444 root lower column 239 · Q9ProfileRows.eval_nonneg for .mix 6 1 4
  ⟨[(239, -1)], 0⟩,
  -- 445 root lower column 240 · Q9ProfileRows.eval_nonneg for .mix 6 1 5
  ⟨[(240, -1)], 0⟩,
  -- 446 root lower column 241 · Q9ProfileRows.eval_nonneg for .mix 6 2 1
  ⟨[(241, -1)], 0⟩,
  -- 447 root lower column 242 · Q9ProfileRows.eval_nonneg for .mix 6 2 2
  ⟨[(242, -1)], 0⟩,
  -- 448 root lower column 243 · Q9ProfileRows.eval_nonneg for .mix 6 3 1
  ⟨[(243, -1)], 0⟩,
  -- 449 root lower column 244 · Q9ProfileRows.eval_nonneg for .mix 6 4 1
  ⟨[(244, -1)], 0⟩,
  -- 450 root lower column 246 · Q9ProfileRows.eval_nonneg for .mix 7 1 1
  ⟨[(246, -1)], 0⟩,
  -- 451 root lower column 247 · Q9ProfileRows.eval_nonneg for .mix 7 1 2
  ⟨[(247, -1)], 0⟩,
  -- 452 root lower column 248 · Q9ProfileRows.eval_nonneg for .mix 7 1 3
  ⟨[(248, -1)], 0⟩,
  -- 453 root lower column 249 · Q9ProfileRows.eval_nonneg for .mix 7 1 4
  ⟨[(249, -1)], 0⟩,
  -- 454 root lower column 251 · Q9ProfileRows.eval_nonneg for .mix 7 2 1
  ⟨[(251, -1)], 0⟩,
  -- 455 root lower column 252 · Q9ProfileRows.eval_nonneg for .mix 7 2 2
  ⟨[(252, -1)], 0⟩,
  -- 456 root lower column 253 · Q9ProfileRows.eval_nonneg for .mix 7 3 1
  ⟨[(253, -1)], 0⟩,
  -- 457 root lower column 254 · Q9ProfileRows.eval_nonneg for .mix 7 4 1
  ⟨[(254, -1)], 0⟩,
  -- 458 root lower column 255 · Q9ProfileRows.eval_nonneg for .mix 7 5 1
  ⟨[(255, -1)], 0⟩,
  -- 459 root lower column 256 · Q9ProfileRows.eval_nonneg for .mix 9 1 1
  ⟨[(256, -1)], 0⟩,
  -- 460 root lower column 257 · Q9ProfileRows.eval_nonneg for .mix 9 1 2
  ⟨[(257, -1)], 0⟩,
  -- 461 root lower column 258 · Q9ProfileRows.eval_nonneg for .mix 9 1 3
  ⟨[(258, -1)], 0⟩,
  -- 462 root lower column 259 · Q9ProfileRows.eval_nonneg for .mix 9 1 4
  ⟨[(259, -1)], 0⟩,
  -- 463 root lower column 260 · Q9ProfileRows.eval_nonneg for .mix 9 1 5
  ⟨[(260, -1)], 0⟩,
  -- 464 root lower column 261 · Q9ProfileRows.eval_nonneg for .mix 9 2 1
  ⟨[(261, -1)], 0⟩,
  -- 465 root lower column 262 · Q9ProfileRows.eval_nonneg for .mix 9 2 2
  ⟨[(262, -1)], 0⟩,
  -- 466 root lower column 263 · Q9ProfileRows.eval_nonneg for .mix 9 3 1
  ⟨[(263, -1)], 0⟩,
  -- 467 root lower column 264 · Q9ProfileRows.eval_nonneg for .mix 9 4 1
  ⟨[(264, -1)], 0⟩,
  -- 468 root lower column 266 · Q9ProfileRows.eval_nonneg for .mix 10 1 1
  ⟨[(266, -1)], 0⟩,
  -- 469 root lower column 267 · Q9ProfileRows.eval_nonneg for .mix 10 1 2
  ⟨[(267, -1)], 0⟩,
  -- 470 root lower column 268 · Q9ProfileRows.eval_nonneg for .mix 10 1 3
  ⟨[(268, -1)], 0⟩,
  -- 471 root lower column 269 · Q9ProfileRows.eval_nonneg for .mix 10 1 4
  ⟨[(269, -1)], 0⟩,
  -- 472 root lower column 270 · Q9ProfileRows.eval_nonneg for .mix 10 1 5
  ⟨[(270, -1)], 0⟩,
  -- 473 root lower column 271 · Q9ProfileRows.eval_nonneg for .mix 10 2 1
  ⟨[(271, -1)], 0⟩,
  -- 474 root lower column 272 · Q9ProfileRows.eval_nonneg for .mix 10 2 2
  ⟨[(272, -1)], 0⟩,
  -- 475 root lower column 273 · Q9ProfileRows.eval_nonneg for .mix 10 3 1
  ⟨[(273, -1)], 0⟩,
  -- 476 root lower column 274 · Q9ProfileRows.eval_nonneg for .mix 10 4 1
  ⟨[(274, -1)], 0⟩,
  -- 477 root lower column 276 · Q9ProfileRows.eval_nonneg for .mix 11 1 1
  ⟨[(276, -1)], 0⟩,
  -- 478 root lower column 277 · Q9ProfileRows.eval_nonneg for .mix 11 1 2
  ⟨[(277, -1)], 0⟩,
  -- 479 root lower column 278 · Q9ProfileRows.eval_nonneg for .mix 11 1 3
  ⟨[(278, -1)], 0⟩,
  -- 480 root lower column 279 · Q9ProfileRows.eval_nonneg for .mix 11 1 4
  ⟨[(279, -1)], 0⟩,
  -- 481 root lower column 281 · Q9ProfileRows.eval_nonneg for .mix 11 2 1
  ⟨[(281, -1)], 0⟩,
  -- 482 root lower column 282 · Q9ProfileRows.eval_nonneg for .mix 11 2 2
  ⟨[(282, -1)], 0⟩,
  -- 483 root lower column 283 · Q9ProfileRows.eval_nonneg for .mix 11 3 1
  ⟨[(283, -1)], 0⟩,
  -- 484 root lower column 284 · Q9ProfileRows.eval_nonneg for .mix 11 4 1
  ⟨[(284, -1)], 0⟩,
  -- 485 root lower column 285 · Q9ProfileRows.eval_nonneg for .mix 11 5 1
  ⟨[(285, -1)], 0⟩,
  -- 486 root lower column 286 · Q9ProfileRows.eval_nonneg for .mix 12 1 1
  ⟨[(286, -1)], 0⟩,
  -- 487 root lower column 287 · Q9ProfileRows.eval_nonneg for .mix 12 1 2
  ⟨[(287, -1)], 0⟩,
  -- 488 root lower column 288 · Q9ProfileRows.eval_nonneg for .mix 12 1 3
  ⟨[(288, -1)], 0⟩,
  -- 489 root lower column 289 · Q9ProfileRows.eval_nonneg for .mix 12 1 4
  ⟨[(289, -1)], 0⟩,
  -- 490 root lower column 291 · Q9ProfileRows.eval_nonneg for .mix 12 2 1
  ⟨[(291, -1)], 0⟩,
  -- 491 root lower column 292 · Q9ProfileRows.eval_nonneg for .mix 12 2 2
  ⟨[(292, -1)], 0⟩,
  -- 492 root lower column 293 · Q9ProfileRows.eval_nonneg for .mix 12 3 1
  ⟨[(293, -1)], 0⟩,
  -- 493 root lower column 294 · Q9ProfileRows.eval_nonneg for .mix 12 4 1
  ⟨[(294, -1)], 0⟩,
  -- 494 root lower column 296 · Q9ProfileRows.eval_nonneg for .mix 14 1 1
  ⟨[(296, -1)], 0⟩,
  -- 495 root lower column 297 · Q9ProfileRows.eval_nonneg for .mix 14 1 2
  ⟨[(297, -1)], 0⟩,
  -- 496 root lower column 298 · Q9ProfileRows.eval_nonneg for .mix 14 1 3
  ⟨[(298, -1)], 0⟩,
  -- 497 root lower column 299 · Q9ProfileRows.eval_nonneg for .mix 14 1 4
  ⟨[(299, -1)], 0⟩,
  -- 498 root lower column 301 · Q9ProfileRows.eval_nonneg for .mix 14 2 1
  ⟨[(301, -1)], 0⟩,
  -- 499 root lower column 302 · Q9ProfileRows.eval_nonneg for .mix 14 2 2
  ⟨[(302, -1)], 0⟩,
  -- 500 root lower column 303 · Q9ProfileRows.eval_nonneg for .mix 14 3 1
  ⟨[(303, -1)], 0⟩,
  -- 501 root lower column 304 · Q9ProfileRows.eval_nonneg for .mix 14 4 1
  ⟨[(304, -1)], 0⟩,
  -- 502 root lower column 305 · Q9ProfileRows.eval_nonneg for .mix 14 5 1
  ⟨[(305, -1)], 0⟩,
  -- 503 root upper column 13 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 13
  ⟨[(13, 1)], 0⟩,
  -- 504 root upper column 15 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 15
  ⟨[(15, 1)], 0⟩,
  -- 505 root upper column 16 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 0
  ⟨[(16, 1)], 0⟩,
  -- 506 root upper column 17 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 1
  ⟨[(17, 1)], 0⟩,
  -- 507 root upper column 18 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 2
  ⟨[(18, 1)], 0⟩,
  -- 508 root upper column 19 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 3
  ⟨[(19, 1)], 0⟩,
  -- 509 root upper column 20 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 4
  ⟨[(20, 1)], 0⟩,
  -- 510 root upper column 21 · Q9ProfileRows.chosen_upper_mixed for .chosen true 5
  ⟨[(21, 1)], 5⟩,
  -- 511 root upper column 24 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 8
  ⟨[(24, 1)], 0⟩,
  -- 512 root upper column 27 · Q9ProfileRows.chosen_upper_mixed for .chosen true 11
  ⟨[(27, 1)], 5⟩
]

private def node2 : Refutation 313 :=
  (.combination [
    (0, 143928120), (1, 258443136), (2, 184883160), (3, 10508568), (8, 10508568), (10, 10508568),
    (11, 21017136), (12, 31525704), (17, 10508568), (18, 21017136), (21, 10508568), (22, 21017136),
    (27, 10508568), (28, 61152), (29, 61152), (32, 10508568), (37, 10569720), (41, 10569720),
    (50, 10569720), (54, 10508568), (58, 10569720), (64, 10569720), (74, 10569720), (76, 21078288),
    (78, 10508568), (82, 19902232), (83, 9393664), (88, 10508568), (89, 21078288), (93, 19902232),
    (95, 9393664), (96, 1176056), (99, 239190336), (100, 140939316), (102, 22226316), (104, 27480600),
    (105, 27480600), (106, 14599536), (107, 22226316), (108, 36825852), (111, 42080136), (113, 42080136),
    (117, 42268842), (118, 42268842), (119, 22226316), (120, 22226316), (121, 44452632), (122, 49706916),
    (123, 49706916), (127, 49706916), (128, 49706916), (131, 37014558), (133, 5254284), (135, 35546226),
    (136, 14788242), (137, 14788242), (138, 7438074), (139, 7438074), (140, 12692358), (141, 7438074),
    (146, 44452632), (148, 5254284), (149, 54961200), (150, 22226316), (151, 22226316), (154, 5254284),
    (157, 37014558), (159, 35546226), (160, 5254284), (162, 14788242), (165, 14788242), (166, 7438074),
    (167, 7438074), (168, 7438074), (169, 12692358), (174, 44452632), (176, 54961200), (177, 5254284),
    (178, 22226316), (181, 22226316), (185, 5254284), (186, 8065626), (189, 8065626), (190, 8906406),
    (191, 19414974), (192, 19414974), (193, 19414974), (194, 5254284), (195, 5254284), (196, 35546226),
    (198, 47523126), (199, 47523126), (200, 27480600), (203, 27480600), (208, 5254284), (209, 5254284),
    (210, 54961200), (211, 54961200), (212, 54961200), (213, 1361504592), (214, 195391728), (216, 226917432),
    (217, 226917432), (219, 216408864), (221, 216408864), (223, 3109819608), (224, 290152296), (225, 298431210),
    (226, 144097716), (227, 3442755288), (228, 290744496), (229, 338604168), (230, 140939316), (231, 3014018532),
    (232, 321678000), (233, 305869284), (234, 129221568), (235, 216408864), (237, 3109819608), (238, 290152296),
    (239, 298431210), (240, 144097716), (241, 3442755288), (242, 290744496), (243, 338604168), (244, 140939316),
    (245, 3014018532), (246, 321678000), (247, 305869284), (248, 129221568), (249, 3286033863), (250, 323097732),
    (251, 318467631), (252, 152288664), (253, 156702168), (254, 2982492828), (255, 353203704), (256, 321632136),
    (257, 113458716), (258, 156702168), (277, 63051408), (279, 10508568), (288, 21017136), (289, 21017136),
    (292, 42034272), (293, 42034272), (296, 61152), (297, 197400), (298, 258552), (299, 21078288),
    (303, 61152), (304, 197400), (305, 258552), (306, 21078288), (308, 473244), (309, 534396),
    (310, 21078288), (313, 12226536), (315, 33362658), (316, 33362658), (317, 8189580), (318, 24013584),
    (319, 24013584), (321, 7300482), (323, 43426740), (328, 7300482), (329, 43426740), (340, 26759037),
    (344, 23767548), (345, 8790600), (346, 20508348), (347, 6536364), (348, 6536364), (349, 7626780),
    (354, 21017136), (355, 21017136), (359, 21078288), (360, 42095424), (361, 11684624), (362, 21078288),
    (363, 42095424), (367, 21017136), (368, 1114904), (370, 21078288), (371, 11684624), (372, 42095424),
    (373, 21078288), (374, 42095424), (377, 1114904), (378, 21017136), (379, 11684624), (381, 42095424),
    (382, 42095424), (383, 9393664), (384, 10508568), (385, 30410800), (386, 30410800), (387, 1114904),
    (389, 21017136), (390, 21017136), (392, 10508568), (393, 19841080), (394, 19841080), (395, 7626780),
    (410, 7438074), (422, 7438074), (429, 10508568), (430, 19414974), (432, 294066024), (433, 147033012),
    (435, 18966150), (436, 8730372), (437, 148011444), (438, 978432), (439, 1956864), (442, 308476224),
    (443, 154238112), (445, 116981424), (446, 60255888), (447, 158671044), (448, 4432932), (449, 8865864),
    (451, 448147728), (452, 271500012), (453, 94852296), (454, 47426148), (455, 255691296), (456, 79043580),
    (457, 63234864), (460, 294066024), (461, 147033012), (463, 18966150), (464, 8730372), (465, 148011444),
    (466, 978432), (467, 1956864), (469, 308476224), (470, 154238112), (472, 116981424), (473, 60255888),
    (474, 158671044), (475, 4432932), (476, 8865864), (478, 448147728), (479, 271500012), (480, 94852296),
    (481, 47426148), (482, 255691296), (483, 79043580), (484, 63234864), (487, 360138540), (488, 193959573),
    (489, 27780606), (490, 13890303), (491, 189329472), (492, 23150505), (493, 18520404), (495, 605776248),
    (496, 397602828), (497, 189429408), (498, 94714704), (499, 366031260), (500, 157857840), (501, 126286272),
    (504, 161447664), (505, 162623720), (507, 96810588), (508, 45007788), (509, 122195304), (510, 100596540),
    (512, 100596540)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node2_checked : check (⟨[(225, 1)], 11⟩ :: rows) node2 = true :=
  by decide +kernel

private def node12 : Refutation 313 :=
  (.combination [
    (0, 154080480), (1, 140405472), (2, 159748704), (3, 280810944), (5, 134680176), (6, 265192704),
    (7, 140405472), (8, 167557824), (10, 113253120), (11, 45427920), (12, 9050784), (17, 8422992),
    (19, 6514560), (20, 17473776), (21, 26524560), (26, 8422992), (27, 17473776), (30, 8422992),
    (31, 17473776), (34, 627792), (36, 8422992), (41, 9050784), (46, 9050784), (50, 9050784),
    (59, 9050784), (62, 1908432), (63, 10959216), (67, 7142352), (69, 1908432), (73, 7142352),
    (75, 1908432), (81, 1908432), (83, 7142352), (85, 620832), (87, 6514560), (88, 8647104),
    (90, 14944512), (91, 18318720), (92, 9267936), (97, 6514560), (98, 15565344), (102, 15436352),
    (104, 6385568), (105, 128992), (108, 104752332), (110, 3012804), (111, 9582012), (112, 3012804),
    (113, 23258412), (114, 23258412), (115, 14640180), (116, 11627376), (117, 24222192), (120, 37898592),
    (122, 37898592), (123, 2045364), (126, 42817920), (127, 42817920), (128, 14640180), (129, 11627376),
    (130, 24222192), (131, 55412736), (132, 40911396), (133, 3012804), (135, 967440), (136, 43785360),
    (137, 43785360), (138, 11631036), (140, 15465120), (141, 2870304), (144, 15465120), (145, 14501340),
    (146, 17514144), (149, 8757072), (151, 14501340), (154, 17514144), (155, 12594816), (158, 12594816),
    (159, 14501340), (160, 17514144), (162, 12594816), (163, 8757072), (166, 27096156), (168, 27096156),
    (170, 11631036), (171, 14501340), (174, 17514144), (178, 8757072), (182, 3012804), (183, 27096156),
    (185, 27096156), (186, 11631036), (187, 14501340), (190, 17514144), (194, 8757072), (195, 824940),
    (198, 3837744), (201, 22433472), (202, 22433472), (203, 11769876), (204, 8757072), (205, 25189632),
    (207, 52542432), (208, 52542432), (209, 824940), (212, 3837744), (214, 25446276), (216, 39947616),
    (217, 11769876), (218, 8757072), (219, 25189632), (220, 52542432), (221, 52542432), (222, 506359488),
    (223, 60831792), (225, 87984144), (226, 87984144), (228, 70696896), (230, 66854976), (231, 5725296),
    (232, 967591728), (233, 140405472), (234, 148256352), (236, 1143919152), (237, 140405472), (238, 173445984),
    (240, 815409936), (241, 167557824), (242, 148256352), (244, 78305568), (246, 970454376), (247, 134680176),
    (248, 148256352), (250, 1171760436), (251, 144229968), (252, 158944644), (253, 16407864), (254, 903114288),
    (255, 161832528), (256, 148256352), (258, 956118951), (259, 168176916), (260, 132970887), (261, 13676400),
    (262, 26271216), (263, 846324864), (264, 187101504), (265, 107227152), (266, 13676400), (267, 7100592),
    (268, 19170624), (274, 148256352), (275, 24709392), (297, 9865104), (298, 9865104), (301, 34947552),
    (302, 29222256), (308, 18101568), (313, 3183264), (314, 3183264), (315, 18101568), (317, 17687100),
    (318, 2742588), (319, 18101568), (323, 6722664), (324, 19655736), (325, 16793088), (327, 24000864),
    (330, 28634832), (332, 45427920), (334, 18275568), (337, 31497480), (338, 28378824), (349, 25743735),
    (352, 14318628), (353, 46247808), (354, 40503540), (355, 28960560), (356, 12248208), (357, 17973504),
    (359, 967440), (361, 14643840), (362, 3012804), (363, 18101568), (364, 18101568), (365, 8236464),
    (366, 8236464), (368, 18101568), (369, 34947552), (370, 6297408), (371, 18101568), (372, 34947552),
    (376, 16845984), (377, 128992), (378, 1908432), (379, 18101568), (380, 6297408), (381, 31130688),
    (382, 18101568), (383, 31130688), (386, 128992), (387, 13029120), (390, 20003040), (391, 16186176),
    (392, 11804160), (393, 11933152), (394, 28650144), (395, 24833280), (396, 128992), (398, 16845984),
    (399, 13029120), (401, 6168416), (402, 16716992), (403, 12900128), (406, 967440), (411, 4919328),
    (416, 17514144), (417, 2870304), (424, 4919328), (428, 3012804), (430, 1906524), (441, 421216416),
    (442, 301594896), (443, 181973376), (444, 148256352), (446, 280810944), (447, 161189424), (448, 140405472),
    (451, 421216416), (452, 293198352), (453, 165180288), (454, 173445984), (456, 280810944), (457, 152792880),
    (458, 140405472), (460, 335115648), (461, 205134864), (462, 75154080), (464, 167557824), (465, 37577040),
    (469, 404040528), (470, 287281656), (471, 170522784), (472, 148256352), (474, 269360352), (475, 152601480),
    (476, 134680176), (478, 367058448), (479, 252900492), (480, 138742536), (481, 126128916), (483, 239236344),
    (484, 125078388), (485, 111414240), (487, 593025408), (488, 444769056), (489, 296512704), (490, 148256352),
    (491, 431192880), (492, 282936528), (493, 269360352), (494, 107527824), (496, 449825148), (497, 330530661),
    (498, 211236174), (499, 105618087), (500, 295324632), (501, 176030145), (502, 140824116), (504, 346850208),
    (505, 253299456), (506, 159748704), (507, 79874352), (508, 173425104), (509, 79874352), (513, 141938064),
    (514, 114249328), (516, 96267936), (517, 69171780), (518, 112587744), (519, 95140416), (521, 80639076)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node12_checked : check (⟨[(225, 1)], 13⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 30⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(225, -1)], -12⟩ :: rows) node12 = true :=
  by decide +kernel

private def node17 : Refutation 313 :=
  (.combination [
    (0, 15975256932), (1, 14619883296), (3, 4371040356), (5, 13587798712), (6, 2092724388), (7, 7686360036),
    (9, 299016660), (10, 7061798064), (11, 29239766592), (14, 8251596852), (15, 4873340076), (16, 199344440),
    (21, 127405988), (23, 463370576), (24, 662715016), (25, 862059456), (30, 463370576), (31, 662715016),
    (32, 2259382296), (34, 463370576), (35, 662715016), (36, 1743340004), (39, 264026136), (40, 463370576),
    (41, 2259382296), (44, 335964588), (45, 535309028), (47, 2259382296), (48, 1743340004), (49, 417909972),
    (50, 2122762148), (53, 1923417708), (54, 1606719856), (57, 1407375416), (58, 516042292), (60, 1923417708),
    (63, 2122762148), (67, 199344440), (70, 417909972), (71, 199344440), (77, 199344440), (83, 417909972),
    (87, 199344440), (89, 744660400), (91, 545315960), (95, 199344440), (97, 345971520), (100, 1260702692),
    (101, 944004840), (102, 744660400), (106, 154266612), (107, 45077828), (109, 590393788), (111, 1505124960),
    (112, 9447663492), (113, 2808773148), (115, 140810952), (117, 733266804), (118, 2137368744), (119, 140810952),
    (120, 140810952), (121, 281621904), (124, 874077756), (125, 347077461), (126, 1790291283), (130, 3190753188),
    (131, 2137368744), (132, 140810952), (133, 140810952), (134, 281621904), (135, 3190753188), (136, 2100641799),
    (140, 2909131284), (141, 2137368744), (142, 592455852), (144, 2005841484), (145, 1724219580), (148, 1857703920),
    (149, 2175864480), (150, 2457486384), (155, 2316675432), (158, 2316675432), (163, 2457486384), (164, 2175864480),
    (169, 140810952), (170, 140810952), (172, 1046057832), (174, 1996557792), (182, 2137368744), (184, 177537897),
    (185, 177537897), (187, 318348849), (188, 36726945), (189, 1090111389), (190, 2174095689), (198, 2137368744),
    (199, 179306688), (202, 312791028), (205, 413149164), (206, 1958062056), (207, 733266804), (208, 733266804),
    (209, 1186868784), (211, 1466533608), (212, 5328121932), (213, 312791028), (216, 179306688), (218, 242937879),
    (220, 4141253148), (221, 733266804), (222, 733266804), (223, 1053384444), (224, 1466533608), (225, 5046500028),
    (226, 39780756420), (227, 6263451804), (229, 6861485124), (230, 6861485124), (232, 6263451804), (234, 6479267160),
    (236, 92510674542), (237, 14619883296), (238, 16820122644), (240, 107989929160), (241, 13587798712), (242, 16397689788),
    (244, 90907202400), (245, 15217916616), (246, 16820122644), (247, 764435928), (248, 3887216580), (250, 95911283406),
    (251, 8849630172), (252, 9447663492), (253, 4275306756), (254, 96435556959), (255, 9007222116), (256, 10323510039),
    (257, 3584324718), (258, 94266691776), (259, 9447663492), (260, 9447663492), (261, 4275306756), (262, 58049645124),
    (263, 7317264420), (264, 7217722944), (265, 1473112032), (266, 3424416744), (267, 86257715004), (268, 11083611372),
    (269, 10386036576), (270, 3057268848), (271, 2769284040), (272, 2239289520), (277, 897049980), (278, 6279349860),
    (279, 1196066640), (293, 85084654), (297, 1584156816), (304, 679351274), (306, 1196066640), (312, 398688880),
    (317, 52530648), (318, 52530648), (319, 398688880), (327, 420539720), (328, 149508330), (333, 281621904),
    (334, 3536766890), (336, 4137893836), (339, 281621904), (341, 448524990), (342, 1183954062), (345, 133484340),
    (346, 595403572), (349, 133484340), (354, 135233484), (356, 1035688008), (357, 1633721328), (358, 1456183431),
    (359, 1035688008), (360, 838354200), (365, 592455852), (366, 140810952), (367, 398688880), (368, 398688880),
    (369, 398688880), (370, 398688880), (371, 653500856), (372, 2658071176), (373, 2912883152), (374, 2586132724),
    (375, 2142028884), (376, 2396840860), (377, 1325430032), (378, 516042292), (380, 2514194272), (381, 2431866112),
    (382, 129363392), (383, 398688880), (384, 326750428), (385, 1325430032), (386, 398688880), (387, 1325430032),
    (390, 172483816), (391, 926741152), (392, 744660400), (394, 1071410828), (395, 1743340004), (397, 244422268),
    (398, 326750428), (400, 989082668), (401, 398688880), (402, 1071410828), (405, 154266612), (406, 82328160),
    (415, 2035053528), (417, 1442597676), (418, 771762540), (420, 2316675432), (421, 1724219580), (424, 1724219580),
    (425, 1053384444), (426, 177537897), (434, 36726945), (438, 771762540), (442, 905246880), (445, 29239766592),
    (446, 15956410838), (447, 2673055084), (450, 14619883296), (451, 1336527542), (455, 40763396136), (456, 28503600184),
    (457, 16243804232), (458, 16397689788), (460, 27175597424), (461, 14915801472), (462, 13587798712), (464, 47402624220),
    (465, 31346937504), (466, 15291250788), (468, 32949143532), (469, 16893456816), (470, 18495662844), (471, 4806618084),
    (473, 9447663492), (474, 4723831746), (476, 897049980), (478, 4873340076), (479, 149508330), (480, 299016660),
    (482, 12684367476), (483, 7129136217), (484, 1573904958), (485, 3154860603), (487, 7261470078), (488, 1706238819),
    (489, 1838572680), (491, 11241763452), (492, 6069406716), (493, 897049980), (495, 6069406716), (496, 897049980),
    (497, 897049980), (499, 299016660), (500, 16059345132), (501, 10910137792), (502, 5760930452), (503, 3871045860),
    (504, 10215192744), (505, 5065985404), (506, 4371040356), (508, 18929034336), (509, 11600266608), (510, 4271498880),
    (512, 10902691812), (513, 3573924084), (514, 2876349288), (517, 3863574008), (518, 3562052356), (519, 3108856293),
    (520, 7914300300), (521, 7455140499), (522, 8230711716), (523, 10333528872), (525, 3579002064)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node17_checked : check (⟨[(230, 1)], 0⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(225, -1)], -14⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 30⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(225, -1)], -12⟩ :: rows) node17 = true :=
  by decide +kernel

private def node18 : Refutation 313 :=
  (.combination [
    (0, 836711737), (1, 101019000), (3, 105208164), (5, 124922124), (7, 116463000), (9, 826416),
    (10, 105045120), (11, 202038000), (12, 15444000), (14, 88903512), (15, 28534338), (21, 1706742),
    (24, 9136374), (25, 9136374), (28, 19435836), (29, 2094582), (30, 9136374), (31, 9136374),
    (32, 19435836), (33, 9136374), (34, 9136374), (35, 9136374), (36, 19435836), (37, 2094582),
    (39, 9136374), (40, 9136374), (41, 19435836), (42, 9136374), (43, 12006204), (46, 12006204),
    (50, 12006204), (53, 12006204), (54, 12006204), (57, 12006204), (60, 12006204), (63, 12006204),
    (66, 7041792), (67, 7041792), (68, 7041792), (70, 17341254), (78, 6606804), (79, 7041792),
    (82, 6606804), (83, 16699662), (89, 12006204), (91, 12006204), (97, 12006204), (100, 12006204),
    (101, 11799600), (102, 11799600), (104, 206604), (105, 206604), (109, 11799600), (111, 12006204),
    (112, 90251424), (113, 21345012), (114, 7260), (117, 11480772), (118, 4373028), (119, 4373028),
    (120, 4365768), (123, 14299902), (124, 8661642), (126, 8746056), (127, 4365768), (128, 4373028),
    (130, 22961544), (131, 8746056), (132, 4365768), (133, 4373028), (135, 22961544), (136, 8746056),
    (137, 4373028), (138, 4365768), (140, 22961544), (141, 8746056), (142, 7115004), (143, 7107744),
    (148, 8746056), (149, 7107744), (150, 7115004), (155, 7107744), (158, 7115004), (162, 5477916),
    (163, 7115004), (164, 7107744), (168, 7260), (172, 22961544), (178, 7260), (186, 7260),
    (189, 19693404), (191, 7260), (199, 8212632), (202, 11488032), (205, 3268140), (206, 3268140),
    (207, 11488032), (208, 11480772), (209, 22976064), (210, 14520), (211, 22976064), (212, 22976064),
    (213, 11488032), (216, 8212632), (221, 11480772), (222, 11473512), (223, 19693404), (224, 22961544),
    (225, 22961544), (226, 350606808), (227, 50392530), (228, 5550930), (229, 55943460), (230, 54014954),
    (231, 1928506), (232, 55943460), (234, 11951562), (236, 621385802), (237, 124922124), (238, 91249124),
    (239, 11951562), (240, 724305126), (241, 124922124), (242, 117052572), (244, 735485802), (245, 124922124),
    (246, 119774124), (247, 11951562), (248, 51754296), (250, 938962584), (251, 89425008), (252, 90251424),
    (253, 44299296), (254, 899399592), (255, 69083100), (256, 109944828), (257, 21323232), (258, 932034876),
    (259, 88903512), (260, 89019672), (261, 44277516), (262, 732809016), (263, 124922124), (264, 124693740),
    (265, 9856980), (266, 55787328), (267, 731764800), (268, 124715520), (269, 124715520), (270, 9835200),
    (271, 55751028), (272, 29040), (273, 33305580), (274, 5550930), (275, 21734544), (276, 3622424),
    (280, 677823372), (282, 112970562), (283, 1652832), (284, 94490208), (285, 16023840), (303, 5550930),
    (318, 434988), (333, 5512251), (335, 5512251), (336, 11951562), (337, 2725896), (339, 2740416),
    (341, 413208), (342, 29561088), (344, 14520), (345, 3268140), (349, 3282660), (351, 521496),
    (354, 27252990), (355, 27245730), (356, 21501144), (357, 21479364), (358, 21479364), (359, 21501144),
    (361, 18395088), (363, 14520), (364, 14520), (365, 14520), (366, 14520), (371, 22849320),
    (373, 22849320), (374, 12006204), (376, 22849320), (377, 206604), (380, 22849320), (381, 12006204),
    (382, 2094582), (383, 7041792), (384, 1706742), (385, 9136374), (386, 434988), (387, 2529570),
    (388, 7041792), (390, 1706742), (391, 9136374), (392, 12006204), (393, 206604), (394, 20754738),
    (398, 1706742), (400, 11799600), (402, 20548134), (406, 1706742), (418, 14215488), (425, 14215488),
    (438, 19693404), (442, 22961544), (445, 225941124), (446, 146643562), (447, 67346000), (450, 112970562),
    (451, 33673000), (455, 374766372), (456, 269665362), (457, 164564352), (458, 95318028), (460, 249844248),
    (461, 144743238), (462, 124922124), (464, 311516124), (465, 203693562), (466, 95871000), (468, 198545562),
    (469, 90723000), (470, 85575000), (473, 91077840), (474, 45538920), (478, 45952128), (479, 413208),
    (480, 826416), (482, 134473392), (483, 75412884), (484, 16352376), (485, 67298364), (487, 86713524),
    (488, 27653016), (489, 38953656), (490, 12517020), (491, 89948952), (492, 45206796), (493, 464640),
    (495, 45322956), (496, 580800), (497, 696960), (498, 348480), (500, 335338452), (501, 220501692),
    (502, 105664932), (503, 685152), (504, 220273308), (505, 105436548), (506, 105208164), (508, 334805760),
    (509, 219925440), (510, 105045120), (512, 219925440), (513, 105045120), (514, 105045120), (517, 57128592),
    (518, 56900208), (519, 29937852), (520, 52918260), (521, 50989754), (522, 52896480), (523, 108390930),
    (524, 36862285), (525, 61480452), (526, 1253532)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node18_checked : check (⟨[(230, -1)], -1⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(225, -1)], -14⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 30⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(225, -1)], -12⟩ :: rows) node18 = true :=
  by decide +kernel

private def node16 : Refutation 313 :=
  .split 230 0 node17 node18

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node16_checked : check (⟨[(234, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(225, -1)], -14⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 30⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(225, -1)], -12⟩ :: rows) node16 = true :=
  Bool.and_eq_true_iff.mpr ⟨node17_checked, node18_checked⟩

private def node19 : Refutation 313 :=
  (.combination [
    (0, 42391190058), (1, 1938132525), (2, 3532483866), (4, 8863749420), (5, 990859410), (6, 3059759922),
    (8, 1470191088), (9, 3591643536), (13, 7528515342), (14, 4646822526), (15, 240141068), (20, 565148560),
    (22, 120070534), (23, 600352670), (24, 840493738), (29, 360211602), (30, 600352670), (33, 360211602),
    (34, 600352670), (38, 120070534), (39, 360211602), (42, 204936958), (44, 35204110), (49, 445078026),
    (52, 204936958), (53, 445078026), (56, 204936958), (59, 204936958), (62, 445078026), (65, 240141068),
    (66, 480282136), (72, 240141068), (78, 240141068), (84, 240141068), (88, 565148560), (90, 325007492),
    (94, 506450637), (95, 266309569), (100, 325007492), (101, 565148560), (105, 471237881), (107, 231096813),
    (108, 93910679), (111, 9850019541), (112, 2010576720), (114, 135867147), (115, 35212756), (116, 818731692),
    (117, 2478457509), (118, 135867147), (119, 135867147), (120, 271734294), (123, 1875629904), (125, 2614324656),
    (129, 3273649007), (130, 2684750168), (131, 100654391), (132, 100654391), (133, 236521538), (134, 3203223495),
    (135, 2614324656), (138, 35212756), (139, 2966701957), (140, 2649537412), (141, 921031065), (142, 921031065),
    (143, 1669753397), (144, 1327593591), (147, 1513998605), (148, 2112757509), (149, 2454917315), (154, 2283837412),
    (157, 2283837412), (162, 2419704559), (163, 2147970265), (169, 342159806), (171, 775303853), (173, 2342590362),
    (174, 206292659), (177, 206292659), (181, 2272164850), (182, 35212756), (185, 35212756), (186, 271734294),
    (188, 588898839), (189, 2342590362), (190, 171079903), (193, 171079903), (197, 2307377606), (199, 229832853),
    (200, 43427839), (204, 1048564545), (205, 3629321427), (206, 612439033), (207, 612439033), (208, 704878341),
    (210, 1637463384), (211, 5545813857), (213, 78640595), (214, 194620097), (217, 932585043), (219, 4840935516),
    (220, 647651789), (221, 647651789), (222, 588898839), (223, 1637463384), (224, 5274079563), (225, 38979632375),
    (226, 5727457332), (228, 6447880536), (229, 6447880536), (231, 5727457332), (233, 4752434856), (235, 95635875120),
    (236, 8863749420), (237, 17214771486), (239, 88444634325), (240, 8863749420), (241, 16701531777), (243, 90333686040),
    (244, 9584172624), (245, 17109133218), (246, 297276900), (247, 6087668934), (249, 93751321971), (250, 7528515342),
    (251, 10468897518), (252, 3029162127), (253, 94563085554), (254, 7702278000), (255, 10816290942), (256, 2837523495),
    (257, 91988508306), (258, 8248938546), (259, 10363259250), (260, 3134800395), (261, 85353257718), (262, 9223961022),
    (263, 9719736024), (264, 2845738578), (265, 3847893819), (266, 80865920556), (267, 9944384226), (268, 9614097756),
    (269, 2951376846), (271, 3953532087), (276, 825996438), (277, 7819082010), (278, 1440846408), (280, 16022808936),
    (281, 2670468156), (304, 720423204), (305, 720423204), (307, 191638632), (311, 480282136), (316, 57920886),
    (317, 57920886), (318, 480282136), (322, 480282136), (327, 132796971), (328, 4032011652), (332, 342159806),
    (335, 4032011652), (337, 3014311548), (338, 271734294), (340, 2205286632), (341, 2413880463), (342, 1512022131),
    (344, 186405014), (345, 826061472), (348, 115979502), (355, 966688809), (356, 1893404672), (357, 1757537525),
    (358, 1172981468), (360, 414203013), (366, 480282136), (367, 480282136), (368, 480282136), (369, 480282136),
    (370, 890156052), (371, 480282136), (372, 1610579256), (373, 298838991), (374, 480282136), (375, 1610579256),
    (379, 1130297120), (380, 93910679), (382, 480282136), (383, 298838991), (384, 720423204), (385, 480282136),
    (386, 720423204), (389, 93910679), (390, 240141068), (391, 298838991), (393, 1610579256), (394, 720423204),
    (395, 181443145), (396, 275353824), (397, 1311740265), (398, 421584213), (399, 93910679), (401, 1130297120),
    (402, 240141068), (404, 204928312), (405, 1036386441), (406, 146230389), (409, 35212756), (410, 70425512),
    (411, 35212756), (413, 238166520), (414, 1055859297), (416, 1294025817), (417, 246739033), (419, 1398019103),
    (420, 1565760111), (423, 1600972867), (424, 588898839), (427, 70425512), (428, 70425512), (431, 70425512),
    (437, 246739033), (440, 70425512), (441, 433144047), (444, 67832606526), (445, 50617835040), (446, 33403063554),
    (447, 16188292068), (449, 59160495738), (450, 41945724252), (451, 50488384950), (453, 33527440638), (454, 26591248260),
    (455, 13921728135), (456, 1252208010), (457, 678722841), (459, 17727498840), (460, 5057978715), (461, 8863749420),
    (463, 32052422766), (464, 18254877996), (465, 4457333226), (467, 22765527042), (468, 8967982272), (469, 13478631318),
    (470, 4489012494), (472, 10468897518), (473, 5234448759), (475, 4410573264), (477, 5969544303), (478, 735095544),
    (479, 1470191088), (481, 11756740020), (482, 6191853036), (483, 626966052), (484, 5141243952), (486, 6891985515),
    (487, 1327098531), (488, 2027231010), (490, 12746105406), (491, 7029668682), (492, 1313231958), (493, 3267662022),
    (494, 7631967255), (495, 1915530531), (496, 2517829104), (497, 538491348), (499, 16288928754), (500, 10240992780),
    (501, 4193056806), (502, 3469043826), (503, 9910706310), (504, 3862770336), (505, 3532483866), (507, 17036785884),
    (508, 10374064974), (509, 3711344064), (511, 10043778504), (512, 3381057594), (513, 3050771124), (516, 5199973434),
    (517, 1129075490), (518, 3714960768), (519, 9360538180), (520, 8917723983), (521, 9738801578), (522, 12372023473),
    (524, 4879814266)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node19_checked : check (⟨[(234, -1)], -1⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(225, -1)], -14⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 30⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(225, -1)], -12⟩ :: rows) node19 = true :=
  by decide +kernel

private def node15 : Refutation 313 :=
  .split 234 0 node16 node19

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node15_checked : check (⟨[(224, 1)], 28⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(225, -1)], -14⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 30⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(225, -1)], -12⟩ :: rows) node15 = true :=
  Bool.and_eq_true_iff.mpr ⟨node16_checked, node19_checked⟩

private def node20 : Refutation 313 :=
  (.combination [
    (0, 7627050692), (1, 8473094778), (3, 7877976672), (4, 9621786663), (5, 14102078820), (7, 7482043500),
    (8, 17110064583), (9, 7877976672), (10, 7823003634), (12, 6279075186), (13, 2808104220), (14, 532967162),
    (19, 403067578), (21, 403067578), (22, 936034740), (23, 1469001902), (28, 403067578), (29, 936034740),
    (32, 403067578), (33, 936034740), (36, 129899584), (38, 403067578), (43, 532967162), (48, 532967162),
    (52, 532967162), (61, 532967162), (65, 532967162), (69, 532967162), (75, 532967162), (85, 532967162),
    (87, 936034740), (89, 403067578), (93, 917243262), (94, 384276100), (99, 403067578), (100, 936034740),
    (104, 917243262), (106, 384276100), (107, 18791478), (110, 6615310431), (112, 212748841), (113, 236662361),
    (114, 212748841), (115, 1244560493), (116, 1442527079), (117, 1048113155), (118, 835364314), (119, 930983462),
    (120, 32161058), (122, 2292673648), (124, 2490640234), (125, 566540895), (126, 353792054), (128, 2914618668),
    (129, 2914618668), (130, 1015952097), (131, 803203256), (132, 898822404), (133, 2914618668), (134, 2671228017),
    (135, 566540895), (136, 353792054), (138, 2914618668), (139, 2914618668), (140, 409196179), (142, 930983462),
    (143, 32161058), (146, 1380394664), (147, 890768439), (148, 1103517280), (153, 441357237), (156, 654106078),
    (157, 898822404), (160, 1282434288), (161, 890768439), (162, 1103517280), (168, 1142213055), (170, 1591624257),
    (172, 607162765), (173, 692801853), (176, 905550694), (180, 395933172), (184, 212748841), (185, 1142213055),
    (187, 1525824939), (188, 639323823), (189, 692801853), (192, 905550694), (196, 395933172), (197, 68515605),
    (200, 347063764), (203, 1176044888), (204, 1374011474), (205, 764507481), (206, 551758640), (207, 1348233606),
    (209, 2914618668), (210, 3310551840), (211, 134314923), (214, 281264446), (216, 1322994411), (218, 1962318234),
    (219, 764507481), (220, 551758640), (221, 1282434288), (222, 2914618668), (223, 3310551840), (224, 21493188180),
    (225, 3470970966), (227, 5069872452), (228, 5069872452), (230, 4017306954), (232, 4407005706), (234, 61074321900),
    (235, 7877976672), (236, 9287615748), (238, 66905483502), (239, 7877976672), (240, 10120638834), (242, 50254949352),
    (243, 9476878158), (244, 9287615748), (246, 4407005706), (248, 58500756282), (249, 7877976672), (250, 8693715990),
    (251, 197966586), (252, 66217348701), (253, 8488146756), (254, 9283348425), (255, 684747888), (256, 54662003082),
    (257, 9476878158), (258, 8693715990), (259, 197966586), (260, 46744438278), (261, 9087179406), (262, 7018255200),
    (263, 307042314), (264, 1655275920), (265, 40601355576), (266, 10686080892), (267, 7478818671), (270, 1655275920),
    (275, 65154300), (276, 9287615748), (277, 1558795008), (299, 546335988), (300, 546335988), (303, 1872069480),
    (304, 1872069480), (310, 1065934324), (315, 203390028), (316, 203390028), (317, 1065934324), (321, 1065934324),
    (325, 1291859172), (326, 819304172), (327, 555348724), (329, 1011236148), (332, 2252755496), (334, 2808104220),
    (336, 1209202734), (339, 1790833462), (340, 1716576276), (343, 65799318), (345, 153521157), (347, 219320475),
    (354, 357715259), (355, 2681579656), (356, 1988777803), (357, 1661175216), (358, 740320584), (359, 740320584),
    (363, 621945020), (364, 212748841), (365, 1065934324), (366, 1065934324), (367, 519598336), (368, 519598336),
    (370, 1065934324), (371, 1872069480), (372, 551758640), (373, 1065934324), (374, 1872069480), (378, 806135156),
    (379, 18791478), (381, 1065934324), (382, 551758640), (383, 1872069480), (384, 1065934324), (385, 1872069480),
    (388, 18791478), (389, 806135156), (390, 551758640), (392, 1872069480), (393, 1872069480), (394, 514175684),
    (395, 532967162), (396, 1320310840), (397, 1320310840), (398, 18791478), (400, 806135156), (401, 806135156),
    (403, 532967162), (404, 787343678), (405, 787343678), (407, 32161058), (409, 32161058), (413, 654106078),
    (418, 654106078), (426, 456139492), (430, 212748841), (432, 243390651), (436, 383611884), (440, 449411202),
    (443, 23633930016), (444, 16599069764), (445, 9564209512), (446, 9287615748), (448, 15755953344), (449, 8721093092),
    (450, 7877976672), (453, 23633930016), (454, 16321395402), (455, 9008860788), (456, 10120638834), (458, 15755953344),
    (459, 8443418730), (460, 7877976672), (462, 20607630840), (463, 12529217826), (464, 4450804812), (466, 11130752682),
    (467, 3052339668), (468, 1653874524), (471, 22842063672), (472, 16137147730), (473, 9432231788), (474, 8297782818),
    (476, 15162053586), (477, 8457137644), (478, 7482043500), (480, 22725448716), (481, 15843424455), (482, 8961400194),
    (483, 7913852649), (485, 14922049848), (486, 8040025587), (487, 7118650980), (489, 33521910144), (490, 25026160740),
    (491, 16530411336), (492, 8232628518), (493, 24242998572), (494, 15747249168), (495, 14964087000), (496, 5883142014),
    (498, 26033368962), (499, 19322156076), (500, 12610943190), (501, 6206772618), (502, 17253231870), (503, 10542018984),
    (504, 8473094778), (506, 22436456013), (507, 14957637342), (508, 7478818671), (510, 11750375121), (511, 4271556450),
    (512, 1064294229), (515, 7375529052), (516, 5739044610), (518, 5675052630), (519, 4083428373), (520, 6727618128),
    (521, 5779432446), (523, 4942142037)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node20_checked : check (⟨[(224, -1)], -29⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(225, -1)], -14⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 30⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(225, -1)], -12⟩ :: rows) node20 = true :=
  by decide +kernel

private def node14 : Refutation 313 :=
  .split 224 28 node15 node20

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node14_checked : check (⟨[(295, 1)], 0⟩ :: ⟨[(225, -1)], -14⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 30⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(225, -1)], -12⟩ :: rows) node14 = true :=
  Bool.and_eq_true_iff.mpr ⟨node15_checked, node20_checked⟩

private def node21 : Refutation 313 :=
  (.combination [
    (0, 588749751), (2, 36509802), (3, 41233914), (4, 28314687), (6, 12090210), (7, 84265188),
    (8, 13145742), (9, 18370080), (11, 39314880), (12, 24373740), (13, 1686444), (15, 171753),
    (17, 962905), (19, 447646), (21, 2885766), (22, 4572210), (27, 1027569), (28, 2714013),
    (29, 1027569), (30, 951747), (31, 236417), (32, 1922861), (33, 1027569), (36, 2094614),
    (37, 3781058), (38, 4743963), (39, 4668141), (41, 1199322), (42, 2885766), (44, 1027569),
    (45, 1027569), (47, 1686444), (51, 2477596), (54, 791152), (57, 619399), (60, 2649349),
    (63, 1646968), (64, 3333412), (65, 951747), (68, 1162976), (70, 523468), (73, 75822),
    (74, 1954128), (76, 684063), (80, 75822), (82, 855816), (84, 2125881), (85, 1027569),
    (86, 1067045), (87, 1646968), (92, 2925242), (93, 1238798), (98, 1238798), (99, 2029950),
    (103, 1858197), (105, 171753), (107, 267684), (108, 1238798), (109, 57309741), (110, 5376369),
    (112, 257436), (114, 5376369), (115, 5118933), (116, 5118933), (117, 5118933), (118, 514872),
    (121, 10495302), (123, 10237866), (124, 4861497), (125, 4861497), (127, 10237866), (128, 10237866),
    (129, 5118933), (130, 5118933), (131, 514872), (132, 10752738), (133, 10237866), (134, 4861497),
    (135, 4861497), (137, 10237866), (138, 10237866), (139, 257436), (145, 10237866), (148, 257436),
    (150, 514872), (152, 257436), (155, 257436), (159, 7942902), (163, 514872), (164, 514872),
    (167, 514872), (169, 10752738), (172, 257436), (175, 257436), (184, 514872), (186, 8457774),
    (188, 257436), (191, 257436), (196, 3081405), (199, 5376369), (202, 2294964), (203, 2037528),
    (204, 5118933), (205, 5118933), (206, 10752738), (208, 10752738), (209, 10237866), (210, 5376369),
    (213, 3081405), (218, 5118933), (219, 5118933), (220, 8457774), (221, 10752738), (222, 10237866),
    (223, 198811068), (224, 30657582), (226, 32515779), (227, 30142323), (229, 28284126), (231, 33031038),
    (233, 503894961), (234, 44374212), (235, 57309741), (236, 15614235), (237, 479752287), (238, 46747668),
    (239, 66024951), (240, 5118933), (241, 469984071), (242, 52322259), (243, 57309741), (244, 15614235),
    (245, 34373976), (247, 508026831), (248, 42803808), (249, 58082049), (250, 15356799), (251, 482414718),
    (252, 45177264), (253, 66282387), (254, 5376369), (255, 497435589), (256, 50751855), (257, 58082049),
    (258, 15356799), (259, 443714622), (260, 83405274), (261, 73438848), (263, 20733168), (264, 399298590),
    (265, 50464062), (266, 73438848), (269, 16580286), (274, 2400201), (275, 26081271), (276, 4746912),
    (284, 125576784), (286, 20929464), (295, 3716394), (296, 3716394), (297, 4746912), (302, 2685876),
    (309, 3716394), (315, 951747), (316, 4668141), (318, 13629753), (319, 14657322), (320, 2477596),
    (325, 290310), (328, 486606), (331, 10814643), (333, 18936489), (335, 5555421), (338, 12200529),
    (339, 19146066), (340, 6820833), (342, 2294964), (345, 18359712), (346, 2294964), (347, 4152882),
    (353, 9924414), (354, 11525175), (355, 9409155), (356, 7293522), (357, 14864403), (358, 16464777),
    (362, 257436), (364, 3716394), (365, 551786), (367, 1582304), (368, 687012), (369, 4743963),
    (370, 4400457), (372, 6326267), (373, 4400457), (376, 1582304), (377, 4400457), (379, 2477596),
    (380, 4668141), (382, 3429343), (383, 6250445), (384, 3429343), (386, 630557), (388, 2477596),
    (391, 4400457), (392, 3505165), (393, 4743963), (394, 3716394), (395, 3448710), (396, 2477596),
    (397, 1238798), (398, 3848671), (399, 1922861), (402, 1582304), (417, 257436), (435, 7942902),
    (439, 10237866), (442, 70665696), (443, 39784833), (444, 8903970), (445, 26081271), (447, 41905719),
    (448, 11024856), (449, 13145742), (452, 119767272), (453, 77797743), (454, 35828214), (455, 55787085),
    (457, 78138537), (458, 36169008), (459, 36509802), (461, 76139757), (462, 39999672), (463, 3859587),
    (465, 39431733), (466, 3291648), (467, 2723709), (470, 66984228), (471, 36459507), (472, 5934786),
    (473, 27368451), (475, 39537219), (476, 9012498), (477, 12090210), (479, 117994938), (480, 76234986),
    (481, 34475034), (482, 55529649), (484, 78194043), (485, 36434091), (486, 38393148), (487, 3968622),
    (488, 96862203), (489, 60957786), (490, 25053369), (491, 24968250), (492, 61467147), (493, 25562730),
    (494, 26072091), (495, 6033834), (497, 286870500), (498, 213431652), (499, 139992804), (500, 66553956),
    (501, 203465226), (502, 130026378), (503, 120059952), (504, 36654678), (505, 110158272), (506, 55079136),
    (509, 59694210), (510, 4615074), (511, 9230148), (514, 27357438), (515, 13235381), (516, 11295360),
    (517, 30685203), (518, 32801223), (519, 34916856), (520, 35288877), (522, 34203375)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node21_checked : check (⟨[(295, -1)], -1⟩ :: ⟨[(225, -1)], -14⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 30⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(225, -1)], -12⟩ :: rows) node21 = true :=
  by decide +kernel

private def node13 : Refutation 313 :=
  .split 295 0 node14 node21

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node13_checked : check (⟨[(225, -1)], -14⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 30⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(225, -1)], -12⟩ :: rows) node13 = true :=
  Bool.and_eq_true_iff.mpr ⟨node14_checked, node21_checked⟩

private def node11 : Refutation 313 :=
  .split 225 13 node12 node13

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node11_checked : check (⟨[(245, 1)], 0⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 30⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(225, -1)], -12⟩ :: rows) node11 = true :=
  Bool.and_eq_true_iff.mpr ⟨node12_checked, node13_checked⟩

private def node22 : Refutation 313 :=
  (.combination [
    (0, 1816067874), (1, 9228348), (2, 10624682), (4, 747036), (5, 16962624), (6, 43921380),
    (9, 231361760), (10, 125244456), (11, 249012), (18, 14198459), (19, 22377535), (20, 22626547),
    (21, 5480174), (22, 5480174), (23, 5480174), (25, 16648349), (26, 16897361), (27, 16648349),
    (28, 5668870), (29, 16648349), (30, 16897361), (32, 5668870), (34, 16399337), (35, 16648349),
    (36, 16648349), (37, 5668870), (39, 16648349), (40, 16897361), (42, 16648349), (44, 3867138),
    (45, 249012), (49, 249012), (51, 16648349), (58, 249012), (61, 7930064), (62, 8179076),
    (63, 11149044), (64, 11149044), (65, 9347312), (66, 3467992), (69, 3218980), (72, 3467992),
    (75, 3218980), (79, 3218980), (82, 3467992), (84, 1666260), (86, 1417248), (89, 1801732),
    (90, 249012), (92, 1168236), (94, 2969968), (96, 3218980), (97, 3467992), (101, 249012),
    (104, 3218980), (105, 3218980), (107, 236699192), (108, 93356658), (110, 9602135), (112, 16296377),
    (113, 40799187), (114, 9602135), (115, 9602135), (116, 19204270), (119, 25898512), (120, 18430681),
    (121, 31970641), (125, 43568957), (126, 42612541), (127, 9602135), (128, 9602135), (129, 19204270),
    (130, 67097501), (131, 50401322), (135, 42612541), (136, 42612541), (137, 6694242), (139, 30180473),
    (140, 34504747), (143, 33735718), (144, 26316164), (145, 27272580), (150, 41198989), (153, 41198989),
    (158, 27272580), (159, 26316164), (161, 23528544), (165, 11415489), (167, 15927150), (169, 31197052),
    (170, 1813354), (173, 1813354), (174, 7788781), (177, 38985833), (182, 11415489), (184, 16696179),
    (185, 31197052), (186, 1813354), (189, 1813354), (190, 7788781), (193, 38985833), (195, 369227),
    (196, 369227), (199, 769029), (200, 16665604), (201, 41168414), (202, 14483023), (203, 14483023),
    (204, 23715931), (206, 32592754), (207, 82554790), (208, 399802), (211, 399802), (213, 15896575),
    (215, 81598374), (216, 14483023), (217, 14483023), (218, 24484960), (219, 32592754), (220, 81598374),
    (221, 1056865249), (222, 164229155), (224, 181416713), (225, 181416713), (227, 175189503), (229, 181416713),
    (231, 2862009918), (232, 232108796), (233, 318516932), (234, 94093708), (235, 2808078366), (236, 332618090),
    (237, 360296159), (238, 74886609), (239, 2740989259), (240, 232855832), (241, 318516932), (242, 94093708),
    (243, 120886742), (245, 2538166710), (246, 241765736), (247, 242139254), (248, 120509350), (249, 2665288410),
    (250, 241765736), (251, 264810860), (252, 117042014), (253, 2537793192), (254, 242512772), (255, 242139254),
    (256, 120509350), (257, 1874991888), (258, 178570656), (259, 178570656), (260, 89285328), (261, 107910785),
    (262, 2481785670), (263, 242512772), (264, 237898598), (265, 116642212), (266, 80361331), (267, 56444396),
    (273, 41845476), (274, 6974246), (292, 28894942), (301, 28894942), (305, 33503098), (306, 50151447),
    (307, 498024), (314, 498024), (318, 498024), (322, 16026892), (323, 11522562), (328, 956416),
    (329, 64447446), (333, 47052061), (334, 956416), (336, 373518), (337, 15363416), (349, 11561271),
    (350, 11561271), (351, 10869040), (352, 29869952), (353, 28056598), (354, 23642742), (355, 20993129),
    (360, 6694242), (362, 5978198), (363, 5978198), (364, 498024), (365, 498024), (366, 5978198),
    (367, 17146373), (368, 17146373), (369, 14447471), (370, 17146373), (371, 17146373), (372, 10979479),
    (373, 16648349), (375, 16648349), (376, 14198459), (378, 11647068), (379, 3467992), (380, 34563812),
    (381, 11647068), (382, 34563812), (385, 3218980), (386, 34065788), (387, 1666260), (389, 9845336),
    (390, 32762080), (392, 249012), (394, 14447471), (395, 3218980), (396, 1801732), (398, 34065788),
    (400, 249012), (402, 14198459), (410, 16714029), (412, 10019787), (414, 5280690), (415, 41198989),
    (416, 34504747), (419, 10976203), (420, 956416), (433, 4511661), (437, 5280690), (438, 769029),
    (440, 319951556), (441, 159975778), (443, 127460268), (445, 181936468), (446, 21960690), (447, 43921380),
    (450, 991864982), (451, 706455432), (452, 421045882), (453, 210522941), (455, 734133501), (456, 448723951),
    (457, 476402020), (458, 293557148), (459, 354742326), (460, 177371163), (462, 57878728), (463, 215980202),
    (464, 38609039), (465, 77218078), (466, 32549662), (468, 243259808), (469, 122003422), (470, 747036),
    (471, 1120554), (473, 122003422), (474, 747036), (475, 747036), (477, 264810860), (478, 132405430),
    (480, 30726832), (482, 140087138), (483, 7681708), (484, 15363416), (485, 7681708), (486, 245500916),
    (487, 123871012), (488, 2241108), (489, 1120554), (490, 123497494), (491, 1867590), (492, 1494072),
    (495, 178570656), (496, 89285328), (499, 89285328), (503, 251741120), (504, 130484734), (505, 9228348),
    (506, 4614174), (507, 125870560), (508, 4614174), (512, 70546331), (513, 45296633), (514, 62094313),
    (515, 141463977), (516, 143974897), (517, 146734771), (518, 173786143), (520, 85365205)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node22_checked : check (⟨[(245, -1)], -1⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 30⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(225, -1)], -12⟩ :: rows) node22 = true :=
  by decide +kernel

private def node10 : Refutation 313 :=
  .split 245 0 node11 node22

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node10_checked : check (⟨[(304, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 30⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(225, -1)], -12⟩ :: rows) node10 = true :=
  Bool.and_eq_true_iff.mpr ⟨node11_checked, node22_checked⟩

private def node23 : Refutation 313 :=
  (.combination [
    (0, 157754930), (1, 1150344), (3, 805965), (5, 575172), (6, 3417975), (8, 38457189),
    (9, 22490124), (10, 947601), (15, 1777136), (17, 1719259), (18, 3450845), (19, 4398446),
    (24, 2503244), (25, 3450845), (26, 726108), (27, 761517), (28, 2503244), (29, 3450845),
    (30, 682609), (31, 692136), (33, 1555643), (34, 2503244), (35, 726108), (36, 726108),
    (38, 726108), (39, 1673709), (41, 726108), (42, 682609), (44, 947601), (48, 947601),
    (50, 43499), (57, 947601), (60, 783985), (61, 1731586), (62, 761517), (63, 692136),
    (65, 889724), (67, 22468), (71, 889724), (73, 91849), (81, 889724), (83, 1940752),
    (85, 993151), (87, 726108), (89, 1055879), (90, 108278), (95, 993151), (96, 2666860),
    (100, 1055879), (102, 108278), (103, 1610981), (106, 42450336), (107, 16756650), (109, 2654619),
    (111, 2005092), (112, 1802880), (113, 3782668), (114, 3782668), (115, 5309238), (116, 1979788),
    (118, 5787760), (120, 5585548), (121, 1128049), (122, 1128049), (124, 3133141), (125, 3133141),
    (126, 1802880), (127, 1802880), (128, 3329450), (129, 3846080), (130, 3605760), (131, 1128049),
    (132, 1128049), (133, 1979788), (134, 3133141), (135, 3133141), (138, 2654619), (139, 38108),
    (142, 2654619), (145, 2654619), (147, 877043), (149, 38108), (152, 38108), (153, 2616511),
    (155, 164104), (156, 2616511), (160, 2692727), (161, 877043), (164, 2856831), (166, 2856831),
    (169, 202212), (172, 202212), (173, 2452407), (176, 472619), (181, 2856831), (183, 2856831),
    (185, 202212), (188, 202212), (189, 2452407), (192, 472619), (193, 851739), (196, 851739),
    (199, 1153353), (200, 951141), (201, 1802880), (202, 1802880), (203, 5309238), (205, 4010184),
    (206, 3605760), (207, 851739), (210, 851739), (211, 1153353), (213, 989249), (215, 1802880),
    (216, 1802880), (217, 5309238), (218, 4010184), (219, 3605760), (220, 184083549), (221, 28104654),
    (223, 30947457), (224, 30947457), (226, 29999856), (228, 20990725), (230, 302470590), (231, 28258940),
    (232, 29409284), (233, 13841884), (234, 467995243), (235, 41299992), (236, 47797682), (237, 19335053),
    (238, 439689222), (239, 44142795), (240, 42450336), (241, 20362410), (242, 24598250), (244, 442064094),
    (245, 41232588), (246, 43056972), (247, 20160198), (248, 469446690), (249, 41126361), (250, 48163998),
    (251, 19209057), (252, 440695806), (253, 43969164), (254, 43056972), (255, 20160198), (256, 380810085),
    (257, 38832289), (258, 38832289), (259, 16424039), (260, 12558132), (261, 460637386), (262, 49300572),
    (263, 47148155), (265, 22165290), (289, 6520526), (291, 3086632), (295, 1895202), (296, 1895202),
    (299, 2247088), (300, 5333720), (305, 43499), (306, 1895202), (309, 35409), (312, 33972),
    (313, 1837325), (317, 2621310), (318, 19510671), (322, 2552076), (323, 2717172), (324, 14489544),
    (325, 386862), (328, 862758), (330, 4563788), (332, 11019), (335, 1368288), (336, 4872942),
    (351, 4147760), (352, 4658487), (353, 5179947), (354, 1361081), (355, 1736924), (361, 1895202),
    (362, 1895202), (365, 3202386), (366, 2621310), (367, 6175582), (368, 2558582), (369, 2621310),
    (370, 6175582), (372, 43499), (374, 4280380), (375, 1610981), (377, 2621310), (378, 2558582),
    (379, 6059828), (380, 2621310), (381, 6059828), (382, 91849), (383, 22468), (384, 1668858),
    (385, 4222503), (386, 1832474), (388, 5449474), (389, 5333720), (390, 62728), (391, 947601),
    (392, 2855483), (393, 2775138), (394, 884873), (396, 2862136), (397, 2755909), (399, 947601),
    (400, 1943291), (401, 1827537), (405, 1979788), (408, 1777576), (414, 38108), (421, 1979788),
    (439, 29409284), (440, 14704642), (442, 1725516), (444, 14992228), (445, 287586), (446, 575172),
    (449, 47797682), (450, 23898841), (452, 9127576), (454, 25832743), (455, 1933902), (456, 3867804),
    (457, 1237918), (458, 47560770), (459, 25483863), (460, 3406956), (461, 1725516), (462, 23780385),
    (463, 1703478), (467, 43056972), (468, 21528486), (470, 2736576), (472, 21984582), (473, 456096),
    (474, 912192), (476, 48163998), (477, 24081999), (479, 9745884), (481, 26246694), (482, 2164695),
    (483, 4329390), (484, 1621143), (485, 51266700), (486, 28369926), (487, 5473152), (488, 2736576),
    (489, 27457734), (490, 4560960), (491, 3648768), (493, 1863207), (494, 56784922), (495, 34376672),
    (496, 11968422), (497, 5984211), (498, 34376672), (499, 11968422), (500, 11968422), (501, 5984211),
    (502, 188592620), (503, 141444465), (504, 94296310), (505, 47148155), (506, 158802719), (507, 111654564),
    (508, 129012818), (510, 116318288), (511, 9852378), (512, 21070517), (513, 2997678), (514, 14385014),
    (515, 13546079), (516, 15332615), (517, 13765905), (519, 17392484)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node23_checked : check (⟨[(304, -1)], -1⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 30⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(225, -1)], -12⟩ :: rows) node23 = true :=
  by decide +kernel

private def node9 : Refutation 313 :=
  .split 304 0 node10 node23

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node9_checked : check (⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 30⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(225, -1)], -12⟩ :: rows) node9 = true :=
  Bool.and_eq_true_iff.mpr ⟨node10_checked, node23_checked⟩

private def node24 : Refutation 313 :=
  (.combination [
    (0, 734673486801), (1, 6363108674), (2, 10612508772), (3, 13663820880), (4, 22517224992), (7, 68028156924),
    (8, 34879933020), (9, 1032702720), (10, 827539836), (12, 827539836), (16, 5281903136), (17, 5281903136),
    (18, 6314605856), (23, 5076740252), (24, 6109442972), (27, 5076740252), (28, 6109442972), (32, 4871577368),
    (33, 5904280088), (35, 128514600), (37, 4249200416), (38, 5281903136), (44, 4044037532), (45, 5076740252),
    (48, 4044037532), (49, 5076740252), (52, 128514600), (54, 4249200416), (55, 4871577368), (57, 538840368),
    (58, 1032702720), (64, 1237865604), (67, 205162884), (68, 128514600), (70, 1366380204), (73, 205162884),
    (77, 1032702720), (80, 538840368), (81, 538840368), (82, 2065405440), (84, 1032702720), (86, 128514600),
    (88, 2034967014), (89, 1002264294), (91, 364115910), (94, 2399082924), (95, 1366380204), (99, 2604245808),
    (101, 1571543088), (105, 70722579798), (106, 31242984492), (108, 183374844), (109, 210051882), (110, 1244260356),
    (111, 9509792454), (112, 183374844), (113, 183374844), (114, 366749688), (117, 1427635200), (118, 7899172554),
    (119, 1793994744), (123, 11103513312), (124, 10544000928), (127, 183374844), (128, 11076836274), (129, 8588315562),
    (132, 183374844), (133, 10893461430), (134, 9057451620), (135, 1060885512), (137, 8981742288), (138, 8561638524),
    (141, 8981742288), (142, 9439149192), (143, 9859252956), (148, 9832575918), (151, 9832575918), (156, 9649201074),
    (157, 9649201074), (158, 366749688), (163, 1217583318), (165, 1777095702), (167, 9326417610), (168, 1034208474),
    (171, 1034208474), (175, 8475583980), (177, 921476892), (178, 921476892), (180, 652510902), (181, 711425010),
    (182, 2488520712), (183, 10431269346), (185, 452340834), (186, 452340834), (189, 1276497426), (190, 1696601190),
    (191, 9962133288), (192, 112731582), (195, 532835346), (198, 1131528774), (199, 9397060872), (200, 210051882),
    (201, 210051882), (202, 926262072), (204, 2488520712), (205, 19579097292), (206, 322783464), (209, 322783464),
    (212, 118520286), (213, 18901064622), (216, 506158308), (217, 791919522), (218, 19158993528), (219, 316624068642),
    (220, 52182447516), (222, 52797936168), (223, 52797936168), (225, 52592773284), (227, 50725642428), (229, 805779158904),
    (230, 55896044328), (231, 100300338666), (232, 16689409668), (233, 831334486176), (234, 56024558928), (235, 100220307552),
    (236, 20646321360), (237, 791846005191), (238, 98571968469), (239, 100036932708), (240, 21454374798), (241, 3006792882),
    (243, 679670780292), (244, 69265469112), (245, 71220405996), (246, 29326480170), (247, 733689937728), (248, 72127297536),
    (249, 71099180736), (250, 34007415168), (251, 734963404392), (252, 72742786188), (253, 72338655912), (254, 33391926516),
    (255, 64025231952), (256, 13211406792), (257, 11179604784), (260, 711299789748), (261, 75225405696), (262, 71809450476),
    (263, 30780792408), (264, 31242984492), (276, 12567445656), (277, 3823887468), (278, 2731888854), (280, 13211406792),
    (282, 2201901132), (284, 236877571836), (285, 39479595306), (286, 275062266), (289, 1302399612), (290, 30570740526),
    (294, 410325768), (295, 410325768), (297, 4279850982), (299, 1641303072), (305, 14430470931), (307, 14020145163),
    (311, 128514600), (312, 538840368), (320, 1211084334), (321, 2658096144), (326, 420103764), (327, 33145681842),
    (329, 29463832416), (334, 977468442), (338, 420103764), (349, 11062920882), (350, 12712618008), (351, 10940307486),
    (352, 11204280660), (353, 8657961864), (358, 1060885512), (360, 410325768), (361, 410325768), (364, 2065405440),
    (365, 410325768), (366, 2065405440), (367, 235601310), (368, 410325768), (369, 2065405440), (373, 1655079672),
    (375, 10987908640), (376, 410325768), (377, 235601310), (378, 12629211712), (379, 538840368), (380, 12757726312),
    (384, 12218885944), (385, 235601310), (387, 2065405440), (388, 12629211712), (389, 174724458), (391, 1829804130),
    (392, 12393610402), (394, 538840368), (395, 2193920040), (396, 12757726312), (397, 410325768), (398, 774441678),
    (399, 2065405440), (400, 12757726312), (401, 26677038), (403, 210051882), (404, 393426726), (405, 210051882),
    (408, 9255774348), (410, 8194888836), (411, 139408620), (413, 10042627800), (414, 8588315562), (417, 8404940718),
    (418, 139408620), (419, 1131528774), (421, 850833630), (422, 1696601190), (427, 285761214), (431, 139408620),
    (435, 139408620), (437, 420103764), (438, 100930494312), (439, 50465247156), (441, 65661208038), (443, 61723859652),
    (444, 11258612496), (445, 22517224992), (448, 100220307552), (449, 50110153776), (451, 58927664832), (453, 64842069984),
    (454, 14731916208), (455, 29463832416), (456, 14731916208), (457, 271421482044), (458, 192838924134), (459, 114256366224),
    (460, 57128183112), (461, 194303888373), (462, 115721330463), (463, 117186294702), (464, 61523075829), (466, 90490486656),
    (467, 49574029272), (468, 8657571888), (471, 50551497714), (472, 9635040330), (473, 10612508772), (475, 80352231936),
    (476, 43260466368), (477, 6168700800), (478, 3084350400), (480, 42232349568), (481, 5140584000), (482, 4112467200),
    (484, 89003064552), (485, 50056335156), (486, 11109605760), (487, 5554802880), (488, 49652204880), (489, 10705475484),
    (490, 10301345208), (491, 4342412052), (493, 39634220376), (494, 28454615592), (495, 17275010808), (496, 6095406024),
    (497, 26422813584), (498, 15243208800), (499, 13211406792), (501, 102553047456), (502, 61524389388), (503, 20495731320),
    (504, 10247865660), (505, 58108434168), (506, 17079776100), (507, 13663820880), (510, 10750893600), (511, 44597909856),
    (512, 25889180304), (513, 39572157870), (514, 37589795466), (515, 38080719564), (516, 49704717006), (518, 6964185660)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node24_checked : check (⟨[(255, -1)], -1⟩ :: ⟨[(224, 1)], 30⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(225, -1)], -12⟩ :: rows) node24 = true :=
  by decide +kernel

private def node8 : Refutation 313 :=
  .split 255 0 node9 node24

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node8_checked : check (⟨[(224, 1)], 30⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(225, -1)], -12⟩ :: rows) node8 = true :=
  Bool.and_eq_true_iff.mpr ⟨node9_checked, node24_checked⟩

private def node25 : Refutation 313 :=
  (.combination [
    (0, 187005), (1, 178080), (2, 188055), (3, 178080), (6, 145320), (7, 68880),
    (8, 10920), (13, 10920), (15, 10920), (16, 21840), (17, 32760), (22, 10920),
    (23, 21840), (26, 10920), (27, 21840), (32, 10920), (37, 10920), (42, 10920),
    (46, 10920), (55, 10920), (56, 5565), (59, 10920), (63, 10920), (69, 10920),
    (79, 10920), (80, 5565), (81, 21840), (83, 10920), (87, 23695), (88, 12775),
    (93, 16485), (94, 21840), (98, 27405), (100, 16485), (104, 112875), (105, 20475),
    (107, 27195), (109, 30555), (110, 30555), (111, 11025), (112, 27195), (113, 38220),
    (116, 41580), (118, 41580), (122, 57750), (123, 57750), (124, 27195), (125, 27195),
    (126, 54390), (127, 57750), (128, 57750), (132, 57750), (133, 57750), (136, 54390),
    (138, 3360), (140, 54390), (141, 27195), (142, 27195), (145, 3360), (151, 54390),
    (153, 3360), (154, 54390), (155, 27195), (156, 27195), (159, 3360), (162, 54390),
    (164, 54390), (165, 3360), (167, 27195), (170, 27195), (174, 3360), (179, 54390),
    (181, 54390), (182, 3360), (183, 27195), (186, 27195), (190, 3360), (191, 23835),
    (194, 23835), (197, 6720), (198, 6720), (199, 3360), (200, 3360), (201, 54390),
    (203, 61110), (204, 61110), (205, 23835), (208, 23835), (210, 6720), (212, 6720),
    (213, 3360), (214, 3360), (215, 54390), (216, 61110), (217, 61110), (218, 488355),
    (219, 79800), (221, 112560), (222, 112560), (224, 101640), (226, 101640), (228, 1272180),
    (229, 178080), (230, 194460), (232, 1649667), (233, 184578), (234, 221655), (235, 27195),
    (236, 1183140), (237, 210840), (238, 194460), (240, 101640), (242, 1272180), (243, 178080),
    (244, 194460), (246, 1649667), (247, 184578), (248, 221655), (249, 27195), (250, 1183140),
    (251, 210840), (252, 194460), (254, 1196364), (255, 228696), (256, 184380), (257, 3360),
    (258, 30555), (259, 1195740), (260, 243600), (261, 184380), (262, 3360), (263, 30555),
    (293, 21840), (294, 21840), (297, 43680), (298, 43680), (302, 2166), (303, 2166),
    (304, 21840), (309, 2166), (310, 2166), (311, 21840), (313, 5952), (314, 5952),
    (315, 16275), (318, 22260), (319, 15680), (320, 28280), (321, 28280), (323, 36120),
    (324, 36120), (326, 40600), (328, 37353), (333, 40600), (334, 37353), (338, 5176),
    (349, 47145), (350, 3780), (351, 20055), (352, 32865), (353, 32865), (354, 16170),
    (359, 21840), (360, 21840), (364, 21840), (365, 43680), (366, 9065), (367, 21840),
    (368, 43680), (372, 21840), (375, 21840), (376, 9065), (377, 43680), (378, 21840),
    (379, 43680), (383, 21840), (384, 9065), (386, 43680), (387, 43680), (388, 12775),
    (389, 7210), (390, 34615), (391, 34615), (393, 5565), (394, 27405), (395, 27405),
    (396, 5565), (397, 14630), (398, 27405), (399, 27405), (400, 16170), (437, 534240),
    (438, 380380), (439, 226520), (440, 194460), (442, 356160), (443, 202300), (444, 178080),
    (447, 499332), (448, 342225), (449, 185118), (450, 167265), (452, 341949), (453, 184842),
    (454, 184566), (455, 54378), (456, 777840), (457, 583380), (458, 388920), (459, 194460),
    (460, 567000), (461, 372540), (462, 356160), (463, 145320), (465, 534240), (466, 380380),
    (467, 226520), (468, 194460), (470, 356160), (471, 202300), (472, 178080), (474, 499332),
    (475, 342225), (476, 185118), (477, 167265), (479, 341949), (480, 184842), (481, 184566),
    (482, 54378), (483, 777840), (484, 583380), (485, 388920), (486, 194460), (487, 567000),
    (488, 372540), (489, 356160), (490, 145320), (492, 686304), (493, 510460), (494, 334616),
    (495, 177660), (496, 460968), (497, 285124), (498, 235632), (499, 13656), (500, 717360),
    (501, 536340), (502, 355320), (503, 177660), (504, 477120), (505, 296100), (506, 236880),
    (509, 185850), (510, 196980), (512, 115815), (513, 34230), (514, 126735), (515, 123375),
    (517, 123375)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node25_checked : check (⟨[(224, -1)], -31⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(225, -1)], -12⟩ :: rows) node25 = true :=
  by decide +kernel

private def node7 : Refutation 313 :=
  .split 224 30 node8 node25

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node7_checked : check (⟨[(265, 1)], 0⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(225, -1)], -12⟩ :: rows) node7 = true :=
  Bool.and_eq_true_iff.mpr ⟨node8_checked, node25_checked⟩

private def node26 : Refutation 313 :=
  (.combination [
    (0, 192129939438), (1, 87587214), (2, 1223343420), (5, 18564537936), (6, 13766221974), (7, 519104466),
    (8, 182037726), (11, 10531314), (12, 1069802874), (13, 16174986), (15, 1069802874), (16, 1588907340),
    (17, 32047560), (20, 32047560), (21, 700688574), (22, 1219793040), (23, 5190054), (25, 540167094),
    (26, 1059271560), (28, 37237614), (30, 203100354), (31, 722204820), (32, 37237614), (33, 37237614),
    (34, 519104466), (38, 37237614), (40, 32047560), (41, 893408820), (44, 374304354), (45, 1085977860),
    (48, 529635780), (51, 711673506), (54, 903940134), (57, 534825834), (58, 1053930300), (60, 5190054),
    (63, 192569040), (64, 716863560), (70, 519104466), (76, 337066740), (77, 182037726), (80, 1059271560),
    (82, 534977040), (86, 1396338300), (87, 877233834), (92, 545810766), (93, 1069802874), (94, 37237614),
    (97, 920115120), (99, 401010654), (100, 331725480), (103, 22273753254), (104, 9180788502), (106, 346385028),
    (107, 47632302), (108, 2919492606), (109, 1123809984), (110, 237271920), (111, 237271920), (112, 583656948),
    (113, 189639618), (115, 3156764526), (117, 1361081904), (120, 109113108), (121, 3392058600), (122, 3898567818),
    (125, 346385028), (126, 2871860304), (127, 3504550488), (130, 346385028), (131, 3344426298), (132, 3850935516),
    (135, 818951022), (138, 2682220686), (139, 818951022), (140, 472565994), (141, 472565994), (144, 2446926612),
    (147, 47632302), (148, 47632302), (150, 818951022), (152, 2967124908), (153, 1255871442), (154, 424933692),
    (155, 424933692), (158, 2494558914), (159, 886538064), (161, 2234604798), (162, 1446570138), (163, 1728095580),
    (166, 2679493230), (169, 2774757834), (174, 2380740504), (177, 2380740504), (178, 692770056), (180, 623181258),
    (182, 2727125532), (185, 2727125532), (191, 304858962), (192, 304858962), (195, 341655816), (196, 3224351568),
    (197, 1428668946), (198, 651243990), (199, 651243990), (200, 692770056), (202, 6345494430), (203, 2247619968),
    (204, 84429156), (207, 84429156), (209, 5215803954), (211, 991748526), (212, 698876292), (213, 698876292),
    (214, 1129690476), (215, 6345494430), (216, 2247619968), (217, 98705680584), (218, 15355129314), (220, 16430424654),
    (221, 16944036654), (223, 15458892980), (225, 10588407294), (226, 3177814680), (227, 235303460358), (228, 21244764396),
    (229, 23691451236), (230, 10010710488), (231, 241051987398), (232, 21822471516), (233, 24205678812), (234, 10315433934),
    (235, 225175917987), (236, 21949879948), (237, 22664762542), (238, 9711711500), (239, 16960060434), (241, 248565890328),
    (242, 31043465490), (243, 30598026756), (244, 7202009430), (245, 261848283120), (246, 18564537936), (247, 30731926080),
    (248, 7254370944), (249, 255457575084), (250, 19575738156), (251, 30455129850), (252, 7344906336), (253, 227339732532),
    (254, 21742352616), (255, 21700832184), (256, 10788135444), (257, 11134520472), (258, 226481187156), (259, 23331259956),
    (260, 22527040722), (261, 10057191510), (262, 2983090069), (263, 6529421167), (268, 3511968636), (270, 585328106),
    (277, 41704001928), (280, 6950666988), (285, 441895894), (289, 32047560), (293, 1027224000), (296, 3177814680),
    (302, 37237614), (303, 711371094), (306, 4352211558), (307, 4357401612), (310, 674133480), (313, 5190054),
    (314, 1043096574), (318, 1394822862), (320, 840010962), (321, 499621842), (323, 105757849), (325, 1835015130),
    (327, 1787405472), (329, 832273943), (331, 95264604), (333, 8111592096), (334, 7004666430), (341, 1323010248),
    (347, 2671191258), (348, 4219052592), (349, 4260098598), (350, 3879056430), (352, 3193838460), (357, 886538064),
    (358, 706181040), (359, 1059271560), (360, 674133480), (363, 711371094), (364, 3183004734), (366, 1096509174),
    (367, 3215052294), (370, 347900466), (371, 2503681200), (372, 294487866), (373, 1037906520), (374, 679323534),
    (376, 1011049014), (377, 1064461614), (378, 1043096574), (380, 390328134), (381, 331725480), (382, 368963094),
    (385, 3183004734), (386, 1043096574), (387, 679323534), (388, 1005858960), (389, 3183004734), (390, 1005858960),
    (392, 21365040), (393, 2134718106), (396, 53412600), (397, 2171955720), (401, 47632302), (402, 284904222),
    (403, 47632302), (404, 95264604), (406, 126180966), (407, 95264604), (413, 126180966), (419, 2333108202),
    (421, 411244614), (422, 1555683246), (423, 2428372806), (424, 1256930520), (427, 506509218), (428, 1603315548),
    (432, 95264604), (433, 436920420), (434, 436920420), (436, 23691451236), (437, 11845725618), (439, 3670030260),
    (441, 12457397328), (442, 611671710), (443, 1223343420), (446, 24205678812), (447, 12102839406), (449, 3574810944),
    (451, 12698641230), (452, 595801824), (453, 1191603648), (455, 27395137510), (456, 15274360411), (457, 3153583312),
    (458, 3241339542), (459, 15156969062), (460, 3036191963), (461, 2918800614), (462, 392343666), (464, 78894256632),
    (465, 55498239306), (466, 32102221980), (467, 15908214084), (469, 55052800572), (470, 31656783246), (471, 31211344512),
    (472, 14571897882), (473, 30731926080), (474, 15365963040), (476, 16223184192), (478, 19421759088), (479, 4055796048),
    (480, 8111592096), (481, 4055796048), (482, 32211114168), (483, 16105557084), (485, 12253348542), (486, 19980282348),
    (487, 3874725264), (488, 7749450528), (489, 2863525044), (491, 22074516072), (492, 11161819332), (493, 249122592),
    (494, 124561296), (495, 11120298900), (496, 207602160), (497, 166081728), (499, 29765013828), (500, 17295164616),
    (501, 4825315404), (502, 2412657702), (503, 16490945382), (504, 4021096170), (505, 3216876936), (508, 11619032364),
    (509, 4730884585), (510, 6206808180), (511, 13133955018), (512, 11706127392), (513, 13126430300), (514, 6967618644),
    (516, 13382577528)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node26_checked : check (⟨[(265, -1)], -1⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(225, -1)], -12⟩ :: rows) node26 = true :=
  by decide +kernel

private def node6 : Refutation 313 :=
  .split 265 0 node7 node26

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node6_checked : check (⟨[(305, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(225, -1)], -12⟩ :: rows) node6 = true :=
  Bool.and_eq_true_iff.mpr ⟨node7_checked, node26_checked⟩

private def node27 : Refutation 313 :=
  (.combination [
    (0, 565514205), (1, 3487248), (2, 579348), (3, 5024800), (4, 88391068), (5, 51185684),
    (6, 1835584), (7, 165528), (10, 1504528), (11, 4726420), (13, 4560892), (14, 8066532),
    (15, 9902116), (20, 6396476), (21, 8232060), (22, 721008), (23, 802532), (24, 4726420),
    (25, 6562004), (29, 3056364), (30, 4891948), (31, 721008), (32, 389952), (34, 1504528),
    (35, 3340112), (37, 721008), (40, 886536), (42, 949048), (44, 2089210), (48, 467382),
    (50, 165528), (53, 2391064), (56, 1670056), (57, 3505640), (58, 802532), (61, 389952),
    (63, 1033052), (67, 1923682), (69, 165528), (71, 136326), (77, 1894480), (79, 4891948),
    (81, 3056364), (83, 253626), (85, 3807430), (86, 1971846), (91, 1551836), (92, 6650102),
    (93, 878307), (96, 4100199), (98, 2264615), (99, 2715431), (102, 96783712), (103, 42046310),
    (105, 3253554), (107, 1074612), (108, 1488432), (109, 3914346), (110, 3914346), (111, 6507108),
    (112, 3530244), (114, 4988958), (116, 5402778), (117, 660792), (118, 660792), (120, 2149224),
    (121, 2149224), (122, 384102), (123, 384102), (124, 2976864), (125, 2149224), (126, 2976864),
    (127, 660792), (128, 660792), (129, 3530244), (130, 2149224), (131, 2149224), (134, 3667374),
    (135, 690510), (138, 3667374), (139, 413820), (140, 413820), (141, 2839734), (145, 690510),
    (148, 690510), (149, 2025078), (150, 951786), (152, 2976864), (153, 413820), (154, 413820),
    (156, 3530244), (160, 3253554), (161, 1104330), (162, 3253554), (169, 3253554), (172, 827640),
    (173, 1104330), (176, 1104330), (177, 2149224), (179, 2149224), (185, 4357884), (188, 827640),
    (189, 2178942), (192, 2178942), (197, 1074612), (198, 1074612), (199, 6507108), (201, 2149224),
    (202, 2976864), (203, 2178942), (206, 2178942), (211, 1074612), (212, 1074612), (213, 6507108),
    (214, 2149224), (215, 2976864), (216, 417281864), (217, 64191472), (219, 69201640), (220, 67531584),
    (222, 62521416), (223, 3340112), (224, 38534556), (226, 514803834), (227, 45707748), (228, 52682244),
    (229, 21110250), (230, 1027477440), (231, 95126080), (232, 103857184), (233, 43505024), (234, 993798372),
    (235, 101071012), (236, 98025172), (237, 44733500), (238, 50044644), (240, 985065996), (241, 90798664),
    (242, 96783712), (243, 44195534), (244, 1028346462), (245, 94298440), (246, 104395150), (247, 43091204),
    (248, 981259626), (249, 99581260), (250, 96783712), (251, 44195534), (252, 753255396), (253, 80004618),
    (254, 80004618), (255, 30358632), (256, 10940722), (257, 992428323), (258, 97676305), (259, 103320538),
    (260, 42016592), (261, 45270146), (280, 279558408), (282, 46593068), (285, 22671464), (287, 11657960),
    (290, 6680224), (291, 3340112), (292, 6680224), (296, 10020336), (301, 253626), (302, 4061120),
    (305, 412580), (308, 253626), (309, 3730064), (313, 1543243), (315, 5390607), (318, 7498048),
    (319, 6462258), (321, 1696662), (324, 5230872), (326, 7173408), (331, 4196322), (332, 8083812),
    (346, 10402124), (347, 17838206), (348, 17272480), (349, 18028338), (350, 11331018), (351, 10999962),
    (357, 3340112), (361, 13124008), (362, 4061120), (363, 13845016), (364, 3475582), (365, 6933850),
    (366, 13377634), (369, 2619104), (370, 9783896), (371, 2461805), (372, 2772616), (373, 3730064),
    (374, 3144526), (375, 13182904), (376, 6933850), (377, 13046578), (379, 2537580), (380, 2461805),
    (381, 9452840), (382, 2754574), (384, 13124008), (385, 12792952), (386, 585538), (387, 3047343),
    (388, 9566902), (389, 9317370), (392, 6443784), (393, 6112728), (395, 3632881), (396, 6932139),
    (397, 6270027), (401, 3530244), (404, 2839734), (410, 690510), (417, 2425914), (422, 1104330),
    (429, 1104330), (430, 690510), (435, 52682244), (436, 26341122), (438, 10461744), (440, 28084746),
    (441, 1743624), (442, 3487248), (445, 111358144), (446, 58179392), (447, 5000640), (448, 16847136),
    (450, 59737088), (451, 6558336), (452, 8116032), (454, 123699688), (455, 70408016), (456, 17116344),
    (457, 8558172), (458, 67362176), (459, 14070504), (460, 11024664), (463, 96783712), (464, 48391856),
    (466, 8392644), (468, 50180582), (469, 1788726), (470, 3577452), (471, 1169856), (472, 110530504),
    (473, 57310370), (474, 4090236), (475, 18212742), (477, 59323268), (478, 6103134), (479, 8116032),
    (481, 121961644), (482, 69373466), (483, 16785288), (484, 8392644), (485, 66575918), (486, 13987740),
    (487, 11190192), (490, 137866680), (491, 88220694), (492, 38574708), (493, 19287354), (494, 88220694),
    (495, 38574708), (496, 38574708), (497, 19287354), (498, 161182600), (499, 99878654), (500, 38574708),
    (501, 19287354), (502, 105522887), (503, 44218941), (504, 49863174), (505, 36220053), (507, 20213788),
    (508, 58136950), (509, 20849202), (510, 29898144), (511, 33225910), (512, 29898144), (513, 20931486),
    (515, 31034586)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node27_checked : check (⟨[(305, -1)], -1⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(225, -1)], -12⟩ :: rows) node27 = true :=
  by decide +kernel

private def node5 : Refutation 313 :=
  .split 305 0 node6 node27

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node5_checked : check (⟨[(235, 1)], 0⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(225, -1)], -12⟩ :: rows) node5 = true :=
  Bool.and_eq_true_iff.mpr ⟨node6_checked, node27_checked⟩

private def node28 : Refutation 313 :=
  (.combination [
    (0, 674580), (3, 62400), (4, 44124), (5, 684), (6, 228), (12, 4398),
    (13, 4398), (14, 5082), (15, 1212), (16, 1212), (17, 1212), (19, 2730),
    (20, 3414), (22, 220), (23, 2502), (24, 3186), (28, 2046), (29, 2730),
    (33, 2502), (34, 3186), (40, 2046), (41, 2730), (44, 1818), (45, 2502),
    (50, 2274), (51, 2046), (54, 684), (57, 1432), (58, 1212), (59, 1212),
    (60, 2352), (63, 1888), (66, 2580), (69, 1896), (73, 2124), (76, 2352),
    (78, 2580), (80, 1896), (84, 3036), (85, 2352), (90, 1896), (91, 2580),
    (95, 2352), (97, 1668), (98, 456), (101, 69627), (102, 32127), (104, 1296),
    (106, 2430), (107, 9834), (108, 1296), (109, 1296), (110, 2592), (113, 3726),
    (114, 2076), (115, 8541), (119, 14073), (120, 10617), (121, 1296), (122, 1296),
    (123, 2592), (124, 14073), (125, 10617), (129, 14073), (130, 10617), (131, 1134),
    (133, 11805), (134, 9213), (137, 8700), (138, 11643), (139, 11643), (144, 10347),
    (147, 10347), (148, 2592), (152, 11643), (153, 11643), (158, 513), (159, 2079),
    (161, 2430), (163, 8538), (164, 783), (167, 783), (171, 9051), (173, 513),
    (174, 513), (176, 2592), (178, 3456), (179, 9051), (180, 783), (183, 783),
    (187, 9051), (193, 513), (194, 1917), (195, 9834), (196, 1647), (197, 1647),
    (198, 2943), (200, 4860), (201, 23124), (202, 513), (205, 513), (207, 1404),
    (209, 19668), (210, 1647), (211, 1647), (212, 3456), (213, 4860), (214, 23124),
    (215, 318822), (216, 49206), (218, 54210), (219, 54894), (221, 51078), (223, 54894),
    (225, 809928), (226, 104250), (227, 104556), (228, 20322), (229, 852660), (230, 56946),
    (231, 103260), (232, 20754), (233, 819792), (234, 55842), (235, 102084), (236, 19086),
    (237, 33960), (238, 10164), (239, 745788), (240, 70116), (241, 71976), (242, 34638),
    (243, 782250), (244, 70140), (245, 74718), (246, 35070), (247, 745182), (248, 71508),
    (249, 71976), (250, 34638), (251, 736470), (252, 70140), (253, 70140), (254, 35070),
    (255, 37068), (256, 734418), (257, 72192), (258, 71166), (259, 34044), (260, 13536),
    (261, 20244), (267, 8064), (268, 1344), (277, 113496), (278, 18916), (283, 1236),
    (291, 1368), (295, 10164), (296, 15996), (298, 15996), (301, 912), (304, 220),
    (308, 912), (312, 1368), (316, 4578), (317, 4124), (319, 2340), (320, 1746),
    (325, 30876), (327, 29940), (330, 1350), (331, 4578), (332, 684), (339, 2052),
    (341, 582), (345, 4653), (346, 10440), (347, 9828), (348, 8544), (349, 9207),
    (354, 1134), (355, 513), (356, 2124), (357, 2580), (358, 912), (360, 2580),
    (361, 912), (362, 1368), (364, 1368), (365, 1368), (368, 456), (369, 456),
    (370, 456), (372, 2124), (374, 10164), (375, 2580), (376, 10164), (378, 236),
    (379, 456), (380, 9252), (383, 2580), (384, 10164), (385, 912), (386, 1368),
    (387, 1148), (388, 10164), (392, 8796), (396, 8796), (404, 10347), (406, 9213),
    (407, 3456), (409, 10347), (410, 9213), (413, 9213), (414, 3456), (415, 513),
    (427, 351), (431, 864), (432, 513), (434, 296292), (435, 212058), (436, 127824),
    (437, 63912), (439, 212364), (440, 128130), (441, 128436), (442, 64830), (444, 103260),
    (445, 51630), (447, 61752), (449, 67068), (450, 15438), (451, 30876), (452, 15438),
    (453, 106116), (454, 53058), (456, 55848), (457, 69360), (458, 16302), (459, 32604),
    (460, 14934), (462, 71976), (463, 35988), (465, 2700), (467, 36498), (468, 510),
    (469, 1020), (470, 180), (471, 70140), (472, 35070), (474, 13734), (475, 9156),
    (476, 35070), (480, 75972), (481, 39318), (482, 2664), (483, 2700), (484, 39102),
    (485, 2448), (486, 2232), (488, 504), (489, 70140), (490, 35070), (493, 35070),
    (497, 80400), (498, 43278), (499, 6156), (500, 3078), (501, 42252), (502, 5130),
    (503, 4104), (506, 34440), (507, 13416), (508, 18609), (509, 40107), (510, 35535),
    (511, 40767), (512, 47853), (514, 19848)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node28_checked : check (⟨[(235, -1)], -1⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(225, -1)], -12⟩ :: rows) node28 = true :=
  by decide +kernel

private def node4 : Refutation 313 :=
  .split 235 0 node5 node28

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node4_checked : check (⟨[(254, 1)], 0⟩ :: ⟨[(225, -1)], -12⟩ :: rows) node4 = true :=
  Bool.and_eq_true_iff.mpr ⟨node5_checked, node28_checked⟩

private def node29 : Refutation 313 :=
  (.combination [
    (0, 7827852156), (1, 199940830), (2, 1720714176), (3, 1021315146), (4, 46236982), (5, 37722412),
    (7, 32465050), (11, 106553228), (12, 106553228), (13, 152790210), (18, 98038658), (19, 144275640),
    (22, 92781296), (23, 139018278), (27, 84266726), (28, 130503708), (32, 60316246), (33, 106553228),
    (39, 51801676), (40, 98038658), (43, 46544314), (44, 92781296), (49, 38029744), (50, 84266726),
    (53, 46236982), (59, 54751552), (62, 8514570), (65, 60008914), (68, 13771932), (72, 51494344),
    (75, 22286502), (76, 17029140), (77, 92473964), (79, 46236982), (83, 99902798), (84, 53665816),
    (86, 1085736), (89, 78702032), (90, 60008914), (91, 27543864), (94, 114760466), (96, 68523484),
    (100, 1865096322), (101, 860317698), (103, 17070660), (105, 60592464), (106, 366942756), (107, 17070660),
    (108, 17070660), (109, 34141320), (112, 77663124), (113, 289313592), (114, 70944687), (118, 427535220),
    (119, 360258279), (120, 17070660), (121, 17070660), (122, 34141320), (123, 461676540), (124, 360258279),
    (128, 427535220), (129, 360258279), (130, 43521804), (132, 340491612), (133, 340491612), (136, 341470929),
    (137, 366942756), (138, 366942756), (143, 384013416), (146, 384013416), (150, 979317), (151, 366942756),
    (152, 366942756), (153, 34141320), (157, 23755137), (158, 10386183), (160, 78642441), (162, 349872096),
    (164, 6684477), (165, 6684477), (169, 67276941), (170, 373627233), (172, 23755137), (173, 23755137),
    (175, 34141320), (177, 102397578), (178, 373627233), (180, 6684477), (181, 6684477), (185, 67276941),
    (186, 373627233), (187, 18049977), (190, 18049977), (193, 18787350), (194, 348892779), (197, 35120637),
    (199, 53907987), (200, 733885512), (201, 18049977), (204, 18049977), (206, 18787350), (207, 99547713),
    (208, 633358482), (211, 35120637), (212, 53907987), (213, 733885512), (214, 8420907110), (215, 1401054492),
    (217, 1426598202), (218, 1421340840), (220, 1402311546), (221, 10514724), (222, 1253871672), (224, 20802184092),
    (225, 1391102832), (226, 2791718274), (227, 406271784), (228, 22620453363), (229, 1581081234), (230, 3018115887),
    (231, 341635932), (232, 21047328972), (233, 1606624944), (234, 3000065910), (235, 289098288), (236, 248100606),
    (238, 19844139636), (239, 1884968832), (240, 1912319832), (241, 934279116), (242, 20254068549), (243, 1900740918),
    (244, 1930369809), (245, 950370459), (246, 19897018236), (247, 1926907032), (248, 1912319832), (249, 934279116),
    (250, 2928457629), (251, 451706988), (252, 372817173), (253, 68073864), (255, 19705017330), (256, 2039451864),
    (257, 2018793966), (258, 841288404), (259, 860317698), (268, 670124700), (270, 111687450), (271, 43761600),
    (273, 7293600), (275, 315559260), (277, 52593210), (283, 87103158), (285, 773214540), (288, 21029448),
    (289, 17029140), (290, 27543864), (294, 57601836), (301, 204276654), (307, 17236608), (308, 207468),
    (311, 27543864), (315, 41315796), (316, 50551920), (319, 19761588), (320, 985017036), (322, 822056178),
    (324, 958023102), (329, 10940400), (330, 29628891), (344, 139652718), (345, 158511951), (346, 136183929),
    (347, 144740019), (348, 54101229), (353, 43521804), (354, 23755137), (355, 17029140), (356, 6514416),
    (359, 92473964), (360, 17029140), (361, 92473964), (362, 1085736), (363, 27543864), (364, 92473964),
    (366, 17029140), (367, 27543864), (368, 92473964), (370, 247978584), (371, 17029140), (372, 1085736),
    (373, 305580420), (374, 27543864), (375, 305580420), (377, 10514724), (379, 288551280), (380, 1085736),
    (382, 92473964), (383, 305580420), (384, 15943404), (386, 91388228), (387, 304494684), (390, 64930100),
    (391, 278036556), (392, 17029140), (393, 28629600), (394, 92473964), (395, 305580420), (403, 349872096),
    (405, 306350292), (408, 384013416), (409, 340491612), (412, 306350292), (414, 23755137), (426, 979317),
    (430, 979317), (433, 3126780624), (434, 1563390312), (436, 1309050006), (438, 2141949576), (439, 578559264),
    (440, 1157118528), (441, 578559264), (443, 4274509344), (444, 2556052491), (445, 837595638), (446, 2334844023),
    (448, 3035064042), (449, 1316607189), (450, 1795618740), (451, 897809370), (452, 10265673912), (453, 7554706290),
    (454, 4843738668), (455, 2421869334), (456, 9152423910), (457, 6441456288), (458, 8039173908), (460, 6799423788),
    (461, 1934200632), (462, 967100316), (466, 983510916), (467, 16410600), (468, 32821200), (469, 16410600),
    (470, 1900740918), (471, 950370459), (473, 88886673), (474, 59257782), (475, 950370459), (479, 2043604632),
    (480, 1065563916), (481, 87523200), (482, 43761600), (483, 1050976716), (484, 72936000), (485, 58348800),
    (488, 1082825508), (489, 778082199), (490, 473338890), (491, 236669445), (492, 699192384), (493, 394449075),
    (494, 315559260), (496, 3027445440), (497, 1849939878), (498, 672434316), (499, 336217158), (500, 1829281980),
    (501, 651776418), (502, 631118520), (503, 274243464), (505, 300872910), (506, 1204677876), (507, 702143442),
    (508, 1226291619), (509, 1214478321), (510, 1229548827), (511, 1590037899), (513, 159595260)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node29_checked : check (⟨[(254, -1)], -1⟩ :: ⟨[(225, -1)], -12⟩ :: rows) node29 = true :=
  by decide +kernel

private def node3 : Refutation 313 :=
  .split 254 0 node4 node29

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node3_checked : check (⟨[(225, -1)], -12⟩ :: rows) node3 = true :=
  Bool.and_eq_true_iff.mpr ⟨node4_checked, node29_checked⟩

private def certificate : Refutation 313 :=
  .split 225 11 node2 node3

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem checked : check (rows) certificate = true :=
  Bool.and_eq_true_iff.mpr ⟨node2_checked, node3_checked⟩

private theorem no_profile (x : Fin 313 → ℤ) (h : ∀ r ∈ rows, lhs x r ≤ r.rhs) : False :=
  false_of_checked x rows certificate checked h

open D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
open Q9DisconnectedRowCatalogue

def layout : Bool → Finset Q9MonochromaticProfiles.Mask
  | false => {0, 1, 2, 3, 4, 8}
  | true => {13, 15}

private def exposures : List (Bool × Q9MonochromaticProfiles.Mask) := [(false, 1), (false, 2), (false, 3), (false, 4), (false, 8), (true, 13), (true, 15)]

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
  .edgeTarget false 1 2,
  .edgeTarget false 1 3,
  .chosenDegree false 2 false,
  .oppositeDegree false 2 true,
  .edgeTarget false 2 2,
  .edgeTarget false 2 3,
  .chosenDegree false 3 true,
  .chosenDegree false 3 false,
  .oppositeDegree false 3 true,
  .edgeTarget false 3 2,
  .edgeTarget false 3 3,
  .chosenDegree false 4 true,
  .chosenDegree false 4 false,
  .oppositeDegree false 4 true,
  .oppositeDegree false 4 false,
  .edgeTarget false 4 0,
  .edgeTarget false 4 1,
  .edgeTarget false 4 3,
  .chosenDegree false 5 true,
  .chosenDegree false 5 false,
  .oppositeDegree false 5 true,
  .oppositeDegree false 5 false,
  .chosenDegree false 6 true,
  .chosenDegree false 6 false,
  .oppositeDegree false 6 true,
  .oppositeDegree false 6 false,
  .edgeSource false 6 0,
  .edgeSource false 6 3,
  .chosenDegree false 7 true,
  .chosenDegree false 7 false,
  .oppositeDegree false 7 true,
  .oppositeDegree false 7 false,
  .edgeTarget false 7 3,
  .chosenDegree false 8 true,
  .chosenDegree false 8 false,
  .oppositeDegree false 8 true,
  .edgeTarget false 8 0,
  .edgeTarget false 8 1,
  .edgeTarget false 8 2,
  .chosenDegree false 9 true,
  .chosenDegree false 9 false,
  .oppositeDegree false 9 true,
  .oppositeDegree false 9 false,
  .edgeSource false 9 1,
  .edgeTarget false 9 2,
  .chosenDegree false 10 true,
  .chosenDegree false 10 false,
  .oppositeDegree false 10 true,
  .oppositeDegree false 10 false,
  .edgeSource false 10 0,
  .edgeTarget false 10 0,
  .edgeTarget false 10 2,
  .chosenDegree false 11 true,
  .chosenDegree false 11 false,
  .oppositeDegree false 11 true,
  .oppositeDegree false 11 false,
  .edgeTarget false 11 2,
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
  .edgeSource false 13 2,
  .edgeSource false 13 3,
  .chosenDegree false 14 true,
  .oppositeDegree false 14 false,
  .edgeTarget false 14 0,
  .edgeSource false 14 1,
  .edgeSource false 14 3,
  .chosenDegree false 15 true,
  .oppositeDegree false 15 true,
  .oppositeDegree false 15 false,
  .edgeSource false 15 0,
  .edgeSource false 15 2,
  .edgeSource false 15 3,
  .chosenSum true true,
  .oppositeSum true true,
  .freeSum true false,
  .edgeSum true 0 true,
  .edgeSum true 1 false,
  .edgeSum true 2 true,
  .edgeSum true 3 true,
  .chosenDegree true 0 false,
  .oppositeDegree true 0 true,
  .edgeTarget true 0 0,
  .edgeTarget true 0 1,
  .edgeSource true 0 2,
  .edgeTarget true 0 2,
  .edgeSource true 0 3,
  .edgeTarget true 0 3,
  .chosenDegree true 1 false,
  .oppositeDegree true 1 true,
  .edgeTarget true 1 0,
  .edgeSource true 1 2,
  .edgeSource true 1 3,
  .chosenDegree true 2 false,
  .oppositeDegree true 2 true,
  .edgeTarget true 2 0,
  .edgeSource true 2 2,
  .edgeSource true 2 3,
  .chosenDegree true 3 false,
  .oppositeDegree true 3 true,
  .edgeTarget true 3 0,
  .edgeSource true 3 2,
  .edgeSource true 3 3,
  .chosenDegree true 4 true,
  .oppositeDegree true 4 false,
  .edgeSource true 4 0,
  .edgeSource true 4 1,
  .edgeSource true 4 2,
  .edgeTarget true 4 2,
  .edgeSource true 4 3,
  .chosenDegree true 5 true,
  .oppositeDegree true 5 false,
  .edgeTarget true 5 0,
  .edgeSource true 5 1,
  .edgeTarget true 5 2,
  .edgeSource true 5 3,
  .chosenDegree true 6 true,
  .chosenDegree true 6 false,
  .oppositeDegree true 6 true,
  .oppositeDegree true 6 false,
  .edgeSource true 6 0,
  .edgeTarget true 6 0,
  .edgeTarget true 6 2,
  .edgeSource true 6 3,
  .chosenDegree true 7 true,
  .oppositeDegree true 7 false,
  .edgeSource true 7 0,
  .edgeTarget true 7 0,
  .edgeTarget true 7 2,
  .chosenDegree true 8 true,
  .oppositeDegree true 8 true,
  .edgeSource true 8 0,
  .edgeSource true 8 1,
  .edgeSource true 8 2,
  .edgeSource true 8 3,
  .edgeTarget true 8 3,
  .chosenDegree true 9 true,
  .chosenDegree true 9 false,
  .oppositeDegree true 9 true,
  .oppositeDegree true 9 false,
  .edgeTarget true 9 0,
  .edgeSource true 9 1,
  .edgeSource true 9 2,
  .edgeTarget true 9 3,
  .chosenDegree true 10 true,
  .chosenDegree true 10 false,
  .oppositeDegree true 10 true,
  .oppositeDegree true 10 false,
  .edgeSource true 10 0,
  .edgeTarget true 10 1,
  .edgeSource true 10 2,
  .edgeTarget true 10 3,
  .chosenDegree true 11 true,
  .chosenDegree true 11 false,
  .oppositeDegree true 11 true,
  .oppositeDegree true 11 false,
  .edgeTarget true 11 0,
  .edgeSource true 11 1,
  .edgeSource true 11 2,
  .edgeTarget true 11 3,
  .chosenDegree true 12 true,
  .chosenDegree true 12 false,
  .oppositeDegree true 12 true,
  .oppositeDegree true 12 false,
  .edgeSource true 12 0,
  .edgeSource true 12 1,
  .edgeTarget true 12 2,
  .edgeTarget true 12 3,
  .chosenDegree true 13 false,
  .oppositeDegree true 13 true,
  .edgeTarget true 13 0,
  .edgeTarget true 13 1,
  .edgeTarget true 13 2,
  .edgeTarget true 13 3,
  .chosenDegree true 14 true,
  .chosenDegree true 14 false,
  .oppositeDegree true 14 true,
  .oppositeDegree true 14 false,
  .edgeSource true 14 2,
  .edgeTarget true 14 2,
  .edgeSource true 14 3,
  .edgeTarget true 14 3,
  .chosenDegree true 15 false,
  .oppositeDegree true 15 true,
  .edgeTarget true 15 0,
  .edgeTarget true 15 2,
  .edgeTarget true 15 3,
  .directionSum true,
  .totalCap 0,
  .interiorJoint false 0,
  .totalCap 1,
  .totalCap 2,
  .exposedJoint false 2,
  .totalCap 3,
  .exposedJoint false 3,
  .totalCap 4,
  .exposedJoint false 4,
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
  .totalCap 8,
  .exposedJoint false 8,
  .mixedOneHot 9 false,
  .mixedChosen false 9 false,
  .mixedChosen true 9 false,
  .mixedOpposite 9,
  .mixedOneHot 10 false,
  .mixedChosen false 10 false,
  .mixedChosen true 10 false,
  .mixedOpposite 10,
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
  .totalCap 15,
  .exposedJoint true 15,
  .exposureLink false 1 2,
  .exposureCap false 1,
  .exposureLink false 2 2,
  .exposureCap false 2,
  .exposureLink false 3 3,
  .exposureLink false 3 2,
  .exposureCap false 3,
  .exposureLink false 4 0,
  .exposureLink false 4 1,
  .exposureCap false 4,
  .exposureLink false 8 0,
  .exposureLink false 8 2,
  .exposureCap false 8,
  .exposureLink true 13 2,
  .exposureLink true 13 0,
  .exposureLink true 13 3,
  .exposureCap true 13,
  .exposureLink true 15 0,
  .exposureLink true 15 3,
  .exposureCap true 15,
  .midpointBank 4 13 5 0 3,
  .midpointJoint 3 15 7 2 3,
  .midpointJoint 4 13 5 0 3,
  .midpointJoint 8 13 9 0 2,
  .midpointJoint 8 13 12 2 0,
  .edgeOverlap false 1 1,
  .edgeOverlap false 2 0,
  .edgeOverlap false 2 1,
  .edgeOverlap false 3 0,
  .edgeOverlap false 3 1,
  .crossOpposite false 3 2,
  .crossOpposite false 4 0,
  .edgeOverlap false 4 2,
  .edgeOverlap false 8 3,
  .mixedFree false 5,
  .receiver false 5,
  .mixedFiveOpposite false 5,
  .mixedFree false 6,
  .mixedFiveOpposite false 6,
  .mixedFree false 7,
  .receiver false 7,
  .mixedFiveOpposite false 7,
  .mixedFree false 9,
  .mixedFiveOpposite false 9,
  .mixedFree false 10,
  .mixedFiveOpposite false 10,
  .mixedFree false 11,
  .mixedFiveOpposite false 11,
  .mixedFree false 12,
  .mixedFiveOpposite false 12,
  .mixedFree false 14,
  .receiver false 14,
  .mixedFiveFree false 14,
  .oppositeZero false 0,
  .crossOpposite true 13 0,
  .crossOpposite true 13 2,
  .crossOpposite true 13 3,
  .crossOpposite true 15 0,
  .crossOpposite true 15 2,
  .crossOpposite true 15 3,
  .mixedFree true 5,
  .receiver true 5,
  .mixedFiveOpposite true 5,
  .receiver true 6,
  .mixedFree true 7,
  .receiver true 7,
  .mixedFiveOpposite true 7,
  .mixedFree true 9,
  .receiver true 9,
  .receiver true 10,
  .receiver true 11,
  .mixedFiveOpposite true 11,
  .mixedFree true 12,
  .receiver true 12,
  .mixedFree true 14,
  .receiver true 14,
  .mixedFiveOpposite true 14,
  .exposedForeign true 15 0,
  .chosenLowerMixed false 9,
  .chosenLowerMixed true 10,
  .chosenLowerMixed true 12,
  .nonneg (.opposite false 13),
  .nonneg (.opposite false 15),
  .nonneg (.opposite true 0),
  .nonneg (.opposite true 1),
  .nonneg (.opposite true 2),
  .nonneg (.opposite true 3),
  .nonneg (.opposite true 4),
  .nonneg (.opposite true 8),
  .nonneg (.free true 0),
  .nonneg (.free true 1),
  .nonneg (.free true 2),
  .nonneg (.free true 4),
  .nonneg (.free true 8),
  .nonneg (.edge false 1 0),
  .nonneg (.edge false 2 1),
  .nonneg (.edge false 3 0),
  .nonneg (.edge false 3 1),
  .nonneg (.edge false 4 2),
  .nonneg (.edge false 5 0),
  .nonneg (.edge false 5 2),
  .nonneg (.edge false 5 3),
  .nonneg (.edge false 6 1),
  .nonneg (.edge false 6 2),
  .nonneg (.edge false 6 3),
  .nonneg (.edge false 7 0),
  .nonneg (.edge false 7 1),
  .nonneg (.edge false 7 2),
  .nonneg (.edge false 7 3),
  .nonneg (.edge false 8 3),
  .nonneg (.edge false 9 0),
  .nonneg (.edge false 9 2),
  .nonneg (.edge false 9 3),
  .nonneg (.edge false 10 1),
  .nonneg (.edge false 10 3),
  .nonneg (.edge false 11 0),
  .nonneg (.edge false 11 1),
  .nonneg (.edge false 11 2),
  .nonneg (.edge false 11 3),
  .nonneg (.edge false 12 0),
  .nonneg (.edge false 12 1),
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
  .nonneg (.edge false 15 0),
  .nonneg (.edge false 15 1),
  .nonneg (.edge false 15 2),
  .nonneg (.edge false 15 3),
  .nonneg (.edge true 0 1),
  .nonneg (.edge true 1 0),
  .nonneg (.edge true 1 1),
  .nonneg (.edge true 2 1),
  .nonneg (.edge true 3 1),
  .nonneg (.edge true 4 1),
  .nonneg (.edge true 4 2),
  .nonneg (.edge true 5 0),
  .nonneg (.edge true 5 1),
  .nonneg (.edge true 5 2),
  .nonneg (.edge true 5 3),
  .nonneg (.edge true 6 0),
  .nonneg (.edge true 6 1),
  .nonneg (.edge true 6 2),
  .nonneg (.edge true 7 0),
  .nonneg (.edge true 7 1),
  .nonneg (.edge true 7 2),
  .nonneg (.edge true 7 3),
  .nonneg (.edge true 8 1),
  .nonneg (.edge true 8 3),
  .nonneg (.edge true 9 0),
  .nonneg (.edge true 9 1),
  .nonneg (.edge true 9 2),
  .nonneg (.edge true 9 3),
  .nonneg (.edge true 10 1),
  .nonneg (.edge true 10 3),
  .nonneg (.edge true 11 0),
  .nonneg (.edge true 11 1),
  .nonneg (.edge true 11 2),
  .nonneg (.edge true 11 3),
  .nonneg (.edge true 12 0),
  .nonneg (.edge true 12 2),
  .nonneg (.edge true 12 3),
  .nonneg (.edge true 13 1),
  .nonneg (.edge true 14 0),
  .nonneg (.edge true 14 1),
  .nonneg (.edge true 15 1),
  .nonneg (.mix 5 1 1),
  .nonneg (.mix 5 1 2),
  .nonneg (.mix 5 1 3),
  .nonneg (.mix 5 1 4),
  .nonneg (.mix 5 1 5),
  .nonneg (.mix 5 2 1),
  .nonneg (.mix 5 2 2),
  .nonneg (.mix 5 3 1),
  .nonneg (.mix 5 4 1),
  .nonneg (.mix 5 5 1),
  .nonneg (.mix 6 1 1),
  .nonneg (.mix 6 1 2),
  .nonneg (.mix 6 1 3),
  .nonneg (.mix 6 1 4),
  .nonneg (.mix 6 1 5),
  .nonneg (.mix 6 2 1),
  .nonneg (.mix 6 2 2),
  .nonneg (.mix 6 3 1),
  .nonneg (.mix 6 4 1),
  .nonneg (.mix 7 1 1),
  .nonneg (.mix 7 1 2),
  .nonneg (.mix 7 1 3),
  .nonneg (.mix 7 1 4),
  .nonneg (.mix 7 2 1),
  .nonneg (.mix 7 2 2),
  .nonneg (.mix 7 3 1),
  .nonneg (.mix 7 4 1),
  .nonneg (.mix 7 5 1),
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
  .nonneg (.mix 11 1 1),
  .nonneg (.mix 11 1 2),
  .nonneg (.mix 11 1 3),
  .nonneg (.mix 11 1 4),
  .nonneg (.mix 11 2 1),
  .nonneg (.mix 11 2 2),
  .nonneg (.mix 11 3 1),
  .nonneg (.mix 11 4 1),
  .nonneg (.mix 11 5 1),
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
  .nonneg (.mix 14 5 1),
  .chosenZero false 13,
  .chosenZero false 15,
  .chosenZero true 0,
  .chosenZero true 1,
  .chosenZero true 2,
  .chosenZero true 3,
  .chosenZero true 4,
  .chosenUpperMixed true 5,
  .chosenZero true 8,
  .chosenUpperMixed true 11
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

end Q9DisconnectedEightReplay13
