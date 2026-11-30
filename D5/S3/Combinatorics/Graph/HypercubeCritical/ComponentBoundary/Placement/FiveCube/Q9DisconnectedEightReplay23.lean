/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9DisconnectedEightReplay23
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact integer refutation for a disconnected eight-pure representative. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9IntegerProfileReplay
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9DisconnectedRowCatalogue

-- Generated from disconnected-exact.jsonl line 23 by generate.py.
-- Pure false masks [0, 1, 2, 4, 8] and pure true masks [7, 11, 15].
-- Row comments name the source and its explicit colour, mask and axis arguments.
-- Lean checks the annotations against the exact sparse rows and layout.

/-! Verified row and integer certificates for a transverse orbit representative. -/

set_option autoImplicit false

namespace Q9DisconnectedEightReplay23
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
  -- 16 matrix[25] lower · Q9ProfileRows.chosen_degree(false, 1) [equality, right ≤ left]
  ⟨[(1, -3), (65, 1), (100, 1), (101, 1), (102, 1), (103, 1)], 0⟩,
  -- 17 matrix[25] upper · Q9ProfileRows.chosen_degree(false, 1) [equality, left ≤ right]
  ⟨[(1, 3), (65, -1), (100, -1), (101, -1), (102, -1), (103, -1)], 0⟩,
  -- 18 matrix[26] lower · Q9ProfileRows.opposite_degree(false, 1) [equality, right ≤ left]
  ⟨[(33, -3), (65, 1), (96, 1), (109, 1), (118, 1), (135, 1)], 0⟩,
  -- 19 matrix[26] upper · Q9ProfileRows.opposite_degree(false, 1) [equality, left ≤ right]
  ⟨[(33, 3), (65, -1), (96, -1), (109, -1), (118, -1), (135, -1)], 0⟩,
  -- 20 matrix[32] upper · Q9ProfileRows.edge_target(false, 1, 1)
  ⟨[(35, -1), (101, 1)], 0⟩,
  -- 21 matrix[36] upper · Q9ProfileRows.edge_target(false, 1, 2)
  ⟨[(37, -1), (102, 1)], 0⟩,
  -- 22 matrix[40] upper · Q9ProfileRows.edge_target(false, 1, 3)
  ⟨[(41, -1), (103, 1)], 0⟩,
  -- 23 matrix[43] lower · Q9ProfileRows.chosen_degree(false, 2) [equality, right ≤ left]
  ⟨[(2, -3), (66, 1), (104, 1), (105, 1), (106, 1), (107, 1)], 0⟩,
  -- 24 matrix[43] upper · Q9ProfileRows.chosen_degree(false, 2) [equality, left ≤ right]
  ⟨[(2, 3), (66, -1), (104, -1), (105, -1), (106, -1), (107, -1)], 0⟩,
  -- 25 matrix[44] lower · Q9ProfileRows.opposite_degree(false, 2) [equality, right ≤ left]
  ⟨[(34, -3), (66, 1), (97, 1), (108, 1), (122, 1), (139, 1)], 0⟩,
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
  -- 33 matrix[67] upper · Q9ProfileRows.edge_source(false, 3, 1)
  ⟨[(3, -1), (109, 1)], 0⟩,
  -- 34 matrix[72] upper · Q9ProfileRows.edge_target(false, 3, 2)
  ⟨[(39, -1), (110, 1)], 0⟩,
  -- 35 matrix[76] upper · Q9ProfileRows.edge_target(false, 3, 3)
  ⟨[(43, -1), (111, 1)], 0⟩,
  -- 36 matrix[79] lower · Q9ProfileRows.chosen_degree(false, 4) [equality, right ≤ left]
  ⟨[(4, -3), (68, 1), (112, 1), (113, 1), (114, 1), (115, 1)], 0⟩,
  -- 37 matrix[79] upper · Q9ProfileRows.chosen_degree(false, 4) [equality, left ≤ right]
  ⟨[(4, 3), (68, -1), (112, -1), (113, -1), (114, -1), (115, -1)], 0⟩,
  -- 38 matrix[80] lower · Q9ProfileRows.opposite_degree(false, 4) [equality, right ≤ left]
  ⟨[(36, -3), (68, 1), (98, 1), (116, 1), (121, 1), (147, 1)], 0⟩,
  -- 39 matrix[80] upper · Q9ProfileRows.opposite_degree(false, 4) [equality, left ≤ right]
  ⟨[(36, 3), (68, -1), (98, -1), (116, -1), (121, -1), (147, -1)], 0⟩,
  -- 40 matrix[82] upper · Q9ProfileRows.edge_target(false, 4, 0)
  ⟨[(37, -1), (112, 1)], 0⟩,
  -- 41 matrix[86] upper · Q9ProfileRows.edge_target(false, 4, 1)
  ⟨[(38, -1), (113, 1)], 0⟩,
  -- 42 matrix[94] upper · Q9ProfileRows.edge_target(false, 4, 3)
  ⟨[(44, -1), (115, 1)], 0⟩,
  -- 43 matrix[97] lower · Q9ProfileRows.chosen_degree(false, 5) [equality, right ≤ left]
  ⟨[(5, -3), (69, 1), (116, 1), (117, 1), (118, 1), (119, 1)], 0⟩,
  -- 44 matrix[98] lower · Q9ProfileRows.opposite_degree(false, 5) [equality, right ≤ left]
  ⟨[(37, -3), (69, 1), (102, 1), (112, 1), (125, 1), (151, 1)], 0⟩,
  -- 45 matrix[98] upper · Q9ProfileRows.opposite_degree(false, 5) [equality, left ≤ right]
  ⟨[(37, 3), (69, -1), (102, -1), (112, -1), (125, -1), (151, -1)], 0⟩,
  -- 46 matrix[104] upper · Q9ProfileRows.edge_target(false, 5, 1)
  ⟨[(39, -1), (117, 1)], 0⟩,
  -- 47 matrix[115] lower · Q9ProfileRows.chosen_degree(false, 6) [equality, right ≤ left]
  ⟨[(6, -3), (70, 1), (120, 1), (121, 1), (122, 1), (123, 1)], 0⟩,
  -- 48 matrix[115] upper · Q9ProfileRows.chosen_degree(false, 6) [equality, left ≤ right]
  ⟨[(6, 3), (70, -1), (120, -1), (121, -1), (122, -1), (123, -1)], 0⟩,
  -- 49 matrix[116] lower · Q9ProfileRows.opposite_degree(false, 6) [equality, right ≤ left]
  ⟨[(38, -3), (70, 1), (106, 1), (113, 1), (124, 1), (155, 1)], 0⟩,
  -- 50 matrix[116] upper · Q9ProfileRows.opposite_degree(false, 6) [equality, left ≤ right]
  ⟨[(38, 3), (70, -1), (106, -1), (113, -1), (124, -1), (155, -1)], 0⟩,
  -- 51 matrix[118] upper · Q9ProfileRows.edge_target(false, 6, 0)
  ⟨[(39, -1), (120, 1)], 0⟩,
  -- 52 matrix[130] upper · Q9ProfileRows.edge_target(false, 6, 3)
  ⟨[(46, -1), (123, 1)], 0⟩,
  -- 53 matrix[133] lower · Q9ProfileRows.chosen_degree(false, 7) [equality, right ≤ left]
  ⟨[(7, -3), (71, 1), (124, 1), (125, 1), (126, 1), (127, 1)], 0⟩,
  -- 54 matrix[133] upper · Q9ProfileRows.chosen_degree(false, 7) [equality, left ≤ right]
  ⟨[(7, 3), (71, -1), (124, -1), (125, -1), (126, -1), (127, -1)], 0⟩,
  -- 55 matrix[134] lower · Q9ProfileRows.opposite_degree(false, 7) [equality, right ≤ left]
  ⟨[(39, -3), (71, 1), (110, 1), (117, 1), (120, 1), (159, 1)], 0⟩,
  -- 56 matrix[134] upper · Q9ProfileRows.opposite_degree(false, 7) [equality, left ≤ right]
  ⟨[(39, 3), (71, -1), (110, -1), (117, -1), (120, -1), (159, -1)], 0⟩,
  -- 57 matrix[135] upper · Q9ProfileRows.edge_source(false, 7, 0)
  ⟨[(7, -1), (124, 1)], 0⟩,
  -- 58 matrix[139] upper · Q9ProfileRows.edge_source(false, 7, 1)
  ⟨[(7, -1), (125, 1)], 0⟩,
  -- 59 matrix[143] upper · Q9ProfileRows.edge_source(false, 7, 2)
  ⟨[(7, -1), (126, 1)], 0⟩,
  -- 60 matrix[151] lower · Q9ProfileRows.chosen_degree(false, 8) [equality, right ≤ left]
  ⟨[(8, -3), (72, 1), (128, 1), (129, 1), (130, 1), (131, 1)], 0⟩,
  -- 61 matrix[151] upper · Q9ProfileRows.chosen_degree(false, 8) [equality, left ≤ right]
  ⟨[(8, 3), (72, -1), (128, -1), (129, -1), (130, -1), (131, -1)], 0⟩,
  -- 62 matrix[152] lower · Q9ProfileRows.opposite_degree(false, 8) [equality, right ≤ left]
  ⟨[(40, -3), (72, 1), (99, 1), (132, 1), (137, 1), (146, 1)], 0⟩,
  -- 63 matrix[152] upper · Q9ProfileRows.opposite_degree(false, 8) [equality, left ≤ right]
  ⟨[(40, 3), (72, -1), (99, -1), (132, -1), (137, -1), (146, -1)], 0⟩,
  -- 64 matrix[154] upper · Q9ProfileRows.edge_target(false, 8, 0)
  ⟨[(41, -1), (128, 1)], 0⟩,
  -- 65 matrix[158] upper · Q9ProfileRows.edge_target(false, 8, 1)
  ⟨[(42, -1), (129, 1)], 0⟩,
  -- 66 matrix[162] upper · Q9ProfileRows.edge_target(false, 8, 2)
  ⟨[(44, -1), (130, 1)], 0⟩,
  -- 67 matrix[169] lower · Q9ProfileRows.chosen_degree(false, 9) [equality, right ≤ left]
  ⟨[(9, -3), (73, 1), (132, 1), (133, 1), (134, 1), (135, 1)], 0⟩,
  -- 68 matrix[169] upper · Q9ProfileRows.chosen_degree(false, 9) [equality, left ≤ right]
  ⟨[(9, 3), (73, -1), (132, -1), (133, -1), (134, -1), (135, -1)], 0⟩,
  -- 69 matrix[170] lower · Q9ProfileRows.opposite_degree(false, 9) [equality, right ≤ left]
  ⟨[(41, -3), (73, 1), (103, 1), (128, 1), (141, 1), (150, 1)], 0⟩,
  -- 70 matrix[170] upper · Q9ProfileRows.opposite_degree(false, 9) [equality, left ≤ right]
  ⟨[(41, 3), (73, -1), (103, -1), (128, -1), (141, -1), (150, -1)], 0⟩,
  -- 71 matrix[176] upper · Q9ProfileRows.edge_target(false, 9, 1)
  ⟨[(43, -1), (133, 1)], 0⟩,
  -- 72 matrix[179] upper · Q9ProfileRows.edge_source(false, 9, 2)
  ⟨[(9, -1), (134, 1)], 0⟩,
  -- 73 matrix[180] upper · Q9ProfileRows.edge_target(false, 9, 2)
  ⟨[(45, -1), (134, 1)], 0⟩,
  -- 74 matrix[187] lower · Q9ProfileRows.chosen_degree(false, 10) [equality, right ≤ left]
  ⟨[(10, -3), (74, 1), (136, 1), (137, 1), (138, 1), (139, 1)], 0⟩,
  -- 75 matrix[187] upper · Q9ProfileRows.chosen_degree(false, 10) [equality, left ≤ right]
  ⟨[(10, 3), (74, -1), (136, -1), (137, -1), (138, -1), (139, -1)], 0⟩,
  -- 76 matrix[188] lower · Q9ProfileRows.opposite_degree(false, 10) [equality, right ≤ left]
  ⟨[(42, -3), (74, 1), (107, 1), (129, 1), (140, 1), (154, 1)], 0⟩,
  -- 77 matrix[188] upper · Q9ProfileRows.opposite_degree(false, 10) [equality, left ≤ right]
  ⟨[(42, 3), (74, -1), (107, -1), (129, -1), (140, -1), (154, -1)], 0⟩,
  -- 78 matrix[190] upper · Q9ProfileRows.edge_target(false, 10, 0)
  ⟨[(43, -1), (136, 1)], 0⟩,
  -- 79 matrix[193] upper · Q9ProfileRows.edge_source(false, 10, 1)
  ⟨[(10, -1), (137, 1)], 0⟩,
  -- 80 matrix[197] upper · Q9ProfileRows.edge_source(false, 10, 2)
  ⟨[(10, -1), (138, 1)], 0⟩,
  -- 81 matrix[198] upper · Q9ProfileRows.edge_target(false, 10, 2)
  ⟨[(46, -1), (138, 1)], 0⟩,
  -- 82 matrix[205] lower · Q9ProfileRows.chosen_degree(false, 11) [equality, right ≤ left]
  ⟨[(11, -3), (75, 1), (140, 1), (141, 1), (142, 1), (143, 1)], 0⟩,
  -- 83 matrix[206] lower · Q9ProfileRows.opposite_degree(false, 11) [equality, right ≤ left]
  ⟨[(43, -3), (75, 1), (111, 1), (133, 1), (136, 1), (158, 1)], 0⟩,
  -- 84 matrix[206] upper · Q9ProfileRows.opposite_degree(false, 11) [equality, left ≤ right]
  ⟨[(43, 3), (75, -1), (111, -1), (133, -1), (136, -1), (158, -1)], 0⟩,
  -- 85 matrix[207] upper · Q9ProfileRows.edge_source(false, 11, 0)
  ⟨[(11, -1), (140, 1)], 0⟩,
  -- 86 matrix[211] upper · Q9ProfileRows.edge_source(false, 11, 1)
  ⟨[(11, -1), (141, 1)], 0⟩,
  -- 87 matrix[219] upper · Q9ProfileRows.edge_source(false, 11, 3)
  ⟨[(11, -1), (143, 1)], 0⟩,
  -- 88 matrix[223] lower · Q9ProfileRows.chosen_degree(false, 12) [equality, right ≤ left]
  ⟨[(12, -3), (76, 1), (144, 1), (145, 1), (146, 1), (147, 1)], 0⟩,
  -- 89 matrix[224] lower · Q9ProfileRows.opposite_degree(false, 12) [equality, right ≤ left]
  ⟨[(44, -3), (76, 1), (115, 1), (130, 1), (148, 1), (153, 1)], 0⟩,
  -- 90 matrix[224] upper · Q9ProfileRows.opposite_degree(false, 12) [equality, left ≤ right]
  ⟨[(44, 3), (76, -1), (115, -1), (130, -1), (148, -1), (153, -1)], 0⟩,
  -- 91 matrix[225] upper · Q9ProfileRows.edge_source(false, 12, 0)
  ⟨[(12, -1), (144, 1)], 0⟩,
  -- 92 matrix[226] upper · Q9ProfileRows.edge_target(false, 12, 0)
  ⟨[(45, -1), (144, 1)], 0⟩,
  -- 93 matrix[229] upper · Q9ProfileRows.edge_source(false, 12, 1)
  ⟨[(12, -1), (145, 1)], 0⟩,
  -- 94 matrix[230] upper · Q9ProfileRows.edge_target(false, 12, 1)
  ⟨[(46, -1), (145, 1)], 0⟩,
  -- 95 matrix[241] lower · Q9ProfileRows.chosen_degree(false, 13) [equality, right ≤ left]
  ⟨[(13, -3), (77, 1), (148, 1), (149, 1), (150, 1), (151, 1)], 0⟩,
  -- 96 matrix[241] upper · Q9ProfileRows.chosen_degree(false, 13) [equality, left ≤ right]
  ⟨[(13, 3), (77, -1), (148, -1), (149, -1), (150, -1), (151, -1)], 0⟩,
  -- 97 matrix[242] upper · Q9ProfileRows.opposite_degree(false, 13) [equality, left ≤ right]
  ⟨[(45, 3), (77, -1), (119, -1), (134, -1), (144, -1), (157, -1)], 0⟩,
  -- 98 matrix[248] upper · Q9ProfileRows.edge_target(false, 13, 1)
  ⟨[(47, -1), (149, 1)], 0⟩,
  -- 99 matrix[255] upper · Q9ProfileRows.edge_source(false, 13, 3)
  ⟨[(13, -1), (151, 1)], 0⟩,
  -- 100 matrix[259] lower · Q9ProfileRows.chosen_degree(false, 14) [equality, right ≤ left]
  ⟨[(14, -3), (78, 1), (152, 1), (153, 1), (154, 1), (155, 1)], 0⟩,
  -- 101 matrix[259] upper · Q9ProfileRows.chosen_degree(false, 14) [equality, left ≤ right]
  ⟨[(14, 3), (78, -1), (152, -1), (153, -1), (154, -1), (155, -1)], 0⟩,
  -- 102 matrix[260] lower · Q9ProfileRows.opposite_degree(false, 14) [equality, right ≤ left]
  ⟨[(46, -3), (78, 1), (123, 1), (138, 1), (145, 1), (156, 1)], 0⟩,
  -- 103 matrix[260] upper · Q9ProfileRows.opposite_degree(false, 14) [equality, left ≤ right]
  ⟨[(46, 3), (78, -1), (123, -1), (138, -1), (145, -1), (156, -1)], 0⟩,
  -- 104 matrix[262] upper · Q9ProfileRows.edge_target(false, 14, 0)
  ⟨[(47, -1), (152, 1)], 0⟩,
  -- 105 matrix[265] upper · Q9ProfileRows.edge_source(false, 14, 1)
  ⟨[(14, -1), (153, 1)], 0⟩,
  -- 106 matrix[273] upper · Q9ProfileRows.edge_source(false, 14, 3)
  ⟨[(14, -1), (155, 1)], 0⟩,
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
  -- 112 matrix[283] upper · Q9ProfileRows.edge_source(false, 15, 1)
  ⟨[(15, -1), (157, 1)], 0⟩,
  -- 113 matrix[287] upper · Q9ProfileRows.edge_source(false, 15, 2)
  ⟨[(15, -1), (158, 1)], 0⟩,
  -- 114 matrix[295] lower · Q9ProfileRows.chosen_sum(true) [equality, right ≤ left]
  ⟨[(16, -1), (17, -1), (18, -1), (19, -1), (20, -1), (21, -1), (22, -1), (23, -1), (24, -1), (25, -1), (26, -1), (27, -1), (28, -1), (29, -1), (30, -1), (31, -1), (225, 3)], 0⟩,
  -- 115 matrix[296] lower · Q9ProfileRows.opposite_sum(true) [equality, right ≤ left]
  ⟨[(48, -1), (49, -1), (50, -1), (51, -1), (52, -1), (53, -1), (54, -1), (55, -1), (56, -1), (57, -1), (58, -1), (59, -1), (60, -1), (61, -1), (62, -1), (63, -1), (225, 3)], 0⟩,
  -- 116 matrix[296] upper · Q9ProfileRows.opposite_sum(true) [equality, left ≤ right]
  ⟨[(48, 1), (49, 1), (50, 1), (51, 1), (52, 1), (53, 1), (54, 1), (55, 1), (56, 1), (57, 1), (58, 1), (59, 1), (60, 1), (61, 1), (62, 1), (63, 1), (225, -3)], 0⟩,
  -- 117 matrix[297] upper · Q9ProfileRows.free_sum(true) [equality, left ≤ right]
  ⟨[(80, 1), (81, 1), (82, 1), (83, 1), (84, 1), (85, 1), (86, 1), (87, 1), (88, 1), (89, 1), (90, 1), (91, 1), (92, 1), (93, 1), (94, 1), (95, 1), (225, -5)], 0⟩,
  -- 118 matrix[298] lower · Q9ProfileRows.edge_sum(true, 0) [equality, right ≤ left]
  ⟨[(160, -1), (164, -1), (168, -1), (172, -1), (176, -1), (180, -1), (184, -1), (188, -1), (192, -1), (196, -1), (200, -1), (204, -1), (208, -1), (212, -1), (216, -1), (220, -1), (225, 1)], 0⟩,
  -- 119 matrix[298] upper · Q9ProfileRows.edge_sum(true, 0) [equality, left ≤ right]
  ⟨[(160, 1), (164, 1), (168, 1), (172, 1), (176, 1), (180, 1), (184, 1), (188, 1), (192, 1), (196, 1), (200, 1), (204, 1), (208, 1), (212, 1), (216, 1), (220, 1), (225, -1)], 0⟩,
  -- 120 matrix[299] lower · Q9ProfileRows.edge_sum(true, 1) [equality, right ≤ left]
  ⟨[(161, -1), (165, -1), (169, -1), (173, -1), (177, -1), (181, -1), (185, -1), (189, -1), (193, -1), (197, -1), (201, -1), (205, -1), (209, -1), (213, -1), (217, -1), (221, -1), (225, 1)], 0⟩,
  -- 121 matrix[299] upper · Q9ProfileRows.edge_sum(true, 1) [equality, left ≤ right]
  ⟨[(161, 1), (165, 1), (169, 1), (173, 1), (177, 1), (181, 1), (185, 1), (189, 1), (193, 1), (197, 1), (201, 1), (205, 1), (209, 1), (213, 1), (217, 1), (221, 1), (225, -1)], 0⟩,
  -- 122 matrix[300] lower · Q9ProfileRows.edge_sum(true, 2) [equality, right ≤ left]
  ⟨[(162, -1), (166, -1), (170, -1), (174, -1), (178, -1), (182, -1), (186, -1), (190, -1), (194, -1), (198, -1), (202, -1), (206, -1), (210, -1), (214, -1), (218, -1), (222, -1), (225, 1)], 0⟩,
  -- 123 matrix[300] upper · Q9ProfileRows.edge_sum(true, 2) [equality, left ≤ right]
  ⟨[(162, 1), (166, 1), (170, 1), (174, 1), (178, 1), (182, 1), (186, 1), (190, 1), (194, 1), (198, 1), (202, 1), (206, 1), (210, 1), (214, 1), (218, 1), (222, 1), (225, -1)], 0⟩,
  -- 124 matrix[301] lower · Q9ProfileRows.edge_sum(true, 3) [equality, right ≤ left]
  ⟨[(163, -1), (167, -1), (171, -1), (175, -1), (179, -1), (183, -1), (187, -1), (191, -1), (195, -1), (199, -1), (203, -1), (207, -1), (211, -1), (215, -1), (219, -1), (223, -1), (225, 1)], 0⟩,
  -- 125 matrix[301] upper · Q9ProfileRows.edge_sum(true, 3) [equality, left ≤ right]
  ⟨[(163, 1), (167, 1), (171, 1), (175, 1), (179, 1), (183, 1), (187, 1), (191, 1), (195, 1), (199, 1), (203, 1), (207, 1), (211, 1), (215, 1), (219, 1), (223, 1), (225, -1)], 0⟩,
  -- 126 matrix[302] lower · Q9ProfileRows.chosen_degree(true, 0) [equality, right ≤ left]
  ⟨[(16, -3), (80, 1), (160, 1), (161, 1), (162, 1), (163, 1)], 0⟩,
  -- 127 matrix[302] upper · Q9ProfileRows.chosen_degree(true, 0) [equality, left ≤ right]
  ⟨[(16, 3), (80, -1), (160, -1), (161, -1), (162, -1), (163, -1)], 0⟩,
  -- 128 matrix[303] lower · Q9ProfileRows.opposite_degree(true, 0) [equality, right ≤ left]
  ⟨[(48, -3), (80, 1), (164, 1), (169, 1), (178, 1), (195, 1)], 0⟩,
  -- 129 matrix[303] upper · Q9ProfileRows.opposite_degree(true, 0) [equality, left ≤ right]
  ⟨[(48, 3), (80, -1), (164, -1), (169, -1), (178, -1), (195, -1)], 0⟩,
  -- 130 matrix[304] upper · Q9ProfileRows.edge_source(true, 0, 0)
  ⟨[(16, -1), (160, 1)], 0⟩,
  -- 131 matrix[305] upper · Q9ProfileRows.edge_target(true, 0, 0)
  ⟨[(49, -1), (160, 1)], 0⟩,
  -- 132 matrix[308] upper · Q9ProfileRows.edge_source(true, 0, 1)
  ⟨[(16, -1), (161, 1)], 0⟩,
  -- 133 matrix[309] upper · Q9ProfileRows.edge_target(true, 0, 1)
  ⟨[(50, -1), (161, 1)], 0⟩,
  -- 134 matrix[312] upper · Q9ProfileRows.edge_source(true, 0, 2)
  ⟨[(16, -1), (162, 1)], 0⟩,
  -- 135 matrix[313] upper · Q9ProfileRows.edge_target(true, 0, 2)
  ⟨[(52, -1), (162, 1)], 0⟩,
  -- 136 matrix[316] upper · Q9ProfileRows.edge_source(true, 0, 3)
  ⟨[(16, -1), (163, 1)], 0⟩,
  -- 137 matrix[317] upper · Q9ProfileRows.edge_target(true, 0, 3)
  ⟨[(56, -1), (163, 1)], 0⟩,
  -- 138 matrix[320] lower · Q9ProfileRows.chosen_degree(true, 1) [equality, right ≤ left]
  ⟨[(17, -3), (81, 1), (164, 1), (165, 1), (166, 1), (167, 1)], 0⟩,
  -- 139 matrix[320] upper · Q9ProfileRows.chosen_degree(true, 1) [equality, left ≤ right]
  ⟨[(17, 3), (81, -1), (164, -1), (165, -1), (166, -1), (167, -1)], 0⟩,
  -- 140 matrix[321] lower · Q9ProfileRows.opposite_degree(true, 1) [equality, right ≤ left]
  ⟨[(49, -3), (81, 1), (160, 1), (173, 1), (182, 1), (199, 1)], 0⟩,
  -- 141 matrix[321] upper · Q9ProfileRows.opposite_degree(true, 1) [equality, left ≤ right]
  ⟨[(49, 3), (81, -1), (160, -1), (173, -1), (182, -1), (199, -1)], 0⟩,
  -- 142 matrix[323] upper · Q9ProfileRows.edge_target(true, 1, 0)
  ⟨[(48, -1), (164, 1)], 0⟩,
  -- 143 matrix[326] upper · Q9ProfileRows.edge_source(true, 1, 1)
  ⟨[(17, -1), (165, 1)], 0⟩,
  -- 144 matrix[330] upper · Q9ProfileRows.edge_source(true, 1, 2)
  ⟨[(17, -1), (166, 1)], 0⟩,
  -- 145 matrix[334] upper · Q9ProfileRows.edge_source(true, 1, 3)
  ⟨[(17, -1), (167, 1)], 0⟩,
  -- 146 matrix[338] lower · Q9ProfileRows.chosen_degree(true, 2) [equality, right ≤ left]
  ⟨[(18, -3), (82, 1), (168, 1), (169, 1), (170, 1), (171, 1)], 0⟩,
  -- 147 matrix[338] upper · Q9ProfileRows.chosen_degree(true, 2) [equality, left ≤ right]
  ⟨[(18, 3), (82, -1), (168, -1), (169, -1), (170, -1), (171, -1)], 0⟩,
  -- 148 matrix[339] lower · Q9ProfileRows.opposite_degree(true, 2) [equality, right ≤ left]
  ⟨[(50, -3), (82, 1), (161, 1), (172, 1), (186, 1), (203, 1)], 0⟩,
  -- 149 matrix[339] upper · Q9ProfileRows.opposite_degree(true, 2) [equality, left ≤ right]
  ⟨[(50, 3), (82, -1), (161, -1), (172, -1), (186, -1), (203, -1)], 0⟩,
  -- 150 matrix[340] upper · Q9ProfileRows.edge_source(true, 2, 0)
  ⟨[(18, -1), (168, 1)], 0⟩,
  -- 151 matrix[344] upper · Q9ProfileRows.edge_source(true, 2, 1)
  ⟨[(18, -1), (169, 1)], 0⟩,
  -- 152 matrix[345] upper · Q9ProfileRows.edge_target(true, 2, 1)
  ⟨[(48, -1), (169, 1)], 0⟩,
  -- 153 matrix[348] upper · Q9ProfileRows.edge_source(true, 2, 2)
  ⟨[(18, -1), (170, 1)], 0⟩,
  -- 154 matrix[352] upper · Q9ProfileRows.edge_source(true, 2, 3)
  ⟨[(18, -1), (171, 1)], 0⟩,
  -- 155 matrix[356] lower · Q9ProfileRows.chosen_degree(true, 3) [equality, right ≤ left]
  ⟨[(19, -3), (83, 1), (172, 1), (173, 1), (174, 1), (175, 1)], 0⟩,
  -- 156 matrix[356] upper · Q9ProfileRows.chosen_degree(true, 3) [equality, left ≤ right]
  ⟨[(19, 3), (83, -1), (172, -1), (173, -1), (174, -1), (175, -1)], 0⟩,
  -- 157 matrix[357] lower · Q9ProfileRows.opposite_degree(true, 3) [equality, right ≤ left]
  ⟨[(51, -3), (83, 1), (165, 1), (168, 1), (190, 1), (207, 1)], 0⟩,
  -- 158 matrix[357] upper · Q9ProfileRows.opposite_degree(true, 3) [equality, left ≤ right]
  ⟨[(51, 3), (83, -1), (165, -1), (168, -1), (190, -1), (207, -1)], 0⟩,
  -- 159 matrix[359] upper · Q9ProfileRows.edge_target(true, 3, 0)
  ⟨[(50, -1), (172, 1)], 0⟩,
  -- 160 matrix[363] upper · Q9ProfileRows.edge_target(true, 3, 1)
  ⟨[(49, -1), (173, 1)], 0⟩,
  -- 161 matrix[366] upper · Q9ProfileRows.edge_source(true, 3, 2)
  ⟨[(19, -1), (174, 1)], 0⟩,
  -- 162 matrix[374] lower · Q9ProfileRows.chosen_degree(true, 4) [equality, right ≤ left]
  ⟨[(20, -3), (84, 1), (176, 1), (177, 1), (178, 1), (179, 1)], 0⟩,
  -- 163 matrix[374] upper · Q9ProfileRows.chosen_degree(true, 4) [equality, left ≤ right]
  ⟨[(20, 3), (84, -1), (176, -1), (177, -1), (178, -1), (179, -1)], 0⟩,
  -- 164 matrix[375] lower · Q9ProfileRows.opposite_degree(true, 4) [equality, right ≤ left]
  ⟨[(52, -3), (84, 1), (162, 1), (180, 1), (185, 1), (211, 1)], 0⟩,
  -- 165 matrix[375] upper · Q9ProfileRows.opposite_degree(true, 4) [equality, left ≤ right]
  ⟨[(52, 3), (84, -1), (162, -1), (180, -1), (185, -1), (211, -1)], 0⟩,
  -- 166 matrix[376] upper · Q9ProfileRows.edge_source(true, 4, 0)
  ⟨[(20, -1), (176, 1)], 0⟩,
  -- 167 matrix[380] upper · Q9ProfileRows.edge_source(true, 4, 1)
  ⟨[(20, -1), (177, 1)], 0⟩,
  -- 168 matrix[388] upper · Q9ProfileRows.edge_source(true, 4, 3)
  ⟨[(20, -1), (179, 1)], 0⟩,
  -- 169 matrix[392] lower · Q9ProfileRows.chosen_degree(true, 5) [equality, right ≤ left]
  ⟨[(21, -3), (85, 1), (180, 1), (181, 1), (182, 1), (183, 1)], 0⟩,
  -- 170 matrix[392] upper · Q9ProfileRows.chosen_degree(true, 5) [equality, left ≤ right]
  ⟨[(21, 3), (85, -1), (180, -1), (181, -1), (182, -1), (183, -1)], 0⟩,
  -- 171 matrix[393] upper · Q9ProfileRows.opposite_degree(true, 5) [equality, left ≤ right]
  ⟨[(53, 3), (85, -1), (166, -1), (176, -1), (189, -1), (215, -1)], 0⟩,
  -- 172 matrix[395] upper · Q9ProfileRows.edge_target(true, 5, 0)
  ⟨[(52, -1), (180, 1)], 0⟩,
  -- 173 matrix[398] upper · Q9ProfileRows.edge_source(true, 5, 1)
  ⟨[(21, -1), (181, 1)], 0⟩,
  -- 174 matrix[403] upper · Q9ProfileRows.edge_target(true, 5, 2)
  ⟨[(49, -1), (182, 1)], 0⟩,
  -- 175 matrix[406] upper · Q9ProfileRows.edge_source(true, 5, 3)
  ⟨[(21, -1), (183, 1)], 0⟩,
  -- 176 matrix[410] lower · Q9ProfileRows.chosen_degree(true, 6) [equality, right ≤ left]
  ⟨[(22, -3), (86, 1), (184, 1), (185, 1), (186, 1), (187, 1)], 0⟩,
  -- 177 matrix[410] upper · Q9ProfileRows.chosen_degree(true, 6) [equality, left ≤ right]
  ⟨[(22, 3), (86, -1), (184, -1), (185, -1), (186, -1), (187, -1)], 0⟩,
  -- 178 matrix[411] upper · Q9ProfileRows.opposite_degree(true, 6) [equality, left ≤ right]
  ⟨[(54, 3), (86, -1), (170, -1), (177, -1), (188, -1), (219, -1)], 0⟩,
  -- 179 matrix[412] upper · Q9ProfileRows.edge_source(true, 6, 0)
  ⟨[(22, -1), (184, 1)], 0⟩,
  -- 180 matrix[417] upper · Q9ProfileRows.edge_target(true, 6, 1)
  ⟨[(52, -1), (185, 1)], 0⟩,
  -- 181 matrix[424] upper · Q9ProfileRows.edge_source(true, 6, 3)
  ⟨[(22, -1), (187, 1)], 0⟩,
  -- 182 matrix[428] upper · Q9ProfileRows.chosen_degree(true, 7) [equality, left ≤ right]
  ⟨[(23, 3), (87, -1), (188, -1), (189, -1), (190, -1), (191, -1)], 0⟩,
  -- 183 matrix[429] lower · Q9ProfileRows.opposite_degree(true, 7) [equality, right ≤ left]
  ⟨[(55, -3), (87, 1), (174, 1), (181, 1), (184, 1), (223, 1)], 0⟩,
  -- 184 matrix[431] upper · Q9ProfileRows.edge_target(true, 7, 0)
  ⟨[(54, -1), (188, 1)], 0⟩,
  -- 185 matrix[435] upper · Q9ProfileRows.edge_target(true, 7, 1)
  ⟨[(53, -1), (189, 1)], 0⟩,
  -- 186 matrix[439] upper · Q9ProfileRows.edge_target(true, 7, 2)
  ⟨[(51, -1), (190, 1)], 0⟩,
  -- 187 matrix[446] lower · Q9ProfileRows.chosen_degree(true, 8) [equality, right ≤ left]
  ⟨[(24, -3), (88, 1), (192, 1), (193, 1), (194, 1), (195, 1)], 0⟩,
  -- 188 matrix[446] upper · Q9ProfileRows.chosen_degree(true, 8) [equality, left ≤ right]
  ⟨[(24, 3), (88, -1), (192, -1), (193, -1), (194, -1), (195, -1)], 0⟩,
  -- 189 matrix[447] lower · Q9ProfileRows.opposite_degree(true, 8) [equality, right ≤ left]
  ⟨[(56, -3), (88, 1), (163, 1), (196, 1), (201, 1), (210, 1)], 0⟩,
  -- 190 matrix[447] upper · Q9ProfileRows.opposite_degree(true, 8) [equality, left ≤ right]
  ⟨[(56, 3), (88, -1), (163, -1), (196, -1), (201, -1), (210, -1)], 0⟩,
  -- 191 matrix[448] upper · Q9ProfileRows.edge_source(true, 8, 0)
  ⟨[(24, -1), (192, 1)], 0⟩,
  -- 192 matrix[452] upper · Q9ProfileRows.edge_source(true, 8, 1)
  ⟨[(24, -1), (193, 1)], 0⟩,
  -- 193 matrix[456] upper · Q9ProfileRows.edge_source(true, 8, 2)
  ⟨[(24, -1), (194, 1)], 0⟩,
  -- 194 matrix[464] lower · Q9ProfileRows.chosen_degree(true, 9) [equality, right ≤ left]
  ⟨[(25, -3), (89, 1), (196, 1), (197, 1), (198, 1), (199, 1)], 0⟩,
  -- 195 matrix[464] upper · Q9ProfileRows.chosen_degree(true, 9) [equality, left ≤ right]
  ⟨[(25, 3), (89, -1), (196, -1), (197, -1), (198, -1), (199, -1)], 0⟩,
  -- 196 matrix[465] lower · Q9ProfileRows.opposite_degree(true, 9) [equality, right ≤ left]
  ⟨[(57, -3), (89, 1), (167, 1), (192, 1), (205, 1), (214, 1)], 0⟩,
  -- 197 matrix[465] upper · Q9ProfileRows.opposite_degree(true, 9) [equality, left ≤ right]
  ⟨[(57, 3), (89, -1), (167, -1), (192, -1), (205, -1), (214, -1)], 0⟩,
  -- 198 matrix[467] upper · Q9ProfileRows.edge_target(true, 9, 0)
  ⟨[(56, -1), (196, 1)], 0⟩,
  -- 199 matrix[470] upper · Q9ProfileRows.edge_source(true, 9, 1)
  ⟨[(25, -1), (197, 1)], 0⟩,
  -- 200 matrix[474] upper · Q9ProfileRows.edge_source(true, 9, 2)
  ⟨[(25, -1), (198, 1)], 0⟩,
  -- 201 matrix[479] upper · Q9ProfileRows.edge_target(true, 9, 3)
  ⟨[(49, -1), (199, 1)], 0⟩,
  -- 202 matrix[482] lower · Q9ProfileRows.chosen_degree(true, 10) [equality, right ≤ left]
  ⟨[(26, -3), (90, 1), (200, 1), (201, 1), (202, 1), (203, 1)], 0⟩,
  -- 203 matrix[482] upper · Q9ProfileRows.chosen_degree(true, 10) [equality, left ≤ right]
  ⟨[(26, 3), (90, -1), (200, -1), (201, -1), (202, -1), (203, -1)], 0⟩,
  -- 204 matrix[483] lower · Q9ProfileRows.opposite_degree(true, 10) [equality, right ≤ left]
  ⟨[(58, -3), (90, 1), (171, 1), (193, 1), (204, 1), (218, 1)], 0⟩,
  -- 205 matrix[483] upper · Q9ProfileRows.opposite_degree(true, 10) [equality, left ≤ right]
  ⟨[(58, 3), (90, -1), (171, -1), (193, -1), (204, -1), (218, -1)], 0⟩,
  -- 206 matrix[484] upper · Q9ProfileRows.edge_source(true, 10, 0)
  ⟨[(26, -1), (200, 1)], 0⟩,
  -- 207 matrix[489] upper · Q9ProfileRows.edge_target(true, 10, 1)
  ⟨[(56, -1), (201, 1)], 0⟩,
  -- 208 matrix[492] upper · Q9ProfileRows.edge_source(true, 10, 2)
  ⟨[(26, -1), (202, 1)], 0⟩,
  -- 209 matrix[497] upper · Q9ProfileRows.edge_target(true, 10, 3)
  ⟨[(50, -1), (203, 1)], 0⟩,
  -- 210 matrix[500] upper · Q9ProfileRows.chosen_degree(true, 11) [equality, left ≤ right]
  ⟨[(27, 3), (91, -1), (204, -1), (205, -1), (206, -1), (207, -1)], 0⟩,
  -- 211 matrix[501] lower · Q9ProfileRows.opposite_degree(true, 11) [equality, right ≤ left]
  ⟨[(59, -3), (91, 1), (175, 1), (197, 1), (200, 1), (222, 1)], 0⟩,
  -- 212 matrix[503] upper · Q9ProfileRows.edge_target(true, 11, 0)
  ⟨[(58, -1), (204, 1)], 0⟩,
  -- 213 matrix[507] upper · Q9ProfileRows.edge_target(true, 11, 1)
  ⟨[(57, -1), (205, 1)], 0⟩,
  -- 214 matrix[511] upper · Q9ProfileRows.edge_target(true, 11, 2)
  ⟨[(63, -1), (206, 1)], 0⟩,
  -- 215 matrix[515] upper · Q9ProfileRows.edge_target(true, 11, 3)
  ⟨[(51, -1), (207, 1)], 0⟩,
  -- 216 matrix[518] lower · Q9ProfileRows.chosen_degree(true, 12) [equality, right ≤ left]
  ⟨[(28, -3), (92, 1), (208, 1), (209, 1), (210, 1), (211, 1)], 0⟩,
  -- 217 matrix[518] upper · Q9ProfileRows.chosen_degree(true, 12) [equality, left ≤ right]
  ⟨[(28, 3), (92, -1), (208, -1), (209, -1), (210, -1), (211, -1)], 0⟩,
  -- 218 matrix[519] lower · Q9ProfileRows.opposite_degree(true, 12) [equality, right ≤ left]
  ⟨[(60, -3), (92, 1), (179, 1), (194, 1), (212, 1), (217, 1)], 0⟩,
  -- 219 matrix[519] upper · Q9ProfileRows.opposite_degree(true, 12) [equality, left ≤ right]
  ⟨[(60, 3), (92, -1), (179, -1), (194, -1), (212, -1), (217, -1)], 0⟩,
  -- 220 matrix[520] upper · Q9ProfileRows.edge_source(true, 12, 0)
  ⟨[(28, -1), (208, 1)], 0⟩,
  -- 221 matrix[524] upper · Q9ProfileRows.edge_source(true, 12, 1)
  ⟨[(28, -1), (209, 1)], 0⟩,
  -- 222 matrix[529] upper · Q9ProfileRows.edge_target(true, 12, 2)
  ⟨[(56, -1), (210, 1)], 0⟩,
  -- 223 matrix[532] upper · Q9ProfileRows.edge_source(true, 12, 3)
  ⟨[(28, -1), (211, 1)], 0⟩,
  -- 224 matrix[533] upper · Q9ProfileRows.edge_target(true, 12, 3)
  ⟨[(52, -1), (211, 1)], 0⟩,
  -- 225 matrix[536] lower · Q9ProfileRows.chosen_degree(true, 13) [equality, right ≤ left]
  ⟨[(29, -3), (93, 1), (212, 1), (213, 1), (214, 1), (215, 1)], 0⟩,
  -- 226 matrix[537] lower · Q9ProfileRows.opposite_degree(true, 13) [equality, right ≤ left]
  ⟨[(61, -3), (93, 1), (183, 1), (198, 1), (208, 1), (221, 1)], 0⟩,
  -- 227 matrix[537] upper · Q9ProfileRows.opposite_degree(true, 13) [equality, left ≤ right]
  ⟨[(61, 3), (93, -1), (183, -1), (198, -1), (208, -1), (221, -1)], 0⟩,
  -- 228 matrix[539] upper · Q9ProfileRows.edge_target(true, 13, 0)
  ⟨[(60, -1), (212, 1)], 0⟩,
  -- 229 matrix[542] upper · Q9ProfileRows.edge_source(true, 13, 1)
  ⟨[(29, -1), (213, 1)], 0⟩,
  -- 230 matrix[554] lower · Q9ProfileRows.chosen_degree(true, 14) [equality, right ≤ left]
  ⟨[(30, -3), (94, 1), (216, 1), (217, 1), (218, 1), (219, 1)], 0⟩,
  -- 231 matrix[555] lower · Q9ProfileRows.opposite_degree(true, 14) [equality, right ≤ left]
  ⟨[(62, -3), (94, 1), (187, 1), (202, 1), (209, 1), (220, 1)], 0⟩,
  -- 232 matrix[555] upper · Q9ProfileRows.opposite_degree(true, 14) [equality, left ≤ right]
  ⟨[(62, 3), (94, -1), (187, -1), (202, -1), (209, -1), (220, -1)], 0⟩,
  -- 233 matrix[556] upper · Q9ProfileRows.edge_source(true, 14, 0)
  ⟨[(30, -1), (216, 1)], 0⟩,
  -- 234 matrix[560] upper · Q9ProfileRows.edge_source(true, 14, 1)
  ⟨[(30, -1), (217, 1)], 0⟩,
  -- 235 matrix[561] upper · Q9ProfileRows.edge_target(true, 14, 1)
  ⟨[(60, -1), (217, 1)], 0⟩,
  -- 236 matrix[565] upper · Q9ProfileRows.edge_target(true, 14, 2)
  ⟨[(58, -1), (218, 1)], 0⟩,
  -- 237 matrix[568] upper · Q9ProfileRows.edge_source(true, 14, 3)
  ⟨[(30, -1), (219, 1)], 0⟩,
  -- 238 matrix[569] upper · Q9ProfileRows.edge_target(true, 14, 3)
  ⟨[(54, -1), (219, 1)], 0⟩,
  -- 239 matrix[572] upper · Q9ProfileRows.chosen_degree(true, 15) [equality, left ≤ right]
  ⟨[(31, 3), (95, -1), (220, -1), (221, -1), (222, -1), (223, -1)], 0⟩,
  -- 240 matrix[573] lower · Q9ProfileRows.opposite_degree(true, 15) [equality, right ≤ left]
  ⟨[(63, -3), (95, 1), (191, 1), (206, 1), (213, 1), (216, 1)], 0⟩,
  -- 241 matrix[575] upper · Q9ProfileRows.edge_target(true, 15, 0)
  ⟨[(62, -1), (220, 1)], 0⟩,
  -- 242 matrix[579] upper · Q9ProfileRows.edge_target(true, 15, 1)
  ⟨[(61, -1), (221, 1)], 0⟩,
  -- 243 matrix[583] upper · Q9ProfileRows.edge_target(true, 15, 2)
  ⟨[(59, -1), (222, 1)], 0⟩,
  -- 244 matrix[587] upper · Q9ProfileRows.edge_target(true, 15, 3)
  ⟨[(55, -1), (223, 1)], 0⟩,
  -- 245 matrix[590] lower · Q9ProfileRows.direction_sum() [equality, right ≤ left]
  ⟨[(224, -1), (225, -1)], -43⟩,
  -- 246 matrix[591] upper · Q9ProfileRows.total_cap(0)
  ⟨[(0, 1), (16, 1), (32, 1), (48, 1)], 17⟩,
  -- 247 matrix[592] upper · Q9ProfileRows.interior_joint_cap(false, 0)
  ⟨[(0, 2), (16, 2), (32, 1), (48, 1)], 30⟩,
  -- 248 matrix[593] upper · Q9ProfileRows.total_cap(1)
  ⟨[(1, 1), (17, 1), (33, 1), (49, 1)], 17⟩,
  -- 249 matrix[596] upper · Q9ProfileRows.total_cap(2)
  ⟨[(2, 1), (18, 1), (34, 1), (50, 1)], 17⟩,
  -- 250 matrix[597] upper · Q9ProfileRows.exposed_joint_cap(false, 2)
  ⟨[(2, 2), (18, 2), (34, 1), (50, 1)], 29⟩,
  -- 251 matrix[600] upper · Q9ProfileRows.mixed_one_hot(3) [equality, left ≤ right]
  ⟨[(226, 1), (227, 1), (228, 1), (229, 1), (230, 1), (231, 1), (232, 1), (233, 1), (234, 1), (235, 1)], 1⟩,
  -- 252 matrix[601] upper · Q9ProfileRows.mixed_chosen(false, 3) [equality, left ≤ right]
  ⟨[(3, 1), (226, -1), (227, -1), (228, -1), (229, -1), (230, -1), (231, -2), (232, -2), (233, -3), (234, -4), (235, -5)], 0⟩,
  -- 253 matrix[602] upper · Q9ProfileRows.mixed_chosen(true, 3) [equality, left ≤ right]
  ⟨[(19, 1), (226, -1), (227, -2), (228, -3), (229, -4), (230, -5), (231, -1), (232, -2), (233, -1), (234, -1), (235, -1)], 0⟩,
  -- 254 matrix[603] upper · Q9ProfileRows.mixed_opposite_cap(3)
  ⟨[(35, 1), (51, 1), (226, -15), (227, -14), (228, -13), (229, -11), (230, -9), (231, -14), (232, -13), (233, -13), (234, -11), (235, -9)], 0⟩,
  -- 255 matrix[604] upper · Q9ProfileRows.total_cap(4)
  ⟨[(4, 1), (20, 1), (36, 1), (52, 1)], 17⟩,
  -- 256 matrix[605] upper · Q9ProfileRows.exposed_joint_cap(false, 4)
  ⟨[(4, 2), (20, 2), (36, 1), (52, 1)], 29⟩,
  -- 257 matrix[608] upper · Q9ProfileRows.mixed_one_hot(5) [equality, left ≤ right]
  ⟨[(236, 1), (237, 1), (238, 1), (239, 1), (240, 1), (241, 1), (242, 1), (243, 1), (244, 1), (245, 1)], 1⟩,
  -- 258 matrix[609] upper · Q9ProfileRows.mixed_chosen(false, 5) [equality, left ≤ right]
  ⟨[(5, 1), (236, -1), (237, -1), (238, -1), (239, -1), (240, -1), (241, -2), (242, -2), (243, -3), (244, -4), (245, -5)], 0⟩,
  -- 259 matrix[610] upper · Q9ProfileRows.mixed_chosen(true, 5) [equality, left ≤ right]
  ⟨[(21, 1), (236, -1), (237, -2), (238, -3), (239, -4), (240, -5), (241, -1), (242, -2), (243, -1), (244, -1), (245, -1)], 0⟩,
  -- 260 matrix[611] upper · Q9ProfileRows.mixed_opposite_cap(5)
  ⟨[(37, 1), (53, 1), (236, -15), (237, -14), (238, -13), (239, -11), (240, -9), (241, -14), (242, -13), (243, -13), (244, -11), (245, -9)], 0⟩,
  -- 261 matrix[613] upper · Q9ProfileRows.mixed_one_hot(6) [equality, left ≤ right]
  ⟨[(246, 1), (247, 1), (248, 1), (249, 1), (250, 1), (251, 1), (252, 1), (253, 1), (254, 1), (255, 1)], 1⟩,
  -- 262 matrix[614] upper · Q9ProfileRows.mixed_chosen(false, 6) [equality, left ≤ right]
  ⟨[(6, 1), (246, -1), (247, -1), (248, -1), (249, -1), (250, -1), (251, -2), (252, -2), (253, -3), (254, -4), (255, -5)], 0⟩,
  -- 263 matrix[615] upper · Q9ProfileRows.mixed_chosen(true, 6) [equality, left ≤ right]
  ⟨[(22, 1), (246, -1), (247, -2), (248, -3), (249, -4), (250, -5), (251, -1), (252, -2), (253, -1), (254, -1), (255, -1)], 0⟩,
  -- 264 matrix[616] upper · Q9ProfileRows.mixed_opposite_cap(6)
  ⟨[(38, 1), (54, 1), (246, -15), (247, -14), (248, -13), (249, -11), (250, -9), (251, -14), (252, -13), (253, -13), (254, -11), (255, -9)], 0⟩,
  -- 265 matrix[617] upper · Q9ProfileRows.total_cap(7)
  ⟨[(7, 1), (23, 1), (39, 1), (55, 1)], 17⟩,
  -- 266 matrix[620] upper · Q9ProfileRows.total_cap(8)
  ⟨[(8, 1), (24, 1), (40, 1), (56, 1)], 17⟩,
  -- 267 matrix[621] upper · Q9ProfileRows.exposed_joint_cap(false, 8)
  ⟨[(8, 2), (24, 2), (40, 1), (56, 1)], 29⟩,
  -- 268 matrix[624] upper · Q9ProfileRows.mixed_one_hot(9) [equality, left ≤ right]
  ⟨[(256, 1), (257, 1), (258, 1), (259, 1), (260, 1), (261, 1), (262, 1), (263, 1), (264, 1), (265, 1)], 1⟩,
  -- 269 matrix[625] upper · Q9ProfileRows.mixed_chosen(false, 9) [equality, left ≤ right]
  ⟨[(9, 1), (256, -1), (257, -1), (258, -1), (259, -1), (260, -1), (261, -2), (262, -2), (263, -3), (264, -4), (265, -5)], 0⟩,
  -- 270 matrix[626] upper · Q9ProfileRows.mixed_chosen(true, 9) [equality, left ≤ right]
  ⟨[(25, 1), (256, -1), (257, -2), (258, -3), (259, -4), (260, -5), (261, -1), (262, -2), (263, -1), (264, -1), (265, -1)], 0⟩,
  -- 271 matrix[627] upper · Q9ProfileRows.mixed_opposite_cap(9)
  ⟨[(41, 1), (57, 1), (256, -15), (257, -14), (258, -13), (259, -11), (260, -9), (261, -14), (262, -13), (263, -13), (264, -11), (265, -9)], 0⟩,
  -- 272 matrix[629] upper · Q9ProfileRows.mixed_one_hot(10) [equality, left ≤ right]
  ⟨[(266, 1), (267, 1), (268, 1), (269, 1), (270, 1), (271, 1), (272, 1), (273, 1), (274, 1), (275, 1)], 1⟩,
  -- 273 matrix[630] upper · Q9ProfileRows.mixed_chosen(false, 10) [equality, left ≤ right]
  ⟨[(10, 1), (266, -1), (267, -1), (268, -1), (269, -1), (270, -1), (271, -2), (272, -2), (273, -3), (274, -4), (275, -5)], 0⟩,
  -- 274 matrix[631] upper · Q9ProfileRows.mixed_chosen(true, 10) [equality, left ≤ right]
  ⟨[(26, 1), (266, -1), (267, -2), (268, -3), (269, -4), (270, -5), (271, -1), (272, -2), (273, -1), (274, -1), (275, -1)], 0⟩,
  -- 275 matrix[632] upper · Q9ProfileRows.mixed_opposite_cap(10)
  ⟨[(42, 1), (58, 1), (266, -15), (267, -14), (268, -13), (269, -11), (270, -9), (271, -14), (272, -13), (273, -13), (274, -11), (275, -9)], 0⟩,
  -- 276 matrix[633] upper · Q9ProfileRows.total_cap(11)
  ⟨[(11, 1), (27, 1), (43, 1), (59, 1)], 17⟩,
  -- 277 matrix[637] upper · Q9ProfileRows.mixed_one_hot(12) [equality, left ≤ right]
  ⟨[(276, 1), (277, 1), (278, 1), (279, 1), (280, 1), (281, 1), (282, 1), (283, 1), (284, 1), (285, 1)], 1⟩,
  -- 278 matrix[638] upper · Q9ProfileRows.mixed_chosen(false, 12) [equality, left ≤ right]
  ⟨[(12, 1), (276, -1), (277, -1), (278, -1), (279, -1), (280, -1), (281, -2), (282, -2), (283, -3), (284, -4), (285, -5)], 0⟩,
  -- 279 matrix[639] upper · Q9ProfileRows.mixed_chosen(true, 12) [equality, left ≤ right]
  ⟨[(28, 1), (276, -1), (277, -2), (278, -3), (279, -4), (280, -5), (281, -1), (282, -2), (283, -1), (284, -1), (285, -1)], 0⟩,
  -- 280 matrix[640] upper · Q9ProfileRows.mixed_opposite_cap(12)
  ⟨[(44, 1), (60, 1), (276, -15), (277, -14), (278, -13), (279, -11), (280, -9), (281, -14), (282, -13), (283, -13), (284, -11), (285, -9)], 0⟩,
  -- 281 matrix[642] upper · Q9ProfileRows.mixed_one_hot(13) [equality, left ≤ right]
  ⟨[(286, 1), (287, 1), (288, 1), (289, 1), (290, 1), (291, 1), (292, 1), (293, 1), (294, 1), (295, 1)], 1⟩,
  -- 282 matrix[643] upper · Q9ProfileRows.mixed_chosen(false, 13) [equality, left ≤ right]
  ⟨[(13, 1), (286, -1), (287, -1), (288, -1), (289, -1), (290, -1), (291, -2), (292, -2), (293, -3), (294, -4), (295, -5)], 0⟩,
  -- 283 matrix[644] upper · Q9ProfileRows.mixed_chosen(true, 13) [equality, left ≤ right]
  ⟨[(29, 1), (286, -1), (287, -2), (288, -3), (289, -4), (290, -5), (291, -1), (292, -2), (293, -1), (294, -1), (295, -1)], 0⟩,
  -- 284 matrix[645] upper · Q9ProfileRows.mixed_opposite_cap(13)
  ⟨[(45, 1), (61, 1), (286, -15), (287, -14), (288, -13), (289, -11), (290, -9), (291, -14), (292, -13), (293, -13), (294, -11), (295, -9)], 0⟩,
  -- 285 matrix[647] upper · Q9ProfileRows.mixed_one_hot(14) [equality, left ≤ right]
  ⟨[(296, 1), (297, 1), (298, 1), (299, 1), (300, 1), (301, 1), (302, 1), (303, 1), (304, 1), (305, 1)], 1⟩,
  -- 286 matrix[648] upper · Q9ProfileRows.mixed_chosen(false, 14) [equality, left ≤ right]
  ⟨[(14, 1), (296, -1), (297, -1), (298, -1), (299, -1), (300, -1), (301, -2), (302, -2), (303, -3), (304, -4), (305, -5)], 0⟩,
  -- 287 matrix[649] upper · Q9ProfileRows.mixed_chosen(true, 14) [equality, left ≤ right]
  ⟨[(30, 1), (296, -1), (297, -2), (298, -3), (299, -4), (300, -5), (301, -1), (302, -2), (303, -1), (304, -1), (305, -1)], 0⟩,
  -- 288 matrix[650] upper · Q9ProfileRows.mixed_opposite_cap(14)
  ⟨[(46, 1), (62, 1), (296, -15), (297, -14), (298, -13), (299, -11), (300, -9), (301, -14), (302, -13), (303, -13), (304, -11), (305, -9)], 0⟩,
  -- 289 matrix[651] upper · Q9ProfileRows.total_cap(15)
  ⟨[(15, 1), (31, 1), (47, 1), (63, 1)], 17⟩,
  -- 290 matrix[652] upper · Q9ProfileRows.exposed_joint_cap(true, 15)
  ⟨[(15, 2), (31, 2), (47, 1), (63, 1)], 29⟩,
  -- 291 matrix[654] upper · Q9ProfileRows.exposure_link(false, 1, 3)
  ⟨[(260, 1), (306, -1)], 0⟩,
  -- 292 matrix[655] upper · Q9ProfileRows.exposure_link(false, 1, 1)
  ⟨[(230, 1), (306, -1)], 0⟩,
  -- 293 matrix[656] upper · Q9ProfileRows.exposure_link(false, 1, 2)
  ⟨[(240, 1), (306, -1)], 0⟩,
  -- 294 matrix[657] upper · Q9ProfileRows.exposure_cap(false, 1)
  ⟨[(1, 1), (306, 6)], 14⟩,
  -- 295 matrix[658] upper · Q9ProfileRows.exposure_link(false, 2, 3)
  ⟨[(270, 1), (307, -1)], 0⟩,
  -- 296 matrix[659] upper · Q9ProfileRows.exposure_link(false, 2, 0)
  ⟨[(230, 1), (307, -1)], 0⟩,
  -- 297 matrix[660] upper · Q9ProfileRows.exposure_link(false, 2, 2)
  ⟨[(250, 1), (307, -1)], 0⟩,
  -- 298 matrix[661] upper · Q9ProfileRows.exposure_cap(false, 2)
  ⟨[(2, 1), (307, 6)], 14⟩,
  -- 299 matrix[662] upper · Q9ProfileRows.exposure_link(false, 4, 3)
  ⟨[(280, 1), (308, -1)], 0⟩,
  -- 300 matrix[663] upper · Q9ProfileRows.exposure_link(false, 4, 0)
  ⟨[(240, 1), (308, -1)], 0⟩,
  -- 301 matrix[664] upper · Q9ProfileRows.exposure_link(false, 4, 1)
  ⟨[(250, 1), (308, -1)], 0⟩,
  -- 302 matrix[665] upper · Q9ProfileRows.exposure_cap(false, 4)
  ⟨[(4, 1), (308, 6)], 14⟩,
  -- 303 matrix[666] upper · Q9ProfileRows.exposure_link(false, 8, 0)
  ⟨[(260, 1), (309, -1)], 0⟩,
  -- 304 matrix[667] upper · Q9ProfileRows.exposure_link(false, 8, 1)
  ⟨[(270, 1), (309, -1)], 0⟩,
  -- 305 matrix[668] upper · Q9ProfileRows.exposure_link(false, 8, 2)
  ⟨[(280, 1), (309, -1)], 0⟩,
  -- 306 matrix[669] upper · Q9ProfileRows.exposure_cap(false, 8)
  ⟨[(8, 1), (309, 6)], 14⟩,
  -- 307 matrix[670] upper · Q9ProfileRows.exposure_link(true, 11, 1)
  ⟨[(265, 1), (310, -1)], 0⟩,
  -- 308 matrix[671] upper · Q9ProfileRows.exposure_link(true, 11, 0)
  ⟨[(275, 1), (310, -1)], 0⟩,
  -- 309 matrix[672] upper · Q9ProfileRows.exposure_link(true, 11, 3)
  ⟨[(235, 1), (310, -1)], 0⟩,
  -- 310 matrix[673] upper · Q9ProfileRows.exposure_cap(true, 11)
  ⟨[(27, 1), (310, 6)], 14⟩,
  -- 311 matrix[674] upper · Q9ProfileRows.exposure_link(true, 15, 1)
  ⟨[(295, 1), (311, -1)], 0⟩,
  -- 312 matrix[675] upper · Q9ProfileRows.exposure_link(true, 15, 0)
  ⟨[(305, 1), (311, -1)], 0⟩,
  -- 313 matrix[676] upper · Q9ProfileRows.exposure_cap(true, 15)
  ⟨[(31, 1), (311, 6)], 14⟩,
  -- 314 matrix[677] upper · Q9ProfileRows.exposure_link(true, 7, 2)
  ⟨[(235, 1), (312, -1)], 0⟩,
  -- 315 matrix[678] upper · Q9ProfileRows.exposure_link(true, 7, 1)
  ⟨[(245, 1), (312, -1)], 0⟩,
  -- 316 matrix[679] upper · Q9ProfileRows.exposure_link(true, 7, 0)
  ⟨[(255, 1), (312, -1)], 0⟩,
  -- 317 matrix[680] upper · Q9ProfileRows.exposure_cap(true, 7)
  ⟨[(23, 1), (312, 6)], 14⟩,
  -- 318 matrix[681] upper · Q9ProfileRows.midpoint_caps.1(1, 7, 3, 1, 2)
  ⟨[(1, 1), (23, 1), (35, 1), (51, 1)], 32⟩,
  -- 319 matrix[684] upper · Q9ProfileRows.midpoint_caps.1(1, 11, 3, 1, 3)
  ⟨[(1, 1), (27, 1), (35, 1), (51, 1)], 32⟩,
  -- 320 matrix[685] upper · Q9ProfileRows.midpoint_caps.1(2, 7, 3, 0, 2)
  ⟨[(2, 1), (23, 1), (35, 1), (51, 1)], 32⟩,
  -- 321 matrix[688] upper · Q9ProfileRows.midpoint_caps.1(2, 11, 3, 0, 3)
  ⟨[(2, 1), (27, 1), (35, 1), (51, 1)], 32⟩,
  -- 322 matrix[689] upper · Q9ProfileRows.midpoint_caps.1(4, 7, 5, 0, 1)
  ⟨[(4, 1), (23, 1), (37, 1), (53, 1)], 32⟩,
  -- 323 matrix[694] upper · Q9ProfileRows.midpoint_caps.2(1, 11, 3, 1, 3)
  ⟨[(1, 2), (3, 2), (11, 2), (17, 2), (19, 2), (27, 2), (33, 1), (35, 1), (43, 1), (49, 1), (51, 1), (59, 1)], 76⟩,
  -- 324 matrix[695] upper · Q9ProfileRows.midpoint_caps.2(1, 7, 3, 1, 2)
  ⟨[(1, 2), (3, 2), (7, 2), (17, 2), (19, 2), (23, 2), (33, 1), (35, 1), (39, 1), (49, 1), (51, 1), (55, 1)], 76⟩,
  -- 325 matrix[697] upper · Q9ProfileRows.midpoint_caps.2(2, 11, 10, 3, 0)
  ⟨[(2, 2), (10, 2), (11, 2), (18, 2), (26, 2), (27, 2), (34, 1), (42, 1), (43, 1), (50, 1), (58, 1), (59, 1)], 76⟩,
  -- 326 matrix[699] upper · Q9ProfileRows.midpoint_caps.2(2, 7, 3, 0, 2)
  ⟨[(2, 2), (3, 2), (7, 2), (18, 2), (19, 2), (23, 2), (34, 1), (35, 1), (39, 1), (50, 1), (51, 1), (55, 1)], 76⟩,
  -- 327 matrix[701] upper · Q9ProfileRows.midpoint_caps.2(4, 7, 5, 0, 1)
  ⟨[(4, 2), (5, 2), (7, 2), (20, 2), (21, 2), (23, 2), (36, 1), (37, 1), (39, 1), (52, 1), (53, 1), (55, 1)], 76⟩,
  -- 328 matrix[702] upper · Q9ProfileRows.midpoint_caps.2(4, 7, 6, 1, 0)
  ⟨[(4, 2), (6, 2), (7, 2), (20, 2), (22, 2), (23, 2), (36, 1), (38, 1), (39, 1), (52, 1), (54, 1), (55, 1)], 76⟩,
  -- 329 matrix[704] upper · Q9ProfileRows.midpoint_caps.2(8, 11, 10, 1, 0)
  ⟨[(8, 2), (10, 2), (11, 2), (24, 2), (26, 2), (27, 2), (40, 1), (42, 1), (43, 1), (56, 1), (58, 1), (59, 1)], 76⟩,
  -- 330 matrix[717] upper · Q9ProfileRows.edge_overlap(false, 1, 0)
  ⟨[(1, 1), (32, 1), (100, -1)], 16⟩,
  -- 331 matrix[722] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 1, 1)
  ⟨[(1, 1), (51, 1)], 16⟩,
  -- 332 matrix[725] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 1, 2)
  ⟨[(1, 1), (53, 1)], 16⟩,
  -- 333 matrix[728] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 1, 3)
  ⟨[(1, 1), (57, 1)], 16⟩,
  -- 334 matrix[731] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 2, 0)
  ⟨[(2, 1), (51, 1)], 16⟩,
  -- 335 matrix[732] upper · Q9ProfileRows.edge_overlap(false, 2, 1)
  ⟨[(2, 1), (32, 1), (105, -1)], 16⟩,
  -- 336 matrix[737] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 2, 2)
  ⟨[(2, 1), (54, 1)], 16⟩,
  -- 337 matrix[755] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 4, 0)
  ⟨[(4, 1), (53, 1)], 16⟩,
  -- 338 matrix[758] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 4, 1)
  ⟨[(4, 1), (54, 1)], 16⟩,
  -- 339 matrix[759] upper · Q9ProfileRows.edge_overlap(false, 4, 2)
  ⟨[(4, 1), (32, 1), (114, -1)], 16⟩,
  -- 340 matrix[803] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 8, 0)
  ⟨[(8, 1), (57, 1)], 16⟩,
  -- 341 matrix[810] upper · Q9ProfileRows.edge_overlap(false, 8, 3)
  ⟨[(8, 1), (32, 1), (131, -1)], 16⟩,
  -- 342 matrix[897] upper · Q9ProfileRows.mixed_free_selector(false, 3)
  ⟨[(3, -3), (67, 1), (235, 3)], 0⟩,
  -- 343 matrix[898] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 3)
  ⟨[(51, 1), (226, -9), (227, -9), (228, -9), (229, -9), (230, -9), (231, -8), (232, -8), (233, -7), (234, -3), (235, -3)], 0⟩,
  -- 344 matrix[900] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 3)
  ⟨[(35, 2), (67, -1), (235, 32)], 32⟩,
  -- 345 matrix[901] upper · Q9ProfileRows.mixed_free_selector(false, 5)
  ⟨[(5, -3), (69, 1), (245, 3)], 0⟩,
  -- 346 matrix[902] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 5)
  ⟨[(53, 1), (236, -9), (237, -9), (238, -9), (239, -9), (240, -9), (241, -8), (242, -8), (243, -7), (244, -3), (245, -3)], 0⟩,
  -- 347 matrix[904] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 5)
  ⟨[(37, 2), (69, -1), (245, 32)], 32⟩,
  -- 348 matrix[905] upper · Q9ProfileRows.mixed_free_selector(false, 6)
  ⟨[(6, -3), (70, 1), (255, 3)], 0⟩,
  -- 349 matrix[908] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 6)
  ⟨[(38, 2), (70, -1), (255, 32)], 32⟩,
  -- 350 matrix[909] upper · Q9ProfileRows.mixed_free_selector(false, 9)
  ⟨[(9, -3), (73, 1), (265, 3)], 0⟩,
  -- 351 matrix[912] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 9)
  ⟨[(41, 2), (73, -1), (265, 32)], 32⟩,
  -- 352 matrix[913] upper · Q9ProfileRows.mixed_free_selector(false, 10)
  ⟨[(10, -3), (74, 1), (275, 3)], 0⟩,
  -- 353 matrix[916] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 10)
  ⟨[(42, 2), (74, -1), (275, 32)], 32⟩,
  -- 354 matrix[917] upper · Q9ProfileRows.mixed_free_selector(false, 12)
  ⟨[(12, -3), (76, 1), (285, 3)], 0⟩,
  -- 355 matrix[920] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 12)
  ⟨[(44, 2), (76, -1), (285, 32)], 32⟩,
  -- 356 matrix[921] upper · Q9ProfileRows.mixed_free_selector(false, 13)
  ⟨[(13, -3), (77, 1), (295, 3)], 0⟩,
  -- 357 matrix[922] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 13)
  ⟨[(61, 1), (286, -9), (287, -9), (288, -9), (289, -9), (290, -9), (291, -8), (292, -8), (293, -7), (294, -3), (295, -3)], 0⟩,
  -- 358 matrix[925] upper · Q9ProfileRows.mixed_free_selector(false, 14)
  ⟨[(14, -3), (78, 1), (305, 3)], 0⟩,
  -- 359 matrix[926] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 14)
  ⟨[(62, 1), (296, -9), (297, -9), (298, -9), (299, -9), (300, -9), (301, -8), (302, -8), (303, -7), (304, -3), (305, -3)], 0⟩,
  -- 360 matrix[1024] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 7, 0)
  ⟨[(23, 1), (38, 1)], 16⟩,
  -- 361 matrix[1027] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 7, 1)
  ⟨[(23, 1), (37, 1)], 16⟩,
  -- 362 matrix[1030] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 7, 2)
  ⟨[(23, 1), (35, 1)], 16⟩,
  -- 363 matrix[1072] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 11, 0)
  ⟨[(27, 1), (42, 1)], 16⟩,
  -- 364 matrix[1075] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 11, 1)
  ⟨[(27, 1), (41, 1)], 16⟩,
  -- 365 matrix[1081] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 11, 3)
  ⟨[(27, 1), (35, 1)], 16⟩,
  -- 366 matrix[1120] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 15, 0)
  ⟨[(31, 1), (46, 1)], 16⟩,
  -- 367 matrix[1123] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 15, 1)
  ⟨[(31, 1), (45, 1)], 16⟩,
  -- 368 matrix[1130] upper · Q9ProfileRows.mixed_free_selector(true, 3)
  ⟨[(19, -3), (83, 1), (230, 3)], 0⟩,
  -- 369 matrix[1131] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 3)
  ⟨[(35, 1), (226, -9), (227, -8), (228, -7), (229, -3), (230, -3), (231, -9), (232, -8), (233, -9), (234, -9), (235, -9)], 0⟩,
  -- 370 matrix[1134] upper · Q9ProfileRows.mixed_free_selector(true, 5)
  ⟨[(21, -3), (85, 1), (240, 3)], 0⟩,
  -- 371 matrix[1135] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 5)
  ⟨[(37, 1), (236, -9), (237, -8), (238, -7), (239, -3), (240, -3), (241, -9), (242, -8), (243, -9), (244, -9), (245, -9)], 0⟩,
  -- 372 matrix[1137] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 5)
  ⟨[(53, 2), (85, -1), (240, 32)], 32⟩,
  -- 373 matrix[1138] upper · Q9ProfileRows.mixed_free_selector(true, 6)
  ⟨[(22, -3), (86, 1), (250, 3)], 0⟩,
  -- 374 matrix[1139] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 6)
  ⟨[(38, 1), (246, -9), (247, -8), (248, -7), (249, -3), (250, -3), (251, -9), (252, -8), (253, -9), (254, -9), (255, -9)], 0⟩,
  -- 375 matrix[1141] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 6)
  ⟨[(54, 2), (86, -1), (250, 32)], 32⟩,
  -- 376 matrix[1142] upper · Q9ProfileRows.mixed_free_selector(true, 9)
  ⟨[(25, -3), (89, 1), (260, 3)], 0⟩,
  -- 377 matrix[1143] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 9)
  ⟨[(41, 1), (256, -9), (257, -8), (258, -7), (259, -3), (260, -3), (261, -9), (262, -8), (263, -9), (264, -9), (265, -9)], 0⟩,
  -- 378 matrix[1145] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 9)
  ⟨[(57, 2), (89, -1), (260, 32)], 32⟩,
  -- 379 matrix[1146] upper · Q9ProfileRows.mixed_free_selector(true, 10)
  ⟨[(26, -3), (90, 1), (270, 3)], 0⟩,
  -- 380 matrix[1147] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 10)
  ⟨[(42, 1), (266, -9), (267, -8), (268, -7), (269, -3), (270, -3), (271, -9), (272, -8), (273, -9), (274, -9), (275, -9)], 0⟩,
  -- 381 matrix[1151] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 12)
  ⟨[(44, 1), (276, -9), (277, -8), (278, -7), (279, -3), (280, -3), (281, -9), (282, -8), (283, -9), (284, -9), (285, -9)], 0⟩,
  -- 382 matrix[1152] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and free_upper/eval_nonneg(true, 12)
  ⟨[(60, -2), (92, 1), (280, 48)], 48⟩,
  -- 383 matrix[1153] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 12)
  ⟨[(60, 2), (92, -1), (280, 32)], 32⟩,
  -- 384 matrix[1154] upper · Q9ProfileRows.mixed_free_selector(true, 13)
  ⟨[(29, -3), (93, 1), (290, 3)], 0⟩,
  -- 385 matrix[1155] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 13)
  ⟨[(45, 1), (286, -9), (287, -8), (288, -7), (289, -3), (290, -3), (291, -9), (292, -8), (293, -9), (294, -9), (295, -9)], 0⟩,
  -- 386 matrix[1157] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 13)
  ⟨[(61, 2), (93, -1), (290, 32)], 32⟩,
  -- 387 matrix[1158] upper · Q9ProfileRows.mixed_free_selector(true, 14)
  ⟨[(30, -3), (94, 1), (300, 3)], 0⟩,
  -- 388 matrix[1159] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 14)
  ⟨[(46, 1), (296, -9), (297, -8), (298, -7), (299, -3), (300, -3), (301, -9), (302, -8), (303, -9), (304, -9), (305, -9)], 0⟩,
  -- 389 matrix[1161] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 14)
  ⟨[(62, 2), (94, -1), (300, 32)], 32⟩,
  -- 390 matrix[1164] upper · Q9ProfileRows.opposite_zero_of_mixed_degree_le_two(true, 15)
  ⟨[(47, 1)], 0⟩,
  -- 391 matrix[1165] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.1(true, 15, 0)
  ⟨[(31, 5), (95, 1)], 74⟩,
  -- 392 matrix[1166] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.2(true, 15, 0)
  ⟨[(31, 2), (47, 2), (63, 1)], 29⟩,
  -- 393 root lower column 5 · Q9ProfileRows.chosen_lower_mixed for .chosen false 5
  ⟨[(5, -1)], -1⟩,
  -- 394 root lower column 13 · Q9ProfileRows.chosen_lower_mixed for .chosen false 13
  ⟨[(13, -1)], -1⟩,
  -- 395 root lower column 14 · Q9ProfileRows.chosen_lower_mixed for .chosen false 14
  ⟨[(14, -1)], -1⟩,
  -- 396 root lower column 19 · Q9ProfileRows.chosen_lower_mixed for .chosen true 3
  ⟨[(19, -1)], -1⟩,
  -- 397 root lower column 21 · Q9ProfileRows.chosen_lower_mixed for .chosen true 5
  ⟨[(21, -1)], -1⟩,
  -- 398 root lower column 22 · Q9ProfileRows.chosen_lower_mixed for .chosen true 6
  ⟨[(22, -1)], -1⟩,
  -- 399 root lower column 25 · Q9ProfileRows.chosen_lower_mixed for .chosen true 9
  ⟨[(25, -1)], -1⟩,
  -- 400 root lower column 26 · Q9ProfileRows.chosen_lower_mixed for .chosen true 10
  ⟨[(26, -1)], -1⟩,
  -- 401 root lower column 28 · Q9ProfileRows.chosen_lower_mixed for .chosen true 12
  ⟨[(28, -1)], -1⟩,
  -- 402 root lower column 39 · Q9ProfileRows.eval_nonneg for .opposite false 7
  ⟨[(39, -1)], 0⟩,
  -- 403 root lower column 43 · Q9ProfileRows.eval_nonneg for .opposite false 11
  ⟨[(43, -1)], 0⟩,
  -- 404 root lower column 47 · Q9ProfileRows.eval_nonneg for .opposite false 15
  ⟨[(47, -1)], 0⟩,
  -- 405 root lower column 48 · Q9ProfileRows.eval_nonneg for .opposite true 0
  ⟨[(48, -1)], 0⟩,
  -- 406 root lower column 49 · Q9ProfileRows.eval_nonneg for .opposite true 1
  ⟨[(49, -1)], 0⟩,
  -- 407 root lower column 50 · Q9ProfileRows.eval_nonneg for .opposite true 2
  ⟨[(50, -1)], 0⟩,
  -- 408 root lower column 52 · Q9ProfileRows.eval_nonneg for .opposite true 4
  ⟨[(52, -1)], 0⟩,
  -- 409 root lower column 56 · Q9ProfileRows.eval_nonneg for .opposite true 8
  ⟨[(56, -1)], 0⟩,
  -- 410 root lower column 81 · Q9ProfileRows.eval_nonneg for .free true 1
  ⟨[(81, -1)], 0⟩,
  -- 411 root lower column 82 · Q9ProfileRows.eval_nonneg for .free true 2
  ⟨[(82, -1)], 0⟩,
  -- 412 root lower column 84 · Q9ProfileRows.eval_nonneg for .free true 4
  ⟨[(84, -1)], 0⟩,
  -- 413 root lower column 88 · Q9ProfileRows.eval_nonneg for .free true 8
  ⟨[(88, -1)], 0⟩,
  -- 414 root lower column 100 · Q9ProfileRows.eval_nonneg for .edge false 1 0
  ⟨[(100, -1)], 0⟩,
  -- 415 root lower column 105 · Q9ProfileRows.eval_nonneg for .edge false 2 1
  ⟨[(105, -1)], 0⟩,
  -- 416 root lower column 108 · Q9ProfileRows.eval_nonneg for .edge false 3 0
  ⟨[(108, -1)], 0⟩,
  -- 417 root lower column 109 · Q9ProfileRows.eval_nonneg for .edge false 3 1
  ⟨[(109, -1)], 0⟩,
  -- 418 root lower column 110 · Q9ProfileRows.eval_nonneg for .edge false 3 2
  ⟨[(110, -1)], 0⟩,
  -- 419 root lower column 111 · Q9ProfileRows.eval_nonneg for .edge false 3 3
  ⟨[(111, -1)], 0⟩,
  -- 420 root lower column 114 · Q9ProfileRows.eval_nonneg for .edge false 4 2
  ⟨[(114, -1)], 0⟩,
  -- 421 root lower column 116 · Q9ProfileRows.eval_nonneg for .edge false 5 0
  ⟨[(116, -1)], 0⟩,
  -- 422 root lower column 117 · Q9ProfileRows.eval_nonneg for .edge false 5 1
  ⟨[(117, -1)], 0⟩,
  -- 423 root lower column 118 · Q9ProfileRows.eval_nonneg for .edge false 5 2
  ⟨[(118, -1)], 0⟩,
  -- 424 root lower column 119 · Q9ProfileRows.eval_nonneg for .edge false 5 3
  ⟨[(119, -1)], 0⟩,
  -- 425 root lower column 120 · Q9ProfileRows.eval_nonneg for .edge false 6 0
  ⟨[(120, -1)], 0⟩,
  -- 426 root lower column 121 · Q9ProfileRows.eval_nonneg for .edge false 6 1
  ⟨[(121, -1)], 0⟩,
  -- 427 root lower column 122 · Q9ProfileRows.eval_nonneg for .edge false 6 2
  ⟨[(122, -1)], 0⟩,
  -- 428 root lower column 123 · Q9ProfileRows.eval_nonneg for .edge false 6 3
  ⟨[(123, -1)], 0⟩,
  -- 429 root lower column 124 · Q9ProfileRows.eval_nonneg for .edge false 7 0
  ⟨[(124, -1)], 0⟩,
  -- 430 root lower column 125 · Q9ProfileRows.eval_nonneg for .edge false 7 1
  ⟨[(125, -1)], 0⟩,
  -- 431 root lower column 126 · Q9ProfileRows.eval_nonneg for .edge false 7 2
  ⟨[(126, -1)], 0⟩,
  -- 432 root lower column 127 · Q9ProfileRows.eval_nonneg for .edge false 7 3
  ⟨[(127, -1)], 0⟩,
  -- 433 root lower column 131 · Q9ProfileRows.eval_nonneg for .edge false 8 3
  ⟨[(131, -1)], 0⟩,
  -- 434 root lower column 132 · Q9ProfileRows.eval_nonneg for .edge false 9 0
  ⟨[(132, -1)], 0⟩,
  -- 435 root lower column 133 · Q9ProfileRows.eval_nonneg for .edge false 9 1
  ⟨[(133, -1)], 0⟩,
  -- 436 root lower column 134 · Q9ProfileRows.eval_nonneg for .edge false 9 2
  ⟨[(134, -1)], 0⟩,
  -- 437 root lower column 135 · Q9ProfileRows.eval_nonneg for .edge false 9 3
  ⟨[(135, -1)], 0⟩,
  -- 438 root lower column 136 · Q9ProfileRows.eval_nonneg for .edge false 10 0
  ⟨[(136, -1)], 0⟩,
  -- 439 root lower column 137 · Q9ProfileRows.eval_nonneg for .edge false 10 1
  ⟨[(137, -1)], 0⟩,
  -- 440 root lower column 138 · Q9ProfileRows.eval_nonneg for .edge false 10 2
  ⟨[(138, -1)], 0⟩,
  -- 441 root lower column 139 · Q9ProfileRows.eval_nonneg for .edge false 10 3
  ⟨[(139, -1)], 0⟩,
  -- 442 root lower column 140 · Q9ProfileRows.eval_nonneg for .edge false 11 0
  ⟨[(140, -1)], 0⟩,
  -- 443 root lower column 141 · Q9ProfileRows.eval_nonneg for .edge false 11 1
  ⟨[(141, -1)], 0⟩,
  -- 444 root lower column 142 · Q9ProfileRows.eval_nonneg for .edge false 11 2
  ⟨[(142, -1)], 0⟩,
  -- 445 root lower column 143 · Q9ProfileRows.eval_nonneg for .edge false 11 3
  ⟨[(143, -1)], 0⟩,
  -- 446 root lower column 144 · Q9ProfileRows.eval_nonneg for .edge false 12 0
  ⟨[(144, -1)], 0⟩,
  -- 447 root lower column 145 · Q9ProfileRows.eval_nonneg for .edge false 12 1
  ⟨[(145, -1)], 0⟩,
  -- 448 root lower column 146 · Q9ProfileRows.eval_nonneg for .edge false 12 2
  ⟨[(146, -1)], 0⟩,
  -- 449 root lower column 147 · Q9ProfileRows.eval_nonneg for .edge false 12 3
  ⟨[(147, -1)], 0⟩,
  -- 450 root lower column 148 · Q9ProfileRows.eval_nonneg for .edge false 13 0
  ⟨[(148, -1)], 0⟩,
  -- 451 root lower column 149 · Q9ProfileRows.eval_nonneg for .edge false 13 1
  ⟨[(149, -1)], 0⟩,
  -- 452 root lower column 150 · Q9ProfileRows.eval_nonneg for .edge false 13 2
  ⟨[(150, -1)], 0⟩,
  -- 453 root lower column 151 · Q9ProfileRows.eval_nonneg for .edge false 13 3
  ⟨[(151, -1)], 0⟩,
  -- 454 root lower column 152 · Q9ProfileRows.eval_nonneg for .edge false 14 0
  ⟨[(152, -1)], 0⟩,
  -- 455 root lower column 153 · Q9ProfileRows.eval_nonneg for .edge false 14 1
  ⟨[(153, -1)], 0⟩,
  -- 456 root lower column 154 · Q9ProfileRows.eval_nonneg for .edge false 14 2
  ⟨[(154, -1)], 0⟩,
  -- 457 root lower column 155 · Q9ProfileRows.eval_nonneg for .edge false 14 3
  ⟨[(155, -1)], 0⟩,
  -- 458 root lower column 156 · Q9ProfileRows.eval_nonneg for .edge false 15 0
  ⟨[(156, -1)], 0⟩,
  -- 459 root lower column 157 · Q9ProfileRows.eval_nonneg for .edge false 15 1
  ⟨[(157, -1)], 0⟩,
  -- 460 root lower column 158 · Q9ProfileRows.eval_nonneg for .edge false 15 2
  ⟨[(158, -1)], 0⟩,
  -- 461 root lower column 159 · Q9ProfileRows.eval_nonneg for .edge false 15 3
  ⟨[(159, -1)], 0⟩,
  -- 462 root lower column 160 · Q9ProfileRows.eval_nonneg for .edge true 0 0
  ⟨[(160, -1)], 0⟩,
  -- 463 root lower column 162 · Q9ProfileRows.eval_nonneg for .edge true 0 2
  ⟨[(162, -1)], 0⟩,
  -- 464 root lower column 163 · Q9ProfileRows.eval_nonneg for .edge true 0 3
  ⟨[(163, -1)], 0⟩,
  -- 465 root lower column 164 · Q9ProfileRows.eval_nonneg for .edge true 1 0
  ⟨[(164, -1)], 0⟩,
  -- 466 root lower column 165 · Q9ProfileRows.eval_nonneg for .edge true 1 1
  ⟨[(165, -1)], 0⟩,
  -- 467 root lower column 167 · Q9ProfileRows.eval_nonneg for .edge true 1 3
  ⟨[(167, -1)], 0⟩,
  -- 468 root lower column 168 · Q9ProfileRows.eval_nonneg for .edge true 2 0
  ⟨[(168, -1)], 0⟩,
  -- 469 root lower column 169 · Q9ProfileRows.eval_nonneg for .edge true 2 1
  ⟨[(169, -1)], 0⟩,
  -- 470 root lower column 173 · Q9ProfileRows.eval_nonneg for .edge true 3 1
  ⟨[(173, -1)], 0⟩,
  -- 471 root lower column 174 · Q9ProfileRows.eval_nonneg for .edge true 3 2
  ⟨[(174, -1)], 0⟩,
  -- 472 root lower column 175 · Q9ProfileRows.eval_nonneg for .edge true 3 3
  ⟨[(175, -1)], 0⟩,
  -- 473 root lower column 176 · Q9ProfileRows.eval_nonneg for .edge true 4 0
  ⟨[(176, -1)], 0⟩,
  -- 474 root lower column 177 · Q9ProfileRows.eval_nonneg for .edge true 4 1
  ⟨[(177, -1)], 0⟩,
  -- 475 root lower column 178 · Q9ProfileRows.eval_nonneg for .edge true 4 2
  ⟨[(178, -1)], 0⟩,
  -- 476 root lower column 179 · Q9ProfileRows.eval_nonneg for .edge true 4 3
  ⟨[(179, -1)], 0⟩,
  -- 477 root lower column 180 · Q9ProfileRows.eval_nonneg for .edge true 5 0
  ⟨[(180, -1)], 0⟩,
  -- 478 root lower column 181 · Q9ProfileRows.eval_nonneg for .edge true 5 1
  ⟨[(181, -1)], 0⟩,
  -- 479 root lower column 182 · Q9ProfileRows.eval_nonneg for .edge true 5 2
  ⟨[(182, -1)], 0⟩,
  -- 480 root lower column 183 · Q9ProfileRows.eval_nonneg for .edge true 5 3
  ⟨[(183, -1)], 0⟩,
  -- 481 root lower column 184 · Q9ProfileRows.eval_nonneg for .edge true 6 0
  ⟨[(184, -1)], 0⟩,
  -- 482 root lower column 185 · Q9ProfileRows.eval_nonneg for .edge true 6 1
  ⟨[(185, -1)], 0⟩,
  -- 483 root lower column 186 · Q9ProfileRows.eval_nonneg for .edge true 6 2
  ⟨[(186, -1)], 0⟩,
  -- 484 root lower column 187 · Q9ProfileRows.eval_nonneg for .edge true 6 3
  ⟨[(187, -1)], 0⟩,
  -- 485 root lower column 191 · Q9ProfileRows.eval_nonneg for .edge true 7 3
  ⟨[(191, -1)], 0⟩,
  -- 486 root lower column 192 · Q9ProfileRows.eval_nonneg for .edge true 8 0
  ⟨[(192, -1)], 0⟩,
  -- 487 root lower column 194 · Q9ProfileRows.eval_nonneg for .edge true 8 2
  ⟨[(194, -1)], 0⟩,
  -- 488 root lower column 195 · Q9ProfileRows.eval_nonneg for .edge true 8 3
  ⟨[(195, -1)], 0⟩,
  -- 489 root lower column 196 · Q9ProfileRows.eval_nonneg for .edge true 9 0
  ⟨[(196, -1)], 0⟩,
  -- 490 root lower column 197 · Q9ProfileRows.eval_nonneg for .edge true 9 1
  ⟨[(197, -1)], 0⟩,
  -- 491 root lower column 198 · Q9ProfileRows.eval_nonneg for .edge true 9 2
  ⟨[(198, -1)], 0⟩,
  -- 492 root lower column 199 · Q9ProfileRows.eval_nonneg for .edge true 9 3
  ⟨[(199, -1)], 0⟩,
  -- 493 root lower column 200 · Q9ProfileRows.eval_nonneg for .edge true 10 0
  ⟨[(200, -1)], 0⟩,
  -- 494 root lower column 201 · Q9ProfileRows.eval_nonneg for .edge true 10 1
  ⟨[(201, -1)], 0⟩,
  -- 495 root lower column 202 · Q9ProfileRows.eval_nonneg for .edge true 10 2
  ⟨[(202, -1)], 0⟩,
  -- 496 root lower column 203 · Q9ProfileRows.eval_nonneg for .edge true 10 3
  ⟨[(203, -1)], 0⟩,
  -- 497 root lower column 206 · Q9ProfileRows.eval_nonneg for .edge true 11 2
  ⟨[(206, -1)], 0⟩,
  -- 498 root lower column 208 · Q9ProfileRows.eval_nonneg for .edge true 12 0
  ⟨[(208, -1)], 0⟩,
  -- 499 root lower column 209 · Q9ProfileRows.eval_nonneg for .edge true 12 1
  ⟨[(209, -1)], 0⟩,
  -- 500 root lower column 210 · Q9ProfileRows.eval_nonneg for .edge true 12 2
  ⟨[(210, -1)], 0⟩,
  -- 501 root lower column 211 · Q9ProfileRows.eval_nonneg for .edge true 12 3
  ⟨[(211, -1)], 0⟩,
  -- 502 root lower column 212 · Q9ProfileRows.eval_nonneg for .edge true 13 0
  ⟨[(212, -1)], 0⟩,
  -- 503 root lower column 213 · Q9ProfileRows.eval_nonneg for .edge true 13 1
  ⟨[(213, -1)], 0⟩,
  -- 504 root lower column 214 · Q9ProfileRows.eval_nonneg for .edge true 13 2
  ⟨[(214, -1)], 0⟩,
  -- 505 root lower column 215 · Q9ProfileRows.eval_nonneg for .edge true 13 3
  ⟨[(215, -1)], 0⟩,
  -- 506 root lower column 216 · Q9ProfileRows.eval_nonneg for .edge true 14 0
  ⟨[(216, -1)], 0⟩,
  -- 507 root lower column 217 · Q9ProfileRows.eval_nonneg for .edge true 14 1
  ⟨[(217, -1)], 0⟩,
  -- 508 root lower column 218 · Q9ProfileRows.eval_nonneg for .edge true 14 2
  ⟨[(218, -1)], 0⟩,
  -- 509 root lower column 219 · Q9ProfileRows.eval_nonneg for .edge true 14 3
  ⟨[(219, -1)], 0⟩,
  -- 510 root lower column 226 · Q9ProfileRows.eval_nonneg for .mix 3 1 1
  ⟨[(226, -1)], 0⟩,
  -- 511 root lower column 227 · Q9ProfileRows.eval_nonneg for .mix 3 1 2
  ⟨[(227, -1)], 0⟩,
  -- 512 root lower column 228 · Q9ProfileRows.eval_nonneg for .mix 3 1 3
  ⟨[(228, -1)], 0⟩,
  -- 513 root lower column 229 · Q9ProfileRows.eval_nonneg for .mix 3 1 4
  ⟨[(229, -1)], 0⟩,
  -- 514 root lower column 230 · Q9ProfileRows.eval_nonneg for .mix 3 1 5
  ⟨[(230, -1)], 0⟩,
  -- 515 root lower column 231 · Q9ProfileRows.eval_nonneg for .mix 3 2 1
  ⟨[(231, -1)], 0⟩,
  -- 516 root lower column 232 · Q9ProfileRows.eval_nonneg for .mix 3 2 2
  ⟨[(232, -1)], 0⟩,
  -- 517 root lower column 233 · Q9ProfileRows.eval_nonneg for .mix 3 3 1
  ⟨[(233, -1)], 0⟩,
  -- 518 root lower column 234 · Q9ProfileRows.eval_nonneg for .mix 3 4 1
  ⟨[(234, -1)], 0⟩,
  -- 519 root lower column 235 · Q9ProfileRows.eval_nonneg for .mix 3 5 1
  ⟨[(235, -1)], 0⟩,
  -- 520 root lower column 236 · Q9ProfileRows.eval_nonneg for .mix 5 1 1
  ⟨[(236, -1)], 0⟩,
  -- 521 root lower column 237 · Q9ProfileRows.eval_nonneg for .mix 5 1 2
  ⟨[(237, -1)], 0⟩,
  -- 522 root lower column 238 · Q9ProfileRows.eval_nonneg for .mix 5 1 3
  ⟨[(238, -1)], 0⟩,
  -- 523 root lower column 239 · Q9ProfileRows.eval_nonneg for .mix 5 1 4
  ⟨[(239, -1)], 0⟩,
  -- 524 root lower column 240 · Q9ProfileRows.eval_nonneg for .mix 5 1 5
  ⟨[(240, -1)], 0⟩,
  -- 525 root lower column 241 · Q9ProfileRows.eval_nonneg for .mix 5 2 1
  ⟨[(241, -1)], 0⟩,
  -- 526 root lower column 242 · Q9ProfileRows.eval_nonneg for .mix 5 2 2
  ⟨[(242, -1)], 0⟩,
  -- 527 root lower column 243 · Q9ProfileRows.eval_nonneg for .mix 5 3 1
  ⟨[(243, -1)], 0⟩,
  -- 528 root lower column 244 · Q9ProfileRows.eval_nonneg for .mix 5 4 1
  ⟨[(244, -1)], 0⟩,
  -- 529 root lower column 245 · Q9ProfileRows.eval_nonneg for .mix 5 5 1
  ⟨[(245, -1)], 0⟩,
  -- 530 root lower column 246 · Q9ProfileRows.eval_nonneg for .mix 6 1 1
  ⟨[(246, -1)], 0⟩,
  -- 531 root lower column 247 · Q9ProfileRows.eval_nonneg for .mix 6 1 2
  ⟨[(247, -1)], 0⟩,
  -- 532 root lower column 248 · Q9ProfileRows.eval_nonneg for .mix 6 1 3
  ⟨[(248, -1)], 0⟩,
  -- 533 root lower column 249 · Q9ProfileRows.eval_nonneg for .mix 6 1 4
  ⟨[(249, -1)], 0⟩,
  -- 534 root lower column 251 · Q9ProfileRows.eval_nonneg for .mix 6 2 1
  ⟨[(251, -1)], 0⟩,
  -- 535 root lower column 252 · Q9ProfileRows.eval_nonneg for .mix 6 2 2
  ⟨[(252, -1)], 0⟩,
  -- 536 root lower column 253 · Q9ProfileRows.eval_nonneg for .mix 6 3 1
  ⟨[(253, -1)], 0⟩,
  -- 537 root lower column 254 · Q9ProfileRows.eval_nonneg for .mix 6 4 1
  ⟨[(254, -1)], 0⟩,
  -- 538 root lower column 255 · Q9ProfileRows.eval_nonneg for .mix 6 5 1
  ⟨[(255, -1)], 0⟩,
  -- 539 root lower column 256 · Q9ProfileRows.eval_nonneg for .mix 9 1 1
  ⟨[(256, -1)], 0⟩,
  -- 540 root lower column 257 · Q9ProfileRows.eval_nonneg for .mix 9 1 2
  ⟨[(257, -1)], 0⟩,
  -- 541 root lower column 258 · Q9ProfileRows.eval_nonneg for .mix 9 1 3
  ⟨[(258, -1)], 0⟩,
  -- 542 root lower column 259 · Q9ProfileRows.eval_nonneg for .mix 9 1 4
  ⟨[(259, -1)], 0⟩,
  -- 543 root lower column 261 · Q9ProfileRows.eval_nonneg for .mix 9 2 1
  ⟨[(261, -1)], 0⟩,
  -- 544 root lower column 262 · Q9ProfileRows.eval_nonneg for .mix 9 2 2
  ⟨[(262, -1)], 0⟩,
  -- 545 root lower column 263 · Q9ProfileRows.eval_nonneg for .mix 9 3 1
  ⟨[(263, -1)], 0⟩,
  -- 546 root lower column 264 · Q9ProfileRows.eval_nonneg for .mix 9 4 1
  ⟨[(264, -1)], 0⟩,
  -- 547 root lower column 266 · Q9ProfileRows.eval_nonneg for .mix 10 1 1
  ⟨[(266, -1)], 0⟩,
  -- 548 root lower column 267 · Q9ProfileRows.eval_nonneg for .mix 10 1 2
  ⟨[(267, -1)], 0⟩,
  -- 549 root lower column 268 · Q9ProfileRows.eval_nonneg for .mix 10 1 3
  ⟨[(268, -1)], 0⟩,
  -- 550 root lower column 269 · Q9ProfileRows.eval_nonneg for .mix 10 1 4
  ⟨[(269, -1)], 0⟩,
  -- 551 root lower column 271 · Q9ProfileRows.eval_nonneg for .mix 10 2 1
  ⟨[(271, -1)], 0⟩,
  -- 552 root lower column 272 · Q9ProfileRows.eval_nonneg for .mix 10 2 2
  ⟨[(272, -1)], 0⟩,
  -- 553 root lower column 273 · Q9ProfileRows.eval_nonneg for .mix 10 3 1
  ⟨[(273, -1)], 0⟩,
  -- 554 root lower column 274 · Q9ProfileRows.eval_nonneg for .mix 10 4 1
  ⟨[(274, -1)], 0⟩,
  -- 555 root lower column 276 · Q9ProfileRows.eval_nonneg for .mix 12 1 1
  ⟨[(276, -1)], 0⟩,
  -- 556 root lower column 277 · Q9ProfileRows.eval_nonneg for .mix 12 1 2
  ⟨[(277, -1)], 0⟩,
  -- 557 root lower column 278 · Q9ProfileRows.eval_nonneg for .mix 12 1 3
  ⟨[(278, -1)], 0⟩,
  -- 558 root lower column 279 · Q9ProfileRows.eval_nonneg for .mix 12 1 4
  ⟨[(279, -1)], 0⟩,
  -- 559 root lower column 281 · Q9ProfileRows.eval_nonneg for .mix 12 2 1
  ⟨[(281, -1)], 0⟩,
  -- 560 root lower column 282 · Q9ProfileRows.eval_nonneg for .mix 12 2 2
  ⟨[(282, -1)], 0⟩,
  -- 561 root lower column 283 · Q9ProfileRows.eval_nonneg for .mix 12 3 1
  ⟨[(283, -1)], 0⟩,
  -- 562 root lower column 284 · Q9ProfileRows.eval_nonneg for .mix 12 4 1
  ⟨[(284, -1)], 0⟩,
  -- 563 root lower column 286 · Q9ProfileRows.eval_nonneg for .mix 13 1 1
  ⟨[(286, -1)], 0⟩,
  -- 564 root lower column 287 · Q9ProfileRows.eval_nonneg for .mix 13 1 2
  ⟨[(287, -1)], 0⟩,
  -- 565 root lower column 288 · Q9ProfileRows.eval_nonneg for .mix 13 1 3
  ⟨[(288, -1)], 0⟩,
  -- 566 root lower column 289 · Q9ProfileRows.eval_nonneg for .mix 13 1 4
  ⟨[(289, -1)], 0⟩,
  -- 567 root lower column 291 · Q9ProfileRows.eval_nonneg for .mix 13 2 1
  ⟨[(291, -1)], 0⟩,
  -- 568 root lower column 292 · Q9ProfileRows.eval_nonneg for .mix 13 2 2
  ⟨[(292, -1)], 0⟩,
  -- 569 root lower column 293 · Q9ProfileRows.eval_nonneg for .mix 13 3 1
  ⟨[(293, -1)], 0⟩,
  -- 570 root lower column 294 · Q9ProfileRows.eval_nonneg for .mix 13 4 1
  ⟨[(294, -1)], 0⟩,
  -- 571 root lower column 295 · Q9ProfileRows.eval_nonneg for .mix 13 5 1
  ⟨[(295, -1)], 0⟩,
  -- 572 root lower column 296 · Q9ProfileRows.eval_nonneg for .mix 14 1 1
  ⟨[(296, -1)], 0⟩,
  -- 573 root lower column 297 · Q9ProfileRows.eval_nonneg for .mix 14 1 2
  ⟨[(297, -1)], 0⟩,
  -- 574 root lower column 298 · Q9ProfileRows.eval_nonneg for .mix 14 1 3
  ⟨[(298, -1)], 0⟩,
  -- 575 root lower column 299 · Q9ProfileRows.eval_nonneg for .mix 14 1 4
  ⟨[(299, -1)], 0⟩,
  -- 576 root lower column 301 · Q9ProfileRows.eval_nonneg for .mix 14 2 1
  ⟨[(301, -1)], 0⟩,
  -- 577 root lower column 302 · Q9ProfileRows.eval_nonneg for .mix 14 2 2
  ⟨[(302, -1)], 0⟩,
  -- 578 root lower column 303 · Q9ProfileRows.eval_nonneg for .mix 14 3 1
  ⟨[(303, -1)], 0⟩,
  -- 579 root lower column 304 · Q9ProfileRows.eval_nonneg for .mix 14 4 1
  ⟨[(304, -1)], 0⟩,
  -- 580 root lower column 305 · Q9ProfileRows.eval_nonneg for .mix 14 5 1
  ⟨[(305, -1)], 0⟩,
  -- 581 root upper column 3 · Q9ProfileRows.chosen_upper_mixed for .chosen false 3
  ⟨[(3, 1)], 5⟩,
  -- 582 root upper column 5 · Q9ProfileRows.chosen_upper_mixed for .chosen false 5
  ⟨[(5, 1)], 5⟩,
  -- 583 root upper column 6 · Q9ProfileRows.chosen_upper_mixed for .chosen false 6
  ⟨[(6, 1)], 5⟩,
  -- 584 root upper column 7 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 7
  ⟨[(7, 1)], 0⟩,
  -- 585 root upper column 10 · Q9ProfileRows.chosen_upper_mixed for .chosen false 10
  ⟨[(10, 1)], 5⟩,
  -- 586 root upper column 11 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 11
  ⟨[(11, 1)], 0⟩,
  -- 587 root upper column 15 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 15
  ⟨[(15, 1)], 0⟩,
  -- 588 root upper column 16 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 0
  ⟨[(16, 1)], 0⟩,
  -- 589 root upper column 17 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 1
  ⟨[(17, 1)], 0⟩,
  -- 590 root upper column 18 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 2
  ⟨[(18, 1)], 0⟩,
  -- 591 root upper column 20 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 4
  ⟨[(20, 1)], 0⟩,
  -- 592 root upper column 21 · Q9ProfileRows.chosen_upper_mixed for .chosen true 5
  ⟨[(21, 1)], 5⟩,
  -- 593 root upper column 22 · Q9ProfileRows.chosen_upper_mixed for .chosen true 6
  ⟨[(22, 1)], 5⟩,
  -- 594 root upper column 24 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 8
  ⟨[(24, 1)], 0⟩,
  -- 595 root upper column 29 · Q9ProfileRows.chosen_upper_mixed for .chosen true 13
  ⟨[(29, 1)], 5⟩,
  -- 596 root upper column 30 · Q9ProfileRows.chosen_upper_mixed for .chosen true 14
  ⟨[(30, 1)], 5⟩,
  -- 597 root upper column 232 · Q9ProfileRows.mix_upper for .mix 3 2 2
  ⟨[(232, 1)], 1⟩,
  -- 598 root upper column 234 · Q9ProfileRows.mix_upper for .mix 3 4 1
  ⟨[(234, 1)], 1⟩,
  -- 599 root upper column 239 · Q9ProfileRows.mix_upper for .mix 5 1 4
  ⟨[(239, 1)], 1⟩,
  -- 600 root upper column 249 · Q9ProfileRows.mix_upper for .mix 6 1 4
  ⟨[(249, 1)], 1⟩,
  -- 601 root upper column 289 · Q9ProfileRows.mix_upper for .mix 13 1 4
  ⟨[(289, 1)], 1⟩
]

private def node17 : Refutation 313 :=
  (.combination [
    (0, 2894834105), (1, 2760433946), (2, 177684826), (4, 86684520), (6, 6301648267), (8, 2760433946),
    (9, 5145878455), (10, 99221908), (12, 128821924), (13, 1618144863), (14, 2058351382), (16, 1208164008),
    (17, 718560724), (18, 45182474), (20, 76774962), (22, 11451457), (25, 26154306), (26, 82788237),
    (27, 127970711), (32, 39169199), (34, 6013275), (36, 530651225), (37, 52308612), (40, 26154306),
    (41, 71336780), (42, 530651225), (46, 17464732), (48, 581271881), (53, 37605763), (54, 82788237),
    (56, 52308612), (59, 136660285), (61, 91477811), (63, 19028168), (65, 26154306), (69, 27717742),
    (71, 17464732), (74, 52308612), (75, 553554139), (77, 11451457), (78, 56633931), (83, 110505979),
    (86, 65323505), (88, 52308612), (90, 45182474), (98, 45182474), (102, 8689574), (103, 509935101),
    (104, 33731017), (105, 11451457), (107, 52308612), (111, 65323505), (113, 162814591), (119, 45182474),
    (123, 22635688), (125, 22546786), (128, 128727446), (130, 1450364012), (131, 365012761), (134, 77604434),
    (136, 367971088), (147, 291988275), (148, 27298870), (149, 331786674), (154, 214383841), (157, 214383841),
    (159, 13191140), (160, 222306137), (161, 222306137), (164, 8885544), (168, 367971088), (172, 140396107),
    (173, 140396107), (175, 209114997), (176, 722751036), (182, 514294412), (183, 367971088), (184, 359085544),
    (185, 436689978), (187, 436689978), (193, 8885544), (196, 376856632), (198, 140396107), (199, 140396107),
    (200, 218000541), (201, 945057173), (207, 514294412), (208, 367971088), (209, 359085544), (210, 436689978),
    (213, 436689978), (219, 8885544), (223, 376856632), (226, 140396107), (227, 140396107), (228, 218000541),
    (229, 945057173), (232, 359085544), (235, 359085544), (236, 155208868), (241, 436689978), (243, 436689978),
    (247, 8885544), (251, 727056632), (255, 140396107), (256, 140396107), (257, 209114997), (258, 945057173),
    (261, 5891705841), (262, 959799297), (264, 736600549), (265, 932571064), (267, 8233405528), (268, 3087527073),
    (269, 1029175691), (271, 838504151), (273, 14171714033), (274, 1618144863), (275, 2760433946), (277, 11447198332),
    (278, 1008405944), (279, 1193521444), (280, 454592018), (281, 657779798), (282, 888462517), (284, 13590396146),
    (285, 1591990557), (286, 2760433946), (288, 14104813837), (289, 1343711430), (290, 1450364012), (291, 583013302),
    (292, 786201082), (293, 16267393722), (294, 1361665671), (295, 2682829512), (296, 14812761), (297, 13564241840),
    (298, 1832155203), (299, 2760433946), (301, 13693861222), (302, 1479258852), (303, 1450364012), (304, 583013302),
    (305, 543226473), (306, 242974609), (321, 856041360), (322, 142673560), (334, 36047531), (344, 128421284),
    (347, 553023525), (350, 197130026), (357, 142673560), (358, 643919087), (372, 142673560), (374, 90364948),
    (376, 78505794), (379, 39274335), (380, 203700274), (387, 548744515), (389, 8885544), (390, 135504546),
    (393, 318889935), (395, 8885544), (396, 96273087), (397, 738102334), (401, 230116951), (405, 8885544),
    (418, 15246162), (419, 67640358), (421, 226815448), (424, 225056042), (425, 146593124), (427, 8885544),
    (430, 243914872), (431, 113267862), (432, 130647010), (435, 8689574), (436, 90364948), (437, 296223484),
    (438, 165576474), (439, 142673560), (441, 113267862), (442, 113267862), (443, 90364948), (445, 130647010),
    (448, 76418834), (450, 243914872), (451, 121957436), (453, 142673560), (454, 121957436), (455, 113267862),
    (457, 142673560), (458, 121957436), (460, 67729260), (464, 90364948), (465, 142673560), (466, 153549924),
    (467, 99321748), (470, 99321748), (471, 22902914), (473, 52308612), (474, 54228176), (476, 22635688),
    (477, 66254726), (481, 136779407), (484, 62791673), (493, 359085544), (494, 209114997), (495, 222306137),
    (497, 53906129), (505, 359085544), (506, 209114997), (508, 222306137), (509, 53906129), (516, 359085544),
    (517, 359085544), (519, 209114997), (522, 62791673), (526, 4116702764), (527, 3087527073), (528, 2058351382),
    (529, 1029175691), (531, 1029175691), (536, 4854434589), (537, 2642745158), (538, 431055727), (541, 3236289726),
    (542, 1024600295), (543, 1618144863), (546, 1206849760), (547, 603424880), (549, 257680776), (550, 653035834),
    (551, 49610954), (552, 99221908), (555, 6367962228), (556, 3926418217), (557, 1484874206), (559, 4775971671),
    (560, 2334427660), (561, 3183981114), (562, 1591990557), (563, 1699081082), (564, 928003459), (565, 156925836),
    (566, 257680776), (567, 938382954), (568, 167305331), (569, 177684826), (571, 5357786118), (572, 3427871701),
    (573, 1497957284), (574, 1797162630), (575, 4010933208), (576, 2081018791), (577, 2664080298), (578, 1332040149),
    (579, 6900600132), (580, 4370283137), (581, 1839966142), (583, 5068444929), (584, 2538127934), (585, 3236289726),
    (586, 1404134523), (588, 2019038828), (589, 1151688118), (590, 284337408), (592, 1122793278), (593, 255442568),
    (594, 226547728), (600, 982557619), (602, 1076135023), (603, 375622827), (604, 517863585), (605, 1814718400),
    (606, 517792948), (607, 1596368337), (610, 1803252539), (615, 134400159)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node17_checked : check (⟨[(240, 1)], 0⟩ :: ⟨[(260, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 27⟩ :: ⟨[(290, 1)], 0⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node17 = true :=
  by decide +kernel

private def node18 : Refutation 313 :=
  (.combination [
    (0, 163464226), (1, 11016012), (2, 9538161), (6, 29060439), (8, 22921128), (9, 17906946),
    (10, 6321780), (12, 12764064), (13, 14655748), (14, 6753453), (16, 13616305), (17, 1039443),
    (20, 346481), (23, 346481), (26, 1984186), (27, 1984186), (28, 1637705), (29, 1445742),
    (30, 1637705), (40, 538444), (41, 538444), (42, 191963), (43, 191963), (59, 346481),
    (61, 346481), (70, 346481), (71, 346481), (74, 692962), (77, 1984186), (78, 1984186),
    (80, 1637705), (81, 1445742), (82, 1637705), (91, 538444), (92, 538444), (94, 191963),
    (97, 191963), (111, 346481), (113, 346481), (124, 346481), (125, 346481), (128, 692962),
    (130, 14030245), (132, 304541), (135, 55430), (136, 2152600), (146, 724591), (148, 81243),
    (149, 2071357), (154, 780021), (157, 780021), (168, 2152600), (169, 398877), (170, 398877),
    (172, 2389131), (173, 2389131), (175, 2333701), (176, 5321752), (182, 724591), (183, 2551477),
    (184, 724591), (185, 780021), (187, 780021), (194, 398877), (196, 2152600), (198, 2389131),
    (199, 2389131), (200, 2732578), (201, 5321752), (207, 724591), (208, 2551477), (209, 724591),
    (210, 780021), (213, 780021), (221, 398877), (223, 2152600), (226, 2389131), (227, 2389131),
    (228, 2732578), (229, 5321752), (232, 724591), (235, 724591), (237, 1428009), (241, 780021),
    (243, 780021), (246, 398877), (251, 2478314), (255, 2389131), (256, 2389131), (257, 2333701),
    (258, 5321752), (261, 43274282), (262, 6320255), (263, 671746), (264, 2677148), (265, 4100517),
    (267, 56966592), (268, 13616305), (269, 6862852), (270, 1231406), (271, 2677148), (273, 73278740),
    (274, 14655748), (275, 14655748), (277, 88069275), (278, 13616305), (279, 15226876), (280, 1231406),
    (281, 6862852), (282, 6992001), (284, 108546165), (285, 13616305), (286, 16370308), (287, 2677148),
    (288, 102598233), (289, 12000973), (290, 15226876), (291, 1231406), (292, 6862852), (293, 109807884),
    (294, 13616305), (295, 17632027), (297, 97680492), (298, 14655748), (299, 16370308), (301, 89679846),
    (302, 15226876), (303, 15226876), (304, 1231406), (305, 6862852), (309, 65634942), (310, 10939157),
    (312, 2046627), (313, 11567433), (314, 2269010), (316, 65634942), (318, 10939157), (320, 4030476),
    (322, 671746), (350, 5631446), (373, 2677148), (386, 1338574), (388, 1338574), (389, 398877),
    (395, 398877), (396, 2869111), (397, 2677148), (405, 398877), (411, 1610571), (418, 4783966),
    (419, 5631446), (420, 4783966), (421, 5143942), (424, 829089), (425, 5143942), (430, 2330667),
    (431, 1445742), (432, 884925), (434, 692962), (436, 2330667), (437, 692962), (438, 692962),
    (439, 692962), (441, 692962), (443, 884925), (450, 2330667), (455, 1445742), (458, 884925),
    (460, 692962), (464, 2330667), (466, 692962), (467, 692962), (468, 692962), (470, 692962),
    (472, 884925), (481, 835451), (482, 1016552), (484, 2444561), (493, 835451), (494, 1016552),
    (497, 2444561), (505, 835451), (506, 1016552), (509, 2444561), (516, 724591), (517, 724591),
    (518, 110860), (519, 1016552), (522, 2843438), (526, 18016345), (527, 12384899), (528, 6753453),
    (529, 2353413), (531, 5631446), (536, 43967244), (537, 29311496), (538, 14655748), (541, 29311496),
    (542, 14655748), (543, 14655748), (546, 40755004), (547, 26759534), (548, 12764064), (550, 28370105),
    (551, 14374635), (552, 15985206), (553, 4831713), (555, 38402332), (556, 24709172), (557, 11016012),
    (559, 27463175), (560, 13770015), (561, 16524018), (562, 8262009), (563, 31077295), (564, 19950936),
    (565, 8824577), (566, 7536957), (567, 20307728), (568, 9181369), (569, 9538161), (571, 54465220),
    (572, 39510341), (573, 24555462), (574, 17632027), (575, 40848915), (576, 25894036), (577, 27232610),
    (578, 13616305), (579, 42560104), (580, 26189796), (581, 9819488), (583, 30581504), (584, 14211196),
    (585, 18602904), (586, 14655748), (588, 40755004), (589, 26759534), (590, 12764064), (592, 26759534),
    (593, 12764064), (594, 12764064), (600, 6406972), (602, 6753453), (603, 6406972), (604, 7172332),
    (605, 13693160), (606, 10727482), (607, 15353756), (608, 5730282), (610, 11038903), (617, 6550820)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node18_checked : check (⟨[(240, -1)], -1⟩ :: ⟨[(260, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 27⟩ :: ⟨[(290, 1)], 0⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node18 = true :=
  by decide +kernel

private def node16 : Refutation 313 :=
  .split 240 0 node17 node18

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node16_checked : check (⟨[(260, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 27⟩ :: ⟨[(290, 1)], 0⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node16 = true :=
  Bool.and_eq_true_iff.mpr ⟨node17_checked, node18_checked⟩

private def node19 : Refutation 313 :=
  (.combination [
    (0, 7717774365), (1, 294656040), (5, 1278626160), (7, 765016980), (8, 799141350), (9, 347762940),
    (11, 541094400), (12, 614005140), (13, 319656540), (15, 620124750), (16, 59428530), (20, 19809510),
    (25, 55696410), (26, 55696410), (27, 75505920), (28, 44804970), (30, 75505920), (31, 19809510),
    (34, 19809510), (39, 30700950), (40, 30700950), (41, 30700950), (43, 30700950), (48, 39619020),
    (52, 55696410), (53, 55696410), (55, 75505920), (56, 44804970), (57, 75505920), (58, 19809510),
    (60, 19809510), (63, 30700950), (64, 30700950), (66, 30700950), (67, 30700950), (73, 39619020),
    (75, 19809510), (78, 19809510), (82, 19809510), (85, 19809510), (94, 39619020), (101, 39619020),
    (103, 19809510), (105, 19809510), (110, 19809510), (112, 19809510), (120, 39619020), (127, 39619020),
    (129, 680174460), (133, 4219670), (135, 13726300), (145, 30011065), (148, 10543400), (153, 25791395),
    (156, 25791395), (159, 2489445), (160, 2489445), (163, 3182900), (167, 13726300), (168, 13726300),
    (169, 13726300), (171, 113362410), (172, 113362410), (174, 114399180), (175, 152880105), (181, 32500510),
    (182, 27452600), (184, 28280840), (186, 28280840), (192, 3182900), (193, 13726300), (195, 16909200),
    (197, 113362410), (198, 113362410), (199, 131308380), (200, 155369550), (206, 32500510), (207, 27452600),
    (209, 28280840), (212, 28280840), (218, 3182900), (220, 13726300), (222, 16909200), (225, 113362410),
    (226, 113362410), (227, 131308380), (228, 155369550), (235, 32500510), (236, 10543400), (240, 28280840),
    (242, 28280840), (245, 13726300), (246, 3182900), (254, 113362410), (255, 113362410), (256, 114399180),
    (257, 155369550), (260, 2058469350), (262, 226517760), (263, 75505920), (264, 196336350), (266, 3171345240),
    (267, 659743770), (268, 340087230), (269, 90129480), (270, 226517760), (272, 4228331520), (273, 679553280),
    (274, 765016980), (275, 32774070), (276, 4780727070), (277, 528021900), (278, 721353360), (279, 90129480),
    (280, 340087230), (281, 75505920), (283, 4268573925), (284, 679553280), (285, 870807525), (287, 4536581490),
    (288, 659743770), (289, 721353360), (290, 90129480), (291, 340087230), (292, 4498302162), (293, 703414008),
    (294, 723218370), (296, 4374364470), (297, 679553280), (298, 765016980), (300, 4598191080), (301, 721353360),
    (302, 721353360), (303, 90129480), (304, 340087230), (306, 3624284160), (309, 604047360), (310, 490366800),
    (313, 81727800), (315, 699468840), (316, 433119960), (317, 188764800), (318, 3624284160), (321, 604047360),
    (349, 249957750), (352, 37752960), (369, 7953576), (370, 7953576), (372, 70527030), (386, 42731850),
    (388, 16909200), (389, 106206870), (391, 35263515), (393, 35263515), (394, 16909200), (396, 59598768),
    (404, 16909200), (410, 61609590), (417, 249957750), (418, 280658700), (419, 280658700), (420, 212791460),
    (422, 61845070), (423, 209608560), (424, 58596720), (426, 3182900), (429, 75505920), (430, 5185950),
    (431, 30700950), (436, 75505920), (441, 5185950), (444, 30700950), (448, 75505920), (456, 30700950),
    (464, 75505920), (472, 30700950), (480, 21571725), (481, 125427505), (483, 109142740), (492, 24061170),
    (493, 127916950), (494, 2489445), (496, 105959840), (504, 24061170), (505, 127916950), (507, 2489445),
    (508, 105959840), (517, 24061170), (518, 127916950), (521, 122869040), (525, 819572040), (526, 569614290),
    (527, 319656540), (528, 159828270), (530, 249957750), (535, 1907563560), (536, 1218052500), (537, 528541440),
    (540, 1260784350), (541, 571273290), (542, 614005140), (545, 1223547780), (546, 698530770), (547, 173513760),
    (548, 57246840), (549, 785655360), (550, 260638350), (551, 347762940), (554, 2718213120), (555, 1847405595),
    (556, 976598070), (557, 105790545), (558, 2038659840), (559, 1167852315), (560, 1359106560), (561, 679553280),
    (562, 1803542160), (563, 1172318280), (564, 541094400), (566, 1233927870), (567, 602703990), (568, 664313580),
    (569, 184828770), (570, 2535280872), (571, 1871661270), (572, 1208041668), (573, 723218370), (574, 1831866864),
    (575, 1168247262), (576, 1128452856), (577, 425038848), (578, 2295050940), (579, 1530033960), (580, 765016980),
    (582, 1686024690), (583, 921007710), (584, 1076998440), (585, 679553280), (587, 1803542160), (588, 1172318280),
    (589, 541094400), (591, 1172318280), (592, 541094400), (593, 541094400), (599, 319656540), (601, 319656540),
    (602, 319656540), (603, 257150005), (604, 687021615), (605, 511290710), (606, 513609810), (609, 664621650)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node19_checked : check (⟨[(260, -1)], -1⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 27⟩ :: ⟨[(290, 1)], 0⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node19 = true :=
  by decide +kernel

private def node15 : Refutation 313 :=
  .split 260 0 node16 node19

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node15_checked : check (⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 27⟩ :: ⟨[(290, 1)], 0⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node15 = true :=
  Bool.and_eq_true_iff.mpr ⟨node16_checked, node19_checked⟩

private def node20 : Refutation 313 :=
  (.combination [
    (0, 527112550), (4, 235897392), (6, 52153230), (7, 179821362), (8, 17931960), (10, 18864960),
    (11, 51220230), (12, 71707764), (14, 61976976), (15, 25279248), (16, 1082660), (18, 1991560),
    (19, 1082660), (21, 5574958), (22, 1082660), (24, 5574958), (25, 6657618), (26, 466500),
    (31, 2034238), (32, 3116898), (34, 24486444), (38, 5574958), (39, 6657618), (40, 24952944),
    (41, 466500), (43, 5106350), (46, 21369546), (50, 1082660), (54, 466500), (55, 466500),
    (56, 466500), (57, 4623380), (59, 3540720), (61, 1549160), (64, 466500), (69, 1082660),
    (72, 4623380), (73, 15794588), (75, 5574958), (76, 6657618), (78, 466500), (80, 466500),
    (82, 2034238), (83, 3116898), (85, 7140588), (89, 5574958), (90, 6657618), (92, 7607088),
    (95, 466500), (96, 5106350), (98, 4023690), (101, 17345856), (102, 1549160), (104, 466500),
    (109, 4623380), (111, 3540720), (114, 1549160), (117, 466500), (123, 1082660), (126, 4623380),
    (128, 65384298), (129, 20197386), (132, 2821020), (134, 2405160), (137, 190458), (141, 3002016),
    (142, 3002016), (145, 5642040), (147, 5407176), (149, 2811558), (151, 3002016), (153, 180996),
    (154, 180996), (158, 5351574), (164, 234864), (167, 533928), (168, 914844), (170, 2586156),
    (171, 2586156), (173, 5407176), (174, 4810320), (180, 8182056), (181, 3129546), (182, 2540016),
    (183, 5361036), (185, 5361036), (190, 134856), (192, 724386), (194, 2270304), (196, 2776614),
    (197, 2776614), (198, 6322020), (199, 10542810), (205, 2640024), (206, 3320004), (207, 2349558),
    (209, 180996), (210, 180996), (212, 3002016), (214, 5351574), (216, 234864), (219, 914844),
    (221, 2170296), (224, 2586156), (225, 2586156), (226, 6322020), (227, 4810320), (230, 2540016),
    (233, 2540016), (234, 5642040), (239, 5361036), (241, 5361036), (244, 724386), (246, 134856),
    (249, 4220790), (253, 2776614), (254, 2776614), (255, 5732490), (256, 10542810), (259, 261780774),
    (260, 45252102), (262, 31848462), (263, 45252102), (265, 443641242), (266, 122837634), (267, 51129870),
    (268, 7362018), (271, 287012745), (272, 51220230), (273, 56840520), (275, 333780603), (276, 40692846),
    (277, 41625846), (278, 11380443), (280, 45252102), (282, 665432172), (283, 55874262), (284, 70192884),
    (285, 25550694), (286, 626886620), (287, 74308544), (288, 68128830), (289, 23774874), (290, 27955854),
    (291, 635083398), (292, 66624456), (293, 78646386), (294, 16798128), (295, 562944708), (296, 75847116),
    (297, 81467406), (298, 14657088), (299, 605596008), (300, 67557456), (301, 67557456), (302, 24346248),
    (303, 4945345), (304, 23581883), (306, 1103904), (308, 183984), (314, 56840520), (315, 17096370),
    (316, 12322815), (322, 178019856), (324, 29669976), (325, 29672070), (327, 4945345), (338, 3247980),
    (341, 12313443), (342, 12965805), (345, 17345856), (351, 2343645), (356, 17345856), (366, 10738614),
    (367, 10738614), (385, 2810145), (387, 589530), (388, 466500), (391, 9545748), (393, 679980),
    (395, 8014620), (403, 589530), (409, 933000), (419, 16048668), (420, 3903708), (421, 14240364),
    (423, 16880388), (428, 6614940), (430, 13755528), (431, 7140588), (432, 11763968), (434, 13315236),
    (435, 6614940), (436, 4623380), (437, 13315236), (439, 4623380), (440, 466500), (441, 13781736),
    (443, 1525060), (448, 6614940), (456, 13755528), (457, 7140588), (458, 11763968), (462, 13781736),
    (463, 466500), (464, 6148440), (465, 4623380), (466, 13315236), (468, 4623380), (470, 13781736),
    (472, 1525060), (474, 1551268), (483, 596856), (485, 380916), (489, 3192474), (491, 2540016),
    (492, 5732490), (493, 5732490), (495, 90450), (497, 325314), (502, 3002016), (509, 290466),
    (510, 234864), (511, 380916), (514, 2730474), (515, 2540016), (517, 5732490), (518, 5732490),
    (520, 679980), (524, 159243468), (525, 115475616), (526, 71707764), (527, 35301930), (529, 43767852),
    (534, 153660690), (535, 99630315), (536, 45599940), (539, 102440460), (540, 48410085), (541, 51220230),
    (544, 76556766), (545, 46777863), (546, 16998960), (548, 47244363), (549, 17465460), (550, 17931960),
    (553, 70192884), (554, 35096442), (556, 19091496), (557, 39869316), (558, 4772874), (559, 9545748),
    (560, 4772874), (561, 127826136), (562, 83472180), (563, 39118224), (564, 18539142), (565, 77292466),
    (566, 32938510), (567, 26758796), (569, 165709056), (570, 111875418), (571, 58041780), (572, 45050130),
    (573, 115882728), (574, 62049090), (575, 66056400), (576, 33028200), (577, 185773866), (578, 118963548),
    (579, 52153230), (581, 124583838), (582, 57773520), (583, 63393810), (584, 16860870), (586, 105287376),
    (587, 62076168), (588, 18864960), (590, 62076168), (591, 18864960), (592, 18864960), (598, 25340488),
    (599, 3159400), (600, 66686028), (601, 14491245), (602, 11126148), (603, 31848462), (604, 21815832),
    (605, 28677420), (608, 28441782)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node20_checked : check (⟨[(275, -1)], -1⟩ :: ⟨[(224, 1)], 25⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 27⟩ :: ⟨[(290, 1)], 0⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node20 = true :=
  by decide +kernel

private def node14 : Refutation 313 :=
  .split 275 0 node15 node20

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node14_checked : check (⟨[(224, 1)], 25⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 27⟩ :: ⟨[(290, 1)], 0⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node14 = true :=
  Bool.and_eq_true_iff.mpr ⟨node15_checked, node20_checked⟩

private def node21 : Refutation 313 :=
  (.combination [
    (0, 18972446), (1, 18017256), (3, 80553336), (5, 28323894), (6, 63128670), (7, 12958032),
    (9, 29288880), (10, 23016540), (11, 25251468), (13, 17957316), (14, 6618456), (15, 1376424),
    (17, 619968), (18, 252152), (20, 639462), (22, 309984), (23, 2325870), (24, 3702294),
    (30, 329478), (31, 1705902), (33, 5845168), (37, 1201598), (38, 2578022), (39, 5845168),
    (43, 177550), (45, 5263538), (48, 494217), (50, 309984), (51, 1686408), (56, 1686408),
    (58, 309984), (60, 814288), (62, 562136), (66, 1838336), (69, 461912), (72, 2785740),
    (74, 639462), (75, 2015886), (80, 1356930), (82, 19494), (87, 9376), (89, 891614),
    (94, 475434), (95, 2003075), (97, 626651), (100, 2950479), (101, 1376424), (110, 1996392),
    (113, 252152), (116, 1124272), (120, 1124272), (122, 252152), (125, 1124272), (127, 17160672),
    (128, 697782), (131, 1511646), (133, 5232720), (140, 2060322), (141, 2060322), (144, 3571968),
    (146, 7293042), (148, 2060322), (150, 2060322), (156, 3721074), (157, 3721074), (158, 3721074),
    (165, 3172398), (169, 1511646), (170, 1511646), (172, 3023292), (173, 6744366), (179, 5232720),
    (180, 5232720), (181, 2209428), (182, 3721074), (184, 3721074), (193, 5232720), (195, 1511646),
    (196, 1511646), (197, 3023292), (198, 10465440), (204, 5232720), (205, 5232720), (206, 2209428),
    (207, 3721074), (210, 3721074), (220, 5232720), (223, 1511646), (224, 1511646), (225, 3023292),
    (226, 10465440), (229, 2209428), (232, 2209428), (233, 3023292), (234, 2934555), (238, 3721074),
    (240, 3721074), (244, 88737), (248, 7442148), (252, 1511646), (253, 1511646), (254, 2934555),
    (255, 10465440), (258, 60319728), (259, 10979706), (261, 11736162), (262, 14352522), (264, 101005872),
    (265, 37877202), (266, 12625734), (268, 11386634), (270, 171586590), (271, 23016540), (272, 28323894),
    (274, 133581240), (275, 19818088), (276, 16578580), (277, 3430028), (278, 4941674), (279, 12666114),
    (281, 176239152), (282, 22028106), (283, 28323894), (285, 139693206), (286, 20400180), (287, 17160672),
    (288, 3721074), (289, 5232720), (290, 199745847), (291, 22086588), (292, 29746803), (293, 1511646),
    (294, 141371340), (295, 28075764), (296, 28323894), (298, 141912846), (299, 25459404), (300, 17160672),
    (301, 3721074), (302, 1337807), (303, 3894913), (313, 10114932), (315, 1685822), (324, 17212926),
    (326, 2868821), (331, 2518178), (341, 291046), (344, 2714542), (352, 3372816), (354, 3372816),
    (355, 6817512), (365, 804912), (366, 329478), (369, 3372816), (371, 2248544), (373, 4583790),
    (376, 4913268), (377, 2479746), (380, 629280), (384, 5688504), (390, 4197192), (394, 5106810),
    (402, 88737), (403, 2142192), (418, 928560), (419, 722046), (420, 3338406), (421, 3686856),
    (422, 4675290), (427, 3992784), (428, 2248544), (429, 3020440), (430, 1276200), (433, 658956),
    (434, 3992784), (435, 972344), (436, 4031772), (438, 972344), (439, 2248544), (440, 4031772),
    (442, 3020440), (443, 1276200), (445, 2400472), (447, 3992784), (448, 478127), (450, 3372816),
    (451, 2693), (452, 1773110), (454, 2897382), (455, 3514657), (456, 1770417), (457, 2894689),
    (461, 4031772), (462, 3372816), (463, 619968), (465, 658956), (467, 1124272), (469, 1783228),
    (470, 1124272), (471, 619968), (473, 1137083), (474, 972344), (478, 548676), (488, 2060322),
    (490, 2209428), (492, 3721074), (497, 88737), (501, 2060322), (502, 2209428), (505, 3721074),
    (508, 88737), (513, 2209428), (514, 2209428), (523, 50502936), (524, 37877202), (525, 25251468),
    (526, 12625734), (528, 12625734), (533, 69049620), (534, 46414230), (535, 23778840), (536, 18208962),
    (538, 46033080), (539, 23397690), (540, 23016540), (543, 45734152), (544, 32585600), (545, 19437048),
    (546, 9718524), (547, 29346092), (548, 16197540), (549, 12958032), (552, 88112424), (553, 63985722),
    (554, 39859020), (555, 28323894), (556, 66084318), (557, 41957616), (558, 44056212), (559, 22028106),
    (560, 46316244), (561, 32876646), (562, 19437048), (563, 9718524), (564, 29637138), (565, 16197540),
    (566, 12958032), (568, 79276476), (569, 56148129), (570, 33019782), (571, 26723511), (572, 58701534),
    (573, 35573187), (574, 38126592), (575, 19063296), (576, 84971682), (577, 56647788), (578, 28323894),
    (580, 56895918), (581, 28572024), (582, 28820154), (583, 744390), (585, 43476660), (586, 30037062),
    (587, 16597464), (588, 6878940), (589, 21738330), (590, 8298732), (597, 20734298), (599, 21684300),
    (600, 13326771), (602, 16587732), (603, 2808150), (604, 17866814), (607, 17169426)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node21_checked : check (⟨[(224, -1)], -26⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 27⟩ :: ⟨[(290, 1)], 0⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node21 = true :=
  by decide +kernel

private def node13 : Refutation 313 :=
  .split 224 25 node14 node21

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node13_checked : check (⟨[(304, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 27⟩ :: ⟨[(290, 1)], 0⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node13 = true :=
  Bool.and_eq_true_iff.mpr ⟨node14_checked, node21_checked⟩

private def node22 : Refutation 313 :=
  (.combination [
    (0, 378864), (2, 453744), (4, 37890), (5, 385185), (6, 8154), (9, 16308),
    (10, 154074), (12, 95505), (13, 49698), (14, 2525), (16, 504), (19, 2531),
    (21, 1625), (22, 5056), (23, 7581), (29, 2027), (30, 4552), (32, 49134),
    (36, 2531), (37, 5056), (38, 49134), (39, 894), (40, 894), (42, 4552),
    (44, 47107), (47, 1359), (50, 2525), (53, 894), (55, 3029), (57, 504),
    (59, 3419), (62, 894), (65, 504), (67, 2021), (71, 44072), (73, 906),
    (74, 3431), (77, 894), (79, 2123), (81, 402), (86, 2513), (88, 12),
    (94, 957), (95, 1568), (99, 44525), (100, 4150), (102, 1625), (105, 894),
    (107, 1121), (109, 4654), (112, 1625), (115, 5044), (119, 504), (121, 2021),
    (123, 4036), (124, 4150), (126, 103044), (127, 43044), (130, 4239), (132, 1071),
    (139, 4239), (140, 4239), (143, 8478), (145, 5310), (147, 3168), (149, 4239),
    (156, 2106), (157, 2106), (165, 906), (168, 4239), (169, 4239), (171, 8478),
    (172, 5310), (176, 1071), (178, 6345), (179, 1977), (180, 1071), (181, 2106),
    (183, 2106), (184, 1062), (190, 906), (194, 4239), (195, 4239), (196, 9384),
    (197, 7416), (203, 6345), (204, 1071), (205, 1071), (206, 2106), (209, 2106),
    (210, 2133), (219, 1071), (222, 4239), (223, 4239), (224, 8478), (225, 7416),
    (228, 1071), (231, 1071), (232, 5274), (237, 2106), (239, 2106), (240, 3204),
    (246, 2142), (249, 906), (251, 4239), (252, 4239), (253, 8478), (254, 7416),
    (257, 443574), (258, 64545), (259, 7896), (260, 63354), (261, 64866), (263, 755841),
    (264, 244401), (265, 90327), (266, 6645), (267, 22707), (269, 323802), (270, 35460),
    (271, 40230), (272, 9576), (273, 1065654), (274, 105762), (275, 105762), (276, 48804),
    (277, 21195), (278, 27195), (280, 1060938), (281, 101874), (282, 109362), (283, 44142),
    (284, 393246), (285, 37452), (286, 37452), (287, 18726), (288, 22965), (289, 1059183),
    (290, 108849), (291, 111531), (292, 43035), (293, 1023240), (294, 117042), (295, 109362),
    (296, 35736), (297, 1112370), (298, 118212), (299, 106092), (301, 55761), (312, 11124),
    (313, 5436), (314, 2760), (339, 34566), (341, 32796), (343, 26070), (346, 23046),
    (350, 906), (354, 54184), (368, 6058), (369, 8406), (370, 5944), (371, 51522),
    (376, 1770), (378, 34566), (383, 4044), (385, 906), (389, 4992), (393, 1788),
    (417, 16680), (418, 6522), (419, 8034), (420, 6786), (421, 9504), (424, 1071),
    (426, 6058), (427, 5050), (428, 1008), (432, 10112), (433, 6058), (434, 5050),
    (435, 10112), (437, 5944), (438, 5944), (439, 11006), (441, 114), (444, 4150),
    (445, 8300), (446, 6058), (447, 3691), (449, 8300), (450, 4585), (451, 5944),
    (453, 9194), (454, 1473), (455, 1359), (456, 5509), (460, 10112), (461, 8300),
    (463, 3142), (464, 4054), (465, 2242), (466, 4150), (468, 4168), (469, 2356),
    (472, 4603), (473, 4150), (478, 3168), (481, 3168), (487, 4239), (490, 5274),
    (491, 2106), (500, 4239), (502, 5274), (504, 2106), (512, 1071), (513, 2142),
    (515, 5274), (522, 321438), (523, 237756), (524, 154074), (525, 77037), (527, 83682),
    (532, 68076), (533, 41466), (534, 14856), (535, 9954), (537, 42192), (538, 15582),
    (539, 16308), (542, 122070), (543, 65112), (544, 8154), (546, 65112), (547, 8154),
    (548, 8154), (551, 142644), (552, 82416), (553, 22188), (554, 21078), (555, 84912),
    (556, 24684), (557, 27180), (558, 13590), (559, 37452), (560, 18726), (563, 18726),
    (567, 177186), (568, 110478), (569, 43770), (570, 25461), (571, 111372), (572, 44664),
    (573, 45558), (574, 22779), (575, 185142), (576, 111516), (577, 37890), (579, 112242),
    (580, 38616), (581, 39342), (582, 27396), (584, 424368), (585, 318276), (586, 212184),
    (587, 106092), (588, 357678), (589, 251586), (590, 290988), (592, 278484), (596, 50762),
    (598, 54344), (599, 49442), (600, 9990), (601, 43902), (602, 39084), (603, 20598),
    (606, 18744)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node22_checked : check (⟨[(304, -1)], -1⟩ :: ⟨[(224, 1)], 26⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 27⟩ :: ⟨[(290, 1)], 0⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node22 = true :=
  by decide +kernel

private def node12 : Refutation 313 :=
  .split 304 0 node13 node22

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node12_checked : check (⟨[(224, 1)], 26⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 27⟩ :: ⟨[(290, 1)], 0⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node12 = true :=
  Bool.and_eq_true_iff.mpr ⟨node13_checked, node22_checked⟩

private def node23 : Refutation 313 :=
  (.combination [
    (0, 283774400), (1, 1137904320), (3, 321511680), (4, 902039040), (5, 197117760), (7, 159250560),
    (8, 259963200), (9, 406210560), (11, 210255360), (12, 95833920), (13, 16569280), (15, 3946880),
    (18, 3946880), (20, 3946880), (21, 24463040), (22, 41032320), (28, 3946880), (29, 20516160),
    (31, 82568640), (35, 7893760), (36, 24463040), (37, 82568640), (40, 8536640), (43, 78621760),
    (48, 3946880), (49, 20516160), (54, 16569280), (58, 12622400), (60, 3946880), (64, 29052800),
    (67, 12483520), (70, 45622080), (72, 3946880), (73, 20516160), (78, 16569280), (85, 12622400),
    (87, 3946880), (93, 29052800), (95, 12483520), (98, 45622080), (99, 16569280), (107, 3946880),
    (108, 20516160), (114, 16569280), (118, 12622400), (120, 3946880), (123, 7893760), (125, 222868800),
    (127, 18123840), (129, 32880960), (131, 58383360), (138, 28667520), (139, 28667520), (142, 61548480),
    (144, 87050880), (146, 28667520), (148, 28667520), (149, 4213440), (154, 28667520), (155, 28667520),
    (156, 28667520), (157, 7378560), (163, 22337280), (167, 25502400), (168, 25502400), (170, 58383360),
    (171, 83885760), (177, 65761920), (178, 65761920), (180, 32880960), (182, 32880960), (187, 7378560),
    (189, 7378560), (191, 51004800), (193, 25502400), (194, 25502400), (195, 65761920), (196, 116766720),
    (202, 65761920), (203, 65761920), (205, 32880960), (208, 32880960), (213, 7378560), (216, 7378560),
    (218, 51004800), (221, 25502400), (222, 25502400), (223, 65761920), (224, 116766720), (231, 65761920),
    (232, 65761920), (236, 32880960), (238, 32880960), (241, 7378560), (243, 7378560), (246, 51004800),
    (250, 25502400), (251, 25502400), (252, 65761920), (253, 116766720), (256, 705499200), (257, 136866240),
    (259, 157382400), (260, 169223040), (262, 1227636480), (263, 495828480), (264, 146361600), (266, 157382400),
    (268, 2120600160), (269, 259963200), (270, 321511680), (272, 1794989280), (273, 248122560), (274, 245004480),
    (275, 25502400), (276, 58383360), (277, 157382400), (279, 2108414385), (280, 284334750), (281, 321511680),
    (283, 1705590543), (284, 250017762), (285, 245004480), (286, 25502400), (287, 58383360), (288, 2516713920),
    (289, 259963200), (290, 354392640), (291, 32880960), (292, 1607558400), (293, 321511680), (294, 321511680),
    (296, 1764215040), (297, 309671040), (298, 245004480), (299, 25502400), (300, 58383360), (322, 198414720),
    (324, 33069120), (329, 25105920), (342, 15926400), (345, 17351040), (350, 41032320), (352, 41032320),
    (353, 86654400), (361, 8123850), (362, 8123850), (363, 631734), (364, 631734), (367, 41032320),
    (369, 33138560), (371, 51397920), (372, 11474400), (374, 80565765), (375, 7412475), (377, 20623680),
    (378, 34285440), (382, 84359520), (385, 30774240), (388, 72173745), (391, 342927), (392, 62952960),
    (401, 49291200), (416, 46650240), (417, 30072000), (418, 41912640), (419, 95833920), (420, 95833920),
    (421, 4213440), (422, 7378560), (425, 41032320), (426, 33138560), (427, 36946560), (428, 29052800),
    (432, 41032320), (433, 4085760), (434, 41032320), (436, 4085760), (437, 33138560), (438, 41032320),
    (440, 36946560), (441, 29052800), (443, 36946560), (445, 41032320), (446, 4085760), (448, 41032320),
    (449, 4085760), (450, 33138560), (452, 41032320), (453, 36946560), (454, 29052800), (455, 36946560),
    (459, 41032320), (460, 41032320), (465, 7893760), (467, 7893760), (468, 7893760), (471, 4085760),
    (472, 4085760), (486, 28667520), (490, 32880960), (494, 7378560), (499, 28667520), (503, 32880960),
    (507, 7378560), (521, 585446400), (522, 439084800), (523, 292723200), (524, 146361600), (526, 89617920),
    (531, 779889600), (532, 542737440), (533, 305585280), (534, 321511680), (536, 519926400), (537, 282774240),
    (538, 259963200), (541, 642358080), (542, 453630240), (543, 264902400), (544, 193999680), (545, 419737920),
    (546, 231010080), (547, 197117760), (550, 853004250), (551, 603666315), (552, 354328380), (553, 321511680),
    (554, 568669500), (555, 319331565), (556, 284334750), (558, 824945958), (559, 605786805), (560, 386627652),
    (561, 193999680), (562, 600430596), (563, 381271443), (564, 375915234), (565, 176902272), (566, 842567040),
    (567, 584008320), (568, 325449600), (569, 288630720), (570, 615484800), (571, 356926080), (572, 388402560),
    (573, 194201280), (574, 964535040), (575, 643023360), (576, 321511680), (578, 643023360), (579, 321511680),
    (580, 321511680), (583, 827003520), (584, 607501440), (585, 387999360), (586, 193999680), (587, 542834880),
    (588, 323332800), (589, 258666240), (595, 284652480), (597, 284652480), (598, 197632960), (600, 164129280),
    (601, 75781440), (602, 197010240), (605, 197010240), (608, 56743680)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node23_checked : check (⟨[(224, -1)], -27⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 27⟩ :: ⟨[(290, 1)], 0⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node23 = true :=
  by decide +kernel

private def node11 : Refutation 313 :=
  .split 224 26 node12 node23

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node11_checked : check (⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 27⟩ :: ⟨[(290, 1)], 0⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node11 = true :=
  Bool.and_eq_true_iff.mpr ⟨node12_checked, node23_checked⟩

private def node24 : Refutation 313 :=
  (.combination [
    (0, 155915361), (1, 1747648), (2, 11664492), (3, 4280325), (4, 3758160), (6, 3312624),
    (7, 7666512), (10, 14336784), (11, 8964816), (12, 895328), (17, 447664), (19, 447664),
    (20, 1342992), (21, 2238320), (27, 447664), (28, 1342992), (34, 447664), (35, 1342992),
    (40, 799694), (41, 447664), (44, 1247358), (45, 1247358), (48, 895328), (53, 895328),
    (57, 895328), (63, 1790656), (66, 895328), (72, 895328), (77, 895328), (84, 379904),
    (88, 515424), (92, 1790656), (94, 895328), (98, 1342992), (100, 447664), (105, 447664),
    (107, 1342992), (110, 447664), (113, 827568), (117, 1203062), (120, 307734), (122, 139930),
    (124, 18717552), (125, 6133092), (128, 636174), (130, 45654), (137, 1060290), (138, 1060290),
    (141, 1272348), (143, 1105944), (145, 1060290), (147, 1060290), (149, 424116), (150, 424116),
    (153, 91308), (154, 1363656), (160, 257712), (163, 257712), (166, 378462), (167, 378462),
    (169, 1014636), (176, 1575714), (177, 303366), (178, 303366), (179, 939540), (181, 939540),
    (186, 257712), (188, 257712), (192, 378462), (193, 378462), (194, 1272348), (195, 1363656),
    (201, 45654), (202, 45654), (203, 303366), (205, 590520), (206, 590520), (208, 1226694),
    (210, 1530060), (211, 166404), (217, 45654), (218, 257712), (220, 636174), (221, 636174),
    (222, 1272348), (223, 91308), (225, 257712), (226, 303366), (229, 303366), (230, 1272348),
    (235, 939540), (237, 939540), (240, 257712), (242, 257712), (245, 91308), (249, 636174),
    (250, 636174), (251, 1530060), (252, 1621368), (254, 257712), (255, 75233760), (256, 10307808),
    (258, 12993792), (259, 12993792), (261, 175498743), (262, 19852203), (263, 17582166), (264, 7526190),
    (265, 11650800), (267, 179666844), (268, 17022768), (269, 21536172), (270, 4678128), (271, 180981864),
    (272, 17022768), (273, 19490688), (274, 6632304), (275, 7526190), (276, 11650800), (278, 184273236),
    (279, 17022768), (280, 18476052), (281, 7995960), (282, 183226176), (283, 17022768), (284, 18975264),
    (285, 7405440), (286, 8041614), (287, 177299190), (288, 18683604), (289, 20899998), (290, 5314302),
    (291, 161490672), (292, 21051744), (293, 21536172), (294, 4935840), (295, 171815952), (296, 20102544),
    (297, 20102544), (298, 6482112), (300, 8041614), (319, 52604496), (320, 8767416), (321, 4354812),
    (323, 725802), (324, 59970624), (327, 9995104), (349, 2685984), (351, 2685984), (352, 2638167),
    (354, 1390809), (362, 515424), (364, 105948), (365, 105948), (366, 1790656), (368, 1275232),
    (370, 60872), (381, 4286688), (384, 2271640), (387, 968856), (390, 1559376), (391, 2095626),
    (397, 203952), (399, 203952), (405, 597072), (415, 993846), (416, 4149600), (417, 4740120),
    (418, 4457418), (419, 3185070), (424, 1790656), (425, 1790656), (426, 543298), (427, 543298),
    (431, 1790656), (433, 2685984), (436, 1790656), (437, 2685984), (438, 515424), (439, 1790656),
    (440, 1790656), (441, 2685984), (442, 1930586), (444, 1790656), (447, 2685984), (449, 1275232),
    (451, 2170560), (452, 1790656), (453, 1790656), (454, 1930586), (455, 2685984), (457, 515424),
    (458, 2685984), (459, 2685984), (461, 139930), (462, 895328), (463, 895328), (464, 139930),
    (466, 895328), (467, 895328), (468, 375494), (470, 755398), (471, 755398), (477, 166404),
    (479, 1014636), (482, 257712), (485, 1060290), (487, 303366), (488, 1272348), (489, 1363656),
    (492, 212058), (493, 257712), (495, 257712), (498, 1060290), (510, 303366), (511, 303366),
    (513, 1530060), (514, 1530060), (516, 257712), (518, 257712), (520, 25171524), (521, 15115548),
    (522, 5059572), (523, 2529786), (525, 12845511), (526, 2789535), (527, 519498), (530, 32355792),
    (531, 19784436), (532, 7213080), (533, 12179916), (535, 20011152), (536, 7439796), (537, 7666512),
    (540, 24539088), (541, 13952344), (542, 3365600), (543, 6226080), (544, 14148624), (545, 3561880),
    (546, 3758160), (549, 20115312), (550, 10604076), (551, 1092840), (552, 2484132), (553, 11088504),
    (554, 1577268), (555, 2061696), (556, 1030848), (557, 22112160), (558, 12101712), (559, 2091264),
    (560, 4164384), (561, 12494832), (562, 2484384), (563, 2877504), (564, 665616), (565, 39140424),
    (566, 25650354), (567, 12160284), (568, 10271394), (569, 25771122), (570, 12281052), (571, 12401820),
    (572, 4346820), (573, 44865156), (574, 28264824), (575, 11664492), (577, 28749252), (578, 12148920),
    (579, 12633348), (580, 1453284), (582, 34379184), (583, 20758752), (584, 7138320), (586, 20758752),
    (587, 7138320), (588, 7138320), (594, 12182562), (596, 11667138), (597, 2002672), (598, 5228874),
    (599, 5906376), (600, 6239184), (601, 9249198), (604, 7461426)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node24_checked : check (⟨[(235, -1)], -1⟩ :: ⟨[(224, 1)], 27⟩ :: ⟨[(290, 1)], 0⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node24 = true :=
  by decide +kernel

private def node10 : Refutation 313 :=
  .split 235 0 node11 node24

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node10_checked : check (⟨[(224, 1)], 27⟩ :: ⟨[(290, 1)], 0⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node10 = true :=
  Bool.and_eq_true_iff.mpr ⟨node11_checked, node24_checked⟩

private def node25 : Refutation 313 :=
  (.combination [
    (0, 1542727760), (1, 1982058120), (2, 1486277940), (3, 1321372080), (5, 1018637340), (6, 1549599240),
    (7, 807621885), (9, 1182002430), (10, 546572460), (11, 122532270), (16, 30570680), (18, 21620690),
    (19, 153102950), (20, 275635220), (26, 30570680), (27, 153102950), (33, 30570680), (34, 153102950),
    (39, 153102950), (40, 30570680), (43, 231639555), (44, 245064540), (47, 122532270), (52, 122532270),
    (56, 122532270), (62, 231639555), (65, 109107285), (70, 8949990), (71, 131482260), (76, 113582280),
    (78, 8949990), (83, 113582280), (85, 8949990), (91, 236114550), (93, 113582280), (97, 144152960),
    (99, 21620690), (104, 21620690), (106, 144152960), (109, 21620690), (112, 144152960), (116, 144152960),
    (119, 21620690), (123, 1304056530), (125, 80351880), (127, 177080680), (129, 355272260), (136, 193787650),
    (137, 193787650), (140, 370868330), (142, 549059910), (144, 193787650), (146, 193787650), (152, 178191580),
    (153, 226000530), (154, 178191580), (161, 161484610), (162, 79847950), (165, 177080680), (166, 177080680),
    (168, 354161360), (169, 532352940), (175, 403081210), (176, 435120210), (177, 48919850), (178, 226000530),
    (180, 226000530), (185, 79847950), (187, 79847950), (189, 275424310), (191, 177080680), (192, 177080680),
    (193, 434009310), (194, 758353470), (200, 355272260), (201, 355272260), (202, 48919850), (203, 178191580),
    (206, 178191580), (209, 47808950), (216, 355272260), (217, 79847950), (219, 177080680), (220, 177080680),
    (221, 354161360), (222, 710544520), (225, 48919850), (228, 48919850), (229, 354161360), (230, 386200360),
    (234, 226000530), (236, 226000530), (239, 79847950), (241, 79847950), (244, 324344160), (248, 177080680),
    (249, 177080680), (250, 434009310), (251, 758353470), (254, 4203466890), (255, 722693580), (257, 1005881310),
    (258, 1005881310), (260, 10568073810), (261, 1580436375), (262, 772814490), (263, 450890160), (264, 914169270),
    (266, 13099607220), (267, 1549599240), (268, 1982058120), (270, 10943311680), (271, 1549599240), (272, 1543600380),
    (273, 114113580), (274, 450890160), (275, 941019240), (277, 12952386652), (278, 1607472018), (279, 1886440220),
    (280, 95617900), (281, 10978997750), (282, 1595190030), (283, 1383904480), (284, 273809480), (285, 450890160),
    (286, 14598877860), (287, 1614461310), (288, 2191177800), (289, 97232730), (290, 9910290600), (291, 1982058120),
    (292, 1982058120), (294, 10727082240), (295, 1982058120), (296, 1543600380), (297, 114113580), (298, 450890160),
    (320, 1246864500), (322, 207810750), (339, 84409080), (344, 84409080), (348, 267833160), (350, 214133220),
    (351, 285914265), (353, 40849725), (359, 28240916), (360, 28240916), (361, 24146920), (362, 24146920),
    (365, 245064540), (367, 245064540), (369, 216229440), (371, 105694890), (372, 251319110), (373, 70605220),
    (376, 114113580), (380, 546572460), (383, 216229440), (386, 350717478), (390, 384477660), (399, 30820230),
    (414, 60197900), (415, 183011920), (416, 183011920), (417, 525309190), (418, 472311210), (423, 160655460),
    (424, 160655460), (429, 38372740), (430, 245064540), (431, 13424985), (432, 306205900), (434, 13424985),
    (435, 245064540), (436, 306205900), (438, 231639555), (439, 231639555), (440, 292780915), (441, 231639555),
    (442, 74172700), (443, 245064540), (446, 288305920), (448, 245064540), (450, 288305920), (451, 245064540),
    (452, 245064540), (453, 245064540), (454, 288305920), (457, 306205900), (458, 288305920), (461, 61141360),
    (462, 43241380), (465, 61141360), (466, 43241380), (469, 61141360), (470, 56666365), (474, 16706970),
    (484, 193787650), (486, 48919850), (487, 47808950), (488, 226000530), (490, 79847950), (492, 79847950),
    (497, 193787650), (498, 1110900), (501, 178191580), (509, 48919850), (510, 48919850), (512, 47808950),
    (513, 47808950), (515, 79847950), (517, 79847950), (519, 1451470545), (520, 1129546215), (521, 807621885),
    (522, 936587715), (523, 1065553545), (524, 321924330), (529, 4648797720), (530, 3213312060), (531, 1777826400),
    (532, 1982058120), (534, 3099198480), (535, 1663712820), (536, 1549599240), (539, 4192343400), (540, 2979086040),
    (541, 1765828680), (542, 1315373220), (543, 2756857740), (544, 1543600380), (545, 1321372080), (548, 4867748612),
    (549, 3427643770), (550, 1987538928), (551, 1695204420), (552, 3355894494), (553, 1915789652), (554, 1844040376),
    (555, 427804158), (556, 3892761040), (557, 2782666040), (558, 1672571040), (559, 836285520), (560, 2571380490),
    (561, 1461285490), (562, 1249999940), (563, 202428870), (564, 5874448860), (565, 4164981450), (566, 2455514040),
    (567, 1996712340), (568, 4357220280), (569, 2647752870), (570, 2839991700), (571, 1419995850), (572, 5946174360),
    (573, 3964116240), (574, 1982058120), (576, 3964116240), (577, 1982058120), (578, 1982058120), (581, 5489720040),
    (582, 4060233240), (583, 2630746440), (584, 1315373220), (585, 3621775500), (586, 2192288700), (587, 1753830960),
    (593, 1426030935), (595, 1439455920), (596, 1163571150), (598, 880558910), (599, 378023170), (600, 1277008530),
    (603, 1122501660)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node25_checked : check (⟨[(224, -1)], -28⟩ :: ⟨[(290, 1)], 0⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node25 = true :=
  by decide +kernel

private def node9 : Refutation 313 :=
  .split 224 27 node10 node25

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node9_checked : check (⟨[(290, 1)], 0⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node9 = true :=
  Bool.and_eq_true_iff.mpr ⟨node10_checked, node25_checked⟩

private def node33 : Refutation 313 :=
  (.combination [
    (0, 7443674232), (1, 9384282729), (3, 2820389184), (5, 27348272424), (7, 91561818065), (8, 21393428160),
    (9, 1621870080), (11, 2401339392), (12, 18768565458), (13, 8557371264), (15, 5954844264), (16, 2896777848),
    (17, 99300848), (19, 460027312), (22, 264118320), (23, 99300848), (25, 460027312), (26, 559328160),
    (31, 99300848), (35, 2095135848), (36, 680426139), (39, 360726464), (40, 460027312), (41, 2095135848),
    (42, 166726632), (43, 446049096), (47, 2194436696), (52, 96608144), (53, 195908992), (55, 680426139),
    (56, 166726632), (57, 166726632), (58, 1143146155), (60, 1043845307), (62, 169419336), (65, 70118488),
    (70, 99300848), (73, 1043845307), (74, 1930318376), (76, 460027312), (77, 559328160), (80, 446049096),
    (81, 166726632), (82, 99300848), (87, 680426139), (90, 193999832), (91, 13978216), (98, 99300848),
    (102, 2293737544), (103, 70118488), (104, 29182360), (107, 513699507), (110, 1143146155), (112, 1043845307),
    (115, 169419336), (118, 70118488), (124, 99300848), (127, 1043845307), (129, 5425997616), (130, 2729420208),
    (133, 1102501616), (135, 820249776), (139, 37520928), (142, 75041856), (143, 75041856), (145, 1850102344),
    (147, 162624936), (148, 1402832760), (152, 75041856), (153, 672558872), (156, 672558872), (157, 354900888),
    (159, 354900888), (161, 720064288), (164, 670166064), (167, 25143632), (168, 25143632), (169, 100185488),
    (171, 382437328), (172, 382437328), (174, 2155105008), (175, 1875245976), (179, 75041856), (181, 2129961376),
    (182, 1565457696), (184, 672558872), (186, 1027459760), (187, 354900888), (191, 745207920), (193, 745207920),
    (197, 382437328), (198, 382437328), (199, 2230146864), (200, 2230146864), (203, 37520928), (204, 37520928),
    (206, 1676447740), (207, 1640499552), (209, 400291520), (212, 536425196), (213, 664689168), (216, 309788280),
    (217, 707686992), (220, 782728848), (222, 75041856), (225, 419958256), (226, 419958256), (227, 2305188720),
    (228, 1776633228), (230, 75041856), (232, 37520928), (233, 37520928), (236, 1565457696), (240, 1064980688),
    (241, 1140022544), (245, 782728848), (247, 707686992), (254, 419958256), (255, 419958256), (256, 2230146864),
    (257, 100185488), (259, 75041856), (260, 26426525792), (261, 4574762328), (263, 2896777848), (264, 4276859784),
    (266, 34229485056), (267, 12836056896), (268, 4278685632), (270, 3484504824), (272, 46796072928), (273, 9384282729),
    (274, 8508376896), (276, 65534143488), (277, 6463102272), (278, 7661621376), (279, 2420616096), (280, 3951774048),
    (281, 4574762328), (283, 67772138571), (284, 6933172947), (285, 7035273204), (286, 2896777848), (287, 72467573760),
    (288, 6210812160), (289, 7774184160), (290, 2686422384), (291, 3989294976), (292, 67564894896), (293, 6165199728),
    (294, 6878892528), (295, 2841982992), (296, 60393914376), (297, 9384282729), (298, 10962027825), (299, 278941434),
    (300, 68421567024), (301, 7774184160), (302, 7774184160), (303, 2686422384), (304, 3812467104), (305, 176827872),
    (333, 326911584), (334, 176827872), (346, 2852229504), (349, 595805088), (352, 1877187792), (353, 303327216),
    (357, 2293737544), (367, 279322464), (385, 354900888), (386, 1126094205), (389, 599259552), (391, 136133676),
    (394, 75041856), (395, 1144388304), (396, 475795200), (399, 780362715), (401, 2985365947), (404, 75041856),
    (410, 1311081888), (417, 757093656), (418, 794614584), (419, 794614584), (420, 1240172032), (423, 175058160),
    (424, 918006456), (426, 49898224), (427, 75041856), (429, 1118656320), (430, 198601696), (431, 920054624),
    (433, 363419168), (435, 726838336), (436, 1799082459), (437, 1242447003), (438, 1407264475), (440, 728747496),
    (441, 365328328), (442, 893564968), (444, 389908824), (449, 1118656320), (450, 198601696), (453, 365328328),
    (454, 365328328), (456, 166726632), (457, 474005528), (459, 363419168), (463, 893564968), (464, 166726632),
    (465, 1632355827), (466, 1242447003), (467, 1407264475), (469, 728747496), (470, 198601696), (471, 447515872),
    (473, 389908824), (475, 363419168), (481, 234746424), (482, 98612748), (490, 75041856), (493, 234746424),
    (495, 1775060488), (496, 25143632), (498, 75041856), (506, 1540314064), (508, 25143632), (518, 664689168),
    (519, 528555492), (521, 100185488), (525, 17114742528), (526, 12836056896), (527, 8557371264), (528, 4278685632),
    (530, 4278685632), (535, 18768565458), (536, 11386282767), (537, 4004000076), (540, 9384282729), (541, 2002000038),
    (545, 9706842432), (546, 5065096704), (547, 423350976), (549, 5664356256), (550, 1022610528), (551, 1621870080),
    (554, 10352024700), (555, 6213529344), (556, 2075033988), (557, 833316480), (558, 6315629601), (559, 2177134245),
    (560, 2279234502), (561, 1139617251), (562, 7886746944), (563, 3943373472), (565, 2176213824), (566, 4362357168),
    (567, 418983696), (568, 837967392), (570, 7608900960), (571, 4047786624), (572, 486672288), (573, 1194926544),
    (574, 4285684224), (575, 724569888), (576, 962467488), (577, 481233744), (578, 35863482312), (579, 25180395921),
    (580, 14497309530), (581, 4093164573), (582, 26758141017), (583, 16075054626), (584, 17652799722), (585, 8826399861),
    (587, 12576862944), (588, 7489101168), (589, 2401339392), (591, 7489101168), (592, 2401339392), (593, 2401339392),
    (599, 4977233899), (601, 4259286832), (602, 2832566723), (603, 2638837000), (604, 4901797272), (605, 3434659816),
    (606, 5636911864), (609, 4055619796)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node33_checked : check (⟨[(240, 1)], 0⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: ⟨[(250, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 27⟩ :: ⟨[(290, -1)], -1⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node33 = true :=
  by decide +kernel

private def node34 : Refutation 313 :=
  (.combination [
    (0, 1299772334), (1, 98287572), (3, 111470052), (5, 57924240), (7, 514322454), (8, 36202650),
    (9, 98287572), (11, 94904832), (12, 196575144), (13, 14481060), (15, 68330880), (16, 29956692),
    (22, 9985564), (25, 4324996), (26, 4324996), (27, 4324996), (28, 2840916), (29, 4324996),
    (37, 21136), (39, 1484080), (40, 1484080), (41, 1484080), (42, 1484080), (51, 9985564),
    (54, 9985564), (58, 9985564), (60, 9985564), (62, 9985564), (65, 9985564), (72, 9985564),
    (73, 9985564), (76, 4324996), (77, 4324996), (79, 4346132), (80, 2840916), (81, 4324996),
    (85, 21136), (90, 1484080), (91, 1484080), (93, 1484080), (101, 21136), (103, 9985564),
    (105, 9985564), (110, 9985564), (112, 9985564), (115, 8501484), (118, 8501484), (120, 1484080),
    (121, 1484080), (126, 8501484), (127, 9985564), (129, 68346732), (130, 27125916), (134, 3922384),
    (135, 2323468), (137, 58124), (148, 1413548), (149, 9555516), (153, 58124), (156, 58124),
    (159, 116248), (162, 909920), (163, 909920), (167, 3233388), (168, 12788904), (171, 4832304),
    (172, 4832304), (175, 7213896), (177, 9497392), (180, 9497392), (182, 4646936), (186, 116248),
    (187, 5575008), (189, 116248), (191, 11820860), (193, 11820860), (197, 4890428), (198, 4890428),
    (199, 12788904), (200, 7330144), (201, 116248), (207, 1413548), (208, 9439268), (209, 58124),
    (212, 58124), (218, 909920), (219, 909920), (222, 3233388), (223, 9823128), (225, 4832304),
    (226, 4832304), (228, 7213896), (231, 9381144), (234, 9381144), (236, 1797408), (239, 116248),
    (240, 116248), (243, 5342512), (245, 11820860), (247, 8855084), (254, 4890428), (255, 4890428),
    (256, 9823128), (257, 7213896), (258, 116248), (260, 284877152), (261, 30507468), (262, 12424212),
    (263, 34281688), (264, 33507727), (266, 468737244), (267, 60846638), (268, 46365578), (269, 19562524),
    (270, 4324996), (272, 360387764), (273, 98287572), (274, 65525048), (276, 510316320), (277, 98287572),
    (278, 103809312), (280, 38055079), (281, 30820936), (283, 718774104), (284, 68394288), (285, 68521104),
    (286, 34165440), (287, 475756308), (288, 39657152), (289, 51218612), (290, 17744932), (291, 29628332),
    (292, 628650396), (293, 98287572), (294, 98287572), (295, 4324996), (296, 611294310), (297, 98287572),
    (298, 119856450), (300, 568021200), (301, 103809312), (302, 103809312), (303, 4452240), (304, 29918952),
    (305, 11878248), (308, 204295152), (309, 34049192), (315, 563775456), (317, 93962576), (319, 1880808),
    (321, 313468), (335, 8136127), (341, 3742121), (344, 12110744), (349, 10298304), (351, 4452240),
    (365, 21136), (385, 17169906), (387, 17053658), (389, 1484080), (392, 95112), (395, 7394172),
    (399, 17053658), (401, 17169906), (404, 2965776), (410, 7005820), (417, 11840508), (418, 10298304),
    (419, 11840508), (420, 12572376), (422, 5980624), (424, 12572376), (429, 4324996), (430, 2840916),
    (431, 1484080), (433, 9985564), (435, 24296124), (437, 9985564), (438, 19971128), (440, 9985564),
    (442, 21455208), (443, 1484080), (446, 9985564), (449, 4324996), (454, 2840916), (457, 1484080),
    (459, 9985564), (462, 1484080), (463, 24296124), (466, 9985564), (467, 19949992), (469, 8501484),
    (471, 19971128), (475, 9985564), (477, 3864260), (480, 3980508), (481, 2566960), (483, 7844768),
    (488, 13303528), (490, 9439268), (491, 116248), (493, 2566960), (496, 20633672), (498, 12672656),
    (499, 2965776), (501, 3864260), (504, 3980508), (505, 2566960), (508, 7844768), (513, 13303528),
    (515, 9323020), (518, 2683208), (521, 20633672), (522, 116248), (523, 12672656), (525, 68087168),
    (526, 41284114), (527, 14481060), (528, 7240530), (530, 26803054), (535, 196575144), (536, 131050096),
    (537, 65525048), (540, 98287572), (541, 32762524), (545, 294862716), (546, 192537484), (547, 90212252),
    (549, 196575144), (550, 94249912), (551, 98287572), (554, 68521104), (555, 34260552), (557, 190224),
    (558, 34292256), (559, 31704), (560, 63408), (562, 52159016), (563, 26079508), (565, 13847940),
    (566, 30246796), (567, 4167288), (568, 8334576), (569, 4167288), (570, 367200312), (571, 273237736),
    (572, 179275160), (573, 89637580), (574, 273237736), (575, 179275160), (576, 179275160), (577, 89637580),
    (578, 393150288), (579, 273293838), (580, 153437388), (581, 33580938), (582, 294862716), (583, 175006266),
    (584, 196575144), (585, 98287572), (587, 293618976), (588, 194261904), (589, 94904832), (591, 194261904),
    (592, 94904832), (593, 94904832), (599, 42762687), (601, 14502196), (602, 33142480), (603, 22546356),
    (604, 34355664), (605, 37413907), (606, 97160848), (607, 54331402), (609, 24157124), (615, 7660740)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node34_checked : check (⟨[(240, -1)], -1⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: ⟨[(250, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 27⟩ :: ⟨[(290, -1)], -1⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node34 = true :=
  by decide +kernel

private def node32 : Refutation 313 :=
  .split 240 0 node33 node34

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node32_checked : check (⟨[(244, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: ⟨[(250, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 27⟩ :: ⟨[(290, -1)], -1⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node32 = true :=
  Bool.and_eq_true_iff.mpr ⟨node33_checked, node34_checked⟩

private def node35 : Refutation 313 :=
  (.combination [
    (0, 532548396), (2, 212851062), (4, 836857848), (6, 3102693195), (7, 674620500), (8, 107761248),
    (10, 141191856), (12, 269848200), (14, 169212852), (15, 78837984), (16, 4968504), (18, 15221562),
    (21, 9937008), (23, 7609722), (24, 17546730), (25, 22515234), (30, 2643336), (32, 2325168),
    (34, 70907976), (38, 12578226), (39, 17546730), (40, 70907976), (44, 2325168), (46, 73551312),
    (51, 2641218), (52, 7609722), (57, 17548848), (59, 12580344), (61, 2327286), (63, 2641218),
    (67, 4968504), (72, 7611840), (73, 58645800), (75, 4968504), (76, 9937008), (81, 15221562),
    (84, 10253058), (90, 4968504), (96, 4968504), (100, 5284554), (101, 60973086), (102, 9937008),
    (104, 4968504), (109, 4970622), (111, 25158570), (114, 4968504), (117, 9937008), (122, 3926460),
    (123, 8894964), (126, 29085030), (128, 160568064), (129, 55516536), (132, 50847084), (134, 38682336),
    (136, 2519424), (139, 4075908), (141, 2519424), (142, 2519424), (144, 45279798), (145, 33336366),
    (147, 66066528), (149, 5038848), (152, 28407072), (155, 25249656), (156, 19920588), (157, 1497702),
    (158, 26515920), (160, 29262588), (163, 24864768), (164, 12806934), (166, 6900324), (167, 13495656),
    (170, 8777562), (171, 8777562), (173, 84489414), (174, 72709554), (175, 688722), (180, 103250652),
    (181, 78921156), (183, 28074072), (185, 52403568), (186, 22773012), (190, 40238820), (192, 40238820),
    (196, 10608264), (197, 10608264), (198, 101694168), (199, 101694168), (200, 4350126), (205, 83330064),
    (206, 72020832), (208, 21173748), (211, 32482980), (212, 29673336), (216, 33338496), (219, 33338496),
    (221, 5343840), (224, 17508588), (225, 17508588), (226, 101694168), (227, 88673904), (228, 5038848),
    (229, 4655118), (231, 2519424), (232, 2519424), (235, 72020832), (236, 5038848), (239, 48327660),
    (240, 53366508), (244, 36162912), (246, 30819072), (253, 14989164), (254, 14989164), (255, 96655320),
    (256, 304992), (258, 304992), (259, 736226736), (260, 116572662), (262, 85813488), (263, 131478174),
    (265, 1079392800), (266, 404772300), (267, 134924100), (269, 90613807), (270, 11053343), (271, 1737764748),
    (272, 221859396), (273, 317778768), (275, 1835351568), (276, 176194710), (277, 281284524), (278, 34216731),
    (279, 87646320), (280, 108649008), (282, 1765113984), (283, 214877538), (284, 258017004), (285, 46741500),
    (286, 1950339276), (287, 169212852), (288, 260583552), (289, 57195216), (290, 108042300), (291, 1795542252),
    (292, 199023876), (293, 225030624), (294, 63074808), (295, 1571488944), (296, 259594074), (297, 318727464),
    (298, 3362274), (299, 1884580560), (300, 269056800), (301, 269056800), (302, 49026960), (303, 95445180),
    (304, 10077696), (305, 2849436), (308, 474906), (313, 98881008), (316, 16480168), (317, 127756872),
    (318, 146193120), (320, 45658332), (345, 90854466), (352, 2277513), (353, 29811024), (356, 80844984),
    (370, 25156452), (372, 9937008), (375, 41096952), (384, 24329496), (388, 52544907), (390, 11309232),
    (391, 1337310), (394, 36548280), (395, 857664), (398, 4585221), (400, 106279389), (403, 5343840),
    (409, 55127412), (416, 8808336), (417, 29204316), (419, 26676942), (422, 18338754), (423, 13076448),
    (424, 3157416), (425, 4397820), (428, 40380132), (429, 9937008), (430, 30443124), (432, 7611840),
    (433, 5284554), (435, 40380132), (436, 17548848), (437, 29811024), (439, 17548848), (440, 9937008),
    (441, 29811024), (443, 22831284), (446, 21473190), (447, 25156452), (448, 40380132), (449, 15221562),
    (451, 25156452), (452, 15221562), (453, 9937008), (455, 25156452), (456, 25158570), (458, 23800476),
    (462, 29811024), (463, 25156452), (464, 15223680), (465, 13865586), (466, 4654572), (468, 29085030),
    (470, 19874016), (471, 15219444), (472, 1358094), (474, 6010548), (475, 3683262), (478, 1556484),
    (486, 12806934), (490, 6595332), (493, 304992), (494, 85516488), (496, 1556484), (497, 12854628),
    (498, 13495656), (499, 8456808), (502, 6595332), (505, 72020832), (510, 12549636), (515, 1556484),
    (517, 24634488), (518, 13325256), (520, 304992), (522, 304992), (524, 539696400), (525, 404772300),
    (526, 269848200), (527, 134924100), (529, 134924100), (534, 1198126584), (535, 880347816), (536, 562569048),
    (537, 244790280), (539, 976267188), (540, 658488420), (541, 754407792), (543, 310689000), (544, 391717206),
    (545, 197194320), (546, 2671434), (548, 249739227), (549, 55216341), (550, 107761248), (553, 579061152),
    (554, 369122958), (555, 159184764), (557, 410925114), (558, 200986920), (559, 242789076), (560, 121394538),
    (561, 333680112), (562, 166840056), (565, 221662476), (566, 54822420), (567, 109644840), (568, 54822420),
    (569, 417646656), (570, 256548504), (571, 95450352), (573, 281697588), (574, 120599436), (575, 145748520),
    (576, 72874260), (577, 942733296), (578, 627368106), (579, 312002916), (581, 686501496), (582, 371136306),
    (583, 430269696), (584, 177400170), (586, 611062560), (587, 391032720), (588, 171002880), (590, 391032720),
    (591, 171002880), (592, 171002880), (598, 162729684), (600, 142333704), (601, 70917930), (602, 81716928),
    (603, 187989414), (604, 143180244), (605, 230019379), (608, 207269952), (609, 579243)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node35_checked : check (⟨[(244, -1)], -1⟩ :: ⟨[(224, 1)], 25⟩ :: ⟨[(250, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 27⟩ :: ⟨[(290, -1)], -1⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node35 = true :=
  by decide +kernel

private def node31 : Refutation 313 :=
  .split 244 0 node32 node35

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node31_checked : check (⟨[(224, 1)], 25⟩ :: ⟨[(250, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 27⟩ :: ⟨[(290, -1)], -1⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node31 = true :=
  Bool.and_eq_true_iff.mpr ⟨node32_checked, node35_checked⟩

private def node36 : Refutation 313 :=
  (.combination [
    (0, 11558288), (1, 14832756), (3, 56370276), (5, 201969216), (6, 47096688), (7, 12685572),
    (9, 9424248), (10, 12116784), (11, 23548344), (13, 9424248), (14, 3512052), (15, 1003532),
    (16, 12648), (19, 176948), (20, 167152), (22, 83576), (23, 1264056), (24, 2267588),
    (30, 273172), (31, 1276704), (33, 3800724), (37, 83576), (38, 1087108), (39, 3800724),
    (43, 50220), (45, 3704500), (48, 125364), (50, 93372), (51, 1096904), (56, 897512),
    (57, 106020), (60, 1087108), (63, 83576), (66, 1120464), (69, 116932), (72, 2416884),
    (74, 176948), (75, 1180480), (80, 813936), (82, 189596), (87, 1003532), (95, 1162252),
    (97, 158720), (100, 2458672), (101, 993736), (102, 9796), (108, 2852), (110, 981088),
    (116, 1170684), (120, 990884), (122, 12648), (124, 192448), (127, 5348988), (128, 3161256),
    (131, 3161256), (133, 3161256), (143, 686453), (144, 3929954), (146, 5871648), (151, 1455151),
    (154, 1455151), (155, 1706105), (156, 1706105), (157, 1706105), (159, 2802183), (162, 2710392),
    (163, 359073), (165, 359073), (166, 359073), (172, 5871648), (173, 4616407), (179, 6322512),
    (180, 6322512), (182, 3161256), (184, 3161256), (189, 3161256), (191, 3161256), (197, 6322512),
    (198, 6322512), (204, 4616407), (205, 5963439), (207, 1455151), (210, 1455151), (211, 1706105),
    (212, 1706105), (215, 2802183), (218, 2802183), (219, 359073), (220, 359073), (225, 5963439),
    (226, 4616407), (234, 5963439), (238, 3161256), (239, 3161256), (243, 3161256), (245, 2802183),
    (254, 5963439), (258, 31853244), (259, 5632080), (261, 7342164), (262, 6773376), (264, 52445676),
    (265, 23548344), (266, 5348988), (268, 6802764), (270, 97770900), (271, 12116784), (272, 14832756),
    (274, 75237372), (275, 12685572), (276, 14832756), (278, 3161256), (279, 7053492), (281, 99911116),
    (282, 12098496), (283, 11420546), (284, 3412210), (285, 92830740), (286, 12434844), (287, 14114610),
    (288, 718146), (289, 3161256), (290, 97989171), (291, 12975732), (292, 11312427), (293, 3161256),
    (294, 90897084), (295, 15378108), (296, 14832756), (298, 78620340), (299, 15946896), (300, 14832756),
    (302, 973524), (303, 2187732), (344, 1262568), (347, 1898688), (348, 501456), (352, 2341368),
    (354, 1839912), (355, 4758252), (363, 77480), (364, 77480), (367, 190092), (368, 190092),
    (369, 1981768), (371, 2174216), (373, 2187732), (376, 1674062), (377, 513670), (384, 3830112),
    (387, 1073592), (393, 1119844), (398, 568788), (399, 6322512), (402, 359073), (403, 388740),
    (418, 405646), (421, 3641508), (422, 1827058), (424, 91791), (427, 1981768), (428, 1859504),
    (429, 1024240), (430, 1403432), (434, 1981768), (435, 957528), (436, 2341368), (438, 957528),
    (439, 2360960), (440, 2341368), (442, 1024240), (443, 1403432), (445, 1216688), (446, 334304),
    (447, 1981768), (448, 832164), (450, 2174216), (451, 832164), (452, 2360960), (454, 2174216),
    (455, 1149604), (456, 1528796), (457, 1342052), (461, 2341368), (462, 2174216), (464, 192448),
    (465, 359600), (466, 192448), (468, 186744), (469, 167152), (472, 186744), (473, 999316),
    (474, 957528), (492, 1706105), (493, 6322512), (496, 450864), (497, 359073), (504, 4616407),
    (509, 91791), (517, 1706105), (521, 359073), (523, 23548344), (524, 18199356), (525, 12850368),
    (526, 7501380), (527, 2152392), (533, 36350352), (534, 25347708), (535, 14345064), (536, 14832756),
    (538, 24233568), (539, 13230924), (540, 12116784), (543, 38056716), (544, 24297552), (545, 10538388),
    (547, 25371144), (548, 11611980), (549, 12685572), (552, 25208924), (553, 17200588), (554, 9192252),
    (555, 4596126), (556, 16522638), (557, 8514302), (558, 7836352), (559, 2562276), (560, 45430500),
    (561, 33153880), (562, 20877260), (563, 12678318), (564, 33713802), (565, 21437182), (566, 21997104),
    (567, 10998552), (568, 26282172), (569, 18131001), (570, 9979830), (571, 4989915), (572, 16467696),
    (573, 8316525), (574, 6653220), (576, 55567128), (577, 41303160), (578, 27039192), (579, 14481588),
    (580, 40189020), (581, 25925052), (582, 24810912), (583, 9432804), (585, 47840688), (586, 33007932),
    (587, 18175176), (588, 3342420), (589, 31893792), (590, 17061036), (591, 15946896), (597, 12041268),
    (599, 12208420), (600, 7240360), (601, 403361), (602, 5784487), (603, 7700307), (604, 11191248),
    (607, 8875342), (610, 5348988)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node36_checked : check (⟨[(224, -1)], -26⟩ :: ⟨[(250, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 27⟩ :: ⟨[(290, -1)], -1⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node36 = true :=
  by decide +kernel

private def node30 : Refutation 313 :=
  .split 224 25 node31 node36

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node30_checked : check (⟨[(250, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 27⟩ :: ⟨[(290, -1)], -1⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node30 = true :=
  Bool.and_eq_true_iff.mpr ⟨node31_checked, node36_checked⟩

private def node37 : Refutation 313 :=
  (.combination [
    (0, 608471544), (2, 73737552), (4, 192714720), (5, 46085970), (6, 34187340), (8, 19759740),
    (9, 34561692), (10, 18434388), (12, 52779246), (13, 17406897), (14, 936008), (15, 936008),
    (18, 883820), (19, 1767640), (20, 936008), (22, 4820972), (23, 5756980), (24, 3937152),
    (25, 3937152), (26, 3937152), (29, 883820), (30, 1819828), (35, 936008), (41, 936008),
    (48, 1819828), (51, 883820), (55, 1819828), (57, 883820), (62, 2703648), (67, 936008),
    (69, 3639656), (73, 4820972), (74, 5756980), (76, 3937152), (77, 3937152), (78, 3937152),
    (80, 883820), (81, 1819828), (86, 936008), (94, 936008), (100, 1819828), (102, 883820),
    (107, 1819828), (109, 883820), (114, 936008), (118, 3639656), (121, 936008), (126, 55704462),
    (127, 15162249), (130, 1858892), (144, 930476), (146, 996608), (151, 1858892), (152, 1858892),
    (154, 3717784), (156, 4648260), (158, 930476), (161, 930476), (168, 6183860), (169, 6183860),
    (171, 8973228), (172, 4324968), (174, 996608), (177, 996608), (178, 3651652), (182, 3598532),
    (183, 2789368), (184, 6454032), (186, 1739640), (188, 930476), (190, 930476), (192, 66132),
    (194, 6183860), (195, 6183860), (196, 8973228), (197, 8973228), (204, 930476), (205, 930476),
    (207, 1858892), (208, 1858892), (210, 3717784), (214, 930476), (217, 930476), (222, 6183860),
    (223, 6183860), (224, 8973228), (225, 4324968), (228, 930476), (231, 930476), (235, 66132),
    (237, 2789368), (238, 3598532), (242, 930476), (244, 930476), (251, 6183860), (252, 6183860),
    (253, 8973228), (254, 2585328), (257, 214459025), (258, 31039344), (259, 3638493), (260, 26803533),
    (261, 21344049), (263, 367062276), (264, 55587270), (265, 37152882), (266, 13967844), (267, 18692589),
    (269, 482672637), (270, 64072566), (271, 64072566), (272, 14755437), (273, 420746553), (274, 63698214),
    (275, 63698214), (276, 9295953), (277, 33713829), (278, 32978424), (280, 526341753), (281, 50127786),
    (282, 50127786), (283, 25063893), (284, 492841008), (285, 52188444), (286, 55097064), (287, 19644636),
    (288, 32014416), (289, 478211181), (290, 61379082), (291, 58562022), (292, 12370821), (293, 489583053),
    (294, 58238730), (295, 65590470), (296, 14755437), (297, 523312041), (298, 60189582), (299, 60189582),
    (300, 20214921), (301, 30274776), (302, 3439053), (305, 15397992), (306, 2566332), (309, 205459326),
    (310, 34243221), (313, 237276846), (314, 39546141), (316, 11634480), (318, 1939080), (330, 3439053),
    (341, 1699413), (343, 16306932), (344, 1011936), (360, 3639656), (366, 1046784), (367, 1046784),
    (376, 1739640), (382, 6387900), (385, 6024048), (387, 6024048), (393, 4228200), (396, 505968),
    (398, 6893868), (399, 564564), (401, 564564), (405, 5833836), (407, 3770680), (414, 13498908),
    (415, 16306932), (416, 13498908), (417, 15797804), (421, 15797804), (426, 3937152), (427, 7576808),
    (429, 3639656), (430, 3639656), (432, 9344448), (434, 3639656), (435, 5407296), (439, 1767640),
    (443, 1767640), (446, 3937152), (451, 7576808), (452, 3639656), (455, 3639656), (456, 3639656),
    (459, 3639656), (460, 9344448), (463, 3639656), (464, 5407296), (468, 1767640), (472, 1767640),
    (478, 4324968), (480, 5255444), (481, 930476), (486, 66132), (487, 996608), (488, 66132),
    (490, 2585328), (493, 5255444), (502, 4324968), (503, 1739640), (505, 5255444), (506, 930476),
    (510, 2670116), (512, 930476), (515, 8973228), (516, 4648260), (518, 5255444), (522, 64804464),
    (523, 41619426), (524, 18434388), (525, 9217194), (527, 23185038), (532, 133195950), (533, 83878821),
    (534, 34561692), (537, 83878821), (538, 34561692), (539, 34561692), (542, 153910830), (543, 99508569),
    (544, 45106308), (546, 99508569), (547, 45106308), (548, 45106308), (551, 50127786), (552, 25063893),
    (555, 25063893), (559, 90885960), (560, 55433532), (561, 19981104), (562, 4173312), (563, 58342152),
    (564, 22889724), (565, 25798344), (566, 12899172), (567, 134653962), (568, 92690961), (569, 50727960),
    (570, 33820380), (571, 85645701), (572, 43682700), (573, 36637440), (575, 144422298), (576, 93587265),
    (577, 42752232), (578, 6672636), (579, 100939005), (580, 50103972), (581, 57455712), (582, 28727856),
    (584, 99709062), (585, 59734401), (586, 19759740), (588, 59734401), (589, 19759740), (590, 19759740),
    (596, 22705073), (598, 20174028), (599, 15626364), (600, 19315216), (601, 27972513), (602, 37151841),
    (603, 43653349), (605, 12869820), (606, 21188164)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node37_checked : check (⟨[(250, -1)], -1⟩ :: ⟨[(224, 1)], 26⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 27⟩ :: ⟨[(290, -1)], -1⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node37 = true :=
  by decide +kernel

private def node29 : Refutation 313 :=
  .split 250 0 node30 node37

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node29_checked : check (⟨[(224, 1)], 26⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 27⟩ :: ⟨[(290, -1)], -1⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node29 = true :=
  Bool.and_eq_true_iff.mpr ⟨node30_checked, node37_checked⟩

private def node38 : Refutation 313 :=
  (.combination [
    (0, 45458623176), (1, 172741391028), (3, 498435584112), (4, 144545344464), (5, 36573267396), (7, 29089784448),
    (8, 36576004332), (9, 72272672232), (11, 29090696760), (12, 8913137808), (13, 2970437728), (15, 304104),
    (18, 779872940), (20, 475943412), (21, 4225949976), (22, 7196387704), (28, 1255208144), (29, 4225645872),
    (31, 12678762240), (35, 1255512248), (36, 4225949976), (37, 12678762240), (41, 298216732), (43, 11423554096),
    (46, 455894292), (48, 475639308), (49, 3446077036), (54, 2495102524), (55, 475335204), (58, 2494798420),
    (60, 475639308), (64, 3452093936), (67, 481656208), (70, 7191587220), (72, 779568836), (73, 3750006564),
    (78, 2191172996), (80, 779264732), (85, 2190868892), (87, 779568836), (93, 3604058700), (95, 633620972),
    (98, 7343551984), (99, 2970741832), (101, 304104), (108, 2971045936), (111, 304104), (114, 2970741832),
    (118, 2970437728), (123, 608208), (125, 14936338368), (126, 7468169184), (129, 7467256872), (131, 7468169184),
    (141, 663900960), (142, 6952974768), (143, 812607504), (144, 6655561680), (149, 4494359919), (152, 149618856),
    (153, 2972896953), (154, 2973809265), (155, 2973809265), (157, 7198259841), (161, 268997031), (163, 269909343),
    (164, 268997031), (170, 7467256872), (171, 7617788040), (177, 14935426056), (178, 14935426056), (180, 7468169184),
    (182, 7468169184), (187, 7467256872), (189, 7467256872), (191, 912312), (195, 14934513744), (196, 14936338368),
    (202, 11961616791), (203, 14666429025), (205, 4494359919), (208, 4494359919), (209, 2972896953), (210, 2973809265),
    (213, 7198259841), (216, 7198259841), (217, 268997031), (218, 269909343), (223, 14665516713), (224, 11962529103),
    (228, 912312), (229, 912312), (232, 14667341337), (233, 912312), (235, 912312), (236, 7468169184),
    (237, 7468169184), (241, 7467256872), (243, 7198259841), (252, 14665516713), (256, 82148948712), (257, 16412846832),
    (259, 21590075424), (260, 21590987736), (262, 159481682832), (263, 72272672232), (264, 14936338368), (266, 18339580332),
    (267, 911788584), (268, 243097919274), (269, 36576004332), (270, 37340845920), (272, 243086515374), (273, 36575092020),
    (274, 37338108984), (275, 912312), (276, 7468169184), (277, 20163157500), (279, 248387261220), (280, 37892557500),
    (281, 31393227390), (282, 5947618530), (283, 242459208852), (284, 38905693188), (285, 36800114922), (286, 538906374),
    (287, 7468169184), (288, 276698701650), (289, 40164901320), (290, 33859129050), (291, 7470906120), (292, 254092133688),
    (293, 46915147752), (294, 37340845920), (296, 225005086176), (297, 46914235440), (298, 37338108984), (299, 912312),
    (301, 7468169184), (342, 3734996904), (345, 3733172280), (350, 7500621336), (352, 6588832752), (353, 14692208556),
    (361, 742780584), (362, 742780584), (363, 1080796584), (364, 1080796584), (365, 720659688), (366, 720659688),
    (367, 5941483664), (369, 5940875456), (371, 3734920878), (372, 3733248306), (374, 3650416878), (375, 3817752306),
    (382, 6605895114), (385, 6604222542), (391, 4900927896), (397, 14936338368), (400, 268997031), (401, 1444968624),
    (412, 4258186281), (416, 5701871352), (419, 11781375108), (420, 9451269708), (421, 4344741063), (422, 7198259841),
    (425, 5941483664), (426, 5940875456), (427, 3928037348), (428, 3927429140), (432, 5941483664), (433, 2013446316),
    (434, 7500621336), (436, 2013446316), (437, 5940875456), (438, 7500621336), (440, 3928037348), (441, 3927429140),
    (443, 3928037348), (444, 303929528), (445, 5941483664), (446, 1557552024), (448, 6892762280), (449, 1557552024),
    (450, 5940875456), (452, 6892762280), (453, 4383931640), (454, 4383323432), (455, 4383931640), (459, 7500621336),
    (460, 6892762280), (463, 1559137672), (464, 951278616), (465, 608208), (467, 1559745880), (468, 951886824),
    (471, 3116689696), (472, 2964724932), (487, 912312), (488, 912312), (490, 7318550328), (491, 14936338368),
    (494, 7467256872), (495, 268997031), (498, 912312), (502, 11962529103), (503, 4344741063), (507, 7198259841),
    (513, 1824624), (515, 2973809265), (519, 268997031), (521, 72272672232), (522, 57336333864), (523, 42399995496),
    (524, 27463657128), (525, 12527318760), (531, 109728012996), (532, 78993062190), (533, 48258111384), (534, 37340845920),
    (536, 73152008664), (537, 42417057858), (538, 36576004332), (541, 109721626812), (542, 78988652682), (543, 48255678552),
    (544, 37336284360), (545, 73147447104), (546, 42414472974), (547, 36573267396), (550, 89887198380), (551, 64441589520),
    (552, 38995980660), (553, 19497990330), (554, 57942259410), (555, 32496650550), (556, 25997320440), (558, 114561454068),
    (559, 83201173416), (560, 51840892764), (561, 35722302174), (562, 76194667254), (563, 44834386602), (564, 37827880440),
    (566, 90611079480), (567, 64222856550), (568, 37834633620), (569, 18917316810), (570, 57917084280), (571, 31528861350),
    (572, 25223089080), (574, 169836140016), (575, 132495294096), (576, 95154448176), (577, 57813602256), (578, 122920992264),
    (579, 85580146344), (580, 76005844512), (581, 29090696760), (583, 140739057072), (584, 103401860400), (585, 66064663728),
    (586, 28728379368), (587, 93825733944), (588, 56488537272), (589, 46912410816), (595, 39170396604), (597, 39778255660),
    (598, 23066279784), (600, 12776961231), (601, 15478124217), (602, 24644032980), (605, 21401226684), (608, 14936338368)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node38_checked : check (⟨[(224, -1)], -27⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 27⟩ :: ⟨[(290, -1)], -1⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node38 = true :=
  by decide +kernel

private def node28 : Refutation 313 :=
  .split 224 26 node29 node38

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node28_checked : check (⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 27⟩ :: ⟨[(290, -1)], -1⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node28 = true :=
  Bool.and_eq_true_iff.mpr ⟨node29_checked, node38_checked⟩

private def node39 : Refutation 313 :=
  (.combination [
    (0, 2279982972), (1, 12728844), (2, 1547464008), (3, 44869440), (4, 73248984), (6, 59251500),
    (7, 75370848), (10, 248017368), (11, 146264184), (12, 16251576), (14, 707288), (17, 8125788),
    (19, 7418500), (20, 25084652), (21, 41336228), (27, 8125788), (28, 24377364), (34, 8833076),
    (35, 25084652), (40, 24377364), (41, 8125788), (44, 32503152), (45, 32503152), (47, 707288),
    (48, 16958864), (53, 16251576), (57, 15544288), (59, 707288), (63, 32503152), (66, 16251576),
    (71, 1414576), (72, 17666152), (77, 15544288), (79, 707288), (84, 5351720), (86, 1414576),
    (88, 9485280), (92, 31795864), (94, 15544288), (98, 22962788), (100, 6711212), (105, 6003924),
    (107, 23670076), (110, 6711212), (113, 13477508), (117, 18986420), (120, 2734844), (122, 4683656),
    (124, 284460900), (125, 125378388), (127, 926844), (128, 16531452), (130, 16531452), (132, 2633256),
    (137, 16584969), (138, 15658125), (141, 33116421), (143, 33116421), (145, 18291381), (147, 13024869),
    (148, 462678), (152, 410649), (153, 18702030), (154, 18702030), (156, 873327), (160, 18291381),
    (163, 18291381), (164, 11171181), (165, 1706412), (168, 2633256), (169, 14825040), (170, 14825040),
    (174, 926844), (176, 33062904), (177, 33062904), (179, 15604608), (181, 16531452), (186, 15604608),
    (188, 16531452), (192, 1853688), (193, 926844), (194, 34916592), (195, 34916592), (196, 7120200),
    (199, 3560100), (201, 16994130), (202, 28575960), (203, 2633256), (205, 464166), (207, 462678),
    (208, 13435518), (209, 11581830), (211, 464166), (212, 11117664), (215, 12044508), (217, 1853688),
    (218, 7120200), (220, 6340632), (221, 5413788), (222, 34916592), (223, 23334762), (224, 7120200),
    (225, 8973888), (227, 926844), (231, 33062904), (235, 16531452), (236, 17458296), (240, 16531452),
    (242, 15604608), (249, 2780532), (250, 1853688), (251, 34916592), (252, 1853688), (254, 1853688),
    (255, 1260579804), (256, 172763412), (258, 219396276), (259, 221518140), (261, 2962069908), (262, 312014856),
    (263, 289580136), (264, 133572708), (265, 197140776), (267, 3056142012), (268, 296772096), (269, 331274724),
    (270, 110700624), (271, 3057202944), (272, 294650232), (273, 331274724), (274, 110700624), (275, 130012608),
    (276, 199262640), (278, 3093827436), (279, 294650232), (280, 294650232), (281, 147325116), (282, 3113691300),
    (283, 292528368), (284, 324934092), (285, 124161456), (286, 141619752), (287, 3020155824), (288, 318033972),
    (289, 314743272), (290, 125378388), (291, 2800279032), (292, 367782324), (293, 385834992), (294, 75253956),
    (295, 2863990440), (296, 339968436), (297, 339968436), (298, 105831660), (300, 138059652), (319, 736549920),
    (320, 122758320), (324, 886957776), (327, 147826296), (340, 4243728), (349, 48754728), (351, 44511000),
    (352, 51037572), (354, 18534420), (362, 9485280), (364, 376080), (365, 376080), (366, 33917728),
    (368, 23017872), (370, 1060932), (374, 1060932), (381, 35563560), (384, 36624492), (390, 26346456),
    (394, 17259912), (396, 52176504), (397, 1971060), (399, 3824748), (405, 2763816), (416, 45612261),
    (417, 48198291), (418, 50690475), (419, 34889877), (420, 1389522), (421, 1800171), (422, 1853688),
    (423, 4486944), (424, 29674000), (425, 32503152), (426, 1414576), (431, 33917728), (433, 48754728),
    (436, 32503152), (437, 48754728), (438, 9485280), (439, 33917728), (440, 32503152), (441, 48754728),
    (442, 37186808), (443, 2829152), (444, 33917728), (447, 47340152), (449, 23017872), (451, 37854872),
    (452, 33917728), (453, 32503152), (454, 37186808), (455, 47340152), (457, 9485280), (458, 48754728),
    (459, 47340152), (461, 3269080), (462, 14837000), (463, 13422424), (464, 4683656), (466, 16251576),
    (467, 14837000), (468, 6216200), (470, 11567920), (471, 10153344), (482, 7120200), (485, 13024869),
    (489, 12971352), (490, 33062904), (493, 12971352), (498, 15658125), (501, 14360874), (506, 11117664),
    (513, 1853688), (514, 13435518), (516, 1853688), (518, 1853688), (520, 356884296), (521, 200876868),
    (522, 44869440), (523, 22434720), (525, 178442148), (526, 22434720), (530, 447513792), (531, 262503252),
    (532, 77492712), (533, 109873476), (535, 261442320), (536, 76431780), (537, 75370848), (540, 441148200),
    (541, 257198592), (542, 73248984), (543, 109873476), (544, 257198592), (545, 73248984), (546, 73248984),
    (549, 294650232), (550, 147325116), (553, 147325116), (557, 396688896), (558, 222262716), (559, 47836536),
    (560, 76611180), (561, 228321984), (562, 53895804), (563, 59955072), (564, 15749616), (565, 506702760),
    (566, 317337876), (567, 127972992), (568, 63986496), (569, 314047176), (570, 124682292), (571, 121391592),
    (572, 54114396), (573, 917852376), (574, 607271340), (575, 296690304), (576, 61363224), (577, 625324008),
    (578, 314742972), (579, 332795640), (580, 115521228), (582, 596578668), (583, 362441892), (584, 128305116),
    (586, 362441892), (587, 128305116), (588, 128305116), (591, 15983136), (594, 215514216), (596, 201785208),
    (597, 33540980), (598, 61942581), (599, 103856718), (600, 113316684), (601, 153445932), (604, 133401606)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node39_checked : check (⟨[(235, -1)], -1⟩ :: ⟨[(224, 1)], 27⟩ :: ⟨[(290, -1)], -1⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node39 = true :=
  by decide +kernel

private def node27 : Refutation 313 :=
  .split 235 0 node28 node39

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node27_checked : check (⟨[(224, 1)], 27⟩ :: ⟨[(290, -1)], -1⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node27 = true :=
  Bool.and_eq_true_iff.mpr ⟨node28_checked, node39_checked⟩

private def node40 : Refutation 313 :=
  (.combination [
    (0, 121425920), (1, 1608163328), (2, 131160064), (3, 103735296), (5, 77844480), (6, 103735296),
    (7, 74059776), (9, 76339200), (10, 27396096), (11, 8630272), (13, 501760), (15, 501760),
    (16, 2895872), (19, 11526144), (20, 20156416), (26, 2394112), (27, 11024384), (33, 2394112),
    (34, 11024384), (39, 11526144), (40, 1892352), (43, 13920256), (44, 18264064), (47, 8630272),
    (52, 9132032), (54, 501760), (56, 9132032), (59, 501760), (62, 13920256), (65, 5289984),
    (70, 2895872), (71, 11526144), (76, 6236160), (78, 2394112), (83, 6236160), (85, 2394112),
    (91, 15368192), (93, 6737920), (97, 8630272), (104, 501760), (106, 9132032), (109, 501760),
    (112, 9132032), (116, 8630272), (123, 38249472), (124, 21130240), (127, 25446400), (129, 25446400),
    (139, 4616352), (140, 29206208), (142, 38438912), (147, 8376160), (150, 8376160), (151, 17070240),
    (152, 15631520), (153, 15631520), (155, 22376064), (158, 12992512), (159, 1631616), (161, 3070336),
    (162, 1631616), (165, 1438720), (166, 1438720), (168, 39877632), (169, 35261280), (175, 49454080),
    (176, 49454080), (178, 24007680), (180, 24007680), (181, 1438720), (185, 24007680), (187, 24007680),
    (189, 1438720), (191, 1438720), (192, 1438720), (193, 50892800), (194, 50892800), (200, 33822560),
    (201, 47822464), (203, 8376160), (206, 8376160), (207, 17070240), (208, 15631520), (211, 22376064),
    (214, 22376064), (215, 1631616), (216, 3070336), (219, 1438720), (220, 1438720), (221, 49261184),
    (222, 35261280), (230, 47822464), (234, 24007680), (235, 25446400), (237, 1438720), (239, 24007680),
    (241, 22376064), (244, 1438720), (248, 1438720), (249, 1438720), (250, 49261184), (251, 1438720),
    (254, 229031936), (255, 41760768), (257, 60469248), (258, 60469248), (260, 614656000), (261, 107993088),
    (262, 33933312), (263, 25446400), (264, 53286912), (266, 720039936), (267, 103735296), (268, 110272512),
    (270, 720039936), (271, 103735296), (272, 110272512), (274, 25446400), (275, 61974528), (277, 825483715),
    (278, 98096580), (279, 89203955), (280, 31263040), (281, 723497544), (282, 103346544), (283, 107009280),
    (284, 3263232), (285, 25446400), (286, 785823360), (287, 107312640), (288, 92488320), (289, 24007680),
    (290, 706621440), (291, 129626112), (292, 110272512), (294, 628776960), (295, 129626112), (296, 110272512),
    (298, 16959488), (299, 8486912), (339, 8687616), (344, 8687616), (348, 23052288), (350, 5677056),
    (351, 22077440), (353, 3813376), (359, 1016300), (360, 1016300), (361, 2766288), (362, 2766288),
    (363, 1694208), (364, 1694208), (365, 17260544), (367, 17260544), (369, 4243456), (370, 4243456),
    (372, 7204120), (373, 1282792), (380, 21647360), (383, 21647360), (389, 18578504), (395, 49454080),
    (398, 1631616), (399, 1949696), (408, 10194483), (410, 6416384), (414, 489952), (417, 29279232),
    (418, 20703712), (420, 9383552), (423, 9576448), (424, 9576448), (430, 18264064), (431, 4343808),
    (432, 23052288), (434, 4343808), (435, 18264064), (436, 23052288), (438, 13920256), (439, 13920256),
    (440, 18708480), (441, 13920256), (442, 11583488), (443, 18264064), (446, 17260544), (448, 18264064),
    (450, 17260544), (451, 18264064), (452, 18264064), (453, 18264064), (454, 17260544), (457, 23052288),
    (458, 17260544), (459, 1003520), (460, 1003520), (461, 5791744), (463, 1003520), (464, 1003520),
    (465, 5791744), (469, 4788224), (470, 3340288), (488, 15631520), (489, 49454080), (492, 11015168),
    (493, 1631616), (500, 33822560), (505, 9383552), (513, 15631520), (517, 1631616), (519, 91033600),
    (520, 82546688), (521, 74059776), (522, 91019264), (523, 107978752), (524, 8486912), (529, 311205888),
    (530, 222580736), (531, 133955584), (532, 110272512), (534, 207470592), (535, 118845440), (536, 103735296),
    (539, 311205888), (540, 222580736), (541, 133955584), (542, 110272512), (543, 207470592), (544, 118845440),
    (545, 103735296), (548, 169237580), (549, 111296665), (550, 53355750), (551, 26677875), (552, 102404040),
    (553, 44463125), (554, 35570500), (556, 296986704), (557, 211819160), (558, 126651616), (559, 100482816),
    (560, 196903392), (561, 111735848), (562, 96820080), (564, 225907200), (565, 157426560), (566, 88945920),
    (567, 44472960), (568, 142602240), (569, 74121600), (570, 59297280), (572, 466722816), (573, 356450304),
    (574, 246177792), (575, 135905280), (576, 337096704), (577, 226824192), (578, 207470592), (579, 77844480),
    (581, 388878336), (582, 278605824), (583, 168333312), (584, 58060800), (585, 259252224), (586, 148979712),
    (587, 129626112), (593, 92653568), (595, 96997376), (596, 68296704), (597, 1105056), (598, 34171744),
    (599, 48171648), (600, 83870720), (603, 57919968)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node40_checked : check (⟨[(224, -1)], -28⟩ :: ⟨[(290, -1)], -1⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node40 = true :=
  by decide +kernel

private def node26 : Refutation 313 :=
  .split 224 27 node27 node40

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node26_checked : check (⟨[(290, -1)], -1⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node26 = true :=
  Bool.and_eq_true_iff.mpr ⟨node27_checked, node40_checked⟩

private def node8 : Refutation 313 :=
  .split 290 0 node9 node26

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node8_checked : check (⟨[(234, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node8 = true :=
  Bool.and_eq_true_iff.mpr ⟨node9_checked, node26_checked⟩

private def node48 : Refutation 313 :=
  (.combination [
    (0, 632574390), (1, 1265148780), (2, 632574390), (4, 61562526), (6, 396586470), (7, 1601900769),
    (8, 113679276), (10, 86903688), (11, 1180684578), (14, 376644855), (15, 192259143), (16, 14964692),
    (21, 19908217), (23, 3340389), (24, 38213298), (25, 53177990), (31, 23248606), (32, 38213298),
    (35, 73685542), (36, 45530808), (38, 23248606), (39, 38213298), (44, 8283914), (45, 23248606),
    (49, 24740970), (51, 3340389), (52, 18305081), (54, 73685542), (57, 57155111), (59, 70345153),
    (61, 11624303), (63, 3340389), (67, 19072579), (70, 4107887), (72, 51272574), (75, 19908217),
    (76, 34872909), (78, 45530808), (81, 40587283), (84, 25622591), (89, 4943525), (90, 19908217),
    (92, 24740970), (96, 34762137), (98, 19797445), (102, 14964692), (106, 45530808), (109, 67004764),
    (111, 60495500), (117, 14964692), (121, 14964692), (126, 45530808), (128, 471421974), (129, 100343274),
    (131, 2760810), (132, 21527175), (134, 35267979), (141, 38028789), (142, 35267979), (145, 59555964),
    (147, 70535958), (149, 38028789), (151, 38028789), (157, 13740804), (158, 56478282), (159, 56478282),
    (162, 2760810), (170, 24287985), (171, 21527175), (173, 43054350), (174, 59555964), (180, 78005457),
    (181, 35267979), (182, 34951107), (183, 53717472), (185, 56478282), (191, 2760810), (194, 38028789),
    (196, 27048795), (197, 24287985), (198, 48575970), (199, 118795056), (200, 5521620), (205, 78005457),
    (206, 35267979), (207, 34951107), (208, 53717472), (211, 56478282), (217, 2760810), (221, 38028789),
    (224, 28255428), (225, 25494618), (226, 49782603), (227, 120001689), (229, 6728253), (230, 32190297),
    (233, 34951107), (234, 43054350), (235, 316872), (239, 56478282), (241, 53717472), (245, 2760810),
    (249, 70219086), (253, 31016238), (254, 28255428), (255, 49782603), (256, 120001689), (257, 5521620),
    (258, 6728253), (259, 1758286848), (260, 262004961), (262, 306899037), (263, 306899037), (265, 3939155256),
    (266, 351793113), (267, 398558019), (269, 247174386), (271, 2530297560), (272, 632574390), (273, 632574390),
    (275, 4227571878), (276, 411517764), (277, 463139544), (278, 148919244), (279, 179935482), (280, 296877870),
    (282, 4586098314), (283, 498406704), (284, 632574390), (285, 50910117), (286, 4262076684), (287, 361814280),
    (288, 463139544), (289, 150125877), (290, 182348748), (291, 4449391029), (292, 421538931), (293, 611364087),
    (294, 65709039), (295, 4063961454), (296, 603025431), (297, 640856820), (298, 48149307), (299, 3978125607),
    (300, 471421974), (301, 471421974), (302, 147365067), (304, 185109558), (336, 49703484), (353, 69745818),
    (355, 20042334), (357, 177174672), (359, 28154734), (370, 8455428), (372, 29929384), (375, 78891284),
    (376, 81745339), (377, 24047320), (379, 180259622), (381, 8154144), (388, 53361066), (391, 155542869),
    (394, 77810597), (395, 126550104), (400, 5521620), (403, 5521620), (404, 7149585), (409, 4988967),
    (419, 55857750), (420, 87443835), (421, 84683025), (422, 70773534), (423, 120477018), (424, 2760810),
    (425, 5521620), (426, 2760810), (427, 2760810), (428, 29929384), (429, 29929384), (430, 29929384),
    (431, 29929384), (432, 7516416), (435, 75460192), (436, 53047224), (437, 115276626), (439, 7516416),
    (440, 29929384), (441, 69745818), (443, 22412968), (445, 62229402), (446, 22412968), (447, 16567828),
    (448, 75460192), (449, 20789838), (451, 82140970), (453, 29929384), (455, 36610162), (456, 54670354),
    (457, 9139546), (458, 54670354), (459, 61351132), (462, 69745818), (463, 36610162), (464, 67004764),
    (465, 67004764), (466, 61290390), (470, 39816434), (471, 6680778), (474, 15075464), (475, 14197194),
    (479, 13740804), (486, 1206633), (489, 35267979), (491, 32190297), (492, 42737478), (493, 53717472),
    (499, 1206633), (502, 35267979), (503, 32190297), (504, 43944111), (506, 53717472), (507, 1206633),
    (514, 32190297), (515, 32190297), (517, 49465731), (520, 6728253), (524, 1594232076), (525, 1195674057),
    (526, 797116038), (527, 398558019), (529, 1419613635), (530, 1021055616), (531, 1244995194), (533, 1250107656),
    (534, 1265148780), (535, 632574390), (539, 632574390), (544, 638876316), (545, 378017082), (546, 117157848),
    (547, 165301056), (548, 376277796), (549, 115418562), (550, 113679276), (553, 1291579644), (554, 865458240),
    (555, 439336836), (556, 530754156), (557, 844083057), (558, 417961653), (559, 396586470), (561, 484939332),
    (562, 249736262), (563, 14533192), (564, 162887790), (565, 273250929), (566, 38047859), (567, 61562526),
    (569, 1291901490), (570, 872796546), (571, 453691602), (572, 479946009), (573, 936071598), (574, 516966654),
    (575, 580241706), (576, 290120853), (577, 2097839598), (578, 1505132085), (579, 912424572), (580, 367866366),
    (581, 1542963474), (582, 950255961), (583, 988087350), (584, 481360533), (586, 824805654), (587, 500748747),
    (588, 176691840), (590, 500748747), (591, 176691840), (592, 176691840), (598, 305199684), (600, 298582518),
    (601, 96850623), (602, 95330646), (603, 291220305), (604, 164522937), (605, 372472131), (608, 322768647)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node48_checked : check (⟨[(239, 1)], 0⟩ :: ⟨[(240, 1)], 0⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 27⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(234, -1)], -1⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node48 = true :=
  by decide +kernel

private def node49 : Refutation 313 :=
  (.combination [
    (0, 395882946), (2, 211061925), (4, 4213590), (6, 12474468), (7, 888265713), (10, 1238931),
    (11, 415725096), (14, 190580403), (15, 109808415), (16, 4882409), (18, 1987340), (19, 1369216),
    (21, 9004460), (23, 2029915), (24, 13929444), (25, 18811853), (31, 7059695), (32, 11942104),
    (36, 535994), (38, 10416251), (39, 15298660), (41, 1411791), (42, 8386336), (44, 3546502),
    (45, 8428911), (49, 8386336), (51, 42575), (52, 4924984), (55, 1411791), (57, 4694256),
    (59, 1944765), (61, 1337700), (67, 6339932), (70, 1457523), (75, 7017120), (76, 11899529),
    (78, 535994), (79, 8386336), (81, 388623), (83, 4493786), (85, 7850342), (88, 4882409),
    (96, 11752158), (98, 6869749), (102, 4736831), (104, 1987340), (111, 6724171), (114, 3356556),
    (117, 3367615), (121, 3513193), (123, 1369216), (126, 4580194), (128, 201908730), (129, 102395448),
    (132, 4928826), (135, 3915360), (141, 4928826), (142, 4928826), (145, 9857652), (147, 1013466),
    (149, 4928826), (151, 4928826), (158, 4928826), (159, 4928826), (164, 3915360), (167, 3915360),
    (168, 3915360), (170, 1013466), (171, 1013466), (173, 5942292), (180, 9857652), (183, 4928826),
    (185, 4928826), (190, 3915360), (192, 3915360), (196, 1013466), (197, 1013466), (198, 9857652),
    (199, 2026932), (205, 9857652), (208, 4928826), (211, 4928826), (216, 3915360), (219, 3915360),
    (224, 1013466), (225, 1013466), (226, 9857652), (227, 2026932), (234, 9857652), (239, 4928826),
    (241, 4928826), (244, 3915360), (246, 3915360), (253, 1013466), (254, 1013466), (255, 9857652),
    (256, 2026932), (259, 913926000), (260, 148792071), (262, 145634727), (263, 155704395), (265, 2123205171),
    (266, 179940897), (267, 198868332), (269, 124583367), (271, 1785648063), (272, 211061925), (273, 216695208),
    (275, 2197026015), (276, 205227630), (277, 213654810), (278, 100507020), (279, 105435846), (280, 135309609),
    (282, 2138080536), (283, 191746272), (284, 216695208), (285, 89635902), (286, 1982880762), (287, 184832844),
    (288, 193260024), (289, 90309627), (290, 95238453), (291, 2195933433), (292, 211189650), (293, 211766382),
    (294, 102395448), (295, 2115599301), (296, 225400143), (297, 216695208), (298, 89635902), (299, 2172940155),
    (300, 215330475), (301, 214856985), (302, 99705570), (303, 12003360), (304, 93432486), (343, 10197393),
    (346, 23766591), (349, 3627255), (351, 65869311), (355, 13824648), (357, 105435846), (359, 2132918),
    (362, 3544709), (368, 2132918), (370, 11606580), (372, 4893468), (374, 5804592), (376, 87627894),
    (377, 19753682), (378, 16014157), (379, 47467254), (385, 103974120), (388, 6320385), (391, 18711702),
    (394, 6320385), (395, 1450947), (401, 400725), (403, 400725), (404, 8480217), (419, 31610145),
    (420, 33381627), (421, 46353189), (422, 17259093), (423, 38182728), (428, 13739498), (429, 3399131),
    (430, 13739498), (431, 7026386), (432, 4000435), (434, 27773738), (435, 11606580), (436, 1867517),
    (437, 25640820), (439, 1867517), (440, 4893468), (441, 25640820), (443, 8327272), (444, 3025951),
    (445, 23773303), (446, 9739063), (448, 14275492), (450, 2668912), (451, 14360642), (453, 15412722),
    (454, 10519254), (455, 22210984), (456, 13739498), (457, 14876728), (458, 22125834), (459, 22210984),
    (462, 25640820), (463, 11691730), (466, 13498246), (467, 85150), (468, 6713112), (470, 12361016),
    (471, 5386471), (472, 2132918), (474, 5647904), (475, 4085585), (480, 4928826), (483, 8844186),
    (484, 2901894), (489, 4928826), (492, 9857652), (493, 4928826), (496, 7830720), (497, 3915360),
    (502, 4928826), (504, 9857652), (506, 4928826), (508, 7830720), (510, 3915360), (517, 9857652),
    (521, 7830720), (524, 795473328), (525, 596604996), (526, 397736664), (527, 198868332), (529, 720968277),
    (530, 522099945), (531, 646463226), (533, 708324816), (534, 422123850), (535, 309402762), (536, 196681674),
    (538, 179187738), (539, 211061925), (540, 98340837), (544, 213654810), (545, 106827405), (547, 12640770),
    (548, 108934200), (549, 2106795), (550, 4213590), (552, 6420537), (553, 216695208), (554, 108347604),
    (556, 37423404), (557, 114584838), (558, 6237234), (559, 12474468), (561, 193260024), (562, 96630012),
    (564, 12640770), (565, 98736807), (566, 2106795), (567, 4213590), (569, 223987158), (570, 116067171),
    (571, 8147184), (572, 6975486), (573, 115192956), (574, 7272969), (575, 6398754), (577, 328965420),
    (578, 201906114), (579, 74846808), (580, 37423404), (581, 193201179), (582, 66141873), (583, 57436938),
    (584, 11308599), (586, 247169145), (587, 132017730), (588, 16866315), (589, 1420470), (590, 131544240),
    (591, 16392825), (592, 15919335), (598, 104164353), (600, 110203638), (601, 6831844), (602, 38330181),
    (603, 66131655), (604, 57950415), (605, 87183015), (608, 56061987)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node49_checked : check (⟨[(239, -1)], -1⟩ :: ⟨[(240, 1)], 0⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 27⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(234, -1)], -1⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node49 = true :=
  by decide +kernel

private def node47 : Refutation 313 :=
  .split 239 0 node48 node49

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node47_checked : check (⟨[(240, 1)], 0⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 27⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(234, -1)], -1⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node47 = true :=
  Bool.and_eq_true_iff.mpr ⟨node48_checked, node49_checked⟩

private def node50 : Refutation 313 :=
  (.combination [
    (0, 4166882217), (1, 161241183), (3, 24152352), (5, 28012908), (6, 2283582960), (7, 79435122),
    (9, 90571320), (10, 291272928), (13, 589668312), (14, 283885539), (17, 5201573), (20, 19589477),
    (22, 4106816), (23, 40693246), (24, 40693246), (25, 31384857), (27, 31384857), (30, 4106816),
    (31, 4106816), (37, 40693246), (38, 40693246), (39, 31384857), (40, 31384857), (41, 28439928),
    (43, 4106816), (44, 4106816), (49, 10281088), (52, 10281088), (56, 5079515), (58, 15482661),
    (60, 10281088), (63, 10281088), (70, 5079515), (71, 15482661), (74, 36586430), (75, 36586430),
    (77, 31384857), (78, 28439928), (79, 31384857), (88, 8146502), (89, 8146502), (91, 2944929),
    (101, 6174272), (103, 14387904), (108, 9186331), (110, 9186331), (112, 2189514), (113, 6174272),
    (116, 6174272), (118, 8213632), (124, 972699), (125, 9186331), (127, 582665085), (128, 277826319),
    (131, 10289475), (144, 10289475), (148, 3688662), (155, 10289475), (163, 7288092), (166, 10289475),
    (167, 10289475), (169, 3001383), (170, 3001383), (172, 13290858), (173, 3001383), (175, 3688662),
    (178, 3688662), (179, 6600813), (180, 6600813), (181, 6600813), (185, 13978137), (189, 10289475),
    (191, 10289475), (195, 3001383), (196, 3001383), (197, 23580333), (198, 3001383), (204, 10289475),
    (205, 10289475), (206, 10289475), (211, 10289475), (215, 10289475), (218, 10289475), (223, 3001383),
    (224, 3001383), (225, 23580333), (226, 3001383), (229, 10289475), (232, 10289475), (241, 20578950),
    (243, 10289475), (245, 10289475), (252, 3001383), (253, 3001383), (254, 23580333), (255, 3001383),
    (258, 2591763687), (259, 344341980), (260, 61623297), (261, 327590844), (262, 344341980), (264, 6027126756),
    (265, 577347864), (266, 573660936), (268, 284427132), (270, 5577406347), (271, 636116295), (272, 582369234),
    (273, 237437556), (274, 6148784598), (275, 620511576), (276, 613533510), (277, 270538227), (278, 286830468),
    (279, 307380636), (281, 6030443055), (282, 589668312), (283, 582665085), (284, 280827702), (285, 3070788693),
    (286, 269453826), (287, 317758530), (288, 122650737), (289, 138942978), (290, 6115185930), (291, 639686784),
    (292, 613533510), (293, 267536844), (294, 6060191562), (295, 619416819), (296, 582665085), (297, 256326546),
    (298, 6025473783), (299, 621296766), (300, 621296766), (301, 265362723), (303, 286830468), (306, 1498542120),
    (307, 249757020), (313, 2016506664), (315, 336084444), (338, 61623297), (342, 86264193), (356, 286830468),
    (358, 10403146), (367, 10498552), (368, 2284920), (370, 24501156), (373, 5301762), (375, 281528706),
    (376, 58438146), (377, 34442694), (378, 46062138), (383, 21695073), (385, 21695073), (387, 8587143),
    (393, 36228528), (400, 2587752), (402, 2587752), (408, 4892006), (415, 2944929), (417, 2944929),
    (418, 117849483), (419, 36473667), (420, 114848100), (422, 105529035), (427, 41788003), (429, 41788003),
    (431, 15482661), (433, 70563811), (435, 5079515), (436, 28775808), (438, 15482661), (440, 70563811),
    (441, 8213632), (444, 23696293), (445, 4106816), (446, 8213632), (447, 41788003), (449, 10403146),
    (450, 8213632), (452, 28439928), (453, 5268703), (454, 36653560), (455, 13348075), (457, 19589477),
    (458, 8213632), (459, 2189514), (461, 62350179), (464, 9186331), (465, 28775808), (467, 11375845),
    (469, 33910251), (473, 19589477), (474, 4106816), (479, 3001383), (488, 3688662), (491, 3001383),
    (494, 3001383), (495, 6600813), (496, 10289475), (503, 3001383), (506, 3001383), (507, 10289475),
    (509, 10289475), (513, 10289475), (514, 6600813), (516, 3001383), (519, 3001383), (523, 2294643744),
    (524, 1720982808), (525, 1147321872), (526, 573660936), (528, 2004126348), (529, 1430465412), (530, 1713608952),
    (532, 1706235096), (533, 797357478), (534, 452425800), (535, 107494122), (538, 398678739), (539, 53747061),
    (543, 779381820), (544, 444973680), (545, 110565540), (546, 72457056), (547, 429408471), (548, 95000331),
    (549, 79435122), (552, 645694128), (553, 343856745), (554, 42019362), (555, 21009681), (556, 336853518),
    (557, 35016135), (558, 28012908), (560, 317758530), (561, 158879265), (563, 72457056), (564, 170955441),
    (565, 12076176), (566, 24152352), (568, 848912976), (569, 502916310), (570, 156919644), (571, 78459822),
    (572, 476763036), (573, 130766370), (574, 104613096), (576, 792701064), (577, 466362525), (578, 140023986),
    (579, 70011993), (580, 454111947), (581, 127773408), (582, 115522830), (583, 106763727), (585, 802439406),
    (586, 446505363), (587, 90571320), (589, 446505363), (590, 90571320), (591, 90571320), (597, 323400020),
    (599, 154950354), (600, 26166406), (601, 115076511), (602, 255074241), (603, 142943553), (604, 329106378),
    (605, 65381070), (607, 133624488)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node50_checked : check (⟨[(240, -1)], -1⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 27⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(234, -1)], -1⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node50 = true :=
  by decide +kernel

private def node46 : Refutation 313 :=
  .split 240 0 node47 node50

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node46_checked : check (⟨[(244, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 27⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(234, -1)], -1⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node46 = true :=
  Bool.and_eq_true_iff.mpr ⟨node47_checked, node50_checked⟩

private def node51 : Refutation 313 :=
  (.combination [
    (0, 1118510), (1, 70626), (2, 33206), (4, 33206), (5, 1158980), (6, 33206),
    (8, 35448), (12, 226450), (13, 136774), (14, 9964), (19, 4982), (21, 4982),
    (22, 19928), (23, 29892), (29, 9964), (30, 19928), (36, 9964), (37, 19928),
    (43, 9964), (49, 4982), (50, 14946), (55, 4982), (56, 4982), (59, 4982),
    (61, 4982), (65, 14946), (68, 4982), (73, 4982), (74, 14946), (79, 4982),
    (81, 4982), (86, 4982), (88, 4982), (94, 14946), (96, 4982), (100, 9964),
    (109, 9964), (115, 9964), (119, 9964), (126, 297884), (127, 102178), (129, 1488),
    (130, 3704), (132, 3704), (139, 4133), (140, 2645), (143, 7837), (145, 7837),
    (147, 2645), (149, 2645), (150, 1059), (156, 2645), (157, 2645), (158, 1059),
    (165, 2645), (166, 2645), (168, 4133), (169, 2645), (171, 7837), (172, 7837),
    (176, 1488), (178, 7408), (179, 7408), (181, 2216), (183, 3704), (188, 2216),
    (190, 3704), (194, 5621), (195, 4133), (196, 13029), (197, 13029), (198, 2976),
    (201, 1488), (203, 7408), (204, 7408), (206, 2216), (209, 3704), (214, 2216),
    (217, 3704), (222, 5621), (223, 4133), (224, 13029), (225, 13029), (227, 2976),
    (229, 1488), (232, 7408), (233, 7408), (237, 3704), (239, 2216), (242, 3704),
    (244, 2216), (251, 11384), (252, 9896), (253, 17304), (254, 17304), (255, 7251),
    (256, 7251), (257, 1200154), (258, 166666), (260, 196558), (261, 196558), (263, 2698460),
    (264, 226450), (265, 285485), (267, 181612), (269, 2700911), (270, 241396), (271, 304532),
    (273, 2843786), (274, 241396), (275, 304532), (276, 104095), (277, 121828), (278, 181612),
    (280, 2843786), (281, 241396), (282, 304532), (283, 104095), (284, 2843786), (285, 241396),
    (286, 304532), (287, 104095), (288, 121828), (289, 2820912), (290, 256342), (291, 308236),
    (292, 102178), (293, 2711820), (294, 300134), (295, 308996), (296, 106882), (297, 2720682),
    (298, 308996), (299, 308996), (300, 106882), (302, 128171), (351, 29892), (353, 29892),
    (355, 116065), (358, 104095), (368, 19928), (370, 19928), (373, 151720), (374, 7473),
    (377, 159193), (386, 47625), (389, 47625), (392, 47625), (393, 34596), (398, 2976),
    (401, 2976), (402, 1213), (404, 3695), (406, 13900), (407, 22762), (417, 56553),
    (418, 78706), (419, 78706), (420, 72325), (421, 72325), (422, 2547), (423, 2547),
    (424, 2976), (425, 2976), (426, 19928), (427, 19928), (428, 19928), (429, 19928),
    (433, 19928), (435, 29892), (438, 19928), (439, 29892), (441, 19928), (442, 19928),
    (443, 29892), (444, 19928), (446, 19928), (449, 29892), (451, 19928), (453, 29892),
    (454, 19928), (455, 19928), (456, 19928), (457, 29892), (460, 29892), (461, 29892),
    (464, 9964), (465, 9964), (468, 9964), (469, 9964), (472, 9964), (473, 9964),
    (487, 2645), (490, 2645), (491, 2216), (493, 2645), (495, 2216), (497, 4275),
    (500, 2645), (502, 2645), (504, 2216), (505, 2645), (508, 2216), (509, 4275),
    (515, 9896), (518, 9896), (522, 1141940), (523, 856455), (524, 570970), (525, 285485),
    (527, 1031555), (528, 746070), (529, 921170), (531, 932530), (532, 1218128), (533, 913596),
    (534, 609064), (535, 304532), (537, 1080827), (538, 776295), (539, 943526), (541, 877114),
    (542, 307808), (543, 154996), (544, 2184), (545, 96342), (546, 170507), (547, 17695),
    (548, 33206), (551, 307808), (552, 154996), (553, 2184), (554, 96342), (555, 170507),
    (556, 17695), (557, 33206), (559, 307808), (560, 154996), (561, 2184), (562, 96342),
    (563, 170507), (564, 17695), (565, 33206), (567, 412300), (568, 240838), (569, 69376),
    (570, 103880), (571, 258136), (572, 86674), (573, 103972), (574, 51986), (575, 499460),
    (576, 297346), (577, 95232), (579, 306208), (580, 104094), (581, 112956), (582, 26586),
    (584, 499460), (585, 297346), (586, 95232), (588, 297346), (589, 95232), (590, 95232),
    (596, 149460), (598, 149460), (600, 118819), (601, 109793), (602, 109793), (603, 131088),
    (606, 131088)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node51_checked : check (⟨[(244, -1)], -1⟩ :: ⟨[(224, 1)], 26⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 27⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(234, -1)], -1⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node51 = true :=
  by decide +kernel

private def node45 : Refutation 313 :=
  .split 244 0 node46 node51

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node45_checked : check (⟨[(224, 1)], 26⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 27⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(234, -1)], -1⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node45 = true :=
  Bool.and_eq_true_iff.mpr ⟨node46_checked, node51_checked⟩

private def node52 : Refutation 313 :=
  (.combination [
    (0, 8303909), (1, 8453940), (3, 8453940), (4, 6795168), (5, 8453940), (7, 7463160),
    (8, 8453940), (11, 6942240), (12, 2475240), (13, 624200), (18, 312100), (20, 312100),
    (21, 1056600), (22, 1680800), (28, 432400), (29, 1056600), (35, 432400), (36, 1056600),
    (42, 432400), (48, 120300), (49, 744500), (54, 503900), (55, 120300), (58, 503900),
    (60, 120300), (64, 936300), (67, 312100), (72, 120300), (73, 744500), (78, 503900),
    (80, 120300), (85, 503900), (87, 120300), (93, 936300), (95, 312100), (99, 816000),
    (101, 191800), (106, 191800), (108, 816000), (111, 191800), (114, 816000), (118, 816000),
    (121, 191800), (125, 5568606), (126, 1159638), (128, 58677), (129, 1276992), (131, 1276992),
    (138, 58677), (142, 1335669), (144, 1335669), (149, 1276992), (157, 1276992), (167, 58677),
    (170, 1335669), (171, 1335669), (175, 58677), (177, 2553984), (178, 2553984), (180, 1218315),
    (182, 1276992), (187, 1218315), (189, 1276992), (193, 117354), (194, 58677), (195, 2671338),
    (196, 2671338), (197, 117354), (200, 58677), (202, 2553984), (203, 2553984), (205, 1218315),
    (208, 1276992), (213, 1218315), (216, 1276992), (221, 117354), (222, 58677), (223, 2671338),
    (224, 2671338), (226, 117354), (228, 58677), (231, 2553984), (232, 2553984), (236, 1276992),
    (238, 1218315), (241, 1276992), (243, 1218315), (250, 261948), (251, 203271), (252, 2757255),
    (253, 2757255), (254, 203271), (255, 203271), (256, 22445331), (257, 3772440), (259, 5645040),
    (260, 5645040), (262, 47029629), (263, 7517640), (264, 5392575), (265, 73536), (266, 4708740),
    (268, 60337887), (269, 8453940), (270, 9223551), (272, 60337887), (273, 8453940), (274, 9223551),
    (276, 1538940), (277, 4708740), (279, 60337887), (280, 8453940), (281, 9223551), (283, 60337887),
    (284, 8453940), (285, 9223551), (287, 1538940), (288, 74550303), (289, 9390240), (290, 10500543),
    (291, 1159638), (292, 54750582), (293, 11262840), (294, 9399582), (295, 27240), (296, 54750582),
    (297, 11262840), (298, 9399582), (299, 27240), (301, 1769451), (322, 7463160), (324, 1243860),
    (350, 1872600), (352, 1872600), (353, 191800), (354, 1320810), (367, 1248400), (369, 1248400),
    (371, 914076), (372, 914076), (373, 1849452), (374, 914076), (375, 914076), (376, 1849452),
    (382, 1922064), (385, 1922064), (388, 1922064), (391, 1922064), (392, 740202), (397, 117354),
    (400, 117354), (401, 130389), (416, 2612802), (417, 1814064), (418, 1814064), (419, 3373071),
    (420, 3373071), (421, 1335669), (422, 1335669), (423, 117354), (424, 117354), (425, 1248400),
    (426, 1248400), (427, 1056600), (428, 1056600), (432, 1248400), (433, 191800), (434, 1872600),
    (436, 191800), (437, 1248400), (438, 1872600), (440, 1056600), (441, 1056600), (442, 1680800),
    (443, 1056600), (445, 1248400), (446, 191800), (448, 1872600), (449, 191800), (450, 1248400),
    (452, 1872600), (453, 1056600), (454, 1056600), (455, 1056600), (456, 1680800), (459, 1872600),
    (460, 1872600), (463, 624200), (464, 624200), (467, 624200), (468, 624200), (471, 816000),
    (472, 816000), (490, 1218315), (494, 1218315), (496, 85917), (503, 1218315), (507, 1218315),
    (508, 85917), (514, 203271), (517, 203271), (521, 21129084), (522, 15810045), (523, 10491006),
    (524, 5245503), (526, 15005790), (527, 9686751), (528, 8882496), (531, 25361820), (532, 18060333),
    (533, 10758846), (534, 9223551), (536, 16907880), (537, 9606393), (538, 8453940), (541, 25361820),
    (542, 18060333), (543, 10758846), (544, 9223551), (545, 16907880), (546, 9606393), (547, 8453940),
    (550, 25361820), (551, 18060333), (552, 10758846), (553, 9223551), (554, 16907880), (555, 9606393),
    (556, 8453940), (558, 25361820), (559, 18060333), (560, 10758846), (561, 9223551), (562, 16907880),
    (563, 9606393), (564, 8453940), (566, 30603132), (567, 22002429), (568, 13401726), (569, 8181267),
    (570, 22372530), (571, 13771827), (572, 14141928), (573, 7070964), (574, 33679560), (575, 24307218),
    (576, 14934876), (577, 5589774), (578, 22443960), (579, 13071618), (580, 11208360), (583, 33679560),
    (584, 24307218), (585, 14934876), (586, 5589774), (587, 22443960), (588, 13071618), (589, 11208360),
    (595, 8212200), (597, 8212200), (598, 5851338), (599, 1620135), (600, 3754542), (601, 3754542),
    (602, 5967834), (605, 5967834)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node52_checked : check (⟨[(224, -1)], -27⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 27⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(234, -1)], -1⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node52 = true :=
  by decide +kernel

private def node44 : Refutation 313 :=
  .split 224 26 node45 node52

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node44_checked : check (⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 27⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(234, -1)], -1⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node44 = true :=
  Bool.and_eq_true_iff.mpr ⟨node45_checked, node52_checked⟩

private def node53 : Refutation 313 :=
  (.combination [
    (0, 310295055), (2, 10805040), (3, 140423940), (4, 11480808), (6, 5354304), (7, 13212768),
    (10, 32122596), (11, 21666900), (12, 1742616), (14, 871308), (17, 871308), (20, 2613924),
    (21, 4356540), (28, 1742616), (34, 871308), (35, 2613924), (39, 1742616), (48, 1742616),
    (53, 2613924), (55, 871308), (57, 1742616), (63, 3416500), (66, 1673884), (71, 871308),
    (72, 2613924), (77, 1742616), (84, 871308), (86, 871308), (92, 3485232), (94, 1742616),
    (98, 1742616), (105, 871308), (107, 2613924), (113, 1742616), (117, 2613924), (120, 871308),
    (124, 41965848), (125, 13055010), (127, 199896), (128, 2461518), (130, 1814340), (137, 1391154),
    (138, 1191258), (141, 3852672), (143, 3205494), (145, 1191258), (147, 1294356), (148, 1270260),
    (156, 623082), (160, 1294356), (163, 1191258), (164, 1294356), (166, 743976), (167, 544080),
    (169, 3205494), (170, 2558316), (174, 199896), (176, 3731778), (177, 3628680), (179, 1070364),
    (181, 1270260), (182, 1191258), (186, 1614444), (188, 1814340), (192, 1046970), (193, 847074),
    (194, 5322828), (195, 4131570), (196, 502890), (199, 96798), (201, 3731778), (202, 3731778),
    (204, 1070364), (207, 1270260), (208, 1294356), (212, 1717542), (215, 1917438), (220, 943872),
    (221, 743976), (222, 5322828), (223, 4028472), (225, 399792), (227, 199896), (230, 3731778),
    (231, 3383454), (232, 103098), (235, 1270260), (237, 1070364), (238, 1191258), (240, 1814340),
    (242, 1369218), (246, 103098), (249, 1896090), (250, 1046970), (251, 5726826), (252, 4780794),
    (253, 1152114), (254, 1049016), (255, 168338952), (256, 24280824), (258, 26894748), (259, 29508672),
    (261, 376329432), (262, 37350444), (263, 39733920), (265, 26894748), (267, 403262796), (268, 39964368),
    (269, 45176940), (270, 13375800), (271, 412467582), (272, 37350444), (273, 46809180), (274, 12934818),
    (275, 16645248), (276, 29508672), (278, 403744974), (279, 37350444), (280, 45176940), (281, 13272702),
    (282, 402214791), (283, 52064823), (284, 47118474), (285, 12728622), (286, 16439052), (287, 430235712),
    (288, 37350444), (289, 48481392), (290, 14246268), (291, 385708164), (292, 45192216), (293, 45776628),
    (294, 13825128), (295, 386685234), (296, 42578292), (297, 47408868), (298, 13384146), (300, 16195920),
    (318, 127916916), (320, 21319486), (340, 5227848), (349, 5227848), (353, 15589932), (362, 5776101),
    (363, 5776101), (366, 3485232), (368, 3485232), (370, 512790), (372, 21666900), (374, 1375694),
    (376, 639618), (381, 5677176), (384, 8219292), (387, 7018504), (391, 7420632), (396, 399792),
    (398, 2415288), (399, 645018), (400, 2857056), (401, 649224), (415, 7652040), (416, 7428750),
    (417, 10042674), (418, 10857534), (419, 13471458), (420, 1470156), (421, 822978), (422, 399792),
    (423, 296694), (425, 3485232), (426, 5227848), (427, 3485232), (428, 940040), (431, 5227848),
    (432, 940040), (433, 5227848), (435, 940040), (436, 3485232), (437, 5227848), (439, 4287808),
    (440, 2545192), (441, 4287808), (442, 2545192), (443, 3485232), (444, 5227848), (447, 3485232),
    (449, 3485232), (451, 3485232), (452, 5227848), (453, 3485232), (454, 3485232), (455, 3485232),
    (458, 5227848), (459, 3485232), (460, 1742616), (462, 1742616), (466, 1742616), (468, 1742616),
    (470, 1742616), (471, 940040), (481, 103098), (485, 1191258), (488, 103098), (489, 1070364),
    (493, 1614444), (494, 245226), (498, 1191258), (502, 1070364), (505, 348324), (506, 1717542),
    (507, 103098), (513, 502890), (516, 399792), (520, 158935680), (521, 119201760), (522, 79467840),
    (523, 39733920), (525, 137175168), (526, 97441248), (527, 115414656), (529, 103073496), (530, 66389904),
    (531, 40265940), (532, 14141976), (533, 18425340), (535, 39801336), (536, 13677372), (537, 13212768),
    (540, 60312060), (541, 34656990), (542, 9001920), (543, 20939544), (544, 35896434), (545, 10241364),
    (546, 11480808), (549, 58960524), (550, 34074790), (551, 9189056), (552, 18631536), (553, 34882782),
    (554, 9997048), (555, 10805040), (557, 112102164), (558, 77712312), (559, 43322460), (560, 21661230),
    (561, 72765963), (562, 38376111), (563, 33429762), (564, 6822183), (565, 63924168), (566, 37109676),
    (567, 10295184), (568, 19988856), (569, 40819992), (570, 14005500), (571, 17715816), (572, 8857908),
    (573, 87362400), (574, 55410900), (575, 23459400), (576, 5333028), (577, 55995312), (578, 24043812),
    (579, 24628224), (580, 7086264), (582, 74198292), (583, 42588858), (584, 10979424), (586, 45004146),
    (587, 13394712), (588, 15810000), (594, 25726848), (596, 26139240), (597, 7572528), (598, 13511562),
    (599, 18881880), (600, 18106392), (601, 22431558), (604, 19920732)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node53_checked : check (⟨[(275, -1)], -1⟩ :: ⟨[(224, 1)], 27⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(234, -1)], -1⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node53 = true :=
  by decide +kernel

private def node43 : Refutation 313 :=
  .split 275 0 node44 node53

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node43_checked : check (⟨[(224, 1)], 27⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(234, -1)], -1⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node43 = true :=
  Bool.and_eq_true_iff.mpr ⟨node44_checked, node53_checked⟩

private def node54 : Refutation 313 :=
  (.combination [
    (0, 14822920), (1, 11343360), (2, 3952200), (3, 12761280), (5, 9925440), (6, 12761280),
    (9, 9216480), (10, 3544800), (11, 945280), (13, 236320), (15, 236320), (16, 472640),
    (19, 1417920), (20, 2363200), (26, 236320), (27, 1181600), (33, 236320), (34, 1181600),
    (39, 391160), (43, 627480), (44, 1336440), (47, 945280), (52, 1181600), (54, 236320),
    (56, 1181600), (59, 236320), (62, 1654240), (65, 708960), (70, 472640), (71, 1417920),
    (76, 708960), (78, 236320), (83, 708960), (85, 236320), (91, 1890560), (93, 945280),
    (97, 945280), (104, 236320), (106, 1181600), (109, 236320), (112, 1181600), (116, 945280),
    (123, 5671680), (124, 2045400), (127, 2045400), (129, 2045400), (136, 236320), (137, 236320),
    (140, 2281720), (142, 2281720), (144, 236320), (146, 236320), (147, 1809080), (152, 236320),
    (153, 236320), (154, 236320), (155, 597240), (159, 1448160), (161, 1211840), (162, 1448160),
    (168, 2045400), (169, 2045400), (175, 4090800), (176, 4090800), (178, 2045400), (180, 2045400),
    (185, 2045400), (187, 2045400), (193, 4090800), (194, 4090800), (200, 4090800), (201, 2642640),
    (203, 2045400), (206, 2045400), (211, 597240), (214, 597240), (215, 1448160), (216, 1448160),
    (217, 1434405), (221, 2642640), (222, 4090800), (229, 4090800), (230, 4077045), (234, 2045400),
    (236, 2045400), (239, 2045400), (241, 2031645), (250, 4077045), (251, 4090800), (254, 27242040),
    (255, 4962720), (257, 7089600), (258, 7089600), (260, 85710870), (261, 12052320), (262, 11049990),
    (263, 2045400), (264, 6380640), (266, 76274520), (267, 12761280), (268, 11807880), (270, 76274520),
    (271, 12761280), (272, 11807880), (274, 2045400), (275, 7798560), (277, 76983480), (278, 11343360),
    (279, 11807880), (281, 89660445), (282, 11863740), (283, 10345965), (284, 2896320), (285, 2045400),
    (286, 103998381), (287, 12210684), (288, 13839525), (289, 2045400), (290, 74636520), (291, 15597120),
    (292, 11807880), (294, 74196360), (295, 15597120), (296, 11807880), (299, 2045400), (320, 9485280),
    (322, 1580880), (339, 1417920), (344, 1417920), (348, 2835840), (351, 1336440), (361, 173460),
    (362, 173460), (363, 52788), (364, 52788), (365, 1890560), (367, 1890560), (369, 1344560),
    (370, 1344560), (371, 937160), (372, 1010520), (373, 2053520), (374, 562240), (380, 1491280),
    (383, 1491280), (386, 2200240), (390, 1393824), (398, 13755), (399, 1499400), (405, 5378310),
    (414, 996520), (415, 717080), (416, 717080), (417, 4098920), (418, 4068680), (419, 1809080),
    (420, 597240), (423, 945280), (424, 945280), (425, 1026760), (426, 1026760), (430, 2363200),
    (431, 708960), (432, 2835840), (434, 708960), (435, 2363200), (436, 2835840), (438, 1654240),
    (439, 1654240), (440, 2126880), (441, 1654240), (442, 1890560), (443, 2363200), (446, 1890560),
    (448, 2363200), (450, 1890560), (451, 2363200), (452, 2363200), (453, 2363200), (454, 1890560),
    (457, 2835840), (458, 1890560), (459, 472640), (460, 472640), (461, 945280), (463, 472640),
    (464, 472640), (465, 945280), (469, 472640), (470, 236320), (484, 236320), (488, 2045400),
    (492, 2045400), (493, 13755), (497, 236320), (501, 2045400), (505, 597240), (517, 1448160),
    (519, 31927560), (520, 22922970), (521, 13918380), (522, 6959190), (524, 21920640), (525, 12916050),
    (526, 11913720), (529, 38283840), (530, 27967240), (531, 17650640), (532, 11807880), (534, 25522560),
    (535, 15205960), (536, 12761280), (539, 38283840), (540, 27967240), (541, 17650640), (542, 11807880),
    (543, 25522560), (544, 15205960), (545, 12761280), (548, 34030080), (549, 24422440), (550, 14814800),
    (551, 11807880), (552, 22686720), (553, 13079080), (554, 11343360), (556, 24005940), (557, 16556295),
    (558, 9106650), (559, 4553325), (560, 15038520), (561, 7588875), (562, 6071100), (564, 34722756),
    (565, 24322455), (566, 13922154), (567, 9748725), (568, 24557472), (569, 14157171), (570, 14392188),
    (571, 6272304), (572, 47231520), (573, 35423640), (574, 23615760), (575, 11807880), (576, 31634400),
    (577, 19826520), (578, 16037280), (579, 440160), (581, 46791360), (582, 34983480), (583, 23175600),
    (584, 11367720), (585, 31194240), (586, 19386360), (587, 15597120), (593, 12133800), (595, 12842760),
    (596, 7961520), (598, 4718280), (599, 3270120), (600, 7472640), (603, 4606560)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node54_checked : check (⟨[(224, -1)], -28⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(234, -1)], -1⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node54 = true :=
  by decide +kernel

private def node42 : Refutation 313 :=
  .split 224 27 node43 node54

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node42_checked : check (⟨[(265, 1)], 0⟩ :: ⟨[(234, -1)], -1⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node42 = true :=
  Bool.and_eq_true_iff.mpr ⟨node43_checked, node54_checked⟩

private def node55 : Refutation 313 :=
  (.combination [
    (0, 11875152186), (1, 5178995584), (2, 338967168), (4, 138218304), (5, 387128352), (8, 1330961856),
    (9, 939180480), (10, 65296896), (14, 32648448), (15, 32648448), (18, 97945344), (19, 163242240),
    (25, 32648448), (26, 97945344), (33, 65296896), (37, 65296896), (46, 65296896), (51, 65296896),
    (55, 97945344), (58, 32648448), (61, 138113152), (64, 72816256), (69, 32648448), (70, 97945344),
    (75, 32648448), (77, 32648448), (82, 65296896), (90, 130593792), (92, 65296896), (96, 65296896),
    (105, 65296896), (108, 32648448), (111, 97945344), (115, 97945344), (118, 32648448), (122, 1747188336),
    (123, 545240544), (126, 57687360), (128, 130740624), (132, 5899968), (135, 133169712), (136, 133169712),
    (139, 190857072), (141, 261481248), (143, 133169712), (145, 139069680), (151, 78953232), (152, 78953232),
    (153, 90753168), (155, 2429088), (156, 2429088), (158, 8329056), (161, 8329056), (164, 51787392),
    (165, 51787392), (167, 107045664), (168, 182528016), (174, 136640592), (175, 136640592), (176, 33065808),
    (177, 78953232), (179, 78953232), (184, 5899968), (186, 5899968), (188, 124840656), (190, 51787392),
    (191, 51787392), (192, 115374720), (193, 261481248), (199, 142540560), (200, 122411568), (201, 27165840),
    (202, 64724208), (205, 84853200), (211, 8329056), (212, 8329056), (215, 139069680), (216, 8329056),
    (217, 11799936), (218, 66016416), (219, 66016416), (220, 115374720), (221, 281610240), (223, 20128992),
    (224, 27165840), (227, 27165840), (228, 88588296), (229, 103574784), (233, 84853200), (235, 58066776),
    (238, 11799936), (243, 146106528), (247, 66016416), (248, 66016416), (249, 123703776), (250, 254823816),
    (252, 20128992), (253, 7071614592), (254, 1037125824), (256, 1233016512), (257, 1135071168), (259, 15972568752),
    (260, 1526852544), (261, 1591826160), (262, 116517712), (263, 1135071168), (265, 17683806720), (266, 1526852544),
    (267, 1984048032), (268, 569862096), (269, 16685141616), (270, 1624797888), (271, 1764888240), (272, 642915360),
    (273, 720731712), (274, 1233016512), (276, 17225132520), (277, 2126159160), (278, 2001747936), (279, 572291184),
    (280, 16827808767), (281, 1541444514), (282, 1730530224), (283, 685602432), (284, 743289792), (285, 18107735976),
    (286, 1526852544), (287, 2020848936), (288, 609849552), (289, 16350255312), (290, 1722743232), (291, 2001747936),
    (292, 572291184), (293, 16164131376), (294, 1820688576), (295, 1782588144), (296, 645344448), (298, 743289792),
    (315, 4298577858), (318, 716429643), (343, 195890688), (347, 195890688), (351, 604214000), (358, 232417320),
    (359, 232417320), (360, 4863990), (361, 4863990), (364, 130593792), (366, 130593792), (368, 48431680),
    (370, 822662768), (371, 89419653), (375, 62559504), (379, 369318384), (382, 149888096), (384, 20128992),
    (388, 154430415), (389, 329330928), (393, 108439104), (394, 26786424), (397, 11799936), (398, 97945344),
    (413, 92376144), (414, 314390880), (415, 202216512), (416, 331820256), (417, 409636608), (422, 130593792),
    (424, 130593792), (425, 195890688), (426, 25129088), (429, 130593792), (430, 25129088), (431, 195890688),
    (433, 25129088), (434, 195890688), (435, 195890688), (437, 105464704), (438, 170761600), (439, 170761600),
    (440, 105464704), (441, 130593792), (442, 130593792), (445, 130593792), (447, 195890688), (449, 130593792),
    (450, 130593792), (451, 195890688), (452, 130593792), (453, 130593792), (456, 195890688), (457, 130593792),
    (460, 65296896), (463, 65296896), (464, 65296896), (467, 65296896), (468, 65296896), (469, 25129088),
    (473, 75482352), (480, 8329056), (483, 133169712), (485, 21265872), (487, 78953232), (488, 14986488),
    (491, 8329056), (493, 8329056), (496, 127269744), (497, 7036848), (499, 6657432), (500, 58824240),
    (508, 27165840), (509, 21265872), (511, 20128992), (514, 20128992), (516, 20128992), (518, 5668198368),
    (519, 4192889920), (520, 2717581472), (521, 1358790736), (523, 4862077536), (524, 3386769088), (525, 4055956704),
    (527, 3885178464), (528, 2301109248), (529, 1256241696), (530, 211374144), (531, 844323840), (533, 1344118800),
    (534, 299251248), (535, 387128352), (538, 2302732224), (539, 1330647440), (540, 358562656), (541, 479057520),
    (542, 1320849696), (543, 348764912), (544, 338967168), (547, 4512857664), (548, 3083400912), (549, 1653944160),
    (550, 796778592), (551, 2958989688), (552, 1529532936), (553, 1405121712), (554, 423544920), (555, 1881923814),
    (556, 991426437), (557, 100929060), (558, 359325360), (559, 1026081732), (560, 135584355), (561, 170239650),
    (563, 2448312864), (564, 1366644408), (565, 284975952), (566, 801149832), (567, 1531309872), (568, 449641416),
    (569, 614306880), (570, 307153440), (571, 3065444448), (572, 1744426800), (573, 423409152), (575, 1914992400),
    (576, 593974752), (577, 764540352), (578, 186379488), (580, 2880687936), (581, 1743444240), (582, 606200544),
    (583, 114301296), (584, 1705343808), (585, 568100112), (586, 529999680), (592, 1024569600), (594, 979453440),
    (595, 138218304), (596, 310553376), (597, 762831456), (598, 621488016), (599, 918464160), (602, 806289792)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node55_checked : check (⟨[(265, -1)], -1⟩ :: ⟨[(234, -1)], -1⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node55 = true :=
  by decide +kernel

private def node41 : Refutation 313 :=
  .split 265 0 node42 node55

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node41_checked : check (⟨[(234, -1)], -1⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node41 = true :=
  Bool.and_eq_true_iff.mpr ⟨node42_checked, node55_checked⟩

private def node7 : Refutation 313 :=
  .split 234 0 node8 node41

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node7_checked : check (⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node7 = true :=
  Bool.and_eq_true_iff.mpr ⟨node8_checked, node41_checked⟩

private def node61 : Refutation 313 :=
  (.combination [
    (0, 127620), (1, 158016), (3, 79008), (4, 840), (5, 998904), (7, 78624),
    (8, 15018), (9, 360), (11, 69060), (12, 39552), (13, 3300), (15, 16),
    (18, 1642), (20, 1642), (21, 6568), (22, 9868), (28, 3252), (29, 6552),
    (35, 3268), (36, 6568), (40, 48), (42, 3252), (48, 1626), (49, 4926),
    (54, 1690), (55, 1610), (58, 1674), (60, 1626), (64, 4990), (67, 1690),
    (72, 1626), (73, 4926), (78, 1690), (80, 1610), (85, 1674), (87, 1626),
    (93, 4990), (95, 1690), (99, 3316), (101, 16), (108, 3332), (111, 16),
    (114, 3316), (118, 3300), (123, 32), (125, 83322), (126, 19704), (129, 25032),
    (131, 4926), (138, 2310), (139, 2310), (142, 27342), (144, 7236), (146, 2310),
    (148, 2310), (153, 22722), (157, 2616), (161, 17490), (164, 22215), (165, 18210),
    (167, 4926), (168, 4926), (170, 29958), (171, 9852), (177, 25032), (178, 29757),
    (179, 24831), (183, 25032), (187, 20106), (189, 24831), (193, 4926), (194, 4926),
    (195, 54789), (196, 9852), (202, 25032), (203, 25752), (204, 24831), (209, 25032),
    (213, 20106), (216, 20826), (221, 4926), (222, 4926), (223, 50784), (224, 9852),
    (227, 24831), (230, 24831), (231, 201), (239, 49863), (241, 24831), (243, 19905),
    (246, 4926), (250, 4926), (251, 4926), (252, 49863), (253, 9852), (256, 339036),
    (257, 49356), (259, 59208), (260, 59256), (262, 722262), (263, 69204), (264, 68544),
    (265, 34182), (266, 54330), (268, 782637), (269, 74130), (270, 83322), (271, 29556),
    (272, 915627), (273, 140727), (274, 157815), (276, 34482), (277, 54330), (279, 775128),
    (280, 74130), (281, 83322), (282, 29556), (283, 823938), (284, 74082), (285, 145800),
    (286, 8010), (287, 34482), (288, 829584), (289, 79008), (290, 158016), (292, 771570),
    (293, 88956), (294, 83322), (295, 29556), (296, 817764), (297, 98424), (298, 157632),
    (300, 860), (301, 33622), (322, 2640), (324, 440), (327, 167202), (328, 27867),
    (341, 96), (350, 9852), (352, 9852), (354, 300), (359, 22215), (360, 22215),
    (367, 6632), (369, 6600), (372, 6195), (374, 10238), (375, 8698), (376, 15126),
    (382, 8631), (384, 4725), (388, 6128), (390, 720), (391, 26182), (392, 39504),
    (399, 29604), (400, 4926), (401, 5070), (406, 9516), (417, 2310), (418, 2358),
    (419, 7284), (420, 7284), (422, 2616), (425, 6536), (426, 6600), (427, 6632),
    (428, 6600), (431, 32), (432, 6632), (434, 9884), (437, 6600), (438, 9884),
    (440, 6632), (441, 6600), (442, 9884), (443, 6632), (444, 32), (445, 6632),
    (448, 9884), (450, 6600), (452, 9884), (453, 6632), (454, 6600), (455, 6632),
    (456, 9884), (459, 9884), (460, 9884), (463, 3252), (464, 3252), (465, 32),
    (467, 3284), (468, 3284), (471, 3252), (472, 3252), (486, 2310), (493, 15180),
    (494, 20106), (495, 201), (499, 2310), (505, 15180), (506, 201), (507, 20106),
    (511, 24831), (512, 24831), (517, 4725), (519, 4005), (521, 69084), (522, 34722),
    (523, 360), (524, 180), (526, 34362), (531, 104166), (532, 59031), (533, 13896),
    (534, 24210), (536, 59592), (537, 14457), (538, 15018), (541, 617085), (542, 459270),
    (543, 301455), (544, 143640), (545, 476358), (546, 318543), (547, 335631), (548, 194904),
    (550, 119184), (551, 71546), (552, 23908), (553, 24210), (554, 74610), (555, 26972),
    (556, 30036), (557, 15018), (558, 248268), (559, 136660), (560, 25052), (562, 182196),
    (563, 70588), (564, 116124), (565, 58062), (566, 237024), (567, 118512), (570, 158016),
    (571, 39504), (572, 79008), (574, 155952), (575, 102186), (576, 48420), (577, 24210),
    (578, 96552), (579, 42786), (580, 37152), (581, 7308), (583, 295272), (584, 167244),
    (585, 39216), (587, 196848), (588, 68820), (589, 98424), (595, 49548), (597, 49548),
    (598, 10888), (599, 27036), (600, 24114), (601, 89829), (602, 108612), (605, 104607),
    (607, 183)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node61_checked : check (⟨[(270, 1)], 0⟩ :: ⟨[(280, 1)], 0⟩ :: ⟨[(224, 1)], 27⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(255, -1)], -1⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node61 = true :=
  by decide +kernel

private def node62 : Refutation 313 :=
  (.combination [
    (0, 9856637442), (1, 2097402240), (3, 1523717112), (4, 106931664), (5, 10121103291), (7, 1307664576),
    (8, 735764616), (9, 45827856), (11, 1165313784), (12, 567380940), (20, 119467776), (21, 77864952),
    (22, 77864952), (23, 77864952), (24, 77864952), (26, 77864952), (48, 77864952), (49, 77864952),
    (51, 77864952), (52, 77864952), (53, 77864952), (71, 119467776), (74, 119467776), (78, 119467776),
    (81, 119467776), (85, 119467776), (88, 119467776), (96, 119467776), (97, 119467776), (99, 119467776),
    (101, 119467776), (106, 119467776), (108, 119467776), (111, 119467776), (114, 119467776), (122, 119467776),
    (123, 119467776), (125, 1603026246), (128, 5887468), (129, 88295078), (131, 199418150), (134, 5887468),
    (135, 17149238), (138, 32332740), (139, 26445272), (142, 120627818), (144, 231750890), (146, 11539542),
    (148, 49481978), (149, 31395552), (153, 30454254), (155, 41993796), (156, 88067208), (163, 172972878),
    (164, 23036706), (165, 63901224), (167, 173910066), (168, 168022598), (170, 262205144), (171, 373328216),
    (175, 14905730), (177, 167571894), (178, 228342324), (179, 167571894), (180, 73389348), (182, 79276816),
    (187, 23036706), (189, 28924174), (191, 161475714), (193, 173910066), (194, 168022598), (195, 291129318),
    (196, 452605032), (202, 190608600), (203, 246170136), (204, 144535188), (205, 50352642), (208, 102313522),
    (209, 37942436), (216, 46751986), (218, 199418150), (220, 17149238), (221, 214186506), (222, 208299038),
    (223, 349233570), (224, 515918178), (226, 63313146), (227, 144535188), (230, 150422656), (232, 60770430),
    (236, 96426054), (238, 56240110), (239, 142291680), (241, 40864518), (243, 5887468), (246, 308976288),
    (249, 5208894), (250, 214186506), (251, 208299038), (252, 308369052), (253, 469844766), (255, 63313146),
    (256, 5078616396), (257, 670232664), (258, 130743132), (259, 347866158), (260, 645245892), (262, 5433248070),
    (263, 570554316), (264, 486536580), (265, 231811326), (266, 800975796), (268, 12721211622), (269, 1165313784),
    (270, 1823194290), (271, 214774584), (272, 12065607117), (273, 1818834087), (274, 1672136364), (275, 209565690),
    (276, 567380940), (277, 286842564), (279, 11391688476), (280, 1523717112), (281, 1892304408), (282, 208977612),
    (283, 11225003868), (284, 1523717112), (285, 1725619800), (286, 208977612), (287, 327517380), (288, 10773853764),
    (289, 1523717112), (290, 2097402240), (292, 11391688476), (293, 1523717112), (294, 1892304408), (295, 208977612),
    (296, 10926852732), (297, 1725619800), (298, 1725619800), (299, 208977612), (300, 289327500), (301, 335569614),
    (302, 1336128948), (305, 222688158), (306, 3120407352), (309, 520067892), (311, 784458792), (313, 130743132),
    (315, 7421247288), (317, 1236874548), (327, 3083490648), (328, 513915108), (334, 297379734), (354, 38189880),
    (359, 217840101), (360, 217840101), (376, 38189880), (382, 430471308), (387, 46073412), (390, 40864518),
    (392, 286842564), (397, 46073412), (400, 40864518), (406, 201902688), (414, 57516174), (415, 57516174),
    (416, 518212848), (417, 151289858), (418, 134140620), (419, 583243350), (421, 37283020), (422, 5887468),
    (423, 20793198), (424, 5887468), (425, 77864952), (426, 77864952), (430, 119467776), (432, 77864952),
    (437, 77864952), (443, 119467776), (444, 316800504), (446, 119467776), (448, 238935552), (449, 119467776),
    (452, 238935552), (456, 119467776), (460, 316800504), (462, 119467776), (464, 238935552), (465, 119467776),
    (468, 238935552), (472, 119467776), (479, 79727520), (483, 17239734), (486, 32332740), (489, 41993796),
    (490, 79276816), (492, 102764226), (494, 28924174), (496, 17239734), (499, 9296034), (501, 59233530),
    (503, 33203404), (504, 120003960), (511, 150422656), (512, 142291680), (514, 105306942), (517, 160868478),
    (521, 555278364), (522, 300553110), (523, 45827856), (524, 22913928), (526, 254725254), (531, 2636843016),
    (532, 1458894618), (533, 280946220), (534, 609186330), (536, 1686303816), (537, 508355418), (538, 735764616),
    (541, 5431151316), (542, 3968580642), (543, 2506009968), (544, 1253004984), (545, 3821882919), (546, 2359312245),
    (547, 2212614522), (548, 812911815), (550, 4841002776), (551, 3157675980), (552, 1474349184), (554, 3526263276),
    (555, 1842936480), (556, 2211523776), (557, 1105761888), (558, 4841002776), (559, 3324360588), (560, 1807718400),
    (561, 500053824), (562, 3526263276), (563, 2009621088), (564, 2211523776), (565, 1105761888), (566, 4571151336),
    (567, 2760591660), (568, 950031984), (570, 3047434224), (571, 1236874548), (572, 1523717112), (574, 4841002776),
    (575, 3157675980), (576, 1474349184), (578, 3526263276), (579, 1842936480), (580, 2211523776), (581, 1105761888),
    (583, 4340948952), (584, 2824306764), (585, 1307664576), (587, 2824306764), (588, 1307664576), (589, 1307664576),
    (595, 597932844), (597, 481972488), (598, 443782608), (599, 574309098), (600, 884648280), (601, 1044718284),
    (602, 1365536562), (605, 1897497606)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node62_checked : check (⟨[(270, -1)], -1⟩ :: ⟨[(280, 1)], 0⟩ :: ⟨[(224, 1)], 27⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(255, -1)], -1⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node62 = true :=
  by decide +kernel

private def node60 : Refutation 313 :=
  .split 270 0 node61 node62

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node60_checked : check (⟨[(280, 1)], 0⟩ :: ⟨[(224, 1)], 27⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(255, -1)], -1⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node60 = true :=
  Bool.and_eq_true_iff.mpr ⟨node61_checked, node62_checked⟩

private def node63 : Refutation 313 :=
  (.combination [
    (0, 587560068), (2, 41168820), (3, 510750), (4, 350040705), (6, 28668672), (7, 16939908),
    (10, 68967658), (11, 30646607), (14, 141498), (17, 141498), (19, 1929390), (20, 4422270),
    (21, 4422270), (24, 4139274), (25, 4139274), (27, 4280772), (28, 4280772), (30, 2791434),
    (31, 4139274), (32, 4139274), (34, 4422270), (35, 4422270), (36, 2791434), (37, 4139274),
    (38, 4139274), (40, 1489338), (41, 1489338), (44, 1347840), (47, 141498), (48, 141498),
    (58, 141498), (59, 141498), (70, 1646394), (73, 1646394), (77, 1504896), (80, 1787892),
    (84, 1646394), (87, 1646394), (95, 1504896), (96, 1787892), (98, 1787892), (100, 1787892),
    (105, 1646394), (107, 1646394), (110, 1787892), (113, 1787892), (121, 1646394), (122, 1646394),
    (124, 71964388), (125, 24938303), (128, 2737194), (130, 2878692), (134, 306450), (137, 306450),
    (138, 306450), (141, 3043644), (143, 3185142), (146, 612900), (148, 730944), (152, 1699800),
    (154, 1244490), (156, 589446), (162, 1982796), (163, 1527486), (166, 2147748), (167, 2147748),
    (169, 4884942), (170, 5026440), (173, 148860), (174, 306450), (176, 4861488), (177, 5144484),
    (179, 1975434), (181, 1975434), (182, 455310), (186, 1833936), (188, 2116932), (190, 738306),
    (192, 2147748), (193, 2147748), (194, 7001874), (195, 7001874), (201, 3161688), (202, 3161688),
    (204, 424494), (207, 424494), (208, 2312700), (210, 1244490), (212, 282996), (215, 282996),
    (217, 2595696), (218, 1244490), (219, 23454), (220, 2454198), (221, 2454198), (222, 5474388),
    (223, 5757384), (225, 612900), (226, 4406178), (228, 455310), (235, 2281884), (237, 1668984),
    (240, 2423382), (242, 1527486), (249, 2454198), (250, 2454198), (251, 6718878), (252, 7001874),
    (254, 612900), (255, 296630409), (256, 32125986), (257, 11787431), (258, 31094686), (259, 32125986),
    (261, 422074785), (262, 39711170), (263, 40732670), (264, 19600210), (265, 35210375), (267, 718862001),
    (268, 68967658), (269, 77890690), (270, 26013875), (271, 704006016), (272, 82974655), (273, 78315184),
    (274, 25589381), (275, 31994447), (276, 29846699), (278, 710089887), (279, 74331334), (280, 74482360),
    (281, 29422205), (282, 463035498), (283, 50331978), (284, 50483004), (285, 17776272), (286, 8119229),
    (287, 643217151), (288, 74331334), (289, 85182922), (290, 16581257), (291, 679711065), (292, 73906840),
    (293, 78810040), (294, 25707425), (295, 674284911), (296, 79234534), (297, 79234534), (298, 25282931),
    (300, 32300897), (301, 1453092), (304, 242182), (309, 199996734), (312, 33332789), (315, 264360846),
    (316, 44060141), (326, 201160182), (327, 33526697), (333, 12394237), (335, 11787431), (358, 4810497),
    (359, 4810497), (360, 282996), (373, 182312), (375, 7936917), (379, 766125), (381, 8772006),
    (383, 282996), (390, 100684), (391, 8701674), (393, 4861488), (396, 612900), (399, 895896),
    (405, 4903200), (413, 1654290), (414, 1654290), (415, 14373168), (416, 10480536), (417, 10881576),
    (418, 8159106), (420, 730944), (421, 589446), (422, 157590), (424, 282996), (426, 3074430),
    (427, 2791434), (429, 440052), (430, 4422270), (431, 282996), (433, 4422270), (434, 282996),
    (437, 4422270), (439, 282996), (441, 1630836), (442, 1929390), (443, 7998054), (445, 1504896),
    (447, 7715058), (448, 1787892), (451, 7998054), (454, 141498), (455, 3418728), (456, 282996),
    (458, 282996), (459, 3858780), (461, 1646394), (463, 3575784), (464, 1929390), (466, 282996),
    (467, 3858780), (470, 141498), (471, 1929390), (485, 157590), (488, 1244490), (489, 1975434),
    (491, 1244490), (493, 1833936), (497, 455310), (502, 118044), (510, 4406178), (511, 4406178),
    (513, 1857390), (514, 1857390), (516, 2140386), (518, 2140386), (520, 40732670), (521, 20366335),
    (523, 1532250), (525, 20621710), (526, 255375), (527, 510750), (530, 102847474), (531, 59742665),
    (532, 16637856), (533, 25862940), (535, 59893691), (536, 16788882), (537, 16939908), (540, 158875462),
    (541, 106149659), (542, 53423856), (543, 26287434), (544, 101490188), (545, 48764385), (546, 44104914),
    (547, 12309021), (549, 119943118), (550, 74882963), (551, 29822808), (552, 14184858), (553, 75033989),
    (554, 29973834), (555, 30124860), (556, 14637936), (557, 94670280), (558, 62064232), (559, 29458184),
    (560, 14930460), (561, 62114574), (562, 29508526), (563, 29558868), (564, 14779434), (565, 156668974),
    (566, 96768983), (567, 36868992), (568, 19655280), (569, 98918897), (570, 39018906), (571, 41168820),
    (573, 141382810), (574, 88280195), (575, 35177580), (576, 7782390), (577, 93183395), (578, 40080780),
    (579, 44983980), (580, 22491990), (582, 136571878), (583, 82620275), (584, 28668672), (586, 82620275),
    (587, 28668672), (588, 28668672), (594, 36973211), (596, 15777881), (597, 7658652), (598, 15957090),
    (599, 19518550), (600, 19559364), (601, 46313405), (604, 48441065)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node63_checked : check (⟨[(280, -1)], -1⟩ :: ⟨[(224, 1)], 27⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(255, -1)], -1⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node63 = true :=
  by decide +kernel

private def node59 : Refutation 313 :=
  .split 280 0 node60 node63

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node59_checked : check (⟨[(224, 1)], 27⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(255, -1)], -1⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node59 = true :=
  Bool.and_eq_true_iff.mpr ⟨node60_checked, node63_checked⟩

private def node64 : Refutation 313 :=
  (.combination [
    (0, 11664128), (1, 11558784), (2, 10711296), (3, 63252192), (5, 6798336), (6, 8573568),
    (9, 8915904), (10, 4687296), (11, 704768), (13, 176192), (16, 176192), (18, 352384),
    (19, 1057152), (20, 1761920), (26, 176192), (27, 880960), (33, 352384), (34, 1057152),
    (38, 528576), (40, 176192), (46, 176192), (47, 880960), (52, 704768), (56, 528576),
    (58, 176192), (62, 1409536), (65, 704768), (71, 704768), (76, 880960), (79, 176192),
    (83, 704768), (91, 1409536), (93, 704768), (97, 880960), (99, 176192), (106, 1057152),
    (109, 176192), (112, 880960), (116, 704768), (121, 352384), (123, 10851552), (126, 349056),
    (127, 857664), (129, 995616), (132, 349056), (134, 349056), (136, 1344672), (137, 995616),
    (140, 2202336), (142, 2340288), (144, 275904), (146, 995616), (152, 137952), (153, 137952),
    (154, 137952), (162, 21600), (165, 1206720), (166, 857664), (168, 2064384), (169, 2202336),
    (173, 719712), (175, 1344672), (176, 1366272), (177, 1344672), (178, 137952), (180, 487008),
    (185, 21600), (187, 370656), (189, 254304), (191, 1206720), (192, 857664), (193, 2435040),
    (194, 2689344), (200, 1344672), (201, 1344672), (202, 1344672), (203, 137952), (206, 487008),
    (207, 719712), (214, 349056), (216, 995616), (217, 21600), (219, 1206720), (220, 857664),
    (221, 2413440), (222, 2689344), (225, 1344672), (228, 1693728), (230, 21600), (234, 137952),
    (236, 487008), (237, 2413440), (239, 21600), (241, 370656), (244, 2667744), (248, 1206720),
    (249, 857664), (250, 2435040), (251, 2689344), (254, 31964544), (255, 5744448), (257, 7330176),
    (258, 7858752), (260, 69815520), (261, 10501632), (262, 7231392), (263, 2178048), (264, 7330176),
    (266, 83169312), (267, 11030208), (268, 11265408), (269, 1228320), (270, 80162496), (271, 13673088),
    (272, 10916352), (273, 1323072), (274, 2572992), (275, 6801600), (277, 82478361), (278, 12412110),
    (279, 11265408), (280, 1228320), (281, 81138183), (282, 11808114), (283, 10873152), (284, 1366272),
    (285, 2572992), (286, 98570784), (287, 11558784), (288, 14907168), (290, 81583584), (291, 14201664),
    (292, 11265408), (293, 1228320), (294, 80162496), (295, 13673088), (296, 10916352), (297, 1323072),
    (299, 2572992), (320, 6459264), (322, 1076544), (325, 6155136), (326, 1025856), (339, 1057152),
    (348, 1057152), (350, 2114304), (352, 394944), (357, 1946400), (358, 1946400), (359, 284442),
    (360, 284442), (361, 259302), (362, 259302), (365, 1761920), (367, 1409536), (370, 1873248),
    (371, 1759296), (372, 1913133), (373, 1466739), (374, 1278528), (375, 721344), (376, 287520),
    (380, 1585728), (386, 894777), (389, 889287), (390, 4158720), (399, 2114304), (414, 2757600),
    (415, 2925504), (416, 3454080), (417, 4640832), (418, 4090656), (419, 349056), (420, 349056),
    (421, 1068768), (422, 349056), (423, 704768), (424, 1409536), (425, 1761920), (426, 1409536),
    (428, 176192), (429, 704768), (430, 1761920), (432, 1761920), (435, 1409536), (436, 1761920),
    (438, 1761920), (439, 1409536), (440, 1761920), (441, 1761920), (443, 1761920), (444, 176192),
    (446, 2114304), (447, 176192), (448, 1409536), (450, 2114304), (451, 1585728), (452, 1233344),
    (453, 1585728), (454, 1938112), (457, 1761920), (458, 2114304), (462, 352384), (463, 352384),
    (465, 352384), (466, 704768), (469, 176192), (470, 352384), (474, 137952), (484, 1344672),
    (488, 487008), (490, 21600), (492, 370656), (497, 1344672), (501, 487008), (505, 349056),
    (509, 1693728), (510, 2413440), (515, 21600), (517, 21600), (519, 15857280), (520, 10803936),
    (521, 5750592), (522, 2875296), (524, 7928640), (525, 2875296), (529, 28177344), (530, 19725984),
    (531, 11274624), (532, 8808768), (534, 18375456), (535, 9924096), (536, 8573568), (539, 35726976),
    (540, 26133696), (541, 16540416), (542, 8270208), (543, 23376960), (544, 13783680), (545, 11026944),
    (548, 32323050), (549, 23180739), (550, 14038428), (551, 8808768), (552, 21139260), (553, 11996949),
    (554, 9955470), (556, 29959254), (557, 21341661), (558, 12724068), (559, 8140608), (560, 19517412),
    (561, 10899819), (562, 9075570), (564, 34676352), (565, 23927904), (566, 13179456), (567, 14907168),
    (568, 23117568), (569, 12369120), (570, 11558784), (572, 37691712), (573, 27654624), (574, 17617536),
    (575, 8808768), (576, 24718368), (577, 14681280), (578, 11745024), (581, 35726976), (582, 26133696),
    (583, 16540416), (584, 8270208), (585, 23376960), (586, 13783680), (587, 11026944), (592, 2667744),
    (593, 10571520), (595, 10571520), (596, 6236608), (597, 1073088), (598, 3935232), (599, 3014400),
    (600, 7576992), (603, 8083968), (607, 4565760)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node64_checked : check (⟨[(224, -1)], -28⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(255, -1)], -1⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node64 = true :=
  by decide +kernel

private def node58 : Refutation 313 :=
  .split 224 27 node59 node64

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node58_checked : check (⟨[(285, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(255, -1)], -1⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node58 = true :=
  Bool.and_eq_true_iff.mpr ⟨node59_checked, node64_checked⟩

private def node65 : Refutation 313 :=
  (.combination [
    (0, 63397977), (2, 70636802), (4, 5737800), (5, 1135248), (8, 4699824), (9, 2629896),
    (10, 38492), (12, 103562), (17, 87196), (18, 364234), (19, 402726), (25, 222180),
    (26, 260672), (29, 358080), (30, 96492), (32, 325742), (33, 364234), (36, 358080),
    (38, 183688), (39, 222180), (42, 358080), (43, 358080), (45, 325742), (46, 364234),
    (48, 358080), (51, 174392), (53, 135900), (55, 70830), (57, 325742), (61, 212884),
    (64, 174392), (69, 238546), (70, 277038), (72, 96492), (73, 358080), (77, 38492),
    (79, 261588), (80, 62844), (81, 198744), (82, 158026), (85, 119534), (90, 300080),
    (92, 261588), (96, 158026), (97, 238546), (103, 48704), (105, 261588), (106, 9492),
    (108, 119534), (111, 158026), (115, 96688), (118, 58196), (120, 164900), (121, 164900),
    (122, 5411532), (123, 1202028), (126, 1729258), (128, 420924), (138, 361222), (139, 1368036),
    (141, 471460), (150, 1729258), (154, 420924), (157, 50536), (158, 887410), (161, 1202028),
    (162, 887410), (164, 420924), (165, 420924), (167, 2200718), (168, 841848), (174, 1729258),
    (175, 2043876), (176, 1729258), (180, 1729258), (184, 1308334), (186, 1622952), (190, 420924),
    (191, 420924), (192, 3773134), (193, 841848), (199, 1729258), (200, 1729258), (201, 1729258),
    (206, 1729258), (210, 1308334), (213, 1308334), (218, 420924), (219, 420924), (220, 3458516),
    (221, 841848), (224, 1729258), (227, 1729258), (236, 3458516), (238, 1622952), (240, 1308334),
    (243, 527230), (247, 420924), (248, 420924), (249, 3458516), (250, 841848), (253, 21990862),
    (254, 3607122), (256, 3411912), (257, 3722598), (259, 43561980), (260, 4148760), (261, 4148760),
    (262, 2074380), (263, 3722598), (265, 51620232), (266, 5223000), (267, 5411532), (268, 2043876),
    (269, 60504138), (270, 9089298), (271, 10280388), (272, 106306), (273, 2464800), (274, 3461010),
    (276, 51512940), (277, 4762668), (278, 5411532), (279, 2043876), (280, 62093130), (281, 5173902),
    (282, 9336534), (283, 735542), (284, 2464800), (285, 62114493), (286, 9117963), (287, 10599306),
    (289, 51052608), (290, 5600064), (291, 5411532), (292, 2043876), (293, 54620818), (294, 6181364),
    (295, 10280388), (296, 106306), (297, 780840), (298, 1683960), (312, 3139056), (314, 523176),
    (324, 6626256), (325, 1104376), (327, 390420), (338, 230952), (356, 1392328), (357, 1750408),
    (362, 1314687), (363, 1672767), (364, 251376), (366, 76984), (369, 579584), (372, 461904),
    (373, 831636), (379, 314896), (381, 314618), (385, 432576), (388, 2251912), (396, 2049512),
    (397, 314618), (403, 891986), (413, 675836), (416, 791312), (417, 529724), (419, 370388),
    (422, 53156), (423, 76984), (424, 284108), (425, 76984), (428, 76984), (429, 642188),
    (431, 435064), (434, 435064), (435, 435064), (437, 642188), (438, 76984), (439, 435064),
    (440, 241884), (441, 251376), (442, 380600), (445, 347868), (447, 435064), (449, 609456),
    (450, 284108), (451, 338572), (452, 241884), (453, 609456), (456, 435064), (457, 609456),
    (458, 390812), (460, 87196), (462, 164900), (463, 358080), (465, 532472), (466, 42224),
    (469, 9492), (490, 887410), (491, 1257798), (502, 887410), (504, 1257798), (508, 1729258),
    (509, 1729258), (514, 314618), (516, 314618), (518, 4148760), (519, 2074380), (523, 2074380),
    (528, 7493496), (529, 4440736), (530, 1387976), (531, 1323780), (533, 4314372), (534, 1261612),
    (535, 1135248), (538, 39539862), (539, 29365780), (540, 19191698), (541, 9123922), (542, 30556870),
    (543, 20382788), (544, 21573878), (545, 12697192), (547, 6787416), (548, 3852336), (549, 917256),
    (550, 1323780), (551, 4068624), (552, 1133544), (553, 1349832), (554, 674916), (555, 16282356),
    (556, 9933276), (557, 3584196), (558, 4726394), (559, 11843996), (560, 5494916), (561, 7405636),
    (562, 3702818), (563, 42397224), (564, 31797918), (565, 21198612), (566, 10599306), (567, 33279261),
    (568, 22679955), (569, 24161298), (570, 15043335), (571, 9382872), (572, 6015216), (573, 2647560),
    (574, 1323780), (575, 5826684), (576, 2459028), (577, 2270496), (578, 758184), (580, 18118868),
    (581, 9994298), (582, 1869728), (584, 12043810), (585, 3919240), (586, 5968752), (592, 2873676),
    (594, 3135264), (595, 1170928), (596, 2165632), (597, 1999620), (598, 5928554), (599, 7191326),
    (602, 7138296)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node65_checked : check (⟨[(285, -1)], -1⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(255, -1)], -1⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node65 = true :=
  by decide +kernel

private def node57 : Refutation 313 :=
  .split 285 0 node58 node65

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node57_checked : check (⟨[(235, 1)], 0⟩ :: ⟨[(255, -1)], -1⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node57 = true :=
  Bool.and_eq_true_iff.mpr ⟨node58_checked, node65_checked⟩

private def node66 : Refutation 313 :=
  (.combination [
    (0, 19418554201), (1, 6701108425), (4, 164552136), (7, 2189713500), (8, 1364330310), (9, 88575098),
    (14, 41936940), (16, 51339376), (17, 181851414), (18, 270426512), (24, 93276316), (25, 181851414),
    (28, 23115114), (31, 93276316), (32, 181851414), (35, 59760), (36, 19853518), (38, 93276316),
    (44, 51339376), (45, 139914474), (47, 23115114), (50, 60350836), (51, 28224262), (53, 1439622),
    (54, 37295482), (56, 51339376), (58, 24494976), (60, 150365556), (63, 61790458), (68, 41936940),
    (69, 130512038), (72, 59760), (74, 46638158), (76, 41936940), (78, 24554736), (81, 46697918),
    (83, 41877180), (85, 24494976), (89, 159767992), (91, 71192894), (95, 88575098), (101, 59760),
    (104, 88575098), (110, 88634858), (114, 88575098), (118, 59760), (121, 2446913832), (122, 1167766770),
    (125, 81178782), (127, 81417822), (129, 5092194), (134, 7522434), (135, 7522434), (138, 88701216),
    (140, 88940256), (142, 478080), (144, 2430240), (145, 73656348), (150, 478080), (151, 10662468),
    (152, 478080), (153, 73895388), (160, 12614628), (163, 7283394), (164, 7283394), (166, 88462176),
    (167, 88701216), (171, 12136548), (173, 160405404), (174, 162835644), (176, 69042234), (178, 79226622),
    (183, 68803194), (185, 81417822), (187, 478080), (189, 12375588), (190, 12375588), (191, 174972192),
    (192, 173020032), (193, 10184388), (196, 5092194), (198, 155313210), (199, 155313210), (200, 5092194),
    (201, 74134428), (204, 74134428), (205, 1952160), (209, 73895388), (212, 73895388), (214, 2430240),
    (217, 7283394), (218, 7283394), (219, 162357564), (220, 162835644), (227, 150221016), (228, 150221016),
    (232, 79226622), (234, 69042234), (235, 1952160), (237, 81417822), (239, 68803194), (246, 12375588),
    (247, 12375588), (248, 162357564), (249, 162835644), (250, 10184388), (252, 11011730604), (253, 1644159258),
    (255, 1909884552), (256, 1909884552), (258, 25357080950), (259, 2433550640), (260, 2425063650), (261, 1199801340),
    (262, 1784073732), (264, 26385798624), (265, 2370766008), (266, 2684593698), (267, 1103106936), (268, 26147646842),
    (269, 2843284772), (270, 2691167298), (271, 1098485496), (272, 1204893534), (273, 1727659116), (274, 28207308),
    (275, 26329384008), (276, 2329627974), (277, 2669317116), (278, 1108199130), (279, 26326336248), (280, 2329807254),
    (281, 2668599996), (282, 1108438170), (283, 1199801340), (284, 27303522624), (285, 2455438794), (286, 2747355864),
    (287, 1169718930), (288, 25660658106), (289, 2721164088), (290, 2691346578), (291, 1098605016), (292, 25659881226),
    (293, 2721343368), (294, 2691167298), (295, 1098485496), (297, 1204893534), (316, 5483990196), (317, 913998366),
    (321, 6265912608), (324, 1044318768), (346, 251621640), (348, 279828948), (349, 197624223), (351, 222178959),
    (355, 209871711), (356, 209931471), (363, 177150196), (365, 177209956), (368, 160574766), (370, 155781372),
    (371, 155482572), (377, 10184388), (378, 231551622), (380, 12614628), (384, 226459428), (387, 225861828),
    (388, 194611380), (391, 2250960), (393, 12435348), (396, 12614628), (397, 159436776), (412, 453825186),
    (413, 564715350), (414, 564715350), (415, 578941158), (416, 566010432), (417, 73656348), (418, 73895388),
    (419, 12136548), (420, 5092194), (421, 177150196), (422, 177150196), (423, 201704932), (424, 201704932),
    (427, 9402436), (428, 200265310), (430, 284139190), (431, 23115114), (433, 177209956), (434, 261083836),
    (436, 201704932), (437, 178589818), (438, 285578812), (439, 201704932), (441, 177150196), (444, 279828948),
    (446, 177209956), (448, 279888708), (449, 201645172), (450, 201704932), (451, 201704932), (452, 304383684),
    (455, 261024076), (456, 279828948), (459, 83873880), (460, 79563638), (463, 83814120), (464, 102678752),
    (467, 59319144), (468, 78124016), (482, 2430240), (486, 63950040), (490, 63711000), (495, 7522434),
    (499, 74134428), (503, 73895388), (508, 12136548), (510, 10184388), (513, 12614628), (515, 2430240),
    (517, 2501446560), (518, 1276184250), (519, 50921940), (520, 25460970), (522, 1267697260), (523, 42434950),
    (524, 33947960), (527, 2699870280), (528, 1349935140), (530, 447826662), (532, 1432211208), (533, 82276068),
    (534, 164552136), (537, 4135912332), (538, 2543230530), (539, 950548728), (540, 456352422), (541, 2391113056),
    (542, 798431254), (543, 646313780), (546, 2669317116), (547, 1334658558), (549, 452918856), (550, 1447888272),
    (551, 113229714), (552, 226459428), (553, 113229714), (554, 2668599996), (555, 1334299998), (557, 451723656),
    (558, 1447230912), (559, 112930914), (560, 225861828), (561, 112930914), (562, 2803441596), (563, 1420416042),
    (564, 37390488), (565, 407918004), (566, 1517721732), (567, 134696178), (568, 232001868), (569, 116000934),
    (570, 3769072200), (571, 2176330638), (572, 583589076), (573, 89452530), (574, 2146513128), (575, 553771566),
    (576, 523954056), (578, 7496532), (579, 3770088120), (580, 2177406318), (581, 584724516), (582, 90528210),
    (583, 2147230248), (584, 554548446), (585, 524372376), (587, 7257492), (588, 408596083), (590, 87930307),
    (591, 1435916634), (593, 1469216136), (594, 45711486), (595, 780187272), (596, 769616952), (597, 771330072),
    (598, 986081148), (601, 978558714)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node66_checked : check (⟨[(235, -1)], -1⟩ :: ⟨[(255, -1)], -1⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node66 = true :=
  by decide +kernel

private def node56 : Refutation 313 :=
  .split 235 0 node57 node66

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node56_checked : check (⟨[(255, -1)], -1⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node56 = true :=
  Bool.and_eq_true_iff.mpr ⟨node57_checked, node66_checked⟩

private def node6 : Refutation 313 :=
  .split 255 0 node7 node56

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node6_checked : check (⟨[(224, 1)], 28⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node6 = true :=
  Bool.and_eq_true_iff.mpr ⟨node7_checked, node56_checked⟩

private def node67 : Refutation 313 :=
  (.combination [
    (0, 1487), (1, 840), (2, 1152), (5, 912), (6, 348), (7, 124),
    (9, 12), (11, 12), (15, 136), (16, 260), (23, 124), (30, 124),
    (35, 136), (37, 12), (39, 252), (40, 252), (42, 12), (43, 136),
    (48, 104), (52, 104), (58, 240), (61, 116), (66, 12), (67, 136),
    (72, 104), (79, 104), (87, 240), (89, 116), (93, 92), (94, 12),
    (102, 104), (108, 104), (112, 116), (114, 8), (119, 567), (120, 252),
    (123, 216), (125, 216), (136, 216), (138, 216), (143, 216), (151, 216),
    (164, 216), (165, 216), (171, 432), (172, 432), (174, 216), (176, 216),
    (181, 216), (183, 216), (189, 432), (190, 432), (196, 432), (197, 432),
    (199, 216), (202, 216), (207, 216), (210, 216), (217, 432), (218, 432),
    (225, 432), (226, 432), (230, 216), (232, 216), (235, 216), (237, 216),
    (246, 432), (247, 432), (250, 2889), (251, 504), (253, 720), (254, 720),
    (256, 9168), (257, 1320), (258, 1116), (259, 252), (260, 756), (262, 8151),
    (263, 1284), (264, 1215), (265, 36), (266, 8097), (267, 1392), (268, 1215),
    (269, 36), (270, 252), (271, 756), (273, 8097), (274, 1392), (275, 1215),
    (276, 36), (277, 8097), (278, 1392), (279, 1215), (280, 36), (281, 252),
    (282, 11067), (283, 1248), (284, 1431), (285, 252), (286, 7995), (287, 1596),
    (288, 1215), (289, 36), (290, 7995), (291, 1596), (292, 1215), (293, 36),
    (294, 77), (295, 175), (316, 840), (318, 140), (335, 192), (340, 192),
    (344, 120), (346, 120), (347, 272), (350, 20), (353, 56), (354, 36),
    (355, 56), (356, 36), (357, 56), (358, 36), (359, 20), (361, 228),
    (363, 228), (365, 138), (366, 156), (367, 21), (368, 138), (369, 138),
    (370, 39), (376, 156), (379, 102), (382, 102), (385, 102), (386, 132),
    (395, 120), (401, 549), (410, 252), (411, 36), (412, 36), (413, 504),
    (414, 504), (415, 216), (416, 216), (419, 80), (420, 80), (425, 128),
    (426, 252), (428, 228), (431, 252), (432, 228), (434, 252), (435, 252),
    (436, 228), (437, 248), (438, 128), (439, 252), (442, 228), (444, 252),
    (446, 228), (447, 252), (448, 252), (449, 248), (450, 228), (453, 228),
    (454, 228), (455, 24), (456, 20), (459, 20), (460, 24), (463, 24),
    (464, 24), (484, 216), (488, 216), (497, 216), (501, 216), (515, 2952),
    (516, 2088), (517, 1224), (518, 612), (520, 1884), (521, 1020), (522, 816),
    (525, 3708), (526, 2685), (527, 1662), (528, 1143), (530, 2460), (531, 1437),
    (532, 1212), (535, 4032), (536, 2955), (537, 1878), (538, 1143), (539, 2676),
    (540, 1599), (541, 1320), (544, 4032), (545, 2955), (546, 1878), (547, 1143),
    (548, 2676), (549, 1599), (550, 1320), (552, 4032), (553, 2955), (554, 1878),
    (555, 1143), (556, 2676), (557, 1599), (558, 1320), (560, 3420), (561, 2373),
    (562, 1326), (563, 927), (564, 2424), (565, 1377), (566, 1428), (567, 684),
    (568, 4644), (569, 3465), (570, 2286), (571, 1143), (572, 3084), (573, 1905),
    (574, 1524), (577, 4644), (578, 3465), (579, 2286), (580, 1143), (581, 3084),
    (582, 1905), (583, 1524), (589, 1380), (591, 1380), (592, 833), (593, 63),
    (594, 495), (595, 495), (596, 675), (599, 675)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node67_checked : check (⟨[(224, -1)], -29⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node67 = true :=
  by decide +kernel

private def node5 : Refutation 313 :=
  .split 224 28 node6 node67

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node5_checked : check (⟨[(305, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node5 = true :=
  Bool.and_eq_true_iff.mpr ⟨node6_checked, node67_checked⟩

private def node68 : Refutation 313 :=
  (.combination [
    (0, 739702266), (1, 4897152), (4, 196913972), (5, 120027907), (6, 5658084), (10, 1133910),
    (11, 2817036), (13, 2408940), (14, 10369674), (15, 16027758), (21, 4711590), (22, 10369674),
    (24, 2539272), (25, 760644), (26, 760644), (28, 3577680), (29, 9235764), (30, 2539272),
    (31, 760644), (32, 760644), (33, 3464802), (35, 1038408), (41, 1894554), (42, 7552638),
    (44, 760644), (45, 760644), (47, 4524174), (48, 1133910), (51, 5658084), (57, 11115990),
    (60, 5457906), (65, 2302650), (66, 7960734), (68, 760644), (69, 760644), (71, 4116078),
    (73, 1542006), (75, 623754), (78, 5249988), (80, 408096), (82, 623754), (86, 11531826),
    (88, 5873742), (92, 6933114), (94, 514386), (99, 514386), (101, 6933114), (105, 619524),
    (107, 8067024), (108, 760644), (111, 5799204), (114, 141120), (115, 2267820), (118, 220280798),
    (119, 101075635), (122, 7827354), (124, 859518), (131, 7827354), (132, 7827354), (135, 15654708),
    (137, 8686872), (139, 7827354), (141, 7827354), (154, 6967836), (157, 6967836), (158, 6967836),
    (160, 859518), (161, 859518), (163, 8686872), (164, 1719036), (170, 7827354), (171, 7827354),
    (172, 6108318), (176, 7827354), (180, 6967836), (182, 6967836), (186, 859518), (187, 859518),
    (188, 15654708), (189, 1719036), (195, 7827354), (196, 7827354), (197, 6108318), (202, 7827354),
    (206, 6967836), (209, 6967836), (214, 859518), (215, 859518), (216, 15654708), (217, 1719036),
    (220, 6108318), (223, 6108318), (224, 1719036), (225, 1719036), (232, 13935672), (234, 6967836),
    (236, 6967836), (243, 859518), (244, 859518), (245, 15654708), (246, 1719036), (249, 972756171),
    (250, 165804950), (252, 119494656), (253, 109289466), (255, 1583274987), (256, 147488454), (257, 154417698),
    (258, 72011916), (259, 96447563), (261, 1288076289), (262, 118009978), (263, 127804282), (264, 56556413),
    (265, 2336843433), (266, 213888224), (267, 241184306), (268, 95826835), (269, 25773658), (270, 97814196),
    (272, 2257855419), (273, 209262206), (274, 220280798), (275, 102794671), (276, 562693155), (277, 43580644),
    (278, 72101014), (279, 11285189), (280, 19112543), (281, 2358940935), (282, 217713314), (283, 242043824),
    (284, 96686353), (285, 2261243595), (286, 234687566), (287, 220280798), (288, 99228565), (289, 2306452341),
    (290, 238089296), (291, 241184306), (292, 95826835), (293, 103654189), (316, 684288330), (317, 114048055),
    (328, 31642273), (329, 38445733), (331, 46238258), (333, 46095913), (343, 2306231), (346, 1154874),
    (359, 760644), (360, 12076812), (361, 3566106), (362, 14344632), (364, 7524972), (365, 14810526),
    (366, 13832026), (367, 7933068), (368, 16034814), (369, 5538527), (373, 5196933), (375, 7345728),
    (378, 18197388), (381, 7345728), (384, 19013580), (385, 20277108), (394, 16711002), (409, 41247253),
    (410, 32687550), (411, 29285820), (412, 25955478), (413, 27179766), (418, 11316168), (419, 13583988),
    (420, 12700566), (421, 14968386), (422, 823932), (424, 14644009), (425, 12076812), (426, 200178),
    (427, 17710884), (429, 200178), (430, 14344632), (431, 17710884), (433, 11115990), (434, 13383810),
    (435, 14971434), (436, 13383810), (437, 16134048), (438, 12076812), (441, 16894692), (443, 14344632),
    (445, 16894692), (446, 11939922), (447, 14207742), (448, 14207742), (449, 14979174), (452, 17710884),
    (453, 16894692), (455, 1507176), (456, 4873428), (457, 4057236), (460, 2605608), (461, 1789416),
    (464, 2742498), (465, 2750238), (473, 6967836), (479, 7827354), (486, 6108318), (487, 6967836),
    (492, 7827354), (498, 6108318), (500, 6967836), (504, 6108318), (505, 6108318), (514, 154417698),
    (515, 77208849), (517, 10393866), (519, 78941160), (520, 1732311), (521, 3464622), (524, 127804282),
    (525, 63902141), (527, 14691456), (529, 66350717), (530, 2448576), (531, 4897152), (534, 280591886),
    (535, 153431803), (536, 26271720), (537, 49530636), (538, 162530497), (539, 35370414), (540, 44469108),
    (541, 22234554), (543, 220280798), (544, 110140399), (546, 14691456), (547, 113813263), (548, 3672864),
    (549, 7345728), (550, 3672864), (551, 106611442), (552, 64809197), (553, 23006952), (554, 49530636),
    (555, 74315987), (556, 32513742), (557, 42020532), (558, 21010266), (559, 266394530), (560, 141314167),
    (561, 16233804), (562, 48671118), (563, 145367569), (564, 20287206), (565, 24340608), (567, 285751802),
    (568, 164699569), (569, 43647336), (570, 21823668), (571, 153858907), (572, 32806674), (573, 21966012),
    (576, 389776214), (577, 244418743), (578, 99061272), (579, 49530636), (580, 247513753), (581, 102156282),
    (582, 105251292), (583, 58815666), (588, 48727222), (590, 43313615), (591, 112925215), (592, 30993786),
    (593, 37501596), (594, 55003374), (595, 53119745), (598, 52037802)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node68_checked : check (⟨[(305, -1)], -1⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node68 = true :=
  by decide +kernel

private def node4 : Refutation 313 :=
  .split 305 0 node5 node68

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node4_checked : check (⟨[(245, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node4 = true :=
  Bool.and_eq_true_iff.mpr ⟨node5_checked, node68_checked⟩

private def node77 : Refutation 313 :=
  (.combination [
    (0, 73524928), (1, 76010280), (3, 12623994), (4, 10371144), (6, 39541914), (8, 483917354),
    (11, 31906026), (12, 19066824), (13, 1292686), (14, 58874), (18, 558032), (20, 876618),
    (21, 2727336), (22, 4020022), (28, 1493524), (29, 2786210), (33, 1869516), (35, 1434650),
    (36, 2727336), (41, 200838), (42, 1493524), (45, 1869516), (46, 1034484), (48, 876618),
    (49, 2169304), (54, 2226710), (55, 935492), (58, 536794), (60, 876618), (62, 1748790),
    (64, 3519396), (67, 2226710), (72, 558032), (73, 1850718), (75, 1869516), (78, 2545296),
    (81, 1252610), (85, 734654), (87, 558032), (89, 1034484), (91, 120726), (93, 3002950),
    (95, 1710264), (99, 1924500), (103, 1237702), (106, 694578), (108, 3103328), (114, 1413412),
    (115, 238474), (118, 1472286), (121, 179600), (123, 1631042), (125, 34838748), (126, 12469764),
    (129, 1178412), (131, 14902256), (137, 1376521), (140, 1376521), (142, 728760), (143, 1103491),
    (144, 12422244), (149, 2554933), (152, 926869), (154, 11168911), (155, 11711473), (156, 11711473),
    (162, 894960), (163, 15383817), (167, 1178412), (168, 1178412), (170, 2356824), (171, 17007537),
    (173, 1376521), (176, 898642), (177, 14068297), (178, 13525735), (179, 11711473), (180, 13723844),
    (182, 14266406), (191, 15800898), (193, 1178412), (194, 1178412), (195, 2356824), (196, 30347074),
    (198, 1376521), (201, 1376521), (202, 14068297), (203, 13525735), (204, 11711473), (205, 13723844),
    (208, 14266406), (218, 16278777), (221, 1178412), (222, 1178412), (223, 2356824), (224, 30347074),
    (227, 13087994), (230, 13087994), (232, 1814262), (236, 14266406), (238, 11909582), (246, 27990250),
    (250, 1178412), (251, 1178412), (252, 2356824), (253, 27990250), (256, 158006204), (257, 23724018),
    (259, 27425454), (260, 27248832), (262, 328686876), (263, 31303512), (264, 31303512), (265, 15651756),
    (266, 25574736), (268, 452481852), (269, 65761128), (270, 77637966), (271, 17620), (272, 345725736),
    (273, 33516408), (274, 34838748), (275, 14826588), (276, 16005000), (277, 22725082), (279, 407237856),
    (280, 39541914), (281, 77637966), (283, 303307998), (284, 30442922), (285, 31050956), (286, 12932692),
    (287, 14111104), (288, 404325338), (289, 37679526), (290, 75916992), (291, 1196032), (292, 390954876),
    (293, 45094068), (294, 77637966), (295, 17620), (296, 347657352), (297, 40024320), (298, 34838748),
    (299, 14826588), (300, 706488), (301, 15298512), (326, 61171836), (328, 10195306), (332, 353244),
    (340, 1893896), (350, 3701436), (351, 17620), (352, 3701436), (356, 9058324), (358, 10927840),
    (360, 120726), (366, 631814), (367, 3701436), (369, 2706098), (371, 5103206), (374, 5508976),
    (376, 7542396), (381, 542562), (385, 1525432), (387, 542562), (388, 19048026), (391, 405356),
    (392, 16607164), (396, 10976922), (397, 2356824), (401, 2761498), (421, 1628064), (423, 477879),
    (425, 2467624), (426, 2585372), (427, 2467624), (428, 2585372), (432, 4337140), (434, 5570952),
    (437, 2706098), (438, 3822162), (440, 4337140), (441, 4454888), (442, 5570952), (443, 4216414),
    (444, 637172), (445, 4337140), (446, 835032), (448, 6208124), (450, 2585372), (452, 4338608),
    (453, 3502108), (454, 1750340), (455, 3381382), (456, 5373092), (458, 511088), (459, 4333250),
    (460, 4970422), (461, 635704), (462, 514978), (464, 2506688), (467, 1116064), (468, 1753236),
    (471, 320054), (472, 122194), (474, 477879), (488, 11646790), (490, 12796975), (491, 1814262),
    (500, 11168911), (502, 1814262), (503, 12796975), (511, 11711473), (512, 12189352), (514, 542562),
    (521, 31303512), (522, 15651756), (526, 15651756), (531, 308818458), (532, 231198112), (533, 153577766),
    (534, 75975040), (536, 243074950), (537, 165454604), (538, 177331442), (539, 111605554), (541, 41242872),
    (542, 22756144), (543, 4269416), (544, 5185572), (545, 22553052), (546, 4066324), (547, 3863232),
    (550, 118625742), (551, 60035802), (552, 1445862), (554, 79083828), (555, 20493888), (556, 39541914),
    (558, 44175536), (559, 26462628), (560, 8749720), (561, 5185572), (562, 26665306), (563, 8952398),
    (564, 9155076), (565, 4577538), (566, 123323864), (567, 65210068), (568, 7096272), (570, 86840370),
    (571, 28726574), (572, 50356876), (573, 15069414), (574, 169166244), (575, 102522820), (576, 35879396),
    (577, 2184358), (578, 124089796), (579, 57446372), (580, 79013348), (581, 33954520), (583, 50395464),
    (584, 30383304), (585, 10371144), (586, 5185572), (587, 25197732), (588, 5185572), (595, 26459214),
    (597, 23015980), (598, 6650414), (599, 16347784), (600, 49669950), (601, 8484876), (602, 52699080),
    (605, 51760942)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node77_checked : check (⟨[(280, 1)], 0⟩ :: ⟨[(260, 1)], 0⟩ :: ⟨[(224, 1)], 27⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(245, -1)], -1⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node77 = true :=
  by decide +kernel

private def node78 : Refutation 313 :=
  (.combination [
    (0, 65018664), (1, 7057677), (3, 7277184), (6, 6367536), (8, 55215567), (11, 6163140),
    (12, 2906502), (18, 63892), (20, 681056), (21, 327040), (22, 327040), (25, 263148),
    (26, 263148), (28, 327040), (29, 327040), (31, 231456), (32, 263148), (33, 263148),
    (35, 327040), (36, 327040), (37, 231456), (38, 263148), (39, 263148), (41, 95584),
    (42, 95584), (45, 31692), (71, 617164), (74, 617164), (78, 617164), (81, 617164),
    (85, 617164), (88, 617164), (96, 617164), (97, 617164), (99, 681056), (101, 681056),
    (106, 681056), (108, 681056), (111, 681056), (114, 681056), (122, 681056), (123, 681056),
    (125, 5906736), (126, 2907846), (129, 10116), (131, 10116), (138, 10116), (139, 10116),
    (142, 20232), (144, 20232), (146, 10116), (148, 815076), (155, 1032372), (156, 1032372),
    (165, 804960), (167, 10116), (168, 10116), (170, 20232), (171, 20232), (177, 1042488),
    (178, 10116), (179, 1022256), (180, 932679), (182, 1032372), (191, 10116), (192, 804960),
    (193, 10116), (194, 10116), (195, 20232), (196, 1052604), (198, 804960), (201, 804960),
    (202, 237528), (203, 10116), (204, 217296), (205, 932679), (208, 1032372), (213, 804960),
    (216, 804960), (218, 10116), (221, 10116), (222, 10116), (223, 825192), (224, 1052604),
    (227, 942795), (230, 1022256), (236, 1032372), (238, 932679), (241, 1032372), (243, 804960),
    (250, 10116), (251, 10116), (252, 825192), (253, 952911), (256, 26463978), (257, 2593224),
    (258, 1294398), (259, 2633010), (260, 2922012), (262, 35355222), (263, 3367164), (264, 3367164),
    (265, 1683582), (266, 3169650), (268, 62112801), (269, 9622614), (270, 9003852), (271, 863334),
    (272, 66054246), (273, 6163140), (274, 6711696), (275, 2928078), (276, 2938194), (277, 1318158),
    (279, 54572898), (280, 8014632), (281, 9003852), (282, 823548), (283, 39980388), (284, 6083412),
    (285, 6390396), (286, 352548), (287, 717972), (288, 57536667), (289, 8206308), (290, 8735121),
    (292, 57805398), (293, 8206308), (294, 9003852), (295, 863334), (296, 54515934), (297, 9003852),
    (298, 9003852), (299, 863334), (301, 2938194), (306, 1227936), (308, 744792), (309, 328788),
    (310, 17960940), (313, 2993490), (316, 40178844), (317, 6696474), (326, 17629164), (328, 2938194),
    (334, 1254612), (336, 965610), (344, 39786), (356, 1153158), (358, 1153158), (376, 717972),
    (381, 99693), (385, 241572), (387, 99693), (388, 494610), (392, 863334), (393, 79461),
    (397, 99693), (400, 227412), (406, 797544), (414, 31692), (415, 31692), (416, 949428),
    (417, 939312), (418, 939312), (419, 241572), (427, 231456), (428, 231456), (430, 585472),
    (431, 390932), (434, 390932), (438, 390932), (442, 159476), (443, 681056), (444, 1625260),
    (446, 617164), (448, 1625260), (449, 617164), (452, 1625260), (455, 63892), (456, 776640),
    (459, 127784), (460, 1362112), (462, 681056), (463, 127784), (464, 1362112), (465, 681056),
    (467, 127784), (468, 1362112), (471, 63892), (472, 681056), (486, 10116), (488, 922563),
    (489, 932679), (490, 932679), (499, 815076), (500, 117603), (501, 932679), (503, 932679),
    (504, 804960), (507, 804960), (510, 127719), (511, 137835), (512, 942795), (514, 1032372),
    (517, 1032372), (519, 227412), (520, 1032372), (521, 3367164), (522, 1683582), (526, 1683582),
    (531, 30536325), (532, 22395807), (533, 14255289), (534, 6978105), (536, 21777045), (537, 13636527),
    (538, 13017765), (539, 5121819), (541, 7084092), (542, 3542046), (544, 110748), (545, 3849030),
    (546, 306984), (547, 613968), (548, 306984), (550, 20749704), (551, 13064010), (552, 5378316),
    (554, 13558620), (555, 5872926), (556, 6367536), (558, 22218360), (559, 16180512), (560, 10142664),
    (561, 4457364), (562, 16487496), (563, 10449648), (564, 10756632), (565, 5378316), (566, 32825232),
    (567, 24953445), (568, 17081658), (569, 11799873), (570, 24618924), (571, 16747137), (572, 16412616),
    (573, 8206308), (574, 27645228), (575, 19504710), (576, 11364192), (577, 4087008), (578, 20302254),
    (579, 12161736), (580, 12959280), (581, 6479640), (583, 23558220), (584, 15417702), (585, 7277184),
    (587, 15417702), (588, 7277184), (589, 7277184), (595, 3224946), (597, 2239052), (598, 1648864),
    (599, 694368), (600, 2829246), (601, 1858464), (602, 4811946), (605, 7468398)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node78_checked : check (⟨[(280, -1)], -1⟩ :: ⟨[(260, 1)], 0⟩ :: ⟨[(224, 1)], 27⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(245, -1)], -1⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node78 = true :=
  by decide +kernel

private def node76 : Refutation 313 :=
  .split 280 0 node77 node78

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node76_checked : check (⟨[(260, 1)], 0⟩ :: ⟨[(224, 1)], 27⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(245, -1)], -1⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node76 = true :=
  Bool.and_eq_true_iff.mpr ⟨node77_checked, node78_checked⟩

private def node79 : Refutation 313 :=
  (.combination [
    (0, 12), (7, 6), (10, 2), (11, 1), (124, 2), (125, 1),
    (255, 9), (257, 1), (258, 1), (261, 21), (262, 2), (263, 2),
    (264, 1), (266, 1), (267, 21), (268, 2), (269, 2), (270, 1),
    (271, 21), (272, 2), (273, 2), (274, 1), (275, 1), (276, 1),
    (278, 21), (279, 2), (280, 2), (281, 1), (287, 21), (288, 2),
    (289, 2), (290, 1), (291, 21), (292, 2), (293, 2), (294, 1),
    (295, 21), (296, 2), (297, 2), (298, 1), (300, 1), (301, 6),
    (304, 1), (313, 6), (316, 1), (325, 6), (327, 1), (335, 1),
    (520, 2), (521, 1), (525, 1), (530, 2), (531, 1), (535, 1),
    (540, 2), (541, 1), (544, 1), (549, 2), (550, 1), (553, 1),
    (565, 2), (566, 1), (569, 1), (573, 2), (574, 1), (577, 1),
    (582, 2), (583, 1), (586, 1), (594, 1), (599, 1), (604, 1)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node79_checked : check (⟨[(260, -1)], -1⟩ :: ⟨[(224, 1)], 27⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(245, -1)], -1⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node79 = true :=
  by decide +kernel

private def node75 : Refutation 313 :=
  .split 260 0 node76 node79

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node75_checked : check (⟨[(224, 1)], 27⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(245, -1)], -1⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node75 = true :=
  Bool.and_eq_true_iff.mpr ⟨node76_checked, node79_checked⟩

private def node80 : Refutation 313 :=
  (.combination [
    (0, 40481244), (1, 55915308), (2, 34788888), (3, 45804928), (4, 35337204), (6, 270535338),
    (7, 11451232), (9, 29146716), (10, 14202756), (11, 2063496), (15, 1031748), (18, 1031748),
    (19, 3522408), (20, 5585904), (26, 1458912), (27, 3522408), (31, 427164), (33, 427164),
    (34, 2490660), (38, 1636332), (40, 427164), (43, 427164), (46, 1458912), (47, 3522408),
    (52, 1031748), (53, 1458912), (56, 2063496), (58, 427164), (62, 4126992), (65, 2063496),
    (70, 427164), (71, 2490660), (73, 427164), (76, 2063496), (83, 3095244), (86, 604584),
    (91, 3984604), (93, 1921108), (97, 2063496), (98, 427164), (106, 2063496), (109, 604584),
    (112, 3095244), (116, 2668080), (119, 604584), (120, 427164), (123, 29694789), (125, 808140),
    (126, 88959), (127, 3433449), (129, 8350473), (132, 88959), (134, 88959), (136, 3705099),
    (137, 3616140), (140, 7138548), (142, 12055572), (144, 3616140), (146, 3616140), (152, 5267949),
    (153, 5267949), (154, 5267949), (159, 350925), (161, 4734333), (163, 350925), (165, 3171483),
    (166, 3082524), (168, 6604932), (169, 11521956), (175, 8790357), (176, 8439432), (177, 1745541),
    (178, 5267949), (180, 5356908), (187, 88959), (188, 350925), (189, 8350473), (191, 3171483),
    (192, 3082524), (193, 6693891), (194, 16878864), (200, 8790357), (201, 8790357), (202, 1745541),
    (203, 5267949), (206, 5356908), (211, 350925), (214, 439884), (216, 7999548), (219, 3171483),
    (220, 3082524), (221, 7044816), (222, 16878864), (225, 1745541), (228, 1834500), (229, 7044816),
    (230, 6604932), (234, 5267949), (236, 5356908), (239, 350925), (244, 9834048), (248, 3171483),
    (249, 3082524), (250, 6604932), (251, 16878864), (254, 97821156), (255, 18579492), (257, 24769980),
    (258, 21674736), (260, 223033000), (261, 34055712), (262, 22604480), (263, 8439432), (264, 24769980),
    (266, 286322886), (267, 58829706), (268, 45498636), (270, 237113472), (271, 36315036), (272, 30045714),
    (273, 5618874), (274, 8439432), (275, 21674736), (277, 300821850), (278, 35337204), (279, 45498636),
    (281, 245748042), (282, 39832056), (283, 32332554), (284, 4917024), (285, 8439432), (286, 343267212),
    (287, 35337204), (288, 48581160), (289, 3522408), (290, 283153248), (291, 41527692), (292, 45498636),
    (294, 228537684), (295, 44622936), (296, 30747564), (297, 4917024), (299, 8439432), (344, 6190488),
    (350, 6190488), (354, 8862582), (356, 9289746), (357, 325944), (358, 753108), (361, 466536),
    (362, 893700), (364, 427164), (365, 4126992), (367, 4554156), (369, 8359158), (371, 3381750),
    (372, 5684580), (373, 2393262), (374, 3663066), (376, 3301476), (386, 12663822), (390, 11107512),
    (394, 4710792), (398, 439884), (399, 3949572), (405, 2424140), (409, 1584990), (414, 3804879),
    (415, 6917616), (416, 3822372), (417, 13611507), (418, 10867188), (419, 88959), (420, 88959),
    (421, 88959), (422, 88959), (423, 4126992), (425, 4126992), (426, 6190488), (428, 746972),
    (429, 4126992), (430, 4554156), (432, 4554156), (435, 6617652), (436, 4554156), (438, 4554156),
    (439, 6617652), (440, 4554156), (441, 4554156), (443, 4554156), (444, 1174136), (446, 6617652),
    (447, 1174136), (448, 6617652), (450, 6617652), (451, 3380020), (452, 5016352), (453, 3380020),
    (454, 5443516), (457, 4554156), (458, 6617652), (459, 427164), (460, 427164), (462, 2490660),
    (464, 2063496), (466, 2063496), (468, 1636332), (469, 746972), (470, 1636332), (474, 182691),
    (484, 3705099), (486, 1834500), (488, 5356908), (492, 88959), (493, 88959), (497, 3705099),
    (498, 1834500), (501, 5356908), (504, 439884), (505, 439884), (509, 1834500), (510, 1834500),
    (518, 350925), (519, 39781328), (520, 25616280), (521, 11451232), (522, 5725616), (524, 14165048),
    (529, 181994544), (530, 136495908), (531, 90997272), (532, 45498636), (534, 123164838), (535, 77666202),
    (536, 64335132), (537, 5505426), (539, 86469612), (540, 62042772), (541, 37615932), (542, 18807966),
    (543, 55773450), (544, 31346610), (545, 25077288), (548, 106011612), (549, 73176798), (550, 40341984),
    (551, 45498636), (552, 70674408), (553, 37839594), (554, 35337204), (556, 99828072), (557, 72412542),
    (558, 44997012), (559, 22498506), (560, 64913040), (561, 37497510), (562, 29998008), (564, 106545120),
    (565, 72593880), (566, 38642640), (567, 41536344), (568, 74730324), (569, 40779084), (570, 42915528),
    (571, 14623140), (572, 153729792), (573, 112941948), (574, 72154104), (575, 45498636), (576, 112202100),
    (577, 71414256), (578, 70674408), (579, 29146716), (581, 79411824), (582, 53581284), (583, 27750744),
    (584, 6837228), (585, 39705912), (586, 13875372), (593, 33088260), (595, 32661096), (596, 20699256),
    (598, 20728656), (599, 8721903), (600, 23900139), (603, 27346308), (607, 28628080)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node80_checked : check (⟨[(224, -1)], -28⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(245, -1)], -1⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node80 = true :=
  by decide +kernel

private def node74 : Refutation 313 :=
  .split 224 27 node75 node80

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node74_checked : check (⟨[(305, 1)], 0⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(245, -1)], -1⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node74 = true :=
  Bool.and_eq_true_iff.mpr ⟨node75_checked, node80_checked⟩

private def node81 : Refutation 313 :=
  (.combination [
    (0, 12183353010), (2, 226856256), (3, 174283068), (5, 21779070822), (8, 3297768600), (9, 2013483768),
    (10, 68636248), (14, 70585308), (15, 70585308), (17, 109144040), (18, 248365596), (19, 317001844),
    (25, 179729348), (26, 248365596), (28, 152635692), (30, 60043416), (32, 109144040), (33, 177780288),
    (34, 152635692), (37, 112127900), (40, 43491652), (45, 109144040), (46, 177780288), (51, 19535624),
    (52, 109144040), (54, 92592276), (55, 37001606), (57, 38558732), (59, 145711602), (61, 251349456),
    (64, 182713208), (69, 70585308), (70, 139221556), (72, 60043416), (75, 58094356), (77, 10541892),
    (82, 68636248), (86, 51963501), (88, 6924090), (90, 189235997), (92, 120599749), (96, 75560338),
    (99, 31679802), (100, 21439524), (105, 128679664), (109, 70585308), (111, 146145646), (112, 75518228),
    (115, 73569168), (118, 4932920), (119, 72576478), (122, 3741729402), (123, 1539356856), (126, 128601192),
    (128, 54763722), (135, 128601192), (136, 128601192), (139, 257202384), (141, 183364914), (143, 128601192),
    (145, 128601192), (158, 73837470), (161, 73837470), (162, 73837470), (164, 54763722), (165, 54763722),
    (167, 183364914), (168, 109527444), (174, 128601192), (175, 128601192), (176, 339390), (180, 128601192),
    (184, 73837470), (186, 73837470), (190, 54763722), (191, 54763722), (192, 257202384), (193, 109527444),
    (199, 128601192), (200, 128601192), (201, 339390), (206, 128601192), (210, 73837470), (213, 73837470),
    (218, 54763722), (219, 54763722), (220, 257202384), (221, 109527444), (224, 339390), (227, 339390),
    (228, 128261802), (229, 128261802), (236, 128940582), (238, 73837470), (240, 73837470), (247, 54763722),
    (248, 54763722), (249, 257202384), (250, 109527444), (253, 16026623688), (254, 2552671812), (256, 2758580556),
    (257, 2123312784), (259, 36854175678), (260, 3634152300), (261, 3577438236), (262, 1703648022), (263, 2401755896),
    (264, 145068736), (265, 37438322046), (266, 3889716336), (267, 3741729402), (268, 1648884300), (269, 38620126176),
    (270, 3408773418), (271, 3963241812), (272, 1575046830), (273, 1703648022), (274, 1909658572), (276, 37647154380),
    (277, 3472051668), (278, 3741729402), (279, 1648884300), (280, 18562476768), (281, 1620598010), (282, 2073238388),
    (283, 630045118), (284, 758646310), (285, 39555067668), (286, 3556129416), (287, 3999271176), (288, 1667279268),
    (289, 37438322046), (290, 3889716336), (291, 3741729402), (292, 1648884300), (293, 37933744812), (294, 3942114282),
    (295, 3963241812), (296, 1575046830), (297, 1703648022), (320, 11242741284), (321, 1873790214), (323, 10440596016),
    (325, 1740099336), (333, 423511848), (337, 521489864), (347, 278443112), (349, 133374376), (353, 285972378),
    (355, 346015794), (357, 6924090), (363, 6924090), (364, 197315912), (366, 285367202), (368, 133690878),
    (371, 136676686), (372, 307479642), (373, 484632174), (382, 406574076), (385, 208832334), (388, 301760252),
    (389, 332356320), (398, 370555214), (413, 627511380), (414, 852493872), (415, 640737948), (416, 750265392),
    (417, 634589196), (422, 137272496), (423, 278443112), (424, 289908188), (425, 431078804), (427, 100672191),
    (429, 197315912), (431, 338486528), (434, 285367202), (435, 285367202), (437, 289908188), (438, 431078804),
    (439, 278443112), (440, 355560576), (441, 222186200), (442, 197315912), (443, 8079915), (445, 415603992),
    (447, 278443112), (449, 355560576), (450, 189235997), (451, 270363197), (452, 254888385), (453, 254888385),
    (456, 285367202), (457, 362484666), (459, 65652388), (460, 81127200), (461, 218288080), (465, 77117464),
    (467, 15474812), (468, 23554727), (477, 73837470), (483, 128601192), (490, 19073748), (491, 73837470),
    (496, 128601192), (502, 19073748), (504, 73837470), (508, 339390), (509, 339390), (515, 18734358),
    (518, 4087864812), (519, 2214074598), (520, 340284384), (521, 170142192), (523, 2157360534), (524, 283570320),
    (525, 226856256), (528, 5073611808), (529, 2980766706), (530, 887921604), (531, 443960802), (533, 2832779772),
    (534, 739934670), (535, 591947736), (538, 3963241812), (539, 1981620906), (541, 813148152), (542, 2129515224),
    (543, 147894318), (544, 295788636), (545, 37108878), (547, 3820617804), (548, 1936605036), (549, 52592268),
    (550, 443960802), (551, 1997450436), (552, 113437668), (553, 174283068), (555, 2702121332), (556, 1560688314),
    (557, 419255296), (558, 813148152), (559, 1711568440), (560, 570135422), (561, 721015548), (562, 360507774),
    (563, 3999271176), (564, 1999635588), (566, 664712640), (567, 2110421028), (568, 110785440), (569, 221570880),
    (571, 5073611808), (572, 2980766706), (573, 887921604), (574, 443960802), (575, 2832779772), (576, 739934670),
    (577, 591947736), (580, 6402686268), (581, 4014491286), (582, 1626296304), (583, 813148152), (584, 4035618816),
    (585, 1647423834), (586, 1668551364), (587, 876530742), (590, 324576270), (592, 2348168946), (594, 1216826857),
    (595, 1887404560), (596, 803254014), (597, 983148846), (598, 992905332), (599, 1307377808), (602, 1046632876)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node81_checked : check (⟨[(305, -1)], -1⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(245, -1)], -1⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node81 = true :=
  by decide +kernel

private def node73 : Refutation 313 :=
  .split 305 0 node74 node81

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node73_checked : check (⟨[(304, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(245, -1)], -1⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node73 = true :=
  Bool.and_eq_true_iff.mpr ⟨node74_checked, node81_checked⟩

private def node82 : Refutation 313 :=
  (.combination [
    (0, 21828714), (2, 163344), (4, 32855361), (7, 5003952), (8, 2988972), (9, 108896),
    (13, 142344), (14, 54448), (16, 144520), (17, 390278), (18, 499174), (24, 281382),
    (25, 390278), (27, 91746), (29, 118038), (31, 139038), (32, 247934), (33, 91746),
    (36, 61604), (38, 47292), (41, 26292), (44, 226934), (45, 335830), (51, 226934),
    (54, 24306), (56, 84590), (58, 118038), (60, 251240), (63, 142344), (68, 136862),
    (69, 245758), (71, 118038), (74, 90072), (76, 18824), (81, 114378), (84, 5482),
    (89, 203130), (91, 94234), (95, 26482), (96, 82414), (98, 118038), (104, 144520),
    (110, 168826), (114, 108896), (118, 59930), (121, 5600856), (122, 2294178), (125, 372968),
    (127, 123870), (134, 372968), (135, 372968), (138, 745936), (140, 496838), (142, 372968),
    (144, 372968), (157, 235604), (160, 235604), (161, 235604), (163, 137364), (164, 137364),
    (166, 510332), (167, 261234), (173, 372968), (174, 359474), (175, 139130), (179, 372968),
    (183, 235604), (185, 235604), (189, 137364), (190, 137364), (191, 745936), (192, 261234),
    (198, 372968), (199, 359474), (200, 139130), (205, 372968), (209, 235604), (212, 235604),
    (217, 137364), (218, 137364), (219, 745936), (220, 261234), (223, 139130), (226, 139130),
    (227, 233838), (228, 220344), (235, 512098), (237, 235604), (239, 235604), (241, 27396),
    (246, 137364), (247, 137364), (248, 745936), (249, 261234), (252, 24181940), (253, 3833118),
    (255, 4159806), (256, 2990598), (258, 54482022), (259, 5188764), (260, 5188764), (261, 2594382),
    (262, 3996462), (264, 56767188), (265, 5764200), (266, 5600856), (267, 2555412), (268, 60076524),
    (269, 5076870), (270, 6307668), (271, 2333302), (272, 2706270), (273, 3186978), (275, 57012204),
    (276, 5274168), (277, 5600856), (278, 2555412), (279, 32885508), (280, 2784198), (281, 3744780),
    (282, 1051858), (283, 1424826), (284, 61605534), (285, 5201436), (286, 6472428), (287, 2388886),
    (288, 56767188), (289, 5764200), (290, 5600856), (291, 2555412), (292, 58512156), (293, 5837118),
    (294, 6335064), (296, 2706270), (311, 6984), (313, 1164), (322, 14361516), (324, 2393586),
    (328, 111888), (332, 742176), (336, 539268), (346, 326688), (348, 326688), (352, 439143),
    (354, 557181), (363, 253416), (365, 277722), (366, 2333302), (367, 88908), (371, 481092),
    (372, 608070), (373, 2482494), (381, 820532), (384, 245016), (387, 639224), (388, 847328),
    (397, 282702), (412, 420036), (413, 858458), (414, 431426), (415, 956348), (416, 686132),
    (421, 217792), (422, 502480), (423, 309538), (424, 594226), (426, 111890), (428, 335830),
    (430, 444726), (433, 502480), (434, 326688), (436, 335830), (437, 620518), (438, 352980),
    (439, 395760), (440, 180144), (441, 335830), (442, 138182), (444, 624870), (445, 20144),
    (446, 502480), (448, 506832), (449, 197648), (450, 364298), (451, 257578), (452, 394942),
    (455, 326688), (456, 506832), (457, 82414), (458, 142344), (459, 73272), (460, 371454),
    (462, 224758), (463, 48966), (464, 229110), (466, 106720), (467, 69110), (468, 111072),
    (473, 13494), (476, 249098), (482, 372968), (485, 13494), (489, 111734), (490, 235604),
    (495, 372968), (497, 13494), (501, 111734), (503, 235604), (507, 139130), (508, 139130),
    (510, 13494), (517, 5188764), (518, 2594382), (522, 2594382), (527, 7070952), (528, 4025508),
    (529, 980064), (530, 490032), (532, 3862164), (533, 816720), (534, 653376), (537, 6307668),
    (538, 3153834), (540, 1641064), (541, 3564100), (542, 410266), (543, 820532), (544, 410266),
    (546, 5600856), (547, 2800428), (549, 490032), (550, 2882100), (551, 81672), (552, 163344),
    (554, 4825644), (555, 2771946), (556, 718248), (557, 1634080), (558, 3093304), (559, 1039606),
    (560, 1360964), (561, 680482), (562, 6472428), (563, 3236214), (565, 1694656), (566, 3659878),
    (567, 423664), (568, 847328), (569, 423664), (570, 7070952), (571, 4025508), (572, 980064),
    (573, 490032), (574, 3862164), (575, 816720), (576, 653376), (578, 106872), (579, 25340256),
    (580, 19005192), (581, 12670128), (582, 6335064), (583, 21836440), (584, 15501376), (585, 18332624),
    (587, 16824762), (589, 557181), (591, 3051402), (593, 1625628), (594, 2684300), (595, 648834),
    (596, 1441050), (597, 1832718), (598, 2475966), (601, 2206914)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node82_checked : check (⟨[(304, -1)], -1⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(245, -1)], -1⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node82 = true :=
  by decide +kernel

private def node72 : Refutation 313 :=
  .split 304 0 node73 node82

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node72_checked : check (⟨[(235, 1)], 0⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(245, -1)], -1⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node72 = true :=
  Bool.and_eq_true_iff.mpr ⟨node73_checked, node82_checked⟩

private def node83 : Refutation 313 :=
  (.combination [
    (0, 212053378), (1, 3398562), (3, 79843152), (6, 23994936), (7, 14604072), (8, 1046164),
    (13, 485376), (15, 636200), (16, 2088226), (17, 3134390), (23, 1042062), (24, 2088226),
    (30, 1042062), (31, 2088226), (33, 43252), (37, 1042062), (40, 47354), (41, 4102),
    (43, 556686), (44, 1602850), (47, 43252), (49, 489478), (50, 556686), (52, 43252),
    (53, 532730), (55, 513434), (59, 1578894), (62, 532730), (67, 405862), (68, 1452026),
    (73, 640302), (75, 405862), (80, 262684), (82, 405862), (84, 377618), (88, 1686466),
    (90, 640302), (94, 1125678), (96, 79514), (101, 79514), (103, 1125678), (106, 79514),
    (109, 748060), (113, 1125678), (116, 79514), (120, 28213152), (121, 11076312), (124, 610188),
    (126, 1396086), (128, 31602), (133, 1427688), (134, 1427688), (137, 2037876), (139, 2792172),
    (141, 1459290), (143, 1427688), (149, 754296), (150, 990978), (151, 927774), (153, 31602),
    (154, 31602), (159, 63204), (162, 641790), (163, 641790), (165, 1220376), (166, 2037876),
    (172, 1569564), (173, 1396086), (174, 349188), (175, 722694), (177, 959376), (186, 1396086),
    (188, 673392), (189, 673392), (190, 1283580), (191, 3028854), (192, 63204), (197, 1537962),
    (198, 1364484), (199, 380790), (200, 754296), (203, 927774), (209, 31602), (210, 31602),
    (213, 1427688), (214, 63204), (216, 641790), (217, 641790), (218, 1220376), (219, 2965650),
    (222, 349188), (225, 349188), (226, 951618), (227, 1046898), (231, 959376), (233, 690618),
    (241, 1745274), (245, 673392), (246, 673392), (247, 1283580), (248, 2760096), (249, 63204),
    (251, 119906268), (252, 17730258), (254, 20868750), (255, 20868750), (257, 275363336), (258, 26340452),
    (259, 26287782), (260, 13064886), (261, 19412622), (263, 288823704), (264, 33034008), (265, 31091280),
    (266, 11227038), (267, 283137966), (268, 25593126), (269, 28213152), (270, 12359892), (271, 13096488),
    (272, 18507678), (273, 452472), (274, 293305866), (275, 25915842), (276, 30996474), (277, 11258640),
    (278, 283444881), (279, 25915842), (280, 28181550), (281, 12391494), (282, 13064886), (283, 297408852),
    (284, 27371970), (285, 31259232), (286, 11774022), (287, 278409948), (288, 30510462), (289, 31091280),
    (290, 11227038), (291, 281682396), (292, 29377608), (293, 28213152), (294, 12359892), (296, 13096488),
    (315, 64774626), (316, 10795771), (320, 65833116), (323, 10972186), (345, 2912256), (347, 3364728),
    (348, 2336788), (350, 2332686), (351, 2523546), (353, 2523546), (358, 377618), (362, 2092328),
    (364, 1714710), (366, 2124302), (369, 1730883), (370, 696242), (376, 236682), (380, 1746684),
    (382, 173478), (383, 3866776), (386, 1699281), (387, 2591508), (392, 268758), (396, 1269042),
    (411, 2370882), (412, 5716686), (413, 5685084), (414, 5480934), (415, 5028462), (420, 2092328),
    (421, 2092328), (422, 2088226), (423, 2088226), (426, 150824), (427, 2092328), (429, 3063080),
    (432, 2135580), (433, 3106332), (434, 420870), (435, 2092328), (436, 2135580), (437, 3106332),
    (438, 2135580), (440, 2092328), (443, 3364728), (445, 1714710), (447, 2987110), (448, 2092328),
    (449, 2092328), (450, 2092328), (451, 3364728), (453, 377618), (454, 3063080), (455, 3364728),
    (458, 970752), (459, 1272400), (462, 970752), (463, 1229148), (464, 377618), (466, 970752),
    (467, 1229148), (471, 817500), (481, 1396086), (483, 112506), (485, 691092), (486, 32076),
    (487, 63204), (494, 1427688), (495, 144108), (497, 32076), (498, 754296), (506, 317586),
    (507, 349188), (509, 236682), (512, 63204), (516, 26761812), (517, 13538916), (518, 316020),
    (519, 158010), (521, 13486246), (522, 263350), (523, 210680), (526, 56292846), (527, 36428604),
    (528, 16564362), (529, 7927158), (531, 34485876), (532, 14621634), (533, 12678906), (534, 2098974),
    (536, 28213152), (537, 14106576), (539, 3493368), (540, 14979918), (541, 873342), (542, 1746684),
    (543, 873342), (545, 32712966), (546, 16841908), (547, 970850), (548, 7958760), (549, 18055764),
    (550, 2184706), (551, 3398562), (553, 28181550), (554, 14090775), (556, 3398562), (557, 14657202),
    (558, 566427), (559, 1132854), (561, 38843748), (562, 21950046), (563, 5056344), (564, 7711188),
    (565, 23245800), (566, 6352098), (567, 7647852), (568, 3823926), (569, 48402636), (570, 28538394),
    (571, 8674152), (572, 36948), (573, 29119212), (574, 9254970), (575, 9835788), (576, 1779402),
    (578, 38693256), (579, 22839996), (580, 6986736), (581, 3493368), (582, 21675540), (583, 5822280),
    (584, 4657824), (586, 486306), (587, 4664848), (590, 15635130), (592, 15989448), (593, 1178994),
    (594, 6199830), (595, 10017450), (596, 7312800), (597, 12115368), (600, 12083766)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node83_checked : check (⟨[(235, -1)], -1⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(245, -1)], -1⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node83 = true :=
  by decide +kernel

private def node71 : Refutation 313 :=
  .split 235 0 node72 node83

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node71_checked : check (⟨[(265, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(245, -1)], -1⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node71 = true :=
  Bool.and_eq_true_iff.mpr ⟨node72_checked, node83_checked⟩

private def node84 : Refutation 313 :=
  (.combination [
    (0, 4981401), (2, 4772625), (3, 13994), (5, 425052), (6, 320664), (7, 11344),
    (11, 22688), (15, 23070), (16, 34414), (22, 11726), (23, 23070), (28, 10962),
    (30, 382), (34, 22306), (37, 10962), (39, 382), (40, 382), (42, 11726),
    (43, 23070), (47, 382), (49, 11726), (52, 22688), (55, 10962), (58, 34032),
    (61, 22688), (66, 11726), (67, 23070), (71, 382), (74, 11726), (79, 22688),
    (82, 10962), (87, 34032), (89, 22688), (94, 11344), (101, 11344), (105, 11344),
    (108, 22688), (112, 22688), (115, 11344), (119, 515584), (120, 215374), (123, 12536),
    (125, 65770), (132, 15594), (133, 15594), (136, 28130), (138, 81364), (140, 15594),
    (142, 15594), (148, 53234), (149, 78306), (150, 78306), (157, 50176), (161, 12536),
    (162, 12536), (164, 25072), (165, 78306), (171, 90842), (172, 65770), (173, 65770),
    (174, 74176), (176, 78306), (185, 65770), (187, 12536), (188, 12536), (189, 25072),
    (190, 156612), (196, 90842), (197, 65770), (198, 65770), (199, 74176), (202, 78306),
    (212, 65770), (215, 12536), (216, 12536), (217, 25072), (218, 156612), (221, 65770),
    (224, 65770), (225, 20942), (230, 78306), (232, 74176), (240, 131540), (244, 12536),
    (245, 12536), (246, 25072), (247, 152482), (250, 2271180), (251, 355842), (253, 389874),
    (254, 253746), (255, 68064), (256, 5228658), (257, 491970), (258, 477976), (259, 252982),
    (260, 389874), (262, 5725799), (263, 752067), (264, 750502), (265, 137068), (266, 5286098),
    (267, 493116), (268, 515584), (269, 240446), (270, 252982), (271, 389874), (273, 5725799),
    (274, 752067), (275, 750502), (276, 137068), (277, 5286098), (278, 493116), (279, 515584),
    (280, 240446), (281, 252982), (282, 6058236), (283, 425052), (284, 733836), (285, 149604),
    (286, 5863834), (287, 459084), (288, 750502), (289, 137068), (290, 5269082), (291, 527148),
    (292, 515584), (293, 240446), (294, 40142), (295, 212840), (312, 1172652), (315, 195442),
    (320, 963876), (322, 160646), (340, 68064), (350, 109005), (352, 109387), (354, 382),
    (355, 109005), (356, 109387), (358, 382), (361, 22688), (363, 22688), (365, 29552),
    (367, 34796), (368, 29552), (371, 12154), (375, 4130), (379, 17016), (381, 4130),
    (385, 17016), (386, 205856), (390, 183596), (391, 4130), (395, 33650), (410, 43510),
    (411, 68064), (413, 93136), (414, 93136), (419, 22688), (421, 22688), (422, 68064),
    (425, 22688), (426, 23070), (428, 23070), (431, 68446), (432, 23070), (434, 23070),
    (435, 68446), (436, 23070), (437, 22688), (438, 22688), (439, 23070), (442, 23070),
    (444, 68446), (446, 23070), (447, 23070), (448, 68446), (449, 22688), (450, 23070),
    (453, 23070), (454, 23070), (457, 382), (458, 382), (460, 45376), (461, 382),
    (462, 382), (464, 45376), (470, 3058), (480, 15594), (482, 61640), (483, 20942),
    (484, 74176), (493, 15594), (494, 61640), (495, 20942), (497, 74176), (505, 65770),
    (506, 65770), (508, 25072), (515, 463982), (516, 238988), (517, 13994), (518, 41982),
    (519, 69970), (520, 224994), (524, 13994), (525, 2167210), (526, 1553776), (527, 940342),
    (528, 463976), (530, 1552211), (531, 938777), (532, 937212), (533, 459281), (535, 517564),
    (536, 259442), (537, 1320), (538, 34692), (539, 264894), (540, 6772), (541, 12224),
    (544, 2167210), (545, 1553776), (546, 940342), (547, 463976), (548, 1552211), (549, 938777),
    (550, 937212), (551, 459281), (552, 517564), (553, 259442), (554, 1320), (555, 34692),
    (556, 264894), (557, 6772), (558, 12224), (560, 802584), (561, 424208), (562, 45832),
    (563, 434628), (564, 527136), (565, 148760), (566, 251688), (567, 125844), (568, 945864),
    (569, 516026), (570, 86188), (571, 344206), (572, 623848), (573, 194010), (574, 301832),
    (575, 116884), (577, 619660), (578, 344522), (579, 69384), (580, 34692), (581, 332958),
    (582, 57820), (583, 46256), (585, 21808), (589, 274166), (591, 274166), (592, 27294),
    (593, 112960), (594, 335556), (595, 125710), (596, 348092), (599, 348092)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node84_checked : check (⟨[(265, -1)], -1⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(245, -1)], -1⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node84 = true :=
  by decide +kernel

private def node70 : Refutation 313 :=
  .split 265 0 node71 node84

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node70_checked : check (⟨[(224, 1)], 28⟩ :: ⟨[(245, -1)], -1⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node70 = true :=
  Bool.and_eq_true_iff.mpr ⟨node71_checked, node84_checked⟩

private def node85 : Refutation 313 :=
  (.combination [
    (0, 456117920), (1, 3143451840), (4, 586030848), (5, 415602816), (6, 27469568), (10, 12799680),
    (11, 935104), (13, 13734784), (14, 42139456), (15, 69609024), (21, 14669888), (22, 42139456),
    (28, 1870208), (29, 29339776), (33, 25599360), (35, 1870208), (38, 2292480), (41, 13734784),
    (42, 41204352), (47, 16027264), (48, 13734784), (51, 28826944), (53, 935104), (57, 56296512),
    (60, 28826944), (65, 935104), (66, 28404672), (71, 28826944), (73, 935104), (78, 41626624),
    (81, 11864576), (86, 55532352), (88, 28062784), (92, 29762048), (101, 29762048), (104, 10929472),
    (107, 42561728), (111, 38399040), (114, 10929472), (115, 4162688), (118, 598754112), (119, 240107520),
    (122, 72958176), (124, 69118272), (131, 34275552), (132, 34275552), (135, 107233728), (137, 103393824),
    (139, 7679808), (141, 34275552), (142, 38682624), (150, 34842720), (154, 7679808), (157, 7679808),
    (158, 7679808), (160, 30435648), (161, 30435648), (163, 103393824), (164, 99553920), (168, 26595744),
    (170, 111640800), (171, 111640800), (173, 38682624), (175, 38682624), (176, 7679808), (180, 42522528),
    (182, 42522528), (186, 30435648), (187, 30435648), (188, 145916352), (189, 138236544), (195, 111640800),
    (196, 111640800), (198, 38682624), (201, 38682624), (202, 34275552), (206, 42522528), (209, 42522528),
    (211, 26595744), (214, 30435648), (215, 30435648), (216, 145916352), (217, 138236544), (224, 111640800),
    (225, 111640800), (229, 38682624), (231, 38682624), (232, 34275552), (234, 42522528), (236, 42522528),
    (239, 26595744), (243, 30435648), (244, 30435648), (245, 145916352), (246, 138236544), (249, 2658661344),
    (250, 459612480), (252, 542021184), (253, 503622144), (255, 6959703744), (256, 662828928), (257, 662828928),
    (258, 331414464), (259, 539215872), (261, 6712880832), (262, 778205184), (263, 714801984), (264, 262296192),
    (265, 6811791348), (266, 680221656), (267, 726321696), (268, 258456288), (269, 331414464), (270, 500816832),
    (272, 6762232587), (273, 679501674), (274, 714801984), (275, 262296192), (276, 6790791873), (277, 722220606),
    (278, 726321696), (279, 258456288), (280, 331414464), (281, 7824422016), (282, 675316992), (283, 822035712),
    (284, 300978816), (285, 6692401344), (286, 757725696), (287, 714801984), (288, 262296192), (289, 6753839808),
    (290, 796124736), (291, 726321696), (292, 258456288), (293, 265848032), (294, 65566432), (316, 101906688),
    (317, 16984448), (339, 76798080), (343, 5610624), (345, 82408704), (349, 94963008), (351, 97255488),
    (352, 2569992), (353, 4862472), (354, 2329998), (355, 4622478), (356, 3769962), (357, 6062442),
    (359, 2292480), (360, 57231616), (362, 59101824), (364, 92275356), (366, 83757348), (367, 72475851),
    (368, 97515225), (369, 6041628), (370, 29461344), (371, 64020480), (378, 57951540), (381, 49351755),
    (384, 36952065), (385, 110039040), (394, 51399936), (400, 155381760), (409, 116678304), (410, 95126016),
    (411, 56726976), (412, 203961504), (413, 165562464), (414, 38682624), (415, 34842720), (416, 26595744),
    (418, 54939136), (419, 3740416), (420, 54939136), (421, 80538496), (423, 11271360), (424, 51198720),
    (425, 57231616), (427, 59101824), (430, 82830976), (431, 59101824), (433, 57231616), (434, 82830976),
    (435, 59101824), (436, 59101824), (438, 57231616), (439, 13563840), (441, 84701184), (442, 13563840),
    (443, 82830976), (445, 84701184), (446, 43667776), (447, 69267136), (448, 45537984), (449, 71137344),
    (452, 59101824), (453, 84701184), (455, 1870208), (456, 1870208), (457, 27469568), (459, 23729152),
    (461, 25599360), (463, 21436672), (464, 11271360), (465, 23306880), (479, 34275552), (483, 38682624),
    (487, 42522528), (492, 34275552), (496, 38682624), (500, 42522528), (505, 26595744), (514, 662828928),
    (515, 331414464), (519, 331414464), (524, 1285430784), (525, 832924992), (526, 380419200), (527, 190209600),
    (529, 769521792), (530, 317016000), (531, 253612800), (534, 1006839816), (535, 596925948), (536, 187012080),
    (537, 209409120), (538, 585074448), (539, 175160580), (540, 163309080), (543, 989320254), (544, 586166217),
    (545, 183012180), (546, 190209600), (547, 572114772), (548, 168960735), (549, 154909290), (551, 1132836666),
    (552, 701923323), (553, 271009980), (554, 209409120), (555, 669072348), (556, 238159005), (557, 205308030),
    (559, 822035712), (560, 411017856), (562, 220078080), (563, 447697536), (564, 36679680), (565, 73359360),
    (567, 1285430784), (568, 832924992), (569, 380419200), (570, 190209600), (571, 790001280), (572, 337495488),
    (573, 294571776), (574, 61438464), (576, 1354549056), (577, 886683648), (578, 418818240), (579, 209409120),
    (580, 816880608), (581, 349015200), (582, 279212160), (586, 140796480), (588, 423505920), (590, 421213440),
    (591, 308409760), (592, 36314976), (593, 172780800), (594, 222699552), (595, 282819840), (598, 321218880)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node85_checked : check (⟨[(224, -1)], -29⟩ :: ⟨[(245, -1)], -1⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node85 = true :=
  by decide +kernel

private def node69 : Refutation 313 :=
  .split 224 28 node70 node85

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node69_checked : check (⟨[(245, -1)], -1⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node69 = true :=
  Bool.and_eq_true_iff.mpr ⟨node70_checked, node85_checked⟩

private def node3 : Refutation 313 :=
  .split 245 0 node4 node69

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node3_checked : check (⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node3 = true :=
  Bool.and_eq_true_iff.mpr ⟨node4_checked, node69_checked⟩

private def node86 : Refutation 313 :=
  (.combination [
    (0, 6320838423), (2, 842893332), (3, 543178272), (4, 28736260), (6, 6848120), (8, 6848120),
    (9, 24640310), (11, 24640310), (12, 71168760), (13, 99905020), (19, 35584380), (20, 64320640),
    (23, 8952582), (24, 8952582), (26, 35584380), (27, 64320640), (29, 8952582), (30, 8952582),
    (33, 28736260), (39, 17792190), (40, 46528450), (42, 8952582), (43, 8952582), (45, 11106366),
    (46, 1991488), (48, 6685824), (49, 11106366), (51, 1991488), (53, 6685824), (55, 53376570),
    (58, 24640310), (63, 17792190), (64, 46528450), (66, 8952582), (67, 8952582), (69, 11106366),
    (71, 1991488), (73, 6685824), (76, 11106366), (78, 1991488), (80, 6685824), (84, 53376570),
    (86, 24640310), (90, 28736260), (92, 6848120), (99, 35584380), (105, 35584380), (109, 28736260),
    (116, 1011914835), (117, 381832221), (120, 27157959), (122, 27157959), (124, 1681083), (126, 1681083),
    (129, 23795793), (130, 23795793), (133, 50953752), (135, 50953752), (140, 3362166), (145, 473946582),
    (148, 3362166), (152, 473946582), (158, 30797118), (160, 450150789), (161, 57955077), (162, 57955077),
    (165, 22114710), (166, 25476876), (168, 50953752), (169, 50953752), (171, 1681083), (173, 1681083),
    (178, 1681083), (180, 1681083), (184, 32478201), (185, 32478201), (186, 61317243), (187, 61317243),
    (188, 484310073), (190, 22114710), (191, 25476876), (193, 50953752), (194, 50953752), (196, 1681083),
    (199, 1681083), (204, 1681083), (207, 1681083), (212, 32478201), (213, 32478201), (214, 61317243),
    (215, 61317243), (217, 484310073), (219, 23795793), (220, 23795793), (222, 50953752), (223, 50953752),
    (227, 3362166), (232, 3362166), (241, 34159284), (242, 34159284), (243, 61317243), (244, 61317243),
    (245, 3362166), (246, 3362166), (247, 4238919252), (248, 629387052), (250, 736140192), (251, 736140192),
    (253, 11211885621), (254, 842893332), (255, 2362367202), (257, 682763622), (259, 10161992484), (260, 923127648),
    (261, 1016958084), (262, 438106215), (263, 10161992484), (264, 923127648), (265, 1016958084), (266, 438106215),
    (267, 482628990), (268, 682763622), (270, 10161992484), (271, 923127648), (272, 1016958084), (273, 438106215),
    (274, 10161992484), (275, 923127648), (276, 1016958084), (277, 438106215), (278, 482628990), (279, 10446915960),
    (280, 951771120), (281, 1042434960), (282, 453219600), (283, 9966098793), (284, 1035855252), (285, 1022001333),
    (286, 436425132), (287, 9966098793), (288, 1035855252), (289, 1022001333), (290, 436425132), (291, 59183163),
    (292, 425126910), (341, 106753140), (343, 106753140), (347, 15638406), (350, 15638406), (352, 15638406),
    (354, 15638406), (356, 7556336), (357, 708216), (358, 64320640), (360, 64320640), (362, 58578858),
    (363, 58578858), (364, 314693526), (365, 58578858), (366, 58578858), (367, 314693526), (370, 480947907),
    (373, 70372827), (376, 70372827), (379, 70372827), (382, 70372827), (383, 67997880), (388, 3362166),
    (391, 3362166), (392, 58868199), (407, 176167452), (408, 245399142), (409, 245399142), (410, 224500773),
    (411, 224500773), (412, 3362166), (413, 3362166), (414, 3362166), (415, 3362166), (416, 71168760),
    (417, 71168760), (418, 71168760), (419, 71168760), (423, 64482936), (425, 100067316), (426, 162296),
    (428, 64482936), (429, 100067316), (430, 162296), (431, 62216178), (432, 62216178), (433, 106753140),
    (434, 78016880), (436, 64482936), (438, 162296), (439, 100067316), (441, 64482936), (442, 162296),
    (443, 100067316), (444, 62216178), (445, 62216178), (446, 78016880), (447, 106753140), (450, 99905020),
    (451, 99905020), (453, 6848120), (454, 26631798), (455, 26631798), (456, 6848120), (458, 26631798),
    (459, 26631798), (462, 28736260), (463, 28736260), (480, 7001325), (483, 7001325), (492, 7001325),
    (495, 7001325), (505, 10363491), (508, 10363491), (512, 8006625087), (513, 5644257885), (514, 3281890683),
    (515, 919523481), (517, 7163731755), (518, 4801364553), (520, 5477945091), (521, 4635051759), (522, 1016958084),
    (523, 508479042), (525, 140745654), (527, 531936651), (528, 23457609), (529, 46915218), (532, 1016958084),
    (533, 508479042), (535, 140745654), (536, 531936651), (537, 23457609), (538, 46915218), (541, 1016958084),
    (542, 508479042), (544, 140745654), (545, 531936651), (546, 23457609), (547, 46915218), (549, 1016958084),
    (550, 508479042), (552, 140745654), (553, 531936651), (554, 23457609), (555, 46915218), (557, 1042434960),
    (558, 521217480), (560, 135995760), (561, 543883440), (562, 22665960), (563, 45331920), (565, 1361865228),
    (566, 776289027), (567, 190712826), (568, 41561757), (569, 762435108), (570, 176858907), (571, 163004988),
    (573, 29956932), (574, 1361865228), (575, 776289027), (576, 190712826), (577, 41561757), (578, 762435108),
    (579, 176858907), (580, 163004988), (582, 29956932), (586, 520394052), (588, 520394052), (589, 19665129),
    (590, 311140404), (591, 759807723), (592, 759807723), (593, 364714587), (596, 364714587)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node86_checked : check (⟨[(233, -1)], -1⟩ :: ⟨[(224, 1)], 29⟩ :: rows) node86 = true :=
  by decide +kernel

private def node2 : Refutation 313 :=
  .split 233 0 node3 node86

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node2_checked : check (⟨[(224, 1)], 29⟩ :: rows) node2 = true :=
  Bool.and_eq_true_iff.mpr ⟨node3_checked, node86_checked⟩

private def node87 : Refutation 313 :=
  (.combination [
    (0, 313340), (1, 318480), (2, 216000), (3, 24400), (11, 24400), (12, 48800),
    (19, 24400), (26, 24400), (30, 11008), (35, 3612), (36, 3612), (39, 24400),
    (44, 14620), (48, 14620), (54, 39020), (57, 14620), (63, 24400), (68, 14620),
    (75, 14620), (83, 39020), (85, 14620), (89, 14620), (98, 14620), (104, 14620),
    (108, 14620), (110, 9780), (115, 265536), (116, 175752), (119, 44118), (121, 44118),
    (128, 6752), (129, 6752), (132, 50870), (134, 50870), (138, 4946), (139, 19350),
    (143, 18016), (144, 24768), (147, 19350), (151, 24768), (153, 18016), (160, 44118),
    (161, 44118), (164, 1806), (165, 6752), (167, 65274), (168, 65274), (170, 19350),
    (172, 19350), (173, 18016), (174, 24768), (176, 22962), (177, 19350), (179, 19350),
    (180, 24768), (181, 18016), (182, 22962), (185, 63468), (186, 63468), (189, 1806),
    (190, 1806), (192, 65274), (193, 65274), (195, 19350), (198, 19350), (199, 22962),
    (200, 24768), (201, 22962), (203, 19350), (206, 19350), (207, 24768), (208, 22962),
    (209, 22962), (213, 63468), (214, 63468), (218, 1806), (219, 1806), (221, 88236),
    (222, 88236), (226, 42312), (228, 42312), (230, 1806), (231, 42312), (233, 42312),
    (234, 1806), (242, 86430), (243, 86430), (246, 1412100), (247, 245280), (249, 289200),
    (250, 289200), (252, 3881628), (253, 391680), (254, 381636), (255, 175752), (256, 289200),
    (258, 3943935), (259, 391680), (260, 384345), (261, 181170), (262, 3943935), (263, 391680),
    (264, 384345), (265, 181170), (266, 175752), (267, 289200), (269, 3943935), (270, 391680),
    (271, 384345), (272, 181170), (273, 3943935), (274, 391680), (275, 384345), (276, 181170),
    (277, 175752), (278, 4309650), (279, 391680), (280, 436590), (281, 181170), (282, 3624144),
    (283, 435540), (284, 394278), (285, 135246), (286, 3624144), (287, 435540), (288, 394278),
    (289, 135246), (290, 175752), (312, 47988), (313, 47988), (314, 15996), (331, 29280),
    (336, 29280), (340, 29280), (342, 29280), (343, 13392), (346, 9780), (349, 9780),
    (351, 9780), (353, 9780), (355, 9780), (357, 39020), (359, 39020), (361, 34830),
    (362, 34830), (363, 20124), (364, 34830), (365, 34830), (366, 20124), (367, 36894),
    (368, 36894), (382, 34830), (391, 69588), (397, 116100), (398, 13029), (399, 13029),
    (400, 13029), (401, 13029), (406, 13240), (407, 18460), (408, 18460), (409, 57160),
    (410, 57160), (411, 19350), (412, 19350), (413, 4946), (415, 19520), (416, 19520),
    (417, 35408), (418, 35408), (421, 19520), (422, 39020), (424, 39020), (427, 39020),
    (428, 39020), (430, 39020), (431, 39020), (432, 39020), (433, 48800), (434, 19520),
    (435, 39020), (438, 39020), (440, 39020), (442, 39020), (443, 39020), (444, 39020),
    (445, 48800), (446, 39020), (449, 39020), (450, 39020), (452, 9780), (455, 9780),
    (476, 4946), (480, 19350), (484, 19350), (489, 4946), (493, 19350), (497, 19350),
    (502, 4946), (505, 22962), (506, 22962), (509, 22962), (510, 22962), (511, 472032),
    (512, 266148), (513, 60264), (514, 30132), (516, 256104), (517, 50220), (518, 40176),
    (521, 450360), (522, 247185), (523, 44010), (524, 22005), (526, 239850), (527, 36675),
    (528, 29340), (531, 450360), (532, 247185), (533, 44010), (534, 22005), (535, 239850),
    (536, 36675), (537, 29340), (540, 450360), (541, 247185), (542, 44010), (543, 22005),
    (544, 239850), (545, 36675), (546, 29340), (548, 450360), (549, 247185), (550, 44010),
    (551, 22005), (552, 239850), (553, 36675), (554, 29340), (556, 450360), (557, 229770),
    (558, 9180), (559, 74250), (560, 239850), (561, 19260), (562, 29340), (564, 765636),
    (565, 506604), (566, 247572), (567, 123786), (568, 465342), (569, 206310), (570, 165048),
    (573, 765636), (574, 506604), (575, 247572), (576, 123786), (577, 465342), (578, 206310),
    (579, 165048), (585, 259788), (587, 259788), (588, 186588), (590, 59154), (591, 59154),
    (592, 101466), (595, 101466)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node87_checked : check (⟨[(224, -1)], -30⟩ :: rows) node87 = true :=
  by decide +kernel

private def certificate : Refutation 313 :=
  .split 224 29 node2 node87

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem checked : check (rows) certificate = true :=
  Bool.and_eq_true_iff.mpr ⟨node2_checked, node87_checked⟩

private theorem no_profile (x : Fin 313 → ℤ) (h : ∀ r ∈ rows, lhs x r ≤ r.rhs) : False :=
  false_of_checked x rows certificate checked h

open D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
open Q9DisconnectedRowCatalogue

def layout : Bool → Finset Q9MonochromaticProfiles.Mask
  | false => {0, 1, 2, 4, 8}
  | true => {7, 11, 15}

private def exposures : List (Bool × Q9MonochromaticProfiles.Mask) := [(false, 1), (false, 2), (false, 4), (false, 8), (true, 11), (true, 15), (true, 7)]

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
  .chosenDegree false 1 true,
  .chosenDegree false 1 false,
  .oppositeDegree false 1 true,
  .oppositeDegree false 1 false,
  .edgeTarget false 1 1,
  .edgeTarget false 1 2,
  .edgeTarget false 1 3,
  .chosenDegree false 2 true,
  .chosenDegree false 2 false,
  .oppositeDegree false 2 true,
  .edgeTarget false 2 0,
  .edgeTarget false 2 2,
  .edgeTarget false 2 3,
  .chosenDegree false 3 true,
  .chosenDegree false 3 false,
  .oppositeDegree false 3 true,
  .oppositeDegree false 3 false,
  .edgeSource false 3 1,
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
  .oppositeDegree false 5 true,
  .oppositeDegree false 5 false,
  .edgeTarget false 5 1,
  .chosenDegree false 6 true,
  .chosenDegree false 6 false,
  .oppositeDegree false 6 true,
  .oppositeDegree false 6 false,
  .edgeTarget false 6 0,
  .edgeTarget false 6 3,
  .chosenDegree false 7 true,
  .chosenDegree false 7 false,
  .oppositeDegree false 7 true,
  .oppositeDegree false 7 false,
  .edgeSource false 7 0,
  .edgeSource false 7 1,
  .edgeSource false 7 2,
  .chosenDegree false 8 true,
  .chosenDegree false 8 false,
  .oppositeDegree false 8 true,
  .oppositeDegree false 8 false,
  .edgeTarget false 8 0,
  .edgeTarget false 8 1,
  .edgeTarget false 8 2,
  .chosenDegree false 9 true,
  .chosenDegree false 9 false,
  .oppositeDegree false 9 true,
  .oppositeDegree false 9 false,
  .edgeTarget false 9 1,
  .edgeSource false 9 2,
  .edgeTarget false 9 2,
  .chosenDegree false 10 true,
  .chosenDegree false 10 false,
  .oppositeDegree false 10 true,
  .oppositeDegree false 10 false,
  .edgeTarget false 10 0,
  .edgeSource false 10 1,
  .edgeSource false 10 2,
  .edgeTarget false 10 2,
  .chosenDegree false 11 true,
  .oppositeDegree false 11 true,
  .oppositeDegree false 11 false,
  .edgeSource false 11 0,
  .edgeSource false 11 1,
  .edgeSource false 11 3,
  .chosenDegree false 12 true,
  .oppositeDegree false 12 true,
  .oppositeDegree false 12 false,
  .edgeSource false 12 0,
  .edgeTarget false 12 0,
  .edgeSource false 12 1,
  .edgeTarget false 12 1,
  .chosenDegree false 13 true,
  .chosenDegree false 13 false,
  .oppositeDegree false 13 false,
  .edgeTarget false 13 1,
  .edgeSource false 13 3,
  .chosenDegree false 14 true,
  .chosenDegree false 14 false,
  .oppositeDegree false 14 true,
  .oppositeDegree false 14 false,
  .edgeTarget false 14 0,
  .edgeSource false 14 1,
  .edgeSource false 14 3,
  .chosenDegree false 15 true,
  .chosenDegree false 15 false,
  .oppositeDegree false 15 true,
  .oppositeDegree false 15 false,
  .edgeSource false 15 0,
  .edgeSource false 15 1,
  .edgeSource false 15 2,
  .chosenSum true true,
  .oppositeSum true true,
  .oppositeSum true false,
  .freeSum true false,
  .edgeSum true 0 true,
  .edgeSum true 0 false,
  .edgeSum true 1 true,
  .edgeSum true 1 false,
  .edgeSum true 2 true,
  .edgeSum true 2 false,
  .edgeSum true 3 true,
  .edgeSum true 3 false,
  .chosenDegree true 0 true,
  .chosenDegree true 0 false,
  .oppositeDegree true 0 true,
  .oppositeDegree true 0 false,
  .edgeSource true 0 0,
  .edgeTarget true 0 0,
  .edgeSource true 0 1,
  .edgeTarget true 0 1,
  .edgeSource true 0 2,
  .edgeTarget true 0 2,
  .edgeSource true 0 3,
  .edgeTarget true 0 3,
  .chosenDegree true 1 true,
  .chosenDegree true 1 false,
  .oppositeDegree true 1 true,
  .oppositeDegree true 1 false,
  .edgeTarget true 1 0,
  .edgeSource true 1 1,
  .edgeSource true 1 2,
  .edgeSource true 1 3,
  .chosenDegree true 2 true,
  .chosenDegree true 2 false,
  .oppositeDegree true 2 true,
  .oppositeDegree true 2 false,
  .edgeSource true 2 0,
  .edgeSource true 2 1,
  .edgeTarget true 2 1,
  .edgeSource true 2 2,
  .edgeSource true 2 3,
  .chosenDegree true 3 true,
  .chosenDegree true 3 false,
  .oppositeDegree true 3 true,
  .oppositeDegree true 3 false,
  .edgeTarget true 3 0,
  .edgeTarget true 3 1,
  .edgeSource true 3 2,
  .chosenDegree true 4 true,
  .chosenDegree true 4 false,
  .oppositeDegree true 4 true,
  .oppositeDegree true 4 false,
  .edgeSource true 4 0,
  .edgeSource true 4 1,
  .edgeSource true 4 3,
  .chosenDegree true 5 true,
  .chosenDegree true 5 false,
  .oppositeDegree true 5 false,
  .edgeTarget true 5 0,
  .edgeSource true 5 1,
  .edgeTarget true 5 2,
  .edgeSource true 5 3,
  .chosenDegree true 6 true,
  .chosenDegree true 6 false,
  .oppositeDegree true 6 false,
  .edgeSource true 6 0,
  .edgeTarget true 6 1,
  .edgeSource true 6 3,
  .chosenDegree true 7 false,
  .oppositeDegree true 7 true,
  .edgeTarget true 7 0,
  .edgeTarget true 7 1,
  .edgeTarget true 7 2,
  .chosenDegree true 8 true,
  .chosenDegree true 8 false,
  .oppositeDegree true 8 true,
  .oppositeDegree true 8 false,
  .edgeSource true 8 0,
  .edgeSource true 8 1,
  .edgeSource true 8 2,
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
  .chosenDegree true 11 false,
  .oppositeDegree true 11 true,
  .edgeTarget true 11 0,
  .edgeTarget true 11 1,
  .edgeTarget true 11 2,
  .edgeTarget true 11 3,
  .chosenDegree true 12 true,
  .chosenDegree true 12 false,
  .oppositeDegree true 12 true,
  .oppositeDegree true 12 false,
  .edgeSource true 12 0,
  .edgeSource true 12 1,
  .edgeTarget true 12 2,
  .edgeSource true 12 3,
  .edgeTarget true 12 3,
  .chosenDegree true 13 true,
  .oppositeDegree true 13 true,
  .oppositeDegree true 13 false,
  .edgeTarget true 13 0,
  .edgeSource true 13 1,
  .chosenDegree true 14 true,
  .oppositeDegree true 14 true,
  .oppositeDegree true 14 false,
  .edgeSource true 14 0,
  .edgeSource true 14 1,
  .edgeTarget true 14 1,
  .edgeTarget true 14 2,
  .edgeSource true 14 3,
  .edgeTarget true 14 3,
  .chosenDegree true 15 false,
  .oppositeDegree true 15 true,
  .edgeTarget true 15 0,
  .edgeTarget true 15 1,
  .edgeTarget true 15 2,
  .edgeTarget true 15 3,
  .directionSum true,
  .totalCap 0,
  .interiorJoint false 0,
  .totalCap 1,
  .totalCap 2,
  .exposedJoint false 2,
  .mixedOneHot 3 false,
  .mixedChosen false 3 false,
  .mixedChosen true 3 false,
  .mixedOpposite 3,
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
  .totalCap 7,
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
  .totalCap 11,
  .mixedOneHot 12 false,
  .mixedChosen false 12 false,
  .mixedChosen true 12 false,
  .mixedOpposite 12,
  .mixedOneHot 13 false,
  .mixedChosen false 13 false,
  .mixedChosen true 13 false,
  .mixedOpposite 13,
  .mixedOneHot 14 false,
  .mixedChosen false 14 false,
  .mixedChosen true 14 false,
  .mixedOpposite 14,
  .totalCap 15,
  .exposedJoint true 15,
  .exposureLink false 1 3,
  .exposureLink false 1 1,
  .exposureLink false 1 2,
  .exposureCap false 1,
  .exposureLink false 2 3,
  .exposureLink false 2 0,
  .exposureLink false 2 2,
  .exposureCap false 2,
  .exposureLink false 4 3,
  .exposureLink false 4 0,
  .exposureLink false 4 1,
  .exposureCap false 4,
  .exposureLink false 8 0,
  .exposureLink false 8 1,
  .exposureLink false 8 2,
  .exposureCap false 8,
  .exposureLink true 11 1,
  .exposureLink true 11 0,
  .exposureLink true 11 3,
  .exposureCap true 11,
  .exposureLink true 15 1,
  .exposureLink true 15 0,
  .exposureCap true 15,
  .exposureLink true 7 2,
  .exposureLink true 7 1,
  .exposureLink true 7 0,
  .exposureCap true 7,
  .midpointBank 1 7 3 1 2,
  .midpointBank 1 11 3 1 3,
  .midpointBank 2 7 3 0 2,
  .midpointBank 2 11 3 0 3,
  .midpointBank 4 7 5 0 1,
  .midpointJoint 1 11 3 1 3,
  .midpointJoint 1 7 3 1 2,
  .midpointJoint 2 11 10 3 0,
  .midpointJoint 2 7 3 0 2,
  .midpointJoint 4 7 5 0 1,
  .midpointJoint 4 7 6 1 0,
  .midpointJoint 8 11 10 1 0,
  .edgeOverlap false 1 0,
  .crossOpposite false 1 1,
  .crossOpposite false 1 2,
  .crossOpposite false 1 3,
  .crossOpposite false 2 0,
  .edgeOverlap false 2 1,
  .crossOpposite false 2 2,
  .crossOpposite false 4 0,
  .crossOpposite false 4 1,
  .edgeOverlap false 4 2,
  .crossOpposite false 8 0,
  .edgeOverlap false 8 3,
  .mixedFree false 3,
  .receiver false 3,
  .mixedFiveOpposite false 3,
  .mixedFree false 5,
  .receiver false 5,
  .mixedFiveOpposite false 5,
  .mixedFree false 6,
  .mixedFiveOpposite false 6,
  .mixedFree false 9,
  .mixedFiveOpposite false 9,
  .mixedFree false 10,
  .mixedFiveOpposite false 10,
  .mixedFree false 12,
  .mixedFiveOpposite false 12,
  .mixedFree false 13,
  .receiver false 13,
  .mixedFree false 14,
  .receiver false 14,
  .crossOpposite true 7 0,
  .crossOpposite true 7 1,
  .crossOpposite true 7 2,
  .crossOpposite true 11 0,
  .crossOpposite true 11 1,
  .crossOpposite true 11 3,
  .crossOpposite true 15 0,
  .crossOpposite true 15 1,
  .mixedFree true 3,
  .receiver true 3,
  .mixedFree true 5,
  .receiver true 5,
  .mixedFiveOpposite true 5,
  .mixedFree true 6,
  .receiver true 6,
  .mixedFiveOpposite true 6,
  .mixedFree true 9,
  .receiver true 9,
  .mixedFiveOpposite true 9,
  .mixedFree true 10,
  .receiver true 10,
  .receiver true 12,
  .mixedFiveFree true 12,
  .mixedFiveOpposite true 12,
  .mixedFree true 13,
  .receiver true 13,
  .mixedFiveOpposite true 13,
  .mixedFree true 14,
  .receiver true 14,
  .mixedFiveOpposite true 14,
  .oppositeZero true 15,
  .exposedFree true 15 0,
  .exposedForeign true 15 0,
  .chosenLowerMixed false 5,
  .chosenLowerMixed false 13,
  .chosenLowerMixed false 14,
  .chosenLowerMixed true 3,
  .chosenLowerMixed true 5,
  .chosenLowerMixed true 6,
  .chosenLowerMixed true 9,
  .chosenLowerMixed true 10,
  .chosenLowerMixed true 12,
  .nonneg (.opposite false 7),
  .nonneg (.opposite false 11),
  .nonneg (.opposite false 15),
  .nonneg (.opposite true 0),
  .nonneg (.opposite true 1),
  .nonneg (.opposite true 2),
  .nonneg (.opposite true 4),
  .nonneg (.opposite true 8),
  .nonneg (.free true 1),
  .nonneg (.free true 2),
  .nonneg (.free true 4),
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
  .nonneg (.edge true 0 0),
  .nonneg (.edge true 0 2),
  .nonneg (.edge true 0 3),
  .nonneg (.edge true 1 0),
  .nonneg (.edge true 1 1),
  .nonneg (.edge true 1 3),
  .nonneg (.edge true 2 0),
  .nonneg (.edge true 2 1),
  .nonneg (.edge true 3 1),
  .nonneg (.edge true 3 2),
  .nonneg (.edge true 3 3),
  .nonneg (.edge true 4 0),
  .nonneg (.edge true 4 1),
  .nonneg (.edge true 4 2),
  .nonneg (.edge true 4 3),
  .nonneg (.edge true 5 0),
  .nonneg (.edge true 5 1),
  .nonneg (.edge true 5 2),
  .nonneg (.edge true 5 3),
  .nonneg (.edge true 6 0),
  .nonneg (.edge true 6 1),
  .nonneg (.edge true 6 2),
  .nonneg (.edge true 6 3),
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
  .nonneg (.edge true 11 2),
  .nonneg (.edge true 12 0),
  .nonneg (.edge true 12 1),
  .nonneg (.edge true 12 2),
  .nonneg (.edge true 12 3),
  .nonneg (.edge true 13 0),
  .nonneg (.edge true 13 1),
  .nonneg (.edge true 13 2),
  .nonneg (.edge true 13 3),
  .nonneg (.edge true 14 0),
  .nonneg (.edge true 14 1),
  .nonneg (.edge true 14 2),
  .nonneg (.edge true 14 3),
  .nonneg (.mix 3 1 1),
  .nonneg (.mix 3 1 2),
  .nonneg (.mix 3 1 3),
  .nonneg (.mix 3 1 4),
  .nonneg (.mix 3 1 5),
  .nonneg (.mix 3 2 1),
  .nonneg (.mix 3 2 2),
  .nonneg (.mix 3 3 1),
  .nonneg (.mix 3 4 1),
  .nonneg (.mix 3 5 1),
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
  .nonneg (.mix 12 1 1),
  .nonneg (.mix 12 1 2),
  .nonneg (.mix 12 1 3),
  .nonneg (.mix 12 1 4),
  .nonneg (.mix 12 2 1),
  .nonneg (.mix 12 2 2),
  .nonneg (.mix 12 3 1),
  .nonneg (.mix 12 4 1),
  .nonneg (.mix 13 1 1),
  .nonneg (.mix 13 1 2),
  .nonneg (.mix 13 1 3),
  .nonneg (.mix 13 1 4),
  .nonneg (.mix 13 2 1),
  .nonneg (.mix 13 2 2),
  .nonneg (.mix 13 3 1),
  .nonneg (.mix 13 4 1),
  .nonneg (.mix 13 5 1),
  .nonneg (.mix 14 1 1),
  .nonneg (.mix 14 1 2),
  .nonneg (.mix 14 1 3),
  .nonneg (.mix 14 1 4),
  .nonneg (.mix 14 2 1),
  .nonneg (.mix 14 2 2),
  .nonneg (.mix 14 3 1),
  .nonneg (.mix 14 4 1),
  .nonneg (.mix 14 5 1),
  .chosenUpperMixed false 3,
  .chosenUpperMixed false 5,
  .chosenUpperMixed false 6,
  .chosenZero false 7,
  .chosenUpperMixed false 10,
  .chosenZero false 11,
  .chosenZero false 15,
  .chosenZero true 0,
  .chosenZero true 1,
  .chosenZero true 2,
  .chosenZero true 4,
  .chosenUpperMixed true 5,
  .chosenUpperMixed true 6,
  .chosenZero true 8,
  .chosenUpperMixed true 13,
  .chosenUpperMixed true 14,
  .mixUpper 3 2 2,
  .mixUpper 3 4 1,
  .mixUpper 5 1 4,
  .mixUpper 6 1 4,
  .mixUpper 13 1 4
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

end Q9DisconnectedEightReplay23
