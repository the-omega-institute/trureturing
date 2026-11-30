/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9DisconnectedEightReplay64
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact integer refutation for a disconnected eight-pure representative. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9IntegerProfileReplay
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9DisconnectedRowCatalogue

-- Generated from disconnected-exact.jsonl line 64 by generate.py.
-- Pure false masks [0, 6, 9] and pure true masks [3, 5, 10, 12, 15].
-- Row comments name the source and its explicit colour, mask and axis arguments.
-- Lean checks the annotations against the exact sparse rows and layout.

/-! Verified row and integer certificates for a transverse orbit representative. -/

set_option autoImplicit false

namespace Q9DisconnectedEightReplay64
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
  -- 6 matrix[5] lower · Q9ProfileRows.edge_sum(false, 2) [equality, right ≤ left]
  ⟨[(98, -1), (102, -1), (106, -1), (110, -1), (114, -1), (118, -1), (122, -1), (126, -1), (130, -1), (134, -1), (138, -1), (142, -1), (146, -1), (150, -1), (154, -1), (158, -1), (224, 1)], 0⟩,
  -- 7 matrix[6] lower · Q9ProfileRows.edge_sum(false, 3) [equality, right ≤ left]
  ⟨[(99, -1), (103, -1), (107, -1), (111, -1), (115, -1), (119, -1), (123, -1), (127, -1), (131, -1), (135, -1), (139, -1), (143, -1), (147, -1), (151, -1), (155, -1), (159, -1), (224, 1)], 0⟩,
  -- 8 matrix[6] upper · Q9ProfileRows.edge_sum(false, 3) [equality, left ≤ right]
  ⟨[(99, 1), (103, 1), (107, 1), (111, 1), (115, 1), (119, 1), (123, 1), (127, 1), (131, 1), (135, 1), (139, 1), (143, 1), (147, 1), (151, 1), (155, 1), (159, 1), (224, -1)], 0⟩,
  -- 9 matrix[7] upper · Q9ProfileRows.chosen_degree(false, 0) [equality, left ≤ right]
  ⟨[(0, 3), (64, -1), (96, -1), (97, -1), (98, -1), (99, -1)], 0⟩,
  -- 10 matrix[8] lower · Q9ProfileRows.opposite_degree(false, 0) [equality, right ≤ left]
  ⟨[(32, -3), (64, 1), (100, 1), (105, 1), (114, 1), (131, 1)], 0⟩,
  -- 11 matrix[10] upper · Q9ProfileRows.edge_target(false, 0, 0)
  ⟨[(33, -1), (96, 1)], 0⟩,
  -- 12 matrix[14] upper · Q9ProfileRows.edge_target(false, 0, 1)
  ⟨[(34, -1), (97, 1)], 0⟩,
  -- 13 matrix[18] upper · Q9ProfileRows.edge_target(false, 0, 2)
  ⟨[(36, -1), (98, 1)], 0⟩,
  -- 14 matrix[22] upper · Q9ProfileRows.edge_target(false, 0, 3)
  ⟨[(40, -1), (99, 1)], 0⟩,
  -- 15 matrix[25] lower · Q9ProfileRows.chosen_degree(false, 1) [equality, right ≤ left]
  ⟨[(1, -3), (65, 1), (100, 1), (101, 1), (102, 1), (103, 1)], 0⟩,
  -- 16 matrix[25] upper · Q9ProfileRows.chosen_degree(false, 1) [equality, left ≤ right]
  ⟨[(1, 3), (65, -1), (100, -1), (101, -1), (102, -1), (103, -1)], 0⟩,
  -- 17 matrix[26] lower · Q9ProfileRows.opposite_degree(false, 1) [equality, right ≤ left]
  ⟨[(33, -3), (65, 1), (96, 1), (109, 1), (118, 1), (135, 1)], 0⟩,
  -- 18 matrix[26] upper · Q9ProfileRows.opposite_degree(false, 1) [equality, left ≤ right]
  ⟨[(33, 3), (65, -1), (96, -1), (109, -1), (118, -1), (135, -1)], 0⟩,
  -- 19 matrix[27] upper · Q9ProfileRows.edge_source(false, 1, 0)
  ⟨[(1, -1), (100, 1)], 0⟩,
  -- 20 matrix[32] upper · Q9ProfileRows.edge_target(false, 1, 1)
  ⟨[(35, -1), (101, 1)], 0⟩,
  -- 21 matrix[36] upper · Q9ProfileRows.edge_target(false, 1, 2)
  ⟨[(37, -1), (102, 1)], 0⟩,
  -- 22 matrix[39] upper · Q9ProfileRows.edge_source(false, 1, 3)
  ⟨[(1, -1), (103, 1)], 0⟩,
  -- 23 matrix[43] lower · Q9ProfileRows.chosen_degree(false, 2) [equality, right ≤ left]
  ⟨[(2, -3), (66, 1), (104, 1), (105, 1), (106, 1), (107, 1)], 0⟩,
  -- 24 matrix[43] upper · Q9ProfileRows.chosen_degree(false, 2) [equality, left ≤ right]
  ⟨[(2, 3), (66, -1), (104, -1), (105, -1), (106, -1), (107, -1)], 0⟩,
  -- 25 matrix[44] lower · Q9ProfileRows.opposite_degree(false, 2) [equality, right ≤ left]
  ⟨[(34, -3), (66, 1), (97, 1), (108, 1), (122, 1), (139, 1)], 0⟩,
  -- 26 matrix[44] upper · Q9ProfileRows.opposite_degree(false, 2) [equality, left ≤ right]
  ⟨[(34, 3), (66, -1), (97, -1), (108, -1), (122, -1), (139, -1)], 0⟩,
  -- 27 matrix[46] upper · Q9ProfileRows.edge_target(false, 2, 0)
  ⟨[(35, -1), (104, 1)], 0⟩,
  -- 28 matrix[49] upper · Q9ProfileRows.edge_source(false, 2, 1)
  ⟨[(2, -1), (105, 1)], 0⟩,
  -- 29 matrix[58] upper · Q9ProfileRows.edge_target(false, 2, 3)
  ⟨[(42, -1), (107, 1)], 0⟩,
  -- 30 matrix[61] lower · Q9ProfileRows.chosen_degree(false, 3) [equality, right ≤ left]
  ⟨[(3, -3), (67, 1), (108, 1), (109, 1), (110, 1), (111, 1)], 0⟩,
  -- 31 matrix[62] lower · Q9ProfileRows.opposite_degree(false, 3) [equality, right ≤ left]
  ⟨[(35, -3), (67, 1), (101, 1), (104, 1), (126, 1), (143, 1)], 0⟩,
  -- 32 matrix[62] upper · Q9ProfileRows.opposite_degree(false, 3) [equality, left ≤ right]
  ⟨[(35, 3), (67, -1), (101, -1), (104, -1), (126, -1), (143, -1)], 0⟩,
  -- 33 matrix[63] upper · Q9ProfileRows.edge_source(false, 3, 0)
  ⟨[(3, -1), (108, 1)], 0⟩,
  -- 34 matrix[67] upper · Q9ProfileRows.edge_source(false, 3, 1)
  ⟨[(3, -1), (109, 1)], 0⟩,
  -- 35 matrix[71] upper · Q9ProfileRows.edge_source(false, 3, 2)
  ⟨[(3, -1), (110, 1)], 0⟩,
  -- 36 matrix[75] upper · Q9ProfileRows.edge_source(false, 3, 3)
  ⟨[(3, -1), (111, 1)], 0⟩,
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
  -- 42 matrix[89] upper · Q9ProfileRows.edge_source(false, 4, 2)
  ⟨[(4, -1), (114, 1)], 0⟩,
  -- 43 matrix[93] upper · Q9ProfileRows.edge_source(false, 4, 3)
  ⟨[(4, -1), (115, 1)], 0⟩,
  -- 44 matrix[94] upper · Q9ProfileRows.edge_target(false, 4, 3)
  ⟨[(44, -1), (115, 1)], 0⟩,
  -- 45 matrix[97] lower · Q9ProfileRows.chosen_degree(false, 5) [equality, right ≤ left]
  ⟨[(5, -3), (69, 1), (116, 1), (117, 1), (118, 1), (119, 1)], 0⟩,
  -- 46 matrix[98] lower · Q9ProfileRows.opposite_degree(false, 5) [equality, right ≤ left]
  ⟨[(37, -3), (69, 1), (102, 1), (112, 1), (125, 1), (151, 1)], 0⟩,
  -- 47 matrix[98] upper · Q9ProfileRows.opposite_degree(false, 5) [equality, left ≤ right]
  ⟨[(37, 3), (69, -1), (102, -1), (112, -1), (125, -1), (151, -1)], 0⟩,
  -- 48 matrix[99] upper · Q9ProfileRows.edge_source(false, 5, 0)
  ⟨[(5, -1), (116, 1)], 0⟩,
  -- 49 matrix[103] upper · Q9ProfileRows.edge_source(false, 5, 1)
  ⟨[(5, -1), (117, 1)], 0⟩,
  -- 50 matrix[107] upper · Q9ProfileRows.edge_source(false, 5, 2)
  ⟨[(5, -1), (118, 1)], 0⟩,
  -- 51 matrix[111] upper · Q9ProfileRows.edge_source(false, 5, 3)
  ⟨[(5, -1), (119, 1)], 0⟩,
  -- 52 matrix[115] upper · Q9ProfileRows.chosen_degree(false, 6) [equality, left ≤ right]
  ⟨[(6, 3), (70, -1), (120, -1), (121, -1), (122, -1), (123, -1)], 0⟩,
  -- 53 matrix[116] lower · Q9ProfileRows.opposite_degree(false, 6) [equality, right ≤ left]
  ⟨[(38, -3), (70, 1), (106, 1), (113, 1), (124, 1), (155, 1)], 0⟩,
  -- 54 matrix[118] upper · Q9ProfileRows.edge_target(false, 6, 0)
  ⟨[(39, -1), (120, 1)], 0⟩,
  -- 55 matrix[122] upper · Q9ProfileRows.edge_target(false, 6, 1)
  ⟨[(36, -1), (121, 1)], 0⟩,
  -- 56 matrix[126] upper · Q9ProfileRows.edge_target(false, 6, 2)
  ⟨[(34, -1), (122, 1)], 0⟩,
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
  -- 70 matrix[158] upper · Q9ProfileRows.edge_target(false, 8, 1)
  ⟨[(42, -1), (129, 1)], 0⟩,
  -- 71 matrix[162] upper · Q9ProfileRows.edge_target(false, 8, 2)
  ⟨[(44, -1), (130, 1)], 0⟩,
  -- 72 matrix[165] upper · Q9ProfileRows.edge_source(false, 8, 3)
  ⟨[(8, -1), (131, 1)], 0⟩,
  -- 73 matrix[169] upper · Q9ProfileRows.chosen_degree(false, 9) [equality, left ≤ right]
  ⟨[(9, 3), (73, -1), (132, -1), (133, -1), (134, -1), (135, -1)], 0⟩,
  -- 74 matrix[170] lower · Q9ProfileRows.opposite_degree(false, 9) [equality, right ≤ left]
  ⟨[(41, -3), (73, 1), (103, 1), (128, 1), (141, 1), (150, 1)], 0⟩,
  -- 75 matrix[172] upper · Q9ProfileRows.edge_target(false, 9, 0)
  ⟨[(40, -1), (132, 1)], 0⟩,
  -- 76 matrix[176] upper · Q9ProfileRows.edge_target(false, 9, 1)
  ⟨[(43, -1), (133, 1)], 0⟩,
  -- 77 matrix[180] upper · Q9ProfileRows.edge_target(false, 9, 2)
  ⟨[(45, -1), (134, 1)], 0⟩,
  -- 78 matrix[184] upper · Q9ProfileRows.edge_target(false, 9, 3)
  ⟨[(33, -1), (135, 1)], 0⟩,
  -- 79 matrix[187] lower · Q9ProfileRows.chosen_degree(false, 10) [equality, right ≤ left]
  ⟨[(10, -3), (74, 1), (136, 1), (137, 1), (138, 1), (139, 1)], 0⟩,
  -- 80 matrix[188] lower · Q9ProfileRows.opposite_degree(false, 10) [equality, right ≤ left]
  ⟨[(42, -3), (74, 1), (107, 1), (129, 1), (140, 1), (154, 1)], 0⟩,
  -- 81 matrix[189] upper · Q9ProfileRows.edge_source(false, 10, 0)
  ⟨[(10, -1), (136, 1)], 0⟩,
  -- 82 matrix[193] upper · Q9ProfileRows.edge_source(false, 10, 1)
  ⟨[(10, -1), (137, 1)], 0⟩,
  -- 83 matrix[197] upper · Q9ProfileRows.edge_source(false, 10, 2)
  ⟨[(10, -1), (138, 1)], 0⟩,
  -- 84 matrix[201] upper · Q9ProfileRows.edge_source(false, 10, 3)
  ⟨[(10, -1), (139, 1)], 0⟩,
  -- 85 matrix[205] lower · Q9ProfileRows.chosen_degree(false, 11) [equality, right ≤ left]
  ⟨[(11, -3), (75, 1), (140, 1), (141, 1), (142, 1), (143, 1)], 0⟩,
  -- 86 matrix[205] upper · Q9ProfileRows.chosen_degree(false, 11) [equality, left ≤ right]
  ⟨[(11, 3), (75, -1), (140, -1), (141, -1), (142, -1), (143, -1)], 0⟩,
  -- 87 matrix[206] upper · Q9ProfileRows.opposite_degree(false, 11) [equality, left ≤ right]
  ⟨[(43, 3), (75, -1), (111, -1), (133, -1), (136, -1), (158, -1)], 0⟩,
  -- 88 matrix[208] upper · Q9ProfileRows.edge_target(false, 11, 0)
  ⟨[(42, -1), (140, 1)], 0⟩,
  -- 89 matrix[216] upper · Q9ProfileRows.edge_target(false, 11, 2)
  ⟨[(47, -1), (142, 1)], 0⟩,
  -- 90 matrix[220] upper · Q9ProfileRows.edge_target(false, 11, 3)
  ⟨[(35, -1), (143, 1)], 0⟩,
  -- 91 matrix[223] lower · Q9ProfileRows.chosen_degree(false, 12) [equality, right ≤ left]
  ⟨[(12, -3), (76, 1), (144, 1), (145, 1), (146, 1), (147, 1)], 0⟩,
  -- 92 matrix[224] lower · Q9ProfileRows.opposite_degree(false, 12) [equality, right ≤ left]
  ⟨[(44, -3), (76, 1), (115, 1), (130, 1), (148, 1), (153, 1)], 0⟩,
  -- 93 matrix[224] upper · Q9ProfileRows.opposite_degree(false, 12) [equality, left ≤ right]
  ⟨[(44, 3), (76, -1), (115, -1), (130, -1), (148, -1), (153, -1)], 0⟩,
  -- 94 matrix[225] upper · Q9ProfileRows.edge_source(false, 12, 0)
  ⟨[(12, -1), (144, 1)], 0⟩,
  -- 95 matrix[229] upper · Q9ProfileRows.edge_source(false, 12, 1)
  ⟨[(12, -1), (145, 1)], 0⟩,
  -- 96 matrix[233] upper · Q9ProfileRows.edge_source(false, 12, 2)
  ⟨[(12, -1), (146, 1)], 0⟩,
  -- 97 matrix[237] upper · Q9ProfileRows.edge_source(false, 12, 3)
  ⟨[(12, -1), (147, 1)], 0⟩,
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
  -- 103 matrix[248] upper · Q9ProfileRows.edge_target(false, 13, 1)
  ⟨[(47, -1), (149, 1)], 0⟩,
  -- 104 matrix[251] upper · Q9ProfileRows.edge_source(false, 13, 2)
  ⟨[(13, -1), (150, 1)], 0⟩,
  -- 105 matrix[256] upper · Q9ProfileRows.edge_target(false, 13, 3)
  ⟨[(37, -1), (151, 1)], 0⟩,
  -- 106 matrix[259] upper · Q9ProfileRows.chosen_degree(false, 14) [equality, left ≤ right]
  ⟨[(14, 3), (78, -1), (152, -1), (153, -1), (154, -1), (155, -1)], 0⟩,
  -- 107 matrix[260] lower · Q9ProfileRows.opposite_degree(false, 14) [equality, right ≤ left]
  ⟨[(46, -3), (78, 1), (123, 1), (138, 1), (145, 1), (156, 1)], 0⟩,
  -- 108 matrix[260] upper · Q9ProfileRows.opposite_degree(false, 14) [equality, left ≤ right]
  ⟨[(46, 3), (78, -1), (123, -1), (138, -1), (145, -1), (156, -1)], 0⟩,
  -- 109 matrix[262] upper · Q9ProfileRows.edge_target(false, 14, 0)
  ⟨[(47, -1), (152, 1)], 0⟩,
  -- 110 matrix[266] upper · Q9ProfileRows.edge_target(false, 14, 1)
  ⟨[(44, -1), (153, 1)], 0⟩,
  -- 111 matrix[270] upper · Q9ProfileRows.edge_target(false, 14, 2)
  ⟨[(42, -1), (154, 1)], 0⟩,
  -- 112 matrix[273] upper · Q9ProfileRows.edge_source(false, 14, 3)
  ⟨[(14, -1), (155, 1)], 0⟩,
  -- 113 matrix[277] lower · Q9ProfileRows.chosen_degree(false, 15) [equality, right ≤ left]
  ⟨[(15, -3), (79, 1), (156, 1), (157, 1), (158, 1), (159, 1)], 0⟩,
  -- 114 matrix[277] upper · Q9ProfileRows.chosen_degree(false, 15) [equality, left ≤ right]
  ⟨[(15, 3), (79, -1), (156, -1), (157, -1), (158, -1), (159, -1)], 0⟩,
  -- 115 matrix[278] lower · Q9ProfileRows.opposite_degree(false, 15) [equality, right ≤ left]
  ⟨[(47, -3), (79, 1), (127, 1), (142, 1), (149, 1), (152, 1)], 0⟩,
  -- 116 matrix[279] upper · Q9ProfileRows.edge_source(false, 15, 0)
  ⟨[(15, -1), (156, 1)], 0⟩,
  -- 117 matrix[283] upper · Q9ProfileRows.edge_source(false, 15, 1)
  ⟨[(15, -1), (157, 1)], 0⟩,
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
  -- 125 matrix[300] upper · Q9ProfileRows.edge_sum(true, 2) [equality, left ≤ right]
  ⟨[(162, 1), (166, 1), (170, 1), (174, 1), (178, 1), (182, 1), (186, 1), (190, 1), (194, 1), (198, 1), (202, 1), (206, 1), (210, 1), (214, 1), (218, 1), (222, 1), (225, -1)], 0⟩,
  -- 126 matrix[302] lower · Q9ProfileRows.chosen_degree(true, 0) [equality, right ≤ left]
  ⟨[(16, -3), (80, 1), (160, 1), (161, 1), (162, 1), (163, 1)], 0⟩,
  -- 127 matrix[303] upper · Q9ProfileRows.opposite_degree(true, 0) [equality, left ≤ right]
  ⟨[(48, 3), (80, -1), (164, -1), (169, -1), (178, -1), (195, -1)], 0⟩,
  -- 128 matrix[308] upper · Q9ProfileRows.edge_source(true, 0, 1)
  ⟨[(16, -1), (161, 1)], 0⟩,
  -- 129 matrix[312] upper · Q9ProfileRows.edge_source(true, 0, 2)
  ⟨[(16, -1), (162, 1)], 0⟩,
  -- 130 matrix[320] lower · Q9ProfileRows.chosen_degree(true, 1) [equality, right ≤ left]
  ⟨[(17, -3), (81, 1), (164, 1), (165, 1), (166, 1), (167, 1)], 0⟩,
  -- 131 matrix[321] lower · Q9ProfileRows.opposite_degree(true, 1) [equality, right ≤ left]
  ⟨[(49, -3), (81, 1), (160, 1), (173, 1), (182, 1), (199, 1)], 0⟩,
  -- 132 matrix[321] upper · Q9ProfileRows.opposite_degree(true, 1) [equality, left ≤ right]
  ⟨[(49, 3), (81, -1), (160, -1), (173, -1), (182, -1), (199, -1)], 0⟩,
  -- 133 matrix[322] upper · Q9ProfileRows.edge_source(true, 1, 0)
  ⟨[(17, -1), (164, 1)], 0⟩,
  -- 134 matrix[323] upper · Q9ProfileRows.edge_target(true, 1, 0)
  ⟨[(48, -1), (164, 1)], 0⟩,
  -- 135 matrix[338] lower · Q9ProfileRows.chosen_degree(true, 2) [equality, right ≤ left]
  ⟨[(18, -3), (82, 1), (168, 1), (169, 1), (170, 1), (171, 1)], 0⟩,
  -- 136 matrix[338] upper · Q9ProfileRows.chosen_degree(true, 2) [equality, left ≤ right]
  ⟨[(18, 3), (82, -1), (168, -1), (169, -1), (170, -1), (171, -1)], 0⟩,
  -- 137 matrix[339] lower · Q9ProfileRows.opposite_degree(true, 2) [equality, right ≤ left]
  ⟨[(50, -3), (82, 1), (161, 1), (172, 1), (186, 1), (203, 1)], 0⟩,
  -- 138 matrix[339] upper · Q9ProfileRows.opposite_degree(true, 2) [equality, left ≤ right]
  ⟨[(50, 3), (82, -1), (161, -1), (172, -1), (186, -1), (203, -1)], 0⟩,
  -- 139 matrix[345] upper · Q9ProfileRows.edge_target(true, 2, 1)
  ⟨[(48, -1), (169, 1)], 0⟩,
  -- 140 matrix[349] upper · Q9ProfileRows.edge_target(true, 2, 2)
  ⟨[(54, -1), (170, 1)], 0⟩,
  -- 141 matrix[356] upper · Q9ProfileRows.chosen_degree(true, 3) [equality, left ≤ right]
  ⟨[(19, 3), (83, -1), (172, -1), (173, -1), (174, -1), (175, -1)], 0⟩,
  -- 142 matrix[357] lower · Q9ProfileRows.opposite_degree(true, 3) [equality, right ≤ left]
  ⟨[(51, -3), (83, 1), (165, 1), (168, 1), (190, 1), (207, 1)], 0⟩,
  -- 143 matrix[357] upper · Q9ProfileRows.opposite_degree(true, 3) [equality, left ≤ right]
  ⟨[(51, 3), (83, -1), (165, -1), (168, -1), (190, -1), (207, -1)], 0⟩,
  -- 144 matrix[359] upper · Q9ProfileRows.edge_target(true, 3, 0)
  ⟨[(50, -1), (172, 1)], 0⟩,
  -- 145 matrix[363] upper · Q9ProfileRows.edge_target(true, 3, 1)
  ⟨[(49, -1), (173, 1)], 0⟩,
  -- 146 matrix[367] upper · Q9ProfileRows.edge_target(true, 3, 2)
  ⟨[(55, -1), (174, 1)], 0⟩,
  -- 147 matrix[371] upper · Q9ProfileRows.edge_target(true, 3, 3)
  ⟨[(59, -1), (175, 1)], 0⟩,
  -- 148 matrix[374] lower · Q9ProfileRows.chosen_degree(true, 4) [equality, right ≤ left]
  ⟨[(20, -3), (84, 1), (176, 1), (177, 1), (178, 1), (179, 1)], 0⟩,
  -- 149 matrix[374] upper · Q9ProfileRows.chosen_degree(true, 4) [equality, left ≤ right]
  ⟨[(20, 3), (84, -1), (176, -1), (177, -1), (178, -1), (179, -1)], 0⟩,
  -- 150 matrix[375] lower · Q9ProfileRows.opposite_degree(true, 4) [equality, right ≤ left]
  ⟨[(52, -3), (84, 1), (162, 1), (180, 1), (185, 1), (211, 1)], 0⟩,
  -- 151 matrix[375] upper · Q9ProfileRows.opposite_degree(true, 4) [equality, left ≤ right]
  ⟨[(52, 3), (84, -1), (162, -1), (180, -1), (185, -1), (211, -1)], 0⟩,
  -- 152 matrix[381] upper · Q9ProfileRows.edge_target(true, 4, 1)
  ⟨[(54, -1), (177, 1)], 0⟩,
  -- 153 matrix[385] upper · Q9ProfileRows.edge_target(true, 4, 2)
  ⟨[(48, -1), (178, 1)], 0⟩,
  -- 154 matrix[392] upper · Q9ProfileRows.chosen_degree(true, 5) [equality, left ≤ right]
  ⟨[(21, 3), (85, -1), (180, -1), (181, -1), (182, -1), (183, -1)], 0⟩,
  -- 155 matrix[393] lower · Q9ProfileRows.opposite_degree(true, 5) [equality, right ≤ left]
  ⟨[(53, -3), (85, 1), (166, 1), (176, 1), (189, 1), (215, 1)], 0⟩,
  -- 156 matrix[393] upper · Q9ProfileRows.opposite_degree(true, 5) [equality, left ≤ right]
  ⟨[(53, 3), (85, -1), (166, -1), (176, -1), (189, -1), (215, -1)], 0⟩,
  -- 157 matrix[395] upper · Q9ProfileRows.edge_target(true, 5, 0)
  ⟨[(52, -1), (180, 1)], 0⟩,
  -- 158 matrix[399] upper · Q9ProfileRows.edge_target(true, 5, 1)
  ⟨[(55, -1), (181, 1)], 0⟩,
  -- 159 matrix[403] upper · Q9ProfileRows.edge_target(true, 5, 2)
  ⟨[(49, -1), (182, 1)], 0⟩,
  -- 160 matrix[410] lower · Q9ProfileRows.chosen_degree(true, 6) [equality, right ≤ left]
  ⟨[(22, -3), (86, 1), (184, 1), (185, 1), (186, 1), (187, 1)], 0⟩,
  -- 161 matrix[411] upper · Q9ProfileRows.opposite_degree(true, 6) [equality, left ≤ right]
  ⟨[(54, 3), (86, -1), (170, -1), (177, -1), (188, -1), (219, -1)], 0⟩,
  -- 162 matrix[416] upper · Q9ProfileRows.edge_source(true, 6, 1)
  ⟨[(22, -1), (185, 1)], 0⟩,
  -- 163 matrix[420] upper · Q9ProfileRows.edge_source(true, 6, 2)
  ⟨[(22, -1), (186, 1)], 0⟩,
  -- 164 matrix[428] lower · Q9ProfileRows.chosen_degree(true, 7) [equality, right ≤ left]
  ⟨[(23, -3), (87, 1), (188, 1), (189, 1), (190, 1), (191, 1)], 0⟩,
  -- 165 matrix[429] lower · Q9ProfileRows.opposite_degree(true, 7) [equality, right ≤ left]
  ⟨[(55, -3), (87, 1), (174, 1), (181, 1), (184, 1), (223, 1)], 0⟩,
  -- 166 matrix[430] upper · Q9ProfileRows.edge_source(true, 7, 0)
  ⟨[(23, -1), (188, 1)], 0⟩,
  -- 167 matrix[431] upper · Q9ProfileRows.edge_target(true, 7, 0)
  ⟨[(54, -1), (188, 1)], 0⟩,
  -- 168 matrix[446] lower · Q9ProfileRows.chosen_degree(true, 8) [equality, right ≤ left]
  ⟨[(24, -3), (88, 1), (192, 1), (193, 1), (194, 1), (195, 1)], 0⟩,
  -- 169 matrix[447] lower · Q9ProfileRows.opposite_degree(true, 8) [equality, right ≤ left]
  ⟨[(56, -3), (88, 1), (163, 1), (196, 1), (201, 1), (210, 1)], 0⟩,
  -- 170 matrix[447] upper · Q9ProfileRows.opposite_degree(true, 8) [equality, left ≤ right]
  ⟨[(56, 3), (88, -1), (163, -1), (196, -1), (201, -1), (210, -1)], 0⟩,
  -- 171 matrix[460] upper · Q9ProfileRows.edge_source(true, 8, 3)
  ⟨[(24, -1), (195, 1)], 0⟩,
  -- 172 matrix[461] upper · Q9ProfileRows.edge_target(true, 8, 3)
  ⟨[(48, -1), (195, 1)], 0⟩,
  -- 173 matrix[464] lower · Q9ProfileRows.chosen_degree(true, 9) [equality, right ≤ left]
  ⟨[(25, -3), (89, 1), (196, 1), (197, 1), (198, 1), (199, 1)], 0⟩,
  -- 174 matrix[465] upper · Q9ProfileRows.opposite_degree(true, 9) [equality, left ≤ right]
  ⟨[(57, 3), (89, -1), (167, -1), (192, -1), (205, -1), (214, -1)], 0⟩,
  -- 175 matrix[466] upper · Q9ProfileRows.edge_source(true, 9, 0)
  ⟨[(25, -1), (196, 1)], 0⟩,
  -- 176 matrix[478] upper · Q9ProfileRows.edge_source(true, 9, 3)
  ⟨[(25, -1), (199, 1)], 0⟩,
  -- 177 matrix[482] upper · Q9ProfileRows.chosen_degree(true, 10) [equality, left ≤ right]
  ⟨[(26, 3), (90, -1), (200, -1), (201, -1), (202, -1), (203, -1)], 0⟩,
  -- 178 matrix[483] lower · Q9ProfileRows.opposite_degree(true, 10) [equality, right ≤ left]
  ⟨[(58, -3), (90, 1), (171, 1), (193, 1), (204, 1), (218, 1)], 0⟩,
  -- 179 matrix[483] upper · Q9ProfileRows.opposite_degree(true, 10) [equality, left ≤ right]
  ⟨[(58, 3), (90, -1), (171, -1), (193, -1), (204, -1), (218, -1)], 0⟩,
  -- 180 matrix[485] upper · Q9ProfileRows.edge_target(true, 10, 0)
  ⟨[(59, -1), (200, 1)], 0⟩,
  -- 181 matrix[489] upper · Q9ProfileRows.edge_target(true, 10, 1)
  ⟨[(56, -1), (201, 1)], 0⟩,
  -- 182 matrix[493] upper · Q9ProfileRows.edge_target(true, 10, 2)
  ⟨[(62, -1), (202, 1)], 0⟩,
  -- 183 matrix[497] upper · Q9ProfileRows.edge_target(true, 10, 3)
  ⟨[(50, -1), (203, 1)], 0⟩,
  -- 184 matrix[500] lower · Q9ProfileRows.chosen_degree(true, 11) [equality, right ≤ left]
  ⟨[(27, -3), (91, 1), (204, 1), (205, 1), (206, 1), (207, 1)], 0⟩,
  -- 185 matrix[500] upper · Q9ProfileRows.chosen_degree(true, 11) [equality, left ≤ right]
  ⟨[(27, 3), (91, -1), (204, -1), (205, -1), (206, -1), (207, -1)], 0⟩,
  -- 186 matrix[501] lower · Q9ProfileRows.opposite_degree(true, 11) [equality, right ≤ left]
  ⟨[(59, -3), (91, 1), (175, 1), (197, 1), (200, 1), (222, 1)], 0⟩,
  -- 187 matrix[507] upper · Q9ProfileRows.edge_target(true, 11, 1)
  ⟨[(57, -1), (205, 1)], 0⟩,
  -- 188 matrix[510] upper · Q9ProfileRows.edge_source(true, 11, 2)
  ⟨[(27, -1), (206, 1)], 0⟩,
  -- 189 matrix[518] upper · Q9ProfileRows.chosen_degree(true, 12) [equality, left ≤ right]
  ⟨[(28, 3), (92, -1), (208, -1), (209, -1), (210, -1), (211, -1)], 0⟩,
  -- 190 matrix[519] lower · Q9ProfileRows.opposite_degree(true, 12) [equality, right ≤ left]
  ⟨[(60, -3), (92, 1), (179, 1), (194, 1), (212, 1), (217, 1)], 0⟩,
  -- 191 matrix[525] upper · Q9ProfileRows.edge_target(true, 12, 1)
  ⟨[(62, -1), (209, 1)], 0⟩,
  -- 192 matrix[529] upper · Q9ProfileRows.edge_target(true, 12, 2)
  ⟨[(56, -1), (210, 1)], 0⟩,
  -- 193 matrix[533] upper · Q9ProfileRows.edge_target(true, 12, 3)
  ⟨[(52, -1), (211, 1)], 0⟩,
  -- 194 matrix[536] lower · Q9ProfileRows.chosen_degree(true, 13) [equality, right ≤ left]
  ⟨[(29, -3), (93, 1), (212, 1), (213, 1), (214, 1), (215, 1)], 0⟩,
  -- 195 matrix[536] upper · Q9ProfileRows.chosen_degree(true, 13) [equality, left ≤ right]
  ⟨[(29, 3), (93, -1), (212, -1), (213, -1), (214, -1), (215, -1)], 0⟩,
  -- 196 matrix[537] lower · Q9ProfileRows.opposite_degree(true, 13) [equality, right ≤ left]
  ⟨[(61, -3), (93, 1), (183, 1), (198, 1), (208, 1), (221, 1)], 0⟩,
  -- 197 matrix[542] upper · Q9ProfileRows.edge_source(true, 13, 1)
  ⟨[(29, -1), (213, 1)], 0⟩,
  -- 198 matrix[547] upper · Q9ProfileRows.edge_target(true, 13, 2)
  ⟨[(57, -1), (214, 1)], 0⟩,
  -- 199 matrix[554] lower · Q9ProfileRows.chosen_degree(true, 14) [equality, right ≤ left]
  ⟨[(30, -3), (94, 1), (216, 1), (217, 1), (218, 1), (219, 1)], 0⟩,
  -- 200 matrix[554] upper · Q9ProfileRows.chosen_degree(true, 14) [equality, left ≤ right]
  ⟨[(30, 3), (94, -1), (216, -1), (217, -1), (218, -1), (219, -1)], 0⟩,
  -- 201 matrix[555] lower · Q9ProfileRows.opposite_degree(true, 14) [equality, right ≤ left]
  ⟨[(62, -3), (94, 1), (187, 1), (202, 1), (209, 1), (220, 1)], 0⟩,
  -- 202 matrix[568] upper · Q9ProfileRows.edge_source(true, 14, 3)
  ⟨[(30, -1), (219, 1)], 0⟩,
  -- 203 matrix[569] upper · Q9ProfileRows.edge_target(true, 14, 3)
  ⟨[(54, -1), (219, 1)], 0⟩,
  -- 204 matrix[572] upper · Q9ProfileRows.chosen_degree(true, 15) [equality, left ≤ right]
  ⟨[(31, 3), (95, -1), (220, -1), (221, -1), (222, -1), (223, -1)], 0⟩,
  -- 205 matrix[573] lower · Q9ProfileRows.opposite_degree(true, 15) [equality, right ≤ left]
  ⟨[(63, -3), (95, 1), (191, 1), (206, 1), (213, 1), (216, 1)], 0⟩,
  -- 206 matrix[573] upper · Q9ProfileRows.opposite_degree(true, 15) [equality, left ≤ right]
  ⟨[(63, 3), (95, -1), (191, -1), (206, -1), (213, -1), (216, -1)], 0⟩,
  -- 207 matrix[590] lower · Q9ProfileRows.direction_sum() [equality, right ≤ left]
  ⟨[(224, -1), (225, -1)], -43⟩,
  -- 208 matrix[591] upper · Q9ProfileRows.total_cap(0)
  ⟨[(0, 1), (16, 1), (32, 1), (48, 1)], 17⟩,
  -- 209 matrix[595] upper · Q9ProfileRows.mixed_one_hot(1) [equality, left ≤ right]
  ⟨[(226, 1), (227, 1), (228, 1), (229, 1), (230, 1), (231, 1), (232, 1), (233, 1), (234, 1), (235, 1)], 1⟩,
  -- 210 matrix[596] upper · Q9ProfileRows.mixed_chosen(false, 1) [equality, left ≤ right]
  ⟨[(1, 1), (226, -1), (227, -1), (228, -1), (229, -1), (230, -1), (231, -2), (232, -2), (233, -3), (234, -4), (235, -5)], 0⟩,
  -- 211 matrix[597] upper · Q9ProfileRows.mixed_chosen(true, 1) [equality, left ≤ right]
  ⟨[(17, 1), (226, -1), (227, -2), (228, -3), (229, -4), (230, -5), (231, -1), (232, -2), (233, -1), (234, -1), (235, -1)], 0⟩,
  -- 212 matrix[598] upper · Q9ProfileRows.mixed_opposite_cap(1)
  ⟨[(33, 1), (49, 1), (226, -15), (227, -14), (228, -13), (229, -11), (230, -9), (231, -14), (232, -13), (233, -13), (234, -11), (235, -9)], 0⟩,
  -- 213 matrix[600] upper · Q9ProfileRows.mixed_one_hot(2) [equality, left ≤ right]
  ⟨[(236, 1), (237, 1), (238, 1), (239, 1), (240, 1), (241, 1), (242, 1), (243, 1), (244, 1), (245, 1)], 1⟩,
  -- 214 matrix[601] upper · Q9ProfileRows.mixed_chosen(false, 2) [equality, left ≤ right]
  ⟨[(2, 1), (236, -1), (237, -1), (238, -1), (239, -1), (240, -1), (241, -2), (242, -2), (243, -3), (244, -4), (245, -5)], 0⟩,
  -- 215 matrix[602] upper · Q9ProfileRows.mixed_chosen(true, 2) [equality, left ≤ right]
  ⟨[(18, 1), (236, -1), (237, -2), (238, -3), (239, -4), (240, -5), (241, -1), (242, -2), (243, -1), (244, -1), (245, -1)], 0⟩,
  -- 216 matrix[603] upper · Q9ProfileRows.mixed_opposite_cap(2)
  ⟨[(34, 1), (50, 1), (236, -15), (237, -14), (238, -13), (239, -11), (240, -9), (241, -14), (242, -13), (243, -13), (244, -11), (245, -9)], 0⟩,
  -- 217 matrix[604] upper · Q9ProfileRows.total_cap(3)
  ⟨[(3, 1), (19, 1), (35, 1), (51, 1)], 17⟩,
  -- 218 matrix[608] upper · Q9ProfileRows.mixed_one_hot(4) [equality, left ≤ right]
  ⟨[(246, 1), (247, 1), (248, 1), (249, 1), (250, 1), (251, 1), (252, 1), (253, 1), (254, 1), (255, 1)], 1⟩,
  -- 219 matrix[609] upper · Q9ProfileRows.mixed_chosen(false, 4) [equality, left ≤ right]
  ⟨[(4, 1), (246, -1), (247, -1), (248, -1), (249, -1), (250, -1), (251, -2), (252, -2), (253, -3), (254, -4), (255, -5)], 0⟩,
  -- 220 matrix[610] upper · Q9ProfileRows.mixed_chosen(true, 4) [equality, left ≤ right]
  ⟨[(20, 1), (246, -1), (247, -2), (248, -3), (249, -4), (250, -5), (251, -1), (252, -2), (253, -1), (254, -1), (255, -1)], 0⟩,
  -- 221 matrix[611] upper · Q9ProfileRows.mixed_opposite_cap(4)
  ⟨[(36, 1), (52, 1), (246, -15), (247, -14), (248, -13), (249, -11), (250, -9), (251, -14), (252, -13), (253, -13), (254, -11), (255, -9)], 0⟩,
  -- 222 matrix[612] upper · Q9ProfileRows.total_cap(5)
  ⟨[(5, 1), (21, 1), (37, 1), (53, 1)], 17⟩,
  -- 223 matrix[615] upper · Q9ProfileRows.total_cap(6)
  ⟨[(6, 1), (22, 1), (38, 1), (54, 1)], 17⟩,
  -- 224 matrix[619] upper · Q9ProfileRows.mixed_one_hot(7) [equality, left ≤ right]
  ⟨[(256, 1), (257, 1), (258, 1), (259, 1), (260, 1), (261, 1), (262, 1), (263, 1), (264, 1), (265, 1)], 1⟩,
  -- 225 matrix[620] upper · Q9ProfileRows.mixed_chosen(false, 7) [equality, left ≤ right]
  ⟨[(7, 1), (256, -1), (257, -1), (258, -1), (259, -1), (260, -1), (261, -2), (262, -2), (263, -3), (264, -4), (265, -5)], 0⟩,
  -- 226 matrix[621] upper · Q9ProfileRows.mixed_chosen(true, 7) [equality, left ≤ right]
  ⟨[(23, 1), (256, -1), (257, -2), (258, -3), (259, -4), (260, -5), (261, -1), (262, -2), (263, -1), (264, -1), (265, -1)], 0⟩,
  -- 227 matrix[622] upper · Q9ProfileRows.mixed_opposite_cap(7)
  ⟨[(39, 1), (55, 1), (256, -15), (257, -14), (258, -13), (259, -11), (260, -9), (261, -14), (262, -13), (263, -13), (264, -11), (265, -9)], 0⟩,
  -- 228 matrix[624] upper · Q9ProfileRows.mixed_one_hot(8) [equality, left ≤ right]
  ⟨[(266, 1), (267, 1), (268, 1), (269, 1), (270, 1), (271, 1), (272, 1), (273, 1), (274, 1), (275, 1)], 1⟩,
  -- 229 matrix[625] upper · Q9ProfileRows.mixed_chosen(false, 8) [equality, left ≤ right]
  ⟨[(8, 1), (266, -1), (267, -1), (268, -1), (269, -1), (270, -1), (271, -2), (272, -2), (273, -3), (274, -4), (275, -5)], 0⟩,
  -- 230 matrix[626] upper · Q9ProfileRows.mixed_chosen(true, 8) [equality, left ≤ right]
  ⟨[(24, 1), (266, -1), (267, -2), (268, -3), (269, -4), (270, -5), (271, -1), (272, -2), (273, -1), (274, -1), (275, -1)], 0⟩,
  -- 231 matrix[627] upper · Q9ProfileRows.mixed_opposite_cap(8)
  ⟨[(40, 1), (56, 1), (266, -15), (267, -14), (268, -13), (269, -11), (270, -9), (271, -14), (272, -13), (273, -13), (274, -11), (275, -9)], 0⟩,
  -- 232 matrix[628] upper · Q9ProfileRows.total_cap(9)
  ⟨[(9, 1), (25, 1), (41, 1), (57, 1)], 17⟩,
  -- 233 matrix[631] upper · Q9ProfileRows.total_cap(10)
  ⟨[(10, 1), (26, 1), (42, 1), (58, 1)], 17⟩,
  -- 234 matrix[635] upper · Q9ProfileRows.mixed_one_hot(11) [equality, left ≤ right]
  ⟨[(276, 1), (277, 1), (278, 1), (279, 1), (280, 1), (281, 1), (282, 1), (283, 1), (284, 1), (285, 1)], 1⟩,
  -- 235 matrix[636] upper · Q9ProfileRows.mixed_chosen(false, 11) [equality, left ≤ right]
  ⟨[(11, 1), (276, -1), (277, -1), (278, -1), (279, -1), (280, -1), (281, -2), (282, -2), (283, -3), (284, -4), (285, -5)], 0⟩,
  -- 236 matrix[637] upper · Q9ProfileRows.mixed_chosen(true, 11) [equality, left ≤ right]
  ⟨[(27, 1), (276, -1), (277, -2), (278, -3), (279, -4), (280, -5), (281, -1), (282, -2), (283, -1), (284, -1), (285, -1)], 0⟩,
  -- 237 matrix[638] upper · Q9ProfileRows.mixed_opposite_cap(11)
  ⟨[(43, 1), (59, 1), (276, -15), (277, -14), (278, -13), (279, -11), (280, -9), (281, -14), (282, -13), (283, -13), (284, -11), (285, -9)], 0⟩,
  -- 238 matrix[639] upper · Q9ProfileRows.total_cap(12)
  ⟨[(12, 1), (28, 1), (44, 1), (60, 1)], 17⟩,
  -- 239 matrix[643] upper · Q9ProfileRows.mixed_one_hot(13) [equality, left ≤ right]
  ⟨[(286, 1), (287, 1), (288, 1), (289, 1), (290, 1), (291, 1), (292, 1), (293, 1), (294, 1), (295, 1)], 1⟩,
  -- 240 matrix[644] upper · Q9ProfileRows.mixed_chosen(false, 13) [equality, left ≤ right]
  ⟨[(13, 1), (286, -1), (287, -1), (288, -1), (289, -1), (290, -1), (291, -2), (292, -2), (293, -3), (294, -4), (295, -5)], 0⟩,
  -- 241 matrix[645] upper · Q9ProfileRows.mixed_chosen(true, 13) [equality, left ≤ right]
  ⟨[(29, 1), (286, -1), (287, -2), (288, -3), (289, -4), (290, -5), (291, -1), (292, -2), (293, -1), (294, -1), (295, -1)], 0⟩,
  -- 242 matrix[646] upper · Q9ProfileRows.mixed_opposite_cap(13)
  ⟨[(45, 1), (61, 1), (286, -15), (287, -14), (288, -13), (289, -11), (290, -9), (291, -14), (292, -13), (293, -13), (294, -11), (295, -9)], 0⟩,
  -- 243 matrix[648] upper · Q9ProfileRows.mixed_one_hot(14) [equality, left ≤ right]
  ⟨[(296, 1), (297, 1), (298, 1), (299, 1), (300, 1), (301, 1), (302, 1), (303, 1), (304, 1), (305, 1)], 1⟩,
  -- 244 matrix[649] upper · Q9ProfileRows.mixed_chosen(false, 14) [equality, left ≤ right]
  ⟨[(14, 1), (296, -1), (297, -1), (298, -1), (299, -1), (300, -1), (301, -2), (302, -2), (303, -3), (304, -4), (305, -5)], 0⟩,
  -- 245 matrix[650] upper · Q9ProfileRows.mixed_chosen(true, 14) [equality, left ≤ right]
  ⟨[(30, 1), (296, -1), (297, -2), (298, -3), (299, -4), (300, -5), (301, -1), (302, -2), (303, -1), (304, -1), (305, -1)], 0⟩,
  -- 246 matrix[651] upper · Q9ProfileRows.mixed_opposite_cap(14)
  ⟨[(46, 1), (62, 1), (296, -15), (297, -14), (298, -13), (299, -11), (300, -9), (301, -14), (302, -13), (303, -13), (304, -11), (305, -9)], 0⟩,
  -- 247 matrix[652] upper · Q9ProfileRows.total_cap(15)
  ⟨[(15, 1), (31, 1), (47, 1), (63, 1)], 17⟩,
  -- 248 matrix[653] upper · Q9ProfileRows.exposed_joint_cap(true, 15)
  ⟨[(15, 2), (31, 2), (47, 1), (63, 1)], 29⟩,
  -- 249 matrix[655] upper · Q9ProfileRows.exposure_link(false, 0, 3)
  ⟨[(270, 1), (306, -1)], 0⟩,
  -- 250 matrix[656] upper · Q9ProfileRows.exposure_link(false, 0, 0)
  ⟨[(230, 1), (306, -1)], 0⟩,
  -- 251 matrix[657] upper · Q9ProfileRows.exposure_link(false, 0, 1)
  ⟨[(240, 1), (306, -1)], 0⟩,
  -- 252 matrix[658] upper · Q9ProfileRows.exposure_link(false, 0, 2)
  ⟨[(250, 1), (306, -1)], 0⟩,
  -- 253 matrix[659] upper · Q9ProfileRows.exposure_cap(false, 0)
  ⟨[(0, 1), (306, 6)], 14⟩,
  -- 254 matrix[661] upper · Q9ProfileRows.exposure_link(false, 9, 3)
  ⟨[(230, 1), (307, -1)], 0⟩,
  -- 255 matrix[662] upper · Q9ProfileRows.exposure_link(false, 9, 1)
  ⟨[(280, 1), (307, -1)], 0⟩,
  -- 256 matrix[663] upper · Q9ProfileRows.exposure_link(false, 9, 2)
  ⟨[(290, 1), (307, -1)], 0⟩,
  -- 257 matrix[664] upper · Q9ProfileRows.exposure_cap(false, 9)
  ⟨[(9, 1), (307, 6)], 14⟩,
  -- 258 matrix[665] upper · Q9ProfileRows.exposure_link(false, 6, 2)
  ⟨[(240, 1), (308, -1)], 0⟩,
  -- 259 matrix[666] upper · Q9ProfileRows.exposure_link(false, 6, 1)
  ⟨[(250, 1), (308, -1)], 0⟩,
  -- 260 matrix[667] upper · Q9ProfileRows.exposure_link(false, 6, 3)
  ⟨[(300, 1), (308, -1)], 0⟩,
  -- 261 matrix[668] upper · Q9ProfileRows.exposure_link(false, 6, 0)
  ⟨[(260, 1), (308, -1)], 0⟩,
  -- 262 matrix[669] upper · Q9ProfileRows.exposure_cap(false, 6)
  ⟨[(6, 1), (308, 6)], 14⟩,
  -- 263 matrix[670] upper · Q9ProfileRows.exposure_link(true, 3, 1)
  ⟨[(235, 1), (309, -1)], 0⟩,
  -- 264 matrix[671] upper · Q9ProfileRows.exposure_link(true, 3, 0)
  ⟨[(245, 1), (309, -1)], 0⟩,
  -- 265 matrix[672] upper · Q9ProfileRows.exposure_link(true, 3, 3)
  ⟨[(285, 1), (309, -1)], 0⟩,
  -- 266 matrix[673] upper · Q9ProfileRows.exposure_link(true, 3, 2)
  ⟨[(265, 1), (309, -1)], 0⟩,
  -- 267 matrix[674] upper · Q9ProfileRows.exposure_cap(true, 3)
  ⟨[(19, 1), (309, 6)], 14⟩,
  -- 268 matrix[675] upper · Q9ProfileRows.exposure_link(true, 5, 2)
  ⟨[(235, 1), (310, -1)], 0⟩,
  -- 269 matrix[676] upper · Q9ProfileRows.exposure_link(true, 5, 0)
  ⟨[(255, 1), (310, -1)], 0⟩,
  -- 270 matrix[677] upper · Q9ProfileRows.exposure_link(true, 5, 3)
  ⟨[(295, 1), (310, -1)], 0⟩,
  -- 271 matrix[678] upper · Q9ProfileRows.exposure_link(true, 5, 1)
  ⟨[(265, 1), (310, -1)], 0⟩,
  -- 272 matrix[679] upper · Q9ProfileRows.exposure_cap(true, 5)
  ⟨[(21, 1), (310, 6)], 14⟩,
  -- 273 matrix[680] upper · Q9ProfileRows.exposure_link(true, 10, 1)
  ⟨[(275, 1), (311, -1)], 0⟩,
  -- 274 matrix[681] upper · Q9ProfileRows.exposure_link(true, 10, 3)
  ⟨[(245, 1), (311, -1)], 0⟩,
  -- 275 matrix[682] upper · Q9ProfileRows.exposure_link(true, 10, 0)
  ⟨[(285, 1), (311, -1)], 0⟩,
  -- 276 matrix[683] upper · Q9ProfileRows.exposure_link(true, 10, 2)
  ⟨[(305, 1), (311, -1)], 0⟩,
  -- 277 matrix[684] upper · Q9ProfileRows.exposure_cap(true, 10)
  ⟨[(26, 1), (311, 6)], 14⟩,
  -- 278 matrix[685] upper · Q9ProfileRows.exposure_link(true, 12, 2)
  ⟨[(275, 1), (312, -1)], 0⟩,
  -- 279 matrix[686] upper · Q9ProfileRows.exposure_link(true, 12, 3)
  ⟨[(255, 1), (312, -1)], 0⟩,
  -- 280 matrix[687] upper · Q9ProfileRows.exposure_link(true, 12, 0)
  ⟨[(295, 1), (312, -1)], 0⟩,
  -- 281 matrix[688] upper · Q9ProfileRows.exposure_link(true, 12, 1)
  ⟨[(305, 1), (312, -1)], 0⟩,
  -- 282 matrix[689] upper · Q9ProfileRows.exposure_cap(true, 12)
  ⟨[(28, 1), (312, 6)], 14⟩,
  -- 283 matrix[690] upper · Q9ProfileRows.exposure_link(true, 15, 2)
  ⟨[(285, 1), (313, -1)], 0⟩,
  -- 284 matrix[691] upper · Q9ProfileRows.exposure_link(true, 15, 1)
  ⟨[(295, 1), (313, -1)], 0⟩,
  -- 285 matrix[692] upper · Q9ProfileRows.exposure_link(true, 15, 0)
  ⟨[(305, 1), (313, -1)], 0⟩,
  -- 286 matrix[693] upper · Q9ProfileRows.exposure_link(true, 15, 3)
  ⟨[(265, 1), (313, -1)], 0⟩,
  -- 287 matrix[694] upper · Q9ProfileRows.exposure_cap(true, 15)
  ⟨[(31, 1), (313, 6)], 14⟩,
  -- 288 matrix[695] upper · Q9ProfileRows.midpoint_caps.1(0, 3, 1, 0, 1)
  ⟨[(0, 1), (19, 1), (33, 1), (49, 1)], 32⟩,
  -- 289 matrix[696] upper · Q9ProfileRows.midpoint_caps.1(0, 3, 2, 1, 0)
  ⟨[(0, 1), (19, 1), (34, 1), (50, 1)], 32⟩,
  -- 290 matrix[697] upper · Q9ProfileRows.midpoint_caps.1(0, 5, 1, 0, 2)
  ⟨[(0, 1), (21, 1), (33, 1), (49, 1)], 32⟩,
  -- 291 matrix[698] upper · Q9ProfileRows.midpoint_caps.1(0, 5, 4, 2, 0)
  ⟨[(0, 1), (21, 1), (36, 1), (52, 1)], 32⟩,
  -- 292 matrix[699] upper · Q9ProfileRows.midpoint_caps.1(0, 10, 8, 3, 1)
  ⟨[(0, 1), (26, 1), (40, 1), (56, 1)], 32⟩,
  -- 293 matrix[700] upper · Q9ProfileRows.midpoint_caps.1(0, 10, 2, 1, 3)
  ⟨[(0, 1), (26, 1), (34, 1), (50, 1)], 32⟩,
  -- 294 matrix[701] upper · Q9ProfileRows.midpoint_caps.1(0, 12, 8, 3, 2)
  ⟨[(0, 1), (28, 1), (40, 1), (56, 1)], 32⟩,
  -- 295 matrix[702] upper · Q9ProfileRows.midpoint_caps.1(0, 12, 4, 2, 3)
  ⟨[(0, 1), (28, 1), (36, 1), (52, 1)], 32⟩,
  -- 296 matrix[707] upper · Q9ProfileRows.midpoint_caps.1(6, 10, 2, 2, 3)
  ⟨[(6, 1), (26, 1), (34, 1), (50, 1)], 32⟩,
  -- 297 matrix[709] upper · Q9ProfileRows.midpoint_caps.1(6, 12, 4, 1, 3)
  ⟨[(6, 1), (28, 1), (36, 1), (52, 1)], 32⟩,
  -- 298 matrix[712] upper · Q9ProfileRows.midpoint_caps.1(6, 15, 7, 0, 3)
  ⟨[(6, 1), (31, 1), (39, 1), (55, 1)], 32⟩,
  -- 299 matrix[715] upper · Q9ProfileRows.midpoint_caps.1(9, 5, 1, 3, 2)
  ⟨[(9, 1), (21, 1), (33, 1), (49, 1)], 32⟩,
  -- 300 matrix[717] upper · Q9ProfileRows.midpoint_caps.1(9, 10, 8, 0, 1)
  ⟨[(9, 1), (26, 1), (40, 1), (56, 1)], 32⟩,
  -- 301 matrix[723] upper · Q9ProfileRows.midpoint_caps.2(0, 3, 1, 0, 1)
  ⟨[(0, 2), (1, 2), (3, 2), (16, 2), (17, 2), (19, 2), (32, 1), (33, 1), (35, 1), (48, 1), (49, 1), (51, 1)], 76⟩,
  -- 302 matrix[726] upper · Q9ProfileRows.midpoint_caps.2(0, 5, 4, 2, 0)
  ⟨[(0, 2), (4, 2), (5, 2), (16, 2), (20, 2), (21, 2), (32, 1), (36, 1), (37, 1), (48, 1), (52, 1), (53, 1)], 76⟩,
  -- 303 matrix[727] upper · Q9ProfileRows.midpoint_caps.2(0, 10, 8, 3, 1)
  ⟨[(0, 2), (8, 2), (10, 2), (16, 2), (24, 2), (26, 2), (32, 1), (40, 1), (42, 1), (48, 1), (56, 1), (58, 1)], 76⟩,
  -- 304 matrix[729] upper · Q9ProfileRows.midpoint_caps.2(0, 12, 8, 3, 2)
  ⟨[(0, 2), (8, 2), (12, 2), (16, 2), (24, 2), (28, 2), (32, 1), (40, 1), (44, 1), (48, 1), (56, 1), (60, 1)], 76⟩,
  -- 305 matrix[730] upper · Q9ProfileRows.midpoint_caps.2(0, 12, 4, 2, 3)
  ⟨[(0, 2), (4, 2), (12, 2), (16, 2), (20, 2), (28, 2), (32, 1), (36, 1), (44, 1), (48, 1), (52, 1), (60, 1)], 76⟩,
  -- 306 matrix[731] upper · Q9ProfileRows.midpoint_caps.2(9, 3, 1, 3, 1)
  ⟨[(1, 2), (3, 2), (9, 2), (17, 2), (19, 2), (25, 2), (33, 1), (35, 1), (41, 1), (49, 1), (51, 1), (57, 1)], 76⟩,
  -- 307 matrix[732] upper · Q9ProfileRows.midpoint_caps.2(9, 3, 11, 1, 3)
  ⟨[(3, 2), (9, 2), (11, 2), (19, 2), (25, 2), (27, 2), (35, 1), (41, 1), (43, 1), (51, 1), (57, 1), (59, 1)], 76⟩,
  -- 308 matrix[734] upper · Q9ProfileRows.midpoint_caps.2(9, 5, 13, 2, 3)
  ⟨[(5, 2), (9, 2), (13, 2), (21, 2), (25, 2), (29, 2), (37, 1), (41, 1), (45, 1), (53, 1), (57, 1), (61, 1)], 76⟩,
  -- 309 matrix[735] upper · Q9ProfileRows.midpoint_caps.2(9, 10, 8, 0, 1)
  ⟨[(8, 2), (9, 2), (10, 2), (24, 2), (25, 2), (26, 2), (40, 1), (41, 1), (42, 1), (56, 1), (57, 1), (58, 1)], 76⟩,
  -- 310 matrix[736] upper · Q9ProfileRows.midpoint_caps.2(9, 10, 11, 1, 0)
  ⟨[(9, 2), (10, 2), (11, 2), (25, 2), (26, 2), (27, 2), (41, 1), (42, 1), (43, 1), (57, 1), (58, 1), (59, 1)], 76⟩,
  -- 311 matrix[739] upper · Q9ProfileRows.midpoint_caps.2(9, 15, 11, 1, 2)
  ⟨[(9, 2), (11, 2), (15, 2), (25, 2), (27, 2), (31, 2), (41, 1), (43, 1), (47, 1), (57, 1), (59, 1), (63, 1)], 76⟩,
  -- 312 matrix[740] upper · Q9ProfileRows.midpoint_caps.2(9, 15, 13, 2, 1)
  ⟨[(9, 2), (13, 2), (15, 2), (25, 2), (29, 2), (31, 2), (41, 1), (45, 1), (47, 1), (57, 1), (61, 1), (63, 1)], 76⟩,
  -- 313 matrix[741] upper · Q9ProfileRows.midpoint_caps.2(6, 3, 2, 2, 0)
  ⟨[(2, 2), (3, 2), (6, 2), (18, 2), (19, 2), (22, 2), (34, 1), (35, 1), (38, 1), (50, 1), (51, 1), (54, 1)], 76⟩,
  -- 314 matrix[742] upper · Q9ProfileRows.midpoint_caps.2(6, 3, 7, 0, 2)
  ⟨[(3, 2), (6, 2), (7, 2), (19, 2), (22, 2), (23, 2), (35, 1), (38, 1), (39, 1), (51, 1), (54, 1), (55, 1)], 76⟩,
  -- 315 matrix[743] upper · Q9ProfileRows.midpoint_caps.2(6, 5, 4, 1, 0)
  ⟨[(4, 2), (5, 2), (6, 2), (20, 2), (21, 2), (22, 2), (36, 1), (37, 1), (38, 1), (52, 1), (53, 1), (54, 1)], 76⟩,
  -- 316 matrix[746] upper · Q9ProfileRows.midpoint_caps.2(6, 10, 14, 3, 2)
  ⟨[(6, 2), (10, 2), (14, 2), (22, 2), (26, 2), (30, 2), (38, 1), (42, 1), (46, 1), (54, 1), (58, 1), (62, 1)], 76⟩,
  -- 317 matrix[747] upper · Q9ProfileRows.midpoint_caps.2(6, 12, 4, 1, 3)
  ⟨[(4, 2), (6, 2), (12, 2), (20, 2), (22, 2), (28, 2), (36, 1), (38, 1), (44, 1), (52, 1), (54, 1), (60, 1)], 76⟩,
  -- 318 matrix[749] upper · Q9ProfileRows.midpoint_caps.2(6, 15, 14, 3, 0)
  ⟨[(6, 2), (14, 2), (15, 2), (22, 2), (30, 2), (31, 2), (38, 1), (46, 1), (47, 1), (54, 1), (62, 1), (63, 1)], 76⟩,
  -- 319 matrix[753] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 0, 0)
  ⟨[(0, 1), (49, 1)], 16⟩,
  -- 320 matrix[756] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 0, 1)
  ⟨[(0, 1), (50, 1)], 16⟩,
  -- 321 matrix[759] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 0, 2)
  ⟨[(0, 1), (52, 1)], 16⟩,
  -- 322 matrix[762] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 0, 3)
  ⟨[(0, 1), (56, 1)], 16⟩,
  -- 323 matrix[825] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 6, 0)
  ⟨[(6, 1), (55, 1)], 16⟩,
  -- 324 matrix[828] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 6, 1)
  ⟨[(6, 1), (52, 1)], 16⟩,
  -- 325 matrix[831] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 6, 2)
  ⟨[(6, 1), (50, 1)], 16⟩,
  -- 326 matrix[834] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 6, 3)
  ⟨[(6, 1), (62, 1)], 16⟩,
  -- 327 matrix[861] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 9, 0)
  ⟨[(9, 1), (56, 1)], 16⟩,
  -- 328 matrix[864] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 9, 1)
  ⟨[(9, 1), (59, 1)], 16⟩,
  -- 329 matrix[867] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 9, 2)
  ⟨[(9, 1), (61, 1)], 16⟩,
  -- 330 matrix[870] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 9, 3)
  ⟨[(9, 1), (49, 1)], 16⟩,
  -- 331 matrix[944] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 1)
  ⟨[(49, 1), (226, -9), (227, -9), (228, -9), (229, -9), (230, -9), (231, -8), (232, -8), (233, -7), (234, -3), (235, -3)], 0⟩,
  -- 332 matrix[948] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 2)
  ⟨[(50, 1), (236, -9), (237, -9), (238, -9), (239, -9), (240, -9), (241, -8), (242, -8), (243, -7), (244, -3), (245, -3)], 0⟩,
  -- 333 matrix[952] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 4)
  ⟨[(52, 1), (246, -9), (247, -9), (248, -9), (249, -9), (250, -9), (251, -8), (252, -8), (253, -7), (254, -3), (255, -3)], 0⟩,
  -- 334 matrix[955] upper · Q9ProfileRows.mixed_free_selector(false, 7)
  ⟨[(7, -3), (71, 1), (265, 3)], 0⟩,
  -- 335 matrix[956] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 7)
  ⟨[(55, 1), (256, -9), (257, -9), (258, -9), (259, -9), (260, -9), (261, -8), (262, -8), (263, -7), (264, -3), (265, -3)], 0⟩,
  -- 336 matrix[960] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 8)
  ⟨[(56, 1), (266, -9), (267, -9), (268, -9), (269, -9), (270, -9), (271, -8), (272, -8), (273, -7), (274, -3), (275, -3)], 0⟩,
  -- 337 matrix[963] upper · Q9ProfileRows.mixed_free_selector(false, 11)
  ⟨[(11, -3), (75, 1), (285, 3)], 0⟩,
  -- 338 matrix[964] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 11)
  ⟨[(59, 1), (276, -9), (277, -9), (278, -9), (279, -9), (280, -9), (281, -8), (282, -8), (283, -7), (284, -3), (285, -3)], 0⟩,
  -- 339 matrix[967] upper · Q9ProfileRows.mixed_free_selector(false, 13)
  ⟨[(13, -3), (77, 1), (295, 3)], 0⟩,
  -- 340 matrix[968] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 13)
  ⟨[(61, 1), (286, -9), (287, -9), (288, -9), (289, -9), (290, -9), (291, -8), (292, -8), (293, -7), (294, -3), (295, -3)], 0⟩,
  -- 341 matrix[971] upper · Q9ProfileRows.mixed_free_selector(false, 14)
  ⟨[(14, -3), (78, 1), (305, 3)], 0⟩,
  -- 342 matrix[972] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 14)
  ⟨[(62, 1), (296, -9), (297, -9), (298, -9), (299, -9), (300, -9), (301, -8), (302, -8), (303, -7), (304, -3), (305, -3)], 0⟩,
  -- 343 matrix[976] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.2(false, 0, 0)
  ⟨[(0, 2), (32, 1), (48, 2)], 29⟩,
  -- 344 matrix[978] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.2(false, 9, 0)
  ⟨[(9, 2), (41, 1), (57, 2)], 29⟩,
  -- 345 matrix[980] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.2(false, 6, 0)
  ⟨[(6, 2), (38, 1), (54, 2)], 29⟩,
  -- 346 matrix[1019] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 3, 0)
  ⟨[(19, 1), (34, 1)], 16⟩,
  -- 347 matrix[1022] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 3, 1)
  ⟨[(19, 1), (33, 1)], 16⟩,
  -- 348 matrix[1023] upper · Q9ProfileRows.edge_overlap(true, 3, 2)
  ⟨[(19, 1), (55, 1), (174, -1)], 16⟩,
  -- 349 matrix[1043] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 5, 0)
  ⟨[(21, 1), (36, 1)], 16⟩,
  -- 350 matrix[1044] upper · Q9ProfileRows.edge_overlap(true, 5, 1)
  ⟨[(21, 1), (55, 1), (181, -1)], 16⟩,
  -- 351 matrix[1046] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 5, 1)
  ⟨[(21, 1), (39, 1)], 16⟩,
  -- 352 matrix[1049] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 5, 2)
  ⟨[(21, 1), (33, 1)], 16⟩,
  -- 353 matrix[1050] upper · Q9ProfileRows.edge_overlap(true, 5, 3)
  ⟨[(21, 1), (61, 1), (183, -1)], 16⟩,
  -- 354 matrix[1101] upper · Q9ProfileRows.edge_overlap(true, 10, 0)
  ⟨[(26, 1), (59, 1), (200, -1)], 16⟩,
  -- 355 matrix[1106] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 10, 1)
  ⟨[(26, 1), (40, 1)], 16⟩,
  -- 356 matrix[1107] upper · Q9ProfileRows.edge_overlap(true, 10, 2)
  ⟨[(26, 1), (62, 1), (202, -1)], 16⟩,
  -- 357 matrix[1109] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 10, 2)
  ⟨[(26, 1), (46, 1)], 16⟩,
  -- 358 matrix[1112] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 10, 3)
  ⟨[(26, 1), (34, 1)], 16⟩,
  -- 359 matrix[1125] upper · Q9ProfileRows.edge_overlap(true, 12, 0)
  ⟨[(28, 1), (61, 1), (208, -1)], 16⟩,
  -- 360 matrix[1128] upper · Q9ProfileRows.edge_overlap(true, 12, 1)
  ⟨[(28, 1), (62, 1), (209, -1)], 16⟩,
  -- 361 matrix[1133] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 12, 2)
  ⟨[(28, 1), (40, 1)], 16⟩,
  -- 362 matrix[1136] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 12, 3)
  ⟨[(28, 1), (36, 1)], 16⟩,
  -- 363 matrix[1163] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 15, 0)
  ⟨[(31, 1), (46, 1)], 16⟩,
  -- 364 matrix[1164] upper · Q9ProfileRows.edge_overlap(true, 15, 1)
  ⟨[(31, 1), (61, 1), (221, -1)], 16⟩,
  -- 365 matrix[1166] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 15, 1)
  ⟨[(31, 1), (45, 1)], 16⟩,
  -- 366 matrix[1172] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 15, 3)
  ⟨[(31, 1), (39, 1)], 16⟩,
  -- 367 matrix[1173] upper · Q9ProfileRows.mixed_free_selector(true, 1)
  ⟨[(17, -3), (81, 1), (230, 3)], 0⟩,
  -- 368 matrix[1174] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 1)
  ⟨[(33, 1), (226, -9), (227, -8), (228, -7), (229, -3), (230, -3), (231, -9), (232, -8), (233, -9), (234, -9), (235, -9)], 0⟩,
  -- 369 matrix[1177] upper · Q9ProfileRows.mixed_free_selector(true, 2)
  ⟨[(18, -3), (82, 1), (240, 3)], 0⟩,
  -- 370 matrix[1178] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 2)
  ⟨[(34, 1), (236, -9), (237, -8), (238, -7), (239, -3), (240, -3), (241, -9), (242, -8), (243, -9), (244, -9), (245, -9)], 0⟩,
  -- 371 matrix[1181] upper · Q9ProfileRows.mixed_free_selector(true, 4)
  ⟨[(20, -3), (84, 1), (250, 3)], 0⟩,
  -- 372 matrix[1182] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 4)
  ⟨[(36, 1), (246, -9), (247, -8), (248, -7), (249, -3), (250, -3), (251, -9), (252, -8), (253, -9), (254, -9), (255, -9)], 0⟩,
  -- 373 matrix[1184] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 4)
  ⟨[(52, 2), (84, -1), (250, 32)], 32⟩,
  -- 374 matrix[1185] upper · Q9ProfileRows.mixed_free_selector(true, 7)
  ⟨[(23, -3), (87, 1), (260, 3)], 0⟩,
  -- 375 matrix[1188] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 7)
  ⟨[(55, 2), (87, -1), (260, 32)], 32⟩,
  -- 376 matrix[1189] upper · Q9ProfileRows.mixed_free_selector(true, 8)
  ⟨[(24, -3), (88, 1), (270, 3)], 0⟩,
  -- 377 matrix[1190] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 8)
  ⟨[(40, 1), (266, -9), (267, -8), (268, -7), (269, -3), (270, -3), (271, -9), (272, -8), (273, -9), (274, -9), (275, -9)], 0⟩,
  -- 378 matrix[1193] upper · Q9ProfileRows.mixed_free_selector(true, 11)
  ⟨[(27, -3), (91, 1), (280, 3)], 0⟩,
  -- 379 matrix[1196] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 11)
  ⟨[(59, 2), (91, -1), (280, 32)], 32⟩,
  -- 380 matrix[1197] upper · Q9ProfileRows.mixed_free_selector(true, 13)
  ⟨[(29, -3), (93, 1), (290, 3)], 0⟩,
  -- 381 matrix[1201] upper · Q9ProfileRows.mixed_free_selector(true, 14)
  ⟨[(30, -3), (94, 1), (300, 3)], 0⟩,
  -- 382 matrix[1205] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.1(true, 3, 0)
  ⟨[(19, 5), (83, 1)], 74⟩,
  -- 383 matrix[1207] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.1(true, 5, 0)
  ⟨[(21, 5), (85, 1)], 74⟩,
  -- 384 matrix[1209] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.1(true, 10, 0)
  ⟨[(26, 5), (90, 1)], 74⟩,
  -- 385 matrix[1211] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.1(true, 12, 0)
  ⟨[(28, 5), (92, 1)], 74⟩,
  -- 386 matrix[1213] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.1(true, 15, 0)
  ⟨[(31, 5), (95, 1)], 74⟩,
  -- 387 matrix[1214] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.2(true, 15, 0)
  ⟨[(31, 2), (47, 2), (63, 1)], 29⟩,
  -- 388 root lower column 12 · Q9ProfileRows.eval_nonneg for .chosen false 12
  ⟨[(12, -1)], 0⟩,
  -- 389 root lower column 16 · Q9ProfileRows.eval_nonneg for .chosen true 0
  ⟨[(16, -1)], 0⟩,
  -- 390 root lower column 22 · Q9ProfileRows.eval_nonneg for .chosen true 6
  ⟨[(22, -1)], 0⟩,
  -- 391 root lower column 25 · Q9ProfileRows.eval_nonneg for .chosen true 9
  ⟨[(25, -1)], 0⟩,
  -- 392 root lower column 35 · Q9ProfileRows.eval_nonneg for .opposite false 3
  ⟨[(35, -1)], 0⟩,
  -- 393 root lower column 37 · Q9ProfileRows.eval_nonneg for .opposite false 5
  ⟨[(37, -1)], 0⟩,
  -- 394 root lower column 42 · Q9ProfileRows.eval_nonneg for .opposite false 10
  ⟨[(42, -1)], 0⟩,
  -- 395 root lower column 44 · Q9ProfileRows.eval_nonneg for .opposite false 12
  ⟨[(44, -1)], 0⟩,
  -- 396 root lower column 47 · Q9ProfileRows.eval_nonneg for .opposite false 15
  ⟨[(47, -1)], 0⟩,
  -- 397 root lower column 48 · Q9ProfileRows.eval_nonneg for .opposite true 0
  ⟨[(48, -1)], 0⟩,
  -- 398 root lower column 54 · Q9ProfileRows.eval_nonneg for .opposite true 6
  ⟨[(54, -1)], 0⟩,
  -- 399 root lower column 67 · Q9ProfileRows.eval_nonneg for .free false 3
  ⟨[(67, -1)], 0⟩,
  -- 400 root lower column 69 · Q9ProfileRows.eval_nonneg for .free false 5
  ⟨[(69, -1)], 0⟩,
  -- 401 root lower column 74 · Q9ProfileRows.eval_nonneg for .free false 10
  ⟨[(74, -1)], 0⟩,
  -- 402 root lower column 76 · Q9ProfileRows.eval_nonneg for .free false 12
  ⟨[(76, -1)], 0⟩,
  -- 403 root lower column 79 · Q9ProfileRows.eval_nonneg for .free false 15
  ⟨[(79, -1)], 0⟩,
  -- 404 root lower column 80 · Q9ProfileRows.eval_nonneg for .free true 0
  ⟨[(80, -1)], 0⟩,
  -- 405 root lower column 100 · Q9ProfileRows.eval_nonneg for .edge false 1 0
  ⟨[(100, -1)], 0⟩,
  -- 406 root lower column 101 · Q9ProfileRows.eval_nonneg for .edge false 1 1
  ⟨[(101, -1)], 0⟩,
  -- 407 root lower column 102 · Q9ProfileRows.eval_nonneg for .edge false 1 2
  ⟨[(102, -1)], 0⟩,
  -- 408 root lower column 103 · Q9ProfileRows.eval_nonneg for .edge false 1 3
  ⟨[(103, -1)], 0⟩,
  -- 409 root lower column 104 · Q9ProfileRows.eval_nonneg for .edge false 2 0
  ⟨[(104, -1)], 0⟩,
  -- 410 root lower column 107 · Q9ProfileRows.eval_nonneg for .edge false 2 3
  ⟨[(107, -1)], 0⟩,
  -- 411 root lower column 108 · Q9ProfileRows.eval_nonneg for .edge false 3 0
  ⟨[(108, -1)], 0⟩,
  -- 412 root lower column 112 · Q9ProfileRows.eval_nonneg for .edge false 4 0
  ⟨[(112, -1)], 0⟩,
  -- 413 root lower column 113 · Q9ProfileRows.eval_nonneg for .edge false 4 1
  ⟨[(113, -1)], 0⟩,
  -- 414 root lower column 114 · Q9ProfileRows.eval_nonneg for .edge false 4 2
  ⟨[(114, -1)], 0⟩,
  -- 415 root lower column 115 · Q9ProfileRows.eval_nonneg for .edge false 4 3
  ⟨[(115, -1)], 0⟩,
  -- 416 root lower column 116 · Q9ProfileRows.eval_nonneg for .edge false 5 0
  ⟨[(116, -1)], 0⟩,
  -- 417 root lower column 124 · Q9ProfileRows.eval_nonneg for .edge false 7 0
  ⟨[(124, -1)], 0⟩,
  -- 418 root lower column 125 · Q9ProfileRows.eval_nonneg for .edge false 7 1
  ⟨[(125, -1)], 0⟩,
  -- 419 root lower column 126 · Q9ProfileRows.eval_nonneg for .edge false 7 2
  ⟨[(126, -1)], 0⟩,
  -- 420 root lower column 127 · Q9ProfileRows.eval_nonneg for .edge false 7 3
  ⟨[(127, -1)], 0⟩,
  -- 421 root lower column 128 · Q9ProfileRows.eval_nonneg for .edge false 8 0
  ⟨[(128, -1)], 0⟩,
  -- 422 root lower column 130 · Q9ProfileRows.eval_nonneg for .edge false 8 2
  ⟨[(130, -1)], 0⟩,
  -- 423 root lower column 131 · Q9ProfileRows.eval_nonneg for .edge false 8 3
  ⟨[(131, -1)], 0⟩,
  -- 424 root lower column 139 · Q9ProfileRows.eval_nonneg for .edge false 10 3
  ⟨[(139, -1)], 0⟩,
  -- 425 root lower column 140 · Q9ProfileRows.eval_nonneg for .edge false 11 0
  ⟨[(140, -1)], 0⟩,
  -- 426 root lower column 141 · Q9ProfileRows.eval_nonneg for .edge false 11 1
  ⟨[(141, -1)], 0⟩,
  -- 427 root lower column 142 · Q9ProfileRows.eval_nonneg for .edge false 11 2
  ⟨[(142, -1)], 0⟩,
  -- 428 root lower column 143 · Q9ProfileRows.eval_nonneg for .edge false 11 3
  ⟨[(143, -1)], 0⟩,
  -- 429 root lower column 145 · Q9ProfileRows.eval_nonneg for .edge false 12 1
  ⟨[(145, -1)], 0⟩,
  -- 430 root lower column 147 · Q9ProfileRows.eval_nonneg for .edge false 12 3
  ⟨[(147, -1)], 0⟩,
  -- 431 root lower column 148 · Q9ProfileRows.eval_nonneg for .edge false 13 0
  ⟨[(148, -1)], 0⟩,
  -- 432 root lower column 150 · Q9ProfileRows.eval_nonneg for .edge false 13 2
  ⟨[(150, -1)], 0⟩,
  -- 433 root lower column 151 · Q9ProfileRows.eval_nonneg for .edge false 13 3
  ⟨[(151, -1)], 0⟩,
  -- 434 root lower column 152 · Q9ProfileRows.eval_nonneg for .edge false 14 0
  ⟨[(152, -1)], 0⟩,
  -- 435 root lower column 155 · Q9ProfileRows.eval_nonneg for .edge false 14 3
  ⟨[(155, -1)], 0⟩,
  -- 436 root lower column 156 · Q9ProfileRows.eval_nonneg for .edge false 15 0
  ⟨[(156, -1)], 0⟩,
  -- 437 root lower column 157 · Q9ProfileRows.eval_nonneg for .edge false 15 1
  ⟨[(157, -1)], 0⟩,
  -- 438 root lower column 160 · Q9ProfileRows.eval_nonneg for .edge true 0 0
  ⟨[(160, -1)], 0⟩,
  -- 439 root lower column 161 · Q9ProfileRows.eval_nonneg for .edge true 0 1
  ⟨[(161, -1)], 0⟩,
  -- 440 root lower column 162 · Q9ProfileRows.eval_nonneg for .edge true 0 2
  ⟨[(162, -1)], 0⟩,
  -- 441 root lower column 163 · Q9ProfileRows.eval_nonneg for .edge true 0 3
  ⟨[(163, -1)], 0⟩,
  -- 442 root lower column 164 · Q9ProfileRows.eval_nonneg for .edge true 1 0
  ⟨[(164, -1)], 0⟩,
  -- 443 root lower column 165 · Q9ProfileRows.eval_nonneg for .edge true 1 1
  ⟨[(165, -1)], 0⟩,
  -- 444 root lower column 166 · Q9ProfileRows.eval_nonneg for .edge true 1 2
  ⟨[(166, -1)], 0⟩,
  -- 445 root lower column 168 · Q9ProfileRows.eval_nonneg for .edge true 2 0
  ⟨[(168, -1)], 0⟩,
  -- 446 root lower column 169 · Q9ProfileRows.eval_nonneg for .edge true 2 1
  ⟨[(169, -1)], 0⟩,
  -- 447 root lower column 171 · Q9ProfileRows.eval_nonneg for .edge true 2 3
  ⟨[(171, -1)], 0⟩,
  -- 448 root lower column 176 · Q9ProfileRows.eval_nonneg for .edge true 4 0
  ⟨[(176, -1)], 0⟩,
  -- 449 root lower column 178 · Q9ProfileRows.eval_nonneg for .edge true 4 2
  ⟨[(178, -1)], 0⟩,
  -- 450 root lower column 179 · Q9ProfileRows.eval_nonneg for .edge true 4 3
  ⟨[(179, -1)], 0⟩,
  -- 451 root lower column 184 · Q9ProfileRows.eval_nonneg for .edge true 6 0
  ⟨[(184, -1)], 0⟩,
  -- 452 root lower column 185 · Q9ProfileRows.eval_nonneg for .edge true 6 1
  ⟨[(185, -1)], 0⟩,
  -- 453 root lower column 186 · Q9ProfileRows.eval_nonneg for .edge true 6 2
  ⟨[(186, -1)], 0⟩,
  -- 454 root lower column 187 · Q9ProfileRows.eval_nonneg for .edge true 6 3
  ⟨[(187, -1)], 0⟩,
  -- 455 root lower column 189 · Q9ProfileRows.eval_nonneg for .edge true 7 1
  ⟨[(189, -1)], 0⟩,
  -- 456 root lower column 190 · Q9ProfileRows.eval_nonneg for .edge true 7 2
  ⟨[(190, -1)], 0⟩,
  -- 457 root lower column 191 · Q9ProfileRows.eval_nonneg for .edge true 7 3
  ⟨[(191, -1)], 0⟩,
  -- 458 root lower column 193 · Q9ProfileRows.eval_nonneg for .edge true 8 1
  ⟨[(193, -1)], 0⟩,
  -- 459 root lower column 194 · Q9ProfileRows.eval_nonneg for .edge true 8 2
  ⟨[(194, -1)], 0⟩,
  -- 460 root lower column 195 · Q9ProfileRows.eval_nonneg for .edge true 8 3
  ⟨[(195, -1)], 0⟩,
  -- 461 root lower column 196 · Q9ProfileRows.eval_nonneg for .edge true 9 0
  ⟨[(196, -1)], 0⟩,
  -- 462 root lower column 197 · Q9ProfileRows.eval_nonneg for .edge true 9 1
  ⟨[(197, -1)], 0⟩,
  -- 463 root lower column 198 · Q9ProfileRows.eval_nonneg for .edge true 9 2
  ⟨[(198, -1)], 0⟩,
  -- 464 root lower column 199 · Q9ProfileRows.eval_nonneg for .edge true 9 3
  ⟨[(199, -1)], 0⟩,
  -- 465 root lower column 204 · Q9ProfileRows.eval_nonneg for .edge true 11 0
  ⟨[(204, -1)], 0⟩,
  -- 466 root lower column 206 · Q9ProfileRows.eval_nonneg for .edge true 11 2
  ⟨[(206, -1)], 0⟩,
  -- 467 root lower column 207 · Q9ProfileRows.eval_nonneg for .edge true 11 3
  ⟨[(207, -1)], 0⟩,
  -- 468 root lower column 212 · Q9ProfileRows.eval_nonneg for .edge true 13 0
  ⟨[(212, -1)], 0⟩,
  -- 469 root lower column 213 · Q9ProfileRows.eval_nonneg for .edge true 13 1
  ⟨[(213, -1)], 0⟩,
  -- 470 root lower column 215 · Q9ProfileRows.eval_nonneg for .edge true 13 3
  ⟨[(215, -1)], 0⟩,
  -- 471 root lower column 216 · Q9ProfileRows.eval_nonneg for .edge true 14 0
  ⟨[(216, -1)], 0⟩,
  -- 472 root lower column 217 · Q9ProfileRows.eval_nonneg for .edge true 14 1
  ⟨[(217, -1)], 0⟩,
  -- 473 root lower column 218 · Q9ProfileRows.eval_nonneg for .edge true 14 2
  ⟨[(218, -1)], 0⟩,
  -- 474 root lower column 221 · Q9ProfileRows.eval_nonneg for .edge true 15 1
  ⟨[(221, -1)], 0⟩,
  -- 475 root lower column 222 · Q9ProfileRows.eval_nonneg for .edge true 15 2
  ⟨[(222, -1)], 0⟩,
  -- 476 root lower column 226 · Q9ProfileRows.eval_nonneg for .mix 1 1 1
  ⟨[(226, -1)], 0⟩,
  -- 477 root lower column 227 · Q9ProfileRows.eval_nonneg for .mix 1 1 2
  ⟨[(227, -1)], 0⟩,
  -- 478 root lower column 228 · Q9ProfileRows.eval_nonneg for .mix 1 1 3
  ⟨[(228, -1)], 0⟩,
  -- 479 root lower column 229 · Q9ProfileRows.eval_nonneg for .mix 1 1 4
  ⟨[(229, -1)], 0⟩,
  -- 480 root lower column 230 · Q9ProfileRows.eval_nonneg for .mix 1 1 5
  ⟨[(230, -1)], 0⟩,
  -- 481 root lower column 231 · Q9ProfileRows.eval_nonneg for .mix 1 2 1
  ⟨[(231, -1)], 0⟩,
  -- 482 root lower column 232 · Q9ProfileRows.eval_nonneg for .mix 1 2 2
  ⟨[(232, -1)], 0⟩,
  -- 483 root lower column 233 · Q9ProfileRows.eval_nonneg for .mix 1 3 1
  ⟨[(233, -1)], 0⟩,
  -- 484 root lower column 236 · Q9ProfileRows.eval_nonneg for .mix 2 1 1
  ⟨[(236, -1)], 0⟩,
  -- 485 root lower column 237 · Q9ProfileRows.eval_nonneg for .mix 2 1 2
  ⟨[(237, -1)], 0⟩,
  -- 486 root lower column 238 · Q9ProfileRows.eval_nonneg for .mix 2 1 3
  ⟨[(238, -1)], 0⟩,
  -- 487 root lower column 239 · Q9ProfileRows.eval_nonneg for .mix 2 1 4
  ⟨[(239, -1)], 0⟩,
  -- 488 root lower column 240 · Q9ProfileRows.eval_nonneg for .mix 2 1 5
  ⟨[(240, -1)], 0⟩,
  -- 489 root lower column 241 · Q9ProfileRows.eval_nonneg for .mix 2 2 1
  ⟨[(241, -1)], 0⟩,
  -- 490 root lower column 242 · Q9ProfileRows.eval_nonneg for .mix 2 2 2
  ⟨[(242, -1)], 0⟩,
  -- 491 root lower column 243 · Q9ProfileRows.eval_nonneg for .mix 2 3 1
  ⟨[(243, -1)], 0⟩,
  -- 492 root lower column 246 · Q9ProfileRows.eval_nonneg for .mix 4 1 1
  ⟨[(246, -1)], 0⟩,
  -- 493 root lower column 247 · Q9ProfileRows.eval_nonneg for .mix 4 1 2
  ⟨[(247, -1)], 0⟩,
  -- 494 root lower column 248 · Q9ProfileRows.eval_nonneg for .mix 4 1 3
  ⟨[(248, -1)], 0⟩,
  -- 495 root lower column 249 · Q9ProfileRows.eval_nonneg for .mix 4 1 4
  ⟨[(249, -1)], 0⟩,
  -- 496 root lower column 250 · Q9ProfileRows.eval_nonneg for .mix 4 1 5
  ⟨[(250, -1)], 0⟩,
  -- 497 root lower column 251 · Q9ProfileRows.eval_nonneg for .mix 4 2 1
  ⟨[(251, -1)], 0⟩,
  -- 498 root lower column 252 · Q9ProfileRows.eval_nonneg for .mix 4 2 2
  ⟨[(252, -1)], 0⟩,
  -- 499 root lower column 253 · Q9ProfileRows.eval_nonneg for .mix 4 3 1
  ⟨[(253, -1)], 0⟩,
  -- 500 root lower column 255 · Q9ProfileRows.eval_nonneg for .mix 4 5 1
  ⟨[(255, -1)], 0⟩,
  -- 501 root lower column 256 · Q9ProfileRows.eval_nonneg for .mix 7 1 1
  ⟨[(256, -1)], 0⟩,
  -- 502 root lower column 257 · Q9ProfileRows.eval_nonneg for .mix 7 1 2
  ⟨[(257, -1)], 0⟩,
  -- 503 root lower column 258 · Q9ProfileRows.eval_nonneg for .mix 7 1 3
  ⟨[(258, -1)], 0⟩,
  -- 504 root lower column 259 · Q9ProfileRows.eval_nonneg for .mix 7 1 4
  ⟨[(259, -1)], 0⟩,
  -- 505 root lower column 261 · Q9ProfileRows.eval_nonneg for .mix 7 2 1
  ⟨[(261, -1)], 0⟩,
  -- 506 root lower column 262 · Q9ProfileRows.eval_nonneg for .mix 7 2 2
  ⟨[(262, -1)], 0⟩,
  -- 507 root lower column 263 · Q9ProfileRows.eval_nonneg for .mix 7 3 1
  ⟨[(263, -1)], 0⟩,
  -- 508 root lower column 264 · Q9ProfileRows.eval_nonneg for .mix 7 4 1
  ⟨[(264, -1)], 0⟩,
  -- 509 root lower column 265 · Q9ProfileRows.eval_nonneg for .mix 7 5 1
  ⟨[(265, -1)], 0⟩,
  -- 510 root lower column 266 · Q9ProfileRows.eval_nonneg for .mix 8 1 1
  ⟨[(266, -1)], 0⟩,
  -- 511 root lower column 267 · Q9ProfileRows.eval_nonneg for .mix 8 1 2
  ⟨[(267, -1)], 0⟩,
  -- 512 root lower column 268 · Q9ProfileRows.eval_nonneg for .mix 8 1 3
  ⟨[(268, -1)], 0⟩,
  -- 513 root lower column 269 · Q9ProfileRows.eval_nonneg for .mix 8 1 4
  ⟨[(269, -1)], 0⟩,
  -- 514 root lower column 270 · Q9ProfileRows.eval_nonneg for .mix 8 1 5
  ⟨[(270, -1)], 0⟩,
  -- 515 root lower column 271 · Q9ProfileRows.eval_nonneg for .mix 8 2 1
  ⟨[(271, -1)], 0⟩,
  -- 516 root lower column 272 · Q9ProfileRows.eval_nonneg for .mix 8 2 2
  ⟨[(272, -1)], 0⟩,
  -- 517 root lower column 273 · Q9ProfileRows.eval_nonneg for .mix 8 3 1
  ⟨[(273, -1)], 0⟩,
  -- 518 root lower column 276 · Q9ProfileRows.eval_nonneg for .mix 11 1 1
  ⟨[(276, -1)], 0⟩,
  -- 519 root lower column 277 · Q9ProfileRows.eval_nonneg for .mix 11 1 2
  ⟨[(277, -1)], 0⟩,
  -- 520 root lower column 278 · Q9ProfileRows.eval_nonneg for .mix 11 1 3
  ⟨[(278, -1)], 0⟩,
  -- 521 root lower column 279 · Q9ProfileRows.eval_nonneg for .mix 11 1 4
  ⟨[(279, -1)], 0⟩,
  -- 522 root lower column 281 · Q9ProfileRows.eval_nonneg for .mix 11 2 1
  ⟨[(281, -1)], 0⟩,
  -- 523 root lower column 282 · Q9ProfileRows.eval_nonneg for .mix 11 2 2
  ⟨[(282, -1)], 0⟩,
  -- 524 root lower column 283 · Q9ProfileRows.eval_nonneg for .mix 11 3 1
  ⟨[(283, -1)], 0⟩,
  -- 525 root lower column 284 · Q9ProfileRows.eval_nonneg for .mix 11 4 1
  ⟨[(284, -1)], 0⟩,
  -- 526 root lower column 286 · Q9ProfileRows.eval_nonneg for .mix 13 1 1
  ⟨[(286, -1)], 0⟩,
  -- 527 root lower column 287 · Q9ProfileRows.eval_nonneg for .mix 13 1 2
  ⟨[(287, -1)], 0⟩,
  -- 528 root lower column 288 · Q9ProfileRows.eval_nonneg for .mix 13 1 3
  ⟨[(288, -1)], 0⟩,
  -- 529 root lower column 289 · Q9ProfileRows.eval_nonneg for .mix 13 1 4
  ⟨[(289, -1)], 0⟩,
  -- 530 root lower column 291 · Q9ProfileRows.eval_nonneg for .mix 13 2 1
  ⟨[(291, -1)], 0⟩,
  -- 531 root lower column 292 · Q9ProfileRows.eval_nonneg for .mix 13 2 2
  ⟨[(292, -1)], 0⟩,
  -- 532 root lower column 293 · Q9ProfileRows.eval_nonneg for .mix 13 3 1
  ⟨[(293, -1)], 0⟩,
  -- 533 root lower column 294 · Q9ProfileRows.eval_nonneg for .mix 13 4 1
  ⟨[(294, -1)], 0⟩,
  -- 534 root lower column 296 · Q9ProfileRows.eval_nonneg for .mix 14 1 1
  ⟨[(296, -1)], 0⟩,
  -- 535 root lower column 297 · Q9ProfileRows.eval_nonneg for .mix 14 1 2
  ⟨[(297, -1)], 0⟩,
  -- 536 root lower column 298 · Q9ProfileRows.eval_nonneg for .mix 14 1 3
  ⟨[(298, -1)], 0⟩,
  -- 537 root lower column 299 · Q9ProfileRows.eval_nonneg for .mix 14 1 4
  ⟨[(299, -1)], 0⟩,
  -- 538 root lower column 301 · Q9ProfileRows.eval_nonneg for .mix 14 2 1
  ⟨[(301, -1)], 0⟩,
  -- 539 root lower column 302 · Q9ProfileRows.eval_nonneg for .mix 14 2 2
  ⟨[(302, -1)], 0⟩,
  -- 540 root lower column 303 · Q9ProfileRows.eval_nonneg for .mix 14 3 1
  ⟨[(303, -1)], 0⟩,
  -- 541 root lower column 304 · Q9ProfileRows.eval_nonneg for .mix 14 4 1
  ⟨[(304, -1)], 0⟩,
  -- 542 root lower column 305 · Q9ProfileRows.eval_nonneg for .mix 14 5 1
  ⟨[(305, -1)], 0⟩,
  -- 543 root upper column 3 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 3
  ⟨[(3, 1)], 0⟩,
  -- 544 root upper column 5 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 5
  ⟨[(5, 1)], 0⟩,
  -- 545 root upper column 10 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 10
  ⟨[(10, 1)], 0⟩,
  -- 546 root upper column 12 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 12
  ⟨[(12, 1)], 0⟩,
  -- 547 root upper column 15 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 15
  ⟨[(15, 1)], 0⟩,
  -- 548 root upper column 16 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 0
  ⟨[(16, 1)], 0⟩,
  -- 549 root upper column 22 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 6
  ⟨[(22, 1)], 0⟩,
  -- 550 root upper column 25 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 9
  ⟨[(25, 1)], 0⟩,
  -- 551 root upper column 27 · Q9ProfileRows.chosen_upper_mixed for .chosen true 11
  ⟨[(27, 1)], 5⟩,
  -- 552 root upper column 263 · Q9ProfileRows.mix_upper for .mix 7 3 1
  ⟨[(263, 1)], 1⟩
]

private def node20 : Refutation 314 :=
  (.combination [
    (0, 20332224), (1, 30498336), (3, 20332224), (5, 24431760), (8, 28879488), (10, 31712472),
    (12, 49743288), (13, 60996672), (14, 20959092), (16, 9757440), (17, 9757440), (19, 29153916),
    (21, 2113452), (24, 2133648), (25, 2133648), (28, 3798960), (29, 1685508), (30, 4226904),
    (31, 8494200), (32, 8494200), (33, 4226904), (35, 1685508), (37, 427944), (39, 3819156),
    (40, 3819156), (42, 448140), (45, 2561592), (49, 2561592), (54, 1471536), (55, 404712),
    (56, 448140), (59, 2561592), (64, 2561592), (68, 1471536), (71, 3798960), (72, 1685508),
    (73, 5698440), (74, 8494200), (75, 8494200), (76, 2344320), (78, 1280796), (80, 1899480),
    (81, 3414444), (82, 3414444), (85, 1685508), (87, 427944), (89, 3819156), (90, 3819156),
    (92, 3798960), (93, 1685508), (94, 4226904), (95, 8898912), (96, 8494200), (97, 4226904),
    (98, 679008), (100, 2287296), (101, 1882584), (103, 1882584), (104, 852852), (106, 2966304),
    (110, 679008), (113, 1882584), (115, 1882584), (116, 1882584), (117, 448140), (120, 2561592),
    (122, 404712), (125, 3568092), (126, 1454640), (128, 2287296), (129, 5701740), (130, 5701740),
    (131, 1882584), (134, 1280796), (136, 4695240), (137, 5099952), (138, 1899480), (139, 17334900),
    (140, 8053848), (141, 999108), (145, 1998216), (146, 999108), (149, 999108), (154, 999108),
    (161, 307439), (167, 999108), (174, 999108), (179, 1998216), (180, 999108), (183, 999108),
    (187, 999108), (192, 1998216), (193, 999108), (197, 489016), (203, 999108), (209, 999108),
    (213, 999108), (218, 999108), (225, 999108), (226, 81161784), (227, 409860), (228, 162043596),
    (229, 20649816), (230, 16884648), (231, 5446188), (232, 204644088), (233, 30498336), (234, 20332224),
    (235, 4769622), (236, 7252377), (237, 111827232), (238, 30498336), (239, 20332224), (241, 11051172),
    (242, 5056524), (243, 109984320), (244, 28512000), (245, 20368080), (247, 47673648), (248, 9757440),
    (249, 5992272), (252, 5614752), (253, 164252484), (254, 31712472), (255, 20332224), (257, 7787340),
    (258, 140123808), (259, 28879488), (260, 18713376), (262, 182367504), (263, 20332224), (264, 20332224),
    (265, 6708240), (266, 2769228), (280, 19949760), (281, 3324960), (310, 5033952), (314, 3019896),
    (322, 1382832), (323, 3263832), (325, 1723788), (328, 2523312), (331, 809424), (342, 8029944),
    (345, 1345608), (347, 2363724), (348, 5280264), (350, 883872), (351, 3284226), (353, 1066824),
    (355, 883872), (357, 5690124), (359, 1964160), (365, 3176602), (368, 1249776), (377, 1357400),
    (393, 11952), (394, 11952), (401, 691669), (403, 510092), (405, 1998216), (406, 1477872),
    (411, 1742565), (412, 3817572), (414, 1530276), (418, 4675044), (419, 4675044), (420, 2792460),
    (421, 2792460), (422, 3394248), (428, 448140), (429, 448140), (431, 448140), (434, 448140),
    (436, 404712), (444, 852852), (445, 404712), (447, 852852), (450, 448140), (452, 448140),
    (455, 1454640), (457, 1998216), (458, 1998216), (459, 1998216), (460, 1998216), (462, 1306547),
    (463, 1998216), (464, 1306547), (466, 1488124), (467, 1998216), (469, 1998216), (470, 1998216),
    (471, 1998216), (472, 1998216), (473, 1998216), (474, 1998216), (475, 1306547), (477, 1488124),
    (478, 1998216), (480, 1998216), (481, 1998216), (482, 1998216), (483, 1998216), (484, 1488124),
    (486, 1306547), (487, 1998216), (489, 1998216), (491, 1998216), (492, 1488124), (495, 34861464),
    (496, 23423004), (497, 11984544), (498, 5992272), (500, 20541708), (501, 9103248), (502, 6221952),
    (503, 52711164), (504, 37148562), (505, 21585960), (506, 10792980), (508, 30266676), (509, 14704074),
    (510, 7822188), (511, 60996672), (512, 40664448), (513, 20332224), (516, 30498336), (517, 10166112),
    (520, 61104240), (521, 40736160), (522, 20368080), (524, 32592240), (525, 12224160), (526, 4080240),
    (529, 23969088), (530, 17976816), (531, 11984544), (532, 5992272), (534, 15095520), (535, 9103248),
    (536, 6221952), (537, 60996672), (538, 40664448), (539, 20332224), (541, 34974324), (542, 14642100),
    (543, 8951976), (545, 74853504), (546, 56140128), (547, 37426752), (548, 18713376), (549, 47938176),
    (550, 29224800), (551, 21022848), (553, 41079456), (554, 27455472), (555, 13831488), (556, 6915744),
    (557, 27455472), (558, 13831488), (559, 13831488), (560, 6915744), (562, 28014987), (563, 27259056),
    (564, 23816364), (565, 22523688), (566, 36460512), (567, 13626360), (568, 18273024), (569, 13216500)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node20_checked : check (⟨[(250, 1)], 0⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(224, 1)], 16⟩ :: ⟨[(280, 1)], 0⟩ :: ⟨[(224, 1)], 17⟩ :: ⟨[(264, 1)], 0⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(224, 1)], 18⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 19⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(224, 1)], 20⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(224, 1)], 21⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 22⟩ :: rows) node20 = true :=
  by decide +kernel

private def node21 : Refutation 314 :=
  (.combination [
    (0, 48564493816), (1, 6145597460), (3, 3758388456), (5, 5442326640), (8, 6848485440), (10, 6403040052),
    (12, 11280196416), (13, 12291194920), (14, 5365337040), (16, 2105421036), (17, 2657525748), (19, 6112874028),
    (21, 643074060), (22, 184034904), (24, 413639748), (25, 689342736), (28, 643074060), (30, 1047304696),
    (31, 2113427616), (32, 2664833592), (33, 1047304696), (35, 422878328), (37, 220195732), (38, 606913232),
    (39, 850426806), (40, 1112221064), (42, 413639748), (45, 1056713808), (49, 633835480), (51, 13908730),
    (52, 606913232), (54, 606913232), (55, 105960588), (56, 689342736), (59, 1332416796), (64, 877647562),
    (67, 638804138), (68, 87398162), (69, 31890906), (71, 918777048), (72, 275702988), (73, 1654217928),
    (74, 2664833592), (75, 2664833592), (76, 466532244), (78, 91668084), (80, 551405976), (81, 505307832),
    (82, 794919550), (85, 238843424), (87, 404230636), (89, 652483172), (90, 978724758), (91, 238843424),
    (92, 1065952388), (93, 422878328), (94, 1654217928), (95, 2219388204), (96, 2632942686), (97, 1286148120),
    (98, 237097932), (100, 686733040), (101, 580772452), (103, 819615876), (104, 96722008), (106, 739796068),
    (107, 87312896), (108, 500952644), (112, 50538598), (113, 1061682466), (115, 1093573372), (116, 1332416796),
    (117, 234573502), (120, 877647562), (122, 87398162), (123, 31890906), (125, 1095318864), (126, 452244804),
    (128, 1187685684), (129, 1559497210), (130, 1784661600), (131, 819615876), (134, 91668084), (136, 1291287310),
    (137, 1429138804), (138, 551405976), (139, 3588287910), (140, 1603620166), (141, 181823008), (143, 37285048),
    (144, 37285048), (145, 793761414), (146, 611938406), (149, 362823206), (151, 181000198), (152, 248039489),
    (153, 1075711), (154, 574653358), (157, 392830350), (160, 125122826), (163, 517953176), (164, 268837976),
    (167, 574653358), (169, 199692922), (173, 199692922), (174, 260995336), (178, 343408072), (179, 793761414),
    (180, 611938406), (183, 145157662), (184, 162407874), (186, 466780744), (187, 362823206), (189, 181000198),
    (190, 17995859), (191, 231119341), (192, 544646214), (193, 362823206), (196, 125122826), (197, 306945834),
    (200, 268837976), (202, 517953176), (203, 56700182), (205, 125122826), (206, 268837976), (208, 199692922),
    (209, 260995336), (211, 343408072), (214, 159108302), (215, 199692922), (217, 484646460), (218, 19415134),
    (220, 162407874), (222, 592523272), (223, 162407874), (224, 149140192), (226, 16410269172), (228, 45130927941),
    (229, 5451152276), (230, 4924797017), (231, 1672865620), (232, 47064352404), (233, 7353793272), (234, 5312247984),
    (235, 994228116), (236, 1603620166), (237, 45917315408), (238, 8180902236), (239, 5312247984), (240, 1017652388),
    (241, 2386606174), (242, 827108964), (243, 21932913360), (244, 5837869776), (245, 4023760896), (247, 44164744695),
    (248, 5635187180), (249, 4694753387), (250, 1488830716), (251, 1268634984), (252, 2524457668), (253, 33337526058),
    (254, 6403040052), (255, 3758388456), (257, 2386606174), (258, 34343849334), (259, 6848485440), (260, 3534678168),
    (262, 38288599776), (263, 3646533312), (264, 3646533312), (265, 1823266656), (266, 2051040742), (271, 25101911088),
    (272, 4183651848), (278, 3429829488), (281, 571638248), (342, 1764788636), (345, 193007036), (347, 656662846),
    (348, 989719034), (351, 466807352), (355, 184034904), (357, 1322325798), (359, 1138409802), (367, 74570096),
    (375, 74570096), (377, 613891668), (383, 74570096), (391, 314764408), (392, 592523272), (394, 125742528),
    (399, 141238388), (401, 306945834), (402, 120520594), (404, 120520594), (405, 195090690), (412, 769077278),
    (418, 1263000810), (419, 1520721622), (420, 880171992), (421, 592535462), (422, 734742144), (428, 215696114),
    (429, 413639748), (431, 505307832), (432, 551405976), (434, 638804138), (445, 105960588), (447, 82813278),
    (448, 38605056), (452, 234573502), (455, 268209900), (457, 612761216), (458, 438216112), (459, 1030739384),
    (460, 612761216), (462, 400108254), (463, 661103590), (464, 574653358), (466, 881599192), (467, 835648694),
    (469, 835648694), (470, 956169288), (471, 1030739384), (472, 438216112), (473, 956169288), (474, 443438046),
    (475, 182442710), (476, 294297854), (477, 707054088), (478, 661103590), (480, 363646016), (481, 707054088),
    (482, 781624184), (483, 363646016), (484, 363646016), (485, 243125422), (486, 56700182), (487, 101887034),
    (488, 27316938), (489, 101887034), (490, 168555326), (491, 317695518), (492, 363646016), (495, 9661994348),
    (496, 6410062951), (497, 3158131554), (498, 1579065777), (500, 5883707692), (501, 2631776295), (502, 2105421036),
    (503, 15283623240), (504, 10965603372), (505, 6647583504), (506, 3323791752), (508, 9390865436), (509, 5072845568),
    (510, 3498107632), (511, 14326499696), (512, 10346668508), (513, 6366837320), (514, 4348951744), (516, 7163249848),
    (517, 3183418660), (520, 12071282688), (521, 8047521792), (522, 4023760896), (524, 6233412912), (525, 2209652016),
    (526, 395543136), (529, 9846029252), (530, 6640106581), (531, 3434183910), (532, 1717091955), (534, 5883707692),
    (535, 2677785021), (536, 1921386132), (537, 11275165368), (538, 7516776912), (539, 3758388456), (541, 6194451114),
    (542, 2436062658), (543, 1113736860), (545, 13714997508), (546, 10180319340), (547, 6645641172), (548, 3110963004),
    (549, 8004921870), (550, 4470243702), (551, 2294846232), (553, 3646533312), (554, 1823266656), (557, 1823266656),
    (562, 7730547354), (563, 7117303746), (564, 6386831524), (565, 7213940488), (566, 7333665376), (567, 5969572152),
    (568, 5142463188), (569, 3953591568)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node21_checked : check (⟨[(250, -1)], -1⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(224, 1)], 16⟩ :: ⟨[(280, 1)], 0⟩ :: ⟨[(224, 1)], 17⟩ :: ⟨[(264, 1)], 0⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(224, 1)], 18⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 19⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(224, 1)], 20⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(224, 1)], 21⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 22⟩ :: rows) node21 = true :=
  by decide +kernel

private def node19 : Refutation 314 :=
  .split 250 0 node20 node21

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node19_checked : check (⟨[(254, 1)], 0⟩ :: ⟨[(224, 1)], 16⟩ :: ⟨[(280, 1)], 0⟩ :: ⟨[(224, 1)], 17⟩ :: ⟨[(264, 1)], 0⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(224, 1)], 18⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 19⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(224, 1)], 20⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(224, 1)], 21⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 22⟩ :: rows) node19 = true :=
  Bool.and_eq_true_iff.mpr ⟨node20_checked, node21_checked⟩

private def node22 : Refutation 314 :=
  (.combination [
    (0, 102851892192), (2, 23912451528), (4, 41018314407), (7, 1519304640), (9, 25964529948), (11, 65677127151),
    (13, 520838780), (15, 1752550800), (16, 1595393520), (18, 25177218948), (19, 10410923544), (21, 495174960),
    (23, 75284860), (25, 442789200), (27, 367504340), (28, 367504340), (29, 990349920), (32, 885578400),
    (33, 127670620), (36, 127670620), (42, 442789200), (43, 442789200), (45, 937964160), (46, 150569720),
    (47, 885578400), (48, 52385760), (52, 150569720), (53, 5453167221), (54, 5791066932), (56, 367504340),
    (57, 367504340), (59, 862679300), (62, 810293540), (63, 127670620), (67, 5453167221), (70, 442789200),
    (71, 442789200), (72, 6443517141), (73, 150569720), (75, 885578400), (76, 52385760), (79, 5505552981),
    (80, 22899100), (82, 390403440), (83, 75284860), (86, 75284860), (87, 104771520), (91, 315118580),
    (92, 315118580), (93, 885578400), (94, 5791066932), (96, 885578400), (99, 5895838452), (100, 150569720),
    (103, 262437000), (105, 5400663492), (106, 232737960), (108, 180352200), (109, 75284860), (112, 104771520),
    (117, 315118580), (118, 315118580), (120, 810293540), (121, 390403440), (123, 757907780), (127, 495174960),
    (128, 75284860), (134, 495174960), (136, 5400663492), (137, 5948342181), (138, 23109337188), (139, 12159393624),
    (140, 436307060), (143, 210051240), (144, 654259970), (145, 217952910), (148, 267704780), (150, 76924400),
    (153, 210051240), (155, 168602280), (157, 7901670), (159, 168602280), (161, 210051240), (163, 245526680),
    (166, 420102480), (168, 16204580), (172, 378653520), (175, 362448940), (177, 245526680), (178, 856409540),
    (179, 420102480), (183, 378653520), (185, 420102480), (186, 267704780), (188, 97296640), (191, 704011840),
    (192, 267704780), (195, 168602280), (197, 210051240), (199, 265898920), (202, 267704780), (204, 168602280),
    (207, 378653520), (208, 92823038), (210, 265898920), (211, 362448940), (212, 57653540), (214, 378653520),
    (219, 378653520), (221, 420102480), (222, 378653520), (225, 107777676496), (227, 120979521600), (228, 12401460680),
    (229, 11490261440), (230, 5324454940), (231, 249042338384), (232, 23999421068), (233, 23912451528), (234, 11739291144),
    (235, 4949854840), (236, 262319076264), (237, 24074705928), (238, 24369644628), (240, 12159393624), (241, 11739291144),
    (242, 153826922109), (243, 41693877891), (244, 24354125790), (245, 337781742), (246, 121289470680), (247, 12349074920),
    (248, 11551378160), (249, 5376840700), (250, 3971765616), (251, 4949854840), (252, 215629426068), (253, 41379209424),
    (254, 23912451528), (256, 12437862738), (257, 125745519060), (258, 12753503000), (259, 11803937600), (260, 5617099180),
    (261, 254713232634), (262, 25177218948), (263, 23282297808), (264, 11296501944), (265, 6420213520), (319, 4934051500),
    (321, 6579385064), (324, 1645333564), (330, 5739180104), (337, 77696080), (338, 925909320), (340, 44227400),
    (341, 11822917974), (344, 286642230), (346, 3931821516), (347, 1559248740), (349, 438137700), (351, 12932905244),
    (352, 5453167221), (354, 398848380), (355, 5138226492), (356, 8733378948), (358, 379826160), (360, 1292107530),
    (366, 420102480), (367, 5739180104), (374, 420102480), (380, 5924826180), (385, 245526680), (387, 57653540),
    (392, 414929534), (393, 357275994), (394, 265898920), (399, 57653540), (400, 814960580), (401, 814960580),
    (402, 814960580), (403, 722137542), (404, 814960580), (411, 104983900), (413, 331067254), (414, 472488240),
    (417, 52385760), (418, 127670620), (420, 75284860), (424, 52385760), (425, 127670620), (437, 52385760),
    (440, 75284860), (444, 502270720), (445, 262437000), (455, 239833720), (456, 577335570), (457, 822862250),
    (458, 880515790), (459, 556963330), (460, 49751870), (461, 57653540), (462, 477756020), (466, 420102480),
    (467, 412200810), (468, 512925518), (469, 1235063060), (470, 872614120), (471, 1235063060), (472, 1235063060),
    (476, 57653540), (477, 570579058), (478, 49751870), (479, 606715200), (480, 872614120), (481, 1292716600),
    (482, 627087440), (483, 57653540), (484, 477756020), (485, 57653540), (486, 150476578), (487, 57653540),
    (488, 57653540), (490, 92823038), (494, 13277736080), (495, 7111929580), (496, 946123080), (497, 104771520),
    (499, 6638868040), (500, 473061540), (502, 25041098628), (503, 12867938244), (504, 694777860), (505, 260908620),
    (507, 12780968704), (508, 607808320), (509, 520838780), (510, 97478578512), (511, 73108933884), (512, 48739289256),
    (513, 24369644628), (515, 86336777828), (516, 61967133200), (517, 75194977144), (518, 78777186264), (519, 82712192298),
    (520, 58695848250), (521, 34679504202), (522, 11000941896), (523, 41356096149), (524, 17339752101), (528, 13146771680),
    (529, 6972234220), (530, 797696760), (533, 6573385840), (534, 398848380), (536, 71737354584), (537, 47824903056),
    (538, 23912451528), (540, 39091524108), (541, 15179072580), (542, 6445693632), (544, 13513155320), (545, 7326316900),
    (546, 1139478480), (547, 569739240), (548, 6756577660), (549, 569739240), (552, 25177218948), (553, 13191423084),
    (554, 1205627220), (555, 516333300), (556, 12588609474), (557, 602813610), (559, 2584215060), (561, 18620555133),
    (562, 18854004405), (563, 13115002152), (564, 13069982310), (565, 19122825853), (566, 2045243970), (567, 13939274664),
    (568, 6480579756)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node22_checked : check (⟨[(254, -1)], -1⟩ :: ⟨[(224, 1)], 16⟩ :: ⟨[(280, 1)], 0⟩ :: ⟨[(224, 1)], 17⟩ :: ⟨[(264, 1)], 0⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(224, 1)], 18⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 19⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(224, 1)], 20⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(224, 1)], 21⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 22⟩ :: rows) node22 = true :=
  by decide +kernel

private def node18 : Refutation 314 :=
  .split 254 0 node19 node22

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node18_checked : check (⟨[(224, 1)], 16⟩ :: ⟨[(280, 1)], 0⟩ :: ⟨[(224, 1)], 17⟩ :: ⟨[(264, 1)], 0⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(224, 1)], 18⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 19⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(224, 1)], 20⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(224, 1)], 21⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 22⟩ :: rows) node18 = true :=
  Bool.and_eq_true_iff.mpr ⟨node19_checked, node22_checked⟩

private def node23 : Refutation 314 :=
  (.combination [
    (0, 8256), (1, 12816), (3, 25632), (4, 1784), (6, 10512), (8, 18648),
    (10, 44280), (11, 10062), (12, 10062), (14, 10062), (15, 10206), (17, 18648),
    (18, 960), (20, 1848), (22, 1848), (23, 1848), (24, 1848), (26, 1848),
    (27, 1848), (28, 3696), (29, 3696), (30, 3696), (31, 3696), (47, 1848),
    (48, 1848), (52, 2328), (53, 2328), (62, 1848), (63, 1848), (66, 2328),
    (68, 200), (69, 1848), (70, 1848), (71, 6024), (72, 3696), (73, 3696),
    (74, 3856), (78, 2328), (90, 1848), (91, 1848), (92, 3696), (93, 6024),
    (94, 3896), (95, 3696), (96, 1848), (97, 1848), (98, 2328), (100, 160),
    (104, 2328), (108, 1848), (109, 1848), (111, 200), (112, 160), (118, 200),
    (125, 160), (130, 2008), (132, 1848), (134, 40), (135, 2168), (136, 2168),
    (137, 12816), (138, 6504), (224, 57960), (226, 132318), (227, 17796), (228, 11964),
    (229, 3867), (230, 141264), (231, 18648), (232, 12816), (233, 4293), (234, 6078),
    (235, 51111), (236, 10062), (237, 4230), (239, 6483), (240, 6408), (241, 89712),
    (242, 25632), (243, 12816), (245, 51759), (246, 10206), (247, 4374), (250, 4323),
    (251, 134568), (252, 25632), (253, 12816), (255, 192), (256, 56436), (257, 11112),
    (258, 4680), (260, 139728), (261, 18936), (262, 12624), (263, 4240), (264, 2340),
    (302, 11760), (304, 1960), (309, 96), (319, 21), (320, 171), (321, 2040),
    (322, 4272), (323, 426), (326, 2010), (329, 4068), (335, 96), (340, 6504),
    (345, 96), (348, 2211), (349, 2211), (350, 2211), (351, 2328), (353, 2187),
    (354, 2328), (355, 6408), (356, 200), (357, 2436), (358, 160), (359, 2168),
    (363, 4059), (364, 1827), (366, 4059), (369, 2232), (372, 4035), (382, 188),
    (406, 192), (408, 192), (416, 3696), (417, 3696), (418, 3696), (419, 3696),
    (420, 3856), (493, 24654), (494, 16557), (495, 8460), (496, 4230), (498, 12936),
    (499, 4839), (500, 1218), (501, 25506), (502, 16983), (503, 8460), (504, 4230),
    (506, 13362), (507, 4839), (508, 1218), (509, 16920), (510, 12690), (511, 8460),
    (512, 4230), (514, 9069), (515, 4839), (516, 1218), (518, 51264), (519, 38448),
    (520, 25632), (521, 12816), (522, 25632), (523, 12816), (527, 17496), (528, 13122),
    (529, 8748), (530, 4374), (532, 9477), (533, 5103), (534, 1458), (535, 38448),
    (536, 25632), (537, 12816), (539, 19224), (540, 6408), (543, 18720), (544, 14040),
    (545, 9360), (546, 4680), (547, 10044), (548, 5364), (549, 1368), (551, 25056),
    (552, 16672), (553, 8288), (554, 4144), (555, 12528), (556, 4144), (560, 21918),
    (561, 20195), (562, 17995), (563, 11736), (564, 18380), (566, 6216)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node23_checked : check (⟨[(224, -1)], -17⟩ :: ⟨[(280, 1)], 0⟩ :: ⟨[(224, 1)], 17⟩ :: ⟨[(264, 1)], 0⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(224, 1)], 18⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 19⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(224, 1)], 20⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(224, 1)], 21⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 22⟩ :: rows) node23 = true :=
  by decide +kernel

private def node17 : Refutation 314 :=
  .split 224 16 node18 node23

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node17_checked : check (⟨[(280, 1)], 0⟩ :: ⟨[(224, 1)], 17⟩ :: ⟨[(264, 1)], 0⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(224, 1)], 18⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 19⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(224, 1)], 20⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(224, 1)], 21⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 22⟩ :: rows) node17 = true :=
  Bool.and_eq_true_iff.mpr ⟨node18_checked, node23_checked⟩

private def node24 : Refutation 314 :=
  (.combination [
    (0, 704313535075), (2, 103098409980), (5, 6006501840), (7, 66763811488), (9, 168611578140), (10, 7678091472),
    (11, 7419107472), (13, 8023403472), (14, 8023403472), (16, 66504827488), (17, 26776928360), (18, 1493561760),
    (19, 242555472), (21, 328883472), (22, 242555472), (23, 242555472), (25, 1736117232), (26, 242555472),
    (27, 3472234464), (28, 3472234464), (29, 3472234464), (30, 3472234464), (34, 1493561760), (36, 172656000),
    (40, 86328000), (42, 1407233760), (43, 172656000), (44, 172656000), (45, 172656000), (46, 1649789232),
    (47, 156227472), (50, 172656000), (51, 12701069940), (52, 13013730772), (56, 1493561760), (61, 242555472),
    (62, 242555472), (64, 1493561760), (65, 14194631700), (66, 1493561760), (68, 1822445232), (69, 328883472),
    (70, 16173304404), (71, 3644890464), (72, 3472234464), (73, 2269694412), (74, 86328000), (77, 14108303700),
    (84, 1493561760), (86, 172656000), (89, 1736117232), (90, 242555472), (91, 3472234464), (92, 16485965236),
    (93, 1978672704), (94, 3472234464), (95, 447249180), (96, 156227472), (97, 14216270824), (98, 1375196052),
    (100, 1202540052), (101, 86328000), (103, 14420964532), (107, 242555472), (108, 242555472), (111, 291021708),
    (112, 1493561760), (113, 1493561760), (115, 1493561760), (118, 1493561760), (119, 1666217760), (120, 1493561760),
    (121, 1493561760), (122, 1288868052), (124, 204693708), (125, 1375196052), (126, 1375196052), (127, 1375196052),
    (128, 1202540052), (129, 328883472), (131, 156227472), (132, 118365708), (134, 14334636532), (135, 14021975700),
    (136, 58609003318), (137, 29810271776), (138, 1827316470), (139, 287760000), (140, 672639000), (142, 3075475470),
    (143, 1248159000), (146, 960399000), (147, 866917470), (151, 1057518000), (153, 769798470), (157, 2115076470),
    (159, 287760000), (160, 1057518000), (161, 575520000), (164, 384879000), (166, 579157470), (169, 863280000),
    (170, 866917470), (172, 270705080), (176, 2884834470), (177, 1057518000), (180, 701415000), (181, 2115076470),
    (183, 68343000), (184, 672639000), (185, 770997470), (188, 575520000), (189, 2787715470), (190, 960399000),
    (193, 1827316470), (197, 383680000), (199, 1057518000), (200, 287760000), (202, 2115076470), (205, 770997470),
    (206, 187693604), (209, 191840000), (210, 384879000), (212, 1442437470), (214, 575520000), (217, 1827316470),
    (219, 1057518000), (220, 2115076470), (222, 287760000), (223, 273434008632), (225, 609688528890), (226, 62172792624),
    (227, 57158165454), (228, 27074694576), (229, 657516541962), (230, 66418499488), (231, 61781557318), (232, 29499696008),
    (233, 26780974344), (234, 454207700250), (235, 47126664944), (236, 42975317774), (237, 19724286736), (238, 19309075264),
    (239, 27763578776), (240, 381889589874), (241, 104349053308), (242, 60713248318), (243, 625321664), (244, 326823237450),
    (245, 35205835344), (246, 30478968174), (247, 13591215936), (248, 27504594776), (249, 25342174344), (250, 526435179020),
    (251, 105287035804), (252, 105287035804), (254, 19191953948), (255, 634650944274), (256, 63517703968), (257, 59763640318),
    (258, 28755601064), (259, 644169215202), (260, 63840763384), (261, 58609003318), (262, 28432541648), (263, 26780974344),
    (264, 825984620), (271, 188677460124), (273, 31446243354), (317, 2166017432), (318, 9689081272), (319, 4468097432),
    (320, 11181398640), (335, 1739981310), (336, 2880230310), (337, 406693310), (338, 1260381310), (339, 31631031522),
    (342, 1642881494), (345, 2345637662), (347, 2005850868), (348, 1854776868), (349, 1919522868), (350, 12528413940),
    (352, 2005850868), (353, 12841074772), (356, 1501625460), (358, 3487840044), (366, 1920798000), (369, 575520000),
    (370, 575520000), (375, 959200000), (376, 1728958000), (387, 863280000), (391, 989175000), (392, 383680000),
    (394, 17214470593), (395, 17789990593), (398, 4230152940), (399, 2964939020), (400, 3654632940), (401, 2410620336),
    (402, 4230152940), (403, 1340032812), (408, 1356069000), (410, 844152948), (415, 3299578464), (416, 1978672704),
    (417, 2097038412), (418, 1978672704), (419, 1978672704), (433, 172656000), (454, 4230152940), (455, 4517912940),
    (456, 3654632940), (457, 3846472940), (459, 1345278000), (460, 689693920), (461, 1057518000), (462, 481998000),
    (463, 1057518000), (464, 401933920), (466, 572572604), (467, 5287670940), (468, 4136630940), (469, 3654632940),
    (470, 4712150940), (471, 1103348920), (472, 413655000), (473, 413655000), (474, 1345278000), (475, 860332604),
    (477, 3846472940), (478, 5575430940), (479, 4230152940), (480, 3654632940), (481, 575520000), (484, 860332604),
    (485, 769758000), (486, 114173920), (488, 860332604), (492, 66184494360), (493, 36101023482), (494, 6017552604),
    (495, 3008776302), (497, 33092247180), (498, 3008776302), (500, 70128053224), (501, 37846191914), (502, 5564330604),
    (503, 2782165302), (505, 35064026612), (506, 2782165302), (508, 50965710680), (509, 27714679642), (510, 4463648604),
    (511, 936904302), (513, 25482855340), (514, 2231824302), (517, 207447463288), (518, 147359536634), (519, 87271609980),
    (520, 27809004990), (521, 103723731644), (522, 43635804990), (526, 39217537080), (527, 22329784842), (528, 5442032604),
    (529, 2145496302), (531, 19608768540), (532, 2721016302), (534, 315861107412), (535, 210574071608), (536, 105287035804),
    (538, 210574071608), (539, 105287035804), (540, 105287035804), (542, 66520954888), (543, 35512915634), (544, 4504876380),
    (545, 2252438190), (546, 33260477444), (547, 2252438190), (550, 63840763384), (551, 33664301714), (552, 3487840044),
    (553, 1743920022), (554, 31920381692), (555, 1743920022), (557, 6975680088), (559, 66228642688), (560, 45727011316),
    (561, 50362212748), (562, 28955887904), (563, 67533512260), (564, 12826240176), (565, 39499927952), (566, 39467554952),
    (567, 5828659293)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node24_checked : check (⟨[(280, -1)], -1⟩ :: ⟨[(224, 1)], 17⟩ :: ⟨[(264, 1)], 0⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(224, 1)], 18⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 19⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(224, 1)], 20⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(224, 1)], 21⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 22⟩ :: rows) node24 = true :=
  by decide +kernel

private def node16 : Refutation 314 :=
  .split 280 0 node17 node24

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node16_checked : check (⟨[(224, 1)], 17⟩ :: ⟨[(264, 1)], 0⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(224, 1)], 18⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 19⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(224, 1)], 20⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(224, 1)], 21⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 22⟩ :: rows) node16 = true :=
  Bool.and_eq_true_iff.mpr ⟨node17_checked, node24_checked⟩

private def node25 : Refutation 314 :=
  (.combination [
    (0, 6165), (1, 13725), (2, 690), (4, 8040), (6, 8040), (8, 21765),
    (9, 3288), (10, 4080), (12, 3288), (13, 4584), (15, 8040), (16, 3240),
    (50, 1505), (51, 1620), (64, 1505), (66, 1620), (69, 1505), (72, 830),
    (76, 1505), (91, 1620), (92, 1620), (96, 1620), (98, 830), (102, 1620),
    (109, 1620), (110, 830), (116, 1620), (123, 830), (128, 830), (132, 790),
    (133, 790), (134, 675), (135, 5985), (136, 3240), (222, 27675), (224, 16851),
    (225, 3288), (226, 1233), (228, 61995), (229, 8040), (230, 5985), (231, 1980),
    (232, 864), (233, 16851), (234, 3288), (235, 1233), (237, 2223), (238, 1680),
    (239, 42480), (240, 12555), (241, 5985), (243, 22683), (244, 4584), (245, 2529),
    (248, 2376), (249, 64965), (250, 12900), (251, 5985), (253, 1017), (254, 64965),
    (255, 12900), (256, 5985), (258, 36855), (259, 7410), (260, 2865), (262, 1680),
    (300, 5610), (302, 935), (305, 42), (306, 42), (307, 906), (308, 570),
    (313, 230), (317, 1017), (319, 864), (320, 1359), (321, 2376), (324, 864),
    (333, 1560), (338, 3010), (343, 780), (344, 780), (346, 822), (347, 690),
    (348, 822), (349, 1505), (351, 606), (352, 1620), (353, 2460), (354, 1620),
    (355, 2460), (356, 830), (357, 1680), (361, 369), (364, 822), (367, 822),
    (370, 84), (373, 321), (376, 522), (378, 20), (404, 495), (406, 495),
    (418, 830), (491, 4932), (492, 3699), (493, 2466), (494, 1233), (496, 2466),
    (497, 1233), (499, 12060), (500, 8055), (501, 4050), (502, 2025), (504, 6690),
    (505, 2685), (506, 1320), (507, 4932), (508, 3699), (509, 2466), (510, 1233),
    (512, 2466), (513, 1233), (516, 23940), (517, 17955), (518, 11970), (519, 5985),
    (520, 11385), (521, 5400), (525, 10116), (526, 7587), (527, 5058), (528, 2529),
    (530, 6138), (531, 3609), (532, 2160), (533, 23940), (534, 17955), (535, 11970),
    (536, 5985), (537, 13500), (538, 7515), (539, 3060), (541, 23940), (542, 17955),
    (543, 11970), (544, 5985), (545, 13500), (546, 7515), (547, 3060), (549, 11460),
    (550, 8595), (551, 5730), (552, 2865), (553, 5730), (554, 2865), (558, 5549),
    (559, 6908), (560, 6386), (561, 5027), (562, 7985), (564, 1185), (567, 1170)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node25_checked : check (⟨[(224, -1)], -18⟩ :: ⟨[(264, 1)], 0⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(224, 1)], 18⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 19⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(224, 1)], 20⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(224, 1)], 21⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 22⟩ :: rows) node25 = true :=
  by decide +kernel

private def node15 : Refutation 314 :=
  .split 224 17 node16 node25

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node15_checked : check (⟨[(264, 1)], 0⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(224, 1)], 18⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 19⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(224, 1)], 20⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(224, 1)], 21⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 22⟩ :: rows) node15 = true :=
  Bool.and_eq_true_iff.mpr ⟨node16_checked, node25_checked⟩

private def node26 : Refutation 314 :=
  (.combination [
    (0, 10602624), (3, 1086288), (5, 1086288), (8, 847200), (9, 847200), (14, 3055116),
    (15, 692091), (16, 38637), (19, 187944), (20, 187944), (21, 1596), (23, 215001),
    (24, 176364), (25, 77274), (26, 443178), (27, 443178), (28, 78072), (30, 176364),
    (31, 137727), (34, 365904), (35, 365904), (37, 1596), (40, 40233), (42, 9984),
    (44, 40233), (46, 1596), (48, 9984), (50, 9984), (51, 1596), (54, 40233),
    (56, 9984), (59, 40233), (61, 1596), (64, 9984), (65, 9984), (66, 224985),
    (67, 186348), (68, 77274), (69, 453162), (70, 453162), (71, 80466), (73, 186348),
    (74, 147711), (76, 375888), (77, 375888), (78, 9984), (80, 177162), (81, 138525),
    (84, 365106), (85, 365106), (86, 2394), (87, 216597), (88, 177960), (89, 78072),
    (90, 453162), (91, 453162), (92, 80466), (93, 41829), (95, 6792), (96, 7590),
    (99, 9984), (101, 48621), (105, 41829), (108, 6792), (110, 7590), (112, 9984),
    (115, 48621), (120, 184752), (121, 146115), (123, 6792), (124, 372696), (125, 372696),
    (128, 146115), (129, 177960), (131, 382680), (132, 382680), (134, 2424063), (135, 1327932),
    (136, 33987), (140, 72762), (141, 38775), (144, 33987), (148, 4788), (149, 38775),
    (152, 4788), (156, 33721), (158, 4788), (162, 38775), (165, 4788), (169, 33721),
    (171, 4788), (174, 72762), (175, 38775), (178, 33987), (180, 4788), (182, 33987),
    (186, 4788), (187, 67974), (188, 33987), (192, 33987), (197, 4788), (198, 33987),
    (204, 33987), (207, 4788), (208, 33987), (214, 753), (217, 39528), (219, 753),
    (221, 11425920), (222, 162093), (223, 26523252), (224, 2526024), (225, 2526024), (226, 1263012),
    (227, 27680124), (228, 3069888), (229, 2540388), (230, 1111344), (231, 523529), (232, 27680124),
    (233, 3069888), (234, 2540388), (235, 1111344), (236, 1429095), (237, 238545), (238, 27101520),
    (239, 2496072), (240, 2530812), (242, 4282362), (243, 407844), (244, 407844), (245, 203922),
    (246, 320405), (247, 704837), (248, 7417644), (249, 1273936), (250, 714892), (251, 93824),
    (252, 435723), (253, 26434530), (254, 3085068), (255, 2526024), (256, 999390), (257, 4665834),
    (258, 475680), (259, 500844), (260, 198312), (261, 977737), (306, 798), (317, 64920),
    (318, 994170), (321, 905566), (330, 660136), (332, 352454), (333, 64920), (336, 64122),
    (340, 116436), (342, 136894), (343, 136894), (346, 211800), (347, 211800), (349, 1327932),
    (352, 191648), (354, 191648), (356, 594), (360, 88072), (363, 356388), (365, 637250),
    (372, 268316), (380, 575248), (395, 34740), (396, 266), (397, 266), (400, 33234),
    (410, 87444), (413, 77274), (414, 77274), (415, 80466), (416, 80466), (417, 70482),
    (435, 798), (439, 9984), (442, 6792), (445, 9984), (447, 6792), (452, 72762),
    (453, 67974), (454, 67974), (455, 72762), (457, 67708), (458, 67708), (459, 72496),
    (461, 72762), (462, 72496), (464, 72762), (465, 72762), (466, 67974), (467, 67974),
    (468, 72762), (469, 67708), (470, 67708), (471, 34740), (472, 67974), (473, 67974),
    (475, 67974), (476, 67974), (477, 67974), (478, 67974), (479, 67974), (480, 34740),
    (481, 67708), (482, 67974), (483, 34740), (484, 67708), (486, 33234), (487, 33234),
    (490, 2526024), (491, 1263012), (495, 1263012), (498, 3493488), (499, 2064444), (500, 635400),
    (501, 317700), (503, 1746744), (504, 317700), (506, 3493488), (507, 2064444), (508, 635400),
    (509, 317700), (511, 1746744), (512, 317700), (515, 10123248), (516, 7592436), (517, 5061624),
    (518, 2530812), (519, 8955108), (520, 6424296), (521, 7786968), (523, 8106552), (524, 407844),
    (525, 203922), (529, 203922), (532, 2296624), (533, 1675556), (534, 1054488), (535, 527244),
    (536, 1308160), (537, 687092), (538, 319696), (540, 4107756), (541, 2581122), (542, 1054488),
    (543, 527244), (544, 2213726), (545, 687092), (546, 319696), (548, 709284), (549, 406752),
    (550, 104220), (552, 432510), (553, 129978), (554, 155736), (555, 79056), (557, 861122),
    (558, 1766688), (559, 1040036), (560, 770922), (561, 1699486), (562, 362076), (563, 378624),
    (564, 496448)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node26_checked : check (⟨[(264, -1)], -1⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(224, 1)], 18⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 19⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(224, 1)], 20⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(224, 1)], 21⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 22⟩ :: rows) node26 = true :=
  by decide +kernel

private def node14 : Refutation 314 :=
  .split 264 0 node15 node26

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node14_checked : check (⟨[(304, 1)], 0⟩ :: ⟨[(224, 1)], 18⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 19⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(224, 1)], 20⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(224, 1)], 21⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 22⟩ :: rows) node14 = true :=
  Bool.and_eq_true_iff.mpr ⟨node15_checked, node26_checked⟩

private def node27 : Refutation 314 :=
  (.combination [
    (0, 263699), (2, 24174), (4, 24174), (6, 7368), (7, 19056), (8, 19056),
    (13, 72665), (14, 20245), (15, 501), (16, 897), (18, 4269), (19, 4269),
    (22, 3861), (23, 3360), (24, 1893), (25, 9534), (26, 9534), (27, 1002),
    (29, 3366), (30, 2865), (32, 903), (33, 7641), (34, 7641), (36, 903),
    (39, 1404), (41, 6), (43, 1398), (45, 6), (46, 903), (47, 6),
    (48, 903), (50, 903), (53, 1404), (55, 6), (58, 1398), (60, 6),
    (61, 903), (62, 903), (63, 6), (65, 3867), (66, 3366), (67, 2796),
    (68, 9540), (69, 9540), (70, 1002), (72, 2469), (73, 1968), (75, 6744),
    (76, 6744), (79, 3360), (80, 2859), (82, 885), (83, 7629), (84, 7629),
    (86, 3873), (87, 3372), (88, 1911), (89, 9540), (90, 9540), (91, 1008),
    (92, 1404), (94, 891), (95, 6), (98, 897), (100, 1398), (102, 903),
    (104, 1404), (107, 891), (109, 6), (111, 897), (114, 1398), (116, 903),
    (119, 3366), (120, 2865), (122, 1794), (123, 7635), (124, 7635), (127, 1968),
    (128, 2469), (130, 7635), (131, 7635), (133, 60905), (134, 32890), (135, 855),
    (139, 1710), (140, 855), (143, 855), (148, 855), (154, 18), (155, 574),
    (157, 18), (158, 18), (161, 855), (167, 18), (168, 574), (170, 18),
    (172, 18), (173, 1710), (174, 855), (177, 837), (178, 18), (180, 18),
    (181, 855), (186, 1710), (187, 855), (190, 18), (191, 873), (194, 18),
    (196, 18), (197, 837), (199, 18), (200, 18), (202, 18), (203, 873),
    (205, 18), (206, 18), (207, 837), (209, 18), (211, 18), (212, 837),
    (214, 18), (215, 18), (217, 18), (219, 546), (220, 285660), (221, 1950),
    (222, 666435), (223, 63470), (224, 63470), (225, 31735), (226, 689064), (227, 75380),
    (228, 63470), (229, 28162), (230, 16813), (231, 127902), (232, 21936), (233, 10026),
    (234, 1440), (235, 16819), (236, 3621), (237, 642843), (238, 65258), (239, 63416),
    (240, 28945), (241, 70560), (242, 6720), (243, 6720), (244, 3360), (245, 6520),
    (246, 23547), (247, 157473), (248, 27674), (249, 15734), (250, 1750), (251, 10167),
    (252, 658134), (253, 75356), (254, 63416), (255, 25591), (256, 676233), (257, 62567),
    (258, 63434), (260, 25210), (303, 6), (316, 11962), (317, 16413), (320, 17799),
    (324, 6042), (328, 17793), (330, 8929), (332, 1185), (335, 1191), (336, 3999),
    (341, 3422), (342, 3422), (345, 4764), (346, 4764), (351, 3931), (353, 3931),
    (355, 32944), (359, 6945), (362, 6945), (370, 13380), (376, 16462), (395, 299),
    (396, 299), (399, 1419), (412, 1893), (413, 1893), (414, 1905), (415, 1905),
    (416, 1002), (421, 6), (423, 903), (428, 903), (441, 891), (446, 891),
    (451, 1710), (452, 1710), (453, 1710), (454, 1710), (456, 1429), (457, 1429),
    (458, 1429), (460, 1728), (461, 1429), (463, 1728), (464, 1728), (465, 1710),
    (466, 1710), (467, 1728), (468, 1411), (469, 1411), (470, 291), (471, 1728),
    (472, 1728), (474, 1710), (475, 1728), (476, 1728), (477, 1710), (478, 1710),
    (479, 291), (480, 1411), (481, 1710), (482, 291), (483, 1411), (484, 291),
    (485, 1710), (486, 1710), (489, 63470), (490, 31735), (494, 31735), (497, 84908),
    (498, 49600), (499, 14292), (500, 7146), (502, 42454), (503, 7146), (505, 31464),
    (506, 22878), (507, 14292), (508, 7146), (510, 15732), (511, 7146), (514, 79994),
    (515, 45523), (516, 11052), (517, 5526), (518, 43681), (519, 9210), (520, 7368),
    (523, 6720), (524, 3360), (528, 3360), (531, 52436), (532, 38452), (533, 24468),
    (534, 12234), (535, 30443), (536, 16459), (537, 8450), (539, 100118), (540, 62293),
    (541, 24468), (542, 12234), (543, 54284), (544, 16459), (545, 8450), (547, 253736),
    (548, 190302), (549, 126868), (550, 63434), (551, 224113), (552, 160679), (553, 194490),
    (555, 201132), (556, 26260), (557, 26266), (558, 30303), (559, 16923), (560, 44737),
    (561, 7335), (562, 8970), (563, 11833)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node27_checked : check (⟨[(304, -1)], -1⟩ :: ⟨[(224, 1)], 18⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 19⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(224, 1)], 20⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(224, 1)], 21⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 22⟩ :: rows) node27 = true :=
  by decide +kernel

private def node13 : Refutation 314 :=
  .split 304 0 node14 node27

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node13_checked : check (⟨[(224, 1)], 18⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 19⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(224, 1)], 20⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(224, 1)], 21⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 22⟩ :: rows) node13 = true :=
  Bool.and_eq_true_iff.mpr ⟨node14_checked, node27_checked⟩

private def node28 : Refutation 314 :=
  (.combination [
    (0, 27315), (1, 41964), (3, 41964), (5, 41964), (6, 14568), (7, 14568),
    (9, 14568), (10, 17394), (12, 41964), (13, 18240), (47, 9120), (48, 9120),
    (61, 9120), (63, 9120), (66, 9120), (69, 3584), (73, 9120), (88, 9120),
    (89, 9120), (93, 9120), (95, 3584), (99, 9120), (106, 9120), (107, 3584),
    (113, 9120), (120, 3584), (125, 3584), (129, 5536), (130, 5536), (131, 5536),
    (132, 32859), (133, 18240), (219, 153297), (221, 94443), (222, 16452), (223, 7347),
    (224, 942), (225, 359043), (226, 41652), (227, 32547), (228, 13542), (229, 5328),
    (230, 74661), (231, 14568), (232, 5463), (234, 12705), (236, 348423), (237, 69324),
    (238, 32859), (240, 87378), (241, 17394), (242, 8289), (244, 5484), (245, 12411),
    (246, 348423), (247, 69324), (248, 32859), (250, 3621), (251, 348423), (252, 69324),
    (253, 32859), (255, 164010), (256, 32034), (257, 12177), (259, 7899), (297, 21282),
    (299, 3547), (302, 900), (303, 900), (304, 2784), (305, 900), (314, 5535),
    (315, 5829), (316, 6456), (317, 420), (318, 12756), (325, 156), (329, 7743),
    (330, 10341), (335, 5484), (340, 5484), (341, 5484), (343, 3642), (344, 3642),
    (345, 3642), (346, 9120), (347, 12756), (348, 3171), (349, 9120), (350, 12756),
    (351, 9120), (352, 12756), (353, 3584), (354, 7899), (358, 1707), (361, 3642),
    (364, 3642), (367, 3171), (370, 1935), (375, 731), (401, 3621), (402, 3621),
    (415, 3584), (488, 23736), (489, 17331), (490, 10926), (491, 5463), (493, 11868),
    (494, 5463), (496, 48936), (497, 29931), (498, 10926), (499, 5463), (501, 24468),
    (502, 5463), (504, 21852), (505, 16389), (506, 10926), (507, 5463), (509, 10926),
    (510, 5463), (513, 131436), (514, 98577), (515, 65718), (516, 32859), (517, 74868),
    (518, 42009), (519, 18300), (522, 33156), (523, 24867), (524, 16578), (525, 8289),
    (527, 18933), (528, 10644), (529, 4710), (530, 131436), (531, 98577), (532, 65718),
    (533, 32859), (534, 74868), (535, 42009), (536, 18300), (538, 131436), (539, 98577),
    (540, 65718), (541, 32859), (542, 74868), (543, 42009), (544, 18300), (546, 48708),
    (547, 36531), (548, 24354), (549, 12177), (550, 24573), (551, 12396), (552, 438),
    (555, 29052), (556, 36429), (557, 30599), (558, 21809), (559, 40743), (562, 1863)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node28_checked : check (⟨[(224, -1)], -19⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 19⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(224, 1)], 20⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(224, 1)], 21⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 22⟩ :: rows) node28 = true :=
  by decide +kernel

private def node12 : Refutation 314 :=
  .split 224 18 node13 node28

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node12_checked : check (⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 19⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(224, 1)], 20⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(224, 1)], 21⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 22⟩ :: rows) node12 = true :=
  Bool.and_eq_true_iff.mpr ⟨node13_checked, node28_checked⟩

private def node29 : Refutation 314 :=
  (.combination [
    (0, 23113830), (1, 235797), (2, 1441896), (4, 1532967), (5, 843393), (6, 457251),
    (8, 621396), (9, 613032), (11, 1704218), (12, 389812), (14, 32829), (18, 51927),
    (20, 51927), (21, 51927), (22, 88938), (24, 76392), (25, 103854), (26, 4182),
    (29, 4182), (33, 14916), (35, 51927), (36, 51927), (38, 84756), (40, 103854),
    (45, 4182), (46, 172986), (47, 215127), (48, 24465), (51, 24465), (52, 12546),
    (54, 4182), (55, 23280), (56, 4182), (58, 4182), (59, 53112), (60, 168804),
    (62, 24465), (63, 51927), (64, 51927), (65, 257742), (66, 76392), (68, 103854),
    (69, 28647), (72, 172986), (84, 32829), (85, 32829), (86, 65658), (87, 196029),
    (88, 9549), (89, 88938), (92, 196029), (97, 23280), (98, 163200), (99, 56109),
    (101, 75207), (105, 9549), (108, 76392), (110, 23280), (111, 23280), (113, 56109),
    (116, 79389), (120, 9549), (126, 23280), (127, 32829), (129, 163200), (130, 224913),
    (131, 1731680), (132, 469201), (147, 76392), (148, 76392), (150, 76392), (151, 76392),
    (152, 88142), (153, 88142), (155, 11750), (156, 88142), (157, 88142), (158, 69044),
    (188, 76392), (189, 76392), (191, 57294), (192, 76392), (193, 76392), (196, 19098),
    (197, 19098), (198, 19098), (199, 19098), (218, 6602643), (220, 4080372), (221, 714100),
    (222, 714100), (223, 46352), (224, 13697775), (225, 1548437), (226, 1502504), (227, 545593),
    (229, 14020071), (230, 1781795), (231, 1731680), (232, 469201), (233, 469201), (234, 147481),
    (235, 9338424), (236, 1965984), (237, 1474488), (239, 5667573), (240, 846496), (241, 873958),
    (242, 116732), (245, 9506346), (246, 2001336), (247, 1501002), (249, 469201), (250, 14515587),
    (251, 1634378), (252, 1731680), (253, 469201), (254, 8401428), (255, 1165186), (256, 1192648),
    (257, 224150), (258, 469201), (260, 640494), (261, 186150), (262, 273519), (263, 642933),
    (264, 290516), (265, 435246), (268, 72541), (271, 744348), (273, 124058), (281, 7574874),
    (283, 1262479), (287, 634500), (288, 105750), (291, 7574874), (293, 1262479), (295, 7574874),
    (298, 1262479), (312, 116732), (314, 428861), (317, 392058), (318, 96241), (325, 128596),
    (327, 269516), (330, 2201), (331, 164534), (334, 428747), (337, 51927), (339, 556592),
    (345, 144339), (348, 186480), (388, 13731), (403, 183852), (405, 148602), (414, 23280),
    (416, 23280), (417, 4182), (422, 19098), (424, 76392), (425, 76392), (428, 47745),
    (429, 24465), (430, 28647), (437, 9549), (443, 9549), (448, 23280), (450, 76392),
    (454, 88142), (456, 11750), (464, 76392), (467, 88142), (469, 76392), (473, 19098),
    (476, 57294), (478, 69044), (484, 76392), (486, 19098), (487, 1956892), (488, 1289144),
    (489, 621396), (492, 1289144), (493, 621396), (494, 621396), (495, 2462939), (496, 1506028),
    (497, 549117), (498, 137799), (500, 1460095), (501, 503184), (502, 457251), (503, 3468581),
    (504, 2206102), (505, 943623), (506, 150345), (508, 2155987), (509, 893508), (510, 843393),
    (512, 5897952), (513, 4423464), (514, 2948976), (515, 1474488), (516, 3931968), (517, 2457480),
    (518, 1965984), (521, 2072560), (522, 1329065), (523, 585570), (526, 1342796), (527, 599301),
    (528, 613032), (529, 6004008), (530, 4503006), (531, 3002004), (532, 1501002), (533, 4002672),
    (534, 2501670), (535, 2001336), (537, 4111514), (538, 2849035), (539, 1586556), (540, 793278),
    (541, 2946337), (542, 1683858), (543, 1781160), (544, 1085184), (545, 2681344), (546, 1712846),
    (547, 744348), (549, 1740308), (550, 771810), (551, 799272), (552, 82386), (554, 629259),
    (555, 1493944), (556, 503493), (557, 1320958), (558, 1655959), (559, 640494), (560, 787975),
    (561, 755082)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node29_checked : check (⟨[(295, -1)], -1⟩ :: ⟨[(224, 1)], 19⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(224, 1)], 20⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(224, 1)], 21⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 22⟩ :: rows) node29 = true :=
  by decide +kernel

private def node11 : Refutation 314 :=
  .split 295 0 node12 node29

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node11_checked : check (⟨[(224, 1)], 19⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(224, 1)], 20⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(224, 1)], 21⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 22⟩ :: rows) node11 = true :=
  Bool.and_eq_true_iff.mpr ⟨node12_checked, node29_checked⟩

private def node30 : Refutation 314 :=
  (.combination [
    (0, 65835), (1, 112260), (3, 112260), (4, 35112), (5, 35112), (7, 35112),
    (8, 54894), (10, 112260), (11, 48080), (45, 24040), (46, 24040), (59, 24040),
    (61, 10240), (64, 24040), (67, 10240), (71, 24040), (86, 24040), (87, 10240),
    (91, 24040), (93, 10240), (97, 24040), (104, 10240), (105, 10240), (111, 10240),
    (118, 10240), (123, 10240), (128, 13800), (129, 13800), (130, 90315), (131, 48080),
    (217, 415185), (219, 529683), (220, 68420), (221, 46475), (222, 16654), (223, 962640),
    (224, 109654), (225, 87709), (226, 37271), (227, 24857), (228, 179949), (229, 35112),
    (230, 13167), (232, 24861), (234, 923775), (235, 184380), (236, 90315), (238, 268968),
    (239, 54894), (240, 32949), (243, 25242), (244, 923775), (245, 184380), (246, 90315),
    (248, 5845), (249, 477915), (250, 90660), (251, 37995), (252, 1440), (253, 447675),
    (254, 87780), (255, 35115), (257, 15355), (280, 57060), (282, 9510), (295, 57060),
    (297, 9510), (298, 728), (299, 728), (301, 728), (302, 13916), (312, 19397),
    (313, 1803), (314, 26880), (316, 21920), (322, 26160), (323, 1303), (325, 3822),
    (326, 21035), (327, 15355), (328, 6565), (333, 16100), (338, 16100), (341, 8778),
    (342, 8778), (343, 8778), (344, 24040), (345, 31980), (346, 5481), (347, 24040),
    (348, 31980), (349, 10240), (350, 20480), (351, 10240), (352, 20480), (356, 8778),
    (357, 8778), (359, 8778), (365, 5481), (399, 5845), (400, 5845), (401, 5845),
    (413, 10240), (486, 85976), (487, 56155), (488, 26334), (489, 13167), (491, 42988),
    (492, 13167), (494, 127210), (495, 76772), (496, 26334), (497, 13167), (499, 63605),
    (500, 13167), (502, 52668), (503, 39501), (504, 26334), (505, 13167), (507, 26334),
    (508, 13167), (511, 361260), (512, 270945), (513, 180630), (514, 90315), (515, 208860),
    (516, 118545), (517, 56460), (520, 131796), (521, 98847), (522, 65898), (523, 32949),
    (525, 82383), (526, 49434), (527, 32970), (528, 361260), (529, 270945), (530, 180630),
    (531, 90315), (532, 208860), (533, 118545), (534, 56460), (536, 143340), (537, 106785),
    (538, 70230), (539, 35115), (540, 74600), (541, 38045), (542, 5860), (544, 140460),
    (545, 105345), (546, 70230), (547, 35115), (548, 73160), (549, 38045), (550, 5860),
    (553, 89037), (554, 75241), (555, 75622), (556, 42425), (557, 89775)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node30_checked : check (⟨[(224, -1)], -20⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(224, 1)], 20⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(224, 1)], 21⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 22⟩ :: rows) node30 = true :=
  by decide +kernel

private def node10 : Refutation 314 :=
  .split 224 19 node11 node30

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node10_checked : check (⟨[(285, 1)], 0⟩ :: ⟨[(224, 1)], 20⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(224, 1)], 21⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 22⟩ :: rows) node10 = true :=
  Bool.and_eq_true_iff.mpr ⟨node11_checked, node30_checked⟩

private def node31 : Refutation 314 :=
  (.combination [
    (0, 1172556), (1, 10530), (2, 121704), (3, 2340), (4, 3510), (6, 3510),
    (7, 3510), (9, 121704), (10, 60852), (44, 30426), (58, 30426), (60, 630),
    (63, 30426), (66, 810), (70, 30426), (86, 630), (92, 810), (103, 630),
    (104, 810), (110, 630), (117, 810), (125, 810), (126, 630), (128, 30426),
    (129, 125214), (130, 60852), (158, 390), (159, 390), (161, 390), (162, 390),
    (163, 390), (164, 390), (167, 390), (168, 390), (198, 390), (199, 390),
    (200, 390), (201, 390), (204, 390), (205, 390), (206, 390), (207, 390),
    (216, 558198), (217, 1170), (218, 1277892), (219, 121704), (220, 125214), (221, 59097),
    (222, 1277892), (223, 121704), (224, 125214), (225, 59097), (226, 60852), (227, 999642),
    (228, 95204), (229, 97544), (230, 46432), (232, 47407), (233, 1046187), (234, 212982),
    (235, 125214), (237, 36855), (238, 3510), (239, 7020), (241, 8765), (242, 60852),
    (243, 1295442), (244, 121704), (245, 125214), (246, 60852), (248, 191205), (249, 20200),
    (250, 21040), (251, 7895), (252, 1276542), (253, 124134), (254, 125214), (255, 59232),
    (256, 60852), (258, 7020), (262, 1170), (263, 7020), (265, 5250), (266, 2045),
    (267, 7020), (268, 4680), (269, 6750), (271, 3075), (274, 386172), (276, 64362),
    (284, 386172), (286, 64362), (292, 386172), (296, 64362), (311, 195), (313, 59097),
    (317, 51697), (324, 10130), (326, 2925), (332, 38227), (333, 2340), (334, 1755),
    (335, 2010), (336, 2145), (338, 2430), (339, 2145), (343, 30426), (344, 23015),
    (348, 630), (350, 810), (352, 390), (353, 390), (354, 390), (377, 1755),
    (379, 1755), (381, 1170), (386, 1755), (397, 900), (402, 1170), (404, 1170),
    (449, 390), (453, 390), (461, 390), (464, 390), (468, 390), (472, 390),
    (481, 390), (483, 390), (485, 128724), (486, 64362), (490, 66117), (491, 1755),
    (492, 3510), (493, 128724), (494, 64362), (498, 66117), (499, 1755), (500, 3510),
    (501, 99884), (502, 49942), (506, 51112), (507, 1170), (508, 2340), (510, 500856),
    (511, 375642), (512, 250428), (513, 125214), (514, 310889), (515, 185675), (516, 120922),
    (519, 10530), (520, 5265), (524, 7020), (525, 1755), (526, 3510), (527, 135744),
    (528, 71382), (529, 7020), (530, 3510), (531, 74892), (532, 10530), (533, 14040),
    (534, 14040), (535, 31540), (536, 18395), (537, 5250), (539, 19235), (540, 6090),
    (541, 6930), (542, 2520), (543, 138714), (544, 72732), (545, 6750), (547, 73812),
    (548, 7830), (549, 8910), (550, 3240), (552, 91278), (553, 28716), (554, 61662),
    (556, 92718), (557, 5460), (558, 51697), (559, 13055)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node31_checked : check (⟨[(285, -1)], -1⟩ :: ⟨[(224, 1)], 20⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(224, 1)], 21⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 22⟩ :: rows) node31 = true :=
  by decide +kernel

private def node9 : Refutation 314 :=
  .split 285 0 node10 node31

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node9_checked : check (⟨[(224, 1)], 20⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(224, 1)], 21⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 22⟩ :: rows) node9 = true :=
  Bool.and_eq_true_iff.mpr ⟨node10_checked, node31_checked⟩

private def node32 : Refutation 314 :=
  (.combination [
    (0, 23436), (1, 44424), (2, 12978), (3, 21402), (5, 13782), (6, 24414),
    (8, 44424), (9, 18768), (43, 9384), (44, 3480), (57, 9384), (59, 3480),
    (62, 9384), (65, 3480), (69, 9384), (84, 3480), (85, 3480), (89, 3480),
    (91, 3480), (95, 3480), (102, 3480), (103, 3480), (109, 3480), (116, 3480),
    (121, 3480), (127, 5904), (128, 36612), (129, 18768), (215, 166140), (217, 391572),
    (218, 44424), (219, 36612), (220, 15321), (221, 345852), (222, 44424), (223, 36612),
    (224, 11511), (225, 6960), (226, 66213), (227, 12978), (228, 5166), (230, 10884),
    (232, 362556), (233, 72576), (234, 36612), (236, 117675), (237, 24414), (238, 16602),
    (241, 14376), (242, 158868), (243, 31248), (244, 12996), (246, 924), (247, 260676),
    (248, 40944), (249, 22692), (250, 4848), (251, 158868), (252, 31248), (253, 12996),
    (255, 4392), (273, 20808), (275, 3468), (278, 20808), (280, 3468), (293, 20808),
    (295, 3468), (297, 927), (298, 536), (300, 736), (301, 4689), (308, 6888),
    (310, 7884), (312, 10005), (313, 879), (315, 11808), (320, 6960), (324, 4392),
    (325, 6960), (326, 7416), (331, 6888), (339, 2911), (340, 1641), (341, 3045),
    (342, 9384), (343, 11880), (344, 1139), (345, 3480), (346, 6960), (347, 3480),
    (348, 6960), (349, 3480), (350, 6960), (354, 1641), (357, 3045), (360, 2911),
    (363, 1139), (397, 924), (398, 924), (399, 924), (411, 3480), (484, 54522),
    (485, 33231), (486, 11940), (487, 5970), (489, 28330), (490, 7039), (491, 2138),
    (492, 77382), (493, 52281), (494, 27180), (495, 13590), (497, 46110), (498, 21009),
    (499, 14838), (500, 20664), (501, 15498), (502, 10332), (503, 5166), (505, 10731),
    (506, 5565), (507, 798), (509, 146448), (510, 109836), (511, 73224), (512, 36612),
    (513, 85752), (514, 49140), (515, 25056), (518, 66408), (519, 49806), (520, 33204),
    (521, 16602), (523, 43133), (524, 26531), (525, 19858), (526, 51984), (527, 38988),
    (528, 25992), (529, 12996), (530, 27696), (531, 14700), (532, 3408), (534, 61680),
    (535, 43836), (536, 25992), (537, 12996), (538, 32544), (539, 14700), (540, 3408),
    (542, 51984), (543, 38988), (544, 25992), (545, 12996), (546, 27696), (547, 14700),
    (548, 3408), (551, 26712), (552, 30636), (553, 28224), (554, 14772), (555, 27624)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node32_checked : check (⟨[(224, -1)], -21⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(224, 1)], 21⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 22⟩ :: rows) node32 = true :=
  by decide +kernel

private def node8 : Refutation 314 :=
  .split 224 20 node9 node32

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node8_checked : check (⟨[(265, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(224, 1)], 21⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 22⟩ :: rows) node8 = true :=
  Bool.and_eq_true_iff.mpr ⟨node9_checked, node32_checked⟩

private def node33 : Refutation 314 :=
  (.combination [
    (0, 8766), (1, 54), (2, 54), (3, 162), (4, 42), (5, 54),
    (7, 866), (8, 445), (43, 18), (58, 18), (64, 18), (83, 18),
    (84, 18), (88, 18), (90, 18), (94, 18), (101, 18), (102, 18),
    (108, 18), (115, 18), (123, 18), (124, 18), (125, 18), (127, 920),
    (128, 445), (214, 4095), (215, 114), (216, 9213), (217, 866), (218, 920),
    (219, 412), (220, 9093), (221, 866), (222, 920), (223, 406), (224, 445),
    (225, 6699), (226, 638), (227, 692), (228, 292), (229, 445), (230, 191),
    (231, 9471), (232, 866), (233, 920), (234, 445), (235, 2142), (236, 204),
    (237, 258), (238, 75), (239, 140), (241, 2694), (242, 310), (243, 310),
    (244, 104), (246, 9099), (247, 920), (248, 920), (249, 409), (250, 6159),
    (251, 640), (252, 640), (253, 269), (254, 445), (256, 108), (260, 18),
    (261, 60), (262, 102), (263, 102), (264, 44), (265, 108), (266, 108),
    (267, 102), (269, 53), (273, 2850), (274, 475), (278, 2850), (279, 475),
    (282, 48), (284, 8), (287, 48), (288, 48), (289, 16), (293, 2850),
    (294, 475), (299, 10), (301, 2), (303, 12), (304, 12), (311, 331),
    (317, 305), (323, 140), (324, 114), (326, 33), (329, 27), (331, 27),
    (332, 27), (333, 36), (335, 36), (336, 36), (344, 18), (346, 18),
    (348, 18), (375, 33), (377, 27), (379, 27), (384, 27), (483, 950),
    (484, 475), (486, 36), (488, 496), (489, 21), (490, 42), (491, 974),
    (492, 487), (496, 514), (497, 27), (498, 54), (499, 746), (500, 373),
    (504, 400), (505, 27), (506, 54), (508, 1010), (509, 535), (510, 60),
    (511, 30), (512, 589), (513, 114), (514, 168), (515, 192), (517, 312),
    (518, 156), (522, 183), (523, 27), (524, 54), (525, 514), (526, 308),
    (527, 102), (529, 308), (530, 102), (531, 102), (533, 1124), (534, 613),
    (535, 102), (537, 613), (538, 102), (539, 102), (541, 844), (542, 473),
    (543, 102), (545, 473), (546, 102), (547, 102), (550, 439), (551, 439),
    (552, 12), (553, 12), (554, 475), (555, 144), (556, 221), (557, 170)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node33_checked : check (⟨[(265, -1)], -1⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(224, 1)], 21⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 22⟩ :: rows) node33 = true :=
  by decide +kernel

private def node7 : Refutation 314 :=
  .split 265 0 node8 node33

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node7_checked : check (⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(224, 1)], 21⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 22⟩ :: rows) node7 = true :=
  Bool.and_eq_true_iff.mpr ⟨node8_checked, node33_checked⟩

private def node34 : Refutation 314 :=
  (.combination [
    (0, 12), (6, 2), (7, 1), (126, 2), (127, 1), (213, 9),
    (215, 21), (216, 2), (217, 2), (218, 1), (219, 21), (220, 2),
    (221, 2), (222, 1), (224, 21), (225, 2), (226, 2), (227, 1),
    (228, 1), (230, 21), (231, 2), (232, 2), (233, 1), (244, 1),
    (245, 21), (246, 2), (247, 2), (248, 1), (275, 6), (278, 1),
    (285, 6), (288, 1), (309, 1), (313, 1), (324, 1), (482, 2),
    (483, 1), (487, 1), (490, 2), (491, 1), (495, 1), (498, 2),
    (499, 1), (503, 1), (507, 2), (508, 1), (511, 1), (532, 2),
    (533, 1), (536, 1), (550, 1), (552, 1)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node34_checked : check (⟨[(255, -1)], -1⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(224, 1)], 21⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 22⟩ :: rows) node34 = true :=
  by decide +kernel

private def node6 : Refutation 314 :=
  .split 255 0 node7 node34

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node6_checked : check (⟨[(245, 1)], 0⟩ :: ⟨[(224, 1)], 21⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 22⟩ :: rows) node6 = true :=
  Bool.and_eq_true_iff.mpr ⟨node7_checked, node34_checked⟩

private def node35 : Refutation 314 :=
  (.combination [
    (0, 12), (5, 2), (6, 1), (125, 2), (126, 1), (212, 9),
    (214, 21), (215, 2), (216, 2), (217, 1), (218, 21), (219, 2),
    (220, 2), (221, 1), (222, 1), (229, 21), (230, 2), (231, 2),
    (232, 1), (238, 1), (244, 21), (245, 2), (246, 2), (247, 1),
    (248, 21), (249, 2), (250, 2), (251, 1), (269, 6), (272, 1),
    (279, 6), (282, 1), (309, 1), (316, 1), (320, 1), (481, 2),
    (482, 1), (486, 1), (489, 2), (490, 1), (494, 1), (506, 2),
    (507, 1), (510, 1), (531, 2), (532, 1), (535, 1), (539, 2),
    (540, 1), (543, 1), (548, 1), (550, 1)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node35_checked : check (⟨[(245, -1)], -1⟩ :: ⟨[(224, 1)], 21⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 22⟩ :: rows) node35 = true :=
  by decide +kernel

private def node5 : Refutation 314 :=
  .split 245 0 node6 node35

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node5_checked : check (⟨[(224, 1)], 21⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 22⟩ :: rows) node5 = true :=
  Bool.and_eq_true_iff.mpr ⟨node6_checked, node35_checked⟩

private def node36 : Refutation 314 :=
  (.combination [
    (0, 183438), (1, 102480), (2, 102480), (4, 488658), (5, 228333), (8, 792),
    (12, 792), (13, 3168), (14, 3168), (15, 2376), (18, 2376), (28, 3168),
    (29, 3168), (31, 2376), (33, 2376), (39, 34200), (40, 31968), (42, 3168),
    (43, 3168), (45, 2376), (48, 2376), (53, 34200), (55, 31968), (56, 3168),
    (57, 3168), (58, 36576), (61, 36576), (65, 34200), (77, 792), (78, 792),
    (80, 33552), (81, 33552), (85, 31968), (87, 34200), (90, 792), (91, 32760),
    (93, 792), (98, 31968), (99, 34200), (103, 792), (105, 32760), (107, 792),
    (112, 34200), (117, 32760), (120, 648), (123, 648), (124, 424608), (125, 230709),
    (132, 6816), (133, 6816), (142, 6816), (148, 6816), (155, 6816), (161, 6816),
    (166, 6816), (167, 6816), (187, 6816), (197, 6816), (211, 1965951), (213, 4580079),
    (214, 488658), (215, 424608), (216, 193089), (217, 4699023), (218, 479154), (219, 445056),
    (220, 208209), (221, 74606), (222, 1229592), (223, 148732), (224, 114634), (225, 42998),
    (226, 141026), (228, 4775019), (229, 591258), (230, 424608), (231, 162309), (232, 525210),
    (233, 102480), (234, 38430), (237, 130570), (238, 1331106), (239, 259728), (240, 97398),
    (242, 36810), (243, 4301262), (244, 542600), (245, 380270), (246, 141436), (247, 1366530),
    (248, 266640), (249, 99990), (251, 64150), (268, 62736), (270, 164040), (271, 37796),
    (273, 62736), (274, 159072), (276, 36968), (279, 159072), (281, 26512), (289, 164040),
    (291, 27340), (294, 3480), (303, 8520), (304, 12000), (306, 89683), (307, 29783),
    (308, 118371), (311, 156103), (313, 44935), (315, 7502), (316, 22169), (320, 25421),
    (321, 75528), (322, 136888), (327, 1740), (330, 1740), (332, 2172), (333, 2172),
    (335, 25620), (336, 15684), (337, 15684), (338, 34200), (339, 66660), (340, 25620),
    (341, 33552), (342, 64932), (343, 33552), (344, 64932), (345, 34200), (346, 66660),
    (353, 29628), (356, 25620), (359, 25620), (362, 29628), (373, 6816), (375, 6816),
    (393, 37434), (394, 37434), (395, 36810), (400, 792), (401, 7128), (402, 7128),
    (407, 32760), (409, 3960), (412, 1584), (415, 3960), (420, 3960), (421, 3960),
    (424, 792), (425, 1584), (427, 3960), (428, 3960), (434, 3960), (438, 792),
    (439, 3960), (480, 539898), (481, 308379), (482, 76860), (483, 38430), (485, 269949),
    (486, 38430), (488, 510522), (489, 273675), (490, 36828), (491, 8190), (493, 255261),
    (494, 18414), (496, 180100), (497, 108464), (498, 36828), (499, 8190), (501, 90050),
    (502, 18414), (505, 724578), (506, 462279), (507, 199980), (508, 99990), (509, 362289),
    (510, 99990), (514, 153720), (515, 115290), (516, 76860), (517, 38430), (519, 76860),
    (520, 38430), (522, 389592), (523, 292194), (524, 194796), (525, 97398), (526, 194796),
    (527, 97398), (530, 672464), (531, 433630), (532, 194796), (533, 97398), (534, 336232),
    (535, 97398), (538, 399960), (539, 299970), (540, 199980), (541, 99990), (542, 199980),
    (543, 99990), (547, 168014), (548, 234434), (549, 223978), (550, 130218), (551, 190966)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node36_checked : check (⟨[(224, -1)], -22⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 22⟩ :: rows) node36 = true :=
  by decide +kernel

private def node4 : Refutation 314 :=
  .split 224 21 node5 node36

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node4_checked : check (⟨[(235, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 22⟩ :: rows) node4 = true :=
  Bool.and_eq_true_iff.mpr ⟨node5_checked, node36_checked⟩

private def node37 : Refutation 314 :=
  (.combination [
    (0, 12), (3, 2), (4, 1), (123, 2), (124, 1), (210, 9),
    (212, 21), (213, 2), (214, 2), (215, 1), (216, 21), (217, 2),
    (218, 2), (219, 1), (220, 1), (221, 21), (222, 2), (223, 2),
    (224, 1), (225, 1), (227, 21), (228, 2), (229, 2), (230, 1),
    (242, 21), (243, 2), (244, 2), (245, 1), (266, 6), (270, 1),
    (271, 6), (275, 1), (307, 1), (314, 1), (319, 1), (479, 2),
    (480, 1), (484, 1), (487, 2), (488, 1), (492, 1), (495, 2),
    (496, 1), (500, 1), (504, 2), (505, 1), (508, 1), (529, 2),
    (530, 1), (533, 1), (546, 1), (547, 1)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node37_checked : check (⟨[(235, -1)], -1⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 22⟩ :: rows) node37 = true :=
  by decide +kernel

private def node3 : Refutation 314 :=
  .split 235 0 node4 node37

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node3_checked : check (⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 22⟩ :: rows) node3 = true :=
  Bool.and_eq_true_iff.mpr ⟨node4_checked, node37_checked⟩

private def node38 : Refutation 314 :=
  (.combination [
    (0, 12), (2, 2), (3, 1), (122, 2), (123, 1), (209, 9),
    (211, 21), (212, 2), (213, 2), (214, 1), (215, 21), (216, 2),
    (217, 2), (218, 1), (226, 21), (227, 2), (228, 2), (229, 1),
    (230, 21), (231, 2), (232, 2), (233, 1), (235, 1), (240, 1),
    (241, 21), (242, 2), (243, 2), (244, 1), (275, 6), (279, 1),
    (280, 6), (284, 1), (304, 1), (309, 1), (320, 1), (478, 2),
    (479, 1), (483, 1), (486, 2), (487, 1), (491, 1), (503, 2),
    (504, 1), (507, 1), (512, 2), (513, 1), (517, 1), (528, 2),
    (529, 1), (532, 1), (547, 1), (548, 1)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node38_checked : check (⟨[(275, -1)], -1⟩ :: ⟨[(224, 1)], 22⟩ :: rows) node38 = true :=
  by decide +kernel

private def node2 : Refutation 314 :=
  .split 275 0 node3 node38

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node2_checked : check (⟨[(224, 1)], 22⟩ :: rows) node2 = true :=
  Bool.and_eq_true_iff.mpr ⟨node3_checked, node38_checked⟩

private def node39 : Refutation 314 :=
  (.combination [
    (0, 90), (1, 254), (2, 127), (36, 20), (37, 20), (50, 20),
    (52, 20), (55, 20), (58, 20), (62, 20), (77, 20), (78, 20),
    (82, 20), (84, 20), (88, 20), (95, 20), (96, 20), (102, 20),
    (109, 20), (114, 20), (121, 224), (122, 127), (127, 6), (133, 6),
    (139, 6), (145, 6), (146, 6), (152, 6), (158, 6), (160, 6),
    (163, 6), (164, 6), (171, 6), (176, 6), (177, 6), (182, 6),
    (184, 6), (193, 6), (194, 6), (208, 1053), (210, 2541), (211, 254),
    (212, 242), (213, 115), (214, 2541), (215, 254), (216, 242), (217, 115),
    (218, 41), (219, 609), (220, 70), (221, 58), (222, 23), (223, 75),
    (225, 2577), (226, 314), (227, 224), (228, 87), (229, 126), (230, 24),
    (231, 12), (234, 68), (235, 750), (236, 140), (237, 50), (239, 30),
    (240, 2577), (241, 314), (242, 224), (243, 87), (244, 750), (245, 140),
    (246, 50), (248, 40), (265, 24), (267, 42), (268, 11), (269, 24),
    (270, 24), (271, 60), (272, 18), (273, 21), (274, 24), (276, 60),
    (278, 14), (286, 60), (288, 10), (303, 52), (304, 18), (305, 57),
    (308, 86), (310, 40), (312, 1), (317, 1), (318, 40), (319, 86),
    (332, 6), (333, 6), (334, 6), (335, 20), (336, 40), (337, 6),
    (338, 20), (339, 40), (340, 20), (341, 40), (342, 20), (343, 40),
    (350, 12), (353, 12), (356, 12), (359, 12), (368, 6), (370, 6),
    (372, 6), (377, 6), (390, 12), (391, 18), (392, 18), (404, 20),
    (405, 6), (477, 266), (478, 139), (479, 12), (481, 6), (482, 133),
    (483, 6), (485, 266), (486, 139), (487, 12), (489, 6), (490, 133),
    (491, 6), (493, 82), (494, 47), (495, 12), (497, 6), (498, 41),
    (499, 6), (502, 374), (503, 237), (504, 100), (505, 50), (506, 187),
    (507, 50), (509, 20), (511, 36), (512, 24), (513, 12), (515, 6),
    (516, 18), (517, 6), (519, 200), (520, 150), (521, 100), (522, 50),
    (523, 100), (524, 50), (526, 20), (527, 374), (528, 237), (529, 100),
    (530, 50), (531, 187), (532, 50), (534, 20), (535, 200), (536, 150),
    (537, 100), (538, 50), (539, 100), (540, 50), (542, 20), (544, 81),
    (545, 115), (546, 108), (547, 70), (548, 100)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node39_checked : check (⟨[(224, -1)], -23⟩ :: rows) node39 = true :=
  by decide +kernel

private def certificate : Refutation 314 :=
  .split 224 22 node2 node39

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem checked : check (rows) certificate = true :=
  Bool.and_eq_true_iff.mpr ⟨node2_checked, node39_checked⟩

private theorem no_profile (x : Fin 314 → ℤ) (h : ∀ r ∈ rows, lhs x r ≤ r.rhs) : False :=
  false_of_checked x rows certificate checked h

open D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
open Q9DisconnectedRowCatalogue

def layout : Bool → Finset Q9MonochromaticProfiles.Mask
  | false => {0, 6, 9}
  | true => {3, 5, 10, 12, 15}

private def exposures : List (Bool × Q9MonochromaticProfiles.Mask) := [(false, 0), (false, 9), (false, 6), (true, 3), (true, 5), (true, 10), (true, 12), (true, 15)]

private def columns : Vector Q9ProfileRows.Variable 314 :=
  ⟨profileColumns layout exposures, by decide +kernel⟩

private def specs : List Spec := [
  .chosenSum false true,
  .oppositeSum false true,
  .freeSum false false,
  .edgeSum false 0 true,
  .edgeSum false 0 false,
  .edgeSum false 1 true,
  .edgeSum false 2 true,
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
  .edgeSource false 1 0,
  .edgeTarget false 1 1,
  .edgeTarget false 1 2,
  .edgeSource false 1 3,
  .chosenDegree false 2 true,
  .chosenDegree false 2 false,
  .oppositeDegree false 2 true,
  .oppositeDegree false 2 false,
  .edgeTarget false 2 0,
  .edgeSource false 2 1,
  .edgeTarget false 2 3,
  .chosenDegree false 3 true,
  .oppositeDegree false 3 true,
  .oppositeDegree false 3 false,
  .edgeSource false 3 0,
  .edgeSource false 3 1,
  .edgeSource false 3 2,
  .edgeSource false 3 3,
  .chosenDegree false 4 true,
  .chosenDegree false 4 false,
  .oppositeDegree false 4 true,
  .oppositeDegree false 4 false,
  .edgeTarget false 4 0,
  .edgeSource false 4 2,
  .edgeSource false 4 3,
  .edgeTarget false 4 3,
  .chosenDegree false 5 true,
  .oppositeDegree false 5 true,
  .oppositeDegree false 5 false,
  .edgeSource false 5 0,
  .edgeSource false 5 1,
  .edgeSource false 5 2,
  .edgeSource false 5 3,
  .chosenDegree false 6 false,
  .oppositeDegree false 6 true,
  .edgeTarget false 6 0,
  .edgeTarget false 6 1,
  .edgeTarget false 6 2,
  .edgeTarget false 6 3,
  .chosenDegree false 7 true,
  .chosenDegree false 7 false,
  .oppositeDegree false 7 true,
  .oppositeDegree false 7 false,
  .edgeTarget false 7 1,
  .edgeTarget false 7 2,
  .edgeTarget false 7 3,
  .chosenDegree false 8 true,
  .chosenDegree false 8 false,
  .oppositeDegree false 8 true,
  .oppositeDegree false 8 false,
  .edgeSource false 8 0,
  .edgeTarget false 8 1,
  .edgeTarget false 8 2,
  .edgeSource false 8 3,
  .chosenDegree false 9 false,
  .oppositeDegree false 9 true,
  .edgeTarget false 9 0,
  .edgeTarget false 9 1,
  .edgeTarget false 9 2,
  .edgeTarget false 9 3,
  .chosenDegree false 10 true,
  .oppositeDegree false 10 true,
  .edgeSource false 10 0,
  .edgeSource false 10 1,
  .edgeSource false 10 2,
  .edgeSource false 10 3,
  .chosenDegree false 11 true,
  .chosenDegree false 11 false,
  .oppositeDegree false 11 false,
  .edgeTarget false 11 0,
  .edgeTarget false 11 2,
  .edgeTarget false 11 3,
  .chosenDegree false 12 true,
  .oppositeDegree false 12 true,
  .oppositeDegree false 12 false,
  .edgeSource false 12 0,
  .edgeSource false 12 1,
  .edgeSource false 12 2,
  .edgeSource false 12 3,
  .chosenDegree false 13 true,
  .chosenDegree false 13 false,
  .oppositeDegree false 13 true,
  .oppositeDegree false 13 false,
  .edgeTarget false 13 0,
  .edgeTarget false 13 1,
  .edgeSource false 13 2,
  .edgeTarget false 13 3,
  .chosenDegree false 14 false,
  .oppositeDegree false 14 true,
  .oppositeDegree false 14 false,
  .edgeTarget false 14 0,
  .edgeTarget false 14 1,
  .edgeTarget false 14 2,
  .edgeSource false 14 3,
  .chosenDegree false 15 true,
  .chosenDegree false 15 false,
  .oppositeDegree false 15 true,
  .edgeSource false 15 0,
  .edgeSource false 15 1,
  .edgeSource false 15 2,
  .edgeSource false 15 3,
  .chosenSum true true,
  .oppositeSum true true,
  .freeSum true true,
  .edgeSum true 0 false,
  .edgeSum true 1 false,
  .edgeSum true 2 false,
  .chosenDegree true 0 true,
  .oppositeDegree true 0 false,
  .edgeSource true 0 1,
  .edgeSource true 0 2,
  .chosenDegree true 1 true,
  .oppositeDegree true 1 true,
  .oppositeDegree true 1 false,
  .edgeSource true 1 0,
  .edgeTarget true 1 0,
  .chosenDegree true 2 true,
  .chosenDegree true 2 false,
  .oppositeDegree true 2 true,
  .oppositeDegree true 2 false,
  .edgeTarget true 2 1,
  .edgeTarget true 2 2,
  .chosenDegree true 3 false,
  .oppositeDegree true 3 true,
  .oppositeDegree true 3 false,
  .edgeTarget true 3 0,
  .edgeTarget true 3 1,
  .edgeTarget true 3 2,
  .edgeTarget true 3 3,
  .chosenDegree true 4 true,
  .chosenDegree true 4 false,
  .oppositeDegree true 4 true,
  .oppositeDegree true 4 false,
  .edgeTarget true 4 1,
  .edgeTarget true 4 2,
  .chosenDegree true 5 false,
  .oppositeDegree true 5 true,
  .oppositeDegree true 5 false,
  .edgeTarget true 5 0,
  .edgeTarget true 5 1,
  .edgeTarget true 5 2,
  .chosenDegree true 6 true,
  .oppositeDegree true 6 false,
  .edgeSource true 6 1,
  .edgeSource true 6 2,
  .chosenDegree true 7 true,
  .oppositeDegree true 7 true,
  .edgeSource true 7 0,
  .edgeTarget true 7 0,
  .chosenDegree true 8 true,
  .oppositeDegree true 8 true,
  .oppositeDegree true 8 false,
  .edgeSource true 8 3,
  .edgeTarget true 8 3,
  .chosenDegree true 9 true,
  .oppositeDegree true 9 false,
  .edgeSource true 9 0,
  .edgeSource true 9 3,
  .chosenDegree true 10 false,
  .oppositeDegree true 10 true,
  .oppositeDegree true 10 false,
  .edgeTarget true 10 0,
  .edgeTarget true 10 1,
  .edgeTarget true 10 2,
  .edgeTarget true 10 3,
  .chosenDegree true 11 true,
  .chosenDegree true 11 false,
  .oppositeDegree true 11 true,
  .edgeTarget true 11 1,
  .edgeSource true 11 2,
  .chosenDegree true 12 false,
  .oppositeDegree true 12 true,
  .edgeTarget true 12 1,
  .edgeTarget true 12 2,
  .edgeTarget true 12 3,
  .chosenDegree true 13 true,
  .chosenDegree true 13 false,
  .oppositeDegree true 13 true,
  .edgeSource true 13 1,
  .edgeTarget true 13 2,
  .chosenDegree true 14 true,
  .chosenDegree true 14 false,
  .oppositeDegree true 14 true,
  .edgeSource true 14 3,
  .edgeTarget true 14 3,
  .chosenDegree true 15 false,
  .oppositeDegree true 15 true,
  .oppositeDegree true 15 false,
  .directionSum true,
  .totalCap 0,
  .mixedOneHot 1 false,
  .mixedChosen false 1 false,
  .mixedChosen true 1 false,
  .mixedOpposite 1,
  .mixedOneHot 2 false,
  .mixedChosen false 2 false,
  .mixedChosen true 2 false,
  .mixedOpposite 2,
  .totalCap 3,
  .mixedOneHot 4 false,
  .mixedChosen false 4 false,
  .mixedChosen true 4 false,
  .mixedOpposite 4,
  .totalCap 5,
  .totalCap 6,
  .mixedOneHot 7 false,
  .mixedChosen false 7 false,
  .mixedChosen true 7 false,
  .mixedOpposite 7,
  .mixedOneHot 8 false,
  .mixedChosen false 8 false,
  .mixedChosen true 8 false,
  .mixedOpposite 8,
  .totalCap 9,
  .totalCap 10,
  .mixedOneHot 11 false,
  .mixedChosen false 11 false,
  .mixedChosen true 11 false,
  .mixedOpposite 11,
  .totalCap 12,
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
  .exposureLink false 0 3,
  .exposureLink false 0 0,
  .exposureLink false 0 1,
  .exposureLink false 0 2,
  .exposureCap false 0,
  .exposureLink false 9 3,
  .exposureLink false 9 1,
  .exposureLink false 9 2,
  .exposureCap false 9,
  .exposureLink false 6 2,
  .exposureLink false 6 1,
  .exposureLink false 6 3,
  .exposureLink false 6 0,
  .exposureCap false 6,
  .exposureLink true 3 1,
  .exposureLink true 3 0,
  .exposureLink true 3 3,
  .exposureLink true 3 2,
  .exposureCap true 3,
  .exposureLink true 5 2,
  .exposureLink true 5 0,
  .exposureLink true 5 3,
  .exposureLink true 5 1,
  .exposureCap true 5,
  .exposureLink true 10 1,
  .exposureLink true 10 3,
  .exposureLink true 10 0,
  .exposureLink true 10 2,
  .exposureCap true 10,
  .exposureLink true 12 2,
  .exposureLink true 12 3,
  .exposureLink true 12 0,
  .exposureLink true 12 1,
  .exposureCap true 12,
  .exposureLink true 15 2,
  .exposureLink true 15 1,
  .exposureLink true 15 0,
  .exposureLink true 15 3,
  .exposureCap true 15,
  .midpointBank 0 3 1 0 1,
  .midpointBank 0 3 2 1 0,
  .midpointBank 0 5 1 0 2,
  .midpointBank 0 5 4 2 0,
  .midpointBank 0 10 8 3 1,
  .midpointBank 0 10 2 1 3,
  .midpointBank 0 12 8 3 2,
  .midpointBank 0 12 4 2 3,
  .midpointBank 6 10 2 2 3,
  .midpointBank 6 12 4 1 3,
  .midpointBank 6 15 7 0 3,
  .midpointBank 9 5 1 3 2,
  .midpointBank 9 10 8 0 1,
  .midpointJoint 0 3 1 0 1,
  .midpointJoint 0 5 4 2 0,
  .midpointJoint 0 10 8 3 1,
  .midpointJoint 0 12 8 3 2,
  .midpointJoint 0 12 4 2 3,
  .midpointJoint 9 3 1 3 1,
  .midpointJoint 9 3 11 1 3,
  .midpointJoint 9 5 13 2 3,
  .midpointJoint 9 10 8 0 1,
  .midpointJoint 9 10 11 1 0,
  .midpointJoint 9 15 11 1 2,
  .midpointJoint 9 15 13 2 1,
  .midpointJoint 6 3 2 2 0,
  .midpointJoint 6 3 7 0 2,
  .midpointJoint 6 5 4 1 0,
  .midpointJoint 6 10 14 3 2,
  .midpointJoint 6 12 4 1 3,
  .midpointJoint 6 15 14 3 0,
  .crossOpposite false 0 0,
  .crossOpposite false 0 1,
  .crossOpposite false 0 2,
  .crossOpposite false 0 3,
  .crossOpposite false 6 0,
  .crossOpposite false 6 1,
  .crossOpposite false 6 2,
  .crossOpposite false 6 3,
  .crossOpposite false 9 0,
  .crossOpposite false 9 1,
  .crossOpposite false 9 2,
  .crossOpposite false 9 3,
  .receiver false 1,
  .receiver false 2,
  .receiver false 4,
  .mixedFree false 7,
  .receiver false 7,
  .receiver false 8,
  .mixedFree false 11,
  .receiver false 11,
  .mixedFree false 13,
  .receiver false 13,
  .mixedFree false 14,
  .receiver false 14,
  .exposedForeign false 0 0,
  .exposedForeign false 9 0,
  .exposedForeign false 6 0,
  .crossOpposite true 3 0,
  .crossOpposite true 3 1,
  .edgeOverlap true 3 2,
  .crossOpposite true 5 0,
  .edgeOverlap true 5 1,
  .crossOpposite true 5 1,
  .crossOpposite true 5 2,
  .edgeOverlap true 5 3,
  .edgeOverlap true 10 0,
  .crossOpposite true 10 1,
  .edgeOverlap true 10 2,
  .crossOpposite true 10 2,
  .crossOpposite true 10 3,
  .edgeOverlap true 12 0,
  .edgeOverlap true 12 1,
  .crossOpposite true 12 2,
  .crossOpposite true 12 3,
  .crossOpposite true 15 0,
  .edgeOverlap true 15 1,
  .crossOpposite true 15 1,
  .crossOpposite true 15 3,
  .mixedFree true 1,
  .receiver true 1,
  .mixedFree true 2,
  .receiver true 2,
  .mixedFree true 4,
  .receiver true 4,
  .mixedFiveOpposite true 4,
  .mixedFree true 7,
  .mixedFiveOpposite true 7,
  .mixedFree true 8,
  .receiver true 8,
  .mixedFree true 11,
  .mixedFiveOpposite true 11,
  .mixedFree true 13,
  .mixedFree true 14,
  .exposedFree true 3 0,
  .exposedFree true 5 0,
  .exposedFree true 10 0,
  .exposedFree true 12 0,
  .exposedFree true 15 0,
  .exposedForeign true 15 0,
  .nonneg (.chosen false 12),
  .nonneg (.chosen true 0),
  .nonneg (.chosen true 6),
  .nonneg (.chosen true 9),
  .nonneg (.opposite false 3),
  .nonneg (.opposite false 5),
  .nonneg (.opposite false 10),
  .nonneg (.opposite false 12),
  .nonneg (.opposite false 15),
  .nonneg (.opposite true 0),
  .nonneg (.opposite true 6),
  .nonneg (.free false 3),
  .nonneg (.free false 5),
  .nonneg (.free false 10),
  .nonneg (.free false 12),
  .nonneg (.free false 15),
  .nonneg (.free true 0),
  .nonneg (.edge false 1 0),
  .nonneg (.edge false 1 1),
  .nonneg (.edge false 1 2),
  .nonneg (.edge false 1 3),
  .nonneg (.edge false 2 0),
  .nonneg (.edge false 2 3),
  .nonneg (.edge false 3 0),
  .nonneg (.edge false 4 0),
  .nonneg (.edge false 4 1),
  .nonneg (.edge false 4 2),
  .nonneg (.edge false 4 3),
  .nonneg (.edge false 5 0),
  .nonneg (.edge false 7 0),
  .nonneg (.edge false 7 1),
  .nonneg (.edge false 7 2),
  .nonneg (.edge false 7 3),
  .nonneg (.edge false 8 0),
  .nonneg (.edge false 8 2),
  .nonneg (.edge false 8 3),
  .nonneg (.edge false 10 3),
  .nonneg (.edge false 11 0),
  .nonneg (.edge false 11 1),
  .nonneg (.edge false 11 2),
  .nonneg (.edge false 11 3),
  .nonneg (.edge false 12 1),
  .nonneg (.edge false 12 3),
  .nonneg (.edge false 13 0),
  .nonneg (.edge false 13 2),
  .nonneg (.edge false 13 3),
  .nonneg (.edge false 14 0),
  .nonneg (.edge false 14 3),
  .nonneg (.edge false 15 0),
  .nonneg (.edge false 15 1),
  .nonneg (.edge true 0 0),
  .nonneg (.edge true 0 1),
  .nonneg (.edge true 0 2),
  .nonneg (.edge true 0 3),
  .nonneg (.edge true 1 0),
  .nonneg (.edge true 1 1),
  .nonneg (.edge true 1 2),
  .nonneg (.edge true 2 0),
  .nonneg (.edge true 2 1),
  .nonneg (.edge true 2 3),
  .nonneg (.edge true 4 0),
  .nonneg (.edge true 4 2),
  .nonneg (.edge true 4 3),
  .nonneg (.edge true 6 0),
  .nonneg (.edge true 6 1),
  .nonneg (.edge true 6 2),
  .nonneg (.edge true 6 3),
  .nonneg (.edge true 7 1),
  .nonneg (.edge true 7 2),
  .nonneg (.edge true 7 3),
  .nonneg (.edge true 8 1),
  .nonneg (.edge true 8 2),
  .nonneg (.edge true 8 3),
  .nonneg (.edge true 9 0),
  .nonneg (.edge true 9 1),
  .nonneg (.edge true 9 2),
  .nonneg (.edge true 9 3),
  .nonneg (.edge true 11 0),
  .nonneg (.edge true 11 2),
  .nonneg (.edge true 11 3),
  .nonneg (.edge true 13 0),
  .nonneg (.edge true 13 1),
  .nonneg (.edge true 13 3),
  .nonneg (.edge true 14 0),
  .nonneg (.edge true 14 1),
  .nonneg (.edge true 14 2),
  .nonneg (.edge true 15 1),
  .nonneg (.edge true 15 2),
  .nonneg (.mix 1 1 1),
  .nonneg (.mix 1 1 2),
  .nonneg (.mix 1 1 3),
  .nonneg (.mix 1 1 4),
  .nonneg (.mix 1 1 5),
  .nonneg (.mix 1 2 1),
  .nonneg (.mix 1 2 2),
  .nonneg (.mix 1 3 1),
  .nonneg (.mix 2 1 1),
  .nonneg (.mix 2 1 2),
  .nonneg (.mix 2 1 3),
  .nonneg (.mix 2 1 4),
  .nonneg (.mix 2 1 5),
  .nonneg (.mix 2 2 1),
  .nonneg (.mix 2 2 2),
  .nonneg (.mix 2 3 1),
  .nonneg (.mix 4 1 1),
  .nonneg (.mix 4 1 2),
  .nonneg (.mix 4 1 3),
  .nonneg (.mix 4 1 4),
  .nonneg (.mix 4 1 5),
  .nonneg (.mix 4 2 1),
  .nonneg (.mix 4 2 2),
  .nonneg (.mix 4 3 1),
  .nonneg (.mix 4 5 1),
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
  .nonneg (.mix 8 1 5),
  .nonneg (.mix 8 2 1),
  .nonneg (.mix 8 2 2),
  .nonneg (.mix 8 3 1),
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
  .nonneg (.mix 14 5 1),
  .chosenZero false 3,
  .chosenZero false 5,
  .chosenZero false 10,
  .chosenZero false 12,
  .chosenZero false 15,
  .chosenZero true 0,
  .chosenZero true 6,
  .chosenZero true 9,
  .chosenUpperMixed true 11,
  .mixUpper 7 3 1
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

end Q9DisconnectedEightReplay64
