/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9DisconnectedEightReplay66
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact integer refutation for a disconnected eight-pure representative. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9IntegerProfileReplay
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9DisconnectedRowCatalogue

-- Generated from disconnected-exact.jsonl line 66 by generate.py.
-- Pure false masks [5, 6, 9, 10] and pure true masks [0, 3, 12, 15].
-- Row comments name the source and its explicit colour, mask and axis arguments.
-- Lean checks the annotations against the exact sparse rows and layout.

/-! Verified row and integer certificates for a transverse orbit representative. -/

set_option autoImplicit false

namespace Q9DisconnectedEightReplay66
open D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9IntegerProfileReplay

private def rows : List (Row 314) := [
  -- 0 matrix[0] lower · Q9ProfileRows.chosen_sum(false) [equality, right ≤ left]
  ⟨[(0, -1), (1, -1), (2, -1), (3, -1), (4, -1), (5, -1), (6, -1), (7, -1), (8, -1), (9, -1), (10, -1), (11, -1), (12, -1), (13, -1), (14, -1), (15, -1), (224, 3)], 0⟩,
  -- 1 matrix[1] lower · Q9ProfileRows.opposite_sum(false) [equality, right ≤ left]
  ⟨[(32, -1), (33, -1), (34, -1), (35, -1), (36, -1), (37, -1), (38, -1), (39, -1), (40, -1), (41, -1), (42, -1), (43, -1), (44, -1), (45, -1), (46, -1), (47, -1), (224, 3)], 0⟩,
  -- 2 matrix[2] lower · Q9ProfileRows.free_sum(false) [equality, right ≤ left]
  ⟨[(64, -1), (65, -1), (66, -1), (67, -1), (68, -1), (69, -1), (70, -1), (71, -1), (72, -1), (73, -1), (74, -1), (75, -1), (76, -1), (77, -1), (78, -1), (79, -1), (224, 5)], 0⟩,
  -- 3 matrix[2] upper · Q9ProfileRows.free_sum(false) [equality, left ≤ right]
  ⟨[(64, 1), (65, 1), (66, 1), (67, 1), (68, 1), (69, 1), (70, 1), (71, 1), (72, 1), (73, 1), (74, 1), (75, 1), (76, 1), (77, 1), (78, 1), (79, 1), (224, -5)], 0⟩,
  -- 4 matrix[3] lower · Q9ProfileRows.edge_sum(false, 0) [equality, right ≤ left]
  ⟨[(96, -1), (100, -1), (104, -1), (108, -1), (112, -1), (116, -1), (120, -1), (124, -1), (128, -1), (132, -1), (136, -1), (140, -1), (144, -1), (148, -1), (152, -1), (156, -1), (224, 1)], 0⟩,
  -- 5 matrix[3] upper · Q9ProfileRows.edge_sum(false, 0) [equality, left ≤ right]
  ⟨[(96, 1), (100, 1), (104, 1), (108, 1), (112, 1), (116, 1), (120, 1), (124, 1), (128, 1), (132, 1), (136, 1), (140, 1), (144, 1), (148, 1), (152, 1), (156, 1), (224, -1)], 0⟩,
  -- 6 matrix[4] lower · Q9ProfileRows.edge_sum(false, 1) [equality, right ≤ left]
  ⟨[(97, -1), (101, -1), (105, -1), (109, -1), (113, -1), (117, -1), (121, -1), (125, -1), (129, -1), (133, -1), (137, -1), (141, -1), (145, -1), (149, -1), (153, -1), (157, -1), (224, 1)], 0⟩,
  -- 7 matrix[4] upper · Q9ProfileRows.edge_sum(false, 1) [equality, left ≤ right]
  ⟨[(97, 1), (101, 1), (105, 1), (109, 1), (113, 1), (117, 1), (121, 1), (125, 1), (129, 1), (133, 1), (137, 1), (141, 1), (145, 1), (149, 1), (153, 1), (157, 1), (224, -1)], 0⟩,
  -- 8 matrix[5] lower · Q9ProfileRows.edge_sum(false, 2) [equality, right ≤ left]
  ⟨[(98, -1), (102, -1), (106, -1), (110, -1), (114, -1), (118, -1), (122, -1), (126, -1), (130, -1), (134, -1), (138, -1), (142, -1), (146, -1), (150, -1), (154, -1), (158, -1), (224, 1)], 0⟩,
  -- 9 matrix[5] upper · Q9ProfileRows.edge_sum(false, 2) [equality, left ≤ right]
  ⟨[(98, 1), (102, 1), (106, 1), (110, 1), (114, 1), (118, 1), (122, 1), (126, 1), (130, 1), (134, 1), (138, 1), (142, 1), (146, 1), (150, 1), (154, 1), (158, 1), (224, -1)], 0⟩,
  -- 10 matrix[6] lower · Q9ProfileRows.edge_sum(false, 3) [equality, right ≤ left]
  ⟨[(99, -1), (103, -1), (107, -1), (111, -1), (115, -1), (119, -1), (123, -1), (127, -1), (131, -1), (135, -1), (139, -1), (143, -1), (147, -1), (151, -1), (155, -1), (159, -1), (224, 1)], 0⟩,
  -- 11 matrix[7] lower · Q9ProfileRows.chosen_degree(false, 0) [equality, right ≤ left]
  ⟨[(0, -3), (64, 1), (96, 1), (97, 1), (98, 1), (99, 1)], 0⟩,
  -- 12 matrix[8] lower · Q9ProfileRows.opposite_degree(false, 0) [equality, right ≤ left]
  ⟨[(32, -3), (64, 1), (100, 1), (105, 1), (114, 1), (131, 1)], 0⟩,
  -- 13 matrix[8] upper · Q9ProfileRows.opposite_degree(false, 0) [equality, left ≤ right]
  ⟨[(32, 3), (64, -1), (100, -1), (105, -1), (114, -1), (131, -1)], 0⟩,
  -- 14 matrix[9] upper · Q9ProfileRows.edge_source(false, 0, 0)
  ⟨[(0, -1), (96, 1)], 0⟩,
  -- 15 matrix[17] upper · Q9ProfileRows.edge_source(false, 0, 2)
  ⟨[(0, -1), (98, 1)], 0⟩,
  -- 16 matrix[21] upper · Q9ProfileRows.edge_source(false, 0, 3)
  ⟨[(0, -1), (99, 1)], 0⟩,
  -- 17 matrix[25] lower · Q9ProfileRows.chosen_degree(false, 1) [equality, right ≤ left]
  ⟨[(1, -3), (65, 1), (100, 1), (101, 1), (102, 1), (103, 1)], 0⟩,
  -- 18 matrix[25] upper · Q9ProfileRows.chosen_degree(false, 1) [equality, left ≤ right]
  ⟨[(1, 3), (65, -1), (100, -1), (101, -1), (102, -1), (103, -1)], 0⟩,
  -- 19 matrix[26] lower · Q9ProfileRows.opposite_degree(false, 1) [equality, right ≤ left]
  ⟨[(33, -3), (65, 1), (96, 1), (109, 1), (118, 1), (135, 1)], 0⟩,
  -- 20 matrix[26] upper · Q9ProfileRows.opposite_degree(false, 1) [equality, left ≤ right]
  ⟨[(33, 3), (65, -1), (96, -1), (109, -1), (118, -1), (135, -1)], 0⟩,
  -- 21 matrix[28] upper · Q9ProfileRows.edge_target(false, 1, 0)
  ⟨[(32, -1), (100, 1)], 0⟩,
  -- 22 matrix[32] upper · Q9ProfileRows.edge_target(false, 1, 1)
  ⟨[(35, -1), (101, 1)], 0⟩,
  -- 23 matrix[35] upper · Q9ProfileRows.edge_source(false, 1, 2)
  ⟨[(1, -1), (102, 1)], 0⟩,
  -- 24 matrix[43] lower · Q9ProfileRows.chosen_degree(false, 2) [equality, right ≤ left]
  ⟨[(2, -3), (66, 1), (104, 1), (105, 1), (106, 1), (107, 1)], 0⟩,
  -- 25 matrix[43] upper · Q9ProfileRows.chosen_degree(false, 2) [equality, left ≤ right]
  ⟨[(2, 3), (66, -1), (104, -1), (105, -1), (106, -1), (107, -1)], 0⟩,
  -- 26 matrix[44] lower · Q9ProfileRows.opposite_degree(false, 2) [equality, right ≤ left]
  ⟨[(34, -3), (66, 1), (97, 1), (108, 1), (122, 1), (139, 1)], 0⟩,
  -- 27 matrix[44] upper · Q9ProfileRows.opposite_degree(false, 2) [equality, left ≤ right]
  ⟨[(34, 3), (66, -1), (97, -1), (108, -1), (122, -1), (139, -1)], 0⟩,
  -- 28 matrix[46] upper · Q9ProfileRows.edge_target(false, 2, 0)
  ⟨[(35, -1), (104, 1)], 0⟩,
  -- 29 matrix[50] upper · Q9ProfileRows.edge_target(false, 2, 1)
  ⟨[(32, -1), (105, 1)], 0⟩,
  -- 30 matrix[53] upper · Q9ProfileRows.edge_source(false, 2, 2)
  ⟨[(2, -1), (106, 1)], 0⟩,
  -- 31 matrix[61] lower · Q9ProfileRows.chosen_degree(false, 3) [equality, right ≤ left]
  ⟨[(3, -3), (67, 1), (108, 1), (109, 1), (110, 1), (111, 1)], 0⟩,
  -- 32 matrix[62] lower · Q9ProfileRows.opposite_degree(false, 3) [equality, right ≤ left]
  ⟨[(35, -3), (67, 1), (101, 1), (104, 1), (126, 1), (143, 1)], 0⟩,
  -- 33 matrix[62] upper · Q9ProfileRows.opposite_degree(false, 3) [equality, left ≤ right]
  ⟨[(35, 3), (67, -1), (101, -1), (104, -1), (126, -1), (143, -1)], 0⟩,
  -- 34 matrix[63] upper · Q9ProfileRows.edge_source(false, 3, 0)
  ⟨[(3, -1), (108, 1)], 0⟩,
  -- 35 matrix[67] upper · Q9ProfileRows.edge_source(false, 3, 1)
  ⟨[(3, -1), (109, 1)], 0⟩,
  -- 36 matrix[71] upper · Q9ProfileRows.edge_source(false, 3, 2)
  ⟨[(3, -1), (110, 1)], 0⟩,
  -- 37 matrix[75] upper · Q9ProfileRows.edge_source(false, 3, 3)
  ⟨[(3, -1), (111, 1)], 0⟩,
  -- 38 matrix[79] lower · Q9ProfileRows.chosen_degree(false, 4) [equality, right ≤ left]
  ⟨[(4, -3), (68, 1), (112, 1), (113, 1), (114, 1), (115, 1)], 0⟩,
  -- 39 matrix[79] upper · Q9ProfileRows.chosen_degree(false, 4) [equality, left ≤ right]
  ⟨[(4, 3), (68, -1), (112, -1), (113, -1), (114, -1), (115, -1)], 0⟩,
  -- 40 matrix[80] lower · Q9ProfileRows.opposite_degree(false, 4) [equality, right ≤ left]
  ⟨[(36, -3), (68, 1), (98, 1), (116, 1), (121, 1), (147, 1)], 0⟩,
  -- 41 matrix[80] upper · Q9ProfileRows.opposite_degree(false, 4) [equality, left ≤ right]
  ⟨[(36, 3), (68, -1), (98, -1), (116, -1), (121, -1), (147, -1)], 0⟩,
  -- 42 matrix[90] upper · Q9ProfileRows.edge_target(false, 4, 2)
  ⟨[(32, -1), (114, 1)], 0⟩,
  -- 43 matrix[94] upper · Q9ProfileRows.edge_target(false, 4, 3)
  ⟨[(44, -1), (115, 1)], 0⟩,
  -- 44 matrix[97] upper · Q9ProfileRows.chosen_degree(false, 5) [equality, left ≤ right]
  ⟨[(5, 3), (69, -1), (116, -1), (117, -1), (118, -1), (119, -1)], 0⟩,
  -- 45 matrix[98] lower · Q9ProfileRows.opposite_degree(false, 5) [equality, right ≤ left]
  ⟨[(37, -3), (69, 1), (102, 1), (112, 1), (125, 1), (151, 1)], 0⟩,
  -- 46 matrix[98] upper · Q9ProfileRows.opposite_degree(false, 5) [equality, left ≤ right]
  ⟨[(37, 3), (69, -1), (102, -1), (112, -1), (125, -1), (151, -1)], 0⟩,
  -- 47 matrix[100] upper · Q9ProfileRows.edge_target(false, 5, 0)
  ⟨[(36, -1), (116, 1)], 0⟩,
  -- 48 matrix[104] upper · Q9ProfileRows.edge_target(false, 5, 1)
  ⟨[(39, -1), (117, 1)], 0⟩,
  -- 49 matrix[108] upper · Q9ProfileRows.edge_target(false, 5, 2)
  ⟨[(33, -1), (118, 1)], 0⟩,
  -- 50 matrix[112] upper · Q9ProfileRows.edge_target(false, 5, 3)
  ⟨[(45, -1), (119, 1)], 0⟩,
  -- 51 matrix[115] upper · Q9ProfileRows.chosen_degree(false, 6) [equality, left ≤ right]
  ⟨[(6, 3), (70, -1), (120, -1), (121, -1), (122, -1), (123, -1)], 0⟩,
  -- 52 matrix[116] lower · Q9ProfileRows.opposite_degree(false, 6) [equality, right ≤ left]
  ⟨[(38, -3), (70, 1), (106, 1), (113, 1), (124, 1), (155, 1)], 0⟩,
  -- 53 matrix[116] upper · Q9ProfileRows.opposite_degree(false, 6) [equality, left ≤ right]
  ⟨[(38, 3), (70, -1), (106, -1), (113, -1), (124, -1), (155, -1)], 0⟩,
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
  -- 62 matrix[135] upper · Q9ProfileRows.edge_source(false, 7, 0)
  ⟨[(7, -1), (124, 1)], 0⟩,
  -- 63 matrix[139] upper · Q9ProfileRows.edge_source(false, 7, 1)
  ⟨[(7, -1), (125, 1)], 0⟩,
  -- 64 matrix[144] upper · Q9ProfileRows.edge_target(false, 7, 2)
  ⟨[(35, -1), (126, 1)], 0⟩,
  -- 65 matrix[148] upper · Q9ProfileRows.edge_target(false, 7, 3)
  ⟨[(47, -1), (127, 1)], 0⟩,
  -- 66 matrix[151] lower · Q9ProfileRows.chosen_degree(false, 8) [equality, right ≤ left]
  ⟨[(8, -3), (72, 1), (128, 1), (129, 1), (130, 1), (131, 1)], 0⟩,
  -- 67 matrix[151] upper · Q9ProfileRows.chosen_degree(false, 8) [equality, left ≤ right]
  ⟨[(8, 3), (72, -1), (128, -1), (129, -1), (130, -1), (131, -1)], 0⟩,
  -- 68 matrix[152] lower · Q9ProfileRows.opposite_degree(false, 8) [equality, right ≤ left]
  ⟨[(40, -3), (72, 1), (99, 1), (132, 1), (137, 1), (146, 1)], 0⟩,
  -- 69 matrix[152] upper · Q9ProfileRows.opposite_degree(false, 8) [equality, left ≤ right]
  ⟨[(40, 3), (72, -1), (99, -1), (132, -1), (137, -1), (146, -1)], 0⟩,
  -- 70 matrix[153] upper · Q9ProfileRows.edge_source(false, 8, 0)
  ⟨[(8, -1), (128, 1)], 0⟩,
  -- 71 matrix[162] upper · Q9ProfileRows.edge_target(false, 8, 2)
  ⟨[(44, -1), (130, 1)], 0⟩,
  -- 72 matrix[166] upper · Q9ProfileRows.edge_target(false, 8, 3)
  ⟨[(32, -1), (131, 1)], 0⟩,
  -- 73 matrix[169] upper · Q9ProfileRows.chosen_degree(false, 9) [equality, left ≤ right]
  ⟨[(9, 3), (73, -1), (132, -1), (133, -1), (134, -1), (135, -1)], 0⟩,
  -- 74 matrix[170] lower · Q9ProfileRows.opposite_degree(false, 9) [equality, right ≤ left]
  ⟨[(41, -3), (73, 1), (103, 1), (128, 1), (141, 1), (150, 1)], 0⟩,
  -- 75 matrix[170] upper · Q9ProfileRows.opposite_degree(false, 9) [equality, left ≤ right]
  ⟨[(41, 3), (73, -1), (103, -1), (128, -1), (141, -1), (150, -1)], 0⟩,
  -- 76 matrix[172] upper · Q9ProfileRows.edge_target(false, 9, 0)
  ⟨[(40, -1), (132, 1)], 0⟩,
  -- 77 matrix[176] upper · Q9ProfileRows.edge_target(false, 9, 1)
  ⟨[(43, -1), (133, 1)], 0⟩,
  -- 78 matrix[180] upper · Q9ProfileRows.edge_target(false, 9, 2)
  ⟨[(45, -1), (134, 1)], 0⟩,
  -- 79 matrix[184] upper · Q9ProfileRows.edge_target(false, 9, 3)
  ⟨[(33, -1), (135, 1)], 0⟩,
  -- 80 matrix[187] upper · Q9ProfileRows.chosen_degree(false, 10) [equality, left ≤ right]
  ⟨[(10, 3), (74, -1), (136, -1), (137, -1), (138, -1), (139, -1)], 0⟩,
  -- 81 matrix[188] lower · Q9ProfileRows.opposite_degree(false, 10) [equality, right ≤ left]
  ⟨[(42, -3), (74, 1), (107, 1), (129, 1), (140, 1), (154, 1)], 0⟩,
  -- 82 matrix[188] upper · Q9ProfileRows.opposite_degree(false, 10) [equality, left ≤ right]
  ⟨[(42, 3), (74, -1), (107, -1), (129, -1), (140, -1), (154, -1)], 0⟩,
  -- 83 matrix[190] upper · Q9ProfileRows.edge_target(false, 10, 0)
  ⟨[(43, -1), (136, 1)], 0⟩,
  -- 84 matrix[194] upper · Q9ProfileRows.edge_target(false, 10, 1)
  ⟨[(40, -1), (137, 1)], 0⟩,
  -- 85 matrix[198] upper · Q9ProfileRows.edge_target(false, 10, 2)
  ⟨[(46, -1), (138, 1)], 0⟩,
  -- 86 matrix[202] upper · Q9ProfileRows.edge_target(false, 10, 3)
  ⟨[(34, -1), (139, 1)], 0⟩,
  -- 87 matrix[205] lower · Q9ProfileRows.chosen_degree(false, 11) [equality, right ≤ left]
  ⟨[(11, -3), (75, 1), (140, 1), (141, 1), (142, 1), (143, 1)], 0⟩,
  -- 88 matrix[205] upper · Q9ProfileRows.chosen_degree(false, 11) [equality, left ≤ right]
  ⟨[(11, 3), (75, -1), (140, -1), (141, -1), (142, -1), (143, -1)], 0⟩,
  -- 89 matrix[206] lower · Q9ProfileRows.opposite_degree(false, 11) [equality, right ≤ left]
  ⟨[(43, -3), (75, 1), (111, 1), (133, 1), (136, 1), (158, 1)], 0⟩,
  -- 90 matrix[206] upper · Q9ProfileRows.opposite_degree(false, 11) [equality, left ≤ right]
  ⟨[(43, 3), (75, -1), (111, -1), (133, -1), (136, -1), (158, -1)], 0⟩,
  -- 91 matrix[211] upper · Q9ProfileRows.edge_source(false, 11, 1)
  ⟨[(11, -1), (141, 1)], 0⟩,
  -- 92 matrix[216] upper · Q9ProfileRows.edge_target(false, 11, 2)
  ⟨[(47, -1), (142, 1)], 0⟩,
  -- 93 matrix[220] upper · Q9ProfileRows.edge_target(false, 11, 3)
  ⟨[(35, -1), (143, 1)], 0⟩,
  -- 94 matrix[223] lower · Q9ProfileRows.chosen_degree(false, 12) [equality, right ≤ left]
  ⟨[(12, -3), (76, 1), (144, 1), (145, 1), (146, 1), (147, 1)], 0⟩,
  -- 95 matrix[224] lower · Q9ProfileRows.opposite_degree(false, 12) [equality, right ≤ left]
  ⟨[(44, -3), (76, 1), (115, 1), (130, 1), (148, 1), (153, 1)], 0⟩,
  -- 96 matrix[224] upper · Q9ProfileRows.opposite_degree(false, 12) [equality, left ≤ right]
  ⟨[(44, 3), (76, -1), (115, -1), (130, -1), (148, -1), (153, -1)], 0⟩,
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
  -- 105 matrix[255] upper · Q9ProfileRows.edge_source(false, 13, 3)
  ⟨[(13, -1), (151, 1)], 0⟩,
  -- 106 matrix[259] lower · Q9ProfileRows.chosen_degree(false, 14) [equality, right ≤ left]
  ⟨[(14, -3), (78, 1), (152, 1), (153, 1), (154, 1), (155, 1)], 0⟩,
  -- 107 matrix[259] upper · Q9ProfileRows.chosen_degree(false, 14) [equality, left ≤ right]
  ⟨[(14, 3), (78, -1), (152, -1), (153, -1), (154, -1), (155, -1)], 0⟩,
  -- 108 matrix[260] lower · Q9ProfileRows.opposite_degree(false, 14) [equality, right ≤ left]
  ⟨[(46, -3), (78, 1), (123, 1), (138, 1), (145, 1), (156, 1)], 0⟩,
  -- 109 matrix[260] upper · Q9ProfileRows.opposite_degree(false, 14) [equality, left ≤ right]
  ⟨[(46, 3), (78, -1), (123, -1), (138, -1), (145, -1), (156, -1)], 0⟩,
  -- 110 matrix[262] upper · Q9ProfileRows.edge_target(false, 14, 0)
  ⟨[(47, -1), (152, 1)], 0⟩,
  -- 111 matrix[266] upper · Q9ProfileRows.edge_target(false, 14, 1)
  ⟨[(44, -1), (153, 1)], 0⟩,
  -- 112 matrix[277] lower · Q9ProfileRows.chosen_degree(false, 15) [equality, right ≤ left]
  ⟨[(15, -3), (79, 1), (156, 1), (157, 1), (158, 1), (159, 1)], 0⟩,
  -- 113 matrix[278] lower · Q9ProfileRows.opposite_degree(false, 15) [equality, right ≤ left]
  ⟨[(47, -3), (79, 1), (127, 1), (142, 1), (149, 1), (152, 1)], 0⟩,
  -- 114 matrix[278] upper · Q9ProfileRows.opposite_degree(false, 15) [equality, left ≤ right]
  ⟨[(47, 3), (79, -1), (127, -1), (142, -1), (149, -1), (152, -1)], 0⟩,
  -- 115 matrix[279] upper · Q9ProfileRows.edge_source(false, 15, 0)
  ⟨[(15, -1), (156, 1)], 0⟩,
  -- 116 matrix[283] upper · Q9ProfileRows.edge_source(false, 15, 1)
  ⟨[(15, -1), (157, 1)], 0⟩,
  -- 117 matrix[287] upper · Q9ProfileRows.edge_source(false, 15, 2)
  ⟨[(15, -1), (158, 1)], 0⟩,
  -- 118 matrix[291] upper · Q9ProfileRows.edge_source(false, 15, 3)
  ⟨[(15, -1), (159, 1)], 0⟩,
  -- 119 matrix[295] lower · Q9ProfileRows.chosen_sum(true) [equality, right ≤ left]
  ⟨[(16, -1), (17, -1), (18, -1), (19, -1), (20, -1), (21, -1), (22, -1), (23, -1), (24, -1), (25, -1), (26, -1), (27, -1), (28, -1), (29, -1), (30, -1), (31, -1), (225, 3)], 0⟩,
  -- 120 matrix[296] lower · Q9ProfileRows.opposite_sum(true) [equality, right ≤ left]
  ⟨[(48, -1), (49, -1), (50, -1), (51, -1), (52, -1), (53, -1), (54, -1), (55, -1), (56, -1), (57, -1), (58, -1), (59, -1), (60, -1), (61, -1), (62, -1), (63, -1), (225, 3)], 0⟩,
  -- 121 matrix[296] upper · Q9ProfileRows.opposite_sum(true) [equality, left ≤ right]
  ⟨[(48, 1), (49, 1), (50, 1), (51, 1), (52, 1), (53, 1), (54, 1), (55, 1), (56, 1), (57, 1), (58, 1), (59, 1), (60, 1), (61, 1), (62, 1), (63, 1), (225, -3)], 0⟩,
  -- 122 matrix[297] lower · Q9ProfileRows.free_sum(true) [equality, right ≤ left]
  ⟨[(80, -1), (81, -1), (82, -1), (83, -1), (84, -1), (85, -1), (86, -1), (87, -1), (88, -1), (89, -1), (90, -1), (91, -1), (92, -1), (93, -1), (94, -1), (95, -1), (225, 5)], 0⟩,
  -- 123 matrix[297] upper · Q9ProfileRows.free_sum(true) [equality, left ≤ right]
  ⟨[(80, 1), (81, 1), (82, 1), (83, 1), (84, 1), (85, 1), (86, 1), (87, 1), (88, 1), (89, 1), (90, 1), (91, 1), (92, 1), (93, 1), (94, 1), (95, 1), (225, -5)], 0⟩,
  -- 124 matrix[298] lower · Q9ProfileRows.edge_sum(true, 0) [equality, right ≤ left]
  ⟨[(160, -1), (164, -1), (168, -1), (172, -1), (176, -1), (180, -1), (184, -1), (188, -1), (192, -1), (196, -1), (200, -1), (204, -1), (208, -1), (212, -1), (216, -1), (220, -1), (225, 1)], 0⟩,
  -- 125 matrix[298] upper · Q9ProfileRows.edge_sum(true, 0) [equality, left ≤ right]
  ⟨[(160, 1), (164, 1), (168, 1), (172, 1), (176, 1), (180, 1), (184, 1), (188, 1), (192, 1), (196, 1), (200, 1), (204, 1), (208, 1), (212, 1), (216, 1), (220, 1), (225, -1)], 0⟩,
  -- 126 matrix[299] lower · Q9ProfileRows.edge_sum(true, 1) [equality, right ≤ left]
  ⟨[(161, -1), (165, -1), (169, -1), (173, -1), (177, -1), (181, -1), (185, -1), (189, -1), (193, -1), (197, -1), (201, -1), (205, -1), (209, -1), (213, -1), (217, -1), (221, -1), (225, 1)], 0⟩,
  -- 127 matrix[299] upper · Q9ProfileRows.edge_sum(true, 1) [equality, left ≤ right]
  ⟨[(161, 1), (165, 1), (169, 1), (173, 1), (177, 1), (181, 1), (185, 1), (189, 1), (193, 1), (197, 1), (201, 1), (205, 1), (209, 1), (213, 1), (217, 1), (221, 1), (225, -1)], 0⟩,
  -- 128 matrix[300] lower · Q9ProfileRows.edge_sum(true, 2) [equality, right ≤ left]
  ⟨[(162, -1), (166, -1), (170, -1), (174, -1), (178, -1), (182, -1), (186, -1), (190, -1), (194, -1), (198, -1), (202, -1), (206, -1), (210, -1), (214, -1), (218, -1), (222, -1), (225, 1)], 0⟩,
  -- 129 matrix[300] upper · Q9ProfileRows.edge_sum(true, 2) [equality, left ≤ right]
  ⟨[(162, 1), (166, 1), (170, 1), (174, 1), (178, 1), (182, 1), (186, 1), (190, 1), (194, 1), (198, 1), (202, 1), (206, 1), (210, 1), (214, 1), (218, 1), (222, 1), (225, -1)], 0⟩,
  -- 130 matrix[301] lower · Q9ProfileRows.edge_sum(true, 3) [equality, right ≤ left]
  ⟨[(163, -1), (167, -1), (171, -1), (175, -1), (179, -1), (183, -1), (187, -1), (191, -1), (195, -1), (199, -1), (203, -1), (207, -1), (211, -1), (215, -1), (219, -1), (223, -1), (225, 1)], 0⟩,
  -- 131 matrix[301] upper · Q9ProfileRows.edge_sum(true, 3) [equality, left ≤ right]
  ⟨[(163, 1), (167, 1), (171, 1), (175, 1), (179, 1), (183, 1), (187, 1), (191, 1), (195, 1), (199, 1), (203, 1), (207, 1), (211, 1), (215, 1), (219, 1), (223, 1), (225, -1)], 0⟩,
  -- 132 matrix[302] lower · Q9ProfileRows.chosen_degree(true, 0) [equality, right ≤ left]
  ⟨[(16, -3), (80, 1), (160, 1), (161, 1), (162, 1), (163, 1)], 0⟩,
  -- 133 matrix[302] upper · Q9ProfileRows.chosen_degree(true, 0) [equality, left ≤ right]
  ⟨[(16, 3), (80, -1), (160, -1), (161, -1), (162, -1), (163, -1)], 0⟩,
  -- 134 matrix[303] lower · Q9ProfileRows.opposite_degree(true, 0) [equality, right ≤ left]
  ⟨[(48, -3), (80, 1), (164, 1), (169, 1), (178, 1), (195, 1)], 0⟩,
  -- 135 matrix[303] upper · Q9ProfileRows.opposite_degree(true, 0) [equality, left ≤ right]
  ⟨[(48, 3), (80, -1), (164, -1), (169, -1), (178, -1), (195, -1)], 0⟩,
  -- 136 matrix[305] upper · Q9ProfileRows.edge_target(true, 0, 0)
  ⟨[(49, -1), (160, 1)], 0⟩,
  -- 137 matrix[309] upper · Q9ProfileRows.edge_target(true, 0, 1)
  ⟨[(50, -1), (161, 1)], 0⟩,
  -- 138 matrix[313] upper · Q9ProfileRows.edge_target(true, 0, 2)
  ⟨[(52, -1), (162, 1)], 0⟩,
  -- 139 matrix[317] upper · Q9ProfileRows.edge_target(true, 0, 3)
  ⟨[(56, -1), (163, 1)], 0⟩,
  -- 140 matrix[320] lower · Q9ProfileRows.chosen_degree(true, 1) [equality, right ≤ left]
  ⟨[(17, -3), (81, 1), (164, 1), (165, 1), (166, 1), (167, 1)], 0⟩,
  -- 141 matrix[320] upper · Q9ProfileRows.chosen_degree(true, 1) [equality, left ≤ right]
  ⟨[(17, 3), (81, -1), (164, -1), (165, -1), (166, -1), (167, -1)], 0⟩,
  -- 142 matrix[321] lower · Q9ProfileRows.opposite_degree(true, 1) [equality, right ≤ left]
  ⟨[(49, -3), (81, 1), (160, 1), (173, 1), (182, 1), (199, 1)], 0⟩,
  -- 143 matrix[321] upper · Q9ProfileRows.opposite_degree(true, 1) [equality, left ≤ right]
  ⟨[(49, 3), (81, -1), (160, -1), (173, -1), (182, -1), (199, -1)], 0⟩,
  -- 144 matrix[322] upper · Q9ProfileRows.edge_source(true, 1, 0)
  ⟨[(17, -1), (164, 1)], 0⟩,
  -- 145 matrix[326] upper · Q9ProfileRows.edge_source(true, 1, 1)
  ⟨[(17, -1), (165, 1)], 0⟩,
  -- 146 matrix[331] upper · Q9ProfileRows.edge_target(true, 1, 2)
  ⟨[(53, -1), (166, 1)], 0⟩,
  -- 147 matrix[335] upper · Q9ProfileRows.edge_target(true, 1, 3)
  ⟨[(57, -1), (167, 1)], 0⟩,
  -- 148 matrix[338] lower · Q9ProfileRows.chosen_degree(true, 2) [equality, right ≤ left]
  ⟨[(18, -3), (82, 1), (168, 1), (169, 1), (170, 1), (171, 1)], 0⟩,
  -- 149 matrix[338] upper · Q9ProfileRows.chosen_degree(true, 2) [equality, left ≤ right]
  ⟨[(18, 3), (82, -1), (168, -1), (169, -1), (170, -1), (171, -1)], 0⟩,
  -- 150 matrix[339] lower · Q9ProfileRows.opposite_degree(true, 2) [equality, right ≤ left]
  ⟨[(50, -3), (82, 1), (161, 1), (172, 1), (186, 1), (203, 1)], 0⟩,
  -- 151 matrix[339] upper · Q9ProfileRows.opposite_degree(true, 2) [equality, left ≤ right]
  ⟨[(50, 3), (82, -1), (161, -1), (172, -1), (186, -1), (203, -1)], 0⟩,
  -- 152 matrix[340] upper · Q9ProfileRows.edge_source(true, 2, 0)
  ⟨[(18, -1), (168, 1)], 0⟩,
  -- 153 matrix[344] upper · Q9ProfileRows.edge_source(true, 2, 1)
  ⟨[(18, -1), (169, 1)], 0⟩,
  -- 154 matrix[349] upper · Q9ProfileRows.edge_target(true, 2, 2)
  ⟨[(54, -1), (170, 1)], 0⟩,
  -- 155 matrix[353] upper · Q9ProfileRows.edge_target(true, 2, 3)
  ⟨[(58, -1), (171, 1)], 0⟩,
  -- 156 matrix[356] lower · Q9ProfileRows.chosen_degree(true, 3) [equality, right ≤ left]
  ⟨[(19, -3), (83, 1), (172, 1), (173, 1), (174, 1), (175, 1)], 0⟩,
  -- 157 matrix[356] upper · Q9ProfileRows.chosen_degree(true, 3) [equality, left ≤ right]
  ⟨[(19, 3), (83, -1), (172, -1), (173, -1), (174, -1), (175, -1)], 0⟩,
  -- 158 matrix[357] lower · Q9ProfileRows.opposite_degree(true, 3) [equality, right ≤ left]
  ⟨[(51, -3), (83, 1), (165, 1), (168, 1), (190, 1), (207, 1)], 0⟩,
  -- 159 matrix[357] upper · Q9ProfileRows.opposite_degree(true, 3) [equality, left ≤ right]
  ⟨[(51, 3), (83, -1), (165, -1), (168, -1), (190, -1), (207, -1)], 0⟩,
  -- 160 matrix[359] upper · Q9ProfileRows.edge_target(true, 3, 0)
  ⟨[(50, -1), (172, 1)], 0⟩,
  -- 161 matrix[363] upper · Q9ProfileRows.edge_target(true, 3, 1)
  ⟨[(49, -1), (173, 1)], 0⟩,
  -- 162 matrix[367] upper · Q9ProfileRows.edge_target(true, 3, 2)
  ⟨[(55, -1), (174, 1)], 0⟩,
  -- 163 matrix[371] upper · Q9ProfileRows.edge_target(true, 3, 3)
  ⟨[(59, -1), (175, 1)], 0⟩,
  -- 164 matrix[374] lower · Q9ProfileRows.chosen_degree(true, 4) [equality, right ≤ left]
  ⟨[(20, -3), (84, 1), (176, 1), (177, 1), (178, 1), (179, 1)], 0⟩,
  -- 165 matrix[374] upper · Q9ProfileRows.chosen_degree(true, 4) [equality, left ≤ right]
  ⟨[(20, 3), (84, -1), (176, -1), (177, -1), (178, -1), (179, -1)], 0⟩,
  -- 166 matrix[375] lower · Q9ProfileRows.opposite_degree(true, 4) [equality, right ≤ left]
  ⟨[(52, -3), (84, 1), (162, 1), (180, 1), (185, 1), (211, 1)], 0⟩,
  -- 167 matrix[375] upper · Q9ProfileRows.opposite_degree(true, 4) [equality, left ≤ right]
  ⟨[(52, 3), (84, -1), (162, -1), (180, -1), (185, -1), (211, -1)], 0⟩,
  -- 168 matrix[376] upper · Q9ProfileRows.edge_source(true, 4, 0)
  ⟨[(20, -1), (176, 1)], 0⟩,
  -- 169 matrix[377] upper · Q9ProfileRows.edge_target(true, 4, 0)
  ⟨[(53, -1), (176, 1)], 0⟩,
  -- 170 matrix[381] upper · Q9ProfileRows.edge_target(true, 4, 1)
  ⟨[(54, -1), (177, 1)], 0⟩,
  -- 171 matrix[388] upper · Q9ProfileRows.edge_source(true, 4, 3)
  ⟨[(20, -1), (179, 1)], 0⟩,
  -- 172 matrix[392] lower · Q9ProfileRows.chosen_degree(true, 5) [equality, right ≤ left]
  ⟨[(21, -3), (85, 1), (180, 1), (181, 1), (182, 1), (183, 1)], 0⟩,
  -- 173 matrix[393] lower · Q9ProfileRows.opposite_degree(true, 5) [equality, right ≤ left]
  ⟨[(53, -3), (85, 1), (166, 1), (176, 1), (189, 1), (215, 1)], 0⟩,
  -- 174 matrix[393] upper · Q9ProfileRows.opposite_degree(true, 5) [equality, left ≤ right]
  ⟨[(53, 3), (85, -1), (166, -1), (176, -1), (189, -1), (215, -1)], 0⟩,
  -- 175 matrix[394] upper · Q9ProfileRows.edge_source(true, 5, 0)
  ⟨[(21, -1), (180, 1)], 0⟩,
  -- 176 matrix[398] upper · Q9ProfileRows.edge_source(true, 5, 1)
  ⟨[(21, -1), (181, 1)], 0⟩,
  -- 177 matrix[406] upper · Q9ProfileRows.edge_source(true, 5, 3)
  ⟨[(21, -1), (183, 1)], 0⟩,
  -- 178 matrix[410] lower · Q9ProfileRows.chosen_degree(true, 6) [equality, right ≤ left]
  ⟨[(22, -3), (86, 1), (184, 1), (185, 1), (186, 1), (187, 1)], 0⟩,
  -- 179 matrix[411] lower · Q9ProfileRows.opposite_degree(true, 6) [equality, right ≤ left]
  ⟨[(54, -3), (86, 1), (170, 1), (177, 1), (188, 1), (219, 1)], 0⟩,
  -- 180 matrix[411] upper · Q9ProfileRows.opposite_degree(true, 6) [equality, left ≤ right]
  ⟨[(54, 3), (86, -1), (170, -1), (177, -1), (188, -1), (219, -1)], 0⟩,
  -- 181 matrix[412] upper · Q9ProfileRows.edge_source(true, 6, 0)
  ⟨[(22, -1), (184, 1)], 0⟩,
  -- 182 matrix[416] upper · Q9ProfileRows.edge_source(true, 6, 1)
  ⟨[(22, -1), (185, 1)], 0⟩,
  -- 183 matrix[424] upper · Q9ProfileRows.edge_source(true, 6, 3)
  ⟨[(22, -1), (187, 1)], 0⟩,
  -- 184 matrix[428] lower · Q9ProfileRows.chosen_degree(true, 7) [equality, right ≤ left]
  ⟨[(23, -3), (87, 1), (188, 1), (189, 1), (190, 1), (191, 1)], 0⟩,
  -- 185 matrix[428] upper · Q9ProfileRows.chosen_degree(true, 7) [equality, left ≤ right]
  ⟨[(23, 3), (87, -1), (188, -1), (189, -1), (190, -1), (191, -1)], 0⟩,
  -- 186 matrix[429] lower · Q9ProfileRows.opposite_degree(true, 7) [equality, right ≤ left]
  ⟨[(55, -3), (87, 1), (174, 1), (181, 1), (184, 1), (223, 1)], 0⟩,
  -- 187 matrix[429] upper · Q9ProfileRows.opposite_degree(true, 7) [equality, left ≤ right]
  ⟨[(55, 3), (87, -1), (174, -1), (181, -1), (184, -1), (223, -1)], 0⟩,
  -- 188 matrix[431] upper · Q9ProfileRows.edge_target(true, 7, 0)
  ⟨[(54, -1), (188, 1)], 0⟩,
  -- 189 matrix[435] upper · Q9ProfileRows.edge_target(true, 7, 1)
  ⟨[(53, -1), (189, 1)], 0⟩,
  -- 190 matrix[442] upper · Q9ProfileRows.edge_source(true, 7, 3)
  ⟨[(23, -1), (191, 1)], 0⟩,
  -- 191 matrix[446] lower · Q9ProfileRows.chosen_degree(true, 8) [equality, right ≤ left]
  ⟨[(24, -3), (88, 1), (192, 1), (193, 1), (194, 1), (195, 1)], 0⟩,
  -- 192 matrix[446] upper · Q9ProfileRows.chosen_degree(true, 8) [equality, left ≤ right]
  ⟨[(24, 3), (88, -1), (192, -1), (193, -1), (194, -1), (195, -1)], 0⟩,
  -- 193 matrix[447] lower · Q9ProfileRows.opposite_degree(true, 8) [equality, right ≤ left]
  ⟨[(56, -3), (88, 1), (163, 1), (196, 1), (201, 1), (210, 1)], 0⟩,
  -- 194 matrix[447] upper · Q9ProfileRows.opposite_degree(true, 8) [equality, left ≤ right]
  ⟨[(56, 3), (88, -1), (163, -1), (196, -1), (201, -1), (210, -1)], 0⟩,
  -- 195 matrix[449] upper · Q9ProfileRows.edge_target(true, 8, 0)
  ⟨[(57, -1), (192, 1)], 0⟩,
  -- 196 matrix[453] upper · Q9ProfileRows.edge_target(true, 8, 1)
  ⟨[(58, -1), (193, 1)], 0⟩,
  -- 197 matrix[456] upper · Q9ProfileRows.edge_source(true, 8, 2)
  ⟨[(24, -1), (194, 1)], 0⟩,
  -- 198 matrix[460] upper · Q9ProfileRows.edge_source(true, 8, 3)
  ⟨[(24, -1), (195, 1)], 0⟩,
  -- 199 matrix[464] lower · Q9ProfileRows.chosen_degree(true, 9) [equality, right ≤ left]
  ⟨[(25, -3), (89, 1), (196, 1), (197, 1), (198, 1), (199, 1)], 0⟩,
  -- 200 matrix[464] upper · Q9ProfileRows.chosen_degree(true, 9) [equality, left ≤ right]
  ⟨[(25, 3), (89, -1), (196, -1), (197, -1), (198, -1), (199, -1)], 0⟩,
  -- 201 matrix[465] lower · Q9ProfileRows.opposite_degree(true, 9) [equality, right ≤ left]
  ⟨[(57, -3), (89, 1), (167, 1), (192, 1), (205, 1), (214, 1)], 0⟩,
  -- 202 matrix[465] upper · Q9ProfileRows.opposite_degree(true, 9) [equality, left ≤ right]
  ⟨[(57, 3), (89, -1), (167, -1), (192, -1), (205, -1), (214, -1)], 0⟩,
  -- 203 matrix[466] upper · Q9ProfileRows.edge_source(true, 9, 0)
  ⟨[(25, -1), (196, 1)], 0⟩,
  -- 204 matrix[470] upper · Q9ProfileRows.edge_source(true, 9, 1)
  ⟨[(25, -1), (197, 1)], 0⟩,
  -- 205 matrix[474] upper · Q9ProfileRows.edge_source(true, 9, 2)
  ⟨[(25, -1), (198, 1)], 0⟩,
  -- 206 matrix[478] upper · Q9ProfileRows.edge_source(true, 9, 3)
  ⟨[(25, -1), (199, 1)], 0⟩,
  -- 207 matrix[482] lower · Q9ProfileRows.chosen_degree(true, 10) [equality, right ≤ left]
  ⟨[(26, -3), (90, 1), (200, 1), (201, 1), (202, 1), (203, 1)], 0⟩,
  -- 208 matrix[482] upper · Q9ProfileRows.chosen_degree(true, 10) [equality, left ≤ right]
  ⟨[(26, 3), (90, -1), (200, -1), (201, -1), (202, -1), (203, -1)], 0⟩,
  -- 209 matrix[483] lower · Q9ProfileRows.opposite_degree(true, 10) [equality, right ≤ left]
  ⟨[(58, -3), (90, 1), (171, 1), (193, 1), (204, 1), (218, 1)], 0⟩,
  -- 210 matrix[483] upper · Q9ProfileRows.opposite_degree(true, 10) [equality, left ≤ right]
  ⟨[(58, 3), (90, -1), (171, -1), (193, -1), (204, -1), (218, -1)], 0⟩,
  -- 211 matrix[484] upper · Q9ProfileRows.edge_source(true, 10, 0)
  ⟨[(26, -1), (200, 1)], 0⟩,
  -- 212 matrix[488] upper · Q9ProfileRows.edge_source(true, 10, 1)
  ⟨[(26, -1), (201, 1)], 0⟩,
  -- 213 matrix[492] upper · Q9ProfileRows.edge_source(true, 10, 2)
  ⟨[(26, -1), (202, 1)], 0⟩,
  -- 214 matrix[496] upper · Q9ProfileRows.edge_source(true, 10, 3)
  ⟨[(26, -1), (203, 1)], 0⟩,
  -- 215 matrix[500] lower · Q9ProfileRows.chosen_degree(true, 11) [equality, right ≤ left]
  ⟨[(27, -3), (91, 1), (204, 1), (205, 1), (206, 1), (207, 1)], 0⟩,
  -- 216 matrix[500] upper · Q9ProfileRows.chosen_degree(true, 11) [equality, left ≤ right]
  ⟨[(27, 3), (91, -1), (204, -1), (205, -1), (206, -1), (207, -1)], 0⟩,
  -- 217 matrix[501] lower · Q9ProfileRows.opposite_degree(true, 11) [equality, right ≤ left]
  ⟨[(59, -3), (91, 1), (175, 1), (197, 1), (200, 1), (222, 1)], 0⟩,
  -- 218 matrix[501] upper · Q9ProfileRows.opposite_degree(true, 11) [equality, left ≤ right]
  ⟨[(59, 3), (91, -1), (175, -1), (197, -1), (200, -1), (222, -1)], 0⟩,
  -- 219 matrix[503] upper · Q9ProfileRows.edge_target(true, 11, 0)
  ⟨[(58, -1), (204, 1)], 0⟩,
  -- 220 matrix[507] upper · Q9ProfileRows.edge_target(true, 11, 1)
  ⟨[(57, -1), (205, 1)], 0⟩,
  -- 221 matrix[510] upper · Q9ProfileRows.edge_source(true, 11, 2)
  ⟨[(27, -1), (206, 1)], 0⟩,
  -- 222 matrix[514] upper · Q9ProfileRows.edge_source(true, 11, 3)
  ⟨[(27, -1), (207, 1)], 0⟩,
  -- 223 matrix[518] lower · Q9ProfileRows.chosen_degree(true, 12) [equality, right ≤ left]
  ⟨[(28, -3), (92, 1), (208, 1), (209, 1), (210, 1), (211, 1)], 0⟩,
  -- 224 matrix[518] upper · Q9ProfileRows.chosen_degree(true, 12) [equality, left ≤ right]
  ⟨[(28, 3), (92, -1), (208, -1), (209, -1), (210, -1), (211, -1)], 0⟩,
  -- 225 matrix[519] lower · Q9ProfileRows.opposite_degree(true, 12) [equality, right ≤ left]
  ⟨[(60, -3), (92, 1), (179, 1), (194, 1), (212, 1), (217, 1)], 0⟩,
  -- 226 matrix[519] upper · Q9ProfileRows.opposite_degree(true, 12) [equality, left ≤ right]
  ⟨[(60, 3), (92, -1), (179, -1), (194, -1), (212, -1), (217, -1)], 0⟩,
  -- 227 matrix[521] upper · Q9ProfileRows.edge_target(true, 12, 0)
  ⟨[(61, -1), (208, 1)], 0⟩,
  -- 228 matrix[525] upper · Q9ProfileRows.edge_target(true, 12, 1)
  ⟨[(62, -1), (209, 1)], 0⟩,
  -- 229 matrix[529] upper · Q9ProfileRows.edge_target(true, 12, 2)
  ⟨[(56, -1), (210, 1)], 0⟩,
  -- 230 matrix[533] upper · Q9ProfileRows.edge_target(true, 12, 3)
  ⟨[(52, -1), (211, 1)], 0⟩,
  -- 231 matrix[536] lower · Q9ProfileRows.chosen_degree(true, 13) [equality, right ≤ left]
  ⟨[(29, -3), (93, 1), (212, 1), (213, 1), (214, 1), (215, 1)], 0⟩,
  -- 232 matrix[536] upper · Q9ProfileRows.chosen_degree(true, 13) [equality, left ≤ right]
  ⟨[(29, 3), (93, -1), (212, -1), (213, -1), (214, -1), (215, -1)], 0⟩,
  -- 233 matrix[537] lower · Q9ProfileRows.opposite_degree(true, 13) [equality, right ≤ left]
  ⟨[(61, -3), (93, 1), (183, 1), (198, 1), (208, 1), (221, 1)], 0⟩,
  -- 234 matrix[537] upper · Q9ProfileRows.opposite_degree(true, 13) [equality, left ≤ right]
  ⟨[(61, 3), (93, -1), (183, -1), (198, -1), (208, -1), (221, -1)], 0⟩,
  -- 235 matrix[538] upper · Q9ProfileRows.edge_source(true, 13, 0)
  ⟨[(29, -1), (212, 1)], 0⟩,
  -- 236 matrix[542] upper · Q9ProfileRows.edge_source(true, 13, 1)
  ⟨[(29, -1), (213, 1)], 0⟩,
  -- 237 matrix[551] upper · Q9ProfileRows.edge_target(true, 13, 3)
  ⟨[(53, -1), (215, 1)], 0⟩,
  -- 238 matrix[554] lower · Q9ProfileRows.chosen_degree(true, 14) [equality, right ≤ left]
  ⟨[(30, -3), (94, 1), (216, 1), (217, 1), (218, 1), (219, 1)], 0⟩,
  -- 239 matrix[554] upper · Q9ProfileRows.chosen_degree(true, 14) [equality, left ≤ right]
  ⟨[(30, 3), (94, -1), (216, -1), (217, -1), (218, -1), (219, -1)], 0⟩,
  -- 240 matrix[555] lower · Q9ProfileRows.opposite_degree(true, 14) [equality, right ≤ left]
  ⟨[(62, -3), (94, 1), (187, 1), (202, 1), (209, 1), (220, 1)], 0⟩,
  -- 241 matrix[555] upper · Q9ProfileRows.opposite_degree(true, 14) [equality, left ≤ right]
  ⟨[(62, 3), (94, -1), (187, -1), (202, -1), (209, -1), (220, -1)], 0⟩,
  -- 242 matrix[556] upper · Q9ProfileRows.edge_source(true, 14, 0)
  ⟨[(30, -1), (216, 1)], 0⟩,
  -- 243 matrix[560] upper · Q9ProfileRows.edge_source(true, 14, 1)
  ⟨[(30, -1), (217, 1)], 0⟩,
  -- 244 matrix[569] upper · Q9ProfileRows.edge_target(true, 14, 3)
  ⟨[(54, -1), (219, 1)], 0⟩,
  -- 245 matrix[572] lower · Q9ProfileRows.chosen_degree(true, 15) [equality, right ≤ left]
  ⟨[(31, -3), (95, 1), (220, 1), (221, 1), (222, 1), (223, 1)], 0⟩,
  -- 246 matrix[572] upper · Q9ProfileRows.chosen_degree(true, 15) [equality, left ≤ right]
  ⟨[(31, 3), (95, -1), (220, -1), (221, -1), (222, -1), (223, -1)], 0⟩,
  -- 247 matrix[573] lower · Q9ProfileRows.opposite_degree(true, 15) [equality, right ≤ left]
  ⟨[(63, -3), (95, 1), (191, 1), (206, 1), (213, 1), (216, 1)], 0⟩,
  -- 248 matrix[573] upper · Q9ProfileRows.opposite_degree(true, 15) [equality, left ≤ right]
  ⟨[(63, 3), (95, -1), (191, -1), (206, -1), (213, -1), (216, -1)], 0⟩,
  -- 249 matrix[575] upper · Q9ProfileRows.edge_target(true, 15, 0)
  ⟨[(62, -1), (220, 1)], 0⟩,
  -- 250 matrix[579] upper · Q9ProfileRows.edge_target(true, 15, 1)
  ⟨[(61, -1), (221, 1)], 0⟩,
  -- 251 matrix[583] upper · Q9ProfileRows.edge_target(true, 15, 2)
  ⟨[(59, -1), (222, 1)], 0⟩,
  -- 252 matrix[587] upper · Q9ProfileRows.edge_target(true, 15, 3)
  ⟨[(55, -1), (223, 1)], 0⟩,
  -- 253 matrix[590] lower · Q9ProfileRows.direction_sum() [equality, right ≤ left]
  ⟨[(224, -1), (225, -1)], -43⟩,
  -- 254 matrix[591] upper · Q9ProfileRows.total_cap(0)
  ⟨[(0, 1), (16, 1), (32, 1), (48, 1)], 17⟩,
  -- 255 matrix[595] upper · Q9ProfileRows.mixed_one_hot(1) [equality, left ≤ right]
  ⟨[(226, 1), (227, 1), (228, 1), (229, 1), (230, 1), (231, 1), (232, 1), (233, 1), (234, 1), (235, 1)], 1⟩,
  -- 256 matrix[596] upper · Q9ProfileRows.mixed_chosen(false, 1) [equality, left ≤ right]
  ⟨[(1, 1), (226, -1), (227, -1), (228, -1), (229, -1), (230, -1), (231, -2), (232, -2), (233, -3), (234, -4), (235, -5)], 0⟩,
  -- 257 matrix[597] upper · Q9ProfileRows.mixed_chosen(true, 1) [equality, left ≤ right]
  ⟨[(17, 1), (226, -1), (227, -2), (228, -3), (229, -4), (230, -5), (231, -1), (232, -2), (233, -1), (234, -1), (235, -1)], 0⟩,
  -- 258 matrix[598] upper · Q9ProfileRows.mixed_opposite_cap(1)
  ⟨[(33, 1), (49, 1), (226, -15), (227, -14), (228, -13), (229, -11), (230, -9), (231, -14), (232, -13), (233, -13), (234, -11), (235, -9)], 0⟩,
  -- 259 matrix[600] upper · Q9ProfileRows.mixed_one_hot(2) [equality, left ≤ right]
  ⟨[(236, 1), (237, 1), (238, 1), (239, 1), (240, 1), (241, 1), (242, 1), (243, 1), (244, 1), (245, 1)], 1⟩,
  -- 260 matrix[601] upper · Q9ProfileRows.mixed_chosen(false, 2) [equality, left ≤ right]
  ⟨[(2, 1), (236, -1), (237, -1), (238, -1), (239, -1), (240, -1), (241, -2), (242, -2), (243, -3), (244, -4), (245, -5)], 0⟩,
  -- 261 matrix[602] upper · Q9ProfileRows.mixed_chosen(true, 2) [equality, left ≤ right]
  ⟨[(18, 1), (236, -1), (237, -2), (238, -3), (239, -4), (240, -5), (241, -1), (242, -2), (243, -1), (244, -1), (245, -1)], 0⟩,
  -- 262 matrix[603] upper · Q9ProfileRows.mixed_opposite_cap(2)
  ⟨[(34, 1), (50, 1), (236, -15), (237, -14), (238, -13), (239, -11), (240, -9), (241, -14), (242, -13), (243, -13), (244, -11), (245, -9)], 0⟩,
  -- 263 matrix[604] upper · Q9ProfileRows.total_cap(3)
  ⟨[(3, 1), (19, 1), (35, 1), (51, 1)], 17⟩,
  -- 264 matrix[608] upper · Q9ProfileRows.mixed_one_hot(4) [equality, left ≤ right]
  ⟨[(246, 1), (247, 1), (248, 1), (249, 1), (250, 1), (251, 1), (252, 1), (253, 1), (254, 1), (255, 1)], 1⟩,
  -- 265 matrix[609] upper · Q9ProfileRows.mixed_chosen(false, 4) [equality, left ≤ right]
  ⟨[(4, 1), (246, -1), (247, -1), (248, -1), (249, -1), (250, -1), (251, -2), (252, -2), (253, -3), (254, -4), (255, -5)], 0⟩,
  -- 266 matrix[610] upper · Q9ProfileRows.mixed_chosen(true, 4) [equality, left ≤ right]
  ⟨[(20, 1), (246, -1), (247, -2), (248, -3), (249, -4), (250, -5), (251, -1), (252, -2), (253, -1), (254, -1), (255, -1)], 0⟩,
  -- 267 matrix[611] upper · Q9ProfileRows.mixed_opposite_cap(4)
  ⟨[(36, 1), (52, 1), (246, -15), (247, -14), (248, -13), (249, -11), (250, -9), (251, -14), (252, -13), (253, -13), (254, -11), (255, -9)], 0⟩,
  -- 268 matrix[612] upper · Q9ProfileRows.total_cap(5)
  ⟨[(5, 1), (21, 1), (37, 1), (53, 1)], 17⟩,
  -- 269 matrix[613] upper · Q9ProfileRows.exposed_joint_cap(false, 5)
  ⟨[(5, 2), (21, 2), (37, 1), (53, 1)], 29⟩,
  -- 270 matrix[615] upper · Q9ProfileRows.total_cap(6)
  ⟨[(6, 1), (22, 1), (38, 1), (54, 1)], 17⟩,
  -- 271 matrix[616] upper · Q9ProfileRows.exposed_joint_cap(false, 6)
  ⟨[(6, 2), (22, 2), (38, 1), (54, 1)], 29⟩,
  -- 272 matrix[619] upper · Q9ProfileRows.mixed_one_hot(7) [equality, left ≤ right]
  ⟨[(256, 1), (257, 1), (258, 1), (259, 1), (260, 1), (261, 1), (262, 1), (263, 1), (264, 1), (265, 1)], 1⟩,
  -- 273 matrix[620] upper · Q9ProfileRows.mixed_chosen(false, 7) [equality, left ≤ right]
  ⟨[(7, 1), (256, -1), (257, -1), (258, -1), (259, -1), (260, -1), (261, -2), (262, -2), (263, -3), (264, -4), (265, -5)], 0⟩,
  -- 274 matrix[621] upper · Q9ProfileRows.mixed_chosen(true, 7) [equality, left ≤ right]
  ⟨[(23, 1), (256, -1), (257, -2), (258, -3), (259, -4), (260, -5), (261, -1), (262, -2), (263, -1), (264, -1), (265, -1)], 0⟩,
  -- 275 matrix[622] upper · Q9ProfileRows.mixed_opposite_cap(7)
  ⟨[(39, 1), (55, 1), (256, -15), (257, -14), (258, -13), (259, -11), (260, -9), (261, -14), (262, -13), (263, -13), (264, -11), (265, -9)], 0⟩,
  -- 276 matrix[624] upper · Q9ProfileRows.mixed_one_hot(8) [equality, left ≤ right]
  ⟨[(266, 1), (267, 1), (268, 1), (269, 1), (270, 1), (271, 1), (272, 1), (273, 1), (274, 1), (275, 1)], 1⟩,
  -- 277 matrix[625] upper · Q9ProfileRows.mixed_chosen(false, 8) [equality, left ≤ right]
  ⟨[(8, 1), (266, -1), (267, -1), (268, -1), (269, -1), (270, -1), (271, -2), (272, -2), (273, -3), (274, -4), (275, -5)], 0⟩,
  -- 278 matrix[626] upper · Q9ProfileRows.mixed_chosen(true, 8) [equality, left ≤ right]
  ⟨[(24, 1), (266, -1), (267, -2), (268, -3), (269, -4), (270, -5), (271, -1), (272, -2), (273, -1), (274, -1), (275, -1)], 0⟩,
  -- 279 matrix[627] upper · Q9ProfileRows.mixed_opposite_cap(8)
  ⟨[(40, 1), (56, 1), (266, -15), (267, -14), (268, -13), (269, -11), (270, -9), (271, -14), (272, -13), (273, -13), (274, -11), (275, -9)], 0⟩,
  -- 280 matrix[628] upper · Q9ProfileRows.total_cap(9)
  ⟨[(9, 1), (25, 1), (41, 1), (57, 1)], 17⟩,
  -- 281 matrix[629] upper · Q9ProfileRows.exposed_joint_cap(false, 9)
  ⟨[(9, 2), (25, 2), (41, 1), (57, 1)], 29⟩,
  -- 282 matrix[631] upper · Q9ProfileRows.total_cap(10)
  ⟨[(10, 1), (26, 1), (42, 1), (58, 1)], 17⟩,
  -- 283 matrix[632] upper · Q9ProfileRows.exposed_joint_cap(false, 10)
  ⟨[(10, 2), (26, 2), (42, 1), (58, 1)], 29⟩,
  -- 284 matrix[635] upper · Q9ProfileRows.mixed_one_hot(11) [equality, left ≤ right]
  ⟨[(276, 1), (277, 1), (278, 1), (279, 1), (280, 1), (281, 1), (282, 1), (283, 1), (284, 1), (285, 1)], 1⟩,
  -- 285 matrix[636] upper · Q9ProfileRows.mixed_chosen(false, 11) [equality, left ≤ right]
  ⟨[(11, 1), (276, -1), (277, -1), (278, -1), (279, -1), (280, -1), (281, -2), (282, -2), (283, -3), (284, -4), (285, -5)], 0⟩,
  -- 286 matrix[637] upper · Q9ProfileRows.mixed_chosen(true, 11) [equality, left ≤ right]
  ⟨[(27, 1), (276, -1), (277, -2), (278, -3), (279, -4), (280, -5), (281, -1), (282, -2), (283, -1), (284, -1), (285, -1)], 0⟩,
  -- 287 matrix[638] upper · Q9ProfileRows.mixed_opposite_cap(11)
  ⟨[(43, 1), (59, 1), (276, -15), (277, -14), (278, -13), (279, -11), (280, -9), (281, -14), (282, -13), (283, -13), (284, -11), (285, -9)], 0⟩,
  -- 288 matrix[639] upper · Q9ProfileRows.total_cap(12)
  ⟨[(12, 1), (28, 1), (44, 1), (60, 1)], 17⟩,
  -- 289 matrix[643] upper · Q9ProfileRows.mixed_one_hot(13) [equality, left ≤ right]
  ⟨[(286, 1), (287, 1), (288, 1), (289, 1), (290, 1), (291, 1), (292, 1), (293, 1), (294, 1), (295, 1)], 1⟩,
  -- 290 matrix[644] upper · Q9ProfileRows.mixed_chosen(false, 13) [equality, left ≤ right]
  ⟨[(13, 1), (286, -1), (287, -1), (288, -1), (289, -1), (290, -1), (291, -2), (292, -2), (293, -3), (294, -4), (295, -5)], 0⟩,
  -- 291 matrix[645] upper · Q9ProfileRows.mixed_chosen(true, 13) [equality, left ≤ right]
  ⟨[(29, 1), (286, -1), (287, -2), (288, -3), (289, -4), (290, -5), (291, -1), (292, -2), (293, -1), (294, -1), (295, -1)], 0⟩,
  -- 292 matrix[646] upper · Q9ProfileRows.mixed_opposite_cap(13)
  ⟨[(45, 1), (61, 1), (286, -15), (287, -14), (288, -13), (289, -11), (290, -9), (291, -14), (292, -13), (293, -13), (294, -11), (295, -9)], 0⟩,
  -- 293 matrix[648] upper · Q9ProfileRows.mixed_one_hot(14) [equality, left ≤ right]
  ⟨[(296, 1), (297, 1), (298, 1), (299, 1), (300, 1), (301, 1), (302, 1), (303, 1), (304, 1), (305, 1)], 1⟩,
  -- 294 matrix[649] upper · Q9ProfileRows.mixed_chosen(false, 14) [equality, left ≤ right]
  ⟨[(14, 1), (296, -1), (297, -1), (298, -1), (299, -1), (300, -1), (301, -2), (302, -2), (303, -3), (304, -4), (305, -5)], 0⟩,
  -- 295 matrix[650] upper · Q9ProfileRows.mixed_chosen(true, 14) [equality, left ≤ right]
  ⟨[(30, 1), (296, -1), (297, -2), (298, -3), (299, -4), (300, -5), (301, -1), (302, -2), (303, -1), (304, -1), (305, -1)], 0⟩,
  -- 296 matrix[651] upper · Q9ProfileRows.mixed_opposite_cap(14)
  ⟨[(46, 1), (62, 1), (296, -15), (297, -14), (298, -13), (299, -11), (300, -9), (301, -14), (302, -13), (303, -13), (304, -11), (305, -9)], 0⟩,
  -- 297 matrix[652] upper · Q9ProfileRows.total_cap(15)
  ⟨[(15, 1), (31, 1), (47, 1), (63, 1)], 17⟩,
  -- 298 matrix[655] upper · Q9ProfileRows.exposure_link(false, 9, 0)
  ⟨[(270, 1), (306, -1)], 0⟩,
  -- 299 matrix[656] upper · Q9ProfileRows.exposure_link(false, 9, 3)
  ⟨[(230, 1), (306, -1)], 0⟩,
  -- 300 matrix[657] upper · Q9ProfileRows.exposure_link(false, 9, 1)
  ⟨[(280, 1), (306, -1)], 0⟩,
  -- 301 matrix[658] upper · Q9ProfileRows.exposure_link(false, 9, 2)
  ⟨[(290, 1), (306, -1)], 0⟩,
  -- 302 matrix[659] upper · Q9ProfileRows.exposure_cap(false, 9)
  ⟨[(9, 1), (306, 6)], 14⟩,
  -- 303 matrix[660] upper · Q9ProfileRows.exposure_link(false, 10, 1)
  ⟨[(270, 1), (307, -1)], 0⟩,
  -- 304 matrix[661] upper · Q9ProfileRows.exposure_link(false, 10, 3)
  ⟨[(240, 1), (307, -1)], 0⟩,
  -- 305 matrix[662] upper · Q9ProfileRows.exposure_link(false, 10, 0)
  ⟨[(280, 1), (307, -1)], 0⟩,
  -- 306 matrix[663] upper · Q9ProfileRows.exposure_link(false, 10, 2)
  ⟨[(300, 1), (307, -1)], 0⟩,
  -- 307 matrix[664] upper · Q9ProfileRows.exposure_cap(false, 10)
  ⟨[(10, 1), (307, 6)], 14⟩,
  -- 308 matrix[665] upper · Q9ProfileRows.exposure_link(false, 5, 2)
  ⟨[(230, 1), (308, -1)], 0⟩,
  -- 309 matrix[666] upper · Q9ProfileRows.exposure_link(false, 5, 0)
  ⟨[(250, 1), (308, -1)], 0⟩,
  -- 310 matrix[667] upper · Q9ProfileRows.exposure_link(false, 5, 3)
  ⟨[(290, 1), (308, -1)], 0⟩,
  -- 311 matrix[668] upper · Q9ProfileRows.exposure_link(false, 5, 1)
  ⟨[(260, 1), (308, -1)], 0⟩,
  -- 312 matrix[669] upper · Q9ProfileRows.exposure_cap(false, 5)
  ⟨[(5, 1), (308, 6)], 14⟩,
  -- 313 matrix[670] upper · Q9ProfileRows.exposure_link(false, 6, 2)
  ⟨[(240, 1), (309, -1)], 0⟩,
  -- 314 matrix[671] upper · Q9ProfileRows.exposure_link(false, 6, 1)
  ⟨[(250, 1), (309, -1)], 0⟩,
  -- 315 matrix[672] upper · Q9ProfileRows.exposure_link(false, 6, 3)
  ⟨[(300, 1), (309, -1)], 0⟩,
  -- 316 matrix[673] upper · Q9ProfileRows.exposure_link(false, 6, 0)
  ⟨[(260, 1), (309, -1)], 0⟩,
  -- 317 matrix[674] upper · Q9ProfileRows.exposure_cap(false, 6)
  ⟨[(6, 1), (309, 6)], 14⟩,
  -- 318 matrix[675] upper · Q9ProfileRows.exposure_link(true, 0, 3)
  ⟨[(275, 1), (310, -1)], 0⟩,
  -- 319 matrix[676] upper · Q9ProfileRows.exposure_link(true, 0, 0)
  ⟨[(235, 1), (310, -1)], 0⟩,
  -- 320 matrix[677] upper · Q9ProfileRows.exposure_link(true, 0, 1)
  ⟨[(245, 1), (310, -1)], 0⟩,
  -- 321 matrix[678] upper · Q9ProfileRows.exposure_link(true, 0, 2)
  ⟨[(255, 1), (310, -1)], 0⟩,
  -- 322 matrix[679] upper · Q9ProfileRows.exposure_cap(true, 0)
  ⟨[(16, 1), (310, 6)], 14⟩,
  -- 323 matrix[680] upper · Q9ProfileRows.exposure_link(true, 3, 1)
  ⟨[(235, 1), (311, -1)], 0⟩,
  -- 324 matrix[681] upper · Q9ProfileRows.exposure_link(true, 3, 0)
  ⟨[(245, 1), (311, -1)], 0⟩,
  -- 325 matrix[682] upper · Q9ProfileRows.exposure_link(true, 3, 3)
  ⟨[(285, 1), (311, -1)], 0⟩,
  -- 326 matrix[683] upper · Q9ProfileRows.exposure_link(true, 3, 2)
  ⟨[(265, 1), (311, -1)], 0⟩,
  -- 327 matrix[684] upper · Q9ProfileRows.exposure_cap(true, 3)
  ⟨[(19, 1), (311, 6)], 14⟩,
  -- 328 matrix[685] upper · Q9ProfileRows.exposure_link(true, 12, 2)
  ⟨[(275, 1), (312, -1)], 0⟩,
  -- 329 matrix[686] upper · Q9ProfileRows.exposure_link(true, 12, 3)
  ⟨[(255, 1), (312, -1)], 0⟩,
  -- 330 matrix[687] upper · Q9ProfileRows.exposure_link(true, 12, 0)
  ⟨[(295, 1), (312, -1)], 0⟩,
  -- 331 matrix[688] upper · Q9ProfileRows.exposure_link(true, 12, 1)
  ⟨[(305, 1), (312, -1)], 0⟩,
  -- 332 matrix[689] upper · Q9ProfileRows.exposure_cap(true, 12)
  ⟨[(28, 1), (312, 6)], 14⟩,
  -- 333 matrix[690] upper · Q9ProfileRows.exposure_link(true, 15, 2)
  ⟨[(285, 1), (313, -1)], 0⟩,
  -- 334 matrix[691] upper · Q9ProfileRows.exposure_link(true, 15, 1)
  ⟨[(295, 1), (313, -1)], 0⟩,
  -- 335 matrix[692] upper · Q9ProfileRows.exposure_link(true, 15, 0)
  ⟨[(305, 1), (313, -1)], 0⟩,
  -- 336 matrix[693] upper · Q9ProfileRows.exposure_link(true, 15, 3)
  ⟨[(265, 1), (313, -1)], 0⟩,
  -- 337 matrix[694] upper · Q9ProfileRows.exposure_cap(true, 15)
  ⟨[(31, 1), (313, 6)], 14⟩,
  -- 338 matrix[695] upper · Q9ProfileRows.midpoint_caps.1(5, 0, 1, 2, 0)
  ⟨[(5, 1), (16, 1), (33, 1), (49, 1)], 32⟩,
  -- 339 matrix[696] upper · Q9ProfileRows.midpoint_caps.1(5, 0, 4, 0, 2)
  ⟨[(5, 1), (16, 1), (36, 1), (52, 1)], 32⟩,
  -- 340 matrix[697] upper · Q9ProfileRows.midpoint_caps.1(5, 3, 1, 2, 1)
  ⟨[(5, 1), (19, 1), (33, 1), (49, 1)], 32⟩,
  -- 341 matrix[698] upper · Q9ProfileRows.midpoint_caps.1(5, 3, 7, 1, 2)
  ⟨[(5, 1), (19, 1), (39, 1), (55, 1)], 32⟩,
  -- 342 matrix[699] upper · Q9ProfileRows.midpoint_caps.1(5, 12, 4, 0, 3)
  ⟨[(5, 1), (28, 1), (36, 1), (52, 1)], 32⟩,
  -- 343 matrix[700] upper · Q9ProfileRows.midpoint_caps.1(5, 12, 13, 3, 0)
  ⟨[(5, 1), (28, 1), (45, 1), (61, 1)], 32⟩,
  -- 344 matrix[702] upper · Q9ProfileRows.midpoint_caps.1(5, 15, 7, 1, 3)
  ⟨[(5, 1), (31, 1), (39, 1), (55, 1)], 32⟩,
  -- 345 matrix[703] upper · Q9ProfileRows.midpoint_caps.1(6, 0, 2, 2, 1)
  ⟨[(6, 1), (16, 1), (34, 1), (50, 1)], 32⟩,
  -- 346 matrix[704] upper · Q9ProfileRows.midpoint_caps.1(6, 0, 4, 1, 2)
  ⟨[(6, 1), (16, 1), (36, 1), (52, 1)], 32⟩,
  -- 347 matrix[706] upper · Q9ProfileRows.midpoint_caps.1(6, 3, 7, 0, 2)
  ⟨[(6, 1), (19, 1), (39, 1), (55, 1)], 32⟩,
  -- 348 matrix[707] upper · Q9ProfileRows.midpoint_caps.1(6, 12, 4, 1, 3)
  ⟨[(6, 1), (28, 1), (36, 1), (52, 1)], 32⟩,
  -- 349 matrix[708] upper · Q9ProfileRows.midpoint_caps.1(6, 12, 14, 3, 1)
  ⟨[(6, 1), (28, 1), (46, 1), (62, 1)], 32⟩,
  -- 350 matrix[709] upper · Q9ProfileRows.midpoint_caps.1(6, 15, 14, 3, 0)
  ⟨[(6, 1), (31, 1), (46, 1), (62, 1)], 32⟩,
  -- 351 matrix[711] upper · Q9ProfileRows.midpoint_caps.1(9, 0, 8, 0, 3)
  ⟨[(9, 1), (16, 1), (40, 1), (56, 1)], 32⟩,
  -- 352 matrix[712] upper · Q9ProfileRows.midpoint_caps.1(9, 0, 1, 3, 0)
  ⟨[(9, 1), (16, 1), (33, 1), (49, 1)], 32⟩,
  -- 353 matrix[713] upper · Q9ProfileRows.midpoint_caps.1(9, 3, 1, 3, 1)
  ⟨[(9, 1), (19, 1), (33, 1), (49, 1)], 32⟩,
  -- 354 matrix[714] upper · Q9ProfileRows.midpoint_caps.1(9, 3, 11, 1, 3)
  ⟨[(9, 1), (19, 1), (43, 1), (59, 1)], 32⟩,
  -- 355 matrix[715] upper · Q9ProfileRows.midpoint_caps.1(9, 12, 8, 0, 2)
  ⟨[(9, 1), (28, 1), (40, 1), (56, 1)], 32⟩,
  -- 356 matrix[717] upper · Q9ProfileRows.midpoint_caps.1(9, 15, 11, 1, 2)
  ⟨[(9, 1), (31, 1), (43, 1), (59, 1)], 32⟩,
  -- 357 matrix[718] upper · Q9ProfileRows.midpoint_caps.1(9, 15, 13, 2, 1)
  ⟨[(9, 1), (31, 1), (45, 1), (61, 1)], 32⟩,
  -- 358 matrix[719] upper · Q9ProfileRows.midpoint_caps.1(10, 0, 8, 1, 3)
  ⟨[(10, 1), (16, 1), (40, 1), (56, 1)], 32⟩,
  -- 359 matrix[721] upper · Q9ProfileRows.midpoint_caps.1(10, 3, 2, 3, 0)
  ⟨[(10, 1), (19, 1), (34, 1), (50, 1)], 32⟩,
  -- 360 matrix[722] upper · Q9ProfileRows.midpoint_caps.1(10, 3, 11, 0, 3)
  ⟨[(10, 1), (19, 1), (43, 1), (59, 1)], 32⟩,
  -- 361 matrix[723] upper · Q9ProfileRows.midpoint_caps.1(10, 12, 8, 1, 2)
  ⟨[(10, 1), (28, 1), (40, 1), (56, 1)], 32⟩,
  -- 362 matrix[724] upper · Q9ProfileRows.midpoint_caps.1(10, 12, 14, 2, 1)
  ⟨[(10, 1), (28, 1), (46, 1), (62, 1)], 32⟩,
  -- 363 matrix[726] upper · Q9ProfileRows.midpoint_caps.1(10, 15, 14, 2, 0)
  ⟨[(10, 1), (31, 1), (46, 1), (62, 1)], 32⟩,
  -- 364 matrix[727] upper · Q9ProfileRows.midpoint_caps.2(9, 0, 8, 0, 3)
  ⟨[(0, 2), (8, 2), (9, 2), (16, 2), (24, 2), (25, 2), (32, 1), (40, 1), (41, 1), (48, 1), (56, 1), (57, 1)], 76⟩,
  -- 365 matrix[728] upper · Q9ProfileRows.midpoint_caps.2(9, 0, 1, 3, 0)
  ⟨[(0, 2), (1, 2), (9, 2), (16, 2), (17, 2), (25, 2), (32, 1), (33, 1), (41, 1), (48, 1), (49, 1), (57, 1)], 76⟩,
  -- 366 matrix[730] upper · Q9ProfileRows.midpoint_caps.2(9, 3, 11, 1, 3)
  ⟨[(3, 2), (9, 2), (11, 2), (19, 2), (25, 2), (27, 2), (35, 1), (41, 1), (43, 1), (51, 1), (57, 1), (59, 1)], 76⟩,
  -- 367 matrix[731] upper · Q9ProfileRows.midpoint_caps.2(9, 12, 8, 0, 2)
  ⟨[(8, 2), (9, 2), (12, 2), (24, 2), (25, 2), (28, 2), (40, 1), (41, 1), (44, 1), (56, 1), (57, 1), (60, 1)], 76⟩,
  -- 368 matrix[732] upper · Q9ProfileRows.midpoint_caps.2(9, 12, 13, 2, 0)
  ⟨[(9, 2), (12, 2), (13, 2), (25, 2), (28, 2), (29, 2), (41, 1), (44, 1), (45, 1), (57, 1), (60, 1), (61, 1)], 76⟩,
  -- 369 matrix[733] upper · Q9ProfileRows.midpoint_caps.2(9, 15, 11, 1, 2)
  ⟨[(9, 2), (11, 2), (15, 2), (25, 2), (27, 2), (31, 2), (41, 1), (43, 1), (47, 1), (57, 1), (59, 1), (63, 1)], 76⟩,
  -- 370 matrix[734] upper · Q9ProfileRows.midpoint_caps.2(9, 15, 13, 2, 1)
  ⟨[(9, 2), (13, 2), (15, 2), (25, 2), (29, 2), (31, 2), (41, 1), (45, 1), (47, 1), (57, 1), (61, 1), (63, 1)], 76⟩,
  -- 371 matrix[736] upper · Q9ProfileRows.midpoint_caps.2(10, 0, 2, 3, 1)
  ⟨[(0, 2), (2, 2), (10, 2), (16, 2), (18, 2), (26, 2), (32, 1), (34, 1), (42, 1), (48, 1), (50, 1), (58, 1)], 76⟩,
  -- 372 matrix[737] upper · Q9ProfileRows.midpoint_caps.2(10, 3, 2, 3, 0)
  ⟨[(2, 2), (3, 2), (10, 2), (18, 2), (19, 2), (26, 2), (34, 1), (35, 1), (42, 1), (50, 1), (51, 1), (58, 1)], 76⟩,
  -- 373 matrix[738] upper · Q9ProfileRows.midpoint_caps.2(10, 3, 11, 0, 3)
  ⟨[(3, 2), (10, 2), (11, 2), (19, 2), (26, 2), (27, 2), (35, 1), (42, 1), (43, 1), (51, 1), (58, 1), (59, 1)], 76⟩,
  -- 374 matrix[739] upper · Q9ProfileRows.midpoint_caps.2(10, 12, 8, 1, 2)
  ⟨[(8, 2), (10, 2), (12, 2), (24, 2), (26, 2), (28, 2), (40, 1), (42, 1), (44, 1), (56, 1), (58, 1), (60, 1)], 76⟩,
  -- 375 matrix[741] upper · Q9ProfileRows.midpoint_caps.2(10, 15, 11, 0, 2)
  ⟨[(10, 2), (11, 2), (15, 2), (26, 2), (27, 2), (31, 2), (42, 1), (43, 1), (47, 1), (58, 1), (59, 1), (63, 1)], 76⟩,
  -- 376 matrix[743] upper · Q9ProfileRows.midpoint_caps.2(5, 0, 1, 2, 0)
  ⟨[(0, 2), (1, 2), (5, 2), (16, 2), (17, 2), (21, 2), (32, 1), (33, 1), (37, 1), (48, 1), (49, 1), (53, 1)], 76⟩,
  -- 377 matrix[744] upper · Q9ProfileRows.midpoint_caps.2(5, 0, 4, 0, 2)
  ⟨[(0, 2), (4, 2), (5, 2), (16, 2), (20, 2), (21, 2), (32, 1), (36, 1), (37, 1), (48, 1), (52, 1), (53, 1)], 76⟩,
  -- 378 matrix[747] upper · Q9ProfileRows.midpoint_caps.2(5, 12, 4, 0, 3)
  ⟨[(4, 2), (5, 2), (12, 2), (20, 2), (21, 2), (28, 2), (36, 1), (37, 1), (44, 1), (52, 1), (53, 1), (60, 1)], 76⟩,
  -- 379 matrix[748] upper · Q9ProfileRows.midpoint_caps.2(5, 12, 13, 3, 0)
  ⟨[(5, 2), (12, 2), (13, 2), (21, 2), (28, 2), (29, 2), (37, 1), (44, 1), (45, 1), (53, 1), (60, 1), (61, 1)], 76⟩,
  -- 380 matrix[749] upper · Q9ProfileRows.midpoint_caps.2(5, 15, 13, 3, 1)
  ⟨[(5, 2), (13, 2), (15, 2), (21, 2), (29, 2), (31, 2), (37, 1), (45, 1), (47, 1), (53, 1), (61, 1), (63, 1)], 76⟩,
  -- 381 matrix[750] upper · Q9ProfileRows.midpoint_caps.2(5, 15, 7, 1, 3)
  ⟨[(5, 2), (7, 2), (15, 2), (21, 2), (23, 2), (31, 2), (37, 1), (39, 1), (47, 1), (53, 1), (55, 1), (63, 1)], 76⟩,
  -- 382 matrix[751] upper · Q9ProfileRows.midpoint_caps.2(6, 0, 2, 2, 1)
  ⟨[(0, 2), (2, 2), (6, 2), (16, 2), (18, 2), (22, 2), (32, 1), (34, 1), (38, 1), (48, 1), (50, 1), (54, 1)], 76⟩,
  -- 383 matrix[752] upper · Q9ProfileRows.midpoint_caps.2(6, 0, 4, 1, 2)
  ⟨[(0, 2), (4, 2), (6, 2), (16, 2), (20, 2), (22, 2), (32, 1), (36, 1), (38, 1), (48, 1), (52, 1), (54, 1)], 76⟩,
  -- 384 matrix[753] upper · Q9ProfileRows.midpoint_caps.2(6, 3, 2, 2, 0)
  ⟨[(2, 2), (3, 2), (6, 2), (18, 2), (19, 2), (22, 2), (34, 1), (35, 1), (38, 1), (50, 1), (51, 1), (54, 1)], 76⟩,
  -- 385 matrix[756] upper · Q9ProfileRows.midpoint_caps.2(6, 12, 14, 3, 1)
  ⟨[(6, 2), (12, 2), (14, 2), (22, 2), (28, 2), (30, 2), (38, 1), (44, 1), (46, 1), (54, 1), (60, 1), (62, 1)], 76⟩,
  -- 386 matrix[758] upper · Q9ProfileRows.midpoint_caps.2(6, 15, 7, 0, 3)
  ⟨[(6, 2), (7, 2), (15, 2), (22, 2), (23, 2), (31, 2), (38, 1), (39, 1), (47, 1), (54, 1), (55, 1), (63, 1)], 76⟩,
  -- 387 matrix[821] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 5, 0)
  ⟨[(5, 1), (52, 1)], 16⟩,
  -- 388 matrix[824] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 5, 1)
  ⟨[(5, 1), (55, 1)], 16⟩,
  -- 389 matrix[827] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 5, 2)
  ⟨[(5, 1), (49, 1)], 16⟩,
  -- 390 matrix[830] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 5, 3)
  ⟨[(5, 1), (61, 1)], 16⟩,
  -- 391 matrix[833] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 6, 0)
  ⟨[(6, 1), (55, 1)], 16⟩,
  -- 392 matrix[836] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 6, 1)
  ⟨[(6, 1), (52, 1)], 16⟩,
  -- 393 matrix[839] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 6, 2)
  ⟨[(6, 1), (50, 1)], 16⟩,
  -- 394 matrix[842] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 6, 3)
  ⟨[(6, 1), (62, 1)], 16⟩,
  -- 395 matrix[869] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 9, 0)
  ⟨[(9, 1), (56, 1)], 16⟩,
  -- 396 matrix[872] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 9, 1)
  ⟨[(9, 1), (59, 1)], 16⟩,
  -- 397 matrix[875] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 9, 2)
  ⟨[(9, 1), (61, 1)], 16⟩,
  -- 398 matrix[878] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 9, 3)
  ⟨[(9, 1), (49, 1)], 16⟩,
  -- 399 matrix[881] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 10, 0)
  ⟨[(10, 1), (59, 1)], 16⟩,
  -- 400 matrix[884] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 10, 1)
  ⟨[(10, 1), (56, 1)], 16⟩,
  -- 401 matrix[887] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 10, 2)
  ⟨[(10, 1), (62, 1)], 16⟩,
  -- 402 matrix[890] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 10, 3)
  ⟨[(10, 1), (50, 1)], 16⟩,
  -- 403 matrix[952] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 1)
  ⟨[(49, 1), (226, -9), (227, -9), (228, -9), (229, -9), (230, -9), (231, -8), (232, -8), (233, -7), (234, -3), (235, -3)], 0⟩,
  -- 404 matrix[956] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 2)
  ⟨[(50, 1), (236, -9), (237, -9), (238, -9), (239, -9), (240, -9), (241, -8), (242, -8), (243, -7), (244, -3), (245, -3)], 0⟩,
  -- 405 matrix[959] upper · Q9ProfileRows.mixed_free_selector(false, 4)
  ⟨[(4, -3), (68, 1), (255, 3)], 0⟩,
  -- 406 matrix[960] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 4)
  ⟨[(52, 1), (246, -9), (247, -9), (248, -9), (249, -9), (250, -9), (251, -8), (252, -8), (253, -7), (254, -3), (255, -3)], 0⟩,
  -- 407 matrix[963] upper · Q9ProfileRows.mixed_free_selector(false, 7)
  ⟨[(7, -3), (71, 1), (265, 3)], 0⟩,
  -- 408 matrix[964] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 7)
  ⟨[(55, 1), (256, -9), (257, -9), (258, -9), (259, -9), (260, -9), (261, -8), (262, -8), (263, -7), (264, -3), (265, -3)], 0⟩,
  -- 409 matrix[967] upper · Q9ProfileRows.mixed_free_selector(false, 8)
  ⟨[(8, -3), (72, 1), (275, 3)], 0⟩,
  -- 410 matrix[968] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 8)
  ⟨[(56, 1), (266, -9), (267, -9), (268, -9), (269, -9), (270, -9), (271, -8), (272, -8), (273, -7), (274, -3), (275, -3)], 0⟩,
  -- 411 matrix[970] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 8)
  ⟨[(40, 2), (72, -1), (275, 32)], 32⟩,
  -- 412 matrix[971] upper · Q9ProfileRows.mixed_free_selector(false, 11)
  ⟨[(11, -3), (75, 1), (285, 3)], 0⟩,
  -- 413 matrix[972] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 11)
  ⟨[(59, 1), (276, -9), (277, -9), (278, -9), (279, -9), (280, -9), (281, -8), (282, -8), (283, -7), (284, -3), (285, -3)], 0⟩,
  -- 414 matrix[974] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 11)
  ⟨[(43, 2), (75, -1), (285, 32)], 32⟩,
  -- 415 matrix[975] upper · Q9ProfileRows.mixed_free_selector(false, 13)
  ⟨[(13, -3), (77, 1), (295, 3)], 0⟩,
  -- 416 matrix[976] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 13)
  ⟨[(61, 1), (286, -9), (287, -9), (288, -9), (289, -9), (290, -9), (291, -8), (292, -8), (293, -7), (294, -3), (295, -3)], 0⟩,
  -- 417 matrix[978] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 13)
  ⟨[(45, 2), (77, -1), (295, 32)], 32⟩,
  -- 418 matrix[979] upper · Q9ProfileRows.mixed_free_selector(false, 14)
  ⟨[(14, -3), (78, 1), (305, 3)], 0⟩,
  -- 419 matrix[980] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 14)
  ⟨[(62, 1), (296, -9), (297, -9), (298, -9), (299, -9), (300, -9), (301, -8), (302, -8), (303, -7), (304, -3), (305, -3)], 0⟩,
  -- 420 matrix[982] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 14)
  ⟨[(46, 2), (78, -1), (305, 32)], 32⟩,
  -- 421 matrix[983] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.1(false, 9, 0)
  ⟨[(9, 5), (73, 1)], 74⟩,
  -- 422 matrix[984] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.2(false, 9, 0)
  ⟨[(9, 2), (41, 1), (57, 2)], 29⟩,
  -- 423 matrix[985] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.1(false, 10, 0)
  ⟨[(10, 5), (74, 1)], 74⟩,
  -- 424 matrix[986] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.2(false, 10, 0)
  ⟨[(10, 2), (42, 1), (58, 2)], 29⟩,
  -- 425 matrix[987] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.1(false, 5, 0)
  ⟨[(5, 5), (69, 1)], 74⟩,
  -- 426 matrix[988] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.2(false, 5, 0)
  ⟨[(5, 2), (37, 1), (53, 2)], 29⟩,
  -- 427 matrix[989] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.1(false, 6, 0)
  ⟨[(6, 5), (70, 1)], 74⟩,
  -- 428 matrix[990] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.2(false, 6, 0)
  ⟨[(6, 2), (38, 1), (54, 2)], 29⟩,
  -- 429 matrix[993] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 0, 0)
  ⟨[(16, 1), (33, 1)], 16⟩,
  -- 430 matrix[996] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 0, 1)
  ⟨[(16, 1), (34, 1)], 16⟩,
  -- 431 matrix[999] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 0, 2)
  ⟨[(16, 1), (36, 1)], 16⟩,
  -- 432 matrix[1002] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 0, 3)
  ⟨[(16, 1), (40, 1)], 16⟩,
  -- 433 matrix[1029] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 3, 0)
  ⟨[(19, 1), (34, 1)], 16⟩,
  -- 434 matrix[1032] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 3, 1)
  ⟨[(19, 1), (33, 1)], 16⟩,
  -- 435 matrix[1035] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 3, 2)
  ⟨[(19, 1), (39, 1)], 16⟩,
  -- 436 matrix[1038] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 3, 3)
  ⟨[(19, 1), (43, 1)], 16⟩,
  -- 437 matrix[1137] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 12, 0)
  ⟨[(28, 1), (45, 1)], 16⟩,
  -- 438 matrix[1140] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 12, 1)
  ⟨[(28, 1), (46, 1)], 16⟩,
  -- 439 matrix[1143] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 12, 2)
  ⟨[(28, 1), (40, 1)], 16⟩,
  -- 440 matrix[1146] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 12, 3)
  ⟨[(28, 1), (36, 1)], 16⟩,
  -- 441 matrix[1173] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 15, 0)
  ⟨[(31, 1), (46, 1)], 16⟩,
  -- 442 matrix[1179] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 15, 2)
  ⟨[(31, 1), (43, 1)], 16⟩,
  -- 443 matrix[1182] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 15, 3)
  ⟨[(31, 1), (39, 1)], 16⟩,
  -- 444 matrix[1183] upper · Q9ProfileRows.mixed_free_selector(true, 1)
  ⟨[(17, -3), (81, 1), (230, 3)], 0⟩,
  -- 445 matrix[1184] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 1)
  ⟨[(33, 1), (226, -9), (227, -8), (228, -7), (229, -3), (230, -3), (231, -9), (232, -8), (233, -9), (234, -9), (235, -9)], 0⟩,
  -- 446 matrix[1186] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 1)
  ⟨[(49, 2), (81, -1), (230, 32)], 32⟩,
  -- 447 matrix[1188] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 2)
  ⟨[(34, 1), (236, -9), (237, -8), (238, -7), (239, -3), (240, -3), (241, -9), (242, -8), (243, -9), (244, -9), (245, -9)], 0⟩,
  -- 448 matrix[1191] upper · Q9ProfileRows.mixed_free_selector(true, 4)
  ⟨[(20, -3), (84, 1), (250, 3)], 0⟩,
  -- 449 matrix[1192] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 4)
  ⟨[(36, 1), (246, -9), (247, -8), (248, -7), (249, -3), (250, -3), (251, -9), (252, -8), (253, -9), (254, -9), (255, -9)], 0⟩,
  -- 450 matrix[1194] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 4)
  ⟨[(52, 2), (84, -1), (250, 32)], 32⟩,
  -- 451 matrix[1196] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 7)
  ⟨[(39, 1), (256, -9), (257, -8), (258, -7), (259, -3), (260, -3), (261, -9), (262, -8), (263, -9), (264, -9), (265, -9)], 0⟩,
  -- 452 matrix[1199] upper · Q9ProfileRows.mixed_free_selector(true, 8)
  ⟨[(24, -3), (88, 1), (270, 3)], 0⟩,
  -- 453 matrix[1200] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 8)
  ⟨[(40, 1), (266, -9), (267, -8), (268, -7), (269, -3), (270, -3), (271, -9), (272, -8), (273, -9), (274, -9), (275, -9)], 0⟩,
  -- 454 matrix[1202] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 8)
  ⟨[(56, 2), (88, -1), (270, 32)], 32⟩,
  -- 455 matrix[1203] upper · Q9ProfileRows.mixed_free_selector(true, 11)
  ⟨[(27, -3), (91, 1), (280, 3)], 0⟩,
  -- 456 matrix[1204] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 11)
  ⟨[(43, 1), (276, -9), (277, -8), (278, -7), (279, -3), (280, -3), (281, -9), (282, -8), (283, -9), (284, -9), (285, -9)], 0⟩,
  -- 457 matrix[1208] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 13)
  ⟨[(45, 1), (286, -9), (287, -8), (288, -7), (289, -3), (290, -3), (291, -9), (292, -8), (293, -9), (294, -9), (295, -9)], 0⟩,
  -- 458 matrix[1210] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 13)
  ⟨[(61, 2), (93, -1), (290, 32)], 32⟩,
  -- 459 matrix[1212] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 14)
  ⟨[(46, 1), (296, -9), (297, -8), (298, -7), (299, -3), (300, -3), (301, -9), (302, -8), (303, -9), (304, -9), (305, -9)], 0⟩,
  -- 460 matrix[1215] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.1(true, 0, 0)
  ⟨[(16, 5), (80, 1)], 74⟩,
  -- 461 matrix[1216] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.2(true, 0, 0)
  ⟨[(16, 2), (32, 2), (48, 1)], 29⟩,
  -- 462 matrix[1217] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.1(true, 3, 0)
  ⟨[(19, 5), (83, 1)], 74⟩,
  -- 463 matrix[1218] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.2(true, 3, 0)
  ⟨[(19, 2), (35, 2), (51, 1)], 29⟩,
  -- 464 matrix[1219] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.1(true, 12, 0)
  ⟨[(28, 5), (92, 1)], 74⟩,
  -- 465 matrix[1220] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.2(true, 12, 0)
  ⟨[(28, 2), (44, 2), (60, 1)], 29⟩,
  -- 466 matrix[1221] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.1(true, 15, 0)
  ⟨[(31, 5), (95, 1)], 74⟩,
  -- 467 matrix[1222] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.2(true, 15, 0)
  ⟨[(31, 2), (47, 2), (63, 1)], 29⟩,
  -- 468 root lower column 32 · Q9ProfileRows.eval_nonneg for .opposite false 0
  ⟨[(32, -1)], 0⟩,
  -- 469 root lower column 35 · Q9ProfileRows.eval_nonneg for .opposite false 3
  ⟨[(35, -1)], 0⟩,
  -- 470 root lower column 44 · Q9ProfileRows.eval_nonneg for .opposite false 12
  ⟨[(44, -1)], 0⟩,
  -- 471 root lower column 47 · Q9ProfileRows.eval_nonneg for .opposite false 15
  ⟨[(47, -1)], 0⟩,
  -- 472 root lower column 53 · Q9ProfileRows.eval_nonneg for .opposite true 5
  ⟨[(53, -1)], 0⟩,
  -- 473 root lower column 54 · Q9ProfileRows.eval_nonneg for .opposite true 6
  ⟨[(54, -1)], 0⟩,
  -- 474 root lower column 57 · Q9ProfileRows.eval_nonneg for .opposite true 9
  ⟨[(57, -1)], 0⟩,
  -- 475 root lower column 58 · Q9ProfileRows.eval_nonneg for .opposite true 10
  ⟨[(58, -1)], 0⟩,
  -- 476 root lower column 64 · Q9ProfileRows.eval_nonneg for .free false 0
  ⟨[(64, -1)], 0⟩,
  -- 477 root lower column 67 · Q9ProfileRows.eval_nonneg for .free false 3
  ⟨[(67, -1)], 0⟩,
  -- 478 root lower column 76 · Q9ProfileRows.eval_nonneg for .free false 12
  ⟨[(76, -1)], 0⟩,
  -- 479 root lower column 79 · Q9ProfileRows.eval_nonneg for .free false 15
  ⟨[(79, -1)], 0⟩,
  -- 480 root lower column 85 · Q9ProfileRows.eval_nonneg for .free true 5
  ⟨[(85, -1)], 0⟩,
  -- 481 root lower column 86 · Q9ProfileRows.eval_nonneg for .free true 6
  ⟨[(86, -1)], 0⟩,
  -- 482 root lower column 89 · Q9ProfileRows.eval_nonneg for .free true 9
  ⟨[(89, -1)], 0⟩,
  -- 483 root lower column 90 · Q9ProfileRows.eval_nonneg for .free true 10
  ⟨[(90, -1)], 0⟩,
  -- 484 root lower column 96 · Q9ProfileRows.eval_nonneg for .edge false 0 0
  ⟨[(96, -1)], 0⟩,
  -- 485 root lower column 97 · Q9ProfileRows.eval_nonneg for .edge false 0 1
  ⟨[(97, -1)], 0⟩,
  -- 486 root lower column 98 · Q9ProfileRows.eval_nonneg for .edge false 0 2
  ⟨[(98, -1)], 0⟩,
  -- 487 root lower column 99 · Q9ProfileRows.eval_nonneg for .edge false 0 3
  ⟨[(99, -1)], 0⟩,
  -- 488 root lower column 100 · Q9ProfileRows.eval_nonneg for .edge false 1 0
  ⟨[(100, -1)], 0⟩,
  -- 489 root lower column 101 · Q9ProfileRows.eval_nonneg for .edge false 1 1
  ⟨[(101, -1)], 0⟩,
  -- 490 root lower column 102 · Q9ProfileRows.eval_nonneg for .edge false 1 2
  ⟨[(102, -1)], 0⟩,
  -- 491 root lower column 103 · Q9ProfileRows.eval_nonneg for .edge false 1 3
  ⟨[(103, -1)], 0⟩,
  -- 492 root lower column 104 · Q9ProfileRows.eval_nonneg for .edge false 2 0
  ⟨[(104, -1)], 0⟩,
  -- 493 root lower column 105 · Q9ProfileRows.eval_nonneg for .edge false 2 1
  ⟨[(105, -1)], 0⟩,
  -- 494 root lower column 106 · Q9ProfileRows.eval_nonneg for .edge false 2 2
  ⟨[(106, -1)], 0⟩,
  -- 495 root lower column 107 · Q9ProfileRows.eval_nonneg for .edge false 2 3
  ⟨[(107, -1)], 0⟩,
  -- 496 root lower column 108 · Q9ProfileRows.eval_nonneg for .edge false 3 0
  ⟨[(108, -1)], 0⟩,
  -- 497 root lower column 109 · Q9ProfileRows.eval_nonneg for .edge false 3 1
  ⟨[(109, -1)], 0⟩,
  -- 498 root lower column 110 · Q9ProfileRows.eval_nonneg for .edge false 3 2
  ⟨[(110, -1)], 0⟩,
  -- 499 root lower column 111 · Q9ProfileRows.eval_nonneg for .edge false 3 3
  ⟨[(111, -1)], 0⟩,
  -- 500 root lower column 112 · Q9ProfileRows.eval_nonneg for .edge false 4 0
  ⟨[(112, -1)], 0⟩,
  -- 501 root lower column 113 · Q9ProfileRows.eval_nonneg for .edge false 4 1
  ⟨[(113, -1)], 0⟩,
  -- 502 root lower column 114 · Q9ProfileRows.eval_nonneg for .edge false 4 2
  ⟨[(114, -1)], 0⟩,
  -- 503 root lower column 115 · Q9ProfileRows.eval_nonneg for .edge false 4 3
  ⟨[(115, -1)], 0⟩,
  -- 504 root lower column 124 · Q9ProfileRows.eval_nonneg for .edge false 7 0
  ⟨[(124, -1)], 0⟩,
  -- 505 root lower column 125 · Q9ProfileRows.eval_nonneg for .edge false 7 1
  ⟨[(125, -1)], 0⟩,
  -- 506 root lower column 126 · Q9ProfileRows.eval_nonneg for .edge false 7 2
  ⟨[(126, -1)], 0⟩,
  -- 507 root lower column 127 · Q9ProfileRows.eval_nonneg for .edge false 7 3
  ⟨[(127, -1)], 0⟩,
  -- 508 root lower column 128 · Q9ProfileRows.eval_nonneg for .edge false 8 0
  ⟨[(128, -1)], 0⟩,
  -- 509 root lower column 129 · Q9ProfileRows.eval_nonneg for .edge false 8 1
  ⟨[(129, -1)], 0⟩,
  -- 510 root lower column 130 · Q9ProfileRows.eval_nonneg for .edge false 8 2
  ⟨[(130, -1)], 0⟩,
  -- 511 root lower column 131 · Q9ProfileRows.eval_nonneg for .edge false 8 3
  ⟨[(131, -1)], 0⟩,
  -- 512 root lower column 140 · Q9ProfileRows.eval_nonneg for .edge false 11 0
  ⟨[(140, -1)], 0⟩,
  -- 513 root lower column 141 · Q9ProfileRows.eval_nonneg for .edge false 11 1
  ⟨[(141, -1)], 0⟩,
  -- 514 root lower column 142 · Q9ProfileRows.eval_nonneg for .edge false 11 2
  ⟨[(142, -1)], 0⟩,
  -- 515 root lower column 143 · Q9ProfileRows.eval_nonneg for .edge false 11 3
  ⟨[(143, -1)], 0⟩,
  -- 516 root lower column 144 · Q9ProfileRows.eval_nonneg for .edge false 12 0
  ⟨[(144, -1)], 0⟩,
  -- 517 root lower column 145 · Q9ProfileRows.eval_nonneg for .edge false 12 1
  ⟨[(145, -1)], 0⟩,
  -- 518 root lower column 146 · Q9ProfileRows.eval_nonneg for .edge false 12 2
  ⟨[(146, -1)], 0⟩,
  -- 519 root lower column 147 · Q9ProfileRows.eval_nonneg for .edge false 12 3
  ⟨[(147, -1)], 0⟩,
  -- 520 root lower column 148 · Q9ProfileRows.eval_nonneg for .edge false 13 0
  ⟨[(148, -1)], 0⟩,
  -- 521 root lower column 149 · Q9ProfileRows.eval_nonneg for .edge false 13 1
  ⟨[(149, -1)], 0⟩,
  -- 522 root lower column 150 · Q9ProfileRows.eval_nonneg for .edge false 13 2
  ⟨[(150, -1)], 0⟩,
  -- 523 root lower column 152 · Q9ProfileRows.eval_nonneg for .edge false 14 0
  ⟨[(152, -1)], 0⟩,
  -- 524 root lower column 153 · Q9ProfileRows.eval_nonneg for .edge false 14 1
  ⟨[(153, -1)], 0⟩,
  -- 525 root lower column 154 · Q9ProfileRows.eval_nonneg for .edge false 14 2
  ⟨[(154, -1)], 0⟩,
  -- 526 root lower column 155 · Q9ProfileRows.eval_nonneg for .edge false 14 3
  ⟨[(155, -1)], 0⟩,
  -- 527 root lower column 156 · Q9ProfileRows.eval_nonneg for .edge false 15 0
  ⟨[(156, -1)], 0⟩,
  -- 528 root lower column 157 · Q9ProfileRows.eval_nonneg for .edge false 15 1
  ⟨[(157, -1)], 0⟩,
  -- 529 root lower column 158 · Q9ProfileRows.eval_nonneg for .edge false 15 2
  ⟨[(158, -1)], 0⟩,
  -- 530 root lower column 159 · Q9ProfileRows.eval_nonneg for .edge false 15 3
  ⟨[(159, -1)], 0⟩,
  -- 531 root lower column 164 · Q9ProfileRows.eval_nonneg for .edge true 1 0
  ⟨[(164, -1)], 0⟩,
  -- 532 root lower column 165 · Q9ProfileRows.eval_nonneg for .edge true 1 1
  ⟨[(165, -1)], 0⟩,
  -- 533 root lower column 168 · Q9ProfileRows.eval_nonneg for .edge true 2 0
  ⟨[(168, -1)], 0⟩,
  -- 534 root lower column 169 · Q9ProfileRows.eval_nonneg for .edge true 2 1
  ⟨[(169, -1)], 0⟩,
  -- 535 root lower column 178 · Q9ProfileRows.eval_nonneg for .edge true 4 2
  ⟨[(178, -1)], 0⟩,
  -- 536 root lower column 179 · Q9ProfileRows.eval_nonneg for .edge true 4 3
  ⟨[(179, -1)], 0⟩,
  -- 537 root lower column 180 · Q9ProfileRows.eval_nonneg for .edge true 5 0
  ⟨[(180, -1)], 0⟩,
  -- 538 root lower column 181 · Q9ProfileRows.eval_nonneg for .edge true 5 1
  ⟨[(181, -1)], 0⟩,
  -- 539 root lower column 182 · Q9ProfileRows.eval_nonneg for .edge true 5 2
  ⟨[(182, -1)], 0⟩,
  -- 540 root lower column 183 · Q9ProfileRows.eval_nonneg for .edge true 5 3
  ⟨[(183, -1)], 0⟩,
  -- 541 root lower column 184 · Q9ProfileRows.eval_nonneg for .edge true 6 0
  ⟨[(184, -1)], 0⟩,
  -- 542 root lower column 185 · Q9ProfileRows.eval_nonneg for .edge true 6 1
  ⟨[(185, -1)], 0⟩,
  -- 543 root lower column 186 · Q9ProfileRows.eval_nonneg for .edge true 6 2
  ⟨[(186, -1)], 0⟩,
  -- 544 root lower column 187 · Q9ProfileRows.eval_nonneg for .edge true 6 3
  ⟨[(187, -1)], 0⟩,
  -- 545 root lower column 190 · Q9ProfileRows.eval_nonneg for .edge true 7 2
  ⟨[(190, -1)], 0⟩,
  -- 546 root lower column 191 · Q9ProfileRows.eval_nonneg for .edge true 7 3
  ⟨[(191, -1)], 0⟩,
  -- 547 root lower column 192 · Q9ProfileRows.eval_nonneg for .edge true 8 0
  ⟨[(192, -1)], 0⟩,
  -- 548 root lower column 193 · Q9ProfileRows.eval_nonneg for .edge true 8 1
  ⟨[(193, -1)], 0⟩,
  -- 549 root lower column 194 · Q9ProfileRows.eval_nonneg for .edge true 8 2
  ⟨[(194, -1)], 0⟩,
  -- 550 root lower column 195 · Q9ProfileRows.eval_nonneg for .edge true 8 3
  ⟨[(195, -1)], 0⟩,
  -- 551 root lower column 196 · Q9ProfileRows.eval_nonneg for .edge true 9 0
  ⟨[(196, -1)], 0⟩,
  -- 552 root lower column 197 · Q9ProfileRows.eval_nonneg for .edge true 9 1
  ⟨[(197, -1)], 0⟩,
  -- 553 root lower column 198 · Q9ProfileRows.eval_nonneg for .edge true 9 2
  ⟨[(198, -1)], 0⟩,
  -- 554 root lower column 199 · Q9ProfileRows.eval_nonneg for .edge true 9 3
  ⟨[(199, -1)], 0⟩,
  -- 555 root lower column 200 · Q9ProfileRows.eval_nonneg for .edge true 10 0
  ⟨[(200, -1)], 0⟩,
  -- 556 root lower column 201 · Q9ProfileRows.eval_nonneg for .edge true 10 1
  ⟨[(201, -1)], 0⟩,
  -- 557 root lower column 202 · Q9ProfileRows.eval_nonneg for .edge true 10 2
  ⟨[(202, -1)], 0⟩,
  -- 558 root lower column 203 · Q9ProfileRows.eval_nonneg for .edge true 10 3
  ⟨[(203, -1)], 0⟩,
  -- 559 root lower column 204 · Q9ProfileRows.eval_nonneg for .edge true 11 0
  ⟨[(204, -1)], 0⟩,
  -- 560 root lower column 205 · Q9ProfileRows.eval_nonneg for .edge true 11 1
  ⟨[(205, -1)], 0⟩,
  -- 561 root lower column 206 · Q9ProfileRows.eval_nonneg for .edge true 11 2
  ⟨[(206, -1)], 0⟩,
  -- 562 root lower column 207 · Q9ProfileRows.eval_nonneg for .edge true 11 3
  ⟨[(207, -1)], 0⟩,
  -- 563 root lower column 212 · Q9ProfileRows.eval_nonneg for .edge true 13 0
  ⟨[(212, -1)], 0⟩,
  -- 564 root lower column 213 · Q9ProfileRows.eval_nonneg for .edge true 13 1
  ⟨[(213, -1)], 0⟩,
  -- 565 root lower column 216 · Q9ProfileRows.eval_nonneg for .edge true 14 0
  ⟨[(216, -1)], 0⟩,
  -- 566 root lower column 217 · Q9ProfileRows.eval_nonneg for .edge true 14 1
  ⟨[(217, -1)], 0⟩,
  -- 567 root lower column 226 · Q9ProfileRows.eval_nonneg for .mix 1 1 1
  ⟨[(226, -1)], 0⟩,
  -- 568 root lower column 227 · Q9ProfileRows.eval_nonneg for .mix 1 1 2
  ⟨[(227, -1)], 0⟩,
  -- 569 root lower column 228 · Q9ProfileRows.eval_nonneg for .mix 1 1 3
  ⟨[(228, -1)], 0⟩,
  -- 570 root lower column 229 · Q9ProfileRows.eval_nonneg for .mix 1 1 4
  ⟨[(229, -1)], 0⟩,
  -- 571 root lower column 231 · Q9ProfileRows.eval_nonneg for .mix 1 2 1
  ⟨[(231, -1)], 0⟩,
  -- 572 root lower column 232 · Q9ProfileRows.eval_nonneg for .mix 1 2 2
  ⟨[(232, -1)], 0⟩,
  -- 573 root lower column 233 · Q9ProfileRows.eval_nonneg for .mix 1 3 1
  ⟨[(233, -1)], 0⟩,
  -- 574 root lower column 236 · Q9ProfileRows.eval_nonneg for .mix 2 1 1
  ⟨[(236, -1)], 0⟩,
  -- 575 root lower column 237 · Q9ProfileRows.eval_nonneg for .mix 2 1 2
  ⟨[(237, -1)], 0⟩,
  -- 576 root lower column 238 · Q9ProfileRows.eval_nonneg for .mix 2 1 3
  ⟨[(238, -1)], 0⟩,
  -- 577 root lower column 239 · Q9ProfileRows.eval_nonneg for .mix 2 1 4
  ⟨[(239, -1)], 0⟩,
  -- 578 root lower column 241 · Q9ProfileRows.eval_nonneg for .mix 2 2 1
  ⟨[(241, -1)], 0⟩,
  -- 579 root lower column 242 · Q9ProfileRows.eval_nonneg for .mix 2 2 2
  ⟨[(242, -1)], 0⟩,
  -- 580 root lower column 243 · Q9ProfileRows.eval_nonneg for .mix 2 3 1
  ⟨[(243, -1)], 0⟩,
  -- 581 root lower column 246 · Q9ProfileRows.eval_nonneg for .mix 4 1 1
  ⟨[(246, -1)], 0⟩,
  -- 582 root lower column 247 · Q9ProfileRows.eval_nonneg for .mix 4 1 2
  ⟨[(247, -1)], 0⟩,
  -- 583 root lower column 248 · Q9ProfileRows.eval_nonneg for .mix 4 1 3
  ⟨[(248, -1)], 0⟩,
  -- 584 root lower column 249 · Q9ProfileRows.eval_nonneg for .mix 4 1 4
  ⟨[(249, -1)], 0⟩,
  -- 585 root lower column 251 · Q9ProfileRows.eval_nonneg for .mix 4 2 1
  ⟨[(251, -1)], 0⟩,
  -- 586 root lower column 252 · Q9ProfileRows.eval_nonneg for .mix 4 2 2
  ⟨[(252, -1)], 0⟩,
  -- 587 root lower column 253 · Q9ProfileRows.eval_nonneg for .mix 4 3 1
  ⟨[(253, -1)], 0⟩,
  -- 588 root lower column 255 · Q9ProfileRows.eval_nonneg for .mix 4 5 1
  ⟨[(255, -1)], 0⟩,
  -- 589 root lower column 256 · Q9ProfileRows.eval_nonneg for .mix 7 1 1
  ⟨[(256, -1)], 0⟩,
  -- 590 root lower column 257 · Q9ProfileRows.eval_nonneg for .mix 7 1 2
  ⟨[(257, -1)], 0⟩,
  -- 591 root lower column 258 · Q9ProfileRows.eval_nonneg for .mix 7 1 3
  ⟨[(258, -1)], 0⟩,
  -- 592 root lower column 259 · Q9ProfileRows.eval_nonneg for .mix 7 1 4
  ⟨[(259, -1)], 0⟩,
  -- 593 root lower column 261 · Q9ProfileRows.eval_nonneg for .mix 7 2 1
  ⟨[(261, -1)], 0⟩,
  -- 594 root lower column 262 · Q9ProfileRows.eval_nonneg for .mix 7 2 2
  ⟨[(262, -1)], 0⟩,
  -- 595 root lower column 263 · Q9ProfileRows.eval_nonneg for .mix 7 3 1
  ⟨[(263, -1)], 0⟩,
  -- 596 root lower column 265 · Q9ProfileRows.eval_nonneg for .mix 7 5 1
  ⟨[(265, -1)], 0⟩,
  -- 597 root lower column 266 · Q9ProfileRows.eval_nonneg for .mix 8 1 1
  ⟨[(266, -1)], 0⟩,
  -- 598 root lower column 267 · Q9ProfileRows.eval_nonneg for .mix 8 1 2
  ⟨[(267, -1)], 0⟩,
  -- 599 root lower column 268 · Q9ProfileRows.eval_nonneg for .mix 8 1 3
  ⟨[(268, -1)], 0⟩,
  -- 600 root lower column 269 · Q9ProfileRows.eval_nonneg for .mix 8 1 4
  ⟨[(269, -1)], 0⟩,
  -- 601 root lower column 271 · Q9ProfileRows.eval_nonneg for .mix 8 2 1
  ⟨[(271, -1)], 0⟩,
  -- 602 root lower column 272 · Q9ProfileRows.eval_nonneg for .mix 8 2 2
  ⟨[(272, -1)], 0⟩,
  -- 603 root lower column 273 · Q9ProfileRows.eval_nonneg for .mix 8 3 1
  ⟨[(273, -1)], 0⟩,
  -- 604 root lower column 274 · Q9ProfileRows.eval_nonneg for .mix 8 4 1
  ⟨[(274, -1)], 0⟩,
  -- 605 root lower column 276 · Q9ProfileRows.eval_nonneg for .mix 11 1 1
  ⟨[(276, -1)], 0⟩,
  -- 606 root lower column 277 · Q9ProfileRows.eval_nonneg for .mix 11 1 2
  ⟨[(277, -1)], 0⟩,
  -- 607 root lower column 278 · Q9ProfileRows.eval_nonneg for .mix 11 1 3
  ⟨[(278, -1)], 0⟩,
  -- 608 root lower column 279 · Q9ProfileRows.eval_nonneg for .mix 11 1 4
  ⟨[(279, -1)], 0⟩,
  -- 609 root lower column 281 · Q9ProfileRows.eval_nonneg for .mix 11 2 1
  ⟨[(281, -1)], 0⟩,
  -- 610 root lower column 282 · Q9ProfileRows.eval_nonneg for .mix 11 2 2
  ⟨[(282, -1)], 0⟩,
  -- 611 root lower column 283 · Q9ProfileRows.eval_nonneg for .mix 11 3 1
  ⟨[(283, -1)], 0⟩,
  -- 612 root lower column 284 · Q9ProfileRows.eval_nonneg for .mix 11 4 1
  ⟨[(284, -1)], 0⟩,
  -- 613 root lower column 286 · Q9ProfileRows.eval_nonneg for .mix 13 1 1
  ⟨[(286, -1)], 0⟩,
  -- 614 root lower column 287 · Q9ProfileRows.eval_nonneg for .mix 13 1 2
  ⟨[(287, -1)], 0⟩,
  -- 615 root lower column 288 · Q9ProfileRows.eval_nonneg for .mix 13 1 3
  ⟨[(288, -1)], 0⟩,
  -- 616 root lower column 289 · Q9ProfileRows.eval_nonneg for .mix 13 1 4
  ⟨[(289, -1)], 0⟩,
  -- 617 root lower column 291 · Q9ProfileRows.eval_nonneg for .mix 13 2 1
  ⟨[(291, -1)], 0⟩,
  -- 618 root lower column 292 · Q9ProfileRows.eval_nonneg for .mix 13 2 2
  ⟨[(292, -1)], 0⟩,
  -- 619 root lower column 293 · Q9ProfileRows.eval_nonneg for .mix 13 3 1
  ⟨[(293, -1)], 0⟩,
  -- 620 root lower column 294 · Q9ProfileRows.eval_nonneg for .mix 13 4 1
  ⟨[(294, -1)], 0⟩,
  -- 621 root lower column 296 · Q9ProfileRows.eval_nonneg for .mix 14 1 1
  ⟨[(296, -1)], 0⟩,
  -- 622 root lower column 297 · Q9ProfileRows.eval_nonneg for .mix 14 1 2
  ⟨[(297, -1)], 0⟩,
  -- 623 root lower column 298 · Q9ProfileRows.eval_nonneg for .mix 14 1 3
  ⟨[(298, -1)], 0⟩,
  -- 624 root lower column 299 · Q9ProfileRows.eval_nonneg for .mix 14 1 4
  ⟨[(299, -1)], 0⟩,
  -- 625 root lower column 301 · Q9ProfileRows.eval_nonneg for .mix 14 2 1
  ⟨[(301, -1)], 0⟩,
  -- 626 root lower column 302 · Q9ProfileRows.eval_nonneg for .mix 14 2 2
  ⟨[(302, -1)], 0⟩,
  -- 627 root lower column 303 · Q9ProfileRows.eval_nonneg for .mix 14 3 1
  ⟨[(303, -1)], 0⟩,
  -- 628 root lower column 304 · Q9ProfileRows.eval_nonneg for .mix 14 4 1
  ⟨[(304, -1)], 0⟩,
  -- 629 root lower column 305 · Q9ProfileRows.eval_nonneg for .mix 14 5 1
  ⟨[(305, -1)], 0⟩,
  -- 630 root upper column 0 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 0
  ⟨[(0, 1)], 0⟩,
  -- 631 root upper column 3 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 3
  ⟨[(3, 1)], 0⟩,
  -- 632 root upper column 12 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 12
  ⟨[(12, 1)], 0⟩,
  -- 633 root upper column 15 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 15
  ⟨[(15, 1)], 0⟩,
  -- 634 root upper column 20 · Q9ProfileRows.chosen_upper_mixed for .chosen true 4
  ⟨[(20, 1)], 5⟩,
  -- 635 root upper column 21 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 5
  ⟨[(21, 1)], 0⟩,
  -- 636 root upper column 22 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 6
  ⟨[(22, 1)], 0⟩,
  -- 637 root upper column 25 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 9
  ⟨[(25, 1)], 0⟩,
  -- 638 root upper column 26 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 10
  ⟨[(26, 1)], 0⟩
]

private def node22 : Refutation 314 :=
  (.combination [
    (0, 866076), (1, 914928), (3, 369036), (5, 866076), (7, 867510), (9, 331452),
    (11, 662904), (12, 358068), (14, 280194), (15, 867510), (16, 738072), (17, 1735020),
    (18, 284412), (19, 929268), (21, 892062), (22, 248142), (24, 8184), (26, 3966),
    (27, 4218), (29, 16620), (31, 16620), (32, 16620), (38, 12402), (41, 20586),
    (45, 4218), (48, 12402), (52, 8436), (56, 16368), (57, 16368), (60, 8184),
    (63, 24804), (64, 24804), (65, 12402), (66, 4218), (68, 8436), (69, 24804),
    (70, 49608), (71, 49608), (72, 20586), (73, 12402), (75, 24804), (76, 24804),
    (77, 49608), (78, 49608), (82, 8184), (85, 16620), (86, 16620), (88, 8184),
    (92, 24804), (93, 24804), (94, 12402), (95, 4218), (97, 8436), (98, 8436),
    (99, 49608), (100, 49608), (101, 20586), (102, 12402), (104, 8436), (105, 24804),
    (106, 49608), (107, 49608), (109, 16368), (110, 8184), (112, 16368), (113, 32988),
    (114, 32988), (115, 16620), (119, 12402), (122, 20586), (127, 4218), (130, 12402),
    (133, 8436), (137, 16368), (139, 16368), (140, 841272), (141, 285348), (143, 8268),
    (146, 16284), (147, 8268), (155, 8268), (161, 24552), (164, 16284), (171, 8268),
    (178, 24552), (179, 16284), (182, 49104), (185, 8268), (193, 32820), (195, 24552),
    (199, 8268), (206, 16284), (207, 24552), (210, 49104), (212, 8268), (220, 32820),
    (223, 24552), (228, 8268), (237, 16284), (238, 24552), (241, 49104), (246, 8268),
    (252, 24552), (255, 16284), (261, 8268), (267, 24552), (268, 32820), (271, 49104),
    (274, 3413184), (275, 142842), (276, 4653510), (277, 929268), (278, 914928), (280, 1358616),
    (281, 284412), (282, 220968), (285, 4763418), (286, 867510), (287, 866076), (293, 6973440),
    (294, 892062), (295, 792420), (296, 261513), (297, 4338267), (298, 867510), (299, 866076),
    (305, 1334064), (306, 280194), (307, 213288), (309, 103182), (310, 1776000), (311, 358068),
    (312, 343728), (314, 3146946), (315, 490776), (316, 427332), (317, 79662), (321, 12570),
    (323, 2095), (327, 268008), (328, 44668), (331, 300708), (332, 269394), (333, 95017),
    (334, 30636), (338, 5106), (359, 86390), (369, 137514), (372, 94746), (373, 182674),
    (374, 9366), (376, 41134), (382, 145502), (387, 191358), (390, 44634), (391, 24804),
    (392, 88932), (393, 142842), (396, 53574), (401, 260796), (403, 78378), (406, 206970),
    (408, 147834), (409, 4023), (412, 93468), (415, 23520), (416, 3249), (420, 69438),
    (424, 7170), (431, 717), (455, 7170), (470, 143868), (472, 11685), (480, 23520),
    (483, 16536), (489, 12402), (490, 36450), (491, 12402), (492, 86058), (497, 24804),
    (498, 16620), (499, 24804), (500, 16620), (509, 16368), (510, 8184), (513, 8184),
    (525, 16368), (541, 16368), (542, 8184), (544, 8184), (552, 49104), (553, 32568),
    (554, 32568), (556, 16536), (557, 16536), (558, 49104), (559, 49104), (560, 16536),
    (561, 16536), (562, 49104), (564, 16536), (565, 16536), (567, 16536), (570, 16536),
    (571, 16536), (572, 49104), (573, 49104), (574, 16536), (575, 16536), (576, 49104),
    (578, 16536), (579, 16536), (582, 16536), (584, 49104), (585, 49104), (586, 49104),
    (588, 2744784), (589, 1829856), (590, 914928), (592, 1822686), (593, 907758), (594, 900588),
    (595, 853236), (596, 632268), (597, 411300), (598, 190332), (599, 568824), (600, 347856),
    (601, 284412), (602, 1735020), (603, 1012812), (604, 290604), (606, 867510), (607, 145302),
    (610, 1261098), (611, 741876), (612, 222654), (614, 630549), (615, 111327), (618, 2598228),
    (619, 1732152), (620, 866076), (622, 1731435), (623, 865359), (624, 864642), (626, 840582),
    (627, 627294), (628, 414006), (629, 200718), (630, 560388), (631, 347100), (632, 280194),
    (634, 1074204), (635, 730476), (636, 386748), (637, 43020), (638, 716136), (639, 372408),
    (640, 358068), (642, 822228), (643, 498078), (644, 173928), (646, 411114), (647, 86964),
    (651, 464460), (652, 281706), (653, 424800), (654, 182490), (656, 418140), (657, 295380),
    (658, 418140), (659, 295380)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node22_checked : check (⟨[(270, 1)], 0⟩ :: ⟨[(230, 1)], 0⟩ :: ⟨[(224, 1)], 19⟩ :: ⟨[(264, 1)], 0⟩ :: ⟨[(224, 1)], 20⟩ :: ⟨[(250, 1)], 0⟩ :: ⟨[(224, 1)], 21⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(224, 1)], 23⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: rows) node22 = true :=
  by decide +kernel

private def node23 : Refutation 314 :=
  (.combination [
    (0, 178716396), (1, 14083566), (3, 13343616), (5, 13455684), (7, 18758448), (9, 7242462),
    (11, 21395574), (12, 11808504), (14, 13343616), (15, 13343616), (16, 26687232), (17, 37516896),
    (18, 11808504), (19, 14153112), (21, 15325416), (25, 1535112), (27, 1535112), (32, 1144344),
    (34, 1144344), (39, 390768), (40, 390768), (42, 3070224), (43, 3070224), (46, 390768),
    (47, 390768), (49, 3070224), (50, 3070224), (52, 1144344), (54, 1144344), (59, 1144344),
    (62, 1144344), (65, 390768), (66, 390768), (68, 3070224), (69, 3070224), (72, 390768),
    (73, 390768), (75, 3070224), (76, 3070224), (79, 1144344), (82, 1144344), (87, 1144344),
    (90, 1144344), (94, 390768), (95, 390768), (97, 3070224), (98, 3070224), (101, 390768),
    (102, 390768), (104, 3070224), (105, 3070224), (108, 1144344), (111, 1144344), (115, 1144344),
    (117, 1144344), (120, 390768), (121, 390768), (123, 3070224), (124, 3070224), (128, 390768),
    (129, 390768), (131, 3070224), (132, 3070224), (133, 1144344), (135, 1144344), (140, 13455684),
    (141, 1800186), (143, 739490), (146, 209294), (148, 209294), (154, 739490), (161, 209294),
    (163, 530196), (169, 209294), (171, 530196), (178, 739490), (187, 739490), (193, 948784),
    (195, 209294), (199, 948784), (201, 209294), (207, 739490), (214, 739490), (220, 948784),
    (223, 209294), (228, 948784), (231, 209294), (238, 739490), (245, 739490), (252, 209294),
    (254, 530196), (259, 209294), (261, 530196), (267, 739490), (268, 241942), (274, 49046472),
    (275, 892956), (276, 70800333), (277, 14153112), (278, 14083566), (280, 83591358), (281, 14153112),
    (282, 14083566), (283, 1172304), (284, 892956), (285, 74006262), (286, 18758448), (287, 13455684),
    (293, 80309052), (294, 16413840), (295, 11111076), (296, 1535112), (297, 120237912), (298, 18758448),
    (299, 15422544), (300, 2707416), (301, 1172304), (303, 1172304), (305, 122204772), (306, 18758448),
    (307, 13455684), (308, 2707416), (309, 892956), (310, 58972974), (311, 11808504), (312, 11738958),
    (314, 74004288), (315, 14153112), (316, 14083566), (319, 77884848), (323, 12980808), (324, 77884848),
    (328, 12980808), (331, 11530320), (332, 5476176), (333, 2834416), (334, 11530320), (336, 14083566),
    (338, 4268981), (359, 37406), (360, 1097492), (361, 1134898), (369, 1134898), (401, 1172304),
    (407, 1172304), (408, 1786266), (409, 515859), (410, 2183697), (411, 2218470), (412, 795381),
    (414, 2218470), (415, 3390774), (424, 34773), (434, 1311240), (470, 475026), (473, 655620),
    (475, 655620), (480, 1172304), (481, 1478980), (482, 907230), (483, 1478980), (484, 907230),
    (485, 1478980), (486, 907230), (487, 1237038), (488, 181404), (552, 418588), (553, 418588),
    (554, 418588), (555, 418588), (558, 1897568), (559, 1897568), (560, 1478980), (561, 1478980),
    (562, 1897568), (563, 1897568), (564, 1478980), (565, 1478980), (567, 241942), (572, 1897568),
    (573, 1897568), (574, 1478980), (575, 1478980), (576, 1897568), (577, 1897568), (578, 1478980),
    (579, 1478980), (582, 241942), (584, 418588), (585, 660530), (586, 660530), (587, 418588),
    (588, 42250698), (589, 28167132), (590, 14083566), (592, 28132359), (593, 14048793), (594, 14014020),
    (595, 37770120), (596, 24858858), (597, 11947596), (598, 208638), (599, 24789312), (600, 11878050),
    (601, 11808504), (602, 37516896), (603, 24536238), (604, 11555580), (606, 18758448), (607, 5777790),
    (610, 29757456), (611, 20181492), (612, 10605528), (613, 2564676), (614, 14878728), (615, 5302764),
    (618, 45445680), (619, 32730552), (620, 20015424), (621, 10007712), (622, 29394648), (623, 16679520),
    (624, 13343616), (626, 37578240), (627, 26829972), (628, 16081704), (629, 8040852), (630, 22838448),
    (631, 12090180), (632, 8098656), (634, 35425512), (635, 23686554), (636, 11947596), (637, 208638),
    (638, 23617008), (639, 11878050), (640, 11808504), (642, 35216874), (643, 22305612), (644, 9394350),
    (646, 21063762), (647, 8152500), (648, 6910650), (651, 17865492), (652, 17865492), (653, 17865492),
    (654, 14069232), (656, 13957428), (657, 13957428), (658, 15129732), (659, 15129732)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node23_checked : check (⟨[(270, -1)], -1⟩ :: ⟨[(230, 1)], 0⟩ :: ⟨[(224, 1)], 19⟩ :: ⟨[(264, 1)], 0⟩ :: ⟨[(224, 1)], 20⟩ :: ⟨[(250, 1)], 0⟩ :: ⟨[(224, 1)], 21⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(224, 1)], 23⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: rows) node23 = true :=
  by decide +kernel

private def node21 : Refutation 314 :=
  .split 270 0 node22 node23

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node21_checked : check (⟨[(230, 1)], 0⟩ :: ⟨[(224, 1)], 19⟩ :: ⟨[(264, 1)], 0⟩ :: ⟨[(224, 1)], 20⟩ :: ⟨[(250, 1)], 0⟩ :: ⟨[(224, 1)], 21⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(224, 1)], 23⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: rows) node21 = true :=
  Bool.and_eq_true_iff.mpr ⟨node22_checked, node23_checked⟩

private def node24 : Refutation 314 :=
  (.combination [
    (0, 1024246935), (2, 30230748), (4, 86636394), (6, 95347110), (8, 55331100), (10, 110662200),
    (11, 59429700), (13, 53647347), (14, 53647347), (15, 89124780), (16, 190694220), (17, 55331100),
    (18, 62617500), (20, 96161916), (21, 9125643), (24, 1820094), (26, 1820094), (28, 4870047),
    (30, 4870047), (31, 3640188), (34, 910800), (35, 958257), (37, 2730894), (40, 2730894),
    (44, 1820094), (47, 1820094), (51, 3640188), (55, 910800), (56, 958257), (59, 271602),
    (60, 271602), (62, 5141649), (63, 5141649), (64, 2139153), (65, 2139153), (67, 3687645),
    (68, 3687645), (69, 9740094), (70, 8829294), (71, 3049953), (72, 3049953), (74, 4598445),
    (75, 4598445), (76, 9740094), (77, 9740094), (79, 271602), (80, 271602), (84, 5141649),
    (85, 5141649), (87, 1229859), (88, 1229859), (90, 455400), (91, 6099906), (92, 6099906),
    (93, 2594553), (94, 2594553), (96, 3184788), (97, 3184788), (98, 9284694), (99, 10195494),
    (100, 3049953), (101, 3049953), (103, 3640188), (104, 3640188), (105, 9740094), (106, 9740094),
    (108, 1229859), (109, 1229859), (111, 455400), (112, 6099906), (113, 6099906), (114, 3640188),
    (117, 958257), (118, 1820094), (121, 1820094), (124, 455400), (125, 910800), (126, 1820094),
    (129, 1820094), (132, 3640188), (138, 958257), (139, 83178498), (140, 20367198), (142, 4000067),
    (149, 697232), (151, 697232), (153, 4000067), (160, 1366200), (162, 4000067), (170, 4000067),
    (177, 4000067), (184, 697232), (186, 3302835), (188, 1366200), (192, 6063499), (194, 2063432),
    (198, 4697299), (200, 697232), (204, 697232), (206, 3302835), (209, 1366200), (211, 697232),
    (213, 3302835), (215, 1366200), (219, 6063499), (222, 2063432), (227, 4697299), (230, 697232),
    (235, 697232), (237, 3302835), (240, 1366200), (244, 4000067), (251, 1366200), (253, 4000067),
    (260, 4000067), (266, 4000067), (273, 329242959), (274, 12902125), (275, 747399204), (276, 104354598),
    (277, 100426773), (278, 20868549), (279, 369704637), (280, 65071194), (281, 46627494), (282, 4870047),
    (283, 9556769), (284, 476500167), (285, 95347110), (286, 86636394), (288, 15543102), (292, 636919815),
    (293, 95347110), (294, 85270194), (295, 18226539), (296, 516256773), (297, 77997593), (298, 70340048),
    (299, 12175123), (300, 16909302), (304, 446004297), (305, 71306881), (306, 63649336), (307, 8829767),
    (308, 12902125), (309, 762370479), (310, 102988398), (311, 87277098), (312, 21779349), (313, 688937229),
    (314, 101622198), (315, 83178498), (316, 23145549), (317, 9556769), (319, 428813730), (322, 71468955),
    (323, 23017167), (325, 23017167), (326, 36887400), (327, 13820289), (328, 445208130), (332, 74201355),
    (336, 48817116), (337, 8136186), (366, 3345356), (368, 3345356), (394, 7465073), (395, 10810429),
    (402, 7465073), (404, 10810429), (411, 12049164), (412, 23584991), (419, 10635507), (420, 10635507),
    (421, 9221850), (422, 6147900), (424, 3073950), (436, 7855650), (464, 4383225), (466, 5749425),
    (469, 11535827), (478, 1366200), (480, 8000134), (482, 8000134), (484, 8000134), (486, 8000134),
    (496, 3640188), (497, 3640188), (498, 3640188), (499, 3640188), (508, 910800), (509, 910800),
    (511, 455400), (520, 47457), (521, 958257), (524, 958257), (525, 47457), (551, 1366200),
    (552, 1366200), (555, 1394464), (556, 1394464), (557, 9366334), (558, 9366334), (559, 10760798),
    (560, 10760798), (561, 8000134), (562, 8000134), (563, 9394598), (564, 9394598), (565, 1394464),
    (566, 1394464), (569, 1394464), (570, 1394464), (571, 9366334), (572, 9366334), (573, 10760798),
    (574, 10760798), (575, 8000134), (576, 8000134), (577, 9394598), (578, 9394598), (581, 1394464),
    (582, 1394464), (583, 1366200), (584, 1366200), (587, 229589598), (588, 150031374), (589, 70473150),
    (590, 11783475), (591, 146103549), (592, 66545325), (593, 62617500), (594, 157289694), (595, 115532247),
    (596, 73774800), (597, 36887400), (598, 100162497), (599, 58405050), (600, 43035300), (601, 190694220),
    (602, 115593653), (603, 40493086), (605, 95347110), (606, 20246543), (609, 182904426), (610, 115860771),
    (611, 48817116), (613, 105783855), (614, 38740200), (615, 28663284), (617, 185292287), (618, 127127362),
    (619, 68962437), (620, 22972635), (621, 119469817), (622, 61304892), (623, 53647347), (625, 178601575),
    (626, 123782006), (627, 68962437), (628, 22972635), (629, 116124461), (630, 61304892), (631, 53647347),
    (633, 174713898), (634, 109216149), (635, 43718400), (637, 101360499), (638, 35862750), (639, 28007100),
    (641, 156953298), (642, 96920349), (643, 36887400), (645, 78476649), (646, 18443700), (650, 81119266),
    (651, 77773910), (652, 80208466), (653, 76863110), (655, 85825893), (656, 60719391), (657, 84459693),
    (658, 60719391)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node24_checked : check (⟨[(230, -1)], -1⟩ :: ⟨[(224, 1)], 19⟩ :: ⟨[(264, 1)], 0⟩ :: ⟨[(224, 1)], 20⟩ :: ⟨[(250, 1)], 0⟩ :: ⟨[(224, 1)], 21⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(224, 1)], 23⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: rows) node24 = true :=
  by decide +kernel

private def node20 : Refutation 314 :=
  .split 230 0 node21 node24

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node20_checked : check (⟨[(224, 1)], 19⟩ :: ⟨[(264, 1)], 0⟩ :: ⟨[(224, 1)], 20⟩ :: ⟨[(250, 1)], 0⟩ :: ⟨[(224, 1)], 21⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(224, 1)], 23⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: rows) node20 = true :=
  Bool.and_eq_true_iff.mpr ⟨node21_checked, node24_checked⟩

private def node25 : Refutation 314 :=
  (.combination [
    (0, 2736), (1, 3042), (3, 11112), (5, 12024), (7, 6648), (9, 13296),
    (10, 3648), (12, 3648), (13, 3648), (14, 6084), (15, 24048), (16, 2940),
    (17, 4872), (19, 12024), (20, 4660), (138, 11112), (139, 4660), (272, 47316),
    (274, 68808), (275, 9192), (276, 8280), (277, 2160), (278, 21576), (279, 3648),
    (280, 2736), (281, 354), (283, 61116), (284, 12024), (285, 11112), (291, 106026),
    (292, 12024), (293, 11112), (294, 4491), (295, 17328), (296, 3648), (297, 2736),
    (303, 17328), (304, 3648), (305, 2736), (308, 17328), (309, 3648), (310, 2736),
    (312, 78084), (313, 11080), (314, 10168), (315, 2216), (318, 1224), (321, 204),
    (325, 5736), (326, 956), (330, 2130), (331, 355), (358, 1320), (366, 118),
    (367, 1792), (369, 224), (370, 472), (372, 1084), (373, 472), (376, 472),
    (382, 1096), (384, 944), (385, 3716), (393, 4188), (394, 472), (395, 472),
    (399, 4188), (401, 3244), (403, 944), (404, 472), (406, 1029), (410, 51),
    (411, 519), (420, 652), (423, 118), (452, 118), (468, 1548), (470, 51),
    (478, 652), (586, 18936), (587, 12816), (588, 6696), (589, 2736), (590, 11904),
    (591, 5784), (592, 4872), (593, 8820), (594, 6438), (595, 4056), (596, 2028),
    (597, 5644), (598, 3262), (599, 2468), (600, 24048), (601, 14484), (602, 4920),
    (604, 12024), (605, 2460), (608, 15066), (609, 8496), (610, 1926), (612, 7533),
    (613, 963), (616, 10944), (617, 8208), (618, 5472), (619, 2736), (620, 7296),
    (621, 4560), (622, 3648), (624, 10944), (625, 8208), (626, 5472), (627, 2736),
    (628, 7296), (629, 4560), (630, 3648), (632, 10944), (633, 8208), (634, 5472),
    (635, 2736), (636, 7296), (637, 4560), (638, 3648), (640, 17728), (641, 10428),
    (642, 3128), (644, 8864), (645, 1564), (649, 2704), (650, 2704), (651, 2704),
    (652, 2704), (654, 1792), (655, 1792), (656, 1792), (657, 1792)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node25_checked : check (⟨[(224, -1)], -20⟩ :: ⟨[(264, 1)], 0⟩ :: ⟨[(224, 1)], 20⟩ :: ⟨[(250, 1)], 0⟩ :: ⟨[(224, 1)], 21⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(224, 1)], 23⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: rows) node25 = true :=
  by decide +kernel

private def node19 : Refutation 314 :=
  .split 224 19 node20 node25

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node19_checked : check (⟨[(264, 1)], 0⟩ :: ⟨[(224, 1)], 20⟩ :: ⟨[(250, 1)], 0⟩ :: ⟨[(224, 1)], 21⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(224, 1)], 23⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: rows) node19 = true :=
  Bool.and_eq_true_iff.mpr ⟨node20_checked, node25_checked⟩

private def node26 : Refutation 314 :=
  (.combination [
    (0, 528), (2, 150), (4, 150), (6, 48), (8, 96), (9, 24),
    (11, 24), (12, 24), (14, 300), (15, 24), (16, 36), (18, 150),
    (19, 63), (137, 150), (138, 63), (271, 639), (273, 1377), (274, 150),
    (275, 150), (276, 57), (277, 120), (278, 24), (279, 24), (282, 825),
    (283, 150), (284, 150), (286, 15), (290, 1467), (291, 150), (292, 150),
    (294, 120), (295, 24), (296, 24), (302, 120), (303, 24), (304, 24),
    (307, 435), (308, 54), (309, 54), (310, 15), (311, 1335), (312, 150),
    (313, 150), (314, 51), (315, 15), (316, 24), (317, 36), (318, 24),
    (319, 24), (320, 18), (322, 24), (324, 48), (325, 12), (357, 18),
    (366, 20), (370, 6), (380, 4), (384, 63), (392, 63), (398, 48),
    (400, 63), (405, 21), (410, 4), (419, 8), (426, 63), (453, 24),
    (461, 39), (467, 25), (477, 8), (585, 222), (586, 129), (587, 36),
    (589, 129), (590, 36), (591, 36), (592, 72), (593, 48), (594, 24),
    (596, 48), (597, 24), (598, 24), (599, 300), (600, 175), (601, 50),
    (603, 150), (604, 25), (607, 600), (608, 450), (609, 300), (610, 150),
    (611, 513), (612, 363), (613, 426), (614, 378), (615, 72), (616, 48),
    (617, 24), (619, 48), (620, 24), (621, 24), (623, 72), (624, 48),
    (625, 24), (627, 48), (628, 24), (629, 24), (631, 102), (632, 63),
    (633, 24), (635, 63), (636, 24), (637, 24), (639, 198), (640, 107),
    (641, 16), (643, 99), (644, 8), (648, 24), (649, 24), (650, 24),
    (651, 39), (653, 39), (654, 24), (655, 24), (656, 24)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node26_checked : check (⟨[(264, -1)], -1⟩ :: ⟨[(224, 1)], 20⟩ :: ⟨[(250, 1)], 0⟩ :: ⟨[(224, 1)], 21⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(224, 1)], 23⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: rows) node26 = true :=
  by decide +kernel

private def node18 : Refutation 314 :=
  .split 264 0 node19 node26

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node18_checked : check (⟨[(224, 1)], 20⟩ :: ⟨[(250, 1)], 0⟩ :: ⟨[(224, 1)], 21⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(224, 1)], 23⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: rows) node18 = true :=
  Bool.and_eq_true_iff.mpr ⟨node19_checked, node26_checked⟩

private def node27 : Refutation 314 :=
  (.combination [
    (0, 684), (1, 2136), (3, 2364), (5, 2364), (7, 4728), (8, 912),
    (10, 912), (11, 912), (12, 738), (13, 4728), (14, 738), (15, 1236),
    (17, 2364), (18, 842), (136, 2136), (137, 842), (270, 8934), (272, 10488),
    (273, 1668), (274, 1440), (275, 216), (276, 3549), (277, 738), (278, 510),
    (281, 11748), (282, 2364), (283, 2136), (289, 20013), (290, 2306), (291, 2078),
    (292, 784), (293, 4332), (294, 912), (295, 684), (301, 4332), (302, 912),
    (303, 684), (306, 4332), (307, 912), (308, 684), (310, 11748), (311, 2364),
    (312, 2136), (316, 324), (319, 54), (323, 2136), (324, 356), (356, 336),
    (359, 64), (365, 162), (366, 182), (367, 336), (368, 116), (370, 278),
    (371, 116), (374, 116), (379, 44), (382, 116), (383, 523), (384, 87),
    (385, 116), (391, 639), (392, 203), (393, 232), (397, 610), (399, 494),
    (401, 319), (403, 29), (404, 280), (418, 280), (421, 29), (425, 29),
    (450, 29), (452, 29), (466, 280), (476, 280), (584, 4140), (585, 2916),
    (586, 1692), (587, 684), (588, 2688), (589, 1464), (590, 1236), (591, 2040),
    (592, 1530), (593, 1020), (594, 510), (595, 1331), (596, 821), (597, 622),
    (598, 4728), (599, 2872), (600, 1016), (602, 2364), (603, 508), (606, 3608),
    (607, 2314), (608, 1020), (609, 510), (610, 2115), (611, 821), (612, 622),
    (614, 2736), (615, 2052), (616, 1368), (617, 684), (618, 1824), (619, 1140),
    (620, 912), (622, 2736), (623, 2052), (624, 1368), (625, 684), (626, 1824),
    (627, 1140), (628, 912), (630, 2736), (631, 2052), (632, 1368), (633, 684),
    (634, 1824), (635, 1140), (636, 912), (638, 4728), (639, 2872), (640, 1016),
    (642, 2364), (643, 508), (647, 680), (648, 680), (649, 680), (650, 680),
    (652, 452), (653, 452), (654, 452), (655, 452)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node27_checked : check (⟨[(224, -1)], -21⟩ :: ⟨[(250, 1)], 0⟩ :: ⟨[(224, 1)], 21⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(224, 1)], 23⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: rows) node27 = true :=
  by decide +kernel

private def node17 : Refutation 314 :=
  .split 224 20 node18 node27

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node17_checked : check (⟨[(250, 1)], 0⟩ :: ⟨[(224, 1)], 21⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(224, 1)], 23⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: rows) node17 = true :=
  Bool.and_eq_true_iff.mpr ⟨node18_checked, node27_checked⟩

private def node28 : Refutation 314 :=
  (.combination [
    (0, 6321770), (2, 162042), (4, 106236), (6, 246228), (7, 139992), (9, 147138),
    (10, 147138), (11, 110796), (12, 324084), (13, 135024), (14, 135024), (16, 834072),
    (17, 325296), (19, 1656), (20, 19620), (22, 19620), (24, 5850), (26, 4194),
    (27, 19620), (29, 9576), (31, 3312), (34, 1656), (37, 30852), (38, 21276),
    (39, 3312), (41, 1656), (44, 21276), (45, 30852), (46, 3312), (47, 5850),
    (50, 13770), (51, 13770), (53, 13770), (54, 15426), (57, 17082), (60, 5850),
    (61, 4194), (63, 42552), (64, 25470), (65, 11700), (66, 11700), (67, 5850),
    (68, 4194), (70, 25470), (71, 42552), (72, 11700), (73, 11700), (75, 1656),
    (78, 17082), (79, 17082), (80, 7506), (81, 5850), (82, 13770), (85, 15426),
    (89, 7506), (90, 5850), (92, 42552), (93, 42552), (94, 15012), (95, 11700),
    (96, 7506), (97, 5850), (99, 42552), (100, 42552), (101, 15012), (102, 11700),
    (103, 13770), (106, 15426), (110, 21276), (112, 7920), (117, 1656), (118, 27540),
    (119, 19620), (125, 1656), (126, 19620), (127, 27540), (128, 4194), (131, 17082),
    (132, 17082), (133, 17082), (135, 798660), (136, 341604), (138, 20160), (145, 1242),
    (147, 1242), (149, 20160), (158, 20160), (166, 20160), (173, 20160), (180, 1242),
    (182, 18918), (188, 21402), (190, 1242), (194, 21402), (196, 1242), (200, 1242),
    (202, 18918), (208, 1242), (209, 18918), (211, 2484), (212, 2484), (215, 21402),
    (218, 1242), (223, 21402), (226, 1242), (232, 1242), (233, 18918), (235, 2484),
    (236, 2484), (240, 20160), (249, 20160), (256, 20160), (262, 20160), (269, 3519108),
    (270, 146628), (271, 7963980), (272, 832416), (273, 798660), (274, 348696), (275, 7963980),
    (276, 832416), (277, 798660), (278, 348696), (279, 146628), (280, 8136388), (281, 880350),
    (282, 826336), (283, 359154), (284, 337878), (286, 337878), (288, 8460420), (289, 863268),
    (290, 802386), (291, 376236), (292, 861693), (293, 158838), (294, 85842), (295, 5850),
    (300, 1509585), (301, 220542), (302, 147546), (303, 36702), (304, 146628), (305, 7953216),
    (306, 834072), (307, 798660), (308, 347040), (309, 7846152), (310, 834072), (311, 798660),
    (312, 347040), (313, 146628), (322, 104580), (323, 17430), (325, 2871864), (328, 478644),
    (330, 2871864), (333, 478644), (380, 178308), (382, 161226), (383, 3312), (390, 176652),
    (391, 166194), (411, 8853), (412, 8853), (413, 54768), (414, 53388), (417, 55044),
    (418, 53388), (424, 22122), (426, 25383), (429, 25383), (432, 276), (464, 19602),
    (466, 19602), (468, 2484), (471, 2484), (476, 40320), (477, 16668), (478, 40320),
    (479, 33750), (480, 40320), (481, 15012), (482, 40320), (483, 28782), (492, 11700),
    (493, 7506), (494, 15012), (495, 5850), (519, 3312), (530, 7920), (531, 9576),
    (551, 2484), (552, 2484), (553, 40320), (554, 40320), (555, 42804), (556, 42804),
    (557, 40320), (558, 40320), (559, 42804), (560, 42804), (561, 2484), (562, 2484),
    (567, 40320), (568, 40320), (569, 42804), (570, 42804), (571, 40320), (572, 40320),
    (573, 42804), (574, 42804), (583, 1102464), (584, 652500), (585, 202536), (586, 101268),
    (587, 618744), (588, 168780), (589, 135024), (590, 1102464), (591, 652500), (592, 202536),
    (593, 101268), (594, 618744), (595, 168780), (596, 135024), (597, 1042392), (598, 575210),
    (599, 108028), (601, 521196), (602, 54014), (605, 952128), (606, 525978), (607, 99828),
    (608, 49914), (609, 487218), (610, 61068), (611, 22308), (613, 300816), (614, 220824),
    (615, 140832), (616, 66690), (617, 173211), (618, 93219), (619, 45606), (621, 362520),
    (622, 251676), (623, 140832), (624, 66690), (625, 204063), (626, 93219), (627, 45606),
    (629, 1112400), (630, 660780), (631, 209160), (632, 104580), (633, 625644), (634, 174024),
    (635, 138888), (637, 1007820), (638, 556200), (639, 104580), (641, 520788), (642, 69168),
    (643, 33756), (646, 393000), (647, 423852), (648, 391344), (649, 418884), (650, 34856),
    (651, 524988), (652, 524988), (653, 177174), (654, 177174)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node28_checked : check (⟨[(250, -1)], -1⟩ :: ⟨[(224, 1)], 21⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(224, 1)], 23⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: rows) node28 = true :=
  by decide +kernel

private def node16 : Refutation 314 :=
  .split 250 0 node17 node28

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node16_checked : check (⟨[(224, 1)], 21⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(224, 1)], 23⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: rows) node16 = true :=
  Bool.and_eq_true_iff.mpr ⟨node17_checked, node28_checked⟩

private def node29 : Refutation 314 :=
  (.combination [
    (0, 432), (1, 1212), (3, 1212), (5, 2424), (6, 576), (8, 576),
    (9, 576), (10, 438), (11, 2424), (12, 438), (13, 612), (15, 1212),
    (16, 410), (134, 1068), (135, 410), (268, 4434), (270, 3420), (271, 660),
    (272, 516), (273, 24), (274, 2115), (275, 438), (276, 294), (279, 5874),
    (280, 1212), (281, 1068), (287, 9759), (288, 1166), (289, 1022), (290, 364),
    (291, 2736), (292, 576), (293, 432), (299, 2736), (300, 576), (301, 432),
    (304, 2736), (305, 576), (306, 432), (308, 5874), (309, 1212), (310, 1068),
    (314, 36), (317, 6), (321, 1068), (322, 178), (329, 1068), (332, 178),
    (354, 156), (357, 106), (363, 18), (364, 40), (365, 156), (366, 92),
    (368, 110), (369, 92), (372, 92), (377, 84), (381, 157), (382, 69),
    (383, 92), (385, 92), (389, 249), (390, 161), (391, 276), (395, 134),
    (397, 134), (399, 253), (401, 23), (402, 130), (416, 130), (419, 23),
    (423, 23), (448, 23), (450, 23), (464, 130), (474, 130), (582, 1884),
    (583, 1392), (584, 900), (585, 432), (586, 1248), (587, 756), (588, 612),
    (589, 1176), (590, 882), (591, 588), (592, 294), (593, 761), (594, 467),
    (595, 346), (596, 2424), (597, 1486), (598, 548), (600, 1212), (601, 274),
    (604, 1904), (605, 1246), (606, 588), (607, 294), (608, 1125), (609, 467),
    (610, 346), (612, 1728), (613, 1296), (614, 864), (615, 432), (616, 1152),
    (617, 720), (618, 576), (620, 1728), (621, 1296), (622, 864), (623, 432),
    (624, 1152), (625, 720), (626, 576), (628, 1728), (629, 1296), (630, 864),
    (631, 432), (632, 1152), (633, 720), (634, 576), (636, 2424), (637, 1486),
    (638, 548), (640, 1212), (641, 274), (645, 392), (646, 392), (647, 392),
    (648, 392), (650, 248), (651, 248), (652, 248), (653, 248)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node29_checked : check (⟨[(224, -1)], -22⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(224, 1)], 23⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: rows) node29 = true :=
  by decide +kernel

private def node15 : Refutation 314 :=
  .split 224 21 node16 node29

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node15_checked : check (⟨[(254, 1)], 0⟩ :: ⟨[(224, 1)], 23⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: rows) node15 = true :=
  Bool.and_eq_true_iff.mpr ⟨node16_checked, node29_checked⟩

private def node30 : Refutation 314 :=
  (.combination [
    (0, 284), (2, 54), (4, 108), (5, 12), (7, 12), (8, 12),
    (9, 12), (11, 12), (12, 36), (14, 80), (15, 34), (133, 80),
    (134, 34), (267, 342), (268, 10), (269, 642), (270, 80), (271, 80),
    (272, 22), (273, 270), (274, 32), (275, 32), (276, 10), (278, 786),
    (279, 80), (280, 80), (284, 10), (286, 774), (287, 80), (288, 80),
    (289, 34), (290, 60), (291, 12), (292, 12), (298, 60), (299, 12),
    (300, 12), (303, 60), (304, 12), (305, 12), (307, 570), (308, 80),
    (309, 80), (310, 13), (313, 36), (314, 12), (316, 8), (317, 12),
    (320, 54), (321, 11), (324, 12), (325, 12), (326, 4), (327, 12),
    (331, 2), (354, 8), (364, 12), (367, 4), (380, 34), (388, 34),
    (394, 34), (396, 24), (408, 8), (415, 1), (420, 34), (445, 22),
    (454, 12), (473, 9), (581, 152), (582, 94), (583, 36), (585, 94),
    (586, 36), (587, 36), (588, 56), (589, 34), (590, 12), (592, 34),
    (593, 12), (594, 12), (595, 320), (596, 240), (597, 160), (598, 80),
    (599, 274), (600, 194), (601, 228), (602, 204), (603, 104), (604, 58),
    (605, 12), (607, 58), (608, 12), (609, 12), (611, 36), (612, 24),
    (613, 12), (615, 24), (616, 12), (617, 12), (619, 36), (620, 24),
    (621, 12), (623, 24), (624, 12), (625, 12), (627, 36), (628, 24),
    (629, 12), (631, 24), (632, 12), (633, 12), (635, 134), (636, 76),
    (637, 18), (639, 67), (640, 9), (644, 22), (645, 12), (646, 12),
    (647, 12), (649, 12), (650, 22), (651, 12), (652, 12)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node30_checked : check (⟨[(254, -1)], -1⟩ :: ⟨[(224, 1)], 23⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: rows) node30 = true :=
  by decide +kernel

private def node14 : Refutation 314 :=
  .split 254 0 node15 node30

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node14_checked : check (⟨[(224, 1)], 23⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: rows) node14 = true :=
  Bool.and_eq_true_iff.mpr ⟨node15_checked, node30_checked⟩

private def node31 : Refutation 314 :=
  (.combination [
    (0, 21358), (1, 33768), (3, 67536), (4, 24384), (6, 24384), (7, 24384),
    (8, 24384), (9, 24384), (10, 24384), (11, 24384), (13, 33768), (14, 8211),
    (15, 614), (24, 614), (32, 614), (39, 614), (44, 614), (53, 614),
    (57, 614), (64, 614), (73, 614), (81, 614), (86, 614), (93, 614),
    (102, 614), (107, 614), (113, 614), (121, 614), (125, 614), (132, 27672),
    (133, 8211), (266, 107649), (268, 115824), (269, 24384), (270, 18288), (272, 115824),
    (273, 24384), (274, 18288), (277, 115824), (278, 24384), (279, 18288), (285, 115824),
    (286, 24384), (287, 18288), (289, 115824), (290, 24384), (291, 18288), (297, 115824),
    (298, 24384), (299, 18288), (302, 115824), (303, 24384), (304, 18288), (306, 152196),
    (307, 33768), (308, 27672), (319, 27672), (320, 4612), (351, 698), (354, 347),
    (355, 3519), (356, 3519), (357, 1281), (360, 1891), (362, 528), (363, 6945),
    (364, 3519), (365, 2821), (369, 3024), (372, 3519), (373, 495), (378, 2346),
    (379, 1173), (381, 2346), (383, 2346), (386, 2346), (387, 4692), (388, 1173),
    (389, 2346), (391, 1173), (394, 4692), (396, 3519), (397, 4692), (414, 738),
    (434, 1228), (436, 1228), (438, 1228), (440, 1228), (442, 1842), (443, 528),
    (444, 1842), (446, 1314), (448, 1842), (449, 1842), (450, 1842), (452, 1842),
    (472, 2580), (497, 1228), (498, 1228), (499, 1228), (500, 1228), (509, 1228),
    (510, 1228), (511, 1228), (512, 1228), (529, 1228), (530, 1228), (531, 1228),
    (532, 1228), (540, 1228), (541, 1228), (542, 1228), (543, 1228), (580, 73152),
    (581, 54864), (582, 36576), (583, 18288), (584, 48768), (585, 30480), (586, 24384),
    (587, 73152), (588, 54864), (589, 36576), (590, 18288), (591, 48768), (592, 30480),
    (593, 24384), (594, 73152), (595, 54864), (596, 36576), (597, 18288), (598, 48768),
    (599, 30480), (600, 24384), (602, 73152), (603, 54864), (604, 36576), (605, 18288),
    (606, 48768), (607, 30480), (608, 24384), (610, 73152), (611, 54864), (612, 36576),
    (613, 18288), (614, 48768), (615, 30480), (616, 24384), (618, 73152), (619, 54864),
    (620, 36576), (621, 18288), (622, 48768), (623, 30480), (624, 24384), (626, 73152),
    (627, 54864), (628, 36576), (629, 18288), (630, 48768), (631, 30480), (632, 24384),
    (634, 67536), (635, 42444), (636, 17352), (638, 33768), (639, 8676), (643, 19188),
    (644, 19188), (645, 19188), (646, 19188), (648, 11250), (649, 11250), (650, 11250),
    (651, 11250)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node31_checked : check (⟨[(224, -1)], -24⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: rows) node31 = true :=
  by decide +kernel

private def node13 : Refutation 314 :=
  .split 224 23 node14 node31

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node13_checked : check (⟨[(304, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: rows) node13 = true :=
  Bool.and_eq_true_iff.mpr ⟨node14_checked, node31_checked⟩

private def node32 : Refutation 314 :=
  (.combination [
    (0, 25078), (3, 1478), (5, 1478), (6, 1478), (7, 1478), (8, 1478),
    (9, 4562), (10, 4190), (12, 7368), (13, 2945), (14, 6), (23, 6),
    (31, 6), (38, 6), (43, 6), (52, 6), (56, 6), (63, 6),
    (72, 6), (80, 6), (85, 6), (92, 6), (101, 6), (106, 6),
    (112, 6), (120, 6), (124, 6), (131, 7378), (132, 2945), (265, 30969),
    (267, 54374), (268, 7368), (269, 7378), (270, 1589), (271, 52328), (272, 7368),
    (273, 7378), (274, 1403), (276, 7445), (277, 1478), (278, 1488), (284, 69290),
    (285, 7368), (286, 7378), (287, 2945), (288, 7445), (289, 1478), (290, 1488),
    (296, 7445), (297, 1478), (298, 1488), (301, 7445), (302, 1478), (303, 1488),
    (305, 70763), (306, 7368), (307, 7378), (311, 4200), (312, 1488), (314, 948),
    (315, 1488), (319, 248), (322, 1488), (323, 1488), (324, 496), (325, 4572),
    (326, 1488), (329, 1010), (350, 904), (357, 390), (364, 168), (365, 284),
    (371, 1152), (378, 2945), (386, 2945), (392, 2945), (395, 2945), (431, 2945),
    (433, 12), (435, 12), (437, 12), (439, 12), (443, 13), (444, 13),
    (445, 13), (446, 13), (447, 13), (448, 13), (449, 13), (450, 1475),
    (453, 1488), (457, 5), (459, 5), (461, 5), (463, 5), (465, 5),
    (468, 5), (469, 5), (496, 12), (497, 12), (498, 12), (499, 12),
    (508, 12), (509, 12), (510, 12), (511, 12), (528, 12), (529, 12),
    (530, 12), (531, 12), (539, 12), (540, 12), (541, 12), (542, 12),
    (579, 15748), (580, 9964), (581, 4180), (583, 9969), (584, 4185), (585, 4190),
    (586, 16492), (587, 10522), (588, 4552), (590, 10527), (591, 4557), (592, 4562),
    (593, 4434), (594, 2951), (595, 1468), (597, 2956), (598, 1473), (599, 1478),
    (601, 10324), (602, 5896), (603, 1468), (605, 5901), (606, 1473), (607, 1478),
    (609, 4434), (610, 2951), (611, 1468), (613, 2956), (614, 1473), (615, 1478),
    (617, 4434), (618, 2951), (619, 1468), (621, 2956), (622, 1473), (623, 1478),
    (625, 4434), (626, 2951), (627, 1468), (629, 2956), (630, 1473), (631, 1478),
    (633, 29512), (634, 22134), (635, 14756), (636, 7378), (637, 25089), (638, 17711),
    (639, 20666), (641, 17710), (642, 1496), (643, 1496), (644, 1496), (645, 1496),
    (647, 1488), (648, 1488), (649, 1488), (650, 1488)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node32_checked : check (⟨[(304, -1)], -1⟩ :: ⟨[(224, 1)], 24⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: rows) node32 = true :=
  by decide +kernel

private def node12 : Refutation 314 :=
  .split 304 0 node13 node32

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node12_checked : check (⟨[(224, 1)], 24⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: rows) node12 = true :=
  Bool.and_eq_true_iff.mpr ⟨node13_checked, node32_checked⟩

private def node33 : Refutation 314 :=
  (.combination [
    (0, 326), (1, 238), (2, 238), (4, 238), (5, 238), (6, 238),
    (7, 238), (8, 238), (9, 238), (11, 268), (12, 30), (13, 16),
    (22, 16), (30, 16), (37, 16), (42, 16), (51, 16), (55, 16),
    (62, 16), (71, 16), (79, 16), (84, 16), (91, 16), (100, 16),
    (105, 16), (111, 16), (119, 16), (123, 16), (130, 186), (131, 30),
    (264, 648), (266, 1153), (267, 238), (268, 156), (270, 1153), (271, 238),
    (272, 156), (275, 1153), (276, 238), (277, 156), (283, 1153), (284, 238),
    (285, 156), (287, 1153), (288, 238), (289, 156), (295, 1153), (296, 238),
    (297, 156), (300, 1153), (301, 238), (302, 156), (304, 1153), (305, 238),
    (306, 156), (376, 15), (377, 15), (383, 15), (385, 15), (391, 15),
    (392, 15), (394, 15), (396, 15), (414, 15), (415, 15), (417, 15),
    (419, 15), (421, 15), (424, 15), (427, 15), (430, 15), (432, 32),
    (434, 32), (436, 32), (438, 32), (440, 63), (442, 63), (444, 63),
    (447, 63), (448, 63), (450, 63), (452, 63), (454, 63), (495, 32),
    (496, 32), (497, 32), (498, 32), (507, 32), (508, 32), (509, 32),
    (510, 32), (527, 32), (528, 32), (529, 32), (530, 32), (538, 32),
    (539, 32), (540, 32), (541, 32), (578, 624), (579, 468), (580, 312),
    (581, 156), (582, 401), (583, 245), (584, 178), (585, 624), (586, 468),
    (587, 312), (588, 156), (589, 401), (590, 245), (591, 178), (592, 624),
    (593, 468), (594, 312), (595, 156), (596, 401), (597, 245), (598, 178),
    (600, 624), (601, 468), (602, 312), (603, 156), (604, 401), (605, 245),
    (606, 178), (608, 624), (609, 468), (610, 312), (611, 156), (612, 401),
    (613, 245), (614, 178), (616, 624), (617, 468), (618, 312), (619, 156),
    (620, 401), (621, 245), (622, 178), (624, 624), (625, 468), (626, 312),
    (627, 156), (628, 401), (629, 245), (630, 178), (632, 624), (633, 468),
    (634, 312), (635, 156), (636, 401), (637, 245), (638, 178), (641, 256),
    (642, 256), (643, 256), (644, 256), (646, 126), (647, 126), (648, 126),
    (649, 126)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node33_checked : check (⟨[(224, -1)], -25⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: rows) node33 = true :=
  by decide +kernel

private def node11 : Refutation 314 :=
  .split 224 24 node12 node33

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node11_checked : check (⟨[(305, 1)], 0⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: rows) node11 = true :=
  Bool.and_eq_true_iff.mpr ⟨node12_checked, node33_checked⟩

private def node34 : Refutation 314 :=
  (.combination [
    (0, 40984467), (1, 2165544), (3, 1940484), (4, 2007984), (5, 2390604), (6, 1940484),
    (7, 359640), (8, 2165544), (10, 2165544), (11, 225060), (12, 33758), (15, 75020),
    (17, 75020), (22, 33758), (25, 41262), (26, 41262), (29, 33758), (35, 174348),
    (36, 208106), (38, 65570), (39, 65570), (42, 33758), (46, 41262), (47, 41262),
    (48, 75020), (51, 41262), (54, 33758), (61, 208106), (62, 174348), (64, 174348),
    (65, 174348), (68, 75020), (71, 41262), (76, 75020), (79, 41262), (83, 33758),
    (90, 208106), (91, 174348), (93, 174348), (94, 174348), (97, 75020), (100, 41262),
    (104, 108778), (106, 75020), (110, 33758), (118, 208106), (122, 108778), (124, 75020),
    (129, 2383104), (130, 11250), (138, 3750), (140, 3750), (143, 210060), (144, 210060),
    (148, 213810), (149, 213810), (151, 210060), (152, 210060), (156, 213810), (157, 213810),
    (159, 210060), (160, 210060), (164, 213810), (165, 213810), (167, 210060), (168, 210060),
    (172, 213810), (173, 213810), (181, 7500), (187, 7500), (193, 7500), (200, 7500),
    (207, 7500), (215, 7500), (223, 7500), (231, 7500), (233, 3750), (236, 3750),
    (241, 3750), (244, 3750), (248, 3750), (251, 3750), (255, 3750), (258, 3750),
    (263, 7190562), (265, 10415100), (266, 2165544), (267, 1752924), (269, 2405532), (270, 359640),
    (271, 470064), (274, 9702420), (275, 1940484), (276, 1940484), (280, 292562), (282, 11953020),
    (283, 2390604), (284, 2390604), (286, 10039920), (287, 2007984), (288, 2007984), (292, 370906),
    (294, 9702420), (295, 1940484), (296, 1940484), (299, 13993536), (300, 2165544), (301, 2394354),
    (303, 14888337), (304, 2916567), (305, 2394354), (308, 2007984), (309, 515064), (310, 1940484),
    (312, 743922), (314, 470064), (317, 78344), (319, 1940484), (320, 1122780), (321, 2390604),
    (322, 908978), (341, 14366124), (342, 2394354), (345, 14366124), (347, 2394354), (351, 225060),
    (361, 33750), (362, 326334), (374, 191310), (376, 33750), (382, 185888), (383, 191310),
    (387, 225060), (392, 225060), (394, 230482), (399, 142532), (408, 172564), (428, 250341),
    (430, 424689), (431, 67516), (433, 67516), (435, 67516), (437, 67516), (440, 8856),
    (441, 50562), (442, 50562), (443, 143880), (445, 50562), (446, 50562), (457, 55212),
    (467, 326334), (478, 249526), (479, 249526), (483, 523044), (485, 523044), (494, 108778),
    (495, 283126), (498, 108778), (499, 108778), (506, 283126), (507, 108778), (510, 150040),
    (511, 324388), (512, 108778), (514, 324388), (515, 150040), (516, 108778), (518, 150040),
    (519, 324388), (521, 108778), (522, 324388), (523, 150040), (525, 108778), (526, 217556),
    (527, 391904), (528, 67516), (529, 67516), (535, 174348), (536, 174348), (537, 391904),
    (538, 217556), (539, 67516), (540, 67516), (545, 206310), (549, 206310), (553, 206310),
    (555, 206310), (560, 206310), (564, 206310), (568, 206310), (572, 206310), (577, 6496632),
    (578, 4743708), (579, 2990784), (580, 1237860), (581, 4331088), (582, 2578164), (583, 2165544),
    (584, 1078920), (585, 664068), (586, 249216), (588, 719280), (589, 304428), (590, 359640),
    (591, 5821452), (592, 3880968), (593, 1940484), (595, 3880968), (596, 1940484), (597, 1940484),
    (599, 7171812), (600, 4781208), (601, 2390604), (603, 4781208), (604, 2390604), (605, 2390604),
    (607, 6023952), (608, 4015968), (609, 2007984), (611, 4015968), (612, 2007984), (613, 2007984),
    (615, 5821452), (616, 3880968), (617, 1940484), (619, 3880968), (620, 1940484), (621, 1940484),
    (623, 6496632), (624, 4428612), (625, 2360592), (626, 1271574), (627, 4331088), (628, 2263068),
    (629, 2165544), (631, 9577416), (632, 7183062), (633, 4788708), (634, 2394354), (635, 6660849),
    (636, 4266495), (637, 3744282), (638, 827715), (640, 965208), (641, 965208), (642, 2491878),
    (643, 2491878), (645, 1940484), (646, 1186958), (647, 1940484), (648, 1265302)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node34_checked : check (⟨[(305, -1)], -1⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: rows) node34 = true :=
  by decide +kernel

private def node10 : Refutation 314 :=
  .split 305 0 node11 node34

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node10_checked : check (⟨[(295, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: rows) node10 = true :=
  Bool.and_eq_true_iff.mpr ⟨node11_checked, node34_checked⟩

private def node35 : Refutation 314 :=
  (.combination [
    (0, 1392), (2, 66), (3, 108), (4, 108), (5, 66), (6, 108),
    (7, 108), (9, 108), (10, 21), (53, 8), (56, 8), (57, 8),
    (58, 8), (82, 8), (85, 8), (86, 8), (88, 8), (109, 8),
    (128, 108), (129, 21), (262, 387), (264, 540), (265, 108), (266, 108),
    (268, 540), (269, 108), (270, 108), (273, 330), (274, 66), (275, 66),
    (277, 21), (281, 540), (282, 108), (283, 108), (285, 540), (286, 108),
    (287, 108), (289, 21), (293, 330), (294, 66), (295, 66), (297, 21),
    (298, 849), (299, 120), (300, 108), (301, 21), (302, 837), (303, 108),
    (304, 108), (305, 21), (306, 21), (308, 96), (309, 42), (311, 23),
    (312, 108), (313, 12), (314, 24), (316, 24), (317, 12), (321, 2),
    (322, 96), (323, 66), (325, 108), (326, 45), (339, 522), (341, 87),
    (343, 522), (346, 87), (347, 21), (356, 21), (367, 21), (368, 21),
    (382, 21), (392, 21), (424, 4), (426, 12), (430, 8), (434, 8),
    (438, 8), (440, 8), (441, 8), (443, 8), (444, 8), (445, 8),
    (525, 8), (537, 8), (576, 324), (577, 216), (578, 108), (580, 216),
    (581, 108), (582, 108), (583, 324), (584, 216), (585, 108), (587, 216),
    (588, 108), (589, 108), (590, 198), (591, 132), (592, 66), (594, 132),
    (595, 66), (596, 66), (598, 324), (599, 216), (600, 108), (602, 216),
    (603, 108), (604, 108), (606, 324), (607, 216), (608, 108), (610, 216),
    (611, 108), (612, 108), (614, 198), (615, 132), (616, 66), (618, 132),
    (619, 66), (620, 66), (622, 306), (623, 219), (624, 132), (625, 66),
    (626, 207), (627, 120), (628, 108), (629, 30), (630, 306), (631, 219),
    (632, 132), (633, 66), (634, 219), (635, 132), (636, 132), (637, 66),
    (639, 66), (640, 66), (641, 87), (642, 87), (644, 87), (645, 66),
    (646, 87), (647, 66)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node35_checked : check (⟨[(295, -1)], -1⟩ :: ⟨[(224, 1)], 25⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: rows) node35 = true :=
  by decide +kernel

private def node9 : Refutation 314 :=
  .split 295 0 node10 node35

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node9_checked : check (⟨[(224, 1)], 25⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: rows) node9 = true :=
  Bool.and_eq_true_iff.mpr ⟨node10_checked, node35_checked⟩

private def node36 : Refutation 314 :=
  (.combination [
    (0, 6811), (1, 3972), (2, 3972), (3, 3972), (4, 3972), (5, 2772),
    (6, 2772), (8, 3780), (9, 192), (10, 276), (13, 64), (15, 64),
    (19, 340), (21, 64), (27, 276), (34, 276), (39, 340), (41, 64),
    (46, 64), (48, 212), (52, 276), (59, 276), (66, 64), (68, 212),
    (74, 64), (76, 212), (81, 276), (88, 276), (95, 64), (97, 212),
    (102, 340), (104, 64), (108, 276), (116, 276), (120, 340), (122, 64),
    (127, 2511), (129, 576), (131, 120), (132, 384), (134, 384), (136, 192),
    (138, 192), (141, 312), (142, 192), (144, 1008), (145, 1008), (146, 624),
    (147, 624), (148, 192), (151, 312), (156, 192), (159, 312), (165, 312),
    (166, 192), (168, 1008), (169, 1008), (170, 624), (171, 624), (175, 120),
    (177, 384), (178, 384), (180, 504), (186, 504), (195, 120), (196, 384),
    (197, 384), (202, 120), (203, 384), (204, 384), (207, 504), (215, 504),
    (226, 120), (227, 384), (228, 384), (232, 312), (233, 192), (235, 1008),
    (236, 1008), (237, 624), (238, 624), (239, 192), (242, 312), (246, 192),
    (249, 312), (254, 312), (255, 192), (257, 1008), (258, 1008), (259, 624),
    (260, 624), (261, 6357), (263, 23751), (264, 3780), (265, 3087), (266, 504),
    (267, 23751), (268, 3780), (269, 3087), (270, 504), (272, 19335), (273, 3972),
    (274, 2511), (276, 192), (278, 192), (280, 19335), (281, 3972), (282, 2511),
    (284, 19335), (285, 3972), (286, 2511), (288, 192), (290, 192), (292, 19335),
    (293, 3972), (294, 2511), (297, 23751), (298, 3780), (299, 3087), (300, 504),
    (301, 23751), (302, 3780), (303, 3087), (304, 504), (342, 2772), (343, 2772),
    (345, 924), (414, 312), (416, 312), (418, 312), (421, 312), (429, 552),
    (431, 552), (433, 552), (435, 552), (437, 462), (439, 828), (440, 285),
    (441, 516), (442, 54), (443, 177), (444, 828), (445, 516), (446, 516),
    (447, 543), (451, 651), (488, 624), (489, 624), (490, 624), (491, 624),
    (492, 680), (493, 680), (494, 552), (495, 552), (504, 680), (505, 680),
    (506, 552), (507, 552), (508, 128), (509, 128), (512, 128), (513, 128),
    (516, 128), (517, 128), (520, 128), (521, 128), (524, 680), (525, 680),
    (526, 552), (527, 552), (535, 680), (536, 680), (537, 552), (538, 552),
    (575, 9324), (576, 6741), (577, 4158), (578, 2079), (579, 6048), (580, 3465),
    (581, 2772), (582, 9324), (583, 6741), (584, 4158), (585, 2079), (586, 6048),
    (587, 3465), (588, 2772), (589, 10044), (590, 7533), (591, 5022), (592, 2511),
    (593, 6384), (594, 3873), (595, 2724), (597, 10044), (598, 7533), (599, 5022),
    (600, 2511), (601, 6384), (602, 3873), (603, 2724), (605, 10044), (606, 7533),
    (607, 5022), (608, 2511), (609, 6384), (610, 3873), (611, 2724), (613, 10044),
    (614, 7533), (615, 5022), (616, 2511), (617, 6384), (618, 3873), (619, 2724),
    (621, 9324), (622, 6741), (623, 4158), (624, 2079), (625, 6048), (626, 3465),
    (627, 2772), (629, 9324), (630, 6741), (631, 4158), (632, 2079), (633, 6048),
    (634, 3465), (635, 2772), (638, 4800), (639, 4800), (640, 4800), (641, 4800),
    (643, 3831), (644, 3831), (645, 3831), (646, 3831)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node36_checked : check (⟨[(224, -1)], -26⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: rows) node36 = true :=
  by decide +kernel

private def node8 : Refutation 314 :=
  .split 224 25 node9 node36

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node8_checked : check (⟨[(285, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: rows) node8 = true :=
  Bool.and_eq_true_iff.mpr ⟨node9_checked, node36_checked⟩

private def node37 : Refutation 314 :=
  (.combination [
    (0, 3049374), (1, 23112), (2, 80376), (3, 30300), (4, 57426), (5, 57426),
    (7, 319010), (8, 140551), (9, 6090), (12, 2808), (14, 2808), (16, 4218),
    (17, 462), (18, 5184), (19, 906), (24, 6090), (31, 6090), (38, 14988),
    (40, 8898), (46, 1860), (47, 1410), (51, 4218), (53, 948), (58, 4218),
    (60, 948), (65, 4680), (67, 1410), (75, 6090), (80, 8898), (82, 2808),
    (86, 9360), (87, 8898), (89, 2808), (93, 9360), (96, 6090), (100, 9360),
    (101, 3624), (102, 2466), (105, 1410), (107, 4680), (113, 1410), (115, 4680),
    (119, 10308), (121, 4218), (126, 330596), (127, 133243), (131, 3342), (133, 3342),
    (137, 1560), (140, 3342), (141, 3342), (143, 6684), (144, 6684), (152, 6684),
    (159, 6684), (163, 3342), (166, 3342), (170, 3120), (172, 3342), (173, 3342),
    (176, 6684), (177, 6684), (183, 6684), (188, 6684), (191, 3342), (194, 3342),
    (199, 4902), (200, 4902), (202, 6684), (203, 6684), (205, 3120), (207, 1560),
    (208, 1560), (211, 9804), (213, 3120), (215, 1560), (216, 1560), (218, 9804),
    (221, 3120), (222, 4902), (225, 4902), (231, 4902), (232, 4902), (234, 6684),
    (235, 6684), (237, 3120), (239, 1560), (240, 1560), (243, 6684), (244, 3120),
    (246, 1560), (247, 1560), (249, 6684), (251, 3120), (252, 1782), (255, 1782),
    (258, 3120), (259, 3120), (260, 1399761), (262, 3225597), (263, 337280), (264, 337280),
    (265, 139927), (266, 3225597), (267, 337280), (268, 337280), (269, 139927), (270, 123217),
    (271, 237120), (272, 49920), (273, 37440), (275, 45973), (277, 41149), (279, 3228525),
    (280, 333050), (281, 340622), (282, 126337), (283, 836763), (284, 91798), (285, 91798),
    (286, 34343), (287, 60918), (289, 64770), (291, 3219579), (292, 370076), (293, 345302),
    (294, 124777), (296, 2493276), (297, 251146), (298, 260506), (299, 108560), (300, 3250263),
    (301, 323240), (302, 332600), (303, 144607), (304, 127897), (310, 23112), (314, 3852),
    (315, 57426), (317, 37440), (319, 15811), (320, 57426), (322, 37440), (324, 15811),
    (332, 1304430), (334, 217405), (340, 1248270), (344, 208045), (346, 3216), (371, 52051),
    (374, 6678), (381, 54877), (385, 50347), (386, 36047), (390, 91218), (394, 1608),
    (412, 6540), (419, 17022), (421, 17022), (428, 17796), (429, 12480), (430, 17796),
    (431, 12480), (432, 11256), (433, 5340), (434, 11256), (435, 5340), (436, 9984),
    (437, 9984), (439, 10848), (444, 9984), (445, 9984), (446, 24), (458, 18444),
    (491, 7992), (492, 7992), (493, 10812), (494, 10812), (495, 9804), (497, 9360),
    (498, 2820), (500, 9804), (501, 9360), (502, 2820), (503, 17796), (504, 17796),
    (505, 20616), (506, 20616), (509, 3264), (510, 144), (511, 6540), (512, 6540),
    (517, 6684), (518, 444), (523, 11112), (524, 11112), (525, 13932), (526, 4572),
    (527, 6684), (529, 2820), (531, 6684), (532, 2820), (534, 17796), (535, 17796),
    (536, 20616), (537, 11256), (566, 3120), (567, 3120), (568, 3120), (574, 452132),
    (575, 254779), (576, 57426), (578, 254779), (579, 57426), (580, 57426), (581, 452132),
    (582, 254779), (583, 57426), (585, 254779), (586, 57426), (587, 57426), (588, 149760),
    (589, 112320), (590, 74880), (591, 37440), (592, 99840), (593, 62400), (594, 49920),
    (596, 493802), (597, 297961), (598, 102120), (599, 87948), (600, 287089), (601, 91248),
    (602, 80376), (604, 138022), (605, 80567), (606, 23112), (608, 80567), (609, 23112),
    (610, 23112), (612, 632546), (613, 412021), (614, 191496), (615, 95748), (616, 387247),
    (617, 166722), (618, 141948), (619, 21426), (620, 353224), (621, 201278), (622, 49332),
    (623, 5946), (624, 210638), (625, 58692), (626, 68052), (627, 34026), (628, 425318),
    (629, 237325), (630, 49332), (631, 5946), (632, 246685), (633, 58692), (634, 68052),
    (635, 34026), (637, 48024), (638, 240757), (639, 33984), (640, 222037), (642, 118519),
    (643, 113695), (644, 160464), (645, 164316)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node37_checked : check (⟨[(285, -1)], -1⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: rows) node37 = true :=
  by decide +kernel

private def node7 : Refutation 314 :=
  .split 285 0 node8 node37

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node7_checked : check (⟨[(275, 1)], 0⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: rows) node7 = true :=
  Bool.and_eq_true_iff.mpr ⟨node8_checked, node37_checked⟩

private def node38 : Refutation 314 :=
  (.combination [
    (0, 27581502), (1, 528060), (2, 732984), (3, 563226), (4, 563226), (6, 2582224),
    (7, 1177937), (8, 54500), (11, 8726), (13, 8726), (15, 57600), (17, 164126),
    (19, 109626), (23, 100900), (26, 46400), (30, 100900), (33, 46400), (37, 54500),
    (44, 52026), (46, 2474), (50, 11200), (52, 43300), (57, 11200), (59, 43300),
    (64, 34574), (66, 2474), (73, 5574), (74, 66986), (78, 115200), (79, 75712),
    (80, 13504), (84, 6912), (85, 122112), (86, 75712), (87, 13504), (91, 6912),
    (92, 122112), (94, 22230), (95, 66986), (99, 22230), (100, 106526), (102, 52026),
    (104, 43300), (106, 11200), (112, 43300), (114, 11200), (118, 27890), (119, 26610),
    (125, 2711152), (126, 1082213), (130, 39318), (132, 39318), (136, 19200), (138, 39318),
    (141, 39318), (145, 38400), (150, 78636), (159, 78636), (163, 39318), (164, 39318),
    (166, 78636), (167, 78636), (170, 39318), (173, 39318), (181, 78636), (188, 78636),
    (191, 39318), (192, 39318), (194, 78636), (195, 78636), (197, 58518), (200, 58518),
    (206, 19200), (207, 19200), (209, 117036), (212, 38400), (214, 19200), (215, 19200),
    (218, 117036), (220, 38400), (222, 58518), (223, 58518), (225, 78636), (226, 78636),
    (228, 38400), (229, 20118), (232, 20118), (235, 38400), (236, 38400), (238, 19200),
    (239, 19200), (241, 78636), (243, 38400), (245, 19200), (246, 19200), (249, 78636),
    (250, 38400), (252, 58518), (253, 58518), (255, 78636), (256, 78636), (258, 38400),
    (259, 11477931), (260, 964259), (261, 27098823), (262, 2884924), (263, 2789788), (264, 1160849),
    (265, 14479335), (266, 1683068), (267, 1587932), (268, 559921), (270, 26455863), (271, 2738302),
    (272, 2829106), (273, 1002659), (274, 136273), (276, 295897), (278, 25414779), (279, 2738302),
    (280, 2593198), (281, 1078943), (282, 26422581), (283, 3137920), (284, 2886706), (285, 983459),
    (286, 675094), (288, 665350), (290, 3694509), (291, 351858), (292, 381090), (293, 161313),
    (294, 1021859), (295, 11287257), (296, 1191020), (297, 1211084), (298, 457897), (299, 27258849),
    (300, 2712124), (301, 2732188), (302, 1218449), (306, 58464), (308, 9744), (314, 182682),
    (316, 80256), (318, 43823), (319, 182682), (321, 80256), (323, 43823), (324, 11189082),
    (328, 1864847), (334, 10497882), (338, 1749647), (353, 106416), (372, 543355), (379, 55884),
    (381, 497215), (386, 760552), (390, 600928), (397, 53208), (413, 17452), (415, 190806),
    (417, 197718), (418, 9744), (427, 116708), (429, 116708), (431, 109000), (432, 151212),
    (433, 109000), (434, 151212), (442, 86448), (448, 20064), (455, 182700), (462, 14616),
    (490, 126452), (491, 126452), (492, 224200), (493, 231112), (495, 109626), (496, 115200),
    (497, 114404), (498, 109626), (500, 115200), (501, 114404), (502, 16826), (503, 16826),
    (504, 114574), (505, 121486), (506, 17452), (507, 17452), (512, 92174), (513, 61184),
    (514, 16656), (515, 16656), (520, 61980), (522, 126452), (523, 126452), (524, 231112),
    (525, 109000), (527, 78636), (528, 114404), (529, 78636), (531, 114404), (533, 47816),
    (534, 47816), (535, 152476), (536, 30364), (553, 38400), (554, 38400), (555, 38400),
    (573, 4011376), (574, 2382437), (575, 753498), (576, 285408), (577, 2287301), (578, 658362),
    (579, 563226), (580, 2809520), (581, 1781509), (582, 753498), (583, 285408), (584, 1686373),
    (585, 658362), (586, 563226), (587, 4204270), (588, 2560523), (589, 916776), (590, 823788),
    (591, 2468627), (592, 824880), (593, 732984), (595, 3899134), (596, 2384879), (597, 870624),
    (598, 435312), (599, 2239775), (600, 725520), (601, 580416), (603, 5646070), (604, 3742823),
    (605, 1839576), (606, 919788), (607, 3491609), (608, 1588362), (609, 1337148), (610, 166146),
    (611, 410322), (612, 205161), (615, 219777), (616, 14616), (617, 29232), (619, 2016698),
    (620, 1263511), (621, 510324), (622, 215034), (623, 1283575), (624, 530388), (625, 550452),
    (626, 275226), (627, 3537802), (628, 2024063), (629, 510324), (630, 215034), (631, 2044127),
    (632, 530388), (633, 550452), (634, 275226), (636, 2110343), (637, 345390), (638, 1879943),
    (639, 150360), (641, 1132411), (642, 1292035), (643, 1047184), (644, 1037440)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node38_checked : check (⟨[(275, -1)], -1⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: rows) node38 = true :=
  by decide +kernel

private def node6 : Refutation 314 :=
  .split 275 0 node7 node38

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node6_checked : check (⟨[(265, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: rows) node6 = true :=
  Bool.and_eq_true_iff.mpr ⟨node7_checked, node38_checked⟩

private def node39 : Refutation 314 :=
  (.combination [
    (0, 12), (5, 2), (6, 1), (124, 2), (125, 1), (258, 9),
    (260, 21), (261, 2), (262, 2), (263, 1), (264, 21), (265, 2),
    (266, 2), (267, 1), (268, 1), (274, 1), (277, 21), (278, 2),
    (279, 2), (280, 1), (286, 1), (289, 21), (290, 2), (291, 2),
    (292, 1), (294, 21), (295, 2), (296, 2), (297, 1), (298, 21),
    (299, 2), (300, 2), (301, 1), (302, 1), (331, 6), (332, 1),
    (341, 6), (342, 1), (379, 1), (388, 1), (572, 2), (573, 1),
    (576, 1), (579, 2), (580, 1), (583, 1), (594, 2), (595, 1),
    (598, 1), (610, 2), (611, 1), (614, 1), (618, 2), (619, 1),
    (622, 1), (626, 2), (627, 1), (630, 1), (636, 1), (638, 1)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node39_checked : check (⟨[(265, -1)], -1⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: rows) node39 = true :=
  by decide +kernel

private def node5 : Refutation 314 :=
  .split 265 0 node6 node39

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node5_checked : check (⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: rows) node5 = true :=
  Bool.and_eq_true_iff.mpr ⟨node6_checked, node39_checked⟩

private def node40 : Refutation 314 :=
  (.combination [
    (0, 12), (4, 2), (5, 1), (123, 2), (124, 1), (257, 9),
    (258, 1), (259, 21), (260, 2), (261, 2), (262, 1), (263, 21),
    (264, 2), (265, 2), (266, 1), (268, 21), (269, 2), (270, 2),
    (271, 1), (275, 1), (276, 21), (277, 2), (278, 2), (279, 1),
    (280, 21), (281, 2), (282, 2), (283, 1), (287, 1), (292, 1),
    (297, 21), (298, 2), (299, 2), (300, 1), (325, 6), (326, 1),
    (333, 6), (336, 1), (370, 1), (384, 1), (571, 2), (572, 1),
    (575, 1), (578, 2), (579, 1), (582, 1), (585, 2), (586, 1),
    (589, 1), (593, 2), (594, 1), (597, 1), (601, 2), (602, 1),
    (605, 1), (625, 2), (626, 1), (629, 1), (634, 1), (636, 1)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node40_checked : check (⟨[(255, -1)], -1⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: rows) node40 = true :=
  by decide +kernel

private def node4 : Refutation 314 :=
  .split 255 0 node5 node40

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node4_checked : check (⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: rows) node4 = true :=
  Bool.and_eq_true_iff.mpr ⟨node5_checked, node40_checked⟩

private def node41 : Refutation 314 :=
  (.combination [
    (0, 12), (3, 2), (4, 1), (122, 2), (123, 1), (256, 9),
    (257, 1), (258, 21), (259, 2), (260, 2), (261, 1), (262, 21),
    (263, 2), (264, 2), (265, 1), (266, 1), (274, 1), (275, 21),
    (276, 2), (277, 2), (278, 1), (279, 21), (280, 2), (281, 2),
    (282, 1), (284, 1), (292, 21), (293, 2), (294, 2), (295, 1),
    (296, 21), (297, 2), (298, 2), (299, 1), (323, 6), (325, 1),
    (327, 6), (330, 1), (378, 1), (381, 1), (570, 2), (571, 1),
    (574, 1), (577, 2), (578, 1), (581, 1), (592, 2), (593, 1),
    (596, 1), (600, 2), (601, 1), (604, 1), (616, 2), (617, 1),
    (620, 1), (624, 2), (625, 1), (628, 1), (633, 1), (634, 1)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node41_checked : check (⟨[(245, -1)], -1⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: rows) node41 = true :=
  by decide +kernel

private def node3 : Refutation 314 :=
  .split 245 0 node4 node41

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node3_checked : check (⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: rows) node3 = true :=
  Bool.and_eq_true_iff.mpr ⟨node4_checked, node41_checked⟩

private def node42 : Refutation 314 :=
  (.combination [
    (0, 12), (2, 2), (3, 1), (121, 2), (122, 1), (255, 9),
    (256, 1), (257, 21), (258, 2), (259, 2), (260, 1), (261, 21),
    (262, 2), (263, 2), (264, 1), (265, 1), (273, 1), (274, 21),
    (275, 2), (276, 2), (277, 1), (278, 21), (279, 2), (280, 2),
    (281, 1), (283, 1), (291, 21), (292, 2), (293, 2), (294, 1),
    (295, 21), (296, 2), (297, 2), (298, 1), (321, 6), (324, 1),
    (325, 6), (329, 1), (377, 1), (380, 1), (569, 2), (570, 1),
    (573, 1), (576, 2), (577, 1), (580, 1), (591, 2), (592, 1),
    (595, 1), (599, 2), (600, 1), (603, 1), (615, 2), (616, 1),
    (619, 1), (623, 2), (624, 1), (627, 1), (632, 1), (633, 1)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node42_checked : check (⟨[(235, -1)], -1⟩ :: ⟨[(224, 1)], 26⟩ :: rows) node42 = true :=
  by decide +kernel

private def node2 : Refutation 314 :=
  .split 235 0 node3 node42

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node2_checked : check (⟨[(224, 1)], 26⟩ :: rows) node2 = true :=
  Bool.and_eq_true_iff.mpr ⟨node3_checked, node42_checked⟩

private def node43 : Refutation 314 :=
  (.combination [
    (0, 276), (1, 180), (2, 63), (3, 9), (12, 9), (20, 9),
    (27, 9), (32, 9), (41, 9), (45, 9), (52, 9), (61, 9),
    (69, 9), (74, 9), (81, 9), (90, 9), (95, 9), (101, 9),
    (109, 9), (113, 9), (120, 180), (124, 22), (125, 17), (127, 17),
    (129, 17), (131, 17), (134, 39), (135, 17), (137, 78), (138, 78),
    (139, 78), (140, 78), (144, 22), (152, 22), (158, 39), (159, 17),
    (161, 78), (162, 78), (163, 78), (164, 78), (168, 22), (173, 39),
    (174, 17), (179, 39), (180, 17), (188, 22), (195, 22), (200, 39),
    (202, 17), (208, 39), (210, 17), (219, 22), (225, 39), (226, 17),
    (228, 78), (229, 78), (230, 78), (231, 78), (235, 22), (242, 22),
    (247, 39), (248, 17), (250, 78), (251, 78), (252, 78), (253, 78),
    (254, 498), (255, 39), (256, 1890), (257, 180), (258, 180), (259, 90),
    (260, 1890), (261, 180), (262, 180), (263, 90), (264, 39), (265, 1890),
    (266, 180), (267, 180), (268, 90), (269, 63), (271, 63), (273, 1890),
    (274, 180), (275, 180), (276, 90), (277, 1890), (278, 180), (279, 180),
    (280, 90), (281, 63), (283, 63), (285, 1890), (286, 180), (287, 180),
    (288, 90), (289, 39), (290, 1890), (291, 180), (292, 180), (293, 90),
    (294, 1890), (295, 180), (296, 180), (297, 90), (298, 39), (422, 18),
    (424, 18), (426, 18), (428, 18), (462, 12), (464, 12), (466, 12),
    (468, 12), (473, 12), (474, 12), (475, 12), (476, 12), (481, 78),
    (482, 78), (483, 78), (484, 78), (485, 18), (486, 18), (487, 18),
    (488, 18), (497, 18), (498, 18), (499, 18), (500, 18), (517, 18),
    (518, 18), (519, 18), (520, 18), (528, 18), (529, 18), (530, 18),
    (531, 18), (568, 180), (569, 90), (572, 90), (575, 180), (576, 90),
    (579, 90), (582, 180), (583, 90), (586, 90), (590, 180), (591, 90),
    (594, 90), (598, 180), (599, 90), (602, 90), (606, 180), (607, 90),
    (610, 90), (614, 180), (615, 90), (618, 90), (622, 180), (623, 90),
    (626, 90), (631, 168), (632, 168), (633, 168), (634, 168), (636, 234),
    (637, 234), (638, 234), (639, 234)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node43_checked : check (⟨[(224, -1)], -27⟩ :: rows) node43 = true :=
  by decide +kernel

private def certificate : Refutation 314 :=
  .split 224 26 node2 node43

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem checked : check (rows) certificate = true :=
  Bool.and_eq_true_iff.mpr ⟨node2_checked, node43_checked⟩

private theorem no_profile (x : Fin 314 → ℤ) (h : ∀ r ∈ rows, lhs x r ≤ r.rhs) : False :=
  false_of_checked x rows certificate checked h

open D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
open Q9DisconnectedRowCatalogue

def layout : Bool → Finset Q9MonochromaticProfiles.Mask
  | false => {5, 6, 9, 10}
  | true => {0, 3, 12, 15}

private def exposures : List (Bool × Q9MonochromaticProfiles.Mask) := [(false, 9), (false, 10), (false, 5), (false, 6), (true, 0), (true, 3), (true, 12), (true, 15)]

private def columns : Vector Q9ProfileRows.Variable 314 :=
  ⟨profileColumns layout exposures, by decide +kernel⟩

private def specs : List Spec := [
  .chosenSum false true,
  .oppositeSum false true,
  .freeSum false true,
  .freeSum false false,
  .edgeSum false 0 true,
  .edgeSum false 0 false,
  .edgeSum false 1 true,
  .edgeSum false 1 false,
  .edgeSum false 2 true,
  .edgeSum false 2 false,
  .edgeSum false 3 true,
  .chosenDegree false 0 true,
  .oppositeDegree false 0 true,
  .oppositeDegree false 0 false,
  .edgeSource false 0 0,
  .edgeSource false 0 2,
  .edgeSource false 0 3,
  .chosenDegree false 1 true,
  .chosenDegree false 1 false,
  .oppositeDegree false 1 true,
  .oppositeDegree false 1 false,
  .edgeTarget false 1 0,
  .edgeTarget false 1 1,
  .edgeSource false 1 2,
  .chosenDegree false 2 true,
  .chosenDegree false 2 false,
  .oppositeDegree false 2 true,
  .oppositeDegree false 2 false,
  .edgeTarget false 2 0,
  .edgeTarget false 2 1,
  .edgeSource false 2 2,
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
  .edgeTarget false 4 2,
  .edgeTarget false 4 3,
  .chosenDegree false 5 false,
  .oppositeDegree false 5 true,
  .oppositeDegree false 5 false,
  .edgeTarget false 5 0,
  .edgeTarget false 5 1,
  .edgeTarget false 5 2,
  .edgeTarget false 5 3,
  .chosenDegree false 6 false,
  .oppositeDegree false 6 true,
  .oppositeDegree false 6 false,
  .edgeTarget false 6 0,
  .edgeTarget false 6 1,
  .edgeTarget false 6 2,
  .edgeTarget false 6 3,
  .chosenDegree false 7 true,
  .chosenDegree false 7 false,
  .oppositeDegree false 7 true,
  .oppositeDegree false 7 false,
  .edgeSource false 7 0,
  .edgeSource false 7 1,
  .edgeTarget false 7 2,
  .edgeTarget false 7 3,
  .chosenDegree false 8 true,
  .chosenDegree false 8 false,
  .oppositeDegree false 8 true,
  .oppositeDegree false 8 false,
  .edgeSource false 8 0,
  .edgeTarget false 8 2,
  .edgeTarget false 8 3,
  .chosenDegree false 9 false,
  .oppositeDegree false 9 true,
  .oppositeDegree false 9 false,
  .edgeTarget false 9 0,
  .edgeTarget false 9 1,
  .edgeTarget false 9 2,
  .edgeTarget false 9 3,
  .chosenDegree false 10 false,
  .oppositeDegree false 10 true,
  .oppositeDegree false 10 false,
  .edgeTarget false 10 0,
  .edgeTarget false 10 1,
  .edgeTarget false 10 2,
  .edgeTarget false 10 3,
  .chosenDegree false 11 true,
  .chosenDegree false 11 false,
  .oppositeDegree false 11 true,
  .oppositeDegree false 11 false,
  .edgeSource false 11 1,
  .edgeTarget false 11 2,
  .edgeTarget false 11 3,
  .chosenDegree false 12 true,
  .oppositeDegree false 12 true,
  .oppositeDegree false 12 false,
  .edgeSource false 12 3,
  .chosenDegree false 13 true,
  .chosenDegree false 13 false,
  .oppositeDegree false 13 true,
  .oppositeDegree false 13 false,
  .edgeTarget false 13 0,
  .edgeTarget false 13 1,
  .edgeSource false 13 2,
  .edgeSource false 13 3,
  .chosenDegree false 14 true,
  .chosenDegree false 14 false,
  .oppositeDegree false 14 true,
  .oppositeDegree false 14 false,
  .edgeTarget false 14 0,
  .edgeTarget false 14 1,
  .chosenDegree false 15 true,
  .oppositeDegree false 15 true,
  .oppositeDegree false 15 false,
  .edgeSource false 15 0,
  .edgeSource false 15 1,
  .edgeSource false 15 2,
  .edgeSource false 15 3,
  .chosenSum true true,
  .oppositeSum true true,
  .oppositeSum true false,
  .freeSum true true,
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
  .edgeTarget true 0 0,
  .edgeTarget true 0 1,
  .edgeTarget true 0 2,
  .edgeTarget true 0 3,
  .chosenDegree true 1 true,
  .chosenDegree true 1 false,
  .oppositeDegree true 1 true,
  .oppositeDegree true 1 false,
  .edgeSource true 1 0,
  .edgeSource true 1 1,
  .edgeTarget true 1 2,
  .edgeTarget true 1 3,
  .chosenDegree true 2 true,
  .chosenDegree true 2 false,
  .oppositeDegree true 2 true,
  .oppositeDegree true 2 false,
  .edgeSource true 2 0,
  .edgeSource true 2 1,
  .edgeTarget true 2 2,
  .edgeTarget true 2 3,
  .chosenDegree true 3 true,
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
  .edgeSource true 4 0,
  .edgeTarget true 4 0,
  .edgeTarget true 4 1,
  .edgeSource true 4 3,
  .chosenDegree true 5 true,
  .oppositeDegree true 5 true,
  .oppositeDegree true 5 false,
  .edgeSource true 5 0,
  .edgeSource true 5 1,
  .edgeSource true 5 3,
  .chosenDegree true 6 true,
  .oppositeDegree true 6 true,
  .oppositeDegree true 6 false,
  .edgeSource true 6 0,
  .edgeSource true 6 1,
  .edgeSource true 6 3,
  .chosenDegree true 7 true,
  .chosenDegree true 7 false,
  .oppositeDegree true 7 true,
  .oppositeDegree true 7 false,
  .edgeTarget true 7 0,
  .edgeTarget true 7 1,
  .edgeSource true 7 3,
  .chosenDegree true 8 true,
  .chosenDegree true 8 false,
  .oppositeDegree true 8 true,
  .oppositeDegree true 8 false,
  .edgeTarget true 8 0,
  .edgeTarget true 8 1,
  .edgeSource true 8 2,
  .edgeSource true 8 3,
  .chosenDegree true 9 true,
  .chosenDegree true 9 false,
  .oppositeDegree true 9 true,
  .oppositeDegree true 9 false,
  .edgeSource true 9 0,
  .edgeSource true 9 1,
  .edgeSource true 9 2,
  .edgeSource true 9 3,
  .chosenDegree true 10 true,
  .chosenDegree true 10 false,
  .oppositeDegree true 10 true,
  .oppositeDegree true 10 false,
  .edgeSource true 10 0,
  .edgeSource true 10 1,
  .edgeSource true 10 2,
  .edgeSource true 10 3,
  .chosenDegree true 11 true,
  .chosenDegree true 11 false,
  .oppositeDegree true 11 true,
  .oppositeDegree true 11 false,
  .edgeTarget true 11 0,
  .edgeTarget true 11 1,
  .edgeSource true 11 2,
  .edgeSource true 11 3,
  .chosenDegree true 12 true,
  .chosenDegree true 12 false,
  .oppositeDegree true 12 true,
  .oppositeDegree true 12 false,
  .edgeTarget true 12 0,
  .edgeTarget true 12 1,
  .edgeTarget true 12 2,
  .edgeTarget true 12 3,
  .chosenDegree true 13 true,
  .chosenDegree true 13 false,
  .oppositeDegree true 13 true,
  .oppositeDegree true 13 false,
  .edgeSource true 13 0,
  .edgeSource true 13 1,
  .edgeTarget true 13 3,
  .chosenDegree true 14 true,
  .chosenDegree true 14 false,
  .oppositeDegree true 14 true,
  .oppositeDegree true 14 false,
  .edgeSource true 14 0,
  .edgeSource true 14 1,
  .edgeTarget true 14 3,
  .chosenDegree true 15 true,
  .chosenDegree true 15 false,
  .oppositeDegree true 15 true,
  .oppositeDegree true 15 false,
  .edgeTarget true 15 0,
  .edgeTarget true 15 1,
  .edgeTarget true 15 2,
  .edgeTarget true 15 3,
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
  .exposedJoint false 5,
  .totalCap 6,
  .exposedJoint false 6,
  .mixedOneHot 7 false,
  .mixedChosen false 7 false,
  .mixedChosen true 7 false,
  .mixedOpposite 7,
  .mixedOneHot 8 false,
  .mixedChosen false 8 false,
  .mixedChosen true 8 false,
  .mixedOpposite 8,
  .totalCap 9,
  .exposedJoint false 9,
  .totalCap 10,
  .exposedJoint false 10,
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
  .exposureLink false 9 0,
  .exposureLink false 9 3,
  .exposureLink false 9 1,
  .exposureLink false 9 2,
  .exposureCap false 9,
  .exposureLink false 10 1,
  .exposureLink false 10 3,
  .exposureLink false 10 0,
  .exposureLink false 10 2,
  .exposureCap false 10,
  .exposureLink false 5 2,
  .exposureLink false 5 0,
  .exposureLink false 5 3,
  .exposureLink false 5 1,
  .exposureCap false 5,
  .exposureLink false 6 2,
  .exposureLink false 6 1,
  .exposureLink false 6 3,
  .exposureLink false 6 0,
  .exposureCap false 6,
  .exposureLink true 0 3,
  .exposureLink true 0 0,
  .exposureLink true 0 1,
  .exposureLink true 0 2,
  .exposureCap true 0,
  .exposureLink true 3 1,
  .exposureLink true 3 0,
  .exposureLink true 3 3,
  .exposureLink true 3 2,
  .exposureCap true 3,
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
  .midpointBank 5 0 1 2 0,
  .midpointBank 5 0 4 0 2,
  .midpointBank 5 3 1 2 1,
  .midpointBank 5 3 7 1 2,
  .midpointBank 5 12 4 0 3,
  .midpointBank 5 12 13 3 0,
  .midpointBank 5 15 7 1 3,
  .midpointBank 6 0 2 2 1,
  .midpointBank 6 0 4 1 2,
  .midpointBank 6 3 7 0 2,
  .midpointBank 6 12 4 1 3,
  .midpointBank 6 12 14 3 1,
  .midpointBank 6 15 14 3 0,
  .midpointBank 9 0 8 0 3,
  .midpointBank 9 0 1 3 0,
  .midpointBank 9 3 1 3 1,
  .midpointBank 9 3 11 1 3,
  .midpointBank 9 12 8 0 2,
  .midpointBank 9 15 11 1 2,
  .midpointBank 9 15 13 2 1,
  .midpointBank 10 0 8 1 3,
  .midpointBank 10 3 2 3 0,
  .midpointBank 10 3 11 0 3,
  .midpointBank 10 12 8 1 2,
  .midpointBank 10 12 14 2 1,
  .midpointBank 10 15 14 2 0,
  .midpointJoint 9 0 8 0 3,
  .midpointJoint 9 0 1 3 0,
  .midpointJoint 9 3 11 1 3,
  .midpointJoint 9 12 8 0 2,
  .midpointJoint 9 12 13 2 0,
  .midpointJoint 9 15 11 1 2,
  .midpointJoint 9 15 13 2 1,
  .midpointJoint 10 0 2 3 1,
  .midpointJoint 10 3 2 3 0,
  .midpointJoint 10 3 11 0 3,
  .midpointJoint 10 12 8 1 2,
  .midpointJoint 10 15 11 0 2,
  .midpointJoint 5 0 1 2 0,
  .midpointJoint 5 0 4 0 2,
  .midpointJoint 5 12 4 0 3,
  .midpointJoint 5 12 13 3 0,
  .midpointJoint 5 15 13 3 1,
  .midpointJoint 5 15 7 1 3,
  .midpointJoint 6 0 2 2 1,
  .midpointJoint 6 0 4 1 2,
  .midpointJoint 6 3 2 2 0,
  .midpointJoint 6 12 14 3 1,
  .midpointJoint 6 15 7 0 3,
  .crossOpposite false 5 0,
  .crossOpposite false 5 1,
  .crossOpposite false 5 2,
  .crossOpposite false 5 3,
  .crossOpposite false 6 0,
  .crossOpposite false 6 1,
  .crossOpposite false 6 2,
  .crossOpposite false 6 3,
  .crossOpposite false 9 0,
  .crossOpposite false 9 1,
  .crossOpposite false 9 2,
  .crossOpposite false 9 3,
  .crossOpposite false 10 0,
  .crossOpposite false 10 1,
  .crossOpposite false 10 2,
  .crossOpposite false 10 3,
  .receiver false 1,
  .receiver false 2,
  .mixedFree false 4,
  .receiver false 4,
  .mixedFree false 7,
  .receiver false 7,
  .mixedFree false 8,
  .receiver false 8,
  .mixedFiveOpposite false 8,
  .mixedFree false 11,
  .receiver false 11,
  .mixedFiveOpposite false 11,
  .mixedFree false 13,
  .receiver false 13,
  .mixedFiveOpposite false 13,
  .mixedFree false 14,
  .receiver false 14,
  .mixedFiveOpposite false 14,
  .exposedFree false 9 0,
  .exposedForeign false 9 0,
  .exposedFree false 10 0,
  .exposedForeign false 10 0,
  .exposedFree false 5 0,
  .exposedForeign false 5 0,
  .exposedFree false 6 0,
  .exposedForeign false 6 0,
  .crossOpposite true 0 0,
  .crossOpposite true 0 1,
  .crossOpposite true 0 2,
  .crossOpposite true 0 3,
  .crossOpposite true 3 0,
  .crossOpposite true 3 1,
  .crossOpposite true 3 2,
  .crossOpposite true 3 3,
  .crossOpposite true 12 0,
  .crossOpposite true 12 1,
  .crossOpposite true 12 2,
  .crossOpposite true 12 3,
  .crossOpposite true 15 0,
  .crossOpposite true 15 2,
  .crossOpposite true 15 3,
  .mixedFree true 1,
  .receiver true 1,
  .mixedFiveOpposite true 1,
  .receiver true 2,
  .mixedFree true 4,
  .receiver true 4,
  .mixedFiveOpposite true 4,
  .receiver true 7,
  .mixedFree true 8,
  .receiver true 8,
  .mixedFiveOpposite true 8,
  .mixedFree true 11,
  .receiver true 11,
  .receiver true 13,
  .mixedFiveOpposite true 13,
  .receiver true 14,
  .exposedFree true 0 0,
  .exposedForeign true 0 0,
  .exposedFree true 3 0,
  .exposedForeign true 3 0,
  .exposedFree true 12 0,
  .exposedForeign true 12 0,
  .exposedFree true 15 0,
  .exposedForeign true 15 0,
  .nonneg (.opposite false 0),
  .nonneg (.opposite false 3),
  .nonneg (.opposite false 12),
  .nonneg (.opposite false 15),
  .nonneg (.opposite true 5),
  .nonneg (.opposite true 6),
  .nonneg (.opposite true 9),
  .nonneg (.opposite true 10),
  .nonneg (.free false 0),
  .nonneg (.free false 3),
  .nonneg (.free false 12),
  .nonneg (.free false 15),
  .nonneg (.free true 5),
  .nonneg (.free true 6),
  .nonneg (.free true 9),
  .nonneg (.free true 10),
  .nonneg (.edge false 0 0),
  .nonneg (.edge false 0 1),
  .nonneg (.edge false 0 2),
  .nonneg (.edge false 0 3),
  .nonneg (.edge false 1 0),
  .nonneg (.edge false 1 1),
  .nonneg (.edge false 1 2),
  .nonneg (.edge false 1 3),
  .nonneg (.edge false 2 0),
  .nonneg (.edge false 2 1),
  .nonneg (.edge false 2 2),
  .nonneg (.edge false 2 3),
  .nonneg (.edge false 3 0),
  .nonneg (.edge false 3 1),
  .nonneg (.edge false 3 2),
  .nonneg (.edge false 3 3),
  .nonneg (.edge false 4 0),
  .nonneg (.edge false 4 1),
  .nonneg (.edge false 4 2),
  .nonneg (.edge false 4 3),
  .nonneg (.edge false 7 0),
  .nonneg (.edge false 7 1),
  .nonneg (.edge false 7 2),
  .nonneg (.edge false 7 3),
  .nonneg (.edge false 8 0),
  .nonneg (.edge false 8 1),
  .nonneg (.edge false 8 2),
  .nonneg (.edge false 8 3),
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
  .nonneg (.edge false 14 0),
  .nonneg (.edge false 14 1),
  .nonneg (.edge false 14 2),
  .nonneg (.edge false 14 3),
  .nonneg (.edge false 15 0),
  .nonneg (.edge false 15 1),
  .nonneg (.edge false 15 2),
  .nonneg (.edge false 15 3),
  .nonneg (.edge true 1 0),
  .nonneg (.edge true 1 1),
  .nonneg (.edge true 2 0),
  .nonneg (.edge true 2 1),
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
  .nonneg (.edge true 7 2),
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
  .nonneg (.edge true 13 0),
  .nonneg (.edge true 13 1),
  .nonneg (.edge true 14 0),
  .nonneg (.edge true 14 1),
  .nonneg (.mix 1 1 1),
  .nonneg (.mix 1 1 2),
  .nonneg (.mix 1 1 3),
  .nonneg (.mix 1 1 4),
  .nonneg (.mix 1 2 1),
  .nonneg (.mix 1 2 2),
  .nonneg (.mix 1 3 1),
  .nonneg (.mix 2 1 1),
  .nonneg (.mix 2 1 2),
  .nonneg (.mix 2 1 3),
  .nonneg (.mix 2 1 4),
  .nonneg (.mix 2 2 1),
  .nonneg (.mix 2 2 2),
  .nonneg (.mix 2 3 1),
  .nonneg (.mix 4 1 1),
  .nonneg (.mix 4 1 2),
  .nonneg (.mix 4 1 3),
  .nonneg (.mix 4 1 4),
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
  .nonneg (.mix 7 5 1),
  .nonneg (.mix 8 1 1),
  .nonneg (.mix 8 1 2),
  .nonneg (.mix 8 1 3),
  .nonneg (.mix 8 1 4),
  .nonneg (.mix 8 2 1),
  .nonneg (.mix 8 2 2),
  .nonneg (.mix 8 3 1),
  .nonneg (.mix 8 4 1),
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
  .chosenZero false 0,
  .chosenZero false 3,
  .chosenZero false 12,
  .chosenZero false 15,
  .chosenUpperMixed true 4,
  .chosenZero true 5,
  .chosenZero true 6,
  .chosenZero true 9,
  .chosenZero true 10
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

end Q9DisconnectedEightReplay66
