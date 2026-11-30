/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9DisconnectedEightReplay43
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact integer refutation for a disconnected eight-pure representative. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9IntegerProfileReplay
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9DisconnectedRowCatalogue

-- Generated from disconnected-exact.jsonl line 43 by generate.py.
-- Pure false masks [0, 1, 2, 4] and pure true masks [11, 13, 14, 15].
-- Row comments name the source and its explicit colour, mask and axis arguments.
-- Lean checks the annotations against the exact sparse rows and layout.

/-! Verified row and integer certificates for a transverse orbit representative. -/

set_option autoImplicit false

namespace Q9DisconnectedEightReplay43
open D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9IntegerProfileReplay

private def rows : List (Row 314) := [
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
  -- 15 matrix[25] upper · Q9ProfileRows.chosen_degree(false, 1) [equality, left ≤ right]
  ⟨[(1, 3), (65, -1), (100, -1), (101, -1), (102, -1), (103, -1)], 0⟩,
  -- 16 matrix[26] lower · Q9ProfileRows.opposite_degree(false, 1) [equality, right ≤ left]
  ⟨[(33, -3), (65, 1), (96, 1), (109, 1), (118, 1), (135, 1)], 0⟩,
  -- 17 matrix[32] upper · Q9ProfileRows.edge_target(false, 1, 1)
  ⟨[(35, -1), (101, 1)], 0⟩,
  -- 18 matrix[36] upper · Q9ProfileRows.edge_target(false, 1, 2)
  ⟨[(37, -1), (102, 1)], 0⟩,
  -- 19 matrix[40] upper · Q9ProfileRows.edge_target(false, 1, 3)
  ⟨[(41, -1), (103, 1)], 0⟩,
  -- 20 matrix[43] upper · Q9ProfileRows.chosen_degree(false, 2) [equality, left ≤ right]
  ⟨[(2, 3), (66, -1), (104, -1), (105, -1), (106, -1), (107, -1)], 0⟩,
  -- 21 matrix[44] lower · Q9ProfileRows.opposite_degree(false, 2) [equality, right ≤ left]
  ⟨[(34, -3), (66, 1), (97, 1), (108, 1), (122, 1), (139, 1)], 0⟩,
  -- 22 matrix[46] upper · Q9ProfileRows.edge_target(false, 2, 0)
  ⟨[(35, -1), (104, 1)], 0⟩,
  -- 23 matrix[54] upper · Q9ProfileRows.edge_target(false, 2, 2)
  ⟨[(38, -1), (106, 1)], 0⟩,
  -- 24 matrix[58] upper · Q9ProfileRows.edge_target(false, 2, 3)
  ⟨[(42, -1), (107, 1)], 0⟩,
  -- 25 matrix[61] lower · Q9ProfileRows.chosen_degree(false, 3) [equality, right ≤ left]
  ⟨[(3, -3), (67, 1), (108, 1), (109, 1), (110, 1), (111, 1)], 0⟩,
  -- 26 matrix[61] upper · Q9ProfileRows.chosen_degree(false, 3) [equality, left ≤ right]
  ⟨[(3, 3), (67, -1), (108, -1), (109, -1), (110, -1), (111, -1)], 0⟩,
  -- 27 matrix[62] lower · Q9ProfileRows.opposite_degree(false, 3) [equality, right ≤ left]
  ⟨[(35, -3), (67, 1), (101, 1), (104, 1), (126, 1), (143, 1)], 0⟩,
  -- 28 matrix[62] upper · Q9ProfileRows.opposite_degree(false, 3) [equality, left ≤ right]
  ⟨[(35, 3), (67, -1), (101, -1), (104, -1), (126, -1), (143, -1)], 0⟩,
  -- 29 matrix[71] upper · Q9ProfileRows.edge_source(false, 3, 2)
  ⟨[(3, -1), (110, 1)], 0⟩,
  -- 30 matrix[72] upper · Q9ProfileRows.edge_target(false, 3, 2)
  ⟨[(39, -1), (110, 1)], 0⟩,
  -- 31 matrix[76] upper · Q9ProfileRows.edge_target(false, 3, 3)
  ⟨[(43, -1), (111, 1)], 0⟩,
  -- 32 matrix[79] upper · Q9ProfileRows.chosen_degree(false, 4) [equality, left ≤ right]
  ⟨[(4, 3), (68, -1), (112, -1), (113, -1), (114, -1), (115, -1)], 0⟩,
  -- 33 matrix[80] lower · Q9ProfileRows.opposite_degree(false, 4) [equality, right ≤ left]
  ⟨[(36, -3), (68, 1), (98, 1), (116, 1), (121, 1), (147, 1)], 0⟩,
  -- 34 matrix[82] upper · Q9ProfileRows.edge_target(false, 4, 0)
  ⟨[(37, -1), (112, 1)], 0⟩,
  -- 35 matrix[86] upper · Q9ProfileRows.edge_target(false, 4, 1)
  ⟨[(38, -1), (113, 1)], 0⟩,
  -- 36 matrix[94] upper · Q9ProfileRows.edge_target(false, 4, 3)
  ⟨[(44, -1), (115, 1)], 0⟩,
  -- 37 matrix[97] lower · Q9ProfileRows.chosen_degree(false, 5) [equality, right ≤ left]
  ⟨[(5, -3), (69, 1), (116, 1), (117, 1), (118, 1), (119, 1)], 0⟩,
  -- 38 matrix[97] upper · Q9ProfileRows.chosen_degree(false, 5) [equality, left ≤ right]
  ⟨[(5, 3), (69, -1), (116, -1), (117, -1), (118, -1), (119, -1)], 0⟩,
  -- 39 matrix[98] lower · Q9ProfileRows.opposite_degree(false, 5) [equality, right ≤ left]
  ⟨[(37, -3), (69, 1), (102, 1), (112, 1), (125, 1), (151, 1)], 0⟩,
  -- 40 matrix[98] upper · Q9ProfileRows.opposite_degree(false, 5) [equality, left ≤ right]
  ⟨[(37, 3), (69, -1), (102, -1), (112, -1), (125, -1), (151, -1)], 0⟩,
  -- 41 matrix[104] upper · Q9ProfileRows.edge_target(false, 5, 1)
  ⟨[(39, -1), (117, 1)], 0⟩,
  -- 42 matrix[112] upper · Q9ProfileRows.edge_target(false, 5, 3)
  ⟨[(45, -1), (119, 1)], 0⟩,
  -- 43 matrix[115] lower · Q9ProfileRows.chosen_degree(false, 6) [equality, right ≤ left]
  ⟨[(6, -3), (70, 1), (120, 1), (121, 1), (122, 1), (123, 1)], 0⟩,
  -- 44 matrix[115] upper · Q9ProfileRows.chosen_degree(false, 6) [equality, left ≤ right]
  ⟨[(6, 3), (70, -1), (120, -1), (121, -1), (122, -1), (123, -1)], 0⟩,
  -- 45 matrix[116] lower · Q9ProfileRows.opposite_degree(false, 6) [equality, right ≤ left]
  ⟨[(38, -3), (70, 1), (106, 1), (113, 1), (124, 1), (155, 1)], 0⟩,
  -- 46 matrix[116] upper · Q9ProfileRows.opposite_degree(false, 6) [equality, left ≤ right]
  ⟨[(38, 3), (70, -1), (106, -1), (113, -1), (124, -1), (155, -1)], 0⟩,
  -- 47 matrix[118] upper · Q9ProfileRows.edge_target(false, 6, 0)
  ⟨[(39, -1), (120, 1)], 0⟩,
  -- 48 matrix[130] upper · Q9ProfileRows.edge_target(false, 6, 3)
  ⟨[(46, -1), (123, 1)], 0⟩,
  -- 49 matrix[133] lower · Q9ProfileRows.chosen_degree(false, 7) [equality, right ≤ left]
  ⟨[(7, -3), (71, 1), (124, 1), (125, 1), (126, 1), (127, 1)], 0⟩,
  -- 50 matrix[133] upper · Q9ProfileRows.chosen_degree(false, 7) [equality, left ≤ right]
  ⟨[(7, 3), (71, -1), (124, -1), (125, -1), (126, -1), (127, -1)], 0⟩,
  -- 51 matrix[134] lower · Q9ProfileRows.opposite_degree(false, 7) [equality, right ≤ left]
  ⟨[(39, -3), (71, 1), (110, 1), (117, 1), (120, 1), (159, 1)], 0⟩,
  -- 52 matrix[134] upper · Q9ProfileRows.opposite_degree(false, 7) [equality, left ≤ right]
  ⟨[(39, 3), (71, -1), (110, -1), (117, -1), (120, -1), (159, -1)], 0⟩,
  -- 53 matrix[135] upper · Q9ProfileRows.edge_source(false, 7, 0)
  ⟨[(7, -1), (124, 1)], 0⟩,
  -- 54 matrix[139] upper · Q9ProfileRows.edge_source(false, 7, 1)
  ⟨[(7, -1), (125, 1)], 0⟩,
  -- 55 matrix[148] upper · Q9ProfileRows.edge_target(false, 7, 3)
  ⟨[(47, -1), (127, 1)], 0⟩,
  -- 56 matrix[151] lower · Q9ProfileRows.chosen_degree(false, 8) [equality, right ≤ left]
  ⟨[(8, -3), (72, 1), (128, 1), (129, 1), (130, 1), (131, 1)], 0⟩,
  -- 57 matrix[151] upper · Q9ProfileRows.chosen_degree(false, 8) [equality, left ≤ right]
  ⟨[(8, 3), (72, -1), (128, -1), (129, -1), (130, -1), (131, -1)], 0⟩,
  -- 58 matrix[152] lower · Q9ProfileRows.opposite_degree(false, 8) [equality, right ≤ left]
  ⟨[(40, -3), (72, 1), (99, 1), (132, 1), (137, 1), (146, 1)], 0⟩,
  -- 59 matrix[152] upper · Q9ProfileRows.opposite_degree(false, 8) [equality, left ≤ right]
  ⟨[(40, 3), (72, -1), (99, -1), (132, -1), (137, -1), (146, -1)], 0⟩,
  -- 60 matrix[169] lower · Q9ProfileRows.chosen_degree(false, 9) [equality, right ≤ left]
  ⟨[(9, -3), (73, 1), (132, 1), (133, 1), (134, 1), (135, 1)], 0⟩,
  -- 61 matrix[169] upper · Q9ProfileRows.chosen_degree(false, 9) [equality, left ≤ right]
  ⟨[(9, 3), (73, -1), (132, -1), (133, -1), (134, -1), (135, -1)], 0⟩,
  -- 62 matrix[170] lower · Q9ProfileRows.opposite_degree(false, 9) [equality, right ≤ left]
  ⟨[(41, -3), (73, 1), (103, 1), (128, 1), (141, 1), (150, 1)], 0⟩,
  -- 63 matrix[170] upper · Q9ProfileRows.opposite_degree(false, 9) [equality, left ≤ right]
  ⟨[(41, 3), (73, -1), (103, -1), (128, -1), (141, -1), (150, -1)], 0⟩,
  -- 64 matrix[176] upper · Q9ProfileRows.edge_target(false, 9, 1)
  ⟨[(43, -1), (133, 1)], 0⟩,
  -- 65 matrix[180] upper · Q9ProfileRows.edge_target(false, 9, 2)
  ⟨[(45, -1), (134, 1)], 0⟩,
  -- 66 matrix[187] lower · Q9ProfileRows.chosen_degree(false, 10) [equality, right ≤ left]
  ⟨[(10, -3), (74, 1), (136, 1), (137, 1), (138, 1), (139, 1)], 0⟩,
  -- 67 matrix[187] upper · Q9ProfileRows.chosen_degree(false, 10) [equality, left ≤ right]
  ⟨[(10, 3), (74, -1), (136, -1), (137, -1), (138, -1), (139, -1)], 0⟩,
  -- 68 matrix[188] lower · Q9ProfileRows.opposite_degree(false, 10) [equality, right ≤ left]
  ⟨[(42, -3), (74, 1), (107, 1), (129, 1), (140, 1), (154, 1)], 0⟩,
  -- 69 matrix[188] upper · Q9ProfileRows.opposite_degree(false, 10) [equality, left ≤ right]
  ⟨[(42, 3), (74, -1), (107, -1), (129, -1), (140, -1), (154, -1)], 0⟩,
  -- 70 matrix[190] upper · Q9ProfileRows.edge_target(false, 10, 0)
  ⟨[(43, -1), (136, 1)], 0⟩,
  -- 71 matrix[198] upper · Q9ProfileRows.edge_target(false, 10, 2)
  ⟨[(46, -1), (138, 1)], 0⟩,
  -- 72 matrix[205] lower · Q9ProfileRows.chosen_degree(false, 11) [equality, right ≤ left]
  ⟨[(11, -3), (75, 1), (140, 1), (141, 1), (142, 1), (143, 1)], 0⟩,
  -- 73 matrix[206] lower · Q9ProfileRows.opposite_degree(false, 11) [equality, right ≤ left]
  ⟨[(43, -3), (75, 1), (111, 1), (133, 1), (136, 1), (158, 1)], 0⟩,
  -- 74 matrix[206] upper · Q9ProfileRows.opposite_degree(false, 11) [equality, left ≤ right]
  ⟨[(43, 3), (75, -1), (111, -1), (133, -1), (136, -1), (158, -1)], 0⟩,
  -- 75 matrix[207] upper · Q9ProfileRows.edge_source(false, 11, 0)
  ⟨[(11, -1), (140, 1)], 0⟩,
  -- 76 matrix[211] upper · Q9ProfileRows.edge_source(false, 11, 1)
  ⟨[(11, -1), (141, 1)], 0⟩,
  -- 77 matrix[219] upper · Q9ProfileRows.edge_source(false, 11, 3)
  ⟨[(11, -1), (143, 1)], 0⟩,
  -- 78 matrix[223] lower · Q9ProfileRows.chosen_degree(false, 12) [equality, right ≤ left]
  ⟨[(12, -3), (76, 1), (144, 1), (145, 1), (146, 1), (147, 1)], 0⟩,
  -- 79 matrix[223] upper · Q9ProfileRows.chosen_degree(false, 12) [equality, left ≤ right]
  ⟨[(12, 3), (76, -1), (144, -1), (145, -1), (146, -1), (147, -1)], 0⟩,
  -- 80 matrix[224] lower · Q9ProfileRows.opposite_degree(false, 12) [equality, right ≤ left]
  ⟨[(44, -3), (76, 1), (115, 1), (130, 1), (148, 1), (153, 1)], 0⟩,
  -- 81 matrix[224] upper · Q9ProfileRows.opposite_degree(false, 12) [equality, left ≤ right]
  ⟨[(44, 3), (76, -1), (115, -1), (130, -1), (148, -1), (153, -1)], 0⟩,
  -- 82 matrix[226] upper · Q9ProfileRows.edge_target(false, 12, 0)
  ⟨[(45, -1), (144, 1)], 0⟩,
  -- 83 matrix[230] upper · Q9ProfileRows.edge_target(false, 12, 1)
  ⟨[(46, -1), (145, 1)], 0⟩,
  -- 84 matrix[241] lower · Q9ProfileRows.chosen_degree(false, 13) [equality, right ≤ left]
  ⟨[(13, -3), (77, 1), (148, 1), (149, 1), (150, 1), (151, 1)], 0⟩,
  -- 85 matrix[242] upper · Q9ProfileRows.opposite_degree(false, 13) [equality, left ≤ right]
  ⟨[(45, 3), (77, -1), (119, -1), (134, -1), (144, -1), (157, -1)], 0⟩,
  -- 86 matrix[243] upper · Q9ProfileRows.edge_source(false, 13, 0)
  ⟨[(13, -1), (148, 1)], 0⟩,
  -- 87 matrix[251] upper · Q9ProfileRows.edge_source(false, 13, 2)
  ⟨[(13, -1), (150, 1)], 0⟩,
  -- 88 matrix[255] upper · Q9ProfileRows.edge_source(false, 13, 3)
  ⟨[(13, -1), (151, 1)], 0⟩,
  -- 89 matrix[259] lower · Q9ProfileRows.chosen_degree(false, 14) [equality, right ≤ left]
  ⟨[(14, -3), (78, 1), (152, 1), (153, 1), (154, 1), (155, 1)], 0⟩,
  -- 90 matrix[260] lower · Q9ProfileRows.opposite_degree(false, 14) [equality, right ≤ left]
  ⟨[(46, -3), (78, 1), (123, 1), (138, 1), (145, 1), (156, 1)], 0⟩,
  -- 91 matrix[260] upper · Q9ProfileRows.opposite_degree(false, 14) [equality, left ≤ right]
  ⟨[(46, 3), (78, -1), (123, -1), (138, -1), (145, -1), (156, -1)], 0⟩,
  -- 92 matrix[265] upper · Q9ProfileRows.edge_source(false, 14, 1)
  ⟨[(14, -1), (153, 1)], 0⟩,
  -- 93 matrix[269] upper · Q9ProfileRows.edge_source(false, 14, 2)
  ⟨[(14, -1), (154, 1)], 0⟩,
  -- 94 matrix[273] upper · Q9ProfileRows.edge_source(false, 14, 3)
  ⟨[(14, -1), (155, 1)], 0⟩,
  -- 95 matrix[277] lower · Q9ProfileRows.chosen_degree(false, 15) [equality, right ≤ left]
  ⟨[(15, -3), (79, 1), (156, 1), (157, 1), (158, 1), (159, 1)], 0⟩,
  -- 96 matrix[277] upper · Q9ProfileRows.chosen_degree(false, 15) [equality, left ≤ right]
  ⟨[(15, 3), (79, -1), (156, -1), (157, -1), (158, -1), (159, -1)], 0⟩,
  -- 97 matrix[278] lower · Q9ProfileRows.opposite_degree(false, 15) [equality, right ≤ left]
  ⟨[(47, -3), (79, 1), (127, 1), (142, 1), (149, 1), (152, 1)], 0⟩,
  -- 98 matrix[278] upper · Q9ProfileRows.opposite_degree(false, 15) [equality, left ≤ right]
  ⟨[(47, 3), (79, -1), (127, -1), (142, -1), (149, -1), (152, -1)], 0⟩,
  -- 99 matrix[279] upper · Q9ProfileRows.edge_source(false, 15, 0)
  ⟨[(15, -1), (156, 1)], 0⟩,
  -- 100 matrix[280] upper · Q9ProfileRows.edge_target(false, 15, 0)
  ⟨[(46, -1), (156, 1)], 0⟩,
  -- 101 matrix[283] upper · Q9ProfileRows.edge_source(false, 15, 1)
  ⟨[(15, -1), (157, 1)], 0⟩,
  -- 102 matrix[284] upper · Q9ProfileRows.edge_target(false, 15, 1)
  ⟨[(45, -1), (157, 1)], 0⟩,
  -- 103 matrix[287] upper · Q9ProfileRows.edge_source(false, 15, 2)
  ⟨[(15, -1), (158, 1)], 0⟩,
  -- 104 matrix[288] upper · Q9ProfileRows.edge_target(false, 15, 2)
  ⟨[(43, -1), (158, 1)], 0⟩,
  -- 105 matrix[291] upper · Q9ProfileRows.edge_source(false, 15, 3)
  ⟨[(15, -1), (159, 1)], 0⟩,
  -- 106 matrix[295] lower · Q9ProfileRows.chosen_sum(true) [equality, right ≤ left]
  ⟨[(16, -1), (17, -1), (18, -1), (19, -1), (20, -1), (21, -1), (22, -1), (23, -1), (24, -1), (25, -1), (26, -1), (27, -1), (28, -1), (29, -1), (30, -1), (31, -1), (225, 3)], 0⟩,
  -- 107 matrix[296] lower · Q9ProfileRows.opposite_sum(true) [equality, right ≤ left]
  ⟨[(48, -1), (49, -1), (50, -1), (51, -1), (52, -1), (53, -1), (54, -1), (55, -1), (56, -1), (57, -1), (58, -1), (59, -1), (60, -1), (61, -1), (62, -1), (63, -1), (225, 3)], 0⟩,
  -- 108 matrix[297] lower · Q9ProfileRows.free_sum(true) [equality, right ≤ left]
  ⟨[(80, -1), (81, -1), (82, -1), (83, -1), (84, -1), (85, -1), (86, -1), (87, -1), (88, -1), (89, -1), (90, -1), (91, -1), (92, -1), (93, -1), (94, -1), (95, -1), (225, 5)], 0⟩,
  -- 109 matrix[298] lower · Q9ProfileRows.edge_sum(true, 0) [equality, right ≤ left]
  ⟨[(160, -1), (164, -1), (168, -1), (172, -1), (176, -1), (180, -1), (184, -1), (188, -1), (192, -1), (196, -1), (200, -1), (204, -1), (208, -1), (212, -1), (216, -1), (220, -1), (225, 1)], 0⟩,
  -- 110 matrix[298] upper · Q9ProfileRows.edge_sum(true, 0) [equality, left ≤ right]
  ⟨[(160, 1), (164, 1), (168, 1), (172, 1), (176, 1), (180, 1), (184, 1), (188, 1), (192, 1), (196, 1), (200, 1), (204, 1), (208, 1), (212, 1), (216, 1), (220, 1), (225, -1)], 0⟩,
  -- 111 matrix[299] lower · Q9ProfileRows.edge_sum(true, 1) [equality, right ≤ left]
  ⟨[(161, -1), (165, -1), (169, -1), (173, -1), (177, -1), (181, -1), (185, -1), (189, -1), (193, -1), (197, -1), (201, -1), (205, -1), (209, -1), (213, -1), (217, -1), (221, -1), (225, 1)], 0⟩,
  -- 112 matrix[299] upper · Q9ProfileRows.edge_sum(true, 1) [equality, left ≤ right]
  ⟨[(161, 1), (165, 1), (169, 1), (173, 1), (177, 1), (181, 1), (185, 1), (189, 1), (193, 1), (197, 1), (201, 1), (205, 1), (209, 1), (213, 1), (217, 1), (221, 1), (225, -1)], 0⟩,
  -- 113 matrix[300] lower · Q9ProfileRows.edge_sum(true, 2) [equality, right ≤ left]
  ⟨[(162, -1), (166, -1), (170, -1), (174, -1), (178, -1), (182, -1), (186, -1), (190, -1), (194, -1), (198, -1), (202, -1), (206, -1), (210, -1), (214, -1), (218, -1), (222, -1), (225, 1)], 0⟩,
  -- 114 matrix[300] upper · Q9ProfileRows.edge_sum(true, 2) [equality, left ≤ right]
  ⟨[(162, 1), (166, 1), (170, 1), (174, 1), (178, 1), (182, 1), (186, 1), (190, 1), (194, 1), (198, 1), (202, 1), (206, 1), (210, 1), (214, 1), (218, 1), (222, 1), (225, -1)], 0⟩,
  -- 115 matrix[301] lower · Q9ProfileRows.edge_sum(true, 3) [equality, right ≤ left]
  ⟨[(163, -1), (167, -1), (171, -1), (175, -1), (179, -1), (183, -1), (187, -1), (191, -1), (195, -1), (199, -1), (203, -1), (207, -1), (211, -1), (215, -1), (219, -1), (223, -1), (225, 1)], 0⟩,
  -- 116 matrix[301] upper · Q9ProfileRows.edge_sum(true, 3) [equality, left ≤ right]
  ⟨[(163, 1), (167, 1), (171, 1), (175, 1), (179, 1), (183, 1), (187, 1), (191, 1), (195, 1), (199, 1), (203, 1), (207, 1), (211, 1), (215, 1), (219, 1), (223, 1), (225, -1)], 0⟩,
  -- 117 matrix[302] lower · Q9ProfileRows.chosen_degree(true, 0) [equality, right ≤ left]
  ⟨[(16, -3), (80, 1), (160, 1), (161, 1), (162, 1), (163, 1)], 0⟩,
  -- 118 matrix[302] upper · Q9ProfileRows.chosen_degree(true, 0) [equality, left ≤ right]
  ⟨[(16, 3), (80, -1), (160, -1), (161, -1), (162, -1), (163, -1)], 0⟩,
  -- 119 matrix[303] lower · Q9ProfileRows.opposite_degree(true, 0) [equality, right ≤ left]
  ⟨[(48, -3), (80, 1), (164, 1), (169, 1), (178, 1), (195, 1)], 0⟩,
  -- 120 matrix[303] upper · Q9ProfileRows.opposite_degree(true, 0) [equality, left ≤ right]
  ⟨[(48, 3), (80, -1), (164, -1), (169, -1), (178, -1), (195, -1)], 0⟩,
  -- 121 matrix[305] upper · Q9ProfileRows.edge_target(true, 0, 0)
  ⟨[(49, -1), (160, 1)], 0⟩,
  -- 122 matrix[309] upper · Q9ProfileRows.edge_target(true, 0, 1)
  ⟨[(50, -1), (161, 1)], 0⟩,
  -- 123 matrix[313] upper · Q9ProfileRows.edge_target(true, 0, 2)
  ⟨[(52, -1), (162, 1)], 0⟩,
  -- 124 matrix[316] upper · Q9ProfileRows.edge_source(true, 0, 3)
  ⟨[(16, -1), (163, 1)], 0⟩,
  -- 125 matrix[320] lower · Q9ProfileRows.chosen_degree(true, 1) [equality, right ≤ left]
  ⟨[(17, -3), (81, 1), (164, 1), (165, 1), (166, 1), (167, 1)], 0⟩,
  -- 126 matrix[321] lower · Q9ProfileRows.opposite_degree(true, 1) [equality, right ≤ left]
  ⟨[(49, -3), (81, 1), (160, 1), (173, 1), (182, 1), (199, 1)], 0⟩,
  -- 127 matrix[321] upper · Q9ProfileRows.opposite_degree(true, 1) [equality, left ≤ right]
  ⟨[(49, 3), (81, -1), (160, -1), (173, -1), (182, -1), (199, -1)], 0⟩,
  -- 128 matrix[323] upper · Q9ProfileRows.edge_target(true, 1, 0)
  ⟨[(48, -1), (164, 1)], 0⟩,
  -- 129 matrix[326] upper · Q9ProfileRows.edge_source(true, 1, 1)
  ⟨[(17, -1), (165, 1)], 0⟩,
  -- 130 matrix[330] upper · Q9ProfileRows.edge_source(true, 1, 2)
  ⟨[(17, -1), (166, 1)], 0⟩,
  -- 131 matrix[334] upper · Q9ProfileRows.edge_source(true, 1, 3)
  ⟨[(17, -1), (167, 1)], 0⟩,
  -- 132 matrix[338] lower · Q9ProfileRows.chosen_degree(true, 2) [equality, right ≤ left]
  ⟨[(18, -3), (82, 1), (168, 1), (169, 1), (170, 1), (171, 1)], 0⟩,
  -- 133 matrix[339] lower · Q9ProfileRows.opposite_degree(true, 2) [equality, right ≤ left]
  ⟨[(50, -3), (82, 1), (161, 1), (172, 1), (186, 1), (203, 1)], 0⟩,
  -- 134 matrix[339] upper · Q9ProfileRows.opposite_degree(true, 2) [equality, left ≤ right]
  ⟨[(50, 3), (82, -1), (161, -1), (172, -1), (186, -1), (203, -1)], 0⟩,
  -- 135 matrix[340] upper · Q9ProfileRows.edge_source(true, 2, 0)
  ⟨[(18, -1), (168, 1)], 0⟩,
  -- 136 matrix[348] upper · Q9ProfileRows.edge_source(true, 2, 2)
  ⟨[(18, -1), (170, 1)], 0⟩,
  -- 137 matrix[352] upper · Q9ProfileRows.edge_source(true, 2, 3)
  ⟨[(18, -1), (171, 1)], 0⟩,
  -- 138 matrix[356] lower · Q9ProfileRows.chosen_degree(true, 3) [equality, right ≤ left]
  ⟨[(19, -3), (83, 1), (172, 1), (173, 1), (174, 1), (175, 1)], 0⟩,
  -- 139 matrix[357] upper · Q9ProfileRows.opposite_degree(true, 3) [equality, left ≤ right]
  ⟨[(51, 3), (83, -1), (165, -1), (168, -1), (190, -1), (207, -1)], 0⟩,
  -- 140 matrix[359] upper · Q9ProfileRows.edge_target(true, 3, 0)
  ⟨[(50, -1), (172, 1)], 0⟩,
  -- 141 matrix[363] upper · Q9ProfileRows.edge_target(true, 3, 1)
  ⟨[(49, -1), (173, 1)], 0⟩,
  -- 142 matrix[374] lower · Q9ProfileRows.chosen_degree(true, 4) [equality, right ≤ left]
  ⟨[(20, -3), (84, 1), (176, 1), (177, 1), (178, 1), (179, 1)], 0⟩,
  -- 143 matrix[375] lower · Q9ProfileRows.opposite_degree(true, 4) [equality, right ≤ left]
  ⟨[(52, -3), (84, 1), (162, 1), (180, 1), (185, 1), (211, 1)], 0⟩,
  -- 144 matrix[375] upper · Q9ProfileRows.opposite_degree(true, 4) [equality, left ≤ right]
  ⟨[(52, 3), (84, -1), (162, -1), (180, -1), (185, -1), (211, -1)], 0⟩,
  -- 145 matrix[376] upper · Q9ProfileRows.edge_source(true, 4, 0)
  ⟨[(20, -1), (176, 1)], 0⟩,
  -- 146 matrix[380] upper · Q9ProfileRows.edge_source(true, 4, 1)
  ⟨[(20, -1), (177, 1)], 0⟩,
  -- 147 matrix[388] upper · Q9ProfileRows.edge_source(true, 4, 3)
  ⟨[(20, -1), (179, 1)], 0⟩,
  -- 148 matrix[392] lower · Q9ProfileRows.chosen_degree(true, 5) [equality, right ≤ left]
  ⟨[(21, -3), (85, 1), (180, 1), (181, 1), (182, 1), (183, 1)], 0⟩,
  -- 149 matrix[393] upper · Q9ProfileRows.opposite_degree(true, 5) [equality, left ≤ right]
  ⟨[(53, 3), (85, -1), (166, -1), (176, -1), (189, -1), (215, -1)], 0⟩,
  -- 150 matrix[395] upper · Q9ProfileRows.edge_target(true, 5, 0)
  ⟨[(52, -1), (180, 1)], 0⟩,
  -- 151 matrix[403] upper · Q9ProfileRows.edge_target(true, 5, 2)
  ⟨[(49, -1), (182, 1)], 0⟩,
  -- 152 matrix[406] upper · Q9ProfileRows.edge_source(true, 5, 3)
  ⟨[(21, -1), (183, 1)], 0⟩,
  -- 153 matrix[410] lower · Q9ProfileRows.chosen_degree(true, 6) [equality, right ≤ left]
  ⟨[(22, -3), (86, 1), (184, 1), (185, 1), (186, 1), (187, 1)], 0⟩,
  -- 154 matrix[411] upper · Q9ProfileRows.opposite_degree(true, 6) [equality, left ≤ right]
  ⟨[(54, 3), (86, -1), (170, -1), (177, -1), (188, -1), (219, -1)], 0⟩,
  -- 155 matrix[412] upper · Q9ProfileRows.edge_source(true, 6, 0)
  ⟨[(22, -1), (184, 1)], 0⟩,
  -- 156 matrix[424] upper · Q9ProfileRows.edge_source(true, 6, 3)
  ⟨[(22, -1), (187, 1)], 0⟩,
  -- 157 matrix[428] lower · Q9ProfileRows.chosen_degree(true, 7) [equality, right ≤ left]
  ⟨[(23, -3), (87, 1), (188, 1), (189, 1), (190, 1), (191, 1)], 0⟩,
  -- 158 matrix[429] upper · Q9ProfileRows.opposite_degree(true, 7) [equality, left ≤ right]
  ⟨[(55, 3), (87, -1), (174, -1), (181, -1), (184, -1), (223, -1)], 0⟩,
  -- 159 matrix[431] upper · Q9ProfileRows.edge_target(true, 7, 0)
  ⟨[(54, -1), (188, 1)], 0⟩,
  -- 160 matrix[435] upper · Q9ProfileRows.edge_target(true, 7, 1)
  ⟨[(53, -1), (189, 1)], 0⟩,
  -- 161 matrix[439] upper · Q9ProfileRows.edge_target(true, 7, 2)
  ⟨[(51, -1), (190, 1)], 0⟩,
  -- 162 matrix[446] lower · Q9ProfileRows.chosen_degree(true, 8) [equality, right ≤ left]
  ⟨[(24, -3), (88, 1), (192, 1), (193, 1), (194, 1), (195, 1)], 0⟩,
  -- 163 matrix[446] upper · Q9ProfileRows.chosen_degree(true, 8) [equality, left ≤ right]
  ⟨[(24, 3), (88, -1), (192, -1), (193, -1), (194, -1), (195, -1)], 0⟩,
  -- 164 matrix[447] lower · Q9ProfileRows.opposite_degree(true, 8) [equality, right ≤ left]
  ⟨[(56, -3), (88, 1), (163, 1), (196, 1), (201, 1), (210, 1)], 0⟩,
  -- 165 matrix[447] upper · Q9ProfileRows.opposite_degree(true, 8) [equality, left ≤ right]
  ⟨[(56, 3), (88, -1), (163, -1), (196, -1), (201, -1), (210, -1)], 0⟩,
  -- 166 matrix[448] upper · Q9ProfileRows.edge_source(true, 8, 0)
  ⟨[(24, -1), (192, 1)], 0⟩,
  -- 167 matrix[456] upper · Q9ProfileRows.edge_source(true, 8, 2)
  ⟨[(24, -1), (194, 1)], 0⟩,
  -- 168 matrix[461] upper · Q9ProfileRows.edge_target(true, 8, 3)
  ⟨[(48, -1), (195, 1)], 0⟩,
  -- 169 matrix[464] lower · Q9ProfileRows.chosen_degree(true, 9) [equality, right ≤ left]
  ⟨[(25, -3), (89, 1), (196, 1), (197, 1), (198, 1), (199, 1)], 0⟩,
  -- 170 matrix[464] upper · Q9ProfileRows.chosen_degree(true, 9) [equality, left ≤ right]
  ⟨[(25, 3), (89, -1), (196, -1), (197, -1), (198, -1), (199, -1)], 0⟩,
  -- 171 matrix[465] lower · Q9ProfileRows.opposite_degree(true, 9) [equality, right ≤ left]
  ⟨[(57, -3), (89, 1), (167, 1), (192, 1), (205, 1), (214, 1)], 0⟩,
  -- 172 matrix[465] upper · Q9ProfileRows.opposite_degree(true, 9) [equality, left ≤ right]
  ⟨[(57, 3), (89, -1), (167, -1), (192, -1), (205, -1), (214, -1)], 0⟩,
  -- 173 matrix[479] upper · Q9ProfileRows.edge_target(true, 9, 3)
  ⟨[(49, -1), (199, 1)], 0⟩,
  -- 174 matrix[482] lower · Q9ProfileRows.chosen_degree(true, 10) [equality, right ≤ left]
  ⟨[(26, -3), (90, 1), (200, 1), (201, 1), (202, 1), (203, 1)], 0⟩,
  -- 175 matrix[482] upper · Q9ProfileRows.chosen_degree(true, 10) [equality, left ≤ right]
  ⟨[(26, 3), (90, -1), (200, -1), (201, -1), (202, -1), (203, -1)], 0⟩,
  -- 176 matrix[483] lower · Q9ProfileRows.opposite_degree(true, 10) [equality, right ≤ left]
  ⟨[(58, -3), (90, 1), (171, 1), (193, 1), (204, 1), (218, 1)], 0⟩,
  -- 177 matrix[483] upper · Q9ProfileRows.opposite_degree(true, 10) [equality, left ≤ right]
  ⟨[(58, 3), (90, -1), (171, -1), (193, -1), (204, -1), (218, -1)], 0⟩,
  -- 178 matrix[489] upper · Q9ProfileRows.edge_target(true, 10, 1)
  ⟨[(56, -1), (201, 1)], 0⟩,
  -- 179 matrix[497] upper · Q9ProfileRows.edge_target(true, 10, 3)
  ⟨[(50, -1), (203, 1)], 0⟩,
  -- 180 matrix[500] upper · Q9ProfileRows.chosen_degree(true, 11) [equality, left ≤ right]
  ⟨[(27, 3), (91, -1), (204, -1), (205, -1), (206, -1), (207, -1)], 0⟩,
  -- 181 matrix[501] lower · Q9ProfileRows.opposite_degree(true, 11) [equality, right ≤ left]
  ⟨[(59, -3), (91, 1), (175, 1), (197, 1), (200, 1), (222, 1)], 0⟩,
  -- 182 matrix[503] upper · Q9ProfileRows.edge_target(true, 11, 0)
  ⟨[(58, -1), (204, 1)], 0⟩,
  -- 183 matrix[507] upper · Q9ProfileRows.edge_target(true, 11, 1)
  ⟨[(57, -1), (205, 1)], 0⟩,
  -- 184 matrix[511] upper · Q9ProfileRows.edge_target(true, 11, 2)
  ⟨[(63, -1), (206, 1)], 0⟩,
  -- 185 matrix[515] upper · Q9ProfileRows.edge_target(true, 11, 3)
  ⟨[(51, -1), (207, 1)], 0⟩,
  -- 186 matrix[518] lower · Q9ProfileRows.chosen_degree(true, 12) [equality, right ≤ left]
  ⟨[(28, -3), (92, 1), (208, 1), (209, 1), (210, 1), (211, 1)], 0⟩,
  -- 187 matrix[518] upper · Q9ProfileRows.chosen_degree(true, 12) [equality, left ≤ right]
  ⟨[(28, 3), (92, -1), (208, -1), (209, -1), (210, -1), (211, -1)], 0⟩,
  -- 188 matrix[519] lower · Q9ProfileRows.opposite_degree(true, 12) [equality, right ≤ left]
  ⟨[(60, -3), (92, 1), (179, 1), (194, 1), (212, 1), (217, 1)], 0⟩,
  -- 189 matrix[519] upper · Q9ProfileRows.opposite_degree(true, 12) [equality, left ≤ right]
  ⟨[(60, 3), (92, -1), (179, -1), (194, -1), (212, -1), (217, -1)], 0⟩,
  -- 190 matrix[529] upper · Q9ProfileRows.edge_target(true, 12, 2)
  ⟨[(56, -1), (210, 1)], 0⟩,
  -- 191 matrix[533] upper · Q9ProfileRows.edge_target(true, 12, 3)
  ⟨[(52, -1), (211, 1)], 0⟩,
  -- 192 matrix[536] upper · Q9ProfileRows.chosen_degree(true, 13) [equality, left ≤ right]
  ⟨[(29, 3), (93, -1), (212, -1), (213, -1), (214, -1), (215, -1)], 0⟩,
  -- 193 matrix[537] lower · Q9ProfileRows.opposite_degree(true, 13) [equality, right ≤ left]
  ⟨[(61, -3), (93, 1), (183, 1), (198, 1), (208, 1), (221, 1)], 0⟩,
  -- 194 matrix[539] upper · Q9ProfileRows.edge_target(true, 13, 0)
  ⟨[(60, -1), (212, 1)], 0⟩,
  -- 195 matrix[547] upper · Q9ProfileRows.edge_target(true, 13, 2)
  ⟨[(57, -1), (214, 1)], 0⟩,
  -- 196 matrix[551] upper · Q9ProfileRows.edge_target(true, 13, 3)
  ⟨[(53, -1), (215, 1)], 0⟩,
  -- 197 matrix[554] lower · Q9ProfileRows.chosen_degree(true, 14) [equality, right ≤ left]
  ⟨[(30, -3), (94, 1), (216, 1), (217, 1), (218, 1), (219, 1)], 0⟩,
  -- 198 matrix[554] upper · Q9ProfileRows.chosen_degree(true, 14) [equality, left ≤ right]
  ⟨[(30, 3), (94, -1), (216, -1), (217, -1), (218, -1), (219, -1)], 0⟩,
  -- 199 matrix[555] lower · Q9ProfileRows.opposite_degree(true, 14) [equality, right ≤ left]
  ⟨[(62, -3), (94, 1), (187, 1), (202, 1), (209, 1), (220, 1)], 0⟩,
  -- 200 matrix[561] upper · Q9ProfileRows.edge_target(true, 14, 1)
  ⟨[(60, -1), (217, 1)], 0⟩,
  -- 201 matrix[565] upper · Q9ProfileRows.edge_target(true, 14, 2)
  ⟨[(58, -1), (218, 1)], 0⟩,
  -- 202 matrix[569] upper · Q9ProfileRows.edge_target(true, 14, 3)
  ⟨[(54, -1), (219, 1)], 0⟩,
  -- 203 matrix[572] upper · Q9ProfileRows.chosen_degree(true, 15) [equality, left ≤ right]
  ⟨[(31, 3), (95, -1), (220, -1), (221, -1), (222, -1), (223, -1)], 0⟩,
  -- 204 matrix[573] lower · Q9ProfileRows.opposite_degree(true, 15) [equality, right ≤ left]
  ⟨[(63, -3), (95, 1), (191, 1), (206, 1), (213, 1), (216, 1)], 0⟩,
  -- 205 matrix[575] upper · Q9ProfileRows.edge_target(true, 15, 0)
  ⟨[(62, -1), (220, 1)], 0⟩,
  -- 206 matrix[579] upper · Q9ProfileRows.edge_target(true, 15, 1)
  ⟨[(61, -1), (221, 1)], 0⟩,
  -- 207 matrix[583] upper · Q9ProfileRows.edge_target(true, 15, 2)
  ⟨[(59, -1), (222, 1)], 0⟩,
  -- 208 matrix[587] upper · Q9ProfileRows.edge_target(true, 15, 3)
  ⟨[(55, -1), (223, 1)], 0⟩,
  -- 209 matrix[590] lower · Q9ProfileRows.direction_sum() [equality, right ≤ left]
  ⟨[(224, -1), (225, -1)], -43⟩,
  -- 210 matrix[591] upper · Q9ProfileRows.total_cap(0)
  ⟨[(0, 1), (16, 1), (32, 1), (48, 1)], 17⟩,
  -- 211 matrix[592] upper · Q9ProfileRows.exposed_joint_cap(false, 0)
  ⟨[(0, 2), (16, 2), (32, 1), (48, 1)], 29⟩,
  -- 212 matrix[594] upper · Q9ProfileRows.total_cap(1)
  ⟨[(1, 1), (17, 1), (33, 1), (49, 1)], 17⟩,
  -- 213 matrix[597] upper · Q9ProfileRows.total_cap(2)
  ⟨[(2, 1), (18, 1), (34, 1), (50, 1)], 17⟩,
  -- 214 matrix[598] upper · Q9ProfileRows.exposed_joint_cap(false, 2)
  ⟨[(2, 2), (18, 2), (34, 1), (50, 1)], 29⟩,
  -- 215 matrix[601] upper · Q9ProfileRows.mixed_one_hot(3) [equality, left ≤ right]
  ⟨[(226, 1), (227, 1), (228, 1), (229, 1), (230, 1), (231, 1), (232, 1), (233, 1), (234, 1), (235, 1)], 1⟩,
  -- 216 matrix[602] upper · Q9ProfileRows.mixed_chosen(false, 3) [equality, left ≤ right]
  ⟨[(3, 1), (226, -1), (227, -1), (228, -1), (229, -1), (230, -1), (231, -2), (232, -2), (233, -3), (234, -4), (235, -5)], 0⟩,
  -- 217 matrix[603] upper · Q9ProfileRows.mixed_chosen(true, 3) [equality, left ≤ right]
  ⟨[(19, 1), (226, -1), (227, -2), (228, -3), (229, -4), (230, -5), (231, -1), (232, -2), (233, -1), (234, -1), (235, -1)], 0⟩,
  -- 218 matrix[604] upper · Q9ProfileRows.mixed_opposite_cap(3)
  ⟨[(35, 1), (51, 1), (226, -15), (227, -14), (228, -13), (229, -11), (230, -9), (231, -14), (232, -13), (233, -13), (234, -11), (235, -9)], 0⟩,
  -- 219 matrix[605] upper · Q9ProfileRows.total_cap(4)
  ⟨[(4, 1), (20, 1), (36, 1), (52, 1)], 17⟩,
  -- 220 matrix[606] upper · Q9ProfileRows.exposed_joint_cap(false, 4)
  ⟨[(4, 2), (20, 2), (36, 1), (52, 1)], 29⟩,
  -- 221 matrix[609] upper · Q9ProfileRows.mixed_one_hot(5) [equality, left ≤ right]
  ⟨[(236, 1), (237, 1), (238, 1), (239, 1), (240, 1), (241, 1), (242, 1), (243, 1), (244, 1), (245, 1)], 1⟩,
  -- 222 matrix[610] upper · Q9ProfileRows.mixed_chosen(false, 5) [equality, left ≤ right]
  ⟨[(5, 1), (236, -1), (237, -1), (238, -1), (239, -1), (240, -1), (241, -2), (242, -2), (243, -3), (244, -4), (245, -5)], 0⟩,
  -- 223 matrix[611] upper · Q9ProfileRows.mixed_chosen(true, 5) [equality, left ≤ right]
  ⟨[(21, 1), (236, -1), (237, -2), (238, -3), (239, -4), (240, -5), (241, -1), (242, -2), (243, -1), (244, -1), (245, -1)], 0⟩,
  -- 224 matrix[612] upper · Q9ProfileRows.mixed_opposite_cap(5)
  ⟨[(37, 1), (53, 1), (236, -15), (237, -14), (238, -13), (239, -11), (240, -9), (241, -14), (242, -13), (243, -13), (244, -11), (245, -9)], 0⟩,
  -- 225 matrix[614] upper · Q9ProfileRows.mixed_one_hot(6) [equality, left ≤ right]
  ⟨[(246, 1), (247, 1), (248, 1), (249, 1), (250, 1), (251, 1), (252, 1), (253, 1), (254, 1), (255, 1)], 1⟩,
  -- 226 matrix[615] upper · Q9ProfileRows.mixed_chosen(false, 6) [equality, left ≤ right]
  ⟨[(6, 1), (246, -1), (247, -1), (248, -1), (249, -1), (250, -1), (251, -2), (252, -2), (253, -3), (254, -4), (255, -5)], 0⟩,
  -- 227 matrix[616] upper · Q9ProfileRows.mixed_chosen(true, 6) [equality, left ≤ right]
  ⟨[(22, 1), (246, -1), (247, -2), (248, -3), (249, -4), (250, -5), (251, -1), (252, -2), (253, -1), (254, -1), (255, -1)], 0⟩,
  -- 228 matrix[617] upper · Q9ProfileRows.mixed_opposite_cap(6)
  ⟨[(38, 1), (54, 1), (246, -15), (247, -14), (248, -13), (249, -11), (250, -9), (251, -14), (252, -13), (253, -13), (254, -11), (255, -9)], 0⟩,
  -- 229 matrix[619] upper · Q9ProfileRows.mixed_one_hot(7) [equality, left ≤ right]
  ⟨[(256, 1), (257, 1), (258, 1), (259, 1), (260, 1), (261, 1), (262, 1), (263, 1), (264, 1), (265, 1)], 1⟩,
  -- 230 matrix[620] upper · Q9ProfileRows.mixed_chosen(false, 7) [equality, left ≤ right]
  ⟨[(7, 1), (256, -1), (257, -1), (258, -1), (259, -1), (260, -1), (261, -2), (262, -2), (263, -3), (264, -4), (265, -5)], 0⟩,
  -- 231 matrix[621] upper · Q9ProfileRows.mixed_chosen(true, 7) [equality, left ≤ right]
  ⟨[(23, 1), (256, -1), (257, -2), (258, -3), (259, -4), (260, -5), (261, -1), (262, -2), (263, -1), (264, -1), (265, -1)], 0⟩,
  -- 232 matrix[622] upper · Q9ProfileRows.mixed_opposite_cap(7)
  ⟨[(39, 1), (55, 1), (256, -15), (257, -14), (258, -13), (259, -11), (260, -9), (261, -14), (262, -13), (263, -13), (264, -11), (265, -9)], 0⟩,
  -- 233 matrix[624] upper · Q9ProfileRows.mixed_one_hot(8) [equality, left ≤ right]
  ⟨[(266, 1), (267, 1), (268, 1), (269, 1), (270, 1), (271, 1), (272, 1), (273, 1), (274, 1), (275, 1)], 1⟩,
  -- 234 matrix[625] upper · Q9ProfileRows.mixed_chosen(false, 8) [equality, left ≤ right]
  ⟨[(8, 1), (266, -1), (267, -1), (268, -1), (269, -1), (270, -1), (271, -2), (272, -2), (273, -3), (274, -4), (275, -5)], 0⟩,
  -- 235 matrix[626] upper · Q9ProfileRows.mixed_chosen(true, 8) [equality, left ≤ right]
  ⟨[(24, 1), (266, -1), (267, -2), (268, -3), (269, -4), (270, -5), (271, -1), (272, -2), (273, -1), (274, -1), (275, -1)], 0⟩,
  -- 236 matrix[627] upper · Q9ProfileRows.mixed_opposite_cap(8)
  ⟨[(40, 1), (56, 1), (266, -15), (267, -14), (268, -13), (269, -11), (270, -9), (271, -14), (272, -13), (273, -13), (274, -11), (275, -9)], 0⟩,
  -- 237 matrix[629] upper · Q9ProfileRows.mixed_one_hot(9) [equality, left ≤ right]
  ⟨[(276, 1), (277, 1), (278, 1), (279, 1), (280, 1), (281, 1), (282, 1), (283, 1), (284, 1), (285, 1)], 1⟩,
  -- 238 matrix[630] upper · Q9ProfileRows.mixed_chosen(false, 9) [equality, left ≤ right]
  ⟨[(9, 1), (276, -1), (277, -1), (278, -1), (279, -1), (280, -1), (281, -2), (282, -2), (283, -3), (284, -4), (285, -5)], 0⟩,
  -- 239 matrix[631] upper · Q9ProfileRows.mixed_chosen(true, 9) [equality, left ≤ right]
  ⟨[(25, 1), (276, -1), (277, -2), (278, -3), (279, -4), (280, -5), (281, -1), (282, -2), (283, -1), (284, -1), (285, -1)], 0⟩,
  -- 240 matrix[632] upper · Q9ProfileRows.mixed_opposite_cap(9)
  ⟨[(41, 1), (57, 1), (276, -15), (277, -14), (278, -13), (279, -11), (280, -9), (281, -14), (282, -13), (283, -13), (284, -11), (285, -9)], 0⟩,
  -- 241 matrix[634] upper · Q9ProfileRows.mixed_one_hot(10) [equality, left ≤ right]
  ⟨[(286, 1), (287, 1), (288, 1), (289, 1), (290, 1), (291, 1), (292, 1), (293, 1), (294, 1), (295, 1)], 1⟩,
  -- 242 matrix[635] upper · Q9ProfileRows.mixed_chosen(false, 10) [equality, left ≤ right]
  ⟨[(10, 1), (286, -1), (287, -1), (288, -1), (289, -1), (290, -1), (291, -2), (292, -2), (293, -3), (294, -4), (295, -5)], 0⟩,
  -- 243 matrix[636] upper · Q9ProfileRows.mixed_chosen(true, 10) [equality, left ≤ right]
  ⟨[(26, 1), (286, -1), (287, -2), (288, -3), (289, -4), (290, -5), (291, -1), (292, -2), (293, -1), (294, -1), (295, -1)], 0⟩,
  -- 244 matrix[637] upper · Q9ProfileRows.mixed_opposite_cap(10)
  ⟨[(42, 1), (58, 1), (286, -15), (287, -14), (288, -13), (289, -11), (290, -9), (291, -14), (292, -13), (293, -13), (294, -11), (295, -9)], 0⟩,
  -- 245 matrix[638] upper · Q9ProfileRows.total_cap(11)
  ⟨[(11, 1), (27, 1), (43, 1), (59, 1)], 17⟩,
  -- 246 matrix[642] upper · Q9ProfileRows.mixed_one_hot(12) [equality, left ≤ right]
  ⟨[(296, 1), (297, 1), (298, 1), (299, 1), (300, 1), (301, 1), (302, 1), (303, 1), (304, 1), (305, 1)], 1⟩,
  -- 247 matrix[643] upper · Q9ProfileRows.mixed_chosen(false, 12) [equality, left ≤ right]
  ⟨[(12, 1), (296, -1), (297, -1), (298, -1), (299, -1), (300, -1), (301, -2), (302, -2), (303, -3), (304, -4), (305, -5)], 0⟩,
  -- 248 matrix[644] upper · Q9ProfileRows.mixed_chosen(true, 12) [equality, left ≤ right]
  ⟨[(28, 1), (296, -1), (297, -2), (298, -3), (299, -4), (300, -5), (301, -1), (302, -2), (303, -1), (304, -1), (305, -1)], 0⟩,
  -- 249 matrix[645] upper · Q9ProfileRows.mixed_opposite_cap(12)
  ⟨[(44, 1), (60, 1), (296, -15), (297, -14), (298, -13), (299, -11), (300, -9), (301, -14), (302, -13), (303, -13), (304, -11), (305, -9)], 0⟩,
  -- 250 matrix[646] upper · Q9ProfileRows.total_cap(13)
  ⟨[(13, 1), (29, 1), (45, 1), (61, 1)], 17⟩,
  -- 251 matrix[649] upper · Q9ProfileRows.total_cap(14)
  ⟨[(14, 1), (30, 1), (46, 1), (62, 1)], 17⟩,
  -- 252 matrix[650] upper · Q9ProfileRows.exposed_joint_cap(true, 14)
  ⟨[(14, 2), (30, 2), (46, 1), (62, 1)], 29⟩,
  -- 253 matrix[652] upper · Q9ProfileRows.total_cap(15)
  ⟨[(15, 1), (31, 1), (47, 1), (63, 1)], 17⟩,
  -- 254 matrix[653] upper · Q9ProfileRows.exposed_joint_cap(true, 15)
  ⟨[(15, 2), (31, 2), (47, 1), (63, 1)], 29⟩,
  -- 255 matrix[658] upper · Q9ProfileRows.exposure_link(false, 1, 1)
  ⟨[(230, 1), (307, -1)], 0⟩,
  -- 256 matrix[659] upper · Q9ProfileRows.exposure_link(false, 1, 2)
  ⟨[(240, 1), (307, -1)], 0⟩,
  -- 257 matrix[660] upper · Q9ProfileRows.exposure_cap(false, 1)
  ⟨[(1, 1), (307, 6)], 14⟩,
  -- 258 matrix[662] upper · Q9ProfileRows.exposure_link(false, 2, 0)
  ⟨[(230, 1), (308, -1)], 0⟩,
  -- 259 matrix[663] upper · Q9ProfileRows.exposure_link(false, 2, 2)
  ⟨[(250, 1), (308, -1)], 0⟩,
  -- 260 matrix[664] upper · Q9ProfileRows.exposure_cap(false, 2)
  ⟨[(2, 1), (308, 6)], 14⟩,
  -- 261 matrix[666] upper · Q9ProfileRows.exposure_link(false, 4, 0)
  ⟨[(240, 1), (309, -1)], 0⟩,
  -- 262 matrix[667] upper · Q9ProfileRows.exposure_link(false, 4, 1)
  ⟨[(250, 1), (309, -1)], 0⟩,
  -- 263 matrix[668] upper · Q9ProfileRows.exposure_cap(false, 4)
  ⟨[(4, 1), (309, 6)], 14⟩,
  -- 264 matrix[669] upper · Q9ProfileRows.exposure_link(true, 11, 1)
  ⟨[(285, 1), (310, -1)], 0⟩,
  -- 265 matrix[670] upper · Q9ProfileRows.exposure_link(true, 11, 0)
  ⟨[(295, 1), (310, -1)], 0⟩,
  -- 266 matrix[671] upper · Q9ProfileRows.exposure_link(true, 11, 3)
  ⟨[(235, 1), (310, -1)], 0⟩,
  -- 267 matrix[672] upper · Q9ProfileRows.exposure_cap(true, 11)
  ⟨[(27, 1), (310, 6)], 14⟩,
  -- 268 matrix[673] upper · Q9ProfileRows.exposure_link(true, 13, 2)
  ⟨[(285, 1), (311, -1)], 0⟩,
  -- 269 matrix[674] upper · Q9ProfileRows.exposure_link(true, 13, 0)
  ⟨[(305, 1), (311, -1)], 0⟩,
  -- 270 matrix[675] upper · Q9ProfileRows.exposure_link(true, 13, 3)
  ⟨[(245, 1), (311, -1)], 0⟩,
  -- 271 matrix[676] upper · Q9ProfileRows.exposure_cap(true, 13)
  ⟨[(29, 1), (311, 6)], 14⟩,
  -- 272 matrix[677] upper · Q9ProfileRows.exposure_link(true, 14, 2)
  ⟨[(295, 1), (312, -1)], 0⟩,
  -- 273 matrix[678] upper · Q9ProfileRows.exposure_link(true, 14, 1)
  ⟨[(305, 1), (312, -1)], 0⟩,
  -- 274 matrix[679] upper · Q9ProfileRows.exposure_link(true, 14, 3)
  ⟨[(255, 1), (312, -1)], 0⟩,
  -- 275 matrix[680] upper · Q9ProfileRows.exposure_cap(true, 14)
  ⟨[(30, 1), (312, 6)], 14⟩,
  -- 276 matrix[681] upper · Q9ProfileRows.exposure_link(true, 15, 3)
  ⟨[(265, 1), (313, -1)], 0⟩,
  -- 277 matrix[682] upper · Q9ProfileRows.exposure_cap(true, 15)
  ⟨[(31, 1), (313, 6)], 14⟩,
  -- 278 matrix[683] upper · Q9ProfileRows.midpoint_caps.1(1, 11, 9, 3, 1)
  ⟨[(1, 1), (27, 1), (41, 1), (57, 1)], 32⟩,
  -- 279 matrix[685] upper · Q9ProfileRows.midpoint_caps.1(1, 13, 9, 3, 2)
  ⟨[(1, 1), (29, 1), (41, 1), (57, 1)], 32⟩,
  -- 280 matrix[695] upper · Q9ProfileRows.midpoint_caps.2(1, 11, 9, 3, 1)
  ⟨[(1, 2), (9, 2), (11, 2), (17, 2), (25, 2), (27, 2), (33, 1), (41, 1), (43, 1), (49, 1), (57, 1), (59, 1)], 76⟩,
  -- 281 matrix[697] upper · Q9ProfileRows.midpoint_caps.2(1, 13, 9, 3, 2)
  ⟨[(1, 2), (9, 2), (13, 2), (17, 2), (25, 2), (29, 2), (33, 1), (41, 1), (45, 1), (49, 1), (57, 1), (61, 1)], 76⟩,
  -- 282 matrix[699] upper · Q9ProfileRows.midpoint_caps.2(2, 11, 10, 3, 0)
  ⟨[(2, 2), (10, 2), (11, 2), (18, 2), (26, 2), (27, 2), (34, 1), (42, 1), (43, 1), (50, 1), (58, 1), (59, 1)], 76⟩,
  -- 283 matrix[701] upper · Q9ProfileRows.midpoint_caps.2(2, 14, 10, 3, 2)
  ⟨[(2, 2), (10, 2), (14, 2), (18, 2), (26, 2), (30, 2), (34, 1), (42, 1), (46, 1), (50, 1), (58, 1), (62, 1)], 76⟩,
  -- 284 matrix[702] upper · Q9ProfileRows.midpoint_caps.2(2, 14, 6, 2, 3)
  ⟨[(2, 2), (6, 2), (14, 2), (18, 2), (22, 2), (30, 2), (34, 1), (38, 1), (46, 1), (50, 1), (54, 1), (62, 1)], 76⟩,
  -- 285 matrix[703] upper · Q9ProfileRows.midpoint_caps.2(4, 13, 12, 3, 0)
  ⟨[(4, 2), (12, 2), (13, 2), (20, 2), (28, 2), (29, 2), (36, 1), (44, 1), (45, 1), (52, 1), (60, 1), (61, 1)], 76⟩,
  -- 286 matrix[705] upper · Q9ProfileRows.midpoint_caps.2(4, 14, 12, 3, 1)
  ⟨[(4, 2), (12, 2), (14, 2), (20, 2), (28, 2), (30, 2), (36, 1), (44, 1), (46, 1), (52, 1), (60, 1), (62, 1)], 76⟩,
  -- 287 matrix[706] upper · Q9ProfileRows.midpoint_caps.2(4, 14, 6, 1, 3)
  ⟨[(4, 2), (6, 2), (14, 2), (20, 2), (22, 2), (30, 2), (36, 1), (38, 1), (46, 1), (52, 1), (54, 1), (62, 1)], 76⟩,
  -- 288 matrix[718] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 0, 3)
  ⟨[(0, 1), (56, 1)], 16⟩,
  -- 289 matrix[719] upper · Q9ProfileRows.edge_overlap(false, 1, 0)
  ⟨[(1, 1), (32, 1), (100, -1)], 16⟩,
  -- 290 matrix[724] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 1, 1)
  ⟨[(1, 1), (51, 1)], 16⟩,
  -- 291 matrix[727] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 1, 2)
  ⟨[(1, 1), (53, 1)], 16⟩,
  -- 292 matrix[730] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 1, 3)
  ⟨[(1, 1), (57, 1)], 16⟩,
  -- 293 matrix[733] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 2, 0)
  ⟨[(2, 1), (51, 1)], 16⟩,
  -- 294 matrix[734] upper · Q9ProfileRows.edge_overlap(false, 2, 1)
  ⟨[(2, 1), (32, 1), (105, -1)], 16⟩,
  -- 295 matrix[739] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 2, 2)
  ⟨[(2, 1), (54, 1)], 16⟩,
  -- 296 matrix[742] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 2, 3)
  ⟨[(2, 1), (58, 1)], 16⟩,
  -- 297 matrix[757] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 4, 0)
  ⟨[(4, 1), (53, 1)], 16⟩,
  -- 298 matrix[760] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 4, 1)
  ⟨[(4, 1), (54, 1)], 16⟩,
  -- 299 matrix[761] upper · Q9ProfileRows.edge_overlap(false, 4, 2)
  ⟨[(4, 1), (32, 1), (114, -1)], 16⟩,
  -- 300 matrix[766] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 4, 3)
  ⟨[(4, 1), (60, 1)], 16⟩,
  -- 301 matrix[899] upper · Q9ProfileRows.mixed_free_selector(false, 3)
  ⟨[(3, -3), (67, 1), (235, 3)], 0⟩,
  -- 302 matrix[900] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 3)
  ⟨[(51, 1), (226, -9), (227, -9), (228, -9), (229, -9), (230, -9), (231, -8), (232, -8), (233, -7), (234, -3), (235, -3)], 0⟩,
  -- 303 matrix[902] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 3)
  ⟨[(35, 2), (67, -1), (235, 32)], 32⟩,
  -- 304 matrix[903] upper · Q9ProfileRows.mixed_free_selector(false, 5)
  ⟨[(5, -3), (69, 1), (245, 3)], 0⟩,
  -- 305 matrix[904] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 5)
  ⟨[(53, 1), (236, -9), (237, -9), (238, -9), (239, -9), (240, -9), (241, -8), (242, -8), (243, -7), (244, -3), (245, -3)], 0⟩,
  -- 306 matrix[906] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 5)
  ⟨[(37, 2), (69, -1), (245, 32)], 32⟩,
  -- 307 matrix[907] upper · Q9ProfileRows.mixed_free_selector(false, 6)
  ⟨[(6, -3), (70, 1), (255, 3)], 0⟩,
  -- 308 matrix[910] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 6)
  ⟨[(38, 2), (70, -1), (255, 32)], 32⟩,
  -- 309 matrix[911] upper · Q9ProfileRows.mixed_free_selector(false, 7)
  ⟨[(7, -3), (71, 1), (265, 3)], 0⟩,
  -- 310 matrix[915] upper · Q9ProfileRows.mixed_free_selector(false, 8)
  ⟨[(8, -3), (72, 1), (275, 3)], 0⟩,
  -- 311 matrix[916] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 8)
  ⟨[(56, 1), (266, -9), (267, -9), (268, -9), (269, -9), (270, -9), (271, -8), (272, -8), (273, -7), (274, -3), (275, -3)], 0⟩,
  -- 312 matrix[918] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 8)
  ⟨[(40, 2), (72, -1), (275, 32)], 32⟩,
  -- 313 matrix[919] upper · Q9ProfileRows.mixed_free_selector(false, 9)
  ⟨[(9, -3), (73, 1), (285, 3)], 0⟩,
  -- 314 matrix[920] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 9)
  ⟨[(57, 1), (276, -9), (277, -9), (278, -9), (279, -9), (280, -9), (281, -8), (282, -8), (283, -7), (284, -3), (285, -3)], 0⟩,
  -- 315 matrix[923] upper · Q9ProfileRows.mixed_free_selector(false, 10)
  ⟨[(10, -3), (74, 1), (295, 3)], 0⟩,
  -- 316 matrix[924] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 10)
  ⟨[(58, 1), (286, -9), (287, -9), (288, -9), (289, -9), (290, -9), (291, -8), (292, -8), (293, -7), (294, -3), (295, -3)], 0⟩,
  -- 317 matrix[927] upper · Q9ProfileRows.mixed_free_selector(false, 12)
  ⟨[(12, -3), (76, 1), (305, 3)], 0⟩,
  -- 318 matrix[928] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 12)
  ⟨[(60, 1), (296, -9), (297, -9), (298, -9), (299, -9), (300, -9), (301, -8), (302, -8), (303, -7), (304, -3), (305, -3)], 0⟩,
  -- 319 matrix[930] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 12)
  ⟨[(44, 2), (76, -1), (305, 32)], 32⟩,
  -- 320 matrix[931] upper · Q9ProfileRows.opposite_zero_of_mixed_degree_le_two(false, 0)
  ⟨[(48, 1)], 0⟩,
  -- 321 matrix[932] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.1(false, 0, 3)
  ⟨[(0, 5), (64, 1)], 74⟩,
  -- 322 matrix[933] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.2(false, 0, 3)
  ⟨[(0, 2), (32, 1), (48, 2)], 29⟩,
  -- 323 matrix[1074] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 11, 0)
  ⟨[(27, 1), (42, 1)], 16⟩,
  -- 324 matrix[1077] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 11, 1)
  ⟨[(27, 1), (41, 1)], 16⟩,
  -- 325 matrix[1078] upper · Q9ProfileRows.edge_overlap(true, 11, 2)
  ⟨[(27, 1), (63, 1), (206, -1)], 16⟩,
  -- 326 matrix[1083] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 11, 3)
  ⟨[(27, 1), (35, 1)], 16⟩,
  -- 327 matrix[1098] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 13, 0)
  ⟨[(29, 1), (44, 1)], 16⟩,
  -- 328 matrix[1099] upper · Q9ProfileRows.edge_overlap(true, 13, 1)
  ⟨[(29, 1), (63, 1), (213, -1)], 16⟩,
  -- 329 matrix[1104] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 13, 2)
  ⟨[(29, 1), (41, 1)], 16⟩,
  -- 330 matrix[1107] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 13, 3)
  ⟨[(29, 1), (37, 1)], 16⟩,
  -- 331 matrix[1113] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 14, 1)
  ⟨[(30, 1), (44, 1)], 16⟩,
  -- 332 matrix[1116] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 14, 2)
  ⟨[(30, 1), (42, 1)], 16⟩,
  -- 333 matrix[1119] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 14, 3)
  ⟨[(30, 1), (38, 1)], 16⟩,
  -- 334 matrix[1126] upper · Q9ProfileRows.edge_overlap(true, 15, 2)
  ⟨[(31, 1), (59, 1), (222, -1)], 16⟩,
  -- 335 matrix[1131] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 15, 3)
  ⟨[(31, 1), (39, 1)], 16⟩,
  -- 336 matrix[1132] upper · Q9ProfileRows.mixed_free_selector(true, 3)
  ⟨[(19, -3), (83, 1), (230, 3)], 0⟩,
  -- 337 matrix[1133] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 3)
  ⟨[(35, 1), (226, -9), (227, -8), (228, -7), (229, -3), (230, -3), (231, -9), (232, -8), (233, -9), (234, -9), (235, -9)], 0⟩,
  -- 338 matrix[1136] upper · Q9ProfileRows.mixed_free_selector(true, 5)
  ⟨[(21, -3), (85, 1), (240, 3)], 0⟩,
  -- 339 matrix[1137] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 5)
  ⟨[(37, 1), (236, -9), (237, -8), (238, -7), (239, -3), (240, -3), (241, -9), (242, -8), (243, -9), (244, -9), (245, -9)], 0⟩,
  -- 340 matrix[1140] upper · Q9ProfileRows.mixed_free_selector(true, 6)
  ⟨[(22, -3), (86, 1), (250, 3)], 0⟩,
  -- 341 matrix[1141] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 6)
  ⟨[(38, 1), (246, -9), (247, -8), (248, -7), (249, -3), (250, -3), (251, -9), (252, -8), (253, -9), (254, -9), (255, -9)], 0⟩,
  -- 342 matrix[1144] upper · Q9ProfileRows.mixed_free_selector(true, 7)
  ⟨[(23, -3), (87, 1), (260, 3)], 0⟩,
  -- 343 matrix[1145] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 7)
  ⟨[(39, 1), (256, -9), (257, -8), (258, -7), (259, -3), (260, -3), (261, -9), (262, -8), (263, -9), (264, -9), (265, -9)], 0⟩,
  -- 344 matrix[1147] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 7)
  ⟨[(55, 2), (87, -1), (260, 32)], 32⟩,
  -- 345 matrix[1148] upper · Q9ProfileRows.mixed_free_selector(true, 8)
  ⟨[(24, -3), (88, 1), (270, 3)], 0⟩,
  -- 346 matrix[1152] upper · Q9ProfileRows.mixed_free_selector(true, 9)
  ⟨[(25, -3), (89, 1), (280, 3)], 0⟩,
  -- 347 matrix[1156] upper · Q9ProfileRows.mixed_free_selector(true, 10)
  ⟨[(26, -3), (90, 1), (290, 3)], 0⟩,
  -- 348 matrix[1160] upper · Q9ProfileRows.mixed_free_selector(true, 12)
  ⟨[(28, -3), (92, 1), (300, 3)], 0⟩,
  -- 349 matrix[1170] upper · Q9ProfileRows.opposite_zero_of_mixed_degree_le_two(true, 15)
  ⟨[(47, 1)], 0⟩,
  -- 350 matrix[1171] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.1(true, 15, 3)
  ⟨[(31, 5), (95, 1)], 74⟩,
  -- 351 root lower column 3 · Q9ProfileRows.chosen_lower_mixed for .chosen false 3
  ⟨[(3, -1)], -1⟩,
  -- 352 root lower column 5 · Q9ProfileRows.chosen_lower_mixed for .chosen false 5
  ⟨[(5, -1)], -1⟩,
  -- 353 root lower column 7 · Q9ProfileRows.chosen_lower_mixed for .chosen false 7
  ⟨[(7, -1)], -1⟩,
  -- 354 root lower column 24 · Q9ProfileRows.chosen_lower_mixed for .chosen true 8
  ⟨[(24, -1)], -1⟩,
  -- 355 root lower column 25 · Q9ProfileRows.chosen_lower_mixed for .chosen true 9
  ⟨[(25, -1)], -1⟩,
  -- 356 root lower column 26 · Q9ProfileRows.chosen_lower_mixed for .chosen true 10
  ⟨[(26, -1)], -1⟩,
  -- 357 root lower column 28 · Q9ProfileRows.chosen_lower_mixed for .chosen true 12
  ⟨[(28, -1)], -1⟩,
  -- 358 root lower column 43 · Q9ProfileRows.eval_nonneg for .opposite false 11
  ⟨[(43, -1)], 0⟩,
  -- 359 root lower column 45 · Q9ProfileRows.eval_nonneg for .opposite false 13
  ⟨[(45, -1)], 0⟩,
  -- 360 root lower column 46 · Q9ProfileRows.eval_nonneg for .opposite false 14
  ⟨[(46, -1)], 0⟩,
  -- 361 root lower column 47 · Q9ProfileRows.eval_nonneg for .opposite false 15
  ⟨[(47, -1)], 0⟩,
  -- 362 root lower column 48 · Q9ProfileRows.eval_nonneg for .opposite true 0
  ⟨[(48, -1)], 0⟩,
  -- 363 root lower column 49 · Q9ProfileRows.eval_nonneg for .opposite true 1
  ⟨[(49, -1)], 0⟩,
  -- 364 root lower column 50 · Q9ProfileRows.eval_nonneg for .opposite true 2
  ⟨[(50, -1)], 0⟩,
  -- 365 root lower column 52 · Q9ProfileRows.eval_nonneg for .opposite true 4
  ⟨[(52, -1)], 0⟩,
  -- 366 root lower column 75 · Q9ProfileRows.eval_nonneg for .free false 11
  ⟨[(75, -1)], 0⟩,
  -- 367 root lower column 77 · Q9ProfileRows.eval_nonneg for .free false 13
  ⟨[(77, -1)], 0⟩,
  -- 368 root lower column 100 · Q9ProfileRows.eval_nonneg for .edge false 1 0
  ⟨[(100, -1)], 0⟩,
  -- 369 root lower column 105 · Q9ProfileRows.eval_nonneg for .edge false 2 1
  ⟨[(105, -1)], 0⟩,
  -- 370 root lower column 108 · Q9ProfileRows.eval_nonneg for .edge false 3 0
  ⟨[(108, -1)], 0⟩,
  -- 371 root lower column 109 · Q9ProfileRows.eval_nonneg for .edge false 3 1
  ⟨[(109, -1)], 0⟩,
  -- 372 root lower column 111 · Q9ProfileRows.eval_nonneg for .edge false 3 3
  ⟨[(111, -1)], 0⟩,
  -- 373 root lower column 114 · Q9ProfileRows.eval_nonneg for .edge false 4 2
  ⟨[(114, -1)], 0⟩,
  -- 374 root lower column 116 · Q9ProfileRows.eval_nonneg for .edge false 5 0
  ⟨[(116, -1)], 0⟩,
  -- 375 root lower column 118 · Q9ProfileRows.eval_nonneg for .edge false 5 2
  ⟨[(118, -1)], 0⟩,
  -- 376 root lower column 119 · Q9ProfileRows.eval_nonneg for .edge false 5 3
  ⟨[(119, -1)], 0⟩,
  -- 377 root lower column 121 · Q9ProfileRows.eval_nonneg for .edge false 6 1
  ⟨[(121, -1)], 0⟩,
  -- 378 root lower column 122 · Q9ProfileRows.eval_nonneg for .edge false 6 2
  ⟨[(122, -1)], 0⟩,
  -- 379 root lower column 123 · Q9ProfileRows.eval_nonneg for .edge false 6 3
  ⟨[(123, -1)], 0⟩,
  -- 380 root lower column 124 · Q9ProfileRows.eval_nonneg for .edge false 7 0
  ⟨[(124, -1)], 0⟩,
  -- 381 root lower column 125 · Q9ProfileRows.eval_nonneg for .edge false 7 1
  ⟨[(125, -1)], 0⟩,
  -- 382 root lower column 126 · Q9ProfileRows.eval_nonneg for .edge false 7 2
  ⟨[(126, -1)], 0⟩,
  -- 383 root lower column 127 · Q9ProfileRows.eval_nonneg for .edge false 7 3
  ⟨[(127, -1)], 0⟩,
  -- 384 root lower column 128 · Q9ProfileRows.eval_nonneg for .edge false 8 0
  ⟨[(128, -1)], 0⟩,
  -- 385 root lower column 131 · Q9ProfileRows.eval_nonneg for .edge false 8 3
  ⟨[(131, -1)], 0⟩,
  -- 386 root lower column 133 · Q9ProfileRows.eval_nonneg for .edge false 9 1
  ⟨[(133, -1)], 0⟩,
  -- 387 root lower column 134 · Q9ProfileRows.eval_nonneg for .edge false 9 2
  ⟨[(134, -1)], 0⟩,
  -- 388 root lower column 135 · Q9ProfileRows.eval_nonneg for .edge false 9 3
  ⟨[(135, -1)], 0⟩,
  -- 389 root lower column 136 · Q9ProfileRows.eval_nonneg for .edge false 10 0
  ⟨[(136, -1)], 0⟩,
  -- 390 root lower column 138 · Q9ProfileRows.eval_nonneg for .edge false 10 2
  ⟨[(138, -1)], 0⟩,
  -- 391 root lower column 139 · Q9ProfileRows.eval_nonneg for .edge false 10 3
  ⟨[(139, -1)], 0⟩,
  -- 392 root lower column 140 · Q9ProfileRows.eval_nonneg for .edge false 11 0
  ⟨[(140, -1)], 0⟩,
  -- 393 root lower column 141 · Q9ProfileRows.eval_nonneg for .edge false 11 1
  ⟨[(141, -1)], 0⟩,
  -- 394 root lower column 142 · Q9ProfileRows.eval_nonneg for .edge false 11 2
  ⟨[(142, -1)], 0⟩,
  -- 395 root lower column 143 · Q9ProfileRows.eval_nonneg for .edge false 11 3
  ⟨[(143, -1)], 0⟩,
  -- 396 root lower column 144 · Q9ProfileRows.eval_nonneg for .edge false 12 0
  ⟨[(144, -1)], 0⟩,
  -- 397 root lower column 145 · Q9ProfileRows.eval_nonneg for .edge false 12 1
  ⟨[(145, -1)], 0⟩,
  -- 398 root lower column 147 · Q9ProfileRows.eval_nonneg for .edge false 12 3
  ⟨[(147, -1)], 0⟩,
  -- 399 root lower column 148 · Q9ProfileRows.eval_nonneg for .edge false 13 0
  ⟨[(148, -1)], 0⟩,
  -- 400 root lower column 149 · Q9ProfileRows.eval_nonneg for .edge false 13 1
  ⟨[(149, -1)], 0⟩,
  -- 401 root lower column 150 · Q9ProfileRows.eval_nonneg for .edge false 13 2
  ⟨[(150, -1)], 0⟩,
  -- 402 root lower column 151 · Q9ProfileRows.eval_nonneg for .edge false 13 3
  ⟨[(151, -1)], 0⟩,
  -- 403 root lower column 152 · Q9ProfileRows.eval_nonneg for .edge false 14 0
  ⟨[(152, -1)], 0⟩,
  -- 404 root lower column 153 · Q9ProfileRows.eval_nonneg for .edge false 14 1
  ⟨[(153, -1)], 0⟩,
  -- 405 root lower column 154 · Q9ProfileRows.eval_nonneg for .edge false 14 2
  ⟨[(154, -1)], 0⟩,
  -- 406 root lower column 155 · Q9ProfileRows.eval_nonneg for .edge false 14 3
  ⟨[(155, -1)], 0⟩,
  -- 407 root lower column 156 · Q9ProfileRows.eval_nonneg for .edge false 15 0
  ⟨[(156, -1)], 0⟩,
  -- 408 root lower column 158 · Q9ProfileRows.eval_nonneg for .edge false 15 2
  ⟨[(158, -1)], 0⟩,
  -- 409 root lower column 159 · Q9ProfileRows.eval_nonneg for .edge false 15 3
  ⟨[(159, -1)], 0⟩,
  -- 410 root lower column 160 · Q9ProfileRows.eval_nonneg for .edge true 0 0
  ⟨[(160, -1)], 0⟩,
  -- 411 root lower column 161 · Q9ProfileRows.eval_nonneg for .edge true 0 1
  ⟨[(161, -1)], 0⟩,
  -- 412 root lower column 162 · Q9ProfileRows.eval_nonneg for .edge true 0 2
  ⟨[(162, -1)], 0⟩,
  -- 413 root lower column 163 · Q9ProfileRows.eval_nonneg for .edge true 0 3
  ⟨[(163, -1)], 0⟩,
  -- 414 root lower column 164 · Q9ProfileRows.eval_nonneg for .edge true 1 0
  ⟨[(164, -1)], 0⟩,
  -- 415 root lower column 165 · Q9ProfileRows.eval_nonneg for .edge true 1 1
  ⟨[(165, -1)], 0⟩,
  -- 416 root lower column 166 · Q9ProfileRows.eval_nonneg for .edge true 1 2
  ⟨[(166, -1)], 0⟩,
  -- 417 root lower column 167 · Q9ProfileRows.eval_nonneg for .edge true 1 3
  ⟨[(167, -1)], 0⟩,
  -- 418 root lower column 168 · Q9ProfileRows.eval_nonneg for .edge true 2 0
  ⟨[(168, -1)], 0⟩,
  -- 419 root lower column 169 · Q9ProfileRows.eval_nonneg for .edge true 2 1
  ⟨[(169, -1)], 0⟩,
  -- 420 root lower column 170 · Q9ProfileRows.eval_nonneg for .edge true 2 2
  ⟨[(170, -1)], 0⟩,
  -- 421 root lower column 171 · Q9ProfileRows.eval_nonneg for .edge true 2 3
  ⟨[(171, -1)], 0⟩,
  -- 422 root lower column 172 · Q9ProfileRows.eval_nonneg for .edge true 3 0
  ⟨[(172, -1)], 0⟩,
  -- 423 root lower column 173 · Q9ProfileRows.eval_nonneg for .edge true 3 1
  ⟨[(173, -1)], 0⟩,
  -- 424 root lower column 174 · Q9ProfileRows.eval_nonneg for .edge true 3 2
  ⟨[(174, -1)], 0⟩,
  -- 425 root lower column 175 · Q9ProfileRows.eval_nonneg for .edge true 3 3
  ⟨[(175, -1)], 0⟩,
  -- 426 root lower column 176 · Q9ProfileRows.eval_nonneg for .edge true 4 0
  ⟨[(176, -1)], 0⟩,
  -- 427 root lower column 177 · Q9ProfileRows.eval_nonneg for .edge true 4 1
  ⟨[(177, -1)], 0⟩,
  -- 428 root lower column 178 · Q9ProfileRows.eval_nonneg for .edge true 4 2
  ⟨[(178, -1)], 0⟩,
  -- 429 root lower column 179 · Q9ProfileRows.eval_nonneg for .edge true 4 3
  ⟨[(179, -1)], 0⟩,
  -- 430 root lower column 180 · Q9ProfileRows.eval_nonneg for .edge true 5 0
  ⟨[(180, -1)], 0⟩,
  -- 431 root lower column 181 · Q9ProfileRows.eval_nonneg for .edge true 5 1
  ⟨[(181, -1)], 0⟩,
  -- 432 root lower column 182 · Q9ProfileRows.eval_nonneg for .edge true 5 2
  ⟨[(182, -1)], 0⟩,
  -- 433 root lower column 183 · Q9ProfileRows.eval_nonneg for .edge true 5 3
  ⟨[(183, -1)], 0⟩,
  -- 434 root lower column 184 · Q9ProfileRows.eval_nonneg for .edge true 6 0
  ⟨[(184, -1)], 0⟩,
  -- 435 root lower column 185 · Q9ProfileRows.eval_nonneg for .edge true 6 1
  ⟨[(185, -1)], 0⟩,
  -- 436 root lower column 186 · Q9ProfileRows.eval_nonneg for .edge true 6 2
  ⟨[(186, -1)], 0⟩,
  -- 437 root lower column 187 · Q9ProfileRows.eval_nonneg for .edge true 6 3
  ⟨[(187, -1)], 0⟩,
  -- 438 root lower column 188 · Q9ProfileRows.eval_nonneg for .edge true 7 0
  ⟨[(188, -1)], 0⟩,
  -- 439 root lower column 189 · Q9ProfileRows.eval_nonneg for .edge true 7 1
  ⟨[(189, -1)], 0⟩,
  -- 440 root lower column 190 · Q9ProfileRows.eval_nonneg for .edge true 7 2
  ⟨[(190, -1)], 0⟩,
  -- 441 root lower column 191 · Q9ProfileRows.eval_nonneg for .edge true 7 3
  ⟨[(191, -1)], 0⟩,
  -- 442 root lower column 192 · Q9ProfileRows.eval_nonneg for .edge true 8 0
  ⟨[(192, -1)], 0⟩,
  -- 443 root lower column 193 · Q9ProfileRows.eval_nonneg for .edge true 8 1
  ⟨[(193, -1)], 0⟩,
  -- 444 root lower column 194 · Q9ProfileRows.eval_nonneg for .edge true 8 2
  ⟨[(194, -1)], 0⟩,
  -- 445 root lower column 195 · Q9ProfileRows.eval_nonneg for .edge true 8 3
  ⟨[(195, -1)], 0⟩,
  -- 446 root lower column 196 · Q9ProfileRows.eval_nonneg for .edge true 9 0
  ⟨[(196, -1)], 0⟩,
  -- 447 root lower column 197 · Q9ProfileRows.eval_nonneg for .edge true 9 1
  ⟨[(197, -1)], 0⟩,
  -- 448 root lower column 198 · Q9ProfileRows.eval_nonneg for .edge true 9 2
  ⟨[(198, -1)], 0⟩,
  -- 449 root lower column 199 · Q9ProfileRows.eval_nonneg for .edge true 9 3
  ⟨[(199, -1)], 0⟩,
  -- 450 root lower column 200 · Q9ProfileRows.eval_nonneg for .edge true 10 0
  ⟨[(200, -1)], 0⟩,
  -- 451 root lower column 201 · Q9ProfileRows.eval_nonneg for .edge true 10 1
  ⟨[(201, -1)], 0⟩,
  -- 452 root lower column 202 · Q9ProfileRows.eval_nonneg for .edge true 10 2
  ⟨[(202, -1)], 0⟩,
  -- 453 root lower column 203 · Q9ProfileRows.eval_nonneg for .edge true 10 3
  ⟨[(203, -1)], 0⟩,
  -- 454 root lower column 206 · Q9ProfileRows.eval_nonneg for .edge true 11 2
  ⟨[(206, -1)], 0⟩,
  -- 455 root lower column 208 · Q9ProfileRows.eval_nonneg for .edge true 12 0
  ⟨[(208, -1)], 0⟩,
  -- 456 root lower column 209 · Q9ProfileRows.eval_nonneg for .edge true 12 1
  ⟨[(209, -1)], 0⟩,
  -- 457 root lower column 210 · Q9ProfileRows.eval_nonneg for .edge true 12 2
  ⟨[(210, -1)], 0⟩,
  -- 458 root lower column 211 · Q9ProfileRows.eval_nonneg for .edge true 12 3
  ⟨[(211, -1)], 0⟩,
  -- 459 root lower column 213 · Q9ProfileRows.eval_nonneg for .edge true 13 1
  ⟨[(213, -1)], 0⟩,
  -- 460 root lower column 216 · Q9ProfileRows.eval_nonneg for .edge true 14 0
  ⟨[(216, -1)], 0⟩,
  -- 461 root lower column 226 · Q9ProfileRows.eval_nonneg for .mix 3 1 1
  ⟨[(226, -1)], 0⟩,
  -- 462 root lower column 227 · Q9ProfileRows.eval_nonneg for .mix 3 1 2
  ⟨[(227, -1)], 0⟩,
  -- 463 root lower column 228 · Q9ProfileRows.eval_nonneg for .mix 3 1 3
  ⟨[(228, -1)], 0⟩,
  -- 464 root lower column 229 · Q9ProfileRows.eval_nonneg for .mix 3 1 4
  ⟨[(229, -1)], 0⟩,
  -- 465 root lower column 231 · Q9ProfileRows.eval_nonneg for .mix 3 2 1
  ⟨[(231, -1)], 0⟩,
  -- 466 root lower column 232 · Q9ProfileRows.eval_nonneg for .mix 3 2 2
  ⟨[(232, -1)], 0⟩,
  -- 467 root lower column 233 · Q9ProfileRows.eval_nonneg for .mix 3 3 1
  ⟨[(233, -1)], 0⟩,
  -- 468 root lower column 234 · Q9ProfileRows.eval_nonneg for .mix 3 4 1
  ⟨[(234, -1)], 0⟩,
  -- 469 root lower column 235 · Q9ProfileRows.eval_nonneg for .mix 3 5 1
  ⟨[(235, -1)], 0⟩,
  -- 470 root lower column 236 · Q9ProfileRows.eval_nonneg for .mix 5 1 1
  ⟨[(236, -1)], 0⟩,
  -- 471 root lower column 237 · Q9ProfileRows.eval_nonneg for .mix 5 1 2
  ⟨[(237, -1)], 0⟩,
  -- 472 root lower column 238 · Q9ProfileRows.eval_nonneg for .mix 5 1 3
  ⟨[(238, -1)], 0⟩,
  -- 473 root lower column 239 · Q9ProfileRows.eval_nonneg for .mix 5 1 4
  ⟨[(239, -1)], 0⟩,
  -- 474 root lower column 241 · Q9ProfileRows.eval_nonneg for .mix 5 2 1
  ⟨[(241, -1)], 0⟩,
  -- 475 root lower column 242 · Q9ProfileRows.eval_nonneg for .mix 5 2 2
  ⟨[(242, -1)], 0⟩,
  -- 476 root lower column 243 · Q9ProfileRows.eval_nonneg for .mix 5 3 1
  ⟨[(243, -1)], 0⟩,
  -- 477 root lower column 244 · Q9ProfileRows.eval_nonneg for .mix 5 4 1
  ⟨[(244, -1)], 0⟩,
  -- 478 root lower column 245 · Q9ProfileRows.eval_nonneg for .mix 5 5 1
  ⟨[(245, -1)], 0⟩,
  -- 479 root lower column 246 · Q9ProfileRows.eval_nonneg for .mix 6 1 1
  ⟨[(246, -1)], 0⟩,
  -- 480 root lower column 247 · Q9ProfileRows.eval_nonneg for .mix 6 1 2
  ⟨[(247, -1)], 0⟩,
  -- 481 root lower column 248 · Q9ProfileRows.eval_nonneg for .mix 6 1 3
  ⟨[(248, -1)], 0⟩,
  -- 482 root lower column 249 · Q9ProfileRows.eval_nonneg for .mix 6 1 4
  ⟨[(249, -1)], 0⟩,
  -- 483 root lower column 251 · Q9ProfileRows.eval_nonneg for .mix 6 2 1
  ⟨[(251, -1)], 0⟩,
  -- 484 root lower column 252 · Q9ProfileRows.eval_nonneg for .mix 6 2 2
  ⟨[(252, -1)], 0⟩,
  -- 485 root lower column 253 · Q9ProfileRows.eval_nonneg for .mix 6 3 1
  ⟨[(253, -1)], 0⟩,
  -- 486 root lower column 254 · Q9ProfileRows.eval_nonneg for .mix 6 4 1
  ⟨[(254, -1)], 0⟩,
  -- 487 root lower column 255 · Q9ProfileRows.eval_nonneg for .mix 6 5 1
  ⟨[(255, -1)], 0⟩,
  -- 488 root lower column 256 · Q9ProfileRows.eval_nonneg for .mix 7 1 1
  ⟨[(256, -1)], 0⟩,
  -- 489 root lower column 257 · Q9ProfileRows.eval_nonneg for .mix 7 1 2
  ⟨[(257, -1)], 0⟩,
  -- 490 root lower column 258 · Q9ProfileRows.eval_nonneg for .mix 7 1 3
  ⟨[(258, -1)], 0⟩,
  -- 491 root lower column 259 · Q9ProfileRows.eval_nonneg for .mix 7 1 4
  ⟨[(259, -1)], 0⟩,
  -- 492 root lower column 261 · Q9ProfileRows.eval_nonneg for .mix 7 2 1
  ⟨[(261, -1)], 0⟩,
  -- 493 root lower column 262 · Q9ProfileRows.eval_nonneg for .mix 7 2 2
  ⟨[(262, -1)], 0⟩,
  -- 494 root lower column 263 · Q9ProfileRows.eval_nonneg for .mix 7 3 1
  ⟨[(263, -1)], 0⟩,
  -- 495 root lower column 264 · Q9ProfileRows.eval_nonneg for .mix 7 4 1
  ⟨[(264, -1)], 0⟩,
  -- 496 root lower column 266 · Q9ProfileRows.eval_nonneg for .mix 8 1 1
  ⟨[(266, -1)], 0⟩,
  -- 497 root lower column 267 · Q9ProfileRows.eval_nonneg for .mix 8 1 2
  ⟨[(267, -1)], 0⟩,
  -- 498 root lower column 268 · Q9ProfileRows.eval_nonneg for .mix 8 1 3
  ⟨[(268, -1)], 0⟩,
  -- 499 root lower column 269 · Q9ProfileRows.eval_nonneg for .mix 8 1 4
  ⟨[(269, -1)], 0⟩,
  -- 500 root lower column 271 · Q9ProfileRows.eval_nonneg for .mix 8 2 1
  ⟨[(271, -1)], 0⟩,
  -- 501 root lower column 272 · Q9ProfileRows.eval_nonneg for .mix 8 2 2
  ⟨[(272, -1)], 0⟩,
  -- 502 root lower column 273 · Q9ProfileRows.eval_nonneg for .mix 8 3 1
  ⟨[(273, -1)], 0⟩,
  -- 503 root lower column 274 · Q9ProfileRows.eval_nonneg for .mix 8 4 1
  ⟨[(274, -1)], 0⟩,
  -- 504 root lower column 276 · Q9ProfileRows.eval_nonneg for .mix 9 1 1
  ⟨[(276, -1)], 0⟩,
  -- 505 root lower column 277 · Q9ProfileRows.eval_nonneg for .mix 9 1 2
  ⟨[(277, -1)], 0⟩,
  -- 506 root lower column 278 · Q9ProfileRows.eval_nonneg for .mix 9 1 3
  ⟨[(278, -1)], 0⟩,
  -- 507 root lower column 279 · Q9ProfileRows.eval_nonneg for .mix 9 1 4
  ⟨[(279, -1)], 0⟩,
  -- 508 root lower column 281 · Q9ProfileRows.eval_nonneg for .mix 9 2 1
  ⟨[(281, -1)], 0⟩,
  -- 509 root lower column 282 · Q9ProfileRows.eval_nonneg for .mix 9 2 2
  ⟨[(282, -1)], 0⟩,
  -- 510 root lower column 283 · Q9ProfileRows.eval_nonneg for .mix 9 3 1
  ⟨[(283, -1)], 0⟩,
  -- 511 root lower column 284 · Q9ProfileRows.eval_nonneg for .mix 9 4 1
  ⟨[(284, -1)], 0⟩,
  -- 512 root lower column 285 · Q9ProfileRows.eval_nonneg for .mix 9 5 1
  ⟨[(285, -1)], 0⟩,
  -- 513 root lower column 286 · Q9ProfileRows.eval_nonneg for .mix 10 1 1
  ⟨[(286, -1)], 0⟩,
  -- 514 root lower column 287 · Q9ProfileRows.eval_nonneg for .mix 10 1 2
  ⟨[(287, -1)], 0⟩,
  -- 515 root lower column 288 · Q9ProfileRows.eval_nonneg for .mix 10 1 3
  ⟨[(288, -1)], 0⟩,
  -- 516 root lower column 289 · Q9ProfileRows.eval_nonneg for .mix 10 1 4
  ⟨[(289, -1)], 0⟩,
  -- 517 root lower column 291 · Q9ProfileRows.eval_nonneg for .mix 10 2 1
  ⟨[(291, -1)], 0⟩,
  -- 518 root lower column 292 · Q9ProfileRows.eval_nonneg for .mix 10 2 2
  ⟨[(292, -1)], 0⟩,
  -- 519 root lower column 293 · Q9ProfileRows.eval_nonneg for .mix 10 3 1
  ⟨[(293, -1)], 0⟩,
  -- 520 root lower column 294 · Q9ProfileRows.eval_nonneg for .mix 10 4 1
  ⟨[(294, -1)], 0⟩,
  -- 521 root lower column 296 · Q9ProfileRows.eval_nonneg for .mix 12 1 1
  ⟨[(296, -1)], 0⟩,
  -- 522 root lower column 297 · Q9ProfileRows.eval_nonneg for .mix 12 1 2
  ⟨[(297, -1)], 0⟩,
  -- 523 root lower column 298 · Q9ProfileRows.eval_nonneg for .mix 12 1 3
  ⟨[(298, -1)], 0⟩,
  -- 524 root lower column 299 · Q9ProfileRows.eval_nonneg for .mix 12 1 4
  ⟨[(299, -1)], 0⟩,
  -- 525 root lower column 301 · Q9ProfileRows.eval_nonneg for .mix 12 2 1
  ⟨[(301, -1)], 0⟩,
  -- 526 root lower column 302 · Q9ProfileRows.eval_nonneg for .mix 12 2 2
  ⟨[(302, -1)], 0⟩,
  -- 527 root lower column 303 · Q9ProfileRows.eval_nonneg for .mix 12 3 1
  ⟨[(303, -1)], 0⟩,
  -- 528 root lower column 304 · Q9ProfileRows.eval_nonneg for .mix 12 4 1
  ⟨[(304, -1)], 0⟩,
  -- 529 root lower column 305 · Q9ProfileRows.eval_nonneg for .mix 12 5 1
  ⟨[(305, -1)], 0⟩,
  -- 530 root upper column 11 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 11
  ⟨[(11, 1)], 0⟩,
  -- 531 root upper column 12 · Q9ProfileRows.chosen_upper_mixed for .chosen false 12
  ⟨[(12, 1)], 5⟩,
  -- 532 root upper column 13 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 13
  ⟨[(13, 1)], 0⟩,
  -- 533 root upper column 14 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 14
  ⟨[(14, 1)], 0⟩,
  -- 534 root upper column 15 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 15
  ⟨[(15, 1)], 0⟩,
  -- 535 root upper column 16 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 0
  ⟨[(16, 1)], 0⟩,
  -- 536 root upper column 17 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 1
  ⟨[(17, 1)], 0⟩,
  -- 537 root upper column 18 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 2
  ⟨[(18, 1)], 0⟩,
  -- 538 root upper column 20 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 4
  ⟨[(20, 1)], 0⟩,
  -- 539 root upper column 22 · Q9ProfileRows.chosen_upper_mixed for .chosen true 6
  ⟨[(22, 1)], 5⟩
]

private def node21 : Refutation 314 :=
  (.combination [
    (0, 372168), (5, 354648), (8, 48166), (9, 110214), (10, 48166), (12, 456384),
    (13, 110214), (15, 802554), (16, 802554), (17, 709296), (18, 456384), (20, 255042),
    (21, 103845), (27, 11838), (29, 11838), (30, 11838), (34, 23676), (35, 11838),
    (36, 11838), (37, 45040), (38, 45040), (39, 23676), (40, 11838), (41, 11838),
    (42, 45040), (43, 45040), (44, 23676), (45, 33202), (48, 33202), (52, 11838),
    (53, 11838), (54, 45040), (55, 45040), (56, 23676), (57, 33202), (60, 33202),
    (63, 33202), (66, 33202), (69, 33202), (72, 33202), (97, 45040), (108, 45040),
    (114, 45040), (125, 45040), (126, 255042), (127, 127638), (136, 59541), (138, 3907),
    (139, 3907), (141, 3907), (142, 3907), (143, 3907), (149, 42546), (150, 42546),
    (155, 42546), (156, 42546), (158, 39042), (159, 42546), (165, 42546), (166, 42546),
    (168, 39042), (169, 42546), (173, 39042), (174, 42546), (177, 42546), (178, 39042),
    (200, 21234), (201, 21234), (202, 21234), (203, 21234), (205, 4239), (212, 21234),
    (213, 21234), (214, 21234), (215, 21234), (216, 4239), (218, 16995), (219, 16995),
    (220, 16995), (221, 16995), (223, 21234), (224, 21234), (225, 4239), (228, 735),
    (229, 1088499), (230, 59307), (231, 80052), (232, 139359), (233, 139359), (235, 2202237),
    (236, 354648), (237, 382680), (238, 4239), (239, 139359), (241, 2202237), (242, 354648),
    (243, 382680), (244, 4239), (245, 2104740), (246, 354648), (247, 382680), (249, 2194071),
    (250, 354648), (251, 382680), (252, 4239), (253, 2677941), (254, 255042), (255, 255042),
    (256, 127521), (257, 2677941), (258, 255042), (259, 255042), (260, 127521), (261, 2677941),
    (262, 255042), (263, 255042), (264, 127521), (265, 191340), (266, 2677941), (267, 255042),
    (268, 255042), (269, 127521), (270, 191340), (271, 182862), (273, 191340), (275, 112752),
    (276, 112752), (277, 37584), (278, 250938), (280, 41823), (281, 250938), (283, 41823),
    (308, 117), (312, 42585), (316, 38346), (320, 38346), (353, 21195), (356, 3504),
    (357, 90080), (358, 3504), (359, 90080), (360, 3504), (361, 73124), (364, 3504),
    (378, 87495), (379, 87495), (380, 79017), (381, 87495), (383, 7814), (384, 7814),
    (385, 7814), (390, 45040), (391, 45040), (392, 21364), (394, 45040), (395, 45040),
    (396, 21364), (397, 45040), (398, 45040), (399, 21364), (403, 21364), (433, 55634),
    (434, 3907), (437, 59541), (439, 3907), (441, 59541), (442, 39042), (443, 39042),
    (445, 119817), (448, 3907), (449, 59541), (450, 39042), (452, 39042), (453, 119817),
    (455, 39042), (456, 39042), (457, 115578), (461, 123321), (465, 63448), (467, 21234),
    (468, 21234), (469, 59541), (470, 21234), (472, 16995), (473, 59541), (475, 21234),
    (476, 16995), (478, 59541), (480, 4239), (481, 590604), (482, 302243), (483, 13882),
    (485, 240195), (490, 590604), (491, 302243), (492, 13882), (494, 240195), (499, 709296),
    (500, 399740), (501, 90184), (503, 354648), (504, 45092), (508, 1393158), (509, 1014717),
    (510, 636276), (511, 262074), (512, 1042749), (513, 664308), (514, 692340), (515, 346170),
    (516, 255042), (517, 127521), (520, 127521), (524, 255042), (525, 127521), (528, 127521),
    (533, 255042), (534, 127521), (537, 127521), (541, 255042), (542, 127521), (545, 127521),
    (550, 108742), (552, 108742), (553, 117220), (554, 108742), (555, 23910), (556, 200775),
    (557, 200775), (558, 200775)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node21_checked : check (⟨[(250, 1)], 0⟩ :: ⟨[(284, 1)], 0⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(238, 1)], 0⟩ :: ⟨[(224, 1)], 21⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(224, 1)], 22⟩ :: ⟨[(232, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(242, 1)], 0⟩ :: ⟨[(224, 1)], 23⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(243, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: rows) node21 = true :=
  by decide +kernel

private def node22 : Refutation 314 :=
  (.combination [
    (0, 158254388), (1, 24410928), (2, 47932800), (5, 3637194), (15, 6191664), (16, 6191664),
    (17, 7274388), (20, 26754618), (21, 11144688), (25, 148176), (26, 148176), (27, 2829470),
    (29, 296352), (30, 296352), (32, 296352), (33, 296352), (34, 5658940), (35, 296352),
    (36, 296352), (37, 296352), (38, 296352), (39, 5955292), (40, 148176), (41, 148176),
    (43, 296352), (44, 5658940), (46, 148176), (47, 148176), (50, 296352), (51, 2977646),
    (52, 148176), (53, 148176), (55, 296352), (56, 5658940), (58, 148176), (59, 148176),
    (61, 296352), (62, 2977646), (68, 2829470), (75, 2829470), (76, 2829470), (79, 2533118),
    (80, 2533118), (83, 2829470), (86, 2681294), (89, 2681294), (92, 148176), (95, 2533118),
    (96, 2829470), (97, 2533118), (98, 2681294), (101, 2681294), (104, 148176), (106, 2533118),
    (107, 2829470), (108, 2533118), (112, 2829470), (113, 2829470), (114, 2829470), (122, 148176),
    (124, 148176), (125, 2829470), (126, 23037564), (127, 15607980), (128, 559216), (129, 399440),
    (136, 2308412), (137, 1593716), (140, 1034500), (145, 1753492), (147, 1194276), (152, 2025152),
    (154, 1465936), (155, 123484), (158, 1189980), (159, 1749196), (160, 675396), (161, 4296),
    (162, 2025152), (164, 1465936), (165, 123484), (168, 1189980), (169, 1749196), (170, 675396),
    (171, 4296), (173, 1589420), (174, 1349756), (177, 1749196), (178, 1189980), (183, 159776),
    (184, 399440), (191, 559216), (195, 399440), (196, 958656), (200, 559216), (201, 1118432),
    (207, 399440), (208, 958656), (212, 559216), (213, 1118432), (218, 958656), (219, 1517872),
    (223, 1118432), (224, 1358096), (229, 116823740), (231, 12033744), (232, 12033744), (233, 11885568),
    (235, 265303488), (236, 26912448), (237, 29962800), (238, 10360392), (239, 11885568), (241, 265303488),
    (242, 26912448), (243, 29962800), (244, 10360392), (245, 258034810), (246, 26754618), (247, 25899580),
    (248, 11558712), (249, 271476597), (250, 27420789), (251, 28736124), (252, 11737392), (253, 286942866),
    (254, 35243028), (255, 23516892), (256, 8611570), (257, 199175298), (258, 35243028), (259, 23037564),
    (260, 5416050), (261, 300587970), (262, 34798500), (263, 21839244), (264, 8759746), (265, 18963276),
    (266, 300587970), (267, 34798500), (268, 21839244), (269, 8759746), (270, 18963276), (271, 20161596),
    (273, 18084508), (275, 5886720), (276, 5886720), (277, 1962240), (279, 80038944), (280, 13339824),
    (282, 80038944), (283, 13339824), (298, 1597760), (299, 1597760), (308, 1798074), (312, 8674058),
    (316, 1084698), (320, 1084698), (331, 6396656), (332, 296352), (333, 296352), (336, 8639504),
    (338, 8639504), (340, 470736), (345, 798880), (348, 798880), (356, 1118432), (357, 1525176),
    (358, 1118432), (359, 1525176), (360, 319552), (361, 178680), (362, 150324), (364, 150324),
    (365, 319552), (370, 319552), (371, 602358), (372, 602358), (373, 666171), (378, 4692766),
    (379, 4692766), (380, 6187438), (381, 4110350), (386, 148176), (387, 148176), (405, 296352),
    (406, 2384942), (407, 2384942), (409, 2681294), (410, 2533118), (416, 2681294), (417, 2533118),
    (431, 127780), (432, 127780), (433, 4301568), (434, 319552), (435, 4296), (436, 4296),
    (437, 4621120), (439, 990652), (440, 675396), (441, 5292220), (445, 4616824), (447, 675396),
    (448, 990652), (449, 5292220), (453, 4616824), (455, 123484), (456, 123484), (457, 5415704),
    (461, 5415704), (463, 798880), (464, 798880), (465, 1114136), (467, 1118432), (468, 1118432),
    (469, 1114136), (470, 319552), (472, 1118432), (473, 443036), (475, 319552), (476, 1118432),
    (478, 443036), (481, 39295776), (482, 21218544), (483, 3141312), (485, 22743720), (486, 4666488),
    (487, 6191664), (490, 39295776), (491, 21218544), (492, 3141312), (494, 22743720), (495, 4666488),
    (496, 6191664), (499, 30391812), (500, 16229624), (501, 2067436), (503, 15195906), (504, 1033718),
    (508, 39258804), (509, 22260072), (510, 5261340), (512, 23575407), (513, 6576675), (514, 7892010),
    (515, 3946005), (516, 41439492), (517, 26534170), (518, 11628848), (519, 5335096), (520, 21204690),
    (521, 6299368), (522, 969888), (523, 8536624), (524, 59653956), (525, 42032442), (526, 24410928),
    (527, 12205464), (528, 29826978), (529, 12205464), (533, 34798500), (534, 21719002), (535, 8639504),
    (536, 4319752), (537, 17399250), (538, 4319752), (540, 17279008), (541, 34798500), (542, 21719002),
    (543, 8639504), (544, 4319752), (545, 17399250), (546, 4319752), (548, 17279008), (550, 16131576),
    (552, 16131576), (553, 15081432), (554, 11499580), (555, 3751224), (556, 16264296), (557, 17350936),
    (558, 17350936), (559, 2864900)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node22_checked : check (⟨[(250, -1)], -1⟩ :: ⟨[(284, 1)], 0⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(238, 1)], 0⟩ :: ⟨[(224, 1)], 21⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(224, 1)], 22⟩ :: ⟨[(232, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(242, 1)], 0⟩ :: ⟨[(224, 1)], 23⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(243, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: rows) node22 = true :=
  by decide +kernel

private def node20 : Refutation 314 :=
  .split 250 0 node21 node22

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node20_checked : check (⟨[(284, 1)], 0⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(238, 1)], 0⟩ :: ⟨[(224, 1)], 21⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(224, 1)], 22⟩ :: ⟨[(232, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(242, 1)], 0⟩ :: ⟨[(224, 1)], 23⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(243, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: rows) node20 = true :=
  Bool.and_eq_true_iff.mpr ⟨node21_checked, node22_checked⟩

private def node23 : Refutation 314 :=
  (.combination [
    (0, 290196), (2, 22320), (4, 59640), (7, 11814), (8, 23628), (9, 45294),
    (11, 83268), (12, 68268), (14, 232188), (15, 142908), (16, 119280), (17, 150228),
    (19, 64488), (20, 28632), (26, 1465), (28, 2147), (29, 2147), (33, 3612),
    (34, 2147), (35, 2147), (36, 7971), (37, 7971), (38, 3612), (39, 2147),
    (40, 2147), (41, 7971), (42, 7971), (43, 3612), (44, 5824), (47, 5824),
    (51, 2147), (52, 2147), (53, 7971), (54, 7971), (55, 3612), (56, 5824),
    (59, 5824), (62, 5824), (65, 5824), (68, 5824), (71, 5824), (96, 7289),
    (107, 7289), (113, 7289), (124, 7289), (125, 64488), (126, 32244), (135, 9371),
    (137, 943), (138, 943), (140, 943), (141, 943), (142, 943), (148, 7200),
    (149, 7200), (154, 7200), (155, 7200), (157, 6684), (158, 7200), (164, 7200),
    (165, 7200), (167, 6684), (168, 7200), (172, 6684), (173, 7200), (176, 7200),
    (177, 6684), (199, 2687), (200, 2687), (201, 2687), (202, 2687), (204, 516),
    (211, 2687), (212, 2687), (213, 2687), (214, 2687), (215, 516), (217, 2687),
    (218, 2687), (219, 2687), (220, 2687), (221, 516), (222, 2687), (223, 2687),
    (228, 280825), (229, 12099), (230, 22974), (231, 35073), (232, 27843), (234, 596898),
    (235, 81960), (236, 86088), (237, 11160), (238, 26181), (240, 507618), (241, 81960),
    (242, 86088), (244, 386166), (245, 59640), (246, 63768), (248, 596328), (249, 81960),
    (250, 86088), (251, 11160), (252, 677124), (253, 64488), (254, 64488), (255, 32244),
    (256, 725490), (257, 64488), (258, 64488), (260, 572922), (261, 54564), (262, 54564),
    (263, 27282), (264, 40305), (265, 677124), (266, 64488), (267, 64488), (268, 32244),
    (269, 40305), (270, 24183), (272, 24183), (273, 16122), (275, 70884), (276, 11814),
    (277, 62220), (279, 10370), (280, 13656), (281, 38592), (282, 8708), (302, 4962),
    (303, 2268), (306, 8892), (310, 11160), (315, 5374), (319, 5374), (333, 37618),
    (343, 16122), (348, 16122), (355, 516), (356, 15942), (357, 516), (358, 27102),
    (359, 516), (360, 15942), (363, 516), (377, 11673), (378, 11673), (379, 11673),
    (380, 11673), (382, 1886), (383, 1886), (384, 1886), (389, 7971), (390, 7971),
    (391, 4359), (393, 7971), (394, 7971), (395, 4359), (396, 7971), (397, 7971),
    (398, 4359), (402, 4359), (404, 682), (407, 682), (410, 682), (417, 682),
    (432, 8428), (433, 943), (436, 9371), (438, 943), (440, 9371), (441, 6684),
    (442, 6684), (444, 18742), (447, 943), (448, 9371), (449, 6684), (451, 6684),
    (452, 18742), (454, 6684), (455, 6684), (456, 18742), (460, 19258), (464, 10314),
    (466, 2687), (467, 2687), (468, 9371), (469, 2687), (471, 2687), (472, 9371),
    (474, 2687), (475, 2687), (477, 9371), (480, 117972), (481, 58986), (484, 47172),
    (489, 95652), (490, 36666), (493, 13692), (498, 119280), (499, 71454), (500, 23628),
    (501, 23628), (502, 59640), (503, 11814), (507, 260880), (508, 185952), (509, 111024),
    (510, 47256), (511, 190080), (512, 115152), (513, 119280), (514, 59640), (515, 64488),
    (516, 32244), (519, 32244), (523, 257952), (524, 193464), (525, 128976), (526, 64488),
    (527, 231082), (528, 166594), (529, 204212), (531, 225708), (532, 54564), (533, 27282),
    (536, 27282), (540, 64488), (541, 32244), (544, 32244), (549, 31472), (551, 31472),
    (552, 15350), (553, 15350), (554, 3612), (555, 43815), (556, 36585), (557, 34923)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node23_checked : check (⟨[(284, -1)], -1⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(238, 1)], 0⟩ :: ⟨[(224, 1)], 21⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(224, 1)], 22⟩ :: ⟨[(232, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(242, 1)], 0⟩ :: ⟨[(224, 1)], 23⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(243, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: rows) node23 = true :=
  by decide +kernel

private def node19 : Refutation 314 :=
  .split 284 0 node20 node23

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node19_checked : check (⟨[(285, 1)], 0⟩ :: ⟨[(238, 1)], 0⟩ :: ⟨[(224, 1)], 21⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(224, 1)], 22⟩ :: ⟨[(232, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(242, 1)], 0⟩ :: ⟨[(224, 1)], 23⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(243, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: rows) node19 = true :=
  Bool.and_eq_true_iff.mpr ⟨node20_checked, node23_checked⟩

private def node24 : Refutation 314 :=
  (.combination [
    (0, 342828), (1, 25917), (3, 46353), (6, 10218), (7, 20436), (8, 48630),
    (10, 66789), (11, 71343), (13, 214029), (14, 113142), (15, 92706), (16, 142686),
    (18, 57138), (19, 26700), (25, 427), (27, 1442), (28, 1442), (32, 1869),
    (33, 1442), (34, 1442), (35, 6177), (36, 6177), (37, 1869), (38, 1442),
    (39, 1442), (40, 6177), (41, 6177), (42, 1869), (43, 4735), (46, 4735),
    (50, 1442), (51, 1442), (52, 6177), (53, 6177), (54, 1869), (55, 4735),
    (58, 4735), (61, 4735), (64, 4735), (67, 4735), (70, 4735), (95, 5162),
    (106, 5162), (112, 5162), (123, 5162), (124, 57138), (125, 28569), (134, 5180),
    (136, 819), (137, 819), (139, 819), (140, 819), (141, 819), (147, 5447),
    (148, 5447), (153, 5447), (154, 5447), (156, 5180), (157, 5447), (163, 5447),
    (164, 5447), (166, 5180), (167, 5447), (171, 5180), (172, 5447), (175, 5447),
    (176, 5180), (203, 267), (214, 267), (220, 267), (227, 251941), (228, 9240),
    (229, 21786), (230, 31026), (231, 14952), (233, 540693), (234, 71343), (235, 73479),
    (236, 12495), (237, 18531), (239, 439806), (240, 71343), (241, 73479), (243, 298734),
    (244, 46353), (245, 48489), (247, 542649), (248, 71343), (249, 73479), (250, 12495),
    (251, 599949), (252, 57138), (253, 57138), (254, 28569), (255, 599949), (256, 57138),
    (257, 57138), (258, 28569), (259, 262395), (260, 24990), (261, 24990), (262, 12495),
    (263, 28569), (264, 599949), (265, 57138), (266, 57138), (267, 28569), (268, 28569),
    (272, 28569), (273, 12489), (274, 43257), (275, 9291), (276, 34272), (278, 5712),
    (279, 29421), (280, 26325), (281, 9291), (282, 171414), (285, 28569), (286, 171414),
    (289, 28569), (301, 16074), (305, 12495), (309, 12495), (354, 267), (355, 12354),
    (356, 267), (357, 24849), (358, 267), (359, 12354), (362, 267), (376, 1869),
    (377, 1869), (378, 1869), (379, 1869), (381, 1638), (382, 1638), (383, 1638),
    (388, 6177), (389, 6177), (390, 4308), (392, 6177), (393, 6177), (394, 4308),
    (395, 6177), (396, 6177), (397, 4308), (401, 4308), (403, 1015), (406, 1015),
    (409, 1015), (416, 1015), (431, 4361), (432, 819), (435, 5180), (437, 819),
    (439, 5180), (440, 5180), (441, 5180), (443, 10360), (446, 819), (447, 5180),
    (448, 5180), (450, 5180), (451, 10360), (453, 5180), (454, 5180), (455, 10360),
    (459, 10627), (463, 5999), (467, 5180), (471, 5180), (476, 5180), (479, 97260),
    (480, 48630), (482, 927), (483, 38412), (488, 71343), (489, 22713), (497, 92706),
    (498, 56571), (499, 20436), (500, 21363), (501, 46353), (502, 10218), (506, 210402),
    (507, 149418), (508, 88434), (509, 39945), (510, 151554), (511, 90570), (512, 92706),
    (513, 46353), (514, 57138), (515, 28569), (518, 28569), (522, 57138), (523, 28569),
    (526, 28569), (531, 24990), (532, 12495), (535, 12495), (539, 57138), (540, 28569),
    (543, 28569), (548, 33731), (550, 33731), (551, 5162), (552, 5162), (553, 1869),
    (554, 37006), (555, 20932), (556, 24511)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node24_checked : check (⟨[(285, -1)], -1⟩ :: ⟨[(238, 1)], 0⟩ :: ⟨[(224, 1)], 21⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(224, 1)], 22⟩ :: ⟨[(232, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(242, 1)], 0⟩ :: ⟨[(224, 1)], 23⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(243, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: rows) node24 = true :=
  by decide +kernel

private def node18 : Refutation 314 :=
  .split 285 0 node19 node24

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node18_checked : check (⟨[(238, 1)], 0⟩ :: ⟨[(224, 1)], 21⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(224, 1)], 22⟩ :: ⟨[(232, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(242, 1)], 0⟩ :: ⟨[(224, 1)], 23⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(243, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: rows) node18 = true :=
  Bool.and_eq_true_iff.mpr ⟨node19_checked, node24_checked⟩

private def node25 : Refutation 314 :=
  (.combination [
    (0, 48792), (2, 21984), (5, 702), (6, 3792), (9, 25776), (12, 28746),
    (13, 47760), (14, 43968), (15, 6762), (17, 15396), (18, 6588), (24, 555),
    (26, 555), (27, 555), (31, 1110), (32, 555), (33, 555), (34, 2751),
    (35, 7017), (36, 1110), (37, 555), (38, 555), (39, 2751), (40, 2751),
    (41, 1110), (42, 2196), (45, 2196), (49, 555), (50, 555), (51, 7017),
    (52, 2751), (53, 1110), (54, 2196), (57, 6462), (60, 2196), (63, 2196),
    (66, 2196), (69, 2196), (71, 4266), (94, 2751), (105, 7017), (111, 2751),
    (122, 2751), (123, 15396), (124, 7698), (133, 2775), (135, 185), (136, 185),
    (138, 185), (139, 185), (140, 185), (146, 3000), (147, 3000), (152, 3000),
    (153, 3000), (155, 3000), (156, 3000), (162, 3000), (163, 3000), (165, 3000),
    (166, 3000), (170, 3000), (171, 3000), (174, 3000), (175, 3000), (197, 1077),
    (198, 1077), (199, 1077), (200, 1077), (202, 1302), (209, 1077), (210, 1077),
    (211, 1077), (212, 1077), (213, 1302), (215, 1077), (216, 1077), (217, 1077),
    (218, 1077), (219, 1302), (220, 1077), (221, 1077), (225, 1302), (226, 66507),
    (227, 2775), (228, 5478), (229, 7017), (230, 7017), (232, 136074), (233, 21984),
    (234, 24396), (236, 8253), (238, 156762), (239, 34782), (240, 24396), (242, 139866),
    (243, 21984), (244, 24396), (246, 148230), (247, 26250), (248, 24396), (250, 161658),
    (251, 15396), (252, 15396), (253, 7698), (254, 135702), (255, 12924), (256, 12924),
    (257, 6462), (258, 135702), (259, 12924), (260, 12924), (261, 6462), (262, 9693),
    (263, 161658), (264, 15396), (265, 15396), (266, 7698), (267, 10929), (268, 9693),
    (270, 10929), (272, 12528), (274, 2088), (275, 11868), (276, 660), (277, 2088),
    (279, 19944), (280, 3324), (293, 7416), (294, 1236), (297, 1236), (300, 1236),
    (309, 2154), (313, 2154), (317, 2154), (321, 4266), (347, 1236), (354, 5502),
    (358, 5502), (375, 4341), (376, 4341), (377, 4341), (378, 4341), (380, 370),
    (381, 370), (382, 370), (387, 2751), (388, 2751), (389, 1641), (391, 2751),
    (392, 2751), (393, 1641), (394, 2751), (395, 2751), (396, 1641), (400, 1641),
    (430, 2590), (431, 185), (434, 2775), (436, 185), (438, 2775), (439, 3000),
    (440, 3000), (442, 6852), (445, 185), (446, 2775), (447, 3000), (449, 3000),
    (450, 6852), (452, 3000), (453, 3000), (454, 6852), (458, 6852), (462, 2960),
    (464, 1077), (465, 1077), (466, 2775), (467, 1077), (469, 1077), (470, 2775),
    (472, 1077), (473, 1077), (475, 2775), (478, 40176), (479, 21282), (480, 2388),
    (482, 18192), (487, 97584), (488, 73188), (490, 24396), (491, 62802), (492, 38406),
    (493, 28020), (496, 43968), (497, 25074), (498, 6180), (499, 3792), (500, 21984),
    (501, 3090), (505, 97584), (506, 73188), (507, 48792), (508, 24396), (509, 71334),
    (510, 46938), (511, 45084), (512, 18834), (513, 15396), (514, 7698), (517, 7698),
    (521, 12924), (522, 6462), (525, 6462), (530, 12924), (531, 6462), (534, 6462),
    (538, 15396), (539, 7698), (542, 7698), (547, 5982), (549, 11484), (550, 5982),
    (551, 7218), (552, 1110), (553, 11907), (554, 11907), (555, 13143)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node25_checked : check (⟨[(238, -1)], -1⟩ :: ⟨[(224, 1)], 21⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(224, 1)], 22⟩ :: ⟨[(232, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(242, 1)], 0⟩ :: ⟨[(224, 1)], 23⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(243, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: rows) node25 = true :=
  by decide +kernel

private def node17 : Refutation 314 :=
  .split 238 0 node18 node25

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node17_checked : check (⟨[(224, 1)], 21⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(224, 1)], 22⟩ :: ⟨[(232, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(242, 1)], 0⟩ :: ⟨[(224, 1)], 23⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(243, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: rows) node17 = true :=
  Bool.and_eq_true_iff.mpr ⟨node18_checked, node25_checked⟩

private def node26 : Refutation 314 :=
  (.combination [
    (0, 3841), (1, 6630), (4, 3168), (5, 6336), (6, 3168), (8, 12966),
    (9, 6336), (11, 19596), (12, 19596), (13, 13260), (14, 12966), (16, 4980),
    (17, 1650), (24, 449), (25, 449), (26, 449), (31, 449), (32, 449),
    (33, 999), (34, 999), (36, 449), (37, 449), (38, 999), (39, 999),
    (41, 550), (44, 550), (48, 449), (49, 449), (50, 999), (51, 999),
    (53, 550), (56, 550), (59, 550), (62, 550), (65, 550), (68, 550),
    (93, 101), (104, 101), (110, 101), (121, 101), (122, 3930), (123, 1530),
    (132, 780), (134, 99), (135, 99), (137, 99), (138, 99), (139, 99),
    (145, 510), (146, 510), (151, 510), (152, 510), (154, 510), (155, 510),
    (161, 510), (162, 510), (164, 510), (165, 510), (169, 510), (170, 510),
    (173, 510), (174, 510), (196, 270), (197, 270), (198, 270), (199, 270),
    (208, 270), (209, 270), (210, 270), (211, 270), (214, 270), (215, 270),
    (216, 270), (217, 270), (219, 270), (220, 270), (225, 15600), (226, 2361),
    (227, 636), (228, 2361), (229, 2849), (231, 36996), (232, 6630), (233, 5460),
    (235, 2849), (237, 36996), (238, 6630), (239, 5460), (241, 38220), (242, 6630),
    (243, 5460), (245, 33930), (246, 6630), (247, 5460), (249, 42105), (250, 5160),
    (251, 4635), (252, 1530), (253, 29904), (254, 3708), (255, 2658), (256, 1014),
    (257, 40152), (258, 4684), (259, 3634), (260, 1502), (261, 1840), (262, 40152),
    (263, 4684), (264, 3634), (265, 1502), (266, 1908), (267, 2340), (269, 2340),
    (274, 2928), (276, 488), (277, 2928), (279, 488), (281, 1680), (283, 280),
    (284, 1680), (285, 408), (287, 348), (289, 1272), (291, 212), (292, 4680),
    (293, 780), (296, 352), (297, 284), (298, 148), (301, 148), (326, 60),
    (328, 60), (330, 420), (332, 420), (334, 420), (349, 568), (353, 1998),
    (355, 1998), (357, 1430), (370, 705), (374, 690), (375, 690), (376, 690),
    (377, 690), (378, 1170), (379, 1368), (380, 1368), (381, 1368), (386, 999),
    (387, 999), (388, 999), (390, 999), (391, 999), (392, 999), (393, 999),
    (394, 999), (395, 999), (399, 999), (401, 898), (404, 898), (407, 898),
    (414, 898), (429, 681), (430, 99), (433, 780), (435, 99), (437, 780),
    (438, 510), (439, 510), (441, 1560), (444, 99), (445, 780), (446, 510),
    (448, 510), (449, 1560), (451, 510), (452, 510), (453, 1560), (457, 1560),
    (461, 879), (463, 270), (464, 270), (465, 780), (466, 270), (468, 270),
    (469, 780), (471, 270), (472, 270), (474, 780), (477, 6924), (478, 3462),
    (480, 2532), (481, 294), (486, 6924), (487, 3462), (489, 2532), (490, 294),
    (495, 13260), (496, 9230), (497, 5200), (498, 5460), (499, 6630), (500, 2600),
    (504, 21840), (505, 16380), (506, 10920), (507, 5460), (508, 15210), (509, 9750),
    (510, 8580), (511, 1950), (512, 9360), (513, 6255), (514, 3150), (515, 1575),
    (516, 5730), (517, 2625), (518, 2100), (520, 4548), (521, 2904), (522, 1260),
    (523, 630), (524, 2274), (525, 630), (529, 5524), (530, 3392), (531, 1260),
    (532, 630), (533, 2762), (534, 630), (537, 5524), (538, 3392), (539, 1260),
    (540, 630), (541, 2762), (542, 630), (546, 2241), (548, 2309), (549, 2741),
    (550, 2741), (552, 1317), (553, 1805), (554, 1805)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node26_checked : check (⟨[(224, -1)], -22⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(224, 1)], 22⟩ :: ⟨[(232, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(242, 1)], 0⟩ :: ⟨[(224, 1)], 23⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(243, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: rows) node26 = true :=
  by decide +kernel

private def node16 : Refutation 314 :=
  .split 224 21 node17 node26

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node16_checked : check (⟨[(254, 1)], 0⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(224, 1)], 22⟩ :: ⟨[(232, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(242, 1)], 0⟩ :: ⟨[(224, 1)], 23⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(243, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: rows) node16 = true :=
  Bool.and_eq_true_iff.mpr ⟨node17_checked, node26_checked⟩

private def node27 : Refutation 314 :=
  (.combination [
    (0, 33345678), (3, 3033030), (4, 6066060), (5, 3033030), (7, 19719252), (8, 6066060),
    (10, 33372444), (11, 33372444), (13, 19719252), (15, 9944004), (16, 4154874), (22, 310788),
    (24, 310788), (25, 310788), (29, 621576), (30, 310788), (31, 310788), (32, 1547184),
    (33, 1547184), (34, 621576), (35, 310788), (36, 310788), (37, 1547184), (39, 621576),
    (40, 1236396), (43, 1236396), (47, 310788), (48, 310788), (49, 1547184), (51, 621576),
    (52, 1236396), (55, 1236396), (59, 310788), (60, 310788), (62, 1547184), (63, 621576),
    (64, 1236396), (67, 1236396), (92, 1547184), (103, 1547184), (120, 1547184), (121, 9863688),
    (122, 4748514), (125, 654978), (131, 574206), (133, 112908), (134, 112908), (137, 112908),
    (138, 112908), (144, 1432176), (145, 1432176), (150, 777198), (151, 2087154), (153, 1368798),
    (154, 1432176), (160, 777198), (161, 2087154), (163, 1368798), (164, 1432176), (168, 713820),
    (169, 2087154), (172, 1432176), (173, 1368798), (185, 103596), (186, 60140), (195, 682914),
    (196, 682914), (197, 27936), (198, 622774), (200, 1540884), (207, 682914), (208, 682914),
    (209, 27936), (210, 622774), (211, 1540884), (217, 1512948), (218, 682914), (219, 682914),
    (220, 27936), (223, 1477506), (224, 42607422), (225, 1162836), (226, 3924402), (227, 3158946),
    (228, 5087238), (230, 80914218), (231, 13653192), (232, 14160216), (234, 5087238), (236, 80914218),
    (237, 13653192), (238, 14160216), (240, 85517388), (241, 9011640), (242, 16125150), (244, 100362006),
    (245, 13653192), (246, 14160216), (247, 1992870), (248, 102040974), (249, 9985908), (250, 9863688),
    (251, 4748514), (252, 62483862), (253, 6087420), (254, 5826684), (255, 2848158), (256, 102250494),
    (257, 9944004), (258, 9863688), (259, 4776450), (260, 5833110), (261, 102250494), (262, 9944004),
    (263, 9863688), (264, 4776450), (265, 5833110), (266, 4776450), (268, 5779566), (269, 1017690),
    (273, 13970082), (275, 2328347), (276, 13970082), (278, 2328347), (280, 321264), (282, 53544),
    (284, 321264), (286, 53544), (295, 964146), (296, 964146), (305, 396815), (306, 396815),
    (307, 1202480), (308, 1596055), (312, 1596055), (325, 13968), (327, 13968), (329, 195552),
    (348, 5087238), (351, 63378), (352, 3540054), (353, 63378), (354, 3540054), (355, 1373334),
    (359, 63378), (361, 43456), (373, 2642382), (374, 2642382), (376, 2642382), (378, 338724),
    (379, 225816), (380, 225816), (385, 1547184), (386, 1547184), (387, 925608), (389, 1547184),
    (390, 1547184), (391, 925608), (395, 1547184), (398, 925608), (425, 542070), (428, 461298),
    (429, 767886), (432, 634346), (434, 112908), (436, 574206), (437, 2023776), (438, 1368798),
    (440, 2625918), (443, 112908), (444, 574206), (445, 2023776), (447, 1368798), (448, 2625918),
    (450, 713820), (451, 713820), (452, 1288026), (456, 2689296), (457, 715118), (460, 687114),
    (461, 551382), (462, 579318), (463, 579318), (464, 470610), (465, 1337892), (468, 574206),
    (470, 1337892), (473, 574206), (475, 1337892), (476, 21240324), (477, 10620162), (480, 7587132),
    (485, 21240324), (486, 10620162), (489, 7587132), (494, 60380598), (495, 44255448), (496, 28130298),
    (497, 12005148), (498, 51368958), (499, 35243808), (500, 42357318), (502, 24334038), (503, 42655548),
    (504, 30488202), (505, 18320856), (506, 8146380), (507, 30995226), (508, 18827880), (509, 19334904),
    (510, 9667452), (511, 10963668), (512, 5848494), (513, 733320), (514, 366660), (515, 5726274),
    (516, 611100), (517, 488880), (519, 6087420), (520, 3108894), (521, 130368), (523, 3043710),
    (524, 65184), (526, 391104), (528, 10796052), (529, 5708814), (530, 621576), (531, 310788),
    (532, 5628498), (533, 541260), (534, 460944), (535, 69840), (536, 10796052), (537, 5708814),
    (538, 621576), (539, 310788), (540, 5628498), (541, 541260), (542, 460944), (543, 69840),
    (545, 3729786), (547, 3729786), (548, 5167554), (549, 3676242), (550, 513324), (551, 5712510),
    (552, 7640802), (553, 7640802)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node27_checked : check (⟨[(254, -1)], -1⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(224, 1)], 22⟩ :: ⟨[(232, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(242, 1)], 0⟩ :: ⟨[(224, 1)], 23⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(243, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: rows) node27 = true :=
  by decide +kernel

private def node15 : Refutation 314 :=
  .split 254 0 node16 node27

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node15_checked : check (⟨[(304, 1)], 0⟩ :: ⟨[(224, 1)], 22⟩ :: ⟨[(232, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(242, 1)], 0⟩ :: ⟨[(224, 1)], 23⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(243, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: rows) node15 = true :=
  Bool.and_eq_true_iff.mpr ⟨node16_checked, node27_checked⟩

private def node28 : Refutation 314 :=
  (.combination [
    (0, 11400), (2, 747), (3, 1494), (4, 1011), (6, 4482), (7, 2022),
    (9, 9054), (10, 7470), (11, 2394), (12, 5538), (14, 2562), (15, 1125),
    (21, 54), (23, 102), (24, 102), (28, 156), (29, 102), (30, 102),
    (31, 420), (32, 420), (33, 156), (34, 102), (35, 102), (36, 420),
    (37, 264), (38, 156), (39, 318), (42, 318), (46, 102), (47, 102),
    (48, 420), (49, 264), (50, 156), (51, 318), (54, 318), (57, 162),
    (60, 162), (61, 156), (63, 318), (66, 318), (91, 372), (102, 372),
    (108, 216), (119, 372), (120, 2562), (121, 1281), (130, 414), (132, 50),
    (133, 50), (135, 50), (136, 50), (137, 50), (143, 318), (144, 318),
    (149, 318), (150, 318), (152, 318), (153, 318), (159, 318), (160, 318),
    (162, 318), (163, 318), (167, 318), (168, 318), (171, 318), (172, 318),
    (194, 96), (195, 96), (196, 96), (197, 96), (206, 96), (207, 96),
    (208, 96), (209, 96), (212, 96), (213, 96), (214, 96), (215, 96),
    (217, 96), (218, 96), (223, 11115), (224, 606), (225, 825), (226, 798),
    (227, 1359), (229, 22725), (230, 3516), (231, 3516), (232, 264), (233, 1431),
    (235, 21141), (236, 3516), (237, 3516), (239, 25704), (240, 3048), (241, 3516),
    (242, 327), (243, 24039), (244, 3516), (245, 3516), (246, 327), (247, 26901),
    (248, 2562), (249, 2562), (250, 1281), (251, 13608), (252, 1296), (253, 1296),
    (254, 648), (255, 25389), (256, 2418), (257, 2418), (258, 1209), (259, 864),
    (260, 28629), (261, 2562), (262, 2562), (264, 1569), (265, 1569), (267, 864),
    (268, 705), (272, 2988), (274, 498), (275, 2988), (277, 498), (294, 633),
    (296, 72), (306, 192), (307, 63), (310, 192), (311, 327), (332, 1473),
    (341, 705), (345, 576), (347, 129), (351, 747), (353, 1011), (355, 711),
    (372, 444), (373, 444), (374, 444), (375, 444), (377, 100), (378, 100),
    (379, 100), (384, 420), (385, 420), (386, 264), (388, 420), (389, 420),
    (390, 264), (391, 264), (392, 264), (393, 108), (394, 156), (397, 264),
    (399, 48), (402, 48), (405, 48), (412, 48), (427, 364), (428, 50),
    (431, 414), (433, 50), (435, 414), (436, 318), (437, 318), (439, 828),
    (442, 50), (443, 414), (444, 318), (446, 318), (447, 828), (449, 318),
    (450, 318), (451, 828), (455, 828), (459, 464), (461, 96), (462, 96),
    (463, 414), (464, 96), (466, 96), (467, 414), (469, 96), (470, 96),
    (472, 414), (475, 5010), (476, 2505), (479, 1758), (484, 5010), (485, 2505),
    (487, 528), (488, 1494), (493, 7836), (494, 5358), (495, 2880), (496, 2862),
    (497, 5115), (498, 2637), (499, 2394), (502, 12102), (503, 8913), (504, 5724),
    (505, 2862), (506, 8913), (507, 5724), (508, 5724), (509, 2862), (510, 2562),
    (511, 1281), (514, 1281), (518, 1296), (519, 648), (522, 648), (527, 2418),
    (528, 1209), (531, 1209), (535, 10248), (536, 7686), (537, 5124), (538, 2562),
    (539, 9159), (540, 6597), (541, 8070), (543, 8838), (544, 660), (546, 1365),
    (547, 1209), (548, 660), (549, 156), (550, 1134), (551, 1695), (552, 1767)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node28_checked : check (⟨[(304, -1)], -1⟩ :: ⟨[(224, 1)], 22⟩ :: ⟨[(232, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(242, 1)], 0⟩ :: ⟨[(224, 1)], 23⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(243, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: rows) node28 = true :=
  by decide +kernel

private def node14 : Refutation 314 :=
  .split 304 0 node15 node28

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node14_checked : check (⟨[(224, 1)], 22⟩ :: ⟨[(232, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(242, 1)], 0⟩ :: ⟨[(224, 1)], 23⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(243, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: rows) node14 = true :=
  Bool.and_eq_true_iff.mpr ⟨node15_checked, node28_checked⟩

private def node29 : Refutation 314 :=
  (.combination [
    (0, 60198575), (1, 52003728), (2, 104007456), (3, 52003728), (5, 208014912), (6, 104007456),
    (8, 312022368), (9, 312022368), (10, 73671948), (11, 208014912), (13, 68045208), (14, 25850412),
    (21, 6069434), (22, 6069434), (23, 6069434), (28, 6069434), (29, 6069434), (30, 18056850),
    (31, 18056850), (33, 6069434), (34, 6069434), (35, 18056850), (36, 7945014), (38, 11987416),
    (41, 11987416), (45, 6069434), (46, 6069434), (47, 18056850), (48, 7945014), (50, 11987416),
    (53, 11987416), (56, 1875580), (59, 1875580), (60, 10111836), (62, 11987416), (65, 11987416),
    (90, 5917982), (101, 5917982), (118, 5917982), (119, 49282818), (120, 24682956), (122, 266850),
    (129, 6745321), (134, 266850), (141, 266850), (142, 9574258), (143, 9574258), (148, 9841108),
    (149, 9147298), (151, 9574258), (152, 9574258), (158, 9841108), (159, 9147298), (161, 9574258),
    (162, 9574258), (166, 9147298), (167, 9147298), (168, 693810), (170, 9574258), (171, 9574258),
    (179, 533700), (182, 266850), (185, 266850), (193, 1210881), (194, 1210881), (195, 1477731),
    (196, 1477731), (198, 4039818), (205, 1210881), (206, 1210881), (207, 1477731), (208, 1477731),
    (209, 4039818), (211, 356961), (212, 356961), (213, 356961), (214, 356961), (215, 2758938),
    (216, 1210881), (217, 1210881), (218, 1120770), (221, 4039818), (222, 215418851), (223, 38280522),
    (224, 5501148), (225, 44058714), (226, 44058714), (228, 520037280), (229, 104007456), (230, 78005592),
    (232, 44058714), (234, 520037280), (235, 104007456), (236, 78005592), (238, 505093680), (239, 73671948),
    (240, 77418522), (242, 494035416), (243, 104007456), (244, 78005592), (246, 615386856), (247, 69796392),
    (248, 64688772), (249, 24682956), (250, 560002860), (251, 68045208), (252, 50083368), (253, 19653132),
    (254, 553118130), (255, 68045208), (256, 49282818), (257, 19012692), (258, 28315599), (259, 553118130),
    (260, 68045208), (261, 49282818), (262, 19012692), (263, 28315599), (264, 26874609), (266, 28315599),
    (268, 17334576), (269, 17334576), (270, 5778192), (271, 34669152), (273, 5778192), (274, 34669152),
    (276, 5778192), (278, 30019824), (280, 5003304), (281, 28738944), (282, 30019824), (284, 9793128),
    (289, 104007456), (290, 17334576), (323, 583728), (325, 583728), (327, 7184736), (329, 7504956),
    (331, 7504956), (335, 277044), (336, 6837720), (337, 5493552), (340, 6837720), (342, 703728),
    (346, 21337326), (350, 26001864), (352, 26001864), (354, 14776374), (367, 14872254), (371, 2465187),
    (372, 2465187), (373, 1024197), (374, 2465187), (375, 19385952), (376, 19108908), (377, 19375758),
    (378, 19375758), (383, 18056850), (384, 18056850), (385, 18056850), (387, 18056850), (388, 18056850),
    (389, 18056850), (390, 7945014), (391, 7945014), (392, 7945014), (393, 10111836), (396, 18056850),
    (398, 12138868), (401, 12138868), (404, 12138868), (411, 12138868), (419, 4193854), (426, 6745321),
    (430, 6478471), (434, 6745321), (435, 9307408), (436, 9574258), (438, 17530460), (442, 6745321),
    (443, 9307408), (445, 9574258), (446, 17530460), (448, 9147298), (449, 9147298), (450, 16249580),
    (451, 160110), (454, 17530460), (458, 6745321), (460, 1477731), (461, 1477731), (462, 7012171),
    (463, 944031), (465, 356961), (466, 6745321), (468, 944031), (469, 356961), (471, 6745321),
    (473, 587070), (474, 104007456), (475, 52003728), (477, 26001864), (483, 104007456), (484, 52003728),
    (486, 26001864), (492, 221015844), (493, 158373696), (494, 95731548), (495, 77418522), (496, 147343896),
    (497, 84701748), (498, 73671948), (501, 312022368), (502, 234016776), (503, 156011184), (504, 78005592),
    (505, 208014912), (506, 130009320), (507, 104007456), (509, 110657352), (510, 70651536), (511, 30645720),
    (512, 15322860), (513, 65543916), (514, 25538100), (515, 20430480), (517, 82414680), (518, 51984444),
    (519, 21554208), (520, 10777104), (521, 41207340), (522, 10777104), (526, 83055120), (527, 52784994),
    (528, 22514868), (529, 11257434), (530, 41527560), (531, 11257434), (534, 83055120), (535, 52784994),
    (536, 22514868), (537, 11257434), (538, 41527560), (539, 11257434), (543, 45647591), (545, 45647591),
    (546, 41170599), (547, 45647591), (549, 24372620), (550, 24212510), (551, 24212510)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node29_checked : check (⟨[(224, -1)], -23⟩ :: ⟨[(232, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(242, 1)], 0⟩ :: ⟨[(224, 1)], 23⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(243, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: rows) node29 = true :=
  by decide +kernel

private def node13 : Refutation 314 :=
  .split 224 22 node14 node29

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node13_checked : check (⟨[(232, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(242, 1)], 0⟩ :: ⟨[(224, 1)], 23⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(243, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: rows) node13 = true :=
  Bool.and_eq_true_iff.mpr ⟨node14_checked, node29_checked⟩

private def node30 : Refutation 314 :=
  (.combination [
    (0, 233787), (5, 6771), (7, 197025), (9, 91989), (10, 101898), (12, 64464),
    (13, 32232), (20, 1632), (21, 1632), (22, 1632), (27, 1632), (28, 1632),
    (29, 11853), (30, 11853), (32, 1632), (33, 1632), (34, 11853), (35, 11853),
    (37, 10221), (40, 10221), (44, 1632), (45, 1632), (46, 11853), (47, 11853),
    (49, 10221), (52, 10221), (55, 10221), (58, 10221), (61, 10221), (64, 10221),
    (89, 8589), (100, 8589), (106, 8589), (117, 8589), (118, 64464), (119, 32232),
    (128, 1632), (130, 1632), (131, 1632), (133, 1632), (134, 1632), (135, 1632),
    (141, 15749), (142, 15749), (147, 15749), (148, 15749), (150, 13676), (151, 15749),
    (157, 15749), (158, 15749), (160, 13676), (161, 15749), (165, 13676), (166, 15749),
    (169, 15749), (170, 13676), (192, 898), (193, 898), (194, 898), (195, 898),
    (197, 15015), (204, 2467), (205, 2467), (206, 2467), (207, 2467), (208, 16584),
    (210, 2467), (211, 2467), (212, 2467), (213, 2467), (214, 16584), (215, 2467),
    (216, 2467), (219, 1569), (220, 14511), (221, 288456), (222, 14688), (223, 22440),
    (224, 19698), (225, 19698), (227, 647463), (228, 95127), (229, 111711), (231, 37128),
    (233, 617796), (234, 95127), (235, 111711), (237, 689883), (238, 91989), (239, 108573),
    (241, 601467), (242, 95127), (243, 111711), (244, 1569), (245, 676872), (246, 64464),
    (247, 64464), (248, 32232), (249, 310842), (250, 29604), (251, 29604), (252, 14802),
    (253, 343791), (254, 32742), (255, 32742), (256, 16371), (257, 36495), (258, 676872),
    (259, 64464), (260, 64464), (261, 32232), (262, 22203), (263, 22203), (265, 22203),
    (266, 17430), (268, 456), (269, 76), (271, 9870), (272, 1645), (273, 105036),
    (275, 17506), (293, 17430), (295, 15861), (296, 1569), (303, 1569), (304, 3365),
    (308, 3365), (312, 4934), (338, 25275), (348, 2073), (350, 2073), (351, 25275),
    (352, 2073), (353, 23706), (356, 2073), (370, 4263), (371, 7401), (372, 7401),
    (373, 7401), (375, 3264), (376, 3264), (377, 3264), (382, 11853), (383, 11853),
    (384, 11853), (386, 11853), (387, 11853), (388, 11853), (389, 11853), (390, 11853),
    (391, 11853), (395, 11853), (397, 3264), (400, 3264), (403, 3264), (410, 3264),
    (426, 1632), (429, 1632), (431, 1632), (433, 1632), (434, 13676), (435, 13676),
    (437, 16206), (440, 1632), (441, 1632), (442, 13676), (444, 13676), (445, 17775),
    (447, 13676), (448, 13676), (449, 17775), (453, 19848), (457, 3264), (459, 898),
    (460, 2467), (461, 1632), (462, 898), (464, 2467), (465, 1632), (466, 1569),
    (467, 2467), (468, 2467), (470, 1632), (473, 440625), (474, 328914), (475, 217203),
    (476, 105492), (477, 345498), (479, 250371), (480, 155244), (481, 60117), (482, 183483),
    (483, 97047), (484, 10611), (486, 88356), (487, 1920), (491, 275967), (492, 191100),
    (493, 106233), (494, 92484), (495, 183978), (496, 99111), (497, 91989), (500, 371094),
    (501, 260952), (502, 150810), (503, 42237), (504, 277536), (505, 167394), (506, 183978),
    (507, 91989), (508, 64464), (509, 32232), (512, 32232), (516, 29604), (517, 14802),
    (520, 14802), (525, 32742), (526, 16371), (529, 16371), (533, 64464), (534, 32232),
    (537, 32232), (542, 36558), (544, 15990), (545, 15990), (546, 15990), (548, 41404),
    (549, 41404), (550, 58834)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node30_checked : check (⟨[(232, -1)], -1⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(242, 1)], 0⟩ :: ⟨[(224, 1)], 23⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(243, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: rows) node30 = true :=
  by decide +kernel

private def node12 : Refutation 314 :=
  .split 232 0 node13 node30

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node12_checked : check (⟨[(233, 1)], 0⟩ :: ⟨[(242, 1)], 0⟩ :: ⟨[(224, 1)], 23⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(243, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: rows) node12 = true :=
  Bool.and_eq_true_iff.mpr ⟨node13_checked, node30_checked⟩

private def node31 : Refutation 314 :=
  (.combination [
    (0, 587804256), (1, 22299816), (4, 44599632), (6, 294159072), (8, 63954672), (9, 175927248),
    (11, 96436416), (12, 44775384), (19, 1598808), (20, 1598808), (21, 1598808), (26, 1598808),
    (27, 1598808), (28, 4705344), (29, 13229208), (31, 1598808), (32, 1598808), (33, 4705344),
    (34, 8863944), (36, 3106536), (39, 3106536), (41, 4158600), (43, 1598808), (44, 1598808),
    (45, 13229208), (46, 8863944), (48, 7265136), (51, 11630400), (54, 7265136), (57, 7265136),
    (60, 7265136), (63, 7265136), (65, 4365264), (88, 1507728), (99, 10031592), (105, 5666328),
    (116, 5666328), (117, 91845984), (118, 43287744), (125, 433136), (126, 17068544), (128, 5558208),
    (131, 5558208), (135, 11178400), (136, 5558208), (138, 5558208), (140, 36855408), (141, 11850128),
    (142, 11178400), (143, 5558208), (145, 5558208), (146, 36855408), (147, 11850128), (148, 11178400),
    (149, 16736608), (150, 42413616), (153, 5774776), (155, 5774776), (156, 12066696), (157, 12066696),
    (158, 11293768), (159, 14994808), (160, 17841472), (164, 14994808), (165, 17841472), (168, 17841472),
    (169, 14994808), (172, 24139008), (174, 331936), (175, 331936), (179, 22958688), (181, 331936),
    (182, 331936), (184, 22958688), (186, 331936), (187, 331936), (190, 22958688), (191, 331936),
    (192, 331936), (196, 59814096), (198, 765072), (202, 23608392), (203, 2465232), (204, 2465232),
    (205, 2465232), (206, 1700160), (207, 37375248), (209, 2465232), (210, 2465232), (211, 2465232),
    (212, 1700160), (213, 37375248), (214, 2465232), (215, 2465232), (218, 1700160), (219, 34528584),
    (220, 422036592), (221, 7503624), (222, 42068184), (223, 18320792), (224, 18320792), (226, 1124159160),
    (227, 105756024), (228, 219086832), (230, 49571808), (232, 821837016), (233, 131327616), (234, 145370400),
    (236, 469035528), (237, 63954672), (238, 91093248), (240, 1002603024), (241, 122597088), (242, 145370400),
    (243, 27138576), (244, 970838127), (245, 97174164), (246, 95022399), (247, 44283552), (248, 308269368),
    (249, 33934384), (250, 28348144), (251, 12498200), (252, 878179464), (253, 88211536), (254, 82625296),
    (255, 39636776), (256, 45983712), (257, 987334992), (258, 96436416), (259, 91845984), (260, 44775384),
    (261, 19432424), (262, 19432424), (264, 16916592), (265, 33766848), (270, 64903008), (271, 10817168),
    (272, 136830408), (273, 17650248), (274, 25746776), (279, 8937984), (282, 1489664), (283, 8937984),
    (286, 1489664), (292, 31251016), (294, 4112440), (295, 27138576), (302, 10817168), (308, 16321408),
    (315, 4365264), (321, 245916), (323, 245916), (325, 2234496), (327, 2234496), (329, 3442824),
    (337, 44866464), (340, 1026168), (343, 1026168), (347, 25677008), (349, 2846664), (350, 36342600),
    (351, 2846664), (352, 13569288), (355, 2846664), (359, 765072), (365, 4172223), (369, 1208328),
    (370, 5908056), (371, 5908056), (372, 5908056), (381, 4705344), (382, 4705344), (383, 4705344),
    (385, 8863944), (386, 8863944), (387, 8863944), (388, 8863944), (389, 8863944), (390, 8863944),
    (393, 4158600), (394, 8863944), (396, 3197616), (399, 3197616), (402, 3197616), (409, 3197616),
    (423, 216568), (433, 11178400), (434, 11178400), (435, 2174936), (439, 649704), (441, 9220032),
    (443, 9869736), (444, 391496), (446, 9220032), (447, 9869736), (448, 391496), (452, 3238160),
    (455, 101200), (459, 2566432), (463, 2566432), (465, 2566432), (466, 1700160), (467, 1700160),
    (472, 799316304), (473, 580229472), (474, 361142640), (475, 142055808), (476, 693560280), (477, 474473448),
    (479, 482048232), (480, 376292208), (481, 218055600), (482, 109027800), (485, 86727984), (490, 191864016),
    (491, 114340056), (492, 36816096), (494, 127909344), (495, 50385384), (496, 63954672), (499, 327556896),
    (500, 209325072), (501, 91093248), (503, 232098384), (504, 113866560), (505, 136639872), (506, 68319936),
    (507, 114388284), (508, 63649437), (509, 12910590), (510, 6455295), (511, 61497672), (512, 10758825),
    (513, 8607060), (515, 38403376), (516, 22553432), (517, 6703488), (518, 3351744), (519, 19201688),
    (520, 3351744), (524, 92680528), (525, 49692008), (526, 6703488), (527, 3351744), (528, 46340264),
    (529, 3351744), (532, 96436416), (533, 49365816), (534, 2295216), (536, 48218208), (537, 1147608),
    (539, 6885648), (541, 51960432), (543, 24533552), (544, 20168288), (545, 17652456), (546, 28059016),
    (547, 87581720), (548, 87581720), (549, 95025664)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node31_checked : check (⟨[(233, -1)], -1⟩ :: ⟨[(242, 1)], 0⟩ :: ⟨[(224, 1)], 23⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(243, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: rows) node31 = true :=
  by decide +kernel

private def node11 : Refutation 314 :=
  .split 233 0 node12 node31

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node11_checked : check (⟨[(242, 1)], 0⟩ :: ⟨[(224, 1)], 23⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(243, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: rows) node11 = true :=
  Bool.and_eq_true_iff.mpr ⟨node12_checked, node31_checked⟩

private def node32 : Refutation 314 :=
  (.combination [
    (0, 372267684), (2, 144759096), (6, 289518192), (7, 137391912), (10, 99720144), (11, 48722544),
    (18, 3035214), (19, 3035214), (20, 3035214), (25, 3035214), (26, 3035214), (27, 18048198),
    (28, 18048198), (30, 3035214), (31, 3035214), (32, 18048198), (33, 18048198), (35, 15012984),
    (38, 15012984), (42, 3035214), (43, 3035214), (44, 18048198), (45, 18048198), (47, 15012984),
    (50, 15012984), (53, 15012984), (56, 15012984), (59, 15012984), (62, 15012984), (87, 11977770),
    (98, 11977770), (104, 11977770), (115, 11977770), (116, 98013852), (117, 48560040), (122, 189588),
    (125, 2760762), (134, 2760762), (139, 25827808), (140, 26206984), (141, 2760762), (145, 26017396),
    (146, 26017396), (147, 2823958), (148, 22104028), (149, 26017396), (155, 26206984), (156, 25827808),
    (157, 2760762), (158, 21914440), (159, 26206984), (163, 22104028), (164, 26017396), (167, 26017396),
    (168, 22104028), (178, 2760762), (183, 2760762), (185, 189588), (187, 63196), (189, 2950350),
    (190, 4397582), (191, 4397582), (192, 4460778), (193, 4207994), (195, 33175740), (201, 2760762),
    (202, 1093166), (203, 1093166), (204, 1093166), (205, 1093166), (206, 30060912), (208, 4397582),
    (209, 4397582), (210, 4207994), (211, 4460778), (212, 33175740), (213, 4397582), (214, 4397582),
    (216, 3114828), (218, 29262372), (219, 442292850), (220, 25041870), (221, 32786316), (222, 34759866),
    (223, 57828186), (225, 968363220), (226, 144759096), (227, 176066040), (229, 34759866), (231, 1015055484),
    (232, 144759096), (233, 176634804), (235, 1043134068), (236, 137391912), (237, 168698856), (239, 933013848),
    (240, 144759096), (241, 176066040), (242, 3683592), (243, 1033268985), (244, 99963900), (245, 99252945),
    (246, 48560040), (247, 554095332), (248, 53583504), (249, 51877212), (250, 25654224), (251, 1038719640),
    (252, 99720144), (253, 98203440), (254, 48722544), (255, 38684466), (256, 631450764), (257, 60950688),
    (258, 59244396), (259, 29337816), (260, 54954366), (261, 38684466), (263, 38684466), (264, 23068320),
    (265, 12199656), (267, 2033276), (268, 152126280), (270, 25354380), (272, 34301208), (273, 5716868),
    (290, 23068320), (296, 19384728), (297, 3683592), (300, 3683592), (302, 4001128), (306, 7431936),
    (310, 4001128), (320, 81252), (322, 81252), (324, 1137528), (326, 1137528), (328, 1137528),
    (340, 39779988), (346, 3913368), (347, 39779988), (348, 4292544), (350, 3913368), (351, 36096396),
    (354, 3913368), (357, 252784), (364, 1239093), (368, 13030242), (369, 6231822), (370, 13030242),
    (371, 13030242), (372, 6507384), (373, 6507384), (374, 6317796), (375, 6507384), (380, 18048198),
    (381, 18048198), (382, 18048198), (384, 18048198), (385, 18048198), (386, 18048198), (387, 18048198),
    (388, 18048198), (389, 18048198), (393, 18048198), (395, 6070428), (398, 6070428), (401, 6070428),
    (408, 6070428), (421, 189588), (429, 189588), (432, 22104028), (433, 22293616), (435, 23740848),
    (440, 21914440), (442, 21914440), (443, 20246844), (445, 22293616), (446, 22104028), (447, 23740848),
    (451, 27654216), (453, 126392), (457, 4587170), (458, 1093166), (460, 4207994), (462, 4207994),
    (465, 1093166), (466, 4587170), (469, 3494004), (471, 289518192), (472, 153232140), (473, 16946088),
    (475, 144759096), (476, 8473044), (480, 693661584), (481, 517026780), (482, 340391976), (483, 163757172),
    (484, 548902488), (486, 404143392), (487, 259384296), (488, 114625200), (489, 412175736), (490, 279573276),
    (491, 146970816), (492, 122657544), (493, 274783824), (494, 142181364), (495, 137391912), (498, 556934832),
    (499, 384552384), (500, 212169936), (501, 43471080), (502, 415859328), (503, 243476880), (504, 274783824),
    (505, 137391912), (506, 105651540), (507, 54958635), (508, 4265730), (509, 2132865), (510, 54247680),
    (511, 3554775), (512, 2843820), (514, 53583504), (515, 27360516), (516, 1137528), (517, 568764),
    (518, 26791752), (519, 568764), (521, 2275056), (523, 99720144), (524, 50239248), (525, 758352),
    (527, 49860072), (528, 379176), (530, 2275056), (531, 60950688), (532, 31044108), (533, 1137528),
    (534, 568764), (535, 30475344), (536, 568764), (538, 2275056), (540, 26876808), (542, 56743548),
    (543, 26876808), (544, 26876808), (545, 10160112), (546, 71912900), (547, 95044416), (548, 71912900)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node32_checked : check (⟨[(242, -1)], -1⟩ :: ⟨[(224, 1)], 23⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(243, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: rows) node32 = true :=
  by decide +kernel

private def node10 : Refutation 314 :=
  .split 242 0 node11 node32

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node10_checked : check (⟨[(224, 1)], 23⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(243, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: rows) node10 = true :=
  Bool.and_eq_true_iff.mpr ⟨node11_checked, node32_checked⟩

private def node33 : Refutation 314 :=
  (.combination [
    (0, 84820), (1, 99144), (2, 44064), (4, 242352), (5, 198288), (6, 99144),
    (7, 143208), (9, 93312), (10, 5832), (17, 14580), (18, 14580), (19, 14580),
    (24, 14580), (25, 14580), (26, 16524), (27, 16524), (29, 14580), (30, 14580),
    (31, 16524), (32, 16524), (34, 1944), (37, 1944), (41, 14580), (42, 14580),
    (43, 16524), (44, 16524), (46, 1944), (49, 1944), (52, 1944), (55, 1944),
    (58, 1944), (61, 1944), (105, 4460), (106, 4460), (109, 4460), (111, 4460),
    (113, 4460), (115, 62436), (124, 10724), (133, 10724), (138, 8564), (139, 8564),
    (140, 10724), (144, 8564), (145, 8564), (146, 10724), (147, 8564), (148, 8564),
    (154, 8564), (155, 8564), (156, 10724), (157, 8564), (158, 8564), (162, 8564),
    (163, 8564), (166, 8564), (167, 8564), (177, 10724), (182, 10724), (188, 10724),
    (189, 6404), (190, 6404), (191, 6404), (192, 6404), (194, 25692), (200, 10724),
    (201, 6404), (202, 6404), (203, 6404), (204, 6404), (205, 25692), (207, 6404),
    (208, 6404), (209, 6404), (210, 6404), (211, 25692), (212, 6404), (213, 6404),
    (217, 25692), (218, 198032), (219, 49572), (221, 49572), (222, 49572), (224, 616896),
    (225, 99144), (226, 88128), (228, 49572), (230, 638928), (231, 99144), (232, 88128),
    (234, 567324), (235, 99144), (236, 88128), (238, 539784), (239, 99144), (240, 88128),
    (242, 484785), (243, 102060), (244, 76545), (246, 520764), (247, 93312), (248, 62436),
    (249, 5832), (250, 520764), (251, 93312), (252, 62436), (253, 5832), (254, 19212),
    (255, 520764), (256, 93312), (257, 62436), (258, 5832), (259, 19212), (260, 19212),
    (262, 2544), (263, 16668), (273, 18360), (274, 81648), (276, 16668), (277, 63288),
    (278, 80784), (280, 24012), (282, 864), (284, 144), (285, 44064), (286, 7344),
    (319, 2916), (321, 2916), (323, 6976), (325, 6976), (327, 6976), (335, 7344),
    (342, 23868), (346, 25704), (348, 33048), (350, 9180), (363, 14109), (367, 8920),
    (368, 8920), (369, 8920), (371, 38848), (372, 38848), (373, 38848), (374, 38848),
    (379, 16524), (380, 16524), (381, 16524), (383, 16524), (384, 16524), (385, 16524),
    (386, 16524), (387, 16524), (388, 16524), (392, 20984), (394, 29160), (397, 29160),
    (400, 29160), (403, 4460), (404, 12636), (407, 29160), (409, 4460), (411, 12636),
    (412, 4460), (415, 12636), (418, 8176), (431, 8564), (432, 8564), (434, 4244),
    (439, 8564), (441, 8564), (442, 4244), (444, 8564), (445, 8564), (446, 4244),
    (450, 4244), (456, 6404), (457, 6404), (459, 6404), (461, 6404), (464, 6404),
    (465, 6404), (470, 198288), (471, 135864), (472, 73440), (473, 88128), (474, 99144),
    (475, 36720), (479, 154224), (480, 99144), (481, 44064), (482, 88128), (483, 55080),
    (488, 297432), (489, 218484), (490, 139536), (491, 88128), (492, 198288), (493, 119340),
    (494, 99144), (497, 352512), (498, 264384), (499, 176256), (500, 88128), (501, 253368),
    (502, 165240), (503, 154224), (504, 55080), (505, 306180), (506, 229635), (507, 153090),
    (508, 76545), (509, 204120), (510, 127575), (511, 102060), (513, 214752), (514, 158148),
    (515, 101544), (516, 50772), (517, 134248), (518, 77644), (519, 53744), (522, 214752),
    (523, 158148), (524, 101544), (525, 50772), (526, 134248), (527, 77644), (528, 53744),
    (530, 214752), (531, 158148), (532, 101544), (533, 50772), (534, 134248), (535, 77644),
    (536, 53744), (539, 74100), (541, 74100), (542, 74100), (543, 44052), (544, 23588),
    (545, 40716), (546, 40716), (547, 40716)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node33_checked : check (⟨[(224, -1)], -24⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(243, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: rows) node33 = true :=
  by decide +kernel

private def node9 : Refutation 314 :=
  .split 224 23 node10 node33

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node9_checked : check (⟨[(234, 1)], 0⟩ :: ⟨[(243, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: rows) node9 = true :=
  Bool.and_eq_true_iff.mpr ⟨node10_checked, node33_checked⟩

private def node35 : Refutation 314 :=
  (.combination [
    (0, 17726064), (1, 48938256), (4, 22583136), (6, 15821184), (7, 6761952), (9, 9642768),
    (10, 3652704), (15, 31296), (17, 528832), (18, 560128), (19, 560128), (20, 62592),
    (22, 62592), (24, 497536), (25, 497536), (26, 62592), (27, 2588304), (29, 560128),
    (30, 560128), (31, 125184), (32, 2650896), (33, 62592), (35, 434944), (36, 434944),
    (39, 2525712), (41, 528832), (42, 528832), (43, 2588304), (44, 2588304), (46, 2059472),
    (49, 2059472), (52, 2059472), (55, 2059472), (58, 2059472), (61, 2059472), (65, 31296),
    (67, 31296), (70, 31296), (72, 31296), (73, 125184), (74, 62592), (76, 31296),
    (78, 31296), (79, 125184), (80, 62592), (81, 93888), (83, 93888), (96, 62592),
    (97, 1530640), (102, 62592), (103, 1530640), (112, 125184), (114, 1530640), (115, 8766720),
    (116, 3240432), (122, 126992), (124, 3240432), (126, 573888), (129, 573888), (130, 125184),
    (132, 504200), (133, 2666544), (134, 699072), (136, 699072), (138, 2541360), (139, 2795344),
    (140, 2541360), (141, 573888), (143, 573888), (144, 2666544), (145, 2920528), (146, 2666544),
    (147, 3240432), (148, 3240432), (151, 951096), (153, 951096), (154, 2416328), (155, 2416328),
    (156, 2070416), (157, 2986448), (158, 3367424), (162, 2986448), (163, 3367424), (166, 3367424),
    (167, 2986448), (177, 3814320), (182, 3939504), (188, 3814320), (194, 6480864), (196, 218920),
    (197, 218920), (199, 345912), (200, 4410448), (201, 253984), (202, 253984), (203, 35064),
    (204, 380976), (205, 6861840), (207, 253984), (208, 253984), (209, 35064), (210, 380976),
    (211, 6861840), (212, 253984), (213, 253984), (216, 380976), (217, 6480864), (218, 39388880),
    (219, 2703792), (220, 2629296), (221, 2465512), (222, 2703792), (223, 200840), (224, 100778016),
    (225, 8337936), (226, 18488016), (228, 5301792), (230, 99249840), (231, 15821184), (232, 18868992),
    (234, 95868864), (235, 15821184), (236, 18868992), (238, 97974912), (239, 15821184), (240, 18868992),
    (242, 87741903), (243, 9789252), (244, 9135111), (245, 3586344), (246, 28572696), (247, 4251872),
    (248, 3281936), (249, 705778), (250, 36897732), (251, 4879744), (252, 4256284), (253, 1192952),
    (254, 3621408), (255, 85898448), (256, 9642768), (257, 8109960), (258, 3414432), (259, 1259992),
    (260, 1573928), (263, 4002384), (265, 1199184), (266, 199864), (270, 16526880), (272, 2754480),
    (277, 2652540), (278, 2813904), (280, 911074), (281, 2306064), (284, 384344), (290, 2742392),
    (292, 2428456), (319, 17532), (321, 80124), (322, 62592), (323, 173238), (324, 62592),
    (327, 552888), (335, 5145312), (336, 238272), (338, 110646), (342, 1189584), (347, 380976),
    (348, 2650896), (349, 380976), (350, 1523904), (353, 380976), (363, 368391), (365, 346476),
    (368, 287088), (369, 287088), (370, 349680), (377, 62592), (379, 125184), (380, 62592),
    (383, 2588304), (384, 2525712), (385, 2588304), (386, 2588304), (387, 2588304), (388, 2588304),
    (391, 2463120), (392, 2588304), (394, 1120256), (397, 995072), (400, 1057664), (401, 62592),
    (402, 62592), (403, 62592), (404, 1057664), (407, 1057664), (423, 125184), (431, 2666544),
    (432, 2541360), (433, 126992), (437, 250216), (439, 2035352), (441, 2160384), (444, 2035352),
    (445, 2285568), (450, 380976), (453, 91928), (457, 126992), (461, 126992), (463, 126992),
    (464, 35064), (465, 35064), (470, 73952064), (471, 55464048), (472, 36976032), (473, 18488016),
    (474, 65614128), (475, 47126112), (476, 57276192), (478, 40600320), (479, 40701600), (480, 24483504),
    (481, 8265408), (483, 24880416), (484, 8662320), (485, 9059232), (488, 47463552), (489, 30118464),
    (490, 12773376), (492, 31642368), (493, 14297280), (494, 15821184), (497, 63284736), (498, 44415744),
    (499, 25546752), (500, 6677760), (501, 47463552), (502, 28594560), (503, 31642368), (504, 15821184),
    (505, 15022380), (506, 9473613), (507, 3924846), (508, 1962423), (509, 8819472), (510, 3270705),
    (511, 2616564), (513, 8893076), (514, 6316918), (515, 3740760), (516, 1870380), (517, 5520220),
    (518, 2944062), (519, 2147364), (522, 9867424), (523, 6804092), (524, 3740760), (525, 1870380),
    (526, 6180632), (527, 3117300), (528, 2493840), (530, 11953248), (531, 7257720), (532, 2562192),
    (533, 1281096), (534, 6277800), (535, 1582272), (536, 602352), (539, 6303024), (541, 4491224),
    (542, 4805160), (543, 3293824), (544, 5192544), (545, 10791704), (546, 10779616), (547, 13221288)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node35_checked : check (⟨[(250, 1)], 0⟩ :: ⟨[(234, -1)], -1⟩ :: ⟨[(243, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: rows) node35 = true :=
  by decide +kernel

private def node36 : Refutation 314 :=
  (.combination [
    (0, 12), (1, 8), (9, 2), (10, 1), (115, 2), (116, 1),
    (218, 9), (220, 1), (222, 1), (224, 21), (225, 2), (226, 2),
    (228, 1), (230, 21), (231, 2), (232, 2), (233, 1), (234, 21),
    (235, 2), (236, 2), (237, 1), (238, 21), (239, 2), (240, 2),
    (241, 1), (242, 21), (243, 2), (244, 2), (245, 1), (250, 21),
    (251, 2), (252, 2), (253, 1), (254, 1), (255, 21), (256, 2),
    (257, 2), (258, 1), (261, 1), (263, 1), (268, 6), (269, 1),
    (271, 6), (272, 1), (290, 1), (311, 1), (335, 1), (470, 8),
    (471, 6), (472, 4), (473, 2), (474, 7), (475, 5), (476, 6),
    (478, 6), (479, 2), (480, 1), (483, 1), (488, 2), (489, 1),
    (492, 1), (497, 2), (498, 1), (501, 1), (505, 2), (506, 1),
    (509, 1), (522, 2), (523, 1), (526, 1), (530, 2), (531, 1),
    (534, 1), (539, 1), (546, 1), (547, 1)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node36_checked : check (⟨[(250, -1)], -1⟩ :: ⟨[(234, -1)], -1⟩ :: ⟨[(243, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: rows) node36 = true :=
  by decide +kernel

private def node34 : Refutation 314 :=
  .split 250 0 node35 node36

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node34_checked : check (⟨[(234, -1)], -1⟩ :: ⟨[(243, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: rows) node34 = true :=
  Bool.and_eq_true_iff.mpr ⟨node35_checked, node36_checked⟩

private def node8 : Refutation 314 :=
  .split 234 0 node9 node34

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node8_checked : check (⟨[(243, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: rows) node8 = true :=
  Bool.and_eq_true_iff.mpr ⟨node9_checked, node34_checked⟩

private def node37 : Refutation 314 :=
  (.combination [
    (0, 100892736), (3, 21400560), (4, 21400560), (7, 18376416), (8, 7616232), (15, 1091908),
    (16, 1091908), (17, 1091908), (22, 1091908), (23, 1091908), (24, 3120420), (25, 3120420),
    (27, 1091908), (28, 1091908), (29, 3120420), (30, 3120420), (32, 2028512), (35, 2028512),
    (39, 1091908), (40, 1091908), (41, 3120420), (42, 3120420), (44, 2028512), (47, 2028512),
    (50, 2028512), (53, 2028512), (56, 2028512), (59, 2028512), (84, 936604), (95, 936604),
    (101, 936604), (112, 936604), (113, 16280448), (114, 7074396), (119, 208828), (122, 7030332),
    (124, 1650578), (127, 1650578), (131, 5291370), (132, 1650578), (134, 1650578), (136, 5028322),
    (137, 5445978), (138, 5291370), (139, 1781050), (141, 1781050), (142, 5106678), (143, 5106678),
    (144, 5249282), (145, 5828908), (146, 6887728), (149, 1650578), (151, 1650578), (152, 5445978),
    (153, 5028322), (154, 5291370), (155, 6941948), (156, 7096556), (160, 5828908), (161, 6887728),
    (164, 6887728), (165, 5828908), (170, 88384), (171, 88384), (175, 8769294), (177, 88384),
    (178, 88384), (180, 8769294), (182, 349328), (185, 52116), (186, 9160710), (187, 1201424),
    (188, 1201424), (189, 1201424), (190, 904212), (192, 15119484), (194, 88384), (195, 88384),
    (198, 8769294), (199, 88384), (200, 88384), (203, 14215272), (205, 1201424), (206, 1201424),
    (207, 904212), (208, 1201424), (209, 15119484), (210, 1201424), (211, 1201424), (213, 904212),
    (215, 14060664), (216, 76886036), (217, 6683220), (218, 4208736), (219, 9841000), (220, 9841000),
    (222, 207796656), (223, 24461952), (224, 36943632), (225, 1530696), (226, 10891956), (228, 211848708),
    (229, 24461952), (230, 37570116), (232, 185726580), (233, 22360040), (234, 34841720), (235, 479740),
    (236, 193085256), (237, 28473072), (238, 36943632), (239, 1530696), (240, 173892159), (241, 18713268),
    (242, 17730783), (243, 7391664), (244, 150576660), (245, 16274504), (246, 13913384), (247, 6248356),
    (248, 181424544), (249, 18376416), (250, 16280448), (251, 7616232), (252, 9627712), (253, 172646736),
    (254, 18376416), (255, 16015296), (256, 7299312), (257, 8243760), (258, 9627712), (260, 8681160),
    (261, 1997508), (262, 18946680), (264, 3157780), (265, 11759100), (266, 5453364), (267, 2868744),
    (269, 25252416), (270, 4208736), (271, 3777792), (274, 629632), (280, 3777792), (282, 629632),
    (287, 1050956), (291, 1050956), (303, 289036), (317, 112284), (319, 112284), (321, 944448),
    (323, 1571976), (325, 944448), (331, 316920), (337, 7771536), (338, 316920), (343, 1058820),
    (344, 6240840), (345, 154608), (347, 1058820), (348, 6240840), (351, 1058820), (354, 349328),
    (360, 4011120), (361, 1715487), (365, 3062436), (366, 627528), (367, 3062436), (368, 3062436),
    (377, 3120420), (378, 3120420), (379, 3120420), (381, 3120420), (382, 3120420), (383, 3120420),
    (384, 3120420), (385, 3120420), (386, 3120420), (390, 3120420), (392, 2183816), (395, 2183816),
    (398, 2183816), (405, 2183816), (418, 78356), (426, 339300), (429, 4047858), (430, 4387158),
    (437, 5291370), (438, 1321868), (439, 5291370), (442, 4387158), (443, 4047858), (448, 1058820),
    (450, 120444), (454, 1321868), (457, 852096), (459, 852096), (463, 1321868), (466, 1321868),
    (468, 67263072), (469, 38090976), (470, 8918880), (472, 44331816), (473, 15159720), (474, 21400560),
    (477, 149816640), (478, 112246524), (479, 74676408), (480, 37106292), (481, 125354688), (482, 87784572),
    (484, 76430784), (485, 51968832), (486, 65161160), (487, 37040020), (488, 8918880), (490, 43280860),
    (491, 15159720), (492, 21400560), (495, 104708112), (496, 69295176), (497, 33882240), (499, 77765736),
    (500, 42352800), (501, 50823360), (502, 25411680), (503, 26573148), (504, 16234029), (505, 5894910),
    (506, 2947455), (507, 15251544), (508, 4912425), (509, 3929940), (511, 18163400), (512, 10498372),
    (513, 2833344), (514, 1416672), (515, 9081700), (516, 1416672), (520, 18376416), (521, 9712200),
    (522, 1047984), (524, 9188208), (525, 523992), (527, 3143952), (528, 20265312), (529, 11549328),
    (530, 2833344), (531, 1416672), (532, 10132656), (533, 1416672), (537, 7583396), (539, 11069260),
    (540, 7583396), (541, 6636844), (542, 11422860), (543, 25054940), (544, 25143324), (545, 26105896)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node37_checked : check (⟨[(243, -1)], -1⟩ :: ⟨[(224, 1)], 24⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: rows) node37 = true :=
  by decide +kernel

private def node7 : Refutation 314 :=
  .split 243 0 node8 node37

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node7_checked : check (⟨[(224, 1)], 24⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: rows) node7 = true :=
  Bool.and_eq_true_iff.mpr ⟨node8_checked, node37_checked⟩

private def node38 : Refutation 314 :=
  (.combination [
    (0, 15326), (1, 33624), (2, 16812), (3, 16812), (4, 16812), (6, 14304),
    (7, 2508), (14, 1534), (15, 1966), (16, 1966), (21, 1966), (22, 1966),
    (23, 2802), (24, 2802), (25, 216), (26, 1966), (27, 1966), (28, 2802),
    (29, 2802), (30, 216), (31, 836), (34, 836), (38, 1966), (39, 1966),
    (40, 2802), (41, 2802), (42, 216), (43, 836), (46, 836), (49, 836),
    (52, 836), (55, 836), (58, 836), (63, 216), (64, 432), (67, 432),
    (68, 216), (70, 432), (71, 432), (73, 432), (74, 216), (76, 432),
    (77, 432), (85, 432), (86, 216), (88, 432), (89, 432), (112, 6696),
    (113, 3372), (121, 3372), (130, 3372), (135, 3372), (136, 3372), (137, 3372),
    (141, 3372), (142, 3372), (143, 3372), (144, 3372), (145, 3372), (151, 3372),
    (152, 3372), (153, 3372), (154, 3372), (155, 3372), (159, 3372), (160, 3372),
    (163, 3372), (164, 3372), (174, 3372), (179, 3372), (185, 3372), (191, 6744),
    (197, 3372), (202, 6744), (208, 6744), (214, 6744), (215, 33576), (216, 8406),
    (218, 8406), (219, 8406), (221, 109278), (222, 16812), (223, 16812), (225, 8406),
    (227, 117684), (228, 16812), (229, 16812), (231, 109278), (232, 16812), (233, 16812),
    (235, 100872), (236, 16812), (237, 16812), (239, 103644), (240, 13656), (241, 11928),
    (242, 3372), (243, 94374), (244, 13656), (245, 10074), (246, 2445), (247, 103644),
    (248, 13656), (249, 11928), (250, 3372), (251, 3372), (252, 103644), (253, 13656),
    (254, 11928), (255, 3372), (256, 3372), (257, 3372), (259, 48), (260, 3324),
    (271, 3132), (273, 522), (274, 8118), (275, 6264), (277, 2397), (278, 3132),
    (281, 522), (318, 216), (319, 216), (320, 927), (321, 216), (323, 216),
    (332, 2802), (335, 927), (339, 2802), (343, 2802), (345, 5604), (347, 2802),
    (360, 5232), (361, 3378), (362, 5232), (363, 5232), (367, 864), (368, 1662),
    (369, 1662), (370, 1662), (371, 1662), (376, 2802), (377, 2802), (378, 2370),
    (380, 2802), (381, 2802), (382, 2370), (383, 2802), (384, 2802), (385, 2370),
    (389, 2370), (391, 3284), (394, 3068), (397, 3068), (398, 216), (399, 216),
    (401, 698), (404, 3068), (405, 216), (407, 216), (408, 698), (410, 216),
    (411, 216), (412, 698), (415, 698), (428, 3372), (429, 3372), (436, 3372),
    (438, 3372), (441, 3372), (442, 3372), (467, 50436), (468, 36426), (469, 22416),
    (470, 16812), (471, 33624), (472, 19614), (473, 16812), (476, 33624), (477, 22416),
    (478, 11208), (479, 16812), (480, 16812), (481, 5604), (485, 50436), (486, 36426),
    (487, 22416), (488, 16812), (489, 33624), (490, 19614), (491, 16812), (494, 67248),
    (495, 50436), (496, 33624), (497, 16812), (498, 50436), (499, 33624), (500, 33624),
    (501, 16812), (502, 27480), (503, 18924), (504, 10368), (505, 5184), (506, 17196),
    (507, 8640), (508, 6912), (510, 25626), (511, 17997), (512, 10368), (513, 5184),
    (514, 15342), (515, 7713), (516, 5058), (519, 27480), (520, 18924), (521, 10368),
    (522, 5184), (523, 17196), (524, 8640), (525, 6912), (527, 27480), (528, 18924),
    (529, 10368), (530, 5184), (531, 17196), (532, 8640), (533, 6912), (536, 10932),
    (538, 10932), (539, 10932), (540, 7608), (541, 1662), (542, 8406), (543, 8406),
    (544, 8406)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node38_checked : check (⟨[(224, -1)], -25⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: rows) node38 = true :=
  by decide +kernel

private def node6 : Refutation 314 :=
  .split 224 24 node7 node38

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node6_checked : check (⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: rows) node6 = true :=
  Bool.and_eq_true_iff.mpr ⟨node7_checked, node38_checked⟩

private def node39 : Refutation 314 :=
  (.combination [
    (0, 550436601), (1, 8622576), (2, 8622576), (5, 45649668), (6, 18265560), (7, 294612),
    (8, 294612), (11, 294612), (13, 4021064), (14, 4021064), (15, 4315676), (20, 4021064),
    (21, 4315676), (22, 4972824), (25, 3726452), (26, 4021064), (27, 4972824), (28, 4972824),
    (30, 1246372), (33, 951760), (37, 4021064), (38, 4315676), (40, 4972824), (43, 4021064),
    (44, 4315676), (46, 4972824), (48, 1246372), (51, 951760), (54, 1246372), (57, 951760),
    (61, 294612), (65, 294612), (74, 294612), (78, 294612), (80, 589224), (83, 294612),
    (89, 294612), (95, 294612), (98, 589224), (102, 294612), (111, 44032908), (112, 17551104),
    (117, 3421334), (120, 8456202), (129, 8456202), (134, 1458662), (135, 8456202), (136, 8456202),
    (140, 4879996), (141, 4879996), (142, 6870574), (143, 4320412), (144, 4879996), (150, 8456202),
    (151, 1458662), (152, 8456202), (153, 8456202), (154, 8456202), (158, 4320412), (159, 4879996),
    (162, 4879996), (163, 4320412), (165, 154872), (173, 8456202), (178, 8456202), (180, 3089820),
    (181, 1585628), (184, 11546022), (185, 4135790), (186, 4135790), (187, 2550162), (188, 714456),
    (190, 17471988), (196, 8456202), (201, 16912404), (203, 4135790), (204, 4135790), (205, 714456),
    (206, 2550162), (207, 17471988), (208, 4135790), (209, 4135790), (211, 714456), (213, 16912404),
    (214, 189786904), (215, 28838700), (216, 2373888), (217, 31212588), (218, 30328752), (220, 525197592),
    (221, 49388784), (222, 58672896), (223, 20383104), (224, 31212588), (226, 496786233), (227, 66530697),
    (228, 69401514), (229, 9249774), (230, 525197592), (231, 49388784), (232, 58672896), (233, 20383104),
    (234, 513101952), (235, 54196224), (236, 58672896), (237, 20383104), (238, 427962339), (239, 47605188),
    (240, 44479443), (241, 17551104), (242, 431088084), (243, 46533504), (244, 44032908), (245, 18265560),
    (246, 448685652), (247, 47417340), (248, 39276024), (249, 17381724), (250, 29958474), (251, 431088084),
    (252, 46533504), (253, 44032908), (254, 18265560), (255, 18265560), (256, 29958474), (258, 28291410),
    (259, 1667064), (260, 14243328), (262, 2373888), (267, 14243328), (268, 2373888), (269, 10002384),
    (272, 1667064), (275, 154604088), (276, 25767348), (278, 10002384), (280, 1667064), (301, 4141560),
    (309, 10981407), (311, 10981407), (315, 357228), (317, 357228), (320, 589224), (321, 5885028),
    (341, 559584), (342, 4972824), (345, 559584), (346, 4972824), (349, 559584), (352, 1504192),
    (358, 4807440), (359, 446535), (363, 10809078), (365, 10809078), (366, 10809078), (367, 5205282),
    (368, 5205282), (369, 1231626), (370, 5205282), (374, 589224), (375, 4972824), (376, 5562048),
    (377, 5562048), (382, 5562048), (383, 4972824), (384, 5562048), (386, 5562048), (388, 5562048),
    (390, 8631352), (391, 589224), (393, 8631352), (396, 8042128), (400, 3069304), (402, 589224),
    (403, 8631352), (405, 589224), (407, 8631352), (411, 3069304), (414, 3069304), (416, 3421334),
    (424, 3421334), (427, 4320412), (428, 7741746), (435, 8456202), (436, 7557124), (437, 8456202),
    (440, 7741746), (441, 4320412), (446, 559584), (448, 5006962), (452, 7557124), (455, 1045970),
    (456, 331514), (457, 1045970), (461, 7557124), (464, 7557124), (466, 66633936), (467, 33316968),
    (469, 1984608), (470, 37628256), (471, 4311288), (472, 8622576), (475, 222107412), (476, 161955672),
    (477, 101803932), (478, 50901966), (479, 164826489), (480, 104674749), (481, 107545566), (482, 59514417),
    (484, 66633936), (485, 33316968), (487, 1984608), (488, 37628256), (489, 4311288), (490, 8622576),
    (493, 94486272), (494, 56196480), (495, 17906688), (497, 60673152), (498, 22383360), (499, 26860032),
    (500, 13430016), (501, 72611148), (502, 45682809), (503, 18754470), (504, 9377235), (505, 42557064),
    (506, 15628725), (507, 12502980), (509, 66538272), (510, 40770924), (511, 15003576), (512, 7501788),
    (513, 38270328), (514, 12502980), (515, 10002384), (518, 48301176), (519, 26406876), (520, 4512576),
    (522, 24150588), (523, 2256288), (525, 10886220), (526, 66538272), (527, 40770924), (528, 15003576),
    (529, 7501788), (530, 38270328), (531, 12502980), (532, 10002384), (535, 16280418), (537, 28267944),
    (538, 16280418), (539, 14024130), (540, 18902634), (541, 31191386), (542, 30334722), (543, 31191386)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node39_checked : check (⟨[(245, -1)], -1⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: rows) node39 = true :=
  by decide +kernel

private def node5 : Refutation 314 :=
  .split 245 0 node6 node39

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node5_checked : check (⟨[(235, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: rows) node5 = true :=
  Bool.and_eq_true_iff.mpr ⟨node6_checked, node39_checked⟩

private def node40 : Refutation 314 :=
  (.combination [
    (0, 5663142249), (1, 44000229), (4, 491831952), (5, 172252854), (12, 39753168), (13, 52150554),
    (14, 52150554), (17, 7142121), (18, 12397386), (19, 52150554), (20, 52150554), (22, 52289853),
    (23, 12397386), (24, 52150554), (25, 52150554), (27, 55314828), (28, 12397386), (30, 52150554),
    (31, 52150554), (34, 52289853), (35, 12397386), (36, 45008433), (37, 45008433), (38, 45147732),
    (39, 48172707), (40, 5255265), (41, 139299), (44, 139299), (47, 139299), (50, 3164274),
    (53, 139299), (56, 139299), (57, 3024975), (110, 461199084), (111, 175897992), (118, 35394282),
    (119, 76604304), (128, 76604304), (133, 76604304), (135, 76604304), (139, 76604304), (140, 867726),
    (141, 76604304), (142, 76604304), (143, 76604304), (149, 32457774), (150, 36262008), (151, 56411768),
    (152, 32457774), (153, 32457774), (157, 32457774), (158, 36262008), (161, 36262008), (162, 32457774),
    (165, 4948014), (172, 76604304), (177, 76604304), (183, 76604304), (189, 153208608), (191, 35394282),
    (192, 20192536), (195, 111998586), (196, 44146530), (197, 44146530), (198, 23953994), (199, 8752248),
    (200, 153208608), (202, 44146530), (203, 44146530), (204, 23953994), (205, 8752248), (206, 157012842),
    (207, 44146530), (208, 44146530), (211, 8752248), (212, 153208608), (213, 1952501250), (214, 322028742),
    (215, 6675774), (216, 328704516), (217, 328704516), (219, 5065309809), (220, 672074511), (221, 691011996),
    (222, 104241702), (223, 314420274), (225, 5443274529), (226, 492249849), (227, 558572406), (228, 231733278),
    (229, 5419761927), (230, 501324774), (231, 569985108), (232, 224124810), (233, 5284864578), (234, 539551236),
    (235, 569985108), (236, 224124810), (237, 4421388447), (238, 504960324), (239, 466669239), (240, 175897992),
    (241, 4459679532), (242, 491831952), (243, 461199084), (244, 184650240), (245, 4459679532), (246, 491831952),
    (247, 461199084), (248, 184650240), (249, 184650240), (250, 4662577878), (251, 491831952), (252, 400621476),
    (253, 177508119), (254, 308337582), (255, 308337582), (257, 287915670), (258, 20421912), (260, 40054644),
    (261, 6675774), (263, 40054644), (264, 6675774), (266, 23512602), (267, 3918767), (270, 1659293064),
    (271, 276548844), (272, 122531472), (275, 20421912), (276, 122531472), (279, 20421912), (304, 38467612),
    (305, 112231407), (307, 112231407), (311, 3024975), (314, 4376124), (316, 4376124), (322, 68407857),
    (343, 37539264), (344, 3804234), (345, 42122757), (348, 3804234), (352, 15201746), (357, 44276412),
    (358, 5470155), (363, 136084728), (364, 136084728), (365, 136084728), (366, 76202220), (367, 76202220),
    (368, 76202220), (369, 26523696), (377, 7142121), (378, 45147732), (379, 52289853), (380, 39892467),
    (381, 45147732), (382, 52289853), (383, 39892467), (386, 52289853), (387, 39892467), (389, 91903722),
    (392, 91903722), (395, 91903722), (399, 91903722), (402, 84761601), (406, 39613869), (410, 36588894),
    (413, 39613869), (416, 35394282), (420, 2936508), (426, 76604304), (427, 76604304), (428, 79540812),
    (432, 35394282), (434, 32457774), (436, 67852056), (439, 32457774), (440, 67852056), (443, 3804234),
    (445, 3804234), (448, 55586818), (452, 79540812), (456, 79540812), (458, 79540812), (459, 8752248),
    (460, 8752248), (465, 2138597772), (466, 1551827478), (467, 965057184), (468, 482528592), (469, 1570764963),
    (470, 983994669), (471, 1002932154), (472, 539341047), (474, 578599728), (475, 289299864), (477, 55051206),
    (478, 318083157), (479, 28783293), (480, 57566586), (481, 28783293), (483, 607475082), (484, 303737541),
    (486, 46755540), (487, 330275118), (488, 26537577), (489, 53075154), (492, 813456084), (493, 467595786),
    (494, 121735488), (496, 498029658), (497, 152169360), (498, 182603232), (499, 91301616), (500, 811289004),
    (501, 520517757), (502, 229746510), (503, 114873255), (504, 482226672), (505, 191455425), (506, 153164340),
    (508, 736894896), (509, 460346052), (510, 183797208), (511, 91898604), (512, 429713184), (513, 153164340),
    (514, 122531472), (517, 736894896), (518, 460346052), (519, 183797208), (520, 91898604), (521, 429713184),
    (522, 153164340), (523, 122531472), (525, 491831952), (526, 268718595), (527, 45605238), (529, 245915976),
    (530, 22802619), (532, 136815714), (534, 307181712), (536, 183494370), (537, 183494370), (538, 163072458),
    (539, 202423098), (540, 285703176), (541, 286570902), (542, 271910360)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node40_checked : check (⟨[(235, -1)], -1⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: rows) node40 = true :=
  by decide +kernel

private def node4 : Refutation 314 :=
  .split 235 0 node5 node40

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node4_checked : check (⟨[(255, 1)], 0⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: rows) node4 = true :=
  Bool.and_eq_true_iff.mpr ⟨node5_checked, node40_checked⟩

private def node42 : Refutation 314 :=
  (.combination [
    (0, 3643524), (1, 104897418), (4, 8288696), (5, 2673844), (11, 1469040), (13, 852888),
    (14, 852888), (15, 29400), (18, 2967480), (19, 823488), (20, 823488), (21, 823488),
    (22, 823488), (23, 2938080), (24, 852888), (25, 852888), (26, 852888), (28, 2967480),
    (35, 1469040), (36, 852888), (37, 852888), (38, 852888), (40, 2967480), (46, 1469040),
    (48, 852888), (49, 852888), (51, 852888), (52, 2967480), (59, 1469040), (60, 645552),
    (63, 645552), (64, 645552), (67, 645552), (70, 645552), (73, 645552), (79, 645552),
    (80, 645552), (81, 1469040), (82, 645552), (85, 645552), (90, 645552), (91, 645552),
    (92, 1469040), (93, 645552), (95, 645552), (103, 645552), (109, 1469040), (110, 8468864),
    (111, 3503524), (112, 350828), (114, 372776), (115, 350828), (117, 350828), (123, 350828),
    (130, 350828), (133, 626184), (134, 626184), (137, 350828), (140, 1349788), (142, 523248),
    (143, 275356), (147, 350828), (150, 1349788), (152, 523248), (153, 275356), (158, 998960),
    (161, 626184), (162, 172420), (166, 350828), (174, 372776), (175, 404180), (177, 21948),
    (178, 350828), (184, 573920), (185, 924748), (186, 201144), (187, 520568), (189, 849276),
    (190, 350828), (196, 573920), (197, 924748), (198, 201144), (199, 520568), (200, 849276),
    (201, 350828), (206, 648132), (207, 573920), (208, 924748), (209, 201144), (212, 746340),
    (213, 38000184), (214, 4734984), (215, 497524), (216, 5173708), (217, 5232508), (219, 90942876),
    (220, 8288696), (221, 10347416), (222, 3526732), (223, 5232508), (225, 90942876), (226, 8288696),
    (227, 10347416), (228, 3526732), (229, 80781390), (230, 11846630), (231, 12518228), (232, 1154776),
    (233, 89707644), (234, 9523928), (235, 10347416), (236, 3526732), (237, 90294099), (238, 10527068),
    (239, 9647063), (240, 3503524), (241, 96825204), (242, 10225352), (243, 8308808), (244, 3675268),
    (245, 91174104), (246, 10225352), (247, 9521348), (248, 3704668), (249, 6277768), (250, 91174104),
    (251, 10225352), (252, 9521348), (253, 3704668), (254, 6277768), (255, 3704668), (257, 5808432),
    (258, 469336), (262, 2985144), (264, 497524), (265, 2985144), (267, 497524), (269, 2816016),
    (271, 469336), (273, 2816016), (275, 469336), (278, 34900080), (279, 5816680), (296, 644524),
    (311, 2038866), (312, 2038866), (314, 100572), (316, 100572), (318, 1437408), (340, 102936),
    (341, 823488), (342, 102936), (343, 823488), (344, 1349788), (348, 102936), (350, 319424),
    (357, 1235232), (358, 125715), (362, 2134884), (363, 2134884), (365, 2134884), (366, 676500),
    (367, 595752), (368, 676500), (369, 676500), (372, 29400), (374, 852888), (375, 823488),
    (378, 852888), (379, 823488), (384, 852888), (389, 29400), (390, 645552), (391, 645552),
    (393, 645552), (395, 29400), (400, 645552), (402, 29400), (407, 645552), (410, 29400),
    (414, 723604), (418, 723604), (421, 404180), (422, 97420), (426, 1246852), (427, 523248),
    (429, 1447996), (430, 97420), (434, 1246852), (436, 523248), (437, 1447996), (438, 200356),
    (445, 1550932), (446, 1127784), (449, 701656), (451, 201144), (452, 201144), (454, 1648352),
    (457, 701656), (459, 1648352), (462, 701656), (464, 1648352), (465, 11994392), (466, 5997196),
    (469, 7232428), (470, 1235232), (471, 2470464), (472, 1235232), (474, 11994392), (475, 5997196),
    (478, 7232428), (479, 1235232), (480, 2470464), (481, 1235232), (483, 39094892), (484, 27731440),
    (485, 16367988), (486, 6159312), (487, 28403038), (488, 17039586), (489, 17711184), (490, 8174106),
    (492, 16935320), (493, 10114636), (494, 3293952), (496, 10938124), (497, 4117440), (498, 4940928),
    (499, 2470464), (500, 17567108), (501, 11423569), (502, 5280030), (503, 2640015), (504, 10543564),
    (505, 4400025), (506, 3520020), (508, 10225352), (509, 5591812), (510, 958272), (512, 5112676),
    (513, 479136), (515, 2874816), (517, 15857384), (518, 10040704), (519, 4224024), (520, 2112012),
    (521, 9336700), (522, 3520020), (523, 2816016), (525, 15857384), (526, 10040704), (527, 4224024),
    (528, 2112012), (529, 9336700), (530, 3520020), (531, 2816016), (534, 4771072), (536, 4771072),
    (537, 6520684), (538, 3656184), (539, 2738832), (540, 4547524), (541, 4586144), (542, 4586144)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node42_checked : check (⟨[(224, 1)], 21⟩ :: ⟨[(255, -1)], -1⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: rows) node42 = true :=
  by decide +kernel

private def node43 : Refutation 314 :=
  (.combination [
    (0, 691128), (1, 397360851), (4, 34699080), (5, 12554520), (12, 3129340), (13, 3690760),
    (14, 3690760), (15, 561420), (18, 561420), (19, 3129340), (20, 3129340), (21, 3129912),
    (22, 3129912), (24, 3690760), (25, 3690760), (26, 3691332), (28, 561420), (29, 572),
    (32, 572), (36, 3690760), (37, 3690760), (38, 3691332), (40, 561420), (41, 572),
    (44, 572), (48, 3690760), (49, 3690760), (51, 3691332), (52, 561420), (53, 572),
    (56, 572), (110, 32582280), (111, 12511140), (114, 2505190), (119, 5165262), (128, 5165262),
    (133, 2055272), (134, 2055272), (135, 3739742), (140, 5165262), (141, 5165262), (142, 2055272),
    (143, 2055272), (150, 5165262), (151, 5165262), (152, 2055272), (153, 2055272), (157, 5165262),
    (158, 5165262), (161, 2271128), (162, 2055272), (163, 388944), (172, 5165262), (174, 2491080),
    (175, 1425520), (177, 7656342), (183, 5165262), (184, 3109990), (185, 3109990), (186, 604800),
    (187, 1684470), (189, 10330524), (195, 5165262), (196, 3109990), (197, 3109990), (198, 604800),
    (199, 1684470), (200, 10330524), (206, 10330524), (207, 3109990), (208, 3109990), (209, 604800),
    (212, 10330524), (213, 137940332), (214, 23626800), (216, 22503960), (217, 23626800), (219, 386618508),
    (220, 34700796), (221, 38748096), (222, 16675848), (223, 23626800), (225, 386618508), (226, 34700796),
    (227, 38748096), (228, 16675848), (229, 357468495), (230, 47464767), (231, 48078066), (232, 7734822),
    (233, 373936968), (234, 37668816), (235, 39395664), (236, 16244136), (237, 313007940), (238, 35606280),
    (239, 32960280), (240, 12511140), (241, 329176860), (242, 34699080), (243, 28305720), (244, 12554520),
    (245, 315653940), (246, 34699080), (247, 32582280), (248, 13115940), (249, 21841110), (250, 315653940),
    (251, 34699080), (252, 32582280), (253, 13115940), (254, 21841110), (255, 13115940), (257, 20429910),
    (258, 1411200), (269, 8467200), (271, 1411200), (273, 8467200), (275, 1411200), (278, 116798040),
    (279, 19466340), (296, 2807100), (311, 7945989), (312, 7945989), (314, 302400), (316, 302400),
    (318, 4795020), (341, 2698200), (343, 2698200), (348, 215856), (350, 1065560), (357, 2968020),
    (358, 378000), (362, 9286590), (363, 9286590), (365, 9286590), (366, 5950398), (367, 2336478),
    (368, 5950398), (369, 5950398), (372, 561420), (374, 3691332), (375, 3129912), (376, 3129912),
    (378, 3691332), (379, 3129912), (380, 3129912), (384, 3691332), (387, 3129912), (389, 6820100),
    (392, 6258680), (395, 6820100), (399, 3128768), (402, 6820100), (406, 3128768), (410, 6820100),
    (413, 3128768), (414, 2505190), (418, 2505190), (422, 449918), (426, 4560462), (427, 2055272),
    (430, 449918), (434, 4560462), (436, 2055272), (438, 5615180), (439, 5165262), (440, 5165262),
    (443, 215856), (444, 215856), (445, 215856), (446, 3930710), (450, 14110), (451, 618910),
    (452, 618910), (454, 5615180), (459, 5615180), (464, 5615180), (465, 38748096), (466, 19374048),
    (468, 5396400), (469, 20723148), (470, 1349100), (471, 2698200), (472, 1349100), (474, 38748096),
    (475, 19374048), (477, 5396400), (478, 20723148), (479, 1349100), (480, 2698200), (481, 1349100),
    (483, 145903332), (484, 105560088), (485, 65216844), (486, 32608422), (487, 106173387), (488, 65830143),
    (489, 66443442), (490, 34448319), (492, 53210448), (493, 30058920), (494, 6907392), (496, 31785768),
    (497, 8634240), (498, 10361088), (499, 5180544), (500, 56774280), (501, 36325140), (502, 15876000),
    (503, 7938000), (504, 33679140), (505, 13230000), (506, 10584000), (508, 34699080), (509, 18947880),
    (510, 3196680), (512, 17349540), (513, 1598340), (515, 9590040), (517, 51633480), (518, 32167140),
    (519, 12700800), (520, 6350400), (521, 30050340), (522, 10584000), (523, 8467200), (525, 51633480),
    (526, 32167140), (527, 12700800), (528, 6350400), (529, 30050340), (530, 10584000), (531, 8467200),
    (534, 12857970), (536, 12857970), (537, 21583140), (538, 11446770), (539, 14120742), (540, 17928606),
    (541, 19286004), (542, 19286004)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node43_checked : check (⟨[(224, -1)], -22⟩ :: ⟨[(255, -1)], -1⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: rows) node43 = true :=
  by decide +kernel

private def node41 : Refutation 314 :=
  .split 224 21 node42 node43

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node41_checked : check (⟨[(255, -1)], -1⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: rows) node41 = true :=
  Bool.and_eq_true_iff.mpr ⟨node42_checked, node43_checked⟩

private def node3 : Refutation 314 :=
  .split 255 0 node4 node41

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node3_checked : check (⟨[(244, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: rows) node3 = true :=
  Bool.and_eq_true_iff.mpr ⟨node4_checked, node41_checked⟩

private def node47 : Refutation 314 :=
  (.combination [
    (0, 984385728), (1, 796564260), (2, 1568854440), (3, 3140484768), (5, 600031152), (6, 229543128),
    (7, 4045680), (10, 4045680), (13, 48721824), (14, 48721824), (15, 52767504), (20, 44676144),
    (21, 48721824), (23, 4045680), (25, 48721824), (26, 52767504), (28, 110187180), (31, 44676144),
    (32, 48721824), (34, 93814572), (35, 8281248), (37, 44676144), (38, 48721824), (39, 4045680),
    (40, 110187180), (43, 36584784), (44, 40630464), (46, 98050140), (48, 57419676), (51, 61465356),
    (54, 61465356), (57, 57419676), (61, 4045680), (68, 4045680), (70, 12137040), (71, 4045680),
    (78, 4045680), (81, 8091360), (86, 4045680), (87, 12137040), (89, 16182720), (90, 12137040),
    (95, 4045680), (97, 8091360), (99, 12743532), (100, 4045680), (106, 12137040), (110, 4652172),
    (111, 576931968), (112, 190127592), (117, 29788200), (120, 192884616), (122, 2330136), (125, 2330136),
    (126, 2643336), (128, 2643336), (129, 181060776), (130, 4973472), (132, 4973472), (134, 101056248),
    (135, 186532632), (136, 187911144), (137, 17224236), (139, 17224236), (140, 118593684), (141, 144493668),
    (142, 153387580), (143, 135817920), (144, 135817920), (147, 4973472), (149, 4973472), (150, 186532632),
    (151, 126956232), (152, 187911144), (153, 191506104), (154, 191506104), (157, 1378512), (158, 135817920),
    (159, 161717904), (162, 161717904), (163, 135817920), (168, 9493704), (169, 9493704), (171, 9493704),
    (172, 9493704), (173, 204708456), (178, 197858088), (180, 39281904), (181, 22272800), (184, 249390756),
    (185, 57066696), (186, 57066696), (187, 34793896), (188, 27278496), (190, 385769232), (196, 197858088),
    (201, 384390720), (203, 57066696), (204, 57066696), (205, 27278496), (206, 34793896), (207, 411669216),
    (208, 57066696), (209, 57066696), (211, 27278496), (213, 385769232), (214, 2464275096), (215, 321825600),
    (216, 66020040), (217, 358840896), (218, 370977936), (220, 7164849588), (221, 559817292), (222, 984385728),
    (223, 168443064), (224, 375708600), (226, 6254420760), (227, 490276800), (228, 1152828792), (230, 5841471240),
    (231, 796564260), (232, 1062085680), (234, 6456761172), (235, 784427220), (236, 1062085680), (237, 116643096),
    (238, 5499706779), (239, 628569828), (240, 580731723), (241, 218608704), (242, 5111398080), (243, 590569824),
    (244, 543196560), (245, 200538384), (246, 5512243800), (247, 578432784), (248, 476378160), (249, 212675424),
    (250, 344459976), (251, 5465619864), (252, 624305232), (253, 576931968), (254, 217406088), (255, 217406088),
    (256, 344459976), (258, 316923480), (259, 44404200), (260, 440558496), (262, 73426416), (263, 14122032),
    (265, 2353672), (269, 165218976), (272, 27536496), (278, 165218976), (280, 27536496), (285, 16867704),
    (288, 16867704), (300, 26348976), (301, 20449688), (303, 90294120), (312, 8091360), (315, 5467212),
    (317, 5467212), (318, 8091360), (321, 76540968), (322, 8091360), (335, 359525880), (342, 207265536),
    (345, 25899984), (346, 265521420), (348, 46972392), (349, 25899984), (352, 17009104), (359, 13293459),
    (363, 119647512), (365, 119647512), (366, 131784552), (373, 8091360), (375, 8091360), (377, 8091360),
    (378, 8091360), (379, 12137040), (380, 12137040), (382, 102095820), (383, 110187180), (384, 110187180),
    (386, 98050140), (387, 110187180), (388, 110187180), (390, 105535008), (393, 97443648), (394, 8091360),
    (395, 8091360), (396, 105535008), (400, 97443648), (403, 97443648), (404, 12137040), (405, 12137040),
    (406, 12137040), (407, 105535008), (412, 8091360), (413, 8091360), (416, 14894100), (419, 2643336),
    (424, 44682300), (427, 118593684), (428, 160632648), (433, 2643336), (435, 186532632), (436, 85476384),
    (437, 186532632), (440, 160632648), (441, 118593684), (445, 25899984), (446, 25899984), (448, 42567296),
    (451, 9493704), (452, 86854896), (455, 17784792), (457, 17784792), (461, 86854896), (462, 9493704),
    (464, 86854896), (466, 1228610784), (467, 619933656), (468, 11256528), (469, 192819072), (470, 837236556),
    (471, 228559428), (472, 445862328), (473, 222931164), (475, 4611315168), (476, 3458486376), (477, 2305657584),
    (478, 1152828792), (479, 4121038368), (480, 2968209576), (481, 3630761568), (483, 2650207968), (484, 1593128520),
    (485, 796564260), (488, 796564260), (493, 2437850304), (494, 1539380112), (495, 640909920), (497, 1770066180),
    (498, 871595988), (499, 1102282056), (500, 551141028), (501, 1011274668), (502, 649151649), (503, 287028630),
    (504, 143514315), (505, 601313544), (506, 239190525), (507, 191352420), (509, 969555936), (510, 626897760),
    (511, 284239584), (512, 142119792), (513, 579524496), (514, 236866320), (515, 189493056), (518, 578432784),
    (519, 314730048), (520, 51027312), (522, 289216392), (523, 25513656), (525, 153081936), (526, 1003291344),
    (527, 643765464), (528, 284239584), (529, 142119792), (530, 596392200), (531, 236866320), (532, 189493056),
    (535, 229927128), (537, 431173224), (538, 242670660), (539, 223225524), (540, 311117472), (541, 674776104),
    (542, 640366264), (543, 717543792)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node47_checked : check (⟨[(250, 1)], 0⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(244, -1)], -1⟩ :: ⟨[(224, 1)], 25⟩ :: rows) node47 = true :=
  by decide +kernel

private def node48 : Refutation 314 :=
  (.combination [
    (0, 12), (3, 8), (5, 2), (6, 1), (111, 2), (112, 1),
    (214, 9), (216, 1), (218, 1), (220, 21), (221, 2), (222, 2),
    (223, 1), (224, 1), (226, 21), (227, 2), (228, 2), (230, 21),
    (231, 2), (232, 2), (233, 1), (234, 21), (235, 2), (236, 2),
    (237, 1), (238, 21), (239, 2), (240, 2), (241, 1), (246, 21),
    (247, 2), (248, 2), (249, 1), (251, 21), (252, 2), (253, 2),
    (254, 1), (255, 1), (257, 1), (259, 1), (264, 6), (265, 1),
    (267, 6), (268, 1), (285, 1), (310, 1), (335, 1), (466, 2),
    (467, 1), (470, 1), (475, 8), (476, 6), (477, 4), (478, 2),
    (479, 7), (480, 5), (481, 6), (483, 6), (484, 2), (485, 1),
    (488, 1), (493, 2), (494, 1), (497, 1), (501, 2), (502, 1),
    (505, 1), (518, 2), (519, 1), (522, 1), (526, 2), (527, 1),
    (530, 1), (537, 1), (542, 1), (543, 1)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node48_checked : check (⟨[(250, -1)], -1⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(244, -1)], -1⟩ :: ⟨[(224, 1)], 25⟩ :: rows) node48 = true :=
  by decide +kernel

private def node46 : Refutation 314 :=
  .split 250 0 node47 node48

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node46_checked : check (⟨[(254, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(244, -1)], -1⟩ :: ⟨[(224, 1)], 25⟩ :: rows) node46 = true :=
  Bool.and_eq_true_iff.mpr ⟨node47_checked, node48_checked⟩

private def node49 : Refutation 314 :=
  (.combination [
    (0, 330252664), (2, 330252664), (4, 50608696), (5, 35898704), (6, 78952), (7, 78952),
    (9, 78952), (12, 4811240), (13, 78952), (14, 157904), (19, 78952), (20, 157904),
    (24, 78952), (25, 157904), (30, 78952), (31, 157904), (37, 78952), (43, 78952),
    (49, 78952), (55, 78952), (60, 4811240), (63, 4732288), (64, 4811240), (67, 4732288),
    (70, 4811240), (73, 4732288), (76, 3299400), (78, 3220448), (79, 1511840), (80, 1511840),
    (82, 4732288), (85, 4811240), (86, 114480), (87, 114480), (88, 4846768), (89, 4767816),
    (90, 43424), (93, 4846768), (95, 4767816), (96, 43424), (99, 3378352), (102, 3299400),
    (103, 1468416), (105, 1468416), (110, 57845296), (111, 20156216), (119, 21259088), (121, 2521444),
    (124, 2521444), (127, 236856), (128, 18737644), (129, 2521444), (131, 2521444), (133, 16000396),
    (134, 18186208), (135, 18737644), (136, 2521444), (138, 2521444), (139, 16000396), (140, 18186208),
    (141, 18737644), (142, 18521840), (143, 18521840), (146, 2758300), (148, 2758300), (149, 17949352),
    (150, 17949352), (151, 18500788), (152, 20707652), (153, 20707652), (156, 551436), (157, 20707652),
    (158, 20707652), (160, 551436), (161, 20707652), (162, 18521840), (172, 23780532), (177, 23780532),
    (183, 23780532), (184, 2737248), (185, 2737248), (186, 2737248), (187, 2737248), (188, 1183728),
    (189, 42518176), (195, 24017388), (200, 41966740), (206, 41966740), (207, 1553520), (208, 1553520),
    (209, 1553520), (210, 1553520), (212, 41334448), (213, 255263624), (214, 22057184), (215, 14157328),
    (216, 22372992), (217, 35135432), (219, 692621760), (220, 50371840), (221, 113410816), (222, 7108872),
    (223, 21820328), (224, 14315232), (225, 653207136), (226, 50608696), (227, 120519688), (229, 653207136),
    (230, 50608696), (231, 120519688), (233, 698231772), (234, 50608696), (235, 119968252), (236, 1553520),
    (237, 551760531), (238, 67360852), (239, 60598747), (240, 20156216), (241, 266322168), (242, 37043568),
    (243, 29846448), (244, 7702416), (245, 534333408), (246, 62568448), (247, 55371328), (248, 20464856),
    (249, 11947824), (250, 534322008), (251, 63689584), (252, 57845296), (253, 20156216), (254, 21709736),
    (255, 21709736), (258, 26000504), (262, 76574640), (264, 12762440), (268, 21638736), (269, 21638736),
    (271, 7212912), (284, 13999424), (286, 1236984), (303, 157904), (314, 772812), (316, 772812),
    (318, 1191624), (320, 1191624), (321, 812288), (323, 654384), (324, 157904), (334, 36135560),
    (337, 36135560), (338, 1183728), (341, 29263544), (347, 34582040), (348, 2185812), (358, 2753451),
    (362, 946872), (376, 1511840), (379, 157904), (380, 43424), (382, 157904), (383, 43424),
    (386, 157904), (387, 1511840), (389, 9780384), (390, 1511840), (391, 43424), (392, 9780384),
    (393, 1511840), (394, 43424), (395, 9780384), (399, 8268544), (402, 9622480), (404, 1468416),
    (405, 114480), (406, 9736960), (407, 1468416), (409, 114480), (410, 9736960), (412, 157904),
    (413, 8268544), (426, 16000396), (427, 16000396), (432, 236856), (434, 17949352), (435, 2185812),
    (436, 18186208), (438, 2185812), (439, 17949352), (440, 18186208), (444, 2185812), (445, 1002084),
    (451, 2737248), (454, 2737248), (463, 1553520), (464, 1553520), (465, 158834128), (466, 81795728),
    (467, 4757328), (468, 22618432), (469, 115571160), (470, 38532760), (471, 72308192), (472, 36154096),
    (474, 482078752), (475, 361559064), (476, 241039376), (477, 120519688), (478, 431470056), (479, 310950368),
    (480, 380861360), (482, 279643968), (483, 482078752), (484, 361559064), (485, 241039376), (486, 120519688),
    (487, 431470056), (488, 310950368), (489, 380861360), (491, 279643968), (492, 193113664), (493, 109280972),
    (494, 25448280), (495, 46915228), (496, 144058488), (497, 60225796), (498, 95003312), (499, 47501656),
    (500, 121457692), (501, 81015161), (502, 40572630), (503, 20286315), (504, 74253056), (505, 33810525),
    (506, 27048420), (508, 73171296), (509, 51027264), (510, 28883232), (511, 14441616), (512, 45021768),
    (513, 22877736), (514, 16872240), (517, 98696176), (518, 63789704), (519, 28883232), (520, 14441616),
    (521, 57784208), (522, 22877736), (523, 16872240), (525, 110443888), (526, 72754808), (527, 35065728),
    (528, 17532864), (529, 66910520), (530, 29221440), (531, 23377152), (534, 21109936), (535, 3552840),
    (536, 43482688), (537, 43482688), (538, 11679576), (539, 33775432), (540, 67962036), (541, 80724476),
    (542, 70068896)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node49_checked : check (⟨[(254, -1)], -1⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(244, -1)], -1⟩ :: ⟨[(224, 1)], 25⟩ :: rows) node49 = true :=
  by decide +kernel

private def node45 : Refutation 314 :=
  .split 254 0 node46 node49

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node45_checked : check (⟨[(255, 1)], 0⟩ :: ⟨[(244, -1)], -1⟩ :: ⟨[(224, 1)], 25⟩ :: rows) node45 = true :=
  Bool.and_eq_true_iff.mpr ⟨node46_checked, node49_checked⟩

private def node50 : Refutation 314 :=
  (.combination [
    (0, 40117181790), (1, 13364328240), (3, 2278678272), (4, 1163384034), (5, 49670650), (7, 111376398),
    (8, 49670650), (9, 49670650), (11, 90031142), (12, 161047048), (13, 210717698), (17, 191637036),
    (19, 49670650), (23, 161047048), (24, 210717698), (27, 208792520), (30, 49670650), (35, 161047048),
    (36, 210717698), (39, 208792520), (42, 49670650), (45, 82374920), (47, 161047048), (48, 210717698),
    (51, 191637036), (54, 49670650), (59, 187447264), (62, 120621130), (63, 9244732), (66, 90031142),
    (67, 40425918), (68, 212831980), (69, 170291780), (72, 137776614), (75, 49670650), (79, 90031142),
    (81, 170291780), (84, 137776614), (87, 222076712), (88, 172406062), (92, 170291780), (94, 120621130),
    (95, 17155484), (96, 17155484), (98, 49670650), (104, 172406062), (109, 2253768732), (110, 932107344),
    (115, 17261644), (118, 932107344), (120, 34338780), (123, 34338780), (124, 483141144), (127, 897768564),
    (128, 517479924), (130, 517479924), (132, 274777996), (133, 414627420), (134, 414627420), (135, 42969602),
    (137, 42969602), (138, 766549962), (139, 871876098), (140, 871876098), (141, 809519564), (142, 809519564),
    (145, 34338780), (147, 34338780), (148, 897768564), (149, 863245276), (150, 897768564), (151, 932107344),
    (152, 932107344), (156, 914845700), (157, 914845700), (160, 914845700), (161, 809519564), (171, 966446124),
    (176, 1449587268), (178, 17261644), (179, 17261644), (182, 992338590), (183, 122587780), (184, 122587780),
    (185, 105326136), (186, 105326136), (187, 96060732), (188, 1864214688), (194, 966446124), (199, 1864214688),
    (201, 17261644), (202, 17261644), (205, 1864214688), (206, 26527048), (207, 26527048), (208, 9265404),
    (209, 9265404), (211, 1768153956), (212, 10472473928), (213, 1795537128), (215, 1003913820), (216, 1795537128),
    (218, 27887282640), (219, 2278678272), (220, 4682327424), (221, 367763340), (222, 1795537128), (224, 27529132092),
    (225, 2278678272), (226, 5050090764), (228, 29868758970), (229, 4411165422), (230, 4998305832), (231, 51784932),
    (232, 28203261048), (233, 2278678272), (234, 4998305832), (235, 61050336), (236, 24404597757), (237, 2881129116),
    (238, 2626900509), (239, 932107344), (240, 16825403184), (241, 2080819320), (242, 1636804404), (243, 584808444),
    (244, 23653904772), (245, 2841020064), (246, 2201983800), (247, 852523185), (248, 895327788), (249, 22041429836),
    (250, 2383620080), (251, 2253768732), (252, 932107344), (253, 941372748), (254, 993157680), (256, 137371584),
    (257, 970377636), (258, 3946800744), (260, 657800124), (267, 519831252), (268, 1084507242), (270, 267389749),
    (277, 7252956720), (278, 1208826120), (283, 308482164), (310, 871876098), (311, 871876098), (313, 13369684),
    (315, 30525168), (316, 130457060), (317, 144142872), (318, 17155484), (319, 236695227), (320, 30525168),
    (322, 13369684), (326, 106323527), (333, 1312395984), (337, 96060732), (340, 944632644), (346, 1251345648),
    (347, 105326136), (352, 55634814), (357, 373131777), (371, 322094096), (373, 322094096), (375, 90031142),
    (377, 322094096), (383, 322094096), (386, 90031142), (387, 208792520), (388, 488196104), (391, 148946524),
    (392, 281668178), (394, 471040620), (395, 23270434), (398, 189372442), (399, 109262116), (401, 471040620),
    (402, 195676496), (403, 172406062), (404, 82374920), (405, 361778504), (406, 281668178), (409, 471040620),
    (410, 40425918), (412, 189372442), (414, 8630822), (417, 483141144), (422, 25892466), (425, 766549962),
    (426, 309301284), (433, 897768564), (434, 139849424), (435, 414627420), (437, 105326136), (438, 897768564),
    (439, 871876098), (443, 105326136), (444, 9265404), (446, 34523288), (450, 139849424), (453, 105326136),
    (459, 34523288), (462, 43788692), (463, 9265404), (464, 6908133048), (465, 3538201608), (466, 168270168),
    (468, 4997218116), (469, 1627286676), (470, 3086303184), (471, 1543151592), (473, 20200363056), (474, 15150272292),
    (475, 10100181528), (476, 5050090764), (477, 17921684784), (478, 12871594020), (479, 15643006512), (481, 11085649968),
    (482, 19682513736), (483, 14735992836), (484, 9789471936), (485, 4894735968), (486, 15323133246), (487, 10376612346),
    (488, 10963752756), (489, 6656157198), (491, 8748411072), (492, 5062501224), (493, 1376591376), (494, 1505768808),
    (495, 6530783136), (496, 2844873288), (497, 4313155200), (498, 2156577600), (499, 4914957972), (500, 3220164807),
    (501, 1525371642), (502, 762685821), (503, 2965936200), (504, 1271143035), (505, 1016914428), (507, 3038366952),
    (508, 1986370992), (509, 934375032), (510, 467187516), (511, 1686498948), (512, 634502988), (513, 334630944),
    (516, 3692796090), (517, 2343335475), (518, 993874860), (519, 496937430), (520, 1940994438), (521, 591533823),
    (522, 189192786), (524, 3422430864), (525, 2100769476), (526, 779108088), (527, 389554044), (528, 1970918128),
    (529, 649256740), (530, 519405392), (533, 1005429248), (534, 497509036), (535, 2003535660), (536, 1830706900),
    (537, 521969428), (538, 1459016508), (539, 3289363192), (540, 3097442568), (541, 3220030348)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node50_checked : check (⟨[(255, -1)], -1⟩ :: ⟨[(244, -1)], -1⟩ :: ⟨[(224, 1)], 25⟩ :: rows) node50 = true :=
  by decide +kernel

private def node44 : Refutation 314 :=
  .split 255 0 node45 node50

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node44_checked : check (⟨[(244, -1)], -1⟩ :: ⟨[(224, 1)], 25⟩ :: rows) node44 = true :=
  Bool.and_eq_true_iff.mpr ⟨node45_checked, node50_checked⟩

private def node2 : Refutation 314 :=
  .split 244 0 node3 node44

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node2_checked : check (⟨[(224, 1)], 25⟩ :: rows) node2 = true :=
  Bool.and_eq_true_iff.mpr ⟨node3_checked, node44_checked⟩

private def node51 : Refutation 314 :=
  (.combination [
    (0, 758464), (1, 667408), (2, 620816), (3, 4368), (9, 102032), (10, 8736),
    (11, 11648), (16, 4368), (17, 8736), (21, 4368), (22, 8736), (28, 4368),
    (33, 4368), (34, 8736), (40, 4368), (46, 4368), (51, 1008), (57, 97664),
    (60, 93296), (61, 93296), (64, 97664), (65, 8736), (66, 8736), (67, 93296),
    (70, 97664), (71, 8736), (72, 8736), (73, 106400), (75, 102032), (79, 93296),
    (82, 97664), (83, 8736), (84, 8736), (85, 106400), (86, 102032), (90, 106400),
    (92, 102032), (96, 102032), (99, 97664), (107, 676480), (108, 332192), (125, 3720),
    (132, 3720), (138, 3720), (148, 3720), (163, 3720), (166, 3720), (170, 3720),
    (173, 3720), (175, 3720), (178, 3720), (183, 3720), (184, 3720), (187, 3720),
    (190, 3720), (195, 3720), (196, 3720), (201, 3720), (202, 3720), (210, 3026016),
    (211, 633920), (213, 647024), (214, 647024), (216, 7057680), (217, 667408), (218, 676480),
    (219, 332192), (220, 647024), (222, 7057680), (223, 667408), (224, 676480), (225, 332192),
    (226, 7057680), (227, 667408), (228, 676480), (229, 332192), (230, 7052640), (231, 680512),
    (232, 676480), (233, 332192), (234, 8395527), (235, 990244), (236, 903199), (237, 321032),
    (238, 8395092), (239, 973504), (240, 893068), (241, 327824), (242, 8395092), (243, 973504),
    (244, 893068), (245, 327824), (246, 332192), (247, 8395092), (248, 973504), (249, 893068),
    (250, 327824), (251, 332192), (252, 332192), (254, 276528), (255, 55664), (266, 291648),
    (268, 48608), (269, 291648), (272, 48608), (274, 291648), (276, 48608), (290, 7280),
    (295, 7280), (300, 7280), (310, 5376), (311, 9948), (313, 9948), (314, 8736),
    (315, 648), (316, 8736), (317, 648), (318, 8736), (319, 648), (322, 1456),
    (327, 295680), (331, 295680), (334, 295680), (336, 288624), (338, 6048), (340, 6048),
    (342, 6048), (355, 215559), (356, 205428), (357, 205428), (358, 205428), (362, 4368),
    (363, 301728), (364, 314832), (365, 314832), (366, 314832), (371, 8736), (372, 8736),
    (375, 8736), (376, 8736), (378, 8736), (379, 8736), (381, 3360), (382, 3360),
    (383, 3360), (384, 3360), (386, 211344), (389, 204064), (392, 204064), (393, 8736),
    (394, 8736), (395, 8736), (396, 212800), (399, 204064), (400, 8736), (401, 8736),
    (402, 8736), (403, 212800), (404, 8736), (405, 8736), (406, 8736), (407, 212800),
    (410, 204064), (446, 3720), (448, 3720), (449, 3720), (450, 3720), (451, 3720),
    (453, 3720), (454, 3720), (456, 3720), (457, 3720), (459, 3720), (462, 676480),
    (463, 338240), (465, 12096), (466, 341264), (467, 3024), (468, 6048), (469, 3024),
    (471, 676480), (472, 338240), (474, 12096), (475, 341264), (476, 3024), (477, 6048),
    (478, 3024), (480, 676480), (481, 338240), (483, 12096), (484, 341264), (485, 3024),
    (486, 6048), (487, 3024), (489, 712768), (490, 368480), (491, 24192), (492, 12096),
    (493, 364448), (494, 20160), (495, 16128), (497, 1686604), (498, 1104437), (499, 522270),
    (500, 261135), (501, 1017392), (502, 435225), (503, 348180), (505, 1605328), (506, 1040084),
    (507, 474840), (508, 237420), (509, 960296), (510, 395052), (511, 315264), (514, 1605328),
    (515, 1040084), (516, 474840), (517, 237420), (518, 960296), (519, 395052), (520, 315264),
    (522, 1605328), (523, 1040084), (524, 474840), (525, 237420), (526, 960296), (527, 395052),
    (528, 315264), (531, 654416), (533, 654416), (534, 654416), (535, 585648), (536, 46280),
    (537, 33176), (538, 33176), (539, 33176)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node51_checked : check (⟨[(224, -1)], -26⟩ :: rows) node51 = true :=
  by decide +kernel

private def certificate : Refutation 314 :=
  .split 224 25 node2 node51

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem checked : check (rows) certificate = true :=
  Bool.and_eq_true_iff.mpr ⟨node2_checked, node51_checked⟩

private theorem no_profile (x : Fin 314 → ℤ) (h : ∀ r ∈ rows, lhs x r ≤ r.rhs) : False :=
  false_of_checked x rows certificate checked h

open D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
open Q9DisconnectedRowCatalogue

def layout : Bool → Finset Q9MonochromaticProfiles.Mask
  | false => {0, 1, 2, 4}
  | true => {11, 13, 14, 15}

private def exposures : List (Bool × Q9MonochromaticProfiles.Mask) := [(false, 0), (false, 1), (false, 2), (false, 4), (true, 11), (true, 13), (true, 14), (true, 15)]

private def columns : Vector Q9ProfileRows.Variable 314 :=
  ⟨profileColumns layout exposures, by decide +kernel⟩

private def specs : List Spec := [
  .chosenSum false true,
  .oppositeSum false true,
  .freeSum false true,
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
  .chosenDegree false 1 false,
  .oppositeDegree false 1 true,
  .edgeTarget false 1 1,
  .edgeTarget false 1 2,
  .edgeTarget false 1 3,
  .chosenDegree false 2 false,
  .oppositeDegree false 2 true,
  .edgeTarget false 2 0,
  .edgeTarget false 2 2,
  .edgeTarget false 2 3,
  .chosenDegree false 3 true,
  .chosenDegree false 3 false,
  .oppositeDegree false 3 true,
  .oppositeDegree false 3 false,
  .edgeSource false 3 2,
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
  .oppositeDegree false 5 false,
  .edgeTarget false 5 1,
  .edgeTarget false 5 3,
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
  .edgeTarget false 7 3,
  .chosenDegree false 8 true,
  .chosenDegree false 8 false,
  .oppositeDegree false 8 true,
  .oppositeDegree false 8 false,
  .chosenDegree false 9 true,
  .chosenDegree false 9 false,
  .oppositeDegree false 9 true,
  .oppositeDegree false 9 false,
  .edgeTarget false 9 1,
  .edgeTarget false 9 2,
  .chosenDegree false 10 true,
  .chosenDegree false 10 false,
  .oppositeDegree false 10 true,
  .oppositeDegree false 10 false,
  .edgeTarget false 10 0,
  .edgeTarget false 10 2,
  .chosenDegree false 11 true,
  .oppositeDegree false 11 true,
  .oppositeDegree false 11 false,
  .edgeSource false 11 0,
  .edgeSource false 11 1,
  .edgeSource false 11 3,
  .chosenDegree false 12 true,
  .chosenDegree false 12 false,
  .oppositeDegree false 12 true,
  .oppositeDegree false 12 false,
  .edgeTarget false 12 0,
  .edgeTarget false 12 1,
  .chosenDegree false 13 true,
  .oppositeDegree false 13 false,
  .edgeSource false 13 0,
  .edgeSource false 13 2,
  .edgeSource false 13 3,
  .chosenDegree false 14 true,
  .oppositeDegree false 14 true,
  .oppositeDegree false 14 false,
  .edgeSource false 14 1,
  .edgeSource false 14 2,
  .edgeSource false 14 3,
  .chosenDegree false 15 true,
  .chosenDegree false 15 false,
  .oppositeDegree false 15 true,
  .oppositeDegree false 15 false,
  .edgeSource false 15 0,
  .edgeTarget false 15 0,
  .edgeSource false 15 1,
  .edgeTarget false 15 1,
  .edgeSource false 15 2,
  .edgeTarget false 15 2,
  .edgeSource false 15 3,
  .chosenSum true true,
  .oppositeSum true true,
  .freeSum true true,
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
  .edgeSource true 0 3,
  .chosenDegree true 1 true,
  .oppositeDegree true 1 true,
  .oppositeDegree true 1 false,
  .edgeTarget true 1 0,
  .edgeSource true 1 1,
  .edgeSource true 1 2,
  .edgeSource true 1 3,
  .chosenDegree true 2 true,
  .oppositeDegree true 2 true,
  .oppositeDegree true 2 false,
  .edgeSource true 2 0,
  .edgeSource true 2 2,
  .edgeSource true 2 3,
  .chosenDegree true 3 true,
  .oppositeDegree true 3 false,
  .edgeTarget true 3 0,
  .edgeTarget true 3 1,
  .chosenDegree true 4 true,
  .oppositeDegree true 4 true,
  .oppositeDegree true 4 false,
  .edgeSource true 4 0,
  .edgeSource true 4 1,
  .edgeSource true 4 3,
  .chosenDegree true 5 true,
  .oppositeDegree true 5 false,
  .edgeTarget true 5 0,
  .edgeTarget true 5 2,
  .edgeSource true 5 3,
  .chosenDegree true 6 true,
  .oppositeDegree true 6 false,
  .edgeSource true 6 0,
  .edgeSource true 6 3,
  .chosenDegree true 7 true,
  .oppositeDegree true 7 false,
  .edgeTarget true 7 0,
  .edgeTarget true 7 1,
  .edgeTarget true 7 2,
  .chosenDegree true 8 true,
  .chosenDegree true 8 false,
  .oppositeDegree true 8 true,
  .oppositeDegree true 8 false,
  .edgeSource true 8 0,
  .edgeSource true 8 2,
  .edgeTarget true 8 3,
  .chosenDegree true 9 true,
  .chosenDegree true 9 false,
  .oppositeDegree true 9 true,
  .oppositeDegree true 9 false,
  .edgeTarget true 9 3,
  .chosenDegree true 10 true,
  .chosenDegree true 10 false,
  .oppositeDegree true 10 true,
  .oppositeDegree true 10 false,
  .edgeTarget true 10 1,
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
  .edgeTarget true 12 2,
  .edgeTarget true 12 3,
  .chosenDegree true 13 false,
  .oppositeDegree true 13 true,
  .edgeTarget true 13 0,
  .edgeTarget true 13 2,
  .edgeTarget true 13 3,
  .chosenDegree true 14 true,
  .chosenDegree true 14 false,
  .oppositeDegree true 14 true,
  .edgeTarget true 14 1,
  .edgeTarget true 14 2,
  .edgeTarget true 14 3,
  .chosenDegree true 15 false,
  .oppositeDegree true 15 true,
  .edgeTarget true 15 0,
  .edgeTarget true 15 1,
  .edgeTarget true 15 2,
  .edgeTarget true 15 3,
  .directionSum true,
  .totalCap 0,
  .exposedJoint false 0,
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
  .exposedJoint true 14,
  .totalCap 15,
  .exposedJoint true 15,
  .exposureLink false 1 1,
  .exposureLink false 1 2,
  .exposureCap false 1,
  .exposureLink false 2 0,
  .exposureLink false 2 2,
  .exposureCap false 2,
  .exposureLink false 4 0,
  .exposureLink false 4 1,
  .exposureCap false 4,
  .exposureLink true 11 1,
  .exposureLink true 11 0,
  .exposureLink true 11 3,
  .exposureCap true 11,
  .exposureLink true 13 2,
  .exposureLink true 13 0,
  .exposureLink true 13 3,
  .exposureCap true 13,
  .exposureLink true 14 2,
  .exposureLink true 14 1,
  .exposureLink true 14 3,
  .exposureCap true 14,
  .exposureLink true 15 3,
  .exposureCap true 15,
  .midpointBank 1 11 9 3 1,
  .midpointBank 1 13 9 3 2,
  .midpointJoint 1 11 9 3 1,
  .midpointJoint 1 13 9 3 2,
  .midpointJoint 2 11 10 3 0,
  .midpointJoint 2 14 10 3 2,
  .midpointJoint 2 14 6 2 3,
  .midpointJoint 4 13 12 3 0,
  .midpointJoint 4 14 12 3 1,
  .midpointJoint 4 14 6 1 3,
  .crossOpposite false 0 3,
  .edgeOverlap false 1 0,
  .crossOpposite false 1 1,
  .crossOpposite false 1 2,
  .crossOpposite false 1 3,
  .crossOpposite false 2 0,
  .edgeOverlap false 2 1,
  .crossOpposite false 2 2,
  .crossOpposite false 2 3,
  .crossOpposite false 4 0,
  .crossOpposite false 4 1,
  .edgeOverlap false 4 2,
  .crossOpposite false 4 3,
  .mixedFree false 3,
  .receiver false 3,
  .mixedFiveOpposite false 3,
  .mixedFree false 5,
  .receiver false 5,
  .mixedFiveOpposite false 5,
  .mixedFree false 6,
  .mixedFiveOpposite false 6,
  .mixedFree false 7,
  .mixedFree false 8,
  .receiver false 8,
  .mixedFiveOpposite false 8,
  .mixedFree false 9,
  .receiver false 9,
  .mixedFree false 10,
  .receiver false 10,
  .mixedFree false 12,
  .receiver false 12,
  .mixedFiveOpposite false 12,
  .oppositeZero false 0,
  .exposedFree false 0 3,
  .exposedForeign false 0 3,
  .crossOpposite true 11 0,
  .crossOpposite true 11 1,
  .edgeOverlap true 11 2,
  .crossOpposite true 11 3,
  .crossOpposite true 13 0,
  .edgeOverlap true 13 1,
  .crossOpposite true 13 2,
  .crossOpposite true 13 3,
  .crossOpposite true 14 1,
  .crossOpposite true 14 2,
  .crossOpposite true 14 3,
  .edgeOverlap true 15 2,
  .crossOpposite true 15 3,
  .mixedFree true 3,
  .receiver true 3,
  .mixedFree true 5,
  .receiver true 5,
  .mixedFree true 6,
  .receiver true 6,
  .mixedFree true 7,
  .receiver true 7,
  .mixedFiveOpposite true 7,
  .mixedFree true 8,
  .mixedFree true 9,
  .mixedFree true 10,
  .mixedFree true 12,
  .oppositeZero true 15,
  .exposedFree true 15 3,
  .chosenLowerMixed false 3,
  .chosenLowerMixed false 5,
  .chosenLowerMixed false 7,
  .chosenLowerMixed true 8,
  .chosenLowerMixed true 9,
  .chosenLowerMixed true 10,
  .chosenLowerMixed true 12,
  .nonneg (.opposite false 11),
  .nonneg (.opposite false 13),
  .nonneg (.opposite false 14),
  .nonneg (.opposite false 15),
  .nonneg (.opposite true 0),
  .nonneg (.opposite true 1),
  .nonneg (.opposite true 2),
  .nonneg (.opposite true 4),
  .nonneg (.free false 11),
  .nonneg (.free false 13),
  .nonneg (.edge false 1 0),
  .nonneg (.edge false 2 1),
  .nonneg (.edge false 3 0),
  .nonneg (.edge false 3 1),
  .nonneg (.edge false 3 3),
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
  .nonneg (.edge false 8 0),
  .nonneg (.edge false 8 3),
  .nonneg (.edge false 9 1),
  .nonneg (.edge false 9 2),
  .nonneg (.edge false 9 3),
  .nonneg (.edge false 10 0),
  .nonneg (.edge false 10 2),
  .nonneg (.edge false 10 3),
  .nonneg (.edge false 11 0),
  .nonneg (.edge false 11 1),
  .nonneg (.edge false 11 2),
  .nonneg (.edge false 11 3),
  .nonneg (.edge false 12 0),
  .nonneg (.edge false 12 1),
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
  .nonneg (.edge false 15 2),
  .nonneg (.edge false 15 3),
  .nonneg (.edge true 0 0),
  .nonneg (.edge true 0 1),
  .nonneg (.edge true 0 2),
  .nonneg (.edge true 0 3),
  .nonneg (.edge true 1 0),
  .nonneg (.edge true 1 1),
  .nonneg (.edge true 1 2),
  .nonneg (.edge true 1 3),
  .nonneg (.edge true 2 0),
  .nonneg (.edge true 2 1),
  .nonneg (.edge true 2 2),
  .nonneg (.edge true 2 3),
  .nonneg (.edge true 3 0),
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
  .nonneg (.edge true 7 0),
  .nonneg (.edge true 7 1),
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
  .nonneg (.edge true 11 2),
  .nonneg (.edge true 12 0),
  .nonneg (.edge true 12 1),
  .nonneg (.edge true 12 2),
  .nonneg (.edge true 12 3),
  .nonneg (.edge true 13 1),
  .nonneg (.edge true 14 0),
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
  .nonneg (.mix 9 5 1),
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
  .nonneg (.mix 12 5 1),
  .chosenZero false 11,
  .chosenUpperMixed false 12,
  .chosenZero false 13,
  .chosenZero false 14,
  .chosenZero false 15,
  .chosenZero true 0,
  .chosenZero true 1,
  .chosenZero true 2,
  .chosenZero true 4,
  .chosenUpperMixed true 6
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

end Q9DisconnectedEightReplay43
