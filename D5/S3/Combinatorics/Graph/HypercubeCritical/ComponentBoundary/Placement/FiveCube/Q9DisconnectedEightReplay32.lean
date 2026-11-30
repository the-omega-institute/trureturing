/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9DisconnectedEightReplay32
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact integer refutation for a disconnected eight-pure representative. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9IntegerProfileReplay
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9DisconnectedRowCatalogue

-- Generated from disconnected-exact.jsonl line 32 by generate.py.
-- Pure false masks [0, 1, 2, 4, 9] and pure true masks [7, 14, 15].
-- Row comments name the source and its explicit colour, mask and axis arguments.
-- Lean checks the annotations against the exact sparse rows and layout.

/-! Verified row and integer certificates for a transverse orbit representative. -/

set_option autoImplicit false

namespace Q9DisconnectedEightReplay32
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
  -- 6 matrix[4] upper · Q9ProfileRows.edge_sum(false, 1) [equality, left ≤ right]
  ⟨[(97, 1), (101, 1), (105, 1), (109, 1), (113, 1), (117, 1), (121, 1), (125, 1), (129, 1), (133, 1), (137, 1), (141, 1), (145, 1), (149, 1), (153, 1), (157, 1), (224, -1)], 0⟩,
  -- 7 matrix[5] lower · Q9ProfileRows.edge_sum(false, 2) [equality, right ≤ left]
  ⟨[(98, -1), (102, -1), (106, -1), (110, -1), (114, -1), (118, -1), (122, -1), (126, -1), (130, -1), (134, -1), (138, -1), (142, -1), (146, -1), (150, -1), (154, -1), (158, -1), (224, 1)], 0⟩,
  -- 8 matrix[5] upper · Q9ProfileRows.edge_sum(false, 2) [equality, left ≤ right]
  ⟨[(98, 1), (102, 1), (106, 1), (110, 1), (114, 1), (118, 1), (122, 1), (126, 1), (130, 1), (134, 1), (138, 1), (142, 1), (146, 1), (150, 1), (154, 1), (158, 1), (224, -1)], 0⟩,
  -- 9 matrix[6] upper · Q9ProfileRows.edge_sum(false, 3) [equality, left ≤ right]
  ⟨[(99, 1), (103, 1), (107, 1), (111, 1), (115, 1), (119, 1), (123, 1), (127, 1), (131, 1), (135, 1), (139, 1), (143, 1), (147, 1), (151, 1), (155, 1), (159, 1), (224, -1)], 0⟩,
  -- 10 matrix[7] upper · Q9ProfileRows.chosen_degree(false, 0) [equality, left ≤ right]
  ⟨[(0, 3), (64, -1), (96, -1), (97, -1), (98, -1), (99, -1)], 0⟩,
  -- 11 matrix[8] lower · Q9ProfileRows.opposite_degree(false, 0) [equality, right ≤ left]
  ⟨[(32, -3), (64, 1), (100, 1), (105, 1), (114, 1), (131, 1)], 0⟩,
  -- 12 matrix[14] upper · Q9ProfileRows.edge_target(false, 0, 1)
  ⟨[(34, -1), (97, 1)], 0⟩,
  -- 13 matrix[22] upper · Q9ProfileRows.edge_target(false, 0, 3)
  ⟨[(40, -1), (99, 1)], 0⟩,
  -- 14 matrix[25] upper · Q9ProfileRows.chosen_degree(false, 1) [equality, left ≤ right]
  ⟨[(1, 3), (65, -1), (100, -1), (101, -1), (102, -1), (103, -1)], 0⟩,
  -- 15 matrix[26] lower · Q9ProfileRows.opposite_degree(false, 1) [equality, right ≤ left]
  ⟨[(33, -3), (65, 1), (96, 1), (109, 1), (118, 1), (135, 1)], 0⟩,
  -- 16 matrix[32] upper · Q9ProfileRows.edge_target(false, 1, 1)
  ⟨[(35, -1), (101, 1)], 0⟩,
  -- 17 matrix[36] upper · Q9ProfileRows.edge_target(false, 1, 2)
  ⟨[(37, -1), (102, 1)], 0⟩,
  -- 18 matrix[40] upper · Q9ProfileRows.edge_target(false, 1, 3)
  ⟨[(41, -1), (103, 1)], 0⟩,
  -- 19 matrix[43] lower · Q9ProfileRows.chosen_degree(false, 2) [equality, right ≤ left]
  ⟨[(2, -3), (66, 1), (104, 1), (105, 1), (106, 1), (107, 1)], 0⟩,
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
  -- 29 matrix[72] upper · Q9ProfileRows.edge_target(false, 3, 2)
  ⟨[(39, -1), (110, 1)], 0⟩,
  -- 30 matrix[79] upper · Q9ProfileRows.chosen_degree(false, 4) [equality, left ≤ right]
  ⟨[(4, 3), (68, -1), (112, -1), (113, -1), (114, -1), (115, -1)], 0⟩,
  -- 31 matrix[80] lower · Q9ProfileRows.opposite_degree(false, 4) [equality, right ≤ left]
  ⟨[(36, -3), (68, 1), (98, 1), (116, 1), (121, 1), (147, 1)], 0⟩,
  -- 32 matrix[82] upper · Q9ProfileRows.edge_target(false, 4, 0)
  ⟨[(37, -1), (112, 1)], 0⟩,
  -- 33 matrix[86] upper · Q9ProfileRows.edge_target(false, 4, 1)
  ⟨[(38, -1), (113, 1)], 0⟩,
  -- 34 matrix[94] upper · Q9ProfileRows.edge_target(false, 4, 3)
  ⟨[(44, -1), (115, 1)], 0⟩,
  -- 35 matrix[97] lower · Q9ProfileRows.chosen_degree(false, 5) [equality, right ≤ left]
  ⟨[(5, -3), (69, 1), (116, 1), (117, 1), (118, 1), (119, 1)], 0⟩,
  -- 36 matrix[97] upper · Q9ProfileRows.chosen_degree(false, 5) [equality, left ≤ right]
  ⟨[(5, 3), (69, -1), (116, -1), (117, -1), (118, -1), (119, -1)], 0⟩,
  -- 37 matrix[98] lower · Q9ProfileRows.opposite_degree(false, 5) [equality, right ≤ left]
  ⟨[(37, -3), (69, 1), (102, 1), (112, 1), (125, 1), (151, 1)], 0⟩,
  -- 38 matrix[98] upper · Q9ProfileRows.opposite_degree(false, 5) [equality, left ≤ right]
  ⟨[(37, 3), (69, -1), (102, -1), (112, -1), (125, -1), (151, -1)], 0⟩,
  -- 39 matrix[104] upper · Q9ProfileRows.edge_target(false, 5, 1)
  ⟨[(39, -1), (117, 1)], 0⟩,
  -- 40 matrix[115] lower · Q9ProfileRows.chosen_degree(false, 6) [equality, right ≤ left]
  ⟨[(6, -3), (70, 1), (120, 1), (121, 1), (122, 1), (123, 1)], 0⟩,
  -- 41 matrix[115] upper · Q9ProfileRows.chosen_degree(false, 6) [equality, left ≤ right]
  ⟨[(6, 3), (70, -1), (120, -1), (121, -1), (122, -1), (123, -1)], 0⟩,
  -- 42 matrix[116] lower · Q9ProfileRows.opposite_degree(false, 6) [equality, right ≤ left]
  ⟨[(38, -3), (70, 1), (106, 1), (113, 1), (124, 1), (155, 1)], 0⟩,
  -- 43 matrix[116] upper · Q9ProfileRows.opposite_degree(false, 6) [equality, left ≤ right]
  ⟨[(38, 3), (70, -1), (106, -1), (113, -1), (124, -1), (155, -1)], 0⟩,
  -- 44 matrix[118] upper · Q9ProfileRows.edge_target(false, 6, 0)
  ⟨[(39, -1), (120, 1)], 0⟩,
  -- 45 matrix[130] upper · Q9ProfileRows.edge_target(false, 6, 3)
  ⟨[(46, -1), (123, 1)], 0⟩,
  -- 46 matrix[133] lower · Q9ProfileRows.chosen_degree(false, 7) [equality, right ≤ left]
  ⟨[(7, -3), (71, 1), (124, 1), (125, 1), (126, 1), (127, 1)], 0⟩,
  -- 47 matrix[133] upper · Q9ProfileRows.chosen_degree(false, 7) [equality, left ≤ right]
  ⟨[(7, 3), (71, -1), (124, -1), (125, -1), (126, -1), (127, -1)], 0⟩,
  -- 48 matrix[134] lower · Q9ProfileRows.opposite_degree(false, 7) [equality, right ≤ left]
  ⟨[(39, -3), (71, 1), (110, 1), (117, 1), (120, 1), (159, 1)], 0⟩,
  -- 49 matrix[134] upper · Q9ProfileRows.opposite_degree(false, 7) [equality, left ≤ right]
  ⟨[(39, 3), (71, -1), (110, -1), (117, -1), (120, -1), (159, -1)], 0⟩,
  -- 50 matrix[135] upper · Q9ProfileRows.edge_source(false, 7, 0)
  ⟨[(7, -1), (124, 1)], 0⟩,
  -- 51 matrix[139] upper · Q9ProfileRows.edge_source(false, 7, 1)
  ⟨[(7, -1), (125, 1)], 0⟩,
  -- 52 matrix[143] upper · Q9ProfileRows.edge_source(false, 7, 2)
  ⟨[(7, -1), (126, 1)], 0⟩,
  -- 53 matrix[151] lower · Q9ProfileRows.chosen_degree(false, 8) [equality, right ≤ left]
  ⟨[(8, -3), (72, 1), (128, 1), (129, 1), (130, 1), (131, 1)], 0⟩,
  -- 54 matrix[151] upper · Q9ProfileRows.chosen_degree(false, 8) [equality, left ≤ right]
  ⟨[(8, 3), (72, -1), (128, -1), (129, -1), (130, -1), (131, -1)], 0⟩,
  -- 55 matrix[152] lower · Q9ProfileRows.opposite_degree(false, 8) [equality, right ≤ left]
  ⟨[(40, -3), (72, 1), (99, 1), (132, 1), (137, 1), (146, 1)], 0⟩,
  -- 56 matrix[152] upper · Q9ProfileRows.opposite_degree(false, 8) [equality, left ≤ right]
  ⟨[(40, 3), (72, -1), (99, -1), (132, -1), (137, -1), (146, -1)], 0⟩,
  -- 57 matrix[161] upper · Q9ProfileRows.edge_source(false, 8, 2)
  ⟨[(8, -1), (130, 1)], 0⟩,
  -- 58 matrix[169] lower · Q9ProfileRows.chosen_degree(false, 9) [equality, right ≤ left]
  ⟨[(9, -3), (73, 1), (132, 1), (133, 1), (134, 1), (135, 1)], 0⟩,
  -- 59 matrix[169] upper · Q9ProfileRows.chosen_degree(false, 9) [equality, left ≤ right]
  ⟨[(9, 3), (73, -1), (132, -1), (133, -1), (134, -1), (135, -1)], 0⟩,
  -- 60 matrix[170] lower · Q9ProfileRows.opposite_degree(false, 9) [equality, right ≤ left]
  ⟨[(41, -3), (73, 1), (103, 1), (128, 1), (141, 1), (150, 1)], 0⟩,
  -- 61 matrix[170] upper · Q9ProfileRows.opposite_degree(false, 9) [equality, left ≤ right]
  ⟨[(41, 3), (73, -1), (103, -1), (128, -1), (141, -1), (150, -1)], 0⟩,
  -- 62 matrix[172] upper · Q9ProfileRows.edge_target(false, 9, 0)
  ⟨[(40, -1), (132, 1)], 0⟩,
  -- 63 matrix[176] upper · Q9ProfileRows.edge_target(false, 9, 1)
  ⟨[(43, -1), (133, 1)], 0⟩,
  -- 64 matrix[180] upper · Q9ProfileRows.edge_target(false, 9, 2)
  ⟨[(45, -1), (134, 1)], 0⟩,
  -- 65 matrix[187] lower · Q9ProfileRows.chosen_degree(false, 10) [equality, right ≤ left]
  ⟨[(10, -3), (74, 1), (136, 1), (137, 1), (138, 1), (139, 1)], 0⟩,
  -- 66 matrix[188] upper · Q9ProfileRows.opposite_degree(false, 10) [equality, left ≤ right]
  ⟨[(42, 3), (74, -1), (107, -1), (129, -1), (140, -1), (154, -1)], 0⟩,
  -- 67 matrix[189] upper · Q9ProfileRows.edge_source(false, 10, 0)
  ⟨[(10, -1), (136, 1)], 0⟩,
  -- 68 matrix[198] upper · Q9ProfileRows.edge_target(false, 10, 2)
  ⟨[(46, -1), (138, 1)], 0⟩,
  -- 69 matrix[205] lower · Q9ProfileRows.chosen_degree(false, 11) [equality, right ≤ left]
  ⟨[(11, -3), (75, 1), (140, 1), (141, 1), (142, 1), (143, 1)], 0⟩,
  -- 70 matrix[205] upper · Q9ProfileRows.chosen_degree(false, 11) [equality, left ≤ right]
  ⟨[(11, 3), (75, -1), (140, -1), (141, -1), (142, -1), (143, -1)], 0⟩,
  -- 71 matrix[206] upper · Q9ProfileRows.opposite_degree(false, 11) [equality, left ≤ right]
  ⟨[(43, 3), (75, -1), (111, -1), (133, -1), (136, -1), (158, -1)], 0⟩,
  -- 72 matrix[223] lower · Q9ProfileRows.chosen_degree(false, 12) [equality, right ≤ left]
  ⟨[(12, -3), (76, 1), (144, 1), (145, 1), (146, 1), (147, 1)], 0⟩,
  -- 73 matrix[223] upper · Q9ProfileRows.chosen_degree(false, 12) [equality, left ≤ right]
  ⟨[(12, 3), (76, -1), (144, -1), (145, -1), (146, -1), (147, -1)], 0⟩,
  -- 74 matrix[224] lower · Q9ProfileRows.opposite_degree(false, 12) [equality, right ≤ left]
  ⟨[(44, -3), (76, 1), (115, 1), (130, 1), (148, 1), (153, 1)], 0⟩,
  -- 75 matrix[224] upper · Q9ProfileRows.opposite_degree(false, 12) [equality, left ≤ right]
  ⟨[(44, 3), (76, -1), (115, -1), (130, -1), (148, -1), (153, -1)], 0⟩,
  -- 76 matrix[230] upper · Q9ProfileRows.edge_target(false, 12, 1)
  ⟨[(46, -1), (145, 1)], 0⟩,
  -- 77 matrix[241] lower · Q9ProfileRows.chosen_degree(false, 13) [equality, right ≤ left]
  ⟨[(13, -3), (77, 1), (148, 1), (149, 1), (150, 1), (151, 1)], 0⟩,
  -- 78 matrix[241] upper · Q9ProfileRows.chosen_degree(false, 13) [equality, left ≤ right]
  ⟨[(13, 3), (77, -1), (148, -1), (149, -1), (150, -1), (151, -1)], 0⟩,
  -- 79 matrix[242] lower · Q9ProfileRows.opposite_degree(false, 13) [equality, right ≤ left]
  ⟨[(45, -3), (77, 1), (119, 1), (134, 1), (144, 1), (157, 1)], 0⟩,
  -- 80 matrix[242] upper · Q9ProfileRows.opposite_degree(false, 13) [equality, left ≤ right]
  ⟨[(45, 3), (77, -1), (119, -1), (134, -1), (144, -1), (157, -1)], 0⟩,
  -- 81 matrix[259] lower · Q9ProfileRows.chosen_degree(false, 14) [equality, right ≤ left]
  ⟨[(14, -3), (78, 1), (152, 1), (153, 1), (154, 1), (155, 1)], 0⟩,
  -- 82 matrix[260] lower · Q9ProfileRows.opposite_degree(false, 14) [equality, right ≤ left]
  ⟨[(46, -3), (78, 1), (123, 1), (138, 1), (145, 1), (156, 1)], 0⟩,
  -- 83 matrix[260] upper · Q9ProfileRows.opposite_degree(false, 14) [equality, left ≤ right]
  ⟨[(46, 3), (78, -1), (123, -1), (138, -1), (145, -1), (156, -1)], 0⟩,
  -- 84 matrix[265] upper · Q9ProfileRows.edge_source(false, 14, 1)
  ⟨[(14, -1), (153, 1)], 0⟩,
  -- 85 matrix[269] upper · Q9ProfileRows.edge_source(false, 14, 2)
  ⟨[(14, -1), (154, 1)], 0⟩,
  -- 86 matrix[273] upper · Q9ProfileRows.edge_source(false, 14, 3)
  ⟨[(14, -1), (155, 1)], 0⟩,
  -- 87 matrix[277] lower · Q9ProfileRows.chosen_degree(false, 15) [equality, right ≤ left]
  ⟨[(15, -3), (79, 1), (156, 1), (157, 1), (158, 1), (159, 1)], 0⟩,
  -- 88 matrix[278] lower · Q9ProfileRows.opposite_degree(false, 15) [equality, right ≤ left]
  ⟨[(47, -3), (79, 1), (127, 1), (142, 1), (149, 1), (152, 1)], 0⟩,
  -- 89 matrix[278] upper · Q9ProfileRows.opposite_degree(false, 15) [equality, left ≤ right]
  ⟨[(47, 3), (79, -1), (127, -1), (142, -1), (149, -1), (152, -1)], 0⟩,
  -- 90 matrix[283] upper · Q9ProfileRows.edge_source(false, 15, 1)
  ⟨[(15, -1), (157, 1)], 0⟩,
  -- 91 matrix[287] upper · Q9ProfileRows.edge_source(false, 15, 2)
  ⟨[(15, -1), (158, 1)], 0⟩,
  -- 92 matrix[291] upper · Q9ProfileRows.edge_source(false, 15, 3)
  ⟨[(15, -1), (159, 1)], 0⟩,
  -- 93 matrix[295] lower · Q9ProfileRows.chosen_sum(true) [equality, right ≤ left]
  ⟨[(16, -1), (17, -1), (18, -1), (19, -1), (20, -1), (21, -1), (22, -1), (23, -1), (24, -1), (25, -1), (26, -1), (27, -1), (28, -1), (29, -1), (30, -1), (31, -1), (225, 3)], 0⟩,
  -- 94 matrix[296] lower · Q9ProfileRows.opposite_sum(true) [equality, right ≤ left]
  ⟨[(48, -1), (49, -1), (50, -1), (51, -1), (52, -1), (53, -1), (54, -1), (55, -1), (56, -1), (57, -1), (58, -1), (59, -1), (60, -1), (61, -1), (62, -1), (63, -1), (225, 3)], 0⟩,
  -- 95 matrix[296] upper · Q9ProfileRows.opposite_sum(true) [equality, left ≤ right]
  ⟨[(48, 1), (49, 1), (50, 1), (51, 1), (52, 1), (53, 1), (54, 1), (55, 1), (56, 1), (57, 1), (58, 1), (59, 1), (60, 1), (61, 1), (62, 1), (63, 1), (225, -3)], 0⟩,
  -- 96 matrix[297] lower · Q9ProfileRows.free_sum(true) [equality, right ≤ left]
  ⟨[(80, -1), (81, -1), (82, -1), (83, -1), (84, -1), (85, -1), (86, -1), (87, -1), (88, -1), (89, -1), (90, -1), (91, -1), (92, -1), (93, -1), (94, -1), (95, -1), (225, 5)], 0⟩,
  -- 97 matrix[297] upper · Q9ProfileRows.free_sum(true) [equality, left ≤ right]
  ⟨[(80, 1), (81, 1), (82, 1), (83, 1), (84, 1), (85, 1), (86, 1), (87, 1), (88, 1), (89, 1), (90, 1), (91, 1), (92, 1), (93, 1), (94, 1), (95, 1), (225, -5)], 0⟩,
  -- 98 matrix[298] lower · Q9ProfileRows.edge_sum(true, 0) [equality, right ≤ left]
  ⟨[(160, -1), (164, -1), (168, -1), (172, -1), (176, -1), (180, -1), (184, -1), (188, -1), (192, -1), (196, -1), (200, -1), (204, -1), (208, -1), (212, -1), (216, -1), (220, -1), (225, 1)], 0⟩,
  -- 99 matrix[298] upper · Q9ProfileRows.edge_sum(true, 0) [equality, left ≤ right]
  ⟨[(160, 1), (164, 1), (168, 1), (172, 1), (176, 1), (180, 1), (184, 1), (188, 1), (192, 1), (196, 1), (200, 1), (204, 1), (208, 1), (212, 1), (216, 1), (220, 1), (225, -1)], 0⟩,
  -- 100 matrix[299] lower · Q9ProfileRows.edge_sum(true, 1) [equality, right ≤ left]
  ⟨[(161, -1), (165, -1), (169, -1), (173, -1), (177, -1), (181, -1), (185, -1), (189, -1), (193, -1), (197, -1), (201, -1), (205, -1), (209, -1), (213, -1), (217, -1), (221, -1), (225, 1)], 0⟩,
  -- 101 matrix[299] upper · Q9ProfileRows.edge_sum(true, 1) [equality, left ≤ right]
  ⟨[(161, 1), (165, 1), (169, 1), (173, 1), (177, 1), (181, 1), (185, 1), (189, 1), (193, 1), (197, 1), (201, 1), (205, 1), (209, 1), (213, 1), (217, 1), (221, 1), (225, -1)], 0⟩,
  -- 102 matrix[300] lower · Q9ProfileRows.edge_sum(true, 2) [equality, right ≤ left]
  ⟨[(162, -1), (166, -1), (170, -1), (174, -1), (178, -1), (182, -1), (186, -1), (190, -1), (194, -1), (198, -1), (202, -1), (206, -1), (210, -1), (214, -1), (218, -1), (222, -1), (225, 1)], 0⟩,
  -- 103 matrix[300] upper · Q9ProfileRows.edge_sum(true, 2) [equality, left ≤ right]
  ⟨[(162, 1), (166, 1), (170, 1), (174, 1), (178, 1), (182, 1), (186, 1), (190, 1), (194, 1), (198, 1), (202, 1), (206, 1), (210, 1), (214, 1), (218, 1), (222, 1), (225, -1)], 0⟩,
  -- 104 matrix[301] lower · Q9ProfileRows.edge_sum(true, 3) [equality, right ≤ left]
  ⟨[(163, -1), (167, -1), (171, -1), (175, -1), (179, -1), (183, -1), (187, -1), (191, -1), (195, -1), (199, -1), (203, -1), (207, -1), (211, -1), (215, -1), (219, -1), (223, -1), (225, 1)], 0⟩,
  -- 105 matrix[301] upper · Q9ProfileRows.edge_sum(true, 3) [equality, left ≤ right]
  ⟨[(163, 1), (167, 1), (171, 1), (175, 1), (179, 1), (183, 1), (187, 1), (191, 1), (195, 1), (199, 1), (203, 1), (207, 1), (211, 1), (215, 1), (219, 1), (223, 1), (225, -1)], 0⟩,
  -- 106 matrix[302] upper · Q9ProfileRows.chosen_degree(true, 0) [equality, left ≤ right]
  ⟨[(16, 3), (80, -1), (160, -1), (161, -1), (162, -1), (163, -1)], 0⟩,
  -- 107 matrix[303] lower · Q9ProfileRows.opposite_degree(true, 0) [equality, right ≤ left]
  ⟨[(48, -3), (80, 1), (164, 1), (169, 1), (178, 1), (195, 1)], 0⟩,
  -- 108 matrix[305] upper · Q9ProfileRows.edge_target(true, 0, 0)
  ⟨[(49, -1), (160, 1)], 0⟩,
  -- 109 matrix[308] upper · Q9ProfileRows.edge_source(true, 0, 1)
  ⟨[(16, -1), (161, 1)], 0⟩,
  -- 110 matrix[309] upper · Q9ProfileRows.edge_target(true, 0, 1)
  ⟨[(50, -1), (161, 1)], 0⟩,
  -- 111 matrix[312] upper · Q9ProfileRows.edge_source(true, 0, 2)
  ⟨[(16, -1), (162, 1)], 0⟩,
  -- 112 matrix[313] upper · Q9ProfileRows.edge_target(true, 0, 2)
  ⟨[(52, -1), (162, 1)], 0⟩,
  -- 113 matrix[316] upper · Q9ProfileRows.edge_source(true, 0, 3)
  ⟨[(16, -1), (163, 1)], 0⟩,
  -- 114 matrix[320] lower · Q9ProfileRows.chosen_degree(true, 1) [equality, right ≤ left]
  ⟨[(17, -3), (81, 1), (164, 1), (165, 1), (166, 1), (167, 1)], 0⟩,
  -- 115 matrix[320] upper · Q9ProfileRows.chosen_degree(true, 1) [equality, left ≤ right]
  ⟨[(17, 3), (81, -1), (164, -1), (165, -1), (166, -1), (167, -1)], 0⟩,
  -- 116 matrix[321] lower · Q9ProfileRows.opposite_degree(true, 1) [equality, right ≤ left]
  ⟨[(49, -3), (81, 1), (160, 1), (173, 1), (182, 1), (199, 1)], 0⟩,
  -- 117 matrix[323] upper · Q9ProfileRows.edge_target(true, 1, 0)
  ⟨[(48, -1), (164, 1)], 0⟩,
  -- 118 matrix[326] upper · Q9ProfileRows.edge_source(true, 1, 1)
  ⟨[(17, -1), (165, 1)], 0⟩,
  -- 119 matrix[330] upper · Q9ProfileRows.edge_source(true, 1, 2)
  ⟨[(17, -1), (166, 1)], 0⟩,
  -- 120 matrix[334] upper · Q9ProfileRows.edge_source(true, 1, 3)
  ⟨[(17, -1), (167, 1)], 0⟩,
  -- 121 matrix[335] upper · Q9ProfileRows.edge_target(true, 1, 3)
  ⟨[(57, -1), (167, 1)], 0⟩,
  -- 122 matrix[338] lower · Q9ProfileRows.chosen_degree(true, 2) [equality, right ≤ left]
  ⟨[(18, -3), (82, 1), (168, 1), (169, 1), (170, 1), (171, 1)], 0⟩,
  -- 123 matrix[338] upper · Q9ProfileRows.chosen_degree(true, 2) [equality, left ≤ right]
  ⟨[(18, 3), (82, -1), (168, -1), (169, -1), (170, -1), (171, -1)], 0⟩,
  -- 124 matrix[339] lower · Q9ProfileRows.opposite_degree(true, 2) [equality, right ≤ left]
  ⟨[(50, -3), (82, 1), (161, 1), (172, 1), (186, 1), (203, 1)], 0⟩,
  -- 125 matrix[340] upper · Q9ProfileRows.edge_source(true, 2, 0)
  ⟨[(18, -1), (168, 1)], 0⟩,
  -- 126 matrix[345] upper · Q9ProfileRows.edge_target(true, 2, 1)
  ⟨[(48, -1), (169, 1)], 0⟩,
  -- 127 matrix[348] upper · Q9ProfileRows.edge_source(true, 2, 2)
  ⟨[(18, -1), (170, 1)], 0⟩,
  -- 128 matrix[352] upper · Q9ProfileRows.edge_source(true, 2, 3)
  ⟨[(18, -1), (171, 1)], 0⟩,
  -- 129 matrix[356] lower · Q9ProfileRows.chosen_degree(true, 3) [equality, right ≤ left]
  ⟨[(19, -3), (83, 1), (172, 1), (173, 1), (174, 1), (175, 1)], 0⟩,
  -- 130 matrix[356] upper · Q9ProfileRows.chosen_degree(true, 3) [equality, left ≤ right]
  ⟨[(19, 3), (83, -1), (172, -1), (173, -1), (174, -1), (175, -1)], 0⟩,
  -- 131 matrix[357] lower · Q9ProfileRows.opposite_degree(true, 3) [equality, right ≤ left]
  ⟨[(51, -3), (83, 1), (165, 1), (168, 1), (190, 1), (207, 1)], 0⟩,
  -- 132 matrix[357] upper · Q9ProfileRows.opposite_degree(true, 3) [equality, left ≤ right]
  ⟨[(51, 3), (83, -1), (165, -1), (168, -1), (190, -1), (207, -1)], 0⟩,
  -- 133 matrix[359] upper · Q9ProfileRows.edge_target(true, 3, 0)
  ⟨[(50, -1), (172, 1)], 0⟩,
  -- 134 matrix[363] upper · Q9ProfileRows.edge_target(true, 3, 1)
  ⟨[(49, -1), (173, 1)], 0⟩,
  -- 135 matrix[366] upper · Q9ProfileRows.edge_source(true, 3, 2)
  ⟨[(19, -1), (174, 1)], 0⟩,
  -- 136 matrix[370] upper · Q9ProfileRows.edge_source(true, 3, 3)
  ⟨[(19, -1), (175, 1)], 0⟩,
  -- 137 matrix[374] lower · Q9ProfileRows.chosen_degree(true, 4) [equality, right ≤ left]
  ⟨[(20, -3), (84, 1), (176, 1), (177, 1), (178, 1), (179, 1)], 0⟩,
  -- 138 matrix[374] upper · Q9ProfileRows.chosen_degree(true, 4) [equality, left ≤ right]
  ⟨[(20, 3), (84, -1), (176, -1), (177, -1), (178, -1), (179, -1)], 0⟩,
  -- 139 matrix[375] lower · Q9ProfileRows.opposite_degree(true, 4) [equality, right ≤ left]
  ⟨[(52, -3), (84, 1), (162, 1), (180, 1), (185, 1), (211, 1)], 0⟩,
  -- 140 matrix[376] upper · Q9ProfileRows.edge_source(true, 4, 0)
  ⟨[(20, -1), (176, 1)], 0⟩,
  -- 141 matrix[380] upper · Q9ProfileRows.edge_source(true, 4, 1)
  ⟨[(20, -1), (177, 1)], 0⟩,
  -- 142 matrix[385] upper · Q9ProfileRows.edge_target(true, 4, 2)
  ⟨[(48, -1), (178, 1)], 0⟩,
  -- 143 matrix[388] upper · Q9ProfileRows.edge_source(true, 4, 3)
  ⟨[(20, -1), (179, 1)], 0⟩,
  -- 144 matrix[392] lower · Q9ProfileRows.chosen_degree(true, 5) [equality, right ≤ left]
  ⟨[(21, -3), (85, 1), (180, 1), (181, 1), (182, 1), (183, 1)], 0⟩,
  -- 145 matrix[392] upper · Q9ProfileRows.chosen_degree(true, 5) [equality, left ≤ right]
  ⟨[(21, 3), (85, -1), (180, -1), (181, -1), (182, -1), (183, -1)], 0⟩,
  -- 146 matrix[393] lower · Q9ProfileRows.opposite_degree(true, 5) [equality, right ≤ left]
  ⟨[(53, -3), (85, 1), (166, 1), (176, 1), (189, 1), (215, 1)], 0⟩,
  -- 147 matrix[393] upper · Q9ProfileRows.opposite_degree(true, 5) [equality, left ≤ right]
  ⟨[(53, 3), (85, -1), (166, -1), (176, -1), (189, -1), (215, -1)], 0⟩,
  -- 148 matrix[395] upper · Q9ProfileRows.edge_target(true, 5, 0)
  ⟨[(52, -1), (180, 1)], 0⟩,
  -- 149 matrix[398] upper · Q9ProfileRows.edge_source(true, 5, 1)
  ⟨[(21, -1), (181, 1)], 0⟩,
  -- 150 matrix[403] upper · Q9ProfileRows.edge_target(true, 5, 2)
  ⟨[(49, -1), (182, 1)], 0⟩,
  -- 151 matrix[406] upper · Q9ProfileRows.edge_source(true, 5, 3)
  ⟨[(21, -1), (183, 1)], 0⟩,
  -- 152 matrix[407] upper · Q9ProfileRows.edge_target(true, 5, 3)
  ⟨[(61, -1), (183, 1)], 0⟩,
  -- 153 matrix[410] lower · Q9ProfileRows.chosen_degree(true, 6) [equality, right ≤ left]
  ⟨[(22, -3), (86, 1), (184, 1), (185, 1), (186, 1), (187, 1)], 0⟩,
  -- 154 matrix[410] upper · Q9ProfileRows.chosen_degree(true, 6) [equality, left ≤ right]
  ⟨[(22, 3), (86, -1), (184, -1), (185, -1), (186, -1), (187, -1)], 0⟩,
  -- 155 matrix[411] lower · Q9ProfileRows.opposite_degree(true, 6) [equality, right ≤ left]
  ⟨[(54, -3), (86, 1), (170, 1), (177, 1), (188, 1), (219, 1)], 0⟩,
  -- 156 matrix[411] upper · Q9ProfileRows.opposite_degree(true, 6) [equality, left ≤ right]
  ⟨[(54, 3), (86, -1), (170, -1), (177, -1), (188, -1), (219, -1)], 0⟩,
  -- 157 matrix[417] upper · Q9ProfileRows.edge_target(true, 6, 1)
  ⟨[(52, -1), (185, 1)], 0⟩,
  -- 158 matrix[421] upper · Q9ProfileRows.edge_target(true, 6, 2)
  ⟨[(50, -1), (186, 1)], 0⟩,
  -- 159 matrix[428] upper · Q9ProfileRows.chosen_degree(true, 7) [equality, left ≤ right]
  ⟨[(23, 3), (87, -1), (188, -1), (189, -1), (190, -1), (191, -1)], 0⟩,
  -- 160 matrix[429] lower · Q9ProfileRows.opposite_degree(true, 7) [equality, right ≤ left]
  ⟨[(55, -3), (87, 1), (174, 1), (181, 1), (184, 1), (223, 1)], 0⟩,
  -- 161 matrix[431] upper · Q9ProfileRows.edge_target(true, 7, 0)
  ⟨[(54, -1), (188, 1)], 0⟩,
  -- 162 matrix[435] upper · Q9ProfileRows.edge_target(true, 7, 1)
  ⟨[(53, -1), (189, 1)], 0⟩,
  -- 163 matrix[439] upper · Q9ProfileRows.edge_target(true, 7, 2)
  ⟨[(51, -1), (190, 1)], 0⟩,
  -- 164 matrix[443] upper · Q9ProfileRows.edge_target(true, 7, 3)
  ⟨[(63, -1), (191, 1)], 0⟩,
  -- 165 matrix[446] lower · Q9ProfileRows.chosen_degree(true, 8) [equality, right ≤ left]
  ⟨[(24, -3), (88, 1), (192, 1), (193, 1), (194, 1), (195, 1)], 0⟩,
  -- 166 matrix[446] upper · Q9ProfileRows.chosen_degree(true, 8) [equality, left ≤ right]
  ⟨[(24, 3), (88, -1), (192, -1), (193, -1), (194, -1), (195, -1)], 0⟩,
  -- 167 matrix[447] lower · Q9ProfileRows.opposite_degree(true, 8) [equality, right ≤ left]
  ⟨[(56, -3), (88, 1), (163, 1), (196, 1), (201, 1), (210, 1)], 0⟩,
  -- 168 matrix[447] upper · Q9ProfileRows.opposite_degree(true, 8) [equality, left ≤ right]
  ⟨[(56, 3), (88, -1), (163, -1), (196, -1), (201, -1), (210, -1)], 0⟩,
  -- 169 matrix[452] upper · Q9ProfileRows.edge_source(true, 8, 1)
  ⟨[(24, -1), (193, 1)], 0⟩,
  -- 170 matrix[453] upper · Q9ProfileRows.edge_target(true, 8, 1)
  ⟨[(58, -1), (193, 1)], 0⟩,
  -- 171 matrix[456] upper · Q9ProfileRows.edge_source(true, 8, 2)
  ⟨[(24, -1), (194, 1)], 0⟩,
  -- 172 matrix[457] upper · Q9ProfileRows.edge_target(true, 8, 2)
  ⟨[(60, -1), (194, 1)], 0⟩,
  -- 173 matrix[464] lower · Q9ProfileRows.chosen_degree(true, 9) [equality, right ≤ left]
  ⟨[(25, -3), (89, 1), (196, 1), (197, 1), (198, 1), (199, 1)], 0⟩,
  -- 174 matrix[464] upper · Q9ProfileRows.chosen_degree(true, 9) [equality, left ≤ right]
  ⟨[(25, 3), (89, -1), (196, -1), (197, -1), (198, -1), (199, -1)], 0⟩,
  -- 175 matrix[465] lower · Q9ProfileRows.opposite_degree(true, 9) [equality, right ≤ left]
  ⟨[(57, -3), (89, 1), (167, 1), (192, 1), (205, 1), (214, 1)], 0⟩,
  -- 176 matrix[465] upper · Q9ProfileRows.opposite_degree(true, 9) [equality, left ≤ right]
  ⟨[(57, 3), (89, -1), (167, -1), (192, -1), (205, -1), (214, -1)], 0⟩,
  -- 177 matrix[466] upper · Q9ProfileRows.edge_source(true, 9, 0)
  ⟨[(25, -1), (196, 1)], 0⟩,
  -- 178 matrix[470] upper · Q9ProfileRows.edge_source(true, 9, 1)
  ⟨[(25, -1), (197, 1)], 0⟩,
  -- 179 matrix[474] upper · Q9ProfileRows.edge_source(true, 9, 2)
  ⟨[(25, -1), (198, 1)], 0⟩,
  -- 180 matrix[479] upper · Q9ProfileRows.edge_target(true, 9, 3)
  ⟨[(49, -1), (199, 1)], 0⟩,
  -- 181 matrix[482] lower · Q9ProfileRows.chosen_degree(true, 10) [equality, right ≤ left]
  ⟨[(26, -3), (90, 1), (200, 1), (201, 1), (202, 1), (203, 1)], 0⟩,
  -- 182 matrix[482] upper · Q9ProfileRows.chosen_degree(true, 10) [equality, left ≤ right]
  ⟨[(26, 3), (90, -1), (200, -1), (201, -1), (202, -1), (203, -1)], 0⟩,
  -- 183 matrix[483] upper · Q9ProfileRows.opposite_degree(true, 10) [equality, left ≤ right]
  ⟨[(58, 3), (90, -1), (171, -1), (193, -1), (204, -1), (218, -1)], 0⟩,
  -- 184 matrix[484] upper · Q9ProfileRows.edge_source(true, 10, 0)
  ⟨[(26, -1), (200, 1)], 0⟩,
  -- 185 matrix[488] upper · Q9ProfileRows.edge_source(true, 10, 1)
  ⟨[(26, -1), (201, 1)], 0⟩,
  -- 186 matrix[489] upper · Q9ProfileRows.edge_target(true, 10, 1)
  ⟨[(56, -1), (201, 1)], 0⟩,
  -- 187 matrix[492] upper · Q9ProfileRows.edge_source(true, 10, 2)
  ⟨[(26, -1), (202, 1)], 0⟩,
  -- 188 matrix[497] upper · Q9ProfileRows.edge_target(true, 10, 3)
  ⟨[(50, -1), (203, 1)], 0⟩,
  -- 189 matrix[500] lower · Q9ProfileRows.chosen_degree(true, 11) [equality, right ≤ left]
  ⟨[(27, -3), (91, 1), (204, 1), (205, 1), (206, 1), (207, 1)], 0⟩,
  -- 190 matrix[501] lower · Q9ProfileRows.opposite_degree(true, 11) [equality, right ≤ left]
  ⟨[(59, -3), (91, 1), (175, 1), (197, 1), (200, 1), (222, 1)], 0⟩,
  -- 191 matrix[501] upper · Q9ProfileRows.opposite_degree(true, 11) [equality, left ≤ right]
  ⟨[(59, 3), (91, -1), (175, -1), (197, -1), (200, -1), (222, -1)], 0⟩,
  -- 192 matrix[507] upper · Q9ProfileRows.edge_target(true, 11, 1)
  ⟨[(57, -1), (205, 1)], 0⟩,
  -- 193 matrix[510] upper · Q9ProfileRows.edge_source(true, 11, 2)
  ⟨[(27, -1), (206, 1)], 0⟩,
  -- 194 matrix[515] upper · Q9ProfileRows.edge_target(true, 11, 3)
  ⟨[(51, -1), (207, 1)], 0⟩,
  -- 195 matrix[518] lower · Q9ProfileRows.chosen_degree(true, 12) [equality, right ≤ left]
  ⟨[(28, -3), (92, 1), (208, 1), (209, 1), (210, 1), (211, 1)], 0⟩,
  -- 196 matrix[518] upper · Q9ProfileRows.chosen_degree(true, 12) [equality, left ≤ right]
  ⟨[(28, 3), (92, -1), (208, -1), (209, -1), (210, -1), (211, -1)], 0⟩,
  -- 197 matrix[519] upper · Q9ProfileRows.opposite_degree(true, 12) [equality, left ≤ right]
  ⟨[(60, 3), (92, -1), (179, -1), (194, -1), (212, -1), (217, -1)], 0⟩,
  -- 198 matrix[524] upper · Q9ProfileRows.edge_source(true, 12, 1)
  ⟨[(28, -1), (209, 1)], 0⟩,
  -- 199 matrix[528] upper · Q9ProfileRows.edge_source(true, 12, 2)
  ⟨[(28, -1), (210, 1)], 0⟩,
  -- 200 matrix[529] upper · Q9ProfileRows.edge_target(true, 12, 2)
  ⟨[(56, -1), (210, 1)], 0⟩,
  -- 201 matrix[533] upper · Q9ProfileRows.edge_target(true, 12, 3)
  ⟨[(52, -1), (211, 1)], 0⟩,
  -- 202 matrix[536] lower · Q9ProfileRows.chosen_degree(true, 13) [equality, right ≤ left]
  ⟨[(29, -3), (93, 1), (212, 1), (213, 1), (214, 1), (215, 1)], 0⟩,
  -- 203 matrix[537] lower · Q9ProfileRows.opposite_degree(true, 13) [equality, right ≤ left]
  ⟨[(61, -3), (93, 1), (183, 1), (198, 1), (208, 1), (221, 1)], 0⟩,
  -- 204 matrix[537] upper · Q9ProfileRows.opposite_degree(true, 13) [equality, left ≤ right]
  ⟨[(61, 3), (93, -1), (183, -1), (198, -1), (208, -1), (221, -1)], 0⟩,
  -- 205 matrix[542] upper · Q9ProfileRows.edge_source(true, 13, 1)
  ⟨[(29, -1), (213, 1)], 0⟩,
  -- 206 matrix[547] upper · Q9ProfileRows.edge_target(true, 13, 2)
  ⟨[(57, -1), (214, 1)], 0⟩,
  -- 207 matrix[554] upper · Q9ProfileRows.chosen_degree(true, 14) [equality, left ≤ right]
  ⟨[(30, 3), (94, -1), (216, -1), (217, -1), (218, -1), (219, -1)], 0⟩,
  -- 208 matrix[555] lower · Q9ProfileRows.opposite_degree(true, 14) [equality, right ≤ left]
  ⟨[(62, -3), (94, 1), (187, 1), (202, 1), (209, 1), (220, 1)], 0⟩,
  -- 209 matrix[561] upper · Q9ProfileRows.edge_target(true, 14, 1)
  ⟨[(60, -1), (217, 1)], 0⟩,
  -- 210 matrix[565] upper · Q9ProfileRows.edge_target(true, 14, 2)
  ⟨[(58, -1), (218, 1)], 0⟩,
  -- 211 matrix[569] upper · Q9ProfileRows.edge_target(true, 14, 3)
  ⟨[(54, -1), (219, 1)], 0⟩,
  -- 212 matrix[572] upper · Q9ProfileRows.chosen_degree(true, 15) [equality, left ≤ right]
  ⟨[(31, 3), (95, -1), (220, -1), (221, -1), (222, -1), (223, -1)], 0⟩,
  -- 213 matrix[573] lower · Q9ProfileRows.opposite_degree(true, 15) [equality, right ≤ left]
  ⟨[(63, -3), (95, 1), (191, 1), (206, 1), (213, 1), (216, 1)], 0⟩,
  -- 214 matrix[575] upper · Q9ProfileRows.edge_target(true, 15, 0)
  ⟨[(62, -1), (220, 1)], 0⟩,
  -- 215 matrix[579] upper · Q9ProfileRows.edge_target(true, 15, 1)
  ⟨[(61, -1), (221, 1)], 0⟩,
  -- 216 matrix[583] upper · Q9ProfileRows.edge_target(true, 15, 2)
  ⟨[(59, -1), (222, 1)], 0⟩,
  -- 217 matrix[587] upper · Q9ProfileRows.edge_target(true, 15, 3)
  ⟨[(55, -1), (223, 1)], 0⟩,
  -- 218 matrix[590] lower · Q9ProfileRows.direction_sum() [equality, right ≤ left]
  ⟨[(224, -1), (225, -1)], -43⟩,
  -- 219 matrix[591] upper · Q9ProfileRows.total_cap(0)
  ⟨[(0, 1), (16, 1), (32, 1), (48, 1)], 17⟩,
  -- 220 matrix[592] upper · Q9ProfileRows.exposed_joint_cap(false, 0)
  ⟨[(0, 2), (16, 2), (32, 1), (48, 1)], 29⟩,
  -- 221 matrix[594] upper · Q9ProfileRows.total_cap(1)
  ⟨[(1, 1), (17, 1), (33, 1), (49, 1)], 17⟩,
  -- 222 matrix[595] upper · Q9ProfileRows.exposed_joint_cap(false, 1)
  ⟨[(1, 2), (17, 2), (33, 1), (49, 1)], 29⟩,
  -- 223 matrix[597] upper · Q9ProfileRows.total_cap(2)
  ⟨[(2, 1), (18, 1), (34, 1), (50, 1)], 17⟩,
  -- 224 matrix[601] upper · Q9ProfileRows.mixed_one_hot(3) [equality, left ≤ right]
  ⟨[(226, 1), (227, 1), (228, 1), (229, 1), (230, 1), (231, 1), (232, 1), (233, 1), (234, 1), (235, 1)], 1⟩,
  -- 225 matrix[602] upper · Q9ProfileRows.mixed_chosen(false, 3) [equality, left ≤ right]
  ⟨[(3, 1), (226, -1), (227, -1), (228, -1), (229, -1), (230, -1), (231, -2), (232, -2), (233, -3), (234, -4), (235, -5)], 0⟩,
  -- 226 matrix[603] upper · Q9ProfileRows.mixed_chosen(true, 3) [equality, left ≤ right]
  ⟨[(19, 1), (226, -1), (227, -2), (228, -3), (229, -4), (230, -5), (231, -1), (232, -2), (233, -1), (234, -1), (235, -1)], 0⟩,
  -- 227 matrix[604] upper · Q9ProfileRows.mixed_opposite_cap(3)
  ⟨[(35, 1), (51, 1), (226, -15), (227, -14), (228, -13), (229, -11), (230, -9), (231, -14), (232, -13), (233, -13), (234, -11), (235, -9)], 0⟩,
  -- 228 matrix[605] upper · Q9ProfileRows.total_cap(4)
  ⟨[(4, 1), (20, 1), (36, 1), (52, 1)], 17⟩,
  -- 229 matrix[609] upper · Q9ProfileRows.mixed_one_hot(5) [equality, left ≤ right]
  ⟨[(236, 1), (237, 1), (238, 1), (239, 1), (240, 1), (241, 1), (242, 1), (243, 1), (244, 1), (245, 1)], 1⟩,
  -- 230 matrix[610] upper · Q9ProfileRows.mixed_chosen(false, 5) [equality, left ≤ right]
  ⟨[(5, 1), (236, -1), (237, -1), (238, -1), (239, -1), (240, -1), (241, -2), (242, -2), (243, -3), (244, -4), (245, -5)], 0⟩,
  -- 231 matrix[611] upper · Q9ProfileRows.mixed_chosen(true, 5) [equality, left ≤ right]
  ⟨[(21, 1), (236, -1), (237, -2), (238, -3), (239, -4), (240, -5), (241, -1), (242, -2), (243, -1), (244, -1), (245, -1)], 0⟩,
  -- 232 matrix[612] upper · Q9ProfileRows.mixed_opposite_cap(5)
  ⟨[(37, 1), (53, 1), (236, -15), (237, -14), (238, -13), (239, -11), (240, -9), (241, -14), (242, -13), (243, -13), (244, -11), (245, -9)], 0⟩,
  -- 233 matrix[614] upper · Q9ProfileRows.mixed_one_hot(6) [equality, left ≤ right]
  ⟨[(246, 1), (247, 1), (248, 1), (249, 1), (250, 1), (251, 1), (252, 1), (253, 1), (254, 1), (255, 1)], 1⟩,
  -- 234 matrix[615] upper · Q9ProfileRows.mixed_chosen(false, 6) [equality, left ≤ right]
  ⟨[(6, 1), (246, -1), (247, -1), (248, -1), (249, -1), (250, -1), (251, -2), (252, -2), (253, -3), (254, -4), (255, -5)], 0⟩,
  -- 235 matrix[616] upper · Q9ProfileRows.mixed_chosen(true, 6) [equality, left ≤ right]
  ⟨[(22, 1), (246, -1), (247, -2), (248, -3), (249, -4), (250, -5), (251, -1), (252, -2), (253, -1), (254, -1), (255, -1)], 0⟩,
  -- 236 matrix[617] upper · Q9ProfileRows.mixed_opposite_cap(6)
  ⟨[(38, 1), (54, 1), (246, -15), (247, -14), (248, -13), (249, -11), (250, -9), (251, -14), (252, -13), (253, -13), (254, -11), (255, -9)], 0⟩,
  -- 237 matrix[618] upper · Q9ProfileRows.total_cap(7)
  ⟨[(7, 1), (23, 1), (39, 1), (55, 1)], 17⟩,
  -- 238 matrix[619] upper · Q9ProfileRows.exposed_joint_cap(true, 7)
  ⟨[(7, 2), (23, 2), (39, 1), (55, 1)], 29⟩,
  -- 239 matrix[622] upper · Q9ProfileRows.mixed_one_hot(8) [equality, left ≤ right]
  ⟨[(256, 1), (257, 1), (258, 1), (259, 1), (260, 1), (261, 1), (262, 1), (263, 1), (264, 1), (265, 1)], 1⟩,
  -- 240 matrix[623] upper · Q9ProfileRows.mixed_chosen(false, 8) [equality, left ≤ right]
  ⟨[(8, 1), (256, -1), (257, -1), (258, -1), (259, -1), (260, -1), (261, -2), (262, -2), (263, -3), (264, -4), (265, -5)], 0⟩,
  -- 241 matrix[624] upper · Q9ProfileRows.mixed_chosen(true, 8) [equality, left ≤ right]
  ⟨[(24, 1), (256, -1), (257, -2), (258, -3), (259, -4), (260, -5), (261, -1), (262, -2), (263, -1), (264, -1), (265, -1)], 0⟩,
  -- 242 matrix[625] upper · Q9ProfileRows.mixed_opposite_cap(8)
  ⟨[(40, 1), (56, 1), (256, -15), (257, -14), (258, -13), (259, -11), (260, -9), (261, -14), (262, -13), (263, -13), (264, -11), (265, -9)], 0⟩,
  -- 243 matrix[626] upper · Q9ProfileRows.total_cap(9)
  ⟨[(9, 1), (25, 1), (41, 1), (57, 1)], 17⟩,
  -- 244 matrix[627] upper · Q9ProfileRows.exposed_joint_cap(false, 9)
  ⟨[(9, 2), (25, 2), (41, 1), (57, 1)], 29⟩,
  -- 245 matrix[630] upper · Q9ProfileRows.mixed_one_hot(10) [equality, left ≤ right]
  ⟨[(266, 1), (267, 1), (268, 1), (269, 1), (270, 1), (271, 1), (272, 1), (273, 1), (274, 1), (275, 1)], 1⟩,
  -- 246 matrix[631] upper · Q9ProfileRows.mixed_chosen(false, 10) [equality, left ≤ right]
  ⟨[(10, 1), (266, -1), (267, -1), (268, -1), (269, -1), (270, -1), (271, -2), (272, -2), (273, -3), (274, -4), (275, -5)], 0⟩,
  -- 247 matrix[632] upper · Q9ProfileRows.mixed_chosen(true, 10) [equality, left ≤ right]
  ⟨[(26, 1), (266, -1), (267, -2), (268, -3), (269, -4), (270, -5), (271, -1), (272, -2), (273, -1), (274, -1), (275, -1)], 0⟩,
  -- 248 matrix[633] upper · Q9ProfileRows.mixed_opposite_cap(10)
  ⟨[(42, 1), (58, 1), (266, -15), (267, -14), (268, -13), (269, -11), (270, -9), (271, -14), (272, -13), (273, -13), (274, -11), (275, -9)], 0⟩,
  -- 249 matrix[635] upper · Q9ProfileRows.mixed_one_hot(11) [equality, left ≤ right]
  ⟨[(276, 1), (277, 1), (278, 1), (279, 1), (280, 1), (281, 1), (282, 1), (283, 1), (284, 1), (285, 1)], 1⟩,
  -- 250 matrix[636] upper · Q9ProfileRows.mixed_chosen(false, 11) [equality, left ≤ right]
  ⟨[(11, 1), (276, -1), (277, -1), (278, -1), (279, -1), (280, -1), (281, -2), (282, -2), (283, -3), (284, -4), (285, -5)], 0⟩,
  -- 251 matrix[637] upper · Q9ProfileRows.mixed_chosen(true, 11) [equality, left ≤ right]
  ⟨[(27, 1), (276, -1), (277, -2), (278, -3), (279, -4), (280, -5), (281, -1), (282, -2), (283, -1), (284, -1), (285, -1)], 0⟩,
  -- 252 matrix[638] upper · Q9ProfileRows.mixed_opposite_cap(11)
  ⟨[(43, 1), (59, 1), (276, -15), (277, -14), (278, -13), (279, -11), (280, -9), (281, -14), (282, -13), (283, -13), (284, -11), (285, -9)], 0⟩,
  -- 253 matrix[640] upper · Q9ProfileRows.mixed_one_hot(12) [equality, left ≤ right]
  ⟨[(286, 1), (287, 1), (288, 1), (289, 1), (290, 1), (291, 1), (292, 1), (293, 1), (294, 1), (295, 1)], 1⟩,
  -- 254 matrix[641] upper · Q9ProfileRows.mixed_chosen(false, 12) [equality, left ≤ right]
  ⟨[(12, 1), (286, -1), (287, -1), (288, -1), (289, -1), (290, -1), (291, -2), (292, -2), (293, -3), (294, -4), (295, -5)], 0⟩,
  -- 255 matrix[642] upper · Q9ProfileRows.mixed_chosen(true, 12) [equality, left ≤ right]
  ⟨[(28, 1), (286, -1), (287, -2), (288, -3), (289, -4), (290, -5), (291, -1), (292, -2), (293, -1), (294, -1), (295, -1)], 0⟩,
  -- 256 matrix[643] upper · Q9ProfileRows.mixed_opposite_cap(12)
  ⟨[(44, 1), (60, 1), (286, -15), (287, -14), (288, -13), (289, -11), (290, -9), (291, -14), (292, -13), (293, -13), (294, -11), (295, -9)], 0⟩,
  -- 257 matrix[645] upper · Q9ProfileRows.mixed_one_hot(13) [equality, left ≤ right]
  ⟨[(296, 1), (297, 1), (298, 1), (299, 1), (300, 1), (301, 1), (302, 1), (303, 1), (304, 1), (305, 1)], 1⟩,
  -- 258 matrix[646] upper · Q9ProfileRows.mixed_chosen(false, 13) [equality, left ≤ right]
  ⟨[(13, 1), (296, -1), (297, -1), (298, -1), (299, -1), (300, -1), (301, -2), (302, -2), (303, -3), (304, -4), (305, -5)], 0⟩,
  -- 259 matrix[647] upper · Q9ProfileRows.mixed_chosen(true, 13) [equality, left ≤ right]
  ⟨[(29, 1), (296, -1), (297, -2), (298, -3), (299, -4), (300, -5), (301, -1), (302, -2), (303, -1), (304, -1), (305, -1)], 0⟩,
  -- 260 matrix[648] upper · Q9ProfileRows.mixed_opposite_cap(13)
  ⟨[(45, 1), (61, 1), (296, -15), (297, -14), (298, -13), (299, -11), (300, -9), (301, -14), (302, -13), (303, -13), (304, -11), (305, -9)], 0⟩,
  -- 261 matrix[649] upper · Q9ProfileRows.total_cap(14)
  ⟨[(14, 1), (30, 1), (46, 1), (62, 1)], 17⟩,
  -- 262 matrix[652] upper · Q9ProfileRows.total_cap(15)
  ⟨[(15, 1), (31, 1), (47, 1), (63, 1)], 17⟩,
  -- 263 matrix[653] upper · Q9ProfileRows.exposed_joint_cap(true, 15)
  ⟨[(15, 2), (31, 2), (47, 1), (63, 1)], 29⟩,
  -- 264 matrix[655] upper · Q9ProfileRows.exposure_link(false, 0, 3)
  ⟨[(260, 1), (306, -1)], 0⟩,
  -- 265 matrix[656] upper · Q9ProfileRows.exposure_cap(false, 0)
  ⟨[(0, 1), (306, 6)], 14⟩,
  -- 266 matrix[657] upper · Q9ProfileRows.exposure_link(false, 1, 1)
  ⟨[(230, 1), (307, -1)], 0⟩,
  -- 267 matrix[658] upper · Q9ProfileRows.exposure_link(false, 1, 2)
  ⟨[(240, 1), (307, -1)], 0⟩,
  -- 268 matrix[659] upper · Q9ProfileRows.exposure_cap(false, 1)
  ⟨[(1, 1), (307, 6)], 14⟩,
  -- 269 matrix[660] upper · Q9ProfileRows.exposure_link(false, 2, 3)
  ⟨[(270, 1), (308, -1)], 0⟩,
  -- 270 matrix[661] upper · Q9ProfileRows.exposure_link(false, 2, 0)
  ⟨[(230, 1), (308, -1)], 0⟩,
  -- 271 matrix[663] upper · Q9ProfileRows.exposure_cap(false, 2)
  ⟨[(2, 1), (308, 6)], 14⟩,
  -- 272 matrix[664] upper · Q9ProfileRows.exposure_link(false, 4, 3)
  ⟨[(290, 1), (309, -1)], 0⟩,
  -- 273 matrix[667] upper · Q9ProfileRows.exposure_cap(false, 4)
  ⟨[(4, 1), (309, 6)], 14⟩,
  -- 274 matrix[668] upper · Q9ProfileRows.exposure_link(false, 9, 0)
  ⟨[(260, 1), (310, -1)], 0⟩,
  -- 275 matrix[669] upper · Q9ProfileRows.exposure_link(false, 9, 1)
  ⟨[(280, 1), (310, -1)], 0⟩,
  -- 276 matrix[670] upper · Q9ProfileRows.exposure_link(false, 9, 2)
  ⟨[(300, 1), (310, -1)], 0⟩,
  -- 277 matrix[671] upper · Q9ProfileRows.exposure_cap(false, 9)
  ⟨[(9, 1), (310, 6)], 14⟩,
  -- 278 matrix[672] upper · Q9ProfileRows.exposure_link(true, 15, 2)
  ⟨[(285, 1), (311, -1)], 0⟩,
  -- 279 matrix[673] upper · Q9ProfileRows.exposure_link(true, 15, 1)
  ⟨[(305, 1), (311, -1)], 0⟩,
  -- 280 matrix[674] upper · Q9ProfileRows.exposure_cap(true, 15)
  ⟨[(31, 1), (311, 6)], 14⟩,
  -- 281 matrix[675] upper · Q9ProfileRows.exposure_link(true, 14, 2)
  ⟨[(275, 1), (312, -1)], 0⟩,
  -- 282 matrix[676] upper · Q9ProfileRows.exposure_link(true, 14, 1)
  ⟨[(295, 1), (312, -1)], 0⟩,
  -- 283 matrix[677] upper · Q9ProfileRows.exposure_link(true, 14, 3)
  ⟨[(255, 1), (312, -1)], 0⟩,
  -- 284 matrix[678] upper · Q9ProfileRows.exposure_cap(true, 14)
  ⟨[(30, 1), (312, 6)], 14⟩,
  -- 285 matrix[679] upper · Q9ProfileRows.exposure_link(true, 7, 2)
  ⟨[(235, 1), (313, -1)], 0⟩,
  -- 286 matrix[680] upper · Q9ProfileRows.exposure_link(true, 7, 1)
  ⟨[(245, 1), (313, -1)], 0⟩,
  -- 287 matrix[681] upper · Q9ProfileRows.exposure_link(true, 7, 0)
  ⟨[(255, 1), (313, -1)], 0⟩,
  -- 288 matrix[682] upper · Q9ProfileRows.exposure_cap(true, 7)
  ⟨[(23, 1), (313, 6)], 14⟩,
  -- 289 matrix[683] upper · Q9ProfileRows.midpoint_caps.1(1, 7, 3, 1, 2)
  ⟨[(1, 1), (23, 1), (35, 1), (51, 1)], 32⟩,
  -- 290 matrix[686] upper · Q9ProfileRows.midpoint_caps.1(2, 7, 6, 2, 0)
  ⟨[(2, 1), (23, 1), (38, 1), (54, 1)], 32⟩,
  -- 291 matrix[688] upper · Q9ProfileRows.midpoint_caps.1(2, 14, 6, 2, 3)
  ⟨[(2, 1), (30, 1), (38, 1), (54, 1)], 32⟩,
  -- 292 matrix[692] upper · Q9ProfileRows.midpoint_caps.1(4, 14, 6, 1, 3)
  ⟨[(4, 1), (30, 1), (38, 1), (54, 1)], 32⟩,
  -- 293 matrix[695] upper · Q9ProfileRows.midpoint_caps.2(1, 7, 3, 1, 2)
  ⟨[(1, 2), (3, 2), (7, 2), (17, 2), (19, 2), (23, 2), (33, 1), (35, 1), (39, 1), (49, 1), (51, 1), (55, 1)], 76⟩,
  -- 294 matrix[696] upper · Q9ProfileRows.midpoint_caps.2(1, 7, 5, 2, 1)
  ⟨[(1, 2), (5, 2), (7, 2), (17, 2), (21, 2), (23, 2), (33, 1), (37, 1), (39, 1), (49, 1), (53, 1), (55, 1)], 76⟩,
  -- 295 matrix[697] upper · Q9ProfileRows.midpoint_caps.2(2, 14, 10, 3, 2)
  ⟨[(2, 2), (10, 2), (14, 2), (18, 2), (26, 2), (30, 2), (34, 1), (42, 1), (46, 1), (50, 1), (58, 1), (62, 1)], 76⟩,
  -- 296 matrix[698] upper · Q9ProfileRows.midpoint_caps.2(2, 14, 6, 2, 3)
  ⟨[(2, 2), (6, 2), (14, 2), (18, 2), (22, 2), (30, 2), (34, 1), (38, 1), (46, 1), (50, 1), (54, 1), (62, 1)], 76⟩,
  -- 297 matrix[700] upper · Q9ProfileRows.midpoint_caps.2(2, 7, 6, 2, 0)
  ⟨[(2, 2), (6, 2), (7, 2), (18, 2), (22, 2), (23, 2), (34, 1), (38, 1), (39, 1), (50, 1), (54, 1), (55, 1)], 76⟩,
  -- 298 matrix[701] upper · Q9ProfileRows.midpoint_caps.2(4, 14, 12, 3, 1)
  ⟨[(4, 2), (12, 2), (14, 2), (20, 2), (28, 2), (30, 2), (36, 1), (44, 1), (46, 1), (52, 1), (60, 1), (62, 1)], 76⟩,
  -- 299 matrix[702] upper · Q9ProfileRows.midpoint_caps.2(4, 14, 6, 1, 3)
  ⟨[(4, 2), (6, 2), (14, 2), (20, 2), (22, 2), (30, 2), (36, 1), (38, 1), (46, 1), (52, 1), (54, 1), (62, 1)], 76⟩,
  -- 300 matrix[705] upper · Q9ProfileRows.midpoint_caps.2(9, 15, 11, 1, 2)
  ⟨[(9, 2), (11, 2), (15, 2), (25, 2), (27, 2), (31, 2), (41, 1), (43, 1), (47, 1), (57, 1), (59, 1), (63, 1)], 76⟩,
  -- 301 matrix[706] upper · Q9ProfileRows.midpoint_caps.2(9, 15, 13, 2, 1)
  ⟨[(9, 2), (13, 2), (15, 2), (25, 2), (29, 2), (31, 2), (41, 1), (45, 1), (47, 1), (57, 1), (61, 1), (63, 1)], 76⟩,
  -- 302 matrix[707] upper · Q9ProfileRows.edge_overlap(false, 0, 0)
  ⟨[(0, 1), (33, 1), (96, -1)], 16⟩,
  -- 303 matrix[719] upper · Q9ProfileRows.edge_overlap(false, 1, 0)
  ⟨[(1, 1), (32, 1), (100, -1)], 16⟩,
  -- 304 matrix[734] upper · Q9ProfileRows.edge_overlap(false, 2, 1)
  ⟨[(2, 1), (32, 1), (105, -1)], 16⟩,
  -- 305 matrix[739] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 2, 2)
  ⟨[(2, 1), (54, 1)], 16⟩,
  -- 306 matrix[742] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 2, 3)
  ⟨[(2, 1), (58, 1)], 16⟩,
  -- 307 matrix[760] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 4, 1)
  ⟨[(4, 1), (54, 1)], 16⟩,
  -- 308 matrix[761] upper · Q9ProfileRows.edge_overlap(false, 4, 2)
  ⟨[(4, 1), (32, 1), (114, -1)], 16⟩,
  -- 309 matrix[766] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 4, 3)
  ⟨[(4, 1), (60, 1)], 16⟩,
  -- 310 matrix[820] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 9, 1)
  ⟨[(9, 1), (59, 1)], 16⟩,
  -- 311 matrix[823] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 9, 2)
  ⟨[(9, 1), (61, 1)], 16⟩,
  -- 312 matrix[824] upper · Q9ProfileRows.edge_overlap(false, 9, 3)
  ⟨[(9, 1), (33, 1), (135, -1)], 16⟩,
  -- 313 matrix[899] upper · Q9ProfileRows.mixed_free_selector(false, 3)
  ⟨[(3, -3), (67, 1), (235, 3)], 0⟩,
  -- 314 matrix[902] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 3)
  ⟨[(35, 2), (67, -1), (235, 32)], 32⟩,
  -- 315 matrix[903] upper · Q9ProfileRows.mixed_free_selector(false, 5)
  ⟨[(5, -3), (69, 1), (245, 3)], 0⟩,
  -- 316 matrix[906] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 5)
  ⟨[(37, 2), (69, -1), (245, 32)], 32⟩,
  -- 317 matrix[907] upper · Q9ProfileRows.mixed_free_selector(false, 6)
  ⟨[(6, -3), (70, 1), (255, 3)], 0⟩,
  -- 318 matrix[908] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 6)
  ⟨[(54, 1), (246, -9), (247, -9), (248, -9), (249, -9), (250, -9), (251, -8), (252, -8), (253, -7), (254, -3), (255, -3)], 0⟩,
  -- 319 matrix[910] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 6)
  ⟨[(38, 2), (70, -1), (255, 32)], 32⟩,
  -- 320 matrix[911] upper · Q9ProfileRows.mixed_free_selector(false, 8)
  ⟨[(8, -3), (72, 1), (265, 3)], 0⟩,
  -- 321 matrix[914] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 8)
  ⟨[(40, 2), (72, -1), (265, 32)], 32⟩,
  -- 322 matrix[915] upper · Q9ProfileRows.mixed_free_selector(false, 10)
  ⟨[(10, -3), (74, 1), (275, 3)], 0⟩,
  -- 323 matrix[918] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 10)
  ⟨[(42, 2), (74, -1), (275, 32)], 32⟩,
  -- 324 matrix[919] upper · Q9ProfileRows.mixed_free_selector(false, 11)
  ⟨[(11, -3), (75, 1), (285, 3)], 0⟩,
  -- 325 matrix[923] upper · Q9ProfileRows.mixed_free_selector(false, 12)
  ⟨[(12, -3), (76, 1), (295, 3)], 0⟩,
  -- 326 matrix[924] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 12)
  ⟨[(60, 1), (286, -9), (287, -9), (288, -9), (289, -9), (290, -9), (291, -8), (292, -8), (293, -7), (294, -3), (295, -3)], 0⟩,
  -- 327 matrix[926] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 12)
  ⟨[(44, 2), (76, -1), (295, 32)], 32⟩,
  -- 328 matrix[927] upper · Q9ProfileRows.mixed_free_selector(false, 13)
  ⟨[(13, -3), (77, 1), (305, 3)], 0⟩,
  -- 329 matrix[930] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 13)
  ⟨[(45, 2), (77, -1), (305, 32)], 32⟩,
  -- 330 matrix[932] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.1(false, 0, 3)
  ⟨[(0, 5), (64, 1)], 74⟩,
  -- 331 matrix[935] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.1(false, 1, 1)
  ⟨[(1, 5), (65, 1)], 74⟩,
  -- 332 matrix[1029] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 7, 0)
  ⟨[(23, 1), (38, 1)], 16⟩,
  -- 333 matrix[1032] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 7, 1)
  ⟨[(23, 1), (37, 1)], 16⟩,
  -- 334 matrix[1035] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 7, 2)
  ⟨[(23, 1), (35, 1)], 16⟩,
  -- 335 matrix[1116] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 14, 1)
  ⟨[(30, 1), (44, 1)], 16⟩,
  -- 336 matrix[1119] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 14, 2)
  ⟨[(30, 1), (42, 1)], 16⟩,
  -- 337 matrix[1122] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 14, 3)
  ⟨[(30, 1), (38, 1)], 16⟩,
  -- 338 matrix[1128] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 15, 1)
  ⟨[(31, 1), (45, 1)], 16⟩,
  -- 339 matrix[1131] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 15, 2)
  ⟨[(31, 1), (43, 1)], 16⟩,
  -- 340 matrix[1135] upper · Q9ProfileRows.mixed_free_selector(true, 3)
  ⟨[(19, -3), (83, 1), (230, 3)], 0⟩,
  -- 341 matrix[1136] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 3)
  ⟨[(35, 1), (226, -9), (227, -8), (228, -7), (229, -3), (230, -3), (231, -9), (232, -8), (233, -9), (234, -9), (235, -9)], 0⟩,
  -- 342 matrix[1139] upper · Q9ProfileRows.mixed_free_selector(true, 5)
  ⟨[(21, -3), (85, 1), (240, 3)], 0⟩,
  -- 343 matrix[1140] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 5)
  ⟨[(37, 1), (236, -9), (237, -8), (238, -7), (239, -3), (240, -3), (241, -9), (242, -8), (243, -9), (244, -9), (245, -9)], 0⟩,
  -- 344 matrix[1143] upper · Q9ProfileRows.mixed_free_selector(true, 6)
  ⟨[(22, -3), (86, 1), (250, 3)], 0⟩,
  -- 345 matrix[1148] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 8)
  ⟨[(40, 1), (256, -9), (257, -8), (258, -7), (259, -3), (260, -3), (261, -9), (262, -8), (263, -9), (264, -9), (265, -9)], 0⟩,
  -- 346 matrix[1151] upper · Q9ProfileRows.mixed_free_selector(true, 10)
  ⟨[(26, -3), (90, 1), (270, 3)], 0⟩,
  -- 347 matrix[1152] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 10)
  ⟨[(42, 1), (266, -9), (267, -8), (268, -7), (269, -3), (270, -3), (271, -9), (272, -8), (273, -9), (274, -9), (275, -9)], 0⟩,
  -- 348 matrix[1155] upper · Q9ProfileRows.mixed_free_selector(true, 11)
  ⟨[(27, -3), (91, 1), (280, 3)], 0⟩,
  -- 349 matrix[1158] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 11)
  ⟨[(59, 2), (91, -1), (280, 32)], 32⟩,
  -- 350 matrix[1159] upper · Q9ProfileRows.mixed_free_selector(true, 12)
  ⟨[(28, -3), (92, 1), (290, 3)], 0⟩,
  -- 351 matrix[1160] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 12)
  ⟨[(44, 1), (286, -9), (287, -8), (288, -7), (289, -3), (290, -3), (291, -9), (292, -8), (293, -9), (294, -9), (295, -9)], 0⟩,
  -- 352 matrix[1163] upper · Q9ProfileRows.mixed_free_selector(true, 13)
  ⟨[(29, -3), (93, 1), (300, 3)], 0⟩,
  -- 353 matrix[1164] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 13)
  ⟨[(45, 1), (296, -9), (297, -8), (298, -7), (299, -3), (300, -3), (301, -9), (302, -8), (303, -9), (304, -9), (305, -9)], 0⟩,
  -- 354 matrix[1166] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 13)
  ⟨[(61, 2), (93, -1), (300, 32)], 32⟩,
  -- 355 matrix[1167] upper · Q9ProfileRows.opposite_zero_of_mixed_degree_le_two(true, 15)
  ⟨[(47, 1)], 0⟩,
  -- 356 matrix[1173] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.2(true, 7, 0)
  ⟨[(23, 2), (39, 2), (55, 1)], 29⟩,
  -- 357 root lower column 11 · Q9ProfileRows.chosen_lower_mixed for .chosen false 11
  ⟨[(11, -1)], -1⟩,
  -- 358 root lower column 21 · Q9ProfileRows.chosen_lower_mixed for .chosen true 5
  ⟨[(21, -1)], -1⟩,
  -- 359 root lower column 27 · Q9ProfileRows.chosen_lower_mixed for .chosen true 11
  ⟨[(27, -1)], -1⟩,
  -- 360 root lower column 39 · Q9ProfileRows.eval_nonneg for .opposite false 7
  ⟨[(39, -1)], 0⟩,
  -- 361 root lower column 46 · Q9ProfileRows.eval_nonneg for .opposite false 14
  ⟨[(46, -1)], 0⟩,
  -- 362 root lower column 47 · Q9ProfileRows.eval_nonneg for .opposite false 15
  ⟨[(47, -1)], 0⟩,
  -- 363 root lower column 48 · Q9ProfileRows.eval_nonneg for .opposite true 0
  ⟨[(48, -1)], 0⟩,
  -- 364 root lower column 49 · Q9ProfileRows.eval_nonneg for .opposite true 1
  ⟨[(49, -1)], 0⟩,
  -- 365 root lower column 50 · Q9ProfileRows.eval_nonneg for .opposite true 2
  ⟨[(50, -1)], 0⟩,
  -- 366 root lower column 52 · Q9ProfileRows.eval_nonneg for .opposite true 4
  ⟨[(52, -1)], 0⟩,
  -- 367 root lower column 57 · Q9ProfileRows.eval_nonneg for .opposite true 9
  ⟨[(57, -1)], 0⟩,
  -- 368 root lower column 81 · Q9ProfileRows.eval_nonneg for .free true 1
  ⟨[(81, -1)], 0⟩,
  -- 369 root lower column 82 · Q9ProfileRows.eval_nonneg for .free true 2
  ⟨[(82, -1)], 0⟩,
  -- 370 root lower column 84 · Q9ProfileRows.eval_nonneg for .free true 4
  ⟨[(84, -1)], 0⟩,
  -- 371 root lower column 100 · Q9ProfileRows.eval_nonneg for .edge false 1 0
  ⟨[(100, -1)], 0⟩,
  -- 372 root lower column 105 · Q9ProfileRows.eval_nonneg for .edge false 2 1
  ⟨[(105, -1)], 0⟩,
  -- 373 root lower column 108 · Q9ProfileRows.eval_nonneg for .edge false 3 0
  ⟨[(108, -1)], 0⟩,
  -- 374 root lower column 109 · Q9ProfileRows.eval_nonneg for .edge false 3 1
  ⟨[(109, -1)], 0⟩,
  -- 375 root lower column 110 · Q9ProfileRows.eval_nonneg for .edge false 3 2
  ⟨[(110, -1)], 0⟩,
  -- 376 root lower column 111 · Q9ProfileRows.eval_nonneg for .edge false 3 3
  ⟨[(111, -1)], 0⟩,
  -- 377 root lower column 114 · Q9ProfileRows.eval_nonneg for .edge false 4 2
  ⟨[(114, -1)], 0⟩,
  -- 378 root lower column 116 · Q9ProfileRows.eval_nonneg for .edge false 5 0
  ⟨[(116, -1)], 0⟩,
  -- 379 root lower column 117 · Q9ProfileRows.eval_nonneg for .edge false 5 1
  ⟨[(117, -1)], 0⟩,
  -- 380 root lower column 118 · Q9ProfileRows.eval_nonneg for .edge false 5 2
  ⟨[(118, -1)], 0⟩,
  -- 381 root lower column 119 · Q9ProfileRows.eval_nonneg for .edge false 5 3
  ⟨[(119, -1)], 0⟩,
  -- 382 root lower column 121 · Q9ProfileRows.eval_nonneg for .edge false 6 1
  ⟨[(121, -1)], 0⟩,
  -- 383 root lower column 122 · Q9ProfileRows.eval_nonneg for .edge false 6 2
  ⟨[(122, -1)], 0⟩,
  -- 384 root lower column 123 · Q9ProfileRows.eval_nonneg for .edge false 6 3
  ⟨[(123, -1)], 0⟩,
  -- 385 root lower column 124 · Q9ProfileRows.eval_nonneg for .edge false 7 0
  ⟨[(124, -1)], 0⟩,
  -- 386 root lower column 125 · Q9ProfileRows.eval_nonneg for .edge false 7 1
  ⟨[(125, -1)], 0⟩,
  -- 387 root lower column 126 · Q9ProfileRows.eval_nonneg for .edge false 7 2
  ⟨[(126, -1)], 0⟩,
  -- 388 root lower column 127 · Q9ProfileRows.eval_nonneg for .edge false 7 3
  ⟨[(127, -1)], 0⟩,
  -- 389 root lower column 128 · Q9ProfileRows.eval_nonneg for .edge false 8 0
  ⟨[(128, -1)], 0⟩,
  -- 390 root lower column 131 · Q9ProfileRows.eval_nonneg for .edge false 8 3
  ⟨[(131, -1)], 0⟩,
  -- 391 root lower column 135 · Q9ProfileRows.eval_nonneg for .edge false 9 3
  ⟨[(135, -1)], 0⟩,
  -- 392 root lower column 136 · Q9ProfileRows.eval_nonneg for .edge false 10 0
  ⟨[(136, -1)], 0⟩,
  -- 393 root lower column 137 · Q9ProfileRows.eval_nonneg for .edge false 10 1
  ⟨[(137, -1)], 0⟩,
  -- 394 root lower column 138 · Q9ProfileRows.eval_nonneg for .edge false 10 2
  ⟨[(138, -1)], 0⟩,
  -- 395 root lower column 139 · Q9ProfileRows.eval_nonneg for .edge false 10 3
  ⟨[(139, -1)], 0⟩,
  -- 396 root lower column 141 · Q9ProfileRows.eval_nonneg for .edge false 11 1
  ⟨[(141, -1)], 0⟩,
  -- 397 root lower column 142 · Q9ProfileRows.eval_nonneg for .edge false 11 2
  ⟨[(142, -1)], 0⟩,
  -- 398 root lower column 143 · Q9ProfileRows.eval_nonneg for .edge false 11 3
  ⟨[(143, -1)], 0⟩,
  -- 399 root lower column 144 · Q9ProfileRows.eval_nonneg for .edge false 12 0
  ⟨[(144, -1)], 0⟩,
  -- 400 root lower column 145 · Q9ProfileRows.eval_nonneg for .edge false 12 1
  ⟨[(145, -1)], 0⟩,
  -- 401 root lower column 146 · Q9ProfileRows.eval_nonneg for .edge false 12 2
  ⟨[(146, -1)], 0⟩,
  -- 402 root lower column 147 · Q9ProfileRows.eval_nonneg for .edge false 12 3
  ⟨[(147, -1)], 0⟩,
  -- 403 root lower column 148 · Q9ProfileRows.eval_nonneg for .edge false 13 0
  ⟨[(148, -1)], 0⟩,
  -- 404 root lower column 149 · Q9ProfileRows.eval_nonneg for .edge false 13 1
  ⟨[(149, -1)], 0⟩,
  -- 405 root lower column 150 · Q9ProfileRows.eval_nonneg for .edge false 13 2
  ⟨[(150, -1)], 0⟩,
  -- 406 root lower column 151 · Q9ProfileRows.eval_nonneg for .edge false 13 3
  ⟨[(151, -1)], 0⟩,
  -- 407 root lower column 152 · Q9ProfileRows.eval_nonneg for .edge false 14 0
  ⟨[(152, -1)], 0⟩,
  -- 408 root lower column 153 · Q9ProfileRows.eval_nonneg for .edge false 14 1
  ⟨[(153, -1)], 0⟩,
  -- 409 root lower column 154 · Q9ProfileRows.eval_nonneg for .edge false 14 2
  ⟨[(154, -1)], 0⟩,
  -- 410 root lower column 155 · Q9ProfileRows.eval_nonneg for .edge false 14 3
  ⟨[(155, -1)], 0⟩,
  -- 411 root lower column 156 · Q9ProfileRows.eval_nonneg for .edge false 15 0
  ⟨[(156, -1)], 0⟩,
  -- 412 root lower column 157 · Q9ProfileRows.eval_nonneg for .edge false 15 1
  ⟨[(157, -1)], 0⟩,
  -- 413 root lower column 158 · Q9ProfileRows.eval_nonneg for .edge false 15 2
  ⟨[(158, -1)], 0⟩,
  -- 414 root lower column 159 · Q9ProfileRows.eval_nonneg for .edge false 15 3
  ⟨[(159, -1)], 0⟩,
  -- 415 root lower column 161 · Q9ProfileRows.eval_nonneg for .edge true 0 1
  ⟨[(161, -1)], 0⟩,
  -- 416 root lower column 164 · Q9ProfileRows.eval_nonneg for .edge true 1 0
  ⟨[(164, -1)], 0⟩,
  -- 417 root lower column 166 · Q9ProfileRows.eval_nonneg for .edge true 1 2
  ⟨[(166, -1)], 0⟩,
  -- 418 root lower column 167 · Q9ProfileRows.eval_nonneg for .edge true 1 3
  ⟨[(167, -1)], 0⟩,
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
  -- 429 root lower column 180 · Q9ProfileRows.eval_nonneg for .edge true 5 0
  ⟨[(180, -1)], 0⟩,
  -- 430 root lower column 181 · Q9ProfileRows.eval_nonneg for .edge true 5 1
  ⟨[(181, -1)], 0⟩,
  -- 431 root lower column 182 · Q9ProfileRows.eval_nonneg for .edge true 5 2
  ⟨[(182, -1)], 0⟩,
  -- 432 root lower column 184 · Q9ProfileRows.eval_nonneg for .edge true 6 0
  ⟨[(184, -1)], 0⟩,
  -- 433 root lower column 185 · Q9ProfileRows.eval_nonneg for .edge true 6 1
  ⟨[(185, -1)], 0⟩,
  -- 434 root lower column 186 · Q9ProfileRows.eval_nonneg for .edge true 6 2
  ⟨[(186, -1)], 0⟩,
  -- 435 root lower column 187 · Q9ProfileRows.eval_nonneg for .edge true 6 3
  ⟨[(187, -1)], 0⟩,
  -- 436 root lower column 191 · Q9ProfileRows.eval_nonneg for .edge true 7 3
  ⟨[(191, -1)], 0⟩,
  -- 437 root lower column 192 · Q9ProfileRows.eval_nonneg for .edge true 8 0
  ⟨[(192, -1)], 0⟩,
  -- 438 root lower column 195 · Q9ProfileRows.eval_nonneg for .edge true 8 3
  ⟨[(195, -1)], 0⟩,
  -- 439 root lower column 196 · Q9ProfileRows.eval_nonneg for .edge true 9 0
  ⟨[(196, -1)], 0⟩,
  -- 440 root lower column 197 · Q9ProfileRows.eval_nonneg for .edge true 9 1
  ⟨[(197, -1)], 0⟩,
  -- 441 root lower column 198 · Q9ProfileRows.eval_nonneg for .edge true 9 2
  ⟨[(198, -1)], 0⟩,
  -- 442 root lower column 199 · Q9ProfileRows.eval_nonneg for .edge true 9 3
  ⟨[(199, -1)], 0⟩,
  -- 443 root lower column 200 · Q9ProfileRows.eval_nonneg for .edge true 10 0
  ⟨[(200, -1)], 0⟩,
  -- 444 root lower column 202 · Q9ProfileRows.eval_nonneg for .edge true 10 2
  ⟨[(202, -1)], 0⟩,
  -- 445 root lower column 203 · Q9ProfileRows.eval_nonneg for .edge true 10 3
  ⟨[(203, -1)], 0⟩,
  -- 446 root lower column 205 · Q9ProfileRows.eval_nonneg for .edge true 11 1
  ⟨[(205, -1)], 0⟩,
  -- 447 root lower column 206 · Q9ProfileRows.eval_nonneg for .edge true 11 2
  ⟨[(206, -1)], 0⟩,
  -- 448 root lower column 207 · Q9ProfileRows.eval_nonneg for .edge true 11 3
  ⟨[(207, -1)], 0⟩,
  -- 449 root lower column 208 · Q9ProfileRows.eval_nonneg for .edge true 12 0
  ⟨[(208, -1)], 0⟩,
  -- 450 root lower column 209 · Q9ProfileRows.eval_nonneg for .edge true 12 1
  ⟨[(209, -1)], 0⟩,
  -- 451 root lower column 211 · Q9ProfileRows.eval_nonneg for .edge true 12 3
  ⟨[(211, -1)], 0⟩,
  -- 452 root lower column 213 · Q9ProfileRows.eval_nonneg for .edge true 13 1
  ⟨[(213, -1)], 0⟩,
  -- 453 root lower column 214 · Q9ProfileRows.eval_nonneg for .edge true 13 2
  ⟨[(214, -1)], 0⟩,
  -- 454 root lower column 215 · Q9ProfileRows.eval_nonneg for .edge true 13 3
  ⟨[(215, -1)], 0⟩,
  -- 455 root lower column 216 · Q9ProfileRows.eval_nonneg for .edge true 14 0
  ⟨[(216, -1)], 0⟩,
  -- 456 root lower column 226 · Q9ProfileRows.eval_nonneg for .mix 3 1 1
  ⟨[(226, -1)], 0⟩,
  -- 457 root lower column 227 · Q9ProfileRows.eval_nonneg for .mix 3 1 2
  ⟨[(227, -1)], 0⟩,
  -- 458 root lower column 228 · Q9ProfileRows.eval_nonneg for .mix 3 1 3
  ⟨[(228, -1)], 0⟩,
  -- 459 root lower column 229 · Q9ProfileRows.eval_nonneg for .mix 3 1 4
  ⟨[(229, -1)], 0⟩,
  -- 460 root lower column 231 · Q9ProfileRows.eval_nonneg for .mix 3 2 1
  ⟨[(231, -1)], 0⟩,
  -- 461 root lower column 232 · Q9ProfileRows.eval_nonneg for .mix 3 2 2
  ⟨[(232, -1)], 0⟩,
  -- 462 root lower column 233 · Q9ProfileRows.eval_nonneg for .mix 3 3 1
  ⟨[(233, -1)], 0⟩,
  -- 463 root lower column 234 · Q9ProfileRows.eval_nonneg for .mix 3 4 1
  ⟨[(234, -1)], 0⟩,
  -- 464 root lower column 235 · Q9ProfileRows.eval_nonneg for .mix 3 5 1
  ⟨[(235, -1)], 0⟩,
  -- 465 root lower column 236 · Q9ProfileRows.eval_nonneg for .mix 5 1 1
  ⟨[(236, -1)], 0⟩,
  -- 466 root lower column 237 · Q9ProfileRows.eval_nonneg for .mix 5 1 2
  ⟨[(237, -1)], 0⟩,
  -- 467 root lower column 238 · Q9ProfileRows.eval_nonneg for .mix 5 1 3
  ⟨[(238, -1)], 0⟩,
  -- 468 root lower column 239 · Q9ProfileRows.eval_nonneg for .mix 5 1 4
  ⟨[(239, -1)], 0⟩,
  -- 469 root lower column 241 · Q9ProfileRows.eval_nonneg for .mix 5 2 1
  ⟨[(241, -1)], 0⟩,
  -- 470 root lower column 242 · Q9ProfileRows.eval_nonneg for .mix 5 2 2
  ⟨[(242, -1)], 0⟩,
  -- 471 root lower column 243 · Q9ProfileRows.eval_nonneg for .mix 5 3 1
  ⟨[(243, -1)], 0⟩,
  -- 472 root lower column 244 · Q9ProfileRows.eval_nonneg for .mix 5 4 1
  ⟨[(244, -1)], 0⟩,
  -- 473 root lower column 246 · Q9ProfileRows.eval_nonneg for .mix 6 1 1
  ⟨[(246, -1)], 0⟩,
  -- 474 root lower column 247 · Q9ProfileRows.eval_nonneg for .mix 6 1 2
  ⟨[(247, -1)], 0⟩,
  -- 475 root lower column 248 · Q9ProfileRows.eval_nonneg for .mix 6 1 3
  ⟨[(248, -1)], 0⟩,
  -- 476 root lower column 249 · Q9ProfileRows.eval_nonneg for .mix 6 1 4
  ⟨[(249, -1)], 0⟩,
  -- 477 root lower column 250 · Q9ProfileRows.eval_nonneg for .mix 6 1 5
  ⟨[(250, -1)], 0⟩,
  -- 478 root lower column 251 · Q9ProfileRows.eval_nonneg for .mix 6 2 1
  ⟨[(251, -1)], 0⟩,
  -- 479 root lower column 252 · Q9ProfileRows.eval_nonneg for .mix 6 2 2
  ⟨[(252, -1)], 0⟩,
  -- 480 root lower column 253 · Q9ProfileRows.eval_nonneg for .mix 6 3 1
  ⟨[(253, -1)], 0⟩,
  -- 481 root lower column 254 · Q9ProfileRows.eval_nonneg for .mix 6 4 1
  ⟨[(254, -1)], 0⟩,
  -- 482 root lower column 255 · Q9ProfileRows.eval_nonneg for .mix 6 5 1
  ⟨[(255, -1)], 0⟩,
  -- 483 root lower column 256 · Q9ProfileRows.eval_nonneg for .mix 8 1 1
  ⟨[(256, -1)], 0⟩,
  -- 484 root lower column 257 · Q9ProfileRows.eval_nonneg for .mix 8 1 2
  ⟨[(257, -1)], 0⟩,
  -- 485 root lower column 258 · Q9ProfileRows.eval_nonneg for .mix 8 1 3
  ⟨[(258, -1)], 0⟩,
  -- 486 root lower column 259 · Q9ProfileRows.eval_nonneg for .mix 8 1 4
  ⟨[(259, -1)], 0⟩,
  -- 487 root lower column 261 · Q9ProfileRows.eval_nonneg for .mix 8 2 1
  ⟨[(261, -1)], 0⟩,
  -- 488 root lower column 262 · Q9ProfileRows.eval_nonneg for .mix 8 2 2
  ⟨[(262, -1)], 0⟩,
  -- 489 root lower column 263 · Q9ProfileRows.eval_nonneg for .mix 8 3 1
  ⟨[(263, -1)], 0⟩,
  -- 490 root lower column 264 · Q9ProfileRows.eval_nonneg for .mix 8 4 1
  ⟨[(264, -1)], 0⟩,
  -- 491 root lower column 266 · Q9ProfileRows.eval_nonneg for .mix 10 1 1
  ⟨[(266, -1)], 0⟩,
  -- 492 root lower column 267 · Q9ProfileRows.eval_nonneg for .mix 10 1 2
  ⟨[(267, -1)], 0⟩,
  -- 493 root lower column 268 · Q9ProfileRows.eval_nonneg for .mix 10 1 3
  ⟨[(268, -1)], 0⟩,
  -- 494 root lower column 269 · Q9ProfileRows.eval_nonneg for .mix 10 1 4
  ⟨[(269, -1)], 0⟩,
  -- 495 root lower column 271 · Q9ProfileRows.eval_nonneg for .mix 10 2 1
  ⟨[(271, -1)], 0⟩,
  -- 496 root lower column 272 · Q9ProfileRows.eval_nonneg for .mix 10 2 2
  ⟨[(272, -1)], 0⟩,
  -- 497 root lower column 273 · Q9ProfileRows.eval_nonneg for .mix 10 3 1
  ⟨[(273, -1)], 0⟩,
  -- 498 root lower column 274 · Q9ProfileRows.eval_nonneg for .mix 10 4 1
  ⟨[(274, -1)], 0⟩,
  -- 499 root lower column 276 · Q9ProfileRows.eval_nonneg for .mix 11 1 1
  ⟨[(276, -1)], 0⟩,
  -- 500 root lower column 277 · Q9ProfileRows.eval_nonneg for .mix 11 1 2
  ⟨[(277, -1)], 0⟩,
  -- 501 root lower column 278 · Q9ProfileRows.eval_nonneg for .mix 11 1 3
  ⟨[(278, -1)], 0⟩,
  -- 502 root lower column 279 · Q9ProfileRows.eval_nonneg for .mix 11 1 4
  ⟨[(279, -1)], 0⟩,
  -- 503 root lower column 281 · Q9ProfileRows.eval_nonneg for .mix 11 2 1
  ⟨[(281, -1)], 0⟩,
  -- 504 root lower column 282 · Q9ProfileRows.eval_nonneg for .mix 11 2 2
  ⟨[(282, -1)], 0⟩,
  -- 505 root lower column 283 · Q9ProfileRows.eval_nonneg for .mix 11 3 1
  ⟨[(283, -1)], 0⟩,
  -- 506 root lower column 284 · Q9ProfileRows.eval_nonneg for .mix 11 4 1
  ⟨[(284, -1)], 0⟩,
  -- 507 root lower column 286 · Q9ProfileRows.eval_nonneg for .mix 12 1 1
  ⟨[(286, -1)], 0⟩,
  -- 508 root lower column 287 · Q9ProfileRows.eval_nonneg for .mix 12 1 2
  ⟨[(287, -1)], 0⟩,
  -- 509 root lower column 288 · Q9ProfileRows.eval_nonneg for .mix 12 1 3
  ⟨[(288, -1)], 0⟩,
  -- 510 root lower column 289 · Q9ProfileRows.eval_nonneg for .mix 12 1 4
  ⟨[(289, -1)], 0⟩,
  -- 511 root lower column 291 · Q9ProfileRows.eval_nonneg for .mix 12 2 1
  ⟨[(291, -1)], 0⟩,
  -- 512 root lower column 292 · Q9ProfileRows.eval_nonneg for .mix 12 2 2
  ⟨[(292, -1)], 0⟩,
  -- 513 root lower column 293 · Q9ProfileRows.eval_nonneg for .mix 12 3 1
  ⟨[(293, -1)], 0⟩,
  -- 514 root lower column 294 · Q9ProfileRows.eval_nonneg for .mix 12 4 1
  ⟨[(294, -1)], 0⟩,
  -- 515 root lower column 296 · Q9ProfileRows.eval_nonneg for .mix 13 1 1
  ⟨[(296, -1)], 0⟩,
  -- 516 root lower column 297 · Q9ProfileRows.eval_nonneg for .mix 13 1 2
  ⟨[(297, -1)], 0⟩,
  -- 517 root lower column 298 · Q9ProfileRows.eval_nonneg for .mix 13 1 3
  ⟨[(298, -1)], 0⟩,
  -- 518 root lower column 299 · Q9ProfileRows.eval_nonneg for .mix 13 1 4
  ⟨[(299, -1)], 0⟩,
  -- 519 root lower column 301 · Q9ProfileRows.eval_nonneg for .mix 13 2 1
  ⟨[(301, -1)], 0⟩,
  -- 520 root lower column 302 · Q9ProfileRows.eval_nonneg for .mix 13 2 2
  ⟨[(302, -1)], 0⟩,
  -- 521 root lower column 303 · Q9ProfileRows.eval_nonneg for .mix 13 3 1
  ⟨[(303, -1)], 0⟩,
  -- 522 root lower column 304 · Q9ProfileRows.eval_nonneg for .mix 13 4 1
  ⟨[(304, -1)], 0⟩,
  -- 523 root upper column 3 · Q9ProfileRows.chosen_upper_mixed for .chosen false 3
  ⟨[(3, 1)], 5⟩,
  -- 524 root upper column 5 · Q9ProfileRows.chosen_upper_mixed for .chosen false 5
  ⟨[(5, 1)], 5⟩,
  -- 525 root upper column 6 · Q9ProfileRows.chosen_upper_mixed for .chosen false 6
  ⟨[(6, 1)], 5⟩,
  -- 526 root upper column 7 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 7
  ⟨[(7, 1)], 0⟩,
  -- 527 root upper column 14 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 14
  ⟨[(14, 1)], 0⟩,
  -- 528 root upper column 15 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 15
  ⟨[(15, 1)], 0⟩,
  -- 529 root upper column 16 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 0
  ⟨[(16, 1)], 0⟩,
  -- 530 root upper column 17 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 1
  ⟨[(17, 1)], 0⟩,
  -- 531 root upper column 18 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 2
  ⟨[(18, 1)], 0⟩,
  -- 532 root upper column 20 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 4
  ⟨[(20, 1)], 0⟩,
  -- 533 root upper column 25 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 9
  ⟨[(25, 1)], 0⟩,
  -- 534 root upper column 29 · Q9ProfileRows.chosen_upper_mixed for .chosen true 13
  ⟨[(29, 1)], 5⟩,
  -- 535 root upper column 299 · Q9ProfileRows.mix_upper for .mix 13 1 4
  ⟨[(299, 1)], 1⟩
]

private def node2 : Refutation 314 :=
  (.combination [
    (0, 14029168824), (1, 27083275604), (2, 15258852136), (3, 1009505904), (5, 427268424), (10, 427268424),
    (11, 2155161492), (12, 3067627816), (14, 1727893068), (15, 1864042752), (16, 2873548656), (17, 1145655588),
    (18, 1145655588), (21, 1145655588), (22, 2155161492), (25, 1683687896), (28, 718387164), (30, 291118740),
    (31, 1145655588), (32, 2155161492), (35, 1683687896), (38, 718387164), (40, 291118740), (42, 136149684),
    (43, 1145655588), (47, 1300624644), (50, 291118740), (54, 965300732), (60, 427268424), (61, 1436774328),
    (64, 854536848), (65, 854536848), (67, 965300732), (69, 291118740), (70, 538032308), (72, 427268424),
    (76, 965300732), (77, 291118740), (78, 538032308), (81, 427268424), (82, 1300624644), (84, 291118740),
    (88, 1009505904), (94, 26674826552), (95, 10076773036), (101, 3426418968), (103, 3508989336), (107, 1437801618),
    (108, 1437801618), (111, 4864220586), (113, 4946790954), (116, 1437801618), (117, 1437801618), (119, 5775070467),
    (120, 5836998243), (123, 910849881), (127, 1077767469), (128, 2598139455), (130, 910849881), (133, 910849881),
    (135, 1077767469), (136, 967819335), (138, 890207289), (142, 2536211679), (143, 1180980429), (145, 890207289),
    (148, 890207289), (150, 905891559), (151, 1180980429), (158, 3426418968), (159, 3508989336), (160, 1630320120),
    (161, 1630320120), (162, 1630320120), (163, 5946946377), (164, 6050159337), (167, 1437801618), (168, 1437801618),
    (170, 5775070467), (172, 5836998243), (175, 1437801618), (176, 1437801618), (179, 5775070467), (180, 5836998243),
    (182, 910849881), (184, 910849881), (186, 1077767469), (188, 967819335), (190, 910849881), (192, 910849881),
    (193, 1077767469), (194, 967819335), (196, 890207289), (198, 890207289), (199, 905891559), (200, 1180980429),
    (203, 890207289), (205, 890207289), (206, 905891559), (207, 1180980429), (208, 1630320120), (209, 1630320120),
    (210, 5946946377), (211, 6050159337), (212, 1630320120), (213, 1630320120), (214, 1630320120), (216, 5946946377),
    (217, 6050159337), (219, 131219375892), (220, 18986937640), (222, 19860293860), (224, 21724336612), (225, 305789309475),
    (226, 27984242150), (227, 30375195530), (228, 13394382730), (229, 21724336612), (230, 304588168653), (231, 27991983122),
    (232, 30251339978), (233, 13353097546), (234, 280085678796), (235, 26674826552), (236, 26674826552), (237, 13337413276),
    (238, 14967733396), (240, 337280548308), (241, 30111793316), (242, 33973490408), (243, 14390177890), (244, 16210428564),
    (246, 310821955077), (247, 33007695512), (248, 31452962999), (249, 13394382730), (250, 303819020808), (251, 31393598588),
    (252, 30375195530), (253, 13394382730), (254, 310347175461), (255, 33007695512), (256, 31432320407), (257, 13353097546),
    (258, 232294498716), (259, 24676105476), (260, 23533846866), (261, 9994350990), (262, 14967733396), (263, 11608986840),
    (279, 1377386172), (280, 1872808380), (281, 541699092), (282, 294510144), (283, 377080512), (285, 111931776),
    (302, 3358746556), (303, 1145655588), (304, 1630853488), (305, 1921972228), (309, 1921972228), (313, 2873548656),
    (314, 300322182), (315, 9203442), (316, 302902506), (317, 11783766), (321, 44205172), (323, 1974806636),
    (325, 898742020), (326, 1974806636), (329, 898742020), (331, 97039580), (334, 3462468229), (335, 3353664567),
    (336, 693540290), (337, 652255106), (338, 5358405624), (339, 1478486166), (340, 1437200982), (342, 1793215035),
    (344, 1720535909), (346, 2596567314), (356, 291118740), (364, 2338011852), (365, 3211368072), (366, 3274353654),
    (367, 3274353654), (368, 2920249332), (370, 910849881), (371, 890207289), (374, 2582429916), (375, 2873548656),
    (379, 2582429916), (381, 2873548656), (383, 2019011808), (384, 2019011808), (386, 2873548656), (387, 2019011808),
    (388, 2019011808), (389, 1727893068), (390, 2829343484), (391, 4460196972), (396, 2582429916), (397, 1974806636),
    (398, 538032308), (399, 1683687896), (403, 2582429916), (405, 538032308), (406, 1974806636), (407, 1683687896),
    (408, 1727893068), (409, 335323912), (410, 335323912), (411, 2873548656), (412, 1145655588), (413, 582237480),
    (414, 582237480), (415, 1145655588), (423, 910849881), (430, 890207289), (433, 1630320120), (436, 1630320120),
    (446, 910849881), (452, 890207289), (457, 30375195530), (458, 15187597765), (460, 3586430070), (461, 15785336110),
    (462, 597738345), (463, 1195476690), (466, 30563559182), (467, 15385852659), (468, 208146136), (469, 3545144886),
    (470, 15924673606), (471, 746967083), (472, 1285788030), (474, 26674826552), (475, 13337413276), (479, 13337413276),
    (484, 33973490408), (485, 16986745204), (487, 5193134628), (488, 18251874982), (489, 1265129778), (490, 2530259556),
    (491, 1198822020), (492, 45445555616), (493, 27386975347), (494, 9328395078), (495, 4664197539), (496, 25832242834),
    (497, 7773662565), (498, 6218930052), (500, 41134485740), (501, 24153672940), (502, 7172860140), (503, 3586430070),
    (504, 23135269882), (505, 6154457082), (506, 5136054024), (507, 531220896), (508, 45610696352), (509, 27531473491),
    (510, 9452250630), (511, 4726125315), (512, 25956098386), (513, 7876875525), (514, 6301500420), (516, 34169281524),
    (517, 20629785648), (518, 7090289772), (519, 3545144886), (520, 19487527038), (521, 5948031162), (522, 4805772552),
    (523, 118369056), (527, 16017416140), (528, 16017416140), (529, 11785313364), (530, 3374484058), (531, 14113196548),
    (532, 10281179038), (533, 10157323486), (534, 11045568732)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node2_checked : check (⟨[(225, 1)], 13⟩ :: rows) node2 = true :=
  by decide +kernel

private def node10 : Refutation 314 :=
  (.combination [
    (0, 2470027), (1, 3731618), (2, 2920034), (4, 3886818), (5, 3514338), (6, 1900866),
    (8, 3751554), (9, 981323), (10, 223421), (12, 62080), (17, 78147), (18, 508922),
    (19, 732343), (21, 446842), (22, 419102), (23, 642523), (24, 195681), (25, 195681),
    (28, 285501), (29, 508922), (32, 446842), (35, 223421), (38, 285501), (39, 508922),
    (42, 446842), (45, 223421), (49, 62080), (50, 285501), (54, 223421), (61, 239488),
    (64, 16067), (67, 117534), (68, 340955), (70, 71521), (71, 195681), (72, 195681),
    (73, 16067), (74, 239488), (77, 177408), (79, 78147), (80, 16067), (83, 239488),
    (85, 177408), (88, 78147), (89, 223421), (92, 16067), (93, 16067), (95, 223421),
    (101, 2959569), (102, 888203), (108, 596603), (110, 565563), (118, 596603), (120, 565563),
    (126, 1131126), (127, 1131126), (130, 534523), (134, 62080), (137, 534523), (140, 534523),
    (142, 62080), (145, 565563), (152, 565563), (155, 565563), (162, 31040), (163, 31040),
    (165, 627643), (166, 596603), (167, 31040), (168, 31040), (170, 1193206), (171, 1131126),
    (177, 1131126), (179, 1131126), (186, 1131126), (187, 1131126), (189, 534523), (191, 534523),
    (194, 62080), (197, 534523), (199, 534523), (200, 62080), (203, 565563), (205, 565563),
    (210, 565563), (212, 565563), (215, 31040), (216, 31040), (217, 1193206), (218, 1131126),
    (220, 31040), (221, 31040), (223, 1193206), (224, 1131126), (226, 15175509), (227, 2029107),
    (229, 2118927), (231, 2508089), (232, 27794842), (233, 3751554), (234, 4563138), (235, 415760),
    (236, 2508089), (237, 32304732), (238, 3751554), (239, 4656258), (240, 384720), (241, 26729466),
    (242, 3565314), (243, 2866449), (244, 832224), (245, 981323), (247, 40635276), (248, 4470018),
    (249, 5221821), (250, 950283), (251, 1203708), (253, 31697811), (254, 5140281), (255, 4563138),
    (256, 415760), (257, 22482828), (258, 3824738), (259, 3731618), (261, 31884051), (262, 5140281),
    (263, 4656258), (264, 384720), (265, 19434090), (266, 3886818), (267, 3886818), (269, 981323),
    (270, 180843), (289, 968046), (290, 595566), (292, 260602), (308, 415760), (309, 384720),
    (310, 195681), (311, 375321), (312, 386962), (316, 386962), (320, 594284), (326, 149099),
    (330, 446842), (332, 124160), (333, 446842), (336, 124160), (341, 859411), (342, 1025715),
    (343, 324981), (344, 293941), (345, 1005602), (346, 557843), (347, 526803), (349, 405792),
    (351, 603136), (353, 501202), (371, 1078824), (372, 1168644), (373, 426680), (374, 426680),
    (375, 1053905), (377, 534523), (378, 565563), (380, 59880), (381, 571002), (382, 642523),
    (385, 59880), (386, 571002), (388, 642523), (390, 446842), (391, 446842), (392, 16067),
    (393, 571002), (394, 446842), (395, 446842), (396, 301568), (397, 642523), (398, 1049978),
    (399, 8852), (402, 16067), (403, 603136), (404, 518363), (405, 177408), (406, 478976),
    (408, 16067), (410, 603136), (412, 177408), (413, 518363), (414, 478976), (415, 285501),
    (418, 587069), (419, 285501), (420, 145274), (421, 145274), (422, 301568), (430, 534523),
    (437, 565563), (453, 534523), (459, 565563), (464, 9591622), (465, 5850036), (466, 2108450),
    (468, 6255828), (469, 2514242), (470, 2920034), (473, 12697896), (474, 9029494), (475, 5361092),
    (476, 3886818), (477, 9331062), (478, 5662660), (479, 5964228), (480, 2982114), (481, 6472452),
    (482, 4438227), (483, 2404002), (484, 1202001), (486, 3888461), (487, 1854236), (488, 1304470),
    (491, 12178374), (492, 8408038), (493, 4637702), (494, 3321255), (495, 8658639), (496, 4888303),
    (497, 5138904), (498, 2569452), (499, 15757992), (500, 11610614), (501, 7463236), (502, 3731618),
    (503, 11033471), (504, 6886093), (505, 6308950), (506, 2000189), (507, 14926472), (508, 11194854),
    (509, 7463236), (510, 3731618), (511, 11101734), (512, 7370116), (513, 7276996), (514, 3452258),
    (515, 16316712), (516, 12045174), (517, 7773636), (518, 3886818), (519, 11561151), (520, 7289613),
    (521, 6805590), (522, 2434749), (523, 11660454), (524, 7773636), (525, 3886818), (527, 7773636),
    (528, 3886818), (529, 3886818), (534, 3440494), (535, 3472628), (536, 2640014), (537, 930462),
    (538, 3102894), (539, 2055049), (540, 2148169), (541, 2417153)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node10_checked : check (⟨[(225, 1)], 15⟩ :: ⟨[(230, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(300, 1)], 0⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(225, -1)], -14⟩ :: rows) node10 = true :=
  by decide +kernel

private def node13 : Refutation 314 :=
  (.combination [
    (0, 1081968), (1, 908262), (3, 1088316), (4, 927486), (6, 915972), (7, 913488),
    (8, 24984), (10, 781422), (12, 414), (14, 5994), (16, 5994), (17, 414),
    (20, 119774), (21, 120188), (23, 168462), (24, 126182), (25, 126596), (26, 168462),
    (27, 181278), (30, 113366), (31, 113780), (32, 155646), (34, 168462), (35, 48688),
    (38, 48274), (40, 119774), (41, 120188), (42, 168462), (44, 168462), (45, 55096),
    (48, 54682), (51, 113366), (52, 113780), (54, 106958), (55, 112952), (58, 414),
    (61, 48688), (62, 48688), (63, 49102), (66, 48688), (69, 125768), (70, 126182),
    (72, 168462), (73, 168462), (74, 181278), (75, 42694), (76, 55096), (79, 49102),
    (81, 48688), (82, 49102), (85, 48688), (87, 54682), (90, 55096), (92, 414),
    (94, 42694), (95, 55510), (97, 414), (100, 48688), (101, 48688), (103, 757350),
    (105, 76884), (110, 109506), (112, 183858), (120, 109506), (122, 183858), (123, 816),
    (128, 219828), (129, 247392), (132, 74352), (135, 35970), (136, 35154), (138, 35970),
    (139, 110322), (142, 110322), (150, 63534), (152, 183858), (153, 63534), (154, 63534),
    (157, 63534), (160, 120324), (164, 113670), (165, 109506), (167, 223176), (168, 297528),
    (169, 113670), (170, 113670), (171, 4164), (172, 286710), (173, 407850), (175, 816),
    (178, 816), (179, 219012), (181, 246576), (187, 816), (188, 219828), (189, 247392),
    (191, 110322), (193, 110322), (199, 110322), (201, 110322), (205, 63534), (207, 63534),
    (210, 121140), (212, 63534), (214, 63534), (216, 120324), (217, 116844), (218, 116844),
    (219, 289884), (220, 411024), (221, 7338), (222, 116844), (223, 116844), (225, 289884),
    (226, 411024), (227, 3174), (228, 2334762), (229, 360564), (231, 347748), (233, 341340),
    (234, 5521995), (235, 927486), (236, 1088316), (238, 360564), (239, 5762277), (240, 908262),
    (241, 909504), (243, 4502736), (244, 441324), (245, 428832), (246, 208170), (247, 248076),
    (249, 7586766), (250, 928728), (251, 1225386), (252, 41808), (253, 359382), (255, 5818194),
    (256, 947952), (257, 1088316), (258, 3174), (259, 5250252), (260, 922380), (261, 1081968),
    (263, 5793174), (264, 928728), (265, 947952), (266, 22398), (267, 4579860), (268, 915972),
    (269, 915972), (271, 273648), (272, 233638), (273, 20846), (274, 292320), (275, 48720),
    (277, 100080), (278, 16680), (279, 599904), (281, 99984), (282, 76896), (283, 12816),
    (288, 443616), (290, 73936), (302, 48720), (304, 19224), (310, 3174), (311, 15990),
    (312, 12816), (321, 6408), (328, 6246), (332, 12816), (338, 828), (343, 30945),
    (344, 98871), (347, 84450), (349, 19224), (351, 80415), (353, 135525), (354, 4164),
    (355, 149052), (370, 159100), (371, 159454), (372, 273648), (373, 218436), (374, 323532),
    (375, 11190), (376, 30414), (377, 335106), (379, 74352), (382, 12816), (383, 168462),
    (384, 181278), (385, 48688), (388, 181278), (389, 61504), (390, 181278), (392, 12816),
    (395, 119774), (399, 181278), (400, 169290), (401, 828), (404, 42694), (405, 156474),
    (406, 181278), (407, 48688), (408, 828), (410, 55510), (412, 169290), (413, 11988),
    (414, 60676), (415, 180450), (417, 5994), (420, 113780), (421, 6822), (424, 828),
    (432, 110322), (433, 816), (434, 40134), (439, 63534), (440, 67698), (445, 3174),
    (446, 3174), (447, 816), (448, 816), (454, 43308), (455, 110322), (456, 816),
    (457, 43308), (460, 70872), (461, 63534), (462, 70872), (466, 2782458), (467, 1774557),
    (468, 766656), (470, 1854972), (471, 847071), (472, 927486), (475, 2724786), (476, 1950807),
    (477, 1176828), (478, 809424), (479, 1816524), (480, 1042545), (481, 908262), (483, 453816),
    (484, 233154), (485, 12492), (488, 226908), (489, 6246), (493, 3464064), (494, 2429538),
    (495, 1395012), (496, 849450), (497, 2577144), (498, 1542618), (499, 1690224), (500, 845112),
    (501, 3734316), (502, 2649174), (503, 1564032), (504, 482064), (505, 2789538), (506, 1704396),
    (507, 1844760), (508, 903156), (509, 3245904), (510, 2163936), (511, 1081968), (513, 2323524),
    (514, 1241556), (515, 1401144), (516, 478764), (517, 3580524), (518, 2654970), (519, 1729416),
    (520, 826260), (521, 2674194), (522, 1748640), (523, 1767864), (524, 883932), (525, 2747916),
    (526, 1831944), (527, 915972), (529, 1831944), (530, 915972), (531, 915972), (536, 592274),
    (537, 605978), (538, 566382), (539, 397602), (540, 838374), (541, 711006), (542, 523854),
    (543, 827676)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node13_checked : check (⟨[(280, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(225, -1)], -16⟩ :: ⟨[(230, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(300, 1)], 0⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(225, -1)], -14⟩ :: rows) node13 = true :=
  by decide +kernel

private def node14 : Refutation 314 :=
  (.combination [
    (0, 6051), (1, 348), (3, 402), (4, 336), (6, 708), (7, 588),
    (10, 357), (11, 222), (12, 3), (15, 3), (18, 1), (19, 77),
    (20, 13), (21, 16), (23, 9), (24, 10), (25, 13), (26, 9),
    (27, 3), (28, 3), (30, 13), (31, 16), (32, 9), (34, 9),
    (36, 1), (37, 4), (40, 9), (41, 12), (42, 3), (44, 9),
    (46, 3), (47, 6), (49, 6), (51, 9), (52, 12), (54, 9),
    (56, 3), (63, 76), (66, 73), (68, 73), (71, 70), (73, 6),
    (75, 76), (76, 73), (79, 73), (81, 76), (82, 74), (85, 77),
    (87, 77), (90, 74), (91, 3), (94, 77), (95, 69), (97, 3),
    (100, 74), (101, 72), (103, 465), (104, 21), (106, 27), (108, 27),
    (111, 18), (112, 48), (114, 27), (117, 27), (118, 27), (122, 21),
    (123, 30), (124, 27), (128, 3), (129, 45), (131, 3), (133, 15),
    (134, 42), (135, 90), (138, 90), (140, 15), (142, 48), (149, 27),
    (150, 51), (152, 21), (153, 51), (154, 51), (157, 24), (164, 45),
    (165, 72), (168, 51), (169, 45), (170, 72), (172, 51), (173, 141),
    (175, 30), (178, 3), (181, 42), (183, 30), (186, 3), (189, 42),
    (192, 15), (193, 48), (199, 75), (200, 42), (205, 51), (207, 24),
    (212, 51), (214, 24), (217, 45), (218, 72), (219, 51), (220, 141),
    (222, 45), (223, 72), (225, 51), (226, 51), (228, 1677), (229, 218),
    (230, 46), (231, 211), (232, 41), (233, 270), (234, 3528), (235, 336),
    (236, 672), (238, 258), (239, 4143), (240, 348), (241, 618), (243, 3465),
    (244, 330), (245, 330), (246, 165), (247, 228), (249, 3630), (250, 585),
    (251, 597), (252, 12), (253, 15), (255, 3723), (256, 585), (257, 690),
    (258, 12), (259, 3669), (260, 594), (261, 717), (263, 3585), (264, 597),
    (265, 618), (267, 2970), (268, 588), (269, 618), (271, 237), (272, 144),
    (273, 93), (274, 48), (275, 8), (277, 6), (278, 1), (279, 150),
    (281, 25), (282, 102), (283, 17), (285, 3366), (287, 561), (299, 9),
    (301, 17), (302, 55), (303, 9), (313, 6), (316, 6), (334, 6),
    (335, 6), (343, 9), (344, 66), (347, 21), (350, 90), (351, 168),
    (353, 237), (356, 90), (358, 9), (359, 99), (371, 15), (372, 15),
    (373, 141), (374, 213), (375, 72), (376, 135), (383, 15), (384, 9),
    (387, 8), (388, 9), (390, 11), (393, 8), (394, 68), (395, 15),
    (396, 6), (397, 8), (398, 80), (399, 6), (400, 169), (401, 163),
    (404, 77), (405, 169), (407, 74), (408, 154), (410, 71), (411, 2),
    (412, 163), (414, 74), (415, 8), (416, 160), (417, 3), (420, 92),
    (421, 3), (424, 80), (425, 60), (426, 27), (429, 30), (430, 9),
    (433, 3), (434, 9), (437, 90), (439, 51), (440, 141), (441, 3),
    (448, 30), (450, 90), (452, 3), (454, 9), (456, 90), (457, 99),
    (460, 141), (461, 51), (462, 141), (466, 1008), (467, 504), (470, 672),
    (471, 168), (472, 336), (475, 1044), (476, 663), (477, 282), (478, 612),
    (479, 696), (480, 315), (481, 348), (483, 330), (484, 165), (488, 165),
    (493, 2268), (494, 1683), (495, 1098), (496, 525), (497, 1695), (498, 1110),
    (499, 1122), (500, 561), (501, 2268), (502, 1590), (503, 912), (504, 246),
    (505, 1695), (506, 1017), (507, 1122), (508, 561), (509, 2358), (510, 1641),
    (511, 924), (512, 207), (513, 1764), (514, 1047), (515, 1170), (516, 576),
    (517, 2370), (518, 1752), (519, 1134), (520, 516), (521, 1773), (522, 1155),
    (523, 1176), (524, 579), (525, 1764), (526, 1146), (527, 528), (529, 1176),
    (530, 558), (531, 588), (536, 120), (537, 275), (538, 182), (539, 185),
    (540, 283), (541, 330), (542, 309), (543, 582), (545, 90)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node14_checked : check (⟨[(280, -1)], -1⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(225, -1)], -16⟩ :: ⟨[(230, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(300, 1)], 0⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(225, -1)], -14⟩ :: rows) node14 = true :=
  by decide +kernel

private def node12 : Refutation 314 :=
  .split 280 0 node13 node14

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node12_checked : check (⟨[(245, 1)], 0⟩ :: ⟨[(225, -1)], -16⟩ :: ⟨[(230, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(300, 1)], 0⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(225, -1)], -14⟩ :: rows) node12 = true :=
  Bool.and_eq_true_iff.mpr ⟨node13_checked, node14_checked⟩

private def node15 : Refutation 314 :=
  (.combination [
    (0, 405998), (2, 9300), (3, 4650), (5, 54270), (6, 36600), (9, 28935),
    (10, 13352), (11, 201), (12, 201), (15, 430), (18, 1148), (19, 2206),
    (20, 2407), (21, 547), (22, 1058), (23, 2206), (24, 2407), (25, 1058),
    (27, 547), (29, 1028), (30, 1229), (31, 511), (33, 511), (35, 517),
    (36, 718), (38, 2187), (39, 2005), (40, 2206), (42, 547), (43, 3245),
    (44, 1240), (46, 2206), (50, 827), (51, 1028), (53, 2698), (55, 1871),
    (58, 1670), (62, 201), (66, 2187), (68, 310), (69, 511), (71, 511),
    (72, 511), (73, 2698), (74, 832), (75, 631), (78, 832), (80, 631),
    (81, 2589), (84, 2388), (86, 2589), (89, 2388), (90, 201), (93, 1757),
    (94, 430), (96, 201), (99, 1757), (100, 430), (101, 321), (102, 31431),
    (103, 8250), (109, 5787), (111, 1860), (114, 201), (119, 5787), (121, 1860),
    (122, 5586), (127, 5988), (128, 9708), (134, 201), (135, 5787), (136, 201),
    (138, 201), (141, 201), (143, 5586), (146, 1860), (149, 5988), (150, 2268),
    (152, 5586), (153, 7446), (156, 7848), (163, 1659), (164, 1659), (166, 7446),
    (167, 3519), (168, 1659), (169, 1659), (171, 15294), (172, 3720), (174, 5787),
    (177, 5787), (180, 3720), (186, 5787), (187, 5787), (188, 9507), (195, 11574),
    (201, 5787), (204, 7647), (206, 7647), (211, 7647), (213, 7647), (216, 1860),
    (217, 1860), (218, 15294), (219, 3720), (221, 1860), (222, 1860), (224, 15294),
    (225, 3720), (227, 126489), (228, 20229), (229, 344), (230, 18829), (231, 1744),
    (232, 9321), (233, 287532), (234, 27384), (235, 32034), (236, 11367), (237, 19970),
    (238, 326544), (239, 52875), (240, 54975), (242, 104202), (243, 9924), (244, 9924),
    (245, 4962), (246, 13227), (248, 345426), (249, 31725), (250, 52512), (251, 2463),
    (252, 3411), (254, 296316), (255, 31431), (256, 31431), (257, 11970), (258, 44946),
    (259, 7491), (260, 7491), (262, 322779), (263, 36702), (264, 54372), (265, 603),
    (266, 280185), (267, 36600), (268, 54270), (270, 5565), (271, 1809), (273, 8400),
    (274, 1400), (281, 17700), (282, 2950), (295, 59064), (297, 9844), (305, 8265),
    (309, 11970), (310, 51), (320, 552), (324, 6740), (325, 9985), (343, 3383),
    (346, 3756), (350, 2325), (351, 402), (354, 12458), (360, 8830), (362, 8835),
    (370, 478), (371, 478), (372, 6536), (373, 6737), (374, 30), (375, 2414),
    (376, 1395), (379, 1860), (381, 1809), (382, 511), (383, 2320), (386, 402),
    (387, 3245), (389, 3647), (391, 1809), (392, 402), (393, 321), (394, 2698),
    (395, 4507), (396, 2589), (397, 3019), (398, 511), (399, 3756), (400, 3245),
    (402, 1262), (403, 832), (404, 3209), (405, 1773), (406, 832), (407, 2698),
    (409, 3019), (410, 2589), (411, 5943), (413, 3019), (414, 3100), (415, 5943),
    (419, 2377), (427, 201), (430, 201), (431, 201), (434, 402), (438, 7446),
    (439, 3318), (440, 5586), (444, 402), (445, 402), (446, 5787), (447, 5988),
    (451, 201), (454, 201), (459, 3720), (460, 7848), (461, 3720), (462, 5787),
    (465, 36684), (466, 18342), (469, 20667), (470, 2325), (471, 4650), (474, 218694),
    (475, 163719), (476, 108744), (477, 53769), (478, 165819), (479, 110844), (480, 112944),
    (481, 60069), (482, 9924), (483, 4962), (487, 4962), (492, 112122), (493, 74531),
    (494, 36940), (495, 39186), (496, 82860), (497, 45269), (498, 53598), (499, 26799),
    (500, 53904), (501, 34443), (502, 14982), (503, 7491), (504, 34443), (505, 14982),
    (506, 14982), (507, 7491), (508, 29964), (509, 22473), (510, 14982), (511, 7491),
    (512, 22473), (513, 14982), (514, 14982), (515, 7491), (516, 143190), (517, 98251),
    (518, 53312), (519, 35466), (520, 107091), (521, 62152), (522, 70992), (523, 35496),
    (524, 109800), (525, 64365), (526, 18930), (528, 73200), (529, 27765), (530, 36600),
    (535, 21321), (536, 9630), (537, 6195), (538, 16100), (539, 24810), (540, 5982),
    (541, 30883), (542, 25059)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node15_checked : check (⟨[(245, -1)], -1⟩ :: ⟨[(225, -1)], -16⟩ :: ⟨[(230, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(300, 1)], 0⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(225, -1)], -14⟩ :: rows) node15 = true :=
  by decide +kernel

private def node11 : Refutation 314 :=
  .split 245 0 node12 node15

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node11_checked : check (⟨[(225, -1)], -16⟩ :: ⟨[(230, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(300, 1)], 0⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(225, -1)], -14⟩ :: rows) node11 = true :=
  Bool.and_eq_true_iff.mpr ⟨node12_checked, node15_checked⟩

private def node9 : Refutation 314 :=
  .split 225 15 node10 node11

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node9_checked : check (⟨[(230, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(300, 1)], 0⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(225, -1)], -14⟩ :: rows) node9 = true :=
  Bool.and_eq_true_iff.mpr ⟨node10_checked, node11_checked⟩

private def node16 : Refutation 314 :=
  (.combination [
    (0, 12), (7, 2), (8, 1), (100, 2), (101, 1), (225, 9),
    (227, 1), (228, 1), (230, 1), (231, 21), (232, 2), (233, 2),
    (234, 1), (236, 21), (237, 2), (238, 2), (239, 1), (245, 1),
    (246, 21), (247, 2), (248, 2), (249, 1), (252, 21), (253, 2),
    (254, 2), (255, 1), (260, 21), (261, 2), (262, 2), (263, 1),
    (264, 21), (265, 2), (266, 2), (267, 1), (273, 6), (275, 1),
    (277, 6), (278, 1), (306, 1), (307, 1), (463, 2), (464, 1),
    (467, 1), (472, 2), (473, 1), (476, 1), (490, 2), (491, 1),
    (494, 1), (498, 2), (499, 1), (502, 1), (514, 2), (515, 1),
    (518, 1), (522, 2), (523, 1), (526, 1), (537, 1), (538, 1)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node16_checked : check (⟨[(230, -1)], -1⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(300, 1)], 0⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(225, -1)], -14⟩ :: rows) node16 = true :=
  by decide +kernel

private def node8 : Refutation 314 :=
  .split 230 0 node9 node16

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node8_checked : check (⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(300, 1)], 0⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(225, -1)], -14⟩ :: rows) node8 = true :=
  Bool.and_eq_true_iff.mpr ⟨node9_checked, node16_checked⟩

private def node17 : Refutation 314 :=
  (.combination [
    (0, 29969080), (2, 3074124), (3, 2993640), (4, 29184), (6, 3765420), (7, 1755372),
    (14, 254980), (15, 305900), (16, 335008), (17, 335008), (19, 54744), (20, 335008),
    (21, 335008), (23, 80541), (26, 335008), (27, 335008), (30, 89376), (32, 184300),
    (33, 335008), (36, 80028), (37, 80028), (38, 80541), (40, 89376), (41, 9348),
    (44, 513), (45, 61332), (47, 80028), (48, 80028), (50, 150708), (52, 70680),
    (55, 70680), (59, 60268), (62, 25636), (65, 29108), (66, 29108), (68, 54744),
    (69, 150708), (70, 89376), (71, 60268), (72, 60268), (73, 61332), (75, 60268),
    (77, 121600), (78, 315248), (81, 315248), (83, 315248), (86, 315248), (90, 315248),
    (96, 315248), (99, 4149372), (100, 1113096), (108, 214092), (144, 214092), (145, 214092),
    (148, 428184), (149, 428184), (151, 214092), (152, 214092), (156, 428184), (157, 428184),
    (160, 214092), (161, 214092), (164, 428184), (165, 214092), (166, 214092), (169, 428184),
    (177, 428184), (185, 428184), (201, 214092), (203, 214092), (208, 214092), (210, 214092),
    (213, 214092), (214, 214092), (215, 428184), (216, 428184), (218, 214092), (219, 214092),
    (221, 428184), (222, 428184), (224, 16001496), (225, 2760396), (227, 2760396), (229, 2760396),
    (230, 39123356), (231, 4504976), (232, 4149372), (233, 1541280), (234, 519232), (235, 39693204),
    (236, 3793464), (237, 3935280), (238, 1755372), (239, 5858460), (240, 572888), (241, 554648),
    (242, 271852), (243, 1755372), (245, 38668644), (246, 3946224), (247, 4577556), (248, 1113096),
    (249, 90972), (251, 38909568), (252, 4007556), (253, 4149372), (254, 1541280), (255, 19735794),
    (256, 2344296), (257, 2363448), (258, 648318), (259, 36438504), (260, 4711164), (261, 4791648),
    (262, 899004), (263, 15410862), (264, 2993640), (265, 3074124), (267, 279148), (268, 3648),
    (278, 321936), (279, 53656), (281, 260604), (283, 43434), (291, 10509090), (294, 1751515),
    (305, 1476224), (306, 892962), (307, 858762), (317, 40242), (319, 458850), (320, 609558),
    (322, 8835), (324, 7296), (327, 34632), (330, 61332), (339, 209), (342, 28120),
    (343, 247380), (349, 141664), (351, 605592), (353, 94544), (359, 40242), (369, 1219116),
    (370, 1219116), (371, 1219116), (372, 240084), (373, 729600), (379, 150708), (380, 150708),
    (383, 509960), (384, 89376), (386, 599336), (389, 509960), (390, 225872), (391, 150708),
    (392, 70167), (393, 660668), (394, 376580), (395, 89376), (396, 701176), (397, 611800),
    (399, 34632), (400, 315248), (401, 701176), (402, 89376), (403, 315248), (404, 701176),
    (406, 315248), (407, 544592), (408, 701176), (410, 315248), (411, 599336), (412, 620635),
    (415, 194712), (416, 385928), (419, 133380), (420, 235220), (456, 428184), (457, 428184),
    (458, 428184), (460, 428184), (462, 7349808), (463, 4741716), (464, 2133624), (465, 1066812),
    (466, 4386112), (467, 1778020), (468, 1422416), (471, 4358904), (472, 2320660), (473, 282416),
    (474, 424536), (475, 2320812), (476, 282568), (477, 282720), (479, 587480), (480, 304684),
    (481, 21888), (482, 10944), (484, 293740), (485, 10944), (489, 7998096), (490, 5139228),
    (491, 2280360), (492, 2351364), (493, 5164968), (494, 2306100), (495, 2331840), (496, 611808),
    (497, 6782544), (498, 4268996), (499, 1755448), (500, 1066812), (501, 4316268), (502, 1802720),
    (503, 1849992), (504, 924996), (505, 5303280), (506, 3588150), (507, 1873020), (508, 806208),
    (509, 3607302), (510, 1892172), (511, 1911324), (512, 863664), (513, 13450632), (514, 9557988),
    (515, 5665344), (516, 2671704), (517, 9638472), (518, 5745828), (519, 5826312), (520, 2913156),
    (521, 8980920), (522, 5947038), (523, 2913156), (525, 5987280), (526, 2953398), (527, 2993640),
    (529, 84094), (532, 2222088), (533, 849072), (534, 573572), (535, 1388976), (536, 1388976),
    (537, 1388976), (538, 463600), (539, 983136)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node17_checked : check (⟨[(235, -1)], -1⟩ :: ⟨[(224, 1)], 28⟩ :: ⟨[(300, 1)], 0⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(225, -1)], -14⟩ :: rows) node17 = true :=
  by decide +kernel

private def node7 : Refutation 314 :=
  .split 235 0 node8 node17

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node7_checked : check (⟨[(224, 1)], 28⟩ :: ⟨[(300, 1)], 0⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(225, -1)], -14⟩ :: rows) node7 = true :=
  Bool.and_eq_true_iff.mpr ⟨node8_checked, node17_checked⟩

private def node18 : Refutation 314 :=
  (.combination [
    (0, 514086), (1, 625449), (2, 498525), (3, 201528), (5, 978052), (6, 417499),
    (7, 38781), (9, 24681), (13, 3525), (14, 24681), (15, 102239), (16, 141020),
    (18, 77558), (19, 91664), (20, 130445), (21, 52887), (22, 52887), (25, 63458),
    (26, 102239), (29, 84616), (32, 38777), (34, 4), (35, 59933), (36, 98714),
    (39, 84616), (40, 3529), (42, 35252), (46, 21152), (47, 59933), (51, 42310),
    (54, 3529), (58, 45839), (64, 28202), (65, 66983), (67, 3521), (68, 52883),
    (69, 52887), (71, 45839), (73, 4), (74, 21158), (76, 24681), (77, 3529),
    (80, 49364), (82, 24683), (85, 28210), (86, 42310), (88, 3529), (89, 7054),
    (90, 4), (92, 38781), (98, 888667), (99, 306890), (105, 130128), (107, 96786),
    (115, 130128), (117, 96786), (123, 193572), (124, 193572), (127, 63444), (131, 66684),
    (134, 63444), (137, 63444), (139, 66684), (142, 96786), (149, 96786), (152, 96786),
    (159, 33342), (160, 33342), (162, 163470), (163, 130128), (164, 33342), (165, 33342),
    (167, 260256), (168, 193572), (174, 193572), (176, 143198), (177, 50374), (183, 193572),
    (184, 193572), (186, 63444), (188, 63444), (191, 66684), (194, 63444), (196, 63444),
    (197, 66684), (200, 96786), (202, 96786), (207, 96786), (209, 96786), (212, 33342),
    (213, 33342), (214, 260256), (215, 193572), (217, 33342), (218, 33342), (220, 260256),
    (221, 193572), (223, 3813585), (224, 618448), (226, 629023), (228, 724216), (229, 9366105),
    (230, 978064), (231, 1078999), (232, 310130), (233, 713641), (234, 9755628), (235, 988639),
    (236, 1179025), (237, 276788), (238, 8520045), (239, 914596), (240, 788641), (241, 356534),
    (242, 406916), (244, 10937584), (245, 1115569), (246, 1225437), (247, 373574), (248, 470374),
    (250, 9418077), (251, 1231912), (252, 1078999), (253, 310130), (254, 6245049), (255, 872290),
    (256, 782851), (257, 162056), (258, 10082070), (259, 1242487), (260, 1179025), (261, 327162),
    (262, 8939793), (263, 1179025), (264, 1179025), (265, 276788), (266, 406916), (267, 258842),
    (283, 230844), (285, 38474), (286, 357792), (289, 59632), (305, 148074), (307, 52887),
    (308, 74037), (309, 63462), (313, 84612), (317, 126924), (318, 4), (323, 50382),
    (326, 7058), (327, 84620), (329, 42304), (330, 84616), (333, 42308), (338, 172430),
    (339, 209295), (340, 26861), (341, 54468), (342, 240764), (343, 108968), (344, 86209),
    (346, 67292), (348, 126924), (350, 110888), (360, 10583), (368, 244874), (369, 255449),
    (370, 157070), (371, 146495), (372, 244874), (374, 63444), (375, 96786), (377, 14100),
    (378, 126920), (379, 130445), (383, 126924), (385, 137499), (387, 77562), (388, 84612),
    (390, 126924), (391, 77562), (392, 84612), (393, 66991), (394, 137503), (395, 211540),
    (400, 126920), (401, 88141), (402, 24683), (403, 84616), (406, 7054), (407, 126924),
    (409, 24683), (410, 95191), (411, 84616), (412, 66991), (415, 126924), (416, 59933),
    (417, 10571), (418, 17625), (419, 59933), (427, 63444), (434, 96786), (450, 63444),
    (456, 96786), (461, 2051464), (462, 1349887), (463, 648310), (464, 458739), (465, 1383530),
    (466, 681953), (467, 715596), (468, 357792), (470, 2293828), (471, 1518515), (472, 743202),
    (473, 625449), (474, 1581977), (475, 806664), (476, 870126), (477, 435063), (478, 1015360),
    (479, 583253), (480, 151146), (481, 75573), (483, 507680), (484, 75573), (488, 1994976),
    (489, 1254001), (490, 513026), (491, 478289), (492, 1252981), (493, 512006), (494, 510986),
    (495, 142565), (496, 2455216), (497, 1686347), (498, 917478), (499, 458739), (500, 1533434),
    (501, 764565), (502, 611652), (504, 2159068), (505, 1538273), (506, 917478), (507, 458739),
    (508, 1448834), (509, 828039), (510, 738600), (511, 190422), (512, 2753128), (513, 1901265),
    (514, 1049402), (515, 524701), (516, 1837803), (517, 985940), (518, 922478), (519, 334315),
    (520, 2429923), (521, 1527686), (522, 625449), (524, 1527686), (525, 625449), (526, 625449),
    (531, 698066), (532, 705124), (533, 539405), (534, 270219), (535, 646788), (536, 354783),
    (537, 465384), (538, 509289)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node18_checked : check (⟨[(224, -1)], -29⟩ :: ⟨[(300, 1)], 0⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(225, -1)], -14⟩ :: rows) node18 = true :=
  by decide +kernel

private def node6 : Refutation 314 :=
  .split 224 28 node7 node18

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node6_checked : check (⟨[(300, 1)], 0⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(225, -1)], -14⟩ :: rows) node6 = true :=
  Bool.and_eq_true_iff.mpr ⟨node7_checked, node18_checked⟩

private def node26 : Refutation 314 :=
  (.combination [
    (0, 12972), (1, 10392), (2, 3216), (5, 25980), (7, 116817), (8, 9804),
    (9, 32220), (11, 10128), (12, 162), (20, 1296), (21, 1296), (22, 1296),
    (25, 1296), (26, 1296), (31, 1296), (32, 1296), (34, 3116), (37, 1296),
    (38, 1296), (41, 1296), (42, 1296), (44, 3116), (47, 1296), (48, 1296),
    (52, 1296), (54, 1820), (58, 1296), (59, 1296), (61, 3116), (97, 524),
    (104, 9246), (105, 162), (113, 1350), (122, 162), (124, 1350), (129, 564),
    (130, 1350), (131, 675), (136, 564), (139, 1350), (140, 564), (143, 564),
    (147, 390), (150, 1188), (153, 1350), (156, 1350), (159, 162), (161, 2700),
    (165, 1350), (166, 1350), (168, 162), (169, 2700), (170, 1350), (171, 1350),
    (173, 1350), (174, 3264), (176, 1350), (179, 1350), (184, 675), (187, 675),
    (188, 675), (189, 279), (192, 1350), (194, 1350), (200, 1350), (202, 954),
    (207, 1188), (211, 3888), (214, 1350), (217, 2025), (218, 1350), (219, 1350),
    (220, 1350), (221, 4050), (223, 1350), (224, 1350), (227, 3654), (229, 29574),
    (230, 3810), (231, 240), (232, 2936), (233, 803), (234, 4050), (235, 72447),
    (236, 5618), (237, 10706), (238, 1423), (239, 4050), (240, 67623), (241, 6240),
    (242, 9246), (243, 1512), (244, 41568), (245, 15588), (246, 5196), (248, 3901),
    (250, 65394), (251, 10128), (252, 13296), (254, 162), (256, 65094), (257, 10128),
    (258, 13296), (259, 162), (260, 65394), (261, 10128), (262, 13296), (263, 162),
    (264, 64890), (265, 10128), (266, 9246), (267, 162), (268, 52422), (269, 10128),
    (270, 10128), (271, 162), (272, 4212), (273, 3228), (274, 984), (275, 11700),
    (276, 1950), (277, 6456), (279, 1076), (287, 59796), (288, 9966), (292, 300),
    (295, 50), (302, 934), (304, 311), (316, 1256), (318, 2022), (320, 168),
    (328, 3116), (337, 1182), (344, 673), (352, 2316), (353, 1350), (354, 1865),
    (356, 162), (360, 396), (361, 1188), (363, 675), (365, 2025), (371, 162),
    (372, 4050), (373, 4050), (374, 2538), (375, 1188), (376, 1188), (381, 1188),
    (401, 2592), (402, 2592), (406, 2592), (409, 2592), (413, 2592), (417, 2592),
    (425, 2592), (433, 564), (434, 564), (435, 564), (438, 1350), (448, 675),
    (449, 1350), (452, 675), (453, 675), (454, 396), (455, 1350), (456, 1350),
    (457, 675), (458, 1350), (459, 786), (460, 162), (461, 162), (463, 1350),
    (467, 13934), (468, 6967), (470, 1404), (471, 9739), (472, 2772), (473, 5544),
    (474, 2772), (476, 12672), (477, 6803), (478, 934), (479, 2172), (480, 7944),
    (481, 2075), (482, 3216), (484, 20784), (485, 15588), (486, 10392), (487, 5196),
    (489, 5196), (494, 40512), (495, 27378), (496, 14244), (497, 1596), (498, 30384),
    (499, 17250), (500, 20256), (501, 10128), (502, 39240), (503, 26106), (504, 12972),
    (506, 29274), (507, 16140), (508, 19308), (509, 9504), (510, 39540), (511, 26406),
    (512, 13272), (513, 300), (514, 29574), (515, 16440), (516, 19608), (517, 9804),
    (518, 32448), (519, 23364), (520, 14280), (521, 5358), (522, 23664), (523, 14580),
    (524, 14880), (525, 9804), (526, 29736), (527, 19770), (528, 9804), (530, 19770),
    (531, 9804), (532, 9804), (537, 4833), (538, 6440), (539, 4932), (540, 6468),
    (541, 6671), (542, 7110), (543, 5196), (544, 12063), (545, 1143)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node26_checked : check (⟨[(270, 1)], 0⟩ :: ⟨[(253, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: ⟨[(300, -1)], -1⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(225, -1)], -14⟩ :: rows) node26 = true :=
  by decide +kernel

private def node27 : Refutation 314 :=
  (.combination [
    (0, 6), (7, 6), (11, 2), (12, 1), (104, 2), (105, 1),
    (229, 9), (231, 1), (234, 1), (240, 21), (241, 2), (242, 2),
    (243, 1), (250, 21), (251, 2), (252, 2), (253, 1), (254, 1),
    (256, 21), (257, 2), (258, 2), (259, 1), (260, 21), (261, 2),
    (262, 2), (263, 1), (264, 21), (265, 2), (266, 2), (267, 1),
    (268, 21), (269, 2), (270, 2), (271, 1), (274, 1), (280, 6),
    (282, 1), (287, 6), (288, 1), (304, 1), (310, 1), (476, 2),
    (477, 1), (480, 1), (494, 2), (495, 1), (498, 1), (502, 2),
    (503, 1), (506, 1), (510, 2), (511, 1), (514, 1), (518, 2),
    (519, 1), (522, 1), (526, 2), (527, 1), (530, 1), (542, 1),
    (544, 1)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node27_checked : check (⟨[(270, -1)], -1⟩ :: ⟨[(253, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: ⟨[(300, -1)], -1⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(225, -1)], -14⟩ :: rows) node27 = true :=
  by decide +kernel

private def node25 : Refutation 314 :=
  .split 270 0 node26 node27

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node25_checked : check (⟨[(253, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: ⟨[(300, -1)], -1⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(225, -1)], -14⟩ :: rows) node25 = true :=
  Bool.and_eq_true_iff.mpr ⟨node26_checked, node27_checked⟩

private def node28 : Refutation 314 :=
  (.combination [
    (0, 78), (3, 1), (6, 36), (10, 12), (11, 6), (19, 1),
    (20, 1), (21, 1), (24, 1), (25, 1), (26, 1), (27, 1),
    (30, 1), (31, 1), (32, 1), (33, 1), (40, 1), (41, 1),
    (42, 1), (43, 1), (103, 12), (104, 6), (137, 6), (151, 6),
    (166, 6), (171, 6), (221, 6), (228, 54), (229, 9), (231, 9),
    (233, 9), (234, 126), (235, 12), (236, 12), (237, 6), (238, 9),
    (239, 126), (240, 12), (241, 12), (242, 6), (243, 144), (244, 12),
    (245, 30), (247, 6), (249, 126), (250, 12), (251, 12), (252, 6),
    (253, 6), (255, 126), (256, 12), (257, 12), (258, 6), (259, 126),
    (260, 12), (261, 12), (262, 6), (263, 126), (264, 12), (265, 12),
    (266, 6), (267, 126), (268, 12), (269, 12), (270, 6), (271, 6),
    (273, 6), (286, 36), (287, 6), (342, 2), (343, 2), (344, 2),
    (347, 6), (354, 6), (373, 3), (374, 3), (375, 3), (376, 3),
    (383, 1), (384, 1), (386, 1), (388, 1), (390, 1), (391, 1),
    (392, 1), (393, 1), (394, 1), (398, 1), (400, 2), (401, 2),
    (405, 2), (408, 1), (412, 2), (416, 1), (420, 1), (424, 1),
    (466, 12), (467, 6), (470, 6), (475, 12), (476, 6), (479, 6),
    (483, 102), (484, 72), (485, 42), (486, 12), (488, 90), (489, 60),
    (491, 66), (492, 54), (493, 12), (494, 6), (497, 6), (501, 12),
    (502, 6), (505, 6), (509, 12), (510, 6), (513, 6), (517, 12),
    (518, 6), (521, 6), (525, 12), (526, 6), (529, 6), (536, 6),
    (537, 6), (539, 3), (540, 3), (541, 9), (542, 9), (543, 6)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node28_checked : check (⟨[(253, -1)], -1⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: ⟨[(300, -1)], -1⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(225, -1)], -14⟩ :: rows) node28 = true :=
  by decide +kernel

private def node24 : Refutation 314 :=
  .split 253 0 node25 node28

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node24_checked : check (⟨[(245, 1)], 0⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: ⟨[(300, -1)], -1⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(225, -1)], -14⟩ :: rows) node24 = true :=
  Bool.and_eq_true_iff.mpr ⟨node25_checked, node28_checked⟩

private def node29 : Refutation 314 :=
  (.combination [
    (0, 2582269), (3, 34884), (5, 1927254), (6, 81483), (7, 69768), (9, 428754),
    (10, 245496), (18, 17442), (19, 30543), (20, 30543), (21, 29070), (22, 29070),
    (23, 30543), (24, 30543), (25, 29070), (27, 29070), (29, 1473), (30, 1473),
    (32, 1473), (35, 1473), (36, 1473), (38, 1473), (39, 30543), (40, 30543),
    (42, 30543), (43, 29070), (45, 1473), (46, 30543), (48, 1473), (62, 15969),
    (65, 15969), (67, 15969), (70, 15969), (74, 15969), (75, 15969), (78, 15969),
    (80, 15969), (81, 15969), (84, 15969), (86, 15969), (89, 15969), (93, 15969),
    (94, 15969), (99, 15969), (100, 15969), (102, 463872), (103, 195882), (109, 21783),
    (111, 4263), (119, 21783), (121, 4263), (127, 29841), (128, 8526), (134, 8058),
    (135, 21783), (137, 8058), (138, 8058), (141, 8058), (143, 13725), (146, 4263),
    (153, 4263), (156, 4263), (163, 17520), (164, 17520), (166, 39303), (167, 21783),
    (168, 17520), (169, 17520), (171, 43566), (172, 29841), (178, 29841), (180, 8526),
    (187, 29841), (188, 8526), (190, 8058), (192, 8058), (195, 13725), (198, 8058),
    (200, 8058), (201, 13725), (204, 4263), (206, 4263), (211, 4263), (213, 4263),
    (216, 17520), (217, 17520), (218, 43566), (219, 29841), (221, 17520), (222, 17520),
    (224, 43566), (225, 29841), (227, 2005308), (228, 337125), (230, 337125), (232, 196692),
    (233, 4805928), (234, 424335), (235, 488046), (236, 201549), (237, 337125), (238, 4907678),
    (239, 484442), (240, 476661), (241, 226659), (242, 2529576), (243, 264168), (244, 246726),
    (245, 114642), (246, 248442), (248, 4925475), (249, 476661), (250, 502239), (251, 209607),
    (252, 226659), (254, 4649652), (255, 476661), (256, 488046), (257, 197589), (258, 4655592),
    (259, 476661), (260, 493986), (261, 197589), (262, 4899897), (263, 476661), (264, 476661),
    (265, 226659), (266, 4556784), (267, 476661), (268, 476661), (269, 197589), (270, 166149),
    (271, 85572), (272, 162870), (278, 45540), (280, 7590), (285, 1500012), (286, 250002),
    (295, 767448), (297, 127908), (300, 51507), (305, 82293), (315, 3960), (324, 26163),
    (325, 55233), (343, 34962), (346, 29070), (350, 42474), (354, 17052), (357, 1980),
    (358, 1980), (361, 14535), (363, 14535), (370, 2946), (371, 2946), (372, 119460),
    (373, 127518), (374, 39537), (375, 97677), (376, 17052), (379, 4263), (381, 29070),
    (383, 29070), (387, 29070), (389, 29070), (391, 30543), (392, 1473), (393, 17442),
    (395, 30543), (396, 1473), (397, 17442), (399, 63954), (400, 63954), (403, 15969),
    (404, 34884), (406, 15969), (407, 34884), (409, 15969), (411, 63954), (413, 15969),
    (415, 63954), (419, 17442), (423, 17442), (429, 13257), (431, 8058), (433, 21315),
    (438, 4263), (453, 21315), (454, 8058), (456, 21315), (460, 4263), (465, 488046),
    (466, 244023), (468, 84948), (469, 265260), (470, 21237), (471, 42474), (472, 21237),
    (474, 546690), (475, 296688), (476, 46686), (477, 23343), (478, 288907), (479, 38905),
    (480, 31124), (482, 299052), (483, 166968), (484, 34884), (485, 17442), (487, 149526),
    (488, 17442), (492, 649002), (493, 373422), (494, 97842), (495, 83025), (496, 381948),
    (497, 106368), (498, 114894), (499, 57447), (500, 721110), (501, 430653), (502, 140196),
    (503, 47328), (504, 442038), (505, 151581), (506, 162966), (507, 81483), (508, 721110),
    (509, 424713), (510, 128316), (511, 29508), (512, 442038), (513, 145641), (514, 162966),
    (515, 81483), (516, 546690), (517, 296688), (518, 46686), (519, 23343), (520, 296688),
    (521, 46686), (522, 46686), (523, 23343), (524, 639627), (525, 360555), (526, 81483),
    (528, 360555), (529, 81483), (530, 81483), (533, 18382), (535, 180312), (536, 129957),
    (537, 49380), (538, 126747), (539, 165114), (540, 118710), (541, 139536), (542, 275580),
    (543, 43605)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node29_checked : check (⟨[(245, -1)], -1⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: ⟨[(300, -1)], -1⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(225, -1)], -14⟩ :: rows) node29 = true :=
  by decide +kernel

private def node23 : Refutation 314 :=
  .split 245 0 node24 node29

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node23_checked : check (⟨[(234, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: ⟨[(300, -1)], -1⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(225, -1)], -14⟩ :: rows) node23 = true :=
  Bool.and_eq_true_iff.mpr ⟨node24_checked, node29_checked⟩

private def node30 : Refutation 314 :=
  (.combination [
    (0, 3095406), (2, 484020), (4, 12626805), (5, 1134846), (6, 968040), (8, 1069362),
    (9, 113112), (17, 146424), (18, 114012), (19, 114012), (22, 114012), (23, 114012),
    (28, 114012), (29, 114012), (31, 114012), (34, 114012), (35, 114012), (37, 114012),
    (38, 114012), (39, 114012), (41, 114012), (44, 114012), (45, 114012), (47, 114012),
    (61, 32412), (64, 32412), (66, 32412), (69, 32412), (73, 32412), (74, 32412),
    (77, 32412), (79, 32412), (80, 32412), (83, 32412), (85, 32412), (88, 32412),
    (92, 32412), (93, 32412), (98, 32412), (99, 32412), (101, 827352), (102, 283104),
    (108, 40614), (112, 29016), (118, 40614), (121, 123384), (126, 204612), (128, 107508),
    (129, 15876), (133, 163998), (134, 40614), (136, 177138), (137, 163998), (140, 163998),
    (149, 40614), (151, 123384), (153, 9903), (154, 9903), (156, 9903), (157, 50517),
    (158, 9903), (165, 40614), (170, 30711), (171, 163998), (173, 94368), (176, 94368),
    (177, 94368), (181, 94368), (184, 94368), (186, 81228), (189, 134982), (191, 148122),
    (197, 148122), (199, 134982), (202, 44892), (203, 94368), (205, 94368), (210, 94368),
    (211, 38919), (215, 29016), (216, 29016), (217, 163998), (218, 177138), (219, 58032),
    (220, 29016), (221, 29016), (223, 30711), (224, 163998), (225, 58032), (226, 3400998),
    (227, 192578), (228, 262570), (229, 182970), (230, 272178), (231, 246480), (232, 7324056),
    (233, 727326), (234, 1319346), (236, 342129), (237, 8301510), (238, 727326), (239, 848160),
    (240, 343524), (241, 1694070), (242, 484020), (243, 242010), (245, 341136), (247, 7180698),
    (248, 1166598), (249, 1204824), (251, 15876), (253, 6914196), (254, 1134846), (255, 1239966),
    (257, 7247592), (258, 1166598), (259, 1271718), (260, 15876), (261, 6922674), (262, 1140318),
    (263, 1084176), (264, 2736), (265, 6007626), (266, 1166598), (267, 1166598), (268, 15876),
    (269, 48465), (271, 370152), (272, 57648), (273, 9608), (277, 381060), (279, 63510),
    (284, 6904332), (285, 1150722), (300, 48465), (303, 15876), (304, 192792), (306, 13140),
    (307, 99879), (317, 110694), (334, 37428), (341, 31068), (342, 455148), (351, 80556),
    (353, 15876), (354, 13140), (357, 13140), (360, 74061), (362, 207348), (369, 257040),
    (370, 257040), (371, 131430), (372, 162141), (373, 131430), (374, 121527), (390, 114012),
    (391, 114012), (392, 146424), (394, 114012), (395, 114012), (396, 146424), (398, 292848),
    (399, 292848), (402, 32412), (403, 292848), (405, 32412), (406, 292848), (408, 32412),
    (410, 292848), (412, 32412), (414, 292848), (418, 146424), (422, 146424), (425, 9903),
    (430, 163998), (431, 123384), (432, 163998), (434, 9903), (446, 65352), (449, 133287),
    (450, 65352), (452, 163998), (453, 105966), (454, 13140), (455, 177138), (457, 133287),
    (458, 82770), (459, 65352), (460, 82770), (462, 75255), (464, 5277384), (465, 3958038),
    (466, 2638692), (467, 1319346), (468, 4550058), (469, 3230712), (470, 3822732), (472, 2368080),
    (473, 848160), (474, 424080), (476, 161112), (477, 464358), (478, 40278), (479, 80556),
    (480, 40278), (481, 968040), (482, 726030), (483, 484020), (484, 242010), (486, 484020),
    (487, 242010), (491, 4666392), (492, 3477444), (493, 2288496), (494, 1147176), (495, 3499794),
    (496, 2310846), (497, 2333196), (498, 1166598), (499, 4539384), (500, 3299418), (501, 2059452),
    (502, 819486), (503, 3404538), (504, 2164572), (505, 2269692), (506, 1134846), (507, 4571136),
    (508, 3315294), (509, 2059452), (510, 819486), (511, 3420414), (512, 2164572), (513, 2269692),
    (514, 1134846), (515, 4320288), (516, 3238848), (517, 2157408), (518, 1078704), (519, 3220134),
    (520, 2138694), (521, 2119980), (522, 1134846), (523, 3436290), (524, 2285568), (525, 1134846),
    (527, 2285568), (528, 1134846), (529, 1134846), (534, 728226), (535, 442347), (536, 393882),
    (537, 233018), (538, 412146), (539, 504672), (540, 423183), (541, 1175808), (542, 166041)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node30_checked : check (⟨[(234, -1)], -1⟩ :: ⟨[(224, 1)], 25⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: ⟨[(300, -1)], -1⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(225, -1)], -14⟩ :: rows) node30 = true :=
  by decide +kernel

private def node22 : Refutation 314 :=
  .split 234 0 node23 node30

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node22_checked : check (⟨[(224, 1)], 25⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: ⟨[(300, -1)], -1⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(225, -1)], -14⟩ :: rows) node22 = true :=
  Bool.and_eq_true_iff.mpr ⟨node23_checked, node30_checked⟩

private def node31 : Refutation 314 :=
  (.combination [
    (0, 11375), (1, 30132), (3, 185997), (4, 16404), (5, 60264), (7, 26270),
    (8, 6007), (9, 179), (10, 179), (12, 179), (16, 2952), (17, 2952),
    (18, 3131), (21, 2952), (22, 3131), (27, 2952), (28, 3131), (30, 5883),
    (33, 2952), (34, 3131), (36, 5883), (37, 2773), (38, 2952), (40, 5883),
    (43, 2773), (44, 2952), (46, 5883), (47, 3110), (50, 2931), (53, 3110),
    (56, 2931), (60, 179), (65, 179), (72, 179), (76, 179), (79, 358),
    (82, 179), (84, 358), (87, 179), (89, 179), (91, 358), (95, 179),
    (97, 358), (100, 18014), (101, 8926), (107, 12), (109, 2925), (117, 12),
    (119, 2925), (120, 2925), (125, 2919), (126, 2919), (127, 2925), (129, 12),
    (132, 2895), (134, 4039), (135, 2919), (136, 2907), (139, 2907), (143, 24),
    (148, 1138), (149, 2925), (152, 6), (153, 6), (155, 6), (157, 2931),
    (161, 18), (163, 1126), (164, 30), (165, 2943), (166, 18), (167, 18),
    (168, 1144), (169, 24), (170, 5850), (172, 2925), (175, 2925), (176, 18),
    (180, 2925), (183, 2925), (185, 18), (188, 2931), (190, 2931), (193, 6),
    (196, 2931), (198, 2931), (199, 6), (207, 5850), (210, 6), (213, 5850),
    (214, 18), (215, 18), (216, 30), (217, 5874), (218, 1144), (219, 18),
    (220, 18), (222, 24), (223, 5874), (225, 83757), (226, 13386), (227, 2014),
    (228, 13386), (229, 2014), (230, 15400), (231, 224394), (232, 17414), (233, 26759),
    (234, 6055), (235, 14863), (236, 188733), (237, 17951), (238, 17996), (239, 8968),
    (240, 163734), (241, 35600), (242, 21392), (243, 2734), (244, 8980), (246, 214905),
    (247, 26807), (248, 26807), (249, 6007), (250, 6007), (252, 214905), (253, 26807),
    (254, 26807), (255, 6007), (256, 214905), (257, 26807), (258, 26807), (259, 6007),
    (260, 198018), (261, 27344), (262, 18014), (263, 5470), (264, 192789), (265, 27344),
    (266, 23243), (267, 5470), (268, 8980), (270, 8980), (283, 124800), (284, 20800),
    (289, 16404), (291, 2734), (298, 2014), (299, 3088), (333, 3486), (340, 5865),
    (341, 3115), (344, 1144), (348, 6230), (350, 30), (351, 1144), (359, 1743),
    (361, 1749), (368, 2436), (369, 2436), (370, 3549), (371, 3543), (372, 3519),
    (373, 2976), (376, 12), (384, 358), (387, 358), (389, 5883), (390, 6241),
    (391, 6241), (393, 5883), (394, 6241), (395, 6241), (397, 6262), (398, 6262),
    (401, 358), (402, 6262), (404, 358), (405, 6262), (407, 358), (408, 358),
    (409, 6262), (411, 358), (412, 358), (413, 6262), (417, 21), (421, 21),
    (429, 2907), (430, 2895), (433, 6), (445, 2925), (448, 6), (449, 2925),
    (451, 24), (452, 2931), (454, 24), (455, 24), (456, 6), (457, 6),
    (459, 6), (461, 6), (463, 33326), (464, 18852), (465, 4378), (466, 14649),
    (467, 21967), (468, 7493), (469, 10608), (470, 5304), (472, 17996), (473, 8998),
    (475, 60), (476, 9013), (477, 15), (478, 30), (479, 15), (480, 65732),
    (481, 47074), (482, 28416), (483, 12492), (485, 32866), (486, 14208), (490, 71186),
    (491, 50386), (492, 29586), (493, 14793), (494, 50386), (495, 29586), (496, 29586),
    (497, 14793), (498, 71186), (499, 50386), (500, 29586), (501, 14793), (502, 50386),
    (503, 29586), (504, 29586), (505, 14793), (506, 71186), (507, 50386), (508, 29586),
    (509, 14793), (510, 50386), (511, 29586), (512, 29586), (513, 14793), (514, 39236),
    (515, 26692), (516, 14148), (517, 7074), (518, 20848), (519, 8304), (520, 2460),
    (522, 60152), (523, 42379), (524, 24606), (525, 12303), (526, 38278), (527, 20505),
    (528, 16404), (533, 26620), (534, 17648), (535, 8668), (536, 3525), (537, 9363),
    (538, 12503), (539, 4289), (540, 20800)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node31_checked : check (⟨[(224, -1)], -26⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: ⟨[(300, -1)], -1⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(225, -1)], -14⟩ :: rows) node31 = true :=
  by decide +kernel

private def node21 : Refutation 314 :=
  .split 224 25 node22 node31

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node21_checked : check (⟨[(254, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: ⟨[(300, -1)], -1⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(225, -1)], -14⟩ :: rows) node21 = true :=
  Bool.and_eq_true_iff.mpr ⟨node22_checked, node31_checked⟩

private def node32 : Refutation 314 :=
  (.combination [
    (0, 27183344), (1, 907196), (2, 20680157), (3, 443470), (6, 5495246), (7, 2772206),
    (8, 30012), (10, 60024), (15, 348798), (16, 468846), (17, 498858), (19, 180072),
    (20, 378810), (21, 408822), (22, 417972), (23, 417972), (26, 438834), (27, 468846),
    (28, 417972), (30, 134688), (31, 69174), (34, 39162), (36, 438834), (37, 468846),
    (38, 417972), (40, 134688), (41, 69174), (44, 39162), (47, 408822), (48, 438834),
    (50, 417972), (51, 55022), (52, 99186), (55, 69174), (59, 44652), (62, 60024),
    (66, 30012), (70, 134688), (71, 60024), (72, 44652), (76, 15372), (78, 74664),
    (81, 44652), (84, 15372), (86, 134688), (87, 25010), (88, 5002), (90, 19642),
    (91, 19642), (94, 30012), (96, 134688), (99, 5699846), (100, 2780258), (103, 856),
    (104, 1830), (106, 6464), (109, 856), (110, 7320), (112, 1712), (113, 856),
    (114, 3542), (116, 8176), (118, 856), (119, 16352), (123, 974), (124, 4634),
    (125, 974), (127, 7320), (132, 5608), (133, 7320), (134, 10980), (136, 2686),
    (137, 1830), (139, 4516), (140, 9150), (142, 10980), (146, 3660), (147, 14640),
    (149, 14640), (150, 974), (153, 1830), (154, 856), (159, 7320), (162, 8176),
    (165, 68322), (166, 67466), (167, 78328), (168, 76616), (169, 65636), (170, 16352),
    (171, 6464), (174, 7320), (175, 3660), (180, 856), (183, 10006), (184, 8294),
    (186, 8176), (187, 2804), (189, 3660), (192, 10980), (194, 4516), (195, 5490),
    (197, 974), (198, 974), (201, 6464), (203, 7320), (207, 856), (208, 9150),
    (209, 6346), (213, 856), (215, 14640), (216, 3660), (217, 16352), (218, 60146),
    (219, 59290), (220, 61976), (221, 60264), (222, 60264), (224, 25450790), (225, 4088708),
    (227, 3818600), (228, 180072), (229, 4178744), (230, 59879064), (231, 5702768), (232, 5702768),
    (233, 2851384), (234, 4178744), (235, 59879064), (236, 5702768), (237, 5702768), (238, 2851384),
    (239, 58531500), (240, 4268780), (241, 5721806), (243, 2982656), (245, 59307738), (246, 5769746),
    (247, 5722898), (248, 2769278), (249, 2862242), (251, 59216970), (252, 5719238), (253, 5708258),
    (254, 2772938), (255, 59066908), (256, 5707378), (257, 5716316), (258, 2772206), (259, 59271870),
    (260, 5719238), (261, 5719238), (262, 2772938), (263, 57477860), (264, 5989346), (265, 5989346),
    (266, 2502830), (267, 2842234), (268, 429552), (269, 2544928), (282, 15470124), (283, 2578354),
    (309, 180072), (316, 54650), (324, 2850410), (326, 46848), (327, 1464), (328, 14640),
    (330, 45384), (334, 180072), (338, 1233664), (339, 639280), (340, 639280), (343, 2855044),
    (355, 5372), (358, 162013), (360, 178365), (363, 122096), (368, 112238), (369, 1299300),
    (370, 1197546), (371, 1381278), (372, 1395918), (373, 73690), (374, 856), (375, 856),
    (376, 856), (378, 60024), (379, 598044), (380, 477996), (382, 417972), (383, 60024),
    (384, 598044), (386, 477996), (387, 283284), (388, 60024), (389, 60024), (391, 598044),
    (392, 60024), (393, 60024), (394, 477996), (395, 134688), (396, 892308), (397, 757620),
    (398, 120048), (400, 65026), (401, 877668), (402, 14640), (403, 14640), (404, 294264),
    (406, 79666), (407, 14640), (408, 892308), (410, 14640), (411, 14640), (412, 294264),
    (413, 115046), (416, 812642), (417, 65026), (420, 279624), (430, 65636), (434, 1712),
    (436, 61976), (437, 1830), (438, 72956), (439, 856), (440, 8176), (443, 4634),
    (447, 6346), (450, 3660), (453, 65636), (455, 10980), (458, 61976), (459, 10006),
    (461, 56604), (462, 5702768), (463, 2851384), (466, 2851384), (471, 5702768), (472, 2851384),
    (475, 2851384), (479, 22887224), (480, 17165418), (481, 11443612), (482, 5721806), (484, 21468854),
    (485, 15747048), (486, 20050484), (488, 22914564), (489, 6275924), (490, 3322304), (491, 368684),
    (492, 184342), (493, 3275456), (494, 321836), (495, 274988), (496, 43798), (497, 6195404),
    (498, 3260084), (499, 324764), (500, 162382), (501, 3249104), (502, 313784), (503, 302804),
    (504, 129442), (505, 6060124), (506, 3116014), (507, 171904), (509, 3124952), (510, 180842),
    (511, 189780), (512, 26814), (513, 6239324), (514, 3293024), (515, 346724), (516, 173362),
    (517, 3293024), (518, 346724), (519, 346724), (520, 173362), (521, 7956718), (522, 4470202),
    (523, 983686), (525, 4470202), (526, 983686), (527, 983686), (532, 2810148), (533, 2767326),
    (534, 110526), (535, 1622354), (536, 1526710), (537, 1539402), (538, 1554042), (539, 2853336),
    (540, 223989)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node32_checked : check (⟨[(254, -1)], -1⟩ :: ⟨[(224, 1)], 26⟩ :: ⟨[(300, -1)], -1⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(225, -1)], -14⟩ :: rows) node32 = true :=
  by decide +kernel

private def node20 : Refutation 314 :=
  .split 254 0 node21 node32

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node20_checked : check (⟨[(224, 1)], 26⟩ :: ⟨[(300, -1)], -1⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(225, -1)], -14⟩ :: rows) node20 = true :=
  Bool.and_eq_true_iff.mpr ⟨node21_checked, node32_checked⟩

private def node33 : Refutation 314 :=
  (.combination [
    (0, 859355120), (1, 14978291917), (2, 1125799060), (3, 205270512), (5, 1655271648), (6, 753306928),
    (7, 63100560), (14, 167753452), (15, 164349800), (16, 206416840), (18, 126201120), (19, 101249240),
    (20, 164349800), (25, 101249240), (26, 164349800), (31, 32283944), (32, 101249240), (35, 101249240),
    (36, 164349800), (41, 38148680), (42, 101249240), (44, 5864736), (46, 38148680), (47, 101249240),
    (49, 5864736), (51, 30816616), (53, 32283944), (58, 66504212), (61, 129604772), (63, 129604772),
    (66, 66504212), (70, 129604772), (71, 66504212), (74, 66504212), (76, 129604772), (77, 129604772),
    (80, 66504212), (82, 66504212), (85, 129604772), (86, 63100560), (89, 3403652), (90, 3403652),
    (92, 63100560), (95, 66504212), (96, 66504212), (98, 1523435346), (99, 565426678), (104, 36193768),
    (105, 98820518), (107, 184917134), (111, 36193768), (112, 36193768), (115, 135014286), (117, 221110902),
    (118, 201975671), (123, 180715617), (124, 181244589), (125, 201975671), (127, 45701331), (131, 16925419),
    (132, 110800805), (133, 83886804), (134, 81895099), (137, 81895099), (139, 16925419), (140, 4201517),
    (141, 160440760), (146, 70405520), (147, 148723366), (148, 36193768), (150, 3672545), (151, 3672545),
    (154, 3672545), (155, 188589679), (159, 62626750), (160, 28414998), (162, 161447268), (163, 247543884),
    (164, 98820518), (165, 98820518), (166, 34211752), (167, 193968491), (168, 365632751), (170, 165781903),
    (173, 165781903), (174, 62626750), (176, 55328999), (178, 201975671), (181, 201975671), (183, 139180706),
    (186, 129588135), (188, 129588135), (189, 76553956), (191, 135014286), (194, 93394367), (196, 242335859),
    (197, 207401822), (200, 36193768), (202, 36193768), (204, 26906792), (205, 287598477), (208, 3672545),
    (211, 386892805), (212, 62626750), (213, 62626750), (214, 197641036), (215, 377132019), (216, 34211752),
    (217, 98820518), (218, 98820518), (220, 193968491), (221, 526073511), (223, 6514129956), (224, 1057054648),
    (226, 1246356328), (228, 1246356328), (229, 18240123588), (230, 1558419816), (231, 1933762920), (232, 685374132),
    (233, 1246356328), (234, 16178668884), (235, 1540825608), (236, 1540825608), (237, 770412804), (238, 15100998696),
    (239, 1540825608), (240, 1438190352), (241, 667777548), (242, 861888232), (244, 17343315252), (245, 2233387644),
    (246, 2138736804), (247, 490693732), (248, 553794292), (250, 16972003127), (251, 2044085964), (252, 1988753707),
    (253, 553794292), (254, 16319211291), (255, 2233387644), (256, 2250442923), (257, 364492612), (258, 16229080864),
    (259, 2044085964), (260, 1658923442), (261, 553794292), (262, 15064267307), (263, 2233387644), (264, 2121297999),
    (265, 364492612), (266, 753306928), (267, 496802672), (268, 365085560), (281, 8941750032), (282, 1490291672),
    (286, 221329028), (287, 936497380), (289, 192971068), (308, 105167600), (309, 105167600), (313, 105167600),
    (319, 5864736), (323, 51317628), (325, 126201120), (329, 126201120), (331, 100692118), (333, 126201120),
    (335, 21033520), (338, 286641844), (339, 78443716), (342, 389277100), (346, 281507328), (349, 34211752),
    (353, 148941492), (357, 199287551), (359, 202960096), (363, 24735352), (367, 108581304), (368, 217397881),
    (369, 475414552), (370, 298371480), (371, 298371480), (374, 45701331), (378, 132065856), (379, 132065856),
    (381, 5864736), (383, 126201120), (385, 126201120), (387, 126201120), (388, 126201120), (389, 129604772),
    (390, 132065856), (391, 132065856), (392, 132065856), (393, 198570068), (395, 440674504), (396, 461708024),
    (399, 129604772), (400, 461708024), (402, 66504212), (403, 335506904), (405, 129604772), (407, 461708024),
    (409, 66504212), (411, 335506904), (412, 63100560), (415, 332103252), (416, 63100560), (419, 263137956),
    (421, 72387536), (427, 118088867), (431, 39866313), (434, 32521223), (437, 72387536), (443, 201975671),
    (444, 72387536), (446, 20731082), (447, 201975671), (449, 7297751), (450, 129588135), (452, 7297751),
    (453, 11499268), (454, 76060081), (456, 36193768), (459, 3672545), (460, 72387536), (461, 1933762920),
    (462, 966881460), (464, 563014656), (465, 1060717236), (466, 93835776), (467, 187671552), (470, 1540825608),
    (471, 770412804), (474, 770412804), (478, 1643460864), (479, 873048060), (480, 102635256), (483, 821730432),
    (484, 51317628), (488, 5610784824), (489, 3962741752), (490, 2314698680), (491, 1157349340), (492, 3868090912),
    (493, 2220047840), (494, 2125397000), (495, 873396820), (496, 4632249076), (497, 3197289661), (498, 1762330246),
    (499, 881165123), (500, 3141957404), (501, 1706997989), (502, 1651665732), (503, 715168352), (504, 6367991544),
    (505, 4482041233), (506, 2596090922), (507, 1074633223), (508, 4499096512), (509, 2613146201), (510, 2630201480),
    (511, 1125799060), (512, 3312928016), (513, 2207798866), (514, 1102669716), (515, 551334858), (516, 1923328462),
    (517, 818199312), (518, 533728908), (520, 5242192484), (521, 3485387097), (522, 1728581710), (523, 336268935),
    (524, 3373297452), (525, 1616492065), (526, 1504402420), (531, 885833264), (532, 1098073704), (533, 750607960),
    (534, 559775065), (535, 841014895), (536, 608870620), (537, 383678306), (538, 1714748773)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node33_checked : check (⟨[(224, -1)], -27⟩ :: ⟨[(300, -1)], -1⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(225, -1)], -14⟩ :: rows) node33 = true :=
  by decide +kernel

private def node19 : Refutation 314 :=
  .split 224 26 node20 node33

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node19_checked : check (⟨[(300, -1)], -1⟩ :: ⟨[(305, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(225, -1)], -14⟩ :: rows) node19 = true :=
  Bool.and_eq_true_iff.mpr ⟨node20_checked, node33_checked⟩

private def node5 : Refutation 314 :=
  .split 300 0 node6 node19

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node5_checked : check (⟨[(305, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(225, -1)], -14⟩ :: rows) node5 = true :=
  Bool.and_eq_true_iff.mpr ⟨node6_checked, node19_checked⟩

private def node35 : Refutation 314 :=
  (.combination [
    (0, 5064912), (1, 40222553), (2, 136080), (4, 3042114), (5, 2061384), (6, 39018),
    (10, 143946), (11, 39018), (14, 143946), (15, 182964), (17, 62304), (18, 120660),
    (19, 159678), (20, 78036), (21, 15732), (23, 39018), (26, 62304), (28, 62304),
    (29, 140340), (32, 101322), (34, 143946), (35, 182964), (38, 62304), (40, 104928),
    (41, 143946), (43, 62304), (44, 39018), (48, 62304), (49, 62304), (50, 140340),
    (53, 101322), (58, 42624), (59, 81642), (63, 81642), (64, 120660), (67, 78036),
    (68, 15732), (69, 140340), (70, 101322), (73, 101322), (75, 140340), (77, 42624),
    (78, 81642), (82, 81642), (83, 104928), (85, 140340), (87, 101322), (91, 101322),
    (93, 62304), (95, 78036), (97, 3463134), (98, 1379676), (104, 725544), (106, 146682),
    (113, 337200), (114, 388344), (116, 146682), (117, 725544), (122, 725544), (123, 898424),
    (130, 725544), (131, 22680), (138, 725544), (141, 146682), (144, 605060), (145, 454860),
    (147, 725544), (148, 751742), (151, 751742), (156, 120484), (158, 146682), (159, 124002),
    (161, 872226), (162, 293364), (163, 146682), (164, 146682), (165, 22680), (166, 1623968),
    (167, 293364), (169, 725544), (172, 725544), (175, 293364), (181, 725544), (182, 725544),
    (183, 1018908), (190, 1451088), (196, 725544), (199, 872226), (201, 872226), (206, 872226),
    (208, 872226), (211, 146682), (212, 146682), (213, 1744452), (214, 293364), (215, 22680),
    (216, 146682), (217, 146682), (219, 1744452), (220, 293364), (222, 15400656), (223, 2592222),
    (225, 2446650), (227, 1233132), (228, 35836164), (229, 3463134), (230, 3463134), (231, 1673040),
    (232, 2610276), (233, 41935596), (234, 2727330), (235, 5718360), (236, 748418), (237, 15063552),
    (238, 1502664), (239, 1434624), (240, 683292), (241, 1390914), (243, 41821866), (244, 2914242),
    (245, 5933130), (246, 654132), (247, 2423364), (249, 35836164), (250, 3463134), (251, 3463134),
    (252, 1673040), (253, 36245853), (254, 3580188), (255, 3521661), (256, 1673040), (257, 36614124),
    (258, 2914242), (259, 6079812), (260, 507450), (261, 41540799), (262, 5490333), (263, 6079812),
    (264, 627934), (265, 1357974), (266, 1819722), (268, 13932), (269, 2322), (271, 1400904),
    (272, 233484), (278, 1774728), (281, 295788), (283, 6948036), (284, 1158006), (294, 251478),
    (300, 461748), (301, 366504), (306, 15732), (308, 18054), (316, 78036), (322, 34020),
    (328, 78036), (332, 897715), (333, 881983), (336, 298362), (338, 224718), (339, 594936),
    (340, 146682), (343, 45360), (347, 1760536), (348, 22680), (349, 1714482), (355, 1266228),
    (359, 54750), (360, 62304), (363, 58527), (367, 487002), (368, 341430), (370, 211692),
    (371, 318144), (374, 146682), (375, 62304), (376, 347874), (377, 140340), (378, 443964),
    (382, 78036), (384, 15732), (386, 365928), (389, 140340), (390, 428232), (392, 78036),
    (393, 78036), (394, 140340), (397, 365928), (399, 140340), (400, 365928), (403, 62304),
    (406, 140340), (410, 62304), (411, 78036), (412, 365928), (414, 140340), (416, 350196),
    (433, 751742), (434, 172880), (435, 605060), (441, 725544), (442, 725544), (454, 293364),
    (455, 872226), (456, 293364), (457, 725544), (458, 120484), (460, 3814296), (461, 2024202),
    (462, 234108), (463, 117054), (464, 2024202), (465, 234108), (466, 234108), (467, 117054),
    (469, 6418812), (470, 3209406), (472, 2820620), (473, 4439900), (474, 1230494), (475, 2460988),
    (476, 1230494), (477, 1570704), (478, 819372), (479, 68040), (482, 785352), (483, 34020),
    (487, 7732176), (488, 4167660), (489, 603144), (490, 2836206), (491, 5472066), (492, 1907550),
    (493, 3211956), (494, 1605978), (495, 3814296), (496, 2024202), (497, 234108), (498, 117054),
    (499, 2024202), (500, 234108), (501, 234108), (502, 117054), (503, 4048404), (504, 2199783),
    (505, 351162), (506, 175581), (507, 2141256), (508, 292635), (509, 234108), (511, 8612268),
    (512, 4306134), (515, 6205476), (516, 1899342), (517, 3798684), (518, 1899342), (519, 20551644),
    (520, 15099766), (521, 9647888), (522, 4823944), (523, 15689245), (524, 10237367), (525, 10826846),
    (526, 6592381), (530, 1339212), (531, 1181664), (532, 1604394), (533, 1933656), (534, 2640452),
    (535, 596178), (536, 3078368), (537, 3509766)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node35_checked : check (⟨[(290, 1)], 0⟩ :: ⟨[(305, -1)], -1⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(225, -1)], -14⟩ :: rows) node35 = true :=
  by decide +kernel

private def node36 : Refutation 314 :=
  (.combination [
    (0, 6), (1, 6), (4, 2), (5, 1), (97, 2), (98, 1),
    (222, 9), (224, 1), (232, 1), (233, 21), (234, 2), (235, 2),
    (236, 1), (243, 21), (244, 2), (245, 2), (246, 1), (248, 1),
    (249, 21), (250, 2), (251, 2), (252, 1), (253, 21), (254, 2),
    (255, 2), (256, 1), (257, 21), (258, 2), (259, 2), (260, 1),
    (261, 21), (262, 2), (263, 2), (264, 1), (266, 1), (276, 6),
    (277, 1), (283, 6), (284, 1), (297, 1), (300, 1), (469, 2),
    (470, 1), (473, 1), (487, 2), (488, 1), (491, 1), (495, 2),
    (496, 1), (499, 1), (503, 2), (504, 1), (507, 1), (511, 2),
    (512, 1), (515, 1), (519, 2), (520, 1), (523, 1), (532, 1),
    (536, 1)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node36_checked : check (⟨[(290, -1)], -1⟩ :: ⟨[(305, -1)], -1⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(225, -1)], -14⟩ :: rows) node36 = true :=
  by decide +kernel

private def node34 : Refutation 314 :=
  .split 290 0 node35 node36

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node34_checked : check (⟨[(305, -1)], -1⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(225, -1)], -14⟩ :: rows) node34 = true :=
  Bool.and_eq_true_iff.mpr ⟨node35_checked, node36_checked⟩

private def node4 : Refutation 314 :=
  .split 305 0 node5 node34

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node4_checked : check (⟨[(255, 1)], 0⟩ :: ⟨[(225, -1)], -14⟩ :: rows) node4 = true :=
  Bool.and_eq_true_iff.mpr ⟨node5_checked, node34_checked⟩

private def node37 : Refutation 314 :=
  (.combination [
    (0, 9080954541), (2, 1178225970), (3, 614874318), (4, 5639840), (6, 14663584), (11, 73486128),
    (12, 96711862), (13, 102351702), (15, 33839040), (16, 83176246), (17, 82048278), (18, 79017842),
    (19, 79017842), (22, 91072022), (23, 96711862), (24, 72250034), (26, 33934272), (27, 1481436),
    (29, 4158404), (32, 91072022), (33, 96711862), (34, 72250034), (36, 33934272), (37, 1481436),
    (39, 4158404), (43, 17626456), (44, 91072022), (46, 4444308), (48, 7121276), (51, 1481436),
    (55, 16348378), (58, 10613306), (61, 4050278), (62, 9690118), (65, 22003680), (66, 22003680),
    (67, 10613306), (68, 16348378), (71, 1684794), (73, 17953402), (74, 10613306), (77, 16348378),
    (79, 1684794), (82, 17953402), (83, 5639840), (86, 10708538), (87, 10708538), (89, 5639840),
    (92, 12313562), (93, 12313562), (95, 1139767260), (96, 612111840), (102, 31856526), (104, 31856526),
    (112, 31856526), (114, 31856526), (120, 62792226), (121, 62792226), (124, 30935700), (128, 920826),
    (131, 30935700), (134, 30935700), (136, 920826), (139, 30935700), (144, 920826), (146, 30935700),
    (149, 30935700), (152, 920826), (156, 920826), (157, 920826), (159, 32777352), (160, 32777352),
    (161, 920826), (162, 920826), (164, 63713052), (165, 63713052), (171, 46799346), (172, 15992880),
    (173, 46799346), (174, 15992880), (180, 62792226), (181, 62792226), (183, 30935700), (185, 30935700),
    (187, 920826), (191, 30935700), (193, 30935700), (194, 920826), (197, 30935700), (199, 30935700),
    (201, 920826), (204, 30935700), (206, 30935700), (208, 920826), (209, 920826), (210, 920826),
    (211, 63713052), (212, 63713052), (214, 920826), (215, 920826), (217, 63713052), (218, 63713052),
    (220, 5319350352), (221, 888090384), (223, 861019152), (225, 905009904), (226, 12692510370), (227, 1182670278),
    (228, 1232574360), (229, 583017792), (230, 905009904), (231, 12692510370), (232, 1182670278), (233, 1232574360),
    (234, 583017792), (235, 12541385262), (236, 1137004782), (237, 1137004782), (238, 614874318), (239, 614874318),
    (241, 12916820832), (242, 1227271104), (243, 1233365952), (244, 612111840), (245, 121814208), (247, 12803891778),
    (248, 1245319800), (249, 1233495186), (250, 599010672), (251, 12659037624), (252, 1249005696), (253, 1232574360),
    (254, 583017792), (255, 12803891778), (256, 1245319800), (257, 1233495186), (258, 599010672), (259, 1694297880),
    (260, 204744768), (261, 188313432), (262, 60887328), (263, 614874318), (264, 92743854), (285, 3132782784),
    (286, 522130464), (289, 1184820072), (290, 197470012), (303, 522130464), (305, 33839040), (319, 68802307),
    (321, 136608033), (323, 95232), (324, 11751304), (325, 376392), (326, 21908448), (327, 11751304),
    (329, 376392), (330, 21908448), (333, 6767808), (335, 162330226), (336, 162330226), (343, 33269388),
    (345, 33269388), (347, 4571136), (365, 274136892), (366, 247065660), (367, 228264186), (368, 228264186),
    (369, 29991180), (371, 30935700), (372, 30935700), (374, 11279680), (375, 112856882), (376, 83529714),
    (378, 57014162), (379, 11279680), (380, 112856882), (382, 83529714), (383, 57014162), (384, 79085406),
    (385, 79085406), (386, 55859672), (387, 112856882), (388, 11279680), (389, 11279680), (390, 80607404),
    (391, 40702080), (392, 192186208), (393, 151484128), (394, 7323488), (396, 10613306), (397, 180811296),
    (398, 11374912), (399, 1684794), (400, 79329326), (401, 7323488), (402, 10613306), (404, 180811296),
    (406, 1684794), (407, 11374912), (408, 79329326), (409, 20303424), (412, 170197990), (413, 20303424),
    (416, 77644532), (424, 30935700), (431, 30935700), (447, 30935700), (453, 30935700), (458, 1232574360),
    (459, 616287180), (461, 66538776), (462, 632921874), (463, 16634694), (464, 33269388), (465, 16634694),
    (467, 1232574360), (468, 616287180), (470, 66538776), (471, 632921874), (472, 16634694), (473, 33269388),
    (474, 16634694), (475, 1044260928), (476, 522130464), (478, 92743854), (479, 185487708), (480, 522130464),
    (483, 92743854), (485, 1233365952), (486, 616682976), (488, 9142272), (489, 618206688), (490, 1523712),
    (491, 3047424), (493, 1339916712), (494, 705432198), (495, 70947684), (496, 35473842), (497, 693607584),
    (498, 59123070), (499, 47298456), (501, 1432190688), (502, 782634120), (503, 133077552), (504, 66538776),
    (505, 766202784), (506, 116646216), (507, 100214880), (508, 17244768), (509, 1339916712), (510, 705432198),
    (511, 70947684), (512, 35473842), (513, 693607584), (514, 59123070), (515, 47298456), (517, 387929760),
    (518, 260503656), (519, 133077552), (520, 66538776), (521, 244072320), (522, 116646216), (523, 100214880),
    (524, 17244768), (527, 194748741), (528, 584715480), (529, 601688248), (530, 82767832), (531, 251676876),
    (532, 404332560), (533, 327564456), (534, 327564456), (535, 99276576)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node37_checked : check (⟨[(255, -1)], -1⟩ :: ⟨[(225, -1)], -14⟩ :: rows) node37 = true :=
  by decide +kernel

private def node3 : Refutation 314 :=
  .split 255 0 node4 node37

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node3_checked : check (⟨[(225, -1)], -14⟩ :: rows) node3 = true :=
  Bool.and_eq_true_iff.mpr ⟨node4_checked, node37_checked⟩

private def certificate : Refutation 314 :=
  .split 225 13 node2 node3

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem checked : check (rows) certificate = true :=
  Bool.and_eq_true_iff.mpr ⟨node2_checked, node3_checked⟩

private theorem no_profile (x : Fin 314 → ℤ) (h : ∀ r ∈ rows, lhs x r ≤ r.rhs) : False :=
  false_of_checked x rows certificate checked h

open D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
open Q9DisconnectedRowCatalogue

def layout : Bool → Finset Q9MonochromaticProfiles.Mask
  | false => {0, 1, 2, 4, 9}
  | true => {7, 14, 15}

private def exposures : List (Bool × Q9MonochromaticProfiles.Mask) := [(false, 0), (false, 1), (false, 2), (false, 4), (false, 9), (true, 15), (true, 14), (true, 7)]

private def columns : Vector Q9ProfileRows.Variable 314 :=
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
  .edgeSum false 3 false,
  .chosenDegree false 0 false,
  .oppositeDegree false 0 true,
  .edgeTarget false 0 1,
  .edgeTarget false 0 3,
  .chosenDegree false 1 false,
  .oppositeDegree false 1 true,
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
  .edgeTarget false 3 2,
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
  .edgeSource false 8 2,
  .chosenDegree false 9 true,
  .chosenDegree false 9 false,
  .oppositeDegree false 9 true,
  .oppositeDegree false 9 false,
  .edgeTarget false 9 0,
  .edgeTarget false 9 1,
  .edgeTarget false 9 2,
  .chosenDegree false 10 true,
  .oppositeDegree false 10 false,
  .edgeSource false 10 0,
  .edgeTarget false 10 2,
  .chosenDegree false 11 true,
  .chosenDegree false 11 false,
  .oppositeDegree false 11 false,
  .chosenDegree false 12 true,
  .chosenDegree false 12 false,
  .oppositeDegree false 12 true,
  .oppositeDegree false 12 false,
  .edgeTarget false 12 1,
  .chosenDegree false 13 true,
  .chosenDegree false 13 false,
  .oppositeDegree false 13 true,
  .oppositeDegree false 13 false,
  .chosenDegree false 14 true,
  .oppositeDegree false 14 true,
  .oppositeDegree false 14 false,
  .edgeSource false 14 1,
  .edgeSource false 14 2,
  .edgeSource false 14 3,
  .chosenDegree false 15 true,
  .oppositeDegree false 15 true,
  .oppositeDegree false 15 false,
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
  .chosenDegree true 0 false,
  .oppositeDegree true 0 true,
  .edgeTarget true 0 0,
  .edgeSource true 0 1,
  .edgeTarget true 0 1,
  .edgeSource true 0 2,
  .edgeTarget true 0 2,
  .edgeSource true 0 3,
  .chosenDegree true 1 true,
  .chosenDegree true 1 false,
  .oppositeDegree true 1 true,
  .edgeTarget true 1 0,
  .edgeSource true 1 1,
  .edgeSource true 1 2,
  .edgeSource true 1 3,
  .edgeTarget true 1 3,
  .chosenDegree true 2 true,
  .chosenDegree true 2 false,
  .oppositeDegree true 2 true,
  .edgeSource true 2 0,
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
  .edgeSource true 3 3,
  .chosenDegree true 4 true,
  .chosenDegree true 4 false,
  .oppositeDegree true 4 true,
  .edgeSource true 4 0,
  .edgeSource true 4 1,
  .edgeTarget true 4 2,
  .edgeSource true 4 3,
  .chosenDegree true 5 true,
  .chosenDegree true 5 false,
  .oppositeDegree true 5 true,
  .oppositeDegree true 5 false,
  .edgeTarget true 5 0,
  .edgeSource true 5 1,
  .edgeTarget true 5 2,
  .edgeSource true 5 3,
  .edgeTarget true 5 3,
  .chosenDegree true 6 true,
  .chosenDegree true 6 false,
  .oppositeDegree true 6 true,
  .oppositeDegree true 6 false,
  .edgeTarget true 6 1,
  .edgeTarget true 6 2,
  .chosenDegree true 7 false,
  .oppositeDegree true 7 true,
  .edgeTarget true 7 0,
  .edgeTarget true 7 1,
  .edgeTarget true 7 2,
  .edgeTarget true 7 3,
  .chosenDegree true 8 true,
  .chosenDegree true 8 false,
  .oppositeDegree true 8 true,
  .oppositeDegree true 8 false,
  .edgeSource true 8 1,
  .edgeTarget true 8 1,
  .edgeSource true 8 2,
  .edgeTarget true 8 2,
  .chosenDegree true 9 true,
  .chosenDegree true 9 false,
  .oppositeDegree true 9 true,
  .oppositeDegree true 9 false,
  .edgeSource true 9 0,
  .edgeSource true 9 1,
  .edgeSource true 9 2,
  .edgeTarget true 9 3,
  .chosenDegree true 10 true,
  .chosenDegree true 10 false,
  .oppositeDegree true 10 false,
  .edgeSource true 10 0,
  .edgeSource true 10 1,
  .edgeTarget true 10 1,
  .edgeSource true 10 2,
  .edgeTarget true 10 3,
  .chosenDegree true 11 true,
  .oppositeDegree true 11 true,
  .oppositeDegree true 11 false,
  .edgeTarget true 11 1,
  .edgeSource true 11 2,
  .edgeTarget true 11 3,
  .chosenDegree true 12 true,
  .chosenDegree true 12 false,
  .oppositeDegree true 12 false,
  .edgeSource true 12 1,
  .edgeSource true 12 2,
  .edgeTarget true 12 2,
  .edgeTarget true 12 3,
  .chosenDegree true 13 true,
  .oppositeDegree true 13 true,
  .oppositeDegree true 13 false,
  .edgeSource true 13 1,
  .edgeTarget true 13 2,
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
  .exposedJoint false 1,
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
  .mixedOneHot 8 false,
  .mixedChosen false 8 false,
  .mixedChosen true 8 false,
  .mixedOpposite 8,
  .totalCap 9,
  .exposedJoint false 9,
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
  .mixedOneHot 13 false,
  .mixedChosen false 13 false,
  .mixedChosen true 13 false,
  .mixedOpposite 13,
  .totalCap 14,
  .totalCap 15,
  .exposedJoint true 15,
  .exposureLink false 0 3,
  .exposureCap false 0,
  .exposureLink false 1 1,
  .exposureLink false 1 2,
  .exposureCap false 1,
  .exposureLink false 2 3,
  .exposureLink false 2 0,
  .exposureCap false 2,
  .exposureLink false 4 3,
  .exposureCap false 4,
  .exposureLink false 9 0,
  .exposureLink false 9 1,
  .exposureLink false 9 2,
  .exposureCap false 9,
  .exposureLink true 15 2,
  .exposureLink true 15 1,
  .exposureCap true 15,
  .exposureLink true 14 2,
  .exposureLink true 14 1,
  .exposureLink true 14 3,
  .exposureCap true 14,
  .exposureLink true 7 2,
  .exposureLink true 7 1,
  .exposureLink true 7 0,
  .exposureCap true 7,
  .midpointBank 1 7 3 1 2,
  .midpointBank 2 7 6 2 0,
  .midpointBank 2 14 6 2 3,
  .midpointBank 4 14 6 1 3,
  .midpointJoint 1 7 3 1 2,
  .midpointJoint 1 7 5 2 1,
  .midpointJoint 2 14 10 3 2,
  .midpointJoint 2 14 6 2 3,
  .midpointJoint 2 7 6 2 0,
  .midpointJoint 4 14 12 3 1,
  .midpointJoint 4 14 6 1 3,
  .midpointJoint 9 15 11 1 2,
  .midpointJoint 9 15 13 2 1,
  .edgeOverlap false 0 0,
  .edgeOverlap false 1 0,
  .edgeOverlap false 2 1,
  .crossOpposite false 2 2,
  .crossOpposite false 2 3,
  .crossOpposite false 4 1,
  .edgeOverlap false 4 2,
  .crossOpposite false 4 3,
  .crossOpposite false 9 1,
  .crossOpposite false 9 2,
  .edgeOverlap false 9 3,
  .mixedFree false 3,
  .mixedFiveOpposite false 3,
  .mixedFree false 5,
  .mixedFiveOpposite false 5,
  .mixedFree false 6,
  .receiver false 6,
  .mixedFiveOpposite false 6,
  .mixedFree false 8,
  .mixedFiveOpposite false 8,
  .mixedFree false 10,
  .mixedFiveOpposite false 10,
  .mixedFree false 11,
  .mixedFree false 12,
  .receiver false 12,
  .mixedFiveOpposite false 12,
  .mixedFree false 13,
  .mixedFiveOpposite false 13,
  .exposedFree false 0 3,
  .exposedFree false 1 1,
  .crossOpposite true 7 0,
  .crossOpposite true 7 1,
  .crossOpposite true 7 2,
  .crossOpposite true 14 1,
  .crossOpposite true 14 2,
  .crossOpposite true 14 3,
  .crossOpposite true 15 1,
  .crossOpposite true 15 2,
  .mixedFree true 3,
  .receiver true 3,
  .mixedFree true 5,
  .receiver true 5,
  .mixedFree true 6,
  .receiver true 8,
  .mixedFree true 10,
  .receiver true 10,
  .mixedFree true 11,
  .mixedFiveOpposite true 11,
  .mixedFree true 12,
  .receiver true 12,
  .mixedFree true 13,
  .receiver true 13,
  .mixedFiveOpposite true 13,
  .oppositeZero true 15,
  .exposedForeign true 7 0,
  .chosenLowerMixed false 11,
  .chosenLowerMixed true 5,
  .chosenLowerMixed true 11,
  .nonneg (.opposite false 7),
  .nonneg (.opposite false 14),
  .nonneg (.opposite false 15),
  .nonneg (.opposite true 0),
  .nonneg (.opposite true 1),
  .nonneg (.opposite true 2),
  .nonneg (.opposite true 4),
  .nonneg (.opposite true 9),
  .nonneg (.free true 1),
  .nonneg (.free true 2),
  .nonneg (.free true 4),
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
  .nonneg (.edge false 6 1),
  .nonneg (.edge false 6 2),
  .nonneg (.edge false 6 3),
  .nonneg (.edge false 7 0),
  .nonneg (.edge false 7 1),
  .nonneg (.edge false 7 2),
  .nonneg (.edge false 7 3),
  .nonneg (.edge false 8 0),
  .nonneg (.edge false 8 3),
  .nonneg (.edge false 9 3),
  .nonneg (.edge false 10 0),
  .nonneg (.edge false 10 1),
  .nonneg (.edge false 10 2),
  .nonneg (.edge false 10 3),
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
  .nonneg (.edge true 1 2),
  .nonneg (.edge true 1 3),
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
  .nonneg (.edge true 5 0),
  .nonneg (.edge true 5 1),
  .nonneg (.edge true 5 2),
  .nonneg (.edge true 6 0),
  .nonneg (.edge true 6 1),
  .nonneg (.edge true 6 2),
  .nonneg (.edge true 6 3),
  .nonneg (.edge true 7 3),
  .nonneg (.edge true 8 0),
  .nonneg (.edge true 8 3),
  .nonneg (.edge true 9 0),
  .nonneg (.edge true 9 1),
  .nonneg (.edge true 9 2),
  .nonneg (.edge true 9 3),
  .nonneg (.edge true 10 0),
  .nonneg (.edge true 10 2),
  .nonneg (.edge true 10 3),
  .nonneg (.edge true 11 1),
  .nonneg (.edge true 11 2),
  .nonneg (.edge true 11 3),
  .nonneg (.edge true 12 0),
  .nonneg (.edge true 12 1),
  .nonneg (.edge true 12 3),
  .nonneg (.edge true 13 1),
  .nonneg (.edge true 13 2),
  .nonneg (.edge true 13 3),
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
  .nonneg (.mix 6 1 1),
  .nonneg (.mix 6 1 2),
  .nonneg (.mix 6 1 3),
  .nonneg (.mix 6 1 4),
  .nonneg (.mix 6 1 5),
  .nonneg (.mix 6 2 1),
  .nonneg (.mix 6 2 2),
  .nonneg (.mix 6 3 1),
  .nonneg (.mix 6 4 1),
  .nonneg (.mix 6 5 1),
  .nonneg (.mix 8 1 1),
  .nonneg (.mix 8 1 2),
  .nonneg (.mix 8 1 3),
  .nonneg (.mix 8 1 4),
  .nonneg (.mix 8 2 1),
  .nonneg (.mix 8 2 2),
  .nonneg (.mix 8 3 1),
  .nonneg (.mix 8 4 1),
  .nonneg (.mix 10 1 1),
  .nonneg (.mix 10 1 2),
  .nonneg (.mix 10 1 3),
  .nonneg (.mix 10 1 4),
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
  .chosenUpperMixed false 3,
  .chosenUpperMixed false 5,
  .chosenUpperMixed false 6,
  .chosenZero false 7,
  .chosenZero false 14,
  .chosenZero false 15,
  .chosenZero true 0,
  .chosenZero true 1,
  .chosenZero true 2,
  .chosenZero true 4,
  .chosenZero true 9,
  .chosenUpperMixed true 13,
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

end Q9DisconnectedEightReplay32
