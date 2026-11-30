/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9DisconnectedEightReplay27
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact integer refutation for a disconnected eight-pure representative. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9IntegerProfileReplay
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9DisconnectedRowCatalogue

-- Generated from disconnected-exact.jsonl line 27 by generate.py.
-- Pure false masks [0, 1, 2, 4, 9, 10] and pure true masks [7, 15].
-- Row comments name the source and its explicit colour, mask and axis arguments.
-- Lean checks the annotations against the exact sparse rows and layout.

/-! Verified row and integer certificates for a transverse orbit representative. -/

set_option autoImplicit false

namespace Q9DisconnectedEightReplay27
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
  -- 15 matrix[22] upper · Q9ProfileRows.edge_target(false, 0, 3)
  ⟨[(40, -1), (99, 1)], 0⟩,
  -- 16 matrix[25] upper · Q9ProfileRows.chosen_degree(false, 1) [equality, left ≤ right]
  ⟨[(1, 3), (65, -1), (100, -1), (101, -1), (102, -1), (103, -1)], 0⟩,
  -- 17 matrix[26] lower · Q9ProfileRows.opposite_degree(false, 1) [equality, right ≤ left]
  ⟨[(33, -3), (65, 1), (96, 1), (109, 1), (118, 1), (135, 1)], 0⟩,
  -- 18 matrix[32] upper · Q9ProfileRows.edge_target(false, 1, 1)
  ⟨[(35, -1), (101, 1)], 0⟩,
  -- 19 matrix[36] upper · Q9ProfileRows.edge_target(false, 1, 2)
  ⟨[(37, -1), (102, 1)], 0⟩,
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
  -- 28 matrix[72] upper · Q9ProfileRows.edge_target(false, 3, 2)
  ⟨[(39, -1), (110, 1)], 0⟩,
  -- 29 matrix[79] lower · Q9ProfileRows.chosen_degree(false, 4) [equality, right ≤ left]
  ⟨[(4, -3), (68, 1), (112, 1), (113, 1), (114, 1), (115, 1)], 0⟩,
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
  -- 45 matrix[133] lower · Q9ProfileRows.chosen_degree(false, 7) [equality, right ≤ left]
  ⟨[(7, -3), (71, 1), (124, 1), (125, 1), (126, 1), (127, 1)], 0⟩,
  -- 46 matrix[134] lower · Q9ProfileRows.opposite_degree(false, 7) [equality, right ≤ left]
  ⟨[(39, -3), (71, 1), (110, 1), (117, 1), (120, 1), (159, 1)], 0⟩,
  -- 47 matrix[134] upper · Q9ProfileRows.opposite_degree(false, 7) [equality, left ≤ right]
  ⟨[(39, 3), (71, -1), (110, -1), (117, -1), (120, -1), (159, -1)], 0⟩,
  -- 48 matrix[151] lower · Q9ProfileRows.chosen_degree(false, 8) [equality, right ≤ left]
  ⟨[(8, -3), (72, 1), (128, 1), (129, 1), (130, 1), (131, 1)], 0⟩,
  -- 49 matrix[151] upper · Q9ProfileRows.chosen_degree(false, 8) [equality, left ≤ right]
  ⟨[(8, 3), (72, -1), (128, -1), (129, -1), (130, -1), (131, -1)], 0⟩,
  -- 50 matrix[152] lower · Q9ProfileRows.opposite_degree(false, 8) [equality, right ≤ left]
  ⟨[(40, -3), (72, 1), (99, 1), (132, 1), (137, 1), (146, 1)], 0⟩,
  -- 51 matrix[152] upper · Q9ProfileRows.opposite_degree(false, 8) [equality, left ≤ right]
  ⟨[(40, 3), (72, -1), (99, -1), (132, -1), (137, -1), (146, -1)], 0⟩,
  -- 52 matrix[161] upper · Q9ProfileRows.edge_source(false, 8, 2)
  ⟨[(8, -1), (130, 1)], 0⟩,
  -- 53 matrix[169] lower · Q9ProfileRows.chosen_degree(false, 9) [equality, right ≤ left]
  ⟨[(9, -3), (73, 1), (132, 1), (133, 1), (134, 1), (135, 1)], 0⟩,
  -- 54 matrix[169] upper · Q9ProfileRows.chosen_degree(false, 9) [equality, left ≤ right]
  ⟨[(9, 3), (73, -1), (132, -1), (133, -1), (134, -1), (135, -1)], 0⟩,
  -- 55 matrix[170] lower · Q9ProfileRows.opposite_degree(false, 9) [equality, right ≤ left]
  ⟨[(41, -3), (73, 1), (103, 1), (128, 1), (141, 1), (150, 1)], 0⟩,
  -- 56 matrix[170] upper · Q9ProfileRows.opposite_degree(false, 9) [equality, left ≤ right]
  ⟨[(41, 3), (73, -1), (103, -1), (128, -1), (141, -1), (150, -1)], 0⟩,
  -- 57 matrix[172] upper · Q9ProfileRows.edge_target(false, 9, 0)
  ⟨[(40, -1), (132, 1)], 0⟩,
  -- 58 matrix[176] upper · Q9ProfileRows.edge_target(false, 9, 1)
  ⟨[(43, -1), (133, 1)], 0⟩,
  -- 59 matrix[180] upper · Q9ProfileRows.edge_target(false, 9, 2)
  ⟨[(45, -1), (134, 1)], 0⟩,
  -- 60 matrix[187] lower · Q9ProfileRows.chosen_degree(false, 10) [equality, right ≤ left]
  ⟨[(10, -3), (74, 1), (136, 1), (137, 1), (138, 1), (139, 1)], 0⟩,
  -- 61 matrix[187] upper · Q9ProfileRows.chosen_degree(false, 10) [equality, left ≤ right]
  ⟨[(10, 3), (74, -1), (136, -1), (137, -1), (138, -1), (139, -1)], 0⟩,
  -- 62 matrix[188] lower · Q9ProfileRows.opposite_degree(false, 10) [equality, right ≤ left]
  ⟨[(42, -3), (74, 1), (107, 1), (129, 1), (140, 1), (154, 1)], 0⟩,
  -- 63 matrix[188] upper · Q9ProfileRows.opposite_degree(false, 10) [equality, left ≤ right]
  ⟨[(42, 3), (74, -1), (107, -1), (129, -1), (140, -1), (154, -1)], 0⟩,
  -- 64 matrix[190] upper · Q9ProfileRows.edge_target(false, 10, 0)
  ⟨[(43, -1), (136, 1)], 0⟩,
  -- 65 matrix[194] upper · Q9ProfileRows.edge_target(false, 10, 1)
  ⟨[(40, -1), (137, 1)], 0⟩,
  -- 66 matrix[198] upper · Q9ProfileRows.edge_target(false, 10, 2)
  ⟨[(46, -1), (138, 1)], 0⟩,
  -- 67 matrix[205] lower · Q9ProfileRows.chosen_degree(false, 11) [equality, right ≤ left]
  ⟨[(11, -3), (75, 1), (140, 1), (141, 1), (142, 1), (143, 1)], 0⟩,
  -- 68 matrix[205] upper · Q9ProfileRows.chosen_degree(false, 11) [equality, left ≤ right]
  ⟨[(11, 3), (75, -1), (140, -1), (141, -1), (142, -1), (143, -1)], 0⟩,
  -- 69 matrix[206] lower · Q9ProfileRows.opposite_degree(false, 11) [equality, right ≤ left]
  ⟨[(43, -3), (75, 1), (111, 1), (133, 1), (136, 1), (158, 1)], 0⟩,
  -- 70 matrix[206] upper · Q9ProfileRows.opposite_degree(false, 11) [equality, left ≤ right]
  ⟨[(43, 3), (75, -1), (111, -1), (133, -1), (136, -1), (158, -1)], 0⟩,
  -- 71 matrix[223] lower · Q9ProfileRows.chosen_degree(false, 12) [equality, right ≤ left]
  ⟨[(12, -3), (76, 1), (144, 1), (145, 1), (146, 1), (147, 1)], 0⟩,
  -- 72 matrix[224] upper · Q9ProfileRows.opposite_degree(false, 12) [equality, left ≤ right]
  ⟨[(44, 3), (76, -1), (115, -1), (130, -1), (148, -1), (153, -1)], 0⟩,
  -- 73 matrix[241] lower · Q9ProfileRows.chosen_degree(false, 13) [equality, right ≤ left]
  ⟨[(13, -3), (77, 1), (148, 1), (149, 1), (150, 1), (151, 1)], 0⟩,
  -- 74 matrix[242] upper · Q9ProfileRows.opposite_degree(false, 13) [equality, left ≤ right]
  ⟨[(45, 3), (77, -1), (119, -1), (134, -1), (144, -1), (157, -1)], 0⟩,
  -- 75 matrix[248] upper · Q9ProfileRows.edge_target(false, 13, 1)
  ⟨[(47, -1), (149, 1)], 0⟩,
  -- 76 matrix[259] lower · Q9ProfileRows.chosen_degree(false, 14) [equality, right ≤ left]
  ⟨[(14, -3), (78, 1), (152, 1), (153, 1), (154, 1), (155, 1)], 0⟩,
  -- 77 matrix[260] upper · Q9ProfileRows.opposite_degree(false, 14) [equality, left ≤ right]
  ⟨[(46, 3), (78, -1), (123, -1), (138, -1), (145, -1), (156, -1)], 0⟩,
  -- 78 matrix[262] upper · Q9ProfileRows.edge_target(false, 14, 0)
  ⟨[(47, -1), (152, 1)], 0⟩,
  -- 79 matrix[277] lower · Q9ProfileRows.chosen_degree(false, 15) [equality, right ≤ left]
  ⟨[(15, -3), (79, 1), (156, 1), (157, 1), (158, 1), (159, 1)], 0⟩,
  -- 80 matrix[278] upper · Q9ProfileRows.opposite_degree(false, 15) [equality, left ≤ right]
  ⟨[(47, 3), (79, -1), (127, -1), (142, -1), (149, -1), (152, -1)], 0⟩,
  -- 81 matrix[279] upper · Q9ProfileRows.edge_source(false, 15, 0)
  ⟨[(15, -1), (156, 1)], 0⟩,
  -- 82 matrix[283] upper · Q9ProfileRows.edge_source(false, 15, 1)
  ⟨[(15, -1), (157, 1)], 0⟩,
  -- 83 matrix[287] upper · Q9ProfileRows.edge_source(false, 15, 2)
  ⟨[(15, -1), (158, 1)], 0⟩,
  -- 84 matrix[295] lower · Q9ProfileRows.chosen_sum(true) [equality, right ≤ left]
  ⟨[(16, -1), (17, -1), (18, -1), (19, -1), (20, -1), (21, -1), (22, -1), (23, -1), (24, -1), (25, -1), (26, -1), (27, -1), (28, -1), (29, -1), (30, -1), (31, -1), (225, 3)], 0⟩,
  -- 85 matrix[296] lower · Q9ProfileRows.opposite_sum(true) [equality, right ≤ left]
  ⟨[(48, -1), (49, -1), (50, -1), (51, -1), (52, -1), (53, -1), (54, -1), (55, -1), (56, -1), (57, -1), (58, -1), (59, -1), (60, -1), (61, -1), (62, -1), (63, -1), (225, 3)], 0⟩,
  -- 86 matrix[297] upper · Q9ProfileRows.free_sum(true) [equality, left ≤ right]
  ⟨[(80, 1), (81, 1), (82, 1), (83, 1), (84, 1), (85, 1), (86, 1), (87, 1), (88, 1), (89, 1), (90, 1), (91, 1), (92, 1), (93, 1), (94, 1), (95, 1), (225, -5)], 0⟩,
  -- 87 matrix[298] lower · Q9ProfileRows.edge_sum(true, 0) [equality, right ≤ left]
  ⟨[(160, -1), (164, -1), (168, -1), (172, -1), (176, -1), (180, -1), (184, -1), (188, -1), (192, -1), (196, -1), (200, -1), (204, -1), (208, -1), (212, -1), (216, -1), (220, -1), (225, 1)], 0⟩,
  -- 88 matrix[299] lower · Q9ProfileRows.edge_sum(true, 1) [equality, right ≤ left]
  ⟨[(161, -1), (165, -1), (169, -1), (173, -1), (177, -1), (181, -1), (185, -1), (189, -1), (193, -1), (197, -1), (201, -1), (205, -1), (209, -1), (213, -1), (217, -1), (221, -1), (225, 1)], 0⟩,
  -- 89 matrix[299] upper · Q9ProfileRows.edge_sum(true, 1) [equality, left ≤ right]
  ⟨[(161, 1), (165, 1), (169, 1), (173, 1), (177, 1), (181, 1), (185, 1), (189, 1), (193, 1), (197, 1), (201, 1), (205, 1), (209, 1), (213, 1), (217, 1), (221, 1), (225, -1)], 0⟩,
  -- 90 matrix[300] lower · Q9ProfileRows.edge_sum(true, 2) [equality, right ≤ left]
  ⟨[(162, -1), (166, -1), (170, -1), (174, -1), (178, -1), (182, -1), (186, -1), (190, -1), (194, -1), (198, -1), (202, -1), (206, -1), (210, -1), (214, -1), (218, -1), (222, -1), (225, 1)], 0⟩,
  -- 91 matrix[301] upper · Q9ProfileRows.edge_sum(true, 3) [equality, left ≤ right]
  ⟨[(163, 1), (167, 1), (171, 1), (175, 1), (179, 1), (183, 1), (187, 1), (191, 1), (195, 1), (199, 1), (203, 1), (207, 1), (211, 1), (215, 1), (219, 1), (223, 1), (225, -1)], 0⟩,
  -- 92 matrix[302] upper · Q9ProfileRows.chosen_degree(true, 0) [equality, left ≤ right]
  ⟨[(16, 3), (80, -1), (160, -1), (161, -1), (162, -1), (163, -1)], 0⟩,
  -- 93 matrix[303] lower · Q9ProfileRows.opposite_degree(true, 0) [equality, right ≤ left]
  ⟨[(48, -3), (80, 1), (164, 1), (169, 1), (178, 1), (195, 1)], 0⟩,
  -- 94 matrix[305] upper · Q9ProfileRows.edge_target(true, 0, 0)
  ⟨[(49, -1), (160, 1)], 0⟩,
  -- 95 matrix[309] upper · Q9ProfileRows.edge_target(true, 0, 1)
  ⟨[(50, -1), (161, 1)], 0⟩,
  -- 96 matrix[312] upper · Q9ProfileRows.edge_source(true, 0, 2)
  ⟨[(16, -1), (162, 1)], 0⟩,
  -- 97 matrix[313] upper · Q9ProfileRows.edge_target(true, 0, 2)
  ⟨[(52, -1), (162, 1)], 0⟩,
  -- 98 matrix[316] upper · Q9ProfileRows.edge_source(true, 0, 3)
  ⟨[(16, -1), (163, 1)], 0⟩,
  -- 99 matrix[320] lower · Q9ProfileRows.chosen_degree(true, 1) [equality, right ≤ left]
  ⟨[(17, -3), (81, 1), (164, 1), (165, 1), (166, 1), (167, 1)], 0⟩,
  -- 100 matrix[320] upper · Q9ProfileRows.chosen_degree(true, 1) [equality, left ≤ right]
  ⟨[(17, 3), (81, -1), (164, -1), (165, -1), (166, -1), (167, -1)], 0⟩,
  -- 101 matrix[321] lower · Q9ProfileRows.opposite_degree(true, 1) [equality, right ≤ left]
  ⟨[(49, -3), (81, 1), (160, 1), (173, 1), (182, 1), (199, 1)], 0⟩,
  -- 102 matrix[323] upper · Q9ProfileRows.edge_target(true, 1, 0)
  ⟨[(48, -1), (164, 1)], 0⟩,
  -- 103 matrix[326] upper · Q9ProfileRows.edge_source(true, 1, 1)
  ⟨[(17, -1), (165, 1)], 0⟩,
  -- 104 matrix[330] upper · Q9ProfileRows.edge_source(true, 1, 2)
  ⟨[(17, -1), (166, 1)], 0⟩,
  -- 105 matrix[334] upper · Q9ProfileRows.edge_source(true, 1, 3)
  ⟨[(17, -1), (167, 1)], 0⟩,
  -- 106 matrix[338] upper · Q9ProfileRows.chosen_degree(true, 2) [equality, left ≤ right]
  ⟨[(18, 3), (82, -1), (168, -1), (169, -1), (170, -1), (171, -1)], 0⟩,
  -- 107 matrix[339] lower · Q9ProfileRows.opposite_degree(true, 2) [equality, right ≤ left]
  ⟨[(50, -3), (82, 1), (161, 1), (172, 1), (186, 1), (203, 1)], 0⟩,
  -- 108 matrix[340] upper · Q9ProfileRows.edge_source(true, 2, 0)
  ⟨[(18, -1), (168, 1)], 0⟩,
  -- 109 matrix[344] upper · Q9ProfileRows.edge_source(true, 2, 1)
  ⟨[(18, -1), (169, 1)], 0⟩,
  -- 110 matrix[345] upper · Q9ProfileRows.edge_target(true, 2, 1)
  ⟨[(48, -1), (169, 1)], 0⟩,
  -- 111 matrix[348] upper · Q9ProfileRows.edge_source(true, 2, 2)
  ⟨[(18, -1), (170, 1)], 0⟩,
  -- 112 matrix[352] upper · Q9ProfileRows.edge_source(true, 2, 3)
  ⟨[(18, -1), (171, 1)], 0⟩,
  -- 113 matrix[356] lower · Q9ProfileRows.chosen_degree(true, 3) [equality, right ≤ left]
  ⟨[(19, -3), (83, 1), (172, 1), (173, 1), (174, 1), (175, 1)], 0⟩,
  -- 114 matrix[356] upper · Q9ProfileRows.chosen_degree(true, 3) [equality, left ≤ right]
  ⟨[(19, 3), (83, -1), (172, -1), (173, -1), (174, -1), (175, -1)], 0⟩,
  -- 115 matrix[357] upper · Q9ProfileRows.opposite_degree(true, 3) [equality, left ≤ right]
  ⟨[(51, 3), (83, -1), (165, -1), (168, -1), (190, -1), (207, -1)], 0⟩,
  -- 116 matrix[359] upper · Q9ProfileRows.edge_target(true, 3, 0)
  ⟨[(50, -1), (172, 1)], 0⟩,
  -- 117 matrix[363] upper · Q9ProfileRows.edge_target(true, 3, 1)
  ⟨[(49, -1), (173, 1)], 0⟩,
  -- 118 matrix[374] lower · Q9ProfileRows.chosen_degree(true, 4) [equality, right ≤ left]
  ⟨[(20, -3), (84, 1), (176, 1), (177, 1), (178, 1), (179, 1)], 0⟩,
  -- 119 matrix[374] upper · Q9ProfileRows.chosen_degree(true, 4) [equality, left ≤ right]
  ⟨[(20, 3), (84, -1), (176, -1), (177, -1), (178, -1), (179, -1)], 0⟩,
  -- 120 matrix[375] lower · Q9ProfileRows.opposite_degree(true, 4) [equality, right ≤ left]
  ⟨[(52, -3), (84, 1), (162, 1), (180, 1), (185, 1), (211, 1)], 0⟩,
  -- 121 matrix[375] upper · Q9ProfileRows.opposite_degree(true, 4) [equality, left ≤ right]
  ⟨[(52, 3), (84, -1), (162, -1), (180, -1), (185, -1), (211, -1)], 0⟩,
  -- 122 matrix[376] upper · Q9ProfileRows.edge_source(true, 4, 0)
  ⟨[(20, -1), (176, 1)], 0⟩,
  -- 123 matrix[380] upper · Q9ProfileRows.edge_source(true, 4, 1)
  ⟨[(20, -1), (177, 1)], 0⟩,
  -- 124 matrix[385] upper · Q9ProfileRows.edge_target(true, 4, 2)
  ⟨[(48, -1), (178, 1)], 0⟩,
  -- 125 matrix[388] upper · Q9ProfileRows.edge_source(true, 4, 3)
  ⟨[(20, -1), (179, 1)], 0⟩,
  -- 126 matrix[392] lower · Q9ProfileRows.chosen_degree(true, 5) [equality, right ≤ left]
  ⟨[(21, -3), (85, 1), (180, 1), (181, 1), (182, 1), (183, 1)], 0⟩,
  -- 127 matrix[392] upper · Q9ProfileRows.chosen_degree(true, 5) [equality, left ≤ right]
  ⟨[(21, 3), (85, -1), (180, -1), (181, -1), (182, -1), (183, -1)], 0⟩,
  -- 128 matrix[393] lower · Q9ProfileRows.opposite_degree(true, 5) [equality, right ≤ left]
  ⟨[(53, -3), (85, 1), (166, 1), (176, 1), (189, 1), (215, 1)], 0⟩,
  -- 129 matrix[393] upper · Q9ProfileRows.opposite_degree(true, 5) [equality, left ≤ right]
  ⟨[(53, 3), (85, -1), (166, -1), (176, -1), (189, -1), (215, -1)], 0⟩,
  -- 130 matrix[395] upper · Q9ProfileRows.edge_target(true, 5, 0)
  ⟨[(52, -1), (180, 1)], 0⟩,
  -- 131 matrix[398] upper · Q9ProfileRows.edge_source(true, 5, 1)
  ⟨[(21, -1), (181, 1)], 0⟩,
  -- 132 matrix[403] upper · Q9ProfileRows.edge_target(true, 5, 2)
  ⟨[(49, -1), (182, 1)], 0⟩,
  -- 133 matrix[406] upper · Q9ProfileRows.edge_source(true, 5, 3)
  ⟨[(21, -1), (183, 1)], 0⟩,
  -- 134 matrix[410] lower · Q9ProfileRows.chosen_degree(true, 6) [equality, right ≤ left]
  ⟨[(22, -3), (86, 1), (184, 1), (185, 1), (186, 1), (187, 1)], 0⟩,
  -- 135 matrix[410] upper · Q9ProfileRows.chosen_degree(true, 6) [equality, left ≤ right]
  ⟨[(22, 3), (86, -1), (184, -1), (185, -1), (186, -1), (187, -1)], 0⟩,
  -- 136 matrix[411] lower · Q9ProfileRows.opposite_degree(true, 6) [equality, right ≤ left]
  ⟨[(54, -3), (86, 1), (170, 1), (177, 1), (188, 1), (219, 1)], 0⟩,
  -- 137 matrix[411] upper · Q9ProfileRows.opposite_degree(true, 6) [equality, left ≤ right]
  ⟨[(54, 3), (86, -1), (170, -1), (177, -1), (188, -1), (219, -1)], 0⟩,
  -- 138 matrix[412] upper · Q9ProfileRows.edge_source(true, 6, 0)
  ⟨[(22, -1), (184, 1)], 0⟩,
  -- 139 matrix[417] upper · Q9ProfileRows.edge_target(true, 6, 1)
  ⟨[(52, -1), (185, 1)], 0⟩,
  -- 140 matrix[421] upper · Q9ProfileRows.edge_target(true, 6, 2)
  ⟨[(50, -1), (186, 1)], 0⟩,
  -- 141 matrix[424] upper · Q9ProfileRows.edge_source(true, 6, 3)
  ⟨[(22, -1), (187, 1)], 0⟩,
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
  -- 147 matrix[446] lower · Q9ProfileRows.chosen_degree(true, 8) [equality, right ≤ left]
  ⟨[(24, -3), (88, 1), (192, 1), (193, 1), (194, 1), (195, 1)], 0⟩,
  -- 148 matrix[446] upper · Q9ProfileRows.chosen_degree(true, 8) [equality, left ≤ right]
  ⟨[(24, 3), (88, -1), (192, -1), (193, -1), (194, -1), (195, -1)], 0⟩,
  -- 149 matrix[447] lower · Q9ProfileRows.opposite_degree(true, 8) [equality, right ≤ left]
  ⟨[(56, -3), (88, 1), (163, 1), (196, 1), (201, 1), (210, 1)], 0⟩,
  -- 150 matrix[447] upper · Q9ProfileRows.opposite_degree(true, 8) [equality, left ≤ right]
  ⟨[(56, 3), (88, -1), (163, -1), (196, -1), (201, -1), (210, -1)], 0⟩,
  -- 151 matrix[448] upper · Q9ProfileRows.edge_source(true, 8, 0)
  ⟨[(24, -1), (192, 1)], 0⟩,
  -- 152 matrix[449] upper · Q9ProfileRows.edge_target(true, 8, 0)
  ⟨[(57, -1), (192, 1)], 0⟩,
  -- 153 matrix[453] upper · Q9ProfileRows.edge_target(true, 8, 1)
  ⟨[(58, -1), (193, 1)], 0⟩,
  -- 154 matrix[456] upper · Q9ProfileRows.edge_source(true, 8, 2)
  ⟨[(24, -1), (194, 1)], 0⟩,
  -- 155 matrix[457] upper · Q9ProfileRows.edge_target(true, 8, 2)
  ⟨[(60, -1), (194, 1)], 0⟩,
  -- 156 matrix[464] lower · Q9ProfileRows.chosen_degree(true, 9) [equality, right ≤ left]
  ⟨[(25, -3), (89, 1), (196, 1), (197, 1), (198, 1), (199, 1)], 0⟩,
  -- 157 matrix[464] upper · Q9ProfileRows.chosen_degree(true, 9) [equality, left ≤ right]
  ⟨[(25, 3), (89, -1), (196, -1), (197, -1), (198, -1), (199, -1)], 0⟩,
  -- 158 matrix[465] lower · Q9ProfileRows.opposite_degree(true, 9) [equality, right ≤ left]
  ⟨[(57, -3), (89, 1), (167, 1), (192, 1), (205, 1), (214, 1)], 0⟩,
  -- 159 matrix[465] upper · Q9ProfileRows.opposite_degree(true, 9) [equality, left ≤ right]
  ⟨[(57, 3), (89, -1), (167, -1), (192, -1), (205, -1), (214, -1)], 0⟩,
  -- 160 matrix[466] upper · Q9ProfileRows.edge_source(true, 9, 0)
  ⟨[(25, -1), (196, 1)], 0⟩,
  -- 161 matrix[470] upper · Q9ProfileRows.edge_source(true, 9, 1)
  ⟨[(25, -1), (197, 1)], 0⟩,
  -- 162 matrix[474] upper · Q9ProfileRows.edge_source(true, 9, 2)
  ⟨[(25, -1), (198, 1)], 0⟩,
  -- 163 matrix[482] lower · Q9ProfileRows.chosen_degree(true, 10) [equality, right ≤ left]
  ⟨[(26, -3), (90, 1), (200, 1), (201, 1), (202, 1), (203, 1)], 0⟩,
  -- 164 matrix[482] upper · Q9ProfileRows.chosen_degree(true, 10) [equality, left ≤ right]
  ⟨[(26, 3), (90, -1), (200, -1), (201, -1), (202, -1), (203, -1)], 0⟩,
  -- 165 matrix[483] lower · Q9ProfileRows.opposite_degree(true, 10) [equality, right ≤ left]
  ⟨[(58, -3), (90, 1), (171, 1), (193, 1), (204, 1), (218, 1)], 0⟩,
  -- 166 matrix[483] upper · Q9ProfileRows.opposite_degree(true, 10) [equality, left ≤ right]
  ⟨[(58, 3), (90, -1), (171, -1), (193, -1), (204, -1), (218, -1)], 0⟩,
  -- 167 matrix[484] upper · Q9ProfileRows.edge_source(true, 10, 0)
  ⟨[(26, -1), (200, 1)], 0⟩,
  -- 168 matrix[488] upper · Q9ProfileRows.edge_source(true, 10, 1)
  ⟨[(26, -1), (201, 1)], 0⟩,
  -- 169 matrix[492] upper · Q9ProfileRows.edge_source(true, 10, 2)
  ⟨[(26, -1), (202, 1)], 0⟩,
  -- 170 matrix[500] lower · Q9ProfileRows.chosen_degree(true, 11) [equality, right ≤ left]
  ⟨[(27, -3), (91, 1), (204, 1), (205, 1), (206, 1), (207, 1)], 0⟩,
  -- 171 matrix[501] lower · Q9ProfileRows.opposite_degree(true, 11) [equality, right ≤ left]
  ⟨[(59, -3), (91, 1), (175, 1), (197, 1), (200, 1), (222, 1)], 0⟩,
  -- 172 matrix[501] upper · Q9ProfileRows.opposite_degree(true, 11) [equality, left ≤ right]
  ⟨[(59, 3), (91, -1), (175, -1), (197, -1), (200, -1), (222, -1)], 0⟩,
  -- 173 matrix[503] upper · Q9ProfileRows.edge_target(true, 11, 0)
  ⟨[(58, -1), (204, 1)], 0⟩,
  -- 174 matrix[507] upper · Q9ProfileRows.edge_target(true, 11, 1)
  ⟨[(57, -1), (205, 1)], 0⟩,
  -- 175 matrix[518] lower · Q9ProfileRows.chosen_degree(true, 12) [equality, right ≤ left]
  ⟨[(28, -3), (92, 1), (208, 1), (209, 1), (210, 1), (211, 1)], 0⟩,
  -- 176 matrix[518] upper · Q9ProfileRows.chosen_degree(true, 12) [equality, left ≤ right]
  ⟨[(28, 3), (92, -1), (208, -1), (209, -1), (210, -1), (211, -1)], 0⟩,
  -- 177 matrix[519] lower · Q9ProfileRows.opposite_degree(true, 12) [equality, right ≤ left]
  ⟨[(60, -3), (92, 1), (179, 1), (194, 1), (212, 1), (217, 1)], 0⟩,
  -- 178 matrix[519] upper · Q9ProfileRows.opposite_degree(true, 12) [equality, left ≤ right]
  ⟨[(60, 3), (92, -1), (179, -1), (194, -1), (212, -1), (217, -1)], 0⟩,
  -- 179 matrix[520] upper · Q9ProfileRows.edge_source(true, 12, 0)
  ⟨[(28, -1), (208, 1)], 0⟩,
  -- 180 matrix[521] upper · Q9ProfileRows.edge_target(true, 12, 0)
  ⟨[(61, -1), (208, 1)], 0⟩,
  -- 181 matrix[524] upper · Q9ProfileRows.edge_source(true, 12, 1)
  ⟨[(28, -1), (209, 1)], 0⟩,
  -- 182 matrix[525] upper · Q9ProfileRows.edge_target(true, 12, 1)
  ⟨[(62, -1), (209, 1)], 0⟩,
  -- 183 matrix[528] upper · Q9ProfileRows.edge_source(true, 12, 2)
  ⟨[(28, -1), (210, 1)], 0⟩,
  -- 184 matrix[529] upper · Q9ProfileRows.edge_target(true, 12, 2)
  ⟨[(56, -1), (210, 1)], 0⟩,
  -- 185 matrix[536] lower · Q9ProfileRows.chosen_degree(true, 13) [equality, right ≤ left]
  ⟨[(29, -3), (93, 1), (212, 1), (213, 1), (214, 1), (215, 1)], 0⟩,
  -- 186 matrix[536] upper · Q9ProfileRows.chosen_degree(true, 13) [equality, left ≤ right]
  ⟨[(29, 3), (93, -1), (212, -1), (213, -1), (214, -1), (215, -1)], 0⟩,
  -- 187 matrix[537] lower · Q9ProfileRows.opposite_degree(true, 13) [equality, right ≤ left]
  ⟨[(61, -3), (93, 1), (183, 1), (198, 1), (208, 1), (221, 1)], 0⟩,
  -- 188 matrix[537] upper · Q9ProfileRows.opposite_degree(true, 13) [equality, left ≤ right]
  ⟨[(61, 3), (93, -1), (183, -1), (198, -1), (208, -1), (221, -1)], 0⟩,
  -- 189 matrix[538] upper · Q9ProfileRows.edge_source(true, 13, 0)
  ⟨[(29, -1), (212, 1)], 0⟩,
  -- 190 matrix[539] upper · Q9ProfileRows.edge_target(true, 13, 0)
  ⟨[(60, -1), (212, 1)], 0⟩,
  -- 191 matrix[542] upper · Q9ProfileRows.edge_source(true, 13, 1)
  ⟨[(29, -1), (213, 1)], 0⟩,
  -- 192 matrix[547] upper · Q9ProfileRows.edge_target(true, 13, 2)
  ⟨[(57, -1), (214, 1)], 0⟩,
  -- 193 matrix[554] lower · Q9ProfileRows.chosen_degree(true, 14) [equality, right ≤ left]
  ⟨[(30, -3), (94, 1), (216, 1), (217, 1), (218, 1), (219, 1)], 0⟩,
  -- 194 matrix[554] upper · Q9ProfileRows.chosen_degree(true, 14) [equality, left ≤ right]
  ⟨[(30, 3), (94, -1), (216, -1), (217, -1), (218, -1), (219, -1)], 0⟩,
  -- 195 matrix[555] lower · Q9ProfileRows.opposite_degree(true, 14) [equality, right ≤ left]
  ⟨[(62, -3), (94, 1), (187, 1), (202, 1), (209, 1), (220, 1)], 0⟩,
  -- 196 matrix[555] upper · Q9ProfileRows.opposite_degree(true, 14) [equality, left ≤ right]
  ⟨[(62, 3), (94, -1), (187, -1), (202, -1), (209, -1), (220, -1)], 0⟩,
  -- 197 matrix[556] upper · Q9ProfileRows.edge_source(true, 14, 0)
  ⟨[(30, -1), (216, 1)], 0⟩,
  -- 198 matrix[560] upper · Q9ProfileRows.edge_source(true, 14, 1)
  ⟨[(30, -1), (217, 1)], 0⟩,
  -- 199 matrix[561] upper · Q9ProfileRows.edge_target(true, 14, 1)
  ⟨[(60, -1), (217, 1)], 0⟩,
  -- 200 matrix[565] upper · Q9ProfileRows.edge_target(true, 14, 2)
  ⟨[(58, -1), (218, 1)], 0⟩,
  -- 201 matrix[572] upper · Q9ProfileRows.chosen_degree(true, 15) [equality, left ≤ right]
  ⟨[(31, 3), (95, -1), (220, -1), (221, -1), (222, -1), (223, -1)], 0⟩,
  -- 202 matrix[573] lower · Q9ProfileRows.opposite_degree(true, 15) [equality, right ≤ left]
  ⟨[(63, -3), (95, 1), (191, 1), (206, 1), (213, 1), (216, 1)], 0⟩,
  -- 203 matrix[575] upper · Q9ProfileRows.edge_target(true, 15, 0)
  ⟨[(62, -1), (220, 1)], 0⟩,
  -- 204 matrix[579] upper · Q9ProfileRows.edge_target(true, 15, 1)
  ⟨[(61, -1), (221, 1)], 0⟩,
  -- 205 matrix[583] upper · Q9ProfileRows.edge_target(true, 15, 2)
  ⟨[(59, -1), (222, 1)], 0⟩,
  -- 206 matrix[590] lower · Q9ProfileRows.direction_sum() [equality, right ≤ left]
  ⟨[(224, -1), (225, -1)], -43⟩,
  -- 207 matrix[591] upper · Q9ProfileRows.total_cap(0)
  ⟨[(0, 1), (16, 1), (32, 1), (48, 1)], 17⟩,
  -- 208 matrix[592] upper · Q9ProfileRows.exposed_joint_cap(false, 0)
  ⟨[(0, 2), (16, 2), (32, 1), (48, 1)], 29⟩,
  -- 209 matrix[594] upper · Q9ProfileRows.total_cap(1)
  ⟨[(1, 1), (17, 1), (33, 1), (49, 1)], 17⟩,
  -- 210 matrix[597] upper · Q9ProfileRows.total_cap(2)
  ⟨[(2, 1), (18, 1), (34, 1), (50, 1)], 17⟩,
  -- 211 matrix[601] upper · Q9ProfileRows.mixed_one_hot(3) [equality, left ≤ right]
  ⟨[(226, 1), (227, 1), (228, 1), (229, 1), (230, 1), (231, 1), (232, 1), (233, 1), (234, 1), (235, 1)], 1⟩,
  -- 212 matrix[602] upper · Q9ProfileRows.mixed_chosen(false, 3) [equality, left ≤ right]
  ⟨[(3, 1), (226, -1), (227, -1), (228, -1), (229, -1), (230, -1), (231, -2), (232, -2), (233, -3), (234, -4), (235, -5)], 0⟩,
  -- 213 matrix[603] upper · Q9ProfileRows.mixed_chosen(true, 3) [equality, left ≤ right]
  ⟨[(19, 1), (226, -1), (227, -2), (228, -3), (229, -4), (230, -5), (231, -1), (232, -2), (233, -1), (234, -1), (235, -1)], 0⟩,
  -- 214 matrix[604] upper · Q9ProfileRows.mixed_opposite_cap(3)
  ⟨[(35, 1), (51, 1), (226, -15), (227, -14), (228, -13), (229, -11), (230, -9), (231, -14), (232, -13), (233, -13), (234, -11), (235, -9)], 0⟩,
  -- 215 matrix[605] upper · Q9ProfileRows.total_cap(4)
  ⟨[(4, 1), (20, 1), (36, 1), (52, 1)], 17⟩,
  -- 216 matrix[606] upper · Q9ProfileRows.exposed_joint_cap(false, 4)
  ⟨[(4, 2), (20, 2), (36, 1), (52, 1)], 29⟩,
  -- 217 matrix[609] upper · Q9ProfileRows.mixed_one_hot(5) [equality, left ≤ right]
  ⟨[(236, 1), (237, 1), (238, 1), (239, 1), (240, 1), (241, 1), (242, 1), (243, 1), (244, 1), (245, 1)], 1⟩,
  -- 218 matrix[610] upper · Q9ProfileRows.mixed_chosen(false, 5) [equality, left ≤ right]
  ⟨[(5, 1), (236, -1), (237, -1), (238, -1), (239, -1), (240, -1), (241, -2), (242, -2), (243, -3), (244, -4), (245, -5)], 0⟩,
  -- 219 matrix[611] upper · Q9ProfileRows.mixed_chosen(true, 5) [equality, left ≤ right]
  ⟨[(21, 1), (236, -1), (237, -2), (238, -3), (239, -4), (240, -5), (241, -1), (242, -2), (243, -1), (244, -1), (245, -1)], 0⟩,
  -- 220 matrix[612] upper · Q9ProfileRows.mixed_opposite_cap(5)
  ⟨[(37, 1), (53, 1), (236, -15), (237, -14), (238, -13), (239, -11), (240, -9), (241, -14), (242, -13), (243, -13), (244, -11), (245, -9)], 0⟩,
  -- 221 matrix[614] upper · Q9ProfileRows.mixed_one_hot(6) [equality, left ≤ right]
  ⟨[(246, 1), (247, 1), (248, 1), (249, 1), (250, 1), (251, 1), (252, 1), (253, 1), (254, 1), (255, 1)], 1⟩,
  -- 222 matrix[615] upper · Q9ProfileRows.mixed_chosen(false, 6) [equality, left ≤ right]
  ⟨[(6, 1), (246, -1), (247, -1), (248, -1), (249, -1), (250, -1), (251, -2), (252, -2), (253, -3), (254, -4), (255, -5)], 0⟩,
  -- 223 matrix[616] upper · Q9ProfileRows.mixed_chosen(true, 6) [equality, left ≤ right]
  ⟨[(22, 1), (246, -1), (247, -2), (248, -3), (249, -4), (250, -5), (251, -1), (252, -2), (253, -1), (254, -1), (255, -1)], 0⟩,
  -- 224 matrix[617] upper · Q9ProfileRows.mixed_opposite_cap(6)
  ⟨[(38, 1), (54, 1), (246, -15), (247, -14), (248, -13), (249, -11), (250, -9), (251, -14), (252, -13), (253, -13), (254, -11), (255, -9)], 0⟩,
  -- 225 matrix[618] upper · Q9ProfileRows.total_cap(7)
  ⟨[(7, 1), (23, 1), (39, 1), (55, 1)], 17⟩,
  -- 226 matrix[622] upper · Q9ProfileRows.mixed_one_hot(8) [equality, left ≤ right]
  ⟨[(256, 1), (257, 1), (258, 1), (259, 1), (260, 1), (261, 1), (262, 1), (263, 1), (264, 1), (265, 1)], 1⟩,
  -- 227 matrix[623] upper · Q9ProfileRows.mixed_chosen(false, 8) [equality, left ≤ right]
  ⟨[(8, 1), (256, -1), (257, -1), (258, -1), (259, -1), (260, -1), (261, -2), (262, -2), (263, -3), (264, -4), (265, -5)], 0⟩,
  -- 228 matrix[624] upper · Q9ProfileRows.mixed_chosen(true, 8) [equality, left ≤ right]
  ⟨[(24, 1), (256, -1), (257, -2), (258, -3), (259, -4), (260, -5), (261, -1), (262, -2), (263, -1), (264, -1), (265, -1)], 0⟩,
  -- 229 matrix[625] upper · Q9ProfileRows.mixed_opposite_cap(8)
  ⟨[(40, 1), (56, 1), (256, -15), (257, -14), (258, -13), (259, -11), (260, -9), (261, -14), (262, -13), (263, -13), (264, -11), (265, -9)], 0⟩,
  -- 230 matrix[626] upper · Q9ProfileRows.total_cap(9)
  ⟨[(9, 1), (25, 1), (41, 1), (57, 1)], 17⟩,
  -- 231 matrix[627] upper · Q9ProfileRows.exposed_joint_cap(false, 9)
  ⟨[(9, 2), (25, 2), (41, 1), (57, 1)], 29⟩,
  -- 232 matrix[629] upper · Q9ProfileRows.total_cap(10)
  ⟨[(10, 1), (26, 1), (42, 1), (58, 1)], 17⟩,
  -- 233 matrix[630] upper · Q9ProfileRows.exposed_joint_cap(false, 10)
  ⟨[(10, 2), (26, 2), (42, 1), (58, 1)], 29⟩,
  -- 234 matrix[633] upper · Q9ProfileRows.mixed_one_hot(11) [equality, left ≤ right]
  ⟨[(266, 1), (267, 1), (268, 1), (269, 1), (270, 1), (271, 1), (272, 1), (273, 1), (274, 1), (275, 1)], 1⟩,
  -- 235 matrix[634] upper · Q9ProfileRows.mixed_chosen(false, 11) [equality, left ≤ right]
  ⟨[(11, 1), (266, -1), (267, -1), (268, -1), (269, -1), (270, -1), (271, -2), (272, -2), (273, -3), (274, -4), (275, -5)], 0⟩,
  -- 236 matrix[635] upper · Q9ProfileRows.mixed_chosen(true, 11) [equality, left ≤ right]
  ⟨[(27, 1), (266, -1), (267, -2), (268, -3), (269, -4), (270, -5), (271, -1), (272, -2), (273, -1), (274, -1), (275, -1)], 0⟩,
  -- 237 matrix[636] upper · Q9ProfileRows.mixed_opposite_cap(11)
  ⟨[(43, 1), (59, 1), (266, -15), (267, -14), (268, -13), (269, -11), (270, -9), (271, -14), (272, -13), (273, -13), (274, -11), (275, -9)], 0⟩,
  -- 238 matrix[638] upper · Q9ProfileRows.mixed_one_hot(12) [equality, left ≤ right]
  ⟨[(276, 1), (277, 1), (278, 1), (279, 1), (280, 1), (281, 1), (282, 1), (283, 1), (284, 1), (285, 1)], 1⟩,
  -- 239 matrix[639] upper · Q9ProfileRows.mixed_chosen(false, 12) [equality, left ≤ right]
  ⟨[(12, 1), (276, -1), (277, -1), (278, -1), (279, -1), (280, -1), (281, -2), (282, -2), (283, -3), (284, -4), (285, -5)], 0⟩,
  -- 240 matrix[640] upper · Q9ProfileRows.mixed_chosen(true, 12) [equality, left ≤ right]
  ⟨[(28, 1), (276, -1), (277, -2), (278, -3), (279, -4), (280, -5), (281, -1), (282, -2), (283, -1), (284, -1), (285, -1)], 0⟩,
  -- 241 matrix[641] upper · Q9ProfileRows.mixed_opposite_cap(12)
  ⟨[(44, 1), (60, 1), (276, -15), (277, -14), (278, -13), (279, -11), (280, -9), (281, -14), (282, -13), (283, -13), (284, -11), (285, -9)], 0⟩,
  -- 242 matrix[643] upper · Q9ProfileRows.mixed_one_hot(13) [equality, left ≤ right]
  ⟨[(286, 1), (287, 1), (288, 1), (289, 1), (290, 1), (291, 1), (292, 1), (293, 1), (294, 1), (295, 1)], 1⟩,
  -- 243 matrix[644] upper · Q9ProfileRows.mixed_chosen(false, 13) [equality, left ≤ right]
  ⟨[(13, 1), (286, -1), (287, -1), (288, -1), (289, -1), (290, -1), (291, -2), (292, -2), (293, -3), (294, -4), (295, -5)], 0⟩,
  -- 244 matrix[645] upper · Q9ProfileRows.mixed_chosen(true, 13) [equality, left ≤ right]
  ⟨[(29, 1), (286, -1), (287, -2), (288, -3), (289, -4), (290, -5), (291, -1), (292, -2), (293, -1), (294, -1), (295, -1)], 0⟩,
  -- 245 matrix[646] upper · Q9ProfileRows.mixed_opposite_cap(13)
  ⟨[(45, 1), (61, 1), (286, -15), (287, -14), (288, -13), (289, -11), (290, -9), (291, -14), (292, -13), (293, -13), (294, -11), (295, -9)], 0⟩,
  -- 246 matrix[648] upper · Q9ProfileRows.mixed_one_hot(14) [equality, left ≤ right]
  ⟨[(296, 1), (297, 1), (298, 1), (299, 1), (300, 1), (301, 1), (302, 1), (303, 1), (304, 1), (305, 1)], 1⟩,
  -- 247 matrix[649] upper · Q9ProfileRows.mixed_chosen(false, 14) [equality, left ≤ right]
  ⟨[(14, 1), (296, -1), (297, -1), (298, -1), (299, -1), (300, -1), (301, -2), (302, -2), (303, -3), (304, -4), (305, -5)], 0⟩,
  -- 248 matrix[650] upper · Q9ProfileRows.mixed_chosen(true, 14) [equality, left ≤ right]
  ⟨[(30, 1), (296, -1), (297, -2), (298, -3), (299, -4), (300, -5), (301, -1), (302, -2), (303, -1), (304, -1), (305, -1)], 0⟩,
  -- 249 matrix[651] upper · Q9ProfileRows.mixed_opposite_cap(14)
  ⟨[(46, 1), (62, 1), (296, -15), (297, -14), (298, -13), (299, -11), (300, -9), (301, -14), (302, -13), (303, -13), (304, -11), (305, -9)], 0⟩,
  -- 250 matrix[652] upper · Q9ProfileRows.total_cap(15)
  ⟨[(15, 1), (31, 1), (47, 1), (63, 1)], 17⟩,
  -- 251 matrix[655] upper · Q9ProfileRows.exposure_link(false, 0, 3)
  ⟨[(260, 1), (306, -1)], 0⟩,
  -- 252 matrix[656] upper · Q9ProfileRows.exposure_cap(false, 0)
  ⟨[(0, 1), (306, 6)], 14⟩,
  -- 253 matrix[661] upper · Q9ProfileRows.exposure_link(false, 2, 2)
  ⟨[(250, 1), (308, -1)], 0⟩,
  -- 254 matrix[662] upper · Q9ProfileRows.exposure_cap(false, 2)
  ⟨[(2, 1), (308, 6)], 14⟩,
  -- 255 matrix[663] upper · Q9ProfileRows.exposure_link(false, 4, 3)
  ⟨[(280, 1), (309, -1)], 0⟩,
  -- 256 matrix[664] upper · Q9ProfileRows.exposure_link(false, 4, 0)
  ⟨[(240, 1), (309, -1)], 0⟩,
  -- 257 matrix[665] upper · Q9ProfileRows.exposure_link(false, 4, 1)
  ⟨[(250, 1), (309, -1)], 0⟩,
  -- 258 matrix[666] upper · Q9ProfileRows.exposure_cap(false, 4)
  ⟨[(4, 1), (309, 6)], 14⟩,
  -- 259 matrix[668] upper · Q9ProfileRows.exposure_link(false, 9, 1)
  ⟨[(270, 1), (310, -1)], 0⟩,
  -- 260 matrix[669] upper · Q9ProfileRows.exposure_link(false, 9, 2)
  ⟨[(290, 1), (310, -1)], 0⟩,
  -- 261 matrix[670] upper · Q9ProfileRows.exposure_cap(false, 9)
  ⟨[(9, 1), (310, 6)], 14⟩,
  -- 262 matrix[672] upper · Q9ProfileRows.exposure_link(false, 10, 0)
  ⟨[(270, 1), (311, -1)], 0⟩,
  -- 263 matrix[673] upper · Q9ProfileRows.exposure_link(false, 10, 2)
  ⟨[(300, 1), (311, -1)], 0⟩,
  -- 264 matrix[674] upper · Q9ProfileRows.exposure_cap(false, 10)
  ⟨[(10, 1), (311, 6)], 14⟩,
  -- 265 matrix[675] upper · Q9ProfileRows.exposure_link(true, 15, 2)
  ⟨[(275, 1), (312, -1)], 0⟩,
  -- 266 matrix[676] upper · Q9ProfileRows.exposure_link(true, 15, 1)
  ⟨[(295, 1), (312, -1)], 0⟩,
  -- 267 matrix[677] upper · Q9ProfileRows.exposure_link(true, 15, 0)
  ⟨[(305, 1), (312, -1)], 0⟩,
  -- 268 matrix[678] upper · Q9ProfileRows.exposure_cap(true, 15)
  ⟨[(31, 1), (312, 6)], 14⟩,
  -- 269 matrix[679] upper · Q9ProfileRows.exposure_link(true, 7, 2)
  ⟨[(235, 1), (313, -1)], 0⟩,
  -- 270 matrix[682] upper · Q9ProfileRows.exposure_cap(true, 7)
  ⟨[(23, 1), (313, 6)], 14⟩,
  -- 271 matrix[690] upper · Q9ProfileRows.midpoint_caps.1(9, 15, 13, 2, 1)
  ⟨[(9, 1), (31, 1), (45, 1), (61, 1)], 32⟩,
  -- 272 matrix[694] upper · Q9ProfileRows.midpoint_caps.2(1, 7, 5, 2, 1)
  ⟨[(1, 2), (5, 2), (7, 2), (17, 2), (21, 2), (23, 2), (33, 1), (37, 1), (39, 1), (49, 1), (53, 1), (55, 1)], 76⟩,
  -- 273 matrix[696] upper · Q9ProfileRows.midpoint_caps.2(2, 7, 6, 2, 0)
  ⟨[(2, 2), (6, 2), (7, 2), (18, 2), (22, 2), (23, 2), (34, 1), (38, 1), (39, 1), (50, 1), (54, 1), (55, 1)], 76⟩,
  -- 274 matrix[697] upper · Q9ProfileRows.midpoint_caps.2(4, 7, 5, 0, 1)
  ⟨[(4, 2), (5, 2), (7, 2), (20, 2), (21, 2), (23, 2), (36, 1), (37, 1), (39, 1), (52, 1), (53, 1), (55, 1)], 76⟩,
  -- 275 matrix[698] upper · Q9ProfileRows.midpoint_caps.2(4, 7, 6, 1, 0)
  ⟨[(4, 2), (6, 2), (7, 2), (20, 2), (22, 2), (23, 2), (36, 1), (38, 1), (39, 1), (52, 1), (54, 1), (55, 1)], 76⟩,
  -- 276 matrix[699] upper · Q9ProfileRows.midpoint_caps.2(9, 15, 11, 1, 2)
  ⟨[(9, 2), (11, 2), (15, 2), (25, 2), (27, 2), (31, 2), (41, 1), (43, 1), (47, 1), (57, 1), (59, 1), (63, 1)], 76⟩,
  -- 277 matrix[700] upper · Q9ProfileRows.midpoint_caps.2(9, 15, 13, 2, 1)
  ⟨[(9, 2), (13, 2), (15, 2), (25, 2), (29, 2), (31, 2), (41, 1), (45, 1), (47, 1), (57, 1), (61, 1), (63, 1)], 76⟩,
  -- 278 matrix[701] upper · Q9ProfileRows.midpoint_caps.2(10, 15, 11, 0, 2)
  ⟨[(10, 2), (11, 2), (15, 2), (26, 2), (27, 2), (31, 2), (42, 1), (43, 1), (47, 1), (58, 1), (59, 1), (63, 1)], 76⟩,
  -- 279 matrix[702] upper · Q9ProfileRows.midpoint_caps.2(10, 15, 14, 2, 0)
  ⟨[(10, 2), (14, 2), (15, 2), (26, 2), (30, 2), (31, 2), (42, 1), (46, 1), (47, 1), (58, 1), (62, 1), (63, 1)], 76⟩,
  -- 280 matrix[715] upper · Q9ProfileRows.edge_overlap(false, 1, 0)
  ⟨[(1, 1), (32, 1), (100, -1)], 16⟩,
  -- 281 matrix[730] upper · Q9ProfileRows.edge_overlap(false, 2, 1)
  ⟨[(2, 1), (32, 1), (105, -1)], 16⟩,
  -- 282 matrix[757] upper · Q9ProfileRows.edge_overlap(false, 4, 2)
  ⟨[(4, 1), (32, 1), (114, -1)], 16⟩,
  -- 283 matrix[811] upper · Q9ProfileRows.edge_overlap(false, 9, 0)
  ⟨[(9, 1), (40, 1), (132, -1)], 16⟩,
  -- 284 matrix[816] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 9, 1)
  ⟨[(9, 1), (59, 1)], 16⟩,
  -- 285 matrix[819] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 9, 2)
  ⟨[(9, 1), (61, 1)], 16⟩,
  -- 286 matrix[820] upper · Q9ProfileRows.edge_overlap(false, 9, 3)
  ⟨[(9, 1), (33, 1), (135, -1)], 16⟩,
  -- 287 matrix[825] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 10, 0)
  ⟨[(10, 1), (59, 1)], 16⟩,
  -- 288 matrix[826] upper · Q9ProfileRows.edge_overlap(false, 10, 1)
  ⟨[(10, 1), (40, 1), (137, -1)], 16⟩,
  -- 289 matrix[831] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 10, 2)
  ⟨[(10, 1), (62, 1)], 16⟩,
  -- 290 matrix[832] upper · Q9ProfileRows.edge_overlap(false, 10, 3)
  ⟨[(10, 1), (34, 1), (139, -1)], 16⟩,
  -- 291 matrix[895] upper · Q9ProfileRows.mixed_free_selector(false, 3)
  ⟨[(3, -3), (67, 1), (235, 3)], 0⟩,
  -- 292 matrix[898] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 3)
  ⟨[(35, 2), (67, -1), (235, 32)], 32⟩,
  -- 293 matrix[899] upper · Q9ProfileRows.mixed_free_selector(false, 5)
  ⟨[(5, -3), (69, 1), (245, 3)], 0⟩,
  -- 294 matrix[902] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 5)
  ⟨[(37, 2), (69, -1), (245, 32)], 32⟩,
  -- 295 matrix[903] upper · Q9ProfileRows.mixed_free_selector(false, 6)
  ⟨[(6, -3), (70, 1), (255, 3)], 0⟩,
  -- 296 matrix[906] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 6)
  ⟨[(38, 2), (70, -1), (255, 32)], 32⟩,
  -- 297 matrix[907] upper · Q9ProfileRows.mixed_free_selector(false, 8)
  ⟨[(8, -3), (72, 1), (265, 3)], 0⟩,
  -- 298 matrix[910] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 8)
  ⟨[(40, 2), (72, -1), (265, 32)], 32⟩,
  -- 299 matrix[911] upper · Q9ProfileRows.mixed_free_selector(false, 11)
  ⟨[(11, -3), (75, 1), (275, 3)], 0⟩,
  -- 300 matrix[914] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 11)
  ⟨[(43, 2), (75, -1), (275, 32)], 32⟩,
  -- 301 matrix[915] upper · Q9ProfileRows.mixed_free_selector(false, 12)
  ⟨[(12, -3), (76, 1), (285, 3)], 0⟩,
  -- 302 matrix[919] upper · Q9ProfileRows.mixed_free_selector(false, 13)
  ⟨[(13, -3), (77, 1), (295, 3)], 0⟩,
  -- 303 matrix[922] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 13)
  ⟨[(45, 2), (77, -1), (295, 32)], 32⟩,
  -- 304 matrix[923] upper · Q9ProfileRows.mixed_free_selector(false, 14)
  ⟨[(14, -3), (78, 1), (305, 3)], 0⟩,
  -- 305 matrix[924] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 14)
  ⟨[(62, 1), (296, -9), (297, -9), (298, -9), (299, -9), (300, -9), (301, -8), (302, -8), (303, -7), (304, -3), (305, -3)], 0⟩,
  -- 306 matrix[926] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 14)
  ⟨[(46, 2), (78, -1), (305, 32)], 32⟩,
  -- 307 matrix[928] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.1(false, 0, 3)
  ⟨[(0, 5), (64, 1)], 74⟩,
  -- 308 matrix[1028] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 7, 0)
  ⟨[(23, 1), (38, 1)], 16⟩,
  -- 309 matrix[1031] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 7, 1)
  ⟨[(23, 1), (37, 1)], 16⟩,
  -- 310 matrix[1034] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 7, 2)
  ⟨[(23, 1), (35, 1)], 16⟩,
  -- 311 matrix[1124] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 15, 0)
  ⟨[(31, 1), (46, 1)], 16⟩,
  -- 312 matrix[1127] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 15, 1)
  ⟨[(31, 1), (45, 1)], 16⟩,
  -- 313 matrix[1130] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 15, 2)
  ⟨[(31, 1), (43, 1)], 16⟩,
  -- 314 matrix[1134] upper · Q9ProfileRows.mixed_free_selector(true, 3)
  ⟨[(19, -3), (83, 1), (230, 3)], 0⟩,
  -- 315 matrix[1135] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 3)
  ⟨[(35, 1), (226, -9), (227, -8), (228, -7), (229, -3), (230, -3), (231, -9), (232, -8), (233, -9), (234, -9), (235, -9)], 0⟩,
  -- 316 matrix[1139] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 5)
  ⟨[(37, 1), (236, -9), (237, -8), (238, -7), (239, -3), (240, -3), (241, -9), (242, -8), (243, -9), (244, -9), (245, -9)], 0⟩,
  -- 317 matrix[1143] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 6)
  ⟨[(38, 1), (246, -9), (247, -8), (248, -7), (249, -3), (250, -3), (251, -9), (252, -8), (253, -9), (254, -9), (255, -9)], 0⟩,
  -- 318 matrix[1147] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 8)
  ⟨[(40, 1), (256, -9), (257, -8), (258, -7), (259, -3), (260, -3), (261, -9), (262, -8), (263, -9), (264, -9), (265, -9)], 0⟩,
  -- 319 matrix[1150] upper · Q9ProfileRows.mixed_free_selector(true, 11)
  ⟨[(27, -3), (91, 1), (270, 3)], 0⟩,
  -- 320 matrix[1151] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 11)
  ⟨[(43, 1), (266, -9), (267, -8), (268, -7), (269, -3), (270, -3), (271, -9), (272, -8), (273, -9), (274, -9), (275, -9)], 0⟩,
  -- 321 matrix[1153] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 11)
  ⟨[(59, 2), (91, -1), (270, 32)], 32⟩,
  -- 322 matrix[1155] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 12)
  ⟨[(44, 1), (276, -9), (277, -8), (278, -7), (279, -3), (280, -3), (281, -9), (282, -8), (283, -9), (284, -9), (285, -9)], 0⟩,
  -- 323 matrix[1159] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 13)
  ⟨[(45, 1), (286, -9), (287, -8), (288, -7), (289, -3), (290, -3), (291, -9), (292, -8), (293, -9), (294, -9), (295, -9)], 0⟩,
  -- 324 matrix[1161] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 13)
  ⟨[(61, 2), (93, -1), (290, 32)], 32⟩,
  -- 325 matrix[1163] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 14)
  ⟨[(46, 1), (296, -9), (297, -8), (298, -7), (299, -3), (300, -3), (301, -9), (302, -8), (303, -9), (304, -9), (305, -9)], 0⟩,
  -- 326 matrix[1165] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 14)
  ⟨[(62, 2), (94, -1), (300, 32)], 32⟩,
  -- 327 root lower column 47 · Q9ProfileRows.eval_nonneg for .opposite false 15
  ⟨[(47, -1)], 0⟩,
  -- 328 root lower column 48 · Q9ProfileRows.eval_nonneg for .opposite true 0
  ⟨[(48, -1)], 0⟩,
  -- 329 root lower column 49 · Q9ProfileRows.eval_nonneg for .opposite true 1
  ⟨[(49, -1)], 0⟩,
  -- 330 root lower column 50 · Q9ProfileRows.eval_nonneg for .opposite true 2
  ⟨[(50, -1)], 0⟩,
  -- 331 root lower column 52 · Q9ProfileRows.eval_nonneg for .opposite true 4
  ⟨[(52, -1)], 0⟩,
  -- 332 root lower column 57 · Q9ProfileRows.eval_nonneg for .opposite true 9
  ⟨[(57, -1)], 0⟩,
  -- 333 root lower column 58 · Q9ProfileRows.eval_nonneg for .opposite true 10
  ⟨[(58, -1)], 0⟩,
  -- 334 root lower column 81 · Q9ProfileRows.eval_nonneg for .free true 1
  ⟨[(81, -1)], 0⟩,
  -- 335 root lower column 82 · Q9ProfileRows.eval_nonneg for .free true 2
  ⟨[(82, -1)], 0⟩,
  -- 336 root lower column 84 · Q9ProfileRows.eval_nonneg for .free true 4
  ⟨[(84, -1)], 0⟩,
  -- 337 root lower column 90 · Q9ProfileRows.eval_nonneg for .free true 10
  ⟨[(90, -1)], 0⟩,
  -- 338 root lower column 100 · Q9ProfileRows.eval_nonneg for .edge false 1 0
  ⟨[(100, -1)], 0⟩,
  -- 339 root lower column 105 · Q9ProfileRows.eval_nonneg for .edge false 2 1
  ⟨[(105, -1)], 0⟩,
  -- 340 root lower column 108 · Q9ProfileRows.eval_nonneg for .edge false 3 0
  ⟨[(108, -1)], 0⟩,
  -- 341 root lower column 109 · Q9ProfileRows.eval_nonneg for .edge false 3 1
  ⟨[(109, -1)], 0⟩,
  -- 342 root lower column 111 · Q9ProfileRows.eval_nonneg for .edge false 3 3
  ⟨[(111, -1)], 0⟩,
  -- 343 root lower column 114 · Q9ProfileRows.eval_nonneg for .edge false 4 2
  ⟨[(114, -1)], 0⟩,
  -- 344 root lower column 116 · Q9ProfileRows.eval_nonneg for .edge false 5 0
  ⟨[(116, -1)], 0⟩,
  -- 345 root lower column 118 · Q9ProfileRows.eval_nonneg for .edge false 5 2
  ⟨[(118, -1)], 0⟩,
  -- 346 root lower column 121 · Q9ProfileRows.eval_nonneg for .edge false 6 1
  ⟨[(121, -1)], 0⟩,
  -- 347 root lower column 122 · Q9ProfileRows.eval_nonneg for .edge false 6 2
  ⟨[(122, -1)], 0⟩,
  -- 348 root lower column 124 · Q9ProfileRows.eval_nonneg for .edge false 7 0
  ⟨[(124, -1)], 0⟩,
  -- 349 root lower column 125 · Q9ProfileRows.eval_nonneg for .edge false 7 1
  ⟨[(125, -1)], 0⟩,
  -- 350 root lower column 126 · Q9ProfileRows.eval_nonneg for .edge false 7 2
  ⟨[(126, -1)], 0⟩,
  -- 351 root lower column 127 · Q9ProfileRows.eval_nonneg for .edge false 7 3
  ⟨[(127, -1)], 0⟩,
  -- 352 root lower column 128 · Q9ProfileRows.eval_nonneg for .edge false 8 0
  ⟨[(128, -1)], 0⟩,
  -- 353 root lower column 129 · Q9ProfileRows.eval_nonneg for .edge false 8 1
  ⟨[(129, -1)], 0⟩,
  -- 354 root lower column 131 · Q9ProfileRows.eval_nonneg for .edge false 8 3
  ⟨[(131, -1)], 0⟩,
  -- 355 root lower column 132 · Q9ProfileRows.eval_nonneg for .edge false 9 0
  ⟨[(132, -1)], 0⟩,
  -- 356 root lower column 135 · Q9ProfileRows.eval_nonneg for .edge false 9 3
  ⟨[(135, -1)], 0⟩,
  -- 357 root lower column 139 · Q9ProfileRows.eval_nonneg for .edge false 10 3
  ⟨[(139, -1)], 0⟩,
  -- 358 root lower column 140 · Q9ProfileRows.eval_nonneg for .edge false 11 0
  ⟨[(140, -1)], 0⟩,
  -- 359 root lower column 141 · Q9ProfileRows.eval_nonneg for .edge false 11 1
  ⟨[(141, -1)], 0⟩,
  -- 360 root lower column 142 · Q9ProfileRows.eval_nonneg for .edge false 11 2
  ⟨[(142, -1)], 0⟩,
  -- 361 root lower column 143 · Q9ProfileRows.eval_nonneg for .edge false 11 3
  ⟨[(143, -1)], 0⟩,
  -- 362 root lower column 144 · Q9ProfileRows.eval_nonneg for .edge false 12 0
  ⟨[(144, -1)], 0⟩,
  -- 363 root lower column 145 · Q9ProfileRows.eval_nonneg for .edge false 12 1
  ⟨[(145, -1)], 0⟩,
  -- 364 root lower column 146 · Q9ProfileRows.eval_nonneg for .edge false 12 2
  ⟨[(146, -1)], 0⟩,
  -- 365 root lower column 147 · Q9ProfileRows.eval_nonneg for .edge false 12 3
  ⟨[(147, -1)], 0⟩,
  -- 366 root lower column 149 · Q9ProfileRows.eval_nonneg for .edge false 13 1
  ⟨[(149, -1)], 0⟩,
  -- 367 root lower column 150 · Q9ProfileRows.eval_nonneg for .edge false 13 2
  ⟨[(150, -1)], 0⟩,
  -- 368 root lower column 151 · Q9ProfileRows.eval_nonneg for .edge false 13 3
  ⟨[(151, -1)], 0⟩,
  -- 369 root lower column 152 · Q9ProfileRows.eval_nonneg for .edge false 14 0
  ⟨[(152, -1)], 0⟩,
  -- 370 root lower column 154 · Q9ProfileRows.eval_nonneg for .edge false 14 2
  ⟨[(154, -1)], 0⟩,
  -- 371 root lower column 155 · Q9ProfileRows.eval_nonneg for .edge false 14 3
  ⟨[(155, -1)], 0⟩,
  -- 372 root lower column 156 · Q9ProfileRows.eval_nonneg for .edge false 15 0
  ⟨[(156, -1)], 0⟩,
  -- 373 root lower column 157 · Q9ProfileRows.eval_nonneg for .edge false 15 1
  ⟨[(157, -1)], 0⟩,
  -- 374 root lower column 158 · Q9ProfileRows.eval_nonneg for .edge false 15 2
  ⟨[(158, -1)], 0⟩,
  -- 375 root lower column 159 · Q9ProfileRows.eval_nonneg for .edge false 15 3
  ⟨[(159, -1)], 0⟩,
  -- 376 root lower column 161 · Q9ProfileRows.eval_nonneg for .edge true 0 1
  ⟨[(161, -1)], 0⟩,
  -- 377 root lower column 165 · Q9ProfileRows.eval_nonneg for .edge true 1 1
  ⟨[(165, -1)], 0⟩,
  -- 378 root lower column 167 · Q9ProfileRows.eval_nonneg for .edge true 1 3
  ⟨[(167, -1)], 0⟩,
  -- 379 root lower column 169 · Q9ProfileRows.eval_nonneg for .edge true 2 1
  ⟨[(169, -1)], 0⟩,
  -- 380 root lower column 171 · Q9ProfileRows.eval_nonneg for .edge true 2 3
  ⟨[(171, -1)], 0⟩,
  -- 381 root lower column 172 · Q9ProfileRows.eval_nonneg for .edge true 3 0
  ⟨[(172, -1)], 0⟩,
  -- 382 root lower column 173 · Q9ProfileRows.eval_nonneg for .edge true 3 1
  ⟨[(173, -1)], 0⟩,
  -- 383 root lower column 174 · Q9ProfileRows.eval_nonneg for .edge true 3 2
  ⟨[(174, -1)], 0⟩,
  -- 384 root lower column 177 · Q9ProfileRows.eval_nonneg for .edge true 4 1
  ⟨[(177, -1)], 0⟩,
  -- 385 root lower column 179 · Q9ProfileRows.eval_nonneg for .edge true 4 3
  ⟨[(179, -1)], 0⟩,
  -- 386 root lower column 181 · Q9ProfileRows.eval_nonneg for .edge true 5 1
  ⟨[(181, -1)], 0⟩,
  -- 387 root lower column 183 · Q9ProfileRows.eval_nonneg for .edge true 5 3
  ⟨[(183, -1)], 0⟩,
  -- 388 root lower column 184 · Q9ProfileRows.eval_nonneg for .edge true 6 0
  ⟨[(184, -1)], 0⟩,
  -- 389 root lower column 185 · Q9ProfileRows.eval_nonneg for .edge true 6 1
  ⟨[(185, -1)], 0⟩,
  -- 390 root lower column 187 · Q9ProfileRows.eval_nonneg for .edge true 6 3
  ⟨[(187, -1)], 0⟩,
  -- 391 root lower column 192 · Q9ProfileRows.eval_nonneg for .edge true 8 0
  ⟨[(192, -1)], 0⟩,
  -- 392 root lower column 193 · Q9ProfileRows.eval_nonneg for .edge true 8 1
  ⟨[(193, -1)], 0⟩,
  -- 393 root lower column 195 · Q9ProfileRows.eval_nonneg for .edge true 8 3
  ⟨[(195, -1)], 0⟩,
  -- 394 root lower column 197 · Q9ProfileRows.eval_nonneg for .edge true 9 1
  ⟨[(197, -1)], 0⟩,
  -- 395 root lower column 198 · Q9ProfileRows.eval_nonneg for .edge true 9 2
  ⟨[(198, -1)], 0⟩,
  -- 396 root lower column 199 · Q9ProfileRows.eval_nonneg for .edge true 9 3
  ⟨[(199, -1)], 0⟩,
  -- 397 root lower column 200 · Q9ProfileRows.eval_nonneg for .edge true 10 0
  ⟨[(200, -1)], 0⟩,
  -- 398 root lower column 201 · Q9ProfileRows.eval_nonneg for .edge true 10 1
  ⟨[(201, -1)], 0⟩,
  -- 399 root lower column 202 · Q9ProfileRows.eval_nonneg for .edge true 10 2
  ⟨[(202, -1)], 0⟩,
  -- 400 root lower column 203 · Q9ProfileRows.eval_nonneg for .edge true 10 3
  ⟨[(203, -1)], 0⟩,
  -- 401 root lower column 204 · Q9ProfileRows.eval_nonneg for .edge true 11 0
  ⟨[(204, -1)], 0⟩,
  -- 402 root lower column 205 · Q9ProfileRows.eval_nonneg for .edge true 11 1
  ⟨[(205, -1)], 0⟩,
  -- 403 root lower column 206 · Q9ProfileRows.eval_nonneg for .edge true 11 2
  ⟨[(206, -1)], 0⟩,
  -- 404 root lower column 211 · Q9ProfileRows.eval_nonneg for .edge true 12 3
  ⟨[(211, -1)], 0⟩,
  -- 405 root lower column 213 · Q9ProfileRows.eval_nonneg for .edge true 13 1
  ⟨[(213, -1)], 0⟩,
  -- 406 root lower column 215 · Q9ProfileRows.eval_nonneg for .edge true 13 3
  ⟨[(215, -1)], 0⟩,
  -- 407 root lower column 216 · Q9ProfileRows.eval_nonneg for .edge true 14 0
  ⟨[(216, -1)], 0⟩,
  -- 408 root lower column 217 · Q9ProfileRows.eval_nonneg for .edge true 14 1
  ⟨[(217, -1)], 0⟩,
  -- 409 root lower column 219 · Q9ProfileRows.eval_nonneg for .edge true 14 3
  ⟨[(219, -1)], 0⟩,
  -- 410 root lower column 226 · Q9ProfileRows.eval_nonneg for .mix 3 1 1
  ⟨[(226, -1)], 0⟩,
  -- 411 root lower column 227 · Q9ProfileRows.eval_nonneg for .mix 3 1 2
  ⟨[(227, -1)], 0⟩,
  -- 412 root lower column 228 · Q9ProfileRows.eval_nonneg for .mix 3 1 3
  ⟨[(228, -1)], 0⟩,
  -- 413 root lower column 229 · Q9ProfileRows.eval_nonneg for .mix 3 1 4
  ⟨[(229, -1)], 0⟩,
  -- 414 root lower column 231 · Q9ProfileRows.eval_nonneg for .mix 3 2 1
  ⟨[(231, -1)], 0⟩,
  -- 415 root lower column 232 · Q9ProfileRows.eval_nonneg for .mix 3 2 2
  ⟨[(232, -1)], 0⟩,
  -- 416 root lower column 233 · Q9ProfileRows.eval_nonneg for .mix 3 3 1
  ⟨[(233, -1)], 0⟩,
  -- 417 root lower column 234 · Q9ProfileRows.eval_nonneg for .mix 3 4 1
  ⟨[(234, -1)], 0⟩,
  -- 418 root lower column 236 · Q9ProfileRows.eval_nonneg for .mix 5 1 1
  ⟨[(236, -1)], 0⟩,
  -- 419 root lower column 237 · Q9ProfileRows.eval_nonneg for .mix 5 1 2
  ⟨[(237, -1)], 0⟩,
  -- 420 root lower column 238 · Q9ProfileRows.eval_nonneg for .mix 5 1 3
  ⟨[(238, -1)], 0⟩,
  -- 421 root lower column 239 · Q9ProfileRows.eval_nonneg for .mix 5 1 4
  ⟨[(239, -1)], 0⟩,
  -- 422 root lower column 241 · Q9ProfileRows.eval_nonneg for .mix 5 2 1
  ⟨[(241, -1)], 0⟩,
  -- 423 root lower column 242 · Q9ProfileRows.eval_nonneg for .mix 5 2 2
  ⟨[(242, -1)], 0⟩,
  -- 424 root lower column 243 · Q9ProfileRows.eval_nonneg for .mix 5 3 1
  ⟨[(243, -1)], 0⟩,
  -- 425 root lower column 244 · Q9ProfileRows.eval_nonneg for .mix 5 4 1
  ⟨[(244, -1)], 0⟩,
  -- 426 root lower column 246 · Q9ProfileRows.eval_nonneg for .mix 6 1 1
  ⟨[(246, -1)], 0⟩,
  -- 427 root lower column 247 · Q9ProfileRows.eval_nonneg for .mix 6 1 2
  ⟨[(247, -1)], 0⟩,
  -- 428 root lower column 248 · Q9ProfileRows.eval_nonneg for .mix 6 1 3
  ⟨[(248, -1)], 0⟩,
  -- 429 root lower column 249 · Q9ProfileRows.eval_nonneg for .mix 6 1 4
  ⟨[(249, -1)], 0⟩,
  -- 430 root lower column 251 · Q9ProfileRows.eval_nonneg for .mix 6 2 1
  ⟨[(251, -1)], 0⟩,
  -- 431 root lower column 252 · Q9ProfileRows.eval_nonneg for .mix 6 2 2
  ⟨[(252, -1)], 0⟩,
  -- 432 root lower column 253 · Q9ProfileRows.eval_nonneg for .mix 6 3 1
  ⟨[(253, -1)], 0⟩,
  -- 433 root lower column 254 · Q9ProfileRows.eval_nonneg for .mix 6 4 1
  ⟨[(254, -1)], 0⟩,
  -- 434 root lower column 256 · Q9ProfileRows.eval_nonneg for .mix 8 1 1
  ⟨[(256, -1)], 0⟩,
  -- 435 root lower column 257 · Q9ProfileRows.eval_nonneg for .mix 8 1 2
  ⟨[(257, -1)], 0⟩,
  -- 436 root lower column 258 · Q9ProfileRows.eval_nonneg for .mix 8 1 3
  ⟨[(258, -1)], 0⟩,
  -- 437 root lower column 259 · Q9ProfileRows.eval_nonneg for .mix 8 1 4
  ⟨[(259, -1)], 0⟩,
  -- 438 root lower column 260 · Q9ProfileRows.eval_nonneg for .mix 8 1 5
  ⟨[(260, -1)], 0⟩,
  -- 439 root lower column 261 · Q9ProfileRows.eval_nonneg for .mix 8 2 1
  ⟨[(261, -1)], 0⟩,
  -- 440 root lower column 262 · Q9ProfileRows.eval_nonneg for .mix 8 2 2
  ⟨[(262, -1)], 0⟩,
  -- 441 root lower column 263 · Q9ProfileRows.eval_nonneg for .mix 8 3 1
  ⟨[(263, -1)], 0⟩,
  -- 442 root lower column 264 · Q9ProfileRows.eval_nonneg for .mix 8 4 1
  ⟨[(264, -1)], 0⟩,
  -- 443 root lower column 266 · Q9ProfileRows.eval_nonneg for .mix 11 1 1
  ⟨[(266, -1)], 0⟩,
  -- 444 root lower column 267 · Q9ProfileRows.eval_nonneg for .mix 11 1 2
  ⟨[(267, -1)], 0⟩,
  -- 445 root lower column 268 · Q9ProfileRows.eval_nonneg for .mix 11 1 3
  ⟨[(268, -1)], 0⟩,
  -- 446 root lower column 269 · Q9ProfileRows.eval_nonneg for .mix 11 1 4
  ⟨[(269, -1)], 0⟩,
  -- 447 root lower column 271 · Q9ProfileRows.eval_nonneg for .mix 11 2 1
  ⟨[(271, -1)], 0⟩,
  -- 448 root lower column 272 · Q9ProfileRows.eval_nonneg for .mix 11 2 2
  ⟨[(272, -1)], 0⟩,
  -- 449 root lower column 273 · Q9ProfileRows.eval_nonneg for .mix 11 3 1
  ⟨[(273, -1)], 0⟩,
  -- 450 root lower column 274 · Q9ProfileRows.eval_nonneg for .mix 11 4 1
  ⟨[(274, -1)], 0⟩,
  -- 451 root lower column 275 · Q9ProfileRows.eval_nonneg for .mix 11 5 1
  ⟨[(275, -1)], 0⟩,
  -- 452 root lower column 276 · Q9ProfileRows.eval_nonneg for .mix 12 1 1
  ⟨[(276, -1)], 0⟩,
  -- 453 root lower column 277 · Q9ProfileRows.eval_nonneg for .mix 12 1 2
  ⟨[(277, -1)], 0⟩,
  -- 454 root lower column 278 · Q9ProfileRows.eval_nonneg for .mix 12 1 3
  ⟨[(278, -1)], 0⟩,
  -- 455 root lower column 279 · Q9ProfileRows.eval_nonneg for .mix 12 1 4
  ⟨[(279, -1)], 0⟩,
  -- 456 root lower column 281 · Q9ProfileRows.eval_nonneg for .mix 12 2 1
  ⟨[(281, -1)], 0⟩,
  -- 457 root lower column 282 · Q9ProfileRows.eval_nonneg for .mix 12 2 2
  ⟨[(282, -1)], 0⟩,
  -- 458 root lower column 283 · Q9ProfileRows.eval_nonneg for .mix 12 3 1
  ⟨[(283, -1)], 0⟩,
  -- 459 root lower column 284 · Q9ProfileRows.eval_nonneg for .mix 12 4 1
  ⟨[(284, -1)], 0⟩,
  -- 460 root lower column 286 · Q9ProfileRows.eval_nonneg for .mix 13 1 1
  ⟨[(286, -1)], 0⟩,
  -- 461 root lower column 287 · Q9ProfileRows.eval_nonneg for .mix 13 1 2
  ⟨[(287, -1)], 0⟩,
  -- 462 root lower column 288 · Q9ProfileRows.eval_nonneg for .mix 13 1 3
  ⟨[(288, -1)], 0⟩,
  -- 463 root lower column 289 · Q9ProfileRows.eval_nonneg for .mix 13 1 4
  ⟨[(289, -1)], 0⟩,
  -- 464 root lower column 291 · Q9ProfileRows.eval_nonneg for .mix 13 2 1
  ⟨[(291, -1)], 0⟩,
  -- 465 root lower column 292 · Q9ProfileRows.eval_nonneg for .mix 13 2 2
  ⟨[(292, -1)], 0⟩,
  -- 466 root lower column 293 · Q9ProfileRows.eval_nonneg for .mix 13 3 1
  ⟨[(293, -1)], 0⟩,
  -- 467 root lower column 294 · Q9ProfileRows.eval_nonneg for .mix 13 4 1
  ⟨[(294, -1)], 0⟩,
  -- 468 root lower column 296 · Q9ProfileRows.eval_nonneg for .mix 14 1 1
  ⟨[(296, -1)], 0⟩,
  -- 469 root lower column 297 · Q9ProfileRows.eval_nonneg for .mix 14 1 2
  ⟨[(297, -1)], 0⟩,
  -- 470 root lower column 298 · Q9ProfileRows.eval_nonneg for .mix 14 1 3
  ⟨[(298, -1)], 0⟩,
  -- 471 root lower column 299 · Q9ProfileRows.eval_nonneg for .mix 14 1 4
  ⟨[(299, -1)], 0⟩,
  -- 472 root lower column 301 · Q9ProfileRows.eval_nonneg for .mix 14 2 1
  ⟨[(301, -1)], 0⟩,
  -- 473 root lower column 302 · Q9ProfileRows.eval_nonneg for .mix 14 2 2
  ⟨[(302, -1)], 0⟩,
  -- 474 root lower column 303 · Q9ProfileRows.eval_nonneg for .mix 14 3 1
  ⟨[(303, -1)], 0⟩,
  -- 475 root lower column 304 · Q9ProfileRows.eval_nonneg for .mix 14 4 1
  ⟨[(304, -1)], 0⟩,
  -- 476 root upper column 7 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 7
  ⟨[(7, 1)], 0⟩,
  -- 477 root upper column 15 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 15
  ⟨[(15, 1)], 0⟩,
  -- 478 root upper column 16 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 0
  ⟨[(16, 1)], 0⟩,
  -- 479 root upper column 17 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 1
  ⟨[(17, 1)], 0⟩,
  -- 480 root upper column 18 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 2
  ⟨[(18, 1)], 0⟩,
  -- 481 root upper column 20 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 4
  ⟨[(20, 1)], 0⟩,
  -- 482 root upper column 25 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 9
  ⟨[(25, 1)], 0⟩,
  -- 483 root upper column 26 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 10
  ⟨[(26, 1)], 0⟩,
  -- 484 root upper column 27 · Q9ProfileRows.chosen_upper_mixed for .chosen true 11
  ⟨[(27, 1)], 5⟩,
  -- 485 root upper column 29 · Q9ProfileRows.chosen_upper_mixed for .chosen true 13
  ⟨[(29, 1)], 5⟩,
  -- 486 root upper column 289 · Q9ProfileRows.mix_upper for .mix 13 1 4
  ⟨[(289, 1)], 1⟩
]

private def node10 : Refutation 314 :=
  (.combination [
    (0, 12850356), (1, 6411801), (3, 6411801), (4, 7557156), (6, 7276680), (7, 14086128),
    (8, 6936276), (9, 6936276), (10, 3592662), (11, 57843), (12, 57843), (14, 57843),
    (17, 680430), (19, 580311), (20, 680430), (21, 738273), (25, 680430), (26, 738273),
    (27, 680430), (29, 680430), (30, 738273), (31, 680430), (36, 57843), (38, 57843),
    (44, 57843), (48, 680430), (49, 57843), (53, 680430), (54, 738273), (56, 680430),
    (58, 42276), (59, 100119), (63, 42276), (64, 100119), (67, 680430), (70, 42276),
    (71, 100119), (73, 680430), (77, 42276), (79, 580311), (80, 695997), (81, 638154),
    (82, 695997), (83, 638154), (85, 695997), (86, 638154), (88, 284653), (89, 226810),
    (90, 411344), (91, 411344), (93, 9024267), (94, 84396), (96, 1234032), (97, 647235),
    (99, 1523718), (101, 864504), (102, 864504), (103, 2098536), (104, 1511739), (105, 469803),
    (106, 1918419), (111, 369528), (112, 1922598), (113, 1523718), (117, 2509395), (120, 1815138),
    (122, 1275363), (124, 1275363), (127, 659214), (131, 574818), (132, 279441), (139, 1234032),
    (141, 1523718), (143, 291420), (146, 291420), (148, 355815), (149, 1232298), (151, 942612),
    (152, 942612), (153, 2468064), (154, 1589847), (155, 3741693), (157, 864504), (158, 864504),
    (161, 2098536), (162, 1511739), (163, 3047436), (169, 369528), (170, 1922598), (171, 1523718),
    (176, 2509395), (178, 1815138), (179, 1275363), (181, 1275363), (184, 659214), (187, 659214),
    (188, 574818), (190, 279441), (199, 1893246), (201, 1523718), (202, 291420), (205, 291420),
    (207, 1015029), (209, 1232298), (210, 942612), (211, 942612), (212, 2468064), (213, 1589847),
    (214, 3741693), (215, 30730974), (216, 4330935), (218, 4167360), (219, 4167360), (220, 86484354),
    (221, 6936276), (222, 12850356), (224, 1761799), (226, 35969148), (227, 3761319), (228, 5675781),
    (230, 58714518), (231, 5341313), (232, 8130035), (233, 793954), (234, 353743), (235, 78562602),
    (236, 6809448), (237, 9478191), (238, 2677908), (239, 2620908), (241, 2252898), (243, 69889929),
    (244, 8850738), (245, 12850356), (247, 72081303), (248, 9024267), (249, 11856168), (251, 32775567),
    (252, 6480045), (253, 6480045), (254, 34122), (255, 36696150), (256, 5744025), (257, 7633314),
    (258, 38079), (260, 3384306), (261, 564051), (264, 1258404), (267, 209734), (280, 368010),
    (281, 363813), (282, 363813), (283, 1310430), (284, 520433), (286, 1272111), (288, 1640121),
    (291, 1476546), (295, 1276308), (299, 1276308), (308, 680430), (317, 55314), (318, 642111),
    (319, 28285), (321, 3957), (324, 5098766), (325, 1276308), (326, 1859148), (327, 1215111),
    (329, 3212589), (331, 1678200), (337, 1283499), (338, 824523), (339, 1702740), (341, 186369),
    (342, 1064586), (345, 659214), (349, 680430), (350, 680430), (354, 1476546), (356, 1476546),
    (357, 680430), (358, 680430), (359, 1476546), (360, 1091774), (363, 1276308), (369, 411344),
    (370, 595878), (373, 1476546), (374, 1276308), (375, 411344), (376, 1476546), (377, 1276308),
    (378, 411344), (379, 1476546), (380, 1276308), (383, 384772), (384, 184534), (388, 217269),
    (390, 41331), (391, 628128), (392, 694257), (395, 295377), (407, 217269), (410, 41331),
    (411, 628128), (412, 694257), (413, 659214), (414, 295377), (419, 20808828), (420, 13057238),
    (421, 5305648), (422, 12850356), (423, 13872552), (424, 6120962), (425, 6936276), (427, 15045276),
    (428, 10645803), (429, 6246330), (430, 5675781), (431, 11283957), (432, 6884484), (433, 7522638),
    (434, 3761319), (435, 16601528), (436, 11124595), (437, 5647662), (438, 6542127), (439, 12054169),
    (440, 6577236), (441, 7506810), (442, 3753405), (443, 11170344), (444, 5585172), (446, 738069),
    (448, 7038804), (449, 1453632), (450, 2907264), (451, 1453632), (452, 19275534), (453, 9637767),
    (456, 10424796), (457, 787029), (458, 1574058), (461, 36097068), (462, 25919100), (463, 15741132),
    (464, 10597764), (465, 27072801), (466, 16894833), (467, 18048534), (468, 9024267), (469, 19303647),
    (470, 12857724), (471, 6411801), (473, 12857724), (474, 6411801), (475, 6411801), (477, 22747626),
    (478, 15152391), (479, 7557156), (481, 17041680), (482, 9446445), (483, 11335734), (484, 5667867),
    (485, 3680374), (486, 2788459), (487, 2569623), (488, 7575597), (489, 8453814), (490, 6432643),
    (491, 7674981), (492, 7815660)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node10_checked : check (⟨[(270, 1)], 0⟩ :: ⟨[(290, 1)], 0⟩ :: ⟨[(224, 1)], 30⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(300, 1)], 0⟩ :: ⟨[(224, 1)], 31⟩ :: ⟨[(274, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: rows) node10 = true :=
  by decide +kernel

private def node11 : Refutation 314 :=
  (.combination [
    (0, 407270727), (1, 33771720), (3, 25351632), (4, 28061040), (6, 23368068), (7, 46736136),
    (8, 2874840), (9, 17454216), (10, 7236228), (11, 220396), (12, 220396), (14, 220396),
    (19, 3784480), (20, 1592800), (21, 1813196), (25, 1592800), (26, 1813196), (27, 1372404),
    (29, 1592800), (30, 1813196), (31, 1372404), (35, 220396), (36, 440792), (39, 1372404),
    (40, 1592800), (45, 1372404), (46, 1592800), (48, 1372404), (50, 1372404), (51, 1592800),
    (53, 1372404), (55, 220396), (57, 2412076), (60, 2191680), (62, 2412076), (65, 2191680),
    (69, 2412076), (72, 2191680), (76, 2412076), (79, 2191680), (80, 2632472), (81, 2412076),
    (82, 2632472), (83, 2412076), (85, 2632472), (86, 2412076), (88, 2191680), (89, 1971284),
    (90, 440792), (91, 440792), (93, 21377910), (94, 1922430), (96, 481068), (98, 682530),
    (99, 2130066), (101, 575070), (102, 575070), (103, 962136), (106, 2679717), (107, 1537206),
    (109, 94002), (110, 94002), (113, 1717581), (114, 776532), (117, 481068), (120, 2341884),
    (121, 1644666), (123, 776532), (125, 1257600), (128, 25419), (129, 25419), (133, 1580415),
    (134, 1570599), (136, 506487), (137, 506487), (139, 962136), (141, 2542551), (142, 2532735),
    (143, 211818), (146, 211818), (149, 1918248), (150, 2015892), (151, 2906598), (152, 2906598),
    (153, 3599484), (154, 1717581), (155, 5036664), (156, 962136), (159, 962136), (160, 201462),
    (164, 2713110), (165, 682530), (168, 682530), (169, 760674), (171, 3473784), (172, 1644666),
    (175, 1644666), (178, 2713110), (180, 776532), (182, 2125734), (184, 1545180), (187, 1545180),
    (188, 962136), (193, 1547022), (194, 2026248), (197, 2026248), (201, 786348), (202, 2227710),
    (205, 2227710), (209, 1547022), (210, 2906598), (211, 2906598), (212, 5615376), (213, 4250316),
    (214, 4260132), (215, 71829624), (216, 12196336), (217, 239740), (218, 12675816), (219, 12675816),
    (220, 193427214), (221, 16793028), (222, 21377910), (223, 6959094), (224, 12014628), (226, 189836532),
    (227, 13337004), (228, 22391184), (229, 5159472), (230, 198845928), (231, 13337004), (232, 24029256),
    (233, 4886460), (234, 10642224), (235, 152383956), (236, 24807660), (237, 24465780), (238, 583044),
    (239, 661188), (241, 661188), (243, 99567864), (244, 24690444), (245, 16901088), (246, 661188),
    (247, 153733746), (248, 25351632), (249, 26975586), (251, 128863182), (252, 25351632), (253, 27456654),
    (255, 145287876), (256, 25351632), (257, 28061040), (259, 10642224), (264, 6495816), (267, 1082636),
    (268, 143611524), (270, 23935254), (271, 144175536), (273, 24029256), (276, 12095352), (277, 2015892),
    (291, 239740), (294, 94002), (306, 39072), (307, 39072), (314, 854676), (318, 819036),
    (319, 1196856), (323, 776532), (324, 3147462), (325, 6036120), (326, 7128168), (328, 3148953),
    (330, 3925485), (336, 9319848), (337, 7208021), (338, 6966693), (339, 7577538), (340, 6374088),
    (349, 1372404), (350, 1372404), (351, 1372404), (352, 201052), (354, 440792), (356, 440792),
    (357, 1372404), (358, 1372404), (359, 440792), (360, 1813196), (363, 8009752), (365, 8009752),
    (366, 8009752), (369, 440792), (370, 6637348), (373, 440792), (374, 8009752), (375, 440792),
    (376, 440792), (377, 8009752), (378, 440792), (379, 440792), (380, 8009752), (384, 6196556),
    (385, 107460), (386, 588528), (388, 1257600), (393, 445293), (395, 3082641), (397, 2637348),
    (398, 919767), (402, 1537206), (403, 2141592), (405, 776532), (406, 1940130), (407, 1365060),
    (409, 1644666), (412, 776532), (413, 1570599), (414, 5615376), (415, 2532735), (416, 4653240),
    (417, 1365060), (418, 2015892), (419, 22542708), (420, 11271354), (422, 5130126), (423, 12708774),
    (424, 1437420), (425, 2874840), (427, 22391184), (428, 11195592), (430, 12072240), (431, 14213652),
    (432, 3018060), (433, 6036120), (434, 3018060), (435, 24029256), (436, 12014628), (438, 14256336),
    (439, 15578712), (440, 3564084), (441, 7128168), (442, 3564084), (443, 94364856), (444, 70482120),
    (445, 46599384), (446, 23299692), (448, 70140240), (449, 46257504), (450, 45915624), (451, 22274052),
    (452, 48058512), (453, 31818612), (454, 15578712), (456, 24029256), (457, 7789356), (461, 101406528),
    (462, 74430942), (463, 47455356), (464, 20479770), (465, 76054896), (466, 49079310), (467, 50703264),
    (468, 25351632), (469, 76054896), (470, 48598242), (471, 21141588), (473, 50703264), (474, 23246610),
    (475, 25351632), (477, 84183120), (478, 56122080), (479, 28061040), (481, 59686164), (482, 31625124),
    (483, 35189208), (484, 13256280), (485, 6811992), (486, 14268616), (487, 8514090), (488, 10914201),
    (489, 13169712), (490, 10857624), (491, 26998770), (492, 28363830), (493, 13923681), (495, 6315066)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node11_checked : check (⟨[(270, -1)], -1⟩ :: ⟨[(290, 1)], 0⟩ :: ⟨[(224, 1)], 30⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(300, 1)], 0⟩ :: ⟨[(224, 1)], 31⟩ :: ⟨[(274, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: rows) node11 = true :=
  by decide +kernel

private def node9 : Refutation 314 :=
  .split 270 0 node10 node11

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node9_checked : check (⟨[(290, 1)], 0⟩ :: ⟨[(224, 1)], 30⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(300, 1)], 0⟩ :: ⟨[(224, 1)], 31⟩ :: ⟨[(274, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: rows) node9 = true :=
  Bool.and_eq_true_iff.mpr ⟨node10_checked, node11_checked⟩

private def node12 : Refutation 314 :=
  (.combination [
    (0, 2676089538), (2, 157679082), (3, 130830276), (5, 139013748), (6, 277005876), (7, 33702792),
    (8, 126785904), (9, 56027274), (10, 2618644), (11, 1555012), (13, 2448374), (16, 2369664),
    (18, 14252684), (19, 12711294), (20, 15071464), (21, 2213016), (23, 2213016), (24, 9434646),
    (25, 12053290), (26, 4276068), (28, 12541024), (29, 15159668), (30, 6489084), (31, 2213016),
    (34, 4988308), (35, 7606952), (38, 7722986), (39, 10341630), (40, 2213016), (41, 2213016),
    (42, 2213016), (44, 4446338), (45, 7064982), (47, 4276068), (49, 5339700), (50, 7958344),
    (52, 4276068), (54, 2618644), (56, 6373050), (59, 3754406), (61, 7436682), (64, 4818038),
    (68, 4330304), (71, 1711660), (72, 2213016), (73, 1872476), (74, 2213016), (75, 7266412),
    (78, 4988308), (79, 11361358), (80, 8742714), (81, 10297726), (82, 9806346), (84, 11191088),
    (85, 8912984), (87, 2618644), (89, 7849352), (90, 9636076), (92, 158487816), (93, 7806198),
    (94, 4920284), (95, 33324760), (96, 17772730), (98, 28455964), (99, 4920284), (100, 6888233),
    (101, 1967949), (102, 32857875), (103, 24660963), (105, 29353179), (106, 24660963), (109, 7355118),
    (110, 31356811), (111, 29605930), (112, 28790257), (116, 45157960), (118, 15804781), (119, 45157960),
    (121, 6912916), (123, 11833200), (124, 26411844), (125, 3504696), (128, 5991018), (130, 33659053),
    (131, 34474726), (132, 26488015), (135, 4585991), (137, 334293), (138, 31919733), (139, 815673),
    (140, 25686837), (142, 11781712), (145, 16701996), (148, 16674252), (150, 26463332), (151, 21543048),
    (152, 76490088), (153, 44570355), (154, 66752496), (155, 17772730), (158, 22693014), (160, 8196912),
    (162, 4692216), (165, 12275402), (166, 7355118), (168, 68293176), (169, 41881332), (175, 45157960),
    (176, 40465744), (177, 45157960), (178, 6912916), (180, 11833200), (181, 26411844), (182, 3504696),
    (184, 10911302), (185, 5991018), (189, 45386028), (192, 62060280), (193, 21100846), (195, 44236062),
    (198, 6232896), (201, 11781712), (204, 16701996), (208, 16674252), (209, 26463332), (210, 21543048),
    (211, 76490088), (213, 66752496), (214, 548913792), (215, 87359652), (217, 94400160), (218, 83841374),
    (219, 1511148210), (220, 111820980), (221, 179226564), (222, 39059094), (223, 87052164), (225, 1367734788),
    (226, 113446890), (227, 145545516), (228, 51373674), (229, 1506622014), (230, 110766804), (231, 193832952),
    (232, 34190298), (233, 72435342), (234, 1385669424), (235, 145905054), (236, 216498222), (237, 1787436),
    (238, 41573160), (240, 44229816), (242, 927484536), (243, 139013748), (244, 168633552), (246, 1263599160),
    (247, 160869978), (248, 171139938), (249, 32012148), (250, 1112994966), (251, 164060874), (252, 217277346),
    (254, 1254541902), (255, 158648844), (256, 191101008), (257, 30135366), (258, 65772864), (261, 31436352),
    (262, 5239392), (263, 41079840), (266, 6846640), (268, 645136740), (269, 107522790), (270, 168633552),
    (272, 28105592), (286, 5296506), (287, 1365972), (288, 4081806), (289, 82066), (290, 9718142),
    (295, 33762588), (297, 2688960), (298, 17664904), (307, 340540), (310, 2127264), (312, 340540),
    (315, 258474), (317, 6662478), (323, 50554188), (324, 21399084), (325, 50138040), (326, 47062112),
    (328, 37978860), (331, 26608236), (332, 70257192), (335, 16408068), (337, 2479200), (338, 8288117),
    (342, 12275402), (343, 4920284), (344, 10911302), (345, 4920284), (348, 8616348), (349, 4616608),
    (350, 4276068), (352, 4340280), (353, 9976616), (354, 2553556), (355, 12189632), (356, 6403332),
    (357, 4616608), (358, 9976616), (359, 14252684), (361, 2213016), (362, 35697198), (363, 2127264),
    (364, 33742656), (365, 16077752), (366, 3999740), (368, 9636076), (369, 29126048), (372, 9976616),
    (373, 35955672), (374, 7849352), (375, 7849352), (376, 31615392), (377, 9636076), (378, 11849092),
    (379, 33402116), (383, 19489972), (386, 12275402), (388, 4920284), (393, 10911302), (395, 44570355),
    (401, 24660963), (403, 3504696), (408, 4920284), (413, 24871164), (414, 25686837), (418, 179226564),
    (419, 89613282), (421, 101108376), (422, 106464678), (423, 16851396), (424, 33702792), (426, 145545516),
    (427, 72772758), (429, 42798168), (430, 83472300), (431, 10699542), (432, 21399084), (433, 10699542),
    (434, 237925428), (435, 128420814), (436, 18916200), (437, 94016004), (438, 161348922), (439, 51844308),
    (440, 84772416), (441, 42386208), (442, 572895600), (443, 405246926), (444, 237598252), (445, 212923350),
    (447, 428777982), (448, 261129308), (449, 284660364), (450, 142330182), (451, 278027496), (452, 147372804),
    (453, 16718112), (455, 139013748), (456, 8359056), (460, 451407024), (461, 312279234), (462, 173151444),
    (463, 66035802), (464, 322549194), (465, 183421404), (466, 193691364), (467, 96845682), (468, 492182622),
    (469, 301513512), (470, 110844402), (472, 328121748), (473, 137452638), (474, 164060874), (476, 452761560),
    (477, 291795918), (478, 130830276), (480, 324248082), (481, 163282440), (482, 195734604), (483, 97356492),
    (484, 54350562), (485, 73029444), (486, 75124428), (487, 122483843), (488, 164962362), (489, 139569431),
    (490, 190262958), (491, 231714708), (493, 4513008)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node12_checked : check (⟨[(290, -1)], -1⟩ :: ⟨[(224, 1)], 30⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(300, 1)], 0⟩ :: ⟨[(224, 1)], 31⟩ :: ⟨[(274, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: rows) node12 = true :=
  by decide +kernel

private def node8 : Refutation 314 :=
  .split 290 0 node9 node12

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node8_checked : check (⟨[(224, 1)], 30⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(300, 1)], 0⟩ :: ⟨[(224, 1)], 31⟩ :: ⟨[(274, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: rows) node8 = true :=
  Bool.and_eq_true_iff.mpr ⟨node9_checked, node12_checked⟩

private def node13 : Refutation 314 :=
  (.combination [
    (0, 11547432), (1, 13976496), (2, 24819624), (4, 15487884), (5, 29029812), (6, 13586184),
    (7, 14674176), (8, 7954836), (9, 633900), (10, 126780), (12, 126780), (15, 1521360),
    (18, 1521360), (19, 2155260), (22, 772464), (23, 1014240), (24, 1648140), (25, 144456),
    (27, 1014240), (28, 1648140), (29, 144456), (33, 362664), (34, 996564), (35, 100200),
    (36, 633900), (41, 772464), (42, 1385676), (45, 507120), (47, 1141020), (50, 507120),
    (51, 244656), (52, 1892796), (54, 1258896), (56, 114996), (57, 748896), (61, 380340),
    (62, 1014240), (65, 144456), (66, 244656), (68, 380340), (69, 1014240), (71, 144456),
    (75, 377416), (76, 362664), (78, 1512456), (79, 1406364), (80, 1533144), (81, 1385676),
    (83, 1533144), (84, 1141020), (86, 1777844), (87, 1143944), (91, 15773616), (94, 4523004),
    (95, 1874448), (97, 4523004), (99, 1891239), (100, 1891239), (101, 6414243), (102, 3748896),
    (103, 1474743), (104, 6080388), (109, 2631765), (110, 4889784), (111, 4889784), (113, 16791),
    (114, 16791), (115, 7555131), (118, 7555131), (120, 3015336), (122, 3015336), (123, 1490877),
    (125, 1140888), (128, 1140888), (129, 3748896), (130, 3748896), (131, 1490877), (133, 366780),
    (136, 366780), (137, 5297112), (139, 4156224), (141, 3015336), (144, 3015336), (147, 1490877),
    (149, 1507668), (150, 1507668), (151, 9046008), (152, 3748896), (153, 9046008), (155, 1891239),
    (156, 1891239), (159, 6414243), (160, 3748896), (161, 7555131), (167, 2631765), (168, 4889784),
    (169, 4889784), (171, 16791), (172, 16791), (174, 7555131), (176, 7555131), (177, 3015336),
    (179, 3015336), (180, 1490877), (182, 1140888), (185, 1140888), (186, 3748896), (188, 3748896),
    (191, 1490877), (192, 366780), (195, 366780), (197, 5297112), (199, 4156224), (200, 3015336),
    (203, 3015336), (207, 1490877), (208, 1507668), (209, 1507668), (210, 9046008), (211, 3748896),
    (212, 9046008), (213, 58241304), (214, 10110096), (216, 11631456), (217, 11631456), (218, 166944276),
    (219, 13586184), (220, 24819624), (222, 5207196), (223, 2747640), (224, 127037988), (225, 18831204),
    (226, 16873956), (227, 2648556), (228, 155640132), (229, 18097236), (230, 24819624), (232, 4523004),
    (233, 183714894), (234, 14329188), (235, 17655030), (236, 7164594), (237, 10997556), (239, 10997556),
    (241, 155268936), (242, 15487884), (243, 24819624), (245, 169659360), (246, 20794968), (247, 26694072),
    (248, 1874448), (249, 128939688), (250, 20732904), (251, 16873956), (252, 2648556), (253, 119277432),
    (254, 19998936), (255, 24819624), (257, 4523004), (262, 9377280), (265, 1562880), (266, 6156144),
    (268, 1026024), (269, 6156144), (271, 1026024), (274, 4811544), (275, 801924), (289, 4310520),
    (290, 241776), (293, 1267800), (295, 241776), (297, 1267800), (301, 244656), (306, 648652),
    (308, 527808), (309, 486432), (311, 241776), (315, 1951884), (316, 3295608), (317, 1480116),
    (318, 4531776), (319, 1393908), (322, 9753324), (324, 4481592), (325, 3325842), (327, 9331740),
    (329, 2633760), (335, 313737), (336, 1060989), (337, 4850433), (339, 427089), (340, 4216533),
    (345, 1014240), (346, 1014240), (347, 1158696), (348, 1158696), (351, 1258896), (352, 4555176),
    (353, 1014240), (354, 4310520), (355, 1258896), (356, 1258896), (357, 4410720), (358, 748852),
    (359, 772464), (360, 772464), (361, 2040264), (365, 510044), (366, 510044), (368, 619148),
    (370, 244656), (371, 3782712), (372, 1512456), (373, 262420), (374, 4068744), (375, 1026024),
    (376, 262420), (377, 4068744), (378, 1026024), (379, 510044), (380, 265388), (381, 3661868),
    (382, 518948), (389, 1140888), (409, 1140888), (417, 40758552), (418, 25692252), (419, 10625952),
    (420, 24819624), (421, 27172368), (422, 12106068), (423, 13586184), (425, 51604488), (426, 37379088),
    (427, 23153688), (428, 11576844), (429, 35421840), (430, 21196440), (431, 19239192), (432, 5705100),
    (433, 72388944), (434, 52050912), (435, 31712880), (436, 24819624), (437, 54291708), (438, 33953676),
    (439, 36194472), (440, 18097236), (441, 14329188), (442, 7164594), (444, 9977526), (445, 6651684),
    (446, 7164594), (450, 30975768), (451, 15487884), (453, 12507336), (454, 15487884), (459, 70349760),
    (460, 48163896), (461, 25978032), (462, 13567896), (463, 51429240), (464, 29243376), (465, 32508720),
    (466, 15462648), (467, 51604488), (468, 37379088), (469, 23153688), (470, 11576844), (471, 33520140),
    (472, 19294740), (473, 15435792), (475, 74458872), (476, 49639248), (477, 24819624), (479, 54459936),
    (480, 29640312), (481, 34461000), (482, 14462064), (483, 15829560), (484, 15484704), (485, 1464546),
    (486, 13921728), (487, 19202049), (488, 15991596), (489, 17187393), (490, 19835949)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node13_checked : check (⟨[(224, -1)], -31⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(300, 1)], 0⟩ :: ⟨[(224, 1)], 31⟩ :: ⟨[(274, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: rows) node13 = true :=
  by decide +kernel

private def node7 : Refutation 314 :=
  .split 224 30 node8 node13

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node7_checked : check (⟨[(295, 1)], 0⟩ :: ⟨[(300, 1)], 0⟩ :: ⟨[(224, 1)], 31⟩ :: ⟨[(274, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: rows) node7 = true :=
  Bool.and_eq_true_iff.mpr ⟨node8_checked, node13_checked⟩

private def node14 : Refutation 314 :=
  (.combination [
    (0, 600864129), (1, 36442444), (3, 44580696), (4, 89161392), (5, 42661296), (6, 70112338),
    (7, 27028490), (8, 639800), (9, 159950), (11, 159950), (14, 7553858), (17, 7553858),
    (18, 7233958), (21, 959700), (22, 7074008), (23, 7713808), (24, 4479720), (26, 7074008),
    (27, 7713808), (28, 4479720), (32, 2114438), (33, 2754238), (35, 639800), (41, 1119650),
    (44, 479850), (45, 4479720), (46, 1119650), (49, 479850), (50, 4479720), (51, 6079220),
    (53, 5439420), (55, 6914058), (56, 6594158), (60, 6434208), (61, 7074008), (64, 4479720),
    (67, 6434208), (68, 7074008), (70, 4479720), (74, 1474638), (75, 2114438), (77, 1279600),
    (78, 639800), (79, 799750), (80, 1119650), (81, 5439420), (82, 799750), (83, 1119650),
    (84, 5439420), (85, 6719020), (86, 6079220), (90, 79555138), (91, 7670060), (93, 3999870),
    (94, 12596256), (96, 9115806), (98, 4519290), (99, 4519290), (100, 7999740), (101, 17115546),
    (102, 2276406), (103, 15955206), (106, 519420), (107, 519420), (109, 18231612), (110, 18231612),
    (114, 9115806), (116, 8076966), (117, 9115806), (119, 5115936), (121, 5115936), (123, 6960900),
    (124, 4596516), (127, 4596516), (128, 7999740), (129, 7999740), (132, 8596386), (135, 8596386),
    (145, 17192772), (146, 9115806), (148, 3999870), (149, 3999870), (150, 7999740), (151, 25192512),
    (152, 18231612), (154, 4519290), (155, 4519290), (158, 7999740), (159, 17115546), (160, 18231612),
    (163, 519420), (164, 519420), (167, 18231612), (168, 18231612), (173, 9115806), (174, 8076966),
    (175, 9115806), (176, 5115936), (178, 5115936), (180, 6960900), (181, 4596516), (184, 4596516),
    (185, 7999740), (188, 7999740), (191, 8596386), (194, 8596386), (204, 4226386), (205, 12966386),
    (206, 9115806), (207, 3999870), (208, 3999870), (209, 7999740), (210, 25192512), (211, 18231612),
    (212, 287387526), (213, 42652264), (215, 48890314), (216, 48890314), (217, 716867022), (218, 63769024),
    (219, 94902946), (220, 10553864), (221, 7358820), (223, 442261614), (224, 59324460), (225, 91197468),
    (227, 323418402), (228, 48278776), (229, 54362626), (230, 3073544), (232, 764321340), (233, 52897480),
    (234, 84228880), (235, 21227930), (236, 48250514), (238, 48250514), (240, 715164870), (241, 65688424),
    (242, 94902946), (243, 10553864), (244, 697081926), (245, 73951138), (246, 101344426), (247, 6846898),
    (248, 690667083), (249, 100284877), (250, 105344296), (251, 7073414), (252, 670881724), (253, 75390688),
    (254, 83781524), (255, 23669540), (256, 19669670), (262, 91197468), (263, 24335400), (264, 19255478),
    (265, 7677600), (267, 1279600), (268, 7677600), (270, 1279600), (272, 287315148), (274, 47885858),
    (280, 7073414), (281, 12596256), (288, 6078100), (292, 1279600), (296, 1279600), (303, 1175772),
    (304, 216072), (308, 9257763), (309, 8298063), (310, 959700), (313, 959700), (314, 9919140),
    (315, 12466432), (316, 5830616), (321, 27866164), (322, 6049094), (324, 26110590), (326, 31777380),
    (328, 18262192), (334, 13347368), (335, 24701354), (336, 14988902), (338, 24061554), (339, 14349102),
    (346, 5439420), (347, 5439420), (349, 9349516), (350, 959700), (351, 16387316), (352, 959700),
    (353, 16387316), (354, 5439420), (355, 5439420), (356, 16387316), (360, 319900), (364, 5439420),
    (365, 5439420), (367, 1279600), (370, 15427616), (371, 1279600), (373, 15427616), (374, 319900),
    (376, 15427616), (377, 319900), (378, 5439420), (379, 5439420), (380, 16387316), (381, 1279600),
    (387, 1116066), (407, 1116066), (416, 149091616), (417, 92608698), (418, 36125780), (419, 73795218),
    (420, 95876456), (421, 39393538), (422, 42661296), (424, 237297840), (425, 152149466), (426, 67001092),
    (428, 177973380), (429, 92825006), (430, 118648920), (431, 59324460), (432, 174673840), (433, 123384758),
    (434, 72095676), (435, 23880138), (436, 129468608), (437, 78179526), (438, 84263376), (439, 42131688),
    (440, 73780720), (441, 36890360), (443, 62669340), (444, 20896320), (445, 42111170), (446, 5220810),
    (447, 10441620), (449, 110269120), (450, 57697418), (451, 5125716), (452, 58440018), (453, 55134560),
    (454, 2562858), (458, 254723164), (459, 178487828), (460, 102252492), (461, 87650630), (462, 187618924),
    (463, 111383588), (464, 120514684), (465, 60257342), (466, 378936700), (467, 280665818), (468, 182394936),
    (469, 91197468), (470, 285725237), (471, 187454355), (472, 192513774), (473, 106375725), (474, 156666412),
    (475, 96554428), (476, 36442444), (478, 104945264), (479, 44833280), (480, 53224116), (481, 25172508),
    (482, 49010658), (483, 70599728), (484, 25621410), (485, 65569788), (486, 48896436), (487, 62646006),
    (488, 66209588), (489, 57613202)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node14_checked : check (⟨[(295, -1)], -1⟩ :: ⟨[(300, 1)], 0⟩ :: ⟨[(224, 1)], 31⟩ :: ⟨[(274, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: rows) node14 = true :=
  by decide +kernel

private def node6 : Refutation 314 :=
  .split 295 0 node7 node14

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node6_checked : check (⟨[(300, 1)], 0⟩ :: ⟨[(224, 1)], 31⟩ :: ⟨[(274, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: rows) node6 = true :=
  Bool.and_eq_true_iff.mpr ⟨node7_checked, node14_checked⟩

private def node15 : Refutation 314 :=
  (.combination [
    (0, 11174807868), (2, 559570440), (3, 1067493288), (4, 123257388), (5, 595021752), (6, 302710188),
    (7, 8607932), (10, 8607932), (12, 376844), (15, 56065128), (16, 50537908), (17, 59145840),
    (19, 9184920), (20, 19203290), (21, 41929976), (22, 50537908), (23, 33698888), (24, 13993818),
    (25, 41352988), (26, 49960920), (27, 24513968), (28, 28192170), (29, 10018370), (31, 8231088),
    (32, 16839020), (35, 42306820), (36, 50914752), (37, 13993818), (38, 37377090), (39, 27664934),
    (41, 19705070), (42, 28313002), (44, 19705070), (46, 14641886), (47, 13537662), (49, 6033954),
    (51, 8607932), (53, 33338442), (56, 24730510), (57, 8461644), (58, 22743084), (61, 14135152),
    (62, 1987426), (63, 19203290), (64, 13993818), (65, 33338442), (68, 24730510), (71, 8461644),
    (72, 24730510), (75, 33338442), (76, 50031174), (77, 41423242), (78, 41423242), (79, 36360058),
    (81, 50031174), (82, 41423242), (84, 32961598), (85, 24353666), (86, 8461644), (87, 12006392),
    (88, 753688), (89, 683106048), (90, 95797850), (92, 86158386), (93, 135547590), (95, 130737458),
    (97, 56602364), (98, 56602364), (99, 142760750), (100, 160190904), (102, 150570640), (103, 150570640),
    (104, 7809890), (107, 21746132), (108, 172316772), (109, 172316772), (112, 31959050), (113, 130737458),
    (115, 78945226), (116, 130737458), (118, 44579072), (120, 44579072), (121, 9620264), (122, 90968518),
    (124, 2976634), (125, 36769182), (127, 138524224), (128, 138524224), (129, 77111728), (131, 49389204),
    (134, 49389204), (137, 81348254), (144, 98778408), (145, 98778408), (147, 86158386), (148, 86158386),
    (149, 172316772), (150, 271095180), (151, 261474916), (152, 93968276), (155, 93968276), (158, 9620264),
    (161, 7809890), (164, 7809890), (165, 172316772), (166, 172316772), (167, 172316772), (169, 31959050),
    (170, 31959050), (172, 162696508), (173, 261474916), (175, 44579072), (177, 44579072), (178, 9620264),
    (179, 98778408), (181, 36769182), (182, 36769182), (184, 172316772), (189, 261474916), (190, 49389204),
    (193, 49389204), (197, 89158144), (198, 98778408), (200, 172316772), (206, 86158386), (207, 86158386),
    (209, 271095180), (210, 261474916), (211, 2689155128), (212, 443408028), (214, 454323912), (215, 461777868),
    (216, 7221023004), (217, 570328488), (218, 816843264), (219, 223535550), (220, 455454444), (222, 7251537840),
    (223, 535906542), (224, 831273660), (225, 218725418), (226, 6629109606), (227, 580232562), (228, 683106048),
    (229, 268114622), (230, 354273008), (231, 6729888852), (232, 703498722), (233, 965010876), (234, 75367938),
    (235, 189946850), (237, 238537028), (239, 3821574600), (240, 580145110), (241, 676127500), (242, 10287335),
    (243, 6325640208), (244, 745115274), (245, 745115274), (246, 206105396), (247, 6338882514), (248, 729925722),
    (249, 831273660), (250, 207623832), (251, 6387136596), (252, 745115274), (253, 979441272), (254, 70557806),
    (255, 283915126), (264, 655552830), (265, 416025996), (266, 178596471), (268, 2739000300), (269, 456500050),
    (281, 70357882), (285, 14907912), (286, 9184920), (287, 12646848), (289, 142890333), (290, 11101586),
    (300, 9712156), (304, 17215864), (307, 3544748), (313, 67339410), (315, 3018472), (320, 184886082),
    (321, 196911412), (322, 73438402), (323, 174341436), (325, 141252935), (330, 116344300), (331, 271095180),
    (332, 124623818), (334, 43448540), (335, 1513292), (338, 27621500), (339, 7809890), (340, 31959050),
    (341, 33792548), (343, 2307952), (345, 41729832), (346, 33698888), (347, 14495598), (348, 3815328),
    (349, 31209682), (350, 30455994), (351, 27664934), (352, 34942190), (353, 13537662), (354, 19705070),
    (355, 16462176), (356, 31711462), (357, 19203290), (359, 148549410), (361, 129346120), (362, 139364490),
    (364, 1987426), (366, 97634658), (367, 13671116), (369, 24923820), (370, 157011054), (371, 8461644),
    (372, 26911246), (373, 125801372), (374, 25677508), (375, 24923820), (376, 119633964), (380, 97634658),
    (385, 31959050), (390, 33792548), (395, 172316772), (398, 150570640), (401, 7809890), (404, 9620264),
    (412, 98778408), (414, 98778408), (415, 816843264), (416, 408421632), (418, 369772164), (419, 470050326),
    (420, 61628694), (421, 123257388), (423, 831273660), (424, 415636830), (426, 393822824), (427, 514092536),
    (428, 98455706), (429, 196911412), (430, 98455706), (431, 683106048), (432, 341553024), (434, 146876804),
    (435, 370988108), (436, 29435084), (437, 58870168), (438, 14866850), (439, 2361787260), (440, 1646485758),
    (441, 931184256), (442, 814275000), (444, 1733656476), (445, 1018354974), (446, 1105525692), (447, 552762846),
    (448, 1139715550), (449, 615128320), (450, 90541090), (452, 569857775), (453, 45270545), (457, 1743828720),
    (458, 1204818842), (459, 665808964), (460, 332904482), (461, 1204818842), (462, 665808964), (463, 665808964),
    (464, 332904482), (465, 1663325652), (466, 1039675824), (467, 416025996), (469, 1141023762), (470, 517373934),
    (471, 618721872), (472, 304043814), (473, 2557114260), (474, 1764575094), (475, 972035928), (476, 599087468),
    (477, 1882556792), (478, 1090017626), (479, 1207999324), (480, 603999662), (481, 240748744), (482, 290497380),
    (483, 220461568), (484, 596845350), (485, 482803096), (486, 495770150), (487, 892823420), (488, 772863294)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node15_checked : check (⟨[(300, -1)], -1⟩ :: ⟨[(224, 1)], 31⟩ :: ⟨[(274, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: rows) node15 = true :=
  by decide +kernel

private def node5 : Refutation 314 :=
  .split 300 0 node6 node15

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node5_checked : check (⟨[(224, 1)], 31⟩ :: ⟨[(274, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: rows) node5 = true :=
  Bool.and_eq_true_iff.mpr ⟨node6_checked, node15_checked⟩

private def node16 : Refutation 314 :=
  (.combination [
    (0, 27956122076), (1, 33063234432), (2, 66126468864), (3, 30781062912), (4, 28773025920), (5, 14837387008),
    (6, 1308536320), (8, 380361920), (10, 806184640), (12, 1277924736), (13, 547812480), (15, 3392645696),
    (16, 4701182016), (19, 2707994240), (20, 1703747456), (21, 3012283776), (22, 258372160), (24, 1277924736),
    (25, 2586461056), (26, 258372160), (29, 669345664), (31, 639190656), (34, 806184640), (35, 2114720960),
    (38, 2707994240), (39, 928174400), (41, 425822720), (43, 212911360), (44, 1353997120), (48, 212911360),
    (49, 3255806720), (51, 1947270400), (52, 76072384), (54, 1232463936), (58, 943023616), (59, 2251559936),
    (62, 258372160), (63, 45460800), (65, 517200896), (66, 1825737216), (68, 258372160), (70, 45460800),
    (71, 1430069504), (74, 121533184), (76, 1353997120), (77, 973635200), (78, 380361920), (79, 928174400),
    (80, 547812480), (81, 806184640), (82, 1779819840), (83, 4016530560), (84, 2707994240), (88, 27025821867),
    (89, 2184147285), (91, 6042807954), (92, 4407025554), (94, 9421398528), (96, 91573254), (97, 91573254),
    (98, 6134381208), (99, 4498598808), (100, 965402687), (101, 5835639880), (106, 5951234700), (107, 11416007001),
    (108, 9421398528), (112, 13051789401), (113, 3460290489), (114, 855161811), (115, 9421398528), (117, 7008981447),
    (119, 7008981447), (124, 2711929215), (126, 6042807954), (127, 4407025554), (128, 9329825274), (134, 3330878739),
    (135, 1994608473), (136, 9421398528), (142, 3630390873), (143, 1695096339), (144, 9421398528), (146, 2412417081),
    (147, 2412417081), (148, 8455225035), (149, 6819442635), (150, 18842797056), (152, 91573254), (153, 91573254),
    (156, 6134381208), (157, 4498598808), (158, 6801042567), (164, 5951234700), (165, 11416007001), (166, 9421398528),
    (171, 13051789401), (172, 4315452300), (173, 9421398528), (174, 7008981447), (176, 7008981447), (180, 2711929215),
    (181, 2711929215), (183, 8754737169), (185, 7118954769), (188, 12041754489), (193, 861155100), (194, 2469723639),
    (195, 1994608473), (196, 9421398528), (201, 3630390873), (202, 1001365020), (203, 693731319), (204, 9421398528),
    (205, 2412417081), (206, 2412417081), (207, 8455225035), (208, 6819442635), (209, 18842797056), (210, 107501139492),
    (211, 18595088832), (213, 22352790656), (214, 21075322496), (215, 320978832000), (216, 30781062912), (217, 48052766208),
    (219, 21181549888), (221, 258825974820), (222, 32691513840), (223, 29020430340), (224, 9003589920), (225, 282817450020),
    (226, 33782035440), (227, 30656212740), (228, 10639372320), (229, 9421398528), (230, 350022068256), (231, 29001243072),
    (232, 33552144672), (233, 14500621536), (234, 21592066816), (236, 20314598656), (238, 282148255488), (239, 33063234432),
    (240, 48052766208), (242, 331929766032), (243, 36760626240), (244, 34763726160), (245, 13483389888), (246, 264279957120),
    (247, 33839720640), (248, 29881585440), (249, 9003589920), (250, 289159428480), (251, 35117188800), (252, 31657577760),
    (253, 10639372320), (254, 9421398528), (263, 12963830016), (265, 2160638336), (266, 23183575296), (268, 3863929216),
    (270, 13686751680), (271, 9137718720), (272, 3804078400), (284, 1308992896), (285, 3863929216), (286, 5172922112),
    (287, 669802240), (290, 1521447680), (292, 1521447680), (294, 1521447680), (297, 377988240), (298, 423449040),
    (299, 315672720), (300, 361133520), (305, 2662533440), (306, 715263040), (308, 1566908480), (312, 3475747648),
    (313, 6264367168), (314, 627057280), (315, 1824921568), (316, 4738172128), (319, 16644646016), (322, 4550901600),
    (324, 14989531776), (333, 4612863635), (334, 4971177875), (336, 3852139795), (337, 4210454035), (340, 2711929215),
    (342, 2068803584), (343, 365512704), (344, 3636168640), (345, 4487814080), (348, 3423257280), (349, 5218382912),
    (350, 4274902720), (351, 5218382912), (352, 3636168640), (353, 4487814080), (354, 5172922112), (356, 2707994240),
    (357, 2707994240), (358, 4229441920), (362, 3636168640), (363, 4487814080), (365, 1521447680), (368, 2510388672),
    (369, 1566908480), (371, 4503119872), (372, 851645440), (374, 3651474432), (376, 3590707840), (377, 4442353280),
    (378, 5172922112), (379, 1521447680), (385, 966173493), (386, 2601955893), (389, 2711929215), (405, 966173493),
    (406, 2601955893), (414, 92343188736), (415, 60935068544), (416, 29526948352), (417, 48052766208), (418, 61562125824),
    (419, 30154005632), (420, 30781062912), (422, 62060181840), (423, 42043341420), (424, 22026501000), (425, 11013250500),
    (426, 38372257920), (427, 18355417500), (428, 14684334000), (430, 58788617040), (431, 38771776620), (432, 18754936200),
    (433, 9377468100), (434, 35645953920), (435, 15629113500), (436, 12503290800), (438, 29001243072), (439, 14500621536),
    (441, 13652704800), (442, 9101803200), (443, 14500621536), (447, 66126468864), (448, 33063234432), (450, 11905360896),
    (451, 33063234432), (456, 58154565312), (457, 36874229040), (458, 15593892768), (459, 7796946384), (460, 34877328960),
    (461, 13596992688), (462, 11600092608), (463, 1806246144), (464, 65504802240), (465, 44626806720), (466, 23748811200),
    (467, 11874405600), (468, 40668671520), (469, 19790676000), (470, 15832540800), (472, 62794077120), (473, 41775871680),
    (474, 20757666240), (475, 10378833120), (476, 38316260640), (477, 17298055200), (478, 13838444160), (480, 29119047552),
    (481, 31401219072), (482, 9121415960), (483, 25510436740), (484, 31883977789), (485, 16294105487), (486, 32222395280),
    (487, 33499863440)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node16_checked : check (⟨[(224, -1)], -32⟩ :: ⟨[(274, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: rows) node16 = true :=
  by decide +kernel

private def node4 : Refutation 314 :=
  .split 224 31 node5 node16

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node4_checked : check (⟨[(274, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: rows) node4 = true :=
  Bool.and_eq_true_iff.mpr ⟨node5_checked, node16_checked⟩

private def node17 : Refutation 314 :=
  (.combination [
    (0, 1570410), (2, 165666), (3, 505278), (4, 227618), (5, 2170), (6, 1073),
    (8, 1073), (11, 47012), (14, 47012), (15, 46988), (19, 45915), (20, 48085),
    (21, 4340), (23, 45915), (24, 48085), (25, 4340), (29, 42696), (30, 42648),
    (32, 2170), (38, 3267), (41, 1097), (42, 2122), (43, 3267), (46, 1097),
    (47, 2122), (48, 6486), (50, 4316), (52, 44842), (53, 47012), (57, 43745),
    (58, 45915), (64, 43745), (65, 45915), (71, 42648), (72, 44818), (74, 4340),
    (75, 2170), (76, 3243), (77, 3267), (78, 2194), (79, 3243), (80, 3267),
    (81, 2194), (82, 6534), (83, 4364), (87, 515079), (88, 179059), (90, 13285),
    (91, 13285), (93, 55688), (97, 13285), (98, 13285), (99, 33699), (100, 19630),
    (101, 40209), (105, 13285), (106, 84420), (107, 55688), (111, 84420), (113, 13285),
    (114, 55688), (116, 71135), (118, 71135), (122, 2359), (123, 2359), (125, 15644),
    (126, 15644), (127, 58047), (133, 10926), (135, 55688), (142, 10926), (143, 55688),
    (145, 13285), (146, 13285), (147, 26570), (148, 26570), (149, 140108), (150, 40209),
    (153, 40209), (158, 13120), (163, 53494), (164, 84420), (165, 55688), (170, 84420),
    (171, 53494), (172, 55688), (173, 71135), (175, 71135), (179, 2359), (180, 2359),
    (182, 5148), (183, 10496), (184, 5148), (185, 10496), (187, 98256), (193, 10926),
    (195, 55688), (202, 10926), (203, 55688), (204, 13285), (205, 13285), (206, 26570),
    (207, 26570), (208, 140108), (209, 2164672), (210, 253380), (211, 49946), (212, 367533),
    (213, 367533), (214, 5753562), (215, 383844), (216, 728484), (217, 105762), (218, 8704),
    (220, 622926), (221, 103821), (222, 103821), (224, 4662150), (225, 488509), (226, 488509),
    (227, 192344), (229, 5767860), (230, 370752), (231, 635706), (232, 156688), (233, 363217),
    (234, 2146), (235, 363217), (236, 2146), (237, 4971612), (238, 377334), (239, 728484),
    (240, 105762), (241, 5099760), (242, 518298), (243, 518298), (244, 221108), (245, 5044647),
    (246, 524127), (247, 515079), (248, 216125), (249, 5044647), (250, 524127), (251, 515079),
    (252, 216125), (253, 218914), (277, 205629), (278, 13285), (285, 65256), (286, 2194),
    (289, 4340), (291, 2194), (293, 4340), (294, 2218), (305, 3040), (306, 846),
    (307, 3040), (309, 846), (310, 2194), (311, 18698), (312, 18698), (316, 256310),
    (318, 258480), (321, 207578), (331, 39650), (332, 119501), (333, 119501), (335, 130616),
    (336, 130616), (343, 4316), (344, 4316), (345, 2122), (346, 30914), (347, 2194),
    (348, 98364), (349, 2194), (350, 98364), (351, 4316), (352, 4316), (353, 96146),
    (354, 2122), (357, 2146), (361, 2194), (362, 2194), (367, 98364), (368, 4340),
    (370, 96170), (371, 2146), (373, 96170), (374, 2146), (375, 2194), (376, 2194),
    (377, 98364), (378, 2218), (384, 57850), (385, 57850), (386, 28732), (394, 26924),
    (395, 26924), (396, 40209), (404, 57850), (405, 57850), (406, 28732), (413, 728484),
    (414, 364242), (416, 516960), (417, 450402), (418, 86160), (419, 172320), (421, 415284),
    (422, 311463), (423, 207642), (424, 103821), (425, 311463), (426, 207642), (427, 207642),
    (428, 103821), (429, 799972), (430, 503807), (431, 207642), (432, 103821), (433, 503807),
    (434, 207642), (435, 207642), (436, 103821), (437, 542880), (438, 271440), (440, 507982),
    (441, 185652), (442, 328816), (443, 57376), (444, 114752), (445, 57376), (446, 2279364),
    (447, 1656642), (448, 1033920), (449, 516960), (450, 2007792), (451, 1385070), (452, 1736220),
    (454, 1404600), (455, 746544), (456, 449354), (457, 152164), (458, 76082), (459, 449354),
    (460, 152164), (461, 152164), (462, 76082), (463, 763566), (464, 464612), (465, 165658),
    (466, 82829), (467, 455564), (468, 156610), (469, 147562), (470, 55685), (471, 763566),
    (472, 464612), (473, 165658), (474, 82829), (475, 455564), (476, 156610), (477, 147562),
    (478, 55685), (479, 86908), (480, 305966), (481, 235715), (482, 287654), (483, 287654),
    (484, 92758), (485, 341172), (486, 341172)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node17_checked : check (⟨[(274, -1)], -1⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: rows) node17 = true :=
  by decide +kernel

private def node3 : Refutation 314 :=
  .split 274 0 node4 node17

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node3_checked : check (⟨[(275, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: rows) node3 = true :=
  Bool.and_eq_true_iff.mpr ⟨node4_checked, node17_checked⟩

private def node18 : Refutation 314 :=
  (.combination [
    (0, 5805), (1, 180), (2, 480), (3, 240), (10, 40), (13, 40),
    (14, 40), (18, 40), (19, 40), (22, 40), (23, 40), (28, 40),
    (29, 40), (51, 40), (52, 40), (56, 40), (57, 40), (63, 40),
    (64, 40), (70, 40), (71, 40), (86, 480), (87, 210), (89, 10),
    (90, 10), (92, 30), (96, 10), (97, 10), (98, 20), (99, 10),
    (100, 28), (104, 10), (105, 90), (106, 30), (110, 90), (112, 10),
    (113, 30), (115, 80), (117, 80), (124, 10), (125, 10), (126, 30),
    (132, 10), (134, 30), (141, 10), (142, 30), (144, 10), (145, 10),
    (146, 20), (147, 20), (148, 120), (149, 28), (152, 28), (157, 2),
    (162, 38), (163, 90), (164, 30), (169, 90), (170, 38), (171, 30),
    (172, 80), (174, 80), (182, 10), (184, 10), (185, 12), (186, 46),
    (192, 10), (194, 30), (201, 10), (202, 30), (203, 10), (204, 10),
    (205, 20), (206, 20), (207, 120), (208, 2120), (209, 260), (210, 50),
    (211, 360), (212, 360), (213, 5580), (214, 360), (215, 720), (216, 90),
    (217, 50), (219, 960), (220, 100), (221, 100), (222, 40), (223, 4950),
    (224, 480), (225, 480), (226, 230), (227, 50), (228, 5604), (229, 360),
    (230, 564), (231, 172), (232, 360), (234, 360), (236, 5175), (237, 765),
    (238, 720), (239, 90), (240, 5052), (241, 480), (242, 492), (243, 232),
    (244, 5040), (245, 480), (246, 480), (247, 240), (248, 5040), (249, 480),
    (250, 480), (251, 240), (252, 240), (267, 1260), (270, 210), (276, 190),
    (284, 50), (301, 135), (302, 135), (310, 10), (311, 10), (317, 270),
    (320, 188), (324, 8), (330, 50), (331, 110), (332, 110), (334, 120),
    (335, 120), (345, 30), (347, 80), (349, 80), (352, 80), (366, 80),
    (369, 80), (372, 80), (376, 80), (383, 70), (384, 70), (385, 60),
    (393, 18), (394, 18), (395, 28), (403, 70), (404, 70), (405, 60),
    (412, 720), (413, 360), (415, 540), (416, 450), (417, 90), (418, 180),
    (420, 160), (421, 100), (422, 40), (423, 20), (424, 100), (425, 40),
    (426, 40), (427, 20), (428, 540), (429, 290), (430, 40), (431, 20),
    (432, 290), (433, 40), (434, 40), (435, 20), (436, 408), (437, 204),
    (439, 532), (440, 312), (441, 220), (442, 16), (443, 32), (444, 16),
    (445, 2340), (446, 1710), (447, 1080), (448, 540), (449, 1665), (450, 1035),
    (451, 990), (452, 405), (454, 528), (455, 276), (456, 24), (457, 28),
    (458, 280), (459, 28), (460, 32), (461, 16), (462, 480), (463, 240),
    (466, 240), (470, 480), (471, 240), (474, 240), (478, 50), (479, 240),
    (480, 168), (481, 240), (482, 240), (483, 70), (484, 278), (485, 278)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node18_checked : check (⟨[(275, -1)], -1⟩ :: ⟨[(235, 1)], 0⟩ :: rows) node18 = true :=
  by decide +kernel

private def node2 : Refutation 314 :=
  .split 275 0 node3 node18

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node2_checked : check (⟨[(235, 1)], 0⟩ :: rows) node2 = true :=
  Bool.and_eq_true_iff.mpr ⟨node3_checked, node18_checked⟩

private def node19 : Refutation 314 :=
  (.combination [
    (0, 1781529), (1, 132732), (2, 84060), (3, 4056), (4, 4056), (6, 4056),
    (9, 6084), (12, 6084), (13, 10140), (17, 6084), (18, 10140), (21, 6084),
    (22, 10140), (27, 6084), (28, 10140), (30, 4056), (36, 4056), (41, 4056),
    (46, 4056), (50, 2028), (51, 6084), (55, 2028), (56, 6084), (62, 2028),
    (63, 6084), (69, 2028), (70, 6084), (72, 8112), (73, 4056), (74, 8112),
    (75, 4056), (77, 8112), (78, 4056), (80, 4056), (82, 4056), (83, 4056),
    (85, 176517), (86, 21825), (88, 13014), (89, 13014), (91, 51630), (95, 13014),
    (96, 13014), (97, 30885), (98, 20745), (99, 16017), (103, 13014), (104, 47517),
    (105, 43899), (109, 47517), (111, 13014), (112, 43899), (114, 34503), (116, 34503),
    (119, 5283), (125, 46347), (128, 7731), (129, 7731), (131, 20745), (133, 59361),
    (136, 7731), (137, 7731), (140, 20745), (141, 59361), (143, 20745), (144, 20745),
    (145, 26028), (146, 26028), (147, 106878), (148, 16017), (151, 16017), (155, 40896),
    (161, 29031), (162, 47517), (163, 43899), (168, 47517), (169, 29031), (170, 43899),
    (171, 34503), (173, 34503), (176, 5283), (179, 5283), (184, 6090), (185, 56274),
    (187, 7731), (188, 7731), (191, 26028), (193, 59361), (195, 7731), (196, 7731),
    (200, 26028), (201, 59361), (202, 20745), (203, 20745), (204, 26028), (205, 26028),
    (206, 106878), (207, 672684), (208, 94200), (210, 114480), (211, 114480), (212, 1875285),
    (213, 248409), (214, 280026), (215, 25194), (216, 57232), (217, 26828), (218, 1567782),
    (219, 144900), (220, 153324), (221, 71046), (222, 1567782), (223, 144900), (224, 153324),
    (225, 71046), (226, 84060), (227, 1819512), (228, 126648), (229, 265464), (230, 30048),
    (231, 78774), (233, 102312), (235, 1339776), (236, 79572), (237, 232950), (238, 1656),
    (239, 1630824), (240, 157068), (241, 198456), (242, 58032), (243, 1563102), (244, 157068),
    (245, 153324), (246, 71046), (247, 1563102), (248, 157068), (249, 153324), (250, 71046),
    (251, 60522), (252, 121680), (253, 20280), (256, 82392), (259, 13732), (260, 4788),
    (262, 798), (263, 146016), (265, 24336), (267, 14976), (268, 14976), (269, 4992),
    (270, 92556), (271, 15426), (277, 23538), (283, 20280), (292, 44643), (293, 44643),
    (309, 7398), (310, 7398), (312, 846), (313, 846), (317, 5616), (318, 5616),
    (319, 72264), (321, 77118), (323, 13860), (330, 20280), (331, 20280), (333, 21126),
    (334, 21126), (337, 5283), (346, 20280), (348, 20280), (351, 20280), (352, 4056),
    (355, 8112), (357, 8112), (358, 8112), (361, 4056), (362, 8112), (365, 20280),
    (366, 8112), (367, 4056), (368, 20280), (369, 8112), (370, 4056), (371, 20280),
    (372, 8112), (375, 16224), (376, 4056), (382, 21489), (383, 21489), (384, 3618),
    (392, 3003), (393, 3003), (394, 16017), (402, 21489), (403, 21489), (404, 3618),
    (405, 5283), (411, 968940), (412, 714108), (413, 459276), (414, 229638), (415, 745725),
    (416, 490893), (417, 522510), (418, 324489), (419, 153324), (420, 76662), (422, 11232),
    (423, 79470), (424, 2808), (425, 5616), (426, 2808), (427, 153324), (428, 76662),
    (430, 11232), (431, 79470), (432, 2808), (433, 5616), (434, 2808), (435, 326304),
    (436, 163152), (438, 83688), (440, 229704), (441, 66552), (442, 133104), (443, 66552),
    (444, 308352), (445, 154176), (447, 78834), (448, 230436), (449, 76260), (450, 152520),
    (451, 76260), (453, 280080), (454, 153516), (455, 26952), (457, 181044), (458, 54480),
    (459, 82008), (460, 41004), (461, 187020), (462, 104742), (463, 22464), (464, 11232),
    (465, 100998), (466, 18720), (467, 14976), (469, 187020), (470, 104742), (471, 22464),
    (472, 11232), (473, 100998), (474, 18720), (475, 14976), (477, 60840), (478, 45414),
    (479, 129219), (480, 153453), (481, 153453), (482, 81478), (483, 171114), (484, 194652)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node19_checked : check (⟨[(235, -1)], -1⟩ :: rows) node19 = true :=
  by decide +kernel

private def certificate : Refutation 314 :=
  .split 235 0 node2 node19

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem checked : check (rows) certificate = true :=
  Bool.and_eq_true_iff.mpr ⟨node2_checked, node19_checked⟩

private theorem no_profile (x : Fin 314 → ℤ) (h : ∀ r ∈ rows, lhs x r ≤ r.rhs) : False :=
  false_of_checked x rows certificate checked h

open D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
open Q9DisconnectedRowCatalogue

def layout : Bool → Finset Q9MonochromaticProfiles.Mask
  | false => {0, 1, 2, 4, 9, 10}
  | true => {7, 15}

private def exposures : List (Bool × Q9MonochromaticProfiles.Mask) := [(false, 0), (false, 1), (false, 2), (false, 4), (false, 9), (false, 10), (true, 15), (true, 7)]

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
  .edgeSum false 3 true,
  .edgeSum false 3 false,
  .chosenDegree false 0 false,
  .oppositeDegree false 0 true,
  .edgeTarget false 0 0,
  .edgeTarget false 0 1,
  .edgeTarget false 0 3,
  .chosenDegree false 1 false,
  .oppositeDegree false 1 true,
  .edgeTarget false 1 1,
  .edgeTarget false 1 2,
  .chosenDegree false 2 false,
  .oppositeDegree false 2 true,
  .edgeTarget false 2 0,
  .edgeTarget false 2 2,
  .edgeTarget false 2 3,
  .chosenDegree false 3 true,
  .chosenDegree false 3 false,
  .oppositeDegree false 3 true,
  .edgeTarget false 3 2,
  .chosenDegree false 4 true,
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
  .chosenDegree false 7 true,
  .oppositeDegree false 7 true,
  .oppositeDegree false 7 false,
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
  .chosenDegree false 10 false,
  .oppositeDegree false 10 true,
  .oppositeDegree false 10 false,
  .edgeTarget false 10 0,
  .edgeTarget false 10 1,
  .edgeTarget false 10 2,
  .chosenDegree false 11 true,
  .chosenDegree false 11 false,
  .oppositeDegree false 11 true,
  .oppositeDegree false 11 false,
  .chosenDegree false 12 true,
  .oppositeDegree false 12 false,
  .chosenDegree false 13 true,
  .oppositeDegree false 13 false,
  .edgeTarget false 13 1,
  .chosenDegree false 14 true,
  .oppositeDegree false 14 false,
  .edgeTarget false 14 0,
  .chosenDegree false 15 true,
  .oppositeDegree false 15 false,
  .edgeSource false 15 0,
  .edgeSource false 15 1,
  .edgeSource false 15 2,
  .chosenSum true true,
  .oppositeSum true true,
  .freeSum true false,
  .edgeSum true 0 true,
  .edgeSum true 1 true,
  .edgeSum true 1 false,
  .edgeSum true 2 true,
  .edgeSum true 3 false,
  .chosenDegree true 0 false,
  .oppositeDegree true 0 true,
  .edgeTarget true 0 0,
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
  .chosenDegree true 2 false,
  .oppositeDegree true 2 true,
  .edgeSource true 2 0,
  .edgeSource true 2 1,
  .edgeTarget true 2 1,
  .edgeSource true 2 2,
  .edgeSource true 2 3,
  .chosenDegree true 3 true,
  .chosenDegree true 3 false,
  .oppositeDegree true 3 false,
  .edgeTarget true 3 0,
  .edgeTarget true 3 1,
  .chosenDegree true 4 true,
  .chosenDegree true 4 false,
  .oppositeDegree true 4 true,
  .oppositeDegree true 4 false,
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
  .chosenDegree true 6 true,
  .chosenDegree true 6 false,
  .oppositeDegree true 6 true,
  .oppositeDegree true 6 false,
  .edgeSource true 6 0,
  .edgeTarget true 6 1,
  .edgeTarget true 6 2,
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
  .edgeTarget true 8 0,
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
  .chosenDegree true 10 true,
  .chosenDegree true 10 false,
  .oppositeDegree true 10 true,
  .oppositeDegree true 10 false,
  .edgeSource true 10 0,
  .edgeSource true 10 1,
  .edgeSource true 10 2,
  .chosenDegree true 11 true,
  .oppositeDegree true 11 true,
  .oppositeDegree true 11 false,
  .edgeTarget true 11 0,
  .edgeTarget true 11 1,
  .chosenDegree true 12 true,
  .chosenDegree true 12 false,
  .oppositeDegree true 12 true,
  .oppositeDegree true 12 false,
  .edgeSource true 12 0,
  .edgeTarget true 12 0,
  .edgeSource true 12 1,
  .edgeTarget true 12 1,
  .edgeSource true 12 2,
  .edgeTarget true 12 2,
  .chosenDegree true 13 true,
  .chosenDegree true 13 false,
  .oppositeDegree true 13 true,
  .oppositeDegree true 13 false,
  .edgeSource true 13 0,
  .edgeTarget true 13 0,
  .edgeSource true 13 1,
  .edgeTarget true 13 2,
  .chosenDegree true 14 true,
  .chosenDegree true 14 false,
  .oppositeDegree true 14 true,
  .oppositeDegree true 14 false,
  .edgeSource true 14 0,
  .edgeSource true 14 1,
  .edgeTarget true 14 1,
  .edgeTarget true 14 2,
  .chosenDegree true 15 false,
  .oppositeDegree true 15 true,
  .edgeTarget true 15 0,
  .edgeTarget true 15 1,
  .edgeTarget true 15 2,
  .directionSum true,
  .totalCap 0,
  .exposedJoint false 0,
  .totalCap 1,
  .totalCap 2,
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
  .exposureLink false 0 3,
  .exposureCap false 0,
  .exposureLink false 2 2,
  .exposureCap false 2,
  .exposureLink false 4 3,
  .exposureLink false 4 0,
  .exposureLink false 4 1,
  .exposureCap false 4,
  .exposureLink false 9 1,
  .exposureLink false 9 2,
  .exposureCap false 9,
  .exposureLink false 10 0,
  .exposureLink false 10 2,
  .exposureCap false 10,
  .exposureLink true 15 2,
  .exposureLink true 15 1,
  .exposureLink true 15 0,
  .exposureCap true 15,
  .exposureLink true 7 2,
  .exposureCap true 7,
  .midpointBank 9 15 13 2 1,
  .midpointJoint 1 7 5 2 1,
  .midpointJoint 2 7 6 2 0,
  .midpointJoint 4 7 5 0 1,
  .midpointJoint 4 7 6 1 0,
  .midpointJoint 9 15 11 1 2,
  .midpointJoint 9 15 13 2 1,
  .midpointJoint 10 15 11 0 2,
  .midpointJoint 10 15 14 2 0,
  .edgeOverlap false 1 0,
  .edgeOverlap false 2 1,
  .edgeOverlap false 4 2,
  .edgeOverlap false 9 0,
  .crossOpposite false 9 1,
  .crossOpposite false 9 2,
  .edgeOverlap false 9 3,
  .crossOpposite false 10 0,
  .edgeOverlap false 10 1,
  .crossOpposite false 10 2,
  .edgeOverlap false 10 3,
  .mixedFree false 3,
  .mixedFiveOpposite false 3,
  .mixedFree false 5,
  .mixedFiveOpposite false 5,
  .mixedFree false 6,
  .mixedFiveOpposite false 6,
  .mixedFree false 8,
  .mixedFiveOpposite false 8,
  .mixedFree false 11,
  .mixedFiveOpposite false 11,
  .mixedFree false 12,
  .mixedFree false 13,
  .mixedFiveOpposite false 13,
  .mixedFree false 14,
  .receiver false 14,
  .mixedFiveOpposite false 14,
  .exposedFree false 0 3,
  .crossOpposite true 7 0,
  .crossOpposite true 7 1,
  .crossOpposite true 7 2,
  .crossOpposite true 15 0,
  .crossOpposite true 15 1,
  .crossOpposite true 15 2,
  .mixedFree true 3,
  .receiver true 3,
  .receiver true 5,
  .receiver true 6,
  .receiver true 8,
  .mixedFree true 11,
  .receiver true 11,
  .mixedFiveOpposite true 11,
  .receiver true 12,
  .receiver true 13,
  .mixedFiveOpposite true 13,
  .receiver true 14,
  .mixedFiveOpposite true 14,
  .nonneg (.opposite false 15),
  .nonneg (.opposite true 0),
  .nonneg (.opposite true 1),
  .nonneg (.opposite true 2),
  .nonneg (.opposite true 4),
  .nonneg (.opposite true 9),
  .nonneg (.opposite true 10),
  .nonneg (.free true 1),
  .nonneg (.free true 2),
  .nonneg (.free true 4),
  .nonneg (.free true 10),
  .nonneg (.edge false 1 0),
  .nonneg (.edge false 2 1),
  .nonneg (.edge false 3 0),
  .nonneg (.edge false 3 1),
  .nonneg (.edge false 3 3),
  .nonneg (.edge false 4 2),
  .nonneg (.edge false 5 0),
  .nonneg (.edge false 5 2),
  .nonneg (.edge false 6 1),
  .nonneg (.edge false 6 2),
  .nonneg (.edge false 7 0),
  .nonneg (.edge false 7 1),
  .nonneg (.edge false 7 2),
  .nonneg (.edge false 7 3),
  .nonneg (.edge false 8 0),
  .nonneg (.edge false 8 1),
  .nonneg (.edge false 8 3),
  .nonneg (.edge false 9 0),
  .nonneg (.edge false 9 3),
  .nonneg (.edge false 10 3),
  .nonneg (.edge false 11 0),
  .nonneg (.edge false 11 1),
  .nonneg (.edge false 11 2),
  .nonneg (.edge false 11 3),
  .nonneg (.edge false 12 0),
  .nonneg (.edge false 12 1),
  .nonneg (.edge false 12 2),
  .nonneg (.edge false 12 3),
  .nonneg (.edge false 13 1),
  .nonneg (.edge false 13 2),
  .nonneg (.edge false 13 3),
  .nonneg (.edge false 14 0),
  .nonneg (.edge false 14 2),
  .nonneg (.edge false 14 3),
  .nonneg (.edge false 15 0),
  .nonneg (.edge false 15 1),
  .nonneg (.edge false 15 2),
  .nonneg (.edge false 15 3),
  .nonneg (.edge true 0 1),
  .nonneg (.edge true 1 1),
  .nonneg (.edge true 1 3),
  .nonneg (.edge true 2 1),
  .nonneg (.edge true 2 3),
  .nonneg (.edge true 3 0),
  .nonneg (.edge true 3 1),
  .nonneg (.edge true 3 2),
  .nonneg (.edge true 4 1),
  .nonneg (.edge true 4 3),
  .nonneg (.edge true 5 1),
  .nonneg (.edge true 5 3),
  .nonneg (.edge true 6 0),
  .nonneg (.edge true 6 1),
  .nonneg (.edge true 6 3),
  .nonneg (.edge true 8 0),
  .nonneg (.edge true 8 1),
  .nonneg (.edge true 8 3),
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
  .nonneg (.edge true 12 3),
  .nonneg (.edge true 13 1),
  .nonneg (.edge true 13 3),
  .nonneg (.edge true 14 0),
  .nonneg (.edge true 14 1),
  .nonneg (.edge true 14 3),
  .nonneg (.mix 3 1 1),
  .nonneg (.mix 3 1 2),
  .nonneg (.mix 3 1 3),
  .nonneg (.mix 3 1 4),
  .nonneg (.mix 3 2 1),
  .nonneg (.mix 3 2 2),
  .nonneg (.mix 3 3 1),
  .nonneg (.mix 3 4 1),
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
  .nonneg (.mix 8 1 1),
  .nonneg (.mix 8 1 2),
  .nonneg (.mix 8 1 3),
  .nonneg (.mix 8 1 4),
  .nonneg (.mix 8 1 5),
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
  .nonneg (.mix 11 5 1),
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
  .nonneg (.mix 14 1 1),
  .nonneg (.mix 14 1 2),
  .nonneg (.mix 14 1 3),
  .nonneg (.mix 14 1 4),
  .nonneg (.mix 14 2 1),
  .nonneg (.mix 14 2 2),
  .nonneg (.mix 14 3 1),
  .nonneg (.mix 14 4 1),
  .chosenZero false 7,
  .chosenZero false 15,
  .chosenZero true 0,
  .chosenZero true 1,
  .chosenZero true 2,
  .chosenZero true 4,
  .chosenZero true 9,
  .chosenZero true 10,
  .chosenUpperMixed true 11,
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

end Q9DisconnectedEightReplay27
