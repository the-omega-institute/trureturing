/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9DisconnectedEightReplay10
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact integer refutation for a disconnected eight-pure representative. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9IntegerProfileReplay
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9DisconnectedRowCatalogue

-- Generated from disconnected-exact.jsonl line 10 by generate.py.
-- Pure false masks [0, 1, 2, 3, 4, 8, 12] and pure true masks [15].
-- Row comments name the source and its explicit colour, mask and axis arguments.
-- Lean checks the annotations against the exact sparse rows and layout.

/-! Verified row and integer certificates for a transverse orbit representative. -/

set_option autoImplicit false

namespace Q9DisconnectedEightReplay10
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
  -- 13 matrix[25] upper · Q9ProfileRows.chosen_degree(false, 1) [equality, left ≤ right]
  ⟨[(1, 3), (65, -1), (100, -1), (101, -1), (102, -1), (103, -1)], 0⟩,
  -- 14 matrix[26] lower · Q9ProfileRows.opposite_degree(false, 1) [equality, right ≤ left]
  ⟨[(33, -3), (65, 1), (96, 1), (109, 1), (118, 1), (135, 1)], 0⟩,
  -- 15 matrix[36] upper · Q9ProfileRows.edge_target(false, 1, 2)
  ⟨[(37, -1), (102, 1)], 0⟩,
  -- 16 matrix[40] upper · Q9ProfileRows.edge_target(false, 1, 3)
  ⟨[(41, -1), (103, 1)], 0⟩,
  -- 17 matrix[43] upper · Q9ProfileRows.chosen_degree(false, 2) [equality, left ≤ right]
  ⟨[(2, 3), (66, -1), (104, -1), (105, -1), (106, -1), (107, -1)], 0⟩,
  -- 18 matrix[44] lower · Q9ProfileRows.opposite_degree(false, 2) [equality, right ≤ left]
  ⟨[(34, -3), (66, 1), (97, 1), (108, 1), (122, 1), (139, 1)], 0⟩,
  -- 19 matrix[54] upper · Q9ProfileRows.edge_target(false, 2, 2)
  ⟨[(38, -1), (106, 1)], 0⟩,
  -- 20 matrix[58] upper · Q9ProfileRows.edge_target(false, 2, 3)
  ⟨[(42, -1), (107, 1)], 0⟩,
  -- 21 matrix[61] lower · Q9ProfileRows.chosen_degree(false, 3) [equality, right ≤ left]
  ⟨[(3, -3), (67, 1), (108, 1), (109, 1), (110, 1), (111, 1)], 0⟩,
  -- 22 matrix[61] upper · Q9ProfileRows.chosen_degree(false, 3) [equality, left ≤ right]
  ⟨[(3, 3), (67, -1), (108, -1), (109, -1), (110, -1), (111, -1)], 0⟩,
  -- 23 matrix[62] lower · Q9ProfileRows.opposite_degree(false, 3) [equality, right ≤ left]
  ⟨[(35, -3), (67, 1), (101, 1), (104, 1), (126, 1), (143, 1)], 0⟩,
  -- 24 matrix[62] upper · Q9ProfileRows.opposite_degree(false, 3) [equality, left ≤ right]
  ⟨[(35, 3), (67, -1), (101, -1), (104, -1), (126, -1), (143, -1)], 0⟩,
  -- 25 matrix[72] upper · Q9ProfileRows.edge_target(false, 3, 2)
  ⟨[(39, -1), (110, 1)], 0⟩,
  -- 26 matrix[76] upper · Q9ProfileRows.edge_target(false, 3, 3)
  ⟨[(43, -1), (111, 1)], 0⟩,
  -- 27 matrix[79] upper · Q9ProfileRows.chosen_degree(false, 4) [equality, left ≤ right]
  ⟨[(4, 3), (68, -1), (112, -1), (113, -1), (114, -1), (115, -1)], 0⟩,
  -- 28 matrix[80] lower · Q9ProfileRows.opposite_degree(false, 4) [equality, right ≤ left]
  ⟨[(36, -3), (68, 1), (98, 1), (116, 1), (121, 1), (147, 1)], 0⟩,
  -- 29 matrix[82] upper · Q9ProfileRows.edge_target(false, 4, 0)
  ⟨[(37, -1), (112, 1)], 0⟩,
  -- 30 matrix[86] upper · Q9ProfileRows.edge_target(false, 4, 1)
  ⟨[(38, -1), (113, 1)], 0⟩,
  -- 31 matrix[97] lower · Q9ProfileRows.chosen_degree(false, 5) [equality, right ≤ left]
  ⟨[(5, -3), (69, 1), (116, 1), (117, 1), (118, 1), (119, 1)], 0⟩,
  -- 32 matrix[98] lower · Q9ProfileRows.opposite_degree(false, 5) [equality, right ≤ left]
  ⟨[(37, -3), (69, 1), (102, 1), (112, 1), (125, 1), (151, 1)], 0⟩,
  -- 33 matrix[98] upper · Q9ProfileRows.opposite_degree(false, 5) [equality, left ≤ right]
  ⟨[(37, 3), (69, -1), (102, -1), (112, -1), (125, -1), (151, -1)], 0⟩,
  -- 34 matrix[104] upper · Q9ProfileRows.edge_target(false, 5, 1)
  ⟨[(39, -1), (117, 1)], 0⟩,
  -- 35 matrix[111] upper · Q9ProfileRows.edge_source(false, 5, 3)
  ⟨[(5, -1), (119, 1)], 0⟩,
  -- 36 matrix[115] lower · Q9ProfileRows.chosen_degree(false, 6) [equality, right ≤ left]
  ⟨[(6, -3), (70, 1), (120, 1), (121, 1), (122, 1), (123, 1)], 0⟩,
  -- 37 matrix[116] lower · Q9ProfileRows.opposite_degree(false, 6) [equality, right ≤ left]
  ⟨[(38, -3), (70, 1), (106, 1), (113, 1), (124, 1), (155, 1)], 0⟩,
  -- 38 matrix[116] upper · Q9ProfileRows.opposite_degree(false, 6) [equality, left ≤ right]
  ⟨[(38, 3), (70, -1), (106, -1), (113, -1), (124, -1), (155, -1)], 0⟩,
  -- 39 matrix[133] lower · Q9ProfileRows.chosen_degree(false, 7) [equality, right ≤ left]
  ⟨[(7, -3), (71, 1), (124, 1), (125, 1), (126, 1), (127, 1)], 0⟩,
  -- 40 matrix[133] upper · Q9ProfileRows.chosen_degree(false, 7) [equality, left ≤ right]
  ⟨[(7, 3), (71, -1), (124, -1), (125, -1), (126, -1), (127, -1)], 0⟩,
  -- 41 matrix[134] upper · Q9ProfileRows.opposite_degree(false, 7) [equality, left ≤ right]
  ⟨[(39, 3), (71, -1), (110, -1), (117, -1), (120, -1), (159, -1)], 0⟩,
  -- 42 matrix[148] upper · Q9ProfileRows.edge_target(false, 7, 3)
  ⟨[(47, -1), (127, 1)], 0⟩,
  -- 43 matrix[151] upper · Q9ProfileRows.chosen_degree(false, 8) [equality, left ≤ right]
  ⟨[(8, 3), (72, -1), (128, -1), (129, -1), (130, -1), (131, -1)], 0⟩,
  -- 44 matrix[152] lower · Q9ProfileRows.opposite_degree(false, 8) [equality, right ≤ left]
  ⟨[(40, -3), (72, 1), (99, 1), (132, 1), (137, 1), (146, 1)], 0⟩,
  -- 45 matrix[154] upper · Q9ProfileRows.edge_target(false, 8, 0)
  ⟨[(41, -1), (128, 1)], 0⟩,
  -- 46 matrix[158] upper · Q9ProfileRows.edge_target(false, 8, 1)
  ⟨[(42, -1), (129, 1)], 0⟩,
  -- 47 matrix[169] lower · Q9ProfileRows.chosen_degree(false, 9) [equality, right ≤ left]
  ⟨[(9, -3), (73, 1), (132, 1), (133, 1), (134, 1), (135, 1)], 0⟩,
  -- 48 matrix[170] lower · Q9ProfileRows.opposite_degree(false, 9) [equality, right ≤ left]
  ⟨[(41, -3), (73, 1), (103, 1), (128, 1), (141, 1), (150, 1)], 0⟩,
  -- 49 matrix[170] upper · Q9ProfileRows.opposite_degree(false, 9) [equality, left ≤ right]
  ⟨[(41, 3), (73, -1), (103, -1), (128, -1), (141, -1), (150, -1)], 0⟩,
  -- 50 matrix[187] lower · Q9ProfileRows.chosen_degree(false, 10) [equality, right ≤ left]
  ⟨[(10, -3), (74, 1), (136, 1), (137, 1), (138, 1), (139, 1)], 0⟩,
  -- 51 matrix[188] lower · Q9ProfileRows.opposite_degree(false, 10) [equality, right ≤ left]
  ⟨[(42, -3), (74, 1), (107, 1), (129, 1), (140, 1), (154, 1)], 0⟩,
  -- 52 matrix[188] upper · Q9ProfileRows.opposite_degree(false, 10) [equality, left ≤ right]
  ⟨[(42, 3), (74, -1), (107, -1), (129, -1), (140, -1), (154, -1)], 0⟩,
  -- 53 matrix[189] upper · Q9ProfileRows.edge_source(false, 10, 0)
  ⟨[(10, -1), (136, 1)], 0⟩,
  -- 54 matrix[190] upper · Q9ProfileRows.edge_target(false, 10, 0)
  ⟨[(43, -1), (136, 1)], 0⟩,
  -- 55 matrix[197] upper · Q9ProfileRows.edge_source(false, 10, 2)
  ⟨[(10, -1), (138, 1)], 0⟩,
  -- 56 matrix[205] lower · Q9ProfileRows.chosen_degree(false, 11) [equality, right ≤ left]
  ⟨[(11, -3), (75, 1), (140, 1), (141, 1), (142, 1), (143, 1)], 0⟩,
  -- 57 matrix[206] lower · Q9ProfileRows.opposite_degree(false, 11) [equality, right ≤ left]
  ⟨[(43, -3), (75, 1), (111, 1), (133, 1), (136, 1), (158, 1)], 0⟩,
  -- 58 matrix[206] upper · Q9ProfileRows.opposite_degree(false, 11) [equality, left ≤ right]
  ⟨[(43, 3), (75, -1), (111, -1), (133, -1), (136, -1), (158, -1)], 0⟩,
  -- 59 matrix[216] upper · Q9ProfileRows.edge_target(false, 11, 2)
  ⟨[(47, -1), (142, 1)], 0⟩,
  -- 60 matrix[223] lower · Q9ProfileRows.chosen_degree(false, 12) [equality, right ≤ left]
  ⟨[(12, -3), (76, 1), (144, 1), (145, 1), (146, 1), (147, 1)], 0⟩,
  -- 61 matrix[223] upper · Q9ProfileRows.chosen_degree(false, 12) [equality, left ≤ right]
  ⟨[(12, 3), (76, -1), (144, -1), (145, -1), (146, -1), (147, -1)], 0⟩,
  -- 62 matrix[224] lower · Q9ProfileRows.opposite_degree(false, 12) [equality, right ≤ left]
  ⟨[(44, -3), (76, 1), (115, 1), (130, 1), (148, 1), (153, 1)], 0⟩,
  -- 63 matrix[224] upper · Q9ProfileRows.opposite_degree(false, 12) [equality, left ≤ right]
  ⟨[(44, 3), (76, -1), (115, -1), (130, -1), (148, -1), (153, -1)], 0⟩,
  -- 64 matrix[226] upper · Q9ProfileRows.edge_target(false, 12, 0)
  ⟨[(45, -1), (144, 1)], 0⟩,
  -- 65 matrix[230] upper · Q9ProfileRows.edge_target(false, 12, 1)
  ⟨[(46, -1), (145, 1)], 0⟩,
  -- 66 matrix[241] lower · Q9ProfileRows.chosen_degree(false, 13) [equality, right ≤ left]
  ⟨[(13, -3), (77, 1), (148, 1), (149, 1), (150, 1), (151, 1)], 0⟩,
  -- 67 matrix[241] upper · Q9ProfileRows.chosen_degree(false, 13) [equality, left ≤ right]
  ⟨[(13, 3), (77, -1), (148, -1), (149, -1), (150, -1), (151, -1)], 0⟩,
  -- 68 matrix[242] lower · Q9ProfileRows.opposite_degree(false, 13) [equality, right ≤ left]
  ⟨[(45, -3), (77, 1), (119, 1), (134, 1), (144, 1), (157, 1)], 0⟩,
  -- 69 matrix[242] upper · Q9ProfileRows.opposite_degree(false, 13) [equality, left ≤ right]
  ⟨[(45, 3), (77, -1), (119, -1), (134, -1), (144, -1), (157, -1)], 0⟩,
  -- 70 matrix[248] upper · Q9ProfileRows.edge_target(false, 13, 1)
  ⟨[(47, -1), (149, 1)], 0⟩,
  -- 71 matrix[251] upper · Q9ProfileRows.edge_source(false, 13, 2)
  ⟨[(13, -1), (150, 1)], 0⟩,
  -- 72 matrix[259] lower · Q9ProfileRows.chosen_degree(false, 14) [equality, right ≤ left]
  ⟨[(14, -3), (78, 1), (152, 1), (153, 1), (154, 1), (155, 1)], 0⟩,
  -- 73 matrix[260] upper · Q9ProfileRows.opposite_degree(false, 14) [equality, left ≤ right]
  ⟨[(46, 3), (78, -1), (123, -1), (138, -1), (145, -1), (156, -1)], 0⟩,
  -- 74 matrix[262] upper · Q9ProfileRows.edge_target(false, 14, 0)
  ⟨[(47, -1), (152, 1)], 0⟩,
  -- 75 matrix[273] upper · Q9ProfileRows.edge_source(false, 14, 3)
  ⟨[(14, -1), (155, 1)], 0⟩,
  -- 76 matrix[277] lower · Q9ProfileRows.chosen_degree(false, 15) [equality, right ≤ left]
  ⟨[(15, -3), (79, 1), (156, 1), (157, 1), (158, 1), (159, 1)], 0⟩,
  -- 77 matrix[278] upper · Q9ProfileRows.opposite_degree(false, 15) [equality, left ≤ right]
  ⟨[(47, 3), (79, -1), (127, -1), (142, -1), (149, -1), (152, -1)], 0⟩,
  -- 78 matrix[283] upper · Q9ProfileRows.edge_source(false, 15, 1)
  ⟨[(15, -1), (157, 1)], 0⟩,
  -- 79 matrix[287] upper · Q9ProfileRows.edge_source(false, 15, 2)
  ⟨[(15, -1), (158, 1)], 0⟩,
  -- 80 matrix[291] upper · Q9ProfileRows.edge_source(false, 15, 3)
  ⟨[(15, -1), (159, 1)], 0⟩,
  -- 81 matrix[295] lower · Q9ProfileRows.chosen_sum(true) [equality, right ≤ left]
  ⟨[(16, -1), (17, -1), (18, -1), (19, -1), (20, -1), (21, -1), (22, -1), (23, -1), (24, -1), (25, -1), (26, -1), (27, -1), (28, -1), (29, -1), (30, -1), (31, -1), (225, 3)], 0⟩,
  -- 82 matrix[296] lower · Q9ProfileRows.opposite_sum(true) [equality, right ≤ left]
  ⟨[(48, -1), (49, -1), (50, -1), (51, -1), (52, -1), (53, -1), (54, -1), (55, -1), (56, -1), (57, -1), (58, -1), (59, -1), (60, -1), (61, -1), (62, -1), (63, -1), (225, 3)], 0⟩,
  -- 83 matrix[297] upper · Q9ProfileRows.free_sum(true) [equality, left ≤ right]
  ⟨[(80, 1), (81, 1), (82, 1), (83, 1), (84, 1), (85, 1), (86, 1), (87, 1), (88, 1), (89, 1), (90, 1), (91, 1), (92, 1), (93, 1), (94, 1), (95, 1), (225, -5)], 0⟩,
  -- 84 matrix[298] lower · Q9ProfileRows.edge_sum(true, 0) [equality, right ≤ left]
  ⟨[(160, -1), (164, -1), (168, -1), (172, -1), (176, -1), (180, -1), (184, -1), (188, -1), (192, -1), (196, -1), (200, -1), (204, -1), (208, -1), (212, -1), (216, -1), (220, -1), (225, 1)], 0⟩,
  -- 85 matrix[299] lower · Q9ProfileRows.edge_sum(true, 1) [equality, right ≤ left]
  ⟨[(161, -1), (165, -1), (169, -1), (173, -1), (177, -1), (181, -1), (185, -1), (189, -1), (193, -1), (197, -1), (201, -1), (205, -1), (209, -1), (213, -1), (217, -1), (221, -1), (225, 1)], 0⟩,
  -- 86 matrix[300] lower · Q9ProfileRows.edge_sum(true, 2) [equality, right ≤ left]
  ⟨[(162, -1), (166, -1), (170, -1), (174, -1), (178, -1), (182, -1), (186, -1), (190, -1), (194, -1), (198, -1), (202, -1), (206, -1), (210, -1), (214, -1), (218, -1), (222, -1), (225, 1)], 0⟩,
  -- 87 matrix[300] upper · Q9ProfileRows.edge_sum(true, 2) [equality, left ≤ right]
  ⟨[(162, 1), (166, 1), (170, 1), (174, 1), (178, 1), (182, 1), (186, 1), (190, 1), (194, 1), (198, 1), (202, 1), (206, 1), (210, 1), (214, 1), (218, 1), (222, 1), (225, -1)], 0⟩,
  -- 88 matrix[301] lower · Q9ProfileRows.edge_sum(true, 3) [equality, right ≤ left]
  ⟨[(163, -1), (167, -1), (171, -1), (175, -1), (179, -1), (183, -1), (187, -1), (191, -1), (195, -1), (199, -1), (203, -1), (207, -1), (211, -1), (215, -1), (219, -1), (223, -1), (225, 1)], 0⟩,
  -- 89 matrix[302] upper · Q9ProfileRows.chosen_degree(true, 0) [equality, left ≤ right]
  ⟨[(16, 3), (80, -1), (160, -1), (161, -1), (162, -1), (163, -1)], 0⟩,
  -- 90 matrix[303] lower · Q9ProfileRows.opposite_degree(true, 0) [equality, right ≤ left]
  ⟨[(48, -3), (80, 1), (164, 1), (169, 1), (178, 1), (195, 1)], 0⟩,
  -- 91 matrix[305] upper · Q9ProfileRows.edge_target(true, 0, 0)
  ⟨[(49, -1), (160, 1)], 0⟩,
  -- 92 matrix[308] upper · Q9ProfileRows.edge_source(true, 0, 1)
  ⟨[(16, -1), (161, 1)], 0⟩,
  -- 93 matrix[309] upper · Q9ProfileRows.edge_target(true, 0, 1)
  ⟨[(50, -1), (161, 1)], 0⟩,
  -- 94 matrix[313] upper · Q9ProfileRows.edge_target(true, 0, 2)
  ⟨[(52, -1), (162, 1)], 0⟩,
  -- 95 matrix[316] upper · Q9ProfileRows.edge_source(true, 0, 3)
  ⟨[(16, -1), (163, 1)], 0⟩,
  -- 96 matrix[317] upper · Q9ProfileRows.edge_target(true, 0, 3)
  ⟨[(56, -1), (163, 1)], 0⟩,
  -- 97 matrix[320] lower · Q9ProfileRows.chosen_degree(true, 1) [equality, right ≤ left]
  ⟨[(17, -3), (81, 1), (164, 1), (165, 1), (166, 1), (167, 1)], 0⟩,
  -- 98 matrix[321] lower · Q9ProfileRows.opposite_degree(true, 1) [equality, right ≤ left]
  ⟨[(49, -3), (81, 1), (160, 1), (173, 1), (182, 1), (199, 1)], 0⟩,
  -- 99 matrix[323] upper · Q9ProfileRows.edge_target(true, 1, 0)
  ⟨[(48, -1), (164, 1)], 0⟩,
  -- 100 matrix[326] upper · Q9ProfileRows.edge_source(true, 1, 1)
  ⟨[(17, -1), (165, 1)], 0⟩,
  -- 101 matrix[327] upper · Q9ProfileRows.edge_target(true, 1, 1)
  ⟨[(51, -1), (165, 1)], 0⟩,
  -- 102 matrix[330] upper · Q9ProfileRows.edge_source(true, 1, 2)
  ⟨[(17, -1), (166, 1)], 0⟩,
  -- 103 matrix[334] upper · Q9ProfileRows.edge_source(true, 1, 3)
  ⟨[(17, -1), (167, 1)], 0⟩,
  -- 104 matrix[338] lower · Q9ProfileRows.chosen_degree(true, 2) [equality, right ≤ left]
  ⟨[(18, -3), (82, 1), (168, 1), (169, 1), (170, 1), (171, 1)], 0⟩,
  -- 105 matrix[338] upper · Q9ProfileRows.chosen_degree(true, 2) [equality, left ≤ right]
  ⟨[(18, 3), (82, -1), (168, -1), (169, -1), (170, -1), (171, -1)], 0⟩,
  -- 106 matrix[339] lower · Q9ProfileRows.opposite_degree(true, 2) [equality, right ≤ left]
  ⟨[(50, -3), (82, 1), (161, 1), (172, 1), (186, 1), (203, 1)], 0⟩,
  -- 107 matrix[340] upper · Q9ProfileRows.edge_source(true, 2, 0)
  ⟨[(18, -1), (168, 1)], 0⟩,
  -- 108 matrix[341] upper · Q9ProfileRows.edge_target(true, 2, 0)
  ⟨[(51, -1), (168, 1)], 0⟩,
  -- 109 matrix[345] upper · Q9ProfileRows.edge_target(true, 2, 1)
  ⟨[(48, -1), (169, 1)], 0⟩,
  -- 110 matrix[348] upper · Q9ProfileRows.edge_source(true, 2, 2)
  ⟨[(18, -1), (170, 1)], 0⟩,
  -- 111 matrix[352] upper · Q9ProfileRows.edge_source(true, 2, 3)
  ⟨[(18, -1), (171, 1)], 0⟩,
  -- 112 matrix[356] lower · Q9ProfileRows.chosen_degree(true, 3) [equality, right ≤ left]
  ⟨[(19, -3), (83, 1), (172, 1), (173, 1), (174, 1), (175, 1)], 0⟩,
  -- 113 matrix[356] upper · Q9ProfileRows.chosen_degree(true, 3) [equality, left ≤ right]
  ⟨[(19, 3), (83, -1), (172, -1), (173, -1), (174, -1), (175, -1)], 0⟩,
  -- 114 matrix[357] lower · Q9ProfileRows.opposite_degree(true, 3) [equality, right ≤ left]
  ⟨[(51, -3), (83, 1), (165, 1), (168, 1), (190, 1), (207, 1)], 0⟩,
  -- 115 matrix[357] upper · Q9ProfileRows.opposite_degree(true, 3) [equality, left ≤ right]
  ⟨[(51, 3), (83, -1), (165, -1), (168, -1), (190, -1), (207, -1)], 0⟩,
  -- 116 matrix[359] upper · Q9ProfileRows.edge_target(true, 3, 0)
  ⟨[(50, -1), (172, 1)], 0⟩,
  -- 117 matrix[363] upper · Q9ProfileRows.edge_target(true, 3, 1)
  ⟨[(49, -1), (173, 1)], 0⟩,
  -- 118 matrix[366] upper · Q9ProfileRows.edge_source(true, 3, 2)
  ⟨[(19, -1), (174, 1)], 0⟩,
  -- 119 matrix[370] upper · Q9ProfileRows.edge_source(true, 3, 3)
  ⟨[(19, -1), (175, 1)], 0⟩,
  -- 120 matrix[374] lower · Q9ProfileRows.chosen_degree(true, 4) [equality, right ≤ left]
  ⟨[(20, -3), (84, 1), (176, 1), (177, 1), (178, 1), (179, 1)], 0⟩,
  -- 121 matrix[374] upper · Q9ProfileRows.chosen_degree(true, 4) [equality, left ≤ right]
  ⟨[(20, 3), (84, -1), (176, -1), (177, -1), (178, -1), (179, -1)], 0⟩,
  -- 122 matrix[375] lower · Q9ProfileRows.opposite_degree(true, 4) [equality, right ≤ left]
  ⟨[(52, -3), (84, 1), (162, 1), (180, 1), (185, 1), (211, 1)], 0⟩,
  -- 123 matrix[376] upper · Q9ProfileRows.edge_source(true, 4, 0)
  ⟨[(20, -1), (176, 1)], 0⟩,
  -- 124 matrix[380] upper · Q9ProfileRows.edge_source(true, 4, 1)
  ⟨[(20, -1), (177, 1)], 0⟩,
  -- 125 matrix[385] upper · Q9ProfileRows.edge_target(true, 4, 2)
  ⟨[(48, -1), (178, 1)], 0⟩,
  -- 126 matrix[388] upper · Q9ProfileRows.edge_source(true, 4, 3)
  ⟨[(20, -1), (179, 1)], 0⟩,
  -- 127 matrix[389] upper · Q9ProfileRows.edge_target(true, 4, 3)
  ⟨[(60, -1), (179, 1)], 0⟩,
  -- 128 matrix[392] lower · Q9ProfileRows.chosen_degree(true, 5) [equality, right ≤ left]
  ⟨[(21, -3), (85, 1), (180, 1), (181, 1), (182, 1), (183, 1)], 0⟩,
  -- 129 matrix[392] upper · Q9ProfileRows.chosen_degree(true, 5) [equality, left ≤ right]
  ⟨[(21, 3), (85, -1), (180, -1), (181, -1), (182, -1), (183, -1)], 0⟩,
  -- 130 matrix[393] upper · Q9ProfileRows.opposite_degree(true, 5) [equality, left ≤ right]
  ⟨[(53, 3), (85, -1), (166, -1), (176, -1), (189, -1), (215, -1)], 0⟩,
  -- 131 matrix[395] upper · Q9ProfileRows.edge_target(true, 5, 0)
  ⟨[(52, -1), (180, 1)], 0⟩,
  -- 132 matrix[398] upper · Q9ProfileRows.edge_source(true, 5, 1)
  ⟨[(21, -1), (181, 1)], 0⟩,
  -- 133 matrix[403] upper · Q9ProfileRows.edge_target(true, 5, 2)
  ⟨[(49, -1), (182, 1)], 0⟩,
  -- 134 matrix[406] upper · Q9ProfileRows.edge_source(true, 5, 3)
  ⟨[(21, -1), (183, 1)], 0⟩,
  -- 135 matrix[410] lower · Q9ProfileRows.chosen_degree(true, 6) [equality, right ≤ left]
  ⟨[(22, -3), (86, 1), (184, 1), (185, 1), (186, 1), (187, 1)], 0⟩,
  -- 136 matrix[410] upper · Q9ProfileRows.chosen_degree(true, 6) [equality, left ≤ right]
  ⟨[(22, 3), (86, -1), (184, -1), (185, -1), (186, -1), (187, -1)], 0⟩,
  -- 137 matrix[411] lower · Q9ProfileRows.opposite_degree(true, 6) [equality, right ≤ left]
  ⟨[(54, -3), (86, 1), (170, 1), (177, 1), (188, 1), (219, 1)], 0⟩,
  -- 138 matrix[411] upper · Q9ProfileRows.opposite_degree(true, 6) [equality, left ≤ right]
  ⟨[(54, 3), (86, -1), (170, -1), (177, -1), (188, -1), (219, -1)], 0⟩,
  -- 139 matrix[412] upper · Q9ProfileRows.edge_source(true, 6, 0)
  ⟨[(22, -1), (184, 1)], 0⟩,
  -- 140 matrix[417] upper · Q9ProfileRows.edge_target(true, 6, 1)
  ⟨[(52, -1), (185, 1)], 0⟩,
  -- 141 matrix[421] upper · Q9ProfileRows.edge_target(true, 6, 2)
  ⟨[(50, -1), (186, 1)], 0⟩,
  -- 142 matrix[424] upper · Q9ProfileRows.edge_source(true, 6, 3)
  ⟨[(22, -1), (187, 1)], 0⟩,
  -- 143 matrix[428] lower · Q9ProfileRows.chosen_degree(true, 7) [equality, right ≤ left]
  ⟨[(23, -3), (87, 1), (188, 1), (189, 1), (190, 1), (191, 1)], 0⟩,
  -- 144 matrix[429] lower · Q9ProfileRows.opposite_degree(true, 7) [equality, right ≤ left]
  ⟨[(55, -3), (87, 1), (174, 1), (181, 1), (184, 1), (223, 1)], 0⟩,
  -- 145 matrix[429] upper · Q9ProfileRows.opposite_degree(true, 7) [equality, left ≤ right]
  ⟨[(55, 3), (87, -1), (174, -1), (181, -1), (184, -1), (223, -1)], 0⟩,
  -- 146 matrix[431] upper · Q9ProfileRows.edge_target(true, 7, 0)
  ⟨[(54, -1), (188, 1)], 0⟩,
  -- 147 matrix[435] upper · Q9ProfileRows.edge_target(true, 7, 1)
  ⟨[(53, -1), (189, 1)], 0⟩,
  -- 148 matrix[439] upper · Q9ProfileRows.edge_target(true, 7, 2)
  ⟨[(51, -1), (190, 1)], 0⟩,
  -- 149 matrix[446] lower · Q9ProfileRows.chosen_degree(true, 8) [equality, right ≤ left]
  ⟨[(24, -3), (88, 1), (192, 1), (193, 1), (194, 1), (195, 1)], 0⟩,
  -- 150 matrix[446] upper · Q9ProfileRows.chosen_degree(true, 8) [equality, left ≤ right]
  ⟨[(24, 3), (88, -1), (192, -1), (193, -1), (194, -1), (195, -1)], 0⟩,
  -- 151 matrix[447] lower · Q9ProfileRows.opposite_degree(true, 8) [equality, right ≤ left]
  ⟨[(56, -3), (88, 1), (163, 1), (196, 1), (201, 1), (210, 1)], 0⟩,
  -- 152 matrix[448] upper · Q9ProfileRows.edge_source(true, 8, 0)
  ⟨[(24, -1), (192, 1)], 0⟩,
  -- 153 matrix[452] upper · Q9ProfileRows.edge_source(true, 8, 1)
  ⟨[(24, -1), (193, 1)], 0⟩,
  -- 154 matrix[457] upper · Q9ProfileRows.edge_target(true, 8, 2)
  ⟨[(60, -1), (194, 1)], 0⟩,
  -- 155 matrix[461] upper · Q9ProfileRows.edge_target(true, 8, 3)
  ⟨[(48, -1), (195, 1)], 0⟩,
  -- 156 matrix[464] lower · Q9ProfileRows.chosen_degree(true, 9) [equality, right ≤ left]
  ⟨[(25, -3), (89, 1), (196, 1), (197, 1), (198, 1), (199, 1)], 0⟩,
  -- 157 matrix[464] upper · Q9ProfileRows.chosen_degree(true, 9) [equality, left ≤ right]
  ⟨[(25, 3), (89, -1), (196, -1), (197, -1), (198, -1), (199, -1)], 0⟩,
  -- 158 matrix[465] upper · Q9ProfileRows.opposite_degree(true, 9) [equality, left ≤ right]
  ⟨[(57, 3), (89, -1), (167, -1), (192, -1), (205, -1), (214, -1)], 0⟩,
  -- 159 matrix[467] upper · Q9ProfileRows.edge_target(true, 9, 0)
  ⟨[(56, -1), (196, 1)], 0⟩,
  -- 160 matrix[470] upper · Q9ProfileRows.edge_source(true, 9, 1)
  ⟨[(25, -1), (197, 1)], 0⟩,
  -- 161 matrix[474] upper · Q9ProfileRows.edge_source(true, 9, 2)
  ⟨[(25, -1), (198, 1)], 0⟩,
  -- 162 matrix[479] upper · Q9ProfileRows.edge_target(true, 9, 3)
  ⟨[(49, -1), (199, 1)], 0⟩,
  -- 163 matrix[482] lower · Q9ProfileRows.chosen_degree(true, 10) [equality, right ≤ left]
  ⟨[(26, -3), (90, 1), (200, 1), (201, 1), (202, 1), (203, 1)], 0⟩,
  -- 164 matrix[482] upper · Q9ProfileRows.chosen_degree(true, 10) [equality, left ≤ right]
  ⟨[(26, 3), (90, -1), (200, -1), (201, -1), (202, -1), (203, -1)], 0⟩,
  -- 165 matrix[483] upper · Q9ProfileRows.opposite_degree(true, 10) [equality, left ≤ right]
  ⟨[(58, 3), (90, -1), (171, -1), (193, -1), (204, -1), (218, -1)], 0⟩,
  -- 166 matrix[484] upper · Q9ProfileRows.edge_source(true, 10, 0)
  ⟨[(26, -1), (200, 1)], 0⟩,
  -- 167 matrix[489] upper · Q9ProfileRows.edge_target(true, 10, 1)
  ⟨[(56, -1), (201, 1)], 0⟩,
  -- 168 matrix[492] upper · Q9ProfileRows.edge_source(true, 10, 2)
  ⟨[(26, -1), (202, 1)], 0⟩,
  -- 169 matrix[497] upper · Q9ProfileRows.edge_target(true, 10, 3)
  ⟨[(50, -1), (203, 1)], 0⟩,
  -- 170 matrix[500] lower · Q9ProfileRows.chosen_degree(true, 11) [equality, right ≤ left]
  ⟨[(27, -3), (91, 1), (204, 1), (205, 1), (206, 1), (207, 1)], 0⟩,
  -- 171 matrix[500] upper · Q9ProfileRows.chosen_degree(true, 11) [equality, left ≤ right]
  ⟨[(27, 3), (91, -1), (204, -1), (205, -1), (206, -1), (207, -1)], 0⟩,
  -- 172 matrix[501] lower · Q9ProfileRows.opposite_degree(true, 11) [equality, right ≤ left]
  ⟨[(59, -3), (91, 1), (175, 1), (197, 1), (200, 1), (222, 1)], 0⟩,
  -- 173 matrix[501] upper · Q9ProfileRows.opposite_degree(true, 11) [equality, left ≤ right]
  ⟨[(59, 3), (91, -1), (175, -1), (197, -1), (200, -1), (222, -1)], 0⟩,
  -- 174 matrix[502] upper · Q9ProfileRows.edge_source(true, 11, 0)
  ⟨[(27, -1), (204, 1)], 0⟩,
  -- 175 matrix[503] upper · Q9ProfileRows.edge_target(true, 11, 0)
  ⟨[(58, -1), (204, 1)], 0⟩,
  -- 176 matrix[506] upper · Q9ProfileRows.edge_source(true, 11, 1)
  ⟨[(27, -1), (205, 1)], 0⟩,
  -- 177 matrix[507] upper · Q9ProfileRows.edge_target(true, 11, 1)
  ⟨[(57, -1), (205, 1)], 0⟩,
  -- 178 matrix[515] upper · Q9ProfileRows.edge_target(true, 11, 3)
  ⟨[(51, -1), (207, 1)], 0⟩,
  -- 179 matrix[518] upper · Q9ProfileRows.chosen_degree(true, 12) [equality, left ≤ right]
  ⟨[(28, 3), (92, -1), (208, -1), (209, -1), (210, -1), (211, -1)], 0⟩,
  -- 180 matrix[519] lower · Q9ProfileRows.opposite_degree(true, 12) [equality, right ≤ left]
  ⟨[(60, -3), (92, 1), (179, 1), (194, 1), (212, 1), (217, 1)], 0⟩,
  -- 181 matrix[520] upper · Q9ProfileRows.edge_source(true, 12, 0)
  ⟨[(28, -1), (208, 1)], 0⟩,
  -- 182 matrix[524] upper · Q9ProfileRows.edge_source(true, 12, 1)
  ⟨[(28, -1), (209, 1)], 0⟩,
  -- 183 matrix[529] upper · Q9ProfileRows.edge_target(true, 12, 2)
  ⟨[(56, -1), (210, 1)], 0⟩,
  -- 184 matrix[532] upper · Q9ProfileRows.edge_source(true, 12, 3)
  ⟨[(28, -1), (211, 1)], 0⟩,
  -- 185 matrix[533] upper · Q9ProfileRows.edge_target(true, 12, 3)
  ⟨[(52, -1), (211, 1)], 0⟩,
  -- 186 matrix[536] lower · Q9ProfileRows.chosen_degree(true, 13) [equality, right ≤ left]
  ⟨[(29, -3), (93, 1), (212, 1), (213, 1), (214, 1), (215, 1)], 0⟩,
  -- 187 matrix[536] upper · Q9ProfileRows.chosen_degree(true, 13) [equality, left ≤ right]
  ⟨[(29, 3), (93, -1), (212, -1), (213, -1), (214, -1), (215, -1)], 0⟩,
  -- 188 matrix[537] lower · Q9ProfileRows.opposite_degree(true, 13) [equality, right ≤ left]
  ⟨[(61, -3), (93, 1), (183, 1), (198, 1), (208, 1), (221, 1)], 0⟩,
  -- 189 matrix[537] upper · Q9ProfileRows.opposite_degree(true, 13) [equality, left ≤ right]
  ⟨[(61, 3), (93, -1), (183, -1), (198, -1), (208, -1), (221, -1)], 0⟩,
  -- 190 matrix[539] upper · Q9ProfileRows.edge_target(true, 13, 0)
  ⟨[(60, -1), (212, 1)], 0⟩,
  -- 191 matrix[542] upper · Q9ProfileRows.edge_source(true, 13, 1)
  ⟨[(29, -1), (213, 1)], 0⟩,
  -- 192 matrix[546] upper · Q9ProfileRows.edge_source(true, 13, 2)
  ⟨[(29, -1), (214, 1)], 0⟩,
  -- 193 matrix[547] upper · Q9ProfileRows.edge_target(true, 13, 2)
  ⟨[(57, -1), (214, 1)], 0⟩,
  -- 194 matrix[550] upper · Q9ProfileRows.edge_source(true, 13, 3)
  ⟨[(29, -1), (215, 1)], 0⟩,
  -- 195 matrix[551] upper · Q9ProfileRows.edge_target(true, 13, 3)
  ⟨[(53, -1), (215, 1)], 0⟩,
  -- 196 matrix[554] lower · Q9ProfileRows.chosen_degree(true, 14) [equality, right ≤ left]
  ⟨[(30, -3), (94, 1), (216, 1), (217, 1), (218, 1), (219, 1)], 0⟩,
  -- 197 matrix[554] upper · Q9ProfileRows.chosen_degree(true, 14) [equality, left ≤ right]
  ⟨[(30, 3), (94, -1), (216, -1), (217, -1), (218, -1), (219, -1)], 0⟩,
  -- 198 matrix[555] lower · Q9ProfileRows.opposite_degree(true, 14) [equality, right ≤ left]
  ⟨[(62, -3), (94, 1), (187, 1), (202, 1), (209, 1), (220, 1)], 0⟩,
  -- 199 matrix[555] upper · Q9ProfileRows.opposite_degree(true, 14) [equality, left ≤ right]
  ⟨[(62, 3), (94, -1), (187, -1), (202, -1), (209, -1), (220, -1)], 0⟩,
  -- 200 matrix[556] upper · Q9ProfileRows.edge_source(true, 14, 0)
  ⟨[(30, -1), (216, 1)], 0⟩,
  -- 201 matrix[561] upper · Q9ProfileRows.edge_target(true, 14, 1)
  ⟨[(60, -1), (217, 1)], 0⟩,
  -- 202 matrix[565] upper · Q9ProfileRows.edge_target(true, 14, 2)
  ⟨[(58, -1), (218, 1)], 0⟩,
  -- 203 matrix[568] upper · Q9ProfileRows.edge_source(true, 14, 3)
  ⟨[(30, -1), (219, 1)], 0⟩,
  -- 204 matrix[569] upper · Q9ProfileRows.edge_target(true, 14, 3)
  ⟨[(54, -1), (219, 1)], 0⟩,
  -- 205 matrix[572] upper · Q9ProfileRows.chosen_degree(true, 15) [equality, left ≤ right]
  ⟨[(31, 3), (95, -1), (220, -1), (221, -1), (222, -1), (223, -1)], 0⟩,
  -- 206 matrix[573] lower · Q9ProfileRows.opposite_degree(true, 15) [equality, right ≤ left]
  ⟨[(63, -3), (95, 1), (191, 1), (206, 1), (213, 1), (216, 1)], 0⟩,
  -- 207 matrix[575] upper · Q9ProfileRows.edge_target(true, 15, 0)
  ⟨[(62, -1), (220, 1)], 0⟩,
  -- 208 matrix[579] upper · Q9ProfileRows.edge_target(true, 15, 1)
  ⟨[(61, -1), (221, 1)], 0⟩,
  -- 209 matrix[583] upper · Q9ProfileRows.edge_target(true, 15, 2)
  ⟨[(59, -1), (222, 1)], 0⟩,
  -- 210 matrix[587] upper · Q9ProfileRows.edge_target(true, 15, 3)
  ⟨[(55, -1), (223, 1)], 0⟩,
  -- 211 matrix[590] lower · Q9ProfileRows.direction_sum() [equality, right ≤ left]
  ⟨[(224, -1), (225, -1)], -43⟩,
  -- 212 matrix[591] upper · Q9ProfileRows.total_cap(0)
  ⟨[(0, 1), (16, 1), (32, 1), (48, 1)], 17⟩,
  -- 213 matrix[593] upper · Q9ProfileRows.total_cap(1)
  ⟨[(1, 1), (17, 1), (33, 1), (49, 1)], 17⟩,
  -- 214 matrix[596] upper · Q9ProfileRows.total_cap(2)
  ⟨[(2, 1), (18, 1), (34, 1), (50, 1)], 17⟩,
  -- 215 matrix[597] upper · Q9ProfileRows.exposed_joint_cap(false, 2)
  ⟨[(2, 2), (18, 2), (34, 1), (50, 1)], 29⟩,
  -- 216 matrix[599] upper · Q9ProfileRows.total_cap(3)
  ⟨[(3, 1), (19, 1), (35, 1), (51, 1)], 17⟩,
  -- 217 matrix[602] upper · Q9ProfileRows.total_cap(4)
  ⟨[(4, 1), (20, 1), (36, 1), (52, 1)], 17⟩,
  -- 218 matrix[606] upper · Q9ProfileRows.mixed_one_hot(5) [equality, left ≤ right]
  ⟨[(226, 1), (227, 1), (228, 1), (229, 1), (230, 1), (231, 1), (232, 1), (233, 1), (234, 1), (235, 1)], 1⟩,
  -- 219 matrix[607] upper · Q9ProfileRows.mixed_chosen(false, 5) [equality, left ≤ right]
  ⟨[(5, 1), (226, -1), (227, -1), (228, -1), (229, -1), (230, -1), (231, -2), (232, -2), (233, -3), (234, -4), (235, -5)], 0⟩,
  -- 220 matrix[608] upper · Q9ProfileRows.mixed_chosen(true, 5) [equality, left ≤ right]
  ⟨[(21, 1), (226, -1), (227, -2), (228, -3), (229, -4), (230, -5), (231, -1), (232, -2), (233, -1), (234, -1), (235, -1)], 0⟩,
  -- 221 matrix[609] upper · Q9ProfileRows.mixed_opposite_cap(5)
  ⟨[(37, 1), (53, 1), (226, -15), (227, -14), (228, -13), (229, -11), (230, -9), (231, -14), (232, -13), (233, -13), (234, -11), (235, -9)], 0⟩,
  -- 222 matrix[611] upper · Q9ProfileRows.mixed_one_hot(6) [equality, left ≤ right]
  ⟨[(236, 1), (237, 1), (238, 1), (239, 1), (240, 1), (241, 1), (242, 1), (243, 1), (244, 1), (245, 1)], 1⟩,
  -- 223 matrix[612] upper · Q9ProfileRows.mixed_chosen(false, 6) [equality, left ≤ right]
  ⟨[(6, 1), (236, -1), (237, -1), (238, -1), (239, -1), (240, -1), (241, -2), (242, -2), (243, -3), (244, -4), (245, -5)], 0⟩,
  -- 224 matrix[613] upper · Q9ProfileRows.mixed_chosen(true, 6) [equality, left ≤ right]
  ⟨[(22, 1), (236, -1), (237, -2), (238, -3), (239, -4), (240, -5), (241, -1), (242, -2), (243, -1), (244, -1), (245, -1)], 0⟩,
  -- 225 matrix[614] upper · Q9ProfileRows.mixed_opposite_cap(6)
  ⟨[(38, 1), (54, 1), (236, -15), (237, -14), (238, -13), (239, -11), (240, -9), (241, -14), (242, -13), (243, -13), (244, -11), (245, -9)], 0⟩,
  -- 226 matrix[616] upper · Q9ProfileRows.mixed_one_hot(7) [equality, left ≤ right]
  ⟨[(246, 1), (247, 1), (248, 1), (249, 1), (250, 1), (251, 1), (252, 1), (253, 1), (254, 1), (255, 1)], 1⟩,
  -- 227 matrix[617] upper · Q9ProfileRows.mixed_chosen(false, 7) [equality, left ≤ right]
  ⟨[(7, 1), (246, -1), (247, -1), (248, -1), (249, -1), (250, -1), (251, -2), (252, -2), (253, -3), (254, -4), (255, -5)], 0⟩,
  -- 228 matrix[618] upper · Q9ProfileRows.mixed_chosen(true, 7) [equality, left ≤ right]
  ⟨[(23, 1), (246, -1), (247, -2), (248, -3), (249, -4), (250, -5), (251, -1), (252, -2), (253, -1), (254, -1), (255, -1)], 0⟩,
  -- 229 matrix[619] upper · Q9ProfileRows.mixed_opposite_cap(7)
  ⟨[(39, 1), (55, 1), (246, -15), (247, -14), (248, -13), (249, -11), (250, -9), (251, -14), (252, -13), (253, -13), (254, -11), (255, -9)], 0⟩,
  -- 230 matrix[620] upper · Q9ProfileRows.total_cap(8)
  ⟨[(8, 1), (24, 1), (40, 1), (56, 1)], 17⟩,
  -- 231 matrix[621] upper · Q9ProfileRows.exposed_joint_cap(false, 8)
  ⟨[(8, 2), (24, 2), (40, 1), (56, 1)], 29⟩,
  -- 232 matrix[624] upper · Q9ProfileRows.mixed_one_hot(9) [equality, left ≤ right]
  ⟨[(256, 1), (257, 1), (258, 1), (259, 1), (260, 1), (261, 1), (262, 1), (263, 1), (264, 1), (265, 1)], 1⟩,
  -- 233 matrix[625] upper · Q9ProfileRows.mixed_chosen(false, 9) [equality, left ≤ right]
  ⟨[(9, 1), (256, -1), (257, -1), (258, -1), (259, -1), (260, -1), (261, -2), (262, -2), (263, -3), (264, -4), (265, -5)], 0⟩,
  -- 234 matrix[626] upper · Q9ProfileRows.mixed_chosen(true, 9) [equality, left ≤ right]
  ⟨[(25, 1), (256, -1), (257, -2), (258, -3), (259, -4), (260, -5), (261, -1), (262, -2), (263, -1), (264, -1), (265, -1)], 0⟩,
  -- 235 matrix[627] upper · Q9ProfileRows.mixed_opposite_cap(9)
  ⟨[(41, 1), (57, 1), (256, -15), (257, -14), (258, -13), (259, -11), (260, -9), (261, -14), (262, -13), (263, -13), (264, -11), (265, -9)], 0⟩,
  -- 236 matrix[629] upper · Q9ProfileRows.mixed_one_hot(10) [equality, left ≤ right]
  ⟨[(266, 1), (267, 1), (268, 1), (269, 1), (270, 1), (271, 1), (272, 1), (273, 1), (274, 1), (275, 1)], 1⟩,
  -- 237 matrix[630] upper · Q9ProfileRows.mixed_chosen(false, 10) [equality, left ≤ right]
  ⟨[(10, 1), (266, -1), (267, -1), (268, -1), (269, -1), (270, -1), (271, -2), (272, -2), (273, -3), (274, -4), (275, -5)], 0⟩,
  -- 238 matrix[631] upper · Q9ProfileRows.mixed_chosen(true, 10) [equality, left ≤ right]
  ⟨[(26, 1), (266, -1), (267, -2), (268, -3), (269, -4), (270, -5), (271, -1), (272, -2), (273, -1), (274, -1), (275, -1)], 0⟩,
  -- 239 matrix[632] upper · Q9ProfileRows.mixed_opposite_cap(10)
  ⟨[(42, 1), (58, 1), (266, -15), (267, -14), (268, -13), (269, -11), (270, -9), (271, -14), (272, -13), (273, -13), (274, -11), (275, -9)], 0⟩,
  -- 240 matrix[634] upper · Q9ProfileRows.mixed_one_hot(11) [equality, left ≤ right]
  ⟨[(276, 1), (277, 1), (278, 1), (279, 1), (280, 1), (281, 1), (282, 1), (283, 1), (284, 1), (285, 1)], 1⟩,
  -- 241 matrix[635] upper · Q9ProfileRows.mixed_chosen(false, 11) [equality, left ≤ right]
  ⟨[(11, 1), (276, -1), (277, -1), (278, -1), (279, -1), (280, -1), (281, -2), (282, -2), (283, -3), (284, -4), (285, -5)], 0⟩,
  -- 242 matrix[636] upper · Q9ProfileRows.mixed_chosen(true, 11) [equality, left ≤ right]
  ⟨[(27, 1), (276, -1), (277, -2), (278, -3), (279, -4), (280, -5), (281, -1), (282, -2), (283, -1), (284, -1), (285, -1)], 0⟩,
  -- 243 matrix[637] upper · Q9ProfileRows.mixed_opposite_cap(11)
  ⟨[(43, 1), (59, 1), (276, -15), (277, -14), (278, -13), (279, -11), (280, -9), (281, -14), (282, -13), (283, -13), (284, -11), (285, -9)], 0⟩,
  -- 244 matrix[638] upper · Q9ProfileRows.total_cap(12)
  ⟨[(12, 1), (28, 1), (44, 1), (60, 1)], 17⟩,
  -- 245 matrix[642] upper · Q9ProfileRows.mixed_one_hot(13) [equality, left ≤ right]
  ⟨[(286, 1), (287, 1), (288, 1), (289, 1), (290, 1), (291, 1), (292, 1), (293, 1), (294, 1), (295, 1)], 1⟩,
  -- 246 matrix[643] upper · Q9ProfileRows.mixed_chosen(false, 13) [equality, left ≤ right]
  ⟨[(13, 1), (286, -1), (287, -1), (288, -1), (289, -1), (290, -1), (291, -2), (292, -2), (293, -3), (294, -4), (295, -5)], 0⟩,
  -- 247 matrix[644] upper · Q9ProfileRows.mixed_chosen(true, 13) [equality, left ≤ right]
  ⟨[(29, 1), (286, -1), (287, -2), (288, -3), (289, -4), (290, -5), (291, -1), (292, -2), (293, -1), (294, -1), (295, -1)], 0⟩,
  -- 248 matrix[645] upper · Q9ProfileRows.mixed_opposite_cap(13)
  ⟨[(45, 1), (61, 1), (286, -15), (287, -14), (288, -13), (289, -11), (290, -9), (291, -14), (292, -13), (293, -13), (294, -11), (295, -9)], 0⟩,
  -- 249 matrix[647] upper · Q9ProfileRows.mixed_one_hot(14) [equality, left ≤ right]
  ⟨[(296, 1), (297, 1), (298, 1), (299, 1), (300, 1), (301, 1), (302, 1), (303, 1), (304, 1), (305, 1)], 1⟩,
  -- 250 matrix[648] upper · Q9ProfileRows.mixed_chosen(false, 14) [equality, left ≤ right]
  ⟨[(14, 1), (296, -1), (297, -1), (298, -1), (299, -1), (300, -1), (301, -2), (302, -2), (303, -3), (304, -4), (305, -5)], 0⟩,
  -- 251 matrix[649] upper · Q9ProfileRows.mixed_chosen(true, 14) [equality, left ≤ right]
  ⟨[(30, 1), (296, -1), (297, -2), (298, -3), (299, -4), (300, -5), (301, -1), (302, -2), (303, -1), (304, -1), (305, -1)], 0⟩,
  -- 252 matrix[650] upper · Q9ProfileRows.mixed_opposite_cap(14)
  ⟨[(46, 1), (62, 1), (296, -15), (297, -14), (298, -13), (299, -11), (300, -9), (301, -14), (302, -13), (303, -13), (304, -11), (305, -9)], 0⟩,
  -- 253 matrix[651] upper · Q9ProfileRows.total_cap(15)
  ⟨[(15, 1), (31, 1), (47, 1), (63, 1)], 17⟩,
  -- 254 matrix[660] upper · Q9ProfileRows.exposure_link(false, 3, 3)
  ⟨[(280, 1), (308, -1)], 0⟩,
  -- 255 matrix[661] upper · Q9ProfileRows.exposure_link(false, 3, 2)
  ⟨[(250, 1), (308, -1)], 0⟩,
  -- 256 matrix[662] upper · Q9ProfileRows.exposure_cap(false, 3)
  ⟨[(3, 1), (308, 6)], 14⟩,
  -- 257 matrix[669] upper · Q9ProfileRows.exposure_link(false, 12, 0)
  ⟨[(290, 1), (311, -1)], 0⟩,
  -- 258 matrix[670] upper · Q9ProfileRows.exposure_link(false, 12, 1)
  ⟨[(300, 1), (311, -1)], 0⟩,
  -- 259 matrix[671] upper · Q9ProfileRows.exposure_cap(false, 12)
  ⟨[(12, 1), (311, 6)], 14⟩,
  -- 260 matrix[673] upper · Q9ProfileRows.exposure_link(true, 15, 1)
  ⟨[(295, 1), (312, -1)], 0⟩,
  -- 261 matrix[674] upper · Q9ProfileRows.exposure_link(true, 15, 0)
  ⟨[(305, 1), (312, -1)], 0⟩,
  -- 262 matrix[675] upper · Q9ProfileRows.exposure_link(true, 15, 3)
  ⟨[(255, 1), (312, -1)], 0⟩,
  -- 263 matrix[676] upper · Q9ProfileRows.exposure_cap(true, 15)
  ⟨[(31, 1), (312, 6)], 14⟩,
  -- 264 matrix[681] upper · Q9ProfileRows.midpoint_caps.2(3, 15, 11, 3, 2)
  ⟨[(3, 2), (11, 2), (15, 2), (19, 2), (27, 2), (31, 2), (35, 1), (43, 1), (47, 1), (51, 1), (59, 1), (63, 1)], 76⟩,
  -- 265 matrix[682] upper · Q9ProfileRows.midpoint_caps.2(3, 15, 7, 2, 3)
  ⟨[(3, 2), (7, 2), (15, 2), (19, 2), (23, 2), (31, 2), (35, 1), (39, 1), (47, 1), (51, 1), (55, 1), (63, 1)], 76⟩,
  -- 266 matrix[683] upper · Q9ProfileRows.midpoint_caps.2(12, 15, 13, 0, 1)
  ⟨[(12, 2), (13, 2), (15, 2), (28, 2), (29, 2), (31, 2), (44, 1), (45, 1), (47, 1), (60, 1), (61, 1), (63, 1)], 76⟩,
  -- 267 matrix[697] upper · Q9ProfileRows.edge_overlap(false, 1, 0)
  ⟨[(1, 1), (32, 1), (100, -1)], 16⟩,
  -- 268 matrix[700] upper · Q9ProfileRows.edge_overlap(false, 1, 1)
  ⟨[(1, 1), (35, 1), (101, -1)], 16⟩,
  -- 269 matrix[709] upper · Q9ProfileRows.edge_overlap(false, 2, 0)
  ⟨[(2, 1), (35, 1), (104, -1)], 16⟩,
  -- 270 matrix[712] upper · Q9ProfileRows.edge_overlap(false, 2, 1)
  ⟨[(2, 1), (32, 1), (105, -1)], 16⟩,
  -- 271 matrix[721] upper · Q9ProfileRows.edge_overlap(false, 3, 0)
  ⟨[(3, 1), (34, 1), (108, -1)], 16⟩,
  -- 272 matrix[724] upper · Q9ProfileRows.edge_overlap(false, 3, 1)
  ⟨[(3, 1), (33, 1), (109, -1)], 16⟩,
  -- 273 matrix[739] upper · Q9ProfileRows.edge_overlap(false, 4, 2)
  ⟨[(4, 1), (32, 1), (114, -1)], 16⟩,
  -- 274 matrix[742] upper · Q9ProfileRows.edge_overlap(false, 4, 3)
  ⟨[(4, 1), (44, 1), (115, -1)], 16⟩,
  -- 275 matrix[787] upper · Q9ProfileRows.edge_overlap(false, 8, 2)
  ⟨[(8, 1), (44, 1), (130, -1)], 16⟩,
  -- 276 matrix[790] upper · Q9ProfileRows.edge_overlap(false, 8, 3)
  ⟨[(8, 1), (32, 1), (131, -1)], 16⟩,
  -- 277 matrix[835] upper · Q9ProfileRows.edge_overlap(false, 12, 2)
  ⟨[(12, 1), (40, 1), (146, -1)], 16⟩,
  -- 278 matrix[838] upper · Q9ProfileRows.edge_overlap(false, 12, 3)
  ⟨[(12, 1), (36, 1), (147, -1)], 16⟩,
  -- 279 matrix[877] upper · Q9ProfileRows.mixed_free_selector(false, 5)
  ⟨[(5, -3), (69, 1), (235, 3)], 0⟩,
  -- 280 matrix[880] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 5)
  ⟨[(37, 2), (69, -1), (235, 32)], 32⟩,
  -- 281 matrix[881] upper · Q9ProfileRows.mixed_free_selector(false, 6)
  ⟨[(6, -3), (70, 1), (245, 3)], 0⟩,
  -- 282 matrix[884] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 6)
  ⟨[(38, 2), (70, -1), (245, 32)], 32⟩,
  -- 283 matrix[885] upper · Q9ProfileRows.mixed_free_selector(false, 7)
  ⟨[(7, -3), (71, 1), (255, 3)], 0⟩,
  -- 284 matrix[889] upper · Q9ProfileRows.mixed_free_selector(false, 9)
  ⟨[(9, -3), (73, 1), (265, 3)], 0⟩,
  -- 285 matrix[892] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 9)
  ⟨[(41, 2), (73, -1), (265, 32)], 32⟩,
  -- 286 matrix[893] upper · Q9ProfileRows.mixed_free_selector(false, 10)
  ⟨[(10, -3), (74, 1), (275, 3)], 0⟩,
  -- 287 matrix[896] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 10)
  ⟨[(42, 2), (74, -1), (275, 32)], 32⟩,
  -- 288 matrix[897] upper · Q9ProfileRows.mixed_free_selector(false, 11)
  ⟨[(11, -3), (75, 1), (285, 3)], 0⟩,
  -- 289 matrix[898] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 11)
  ⟨[(59, 1), (276, -9), (277, -9), (278, -9), (279, -9), (280, -9), (281, -8), (282, -8), (283, -7), (284, -3), (285, -3)], 0⟩,
  -- 290 matrix[901] upper · Q9ProfileRows.mixed_free_selector(false, 13)
  ⟨[(13, -3), (77, 1), (295, 3)], 0⟩,
  -- 291 matrix[902] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 13)
  ⟨[(61, 1), (286, -9), (287, -9), (288, -9), (289, -9), (290, -9), (291, -8), (292, -8), (293, -7), (294, -3), (295, -3)], 0⟩,
  -- 292 matrix[905] upper · Q9ProfileRows.mixed_free_selector(false, 14)
  ⟨[(14, -3), (78, 1), (305, 3)], 0⟩,
  -- 293 matrix[910] upper · Q9ProfileRows.opposite_zero_of_mixed_degree_le_two(false, 1)
  ⟨[(49, 1)], 0⟩,
  -- 294 matrix[913] upper · Q9ProfileRows.opposite_zero_of_mixed_degree_le_two(false, 2)
  ⟨[(50, 1)], 0⟩,
  -- 295 matrix[919] upper · Q9ProfileRows.opposite_zero_of_mixed_degree_le_two(false, 4)
  ⟨[(52, 1)], 0⟩,
  -- 296 matrix[922] upper · Q9ProfileRows.opposite_zero_of_mixed_degree_le_two(false, 8)
  ⟨[(56, 1)], 0⟩,
  -- 297 matrix[925] upper · Q9ProfileRows.opposite_zero_of_mixed_degree_le_two(false, 12)
  ⟨[(60, 1)], 0⟩,
  -- 298 matrix[1110] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 15, 0)
  ⟨[(31, 1), (46, 1)], 16⟩,
  -- 299 matrix[1113] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 15, 1)
  ⟨[(31, 1), (45, 1)], 16⟩,
  -- 300 matrix[1116] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 15, 2)
  ⟨[(31, 1), (43, 1)], 16⟩,
  -- 301 matrix[1119] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 15, 3)
  ⟨[(31, 1), (39, 1)], 16⟩,
  -- 302 matrix[1121] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 5)
  ⟨[(37, 1), (226, -9), (227, -8), (228, -7), (229, -3), (230, -3), (231, -9), (232, -8), (233, -9), (234, -9), (235, -9)], 0⟩,
  -- 303 matrix[1125] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 6)
  ⟨[(38, 1), (236, -9), (237, -8), (238, -7), (239, -3), (240, -3), (241, -9), (242, -8), (243, -9), (244, -9), (245, -9)], 0⟩,
  -- 304 matrix[1128] upper · Q9ProfileRows.mixed_free_selector(true, 7)
  ⟨[(23, -3), (87, 1), (250, 3)], 0⟩,
  -- 305 matrix[1129] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 7)
  ⟨[(39, 1), (246, -9), (247, -8), (248, -7), (249, -3), (250, -3), (251, -9), (252, -8), (253, -9), (254, -9), (255, -9)], 0⟩,
  -- 306 matrix[1131] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 7)
  ⟨[(55, 2), (87, -1), (250, 32)], 32⟩,
  -- 307 matrix[1133] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 9)
  ⟨[(41, 1), (256, -9), (257, -8), (258, -7), (259, -3), (260, -3), (261, -9), (262, -8), (263, -9), (264, -9), (265, -9)], 0⟩,
  -- 308 matrix[1137] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 10)
  ⟨[(42, 1), (266, -9), (267, -8), (268, -7), (269, -3), (270, -3), (271, -9), (272, -8), (273, -9), (274, -9), (275, -9)], 0⟩,
  -- 309 matrix[1140] upper · Q9ProfileRows.mixed_free_selector(true, 11)
  ⟨[(27, -3), (91, 1), (280, 3)], 0⟩,
  -- 310 matrix[1141] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 11)
  ⟨[(43, 1), (276, -9), (277, -8), (278, -7), (279, -3), (280, -3), (281, -9), (282, -8), (283, -9), (284, -9), (285, -9)], 0⟩,
  -- 311 matrix[1143] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 11)
  ⟨[(59, 2), (91, -1), (280, 32)], 32⟩,
  -- 312 matrix[1145] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 13)
  ⟨[(45, 1), (286, -9), (287, -8), (288, -7), (289, -3), (290, -3), (291, -9), (292, -8), (293, -9), (294, -9), (295, -9)], 0⟩,
  -- 313 matrix[1147] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 13)
  ⟨[(61, 2), (93, -1), (290, 32)], 32⟩,
  -- 314 matrix[1149] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 14)
  ⟨[(46, 1), (296, -9), (297, -8), (298, -7), (299, -3), (300, -3), (301, -9), (302, -8), (303, -9), (304, -9), (305, -9)], 0⟩,
  -- 315 matrix[1151] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 14)
  ⟨[(62, 2), (94, -1), (300, 32)], 32⟩,
  -- 316 matrix[1153] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.2(true, 15, 0)
  ⟨[(31, 2), (47, 2), (63, 1)], 29⟩,
  -- 317 root lower column 11 · Q9ProfileRows.chosen_lower_mixed for .chosen false 11
  ⟨[(11, -1)], -1⟩,
  -- 318 root lower column 21 · Q9ProfileRows.chosen_lower_mixed for .chosen true 5
  ⟨[(21, -1)], -1⟩,
  -- 319 root lower column 22 · Q9ProfileRows.chosen_lower_mixed for .chosen true 6
  ⟨[(22, -1)], -1⟩,
  -- 320 root lower column 26 · Q9ProfileRows.chosen_lower_mixed for .chosen true 10
  ⟨[(26, -1)], -1⟩,
  -- 321 root lower column 47 · Q9ProfileRows.eval_nonneg for .opposite false 15
  ⟨[(47, -1)], 0⟩,
  -- 322 root lower column 48 · Q9ProfileRows.eval_nonneg for .opposite true 0
  ⟨[(48, -1)], 0⟩,
  -- 323 root lower column 49 · Q9ProfileRows.eval_nonneg for .opposite true 1
  ⟨[(49, -1)], 0⟩,
  -- 324 root lower column 50 · Q9ProfileRows.eval_nonneg for .opposite true 2
  ⟨[(50, -1)], 0⟩,
  -- 325 root lower column 51 · Q9ProfileRows.eval_nonneg for .opposite true 3
  ⟨[(51, -1)], 0⟩,
  -- 326 root lower column 52 · Q9ProfileRows.eval_nonneg for .opposite true 4
  ⟨[(52, -1)], 0⟩,
  -- 327 root lower column 56 · Q9ProfileRows.eval_nonneg for .opposite true 8
  ⟨[(56, -1)], 0⟩,
  -- 328 root lower column 60 · Q9ProfileRows.eval_nonneg for .opposite true 12
  ⟨[(60, -1)], 0⟩,
  -- 329 root lower column 80 · Q9ProfileRows.eval_nonneg for .free true 0
  ⟨[(80, -1)], 0⟩,
  -- 330 root lower column 81 · Q9ProfileRows.eval_nonneg for .free true 1
  ⟨[(81, -1)], 0⟩,
  -- 331 root lower column 82 · Q9ProfileRows.eval_nonneg for .free true 2
  ⟨[(82, -1)], 0⟩,
  -- 332 root lower column 83 · Q9ProfileRows.eval_nonneg for .free true 3
  ⟨[(83, -1)], 0⟩,
  -- 333 root lower column 84 · Q9ProfileRows.eval_nonneg for .free true 4
  ⟨[(84, -1)], 0⟩,
  -- 334 root lower column 88 · Q9ProfileRows.eval_nonneg for .free true 8
  ⟨[(88, -1)], 0⟩,
  -- 335 root lower column 92 · Q9ProfileRows.eval_nonneg for .free true 12
  ⟨[(92, -1)], 0⟩,
  -- 336 root lower column 100 · Q9ProfileRows.eval_nonneg for .edge false 1 0
  ⟨[(100, -1)], 0⟩,
  -- 337 root lower column 105 · Q9ProfileRows.eval_nonneg for .edge false 2 1
  ⟨[(105, -1)], 0⟩,
  -- 338 root lower column 108 · Q9ProfileRows.eval_nonneg for .edge false 3 0
  ⟨[(108, -1)], 0⟩,
  -- 339 root lower column 109 · Q9ProfileRows.eval_nonneg for .edge false 3 1
  ⟨[(109, -1)], 0⟩,
  -- 340 root lower column 114 · Q9ProfileRows.eval_nonneg for .edge false 4 2
  ⟨[(114, -1)], 0⟩,
  -- 341 root lower column 116 · Q9ProfileRows.eval_nonneg for .edge false 5 0
  ⟨[(116, -1)], 0⟩,
  -- 342 root lower column 118 · Q9ProfileRows.eval_nonneg for .edge false 5 2
  ⟨[(118, -1)], 0⟩,
  -- 343 root lower column 119 · Q9ProfileRows.eval_nonneg for .edge false 5 3
  ⟨[(119, -1)], 0⟩,
  -- 344 root lower column 121 · Q9ProfileRows.eval_nonneg for .edge false 6 1
  ⟨[(121, -1)], 0⟩,
  -- 345 root lower column 122 · Q9ProfileRows.eval_nonneg for .edge false 6 2
  ⟨[(122, -1)], 0⟩,
  -- 346 root lower column 123 · Q9ProfileRows.eval_nonneg for .edge false 6 3
  ⟨[(123, -1)], 0⟩,
  -- 347 root lower column 124 · Q9ProfileRows.eval_nonneg for .edge false 7 0
  ⟨[(124, -1)], 0⟩,
  -- 348 root lower column 125 · Q9ProfileRows.eval_nonneg for .edge false 7 1
  ⟨[(125, -1)], 0⟩,
  -- 349 root lower column 126 · Q9ProfileRows.eval_nonneg for .edge false 7 2
  ⟨[(126, -1)], 0⟩,
  -- 350 root lower column 127 · Q9ProfileRows.eval_nonneg for .edge false 7 3
  ⟨[(127, -1)], 0⟩,
  -- 351 root lower column 131 · Q9ProfileRows.eval_nonneg for .edge false 8 3
  ⟨[(131, -1)], 0⟩,
  -- 352 root lower column 132 · Q9ProfileRows.eval_nonneg for .edge false 9 0
  ⟨[(132, -1)], 0⟩,
  -- 353 root lower column 133 · Q9ProfileRows.eval_nonneg for .edge false 9 1
  ⟨[(133, -1)], 0⟩,
  -- 354 root lower column 134 · Q9ProfileRows.eval_nonneg for .edge false 9 2
  ⟨[(134, -1)], 0⟩,
  -- 355 root lower column 135 · Q9ProfileRows.eval_nonneg for .edge false 9 3
  ⟨[(135, -1)], 0⟩,
  -- 356 root lower column 136 · Q9ProfileRows.eval_nonneg for .edge false 10 0
  ⟨[(136, -1)], 0⟩,
  -- 357 root lower column 137 · Q9ProfileRows.eval_nonneg for .edge false 10 1
  ⟨[(137, -1)], 0⟩,
  -- 358 root lower column 139 · Q9ProfileRows.eval_nonneg for .edge false 10 3
  ⟨[(139, -1)], 0⟩,
  -- 359 root lower column 140 · Q9ProfileRows.eval_nonneg for .edge false 11 0
  ⟨[(140, -1)], 0⟩,
  -- 360 root lower column 141 · Q9ProfileRows.eval_nonneg for .edge false 11 1
  ⟨[(141, -1)], 0⟩,
  -- 361 root lower column 142 · Q9ProfileRows.eval_nonneg for .edge false 11 2
  ⟨[(142, -1)], 0⟩,
  -- 362 root lower column 143 · Q9ProfileRows.eval_nonneg for .edge false 11 3
  ⟨[(143, -1)], 0⟩,
  -- 363 root lower column 146 · Q9ProfileRows.eval_nonneg for .edge false 12 2
  ⟨[(146, -1)], 0⟩,
  -- 364 root lower column 147 · Q9ProfileRows.eval_nonneg for .edge false 12 3
  ⟨[(147, -1)], 0⟩,
  -- 365 root lower column 148 · Q9ProfileRows.eval_nonneg for .edge false 13 0
  ⟨[(148, -1)], 0⟩,
  -- 366 root lower column 149 · Q9ProfileRows.eval_nonneg for .edge false 13 1
  ⟨[(149, -1)], 0⟩,
  -- 367 root lower column 150 · Q9ProfileRows.eval_nonneg for .edge false 13 2
  ⟨[(150, -1)], 0⟩,
  -- 368 root lower column 151 · Q9ProfileRows.eval_nonneg for .edge false 13 3
  ⟨[(151, -1)], 0⟩,
  -- 369 root lower column 152 · Q9ProfileRows.eval_nonneg for .edge false 14 0
  ⟨[(152, -1)], 0⟩,
  -- 370 root lower column 153 · Q9ProfileRows.eval_nonneg for .edge false 14 1
  ⟨[(153, -1)], 0⟩,
  -- 371 root lower column 154 · Q9ProfileRows.eval_nonneg for .edge false 14 2
  ⟨[(154, -1)], 0⟩,
  -- 372 root lower column 155 · Q9ProfileRows.eval_nonneg for .edge false 14 3
  ⟨[(155, -1)], 0⟩,
  -- 373 root lower column 156 · Q9ProfileRows.eval_nonneg for .edge false 15 0
  ⟨[(156, -1)], 0⟩,
  -- 374 root lower column 157 · Q9ProfileRows.eval_nonneg for .edge false 15 1
  ⟨[(157, -1)], 0⟩,
  -- 375 root lower column 158 · Q9ProfileRows.eval_nonneg for .edge false 15 2
  ⟨[(158, -1)], 0⟩,
  -- 376 root lower column 159 · Q9ProfileRows.eval_nonneg for .edge false 15 3
  ⟨[(159, -1)], 0⟩,
  -- 377 root lower column 164 · Q9ProfileRows.eval_nonneg for .edge true 1 0
  ⟨[(164, -1)], 0⟩,
  -- 378 root lower column 169 · Q9ProfileRows.eval_nonneg for .edge true 2 1
  ⟨[(169, -1)], 0⟩,
  -- 379 root lower column 174 · Q9ProfileRows.eval_nonneg for .edge true 3 2
  ⟨[(174, -1)], 0⟩,
  -- 380 root lower column 175 · Q9ProfileRows.eval_nonneg for .edge true 3 3
  ⟨[(175, -1)], 0⟩,
  -- 381 root lower column 178 · Q9ProfileRows.eval_nonneg for .edge true 4 2
  ⟨[(178, -1)], 0⟩,
  -- 382 root lower column 180 · Q9ProfileRows.eval_nonneg for .edge true 5 0
  ⟨[(180, -1)], 0⟩,
  -- 383 root lower column 181 · Q9ProfileRows.eval_nonneg for .edge true 5 1
  ⟨[(181, -1)], 0⟩,
  -- 384 root lower column 182 · Q9ProfileRows.eval_nonneg for .edge true 5 2
  ⟨[(182, -1)], 0⟩,
  -- 385 root lower column 184 · Q9ProfileRows.eval_nonneg for .edge true 6 0
  ⟨[(184, -1)], 0⟩,
  -- 386 root lower column 185 · Q9ProfileRows.eval_nonneg for .edge true 6 1
  ⟨[(185, -1)], 0⟩,
  -- 387 root lower column 186 · Q9ProfileRows.eval_nonneg for .edge true 6 2
  ⟨[(186, -1)], 0⟩,
  -- 388 root lower column 187 · Q9ProfileRows.eval_nonneg for .edge true 6 3
  ⟨[(187, -1)], 0⟩,
  -- 389 root lower column 188 · Q9ProfileRows.eval_nonneg for .edge true 7 0
  ⟨[(188, -1)], 0⟩,
  -- 390 root lower column 189 · Q9ProfileRows.eval_nonneg for .edge true 7 1
  ⟨[(189, -1)], 0⟩,
  -- 391 root lower column 190 · Q9ProfileRows.eval_nonneg for .edge true 7 2
  ⟨[(190, -1)], 0⟩,
  -- 392 root lower column 191 · Q9ProfileRows.eval_nonneg for .edge true 7 3
  ⟨[(191, -1)], 0⟩,
  -- 393 root lower column 194 · Q9ProfileRows.eval_nonneg for .edge true 8 2
  ⟨[(194, -1)], 0⟩,
  -- 394 root lower column 195 · Q9ProfileRows.eval_nonneg for .edge true 8 3
  ⟨[(195, -1)], 0⟩,
  -- 395 root lower column 196 · Q9ProfileRows.eval_nonneg for .edge true 9 0
  ⟨[(196, -1)], 0⟩,
  -- 396 root lower column 197 · Q9ProfileRows.eval_nonneg for .edge true 9 1
  ⟨[(197, -1)], 0⟩,
  -- 397 root lower column 198 · Q9ProfileRows.eval_nonneg for .edge true 9 2
  ⟨[(198, -1)], 0⟩,
  -- 398 root lower column 199 · Q9ProfileRows.eval_nonneg for .edge true 9 3
  ⟨[(199, -1)], 0⟩,
  -- 399 root lower column 200 · Q9ProfileRows.eval_nonneg for .edge true 10 0
  ⟨[(200, -1)], 0⟩,
  -- 400 root lower column 201 · Q9ProfileRows.eval_nonneg for .edge true 10 1
  ⟨[(201, -1)], 0⟩,
  -- 401 root lower column 202 · Q9ProfileRows.eval_nonneg for .edge true 10 2
  ⟨[(202, -1)], 0⟩,
  -- 402 root lower column 203 · Q9ProfileRows.eval_nonneg for .edge true 10 3
  ⟨[(203, -1)], 0⟩,
  -- 403 root lower column 204 · Q9ProfileRows.eval_nonneg for .edge true 11 0
  ⟨[(204, -1)], 0⟩,
  -- 404 root lower column 206 · Q9ProfileRows.eval_nonneg for .edge true 11 2
  ⟨[(206, -1)], 0⟩,
  -- 405 root lower column 207 · Q9ProfileRows.eval_nonneg for .edge true 11 3
  ⟨[(207, -1)], 0⟩,
  -- 406 root lower column 210 · Q9ProfileRows.eval_nonneg for .edge true 12 2
  ⟨[(210, -1)], 0⟩,
  -- 407 root lower column 212 · Q9ProfileRows.eval_nonneg for .edge true 13 0
  ⟨[(212, -1)], 0⟩,
  -- 408 root lower column 213 · Q9ProfileRows.eval_nonneg for .edge true 13 1
  ⟨[(213, -1)], 0⟩,
  -- 409 root lower column 216 · Q9ProfileRows.eval_nonneg for .edge true 14 0
  ⟨[(216, -1)], 0⟩,
  -- 410 root lower column 217 · Q9ProfileRows.eval_nonneg for .edge true 14 1
  ⟨[(217, -1)], 0⟩,
  -- 411 root lower column 225 · Q9ProfileRows.direction_lower for .direction true
  ⟨[(225, -1)], -11⟩,
  -- 412 root lower column 226 · Q9ProfileRows.eval_nonneg for .mix 5 1 1
  ⟨[(226, -1)], 0⟩,
  -- 413 root lower column 227 · Q9ProfileRows.eval_nonneg for .mix 5 1 2
  ⟨[(227, -1)], 0⟩,
  -- 414 root lower column 228 · Q9ProfileRows.eval_nonneg for .mix 5 1 3
  ⟨[(228, -1)], 0⟩,
  -- 415 root lower column 229 · Q9ProfileRows.eval_nonneg for .mix 5 1 4
  ⟨[(229, -1)], 0⟩,
  -- 416 root lower column 230 · Q9ProfileRows.eval_nonneg for .mix 5 1 5
  ⟨[(230, -1)], 0⟩,
  -- 417 root lower column 231 · Q9ProfileRows.eval_nonneg for .mix 5 2 1
  ⟨[(231, -1)], 0⟩,
  -- 418 root lower column 232 · Q9ProfileRows.eval_nonneg for .mix 5 2 2
  ⟨[(232, -1)], 0⟩,
  -- 419 root lower column 233 · Q9ProfileRows.eval_nonneg for .mix 5 3 1
  ⟨[(233, -1)], 0⟩,
  -- 420 root lower column 234 · Q9ProfileRows.eval_nonneg for .mix 5 4 1
  ⟨[(234, -1)], 0⟩,
  -- 421 root lower column 236 · Q9ProfileRows.eval_nonneg for .mix 6 1 1
  ⟨[(236, -1)], 0⟩,
  -- 422 root lower column 237 · Q9ProfileRows.eval_nonneg for .mix 6 1 2
  ⟨[(237, -1)], 0⟩,
  -- 423 root lower column 238 · Q9ProfileRows.eval_nonneg for .mix 6 1 3
  ⟨[(238, -1)], 0⟩,
  -- 424 root lower column 239 · Q9ProfileRows.eval_nonneg for .mix 6 1 4
  ⟨[(239, -1)], 0⟩,
  -- 425 root lower column 240 · Q9ProfileRows.eval_nonneg for .mix 6 1 5
  ⟨[(240, -1)], 0⟩,
  -- 426 root lower column 241 · Q9ProfileRows.eval_nonneg for .mix 6 2 1
  ⟨[(241, -1)], 0⟩,
  -- 427 root lower column 242 · Q9ProfileRows.eval_nonneg for .mix 6 2 2
  ⟨[(242, -1)], 0⟩,
  -- 428 root lower column 243 · Q9ProfileRows.eval_nonneg for .mix 6 3 1
  ⟨[(243, -1)], 0⟩,
  -- 429 root lower column 244 · Q9ProfileRows.eval_nonneg for .mix 6 4 1
  ⟨[(244, -1)], 0⟩,
  -- 430 root lower column 246 · Q9ProfileRows.eval_nonneg for .mix 7 1 1
  ⟨[(246, -1)], 0⟩,
  -- 431 root lower column 247 · Q9ProfileRows.eval_nonneg for .mix 7 1 2
  ⟨[(247, -1)], 0⟩,
  -- 432 root lower column 248 · Q9ProfileRows.eval_nonneg for .mix 7 1 3
  ⟨[(248, -1)], 0⟩,
  -- 433 root lower column 249 · Q9ProfileRows.eval_nonneg for .mix 7 1 4
  ⟨[(249, -1)], 0⟩,
  -- 434 root lower column 251 · Q9ProfileRows.eval_nonneg for .mix 7 2 1
  ⟨[(251, -1)], 0⟩,
  -- 435 root lower column 252 · Q9ProfileRows.eval_nonneg for .mix 7 2 2
  ⟨[(252, -1)], 0⟩,
  -- 436 root lower column 253 · Q9ProfileRows.eval_nonneg for .mix 7 3 1
  ⟨[(253, -1)], 0⟩,
  -- 437 root lower column 254 · Q9ProfileRows.eval_nonneg for .mix 7 4 1
  ⟨[(254, -1)], 0⟩,
  -- 438 root lower column 256 · Q9ProfileRows.eval_nonneg for .mix 9 1 1
  ⟨[(256, -1)], 0⟩,
  -- 439 root lower column 257 · Q9ProfileRows.eval_nonneg for .mix 9 1 2
  ⟨[(257, -1)], 0⟩,
  -- 440 root lower column 258 · Q9ProfileRows.eval_nonneg for .mix 9 1 3
  ⟨[(258, -1)], 0⟩,
  -- 441 root lower column 259 · Q9ProfileRows.eval_nonneg for .mix 9 1 4
  ⟨[(259, -1)], 0⟩,
  -- 442 root lower column 260 · Q9ProfileRows.eval_nonneg for .mix 9 1 5
  ⟨[(260, -1)], 0⟩,
  -- 443 root lower column 261 · Q9ProfileRows.eval_nonneg for .mix 9 2 1
  ⟨[(261, -1)], 0⟩,
  -- 444 root lower column 262 · Q9ProfileRows.eval_nonneg for .mix 9 2 2
  ⟨[(262, -1)], 0⟩,
  -- 445 root lower column 263 · Q9ProfileRows.eval_nonneg for .mix 9 3 1
  ⟨[(263, -1)], 0⟩,
  -- 446 root lower column 264 · Q9ProfileRows.eval_nonneg for .mix 9 4 1
  ⟨[(264, -1)], 0⟩,
  -- 447 root lower column 266 · Q9ProfileRows.eval_nonneg for .mix 10 1 1
  ⟨[(266, -1)], 0⟩,
  -- 448 root lower column 267 · Q9ProfileRows.eval_nonneg for .mix 10 1 2
  ⟨[(267, -1)], 0⟩,
  -- 449 root lower column 268 · Q9ProfileRows.eval_nonneg for .mix 10 1 3
  ⟨[(268, -1)], 0⟩,
  -- 450 root lower column 269 · Q9ProfileRows.eval_nonneg for .mix 10 1 4
  ⟨[(269, -1)], 0⟩,
  -- 451 root lower column 270 · Q9ProfileRows.eval_nonneg for .mix 10 1 5
  ⟨[(270, -1)], 0⟩,
  -- 452 root lower column 271 · Q9ProfileRows.eval_nonneg for .mix 10 2 1
  ⟨[(271, -1)], 0⟩,
  -- 453 root lower column 272 · Q9ProfileRows.eval_nonneg for .mix 10 2 2
  ⟨[(272, -1)], 0⟩,
  -- 454 root lower column 273 · Q9ProfileRows.eval_nonneg for .mix 10 3 1
  ⟨[(273, -1)], 0⟩,
  -- 455 root lower column 274 · Q9ProfileRows.eval_nonneg for .mix 10 4 1
  ⟨[(274, -1)], 0⟩,
  -- 456 root lower column 276 · Q9ProfileRows.eval_nonneg for .mix 11 1 1
  ⟨[(276, -1)], 0⟩,
  -- 457 root lower column 277 · Q9ProfileRows.eval_nonneg for .mix 11 1 2
  ⟨[(277, -1)], 0⟩,
  -- 458 root lower column 278 · Q9ProfileRows.eval_nonneg for .mix 11 1 3
  ⟨[(278, -1)], 0⟩,
  -- 459 root lower column 279 · Q9ProfileRows.eval_nonneg for .mix 11 1 4
  ⟨[(279, -1)], 0⟩,
  -- 460 root lower column 281 · Q9ProfileRows.eval_nonneg for .mix 11 2 1
  ⟨[(281, -1)], 0⟩,
  -- 461 root lower column 282 · Q9ProfileRows.eval_nonneg for .mix 11 2 2
  ⟨[(282, -1)], 0⟩,
  -- 462 root lower column 283 · Q9ProfileRows.eval_nonneg for .mix 11 3 1
  ⟨[(283, -1)], 0⟩,
  -- 463 root lower column 284 · Q9ProfileRows.eval_nonneg for .mix 11 4 1
  ⟨[(284, -1)], 0⟩,
  -- 464 root lower column 285 · Q9ProfileRows.eval_nonneg for .mix 11 5 1
  ⟨[(285, -1)], 0⟩,
  -- 465 root lower column 286 · Q9ProfileRows.eval_nonneg for .mix 13 1 1
  ⟨[(286, -1)], 0⟩,
  -- 466 root lower column 287 · Q9ProfileRows.eval_nonneg for .mix 13 1 2
  ⟨[(287, -1)], 0⟩,
  -- 467 root lower column 288 · Q9ProfileRows.eval_nonneg for .mix 13 1 3
  ⟨[(288, -1)], 0⟩,
  -- 468 root lower column 289 · Q9ProfileRows.eval_nonneg for .mix 13 1 4
  ⟨[(289, -1)], 0⟩,
  -- 469 root lower column 291 · Q9ProfileRows.eval_nonneg for .mix 13 2 1
  ⟨[(291, -1)], 0⟩,
  -- 470 root lower column 292 · Q9ProfileRows.eval_nonneg for .mix 13 2 2
  ⟨[(292, -1)], 0⟩,
  -- 471 root lower column 293 · Q9ProfileRows.eval_nonneg for .mix 13 3 1
  ⟨[(293, -1)], 0⟩,
  -- 472 root lower column 294 · Q9ProfileRows.eval_nonneg for .mix 13 4 1
  ⟨[(294, -1)], 0⟩,
  -- 473 root lower column 295 · Q9ProfileRows.eval_nonneg for .mix 13 5 1
  ⟨[(295, -1)], 0⟩,
  -- 474 root lower column 296 · Q9ProfileRows.eval_nonneg for .mix 14 1 1
  ⟨[(296, -1)], 0⟩,
  -- 475 root lower column 297 · Q9ProfileRows.eval_nonneg for .mix 14 1 2
  ⟨[(297, -1)], 0⟩,
  -- 476 root lower column 298 · Q9ProfileRows.eval_nonneg for .mix 14 1 3
  ⟨[(298, -1)], 0⟩,
  -- 477 root lower column 299 · Q9ProfileRows.eval_nonneg for .mix 14 1 4
  ⟨[(299, -1)], 0⟩,
  -- 478 root lower column 301 · Q9ProfileRows.eval_nonneg for .mix 14 2 1
  ⟨[(301, -1)], 0⟩,
  -- 479 root lower column 302 · Q9ProfileRows.eval_nonneg for .mix 14 2 2
  ⟨[(302, -1)], 0⟩,
  -- 480 root lower column 303 · Q9ProfileRows.eval_nonneg for .mix 14 3 1
  ⟨[(303, -1)], 0⟩,
  -- 481 root lower column 304 · Q9ProfileRows.eval_nonneg for .mix 14 4 1
  ⟨[(304, -1)], 0⟩,
  -- 482 root upper column 15 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 15
  ⟨[(15, 1)], 0⟩,
  -- 483 root upper column 16 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 0
  ⟨[(16, 1)], 0⟩,
  -- 484 root upper column 17 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 1
  ⟨[(17, 1)], 0⟩,
  -- 485 root upper column 18 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 2
  ⟨[(18, 1)], 0⟩,
  -- 486 root upper column 19 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 3
  ⟨[(19, 1)], 0⟩,
  -- 487 root upper column 20 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 4
  ⟨[(20, 1)], 0⟩,
  -- 488 root upper column 24 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 8
  ⟨[(24, 1)], 0⟩,
  -- 489 root upper column 28 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 12
  ⟨[(28, 1)], 0⟩,
  -- 490 root upper column 234 · Q9ProfileRows.mix_upper for .mix 5 4 1
  ⟨[(234, 1)], 1⟩,
  -- 491 root upper column 274 · Q9ProfileRows.mix_upper for .mix 10 4 1
  ⟨[(274, 1)], 1⟩
]

private def node8 : Refutation 313 :=
  (.combination [
    (0, 320451684), (1, 177373932), (2, 177373932), (4, 185550852), (7, 174064407), (8, 92796942),
    (9, 928935), (12, 174240), (18, 13563926), (19, 14492861), (20, 12634991), (21, 13563926),
    (22, 12634991), (23, 11884715), (24, 12809231), (25, 13738166), (26, 12983471), (27, 12983471),
    (29, 13389686), (30, 14318621), (32, 14492861), (33, 14492861), (34, 12634991), (35, 13563926),
    (36, 12634991), (37, 12983471), (38, 1277415), (43, 1103175), (45, 174240), (46, 174240),
    (48, 1103175), (50, 12634991), (51, 13563926), (52, 11884715), (53, 12983471), (54, 1277415),
    (55, 750276), (57, 1103175), (59, 174240), (63, 174240), (65, 1103175), (68, 13563926),
    (69, 14492861), (71, 14841341), (72, 14841341), (76, 1277415), (77, 348480), (79, 174240),
    (80, 1103175), (83, 1103175), (84, 174240), (85, 348480), (88, 217919040), (89, 56221293),
    (92, 7046355), (93, 10059489), (95, 18125931), (96, 18125931), (97, 18125931), (98, 18125931),
    (100, 25172286), (101, 28185420), (103, 36251862), (108, 7046355), (109, 23097972), (110, 18125931),
    (117, 30144327), (118, 42243990), (124, 7046355), (125, 30144327), (126, 25172286), (130, 13038483),
    (131, 27131193), (134, 13038483), (135, 13038483), (137, 13038483), (139, 14092710), (142, 20084838),
    (145, 20084838), (149, 32218641), (150, 20084838), (152, 20084838), (160, 31164414), (161, 4972041),
    (167, 14092710), (168, 4972041), (169, 18125931), (170, 24118059), (172, 24118059), (175, 20118978),
    (177, 7046355), (180, 7046355), (181, 938820), (182, 16132884), (185, 11079576), (186, 5087448),
    (187, 5087448), (189, 46311351), (190, 15146937), (192, 23213379), (194, 5087448), (195, 5087448),
    (200, 15146937), (202, 36251862), (203, 34177548), (206, 34177548), (211, 4033221), (212, 12133803),
    (213, 12133803), (214, 46311351), (215, 14092710), (216, 29239647), (217, 50344572), (218, 805402962),
    (219, 133372629), (220, 133488720), (221, 134011440), (223, 132734025), (224, 133488720), (225, 2205788775),
    (226, 177896652), (227, 271127199), (228, 53357706), (229, 2084058399), (230, 177373932), (231, 310392195),
    (233, 1908316827), (234, 180160737), (235, 278173554), (236, 46311351), (237, 133488720), (239, 2140884051),
    (240, 177896652), (241, 236983791), (242, 71368230), (243, 2084058399), (244, 177373932), (245, 310392195),
    (247, 2071049502), (248, 180160737), (249, 239996925), (250, 64321875), (251, 131746941), (252, 1994340339),
    (253, 179057769), (254, 201031008), (255, 84763503), (256, 1585110330), (257, 180160737), (258, 320451684),
    (260, 91809858), (261, 6967944), (263, 1161324), (273, 812844), (274, 1161324), (275, 1509390),
    (276, 1509390), (277, 115884), (280, 812844), (281, 1857870), (282, 1857870), (283, 812844),
    (287, 348480), (290, 1857870), (292, 1098756), (295, 1857870), (297, 2206350), (299, 1857870),
    (305, 63281139), (306, 2477690), (308, 22323256), (309, 64012258), (310, 118241164), (312, 35345671),
    (314, 45251458), (315, 118241164), (317, 39658403), (319, 15752001), (321, 41047619), (329, 22773543),
    (330, 33969210), (331, 52617861), (332, 58386801), (333, 25868628), (334, 25868628), (335, 43065624),
    (343, 696546), (344, 1393506), (345, 348480), (347, 1045026), (348, 14841341), (349, 14841341),
    (351, 14492861), (352, 14841341), (356, 14492861), (358, 1045026), (359, 14841341), (362, 14841341),
    (364, 14492861), (365, 14841341), (367, 750276), (369, 14492861), (372, 14492861), (374, 750276),
    (377, 14492861), (384, 18125931), (385, 11079576), (388, 8066442), (389, 13038483), (391, 2978994),
    (393, 13038483), (394, 10025349), (398, 10025349), (399, 14092710), (406, 17071704), (407, 17071704),
    (409, 5992128), (411, 9120669), (416, 46311351), (417, 32218641), (418, 52249812), (419, 380289012),
    (420, 226531777), (421, 72774542), (422, 164411787), (424, 255750066), (425, 101992831), (426, 131211120),
    (427, 60029880), (428, 532121796), (429, 339970765), (430, 147819734), (431, 310392195), (433, 354747864),
    (434, 162596833), (435, 177373932), (437, 437201232), (438, 240684700), (439, 44168168), (441, 303351846),
    (442, 106835314), (443, 169502460), (444, 81964425), (445, 248217036), (446, 127852933), (447, 7488830),
    (448, 94247331), (450, 141688614), (451, 21324511), (452, 35160192), (454, 532121796), (455, 339970765),
    (456, 147819734), (457, 310392195), (459, 354747864), (460, 162596833), (461, 177373932), (463, 329138088),
    (464, 193121441), (465, 57104794), (466, 104385231), (467, 213299226), (468, 77282579), (469, 97460364),
    (470, 45943377), (472, 201031008), (473, 100515504), (475, 31504002), (476, 106736742), (477, 6221238),
    (478, 12442476), (479, 2911713), (481, 715069338), (482, 435665273), (483, 156261208), (485, 534908601),
    (486, 255504536), (487, 354747864), (488, 174587127), (489, 84286866), (490, 30168618), (491, 125654223),
    (492, 156295917), (493, 140501628), (494, 124599996), (495, 115594734), (496, 115595418)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node8_checked : check (⟨[(300, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(258, 1)], 0⟩ :: ⟨[(250, 1)], 0⟩ :: ⟨[(284, 1)], 0⟩ :: ⟨[(294, 1)], 0⟩ :: rows) node8 = true :=
  by decide +kernel

private def node9 : Refutation 313 :=
  (.combination [
    (0, 212484678), (1, 14234028), (2, 17334504), (3, 1522092), (4, 28816542), (6, 1729902),
    (7, 15639273), (8, 9619788), (9, 793227), (10, 228150), (15, 342225), (17, 342225),
    (18, 1363602), (19, 2156829), (20, 798525), (21, 1591752), (24, 570375), (25, 1363602),
    (29, 222852), (30, 1016079), (32, 217554), (33, 217554), (34, 228150), (35, 1021377),
    (38, 336927), (39, 456300), (43, 565077), (44, 228150), (48, 336927), (50, 228150),
    (51, 1021377), (54, 336927), (55, 456300), (57, 565077), (58, 228150), (65, 336927),
    (67, 907302), (70, 114075), (73, 342225), (76, 679152), (79, 570375), (80, 907302),
    (83, 1135452), (84, 342225), (88, 20134911), (89, 6647286), (90, 940143), (91, 1297962),
    (92, 70638), (93, 648609), (95, 1623933), (96, 1588752), (97, 648609), (98, 2886714),
    (100, 1659390), (101, 2237361), (102, 334023), (103, 2878662), (106, 649353), (108, 70638),
    (109, 3574857), (110, 1623933), (112, 577971), (115, 1875933), (117, 3448761), (118, 5380152),
    (123, 1297962), (124, 70638), (125, 5108895), (126, 2564076), (130, 4224210), (131, 2292819),
    (133, 869589), (134, 754344), (135, 1986105), (137, 2926248), (139, 2544819), (142, 1282038),
    (145, 2222181), (146, 4476210), (150, 3520143), (152, 4460286), (156, 648609), (159, 649353),
    (160, 2600277), (162, 326715), (164, 940143), (166, 2238105), (167, 1950924), (168, 1950924),
    (169, 2564076), (170, 2238105), (172, 3178248), (180, 940143), (182, 4476210), (184, 70638),
    (185, 1623933), (186, 271257), (188, 1931391), (190, 919866), (192, 1895190), (194, 577971),
    (196, 362172), (197, 1875933), (200, 1226580), (202, 5128152), (203, 3826857), (205, 341895),
    (211, 19257), (212, 1588752), (213, 648609), (214, 2544819), (215, 2021562), (216, 3177504),
    (217, 7672971), (218, 79287018), (219, 11548467), (220, 13026144), (221, 13710594), (223, 10864017),
    (224, 12683919), (225, 210786507), (226, 16650054), (227, 28638045), (228, 2996694), (229, 190533393),
    (230, 17334504), (231, 28457235), (233, 143035275), (234, 17150937), (235, 28816542), (237, 12683919),
    (239, 203364792), (240, 16650054), (241, 21216330), (242, 7944504), (243, 192025860), (244, 17334504),
    (245, 26849226), (246, 1588752), (247, 177629601), (248, 18170733), (249, 19275909), (250, 6574860),
    (251, 9277563), (252, 180302388), (253, 20056410), (254, 18400998), (255, 7582332), (256, 194010258),
    (257, 20740860), (258, 31615482), (260, 7224213), (265, 54501696), (266, 9083616), (267, 3231186),
    (270, 538531), (271, 429501), (272, 939399), (275, 217554), (276, 217554), (279, 1368900),
    (280, 2270904), (283, 2270904), (290, 1130154), (295, 1130154), (297, 1130154), (299, 1130154),
    (307, 520339), (308, 4347772), (309, 7991994), (310, 10304238), (312, 3539390), (314, 3044184),
    (315, 8715486), (317, 1301861), (321, 6897882), (322, 5108895), (329, 1979286), (330, 857430),
    (331, 4105956), (332, 2015127), (333, 1904082), (337, 940143), (338, 362172), (339, 940143),
    (340, 940143), (341, 1588752), (342, 668886), (343, 1130154), (344, 1586454), (345, 912600),
    (348, 1130154), (349, 2270904), (351, 1586454), (352, 2270904), (355, 456300), (356, 1358304),
    (359, 1130154), (362, 2270904), (364, 1586454), (365, 2270904), (367, 456300), (369, 1358304),
    (370, 2270904), (371, 2270904), (374, 1140750), (375, 1140750), (377, 456300), (378, 1140750),
    (379, 1140750), (381, 456300), (382, 1140750), (383, 1140750), (389, 688143), (391, 1337496),
    (393, 1211400), (394, 633429), (397, 523257), (398, 2871534), (399, 2544819), (407, 2167467),
    (408, 1931391), (409, 614172), (416, 3177504), (417, 3756219), (419, 48620052), (420, 30970695),
    (421, 13321338), (422, 22644657), (424, 34966692), (425, 17317335), (426, 21313332), (427, 10656666),
    (428, 52003512), (429, 33850515), (430, 15697518), (431, 28457235), (433, 34669008), (434, 16516011),
    (435, 17334504), (437, 65213286), (438, 39936134), (439, 14658982), (441, 48062349), (442, 22785197),
    (443, 30911412), (444, 13760475), (445, 18933192), (446, 8705550), (448, 5327322), (450, 10227642),
    (452, 1522092), (453, 761046), (454, 45571476), (455, 29026488), (456, 12481500), (457, 23671722),
    (459, 29825724), (460, 13280736), (461, 14079972), (463, 29843310), (464, 18444122), (465, 7044934),
    (466, 6126189), (467, 18247437), (468, 6848249), (469, 6651564), (470, 1630551), (472, 28110000),
    (473, 17291334), (474, 6472668), (475, 3236334), (476, 15635922), (477, 4817256), (478, 3161844),
    (481, 79572978), (482, 54855378), (483, 30137778), (484, 26113824), (485, 58832118), (486, 34114518),
    (487, 38091258), (488, 17350398), (489, 9083616), (490, 4154211), (491, 12307557), (492, 13519317),
    (493, 14206065), (494, 14837610), (495, 12646449), (496, 11974968), (498, 77028)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node9_checked : check (⟨[(300, -1)], -1⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(258, 1)], 0⟩ :: ⟨[(250, 1)], 0⟩ :: ⟨[(284, 1)], 0⟩ :: ⟨[(294, 1)], 0⟩ :: rows) node9 = true :=
  by decide +kernel

private def node7 : Refutation 313 :=
  .split 300 0 node8 node9

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node7_checked : check (⟨[(275, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(258, 1)], 0⟩ :: ⟨[(250, 1)], 0⟩ :: ⟨[(284, 1)], 0⟩ :: ⟨[(294, 1)], 0⟩ :: rows) node7 = true :=
  Bool.and_eq_true_iff.mpr ⟨node8_checked, node9_checked⟩

private def node10 : Refutation 313 :=
  (.combination [
    (0, 266833473), (1, 25069512), (2, 2219200), (3, 45295392), (6, 24861462), (7, 13362054),
    (17, 1916568), (18, 1916568), (19, 1916568), (20, 1916568), (21, 1907496), (22, 1916568),
    (23, 1916568), (24, 1916568), (25, 1985918), (28, 1916568), (29, 1916568), (31, 1985918),
    (32, 1985918), (33, 1916568), (34, 1916568), (35, 1907496), (36, 1985918), (37, 69350),
    (38, 9072), (42, 69350), (44, 69350), (45, 69350), (47, 69350), (49, 1916568),
    (50, 1916568), (51, 1916568), (53, 69350), (56, 69350), (57, 1916568), (62, 69350),
    (64, 69350), (67, 1916568), (68, 1916568), (70, 1985918), (71, 1985918), (72, 69350),
    (75, 69350), (78, 69350), (79, 69350), (82, 69350), (83, 69350), (87, 29056092),
    (88, 8185998), (90, 2640202), (91, 911354), (92, 2640202), (94, 984200), (95, 2640202),
    (96, 2640202), (97, 4369050), (99, 3551556), (100, 5280404), (102, 3624402), (104, 911354),
    (107, 911354), (108, 2879754), (109, 1057046), (114, 2640202), (116, 6330952), (117, 6330952),
    (122, 2640202), (124, 8053302), (125, 1968400), (129, 2879754), (130, 4602104), (133, 984200),
    (134, 239552), (136, 239552), (137, 2400650), (138, 6084902), (139, 1489296), (141, 3690750),
    (144, 3690750), (145, 4362552), (149, 5413100), (151, 5413100), (152, 917852), (158, 2713048),
    (159, 6258106), (160, 2640202), (162, 72846), (164, 72846), (165, 2567356), (166, 1822708),
    (167, 1822708), (169, 5346752), (171, 5346752), (176, 984200), (179, 984200), (181, 7002754),
    (187, 1895554), (188, 3617904), (189, 2640202), (191, 984200), (193, 744648), (194, 744648),
    (196, 3384850), (199, 3457696), (201, 1968400), (202, 2706550), (205, 2706550), (208, 5280404),
    (210, 1968400), (211, 1656002), (212, 1656002), (213, 7002754), (214, 1822708), (215, 5280404),
    (216, 8053302), (217, 114670548), (218, 19111758), (219, 19111758), (220, 19111758), (222, 19111758),
    (223, 19111758), (224, 312124468), (225, 25069512), (226, 35859650), (227, 9435742), (228, 298901502),
    (229, 25069512), (230, 44490894), (232, 224055144), (233, 25069512), (234, 45295392), (236, 19111758),
    (238, 309556816), (239, 25069512), (240, 32920046), (241, 11425156), (242, 306477885), (243, 41136045),
    (244, 45096348), (245, 4428900), (246, 293615550), (247, 25069512), (248, 32008692), (249, 10513802),
    (250, 19111758), (251, 272869374), (252, 25069512), (253, 26822148), (254, 12242650), (255, 298782600),
    (256, 25069512), (257, 37175742), (258, 7069102), (259, 13154004), (286, 78422), (291, 69350),
    (292, 5355511), (293, 7341429), (305, 1728848), (307, 9205234), (308, 7611676), (309, 17125840),
    (311, 5934688), (313, 5631334), (316, 4626120), (318, 1168424), (320, 8070820), (328, 3005154),
    (329, 2333352), (330, 4734002), (331, 7374204), (332, 2260506), (333, 2093800), (334, 3916508),
    (336, 911354), (347, 1985918), (348, 1985918), (350, 1985918), (351, 1985918), (354, 78422),
    (355, 1985918), (358, 1985918), (361, 1985918), (363, 1985918), (364, 1985918), (365, 1985918),
    (366, 69350), (368, 1985918), (371, 1985918), (373, 69350), (374, 78422), (376, 1985918),
    (377, 1985918), (384, 1728848), (392, 2779396), (393, 1050548), (396, 4262194), (397, 2772898),
    (398, 6084902), (400, 1656002), (405, 1722350), (406, 4435398), (408, 4362552), (415, 1722350),
    (416, 1795196), (417, 4231680), (418, 41154092), (419, 22341860), (420, 3529628), (421, 16988166),
    (423, 25520322), (424, 6708090), (425, 9886552), (426, 3688524), (427, 75208536), (428, 47843482),
    (429, 20478428), (430, 44490894), (432, 50139024), (433, 22773970), (434, 25069512), (436, 100278048),
    (437, 60917344), (438, 21556640), (440, 75208536), (441, 35847832), (442, 50139024), (443, 25069512),
    (444, 29507912), (445, 13644356), (447, 10236402), (448, 166668), (449, 15863556), (451, 2219200),
    (453, 153811992), (454, 113144544), (455, 72477096), (456, 36238548), (458, 117104847), (459, 76437399),
    (460, 80397702), (461, 48119457), (462, 37195236), (463, 20326466), (464, 3457696), (465, 10981088),
    (466, 22639526), (467, 5770756), (468, 8083816), (469, 4041908), (471, 26822148), (472, 13411074),
    (474, 2336848), (475, 13995286), (476, 584212), (477, 1168424), (478, 584212), (480, 57863436),
    (481, 35827616), (482, 13791796), (483, 23037538), (484, 39863026), (485, 17827206), (486, 21862616),
    (487, 10931308), (488, 11915508), (489, 2023728), (490, 13881134), (491, 22606238), (492, 19966036),
    (493, 17426192), (494, 18915488), (495, 15457792)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node10_checked : check (⟨[(275, -1)], -1⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(258, 1)], 0⟩ :: ⟨[(250, 1)], 0⟩ :: ⟨[(284, 1)], 0⟩ :: ⟨[(294, 1)], 0⟩ :: rows) node10 = true :=
  by decide +kernel

private def node6 : Refutation 313 :=
  .split 275 0 node7 node10

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node6_checked : check (⟨[(245, 1)], 0⟩ :: ⟨[(258, 1)], 0⟩ :: ⟨[(250, 1)], 0⟩ :: ⟨[(284, 1)], 0⟩ :: ⟨[(294, 1)], 0⟩ :: rows) node6 = true :=
  Bool.and_eq_true_iff.mpr ⟨node7_checked, node10_checked⟩

private def node11 : Refutation 313 :=
  (.combination [
    (0, 130149232), (1, 760512), (2, 18620040), (5, 8965137), (6, 5460850), (7, 39953),
    (10, 7922), (12, 39953), (15, 96093), (16, 609420), (17, 649373), (18, 569467),
    (19, 609420), (20, 601498), (21, 577732), (22, 577389), (23, 617342), (25, 601498),
    (27, 537436), (28, 577389), (30, 601498), (31, 601498), (32, 609420), (33, 649373),
    (34, 601498), (36, 32031), (37, 7922), (41, 24109), (42, 617342), (46, 24109),
    (47, 58408), (48, 473374), (49, 513327), (50, 577732), (51, 601498), (52, 168077),
    (54, 104358), (55, 160155), (57, 120202), (61, 194454), (63, 160155), (66, 473374),
    (67, 513327), (69, 601498), (70, 601498), (71, 144311), (74, 128124), (75, 18112),
    (77, 160155), (78, 120202), (81, 194454), (82, 154501), (84, 5654), (86, 10253043),
    (87, 4396536), (88, 168659), (89, 408184), (90, 776557), (91, 57118), (93, 1124344),
    (94, 576843), (95, 408184), (96, 985027), (98, 1353400), (99, 633961), (101, 1618006),
    (106, 776557), (107, 2069560), (108, 1618006), (113, 408184), (114, 368373), (115, 3014776),
    (116, 1249633), (117, 92864), (121, 315320), (122, 683693), (123, 2921912), (124, 1031480),
    (126, 168659), (128, 2589285), (129, 3902874), (132, 1293003), (133, 1843783), (135, 2012442),
    (137, 1890432), (140, 2788999), (143, 2957658), (144, 576843), (148, 2788999), (150, 2957658),
    (151, 576843), (156, 83181), (157, 901846), (158, 901846), (159, 57118), (160, 716160),
    (161, 325003), (163, 493662), (165, 451554), (166, 451554), (167, 799341), (169, 43370),
    (170, 125289), (171, 451554), (172, 736746), (173, 451554), (174, 1167714), (176, 168659),
    (180, 702132), (182, 1438878), (183, 1293003), (184, 26063), (186, 1153686), (187, 1153686),
    (190, 1150407), (191, 550780), (194, 719439), (200, 2586006), (201, 182407), (204, 351066),
    (206, 594150), (209, 3899595), (210, 394436), (211, 225777), (212, 1153686), (213, 1890432),
    (214, 451554), (215, 4476438), (216, 43429508), (217, 7136877), (218, 7256736), (219, 7232970),
    (221, 7145485), (222, 7136877), (223, 123169482), (224, 9061230), (225, 17674824), (226, 945216),
    (227, 114186699), (228, 18202284), (229, 19196883), (231, 93348990), (232, 9157323), (233, 18620040),
    (235, 6728739), (236, 272092), (237, 115018860), (238, 9469368), (239, 12131160), (240, 4354428),
    (241, 114983211), (242, 9445602), (243, 11026041), (244, 4722801), (245, 101159439), (246, 9618078),
    (247, 9652002), (248, 4800558), (249, 6815307), (250, 106386705), (251, 9098320), (252, 11534335),
    (253, 3943127), (254, 106629462), (255, 9445602), (256, 10800264), (257, 4497024), (258, 4840811),
    (262, 519408), (264, 86568), (269, 47532), (271, 185524), (276, 79906), (277, 32374),
    (281, 272092), (283, 272092), (286, 3054940), (287, 3656438), (288, 64062), (290, 23766),
    (293, 5654), (295, 23766), (303, 301610), (305, 708350), (306, 2752852), (307, 5742396),
    (310, 3237169), (312, 1901280), (313, 1580439), (315, 25443), (317, 1549325), (319, 903108),
    (322, 147681), (327, 431256), (328, 392139), (330, 318737), (331, 955973), (333, 660024),
    (335, 168659), (336, 168659), (337, 261523), (339, 251840), (340, 142596), (341, 79906),
    (342, 64062), (344, 31688), (346, 681404), (347, 601498), (349, 665560), (350, 601498),
    (352, 617342), (354, 537436), (357, 681404), (360, 873590), (362, 665560), (363, 873590),
    (364, 74252), (365, 82174), (367, 867936), (370, 657638), (373, 248326), (374, 5654),
    (375, 665560), (377, 873590), (378, 74252), (379, 58408), (381, 266438), (386, 182407),
    (387, 1435599), (389, 1786665), (391, 2012442), (392, 2731881), (393, 1313589), (396, 2731881),
    (397, 1890432), (412, 142596), (416, 2042137), (417, 30573624), (418, 19586412), (419, 8599200),
    (420, 15784392), (422, 22457610), (423, 11470398), (424, 14341596), (425, 7170798), (426, 76787532),
    (427, 57590649), (428, 38393766), (429, 19196883), (431, 58585248), (432, 39388365), (433, 40382964),
    (434, 22180680), (435, 36437106), (436, 21054235), (437, 5671364), (439, 27279783), (440, 11896912),
    (441, 18122460), (442, 8965137), (443, 10990392), (444, 5114940), (446, 3422304), (448, 5875452),
    (450, 760512), (452, 9445602), (453, 4722801), (455, 4741317), (456, 3160878), (457, 4722801),
    (461, 9652002), (462, 4826001), (464, 50886), (465, 4834482), (466, 8481), (467, 16962),
    (470, 12663220), (471, 6621337), (472, 579454), (473, 3128673), (474, 7508027), (475, 1466144),
    (476, 2352834), (477, 1140768), (479, 10800264), (480, 5400132), (482, 1806216), (483, 5851686),
    (484, 451554), (485, 903108), (486, 451554), (487, 4247230), (488, 1385637), (489, 6683873),
    (490, 7284482), (491, 7244478), (492, 9102348), (493, 4783812), (494, 5295871)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node11_checked : check (⟨[(245, -1)], -1⟩ :: ⟨[(258, 1)], 0⟩ :: ⟨[(250, 1)], 0⟩ :: ⟨[(284, 1)], 0⟩ :: ⟨[(294, 1)], 0⟩ :: rows) node11 = true :=
  by decide +kernel

private def node5 : Refutation 313 :=
  .split 245 0 node6 node11

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node5_checked : check (⟨[(258, 1)], 0⟩ :: ⟨[(250, 1)], 0⟩ :: ⟨[(284, 1)], 0⟩ :: ⟨[(294, 1)], 0⟩ :: rows) node5 = true :=
  Bool.and_eq_true_iff.mpr ⟨node6_checked, node11_checked⟩

private def node13 : Refutation 313 :=
  (.combination [
    (0, 5154399324), (1, 12778125976), (2, 1747997550), (5, 3645195398), (6, 2280395771), (7, 211214723),
    (9, 20437532), (12, 31143183), (14, 31143183), (16, 231652255), (17, 442866978), (19, 211214723),
    (21, 512498966), (22, 20437532), (23, 231652255), (24, 27266985), (25, 57274656), (27, 211214723),
    (28, 422429446), (30, 479704102), (31, 512498966), (32, 51580715), (33, 262795438), (35, 27266985),
    (36, 237346196), (37, 31143183), (40, 95081230), (41, 216908664), (42, 24313730), (45, 31143183),
    (46, 237346196), (47, 512498966), (48, 51580715), (49, 262795438), (50, 512498966), (51, 57274656),
    (52, 332427426), (54, 481355783), (55, 216908664), (57, 5693941), (58, 32794864), (61, 481355783),
    (63, 270141060), (66, 231652255), (67, 442866978), (69, 512498966), (70, 417417736), (71, 512498966),
    (74, 301284243), (77, 36837124), (78, 185765481), (79, 392937944), (81, 661427323), (82, 450212600),
    (86, 4566028700), (87, 1811833878), (89, 7787001), (93, 175143923), (94, 175143923), (95, 175143923),
    (96, 182930924), (98, 175143923), (99, 175143923), (101, 350287846), (107, 167356922), (108, 779088549),
    (113, 7787001), (115, 159569921), (116, 175143923), (121, 7787001), (123, 167356922), (124, 779088549),
    (128, 175143923), (129, 159569921), (132, 175143923), (133, 167356922), (135, 167356922), (139, 350287846),
    (140, 159569921), (143, 159569921), (144, 15574002), (147, 15574002), (148, 167356922), (150, 167356922),
    (157, 611731627), (161, 603944626), (163, 603944626), (171, 611731627), (174, 175143923), (175, 603944626),
    (178, 603944626), (186, 350287846), (190, 175143923), (191, 342500845), (194, 342500845), (197, 261443781),
    (209, 334713844), (210, 7787001), (211, 7787001), (212, 15574002), (213, 350287846), (214, 611731627),
    (215, 350287846), (216, 18874695956), (217, 2950238633), (218, 2914039940), (219, 2934477472), (221, 2434974269),
    (222, 3068782085), (223, 46180658472), (224, 4452315216), (225, 5418387312), (226, 1309763112), (227, 46725948246),
    (228, 4295921390), (229, 5075886467), (230, 1667837959), (231, 37898966649), (232, 4455176259), (233, 4532397570),
    (234, 1392200010), (235, 3068782085), (237, 50663905104), (238, 5722906916), (239, 6377862578), (241, 48222110937),
    (242, 4328716254), (243, 5177760327), (244, 1811833878), (245, 37329760956), (246, 5089262747), (247, 6377862578),
    (248, 611731627), (249, 2827182457), (250, 44721615669), (251, 5059636120), (252, 5731918840), (253, 1073091101),
    (254, 44112950430), (255, 4836136010), (256, 4566028700), (257, 1827407880), (258, 1505815845), (270, 267850948),
    (271, 61528088), (272, 308726012), (273, 422429446), (274, 422429446), (275, 226975884), (276, 40875064),
    (278, 61528088), (279, 360143080), (280, 360143080), (281, 61528088), (285, 57274656), (287, 30007671),
    (288, 479704102), (289, 360143080), (297, 360143080), (303, 313109184), (304, 306234339), (305, 1370739930),
    (306, 388010327), (307, 949512896), (308, 680017630), (312, 1861326354), (313, 566029382), (317, 448188480),
    (327, 612972986), (328, 919275138), (329, 764568747), (330, 883204338), (331, 906660361), (332, 906660361),
    (333, 901732744), (341, 154578498), (342, 195453562), (345, 298614992), (346, 520579166), (347, 417417736),
    (349, 479704102), (350, 417417736), (352, 13608079), (354, 360143080), (356, 298614992), (357, 615660396),
    (358, 62286366), (360, 512498966), (362, 479704102), (363, 417417736), (364, 496099374), (367, 872642046),
    (370, 975803476), (371, 62286366), (373, 512498966), (375, 479704102), (377, 30007671), (378, 496099374),
    (379, 360143080), (380, 360143080), (381, 392937944), (382, 167356922), (383, 175143923), (386, 175143923),
    (387, 159569921), (389, 167356922), (391, 159569921), (392, 159569921), (396, 167356922), (400, 596157625),
    (402, 261443781), (403, 428800703), (408, 596157625), (409, 611731627), (410, 428800703), (412, 334713844),
    (413, 350287846), (416, 441822702), (417, 8117893200), (418, 4958781896), (419, 1799670592), (420, 2798861088),
    (422, 4975341096), (423, 1816229792), (424, 1832788992), (426, 6216412334), (427, 3488381456), (428, 760350578),
    (429, 1740210549), (431, 3588328903), (432, 860298025), (433, 960245472), (435, 8028392670), (436, 4888195110),
    (437, 1747997550), (439, 4965416421), (440, 1825218861), (441, 1902440172), (442, 231663933), (443, 21811198424),
    (444, 17294662200), (446, 13845568814), (447, 7467706236), (448, 16088291508), (449, 11571755284), (450, 10365384592),
    (451, 4642477676), (452, 6443861748), (453, 3643964681), (454, 844067614), (455, 1554092571), (457, 3926979372),
    (458, 1127082305), (459, 1410096996), (460, 705048498), (461, 16686661226), (462, 10920530275), (463, 5154399324),
    (465, 12209130106), (466, 6442999155), (467, 7731598986), (468, 3865799493), (470, 13799997874), (471, 9589358615),
    (472, 5378719356), (473, 3585736638), (474, 9813452855), (475, 5602813596), (476, 5826907836), (477, 2913453918),
    (479, 7299667520), (480, 4561046700), (481, 1822425880), (482, 911212940), (483, 4290939390), (484, 1552318570),
    (485, 1282211260), (486, 100891010), (487, 3464903450), (488, 1090358298), (489, 2598434231), (490, 1966265072),
    (491, 2541798006), (492, 1831960459), (493, 2108978242), (494, 1966077913)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node13_checked : check (⟨[(280, 1)], 0⟩ :: ⟨[(258, -1)], -1⟩ :: ⟨[(250, 1)], 0⟩ :: ⟨[(284, 1)], 0⟩ :: ⟨[(294, 1)], 0⟩ :: rows) node13 = true :=
  by decide +kernel

private def node14 : Refutation 313 :=
  (.combination [
    (0, 273835782), (1, 103280312), (2, 16442964), (4, 5495510), (5, 13661328), (6, 8302876),
    (7, 1020448), (9, 128106), (11, 128106), (16, 1148554), (17, 2169002), (19, 1020448),
    (21, 7056546), (23, 1020448), (26, 1148554), (29, 128106), (30, 97776), (31, 4759438),
    (32, 128106), (33, 1148554), (36, 1118224), (41, 1118224), (44, 128106), (46, 1246330),
    (48, 128106), (49, 1148554), (50, 7056546), (52, 5779886), (54, 7056546), (55, 1118224),
    (59, 4661662), (61, 6928440), (63, 5907992), (66, 892342), (67, 1912790), (69, 1882460),
    (70, 1882460), (71, 2138672), (74, 1118224), (76, 4917874), (78, 1118224), (81, 1020448),
    (84, 4887544), (85, 225882), (86, 16162872), (87, 6943584), (88, 387108), (89, 1292328),
    (90, 1292328), (91, 770156), (94, 1376985), (95, 989877), (96, 2669313), (98, 2282205),
    (99, 1540312), (101, 774216), (102, 302451), (106, 1305098), (107, 1237861), (108, 2012077),
    (111, 387108), (112, 992010), (113, 615539), (114, 302451), (115, 1540312), (118, 71887),
    (120, 315221), (121, 977107), (122, 1364215), (123, 3291635), (126, 219721), (127, 606829),
    (128, 2282205), (129, 2282205), (133, 383048), (135, 770156), (136, 302451), (137, 3358872),
    (138, 387108), (139, 774216), (140, 383048), (143, 770156), (144, 3358872), (145, 302451),
    (147, 774216), (148, 2062484), (150, 2449592), (155, 989877), (156, 602769), (157, 4596733),
    (158, 2282205), (159, 1540312), (161, 1927420), (163, 2314528), (169, 387108), (172, 1076667),
    (173, 2314528), (175, 3606856), (177, 1679436), (184, 606829), (185, 219721), (186, 3056421),
    (187, 3056421), (188, 774216), (191, 770156), (194, 1157264), (195, 302451), (197, 2314528),
    (201, 770156), (204, 1157264), (206, 302451), (210, 909280), (211, 522172), (212, 3358872),
    (213, 3358872), (215, 3358872), (216, 70738640), (217, 10215666), (218, 11364220), (219, 11364220),
    (221, 7918558), (222, 11492326), (223, 176362188), (224, 17016000), (225, 21445104), (226, 4633116),
    (227, 176362188), (228, 17016000), (229, 21445104), (230, 4633116), (231, 142353438), (232, 20461662),
    (233, 22350324), (234, 2953680), (235, 11492326), (237, 215732328), (238, 37892310), (239, 21945132),
    (241, 172896486), (242, 17016000), (243, 17979402), (244, 6943584), (245, 200169318), (246, 34446648),
    (247, 27936078), (249, 10471878), (250, 190410534), (251, 24995218), (252, 20787868), (253, 6830664),
    (254, 173920020), (255, 20077344), (256, 18473340), (257, 6830664), (258, 8510100), (259, 55130592),
    (261, 9188432), (265, 16829400), (267, 2472300), (268, 3216950), (272, 2297108), (275, 2297108),
    (279, 1784684), (280, 1784684), (282, 256212), (283, 256212), (285, 97776), (287, 97776),
    (288, 2138672), (289, 2297108), (292, 97776), (297, 2138672), (306, 1707982), (307, 3474208),
    (308, 3474208), (312, 1246330), (313, 1163740), (314, 317546), (316, 5990946), (325, 663326),
    (326, 207224), (331, 583041), (332, 115336), (333, 723917), (335, 689559), (336, 774216),
    (338, 774216), (343, 2297108), (344, 2297108), (345, 2040896), (346, 2394884), (347, 2138672),
    (349, 2394884), (350, 2138672), (352, 256212), (353, 256212), (355, 128106), (356, 2040896),
    (357, 7056546), (359, 4661662), (360, 6800334), (362, 2394884), (363, 2138672), (364, 7056546),
    (366, 6928440), (367, 6800334), (370, 4179568), (371, 2266778), (373, 2138672), (374, 128106),
    (375, 2040896), (378, 30330), (379, 30330), (385, 1607549), (396, 977107), (397, 2584656),
    (400, 1237861), (401, 2314528), (403, 1927420), (408, 2314528), (409, 3358872), (410, 3291635),
    (417, 37136472), (418, 23798692), (419, 10460912), (420, 12178872), (422, 24753588), (423, 11415808),
    (424, 12370704), (425, 4620936), (426, 37136472), (427, 23798692), (428, 10460912), (429, 12178872),
    (431, 24753588), (432, 11415808), (433, 12370704), (434, 4620936), (435, 55236252), (436, 35839608),
    (437, 16442964), (439, 37728270), (440, 18331626), (441, 20220288), (442, 5665986), (443, 144677916),
    (444, 123979114), (446, 86320500), (447, 64375368), (448, 106785606), (449, 86086804), (450, 68893296),
    (451, 31000986), (452, 23273664), (453, 13401586), (454, 3529508), (455, 4092234), (457, 13201248),
    (458, 3329170), (459, 3128832), (461, 137786592), (462, 109850514), (463, 81914436), (464, 53978358),
    (465, 103339944), (466, 75403866), (467, 68893296), (468, 34446648), (470, 42167488), (471, 28210284),
    (472, 14253080), (473, 7126540), (474, 24002934), (475, 10045730), (476, 5838380), (479, 32909376),
    (480, 21266700), (481, 9624024), (482, 4812012), (483, 19662696), (484, 8020020), (485, 6416016),
    (487, 13325998), (488, 1816251), (489, 8955943), (490, 7330974), (491, 11320288), (492, 8575793),
    (493, 8579853), (494, 9983349)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node14_checked : check (⟨[(280, -1)], -1⟩ :: ⟨[(258, -1)], -1⟩ :: ⟨[(250, 1)], 0⟩ :: ⟨[(284, 1)], 0⟩ :: ⟨[(294, 1)], 0⟩ :: rows) node14 = true :=
  by decide +kernel

private def node12 : Refutation 313 :=
  .split 280 0 node13 node14

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node12_checked : check (⟨[(258, -1)], -1⟩ :: ⟨[(250, 1)], 0⟩ :: ⟨[(284, 1)], 0⟩ :: ⟨[(294, 1)], 0⟩ :: rows) node12 = true :=
  Bool.and_eq_true_iff.mpr ⟨node13_checked, node14_checked⟩

private def node4 : Refutation 313 :=
  .split 258 0 node5 node12

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node4_checked : check (⟨[(250, 1)], 0⟩ :: ⟨[(284, 1)], 0⟩ :: ⟨[(294, 1)], 0⟩ :: rows) node4 = true :=
  Bool.and_eq_true_iff.mpr ⟨node5_checked, node12_checked⟩

private def node19 : Refutation 313 :=
  (.combination [
    (0, 5983704), (1, 5902542), (2, 3664224), (4, 60319170), (7, 3119697), (8, 1849134),
    (9, 181509), (11, 181509), (13, 181509), (18, 363018), (19, 544527), (21, 181509),
    (25, 181509), (28, 363018), (31, 181509), (34, 181509), (35, 363018), (38, 181509),
    (43, 181509), (46, 181509), (48, 363018), (50, 181509), (51, 363018), (54, 181509),
    (57, 181509), (63, 181509), (65, 363018), (69, 181509), (76, 181509), (80, 181509),
    (83, 316612), (84, 135103), (86, 46406), (87, 46406), (88, 4213044), (89, 1385505),
    (90, 343872), (91, 9018), (92, 119367), (93, 128385), (95, 117963), (96, 351693),
    (97, 9018), (98, 360711), (99, 207153), (100, 263907), (101, 480078), (103, 469656),
    (108, 328650), (109, 600642), (110, 579798), (115, 218301), (116, 110349), (118, 690147),
    (120, 134589), (122, 209283), (123, 143607), (124, 253956), (126, 1177626), (128, 9018),
    (130, 490293), (132, 128385), (134, 126981), (135, 128385), (137, 472257), (141, 923670),
    (143, 472257), (144, 128385), (147, 591624), (148, 600642), (149, 862218), (150, 560358),
    (151, 481275), (154, 31266), (159, 470853), (160, 691551), (161, 128385), (162, 108945),
    (163, 117963), (165, 461835), (167, 926478), (168, 944514), (170, 228312), (172, 572184),
    (173, 705780), (175, 172071), (177, 581202), (180, 925074), (188, 943110), (189, 391365),
    (190, 128385), (192, 117963), (193, 590220), (196, 934092), (204, 71874), (206, 271998),
    (207, 61452), (208, 191241), (209, 772443), (211, 61452), (212, 363312), (213, 19440),
    (214, 644328), (215, 1416771), (216, 1416771), (218, 15451020), (219, 2030643), (220, 2393661),
    (221, 2393661), (223, 1304607), (224, 2575170), (225, 36820971), (226, 3664224), (227, 5521869),
    (229, 38644572), (230, 3664224), (231, 3681246), (232, 1832112), (233, 35412174), (234, 4753278),
    (235, 5894118), (236, 58320), (237, 2575170), (239, 41401251), (240, 3664224), (241, 6437925),
    (243, 40739157), (244, 3664224), (245, 5775831), (246, 441396), (247, 28877472), (248, 4753278),
    (249, 5956650), (250, 27054), (251, 2393661), (252, 29246148), (253, 4208751), (254, 5983704),
    (256, 35672445), (257, 4208751), (258, 4058874), (259, 1213839), (260, 1443825), (262, 17424864),
    (263, 2904144), (274, 726036), (277, 726036), (284, 363018), (285, 363018), (290, 363018),
    (295, 363018), (297, 363018), (299, 363018), (305, 9177), (306, 937080), (307, 733026),
    (309, 1849134), (310, 17022), (312, 701760), (313, 1385505), (314, 1849134), (315, 1407738),
    (319, 367527), (321, 81591), (326, 22755), (329, 270405), (330, 393489), (334, 591624),
    (335, 561549), (336, 1197), (337, 343872), (338, 343872), (340, 334854), (341, 343872),
    (342, 343872), (345, 726036), (346, 726036), (347, 363018), (348, 726036), (349, 363018),
    (351, 726036), (352, 363018), (354, 363018), (355, 363018), (357, 46406), (358, 363018),
    (359, 726036), (362, 363018), (364, 726036), (365, 363018), (366, 363018), (367, 363018),
    (368, 46406), (372, 363018), (373, 46406), (376, 46406), (377, 363018), (380, 316612),
    (381, 316612), (386, 218301), (389, 119367), (390, 490293), (396, 679725), (398, 222690),
    (399, 461835), (402, 108945), (407, 108945), (409, 110349), (411, 472257), (412, 253956),
    (414, 581202), (415, 490293), (419, 10992672), (420, 7319937), (421, 3647202), (422, 5521869),
    (424, 7328448), (425, 3655713), (426, 3664224), (428, 3664224), (429, 1832112), (431, 51066),
    (432, 34044), (433, 1832112), (437, 17574138), (438, 12440100), (439, 7306062), (440, 4335624),
    (441, 12879180), (442, 7745142), (443, 8184222), (444, 3547584), (445, 14656896), (446, 10068105),
    (447, 5479314), (448, 6437925), (450, 10992672), (451, 6403881), (452, 7328448), (453, 3664224),
    (454, 12008520), (455, 8081823), (456, 4155126), (457, 4893039), (459, 8785692), (460, 4858995),
    (461, 5562864), (462, 2781432), (463, 17761734), (464, 11832138), (465, 5902542), (467, 13035510),
    (468, 7105914), (469, 8309286), (470, 3610116), (472, 15745950), (473, 10129773), (474, 4513596),
    (476, 11537199), (477, 5921022), (478, 7328448), (479, 3119697), (481, 8462916), (482, 5699472),
    (483, 2936028), (484, 1631196), (485, 5468004), (486, 2704560), (487, 2473092), (488, 692019),
    (489, 2718520), (490, 1334475), (491, 2999823), (492, 2509530), (493, 3682296), (494, 2101113),
    (495, 2800278), (496, 3153858)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node19_checked : check (⟨[(290, 1)], 0⟩ :: ⟨[(280, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(238, 1)], 0⟩ :: ⟨[(250, -1)], -1⟩ :: ⟨[(284, 1)], 0⟩ :: ⟨[(294, 1)], 0⟩ :: rows) node19 = true :=
  by decide +kernel

private def node20 : Refutation 313 :=
  (.combination [
    (0, 234474528), (1, 31440948), (2, 9687060), (3, 124884), (4, 259141923), (7, 15913494),
    (8, 9722934), (9, 1031760), (11, 515880), (15, 515880), (18, 1547640), (19, 2579400),
    (21, 1031760), (24, 515880), (25, 1547640), (28, 1031760), (35, 1031760), (38, 1547640),
    (40, 515880), (43, 1031760), (46, 515880), (48, 1547640), (50, 515880), (51, 1547640),
    (54, 1031760), (57, 515880), (58, 515880), (65, 1031760), (67, 1031760), (73, 515880),
    (76, 1547640), (80, 1031760), (83, 1235974), (84, 204214), (85, 311666), (87, 311666),
    (88, 21477300), (89, 8802654), (90, 2482638), (92, 1821816), (93, 219870), (95, 567966),
    (96, 1111464), (99, 72588), (100, 2860692), (103, 696192), (105, 1111464), (107, 410436),
    (108, 1656930), (109, 1371174), (110, 2067366), (111, 219870), (114, 25680), (116, 1601946),
    (118, 3669312), (122, 245550), (124, 710352), (126, 6371820), (127, 219870), (129, 1331334),
    (130, 931434), (131, 1601946), (133, 348096), (136, 1331334), (137, 1151304), (140, 439740),
    (143, 2482638), (147, 2973120), (148, 2702508), (149, 5354040), (150, 465420), (151, 3153150),
    (154, 2507700), (156, 219870), (158, 983238), (159, 1279530), (160, 4923162), (162, 348096),
    (164, 983238), (165, 1499400), (167, 8608908), (169, 439740), (170, 838578), (172, 3321216),
    (173, 4965276), (175, 1684728), (177, 3321216), (180, 5803854), (186, 1899300), (189, 6024552),
    (190, 1135932), (191, 1135932), (193, 1719270), (195, 1899300), (204, 102546), (206, 2303436),
    (208, 1924362), (209, 3643632), (211, 670512), (212, 2585184), (213, 102546), (214, 4888620),
    (215, 2507700), (216, 8608908), (218, 81036324), (219, 11270574), (220, 12818214), (221, 14365854),
    (223, 9722934), (224, 12818214), (225, 185285583), (226, 20556414), (227, 18612927), (228, 7856442),
    (229, 201933702), (230, 19008774), (231, 19383426), (232, 9473166), (233, 182131107), (234, 23651694),
    (235, 24343071), (236, 5080014), (237, 14365854), (239, 209686770), (240, 19008774), (241, 27136494),
    (242, 4304454), (243, 219383874), (244, 17461134), (245, 30643038), (246, 2482638), (247, 153916440),
    (248, 22104054), (249, 31440948), (251, 9722934), (252, 184423146), (253, 23651694), (254, 26635110),
    (255, 4805838), (256, 185148258), (257, 22104054), (258, 21169662), (259, 6627654), (260, 9110292),
    (262, 55715040), (263, 9285840), (264, 55715040), (266, 9285840), (274, 3095280), (280, 3095280),
    (290, 2063520), (295, 2063520), (297, 2063520), (299, 2063520), (300, 908664), (302, 2951562),
    (304, 1004082), (307, 4611456), (309, 318852), (310, 249768), (311, 489837), (313, 6591045),
    (314, 5418480), (315, 8787936), (317, 2016198), (319, 274176), (320, 6101208), (322, 76656),
    (325, 1129629), (329, 517878), (334, 781362), (336, 1371174), (337, 3594102), (338, 2702508),
    (339, 2237088), (340, 4033842), (341, 3685746), (342, 583338), (344, 2063520), (345, 3095280),
    (346, 2063520), (348, 3095280), (349, 3095280), (351, 2063520), (352, 3095280), (354, 1031760),
    (356, 1031760), (357, 311666), (358, 2063520), (359, 3095280), (362, 2063520), (364, 2063520),
    (365, 2063520), (366, 1031760), (368, 311666), (370, 3095280), (371, 2063520), (372, 1031760),
    (373, 311666), (374, 1031760), (376, 311666), (378, 1031760), (380, 720094), (382, 720094),
    (386, 2933280), (392, 670512), (396, 465420), (404, 696192), (409, 270612), (411, 3203892),
    (412, 2507700), (414, 1719270), (419, 25399944), (420, 14962311), (421, 4524678), (422, 2900043),
    (424, 12699972), (425, 2262339), (428, 19196100), (429, 9535608), (431, 437094), (433, 9660492),
    (435, 124884), (436, 62442), (437, 57936132), (438, 38673075), (439, 19410018), (440, 5226975),
    (441, 39364452), (442, 20101395), (443, 20792772), (444, 7301106), (445, 50208372), (446, 32794812),
    (447, 15381252), (448, 18527586), (450, 35504052), (451, 18090492), (452, 20799732), (453, 10399866),
    (454, 54948708), (455, 35576244), (456, 16203780), (457, 25677762), (459, 39970212), (460, 20597748),
    (461, 24991716), (462, 12495858), (463, 82225656), (464, 52800906), (465, 23376156), (467, 60121602),
    (468, 30696852), (469, 38017548), (470, 15913494), (472, 59581188), (473, 38026092), (474, 16470996),
    (475, 544266), (476, 40735332), (477, 19180236), (478, 21889476), (479, 7849458), (481, 42459732),
    (482, 27917724), (483, 13375716), (484, 5461362), (485, 26983332), (486, 12441324), (487, 11506932),
    (488, 2658186), (489, 11134456), (490, 6944922), (491, 12508062), (492, 11466048), (493, 18126186),
    (494, 12200172), (495, 13973748), (496, 13216950), (497, 4843530)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node20_checked : check (⟨[(290, -1)], -1⟩ :: ⟨[(280, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(238, 1)], 0⟩ :: ⟨[(250, -1)], -1⟩ :: ⟨[(284, 1)], 0⟩ :: ⟨[(294, 1)], 0⟩ :: rows) node20 = true :=
  by decide +kernel

private def node18 : Refutation 313 :=
  .split 290 0 node19 node20

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node18_checked : check (⟨[(280, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(238, 1)], 0⟩ :: ⟨[(250, -1)], -1⟩ :: ⟨[(284, 1)], 0⟩ :: ⟨[(294, 1)], 0⟩ :: rows) node18 = true :=
  Bool.and_eq_true_iff.mpr ⟨node19_checked, node20_checked⟩

private def node21 : Refutation 313 :=
  (.combination [
    (0, 2643), (3, 3363), (6, 186), (7, 114), (8, 14), (10, 1),
    (12, 1), (17, 15), (18, 29), (20, 14), (24, 14), (27, 15),
    (30, 1), (33, 1), (34, 15), (37, 14), (42, 14), (45, 1),
    (47, 15), (49, 1), (50, 15), (53, 14), (56, 14), (62, 1),
    (64, 15), (67, 11), (68, 25), (70, 24), (71, 24), (75, 14),
    (79, 14), (82, 14), (85, 1), (86, 1), (87, 177), (88, 135),
    (89, 14), (90, 29), (91, 29), (92, 22), (94, 22), (103, 29),
    (104, 29), (106, 8), (110, 29), (112, 29), (113, 8), (119, 6),
    (121, 8), (122, 6), (123, 6), (126, 16), (128, 22), (129, 20),
    (130, 20), (131, 6), (133, 6), (135, 7), (136, 7), (137, 14),
    (140, 72), (142, 7), (144, 7), (146, 14), (148, 72), (149, 36),
    (150, 36), (155, 22), (157, 22), (158, 14), (159, 14), (163, 7),
    (164, 7), (165, 14), (167, 72), (170, 7), (171, 7), (173, 14),
    (174, 72), (176, 36), (178, 36), (187, 72), (188, 72), (192, 29),
    (195, 43), (202, 29), (205, 43), (211, 14), (213, 86), (214, 86),
    (217, 968), (218, 141), (219, 156), (220, 156), (222, 111), (223, 159),
    (224, 2394), (225, 228), (226, 228), (227, 114), (228, 2394), (229, 228),
    (230, 228), (231, 114), (232, 2190), (233, 273), (234, 288), (235, 69),
    (236, 159), (238, 2394), (239, 228), (240, 228), (241, 114), (242, 2394),
    (243, 228), (244, 228), (245, 114), (246, 2190), (247, 273), (248, 288),
    (249, 69), (250, 141), (251, 2394), (252, 270), (253, 264), (254, 92),
    (255, 2394), (256, 270), (257, 264), (258, 92), (259, 135), (261, 720),
    (262, 120), (263, 36), (264, 36), (265, 12), (273, 30), (276, 30),
    (280, 24), (281, 24), (289, 28), (294, 28), (296, 28), (298, 28),
    (299, 72), (300, 72), (301, 70), (302, 70), (310, 1), (312, 87),
    (315, 1), (317, 87), (318, 4), (320, 4), (327, 21), (335, 14),
    (336, 72), (337, 72), (339, 52), (340, 58), (341, 14), (344, 30),
    (345, 30), (346, 28), (347, 30), (348, 28), (350, 30), (351, 28),
    (353, 2), (354, 2), (356, 1), (357, 28), (358, 30), (361, 28),
    (363, 30), (364, 28), (365, 2), (366, 2), (367, 1), (369, 4),
    (370, 4), (371, 26), (372, 1), (375, 1), (376, 26), (379, 1),
    (380, 1), (385, 8), (386, 8), (397, 6), (398, 14), (410, 14),
    (411, 6), (418, 228), (419, 114), (423, 114), (427, 228), (428, 114),
    (432, 114), (436, 594), (437, 375), (438, 156), (439, 6), (440, 390),
    (441, 171), (442, 186), (443, 51), (444, 228), (445, 114), (449, 114),
    (453, 228), (454, 114), (458, 114), (462, 594), (463, 375), (464, 156),
    (465, 6), (466, 390), (467, 171), (468, 186), (469, 51), (471, 444),
    (472, 276), (473, 108), (474, 44), (475, 266), (476, 98), (477, 88),
    (478, 2), (480, 444), (481, 276), (482, 108), (483, 44), (484, 266),
    (485, 98), (486, 88), (487, 2), (488, 95), (489, 36), (490, 116),
    (491, 116), (492, 48), (493, 106), (494, 112), (495, 180)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node21_checked : check (⟨[(280, -1)], -1⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(238, 1)], 0⟩ :: ⟨[(250, -1)], -1⟩ :: ⟨[(284, 1)], 0⟩ :: ⟨[(294, 1)], 0⟩ :: rows) node21 = true :=
  by decide +kernel

private def node17 : Refutation 313 :=
  .split 280 0 node18 node21

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node17_checked : check (⟨[(235, 1)], 0⟩ :: ⟨[(238, 1)], 0⟩ :: ⟨[(250, -1)], -1⟩ :: ⟨[(284, 1)], 0⟩ :: ⟨[(294, 1)], 0⟩ :: rows) node17 = true :=
  Bool.and_eq_true_iff.mpr ⟨node18_checked, node21_checked⟩

private def node22 : Refutation 313 :=
  (.combination [
    (0, 5542486247), (1, 60003696), (2, 5225500936), (5, 379382424), (6, 300025008), (7, 3813576),
    (11, 7627152), (12, 1271192), (16, 15133024), (17, 18946600), (18, 11319448), (19, 15133024),
    (21, 4728328), (22, 3692296), (23, 7505872), (24, 8777064), (25, 5982584), (26, 121280),
    (28, 3692296), (30, 8777064), (31, 8777064), (32, 12590640), (33, 16404216), (35, 8777064),
    (37, 12590640), (41, 7627152), (43, 3813576), (44, 11440728), (46, 7627152), (48, 11319448),
    (49, 15133024), (50, 4728328), (51, 5982584), (52, 1271192), (53, 6591120), (55, 8898344),
    (57, 2290288), (61, 12711920), (63, 8898344), (66, 8777064), (67, 12590640), (69, 8777064),
    (70, 8777064), (72, 3034024), (75, 6847600), (77, 11440728), (78, 7627152), (81, 15254304),
    (82, 11440728), (86, 450229380), (87, 185580968), (88, 10903732), (89, 65062524), (90, 72113356),
    (92, 10903732), (93, 71749684), (94, 10903732), (96, 75966256), (97, 40983240), (98, 42033848),
    (101, 77577076), (102, 65062524), (106, 7050832), (107, 77577076), (108, 77577076), (109, 3753886),
    (112, 25491958), (113, 35816680), (114, 68359470), (116, 120783930), (121, 65062524), (122, 72113356),
    (124, 71749684), (126, 10903732), (128, 229509588), (129, 97674706), (132, 82653416), (133, 142639600),
    (135, 153543332), (140, 3753886), (143, 14657618), (145, 68359470), (147, 120783930), (148, 79720142),
    (149, 61308638), (152, 145936546), (155, 8293230), (156, 5076340), (157, 144245670), (158, 133194718),
    (160, 80042914), (161, 59986184), (163, 70889916), (165, 12127172), (167, 11763500), (168, 41884400),
    (170, 52788132), (171, 23178124), (172, 25152616), (174, 29865284), (176, 10903732), (180, 128754388),
    (182, 153907004), (183, 82653416), (184, 10903732), (186, 146856172), (187, 135805220), (190, 82653416),
    (191, 59986184), (194, 70889916), (195, 5076340), (200, 165306832), (201, 41884400), (204, 52788132),
    (206, 30228956), (209, 44522902), (210, 34081856), (211, 23178124), (212, 151932512), (213, 177085128),
    (214, 23178124), (215, 44522902), (216, 2050934216), (217, 333983352), (218, 345424080), (219, 299661168),
    (220, 22881456), (221, 311101896), (222, 341610504), (223, 5521945149), (224, 805455099), (225, 878148180),
    (226, 36194350), (227, 5348840040), (228, 402263880), (229, 582274968), (230, 186131016), (231, 5331198390),
    (232, 413704608), (233, 689389806), (234, 110164760), (235, 345424080), (237, 5319153520), (238, 383196000),
    (239, 642315104), (240, 126818224), (241, 5235797792), (242, 406077456), (243, 599060704), (244, 155970960),
    (245, 4383940932), (246, 417518184), (247, 417518184), (248, 208759092), (249, 335711488), (250, 5299185300),
    (251, 386652272), (252, 626017052), (253, 147910908), (254, 5217691164), (255, 413704608), (256, 575882580),
    (257, 179149084), (258, 235594816), (260, 411866208), (261, 68644368), (262, 25167576), (263, 8082696),
    (264, 5541712), (271, 2085440), (275, 22881456), (283, 7627152), (284, 142024225), (285, 150801289),
    (290, 4048736), (292, 2794480), (295, 6847600), (305, 73347948), (308, 120007392), (310, 175755856),
    (311, 151932512), (312, 194339328), (313, 143559392), (317, 158805724), (319, 106771532), (321, 17435084),
    (331, 5016650), (332, 41884400), (333, 34257248), (335, 75966256), (336, 14657618), (337, 10903732),
    (339, 7686842), (341, 7627152), (343, 7627152), (344, 22881456), (345, 5084768), (346, 16404216),
    (347, 13861832), (349, 31658520), (350, 13861832), (352, 7627152), (353, 31658520), (354, 13861832),
    (356, 7627152), (357, 16404216), (360, 16404216), (362, 31658520), (363, 16404216), (364, 10421632),
    (365, 26930192), (367, 16404216), (368, 5084768), (370, 9556616), (372, 2285904), (373, 9556616),
    (375, 31658520), (376, 7879248), (377, 7627152), (378, 7627152), (379, 22881456), (380, 5084768),
    (381, 7627152), (384, 72212370), (387, 77577076), (388, 131834882), (389, 153543332), (392, 14657618),
    (396, 90623874), (397, 31148582), (398, 2610502), (409, 23178124), (411, 5076340), (413, 11050952),
    (417, 3295426620), (418, 2453472790), (419, 1611518960), (420, 805759480), (422, 2526165871), (423, 1684212041),
    (424, 1756905122), (425, 1023838723), (426, 492269424), (427, 216132864), (429, 210012936), (431, 276136560),
    (433, 60003696), (434, 30001848), (435, 993829872), (436, 590360682), (437, 186891492), (438, 420854630),
    (439, 690290024), (440, 286820834), (441, 386750176), (442, 193375088), (443, 642315104), (444, 321157552),
    (446, 388678656), (448, 385937328), (449, 64779776), (450, 129559552), (452, 599060704), (453, 299530352),
    (455, 287118784), (457, 348954208), (458, 49423856), (459, 98847712), (460, 4712176), (461, 417518184),
    (462, 208759092), (465, 208759092), (470, 638600840), (471, 319300420), (473, 305027660), (474, 399859476),
    (475, 80559056), (476, 161118112), (477, 70287656), (479, 579923928), (480, 289961964), (482, 209501716),
    (483, 345368404), (484, 55406440), (485, 110812880), (486, 55406440), (487, 185379640), (488, 124518072),
    (489, 455147024), (490, 262342846), (491, 210877168), (492, 403091974), (493, 357365998), (494, 360297208)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node22_checked : check (⟨[(235, -1)], -1⟩ :: ⟨[(238, 1)], 0⟩ :: ⟨[(250, -1)], -1⟩ :: ⟨[(284, 1)], 0⟩ :: ⟨[(294, 1)], 0⟩ :: rows) node22 = true :=
  by decide +kernel

private def node16 : Refutation 313 :=
  .split 235 0 node17 node22

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node16_checked : check (⟨[(238, 1)], 0⟩ :: ⟨[(250, -1)], -1⟩ :: ⟨[(284, 1)], 0⟩ :: ⟨[(294, 1)], 0⟩ :: rows) node16 = true :=
  Bool.and_eq_true_iff.mpr ⟨node17_checked, node22_checked⟩

private def node23 : Refutation 313 :=
  (.combination [
    (0, 426516808), (1, 938458692), (2, 4112098), (3, 8277486), (4, 48258690), (5, 34462880),
    (6, 2759162), (15, 2759162), (16, 5518324), (18, 2759162), (22, 2759162), (23, 31286628),
    (25, 2759162), (29, 25768304), (32, 2759162), (34, 31286628), (35, 2759162), (38, 25768304),
    (40, 28527466), (42, 31286628), (43, 31286628), (45, 28527466), (48, 2759162), (51, 2759162),
    (54, 2759162), (59, 52021), (62, 2759162), (63, 2281079), (65, 2759162), (66, 5518324),
    (68, 5518324), (69, 5570345), (73, 2759162), (74, 2281079), (76, 5570345), (77, 2811183),
    (79, 25716283), (80, 5040241), (81, 2281079), (84, 23487225), (85, 57185310), (86, 28106427),
    (87, 953085), (88, 5641292), (89, 3283950), (92, 1925492), (93, 2878577), (94, 1925492),
    (95, 7566784), (97, 6162527), (98, 2878577), (100, 4804069), (102, 953085), (103, 3715800),
    (105, 2521661), (107, 3689323), (108, 1358458), (111, 1972620), (112, 1547925), (114, 8010351),
    (115, 6104181), (117, 1715374), (118, 762289), (120, 7356666), (121, 4046239), (123, 5757154),
    (125, 953085), (127, 6594377), (128, 13605844), (131, 2878577), (133, 953085), (135, 6594377),
    (138, 5595493), (139, 8415724), (142, 9368809), (147, 15010101), (148, 4237035), (156, 7405123),
    (157, 8821097), (160, 810746), (162, 1763831), (163, 4830546), (164, 4589492), (165, 1906170),
    (166, 161661), (167, 4584062), (169, 5537147), (170, 3173518), (172, 1906170), (174, 1163203),
    (177, 2116288), (179, 10015236), (181, 3884578), (185, 8358208), (186, 9774182), (189, 1925492),
    (190, 1763831), (193, 2716916), (194, 3877461), (195, 161661), (199, 161661), (200, 5537147),
    (203, 6490232), (207, 5757154), (209, 2311543), (210, 1358458), (211, 14443067), (212, 8312409),
    (213, 4427831), (215, 261960520), (216, 39981204), (217, 42740366), (218, 42740366), (220, 34462880),
    (221, 42740366), (222, 655577768), (223, 56536176), (224, 62730968), (225, 28268088), (226, 846444078),
    (227, 150396060), (228, 82432482), (230, 816562293), (231, 142118574), (232, 102215613), (233, 417090),
    (234, 42740366), (236, 655234642), (237, 56830284), (238, 66113210), (239, 26699512), (240, 669124089),
    (241, 56588197), (242, 76017184), (243, 21510222), (244, 603856803), (245, 64813662), (246, 60674919),
    (247, 26185394), (248, 39981204), (249, 636345864), (250, 64813662), (251, 62638464), (252, 28268088),
    (253, 696164715), (254, 90686008), (255, 79553905), (256, 23078798), (257, 32181801), (259, 132439776),
    (260, 22073296), (265, 44528412), (267, 7421402), (271, 5518324), (274, 5518324), (278, 5518324),
    (279, 5518324), (285, 5518324), (288, 98036), (289, 98036), (292, 5518324), (294, 5518324),
    (302, 8520878), (303, 2126600), (306, 6194792), (307, 3176252), (310, 20200221), (311, 7567296),
    (312, 12952658), (316, 1309030), (322, 2809420), (326, 2382501), (328, 1114746), (330, 3235493),
    (331, 4999324), (332, 5118739), (334, 1906170), (335, 2311543), (338, 953085), (339, 953085),
    (342, 5518324), (343, 5518324), (344, 5518324), (345, 5518324), (346, 5518324), (348, 31286628),
    (349, 31286628), (350, 25716283), (352, 31286628), (353, 31286628), (354, 29005549), (355, 5518324),
    (356, 5518324), (359, 5518324), (361, 5518324), (362, 5518324), (369, 5518324), (373, 3289266),
    (374, 11088669), (375, 5570345), (377, 2229058), (378, 2281079), (379, 2281079), (383, 2521661),
    (385, 972407), (389, 7011467), (390, 5131774), (391, 8415724), (394, 11726151), (395, 15772390),
    (396, 14443067), (404, 1300112), (406, 2658570), (408, 2521661), (413, 1254313), (414, 2253197),
    (416, 56536176), (417, 28268088), (419, 18584376), (420, 12389584), (421, 28268088), (425, 585029268),
    (426, 505773038), (428, 356789334), (429, 274356852), (430, 434633208), (431, 355376978), (432, 284237148),
    (433, 133841088), (434, 565971756), (435, 464173233), (436, 362374710), (437, 260993277), (438, 424270272),
    (439, 322471749), (440, 282568788), (441, 141284394), (442, 63692804), (443, 31846402), (445, 17554998),
    (446, 4840812), (447, 33562032), (448, 1715630), (449, 3431260), (451, 97291456), (452, 55737152),
    (453, 14182848), (454, 32996740), (456, 62213481), (457, 20659177), (458, 27135506), (459, 13567753),
    (460, 85587312), (461, 51097787), (462, 16608262), (463, 8304131), (464, 46959044), (465, 12469519),
    (466, 8330776), (469, 73091148), (470, 40029802), (471, 6968456), (472, 6102288), (473, 36545574),
    (474, 3484228), (478, 179742832), (479, 123267725), (480, 66792618), (481, 33396309), (482, 112135622),
    (483, 55660515), (484, 44528412), (486, 54684837), (487, 8568375), (488, 18134267), (489, 34607470),
    (490, 23333462), (491, 31785910), (492, 30671164), (493, 35336496)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node23_checked : check (⟨[(238, -1)], -1⟩ :: ⟨[(250, -1)], -1⟩ :: ⟨[(284, 1)], 0⟩ :: ⟨[(294, 1)], 0⟩ :: rows) node23 = true :=
  by decide +kernel

private def node15 : Refutation 313 :=
  .split 238 0 node16 node23

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node15_checked : check (⟨[(250, -1)], -1⟩ :: ⟨[(284, 1)], 0⟩ :: ⟨[(294, 1)], 0⟩ :: rows) node15 = true :=
  Bool.and_eq_true_iff.mpr ⟨node16_checked, node23_checked⟩

private def node3 : Refutation 313 :=
  .split 250 0 node4 node15

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node3_checked : check (⟨[(284, 1)], 0⟩ :: ⟨[(294, 1)], 0⟩ :: rows) node3 = true :=
  Bool.and_eq_true_iff.mpr ⟨node4_checked, node15_checked⟩

private def node24 : Refutation 313 :=
  (.combination [
    (0, 18370774), (2, 3296384), (3, 1981634), (4, 46274), (10, 29942), (11, 8166),
    (13, 234096), (14, 280370), (15, 187822), (16, 234096), (17, 193714), (18, 195988),
    (19, 187822), (20, 234096), (21, 193714), (22, 195988), (24, 193266), (25, 239540),
    (27, 247706), (28, 155158), (29, 157880), (30, 204154), (31, 193714), (32, 193714),
    (33, 84382), (35, 35834), (38, 84382), (40, 35834), (41, 108516), (43, 84382),
    (45, 195988), (46, 242262), (47, 195988), (48, 195988), (49, 46274), (52, 46274),
    (59, 46274), (61, 70408), (63, 195988), (64, 242262), (66, 272204), (67, 272204),
    (68, 100350), (71, 76216), (74, 100350), (75, 76216), (78, 146624), (79, 100350),
    (83, 4066712), (84, 1750992), (86, 12611), (87, 12611), (88, 214225), (91, 214225),
    (92, 214225), (93, 226836), (95, 226836), (96, 428450), (98, 214225), (103, 12611),
    (104, 226836), (105, 226836), (110, 12611), (112, 226836), (113, 226836), (118, 12611),
    (119, 12611), (120, 214225), (121, 214225), (125, 25222), (126, 25222), (130, 12611),
    (132, 12611), (135, 201614), (137, 12611), (140, 12611), (143, 201614), (148, 25222),
    (149, 25222), (150, 214225), (154, 239447), (155, 239447), (156, 214225), (158, 226836),
    (160, 226836), (165, 226836), (167, 226836), (172, 214225), (175, 214225), (176, 25222),
    (178, 25222), (183, 25222), (184, 25222), (185, 214225), (188, 12611), (191, 12611),
    (195, 428450), (198, 12611), (201, 12611), (204, 428450), (209, 25222), (210, 25222),
    (211, 428450), (213, 16043648), (214, 2594096), (215, 2643092), (216, 2643092), (218, 2596818),
    (219, 2594096), (220, 42092535), (221, 3549530), (222, 4104545), (223, 1738381), (224, 42092535),
    (225, 3549530), (226, 4104545), (227, 1738381), (228, 40227798), (229, 3688352), (230, 4066712),
    (231, 1750992), (232, 2632204), (234, 43285740), (235, 3435206), (236, 4747220), (237, 1498934),
    (238, 43285740), (239, 3435206), (240, 4747220), (241, 1498934), (242, 40926442), (243, 3296384),
    (244, 4759831), (246, 2515882), (247, 39741879), (248, 3583642), (249, 4024333), (250, 1698275),
    (251, 40584105), (252, 3663854), (253, 4104545), (254, 1738381), (255, 1710886), (257, 228648),
    (258, 38108), (259, 108330), (260, 108330), (261, 36110), (268, 40106), (269, 38108),
    (270, 51718), (271, 51718), (272, 38108), (273, 40830), (274, 40830), (275, 152432),
    (276, 76216), (277, 76216), (279, 76216), (282, 2274), (284, 2274), (285, 22140),
    (291, 1536767), (292, 22140), (294, 22140), (302, 2275614), (304, 518631), (305, 518631),
    (307, 225202), (309, 874676), (310, 874676), (314, 286809), (316, 286809), (324, 200429),
    (325, 451039), (326, 451039), (327, 606379), (328, 414654), (329, 452762), (330, 590771),
    (338, 54440), (339, 54440), (343, 288536), (344, 348420), (346, 288536), (347, 348420),
    (349, 72682), (350, 72682), (351, 377998), (353, 76216), (354, 288536), (355, 92548),
    (357, 272204), (358, 92548), (359, 288536), (360, 272204), (364, 231374), (367, 342612),
    (369, 130292), (370, 56350), (372, 342612), (373, 130292), (374, 56350), (375, 70408),
    (376, 70408), (377, 222840), (378, 54076), (379, 201614), (380, 201614), (396, 214225),
    (397, 214225), (400, 226836), (402, 214225), (404, 226836), (407, 214225), (413, 1648911),
    (414, 3695066), (415, 1847533), (417, 1446741), (418, 818958), (419, 1883917), (420, 36384),
    (421, 72768), (423, 3695066), (424, 1847533), (426, 1446741), (427, 818958), (428, 1883917),
    (429, 36384), (430, 72768), (432, 4181036), (433, 2090518), (435, 336080), (436, 2243676),
    (437, 153158), (438, 306316), (439, 119948), (440, 4747220), (441, 2373610), (443, 1749352),
    (445, 2810948), (446, 437338), (447, 874676), (448, 437338), (449, 4747220), (450, 2373610),
    (452, 1749352), (454, 2810948), (455, 437338), (456, 874676), (457, 437338), (458, 19039324),
    (459, 14279493), (460, 9519662), (461, 4759831), (462, 17279707), (463, 12519876), (464, 15520090),
    (466, 15074390), (467, 4078498), (468, 2039249), (470, 519453), (471, 2193131), (472, 153882),
    (473, 307764), (474, 120672), (476, 4158710), (477, 2079355), (479, 519453), (480, 2233237),
    (481, 153882), (482, 307764), (483, 120672), (484, 1945158), (485, 829941), (486, 1877292),
    (487, 1877292), (488, 1898344), (489, 1523060), (490, 1913402), (491, 1521062)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node24_checked : check (⟨[(284, -1)], -1⟩ :: ⟨[(294, 1)], 0⟩ :: rows) node24 = true :=
  by decide +kernel

private def node2 : Refutation 313 :=
  .split 284 0 node3 node24

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node2_checked : check (⟨[(294, 1)], 0⟩ :: rows) node2 = true :=
  Bool.and_eq_true_iff.mpr ⟨node3_checked, node24_checked⟩

private def node25 : Refutation 313 :=
  (.combination [
    (0, 18370774), (1, 3296384), (2, 1981634), (3, 46274), (4, 8166), (7, 29942),
    (12, 234096), (13, 280370), (14, 195988), (15, 242262), (16, 195988), (17, 195988),
    (18, 157880), (19, 204154), (20, 193714), (21, 193714), (23, 195988), (24, 242262),
    (26, 272204), (27, 272204), (28, 187822), (29, 234096), (30, 195988), (31, 193714),
    (32, 46274), (37, 84382), (39, 35834), (40, 100350), (42, 76216), (44, 187822),
    (45, 234096), (46, 195988), (47, 193714), (48, 46274), (51, 84382), (53, 35834),
    (57, 100350), (59, 76216), (62, 193266), (63, 239540), (65, 155158), (66, 247706),
    (69, 46274), (71, 70408), (73, 108516), (74, 84382), (77, 146624), (78, 100350),
    (82, 4066712), (83, 1750992), (86, 214225), (87, 12611), (89, 12611), (90, 214225),
    (91, 214225), (92, 214225), (94, 428450), (95, 214225), (97, 214225), (102, 214225),
    (103, 239447), (104, 239447), (111, 25222), (112, 25222), (118, 214225), (119, 25222),
    (120, 25222), (122, 12611), (123, 12611), (124, 239447), (125, 239447), (128, 25222),
    (129, 226836), (131, 226836), (136, 12611), (139, 12611), (141, 189003), (144, 12611),
    (146, 12611), (148, 428450), (151, 12611), (152, 12611), (153, 239447), (154, 239447),
    (155, 25222), (157, 226836), (159, 226836), (164, 12611), (166, 12611), (168, 189003),
    (171, 12611), (174, 12611), (178, 428450), (182, 214225), (183, 214225), (187, 214225),
    (190, 214225), (193, 25222), (195, 25222), (202, 214225), (203, 25222), (205, 25222),
    (209, 428450), (210, 25222), (211, 25222), (212, 16043648), (213, 2594096), (214, 2632204),
    (215, 2594096), (217, 2515882), (218, 2643092), (219, 43285740), (220, 3435206), (221, 4747220),
    (222, 1498934), (223, 42092535), (224, 3549530), (225, 4104545), (226, 1738381), (227, 39741879),
    (228, 3583642), (229, 4024333), (230, 1698275), (231, 2643092), (233, 43285740), (234, 3435206),
    (235, 4747220), (236, 1498934), (237, 42092535), (238, 3549530), (239, 4104545), (240, 1738381),
    (241, 40584105), (242, 3663854), (243, 4104545), (244, 1738381), (245, 2596818), (246, 40926442),
    (247, 3296384), (248, 4759831), (250, 40227798), (251, 3688352), (252, 4066712), (253, 1750992),
    (254, 1710886), (255, 108330), (256, 108330), (257, 36110), (259, 228648), (260, 38108),
    (266, 40106), (269, 76216), (270, 76216), (271, 152432), (273, 76216), (274, 38108),
    (275, 51718), (276, 51718), (277, 38108), (278, 40830), (279, 40830), (283, 2274),
    (284, 22140), (288, 2274), (289, 22140), (292, 1536767), (293, 22140), (300, 2275614),
    (303, 874676), (304, 518631), (306, 286809), (308, 874676), (309, 518631), (311, 286809),
    (315, 225202), (323, 200429), (324, 452762), (325, 414654), (326, 590771), (327, 451039),
    (328, 451039), (329, 581157), (337, 76216), (341, 54440), (342, 272204), (343, 288536),
    (344, 92548), (345, 348420), (346, 288536), (348, 56350), (349, 130292), (350, 342612),
    (352, 54440), (353, 272204), (355, 92548), (356, 288536), (358, 348420), (359, 288536),
    (360, 56350), (361, 130292), (363, 342612), (366, 231374), (371, 377998), (372, 72682),
    (373, 72682), (374, 54076), (375, 222840), (376, 70408), (377, 70408), (378, 214225),
    (382, 189003), (383, 239447), (385, 214225), (395, 189003), (396, 239447), (399, 214225),
    (408, 214225), (412, 1648911), (413, 4747220), (414, 2373610), (416, 1749352), (418, 2810948),
    (419, 437338), (420, 874676), (421, 437338), (422, 3695066), (423, 1847533), (425, 1446741),
    (426, 818958), (427, 1883917), (428, 36384), (429, 72768), (431, 4078498), (432, 2039249),
    (434, 519453), (435, 2193131), (436, 153882), (437, 307764), (438, 120672), (439, 4747220),
    (440, 2373610), (442, 1749352), (444, 2810948), (445, 437338), (446, 874676), (447, 437338),
    (448, 3695066), (449, 1847533), (451, 1446741), (452, 818958), (453, 1883917), (454, 36384),
    (455, 72768), (457, 4158710), (458, 2079355), (460, 519453), (461, 2233237), (462, 153882),
    (463, 307764), (464, 120672), (466, 19039324), (467, 14279493), (468, 9519662), (469, 4759831),
    (470, 17279707), (471, 12519876), (472, 15520090), (474, 15074390), (475, 4181036), (476, 2090518),
    (478, 336080), (479, 2243676), (480, 153158), (481, 306316), (482, 119948), (483, 1945158),
    (484, 829941), (485, 1913402), (486, 1523060), (487, 1521062), (488, 1864681), (489, 1864681),
    (490, 1898344)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node25_checked : check (⟨[(294, -1)], -1⟩ :: rows) node25 = true :=
  by decide +kernel

private def certificate : Refutation 313 :=
  .split 294 0 node2 node25

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem checked : check (rows) certificate = true :=
  Bool.and_eq_true_iff.mpr ⟨node2_checked, node25_checked⟩

private theorem no_profile (x : Fin 313 → ℤ) (h : ∀ r ∈ rows, lhs x r ≤ r.rhs) : False :=
  false_of_checked x rows certificate checked h

open D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
open Q9DisconnectedRowCatalogue

def layout : Bool → Finset Q9MonochromaticProfiles.Mask
  | false => {0, 1, 2, 3, 4, 8, 12}
  | true => {15}

private def exposures : List (Bool × Q9MonochromaticProfiles.Mask) := [(false, 1), (false, 2), (false, 3), (false, 4), (false, 8), (false, 12), (true, 15)]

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
  .oppositeDegree false 3 false,
  .edgeTarget false 3 2,
  .edgeTarget false 3 3,
  .chosenDegree false 4 false,
  .oppositeDegree false 4 true,
  .edgeTarget false 4 0,
  .edgeTarget false 4 1,
  .chosenDegree false 5 true,
  .oppositeDegree false 5 true,
  .oppositeDegree false 5 false,
  .edgeTarget false 5 1,
  .edgeSource false 5 3,
  .chosenDegree false 6 true,
  .oppositeDegree false 6 true,
  .oppositeDegree false 6 false,
  .chosenDegree false 7 true,
  .chosenDegree false 7 false,
  .oppositeDegree false 7 false,
  .edgeTarget false 7 3,
  .chosenDegree false 8 false,
  .oppositeDegree false 8 true,
  .edgeTarget false 8 0,
  .edgeTarget false 8 1,
  .chosenDegree false 9 true,
  .oppositeDegree false 9 true,
  .oppositeDegree false 9 false,
  .chosenDegree false 10 true,
  .oppositeDegree false 10 true,
  .oppositeDegree false 10 false,
  .edgeSource false 10 0,
  .edgeTarget false 10 0,
  .edgeSource false 10 2,
  .chosenDegree false 11 true,
  .oppositeDegree false 11 true,
  .oppositeDegree false 11 false,
  .edgeTarget false 11 2,
  .chosenDegree false 12 true,
  .chosenDegree false 12 false,
  .oppositeDegree false 12 true,
  .oppositeDegree false 12 false,
  .edgeTarget false 12 0,
  .edgeTarget false 12 1,
  .chosenDegree false 13 true,
  .chosenDegree false 13 false,
  .oppositeDegree false 13 true,
  .oppositeDegree false 13 false,
  .edgeTarget false 13 1,
  .edgeSource false 13 2,
  .chosenDegree false 14 true,
  .oppositeDegree false 14 false,
  .edgeTarget false 14 0,
  .edgeSource false 14 3,
  .chosenDegree false 15 true,
  .oppositeDegree false 15 false,
  .edgeSource false 15 1,
  .edgeSource false 15 2,
  .edgeSource false 15 3,
  .chosenSum true true,
  .oppositeSum true true,
  .freeSum true false,
  .edgeSum true 0 true,
  .edgeSum true 1 true,
  .edgeSum true 2 true,
  .edgeSum true 2 false,
  .edgeSum true 3 true,
  .chosenDegree true 0 false,
  .oppositeDegree true 0 true,
  .edgeTarget true 0 0,
  .edgeSource true 0 1,
  .edgeTarget true 0 1,
  .edgeTarget true 0 2,
  .edgeSource true 0 3,
  .edgeTarget true 0 3,
  .chosenDegree true 1 true,
  .oppositeDegree true 1 true,
  .edgeTarget true 1 0,
  .edgeSource true 1 1,
  .edgeTarget true 1 1,
  .edgeSource true 1 2,
  .edgeSource true 1 3,
  .chosenDegree true 2 true,
  .chosenDegree true 2 false,
  .oppositeDegree true 2 true,
  .edgeSource true 2 0,
  .edgeTarget true 2 0,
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
  .edgeTarget true 4 3,
  .chosenDegree true 5 true,
  .chosenDegree true 5 false,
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
  .chosenDegree true 7 true,
  .oppositeDegree true 7 true,
  .oppositeDegree true 7 false,
  .edgeTarget true 7 0,
  .edgeTarget true 7 1,
  .edgeTarget true 7 2,
  .chosenDegree true 8 true,
  .chosenDegree true 8 false,
  .oppositeDegree true 8 true,
  .edgeSource true 8 0,
  .edgeSource true 8 1,
  .edgeTarget true 8 2,
  .edgeTarget true 8 3,
  .chosenDegree true 9 true,
  .chosenDegree true 9 false,
  .oppositeDegree true 9 false,
  .edgeTarget true 9 0,
  .edgeSource true 9 1,
  .edgeSource true 9 2,
  .edgeTarget true 9 3,
  .chosenDegree true 10 true,
  .chosenDegree true 10 false,
  .oppositeDegree true 10 false,
  .edgeSource true 10 0,
  .edgeTarget true 10 1,
  .edgeSource true 10 2,
  .edgeTarget true 10 3,
  .chosenDegree true 11 true,
  .chosenDegree true 11 false,
  .oppositeDegree true 11 true,
  .oppositeDegree true 11 false,
  .edgeSource true 11 0,
  .edgeTarget true 11 0,
  .edgeSource true 11 1,
  .edgeTarget true 11 1,
  .edgeTarget true 11 3,
  .chosenDegree true 12 false,
  .oppositeDegree true 12 true,
  .edgeSource true 12 0,
  .edgeSource true 12 1,
  .edgeTarget true 12 2,
  .edgeSource true 12 3,
  .edgeTarget true 12 3,
  .chosenDegree true 13 true,
  .chosenDegree true 13 false,
  .oppositeDegree true 13 true,
  .oppositeDegree true 13 false,
  .edgeTarget true 13 0,
  .edgeSource true 13 1,
  .edgeSource true 13 2,
  .edgeTarget true 13 2,
  .edgeSource true 13 3,
  .edgeTarget true 13 3,
  .chosenDegree true 14 true,
  .chosenDegree true 14 false,
  .oppositeDegree true 14 true,
  .oppositeDegree true 14 false,
  .edgeSource true 14 0,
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
  .totalCap 1,
  .totalCap 2,
  .exposedJoint false 2,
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
  .exposureLink false 3 3,
  .exposureLink false 3 2,
  .exposureCap false 3,
  .exposureLink false 12 0,
  .exposureLink false 12 1,
  .exposureCap false 12,
  .exposureLink true 15 1,
  .exposureLink true 15 0,
  .exposureLink true 15 3,
  .exposureCap true 15,
  .midpointJoint 3 15 11 3 2,
  .midpointJoint 3 15 7 2 3,
  .midpointJoint 12 15 13 0 1,
  .edgeOverlap false 1 0,
  .edgeOverlap false 1 1,
  .edgeOverlap false 2 0,
  .edgeOverlap false 2 1,
  .edgeOverlap false 3 0,
  .edgeOverlap false 3 1,
  .edgeOverlap false 4 2,
  .edgeOverlap false 4 3,
  .edgeOverlap false 8 2,
  .edgeOverlap false 8 3,
  .edgeOverlap false 12 2,
  .edgeOverlap false 12 3,
  .mixedFree false 5,
  .mixedFiveOpposite false 5,
  .mixedFree false 6,
  .mixedFiveOpposite false 6,
  .mixedFree false 7,
  .mixedFree false 9,
  .mixedFiveOpposite false 9,
  .mixedFree false 10,
  .mixedFiveOpposite false 10,
  .mixedFree false 11,
  .receiver false 11,
  .mixedFree false 13,
  .receiver false 13,
  .mixedFree false 14,
  .oppositeZero false 1,
  .oppositeZero false 2,
  .oppositeZero false 4,
  .oppositeZero false 8,
  .oppositeZero false 12,
  .crossOpposite true 15 0,
  .crossOpposite true 15 1,
  .crossOpposite true 15 2,
  .crossOpposite true 15 3,
  .receiver true 5,
  .receiver true 6,
  .mixedFree true 7,
  .receiver true 7,
  .mixedFiveOpposite true 7,
  .receiver true 9,
  .receiver true 10,
  .mixedFree true 11,
  .receiver true 11,
  .mixedFiveOpposite true 11,
  .receiver true 13,
  .mixedFiveOpposite true 13,
  .receiver true 14,
  .mixedFiveOpposite true 14,
  .exposedForeign true 15 0,
  .chosenLowerMixed false 11,
  .chosenLowerMixed true 5,
  .chosenLowerMixed true 6,
  .chosenLowerMixed true 10,
  .nonneg (.opposite false 15),
  .nonneg (.opposite true 0),
  .nonneg (.opposite true 1),
  .nonneg (.opposite true 2),
  .nonneg (.opposite true 3),
  .nonneg (.opposite true 4),
  .nonneg (.opposite true 8),
  .nonneg (.opposite true 12),
  .nonneg (.free true 0),
  .nonneg (.free true 1),
  .nonneg (.free true 2),
  .nonneg (.free true 3),
  .nonneg (.free true 4),
  .nonneg (.free true 8),
  .nonneg (.free true 12),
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
  .nonneg (.edge false 9 1),
  .nonneg (.edge false 9 2),
  .nonneg (.edge false 9 3),
  .nonneg (.edge false 10 0),
  .nonneg (.edge false 10 1),
  .nonneg (.edge false 10 3),
  .nonneg (.edge false 11 0),
  .nonneg (.edge false 11 1),
  .nonneg (.edge false 11 2),
  .nonneg (.edge false 11 3),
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
  .nonneg (.edge true 1 0),
  .nonneg (.edge true 2 1),
  .nonneg (.edge true 3 2),
  .nonneg (.edge true 3 3),
  .nonneg (.edge true 4 2),
  .nonneg (.edge true 5 0),
  .nonneg (.edge true 5 1),
  .nonneg (.edge true 5 2),
  .nonneg (.edge true 6 0),
  .nonneg (.edge true 6 1),
  .nonneg (.edge true 6 2),
  .nonneg (.edge true 6 3),
  .nonneg (.edge true 7 0),
  .nonneg (.edge true 7 1),
  .nonneg (.edge true 7 2),
  .nonneg (.edge true 7 3),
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
  .nonneg (.edge true 11 2),
  .nonneg (.edge true 11 3),
  .nonneg (.edge true 12 2),
  .nonneg (.edge true 13 0),
  .nonneg (.edge true 13 1),
  .nonneg (.edge true 14 0),
  .nonneg (.edge true 14 1),
  .directionLower true,
  .nonneg (.mix 5 1 1),
  .nonneg (.mix 5 1 2),
  .nonneg (.mix 5 1 3),
  .nonneg (.mix 5 1 4),
  .nonneg (.mix 5 1 5),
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
  .nonneg (.mix 7 1 1),
  .nonneg (.mix 7 1 2),
  .nonneg (.mix 7 1 3),
  .nonneg (.mix 7 1 4),
  .nonneg (.mix 7 2 1),
  .nonneg (.mix 7 2 2),
  .nonneg (.mix 7 3 1),
  .nonneg (.mix 7 4 1),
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
  .chosenZero false 15,
  .chosenZero true 0,
  .chosenZero true 1,
  .chosenZero true 2,
  .chosenZero true 3,
  .chosenZero true 4,
  .chosenZero true 8,
  .chosenZero true 12,
  .mixUpper 5 4 1,
  .mixUpper 10 4 1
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

end Q9DisconnectedEightReplay10
