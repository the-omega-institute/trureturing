/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9DisconnectedEightReplay15
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact integer refutation for a disconnected eight-pure representative. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9IntegerProfileReplay
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9DisconnectedRowCatalogue

-- Generated from disconnected-exact.jsonl line 15 by generate.py.
-- Pure false masks [0, 1, 2, 3, 4, 9] and pure true masks [14, 15].
-- Row comments name the source and its explicit colour, mask and axis arguments.
-- Lean checks the annotations against the exact sparse rows and layout.

/-! Verified row and integer certificates for a transverse orbit representative. -/

set_option autoImplicit false

namespace Q9DisconnectedEightReplay15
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
  -- 4 matrix[4] lower · Q9ProfileRows.edge_sum(false, 1) [equality, right ≤ left]
  ⟨[(97, -1), (101, -1), (105, -1), (109, -1), (113, -1), (117, -1), (121, -1), (125, -1), (129, -1), (133, -1), (137, -1), (141, -1), (145, -1), (149, -1), (153, -1), (157, -1), (224, 1)], 0⟩,
  -- 5 matrix[4] upper · Q9ProfileRows.edge_sum(false, 1) [equality, left ≤ right]
  ⟨[(97, 1), (101, 1), (105, 1), (109, 1), (113, 1), (117, 1), (121, 1), (125, 1), (129, 1), (133, 1), (137, 1), (141, 1), (145, 1), (149, 1), (153, 1), (157, 1), (224, -1)], 0⟩,
  -- 6 matrix[5] upper · Q9ProfileRows.edge_sum(false, 2) [equality, left ≤ right]
  ⟨[(98, 1), (102, 1), (106, 1), (110, 1), (114, 1), (118, 1), (122, 1), (126, 1), (130, 1), (134, 1), (138, 1), (142, 1), (146, 1), (150, 1), (154, 1), (158, 1), (224, -1)], 0⟩,
  -- 7 matrix[6] upper · Q9ProfileRows.edge_sum(false, 3) [equality, left ≤ right]
  ⟨[(99, 1), (103, 1), (107, 1), (111, 1), (115, 1), (119, 1), (123, 1), (127, 1), (131, 1), (135, 1), (139, 1), (143, 1), (147, 1), (151, 1), (155, 1), (159, 1), (224, -1)], 0⟩,
  -- 8 matrix[7] upper · Q9ProfileRows.chosen_degree(false, 0) [equality, left ≤ right]
  ⟨[(0, 3), (64, -1), (96, -1), (97, -1), (98, -1), (99, -1)], 0⟩,
  -- 9 matrix[8] lower · Q9ProfileRows.opposite_degree(false, 0) [equality, right ≤ left]
  ⟨[(32, -3), (64, 1), (100, 1), (105, 1), (114, 1), (131, 1)], 0⟩,
  -- 10 matrix[18] upper · Q9ProfileRows.edge_target(false, 0, 2)
  ⟨[(36, -1), (98, 1)], 0⟩,
  -- 11 matrix[22] upper · Q9ProfileRows.edge_target(false, 0, 3)
  ⟨[(40, -1), (99, 1)], 0⟩,
  -- 12 matrix[25] upper · Q9ProfileRows.chosen_degree(false, 1) [equality, left ≤ right]
  ⟨[(1, 3), (65, -1), (100, -1), (101, -1), (102, -1), (103, -1)], 0⟩,
  -- 13 matrix[26] lower · Q9ProfileRows.opposite_degree(false, 1) [equality, right ≤ left]
  ⟨[(33, -3), (65, 1), (96, 1), (109, 1), (118, 1), (135, 1)], 0⟩,
  -- 14 matrix[36] upper · Q9ProfileRows.edge_target(false, 1, 2)
  ⟨[(37, -1), (102, 1)], 0⟩,
  -- 15 matrix[40] upper · Q9ProfileRows.edge_target(false, 1, 3)
  ⟨[(41, -1), (103, 1)], 0⟩,
  -- 16 matrix[43] upper · Q9ProfileRows.chosen_degree(false, 2) [equality, left ≤ right]
  ⟨[(2, 3), (66, -1), (104, -1), (105, -1), (106, -1), (107, -1)], 0⟩,
  -- 17 matrix[44] lower · Q9ProfileRows.opposite_degree(false, 2) [equality, right ≤ left]
  ⟨[(34, -3), (66, 1), (97, 1), (108, 1), (122, 1), (139, 1)], 0⟩,
  -- 18 matrix[54] upper · Q9ProfileRows.edge_target(false, 2, 2)
  ⟨[(38, -1), (106, 1)], 0⟩,
  -- 19 matrix[58] upper · Q9ProfileRows.edge_target(false, 2, 3)
  ⟨[(42, -1), (107, 1)], 0⟩,
  -- 20 matrix[61] upper · Q9ProfileRows.chosen_degree(false, 3) [equality, left ≤ right]
  ⟨[(3, 3), (67, -1), (108, -1), (109, -1), (110, -1), (111, -1)], 0⟩,
  -- 21 matrix[62] lower · Q9ProfileRows.opposite_degree(false, 3) [equality, right ≤ left]
  ⟨[(35, -3), (67, 1), (101, 1), (104, 1), (126, 1), (143, 1)], 0⟩,
  -- 22 matrix[72] upper · Q9ProfileRows.edge_target(false, 3, 2)
  ⟨[(39, -1), (110, 1)], 0⟩,
  -- 23 matrix[76] upper · Q9ProfileRows.edge_target(false, 3, 3)
  ⟨[(43, -1), (111, 1)], 0⟩,
  -- 24 matrix[79] lower · Q9ProfileRows.chosen_degree(false, 4) [equality, right ≤ left]
  ⟨[(4, -3), (68, 1), (112, 1), (113, 1), (114, 1), (115, 1)], 0⟩,
  -- 25 matrix[79] upper · Q9ProfileRows.chosen_degree(false, 4) [equality, left ≤ right]
  ⟨[(4, 3), (68, -1), (112, -1), (113, -1), (114, -1), (115, -1)], 0⟩,
  -- 26 matrix[80] lower · Q9ProfileRows.opposite_degree(false, 4) [equality, right ≤ left]
  ⟨[(36, -3), (68, 1), (98, 1), (116, 1), (121, 1), (147, 1)], 0⟩,
  -- 27 matrix[82] upper · Q9ProfileRows.edge_target(false, 4, 0)
  ⟨[(37, -1), (112, 1)], 0⟩,
  -- 28 matrix[86] upper · Q9ProfileRows.edge_target(false, 4, 1)
  ⟨[(38, -1), (113, 1)], 0⟩,
  -- 29 matrix[94] upper · Q9ProfileRows.edge_target(false, 4, 3)
  ⟨[(44, -1), (115, 1)], 0⟩,
  -- 30 matrix[97] lower · Q9ProfileRows.chosen_degree(false, 5) [equality, right ≤ left]
  ⟨[(5, -3), (69, 1), (116, 1), (117, 1), (118, 1), (119, 1)], 0⟩,
  -- 31 matrix[97] upper · Q9ProfileRows.chosen_degree(false, 5) [equality, left ≤ right]
  ⟨[(5, 3), (69, -1), (116, -1), (117, -1), (118, -1), (119, -1)], 0⟩,
  -- 32 matrix[98] lower · Q9ProfileRows.opposite_degree(false, 5) [equality, right ≤ left]
  ⟨[(37, -3), (69, 1), (102, 1), (112, 1), (125, 1), (151, 1)], 0⟩,
  -- 33 matrix[104] upper · Q9ProfileRows.edge_target(false, 5, 1)
  ⟨[(39, -1), (117, 1)], 0⟩,
  -- 34 matrix[115] lower · Q9ProfileRows.chosen_degree(false, 6) [equality, right ≤ left]
  ⟨[(6, -3), (70, 1), (120, 1), (121, 1), (122, 1), (123, 1)], 0⟩,
  -- 35 matrix[115] upper · Q9ProfileRows.chosen_degree(false, 6) [equality, left ≤ right]
  ⟨[(6, 3), (70, -1), (120, -1), (121, -1), (122, -1), (123, -1)], 0⟩,
  -- 36 matrix[116] lower · Q9ProfileRows.opposite_degree(false, 6) [equality, right ≤ left]
  ⟨[(38, -3), (70, 1), (106, 1), (113, 1), (124, 1), (155, 1)], 0⟩,
  -- 37 matrix[116] upper · Q9ProfileRows.opposite_degree(false, 6) [equality, left ≤ right]
  ⟨[(38, 3), (70, -1), (106, -1), (113, -1), (124, -1), (155, -1)], 0⟩,
  -- 38 matrix[133] lower · Q9ProfileRows.chosen_degree(false, 7) [equality, right ≤ left]
  ⟨[(7, -3), (71, 1), (124, 1), (125, 1), (126, 1), (127, 1)], 0⟩,
  -- 39 matrix[133] upper · Q9ProfileRows.chosen_degree(false, 7) [equality, left ≤ right]
  ⟨[(7, 3), (71, -1), (124, -1), (125, -1), (126, -1), (127, -1)], 0⟩,
  -- 40 matrix[134] lower · Q9ProfileRows.opposite_degree(false, 7) [equality, right ≤ left]
  ⟨[(39, -3), (71, 1), (110, 1), (117, 1), (120, 1), (159, 1)], 0⟩,
  -- 41 matrix[134] upper · Q9ProfileRows.opposite_degree(false, 7) [equality, left ≤ right]
  ⟨[(39, 3), (71, -1), (110, -1), (117, -1), (120, -1), (159, -1)], 0⟩,
  -- 42 matrix[151] lower · Q9ProfileRows.chosen_degree(false, 8) [equality, right ≤ left]
  ⟨[(8, -3), (72, 1), (128, 1), (129, 1), (130, 1), (131, 1)], 0⟩,
  -- 43 matrix[151] upper · Q9ProfileRows.chosen_degree(false, 8) [equality, left ≤ right]
  ⟨[(8, 3), (72, -1), (128, -1), (129, -1), (130, -1), (131, -1)], 0⟩,
  -- 44 matrix[152] lower · Q9ProfileRows.opposite_degree(false, 8) [equality, right ≤ left]
  ⟨[(40, -3), (72, 1), (99, 1), (132, 1), (137, 1), (146, 1)], 0⟩,
  -- 45 matrix[158] upper · Q9ProfileRows.edge_target(false, 8, 1)
  ⟨[(42, -1), (129, 1)], 0⟩,
  -- 46 matrix[169] lower · Q9ProfileRows.chosen_degree(false, 9) [equality, right ≤ left]
  ⟨[(9, -3), (73, 1), (132, 1), (133, 1), (134, 1), (135, 1)], 0⟩,
  -- 47 matrix[169] upper · Q9ProfileRows.chosen_degree(false, 9) [equality, left ≤ right]
  ⟨[(9, 3), (73, -1), (132, -1), (133, -1), (134, -1), (135, -1)], 0⟩,
  -- 48 matrix[170] lower · Q9ProfileRows.opposite_degree(false, 9) [equality, right ≤ left]
  ⟨[(41, -3), (73, 1), (103, 1), (128, 1), (141, 1), (150, 1)], 0⟩,
  -- 49 matrix[172] upper · Q9ProfileRows.edge_target(false, 9, 0)
  ⟨[(40, -1), (132, 1)], 0⟩,
  -- 50 matrix[176] upper · Q9ProfileRows.edge_target(false, 9, 1)
  ⟨[(43, -1), (133, 1)], 0⟩,
  -- 51 matrix[180] upper · Q9ProfileRows.edge_target(false, 9, 2)
  ⟨[(45, -1), (134, 1)], 0⟩,
  -- 52 matrix[187] lower · Q9ProfileRows.chosen_degree(false, 10) [equality, right ≤ left]
  ⟨[(10, -3), (74, 1), (136, 1), (137, 1), (138, 1), (139, 1)], 0⟩,
  -- 53 matrix[187] upper · Q9ProfileRows.chosen_degree(false, 10) [equality, left ≤ right]
  ⟨[(10, 3), (74, -1), (136, -1), (137, -1), (138, -1), (139, -1)], 0⟩,
  -- 54 matrix[188] lower · Q9ProfileRows.opposite_degree(false, 10) [equality, right ≤ left]
  ⟨[(42, -3), (74, 1), (107, 1), (129, 1), (140, 1), (154, 1)], 0⟩,
  -- 55 matrix[188] upper · Q9ProfileRows.opposite_degree(false, 10) [equality, left ≤ right]
  ⟨[(42, 3), (74, -1), (107, -1), (129, -1), (140, -1), (154, -1)], 0⟩,
  -- 56 matrix[198] upper · Q9ProfileRows.edge_target(false, 10, 2)
  ⟨[(46, -1), (138, 1)], 0⟩,
  -- 57 matrix[205] lower · Q9ProfileRows.chosen_degree(false, 11) [equality, right ≤ left]
  ⟨[(11, -3), (75, 1), (140, 1), (141, 1), (142, 1), (143, 1)], 0⟩,
  -- 58 matrix[205] upper · Q9ProfileRows.chosen_degree(false, 11) [equality, left ≤ right]
  ⟨[(11, 3), (75, -1), (140, -1), (141, -1), (142, -1), (143, -1)], 0⟩,
  -- 59 matrix[206] lower · Q9ProfileRows.opposite_degree(false, 11) [equality, right ≤ left]
  ⟨[(43, -3), (75, 1), (111, 1), (133, 1), (136, 1), (158, 1)], 0⟩,
  -- 60 matrix[206] upper · Q9ProfileRows.opposite_degree(false, 11) [equality, left ≤ right]
  ⟨[(43, 3), (75, -1), (111, -1), (133, -1), (136, -1), (158, -1)], 0⟩,
  -- 61 matrix[207] upper · Q9ProfileRows.edge_source(false, 11, 0)
  ⟨[(11, -1), (140, 1)], 0⟩,
  -- 62 matrix[216] upper · Q9ProfileRows.edge_target(false, 11, 2)
  ⟨[(47, -1), (142, 1)], 0⟩,
  -- 63 matrix[223] lower · Q9ProfileRows.chosen_degree(false, 12) [equality, right ≤ left]
  ⟨[(12, -3), (76, 1), (144, 1), (145, 1), (146, 1), (147, 1)], 0⟩,
  -- 64 matrix[224] upper · Q9ProfileRows.opposite_degree(false, 12) [equality, left ≤ right]
  ⟨[(44, 3), (76, -1), (115, -1), (130, -1), (148, -1), (153, -1)], 0⟩,
  -- 65 matrix[230] upper · Q9ProfileRows.edge_target(false, 12, 1)
  ⟨[(46, -1), (145, 1)], 0⟩,
  -- 66 matrix[241] lower · Q9ProfileRows.chosen_degree(false, 13) [equality, right ≤ left]
  ⟨[(13, -3), (77, 1), (148, 1), (149, 1), (150, 1), (151, 1)], 0⟩,
  -- 67 matrix[242] upper · Q9ProfileRows.opposite_degree(false, 13) [equality, left ≤ right]
  ⟨[(45, 3), (77, -1), (119, -1), (134, -1), (144, -1), (157, -1)], 0⟩,
  -- 68 matrix[248] upper · Q9ProfileRows.edge_target(false, 13, 1)
  ⟨[(47, -1), (149, 1)], 0⟩,
  -- 69 matrix[259] lower · Q9ProfileRows.chosen_degree(false, 14) [equality, right ≤ left]
  ⟨[(14, -3), (78, 1), (152, 1), (153, 1), (154, 1), (155, 1)], 0⟩,
  -- 70 matrix[260] upper · Q9ProfileRows.opposite_degree(false, 14) [equality, left ≤ right]
  ⟨[(46, 3), (78, -1), (123, -1), (138, -1), (145, -1), (156, -1)], 0⟩,
  -- 71 matrix[261] upper · Q9ProfileRows.edge_source(false, 14, 0)
  ⟨[(14, -1), (152, 1)], 0⟩,
  -- 72 matrix[265] upper · Q9ProfileRows.edge_source(false, 14, 1)
  ⟨[(14, -1), (153, 1)], 0⟩,
  -- 73 matrix[277] lower · Q9ProfileRows.chosen_degree(false, 15) [equality, right ≤ left]
  ⟨[(15, -3), (79, 1), (156, 1), (157, 1), (158, 1), (159, 1)], 0⟩,
  -- 74 matrix[278] upper · Q9ProfileRows.opposite_degree(false, 15) [equality, left ≤ right]
  ⟨[(47, 3), (79, -1), (127, -1), (142, -1), (149, -1), (152, -1)], 0⟩,
  -- 75 matrix[279] upper · Q9ProfileRows.edge_source(false, 15, 0)
  ⟨[(15, -1), (156, 1)], 0⟩,
  -- 76 matrix[283] upper · Q9ProfileRows.edge_source(false, 15, 1)
  ⟨[(15, -1), (157, 1)], 0⟩,
  -- 77 matrix[295] lower · Q9ProfileRows.chosen_sum(true) [equality, right ≤ left]
  ⟨[(16, -1), (17, -1), (18, -1), (19, -1), (20, -1), (21, -1), (22, -1), (23, -1), (24, -1), (25, -1), (26, -1), (27, -1), (28, -1), (29, -1), (30, -1), (31, -1), (225, 3)], 0⟩,
  -- 78 matrix[296] lower · Q9ProfileRows.opposite_sum(true) [equality, right ≤ left]
  ⟨[(48, -1), (49, -1), (50, -1), (51, -1), (52, -1), (53, -1), (54, -1), (55, -1), (56, -1), (57, -1), (58, -1), (59, -1), (60, -1), (61, -1), (62, -1), (63, -1), (225, 3)], 0⟩,
  -- 79 matrix[298] upper · Q9ProfileRows.edge_sum(true, 0) [equality, left ≤ right]
  ⟨[(160, 1), (164, 1), (168, 1), (172, 1), (176, 1), (180, 1), (184, 1), (188, 1), (192, 1), (196, 1), (200, 1), (204, 1), (208, 1), (212, 1), (216, 1), (220, 1), (225, -1)], 0⟩,
  -- 80 matrix[299] lower · Q9ProfileRows.edge_sum(true, 1) [equality, right ≤ left]
  ⟨[(161, -1), (165, -1), (169, -1), (173, -1), (177, -1), (181, -1), (185, -1), (189, -1), (193, -1), (197, -1), (201, -1), (205, -1), (209, -1), (213, -1), (217, -1), (221, -1), (225, 1)], 0⟩,
  -- 81 matrix[300] lower · Q9ProfileRows.edge_sum(true, 2) [equality, right ≤ left]
  ⟨[(162, -1), (166, -1), (170, -1), (174, -1), (178, -1), (182, -1), (186, -1), (190, -1), (194, -1), (198, -1), (202, -1), (206, -1), (210, -1), (214, -1), (218, -1), (222, -1), (225, 1)], 0⟩,
  -- 82 matrix[301] lower · Q9ProfileRows.edge_sum(true, 3) [equality, right ≤ left]
  ⟨[(163, -1), (167, -1), (171, -1), (175, -1), (179, -1), (183, -1), (187, -1), (191, -1), (195, -1), (199, -1), (203, -1), (207, -1), (211, -1), (215, -1), (219, -1), (223, -1), (225, 1)], 0⟩,
  -- 83 matrix[302] upper · Q9ProfileRows.chosen_degree(true, 0) [equality, left ≤ right]
  ⟨[(16, 3), (80, -1), (160, -1), (161, -1), (162, -1), (163, -1)], 0⟩,
  -- 84 matrix[303] lower · Q9ProfileRows.opposite_degree(true, 0) [equality, right ≤ left]
  ⟨[(48, -3), (80, 1), (164, 1), (169, 1), (178, 1), (195, 1)], 0⟩,
  -- 85 matrix[309] upper · Q9ProfileRows.edge_target(true, 0, 1)
  ⟨[(50, -1), (161, 1)], 0⟩,
  -- 86 matrix[312] upper · Q9ProfileRows.edge_source(true, 0, 2)
  ⟨[(16, -1), (162, 1)], 0⟩,
  -- 87 matrix[313] upper · Q9ProfileRows.edge_target(true, 0, 2)
  ⟨[(52, -1), (162, 1)], 0⟩,
  -- 88 matrix[316] upper · Q9ProfileRows.edge_source(true, 0, 3)
  ⟨[(16, -1), (163, 1)], 0⟩,
  -- 89 matrix[320] upper · Q9ProfileRows.chosen_degree(true, 1) [equality, left ≤ right]
  ⟨[(17, 3), (81, -1), (164, -1), (165, -1), (166, -1), (167, -1)], 0⟩,
  -- 90 matrix[321] lower · Q9ProfileRows.opposite_degree(true, 1) [equality, right ≤ left]
  ⟨[(49, -3), (81, 1), (160, 1), (173, 1), (182, 1), (199, 1)], 0⟩,
  -- 91 matrix[327] upper · Q9ProfileRows.edge_target(true, 1, 1)
  ⟨[(51, -1), (165, 1)], 0⟩,
  -- 92 matrix[330] upper · Q9ProfileRows.edge_source(true, 1, 2)
  ⟨[(17, -1), (166, 1)], 0⟩,
  -- 93 matrix[334] upper · Q9ProfileRows.edge_source(true, 1, 3)
  ⟨[(17, -1), (167, 1)], 0⟩,
  -- 94 matrix[335] upper · Q9ProfileRows.edge_target(true, 1, 3)
  ⟨[(57, -1), (167, 1)], 0⟩,
  -- 95 matrix[338] upper · Q9ProfileRows.chosen_degree(true, 2) [equality, left ≤ right]
  ⟨[(18, 3), (82, -1), (168, -1), (169, -1), (170, -1), (171, -1)], 0⟩,
  -- 96 matrix[339] lower · Q9ProfileRows.opposite_degree(true, 2) [equality, right ≤ left]
  ⟨[(50, -3), (82, 1), (161, 1), (172, 1), (186, 1), (203, 1)], 0⟩,
  -- 97 matrix[344] upper · Q9ProfileRows.edge_source(true, 2, 1)
  ⟨[(18, -1), (169, 1)], 0⟩,
  -- 98 matrix[345] upper · Q9ProfileRows.edge_target(true, 2, 1)
  ⟨[(48, -1), (169, 1)], 0⟩,
  -- 99 matrix[348] upper · Q9ProfileRows.edge_source(true, 2, 2)
  ⟨[(18, -1), (170, 1)], 0⟩,
  -- 100 matrix[352] upper · Q9ProfileRows.edge_source(true, 2, 3)
  ⟨[(18, -1), (171, 1)], 0⟩,
  -- 101 matrix[356] upper · Q9ProfileRows.chosen_degree(true, 3) [equality, left ≤ right]
  ⟨[(19, 3), (83, -1), (172, -1), (173, -1), (174, -1), (175, -1)], 0⟩,
  -- 102 matrix[357] lower · Q9ProfileRows.opposite_degree(true, 3) [equality, right ≤ left]
  ⟨[(51, -3), (83, 1), (165, 1), (168, 1), (190, 1), (207, 1)], 0⟩,
  -- 103 matrix[363] upper · Q9ProfileRows.edge_target(true, 3, 1)
  ⟨[(49, -1), (173, 1)], 0⟩,
  -- 104 matrix[366] upper · Q9ProfileRows.edge_source(true, 3, 2)
  ⟨[(19, -1), (174, 1)], 0⟩,
  -- 105 matrix[370] upper · Q9ProfileRows.edge_source(true, 3, 3)
  ⟨[(19, -1), (175, 1)], 0⟩,
  -- 106 matrix[374] lower · Q9ProfileRows.chosen_degree(true, 4) [equality, right ≤ left]
  ⟨[(20, -3), (84, 1), (176, 1), (177, 1), (178, 1), (179, 1)], 0⟩,
  -- 107 matrix[374] upper · Q9ProfileRows.chosen_degree(true, 4) [equality, left ≤ right]
  ⟨[(20, 3), (84, -1), (176, -1), (177, -1), (178, -1), (179, -1)], 0⟩,
  -- 108 matrix[375] lower · Q9ProfileRows.opposite_degree(true, 4) [equality, right ≤ left]
  ⟨[(52, -3), (84, 1), (162, 1), (180, 1), (185, 1), (211, 1)], 0⟩,
  -- 109 matrix[375] upper · Q9ProfileRows.opposite_degree(true, 4) [equality, left ≤ right]
  ⟨[(52, 3), (84, -1), (162, -1), (180, -1), (185, -1), (211, -1)], 0⟩,
  -- 110 matrix[376] upper · Q9ProfileRows.edge_source(true, 4, 0)
  ⟨[(20, -1), (176, 1)], 0⟩,
  -- 111 matrix[380] upper · Q9ProfileRows.edge_source(true, 4, 1)
  ⟨[(20, -1), (177, 1)], 0⟩,
  -- 112 matrix[385] upper · Q9ProfileRows.edge_target(true, 4, 2)
  ⟨[(48, -1), (178, 1)], 0⟩,
  -- 113 matrix[388] upper · Q9ProfileRows.edge_source(true, 4, 3)
  ⟨[(20, -1), (179, 1)], 0⟩,
  -- 114 matrix[392] lower · Q9ProfileRows.chosen_degree(true, 5) [equality, right ≤ left]
  ⟨[(21, -3), (85, 1), (180, 1), (181, 1), (182, 1), (183, 1)], 0⟩,
  -- 115 matrix[392] upper · Q9ProfileRows.chosen_degree(true, 5) [equality, left ≤ right]
  ⟨[(21, 3), (85, -1), (180, -1), (181, -1), (182, -1), (183, -1)], 0⟩,
  -- 116 matrix[393] lower · Q9ProfileRows.opposite_degree(true, 5) [equality, right ≤ left]
  ⟨[(53, -3), (85, 1), (166, 1), (176, 1), (189, 1), (215, 1)], 0⟩,
  -- 117 matrix[393] upper · Q9ProfileRows.opposite_degree(true, 5) [equality, left ≤ right]
  ⟨[(53, 3), (85, -1), (166, -1), (176, -1), (189, -1), (215, -1)], 0⟩,
  -- 118 matrix[395] upper · Q9ProfileRows.edge_target(true, 5, 0)
  ⟨[(52, -1), (180, 1)], 0⟩,
  -- 119 matrix[398] upper · Q9ProfileRows.edge_source(true, 5, 1)
  ⟨[(21, -1), (181, 1)], 0⟩,
  -- 120 matrix[403] upper · Q9ProfileRows.edge_target(true, 5, 2)
  ⟨[(49, -1), (182, 1)], 0⟩,
  -- 121 matrix[406] upper · Q9ProfileRows.edge_source(true, 5, 3)
  ⟨[(21, -1), (183, 1)], 0⟩,
  -- 122 matrix[407] upper · Q9ProfileRows.edge_target(true, 5, 3)
  ⟨[(61, -1), (183, 1)], 0⟩,
  -- 123 matrix[410] lower · Q9ProfileRows.chosen_degree(true, 6) [equality, right ≤ left]
  ⟨[(22, -3), (86, 1), (184, 1), (185, 1), (186, 1), (187, 1)], 0⟩,
  -- 124 matrix[411] upper · Q9ProfileRows.opposite_degree(true, 6) [equality, left ≤ right]
  ⟨[(54, 3), (86, -1), (170, -1), (177, -1), (188, -1), (219, -1)], 0⟩,
  -- 125 matrix[417] upper · Q9ProfileRows.edge_target(true, 6, 1)
  ⟨[(52, -1), (185, 1)], 0⟩,
  -- 126 matrix[421] upper · Q9ProfileRows.edge_target(true, 6, 2)
  ⟨[(50, -1), (186, 1)], 0⟩,
  -- 127 matrix[428] lower · Q9ProfileRows.chosen_degree(true, 7) [equality, right ≤ left]
  ⟨[(23, -3), (87, 1), (188, 1), (189, 1), (190, 1), (191, 1)], 0⟩,
  -- 128 matrix[429] upper · Q9ProfileRows.opposite_degree(true, 7) [equality, left ≤ right]
  ⟨[(55, 3), (87, -1), (174, -1), (181, -1), (184, -1), (223, -1)], 0⟩,
  -- 129 matrix[434] upper · Q9ProfileRows.edge_source(true, 7, 1)
  ⟨[(23, -1), (189, 1)], 0⟩,
  -- 130 matrix[435] upper · Q9ProfileRows.edge_target(true, 7, 1)
  ⟨[(53, -1), (189, 1)], 0⟩,
  -- 131 matrix[439] upper · Q9ProfileRows.edge_target(true, 7, 2)
  ⟨[(51, -1), (190, 1)], 0⟩,
  -- 132 matrix[446] lower · Q9ProfileRows.chosen_degree(true, 8) [equality, right ≤ left]
  ⟨[(24, -3), (88, 1), (192, 1), (193, 1), (194, 1), (195, 1)], 0⟩,
  -- 133 matrix[446] upper · Q9ProfileRows.chosen_degree(true, 8) [equality, left ≤ right]
  ⟨[(24, 3), (88, -1), (192, -1), (193, -1), (194, -1), (195, -1)], 0⟩,
  -- 134 matrix[447] lower · Q9ProfileRows.opposite_degree(true, 8) [equality, right ≤ left]
  ⟨[(56, -3), (88, 1), (163, 1), (196, 1), (201, 1), (210, 1)], 0⟩,
  -- 135 matrix[447] upper · Q9ProfileRows.opposite_degree(true, 8) [equality, left ≤ right]
  ⟨[(56, 3), (88, -1), (163, -1), (196, -1), (201, -1), (210, -1)], 0⟩,
  -- 136 matrix[449] upper · Q9ProfileRows.edge_target(true, 8, 0)
  ⟨[(57, -1), (192, 1)], 0⟩,
  -- 137 matrix[452] upper · Q9ProfileRows.edge_source(true, 8, 1)
  ⟨[(24, -1), (193, 1)], 0⟩,
  -- 138 matrix[456] upper · Q9ProfileRows.edge_source(true, 8, 2)
  ⟨[(24, -1), (194, 1)], 0⟩,
  -- 139 matrix[457] upper · Q9ProfileRows.edge_target(true, 8, 2)
  ⟨[(60, -1), (194, 1)], 0⟩,
  -- 140 matrix[461] upper · Q9ProfileRows.edge_target(true, 8, 3)
  ⟨[(48, -1), (195, 1)], 0⟩,
  -- 141 matrix[464] lower · Q9ProfileRows.chosen_degree(true, 9) [equality, right ≤ left]
  ⟨[(25, -3), (89, 1), (196, 1), (197, 1), (198, 1), (199, 1)], 0⟩,
  -- 142 matrix[465] lower · Q9ProfileRows.opposite_degree(true, 9) [equality, right ≤ left]
  ⟨[(57, -3), (89, 1), (167, 1), (192, 1), (205, 1), (214, 1)], 0⟩,
  -- 143 matrix[465] upper · Q9ProfileRows.opposite_degree(true, 9) [equality, left ≤ right]
  ⟨[(57, 3), (89, -1), (167, -1), (192, -1), (205, -1), (214, -1)], 0⟩,
  -- 144 matrix[466] upper · Q9ProfileRows.edge_source(true, 9, 0)
  ⟨[(25, -1), (196, 1)], 0⟩,
  -- 145 matrix[470] upper · Q9ProfileRows.edge_source(true, 9, 1)
  ⟨[(25, -1), (197, 1)], 0⟩,
  -- 146 matrix[474] upper · Q9ProfileRows.edge_source(true, 9, 2)
  ⟨[(25, -1), (198, 1)], 0⟩,
  -- 147 matrix[479] upper · Q9ProfileRows.edge_target(true, 9, 3)
  ⟨[(49, -1), (199, 1)], 0⟩,
  -- 148 matrix[482] lower · Q9ProfileRows.chosen_degree(true, 10) [equality, right ≤ left]
  ⟨[(26, -3), (90, 1), (200, 1), (201, 1), (202, 1), (203, 1)], 0⟩,
  -- 149 matrix[482] upper · Q9ProfileRows.chosen_degree(true, 10) [equality, left ≤ right]
  ⟨[(26, 3), (90, -1), (200, -1), (201, -1), (202, -1), (203, -1)], 0⟩,
  -- 150 matrix[483] lower · Q9ProfileRows.opposite_degree(true, 10) [equality, right ≤ left]
  ⟨[(58, -3), (90, 1), (171, 1), (193, 1), (204, 1), (218, 1)], 0⟩,
  -- 151 matrix[483] upper · Q9ProfileRows.opposite_degree(true, 10) [equality, left ≤ right]
  ⟨[(58, 3), (90, -1), (171, -1), (193, -1), (204, -1), (218, -1)], 0⟩,
  -- 152 matrix[488] upper · Q9ProfileRows.edge_source(true, 10, 1)
  ⟨[(26, -1), (201, 1)], 0⟩,
  -- 153 matrix[489] upper · Q9ProfileRows.edge_target(true, 10, 1)
  ⟨[(56, -1), (201, 1)], 0⟩,
  -- 154 matrix[492] upper · Q9ProfileRows.edge_source(true, 10, 2)
  ⟨[(26, -1), (202, 1)], 0⟩,
  -- 155 matrix[497] upper · Q9ProfileRows.edge_target(true, 10, 3)
  ⟨[(50, -1), (203, 1)], 0⟩,
  -- 156 matrix[500] lower · Q9ProfileRows.chosen_degree(true, 11) [equality, right ≤ left]
  ⟨[(27, -3), (91, 1), (204, 1), (205, 1), (206, 1), (207, 1)], 0⟩,
  -- 157 matrix[500] upper · Q9ProfileRows.chosen_degree(true, 11) [equality, left ≤ right]
  ⟨[(27, 3), (91, -1), (204, -1), (205, -1), (206, -1), (207, -1)], 0⟩,
  -- 158 matrix[501] lower · Q9ProfileRows.opposite_degree(true, 11) [equality, right ≤ left]
  ⟨[(59, -3), (91, 1), (175, 1), (197, 1), (200, 1), (222, 1)], 0⟩,
  -- 159 matrix[501] upper · Q9ProfileRows.opposite_degree(true, 11) [equality, left ≤ right]
  ⟨[(59, 3), (91, -1), (175, -1), (197, -1), (200, -1), (222, -1)], 0⟩,
  -- 160 matrix[507] upper · Q9ProfileRows.edge_target(true, 11, 1)
  ⟨[(57, -1), (205, 1)], 0⟩,
  -- 161 matrix[510] upper · Q9ProfileRows.edge_source(true, 11, 2)
  ⟨[(27, -1), (206, 1)], 0⟩,
  -- 162 matrix[515] upper · Q9ProfileRows.edge_target(true, 11, 3)
  ⟨[(51, -1), (207, 1)], 0⟩,
  -- 163 matrix[518] lower · Q9ProfileRows.chosen_degree(true, 12) [equality, right ≤ left]
  ⟨[(28, -3), (92, 1), (208, 1), (209, 1), (210, 1), (211, 1)], 0⟩,
  -- 164 matrix[518] upper · Q9ProfileRows.chosen_degree(true, 12) [equality, left ≤ right]
  ⟨[(28, 3), (92, -1), (208, -1), (209, -1), (210, -1), (211, -1)], 0⟩,
  -- 165 matrix[519] lower · Q9ProfileRows.opposite_degree(true, 12) [equality, right ≤ left]
  ⟨[(60, -3), (92, 1), (179, 1), (194, 1), (212, 1), (217, 1)], 0⟩,
  -- 166 matrix[519] upper · Q9ProfileRows.opposite_degree(true, 12) [equality, left ≤ right]
  ⟨[(60, 3), (92, -1), (179, -1), (194, -1), (212, -1), (217, -1)], 0⟩,
  -- 167 matrix[528] upper · Q9ProfileRows.edge_source(true, 12, 2)
  ⟨[(28, -1), (210, 1)], 0⟩,
  -- 168 matrix[529] upper · Q9ProfileRows.edge_target(true, 12, 2)
  ⟨[(56, -1), (210, 1)], 0⟩,
  -- 169 matrix[533] upper · Q9ProfileRows.edge_target(true, 12, 3)
  ⟨[(52, -1), (211, 1)], 0⟩,
  -- 170 matrix[536] lower · Q9ProfileRows.chosen_degree(true, 13) [equality, right ≤ left]
  ⟨[(29, -3), (93, 1), (212, 1), (213, 1), (214, 1), (215, 1)], 0⟩,
  -- 171 matrix[536] upper · Q9ProfileRows.chosen_degree(true, 13) [equality, left ≤ right]
  ⟨[(29, 3), (93, -1), (212, -1), (213, -1), (214, -1), (215, -1)], 0⟩,
  -- 172 matrix[537] upper · Q9ProfileRows.opposite_degree(true, 13) [equality, left ≤ right]
  ⟨[(61, 3), (93, -1), (183, -1), (198, -1), (208, -1), (221, -1)], 0⟩,
  -- 173 matrix[547] upper · Q9ProfileRows.edge_target(true, 13, 2)
  ⟨[(57, -1), (214, 1)], 0⟩,
  -- 174 matrix[550] upper · Q9ProfileRows.edge_source(true, 13, 3)
  ⟨[(29, -1), (215, 1)], 0⟩,
  -- 175 matrix[551] upper · Q9ProfileRows.edge_target(true, 13, 3)
  ⟨[(53, -1), (215, 1)], 0⟩,
  -- 176 matrix[554] upper · Q9ProfileRows.chosen_degree(true, 14) [equality, left ≤ right]
  ⟨[(30, 3), (94, -1), (216, -1), (217, -1), (218, -1), (219, -1)], 0⟩,
  -- 177 matrix[555] lower · Q9ProfileRows.opposite_degree(true, 14) [equality, right ≤ left]
  ⟨[(62, -3), (94, 1), (187, 1), (202, 1), (209, 1), (220, 1)], 0⟩,
  -- 178 matrix[561] upper · Q9ProfileRows.edge_target(true, 14, 1)
  ⟨[(60, -1), (217, 1)], 0⟩,
  -- 179 matrix[565] upper · Q9ProfileRows.edge_target(true, 14, 2)
  ⟨[(58, -1), (218, 1)], 0⟩,
  -- 180 matrix[569] upper · Q9ProfileRows.edge_target(true, 14, 3)
  ⟨[(54, -1), (219, 1)], 0⟩,
  -- 181 matrix[572] upper · Q9ProfileRows.chosen_degree(true, 15) [equality, left ≤ right]
  ⟨[(31, 3), (95, -1), (220, -1), (221, -1), (222, -1), (223, -1)], 0⟩,
  -- 182 matrix[573] lower · Q9ProfileRows.opposite_degree(true, 15) [equality, right ≤ left]
  ⟨[(63, -3), (95, 1), (191, 1), (206, 1), (213, 1), (216, 1)], 0⟩,
  -- 183 matrix[579] upper · Q9ProfileRows.edge_target(true, 15, 1)
  ⟨[(61, -1), (221, 1)], 0⟩,
  -- 184 matrix[583] upper · Q9ProfileRows.edge_target(true, 15, 2)
  ⟨[(59, -1), (222, 1)], 0⟩,
  -- 185 matrix[587] upper · Q9ProfileRows.edge_target(true, 15, 3)
  ⟨[(55, -1), (223, 1)], 0⟩,
  -- 186 matrix[590] lower · Q9ProfileRows.direction_sum() [equality, right ≤ left]
  ⟨[(224, -1), (225, -1)], -43⟩,
  -- 187 matrix[591] upper · Q9ProfileRows.total_cap(0)
  ⟨[(0, 1), (16, 1), (32, 1), (48, 1)], 17⟩,
  -- 188 matrix[592] upper · Q9ProfileRows.exposed_joint_cap(false, 0)
  ⟨[(0, 2), (16, 2), (32, 1), (48, 1)], 29⟩,
  -- 189 matrix[594] upper · Q9ProfileRows.total_cap(1)
  ⟨[(1, 1), (17, 1), (33, 1), (49, 1)], 17⟩,
  -- 190 matrix[595] upper · Q9ProfileRows.exposed_joint_cap(false, 1)
  ⟨[(1, 2), (17, 2), (33, 1), (49, 1)], 29⟩,
  -- 191 matrix[597] upper · Q9ProfileRows.total_cap(2)
  ⟨[(2, 1), (18, 1), (34, 1), (50, 1)], 17⟩,
  -- 192 matrix[600] upper · Q9ProfileRows.total_cap(3)
  ⟨[(3, 1), (19, 1), (35, 1), (51, 1)], 17⟩,
  -- 193 matrix[603] upper · Q9ProfileRows.total_cap(4)
  ⟨[(4, 1), (20, 1), (36, 1), (52, 1)], 17⟩,
  -- 194 matrix[604] upper · Q9ProfileRows.exposed_joint_cap(false, 4)
  ⟨[(4, 2), (20, 2), (36, 1), (52, 1)], 29⟩,
  -- 195 matrix[607] upper · Q9ProfileRows.mixed_one_hot(5) [equality, left ≤ right]
  ⟨[(226, 1), (227, 1), (228, 1), (229, 1), (230, 1), (231, 1), (232, 1), (233, 1), (234, 1), (235, 1)], 1⟩,
  -- 196 matrix[608] upper · Q9ProfileRows.mixed_chosen(false, 5) [equality, left ≤ right]
  ⟨[(5, 1), (226, -1), (227, -1), (228, -1), (229, -1), (230, -1), (231, -2), (232, -2), (233, -3), (234, -4), (235, -5)], 0⟩,
  -- 197 matrix[609] upper · Q9ProfileRows.mixed_chosen(true, 5) [equality, left ≤ right]
  ⟨[(21, 1), (226, -1), (227, -2), (228, -3), (229, -4), (230, -5), (231, -1), (232, -2), (233, -1), (234, -1), (235, -1)], 0⟩,
  -- 198 matrix[610] upper · Q9ProfileRows.mixed_opposite_cap(5)
  ⟨[(37, 1), (53, 1), (226, -15), (227, -14), (228, -13), (229, -11), (230, -9), (231, -14), (232, -13), (233, -13), (234, -11), (235, -9)], 0⟩,
  -- 199 matrix[612] upper · Q9ProfileRows.mixed_one_hot(6) [equality, left ≤ right]
  ⟨[(236, 1), (237, 1), (238, 1), (239, 1), (240, 1), (241, 1), (242, 1), (243, 1), (244, 1), (245, 1)], 1⟩,
  -- 200 matrix[613] upper · Q9ProfileRows.mixed_chosen(false, 6) [equality, left ≤ right]
  ⟨[(6, 1), (236, -1), (237, -1), (238, -1), (239, -1), (240, -1), (241, -2), (242, -2), (243, -3), (244, -4), (245, -5)], 0⟩,
  -- 201 matrix[614] upper · Q9ProfileRows.mixed_chosen(true, 6) [equality, left ≤ right]
  ⟨[(22, 1), (236, -1), (237, -2), (238, -3), (239, -4), (240, -5), (241, -1), (242, -2), (243, -1), (244, -1), (245, -1)], 0⟩,
  -- 202 matrix[615] upper · Q9ProfileRows.mixed_opposite_cap(6)
  ⟨[(38, 1), (54, 1), (236, -15), (237, -14), (238, -13), (239, -11), (240, -9), (241, -14), (242, -13), (243, -13), (244, -11), (245, -9)], 0⟩,
  -- 203 matrix[617] upper · Q9ProfileRows.mixed_one_hot(7) [equality, left ≤ right]
  ⟨[(246, 1), (247, 1), (248, 1), (249, 1), (250, 1), (251, 1), (252, 1), (253, 1), (254, 1), (255, 1)], 1⟩,
  -- 204 matrix[618] upper · Q9ProfileRows.mixed_chosen(false, 7) [equality, left ≤ right]
  ⟨[(7, 1), (246, -1), (247, -1), (248, -1), (249, -1), (250, -1), (251, -2), (252, -2), (253, -3), (254, -4), (255, -5)], 0⟩,
  -- 205 matrix[619] upper · Q9ProfileRows.mixed_chosen(true, 7) [equality, left ≤ right]
  ⟨[(23, 1), (246, -1), (247, -2), (248, -3), (249, -4), (250, -5), (251, -1), (252, -2), (253, -1), (254, -1), (255, -1)], 0⟩,
  -- 206 matrix[620] upper · Q9ProfileRows.mixed_opposite_cap(7)
  ⟨[(39, 1), (55, 1), (246, -15), (247, -14), (248, -13), (249, -11), (250, -9), (251, -14), (252, -13), (253, -13), (254, -11), (255, -9)], 0⟩,
  -- 207 matrix[622] upper · Q9ProfileRows.mixed_one_hot(8) [equality, left ≤ right]
  ⟨[(256, 1), (257, 1), (258, 1), (259, 1), (260, 1), (261, 1), (262, 1), (263, 1), (264, 1), (265, 1)], 1⟩,
  -- 208 matrix[623] upper · Q9ProfileRows.mixed_chosen(false, 8) [equality, left ≤ right]
  ⟨[(8, 1), (256, -1), (257, -1), (258, -1), (259, -1), (260, -1), (261, -2), (262, -2), (263, -3), (264, -4), (265, -5)], 0⟩,
  -- 209 matrix[624] upper · Q9ProfileRows.mixed_chosen(true, 8) [equality, left ≤ right]
  ⟨[(24, 1), (256, -1), (257, -2), (258, -3), (259, -4), (260, -5), (261, -1), (262, -2), (263, -1), (264, -1), (265, -1)], 0⟩,
  -- 210 matrix[625] upper · Q9ProfileRows.mixed_opposite_cap(8)
  ⟨[(40, 1), (56, 1), (256, -15), (257, -14), (258, -13), (259, -11), (260, -9), (261, -14), (262, -13), (263, -13), (264, -11), (265, -9)], 0⟩,
  -- 211 matrix[626] upper · Q9ProfileRows.total_cap(9)
  ⟨[(9, 1), (25, 1), (41, 1), (57, 1)], 17⟩,
  -- 212 matrix[627] upper · Q9ProfileRows.exposed_joint_cap(false, 9)
  ⟨[(9, 2), (25, 2), (41, 1), (57, 1)], 29⟩,
  -- 213 matrix[630] upper · Q9ProfileRows.mixed_one_hot(10) [equality, left ≤ right]
  ⟨[(266, 1), (267, 1), (268, 1), (269, 1), (270, 1), (271, 1), (272, 1), (273, 1), (274, 1), (275, 1)], 1⟩,
  -- 214 matrix[631] upper · Q9ProfileRows.mixed_chosen(false, 10) [equality, left ≤ right]
  ⟨[(10, 1), (266, -1), (267, -1), (268, -1), (269, -1), (270, -1), (271, -2), (272, -2), (273, -3), (274, -4), (275, -5)], 0⟩,
  -- 215 matrix[632] upper · Q9ProfileRows.mixed_chosen(true, 10) [equality, left ≤ right]
  ⟨[(26, 1), (266, -1), (267, -2), (268, -3), (269, -4), (270, -5), (271, -1), (272, -2), (273, -1), (274, -1), (275, -1)], 0⟩,
  -- 216 matrix[633] upper · Q9ProfileRows.mixed_opposite_cap(10)
  ⟨[(42, 1), (58, 1), (266, -15), (267, -14), (268, -13), (269, -11), (270, -9), (271, -14), (272, -13), (273, -13), (274, -11), (275, -9)], 0⟩,
  -- 217 matrix[635] upper · Q9ProfileRows.mixed_one_hot(11) [equality, left ≤ right]
  ⟨[(276, 1), (277, 1), (278, 1), (279, 1), (280, 1), (281, 1), (282, 1), (283, 1), (284, 1), (285, 1)], 1⟩,
  -- 218 matrix[636] upper · Q9ProfileRows.mixed_chosen(false, 11) [equality, left ≤ right]
  ⟨[(11, 1), (276, -1), (277, -1), (278, -1), (279, -1), (280, -1), (281, -2), (282, -2), (283, -3), (284, -4), (285, -5)], 0⟩,
  -- 219 matrix[637] upper · Q9ProfileRows.mixed_chosen(true, 11) [equality, left ≤ right]
  ⟨[(27, 1), (276, -1), (277, -2), (278, -3), (279, -4), (280, -5), (281, -1), (282, -2), (283, -1), (284, -1), (285, -1)], 0⟩,
  -- 220 matrix[638] upper · Q9ProfileRows.mixed_opposite_cap(11)
  ⟨[(43, 1), (59, 1), (276, -15), (277, -14), (278, -13), (279, -11), (280, -9), (281, -14), (282, -13), (283, -13), (284, -11), (285, -9)], 0⟩,
  -- 221 matrix[640] upper · Q9ProfileRows.mixed_one_hot(12) [equality, left ≤ right]
  ⟨[(286, 1), (287, 1), (288, 1), (289, 1), (290, 1), (291, 1), (292, 1), (293, 1), (294, 1), (295, 1)], 1⟩,
  -- 222 matrix[641] upper · Q9ProfileRows.mixed_chosen(false, 12) [equality, left ≤ right]
  ⟨[(12, 1), (286, -1), (287, -1), (288, -1), (289, -1), (290, -1), (291, -2), (292, -2), (293, -3), (294, -4), (295, -5)], 0⟩,
  -- 223 matrix[642] upper · Q9ProfileRows.mixed_chosen(true, 12) [equality, left ≤ right]
  ⟨[(28, 1), (286, -1), (287, -2), (288, -3), (289, -4), (290, -5), (291, -1), (292, -2), (293, -1), (294, -1), (295, -1)], 0⟩,
  -- 224 matrix[643] upper · Q9ProfileRows.mixed_opposite_cap(12)
  ⟨[(44, 1), (60, 1), (286, -15), (287, -14), (288, -13), (289, -11), (290, -9), (291, -14), (292, -13), (293, -13), (294, -11), (295, -9)], 0⟩,
  -- 225 matrix[645] upper · Q9ProfileRows.mixed_one_hot(13) [equality, left ≤ right]
  ⟨[(296, 1), (297, 1), (298, 1), (299, 1), (300, 1), (301, 1), (302, 1), (303, 1), (304, 1), (305, 1)], 1⟩,
  -- 226 matrix[646] upper · Q9ProfileRows.mixed_chosen(false, 13) [equality, left ≤ right]
  ⟨[(13, 1), (296, -1), (297, -1), (298, -1), (299, -1), (300, -1), (301, -2), (302, -2), (303, -3), (304, -4), (305, -5)], 0⟩,
  -- 227 matrix[647] upper · Q9ProfileRows.mixed_chosen(true, 13) [equality, left ≤ right]
  ⟨[(29, 1), (296, -1), (297, -2), (298, -3), (299, -4), (300, -5), (301, -1), (302, -2), (303, -1), (304, -1), (305, -1)], 0⟩,
  -- 228 matrix[648] upper · Q9ProfileRows.mixed_opposite_cap(13)
  ⟨[(45, 1), (61, 1), (296, -15), (297, -14), (298, -13), (299, -11), (300, -9), (301, -14), (302, -13), (303, -13), (304, -11), (305, -9)], 0⟩,
  -- 229 matrix[649] upper · Q9ProfileRows.total_cap(14)
  ⟨[(14, 1), (30, 1), (46, 1), (62, 1)], 17⟩,
  -- 230 matrix[650] upper · Q9ProfileRows.exposed_joint_cap(true, 14)
  ⟨[(14, 2), (30, 2), (46, 1), (62, 1)], 29⟩,
  -- 231 matrix[652] upper · Q9ProfileRows.total_cap(15)
  ⟨[(15, 1), (31, 1), (47, 1), (63, 1)], 17⟩,
  -- 232 matrix[660] upper · Q9ProfileRows.exposure_link(false, 2, 2)
  ⟨[(240, 1), (308, -1)], 0⟩,
  -- 233 matrix[661] upper · Q9ProfileRows.exposure_cap(false, 2)
  ⟨[(2, 1), (308, 6)], 14⟩,
  -- 234 matrix[663] upper · Q9ProfileRows.exposure_link(false, 3, 2)
  ⟨[(250, 1), (309, -1)], 0⟩,
  -- 235 matrix[664] upper · Q9ProfileRows.exposure_cap(false, 3)
  ⟨[(3, 1), (309, 6)], 14⟩,
  -- 236 matrix[667] upper · Q9ProfileRows.exposure_link(false, 4, 1)
  ⟨[(240, 1), (310, -1)], 0⟩,
  -- 237 matrix[668] upper · Q9ProfileRows.exposure_cap(false, 4)
  ⟨[(4, 1), (310, 6)], 14⟩,
  -- 238 matrix[670] upper · Q9ProfileRows.exposure_link(false, 9, 1)
  ⟨[(280, 1), (311, -1)], 0⟩,
  -- 239 matrix[671] upper · Q9ProfileRows.exposure_link(false, 9, 2)
  ⟨[(300, 1), (311, -1)], 0⟩,
  -- 240 matrix[672] upper · Q9ProfileRows.exposure_cap(false, 9)
  ⟨[(9, 1), (311, 6)], 14⟩,
  -- 241 matrix[673] upper · Q9ProfileRows.exposure_link(true, 14, 2)
  ⟨[(275, 1), (312, -1)], 0⟩,
  -- 242 matrix[674] upper · Q9ProfileRows.exposure_link(true, 14, 1)
  ⟨[(295, 1), (312, -1)], 0⟩,
  -- 243 matrix[675] upper · Q9ProfileRows.exposure_link(true, 14, 3)
  ⟨[(245, 1), (312, -1)], 0⟩,
  -- 244 matrix[676] upper · Q9ProfileRows.exposure_cap(true, 14)
  ⟨[(30, 1), (312, 6)], 14⟩,
  -- 245 matrix[678] upper · Q9ProfileRows.exposure_link(true, 15, 1)
  ⟨[(305, 1), (313, -1)], 0⟩,
  -- 246 matrix[679] upper · Q9ProfileRows.exposure_link(true, 15, 3)
  ⟨[(255, 1), (313, -1)], 0⟩,
  -- 247 matrix[680] upper · Q9ProfileRows.exposure_cap(true, 15)
  ⟨[(31, 1), (313, 6)], 14⟩,
  -- 248 matrix[686] upper · Q9ProfileRows.midpoint_caps.1(4, 14, 6, 1, 3)
  ⟨[(4, 1), (30, 1), (38, 1), (54, 1)], 32⟩,
  -- 249 matrix[693] upper · Q9ProfileRows.midpoint_caps.2(4, 14, 12, 3, 1)
  ⟨[(4, 2), (12, 2), (14, 2), (20, 2), (28, 2), (30, 2), (36, 1), (44, 1), (46, 1), (52, 1), (60, 1), (62, 1)], 76⟩,
  -- 250 matrix[694] upper · Q9ProfileRows.midpoint_caps.2(4, 14, 6, 1, 3)
  ⟨[(4, 2), (6, 2), (14, 2), (20, 2), (22, 2), (30, 2), (36, 1), (38, 1), (46, 1), (52, 1), (54, 1), (62, 1)], 76⟩,
  -- 251 matrix[695] upper · Q9ProfileRows.midpoint_caps.2(9, 15, 11, 1, 2)
  ⟨[(9, 2), (11, 2), (15, 2), (25, 2), (27, 2), (31, 2), (41, 1), (43, 1), (47, 1), (57, 1), (59, 1), (63, 1)], 76⟩,
  -- 252 matrix[696] upper · Q9ProfileRows.midpoint_caps.2(9, 15, 13, 2, 1)
  ⟨[(9, 2), (13, 2), (15, 2), (25, 2), (29, 2), (31, 2), (41, 1), (45, 1), (47, 1), (57, 1), (61, 1), (63, 1)], 76⟩,
  -- 253 matrix[729] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 2, 2)
  ⟨[(2, 1), (54, 1)], 16⟩,
  -- 254 matrix[733] upper · Q9ProfileRows.edge_overlap(false, 3, 0)
  ⟨[(3, 1), (34, 1), (108, -1)], 16⟩,
  -- 255 matrix[736] upper · Q9ProfileRows.edge_overlap(false, 3, 1)
  ⟨[(3, 1), (33, 1), (109, -1)], 16⟩,
  -- 256 matrix[741] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 3, 2)
  ⟨[(3, 1), (55, 1)], 16⟩,
  -- 257 matrix[750] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 4, 1)
  ⟨[(4, 1), (54, 1)], 16⟩,
  -- 258 matrix[751] upper · Q9ProfileRows.edge_overlap(false, 4, 2)
  ⟨[(4, 1), (32, 1), (114, -1)], 16⟩,
  -- 259 matrix[814] upper · Q9ProfileRows.edge_overlap(false, 9, 3)
  ⟨[(9, 1), (33, 1), (135, -1)], 16⟩,
  -- 260 matrix[892] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 5)
  ⟨[(37, 2), (69, -1), (235, 32)], 32⟩,
  -- 261 matrix[893] upper · Q9ProfileRows.mixed_free_selector(false, 6)
  ⟨[(6, -3), (70, 1), (245, 3)], 0⟩,
  -- 262 matrix[896] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 6)
  ⟨[(38, 2), (70, -1), (245, 32)], 32⟩,
  -- 263 matrix[897] upper · Q9ProfileRows.mixed_free_selector(false, 7)
  ⟨[(7, -3), (71, 1), (255, 3)], 0⟩,
  -- 264 matrix[898] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 7)
  ⟨[(55, 1), (246, -9), (247, -9), (248, -9), (249, -9), (250, -9), (251, -8), (252, -8), (253, -7), (254, -3), (255, -3)], 0⟩,
  -- 265 matrix[900] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 7)
  ⟨[(39, 2), (71, -1), (255, 32)], 32⟩,
  -- 266 matrix[901] upper · Q9ProfileRows.mixed_free_selector(false, 8)
  ⟨[(8, -3), (72, 1), (265, 3)], 0⟩,
  -- 267 matrix[904] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 8)
  ⟨[(40, 2), (72, -1), (265, 32)], 32⟩,
  -- 268 matrix[905] upper · Q9ProfileRows.mixed_free_selector(false, 10)
  ⟨[(10, -3), (74, 1), (275, 3)], 0⟩,
  -- 269 matrix[906] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 10)
  ⟨[(58, 1), (266, -9), (267, -9), (268, -9), (269, -9), (270, -9), (271, -8), (272, -8), (273, -7), (274, -3), (275, -3)], 0⟩,
  -- 270 matrix[908] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 10)
  ⟨[(42, 2), (74, -1), (275, 32)], 32⟩,
  -- 271 matrix[916] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 12)
  ⟨[(44, 2), (76, -1), (295, 32)], 32⟩,
  -- 272 matrix[917] upper · Q9ProfileRows.mixed_free_selector(false, 13)
  ⟨[(13, -3), (77, 1), (305, 3)], 0⟩,
  -- 273 matrix[922] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.1(false, 0, 3)
  ⟨[(0, 5), (64, 1)], 74⟩,
  -- 274 matrix[1110] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 14, 1)
  ⟨[(30, 1), (44, 1)], 16⟩,
  -- 275 matrix[1113] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 14, 2)
  ⟨[(30, 1), (42, 1)], 16⟩,
  -- 276 matrix[1116] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 14, 3)
  ⟨[(30, 1), (38, 1)], 16⟩,
  -- 277 matrix[1122] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 15, 1)
  ⟨[(31, 1), (45, 1)], 16⟩,
  -- 278 matrix[1125] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 15, 2)
  ⟨[(31, 1), (43, 1)], 16⟩,
  -- 279 matrix[1128] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 15, 3)
  ⟨[(31, 1), (39, 1)], 16⟩,
  -- 280 matrix[1130] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 5)
  ⟨[(37, 1), (226, -9), (227, -8), (228, -7), (229, -3), (230, -3), (231, -9), (232, -8), (233, -9), (234, -9), (235, -9)], 0⟩,
  -- 281 matrix[1133] upper · Q9ProfileRows.mixed_free_selector(true, 6)
  ⟨[(22, -3), (86, 1), (240, 3)], 0⟩,
  -- 282 matrix[1134] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 6)
  ⟨[(38, 1), (236, -9), (237, -8), (238, -7), (239, -3), (240, -3), (241, -9), (242, -8), (243, -9), (244, -9), (245, -9)], 0⟩,
  -- 283 matrix[1136] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 6)
  ⟨[(54, 2), (86, -1), (240, 32)], 32⟩,
  -- 284 matrix[1138] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 7)
  ⟨[(39, 1), (246, -9), (247, -8), (248, -7), (249, -3), (250, -3), (251, -9), (252, -8), (253, -9), (254, -9), (255, -9)], 0⟩,
  -- 285 matrix[1142] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 8)
  ⟨[(40, 1), (256, -9), (257, -8), (258, -7), (259, -3), (260, -3), (261, -9), (262, -8), (263, -9), (264, -9), (265, -9)], 0⟩,
  -- 286 matrix[1146] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 10)
  ⟨[(42, 1), (266, -9), (267, -8), (268, -7), (269, -3), (270, -3), (271, -9), (272, -8), (273, -9), (274, -9), (275, -9)], 0⟩,
  -- 287 matrix[1150] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 11)
  ⟨[(43, 1), (276, -9), (277, -8), (278, -7), (279, -3), (280, -3), (281, -9), (282, -8), (283, -9), (284, -9), (285, -9)], 0⟩,
  -- 288 matrix[1153] upper · Q9ProfileRows.mixed_free_selector(true, 12)
  ⟨[(28, -3), (92, 1), (290, 3)], 0⟩,
  -- 289 matrix[1156] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 12)
  ⟨[(60, 2), (92, -1), (290, 32)], 32⟩,
  -- 290 matrix[1157] upper · Q9ProfileRows.mixed_free_selector(true, 13)
  ⟨[(29, -3), (93, 1), (300, 3)], 0⟩,
  -- 291 root lower column 7 · Q9ProfileRows.chosen_lower_mixed for .chosen false 7
  ⟨[(7, -1)], -1⟩,
  -- 292 root lower column 10 · Q9ProfileRows.chosen_lower_mixed for .chosen false 10
  ⟨[(10, -1)], -1⟩,
  -- 293 root lower column 46 · Q9ProfileRows.eval_nonneg for .opposite false 14
  ⟨[(46, -1)], 0⟩,
  -- 294 root lower column 47 · Q9ProfileRows.eval_nonneg for .opposite false 15
  ⟨[(47, -1)], 0⟩,
  -- 295 root lower column 48 · Q9ProfileRows.eval_nonneg for .opposite true 0
  ⟨[(48, -1)], 0⟩,
  -- 296 root lower column 49 · Q9ProfileRows.eval_nonneg for .opposite true 1
  ⟨[(49, -1)], 0⟩,
  -- 297 root lower column 50 · Q9ProfileRows.eval_nonneg for .opposite true 2
  ⟨[(50, -1)], 0⟩,
  -- 298 root lower column 51 · Q9ProfileRows.eval_nonneg for .opposite true 3
  ⟨[(51, -1)], 0⟩,
  -- 299 root lower column 52 · Q9ProfileRows.eval_nonneg for .opposite true 4
  ⟨[(52, -1)], 0⟩,
  -- 300 root lower column 57 · Q9ProfileRows.eval_nonneg for .opposite true 9
  ⟨[(57, -1)], 0⟩,
  -- 301 root lower column 84 · Q9ProfileRows.eval_nonneg for .free true 4
  ⟨[(84, -1)], 0⟩,
  -- 302 root lower column 89 · Q9ProfileRows.eval_nonneg for .free true 9
  ⟨[(89, -1)], 0⟩,
  -- 303 root lower column 105 · Q9ProfileRows.eval_nonneg for .edge false 2 1
  ⟨[(105, -1)], 0⟩,
  -- 304 root lower column 109 · Q9ProfileRows.eval_nonneg for .edge false 3 1
  ⟨[(109, -1)], 0⟩,
  -- 305 root lower column 114 · Q9ProfileRows.eval_nonneg for .edge false 4 2
  ⟨[(114, -1)], 0⟩,
  -- 306 root lower column 116 · Q9ProfileRows.eval_nonneg for .edge false 5 0
  ⟨[(116, -1)], 0⟩,
  -- 307 root lower column 118 · Q9ProfileRows.eval_nonneg for .edge false 5 2
  ⟨[(118, -1)], 0⟩,
  -- 308 root lower column 119 · Q9ProfileRows.eval_nonneg for .edge false 5 3
  ⟨[(119, -1)], 0⟩,
  -- 309 root lower column 121 · Q9ProfileRows.eval_nonneg for .edge false 6 1
  ⟨[(121, -1)], 0⟩,
  -- 310 root lower column 122 · Q9ProfileRows.eval_nonneg for .edge false 6 2
  ⟨[(122, -1)], 0⟩,
  -- 311 root lower column 123 · Q9ProfileRows.eval_nonneg for .edge false 6 3
  ⟨[(123, -1)], 0⟩,
  -- 312 root lower column 124 · Q9ProfileRows.eval_nonneg for .edge false 7 0
  ⟨[(124, -1)], 0⟩,
  -- 313 root lower column 125 · Q9ProfileRows.eval_nonneg for .edge false 7 1
  ⟨[(125, -1)], 0⟩,
  -- 314 root lower column 126 · Q9ProfileRows.eval_nonneg for .edge false 7 2
  ⟨[(126, -1)], 0⟩,
  -- 315 root lower column 127 · Q9ProfileRows.eval_nonneg for .edge false 7 3
  ⟨[(127, -1)], 0⟩,
  -- 316 root lower column 128 · Q9ProfileRows.eval_nonneg for .edge false 8 0
  ⟨[(128, -1)], 0⟩,
  -- 317 root lower column 130 · Q9ProfileRows.eval_nonneg for .edge false 8 2
  ⟨[(130, -1)], 0⟩,
  -- 318 root lower column 131 · Q9ProfileRows.eval_nonneg for .edge false 8 3
  ⟨[(131, -1)], 0⟩,
  -- 319 root lower column 135 · Q9ProfileRows.eval_nonneg for .edge false 9 3
  ⟨[(135, -1)], 0⟩,
  -- 320 root lower column 137 · Q9ProfileRows.eval_nonneg for .edge false 10 1
  ⟨[(137, -1)], 0⟩,
  -- 321 root lower column 138 · Q9ProfileRows.eval_nonneg for .edge false 10 2
  ⟨[(138, -1)], 0⟩,
  -- 322 root lower column 139 · Q9ProfileRows.eval_nonneg for .edge false 10 3
  ⟨[(139, -1)], 0⟩,
  -- 323 root lower column 141 · Q9ProfileRows.eval_nonneg for .edge false 11 1
  ⟨[(141, -1)], 0⟩,
  -- 324 root lower column 142 · Q9ProfileRows.eval_nonneg for .edge false 11 2
  ⟨[(142, -1)], 0⟩,
  -- 325 root lower column 143 · Q9ProfileRows.eval_nonneg for .edge false 11 3
  ⟨[(143, -1)], 0⟩,
  -- 326 root lower column 145 · Q9ProfileRows.eval_nonneg for .edge false 12 1
  ⟨[(145, -1)], 0⟩,
  -- 327 root lower column 146 · Q9ProfileRows.eval_nonneg for .edge false 12 2
  ⟨[(146, -1)], 0⟩,
  -- 328 root lower column 147 · Q9ProfileRows.eval_nonneg for .edge false 12 3
  ⟨[(147, -1)], 0⟩,
  -- 329 root lower column 149 · Q9ProfileRows.eval_nonneg for .edge false 13 1
  ⟨[(149, -1)], 0⟩,
  -- 330 root lower column 150 · Q9ProfileRows.eval_nonneg for .edge false 13 2
  ⟨[(150, -1)], 0⟩,
  -- 331 root lower column 151 · Q9ProfileRows.eval_nonneg for .edge false 13 3
  ⟨[(151, -1)], 0⟩,
  -- 332 root lower column 152 · Q9ProfileRows.eval_nonneg for .edge false 14 0
  ⟨[(152, -1)], 0⟩,
  -- 333 root lower column 153 · Q9ProfileRows.eval_nonneg for .edge false 14 1
  ⟨[(153, -1)], 0⟩,
  -- 334 root lower column 154 · Q9ProfileRows.eval_nonneg for .edge false 14 2
  ⟨[(154, -1)], 0⟩,
  -- 335 root lower column 155 · Q9ProfileRows.eval_nonneg for .edge false 14 3
  ⟨[(155, -1)], 0⟩,
  -- 336 root lower column 156 · Q9ProfileRows.eval_nonneg for .edge false 15 0
  ⟨[(156, -1)], 0⟩,
  -- 337 root lower column 157 · Q9ProfileRows.eval_nonneg for .edge false 15 1
  ⟨[(157, -1)], 0⟩,
  -- 338 root lower column 158 · Q9ProfileRows.eval_nonneg for .edge false 15 2
  ⟨[(158, -1)], 0⟩,
  -- 339 root lower column 159 · Q9ProfileRows.eval_nonneg for .edge false 15 3
  ⟨[(159, -1)], 0⟩,
  -- 340 root lower column 164 · Q9ProfileRows.eval_nonneg for .edge true 1 0
  ⟨[(164, -1)], 0⟩,
  -- 341 root lower column 168 · Q9ProfileRows.eval_nonneg for .edge true 2 0
  ⟨[(168, -1)], 0⟩,
  -- 342 root lower column 172 · Q9ProfileRows.eval_nonneg for .edge true 3 0
  ⟨[(172, -1)], 0⟩,
  -- 343 root lower column 176 · Q9ProfileRows.eval_nonneg for .edge true 4 0
  ⟨[(176, -1)], 0⟩,
  -- 344 root lower column 178 · Q9ProfileRows.eval_nonneg for .edge true 4 2
  ⟨[(178, -1)], 0⟩,
  -- 345 root lower column 180 · Q9ProfileRows.eval_nonneg for .edge true 5 0
  ⟨[(180, -1)], 0⟩,
  -- 346 root lower column 182 · Q9ProfileRows.eval_nonneg for .edge true 5 2
  ⟨[(182, -1)], 0⟩,
  -- 347 root lower column 184 · Q9ProfileRows.eval_nonneg for .edge true 6 0
  ⟨[(184, -1)], 0⟩,
  -- 348 root lower column 185 · Q9ProfileRows.eval_nonneg for .edge true 6 1
  ⟨[(185, -1)], 0⟩,
  -- 349 root lower column 186 · Q9ProfileRows.eval_nonneg for .edge true 6 2
  ⟨[(186, -1)], 0⟩,
  -- 350 root lower column 187 · Q9ProfileRows.eval_nonneg for .edge true 6 3
  ⟨[(187, -1)], 0⟩,
  -- 351 root lower column 189 · Q9ProfileRows.eval_nonneg for .edge true 7 1
  ⟨[(189, -1)], 0⟩,
  -- 352 root lower column 190 · Q9ProfileRows.eval_nonneg for .edge true 7 2
  ⟨[(190, -1)], 0⟩,
  -- 353 root lower column 191 · Q9ProfileRows.eval_nonneg for .edge true 7 3
  ⟨[(191, -1)], 0⟩,
  -- 354 root lower column 192 · Q9ProfileRows.eval_nonneg for .edge true 8 0
  ⟨[(192, -1)], 0⟩,
  -- 355 root lower column 195 · Q9ProfileRows.eval_nonneg for .edge true 8 3
  ⟨[(195, -1)], 0⟩,
  -- 356 root lower column 196 · Q9ProfileRows.eval_nonneg for .edge true 9 0
  ⟨[(196, -1)], 0⟩,
  -- 357 root lower column 199 · Q9ProfileRows.eval_nonneg for .edge true 9 3
  ⟨[(199, -1)], 0⟩,
  -- 358 root lower column 200 · Q9ProfileRows.eval_nonneg for .edge true 10 0
  ⟨[(200, -1)], 0⟩,
  -- 359 root lower column 201 · Q9ProfileRows.eval_nonneg for .edge true 10 1
  ⟨[(201, -1)], 0⟩,
  -- 360 root lower column 203 · Q9ProfileRows.eval_nonneg for .edge true 10 3
  ⟨[(203, -1)], 0⟩,
  -- 361 root lower column 205 · Q9ProfileRows.eval_nonneg for .edge true 11 1
  ⟨[(205, -1)], 0⟩,
  -- 362 root lower column 207 · Q9ProfileRows.eval_nonneg for .edge true 11 3
  ⟨[(207, -1)], 0⟩,
  -- 363 root lower column 209 · Q9ProfileRows.eval_nonneg for .edge true 12 1
  ⟨[(209, -1)], 0⟩,
  -- 364 root lower column 210 · Q9ProfileRows.eval_nonneg for .edge true 12 2
  ⟨[(210, -1)], 0⟩,
  -- 365 root lower column 211 · Q9ProfileRows.eval_nonneg for .edge true 12 3
  ⟨[(211, -1)], 0⟩,
  -- 366 root lower column 213 · Q9ProfileRows.eval_nonneg for .edge true 13 1
  ⟨[(213, -1)], 0⟩,
  -- 367 root lower column 214 · Q9ProfileRows.eval_nonneg for .edge true 13 2
  ⟨[(214, -1)], 0⟩,
  -- 368 root lower column 216 · Q9ProfileRows.eval_nonneg for .edge true 14 0
  ⟨[(216, -1)], 0⟩,
  -- 369 root lower column 226 · Q9ProfileRows.eval_nonneg for .mix 5 1 1
  ⟨[(226, -1)], 0⟩,
  -- 370 root lower column 227 · Q9ProfileRows.eval_nonneg for .mix 5 1 2
  ⟨[(227, -1)], 0⟩,
  -- 371 root lower column 228 · Q9ProfileRows.eval_nonneg for .mix 5 1 3
  ⟨[(228, -1)], 0⟩,
  -- 372 root lower column 229 · Q9ProfileRows.eval_nonneg for .mix 5 1 4
  ⟨[(229, -1)], 0⟩,
  -- 373 root lower column 230 · Q9ProfileRows.eval_nonneg for .mix 5 1 5
  ⟨[(230, -1)], 0⟩,
  -- 374 root lower column 231 · Q9ProfileRows.eval_nonneg for .mix 5 2 1
  ⟨[(231, -1)], 0⟩,
  -- 375 root lower column 232 · Q9ProfileRows.eval_nonneg for .mix 5 2 2
  ⟨[(232, -1)], 0⟩,
  -- 376 root lower column 233 · Q9ProfileRows.eval_nonneg for .mix 5 3 1
  ⟨[(233, -1)], 0⟩,
  -- 377 root lower column 234 · Q9ProfileRows.eval_nonneg for .mix 5 4 1
  ⟨[(234, -1)], 0⟩,
  -- 378 root lower column 236 · Q9ProfileRows.eval_nonneg for .mix 6 1 1
  ⟨[(236, -1)], 0⟩,
  -- 379 root lower column 237 · Q9ProfileRows.eval_nonneg for .mix 6 1 2
  ⟨[(237, -1)], 0⟩,
  -- 380 root lower column 238 · Q9ProfileRows.eval_nonneg for .mix 6 1 3
  ⟨[(238, -1)], 0⟩,
  -- 381 root lower column 239 · Q9ProfileRows.eval_nonneg for .mix 6 1 4
  ⟨[(239, -1)], 0⟩,
  -- 382 root lower column 240 · Q9ProfileRows.eval_nonneg for .mix 6 1 5
  ⟨[(240, -1)], 0⟩,
  -- 383 root lower column 241 · Q9ProfileRows.eval_nonneg for .mix 6 2 1
  ⟨[(241, -1)], 0⟩,
  -- 384 root lower column 242 · Q9ProfileRows.eval_nonneg for .mix 6 2 2
  ⟨[(242, -1)], 0⟩,
  -- 385 root lower column 243 · Q9ProfileRows.eval_nonneg for .mix 6 3 1
  ⟨[(243, -1)], 0⟩,
  -- 386 root lower column 244 · Q9ProfileRows.eval_nonneg for .mix 6 4 1
  ⟨[(244, -1)], 0⟩,
  -- 387 root lower column 246 · Q9ProfileRows.eval_nonneg for .mix 7 1 1
  ⟨[(246, -1)], 0⟩,
  -- 388 root lower column 247 · Q9ProfileRows.eval_nonneg for .mix 7 1 2
  ⟨[(247, -1)], 0⟩,
  -- 389 root lower column 248 · Q9ProfileRows.eval_nonneg for .mix 7 1 3
  ⟨[(248, -1)], 0⟩,
  -- 390 root lower column 249 · Q9ProfileRows.eval_nonneg for .mix 7 1 4
  ⟨[(249, -1)], 0⟩,
  -- 391 root lower column 251 · Q9ProfileRows.eval_nonneg for .mix 7 2 1
  ⟨[(251, -1)], 0⟩,
  -- 392 root lower column 252 · Q9ProfileRows.eval_nonneg for .mix 7 2 2
  ⟨[(252, -1)], 0⟩,
  -- 393 root lower column 253 · Q9ProfileRows.eval_nonneg for .mix 7 3 1
  ⟨[(253, -1)], 0⟩,
  -- 394 root lower column 254 · Q9ProfileRows.eval_nonneg for .mix 7 4 1
  ⟨[(254, -1)], 0⟩,
  -- 395 root lower column 256 · Q9ProfileRows.eval_nonneg for .mix 8 1 1
  ⟨[(256, -1)], 0⟩,
  -- 396 root lower column 257 · Q9ProfileRows.eval_nonneg for .mix 8 1 2
  ⟨[(257, -1)], 0⟩,
  -- 397 root lower column 258 · Q9ProfileRows.eval_nonneg for .mix 8 1 3
  ⟨[(258, -1)], 0⟩,
  -- 398 root lower column 259 · Q9ProfileRows.eval_nonneg for .mix 8 1 4
  ⟨[(259, -1)], 0⟩,
  -- 399 root lower column 260 · Q9ProfileRows.eval_nonneg for .mix 8 1 5
  ⟨[(260, -1)], 0⟩,
  -- 400 root lower column 261 · Q9ProfileRows.eval_nonneg for .mix 8 2 1
  ⟨[(261, -1)], 0⟩,
  -- 401 root lower column 262 · Q9ProfileRows.eval_nonneg for .mix 8 2 2
  ⟨[(262, -1)], 0⟩,
  -- 402 root lower column 263 · Q9ProfileRows.eval_nonneg for .mix 8 3 1
  ⟨[(263, -1)], 0⟩,
  -- 403 root lower column 264 · Q9ProfileRows.eval_nonneg for .mix 8 4 1
  ⟨[(264, -1)], 0⟩,
  -- 404 root lower column 266 · Q9ProfileRows.eval_nonneg for .mix 10 1 1
  ⟨[(266, -1)], 0⟩,
  -- 405 root lower column 267 · Q9ProfileRows.eval_nonneg for .mix 10 1 2
  ⟨[(267, -1)], 0⟩,
  -- 406 root lower column 268 · Q9ProfileRows.eval_nonneg for .mix 10 1 3
  ⟨[(268, -1)], 0⟩,
  -- 407 root lower column 269 · Q9ProfileRows.eval_nonneg for .mix 10 1 4
  ⟨[(269, -1)], 0⟩,
  -- 408 root lower column 271 · Q9ProfileRows.eval_nonneg for .mix 10 2 1
  ⟨[(271, -1)], 0⟩,
  -- 409 root lower column 272 · Q9ProfileRows.eval_nonneg for .mix 10 2 2
  ⟨[(272, -1)], 0⟩,
  -- 410 root lower column 273 · Q9ProfileRows.eval_nonneg for .mix 10 3 1
  ⟨[(273, -1)], 0⟩,
  -- 411 root lower column 274 · Q9ProfileRows.eval_nonneg for .mix 10 4 1
  ⟨[(274, -1)], 0⟩,
  -- 412 root lower column 275 · Q9ProfileRows.eval_nonneg for .mix 10 5 1
  ⟨[(275, -1)], 0⟩,
  -- 413 root lower column 276 · Q9ProfileRows.eval_nonneg for .mix 11 1 1
  ⟨[(276, -1)], 0⟩,
  -- 414 root lower column 277 · Q9ProfileRows.eval_nonneg for .mix 11 1 2
  ⟨[(277, -1)], 0⟩,
  -- 415 root lower column 278 · Q9ProfileRows.eval_nonneg for .mix 11 1 3
  ⟨[(278, -1)], 0⟩,
  -- 416 root lower column 279 · Q9ProfileRows.eval_nonneg for .mix 11 1 4
  ⟨[(279, -1)], 0⟩,
  -- 417 root lower column 281 · Q9ProfileRows.eval_nonneg for .mix 11 2 1
  ⟨[(281, -1)], 0⟩,
  -- 418 root lower column 282 · Q9ProfileRows.eval_nonneg for .mix 11 2 2
  ⟨[(282, -1)], 0⟩,
  -- 419 root lower column 283 · Q9ProfileRows.eval_nonneg for .mix 11 3 1
  ⟨[(283, -1)], 0⟩,
  -- 420 root lower column 284 · Q9ProfileRows.eval_nonneg for .mix 11 4 1
  ⟨[(284, -1)], 0⟩,
  -- 421 root lower column 286 · Q9ProfileRows.eval_nonneg for .mix 12 1 1
  ⟨[(286, -1)], 0⟩,
  -- 422 root lower column 287 · Q9ProfileRows.eval_nonneg for .mix 12 1 2
  ⟨[(287, -1)], 0⟩,
  -- 423 root lower column 288 · Q9ProfileRows.eval_nonneg for .mix 12 1 3
  ⟨[(288, -1)], 0⟩,
  -- 424 root lower column 289 · Q9ProfileRows.eval_nonneg for .mix 12 1 4
  ⟨[(289, -1)], 0⟩,
  -- 425 root lower column 291 · Q9ProfileRows.eval_nonneg for .mix 12 2 1
  ⟨[(291, -1)], 0⟩,
  -- 426 root lower column 292 · Q9ProfileRows.eval_nonneg for .mix 12 2 2
  ⟨[(292, -1)], 0⟩,
  -- 427 root lower column 293 · Q9ProfileRows.eval_nonneg for .mix 12 3 1
  ⟨[(293, -1)], 0⟩,
  -- 428 root lower column 294 · Q9ProfileRows.eval_nonneg for .mix 12 4 1
  ⟨[(294, -1)], 0⟩,
  -- 429 root lower column 296 · Q9ProfileRows.eval_nonneg for .mix 13 1 1
  ⟨[(296, -1)], 0⟩,
  -- 430 root lower column 297 · Q9ProfileRows.eval_nonneg for .mix 13 1 2
  ⟨[(297, -1)], 0⟩,
  -- 431 root lower column 298 · Q9ProfileRows.eval_nonneg for .mix 13 1 3
  ⟨[(298, -1)], 0⟩,
  -- 432 root lower column 299 · Q9ProfileRows.eval_nonneg for .mix 13 1 4
  ⟨[(299, -1)], 0⟩,
  -- 433 root lower column 301 · Q9ProfileRows.eval_nonneg for .mix 13 2 1
  ⟨[(301, -1)], 0⟩,
  -- 434 root lower column 302 · Q9ProfileRows.eval_nonneg for .mix 13 2 2
  ⟨[(302, -1)], 0⟩,
  -- 435 root lower column 303 · Q9ProfileRows.eval_nonneg for .mix 13 3 1
  ⟨[(303, -1)], 0⟩,
  -- 436 root lower column 304 · Q9ProfileRows.eval_nonneg for .mix 13 4 1
  ⟨[(304, -1)], 0⟩,
  -- 437 root upper column 14 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 14
  ⟨[(14, 1)], 0⟩,
  -- 438 root upper column 15 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 15
  ⟨[(15, 1)], 0⟩,
  -- 439 root upper column 16 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 0
  ⟨[(16, 1)], 0⟩,
  -- 440 root upper column 17 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 1
  ⟨[(17, 1)], 0⟩,
  -- 441 root upper column 18 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 2
  ⟨[(18, 1)], 0⟩,
  -- 442 root upper column 19 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 3
  ⟨[(19, 1)], 0⟩,
  -- 443 root upper column 20 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 4
  ⟨[(20, 1)], 0⟩,
  -- 444 root upper column 22 · Q9ProfileRows.chosen_upper_mixed for .chosen true 6
  ⟨[(22, 1)], 5⟩,
  -- 445 root upper column 25 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 9
  ⟨[(25, 1)], 0⟩
]

private def node9 : Refutation 314 :=
  (.combination [
    (0, 6458274315), (1, 12916548630), (3, 1770227550), (4, 1079380503), (5, 2129857587), (6, 4305516210),
    (8, 5187089892), (9, 2884554687), (10, 105533445), (11, 105533445), (12, 105047436), (14, 106712628),
    (15, 331475154), (16, 331475154), (17, 437008599), (20, 331475154), (21, 437008599), (24, 330989145),
    (25, 436522590), (26, 118743072), (27, 25052829), (28, 330989145), (29, 436522590), (30, 118743072),
    (31, 15418356), (33, 119229081), (34, 224762526), (36, 118743072), (39, 119229081), (40, 224762526),
    (41, 118743072), (44, 105533445), (48, 105533445), (50, 130586274), (54, 105533445), (58, 15418356),
    (60, 121437810), (63, 25538838), (65, 121437810), (68, 15904365), (69, 9634473), (71, 317779518),
    (72, 212246073), (74, 317779518), (75, 212246073), (77, 273505294), (78, 167971849), (80, 43788215),
    (81, 273505294), (82, 167971849), (84, 43788215), (85, 5914408314), (86, 1990111077), (88, 132822672),
    (89, 130176021), (90, 538437195), (91, 90361071), (92, 90361071), (93, 223183743), (95, 220537092),
    (96, 495975594), (97, 90361071), (98, 90361071), (99, 223183743), (100, 562860981), (102, 501268896),
    (106, 42461601), (107, 605322582), (108, 538437195), (111, 42461601), (112, 605322582), (113, 538437195),
    (114, 39814950), (118, 302508939), (119, 568154283), (121, 501268896), (122, 342323889), (125, 342323889),
    (127, 265645344), (129, 198759957), (131, 475146561), (132, 475146561), (135, 475146561), (136, 475146561),
    (141, 132822672), (142, 132822672), (144, 5293302), (145, 265645344), (146, 265645344), (148, 580898796),
    (150, 127529370), (153, 132822672), (154, 132822672), (155, 448076124), (163, 538437195), (168, 5293302),
    (170, 538437195), (171, 2646651), (174, 2646651), (177, 535790544), (178, 2646651), (180, 2646651),
    (183, 878114433), (184, 130176021), (185, 130176021), (186, 265645344), (187, 260352042), (188, 1143759777),
    (189, 130176021), (190, 130176021), (191, 265645344), (192, 260352042), (193, 1143759777), (194, 24514994061),
    (195, 4192664430), (197, 4192664430), (199, 4194122457), (200, 4194122457), (201, 3558842265), (203, 63582378912),
    (204, 4829402649), (205, 7405785282), (206, 1841253843), (207, 32936862816), (208, 5187089892), (209, 7339847997),
    (210, 440786841), (211, 62452840401), (212, 5187089892), (213, 7339847997), (214, 1708431171), (215, 58649825289),
    (216, 5578848714), (217, 6047230986), (218, 2388579093), (219, 503915547), (221, 57154100031), (222, 5580306741),
    (223, 5914408314), (224, 2250463119), (225, 51184489248), (226, 5295392451), (227, 5648762970), (228, 2117640447),
    (229, 55982517993), (230, 6140428446), (231, 5922348267), (232, 2247816468), (233, 8778372165), (234, 1644795510),
    (235, 1426715331), (237, 2380639140), (246, 1413482076), (248, 235580346), (250, 872320716), (252, 145386786),
    (253, 872320716), (255, 145386786), (256, 1267644330), (259, 132822672), (260, 2247816468), (266, 2916054),
    (267, 2916054), (275, 25052829), (276, 9634473), (284, 1730209995), (286, 617215185), (288, 1717588422),
    (292, 1730209995), (293, 445869936), (294, 582527883), (303, 1308109743), (304, 1440932415), (305, 1442390442),
    (306, 1442390442), (307, 812403552), (309, 39814950), (310, 127529370), (311, 972018), (312, 972018),
    (313, 421576092), (315, 424492146), (317, 119715090), (318, 543235218), (319, 163503305), (321, 119715090),
    (322, 543235218), (323, 163503305), (324, 25052829), (325, 25052829), (326, 899070027), (327, 871101144),
    (328, 16390374), (329, 60178589), (330, 889435554), (331, 16390374), (332, 60178589), (333, 889435554),
    (334, 44760233), (335, 424492146), (336, 874017198), (337, 44760233), (338, 424492146), (339, 874017198),
    (342, 354679084), (343, 710513893), (346, 364313557), (347, 710513893), (353, 342323889), (354, 302508939),
    (356, 342323889), (357, 344970540), (358, 66885387), (360, 344970540), (361, 66885387), (364, 132822672),
    (372, 5293302), (377, 8270087538), (378, 4423144521), (379, 576201504), (380, 3723277596), (382, 5281938732),
    (383, 1434995715), (384, 2293789926), (385, 1146894963), (386, 13798122312), (387, 6899061156), (391, 9051819261),
    (392, 2152758105), (393, 4305516210), (395, 8727544992), (396, 4826338161), (397, 925131330), (398, 3922985655),
    (399, 5248886271), (400, 1347679440), (401, 1770227550), (403, 7182229770), (404, 3969447813), (405, 756665856),
    (406, 1270072800), (408, 3991960149), (409, 779178192), (410, 801690528), (412, 6659687244), (413, 3578269932),
    (414, 496852620), (415, 1413482076), (416, 3329843622), (417, 248426310), (421, 8475727122), (422, 4944604599),
    (423, 1413482076), (425, 5297975118), (426, 1766852595), (427, 2120223114), (428, 1060111557), (429, 10202494260),
    (430, 6527962461), (431, 2853430662), (432, 1426715331), (433, 6309882282), (434, 2635350483), (435, 2417270304),
    (436, 772474794), (437, 5706861324), (438, 4280145993), (439, 2853430662), (440, 1426715331), (441, 4062065814),
    (442, 2635350483), (443, 2417270304), (444, 772474794), (445, 3670754849), (446, 1290115709), (447, 1946636265),
    (448, 2013521652), (449, 2864045634), (450, 2864045634), (451, 3846943017), (453, 914859831)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node9_checked : check (⟨[(239, 1)], 0⟩ :: ⟨[(240, 1)], 0⟩ :: ⟨[(224, 1)], 30⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(274, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(224, 1)], 31⟩ :: rows) node9 = true :=
  by decide +kernel

private def node10 : Refutation 314 :=
  (.combination [
    (0, 75948084), (5, 510208), (6, 26864856), (8, 26864856), (9, 13432428), (14, 2066646),
    (16, 2195715), (17, 2195715), (18, 129069), (19, 1981191), (20, 2195715), (21, 2195715),
    (22, 129069), (23, 129069), (24, 2195715), (25, 2195715), (26, 129069), (27, 2913597),
    (28, 2195715), (29, 2195715), (30, 129069), (31, 2913597), (51, 172974), (52, 214524),
    (53, 890856), (55, 2066646), (56, 2066646), (57, 1852122), (58, 2784528), (60, 717882),
    (63, 717882), (65, 717882), (68, 717882), (85, 26864856), (86, 11093841), (88, 176277),
    (89, 3262848), (90, 1509990), (91, 585729), (92, 585729), (93, 352554), (94, 2464866),
    (95, 1809756), (96, 3019980), (97, 585729), (98, 585729), (99, 352554), (100, 4274622),
    (102, 2095719), (103, 409452), (104, 409452), (107, 4274622), (108, 3019980), (109, 409452),
    (110, 409452), (112, 4274622), (113, 3019980), (114, 426045), (117, 426045), (119, 352554),
    (120, 2251074), (121, 1083945), (122, 426045), (125, 426045), (127, 352554), (128, 2251074),
    (129, 1083945), (131, 602322), (132, 602322), (134, 2251074), (135, 602322), (136, 602322),
    (139, 2251074), (140, 924261), (143, 924261), (145, 352554), (146, 2338587), (149, 924261),
    (153, 352554), (154, 2338587), (156, 1100538), (159, 1100538), (164, 1100538), (167, 1100538),
    (176, 4187109), (177, 1936035), (181, 3262848), (183, 1936035), (184, 2162310), (185, 2162310),
    (186, 2338587), (187, 6525696), (188, 4274622), (189, 2162310), (190, 2162310), (191, 2338587),
    (192, 6525696), (193, 4274622), (194, 118825206), (195, 19761435), (196, 258138), (197, 19761435),
    (198, 258138), (199, 20019573), (200, 20019573), (201, 13561497), (203, 285957243), (204, 26864856),
    (205, 29579490), (206, 11751741), (207, 258184719), (208, 26864856), (209, 28671822), (211, 292148370),
    (212, 28284615), (213, 28671822), (214, 13561497), (215, 323164767), (216, 26345934), (217, 32328780),
    (218, 12508167), (219, 18857952), (221, 311135647), (222, 29146054), (223, 30166470), (224, 14317923),
    (225, 311008095), (226, 29018502), (227, 30166470), (228, 14317923), (229, 282080988), (230, 26864856),
    (231, 26864856), (232, 13432428), (233, 263107845), (234, 25057890), (235, 25057890), (236, 12528945),
    (237, 14783616), (238, 2797155), (239, 16677288), (242, 1548828), (243, 258138), (260, 903483),
    (261, 258138), (265, 13303359), (275, 41550), (286, 1893672), (288, 1809756), (290, 13561497),
    (293, 5318046), (294, 765312), (295, 765312), (299, 1419759), (300, 127552), (301, 4148343),
    (302, 4148343), (303, 4917471), (304, 4917471), (305, 5093748), (306, 5093748), (308, 3309027),
    (310, 924261), (313, 4262361), (315, 4262361), (318, 4262361), (322, 4262361), (324, 1893672),
    (325, 1893672), (326, 2022741), (327, 129069), (328, 932406), (329, 2784528), (330, 2913597),
    (331, 2784528), (332, 2784528), (333, 2913597), (335, 2281170), (338, 4133292), (342, 1348764),
    (346, 1348764), (358, 1254642), (361, 1254642), (362, 924261), (369, 924261), (371, 1986033),
    (374, 1986033), (377, 36948978), (378, 20930985), (379, 4912992), (380, 6076008), (382, 21835863),
    (383, 5817870), (384, 6722748), (385, 3361374), (386, 80594568), (387, 65484243), (388, 50373918),
    (390, 47276262), (391, 53729712), (392, 38619387), (393, 26864856), (395, 31769478), (396, 16659153),
    (397, 1548828), (399, 17046360), (400, 1936035), (401, 2323242), (402, 1161621), (403, 29005134),
    (404, 14502567), (406, 13959738), (407, 6647292), (408, 15167367), (409, 664800), (410, 1329600),
    (412, 30166470), (413, 15083235), (415, 1530624), (416, 15338339), (417, 255104), (418, 510208),
    (421, 30166470), (422, 15083235), (424, 1530624), (425, 15465891), (426, 382656), (427, 765312),
    (428, 382656), (429, 26864856), (430, 13432428), (433, 13432428), (437, 25057890), (438, 12528945),
    (441, 12528945), (445, 6486930), (446, 8380602), (447, 10314804), (448, 9104580), (449, 12911529),
    (450, 12911529), (451, 16017993), (453, 11663862)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node10_checked : check (⟨[(239, -1)], -1⟩ :: ⟨[(240, 1)], 0⟩ :: ⟨[(224, 1)], 30⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(274, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(224, 1)], 31⟩ :: rows) node10 = true :=
  by decide +kernel

private def node8 : Refutation 314 :=
  .split 239 0 node9 node10

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node8_checked : check (⟨[(240, 1)], 0⟩ :: ⟨[(224, 1)], 30⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(274, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(224, 1)], 31⟩ :: rows) node8 = true :=
  Bool.and_eq_true_iff.mpr ⟨node9_checked, node10_checked⟩

private def node11 : Refutation 314 :=
  (.combination [
    (0, 1664859045), (2, 33468840), (4, 4945936), (5, 33468840), (7, 323005344), (8, 143716908),
    (13, 25408224), (15, 26459568), (16, 26459568), (17, 1051344), (18, 17524284), (19, 26459568),
    (20, 26459568), (21, 1051344), (23, 26459568), (24, 26459568), (25, 1051344), (26, 30986220),
    (27, 26459568), (28, 26459568), (29, 1051344), (30, 30986220), (50, 8207004), (51, 8935284),
    (52, 12733656), (54, 26459568), (55, 26459568), (56, 17524284), (57, 30986220), (58, 1051344),
    (59, 4526652), (62, 4526652), (64, 4526652), (67, 4526652), (84, 302087319), (85, 139810653),
    (88, 36126804), (89, 12937812), (93, 36126804), (95, 28146591), (99, 36126804), (101, 12937812),
    (106, 36126804), (107, 28146591), (111, 36126804), (112, 28146591), (119, 36126804), (120, 20918025),
    (127, 36126804), (128, 20918025), (133, 36126804), (138, 36126804), (139, 15208779), (142, 15208779),
    (145, 28898238), (148, 12937812), (151, 2270967), (152, 2270967), (153, 31169205), (155, 15208779),
    (158, 15208779), (163, 15208779), (166, 15208779), (170, 7980213), (173, 7980213), (175, 43355370),
    (176, 4957599), (177, 7980213), (179, 7980213), (180, 28146591), (182, 4957599), (183, 20918025),
    (184, 20918025), (185, 28898238), (186, 72253608), (187, 33855837), (188, 20918025), (189, 20918025),
    (190, 28898238), (191, 72253608), (192, 33855837), (193, 1374758532), (194, 202564584), (195, 20531028),
    (196, 202564584), (197, 20531028), (198, 223095612), (199, 223095612), (200, 144768252), (202, 3240946332),
    (203, 323005344), (204, 323005344), (205, 144768252), (206, 3207477492), (207, 323005344), (208, 323005344),
    (209, 144768252), (210, 3211661097), (211, 323005344), (212, 302087319), (213, 144768252), (214, 3682261506),
    (215, 298384332), (216, 376611894), (217, 137539686), (218, 204579660), (220, 3596588092), (221, 337821784),
    (222, 347713656), (223, 166437924), (224, 3595351608), (225, 336585300), (226, 347713656), (227, 166437924),
    (228, 3236083866), (229, 323005344), (230, 327604974), (231, 143716908), (232, 2855133954), (233, 285973440),
    (234, 288996054), (235, 126252300), (236, 165796212), (237, 36768516), (238, 184048776), (239, 123186168),
    (240, 20531028), (243, 1069422552), (244, 178237092), (246, 12090456), (247, 2015076), (259, 18515952),
    (263, 20531028), (271, 8367210), (274, 728280), (285, 18252564), (288, 14449119), (290, 14449119),
    (292, 66575082), (293, 7418904), (294, 7418904), (295, 525672), (296, 525672), (299, 1236484),
    (300, 58847820), (301, 58847820), (302, 47158155), (303, 47158155), (304, 47158155), (305, 47158155),
    (307, 42200556), (309, 12937812), (312, 51867792), (314, 51867792), (317, 51867792), (321, 51867792),
    (323, 18252564), (324, 17201220), (325, 18252564), (327, 13461936), (328, 29934876), (329, 30986220),
    (330, 30986220), (331, 29934876), (332, 30986220), (334, 34343508), (337, 51867792), (341, 20881572),
    (345, 20881572), (357, 7980213), (360, 7980213), (361, 15208779), (362, 2270967), (367, 2270967),
    (368, 15208779), (369, 2270967), (370, 28898238), (373, 28898238), (376, 423411864), (377, 245174772),
    (378, 66937680), (379, 33468840), (381, 245174772), (382, 66937680), (383, 66937680), (384, 33468840),
    (385, 389943024), (386, 211705932), (387, 33468840), (390, 211705932), (391, 33468840), (392, 33468840),
    (394, 339739764), (395, 182420697), (396, 25101630), (397, 12550815), (398, 169869882), (399, 12550815),
    (402, 344994252), (403, 172497126), (405, 164767806), (406, 63235284), (407, 184149606), (408, 11652480),
    (409, 23304960), (411, 347713656), (412, 173856828), (414, 14837808), (415, 176329796), (416, 2472968),
    (417, 4945936), (420, 347713656), (421, 173856828), (423, 14837808), (424, 177566280), (425, 3709452),
    (426, 7418904), (427, 3709452), (428, 429719928), (429, 245831862), (430, 61943796), (431, 21772638),
    (432, 250431492), (433, 66543426), (434, 71143056), (435, 35571528), (436, 386379960), (437, 223636206),
    (438, 60892452), (439, 24400998), (440, 226658820), (441, 63915066), (442, 66937680), (443, 33468840),
    (444, 83672100), (445, 101924664), (446, 122734074), (447, 94587483), (448, 143265102), (449, 143265102),
    (450, 178237092), (451, 22429332), (452, 135000330)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node11_checked : check (⟨[(240, -1)], -1⟩ :: ⟨[(224, 1)], 30⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(274, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(224, 1)], 31⟩ :: rows) node11 = true :=
  by decide +kernel

private def node7 : Refutation 314 :=
  .split 240 0 node8 node11

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node7_checked : check (⟨[(224, 1)], 30⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(274, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(224, 1)], 31⟩ :: rows) node7 = true :=
  Bool.and_eq_true_iff.mpr ⟨node8_checked, node11_checked⟩

private def node12 : Refutation 314 :=
  (.combination [
    (0, 1632571698), (1, 1997370018), (2, 1731858417), (3, 3415232358), (4, 2021612256), (6, 2034555396),
    (7, 757731879), (8, 40946823), (9, 32866077), (11, 40403730), (12, 235427820), (13, 178862598),
    (14, 276374643), (15, 301159974), (17, 16161492), (18, 268293897), (19, 309240720), (22, 195024090),
    (23, 235970913), (24, 24054309), (25, 16161492), (26, 186943344), (27, 227890167), (28, 24054309),
    (32, 40946823), (34, 24054309), (35, 16161492), (36, 32135055), (38, 32866077), (40, 105404862),
    (43, 64458039), (44, 97324116), (47, 72538785), (49, 40403730), (50, 81350553), (53, 48484476),
    (54, 89431299), (57, 16161492), (58, 24785331), (63, 32866077), (65, 8080746), (69, 235970913),
    (70, 195024090), (72, 227890167), (73, 203104836), (75, 155162252), (76, 114215429), (79, 155162252),
    (80, 114215429), (82, 7538854), (83, 1526203023), (84, 415085592), (86, 250506729), (87, 202316868),
    (88, 250506729), (89, 202316868), (90, 202316868), (91, 452823597), (93, 404633736), (94, 404633736),
    (95, 202316868), (96, 202316868), (97, 452823597), (98, 404633736), (100, 452823597), (103, 41981772),
    (104, 6208089), (105, 452823597), (106, 452823597), (109, 48189861), (110, 452823597), (111, 452823597),
    (117, 501013458), (119, 501013458), (125, 501013458), (127, 501013458), (129, 250506729), (130, 250506729),
    (133, 250506729), (134, 250506729), (139, 48189861), (140, 48189861), (142, 48189861), (143, 501013458),
    (144, 501013458), (146, 96379722), (151, 452823597), (152, 452823597), (153, 48189861), (154, 202316868),
    (157, 202316868), (161, 48189861), (162, 202316868), (165, 202316868), (166, 48189861), (168, 48189861),
    (169, 250506729), (172, 250506729), (176, 250506729), (178, 250506729), (184, 501013458), (185, 404633736),
    (186, 501013458), (189, 501013458), (190, 404633736), (191, 501013458), (192, 6527196171), (193, 1124624007),
    (195, 1229673705), (197, 1449483126), (198, 1441402380), (199, 551414622), (201, 19687288284), (202, 2130960561),
    (203, 2528229939), (204, 415085592), (205, 10035014508), (206, 2021612256), (207, 1948565484), (209, 16073187264),
    (210, 2375012220), (211, 2277723210), (212, 164578863), (213, 20168971452), (214, 1987784880), (215, 2383660356),
    (216, 559655175), (217, 602568426), (218, 322930569), (219, 16421456457), (220, 2157395865), (221, 2133153627),
    (222, 212768724), (223, 12602777877), (224, 1932100065), (225, 1932100065), (226, 112241943), (227, 12156137829),
    (228, 2413310409), (229, 1948565484), (231, 15636536190), (232, 2766710373), (233, 2277723210), (234, 164578863),
    (235, 85927866), (237, 314558811), (242, 1729425168), (243, 288237528), (248, 1858979700), (250, 309829950),
    (251, 1907464176), (253, 317910696), (255, 164578863), (256, 164578863), (257, 100526781), (260, 16161492),
    (261, 16161492), (264, 536587794), (265, 439618842), (266, 24054309), (269, 16161492), (272, 24813558),
    (273, 24813558), (274, 16161492), (278, 16161492), (279, 16161492), (280, 24242238), (282, 447887517),
    (284, 569205393), (285, 123474561), (286, 393135900), (290, 276116409), (291, 408662739), (292, 561124647),
    (302, 111257787), (303, 533384076), (304, 525303330), (305, 60853020), (306, 61736865), (309, 146539614),
    (310, 146539614), (312, 40215801), (313, 576803595), (314, 7892817), (315, 186755415), (316, 576803595),
    (317, 170052031), (319, 170593923), (320, 560642103), (321, 161971285), (322, 16161492), (324, 439618842),
    (326, 146539614), (327, 145997722), (328, 439618842), (329, 162701106), (330, 154078468), (331, 439618842),
    (332, 162159214), (333, 552749286), (334, 455780334), (335, 154078468), (336, 552749286), (337, 439618842),
    (338, 8080746), (339, 541892), (340, 390590072), (341, 269566811), (342, 8080746), (344, 398670818),
    (345, 261486065), (355, 48189861), (358, 48189861), (362, 48189861), (370, 96379722), (373, 48189861),
    (375, 5263590804), (376, 3543582357), (377, 1823573910), (378, 1698058755), (380, 3547715835), (381, 1827707388),
    (382, 1831840866), (383, 531051489), (384, 6064836768), (385, 4116271284), (386, 2167705800), (387, 219140316),
    (389, 4043224512), (390, 2094659028), (391, 2021612256), (393, 6466721208), (394, 4629693270), (395, 2792665332),
    (396, 1948565484), (397, 4256287851), (398, 2419259913), (399, 2045854494), (401, 3724733940), (402, 2309391498),
    (403, 894049056), (404, 1264350006), (406, 2296604235), (407, 881261793), (408, 868474530), (410, 3889254282),
    (411, 2529994026), (412, 1170733770), (413, 1707616179), (414, 1944627141), (415, 585366885), (419, 7054948602),
    (420, 5235090480), (421, 3415232358), (422, 1707616179), (423, 5235090480), (424, 3415232358), (425, 3415232358),
    (426, 1707616179), (427, 7794261936), (428, 5845696452), (429, 3897130968), (430, 1948565484), (431, 5380951527),
    (432, 3432386043), (433, 2967641118), (434, 554330709), (435, 8123419662), (436, 6010275315), (437, 3897130968),
    (438, 1948565484), (439, 5521288152), (440, 3408143805), (441, 2919156642), (442, 481603995), (443, 1755798834),
    (444, 1991968633), (445, 199262148), (446, 94212450), (447, 1024348863), (448, 990447837), (449, 1318499865),
    (451, 982367091)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node12_checked : check (⟨[(224, -1)], -31⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(274, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(224, 1)], 31⟩ :: rows) node12 = true :=
  by decide +kernel

private def node6 : Refutation 314 :=
  .split 224 30 node7 node12

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node6_checked : check (⟨[(255, 1)], 0⟩ :: ⟨[(274, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(224, 1)], 31⟩ :: rows) node6 = true :=
  Bool.and_eq_true_iff.mpr ⟨node7_checked, node12_checked⟩

private def node13 : Refutation 314 :=
  (.combination [
    (0, 355989), (2, 5712), (3, 27834), (5, 44616), (6, 21738), (7, 1054),
    (8, 1054), (9, 1054), (11, 3286), (13, 3286), (14, 4340), (17, 3286),
    (18, 4340), (21, 3286), (22, 4340), (25, 3286), (26, 4340), (29, 1054),
    (35, 1054), (39, 1054), (43, 1054), (48, 2232), (49, 3286), (52, 2232),
    (53, 3286), (58, 2232), (59, 3286), (63, 2232), (64, 3286), (68, 2108),
    (69, 1054), (71, 2108), (72, 1054), (74, 2108), (75, 1054), (78, 2108),
    (79, 1054), (82, 47208), (83, 16866), (85, 570), (86, 1758), (87, 8604),
    (88, 570), (89, 570), (90, 1140), (92, 8388), (93, 9006), (94, 570),
    (95, 570), (96, 1140), (97, 10362), (99, 9174), (104, 9792), (105, 9792),
    (109, 9792), (110, 9792), (111, 6060), (114, 6060), (115, 1974), (116, 2544),
    (118, 2544), (119, 8034), (122, 8034), (124, 570), (127, 570), (128, 8034),
    (129, 8034), (132, 8034), (133, 8034), (134, 570), (138, 168), (139, 168),
    (141, 168), (142, 1926), (143, 1926), (145, 8202), (150, 1758), (151, 1758),
    (152, 8034), (153, 1188), (156, 1188), (160, 7416), (161, 1188), (164, 1188),
    (167, 7416), (173, 1590), (174, 14664), (178, 1758), (179, 3732), (180, 12906),
    (181, 570), (182, 570), (183, 1140), (184, 3516), (185, 17208), (186, 570),
    (187, 570), (188, 1140), (189, 3516), (190, 17208), (191, 203154), (192, 34758),
    (194, 30542), (195, 2108), (196, 34758), (197, 34758), (198, 4259), (200, 506412),
    (201, 47778), (202, 71880), (203, 5670), (204, 268596), (205, 27834), (206, 51366),
    (208, 514575), (209, 65427), (210, 71880), (211, 9972), (212, 524520), (213, 37920),
    (214, 50556), (215, 18960), (216, 27380), (217, 4216), (218, 470274), (219, 39348),
    (220, 50772), (221, 16818), (222, 468846), (223, 37920), (224, 50772), (225, 16818),
    (226, 291387), (227, 35926), (228, 32194), (229, 10499), (230, 472824), (231, 50940),
    (232, 50940), (233, 18576), (234, 922), (235, 175), (236, 18576), (241, 51366),
    (242, 8561), (247, 14928), (249, 2488), (251, 124272), (252, 20712), (254, 7507),
    (255, 9972), (264, 2108), (268, 5883), (270, 5883), (279, 570), (280, 6210),
    (283, 6210), (285, 16068), (287, 11766), (290, 12636), (291, 8568), (292, 8568),
    (297, 1428), (300, 7980), (301, 6040), (302, 9336), (303, 9336), (305, 3630),
    (310, 8680), (312, 8680), (315, 8680), (319, 8680), (323, 2108), (327, 2108),
    (330, 2108), (332, 8680), (333, 2108), (335, 8680), (336, 2108), (339, 8680),
    (340, 2108), (343, 8680), (344, 2108), (349, 4872), (350, 1974), (351, 6846),
    (353, 1404), (354, 6276), (357, 6276), (361, 168), (364, 786), (366, 618),
    (374, 157092), (375, 106950), (376, 56808), (377, 60540), (379, 114984), (380, 64842),
    (381, 72876), (382, 36438), (383, 83502), (384, 43902), (385, 4302), (388, 55668),
    (389, 16068), (390, 27834), (392, 227688), (393, 165780), (394, 103872), (395, 51936),
    (396, 172233), (397, 110325), (398, 116778), (399, 71295), (400, 37920), (401, 18960),
    (403, 37908), (404, 25272), (405, 18960), (409, 50772), (410, 25386), (412, 17136),
    (413, 28242), (414, 2856), (415, 5712), (418, 50772), (419, 25386), (421, 17136),
    (422, 29670), (423, 4284), (424, 8568), (425, 4284), (426, 65782), (427, 44087),
    (428, 22392), (429, 11196), (430, 40355), (431, 18660), (432, 14928), (434, 92304),
    (435, 59940), (436, 27576), (437, 13788), (438, 59940), (439, 27576), (440, 27576),
    (441, 13788), (442, 14710), (443, 32364), (444, 19746), (445, 21102), (446, 32034),
    (447, 32034), (448, 33233), (450, 14912)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node13_checked : check (⟨[(255, -1)], -1⟩ :: ⟨[(274, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(224, 1)], 31⟩ :: rows) node13 = true :=
  by decide +kernel

private def node5 : Refutation 314 :=
  .split 255 0 node6 node13

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node5_checked : check (⟨[(274, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(224, 1)], 31⟩ :: rows) node5 = true :=
  Bool.and_eq_true_iff.mpr ⟨node6_checked, node13_checked⟩

private def node14 : Refutation 314 :=
  (.combination [
    (0, 4386426), (2, 119898), (3, 21867), (4, 871992), (5, 445644), (6, 30636),
    (7, 30636), (8, 20424), (11, 65952), (12, 65952), (13, 96588), (16, 65952),
    (17, 96588), (20, 55740), (21, 86376), (24, 55740), (25, 86376), (29, 35316),
    (30, 65952), (35, 35316), (36, 65952), (39, 25104), (40, 55740), (43, 25104),
    (44, 55740), (46, 30636), (50, 30636), (56, 40848), (59, 10212), (61, 40848),
    (64, 10212), (67, 61272), (68, 30636), (70, 61272), (71, 30636), (73, 53699),
    (74, 23063), (77, 53699), (78, 23063), (81, 968724), (82, 308298), (84, 22719),
    (85, 221214), (86, 38064), (87, 22719), (88, 22719), (89, 45438), (91, 236559),
    (92, 281997), (93, 22719), (94, 22719), (95, 45438), (96, 225603), (98, 205434),
    (103, 236559), (104, 236559), (108, 236559), (109, 236559), (111, 7374), (112, 7374),
    (115, 45438), (116, 205869), (117, 45438), (119, 18330), (120, 18330), (122, 10956),
    (123, 56394), (124, 216825), (125, 56394), (127, 15345), (128, 15345), (130, 205869),
    (131, 15345), (132, 15345), (135, 205869), (136, 221214), (139, 221214), (145, 144651),
    (147, 144651), (148, 76563), (149, 76563), (150, 76563), (152, 198495), (155, 198495),
    (156, 45438), (160, 198495), (163, 198495), (171, 87084), (172, 355344), (173, 30690),
    (177, 365865), (179, 19734), (180, 22719), (181, 22719), (182, 45438), (183, 442428),
    (184, 76128), (185, 22719), (186, 22719), (187, 45438), (188, 442428), (189, 76128),
    (190, 4113063), (191, 674136), (193, 674136), (195, 704772), (196, 704772), (197, 582228),
    (198, 61272), (199, 10648242), (200, 766044), (201, 1026522), (202, 383022), (203, 9412101),
    (204, 796680), (205, 1014759), (206, 338391), (207, 9352152), (208, 796680), (209, 1014759),
    (210, 338391), (211, 10462662), (212, 963900), (213, 1632366), (215, 108675), (217, 10439940),
    (218, 994536), (219, 1609647), (221, 10271961), (222, 994536), (223, 1564209), (224, 155241),
    (225, 9518472), (226, 1055808), (227, 1055808), (228, 353736), (229, 2006703), (230, 381870),
    (231, 294786), (232, 16767), (233, 376455), (235, 39486), (242, 720090), (244, 120015),
    (249, 348336), (251, 58056), (256, 336969), (262, 61272), (263, 61272), (273, 155241),
    (279, 415008), (280, 109104), (283, 129087), (284, 260478), (286, 165369), (288, 145386),
    (289, 445644), (291, 259767), (299, 91812), (300, 80856), (301, 145167), (302, 145167),
    (303, 34875), (307, 20424), (308, 20424), (311, 61272), (313, 20424), (314, 61272),
    (315, 17785), (317, 20424), (318, 61272), (319, 17785), (322, 193176), (323, 131904),
    (324, 20424), (325, 17785), (326, 193176), (327, 20424), (328, 17785), (329, 193176),
    (330, 17785), (331, 61272), (332, 193176), (333, 17785), (334, 61272), (335, 193176),
    (337, 2639), (338, 43487), (339, 175391), (341, 2639), (342, 43487), (343, 175391),
    (347, 10956), (355, 10956), (358, 76563), (359, 205869), (361, 129306), (364, 160431),
    (365, 31125), (366, 160431), (373, 766044), (374, 383022), (376, 781434), (377, 520956),
    (378, 383022), (382, 1036476), (383, 525477), (384, 14478), (385, 337977), (387, 578187),
    (388, 67188), (389, 119898), (391, 1156374), (392, 625392), (393, 94410), (394, 337977),
    (395, 698085), (396, 167103), (397, 239796), (398, 119898), (399, 3855600), (400, 2668878),
    (401, 1482156), (402, 1632366), (404, 2891700), (405, 1704978), (406, 1927800), (407, 963900),
    (408, 6438588), (409, 4828941), (410, 3219294), (411, 1609647), (412, 5599293), (413, 3989646),
    (414, 4759998), (416, 3391890), (417, 3046698), (418, 1897497), (419, 748296), (420, 533637),
    (421, 2207403), (422, 1058202), (423, 1368108), (424, 684054), (425, 2100816), (426, 1398744),
    (427, 696672), (428, 348336), (429, 1398744), (430, 696672), (431, 696672), (432, 348336),
    (433, 1078542), (434, 800523), (435, 522504), (436, 261252), (437, 713439), (438, 435420),
    (439, 348336), (441, 656634), (442, 319665), (443, 508428), (444, 452034), (445, 737070),
    (446, 737070), (447, 332706), (449, 849753)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node14_checked : check (⟨[(274, -1)], -1⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(224, 1)], 31⟩ :: rows) node14 = true :=
  by decide +kernel

private def node4 : Refutation 314 :=
  .split 274 0 node5 node14

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node4_checked : check (⟨[(275, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(224, 1)], 31⟩ :: rows) node4 = true :=
  Bool.and_eq_true_iff.mpr ⟨node5_checked, node14_checked⟩

private def node15 : Refutation 314 :=
  (.combination [
    (0, 68756412), (1, 885420), (3, 6832416), (4, 4287423), (5, 214293), (6, 214293),
    (7, 214293), (9, 93270), (10, 317019), (11, 317019), (12, 531312), (15, 317019),
    (16, 531312), (19, 317019), (20, 531312), (21, 9456), (23, 317019), (24, 531312),
    (25, 9456), (28, 9456), (29, 223749), (31, 9456), (35, 223749), (39, 214293),
    (43, 214293), (45, 214293), (49, 214293), (55, 214293), (59, 9456), (60, 214293),
    (66, 521856), (67, 307563), (68, 9456), (69, 521856), (70, 307563), (72, 531312),
    (73, 317019), (76, 465980), (77, 251687), (78, 65332), (79, 55876), (80, 7977990),
    (81, 2835204), (82, 59028), (83, 114330), (84, 1572615), (85, 381780), (86, 110043),
    (87, 110043), (88, 224373), (90, 1682658), (91, 1881624), (92, 51015), (93, 51015),
    (94, 165345), (95, 1658694), (97, 1104042), (101, 4287), (102, 1781037), (103, 1781037),
    (106, 63315), (107, 1722009), (108, 1722009), (114, 322752), (115, 1462572), (116, 322752),
    (117, 35064), (120, 35064), (122, 228660), (123, 1486536), (124, 346716), (126, 208422),
    (127, 208422), (129, 1364193), (130, 149394), (131, 149394), (134, 1423221), (135, 1389801),
    (138, 1389801), (140, 123786), (142, 123786), (144, 671247), (146, 671247), (147, 659526),
    (148, 783312), (149, 901368), (151, 1399257), (154, 1399257), (155, 104874), (159, 1340229),
    (162, 1340229), (167, 59028), (168, 59028), (170, 597078), (171, 2424366), (172, 440808),
    (174, 118056), (176, 2361918), (178, 534900), (179, 173358), (180, 173358), (181, 228660),
    (182, 3145230), (183, 763560), (184, 232386), (185, 232386), (186, 346716), (187, 3145230),
    (188, 763560), (189, 34449279), (190, 4651107), (191, 615126), (192, 5881359), (194, 5881359),
    (195, 5881359), (196, 3728418), (197, 1230252), (198, 86975868), (199, 6832416), (200, 8658558),
    (201, 3264912), (202, 80594568), (203, 6832416), (204, 8603256), (205, 2973498), (206, 80506026),
    (207, 6832416), (208, 8426172), (209, 3150582), (210, 88234461), (211, 7475295), (212, 12271179),
    (213, 1090167), (214, 1787463), (216, 88679577), (217, 11232435), (218, 12280635), (219, 1782663),
    (220, 87961959), (221, 7475295), (222, 11998677), (223, 1959747), (224, 80670510), (225, 8397984),
    (226, 8397984), (227, 3364734), (228, 24071886), (229, 3398064), (230, 2978070), (231, 681960),
    (232, 3355278), (234, 1032402), (241, 4127472), (243, 687912), (244, 20730312), (247, 3455052),
    (248, 2034144), (250, 339024), (255, 2499960), (261, 615126), (263, 9456), (271, 1252380),
    (273, 1252380), (279, 647586), (280, 182814), (282, 726672), (283, 1674846), (285, 1328130),
    (287, 1062504), (288, 3197256), (290, 2327676), (293, 118056), (298, 634041), (299, 1343259),
    (300, 1457589), (301, 1457589), (309, 9456), (310, 624582), (311, 9456), (312, 9456),
    (313, 624582), (316, 9456), (317, 624582), (318, 65332), (321, 1062624), (322, 1062624),
    (325, 1062624), (327, 55876), (328, 1062624), (330, 615126), (331, 1062624), (332, 55876),
    (333, 615126), (334, 1062624), (335, 65332), (336, 9456), (337, 624582), (338, 1062624),
    (341, 559250), (342, 997292), (343, 118056), (344, 59028), (345, 59028), (346, 23964),
    (348, 94092), (350, 118056), (351, 94092), (357, 777582), (358, 1118064), (360, 340482),
    (361, 118056), (363, 1017477), (364, 554652), (365, 958449), (371, 118056), (372, 7437600),
    (373, 3718800), (375, 4570650), (376, 2441916), (377, 3870096), (378, 151296), (379, 302592),
    (381, 8603256), (382, 4301628), (384, 2656260), (386, 4744338), (387, 442710), (388, 885420),
    (390, 8426172), (391, 4213086), (393, 2125008), (394, 4744338), (395, 531252), (396, 1062504),
    (397, 531252), (398, 23360178), (399, 15376422), (400, 7392666), (401, 10090845), (403, 16975050),
    (404, 8991294), (405, 10589922), (406, 5294961), (407, 38426562), (408, 27928590), (409, 17430618),
    (410, 8715309), (411, 28976790), (412, 18478818), (413, 19527018), (414, 11859909), (416, 18142698),
    (417, 10431444), (418, 2720190), (419, 3951711), (420, 12627150), (421, 4915896), (422, 7111602),
    (423, 3555801), (424, 13403532), (425, 8370282), (426, 3337032), (427, 1668516), (428, 8370282),
    (429, 3337032), (430, 3337032), (431, 1668516), (432, 7466352), (433, 5170242), (434, 2874132),
    (435, 1259982), (436, 4750248), (437, 2454138), (438, 2034144), (440, 5071074), (441, 2319242),
    (442, 3648126), (443, 3602280), (444, 5658705), (445, 5540649), (446, 2434572), (448, 5548554)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node15_checked : check (⟨[(275, -1)], -1⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(224, 1)], 31⟩ :: rows) node15 = true :=
  by decide +kernel

private def node3 : Refutation 314 :=
  .split 275 0 node4 node15

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node3_checked : check (⟨[(245, 1)], 0⟩ :: ⟨[(224, 1)], 31⟩ :: rows) node3 = true :=
  Bool.and_eq_true_iff.mpr ⟨node4_checked, node15_checked⟩

private def node16 : Refutation 314 :=
  (.combination [
    (0, 1367582), (1, 13550), (2, 133344), (3, 66672), (9, 11112), (10, 11112),
    (11, 11112), (14, 11112), (15, 11112), (16, 3612), (18, 11112), (19, 11112),
    (22, 11112), (23, 11112), (24, 3612), (27, 11112), (28, 11112), (29, 3612),
    (33, 7500), (34, 7500), (37, 7500), (38, 11112), (41, 7500), (42, 7500),
    (53, 216), (58, 3396), (64, 3612), (65, 216), (67, 3180), (69, 216),
    (70, 3612), (71, 3396), (72, 3396), (73, 216), (75, 3612), (76, 3612),
    (79, 130824), (80, 63060), (82, 480), (83, 3066), (84, 17288), (87, 480),
    (89, 3066), (90, 17015), (93, 480), (94, 20834), (95, 17015), (100, 480),
    (101, 21314), (102, 17015), (105, 480), (106, 21314), (107, 17015), (108, 3066),
    (112, 14702), (113, 15662), (115, 14702), (116, 17768), (119, 17768), (121, 960),
    (125, 18248), (126, 18248), (129, 18248), (130, 18248), (135, 273), (136, 273),
    (139, 480), (140, 2859), (141, 960), (142, 17561), (144, 273), (147, 207),
    (148, 3546), (149, 17288), (151, 273), (152, 273), (155, 480), (156, 3339),
    (157, 17561), (159, 273), (160, 273), (162, 480), (163, 3339), (164, 17561),
    (165, 480), (168, 480), (170, 2313), (171, 16808), (172, 480), (174, 480),
    (175, 2313), (177, 34576), (180, 960), (181, 2793), (182, 35536), (185, 960),
    (186, 2793), (187, 35536), (188, 602486), (189, 100008), (191, 92784), (192, 3612),
    (193, 100008), (194, 100008), (195, 100008), (197, 1606872), (198, 110844), (199, 185088),
    (200, 44332), (201, 1506750), (202, 184242), (203, 185568), (204, 43852), (205, 1581474),
    (206, 112170), (207, 185568), (208, 43852), (209, 1400112), (210, 133344), (211, 133344),
    (212, 66672), (213, 3612), (215, 1400112), (216, 133344), (217, 133344), (218, 66672),
    (219, 1390032), (220, 132384), (221, 132384), (222, 66192), (223, 1367172), (224, 133992),
    (225, 132264), (226, 63540), (227, 44352), (228, 8832), (229, 7104), (231, 63060),
    (245, 390384), (246, 65064), (247, 6264), (249, 1044), (253, 480), (254, 62580),
    (261, 3612), (263, 24466), (264, 28078), (273, 216), (274, 216), (276, 2700),
    (279, 3660), (282, 52064), (286, 48932), (293, 1326), (297, 18907), (298, 15568),
    (299, 18907), (300, 18907), (301, 17074), (303, 3066), (304, 273), (308, 3612),
    (309, 3612), (310, 3396), (311, 3612), (312, 3612), (313, 216), (314, 3612),
    (316, 3612), (320, 22224), (321, 18612), (324, 22224), (327, 22224), (329, 216),
    (330, 22440), (333, 18612), (335, 3396), (336, 3396), (337, 25620), (338, 216),
    (339, 3396), (340, 3612), (341, 22224), (347, 17768), (348, 14702), (350, 17768),
    (351, 15182), (352, 960), (354, 15182), (355, 960), (358, 273), (371, 177384),
    (372, 88692), (374, 111832), (375, 15408), (376, 110872), (377, 22180), (378, 44360),
    (379, 22180), (380, 479160), (381, 337444), (382, 195728), (383, 97864), (385, 338770),
    (386, 197054), (387, 198380), (388, 101842), (389, 185568), (390, 92784), (392, 97864),
    (393, 117250), (394, 24466), (395, 48932), (396, 24466), (397, 133344), (398, 66672),
    (402, 66672), (406, 133344), (407, 66672), (410, 66672), (415, 132384), (416, 66192),
    (419, 66192), (423, 147816), (424, 79092), (425, 10368), (426, 5184), (427, 77364),
    (428, 8640), (429, 6912), (431, 28416), (432, 21312), (433, 14208), (434, 7104),
    (435, 19584), (436, 12480), (437, 10752), (438, 1920), (439, 80688), (440, 18060),
    (441, 47831), (442, 68665), (443, 69145), (444, 69145), (445, 85080), (447, 4845)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node16_checked : check (⟨[(245, -1)], -1⟩ :: ⟨[(224, 1)], 31⟩ :: rows) node16 = true :=
  by decide +kernel

private def node2 : Refutation 314 :=
  .split 245 0 node3 node16

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node2_checked : check (⟨[(224, 1)], 31⟩ :: rows) node2 = true :=
  Bool.and_eq_true_iff.mpr ⟨node3_checked, node16_checked⟩

private def node17 : Refutation 314 :=
  (.combination [
    (0, 1821), (1, 7260), (2, 4740), (3, 168), (4, 168), (7, 336),
    (8, 336), (9, 504), (10, 672), (13, 504), (14, 672), (17, 336),
    (18, 504), (21, 336), (22, 504), (27, 168), (33, 168), (35, 168),
    (39, 168), (45, 168), (49, 168), (53, 168), (58, 168), (64, 504),
    (65, 336), (67, 504), (68, 336), (70, 383), (71, 215), (74, 383),
    (75, 215), (78, 7764), (79, 3456), (81, 429), (82, 213), (83, 213),
    (86, 429), (88, 213), (89, 465), (92, 429), (93, 465), (95, 213),
    (99, 429), (100, 213), (101, 213), (104, 429), (105, 213), (106, 213),
    (107, 213), (111, 39), (112, 216), (114, 216), (115, 252), (118, 252),
    (120, 177), (122, 177), (126, 429), (127, 213), (131, 681), (132, 213),
    (133, 252), (136, 252), (138, 177), (139, 177), (142, 213), (145, 39),
    (146, 216), (147, 216), (154, 681), (156, 213), (161, 429), (163, 213),
    (164, 216), (167, 216), (169, 249), (171, 216), (173, 216), (176, 249),
    (177, 213), (178, 213), (179, 858), (180, 426), (181, 426), (182, 213),
    (183, 213), (184, 858), (185, 426), (186, 426), (187, 34515), (188, 5748),
    (190, 5748), (192, 6252), (193, 6252), (194, 4236), (196, 92370), (197, 7260),
    (198, 8874), (199, 3630), (200, 60354), (201, 5748), (202, 5748), (203, 2874),
    (204, 81522), (205, 7764), (206, 7764), (207, 3882), (208, 92370), (209, 7260),
    (210, 8874), (211, 3630), (212, 4236), (214, 81522), (215, 7764), (216, 7764),
    (217, 3882), (218, 81522), (219, 7764), (220, 7764), (221, 3882), (222, 83826),
    (223, 8772), (224, 8412), (225, 3666), (226, 62658), (227, 6756), (228, 6396),
    (229, 2658), (230, 3087), (232, 3087), (243, 1440), (245, 240), (246, 1440),
    (248, 240), (251, 1008), (253, 1008), (259, 1008), (260, 1008), (275, 66),
    (276, 858), (277, 858), (278, 66), (279, 858), (280, 858), (281, 1614),
    (286, 1614), (296, 1863), (297, 1863), (298, 1941), (299, 1941), (300, 1146),
    (301, 1146), (302, 213), (303, 213), (304, 336), (305, 336), (308, 1008),
    (310, 336), (311, 1008), (312, 289), (314, 336), (315, 1008), (316, 289),
    (319, 1008), (321, 336), (322, 289), (323, 1008), (324, 336), (325, 289),
    (326, 1008), (327, 289), (328, 1008), (329, 1008), (330, 289), (331, 1008),
    (332, 1008), (334, 47), (335, 719), (336, 719), (338, 47), (339, 719),
    (340, 719), (346, 252), (347, 39), (355, 252), (356, 39), (366, 3),
    (368, 3), (370, 7260), (371, 3630), (373, 4842), (374, 3228), (375, 3630),
    (379, 5748), (380, 2874), (384, 2874), (388, 7764), (389, 3882), (392, 3882),
    (396, 7260), (397, 3630), (399, 4842), (400, 3228), (401, 3630), (405, 7764),
    (406, 3882), (409, 3882), (414, 7764), (415, 3882), (418, 3882), (422, 11652),
    (423, 6906), (424, 2160), (425, 1080), (426, 6546), (427, 1800), (428, 1440),
    (430, 9636), (431, 5898), (432, 2160), (433, 1080), (434, 5538), (435, 1800),
    (436, 1440), (438, 3306), (439, 3306), (440, 2481), (441, 2481), (442, 1938),
    (443, 1938), (444, 2622), (446, 2622)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node17_checked : check (⟨[(224, -1)], -32⟩ :: rows) node17 = true :=
  by decide +kernel

private def certificate : Refutation 314 :=
  .split 224 31 node2 node17

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem checked : check (rows) certificate = true :=
  Bool.and_eq_true_iff.mpr ⟨node2_checked, node17_checked⟩

private theorem no_profile (x : Fin 314 → ℤ) (h : ∀ r ∈ rows, lhs x r ≤ r.rhs) : False :=
  false_of_checked x rows certificate checked h

open D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
open Q9DisconnectedRowCatalogue

def layout : Bool → Finset Q9MonochromaticProfiles.Mask
  | false => {0, 1, 2, 3, 4, 9}
  | true => {14, 15}

private def exposures : List (Bool × Q9MonochromaticProfiles.Mask) := [(false, 0), (false, 1), (false, 2), (false, 3), (false, 4), (false, 9), (true, 14), (true, 15)]

private def columns : Vector Q9ProfileRows.Variable 314 :=
  ⟨profileColumns layout exposures, by decide +kernel⟩

private def specs : List Spec := [
  .chosenSum false true,
  .oppositeSum false true,
  .freeSum false true,
  .edgeSum false 0 true,
  .edgeSum false 1 true,
  .edgeSum false 1 false,
  .edgeSum false 2 false,
  .edgeSum false 3 false,
  .chosenDegree false 0 false,
  .oppositeDegree false 0 true,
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
  .chosenDegree false 3 false,
  .oppositeDegree false 3 true,
  .edgeTarget false 3 2,
  .edgeTarget false 3 3,
  .chosenDegree false 4 true,
  .chosenDegree false 4 false,
  .oppositeDegree false 4 true,
  .edgeTarget false 4 0,
  .edgeTarget false 4 1,
  .edgeTarget false 4 3,
  .chosenDegree false 5 true,
  .chosenDegree false 5 false,
  .oppositeDegree false 5 true,
  .edgeTarget false 5 1,
  .chosenDegree false 6 true,
  .chosenDegree false 6 false,
  .oppositeDegree false 6 true,
  .oppositeDegree false 6 false,
  .chosenDegree false 7 true,
  .chosenDegree false 7 false,
  .oppositeDegree false 7 true,
  .oppositeDegree false 7 false,
  .chosenDegree false 8 true,
  .chosenDegree false 8 false,
  .oppositeDegree false 8 true,
  .edgeTarget false 8 1,
  .chosenDegree false 9 true,
  .chosenDegree false 9 false,
  .oppositeDegree false 9 true,
  .edgeTarget false 9 0,
  .edgeTarget false 9 1,
  .edgeTarget false 9 2,
  .chosenDegree false 10 true,
  .chosenDegree false 10 false,
  .oppositeDegree false 10 true,
  .oppositeDegree false 10 false,
  .edgeTarget false 10 2,
  .chosenDegree false 11 true,
  .chosenDegree false 11 false,
  .oppositeDegree false 11 true,
  .oppositeDegree false 11 false,
  .edgeSource false 11 0,
  .edgeTarget false 11 2,
  .chosenDegree false 12 true,
  .oppositeDegree false 12 false,
  .edgeTarget false 12 1,
  .chosenDegree false 13 true,
  .oppositeDegree false 13 false,
  .edgeTarget false 13 1,
  .chosenDegree false 14 true,
  .oppositeDegree false 14 false,
  .edgeSource false 14 0,
  .edgeSource false 14 1,
  .chosenDegree false 15 true,
  .oppositeDegree false 15 false,
  .edgeSource false 15 0,
  .edgeSource false 15 1,
  .chosenSum true true,
  .oppositeSum true true,
  .edgeSum true 0 false,
  .edgeSum true 1 true,
  .edgeSum true 2 true,
  .edgeSum true 3 true,
  .chosenDegree true 0 false,
  .oppositeDegree true 0 true,
  .edgeTarget true 0 1,
  .edgeSource true 0 2,
  .edgeTarget true 0 2,
  .edgeSource true 0 3,
  .chosenDegree true 1 false,
  .oppositeDegree true 1 true,
  .edgeTarget true 1 1,
  .edgeSource true 1 2,
  .edgeSource true 1 3,
  .edgeTarget true 1 3,
  .chosenDegree true 2 false,
  .oppositeDegree true 2 true,
  .edgeSource true 2 1,
  .edgeTarget true 2 1,
  .edgeSource true 2 2,
  .edgeSource true 2 3,
  .chosenDegree true 3 false,
  .oppositeDegree true 3 true,
  .edgeTarget true 3 1,
  .edgeSource true 3 2,
  .edgeSource true 3 3,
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
  .edgeTarget true 5 3,
  .chosenDegree true 6 true,
  .oppositeDegree true 6 false,
  .edgeTarget true 6 1,
  .edgeTarget true 6 2,
  .chosenDegree true 7 true,
  .oppositeDegree true 7 false,
  .edgeSource true 7 1,
  .edgeTarget true 7 1,
  .edgeTarget true 7 2,
  .chosenDegree true 8 true,
  .chosenDegree true 8 false,
  .oppositeDegree true 8 true,
  .oppositeDegree true 8 false,
  .edgeTarget true 8 0,
  .edgeSource true 8 1,
  .edgeSource true 8 2,
  .edgeTarget true 8 2,
  .edgeTarget true 8 3,
  .chosenDegree true 9 true,
  .oppositeDegree true 9 true,
  .oppositeDegree true 9 false,
  .edgeSource true 9 0,
  .edgeSource true 9 1,
  .edgeSource true 9 2,
  .edgeTarget true 9 3,
  .chosenDegree true 10 true,
  .chosenDegree true 10 false,
  .oppositeDegree true 10 true,
  .oppositeDegree true 10 false,
  .edgeSource true 10 1,
  .edgeTarget true 10 1,
  .edgeSource true 10 2,
  .edgeTarget true 10 3,
  .chosenDegree true 11 true,
  .chosenDegree true 11 false,
  .oppositeDegree true 11 true,
  .oppositeDegree true 11 false,
  .edgeTarget true 11 1,
  .edgeSource true 11 2,
  .edgeTarget true 11 3,
  .chosenDegree true 12 true,
  .chosenDegree true 12 false,
  .oppositeDegree true 12 true,
  .oppositeDegree true 12 false,
  .edgeSource true 12 2,
  .edgeTarget true 12 2,
  .edgeTarget true 12 3,
  .chosenDegree true 13 true,
  .chosenDegree true 13 false,
  .oppositeDegree true 13 false,
  .edgeTarget true 13 2,
  .edgeSource true 13 3,
  .edgeTarget true 13 3,
  .chosenDegree true 14 false,
  .oppositeDegree true 14 true,
  .edgeTarget true 14 1,
  .edgeTarget true 14 2,
  .edgeTarget true 14 3,
  .chosenDegree true 15 false,
  .oppositeDegree true 15 true,
  .edgeTarget true 15 1,
  .edgeTarget true 15 2,
  .edgeTarget true 15 3,
  .directionSum true,
  .totalCap 0,
  .exposedJoint false 0,
  .totalCap 1,
  .exposedJoint false 1,
  .totalCap 2,
  .totalCap 3,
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
  .exposedJoint true 14,
  .totalCap 15,
  .exposureLink false 2 2,
  .exposureCap false 2,
  .exposureLink false 3 2,
  .exposureCap false 3,
  .exposureLink false 4 1,
  .exposureCap false 4,
  .exposureLink false 9 1,
  .exposureLink false 9 2,
  .exposureCap false 9,
  .exposureLink true 14 2,
  .exposureLink true 14 1,
  .exposureLink true 14 3,
  .exposureCap true 14,
  .exposureLink true 15 1,
  .exposureLink true 15 3,
  .exposureCap true 15,
  .midpointBank 4 14 6 1 3,
  .midpointJoint 4 14 12 3 1,
  .midpointJoint 4 14 6 1 3,
  .midpointJoint 9 15 11 1 2,
  .midpointJoint 9 15 13 2 1,
  .crossOpposite false 2 2,
  .edgeOverlap false 3 0,
  .edgeOverlap false 3 1,
  .crossOpposite false 3 2,
  .crossOpposite false 4 1,
  .edgeOverlap false 4 2,
  .edgeOverlap false 9 3,
  .mixedFiveOpposite false 5,
  .mixedFree false 6,
  .mixedFiveOpposite false 6,
  .mixedFree false 7,
  .receiver false 7,
  .mixedFiveOpposite false 7,
  .mixedFree false 8,
  .mixedFiveOpposite false 8,
  .mixedFree false 10,
  .receiver false 10,
  .mixedFiveOpposite false 10,
  .mixedFiveOpposite false 12,
  .mixedFree false 13,
  .exposedFree false 0 3,
  .crossOpposite true 14 1,
  .crossOpposite true 14 2,
  .crossOpposite true 14 3,
  .crossOpposite true 15 1,
  .crossOpposite true 15 2,
  .crossOpposite true 15 3,
  .receiver true 5,
  .mixedFree true 6,
  .receiver true 6,
  .mixedFiveOpposite true 6,
  .receiver true 7,
  .receiver true 8,
  .receiver true 10,
  .receiver true 11,
  .mixedFree true 12,
  .mixedFiveOpposite true 12,
  .mixedFree true 13,
  .chosenLowerMixed false 7,
  .chosenLowerMixed false 10,
  .nonneg (.opposite false 14),
  .nonneg (.opposite false 15),
  .nonneg (.opposite true 0),
  .nonneg (.opposite true 1),
  .nonneg (.opposite true 2),
  .nonneg (.opposite true 3),
  .nonneg (.opposite true 4),
  .nonneg (.opposite true 9),
  .nonneg (.free true 4),
  .nonneg (.free true 9),
  .nonneg (.edge false 2 1),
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
  .nonneg (.edge false 8 0),
  .nonneg (.edge false 8 2),
  .nonneg (.edge false 8 3),
  .nonneg (.edge false 9 3),
  .nonneg (.edge false 10 1),
  .nonneg (.edge false 10 2),
  .nonneg (.edge false 10 3),
  .nonneg (.edge false 11 1),
  .nonneg (.edge false 11 2),
  .nonneg (.edge false 11 3),
  .nonneg (.edge false 12 1),
  .nonneg (.edge false 12 2),
  .nonneg (.edge false 12 3),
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
  .nonneg (.edge true 2 0),
  .nonneg (.edge true 3 0),
  .nonneg (.edge true 4 0),
  .nonneg (.edge true 4 2),
  .nonneg (.edge true 5 0),
  .nonneg (.edge true 5 2),
  .nonneg (.edge true 6 0),
  .nonneg (.edge true 6 1),
  .nonneg (.edge true 6 2),
  .nonneg (.edge true 6 3),
  .nonneg (.edge true 7 1),
  .nonneg (.edge true 7 2),
  .nonneg (.edge true 7 3),
  .nonneg (.edge true 8 0),
  .nonneg (.edge true 8 3),
  .nonneg (.edge true 9 0),
  .nonneg (.edge true 9 3),
  .nonneg (.edge true 10 0),
  .nonneg (.edge true 10 1),
  .nonneg (.edge true 10 3),
  .nonneg (.edge true 11 1),
  .nonneg (.edge true 11 3),
  .nonneg (.edge true 12 1),
  .nonneg (.edge true 12 2),
  .nonneg (.edge true 12 3),
  .nonneg (.edge true 13 1),
  .nonneg (.edge true 13 2),
  .nonneg (.edge true 14 0),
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
  .nonneg (.mix 8 1 1),
  .nonneg (.mix 8 1 2),
  .nonneg (.mix 8 1 3),
  .nonneg (.mix 8 1 4),
  .nonneg (.mix 8 1 5),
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
  .nonneg (.mix 10 5 1),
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
  .chosenZero false 14,
  .chosenZero false 15,
  .chosenZero true 0,
  .chosenZero true 1,
  .chosenZero true 2,
  .chosenZero true 3,
  .chosenZero true 4,
  .chosenUpperMixed true 6,
  .chosenZero true 9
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

end Q9DisconnectedEightReplay15
