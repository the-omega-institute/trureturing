/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9DisconnectedEightReplay57
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact integer refutation for a disconnected eight-pure representative. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9IntegerProfileReplay
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9DisconnectedRowCatalogue

-- Generated from disconnected-exact.jsonl line 57 by generate.py.
-- Pure false masks [0, 1, 6, 7] and pure true masks [10, 11, 12, 13].
-- Row comments name the source and its explicit colour, mask and axis arguments.
-- Lean checks the annotations against the exact sparse rows and layout.

/-! Verified row and integer certificates for a transverse orbit representative. -/

set_option autoImplicit false

namespace Q9DisconnectedEightReplay57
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
  -- 5 matrix[5] lower · Q9ProfileRows.edge_sum(false, 2) [equality, right ≤ left]
  ⟨[(98, -1), (102, -1), (106, -1), (110, -1), (114, -1), (118, -1), (122, -1), (126, -1), (130, -1), (134, -1), (138, -1), (142, -1), (146, -1), (150, -1), (154, -1), (158, -1), (224, 1)], 0⟩,
  -- 6 matrix[6] lower · Q9ProfileRows.edge_sum(false, 3) [equality, right ≤ left]
  ⟨[(99, -1), (103, -1), (107, -1), (111, -1), (115, -1), (119, -1), (123, -1), (127, -1), (131, -1), (135, -1), (139, -1), (143, -1), (147, -1), (151, -1), (155, -1), (159, -1), (224, 1)], 0⟩,
  -- 7 matrix[6] upper · Q9ProfileRows.edge_sum(false, 3) [equality, left ≤ right]
  ⟨[(99, 1), (103, 1), (107, 1), (111, 1), (115, 1), (119, 1), (123, 1), (127, 1), (131, 1), (135, 1), (139, 1), (143, 1), (147, 1), (151, 1), (155, 1), (159, 1), (224, -1)], 0⟩,
  -- 8 matrix[7] upper · Q9ProfileRows.chosen_degree(false, 0) [equality, left ≤ right]
  ⟨[(0, 3), (64, -1), (96, -1), (97, -1), (98, -1), (99, -1)], 0⟩,
  -- 9 matrix[8] lower · Q9ProfileRows.opposite_degree(false, 0) [equality, right ≤ left]
  ⟨[(32, -3), (64, 1), (100, 1), (105, 1), (114, 1), (131, 1)], 0⟩,
  -- 10 matrix[14] upper · Q9ProfileRows.edge_target(false, 0, 1)
  ⟨[(34, -1), (97, 1)], 0⟩,
  -- 11 matrix[18] upper · Q9ProfileRows.edge_target(false, 0, 2)
  ⟨[(36, -1), (98, 1)], 0⟩,
  -- 12 matrix[22] upper · Q9ProfileRows.edge_target(false, 0, 3)
  ⟨[(40, -1), (99, 1)], 0⟩,
  -- 13 matrix[25] upper · Q9ProfileRows.chosen_degree(false, 1) [equality, left ≤ right]
  ⟨[(1, 3), (65, -1), (100, -1), (101, -1), (102, -1), (103, -1)], 0⟩,
  -- 14 matrix[26] lower · Q9ProfileRows.opposite_degree(false, 1) [equality, right ≤ left]
  ⟨[(33, -3), (65, 1), (96, 1), (109, 1), (118, 1), (135, 1)], 0⟩,
  -- 15 matrix[32] upper · Q9ProfileRows.edge_target(false, 1, 1)
  ⟨[(35, -1), (101, 1)], 0⟩,
  -- 16 matrix[36] upper · Q9ProfileRows.edge_target(false, 1, 2)
  ⟨[(37, -1), (102, 1)], 0⟩,
  -- 17 matrix[40] upper · Q9ProfileRows.edge_target(false, 1, 3)
  ⟨[(41, -1), (103, 1)], 0⟩,
  -- 18 matrix[43] upper · Q9ProfileRows.chosen_degree(false, 2) [equality, left ≤ right]
  ⟨[(2, 3), (66, -1), (104, -1), (105, -1), (106, -1), (107, -1)], 0⟩,
  -- 19 matrix[44] lower · Q9ProfileRows.opposite_degree(false, 2) [equality, right ≤ left]
  ⟨[(34, -3), (66, 1), (97, 1), (108, 1), (122, 1), (139, 1)], 0⟩,
  -- 20 matrix[58] upper · Q9ProfileRows.edge_target(false, 2, 3)
  ⟨[(42, -1), (107, 1)], 0⟩,
  -- 21 matrix[61] upper · Q9ProfileRows.chosen_degree(false, 3) [equality, left ≤ right]
  ⟨[(3, 3), (67, -1), (108, -1), (109, -1), (110, -1), (111, -1)], 0⟩,
  -- 22 matrix[62] lower · Q9ProfileRows.opposite_degree(false, 3) [equality, right ≤ left]
  ⟨[(35, -3), (67, 1), (101, 1), (104, 1), (126, 1), (143, 1)], 0⟩,
  -- 23 matrix[76] upper · Q9ProfileRows.edge_target(false, 3, 3)
  ⟨[(43, -1), (111, 1)], 0⟩,
  -- 24 matrix[79] lower · Q9ProfileRows.chosen_degree(false, 4) [equality, right ≤ left]
  ⟨[(4, -3), (68, 1), (112, 1), (113, 1), (114, 1), (115, 1)], 0⟩,
  -- 25 matrix[79] upper · Q9ProfileRows.chosen_degree(false, 4) [equality, left ≤ right]
  ⟨[(4, 3), (68, -1), (112, -1), (113, -1), (114, -1), (115, -1)], 0⟩,
  -- 26 matrix[80] lower · Q9ProfileRows.opposite_degree(false, 4) [equality, right ≤ left]
  ⟨[(36, -3), (68, 1), (98, 1), (116, 1), (121, 1), (147, 1)], 0⟩,
  -- 27 matrix[80] upper · Q9ProfileRows.opposite_degree(false, 4) [equality, left ≤ right]
  ⟨[(36, 3), (68, -1), (98, -1), (116, -1), (121, -1), (147, -1)], 0⟩,
  -- 28 matrix[94] upper · Q9ProfileRows.edge_target(false, 4, 3)
  ⟨[(44, -1), (115, 1)], 0⟩,
  -- 29 matrix[97] lower · Q9ProfileRows.chosen_degree(false, 5) [equality, right ≤ left]
  ⟨[(5, -3), (69, 1), (116, 1), (117, 1), (118, 1), (119, 1)], 0⟩,
  -- 30 matrix[97] upper · Q9ProfileRows.chosen_degree(false, 5) [equality, left ≤ right]
  ⟨[(5, 3), (69, -1), (116, -1), (117, -1), (118, -1), (119, -1)], 0⟩,
  -- 31 matrix[98] lower · Q9ProfileRows.opposite_degree(false, 5) [equality, right ≤ left]
  ⟨[(37, -3), (69, 1), (102, 1), (112, 1), (125, 1), (151, 1)], 0⟩,
  -- 32 matrix[98] upper · Q9ProfileRows.opposite_degree(false, 5) [equality, left ≤ right]
  ⟨[(37, 3), (69, -1), (102, -1), (112, -1), (125, -1), (151, -1)], 0⟩,
  -- 33 matrix[112] upper · Q9ProfileRows.edge_target(false, 5, 3)
  ⟨[(45, -1), (119, 1)], 0⟩,
  -- 34 matrix[115] upper · Q9ProfileRows.chosen_degree(false, 6) [equality, left ≤ right]
  ⟨[(6, 3), (70, -1), (120, -1), (121, -1), (122, -1), (123, -1)], 0⟩,
  -- 35 matrix[116] lower · Q9ProfileRows.opposite_degree(false, 6) [equality, right ≤ left]
  ⟨[(38, -3), (70, 1), (106, 1), (113, 1), (124, 1), (155, 1)], 0⟩,
  -- 36 matrix[122] upper · Q9ProfileRows.edge_target(false, 6, 1)
  ⟨[(36, -1), (121, 1)], 0⟩,
  -- 37 matrix[126] upper · Q9ProfileRows.edge_target(false, 6, 2)
  ⟨[(34, -1), (122, 1)], 0⟩,
  -- 38 matrix[130] upper · Q9ProfileRows.edge_target(false, 6, 3)
  ⟨[(46, -1), (123, 1)], 0⟩,
  -- 39 matrix[133] upper · Q9ProfileRows.chosen_degree(false, 7) [equality, left ≤ right]
  ⟨[(7, 3), (71, -1), (124, -1), (125, -1), (126, -1), (127, -1)], 0⟩,
  -- 40 matrix[134] lower · Q9ProfileRows.opposite_degree(false, 7) [equality, right ≤ left]
  ⟨[(39, -3), (71, 1), (110, 1), (117, 1), (120, 1), (159, 1)], 0⟩,
  -- 41 matrix[140] upper · Q9ProfileRows.edge_target(false, 7, 1)
  ⟨[(37, -1), (125, 1)], 0⟩,
  -- 42 matrix[144] upper · Q9ProfileRows.edge_target(false, 7, 2)
  ⟨[(35, -1), (126, 1)], 0⟩,
  -- 43 matrix[148] upper · Q9ProfileRows.edge_target(false, 7, 3)
  ⟨[(47, -1), (127, 1)], 0⟩,
  -- 44 matrix[151] lower · Q9ProfileRows.chosen_degree(false, 8) [equality, right ≤ left]
  ⟨[(8, -3), (72, 1), (128, 1), (129, 1), (130, 1), (131, 1)], 0⟩,
  -- 45 matrix[152] upper · Q9ProfileRows.opposite_degree(false, 8) [equality, left ≤ right]
  ⟨[(40, 3), (72, -1), (99, -1), (132, -1), (137, -1), (146, -1)], 0⟩,
  -- 46 matrix[169] lower · Q9ProfileRows.chosen_degree(false, 9) [equality, right ≤ left]
  ⟨[(9, -3), (73, 1), (132, 1), (133, 1), (134, 1), (135, 1)], 0⟩,
  -- 47 matrix[170] upper · Q9ProfileRows.opposite_degree(false, 9) [equality, left ≤ right]
  ⟨[(41, 3), (73, -1), (103, -1), (128, -1), (141, -1), (150, -1)], 0⟩,
  -- 48 matrix[171] upper · Q9ProfileRows.edge_source(false, 9, 0)
  ⟨[(9, -1), (132, 1)], 0⟩,
  -- 49 matrix[187] lower · Q9ProfileRows.chosen_degree(false, 10) [equality, right ≤ left]
  ⟨[(10, -3), (74, 1), (136, 1), (137, 1), (138, 1), (139, 1)], 0⟩,
  -- 50 matrix[188] upper · Q9ProfileRows.opposite_degree(false, 10) [equality, left ≤ right]
  ⟨[(42, 3), (74, -1), (107, -1), (129, -1), (140, -1), (154, -1)], 0⟩,
  -- 51 matrix[193] upper · Q9ProfileRows.edge_source(false, 10, 1)
  ⟨[(10, -1), (137, 1)], 0⟩,
  -- 52 matrix[197] upper · Q9ProfileRows.edge_source(false, 10, 2)
  ⟨[(10, -1), (138, 1)], 0⟩,
  -- 53 matrix[201] upper · Q9ProfileRows.edge_source(false, 10, 3)
  ⟨[(10, -1), (139, 1)], 0⟩,
  -- 54 matrix[205] lower · Q9ProfileRows.chosen_degree(false, 11) [equality, right ≤ left]
  ⟨[(11, -3), (75, 1), (140, 1), (141, 1), (142, 1), (143, 1)], 0⟩,
  -- 55 matrix[206] upper · Q9ProfileRows.opposite_degree(false, 11) [equality, left ≤ right]
  ⟨[(43, 3), (75, -1), (111, -1), (133, -1), (136, -1), (158, -1)], 0⟩,
  -- 56 matrix[211] upper · Q9ProfileRows.edge_source(false, 11, 1)
  ⟨[(11, -1), (141, 1)], 0⟩,
  -- 57 matrix[215] upper · Q9ProfileRows.edge_source(false, 11, 2)
  ⟨[(11, -1), (142, 1)], 0⟩,
  -- 58 matrix[219] upper · Q9ProfileRows.edge_source(false, 11, 3)
  ⟨[(11, -1), (143, 1)], 0⟩,
  -- 59 matrix[223] lower · Q9ProfileRows.chosen_degree(false, 12) [equality, right ≤ left]
  ⟨[(12, -3), (76, 1), (144, 1), (145, 1), (146, 1), (147, 1)], 0⟩,
  -- 60 matrix[224] upper · Q9ProfileRows.opposite_degree(false, 12) [equality, left ≤ right]
  ⟨[(44, 3), (76, -1), (115, -1), (130, -1), (148, -1), (153, -1)], 0⟩,
  -- 61 matrix[229] upper · Q9ProfileRows.edge_source(false, 12, 1)
  ⟨[(12, -1), (145, 1)], 0⟩,
  -- 62 matrix[233] upper · Q9ProfileRows.edge_source(false, 12, 2)
  ⟨[(12, -1), (146, 1)], 0⟩,
  -- 63 matrix[237] upper · Q9ProfileRows.edge_source(false, 12, 3)
  ⟨[(12, -1), (147, 1)], 0⟩,
  -- 64 matrix[241] lower · Q9ProfileRows.chosen_degree(false, 13) [equality, right ≤ left]
  ⟨[(13, -3), (77, 1), (148, 1), (149, 1), (150, 1), (151, 1)], 0⟩,
  -- 65 matrix[242] upper · Q9ProfileRows.opposite_degree(false, 13) [equality, left ≤ right]
  ⟨[(45, 3), (77, -1), (119, -1), (134, -1), (144, -1), (157, -1)], 0⟩,
  -- 66 matrix[243] upper · Q9ProfileRows.edge_source(false, 13, 0)
  ⟨[(13, -1), (148, 1)], 0⟩,
  -- 67 matrix[247] upper · Q9ProfileRows.edge_source(false, 13, 1)
  ⟨[(13, -1), (149, 1)], 0⟩,
  -- 68 matrix[251] upper · Q9ProfileRows.edge_source(false, 13, 2)
  ⟨[(13, -1), (150, 1)], 0⟩,
  -- 69 matrix[255] upper · Q9ProfileRows.edge_source(false, 13, 3)
  ⟨[(13, -1), (151, 1)], 0⟩,
  -- 70 matrix[259] lower · Q9ProfileRows.chosen_degree(false, 14) [equality, right ≤ left]
  ⟨[(14, -3), (78, 1), (152, 1), (153, 1), (154, 1), (155, 1)], 0⟩,
  -- 71 matrix[260] upper · Q9ProfileRows.opposite_degree(false, 14) [equality, left ≤ right]
  ⟨[(46, 3), (78, -1), (123, -1), (138, -1), (145, -1), (156, -1)], 0⟩,
  -- 72 matrix[266] upper · Q9ProfileRows.edge_target(false, 14, 1)
  ⟨[(44, -1), (153, 1)], 0⟩,
  -- 73 matrix[277] lower · Q9ProfileRows.chosen_degree(false, 15) [equality, right ≤ left]
  ⟨[(15, -3), (79, 1), (156, 1), (157, 1), (158, 1), (159, 1)], 0⟩,
  -- 74 matrix[278] upper · Q9ProfileRows.opposite_degree(false, 15) [equality, left ≤ right]
  ⟨[(47, 3), (79, -1), (127, -1), (142, -1), (149, -1), (152, -1)], 0⟩,
  -- 75 matrix[284] upper · Q9ProfileRows.edge_target(false, 15, 1)
  ⟨[(45, -1), (157, 1)], 0⟩,
  -- 76 matrix[295] lower · Q9ProfileRows.chosen_sum(true) [equality, right ≤ left]
  ⟨[(16, -1), (17, -1), (18, -1), (19, -1), (20, -1), (21, -1), (22, -1), (23, -1), (24, -1), (25, -1), (26, -1), (27, -1), (28, -1), (29, -1), (30, -1), (31, -1), (225, 3)], 0⟩,
  -- 77 matrix[296] lower · Q9ProfileRows.opposite_sum(true) [equality, right ≤ left]
  ⟨[(48, -1), (49, -1), (50, -1), (51, -1), (52, -1), (53, -1), (54, -1), (55, -1), (56, -1), (57, -1), (58, -1), (59, -1), (60, -1), (61, -1), (62, -1), (63, -1), (225, 3)], 0⟩,
  -- 78 matrix[299] lower · Q9ProfileRows.edge_sum(true, 1) [equality, right ≤ left]
  ⟨[(161, -1), (165, -1), (169, -1), (173, -1), (177, -1), (181, -1), (185, -1), (189, -1), (193, -1), (197, -1), (201, -1), (205, -1), (209, -1), (213, -1), (217, -1), (221, -1), (225, 1)], 0⟩,
  -- 79 matrix[300] lower · Q9ProfileRows.edge_sum(true, 2) [equality, right ≤ left]
  ⟨[(162, -1), (166, -1), (170, -1), (174, -1), (178, -1), (182, -1), (186, -1), (190, -1), (194, -1), (198, -1), (202, -1), (206, -1), (210, -1), (214, -1), (218, -1), (222, -1), (225, 1)], 0⟩,
  -- 80 matrix[301] lower · Q9ProfileRows.edge_sum(true, 3) [equality, right ≤ left]
  ⟨[(163, -1), (167, -1), (171, -1), (175, -1), (179, -1), (183, -1), (187, -1), (191, -1), (195, -1), (199, -1), (203, -1), (207, -1), (211, -1), (215, -1), (219, -1), (223, -1), (225, 1)], 0⟩,
  -- 81 matrix[302] lower · Q9ProfileRows.chosen_degree(true, 0) [equality, right ≤ left]
  ⟨[(16, -3), (80, 1), (160, 1), (161, 1), (162, 1), (163, 1)], 0⟩,
  -- 82 matrix[303] upper · Q9ProfileRows.opposite_degree(true, 0) [equality, left ≤ right]
  ⟨[(48, 3), (80, -1), (164, -1), (169, -1), (178, -1), (195, -1)], 0⟩,
  -- 83 matrix[308] upper · Q9ProfileRows.edge_source(true, 0, 1)
  ⟨[(16, -1), (161, 1)], 0⟩,
  -- 84 matrix[312] upper · Q9ProfileRows.edge_source(true, 0, 2)
  ⟨[(16, -1), (162, 1)], 0⟩,
  -- 85 matrix[316] upper · Q9ProfileRows.edge_source(true, 0, 3)
  ⟨[(16, -1), (163, 1)], 0⟩,
  -- 86 matrix[320] lower · Q9ProfileRows.chosen_degree(true, 1) [equality, right ≤ left]
  ⟨[(17, -3), (81, 1), (164, 1), (165, 1), (166, 1), (167, 1)], 0⟩,
  -- 87 matrix[321] upper · Q9ProfileRows.opposite_degree(true, 1) [equality, left ≤ right]
  ⟨[(49, 3), (81, -1), (160, -1), (173, -1), (182, -1), (199, -1)], 0⟩,
  -- 88 matrix[326] upper · Q9ProfileRows.edge_source(true, 1, 1)
  ⟨[(17, -1), (165, 1)], 0⟩,
  -- 89 matrix[330] upper · Q9ProfileRows.edge_source(true, 1, 2)
  ⟨[(17, -1), (166, 1)], 0⟩,
  -- 90 matrix[334] upper · Q9ProfileRows.edge_source(true, 1, 3)
  ⟨[(17, -1), (167, 1)], 0⟩,
  -- 91 matrix[338] lower · Q9ProfileRows.chosen_degree(true, 2) [equality, right ≤ left]
  ⟨[(18, -3), (82, 1), (168, 1), (169, 1), (170, 1), (171, 1)], 0⟩,
  -- 92 matrix[339] upper · Q9ProfileRows.opposite_degree(true, 2) [equality, left ≤ right]
  ⟨[(50, 3), (82, -1), (161, -1), (172, -1), (186, -1), (203, -1)], 0⟩,
  -- 93 matrix[345] upper · Q9ProfileRows.edge_target(true, 2, 1)
  ⟨[(48, -1), (169, 1)], 0⟩,
  -- 94 matrix[349] upper · Q9ProfileRows.edge_target(true, 2, 2)
  ⟨[(54, -1), (170, 1)], 0⟩,
  -- 95 matrix[356] lower · Q9ProfileRows.chosen_degree(true, 3) [equality, right ≤ left]
  ⟨[(19, -3), (83, 1), (172, 1), (173, 1), (174, 1), (175, 1)], 0⟩,
  -- 96 matrix[357] upper · Q9ProfileRows.opposite_degree(true, 3) [equality, left ≤ right]
  ⟨[(51, 3), (83, -1), (165, -1), (168, -1), (190, -1), (207, -1)], 0⟩,
  -- 97 matrix[363] upper · Q9ProfileRows.edge_target(true, 3, 1)
  ⟨[(49, -1), (173, 1)], 0⟩,
  -- 98 matrix[367] upper · Q9ProfileRows.edge_target(true, 3, 2)
  ⟨[(55, -1), (174, 1)], 0⟩,
  -- 99 matrix[374] lower · Q9ProfileRows.chosen_degree(true, 4) [equality, right ≤ left]
  ⟨[(20, -3), (84, 1), (176, 1), (177, 1), (178, 1), (179, 1)], 0⟩,
  -- 100 matrix[375] upper · Q9ProfileRows.opposite_degree(true, 4) [equality, left ≤ right]
  ⟨[(52, 3), (84, -1), (162, -1), (180, -1), (185, -1), (211, -1)], 0⟩,
  -- 101 matrix[381] upper · Q9ProfileRows.edge_target(true, 4, 1)
  ⟨[(54, -1), (177, 1)], 0⟩,
  -- 102 matrix[385] upper · Q9ProfileRows.edge_target(true, 4, 2)
  ⟨[(48, -1), (178, 1)], 0⟩,
  -- 103 matrix[392] lower · Q9ProfileRows.chosen_degree(true, 5) [equality, right ≤ left]
  ⟨[(21, -3), (85, 1), (180, 1), (181, 1), (182, 1), (183, 1)], 0⟩,
  -- 104 matrix[393] upper · Q9ProfileRows.opposite_degree(true, 5) [equality, left ≤ right]
  ⟨[(53, 3), (85, -1), (166, -1), (176, -1), (189, -1), (215, -1)], 0⟩,
  -- 105 matrix[399] upper · Q9ProfileRows.edge_target(true, 5, 1)
  ⟨[(55, -1), (181, 1)], 0⟩,
  -- 106 matrix[403] upper · Q9ProfileRows.edge_target(true, 5, 2)
  ⟨[(49, -1), (182, 1)], 0⟩,
  -- 107 matrix[410] lower · Q9ProfileRows.chosen_degree(true, 6) [equality, right ≤ left]
  ⟨[(22, -3), (86, 1), (184, 1), (185, 1), (186, 1), (187, 1)], 0⟩,
  -- 108 matrix[411] upper · Q9ProfileRows.opposite_degree(true, 6) [equality, left ≤ right]
  ⟨[(54, 3), (86, -1), (170, -1), (177, -1), (188, -1), (219, -1)], 0⟩,
  -- 109 matrix[416] upper · Q9ProfileRows.edge_source(true, 6, 1)
  ⟨[(22, -1), (185, 1)], 0⟩,
  -- 110 matrix[420] upper · Q9ProfileRows.edge_source(true, 6, 2)
  ⟨[(22, -1), (186, 1)], 0⟩,
  -- 111 matrix[424] upper · Q9ProfileRows.edge_source(true, 6, 3)
  ⟨[(22, -1), (187, 1)], 0⟩,
  -- 112 matrix[428] lower · Q9ProfileRows.chosen_degree(true, 7) [equality, right ≤ left]
  ⟨[(23, -3), (87, 1), (188, 1), (189, 1), (190, 1), (191, 1)], 0⟩,
  -- 113 matrix[429] upper · Q9ProfileRows.opposite_degree(true, 7) [equality, left ≤ right]
  ⟨[(55, 3), (87, -1), (174, -1), (181, -1), (184, -1), (223, -1)], 0⟩,
  -- 114 matrix[434] upper · Q9ProfileRows.edge_source(true, 7, 1)
  ⟨[(23, -1), (189, 1)], 0⟩,
  -- 115 matrix[438] upper · Q9ProfileRows.edge_source(true, 7, 2)
  ⟨[(23, -1), (190, 1)], 0⟩,
  -- 116 matrix[442] upper · Q9ProfileRows.edge_source(true, 7, 3)
  ⟨[(23, -1), (191, 1)], 0⟩,
  -- 117 matrix[446] lower · Q9ProfileRows.chosen_degree(true, 8) [equality, right ≤ left]
  ⟨[(24, -3), (88, 1), (192, 1), (193, 1), (194, 1), (195, 1)], 0⟩,
  -- 118 matrix[446] upper · Q9ProfileRows.chosen_degree(true, 8) [equality, left ≤ right]
  ⟨[(24, 3), (88, -1), (192, -1), (193, -1), (194, -1), (195, -1)], 0⟩,
  -- 119 matrix[447] lower · Q9ProfileRows.opposite_degree(true, 8) [equality, right ≤ left]
  ⟨[(56, -3), (88, 1), (163, 1), (196, 1), (201, 1), (210, 1)], 0⟩,
  -- 120 matrix[447] upper · Q9ProfileRows.opposite_degree(true, 8) [equality, left ≤ right]
  ⟨[(56, 3), (88, -1), (163, -1), (196, -1), (201, -1), (210, -1)], 0⟩,
  -- 121 matrix[461] upper · Q9ProfileRows.edge_target(true, 8, 3)
  ⟨[(48, -1), (195, 1)], 0⟩,
  -- 122 matrix[464] lower · Q9ProfileRows.chosen_degree(true, 9) [equality, right ≤ left]
  ⟨[(25, -3), (89, 1), (196, 1), (197, 1), (198, 1), (199, 1)], 0⟩,
  -- 123 matrix[464] upper · Q9ProfileRows.chosen_degree(true, 9) [equality, left ≤ right]
  ⟨[(25, 3), (89, -1), (196, -1), (197, -1), (198, -1), (199, -1)], 0⟩,
  -- 124 matrix[465] lower · Q9ProfileRows.opposite_degree(true, 9) [equality, right ≤ left]
  ⟨[(57, -3), (89, 1), (167, 1), (192, 1), (205, 1), (214, 1)], 0⟩,
  -- 125 matrix[465] upper · Q9ProfileRows.opposite_degree(true, 9) [equality, left ≤ right]
  ⟨[(57, 3), (89, -1), (167, -1), (192, -1), (205, -1), (214, -1)], 0⟩,
  -- 126 matrix[479] upper · Q9ProfileRows.edge_target(true, 9, 3)
  ⟨[(49, -1), (199, 1)], 0⟩,
  -- 127 matrix[482] upper · Q9ProfileRows.chosen_degree(true, 10) [equality, left ≤ right]
  ⟨[(26, 3), (90, -1), (200, -1), (201, -1), (202, -1), (203, -1)], 0⟩,
  -- 128 matrix[483] lower · Q9ProfileRows.opposite_degree(true, 10) [equality, right ≤ left]
  ⟨[(58, -3), (90, 1), (171, 1), (193, 1), (204, 1), (218, 1)], 0⟩,
  -- 129 matrix[489] upper · Q9ProfileRows.edge_target(true, 10, 1)
  ⟨[(56, -1), (201, 1)], 0⟩,
  -- 130 matrix[493] upper · Q9ProfileRows.edge_target(true, 10, 2)
  ⟨[(62, -1), (202, 1)], 0⟩,
  -- 131 matrix[497] upper · Q9ProfileRows.edge_target(true, 10, 3)
  ⟨[(50, -1), (203, 1)], 0⟩,
  -- 132 matrix[500] upper · Q9ProfileRows.chosen_degree(true, 11) [equality, left ≤ right]
  ⟨[(27, 3), (91, -1), (204, -1), (205, -1), (206, -1), (207, -1)], 0⟩,
  -- 133 matrix[501] lower · Q9ProfileRows.opposite_degree(true, 11) [equality, right ≤ left]
  ⟨[(59, -3), (91, 1), (175, 1), (197, 1), (200, 1), (222, 1)], 0⟩,
  -- 134 matrix[507] upper · Q9ProfileRows.edge_target(true, 11, 1)
  ⟨[(57, -1), (205, 1)], 0⟩,
  -- 135 matrix[511] upper · Q9ProfileRows.edge_target(true, 11, 2)
  ⟨[(63, -1), (206, 1)], 0⟩,
  -- 136 matrix[515] upper · Q9ProfileRows.edge_target(true, 11, 3)
  ⟨[(51, -1), (207, 1)], 0⟩,
  -- 137 matrix[518] upper · Q9ProfileRows.chosen_degree(true, 12) [equality, left ≤ right]
  ⟨[(28, 3), (92, -1), (208, -1), (209, -1), (210, -1), (211, -1)], 0⟩,
  -- 138 matrix[519] lower · Q9ProfileRows.opposite_degree(true, 12) [equality, right ≤ left]
  ⟨[(60, -3), (92, 1), (179, 1), (194, 1), (212, 1), (217, 1)], 0⟩,
  -- 139 matrix[525] upper · Q9ProfileRows.edge_target(true, 12, 1)
  ⟨[(62, -1), (209, 1)], 0⟩,
  -- 140 matrix[529] upper · Q9ProfileRows.edge_target(true, 12, 2)
  ⟨[(56, -1), (210, 1)], 0⟩,
  -- 141 matrix[533] upper · Q9ProfileRows.edge_target(true, 12, 3)
  ⟨[(52, -1), (211, 1)], 0⟩,
  -- 142 matrix[536] upper · Q9ProfileRows.chosen_degree(true, 13) [equality, left ≤ right]
  ⟨[(29, 3), (93, -1), (212, -1), (213, -1), (214, -1), (215, -1)], 0⟩,
  -- 143 matrix[537] lower · Q9ProfileRows.opposite_degree(true, 13) [equality, right ≤ left]
  ⟨[(61, -3), (93, 1), (183, 1), (198, 1), (208, 1), (221, 1)], 0⟩,
  -- 144 matrix[543] upper · Q9ProfileRows.edge_target(true, 13, 1)
  ⟨[(63, -1), (213, 1)], 0⟩,
  -- 145 matrix[547] upper · Q9ProfileRows.edge_target(true, 13, 2)
  ⟨[(57, -1), (214, 1)], 0⟩,
  -- 146 matrix[551] upper · Q9ProfileRows.edge_target(true, 13, 3)
  ⟨[(53, -1), (215, 1)], 0⟩,
  -- 147 matrix[554] lower · Q9ProfileRows.chosen_degree(true, 14) [equality, right ≤ left]
  ⟨[(30, -3), (94, 1), (216, 1), (217, 1), (218, 1), (219, 1)], 0⟩,
  -- 148 matrix[554] upper · Q9ProfileRows.chosen_degree(true, 14) [equality, left ≤ right]
  ⟨[(30, 3), (94, -1), (216, -1), (217, -1), (218, -1), (219, -1)], 0⟩,
  -- 149 matrix[555] lower · Q9ProfileRows.opposite_degree(true, 14) [equality, right ≤ left]
  ⟨[(62, -3), (94, 1), (187, 1), (202, 1), (209, 1), (220, 1)], 0⟩,
  -- 150 matrix[555] upper · Q9ProfileRows.opposite_degree(true, 14) [equality, left ≤ right]
  ⟨[(62, 3), (94, -1), (187, -1), (202, -1), (209, -1), (220, -1)], 0⟩,
  -- 151 matrix[569] upper · Q9ProfileRows.edge_target(true, 14, 3)
  ⟨[(54, -1), (219, 1)], 0⟩,
  -- 152 matrix[572] lower · Q9ProfileRows.chosen_degree(true, 15) [equality, right ≤ left]
  ⟨[(31, -3), (95, 1), (220, 1), (221, 1), (222, 1), (223, 1)], 0⟩,
  -- 153 matrix[572] upper · Q9ProfileRows.chosen_degree(true, 15) [equality, left ≤ right]
  ⟨[(31, 3), (95, -1), (220, -1), (221, -1), (222, -1), (223, -1)], 0⟩,
  -- 154 matrix[573] lower · Q9ProfileRows.opposite_degree(true, 15) [equality, right ≤ left]
  ⟨[(63, -3), (95, 1), (191, 1), (206, 1), (213, 1), (216, 1)], 0⟩,
  -- 155 matrix[573] upper · Q9ProfileRows.opposite_degree(true, 15) [equality, left ≤ right]
  ⟨[(63, 3), (95, -1), (191, -1), (206, -1), (213, -1), (216, -1)], 0⟩,
  -- 156 matrix[587] upper · Q9ProfileRows.edge_target(true, 15, 3)
  ⟨[(55, -1), (223, 1)], 0⟩,
  -- 157 matrix[590] lower · Q9ProfileRows.direction_sum() [equality, right ≤ left]
  ⟨[(224, -1), (225, -1)], -43⟩,
  -- 158 matrix[591] upper · Q9ProfileRows.total_cap(0)
  ⟨[(0, 1), (16, 1), (32, 1), (48, 1)], 17⟩,
  -- 159 matrix[592] upper · Q9ProfileRows.exposed_joint_cap(false, 0)
  ⟨[(0, 2), (16, 2), (32, 1), (48, 1)], 29⟩,
  -- 160 matrix[594] upper · Q9ProfileRows.total_cap(1)
  ⟨[(1, 1), (17, 1), (33, 1), (49, 1)], 17⟩,
  -- 161 matrix[598] upper · Q9ProfileRows.mixed_one_hot(2) [equality, left ≤ right]
  ⟨[(226, 1), (227, 1), (228, 1), (229, 1), (230, 1), (231, 1), (232, 1), (233, 1), (234, 1), (235, 1)], 1⟩,
  -- 162 matrix[599] upper · Q9ProfileRows.mixed_chosen(false, 2) [equality, left ≤ right]
  ⟨[(2, 1), (226, -1), (227, -1), (228, -1), (229, -1), (230, -1), (231, -2), (232, -2), (233, -3), (234, -4), (235, -5)], 0⟩,
  -- 163 matrix[600] upper · Q9ProfileRows.mixed_chosen(true, 2) [equality, left ≤ right]
  ⟨[(18, 1), (226, -1), (227, -2), (228, -3), (229, -4), (230, -5), (231, -1), (232, -2), (233, -1), (234, -1), (235, -1)], 0⟩,
  -- 164 matrix[601] upper · Q9ProfileRows.mixed_opposite_cap(2)
  ⟨[(34, 1), (50, 1), (226, -15), (227, -14), (228, -13), (229, -11), (230, -9), (231, -14), (232, -13), (233, -13), (234, -11), (235, -9)], 0⟩,
  -- 165 matrix[603] upper · Q9ProfileRows.mixed_one_hot(3) [equality, left ≤ right]
  ⟨[(236, 1), (237, 1), (238, 1), (239, 1), (240, 1), (241, 1), (242, 1), (243, 1), (244, 1), (245, 1)], 1⟩,
  -- 166 matrix[604] upper · Q9ProfileRows.mixed_chosen(false, 3) [equality, left ≤ right]
  ⟨[(3, 1), (236, -1), (237, -1), (238, -1), (239, -1), (240, -1), (241, -2), (242, -2), (243, -3), (244, -4), (245, -5)], 0⟩,
  -- 167 matrix[605] upper · Q9ProfileRows.mixed_chosen(true, 3) [equality, left ≤ right]
  ⟨[(19, 1), (236, -1), (237, -2), (238, -3), (239, -4), (240, -5), (241, -1), (242, -2), (243, -1), (244, -1), (245, -1)], 0⟩,
  -- 168 matrix[606] upper · Q9ProfileRows.mixed_opposite_cap(3)
  ⟨[(35, 1), (51, 1), (236, -15), (237, -14), (238, -13), (239, -11), (240, -9), (241, -14), (242, -13), (243, -13), (244, -11), (245, -9)], 0⟩,
  -- 169 matrix[608] upper · Q9ProfileRows.mixed_one_hot(4) [equality, left ≤ right]
  ⟨[(246, 1), (247, 1), (248, 1), (249, 1), (250, 1), (251, 1), (252, 1), (253, 1), (254, 1), (255, 1)], 1⟩,
  -- 170 matrix[609] upper · Q9ProfileRows.mixed_chosen(false, 4) [equality, left ≤ right]
  ⟨[(4, 1), (246, -1), (247, -1), (248, -1), (249, -1), (250, -1), (251, -2), (252, -2), (253, -3), (254, -4), (255, -5)], 0⟩,
  -- 171 matrix[610] upper · Q9ProfileRows.mixed_chosen(true, 4) [equality, left ≤ right]
  ⟨[(20, 1), (246, -1), (247, -2), (248, -3), (249, -4), (250, -5), (251, -1), (252, -2), (253, -1), (254, -1), (255, -1)], 0⟩,
  -- 172 matrix[611] upper · Q9ProfileRows.mixed_opposite_cap(4)
  ⟨[(36, 1), (52, 1), (246, -15), (247, -14), (248, -13), (249, -11), (250, -9), (251, -14), (252, -13), (253, -13), (254, -11), (255, -9)], 0⟩,
  -- 173 matrix[613] upper · Q9ProfileRows.mixed_one_hot(5) [equality, left ≤ right]
  ⟨[(256, 1), (257, 1), (258, 1), (259, 1), (260, 1), (261, 1), (262, 1), (263, 1), (264, 1), (265, 1)], 1⟩,
  -- 174 matrix[614] upper · Q9ProfileRows.mixed_chosen(false, 5) [equality, left ≤ right]
  ⟨[(5, 1), (256, -1), (257, -1), (258, -1), (259, -1), (260, -1), (261, -2), (262, -2), (263, -3), (264, -4), (265, -5)], 0⟩,
  -- 175 matrix[615] upper · Q9ProfileRows.mixed_chosen(true, 5) [equality, left ≤ right]
  ⟨[(21, 1), (256, -1), (257, -2), (258, -3), (259, -4), (260, -5), (261, -1), (262, -2), (263, -1), (264, -1), (265, -1)], 0⟩,
  -- 176 matrix[616] upper · Q9ProfileRows.mixed_opposite_cap(5)
  ⟨[(37, 1), (53, 1), (256, -15), (257, -14), (258, -13), (259, -11), (260, -9), (261, -14), (262, -13), (263, -13), (264, -11), (265, -9)], 0⟩,
  -- 177 matrix[617] upper · Q9ProfileRows.total_cap(6)
  ⟨[(6, 1), (22, 1), (38, 1), (54, 1)], 17⟩,
  -- 178 matrix[618] upper · Q9ProfileRows.exposed_joint_cap(false, 6)
  ⟨[(6, 2), (22, 2), (38, 1), (54, 1)], 29⟩,
  -- 179 matrix[620] upper · Q9ProfileRows.total_cap(7)
  ⟨[(7, 1), (23, 1), (39, 1), (55, 1)], 17⟩,
  -- 180 matrix[624] upper · Q9ProfileRows.mixed_one_hot(8) [equality, left ≤ right]
  ⟨[(266, 1), (267, 1), (268, 1), (269, 1), (270, 1), (271, 1), (272, 1), (273, 1), (274, 1), (275, 1)], 1⟩,
  -- 181 matrix[625] upper · Q9ProfileRows.mixed_chosen(false, 8) [equality, left ≤ right]
  ⟨[(8, 1), (266, -1), (267, -1), (268, -1), (269, -1), (270, -1), (271, -2), (272, -2), (273, -3), (274, -4), (275, -5)], 0⟩,
  -- 182 matrix[626] upper · Q9ProfileRows.mixed_chosen(true, 8) [equality, left ≤ right]
  ⟨[(24, 1), (266, -1), (267, -2), (268, -3), (269, -4), (270, -5), (271, -1), (272, -2), (273, -1), (274, -1), (275, -1)], 0⟩,
  -- 183 matrix[627] upper · Q9ProfileRows.mixed_opposite_cap(8)
  ⟨[(40, 1), (56, 1), (266, -15), (267, -14), (268, -13), (269, -11), (270, -9), (271, -14), (272, -13), (273, -13), (274, -11), (275, -9)], 0⟩,
  -- 184 matrix[629] upper · Q9ProfileRows.mixed_one_hot(9) [equality, left ≤ right]
  ⟨[(276, 1), (277, 1), (278, 1), (279, 1), (280, 1), (281, 1), (282, 1), (283, 1), (284, 1), (285, 1)], 1⟩,
  -- 185 matrix[630] upper · Q9ProfileRows.mixed_chosen(false, 9) [equality, left ≤ right]
  ⟨[(9, 1), (276, -1), (277, -1), (278, -1), (279, -1), (280, -1), (281, -2), (282, -2), (283, -3), (284, -4), (285, -5)], 0⟩,
  -- 186 matrix[631] upper · Q9ProfileRows.mixed_chosen(true, 9) [equality, left ≤ right]
  ⟨[(25, 1), (276, -1), (277, -2), (278, -3), (279, -4), (280, -5), (281, -1), (282, -2), (283, -1), (284, -1), (285, -1)], 0⟩,
  -- 187 matrix[632] upper · Q9ProfileRows.mixed_opposite_cap(9)
  ⟨[(41, 1), (57, 1), (276, -15), (277, -14), (278, -13), (279, -11), (280, -9), (281, -14), (282, -13), (283, -13), (284, -11), (285, -9)], 0⟩,
  -- 188 matrix[633] upper · Q9ProfileRows.total_cap(10)
  ⟨[(10, 1), (26, 1), (42, 1), (58, 1)], 17⟩,
  -- 189 matrix[634] upper · Q9ProfileRows.exposed_joint_cap(true, 10)
  ⟨[(10, 2), (26, 2), (42, 1), (58, 1)], 29⟩,
  -- 190 matrix[636] upper · Q9ProfileRows.total_cap(11)
  ⟨[(11, 1), (27, 1), (43, 1), (59, 1)], 17⟩,
  -- 191 matrix[639] upper · Q9ProfileRows.total_cap(12)
  ⟨[(12, 1), (28, 1), (44, 1), (60, 1)], 17⟩,
  -- 192 matrix[640] upper · Q9ProfileRows.exposed_joint_cap(true, 12)
  ⟨[(12, 2), (28, 2), (44, 1), (60, 1)], 29⟩,
  -- 193 matrix[642] upper · Q9ProfileRows.total_cap(13)
  ⟨[(13, 1), (29, 1), (45, 1), (61, 1)], 17⟩,
  -- 194 matrix[643] upper · Q9ProfileRows.exposed_joint_cap(true, 13)
  ⟨[(13, 2), (29, 2), (45, 1), (61, 1)], 29⟩,
  -- 195 matrix[646] upper · Q9ProfileRows.mixed_one_hot(14) [equality, left ≤ right]
  ⟨[(286, 1), (287, 1), (288, 1), (289, 1), (290, 1), (291, 1), (292, 1), (293, 1), (294, 1), (295, 1)], 1⟩,
  -- 196 matrix[647] upper · Q9ProfileRows.mixed_chosen(false, 14) [equality, left ≤ right]
  ⟨[(14, 1), (286, -1), (287, -1), (288, -1), (289, -1), (290, -1), (291, -2), (292, -2), (293, -3), (294, -4), (295, -5)], 0⟩,
  -- 197 matrix[648] upper · Q9ProfileRows.mixed_chosen(true, 14) [equality, left ≤ right]
  ⟨[(30, 1), (286, -1), (287, -2), (288, -3), (289, -4), (290, -5), (291, -1), (292, -2), (293, -1), (294, -1), (295, -1)], 0⟩,
  -- 198 matrix[649] upper · Q9ProfileRows.mixed_opposite_cap(14)
  ⟨[(46, 1), (62, 1), (286, -15), (287, -14), (288, -13), (289, -11), (290, -9), (291, -14), (292, -13), (293, -13), (294, -11), (295, -9)], 0⟩,
  -- 199 matrix[651] upper · Q9ProfileRows.mixed_one_hot(15) [equality, left ≤ right]
  ⟨[(296, 1), (297, 1), (298, 1), (299, 1), (300, 1), (301, 1), (302, 1), (303, 1), (304, 1), (305, 1)], 1⟩,
  -- 200 matrix[652] upper · Q9ProfileRows.mixed_chosen(false, 15) [equality, left ≤ right]
  ⟨[(15, 1), (296, -1), (297, -1), (298, -1), (299, -1), (300, -1), (301, -2), (302, -2), (303, -3), (304, -4), (305, -5)], 0⟩,
  -- 201 matrix[653] upper · Q9ProfileRows.mixed_chosen(true, 15) [equality, left ≤ right]
  ⟨[(31, 1), (296, -1), (297, -2), (298, -3), (299, -4), (300, -5), (301, -1), (302, -2), (303, -1), (304, -1), (305, -1)], 0⟩,
  -- 202 matrix[654] upper · Q9ProfileRows.mixed_opposite_cap(15)
  ⟨[(47, 1), (63, 1), (296, -15), (297, -14), (298, -13), (299, -11), (300, -9), (301, -14), (302, -13), (303, -13), (304, -11), (305, -9)], 0⟩,
  -- 203 matrix[656] upper · Q9ProfileRows.exposure_link(false, 0, 1)
  ⟨[(230, 1), (306, -1)], 0⟩,
  -- 204 matrix[657] upper · Q9ProfileRows.exposure_link(false, 0, 2)
  ⟨[(250, 1), (306, -1)], 0⟩,
  -- 205 matrix[658] upper · Q9ProfileRows.exposure_cap(false, 0)
  ⟨[(0, 1), (306, 6)], 14⟩,
  -- 206 matrix[660] upper · Q9ProfileRows.exposure_link(false, 1, 1)
  ⟨[(240, 1), (307, -1)], 0⟩,
  -- 207 matrix[662] upper · Q9ProfileRows.exposure_cap(false, 1)
  ⟨[(1, 1), (307, 6)], 14⟩,
  -- 208 matrix[663] upper · Q9ProfileRows.exposure_link(false, 6, 2)
  ⟨[(230, 1), (308, -1)], 0⟩,
  -- 209 matrix[664] upper · Q9ProfileRows.exposure_link(false, 6, 1)
  ⟨[(250, 1), (308, -1)], 0⟩,
  -- 210 matrix[666] upper · Q9ProfileRows.exposure_cap(false, 6)
  ⟨[(6, 1), (308, 6)], 14⟩,
  -- 211 matrix[667] upper · Q9ProfileRows.exposure_link(false, 7, 2)
  ⟨[(240, 1), (309, -1)], 0⟩,
  -- 212 matrix[668] upper · Q9ProfileRows.exposure_link(false, 7, 1)
  ⟨[(260, 1), (309, -1)], 0⟩,
  -- 213 matrix[670] upper · Q9ProfileRows.exposure_cap(false, 7)
  ⟨[(7, 1), (309, 6)], 14⟩,
  -- 214 matrix[671] upper · Q9ProfileRows.exposure_link(true, 10, 1)
  ⟨[(275, 1), (310, -1)], 0⟩,
  -- 215 matrix[673] upper · Q9ProfileRows.exposure_link(true, 10, 2)
  ⟨[(295, 1), (310, -1)], 0⟩,
  -- 216 matrix[674] upper · Q9ProfileRows.exposure_cap(true, 10)
  ⟨[(26, 1), (310, 6)], 14⟩,
  -- 217 matrix[675] upper · Q9ProfileRows.exposure_link(true, 11, 1)
  ⟨[(285, 1), (311, -1)], 0⟩,
  -- 218 matrix[677] upper · Q9ProfileRows.exposure_link(true, 11, 2)
  ⟨[(305, 1), (311, -1)], 0⟩,
  -- 219 matrix[678] upper · Q9ProfileRows.exposure_cap(true, 11)
  ⟨[(27, 1), (311, 6)], 14⟩,
  -- 220 matrix[679] upper · Q9ProfileRows.exposure_link(true, 12, 2)
  ⟨[(275, 1), (312, -1)], 0⟩,
  -- 221 matrix[680] upper · Q9ProfileRows.exposure_link(true, 12, 3)
  ⟨[(255, 1), (312, -1)], 0⟩,
  -- 222 matrix[681] upper · Q9ProfileRows.exposure_link(true, 12, 1)
  ⟨[(295, 1), (312, -1)], 0⟩,
  -- 223 matrix[682] upper · Q9ProfileRows.exposure_cap(true, 12)
  ⟨[(28, 1), (312, 6)], 14⟩,
  -- 224 matrix[683] upper · Q9ProfileRows.exposure_link(true, 13, 2)
  ⟨[(285, 1), (313, -1)], 0⟩,
  -- 225 matrix[685] upper · Q9ProfileRows.exposure_link(true, 13, 1)
  ⟨[(305, 1), (313, -1)], 0⟩,
  -- 226 matrix[686] upper · Q9ProfileRows.exposure_cap(true, 13)
  ⟨[(29, 1), (313, 6)], 14⟩,
  -- 227 matrix[690] upper · Q9ProfileRows.midpoint_caps.1(0, 12, 4, 2, 3)
  ⟨[(0, 1), (28, 1), (36, 1), (52, 1)], 32⟩,
  -- 228 matrix[704] upper · Q9ProfileRows.midpoint_caps.2(0, 10, 2, 1, 3)
  ⟨[(0, 2), (2, 2), (10, 2), (16, 2), (18, 2), (26, 2), (32, 1), (34, 1), (42, 1), (48, 1), (50, 1), (58, 1)], 76⟩,
  -- 229 matrix[705] upper · Q9ProfileRows.midpoint_caps.2(0, 12, 8, 3, 2)
  ⟨[(0, 2), (8, 2), (12, 2), (16, 2), (24, 2), (28, 2), (32, 1), (40, 1), (44, 1), (48, 1), (56, 1), (60, 1)], 76⟩,
  -- 230 matrix[707] upper · Q9ProfileRows.midpoint_caps.2(1, 11, 9, 3, 1)
  ⟨[(1, 2), (9, 2), (11, 2), (17, 2), (25, 2), (27, 2), (33, 1), (41, 1), (43, 1), (49, 1), (57, 1), (59, 1)], 76⟩,
  -- 231 matrix[709] upper · Q9ProfileRows.midpoint_caps.2(1, 13, 9, 3, 2)
  ⟨[(1, 2), (9, 2), (13, 2), (17, 2), (25, 2), (29, 2), (33, 1), (41, 1), (45, 1), (49, 1), (57, 1), (61, 1)], 76⟩,
  -- 232 matrix[712] upper · Q9ProfileRows.midpoint_caps.2(6, 10, 14, 3, 2)
  ⟨[(6, 2), (10, 2), (14, 2), (22, 2), (26, 2), (30, 2), (38, 1), (42, 1), (46, 1), (54, 1), (58, 1), (62, 1)], 76⟩,
  -- 233 matrix[714] upper · Q9ProfileRows.midpoint_caps.2(6, 12, 14, 3, 1)
  ⟨[(6, 2), (12, 2), (14, 2), (22, 2), (28, 2), (30, 2), (38, 1), (44, 1), (46, 1), (54, 1), (60, 1), (62, 1)], 76⟩,
  -- 234 matrix[715] upper · Q9ProfileRows.midpoint_caps.2(7, 11, 3, 2, 3)
  ⟨[(3, 2), (7, 2), (11, 2), (19, 2), (23, 2), (27, 2), (35, 1), (39, 1), (43, 1), (51, 1), (55, 1), (59, 1)], 76⟩,
  -- 235 matrix[716] upper · Q9ProfileRows.midpoint_caps.2(7, 11, 15, 3, 2)
  ⟨[(7, 2), (11, 2), (15, 2), (23, 2), (27, 2), (31, 2), (39, 1), (43, 1), (47, 1), (55, 1), (59, 1), (63, 1)], 76⟩,
  -- 236 matrix[717] upper · Q9ProfileRows.midpoint_caps.2(7, 13, 5, 1, 3)
  ⟨[(5, 2), (7, 2), (13, 2), (21, 2), (23, 2), (29, 2), (37, 1), (39, 1), (45, 1), (53, 1), (55, 1), (61, 1)], 76⟩,
  -- 237 matrix[718] upper · Q9ProfileRows.midpoint_caps.2(7, 13, 15, 3, 1)
  ⟨[(7, 2), (13, 2), (15, 2), (23, 2), (29, 2), (31, 2), (39, 1), (45, 1), (47, 1), (55, 1), (61, 1), (63, 1)], 76⟩,
  -- 238 matrix[727] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 0, 2)
  ⟨[(0, 1), (52, 1)], 16⟩,
  -- 239 matrix[730] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 0, 3)
  ⟨[(0, 1), (56, 1)], 16⟩,
  -- 240 matrix[796] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 6, 1)
  ⟨[(6, 1), (52, 1)], 16⟩,
  -- 241 matrix[919] upper · Q9ProfileRows.mixed_free_selector(false, 4)
  ⟨[(4, -3), (68, 1), (255, 3)], 0⟩,
  -- 242 matrix[922] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 4)
  ⟨[(36, 2), (68, -1), (255, 32)], 32⟩,
  -- 243 matrix[927] upper · Q9ProfileRows.mixed_free_selector(false, 8)
  ⟨[(8, -3), (72, 1), (275, 3)], 0⟩,
  -- 244 matrix[928] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 8)
  ⟨[(56, 1), (266, -9), (267, -9), (268, -9), (269, -9), (270, -9), (271, -8), (272, -8), (273, -7), (274, -3), (275, -3)], 0⟩,
  -- 245 matrix[932] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 9)
  ⟨[(57, 1), (276, -9), (277, -9), (278, -9), (279, -9), (280, -9), (281, -8), (282, -8), (283, -7), (284, -3), (285, -3)], 0⟩,
  -- 246 matrix[936] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 14)
  ⟨[(62, 1), (286, -9), (287, -9), (288, -9), (289, -9), (290, -9), (291, -8), (292, -8), (293, -7), (294, -3), (295, -3)], 0⟩,
  -- 247 matrix[940] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 15)
  ⟨[(63, 1), (296, -9), (297, -9), (298, -9), (299, -9), (300, -9), (301, -8), (302, -8), (303, -7), (304, -3), (305, -3)], 0⟩,
  -- 248 matrix[1082] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 10, 3)
  ⟨[(26, 1), (34, 1)], 16⟩,
  -- 249 matrix[1091] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 11, 2)
  ⟨[(27, 1), (47, 1)], 16⟩,
  -- 250 matrix[1094] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 11, 3)
  ⟨[(27, 1), (35, 1)], 16⟩,
  -- 251 matrix[1106] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 12, 3)
  ⟨[(28, 1), (36, 1)], 16⟩,
  -- 252 matrix[1112] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 13, 1)
  ⟨[(29, 1), (47, 1)], 16⟩,
  -- 253 matrix[1118] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 13, 3)
  ⟨[(29, 1), (37, 1)], 16⟩,
  -- 254 matrix[1144] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 2)
  ⟨[(34, 1), (226, -9), (227, -8), (228, -7), (229, -3), (230, -3), (231, -9), (232, -8), (233, -9), (234, -9), (235, -9)], 0⟩,
  -- 255 matrix[1148] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 3)
  ⟨[(35, 1), (236, -9), (237, -8), (238, -7), (239, -3), (240, -3), (241, -9), (242, -8), (243, -9), (244, -9), (245, -9)], 0⟩,
  -- 256 matrix[1152] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 4)
  ⟨[(36, 1), (246, -9), (247, -8), (248, -7), (249, -3), (250, -3), (251, -9), (252, -8), (253, -9), (254, -9), (255, -9)], 0⟩,
  -- 257 matrix[1156] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 5)
  ⟨[(37, 1), (256, -9), (257, -8), (258, -7), (259, -3), (260, -3), (261, -9), (262, -8), (263, -9), (264, -9), (265, -9)], 0⟩,
  -- 258 matrix[1182] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.2(true, 13, 1)
  ⟨[(29, 2), (45, 2), (61, 1)], 29⟩,
  -- 259 root lower column 30 · Q9ProfileRows.chosen_lower_mixed for .chosen true 14
  ⟨[(30, -1)], -1⟩,
  -- 260 root lower column 42 · Q9ProfileRows.eval_nonneg for .opposite false 10
  ⟨[(42, -1)], 0⟩,
  -- 261 root lower column 43 · Q9ProfileRows.eval_nonneg for .opposite false 11
  ⟨[(43, -1)], 0⟩,
  -- 262 root lower column 44 · Q9ProfileRows.eval_nonneg for .opposite false 12
  ⟨[(44, -1)], 0⟩,
  -- 263 root lower column 45 · Q9ProfileRows.eval_nonneg for .opposite false 13
  ⟨[(45, -1)], 0⟩,
  -- 264 root lower column 48 · Q9ProfileRows.eval_nonneg for .opposite true 0
  ⟨[(48, -1)], 0⟩,
  -- 265 root lower column 49 · Q9ProfileRows.eval_nonneg for .opposite true 1
  ⟨[(49, -1)], 0⟩,
  -- 266 root lower column 54 · Q9ProfileRows.eval_nonneg for .opposite true 6
  ⟨[(54, -1)], 0⟩,
  -- 267 root lower column 55 · Q9ProfileRows.eval_nonneg for .opposite true 7
  ⟨[(55, -1)], 0⟩,
  -- 268 root lower column 105 · Q9ProfileRows.eval_nonneg for .edge false 2 1
  ⟨[(105, -1)], 0⟩,
  -- 269 root lower column 106 · Q9ProfileRows.eval_nonneg for .edge false 2 2
  ⟨[(106, -1)], 0⟩,
  -- 270 root lower column 109 · Q9ProfileRows.eval_nonneg for .edge false 3 1
  ⟨[(109, -1)], 0⟩,
  -- 271 root lower column 110 · Q9ProfileRows.eval_nonneg for .edge false 3 2
  ⟨[(110, -1)], 0⟩,
  -- 272 root lower column 113 · Q9ProfileRows.eval_nonneg for .edge false 4 1
  ⟨[(113, -1)], 0⟩,
  -- 273 root lower column 114 · Q9ProfileRows.eval_nonneg for .edge false 4 2
  ⟨[(114, -1)], 0⟩,
  -- 274 root lower column 115 · Q9ProfileRows.eval_nonneg for .edge false 4 3
  ⟨[(115, -1)], 0⟩,
  -- 275 root lower column 116 · Q9ProfileRows.eval_nonneg for .edge false 5 0
  ⟨[(116, -1)], 0⟩,
  -- 276 root lower column 117 · Q9ProfileRows.eval_nonneg for .edge false 5 1
  ⟨[(117, -1)], 0⟩,
  -- 277 root lower column 118 · Q9ProfileRows.eval_nonneg for .edge false 5 2
  ⟨[(118, -1)], 0⟩,
  -- 278 root lower column 119 · Q9ProfileRows.eval_nonneg for .edge false 5 3
  ⟨[(119, -1)], 0⟩,
  -- 279 root lower column 129 · Q9ProfileRows.eval_nonneg for .edge false 8 1
  ⟨[(129, -1)], 0⟩,
  -- 280 root lower column 130 · Q9ProfileRows.eval_nonneg for .edge false 8 2
  ⟨[(130, -1)], 0⟩,
  -- 281 root lower column 131 · Q9ProfileRows.eval_nonneg for .edge false 8 3
  ⟨[(131, -1)], 0⟩,
  -- 282 root lower column 133 · Q9ProfileRows.eval_nonneg for .edge false 9 1
  ⟨[(133, -1)], 0⟩,
  -- 283 root lower column 134 · Q9ProfileRows.eval_nonneg for .edge false 9 2
  ⟨[(134, -1)], 0⟩,
  -- 284 root lower column 135 · Q9ProfileRows.eval_nonneg for .edge false 9 3
  ⟨[(135, -1)], 0⟩,
  -- 285 root lower column 137 · Q9ProfileRows.eval_nonneg for .edge false 10 1
  ⟨[(137, -1)], 0⟩,
  -- 286 root lower column 138 · Q9ProfileRows.eval_nonneg for .edge false 10 2
  ⟨[(138, -1)], 0⟩,
  -- 287 root lower column 139 · Q9ProfileRows.eval_nonneg for .edge false 10 3
  ⟨[(139, -1)], 0⟩,
  -- 288 root lower column 141 · Q9ProfileRows.eval_nonneg for .edge false 11 1
  ⟨[(141, -1)], 0⟩,
  -- 289 root lower column 142 · Q9ProfileRows.eval_nonneg for .edge false 11 2
  ⟨[(142, -1)], 0⟩,
  -- 290 root lower column 143 · Q9ProfileRows.eval_nonneg for .edge false 11 3
  ⟨[(143, -1)], 0⟩,
  -- 291 root lower column 144 · Q9ProfileRows.eval_nonneg for .edge false 12 0
  ⟨[(144, -1)], 0⟩,
  -- 292 root lower column 145 · Q9ProfileRows.eval_nonneg for .edge false 12 1
  ⟨[(145, -1)], 0⟩,
  -- 293 root lower column 146 · Q9ProfileRows.eval_nonneg for .edge false 12 2
  ⟨[(146, -1)], 0⟩,
  -- 294 root lower column 147 · Q9ProfileRows.eval_nonneg for .edge false 12 3
  ⟨[(147, -1)], 0⟩,
  -- 295 root lower column 149 · Q9ProfileRows.eval_nonneg for .edge false 13 1
  ⟨[(149, -1)], 0⟩,
  -- 296 root lower column 150 · Q9ProfileRows.eval_nonneg for .edge false 13 2
  ⟨[(150, -1)], 0⟩,
  -- 297 root lower column 151 · Q9ProfileRows.eval_nonneg for .edge false 13 3
  ⟨[(151, -1)], 0⟩,
  -- 298 root lower column 154 · Q9ProfileRows.eval_nonneg for .edge false 14 2
  ⟨[(154, -1)], 0⟩,
  -- 299 root lower column 155 · Q9ProfileRows.eval_nonneg for .edge false 14 3
  ⟨[(155, -1)], 0⟩,
  -- 300 root lower column 158 · Q9ProfileRows.eval_nonneg for .edge false 15 2
  ⟨[(158, -1)], 0⟩,
  -- 301 root lower column 159 · Q9ProfileRows.eval_nonneg for .edge false 15 3
  ⟨[(159, -1)], 0⟩,
  -- 302 root lower column 169 · Q9ProfileRows.eval_nonneg for .edge true 2 1
  ⟨[(169, -1)], 0⟩,
  -- 303 root lower column 170 · Q9ProfileRows.eval_nonneg for .edge true 2 2
  ⟨[(170, -1)], 0⟩,
  -- 304 root lower column 171 · Q9ProfileRows.eval_nonneg for .edge true 2 3
  ⟨[(171, -1)], 0⟩,
  -- 305 root lower column 173 · Q9ProfileRows.eval_nonneg for .edge true 3 1
  ⟨[(173, -1)], 0⟩,
  -- 306 root lower column 174 · Q9ProfileRows.eval_nonneg for .edge true 3 2
  ⟨[(174, -1)], 0⟩,
  -- 307 root lower column 175 · Q9ProfileRows.eval_nonneg for .edge true 3 3
  ⟨[(175, -1)], 0⟩,
  -- 308 root lower column 177 · Q9ProfileRows.eval_nonneg for .edge true 4 1
  ⟨[(177, -1)], 0⟩,
  -- 309 root lower column 178 · Q9ProfileRows.eval_nonneg for .edge true 4 2
  ⟨[(178, -1)], 0⟩,
  -- 310 root lower column 181 · Q9ProfileRows.eval_nonneg for .edge true 5 1
  ⟨[(181, -1)], 0⟩,
  -- 311 root lower column 182 · Q9ProfileRows.eval_nonneg for .edge true 5 2
  ⟨[(182, -1)], 0⟩,
  -- 312 root lower column 193 · Q9ProfileRows.eval_nonneg for .edge true 8 1
  ⟨[(193, -1)], 0⟩,
  -- 313 root lower column 195 · Q9ProfileRows.eval_nonneg for .edge true 8 3
  ⟨[(195, -1)], 0⟩,
  -- 314 root lower column 197 · Q9ProfileRows.eval_nonneg for .edge true 9 1
  ⟨[(197, -1)], 0⟩,
  -- 315 root lower column 199 · Q9ProfileRows.eval_nonneg for .edge true 9 3
  ⟨[(199, -1)], 0⟩,
  -- 316 root lower column 218 · Q9ProfileRows.eval_nonneg for .edge true 14 2
  ⟨[(218, -1)], 0⟩,
  -- 317 root lower column 219 · Q9ProfileRows.eval_nonneg for .edge true 14 3
  ⟨[(219, -1)], 0⟩,
  -- 318 root lower column 222 · Q9ProfileRows.eval_nonneg for .edge true 15 2
  ⟨[(222, -1)], 0⟩,
  -- 319 root lower column 223 · Q9ProfileRows.eval_nonneg for .edge true 15 3
  ⟨[(223, -1)], 0⟩,
  -- 320 root lower column 226 · Q9ProfileRows.eval_nonneg for .mix 2 1 1
  ⟨[(226, -1)], 0⟩,
  -- 321 root lower column 227 · Q9ProfileRows.eval_nonneg for .mix 2 1 2
  ⟨[(227, -1)], 0⟩,
  -- 322 root lower column 228 · Q9ProfileRows.eval_nonneg for .mix 2 1 3
  ⟨[(228, -1)], 0⟩,
  -- 323 root lower column 231 · Q9ProfileRows.eval_nonneg for .mix 2 2 1
  ⟨[(231, -1)], 0⟩,
  -- 324 root lower column 232 · Q9ProfileRows.eval_nonneg for .mix 2 2 2
  ⟨[(232, -1)], 0⟩,
  -- 325 root lower column 233 · Q9ProfileRows.eval_nonneg for .mix 2 3 1
  ⟨[(233, -1)], 0⟩,
  -- 326 root lower column 234 · Q9ProfileRows.eval_nonneg for .mix 2 4 1
  ⟨[(234, -1)], 0⟩,
  -- 327 root lower column 236 · Q9ProfileRows.eval_nonneg for .mix 3 1 1
  ⟨[(236, -1)], 0⟩,
  -- 328 root lower column 237 · Q9ProfileRows.eval_nonneg for .mix 3 1 2
  ⟨[(237, -1)], 0⟩,
  -- 329 root lower column 238 · Q9ProfileRows.eval_nonneg for .mix 3 1 3
  ⟨[(238, -1)], 0⟩,
  -- 330 root lower column 241 · Q9ProfileRows.eval_nonneg for .mix 3 2 1
  ⟨[(241, -1)], 0⟩,
  -- 331 root lower column 242 · Q9ProfileRows.eval_nonneg for .mix 3 2 2
  ⟨[(242, -1)], 0⟩,
  -- 332 root lower column 243 · Q9ProfileRows.eval_nonneg for .mix 3 3 1
  ⟨[(243, -1)], 0⟩,
  -- 333 root lower column 244 · Q9ProfileRows.eval_nonneg for .mix 3 4 1
  ⟨[(244, -1)], 0⟩,
  -- 334 root lower column 246 · Q9ProfileRows.eval_nonneg for .mix 4 1 1
  ⟨[(246, -1)], 0⟩,
  -- 335 root lower column 247 · Q9ProfileRows.eval_nonneg for .mix 4 1 2
  ⟨[(247, -1)], 0⟩,
  -- 336 root lower column 248 · Q9ProfileRows.eval_nonneg for .mix 4 1 3
  ⟨[(248, -1)], 0⟩,
  -- 337 root lower column 249 · Q9ProfileRows.eval_nonneg for .mix 4 1 4
  ⟨[(249, -1)], 0⟩,
  -- 338 root lower column 251 · Q9ProfileRows.eval_nonneg for .mix 4 2 1
  ⟨[(251, -1)], 0⟩,
  -- 339 root lower column 252 · Q9ProfileRows.eval_nonneg for .mix 4 2 2
  ⟨[(252, -1)], 0⟩,
  -- 340 root lower column 253 · Q9ProfileRows.eval_nonneg for .mix 4 3 1
  ⟨[(253, -1)], 0⟩,
  -- 341 root lower column 254 · Q9ProfileRows.eval_nonneg for .mix 4 4 1
  ⟨[(254, -1)], 0⟩,
  -- 342 root lower column 255 · Q9ProfileRows.eval_nonneg for .mix 4 5 1
  ⟨[(255, -1)], 0⟩,
  -- 343 root lower column 256 · Q9ProfileRows.eval_nonneg for .mix 5 1 1
  ⟨[(256, -1)], 0⟩,
  -- 344 root lower column 257 · Q9ProfileRows.eval_nonneg for .mix 5 1 2
  ⟨[(257, -1)], 0⟩,
  -- 345 root lower column 258 · Q9ProfileRows.eval_nonneg for .mix 5 1 3
  ⟨[(258, -1)], 0⟩,
  -- 346 root lower column 259 · Q9ProfileRows.eval_nonneg for .mix 5 1 4
  ⟨[(259, -1)], 0⟩,
  -- 347 root lower column 261 · Q9ProfileRows.eval_nonneg for .mix 5 2 1
  ⟨[(261, -1)], 0⟩,
  -- 348 root lower column 262 · Q9ProfileRows.eval_nonneg for .mix 5 2 2
  ⟨[(262, -1)], 0⟩,
  -- 349 root lower column 263 · Q9ProfileRows.eval_nonneg for .mix 5 3 1
  ⟨[(263, -1)], 0⟩,
  -- 350 root lower column 264 · Q9ProfileRows.eval_nonneg for .mix 5 4 1
  ⟨[(264, -1)], 0⟩,
  -- 351 root lower column 266 · Q9ProfileRows.eval_nonneg for .mix 8 1 1
  ⟨[(266, -1)], 0⟩,
  -- 352 root lower column 267 · Q9ProfileRows.eval_nonneg for .mix 8 1 2
  ⟨[(267, -1)], 0⟩,
  -- 353 root lower column 268 · Q9ProfileRows.eval_nonneg for .mix 8 1 3
  ⟨[(268, -1)], 0⟩,
  -- 354 root lower column 269 · Q9ProfileRows.eval_nonneg for .mix 8 1 4
  ⟨[(269, -1)], 0⟩,
  -- 355 root lower column 271 · Q9ProfileRows.eval_nonneg for .mix 8 2 1
  ⟨[(271, -1)], 0⟩,
  -- 356 root lower column 272 · Q9ProfileRows.eval_nonneg for .mix 8 2 2
  ⟨[(272, -1)], 0⟩,
  -- 357 root lower column 273 · Q9ProfileRows.eval_nonneg for .mix 8 3 1
  ⟨[(273, -1)], 0⟩,
  -- 358 root lower column 274 · Q9ProfileRows.eval_nonneg for .mix 8 4 1
  ⟨[(274, -1)], 0⟩,
  -- 359 root lower column 276 · Q9ProfileRows.eval_nonneg for .mix 9 1 1
  ⟨[(276, -1)], 0⟩,
  -- 360 root lower column 277 · Q9ProfileRows.eval_nonneg for .mix 9 1 2
  ⟨[(277, -1)], 0⟩,
  -- 361 root lower column 278 · Q9ProfileRows.eval_nonneg for .mix 9 1 3
  ⟨[(278, -1)], 0⟩,
  -- 362 root lower column 279 · Q9ProfileRows.eval_nonneg for .mix 9 1 4
  ⟨[(279, -1)], 0⟩,
  -- 363 root lower column 281 · Q9ProfileRows.eval_nonneg for .mix 9 2 1
  ⟨[(281, -1)], 0⟩,
  -- 364 root lower column 282 · Q9ProfileRows.eval_nonneg for .mix 9 2 2
  ⟨[(282, -1)], 0⟩,
  -- 365 root lower column 283 · Q9ProfileRows.eval_nonneg for .mix 9 3 1
  ⟨[(283, -1)], 0⟩,
  -- 366 root lower column 284 · Q9ProfileRows.eval_nonneg for .mix 9 4 1
  ⟨[(284, -1)], 0⟩,
  -- 367 root lower column 286 · Q9ProfileRows.eval_nonneg for .mix 14 1 1
  ⟨[(286, -1)], 0⟩,
  -- 368 root lower column 287 · Q9ProfileRows.eval_nonneg for .mix 14 1 2
  ⟨[(287, -1)], 0⟩,
  -- 369 root lower column 288 · Q9ProfileRows.eval_nonneg for .mix 14 1 3
  ⟨[(288, -1)], 0⟩,
  -- 370 root lower column 289 · Q9ProfileRows.eval_nonneg for .mix 14 1 4
  ⟨[(289, -1)], 0⟩,
  -- 371 root lower column 291 · Q9ProfileRows.eval_nonneg for .mix 14 2 1
  ⟨[(291, -1)], 0⟩,
  -- 372 root lower column 292 · Q9ProfileRows.eval_nonneg for .mix 14 2 2
  ⟨[(292, -1)], 0⟩,
  -- 373 root lower column 293 · Q9ProfileRows.eval_nonneg for .mix 14 3 1
  ⟨[(293, -1)], 0⟩,
  -- 374 root lower column 294 · Q9ProfileRows.eval_nonneg for .mix 14 4 1
  ⟨[(294, -1)], 0⟩,
  -- 375 root lower column 296 · Q9ProfileRows.eval_nonneg for .mix 15 1 1
  ⟨[(296, -1)], 0⟩,
  -- 376 root lower column 297 · Q9ProfileRows.eval_nonneg for .mix 15 1 2
  ⟨[(297, -1)], 0⟩,
  -- 377 root lower column 298 · Q9ProfileRows.eval_nonneg for .mix 15 1 3
  ⟨[(298, -1)], 0⟩,
  -- 378 root lower column 299 · Q9ProfileRows.eval_nonneg for .mix 15 1 4
  ⟨[(299, -1)], 0⟩,
  -- 379 root lower column 301 · Q9ProfileRows.eval_nonneg for .mix 15 2 1
  ⟨[(301, -1)], 0⟩,
  -- 380 root lower column 302 · Q9ProfileRows.eval_nonneg for .mix 15 2 2
  ⟨[(302, -1)], 0⟩,
  -- 381 root lower column 303 · Q9ProfileRows.eval_nonneg for .mix 15 3 1
  ⟨[(303, -1)], 0⟩,
  -- 382 root lower column 304 · Q9ProfileRows.eval_nonneg for .mix 15 4 1
  ⟨[(304, -1)], 0⟩,
  -- 383 root upper column 10 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 10
  ⟨[(10, 1)], 0⟩,
  -- 384 root upper column 11 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 11
  ⟨[(11, 1)], 0⟩,
  -- 385 root upper column 12 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 12
  ⟨[(12, 1)], 0⟩,
  -- 386 root upper column 13 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 13
  ⟨[(13, 1)], 0⟩,
  -- 387 root upper column 16 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 0
  ⟨[(16, 1)], 0⟩,
  -- 388 root upper column 17 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 1
  ⟨[(17, 1)], 0⟩,
  -- 389 root upper column 22 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 6
  ⟨[(22, 1)], 0⟩,
  -- 390 root upper column 23 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 7
  ⟨[(23, 1)], 0⟩
]

private def node7 : Refutation 314 :=
  (.combination [
    (0, 19332), (1, 27288), (2, 14550), (3, 39420), (4, 2418), (6, 20046),
    (7, 8814), (17, 14), (22, 14), (30, 14), (33, 14), (35, 14),
    (38, 14), (42, 14), (47, 14), (69, 14), (75, 14), (82, 23640),
    (83, 4229), (84, 29), (85, 29), (86, 2915), (89, 1257), (90, 1245),
    (91, 1245), (94, 1257), (95, 1245), (96, 1245), (97, 1228), (98, 1228),
    (101, 1228), (102, 1228), (105, 1216), (106, 1216), (109, 1216), (110, 1216),
    (115, 1245), (116, 1257), (117, 1245), (120, 1245), (121, 1257), (122, 1245),
    (124, 1670), (125, 1670), (127, 4585), (129, 1670), (130, 1670), (132, 4585),
    (133, 1699), (134, 1699), (135, 58), (136, 58), (137, 5842), (138, 1699),
    (139, 1699), (140, 58), (141, 58), (142, 5842), (143, 1699), (144, 1699),
    (145, 58), (146, 58), (147, 5830), (148, 1699), (149, 1699), (150, 58),
    (151, 58), (152, 5830), (154, 1670), (155, 1670), (157, 4585), (159, 1670),
    (160, 1670), (162, 4585), (163, 86580), (164, 1575), (167, 72753), (168, 7272),
    (169, 14550), (171, 72753), (172, 7272), (173, 14550), (175, 149706), (176, 20088),
    (177, 27288), (179, 155961), (180, 15234), (181, 22434), (182, 3984), (186, 179499),
    (187, 18342), (188, 16926), (189, 7962), (190, 12297), (191, 2418), (192, 1002),
    (194, 109), (196, 915), (197, 2490), (199, 109), (201, 12297), (202, 2418),
    (203, 1002), (205, 197391), (206, 20046), (207, 18630), (208, 8814), (212, 14508),
    (213, 2418), (217, 42), (218, 14466), (219, 2418), (223, 2418), (224, 2418),
    (225, 806), (228, 2418), (229, 403), (233, 1978), (234, 6387), (235, 852),
    (236, 2024), (237, 6790), (238, 2830), (239, 5984), (240, 6387), (242, 2427),
    (244, 2015), (246, 2418), (250, 541), (251, 541), (252, 541), (253, 541),
    (260, 2427), (261, 2427), (262, 6822), (263, 2389), (266, 512), (267, 512),
    (268, 512), (269, 512), (278, 14), (279, 14), (280, 14), (282, 14),
    (283, 14), (284, 14), (308, 1199), (309, 1199), (310, 12), (311, 1199),
    (312, 1199), (313, 12), (314, 1187), (315, 1187), (316, 1187), (317, 1187),
    (326, 29088), (327, 16965), (328, 4842), (329, 21816), (330, 9693), (331, 14544),
    (332, 7272), (333, 29088), (334, 16965), (335, 4842), (336, 21816), (337, 9693),
    (338, 14544), (339, 7272), (340, 40932), (341, 20466), (344, 20844), (345, 378),
    (346, 756), (349, 37032), (350, 20971), (351, 4910), (353, 25782), (354, 9721),
    (355, 14532), (356, 7266), (357, 19932), (358, 10968), (359, 2004), (360, 1002),
    (361, 10093), (362, 1129), (363, 254), (365, 4008), (366, 3006), (367, 2004),
    (368, 1002), (369, 2131), (370, 1129), (371, 254), (373, 4008), (374, 3006),
    (375, 2004), (376, 1002), (377, 2131), (378, 1129), (379, 254), (381, 21636),
    (382, 11820), (383, 2004), (384, 1002), (385, 10945), (386, 1129), (387, 254),
    (389, 1503), (390, 2309), (391, 3898), (392, 1517), (393, 11334), (394, 9759),
    (395, 9759), (396, 9759)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node7_checked : check (⟨[(254, 1)], 0⟩ :: ⟨[(250, 1)], 0⟩ :: ⟨[(230, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: rows) node7 = true :=
  by decide +kernel

private def node8 : Refutation 314 :=
  (.combination [
    (0, 48240), (1, 29040), (2, 26880), (4, 19674), (6, 14040), (7, 5400),
    (12, 600), (14, 360), (15, 360), (18, 4140), (19, 360), (20, 360),
    (23, 2838), (24, 360), (25, 360), (26, 960), (27, 360), (28, 360),
    (29, 960), (31, 360), (32, 360), (34, 1440), (36, 360), (37, 360),
    (39, 1200), (40, 360), (41, 360), (44, 1200), (45, 360), (46, 360),
    (49, 1200), (50, 1878), (51, 3180), (52, 1878), (53, 1878), (54, 1302),
    (57, 3180), (58, 240), (59, 240), (62, 1878), (63, 240), (64, 240),
    (65, 480), (66, 480), (68, 2700), (70, 240), (71, 240), (72, 240),
    (74, 1638), (76, 240), (77, 240), (78, 240), (79, 240), (80, 240),
    (82, 17760), (86, 5640), (87, 520), (88, 520), (89, 3000), (90, 3240),
    (91, 3240), (92, 520), (93, 520), (94, 3000), (95, 3240), (96, 3240),
    (97, 3520), (98, 3520), (101, 3520), (102, 3520), (105, 3760), (106, 3760),
    (109, 3760), (110, 3760), (113, 520), (114, 520), (115, 3240), (116, 3000),
    (117, 3240), (118, 520), (119, 520), (120, 3240), (121, 3000), (122, 3240),
    (124, 1880), (125, 1880), (127, 8040), (129, 1880), (130, 1880), (132, 8040),
    (133, 2120), (134, 2120), (135, 240), (136, 240), (137, 11280), (138, 2120),
    (139, 2120), (140, 240), (141, 240), (142, 11280), (143, 1880), (144, 1880),
    (147, 11280), (148, 1880), (149, 1880), (152, 11280), (154, 1880), (155, 1880),
    (157, 8040), (159, 1880), (160, 1880), (162, 8040), (163, 58920), (164, 2170),
    (165, 3590), (166, 3876), (167, 136320), (168, 11520), (169, 26880), (171, 136320),
    (172, 11520), (173, 26880), (175, 129120), (176, 12960), (177, 29040), (179, 152160),
    (180, 12960), (181, 29040), (184, 2660), (185, 4844), (186, 117570), (187, 23580),
    (188, 12120), (190, 79812), (191, 15768), (192, 6912), (194, 1820), (196, 4868),
    (197, 5640), (200, 2652), (201, 57510), (202, 7120), (203, 6370), (204, 2060),
    (205, 109044), (206, 12928), (207, 10288), (208, 4019), (212, 23256), (213, 3876),
    (217, 3624), (218, 25440), (219, 4844), (221, 3000), (222, 500), (223, 10728),
    (224, 4890), (225, 2603), (230, 5040), (232, 840), (234, 720), (237, 2604),
    (238, 3820), (240, 720), (241, 772), (243, 144), (245, 2170), (249, 1302),
    (250, 3710), (251, 3276), (253, 945), (255, 945), (257, 6480), (260, 5760),
    (261, 5760), (263, 6480), (264, 240), (265, 1890), (285, 1878), (286, 1398),
    (287, 1638), (288, 1878), (289, 1638), (290, 1638), (297, 240), (298, 240),
    (300, 240), (304, 240), (306, 240), (308, 3000), (309, 3000), (311, 3000),
    (312, 3000), (314, 3240), (315, 3240), (316, 3240), (317, 3240), (318, 240),
    (320, 240), (322, 240), (324, 240), (326, 46080), (327, 24960), (328, 3840),
    (329, 34560), (330, 13440), (331, 23040), (332, 11520), (333, 46080), (334, 24960),
    (335, 3840), (336, 34560), (337, 13440), (338, 23040), (339, 11520), (340, 87120),
    (341, 58080), (342, 29040), (344, 74160), (345, 45120), (346, 61200), (348, 35280),
    (349, 51840), (350, 29280), (351, 6720), (352, 3600), (353, 38880), (354, 16320),
    (355, 25920), (356, 12960), (357, 48480), (358, 36360), (359, 24240), (360, 12120),
    (361, 28610), (362, 16490), (363, 8740), (365, 27648), (366, 20736), (367, 13824),
    (368, 6912), (369, 15156), (370, 8244), (371, 2664), (373, 13120), (374, 8810),
    (375, 4500), (376, 2250), (377, 8060), (378, 3750), (379, 3000), (381, 17038),
    (382, 10769), (383, 4500), (384, 2250), (385, 9074), (386, 2805), (387, 1110),
    (389, 6800), (390, 8546), (391, 12540), (392, 5838), (393, 18010), (394, 19716),
    (395, 15840), (396, 20684)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node8_checked : check (⟨[(254, -1)], -1⟩ :: ⟨[(250, 1)], 0⟩ :: ⟨[(230, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: rows) node8 = true :=
  by decide +kernel

private def node6 : Refutation 314 :=
  .split 254 0 node7 node8

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node6_checked : check (⟨[(250, 1)], 0⟩ :: ⟨[(230, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: rows) node6 = true :=
  Bool.and_eq_true_iff.mpr ⟨node7_checked, node8_checked⟩

private def node9 : Refutation 314 :=
  (.combination [
    (0, 12), (5, 2), (6, 1), (81, 2), (82, 1), (162, 9),
    (163, 1), (166, 21), (167, 2), (168, 2), (169, 1), (174, 21),
    (175, 2), (176, 2), (177, 1), (178, 21), (179, 2), (180, 2),
    (181, 1), (182, 1), (185, 21), (186, 2), (187, 2), (188, 1),
    (194, 1), (197, 1), (200, 21), (201, 2), (202, 2), (203, 1),
    (204, 21), (205, 2), (206, 2), (207, 1), (209, 6), (210, 1),
    (214, 6), (215, 1), (236, 1), (239, 1), (325, 2), (326, 1),
    (328, 1), (339, 2), (340, 1), (343, 1), (348, 2), (349, 1),
    (352, 1), (356, 2), (357, 1), (360, 1), (372, 2), (373, 1),
    (376, 1), (380, 2), (381, 1), (384, 1), (392, 1), (394, 1)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node9_checked : check (⟨[(250, -1)], -1⟩ :: ⟨[(230, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: rows) node9 = true :=
  by decide +kernel

private def node5 : Refutation 314 :=
  .split 250 0 node6 node9

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node5_checked : check (⟨[(230, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: rows) node5 = true :=
  Bool.and_eq_true_iff.mpr ⟨node6_checked, node9_checked⟩

private def node10 : Refutation 314 :=
  (.combination [
    (0, 12), (4, 2), (5, 1), (80, 2), (81, 1), (161, 9),
    (162, 1), (165, 21), (166, 2), (167, 2), (168, 1), (173, 21),
    (174, 2), (175, 2), (176, 1), (177, 21), (178, 2), (179, 2),
    (180, 1), (181, 1), (184, 21), (185, 2), (186, 2), (187, 1),
    (193, 1), (196, 1), (199, 21), (200, 2), (201, 2), (202, 1),
    (203, 21), (204, 2), (205, 2), (206, 1), (207, 6), (209, 1),
    (212, 6), (214, 1), (235, 1), (238, 1), (324, 2), (325, 1),
    (327, 1), (338, 2), (339, 1), (342, 1), (347, 2), (348, 1),
    (351, 1), (355, 2), (356, 1), (359, 1), (371, 2), (372, 1),
    (375, 1), (379, 2), (380, 1), (383, 1), (391, 1), (393, 1)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node10_checked : check (⟨[(230, -1)], -1⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: rows) node10 = true :=
  by decide +kernel

private def node4 : Refutation 314 :=
  .split 230 0 node5 node10

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node4_checked : check (⟨[(255, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: rows) node4 = true :=
  Bool.and_eq_true_iff.mpr ⟨node5_checked, node10_checked⟩

private def node11 : Refutation 314 :=
  (.combination [
    (0, 241075), (1, 21096), (3, 18836), (4, 5252), (7, 2264), (8, 2264),
    (9, 4780), (11, 2264), (12, 2264), (13, 4528), (15, 10880), (16, 2264),
    (17, 2264), (18, 4528), (19, 4528), (20, 10880), (23, 4780), (26, 4780),
    (29, 4528), (31, 6352), (36, 6352), (37, 2264), (38, 2264), (40, 4528),
    (41, 9560), (42, 2264), (43, 2264), (44, 4528), (45, 4528), (46, 9560),
    (47, 3836), (48, 3836), (49, 3836), (50, 3836), (54, 6100), (55, 4780),
    (56, 4780), (59, 6100), (60, 4780), (61, 4780), (62, 1572), (63, 1572),
    (64, 3208), (65, 4528), (67, 1572), (68, 1572), (70, 3208), (71, 4528),
    (72, 3208), (73, 2516), (74, 2516), (75, 1320), (76, 2516), (77, 2516),
    (78, 1320), (79, 18770), (80, 8208), (83, 638), (86, 22), (87, 638),
    (88, 638), (91, 22), (92, 638), (93, 638), (94, 22), (95, 22),
    (98, 22), (99, 22), (102, 638), (103, 638), (106, 638), (107, 638),
    (112, 638), (113, 22), (114, 638), (117, 638), (118, 22), (119, 638),
    (124, 638), (129, 638), (130, 616), (131, 616), (132, 616), (133, 616),
    (134, 1276), (135, 616), (136, 616), (137, 616), (138, 616), (139, 1276),
    (144, 1276), (149, 1276), (154, 638), (159, 638), (160, 81572), (161, 12044),
    (163, 12044), (164, 197778), (165, 18836), (166, 18836), (167, 9418), (168, 197778),
    (169, 18836), (170, 18836), (171, 9418), (172, 193701), (173, 22151), (174, 20684),
    (175, 7570), (176, 194082), (177, 18836), (178, 20684), (179, 7570), (180, 12044),
    (182, 12044), (183, 203610), (184, 30344), (185, 18770), (186, 4624), (187, 203610),
    (188, 30344), (189, 18770), (190, 4624), (191, 10056), (193, 10056), (194, 8208),
    (196, 8208), (198, 211200), (199, 26384), (200, 21080), (201, 7264), (202, 199650),
    (203, 26384), (204, 18770), (205, 6109), (218, 11856), (219, 1976), (221, 11856),
    (222, 1976), (224, 63372), (226, 10562), (227, 21096), (228, 2310), (229, 3901),
    (244, 1105), (245, 5633), (247, 4200), (248, 4200), (249, 1560), (250, 2715),
    (251, 4890), (253, 4890), (255, 1155), (256, 5506), (260, 1232), (262, 2310),
    (263, 24), (264, 24), (267, 3198), (268, 3198), (269, 3198), (270, 3198),
    (278, 4528), (282, 1572), (284, 1320), (285, 1572), (287, 1320), (297, 1320),
    (301, 252), (303, 252), (305, 22), (306, 22), (308, 22), (309, 22),
    (311, 638), (312, 638), (313, 638), (314, 638), (315, 616), (317, 616),
    (319, 616), (321, 616), (323, 18836), (324, 9418), (326, 9418), (330, 18836),
    (331, 9418), (333, 9418), (337, 37316), (338, 24202), (339, 11088), (340, 5544),
    (341, 22735), (342, 9621), (343, 8154), (344, 1143), (346, 29924), (347, 18042),
    (348, 6160), (349, 5544), (350, 18658), (351, 6776), (352, 7392), (353, 3696),
    (354, 47336), (355, 33190), (356, 19044), (357, 9522), (358, 25816), (359, 11670),
    (360, 4296), (362, 47336), (363, 33190), (364, 19044), (365, 9522), (366, 25816),
    (367, 11670), (368, 4296), (370, 40736), (371, 26920), (372, 13104), (373, 6552),
    (374, 23176), (375, 9360), (376, 5616), (378, 38426), (379, 25765), (380, 13104),
    (381, 6552), (382, 20866), (383, 8205), (384, 3306), (386, 24440), (387, 24440),
    (388, 23080), (389, 26288), (390, 8024), (391, 8024), (392, 8024), (393, 8024)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node11_checked : check (⟨[(255, -1)], -1⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: rows) node11 = true :=
  by decide +kernel

private def node3 : Refutation 314 :=
  .split 255 0 node4 node11

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node3_checked : check (⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: rows) node3 = true :=
  Bool.and_eq_true_iff.mpr ⟨node4_checked, node11_checked⟩

private def node12 : Refutation 314 :=
  (.combination [
    (0, 12), (2, 2), (3, 1), (78, 2), (79, 1), (159, 9),
    (161, 1), (163, 21), (164, 2), (165, 2), (166, 1), (171, 21),
    (172, 2), (173, 2), (174, 1), (175, 21), (176, 2), (177, 2),
    (178, 1), (180, 1), (182, 21), (183, 2), (184, 2), (185, 1),
    (190, 1), (193, 1), (197, 21), (198, 2), (199, 2), (200, 1),
    (201, 21), (202, 2), (203, 2), (204, 1), (216, 6), (218, 1),
    (222, 6), (225, 1), (233, 1), (236, 1), (322, 2), (323, 1),
    (325, 1), (336, 2), (337, 1), (340, 1), (345, 2), (346, 1),
    (349, 1), (353, 2), (354, 1), (357, 1), (369, 2), (370, 1),
    (373, 1), (377, 2), (378, 1), (381, 1), (385, 1), (387, 1)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node12_checked : check (⟨[(275, -1)], -1⟩ :: ⟨[(224, 1)], 24⟩ :: rows) node12 = true :=
  by decide +kernel

private def node2 : Refutation 314 :=
  .split 275 0 node3 node12

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node2_checked : check (⟨[(224, 1)], 24⟩ :: rows) node2 = true :=
  Bool.and_eq_true_iff.mpr ⟨node3_checked, node12_checked⟩

private def node13 : Refutation 314 :=
  (.combination [
    (0, 420), (1, 558), (2, 276), (3, 10), (4, 10), (8, 42),
    (9, 42), (10, 52), (14, 42), (15, 52), (19, 32), (20, 42),
    (22, 32), (23, 42), (26, 32), (27, 42), (31, 32), (32, 42),
    (35, 42), (36, 52), (40, 42), (41, 52), (45, 10), (47, 10),
    (50, 20), (51, 10), (55, 20), (56, 10), (60, 20), (61, 10),
    (65, 20), (66, 10), (71, 10), (74, 10), (77, 462), (78, 201),
    (79, 48), (80, 48), (81, 15), (84, 48), (85, 48), (86, 48),
    (89, 48), (90, 48), (91, 48), (94, 48), (95, 48), (98, 48),
    (99, 48), (102, 48), (103, 48), (106, 48), (107, 48), (110, 48),
    (111, 48), (112, 48), (115, 48), (116, 48), (117, 48), (118, 33),
    (121, 33), (123, 33), (126, 33), (128, 15), (129, 15), (130, 96),
    (131, 96), (132, 30), (133, 15), (134, 15), (135, 96), (136, 96),
    (137, 30), (138, 15), (139, 15), (140, 96), (141, 96), (142, 30),
    (143, 15), (144, 15), (145, 96), (146, 96), (147, 30), (148, 33),
    (151, 33), (153, 33), (156, 33), (158, 2100), (159, 432), (161, 432),
    (162, 4851), (163, 462), (164, 462), (165, 231), (166, 4851), (167, 462),
    (168, 462), (169, 231), (170, 4851), (171, 462), (172, 462), (173, 231),
    (174, 4851), (175, 462), (176, 462), (177, 231), (178, 432), (180, 432),
    (181, 6039), (182, 588), (183, 561), (184, 276), (185, 6039), (186, 588),
    (187, 561), (188, 276), (189, 246), (191, 246), (192, 246), (194, 246),
    (196, 6039), (197, 588), (198, 561), (199, 276), (200, 6039), (201, 588),
    (202, 561), (203, 276), (245, 18), (246, 18), (247, 18), (248, 18),
    (249, 171), (251, 171), (252, 171), (254, 171), (265, 135), (266, 135),
    (267, 135), (268, 135), (269, 20), (270, 20), (271, 20), (272, 20),
    (273, 20), (274, 20), (277, 20), (278, 20), (282, 104), (285, 104),
    (286, 20), (287, 20), (288, 104), (289, 20), (290, 20), (291, 104),
    (293, 20), (294, 20), (295, 104), (296, 20), (297, 20), (298, 104),
    (300, 104), (302, 104), (314, 18), (316, 18), (318, 18), (320, 18),
    (321, 462), (322, 231), (324, 231), (328, 462), (329, 231), (331, 231),
    (335, 462), (336, 231), (339, 231), (344, 462), (345, 231), (348, 231),
    (352, 588), (353, 303), (354, 18), (355, 9), (356, 294), (357, 9),
    (359, 36), (360, 588), (361, 303), (362, 18), (363, 9), (364, 294),
    (365, 9), (367, 36), (368, 588), (369, 303), (370, 18), (371, 9),
    (372, 294), (373, 9), (375, 36), (376, 588), (377, 303), (378, 18),
    (379, 9), (380, 294), (381, 9), (383, 36), (384, 372), (385, 372),
    (386, 372), (387, 372), (388, 174), (389, 174), (390, 174), (391, 174)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node13_checked : check (⟨[(224, -1)], -25⟩ :: rows) node13 = true :=
  by decide +kernel

private def certificate : Refutation 314 :=
  .split 224 24 node2 node13

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem checked : check (rows) certificate = true :=
  Bool.and_eq_true_iff.mpr ⟨node2_checked, node13_checked⟩

private theorem no_profile (x : Fin 314 → ℤ) (h : ∀ r ∈ rows, lhs x r ≤ r.rhs) : False :=
  false_of_checked x rows certificate checked h

open D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
open Q9DisconnectedRowCatalogue

def layout : Bool → Finset Q9MonochromaticProfiles.Mask
  | false => {0, 1, 6, 7}
  | true => {10, 11, 12, 13}

private def exposures : List (Bool × Q9MonochromaticProfiles.Mask) := [(false, 0), (false, 1), (false, 6), (false, 7), (true, 10), (true, 11), (true, 12), (true, 13)]

private def columns : Vector Q9ProfileRows.Variable 314 :=
  ⟨profileColumns layout exposures, by decide +kernel⟩

private def specs : List Spec := [
  .chosenSum false true,
  .oppositeSum false true,
  .freeSum false true,
  .edgeSum false 0 true,
  .edgeSum false 1 true,
  .edgeSum false 2 true,
  .edgeSum false 3 true,
  .edgeSum false 3 false,
  .chosenDegree false 0 false,
  .oppositeDegree false 0 true,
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
  .edgeTarget false 2 3,
  .chosenDegree false 3 false,
  .oppositeDegree false 3 true,
  .edgeTarget false 3 3,
  .chosenDegree false 4 true,
  .chosenDegree false 4 false,
  .oppositeDegree false 4 true,
  .oppositeDegree false 4 false,
  .edgeTarget false 4 3,
  .chosenDegree false 5 true,
  .chosenDegree false 5 false,
  .oppositeDegree false 5 true,
  .oppositeDegree false 5 false,
  .edgeTarget false 5 3,
  .chosenDegree false 6 false,
  .oppositeDegree false 6 true,
  .edgeTarget false 6 1,
  .edgeTarget false 6 2,
  .edgeTarget false 6 3,
  .chosenDegree false 7 false,
  .oppositeDegree false 7 true,
  .edgeTarget false 7 1,
  .edgeTarget false 7 2,
  .edgeTarget false 7 3,
  .chosenDegree false 8 true,
  .oppositeDegree false 8 false,
  .chosenDegree false 9 true,
  .oppositeDegree false 9 false,
  .edgeSource false 9 0,
  .chosenDegree false 10 true,
  .oppositeDegree false 10 false,
  .edgeSource false 10 1,
  .edgeSource false 10 2,
  .edgeSource false 10 3,
  .chosenDegree false 11 true,
  .oppositeDegree false 11 false,
  .edgeSource false 11 1,
  .edgeSource false 11 2,
  .edgeSource false 11 3,
  .chosenDegree false 12 true,
  .oppositeDegree false 12 false,
  .edgeSource false 12 1,
  .edgeSource false 12 2,
  .edgeSource false 12 3,
  .chosenDegree false 13 true,
  .oppositeDegree false 13 false,
  .edgeSource false 13 0,
  .edgeSource false 13 1,
  .edgeSource false 13 2,
  .edgeSource false 13 3,
  .chosenDegree false 14 true,
  .oppositeDegree false 14 false,
  .edgeTarget false 14 1,
  .chosenDegree false 15 true,
  .oppositeDegree false 15 false,
  .edgeTarget false 15 1,
  .chosenSum true true,
  .oppositeSum true true,
  .edgeSum true 1 true,
  .edgeSum true 2 true,
  .edgeSum true 3 true,
  .chosenDegree true 0 true,
  .oppositeDegree true 0 false,
  .edgeSource true 0 1,
  .edgeSource true 0 2,
  .edgeSource true 0 3,
  .chosenDegree true 1 true,
  .oppositeDegree true 1 false,
  .edgeSource true 1 1,
  .edgeSource true 1 2,
  .edgeSource true 1 3,
  .chosenDegree true 2 true,
  .oppositeDegree true 2 false,
  .edgeTarget true 2 1,
  .edgeTarget true 2 2,
  .chosenDegree true 3 true,
  .oppositeDegree true 3 false,
  .edgeTarget true 3 1,
  .edgeTarget true 3 2,
  .chosenDegree true 4 true,
  .oppositeDegree true 4 false,
  .edgeTarget true 4 1,
  .edgeTarget true 4 2,
  .chosenDegree true 5 true,
  .oppositeDegree true 5 false,
  .edgeTarget true 5 1,
  .edgeTarget true 5 2,
  .chosenDegree true 6 true,
  .oppositeDegree true 6 false,
  .edgeSource true 6 1,
  .edgeSource true 6 2,
  .edgeSource true 6 3,
  .chosenDegree true 7 true,
  .oppositeDegree true 7 false,
  .edgeSource true 7 1,
  .edgeSource true 7 2,
  .edgeSource true 7 3,
  .chosenDegree true 8 true,
  .chosenDegree true 8 false,
  .oppositeDegree true 8 true,
  .oppositeDegree true 8 false,
  .edgeTarget true 8 3,
  .chosenDegree true 9 true,
  .chosenDegree true 9 false,
  .oppositeDegree true 9 true,
  .oppositeDegree true 9 false,
  .edgeTarget true 9 3,
  .chosenDegree true 10 false,
  .oppositeDegree true 10 true,
  .edgeTarget true 10 1,
  .edgeTarget true 10 2,
  .edgeTarget true 10 3,
  .chosenDegree true 11 false,
  .oppositeDegree true 11 true,
  .edgeTarget true 11 1,
  .edgeTarget true 11 2,
  .edgeTarget true 11 3,
  .chosenDegree true 12 false,
  .oppositeDegree true 12 true,
  .edgeTarget true 12 1,
  .edgeTarget true 12 2,
  .edgeTarget true 12 3,
  .chosenDegree true 13 false,
  .oppositeDegree true 13 true,
  .edgeTarget true 13 1,
  .edgeTarget true 13 2,
  .edgeTarget true 13 3,
  .chosenDegree true 14 true,
  .chosenDegree true 14 false,
  .oppositeDegree true 14 true,
  .oppositeDegree true 14 false,
  .edgeTarget true 14 3,
  .chosenDegree true 15 true,
  .chosenDegree true 15 false,
  .oppositeDegree true 15 true,
  .oppositeDegree true 15 false,
  .edgeTarget true 15 3,
  .directionSum true,
  .totalCap 0,
  .exposedJoint false 0,
  .totalCap 1,
  .mixedOneHot 2 false,
  .mixedChosen false 2 false,
  .mixedChosen true 2 false,
  .mixedOpposite 2,
  .mixedOneHot 3 false,
  .mixedChosen false 3 false,
  .mixedChosen true 3 false,
  .mixedOpposite 3,
  .mixedOneHot 4 false,
  .mixedChosen false 4 false,
  .mixedChosen true 4 false,
  .mixedOpposite 4,
  .mixedOneHot 5 false,
  .mixedChosen false 5 false,
  .mixedChosen true 5 false,
  .mixedOpposite 5,
  .totalCap 6,
  .exposedJoint false 6,
  .totalCap 7,
  .mixedOneHot 8 false,
  .mixedChosen false 8 false,
  .mixedChosen true 8 false,
  .mixedOpposite 8,
  .mixedOneHot 9 false,
  .mixedChosen false 9 false,
  .mixedChosen true 9 false,
  .mixedOpposite 9,
  .totalCap 10,
  .exposedJoint true 10,
  .totalCap 11,
  .totalCap 12,
  .exposedJoint true 12,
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
  .exposureLink false 0 1,
  .exposureLink false 0 2,
  .exposureCap false 0,
  .exposureLink false 1 1,
  .exposureCap false 1,
  .exposureLink false 6 2,
  .exposureLink false 6 1,
  .exposureCap false 6,
  .exposureLink false 7 2,
  .exposureLink false 7 1,
  .exposureCap false 7,
  .exposureLink true 10 1,
  .exposureLink true 10 2,
  .exposureCap true 10,
  .exposureLink true 11 1,
  .exposureLink true 11 2,
  .exposureCap true 11,
  .exposureLink true 12 2,
  .exposureLink true 12 3,
  .exposureLink true 12 1,
  .exposureCap true 12,
  .exposureLink true 13 2,
  .exposureLink true 13 1,
  .exposureCap true 13,
  .midpointBank 0 12 4 2 3,
  .midpointJoint 0 10 2 1 3,
  .midpointJoint 0 12 8 3 2,
  .midpointJoint 1 11 9 3 1,
  .midpointJoint 1 13 9 3 2,
  .midpointJoint 6 10 14 3 2,
  .midpointJoint 6 12 14 3 1,
  .midpointJoint 7 11 3 2 3,
  .midpointJoint 7 11 15 3 2,
  .midpointJoint 7 13 5 1 3,
  .midpointJoint 7 13 15 3 1,
  .crossOpposite false 0 2,
  .crossOpposite false 0 3,
  .crossOpposite false 6 1,
  .mixedFree false 4,
  .mixedFiveOpposite false 4,
  .mixedFree false 8,
  .receiver false 8,
  .receiver false 9,
  .receiver false 14,
  .receiver false 15,
  .crossOpposite true 10 3,
  .crossOpposite true 11 2,
  .crossOpposite true 11 3,
  .crossOpposite true 12 3,
  .crossOpposite true 13 1,
  .crossOpposite true 13 3,
  .receiver true 2,
  .receiver true 3,
  .receiver true 4,
  .receiver true 5,
  .exposedForeign true 13 1,
  .chosenLowerMixed true 14,
  .nonneg (.opposite false 10),
  .nonneg (.opposite false 11),
  .nonneg (.opposite false 12),
  .nonneg (.opposite false 13),
  .nonneg (.opposite true 0),
  .nonneg (.opposite true 1),
  .nonneg (.opposite true 6),
  .nonneg (.opposite true 7),
  .nonneg (.edge false 2 1),
  .nonneg (.edge false 2 2),
  .nonneg (.edge false 3 1),
  .nonneg (.edge false 3 2),
  .nonneg (.edge false 4 1),
  .nonneg (.edge false 4 2),
  .nonneg (.edge false 4 3),
  .nonneg (.edge false 5 0),
  .nonneg (.edge false 5 1),
  .nonneg (.edge false 5 2),
  .nonneg (.edge false 5 3),
  .nonneg (.edge false 8 1),
  .nonneg (.edge false 8 2),
  .nonneg (.edge false 8 3),
  .nonneg (.edge false 9 1),
  .nonneg (.edge false 9 2),
  .nonneg (.edge false 9 3),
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
  .nonneg (.edge false 13 1),
  .nonneg (.edge false 13 2),
  .nonneg (.edge false 13 3),
  .nonneg (.edge false 14 2),
  .nonneg (.edge false 14 3),
  .nonneg (.edge false 15 2),
  .nonneg (.edge false 15 3),
  .nonneg (.edge true 2 1),
  .nonneg (.edge true 2 2),
  .nonneg (.edge true 2 3),
  .nonneg (.edge true 3 1),
  .nonneg (.edge true 3 2),
  .nonneg (.edge true 3 3),
  .nonneg (.edge true 4 1),
  .nonneg (.edge true 4 2),
  .nonneg (.edge true 5 1),
  .nonneg (.edge true 5 2),
  .nonneg (.edge true 8 1),
  .nonneg (.edge true 8 3),
  .nonneg (.edge true 9 1),
  .nonneg (.edge true 9 3),
  .nonneg (.edge true 14 2),
  .nonneg (.edge true 14 3),
  .nonneg (.edge true 15 2),
  .nonneg (.edge true 15 3),
  .nonneg (.mix 2 1 1),
  .nonneg (.mix 2 1 2),
  .nonneg (.mix 2 1 3),
  .nonneg (.mix 2 2 1),
  .nonneg (.mix 2 2 2),
  .nonneg (.mix 2 3 1),
  .nonneg (.mix 2 4 1),
  .nonneg (.mix 3 1 1),
  .nonneg (.mix 3 1 2),
  .nonneg (.mix 3 1 3),
  .nonneg (.mix 3 2 1),
  .nonneg (.mix 3 2 2),
  .nonneg (.mix 3 3 1),
  .nonneg (.mix 3 4 1),
  .nonneg (.mix 4 1 1),
  .nonneg (.mix 4 1 2),
  .nonneg (.mix 4 1 3),
  .nonneg (.mix 4 1 4),
  .nonneg (.mix 4 2 1),
  .nonneg (.mix 4 2 2),
  .nonneg (.mix 4 3 1),
  .nonneg (.mix 4 4 1),
  .nonneg (.mix 4 5 1),
  .nonneg (.mix 5 1 1),
  .nonneg (.mix 5 1 2),
  .nonneg (.mix 5 1 3),
  .nonneg (.mix 5 1 4),
  .nonneg (.mix 5 2 1),
  .nonneg (.mix 5 2 2),
  .nonneg (.mix 5 3 1),
  .nonneg (.mix 5 4 1),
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
  .chosenZero false 10,
  .chosenZero false 11,
  .chosenZero false 12,
  .chosenZero false 13,
  .chosenZero true 0,
  .chosenZero true 1,
  .chosenZero true 6,
  .chosenZero true 7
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

end Q9DisconnectedEightReplay57
