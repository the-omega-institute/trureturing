/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9DisconnectedEightReplay03
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact integer refutation for a disconnected eight-pure representative. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9IntegerProfileReplay
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9DisconnectedRowCatalogue

-- Generated from disconnected-exact.jsonl line 3 by generate.py.
-- Pure false masks [0, 1, 2, 3, 4, 5, 8] and pure true masks [15].
-- Row comments name the source and its explicit colour, mask and axis arguments.
-- Lean checks the annotations against the exact sparse rows and layout.

/-! Verified row and integer certificates for a transverse orbit representative. -/

set_option autoImplicit false

namespace Q9DisconnectedEightReplay03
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
  -- 4 matrix[5] lower · Q9ProfileRows.edge_sum(false, 2) [equality, right ≤ left]
  ⟨[(98, -1), (102, -1), (106, -1), (110, -1), (114, -1), (118, -1), (122, -1), (126, -1), (130, -1), (134, -1), (138, -1), (142, -1), (146, -1), (150, -1), (154, -1), (158, -1), (224, 1)], 0⟩,
  -- 5 matrix[6] upper · Q9ProfileRows.edge_sum(false, 3) [equality, left ≤ right]
  ⟨[(99, 1), (103, 1), (107, 1), (111, 1), (115, 1), (119, 1), (123, 1), (127, 1), (131, 1), (135, 1), (139, 1), (143, 1), (147, 1), (151, 1), (155, 1), (159, 1), (224, -1)], 0⟩,
  -- 6 matrix[7] upper · Q9ProfileRows.chosen_degree(false, 0) [equality, left ≤ right]
  ⟨[(0, 3), (64, -1), (96, -1), (97, -1), (98, -1), (99, -1)], 0⟩,
  -- 7 matrix[8] lower · Q9ProfileRows.opposite_degree(false, 0) [equality, right ≤ left]
  ⟨[(32, -3), (64, 1), (100, 1), (105, 1), (114, 1), (131, 1)], 0⟩,
  -- 8 matrix[10] upper · Q9ProfileRows.edge_target(false, 0, 0)
  ⟨[(33, -1), (96, 1)], 0⟩,
  -- 9 matrix[14] upper · Q9ProfileRows.edge_target(false, 0, 1)
  ⟨[(34, -1), (97, 1)], 0⟩,
  -- 10 matrix[18] upper · Q9ProfileRows.edge_target(false, 0, 2)
  ⟨[(36, -1), (98, 1)], 0⟩,
  -- 11 matrix[22] upper · Q9ProfileRows.edge_target(false, 0, 3)
  ⟨[(40, -1), (99, 1)], 0⟩,
  -- 12 matrix[25] upper · Q9ProfileRows.chosen_degree(false, 1) [equality, left ≤ right]
  ⟨[(1, 3), (65, -1), (100, -1), (101, -1), (102, -1), (103, -1)], 0⟩,
  -- 13 matrix[26] lower · Q9ProfileRows.opposite_degree(false, 1) [equality, right ≤ left]
  ⟨[(33, -3), (65, 1), (96, 1), (109, 1), (118, 1), (135, 1)], 0⟩,
  -- 14 matrix[40] upper · Q9ProfileRows.edge_target(false, 1, 3)
  ⟨[(41, -1), (103, 1)], 0⟩,
  -- 15 matrix[43] upper · Q9ProfileRows.chosen_degree(false, 2) [equality, left ≤ right]
  ⟨[(2, 3), (66, -1), (104, -1), (105, -1), (106, -1), (107, -1)], 0⟩,
  -- 16 matrix[44] lower · Q9ProfileRows.opposite_degree(false, 2) [equality, right ≤ left]
  ⟨[(34, -3), (66, 1), (97, 1), (108, 1), (122, 1), (139, 1)], 0⟩,
  -- 17 matrix[54] upper · Q9ProfileRows.edge_target(false, 2, 2)
  ⟨[(38, -1), (106, 1)], 0⟩,
  -- 18 matrix[61] upper · Q9ProfileRows.chosen_degree(false, 3) [equality, left ≤ right]
  ⟨[(3, 3), (67, -1), (108, -1), (109, -1), (110, -1), (111, -1)], 0⟩,
  -- 19 matrix[62] lower · Q9ProfileRows.opposite_degree(false, 3) [equality, right ≤ left]
  ⟨[(35, -3), (67, 1), (101, 1), (104, 1), (126, 1), (143, 1)], 0⟩,
  -- 20 matrix[72] upper · Q9ProfileRows.edge_target(false, 3, 2)
  ⟨[(39, -1), (110, 1)], 0⟩,
  -- 21 matrix[76] upper · Q9ProfileRows.edge_target(false, 3, 3)
  ⟨[(43, -1), (111, 1)], 0⟩,
  -- 22 matrix[79] upper · Q9ProfileRows.chosen_degree(false, 4) [equality, left ≤ right]
  ⟨[(4, 3), (68, -1), (112, -1), (113, -1), (114, -1), (115, -1)], 0⟩,
  -- 23 matrix[80] lower · Q9ProfileRows.opposite_degree(false, 4) [equality, right ≤ left]
  ⟨[(36, -3), (68, 1), (98, 1), (116, 1), (121, 1), (147, 1)], 0⟩,
  -- 24 matrix[86] upper · Q9ProfileRows.edge_target(false, 4, 1)
  ⟨[(38, -1), (113, 1)], 0⟩,
  -- 25 matrix[97] upper · Q9ProfileRows.chosen_degree(false, 5) [equality, left ≤ right]
  ⟨[(5, 3), (69, -1), (116, -1), (117, -1), (118, -1), (119, -1)], 0⟩,
  -- 26 matrix[98] lower · Q9ProfileRows.opposite_degree(false, 5) [equality, right ≤ left]
  ⟨[(37, -3), (69, 1), (102, 1), (112, 1), (125, 1), (151, 1)], 0⟩,
  -- 27 matrix[112] upper · Q9ProfileRows.edge_target(false, 5, 3)
  ⟨[(45, -1), (119, 1)], 0⟩,
  -- 28 matrix[115] lower · Q9ProfileRows.chosen_degree(false, 6) [equality, right ≤ left]
  ⟨[(6, -3), (70, 1), (120, 1), (121, 1), (122, 1), (123, 1)], 0⟩,
  -- 29 matrix[116] lower · Q9ProfileRows.opposite_degree(false, 6) [equality, right ≤ left]
  ⟨[(38, -3), (70, 1), (106, 1), (113, 1), (124, 1), (155, 1)], 0⟩,
  -- 30 matrix[133] upper · Q9ProfileRows.chosen_degree(false, 7) [equality, left ≤ right]
  ⟨[(7, 3), (71, -1), (124, -1), (125, -1), (126, -1), (127, -1)], 0⟩,
  -- 31 matrix[134] lower · Q9ProfileRows.opposite_degree(false, 7) [equality, right ≤ left]
  ⟨[(39, -3), (71, 1), (110, 1), (117, 1), (120, 1), (159, 1)], 0⟩,
  -- 32 matrix[151] lower · Q9ProfileRows.chosen_degree(false, 8) [equality, right ≤ left]
  ⟨[(8, -3), (72, 1), (128, 1), (129, 1), (130, 1), (131, 1)], 0⟩,
  -- 33 matrix[152] upper · Q9ProfileRows.opposite_degree(false, 8) [equality, left ≤ right]
  ⟨[(40, 3), (72, -1), (99, -1), (132, -1), (137, -1), (146, -1)], 0⟩,
  -- 34 matrix[154] upper · Q9ProfileRows.edge_target(false, 8, 0)
  ⟨[(41, -1), (128, 1)], 0⟩,
  -- 35 matrix[158] upper · Q9ProfileRows.edge_target(false, 8, 1)
  ⟨[(42, -1), (129, 1)], 0⟩,
  -- 36 matrix[162] upper · Q9ProfileRows.edge_target(false, 8, 2)
  ⟨[(44, -1), (130, 1)], 0⟩,
  -- 37 matrix[169] lower · Q9ProfileRows.chosen_degree(false, 9) [equality, right ≤ left]
  ⟨[(9, -3), (73, 1), (132, 1), (133, 1), (134, 1), (135, 1)], 0⟩,
  -- 38 matrix[170] upper · Q9ProfileRows.opposite_degree(false, 9) [equality, left ≤ right]
  ⟨[(41, 3), (73, -1), (103, -1), (128, -1), (141, -1), (150, -1)], 0⟩,
  -- 39 matrix[187] lower · Q9ProfileRows.chosen_degree(false, 10) [equality, right ≤ left]
  ⟨[(10, -3), (74, 1), (136, 1), (137, 1), (138, 1), (139, 1)], 0⟩,
  -- 40 matrix[188] upper · Q9ProfileRows.opposite_degree(false, 10) [equality, left ≤ right]
  ⟨[(42, 3), (74, -1), (107, -1), (129, -1), (140, -1), (154, -1)], 0⟩,
  -- 41 matrix[205] lower · Q9ProfileRows.chosen_degree(false, 11) [equality, right ≤ left]
  ⟨[(11, -3), (75, 1), (140, 1), (141, 1), (142, 1), (143, 1)], 0⟩,
  -- 42 matrix[206] upper · Q9ProfileRows.opposite_degree(false, 11) [equality, left ≤ right]
  ⟨[(43, 3), (75, -1), (111, -1), (133, -1), (136, -1), (158, -1)], 0⟩,
  -- 43 matrix[223] lower · Q9ProfileRows.chosen_degree(false, 12) [equality, right ≤ left]
  ⟨[(12, -3), (76, 1), (144, 1), (145, 1), (146, 1), (147, 1)], 0⟩,
  -- 44 matrix[224] upper · Q9ProfileRows.opposite_degree(false, 12) [equality, left ≤ right]
  ⟨[(44, 3), (76, -1), (115, -1), (130, -1), (148, -1), (153, -1)], 0⟩,
  -- 45 matrix[241] lower · Q9ProfileRows.chosen_degree(false, 13) [equality, right ≤ left]
  ⟨[(13, -3), (77, 1), (148, 1), (149, 1), (150, 1), (151, 1)], 0⟩,
  -- 46 matrix[242] upper · Q9ProfileRows.opposite_degree(false, 13) [equality, left ≤ right]
  ⟨[(45, 3), (77, -1), (119, -1), (134, -1), (144, -1), (157, -1)], 0⟩,
  -- 47 matrix[259] lower · Q9ProfileRows.chosen_degree(false, 14) [equality, right ≤ left]
  ⟨[(14, -3), (78, 1), (152, 1), (153, 1), (154, 1), (155, 1)], 0⟩,
  -- 48 matrix[260] upper · Q9ProfileRows.opposite_degree(false, 14) [equality, left ≤ right]
  ⟨[(46, 3), (78, -1), (123, -1), (138, -1), (145, -1), (156, -1)], 0⟩,
  -- 49 matrix[262] upper · Q9ProfileRows.edge_target(false, 14, 0)
  ⟨[(47, -1), (152, 1)], 0⟩,
  -- 50 matrix[277] lower · Q9ProfileRows.chosen_degree(false, 15) [equality, right ≤ left]
  ⟨[(15, -3), (79, 1), (156, 1), (157, 1), (158, 1), (159, 1)], 0⟩,
  -- 51 matrix[278] upper · Q9ProfileRows.opposite_degree(false, 15) [equality, left ≤ right]
  ⟨[(47, 3), (79, -1), (127, -1), (142, -1), (149, -1), (152, -1)], 0⟩,
  -- 52 matrix[279] upper · Q9ProfileRows.edge_source(false, 15, 0)
  ⟨[(15, -1), (156, 1)], 0⟩,
  -- 53 matrix[283] upper · Q9ProfileRows.edge_source(false, 15, 1)
  ⟨[(15, -1), (157, 1)], 0⟩,
  -- 54 matrix[287] upper · Q9ProfileRows.edge_source(false, 15, 2)
  ⟨[(15, -1), (158, 1)], 0⟩,
  -- 55 matrix[295] lower · Q9ProfileRows.chosen_sum(true) [equality, right ≤ left]
  ⟨[(16, -1), (17, -1), (18, -1), (19, -1), (20, -1), (21, -1), (22, -1), (23, -1), (24, -1), (25, -1), (26, -1), (27, -1), (28, -1), (29, -1), (30, -1), (31, -1), (225, 3)], 0⟩,
  -- 56 matrix[296] lower · Q9ProfileRows.opposite_sum(true) [equality, right ≤ left]
  ⟨[(48, -1), (49, -1), (50, -1), (51, -1), (52, -1), (53, -1), (54, -1), (55, -1), (56, -1), (57, -1), (58, -1), (59, -1), (60, -1), (61, -1), (62, -1), (63, -1), (225, 3)], 0⟩,
  -- 57 matrix[298] lower · Q9ProfileRows.edge_sum(true, 0) [equality, right ≤ left]
  ⟨[(160, -1), (164, -1), (168, -1), (172, -1), (176, -1), (180, -1), (184, -1), (188, -1), (192, -1), (196, -1), (200, -1), (204, -1), (208, -1), (212, -1), (216, -1), (220, -1), (225, 1)], 0⟩,
  -- 58 matrix[298] upper · Q9ProfileRows.edge_sum(true, 0) [equality, left ≤ right]
  ⟨[(160, 1), (164, 1), (168, 1), (172, 1), (176, 1), (180, 1), (184, 1), (188, 1), (192, 1), (196, 1), (200, 1), (204, 1), (208, 1), (212, 1), (216, 1), (220, 1), (225, -1)], 0⟩,
  -- 59 matrix[299] lower · Q9ProfileRows.edge_sum(true, 1) [equality, right ≤ left]
  ⟨[(161, -1), (165, -1), (169, -1), (173, -1), (177, -1), (181, -1), (185, -1), (189, -1), (193, -1), (197, -1), (201, -1), (205, -1), (209, -1), (213, -1), (217, -1), (221, -1), (225, 1)], 0⟩,
  -- 60 matrix[300] lower · Q9ProfileRows.edge_sum(true, 2) [equality, right ≤ left]
  ⟨[(162, -1), (166, -1), (170, -1), (174, -1), (178, -1), (182, -1), (186, -1), (190, -1), (194, -1), (198, -1), (202, -1), (206, -1), (210, -1), (214, -1), (218, -1), (222, -1), (225, 1)], 0⟩,
  -- 61 matrix[301] lower · Q9ProfileRows.edge_sum(true, 3) [equality, right ≤ left]
  ⟨[(163, -1), (167, -1), (171, -1), (175, -1), (179, -1), (183, -1), (187, -1), (191, -1), (195, -1), (199, -1), (203, -1), (207, -1), (211, -1), (215, -1), (219, -1), (223, -1), (225, 1)], 0⟩,
  -- 62 matrix[302] lower · Q9ProfileRows.chosen_degree(true, 0) [equality, right ≤ left]
  ⟨[(16, -3), (80, 1), (160, 1), (161, 1), (162, 1), (163, 1)], 0⟩,
  -- 63 matrix[302] upper · Q9ProfileRows.chosen_degree(true, 0) [equality, left ≤ right]
  ⟨[(16, 3), (80, -1), (160, -1), (161, -1), (162, -1), (163, -1)], 0⟩,
  -- 64 matrix[303] lower · Q9ProfileRows.opposite_degree(true, 0) [equality, right ≤ left]
  ⟨[(48, -3), (80, 1), (164, 1), (169, 1), (178, 1), (195, 1)], 0⟩,
  -- 65 matrix[309] upper · Q9ProfileRows.edge_target(true, 0, 1)
  ⟨[(50, -1), (161, 1)], 0⟩,
  -- 66 matrix[313] upper · Q9ProfileRows.edge_target(true, 0, 2)
  ⟨[(52, -1), (162, 1)], 0⟩,
  -- 67 matrix[316] upper · Q9ProfileRows.edge_source(true, 0, 3)
  ⟨[(16, -1), (163, 1)], 0⟩,
  -- 68 matrix[317] upper · Q9ProfileRows.edge_target(true, 0, 3)
  ⟨[(56, -1), (163, 1)], 0⟩,
  -- 69 matrix[320] lower · Q9ProfileRows.chosen_degree(true, 1) [equality, right ≤ left]
  ⟨[(17, -3), (81, 1), (164, 1), (165, 1), (166, 1), (167, 1)], 0⟩,
  -- 70 matrix[320] upper · Q9ProfileRows.chosen_degree(true, 1) [equality, left ≤ right]
  ⟨[(17, 3), (81, -1), (164, -1), (165, -1), (166, -1), (167, -1)], 0⟩,
  -- 71 matrix[321] lower · Q9ProfileRows.opposite_degree(true, 1) [equality, right ≤ left]
  ⟨[(49, -3), (81, 1), (160, 1), (173, 1), (182, 1), (199, 1)], 0⟩,
  -- 72 matrix[327] upper · Q9ProfileRows.edge_target(true, 1, 1)
  ⟨[(51, -1), (165, 1)], 0⟩,
  -- 73 matrix[331] upper · Q9ProfileRows.edge_target(true, 1, 2)
  ⟨[(53, -1), (166, 1)], 0⟩,
  -- 74 matrix[334] upper · Q9ProfileRows.edge_source(true, 1, 3)
  ⟨[(17, -1), (167, 1)], 0⟩,
  -- 75 matrix[338] lower · Q9ProfileRows.chosen_degree(true, 2) [equality, right ≤ left]
  ⟨[(18, -3), (82, 1), (168, 1), (169, 1), (170, 1), (171, 1)], 0⟩,
  -- 76 matrix[348] upper · Q9ProfileRows.edge_source(true, 2, 2)
  ⟨[(18, -1), (170, 1)], 0⟩,
  -- 77 matrix[352] upper · Q9ProfileRows.edge_source(true, 2, 3)
  ⟨[(18, -1), (171, 1)], 0⟩,
  -- 78 matrix[356] lower · Q9ProfileRows.chosen_degree(true, 3) [equality, right ≤ left]
  ⟨[(19, -3), (83, 1), (172, 1), (173, 1), (174, 1), (175, 1)], 0⟩,
  -- 79 matrix[366] upper · Q9ProfileRows.edge_source(true, 3, 2)
  ⟨[(19, -1), (174, 1)], 0⟩,
  -- 80 matrix[370] upper · Q9ProfileRows.edge_source(true, 3, 3)
  ⟨[(19, -1), (175, 1)], 0⟩,
  -- 81 matrix[374] lower · Q9ProfileRows.chosen_degree(true, 4) [equality, right ≤ left]
  ⟨[(20, -3), (84, 1), (176, 1), (177, 1), (178, 1), (179, 1)], 0⟩,
  -- 82 matrix[374] upper · Q9ProfileRows.chosen_degree(true, 4) [equality, left ≤ right]
  ⟨[(20, 3), (84, -1), (176, -1), (177, -1), (178, -1), (179, -1)], 0⟩,
  -- 83 matrix[375] lower · Q9ProfileRows.opposite_degree(true, 4) [equality, right ≤ left]
  ⟨[(52, -3), (84, 1), (162, 1), (180, 1), (185, 1), (211, 1)], 0⟩,
  -- 84 matrix[380] upper · Q9ProfileRows.edge_source(true, 4, 1)
  ⟨[(20, -1), (177, 1)], 0⟩,
  -- 85 matrix[384] upper · Q9ProfileRows.edge_source(true, 4, 2)
  ⟨[(20, -1), (178, 1)], 0⟩,
  -- 86 matrix[388] upper · Q9ProfileRows.edge_source(true, 4, 3)
  ⟨[(20, -1), (179, 1)], 0⟩,
  -- 87 matrix[392] lower · Q9ProfileRows.chosen_degree(true, 5) [equality, right ≤ left]
  ⟨[(21, -3), (85, 1), (180, 1), (181, 1), (182, 1), (183, 1)], 0⟩,
  -- 88 matrix[398] upper · Q9ProfileRows.edge_source(true, 5, 1)
  ⟨[(21, -1), (181, 1)], 0⟩,
  -- 89 matrix[403] upper · Q9ProfileRows.edge_target(true, 5, 2)
  ⟨[(49, -1), (182, 1)], 0⟩,
  -- 90 matrix[406] upper · Q9ProfileRows.edge_source(true, 5, 3)
  ⟨[(21, -1), (183, 1)], 0⟩,
  -- 91 matrix[410] lower · Q9ProfileRows.chosen_degree(true, 6) [equality, right ≤ left]
  ⟨[(22, -3), (86, 1), (184, 1), (185, 1), (186, 1), (187, 1)], 0⟩,
  -- 92 matrix[411] upper · Q9ProfileRows.opposite_degree(true, 6) [equality, left ≤ right]
  ⟨[(54, 3), (86, -1), (170, -1), (177, -1), (188, -1), (219, -1)], 0⟩,
  -- 93 matrix[424] upper · Q9ProfileRows.edge_source(true, 6, 3)
  ⟨[(22, -1), (187, 1)], 0⟩,
  -- 94 matrix[428] lower · Q9ProfileRows.chosen_degree(true, 7) [equality, right ≤ left]
  ⟨[(23, -3), (87, 1), (188, 1), (189, 1), (190, 1), (191, 1)], 0⟩,
  -- 95 matrix[429] upper · Q9ProfileRows.opposite_degree(true, 7) [equality, left ≤ right]
  ⟨[(55, 3), (87, -1), (174, -1), (181, -1), (184, -1), (223, -1)], 0⟩,
  -- 96 matrix[446] lower · Q9ProfileRows.chosen_degree(true, 8) [equality, right ≤ left]
  ⟨[(24, -3), (88, 1), (192, 1), (193, 1), (194, 1), (195, 1)], 0⟩,
  -- 97 matrix[447] lower · Q9ProfileRows.opposite_degree(true, 8) [equality, right ≤ left]
  ⟨[(56, -3), (88, 1), (163, 1), (196, 1), (201, 1), (210, 1)], 0⟩,
  -- 98 matrix[452] upper · Q9ProfileRows.edge_source(true, 8, 1)
  ⟨[(24, -1), (193, 1)], 0⟩,
  -- 99 matrix[456] upper · Q9ProfileRows.edge_source(true, 8, 2)
  ⟨[(24, -1), (194, 1)], 0⟩,
  -- 100 matrix[460] upper · Q9ProfileRows.edge_source(true, 8, 3)
  ⟨[(24, -1), (195, 1)], 0⟩,
  -- 101 matrix[461] upper · Q9ProfileRows.edge_target(true, 8, 3)
  ⟨[(48, -1), (195, 1)], 0⟩,
  -- 102 matrix[464] lower · Q9ProfileRows.chosen_degree(true, 9) [equality, right ≤ left]
  ⟨[(25, -3), (89, 1), (196, 1), (197, 1), (198, 1), (199, 1)], 0⟩,
  -- 103 matrix[464] upper · Q9ProfileRows.chosen_degree(true, 9) [equality, left ≤ right]
  ⟨[(25, 3), (89, -1), (196, -1), (197, -1), (198, -1), (199, -1)], 0⟩,
  -- 104 matrix[465] lower · Q9ProfileRows.opposite_degree(true, 9) [equality, right ≤ left]
  ⟨[(57, -3), (89, 1), (167, 1), (192, 1), (205, 1), (214, 1)], 0⟩,
  -- 105 matrix[465] upper · Q9ProfileRows.opposite_degree(true, 9) [equality, left ≤ right]
  ⟨[(57, 3), (89, -1), (167, -1), (192, -1), (205, -1), (214, -1)], 0⟩,
  -- 106 matrix[470] upper · Q9ProfileRows.edge_source(true, 9, 1)
  ⟨[(25, -1), (197, 1)], 0⟩,
  -- 107 matrix[474] upper · Q9ProfileRows.edge_source(true, 9, 2)
  ⟨[(25, -1), (198, 1)], 0⟩,
  -- 108 matrix[479] upper · Q9ProfileRows.edge_target(true, 9, 3)
  ⟨[(49, -1), (199, 1)], 0⟩,
  -- 109 matrix[482] lower · Q9ProfileRows.chosen_degree(true, 10) [equality, right ≤ left]
  ⟨[(26, -3), (90, 1), (200, 1), (201, 1), (202, 1), (203, 1)], 0⟩,
  -- 110 matrix[482] upper · Q9ProfileRows.chosen_degree(true, 10) [equality, left ≤ right]
  ⟨[(26, 3), (90, -1), (200, -1), (201, -1), (202, -1), (203, -1)], 0⟩,
  -- 111 matrix[483] lower · Q9ProfileRows.opposite_degree(true, 10) [equality, right ≤ left]
  ⟨[(58, -3), (90, 1), (171, 1), (193, 1), (204, 1), (218, 1)], 0⟩,
  -- 112 matrix[483] upper · Q9ProfileRows.opposite_degree(true, 10) [equality, left ≤ right]
  ⟨[(58, 3), (90, -1), (171, -1), (193, -1), (204, -1), (218, -1)], 0⟩,
  -- 113 matrix[484] upper · Q9ProfileRows.edge_source(true, 10, 0)
  ⟨[(26, -1), (200, 1)], 0⟩,
  -- 114 matrix[489] upper · Q9ProfileRows.edge_target(true, 10, 1)
  ⟨[(56, -1), (201, 1)], 0⟩,
  -- 115 matrix[492] upper · Q9ProfileRows.edge_source(true, 10, 2)
  ⟨[(26, -1), (202, 1)], 0⟩,
  -- 116 matrix[497] upper · Q9ProfileRows.edge_target(true, 10, 3)
  ⟨[(50, -1), (203, 1)], 0⟩,
  -- 117 matrix[500] lower · Q9ProfileRows.chosen_degree(true, 11) [equality, right ≤ left]
  ⟨[(27, -3), (91, 1), (204, 1), (205, 1), (206, 1), (207, 1)], 0⟩,
  -- 118 matrix[501] upper · Q9ProfileRows.opposite_degree(true, 11) [equality, left ≤ right]
  ⟨[(59, 3), (91, -1), (175, -1), (197, -1), (200, -1), (222, -1)], 0⟩,
  -- 119 matrix[507] upper · Q9ProfileRows.edge_target(true, 11, 1)
  ⟨[(57, -1), (205, 1)], 0⟩,
  -- 120 matrix[515] upper · Q9ProfileRows.edge_target(true, 11, 3)
  ⟨[(51, -1), (207, 1)], 0⟩,
  -- 121 matrix[518] lower · Q9ProfileRows.chosen_degree(true, 12) [equality, right ≤ left]
  ⟨[(28, -3), (92, 1), (208, 1), (209, 1), (210, 1), (211, 1)], 0⟩,
  -- 122 matrix[518] upper · Q9ProfileRows.chosen_degree(true, 12) [equality, left ≤ right]
  ⟨[(28, 3), (92, -1), (208, -1), (209, -1), (210, -1), (211, -1)], 0⟩,
  -- 123 matrix[519] lower · Q9ProfileRows.opposite_degree(true, 12) [equality, right ≤ left]
  ⟨[(60, -3), (92, 1), (179, 1), (194, 1), (212, 1), (217, 1)], 0⟩,
  -- 124 matrix[519] upper · Q9ProfileRows.opposite_degree(true, 12) [equality, left ≤ right]
  ⟨[(60, 3), (92, -1), (179, -1), (194, -1), (212, -1), (217, -1)], 0⟩,
  -- 125 matrix[520] upper · Q9ProfileRows.edge_source(true, 12, 0)
  ⟨[(28, -1), (208, 1)], 0⟩,
  -- 126 matrix[524] upper · Q9ProfileRows.edge_source(true, 12, 1)
  ⟨[(28, -1), (209, 1)], 0⟩,
  -- 127 matrix[529] upper · Q9ProfileRows.edge_target(true, 12, 2)
  ⟨[(56, -1), (210, 1)], 0⟩,
  -- 128 matrix[533] upper · Q9ProfileRows.edge_target(true, 12, 3)
  ⟨[(52, -1), (211, 1)], 0⟩,
  -- 129 matrix[536] lower · Q9ProfileRows.chosen_degree(true, 13) [equality, right ≤ left]
  ⟨[(29, -3), (93, 1), (212, 1), (213, 1), (214, 1), (215, 1)], 0⟩,
  -- 130 matrix[537] lower · Q9ProfileRows.opposite_degree(true, 13) [equality, right ≤ left]
  ⟨[(61, -3), (93, 1), (183, 1), (198, 1), (208, 1), (221, 1)], 0⟩,
  -- 131 matrix[537] upper · Q9ProfileRows.opposite_degree(true, 13) [equality, left ≤ right]
  ⟨[(61, 3), (93, -1), (183, -1), (198, -1), (208, -1), (221, -1)], 0⟩,
  -- 132 matrix[547] upper · Q9ProfileRows.edge_target(true, 13, 2)
  ⟨[(57, -1), (214, 1)], 0⟩,
  -- 133 matrix[551] upper · Q9ProfileRows.edge_target(true, 13, 3)
  ⟨[(53, -1), (215, 1)], 0⟩,
  -- 134 matrix[554] lower · Q9ProfileRows.chosen_degree(true, 14) [equality, right ≤ left]
  ⟨[(30, -3), (94, 1), (216, 1), (217, 1), (218, 1), (219, 1)], 0⟩,
  -- 135 matrix[555] upper · Q9ProfileRows.opposite_degree(true, 14) [equality, left ≤ right]
  ⟨[(62, 3), (94, -1), (187, -1), (202, -1), (209, -1), (220, -1)], 0⟩,
  -- 136 matrix[561] upper · Q9ProfileRows.edge_target(true, 14, 1)
  ⟨[(60, -1), (217, 1)], 0⟩,
  -- 137 matrix[565] upper · Q9ProfileRows.edge_target(true, 14, 2)
  ⟨[(58, -1), (218, 1)], 0⟩,
  -- 138 matrix[568] upper · Q9ProfileRows.edge_source(true, 14, 3)
  ⟨[(30, -1), (219, 1)], 0⟩,
  -- 139 matrix[569] upper · Q9ProfileRows.edge_target(true, 14, 3)
  ⟨[(54, -1), (219, 1)], 0⟩,
  -- 140 matrix[572] upper · Q9ProfileRows.chosen_degree(true, 15) [equality, left ≤ right]
  ⟨[(31, 3), (95, -1), (220, -1), (221, -1), (222, -1), (223, -1)], 0⟩,
  -- 141 matrix[573] lower · Q9ProfileRows.opposite_degree(true, 15) [equality, right ≤ left]
  ⟨[(63, -3), (95, 1), (191, 1), (206, 1), (213, 1), (216, 1)], 0⟩,
  -- 142 matrix[575] upper · Q9ProfileRows.edge_target(true, 15, 0)
  ⟨[(62, -1), (220, 1)], 0⟩,
  -- 143 matrix[579] upper · Q9ProfileRows.edge_target(true, 15, 1)
  ⟨[(61, -1), (221, 1)], 0⟩,
  -- 144 matrix[583] upper · Q9ProfileRows.edge_target(true, 15, 2)
  ⟨[(59, -1), (222, 1)], 0⟩,
  -- 145 matrix[587] upper · Q9ProfileRows.edge_target(true, 15, 3)
  ⟨[(55, -1), (223, 1)], 0⟩,
  -- 146 matrix[590] lower · Q9ProfileRows.direction_sum() [equality, right ≤ left]
  ⟨[(224, -1), (225, -1)], -43⟩,
  -- 147 matrix[591] upper · Q9ProfileRows.total_cap(0)
  ⟨[(0, 1), (16, 1), (32, 1), (48, 1)], 17⟩,
  -- 148 matrix[593] upper · Q9ProfileRows.total_cap(1)
  ⟨[(1, 1), (17, 1), (33, 1), (49, 1)], 17⟩,
  -- 149 matrix[596] upper · Q9ProfileRows.total_cap(2)
  ⟨[(2, 1), (18, 1), (34, 1), (50, 1)], 17⟩,
  -- 150 matrix[599] upper · Q9ProfileRows.total_cap(3)
  ⟨[(3, 1), (19, 1), (35, 1), (51, 1)], 17⟩,
  -- 151 matrix[602] upper · Q9ProfileRows.total_cap(4)
  ⟨[(4, 1), (20, 1), (36, 1), (52, 1)], 17⟩,
  -- 152 matrix[605] upper · Q9ProfileRows.total_cap(5)
  ⟨[(5, 1), (21, 1), (37, 1), (53, 1)], 17⟩,
  -- 153 matrix[609] upper · Q9ProfileRows.mixed_one_hot(6) [equality, left ≤ right]
  ⟨[(226, 1), (227, 1), (228, 1), (229, 1), (230, 1), (231, 1), (232, 1), (233, 1), (234, 1), (235, 1)], 1⟩,
  -- 154 matrix[610] upper · Q9ProfileRows.mixed_chosen(false, 6) [equality, left ≤ right]
  ⟨[(6, 1), (226, -1), (227, -1), (228, -1), (229, -1), (230, -1), (231, -2), (232, -2), (233, -3), (234, -4), (235, -5)], 0⟩,
  -- 155 matrix[611] upper · Q9ProfileRows.mixed_chosen(true, 6) [equality, left ≤ right]
  ⟨[(22, 1), (226, -1), (227, -2), (228, -3), (229, -4), (230, -5), (231, -1), (232, -2), (233, -1), (234, -1), (235, -1)], 0⟩,
  -- 156 matrix[614] upper · Q9ProfileRows.mixed_one_hot(7) [equality, left ≤ right]
  ⟨[(236, 1), (237, 1), (238, 1), (239, 1), (240, 1), (241, 1), (242, 1), (243, 1), (244, 1), (245, 1)], 1⟩,
  -- 157 matrix[615] upper · Q9ProfileRows.mixed_chosen(false, 7) [equality, left ≤ right]
  ⟨[(7, 1), (236, -1), (237, -1), (238, -1), (239, -1), (240, -1), (241, -2), (242, -2), (243, -3), (244, -4), (245, -5)], 0⟩,
  -- 158 matrix[616] upper · Q9ProfileRows.mixed_chosen(true, 7) [equality, left ≤ right]
  ⟨[(23, 1), (236, -1), (237, -2), (238, -3), (239, -4), (240, -5), (241, -1), (242, -2), (243, -1), (244, -1), (245, -1)], 0⟩,
  -- 159 matrix[617] upper · Q9ProfileRows.mixed_opposite_cap(7)
  ⟨[(39, 1), (55, 1), (236, -15), (237, -14), (238, -13), (239, -11), (240, -9), (241, -14), (242, -13), (243, -13), (244, -11), (245, -9)], 0⟩,
  -- 160 matrix[618] upper · Q9ProfileRows.total_cap(8)
  ⟨[(8, 1), (24, 1), (40, 1), (56, 1)], 17⟩,
  -- 161 matrix[619] upper · Q9ProfileRows.exposed_joint_cap(false, 8)
  ⟨[(8, 2), (24, 2), (40, 1), (56, 1)], 29⟩,
  -- 162 matrix[622] upper · Q9ProfileRows.mixed_one_hot(9) [equality, left ≤ right]
  ⟨[(246, 1), (247, 1), (248, 1), (249, 1), (250, 1), (251, 1), (252, 1), (253, 1), (254, 1), (255, 1)], 1⟩,
  -- 163 matrix[623] upper · Q9ProfileRows.mixed_chosen(false, 9) [equality, left ≤ right]
  ⟨[(9, 1), (246, -1), (247, -1), (248, -1), (249, -1), (250, -1), (251, -2), (252, -2), (253, -3), (254, -4), (255, -5)], 0⟩,
  -- 164 matrix[624] upper · Q9ProfileRows.mixed_chosen(true, 9) [equality, left ≤ right]
  ⟨[(25, 1), (246, -1), (247, -2), (248, -3), (249, -4), (250, -5), (251, -1), (252, -2), (253, -1), (254, -1), (255, -1)], 0⟩,
  -- 165 matrix[625] upper · Q9ProfileRows.mixed_opposite_cap(9)
  ⟨[(41, 1), (57, 1), (246, -15), (247, -14), (248, -13), (249, -11), (250, -9), (251, -14), (252, -13), (253, -13), (254, -11), (255, -9)], 0⟩,
  -- 166 matrix[627] upper · Q9ProfileRows.mixed_one_hot(10) [equality, left ≤ right]
  ⟨[(256, 1), (257, 1), (258, 1), (259, 1), (260, 1), (261, 1), (262, 1), (263, 1), (264, 1), (265, 1)], 1⟩,
  -- 167 matrix[628] upper · Q9ProfileRows.mixed_chosen(false, 10) [equality, left ≤ right]
  ⟨[(10, 1), (256, -1), (257, -1), (258, -1), (259, -1), (260, -1), (261, -2), (262, -2), (263, -3), (264, -4), (265, -5)], 0⟩,
  -- 168 matrix[629] upper · Q9ProfileRows.mixed_chosen(true, 10) [equality, left ≤ right]
  ⟨[(26, 1), (256, -1), (257, -2), (258, -3), (259, -4), (260, -5), (261, -1), (262, -2), (263, -1), (264, -1), (265, -1)], 0⟩,
  -- 169 matrix[630] upper · Q9ProfileRows.mixed_opposite_cap(10)
  ⟨[(42, 1), (58, 1), (256, -15), (257, -14), (258, -13), (259, -11), (260, -9), (261, -14), (262, -13), (263, -13), (264, -11), (265, -9)], 0⟩,
  -- 170 matrix[632] upper · Q9ProfileRows.mixed_one_hot(11) [equality, left ≤ right]
  ⟨[(266, 1), (267, 1), (268, 1), (269, 1), (270, 1), (271, 1), (272, 1), (273, 1), (274, 1), (275, 1)], 1⟩,
  -- 171 matrix[633] upper · Q9ProfileRows.mixed_chosen(false, 11) [equality, left ≤ right]
  ⟨[(11, 1), (266, -1), (267, -1), (268, -1), (269, -1), (270, -1), (271, -2), (272, -2), (273, -3), (274, -4), (275, -5)], 0⟩,
  -- 172 matrix[634] upper · Q9ProfileRows.mixed_chosen(true, 11) [equality, left ≤ right]
  ⟨[(27, 1), (266, -1), (267, -2), (268, -3), (269, -4), (270, -5), (271, -1), (272, -2), (273, -1), (274, -1), (275, -1)], 0⟩,
  -- 173 matrix[635] upper · Q9ProfileRows.mixed_opposite_cap(11)
  ⟨[(43, 1), (59, 1), (266, -15), (267, -14), (268, -13), (269, -11), (270, -9), (271, -14), (272, -13), (273, -13), (274, -11), (275, -9)], 0⟩,
  -- 174 matrix[637] upper · Q9ProfileRows.mixed_one_hot(12) [equality, left ≤ right]
  ⟨[(276, 1), (277, 1), (278, 1), (279, 1), (280, 1), (281, 1), (282, 1), (283, 1), (284, 1), (285, 1)], 1⟩,
  -- 175 matrix[638] upper · Q9ProfileRows.mixed_chosen(false, 12) [equality, left ≤ right]
  ⟨[(12, 1), (276, -1), (277, -1), (278, -1), (279, -1), (280, -1), (281, -2), (282, -2), (283, -3), (284, -4), (285, -5)], 0⟩,
  -- 176 matrix[639] upper · Q9ProfileRows.mixed_chosen(true, 12) [equality, left ≤ right]
  ⟨[(28, 1), (276, -1), (277, -2), (278, -3), (279, -4), (280, -5), (281, -1), (282, -2), (283, -1), (284, -1), (285, -1)], 0⟩,
  -- 177 matrix[640] upper · Q9ProfileRows.mixed_opposite_cap(12)
  ⟨[(44, 1), (60, 1), (276, -15), (277, -14), (278, -13), (279, -11), (280, -9), (281, -14), (282, -13), (283, -13), (284, -11), (285, -9)], 0⟩,
  -- 178 matrix[642] upper · Q9ProfileRows.mixed_one_hot(13) [equality, left ≤ right]
  ⟨[(286, 1), (287, 1), (288, 1), (289, 1), (290, 1), (291, 1), (292, 1), (293, 1), (294, 1), (295, 1)], 1⟩,
  -- 179 matrix[643] upper · Q9ProfileRows.mixed_chosen(false, 13) [equality, left ≤ right]
  ⟨[(13, 1), (286, -1), (287, -1), (288, -1), (289, -1), (290, -1), (291, -2), (292, -2), (293, -3), (294, -4), (295, -5)], 0⟩,
  -- 180 matrix[644] upper · Q9ProfileRows.mixed_chosen(true, 13) [equality, left ≤ right]
  ⟨[(29, 1), (286, -1), (287, -2), (288, -3), (289, -4), (290, -5), (291, -1), (292, -2), (293, -1), (294, -1), (295, -1)], 0⟩,
  -- 181 matrix[645] upper · Q9ProfileRows.mixed_opposite_cap(13)
  ⟨[(45, 1), (61, 1), (286, -15), (287, -14), (288, -13), (289, -11), (290, -9), (291, -14), (292, -13), (293, -13), (294, -11), (295, -9)], 0⟩,
  -- 182 matrix[647] upper · Q9ProfileRows.mixed_one_hot(14) [equality, left ≤ right]
  ⟨[(296, 1), (297, 1), (298, 1), (299, 1), (300, 1), (301, 1), (302, 1), (303, 1), (304, 1), (305, 1)], 1⟩,
  -- 183 matrix[648] upper · Q9ProfileRows.mixed_chosen(false, 14) [equality, left ≤ right]
  ⟨[(14, 1), (296, -1), (297, -1), (298, -1), (299, -1), (300, -1), (301, -2), (302, -2), (303, -3), (304, -4), (305, -5)], 0⟩,
  -- 184 matrix[649] upper · Q9ProfileRows.mixed_chosen(true, 14) [equality, left ≤ right]
  ⟨[(30, 1), (296, -1), (297, -2), (298, -3), (299, -4), (300, -5), (301, -1), (302, -2), (303, -1), (304, -1), (305, -1)], 0⟩,
  -- 185 matrix[650] upper · Q9ProfileRows.mixed_opposite_cap(14)
  ⟨[(46, 1), (62, 1), (296, -15), (297, -14), (298, -13), (299, -11), (300, -9), (301, -14), (302, -13), (303, -13), (304, -11), (305, -9)], 0⟩,
  -- 186 matrix[651] upper · Q9ProfileRows.total_cap(15)
  ⟨[(15, 1), (31, 1), (47, 1), (63, 1)], 17⟩,
  -- 187 matrix[652] upper · Q9ProfileRows.exposed_joint_cap(true, 15)
  ⟨[(15, 2), (31, 2), (47, 1), (63, 1)], 29⟩,
  -- 188 matrix[659] upper · Q9ProfileRows.exposure_link(false, 3, 3)
  ⟨[(270, 1), (308, -1)], 0⟩,
  -- 189 matrix[660] upper · Q9ProfileRows.exposure_link(false, 3, 2)
  ⟨[(240, 1), (308, -1)], 0⟩,
  -- 190 matrix[661] upper · Q9ProfileRows.exposure_cap(false, 3)
  ⟨[(3, 1), (308, 6)], 14⟩,
  -- 191 matrix[665] upper · Q9ProfileRows.exposure_link(false, 5, 3)
  ⟨[(290, 1), (310, -1)], 0⟩,
  -- 192 matrix[666] upper · Q9ProfileRows.exposure_link(false, 5, 1)
  ⟨[(240, 1), (310, -1)], 0⟩,
  -- 193 matrix[667] upper · Q9ProfileRows.exposure_cap(false, 5)
  ⟨[(5, 1), (310, 6)], 14⟩,
  -- 194 matrix[672] upper · Q9ProfileRows.exposure_link(true, 15, 2)
  ⟨[(275, 1), (312, -1)], 0⟩,
  -- 195 matrix[676] upper · Q9ProfileRows.exposure_cap(true, 15)
  ⟨[(31, 1), (312, 6)], 14⟩,
  -- 196 matrix[700] upper · Q9ProfileRows.edge_overlap(false, 1, 1)
  ⟨[(1, 1), (35, 1), (101, -1)], 16⟩,
  -- 197 matrix[721] upper · Q9ProfileRows.edge_overlap(false, 3, 0)
  ⟨[(3, 1), (34, 1), (108, -1)], 16⟩,
  -- 198 matrix[724] upper · Q9ProfileRows.edge_overlap(false, 3, 1)
  ⟨[(3, 1), (33, 1), (109, -1)], 16⟩,
  -- 199 matrix[751] upper · Q9ProfileRows.edge_overlap(false, 5, 2)
  ⟨[(5, 1), (33, 1), (118, -1)], 16⟩,
  -- 200 matrix[790] upper · Q9ProfileRows.edge_overlap(false, 8, 3)
  ⟨[(8, 1), (32, 1), (131, -1)], 16⟩,
  -- 201 matrix[877] upper · Q9ProfileRows.mixed_free_selector(false, 6)
  ⟨[(6, -3), (70, 1), (235, 3)], 0⟩,
  -- 202 matrix[880] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 6)
  ⟨[(38, 2), (70, -1), (235, 32)], 32⟩,
  -- 203 matrix[881] upper · Q9ProfileRows.mixed_free_selector(false, 7)
  ⟨[(7, -3), (71, 1), (245, 3)], 0⟩,
  -- 204 matrix[885] upper · Q9ProfileRows.mixed_free_selector(false, 9)
  ⟨[(9, -3), (73, 1), (255, 3)], 0⟩,
  -- 205 matrix[888] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 9)
  ⟨[(41, 2), (73, -1), (255, 32)], 32⟩,
  -- 206 matrix[889] upper · Q9ProfileRows.mixed_free_selector(false, 10)
  ⟨[(10, -3), (74, 1), (265, 3)], 0⟩,
  -- 207 matrix[892] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 10)
  ⟨[(42, 2), (74, -1), (265, 32)], 32⟩,
  -- 208 matrix[893] upper · Q9ProfileRows.mixed_free_selector(false, 11)
  ⟨[(11, -3), (75, 1), (275, 3)], 0⟩,
  -- 209 matrix[897] upper · Q9ProfileRows.mixed_free_selector(false, 12)
  ⟨[(12, -3), (76, 1), (285, 3)], 0⟩,
  -- 210 matrix[900] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 12)
  ⟨[(44, 2), (76, -1), (285, 32)], 32⟩,
  -- 211 matrix[901] upper · Q9ProfileRows.mixed_free_selector(false, 13)
  ⟨[(13, -3), (77, 1), (295, 3)], 0⟩,
  -- 212 matrix[905] upper · Q9ProfileRows.mixed_free_selector(false, 14)
  ⟨[(14, -3), (78, 1), (305, 3)], 0⟩,
  -- 213 matrix[909] upper · Q9ProfileRows.opposite_zero_of_mixed_degree_le_two(false, 0)
  ⟨[(48, 1)], 0⟩,
  -- 214 matrix[910] upper · Q9ProfileRows.opposite_zero_of_mixed_degree_le_two(false, 1)
  ⟨[(49, 1)], 0⟩,
  -- 215 matrix[913] upper · Q9ProfileRows.opposite_zero_of_mixed_degree_le_two(false, 2)
  ⟨[(50, 1)], 0⟩,
  -- 216 matrix[916] upper · Q9ProfileRows.opposite_zero_of_mixed_degree_le_two(false, 3)
  ⟨[(51, 1)], 0⟩,
  -- 217 matrix[919] upper · Q9ProfileRows.opposite_zero_of_mixed_degree_le_two(false, 4)
  ⟨[(52, 1)], 0⟩,
  -- 218 matrix[922] upper · Q9ProfileRows.opposite_zero_of_mixed_degree_le_two(false, 5)
  ⟨[(53, 1)], 0⟩,
  -- 219 matrix[926] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.2(false, 8, 0)
  ⟨[(8, 2), (40, 1), (56, 2)], 29⟩,
  -- 220 matrix[1109] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 15, 0)
  ⟨[(31, 1), (46, 1)], 16⟩,
  -- 221 matrix[1112] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 15, 1)
  ⟨[(31, 1), (45, 1)], 16⟩,
  -- 222 matrix[1115] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 15, 2)
  ⟨[(31, 1), (43, 1)], 16⟩,
  -- 223 matrix[1118] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 15, 3)
  ⟨[(31, 1), (39, 1)], 16⟩,
  -- 224 matrix[1120] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 6)
  ⟨[(38, 1), (226, -9), (227, -8), (228, -7), (229, -3), (230, -3), (231, -9), (232, -8), (233, -9), (234, -9), (235, -9)], 0⟩,
  -- 225 matrix[1124] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 7)
  ⟨[(39, 1), (236, -9), (237, -8), (238, -7), (239, -3), (240, -3), (241, -9), (242, -8), (243, -9), (244, -9), (245, -9)], 0⟩,
  -- 226 matrix[1126] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 7)
  ⟨[(55, 2), (87, -1), (240, 32)], 32⟩,
  -- 227 matrix[1128] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 9)
  ⟨[(41, 1), (246, -9), (247, -8), (248, -7), (249, -3), (250, -3), (251, -9), (252, -8), (253, -9), (254, -9), (255, -9)], 0⟩,
  -- 228 matrix[1132] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 10)
  ⟨[(42, 1), (256, -9), (257, -8), (258, -7), (259, -3), (260, -3), (261, -9), (262, -8), (263, -9), (264, -9), (265, -9)], 0⟩,
  -- 229 matrix[1140] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 12)
  ⟨[(44, 1), (276, -9), (277, -8), (278, -7), (279, -3), (280, -3), (281, -9), (282, -8), (283, -9), (284, -9), (285, -9)], 0⟩,
  -- 230 matrix[1144] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 13)
  ⟨[(45, 1), (286, -9), (287, -8), (288, -7), (289, -3), (290, -3), (291, -9), (292, -8), (293, -9), (294, -9), (295, -9)], 0⟩,
  -- 231 matrix[1146] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 13)
  ⟨[(61, 2), (93, -1), (290, 32)], 32⟩,
  -- 232 matrix[1150] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 14)
  ⟨[(62, 2), (94, -1), (300, 32)], 32⟩,
  -- 233 matrix[1152] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.2(true, 15, 0)
  ⟨[(31, 2), (47, 2), (63, 1)], 29⟩,
  -- 234 root lower column 7 · Q9ProfileRows.chosen_lower_mixed for .chosen false 7
  ⟨[(7, -1)], -1⟩,
  -- 235 root lower column 14 · Q9ProfileRows.chosen_lower_mixed for .chosen false 14
  ⟨[(14, -1)], -1⟩,
  -- 236 root lower column 47 · Q9ProfileRows.eval_nonneg for .opposite false 15
  ⟨[(47, -1)], 0⟩,
  -- 237 root lower column 48 · Q9ProfileRows.eval_nonneg for .opposite true 0
  ⟨[(48, -1)], 0⟩,
  -- 238 root lower column 49 · Q9ProfileRows.eval_nonneg for .opposite true 1
  ⟨[(49, -1)], 0⟩,
  -- 239 root lower column 50 · Q9ProfileRows.eval_nonneg for .opposite true 2
  ⟨[(50, -1)], 0⟩,
  -- 240 root lower column 51 · Q9ProfileRows.eval_nonneg for .opposite true 3
  ⟨[(51, -1)], 0⟩,
  -- 241 root lower column 52 · Q9ProfileRows.eval_nonneg for .opposite true 4
  ⟨[(52, -1)], 0⟩,
  -- 242 root lower column 53 · Q9ProfileRows.eval_nonneg for .opposite true 5
  ⟨[(53, -1)], 0⟩,
  -- 243 root lower column 80 · Q9ProfileRows.eval_nonneg for .free true 0
  ⟨[(80, -1)], 0⟩,
  -- 244 root lower column 81 · Q9ProfileRows.eval_nonneg for .free true 1
  ⟨[(81, -1)], 0⟩,
  -- 245 root lower column 82 · Q9ProfileRows.eval_nonneg for .free true 2
  ⟨[(82, -1)], 0⟩,
  -- 246 root lower column 83 · Q9ProfileRows.eval_nonneg for .free true 3
  ⟨[(83, -1)], 0⟩,
  -- 247 root lower column 84 · Q9ProfileRows.eval_nonneg for .free true 4
  ⟨[(84, -1)], 0⟩,
  -- 248 root lower column 85 · Q9ProfileRows.eval_nonneg for .free true 5
  ⟨[(85, -1)], 0⟩,
  -- 249 root lower column 88 · Q9ProfileRows.eval_nonneg for .free true 8
  ⟨[(88, -1)], 0⟩,
  -- 250 root lower column 100 · Q9ProfileRows.eval_nonneg for .edge false 1 0
  ⟨[(100, -1)], 0⟩,
  -- 251 root lower column 105 · Q9ProfileRows.eval_nonneg for .edge false 2 1
  ⟨[(105, -1)], 0⟩,
  -- 252 root lower column 108 · Q9ProfileRows.eval_nonneg for .edge false 3 0
  ⟨[(108, -1)], 0⟩,
  -- 253 root lower column 114 · Q9ProfileRows.eval_nonneg for .edge false 4 2
  ⟨[(114, -1)], 0⟩,
  -- 254 root lower column 116 · Q9ProfileRows.eval_nonneg for .edge false 5 0
  ⟨[(116, -1)], 0⟩,
  -- 255 root lower column 118 · Q9ProfileRows.eval_nonneg for .edge false 5 2
  ⟨[(118, -1)], 0⟩,
  -- 256 root lower column 120 · Q9ProfileRows.eval_nonneg for .edge false 6 0
  ⟨[(120, -1)], 0⟩,
  -- 257 root lower column 121 · Q9ProfileRows.eval_nonneg for .edge false 6 1
  ⟨[(121, -1)], 0⟩,
  -- 258 root lower column 122 · Q9ProfileRows.eval_nonneg for .edge false 6 2
  ⟨[(122, -1)], 0⟩,
  -- 259 root lower column 125 · Q9ProfileRows.eval_nonneg for .edge false 7 1
  ⟨[(125, -1)], 0⟩,
  -- 260 root lower column 126 · Q9ProfileRows.eval_nonneg for .edge false 7 2
  ⟨[(126, -1)], 0⟩,
  -- 261 root lower column 127 · Q9ProfileRows.eval_nonneg for .edge false 7 3
  ⟨[(127, -1)], 0⟩,
  -- 262 root lower column 131 · Q9ProfileRows.eval_nonneg for .edge false 8 3
  ⟨[(131, -1)], 0⟩,
  -- 263 root lower column 132 · Q9ProfileRows.eval_nonneg for .edge false 9 0
  ⟨[(132, -1)], 0⟩,
  -- 264 root lower column 135 · Q9ProfileRows.eval_nonneg for .edge false 9 3
  ⟨[(135, -1)], 0⟩,
  -- 265 root lower column 137 · Q9ProfileRows.eval_nonneg for .edge false 10 1
  ⟨[(137, -1)], 0⟩,
  -- 266 root lower column 139 · Q9ProfileRows.eval_nonneg for .edge false 10 3
  ⟨[(139, -1)], 0⟩,
  -- 267 root lower column 141 · Q9ProfileRows.eval_nonneg for .edge false 11 1
  ⟨[(141, -1)], 0⟩,
  -- 268 root lower column 142 · Q9ProfileRows.eval_nonneg for .edge false 11 2
  ⟨[(142, -1)], 0⟩,
  -- 269 root lower column 143 · Q9ProfileRows.eval_nonneg for .edge false 11 3
  ⟨[(143, -1)], 0⟩,
  -- 270 root lower column 146 · Q9ProfileRows.eval_nonneg for .edge false 12 2
  ⟨[(146, -1)], 0⟩,
  -- 271 root lower column 147 · Q9ProfileRows.eval_nonneg for .edge false 12 3
  ⟨[(147, -1)], 0⟩,
  -- 272 root lower column 149 · Q9ProfileRows.eval_nonneg for .edge false 13 1
  ⟨[(149, -1)], 0⟩,
  -- 273 root lower column 150 · Q9ProfileRows.eval_nonneg for .edge false 13 2
  ⟨[(150, -1)], 0⟩,
  -- 274 root lower column 151 · Q9ProfileRows.eval_nonneg for .edge false 13 3
  ⟨[(151, -1)], 0⟩,
  -- 275 root lower column 153 · Q9ProfileRows.eval_nonneg for .edge false 14 1
  ⟨[(153, -1)], 0⟩,
  -- 276 root lower column 155 · Q9ProfileRows.eval_nonneg for .edge false 14 3
  ⟨[(155, -1)], 0⟩,
  -- 277 root lower column 159 · Q9ProfileRows.eval_nonneg for .edge false 15 3
  ⟨[(159, -1)], 0⟩,
  -- 278 root lower column 164 · Q9ProfileRows.eval_nonneg for .edge true 1 0
  ⟨[(164, -1)], 0⟩,
  -- 279 root lower column 168 · Q9ProfileRows.eval_nonneg for .edge true 2 0
  ⟨[(168, -1)], 0⟩,
  -- 280 root lower column 169 · Q9ProfileRows.eval_nonneg for .edge true 2 1
  ⟨[(169, -1)], 0⟩,
  -- 281 root lower column 172 · Q9ProfileRows.eval_nonneg for .edge true 3 0
  ⟨[(172, -1)], 0⟩,
  -- 282 root lower column 173 · Q9ProfileRows.eval_nonneg for .edge true 3 1
  ⟨[(173, -1)], 0⟩,
  -- 283 root lower column 180 · Q9ProfileRows.eval_nonneg for .edge true 5 0
  ⟨[(180, -1)], 0⟩,
  -- 284 root lower column 184 · Q9ProfileRows.eval_nonneg for .edge true 6 0
  ⟨[(184, -1)], 0⟩,
  -- 285 root lower column 185 · Q9ProfileRows.eval_nonneg for .edge true 6 1
  ⟨[(185, -1)], 0⟩,
  -- 286 root lower column 186 · Q9ProfileRows.eval_nonneg for .edge true 6 2
  ⟨[(186, -1)], 0⟩,
  -- 287 root lower column 189 · Q9ProfileRows.eval_nonneg for .edge true 7 1
  ⟨[(189, -1)], 0⟩,
  -- 288 root lower column 190 · Q9ProfileRows.eval_nonneg for .edge true 7 2
  ⟨[(190, -1)], 0⟩,
  -- 289 root lower column 191 · Q9ProfileRows.eval_nonneg for .edge true 7 3
  ⟨[(191, -1)], 0⟩,
  -- 290 root lower column 192 · Q9ProfileRows.eval_nonneg for .edge true 8 0
  ⟨[(192, -1)], 0⟩,
  -- 291 root lower column 196 · Q9ProfileRows.eval_nonneg for .edge true 9 0
  ⟨[(196, -1)], 0⟩,
  -- 292 root lower column 204 · Q9ProfileRows.eval_nonneg for .edge true 11 0
  ⟨[(204, -1)], 0⟩,
  -- 293 root lower column 206 · Q9ProfileRows.eval_nonneg for .edge true 11 2
  ⟨[(206, -1)], 0⟩,
  -- 294 root lower column 208 · Q9ProfileRows.eval_nonneg for .edge true 12 0
  ⟨[(208, -1)], 0⟩,
  -- 295 root lower column 212 · Q9ProfileRows.eval_nonneg for .edge true 13 0
  ⟨[(212, -1)], 0⟩,
  -- 296 root lower column 213 · Q9ProfileRows.eval_nonneg for .edge true 13 1
  ⟨[(213, -1)], 0⟩,
  -- 297 root lower column 216 · Q9ProfileRows.eval_nonneg for .edge true 14 0
  ⟨[(216, -1)], 0⟩,
  -- 298 root lower column 225 · Q9ProfileRows.direction_lower for .direction true
  ⟨[(225, -1)], -11⟩,
  -- 299 root lower column 226 · Q9ProfileRows.eval_nonneg for .mix 6 1 1
  ⟨[(226, -1)], 0⟩,
  -- 300 root lower column 227 · Q9ProfileRows.eval_nonneg for .mix 6 1 2
  ⟨[(227, -1)], 0⟩,
  -- 301 root lower column 228 · Q9ProfileRows.eval_nonneg for .mix 6 1 3
  ⟨[(228, -1)], 0⟩,
  -- 302 root lower column 229 · Q9ProfileRows.eval_nonneg for .mix 6 1 4
  ⟨[(229, -1)], 0⟩,
  -- 303 root lower column 231 · Q9ProfileRows.eval_nonneg for .mix 6 2 1
  ⟨[(231, -1)], 0⟩,
  -- 304 root lower column 232 · Q9ProfileRows.eval_nonneg for .mix 6 2 2
  ⟨[(232, -1)], 0⟩,
  -- 305 root lower column 233 · Q9ProfileRows.eval_nonneg for .mix 6 3 1
  ⟨[(233, -1)], 0⟩,
  -- 306 root lower column 234 · Q9ProfileRows.eval_nonneg for .mix 6 4 1
  ⟨[(234, -1)], 0⟩,
  -- 307 root lower column 235 · Q9ProfileRows.eval_nonneg for .mix 6 5 1
  ⟨[(235, -1)], 0⟩,
  -- 308 root lower column 236 · Q9ProfileRows.eval_nonneg for .mix 7 1 1
  ⟨[(236, -1)], 0⟩,
  -- 309 root lower column 237 · Q9ProfileRows.eval_nonneg for .mix 7 1 2
  ⟨[(237, -1)], 0⟩,
  -- 310 root lower column 238 · Q9ProfileRows.eval_nonneg for .mix 7 1 3
  ⟨[(238, -1)], 0⟩,
  -- 311 root lower column 239 · Q9ProfileRows.eval_nonneg for .mix 7 1 4
  ⟨[(239, -1)], 0⟩,
  -- 312 root lower column 241 · Q9ProfileRows.eval_nonneg for .mix 7 2 1
  ⟨[(241, -1)], 0⟩,
  -- 313 root lower column 242 · Q9ProfileRows.eval_nonneg for .mix 7 2 2
  ⟨[(242, -1)], 0⟩,
  -- 314 root lower column 243 · Q9ProfileRows.eval_nonneg for .mix 7 3 1
  ⟨[(243, -1)], 0⟩,
  -- 315 root lower column 244 · Q9ProfileRows.eval_nonneg for .mix 7 4 1
  ⟨[(244, -1)], 0⟩,
  -- 316 root lower column 246 · Q9ProfileRows.eval_nonneg for .mix 9 1 1
  ⟨[(246, -1)], 0⟩,
  -- 317 root lower column 247 · Q9ProfileRows.eval_nonneg for .mix 9 1 2
  ⟨[(247, -1)], 0⟩,
  -- 318 root lower column 248 · Q9ProfileRows.eval_nonneg for .mix 9 1 3
  ⟨[(248, -1)], 0⟩,
  -- 319 root lower column 249 · Q9ProfileRows.eval_nonneg for .mix 9 1 4
  ⟨[(249, -1)], 0⟩,
  -- 320 root lower column 251 · Q9ProfileRows.eval_nonneg for .mix 9 2 1
  ⟨[(251, -1)], 0⟩,
  -- 321 root lower column 252 · Q9ProfileRows.eval_nonneg for .mix 9 2 2
  ⟨[(252, -1)], 0⟩,
  -- 322 root lower column 253 · Q9ProfileRows.eval_nonneg for .mix 9 3 1
  ⟨[(253, -1)], 0⟩,
  -- 323 root lower column 254 · Q9ProfileRows.eval_nonneg for .mix 9 4 1
  ⟨[(254, -1)], 0⟩,
  -- 324 root lower column 256 · Q9ProfileRows.eval_nonneg for .mix 10 1 1
  ⟨[(256, -1)], 0⟩,
  -- 325 root lower column 257 · Q9ProfileRows.eval_nonneg for .mix 10 1 2
  ⟨[(257, -1)], 0⟩,
  -- 326 root lower column 258 · Q9ProfileRows.eval_nonneg for .mix 10 1 3
  ⟨[(258, -1)], 0⟩,
  -- 327 root lower column 259 · Q9ProfileRows.eval_nonneg for .mix 10 1 4
  ⟨[(259, -1)], 0⟩,
  -- 328 root lower column 261 · Q9ProfileRows.eval_nonneg for .mix 10 2 1
  ⟨[(261, -1)], 0⟩,
  -- 329 root lower column 262 · Q9ProfileRows.eval_nonneg for .mix 10 2 2
  ⟨[(262, -1)], 0⟩,
  -- 330 root lower column 263 · Q9ProfileRows.eval_nonneg for .mix 10 3 1
  ⟨[(263, -1)], 0⟩,
  -- 331 root lower column 264 · Q9ProfileRows.eval_nonneg for .mix 10 4 1
  ⟨[(264, -1)], 0⟩,
  -- 332 root lower column 266 · Q9ProfileRows.eval_nonneg for .mix 11 1 1
  ⟨[(266, -1)], 0⟩,
  -- 333 root lower column 267 · Q9ProfileRows.eval_nonneg for .mix 11 1 2
  ⟨[(267, -1)], 0⟩,
  -- 334 root lower column 268 · Q9ProfileRows.eval_nonneg for .mix 11 1 3
  ⟨[(268, -1)], 0⟩,
  -- 335 root lower column 269 · Q9ProfileRows.eval_nonneg for .mix 11 1 4
  ⟨[(269, -1)], 0⟩,
  -- 336 root lower column 271 · Q9ProfileRows.eval_nonneg for .mix 11 2 1
  ⟨[(271, -1)], 0⟩,
  -- 337 root lower column 272 · Q9ProfileRows.eval_nonneg for .mix 11 2 2
  ⟨[(272, -1)], 0⟩,
  -- 338 root lower column 273 · Q9ProfileRows.eval_nonneg for .mix 11 3 1
  ⟨[(273, -1)], 0⟩,
  -- 339 root lower column 274 · Q9ProfileRows.eval_nonneg for .mix 11 4 1
  ⟨[(274, -1)], 0⟩,
  -- 340 root lower column 276 · Q9ProfileRows.eval_nonneg for .mix 12 1 1
  ⟨[(276, -1)], 0⟩,
  -- 341 root lower column 277 · Q9ProfileRows.eval_nonneg for .mix 12 1 2
  ⟨[(277, -1)], 0⟩,
  -- 342 root lower column 278 · Q9ProfileRows.eval_nonneg for .mix 12 1 3
  ⟨[(278, -1)], 0⟩,
  -- 343 root lower column 279 · Q9ProfileRows.eval_nonneg for .mix 12 1 4
  ⟨[(279, -1)], 0⟩,
  -- 344 root lower column 281 · Q9ProfileRows.eval_nonneg for .mix 12 2 1
  ⟨[(281, -1)], 0⟩,
  -- 345 root lower column 282 · Q9ProfileRows.eval_nonneg for .mix 12 2 2
  ⟨[(282, -1)], 0⟩,
  -- 346 root lower column 283 · Q9ProfileRows.eval_nonneg for .mix 12 3 1
  ⟨[(283, -1)], 0⟩,
  -- 347 root lower column 284 · Q9ProfileRows.eval_nonneg for .mix 12 4 1
  ⟨[(284, -1)], 0⟩,
  -- 348 root lower column 286 · Q9ProfileRows.eval_nonneg for .mix 13 1 1
  ⟨[(286, -1)], 0⟩,
  -- 349 root lower column 287 · Q9ProfileRows.eval_nonneg for .mix 13 1 2
  ⟨[(287, -1)], 0⟩,
  -- 350 root lower column 288 · Q9ProfileRows.eval_nonneg for .mix 13 1 3
  ⟨[(288, -1)], 0⟩,
  -- 351 root lower column 289 · Q9ProfileRows.eval_nonneg for .mix 13 1 4
  ⟨[(289, -1)], 0⟩,
  -- 352 root lower column 291 · Q9ProfileRows.eval_nonneg for .mix 13 2 1
  ⟨[(291, -1)], 0⟩,
  -- 353 root lower column 292 · Q9ProfileRows.eval_nonneg for .mix 13 2 2
  ⟨[(292, -1)], 0⟩,
  -- 354 root lower column 293 · Q9ProfileRows.eval_nonneg for .mix 13 3 1
  ⟨[(293, -1)], 0⟩,
  -- 355 root lower column 294 · Q9ProfileRows.eval_nonneg for .mix 13 4 1
  ⟨[(294, -1)], 0⟩,
  -- 356 root lower column 296 · Q9ProfileRows.eval_nonneg for .mix 14 1 1
  ⟨[(296, -1)], 0⟩,
  -- 357 root lower column 297 · Q9ProfileRows.eval_nonneg for .mix 14 1 2
  ⟨[(297, -1)], 0⟩,
  -- 358 root lower column 298 · Q9ProfileRows.eval_nonneg for .mix 14 1 3
  ⟨[(298, -1)], 0⟩,
  -- 359 root lower column 301 · Q9ProfileRows.eval_nonneg for .mix 14 2 1
  ⟨[(301, -1)], 0⟩,
  -- 360 root lower column 302 · Q9ProfileRows.eval_nonneg for .mix 14 2 2
  ⟨[(302, -1)], 0⟩,
  -- 361 root lower column 303 · Q9ProfileRows.eval_nonneg for .mix 14 3 1
  ⟨[(303, -1)], 0⟩,
  -- 362 root lower column 304 · Q9ProfileRows.eval_nonneg for .mix 14 4 1
  ⟨[(304, -1)], 0⟩,
  -- 363 root upper column 15 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 15
  ⟨[(15, 1)], 0⟩,
  -- 364 root upper column 16 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 0
  ⟨[(16, 1)], 0⟩,
  -- 365 root upper column 17 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 1
  ⟨[(17, 1)], 0⟩,
  -- 366 root upper column 18 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 2
  ⟨[(18, 1)], 0⟩,
  -- 367 root upper column 19 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 3
  ⟨[(19, 1)], 0⟩,
  -- 368 root upper column 20 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 4
  ⟨[(20, 1)], 0⟩,
  -- 369 root upper column 21 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 5
  ⟨[(21, 1)], 0⟩,
  -- 370 root upper column 23 · Q9ProfileRows.chosen_upper_mixed for .chosen true 7
  ⟨[(23, 1)], 5⟩,
  -- 371 root upper column 24 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 8
  ⟨[(24, 1)], 0⟩
]

private def node4 : Refutation 313 :=
  (.combination [
    (0, 829748640), (1, 863806440), (2, 1727612880), (3, 836900820), (4, 535092390), (5, 33534270),
    (6, 22356180), (8, 67068540), (9, 67068540), (10, 100602810), (15, 55890450), (16, 89424720),
    (18, 33534270), (19, 67068540), (20, 8968540), (21, 22356180), (22, 55890450), (24, 8968540),
    (25, 33534270), (26, 67068540), (27, 8968540), (28, 22356180), (29, 55890450), (30, 8968540),
    (31, 8968540), (32, 24565730), (33, 2209550), (34, 22356180), (35, 33534270), (40, 53680900),
    (41, 11178090), (42, 76037080), (43, 33534270), (44, 55890450), (45, 53680900), (46, 76037080),
    (47, 33534270), (48, 55890450), (49, 53680900), (50, 33534270), (51, 76037080), (52, 8968540),
    (53, 53680900), (54, 20146630), (55, 44712360), (58, 981377355), (59, 372853355), (61, 26600525),
    (62, 35876330), (63, 44983225), (64, 121987460), (66, 71583750), (67, 71583750), (68, 107460080),
    (69, 89966450), (70, 68097575), (71, 125473635), (73, 44983225), (74, 44983225), (75, 80859555),
    (76, 89966450), (77, 222358325), (79, 175188510), (80, 121987460), (82, 148587985), (83, 148587985),
    (85, 26600525), (86, 26600525), (87, 192682140), (89, 192682140), (91, 139481090), (93, 222358325),
    (94, 130205285), (95, 130205285), (97, 103604760), (98, 103604760), (99, 28787115), (101, 7089215),
    (102, 60290265), (104, 21616595), (105, 55387640), (108, 55387640), (109, 7089215), (110, 89966450),
    (111, 21616595), (117, 35876330), (118, 53201050), (119, 121987460), (120, 26600525), (121, 26600525),
    (122, 64663445), (123, 95386935), (124, 44094155), (127, 44094155), (128, 29676185), (130, 889070),
    (131, 51292780), (132, 100370865), (134, 100370865), (136, 21616595), (137, 28827190), (138, 8217825),
    (139, 51143295), (140, 16156035), (141, 205603055), (142, 17762500), (143, 18382700), (144, 18382700),
    (146, 154629895), (147, 89966450), (148, 243974920), (149, 4238938620), (150, 635695200), (151, 669229470),
    (152, 736298010), (153, 702763740), (154, 736298010), (155, 702763740), (156, 9603952470), (157, 863806440),
    (158, 1371993210), (159, 10949113770), (160, 870435090), (161, 1292191635), (162, 306013995), (163, 333886770),
    (164, 201205620), (165, 10299909620), (166, 997943520), (167, 1244595940), (168, 271353880), (169, 9821617925),
    (170, 1065012060), (171, 1034578405), (172, 389009390), (173, 9851605050), (174, 1098546330), (175, 1061178930),
    (176, 383018230), (177, 9768885481), (178, 1077761274), (179, 1143336005), (180, 291714185), (181, 8718583335),
    (182, 1098546330), (183, 1282489950), (184, 226370655), (185, 9636255440), (186, 1165614870), (187, 1273461980),
    (188, 306981150), (189, 103952555), (190, 268429315), (197, 55495440), (198, 9249240), (201, 67068540),
    (202, 67068540), (203, 201205620), (206, 13387640), (208, 8968540), (210, 8968540), (211, 31324720),
    (212, 4249738), (213, 13218278), (214, 31324720), (215, 76037080), (224, 156647575), (226, 8282085),
    (227, 626726660), (228, 287864850), (230, 212267160), (231, 27543110), (232, 116338839), (235, 20609365),
    (236, 55619585), (240, 26474000), (241, 139809845), (242, 133997115), (243, 153663895), (244, 142383850),
    (245, 218327340), (252, 28787115), (253, 22356180), (254, 67068540), (255, 22356180), (256, 67068540),
    (257, 22356180), (259, 8968540), (260, 76037080), (261, 76037080), (262, 53680900), (263, 53680900),
    (264, 44712360), (266, 31324720), (267, 210174160), (268, 76037080), (269, 210174160), (270, 44712360),
    (271, 35743820), (272, 178849440), (273, 76037080), (274, 210174160), (275, 35743820), (276, 44712360),
    (277, 178849440), (279, 125168540), (280, 143105620), (281, 53201050), (282, 26600525), (283, 35707420),
    (284, 26600525), (285, 9106895), (286, 53201050), (287, 53201050), (288, 120929480), (289, 85222060),
    (290, 67728430), (291, 58621535), (294, 81988165), (295, 53201050), (298, 82877235), (299, 82877235),
    (300, 73810415), (302, 1727612880), (303, 982346330), (304, 237079780), (305, 1371993210), (306, 863806440),
    (307, 118539890), (311, 1605493470), (312, 907180680), (313, 208867890), (314, 680163645), (315, 1041072375),
    (316, 342759585), (317, 476651280), (318, 218244180), (319, 2076657520), (320, 1315682620), (321, 554707720),
    (322, 701888180), (323, 1350067880), (324, 589092980), (325, 623478240), (326, 168242480), (327, 1638998620),
    (328, 1020972715), (329, 402946810), (330, 256559625), (331, 962995950), (332, 344970045), (333, 286993280),
    (335, 1946606340), (336, 1268445640), (337, 590284940), (338, 295142470), (339, 1231078240), (340, 552917540),
    (341, 515550140), (342, 183040270), (343, 2125025876), (344, 1389742895), (345, 654459914), (346, 559907635),
    (347, 1338978787), (348, 603695806), (349, 552931698), (350, 58598794), (351, 2941987230), (352, 1885867935),
    (353, 829748640), (355, 2069811555), (356, 1013692260), (357, 1197635880), (358, 551830860), (359, 2592461340),
    (360, 1625980510), (361, 659499680), (362, 1733827620), (363, 767346790), (364, 875193900), (365, 323541330),
    (366, 401844695), (367, 199028480), (368, 399556535), (369, 542255315), (370, 575789585), (371, 550642050),
    (372, 640453030), (374, 398820170)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node4_checked : check (⟨[(290, 1)], 0⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: rows) node4 = true :=
  by decide +kernel

private def node5 : Refutation 313 :=
  (.combination [
    (0, 44115000492), (1, 6332643624), (2, 12665287248), (3, 6332643624), (4, 4391152912), (5, 198183968),
    (6, 79429632), (7, 28705112), (8, 476579760), (9, 449411044), (10, 647595012), (11, 66530864),
    (12, 20520456), (13, 66530864), (15, 264125844), (16, 462309812), (17, 15217356), (18, 230706620),
    (19, 428890588), (20, 61227764), (21, 111952284), (22, 310136252), (23, 46010408), (24, 61227764),
    (25, 213401324), (26, 411585292), (27, 15217356), (28, 94646988), (29, 292830956), (30, 15217356),
    (32, 198183968), (33, 118754336), (34, 94646988), (35, 225352684), (36, 27168716), (37, 81748220),
    (38, 20520456), (39, 66530864), (40, 425855240), (41, 227671272), (42, 505284872), (43, 245873140),
    (44, 325302772), (45, 425855240), (46, 476579760), (47, 263178436), (48, 342608068), (49, 397150128),
    (50, 274578252), (51, 476579760), (53, 393332588), (54, 195148620), (55, 162676804), (56, 3817540),
    (57, 61227764), (58, 6873228144), (59, 3245813608), (62, 630289716), (63, 648136132), (64, 1158313328),
    (66, 630289716), (67, 630289716), (68, 1260579432), (69, 1278425848), (70, 1547438764), (71, 66631536),
    (73, 630289716), (74, 630289716), (75, 1260579432), (76, 1278425848), (77, 1614070300), (79, 1943575656),
    (80, 1614070300), (82, 1943575656), (83, 1614070300), (87, 1925729240), (88, 17846416), (89, 1158313328),
    (91, 1925729240), (92, 17846416), (93, 335644452), (94, 1295439524), (95, 1295439524), (97, 1295439524),
    (98, 1295439524), (100, 174532744), (101, 1086046688), (102, 648136132), (103, 528023612), (106, 174532744),
    (107, 174532744), (109, 1260579432), (111, 702556356), (112, 455756972), (115, 455756972), (118, 329505356),
    (119, 702556356), (120, 455756972), (121, 455756972), (123, 702556356), (129, 767415912), (130, 473603388),
    (131, 1158313328), (132, 437910556), (133, 822668876), (135, 35692832), (136, 720402772), (137, 238389568),
    (138, 137126196), (139, 391900148), (140, 865503536), (141, 1574858320), (142, 640504964), (143, 192379160),
    (144, 192379160), (145, 329505356), (147, 1296272264), (148, 2646132012), (149, 32793864432), (150, 4984410492),
    (151, 5494255684), (152, 5640523764), (153, 5275551260), (154, 5692439652), (155, 5269645780), (156, 75316827012),
    (157, 6332643624), (158, 10759546716), (159, 85798884144), (160, 6643254564), (161, 10759546716), (162, 2005627048),
    (163, 2960119308), (164, 1349527456), (165, 79907198112), (166, 7610209344), (167, 7610209344), (168, 3805104672),
    (169, 77817592948), (170, 7848498240), (171, 8570004416), (172, 2744046228), (173, 76941430596), (174, 8204761248),
    (175, 8240499060), (176, 3174814956), (177, 78705026988), (178, 7762382904), (179, 7640644056), (180, 3637713756),
    (181, 76956290244), (182, 8118645912), (183, 8186959812), (184, 3192661372), (185, 77881857923), (186, 8653287299),
    (187, 9163255168), (188, 2961413632), (189, 1349811512), (190, 2473139576), (191, 1039160556), (192, 839179140),
    (193, 313056616), (194, 4674341280), (196, 779056880), (199, 46010408), (200, 57821368), (201, 350357528),
    (203, 1349527456), (206, 222291316), (210, 61227764), (211, 298736436), (213, 15217356), (214, 252726028),
    (215, 400185476), (216, 152272264), (217, 362829844), (227, 5062149936), (228, 2715477236), (231, 807552192),
    (233, 22258512), (234, 1260579432), (235, 101263372), (238, 296352491), (239, 17244036), (242, 431574368),
    (243, 66601864), (244, 9886868), (245, 25003552), (252, 174532744), (253, 304039536), (254, 416888392),
    (255, 179687304), (256, 405488576), (257, 237508672), (258, 338957712), (259, 15217356), (260, 411585292),
    (261, 400185476), (262, 174076620), (263, 162676804), (264, 162676804), (266, 319256892), (267, 1364744812),
    (268, 478116156), (269, 1410755220), (270, 97631500), (271, 101449040), (272, 1112018784), (273, 420705932),
    (274, 1364744812), (275, 147459448), (276, 86231684), (277, 1112018784), (278, 11399816), (279, 949341980),
    (280, 964559336), (288, 665149808), (289, 647303392), (290, 665149808), (291, 647303392), (292, 329505356),
    (293, 174532744), (297, 822668876), (298, 437910556), (300, 430768728), (302, 12665287248), (303, 6967890468),
    (304, 1270493688), (305, 10759546716), (306, 6332643624), (307, 635246844), (311, 13872382020), (312, 7833939588),
    (313, 1795497156), (314, 5909113480), (315, 9234754504), (316, 3196312072), (317, 4597126988), (318, 1965126520),
    (319, 7610209344), (320, 3805104672), (323, 3805104672), (327, 12970427144), (328, 7952021148), (329, 2933615152),
    (330, 3081911960), (331, 7865975132), (332, 2847569136), (333, 2761523120), (334, 401117336), (335, 12873945948),
    (336, 7808261844), (337, 2742577740), (338, 851708592), (339, 7843999656), (340, 2778315552), (341, 2814053364),
    (342, 958922028), (343, 8736293688), (344, 4733363388), (345, 730433088), (346, 365216544), (347, 4611624540),
    (348, 608694240), (349, 486955392), (351, 12560437332), (352, 7588397404), (353, 2616357476), (354, 903754456),
    (355, 7634452792), (356, 2662412864), (357, 2708468252), (358, 975145084), (359, 15644110976), (360, 9442269440),
    (361, 3240427904), (362, 9952237309), (363, 3750395773), (364, 4260363642), (365, 1529903607), (366, 1444272832),
    (367, 1545387268), (368, 1102173612), (369, 4790350336), (370, 5155322840), (371, 4282677476), (372, 3864956056),
    (374, 3476260356)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node5_checked : check (⟨[(290, -1)], -1⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: rows) node5 = true :=
  by decide +kernel

private def node3 : Refutation 313 :=
  .split 290 0 node4 node5

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node3_checked : check (⟨[(234, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: rows) node3 = true :=
  Bool.and_eq_true_iff.mpr ⟨node4_checked, node5_checked⟩

private def node6 : Refutation 313 :=
  (.combination [
    (0, 1581614), (2, 330866), (3, 315778), (7, 33410), (8, 15088), (9, 15088),
    (10, 15088), (11, 15088), (12, 15088), (13, 8620), (34, 26942), (35, 26942),
    (36, 6468), (37, 6468), (38, 6468), (39, 33410), (40, 33410), (41, 33410),
    (42, 33410), (43, 33410), (44, 33410), (45, 33410), (46, 33410), (47, 33410),
    (48, 33410), (49, 33410), (50, 33410), (52, 33410), (53, 33410), (57, 431096),
    (58, 176068), (59, 12264), (61, 12264), (62, 12264), (63, 255028), (64, 12264),
    (69, 218236), (71, 12264), (76, 230500), (77, 12264), (78, 215548), (79, 230500),
    (80, 12264), (81, 203284), (82, 242764), (83, 12264), (86, 215548), (88, 230500),
    (89, 12264), (90, 203284), (92, 242764), (93, 215548), (94, 215548), (95, 39480),
    (96, 227812), (97, 203284), (99, 24528), (102, 145494), (103, 109534), (105, 12264),
    (106, 12264), (108, 24528), (109, 24528), (110, 267292), (112, 12264), (113, 12264),
    (115, 24528), (117, 24528), (118, 267292), (122, 255028), (124, 12264), (125, 12264),
    (127, 24528), (128, 24528), (130, 267292), (135, 255028), (141, 470576), (142, 27216),
    (143, 27216), (144, 39480), (145, 39480), (146, 39480), (147, 485528), (148, 1906522),
    (149, 285602), (150, 330866), (151, 330866), (152, 315778), (153, 330866), (154, 315778),
    (155, 6864300), (156, 330866), (157, 1117220), (158, 5973579), (159, 403409), (160, 1114532),
    (161, 2688), (162, 150892), (163, 86600), (164, 4590600), (165, 431600), (166, 443360),
    (167, 212860), (168, 4590600), (169, 431600), (170, 443360), (171, 212860), (172, 4526508),
    (173, 431096), (174, 431096), (175, 215548), (176, 4590600), (177, 431600), (178, 443360),
    (179, 212860), (180, 4526508), (181, 431096), (182, 431096), (183, 215548), (184, 4526508),
    (185, 431096), (186, 431096), (187, 215548), (188, 165984), (189, 91732), (191, 90528),
    (192, 15088), (194, 90528), (195, 15088), (202, 75440), (206, 168), (207, 168),
    (208, 168), (209, 168), (211, 168), (212, 168), (216, 112494), (217, 112494),
    (218, 115318), (219, 112494), (220, 115318), (221, 6080), (226, 315778), (227, 313090),
    (228, 24528), (229, 8820), (230, 8820), (231, 8820), (236, 72543), (238, 42168),
    (245, 12264), (246, 12264), (247, 12264), (248, 12264), (249, 12264), (250, 12264),
    (251, 24528), (252, 15088), (253, 15088), (255, 15088), (265, 6468), (266, 66820),
    (267, 6468), (268, 66820), (271, 66820), (272, 6468), (273, 66820), (276, 66820),
    (278, 66820), (279, 66820), (287, 203284), (288, 203284), (289, 215548), (290, 215548),
    (295, 14952), (298, 14952), (299, 14952), (300, 206790), (301, 2574212), (302, 1772770),
    (303, 971328), (304, 1117220), (305, 2243346), (306, 1441904), (307, 1912480), (309, 1250748),
    (310, 1597508), (311, 798754), (313, 143204), (314, 1196787), (315, 398033), (316, 796066),
    (317, 398033), (318, 443360), (319, 221680), (321, 17640), (322, 224620), (323, 2940),
    (324, 5880), (326, 443360), (327, 221680), (329, 17640), (330, 224620), (331, 2940),
    (332, 5880), (334, 431096), (335, 215548), (338, 215548), (342, 443360), (343, 221680),
    (345, 17640), (346, 224620), (347, 2940), (348, 5880), (350, 431096), (351, 215548),
    (354, 215548), (358, 431096), (359, 215548), (361, 215548), (365, 81648), (366, 400522),
    (367, 367522), (368, 583070), (369, 598158), (370, 583070), (371, 598158), (373, 252498)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node6_checked : check (⟨[(234, -1)], -1⟩ :: ⟨[(235, 1)], 0⟩ :: rows) node6 = true :=
  by decide +kernel

private def node2 : Refutation 313 :=
  .split 234 0 node3 node6

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node2_checked : check (⟨[(235, 1)], 0⟩ :: rows) node2 = true :=
  Bool.and_eq_true_iff.mpr ⟨node3_checked, node6_checked⟩

private def node7 : Refutation 313 :=
  (.combination [
    (0, 302100), (1, 14304), (2, 14304), (6, 1538), (33, 1538), (34, 1538),
    (38, 1538), (39, 1538), (40, 1538), (41, 1538), (42, 1538), (43, 1538),
    (44, 1538), (45, 1538), (46, 1538), (47, 1538), (48, 1538), (49, 1538),
    (51, 1538), (52, 1538), (56, 18918), (57, 8049), (58, 438), (60, 438),
    (61, 438), (62, 10869), (63, 438), (68, 9555), (70, 438), (75, 9993),
    (76, 438), (77, 9459), (78, 9993), (79, 438), (80, 9021), (81, 10431),
    (82, 438), (85, 9459), (87, 9993), (88, 438), (89, 9021), (91, 10431),
    (92, 9459), (93, 9459), (94, 1410), (95, 9897), (96, 9021), (98, 876),
    (101, 4614), (102, 6255), (104, 438), (105, 438), (107, 876), (108, 876),
    (109, 11307), (111, 438), (112, 438), (114, 876), (116, 876), (117, 11307),
    (121, 10869), (123, 438), (124, 438), (126, 876), (127, 876), (129, 11307),
    (134, 10869), (140, 20328), (141, 972), (142, 972), (143, 1410), (144, 1410),
    (145, 1410), (146, 20862), (147, 84286), (148, 14304), (149, 14304), (150, 14304),
    (151, 14304), (152, 14304), (153, 14304), (154, 279285), (155, 35760), (156, 48705),
    (157, 242880), (158, 14304), (159, 42624), (160, 96), (161, 462), (162, 8241),
    (163, 200928), (164, 18936), (165, 19356), (166, 9363), (167, 200928), (168, 18936),
    (169, 19356), (170, 9363), (171, 198639), (172, 18918), (173, 18918), (174, 9459),
    (175, 200928), (176, 18936), (177, 19356), (178, 9363), (179, 198639), (180, 18918),
    (181, 18918), (182, 9459), (183, 198639), (184, 18918), (185, 18918), (186, 9459),
    (187, 6621), (188, 4344), (202, 7152), (203, 7152), (205, 6), (206, 6),
    (207, 6), (208, 6), (210, 6), (211, 6), (215, 5052), (216, 5052),
    (217, 4614), (218, 5052), (219, 4614), (220, 987), (221, 231), (222, 231),
    (223, 231), (226, 14208), (227, 876), (228, 315), (229, 315), (230, 315),
    (237, 1275), (244, 438), (245, 438), (246, 438), (247, 438), (248, 438),
    (249, 438), (250, 876), (263, 3076), (265, 3076), (267, 3076), (270, 3076),
    (272, 3076), (275, 3076), (277, 3076), (278, 3076), (286, 9021), (287, 9021),
    (288, 9459), (289, 9459), (294, 534), (297, 534), (298, 534), (299, 8798),
    (300, 194820), (301, 146115), (302, 97410), (303, 48705), (304, 159060), (305, 110355),
    (306, 123300), (307, 87540), (309, 56640), (310, 28320), (312, 14400), (313, 42432),
    (314, 14112), (315, 28224), (316, 14112), (317, 19356), (318, 9678), (320, 630),
    (321, 9783), (322, 105), (323, 210), (325, 19356), (326, 9678), (328, 630),
    (329, 9783), (330, 105), (331, 210), (333, 18918), (334, 9459), (337, 9459),
    (341, 19356), (342, 9678), (344, 630), (345, 9783), (346, 105), (347, 210),
    (349, 18918), (350, 9459), (353, 9459), (357, 18918), (358, 9459), (360, 9459),
    (364, 3609), (365, 15483), (366, 15921), (367, 25380), (368, 25380), (369, 25380),
    (370, 25380), (371, 5985), (372, 6588)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node7_checked : check (⟨[(235, -1)], -1⟩ :: rows) node7 = true :=
  by decide +kernel

private def certificate : Refutation 313 :=
  .split 235 0 node2 node7

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem checked : check (rows) certificate = true :=
  Bool.and_eq_true_iff.mpr ⟨node2_checked, node7_checked⟩

private theorem no_profile (x : Fin 313 → ℤ) (h : ∀ r ∈ rows, lhs x r ≤ r.rhs) : False :=
  false_of_checked x rows certificate checked h

open D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
open Q9DisconnectedRowCatalogue

def layout : Bool → Finset Q9MonochromaticProfiles.Mask
  | false => {0, 1, 2, 3, 4, 5, 8}
  | true => {15}

private def exposures : List (Bool × Q9MonochromaticProfiles.Mask) := [(false, 1), (false, 2), (false, 3), (false, 4), (false, 5), (false, 8), (true, 15)]

private def columns : Vector Q9ProfileRows.Variable 313 :=
  ⟨profileColumns layout exposures, by decide +kernel⟩

private def specs : List Spec := [
  .chosenSum false true,
  .oppositeSum false true,
  .freeSum false true,
  .edgeSum false 0 true,
  .edgeSum false 2 true,
  .edgeSum false 3 false,
  .chosenDegree false 0 false,
  .oppositeDegree false 0 true,
  .edgeTarget false 0 0,
  .edgeTarget false 0 1,
  .edgeTarget false 0 2,
  .edgeTarget false 0 3,
  .chosenDegree false 1 false,
  .oppositeDegree false 1 true,
  .edgeTarget false 1 3,
  .chosenDegree false 2 false,
  .oppositeDegree false 2 true,
  .edgeTarget false 2 2,
  .chosenDegree false 3 false,
  .oppositeDegree false 3 true,
  .edgeTarget false 3 2,
  .edgeTarget false 3 3,
  .chosenDegree false 4 false,
  .oppositeDegree false 4 true,
  .edgeTarget false 4 1,
  .chosenDegree false 5 false,
  .oppositeDegree false 5 true,
  .edgeTarget false 5 3,
  .chosenDegree false 6 true,
  .oppositeDegree false 6 true,
  .chosenDegree false 7 false,
  .oppositeDegree false 7 true,
  .chosenDegree false 8 true,
  .oppositeDegree false 8 false,
  .edgeTarget false 8 0,
  .edgeTarget false 8 1,
  .edgeTarget false 8 2,
  .chosenDegree false 9 true,
  .oppositeDegree false 9 false,
  .chosenDegree false 10 true,
  .oppositeDegree false 10 false,
  .chosenDegree false 11 true,
  .oppositeDegree false 11 false,
  .chosenDegree false 12 true,
  .oppositeDegree false 12 false,
  .chosenDegree false 13 true,
  .oppositeDegree false 13 false,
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
  .edgeSum true 0 true,
  .edgeSum true 0 false,
  .edgeSum true 1 true,
  .edgeSum true 2 true,
  .edgeSum true 3 true,
  .chosenDegree true 0 true,
  .chosenDegree true 0 false,
  .oppositeDegree true 0 true,
  .edgeTarget true 0 1,
  .edgeTarget true 0 2,
  .edgeSource true 0 3,
  .edgeTarget true 0 3,
  .chosenDegree true 1 true,
  .chosenDegree true 1 false,
  .oppositeDegree true 1 true,
  .edgeTarget true 1 1,
  .edgeTarget true 1 2,
  .edgeSource true 1 3,
  .chosenDegree true 2 true,
  .edgeSource true 2 2,
  .edgeSource true 2 3,
  .chosenDegree true 3 true,
  .edgeSource true 3 2,
  .edgeSource true 3 3,
  .chosenDegree true 4 true,
  .chosenDegree true 4 false,
  .oppositeDegree true 4 true,
  .edgeSource true 4 1,
  .edgeSource true 4 2,
  .edgeSource true 4 3,
  .chosenDegree true 5 true,
  .edgeSource true 5 1,
  .edgeTarget true 5 2,
  .edgeSource true 5 3,
  .chosenDegree true 6 true,
  .oppositeDegree true 6 false,
  .edgeSource true 6 3,
  .chosenDegree true 7 true,
  .oppositeDegree true 7 false,
  .chosenDegree true 8 true,
  .oppositeDegree true 8 true,
  .edgeSource true 8 1,
  .edgeSource true 8 2,
  .edgeSource true 8 3,
  .edgeTarget true 8 3,
  .chosenDegree true 9 true,
  .chosenDegree true 9 false,
  .oppositeDegree true 9 true,
  .oppositeDegree true 9 false,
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
  .oppositeDegree true 11 false,
  .edgeTarget true 11 1,
  .edgeTarget true 11 3,
  .chosenDegree true 12 true,
  .chosenDegree true 12 false,
  .oppositeDegree true 12 true,
  .oppositeDegree true 12 false,
  .edgeSource true 12 0,
  .edgeSource true 12 1,
  .edgeTarget true 12 2,
  .edgeTarget true 12 3,
  .chosenDegree true 13 true,
  .oppositeDegree true 13 true,
  .oppositeDegree true 13 false,
  .edgeTarget true 13 2,
  .edgeTarget true 13 3,
  .chosenDegree true 14 true,
  .oppositeDegree true 14 false,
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
  .totalCap 3,
  .totalCap 4,
  .totalCap 5,
  .mixedOneHot 6 false,
  .mixedChosen false 6 false,
  .mixedChosen true 6 false,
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
  .exposureLink false 3 3,
  .exposureLink false 3 2,
  .exposureCap false 3,
  .exposureLink false 5 3,
  .exposureLink false 5 1,
  .exposureCap false 5,
  .exposureLink true 15 2,
  .exposureCap true 15,
  .edgeOverlap false 1 1,
  .edgeOverlap false 3 0,
  .edgeOverlap false 3 1,
  .edgeOverlap false 5 2,
  .edgeOverlap false 8 3,
  .mixedFree false 6,
  .mixedFiveOpposite false 6,
  .mixedFree false 7,
  .mixedFree false 9,
  .mixedFiveOpposite false 9,
  .mixedFree false 10,
  .mixedFiveOpposite false 10,
  .mixedFree false 11,
  .mixedFree false 12,
  .mixedFiveOpposite false 12,
  .mixedFree false 13,
  .mixedFree false 14,
  .oppositeZero false 0,
  .oppositeZero false 1,
  .oppositeZero false 2,
  .oppositeZero false 3,
  .oppositeZero false 4,
  .oppositeZero false 5,
  .exposedForeign false 8 0,
  .crossOpposite true 15 0,
  .crossOpposite true 15 1,
  .crossOpposite true 15 2,
  .crossOpposite true 15 3,
  .receiver true 6,
  .receiver true 7,
  .mixedFiveOpposite true 7,
  .receiver true 9,
  .receiver true 10,
  .receiver true 12,
  .receiver true 13,
  .mixedFiveOpposite true 13,
  .mixedFiveOpposite true 14,
  .exposedForeign true 15 0,
  .chosenLowerMixed false 7,
  .chosenLowerMixed false 14,
  .nonneg (.opposite false 15),
  .nonneg (.opposite true 0),
  .nonneg (.opposite true 1),
  .nonneg (.opposite true 2),
  .nonneg (.opposite true 3),
  .nonneg (.opposite true 4),
  .nonneg (.opposite true 5),
  .nonneg (.free true 0),
  .nonneg (.free true 1),
  .nonneg (.free true 2),
  .nonneg (.free true 3),
  .nonneg (.free true 4),
  .nonneg (.free true 5),
  .nonneg (.free true 8),
  .nonneg (.edge false 1 0),
  .nonneg (.edge false 2 1),
  .nonneg (.edge false 3 0),
  .nonneg (.edge false 4 2),
  .nonneg (.edge false 5 0),
  .nonneg (.edge false 5 2),
  .nonneg (.edge false 6 0),
  .nonneg (.edge false 6 1),
  .nonneg (.edge false 6 2),
  .nonneg (.edge false 7 1),
  .nonneg (.edge false 7 2),
  .nonneg (.edge false 7 3),
  .nonneg (.edge false 8 3),
  .nonneg (.edge false 9 0),
  .nonneg (.edge false 9 3),
  .nonneg (.edge false 10 1),
  .nonneg (.edge false 10 3),
  .nonneg (.edge false 11 1),
  .nonneg (.edge false 11 2),
  .nonneg (.edge false 11 3),
  .nonneg (.edge false 12 2),
  .nonneg (.edge false 12 3),
  .nonneg (.edge false 13 1),
  .nonneg (.edge false 13 2),
  .nonneg (.edge false 13 3),
  .nonneg (.edge false 14 1),
  .nonneg (.edge false 14 3),
  .nonneg (.edge false 15 3),
  .nonneg (.edge true 1 0),
  .nonneg (.edge true 2 0),
  .nonneg (.edge true 2 1),
  .nonneg (.edge true 3 0),
  .nonneg (.edge true 3 1),
  .nonneg (.edge true 5 0),
  .nonneg (.edge true 6 0),
  .nonneg (.edge true 6 1),
  .nonneg (.edge true 6 2),
  .nonneg (.edge true 7 1),
  .nonneg (.edge true 7 2),
  .nonneg (.edge true 7 3),
  .nonneg (.edge true 8 0),
  .nonneg (.edge true 9 0),
  .nonneg (.edge true 11 0),
  .nonneg (.edge true 11 2),
  .nonneg (.edge true 12 0),
  .nonneg (.edge true 13 0),
  .nonneg (.edge true 13 1),
  .nonneg (.edge true 14 0),
  .directionLower true,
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
  .nonneg (.mix 14 1 1),
  .nonneg (.mix 14 1 2),
  .nonneg (.mix 14 1 3),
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
  .chosenZero true 5,
  .chosenUpperMixed true 7,
  .chosenZero true 8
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

end Q9DisconnectedEightReplay03
