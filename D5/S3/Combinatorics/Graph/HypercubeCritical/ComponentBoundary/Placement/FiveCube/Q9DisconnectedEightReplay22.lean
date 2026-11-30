/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9DisconnectedEightReplay22
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact integer refutation for a disconnected eight-pure representative. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9IntegerProfileReplay
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9DisconnectedRowCatalogue

-- Generated from disconnected-exact.jsonl line 22 by generate.py.
-- Pure false masks [0, 1, 2, 4, 7, 8] and pure true masks [11, 13].
-- Row comments name the source and its explicit colour, mask and axis arguments.
-- Lean checks the annotations against the exact sparse rows and layout.

/-! Verified row and integer certificates for a transverse orbit representative. -/

set_option autoImplicit false

namespace Q9DisconnectedEightReplay22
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
  -- 4 matrix[4] lower · Q9ProfileRows.edge_sum(false, 1) [equality, right ≤ left]
  ⟨[(97, -1), (101, -1), (105, -1), (109, -1), (113, -1), (117, -1), (121, -1), (125, -1), (129, -1), (133, -1), (137, -1), (141, -1), (145, -1), (149, -1), (153, -1), (157, -1), (224, 1)], 0⟩,
  -- 5 matrix[6] upper · Q9ProfileRows.edge_sum(false, 3) [equality, left ≤ right]
  ⟨[(99, 1), (103, 1), (107, 1), (111, 1), (115, 1), (119, 1), (123, 1), (127, 1), (131, 1), (135, 1), (139, 1), (143, 1), (147, 1), (151, 1), (155, 1), (159, 1), (224, -1)], 0⟩,
  -- 6 matrix[7] upper · Q9ProfileRows.chosen_degree(false, 0) [equality, left ≤ right]
  ⟨[(0, 3), (64, -1), (96, -1), (97, -1), (98, -1), (99, -1)], 0⟩,
  -- 7 matrix[8] lower · Q9ProfileRows.opposite_degree(false, 0) [equality, right ≤ left]
  ⟨[(32, -3), (64, 1), (100, 1), (105, 1), (114, 1), (131, 1)], 0⟩,
  -- 8 matrix[25] upper · Q9ProfileRows.chosen_degree(false, 1) [equality, left ≤ right]
  ⟨[(1, 3), (65, -1), (100, -1), (101, -1), (102, -1), (103, -1)], 0⟩,
  -- 9 matrix[26] lower · Q9ProfileRows.opposite_degree(false, 1) [equality, right ≤ left]
  ⟨[(33, -3), (65, 1), (96, 1), (109, 1), (118, 1), (135, 1)], 0⟩,
  -- 10 matrix[32] upper · Q9ProfileRows.edge_target(false, 1, 1)
  ⟨[(35, -1), (101, 1)], 0⟩,
  -- 11 matrix[36] upper · Q9ProfileRows.edge_target(false, 1, 2)
  ⟨[(37, -1), (102, 1)], 0⟩,
  -- 12 matrix[43] upper · Q9ProfileRows.chosen_degree(false, 2) [equality, left ≤ right]
  ⟨[(2, 3), (66, -1), (104, -1), (105, -1), (106, -1), (107, -1)], 0⟩,
  -- 13 matrix[44] lower · Q9ProfileRows.opposite_degree(false, 2) [equality, right ≤ left]
  ⟨[(34, -3), (66, 1), (97, 1), (108, 1), (122, 1), (139, 1)], 0⟩,
  -- 14 matrix[46] upper · Q9ProfileRows.edge_target(false, 2, 0)
  ⟨[(35, -1), (104, 1)], 0⟩,
  -- 15 matrix[61] upper · Q9ProfileRows.chosen_degree(false, 3) [equality, left ≤ right]
  ⟨[(3, 3), (67, -1), (108, -1), (109, -1), (110, -1), (111, -1)], 0⟩,
  -- 16 matrix[62] lower · Q9ProfileRows.opposite_degree(false, 3) [equality, right ≤ left]
  ⟨[(35, -3), (67, 1), (101, 1), (104, 1), (126, 1), (143, 1)], 0⟩,
  -- 17 matrix[76] upper · Q9ProfileRows.edge_target(false, 3, 3)
  ⟨[(43, -1), (111, 1)], 0⟩,
  -- 18 matrix[79] upper · Q9ProfileRows.chosen_degree(false, 4) [equality, left ≤ right]
  ⟨[(4, 3), (68, -1), (112, -1), (113, -1), (114, -1), (115, -1)], 0⟩,
  -- 19 matrix[80] lower · Q9ProfileRows.opposite_degree(false, 4) [equality, right ≤ left]
  ⟨[(36, -3), (68, 1), (98, 1), (116, 1), (121, 1), (147, 1)], 0⟩,
  -- 20 matrix[82] upper · Q9ProfileRows.edge_target(false, 4, 0)
  ⟨[(37, -1), (112, 1)], 0⟩,
  -- 21 matrix[97] upper · Q9ProfileRows.chosen_degree(false, 5) [equality, left ≤ right]
  ⟨[(5, 3), (69, -1), (116, -1), (117, -1), (118, -1), (119, -1)], 0⟩,
  -- 22 matrix[98] lower · Q9ProfileRows.opposite_degree(false, 5) [equality, right ≤ left]
  ⟨[(37, -3), (69, 1), (102, 1), (112, 1), (125, 1), (151, 1)], 0⟩,
  -- 23 matrix[112] upper · Q9ProfileRows.edge_target(false, 5, 3)
  ⟨[(45, -1), (119, 1)], 0⟩,
  -- 24 matrix[115] upper · Q9ProfileRows.chosen_degree(false, 6) [equality, left ≤ right]
  ⟨[(6, 3), (70, -1), (120, -1), (121, -1), (122, -1), (123, -1)], 0⟩,
  -- 25 matrix[116] lower · Q9ProfileRows.opposite_degree(false, 6) [equality, right ≤ left]
  ⟨[(38, -3), (70, 1), (106, 1), (113, 1), (124, 1), (155, 1)], 0⟩,
  -- 26 matrix[129] upper · Q9ProfileRows.edge_source(false, 6, 3)
  ⟨[(6, -1), (123, 1)], 0⟩,
  -- 27 matrix[133] upper · Q9ProfileRows.chosen_degree(false, 7) [equality, left ≤ right]
  ⟨[(7, 3), (71, -1), (124, -1), (125, -1), (126, -1), (127, -1)], 0⟩,
  -- 28 matrix[134] lower · Q9ProfileRows.opposite_degree(false, 7) [equality, right ≤ left]
  ⟨[(39, -3), (71, 1), (110, 1), (117, 1), (120, 1), (159, 1)], 0⟩,
  -- 29 matrix[148] upper · Q9ProfileRows.edge_target(false, 7, 3)
  ⟨[(47, -1), (127, 1)], 0⟩,
  -- 30 matrix[151] lower · Q9ProfileRows.chosen_degree(false, 8) [equality, right ≤ left]
  ⟨[(8, -3), (72, 1), (128, 1), (129, 1), (130, 1), (131, 1)], 0⟩,
  -- 31 matrix[152] lower · Q9ProfileRows.opposite_degree(false, 8) [equality, right ≤ left]
  ⟨[(40, -3), (72, 1), (99, 1), (132, 1), (137, 1), (146, 1)], 0⟩,
  -- 32 matrix[152] upper · Q9ProfileRows.opposite_degree(false, 8) [equality, left ≤ right]
  ⟨[(40, 3), (72, -1), (99, -1), (132, -1), (137, -1), (146, -1)], 0⟩,
  -- 33 matrix[169] lower · Q9ProfileRows.chosen_degree(false, 9) [equality, right ≤ left]
  ⟨[(9, -3), (73, 1), (132, 1), (133, 1), (134, 1), (135, 1)], 0⟩,
  -- 34 matrix[170] upper · Q9ProfileRows.opposite_degree(false, 9) [equality, left ≤ right]
  ⟨[(41, 3), (73, -1), (103, -1), (128, -1), (141, -1), (150, -1)], 0⟩,
  -- 35 matrix[176] upper · Q9ProfileRows.edge_target(false, 9, 1)
  ⟨[(43, -1), (133, 1)], 0⟩,
  -- 36 matrix[180] upper · Q9ProfileRows.edge_target(false, 9, 2)
  ⟨[(45, -1), (134, 1)], 0⟩,
  -- 37 matrix[187] lower · Q9ProfileRows.chosen_degree(false, 10) [equality, right ≤ left]
  ⟨[(10, -3), (74, 1), (136, 1), (137, 1), (138, 1), (139, 1)], 0⟩,
  -- 38 matrix[188] upper · Q9ProfileRows.opposite_degree(false, 10) [equality, left ≤ right]
  ⟨[(42, 3), (74, -1), (107, -1), (129, -1), (140, -1), (154, -1)], 0⟩,
  -- 39 matrix[190] upper · Q9ProfileRows.edge_target(false, 10, 0)
  ⟨[(43, -1), (136, 1)], 0⟩,
  -- 40 matrix[197] upper · Q9ProfileRows.edge_source(false, 10, 2)
  ⟨[(10, -1), (138, 1)], 0⟩,
  -- 41 matrix[205] lower · Q9ProfileRows.chosen_degree(false, 11) [equality, right ≤ left]
  ⟨[(11, -3), (75, 1), (140, 1), (141, 1), (142, 1), (143, 1)], 0⟩,
  -- 42 matrix[206] upper · Q9ProfileRows.opposite_degree(false, 11) [equality, left ≤ right]
  ⟨[(43, 3), (75, -1), (111, -1), (133, -1), (136, -1), (158, -1)], 0⟩,
  -- 43 matrix[223] lower · Q9ProfileRows.chosen_degree(false, 12) [equality, right ≤ left]
  ⟨[(12, -3), (76, 1), (144, 1), (145, 1), (146, 1), (147, 1)], 0⟩,
  -- 44 matrix[224] upper · Q9ProfileRows.opposite_degree(false, 12) [equality, left ≤ right]
  ⟨[(44, 3), (76, -1), (115, -1), (130, -1), (148, -1), (153, -1)], 0⟩,
  -- 45 matrix[226] upper · Q9ProfileRows.edge_target(false, 12, 0)
  ⟨[(45, -1), (144, 1)], 0⟩,
  -- 46 matrix[229] upper · Q9ProfileRows.edge_source(false, 12, 1)
  ⟨[(12, -1), (145, 1)], 0⟩,
  -- 47 matrix[241] lower · Q9ProfileRows.chosen_degree(false, 13) [equality, right ≤ left]
  ⟨[(13, -3), (77, 1), (148, 1), (149, 1), (150, 1), (151, 1)], 0⟩,
  -- 48 matrix[242] upper · Q9ProfileRows.opposite_degree(false, 13) [equality, left ≤ right]
  ⟨[(45, 3), (77, -1), (119, -1), (134, -1), (144, -1), (157, -1)], 0⟩,
  -- 49 matrix[259] lower · Q9ProfileRows.chosen_degree(false, 14) [equality, right ≤ left]
  ⟨[(14, -3), (78, 1), (152, 1), (153, 1), (154, 1), (155, 1)], 0⟩,
  -- 50 matrix[260] upper · Q9ProfileRows.opposite_degree(false, 14) [equality, left ≤ right]
  ⟨[(46, 3), (78, -1), (123, -1), (138, -1), (145, -1), (156, -1)], 0⟩,
  -- 51 matrix[277] lower · Q9ProfileRows.chosen_degree(false, 15) [equality, right ≤ left]
  ⟨[(15, -3), (79, 1), (156, 1), (157, 1), (158, 1), (159, 1)], 0⟩,
  -- 52 matrix[278] upper · Q9ProfileRows.opposite_degree(false, 15) [equality, left ≤ right]
  ⟨[(47, 3), (79, -1), (127, -1), (142, -1), (149, -1), (152, -1)], 0⟩,
  -- 53 matrix[295] lower · Q9ProfileRows.chosen_sum(true) [equality, right ≤ left]
  ⟨[(16, -1), (17, -1), (18, -1), (19, -1), (20, -1), (21, -1), (22, -1), (23, -1), (24, -1), (25, -1), (26, -1), (27, -1), (28, -1), (29, -1), (30, -1), (31, -1), (225, 3)], 0⟩,
  -- 54 matrix[296] lower · Q9ProfileRows.opposite_sum(true) [equality, right ≤ left]
  ⟨[(48, -1), (49, -1), (50, -1), (51, -1), (52, -1), (53, -1), (54, -1), (55, -1), (56, -1), (57, -1), (58, -1), (59, -1), (60, -1), (61, -1), (62, -1), (63, -1), (225, 3)], 0⟩,
  -- 55 matrix[297] upper · Q9ProfileRows.free_sum(true) [equality, left ≤ right]
  ⟨[(80, 1), (81, 1), (82, 1), (83, 1), (84, 1), (85, 1), (86, 1), (87, 1), (88, 1), (89, 1), (90, 1), (91, 1), (92, 1), (93, 1), (94, 1), (95, 1), (225, -5)], 0⟩,
  -- 56 matrix[298] lower · Q9ProfileRows.edge_sum(true, 0) [equality, right ≤ left]
  ⟨[(160, -1), (164, -1), (168, -1), (172, -1), (176, -1), (180, -1), (184, -1), (188, -1), (192, -1), (196, -1), (200, -1), (204, -1), (208, -1), (212, -1), (216, -1), (220, -1), (225, 1)], 0⟩,
  -- 57 matrix[299] lower · Q9ProfileRows.edge_sum(true, 1) [equality, right ≤ left]
  ⟨[(161, -1), (165, -1), (169, -1), (173, -1), (177, -1), (181, -1), (185, -1), (189, -1), (193, -1), (197, -1), (201, -1), (205, -1), (209, -1), (213, -1), (217, -1), (221, -1), (225, 1)], 0⟩,
  -- 58 matrix[300] lower · Q9ProfileRows.edge_sum(true, 2) [equality, right ≤ left]
  ⟨[(162, -1), (166, -1), (170, -1), (174, -1), (178, -1), (182, -1), (186, -1), (190, -1), (194, -1), (198, -1), (202, -1), (206, -1), (210, -1), (214, -1), (218, -1), (222, -1), (225, 1)], 0⟩,
  -- 59 matrix[301] lower · Q9ProfileRows.edge_sum(true, 3) [equality, right ≤ left]
  ⟨[(163, -1), (167, -1), (171, -1), (175, -1), (179, -1), (183, -1), (187, -1), (191, -1), (195, -1), (199, -1), (203, -1), (207, -1), (211, -1), (215, -1), (219, -1), (223, -1), (225, 1)], 0⟩,
  -- 60 matrix[302] upper · Q9ProfileRows.chosen_degree(true, 0) [equality, left ≤ right]
  ⟨[(16, 3), (80, -1), (160, -1), (161, -1), (162, -1), (163, -1)], 0⟩,
  -- 61 matrix[303] lower · Q9ProfileRows.opposite_degree(true, 0) [equality, right ≤ left]
  ⟨[(48, -3), (80, 1), (164, 1), (169, 1), (178, 1), (195, 1)], 0⟩,
  -- 62 matrix[305] upper · Q9ProfileRows.edge_target(true, 0, 0)
  ⟨[(49, -1), (160, 1)], 0⟩,
  -- 63 matrix[309] upper · Q9ProfileRows.edge_target(true, 0, 1)
  ⟨[(50, -1), (161, 1)], 0⟩,
  -- 64 matrix[313] upper · Q9ProfileRows.edge_target(true, 0, 2)
  ⟨[(52, -1), (162, 1)], 0⟩,
  -- 65 matrix[316] upper · Q9ProfileRows.edge_source(true, 0, 3)
  ⟨[(16, -1), (163, 1)], 0⟩,
  -- 66 matrix[317] upper · Q9ProfileRows.edge_target(true, 0, 3)
  ⟨[(56, -1), (163, 1)], 0⟩,
  -- 67 matrix[320] lower · Q9ProfileRows.chosen_degree(true, 1) [equality, right ≤ left]
  ⟨[(17, -3), (81, 1), (164, 1), (165, 1), (166, 1), (167, 1)], 0⟩,
  -- 68 matrix[326] upper · Q9ProfileRows.edge_source(true, 1, 1)
  ⟨[(17, -1), (165, 1)], 0⟩,
  -- 69 matrix[330] upper · Q9ProfileRows.edge_source(true, 1, 2)
  ⟨[(17, -1), (166, 1)], 0⟩,
  -- 70 matrix[334] upper · Q9ProfileRows.edge_source(true, 1, 3)
  ⟨[(17, -1), (167, 1)], 0⟩,
  -- 71 matrix[338] lower · Q9ProfileRows.chosen_degree(true, 2) [equality, right ≤ left]
  ⟨[(18, -3), (82, 1), (168, 1), (169, 1), (170, 1), (171, 1)], 0⟩,
  -- 72 matrix[340] upper · Q9ProfileRows.edge_source(true, 2, 0)
  ⟨[(18, -1), (168, 1)], 0⟩,
  -- 73 matrix[348] upper · Q9ProfileRows.edge_source(true, 2, 2)
  ⟨[(18, -1), (170, 1)], 0⟩,
  -- 74 matrix[352] upper · Q9ProfileRows.edge_source(true, 2, 3)
  ⟨[(18, -1), (171, 1)], 0⟩,
  -- 75 matrix[356] lower · Q9ProfileRows.chosen_degree(true, 3) [equality, right ≤ left]
  ⟨[(19, -3), (83, 1), (172, 1), (173, 1), (174, 1), (175, 1)], 0⟩,
  -- 76 matrix[357] upper · Q9ProfileRows.opposite_degree(true, 3) [equality, left ≤ right]
  ⟨[(51, 3), (83, -1), (165, -1), (168, -1), (190, -1), (207, -1)], 0⟩,
  -- 77 matrix[374] lower · Q9ProfileRows.chosen_degree(true, 4) [equality, right ≤ left]
  ⟨[(20, -3), (84, 1), (176, 1), (177, 1), (178, 1), (179, 1)], 0⟩,
  -- 78 matrix[376] upper · Q9ProfileRows.edge_source(true, 4, 0)
  ⟨[(20, -1), (176, 1)], 0⟩,
  -- 79 matrix[380] upper · Q9ProfileRows.edge_source(true, 4, 1)
  ⟨[(20, -1), (177, 1)], 0⟩,
  -- 80 matrix[388] upper · Q9ProfileRows.edge_source(true, 4, 3)
  ⟨[(20, -1), (179, 1)], 0⟩,
  -- 81 matrix[392] lower · Q9ProfileRows.chosen_degree(true, 5) [equality, right ≤ left]
  ⟨[(21, -3), (85, 1), (180, 1), (181, 1), (182, 1), (183, 1)], 0⟩,
  -- 82 matrix[393] upper · Q9ProfileRows.opposite_degree(true, 5) [equality, left ≤ right]
  ⟨[(53, 3), (85, -1), (166, -1), (176, -1), (189, -1), (215, -1)], 0⟩,
  -- 83 matrix[410] lower · Q9ProfileRows.chosen_degree(true, 6) [equality, right ≤ left]
  ⟨[(22, -3), (86, 1), (184, 1), (185, 1), (186, 1), (187, 1)], 0⟩,
  -- 84 matrix[410] upper · Q9ProfileRows.chosen_degree(true, 6) [equality, left ≤ right]
  ⟨[(22, 3), (86, -1), (184, -1), (185, -1), (186, -1), (187, -1)], 0⟩,
  -- 85 matrix[411] lower · Q9ProfileRows.opposite_degree(true, 6) [equality, right ≤ left]
  ⟨[(54, -3), (86, 1), (170, 1), (177, 1), (188, 1), (219, 1)], 0⟩,
  -- 86 matrix[411] upper · Q9ProfileRows.opposite_degree(true, 6) [equality, left ≤ right]
  ⟨[(54, 3), (86, -1), (170, -1), (177, -1), (188, -1), (219, -1)], 0⟩,
  -- 87 matrix[413] upper · Q9ProfileRows.edge_target(true, 6, 0)
  ⟨[(55, -1), (184, 1)], 0⟩,
  -- 88 matrix[417] upper · Q9ProfileRows.edge_target(true, 6, 1)
  ⟨[(52, -1), (185, 1)], 0⟩,
  -- 89 matrix[421] upper · Q9ProfileRows.edge_target(true, 6, 2)
  ⟨[(50, -1), (186, 1)], 0⟩,
  -- 90 matrix[424] upper · Q9ProfileRows.edge_source(true, 6, 3)
  ⟨[(22, -1), (187, 1)], 0⟩,
  -- 91 matrix[428] lower · Q9ProfileRows.chosen_degree(true, 7) [equality, right ≤ left]
  ⟨[(23, -3), (87, 1), (188, 1), (189, 1), (190, 1), (191, 1)], 0⟩,
  -- 92 matrix[429] upper · Q9ProfileRows.opposite_degree(true, 7) [equality, left ≤ right]
  ⟨[(55, 3), (87, -1), (174, -1), (181, -1), (184, -1), (223, -1)], 0⟩,
  -- 93 matrix[430] upper · Q9ProfileRows.edge_source(true, 7, 0)
  ⟨[(23, -1), (188, 1)], 0⟩,
  -- 94 matrix[434] upper · Q9ProfileRows.edge_source(true, 7, 1)
  ⟨[(23, -1), (189, 1)], 0⟩,
  -- 95 matrix[438] upper · Q9ProfileRows.edge_source(true, 7, 2)
  ⟨[(23, -1), (190, 1)], 0⟩,
  -- 96 matrix[442] upper · Q9ProfileRows.edge_source(true, 7, 3)
  ⟨[(23, -1), (191, 1)], 0⟩,
  -- 97 matrix[446] lower · Q9ProfileRows.chosen_degree(true, 8) [equality, right ≤ left]
  ⟨[(24, -3), (88, 1), (192, 1), (193, 1), (194, 1), (195, 1)], 0⟩,
  -- 98 matrix[446] upper · Q9ProfileRows.chosen_degree(true, 8) [equality, left ≤ right]
  ⟨[(24, 3), (88, -1), (192, -1), (193, -1), (194, -1), (195, -1)], 0⟩,
  -- 99 matrix[447] lower · Q9ProfileRows.opposite_degree(true, 8) [equality, right ≤ left]
  ⟨[(56, -3), (88, 1), (163, 1), (196, 1), (201, 1), (210, 1)], 0⟩,
  -- 100 matrix[448] upper · Q9ProfileRows.edge_source(true, 8, 0)
  ⟨[(24, -1), (192, 1)], 0⟩,
  -- 101 matrix[452] upper · Q9ProfileRows.edge_source(true, 8, 1)
  ⟨[(24, -1), (193, 1)], 0⟩,
  -- 102 matrix[456] upper · Q9ProfileRows.edge_source(true, 8, 2)
  ⟨[(24, -1), (194, 1)], 0⟩,
  -- 103 matrix[461] upper · Q9ProfileRows.edge_target(true, 8, 3)
  ⟨[(48, -1), (195, 1)], 0⟩,
  -- 104 matrix[464] upper · Q9ProfileRows.chosen_degree(true, 9) [equality, left ≤ right]
  ⟨[(25, 3), (89, -1), (196, -1), (197, -1), (198, -1), (199, -1)], 0⟩,
  -- 105 matrix[465] lower · Q9ProfileRows.opposite_degree(true, 9) [equality, right ≤ left]
  ⟨[(57, -3), (89, 1), (167, 1), (192, 1), (205, 1), (214, 1)], 0⟩,
  -- 106 matrix[465] upper · Q9ProfileRows.opposite_degree(true, 9) [equality, left ≤ right]
  ⟨[(57, 3), (89, -1), (167, -1), (192, -1), (205, -1), (214, -1)], 0⟩,
  -- 107 matrix[467] upper · Q9ProfileRows.edge_target(true, 9, 0)
  ⟨[(56, -1), (196, 1)], 0⟩,
  -- 108 matrix[479] upper · Q9ProfileRows.edge_target(true, 9, 3)
  ⟨[(49, -1), (199, 1)], 0⟩,
  -- 109 matrix[482] upper · Q9ProfileRows.chosen_degree(true, 10) [equality, left ≤ right]
  ⟨[(26, 3), (90, -1), (200, -1), (201, -1), (202, -1), (203, -1)], 0⟩,
  -- 110 matrix[483] lower · Q9ProfileRows.opposite_degree(true, 10) [equality, right ≤ left]
  ⟨[(58, -3), (90, 1), (171, 1), (193, 1), (204, 1), (218, 1)], 0⟩,
  -- 111 matrix[483] upper · Q9ProfileRows.opposite_degree(true, 10) [equality, left ≤ right]
  ⟨[(58, 3), (90, -1), (171, -1), (193, -1), (204, -1), (218, -1)], 0⟩,
  -- 112 matrix[484] upper · Q9ProfileRows.edge_source(true, 10, 0)
  ⟨[(26, -1), (200, 1)], 0⟩,
  -- 113 matrix[489] upper · Q9ProfileRows.edge_target(true, 10, 1)
  ⟨[(56, -1), (201, 1)], 0⟩,
  -- 114 matrix[492] upper · Q9ProfileRows.edge_source(true, 10, 2)
  ⟨[(26, -1), (202, 1)], 0⟩,
  -- 115 matrix[493] upper · Q9ProfileRows.edge_target(true, 10, 2)
  ⟨[(62, -1), (202, 1)], 0⟩,
  -- 116 matrix[497] upper · Q9ProfileRows.edge_target(true, 10, 3)
  ⟨[(50, -1), (203, 1)], 0⟩,
  -- 117 matrix[500] upper · Q9ProfileRows.chosen_degree(true, 11) [equality, left ≤ right]
  ⟨[(27, 3), (91, -1), (204, -1), (205, -1), (206, -1), (207, -1)], 0⟩,
  -- 118 matrix[501] lower · Q9ProfileRows.opposite_degree(true, 11) [equality, right ≤ left]
  ⟨[(59, -3), (91, 1), (175, 1), (197, 1), (200, 1), (222, 1)], 0⟩,
  -- 119 matrix[503] upper · Q9ProfileRows.edge_target(true, 11, 0)
  ⟨[(58, -1), (204, 1)], 0⟩,
  -- 120 matrix[507] upper · Q9ProfileRows.edge_target(true, 11, 1)
  ⟨[(57, -1), (205, 1)], 0⟩,
  -- 121 matrix[511] upper · Q9ProfileRows.edge_target(true, 11, 2)
  ⟨[(63, -1), (206, 1)], 0⟩,
  -- 122 matrix[515] upper · Q9ProfileRows.edge_target(true, 11, 3)
  ⟨[(51, -1), (207, 1)], 0⟩,
  -- 123 matrix[518] upper · Q9ProfileRows.chosen_degree(true, 12) [equality, left ≤ right]
  ⟨[(28, 3), (92, -1), (208, -1), (209, -1), (210, -1), (211, -1)], 0⟩,
  -- 124 matrix[519] lower · Q9ProfileRows.opposite_degree(true, 12) [equality, right ≤ left]
  ⟨[(60, -3), (92, 1), (179, 1), (194, 1), (212, 1), (217, 1)], 0⟩,
  -- 125 matrix[519] upper · Q9ProfileRows.opposite_degree(true, 12) [equality, left ≤ right]
  ⟨[(60, 3), (92, -1), (179, -1), (194, -1), (212, -1), (217, -1)], 0⟩,
  -- 126 matrix[520] upper · Q9ProfileRows.edge_source(true, 12, 0)
  ⟨[(28, -1), (208, 1)], 0⟩,
  -- 127 matrix[524] upper · Q9ProfileRows.edge_source(true, 12, 1)
  ⟨[(28, -1), (209, 1)], 0⟩,
  -- 128 matrix[529] upper · Q9ProfileRows.edge_target(true, 12, 2)
  ⟨[(56, -1), (210, 1)], 0⟩,
  -- 129 matrix[533] upper · Q9ProfileRows.edge_target(true, 12, 3)
  ⟨[(52, -1), (211, 1)], 0⟩,
  -- 130 matrix[536] upper · Q9ProfileRows.chosen_degree(true, 13) [equality, left ≤ right]
  ⟨[(29, 3), (93, -1), (212, -1), (213, -1), (214, -1), (215, -1)], 0⟩,
  -- 131 matrix[537] lower · Q9ProfileRows.opposite_degree(true, 13) [equality, right ≤ left]
  ⟨[(61, -3), (93, 1), (183, 1), (198, 1), (208, 1), (221, 1)], 0⟩,
  -- 132 matrix[539] upper · Q9ProfileRows.edge_target(true, 13, 0)
  ⟨[(60, -1), (212, 1)], 0⟩,
  -- 133 matrix[543] upper · Q9ProfileRows.edge_target(true, 13, 1)
  ⟨[(63, -1), (213, 1)], 0⟩,
  -- 134 matrix[547] upper · Q9ProfileRows.edge_target(true, 13, 2)
  ⟨[(57, -1), (214, 1)], 0⟩,
  -- 135 matrix[551] upper · Q9ProfileRows.edge_target(true, 13, 3)
  ⟨[(53, -1), (215, 1)], 0⟩,
  -- 136 matrix[554] lower · Q9ProfileRows.chosen_degree(true, 14) [equality, right ≤ left]
  ⟨[(30, -3), (94, 1), (216, 1), (217, 1), (218, 1), (219, 1)], 0⟩,
  -- 137 matrix[555] lower · Q9ProfileRows.opposite_degree(true, 14) [equality, right ≤ left]
  ⟨[(62, -3), (94, 1), (187, 1), (202, 1), (209, 1), (220, 1)], 0⟩,
  -- 138 matrix[555] upper · Q9ProfileRows.opposite_degree(true, 14) [equality, left ≤ right]
  ⟨[(62, 3), (94, -1), (187, -1), (202, -1), (209, -1), (220, -1)], 0⟩,
  -- 139 matrix[556] upper · Q9ProfileRows.edge_source(true, 14, 0)
  ⟨[(30, -1), (216, 1)], 0⟩,
  -- 140 matrix[565] upper · Q9ProfileRows.edge_target(true, 14, 2)
  ⟨[(58, -1), (218, 1)], 0⟩,
  -- 141 matrix[568] upper · Q9ProfileRows.edge_source(true, 14, 3)
  ⟨[(30, -1), (219, 1)], 0⟩,
  -- 142 matrix[569] upper · Q9ProfileRows.edge_target(true, 14, 3)
  ⟨[(54, -1), (219, 1)], 0⟩,
  -- 143 matrix[572] upper · Q9ProfileRows.chosen_degree(true, 15) [equality, left ≤ right]
  ⟨[(31, 3), (95, -1), (220, -1), (221, -1), (222, -1), (223, -1)], 0⟩,
  -- 144 matrix[573] lower · Q9ProfileRows.opposite_degree(true, 15) [equality, right ≤ left]
  ⟨[(63, -3), (95, 1), (191, 1), (206, 1), (213, 1), (216, 1)], 0⟩,
  -- 145 matrix[573] upper · Q9ProfileRows.opposite_degree(true, 15) [equality, left ≤ right]
  ⟨[(63, 3), (95, -1), (191, -1), (206, -1), (213, -1), (216, -1)], 0⟩,
  -- 146 matrix[574] upper · Q9ProfileRows.edge_source(true, 15, 0)
  ⟨[(31, -1), (220, 1)], 0⟩,
  -- 147 matrix[575] upper · Q9ProfileRows.edge_target(true, 15, 0)
  ⟨[(62, -1), (220, 1)], 0⟩,
  -- 148 matrix[578] upper · Q9ProfileRows.edge_source(true, 15, 1)
  ⟨[(31, -1), (221, 1)], 0⟩,
  -- 149 matrix[587] upper · Q9ProfileRows.edge_target(true, 15, 3)
  ⟨[(55, -1), (223, 1)], 0⟩,
  -- 150 matrix[590] lower · Q9ProfileRows.direction_sum() [equality, right ≤ left]
  ⟨[(224, -1), (225, -1)], -43⟩,
  -- 151 matrix[591] upper · Q9ProfileRows.total_cap(0)
  ⟨[(0, 1), (16, 1), (32, 1), (48, 1)], 17⟩,
  -- 152 matrix[592] upper · Q9ProfileRows.interior_joint_cap(false, 0)
  ⟨[(0, 2), (16, 2), (32, 1), (48, 1)], 30⟩,
  -- 153 matrix[593] upper · Q9ProfileRows.total_cap(1)
  ⟨[(1, 1), (17, 1), (33, 1), (49, 1)], 17⟩,
  -- 154 matrix[596] upper · Q9ProfileRows.total_cap(2)
  ⟨[(2, 1), (18, 1), (34, 1), (50, 1)], 17⟩,
  -- 155 matrix[600] upper · Q9ProfileRows.mixed_one_hot(3) [equality, left ≤ right]
  ⟨[(226, 1), (227, 1), (228, 1), (229, 1), (230, 1), (231, 1), (232, 1), (233, 1), (234, 1), (235, 1)], 1⟩,
  -- 156 matrix[601] upper · Q9ProfileRows.mixed_chosen(false, 3) [equality, left ≤ right]
  ⟨[(3, 1), (226, -1), (227, -1), (228, -1), (229, -1), (230, -1), (231, -2), (232, -2), (233, -3), (234, -4), (235, -5)], 0⟩,
  -- 157 matrix[602] upper · Q9ProfileRows.mixed_chosen(true, 3) [equality, left ≤ right]
  ⟨[(19, 1), (226, -1), (227, -2), (228, -3), (229, -4), (230, -5), (231, -1), (232, -2), (233, -1), (234, -1), (235, -1)], 0⟩,
  -- 158 matrix[603] upper · Q9ProfileRows.mixed_opposite_cap(3)
  ⟨[(35, 1), (51, 1), (226, -15), (227, -14), (228, -13), (229, -11), (230, -9), (231, -14), (232, -13), (233, -13), (234, -11), (235, -9)], 0⟩,
  -- 159 matrix[604] upper · Q9ProfileRows.total_cap(4)
  ⟨[(4, 1), (20, 1), (36, 1), (52, 1)], 17⟩,
  -- 160 matrix[605] upper · Q9ProfileRows.exposed_joint_cap(false, 4)
  ⟨[(4, 2), (20, 2), (36, 1), (52, 1)], 29⟩,
  -- 161 matrix[608] upper · Q9ProfileRows.mixed_one_hot(5) [equality, left ≤ right]
  ⟨[(236, 1), (237, 1), (238, 1), (239, 1), (240, 1), (241, 1), (242, 1), (243, 1), (244, 1), (245, 1)], 1⟩,
  -- 162 matrix[609] upper · Q9ProfileRows.mixed_chosen(false, 5) [equality, left ≤ right]
  ⟨[(5, 1), (236, -1), (237, -1), (238, -1), (239, -1), (240, -1), (241, -2), (242, -2), (243, -3), (244, -4), (245, -5)], 0⟩,
  -- 163 matrix[610] upper · Q9ProfileRows.mixed_chosen(true, 5) [equality, left ≤ right]
  ⟨[(21, 1), (236, -1), (237, -2), (238, -3), (239, -4), (240, -5), (241, -1), (242, -2), (243, -1), (244, -1), (245, -1)], 0⟩,
  -- 164 matrix[613] upper · Q9ProfileRows.mixed_one_hot(6) [equality, left ≤ right]
  ⟨[(246, 1), (247, 1), (248, 1), (249, 1), (250, 1), (251, 1), (252, 1), (253, 1), (254, 1), (255, 1)], 1⟩,
  -- 165 matrix[614] upper · Q9ProfileRows.mixed_chosen(false, 6) [equality, left ≤ right]
  ⟨[(6, 1), (246, -1), (247, -1), (248, -1), (249, -1), (250, -1), (251, -2), (252, -2), (253, -3), (254, -4), (255, -5)], 0⟩,
  -- 166 matrix[615] upper · Q9ProfileRows.mixed_chosen(true, 6) [equality, left ≤ right]
  ⟨[(22, 1), (246, -1), (247, -2), (248, -3), (249, -4), (250, -5), (251, -1), (252, -2), (253, -1), (254, -1), (255, -1)], 0⟩,
  -- 167 matrix[616] upper · Q9ProfileRows.mixed_opposite_cap(6)
  ⟨[(38, 1), (54, 1), (246, -15), (247, -14), (248, -13), (249, -11), (250, -9), (251, -14), (252, -13), (253, -13), (254, -11), (255, -9)], 0⟩,
  -- 168 matrix[617] upper · Q9ProfileRows.total_cap(7)
  ⟨[(7, 1), (23, 1), (39, 1), (55, 1)], 17⟩,
  -- 169 matrix[620] upper · Q9ProfileRows.total_cap(8)
  ⟨[(8, 1), (24, 1), (40, 1), (56, 1)], 17⟩,
  -- 170 matrix[624] upper · Q9ProfileRows.mixed_one_hot(9) [equality, left ≤ right]
  ⟨[(256, 1), (257, 1), (258, 1), (259, 1), (260, 1), (261, 1), (262, 1), (263, 1), (264, 1), (265, 1)], 1⟩,
  -- 171 matrix[625] upper · Q9ProfileRows.mixed_chosen(false, 9) [equality, left ≤ right]
  ⟨[(9, 1), (256, -1), (257, -1), (258, -1), (259, -1), (260, -1), (261, -2), (262, -2), (263, -3), (264, -4), (265, -5)], 0⟩,
  -- 172 matrix[626] upper · Q9ProfileRows.mixed_chosen(true, 9) [equality, left ≤ right]
  ⟨[(25, 1), (256, -1), (257, -2), (258, -3), (259, -4), (260, -5), (261, -1), (262, -2), (263, -1), (264, -1), (265, -1)], 0⟩,
  -- 173 matrix[627] upper · Q9ProfileRows.mixed_opposite_cap(9)
  ⟨[(41, 1), (57, 1), (256, -15), (257, -14), (258, -13), (259, -11), (260, -9), (261, -14), (262, -13), (263, -13), (264, -11), (265, -9)], 0⟩,
  -- 174 matrix[629] upper · Q9ProfileRows.mixed_one_hot(10) [equality, left ≤ right]
  ⟨[(266, 1), (267, 1), (268, 1), (269, 1), (270, 1), (271, 1), (272, 1), (273, 1), (274, 1), (275, 1)], 1⟩,
  -- 175 matrix[630] upper · Q9ProfileRows.mixed_chosen(false, 10) [equality, left ≤ right]
  ⟨[(10, 1), (266, -1), (267, -1), (268, -1), (269, -1), (270, -1), (271, -2), (272, -2), (273, -3), (274, -4), (275, -5)], 0⟩,
  -- 176 matrix[631] upper · Q9ProfileRows.mixed_chosen(true, 10) [equality, left ≤ right]
  ⟨[(26, 1), (266, -1), (267, -2), (268, -3), (269, -4), (270, -5), (271, -1), (272, -2), (273, -1), (274, -1), (275, -1)], 0⟩,
  -- 177 matrix[632] upper · Q9ProfileRows.mixed_opposite_cap(10)
  ⟨[(42, 1), (58, 1), (266, -15), (267, -14), (268, -13), (269, -11), (270, -9), (271, -14), (272, -13), (273, -13), (274, -11), (275, -9)], 0⟩,
  -- 178 matrix[633] upper · Q9ProfileRows.total_cap(11)
  ⟨[(11, 1), (27, 1), (43, 1), (59, 1)], 17⟩,
  -- 179 matrix[637] upper · Q9ProfileRows.mixed_one_hot(12) [equality, left ≤ right]
  ⟨[(276, 1), (277, 1), (278, 1), (279, 1), (280, 1), (281, 1), (282, 1), (283, 1), (284, 1), (285, 1)], 1⟩,
  -- 180 matrix[638] upper · Q9ProfileRows.mixed_chosen(false, 12) [equality, left ≤ right]
  ⟨[(12, 1), (276, -1), (277, -1), (278, -1), (279, -1), (280, -1), (281, -2), (282, -2), (283, -3), (284, -4), (285, -5)], 0⟩,
  -- 181 matrix[639] upper · Q9ProfileRows.mixed_chosen(true, 12) [equality, left ≤ right]
  ⟨[(28, 1), (276, -1), (277, -2), (278, -3), (279, -4), (280, -5), (281, -1), (282, -2), (283, -1), (284, -1), (285, -1)], 0⟩,
  -- 182 matrix[640] upper · Q9ProfileRows.mixed_opposite_cap(12)
  ⟨[(44, 1), (60, 1), (276, -15), (277, -14), (278, -13), (279, -11), (280, -9), (281, -14), (282, -13), (283, -13), (284, -11), (285, -9)], 0⟩,
  -- 183 matrix[641] upper · Q9ProfileRows.total_cap(13)
  ⟨[(13, 1), (29, 1), (45, 1), (61, 1)], 17⟩,
  -- 184 matrix[645] upper · Q9ProfileRows.mixed_one_hot(14) [equality, left ≤ right]
  ⟨[(286, 1), (287, 1), (288, 1), (289, 1), (290, 1), (291, 1), (292, 1), (293, 1), (294, 1), (295, 1)], 1⟩,
  -- 185 matrix[646] upper · Q9ProfileRows.mixed_chosen(false, 14) [equality, left ≤ right]
  ⟨[(14, 1), (286, -1), (287, -1), (288, -1), (289, -1), (290, -1), (291, -2), (292, -2), (293, -3), (294, -4), (295, -5)], 0⟩,
  -- 186 matrix[647] upper · Q9ProfileRows.mixed_chosen(true, 14) [equality, left ≤ right]
  ⟨[(30, 1), (286, -1), (287, -2), (288, -3), (289, -4), (290, -5), (291, -1), (292, -2), (293, -1), (294, -1), (295, -1)], 0⟩,
  -- 187 matrix[648] upper · Q9ProfileRows.mixed_opposite_cap(14)
  ⟨[(46, 1), (62, 1), (286, -15), (287, -14), (288, -13), (289, -11), (290, -9), (291, -14), (292, -13), (293, -13), (294, -11), (295, -9)], 0⟩,
  -- 188 matrix[650] upper · Q9ProfileRows.mixed_one_hot(15) [equality, left ≤ right]
  ⟨[(296, 1), (297, 1), (298, 1), (299, 1), (300, 1), (301, 1), (302, 1), (303, 1), (304, 1), (305, 1)], 1⟩,
  -- 189 matrix[651] upper · Q9ProfileRows.mixed_chosen(false, 15) [equality, left ≤ right]
  ⟨[(15, 1), (296, -1), (297, -1), (298, -1), (299, -1), (300, -1), (301, -2), (302, -2), (303, -3), (304, -4), (305, -5)], 0⟩,
  -- 190 matrix[652] upper · Q9ProfileRows.mixed_chosen(true, 15) [equality, left ≤ right]
  ⟨[(31, 1), (296, -1), (297, -2), (298, -3), (299, -4), (300, -5), (301, -1), (302, -2), (303, -1), (304, -1), (305, -1)], 0⟩,
  -- 191 matrix[653] upper · Q9ProfileRows.mixed_opposite_cap(15)
  ⟨[(47, 1), (63, 1), (296, -15), (297, -14), (298, -13), (299, -11), (300, -9), (301, -14), (302, -13), (303, -13), (304, -11), (305, -9)], 0⟩,
  -- 192 matrix[655] upper · Q9ProfileRows.exposure_link(false, 1, 1)
  ⟨[(230, 1), (306, -1)], 0⟩,
  -- 193 matrix[657] upper · Q9ProfileRows.exposure_cap(false, 1)
  ⟨[(1, 1), (306, 6)], 14⟩,
  -- 194 matrix[659] upper · Q9ProfileRows.exposure_link(false, 2, 0)
  ⟨[(230, 1), (307, -1)], 0⟩,
  -- 195 matrix[661] upper · Q9ProfileRows.exposure_cap(false, 2)
  ⟨[(2, 1), (307, 6)], 14⟩,
  -- 196 matrix[663] upper · Q9ProfileRows.exposure_link(false, 4, 0)
  ⟨[(240, 1), (308, -1)], 0⟩,
  -- 197 matrix[665] upper · Q9ProfileRows.exposure_cap(false, 4)
  ⟨[(4, 1), (308, 6)], 14⟩,
  -- 198 matrix[666] upper · Q9ProfileRows.exposure_link(false, 7, 2)
  ⟨[(230, 1), (309, -1)], 0⟩,
  -- 199 matrix[670] upper · Q9ProfileRows.exposure_cap(false, 7)
  ⟨[(7, 1), (309, 6)], 14⟩,
  -- 200 matrix[675] upper · Q9ProfileRows.exposure_link(true, 11, 1)
  ⟨[(265, 1), (311, -1)], 0⟩,
  -- 201 matrix[676] upper · Q9ProfileRows.exposure_link(true, 11, 0)
  ⟨[(275, 1), (311, -1)], 0⟩,
  -- 202 matrix[677] upper · Q9ProfileRows.exposure_link(true, 11, 3)
  ⟨[(235, 1), (311, -1)], 0⟩,
  -- 203 matrix[678] upper · Q9ProfileRows.exposure_link(true, 11, 2)
  ⟨[(305, 1), (311, -1)], 0⟩,
  -- 204 matrix[679] upper · Q9ProfileRows.exposure_cap(true, 11)
  ⟨[(27, 1), (311, 6)], 14⟩,
  -- 205 matrix[682] upper · Q9ProfileRows.exposure_link(true, 13, 3)
  ⟨[(245, 1), (312, -1)], 0⟩,
  -- 206 matrix[684] upper · Q9ProfileRows.exposure_cap(true, 13)
  ⟨[(29, 1), (312, 6)], 14⟩,
  -- 207 matrix[705] upper · Q9ProfileRows.midpoint_caps.2(2, 11, 10, 3, 0)
  ⟨[(2, 2), (10, 2), (11, 2), (18, 2), (26, 2), (27, 2), (34, 1), (42, 1), (43, 1), (50, 1), (58, 1), (59, 1)], 76⟩,
  -- 208 matrix[707] upper · Q9ProfileRows.midpoint_caps.2(4, 13, 12, 3, 0)
  ⟨[(4, 2), (12, 2), (13, 2), (20, 2), (28, 2), (29, 2), (36, 1), (44, 1), (45, 1), (52, 1), (60, 1), (61, 1)], 76⟩,
  -- 209 matrix[708] upper · Q9ProfileRows.midpoint_caps.2(4, 13, 5, 0, 3)
  ⟨[(4, 2), (5, 2), (13, 2), (20, 2), (21, 2), (29, 2), (36, 1), (37, 1), (45, 1), (52, 1), (53, 1), (61, 1)], 76⟩,
  -- 210 matrix[710] upper · Q9ProfileRows.midpoint_caps.2(7, 11, 15, 3, 2)
  ⟨[(7, 2), (11, 2), (15, 2), (23, 2), (27, 2), (31, 2), (39, 1), (43, 1), (47, 1), (55, 1), (59, 1), (63, 1)], 76⟩,
  -- 211 matrix[713] upper · Q9ProfileRows.midpoint_caps.2(8, 11, 9, 0, 1)
  ⟨[(8, 2), (9, 2), (11, 2), (24, 2), (25, 2), (27, 2), (40, 1), (41, 1), (43, 1), (56, 1), (57, 1), (59, 1)], 76⟩,
  -- 212 matrix[714] upper · Q9ProfileRows.midpoint_caps.2(8, 11, 10, 1, 0)
  ⟨[(8, 2), (10, 2), (11, 2), (24, 2), (26, 2), (27, 2), (40, 1), (42, 1), (43, 1), (56, 1), (58, 1), (59, 1)], 76⟩,
  -- 213 matrix[715] upper · Q9ProfileRows.midpoint_caps.2(8, 13, 9, 0, 2)
  ⟨[(8, 2), (9, 2), (13, 2), (24, 2), (25, 2), (29, 2), (40, 1), (41, 1), (45, 1), (56, 1), (57, 1), (61, 1)], 76⟩,
  -- 214 matrix[729] upper · Q9ProfileRows.edge_overlap(false, 1, 0)
  ⟨[(1, 1), (32, 1), (100, -1)], 16⟩,
  -- 215 matrix[744] upper · Q9ProfileRows.edge_overlap(false, 2, 1)
  ⟨[(2, 1), (32, 1), (105, -1)], 16⟩,
  -- 216 matrix[771] upper · Q9ProfileRows.edge_overlap(false, 4, 2)
  ⟨[(4, 1), (32, 1), (114, -1)], 16⟩,
  -- 217 matrix[801] upper · Q9ProfileRows.edge_overlap(false, 7, 0)
  ⟨[(7, 1), (38, 1), (124, -1)], 16⟩,
  -- 218 matrix[804] upper · Q9ProfileRows.edge_overlap(false, 7, 1)
  ⟨[(7, 1), (37, 1), (125, -1)], 16⟩,
  -- 219 matrix[822] upper · Q9ProfileRows.edge_overlap(false, 8, 3)
  ⟨[(8, 1), (32, 1), (131, -1)], 16⟩,
  -- 220 matrix[909] upper · Q9ProfileRows.mixed_free_selector(false, 3)
  ⟨[(3, -3), (67, 1), (235, 3)], 0⟩,
  -- 221 matrix[912] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 3)
  ⟨[(35, 2), (67, -1), (235, 32)], 32⟩,
  -- 222 matrix[913] upper · Q9ProfileRows.mixed_free_selector(false, 5)
  ⟨[(5, -3), (69, 1), (245, 3)], 0⟩,
  -- 223 matrix[916] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 5)
  ⟨[(37, 2), (69, -1), (245, 32)], 32⟩,
  -- 224 matrix[928] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 10)
  ⟨[(42, 2), (74, -1), (275, 32)], 32⟩,
  -- 225 matrix[932] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 12)
  ⟨[(44, 2), (76, -1), (285, 32)], 32⟩,
  -- 226 matrix[933] upper · Q9ProfileRows.mixed_free_selector(false, 14)
  ⟨[(14, -3), (78, 1), (295, 3)], 0⟩,
  -- 227 matrix[937] upper · Q9ProfileRows.mixed_free_selector(false, 15)
  ⟨[(15, -3), (79, 1), (305, 3)], 0⟩,
  -- 228 matrix[938] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 15)
  ⟨[(63, 1), (296, -9), (297, -9), (298, -9), (299, -9), (300, -9), (301, -8), (302, -8), (303, -7), (304, -3), (305, -3)], 0⟩,
  -- 229 matrix[948] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.1(false, 7, 0)
  ⟨[(7, 5), (71, 1)], 74⟩,
  -- 230 matrix[1086] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 11, 0)
  ⟨[(27, 1), (42, 1)], 16⟩,
  -- 231 matrix[1089] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 11, 1)
  ⟨[(27, 1), (41, 1)], 16⟩,
  -- 232 matrix[1092] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 11, 2)
  ⟨[(27, 1), (47, 1)], 16⟩,
  -- 233 matrix[1095] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 11, 3)
  ⟨[(27, 1), (35, 1)], 16⟩,
  -- 234 matrix[1110] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 13, 0)
  ⟨[(29, 1), (44, 1)], 16⟩,
  -- 235 matrix[1116] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 13, 2)
  ⟨[(29, 1), (41, 1)], 16⟩,
  -- 236 matrix[1119] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 13, 3)
  ⟨[(29, 1), (37, 1)], 16⟩,
  -- 237 matrix[1144] upper · Q9ProfileRows.mixed_free_selector(true, 3)
  ⟨[(19, -3), (83, 1), (230, 3)], 0⟩,
  -- 238 matrix[1145] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 3)
  ⟨[(35, 1), (226, -9), (227, -8), (228, -7), (229, -3), (230, -3), (231, -9), (232, -8), (233, -9), (234, -9), (235, -9)], 0⟩,
  -- 239 matrix[1148] upper · Q9ProfileRows.mixed_free_selector(true, 5)
  ⟨[(21, -3), (85, 1), (240, 3)], 0⟩,
  -- 240 matrix[1149] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 5)
  ⟨[(37, 1), (236, -9), (237, -8), (238, -7), (239, -3), (240, -3), (241, -9), (242, -8), (243, -9), (244, -9), (245, -9)], 0⟩,
  -- 241 matrix[1153] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 6)
  ⟨[(38, 1), (246, -9), (247, -8), (248, -7), (249, -3), (250, -3), (251, -9), (252, -8), (253, -9), (254, -9), (255, -9)], 0⟩,
  -- 242 matrix[1165] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 12)
  ⟨[(44, 1), (276, -9), (277, -8), (278, -7), (279, -3), (280, -3), (281, -9), (282, -8), (283, -9), (284, -9), (285, -9)], 0⟩,
  -- 243 matrix[1169] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 14)
  ⟨[(46, 1), (286, -9), (287, -8), (288, -7), (289, -3), (290, -3), (291, -9), (292, -8), (293, -9), (294, -9), (295, -9)], 0⟩,
  -- 244 root lower column 3 · Q9ProfileRows.chosen_lower_mixed for .chosen false 3
  ⟨[(3, -1)], -1⟩,
  -- 245 root lower column 22 · Q9ProfileRows.chosen_lower_mixed for .chosen true 6
  ⟨[(22, -1)], -1⟩,
  -- 246 root lower column 25 · Q9ProfileRows.chosen_lower_mixed for .chosen true 9
  ⟨[(25, -1)], -1⟩,
  -- 247 root lower column 48 · Q9ProfileRows.eval_nonneg for .opposite true 0
  ⟨[(48, -1)], 0⟩,
  -- 248 root lower column 49 · Q9ProfileRows.eval_nonneg for .opposite true 1
  ⟨[(49, -1)], 0⟩,
  -- 249 root lower column 50 · Q9ProfileRows.eval_nonneg for .opposite true 2
  ⟨[(50, -1)], 0⟩,
  -- 250 root lower column 52 · Q9ProfileRows.eval_nonneg for .opposite true 4
  ⟨[(52, -1)], 0⟩,
  -- 251 root lower column 55 · Q9ProfileRows.eval_nonneg for .opposite true 7
  ⟨[(55, -1)], 0⟩,
  -- 252 root lower column 81 · Q9ProfileRows.eval_nonneg for .free true 1
  ⟨[(81, -1)], 0⟩,
  -- 253 root lower column 82 · Q9ProfileRows.eval_nonneg for .free true 2
  ⟨[(82, -1)], 0⟩,
  -- 254 root lower column 84 · Q9ProfileRows.eval_nonneg for .free true 4
  ⟨[(84, -1)], 0⟩,
  -- 255 root lower column 87 · Q9ProfileRows.eval_nonneg for .free true 7
  ⟨[(87, -1)], 0⟩,
  -- 256 root lower column 88 · Q9ProfileRows.eval_nonneg for .free true 8
  ⟨[(88, -1)], 0⟩,
  -- 257 root lower column 94 · Q9ProfileRows.eval_nonneg for .free true 14
  ⟨[(94, -1)], 0⟩,
  -- 258 root lower column 100 · Q9ProfileRows.eval_nonneg for .edge false 1 0
  ⟨[(100, -1)], 0⟩,
  -- 259 root lower column 105 · Q9ProfileRows.eval_nonneg for .edge false 2 1
  ⟨[(105, -1)], 0⟩,
  -- 260 root lower column 108 · Q9ProfileRows.eval_nonneg for .edge false 3 0
  ⟨[(108, -1)], 0⟩,
  -- 261 root lower column 109 · Q9ProfileRows.eval_nonneg for .edge false 3 1
  ⟨[(109, -1)], 0⟩,
  -- 262 root lower column 110 · Q9ProfileRows.eval_nonneg for .edge false 3 2
  ⟨[(110, -1)], 0⟩,
  -- 263 root lower column 114 · Q9ProfileRows.eval_nonneg for .edge false 4 2
  ⟨[(114, -1)], 0⟩,
  -- 264 root lower column 116 · Q9ProfileRows.eval_nonneg for .edge false 5 0
  ⟨[(116, -1)], 0⟩,
  -- 265 root lower column 117 · Q9ProfileRows.eval_nonneg for .edge false 5 1
  ⟨[(117, -1)], 0⟩,
  -- 266 root lower column 118 · Q9ProfileRows.eval_nonneg for .edge false 5 2
  ⟨[(118, -1)], 0⟩,
  -- 267 root lower column 120 · Q9ProfileRows.eval_nonneg for .edge false 6 0
  ⟨[(120, -1)], 0⟩,
  -- 268 root lower column 121 · Q9ProfileRows.eval_nonneg for .edge false 6 1
  ⟨[(121, -1)], 0⟩,
  -- 269 root lower column 122 · Q9ProfileRows.eval_nonneg for .edge false 6 2
  ⟨[(122, -1)], 0⟩,
  -- 270 root lower column 126 · Q9ProfileRows.eval_nonneg for .edge false 7 2
  ⟨[(126, -1)], 0⟩,
  -- 271 root lower column 131 · Q9ProfileRows.eval_nonneg for .edge false 8 3
  ⟨[(131, -1)], 0⟩,
  -- 272 root lower column 132 · Q9ProfileRows.eval_nonneg for .edge false 9 0
  ⟨[(132, -1)], 0⟩,
  -- 273 root lower column 135 · Q9ProfileRows.eval_nonneg for .edge false 9 3
  ⟨[(135, -1)], 0⟩,
  -- 274 root lower column 137 · Q9ProfileRows.eval_nonneg for .edge false 10 1
  ⟨[(137, -1)], 0⟩,
  -- 275 root lower column 139 · Q9ProfileRows.eval_nonneg for .edge false 10 3
  ⟨[(139, -1)], 0⟩,
  -- 276 root lower column 140 · Q9ProfileRows.eval_nonneg for .edge false 11 0
  ⟨[(140, -1)], 0⟩,
  -- 277 root lower column 141 · Q9ProfileRows.eval_nonneg for .edge false 11 1
  ⟨[(141, -1)], 0⟩,
  -- 278 root lower column 142 · Q9ProfileRows.eval_nonneg for .edge false 11 2
  ⟨[(142, -1)], 0⟩,
  -- 279 root lower column 143 · Q9ProfileRows.eval_nonneg for .edge false 11 3
  ⟨[(143, -1)], 0⟩,
  -- 280 root lower column 146 · Q9ProfileRows.eval_nonneg for .edge false 12 2
  ⟨[(146, -1)], 0⟩,
  -- 281 root lower column 147 · Q9ProfileRows.eval_nonneg for .edge false 12 3
  ⟨[(147, -1)], 0⟩,
  -- 282 root lower column 148 · Q9ProfileRows.eval_nonneg for .edge false 13 0
  ⟨[(148, -1)], 0⟩,
  -- 283 root lower column 149 · Q9ProfileRows.eval_nonneg for .edge false 13 1
  ⟨[(149, -1)], 0⟩,
  -- 284 root lower column 150 · Q9ProfileRows.eval_nonneg for .edge false 13 2
  ⟨[(150, -1)], 0⟩,
  -- 285 root lower column 151 · Q9ProfileRows.eval_nonneg for .edge false 13 3
  ⟨[(151, -1)], 0⟩,
  -- 286 root lower column 153 · Q9ProfileRows.eval_nonneg for .edge false 14 1
  ⟨[(153, -1)], 0⟩,
  -- 287 root lower column 154 · Q9ProfileRows.eval_nonneg for .edge false 14 2
  ⟨[(154, -1)], 0⟩,
  -- 288 root lower column 155 · Q9ProfileRows.eval_nonneg for .edge false 14 3
  ⟨[(155, -1)], 0⟩,
  -- 289 root lower column 157 · Q9ProfileRows.eval_nonneg for .edge false 15 1
  ⟨[(157, -1)], 0⟩,
  -- 290 root lower column 158 · Q9ProfileRows.eval_nonneg for .edge false 15 2
  ⟨[(158, -1)], 0⟩,
  -- 291 root lower column 159 · Q9ProfileRows.eval_nonneg for .edge false 15 3
  ⟨[(159, -1)], 0⟩,
  -- 292 root lower column 164 · Q9ProfileRows.eval_nonneg for .edge true 1 0
  ⟨[(164, -1)], 0⟩,
  -- 293 root lower column 169 · Q9ProfileRows.eval_nonneg for .edge true 2 1
  ⟨[(169, -1)], 0⟩,
  -- 294 root lower column 172 · Q9ProfileRows.eval_nonneg for .edge true 3 0
  ⟨[(172, -1)], 0⟩,
  -- 295 root lower column 173 · Q9ProfileRows.eval_nonneg for .edge true 3 1
  ⟨[(173, -1)], 0⟩,
  -- 296 root lower column 174 · Q9ProfileRows.eval_nonneg for .edge true 3 2
  ⟨[(174, -1)], 0⟩,
  -- 297 root lower column 178 · Q9ProfileRows.eval_nonneg for .edge true 4 2
  ⟨[(178, -1)], 0⟩,
  -- 298 root lower column 180 · Q9ProfileRows.eval_nonneg for .edge true 5 0
  ⟨[(180, -1)], 0⟩,
  -- 299 root lower column 181 · Q9ProfileRows.eval_nonneg for .edge true 5 1
  ⟨[(181, -1)], 0⟩,
  -- 300 root lower column 182 · Q9ProfileRows.eval_nonneg for .edge true 5 2
  ⟨[(182, -1)], 0⟩,
  -- 301 root lower column 184 · Q9ProfileRows.eval_nonneg for .edge true 6 0
  ⟨[(184, -1)], 0⟩,
  -- 302 root lower column 185 · Q9ProfileRows.eval_nonneg for .edge true 6 1
  ⟨[(185, -1)], 0⟩,
  -- 303 root lower column 186 · Q9ProfileRows.eval_nonneg for .edge true 6 2
  ⟨[(186, -1)], 0⟩,
  -- 304 root lower column 197 · Q9ProfileRows.eval_nonneg for .edge true 9 1
  ⟨[(197, -1)], 0⟩,
  -- 305 root lower column 198 · Q9ProfileRows.eval_nonneg for .edge true 9 2
  ⟨[(198, -1)], 0⟩,
  -- 306 root lower column 221 · Q9ProfileRows.eval_nonneg for .edge true 15 1
  ⟨[(221, -1)], 0⟩,
  -- 307 root lower column 222 · Q9ProfileRows.eval_nonneg for .edge true 15 2
  ⟨[(222, -1)], 0⟩,
  -- 308 root lower column 225 · Q9ProfileRows.direction_lower for .direction true
  ⟨[(225, -1)], -11⟩,
  -- 309 root lower column 226 · Q9ProfileRows.eval_nonneg for .mix 3 1 1
  ⟨[(226, -1)], 0⟩,
  -- 310 root lower column 227 · Q9ProfileRows.eval_nonneg for .mix 3 1 2
  ⟨[(227, -1)], 0⟩,
  -- 311 root lower column 228 · Q9ProfileRows.eval_nonneg for .mix 3 1 3
  ⟨[(228, -1)], 0⟩,
  -- 312 root lower column 229 · Q9ProfileRows.eval_nonneg for .mix 3 1 4
  ⟨[(229, -1)], 0⟩,
  -- 313 root lower column 231 · Q9ProfileRows.eval_nonneg for .mix 3 2 1
  ⟨[(231, -1)], 0⟩,
  -- 314 root lower column 232 · Q9ProfileRows.eval_nonneg for .mix 3 2 2
  ⟨[(232, -1)], 0⟩,
  -- 315 root lower column 233 · Q9ProfileRows.eval_nonneg for .mix 3 3 1
  ⟨[(233, -1)], 0⟩,
  -- 316 root lower column 234 · Q9ProfileRows.eval_nonneg for .mix 3 4 1
  ⟨[(234, -1)], 0⟩,
  -- 317 root lower column 236 · Q9ProfileRows.eval_nonneg for .mix 5 1 1
  ⟨[(236, -1)], 0⟩,
  -- 318 root lower column 237 · Q9ProfileRows.eval_nonneg for .mix 5 1 2
  ⟨[(237, -1)], 0⟩,
  -- 319 root lower column 238 · Q9ProfileRows.eval_nonneg for .mix 5 1 3
  ⟨[(238, -1)], 0⟩,
  -- 320 root lower column 239 · Q9ProfileRows.eval_nonneg for .mix 5 1 4
  ⟨[(239, -1)], 0⟩,
  -- 321 root lower column 241 · Q9ProfileRows.eval_nonneg for .mix 5 2 1
  ⟨[(241, -1)], 0⟩,
  -- 322 root lower column 242 · Q9ProfileRows.eval_nonneg for .mix 5 2 2
  ⟨[(242, -1)], 0⟩,
  -- 323 root lower column 243 · Q9ProfileRows.eval_nonneg for .mix 5 3 1
  ⟨[(243, -1)], 0⟩,
  -- 324 root lower column 244 · Q9ProfileRows.eval_nonneg for .mix 5 4 1
  ⟨[(244, -1)], 0⟩,
  -- 325 root lower column 245 · Q9ProfileRows.eval_nonneg for .mix 5 5 1
  ⟨[(245, -1)], 0⟩,
  -- 326 root lower column 246 · Q9ProfileRows.eval_nonneg for .mix 6 1 1
  ⟨[(246, -1)], 0⟩,
  -- 327 root lower column 247 · Q9ProfileRows.eval_nonneg for .mix 6 1 2
  ⟨[(247, -1)], 0⟩,
  -- 328 root lower column 249 · Q9ProfileRows.eval_nonneg for .mix 6 1 4
  ⟨[(249, -1)], 0⟩,
  -- 329 root lower column 250 · Q9ProfileRows.eval_nonneg for .mix 6 1 5
  ⟨[(250, -1)], 0⟩,
  -- 330 root lower column 251 · Q9ProfileRows.eval_nonneg for .mix 6 2 1
  ⟨[(251, -1)], 0⟩,
  -- 331 root lower column 252 · Q9ProfileRows.eval_nonneg for .mix 6 2 2
  ⟨[(252, -1)], 0⟩,
  -- 332 root lower column 253 · Q9ProfileRows.eval_nonneg for .mix 6 3 1
  ⟨[(253, -1)], 0⟩,
  -- 333 root lower column 254 · Q9ProfileRows.eval_nonneg for .mix 6 4 1
  ⟨[(254, -1)], 0⟩,
  -- 334 root lower column 256 · Q9ProfileRows.eval_nonneg for .mix 9 1 1
  ⟨[(256, -1)], 0⟩,
  -- 335 root lower column 257 · Q9ProfileRows.eval_nonneg for .mix 9 1 2
  ⟨[(257, -1)], 0⟩,
  -- 336 root lower column 258 · Q9ProfileRows.eval_nonneg for .mix 9 1 3
  ⟨[(258, -1)], 0⟩,
  -- 337 root lower column 259 · Q9ProfileRows.eval_nonneg for .mix 9 1 4
  ⟨[(259, -1)], 0⟩,
  -- 338 root lower column 261 · Q9ProfileRows.eval_nonneg for .mix 9 2 1
  ⟨[(261, -1)], 0⟩,
  -- 339 root lower column 262 · Q9ProfileRows.eval_nonneg for .mix 9 2 2
  ⟨[(262, -1)], 0⟩,
  -- 340 root lower column 263 · Q9ProfileRows.eval_nonneg for .mix 9 3 1
  ⟨[(263, -1)], 0⟩,
  -- 341 root lower column 264 · Q9ProfileRows.eval_nonneg for .mix 9 4 1
  ⟨[(264, -1)], 0⟩,
  -- 342 root lower column 266 · Q9ProfileRows.eval_nonneg for .mix 10 1 1
  ⟨[(266, -1)], 0⟩,
  -- 343 root lower column 267 · Q9ProfileRows.eval_nonneg for .mix 10 1 2
  ⟨[(267, -1)], 0⟩,
  -- 344 root lower column 268 · Q9ProfileRows.eval_nonneg for .mix 10 1 3
  ⟨[(268, -1)], 0⟩,
  -- 345 root lower column 269 · Q9ProfileRows.eval_nonneg for .mix 10 1 4
  ⟨[(269, -1)], 0⟩,
  -- 346 root lower column 271 · Q9ProfileRows.eval_nonneg for .mix 10 2 1
  ⟨[(271, -1)], 0⟩,
  -- 347 root lower column 272 · Q9ProfileRows.eval_nonneg for .mix 10 2 2
  ⟨[(272, -1)], 0⟩,
  -- 348 root lower column 273 · Q9ProfileRows.eval_nonneg for .mix 10 3 1
  ⟨[(273, -1)], 0⟩,
  -- 349 root lower column 274 · Q9ProfileRows.eval_nonneg for .mix 10 4 1
  ⟨[(274, -1)], 0⟩,
  -- 350 root lower column 276 · Q9ProfileRows.eval_nonneg for .mix 12 1 1
  ⟨[(276, -1)], 0⟩,
  -- 351 root lower column 277 · Q9ProfileRows.eval_nonneg for .mix 12 1 2
  ⟨[(277, -1)], 0⟩,
  -- 352 root lower column 278 · Q9ProfileRows.eval_nonneg for .mix 12 1 3
  ⟨[(278, -1)], 0⟩,
  -- 353 root lower column 279 · Q9ProfileRows.eval_nonneg for .mix 12 1 4
  ⟨[(279, -1)], 0⟩,
  -- 354 root lower column 281 · Q9ProfileRows.eval_nonneg for .mix 12 2 1
  ⟨[(281, -1)], 0⟩,
  -- 355 root lower column 282 · Q9ProfileRows.eval_nonneg for .mix 12 2 2
  ⟨[(282, -1)], 0⟩,
  -- 356 root lower column 283 · Q9ProfileRows.eval_nonneg for .mix 12 3 1
  ⟨[(283, -1)], 0⟩,
  -- 357 root lower column 284 · Q9ProfileRows.eval_nonneg for .mix 12 4 1
  ⟨[(284, -1)], 0⟩,
  -- 358 root lower column 286 · Q9ProfileRows.eval_nonneg for .mix 14 1 1
  ⟨[(286, -1)], 0⟩,
  -- 359 root lower column 287 · Q9ProfileRows.eval_nonneg for .mix 14 1 2
  ⟨[(287, -1)], 0⟩,
  -- 360 root lower column 288 · Q9ProfileRows.eval_nonneg for .mix 14 1 3
  ⟨[(288, -1)], 0⟩,
  -- 361 root lower column 289 · Q9ProfileRows.eval_nonneg for .mix 14 1 4
  ⟨[(289, -1)], 0⟩,
  -- 362 root lower column 291 · Q9ProfileRows.eval_nonneg for .mix 14 2 1
  ⟨[(291, -1)], 0⟩,
  -- 363 root lower column 292 · Q9ProfileRows.eval_nonneg for .mix 14 2 2
  ⟨[(292, -1)], 0⟩,
  -- 364 root lower column 293 · Q9ProfileRows.eval_nonneg for .mix 14 3 1
  ⟨[(293, -1)], 0⟩,
  -- 365 root lower column 294 · Q9ProfileRows.eval_nonneg for .mix 14 4 1
  ⟨[(294, -1)], 0⟩,
  -- 366 root lower column 296 · Q9ProfileRows.eval_nonneg for .mix 15 1 1
  ⟨[(296, -1)], 0⟩,
  -- 367 root lower column 297 · Q9ProfileRows.eval_nonneg for .mix 15 1 2
  ⟨[(297, -1)], 0⟩,
  -- 368 root lower column 298 · Q9ProfileRows.eval_nonneg for .mix 15 1 3
  ⟨[(298, -1)], 0⟩,
  -- 369 root lower column 299 · Q9ProfileRows.eval_nonneg for .mix 15 1 4
  ⟨[(299, -1)], 0⟩,
  -- 370 root lower column 301 · Q9ProfileRows.eval_nonneg for .mix 15 2 1
  ⟨[(301, -1)], 0⟩,
  -- 371 root lower column 302 · Q9ProfileRows.eval_nonneg for .mix 15 2 2
  ⟨[(302, -1)], 0⟩,
  -- 372 root lower column 303 · Q9ProfileRows.eval_nonneg for .mix 15 3 1
  ⟨[(303, -1)], 0⟩,
  -- 373 root lower column 304 · Q9ProfileRows.eval_nonneg for .mix 15 4 1
  ⟨[(304, -1)], 0⟩,
  -- 374 root upper column 11 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 11
  ⟨[(11, 1)], 0⟩,
  -- 375 root upper column 13 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 13
  ⟨[(13, 1)], 0⟩,
  -- 376 root upper column 16 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 0
  ⟨[(16, 1)], 0⟩,
  -- 377 root upper column 17 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 1
  ⟨[(17, 1)], 0⟩,
  -- 378 root upper column 18 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 2
  ⟨[(18, 1)], 0⟩,
  -- 379 root upper column 20 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 4
  ⟨[(20, 1)], 0⟩,
  -- 380 root upper column 23 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 7
  ⟨[(23, 1)], 0⟩,
  -- 381 root upper column 24 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 8
  ⟨[(24, 1)], 0⟩
]

private def node6 : Refutation 313 :=
  (.combination [
    (0, 5986518), (1, 2109720), (3, 4856394), (4, 6680904), (5, 4571184), (6, 3580716),
    (7, 59156), (8, 38172), (10, 348220), (11, 156484), (12, 215640), (13, 135500),
    (14, 194656), (15, 76344), (16, 76344), (17, 97328), (18, 156484), (19, 76344),
    (21, 59156), (23, 97328), (24, 156484), (25, 76344), (27, 59156), (29, 38172),
    (30, 97328), (32, 59156), (33, 118312), (35, 250892), (37, 191736), (38, 271876),
    (39, 212720), (40, 76344), (41, 76344), (42, 310048), (43, 250892), (44, 76344),
    (46, 407376), (47, 348220), (48, 310048), (49, 250892), (50, 76344), (52, 407376),
    (53, 348220), (54, 327236), (55, 310048), (56, 348220), (57, 289064), (58, 5515314),
    (59, 2560242), (60, 4662), (61, 38172), (64, 199902), (65, 159696), (66, 155034),
    (67, 197868), (68, 159696), (69, 159696), (71, 354936), (73, 1403820), (74, 1403820),
    (75, 161730), (77, 1441992), (78, 199902), (79, 199902), (80, 157068), (81, 1403820),
    (83, 1441992), (84, 199902), (85, 199902), (86, 157068), (87, 1403820), (88, 195240),
    (91, 199902), (96, 161730), (97, 157068), (98, 76344), (99, 1242090), (100, 1242090),
    (104, 4662), (108, 44868), (109, 42834), (110, 38172), (112, 76344), (113, 242736),
    (114, 4662), (121, 204564), (122, 47496), (123, 42834), (124, 85668), (125, 9324),
    (126, 9324), (127, 1651218), (128, 4662), (134, 204564), (135, 47496), (136, 42834),
    (137, 85668), (138, 9324), (139, 9324), (140, 1651218), (142, 4662), (146, 132006),
    (147, 267798), (148, 42834), (149, 38172), (152, 76344), (154, 399804), (155, 24441432),
    (156, 4101732), (158, 4164684), (159, 3828728), (160, 50992137), (161, 4856394), (162, 9712788),
    (164, 3948751), (166, 61085652), (167, 4571184), (168, 9712788), (169, 63238674), (170, 4456668),
    (171, 6101034), (172, 2228334), (173, 3477588), (174, 687156), (175, 7876134), (176, 750108),
    (177, 750108), (178, 375054), (179, 52170918), (180, 5058448), (181, 5058448), (182, 2424470),
    (183, 2009240), (184, 54691401), (185, 5298494), (186, 5298494), (187, 2544493), (188, 268975),
    (189, 57770544), (190, 5678796), (191, 5647320), (192, 2650572), (193, 47171214), (194, 4699716),
    (195, 4470684), (196, 2149455), (201, 55818), (202, 9303), (208, 400806), (209, 66801),
    (212, 221440), (213, 101417), (215, 458064), (218, 2318352), (220, 7592), (221, 118312),
    (231, 41968), (233, 85887), (235, 182130), (236, 166967), (237, 106005), (238, 1482675),
    (239, 182130), (240, 82183), (242, 1242090), (243, 2428197), (244, 1242090), (245, 3910872),
    (246, 1644366), (249, 285210), (252, 1031520), (253, 1163838), (254, 1125666), (255, 1125666),
    (256, 1446810), (257, 4662), (258, 4662), (259, 4662), (260, 9324), (261, 9324),
    (262, 9324), (263, 41968), (264, 110720), (265, 118312), (266, 194656), (267, 118312),
    (269, 118312), (270, 118312), (271, 194656), (272, 41968), (273, 118312), (274, 118312),
    (276, 814752), (277, 41968), (278, 814752), (279, 118312), (280, 814752), (281, 118312),
    (282, 194656), (283, 118312), (284, 814752), (285, 118312), (286, 814752), (287, 118312),
    (288, 118312), (289, 194656), (290, 814752), (291, 76344), (292, 76344), (293, 772784),
    (296, 814752), (297, 116862), (298, 155034), (299, 118896), (300, 157068), (302, 155034),
    (303, 118896), (305, 157068), (307, 195240), (308, 195240), (314, 14569182), (315, 7284591),
    (318, 9712788), (319, 2428197), (320, 4856394), (322, 11603832), (323, 5801916), (325, 5930700),
    (326, 7032648), (327, 1230732), (328, 2461464), (331, 4456668), (332, 2228334), (333, 4933098),
    (334, 3288732), (335, 2228334), (339, 750108), (340, 375054), (343, 375054), (347, 5686972),
    (348, 3052994), (349, 419016), (350, 209508), (351, 3052994), (352, 419016), (353, 419016),
    (354, 209508), (355, 5927018), (356, 3173017), (357, 419016), (358, 209508), (359, 3173017),
    (360, 419016), (361, 419016), (362, 209508), (363, 6685848), (364, 3689100), (365, 692352),
    (366, 346176), (367, 3657624), (368, 660876), (369, 629400), (370, 251748), (371, 4986006),
    (372, 2664777), (373, 343548), (374, 171774), (375, 2521632), (376, 200403), (377, 57258),
    (379, 2425064), (380, 684799), (381, 934494), (382, 4320000), (383, 3085502), (384, 3205525),
    (385, 4167312), (386, 191454)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node6_checked : check (⟨[(230, 1)], 0⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(224, 1)], 31⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: rows) node6 = true :=
  by decide +kernel

private def node7 : Refutation 313 :=
  (.combination [
    (0, 18), (5, 2), (6, 1), (58, 2), (59, 1), (155, 9),
    (157, 1), (158, 1), (159, 1), (160, 21), (161, 2), (162, 2),
    (163, 1), (169, 21), (170, 2), (171, 2), (172, 1), (173, 1),
    (179, 21), (180, 2), (181, 2), (182, 1), (184, 21), (185, 2),
    (186, 2), (187, 1), (189, 21), (190, 2), (191, 2), (192, 1),
    (193, 21), (194, 2), (195, 2), (196, 1), (197, 6), (198, 1),
    (199, 6), (200, 1), (203, 6), (204, 1), (214, 1), (216, 1),
    (314, 2), (315, 1), (318, 1), (331, 2), (332, 1), (335, 1),
    (347, 2), (348, 1), (351, 1), (355, 2), (356, 1), (359, 1),
    (363, 2), (364, 1), (367, 1), (371, 2), (372, 1), (375, 1),
    (382, 1), (383, 1), (385, 1)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node7_checked : check (⟨[(230, -1)], -1⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(224, 1)], 31⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: rows) node7 = true :=
  by decide +kernel

private def node5 : Refutation 313 :=
  .split 230 0 node6 node7

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node5_checked : check (⟨[(244, 1)], 0⟩ :: ⟨[(224, 1)], 31⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: rows) node5 = true :=
  Bool.and_eq_true_iff.mpr ⟨node6_checked, node7_checked⟩

private def node8 : Refutation 313 :=
  (.combination [
    (0, 321815025), (1, 12018922), (2, 66849864), (4, 67514982), (5, 59135508), (6, 841476),
    (7, 221706), (8, 221706), (9, 6543742), (10, 1461246), (11, 2302722), (12, 841476),
    (13, 1682952), (16, 841476), (17, 1682952), (19, 221706), (20, 1063182), (22, 619770),
    (23, 1461246), (26, 841476), (27, 268164), (29, 841476), (30, 268164), (31, 221706),
    (32, 1063182), (34, 5923972), (36, 5082496), (37, 6543742), (38, 5702266), (40, 268164),
    (41, 6543742), (42, 5702266), (44, 268164), (45, 7163512), (46, 6322036), (47, 7033612),
    (48, 5923972), (51, 7653382), (52, 6811906), (53, 6543742), (54, 6811906), (55, 7033612),
    (56, 6322036), (57, 87414372), (58, 38699790), (60, 489870), (61, 311094), (63, 10933992),
    (66, 489870), (67, 311094), (69, 6725502), (70, 3897396), (71, 489870), (72, 24883050),
    (73, 24416409), (74, 10265346), (75, 311094), (76, 25240602), (77, 10622898), (78, 10622898),
    (79, 10444122), (80, 25061826), (82, 25396149), (83, 11245086), (84, 10622898), (85, 10755216),
    (86, 24906279), (87, 10933992), (90, 10933992), (95, 10444122), (96, 10444122), (97, 979740),
    (98, 14773251), (99, 14617704), (102, 311094), (103, 311094), (104, 622188), (105, 622188),
    (107, 11245086), (108, 178776), (109, 178776), (111, 357552), (112, 11112768), (120, 10933992),
    (121, 489870), (122, 489870), (123, 979740), (124, 622188), (126, 36485688), (127, 311094),
    (128, 311094), (130, 622188), (131, 622188), (133, 11245086), (134, 178776), (135, 178776),
    (136, 357552), (139, 36019047), (145, 2228526), (146, 19639458), (147, 489870), (148, 489870),
    (150, 979740), (152, 622188), (153, 21867984), (154, 390077442), (155, 63131244), (157, 64184364),
    (158, 64184364), (159, 990924792), (160, 66849864), (161, 162599850), (163, 63065772), (164, 453474),
    (165, 876587676), (166, 67514982), (167, 162133209), (168, 1010488926), (169, 67783146), (170, 120216348),
    (171, 25537272), (172, 62325054), (173, 3718620), (174, 43236756), (175, 7429596), (176, 7161432),
    (178, 875069028), (179, 86792184), (180, 86792184), (181, 39368436), (183, 889668684), (184, 88615818),
    (185, 87725466), (186, 39990624), (187, 39236118), (188, 886987728), (189, 90475128), (190, 89642898),
    (191, 38699790), (192, 888263568), (193, 89005518), (194, 87546690), (195, 40169400), (196, 4837140),
    (197, 806190), (198, 4837140), (199, 806190), (202, 22372092), (203, 3728682), (204, 1072656),
    (207, 5445612), (208, 1086378), (215, 39858306), (216, 311094), (220, 1682952), (221, 398064),
    (222, 398064), (223, 1229478), (229, 268164), (230, 1109640), (231, 129900), (234, 2349180),
    (235, 2170404), (240, 47641926), (241, 14617704), (242, 62325054), (243, 14151063), (244, 13619946),
    (245, 35724600), (246, 836640), (251, 13186368), (252, 13881936), (253, 14239488), (254, 13574370),
    (255, 33089646), (256, 489870), (257, 311094), (262, 1239540), (263, 1239540), (264, 1239540),
    (265, 1239540), (266, 841476), (268, 1239540), (269, 841476), (270, 1682952), (271, 841476),
    (272, 1239540), (273, 1682952), (274, 841476), (275, 13540958), (276, 1239540), (277, 14770436),
    (278, 1239540), (279, 14770436), (280, 1239540), (281, 1239540), (282, 841476), (283, 14770436),
    (284, 1951116), (285, 15038600), (286, 1507704), (287, 1109640), (288, 1951116), (289, 15038600),
    (290, 398064), (291, 841476), (292, 13928960), (294, 711576), (295, 14640536), (298, 9954252),
    (299, 10133028), (302, 10265346), (304, 10755216), (306, 10622898), (307, 10933992), (313, 200549592),
    (314, 100274796), (316, 86700366), (317, 133699728), (318, 33424932), (319, 66849864), (321, 524359971),
    (322, 375846708), (323, 227333445), (324, 119680020), (325, 456844989), (326, 308331726), (327, 389330007),
    (329, 254300043), (330, 117908952), (331, 58954476), (332, 73756596), (333, 4614792), (334, 75663078),
    (335, 16708602), (336, 33417204), (337, 16708602), (338, 28645728), (339, 21484296), (340, 14322864),
    (341, 7161432), (342, 21216132), (343, 14054700), (344, 13786536), (345, 6356940), (346, 110958120),
    (347, 63534372), (348, 16110624), (349, 8055312), (350, 63534372), (351, 16110624), (352, 16110624),
    (353, 8055312), (354, 105938280), (355, 59040078), (356, 12141876), (357, 7744218), (358, 57313086),
    (359, 10414884), (360, 8687892), (361, 53322), (362, 126372852), (363, 75429744), (364, 24486636),
    (365, 12243318), (366, 74597514), (367, 23654406), (368, 22822176), (369, 9746628), (370, 109170360),
    (371, 61793070), (372, 14415780), (373, 7207890), (374, 60334242), (375, 12956952), (376, 11498124),
    (377, 2831406), (378, 8666718), (379, 51239010), (380, 31008630), (381, 84264423), (382, 70649688),
    (383, 70705785), (384, 86792379), (385, 3668046)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node8_checked : check (⟨[(244, -1)], -1⟩ :: ⟨[(224, 1)], 31⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: rows) node8 = true :=
  by decide +kernel

private def node4 : Refutation 313 :=
  .split 244 0 node5 node8

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node4_checked : check (⟨[(224, 1)], 31⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: rows) node4 = true :=
  Bool.and_eq_true_iff.mpr ⟨node5_checked, node8_checked⟩

private def node9 : Refutation 313 :=
  (.combination [
    (0, 1910), (1, 2916), (2, 2916), (3, 2916), (4, 1902), (5, 110),
    (8, 172), (9, 220), (10, 330), (11, 110), (12, 220), (15, 110),
    (16, 220), (19, 110), (21, 110), (22, 220), (25, 110), (28, 110),
    (30, 110), (31, 208), (33, 62), (34, 48), (36, 172), (37, 62),
    (40, 172), (41, 62), (44, 282), (45, 172), (46, 172), (47, 62),
    (50, 282), (51, 172), (52, 62), (53, 172), (54, 172), (55, 62),
    (56, 3282), (57, 936), (58, 180), (59, 150), (60, 150), (61, 150),
    (62, 718), (63, 247), (64, 67), (65, 397), (66, 397), (67, 397),
    (68, 155), (69, 660), (70, 83), (71, 1059), (72, 1059), (73, 815),
    (74, 83), (75, 1059), (77, 815), (78, 568), (79, 992), (80, 83),
    (81, 1059), (83, 815), (84, 568), (85, 992), (87, 247), (88, 67),
    (90, 397), (91, 397), (92, 397), (93, 965), (94, 83), (97, 1059),
    (98, 1059), (99, 815), (100, 330), (102, 150), (106, 321), (109, 180),
    (111, 718), (114, 180), (117, 150), (119, 718), (120, 330), (121, 150),
    (122, 660), (123, 660), (124, 660), (125, 2040), (128, 180), (130, 150),
    (132, 718), (133, 330), (134, 150), (135, 660), (136, 660), (137, 660),
    (138, 2040), (139, 330), (145, 321), (148, 180), (149, 150), (152, 718),
    (153, 12922), (154, 2256), (156, 2562), (157, 2562), (158, 37470), (159, 2916),
    (160, 5718), (162, 2562), (164, 37470), (165, 2916), (166, 5718), (167, 38358),
    (168, 2916), (169, 3690), (170, 1458), (171, 2526), (172, 1554), (173, 25704),
    (174, 2448), (175, 2448), (176, 1224), (177, 30096), (178, 3432), (179, 3432),
    (180, 1056), (181, 1140), (182, 30096), (183, 3432), (184, 3432), (185, 1056),
    (186, 1140), (187, 34896), (188, 3762), (189, 4272), (190, 936), (191, 36036),
    (192, 3432), (193, 3432), (194, 1716), (214, 246), (216, 246), (217, 24),
    (218, 24), (219, 24), (222, 564), (229, 220), (232, 12), (233, 660),
    (237, 660), (240, 244), (241, 2232), (242, 244), (243, 2232), (244, 774),
    (246, 450), (248, 184), (249, 150), (250, 798), (251, 511), (252, 114),
    (253, 114), (254, 475), (255, 263), (256, 263), (257, 263), (258, 263),
    (259, 660), (260, 510), (261, 196), (262, 196), (263, 220), (264, 220),
    (265, 208), (266, 196), (267, 220), (268, 208), (269, 220), (270, 208),
    (271, 220), (272, 220), (275, 220), (276, 564), (277, 220), (278, 564),
    (279, 220), (280, 220), (281, 220), (282, 564), (283, 220), (284, 564),
    (285, 220), (286, 220), (287, 220), (288, 564), (291, 344), (294, 552),
    (297, 418), (298, 418), (299, 418), (301, 418), (302, 418), (303, 418),
    (312, 8748), (313, 5262), (314, 1776), (315, 4986), (316, 5832), (317, 2346),
    (318, 2916), (320, 8748), (321, 5262), (322, 1776), (323, 4986), (324, 5832),
    (325, 2346), (326, 2916), (329, 2916), (330, 1458), (331, 2322), (332, 1548),
    (333, 1458), (337, 2448), (338, 1224), (341, 1224), (345, 7392), (346, 5016),
    (347, 2640), (348, 1320), (349, 5016), (350, 2640), (351, 2640), (352, 1320),
    (353, 7392), (354, 5016), (355, 2640), (356, 1320), (357, 5016), (358, 2640),
    (359, 2640), (360, 1320), (361, 8772), (362, 5886), (363, 3000), (364, 2400),
    (365, 5946), (366, 3060), (367, 3120), (368, 1230), (369, 3432), (370, 1716),
    (373, 1716), (377, 2130), (378, 2130), (379, 440), (380, 3902), (381, 2843),
    (382, 2843), (383, 3938), (384, 1734)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node9_checked : check (⟨[(224, -1)], -32⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: rows) node9 = true :=
  by decide +kernel

private def node3 : Refutation 313 :=
  .split 224 31 node4 node9

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node3_checked : check (⟨[(235, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: rows) node3 = true :=
  Bool.and_eq_true_iff.mpr ⟨node4_checked, node9_checked⟩

private def node10 : Refutation 313 :=
  (.combination [
    (0, 1497615), (1, 75438), (2, 75438), (3, 73098), (4, 260), (7, 7998),
    (8, 520), (9, 780), (10, 260), (11, 520), (14, 260), (15, 520),
    (17, 228), (18, 260), (19, 276), (20, 260), (21, 520), (24, 260),
    (25, 36), (27, 260), (28, 48), (29, 260), (30, 520), (31, 48),
    (32, 7738), (34, 7478), (35, 7998), (36, 7738), (37, 48), (38, 36),
    (39, 8046), (40, 7738), (43, 8306), (44, 8046), (45, 8034), (46, 7738),
    (48, 12), (49, 8294), (50, 8034), (51, 7786), (52, 8046), (53, 8046),
    (54, 7786), (55, 99381), (56, 46881), (57, 120), (58, 306), (59, 456),
    (60, 609), (61, 8072), (62, 120), (64, 426), (65, 576), (66, 729),
    (67, 6473), (68, 1293), (69, 306), (70, 28087), (71, 28204), (72, 7766),
    (73, 456), (74, 27787), (75, 8618), (76, 7160), (77, 7271), (78, 27937),
    (79, 609), (80, 27598), (81, 8312), (82, 7160), (83, 7343), (84, 27901),
    (85, 8345), (88, 8465), (93, 8000), (94, 6662), (95, 771), (96, 20357),
    (97, 20546), (101, 426), (102, 306), (104, 306), (105, 8072), (106, 120),
    (110, 8192), (111, 576), (112, 456), (114, 81), (115, 606), (116, 1458),
    (118, 8648), (119, 921), (120, 801), (121, 771), (122, 1377), (123, 1458),
    (124, 36930), (125, 423), (126, 303), (129, 1152), (130, 606), (131, 8495),
    (132, 849), (133, 729), (134, 852), (135, 1233), (136, 1458), (137, 36822),
    (138, 153), (140, 273), (141, 81), (143, 4392), (144, 11992), (145, 192),
    (146, 72), (148, 771), (151, 14926), (152, 438910), (153, 73878), (155, 74658),
    (156, 74658), (157, 1038777), (158, 186255), (159, 182832), (161, 74658), (163, 1149378),
    (164, 75438), (165, 182724), (166, 1166748), (167, 75486), (168, 124416), (169, 33478),
    (170, 74658), (171, 4236), (172, 69048), (173, 6576), (174, 6576), (175, 3288),
    (176, 1036716), (177, 99576), (178, 99192), (179, 49020), (180, 49284), (181, 1033650),
    (182, 99552), (183, 99264), (184, 48642), (185, 2640), (186, 1045173), (187, 100356),
    (188, 104313), (189, 46062), (190, 1045548), (191, 99576), (192, 99576), (193, 49788),
    (204, 279396), (206, 46566), (215, 46428), (221, 1560), (222, 37167), (223, 36939),
    (226, 48), (227, 36), (228, 520), (232, 768), (236, 1170), (237, 168),
    (239, 20546), (241, 20438), (242, 73878), (243, 40400), (245, 2898), (248, 411),
    (249, 18925), (250, 19159), (251, 18553), (252, 18553), (253, 32837), (254, 426),
    (255, 576), (256, 729), (257, 1458), (258, 546), (260, 520), (261, 520),
    (262, 292), (263, 292), (264, 292), (265, 520), (266, 520), (267, 520),
    (268, 520), (269, 520), (270, 520), (271, 520), (273, 14956), (274, 520),
    (275, 16516), (276, 568), (277, 16564), (278, 568), (279, 568), (280, 520),
    (281, 16564), (282, 556), (283, 16552), (284, 556), (285, 508), (286, 556),
    (287, 16552), (288, 48), (289, 48), (290, 16044), (291, 12), (293, 16564),
    (296, 6965), (297, 6815), (300, 7037), (301, 225), (302, 6734), (303, 1377),
    (304, 7889), (305, 7736), (306, 225), (308, 81), (310, 8719), (311, 669690),
    (312, 486858), (313, 304026), (314, 121194), (315, 483435), (316, 300603), (317, 297180),
    (318, 110925), (319, 226314), (320, 117468), (321, 8622), (322, 121410), (323, 150876),
    (324, 42030), (325, 75438), (328, 101076), (329, 50538), (330, 104140), (331, 46680),
    (332, 59068), (333, 8530), (334, 17060), (335, 8530), (336, 6576), (337, 3288),
    (340, 3288), (344, 102648), (345, 52476), (346, 2304), (347, 1152), (348, 52092),
    (349, 1920), (350, 1536), (352, 105204), (353, 54582), (354, 3960), (355, 1980),
    (356, 54294), (357, 3672), (358, 3384), (359, 1116), (360, 123492), (361, 68139),
    (362, 12786), (363, 12189), (364, 69198), (365, 13845), (366, 14904), (367, 6672),
    (368, 99576), (369, 49788), (372, 49788), (376, 51072), (377, 4824), (378, 31616),
    (379, 89698), (380, 69656), (381, 69620), (382, 90397), (383, 2901)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node10_checked : check (⟨[(235, -1)], -1⟩ :: ⟨[(245, 1)], 0⟩ :: rows) node10 = true :=
  by decide +kernel

private def node2 : Refutation 313 :=
  .split 235 0 node3 node10

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node2_checked : check (⟨[(245, 1)], 0⟩ :: rows) node2 = true :=
  Bool.and_eq_true_iff.mpr ⟨node3_checked, node10_checked⟩

private def node11 : Refutation 313 :=
  (.combination [
    (0, 4702738755), (1, 233123556), (2, 222458556), (3, 1185000), (6, 24233540), (7, 2370000),
    (8, 3555000), (9, 1185000), (10, 2370000), (13, 1185000), (14, 2370000), (17, 1185000),
    (19, 1185000), (20, 2370000), (22, 2370000), (23, 1185000), (24, 2484528), (26, 1185000),
    (27, 114528), (28, 1185000), (29, 2370000), (30, 114528), (31, 23048540), (33, 21863540),
    (34, 24233540), (35, 23048540), (37, 114528), (38, 24233540), (39, 23048540), (41, 114528),
    (42, 25418540), (43, 24233540), (44, 24348068), (45, 23048540), (48, 25533068), (49, 24348068),
    (50, 23163068), (51, 24348068), (52, 24348068), (53, 23163068), (54, 305328480), (55, 141507096),
    (57, 2083416), (58, 2750280), (59, 1410936), (60, 42634694), (63, 2083416), (64, 2750280),
    (65, 1410936), (66, 34181342), (67, 6369936), (68, 2083416), (69, 58581538), (70, 93149467),
    (71, 40551278), (72, 2750280), (73, 57247810), (74, 41966222), (75, 39217550), (76, 39884414),
    (77, 57914674), (78, 1410936), (79, 94494427), (80, 44644910), (81, 39144350), (82, 39132590),
    (83, 93821947), (84, 43305566), (87, 43305566), (92, 41471510), (93, 36382310), (94, 3917472),
    (95, 55100717), (96, 17854100), (99, 668472), (100, 2083416), (101, 2751888), (102, 2751888),
    (104, 43303166), (109, 42634694), (110, 666864), (111, 666864), (114, 1333728), (116, 2748672),
    (117, 43301558), (118, 2750280), (119, 2750280), (120, 4166832), (121, 5500560), (122, 2998032),
    (123, 103299648), (124, 2079408), (125, 2079408), (127, 660720), (128, 5500560), (129, 1406928),
    (130, 44714102), (131, 3502104), (132, 3502104), (133, 3506112), (134, 5089200), (135, 4913040),
    (136, 139958745), (137, 670872), (139, 670872), (140, 249360), (141, 73200), (142, 11111604),
    (143, 74157784), (144, 1163184), (145, 1163184), (147, 3917472), (149, 411360), (150, 80180188),
    (151, 1348437796), (152, 226013556), (154, 229568556), (155, 229568556), (156, 3678812286), (157, 233123556),
    (158, 479072502), (159, 71062722), (160, 229568556), (162, 3342047424), (163, 572143890), (164, 586794321),
    (165, 3635557602), (166, 233238084), (167, 435245178), (168, 85748182), (169, 229568556), (170, 18576696),
    (171, 295636800), (172, 29241696), (173, 28746000), (174, 13629456), (175, 3152307624), (176, 305938704),
    (177, 303327888), (178, 147747720), (179, 11466696), (180, 3193688328), (181, 306167760), (182, 305251536),
    (183, 151251432), (184, 152013408), (185, 3204935028), (186, 309722760), (187, 318702060), (188, 142243152),
    (189, 3214761480), (190, 306167760), (191, 306167760), (192, 153083880), (201, 1982784), (202, 10443264),
    (205, 2071008), (206, 845857872), (207, 140976312), (212, 138291240), (220, 7110000), (223, 115376778),
    (224, 113006778), (226, 114528), (227, 2370000), (231, 5565216), (232, 1392240), (235, 1832448),
    (238, 18030260), (239, 154950834), (240, 54689357), (242, 140265374), (244, 7171200), (248, 41203294),
    (249, 43343350), (250, 42009622), (251, 41936422), (252, 117028202), (253, 2083416), (254, 2750280),
    (255, 1410936), (256, 5089200), (257, 1414944), (259, 2370000), (260, 2370000), (261, 2370000),
    (262, 2370000), (263, 2370000), (264, 2370000), (268, 2370000), (269, 2370000), (270, 2370000),
    (272, 43727080), (273, 2370000), (274, 50837080), (275, 2370000), (276, 50837080), (277, 2370000),
    (278, 2370000), (279, 2255472), (280, 50837080), (281, 2484528), (282, 50951608), (283, 2484528),
    (284, 2370000), (285, 2484528), (286, 50951608), (287, 114528), (288, 114528), (289, 48581608),
    (291, 114528), (292, 50951608), (295, 37800998), (296, 37134134), (297, 2091168), (299, 37049174),
    (301, 37721654), (302, 4839840), (303, 40555286), (304, 41894630), (306, 2091168), (308, 176160),
    (309, 40948258), (310, 506117892), (311, 253058946), (313, 282856278), (314, 344057058), (315, 90998112),
    (316, 181996224), (317, 90998112), (318, 2183109213), (319, 1596314892), (320, 1009520571), (321, 422726250),
    (322, 1610965323), (323, 1024171002), (324, 1038821433), (325, 466677543), (327, 418463244), (328, 209231622),
    (329, 297312682), (330, 33563868), (331, 270973342), (332, 61741720), (333, 123483440), (334, 61741720),
    (335, 33207264), (336, 18090720), (337, 2974176), (338, 1487088), (339, 17595024), (340, 2478480),
    (341, 1982784), (343, 326825232), (344, 171245064), (345, 15664896), (346, 7832448), (347, 168634248),
    (348, 13054080), (349, 10443264), (351, 313497552), (352, 159497448), (353, 5497344), (354, 2748672),
    (355, 158581224), (356, 4581120), (357, 3664896), (359, 378322128), (360, 209034420), (361, 39746712),
    (362, 34215756), (363, 210842520), (364, 41554812), (365, 43362912), (366, 18126456), (367, 306167760),
    (368, 153083880), (371, 153083880), (375, 21330000), (376, 157709352), (377, 113496266), (378, 274292455),
    (379, 222442346), (380, 258276419), (381, 277046743), (382, 13667664)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node11_checked : check (⟨[(245, -1)], -1⟩ :: rows) node11 = true :=
  by decide +kernel

private def certificate : Refutation 313 :=
  .split 245 0 node2 node11

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem checked : check (rows) certificate = true :=
  Bool.and_eq_true_iff.mpr ⟨node2_checked, node11_checked⟩

private theorem no_profile (x : Fin 313 → ℤ) (h : ∀ r ∈ rows, lhs x r ≤ r.rhs) : False :=
  false_of_checked x rows certificate checked h

open D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
open Q9DisconnectedRowCatalogue

def layout : Bool → Finset Q9MonochromaticProfiles.Mask
  | false => {0, 1, 2, 4, 7, 8}
  | true => {11, 13}

private def exposures : List (Bool × Q9MonochromaticProfiles.Mask) := [(false, 1), (false, 2), (false, 4), (false, 7), (false, 8), (true, 11), (true, 13)]

private def columns : Vector Q9ProfileRows.Variable 313 :=
  ⟨profileColumns layout exposures, by decide +kernel⟩

private def specs : List Spec := [
  .chosenSum false true,
  .oppositeSum false true,
  .freeSum false true,
  .edgeSum false 0 true,
  .edgeSum false 1 true,
  .edgeSum false 3 false,
  .chosenDegree false 0 false,
  .oppositeDegree false 0 true,
  .chosenDegree false 1 false,
  .oppositeDegree false 1 true,
  .edgeTarget false 1 1,
  .edgeTarget false 1 2,
  .chosenDegree false 2 false,
  .oppositeDegree false 2 true,
  .edgeTarget false 2 0,
  .chosenDegree false 3 false,
  .oppositeDegree false 3 true,
  .edgeTarget false 3 3,
  .chosenDegree false 4 false,
  .oppositeDegree false 4 true,
  .edgeTarget false 4 0,
  .chosenDegree false 5 false,
  .oppositeDegree false 5 true,
  .edgeTarget false 5 3,
  .chosenDegree false 6 false,
  .oppositeDegree false 6 true,
  .edgeSource false 6 3,
  .chosenDegree false 7 false,
  .oppositeDegree false 7 true,
  .edgeTarget false 7 3,
  .chosenDegree false 8 true,
  .oppositeDegree false 8 true,
  .oppositeDegree false 8 false,
  .chosenDegree false 9 true,
  .oppositeDegree false 9 false,
  .edgeTarget false 9 1,
  .edgeTarget false 9 2,
  .chosenDegree false 10 true,
  .oppositeDegree false 10 false,
  .edgeTarget false 10 0,
  .edgeSource false 10 2,
  .chosenDegree false 11 true,
  .oppositeDegree false 11 false,
  .chosenDegree false 12 true,
  .oppositeDegree false 12 false,
  .edgeTarget false 12 0,
  .edgeSource false 12 1,
  .chosenDegree false 13 true,
  .oppositeDegree false 13 false,
  .chosenDegree false 14 true,
  .oppositeDegree false 14 false,
  .chosenDegree false 15 true,
  .oppositeDegree false 15 false,
  .chosenSum true true,
  .oppositeSum true true,
  .freeSum true false,
  .edgeSum true 0 true,
  .edgeSum true 1 true,
  .edgeSum true 2 true,
  .edgeSum true 3 true,
  .chosenDegree true 0 false,
  .oppositeDegree true 0 true,
  .edgeTarget true 0 0,
  .edgeTarget true 0 1,
  .edgeTarget true 0 2,
  .edgeSource true 0 3,
  .edgeTarget true 0 3,
  .chosenDegree true 1 true,
  .edgeSource true 1 1,
  .edgeSource true 1 2,
  .edgeSource true 1 3,
  .chosenDegree true 2 true,
  .edgeSource true 2 0,
  .edgeSource true 2 2,
  .edgeSource true 2 3,
  .chosenDegree true 3 true,
  .oppositeDegree true 3 false,
  .chosenDegree true 4 true,
  .edgeSource true 4 0,
  .edgeSource true 4 1,
  .edgeSource true 4 3,
  .chosenDegree true 5 true,
  .oppositeDegree true 5 false,
  .chosenDegree true 6 true,
  .chosenDegree true 6 false,
  .oppositeDegree true 6 true,
  .oppositeDegree true 6 false,
  .edgeTarget true 6 0,
  .edgeTarget true 6 1,
  .edgeTarget true 6 2,
  .edgeSource true 6 3,
  .chosenDegree true 7 true,
  .oppositeDegree true 7 false,
  .edgeSource true 7 0,
  .edgeSource true 7 1,
  .edgeSource true 7 2,
  .edgeSource true 7 3,
  .chosenDegree true 8 true,
  .chosenDegree true 8 false,
  .oppositeDegree true 8 true,
  .edgeSource true 8 0,
  .edgeSource true 8 1,
  .edgeSource true 8 2,
  .edgeTarget true 8 3,
  .chosenDegree true 9 false,
  .oppositeDegree true 9 true,
  .oppositeDegree true 9 false,
  .edgeTarget true 9 0,
  .edgeTarget true 9 3,
  .chosenDegree true 10 false,
  .oppositeDegree true 10 true,
  .oppositeDegree true 10 false,
  .edgeSource true 10 0,
  .edgeTarget true 10 1,
  .edgeSource true 10 2,
  .edgeTarget true 10 2,
  .edgeTarget true 10 3,
  .chosenDegree true 11 false,
  .oppositeDegree true 11 true,
  .edgeTarget true 11 0,
  .edgeTarget true 11 1,
  .edgeTarget true 11 2,
  .edgeTarget true 11 3,
  .chosenDegree true 12 false,
  .oppositeDegree true 12 true,
  .oppositeDegree true 12 false,
  .edgeSource true 12 0,
  .edgeSource true 12 1,
  .edgeTarget true 12 2,
  .edgeTarget true 12 3,
  .chosenDegree true 13 false,
  .oppositeDegree true 13 true,
  .edgeTarget true 13 0,
  .edgeTarget true 13 1,
  .edgeTarget true 13 2,
  .edgeTarget true 13 3,
  .chosenDegree true 14 true,
  .oppositeDegree true 14 true,
  .oppositeDegree true 14 false,
  .edgeSource true 14 0,
  .edgeTarget true 14 2,
  .edgeSource true 14 3,
  .edgeTarget true 14 3,
  .chosenDegree true 15 false,
  .oppositeDegree true 15 true,
  .oppositeDegree true 15 false,
  .edgeSource true 15 0,
  .edgeTarget true 15 0,
  .edgeSource true 15 1,
  .edgeTarget true 15 3,
  .directionSum true,
  .totalCap 0,
  .interiorJoint false 0,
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
  .mixedOneHot 6 false,
  .mixedChosen false 6 false,
  .mixedChosen true 6 false,
  .mixedOpposite 6,
  .totalCap 7,
  .totalCap 8,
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
  .mixedOneHot 14 false,
  .mixedChosen false 14 false,
  .mixedChosen true 14 false,
  .mixedOpposite 14,
  .mixedOneHot 15 false,
  .mixedChosen false 15 false,
  .mixedChosen true 15 false,
  .mixedOpposite 15,
  .exposureLink false 1 1,
  .exposureCap false 1,
  .exposureLink false 2 0,
  .exposureCap false 2,
  .exposureLink false 4 0,
  .exposureCap false 4,
  .exposureLink false 7 2,
  .exposureCap false 7,
  .exposureLink true 11 1,
  .exposureLink true 11 0,
  .exposureLink true 11 3,
  .exposureLink true 11 2,
  .exposureCap true 11,
  .exposureLink true 13 3,
  .exposureCap true 13,
  .midpointJoint 2 11 10 3 0,
  .midpointJoint 4 13 12 3 0,
  .midpointJoint 4 13 5 0 3,
  .midpointJoint 7 11 15 3 2,
  .midpointJoint 8 11 9 0 1,
  .midpointJoint 8 11 10 1 0,
  .midpointJoint 8 13 9 0 2,
  .edgeOverlap false 1 0,
  .edgeOverlap false 2 1,
  .edgeOverlap false 4 2,
  .edgeOverlap false 7 0,
  .edgeOverlap false 7 1,
  .edgeOverlap false 8 3,
  .mixedFree false 3,
  .mixedFiveOpposite false 3,
  .mixedFree false 5,
  .mixedFiveOpposite false 5,
  .mixedFiveOpposite false 10,
  .mixedFiveOpposite false 12,
  .mixedFree false 14,
  .mixedFree false 15,
  .receiver false 15,
  .exposedFree false 7 0,
  .crossOpposite true 11 0,
  .crossOpposite true 11 1,
  .crossOpposite true 11 2,
  .crossOpposite true 11 3,
  .crossOpposite true 13 0,
  .crossOpposite true 13 2,
  .crossOpposite true 13 3,
  .mixedFree true 3,
  .receiver true 3,
  .mixedFree true 5,
  .receiver true 5,
  .receiver true 6,
  .receiver true 12,
  .receiver true 14,
  .chosenLowerMixed false 3,
  .chosenLowerMixed true 6,
  .chosenLowerMixed true 9,
  .nonneg (.opposite true 0),
  .nonneg (.opposite true 1),
  .nonneg (.opposite true 2),
  .nonneg (.opposite true 4),
  .nonneg (.opposite true 7),
  .nonneg (.free true 1),
  .nonneg (.free true 2),
  .nonneg (.free true 4),
  .nonneg (.free true 7),
  .nonneg (.free true 8),
  .nonneg (.free true 14),
  .nonneg (.edge false 1 0),
  .nonneg (.edge false 2 1),
  .nonneg (.edge false 3 0),
  .nonneg (.edge false 3 1),
  .nonneg (.edge false 3 2),
  .nonneg (.edge false 4 2),
  .nonneg (.edge false 5 0),
  .nonneg (.edge false 5 1),
  .nonneg (.edge false 5 2),
  .nonneg (.edge false 6 0),
  .nonneg (.edge false 6 1),
  .nonneg (.edge false 6 2),
  .nonneg (.edge false 7 2),
  .nonneg (.edge false 8 3),
  .nonneg (.edge false 9 0),
  .nonneg (.edge false 9 3),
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
  .nonneg (.edge false 14 1),
  .nonneg (.edge false 14 2),
  .nonneg (.edge false 14 3),
  .nonneg (.edge false 15 1),
  .nonneg (.edge false 15 2),
  .nonneg (.edge false 15 3),
  .nonneg (.edge true 1 0),
  .nonneg (.edge true 2 1),
  .nonneg (.edge true 3 0),
  .nonneg (.edge true 3 1),
  .nonneg (.edge true 3 2),
  .nonneg (.edge true 4 2),
  .nonneg (.edge true 5 0),
  .nonneg (.edge true 5 1),
  .nonneg (.edge true 5 2),
  .nonneg (.edge true 6 0),
  .nonneg (.edge true 6 1),
  .nonneg (.edge true 6 2),
  .nonneg (.edge true 9 1),
  .nonneg (.edge true 9 2),
  .nonneg (.edge true 15 1),
  .nonneg (.edge true 15 2),
  .directionLower true,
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
  .nonneg (.mix 5 5 1),
  .nonneg (.mix 6 1 1),
  .nonneg (.mix 6 1 2),
  .nonneg (.mix 6 1 4),
  .nonneg (.mix 6 1 5),
  .nonneg (.mix 6 2 1),
  .nonneg (.mix 6 2 2),
  .nonneg (.mix 6 3 1),
  .nonneg (.mix 6 4 1),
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
  .chosenZero false 11,
  .chosenZero false 13,
  .chosenZero true 0,
  .chosenZero true 1,
  .chosenZero true 2,
  .chosenZero true 4,
  .chosenZero true 7,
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

end Q9DisconnectedEightReplay22
