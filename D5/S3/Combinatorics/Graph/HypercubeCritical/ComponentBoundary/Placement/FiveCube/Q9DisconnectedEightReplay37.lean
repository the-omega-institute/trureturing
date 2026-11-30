/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9DisconnectedEightReplay37
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact integer refutation for a disconnected eight-pure representative. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9IntegerProfileReplay
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9DisconnectedRowCatalogue

-- Generated from disconnected-exact.jsonl line 37 by generate.py.
-- Pure false masks [0, 1, 2, 4, 11] and pure true masks [7, 13, 14].
-- Row comments name the source and its explicit colour, mask and axis arguments.
-- Lean checks the annotations against the exact sparse rows and layout.

/-! Verified row and integer certificates for a transverse orbit representative. -/

set_option autoImplicit false

namespace Q9DisconnectedEightReplay37
open D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9IntegerProfileReplay

private def rows : List (Row 314) := [
  -- 0 matrix[0] lower · Q9ProfileRows.chosen_sum(false) [equality, right ≤ left]
  ⟨[(0, -1), (1, -1), (2, -1), (3, -1), (4, -1), (5, -1), (6, -1), (7, -1), (8, -1), (9, -1), (10, -1), (11, -1), (12, -1), (13, -1), (14, -1), (15, -1), (224, 3)], 0⟩,
  -- 1 matrix[1] lower · Q9ProfileRows.opposite_sum(false) [equality, right ≤ left]
  ⟨[(32, -1), (33, -1), (34, -1), (35, -1), (36, -1), (37, -1), (38, -1), (39, -1), (40, -1), (41, -1), (42, -1), (43, -1), (44, -1), (45, -1), (46, -1), (47, -1), (224, 3)], 0⟩,
  -- 2 matrix[2] lower · Q9ProfileRows.free_sum(false) [equality, right ≤ left]
  ⟨[(64, -1), (65, -1), (66, -1), (67, -1), (68, -1), (69, -1), (70, -1), (71, -1), (72, -1), (73, -1), (74, -1), (75, -1), (76, -1), (77, -1), (78, -1), (79, -1), (224, 5)], 0⟩,
  -- 3 matrix[5] upper · Q9ProfileRows.edge_sum(false, 2) [equality, left ≤ right]
  ⟨[(98, 1), (102, 1), (106, 1), (110, 1), (114, 1), (118, 1), (122, 1), (126, 1), (130, 1), (134, 1), (138, 1), (142, 1), (146, 1), (150, 1), (154, 1), (158, 1), (224, -1)], 0⟩,
  -- 4 matrix[6] upper · Q9ProfileRows.edge_sum(false, 3) [equality, left ≤ right]
  ⟨[(99, 1), (103, 1), (107, 1), (111, 1), (115, 1), (119, 1), (123, 1), (127, 1), (131, 1), (135, 1), (139, 1), (143, 1), (147, 1), (151, 1), (155, 1), (159, 1), (224, -1)], 0⟩,
  -- 5 matrix[7] upper · Q9ProfileRows.chosen_degree(false, 0) [equality, left ≤ right]
  ⟨[(0, 3), (64, -1), (96, -1), (97, -1), (98, -1), (99, -1)], 0⟩,
  -- 6 matrix[8] lower · Q9ProfileRows.opposite_degree(false, 0) [equality, right ≤ left]
  ⟨[(32, -3), (64, 1), (100, 1), (105, 1), (114, 1), (131, 1)], 0⟩,
  -- 7 matrix[22] upper · Q9ProfileRows.edge_target(false, 0, 3)
  ⟨[(40, -1), (99, 1)], 0⟩,
  -- 8 matrix[25] upper · Q9ProfileRows.chosen_degree(false, 1) [equality, left ≤ right]
  ⟨[(1, 3), (65, -1), (100, -1), (101, -1), (102, -1), (103, -1)], 0⟩,
  -- 9 matrix[26] lower · Q9ProfileRows.opposite_degree(false, 1) [equality, right ≤ left]
  ⟨[(33, -3), (65, 1), (96, 1), (109, 1), (118, 1), (135, 1)], 0⟩,
  -- 10 matrix[32] upper · Q9ProfileRows.edge_target(false, 1, 1)
  ⟨[(35, -1), (101, 1)], 0⟩,
  -- 11 matrix[36] upper · Q9ProfileRows.edge_target(false, 1, 2)
  ⟨[(37, -1), (102, 1)], 0⟩,
  -- 12 matrix[40] upper · Q9ProfileRows.edge_target(false, 1, 3)
  ⟨[(41, -1), (103, 1)], 0⟩,
  -- 13 matrix[43] upper · Q9ProfileRows.chosen_degree(false, 2) [equality, left ≤ right]
  ⟨[(2, 3), (66, -1), (104, -1), (105, -1), (106, -1), (107, -1)], 0⟩,
  -- 14 matrix[44] lower · Q9ProfileRows.opposite_degree(false, 2) [equality, right ≤ left]
  ⟨[(34, -3), (66, 1), (97, 1), (108, 1), (122, 1), (139, 1)], 0⟩,
  -- 15 matrix[46] upper · Q9ProfileRows.edge_target(false, 2, 0)
  ⟨[(35, -1), (104, 1)], 0⟩,
  -- 16 matrix[54] upper · Q9ProfileRows.edge_target(false, 2, 2)
  ⟨[(38, -1), (106, 1)], 0⟩,
  -- 17 matrix[58] upper · Q9ProfileRows.edge_target(false, 2, 3)
  ⟨[(42, -1), (107, 1)], 0⟩,
  -- 18 matrix[61] lower · Q9ProfileRows.chosen_degree(false, 3) [equality, right ≤ left]
  ⟨[(3, -3), (67, 1), (108, 1), (109, 1), (110, 1), (111, 1)], 0⟩,
  -- 19 matrix[61] upper · Q9ProfileRows.chosen_degree(false, 3) [equality, left ≤ right]
  ⟨[(3, 3), (67, -1), (108, -1), (109, -1), (110, -1), (111, -1)], 0⟩,
  -- 20 matrix[62] lower · Q9ProfileRows.opposite_degree(false, 3) [equality, right ≤ left]
  ⟨[(35, -3), (67, 1), (101, 1), (104, 1), (126, 1), (143, 1)], 0⟩,
  -- 21 matrix[62] upper · Q9ProfileRows.opposite_degree(false, 3) [equality, left ≤ right]
  ⟨[(35, 3), (67, -1), (101, -1), (104, -1), (126, -1), (143, -1)], 0⟩,
  -- 22 matrix[71] upper · Q9ProfileRows.edge_source(false, 3, 2)
  ⟨[(3, -1), (110, 1)], 0⟩,
  -- 23 matrix[79] upper · Q9ProfileRows.chosen_degree(false, 4) [equality, left ≤ right]
  ⟨[(4, 3), (68, -1), (112, -1), (113, -1), (114, -1), (115, -1)], 0⟩,
  -- 24 matrix[80] lower · Q9ProfileRows.opposite_degree(false, 4) [equality, right ≤ left]
  ⟨[(36, -3), (68, 1), (98, 1), (116, 1), (121, 1), (147, 1)], 0⟩,
  -- 25 matrix[82] upper · Q9ProfileRows.edge_target(false, 4, 0)
  ⟨[(37, -1), (112, 1)], 0⟩,
  -- 26 matrix[86] upper · Q9ProfileRows.edge_target(false, 4, 1)
  ⟨[(38, -1), (113, 1)], 0⟩,
  -- 27 matrix[94] upper · Q9ProfileRows.edge_target(false, 4, 3)
  ⟨[(44, -1), (115, 1)], 0⟩,
  -- 28 matrix[97] lower · Q9ProfileRows.chosen_degree(false, 5) [equality, right ≤ left]
  ⟨[(5, -3), (69, 1), (116, 1), (117, 1), (118, 1), (119, 1)], 0⟩,
  -- 29 matrix[97] upper · Q9ProfileRows.chosen_degree(false, 5) [equality, left ≤ right]
  ⟨[(5, 3), (69, -1), (116, -1), (117, -1), (118, -1), (119, -1)], 0⟩,
  -- 30 matrix[98] lower · Q9ProfileRows.opposite_degree(false, 5) [equality, right ≤ left]
  ⟨[(37, -3), (69, 1), (102, 1), (112, 1), (125, 1), (151, 1)], 0⟩,
  -- 31 matrix[98] upper · Q9ProfileRows.opposite_degree(false, 5) [equality, left ≤ right]
  ⟨[(37, 3), (69, -1), (102, -1), (112, -1), (125, -1), (151, -1)], 0⟩,
  -- 32 matrix[104] upper · Q9ProfileRows.edge_target(false, 5, 1)
  ⟨[(39, -1), (117, 1)], 0⟩,
  -- 33 matrix[115] lower · Q9ProfileRows.chosen_degree(false, 6) [equality, right ≤ left]
  ⟨[(6, -3), (70, 1), (120, 1), (121, 1), (122, 1), (123, 1)], 0⟩,
  -- 34 matrix[115] upper · Q9ProfileRows.chosen_degree(false, 6) [equality, left ≤ right]
  ⟨[(6, 3), (70, -1), (120, -1), (121, -1), (122, -1), (123, -1)], 0⟩,
  -- 35 matrix[116] lower · Q9ProfileRows.opposite_degree(false, 6) [equality, right ≤ left]
  ⟨[(38, -3), (70, 1), (106, 1), (113, 1), (124, 1), (155, 1)], 0⟩,
  -- 36 matrix[116] upper · Q9ProfileRows.opposite_degree(false, 6) [equality, left ≤ right]
  ⟨[(38, 3), (70, -1), (106, -1), (113, -1), (124, -1), (155, -1)], 0⟩,
  -- 37 matrix[118] upper · Q9ProfileRows.edge_target(false, 6, 0)
  ⟨[(39, -1), (120, 1)], 0⟩,
  -- 38 matrix[133] lower · Q9ProfileRows.chosen_degree(false, 7) [equality, right ≤ left]
  ⟨[(7, -3), (71, 1), (124, 1), (125, 1), (126, 1), (127, 1)], 0⟩,
  -- 39 matrix[134] lower · Q9ProfileRows.opposite_degree(false, 7) [equality, right ≤ left]
  ⟨[(39, -3), (71, 1), (110, 1), (117, 1), (120, 1), (159, 1)], 0⟩,
  -- 40 matrix[134] upper · Q9ProfileRows.opposite_degree(false, 7) [equality, left ≤ right]
  ⟨[(39, 3), (71, -1), (110, -1), (117, -1), (120, -1), (159, -1)], 0⟩,
  -- 41 matrix[147] upper · Q9ProfileRows.edge_source(false, 7, 3)
  ⟨[(7, -1), (127, 1)], 0⟩,
  -- 42 matrix[152] upper · Q9ProfileRows.opposite_degree(false, 8) [equality, left ≤ right]
  ⟨[(40, 3), (72, -1), (99, -1), (132, -1), (137, -1), (146, -1)], 0⟩,
  -- 43 matrix[169] lower · Q9ProfileRows.chosen_degree(false, 9) [equality, right ≤ left]
  ⟨[(9, -3), (73, 1), (132, 1), (133, 1), (134, 1), (135, 1)], 0⟩,
  -- 44 matrix[187] lower · Q9ProfileRows.chosen_degree(false, 10) [equality, right ≤ left]
  ⟨[(10, -3), (74, 1), (136, 1), (137, 1), (138, 1), (139, 1)], 0⟩,
  -- 45 matrix[206] lower · Q9ProfileRows.opposite_degree(false, 11) [equality, right ≤ left]
  ⟨[(43, -3), (75, 1), (111, 1), (133, 1), (136, 1), (158, 1)], 0⟩,
  -- 46 matrix[206] upper · Q9ProfileRows.opposite_degree(false, 11) [equality, left ≤ right]
  ⟨[(43, 3), (75, -1), (111, -1), (133, -1), (136, -1), (158, -1)], 0⟩,
  -- 47 matrix[216] upper · Q9ProfileRows.edge_target(false, 11, 2)
  ⟨[(47, -1), (142, 1)], 0⟩,
  -- 48 matrix[223] lower · Q9ProfileRows.chosen_degree(false, 12) [equality, right ≤ left]
  ⟨[(12, -3), (76, 1), (144, 1), (145, 1), (146, 1), (147, 1)], 0⟩,
  -- 49 matrix[224] upper · Q9ProfileRows.opposite_degree(false, 12) [equality, left ≤ right]
  ⟨[(44, 3), (76, -1), (115, -1), (130, -1), (148, -1), (153, -1)], 0⟩,
  -- 50 matrix[241] lower · Q9ProfileRows.chosen_degree(false, 13) [equality, right ≤ left]
  ⟨[(13, -3), (77, 1), (148, 1), (149, 1), (150, 1), (151, 1)], 0⟩,
  -- 51 matrix[242] upper · Q9ProfileRows.opposite_degree(false, 13) [equality, left ≤ right]
  ⟨[(45, 3), (77, -1), (119, -1), (134, -1), (144, -1), (157, -1)], 0⟩,
  -- 52 matrix[247] upper · Q9ProfileRows.edge_source(false, 13, 1)
  ⟨[(13, -1), (149, 1)], 0⟩,
  -- 53 matrix[259] lower · Q9ProfileRows.chosen_degree(false, 14) [equality, right ≤ left]
  ⟨[(14, -3), (78, 1), (152, 1), (153, 1), (154, 1), (155, 1)], 0⟩,
  -- 54 matrix[260] upper · Q9ProfileRows.opposite_degree(false, 14) [equality, left ≤ right]
  ⟨[(46, 3), (78, -1), (123, -1), (138, -1), (145, -1), (156, -1)], 0⟩,
  -- 55 matrix[261] upper · Q9ProfileRows.edge_source(false, 14, 0)
  ⟨[(14, -1), (152, 1)], 0⟩,
  -- 56 matrix[277] lower · Q9ProfileRows.chosen_degree(false, 15) [equality, right ≤ left]
  ⟨[(15, -3), (79, 1), (156, 1), (157, 1), (158, 1), (159, 1)], 0⟩,
  -- 57 matrix[277] upper · Q9ProfileRows.chosen_degree(false, 15) [equality, left ≤ right]
  ⟨[(15, 3), (79, -1), (156, -1), (157, -1), (158, -1), (159, -1)], 0⟩,
  -- 58 matrix[278] upper · Q9ProfileRows.opposite_degree(false, 15) [equality, left ≤ right]
  ⟨[(47, 3), (79, -1), (127, -1), (142, -1), (149, -1), (152, -1)], 0⟩,
  -- 59 matrix[280] upper · Q9ProfileRows.edge_target(false, 15, 0)
  ⟨[(46, -1), (156, 1)], 0⟩,
  -- 60 matrix[284] upper · Q9ProfileRows.edge_target(false, 15, 1)
  ⟨[(45, -1), (157, 1)], 0⟩,
  -- 61 matrix[295] lower · Q9ProfileRows.chosen_sum(true) [equality, right ≤ left]
  ⟨[(16, -1), (17, -1), (18, -1), (19, -1), (20, -1), (21, -1), (22, -1), (23, -1), (24, -1), (25, -1), (26, -1), (27, -1), (28, -1), (29, -1), (30, -1), (31, -1), (225, 3)], 0⟩,
  -- 62 matrix[296] lower · Q9ProfileRows.opposite_sum(true) [equality, right ≤ left]
  ⟨[(48, -1), (49, -1), (50, -1), (51, -1), (52, -1), (53, -1), (54, -1), (55, -1), (56, -1), (57, -1), (58, -1), (59, -1), (60, -1), (61, -1), (62, -1), (63, -1), (225, 3)], 0⟩,
  -- 63 matrix[297] upper · Q9ProfileRows.free_sum(true) [equality, left ≤ right]
  ⟨[(80, 1), (81, 1), (82, 1), (83, 1), (84, 1), (85, 1), (86, 1), (87, 1), (88, 1), (89, 1), (90, 1), (91, 1), (92, 1), (93, 1), (94, 1), (95, 1), (225, -5)], 0⟩,
  -- 64 matrix[298] lower · Q9ProfileRows.edge_sum(true, 0) [equality, right ≤ left]
  ⟨[(160, -1), (164, -1), (168, -1), (172, -1), (176, -1), (180, -1), (184, -1), (188, -1), (192, -1), (196, -1), (200, -1), (204, -1), (208, -1), (212, -1), (216, -1), (220, -1), (225, 1)], 0⟩,
  -- 65 matrix[299] lower · Q9ProfileRows.edge_sum(true, 1) [equality, right ≤ left]
  ⟨[(161, -1), (165, -1), (169, -1), (173, -1), (177, -1), (181, -1), (185, -1), (189, -1), (193, -1), (197, -1), (201, -1), (205, -1), (209, -1), (213, -1), (217, -1), (221, -1), (225, 1)], 0⟩,
  -- 66 matrix[300] lower · Q9ProfileRows.edge_sum(true, 2) [equality, right ≤ left]
  ⟨[(162, -1), (166, -1), (170, -1), (174, -1), (178, -1), (182, -1), (186, -1), (190, -1), (194, -1), (198, -1), (202, -1), (206, -1), (210, -1), (214, -1), (218, -1), (222, -1), (225, 1)], 0⟩,
  -- 67 matrix[301] lower · Q9ProfileRows.edge_sum(true, 3) [equality, right ≤ left]
  ⟨[(163, -1), (167, -1), (171, -1), (175, -1), (179, -1), (183, -1), (187, -1), (191, -1), (195, -1), (199, -1), (203, -1), (207, -1), (211, -1), (215, -1), (219, -1), (223, -1), (225, 1)], 0⟩,
  -- 68 matrix[302] upper · Q9ProfileRows.chosen_degree(true, 0) [equality, left ≤ right]
  ⟨[(16, 3), (80, -1), (160, -1), (161, -1), (162, -1), (163, -1)], 0⟩,
  -- 69 matrix[305] upper · Q9ProfileRows.edge_target(true, 0, 0)
  ⟨[(49, -1), (160, 1)], 0⟩,
  -- 70 matrix[309] upper · Q9ProfileRows.edge_target(true, 0, 1)
  ⟨[(50, -1), (161, 1)], 0⟩,
  -- 71 matrix[313] upper · Q9ProfileRows.edge_target(true, 0, 2)
  ⟨[(52, -1), (162, 1)], 0⟩,
  -- 72 matrix[316] upper · Q9ProfileRows.edge_source(true, 0, 3)
  ⟨[(16, -1), (163, 1)], 0⟩,
  -- 73 matrix[320] lower · Q9ProfileRows.chosen_degree(true, 1) [equality, right ≤ left]
  ⟨[(17, -3), (81, 1), (164, 1), (165, 1), (166, 1), (167, 1)], 0⟩,
  -- 74 matrix[326] upper · Q9ProfileRows.edge_source(true, 1, 1)
  ⟨[(17, -1), (165, 1)], 0⟩,
  -- 75 matrix[330] upper · Q9ProfileRows.edge_source(true, 1, 2)
  ⟨[(17, -1), (166, 1)], 0⟩,
  -- 76 matrix[334] upper · Q9ProfileRows.edge_source(true, 1, 3)
  ⟨[(17, -1), (167, 1)], 0⟩,
  -- 77 matrix[338] lower · Q9ProfileRows.chosen_degree(true, 2) [equality, right ≤ left]
  ⟨[(18, -3), (82, 1), (168, 1), (169, 1), (170, 1), (171, 1)], 0⟩,
  -- 78 matrix[340] upper · Q9ProfileRows.edge_source(true, 2, 0)
  ⟨[(18, -1), (168, 1)], 0⟩,
  -- 79 matrix[348] upper · Q9ProfileRows.edge_source(true, 2, 2)
  ⟨[(18, -1), (170, 1)], 0⟩,
  -- 80 matrix[352] upper · Q9ProfileRows.edge_source(true, 2, 3)
  ⟨[(18, -1), (171, 1)], 0⟩,
  -- 81 matrix[356] lower · Q9ProfileRows.chosen_degree(true, 3) [equality, right ≤ left]
  ⟨[(19, -3), (83, 1), (172, 1), (173, 1), (174, 1), (175, 1)], 0⟩,
  -- 82 matrix[357] upper · Q9ProfileRows.opposite_degree(true, 3) [equality, left ≤ right]
  ⟨[(51, 3), (83, -1), (165, -1), (168, -1), (190, -1), (207, -1)], 0⟩,
  -- 83 matrix[359] upper · Q9ProfileRows.edge_target(true, 3, 0)
  ⟨[(50, -1), (172, 1)], 0⟩,
  -- 84 matrix[363] upper · Q9ProfileRows.edge_target(true, 3, 1)
  ⟨[(49, -1), (173, 1)], 0⟩,
  -- 85 matrix[366] upper · Q9ProfileRows.edge_source(true, 3, 2)
  ⟨[(19, -1), (174, 1)], 0⟩,
  -- 86 matrix[371] upper · Q9ProfileRows.edge_target(true, 3, 3)
  ⟨[(59, -1), (175, 1)], 0⟩,
  -- 87 matrix[374] lower · Q9ProfileRows.chosen_degree(true, 4) [equality, right ≤ left]
  ⟨[(20, -3), (84, 1), (176, 1), (177, 1), (178, 1), (179, 1)], 0⟩,
  -- 88 matrix[375] lower · Q9ProfileRows.opposite_degree(true, 4) [equality, right ≤ left]
  ⟨[(52, -3), (84, 1), (162, 1), (180, 1), (185, 1), (211, 1)], 0⟩,
  -- 89 matrix[380] upper · Q9ProfileRows.edge_source(true, 4, 1)
  ⟨[(20, -1), (177, 1)], 0⟩,
  -- 90 matrix[385] upper · Q9ProfileRows.edge_target(true, 4, 2)
  ⟨[(48, -1), (178, 1)], 0⟩,
  -- 91 matrix[388] upper · Q9ProfileRows.edge_source(true, 4, 3)
  ⟨[(20, -1), (179, 1)], 0⟩,
  -- 92 matrix[392] lower · Q9ProfileRows.chosen_degree(true, 5) [equality, right ≤ left]
  ⟨[(21, -3), (85, 1), (180, 1), (181, 1), (182, 1), (183, 1)], 0⟩,
  -- 93 matrix[392] upper · Q9ProfileRows.chosen_degree(true, 5) [equality, left ≤ right]
  ⟨[(21, 3), (85, -1), (180, -1), (181, -1), (182, -1), (183, -1)], 0⟩,
  -- 94 matrix[393] upper · Q9ProfileRows.opposite_degree(true, 5) [equality, left ≤ right]
  ⟨[(53, 3), (85, -1), (166, -1), (176, -1), (189, -1), (215, -1)], 0⟩,
  -- 95 matrix[395] upper · Q9ProfileRows.edge_target(true, 5, 0)
  ⟨[(52, -1), (180, 1)], 0⟩,
  -- 96 matrix[403] upper · Q9ProfileRows.edge_target(true, 5, 2)
  ⟨[(49, -1), (182, 1)], 0⟩,
  -- 97 matrix[406] upper · Q9ProfileRows.edge_source(true, 5, 3)
  ⟨[(21, -1), (183, 1)], 0⟩,
  -- 98 matrix[410] lower · Q9ProfileRows.chosen_degree(true, 6) [equality, right ≤ left]
  ⟨[(22, -3), (86, 1), (184, 1), (185, 1), (186, 1), (187, 1)], 0⟩,
  -- 99 matrix[410] upper · Q9ProfileRows.chosen_degree(true, 6) [equality, left ≤ right]
  ⟨[(22, 3), (86, -1), (184, -1), (185, -1), (186, -1), (187, -1)], 0⟩,
  -- 100 matrix[411] upper · Q9ProfileRows.opposite_degree(true, 6) [equality, left ≤ right]
  ⟨[(54, 3), (86, -1), (170, -1), (177, -1), (188, -1), (219, -1)], 0⟩,
  -- 101 matrix[417] upper · Q9ProfileRows.edge_target(true, 6, 1)
  ⟨[(52, -1), (185, 1)], 0⟩,
  -- 102 matrix[421] upper · Q9ProfileRows.edge_target(true, 6, 2)
  ⟨[(50, -1), (186, 1)], 0⟩,
  -- 103 matrix[424] upper · Q9ProfileRows.edge_source(true, 6, 3)
  ⟨[(22, -1), (187, 1)], 0⟩,
  -- 104 matrix[428] lower · Q9ProfileRows.chosen_degree(true, 7) [equality, right ≤ left]
  ⟨[(23, -3), (87, 1), (188, 1), (189, 1), (190, 1), (191, 1)], 0⟩,
  -- 105 matrix[428] upper · Q9ProfileRows.chosen_degree(true, 7) [equality, left ≤ right]
  ⟨[(23, 3), (87, -1), (188, -1), (189, -1), (190, -1), (191, -1)], 0⟩,
  -- 106 matrix[429] lower · Q9ProfileRows.opposite_degree(true, 7) [equality, right ≤ left]
  ⟨[(55, -3), (87, 1), (174, 1), (181, 1), (184, 1), (223, 1)], 0⟩,
  -- 107 matrix[429] upper · Q9ProfileRows.opposite_degree(true, 7) [equality, left ≤ right]
  ⟨[(55, 3), (87, -1), (174, -1), (181, -1), (184, -1), (223, -1)], 0⟩,
  -- 108 matrix[431] upper · Q9ProfileRows.edge_target(true, 7, 0)
  ⟨[(54, -1), (188, 1)], 0⟩,
  -- 109 matrix[435] upper · Q9ProfileRows.edge_target(true, 7, 1)
  ⟨[(53, -1), (189, 1)], 0⟩,
  -- 110 matrix[439] upper · Q9ProfileRows.edge_target(true, 7, 2)
  ⟨[(51, -1), (190, 1)], 0⟩,
  -- 111 matrix[443] upper · Q9ProfileRows.edge_target(true, 7, 3)
  ⟨[(63, -1), (191, 1)], 0⟩,
  -- 112 matrix[446] lower · Q9ProfileRows.chosen_degree(true, 8) [equality, right ≤ left]
  ⟨[(24, -3), (88, 1), (192, 1), (193, 1), (194, 1), (195, 1)], 0⟩,
  -- 113 matrix[447] upper · Q9ProfileRows.opposite_degree(true, 8) [equality, left ≤ right]
  ⟨[(56, 3), (88, -1), (163, -1), (196, -1), (201, -1), (210, -1)], 0⟩,
  -- 114 matrix[448] upper · Q9ProfileRows.edge_source(true, 8, 0)
  ⟨[(24, -1), (192, 1)], 0⟩,
  -- 115 matrix[452] upper · Q9ProfileRows.edge_source(true, 8, 1)
  ⟨[(24, -1), (193, 1)], 0⟩,
  -- 116 matrix[456] upper · Q9ProfileRows.edge_source(true, 8, 2)
  ⟨[(24, -1), (194, 1)], 0⟩,
  -- 117 matrix[461] upper · Q9ProfileRows.edge_target(true, 8, 3)
  ⟨[(48, -1), (195, 1)], 0⟩,
  -- 118 matrix[464] lower · Q9ProfileRows.chosen_degree(true, 9) [equality, right ≤ left]
  ⟨[(25, -3), (89, 1), (196, 1), (197, 1), (198, 1), (199, 1)], 0⟩,
  -- 119 matrix[465] upper · Q9ProfileRows.opposite_degree(true, 9) [equality, left ≤ right]
  ⟨[(57, 3), (89, -1), (167, -1), (192, -1), (205, -1), (214, -1)], 0⟩,
  -- 120 matrix[471] upper · Q9ProfileRows.edge_target(true, 9, 1)
  ⟨[(59, -1), (197, 1)], 0⟩,
  -- 121 matrix[474] upper · Q9ProfileRows.edge_source(true, 9, 2)
  ⟨[(25, -1), (198, 1)], 0⟩,
  -- 122 matrix[479] upper · Q9ProfileRows.edge_target(true, 9, 3)
  ⟨[(49, -1), (199, 1)], 0⟩,
  -- 123 matrix[482] lower · Q9ProfileRows.chosen_degree(true, 10) [equality, right ≤ left]
  ⟨[(26, -3), (90, 1), (200, 1), (201, 1), (202, 1), (203, 1)], 0⟩,
  -- 124 matrix[483] upper · Q9ProfileRows.opposite_degree(true, 10) [equality, left ≤ right]
  ⟨[(58, 3), (90, -1), (171, -1), (193, -1), (204, -1), (218, -1)], 0⟩,
  -- 125 matrix[489] upper · Q9ProfileRows.edge_target(true, 10, 1)
  ⟨[(56, -1), (201, 1)], 0⟩,
  -- 126 matrix[492] upper · Q9ProfileRows.edge_source(true, 10, 2)
  ⟨[(26, -1), (202, 1)], 0⟩,
  -- 127 matrix[497] upper · Q9ProfileRows.edge_target(true, 10, 3)
  ⟨[(50, -1), (203, 1)], 0⟩,
  -- 128 matrix[500] lower · Q9ProfileRows.chosen_degree(true, 11) [equality, right ≤ left]
  ⟨[(27, -3), (91, 1), (204, 1), (205, 1), (206, 1), (207, 1)], 0⟩,
  -- 129 matrix[501] upper · Q9ProfileRows.opposite_degree(true, 11) [equality, left ≤ right]
  ⟨[(59, 3), (91, -1), (175, -1), (197, -1), (200, -1), (222, -1)], 0⟩,
  -- 130 matrix[502] upper · Q9ProfileRows.edge_source(true, 11, 0)
  ⟨[(27, -1), (204, 1)], 0⟩,
  -- 131 matrix[506] upper · Q9ProfileRows.edge_source(true, 11, 1)
  ⟨[(27, -1), (205, 1)], 0⟩,
  -- 132 matrix[510] upper · Q9ProfileRows.edge_source(true, 11, 2)
  ⟨[(27, -1), (206, 1)], 0⟩,
  -- 133 matrix[514] upper · Q9ProfileRows.edge_source(true, 11, 3)
  ⟨[(27, -1), (207, 1)], 0⟩,
  -- 134 matrix[518] upper · Q9ProfileRows.chosen_degree(true, 12) [equality, left ≤ right]
  ⟨[(28, 3), (92, -1), (208, -1), (209, -1), (210, -1), (211, -1)], 0⟩,
  -- 135 matrix[519] lower · Q9ProfileRows.opposite_degree(true, 12) [equality, right ≤ left]
  ⟨[(60, -3), (92, 1), (179, 1), (194, 1), (212, 1), (217, 1)], 0⟩,
  -- 136 matrix[519] upper · Q9ProfileRows.opposite_degree(true, 12) [equality, left ≤ right]
  ⟨[(60, 3), (92, -1), (179, -1), (194, -1), (212, -1), (217, -1)], 0⟩,
  -- 137 matrix[529] upper · Q9ProfileRows.edge_target(true, 12, 2)
  ⟨[(56, -1), (210, 1)], 0⟩,
  -- 138 matrix[533] upper · Q9ProfileRows.edge_target(true, 12, 3)
  ⟨[(52, -1), (211, 1)], 0⟩,
  -- 139 matrix[536] upper · Q9ProfileRows.chosen_degree(true, 13) [equality, left ≤ right]
  ⟨[(29, 3), (93, -1), (212, -1), (213, -1), (214, -1), (215, -1)], 0⟩,
  -- 140 matrix[537] lower · Q9ProfileRows.opposite_degree(true, 13) [equality, right ≤ left]
  ⟨[(61, -3), (93, 1), (183, 1), (198, 1), (208, 1), (221, 1)], 0⟩,
  -- 141 matrix[539] upper · Q9ProfileRows.edge_target(true, 13, 0)
  ⟨[(60, -1), (212, 1)], 0⟩,
  -- 142 matrix[543] upper · Q9ProfileRows.edge_target(true, 13, 1)
  ⟨[(63, -1), (213, 1)], 0⟩,
  -- 143 matrix[547] upper · Q9ProfileRows.edge_target(true, 13, 2)
  ⟨[(57, -1), (214, 1)], 0⟩,
  -- 144 matrix[551] upper · Q9ProfileRows.edge_target(true, 13, 3)
  ⟨[(53, -1), (215, 1)], 0⟩,
  -- 145 matrix[554] upper · Q9ProfileRows.chosen_degree(true, 14) [equality, left ≤ right]
  ⟨[(30, 3), (94, -1), (216, -1), (217, -1), (218, -1), (219, -1)], 0⟩,
  -- 146 matrix[555] lower · Q9ProfileRows.opposite_degree(true, 14) [equality, right ≤ left]
  ⟨[(62, -3), (94, 1), (187, 1), (202, 1), (209, 1), (220, 1)], 0⟩,
  -- 147 matrix[561] upper · Q9ProfileRows.edge_target(true, 14, 1)
  ⟨[(60, -1), (217, 1)], 0⟩,
  -- 148 matrix[565] upper · Q9ProfileRows.edge_target(true, 14, 2)
  ⟨[(58, -1), (218, 1)], 0⟩,
  -- 149 matrix[569] upper · Q9ProfileRows.edge_target(true, 14, 3)
  ⟨[(54, -1), (219, 1)], 0⟩,
  -- 150 matrix[572] upper · Q9ProfileRows.chosen_degree(true, 15) [equality, left ≤ right]
  ⟨[(31, 3), (95, -1), (220, -1), (221, -1), (222, -1), (223, -1)], 0⟩,
  -- 151 matrix[573] lower · Q9ProfileRows.opposite_degree(true, 15) [equality, right ≤ left]
  ⟨[(63, -3), (95, 1), (191, 1), (206, 1), (213, 1), (216, 1)], 0⟩,
  -- 152 matrix[574] upper · Q9ProfileRows.edge_source(true, 15, 0)
  ⟨[(31, -1), (220, 1)], 0⟩,
  -- 153 matrix[578] upper · Q9ProfileRows.edge_source(true, 15, 1)
  ⟨[(31, -1), (221, 1)], 0⟩,
  -- 154 matrix[583] upper · Q9ProfileRows.edge_target(true, 15, 2)
  ⟨[(59, -1), (222, 1)], 0⟩,
  -- 155 matrix[586] upper · Q9ProfileRows.edge_source(true, 15, 3)
  ⟨[(31, -1), (223, 1)], 0⟩,
  -- 156 matrix[590] lower · Q9ProfileRows.direction_sum() [equality, right ≤ left]
  ⟨[(224, -1), (225, -1)], -43⟩,
  -- 157 matrix[591] upper · Q9ProfileRows.total_cap(0)
  ⟨[(0, 1), (16, 1), (32, 1), (48, 1)], 17⟩,
  -- 158 matrix[592] upper · Q9ProfileRows.exposed_joint_cap(false, 0)
  ⟨[(0, 2), (16, 2), (32, 1), (48, 1)], 29⟩,
  -- 159 matrix[594] upper · Q9ProfileRows.total_cap(1)
  ⟨[(1, 1), (17, 1), (33, 1), (49, 1)], 17⟩,
  -- 160 matrix[597] upper · Q9ProfileRows.total_cap(2)
  ⟨[(2, 1), (18, 1), (34, 1), (50, 1)], 17⟩,
  -- 161 matrix[601] upper · Q9ProfileRows.mixed_one_hot(3) [equality, left ≤ right]
  ⟨[(226, 1), (227, 1), (228, 1), (229, 1), (230, 1), (231, 1), (232, 1), (233, 1), (234, 1), (235, 1)], 1⟩,
  -- 162 matrix[602] upper · Q9ProfileRows.mixed_chosen(false, 3) [equality, left ≤ right]
  ⟨[(3, 1), (226, -1), (227, -1), (228, -1), (229, -1), (230, -1), (231, -2), (232, -2), (233, -3), (234, -4), (235, -5)], 0⟩,
  -- 163 matrix[603] upper · Q9ProfileRows.mixed_chosen(true, 3) [equality, left ≤ right]
  ⟨[(19, 1), (226, -1), (227, -2), (228, -3), (229, -4), (230, -5), (231, -1), (232, -2), (233, -1), (234, -1), (235, -1)], 0⟩,
  -- 164 matrix[604] upper · Q9ProfileRows.mixed_opposite_cap(3)
  ⟨[(35, 1), (51, 1), (226, -15), (227, -14), (228, -13), (229, -11), (230, -9), (231, -14), (232, -13), (233, -13), (234, -11), (235, -9)], 0⟩,
  -- 165 matrix[605] upper · Q9ProfileRows.total_cap(4)
  ⟨[(4, 1), (20, 1), (36, 1), (52, 1)], 17⟩,
  -- 166 matrix[609] upper · Q9ProfileRows.mixed_one_hot(5) [equality, left ≤ right]
  ⟨[(236, 1), (237, 1), (238, 1), (239, 1), (240, 1), (241, 1), (242, 1), (243, 1), (244, 1), (245, 1)], 1⟩,
  -- 167 matrix[610] upper · Q9ProfileRows.mixed_chosen(false, 5) [equality, left ≤ right]
  ⟨[(5, 1), (236, -1), (237, -1), (238, -1), (239, -1), (240, -1), (241, -2), (242, -2), (243, -3), (244, -4), (245, -5)], 0⟩,
  -- 168 matrix[611] upper · Q9ProfileRows.mixed_chosen(true, 5) [equality, left ≤ right]
  ⟨[(21, 1), (236, -1), (237, -2), (238, -3), (239, -4), (240, -5), (241, -1), (242, -2), (243, -1), (244, -1), (245, -1)], 0⟩,
  -- 169 matrix[612] upper · Q9ProfileRows.mixed_opposite_cap(5)
  ⟨[(37, 1), (53, 1), (236, -15), (237, -14), (238, -13), (239, -11), (240, -9), (241, -14), (242, -13), (243, -13), (244, -11), (245, -9)], 0⟩,
  -- 170 matrix[614] upper · Q9ProfileRows.mixed_one_hot(6) [equality, left ≤ right]
  ⟨[(246, 1), (247, 1), (248, 1), (249, 1), (250, 1), (251, 1), (252, 1), (253, 1), (254, 1), (255, 1)], 1⟩,
  -- 171 matrix[615] upper · Q9ProfileRows.mixed_chosen(false, 6) [equality, left ≤ right]
  ⟨[(6, 1), (246, -1), (247, -1), (248, -1), (249, -1), (250, -1), (251, -2), (252, -2), (253, -3), (254, -4), (255, -5)], 0⟩,
  -- 172 matrix[616] upper · Q9ProfileRows.mixed_chosen(true, 6) [equality, left ≤ right]
  ⟨[(22, 1), (246, -1), (247, -2), (248, -3), (249, -4), (250, -5), (251, -1), (252, -2), (253, -1), (254, -1), (255, -1)], 0⟩,
  -- 173 matrix[617] upper · Q9ProfileRows.mixed_opposite_cap(6)
  ⟨[(38, 1), (54, 1), (246, -15), (247, -14), (248, -13), (249, -11), (250, -9), (251, -14), (252, -13), (253, -13), (254, -11), (255, -9)], 0⟩,
  -- 174 matrix[618] upper · Q9ProfileRows.total_cap(7)
  ⟨[(7, 1), (23, 1), (39, 1), (55, 1)], 17⟩,
  -- 175 matrix[619] upper · Q9ProfileRows.exposed_joint_cap(true, 7)
  ⟨[(7, 2), (23, 2), (39, 1), (55, 1)], 29⟩,
  -- 176 matrix[622] upper · Q9ProfileRows.mixed_one_hot(8) [equality, left ≤ right]
  ⟨[(256, 1), (257, 1), (258, 1), (259, 1), (260, 1), (261, 1), (262, 1), (263, 1), (264, 1), (265, 1)], 1⟩,
  -- 177 matrix[623] upper · Q9ProfileRows.mixed_chosen(false, 8) [equality, left ≤ right]
  ⟨[(8, 1), (256, -1), (257, -1), (258, -1), (259, -1), (260, -1), (261, -2), (262, -2), (263, -3), (264, -4), (265, -5)], 0⟩,
  -- 178 matrix[624] upper · Q9ProfileRows.mixed_chosen(true, 8) [equality, left ≤ right]
  ⟨[(24, 1), (256, -1), (257, -2), (258, -3), (259, -4), (260, -5), (261, -1), (262, -2), (263, -1), (264, -1), (265, -1)], 0⟩,
  -- 179 matrix[625] upper · Q9ProfileRows.mixed_opposite_cap(8)
  ⟨[(40, 1), (56, 1), (256, -15), (257, -14), (258, -13), (259, -11), (260, -9), (261, -14), (262, -13), (263, -13), (264, -11), (265, -9)], 0⟩,
  -- 180 matrix[627] upper · Q9ProfileRows.mixed_one_hot(9) [equality, left ≤ right]
  ⟨[(266, 1), (267, 1), (268, 1), (269, 1), (270, 1), (271, 1), (272, 1), (273, 1), (274, 1), (275, 1)], 1⟩,
  -- 181 matrix[628] upper · Q9ProfileRows.mixed_chosen(false, 9) [equality, left ≤ right]
  ⟨[(9, 1), (266, -1), (267, -1), (268, -1), (269, -1), (270, -1), (271, -2), (272, -2), (273, -3), (274, -4), (275, -5)], 0⟩,
  -- 182 matrix[629] upper · Q9ProfileRows.mixed_chosen(true, 9) [equality, left ≤ right]
  ⟨[(25, 1), (266, -1), (267, -2), (268, -3), (269, -4), (270, -5), (271, -1), (272, -2), (273, -1), (274, -1), (275, -1)], 0⟩,
  -- 183 matrix[630] upper · Q9ProfileRows.mixed_opposite_cap(9)
  ⟨[(41, 1), (57, 1), (266, -15), (267, -14), (268, -13), (269, -11), (270, -9), (271, -14), (272, -13), (273, -13), (274, -11), (275, -9)], 0⟩,
  -- 184 matrix[632] upper · Q9ProfileRows.mixed_one_hot(10) [equality, left ≤ right]
  ⟨[(276, 1), (277, 1), (278, 1), (279, 1), (280, 1), (281, 1), (282, 1), (283, 1), (284, 1), (285, 1)], 1⟩,
  -- 185 matrix[633] upper · Q9ProfileRows.mixed_chosen(false, 10) [equality, left ≤ right]
  ⟨[(10, 1), (276, -1), (277, -1), (278, -1), (279, -1), (280, -1), (281, -2), (282, -2), (283, -3), (284, -4), (285, -5)], 0⟩,
  -- 186 matrix[634] upper · Q9ProfileRows.mixed_chosen(true, 10) [equality, left ≤ right]
  ⟨[(26, 1), (276, -1), (277, -2), (278, -3), (279, -4), (280, -5), (281, -1), (282, -2), (283, -1), (284, -1), (285, -1)], 0⟩,
  -- 187 matrix[635] upper · Q9ProfileRows.mixed_opposite_cap(10)
  ⟨[(42, 1), (58, 1), (276, -15), (277, -14), (278, -13), (279, -11), (280, -9), (281, -14), (282, -13), (283, -13), (284, -11), (285, -9)], 0⟩,
  -- 188 matrix[636] upper · Q9ProfileRows.total_cap(11)
  ⟨[(11, 1), (27, 1), (43, 1), (59, 1)], 17⟩,
  -- 189 matrix[637] upper · Q9ProfileRows.exposed_joint_cap(false, 11)
  ⟨[(11, 2), (27, 2), (43, 1), (59, 1)], 29⟩,
  -- 190 matrix[640] upper · Q9ProfileRows.mixed_one_hot(12) [equality, left ≤ right]
  ⟨[(286, 1), (287, 1), (288, 1), (289, 1), (290, 1), (291, 1), (292, 1), (293, 1), (294, 1), (295, 1)], 1⟩,
  -- 191 matrix[641] upper · Q9ProfileRows.mixed_chosen(false, 12) [equality, left ≤ right]
  ⟨[(12, 1), (286, -1), (287, -1), (288, -1), (289, -1), (290, -1), (291, -2), (292, -2), (293, -3), (294, -4), (295, -5)], 0⟩,
  -- 192 matrix[642] upper · Q9ProfileRows.mixed_chosen(true, 12) [equality, left ≤ right]
  ⟨[(28, 1), (286, -1), (287, -2), (288, -3), (289, -4), (290, -5), (291, -1), (292, -2), (293, -1), (294, -1), (295, -1)], 0⟩,
  -- 193 matrix[643] upper · Q9ProfileRows.mixed_opposite_cap(12)
  ⟨[(44, 1), (60, 1), (286, -15), (287, -14), (288, -13), (289, -11), (290, -9), (291, -14), (292, -13), (293, -13), (294, -11), (295, -9)], 0⟩,
  -- 194 matrix[644] upper · Q9ProfileRows.total_cap(13)
  ⟨[(13, 1), (29, 1), (45, 1), (61, 1)], 17⟩,
  -- 195 matrix[645] upper · Q9ProfileRows.exposed_joint_cap(true, 13)
  ⟨[(13, 2), (29, 2), (45, 1), (61, 1)], 29⟩,
  -- 196 matrix[647] upper · Q9ProfileRows.total_cap(14)
  ⟨[(14, 1), (30, 1), (46, 1), (62, 1)], 17⟩,
  -- 197 matrix[651] upper · Q9ProfileRows.mixed_one_hot(15) [equality, left ≤ right]
  ⟨[(296, 1), (297, 1), (298, 1), (299, 1), (300, 1), (301, 1), (302, 1), (303, 1), (304, 1), (305, 1)], 1⟩,
  -- 198 matrix[652] upper · Q9ProfileRows.mixed_chosen(false, 15) [equality, left ≤ right]
  ⟨[(15, 1), (296, -1), (297, -1), (298, -1), (299, -1), (300, -1), (301, -2), (302, -2), (303, -3), (304, -4), (305, -5)], 0⟩,
  -- 199 matrix[653] upper · Q9ProfileRows.mixed_chosen(true, 15) [equality, left ≤ right]
  ⟨[(31, 1), (296, -1), (297, -2), (298, -3), (299, -4), (300, -5), (301, -1), (302, -2), (303, -1), (304, -1), (305, -1)], 0⟩,
  -- 200 matrix[654] upper · Q9ProfileRows.mixed_opposite_cap(15)
  ⟨[(47, 1), (63, 1), (296, -15), (297, -14), (298, -13), (299, -11), (300, -9), (301, -14), (302, -13), (303, -13), (304, -11), (305, -9)], 0⟩,
  -- 201 matrix[655] upper · Q9ProfileRows.exposure_link(false, 0, 3)
  ⟨[(260, 1), (306, -1)], 0⟩,
  -- 202 matrix[656] upper · Q9ProfileRows.exposure_cap(false, 0)
  ⟨[(0, 1), (306, 6)], 14⟩,
  -- 203 matrix[657] upper · Q9ProfileRows.exposure_link(false, 1, 3)
  ⟨[(270, 1), (307, -1)], 0⟩,
  -- 204 matrix[658] upper · Q9ProfileRows.exposure_link(false, 1, 1)
  ⟨[(230, 1), (307, -1)], 0⟩,
  -- 205 matrix[659] upper · Q9ProfileRows.exposure_link(false, 1, 2)
  ⟨[(240, 1), (307, -1)], 0⟩,
  -- 206 matrix[660] upper · Q9ProfileRows.exposure_cap(false, 1)
  ⟨[(1, 1), (307, 6)], 14⟩,
  -- 207 matrix[662] upper · Q9ProfileRows.exposure_link(false, 2, 0)
  ⟨[(230, 1), (308, -1)], 0⟩,
  -- 208 matrix[663] upper · Q9ProfileRows.exposure_link(false, 2, 2)
  ⟨[(250, 1), (308, -1)], 0⟩,
  -- 209 matrix[664] upper · Q9ProfileRows.exposure_cap(false, 2)
  ⟨[(2, 1), (308, 6)], 14⟩,
  -- 210 matrix[665] upper · Q9ProfileRows.exposure_link(false, 4, 3)
  ⟨[(290, 1), (309, -1)], 0⟩,
  -- 211 matrix[667] upper · Q9ProfileRows.exposure_link(false, 4, 1)
  ⟨[(250, 1), (309, -1)], 0⟩,
  -- 212 matrix[668] upper · Q9ProfileRows.exposure_cap(false, 4)
  ⟨[(4, 1), (309, 6)], 14⟩,
  -- 213 matrix[669] upper · Q9ProfileRows.exposure_link(false, 11, 1)
  ⟨[(270, 1), (310, -1)], 0⟩,
  -- 214 matrix[670] upper · Q9ProfileRows.exposure_link(false, 11, 0)
  ⟨[(280, 1), (310, -1)], 0⟩,
  -- 215 matrix[671] upper · Q9ProfileRows.exposure_link(false, 11, 3)
  ⟨[(230, 1), (310, -1)], 0⟩,
  -- 216 matrix[673] upper · Q9ProfileRows.exposure_cap(false, 11)
  ⟨[(11, 1), (310, 6)], 14⟩,
  -- 217 matrix[674] upper · Q9ProfileRows.exposure_link(true, 13, 2)
  ⟨[(275, 1), (311, -1)], 0⟩,
  -- 218 matrix[675] upper · Q9ProfileRows.exposure_link(true, 13, 0)
  ⟨[(295, 1), (311, -1)], 0⟩,
  -- 219 matrix[677] upper · Q9ProfileRows.exposure_link(true, 13, 1)
  ⟨[(305, 1), (311, -1)], 0⟩,
  -- 220 matrix[678] upper · Q9ProfileRows.exposure_cap(true, 13)
  ⟨[(29, 1), (311, 6)], 14⟩,
  -- 221 matrix[679] upper · Q9ProfileRows.exposure_link(true, 14, 2)
  ⟨[(285, 1), (312, -1)], 0⟩,
  -- 222 matrix[680] upper · Q9ProfileRows.exposure_link(true, 14, 1)
  ⟨[(295, 1), (312, -1)], 0⟩,
  -- 223 matrix[681] upper · Q9ProfileRows.exposure_link(true, 14, 3)
  ⟨[(255, 1), (312, -1)], 0⟩,
  -- 224 matrix[682] upper · Q9ProfileRows.exposure_link(true, 14, 0)
  ⟨[(305, 1), (312, -1)], 0⟩,
  -- 225 matrix[683] upper · Q9ProfileRows.exposure_cap(true, 14)
  ⟨[(30, 1), (312, 6)], 14⟩,
  -- 226 matrix[684] upper · Q9ProfileRows.exposure_link(true, 7, 2)
  ⟨[(235, 1), (313, -1)], 0⟩,
  -- 227 matrix[686] upper · Q9ProfileRows.exposure_link(true, 7, 0)
  ⟨[(255, 1), (313, -1)], 0⟩,
  -- 228 matrix[687] upper · Q9ProfileRows.exposure_link(true, 7, 3)
  ⟨[(305, 1), (313, -1)], 0⟩,
  -- 229 matrix[688] upper · Q9ProfileRows.exposure_cap(true, 7)
  ⟨[(23, 1), (313, 6)], 14⟩,
  -- 230 matrix[690] upper · Q9ProfileRows.midpoint_caps.1(1, 7, 5, 2, 1)
  ⟨[(1, 1), (23, 1), (37, 1), (53, 1)], 32⟩,
  -- 231 matrix[694] upper · Q9ProfileRows.midpoint_caps.1(2, 7, 6, 2, 0)
  ⟨[(2, 1), (23, 1), (38, 1), (54, 1)], 32⟩,
  -- 232 matrix[697] upper · Q9ProfileRows.midpoint_caps.1(4, 7, 5, 0, 1)
  ⟨[(4, 1), (23, 1), (37, 1), (53, 1)], 32⟩,
  -- 233 matrix[698] upper · Q9ProfileRows.midpoint_caps.1(4, 7, 6, 1, 0)
  ⟨[(4, 1), (23, 1), (38, 1), (54, 1)], 32⟩,
  -- 234 matrix[709] upper · Q9ProfileRows.midpoint_caps.2(1, 13, 9, 3, 2)
  ⟨[(1, 2), (9, 2), (13, 2), (17, 2), (25, 2), (29, 2), (33, 1), (41, 1), (45, 1), (49, 1), (57, 1), (61, 1)], 76⟩,
  -- 235 matrix[710] upper · Q9ProfileRows.midpoint_caps.2(1, 13, 5, 2, 3)
  ⟨[(1, 2), (5, 2), (13, 2), (17, 2), (21, 2), (29, 2), (33, 1), (37, 1), (45, 1), (49, 1), (53, 1), (61, 1)], 76⟩,
  -- 236 matrix[712] upper · Q9ProfileRows.midpoint_caps.2(1, 7, 5, 2, 1)
  ⟨[(1, 2), (5, 2), (7, 2), (17, 2), (21, 2), (23, 2), (33, 1), (37, 1), (39, 1), (49, 1), (53, 1), (55, 1)], 76⟩,
  -- 237 matrix[714] upper · Q9ProfileRows.midpoint_caps.2(2, 14, 6, 2, 3)
  ⟨[(2, 2), (6, 2), (14, 2), (18, 2), (22, 2), (30, 2), (34, 1), (38, 1), (46, 1), (50, 1), (54, 1), (62, 1)], 76⟩,
  -- 238 matrix[716] upper · Q9ProfileRows.midpoint_caps.2(2, 7, 6, 2, 0)
  ⟨[(2, 2), (6, 2), (7, 2), (18, 2), (22, 2), (23, 2), (34, 1), (38, 1), (39, 1), (50, 1), (54, 1), (55, 1)], 76⟩,
  -- 239 matrix[718] upper · Q9ProfileRows.midpoint_caps.2(4, 13, 5, 0, 3)
  ⟨[(4, 2), (5, 2), (13, 2), (20, 2), (21, 2), (29, 2), (36, 1), (37, 1), (45, 1), (52, 1), (53, 1), (61, 1)], 76⟩,
  -- 240 matrix[719] upper · Q9ProfileRows.midpoint_caps.2(4, 14, 12, 3, 1)
  ⟨[(4, 2), (12, 2), (14, 2), (20, 2), (28, 2), (30, 2), (36, 1), (44, 1), (46, 1), (52, 1), (60, 1), (62, 1)], 76⟩,
  -- 241 matrix[720] upper · Q9ProfileRows.midpoint_caps.2(4, 14, 6, 1, 3)
  ⟨[(4, 2), (6, 2), (14, 2), (20, 2), (22, 2), (30, 2), (36, 1), (38, 1), (46, 1), (52, 1), (54, 1), (62, 1)], 76⟩,
  -- 242 matrix[723] upper · Q9ProfileRows.midpoint_caps.2(11, 13, 9, 1, 2)
  ⟨[(9, 2), (11, 2), (13, 2), (25, 2), (27, 2), (29, 2), (41, 1), (43, 1), (45, 1), (57, 1), (59, 1), (61, 1)], 76⟩,
  -- 243 matrix[724] upper · Q9ProfileRows.midpoint_caps.2(11, 13, 15, 2, 1)
  ⟨[(11, 2), (13, 2), (15, 2), (27, 2), (29, 2), (31, 2), (43, 1), (45, 1), (47, 1), (59, 1), (61, 1), (63, 1)], 76⟩,
  -- 244 matrix[726] upper · Q9ProfileRows.midpoint_caps.2(11, 14, 15, 2, 0)
  ⟨[(11, 2), (14, 2), (15, 2), (27, 2), (30, 2), (31, 2), (43, 1), (46, 1), (47, 1), (59, 1), (62, 1), (63, 1)], 76⟩,
  -- 245 matrix[728] upper · Q9ProfileRows.midpoint_caps.2(11, 7, 15, 2, 3)
  ⟨[(7, 2), (11, 2), (15, 2), (23, 2), (27, 2), (31, 2), (39, 1), (43, 1), (47, 1), (55, 1), (59, 1), (63, 1)], 76⟩,
  -- 246 matrix[741] upper · Q9ProfileRows.edge_overlap(false, 1, 0)
  ⟨[(1, 1), (32, 1), (100, -1)], 16⟩,
  -- 247 matrix[746] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 1, 1)
  ⟨[(1, 1), (51, 1)], 16⟩,
  -- 248 matrix[756] upper · Q9ProfileRows.edge_overlap(false, 2, 1)
  ⟨[(2, 1), (32, 1), (105, -1)], 16⟩,
  -- 249 matrix[783] upper · Q9ProfileRows.edge_overlap(false, 4, 2)
  ⟨[(4, 1), (32, 1), (114, -1)], 16⟩,
  -- 250 matrix[788] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 4, 3)
  ⟨[(4, 1), (60, 1)], 16⟩,
  -- 251 matrix[869] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 11, 2)
  ⟨[(11, 1), (63, 1)], 16⟩,
  -- 252 matrix[870] upper · Q9ProfileRows.edge_overlap(false, 11, 3)
  ⟨[(11, 1), (35, 1), (143, -1)], 16⟩,
  -- 253 matrix[872] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 11, 3)
  ⟨[(11, 1), (51, 1)], 16⟩,
  -- 254 matrix[921] upper · Q9ProfileRows.mixed_free_selector(false, 3)
  ⟨[(3, -3), (67, 1), (235, 3)], 0⟩,
  -- 255 matrix[924] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 3)
  ⟨[(35, 2), (67, -1), (235, 32)], 32⟩,
  -- 256 matrix[929] upper · Q9ProfileRows.mixed_free_selector(false, 6)
  ⟨[(6, -3), (70, 1), (255, 3)], 0⟩,
  -- 257 matrix[932] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 6)
  ⟨[(38, 2), (70, -1), (255, 32)], 32⟩,
  -- 258 matrix[933] upper · Q9ProfileRows.mixed_free_selector(false, 8)
  ⟨[(8, -3), (72, 1), (265, 3)], 0⟩,
  -- 259 matrix[936] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 8)
  ⟨[(40, 2), (72, -1), (265, 32)], 32⟩,
  -- 260 matrix[946] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 12)
  ⟨[(60, 1), (286, -9), (287, -9), (288, -9), (289, -9), (290, -9), (291, -8), (292, -8), (293, -7), (294, -3), (295, -3)], 0⟩,
  -- 261 matrix[949] upper · Q9ProfileRows.mixed_free_selector(false, 15)
  ⟨[(15, -3), (79, 1), (305, 3)], 0⟩,
  -- 262 matrix[950] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 15)
  ⟨[(63, 1), (296, -9), (297, -9), (298, -9), (299, -9), (300, -9), (301, -8), (302, -8), (303, -7), (304, -3), (305, -3)], 0⟩,
  -- 263 matrix[954] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.1(false, 0, 3)
  ⟨[(0, 5), (64, 1)], 74⟩,
  -- 264 matrix[962] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.1(false, 11, 0)
  ⟨[(11, 5), (75, 1)], 74⟩,
  -- 265 matrix[963] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.2(false, 11, 0)
  ⟨[(11, 2), (43, 1), (59, 2)], 29⟩,
  -- 266 matrix[1053] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 7, 1)
  ⟨[(23, 1), (37, 1)], 16⟩,
  -- 267 matrix[1056] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 7, 2)
  ⟨[(23, 1), (35, 1)], 16⟩,
  -- 268 matrix[1122] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 13, 0)
  ⟨[(29, 1), (44, 1)], 16⟩,
  -- 269 matrix[1128] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 13, 2)
  ⟨[(29, 1), (41, 1)], 16⟩,
  -- 270 matrix[1131] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 13, 3)
  ⟨[(29, 1), (37, 1)], 16⟩,
  -- 271 matrix[1137] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 14, 1)
  ⟨[(30, 1), (44, 1)], 16⟩,
  -- 272 matrix[1140] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 14, 2)
  ⟨[(30, 1), (42, 1)], 16⟩,
  -- 273 matrix[1143] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 14, 3)
  ⟨[(30, 1), (38, 1)], 16⟩,
  -- 274 matrix[1156] upper · Q9ProfileRows.mixed_free_selector(true, 3)
  ⟨[(19, -3), (83, 1), (230, 3)], 0⟩,
  -- 275 matrix[1157] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 3)
  ⟨[(35, 1), (226, -9), (227, -8), (228, -7), (229, -3), (230, -3), (231, -9), (232, -8), (233, -9), (234, -9), (235, -9)], 0⟩,
  -- 276 matrix[1161] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 5)
  ⟨[(37, 1), (236, -9), (237, -8), (238, -7), (239, -3), (240, -3), (241, -9), (242, -8), (243, -9), (244, -9), (245, -9)], 0⟩,
  -- 277 matrix[1165] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 6)
  ⟨[(38, 1), (246, -9), (247, -8), (248, -7), (249, -3), (250, -3), (251, -9), (252, -8), (253, -9), (254, -9), (255, -9)], 0⟩,
  -- 278 matrix[1169] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 8)
  ⟨[(40, 1), (256, -9), (257, -8), (258, -7), (259, -3), (260, -3), (261, -9), (262, -8), (263, -9), (264, -9), (265, -9)], 0⟩,
  -- 279 matrix[1173] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 9)
  ⟨[(41, 1), (266, -9), (267, -8), (268, -7), (269, -3), (270, -3), (271, -9), (272, -8), (273, -9), (274, -9), (275, -9)], 0⟩,
  -- 280 matrix[1177] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 10)
  ⟨[(42, 1), (276, -9), (277, -8), (278, -7), (279, -3), (280, -3), (281, -9), (282, -8), (283, -9), (284, -9), (285, -9)], 0⟩,
  -- 281 matrix[1181] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 12)
  ⟨[(44, 1), (286, -9), (287, -8), (288, -7), (289, -3), (290, -3), (291, -9), (292, -8), (293, -9), (294, -9), (295, -9)], 0⟩,
  -- 282 matrix[1193] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.2(true, 7, 0)
  ⟨[(23, 2), (39, 2), (55, 1)], 29⟩,
  -- 283 root lower column 21 · Q9ProfileRows.chosen_lower_mixed for .chosen true 5
  ⟨[(21, -1)], -1⟩,
  -- 284 root lower column 24 · Q9ProfileRows.chosen_lower_mixed for .chosen true 8
  ⟨[(24, -1)], -1⟩,
  -- 285 root lower column 28 · Q9ProfileRows.chosen_lower_mixed for .chosen true 12
  ⟨[(28, -1)], -1⟩,
  -- 286 root lower column 48 · Q9ProfileRows.eval_nonneg for .opposite true 0
  ⟨[(48, -1)], 0⟩,
  -- 287 root lower column 49 · Q9ProfileRows.eval_nonneg for .opposite true 1
  ⟨[(49, -1)], 0⟩,
  -- 288 root lower column 50 · Q9ProfileRows.eval_nonneg for .opposite true 2
  ⟨[(50, -1)], 0⟩,
  -- 289 root lower column 52 · Q9ProfileRows.eval_nonneg for .opposite true 4
  ⟨[(52, -1)], 0⟩,
  -- 290 root lower column 59 · Q9ProfileRows.eval_nonneg for .opposite true 11
  ⟨[(59, -1)], 0⟩,
  -- 291 root lower column 81 · Q9ProfileRows.eval_nonneg for .free true 1
  ⟨[(81, -1)], 0⟩,
  -- 292 root lower column 82 · Q9ProfileRows.eval_nonneg for .free true 2
  ⟨[(82, -1)], 0⟩,
  -- 293 root lower column 84 · Q9ProfileRows.eval_nonneg for .free true 4
  ⟨[(84, -1)], 0⟩,
  -- 294 root lower column 88 · Q9ProfileRows.eval_nonneg for .free true 8
  ⟨[(88, -1)], 0⟩,
  -- 295 root lower column 91 · Q9ProfileRows.eval_nonneg for .free true 11
  ⟨[(91, -1)], 0⟩,
  -- 296 root lower column 108 · Q9ProfileRows.eval_nonneg for .edge false 3 0
  ⟨[(108, -1)], 0⟩,
  -- 297 root lower column 109 · Q9ProfileRows.eval_nonneg for .edge false 3 1
  ⟨[(109, -1)], 0⟩,
  -- 298 root lower column 111 · Q9ProfileRows.eval_nonneg for .edge false 3 3
  ⟨[(111, -1)], 0⟩,
  -- 299 root lower column 114 · Q9ProfileRows.eval_nonneg for .edge false 4 2
  ⟨[(114, -1)], 0⟩,
  -- 300 root lower column 116 · Q9ProfileRows.eval_nonneg for .edge false 5 0
  ⟨[(116, -1)], 0⟩,
  -- 301 root lower column 118 · Q9ProfileRows.eval_nonneg for .edge false 5 2
  ⟨[(118, -1)], 0⟩,
  -- 302 root lower column 119 · Q9ProfileRows.eval_nonneg for .edge false 5 3
  ⟨[(119, -1)], 0⟩,
  -- 303 root lower column 121 · Q9ProfileRows.eval_nonneg for .edge false 6 1
  ⟨[(121, -1)], 0⟩,
  -- 304 root lower column 122 · Q9ProfileRows.eval_nonneg for .edge false 6 2
  ⟨[(122, -1)], 0⟩,
  -- 305 root lower column 123 · Q9ProfileRows.eval_nonneg for .edge false 6 3
  ⟨[(123, -1)], 0⟩,
  -- 306 root lower column 124 · Q9ProfileRows.eval_nonneg for .edge false 7 0
  ⟨[(124, -1)], 0⟩,
  -- 307 root lower column 125 · Q9ProfileRows.eval_nonneg for .edge false 7 1
  ⟨[(125, -1)], 0⟩,
  -- 308 root lower column 126 · Q9ProfileRows.eval_nonneg for .edge false 7 2
  ⟨[(126, -1)], 0⟩,
  -- 309 root lower column 127 · Q9ProfileRows.eval_nonneg for .edge false 7 3
  ⟨[(127, -1)], 0⟩,
  -- 310 root lower column 131 · Q9ProfileRows.eval_nonneg for .edge false 8 3
  ⟨[(131, -1)], 0⟩,
  -- 311 root lower column 133 · Q9ProfileRows.eval_nonneg for .edge false 9 1
  ⟨[(133, -1)], 0⟩,
  -- 312 root lower column 135 · Q9ProfileRows.eval_nonneg for .edge false 9 3
  ⟨[(135, -1)], 0⟩,
  -- 313 root lower column 136 · Q9ProfileRows.eval_nonneg for .edge false 10 0
  ⟨[(136, -1)], 0⟩,
  -- 314 root lower column 139 · Q9ProfileRows.eval_nonneg for .edge false 10 3
  ⟨[(139, -1)], 0⟩,
  -- 315 root lower column 146 · Q9ProfileRows.eval_nonneg for .edge false 12 2
  ⟨[(146, -1)], 0⟩,
  -- 316 root lower column 147 · Q9ProfileRows.eval_nonneg for .edge false 12 3
  ⟨[(147, -1)], 0⟩,
  -- 317 root lower column 148 · Q9ProfileRows.eval_nonneg for .edge false 13 0
  ⟨[(148, -1)], 0⟩,
  -- 318 root lower column 149 · Q9ProfileRows.eval_nonneg for .edge false 13 1
  ⟨[(149, -1)], 0⟩,
  -- 319 root lower column 150 · Q9ProfileRows.eval_nonneg for .edge false 13 2
  ⟨[(150, -1)], 0⟩,
  -- 320 root lower column 151 · Q9ProfileRows.eval_nonneg for .edge false 13 3
  ⟨[(151, -1)], 0⟩,
  -- 321 root lower column 152 · Q9ProfileRows.eval_nonneg for .edge false 14 0
  ⟨[(152, -1)], 0⟩,
  -- 322 root lower column 153 · Q9ProfileRows.eval_nonneg for .edge false 14 1
  ⟨[(153, -1)], 0⟩,
  -- 323 root lower column 154 · Q9ProfileRows.eval_nonneg for .edge false 14 2
  ⟨[(154, -1)], 0⟩,
  -- 324 root lower column 155 · Q9ProfileRows.eval_nonneg for .edge false 14 3
  ⟨[(155, -1)], 0⟩,
  -- 325 root lower column 158 · Q9ProfileRows.eval_nonneg for .edge false 15 2
  ⟨[(158, -1)], 0⟩,
  -- 326 root lower column 159 · Q9ProfileRows.eval_nonneg for .edge false 15 3
  ⟨[(159, -1)], 0⟩,
  -- 327 root lower column 172 · Q9ProfileRows.eval_nonneg for .edge true 3 0
  ⟨[(172, -1)], 0⟩,
  -- 328 root lower column 173 · Q9ProfileRows.eval_nonneg for .edge true 3 1
  ⟨[(173, -1)], 0⟩,
  -- 329 root lower column 175 · Q9ProfileRows.eval_nonneg for .edge true 3 3
  ⟨[(175, -1)], 0⟩,
  -- 330 root lower column 180 · Q9ProfileRows.eval_nonneg for .edge true 5 0
  ⟨[(180, -1)], 0⟩,
  -- 331 root lower column 181 · Q9ProfileRows.eval_nonneg for .edge true 5 1
  ⟨[(181, -1)], 0⟩,
  -- 332 root lower column 184 · Q9ProfileRows.eval_nonneg for .edge true 6 0
  ⟨[(184, -1)], 0⟩,
  -- 333 root lower column 185 · Q9ProfileRows.eval_nonneg for .edge true 6 1
  ⟨[(185, -1)], 0⟩,
  -- 334 root lower column 195 · Q9ProfileRows.eval_nonneg for .edge true 8 3
  ⟨[(195, -1)], 0⟩,
  -- 335 root lower column 197 · Q9ProfileRows.eval_nonneg for .edge true 9 1
  ⟨[(197, -1)], 0⟩,
  -- 336 root lower column 199 · Q9ProfileRows.eval_nonneg for .edge true 9 3
  ⟨[(199, -1)], 0⟩,
  -- 337 root lower column 200 · Q9ProfileRows.eval_nonneg for .edge true 10 0
  ⟨[(200, -1)], 0⟩,
  -- 338 root lower column 203 · Q9ProfileRows.eval_nonneg for .edge true 10 3
  ⟨[(203, -1)], 0⟩,
  -- 339 root lower column 208 · Q9ProfileRows.eval_nonneg for .edge true 12 0
  ⟨[(208, -1)], 0⟩,
  -- 340 root lower column 226 · Q9ProfileRows.eval_nonneg for .mix 3 1 1
  ⟨[(226, -1)], 0⟩,
  -- 341 root lower column 227 · Q9ProfileRows.eval_nonneg for .mix 3 1 2
  ⟨[(227, -1)], 0⟩,
  -- 342 root lower column 228 · Q9ProfileRows.eval_nonneg for .mix 3 1 3
  ⟨[(228, -1)], 0⟩,
  -- 343 root lower column 229 · Q9ProfileRows.eval_nonneg for .mix 3 1 4
  ⟨[(229, -1)], 0⟩,
  -- 344 root lower column 230 · Q9ProfileRows.eval_nonneg for .mix 3 1 5
  ⟨[(230, -1)], 0⟩,
  -- 345 root lower column 231 · Q9ProfileRows.eval_nonneg for .mix 3 2 1
  ⟨[(231, -1)], 0⟩,
  -- 346 root lower column 232 · Q9ProfileRows.eval_nonneg for .mix 3 2 2
  ⟨[(232, -1)], 0⟩,
  -- 347 root lower column 233 · Q9ProfileRows.eval_nonneg for .mix 3 3 1
  ⟨[(233, -1)], 0⟩,
  -- 348 root lower column 234 · Q9ProfileRows.eval_nonneg for .mix 3 4 1
  ⟨[(234, -1)], 0⟩,
  -- 349 root lower column 236 · Q9ProfileRows.eval_nonneg for .mix 5 1 1
  ⟨[(236, -1)], 0⟩,
  -- 350 root lower column 237 · Q9ProfileRows.eval_nonneg for .mix 5 1 2
  ⟨[(237, -1)], 0⟩,
  -- 351 root lower column 238 · Q9ProfileRows.eval_nonneg for .mix 5 1 3
  ⟨[(238, -1)], 0⟩,
  -- 352 root lower column 239 · Q9ProfileRows.eval_nonneg for .mix 5 1 4
  ⟨[(239, -1)], 0⟩,
  -- 353 root lower column 241 · Q9ProfileRows.eval_nonneg for .mix 5 2 1
  ⟨[(241, -1)], 0⟩,
  -- 354 root lower column 242 · Q9ProfileRows.eval_nonneg for .mix 5 2 2
  ⟨[(242, -1)], 0⟩,
  -- 355 root lower column 243 · Q9ProfileRows.eval_nonneg for .mix 5 3 1
  ⟨[(243, -1)], 0⟩,
  -- 356 root lower column 244 · Q9ProfileRows.eval_nonneg for .mix 5 4 1
  ⟨[(244, -1)], 0⟩,
  -- 357 root lower column 246 · Q9ProfileRows.eval_nonneg for .mix 6 1 1
  ⟨[(246, -1)], 0⟩,
  -- 358 root lower column 247 · Q9ProfileRows.eval_nonneg for .mix 6 1 2
  ⟨[(247, -1)], 0⟩,
  -- 359 root lower column 248 · Q9ProfileRows.eval_nonneg for .mix 6 1 3
  ⟨[(248, -1)], 0⟩,
  -- 360 root lower column 249 · Q9ProfileRows.eval_nonneg for .mix 6 1 4
  ⟨[(249, -1)], 0⟩,
  -- 361 root lower column 251 · Q9ProfileRows.eval_nonneg for .mix 6 2 1
  ⟨[(251, -1)], 0⟩,
  -- 362 root lower column 252 · Q9ProfileRows.eval_nonneg for .mix 6 2 2
  ⟨[(252, -1)], 0⟩,
  -- 363 root lower column 253 · Q9ProfileRows.eval_nonneg for .mix 6 3 1
  ⟨[(253, -1)], 0⟩,
  -- 364 root lower column 256 · Q9ProfileRows.eval_nonneg for .mix 8 1 1
  ⟨[(256, -1)], 0⟩,
  -- 365 root lower column 257 · Q9ProfileRows.eval_nonneg for .mix 8 1 2
  ⟨[(257, -1)], 0⟩,
  -- 366 root lower column 258 · Q9ProfileRows.eval_nonneg for .mix 8 1 3
  ⟨[(258, -1)], 0⟩,
  -- 367 root lower column 259 · Q9ProfileRows.eval_nonneg for .mix 8 1 4
  ⟨[(259, -1)], 0⟩,
  -- 368 root lower column 260 · Q9ProfileRows.eval_nonneg for .mix 8 1 5
  ⟨[(260, -1)], 0⟩,
  -- 369 root lower column 261 · Q9ProfileRows.eval_nonneg for .mix 8 2 1
  ⟨[(261, -1)], 0⟩,
  -- 370 root lower column 262 · Q9ProfileRows.eval_nonneg for .mix 8 2 2
  ⟨[(262, -1)], 0⟩,
  -- 371 root lower column 263 · Q9ProfileRows.eval_nonneg for .mix 8 3 1
  ⟨[(263, -1)], 0⟩,
  -- 372 root lower column 264 · Q9ProfileRows.eval_nonneg for .mix 8 4 1
  ⟨[(264, -1)], 0⟩,
  -- 373 root lower column 266 · Q9ProfileRows.eval_nonneg for .mix 9 1 1
  ⟨[(266, -1)], 0⟩,
  -- 374 root lower column 267 · Q9ProfileRows.eval_nonneg for .mix 9 1 2
  ⟨[(267, -1)], 0⟩,
  -- 375 root lower column 268 · Q9ProfileRows.eval_nonneg for .mix 9 1 3
  ⟨[(268, -1)], 0⟩,
  -- 376 root lower column 269 · Q9ProfileRows.eval_nonneg for .mix 9 1 4
  ⟨[(269, -1)], 0⟩,
  -- 377 root lower column 271 · Q9ProfileRows.eval_nonneg for .mix 9 2 1
  ⟨[(271, -1)], 0⟩,
  -- 378 root lower column 272 · Q9ProfileRows.eval_nonneg for .mix 9 2 2
  ⟨[(272, -1)], 0⟩,
  -- 379 root lower column 273 · Q9ProfileRows.eval_nonneg for .mix 9 3 1
  ⟨[(273, -1)], 0⟩,
  -- 380 root lower column 274 · Q9ProfileRows.eval_nonneg for .mix 9 4 1
  ⟨[(274, -1)], 0⟩,
  -- 381 root lower column 276 · Q9ProfileRows.eval_nonneg for .mix 10 1 1
  ⟨[(276, -1)], 0⟩,
  -- 382 root lower column 277 · Q9ProfileRows.eval_nonneg for .mix 10 1 2
  ⟨[(277, -1)], 0⟩,
  -- 383 root lower column 278 · Q9ProfileRows.eval_nonneg for .mix 10 1 3
  ⟨[(278, -1)], 0⟩,
  -- 384 root lower column 279 · Q9ProfileRows.eval_nonneg for .mix 10 1 4
  ⟨[(279, -1)], 0⟩,
  -- 385 root lower column 281 · Q9ProfileRows.eval_nonneg for .mix 10 2 1
  ⟨[(281, -1)], 0⟩,
  -- 386 root lower column 282 · Q9ProfileRows.eval_nonneg for .mix 10 2 2
  ⟨[(282, -1)], 0⟩,
  -- 387 root lower column 283 · Q9ProfileRows.eval_nonneg for .mix 10 3 1
  ⟨[(283, -1)], 0⟩,
  -- 388 root lower column 284 · Q9ProfileRows.eval_nonneg for .mix 10 4 1
  ⟨[(284, -1)], 0⟩,
  -- 389 root lower column 286 · Q9ProfileRows.eval_nonneg for .mix 12 1 1
  ⟨[(286, -1)], 0⟩,
  -- 390 root lower column 287 · Q9ProfileRows.eval_nonneg for .mix 12 1 2
  ⟨[(287, -1)], 0⟩,
  -- 391 root lower column 288 · Q9ProfileRows.eval_nonneg for .mix 12 1 3
  ⟨[(288, -1)], 0⟩,
  -- 392 root lower column 289 · Q9ProfileRows.eval_nonneg for .mix 12 1 4
  ⟨[(289, -1)], 0⟩,
  -- 393 root lower column 291 · Q9ProfileRows.eval_nonneg for .mix 12 2 1
  ⟨[(291, -1)], 0⟩,
  -- 394 root lower column 292 · Q9ProfileRows.eval_nonneg for .mix 12 2 2
  ⟨[(292, -1)], 0⟩,
  -- 395 root lower column 293 · Q9ProfileRows.eval_nonneg for .mix 12 3 1
  ⟨[(293, -1)], 0⟩,
  -- 396 root lower column 294 · Q9ProfileRows.eval_nonneg for .mix 12 4 1
  ⟨[(294, -1)], 0⟩,
  -- 397 root lower column 296 · Q9ProfileRows.eval_nonneg for .mix 15 1 1
  ⟨[(296, -1)], 0⟩,
  -- 398 root lower column 297 · Q9ProfileRows.eval_nonneg for .mix 15 1 2
  ⟨[(297, -1)], 0⟩,
  -- 399 root lower column 298 · Q9ProfileRows.eval_nonneg for .mix 15 1 3
  ⟨[(298, -1)], 0⟩,
  -- 400 root lower column 299 · Q9ProfileRows.eval_nonneg for .mix 15 1 4
  ⟨[(299, -1)], 0⟩,
  -- 401 root lower column 301 · Q9ProfileRows.eval_nonneg for .mix 15 2 1
  ⟨[(301, -1)], 0⟩,
  -- 402 root lower column 302 · Q9ProfileRows.eval_nonneg for .mix 15 2 2
  ⟨[(302, -1)], 0⟩,
  -- 403 root lower column 303 · Q9ProfileRows.eval_nonneg for .mix 15 3 1
  ⟨[(303, -1)], 0⟩,
  -- 404 root lower column 304 · Q9ProfileRows.eval_nonneg for .mix 15 4 1
  ⟨[(304, -1)], 0⟩,
  -- 405 root upper column 6 · Q9ProfileRows.chosen_upper_mixed for .chosen false 6
  ⟨[(6, 1)], 5⟩,
  -- 406 root upper column 7 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 7
  ⟨[(7, 1)], 0⟩,
  -- 407 root upper column 13 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 13
  ⟨[(13, 1)], 0⟩,
  -- 408 root upper column 14 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 14
  ⟨[(14, 1)], 0⟩,
  -- 409 root upper column 16 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 0
  ⟨[(16, 1)], 0⟩,
  -- 410 root upper column 17 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 1
  ⟨[(17, 1)], 0⟩,
  -- 411 root upper column 18 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 2
  ⟨[(18, 1)], 0⟩,
  -- 412 root upper column 20 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 4
  ⟨[(20, 1)], 0⟩,
  -- 413 root upper column 27 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 11
  ⟨[(27, 1)], 0⟩
]

private def node7 : Refutation 314 :=
  (.combination [
    (0, 1923382080), (2, 3109531968), (3, 97142784), (4, 1282254720), (6, 1131144576), (7, 555265024),
    (8, 2186368), (10, 86819456), (11, 89005824), (12, 86819456), (13, 4372736), (14, 86819456),
    (15, 89005824), (16, 135003136), (17, 71609600), (19, 86819456), (20, 89005824), (21, 135003136),
    (22, 97919104), (24, 50370048), (27, 48183680), (29, 86819456), (30, 89005824), (31, 71609600),
    (32, 97919104), (35, 13023488), (36, 15209856), (38, 63393536), (39, 13286016), (42, 11099648),
    (43, 37084032), (44, 52556416), (46, 50370048), (48, 2186368), (49, 2186368), (50, 2186368),
    (51, 2186368), (53, 2069504), (54, 2186368), (56, 4372736), (57, 2186368), (59, 4372736),
    (60, 2186368), (63, 2186368), (64, 2069504), (65, 4372736), (66, 4372736), (67, 1137703680),
    (68, 513645696), (72, 13144320), (73, 16148736), (77, 13144320), (78, 16148736), (80, 261892800),
    (81, 16148736), (82, 16148736), (84, 261892800), (85, 16148736), (86, 16148736), (87, 16148736),
    (88, 261892800), (93, 3004416), (96, 10139904), (98, 3004416), (100, 3004416), (102, 10139904),
    (104, 3004416), (106, 3004416), (108, 10139904), (110, 3004416), (113, 3004416), (116, 272032704),
    (123, 16148736), (128, 16148736), (133, 16148736), (139, 278041536), (140, 13144320), (141, 13144320),
    (143, 26288640), (144, 29293056), (145, 13144320), (146, 13144320), (149, 26288640), (150, 32297472),
    (151, 13144320), (152, 13144320), (154, 26288640), (155, 32297472), (156, 13144320), (157, 13144320),
    (160, 26288640), (161, 32297472), (162, 4983341184), (163, 789183360), (164, 26540032), (165, 773878784),
    (166, 773878784), (167, 7052400960), (168, 1282254720), (169, 1923382080), (171, 773878784), (172, 10750835712),
    (173, 995266688), (174, 1049909504), (175, 488526208), (176, 9704000640), (177, 977387776), (178, 953102080),
    (179, 440122496), (180, 504632448), (182, 11771692437), (183, 1149069900), (184, 1146678957), (185, 539934336),
    (186, 11685631104), (187, 1137703680), (188, 1137703680), (189, 539934336), (190, 11685631104), (191, 1137703680),
    (192, 1137703680), (193, 539934336), (194, 31139456), (196, 11606765184), (197, 1137703680), (198, 1098270720),
    (199, 537305472), (200, 226169856), (202, 204091648), (203, 630082944), (204, 82542848), (205, 69198848),
    (206, 20441344), (224, 63092736), (225, 22333440), (226, 14237696), (241, 48403712), (243, 48403712),
    (247, 48403712), (249, 278505088), (250, 252179584), (258, 38635776), (264, 5975108), (265, 1602372),
    (266, 15773184), (267, 6442240), (268, 1952640), (269, 4372736), (273, 642084480), (274, 17959552),
    (275, 15330688), (276, 170755328), (278, 15330688), (279, 180874368), (280, 245744064), (282, 36428544),
    (284, 9939576), (290, 8975277), (292, 275789056), (293, 282348160), (294, 282348160), (295, 266199424),
    (296, 21889792), (299, 3004416), (302, 139375872), (303, 139375872), (304, 139375872), (306, 75982336),
    (307, 75982336), (308, 71609600), (309, 102291840), (310, 102291840), (311, 97919104), (312, 41456768),
    (313, 67766272), (314, 4372736), (315, 137306368), (316, 173638912), (317, 4372736), (318, 178011648),
    (319, 4372736), (320, 178011648), (322, 178011648), (323, 4372736), (324, 2303232), (325, 4372736),
    (326, 106402048), (327, 2303232), (328, 4372736), (329, 4372736), (330, 80092544), (332, 34263040),
    (333, 16148736), (334, 16148736), (336, 3004416), (339, 3004416), (346, 3846764160), (347, 1923382080),
    (351, 2564509440), (352, 641127360), (353, 1282254720), (355, 1049909504), (356, 524954752), (358, 72857088),
    (359, 543169024), (360, 18214272), (361, 36428544), (362, 18214272), (363, 1171673344), (364, 658693760),
    (365, 145714176), (366, 72857088), (367, 634408064), (368, 121428480), (369, 97142784), (370, 1287472356),
    (371, 690667311), (372, 93862266), (373, 66810285), (375, 678336792), (376, 81531747), (377, 69201228),
    (379, 1311208704), (380, 713439360), (381, 115670016), (382, 57835008), (383, 713439360), (384, 115670016),
    (385, 115670016), (386, 57835008), (387, 1311208704), (388, 713439360), (389, 115670016), (390, 57835008),
    (391, 713439360), (392, 115670016), (393, 115670016), (394, 57835008), (395, 1169250048), (396, 608284800),
    (397, 47319552), (398, 23659776), (399, 584625024), (400, 23659776), (403, 154147328), (404, 105389824),
    (405, 56632320), (406, 28316160), (407, 93998464), (408, 45240960), (409, 33849600), (412, 784181376),
    (413, 264275328), (414, 242197120), (415, 311588992), (416, 561207744), (417, 561207744), (418, 276030720),
    (419, 323236416)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node7_checked : check (⟨[(229, 1)], 0⟩ :: ⟨[(224, 1)], 29⟩ :: ⟨[(230, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 30⟩ :: rows) node7 = true :=
  by decide +kernel

private def node10 : Refutation 314 :=
  (.combination [
    (0, 48), (2, 81), (6, 48), (8, 48), (9, 24), (49, 12),
    (55, 12), (60, 12), (63, 12), (66, 12), (69, 48), (70, 24),
    (82, 7), (86, 7), (90, 7), (118, 7), (141, 7), (164, 216),
    (166, 24), (167, 10), (169, 477), (170, 48), (171, 69), (184, 504),
    (185, 48), (186, 48), (187, 24), (188, 252), (189, 24), (190, 24),
    (191, 12), (192, 504), (193, 48), (194, 48), (195, 24), (196, 14),
    (198, 252), (199, 24), (200, 24), (201, 12), (205, 414), (206, 84),
    (207, 48), (242, 2), (244, 12), (245, 12), (246, 12), (247, 12),
    (248, 12), (250, 10), (255, 10), (259, 14), (269, 12), (270, 10),
    (282, 7), (283, 24), (348, 144), (349, 99), (350, 54), (352, 33),
    (353, 96), (354, 51), (355, 48), (372, 48), (373, 24), (377, 24),
    (381, 24), (382, 12), (385, 12), (389, 48), (390, 24), (393, 24),
    (397, 24), (398, 12), (401, 12), (405, 192), (406, 144), (407, 96),
    (408, 48), (409, 118), (410, 70), (411, 44), (414, 12), (415, 12),
    (416, 12), (418, 17), (419, 7), (421, 21)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node10_checked : check (⟨[(305, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: ⟨[(229, -1)], -1⟩ :: ⟨[(224, 1)], 29⟩ :: ⟨[(230, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 30⟩ :: rows) node10 = true :=
  by decide +kernel

private def node11 : Refutation 314 :=
  (.combination [
    (0, 110976), (1, 5604), (2, 13140), (5, 1944), (6, 5532), (8, 5532),
    (9, 2388), (11, 132), (13, 456), (14, 456), (15, 456), (16, 456),
    (17, 456), (18, 456), (19, 456), (20, 456), (21, 456), (22, 456),
    (23, 456), (24, 456), (25, 456), (31, 324), (32, 324), (33, 456),
    (34, 456), (35, 456), (36, 132), (39, 132), (41, 132), (44, 132),
    (46, 132), (48, 132), (56, 132), (57, 132), (58, 132), (59, 132),
    (61, 132), (62, 132), (64, 132), (66, 132), (69, 7752), (70, 1992),
    (164, 29232), (165, 3536), (167, 3756), (168, 3756), (169, 59580), (170, 5532),
    (171, 7752), (173, 3360), (174, 63528), (175, 5928), (176, 7752), (177, 1992),
    (178, 61584), (179, 5928), (180, 7752), (181, 1992), (182, 1992), (184, 61008),
    (185, 5532), (186, 7752), (187, 1992), (188, 61008), (189, 5532), (190, 7752),
    (191, 1992), (192, 61008), (193, 5532), (194, 7752), (195, 1992), (196, 2388),
    (198, 59424), (199, 5928), (200, 7752), (201, 1893), (202, 1992), (204, 1992),
    (205, 62616), (206, 5928), (207, 7752), (208, 1992), (209, 3768), (210, 628),
    (211, 624), (213, 1824), (214, 408), (216, 2448), (217, 408), (218, 3966),
    (219, 1320), (220, 881), (221, 3144), (222, 3768), (224, 1152), (227, 34560),
    (228, 5760), (232, 34560), (233, 5760), (236, 34560), (237, 5760), (257, 220),
    (258, 99), (261, 1992), (283, 3300), (284, 912), (285, 912), (286, 852),
    (287, 852), (288, 852), (289, 555), (294, 1544), (295, 1764), (296, 1764),
    (297, 1368), (298, 396), (304, 456), (305, 456), (307, 44), (308, 456),
    (309, 720), (311, 456), (312, 720), (316, 264), (318, 456), (320, 456),
    (322, 456), (323, 264), (324, 456), (327, 264), (331, 264), (333, 264),
    (348, 16596), (349, 12144), (350, 7692), (352, 5388), (353, 11064), (354, 6612),
    (355, 5532), (357, 11760), (358, 6912), (359, 2064), (360, 1944), (361, 7824),
    (362, 2976), (363, 3888), (364, 1944), (365, 9816), (366, 4968), (367, 120),
    (369, 5880), (370, 1032), (371, 1944), (372, 10176), (373, 5268), (374, 360),
    (377, 6636), (378, 1728), (379, 3096), (380, 1548), (381, 10176), (382, 5268),
    (383, 360), (385, 6636), (386, 1728), (387, 3096), (388, 1548), (389, 10176),
    (390, 5268), (391, 360), (393, 6636), (394, 1728), (395, 3096), (396, 1548),
    (397, 12354), (398, 7050), (399, 1746), (401, 8319), (402, 3015), (403, 4284),
    (404, 2142), (405, 19056), (406, 13296), (407, 7536), (408, 3768), (409, 15120),
    (410, 9360), (411, 11184), (412, 9240), (414, 3936), (415, 3936), (416, 3936),
    (417, 4216), (418, 3996), (419, 3996), (420, 4392), (421, 5364)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node11_checked : check (⟨[(305, -1)], -1⟩ :: ⟨[(224, 1)], 25⟩ :: ⟨[(229, -1)], -1⟩ :: ⟨[(224, 1)], 29⟩ :: ⟨[(230, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 30⟩ :: rows) node11 = true :=
  by decide +kernel

private def node9 : Refutation 314 :=
  .split 305 0 node10 node11

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node9_checked : check (⟨[(224, 1)], 25⟩ :: ⟨[(229, -1)], -1⟩ :: ⟨[(224, 1)], 29⟩ :: ⟨[(230, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 30⟩ :: rows) node9 = true :=
  Bool.and_eq_true_iff.mpr ⟨node10_checked, node11_checked⟩

private def node12 : Refutation 314 :=
  (.combination [
    (0, 38336), (1, 361344), (5, 112160), (7, 87488), (8, 37024), (11, 8224),
    (12, 8224), (13, 8224), (15, 8224), (16, 8224), (17, 16448), (18, 2624),
    (20, 8224), (21, 8224), (22, 16448), (23, 2624), (25, 8224), (28, 8224),
    (30, 8224), (31, 8224), (32, 2624), (33, 2624), (36, 5600), (37, 5600),
    (39, 13824), (41, 5600), (42, 5600), (44, 13824), (45, 8224), (47, 8224),
    (54, 7680), (59, 7680), (62, 7680), (65, 7680), (68, 70688), (69, 37024),
    (73, 3840), (78, 3840), (79, 3840), (81, 3840), (82, 3840), (83, 3840),
    (85, 3840), (86, 3840), (87, 3840), (88, 3840), (89, 3840), (97, 3840),
    (103, 3840), (109, 3840), (117, 7680), (119, 3840), (120, 3840), (125, 3840),
    (126, 3840), (130, 3840), (131, 3840), (135, 3840), (136, 1920), (144, 7680),
    (150, 7680), (155, 7680), (161, 5760), (163, 326976), (164, 60576), (165, 1120),
    (166, 61696), (167, 61696), (168, 938080), (169, 112160), (170, 82208), (172, 61696),
    (173, 742224), (174, 70688), (175, 70688), (176, 35344), (177, 742224), (178, 70688),
    (179, 70688), (180, 35344), (181, 16768), (183, 833049), (184, 89468), (185, 87473),
    (186, 33184), (187, 797184), (188, 87488), (189, 82208), (190, 33184), (191, 797184),
    (192, 87488), (193, 82208), (194, 33184), (195, 19744), (197, 774144), (198, 87488),
    (199, 70688), (200, 30304), (201, 37024), (203, 37024), (204, 434304), (205, 75968),
    (206, 36128), (207, 4384), (224, 21120), (225, 26880), (226, 44160), (227, 15360),
    (228, 21120), (232, 3520), (237, 1120), (238, 1120), (239, 560), (240, 560),
    (252, 17280), (260, 33184), (265, 660), (266, 660), (267, 6720), (268, 7680),
    (269, 15360), (273, 10048), (275, 2464), (276, 3840), (277, 12000), (278, 4256),
    (279, 3840), (280, 22048), (282, 45248), (285, 2520), (289, 2976), (291, 5265),
    (293, 20832), (294, 20832), (295, 20832), (296, 20832), (302, 1920), (303, 16448),
    (304, 16448), (305, 16448), (307, 2624), (308, 2624), (309, 2624), (310, 2624),
    (311, 2624), (312, 2624), (313, 13824), (314, 13824), (316, 8768), (317, 16448),
    (319, 16448), (321, 16448), (323, 16448), (327, 13824), (331, 13824), (334, 3840),
    (335, 3840), (336, 1920), (341, 3840), (342, 1920), (343, 3840), (344, 1920),
    (345, 3840), (347, 336480), (348, 299520), (349, 262560), (351, 279136), (352, 224320),
    (353, 187360), (354, 112160), (356, 70688), (357, 35344), (360, 35344), (364, 70688),
    (365, 35344), (368, 35344), (371, 135668), (372, 83899), (373, 32130), (374, 21105),
    (376, 79384), (377, 27615), (378, 23100), (380, 129728), (381, 80704), (382, 31680),
    (383, 15840), (384, 75424), (385, 26400), (386, 21120), (388, 129728), (389, 80704),
    (390, 31680), (391, 15840), (392, 75424), (393, 26400), (394, 21120), (396, 100928),
    (397, 60544), (398, 20160), (399, 10080), (400, 50464), (401, 10080), (404, 118208),
    (405, 86464), (406, 54720), (407, 27360), (408, 61984), (409, 30240), (410, 5760),
    (413, 60832), (414, 58144), (415, 58144), (416, 11712), (417, 20512), (418, 20512),
    (419, 8992), (420, 27904)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node12_checked : check (⟨[(224, -1)], -26⟩ :: ⟨[(229, -1)], -1⟩ :: ⟨[(224, 1)], 29⟩ :: ⟨[(230, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 30⟩ :: rows) node12 = true :=
  by decide +kernel

private def node8 : Refutation 314 :=
  .split 224 25 node9 node12

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node8_checked : check (⟨[(229, -1)], -1⟩ :: ⟨[(224, 1)], 29⟩ :: ⟨[(230, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 30⟩ :: rows) node8 = true :=
  Bool.and_eq_true_iff.mpr ⟨node9_checked, node12_checked⟩

private def node6 : Refutation 314 :=
  .split 229 0 node7 node8

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node6_checked : check (⟨[(224, 1)], 29⟩ :: ⟨[(230, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 30⟩ :: rows) node6 = true :=
  Bool.and_eq_true_iff.mpr ⟨node7_checked, node8_checked⟩

private def node13 : Refutation 314 :=
  (.combination [
    (0, 974252), (1, 1794984), (2, 14568), (3, 1370892), (5, 1458816), (6, 776856),
    (7, 47448), (9, 76756), (10, 124204), (11, 155836), (12, 94896), (13, 76756),
    (14, 124204), (18, 76756), (19, 124204), (24, 29308), (25, 76756), (28, 76756),
    (29, 124204), (34, 29308), (35, 76756), (39, 29308), (40, 76756), (43, 18140),
    (44, 29308), (46, 143592), (47, 47448), (48, 47448), (49, 47448), (51, 47448),
    (52, 238488), (53, 47448), (55, 94896), (56, 47448), (57, 143592), (58, 94896),
    (59, 47448), (60, 143592), (61, 47448), (63, 238488), (66, 1367250), (67, 503562),
    (70, 7284), (71, 229878), (72, 43650), (75, 7284), (76, 229878), (77, 67491),
    (79, 417654), (80, 229878), (81, 67491), (82, 7284), (83, 403086), (84, 222594),
    (85, 60207), (86, 142578), (87, 410370), (94, 7284), (95, 229878), (96, 7284),
    (101, 229878), (106, 7284), (107, 229878), (110, 87300), (111, 87300), (113, 87300),
    (114, 94584), (115, 727548), (116, 87300), (117, 23841), (118, 23841), (120, 7284),
    (121, 169671), (122, 19809), (123, 23841), (124, 23841), (125, 7284), (126, 162387),
    (127, 19809), (128, 23841), (129, 23841), (130, 7284), (131, 162387), (132, 19809),
    (133, 23841), (134, 23841), (136, 7284), (137, 162387), (138, 430179), (139, 36366),
    (140, 36366), (142, 290085), (143, 80016), (144, 43650), (145, 43650), (146, 7284),
    (147, 7284), (148, 297369), (149, 87300), (150, 43650), (151, 43650), (152, 14568),
    (153, 297369), (154, 87300), (155, 43650), (156, 43650), (158, 7284), (159, 297369),
    (161, 5893248), (162, 1007124), (164, 1149468), (165, 1149468), (166, 13605534), (167, 1370892),
    (168, 2598360), (170, 1149468), (171, 14394366), (172, 1370892), (173, 1370892), (174, 685446),
    (175, 14310600), (176, 1370892), (177, 1367250), (178, 678162), (179, 665452), (181, 16669836),
    (182, 1743504), (183, 1672332), (184, 729408), (185, 16171632), (186, 1601160), (187, 1601160),
    (188, 729408), (189, 16171632), (190, 1601160), (191, 1601160), (192, 729408), (193, 438200),
    (195, 14902398), (196, 1601160), (197, 1518126), (198, 634512), (199, 634512), (201, 541072),
    (202, 13119636), (203, 2128360), (204, 1055320), (205, 205748), (223, 332136), (224, 1001400),
    (225, 222256), (249, 93440), (250, 692), (251, 79080), (253, 79080), (254, 79080),
    (257, 153512), (263, 94896), (266, 238488), (267, 429216), (268, 15816), (269, 94896),
    (270, 102180), (272, 239878), (273, 10406), (274, 47448), (275, 321678), (276, 131938),
    (277, 47448), (278, 328962), (279, 267792), (280, 613734), (287, 99318), (288, 3642),
    (289, 56604), (290, 259974), (291, 253875), (292, 396219), (293, 388935), (294, 328728),
    (297, 7284), (301, 94896), (302, 94896), (305, 94896), (306, 94896), (308, 94896),
    (309, 94896), (311, 94896), (312, 94896), (313, 94896), (315, 232592), (317, 248408),
    (319, 248408), (321, 248408), (322, 94896), (324, 94896), (325, 248408), (327, 94896),
    (328, 94896), (329, 248408), (331, 153512), (332, 142578), (333, 135294), (334, 75087),
    (336, 80016), (337, 87300), (344, 7284), (345, 4112676), (346, 2128050), (347, 143424),
    (350, 2741784), (351, 757158), (352, 1370892), (354, 1370892), (355, 685446), (358, 685446),
    (362, 1400028), (363, 710940), (364, 21852), (365, 10926), (366, 707298), (367, 18210),
    (368, 14568), (369, 2312880), (370, 1369956), (371, 427032), (372, 213516), (374, 1298784),
    (375, 355860), (376, 284688), (378, 2028192), (379, 1156440), (380, 284688), (381, 142344),
    (382, 1156440), (383, 284688), (384, 284688), (385, 142344), (386, 2028192), (387, 1156440),
    (388, 284688), (389, 142344), (390, 1156440), (391, 284688), (392, 284688), (393, 142344),
    (394, 2265432), (395, 1381818), (396, 498204), (397, 249102), (398, 1298784), (399, 415170),
    (400, 332136), (402, 2986792), (403, 2137220), (404, 1287648), (405, 643824), (406, 1493396),
    (407, 643824), (411, 989992), (412, 1252584), (413, 1159144), (414, 427617), (415, 932805),
    (416, 925521), (417, 232350), (418, 1412159)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node13_checked : check (⟨[(224, -1)], -30⟩ :: ⟨[(230, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 30⟩ :: rows) node13 = true :=
  by decide +kernel

private def node5 : Refutation 314 :=
  .split 224 29 node6 node13

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node5_checked : check (⟨[(230, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 30⟩ :: rows) node5 = true :=
  Bool.and_eq_true_iff.mpr ⟨node6_checked, node13_checked⟩

private def node14 : Refutation 314 :=
  (.combination [
    (0, 18), (4, 2), (5, 1), (65, 2), (66, 1), (160, 9),
    (162, 1), (163, 1), (164, 1), (165, 21), (166, 2), (167, 2),
    (168, 1), (170, 21), (171, 2), (172, 2), (173, 1), (179, 1),
    (180, 21), (181, 2), (182, 2), (183, 1), (184, 21), (185, 2),
    (186, 2), (187, 1), (188, 21), (189, 2), (190, 2), (191, 1),
    (192, 1), (194, 21), (195, 2), (196, 2), (197, 1), (199, 1),
    (201, 21), (202, 2), (203, 2), (204, 1), (208, 6), (210, 1),
    (211, 6), (213, 1), (219, 6), (220, 1), (245, 1), (344, 2),
    (345, 1), (349, 1), (353, 2), (354, 1), (357, 1), (368, 2),
    (369, 1), (373, 1), (377, 2), (378, 1), (381, 1), (385, 2),
    (386, 1), (389, 1), (393, 2), (394, 1), (397, 1), (401, 2),
    (402, 1), (405, 1), (414, 1), (415, 1), (417, 1)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node14_checked : check (⟨[(230, -1)], -1⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 30⟩ :: rows) node14 = true :=
  by decide +kernel

private def node4 : Refutation 314 :=
  .split 230 0 node5 node14

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node4_checked : check (⟨[(255, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 30⟩ :: rows) node4 = true :=
  Bool.and_eq_true_iff.mpr ⟨node5_checked, node14_checked⟩

private def node15 : Refutation 314 :=
  (.combination [
    (0, 249), (1, 22), (2, 2), (3, 24), (4, 12), (7, 2),
    (8, 2), (9, 2), (11, 2), (12, 2), (14, 2), (16, 2),
    (17, 2), (22, 2), (23, 2), (25, 4), (26, 2), (27, 2),
    (28, 2), (35, 2), (37, 2), (38, 2), (40, 4), (41, 2),
    (43, 2), (64, 24), (65, 12), (77, 6), (81, 6), (85, 6),
    (113, 6), (136, 6), (159, 108), (160, 18), (162, 18), (163, 18),
    (164, 256), (165, 22), (166, 42), (168, 18), (169, 252), (170, 24),
    (171, 24), (172, 12), (173, 252), (174, 24), (175, 24), (176, 12),
    (177, 12), (179, 252), (180, 24), (181, 24), (182, 12), (183, 252),
    (184, 24), (185, 24), (186, 12), (187, 252), (188, 24), (189, 24),
    (190, 12), (191, 4), (193, 252), (194, 24), (195, 24), (196, 12),
    (197, 4), (199, 12), (200, 84), (201, 8), (202, 8), (203, 4),
    (226, 72), (228, 12), (230, 72), (232, 12), (246, 8), (255, 4),
    (259, 3), (260, 3), (273, 4), (277, 6), (278, 14), (289, 6),
    (290, 6), (291, 6), (292, 6), (303, 2), (304, 2), (305, 2),
    (309, 4), (310, 2), (311, 4), (312, 4), (313, 4), (315, 4),
    (317, 4), (319, 4), (323, 2), (327, 4), (343, 66), (344, 38),
    (345, 10), (346, 24), (348, 44), (349, 16), (350, 22), (352, 24),
    (353, 12), (356, 12), (360, 24), (361, 12), (364, 12), (367, 24),
    (368, 12), (372, 12), (376, 24), (377, 12), (380, 12), (384, 24),
    (385, 12), (388, 12), (392, 24), (393, 12), (396, 12), (400, 8),
    (401, 4), (404, 4), (408, 3), (409, 18), (410, 4), (411, 12),
    (412, 6), (413, 12), (414, 12), (415, 6), (416, 10)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node15_checked : check (⟨[(255, -1)], -1⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 30⟩ :: rows) node15 = true :=
  by decide +kernel

private def node3 : Refutation 314 :=
  .split 255 0 node4 node15

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node3_checked : check (⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 30⟩ :: rows) node3 = true :=
  Bool.and_eq_true_iff.mpr ⟨node4_checked, node15_checked⟩

private def node16 : Refutation 314 :=
  (.combination [
    (0, 164), (2, 12), (3, 6), (7, 1), (8, 1), (9, 1),
    (10, 1), (11, 1), (13, 1), (14, 1), (15, 1), (16, 1),
    (18, 1), (19, 1), (22, 1), (25, 1), (26, 1), (27, 1),
    (28, 1), (29, 1), (63, 12), (64, 6), (76, 3), (80, 3),
    (84, 3), (112, 3), (135, 3), (158, 54), (159, 9), (161, 9),
    (162, 9), (163, 117), (164, 21), (165, 21), (167, 9), (168, 126),
    (169, 12), (170, 12), (171, 6), (172, 126), (173, 12), (174, 12),
    (175, 6), (176, 6), (178, 136), (179, 12), (180, 13), (181, 6),
    (182, 126), (183, 12), (184, 12), (185, 6), (186, 126), (187, 12),
    (188, 12), (189, 6), (190, 1), (192, 126), (193, 12), (194, 12),
    (195, 6), (196, 4), (198, 3), (199, 21), (200, 2), (201, 2),
    (202, 1), (228, 36), (231, 6), (245, 2), (246, 3), (254, 1),
    (256, 3), (257, 4), (270, 1), (271, 1), (272, 2), (274, 1),
    (275, 2), (276, 3), (280, 1), (286, 1), (288, 3), (289, 3),
    (290, 3), (291, 3), (298, 1), (299, 1), (302, 1), (303, 1),
    (305, 1), (306, 1), (310, 1), (312, 1), (314, 1), (316, 1),
    (318, 1), (342, 75), (343, 54), (344, 33), (345, 12), (347, 54),
    (348, 33), (349, 33), (350, 12), (351, 12), (352, 6), (355, 6),
    (359, 12), (360, 6), (363, 6), (366, 12), (367, 6), (369, 3),
    (370, 2), (371, 6), (375, 12), (376, 6), (379, 6), (383, 12),
    (384, 6), (387, 6), (391, 12), (392, 6), (395, 6), (399, 2),
    (400, 1), (403, 1), (408, 6), (409, 4), (410, 3), (411, 3),
    (412, 6), (413, 6), (414, 3), (415, 4)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node16_checked : check (⟨[(235, -1)], -1⟩ :: ⟨[(224, 1)], 30⟩ :: rows) node16 = true :=
  by decide +kernel

private def node2 : Refutation 314 :=
  .split 235 0 node3 node16

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node2_checked : check (⟨[(224, 1)], 30⟩ :: rows) node2 = true :=
  Bool.and_eq_true_iff.mpr ⟨node3_checked, node16_checked⟩

private def node17 : Refutation 314 :=
  (.combination [
    (0, 24291578), (1, 30513200), (2, 13068760), (3, 914784), (5, 2195908), (6, 3110692),
    (7, 3720548), (8, 1829568), (9, 2195908), (10, 3110692), (14, 2195908), (15, 3110692),
    (20, 1281124), (21, 2195908), (23, 646932), (24, 2195908), (25, 3110692), (30, 1281124),
    (31, 2195908), (33, 646932), (35, 1281124), (36, 2195908), (38, 646932), (39, 280592),
    (40, 634192), (42, 18852), (43, 914784), (44, 914784), (45, 914784), (47, 914784),
    (48, 2495352), (49, 914784), (51, 1829568), (52, 914784), (53, 665784), (54, 1829568),
    (55, 914784), (56, 665784), (57, 914784), (59, 2495352), (62, 26910557), (63, 8809213),
    (64, 527694), (65, 495066), (66, 495066), (67, 2891532), (68, 429810), (69, 527694),
    (70, 1022760), (71, 1022760), (72, 2979417), (73, 957504), (74, 495066), (75, 527694),
    (76, 2841423), (77, 957504), (78, 495066), (79, 527694), (80, 2841423), (81, 957504),
    (83, 527694), (84, 495066), (85, 495066), (86, 406203), (87, 429810), (88, 940023),
    (89, 439809), (91, 1951509), (92, 7482), (94, 82737), (95, 444957), (96, 137994),
    (97, 2974269), (98, 7482), (100, 82737), (101, 444957), (102, 137994), (103, 2974269),
    (104, 7482), (106, 3013023), (107, 2485329), (109, 3953046), (110, 3953046), (111, 6432249),
    (112, 1915008), (113, 429810), (115, 1088016), (116, 1088016), (117, 2979417), (119, 495066),
    (120, 1022760), (122, 1891401), (124, 495066), (125, 1022760), (127, 1891401), (129, 957504),
    (131, 560322), (132, 560322), (133, 406203), (135, 9999), (137, 517695), (138, 2901531),
    (140, 1032759), (141, 505065), (142, 2045520), (144, 4947051), (145, 1907526), (146, 1032759),
    (147, 505065), (148, 2045520), (149, 4947051), (150, 1907526), (151, 2055519), (152, 1527825),
    (153, 2045520), (154, 2045520), (155, 4947051), (157, 108832314), (158, 19656484), (160, 22400836),
    (161, 22400836), (162, 286825980), (163, 27316760), (164, 27316760), (165, 13658380), (166, 22400836),
    (167, 280033194), (168, 26669828), (169, 26669828), (170, 13334914), (171, 280033194), (172, 26669828),
    (173, 26669828), (174, 13334914), (175, 16265200), (177, 308840628), (178, 36666752), (179, 33355436),
    (180, 11710744), (181, 280885188), (182, 33257552), (183, 30287156), (184, 10687984), (185, 280885188),
    (186, 33257552), (187, 30287156), (188, 10687984), (189, 3675272), (190, 2787470), (191, 288465804),
    (192, 33257552), (193, 30616748), (194, 11347168), (195, 10324408), (197, 10324408), (198, 302688072),
    (199, 40743608), (200, 24835040), (201, 8078056), (218, 11881584), (219, 4061196), (220, 12770376),
    (221, 4785526), (222, 11881584), (223, 6502020), (226, 3063934), (247, 1524640), (249, 1524640),
    (250, 1524640), (253, 4391816), (259, 2051184), (260, 221616), (262, 2495352), (263, 7229640),
    (264, 304928), (265, 1829568), (266, 3861666), (268, 1606288), (270, 2380776), (271, 6321570),
    (272, 1721592), (273, 2380776), (274, 6321570), (286, 3736188), (287, 8895762), (288, 9099528),
    (289, 9099528), (290, 9016791), (292, 1022760), (293, 1022760), (294, 1907526), (295, 957504),
    (296, 1485198), (297, 1829568), (298, 1829568), (301, 1829568), (302, 1829568), (304, 1829568),
    (305, 1829568), (307, 2476500), (308, 2476500), (309, 2476500), (311, 5916456), (313, 6221384),
    (315, 6221384), (317, 6221384), (318, 1829568), (320, 1829568), (321, 6221384), (323, 1829568),
    (324, 1829568), (325, 6221384), (327, 3744884), (332, 1907526), (333, 1907526), (337, 65256),
    (339, 65256), (341, 27316760), (342, 13658380), (346, 13658380), (350, 26669828), (351, 13334914),
    (354, 13334914), (358, 26669828), (359, 13334914), (362, 13334914), (365, 63157280), (366, 41512588),
    (367, 19867896), (368, 9933948), (370, 38201272), (371, 16556580), (372, 13245264), (374, 57020720),
    (375, 37421548), (376, 17822376), (377, 8911188), (378, 34451152), (379, 14851980), (380, 11881584),
    (382, 57020720), (383, 37421548), (384, 17822376), (385, 8911188), (386, 34451152), (387, 14851980),
    (388, 11881584), (390, 54383984), (391, 35114404), (392, 15844824), (393, 7922412), (394, 32473600),
    (395, 13204020), (396, 10563216), (398, 50871824), (399, 34114840), (400, 17357856), (401, 8678928),
    (402, 25435912), (403, 8678928), (405, 4331064), (407, 15108628), (408, 26343280), (409, 26343280),
    (410, 6628495), (411, 10321540), (412, 10321540), (413, 7337272), (414, 22059704)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node17_checked : check (⟨[(224, -1)], -31⟩ :: rows) node17 = true :=
  by decide +kernel

private def certificate : Refutation 314 :=
  .split 224 30 node2 node17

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
  | false => {0, 1, 2, 4, 11}
  | true => {7, 13, 14}

private def exposures : List (Bool × Q9MonochromaticProfiles.Mask) := [(false, 0), (false, 1), (false, 2), (false, 4), (false, 11), (true, 13), (true, 14), (true, 7)]

private def columns : Vector Q9ProfileRows.Variable 314 :=
  ⟨profileColumns layout exposures, by decide +kernel⟩

private def specs : List Spec := [
  .chosenSum false true,
  .oppositeSum false true,
  .freeSum false true,
  .edgeSum false 2 false,
  .edgeSum false 3 false,
  .chosenDegree false 0 false,
  .oppositeDegree false 0 true,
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
  .edgeSource false 7 3,
  .oppositeDegree false 8 false,
  .chosenDegree false 9 true,
  .chosenDegree false 10 true,
  .oppositeDegree false 11 true,
  .oppositeDegree false 11 false,
  .edgeTarget false 11 2,
  .chosenDegree false 12 true,
  .oppositeDegree false 12 false,
  .chosenDegree false 13 true,
  .oppositeDegree false 13 false,
  .edgeSource false 13 1,
  .chosenDegree false 14 true,
  .oppositeDegree false 14 false,
  .edgeSource false 14 0,
  .chosenDegree false 15 true,
  .chosenDegree false 15 false,
  .oppositeDegree false 15 false,
  .edgeTarget false 15 0,
  .edgeTarget false 15 1,
  .chosenSum true true,
  .oppositeSum true true,
  .freeSum true false,
  .edgeSum true 0 true,
  .edgeSum true 1 true,
  .edgeSum true 2 true,
  .edgeSum true 3 true,
  .chosenDegree true 0 false,
  .edgeTarget true 0 0,
  .edgeTarget true 0 1,
  .edgeTarget true 0 2,
  .edgeSource true 0 3,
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
  .edgeTarget true 3 0,
  .edgeTarget true 3 1,
  .edgeSource true 3 2,
  .edgeTarget true 3 3,
  .chosenDegree true 4 true,
  .oppositeDegree true 4 true,
  .edgeSource true 4 1,
  .edgeTarget true 4 2,
  .edgeSource true 4 3,
  .chosenDegree true 5 true,
  .chosenDegree true 5 false,
  .oppositeDegree true 5 false,
  .edgeTarget true 5 0,
  .edgeTarget true 5 2,
  .edgeSource true 5 3,
  .chosenDegree true 6 true,
  .chosenDegree true 6 false,
  .oppositeDegree true 6 false,
  .edgeTarget true 6 1,
  .edgeTarget true 6 2,
  .edgeSource true 6 3,
  .chosenDegree true 7 true,
  .chosenDegree true 7 false,
  .oppositeDegree true 7 true,
  .oppositeDegree true 7 false,
  .edgeTarget true 7 0,
  .edgeTarget true 7 1,
  .edgeTarget true 7 2,
  .edgeTarget true 7 3,
  .chosenDegree true 8 true,
  .oppositeDegree true 8 false,
  .edgeSource true 8 0,
  .edgeSource true 8 1,
  .edgeSource true 8 2,
  .edgeTarget true 8 3,
  .chosenDegree true 9 true,
  .oppositeDegree true 9 false,
  .edgeTarget true 9 1,
  .edgeSource true 9 2,
  .edgeTarget true 9 3,
  .chosenDegree true 10 true,
  .oppositeDegree true 10 false,
  .edgeTarget true 10 1,
  .edgeSource true 10 2,
  .edgeTarget true 10 3,
  .chosenDegree true 11 true,
  .oppositeDegree true 11 false,
  .edgeSource true 11 0,
  .edgeSource true 11 1,
  .edgeSource true 11 2,
  .edgeSource true 11 3,
  .chosenDegree true 12 false,
  .oppositeDegree true 12 true,
  .oppositeDegree true 12 false,
  .edgeTarget true 12 2,
  .edgeTarget true 12 3,
  .chosenDegree true 13 false,
  .oppositeDegree true 13 true,
  .edgeTarget true 13 0,
  .edgeTarget true 13 1,
  .edgeTarget true 13 2,
  .edgeTarget true 13 3,
  .chosenDegree true 14 false,
  .oppositeDegree true 14 true,
  .edgeTarget true 14 1,
  .edgeTarget true 14 2,
  .edgeTarget true 14 3,
  .chosenDegree true 15 false,
  .oppositeDegree true 15 true,
  .edgeSource true 15 0,
  .edgeSource true 15 1,
  .edgeTarget true 15 2,
  .edgeSource true 15 3,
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
  .mixedOneHot 9 false,
  .mixedChosen false 9 false,
  .mixedChosen true 9 false,
  .mixedOpposite 9,
  .mixedOneHot 10 false,
  .mixedChosen false 10 false,
  .mixedChosen true 10 false,
  .mixedOpposite 10,
  .totalCap 11,
  .exposedJoint false 11,
  .mixedOneHot 12 false,
  .mixedChosen false 12 false,
  .mixedChosen true 12 false,
  .mixedOpposite 12,
  .totalCap 13,
  .exposedJoint true 13,
  .totalCap 14,
  .mixedOneHot 15 false,
  .mixedChosen false 15 false,
  .mixedChosen true 15 false,
  .mixedOpposite 15,
  .exposureLink false 0 3,
  .exposureCap false 0,
  .exposureLink false 1 3,
  .exposureLink false 1 1,
  .exposureLink false 1 2,
  .exposureCap false 1,
  .exposureLink false 2 0,
  .exposureLink false 2 2,
  .exposureCap false 2,
  .exposureLink false 4 3,
  .exposureLink false 4 1,
  .exposureCap false 4,
  .exposureLink false 11 1,
  .exposureLink false 11 0,
  .exposureLink false 11 3,
  .exposureCap false 11,
  .exposureLink true 13 2,
  .exposureLink true 13 0,
  .exposureLink true 13 1,
  .exposureCap true 13,
  .exposureLink true 14 2,
  .exposureLink true 14 1,
  .exposureLink true 14 3,
  .exposureLink true 14 0,
  .exposureCap true 14,
  .exposureLink true 7 2,
  .exposureLink true 7 0,
  .exposureLink true 7 3,
  .exposureCap true 7,
  .midpointBank 1 7 5 2 1,
  .midpointBank 2 7 6 2 0,
  .midpointBank 4 7 5 0 1,
  .midpointBank 4 7 6 1 0,
  .midpointJoint 1 13 9 3 2,
  .midpointJoint 1 13 5 2 3,
  .midpointJoint 1 7 5 2 1,
  .midpointJoint 2 14 6 2 3,
  .midpointJoint 2 7 6 2 0,
  .midpointJoint 4 13 5 0 3,
  .midpointJoint 4 14 12 3 1,
  .midpointJoint 4 14 6 1 3,
  .midpointJoint 11 13 9 1 2,
  .midpointJoint 11 13 15 2 1,
  .midpointJoint 11 14 15 2 0,
  .midpointJoint 11 7 15 2 3,
  .edgeOverlap false 1 0,
  .crossOpposite false 1 1,
  .edgeOverlap false 2 1,
  .edgeOverlap false 4 2,
  .crossOpposite false 4 3,
  .crossOpposite false 11 2,
  .edgeOverlap false 11 3,
  .crossOpposite false 11 3,
  .mixedFree false 3,
  .mixedFiveOpposite false 3,
  .mixedFree false 6,
  .mixedFiveOpposite false 6,
  .mixedFree false 8,
  .mixedFiveOpposite false 8,
  .receiver false 12,
  .mixedFree false 15,
  .receiver false 15,
  .exposedFree false 0 3,
  .exposedFree false 11 0,
  .exposedForeign false 11 0,
  .crossOpposite true 7 1,
  .crossOpposite true 7 2,
  .crossOpposite true 13 0,
  .crossOpposite true 13 2,
  .crossOpposite true 13 3,
  .crossOpposite true 14 1,
  .crossOpposite true 14 2,
  .crossOpposite true 14 3,
  .mixedFree true 3,
  .receiver true 3,
  .receiver true 5,
  .receiver true 6,
  .receiver true 8,
  .receiver true 9,
  .receiver true 10,
  .receiver true 12,
  .exposedForeign true 7 0,
  .chosenLowerMixed true 5,
  .chosenLowerMixed true 8,
  .chosenLowerMixed true 12,
  .nonneg (.opposite true 0),
  .nonneg (.opposite true 1),
  .nonneg (.opposite true 2),
  .nonneg (.opposite true 4),
  .nonneg (.opposite true 11),
  .nonneg (.free true 1),
  .nonneg (.free true 2),
  .nonneg (.free true 4),
  .nonneg (.free true 8),
  .nonneg (.free true 11),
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
  .nonneg (.edge false 8 3),
  .nonneg (.edge false 9 1),
  .nonneg (.edge false 9 3),
  .nonneg (.edge false 10 0),
  .nonneg (.edge false 10 3),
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
  .nonneg (.edge false 15 2),
  .nonneg (.edge false 15 3),
  .nonneg (.edge true 3 0),
  .nonneg (.edge true 3 1),
  .nonneg (.edge true 3 3),
  .nonneg (.edge true 5 0),
  .nonneg (.edge true 5 1),
  .nonneg (.edge true 6 0),
  .nonneg (.edge true 6 1),
  .nonneg (.edge true 8 3),
  .nonneg (.edge true 9 1),
  .nonneg (.edge true 9 3),
  .nonneg (.edge true 10 0),
  .nonneg (.edge true 10 3),
  .nonneg (.edge true 12 0),
  .nonneg (.mix 3 1 1),
  .nonneg (.mix 3 1 2),
  .nonneg (.mix 3 1 3),
  .nonneg (.mix 3 1 4),
  .nonneg (.mix 3 1 5),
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
  .nonneg (.mix 8 1 1),
  .nonneg (.mix 8 1 2),
  .nonneg (.mix 8 1 3),
  .nonneg (.mix 8 1 4),
  .nonneg (.mix 8 1 5),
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
  .nonneg (.mix 15 1 1),
  .nonneg (.mix 15 1 2),
  .nonneg (.mix 15 1 3),
  .nonneg (.mix 15 1 4),
  .nonneg (.mix 15 2 1),
  .nonneg (.mix 15 2 2),
  .nonneg (.mix 15 3 1),
  .nonneg (.mix 15 4 1),
  .chosenUpperMixed false 6,
  .chosenZero false 7,
  .chosenZero false 13,
  .chosenZero false 14,
  .chosenZero true 0,
  .chosenZero true 1,
  .chosenZero true 2,
  .chosenZero true 4,
  .chosenZero true 11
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

end Q9DisconnectedEightReplay37
