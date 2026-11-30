/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9DisconnectedEightReplay14
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact integer refutation for a disconnected eight-pure representative. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9IntegerProfileReplay
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9DisconnectedRowCatalogue

-- Generated from disconnected-exact.jsonl line 14 by generate.py.
-- Pure false masks [0, 1, 2, 3, 4, 9, 12] and pure true masks [15].
-- Row comments name the source and its explicit colour, mask and axis arguments.
-- Lean checks the annotations against the exact sparse rows and layout.

/-! Verified row and integer certificates for a transverse orbit representative. -/

set_option autoImplicit false

namespace Q9DisconnectedEightReplay14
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
  -- 4 matrix[4] upper · Q9ProfileRows.edge_sum(false, 1) [equality, left ≤ right]
  ⟨[(97, 1), (101, 1), (105, 1), (109, 1), (113, 1), (117, 1), (121, 1), (125, 1), (129, 1), (133, 1), (137, 1), (141, 1), (145, 1), (149, 1), (153, 1), (157, 1), (224, -1)], 0⟩,
  -- 5 matrix[5] upper · Q9ProfileRows.edge_sum(false, 2) [equality, left ≤ right]
  ⟨[(98, 1), (102, 1), (106, 1), (110, 1), (114, 1), (118, 1), (122, 1), (126, 1), (130, 1), (134, 1), (138, 1), (142, 1), (146, 1), (150, 1), (154, 1), (158, 1), (224, -1)], 0⟩,
  -- 6 matrix[6] upper · Q9ProfileRows.edge_sum(false, 3) [equality, left ≤ right]
  ⟨[(99, 1), (103, 1), (107, 1), (111, 1), (115, 1), (119, 1), (123, 1), (127, 1), (131, 1), (135, 1), (139, 1), (143, 1), (147, 1), (151, 1), (155, 1), (159, 1), (224, -1)], 0⟩,
  -- 7 matrix[7] upper · Q9ProfileRows.chosen_degree(false, 0) [equality, left ≤ right]
  ⟨[(0, 3), (64, -1), (96, -1), (97, -1), (98, -1), (99, -1)], 0⟩,
  -- 8 matrix[8] lower · Q9ProfileRows.opposite_degree(false, 0) [equality, right ≤ left]
  ⟨[(32, -3), (64, 1), (100, 1), (105, 1), (114, 1), (131, 1)], 0⟩,
  -- 9 matrix[22] upper · Q9ProfileRows.edge_target(false, 0, 3)
  ⟨[(40, -1), (99, 1)], 0⟩,
  -- 10 matrix[25] upper · Q9ProfileRows.chosen_degree(false, 1) [equality, left ≤ right]
  ⟨[(1, 3), (65, -1), (100, -1), (101, -1), (102, -1), (103, -1)], 0⟩,
  -- 11 matrix[26] lower · Q9ProfileRows.opposite_degree(false, 1) [equality, right ≤ left]
  ⟨[(33, -3), (65, 1), (96, 1), (109, 1), (118, 1), (135, 1)], 0⟩,
  -- 12 matrix[36] upper · Q9ProfileRows.edge_target(false, 1, 2)
  ⟨[(37, -1), (102, 1)], 0⟩,
  -- 13 matrix[40] upper · Q9ProfileRows.edge_target(false, 1, 3)
  ⟨[(41, -1), (103, 1)], 0⟩,
  -- 14 matrix[43] upper · Q9ProfileRows.chosen_degree(false, 2) [equality, left ≤ right]
  ⟨[(2, 3), (66, -1), (104, -1), (105, -1), (106, -1), (107, -1)], 0⟩,
  -- 15 matrix[44] lower · Q9ProfileRows.opposite_degree(false, 2) [equality, right ≤ left]
  ⟨[(34, -3), (66, 1), (97, 1), (108, 1), (122, 1), (139, 1)], 0⟩,
  -- 16 matrix[54] upper · Q9ProfileRows.edge_target(false, 2, 2)
  ⟨[(38, -1), (106, 1)], 0⟩,
  -- 17 matrix[58] upper · Q9ProfileRows.edge_target(false, 2, 3)
  ⟨[(42, -1), (107, 1)], 0⟩,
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
  -- 24 matrix[82] upper · Q9ProfileRows.edge_target(false, 4, 0)
  ⟨[(37, -1), (112, 1)], 0⟩,
  -- 25 matrix[86] upper · Q9ProfileRows.edge_target(false, 4, 1)
  ⟨[(38, -1), (113, 1)], 0⟩,
  -- 26 matrix[97] lower · Q9ProfileRows.chosen_degree(false, 5) [equality, right ≤ left]
  ⟨[(5, -3), (69, 1), (116, 1), (117, 1), (118, 1), (119, 1)], 0⟩,
  -- 27 matrix[97] upper · Q9ProfileRows.chosen_degree(false, 5) [equality, left ≤ right]
  ⟨[(5, 3), (69, -1), (116, -1), (117, -1), (118, -1), (119, -1)], 0⟩,
  -- 28 matrix[98] lower · Q9ProfileRows.opposite_degree(false, 5) [equality, right ≤ left]
  ⟨[(37, -3), (69, 1), (102, 1), (112, 1), (125, 1), (151, 1)], 0⟩,
  -- 29 matrix[115] lower · Q9ProfileRows.chosen_degree(false, 6) [equality, right ≤ left]
  ⟨[(6, -3), (70, 1), (120, 1), (121, 1), (122, 1), (123, 1)], 0⟩,
  -- 30 matrix[115] upper · Q9ProfileRows.chosen_degree(false, 6) [equality, left ≤ right]
  ⟨[(6, 3), (70, -1), (120, -1), (121, -1), (122, -1), (123, -1)], 0⟩,
  -- 31 matrix[116] lower · Q9ProfileRows.opposite_degree(false, 6) [equality, right ≤ left]
  ⟨[(38, -3), (70, 1), (106, 1), (113, 1), (124, 1), (155, 1)], 0⟩,
  -- 32 matrix[116] upper · Q9ProfileRows.opposite_degree(false, 6) [equality, left ≤ right]
  ⟨[(38, 3), (70, -1), (106, -1), (113, -1), (124, -1), (155, -1)], 0⟩,
  -- 33 matrix[133] lower · Q9ProfileRows.chosen_degree(false, 7) [equality, right ≤ left]
  ⟨[(7, -3), (71, 1), (124, 1), (125, 1), (126, 1), (127, 1)], 0⟩,
  -- 34 matrix[133] upper · Q9ProfileRows.chosen_degree(false, 7) [equality, left ≤ right]
  ⟨[(7, 3), (71, -1), (124, -1), (125, -1), (126, -1), (127, -1)], 0⟩,
  -- 35 matrix[134] lower · Q9ProfileRows.opposite_degree(false, 7) [equality, right ≤ left]
  ⟨[(39, -3), (71, 1), (110, 1), (117, 1), (120, 1), (159, 1)], 0⟩,
  -- 36 matrix[134] upper · Q9ProfileRows.opposite_degree(false, 7) [equality, left ≤ right]
  ⟨[(39, 3), (71, -1), (110, -1), (117, -1), (120, -1), (159, -1)], 0⟩,
  -- 37 matrix[151] upper · Q9ProfileRows.chosen_degree(false, 8) [equality, left ≤ right]
  ⟨[(8, 3), (72, -1), (128, -1), (129, -1), (130, -1), (131, -1)], 0⟩,
  -- 38 matrix[152] lower · Q9ProfileRows.opposite_degree(false, 8) [equality, right ≤ left]
  ⟨[(40, -3), (72, 1), (99, 1), (132, 1), (137, 1), (146, 1)], 0⟩,
  -- 39 matrix[157] upper · Q9ProfileRows.edge_source(false, 8, 1)
  ⟨[(8, -1), (129, 1)], 0⟩,
  -- 40 matrix[169] upper · Q9ProfileRows.chosen_degree(false, 9) [equality, left ≤ right]
  ⟨[(9, 3), (73, -1), (132, -1), (133, -1), (134, -1), (135, -1)], 0⟩,
  -- 41 matrix[170] lower · Q9ProfileRows.opposite_degree(false, 9) [equality, right ≤ left]
  ⟨[(41, -3), (73, 1), (103, 1), (128, 1), (141, 1), (150, 1)], 0⟩,
  -- 42 matrix[176] upper · Q9ProfileRows.edge_target(false, 9, 1)
  ⟨[(43, -1), (133, 1)], 0⟩,
  -- 43 matrix[180] upper · Q9ProfileRows.edge_target(false, 9, 2)
  ⟨[(45, -1), (134, 1)], 0⟩,
  -- 44 matrix[187] lower · Q9ProfileRows.chosen_degree(false, 10) [equality, right ≤ left]
  ⟨[(10, -3), (74, 1), (136, 1), (137, 1), (138, 1), (139, 1)], 0⟩,
  -- 45 matrix[188] upper · Q9ProfileRows.opposite_degree(false, 10) [equality, left ≤ right]
  ⟨[(42, 3), (74, -1), (107, -1), (129, -1), (140, -1), (154, -1)], 0⟩,
  -- 46 matrix[205] lower · Q9ProfileRows.chosen_degree(false, 11) [equality, right ≤ left]
  ⟨[(11, -3), (75, 1), (140, 1), (141, 1), (142, 1), (143, 1)], 0⟩,
  -- 47 matrix[206] upper · Q9ProfileRows.opposite_degree(false, 11) [equality, left ≤ right]
  ⟨[(43, 3), (75, -1), (111, -1), (133, -1), (136, -1), (158, -1)], 0⟩,
  -- 48 matrix[223] lower · Q9ProfileRows.chosen_degree(false, 12) [equality, right ≤ left]
  ⟨[(12, -3), (76, 1), (144, 1), (145, 1), (146, 1), (147, 1)], 0⟩,
  -- 49 matrix[224] lower · Q9ProfileRows.opposite_degree(false, 12) [equality, right ≤ left]
  ⟨[(44, -3), (76, 1), (115, 1), (130, 1), (148, 1), (153, 1)], 0⟩,
  -- 50 matrix[224] upper · Q9ProfileRows.opposite_degree(false, 12) [equality, left ≤ right]
  ⟨[(44, 3), (76, -1), (115, -1), (130, -1), (148, -1), (153, -1)], 0⟩,
  -- 51 matrix[226] upper · Q9ProfileRows.edge_target(false, 12, 0)
  ⟨[(45, -1), (144, 1)], 0⟩,
  -- 52 matrix[230] upper · Q9ProfileRows.edge_target(false, 12, 1)
  ⟨[(46, -1), (145, 1)], 0⟩,
  -- 53 matrix[241] lower · Q9ProfileRows.chosen_degree(false, 13) [equality, right ≤ left]
  ⟨[(13, -3), (77, 1), (148, 1), (149, 1), (150, 1), (151, 1)], 0⟩,
  -- 54 matrix[242] upper · Q9ProfileRows.opposite_degree(false, 13) [equality, left ≤ right]
  ⟨[(45, 3), (77, -1), (119, -1), (134, -1), (144, -1), (157, -1)], 0⟩,
  -- 55 matrix[248] upper · Q9ProfileRows.edge_target(false, 13, 1)
  ⟨[(47, -1), (149, 1)], 0⟩,
  -- 56 matrix[259] lower · Q9ProfileRows.chosen_degree(false, 14) [equality, right ≤ left]
  ⟨[(14, -3), (78, 1), (152, 1), (153, 1), (154, 1), (155, 1)], 0⟩,
  -- 57 matrix[260] upper · Q9ProfileRows.opposite_degree(false, 14) [equality, left ≤ right]
  ⟨[(46, 3), (78, -1), (123, -1), (138, -1), (145, -1), (156, -1)], 0⟩,
  -- 58 matrix[262] upper · Q9ProfileRows.edge_target(false, 14, 0)
  ⟨[(47, -1), (152, 1)], 0⟩,
  -- 59 matrix[277] lower · Q9ProfileRows.chosen_degree(false, 15) [equality, right ≤ left]
  ⟨[(15, -3), (79, 1), (156, 1), (157, 1), (158, 1), (159, 1)], 0⟩,
  -- 60 matrix[278] upper · Q9ProfileRows.opposite_degree(false, 15) [equality, left ≤ right]
  ⟨[(47, 3), (79, -1), (127, -1), (142, -1), (149, -1), (152, -1)], 0⟩,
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
  -- 69 matrix[303] lower · Q9ProfileRows.opposite_degree(true, 0) [equality, right ≤ left]
  ⟨[(48, -3), (80, 1), (164, 1), (169, 1), (178, 1), (195, 1)], 0⟩,
  -- 70 matrix[305] upper · Q9ProfileRows.edge_target(true, 0, 0)
  ⟨[(49, -1), (160, 1)], 0⟩,
  -- 71 matrix[309] upper · Q9ProfileRows.edge_target(true, 0, 1)
  ⟨[(50, -1), (161, 1)], 0⟩,
  -- 72 matrix[313] upper · Q9ProfileRows.edge_target(true, 0, 2)
  ⟨[(52, -1), (162, 1)], 0⟩,
  -- 73 matrix[316] upper · Q9ProfileRows.edge_source(true, 0, 3)
  ⟨[(16, -1), (163, 1)], 0⟩,
  -- 74 matrix[320] upper · Q9ProfileRows.chosen_degree(true, 1) [equality, left ≤ right]
  ⟨[(17, 3), (81, -1), (164, -1), (165, -1), (166, -1), (167, -1)], 0⟩,
  -- 75 matrix[321] lower · Q9ProfileRows.opposite_degree(true, 1) [equality, right ≤ left]
  ⟨[(49, -3), (81, 1), (160, 1), (173, 1), (182, 1), (199, 1)], 0⟩,
  -- 76 matrix[323] upper · Q9ProfileRows.edge_target(true, 1, 0)
  ⟨[(48, -1), (164, 1)], 0⟩,
  -- 77 matrix[327] upper · Q9ProfileRows.edge_target(true, 1, 1)
  ⟨[(51, -1), (165, 1)], 0⟩,
  -- 78 matrix[330] upper · Q9ProfileRows.edge_source(true, 1, 2)
  ⟨[(17, -1), (166, 1)], 0⟩,
  -- 79 matrix[334] upper · Q9ProfileRows.edge_source(true, 1, 3)
  ⟨[(17, -1), (167, 1)], 0⟩,
  -- 80 matrix[335] upper · Q9ProfileRows.edge_target(true, 1, 3)
  ⟨[(57, -1), (167, 1)], 0⟩,
  -- 81 matrix[338] upper · Q9ProfileRows.chosen_degree(true, 2) [equality, left ≤ right]
  ⟨[(18, 3), (82, -1), (168, -1), (169, -1), (170, -1), (171, -1)], 0⟩,
  -- 82 matrix[339] lower · Q9ProfileRows.opposite_degree(true, 2) [equality, right ≤ left]
  ⟨[(50, -3), (82, 1), (161, 1), (172, 1), (186, 1), (203, 1)], 0⟩,
  -- 83 matrix[341] upper · Q9ProfileRows.edge_target(true, 2, 0)
  ⟨[(51, -1), (168, 1)], 0⟩,
  -- 84 matrix[345] upper · Q9ProfileRows.edge_target(true, 2, 1)
  ⟨[(48, -1), (169, 1)], 0⟩,
  -- 85 matrix[348] upper · Q9ProfileRows.edge_source(true, 2, 2)
  ⟨[(18, -1), (170, 1)], 0⟩,
  -- 86 matrix[352] upper · Q9ProfileRows.edge_source(true, 2, 3)
  ⟨[(18, -1), (171, 1)], 0⟩,
  -- 87 matrix[356] upper · Q9ProfileRows.chosen_degree(true, 3) [equality, left ≤ right]
  ⟨[(19, 3), (83, -1), (172, -1), (173, -1), (174, -1), (175, -1)], 0⟩,
  -- 88 matrix[357] lower · Q9ProfileRows.opposite_degree(true, 3) [equality, right ≤ left]
  ⟨[(51, -3), (83, 1), (165, 1), (168, 1), (190, 1), (207, 1)], 0⟩,
  -- 89 matrix[363] upper · Q9ProfileRows.edge_target(true, 3, 1)
  ⟨[(49, -1), (173, 1)], 0⟩,
  -- 90 matrix[366] upper · Q9ProfileRows.edge_source(true, 3, 2)
  ⟨[(19, -1), (174, 1)], 0⟩,
  -- 91 matrix[370] upper · Q9ProfileRows.edge_source(true, 3, 3)
  ⟨[(19, -1), (175, 1)], 0⟩,
  -- 92 matrix[374] lower · Q9ProfileRows.chosen_degree(true, 4) [equality, right ≤ left]
  ⟨[(20, -3), (84, 1), (176, 1), (177, 1), (178, 1), (179, 1)], 0⟩,
  -- 93 matrix[376] upper · Q9ProfileRows.edge_source(true, 4, 0)
  ⟨[(20, -1), (176, 1)], 0⟩,
  -- 94 matrix[380] upper · Q9ProfileRows.edge_source(true, 4, 1)
  ⟨[(20, -1), (177, 1)], 0⟩,
  -- 95 matrix[385] upper · Q9ProfileRows.edge_target(true, 4, 2)
  ⟨[(48, -1), (178, 1)], 0⟩,
  -- 96 matrix[388] upper · Q9ProfileRows.edge_source(true, 4, 3)
  ⟨[(20, -1), (179, 1)], 0⟩,
  -- 97 matrix[389] upper · Q9ProfileRows.edge_target(true, 4, 3)
  ⟨[(60, -1), (179, 1)], 0⟩,
  -- 98 matrix[392] lower · Q9ProfileRows.chosen_degree(true, 5) [equality, right ≤ left]
  ⟨[(21, -3), (85, 1), (180, 1), (181, 1), (182, 1), (183, 1)], 0⟩,
  -- 99 matrix[393] upper · Q9ProfileRows.opposite_degree(true, 5) [equality, left ≤ right]
  ⟨[(53, 3), (85, -1), (166, -1), (176, -1), (189, -1), (215, -1)], 0⟩,
  -- 100 matrix[406] upper · Q9ProfileRows.edge_source(true, 5, 3)
  ⟨[(21, -1), (183, 1)], 0⟩,
  -- 101 matrix[410] lower · Q9ProfileRows.chosen_degree(true, 6) [equality, right ≤ left]
  ⟨[(22, -3), (86, 1), (184, 1), (185, 1), (186, 1), (187, 1)], 0⟩,
  -- 102 matrix[411] upper · Q9ProfileRows.opposite_degree(true, 6) [equality, left ≤ right]
  ⟨[(54, 3), (86, -1), (170, -1), (177, -1), (188, -1), (219, -1)], 0⟩,
  -- 103 matrix[412] upper · Q9ProfileRows.edge_source(true, 6, 0)
  ⟨[(22, -1), (184, 1)], 0⟩,
  -- 104 matrix[417] upper · Q9ProfileRows.edge_target(true, 6, 1)
  ⟨[(52, -1), (185, 1)], 0⟩,
  -- 105 matrix[421] upper · Q9ProfileRows.edge_target(true, 6, 2)
  ⟨[(50, -1), (186, 1)], 0⟩,
  -- 106 matrix[424] upper · Q9ProfileRows.edge_source(true, 6, 3)
  ⟨[(22, -1), (187, 1)], 0⟩,
  -- 107 matrix[428] lower · Q9ProfileRows.chosen_degree(true, 7) [equality, right ≤ left]
  ⟨[(23, -3), (87, 1), (188, 1), (189, 1), (190, 1), (191, 1)], 0⟩,
  -- 108 matrix[429] upper · Q9ProfileRows.opposite_degree(true, 7) [equality, left ≤ right]
  ⟨[(55, 3), (87, -1), (174, -1), (181, -1), (184, -1), (223, -1)], 0⟩,
  -- 109 matrix[434] upper · Q9ProfileRows.edge_source(true, 7, 1)
  ⟨[(23, -1), (189, 1)], 0⟩,
  -- 110 matrix[435] upper · Q9ProfileRows.edge_target(true, 7, 1)
  ⟨[(53, -1), (189, 1)], 0⟩,
  -- 111 matrix[439] upper · Q9ProfileRows.edge_target(true, 7, 2)
  ⟨[(51, -1), (190, 1)], 0⟩,
  -- 112 matrix[446] lower · Q9ProfileRows.chosen_degree(true, 8) [equality, right ≤ left]
  ⟨[(24, -3), (88, 1), (192, 1), (193, 1), (194, 1), (195, 1)], 0⟩,
  -- 113 matrix[447] upper · Q9ProfileRows.opposite_degree(true, 8) [equality, left ≤ right]
  ⟨[(56, 3), (88, -1), (163, -1), (196, -1), (201, -1), (210, -1)], 0⟩,
  -- 114 matrix[449] upper · Q9ProfileRows.edge_target(true, 8, 0)
  ⟨[(57, -1), (192, 1)], 0⟩,
  -- 115 matrix[457] upper · Q9ProfileRows.edge_target(true, 8, 2)
  ⟨[(60, -1), (194, 1)], 0⟩,
  -- 116 matrix[461] upper · Q9ProfileRows.edge_target(true, 8, 3)
  ⟨[(48, -1), (195, 1)], 0⟩,
  -- 117 matrix[464] lower · Q9ProfileRows.chosen_degree(true, 9) [equality, right ≤ left]
  ⟨[(25, -3), (89, 1), (196, 1), (197, 1), (198, 1), (199, 1)], 0⟩,
  -- 118 matrix[466] upper · Q9ProfileRows.edge_source(true, 9, 0)
  ⟨[(25, -1), (196, 1)], 0⟩,
  -- 119 matrix[470] upper · Q9ProfileRows.edge_source(true, 9, 1)
  ⟨[(25, -1), (197, 1)], 0⟩,
  -- 120 matrix[474] upper · Q9ProfileRows.edge_source(true, 9, 2)
  ⟨[(25, -1), (198, 1)], 0⟩,
  -- 121 matrix[479] upper · Q9ProfileRows.edge_target(true, 9, 3)
  ⟨[(49, -1), (199, 1)], 0⟩,
  -- 122 matrix[482] lower · Q9ProfileRows.chosen_degree(true, 10) [equality, right ≤ left]
  ⟨[(26, -3), (90, 1), (200, 1), (201, 1), (202, 1), (203, 1)], 0⟩,
  -- 123 matrix[483] upper · Q9ProfileRows.opposite_degree(true, 10) [equality, left ≤ right]
  ⟨[(58, 3), (90, -1), (171, -1), (193, -1), (204, -1), (218, -1)], 0⟩,
  -- 124 matrix[484] upper · Q9ProfileRows.edge_source(true, 10, 0)
  ⟨[(26, -1), (200, 1)], 0⟩,
  -- 125 matrix[488] upper · Q9ProfileRows.edge_source(true, 10, 1)
  ⟨[(26, -1), (201, 1)], 0⟩,
  -- 126 matrix[489] upper · Q9ProfileRows.edge_target(true, 10, 1)
  ⟨[(56, -1), (201, 1)], 0⟩,
  -- 127 matrix[492] upper · Q9ProfileRows.edge_source(true, 10, 2)
  ⟨[(26, -1), (202, 1)], 0⟩,
  -- 128 matrix[497] upper · Q9ProfileRows.edge_target(true, 10, 3)
  ⟨[(50, -1), (203, 1)], 0⟩,
  -- 129 matrix[500] lower · Q9ProfileRows.chosen_degree(true, 11) [equality, right ≤ left]
  ⟨[(27, -3), (91, 1), (204, 1), (205, 1), (206, 1), (207, 1)], 0⟩,
  -- 130 matrix[500] upper · Q9ProfileRows.chosen_degree(true, 11) [equality, left ≤ right]
  ⟨[(27, 3), (91, -1), (204, -1), (205, -1), (206, -1), (207, -1)], 0⟩,
  -- 131 matrix[501] upper · Q9ProfileRows.opposite_degree(true, 11) [equality, left ≤ right]
  ⟨[(59, 3), (91, -1), (175, -1), (197, -1), (200, -1), (222, -1)], 0⟩,
  -- 132 matrix[503] upper · Q9ProfileRows.edge_target(true, 11, 0)
  ⟨[(58, -1), (204, 1)], 0⟩,
  -- 133 matrix[507] upper · Q9ProfileRows.edge_target(true, 11, 1)
  ⟨[(57, -1), (205, 1)], 0⟩,
  -- 134 matrix[515] upper · Q9ProfileRows.edge_target(true, 11, 3)
  ⟨[(51, -1), (207, 1)], 0⟩,
  -- 135 matrix[518] lower · Q9ProfileRows.chosen_degree(true, 12) [equality, right ≤ left]
  ⟨[(28, -3), (92, 1), (208, 1), (209, 1), (210, 1), (211, 1)], 0⟩,
  -- 136 matrix[520] upper · Q9ProfileRows.edge_source(true, 12, 0)
  ⟨[(28, -1), (208, 1)], 0⟩,
  -- 137 matrix[524] upper · Q9ProfileRows.edge_source(true, 12, 1)
  ⟨[(28, -1), (209, 1)], 0⟩,
  -- 138 matrix[528] upper · Q9ProfileRows.edge_source(true, 12, 2)
  ⟨[(28, -1), (210, 1)], 0⟩,
  -- 139 matrix[533] upper · Q9ProfileRows.edge_target(true, 12, 3)
  ⟨[(52, -1), (211, 1)], 0⟩,
  -- 140 matrix[536] lower · Q9ProfileRows.chosen_degree(true, 13) [equality, right ≤ left]
  ⟨[(29, -3), (93, 1), (212, 1), (213, 1), (214, 1), (215, 1)], 0⟩,
  -- 141 matrix[537] lower · Q9ProfileRows.opposite_degree(true, 13) [equality, right ≤ left]
  ⟨[(61, -3), (93, 1), (183, 1), (198, 1), (208, 1), (221, 1)], 0⟩,
  -- 142 matrix[537] upper · Q9ProfileRows.opposite_degree(true, 13) [equality, left ≤ right]
  ⟨[(61, 3), (93, -1), (183, -1), (198, -1), (208, -1), (221, -1)], 0⟩,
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
  -- 148 matrix[564] upper · Q9ProfileRows.edge_source(true, 14, 2)
  ⟨[(30, -1), (218, 1)], 0⟩,
  -- 149 matrix[565] upper · Q9ProfileRows.edge_target(true, 14, 2)
  ⟨[(58, -1), (218, 1)], 0⟩,
  -- 150 matrix[569] upper · Q9ProfileRows.edge_target(true, 14, 3)
  ⟨[(54, -1), (219, 1)], 0⟩,
  -- 151 matrix[572] upper · Q9ProfileRows.chosen_degree(true, 15) [equality, left ≤ right]
  ⟨[(31, 3), (95, -1), (220, -1), (221, -1), (222, -1), (223, -1)], 0⟩,
  -- 152 matrix[573] lower · Q9ProfileRows.opposite_degree(true, 15) [equality, right ≤ left]
  ⟨[(63, -3), (95, 1), (191, 1), (206, 1), (213, 1), (216, 1)], 0⟩,
  -- 153 matrix[575] upper · Q9ProfileRows.edge_target(true, 15, 0)
  ⟨[(62, -1), (220, 1)], 0⟩,
  -- 154 matrix[579] upper · Q9ProfileRows.edge_target(true, 15, 1)
  ⟨[(61, -1), (221, 1)], 0⟩,
  -- 155 matrix[583] upper · Q9ProfileRows.edge_target(true, 15, 2)
  ⟨[(59, -1), (222, 1)], 0⟩,
  -- 156 matrix[587] upper · Q9ProfileRows.edge_target(true, 15, 3)
  ⟨[(55, -1), (223, 1)], 0⟩,
  -- 157 matrix[590] lower · Q9ProfileRows.direction_sum() [equality, right ≤ left]
  ⟨[(224, -1), (225, -1)], -43⟩,
  -- 158 matrix[591] upper · Q9ProfileRows.total_cap(0)
  ⟨[(0, 1), (16, 1), (32, 1), (48, 1)], 17⟩,
  -- 159 matrix[594] upper · Q9ProfileRows.total_cap(1)
  ⟨[(1, 1), (17, 1), (33, 1), (49, 1)], 17⟩,
  -- 160 matrix[597] upper · Q9ProfileRows.total_cap(2)
  ⟨[(2, 1), (18, 1), (34, 1), (50, 1)], 17⟩,
  -- 161 matrix[600] upper · Q9ProfileRows.total_cap(3)
  ⟨[(3, 1), (19, 1), (35, 1), (51, 1)], 17⟩,
  -- 162 matrix[603] upper · Q9ProfileRows.total_cap(4)
  ⟨[(4, 1), (20, 1), (36, 1), (52, 1)], 17⟩,
  -- 163 matrix[607] upper · Q9ProfileRows.mixed_one_hot(5) [equality, left ≤ right]
  ⟨[(226, 1), (227, 1), (228, 1), (229, 1), (230, 1), (231, 1), (232, 1), (233, 1), (234, 1), (235, 1)], 1⟩,
  -- 164 matrix[608] upper · Q9ProfileRows.mixed_chosen(false, 5) [equality, left ≤ right]
  ⟨[(5, 1), (226, -1), (227, -1), (228, -1), (229, -1), (230, -1), (231, -2), (232, -2), (233, -3), (234, -4), (235, -5)], 0⟩,
  -- 165 matrix[609] upper · Q9ProfileRows.mixed_chosen(true, 5) [equality, left ≤ right]
  ⟨[(21, 1), (226, -1), (227, -2), (228, -3), (229, -4), (230, -5), (231, -1), (232, -2), (233, -1), (234, -1), (235, -1)], 0⟩,
  -- 166 matrix[610] upper · Q9ProfileRows.mixed_opposite_cap(5)
  ⟨[(37, 1), (53, 1), (226, -15), (227, -14), (228, -13), (229, -11), (230, -9), (231, -14), (232, -13), (233, -13), (234, -11), (235, -9)], 0⟩,
  -- 167 matrix[612] upper · Q9ProfileRows.mixed_one_hot(6) [equality, left ≤ right]
  ⟨[(236, 1), (237, 1), (238, 1), (239, 1), (240, 1), (241, 1), (242, 1), (243, 1), (244, 1), (245, 1)], 1⟩,
  -- 168 matrix[613] upper · Q9ProfileRows.mixed_chosen(false, 6) [equality, left ≤ right]
  ⟨[(6, 1), (236, -1), (237, -1), (238, -1), (239, -1), (240, -1), (241, -2), (242, -2), (243, -3), (244, -4), (245, -5)], 0⟩,
  -- 169 matrix[614] upper · Q9ProfileRows.mixed_chosen(true, 6) [equality, left ≤ right]
  ⟨[(22, 1), (236, -1), (237, -2), (238, -3), (239, -4), (240, -5), (241, -1), (242, -2), (243, -1), (244, -1), (245, -1)], 0⟩,
  -- 170 matrix[615] upper · Q9ProfileRows.mixed_opposite_cap(6)
  ⟨[(38, 1), (54, 1), (236, -15), (237, -14), (238, -13), (239, -11), (240, -9), (241, -14), (242, -13), (243, -13), (244, -11), (245, -9)], 0⟩,
  -- 171 matrix[617] upper · Q9ProfileRows.mixed_one_hot(7) [equality, left ≤ right]
  ⟨[(246, 1), (247, 1), (248, 1), (249, 1), (250, 1), (251, 1), (252, 1), (253, 1), (254, 1), (255, 1)], 1⟩,
  -- 172 matrix[618] upper · Q9ProfileRows.mixed_chosen(false, 7) [equality, left ≤ right]
  ⟨[(7, 1), (246, -1), (247, -1), (248, -1), (249, -1), (250, -1), (251, -2), (252, -2), (253, -3), (254, -4), (255, -5)], 0⟩,
  -- 173 matrix[619] upper · Q9ProfileRows.mixed_chosen(true, 7) [equality, left ≤ right]
  ⟨[(23, 1), (246, -1), (247, -2), (248, -3), (249, -4), (250, -5), (251, -1), (252, -2), (253, -1), (254, -1), (255, -1)], 0⟩,
  -- 174 matrix[620] upper · Q9ProfileRows.mixed_opposite_cap(7)
  ⟨[(39, 1), (55, 1), (246, -15), (247, -14), (248, -13), (249, -11), (250, -9), (251, -14), (252, -13), (253, -13), (254, -11), (255, -9)], 0⟩,
  -- 175 matrix[622] upper · Q9ProfileRows.mixed_one_hot(8) [equality, left ≤ right]
  ⟨[(256, 1), (257, 1), (258, 1), (259, 1), (260, 1), (261, 1), (262, 1), (263, 1), (264, 1), (265, 1)], 1⟩,
  -- 176 matrix[623] upper · Q9ProfileRows.mixed_chosen(false, 8) [equality, left ≤ right]
  ⟨[(8, 1), (256, -1), (257, -1), (258, -1), (259, -1), (260, -1), (261, -2), (262, -2), (263, -3), (264, -4), (265, -5)], 0⟩,
  -- 177 matrix[624] upper · Q9ProfileRows.mixed_chosen(true, 8) [equality, left ≤ right]
  ⟨[(24, 1), (256, -1), (257, -2), (258, -3), (259, -4), (260, -5), (261, -1), (262, -2), (263, -1), (264, -1), (265, -1)], 0⟩,
  -- 178 matrix[625] upper · Q9ProfileRows.mixed_opposite_cap(8)
  ⟨[(40, 1), (56, 1), (256, -15), (257, -14), (258, -13), (259, -11), (260, -9), (261, -14), (262, -13), (263, -13), (264, -11), (265, -9)], 0⟩,
  -- 179 matrix[626] upper · Q9ProfileRows.total_cap(9)
  ⟨[(9, 1), (25, 1), (41, 1), (57, 1)], 17⟩,
  -- 180 matrix[630] upper · Q9ProfileRows.mixed_one_hot(10) [equality, left ≤ right]
  ⟨[(266, 1), (267, 1), (268, 1), (269, 1), (270, 1), (271, 1), (272, 1), (273, 1), (274, 1), (275, 1)], 1⟩,
  -- 181 matrix[631] upper · Q9ProfileRows.mixed_chosen(false, 10) [equality, left ≤ right]
  ⟨[(10, 1), (266, -1), (267, -1), (268, -1), (269, -1), (270, -1), (271, -2), (272, -2), (273, -3), (274, -4), (275, -5)], 0⟩,
  -- 182 matrix[632] upper · Q9ProfileRows.mixed_chosen(true, 10) [equality, left ≤ right]
  ⟨[(26, 1), (266, -1), (267, -2), (268, -3), (269, -4), (270, -5), (271, -1), (272, -2), (273, -1), (274, -1), (275, -1)], 0⟩,
  -- 183 matrix[633] upper · Q9ProfileRows.mixed_opposite_cap(10)
  ⟨[(42, 1), (58, 1), (266, -15), (267, -14), (268, -13), (269, -11), (270, -9), (271, -14), (272, -13), (273, -13), (274, -11), (275, -9)], 0⟩,
  -- 184 matrix[635] upper · Q9ProfileRows.mixed_one_hot(11) [equality, left ≤ right]
  ⟨[(276, 1), (277, 1), (278, 1), (279, 1), (280, 1), (281, 1), (282, 1), (283, 1), (284, 1), (285, 1)], 1⟩,
  -- 185 matrix[636] upper · Q9ProfileRows.mixed_chosen(false, 11) [equality, left ≤ right]
  ⟨[(11, 1), (276, -1), (277, -1), (278, -1), (279, -1), (280, -1), (281, -2), (282, -2), (283, -3), (284, -4), (285, -5)], 0⟩,
  -- 186 matrix[637] upper · Q9ProfileRows.mixed_chosen(true, 11) [equality, left ≤ right]
  ⟨[(27, 1), (276, -1), (277, -2), (278, -3), (279, -4), (280, -5), (281, -1), (282, -2), (283, -1), (284, -1), (285, -1)], 0⟩,
  -- 187 matrix[638] upper · Q9ProfileRows.mixed_opposite_cap(11)
  ⟨[(43, 1), (59, 1), (276, -15), (277, -14), (278, -13), (279, -11), (280, -9), (281, -14), (282, -13), (283, -13), (284, -11), (285, -9)], 0⟩,
  -- 188 matrix[639] upper · Q9ProfileRows.total_cap(12)
  ⟨[(12, 1), (28, 1), (44, 1), (60, 1)], 17⟩,
  -- 189 matrix[643] upper · Q9ProfileRows.mixed_one_hot(13) [equality, left ≤ right]
  ⟨[(286, 1), (287, 1), (288, 1), (289, 1), (290, 1), (291, 1), (292, 1), (293, 1), (294, 1), (295, 1)], 1⟩,
  -- 190 matrix[644] upper · Q9ProfileRows.mixed_chosen(false, 13) [equality, left ≤ right]
  ⟨[(13, 1), (286, -1), (287, -1), (288, -1), (289, -1), (290, -1), (291, -2), (292, -2), (293, -3), (294, -4), (295, -5)], 0⟩,
  -- 191 matrix[645] upper · Q9ProfileRows.mixed_chosen(true, 13) [equality, left ≤ right]
  ⟨[(29, 1), (286, -1), (287, -2), (288, -3), (289, -4), (290, -5), (291, -1), (292, -2), (293, -1), (294, -1), (295, -1)], 0⟩,
  -- 192 matrix[646] upper · Q9ProfileRows.mixed_opposite_cap(13)
  ⟨[(45, 1), (61, 1), (286, -15), (287, -14), (288, -13), (289, -11), (290, -9), (291, -14), (292, -13), (293, -13), (294, -11), (295, -9)], 0⟩,
  -- 193 matrix[648] upper · Q9ProfileRows.mixed_one_hot(14) [equality, left ≤ right]
  ⟨[(296, 1), (297, 1), (298, 1), (299, 1), (300, 1), (301, 1), (302, 1), (303, 1), (304, 1), (305, 1)], 1⟩,
  -- 194 matrix[649] upper · Q9ProfileRows.mixed_chosen(false, 14) [equality, left ≤ right]
  ⟨[(14, 1), (296, -1), (297, -1), (298, -1), (299, -1), (300, -1), (301, -2), (302, -2), (303, -3), (304, -4), (305, -5)], 0⟩,
  -- 195 matrix[650] upper · Q9ProfileRows.mixed_chosen(true, 14) [equality, left ≤ right]
  ⟨[(30, 1), (296, -1), (297, -2), (298, -3), (299, -4), (300, -5), (301, -1), (302, -2), (303, -1), (304, -1), (305, -1)], 0⟩,
  -- 196 matrix[651] upper · Q9ProfileRows.mixed_opposite_cap(14)
  ⟨[(46, 1), (62, 1), (296, -15), (297, -14), (298, -13), (299, -11), (300, -9), (301, -14), (302, -13), (303, -13), (304, -11), (305, -9)], 0⟩,
  -- 197 matrix[652] upper · Q9ProfileRows.total_cap(15)
  ⟨[(15, 1), (31, 1), (47, 1), (63, 1)], 17⟩,
  -- 198 matrix[653] upper · Q9ProfileRows.exposed_joint_cap(true, 15)
  ⟨[(15, 2), (31, 2), (47, 1), (63, 1)], 29⟩,
  -- 199 matrix[657] upper · Q9ProfileRows.exposure_link(false, 1, 2)
  ⟨[(230, 1), (307, -1)], 0⟩,
  -- 200 matrix[658] upper · Q9ProfileRows.exposure_cap(false, 1)
  ⟨[(1, 1), (307, 6)], 14⟩,
  -- 201 matrix[659] upper · Q9ProfileRows.exposure_link(false, 2, 3)
  ⟨[(270, 1), (308, -1)], 0⟩,
  -- 202 matrix[661] upper · Q9ProfileRows.exposure_cap(false, 2)
  ⟨[(2, 1), (308, 6)], 14⟩,
  -- 203 matrix[663] upper · Q9ProfileRows.exposure_link(false, 3, 2)
  ⟨[(250, 1), (309, -1)], 0⟩,
  -- 204 matrix[664] upper · Q9ProfileRows.exposure_cap(false, 3)
  ⟨[(3, 1), (309, 6)], 14⟩,
  -- 205 matrix[665] upper · Q9ProfileRows.exposure_link(false, 4, 0)
  ⟨[(230, 1), (310, -1)], 0⟩,
  -- 206 matrix[667] upper · Q9ProfileRows.exposure_cap(false, 4)
  ⟨[(4, 1), (310, 6)], 14⟩,
  -- 207 matrix[669] upper · Q9ProfileRows.exposure_link(false, 9, 1)
  ⟨[(280, 1), (311, -1)], 0⟩,
  -- 208 matrix[670] upper · Q9ProfileRows.exposure_link(false, 9, 2)
  ⟨[(290, 1), (311, -1)], 0⟩,
  -- 209 matrix[671] upper · Q9ProfileRows.exposure_cap(false, 9)
  ⟨[(9, 1), (311, 6)], 14⟩,
  -- 210 matrix[673] upper · Q9ProfileRows.exposure_link(false, 12, 0)
  ⟨[(290, 1), (312, -1)], 0⟩,
  -- 211 matrix[674] upper · Q9ProfileRows.exposure_link(false, 12, 1)
  ⟨[(300, 1), (312, -1)], 0⟩,
  -- 212 matrix[675] upper · Q9ProfileRows.exposure_cap(false, 12)
  ⟨[(12, 1), (312, 6)], 14⟩,
  -- 213 matrix[676] upper · Q9ProfileRows.exposure_link(true, 15, 2)
  ⟨[(285, 1), (313, -1)], 0⟩,
  -- 214 matrix[678] upper · Q9ProfileRows.exposure_link(true, 15, 0)
  ⟨[(305, 1), (313, -1)], 0⟩,
  -- 215 matrix[680] upper · Q9ProfileRows.exposure_cap(true, 15)
  ⟨[(31, 1), (313, 6)], 14⟩,
  -- 216 matrix[688] upper · Q9ProfileRows.midpoint_caps.2(3, 15, 7, 2, 3)
  ⟨[(3, 2), (7, 2), (15, 2), (19, 2), (23, 2), (31, 2), (35, 1), (39, 1), (47, 1), (51, 1), (55, 1), (63, 1)], 76⟩,
  -- 217 matrix[689] upper · Q9ProfileRows.midpoint_caps.2(9, 15, 11, 1, 2)
  ⟨[(9, 2), (11, 2), (15, 2), (25, 2), (27, 2), (31, 2), (41, 1), (43, 1), (47, 1), (57, 1), (59, 1), (63, 1)], 76⟩,
  -- 218 matrix[692] upper · Q9ProfileRows.midpoint_caps.2(12, 15, 14, 1, 0)
  ⟨[(12, 2), (14, 2), (15, 2), (28, 2), (30, 2), (31, 2), (44, 1), (46, 1), (47, 1), (60, 1), (62, 1), (63, 1)], 76⟩,
  -- 219 matrix[720] upper · Q9ProfileRows.edge_overlap(false, 2, 1)
  ⟨[(2, 1), (32, 1), (105, -1)], 16⟩,
  -- 220 matrix[732] upper · Q9ProfileRows.edge_overlap(false, 3, 1)
  ⟨[(3, 1), (33, 1), (109, -1)], 16⟩,
  -- 221 matrix[747] upper · Q9ProfileRows.edge_overlap(false, 4, 2)
  ⟨[(4, 1), (32, 1), (114, -1)], 16⟩,
  -- 222 matrix[810] upper · Q9ProfileRows.edge_overlap(false, 9, 3)
  ⟨[(9, 1), (33, 1), (135, -1)], 16⟩,
  -- 223 matrix[839] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 12, 0)
  ⟨[(12, 1), (61, 1)], 16⟩,
  -- 224 matrix[843] upper · Q9ProfileRows.edge_overlap(false, 12, 2)
  ⟨[(12, 1), (40, 1), (146, -1)], 16⟩,
  -- 225 matrix[846] upper · Q9ProfileRows.edge_overlap(false, 12, 3)
  ⟨[(12, 1), (36, 1), (147, -1)], 16⟩,
  -- 226 matrix[885] upper · Q9ProfileRows.mixed_free_selector(false, 5)
  ⟨[(5, -3), (69, 1), (235, 3)], 0⟩,
  -- 227 matrix[888] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 5)
  ⟨[(37, 2), (69, -1), (235, 32)], 32⟩,
  -- 228 matrix[892] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 6)
  ⟨[(38, 2), (70, -1), (245, 32)], 32⟩,
  -- 229 matrix[897] upper · Q9ProfileRows.mixed_free_selector(false, 8)
  ⟨[(8, -3), (72, 1), (265, 3)], 0⟩,
  -- 230 matrix[900] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 8)
  ⟨[(40, 2), (72, -1), (265, 32)], 32⟩,
  -- 231 matrix[913] upper · Q9ProfileRows.mixed_free_selector(false, 14)
  ⟨[(14, -3), (78, 1), (305, 3)], 0⟩,
  -- 232 matrix[1118] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 15, 0)
  ⟨[(31, 1), (46, 1)], 16⟩,
  -- 233 matrix[1121] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 15, 1)
  ⟨[(31, 1), (45, 1)], 16⟩,
  -- 234 matrix[1124] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 15, 2)
  ⟨[(31, 1), (43, 1)], 16⟩,
  -- 235 matrix[1127] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 15, 3)
  ⟨[(31, 1), (39, 1)], 16⟩,
  -- 236 matrix[1129] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 5)
  ⟨[(37, 1), (226, -9), (227, -8), (228, -7), (229, -3), (230, -3), (231, -9), (232, -8), (233, -9), (234, -9), (235, -9)], 0⟩,
  -- 237 matrix[1133] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 6)
  ⟨[(38, 1), (236, -9), (237, -8), (238, -7), (239, -3), (240, -3), (241, -9), (242, -8), (243, -9), (244, -9), (245, -9)], 0⟩,
  -- 238 matrix[1137] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 7)
  ⟨[(39, 1), (246, -9), (247, -8), (248, -7), (249, -3), (250, -3), (251, -9), (252, -8), (253, -9), (254, -9), (255, -9)], 0⟩,
  -- 239 matrix[1141] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 8)
  ⟨[(40, 1), (256, -9), (257, -8), (258, -7), (259, -3), (260, -3), (261, -9), (262, -8), (263, -9), (264, -9), (265, -9)], 0⟩,
  -- 240 matrix[1145] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 10)
  ⟨[(42, 1), (266, -9), (267, -8), (268, -7), (269, -3), (270, -3), (271, -9), (272, -8), (273, -9), (274, -9), (275, -9)], 0⟩,
  -- 241 matrix[1148] upper · Q9ProfileRows.mixed_free_selector(true, 11)
  ⟨[(27, -3), (91, 1), (280, 3)], 0⟩,
  -- 242 matrix[1149] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 11)
  ⟨[(43, 1), (276, -9), (277, -8), (278, -7), (279, -3), (280, -3), (281, -9), (282, -8), (283, -9), (284, -9), (285, -9)], 0⟩,
  -- 243 matrix[1153] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 13)
  ⟨[(45, 1), (286, -9), (287, -8), (288, -7), (289, -3), (290, -3), (291, -9), (292, -8), (293, -9), (294, -9), (295, -9)], 0⟩,
  -- 244 matrix[1155] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 13)
  ⟨[(61, 2), (93, -1), (290, 32)], 32⟩,
  -- 245 matrix[1157] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 14)
  ⟨[(46, 1), (296, -9), (297, -8), (298, -7), (299, -3), (300, -3), (301, -9), (302, -8), (303, -9), (304, -9), (305, -9)], 0⟩,
  -- 246 root lower column 7 · Q9ProfileRows.chosen_lower_mixed for .chosen false 7
  ⟨[(7, -1)], -1⟩,
  -- 247 root lower column 21 · Q9ProfileRows.chosen_lower_mixed for .chosen true 5
  ⟨[(21, -1)], -1⟩,
  -- 248 root lower column 22 · Q9ProfileRows.chosen_lower_mixed for .chosen true 6
  ⟨[(22, -1)], -1⟩,
  -- 249 root lower column 24 · Q9ProfileRows.chosen_lower_mixed for .chosen true 8
  ⟨[(24, -1)], -1⟩,
  -- 250 root lower column 47 · Q9ProfileRows.eval_nonneg for .opposite false 15
  ⟨[(47, -1)], 0⟩,
  -- 251 root lower column 48 · Q9ProfileRows.eval_nonneg for .opposite true 0
  ⟨[(48, -1)], 0⟩,
  -- 252 root lower column 49 · Q9ProfileRows.eval_nonneg for .opposite true 1
  ⟨[(49, -1)], 0⟩,
  -- 253 root lower column 50 · Q9ProfileRows.eval_nonneg for .opposite true 2
  ⟨[(50, -1)], 0⟩,
  -- 254 root lower column 51 · Q9ProfileRows.eval_nonneg for .opposite true 3
  ⟨[(51, -1)], 0⟩,
  -- 255 root lower column 52 · Q9ProfileRows.eval_nonneg for .opposite true 4
  ⟨[(52, -1)], 0⟩,
  -- 256 root lower column 57 · Q9ProfileRows.eval_nonneg for .opposite true 9
  ⟨[(57, -1)], 0⟩,
  -- 257 root lower column 60 · Q9ProfileRows.eval_nonneg for .opposite true 12
  ⟨[(60, -1)], 0⟩,
  -- 258 root lower column 82 · Q9ProfileRows.eval_nonneg for .free true 2
  ⟨[(82, -1)], 0⟩,
  -- 259 root lower column 83 · Q9ProfileRows.eval_nonneg for .free true 3
  ⟨[(83, -1)], 0⟩,
  -- 260 root lower column 84 · Q9ProfileRows.eval_nonneg for .free true 4
  ⟨[(84, -1)], 0⟩,
  -- 261 root lower column 89 · Q9ProfileRows.eval_nonneg for .free true 9
  ⟨[(89, -1)], 0⟩,
  -- 262 root lower column 92 · Q9ProfileRows.eval_nonneg for .free true 12
  ⟨[(92, -1)], 0⟩,
  -- 263 root lower column 109 · Q9ProfileRows.eval_nonneg for .edge false 3 1
  ⟨[(109, -1)], 0⟩,
  -- 264 root lower column 116 · Q9ProfileRows.eval_nonneg for .edge false 5 0
  ⟨[(116, -1)], 0⟩,
  -- 265 root lower column 118 · Q9ProfileRows.eval_nonneg for .edge false 5 2
  ⟨[(118, -1)], 0⟩,
  -- 266 root lower column 119 · Q9ProfileRows.eval_nonneg for .edge false 5 3
  ⟨[(119, -1)], 0⟩,
  -- 267 root lower column 121 · Q9ProfileRows.eval_nonneg for .edge false 6 1
  ⟨[(121, -1)], 0⟩,
  -- 268 root lower column 122 · Q9ProfileRows.eval_nonneg for .edge false 6 2
  ⟨[(122, -1)], 0⟩,
  -- 269 root lower column 124 · Q9ProfileRows.eval_nonneg for .edge false 7 0
  ⟨[(124, -1)], 0⟩,
  -- 270 root lower column 125 · Q9ProfileRows.eval_nonneg for .edge false 7 1
  ⟨[(125, -1)], 0⟩,
  -- 271 root lower column 126 · Q9ProfileRows.eval_nonneg for .edge false 7 2
  ⟨[(126, -1)], 0⟩,
  -- 272 root lower column 130 · Q9ProfileRows.eval_nonneg for .edge false 8 2
  ⟨[(130, -1)], 0⟩,
  -- 273 root lower column 131 · Q9ProfileRows.eval_nonneg for .edge false 8 3
  ⟨[(131, -1)], 0⟩,
  -- 274 root lower column 135 · Q9ProfileRows.eval_nonneg for .edge false 9 3
  ⟨[(135, -1)], 0⟩,
  -- 275 root lower column 137 · Q9ProfileRows.eval_nonneg for .edge false 10 1
  ⟨[(137, -1)], 0⟩,
  -- 276 root lower column 139 · Q9ProfileRows.eval_nonneg for .edge false 10 3
  ⟨[(139, -1)], 0⟩,
  -- 277 root lower column 141 · Q9ProfileRows.eval_nonneg for .edge false 11 1
  ⟨[(141, -1)], 0⟩,
  -- 278 root lower column 143 · Q9ProfileRows.eval_nonneg for .edge false 11 3
  ⟨[(143, -1)], 0⟩,
  -- 279 root lower column 147 · Q9ProfileRows.eval_nonneg for .edge false 12 3
  ⟨[(147, -1)], 0⟩,
  -- 280 root lower column 148 · Q9ProfileRows.eval_nonneg for .edge false 13 0
  ⟨[(148, -1)], 0⟩,
  -- 281 root lower column 150 · Q9ProfileRows.eval_nonneg for .edge false 13 2
  ⟨[(150, -1)], 0⟩,
  -- 282 root lower column 151 · Q9ProfileRows.eval_nonneg for .edge false 13 3
  ⟨[(151, -1)], 0⟩,
  -- 283 root lower column 153 · Q9ProfileRows.eval_nonneg for .edge false 14 1
  ⟨[(153, -1)], 0⟩,
  -- 284 root lower column 154 · Q9ProfileRows.eval_nonneg for .edge false 14 2
  ⟨[(154, -1)], 0⟩,
  -- 285 root lower column 155 · Q9ProfileRows.eval_nonneg for .edge false 14 3
  ⟨[(155, -1)], 0⟩,
  -- 286 root lower column 157 · Q9ProfileRows.eval_nonneg for .edge false 15 1
  ⟨[(157, -1)], 0⟩,
  -- 287 root lower column 158 · Q9ProfileRows.eval_nonneg for .edge false 15 2
  ⟨[(158, -1)], 0⟩,
  -- 288 root lower column 159 · Q9ProfileRows.eval_nonneg for .edge false 15 3
  ⟨[(159, -1)], 0⟩,
  -- 289 root lower column 169 · Q9ProfileRows.eval_nonneg for .edge true 2 1
  ⟨[(169, -1)], 0⟩,
  -- 290 root lower column 173 · Q9ProfileRows.eval_nonneg for .edge true 3 1
  ⟨[(173, -1)], 0⟩,
  -- 291 root lower column 180 · Q9ProfileRows.eval_nonneg for .edge true 5 0
  ⟨[(180, -1)], 0⟩,
  -- 292 root lower column 181 · Q9ProfileRows.eval_nonneg for .edge true 5 1
  ⟨[(181, -1)], 0⟩,
  -- 293 root lower column 182 · Q9ProfileRows.eval_nonneg for .edge true 5 2
  ⟨[(182, -1)], 0⟩,
  -- 294 root lower column 185 · Q9ProfileRows.eval_nonneg for .edge true 6 1
  ⟨[(185, -1)], 0⟩,
  -- 295 root lower column 186 · Q9ProfileRows.eval_nonneg for .edge true 6 2
  ⟨[(186, -1)], 0⟩,
  -- 296 root lower column 188 · Q9ProfileRows.eval_nonneg for .edge true 7 0
  ⟨[(188, -1)], 0⟩,
  -- 297 root lower column 190 · Q9ProfileRows.eval_nonneg for .edge true 7 2
  ⟨[(190, -1)], 0⟩,
  -- 298 root lower column 191 · Q9ProfileRows.eval_nonneg for .edge true 7 3
  ⟨[(191, -1)], 0⟩,
  -- 299 root lower column 192 · Q9ProfileRows.eval_nonneg for .edge true 8 0
  ⟨[(192, -1)], 0⟩,
  -- 300 root lower column 194 · Q9ProfileRows.eval_nonneg for .edge true 8 2
  ⟨[(194, -1)], 0⟩,
  -- 301 root lower column 195 · Q9ProfileRows.eval_nonneg for .edge true 8 3
  ⟨[(195, -1)], 0⟩,
  -- 302 root lower column 203 · Q9ProfileRows.eval_nonneg for .edge true 10 3
  ⟨[(203, -1)], 0⟩,
  -- 303 root lower column 205 · Q9ProfileRows.eval_nonneg for .edge true 11 1
  ⟨[(205, -1)], 0⟩,
  -- 304 root lower column 207 · Q9ProfileRows.eval_nonneg for .edge true 11 3
  ⟨[(207, -1)], 0⟩,
  -- 305 root lower column 208 · Q9ProfileRows.eval_nonneg for .edge true 12 0
  ⟨[(208, -1)], 0⟩,
  -- 306 root lower column 209 · Q9ProfileRows.eval_nonneg for .edge true 12 1
  ⟨[(209, -1)], 0⟩,
  -- 307 root lower column 212 · Q9ProfileRows.eval_nonneg for .edge true 13 0
  ⟨[(212, -1)], 0⟩,
  -- 308 root lower column 213 · Q9ProfileRows.eval_nonneg for .edge true 13 1
  ⟨[(213, -1)], 0⟩,
  -- 309 root lower column 214 · Q9ProfileRows.eval_nonneg for .edge true 13 2
  ⟨[(214, -1)], 0⟩,
  -- 310 root lower column 216 · Q9ProfileRows.eval_nonneg for .edge true 14 0
  ⟨[(216, -1)], 0⟩,
  -- 311 root lower column 225 · Q9ProfileRows.direction_lower for .direction true
  ⟨[(225, -1)], -11⟩,
  -- 312 root lower column 226 · Q9ProfileRows.eval_nonneg for .mix 5 1 1
  ⟨[(226, -1)], 0⟩,
  -- 313 root lower column 227 · Q9ProfileRows.eval_nonneg for .mix 5 1 2
  ⟨[(227, -1)], 0⟩,
  -- 314 root lower column 228 · Q9ProfileRows.eval_nonneg for .mix 5 1 3
  ⟨[(228, -1)], 0⟩,
  -- 315 root lower column 229 · Q9ProfileRows.eval_nonneg for .mix 5 1 4
  ⟨[(229, -1)], 0⟩,
  -- 316 root lower column 230 · Q9ProfileRows.eval_nonneg for .mix 5 1 5
  ⟨[(230, -1)], 0⟩,
  -- 317 root lower column 231 · Q9ProfileRows.eval_nonneg for .mix 5 2 1
  ⟨[(231, -1)], 0⟩,
  -- 318 root lower column 232 · Q9ProfileRows.eval_nonneg for .mix 5 2 2
  ⟨[(232, -1)], 0⟩,
  -- 319 root lower column 233 · Q9ProfileRows.eval_nonneg for .mix 5 3 1
  ⟨[(233, -1)], 0⟩,
  -- 320 root lower column 234 · Q9ProfileRows.eval_nonneg for .mix 5 4 1
  ⟨[(234, -1)], 0⟩,
  -- 321 root lower column 236 · Q9ProfileRows.eval_nonneg for .mix 6 1 1
  ⟨[(236, -1)], 0⟩,
  -- 322 root lower column 237 · Q9ProfileRows.eval_nonneg for .mix 6 1 2
  ⟨[(237, -1)], 0⟩,
  -- 323 root lower column 238 · Q9ProfileRows.eval_nonneg for .mix 6 1 3
  ⟨[(238, -1)], 0⟩,
  -- 324 root lower column 239 · Q9ProfileRows.eval_nonneg for .mix 6 1 4
  ⟨[(239, -1)], 0⟩,
  -- 325 root lower column 240 · Q9ProfileRows.eval_nonneg for .mix 6 1 5
  ⟨[(240, -1)], 0⟩,
  -- 326 root lower column 241 · Q9ProfileRows.eval_nonneg for .mix 6 2 1
  ⟨[(241, -1)], 0⟩,
  -- 327 root lower column 242 · Q9ProfileRows.eval_nonneg for .mix 6 2 2
  ⟨[(242, -1)], 0⟩,
  -- 328 root lower column 243 · Q9ProfileRows.eval_nonneg for .mix 6 3 1
  ⟨[(243, -1)], 0⟩,
  -- 329 root lower column 244 · Q9ProfileRows.eval_nonneg for .mix 6 4 1
  ⟨[(244, -1)], 0⟩,
  -- 330 root lower column 246 · Q9ProfileRows.eval_nonneg for .mix 7 1 1
  ⟨[(246, -1)], 0⟩,
  -- 331 root lower column 247 · Q9ProfileRows.eval_nonneg for .mix 7 1 2
  ⟨[(247, -1)], 0⟩,
  -- 332 root lower column 248 · Q9ProfileRows.eval_nonneg for .mix 7 1 3
  ⟨[(248, -1)], 0⟩,
  -- 333 root lower column 249 · Q9ProfileRows.eval_nonneg for .mix 7 1 4
  ⟨[(249, -1)], 0⟩,
  -- 334 root lower column 251 · Q9ProfileRows.eval_nonneg for .mix 7 2 1
  ⟨[(251, -1)], 0⟩,
  -- 335 root lower column 252 · Q9ProfileRows.eval_nonneg for .mix 7 2 2
  ⟨[(252, -1)], 0⟩,
  -- 336 root lower column 253 · Q9ProfileRows.eval_nonneg for .mix 7 3 1
  ⟨[(253, -1)], 0⟩,
  -- 337 root lower column 254 · Q9ProfileRows.eval_nonneg for .mix 7 4 1
  ⟨[(254, -1)], 0⟩,
  -- 338 root lower column 256 · Q9ProfileRows.eval_nonneg for .mix 8 1 1
  ⟨[(256, -1)], 0⟩,
  -- 339 root lower column 257 · Q9ProfileRows.eval_nonneg for .mix 8 1 2
  ⟨[(257, -1)], 0⟩,
  -- 340 root lower column 258 · Q9ProfileRows.eval_nonneg for .mix 8 1 3
  ⟨[(258, -1)], 0⟩,
  -- 341 root lower column 259 · Q9ProfileRows.eval_nonneg for .mix 8 1 4
  ⟨[(259, -1)], 0⟩,
  -- 342 root lower column 260 · Q9ProfileRows.eval_nonneg for .mix 8 1 5
  ⟨[(260, -1)], 0⟩,
  -- 343 root lower column 261 · Q9ProfileRows.eval_nonneg for .mix 8 2 1
  ⟨[(261, -1)], 0⟩,
  -- 344 root lower column 262 · Q9ProfileRows.eval_nonneg for .mix 8 2 2
  ⟨[(262, -1)], 0⟩,
  -- 345 root lower column 263 · Q9ProfileRows.eval_nonneg for .mix 8 3 1
  ⟨[(263, -1)], 0⟩,
  -- 346 root lower column 264 · Q9ProfileRows.eval_nonneg for .mix 8 4 1
  ⟨[(264, -1)], 0⟩,
  -- 347 root lower column 266 · Q9ProfileRows.eval_nonneg for .mix 10 1 1
  ⟨[(266, -1)], 0⟩,
  -- 348 root lower column 267 · Q9ProfileRows.eval_nonneg for .mix 10 1 2
  ⟨[(267, -1)], 0⟩,
  -- 349 root lower column 268 · Q9ProfileRows.eval_nonneg for .mix 10 1 3
  ⟨[(268, -1)], 0⟩,
  -- 350 root lower column 269 · Q9ProfileRows.eval_nonneg for .mix 10 1 4
  ⟨[(269, -1)], 0⟩,
  -- 351 root lower column 271 · Q9ProfileRows.eval_nonneg for .mix 10 2 1
  ⟨[(271, -1)], 0⟩,
  -- 352 root lower column 272 · Q9ProfileRows.eval_nonneg for .mix 10 2 2
  ⟨[(272, -1)], 0⟩,
  -- 353 root lower column 273 · Q9ProfileRows.eval_nonneg for .mix 10 3 1
  ⟨[(273, -1)], 0⟩,
  -- 354 root lower column 274 · Q9ProfileRows.eval_nonneg for .mix 10 4 1
  ⟨[(274, -1)], 0⟩,
  -- 355 root lower column 276 · Q9ProfileRows.eval_nonneg for .mix 11 1 1
  ⟨[(276, -1)], 0⟩,
  -- 356 root lower column 277 · Q9ProfileRows.eval_nonneg for .mix 11 1 2
  ⟨[(277, -1)], 0⟩,
  -- 357 root lower column 278 · Q9ProfileRows.eval_nonneg for .mix 11 1 3
  ⟨[(278, -1)], 0⟩,
  -- 358 root lower column 279 · Q9ProfileRows.eval_nonneg for .mix 11 1 4
  ⟨[(279, -1)], 0⟩,
  -- 359 root lower column 281 · Q9ProfileRows.eval_nonneg for .mix 11 2 1
  ⟨[(281, -1)], 0⟩,
  -- 360 root lower column 282 · Q9ProfileRows.eval_nonneg for .mix 11 2 2
  ⟨[(282, -1)], 0⟩,
  -- 361 root lower column 283 · Q9ProfileRows.eval_nonneg for .mix 11 3 1
  ⟨[(283, -1)], 0⟩,
  -- 362 root lower column 284 · Q9ProfileRows.eval_nonneg for .mix 11 4 1
  ⟨[(284, -1)], 0⟩,
  -- 363 root lower column 286 · Q9ProfileRows.eval_nonneg for .mix 13 1 1
  ⟨[(286, -1)], 0⟩,
  -- 364 root lower column 287 · Q9ProfileRows.eval_nonneg for .mix 13 1 2
  ⟨[(287, -1)], 0⟩,
  -- 365 root lower column 288 · Q9ProfileRows.eval_nonneg for .mix 13 1 3
  ⟨[(288, -1)], 0⟩,
  -- 366 root lower column 289 · Q9ProfileRows.eval_nonneg for .mix 13 1 4
  ⟨[(289, -1)], 0⟩,
  -- 367 root lower column 290 · Q9ProfileRows.eval_nonneg for .mix 13 1 5
  ⟨[(290, -1)], 0⟩,
  -- 368 root lower column 291 · Q9ProfileRows.eval_nonneg for .mix 13 2 1
  ⟨[(291, -1)], 0⟩,
  -- 369 root lower column 292 · Q9ProfileRows.eval_nonneg for .mix 13 2 2
  ⟨[(292, -1)], 0⟩,
  -- 370 root lower column 293 · Q9ProfileRows.eval_nonneg for .mix 13 3 1
  ⟨[(293, -1)], 0⟩,
  -- 371 root lower column 294 · Q9ProfileRows.eval_nonneg for .mix 13 4 1
  ⟨[(294, -1)], 0⟩,
  -- 372 root lower column 296 · Q9ProfileRows.eval_nonneg for .mix 14 1 1
  ⟨[(296, -1)], 0⟩,
  -- 373 root lower column 297 · Q9ProfileRows.eval_nonneg for .mix 14 1 2
  ⟨[(297, -1)], 0⟩,
  -- 374 root lower column 298 · Q9ProfileRows.eval_nonneg for .mix 14 1 3
  ⟨[(298, -1)], 0⟩,
  -- 375 root lower column 299 · Q9ProfileRows.eval_nonneg for .mix 14 1 4
  ⟨[(299, -1)], 0⟩,
  -- 376 root lower column 301 · Q9ProfileRows.eval_nonneg for .mix 14 2 1
  ⟨[(301, -1)], 0⟩,
  -- 377 root lower column 302 · Q9ProfileRows.eval_nonneg for .mix 14 2 2
  ⟨[(302, -1)], 0⟩,
  -- 378 root lower column 303 · Q9ProfileRows.eval_nonneg for .mix 14 3 1
  ⟨[(303, -1)], 0⟩,
  -- 379 root lower column 304 · Q9ProfileRows.eval_nonneg for .mix 14 4 1
  ⟨[(304, -1)], 0⟩,
  -- 380 root upper column 15 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 15
  ⟨[(15, 1)], 0⟩,
  -- 381 root upper column 16 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 0
  ⟨[(16, 1)], 0⟩,
  -- 382 root upper column 17 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 1
  ⟨[(17, 1)], 0⟩,
  -- 383 root upper column 18 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 2
  ⟨[(18, 1)], 0⟩,
  -- 384 root upper column 19 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 3
  ⟨[(19, 1)], 0⟩,
  -- 385 root upper column 20 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 4
  ⟨[(20, 1)], 0⟩,
  -- 386 root upper column 25 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 9
  ⟨[(25, 1)], 0⟩,
  -- 387 root upper column 28 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 12
  ⟨[(28, 1)], 0⟩
]

private def node4 : Refutation 314 :=
  (.combination [
    (0, 1080869604), (1, 516018186), (2, 2161739208), (3, 477539283), (4, 362889466), (5, 20965173),
    (6, 20965173), (7, 2659869), (8, 407762), (9, 1188870), (10, 23625042), (11, 44590215),
    (12, 1063237), (13, 23625042), (14, 44590215), (15, 15078408), (16, 1063237), (18, 20965173),
    (19, 12985890), (20, 15078408), (22, 20965173), (23, 15078408), (24, 15078408), (25, 2252107),
    (26, 23217280), (27, 15078408), (28, 12985890), (29, 12826301), (31, 8138872), (32, 36451343),
    (35, 13393652), (36, 36451343), (39, 15486170), (40, 407762), (41, 21372935), (42, 14015171),
    (43, 407762), (44, 21372935), (45, 14015171), (47, 37232451), (48, 16267278), (49, 37232451),
    (50, 16267278), (51, 19901936), (52, 1063237), (54, 1063237), (55, 15078408), (56, 20965173),
    (58, 14015171), (59, 58605386), (60, 37640213), (62, 58605386), (63, 37640213), (64, 696946497),
    (65, 251931108), (69, 18299065), (70, 4017630), (75, 18299065), (76, 18299065), (81, 142255804),
    (83, 4017630), (88, 18299065), (89, 18299065), (93, 18299065), (94, 18299065), (96, 123956739),
    (98, 18299065), (100, 4017630), (101, 123956739), (102, 123956739), (103, 8035260), (108, 18299065),
    (112, 4017630), (113, 119939109), (114, 18299065), (115, 14281435), (116, 14281435), (118, 4017630),
    (120, 4017630), (121, 10263805), (122, 10263805), (123, 142255804), (125, 14281435), (126, 14281435),
    (132, 14281435), (134, 14281435), (139, 127974369), (141, 32580500), (142, 4017630), (143, 127974369),
    (145, 127974369), (148, 4017630), (149, 4017630), (150, 4017630), (151, 12384123), (152, 24214007),
    (153, 8035260), (154, 4017630), (155, 4017630), (157, 131991999), (158, 36598130), (159, 8035260),
    (160, 2642820784), (161, 406664157), (162, 404038704), (163, 425784985), (164, 425784985), (165, 388233220),
    (166, 6898090800), (167, 516018186), (168, 1076851974), (170, 6664909767), (171, 586893312), (172, 696946497),
    (173, 259966368), (174, 6619014963), (175, 586893312), (176, 700964127), (177, 259966368), (178, 6668946517),
    (179, 490331168), (180, 739790802), (181, 209086803), (182, 428071508), (183, 6648468342), (184, 589236636),
    (185, 739790802), (186, 233300810), (187, 6774604881), (188, 589236636), (189, 739790802), (190, 245684933),
    (191, 309122271), (192, 3783043614), (193, 540434802), (194, 1080869604), (196, 5153385024), (197, 539441629),
    (198, 583363918), (199, 207027092), (200, 207027092), (202, 15752718), (203, 2625453), (204, 27025284),
    (205, 4504214), (206, 27025284), (207, 4504214), (208, 238823232), (209, 39803872), (210, 17238996),
    (212, 2873166), (214, 169309734), (215, 28218289), (221, 56956906), (222, 47250084), (223, 47250084),
    (224, 42745870), (225, 45371323), (227, 41682633), (228, 44308086), (231, 2092518), (236, 363952703),
    (239, 417462898), (240, 84528886), (241, 71542996), (242, 177302072), (243, 95865230), (245, 97496278),
    (248, 1063237), (254, 136433984), (255, 152107596), (256, 155554812), (257, 155554812), (258, 113985417),
    (259, 172122770), (260, 102095179), (264, 4017630), (267, 15078408), (268, 57824278), (269, 14015171),
    (270, 62328492), (271, 57824278), (272, 2092518), (273, 47250084), (274, 57824278), (275, 1063237),
    (276, 45371323), (278, 61265255), (279, 59386494), (280, 61265255), (281, 59386494), (283, 1063237),
    (284, 42745870), (285, 30292915), (286, 62328492), (287, 42745870), (288, 46400604), (289, 61265255),
    (290, 42745870), (291, 44308086), (294, 123956739), (295, 123956739), (296, 105657674), (302, 14281435),
    (304, 10263805), (305, 10263805), (306, 14281435), (307, 10263805), (309, 4017630), (310, 127974369),
    (311, 131991999), (312, 109675304), (314, 226128726), (315, 1548054558), (316, 888665482), (317, 229276406),
    (318, 822276024), (320, 1032036372), (321, 372647296), (322, 516018186), (324, 720814464), (325, 368363221),
    (326, 15911978), (327, 177013761), (329, 393887520), (330, 41436277), (331, 66960576), (333, 787775040),
    (334, 418320277), (335, 48865514), (336, 154006107), (337, 460848096), (338, 91393333), (339, 133921152),
    (340, 66960576), (341, 706803854), (342, 353401927), (344, 387591092), (345, 65973896), (346, 425559489),
    (347, 72157562), (348, 144315124), (349, 72157562), (350, 957141684), (351, 546516922), (352, 135892160),
    (353, 246163898), (354, 601205858), (355, 190581096), (356, 245270032), (357, 122635016), (358, 882836946),
    (359, 486227355), (360, 89617764), (361, 231181940), (362, 539285243), (363, 142675652), (364, 195733540),
    (365, 97866770), (366, 2161739208), (367, 1080869604), (371, 1621304406), (372, 540434802), (373, 1080869604),
    (374, 540434802), (375, 915603964), (376, 540330375), (377, 165056786), (379, 583189427), (380, 207915838),
    (381, 250774890), (382, 125387445), (383, 332414537), (384, 308581405), (385, 435163597), (386, 307759642),
    (387, 307759642), (388, 432670016), (389, 443711293), (390, 434465283)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node4_checked : check (⟨[(289, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(290, 1)], 0⟩ :: rows) node4 = true :=
  by decide +kernel

private def node5 : Refutation 314 :=
  (.combination [
    (0, 160985), (1, 46156), (3, 62180), (4, 44230), (5, 438), (6, 438),
    (7, 944), (8, 944), (9, 3256), (10, 3694), (11, 4132), (13, 3694),
    (14, 4132), (15, 1368), (17, 2312), (18, 2750), (19, 1368), (20, 1368),
    (21, 2312), (22, 2750), (23, 1368), (24, 1368), (25, 2312), (26, 2750),
    (27, 1368), (28, 1368), (30, 944), (31, 1382), (32, 438), (36, 438),
    (41, 438), (42, 1368), (44, 438), (45, 1368), (46, 1152), (47, 2750),
    (48, 2312), (49, 2750), (50, 2312), (51, 1382), (53, 944), (54, 1152),
    (55, 1368), (56, 2534), (57, 2096), (58, 216), (59, 2284), (60, 3694),
    (61, 1848), (62, 4132), (63, 3694), (64, 74540), (65, 31774), (67, 696),
    (69, 1842), (70, 5290), (71, 1842), (72, 1842), (73, 1392), (74, 1146),
    (75, 3684), (76, 7132), (77, 1146), (78, 1146), (80, 1146), (81, 12809),
    (83, 6436), (84, 696), (85, 696), (86, 1392), (88, 7378), (89, 5986),
    (93, 7378), (94, 5986), (96, 10517), (97, 4840), (100, 5290), (101, 9821),
    (102, 9821), (103, 10580), (104, 4840), (105, 4840), (106, 1392), (110, 5536),
    (111, 5536), (113, 4285), (117, 696), (118, 1842), (119, 3448), (120, 696),
    (123, 16257), (124, 3448), (127, 1392), (130, 1392), (131, 4594), (132, 696),
    (134, 696), (137, 4594), (139, 15807), (141, 1842), (142, 5290), (143, 15111),
    (145, 15111), (148, 450), (149, 450), (150, 450), (152, 2292), (153, 10580),
    (154, 1146), (155, 1146), (156, 1392), (157, 16257), (158, 3684), (159, 11972),
    (160, 316714), (161, 51098), (162, 51098), (163, 52480), (164, 49716), (165, 52480),
    (166, 825175), (167, 59348), (168, 114583), (169, 6596), (170, 830616), (171, 63494),
    (172, 90452), (173, 27834), (174, 760740), (175, 57966), (176, 85620), (177, 24374),
    (178, 777314), (179, 63548), (180, 74554), (181, 31774), (182, 34436), (183, 777432),
    (184, 70430), (185, 77324), (186, 34066), (187, 533028), (188, 48214), (189, 54412),
    (190, 22262), (191, 21932), (192, 830997), (193, 69782), (194, 119873), (196, 342384),
    (197, 35644), (198, 34258), (199, 15050), (200, 1874), (219, 2764), (220, 11108),
    (221, 19466), (222, 2764), (224, 2764), (225, 5528), (226, 2698), (227, 2764),
    (234, 1848), (237, 2528), (238, 24), (239, 44516), (240, 19132), (241, 18436),
    (242, 11006), (243, 4596), (245, 4132), (246, 40246), (252, 14), (254, 10350),
    (255, 11046), (256, 12878), (257, 13574), (258, 11732), (259, 6638), (260, 2042),
    (264, 696), (266, 2764), (267, 1368), (268, 4132), (269, 216), (270, 4132),
    (271, 4132), (273, 2764), (274, 4132), (276, 7388), (277, 1860), (278, 4132),
    (279, 8756), (280, 4132), (281, 8756), (282, 7388), (283, 1152), (284, 3916),
    (285, 7172), (286, 2284), (287, 916), (288, 5540), (289, 2980), (290, 2764),
    (291, 7388), (292, 1146), (293, 1146), (294, 9125), (295, 4285), (296, 9125),
    (297, 4840), (298, 3694), (300, 3694), (301, 1392), (306, 696), (309, 450),
    (310, 14415), (311, 16257), (312, 13269), (314, 10056), (315, 151660), (316, 88189),
    (317, 24718), (318, 101391), (320, 98908), (321, 35437), (322, 46156), (324, 86972),
    (325, 43486), (327, 41744), (328, 6960), (329, 51312), (330, 7826), (331, 15652),
    (332, 7826), (333, 85620), (334, 42810), (336, 36872), (337, 52028), (338, 9218),
    (339, 18436), (340, 9218), (341, 63548), (342, 31774), (344, 33018), (345, 22012),
    (346, 31774), (350, 77324), (351, 38662), (353, 9192), (354, 40960), (355, 2298),
    (356, 4596), (357, 2298), (358, 59284), (359, 31266), (360, 3248), (361, 9888),
    (362, 33332), (363, 5314), (364, 7380), (365, 3690), (366, 279128), (367, 199501),
    (368, 119874), (370, 41112), (371, 209346), (372, 129719), (373, 139564), (374, 69782),
    (375, 46732), (376, 27524), (377, 8316), (378, 4158), (379, 26138), (380, 6930),
    (381, 5544), (383, 6026), (384, 25048), (385, 32813), (386, 33336), (387, 32660),
    (388, 37417), (389, 36233), (390, 31325)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node5_checked : check (⟨[(289, -1)], -1⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(290, 1)], 0⟩ :: rows) node5 = true :=
  by decide +kernel

private def node3 : Refutation 314 :=
  .split 289 0 node4 node5

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node3_checked : check (⟨[(235, 1)], 0⟩ :: ⟨[(290, 1)], 0⟩ :: rows) node3 = true :=
  Bool.and_eq_true_iff.mpr ⟨node4_checked, node5_checked⟩

private def node6 : Refutation 314 :=
  (.combination [
    (0, 16030630), (1, 2373840), (2, 941976), (3, 839664), (6, 7296), (8, 19484),
    (9, 19484), (10, 19484), (12, 19484), (13, 19484), (16, 12188), (17, 12188),
    (18, 94392), (19, 94392), (20, 12188), (21, 12188), (22, 94392), (23, 94392),
    (24, 19484), (25, 19484), (27, 94392), (28, 74908), (30, 19484), (31, 82204),
    (34, 82204), (35, 82204), (38, 82204), (41, 94392), (44, 94392), (46, 101688),
    (47, 101688), (48, 101688), (49, 101688), (54, 94392), (57, 94392), (58, 101688),
    (59, 101688), (61, 101688), (62, 101688), (63, 1263456), (64, 604368), (65, 5472),
    (67, 133152), (68, 2736), (69, 30428), (70, 8208), (71, 2736), (72, 8208),
    (73, 141360), (74, 10944), (75, 182732), (76, 5472), (78, 2736), (79, 138624),
    (80, 368884), (82, 35900), (86, 130416), (87, 27091), (88, 35900), (91, 133152),
    (92, 45352), (93, 30428), (95, 360676), (96, 157507), (99, 30428), (100, 355204),
    (101, 360676), (102, 50824), (103, 18883), (104, 24355), (105, 23733), (106, 114269),
    (108, 8809), (109, 37144), (110, 42616), (112, 456684), (114, 138624), (115, 144096),
    (119, 30428), (120, 113668), (121, 102724), (122, 347908), (125, 5472), (127, 38304),
    (128, 238944), (130, 30428), (132, 5472), (134, 10944), (135, 138624), (136, 35900),
    (137, 30428), (138, 345172), (139, 99988), (140, 116404), (142, 370128), (144, 375600),
    (146, 20976), (147, 8208), (148, 2736), (149, 141360), (150, 8208), (151, 8208),
    (152, 62991), (153, 13680), (154, 8208), (155, 10944), (156, 522432), (157, 16416),
    (158, 86724), (159, 5318140), (160, 883524), (161, 883524), (162, 876228), (163, 847044),
    (164, 883524), (165, 14130158), (166, 2230698), (167, 2379892), (169, 14355594), (170, 1188588),
    (171, 1376130), (172, 594294), (173, 12891960), (174, 1130220), (175, 1316520), (176, 534060),
    (177, 14418144), (178, 1036368), (179, 1679328), (180, 411024), (181, 751944), (182, 13197888),
    (183, 1247040), (184, 1301760), (185, 607104), (186, 11227176), (187, 1071600), (188, 1071600),
    (189, 533064), (190, 751944), (191, 12114144), (192, 941976), (193, 2373840), (195, 11251800),
    (196, 1071600), (197, 1071600), (198, 535800), (199, 424368), (203, 87552), (204, 14592),
    (218, 29184), (219, 87720), (220, 87720), (221, 14592), (224, 14592), (227, 14592),
    (228, 354666), (229, 449058), (234, 5472), (235, 280728), (236, 102600), (239, 187542),
    (240, 124200), (241, 428640), (242, 21888), (245, 558936), (250, 23483), (253, 137796),
    (254, 137796), (255, 100072), (256, 97336), (257, 153943), (258, 60772), (259, 63508),
    (260, 5472), (261, 5472), (262, 5472), (263, 35900), (264, 35900), (265, 14592),
    (266, 94392), (267, 94392), (268, 94392), (269, 108984), (270, 94392), (272, 108984),
    (273, 94392), (275, 38968), (276, 24376), (277, 108984), (278, 133360), (279, 108984),
    (280, 133360), (281, 24376), (284, 38968), (285, 108984), (287, 38968), (288, 108984),
    (290, 38968), (293, 355204), (294, 179436), (295, 352468), (297, 16147), (298, 12789),
    (299, 34408), (300, 14924), (301, 138624), (302, 135888), (303, 110932), (309, 370128),
    (310, 245184), (311, 367392), (313, 424288), (314, 9519568), (315, 7139676), (316, 4759784),
    (317, 2379892), (319, 7288870), (320, 4908978), (321, 5058172), (322, 2827474), (323, 1188588),
    (324, 594294), (326, 562626), (327, 375084), (328, 594294), (332, 1316520), (333, 658260),
    (335, 248400), (336, 720360), (337, 62100), (338, 124200), (339, 62100), (340, 1679328),
    (341, 839664), (343, 857280), (345, 1053984), (346, 214320), (347, 428640), (348, 214320),
    (349, 1345536), (350, 672768), (353, 705600), (354, 32832), (355, 65664), (356, 32832),
    (357, 1088016), (358, 549480), (359, 10944), (360, 5472), (361, 549480), (362, 10944),
    (363, 10944), (364, 5472), (365, 3767904), (366, 1953000), (367, 138096), (370, 2825928),
    (371, 1011024), (372, 1883952), (373, 941976), (374, 1071600), (375, 535800), (378, 535800),
    (382, 413424), (383, 538040), (384, 732400), (385, 450219), (386, 433824), (387, 898115),
    (388, 991656), (389, 988920)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node6_checked : check (⟨[(235, -1)], -1⟩ :: ⟨[(290, 1)], 0⟩ :: rows) node6 = true :=
  by decide +kernel

private def node2 : Refutation 314 :=
  .split 235 0 node3 node6

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node2_checked : check (⟨[(290, 1)], 0⟩ :: rows) node2 = true :=
  Bool.and_eq_true_iff.mpr ⟨node3_checked, node6_checked⟩

private def node7 : Refutation 314 :=
  (.combination [
    (0, 58240), (1, 6685), (2, 2275), (7, 735), (8, 735), (9, 735),
    (11, 735), (12, 735), (15, 735), (16, 735), (19, 735), (20, 735),
    (23, 735), (24, 735), (28, 735), (29, 735), (31, 735), (32, 735),
    (35, 735), (36, 735), (62, 6475), (63, 2135), (67, 140), (68, 175),
    (69, 105), (70, 105), (73, 245), (74, 280), (75, 105), (76, 105),
    (79, 280), (80, 280), (82, 105), (83, 105), (86, 280), (87, 280),
    (88, 105), (89, 105), (91, 280), (92, 350), (93, 35), (97, 140),
    (99, 35), (100, 35), (102, 35), (103, 35), (107, 140), (108, 35),
    (109, 35), (116, 140), (117, 70), (120, 70), (122, 70), (125, 70),
    (128, 140), (129, 70), (132, 70), (135, 70), (139, 140), (140, 175),
    (142, 140), (144, 140), (145, 210), (150, 140), (151, 210), (152, 140),
    (153, 140), (154, 140), (156, 350), (157, 350), (158, 26145), (159, 4480),
    (160, 4480), (161, 4480), (162, 4480), (163, 4480), (164, 69440), (165, 4480),
    (166, 6720), (167, 2240), (168, 69440), (169, 4480), (170, 6720), (171, 2240),
    (172, 62265), (173, 5215), (174, 6580), (175, 2380), (176, 58551), (177, 6829),
    (178, 6475), (179, 2135), (180, 2275), (181, 60585), (182, 6685), (183, 6685),
    (184, 2275), (185, 60375), (186, 6685), (187, 6685), (188, 2275), (189, 2275),
    (190, 60375), (191, 6685), (192, 6475), (193, 2275), (194, 59535), (195, 6685),
    (196, 6475), (197, 2275), (198, 420), (199, 2135), (209, 26460), (210, 4410),
    (211, 26460), (213, 4410), (214, 210), (215, 840), (216, 175), (230, 48),
    (231, 48), (236, 1190), (237, 2240), (238, 2240), (239, 910), (240, 44),
    (242, 70), (245, 140), (247, 735), (248, 140), (251, 280), (252, 1960),
    (253, 1960), (254, 1960), (255, 1960), (256, 1925), (261, 35), (274, 1470),
    (275, 1470), (277, 1470), (279, 1470), (280, 1470), (283, 1470), (286, 1470),
    (289, 1470), (292, 35), (295, 35), (306, 140), (309, 140), (311, 140),
    (313, 4480), (314, 2240), (316, 6720), (317, 4480), (318, 2240), (322, 4480),
    (323, 2240), (325, 6720), (326, 4480), (327, 2240), (331, 6580), (332, 3290),
    (334, 1820), (335, 3745), (336, 455), (337, 910), (338, 455), (339, 12826),
    (340, 8530), (341, 4234), (342, 2205), (344, 8132), (345, 3836), (346, 3438),
    (347, 879), (348, 13090), (349, 8680), (350, 4270), (351, 2135), (352, 8680),
    (353, 4270), (354, 4270), (355, 2135), (356, 12880), (357, 8470), (358, 4060),
    (359, 1925), (360, 8470), (361, 4060), (362, 4060), (363, 1925), (364, 13090),
    (365, 8890), (366, 4690), (367, 2765), (369, 8680), (370, 4480), (371, 4270),
    (372, 2135), (373, 12250), (374, 8050), (375, 3850), (376, 1925), (377, 7840),
    (378, 3640), (379, 3430), (380, 1295), (381, 1995), (382, 1960), (383, 2240),
    (384, 2240), (385, 2310), (386, 2240), (387, 4270), (388, 4340)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node7_checked : check (⟨[(290, -1)], -1⟩ :: rows) node7 = true :=
  by decide +kernel

private def certificate : Refutation 314 :=
  .split 290 0 node2 node7

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem checked : check (rows) certificate = true :=
  Bool.and_eq_true_iff.mpr ⟨node2_checked, node7_checked⟩

private theorem no_profile (x : Fin 314 → ℤ) (h : ∀ r ∈ rows, lhs x r ≤ r.rhs) : False :=
  false_of_checked x rows certificate checked h

open D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
open Q9DisconnectedRowCatalogue

def layout : Bool → Finset Q9MonochromaticProfiles.Mask
  | false => {0, 1, 2, 3, 4, 9, 12}
  | true => {15}

private def exposures : List (Bool × Q9MonochromaticProfiles.Mask) := [(false, 0), (false, 1), (false, 2), (false, 3), (false, 4), (false, 9), (false, 12), (true, 15)]

private def columns : Vector Q9ProfileRows.Variable 314 :=
  ⟨profileColumns layout exposures, by decide +kernel⟩

private def specs : List Spec := [
  .chosenSum false true,
  .oppositeSum false true,
  .freeSum false true,
  .edgeSum false 0 true,
  .edgeSum false 1 false,
  .edgeSum false 2 false,
  .edgeSum false 3 false,
  .chosenDegree false 0 false,
  .oppositeDegree false 0 true,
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
  .chosenDegree false 4 false,
  .oppositeDegree false 4 true,
  .edgeTarget false 4 0,
  .edgeTarget false 4 1,
  .chosenDegree false 5 true,
  .chosenDegree false 5 false,
  .oppositeDegree false 5 true,
  .chosenDegree false 6 true,
  .chosenDegree false 6 false,
  .oppositeDegree false 6 true,
  .oppositeDegree false 6 false,
  .chosenDegree false 7 true,
  .chosenDegree false 7 false,
  .oppositeDegree false 7 true,
  .oppositeDegree false 7 false,
  .chosenDegree false 8 false,
  .oppositeDegree false 8 true,
  .edgeSource false 8 1,
  .chosenDegree false 9 false,
  .oppositeDegree false 9 true,
  .edgeTarget false 9 1,
  .edgeTarget false 9 2,
  .chosenDegree false 10 true,
  .oppositeDegree false 10 false,
  .chosenDegree false 11 true,
  .oppositeDegree false 11 false,
  .chosenDegree false 12 true,
  .oppositeDegree false 12 true,
  .oppositeDegree false 12 false,
  .edgeTarget false 12 0,
  .edgeTarget false 12 1,
  .chosenDegree false 13 true,
  .oppositeDegree false 13 false,
  .edgeTarget false 13 1,
  .chosenDegree false 14 true,
  .oppositeDegree false 14 false,
  .edgeTarget false 14 0,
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
  .chosenDegree true 1 false,
  .oppositeDegree true 1 true,
  .edgeTarget true 1 0,
  .edgeTarget true 1 1,
  .edgeSource true 1 2,
  .edgeSource true 1 3,
  .edgeTarget true 1 3,
  .chosenDegree true 2 false,
  .oppositeDegree true 2 true,
  .edgeTarget true 2 0,
  .edgeTarget true 2 1,
  .edgeSource true 2 2,
  .edgeSource true 2 3,
  .chosenDegree true 3 false,
  .oppositeDegree true 3 true,
  .edgeTarget true 3 1,
  .edgeSource true 3 2,
  .edgeSource true 3 3,
  .chosenDegree true 4 true,
  .edgeSource true 4 0,
  .edgeSource true 4 1,
  .edgeTarget true 4 2,
  .edgeSource true 4 3,
  .edgeTarget true 4 3,
  .chosenDegree true 5 true,
  .oppositeDegree true 5 false,
  .edgeSource true 5 3,
  .chosenDegree true 6 true,
  .oppositeDegree true 6 false,
  .edgeSource true 6 0,
  .edgeTarget true 6 1,
  .edgeTarget true 6 2,
  .edgeSource true 6 3,
  .chosenDegree true 7 true,
  .oppositeDegree true 7 false,
  .edgeSource true 7 1,
  .edgeTarget true 7 1,
  .edgeTarget true 7 2,
  .chosenDegree true 8 true,
  .oppositeDegree true 8 false,
  .edgeTarget true 8 0,
  .edgeTarget true 8 2,
  .edgeTarget true 8 3,
  .chosenDegree true 9 true,
  .edgeSource true 9 0,
  .edgeSource true 9 1,
  .edgeSource true 9 2,
  .edgeTarget true 9 3,
  .chosenDegree true 10 true,
  .oppositeDegree true 10 false,
  .edgeSource true 10 0,
  .edgeSource true 10 1,
  .edgeTarget true 10 1,
  .edgeSource true 10 2,
  .edgeTarget true 10 3,
  .chosenDegree true 11 true,
  .chosenDegree true 11 false,
  .oppositeDegree true 11 false,
  .edgeTarget true 11 0,
  .edgeTarget true 11 1,
  .edgeTarget true 11 3,
  .chosenDegree true 12 true,
  .edgeSource true 12 0,
  .edgeSource true 12 1,
  .edgeSource true 12 2,
  .edgeTarget true 12 3,
  .chosenDegree true 13 true,
  .oppositeDegree true 13 true,
  .oppositeDegree true 13 false,
  .edgeTarget true 13 2,
  .edgeTarget true 13 3,
  .chosenDegree true 14 false,
  .oppositeDegree true 14 true,
  .edgeTarget true 14 1,
  .edgeSource true 14 2,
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
  .totalCap 1,
  .totalCap 2,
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
  .mixedOneHot 8 false,
  .mixedChosen false 8 false,
  .mixedChosen true 8 false,
  .mixedOpposite 8,
  .totalCap 9,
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
  .exposedJoint true 15,
  .exposureLink false 1 2,
  .exposureCap false 1,
  .exposureLink false 2 3,
  .exposureCap false 2,
  .exposureLink false 3 2,
  .exposureCap false 3,
  .exposureLink false 4 0,
  .exposureCap false 4,
  .exposureLink false 9 1,
  .exposureLink false 9 2,
  .exposureCap false 9,
  .exposureLink false 12 0,
  .exposureLink false 12 1,
  .exposureCap false 12,
  .exposureLink true 15 2,
  .exposureLink true 15 0,
  .exposureCap true 15,
  .midpointJoint 3 15 7 2 3,
  .midpointJoint 9 15 11 1 2,
  .midpointJoint 12 15 14 1 0,
  .edgeOverlap false 2 1,
  .edgeOverlap false 3 1,
  .edgeOverlap false 4 2,
  .edgeOverlap false 9 3,
  .crossOpposite false 12 0,
  .edgeOverlap false 12 2,
  .edgeOverlap false 12 3,
  .mixedFree false 5,
  .mixedFiveOpposite false 5,
  .mixedFiveOpposite false 6,
  .mixedFree false 8,
  .mixedFiveOpposite false 8,
  .mixedFree false 14,
  .crossOpposite true 15 0,
  .crossOpposite true 15 1,
  .crossOpposite true 15 2,
  .crossOpposite true 15 3,
  .receiver true 5,
  .receiver true 6,
  .receiver true 7,
  .receiver true 8,
  .receiver true 10,
  .mixedFree true 11,
  .receiver true 11,
  .receiver true 13,
  .mixedFiveOpposite true 13,
  .receiver true 14,
  .chosenLowerMixed false 7,
  .chosenLowerMixed true 5,
  .chosenLowerMixed true 6,
  .chosenLowerMixed true 8,
  .nonneg (.opposite false 15),
  .nonneg (.opposite true 0),
  .nonneg (.opposite true 1),
  .nonneg (.opposite true 2),
  .nonneg (.opposite true 3),
  .nonneg (.opposite true 4),
  .nonneg (.opposite true 9),
  .nonneg (.opposite true 12),
  .nonneg (.free true 2),
  .nonneg (.free true 3),
  .nonneg (.free true 4),
  .nonneg (.free true 9),
  .nonneg (.free true 12),
  .nonneg (.edge false 3 1),
  .nonneg (.edge false 5 0),
  .nonneg (.edge false 5 2),
  .nonneg (.edge false 5 3),
  .nonneg (.edge false 6 1),
  .nonneg (.edge false 6 2),
  .nonneg (.edge false 7 0),
  .nonneg (.edge false 7 1),
  .nonneg (.edge false 7 2),
  .nonneg (.edge false 8 2),
  .nonneg (.edge false 8 3),
  .nonneg (.edge false 9 3),
  .nonneg (.edge false 10 1),
  .nonneg (.edge false 10 3),
  .nonneg (.edge false 11 1),
  .nonneg (.edge false 11 3),
  .nonneg (.edge false 12 3),
  .nonneg (.edge false 13 0),
  .nonneg (.edge false 13 2),
  .nonneg (.edge false 13 3),
  .nonneg (.edge false 14 1),
  .nonneg (.edge false 14 2),
  .nonneg (.edge false 14 3),
  .nonneg (.edge false 15 1),
  .nonneg (.edge false 15 2),
  .nonneg (.edge false 15 3),
  .nonneg (.edge true 2 1),
  .nonneg (.edge true 3 1),
  .nonneg (.edge true 5 0),
  .nonneg (.edge true 5 1),
  .nonneg (.edge true 5 2),
  .nonneg (.edge true 6 1),
  .nonneg (.edge true 6 2),
  .nonneg (.edge true 7 0),
  .nonneg (.edge true 7 2),
  .nonneg (.edge true 7 3),
  .nonneg (.edge true 8 0),
  .nonneg (.edge true 8 2),
  .nonneg (.edge true 8 3),
  .nonneg (.edge true 10 3),
  .nonneg (.edge true 11 1),
  .nonneg (.edge true 11 3),
  .nonneg (.edge true 12 0),
  .nonneg (.edge true 12 1),
  .nonneg (.edge true 13 0),
  .nonneg (.edge true 13 1),
  .nonneg (.edge true 13 2),
  .nonneg (.edge true 14 0),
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
  .nonneg (.mix 13 1 5),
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
  .chosenZero false 15,
  .chosenZero true 0,
  .chosenZero true 1,
  .chosenZero true 2,
  .chosenZero true 3,
  .chosenZero true 4,
  .chosenZero true 9,
  .chosenZero true 12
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

end Q9DisconnectedEightReplay14
