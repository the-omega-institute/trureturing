/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9DisconnectedEightReplay30
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact integer refutation for a disconnected eight-pure representative. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9IntegerProfileReplay
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9DisconnectedRowCatalogue

-- Generated from disconnected-exact.jsonl line 30 by generate.py.
-- Pure false masks [0, 1, 2, 4, 9, 11] and pure true masks [7, 14].
-- Row comments name the source and its explicit colour, mask and axis arguments.
-- Lean checks the annotations against the exact sparse rows and layout.

/-! Verified row and integer certificates for a transverse orbit representative. -/

set_option autoImplicit false

namespace Q9DisconnectedEightReplay30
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
  -- 5 matrix[5] upper · Q9ProfileRows.edge_sum(false, 2) [equality, left ≤ right]
  ⟨[(98, 1), (102, 1), (106, 1), (110, 1), (114, 1), (118, 1), (122, 1), (126, 1), (130, 1), (134, 1), (138, 1), (142, 1), (146, 1), (150, 1), (154, 1), (158, 1), (224, -1)], 0⟩,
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
  -- 11 matrix[22] upper · Q9ProfileRows.edge_target(false, 0, 3)
  ⟨[(40, -1), (99, 1)], 0⟩,
  -- 12 matrix[25] upper · Q9ProfileRows.chosen_degree(false, 1) [equality, left ≤ right]
  ⟨[(1, 3), (65, -1), (100, -1), (101, -1), (102, -1), (103, -1)], 0⟩,
  -- 13 matrix[26] lower · Q9ProfileRows.opposite_degree(false, 1) [equality, right ≤ left]
  ⟨[(33, -3), (65, 1), (96, 1), (109, 1), (118, 1), (135, 1)], 0⟩,
  -- 14 matrix[32] upper · Q9ProfileRows.edge_target(false, 1, 1)
  ⟨[(35, -1), (101, 1)], 0⟩,
  -- 15 matrix[36] upper · Q9ProfileRows.edge_target(false, 1, 2)
  ⟨[(37, -1), (102, 1)], 0⟩,
  -- 16 matrix[43] upper · Q9ProfileRows.chosen_degree(false, 2) [equality, left ≤ right]
  ⟨[(2, 3), (66, -1), (104, -1), (105, -1), (106, -1), (107, -1)], 0⟩,
  -- 17 matrix[44] lower · Q9ProfileRows.opposite_degree(false, 2) [equality, right ≤ left]
  ⟨[(34, -3), (66, 1), (97, 1), (108, 1), (122, 1), (139, 1)], 0⟩,
  -- 18 matrix[46] upper · Q9ProfileRows.edge_target(false, 2, 0)
  ⟨[(35, -1), (104, 1)], 0⟩,
  -- 19 matrix[54] upper · Q9ProfileRows.edge_target(false, 2, 2)
  ⟨[(38, -1), (106, 1)], 0⟩,
  -- 20 matrix[58] upper · Q9ProfileRows.edge_target(false, 2, 3)
  ⟨[(42, -1), (107, 1)], 0⟩,
  -- 21 matrix[61] upper · Q9ProfileRows.chosen_degree(false, 3) [equality, left ≤ right]
  ⟨[(3, 3), (67, -1), (108, -1), (109, -1), (110, -1), (111, -1)], 0⟩,
  -- 22 matrix[62] lower · Q9ProfileRows.opposite_degree(false, 3) [equality, right ≤ left]
  ⟨[(35, -3), (67, 1), (101, 1), (104, 1), (126, 1), (143, 1)], 0⟩,
  -- 23 matrix[72] upper · Q9ProfileRows.edge_target(false, 3, 2)
  ⟨[(39, -1), (110, 1)], 0⟩,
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
  -- 31 matrix[98] lower · Q9ProfileRows.opposite_degree(false, 5) [equality, right ≤ left]
  ⟨[(37, -3), (69, 1), (102, 1), (112, 1), (125, 1), (151, 1)], 0⟩,
  -- 32 matrix[98] upper · Q9ProfileRows.opposite_degree(false, 5) [equality, left ≤ right]
  ⟨[(37, 3), (69, -1), (102, -1), (112, -1), (125, -1), (151, -1)], 0⟩,
  -- 33 matrix[104] upper · Q9ProfileRows.edge_target(false, 5, 1)
  ⟨[(39, -1), (117, 1)], 0⟩,
  -- 34 matrix[115] lower · Q9ProfileRows.chosen_degree(false, 6) [equality, right ≤ left]
  ⟨[(6, -3), (70, 1), (120, 1), (121, 1), (122, 1), (123, 1)], 0⟩,
  -- 35 matrix[116] upper · Q9ProfileRows.opposite_degree(false, 6) [equality, left ≤ right]
  ⟨[(38, 3), (70, -1), (106, -1), (113, -1), (124, -1), (155, -1)], 0⟩,
  -- 36 matrix[117] upper · Q9ProfileRows.edge_source(false, 6, 0)
  ⟨[(6, -1), (120, 1)], 0⟩,
  -- 37 matrix[118] upper · Q9ProfileRows.edge_target(false, 6, 0)
  ⟨[(39, -1), (120, 1)], 0⟩,
  -- 38 matrix[129] upper · Q9ProfileRows.edge_source(false, 6, 3)
  ⟨[(6, -1), (123, 1)], 0⟩,
  -- 39 matrix[130] upper · Q9ProfileRows.edge_target(false, 6, 3)
  ⟨[(46, -1), (123, 1)], 0⟩,
  -- 40 matrix[133] lower · Q9ProfileRows.chosen_degree(false, 7) [equality, right ≤ left]
  ⟨[(7, -3), (71, 1), (124, 1), (125, 1), (126, 1), (127, 1)], 0⟩,
  -- 41 matrix[134] upper · Q9ProfileRows.opposite_degree(false, 7) [equality, left ≤ right]
  ⟨[(39, 3), (71, -1), (110, -1), (117, -1), (120, -1), (159, -1)], 0⟩,
  -- 42 matrix[151] lower · Q9ProfileRows.chosen_degree(false, 8) [equality, right ≤ left]
  ⟨[(8, -3), (72, 1), (128, 1), (129, 1), (130, 1), (131, 1)], 0⟩,
  -- 43 matrix[151] upper · Q9ProfileRows.chosen_degree(false, 8) [equality, left ≤ right]
  ⟨[(8, 3), (72, -1), (128, -1), (129, -1), (130, -1), (131, -1)], 0⟩,
  -- 44 matrix[152] lower · Q9ProfileRows.opposite_degree(false, 8) [equality, right ≤ left]
  ⟨[(40, -3), (72, 1), (99, 1), (132, 1), (137, 1), (146, 1)], 0⟩,
  -- 45 matrix[161] upper · Q9ProfileRows.edge_source(false, 8, 2)
  ⟨[(8, -1), (130, 1)], 0⟩,
  -- 46 matrix[169] upper · Q9ProfileRows.chosen_degree(false, 9) [equality, left ≤ right]
  ⟨[(9, 3), (73, -1), (132, -1), (133, -1), (134, -1), (135, -1)], 0⟩,
  -- 47 matrix[170] lower · Q9ProfileRows.opposite_degree(false, 9) [equality, right ≤ left]
  ⟨[(41, -3), (73, 1), (103, 1), (128, 1), (141, 1), (150, 1)], 0⟩,
  -- 48 matrix[172] upper · Q9ProfileRows.edge_target(false, 9, 0)
  ⟨[(40, -1), (132, 1)], 0⟩,
  -- 49 matrix[180] upper · Q9ProfileRows.edge_target(false, 9, 2)
  ⟨[(45, -1), (134, 1)], 0⟩,
  -- 50 matrix[187] lower · Q9ProfileRows.chosen_degree(false, 10) [equality, right ≤ left]
  ⟨[(10, -3), (74, 1), (136, 1), (137, 1), (138, 1), (139, 1)], 0⟩,
  -- 51 matrix[187] upper · Q9ProfileRows.chosen_degree(false, 10) [equality, left ≤ right]
  ⟨[(10, 3), (74, -1), (136, -1), (137, -1), (138, -1), (139, -1)], 0⟩,
  -- 52 matrix[188] lower · Q9ProfileRows.opposite_degree(false, 10) [equality, right ≤ left]
  ⟨[(42, -3), (74, 1), (107, 1), (129, 1), (140, 1), (154, 1)], 0⟩,
  -- 53 matrix[188] upper · Q9ProfileRows.opposite_degree(false, 10) [equality, left ≤ right]
  ⟨[(42, 3), (74, -1), (107, -1), (129, -1), (140, -1), (154, -1)], 0⟩,
  -- 54 matrix[197] upper · Q9ProfileRows.edge_source(false, 10, 2)
  ⟨[(10, -1), (138, 1)], 0⟩,
  -- 55 matrix[198] upper · Q9ProfileRows.edge_target(false, 10, 2)
  ⟨[(46, -1), (138, 1)], 0⟩,
  -- 56 matrix[205] upper · Q9ProfileRows.chosen_degree(false, 11) [equality, left ≤ right]
  ⟨[(11, 3), (75, -1), (140, -1), (141, -1), (142, -1), (143, -1)], 0⟩,
  -- 57 matrix[206] lower · Q9ProfileRows.opposite_degree(false, 11) [equality, right ≤ left]
  ⟨[(43, -3), (75, 1), (111, 1), (133, 1), (136, 1), (158, 1)], 0⟩,
  -- 58 matrix[208] upper · Q9ProfileRows.edge_target(false, 11, 0)
  ⟨[(42, -1), (140, 1)], 0⟩,
  -- 59 matrix[216] upper · Q9ProfileRows.edge_target(false, 11, 2)
  ⟨[(47, -1), (142, 1)], 0⟩,
  -- 60 matrix[223] lower · Q9ProfileRows.chosen_degree(false, 12) [equality, right ≤ left]
  ⟨[(12, -3), (76, 1), (144, 1), (145, 1), (146, 1), (147, 1)], 0⟩,
  -- 61 matrix[224] upper · Q9ProfileRows.opposite_degree(false, 12) [equality, left ≤ right]
  ⟨[(44, 3), (76, -1), (115, -1), (130, -1), (148, -1), (153, -1)], 0⟩,
  -- 62 matrix[230] upper · Q9ProfileRows.edge_target(false, 12, 1)
  ⟨[(46, -1), (145, 1)], 0⟩,
  -- 63 matrix[241] lower · Q9ProfileRows.chosen_degree(false, 13) [equality, right ≤ left]
  ⟨[(13, -3), (77, 1), (148, 1), (149, 1), (150, 1), (151, 1)], 0⟩,
  -- 64 matrix[242] upper · Q9ProfileRows.opposite_degree(false, 13) [equality, left ≤ right]
  ⟨[(45, 3), (77, -1), (119, -1), (134, -1), (144, -1), (157, -1)], 0⟩,
  -- 65 matrix[259] lower · Q9ProfileRows.chosen_degree(false, 14) [equality, right ≤ left]
  ⟨[(14, -3), (78, 1), (152, 1), (153, 1), (154, 1), (155, 1)], 0⟩,
  -- 66 matrix[260] upper · Q9ProfileRows.opposite_degree(false, 14) [equality, left ≤ right]
  ⟨[(46, 3), (78, -1), (123, -1), (138, -1), (145, -1), (156, -1)], 0⟩,
  -- 67 matrix[265] upper · Q9ProfileRows.edge_source(false, 14, 1)
  ⟨[(14, -1), (153, 1)], 0⟩,
  -- 68 matrix[277] lower · Q9ProfileRows.chosen_degree(false, 15) [equality, right ≤ left]
  ⟨[(15, -3), (79, 1), (156, 1), (157, 1), (158, 1), (159, 1)], 0⟩,
  -- 69 matrix[278] upper · Q9ProfileRows.opposite_degree(false, 15) [equality, left ≤ right]
  ⟨[(47, 3), (79, -1), (127, -1), (142, -1), (149, -1), (152, -1)], 0⟩,
  -- 70 matrix[291] upper · Q9ProfileRows.edge_source(false, 15, 3)
  ⟨[(15, -1), (159, 1)], 0⟩,
  -- 71 matrix[295] lower · Q9ProfileRows.chosen_sum(true) [equality, right ≤ left]
  ⟨[(16, -1), (17, -1), (18, -1), (19, -1), (20, -1), (21, -1), (22, -1), (23, -1), (24, -1), (25, -1), (26, -1), (27, -1), (28, -1), (29, -1), (30, -1), (31, -1), (225, 3)], 0⟩,
  -- 72 matrix[296] lower · Q9ProfileRows.opposite_sum(true) [equality, right ≤ left]
  ⟨[(48, -1), (49, -1), (50, -1), (51, -1), (52, -1), (53, -1), (54, -1), (55, -1), (56, -1), (57, -1), (58, -1), (59, -1), (60, -1), (61, -1), (62, -1), (63, -1), (225, 3)], 0⟩,
  -- 73 matrix[297] upper · Q9ProfileRows.free_sum(true) [equality, left ≤ right]
  ⟨[(80, 1), (81, 1), (82, 1), (83, 1), (84, 1), (85, 1), (86, 1), (87, 1), (88, 1), (89, 1), (90, 1), (91, 1), (92, 1), (93, 1), (94, 1), (95, 1), (225, -5)], 0⟩,
  -- 74 matrix[298] lower · Q9ProfileRows.edge_sum(true, 0) [equality, right ≤ left]
  ⟨[(160, -1), (164, -1), (168, -1), (172, -1), (176, -1), (180, -1), (184, -1), (188, -1), (192, -1), (196, -1), (200, -1), (204, -1), (208, -1), (212, -1), (216, -1), (220, -1), (225, 1)], 0⟩,
  -- 75 matrix[299] lower · Q9ProfileRows.edge_sum(true, 1) [equality, right ≤ left]
  ⟨[(161, -1), (165, -1), (169, -1), (173, -1), (177, -1), (181, -1), (185, -1), (189, -1), (193, -1), (197, -1), (201, -1), (205, -1), (209, -1), (213, -1), (217, -1), (221, -1), (225, 1)], 0⟩,
  -- 76 matrix[300] lower · Q9ProfileRows.edge_sum(true, 2) [equality, right ≤ left]
  ⟨[(162, -1), (166, -1), (170, -1), (174, -1), (178, -1), (182, -1), (186, -1), (190, -1), (194, -1), (198, -1), (202, -1), (206, -1), (210, -1), (214, -1), (218, -1), (222, -1), (225, 1)], 0⟩,
  -- 77 matrix[300] upper · Q9ProfileRows.edge_sum(true, 2) [equality, left ≤ right]
  ⟨[(162, 1), (166, 1), (170, 1), (174, 1), (178, 1), (182, 1), (186, 1), (190, 1), (194, 1), (198, 1), (202, 1), (206, 1), (210, 1), (214, 1), (218, 1), (222, 1), (225, -1)], 0⟩,
  -- 78 matrix[301] lower · Q9ProfileRows.edge_sum(true, 3) [equality, right ≤ left]
  ⟨[(163, -1), (167, -1), (171, -1), (175, -1), (179, -1), (183, -1), (187, -1), (191, -1), (195, -1), (199, -1), (203, -1), (207, -1), (211, -1), (215, -1), (219, -1), (223, -1), (225, 1)], 0⟩,
  -- 79 matrix[302] upper · Q9ProfileRows.chosen_degree(true, 0) [equality, left ≤ right]
  ⟨[(16, 3), (80, -1), (160, -1), (161, -1), (162, -1), (163, -1)], 0⟩,
  -- 80 matrix[303] lower · Q9ProfileRows.opposite_degree(true, 0) [equality, right ≤ left]
  ⟨[(48, -3), (80, 1), (164, 1), (169, 1), (178, 1), (195, 1)], 0⟩,
  -- 81 matrix[305] upper · Q9ProfileRows.edge_target(true, 0, 0)
  ⟨[(49, -1), (160, 1)], 0⟩,
  -- 82 matrix[309] upper · Q9ProfileRows.edge_target(true, 0, 1)
  ⟨[(50, -1), (161, 1)], 0⟩,
  -- 83 matrix[312] upper · Q9ProfileRows.edge_source(true, 0, 2)
  ⟨[(16, -1), (162, 1)], 0⟩,
  -- 84 matrix[313] upper · Q9ProfileRows.edge_target(true, 0, 2)
  ⟨[(52, -1), (162, 1)], 0⟩,
  -- 85 matrix[316] upper · Q9ProfileRows.edge_source(true, 0, 3)
  ⟨[(16, -1), (163, 1)], 0⟩,
  -- 86 matrix[320] upper · Q9ProfileRows.chosen_degree(true, 1) [equality, left ≤ right]
  ⟨[(17, 3), (81, -1), (164, -1), (165, -1), (166, -1), (167, -1)], 0⟩,
  -- 87 matrix[321] lower · Q9ProfileRows.opposite_degree(true, 1) [equality, right ≤ left]
  ⟨[(49, -3), (81, 1), (160, 1), (173, 1), (182, 1), (199, 1)], 0⟩,
  -- 88 matrix[323] upper · Q9ProfileRows.edge_target(true, 1, 0)
  ⟨[(48, -1), (164, 1)], 0⟩,
  -- 89 matrix[326] upper · Q9ProfileRows.edge_source(true, 1, 1)
  ⟨[(17, -1), (165, 1)], 0⟩,
  -- 90 matrix[330] upper · Q9ProfileRows.edge_source(true, 1, 2)
  ⟨[(17, -1), (166, 1)], 0⟩,
  -- 91 matrix[335] upper · Q9ProfileRows.edge_target(true, 1, 3)
  ⟨[(57, -1), (167, 1)], 0⟩,
  -- 92 matrix[338] lower · Q9ProfileRows.chosen_degree(true, 2) [equality, right ≤ left]
  ⟨[(18, -3), (82, 1), (168, 1), (169, 1), (170, 1), (171, 1)], 0⟩,
  -- 93 matrix[338] upper · Q9ProfileRows.chosen_degree(true, 2) [equality, left ≤ right]
  ⟨[(18, 3), (82, -1), (168, -1), (169, -1), (170, -1), (171, -1)], 0⟩,
  -- 94 matrix[339] lower · Q9ProfileRows.opposite_degree(true, 2) [equality, right ≤ left]
  ⟨[(50, -3), (82, 1), (161, 1), (172, 1), (186, 1), (203, 1)], 0⟩,
  -- 95 matrix[340] upper · Q9ProfileRows.edge_source(true, 2, 0)
  ⟨[(18, -1), (168, 1)], 0⟩,
  -- 96 matrix[345] upper · Q9ProfileRows.edge_target(true, 2, 1)
  ⟨[(48, -1), (169, 1)], 0⟩,
  -- 97 matrix[348] upper · Q9ProfileRows.edge_source(true, 2, 2)
  ⟨[(18, -1), (170, 1)], 0⟩,
  -- 98 matrix[352] upper · Q9ProfileRows.edge_source(true, 2, 3)
  ⟨[(18, -1), (171, 1)], 0⟩,
  -- 99 matrix[356] lower · Q9ProfileRows.chosen_degree(true, 3) [equality, right ≤ left]
  ⟨[(19, -3), (83, 1), (172, 1), (173, 1), (174, 1), (175, 1)], 0⟩,
  -- 100 matrix[356] upper · Q9ProfileRows.chosen_degree(true, 3) [equality, left ≤ right]
  ⟨[(19, 3), (83, -1), (172, -1), (173, -1), (174, -1), (175, -1)], 0⟩,
  -- 101 matrix[357] upper · Q9ProfileRows.opposite_degree(true, 3) [equality, left ≤ right]
  ⟨[(51, 3), (83, -1), (165, -1), (168, -1), (190, -1), (207, -1)], 0⟩,
  -- 102 matrix[359] upper · Q9ProfileRows.edge_target(true, 3, 0)
  ⟨[(50, -1), (172, 1)], 0⟩,
  -- 103 matrix[363] upper · Q9ProfileRows.edge_target(true, 3, 1)
  ⟨[(49, -1), (173, 1)], 0⟩,
  -- 104 matrix[371] upper · Q9ProfileRows.edge_target(true, 3, 3)
  ⟨[(59, -1), (175, 1)], 0⟩,
  -- 105 matrix[374] lower · Q9ProfileRows.chosen_degree(true, 4) [equality, right ≤ left]
  ⟨[(20, -3), (84, 1), (176, 1), (177, 1), (178, 1), (179, 1)], 0⟩,
  -- 106 matrix[374] upper · Q9ProfileRows.chosen_degree(true, 4) [equality, left ≤ right]
  ⟨[(20, 3), (84, -1), (176, -1), (177, -1), (178, -1), (179, -1)], 0⟩,
  -- 107 matrix[375] lower · Q9ProfileRows.opposite_degree(true, 4) [equality, right ≤ left]
  ⟨[(52, -3), (84, 1), (162, 1), (180, 1), (185, 1), (211, 1)], 0⟩,
  -- 108 matrix[376] upper · Q9ProfileRows.edge_source(true, 4, 0)
  ⟨[(20, -1), (176, 1)], 0⟩,
  -- 109 matrix[380] upper · Q9ProfileRows.edge_source(true, 4, 1)
  ⟨[(20, -1), (177, 1)], 0⟩,
  -- 110 matrix[385] upper · Q9ProfileRows.edge_target(true, 4, 2)
  ⟨[(48, -1), (178, 1)], 0⟩,
  -- 111 matrix[388] upper · Q9ProfileRows.edge_source(true, 4, 3)
  ⟨[(20, -1), (179, 1)], 0⟩,
  -- 112 matrix[392] upper · Q9ProfileRows.chosen_degree(true, 5) [equality, left ≤ right]
  ⟨[(21, 3), (85, -1), (180, -1), (181, -1), (182, -1), (183, -1)], 0⟩,
  -- 113 matrix[393] lower · Q9ProfileRows.opposite_degree(true, 5) [equality, right ≤ left]
  ⟨[(53, -3), (85, 1), (166, 1), (176, 1), (189, 1), (215, 1)], 0⟩,
  -- 114 matrix[393] upper · Q9ProfileRows.opposite_degree(true, 5) [equality, left ≤ right]
  ⟨[(53, 3), (85, -1), (166, -1), (176, -1), (189, -1), (215, -1)], 0⟩,
  -- 115 matrix[395] upper · Q9ProfileRows.edge_target(true, 5, 0)
  ⟨[(52, -1), (180, 1)], 0⟩,
  -- 116 matrix[398] upper · Q9ProfileRows.edge_source(true, 5, 1)
  ⟨[(21, -1), (181, 1)], 0⟩,
  -- 117 matrix[403] upper · Q9ProfileRows.edge_target(true, 5, 2)
  ⟨[(49, -1), (182, 1)], 0⟩,
  -- 118 matrix[406] upper · Q9ProfileRows.edge_source(true, 5, 3)
  ⟨[(21, -1), (183, 1)], 0⟩,
  -- 119 matrix[407] upper · Q9ProfileRows.edge_target(true, 5, 3)
  ⟨[(61, -1), (183, 1)], 0⟩,
  -- 120 matrix[410] upper · Q9ProfileRows.chosen_degree(true, 6) [equality, left ≤ right]
  ⟨[(22, 3), (86, -1), (184, -1), (185, -1), (186, -1), (187, -1)], 0⟩,
  -- 121 matrix[411] lower · Q9ProfileRows.opposite_degree(true, 6) [equality, right ≤ left]
  ⟨[(54, -3), (86, 1), (170, 1), (177, 1), (188, 1), (219, 1)], 0⟩,
  -- 122 matrix[411] upper · Q9ProfileRows.opposite_degree(true, 6) [equality, left ≤ right]
  ⟨[(54, 3), (86, -1), (170, -1), (177, -1), (188, -1), (219, -1)], 0⟩,
  -- 123 matrix[417] upper · Q9ProfileRows.edge_target(true, 6, 1)
  ⟨[(52, -1), (185, 1)], 0⟩,
  -- 124 matrix[421] upper · Q9ProfileRows.edge_target(true, 6, 2)
  ⟨[(50, -1), (186, 1)], 0⟩,
  -- 125 matrix[424] upper · Q9ProfileRows.edge_source(true, 6, 3)
  ⟨[(22, -1), (187, 1)], 0⟩,
  -- 126 matrix[428] upper · Q9ProfileRows.chosen_degree(true, 7) [equality, left ≤ right]
  ⟨[(23, 3), (87, -1), (188, -1), (189, -1), (190, -1), (191, -1)], 0⟩,
  -- 127 matrix[429] lower · Q9ProfileRows.opposite_degree(true, 7) [equality, right ≤ left]
  ⟨[(55, -3), (87, 1), (174, 1), (181, 1), (184, 1), (223, 1)], 0⟩,
  -- 128 matrix[431] upper · Q9ProfileRows.edge_target(true, 7, 0)
  ⟨[(54, -1), (188, 1)], 0⟩,
  -- 129 matrix[435] upper · Q9ProfileRows.edge_target(true, 7, 1)
  ⟨[(53, -1), (189, 1)], 0⟩,
  -- 130 matrix[439] upper · Q9ProfileRows.edge_target(true, 7, 2)
  ⟨[(51, -1), (190, 1)], 0⟩,
  -- 131 matrix[443] upper · Q9ProfileRows.edge_target(true, 7, 3)
  ⟨[(63, -1), (191, 1)], 0⟩,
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
  -- 139 matrix[461] upper · Q9ProfileRows.edge_target(true, 8, 3)
  ⟨[(48, -1), (195, 1)], 0⟩,
  -- 140 matrix[464] upper · Q9ProfileRows.chosen_degree(true, 9) [equality, left ≤ right]
  ⟨[(25, 3), (89, -1), (196, -1), (197, -1), (198, -1), (199, -1)], 0⟩,
  -- 141 matrix[465] lower · Q9ProfileRows.opposite_degree(true, 9) [equality, right ≤ left]
  ⟨[(57, -3), (89, 1), (167, 1), (192, 1), (205, 1), (214, 1)], 0⟩,
  -- 142 matrix[466] upper · Q9ProfileRows.edge_source(true, 9, 0)
  ⟨[(25, -1), (196, 1)], 0⟩,
  -- 143 matrix[471] upper · Q9ProfileRows.edge_target(true, 9, 1)
  ⟨[(59, -1), (197, 1)], 0⟩,
  -- 144 matrix[474] upper · Q9ProfileRows.edge_source(true, 9, 2)
  ⟨[(25, -1), (198, 1)], 0⟩,
  -- 145 matrix[479] upper · Q9ProfileRows.edge_target(true, 9, 3)
  ⟨[(49, -1), (199, 1)], 0⟩,
  -- 146 matrix[482] lower · Q9ProfileRows.chosen_degree(true, 10) [equality, right ≤ left]
  ⟨[(26, -3), (90, 1), (200, 1), (201, 1), (202, 1), (203, 1)], 0⟩,
  -- 147 matrix[483] upper · Q9ProfileRows.opposite_degree(true, 10) [equality, left ≤ right]
  ⟨[(58, 3), (90, -1), (171, -1), (193, -1), (204, -1), (218, -1)], 0⟩,
  -- 148 matrix[500] lower · Q9ProfileRows.chosen_degree(true, 11) [equality, right ≤ left]
  ⟨[(27, -3), (91, 1), (204, 1), (205, 1), (206, 1), (207, 1)], 0⟩,
  -- 149 matrix[502] upper · Q9ProfileRows.edge_source(true, 11, 0)
  ⟨[(27, -1), (204, 1)], 0⟩,
  -- 150 matrix[510] upper · Q9ProfileRows.edge_source(true, 11, 2)
  ⟨[(27, -1), (206, 1)], 0⟩,
  -- 151 matrix[514] upper · Q9ProfileRows.edge_source(true, 11, 3)
  ⟨[(27, -1), (207, 1)], 0⟩,
  -- 152 matrix[518] lower · Q9ProfileRows.chosen_degree(true, 12) [equality, right ≤ left]
  ⟨[(28, -3), (92, 1), (208, 1), (209, 1), (210, 1), (211, 1)], 0⟩,
  -- 153 matrix[519] upper · Q9ProfileRows.opposite_degree(true, 12) [equality, left ≤ right]
  ⟨[(60, 3), (92, -1), (179, -1), (194, -1), (212, -1), (217, -1)], 0⟩,
  -- 154 matrix[521] upper · Q9ProfileRows.edge_target(true, 12, 0)
  ⟨[(61, -1), (208, 1)], 0⟩,
  -- 155 matrix[524] upper · Q9ProfileRows.edge_source(true, 12, 1)
  ⟨[(28, -1), (209, 1)], 0⟩,
  -- 156 matrix[528] upper · Q9ProfileRows.edge_source(true, 12, 2)
  ⟨[(28, -1), (210, 1)], 0⟩,
  -- 157 matrix[529] upper · Q9ProfileRows.edge_target(true, 12, 2)
  ⟨[(56, -1), (210, 1)], 0⟩,
  -- 158 matrix[536] lower · Q9ProfileRows.chosen_degree(true, 13) [equality, right ≤ left]
  ⟨[(29, -3), (93, 1), (212, 1), (213, 1), (214, 1), (215, 1)], 0⟩,
  -- 159 matrix[537] upper · Q9ProfileRows.opposite_degree(true, 13) [equality, left ≤ right]
  ⟨[(61, 3), (93, -1), (183, -1), (198, -1), (208, -1), (221, -1)], 0⟩,
  -- 160 matrix[538] upper · Q9ProfileRows.edge_source(true, 13, 0)
  ⟨[(29, -1), (212, 1)], 0⟩,
  -- 161 matrix[542] upper · Q9ProfileRows.edge_source(true, 13, 1)
  ⟨[(29, -1), (213, 1)], 0⟩,
  -- 162 matrix[547] upper · Q9ProfileRows.edge_target(true, 13, 2)
  ⟨[(57, -1), (214, 1)], 0⟩,
  -- 163 matrix[550] upper · Q9ProfileRows.edge_source(true, 13, 3)
  ⟨[(29, -1), (215, 1)], 0⟩,
  -- 164 matrix[554] lower · Q9ProfileRows.chosen_degree(true, 14) [equality, right ≤ left]
  ⟨[(30, -3), (94, 1), (216, 1), (217, 1), (218, 1), (219, 1)], 0⟩,
  -- 165 matrix[554] upper · Q9ProfileRows.chosen_degree(true, 14) [equality, left ≤ right]
  ⟨[(30, 3), (94, -1), (216, -1), (217, -1), (218, -1), (219, -1)], 0⟩,
  -- 166 matrix[555] lower · Q9ProfileRows.opposite_degree(true, 14) [equality, right ≤ left]
  ⟨[(62, -3), (94, 1), (187, 1), (202, 1), (209, 1), (220, 1)], 0⟩,
  -- 167 matrix[555] upper · Q9ProfileRows.opposite_degree(true, 14) [equality, left ≤ right]
  ⟨[(62, 3), (94, -1), (187, -1), (202, -1), (209, -1), (220, -1)], 0⟩,
  -- 168 matrix[557] upper · Q9ProfileRows.edge_target(true, 14, 0)
  ⟨[(63, -1), (216, 1)], 0⟩,
  -- 169 matrix[561] upper · Q9ProfileRows.edge_target(true, 14, 1)
  ⟨[(60, -1), (217, 1)], 0⟩,
  -- 170 matrix[565] upper · Q9ProfileRows.edge_target(true, 14, 2)
  ⟨[(58, -1), (218, 1)], 0⟩,
  -- 171 matrix[569] upper · Q9ProfileRows.edge_target(true, 14, 3)
  ⟨[(54, -1), (219, 1)], 0⟩,
  -- 172 matrix[572] lower · Q9ProfileRows.chosen_degree(true, 15) [equality, right ≤ left]
  ⟨[(31, -3), (95, 1), (220, 1), (221, 1), (222, 1), (223, 1)], 0⟩,
  -- 173 matrix[572] upper · Q9ProfileRows.chosen_degree(true, 15) [equality, left ≤ right]
  ⟨[(31, 3), (95, -1), (220, -1), (221, -1), (222, -1), (223, -1)], 0⟩,
  -- 174 matrix[573] lower · Q9ProfileRows.opposite_degree(true, 15) [equality, right ≤ left]
  ⟨[(63, -3), (95, 1), (191, 1), (206, 1), (213, 1), (216, 1)], 0⟩,
  -- 175 matrix[573] upper · Q9ProfileRows.opposite_degree(true, 15) [equality, left ≤ right]
  ⟨[(63, 3), (95, -1), (191, -1), (206, -1), (213, -1), (216, -1)], 0⟩,
  -- 176 matrix[574] upper · Q9ProfileRows.edge_source(true, 15, 0)
  ⟨[(31, -1), (220, 1)], 0⟩,
  -- 177 matrix[578] upper · Q9ProfileRows.edge_source(true, 15, 1)
  ⟨[(31, -1), (221, 1)], 0⟩,
  -- 178 matrix[579] upper · Q9ProfileRows.edge_target(true, 15, 1)
  ⟨[(61, -1), (221, 1)], 0⟩,
  -- 179 matrix[583] upper · Q9ProfileRows.edge_target(true, 15, 2)
  ⟨[(59, -1), (222, 1)], 0⟩,
  -- 180 matrix[590] lower · Q9ProfileRows.direction_sum() [equality, right ≤ left]
  ⟨[(224, -1), (225, -1)], -43⟩,
  -- 181 matrix[591] upper · Q9ProfileRows.total_cap(0)
  ⟨[(0, 1), (16, 1), (32, 1), (48, 1)], 17⟩,
  -- 182 matrix[592] upper · Q9ProfileRows.exposed_joint_cap(false, 0)
  ⟨[(0, 2), (16, 2), (32, 1), (48, 1)], 29⟩,
  -- 183 matrix[594] upper · Q9ProfileRows.total_cap(1)
  ⟨[(1, 1), (17, 1), (33, 1), (49, 1)], 17⟩,
  -- 184 matrix[597] upper · Q9ProfileRows.total_cap(2)
  ⟨[(2, 1), (18, 1), (34, 1), (50, 1)], 17⟩,
  -- 185 matrix[601] upper · Q9ProfileRows.mixed_one_hot(3) [equality, left ≤ right]
  ⟨[(226, 1), (227, 1), (228, 1), (229, 1), (230, 1), (231, 1), (232, 1), (233, 1), (234, 1), (235, 1)], 1⟩,
  -- 186 matrix[602] upper · Q9ProfileRows.mixed_chosen(false, 3) [equality, left ≤ right]
  ⟨[(3, 1), (226, -1), (227, -1), (228, -1), (229, -1), (230, -1), (231, -2), (232, -2), (233, -3), (234, -4), (235, -5)], 0⟩,
  -- 187 matrix[603] upper · Q9ProfileRows.mixed_chosen(true, 3) [equality, left ≤ right]
  ⟨[(19, 1), (226, -1), (227, -2), (228, -3), (229, -4), (230, -5), (231, -1), (232, -2), (233, -1), (234, -1), (235, -1)], 0⟩,
  -- 188 matrix[604] upper · Q9ProfileRows.mixed_opposite_cap(3)
  ⟨[(35, 1), (51, 1), (226, -15), (227, -14), (228, -13), (229, -11), (230, -9), (231, -14), (232, -13), (233, -13), (234, -11), (235, -9)], 0⟩,
  -- 189 matrix[605] upper · Q9ProfileRows.total_cap(4)
  ⟨[(4, 1), (20, 1), (36, 1), (52, 1)], 17⟩,
  -- 190 matrix[609] upper · Q9ProfileRows.mixed_one_hot(5) [equality, left ≤ right]
  ⟨[(236, 1), (237, 1), (238, 1), (239, 1), (240, 1), (241, 1), (242, 1), (243, 1), (244, 1), (245, 1)], 1⟩,
  -- 191 matrix[610] upper · Q9ProfileRows.mixed_chosen(false, 5) [equality, left ≤ right]
  ⟨[(5, 1), (236, -1), (237, -1), (238, -1), (239, -1), (240, -1), (241, -2), (242, -2), (243, -3), (244, -4), (245, -5)], 0⟩,
  -- 192 matrix[611] upper · Q9ProfileRows.mixed_chosen(true, 5) [equality, left ≤ right]
  ⟨[(21, 1), (236, -1), (237, -2), (238, -3), (239, -4), (240, -5), (241, -1), (242, -2), (243, -1), (244, -1), (245, -1)], 0⟩,
  -- 193 matrix[612] upper · Q9ProfileRows.mixed_opposite_cap(5)
  ⟨[(37, 1), (53, 1), (236, -15), (237, -14), (238, -13), (239, -11), (240, -9), (241, -14), (242, -13), (243, -13), (244, -11), (245, -9)], 0⟩,
  -- 194 matrix[614] upper · Q9ProfileRows.mixed_one_hot(6) [equality, left ≤ right]
  ⟨[(246, 1), (247, 1), (248, 1), (249, 1), (250, 1), (251, 1), (252, 1), (253, 1), (254, 1), (255, 1)], 1⟩,
  -- 195 matrix[615] upper · Q9ProfileRows.mixed_chosen(false, 6) [equality, left ≤ right]
  ⟨[(6, 1), (246, -1), (247, -1), (248, -1), (249, -1), (250, -1), (251, -2), (252, -2), (253, -3), (254, -4), (255, -5)], 0⟩,
  -- 196 matrix[616] upper · Q9ProfileRows.mixed_chosen(true, 6) [equality, left ≤ right]
  ⟨[(22, 1), (246, -1), (247, -2), (248, -3), (249, -4), (250, -5), (251, -1), (252, -2), (253, -1), (254, -1), (255, -1)], 0⟩,
  -- 197 matrix[617] upper · Q9ProfileRows.mixed_opposite_cap(6)
  ⟨[(38, 1), (54, 1), (246, -15), (247, -14), (248, -13), (249, -11), (250, -9), (251, -14), (252, -13), (253, -13), (254, -11), (255, -9)], 0⟩,
  -- 198 matrix[618] upper · Q9ProfileRows.total_cap(7)
  ⟨[(7, 1), (23, 1), (39, 1), (55, 1)], 17⟩,
  -- 199 matrix[619] upper · Q9ProfileRows.exposed_joint_cap(true, 7)
  ⟨[(7, 2), (23, 2), (39, 1), (55, 1)], 29⟩,
  -- 200 matrix[622] upper · Q9ProfileRows.mixed_one_hot(8) [equality, left ≤ right]
  ⟨[(256, 1), (257, 1), (258, 1), (259, 1), (260, 1), (261, 1), (262, 1), (263, 1), (264, 1), (265, 1)], 1⟩,
  -- 201 matrix[623] upper · Q9ProfileRows.mixed_chosen(false, 8) [equality, left ≤ right]
  ⟨[(8, 1), (256, -1), (257, -1), (258, -1), (259, -1), (260, -1), (261, -2), (262, -2), (263, -3), (264, -4), (265, -5)], 0⟩,
  -- 202 matrix[624] upper · Q9ProfileRows.mixed_chosen(true, 8) [equality, left ≤ right]
  ⟨[(24, 1), (256, -1), (257, -2), (258, -3), (259, -4), (260, -5), (261, -1), (262, -2), (263, -1), (264, -1), (265, -1)], 0⟩,
  -- 203 matrix[625] upper · Q9ProfileRows.mixed_opposite_cap(8)
  ⟨[(40, 1), (56, 1), (256, -15), (257, -14), (258, -13), (259, -11), (260, -9), (261, -14), (262, -13), (263, -13), (264, -11), (265, -9)], 0⟩,
  -- 204 matrix[626] upper · Q9ProfileRows.total_cap(9)
  ⟨[(9, 1), (25, 1), (41, 1), (57, 1)], 17⟩,
  -- 205 matrix[627] upper · Q9ProfileRows.exposed_joint_cap(false, 9)
  ⟨[(9, 2), (25, 2), (41, 1), (57, 1)], 29⟩,
  -- 206 matrix[630] upper · Q9ProfileRows.mixed_one_hot(10) [equality, left ≤ right]
  ⟨[(266, 1), (267, 1), (268, 1), (269, 1), (270, 1), (271, 1), (272, 1), (273, 1), (274, 1), (275, 1)], 1⟩,
  -- 207 matrix[631] upper · Q9ProfileRows.mixed_chosen(false, 10) [equality, left ≤ right]
  ⟨[(10, 1), (266, -1), (267, -1), (268, -1), (269, -1), (270, -1), (271, -2), (272, -2), (273, -3), (274, -4), (275, -5)], 0⟩,
  -- 208 matrix[632] upper · Q9ProfileRows.mixed_chosen(true, 10) [equality, left ≤ right]
  ⟨[(26, 1), (266, -1), (267, -2), (268, -3), (269, -4), (270, -5), (271, -1), (272, -2), (273, -1), (274, -1), (275, -1)], 0⟩,
  -- 209 matrix[633] upper · Q9ProfileRows.mixed_opposite_cap(10)
  ⟨[(42, 1), (58, 1), (266, -15), (267, -14), (268, -13), (269, -11), (270, -9), (271, -14), (272, -13), (273, -13), (274, -11), (275, -9)], 0⟩,
  -- 210 matrix[634] upper · Q9ProfileRows.total_cap(11)
  ⟨[(11, 1), (27, 1), (43, 1), (59, 1)], 17⟩,
  -- 211 matrix[638] upper · Q9ProfileRows.mixed_one_hot(12) [equality, left ≤ right]
  ⟨[(276, 1), (277, 1), (278, 1), (279, 1), (280, 1), (281, 1), (282, 1), (283, 1), (284, 1), (285, 1)], 1⟩,
  -- 212 matrix[639] upper · Q9ProfileRows.mixed_chosen(false, 12) [equality, left ≤ right]
  ⟨[(12, 1), (276, -1), (277, -1), (278, -1), (279, -1), (280, -1), (281, -2), (282, -2), (283, -3), (284, -4), (285, -5)], 0⟩,
  -- 213 matrix[640] upper · Q9ProfileRows.mixed_chosen(true, 12) [equality, left ≤ right]
  ⟨[(28, 1), (276, -1), (277, -2), (278, -3), (279, -4), (280, -5), (281, -1), (282, -2), (283, -1), (284, -1), (285, -1)], 0⟩,
  -- 214 matrix[641] upper · Q9ProfileRows.mixed_opposite_cap(12)
  ⟨[(44, 1), (60, 1), (276, -15), (277, -14), (278, -13), (279, -11), (280, -9), (281, -14), (282, -13), (283, -13), (284, -11), (285, -9)], 0⟩,
  -- 215 matrix[643] upper · Q9ProfileRows.mixed_one_hot(13) [equality, left ≤ right]
  ⟨[(286, 1), (287, 1), (288, 1), (289, 1), (290, 1), (291, 1), (292, 1), (293, 1), (294, 1), (295, 1)], 1⟩,
  -- 216 matrix[644] upper · Q9ProfileRows.mixed_chosen(false, 13) [equality, left ≤ right]
  ⟨[(13, 1), (286, -1), (287, -1), (288, -1), (289, -1), (290, -1), (291, -2), (292, -2), (293, -3), (294, -4), (295, -5)], 0⟩,
  -- 217 matrix[645] upper · Q9ProfileRows.mixed_chosen(true, 13) [equality, left ≤ right]
  ⟨[(29, 1), (286, -1), (287, -2), (288, -3), (289, -4), (290, -5), (291, -1), (292, -2), (293, -1), (294, -1), (295, -1)], 0⟩,
  -- 218 matrix[646] upper · Q9ProfileRows.mixed_opposite_cap(13)
  ⟨[(45, 1), (61, 1), (286, -15), (287, -14), (288, -13), (289, -11), (290, -9), (291, -14), (292, -13), (293, -13), (294, -11), (295, -9)], 0⟩,
  -- 219 matrix[647] upper · Q9ProfileRows.total_cap(14)
  ⟨[(14, 1), (30, 1), (46, 1), (62, 1)], 17⟩,
  -- 220 matrix[651] upper · Q9ProfileRows.mixed_one_hot(15) [equality, left ≤ right]
  ⟨[(296, 1), (297, 1), (298, 1), (299, 1), (300, 1), (301, 1), (302, 1), (303, 1), (304, 1), (305, 1)], 1⟩,
  -- 221 matrix[652] upper · Q9ProfileRows.mixed_chosen(false, 15) [equality, left ≤ right]
  ⟨[(15, 1), (296, -1), (297, -1), (298, -1), (299, -1), (300, -1), (301, -2), (302, -2), (303, -3), (304, -4), (305, -5)], 0⟩,
  -- 222 matrix[653] upper · Q9ProfileRows.mixed_chosen(true, 15) [equality, left ≤ right]
  ⟨[(31, 1), (296, -1), (297, -2), (298, -3), (299, -4), (300, -5), (301, -1), (302, -2), (303, -1), (304, -1), (305, -1)], 0⟩,
  -- 223 matrix[654] upper · Q9ProfileRows.mixed_opposite_cap(15)
  ⟨[(47, 1), (63, 1), (296, -15), (297, -14), (298, -13), (299, -11), (300, -9), (301, -14), (302, -13), (303, -13), (304, -11), (305, -9)], 0⟩,
  -- 224 matrix[657] upper · Q9ProfileRows.exposure_link(false, 1, 1)
  ⟨[(230, 1), (307, -1)], 0⟩,
  -- 225 matrix[659] upper · Q9ProfileRows.exposure_cap(false, 1)
  ⟨[(1, 1), (307, 6)], 14⟩,
  -- 226 matrix[660] upper · Q9ProfileRows.exposure_link(false, 2, 3)
  ⟨[(270, 1), (308, -1)], 0⟩,
  -- 227 matrix[663] upper · Q9ProfileRows.exposure_cap(false, 2)
  ⟨[(2, 1), (308, 6)], 14⟩,
  -- 228 matrix[666] upper · Q9ProfileRows.exposure_link(false, 4, 1)
  ⟨[(250, 1), (309, -1)], 0⟩,
  -- 229 matrix[667] upper · Q9ProfileRows.exposure_cap(false, 4)
  ⟨[(4, 1), (309, 6)], 14⟩,
  -- 230 matrix[671] upper · Q9ProfileRows.exposure_link(false, 11, 0)
  ⟨[(270, 1), (311, -1)], 0⟩,
  -- 231 matrix[672] upper · Q9ProfileRows.exposure_link(false, 11, 3)
  ⟨[(230, 1), (311, -1)], 0⟩,
  -- 232 matrix[674] upper · Q9ProfileRows.exposure_cap(false, 11)
  ⟨[(11, 1), (311, 6)], 14⟩,
  -- 233 matrix[675] upper · Q9ProfileRows.exposure_link(true, 14, 2)
  ⟨[(275, 1), (312, -1)], 0⟩,
  -- 234 matrix[676] upper · Q9ProfileRows.exposure_link(true, 14, 1)
  ⟨[(285, 1), (312, -1)], 0⟩,
  -- 235 matrix[677] upper · Q9ProfileRows.exposure_link(true, 14, 3)
  ⟨[(255, 1), (312, -1)], 0⟩,
  -- 236 matrix[678] upper · Q9ProfileRows.exposure_link(true, 14, 0)
  ⟨[(305, 1), (312, -1)], 0⟩,
  -- 237 matrix[679] upper · Q9ProfileRows.exposure_cap(true, 14)
  ⟨[(30, 1), (312, 6)], 14⟩,
  -- 238 matrix[680] upper · Q9ProfileRows.exposure_link(true, 7, 2)
  ⟨[(235, 1), (313, -1)], 0⟩,
  -- 239 matrix[681] upper · Q9ProfileRows.exposure_link(true, 7, 1)
  ⟨[(245, 1), (313, -1)], 0⟩,
  -- 240 matrix[682] upper · Q9ProfileRows.exposure_link(true, 7, 0)
  ⟨[(255, 1), (313, -1)], 0⟩,
  -- 241 matrix[683] upper · Q9ProfileRows.exposure_link(true, 7, 3)
  ⟨[(305, 1), (313, -1)], 0⟩,
  -- 242 matrix[684] upper · Q9ProfileRows.exposure_cap(true, 7)
  ⟨[(23, 1), (313, 6)], 14⟩,
  -- 243 matrix[697] upper · Q9ProfileRows.midpoint_caps.1(11, 14, 10, 0, 2)
  ⟨[(11, 1), (30, 1), (42, 1), (58, 1)], 32⟩,
  -- 244 matrix[700] upper · Q9ProfileRows.midpoint_caps.2(1, 7, 5, 2, 1)
  ⟨[(1, 2), (5, 2), (7, 2), (17, 2), (21, 2), (23, 2), (33, 1), (37, 1), (39, 1), (49, 1), (53, 1), (55, 1)], 76⟩,
  -- 245 matrix[704] upper · Q9ProfileRows.midpoint_caps.2(2, 7, 6, 2, 0)
  ⟨[(2, 2), (6, 2), (7, 2), (18, 2), (22, 2), (23, 2), (34, 1), (38, 1), (39, 1), (50, 1), (54, 1), (55, 1)], 76⟩,
  -- 246 matrix[705] upper · Q9ProfileRows.midpoint_caps.2(4, 14, 12, 3, 1)
  ⟨[(4, 2), (12, 2), (14, 2), (20, 2), (28, 2), (30, 2), (36, 1), (44, 1), (46, 1), (52, 1), (60, 1), (62, 1)], 76⟩,
  -- 247 matrix[706] upper · Q9ProfileRows.midpoint_caps.2(4, 14, 6, 1, 3)
  ⟨[(4, 2), (6, 2), (14, 2), (20, 2), (22, 2), (30, 2), (36, 1), (38, 1), (46, 1), (52, 1), (54, 1), (62, 1)], 76⟩,
  -- 248 matrix[707] upper · Q9ProfileRows.midpoint_caps.2(4, 7, 5, 0, 1)
  ⟨[(4, 2), (5, 2), (7, 2), (20, 2), (21, 2), (23, 2), (36, 1), (37, 1), (39, 1), (52, 1), (53, 1), (55, 1)], 76⟩,
  -- 249 matrix[708] upper · Q9ProfileRows.midpoint_caps.2(4, 7, 6, 1, 0)
  ⟨[(4, 2), (6, 2), (7, 2), (20, 2), (22, 2), (23, 2), (36, 1), (38, 1), (39, 1), (52, 1), (54, 1), (55, 1)], 76⟩,
  -- 250 matrix[710] upper · Q9ProfileRows.midpoint_caps.2(11, 14, 15, 2, 0)
  ⟨[(11, 2), (14, 2), (15, 2), (27, 2), (30, 2), (31, 2), (43, 1), (46, 1), (47, 1), (59, 1), (62, 1), (63, 1)], 76⟩,
  -- 251 matrix[712] upper · Q9ProfileRows.midpoint_caps.2(11, 7, 15, 2, 3)
  ⟨[(7, 2), (11, 2), (15, 2), (23, 2), (27, 2), (31, 2), (39, 1), (43, 1), (47, 1), (55, 1), (59, 1), (63, 1)], 76⟩,
  -- 252 matrix[713] upper · Q9ProfileRows.edge_overlap(false, 0, 0)
  ⟨[(0, 1), (33, 1), (96, -1)], 16⟩,
  -- 253 matrix[767] upper · Q9ProfileRows.edge_overlap(false, 4, 2)
  ⟨[(4, 1), (32, 1), (114, -1)], 16⟩,
  -- 254 matrix[824] upper · Q9ProfileRows.edge_overlap(false, 9, 1)
  ⟨[(9, 1), (43, 1), (133, -1)], 16⟩,
  -- 255 matrix[830] upper · Q9ProfileRows.edge_overlap(false, 9, 3)
  ⟨[(9, 1), (33, 1), (135, -1)], 16⟩,
  -- 256 matrix[847] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 11, 0)
  ⟨[(11, 1), (58, 1)], 16⟩,
  -- 257 matrix[854] upper · Q9ProfileRows.edge_overlap(false, 11, 3)
  ⟨[(11, 1), (35, 1), (143, -1)], 16⟩,
  -- 258 matrix[905] upper · Q9ProfileRows.mixed_free_selector(false, 3)
  ⟨[(3, -3), (67, 1), (235, 3)], 0⟩,
  -- 259 matrix[908] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 3)
  ⟨[(35, 2), (67, -1), (235, 32)], 32⟩,
  -- 260 matrix[909] upper · Q9ProfileRows.mixed_free_selector(false, 5)
  ⟨[(5, -3), (69, 1), (245, 3)], 0⟩,
  -- 261 matrix[912] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 5)
  ⟨[(37, 2), (69, -1), (245, 32)], 32⟩,
  -- 262 matrix[914] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 6)
  ⟨[(54, 1), (246, -9), (247, -9), (248, -9), (249, -9), (250, -9), (251, -8), (252, -8), (253, -7), (254, -3), (255, -3)], 0⟩,
  -- 263 matrix[916] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 6)
  ⟨[(38, 2), (70, -1), (255, 32)], 32⟩,
  -- 264 matrix[917] upper · Q9ProfileRows.mixed_free_selector(false, 8)
  ⟨[(8, -3), (72, 1), (265, 3)], 0⟩,
  -- 265 matrix[920] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 8)
  ⟨[(40, 2), (72, -1), (265, 32)], 32⟩,
  -- 266 matrix[921] upper · Q9ProfileRows.mixed_free_selector(false, 10)
  ⟨[(10, -3), (74, 1), (275, 3)], 0⟩,
  -- 267 matrix[924] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 10)
  ⟨[(42, 2), (74, -1), (275, 32)], 32⟩,
  -- 268 matrix[925] upper · Q9ProfileRows.mixed_free_selector(false, 12)
  ⟨[(12, -3), (76, 1), (285, 3)], 0⟩,
  -- 269 matrix[928] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 12)
  ⟨[(44, 2), (76, -1), (285, 32)], 32⟩,
  -- 270 matrix[929] upper · Q9ProfileRows.mixed_free_selector(false, 13)
  ⟨[(13, -3), (77, 1), (295, 3)], 0⟩,
  -- 271 matrix[932] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 13)
  ⟨[(45, 2), (77, -1), (295, 32)], 32⟩,
  -- 272 matrix[934] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 15)
  ⟨[(63, 1), (296, -9), (297, -9), (298, -9), (299, -9), (300, -9), (301, -8), (302, -8), (303, -7), (304, -3), (305, -3)], 0⟩,
  -- 273 matrix[938] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.1(false, 0, 3)
  ⟨[(0, 5), (64, 1)], 74⟩,
  -- 274 matrix[948] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.1(false, 9, 0)
  ⟨[(9, 5), (73, 1)], 74⟩,
  -- 275 matrix[1038] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 7, 0)
  ⟨[(23, 1), (38, 1)], 16⟩,
  -- 276 matrix[1041] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 7, 1)
  ⟨[(23, 1), (37, 1)], 16⟩,
  -- 277 matrix[1044] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 7, 2)
  ⟨[(23, 1), (35, 1)], 16⟩,
  -- 278 matrix[1047] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 7, 3)
  ⟨[(23, 1), (47, 1)], 16⟩,
  -- 279 matrix[1122] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 14, 0)
  ⟨[(30, 1), (47, 1)], 16⟩,
  -- 280 matrix[1125] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 14, 1)
  ⟨[(30, 1), (44, 1)], 16⟩,
  -- 281 matrix[1128] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 14, 2)
  ⟨[(30, 1), (42, 1)], 16⟩,
  -- 282 matrix[1131] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 14, 3)
  ⟨[(30, 1), (38, 1)], 16⟩,
  -- 283 matrix[1144] upper · Q9ProfileRows.mixed_free_selector(true, 3)
  ⟨[(19, -3), (83, 1), (230, 3)], 0⟩,
  -- 284 matrix[1145] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 3)
  ⟨[(35, 1), (226, -9), (227, -8), (228, -7), (229, -3), (230, -3), (231, -9), (232, -8), (233, -9), (234, -9), (235, -9)], 0⟩,
  -- 285 matrix[1149] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 5)
  ⟨[(37, 1), (236, -9), (237, -8), (238, -7), (239, -3), (240, -3), (241, -9), (242, -8), (243, -9), (244, -9), (245, -9)], 0⟩,
  -- 286 matrix[1153] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 6)
  ⟨[(38, 1), (246, -9), (247, -8), (248, -7), (249, -3), (250, -3), (251, -9), (252, -8), (253, -9), (254, -9), (255, -9)], 0⟩,
  -- 287 matrix[1157] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 8)
  ⟨[(40, 1), (256, -9), (257, -8), (258, -7), (259, -3), (260, -3), (261, -9), (262, -8), (263, -9), (264, -9), (265, -9)], 0⟩,
  -- 288 matrix[1160] upper · Q9ProfileRows.mixed_free_selector(true, 10)
  ⟨[(26, -3), (90, 1), (270, 3)], 0⟩,
  -- 289 matrix[1161] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 10)
  ⟨[(42, 1), (266, -9), (267, -8), (268, -7), (269, -3), (270, -3), (271, -9), (272, -8), (273, -9), (274, -9), (275, -9)], 0⟩,
  -- 290 matrix[1169] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 13)
  ⟨[(45, 1), (286, -9), (287, -8), (288, -7), (289, -3), (290, -3), (291, -9), (292, -8), (293, -9), (294, -9), (295, -9)], 0⟩,
  -- 291 root lower column 10 · Q9ProfileRows.chosen_lower_mixed for .chosen false 10
  ⟨[(10, -1)], -1⟩,
  -- 292 root lower column 24 · Q9ProfileRows.chosen_lower_mixed for .chosen true 8
  ⟨[(24, -1)], -1⟩,
  -- 293 root lower column 48 · Q9ProfileRows.eval_nonneg for .opposite true 0
  ⟨[(48, -1)], 0⟩,
  -- 294 root lower column 49 · Q9ProfileRows.eval_nonneg for .opposite true 1
  ⟨[(49, -1)], 0⟩,
  -- 295 root lower column 50 · Q9ProfileRows.eval_nonneg for .opposite true 2
  ⟨[(50, -1)], 0⟩,
  -- 296 root lower column 52 · Q9ProfileRows.eval_nonneg for .opposite true 4
  ⟨[(52, -1)], 0⟩,
  -- 297 root lower column 57 · Q9ProfileRows.eval_nonneg for .opposite true 9
  ⟨[(57, -1)], 0⟩,
  -- 298 root lower column 59 · Q9ProfileRows.eval_nonneg for .opposite true 11
  ⟨[(59, -1)], 0⟩,
  -- 299 root lower column 81 · Q9ProfileRows.eval_nonneg for .free true 1
  ⟨[(81, -1)], 0⟩,
  -- 300 root lower column 82 · Q9ProfileRows.eval_nonneg for .free true 2
  ⟨[(82, -1)], 0⟩,
  -- 301 root lower column 84 · Q9ProfileRows.eval_nonneg for .free true 4
  ⟨[(84, -1)], 0⟩,
  -- 302 root lower column 89 · Q9ProfileRows.eval_nonneg for .free true 9
  ⟨[(89, -1)], 0⟩,
  -- 303 root lower column 91 · Q9ProfileRows.eval_nonneg for .free true 11
  ⟨[(91, -1)], 0⟩,
  -- 304 root lower column 93 · Q9ProfileRows.eval_nonneg for .free true 13
  ⟨[(93, -1)], 0⟩,
  -- 305 root lower column 100 · Q9ProfileRows.eval_nonneg for .edge false 1 0
  ⟨[(100, -1)], 0⟩,
  -- 306 root lower column 103 · Q9ProfileRows.eval_nonneg for .edge false 1 3
  ⟨[(103, -1)], 0⟩,
  -- 307 root lower column 105 · Q9ProfileRows.eval_nonneg for .edge false 2 1
  ⟨[(105, -1)], 0⟩,
  -- 308 root lower column 108 · Q9ProfileRows.eval_nonneg for .edge false 3 0
  ⟨[(108, -1)], 0⟩,
  -- 309 root lower column 109 · Q9ProfileRows.eval_nonneg for .edge false 3 1
  ⟨[(109, -1)], 0⟩,
  -- 310 root lower column 111 · Q9ProfileRows.eval_nonneg for .edge false 3 3
  ⟨[(111, -1)], 0⟩,
  -- 311 root lower column 114 · Q9ProfileRows.eval_nonneg for .edge false 4 2
  ⟨[(114, -1)], 0⟩,
  -- 312 root lower column 116 · Q9ProfileRows.eval_nonneg for .edge false 5 0
  ⟨[(116, -1)], 0⟩,
  -- 313 root lower column 118 · Q9ProfileRows.eval_nonneg for .edge false 5 2
  ⟨[(118, -1)], 0⟩,
  -- 314 root lower column 120 · Q9ProfileRows.eval_nonneg for .edge false 6 0
  ⟨[(120, -1)], 0⟩,
  -- 315 root lower column 121 · Q9ProfileRows.eval_nonneg for .edge false 6 1
  ⟨[(121, -1)], 0⟩,
  -- 316 root lower column 122 · Q9ProfileRows.eval_nonneg for .edge false 6 2
  ⟨[(122, -1)], 0⟩,
  -- 317 root lower column 123 · Q9ProfileRows.eval_nonneg for .edge false 6 3
  ⟨[(123, -1)], 0⟩,
  -- 318 root lower column 124 · Q9ProfileRows.eval_nonneg for .edge false 7 0
  ⟨[(124, -1)], 0⟩,
  -- 319 root lower column 125 · Q9ProfileRows.eval_nonneg for .edge false 7 1
  ⟨[(125, -1)], 0⟩,
  -- 320 root lower column 126 · Q9ProfileRows.eval_nonneg for .edge false 7 2
  ⟨[(126, -1)], 0⟩,
  -- 321 root lower column 127 · Q9ProfileRows.eval_nonneg for .edge false 7 3
  ⟨[(127, -1)], 0⟩,
  -- 322 root lower column 128 · Q9ProfileRows.eval_nonneg for .edge false 8 0
  ⟨[(128, -1)], 0⟩,
  -- 323 root lower column 129 · Q9ProfileRows.eval_nonneg for .edge false 8 1
  ⟨[(129, -1)], 0⟩,
  -- 324 root lower column 131 · Q9ProfileRows.eval_nonneg for .edge false 8 3
  ⟨[(131, -1)], 0⟩,
  -- 325 root lower column 136 · Q9ProfileRows.eval_nonneg for .edge false 10 0
  ⟨[(136, -1)], 0⟩,
  -- 326 root lower column 137 · Q9ProfileRows.eval_nonneg for .edge false 10 1
  ⟨[(137, -1)], 0⟩,
  -- 327 root lower column 138 · Q9ProfileRows.eval_nonneg for .edge false 10 2
  ⟨[(138, -1)], 0⟩,
  -- 328 root lower column 139 · Q9ProfileRows.eval_nonneg for .edge false 10 3
  ⟨[(139, -1)], 0⟩,
  -- 329 root lower column 141 · Q9ProfileRows.eval_nonneg for .edge false 11 1
  ⟨[(141, -1)], 0⟩,
  -- 330 root lower column 144 · Q9ProfileRows.eval_nonneg for .edge false 12 0
  ⟨[(144, -1)], 0⟩,
  -- 331 root lower column 145 · Q9ProfileRows.eval_nonneg for .edge false 12 1
  ⟨[(145, -1)], 0⟩,
  -- 332 root lower column 146 · Q9ProfileRows.eval_nonneg for .edge false 12 2
  ⟨[(146, -1)], 0⟩,
  -- 333 root lower column 147 · Q9ProfileRows.eval_nonneg for .edge false 12 3
  ⟨[(147, -1)], 0⟩,
  -- 334 root lower column 148 · Q9ProfileRows.eval_nonneg for .edge false 13 0
  ⟨[(148, -1)], 0⟩,
  -- 335 root lower column 150 · Q9ProfileRows.eval_nonneg for .edge false 13 2
  ⟨[(150, -1)], 0⟩,
  -- 336 root lower column 151 · Q9ProfileRows.eval_nonneg for .edge false 13 3
  ⟨[(151, -1)], 0⟩,
  -- 337 root lower column 152 · Q9ProfileRows.eval_nonneg for .edge false 14 0
  ⟨[(152, -1)], 0⟩,
  -- 338 root lower column 153 · Q9ProfileRows.eval_nonneg for .edge false 14 1
  ⟨[(153, -1)], 0⟩,
  -- 339 root lower column 154 · Q9ProfileRows.eval_nonneg for .edge false 14 2
  ⟨[(154, -1)], 0⟩,
  -- 340 root lower column 155 · Q9ProfileRows.eval_nonneg for .edge false 14 3
  ⟨[(155, -1)], 0⟩,
  -- 341 root lower column 156 · Q9ProfileRows.eval_nonneg for .edge false 15 0
  ⟨[(156, -1)], 0⟩,
  -- 342 root lower column 157 · Q9ProfileRows.eval_nonneg for .edge false 15 1
  ⟨[(157, -1)], 0⟩,
  -- 343 root lower column 158 · Q9ProfileRows.eval_nonneg for .edge false 15 2
  ⟨[(158, -1)], 0⟩,
  -- 344 root lower column 159 · Q9ProfileRows.eval_nonneg for .edge false 15 3
  ⟨[(159, -1)], 0⟩,
  -- 345 root lower column 169 · Q9ProfileRows.eval_nonneg for .edge true 2 1
  ⟨[(169, -1)], 0⟩,
  -- 346 root lower column 170 · Q9ProfileRows.eval_nonneg for .edge true 2 2
  ⟨[(170, -1)], 0⟩,
  -- 347 root lower column 172 · Q9ProfileRows.eval_nonneg for .edge true 3 0
  ⟨[(172, -1)], 0⟩,
  -- 348 root lower column 173 · Q9ProfileRows.eval_nonneg for .edge true 3 1
  ⟨[(173, -1)], 0⟩,
  -- 349 root lower column 175 · Q9ProfileRows.eval_nonneg for .edge true 3 3
  ⟨[(175, -1)], 0⟩,
  -- 350 root lower column 176 · Q9ProfileRows.eval_nonneg for .edge true 4 0
  ⟨[(176, -1)], 0⟩,
  -- 351 root lower column 178 · Q9ProfileRows.eval_nonneg for .edge true 4 2
  ⟨[(178, -1)], 0⟩,
  -- 352 root lower column 182 · Q9ProfileRows.eval_nonneg for .edge true 5 2
  ⟨[(182, -1)], 0⟩,
  -- 353 root lower column 184 · Q9ProfileRows.eval_nonneg for .edge true 6 0
  ⟨[(184, -1)], 0⟩,
  -- 354 root lower column 186 · Q9ProfileRows.eval_nonneg for .edge true 6 2
  ⟨[(186, -1)], 0⟩,
  -- 355 root lower column 187 · Q9ProfileRows.eval_nonneg for .edge true 6 3
  ⟨[(187, -1)], 0⟩,
  -- 356 root lower column 192 · Q9ProfileRows.eval_nonneg for .edge true 8 0
  ⟨[(192, -1)], 0⟩,
  -- 357 root lower column 194 · Q9ProfileRows.eval_nonneg for .edge true 8 2
  ⟨[(194, -1)], 0⟩,
  -- 358 root lower column 195 · Q9ProfileRows.eval_nonneg for .edge true 8 3
  ⟨[(195, -1)], 0⟩,
  -- 359 root lower column 200 · Q9ProfileRows.eval_nonneg for .edge true 10 0
  ⟨[(200, -1)], 0⟩,
  -- 360 root lower column 202 · Q9ProfileRows.eval_nonneg for .edge true 10 2
  ⟨[(202, -1)], 0⟩,
  -- 361 root lower column 203 · Q9ProfileRows.eval_nonneg for .edge true 10 3
  ⟨[(203, -1)], 0⟩,
  -- 362 root lower column 205 · Q9ProfileRows.eval_nonneg for .edge true 11 1
  ⟨[(205, -1)], 0⟩,
  -- 363 root lower column 206 · Q9ProfileRows.eval_nonneg for .edge true 11 2
  ⟨[(206, -1)], 0⟩,
  -- 364 root lower column 209 · Q9ProfileRows.eval_nonneg for .edge true 12 1
  ⟨[(209, -1)], 0⟩,
  -- 365 root lower column 211 · Q9ProfileRows.eval_nonneg for .edge true 12 3
  ⟨[(211, -1)], 0⟩,
  -- 366 root lower column 214 · Q9ProfileRows.eval_nonneg for .edge true 13 2
  ⟨[(214, -1)], 0⟩,
  -- 367 root lower column 215 · Q9ProfileRows.eval_nonneg for .edge true 13 3
  ⟨[(215, -1)], 0⟩,
  -- 368 root lower column 220 · Q9ProfileRows.eval_nonneg for .edge true 15 0
  ⟨[(220, -1)], 0⟩,
  -- 369 root lower column 222 · Q9ProfileRows.eval_nonneg for .edge true 15 2
  ⟨[(222, -1)], 0⟩,
  -- 370 root lower column 223 · Q9ProfileRows.eval_nonneg for .edge true 15 3
  ⟨[(223, -1)], 0⟩,
  -- 371 root lower column 225 · Q9ProfileRows.direction_lower for .direction true
  ⟨[(225, -1)], -11⟩,
  -- 372 root lower column 226 · Q9ProfileRows.eval_nonneg for .mix 3 1 1
  ⟨[(226, -1)], 0⟩,
  -- 373 root lower column 227 · Q9ProfileRows.eval_nonneg for .mix 3 1 2
  ⟨[(227, -1)], 0⟩,
  -- 374 root lower column 228 · Q9ProfileRows.eval_nonneg for .mix 3 1 3
  ⟨[(228, -1)], 0⟩,
  -- 375 root lower column 229 · Q9ProfileRows.eval_nonneg for .mix 3 1 4
  ⟨[(229, -1)], 0⟩,
  -- 376 root lower column 231 · Q9ProfileRows.eval_nonneg for .mix 3 2 1
  ⟨[(231, -1)], 0⟩,
  -- 377 root lower column 232 · Q9ProfileRows.eval_nonneg for .mix 3 2 2
  ⟨[(232, -1)], 0⟩,
  -- 378 root lower column 233 · Q9ProfileRows.eval_nonneg for .mix 3 3 1
  ⟨[(233, -1)], 0⟩,
  -- 379 root lower column 234 · Q9ProfileRows.eval_nonneg for .mix 3 4 1
  ⟨[(234, -1)], 0⟩,
  -- 380 root lower column 235 · Q9ProfileRows.eval_nonneg for .mix 3 5 1
  ⟨[(235, -1)], 0⟩,
  -- 381 root lower column 236 · Q9ProfileRows.eval_nonneg for .mix 5 1 1
  ⟨[(236, -1)], 0⟩,
  -- 382 root lower column 237 · Q9ProfileRows.eval_nonneg for .mix 5 1 2
  ⟨[(237, -1)], 0⟩,
  -- 383 root lower column 238 · Q9ProfileRows.eval_nonneg for .mix 5 1 3
  ⟨[(238, -1)], 0⟩,
  -- 384 root lower column 239 · Q9ProfileRows.eval_nonneg for .mix 5 1 4
  ⟨[(239, -1)], 0⟩,
  -- 385 root lower column 241 · Q9ProfileRows.eval_nonneg for .mix 5 2 1
  ⟨[(241, -1)], 0⟩,
  -- 386 root lower column 242 · Q9ProfileRows.eval_nonneg for .mix 5 2 2
  ⟨[(242, -1)], 0⟩,
  -- 387 root lower column 243 · Q9ProfileRows.eval_nonneg for .mix 5 3 1
  ⟨[(243, -1)], 0⟩,
  -- 388 root lower column 244 · Q9ProfileRows.eval_nonneg for .mix 5 4 1
  ⟨[(244, -1)], 0⟩,
  -- 389 root lower column 246 · Q9ProfileRows.eval_nonneg for .mix 6 1 1
  ⟨[(246, -1)], 0⟩,
  -- 390 root lower column 247 · Q9ProfileRows.eval_nonneg for .mix 6 1 2
  ⟨[(247, -1)], 0⟩,
  -- 391 root lower column 248 · Q9ProfileRows.eval_nonneg for .mix 6 1 3
  ⟨[(248, -1)], 0⟩,
  -- 392 root lower column 249 · Q9ProfileRows.eval_nonneg for .mix 6 1 4
  ⟨[(249, -1)], 0⟩,
  -- 393 root lower column 251 · Q9ProfileRows.eval_nonneg for .mix 6 2 1
  ⟨[(251, -1)], 0⟩,
  -- 394 root lower column 252 · Q9ProfileRows.eval_nonneg for .mix 6 2 2
  ⟨[(252, -1)], 0⟩,
  -- 395 root lower column 253 · Q9ProfileRows.eval_nonneg for .mix 6 3 1
  ⟨[(253, -1)], 0⟩,
  -- 396 root lower column 254 · Q9ProfileRows.eval_nonneg for .mix 6 4 1
  ⟨[(254, -1)], 0⟩,
  -- 397 root lower column 256 · Q9ProfileRows.eval_nonneg for .mix 8 1 1
  ⟨[(256, -1)], 0⟩,
  -- 398 root lower column 257 · Q9ProfileRows.eval_nonneg for .mix 8 1 2
  ⟨[(257, -1)], 0⟩,
  -- 399 root lower column 258 · Q9ProfileRows.eval_nonneg for .mix 8 1 3
  ⟨[(258, -1)], 0⟩,
  -- 400 root lower column 259 · Q9ProfileRows.eval_nonneg for .mix 8 1 4
  ⟨[(259, -1)], 0⟩,
  -- 401 root lower column 260 · Q9ProfileRows.eval_nonneg for .mix 8 1 5
  ⟨[(260, -1)], 0⟩,
  -- 402 root lower column 261 · Q9ProfileRows.eval_nonneg for .mix 8 2 1
  ⟨[(261, -1)], 0⟩,
  -- 403 root lower column 262 · Q9ProfileRows.eval_nonneg for .mix 8 2 2
  ⟨[(262, -1)], 0⟩,
  -- 404 root lower column 263 · Q9ProfileRows.eval_nonneg for .mix 8 3 1
  ⟨[(263, -1)], 0⟩,
  -- 405 root lower column 264 · Q9ProfileRows.eval_nonneg for .mix 8 4 1
  ⟨[(264, -1)], 0⟩,
  -- 406 root lower column 266 · Q9ProfileRows.eval_nonneg for .mix 10 1 1
  ⟨[(266, -1)], 0⟩,
  -- 407 root lower column 267 · Q9ProfileRows.eval_nonneg for .mix 10 1 2
  ⟨[(267, -1)], 0⟩,
  -- 408 root lower column 268 · Q9ProfileRows.eval_nonneg for .mix 10 1 3
  ⟨[(268, -1)], 0⟩,
  -- 409 root lower column 269 · Q9ProfileRows.eval_nonneg for .mix 10 1 4
  ⟨[(269, -1)], 0⟩,
  -- 410 root lower column 270 · Q9ProfileRows.eval_nonneg for .mix 10 1 5
  ⟨[(270, -1)], 0⟩,
  -- 411 root lower column 271 · Q9ProfileRows.eval_nonneg for .mix 10 2 1
  ⟨[(271, -1)], 0⟩,
  -- 412 root lower column 272 · Q9ProfileRows.eval_nonneg for .mix 10 2 2
  ⟨[(272, -1)], 0⟩,
  -- 413 root lower column 273 · Q9ProfileRows.eval_nonneg for .mix 10 3 1
  ⟨[(273, -1)], 0⟩,
  -- 414 root lower column 274 · Q9ProfileRows.eval_nonneg for .mix 10 4 1
  ⟨[(274, -1)], 0⟩,
  -- 415 root lower column 275 · Q9ProfileRows.eval_nonneg for .mix 10 5 1
  ⟨[(275, -1)], 0⟩,
  -- 416 root lower column 276 · Q9ProfileRows.eval_nonneg for .mix 12 1 1
  ⟨[(276, -1)], 0⟩,
  -- 417 root lower column 277 · Q9ProfileRows.eval_nonneg for .mix 12 1 2
  ⟨[(277, -1)], 0⟩,
  -- 418 root lower column 278 · Q9ProfileRows.eval_nonneg for .mix 12 1 3
  ⟨[(278, -1)], 0⟩,
  -- 419 root lower column 279 · Q9ProfileRows.eval_nonneg for .mix 12 1 4
  ⟨[(279, -1)], 0⟩,
  -- 420 root lower column 281 · Q9ProfileRows.eval_nonneg for .mix 12 2 1
  ⟨[(281, -1)], 0⟩,
  -- 421 root lower column 282 · Q9ProfileRows.eval_nonneg for .mix 12 2 2
  ⟨[(282, -1)], 0⟩,
  -- 422 root lower column 283 · Q9ProfileRows.eval_nonneg for .mix 12 3 1
  ⟨[(283, -1)], 0⟩,
  -- 423 root lower column 284 · Q9ProfileRows.eval_nonneg for .mix 12 4 1
  ⟨[(284, -1)], 0⟩,
  -- 424 root lower column 286 · Q9ProfileRows.eval_nonneg for .mix 13 1 1
  ⟨[(286, -1)], 0⟩,
  -- 425 root lower column 287 · Q9ProfileRows.eval_nonneg for .mix 13 1 2
  ⟨[(287, -1)], 0⟩,
  -- 426 root lower column 288 · Q9ProfileRows.eval_nonneg for .mix 13 1 3
  ⟨[(288, -1)], 0⟩,
  -- 427 root lower column 289 · Q9ProfileRows.eval_nonneg for .mix 13 1 4
  ⟨[(289, -1)], 0⟩,
  -- 428 root lower column 291 · Q9ProfileRows.eval_nonneg for .mix 13 2 1
  ⟨[(291, -1)], 0⟩,
  -- 429 root lower column 292 · Q9ProfileRows.eval_nonneg for .mix 13 2 2
  ⟨[(292, -1)], 0⟩,
  -- 430 root lower column 293 · Q9ProfileRows.eval_nonneg for .mix 13 3 1
  ⟨[(293, -1)], 0⟩,
  -- 431 root lower column 294 · Q9ProfileRows.eval_nonneg for .mix 13 4 1
  ⟨[(294, -1)], 0⟩,
  -- 432 root lower column 296 · Q9ProfileRows.eval_nonneg for .mix 15 1 1
  ⟨[(296, -1)], 0⟩,
  -- 433 root lower column 297 · Q9ProfileRows.eval_nonneg for .mix 15 1 2
  ⟨[(297, -1)], 0⟩,
  -- 434 root lower column 298 · Q9ProfileRows.eval_nonneg for .mix 15 1 3
  ⟨[(298, -1)], 0⟩,
  -- 435 root lower column 299 · Q9ProfileRows.eval_nonneg for .mix 15 1 4
  ⟨[(299, -1)], 0⟩,
  -- 436 root lower column 301 · Q9ProfileRows.eval_nonneg for .mix 15 2 1
  ⟨[(301, -1)], 0⟩,
  -- 437 root lower column 302 · Q9ProfileRows.eval_nonneg for .mix 15 2 2
  ⟨[(302, -1)], 0⟩,
  -- 438 root lower column 303 · Q9ProfileRows.eval_nonneg for .mix 15 3 1
  ⟨[(303, -1)], 0⟩,
  -- 439 root lower column 304 · Q9ProfileRows.eval_nonneg for .mix 15 4 1
  ⟨[(304, -1)], 0⟩,
  -- 440 root upper column 7 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 7
  ⟨[(7, 1)], 0⟩,
  -- 441 root upper column 13 · Q9ProfileRows.chosen_upper_mixed for .chosen false 13
  ⟨[(13, 1)], 5⟩,
  -- 442 root upper column 14 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 14
  ⟨[(14, 1)], 0⟩,
  -- 443 root upper column 16 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 0
  ⟨[(16, 1)], 0⟩,
  -- 444 root upper column 17 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 1
  ⟨[(17, 1)], 0⟩,
  -- 445 root upper column 18 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 2
  ⟨[(18, 1)], 0⟩,
  -- 446 root upper column 20 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 4
  ⟨[(20, 1)], 0⟩,
  -- 447 root upper column 25 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 9
  ⟨[(25, 1)], 0⟩,
  -- 448 root upper column 27 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 11
  ⟨[(27, 1)], 0⟩
]

private def node10 : Refutation 314 :=
  (.combination [
    (0, 20629415961), (1, 30182411232), (2, 6579493287), (4, 6909439797), (5, 890936100), (6, 14242653054),
    (7, 8361365487), (8, 1037573152), (9, 7470429387), (10, 4493674248), (11, 265576617), (12, 80366793),
    (13, 218642939), (14, 455112516), (16, 88792673), (17, 455112516), (18, 588453889), (19, 53809548),
    (20, 53809548), (21, 508087096), (22, 773663713), (23, 630312884), (24, 238184404), (25, 354369290),
    (26, 619945907), (27, 338318932), (30, 45738710), (31, 96417151), (33, 265576617), (37, 53809548),
    (38, 53809548), (39, 228043697), (41, 185209824), (42, 399973048), (43, 366319843), (44, 100743226),
    (46, 123420756), (49, 674950423), (50, 409373806), (52, 46933678), (53, 312510295), (55, 232143502),
    (56, 419294423), (58, 93867356), (61, 265576617), (65, 185209824), (66, 450786441), (69, 397203163),
    (70, 408178838), (71, 276552292), (72, 488545631), (73, 316836370), (74, 720689133), (75, 455112516),
    (77, 535479309), (78, 269902692), (80, 8754717105), (81, 3482318728), (82, 2771160), (83, 20267592),
    (84, 79170550), (85, 76399390), (87, 102209302), (88, 79170550), (89, 76399390), (91, 158341100),
    (93, 155569940), (94, 368302024), (95, 56131798), (96, 99438142), (98, 1967151638), (99, 112263596),
    (100, 158341100), (102, 2771160), (104, 1854888042), (105, 5542320), (107, 1872820145), (109, 25809912),
    (110, 1831849290), (111, 46077504), (112, 5542320), (113, 128019214), (120, 209960924), (121, 23038752),
    (122, 20267592), (124, 43306344), (128, 209960924), (129, 81941710), (130, 79170550), (132, 161112260),
    (133, 158341100), (134, 209960924), (135, 104980462), (136, 102209302), (137, 46077504), (138, 163883420),
    (139, 2013229142), (140, 209960924), (141, 184151012), (144, 186922172), (146, 1662859221), (151, 207189764),
    (152, 79170550), (153, 161112260), (154, 2771160), (155, 266092722), (156, 1767839683), (157, 79170550),
    (158, 1708936725), (160, 1854888042), (161, 104980462), (162, 107751622), (165, 21812637), (166, 136528463),
    (167, 81941710), (168, 84712870), (169, 46077504), (173, 23038752), (176, 25809912), (178, 163883420),
    (179, 1821200321), (184, 2771160), (185, 46077504), (187, 163883420), (188, 76399390), (189, 36975298533),
    (190, 5205731215), (192, 5946168099), (193, 6407321517), (194, 90812430282), (195, 7977907785), (196, 14241951495),
    (198, 1773493958), (199, 85673575665), (200, 8822788710), (201, 8685600849), (202, 3707004924), (203, 29750752801),
    (204, 3129028336), (205, 3278492319), (206, 1045727592), (209, 96983303256), (210, 7329628353), (211, 10970029362),
    (212, 3058080675), (213, 5751557517), (215, 43040704122), (216, 7470429387), (217, 14049922674), (219, 4777267227),
    (220, 84855576930), (221, 9491695752), (222, 9091471128), (223, 3322947282), (224, 86921499249), (225, 9270180396),
    (226, 9046619739), (227, 3602024462), (228, 3404888992), (229, 63792442683), (230, 6939334626), (231, 6663261921),
    (232, 2615199828), (243, 771241620), (246, 128540270), (250, 1104290820), (251, 184048470), (258, 2720180290),
    (260, 1068766344), (261, 238184404), (262, 1053304700), (264, 630312884), (267, 214898176), (269, 222742744),
    (277, 276552292), (279, 111371372), (280, 17504016), (282, 132235244), (283, 78425696), (284, 206774722),
    (285, 449311458), (286, 21747801), (290, 5290404099), (292, 1854888042), (293, 5729809716), (294, 19912798),
    (295, 272571514), (296, 2426934006), (297, 1498975801), (302, 1488671997), (303, 2157221465), (304, 2562243085),
    (305, 651366976), (306, 2110897689), (307, 2080125689), (308, 46077504), (310, 2771160), (311, 2771160),
    (312, 81941710), (316, 15441660), (317, 493840404), (318, 509282064), (319, 493840404), (320, 255838322),
    (321, 147676904), (322, 1456819926), (324, 147676904), (325, 1441378266), (327, 493840404), (328, 271097660),
    (329, 1226480090), (330, 493840404), (331, 291993952), (333, 630312884), (334, 370419648), (335, 93867356),
    (337, 708738580), (338, 15441660), (341, 1164825974), (342, 485995836), (344, 1362952570), (345, 392128480),
    (346, 370419648), (347, 93867356), (348, 1441378266), (349, 708738580), (352, 1441378266), (353, 214898176),
    (365, 163883420), (367, 158341100), (368, 245825130), (369, 163883420), (370, 163883420), (374, 2771160),
    (375, 5542320), (381, 17024283558), (382, 8512141779), (384, 8677287369), (385, 9046375773), (386, 534233994),
    (387, 1068467988), (390, 12380897064), (391, 7422213937), (392, 2463530810), (393, 1271591001), (394, 7265113278),
    (395, 2306430151), (396, 2149329492), (397, 740550630), (398, 5204174640), (399, 3243981427), (400, 1283788214),
    (401, 1187037135), (402, 3120873896), (403, 1160680683), (404, 1037573152), (406, 10970029362), (407, 5485014681),
    (409, 4853868012), (411, 6698481684), (412, 1213467003), (413, 2426934006), (414, 1213467003), (415, 21520352061),
    (416, 7470429387), (420, 14049922674), (422, 6579493287), (425, 16428200820), (426, 10659676974), (427, 4891153128),
    (428, 2445576564), (429, 10259452350), (430, 4490928504), (431, 4090703880), (432, 1244902692), (433, 14574332184),
    (434, 9129736907), (435, 3685141630), (436, 1842570815), (437, 8906176250), (438, 3461580973), (439, 3238020316),
    (440, 1171888844), (441, 10961848716), (442, 6913786623), (443, 2865724530), (444, 1432862265), (445, 6637713918),
    (446, 2589651825), (447, 2313579120), (448, 604644150), (449, 1917387388), (451, 6227607794), (452, 3679776264),
    (453, 4719568846), (454, 6066790295), (455, 1750823491), (456, 3371461612), (457, 5641253607)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node10_checked : check (⟨[(269, 1)], 0⟩ :: ⟨[(270, 1)], 0⟩ :: ⟨[(268, 1)], 0⟩ :: ⟨[(224, 1)], 31⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(274, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: rows) node10 = true :=
  by decide +kernel

private def node11 : Refutation 314 :=
  (.combination [
    (0, 783), (4, 297), (5, 513), (6, 810), (7, 1026), (9, 594),
    (10, 297), (14, 27), (17, 27), (18, 27), (21, 27), (22, 27),
    (25, 27), (26, 27), (30, 27), (31, 27), (52, 27), (53, 27),
    (55, 27), (56, 27), (60, 27), (61, 27), (65, 27), (66, 27),
    (80, 594), (81, 297), (86, 27), (88, 27), (89, 27), (91, 27),
    (94, 54), (95, 27), (96, 27), (98, 162), (104, 135), (107, 81),
    (109, 27), (110, 135), (111, 27), (113, 27), (139, 108), (141, 27),
    (144, 27), (146, 54), (149, 27), (150, 27), (151, 54), (152, 27),
    (155, 27), (156, 81), (158, 81), (160, 135), (179, 54), (189, 2646),
    (190, 243), (191, 135), (192, 243), (193, 243), (194, 6156), (195, 513),
    (196, 999), (199, 2835), (200, 270), (201, 270), (202, 135), (209, 6620),
    (210, 519), (211, 729), (212, 216), (213, 243), (214, 135), (215, 5778),
    (216, 513), (217, 837), (219, 351), (220, 3969), (221, 378), (222, 378),
    (223, 189), (224, 6237), (225, 594), (226, 594), (227, 297), (229, 5670),
    (230, 540), (231, 540), (232, 270), (253, 135), (254, 135), (255, 108),
    (256, 162), (257, 27), (259, 27), (265, 108), (273, 2), (274, 2),
    (292, 162), (293, 378), (296, 158), (297, 54), (298, 378), (304, 27),
    (307, 27), (320, 54), (322, 54), (325, 54), (329, 54), (341, 54),
    (344, 54), (348, 54), (352, 54), (354, 27), (355, 27), (360, 54),
    (361, 54), (363, 27), (365, 54), (366, 54), (367, 54), (368, 27),
    (369, 54), (370, 27), (371, 27), (372, 27), (375, 54), (378, 27),
    (381, 1242), (382, 621), (384, 513), (385, 729), (386, 108), (387, 216),
    (390, 270), (391, 135), (394, 135), (406, 710), (407, 355), (409, 335),
    (410, 38), (411, 407), (412, 52), (413, 104), (414, 17), (415, 1026),
    (416, 567), (417, 108), (419, 108), (420, 513), (421, 54), (425, 378),
    (426, 189), (429, 189), (433, 594), (434, 297), (437, 297), (441, 540),
    (442, 270), (445, 270), (452, 54), (453, 162), (454, 297), (456, 54),
    (457, 405)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node11_checked : check (⟨[(269, -1)], -1⟩ :: ⟨[(270, 1)], 0⟩ :: ⟨[(268, 1)], 0⟩ :: ⟨[(224, 1)], 31⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(274, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: rows) node11 = true :=
  by decide +kernel

private def node9 : Refutation 314 :=
  .split 269 0 node10 node11

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node9_checked : check (⟨[(270, 1)], 0⟩ :: ⟨[(268, 1)], 0⟩ :: ⟨[(224, 1)], 31⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(274, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: rows) node9 = true :=
  Bool.and_eq_true_iff.mpr ⟨node10_checked, node11_checked⟩

private def node12 : Refutation 314 :=
  (.combination [
    (0, 48), (3, 4), (5, 12), (8, 8), (9, 4), (79, 8),
    (80, 4), (97, 2), (103, 2), (109, 2), (138, 2), (159, 2),
    (188, 36), (190, 4), (191, 1), (192, 4), (193, 78), (194, 8),
    (195, 14), (198, 21), (199, 2), (200, 2), (201, 1), (207, 1),
    (208, 84), (209, 8), (210, 8), (211, 4), (213, 4), (214, 84),
    (215, 8), (216, 8), (217, 4), (218, 4), (219, 84), (220, 8),
    (221, 8), (222, 4), (223, 84), (224, 8), (225, 8), (226, 4),
    (228, 84), (229, 8), (230, 8), (231, 4), (232, 6), (233, 1),
    (234, 24), (235, 4), (238, 24), (240, 4), (252, 3), (255, 4),
    (291, 2), (292, 4), (380, 20), (381, 10), (383, 2), (384, 12),
    (385, 2), (386, 4), (389, 2), (390, 1), (393, 1), (405, 8),
    (406, 4), (410, 4), (414, 8), (415, 4), (419, 4), (424, 8),
    (425, 4), (428, 4), (432, 8), (433, 4), (436, 4), (440, 8),
    (441, 4), (444, 4), (452, 3), (453, 6), (456, 6)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node12_checked : check (⟨[(270, -1)], -1⟩ :: ⟨[(268, 1)], 0⟩ :: ⟨[(224, 1)], 31⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(274, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: rows) node12 = true :=
  by decide +kernel

private def node8 : Refutation 314 :=
  .split 270 0 node9 node12

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node8_checked : check (⟨[(268, 1)], 0⟩ :: ⟨[(224, 1)], 31⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(274, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: rows) node8 = true :=
  Bool.and_eq_true_iff.mpr ⟨node9_checked, node12_checked⟩

private def node13 : Refutation 314 :=
  (.combination [
    (0, 870253694043), (2, 194790744780), (4, 479907591696), (5, 632854771099), (6, 1919451600), (7, 302399997672),
    (8, 165516573696), (9, 8783258856), (11, 7776573696), (12, 7449950712), (14, 2359387152), (15, 18499163760),
    (16, 25269052296), (18, 13412936502), (19, 24620606904), (20, 33403865760), (21, 20271921696), (22, 14904702000),
    (23, 17492478600), (24, 26275737456), (25, 5367219696), (26, 10042527888), (27, 15553147392), (28, 5761050252),
    (29, 12125258904), (32, 2265954192), (33, 11049213048), (35, 10042527888), (36, 15553147392), (37, 6517304664),
    (38, 2265954192), (40, 2948169492), (41, 8783258856), (46, 5510619504), (47, 10472159316), (48, 1688900460),
    (49, 8196629640), (51, 2726840106), (53, 13477960896), (54, 22261219752), (55, 10751120790), (56, 14904702000),
    (57, 9203314800), (60, 420055944), (63, 14484646056), (64, 23267904912), (65, 14904702000), (66, 14904702000),
    (67, 8876691816), (68, 15646580352), (69, 15553147392), (70, 15646580352), (71, 8876691816), (72, 25436524368),
    (73, 16653265512), (75, 16653265512), (76, 7870006656), (78, 334248252096), (79, 143835443448), (81, 17119512),
    (82, 2422085976), (85, 8942952096), (86, 4081660632), (87, 4081660632), (89, 4844171952), (92, 17885904192),
    (93, 4098780144), (94, 4098780144), (95, 34239024), (96, 81699020904), (98, 13041732240), (100, 1659574656),
    (101, 1659574656), (102, 76854848952), (105, 70571545929), (107, 6520866120), (108, 75178154784), (109, 4878410976),
    (110, 4844171952), (111, 15463818216), (113, 4081660632), (114, 4081660632), (118, 17885904192), (119, 4098780144),
    (120, 4098780144), (122, 34239024), (126, 17885904192), (127, 6503746608), (128, 6503746608), (130, 4844171952),
    (131, 4844171952), (132, 17851665168), (133, 6520866120), (134, 6520866120), (135, 34239024), (136, 4844171952),
    (137, 81699020904), (138, 17885904192), (139, 4861291464), (142, 4861291464), (144, 57529813689), (149, 4878410976),
    (150, 2422085976), (151, 4844171952), (152, 4844171952), (153, 7283377440), (154, 59969019177), (155, 2422085976),
    (156, 57564052713), (158, 81699020904), (159, 4861291464), (160, 4861291464), (165, 4844171952), (166, 4844171952),
    (167, 34239024), (171, 2404966464), (174, 2404966464), (175, 34239024), (176, 4878410976), (177, 57564052713),
    (178, 34239024), (179, 2422085976), (182, 2422085976), (185, 4844171952), (187, 1445633244216), (188, 221930952792),
    (190, 228538176960), (191, 238765010256), (192, 3502041794694), (193, 292373997528), (194, 559782716448), (196, 121119068376),
    (197, 3380495072472), (198, 321951911664), (199, 321951911664), (200, 160975955832), (201, 1725464819808), (202, 162501933696),
    (203, 166340836896), (204, 80291241048), (205, 76127418774), (207, 3715051190391), (208, 326989886592), (209, 406361940177),
    (210, 129251569056), (211, 226933013256), (212, 5367219696), (213, 3045574394023), (214, 632854771099), (215, 514155309627),
    (217, 229160215350), (218, 3327019968024), (219, 375689515296), (220, 348832126488), (221, 134129980032), (222, 3470389212960),
    (223, 358017144456), (224, 348815006976), (225, 152033003736), (226, 136620544056), (227, 3363255544950), (228, 344066388684),
    (229, 333221104500), (230, 150342625974), (241, 60770113056), (244, 10128352176), (248, 43381136736), (249, 7230189456),
    (250, 21492438630), (252, 5578775808), (256, 77545144464), (258, 4146702762), (259, 14904702000), (260, 19392777792),
    (261, 2013370320), (262, 22285292016), (265, 2419050204), (272, 2140210890), (275, 15553147392), (277, 2892468576),
    (278, 879098256), (280, 2013370320), (282, 19307290752), (283, 26243182440), (284, 8914399254), (285, 2321926992),
    (288, 173221816626), (290, 81699020904), (291, 218617092546), (293, 2879177400), (294, 64329160470), (295, 52685641737),
    (298, 302844829027), (300, 65816288424), (301, 62718049176), (302, 80962863768), (303, 37705376520), (304, 75423057264),
    (305, 71585570472), (310, 2422085976), (312, 648445392), (315, 20514687204), (316, 19866241812), (317, 19866241812),
    (318, 11060271024), (319, 17566517712), (320, 47371121136), (321, 7094358396), (322, 12055898208), (323, 42508947024),
    (325, 10472159316), (326, 4961539812), (327, 30047368932), (328, 4961539812), (329, 30457849392), (331, 35825069088),
    (332, 32471219712), (333, 4153581210), (335, 37838439408), (339, 19053482634), (340, 22285292016), (342, 45357750816),
    (343, 20271921696), (344, 17566517712), (345, 2013370320), (346, 32466419136), (347, 27795911520), (350, 47371121136),
    (351, 17323752204), (353, 4844171952), (363, 4844171952), (366, 7266257928), (367, 4878410976), (371, 34239024),
    (373, 4844171952), (376, 2422085976), (379, 682331247804), (380, 341165623902), (382, 314685653736), (383, 389957250276),
    (384, 48791626374), (385, 97583252748), (388, 321951911664), (389, 160975955832), (392, 160975955832), (396, 166340836896),
    (397, 83170418448), (399, 5758354800), (400, 84130144248), (401, 959725800), (402, 1919451600), (404, 463963383552),
    (405, 251182172901), (406, 38400962250), (407, 147858802065), (409, 266225066016), (410, 53443855365), (411, 68486748480),
    (413, 1898564313297), (414, 1384409003670), (416, 356098384416), (418, 1265709542198), (419, 751554232571), (420, 632854771099),
    (423, 590548625760), (424, 375846479304), (425, 161144332848), (426, 80572166424), (427, 348989090496), (428, 134286944040),
    (429, 107429555232), (431, 483062005488), (432, 286280002248), (433, 89497999008), (434, 44748999504), (435, 277077864768),
    (436, 80295861528), (437, 71093724048), (438, 17142587064), (439, 430828662156), (440, 247950183630), (441, 65071705104),
    (442, 32535852552), (443, 237104899446), (444, 54226420920), (445, 43381136736), (447, 83147810778), (449, 242089026720),
    (450, 117958221600), (451, 175112755608), (452, 226773361137), (453, 63679817088), (454, 106303382376), (455, 243323962767)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node13_checked : check (⟨[(268, -1)], -1⟩ :: ⟨[(224, 1)], 31⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(274, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: rows) node13 = true :=
  by decide +kernel

private def node7 : Refutation 314 :=
  .split 268 0 node8 node13

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node7_checked : check (⟨[(224, 1)], 31⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(274, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: rows) node7 = true :=
  Bool.and_eq_true_iff.mpr ⟨node8_checked, node13_checked⟩

private def node14 : Refutation 314 :=
  (.combination [
    (0, 35719221091), (1, 49379257584), (2, 50871004452), (3, 98758515168), (4, 101742008904), (5, 15083082450),
    (6, 50871004452), (7, 31959194760), (8, 1647603612), (9, 130621140), (10, 1255740192), (11, 4289705136),
    (14, 4289705136), (15, 5902180236), (16, 1883610288), (17, 2406094848), (18, 2772722664), (19, 4420326276),
    (20, 1883610288), (22, 2014231428), (23, 3661835040), (26, 366627816), (27, 497248956), (28, 2144852568),
    (30, 1647603612), (34, 1883610288), (35, 2250238104), (36, 3164586084), (38, 1516982472), (39, 1883610288),
    (40, 3923077320), (41, 2275473708), (45, 366627816), (46, 5440059792), (47, 3792456180), (49, 391863420),
    (50, 1883610288), (52, 1752989148), (53, 3400592760), (55, 627870096), (58, 1647603612), (62, 2144852568),
    (63, 3792456180), (64, 627870096), (65, 627870096), (66, 3295207224), (67, 3897841716), (68, 2250238104),
    (69, 4028462856), (70, 3164586084), (71, 5937308748), (72, 4289705136), (74, 4420326276), (75, 2772722664),
    (77, 56756375859), (78, 19254652932), (79, 2915757968), (80, 817430780), (81, 1634861560), (82, 1634861560),
    (84, 564600368), (85, 2915757968), (87, 3168588380), (88, 4550619528), (90, 4550619528), (91, 2662927556),
    (93, 564600368), (94, 817430780), (95, 14072628386), (96, 3708821081), (97, 564600368), (98, 1634861560),
    (101, 11620336046), (103, 2662927556), (104, 11241090428), (105, 564600368), (107, 12437766826), (108, 252830412),
    (109, 505660824), (111, 1634861560), (114, 1256528741), (115, 2662927556), (117, 2662927556), (118, 841798447),
    (120, 2073959521), (121, 1659229227), (122, 1406398815), (123, 1912059639), (125, 1491741554), (126, 252830412),
    (128, 2662927556), (129, 1887691972), (130, 1887691972), (132, 3986019160), (133, 1070261192), (134, 7466377496),
    (135, 7694840241), (136, 18058647546), (137, 7466377496), (139, 3733188748), (140, 817430780), (142, 4550619528),
    (143, 17679401928), (144, 9101239056), (145, 4297789116), (149, 1634861560), (150, 1720204299), (152, 817430780),
    (153, 12311351620), (154, 1634861560), (155, 11493920840), (156, 2915757968), (157, 11367505634), (158, 817430780),
    (159, 3733188748), (160, 85342739), (164, 1634861560), (165, 85342739), (166, 2915757968), (167, 2915757968),
    (169, 1003698329), (171, 3733188748), (172, 817430780), (174, 7466377496), (175, 9101239056), (176, 17679401928),
    (177, 6960716672), (181, 2915757968), (183, 1720204299), (185, 1634861560), (186, 218106050801), (187, 37826246484),
    (189, 42552836460), (190, 44828310168), (191, 556948478826), (192, 49379257584), (193, 85322402433), (195, 19944063216),
    (196, 525100190859), (197, 60364762704), (198, 55637379333), (199, 20727614610), (200, 321548576991), (201, 38609973324),
    (202, 31967621535), (203, 11763445437), (204, 20135832723), (206, 675370577403), (207, 50751877266), (208, 72337450599),
    (209, 21706945272), (210, 42160973040), (212, 556000364781), (213, 50871004452), (214, 84943156815), (216, 40669226172),
    (217, 517957613127), (218, 67507340436), (219, 59208668199), (220, 17156325744), (221, 600522621420), (222, 65307573540),
    (223, 68496174804), (224, 20575709008), (225, 10137807225), (226, 545920274202), (227, 60364762704), (228, 54709359582),
    (229, 22385286576), (240, 26443974636), (243, 4407329106), (245, 18909533484), (247, 15594189552), (248, 5750620506),
    (253, 9685527759), (255, 2329603785), (256, 1883610288), (259, 11839488984), (260, 783726840), (261, 2667337128),
    (268, 1914387451), (270, 352154358), (271, 196297614), (274, 2250238104), (276, 783726840), (278, 1171237156),
    (279, 35128512), (281, 3237806943), (282, 6680632734), (283, 4334217903), (286, 5359581972), (287, 2513815218),
    (289, 8957408490), (290, 35943144849), (293, 17916579972), (294, 8578162872), (295, 35382688290), (296, 2517597596),
    (299, 13456373656), (300, 16018073581), (301, 18882515324), (302, 4607001101), (303, 17791100212), (304, 20028460408),
    (305, 3480358336), (306, 4550619528), (307, 4550619528), (308, 2915757968), (309, 4550619528), (310, 4465276789),
    (311, 2998836432), (312, 627870096), (313, 2632208616), (314, 3033964944), (315, 2667337128), (316, 3295207224),
    (318, 3033964944), (319, 11874617496), (321, 2667337128), (322, 11874617496), (324, 3033964944), (325, 2667337128),
    (326, 11874617496), (327, 2667337128), (328, 2878108200), (330, 5510316816), (331, 3661835040), (332, 627870096),
    (334, 3661835040), (338, 9468522648), (339, 3295207224), (341, 11718760752), (342, 2511480384), (343, 3033964944),
    (344, 783726840), (345, 11874617496), (346, 3661835040), (349, 12502487592), (350, 627870096), (367, 252830412),
    (371, 252830412), (376, 505660824), (378, 98758515168), (379, 49379257584), (381, 58450176963), (382, 49379257584),
    (387, 98183829672), (388, 63274064949), (389, 28364300226), (390, 14182150113), (391, 58546681578), (392, 23636916855),
    (393, 18909533484), (395, 57289813518), (396, 37085637420), (397, 16881461322), (398, 8440730661), (399, 32357673082),
    (400, 12153496984), (401, 7425532646), (403, 65427850710), (404, 32713925355), (406, 42742759833), (407, 13819199778),
    (408, 36382918716), (409, 3668993361), (410, 7337986722), (412, 101742008904), (413, 52181540379), (414, 2621071854),
    (415, 59208668199), (417, 50871004452), (418, 1310535927), (422, 133896718332), (423, 91844375877), (424, 49792033422),
    (425, 24896016711), (426, 83545703640), (427, 41493361185), (428, 33194688948), (430, 135424859592), (431, 90021991392),
    (432, 44619123192), (433, 27344756788), (434, 90692995060), (435, 45290126860), (436, 45961130528), (437, 21804975004),
    (438, 84525718872), (439, 52201645866), (440, 19877572860), (441, 9938786430), (442, 47717479900), (443, 15393406894),
    (444, 10909240928), (446, 42396143535), (448, 35406847377), (449, 12845783027), (450, 31984988866), (451, 42357004401),
    (452, 24269018088), (453, 16315607118), (454, 43001698233)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node14_checked : check (⟨[(224, -1)], -32⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(274, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: rows) node14 = true :=
  by decide +kernel

private def node6 : Refutation 314 :=
  .split 224 31 node7 node14

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node6_checked : check (⟨[(234, 1)], 0⟩ :: ⟨[(274, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: rows) node6 = true :=
  Bool.and_eq_true_iff.mpr ⟨node7_checked, node14_checked⟩

private def node15 : Refutation 314 :=
  (.combination [
    (0, 3057951128751), (1, 148256230536), (3, 393118148124), (4, 223675092576), (5, 739908014580), (6, 347354024112),
    (7, 9652584348), (9, 2408765040), (10, 70854148512), (11, 7484695812), (13, 70854148512), (14, 62405946684),
    (15, 3613147560), (16, 18582539184), (17, 61201564164), (18, 70854148512), (19, 3613147560), (21, 59997181644),
    (22, 69649765992), (25, 14969391624), (26, 50344597296), (27, 59997181644), (28, 3016900404), (29, 9652584348),
    (33, 3613147560), (34, 18582539184), (35, 25935216660), (37, 9652584348), (39, 20509551216), (40, 10856966868),
    (41, 3016900404), (45, 33179035968), (46, 23526451620), (48, 50103720792), (49, 59756305140), (51, 59756305140),
    (52, 68686259976), (54, 7352677476), (56, 57347540100), (57, 52512485832), (61, 52512485832), (62, 62165070180),
    (64, 969899022), (65, 18450520848), (66, 20750427720), (68, 21720326742), (69, 18450520848), (70, 21575734128),
    (71, 11923149780), (72, 1583458632), (73, 28964146050), (74, 19311561702), (75, 2047001382), (76, 766830209598),
    (77, 279791569656), (80, 7661498400), (81, 101561513994), (87, 7661498400), (88, 49322056338), (89, 52239457656),
    (90, 83302347222), (94, 198338040225), (95, 93900015594), (97, 7661498400), (100, 183015043425), (102, 93900015594),
    (103, 83302347222), (104, 101561513994), (106, 190676541825), (114, 7661498400), (115, 101561513994), (116, 1383236676),
    (117, 7661498400), (118, 7661498400), (120, 7661498400), (121, 15322996800), (122, 109223012394), (123, 9044735076),
    (128, 7661498400), (129, 101561513994), (135, 292238055819), (137, 83302347222), (140, 83302347222), (142, 15322996800),
    (143, 19642403448), (147, 83302347222), (148, 7661498400), (149, 102944750670), (151, 90963845622), (152, 90963845622),
    (153, 7661498400), (154, 83302347222), (155, 93900015594), (156, 183015043425), (157, 1383236676), (158, 1383236676),
    (162, 183480624540), (163, 1383236676), (164, 1383236676), (166, 6278261724), (167, 100178277318), (170, 10597668372),
    (171, 10597668372), (173, 10597668372), (174, 19642403448), (175, 203123027988), (176, 10597668372), (183, 9044735076),
    (184, 101561513994), (185, 3249088350156), (186, 436841638164), (188, 556303322088), (189, 559916469648), (190, 7147588544550),
    (191, 588874222692), (192, 1338859835073), (194, 35769449340), (195, 7390845810486), (196, 817713664560), (197, 768213446274),
    (198, 302776064856), (199, 1080752103846), (200, 223675092576), (201, 186051733542), (203, 279791569656), (205, 8814770234840),
    (206, 596841535320), (207, 1051702651512), (208, 213365152530), (209, 553412804040), (211, 8338530092220), (212, 611328310128),
    (213, 1039721746464), (214, 161501738346), (215, 533849234652), (216, 6898472944974), (217, 788726377296), (218, 728589246138),
    (219, 274088926332), (220, 7294690405764), (221, 846220146678), (222, 777258181350), (223, 284686594704), (225, 7276501644354),
    (226, 828847454112), (227, 766830209598), (228, 290389238028), (233, 73181656440), (234, 12196942740), (239, 204691050972),
    (241, 248068978056), (242, 75460004838), (251, 21195336744), (252, 290389238028), (258, 97730226000), (260, 3613147560),
    (261, 48521322432), (266, 6630047964), (269, 2414894372), (270, 2414894372), (271, 14487638616), (273, 11952491220),
    (275, 13717050624), (276, 7334272170), (278, 18100786176), (279, 722629512), (282, 487038639942), (285, 8401017060),
    (287, 28007033040), (288, 89115027831), (289, 43920076662), (290, 2360110284), (292, 327010537442), (294, 358359134886),
    (298, 55488554514), (299, 167288740038), (300, 170901887598), (302, 173442957066), (303, 144834652602), (305, 7661498400),
    (308, 7661498400), (310, 1204382520), (313, 19305168696), (314, 18100786176), (315, 4335777072), (316, 45182453544),
    (317, 25935216660), (318, 167643513684), (320, 18100786176), (321, 161013465720), (322, 1101705624), (323, 22322069100),
    (324, 21117686580), (325, 164030366124), (326, 6382778454), (327, 18582539184), (329, 4817530080), (330, 4817530080),
    (332, 1583458632), (333, 4817530080), (334, 13765009104), (336, 4118606028), (337, 149060974500), (338, 10965825036),
    (339, 969899022), (340, 161260735230), (341, 4583046582), (342, 2264172426), (344, 144942368472), (345, 3234071448),
    (346, 17040996270), (347, 8104860162), (348, 161983364742), (352, 101561513994), (353, 93900015594), (354, 101561513994),
    (355, 7661498400), (360, 10597668372), (361, 83302347222), (363, 83302347222), (364, 90963845622), (366, 90963845622),
    (369, 4319406648), (370, 1383236676), (372, 9044735076), (373, 10597668372), (377, 4824573796827), (378, 3529634038416),
    (379, 2234694280005), (380, 1071514751580), (381, 4235699574135), (382, 2940759815724), (383, 3646825351443), (385, 2469076906059),
    (386, 1242036734256), (387, 778959463122), (388, 315882191988), (389, 162661316562), (390, 727099134552), (391, 264021863418),
    (392, 212161534848), (394, 671025277728), (395, 484973544186), (396, 298921810644), (397, 112870077102), (398, 447350185152),
    (399, 261298451610), (400, 223675092576), (402, 1022653923080), (403, 511326961540), (405, 683069803316), (406, 58097456864),
    (407, 639177540290), (408, 127850578750), (409, 255701157500), (410, 85589927240), (411, 1039721746464), (412, 519860873232),
    (414, 716718269772), (416, 589895174682), (417, 70034301450), (418, 140068602900), (421, 1269823426560), (422, 815323106754),
    (423, 360822786948), (424, 180411393474), (425, 755185975596), (426, 300685655790), (427, 240548524632), (429, 1400913157176),
    (430, 908341570530), (431, 415769983884), (432, 207884991942), (433, 839379605202), (434, 346808018556), (435, 277846053228),
    (436, 999095958), (437, 1324985410224), (438, 848544438654), (439, 372103467084), (440, 186051733542), (441, 786527194140),
    (442, 310086222570), (443, 248068978056), (445, 559653552828), (447, 183049526052), (448, 462612974994), (449, 502764943329),
    (450, 590115641391), (451, 116936345790), (452, 399664503450), (453, 616182876387)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node15_checked : check (⟨[(234, -1)], -1⟩ :: ⟨[(274, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: rows) node15 = true :=
  by decide +kernel

private def node5 : Refutation 314 :=
  .split 234 0 node6 node15

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node5_checked : check (⟨[(274, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: rows) node5 = true :=
  Bool.and_eq_true_iff.mpr ⟨node6_checked, node15_checked⟩

private def node16 : Refutation 314 :=
  (.combination [
    (0, 29404817500266), (1, 6190130556621), (3, 1824170222292), (4, 8221372964496), (5, 3704873018940), (6, 58311416508),
    (7, 22195352520), (8, 58311416508), (9, 775581362967), (12, 775581362967), (13, 771508283121), (14, 62384496354),
    (15, 50835392802), (16, 739465298979), (17, 797776715487), (18, 62384496354), (20, 713196866613), (21, 771508283121),
    (25, 677080802625), (26, 735392219133), (28, 58311416508), (32, 62384496354), (33, 62384496354), (34, 94427480496),
    (36, 36116063988), (37, 62384496354), (38, 120695912862), (39, 62384496354), (42, 9847631622), (44, 156811976850),
    (45, 98500560342), (47, 654885450105), (48, 724745970165), (50, 702550617645), (51, 760862034153), (53, 21396735174),
    (55, 654885450105), (56, 713196866613), (58, 9847631622), (60, 702550617645), (61, 760862034153), (62, 11549103552),
    (63, 21396735174), (64, 188854960992), (65, 120695912862), (67, 152738897004), (68, 94427480496), (69, 188854960992),
    (70, 130543544484), (72, 152738897004), (73, 94427480496), (75, 8193479494929), (76, 3257028669690), (78, 18488854458),
    (79, 53086867068), (80, 952120223526), (85, 18488854458), (86, 53086867068), (87, 613078355526), (88, 339041868000),
    (89, 984590566686), (92, 18488854458), (93, 2193449174439), (94, 933631369068), (96, 53086867068), (99, 2105764294761),
    (101, 880295451192), (102, 1544861867829), (103, 880544502000), (105, 2140362307371), (113, 34348961802), (114, 952120223526),
    (115, 32470343160), (116, 18488854458), (117, 18488854458), (119, 36977708916), (121, 970609077984), (123, 32470343160),
    (124, 18737905266), (125, 18737905266), (127, 71824772334), (128, 970858128792), (130, 71575721526), (131, 71575721526),
    (132, 71326670718), (133, 106173734136), (134, 3164058252423), (135, 71326670718), (136, 984590566686), (139, 984590566686),
    (141, 666445035279), (146, 1003079421144), (147, 53086867068), (148, 966101712228), (150, 1037677433754), (151, 1597948734897),
    (152, 53086867068), (153, 1563350722287), (154, 898784305650), (155, 2087275440303), (156, 32470343160), (157, 32470343160),
    (159, 1878618642), (160, 66897597885), (161, 1837342849167), (162, 13981488702), (163, 13981488702), (164, 36977708916),
    (165, 38856327558), (166, 938138734824), (169, 18737905266), (170, 18737905266), (172, 36977708916), (173, 104295115494),
    (174, 2568806863689), (177, 249050808), (178, 249050808), (182, 67317406578), (183, 952369274334), (184, 35375220438909),
    (185, 4016732621157), (186, 782986886334), (187, 6002977067559), (188, 6081782364657), (189, 92696936018748), (190, 6190130556621),
    (191, 14614566417042), (193, 233117184672), (194, 78131818429257), (195, 8330281849860), (196, 7963639375431), (197, 3331482189138),
    (198, 8664808555887), (199, 1824170222292), (200, 1368127666719), (204, 95889341023704), (205, 6256716614181), (206, 11813696230266),
    (207, 2140599818799), (208, 5956423229079), (209, 31035892320), (210, 78810282798666), (211, 6266564245803), (212, 12987325699620),
    (213, 1031989328688), (214, 5987459121399), (215, 80143828990128), (216, 8970280484112), (217, 8359666740936), (218, 3263912755704),
    (219, 80261900261907), (220, 8871762694464), (221, 8311257997509), (222, 3314871953322), (223, 3313242385488), (224, 79937973183765),
    (225, 8679589655508), (226, 8192732342505), (227, 3366080201748), (235, 560522332044), (236, 93420388674), (243, 1466569897716),
    (245, 1947429252012), (246, 568999858288), (252, 87186778062), (253, 3384569056206), (257, 1219678360812), (259, 95226097842),
    (261, 32841601488), (269, 11549103552), (272, 60780878880), (273, 70628510502), (274, 64057679652), (275, 64057679652),
    (277, 62384496354), (279, 195534970026), (280, 177855859776), (281, 15942862847), (282, 76907110878), (285, 4824023393643),
    (287, 1259817805371), (288, 5924649708358), (291, 3766248296334), (292, 560271301143), (297, 572081759817), (298, 1756850465427),
    (299, 1800808699107), (301, 1792291716885), (302, 1724974310307), (304, 53086867068), (307, 53086867068), (309, 9847631622),
    (310, 21396735174), (312, 72232127976), (313, 62384496354), (314, 83781231528), (315, 385722701784), (316, 72232127976),
    (317, 1667785558950), (319, 62384496354), (320, 1667785558950), (322, 72232127976), (323, 62384496354), (324, 1667785558950),
    (325, 62384496354), (326, 83781231528), (328, 116622833016), (329, 83781231528), (330, 11549103552), (332, 116622833016),
    (334, 72232127976), (336, 1689182294124), (337, 188854960992), (338, 9847631622), (339, 1689182294124), (340, 116622833016),
    (341, 72232127976), (342, 9847631622), (343, 1677633190572), (344, 126470464638), (347, 1689182294124), (348, 54238336662),
    (351, 862055647542), (352, 827457634932), (353, 880544502000), (357, 34348961802), (360, 966101712228), (362, 984590566686),
    (363, 1019188579296), (364, 104295115494), (365, 1037677433754), (369, 32470343160), (371, 32470343160), (374, 71326670718),
    (376, 18570391669863), (377, 9880474961179), (378, 1190558252495), (379, 10274590668885), (380, 12380261113242), (381, 3690344404558),
    (382, 6190130556621), (385, 11865664366896), (386, 7233507180603), (387, 2601349994310), (388, 1300674997155), (389, 6866864706174),
    (390, 2234707519881), (391, 1868065045452), (392, 200747573868), (393, 5472510666876), (394, 4104383000157), (395, 2736255333438),
    (396, 1368127666719), (397, 3648340444584), (398, 2280212777865), (399, 1824170222292), (401, 11813696230266), (402, 5906848115133),
    (404, 7532496592668), (406, 7697579434884), (407, 1790731319751), (408, 3581462639502), (409, 1605945662919), (410, 44076552922923),
    (411, 32121216551991), (412, 20165880181059), (413, 9242533138815), (415, 38841978005808), (416, 26886641634876), (417, 33607403088693),
    (419, 25202231911839), (420, 13855190429520), (421, 8759436444288), (422, 3663682459056), (423, 1831841229528), (424, 8148822701112),
    (425, 3053068715880), (426, 2442454972704), (428, 13355800270104), (429, 8359414225917), (430, 3363028181730), (431, 1681514090865),
    (432, 7798909528962), (433, 2802523484775), (434, 2242018787820), (436, 12574448159532), (437, 7747796018775), (438, 2921143878018),
    (439, 1460571939009), (440, 7260938705772), (441, 2434286565015), (442, 1947429252012), (444, 1748297226510), (446, 5474695461984),
    (447, 4208442023316), (448, 5317582970877), (449, 6801879345258), (450, 1083669946683), (451, 4144165614582), (452, 6914691442974)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node16_checked : check (⟨[(274, -1)], -1⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: rows) node16 = true :=
  by decide +kernel

private def node4 : Refutation 314 :=
  .split 274 0 node5 node16

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node4_checked : check (⟨[(235, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: rows) node4 = true :=
  Bool.and_eq_true_iff.mpr ⟨node5_checked, node16_checked⟩

private def node17 : Refutation 314 :=
  (.combination [
    (0, 2283441462), (1, 47880160), (2, 36932976), (3, 151544052), (4, 63657180), (8, 14647812),
    (11, 14647812), (12, 14647812), (14, 588156), (15, 14647812), (16, 14647812), (19, 14647812),
    (20, 14647812), (22, 920244), (23, 1135260), (24, 13512552), (25, 14647812), (31, 920244),
    (32, 1135260), (33, 1135260), (37, 920244), (38, 920244), (40, 215016), (42, 215016),
    (43, 1135260), (44, 1135260), (46, 13512552), (47, 14059656), (49, 14647812), (50, 14647812),
    (51, 588156), (52, 1135260), (54, 13512552), (55, 13512552), (59, 14647812), (60, 14647812),
    (61, 1135260), (62, 1135260), (63, 1135260), (64, 1135260), (66, 1135260), (67, 1135260),
    (68, 1135260), (69, 1135260), (71, 1135260), (72, 1135260), (74, 145867752), (75, 56999436),
    (78, 1155660), (79, 21198660), (85, 1155660), (86, 16852236), (87, 4346424), (88, 21198660),
    (92, 40832538), (93, 21198660), (95, 1155660), (98, 38521218), (100, 18887340), (101, 21198660),
    (102, 20043000), (104, 39676878), (113, 21198660), (120, 21198660), (123, 1155660), (124, 1155660),
    (126, 2311320), (127, 22354320), (129, 1155660), (130, 1155660), (132, 2311320), (133, 62031198),
    (135, 21198660), (138, 21198660), (140, 2311320), (145, 21198660), (146, 1155660), (147, 21198660),
    (149, 22354320), (150, 22354320), (151, 1155660), (152, 21198660), (153, 18887340), (154, 38521218),
    (160, 42397320), (165, 21198660), (168, 1155660), (169, 1155660), (172, 2311320), (173, 44708640),
    (176, 1155660), (177, 1155660), (181, 2311320), (182, 22354320), (183, 630955884), (184, 52759704),
    (185, 27420456), (186, 107600616), (187, 107600616), (188, 1534591836), (189, 269001540), (190, 264898386),
    (192, 3190764), (193, 1418085396), (194, 154949832), (195, 145867752), (196, 59310756), (197, 178102404),
    (198, 36932976), (199, 25028964), (201, 60466416), (203, 1702563972), (204, 111006396), (205, 211775052),
    (206, 35800776), (207, 107600616), (209, 1709090716), (210, 117170392), (211, 212930712), (212, 34645116),
    (213, 107600616), (214, 1380694644), (215, 151388808), (216, 142306728), (217, 57530244), (218, 1418085396),
    (219, 154949832), (220, 145867752), (221, 59310756), (223, 1411151436), (224, 154949832), (225, 142400772),
    (226, 58444011), (237, 36328320), (239, 38061810), (240, 12398355), (241, 479150712), (245, 79858452),
    (249, 1780512), (250, 58685904), (256, 27420456), (261, 52665048), (262, 53800308), (264, 1135260),
    (265, 1780512), (268, 547104), (273, 1037952), (274, 1037952), (275, 2022405), (279, 2075904),
    (282, 2942649), (283, 2075904), (285, 4051032), (286, 19633878), (290, 70117476), (292, 71820240),
    (294, 6163996), (296, 1982064), (297, 29402520), (298, 27091200), (300, 29402520), (301, 27091200),
    (303, 1155660), (306, 1155660), (311, 1135260), (312, 1135260), (313, 1135260), (314, 1875168),
    (315, 1135260), (316, 30430884), (318, 920244), (319, 30215868), (321, 215016), (322, 1135260),
    (323, 30430884), (325, 1135260), (327, 1135260), (328, 1135260), (329, 547104), (331, 1135260),
    (335, 29842728), (336, 1135260), (338, 30430884), (339, 1135260), (342, 29295624), (343, 215016),
    (346, 30430884), (350, 20043000), (351, 18887340), (352, 20043000), (359, 21198660), (361, 21198660),
    (362, 22354320), (363, 2311320), (364, 22354320), (375, 1000691910), (376, 735793524), (377, 470895138),
    (378, 205996752), (379, 731690370), (380, 466791984), (381, 462688830), (382, 193687290), (384, 227606472),
    (385, 141049476), (386, 54492480), (387, 27246240), (388, 131967396), (389, 45410400), (390, 36328320),
    (392, 100115856), (393, 75086892), (394, 50057928), (395, 25028964), (396, 64963392), (397, 39934428),
    (398, 29810928), (400, 211713600), (401, 105856800), (403, 140296404), (404, 122904), (405, 136507980),
    (406, 30651180), (407, 61302360), (408, 21897516), (409, 212930712), (410, 106465356), (412, 143640480),
    (414, 130405436), (415, 23940080), (416, 47880160), (419, 224045448), (420, 139268964), (421, 54492480),
    (422, 27246240), (423, 130186884), (424, 45410400), (425, 36328320), (427, 227606472), (428, 141049476),
    (429, 54492480), (430, 27246240), (431, 131967396), (432, 45410400), (433, 36328320), (435, 218939022),
    (436, 134982261), (437, 51025500), (438, 25512750), (439, 124455606), (440, 40498845), (441, 29972190),
    (443, 94483416), (444, 3113856), (445, 34017000), (446, 76318032), (447, 100298334), (448, 120341334),
    (449, 21744156), (450, 80664456), (451, 120341334)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node17_checked : check (⟨[(235, -1)], -1⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: rows) node17 = true :=
  by decide +kernel

private def node3 : Refutation 314 :=
  .split 235 0 node4 node17

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node3_checked : check (⟨[(275, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: rows) node3 = true :=
  Bool.and_eq_true_iff.mpr ⟨node4_checked, node17_checked⟩

private def node18 : Refutation 314 :=
  (.combination [
    (0, 55319327), (1, 868536), (2, 3993240), (3, 1597296), (7, 399324), (10, 399324),
    (11, 399324), (14, 399324), (15, 399324), (18, 399324), (19, 399324), (23, 399324),
    (24, 399324), (45, 399324), (46, 399324), (48, 399324), (49, 399324), (53, 399324),
    (54, 399324), (58, 399324), (59, 399324), (73, 3783594), (74, 1537392), (77, 19968),
    (78, 453398), (84, 19968), (85, 433430), (86, 19968), (87, 453398), (91, 555558),
    (92, 453398), (94, 19968), (97, 515622), (99, 413462), (100, 860210), (101, 433430),
    (103, 535590), (112, 453398), (119, 453398), (122, 19968), (123, 19968), (125, 39936),
    (126, 473366), (128, 19968), (129, 19968), (131, 39936), (132, 1008956), (134, 453398),
    (137, 453398), (139, 446748), (144, 453398), (145, 19968), (146, 453398), (148, 473366),
    (149, 880178), (150, 19968), (151, 860210), (152, 413462), (153, 515622), (158, 152238),
    (159, 754558), (164, 453398), (167, 19968), (168, 19968), (171, 39936), (172, 1353544),
    (175, 19968), (176, 19968), (179, 32976), (180, 6960), (181, 473366), (182, 16372284),
    (183, 1197972), (184, 798648), (185, 2795268), (186, 2795268), (187, 42933762), (188, 2795268),
    (189, 5390364), (190, 939578), (192, 36373338), (193, 3923352), (194, 3713706), (195, 1542384),
    (196, 4177962), (197, 868536), (198, 598986), (202, 44724288), (203, 2795268), (204, 5590536),
    (205, 931756), (206, 2795268), (208, 39766389), (209, 6612567), (210, 6424128), (211, 250402),
    (212, 2795268), (213, 37898304), (214, 4023192), (215, 3935832), (216, 1577328), (217, 36832362),
    (218, 4015224), (219, 3783594), (220, 1544352), (221, 1597296), (222, 37152234), (223, 3993240),
    (224, 3756666), (225, 1578840), (235, 12758364), (239, 2126394), (241, 838584), (243, 835560),
    (244, 279024), (250, 34944), (251, 1562352), (255, 798648), (264, 34944), (268, 1272433),
    (269, 1272433), (270, 9984), (271, 9984), (272, 26472), (273, 26472), (274, 18456),
    (277, 34944), (278, 19968), (279, 176706), (280, 18456), (285, 102160), (286, 1678984),
    (289, 1863512), (290, 406812), (295, 5830), (296, 804478), (297, 764542), (299, 804478),
    (300, 764542), (302, 19968), (305, 19968), (315, 798648), (318, 798648), (322, 798648),
    (334, 798648), (337, 798648), (341, 798648), (345, 798648), (349, 433430), (350, 413462),
    (351, 433430), (358, 453398), (360, 453398), (361, 473366), (362, 39936), (363, 473366),
    (373, 64040), (374, 5543604), (375, 2771802), (377, 3204728), (378, 3687914), (379, 916112),
    (380, 1832224), (381, 916112), (383, 5600520), (384, 3429198), (385, 1257876), (386, 628938),
    (387, 3219552), (388, 1048230), (389, 838584), (391, 2395944), (392, 1796958), (393, 1197972),
    (394, 598986), (395, 1562352), (396, 963366), (397, 728760), (399, 5590536), (400, 2795268),
    (402, 3727024), (404, 3727024), (405, 931756), (406, 1863512), (407, 931756), (408, 22973664),
    (409, 16799938), (410, 10626212), (411, 4702888), (413, 16611499), (414, 10437773), (415, 10249334),
    (416, 4137571), (418, 6279360), (419, 3920856), (420, 1562352), (421, 781176), (422, 3833496),
    (423, 1474992), (424, 1387632), (425, 519096), (426, 5868264), (427, 3629022), (428, 1389780),
    (429, 694890), (430, 3397392), (431, 1158150), (432, 926520), (434, 5553624), (435, 3375798),
    (436, 1197972), (437, 598986), (438, 3157680), (439, 979854), (440, 761736), (442, 798648),
    (443, 57432), (444, 2395944), (445, 1875154), (446, 1997282), (447, 2837524), (448, 589002),
    (449, 1895122), (450, 2837524)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node18_checked : check (⟨[(275, -1)], -1⟩ :: ⟨[(255, 1)], 0⟩ :: rows) node18 = true :=
  by decide +kernel

private def node2 : Refutation 314 :=
  .split 275 0 node3 node18

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node2_checked : check (⟨[(255, 1)], 0⟩ :: rows) node2 = true :=
  Bool.and_eq_true_iff.mpr ⟨node3_checked, node18_checked⟩

private def node19 : Refutation 314 :=
  (.combination [
    (0, 10890), (1, 360), (2, 360), (16, 105), (24, 120), (28, 105),
    (30, 120), (31, 120), (33, 105), (35, 120), (41, 120), (42, 120),
    (43, 8), (46, 112), (50, 120), (56, 120), (60, 120), (61, 120),
    (62, 120), (64, 120), (65, 120), (66, 120), (67, 120), (69, 120),
    (70, 120), (72, 720), (73, 120), (181, 2160), (182, 360), (184, 360),
    (185, 360), (186, 5760), (187, 360), (188, 720), (189, 120), (190, 360),
    (191, 5640), (192, 720), (193, 720), (194, 120), (195, 5400), (196, 720),
    (197, 720), (198, 120), (199, 120), (201, 6088), (202, 496), (203, 768),
    (204, 120), (205, 360), (207, 5760), (208, 360), (209, 720), (210, 120),
    (211, 360), (212, 5400), (213, 720), (214, 720), (215, 120), (216, 5400),
    (217, 720), (218, 720), (219, 120), (220, 120), (221, 5400), (222, 720),
    (223, 720), (224, 120), (236, 3600), (238, 600), (241, 3450), (243, 575),
    (262, 15), (264, 120), (266, 8), (277, 25), (285, 240), (286, 80),
    (288, 224), (290, 240), (293, 48), (294, 240), (295, 240), (296, 240),
    (297, 240), (298, 240), (299, 240), (313, 120), (314, 120), (316, 120),
    (317, 120), (319, 120), (320, 15), (321, 120), (323, 8), (324, 8),
    (325, 8), (333, 120), (334, 120), (336, 120), (337, 15), (340, 120),
    (341, 120), (344, 120), (372, 360), (373, 720), (374, 360), (376, 480),
    (377, 480), (378, 120), (379, 240), (380, 120), (382, 1680), (383, 1160),
    (384, 640), (385, 480), (386, 1080), (387, 560), (388, 480), (390, 2160),
    (391, 1560), (392, 960), (393, 480), (394, 1560), (395, 960), (396, 960),
    (397, 480), (398, 1008), (399, 584), (400, 160), (401, 528), (403, 632),
    (404, 208), (405, 256), (407, 720), (408, 360), (410, 480), (412, 480),
    (413, 120), (414, 240), (415, 120), (417, 2160), (418, 1560), (419, 960),
    (420, 480), (421, 1560), (422, 960), (423, 960), (424, 480), (425, 2160),
    (426, 1560), (427, 960), (428, 480), (429, 1560), (430, 960), (431, 960),
    (432, 480), (433, 2160), (434, 1560), (435, 960), (436, 480), (437, 1560),
    (438, 960), (439, 960), (440, 480), (441, 600), (443, 600), (444, 360),
    (445, 360), (446, 360), (447, 360), (448, 360), (449, 360)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node19_checked : check (⟨[(255, -1)], -1⟩ :: rows) node19 = true :=
  by decide +kernel

private def certificate : Refutation 314 :=
  .split 255 0 node2 node19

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
  | false => {0, 1, 2, 4, 9, 11}
  | true => {7, 14}

private def exposures : List (Bool × Q9MonochromaticProfiles.Mask) := [(false, 0), (false, 1), (false, 2), (false, 4), (false, 9), (false, 11), (true, 14), (true, 7)]

private def columns : Vector Q9ProfileRows.Variable 314 :=
  ⟨profileColumns layout exposures, by decide +kernel⟩

private def specs : List Spec := [
  .chosenSum false true,
  .oppositeSum false true,
  .freeSum false true,
  .edgeSum false 0 true,
  .edgeSum false 1 true,
  .edgeSum false 2 false,
  .edgeSum false 3 true,
  .edgeSum false 3 false,
  .chosenDegree false 0 false,
  .oppositeDegree false 0 true,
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
  .oppositeDegree false 5 true,
  .oppositeDegree false 5 false,
  .edgeTarget false 5 1,
  .chosenDegree false 6 true,
  .oppositeDegree false 6 false,
  .edgeSource false 6 0,
  .edgeTarget false 6 0,
  .edgeSource false 6 3,
  .edgeTarget false 6 3,
  .chosenDegree false 7 true,
  .oppositeDegree false 7 false,
  .chosenDegree false 8 true,
  .chosenDegree false 8 false,
  .oppositeDegree false 8 true,
  .edgeSource false 8 2,
  .chosenDegree false 9 false,
  .oppositeDegree false 9 true,
  .edgeTarget false 9 0,
  .edgeTarget false 9 2,
  .chosenDegree false 10 true,
  .chosenDegree false 10 false,
  .oppositeDegree false 10 true,
  .oppositeDegree false 10 false,
  .edgeSource false 10 2,
  .edgeTarget false 10 2,
  .chosenDegree false 11 false,
  .oppositeDegree false 11 true,
  .edgeTarget false 11 0,
  .edgeTarget false 11 2,
  .chosenDegree false 12 true,
  .oppositeDegree false 12 false,
  .edgeTarget false 12 1,
  .chosenDegree false 13 true,
  .oppositeDegree false 13 false,
  .chosenDegree false 14 true,
  .oppositeDegree false 14 false,
  .edgeSource false 14 1,
  .chosenDegree false 15 true,
  .oppositeDegree false 15 false,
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
  .edgeTarget true 0 1,
  .edgeSource true 0 2,
  .edgeTarget true 0 2,
  .edgeSource true 0 3,
  .chosenDegree true 1 false,
  .oppositeDegree true 1 true,
  .edgeTarget true 1 0,
  .edgeSource true 1 1,
  .edgeSource true 1 2,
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
  .oppositeDegree true 3 false,
  .edgeTarget true 3 0,
  .edgeTarget true 3 1,
  .edgeTarget true 3 3,
  .chosenDegree true 4 true,
  .chosenDegree true 4 false,
  .oppositeDegree true 4 true,
  .edgeSource true 4 0,
  .edgeSource true 4 1,
  .edgeTarget true 4 2,
  .edgeSource true 4 3,
  .chosenDegree true 5 false,
  .oppositeDegree true 5 true,
  .oppositeDegree true 5 false,
  .edgeTarget true 5 0,
  .edgeSource true 5 1,
  .edgeTarget true 5 2,
  .edgeSource true 5 3,
  .edgeTarget true 5 3,
  .chosenDegree true 6 false,
  .oppositeDegree true 6 true,
  .oppositeDegree true 6 false,
  .edgeTarget true 6 1,
  .edgeTarget true 6 2,
  .edgeSource true 6 3,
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
  .edgeTarget true 8 0,
  .edgeSource true 8 1,
  .edgeSource true 8 2,
  .edgeTarget true 8 3,
  .chosenDegree true 9 false,
  .oppositeDegree true 9 true,
  .edgeSource true 9 0,
  .edgeTarget true 9 1,
  .edgeSource true 9 2,
  .edgeTarget true 9 3,
  .chosenDegree true 10 true,
  .oppositeDegree true 10 false,
  .chosenDegree true 11 true,
  .edgeSource true 11 0,
  .edgeSource true 11 2,
  .edgeSource true 11 3,
  .chosenDegree true 12 true,
  .oppositeDegree true 12 false,
  .edgeTarget true 12 0,
  .edgeSource true 12 1,
  .edgeSource true 12 2,
  .edgeTarget true 12 2,
  .chosenDegree true 13 true,
  .oppositeDegree true 13 false,
  .edgeSource true 13 0,
  .edgeSource true 13 1,
  .edgeTarget true 13 2,
  .edgeSource true 13 3,
  .chosenDegree true 14 true,
  .chosenDegree true 14 false,
  .oppositeDegree true 14 true,
  .oppositeDegree true 14 false,
  .edgeTarget true 14 0,
  .edgeTarget true 14 1,
  .edgeTarget true 14 2,
  .edgeTarget true 14 3,
  .chosenDegree true 15 true,
  .chosenDegree true 15 false,
  .oppositeDegree true 15 true,
  .oppositeDegree true 15 false,
  .edgeSource true 15 0,
  .edgeSource true 15 1,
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
  .totalCap 11,
  .mixedOneHot 12 false,
  .mixedChosen false 12 false,
  .mixedChosen true 12 false,
  .mixedOpposite 12,
  .mixedOneHot 13 false,
  .mixedChosen false 13 false,
  .mixedChosen true 13 false,
  .mixedOpposite 13,
  .totalCap 14,
  .mixedOneHot 15 false,
  .mixedChosen false 15 false,
  .mixedChosen true 15 false,
  .mixedOpposite 15,
  .exposureLink false 1 1,
  .exposureCap false 1,
  .exposureLink false 2 3,
  .exposureCap false 2,
  .exposureLink false 4 1,
  .exposureCap false 4,
  .exposureLink false 11 0,
  .exposureLink false 11 3,
  .exposureCap false 11,
  .exposureLink true 14 2,
  .exposureLink true 14 1,
  .exposureLink true 14 3,
  .exposureLink true 14 0,
  .exposureCap true 14,
  .exposureLink true 7 2,
  .exposureLink true 7 1,
  .exposureLink true 7 0,
  .exposureLink true 7 3,
  .exposureCap true 7,
  .midpointBank 11 14 10 0 2,
  .midpointJoint 1 7 5 2 1,
  .midpointJoint 2 7 6 2 0,
  .midpointJoint 4 14 12 3 1,
  .midpointJoint 4 14 6 1 3,
  .midpointJoint 4 7 5 0 1,
  .midpointJoint 4 7 6 1 0,
  .midpointJoint 11 14 15 2 0,
  .midpointJoint 11 7 15 2 3,
  .edgeOverlap false 0 0,
  .edgeOverlap false 4 2,
  .edgeOverlap false 9 1,
  .edgeOverlap false 9 3,
  .crossOpposite false 11 0,
  .edgeOverlap false 11 3,
  .mixedFree false 3,
  .mixedFiveOpposite false 3,
  .mixedFree false 5,
  .mixedFiveOpposite false 5,
  .receiver false 6,
  .mixedFiveOpposite false 6,
  .mixedFree false 8,
  .mixedFiveOpposite false 8,
  .mixedFree false 10,
  .mixedFiveOpposite false 10,
  .mixedFree false 12,
  .mixedFiveOpposite false 12,
  .mixedFree false 13,
  .mixedFiveOpposite false 13,
  .receiver false 15,
  .exposedFree false 0 3,
  .exposedFree false 9 0,
  .crossOpposite true 7 0,
  .crossOpposite true 7 1,
  .crossOpposite true 7 2,
  .crossOpposite true 7 3,
  .crossOpposite true 14 0,
  .crossOpposite true 14 1,
  .crossOpposite true 14 2,
  .crossOpposite true 14 3,
  .mixedFree true 3,
  .receiver true 3,
  .receiver true 5,
  .receiver true 6,
  .receiver true 8,
  .mixedFree true 10,
  .receiver true 10,
  .receiver true 13,
  .chosenLowerMixed false 10,
  .chosenLowerMixed true 8,
  .nonneg (.opposite true 0),
  .nonneg (.opposite true 1),
  .nonneg (.opposite true 2),
  .nonneg (.opposite true 4),
  .nonneg (.opposite true 9),
  .nonneg (.opposite true 11),
  .nonneg (.free true 1),
  .nonneg (.free true 2),
  .nonneg (.free true 4),
  .nonneg (.free true 9),
  .nonneg (.free true 11),
  .nonneg (.free true 13),
  .nonneg (.edge false 1 0),
  .nonneg (.edge false 1 3),
  .nonneg (.edge false 2 1),
  .nonneg (.edge false 3 0),
  .nonneg (.edge false 3 1),
  .nonneg (.edge false 3 3),
  .nonneg (.edge false 4 2),
  .nonneg (.edge false 5 0),
  .nonneg (.edge false 5 2),
  .nonneg (.edge false 6 0),
  .nonneg (.edge false 6 1),
  .nonneg (.edge false 6 2),
  .nonneg (.edge false 6 3),
  .nonneg (.edge false 7 0),
  .nonneg (.edge false 7 1),
  .nonneg (.edge false 7 2),
  .nonneg (.edge false 7 3),
  .nonneg (.edge false 8 0),
  .nonneg (.edge false 8 1),
  .nonneg (.edge false 8 3),
  .nonneg (.edge false 10 0),
  .nonneg (.edge false 10 1),
  .nonneg (.edge false 10 2),
  .nonneg (.edge false 10 3),
  .nonneg (.edge false 11 1),
  .nonneg (.edge false 12 0),
  .nonneg (.edge false 12 1),
  .nonneg (.edge false 12 2),
  .nonneg (.edge false 12 3),
  .nonneg (.edge false 13 0),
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
  .nonneg (.edge true 2 1),
  .nonneg (.edge true 2 2),
  .nonneg (.edge true 3 0),
  .nonneg (.edge true 3 1),
  .nonneg (.edge true 3 3),
  .nonneg (.edge true 4 0),
  .nonneg (.edge true 4 2),
  .nonneg (.edge true 5 2),
  .nonneg (.edge true 6 0),
  .nonneg (.edge true 6 2),
  .nonneg (.edge true 6 3),
  .nonneg (.edge true 8 0),
  .nonneg (.edge true 8 2),
  .nonneg (.edge true 8 3),
  .nonneg (.edge true 10 0),
  .nonneg (.edge true 10 2),
  .nonneg (.edge true 10 3),
  .nonneg (.edge true 11 1),
  .nonneg (.edge true 11 2),
  .nonneg (.edge true 12 1),
  .nonneg (.edge true 12 3),
  .nonneg (.edge true 13 2),
  .nonneg (.edge true 13 3),
  .nonneg (.edge true 15 0),
  .nonneg (.edge true 15 2),
  .nonneg (.edge true 15 3),
  .directionLower true,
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
  .nonneg (.mix 10 1 1),
  .nonneg (.mix 10 1 2),
  .nonneg (.mix 10 1 3),
  .nonneg (.mix 10 1 4),
  .nonneg (.mix 10 1 5),
  .nonneg (.mix 10 2 1),
  .nonneg (.mix 10 2 2),
  .nonneg (.mix 10 3 1),
  .nonneg (.mix 10 4 1),
  .nonneg (.mix 10 5 1),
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
  .nonneg (.mix 15 1 1),
  .nonneg (.mix 15 1 2),
  .nonneg (.mix 15 1 3),
  .nonneg (.mix 15 1 4),
  .nonneg (.mix 15 2 1),
  .nonneg (.mix 15 2 2),
  .nonneg (.mix 15 3 1),
  .nonneg (.mix 15 4 1),
  .chosenZero false 7,
  .chosenUpperMixed false 13,
  .chosenZero false 14,
  .chosenZero true 0,
  .chosenZero true 1,
  .chosenZero true 2,
  .chosenZero true 4,
  .chosenZero true 9,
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

end Q9DisconnectedEightReplay30
