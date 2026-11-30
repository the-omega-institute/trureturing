/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9DisconnectedEightReplay42
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact integer refutation for a disconnected eight-pure representative. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9IntegerProfileReplay
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9DisconnectedRowCatalogue

-- Generated from disconnected-exact.jsonl line 42 by generate.py.
-- Pure false masks [0, 1, 2, 4, 9, 11, 13] and pure true masks [14].
-- Row comments name the source and its explicit colour, mask and axis arguments.
-- Lean checks the annotations against the exact sparse rows and layout.

/-! Verified row and integer certificates for a transverse orbit representative. -/

set_option autoImplicit false

namespace Q9DisconnectedEightReplay42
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
  -- 6 matrix[6] lower · Q9ProfileRows.edge_sum(false, 3) [equality, right ≤ left]
  ⟨[(99, -1), (103, -1), (107, -1), (111, -1), (115, -1), (119, -1), (123, -1), (127, -1), (131, -1), (135, -1), (139, -1), (143, -1), (147, -1), (151, -1), (155, -1), (159, -1), (224, 1)], 0⟩,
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
  -- 12 matrix[43] lower · Q9ProfileRows.chosen_degree(false, 2) [equality, right ≤ left]
  ⟨[(2, -3), (66, 1), (104, 1), (105, 1), (106, 1), (107, 1)], 0⟩,
  -- 13 matrix[43] upper · Q9ProfileRows.chosen_degree(false, 2) [equality, left ≤ right]
  ⟨[(2, 3), (66, -1), (104, -1), (105, -1), (106, -1), (107, -1)], 0⟩,
  -- 14 matrix[44] lower · Q9ProfileRows.opposite_degree(false, 2) [equality, right ≤ left]
  ⟨[(34, -3), (66, 1), (97, 1), (108, 1), (122, 1), (139, 1)], 0⟩,
  -- 15 matrix[44] upper · Q9ProfileRows.opposite_degree(false, 2) [equality, left ≤ right]
  ⟨[(34, 3), (66, -1), (97, -1), (108, -1), (122, -1), (139, -1)], 0⟩,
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
  -- 23 matrix[79] lower · Q9ProfileRows.chosen_degree(false, 4) [equality, right ≤ left]
  ⟨[(4, -3), (68, 1), (112, 1), (113, 1), (114, 1), (115, 1)], 0⟩,
  -- 24 matrix[79] upper · Q9ProfileRows.chosen_degree(false, 4) [equality, left ≤ right]
  ⟨[(4, 3), (68, -1), (112, -1), (113, -1), (114, -1), (115, -1)], 0⟩,
  -- 25 matrix[80] lower · Q9ProfileRows.opposite_degree(false, 4) [equality, right ≤ left]
  ⟨[(36, -3), (68, 1), (98, 1), (116, 1), (121, 1), (147, 1)], 0⟩,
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
  -- 32 matrix[103] upper · Q9ProfileRows.edge_source(false, 5, 1)
  ⟨[(5, -1), (117, 1)], 0⟩,
  -- 33 matrix[115] lower · Q9ProfileRows.chosen_degree(false, 6) [equality, right ≤ left]
  ⟨[(6, -3), (70, 1), (120, 1), (121, 1), (122, 1), (123, 1)], 0⟩,
  -- 34 matrix[116] upper · Q9ProfileRows.opposite_degree(false, 6) [equality, left ≤ right]
  ⟨[(38, 3), (70, -1), (106, -1), (113, -1), (124, -1), (155, -1)], 0⟩,
  -- 35 matrix[133] lower · Q9ProfileRows.chosen_degree(false, 7) [equality, right ≤ left]
  ⟨[(7, -3), (71, 1), (124, 1), (125, 1), (126, 1), (127, 1)], 0⟩,
  -- 36 matrix[134] upper · Q9ProfileRows.opposite_degree(false, 7) [equality, left ≤ right]
  ⟨[(39, 3), (71, -1), (110, -1), (117, -1), (120, -1), (159, -1)], 0⟩,
  -- 37 matrix[151] upper · Q9ProfileRows.chosen_degree(false, 8) [equality, left ≤ right]
  ⟨[(8, 3), (72, -1), (128, -1), (129, -1), (130, -1), (131, -1)], 0⟩,
  -- 38 matrix[152] lower · Q9ProfileRows.opposite_degree(false, 8) [equality, right ≤ left]
  ⟨[(40, -3), (72, 1), (99, 1), (132, 1), (137, 1), (146, 1)], 0⟩,
  -- 39 matrix[169] upper · Q9ProfileRows.chosen_degree(false, 9) [equality, left ≤ right]
  ⟨[(9, 3), (73, -1), (132, -1), (133, -1), (134, -1), (135, -1)], 0⟩,
  -- 40 matrix[170] lower · Q9ProfileRows.opposite_degree(false, 9) [equality, right ≤ left]
  ⟨[(41, -3), (73, 1), (103, 1), (128, 1), (141, 1), (150, 1)], 0⟩,
  -- 41 matrix[172] upper · Q9ProfileRows.edge_target(false, 9, 0)
  ⟨[(40, -1), (132, 1)], 0⟩,
  -- 42 matrix[187] lower · Q9ProfileRows.chosen_degree(false, 10) [equality, right ≤ left]
  ⟨[(10, -3), (74, 1), (136, 1), (137, 1), (138, 1), (139, 1)], 0⟩,
  -- 43 matrix[187] upper · Q9ProfileRows.chosen_degree(false, 10) [equality, left ≤ right]
  ⟨[(10, 3), (74, -1), (136, -1), (137, -1), (138, -1), (139, -1)], 0⟩,
  -- 44 matrix[188] lower · Q9ProfileRows.opposite_degree(false, 10) [equality, right ≤ left]
  ⟨[(42, -3), (74, 1), (107, 1), (129, 1), (140, 1), (154, 1)], 0⟩,
  -- 45 matrix[188] upper · Q9ProfileRows.opposite_degree(false, 10) [equality, left ≤ right]
  ⟨[(42, 3), (74, -1), (107, -1), (129, -1), (140, -1), (154, -1)], 0⟩,
  -- 46 matrix[198] upper · Q9ProfileRows.edge_target(false, 10, 2)
  ⟨[(46, -1), (138, 1)], 0⟩,
  -- 47 matrix[205] lower · Q9ProfileRows.chosen_degree(false, 11) [equality, right ≤ left]
  ⟨[(11, -3), (75, 1), (140, 1), (141, 1), (142, 1), (143, 1)], 0⟩,
  -- 48 matrix[205] upper · Q9ProfileRows.chosen_degree(false, 11) [equality, left ≤ right]
  ⟨[(11, 3), (75, -1), (140, -1), (141, -1), (142, -1), (143, -1)], 0⟩,
  -- 49 matrix[206] lower · Q9ProfileRows.opposite_degree(false, 11) [equality, right ≤ left]
  ⟨[(43, -3), (75, 1), (111, 1), (133, 1), (136, 1), (158, 1)], 0⟩,
  -- 50 matrix[206] upper · Q9ProfileRows.opposite_degree(false, 11) [equality, left ≤ right]
  ⟨[(43, 3), (75, -1), (111, -1), (133, -1), (136, -1), (158, -1)], 0⟩,
  -- 51 matrix[208] upper · Q9ProfileRows.edge_target(false, 11, 0)
  ⟨[(42, -1), (140, 1)], 0⟩,
  -- 52 matrix[216] upper · Q9ProfileRows.edge_target(false, 11, 2)
  ⟨[(47, -1), (142, 1)], 0⟩,
  -- 53 matrix[223] lower · Q9ProfileRows.chosen_degree(false, 12) [equality, right ≤ left]
  ⟨[(12, -3), (76, 1), (144, 1), (145, 1), (146, 1), (147, 1)], 0⟩,
  -- 54 matrix[223] upper · Q9ProfileRows.chosen_degree(false, 12) [equality, left ≤ right]
  ⟨[(12, 3), (76, -1), (144, -1), (145, -1), (146, -1), (147, -1)], 0⟩,
  -- 55 matrix[224] lower · Q9ProfileRows.opposite_degree(false, 12) [equality, right ≤ left]
  ⟨[(44, -3), (76, 1), (115, 1), (130, 1), (148, 1), (153, 1)], 0⟩,
  -- 56 matrix[224] upper · Q9ProfileRows.opposite_degree(false, 12) [equality, left ≤ right]
  ⟨[(44, 3), (76, -1), (115, -1), (130, -1), (148, -1), (153, -1)], 0⟩,
  -- 57 matrix[230] upper · Q9ProfileRows.edge_target(false, 12, 1)
  ⟨[(46, -1), (145, 1)], 0⟩,
  -- 58 matrix[241] lower · Q9ProfileRows.chosen_degree(false, 13) [equality, right ≤ left]
  ⟨[(13, -3), (77, 1), (148, 1), (149, 1), (150, 1), (151, 1)], 0⟩,
  -- 59 matrix[241] upper · Q9ProfileRows.chosen_degree(false, 13) [equality, left ≤ right]
  ⟨[(13, 3), (77, -1), (148, -1), (149, -1), (150, -1), (151, -1)], 0⟩,
  -- 60 matrix[242] lower · Q9ProfileRows.opposite_degree(false, 13) [equality, right ≤ left]
  ⟨[(45, -3), (77, 1), (119, 1), (134, 1), (144, 1), (157, 1)], 0⟩,
  -- 61 matrix[244] upper · Q9ProfileRows.edge_target(false, 13, 0)
  ⟨[(44, -1), (148, 1)], 0⟩,
  -- 62 matrix[248] upper · Q9ProfileRows.edge_target(false, 13, 1)
  ⟨[(47, -1), (149, 1)], 0⟩,
  -- 63 matrix[259] lower · Q9ProfileRows.chosen_degree(false, 14) [equality, right ≤ left]
  ⟨[(14, -3), (78, 1), (152, 1), (153, 1), (154, 1), (155, 1)], 0⟩,
  -- 64 matrix[260] upper · Q9ProfileRows.opposite_degree(false, 14) [equality, left ≤ right]
  ⟨[(46, 3), (78, -1), (123, -1), (138, -1), (145, -1), (156, -1)], 0⟩,
  -- 65 matrix[261] upper · Q9ProfileRows.edge_source(false, 14, 0)
  ⟨[(14, -1), (152, 1)], 0⟩,
  -- 66 matrix[273] upper · Q9ProfileRows.edge_source(false, 14, 3)
  ⟨[(14, -1), (155, 1)], 0⟩,
  -- 67 matrix[277] lower · Q9ProfileRows.chosen_degree(false, 15) [equality, right ≤ left]
  ⟨[(15, -3), (79, 1), (156, 1), (157, 1), (158, 1), (159, 1)], 0⟩,
  -- 68 matrix[278] upper · Q9ProfileRows.opposite_degree(false, 15) [equality, left ≤ right]
  ⟨[(47, 3), (79, -1), (127, -1), (142, -1), (149, -1), (152, -1)], 0⟩,
  -- 69 matrix[295] lower · Q9ProfileRows.chosen_sum(true) [equality, right ≤ left]
  ⟨[(16, -1), (17, -1), (18, -1), (19, -1), (20, -1), (21, -1), (22, -1), (23, -1), (24, -1), (25, -1), (26, -1), (27, -1), (28, -1), (29, -1), (30, -1), (31, -1), (225, 3)], 0⟩,
  -- 70 matrix[296] lower · Q9ProfileRows.opposite_sum(true) [equality, right ≤ left]
  ⟨[(48, -1), (49, -1), (50, -1), (51, -1), (52, -1), (53, -1), (54, -1), (55, -1), (56, -1), (57, -1), (58, -1), (59, -1), (60, -1), (61, -1), (62, -1), (63, -1), (225, 3)], 0⟩,
  -- 71 matrix[297] upper · Q9ProfileRows.free_sum(true) [equality, left ≤ right]
  ⟨[(80, 1), (81, 1), (82, 1), (83, 1), (84, 1), (85, 1), (86, 1), (87, 1), (88, 1), (89, 1), (90, 1), (91, 1), (92, 1), (93, 1), (94, 1), (95, 1), (225, -5)], 0⟩,
  -- 72 matrix[298] lower · Q9ProfileRows.edge_sum(true, 0) [equality, right ≤ left]
  ⟨[(160, -1), (164, -1), (168, -1), (172, -1), (176, -1), (180, -1), (184, -1), (188, -1), (192, -1), (196, -1), (200, -1), (204, -1), (208, -1), (212, -1), (216, -1), (220, -1), (225, 1)], 0⟩,
  -- 73 matrix[299] lower · Q9ProfileRows.edge_sum(true, 1) [equality, right ≤ left]
  ⟨[(161, -1), (165, -1), (169, -1), (173, -1), (177, -1), (181, -1), (185, -1), (189, -1), (193, -1), (197, -1), (201, -1), (205, -1), (209, -1), (213, -1), (217, -1), (221, -1), (225, 1)], 0⟩,
  -- 74 matrix[300] lower · Q9ProfileRows.edge_sum(true, 2) [equality, right ≤ left]
  ⟨[(162, -1), (166, -1), (170, -1), (174, -1), (178, -1), (182, -1), (186, -1), (190, -1), (194, -1), (198, -1), (202, -1), (206, -1), (210, -1), (214, -1), (218, -1), (222, -1), (225, 1)], 0⟩,
  -- 75 matrix[301] lower · Q9ProfileRows.edge_sum(true, 3) [equality, right ≤ left]
  ⟨[(163, -1), (167, -1), (171, -1), (175, -1), (179, -1), (183, -1), (187, -1), (191, -1), (195, -1), (199, -1), (203, -1), (207, -1), (211, -1), (215, -1), (219, -1), (223, -1), (225, 1)], 0⟩,
  -- 76 matrix[302] lower · Q9ProfileRows.chosen_degree(true, 0) [equality, right ≤ left]
  ⟨[(16, -3), (80, 1), (160, 1), (161, 1), (162, 1), (163, 1)], 0⟩,
  -- 77 matrix[302] upper · Q9ProfileRows.chosen_degree(true, 0) [equality, left ≤ right]
  ⟨[(16, 3), (80, -1), (160, -1), (161, -1), (162, -1), (163, -1)], 0⟩,
  -- 78 matrix[303] lower · Q9ProfileRows.opposite_degree(true, 0) [equality, right ≤ left]
  ⟨[(48, -3), (80, 1), (164, 1), (169, 1), (178, 1), (195, 1)], 0⟩,
  -- 79 matrix[303] upper · Q9ProfileRows.opposite_degree(true, 0) [equality, left ≤ right]
  ⟨[(48, 3), (80, -1), (164, -1), (169, -1), (178, -1), (195, -1)], 0⟩,
  -- 80 matrix[305] upper · Q9ProfileRows.edge_target(true, 0, 0)
  ⟨[(49, -1), (160, 1)], 0⟩,
  -- 81 matrix[308] upper · Q9ProfileRows.edge_source(true, 0, 1)
  ⟨[(16, -1), (161, 1)], 0⟩,
  -- 82 matrix[309] upper · Q9ProfileRows.edge_target(true, 0, 1)
  ⟨[(50, -1), (161, 1)], 0⟩,
  -- 83 matrix[313] upper · Q9ProfileRows.edge_target(true, 0, 2)
  ⟨[(52, -1), (162, 1)], 0⟩,
  -- 84 matrix[316] upper · Q9ProfileRows.edge_source(true, 0, 3)
  ⟨[(16, -1), (163, 1)], 0⟩,
  -- 85 matrix[320] upper · Q9ProfileRows.chosen_degree(true, 1) [equality, left ≤ right]
  ⟨[(17, 3), (81, -1), (164, -1), (165, -1), (166, -1), (167, -1)], 0⟩,
  -- 86 matrix[321] lower · Q9ProfileRows.opposite_degree(true, 1) [equality, right ≤ left]
  ⟨[(49, -3), (81, 1), (160, 1), (173, 1), (182, 1), (199, 1)], 0⟩,
  -- 87 matrix[323] upper · Q9ProfileRows.edge_target(true, 1, 0)
  ⟨[(48, -1), (164, 1)], 0⟩,
  -- 88 matrix[326] upper · Q9ProfileRows.edge_source(true, 1, 1)
  ⟨[(17, -1), (165, 1)], 0⟩,
  -- 89 matrix[330] upper · Q9ProfileRows.edge_source(true, 1, 2)
  ⟨[(17, -1), (166, 1)], 0⟩,
  -- 90 matrix[335] upper · Q9ProfileRows.edge_target(true, 1, 3)
  ⟨[(57, -1), (167, 1)], 0⟩,
  -- 91 matrix[338] lower · Q9ProfileRows.chosen_degree(true, 2) [equality, right ≤ left]
  ⟨[(18, -3), (82, 1), (168, 1), (169, 1), (170, 1), (171, 1)], 0⟩,
  -- 92 matrix[339] lower · Q9ProfileRows.opposite_degree(true, 2) [equality, right ≤ left]
  ⟨[(50, -3), (82, 1), (161, 1), (172, 1), (186, 1), (203, 1)], 0⟩,
  -- 93 matrix[339] upper · Q9ProfileRows.opposite_degree(true, 2) [equality, left ≤ right]
  ⟨[(50, 3), (82, -1), (161, -1), (172, -1), (186, -1), (203, -1)], 0⟩,
  -- 94 matrix[340] upper · Q9ProfileRows.edge_source(true, 2, 0)
  ⟨[(18, -1), (168, 1)], 0⟩,
  -- 95 matrix[345] upper · Q9ProfileRows.edge_target(true, 2, 1)
  ⟨[(48, -1), (169, 1)], 0⟩,
  -- 96 matrix[348] upper · Q9ProfileRows.edge_source(true, 2, 2)
  ⟨[(18, -1), (170, 1)], 0⟩,
  -- 97 matrix[352] upper · Q9ProfileRows.edge_source(true, 2, 3)
  ⟨[(18, -1), (171, 1)], 0⟩,
  -- 98 matrix[356] upper · Q9ProfileRows.chosen_degree(true, 3) [equality, left ≤ right]
  ⟨[(19, 3), (83, -1), (172, -1), (173, -1), (174, -1), (175, -1)], 0⟩,
  -- 99 matrix[357] lower · Q9ProfileRows.opposite_degree(true, 3) [equality, right ≤ left]
  ⟨[(51, -3), (83, 1), (165, 1), (168, 1), (190, 1), (207, 1)], 0⟩,
  -- 100 matrix[359] upper · Q9ProfileRows.edge_target(true, 3, 0)
  ⟨[(50, -1), (172, 1)], 0⟩,
  -- 101 matrix[363] upper · Q9ProfileRows.edge_target(true, 3, 1)
  ⟨[(49, -1), (173, 1)], 0⟩,
  -- 102 matrix[366] upper · Q9ProfileRows.edge_source(true, 3, 2)
  ⟨[(19, -1), (174, 1)], 0⟩,
  -- 103 matrix[371] upper · Q9ProfileRows.edge_target(true, 3, 3)
  ⟨[(59, -1), (175, 1)], 0⟩,
  -- 104 matrix[374] lower · Q9ProfileRows.chosen_degree(true, 4) [equality, right ≤ left]
  ⟨[(20, -3), (84, 1), (176, 1), (177, 1), (178, 1), (179, 1)], 0⟩,
  -- 105 matrix[375] upper · Q9ProfileRows.opposite_degree(true, 4) [equality, left ≤ right]
  ⟨[(52, 3), (84, -1), (162, -1), (180, -1), (185, -1), (211, -1)], 0⟩,
  -- 106 matrix[376] upper · Q9ProfileRows.edge_source(true, 4, 0)
  ⟨[(20, -1), (176, 1)], 0⟩,
  -- 107 matrix[380] upper · Q9ProfileRows.edge_source(true, 4, 1)
  ⟨[(20, -1), (177, 1)], 0⟩,
  -- 108 matrix[385] upper · Q9ProfileRows.edge_target(true, 4, 2)
  ⟨[(48, -1), (178, 1)], 0⟩,
  -- 109 matrix[388] upper · Q9ProfileRows.edge_source(true, 4, 3)
  ⟨[(20, -1), (179, 1)], 0⟩,
  -- 110 matrix[392] lower · Q9ProfileRows.chosen_degree(true, 5) [equality, right ≤ left]
  ⟨[(21, -3), (85, 1), (180, 1), (181, 1), (182, 1), (183, 1)], 0⟩,
  -- 111 matrix[392] upper · Q9ProfileRows.chosen_degree(true, 5) [equality, left ≤ right]
  ⟨[(21, 3), (85, -1), (180, -1), (181, -1), (182, -1), (183, -1)], 0⟩,
  -- 112 matrix[393] lower · Q9ProfileRows.opposite_degree(true, 5) [equality, right ≤ left]
  ⟨[(53, -3), (85, 1), (166, 1), (176, 1), (189, 1), (215, 1)], 0⟩,
  -- 113 matrix[393] upper · Q9ProfileRows.opposite_degree(true, 5) [equality, left ≤ right]
  ⟨[(53, 3), (85, -1), (166, -1), (176, -1), (189, -1), (215, -1)], 0⟩,
  -- 114 matrix[395] upper · Q9ProfileRows.edge_target(true, 5, 0)
  ⟨[(52, -1), (180, 1)], 0⟩,
  -- 115 matrix[398] upper · Q9ProfileRows.edge_source(true, 5, 1)
  ⟨[(21, -1), (181, 1)], 0⟩,
  -- 116 matrix[403] upper · Q9ProfileRows.edge_target(true, 5, 2)
  ⟨[(49, -1), (182, 1)], 0⟩,
  -- 117 matrix[407] upper · Q9ProfileRows.edge_target(true, 5, 3)
  ⟨[(61, -1), (183, 1)], 0⟩,
  -- 118 matrix[410] lower · Q9ProfileRows.chosen_degree(true, 6) [equality, right ≤ left]
  ⟨[(22, -3), (86, 1), (184, 1), (185, 1), (186, 1), (187, 1)], 0⟩,
  -- 119 matrix[410] upper · Q9ProfileRows.chosen_degree(true, 6) [equality, left ≤ right]
  ⟨[(22, 3), (86, -1), (184, -1), (185, -1), (186, -1), (187, -1)], 0⟩,
  -- 120 matrix[411] lower · Q9ProfileRows.opposite_degree(true, 6) [equality, right ≤ left]
  ⟨[(54, -3), (86, 1), (170, 1), (177, 1), (188, 1), (219, 1)], 0⟩,
  -- 121 matrix[411] upper · Q9ProfileRows.opposite_degree(true, 6) [equality, left ≤ right]
  ⟨[(54, 3), (86, -1), (170, -1), (177, -1), (188, -1), (219, -1)], 0⟩,
  -- 122 matrix[412] upper · Q9ProfileRows.edge_source(true, 6, 0)
  ⟨[(22, -1), (184, 1)], 0⟩,
  -- 123 matrix[413] upper · Q9ProfileRows.edge_target(true, 6, 0)
  ⟨[(55, -1), (184, 1)], 0⟩,
  -- 124 matrix[417] upper · Q9ProfileRows.edge_target(true, 6, 1)
  ⟨[(52, -1), (185, 1)], 0⟩,
  -- 125 matrix[421] upper · Q9ProfileRows.edge_target(true, 6, 2)
  ⟨[(50, -1), (186, 1)], 0⟩,
  -- 126 matrix[428] lower · Q9ProfileRows.chosen_degree(true, 7) [equality, right ≤ left]
  ⟨[(23, -3), (87, 1), (188, 1), (189, 1), (190, 1), (191, 1)], 0⟩,
  -- 127 matrix[428] upper · Q9ProfileRows.chosen_degree(true, 7) [equality, left ≤ right]
  ⟨[(23, 3), (87, -1), (188, -1), (189, -1), (190, -1), (191, -1)], 0⟩,
  -- 128 matrix[429] lower · Q9ProfileRows.opposite_degree(true, 7) [equality, right ≤ left]
  ⟨[(55, -3), (87, 1), (174, 1), (181, 1), (184, 1), (223, 1)], 0⟩,
  -- 129 matrix[429] upper · Q9ProfileRows.opposite_degree(true, 7) [equality, left ≤ right]
  ⟨[(55, 3), (87, -1), (174, -1), (181, -1), (184, -1), (223, -1)], 0⟩,
  -- 130 matrix[430] upper · Q9ProfileRows.edge_source(true, 7, 0)
  ⟨[(23, -1), (188, 1)], 0⟩,
  -- 131 matrix[435] upper · Q9ProfileRows.edge_target(true, 7, 1)
  ⟨[(53, -1), (189, 1)], 0⟩,
  -- 132 matrix[442] upper · Q9ProfileRows.edge_source(true, 7, 3)
  ⟨[(23, -1), (191, 1)], 0⟩,
  -- 133 matrix[446] lower · Q9ProfileRows.chosen_degree(true, 8) [equality, right ≤ left]
  ⟨[(24, -3), (88, 1), (192, 1), (193, 1), (194, 1), (195, 1)], 0⟩,
  -- 134 matrix[446] upper · Q9ProfileRows.chosen_degree(true, 8) [equality, left ≤ right]
  ⟨[(24, 3), (88, -1), (192, -1), (193, -1), (194, -1), (195, -1)], 0⟩,
  -- 135 matrix[447] lower · Q9ProfileRows.opposite_degree(true, 8) [equality, right ≤ left]
  ⟨[(56, -3), (88, 1), (163, 1), (196, 1), (201, 1), (210, 1)], 0⟩,
  -- 136 matrix[447] upper · Q9ProfileRows.opposite_degree(true, 8) [equality, left ≤ right]
  ⟨[(56, 3), (88, -1), (163, -1), (196, -1), (201, -1), (210, -1)], 0⟩,
  -- 137 matrix[449] upper · Q9ProfileRows.edge_target(true, 8, 0)
  ⟨[(57, -1), (192, 1)], 0⟩,
  -- 138 matrix[452] upper · Q9ProfileRows.edge_source(true, 8, 1)
  ⟨[(24, -1), (193, 1)], 0⟩,
  -- 139 matrix[456] upper · Q9ProfileRows.edge_source(true, 8, 2)
  ⟨[(24, -1), (194, 1)], 0⟩,
  -- 140 matrix[461] upper · Q9ProfileRows.edge_target(true, 8, 3)
  ⟨[(48, -1), (195, 1)], 0⟩,
  -- 141 matrix[464] lower · Q9ProfileRows.chosen_degree(true, 9) [equality, right ≤ left]
  ⟨[(25, -3), (89, 1), (196, 1), (197, 1), (198, 1), (199, 1)], 0⟩,
  -- 142 matrix[464] upper · Q9ProfileRows.chosen_degree(true, 9) [equality, left ≤ right]
  ⟨[(25, 3), (89, -1), (196, -1), (197, -1), (198, -1), (199, -1)], 0⟩,
  -- 143 matrix[465] lower · Q9ProfileRows.opposite_degree(true, 9) [equality, right ≤ left]
  ⟨[(57, -3), (89, 1), (167, 1), (192, 1), (205, 1), (214, 1)], 0⟩,
  -- 144 matrix[465] upper · Q9ProfileRows.opposite_degree(true, 9) [equality, left ≤ right]
  ⟨[(57, 3), (89, -1), (167, -1), (192, -1), (205, -1), (214, -1)], 0⟩,
  -- 145 matrix[466] upper · Q9ProfileRows.edge_source(true, 9, 0)
  ⟨[(25, -1), (196, 1)], 0⟩,
  -- 146 matrix[470] upper · Q9ProfileRows.edge_source(true, 9, 1)
  ⟨[(25, -1), (197, 1)], 0⟩,
  -- 147 matrix[471] upper · Q9ProfileRows.edge_target(true, 9, 1)
  ⟨[(59, -1), (197, 1)], 0⟩,
  -- 148 matrix[475] upper · Q9ProfileRows.edge_target(true, 9, 2)
  ⟨[(61, -1), (198, 1)], 0⟩,
  -- 149 matrix[479] upper · Q9ProfileRows.edge_target(true, 9, 3)
  ⟨[(49, -1), (199, 1)], 0⟩,
  -- 150 matrix[482] lower · Q9ProfileRows.chosen_degree(true, 10) [equality, right ≤ left]
  ⟨[(26, -3), (90, 1), (200, 1), (201, 1), (202, 1), (203, 1)], 0⟩,
  -- 151 matrix[482] upper · Q9ProfileRows.chosen_degree(true, 10) [equality, left ≤ right]
  ⟨[(26, 3), (90, -1), (200, -1), (201, -1), (202, -1), (203, -1)], 0⟩,
  -- 152 matrix[483] lower · Q9ProfileRows.opposite_degree(true, 10) [equality, right ≤ left]
  ⟨[(58, -3), (90, 1), (171, 1), (193, 1), (204, 1), (218, 1)], 0⟩,
  -- 153 matrix[483] upper · Q9ProfileRows.opposite_degree(true, 10) [equality, left ≤ right]
  ⟨[(58, 3), (90, -1), (171, -1), (193, -1), (204, -1), (218, -1)], 0⟩,
  -- 154 matrix[485] upper · Q9ProfileRows.edge_target(true, 10, 0)
  ⟨[(59, -1), (200, 1)], 0⟩,
  -- 155 matrix[489] upper · Q9ProfileRows.edge_target(true, 10, 1)
  ⟨[(56, -1), (201, 1)], 0⟩,
  -- 156 matrix[497] upper · Q9ProfileRows.edge_target(true, 10, 3)
  ⟨[(50, -1), (203, 1)], 0⟩,
  -- 157 matrix[500] lower · Q9ProfileRows.chosen_degree(true, 11) [equality, right ≤ left]
  ⟨[(27, -3), (91, 1), (204, 1), (205, 1), (206, 1), (207, 1)], 0⟩,
  -- 158 matrix[500] upper · Q9ProfileRows.chosen_degree(true, 11) [equality, left ≤ right]
  ⟨[(27, 3), (91, -1), (204, -1), (205, -1), (206, -1), (207, -1)], 0⟩,
  -- 159 matrix[501] lower · Q9ProfileRows.opposite_degree(true, 11) [equality, right ≤ left]
  ⟨[(59, -3), (91, 1), (175, 1), (197, 1), (200, 1), (222, 1)], 0⟩,
  -- 160 matrix[501] upper · Q9ProfileRows.opposite_degree(true, 11) [equality, left ≤ right]
  ⟨[(59, 3), (91, -1), (175, -1), (197, -1), (200, -1), (222, -1)], 0⟩,
  -- 161 matrix[502] upper · Q9ProfileRows.edge_source(true, 11, 0)
  ⟨[(27, -1), (204, 1)], 0⟩,
  -- 162 matrix[507] upper · Q9ProfileRows.edge_target(true, 11, 1)
  ⟨[(57, -1), (205, 1)], 0⟩,
  -- 163 matrix[510] upper · Q9ProfileRows.edge_source(true, 11, 2)
  ⟨[(27, -1), (206, 1)], 0⟩,
  -- 164 matrix[514] upper · Q9ProfileRows.edge_source(true, 11, 3)
  ⟨[(27, -1), (207, 1)], 0⟩,
  -- 165 matrix[518] lower · Q9ProfileRows.chosen_degree(true, 12) [equality, right ≤ left]
  ⟨[(28, -3), (92, 1), (208, 1), (209, 1), (210, 1), (211, 1)], 0⟩,
  -- 166 matrix[518] upper · Q9ProfileRows.chosen_degree(true, 12) [equality, left ≤ right]
  ⟨[(28, 3), (92, -1), (208, -1), (209, -1), (210, -1), (211, -1)], 0⟩,
  -- 167 matrix[519] lower · Q9ProfileRows.opposite_degree(true, 12) [equality, right ≤ left]
  ⟨[(60, -3), (92, 1), (179, 1), (194, 1), (212, 1), (217, 1)], 0⟩,
  -- 168 matrix[519] upper · Q9ProfileRows.opposite_degree(true, 12) [equality, left ≤ right]
  ⟨[(60, 3), (92, -1), (179, -1), (194, -1), (212, -1), (217, -1)], 0⟩,
  -- 169 matrix[521] upper · Q9ProfileRows.edge_target(true, 12, 0)
  ⟨[(61, -1), (208, 1)], 0⟩,
  -- 170 matrix[529] upper · Q9ProfileRows.edge_target(true, 12, 2)
  ⟨[(56, -1), (210, 1)], 0⟩,
  -- 171 matrix[533] upper · Q9ProfileRows.edge_target(true, 12, 3)
  ⟨[(52, -1), (211, 1)], 0⟩,
  -- 172 matrix[536] lower · Q9ProfileRows.chosen_degree(true, 13) [equality, right ≤ left]
  ⟨[(29, -3), (93, 1), (212, 1), (213, 1), (214, 1), (215, 1)], 0⟩,
  -- 173 matrix[537] lower · Q9ProfileRows.opposite_degree(true, 13) [equality, right ≤ left]
  ⟨[(61, -3), (93, 1), (183, 1), (198, 1), (208, 1), (221, 1)], 0⟩,
  -- 174 matrix[537] upper · Q9ProfileRows.opposite_degree(true, 13) [equality, left ≤ right]
  ⟨[(61, 3), (93, -1), (183, -1), (198, -1), (208, -1), (221, -1)], 0⟩,
  -- 175 matrix[538] upper · Q9ProfileRows.edge_source(true, 13, 0)
  ⟨[(29, -1), (212, 1)], 0⟩,
  -- 176 matrix[542] upper · Q9ProfileRows.edge_source(true, 13, 1)
  ⟨[(29, -1), (213, 1)], 0⟩,
  -- 177 matrix[547] upper · Q9ProfileRows.edge_target(true, 13, 2)
  ⟨[(57, -1), (214, 1)], 0⟩,
  -- 178 matrix[550] upper · Q9ProfileRows.edge_source(true, 13, 3)
  ⟨[(29, -1), (215, 1)], 0⟩,
  -- 179 matrix[554] upper · Q9ProfileRows.chosen_degree(true, 14) [equality, left ≤ right]
  ⟨[(30, 3), (94, -1), (216, -1), (217, -1), (218, -1), (219, -1)], 0⟩,
  -- 180 matrix[555] lower · Q9ProfileRows.opposite_degree(true, 14) [equality, right ≤ left]
  ⟨[(62, -3), (94, 1), (187, 1), (202, 1), (209, 1), (220, 1)], 0⟩,
  -- 181 matrix[557] upper · Q9ProfileRows.edge_target(true, 14, 0)
  ⟨[(63, -1), (216, 1)], 0⟩,
  -- 182 matrix[561] upper · Q9ProfileRows.edge_target(true, 14, 1)
  ⟨[(60, -1), (217, 1)], 0⟩,
  -- 183 matrix[565] upper · Q9ProfileRows.edge_target(true, 14, 2)
  ⟨[(58, -1), (218, 1)], 0⟩,
  -- 184 matrix[569] upper · Q9ProfileRows.edge_target(true, 14, 3)
  ⟨[(54, -1), (219, 1)], 0⟩,
  -- 185 matrix[572] lower · Q9ProfileRows.chosen_degree(true, 15) [equality, right ≤ left]
  ⟨[(31, -3), (95, 1), (220, 1), (221, 1), (222, 1), (223, 1)], 0⟩,
  -- 186 matrix[572] upper · Q9ProfileRows.chosen_degree(true, 15) [equality, left ≤ right]
  ⟨[(31, 3), (95, -1), (220, -1), (221, -1), (222, -1), (223, -1)], 0⟩,
  -- 187 matrix[573] lower · Q9ProfileRows.opposite_degree(true, 15) [equality, right ≤ left]
  ⟨[(63, -3), (95, 1), (191, 1), (206, 1), (213, 1), (216, 1)], 0⟩,
  -- 188 matrix[573] upper · Q9ProfileRows.opposite_degree(true, 15) [equality, left ≤ right]
  ⟨[(63, 3), (95, -1), (191, -1), (206, -1), (213, -1), (216, -1)], 0⟩,
  -- 189 matrix[579] upper · Q9ProfileRows.edge_target(true, 15, 1)
  ⟨[(61, -1), (221, 1)], 0⟩,
  -- 190 matrix[583] upper · Q9ProfileRows.edge_target(true, 15, 2)
  ⟨[(59, -1), (222, 1)], 0⟩,
  -- 191 matrix[586] upper · Q9ProfileRows.edge_source(true, 15, 3)
  ⟨[(31, -1), (223, 1)], 0⟩,
  -- 192 matrix[587] upper · Q9ProfileRows.edge_target(true, 15, 3)
  ⟨[(55, -1), (223, 1)], 0⟩,
  -- 193 matrix[590] lower · Q9ProfileRows.direction_sum() [equality, right ≤ left]
  ⟨[(224, -1), (225, -1)], -43⟩,
  -- 194 matrix[591] upper · Q9ProfileRows.total_cap(0)
  ⟨[(0, 1), (16, 1), (32, 1), (48, 1)], 17⟩,
  -- 195 matrix[592] upper · Q9ProfileRows.exposed_joint_cap(false, 0)
  ⟨[(0, 2), (16, 2), (32, 1), (48, 1)], 29⟩,
  -- 196 matrix[594] upper · Q9ProfileRows.total_cap(1)
  ⟨[(1, 1), (17, 1), (33, 1), (49, 1)], 17⟩,
  -- 197 matrix[595] upper · Q9ProfileRows.exposed_joint_cap(false, 1)
  ⟨[(1, 2), (17, 2), (33, 1), (49, 1)], 29⟩,
  -- 198 matrix[597] upper · Q9ProfileRows.total_cap(2)
  ⟨[(2, 1), (18, 1), (34, 1), (50, 1)], 17⟩,
  -- 199 matrix[601] upper · Q9ProfileRows.mixed_one_hot(3) [equality, left ≤ right]
  ⟨[(226, 1), (227, 1), (228, 1), (229, 1), (230, 1), (231, 1), (232, 1), (233, 1), (234, 1), (235, 1)], 1⟩,
  -- 200 matrix[602] upper · Q9ProfileRows.mixed_chosen(false, 3) [equality, left ≤ right]
  ⟨[(3, 1), (226, -1), (227, -1), (228, -1), (229, -1), (230, -1), (231, -2), (232, -2), (233, -3), (234, -4), (235, -5)], 0⟩,
  -- 201 matrix[603] upper · Q9ProfileRows.mixed_chosen(true, 3) [equality, left ≤ right]
  ⟨[(19, 1), (226, -1), (227, -2), (228, -3), (229, -4), (230, -5), (231, -1), (232, -2), (233, -1), (234, -1), (235, -1)], 0⟩,
  -- 202 matrix[604] upper · Q9ProfileRows.mixed_opposite_cap(3)
  ⟨[(35, 1), (51, 1), (226, -15), (227, -14), (228, -13), (229, -11), (230, -9), (231, -14), (232, -13), (233, -13), (234, -11), (235, -9)], 0⟩,
  -- 203 matrix[605] upper · Q9ProfileRows.total_cap(4)
  ⟨[(4, 1), (20, 1), (36, 1), (52, 1)], 17⟩,
  -- 204 matrix[609] upper · Q9ProfileRows.mixed_one_hot(5) [equality, left ≤ right]
  ⟨[(236, 1), (237, 1), (238, 1), (239, 1), (240, 1), (241, 1), (242, 1), (243, 1), (244, 1), (245, 1)], 1⟩,
  -- 205 matrix[610] upper · Q9ProfileRows.mixed_chosen(false, 5) [equality, left ≤ right]
  ⟨[(5, 1), (236, -1), (237, -1), (238, -1), (239, -1), (240, -1), (241, -2), (242, -2), (243, -3), (244, -4), (245, -5)], 0⟩,
  -- 206 matrix[611] upper · Q9ProfileRows.mixed_chosen(true, 5) [equality, left ≤ right]
  ⟨[(21, 1), (236, -1), (237, -2), (238, -3), (239, -4), (240, -5), (241, -1), (242, -2), (243, -1), (244, -1), (245, -1)], 0⟩,
  -- 207 matrix[612] upper · Q9ProfileRows.mixed_opposite_cap(5)
  ⟨[(37, 1), (53, 1), (236, -15), (237, -14), (238, -13), (239, -11), (240, -9), (241, -14), (242, -13), (243, -13), (244, -11), (245, -9)], 0⟩,
  -- 208 matrix[614] upper · Q9ProfileRows.mixed_one_hot(6) [equality, left ≤ right]
  ⟨[(246, 1), (247, 1), (248, 1), (249, 1), (250, 1), (251, 1), (252, 1), (253, 1), (254, 1), (255, 1)], 1⟩,
  -- 209 matrix[615] upper · Q9ProfileRows.mixed_chosen(false, 6) [equality, left ≤ right]
  ⟨[(6, 1), (246, -1), (247, -1), (248, -1), (249, -1), (250, -1), (251, -2), (252, -2), (253, -3), (254, -4), (255, -5)], 0⟩,
  -- 210 matrix[616] upper · Q9ProfileRows.mixed_chosen(true, 6) [equality, left ≤ right]
  ⟨[(22, 1), (246, -1), (247, -2), (248, -3), (249, -4), (250, -5), (251, -1), (252, -2), (253, -1), (254, -1), (255, -1)], 0⟩,
  -- 211 matrix[617] upper · Q9ProfileRows.mixed_opposite_cap(6)
  ⟨[(38, 1), (54, 1), (246, -15), (247, -14), (248, -13), (249, -11), (250, -9), (251, -14), (252, -13), (253, -13), (254, -11), (255, -9)], 0⟩,
  -- 212 matrix[619] upper · Q9ProfileRows.mixed_one_hot(7) [equality, left ≤ right]
  ⟨[(256, 1), (257, 1), (258, 1), (259, 1), (260, 1), (261, 1), (262, 1), (263, 1), (264, 1), (265, 1)], 1⟩,
  -- 213 matrix[620] upper · Q9ProfileRows.mixed_chosen(false, 7) [equality, left ≤ right]
  ⟨[(7, 1), (256, -1), (257, -1), (258, -1), (259, -1), (260, -1), (261, -2), (262, -2), (263, -3), (264, -4), (265, -5)], 0⟩,
  -- 214 matrix[621] upper · Q9ProfileRows.mixed_chosen(true, 7) [equality, left ≤ right]
  ⟨[(23, 1), (256, -1), (257, -2), (258, -3), (259, -4), (260, -5), (261, -1), (262, -2), (263, -1), (264, -1), (265, -1)], 0⟩,
  -- 215 matrix[622] upper · Q9ProfileRows.mixed_opposite_cap(7)
  ⟨[(39, 1), (55, 1), (256, -15), (257, -14), (258, -13), (259, -11), (260, -9), (261, -14), (262, -13), (263, -13), (264, -11), (265, -9)], 0⟩,
  -- 216 matrix[624] upper · Q9ProfileRows.mixed_one_hot(8) [equality, left ≤ right]
  ⟨[(266, 1), (267, 1), (268, 1), (269, 1), (270, 1), (271, 1), (272, 1), (273, 1), (274, 1), (275, 1)], 1⟩,
  -- 217 matrix[625] upper · Q9ProfileRows.mixed_chosen(false, 8) [equality, left ≤ right]
  ⟨[(8, 1), (266, -1), (267, -1), (268, -1), (269, -1), (270, -1), (271, -2), (272, -2), (273, -3), (274, -4), (275, -5)], 0⟩,
  -- 218 matrix[626] upper · Q9ProfileRows.mixed_chosen(true, 8) [equality, left ≤ right]
  ⟨[(24, 1), (266, -1), (267, -2), (268, -3), (269, -4), (270, -5), (271, -1), (272, -2), (273, -1), (274, -1), (275, -1)], 0⟩,
  -- 219 matrix[627] upper · Q9ProfileRows.mixed_opposite_cap(8)
  ⟨[(40, 1), (56, 1), (266, -15), (267, -14), (268, -13), (269, -11), (270, -9), (271, -14), (272, -13), (273, -13), (274, -11), (275, -9)], 0⟩,
  -- 220 matrix[628] upper · Q9ProfileRows.total_cap(9)
  ⟨[(9, 1), (25, 1), (41, 1), (57, 1)], 17⟩,
  -- 221 matrix[629] upper · Q9ProfileRows.exposed_joint_cap(false, 9)
  ⟨[(9, 2), (25, 2), (41, 1), (57, 1)], 29⟩,
  -- 222 matrix[632] upper · Q9ProfileRows.mixed_one_hot(10) [equality, left ≤ right]
  ⟨[(276, 1), (277, 1), (278, 1), (279, 1), (280, 1), (281, 1), (282, 1), (283, 1), (284, 1), (285, 1)], 1⟩,
  -- 223 matrix[633] upper · Q9ProfileRows.mixed_chosen(false, 10) [equality, left ≤ right]
  ⟨[(10, 1), (276, -1), (277, -1), (278, -1), (279, -1), (280, -1), (281, -2), (282, -2), (283, -3), (284, -4), (285, -5)], 0⟩,
  -- 224 matrix[634] upper · Q9ProfileRows.mixed_chosen(true, 10) [equality, left ≤ right]
  ⟨[(26, 1), (276, -1), (277, -2), (278, -3), (279, -4), (280, -5), (281, -1), (282, -2), (283, -1), (284, -1), (285, -1)], 0⟩,
  -- 225 matrix[635] upper · Q9ProfileRows.mixed_opposite_cap(10)
  ⟨[(42, 1), (58, 1), (276, -15), (277, -14), (278, -13), (279, -11), (280, -9), (281, -14), (282, -13), (283, -13), (284, -11), (285, -9)], 0⟩,
  -- 226 matrix[636] upper · Q9ProfileRows.total_cap(11)
  ⟨[(11, 1), (27, 1), (43, 1), (59, 1)], 17⟩,
  -- 227 matrix[640] upper · Q9ProfileRows.mixed_one_hot(12) [equality, left ≤ right]
  ⟨[(286, 1), (287, 1), (288, 1), (289, 1), (290, 1), (291, 1), (292, 1), (293, 1), (294, 1), (295, 1)], 1⟩,
  -- 228 matrix[641] upper · Q9ProfileRows.mixed_chosen(false, 12) [equality, left ≤ right]
  ⟨[(12, 1), (286, -1), (287, -1), (288, -1), (289, -1), (290, -1), (291, -2), (292, -2), (293, -3), (294, -4), (295, -5)], 0⟩,
  -- 229 matrix[642] upper · Q9ProfileRows.mixed_chosen(true, 12) [equality, left ≤ right]
  ⟨[(28, 1), (286, -1), (287, -2), (288, -3), (289, -4), (290, -5), (291, -1), (292, -2), (293, -1), (294, -1), (295, -1)], 0⟩,
  -- 230 matrix[643] upper · Q9ProfileRows.mixed_opposite_cap(12)
  ⟨[(44, 1), (60, 1), (286, -15), (287, -14), (288, -13), (289, -11), (290, -9), (291, -14), (292, -13), (293, -13), (294, -11), (295, -9)], 0⟩,
  -- 231 matrix[644] upper · Q9ProfileRows.total_cap(13)
  ⟨[(13, 1), (29, 1), (45, 1), (61, 1)], 17⟩,
  -- 232 matrix[647] upper · Q9ProfileRows.total_cap(14)
  ⟨[(14, 1), (30, 1), (46, 1), (62, 1)], 17⟩,
  -- 233 matrix[651] upper · Q9ProfileRows.mixed_one_hot(15) [equality, left ≤ right]
  ⟨[(296, 1), (297, 1), (298, 1), (299, 1), (300, 1), (301, 1), (302, 1), (303, 1), (304, 1), (305, 1)], 1⟩,
  -- 234 matrix[652] upper · Q9ProfileRows.mixed_chosen(false, 15) [equality, left ≤ right]
  ⟨[(15, 1), (296, -1), (297, -1), (298, -1), (299, -1), (300, -1), (301, -2), (302, -2), (303, -3), (304, -4), (305, -5)], 0⟩,
  -- 235 matrix[653] upper · Q9ProfileRows.mixed_chosen(true, 15) [equality, left ≤ right]
  ⟨[(31, 1), (296, -1), (297, -2), (298, -3), (299, -4), (300, -5), (301, -1), (302, -2), (303, -1), (304, -1), (305, -1)], 0⟩,
  -- 236 matrix[654] upper · Q9ProfileRows.mixed_opposite_cap(15)
  ⟨[(47, 1), (63, 1), (296, -15), (297, -14), (298, -13), (299, -11), (300, -9), (301, -14), (302, -13), (303, -13), (304, -11), (305, -9)], 0⟩,
  -- 237 matrix[660] upper · Q9ProfileRows.exposure_link(false, 2, 3)
  ⟨[(280, 1), (308, -1)], 0⟩,
  -- 238 matrix[662] upper · Q9ProfileRows.exposure_link(false, 2, 2)
  ⟨[(250, 1), (308, -1)], 0⟩,
  -- 239 matrix[663] upper · Q9ProfileRows.exposure_cap(false, 2)
  ⟨[(2, 1), (308, 6)], 14⟩,
  -- 240 matrix[666] upper · Q9ProfileRows.exposure_link(false, 4, 1)
  ⟨[(250, 1), (309, -1)], 0⟩,
  -- 241 matrix[667] upper · Q9ProfileRows.exposure_cap(false, 4)
  ⟨[(4, 1), (309, 6)], 14⟩,
  -- 242 matrix[670] upper · Q9ProfileRows.exposure_link(false, 11, 0)
  ⟨[(280, 1), (311, -1)], 0⟩,
  -- 243 matrix[672] upper · Q9ProfileRows.exposure_link(false, 11, 2)
  ⟨[(300, 1), (311, -1)], 0⟩,
  -- 244 matrix[673] upper · Q9ProfileRows.exposure_cap(false, 11)
  ⟨[(11, 1), (311, 6)], 14⟩,
  -- 245 matrix[676] upper · Q9ProfileRows.exposure_link(false, 13, 1)
  ⟨[(300, 1), (312, -1)], 0⟩,
  -- 246 matrix[677] upper · Q9ProfileRows.exposure_cap(false, 13)
  ⟨[(13, 1), (312, 6)], 14⟩,
  -- 247 matrix[680] upper · Q9ProfileRows.exposure_link(true, 14, 3)
  ⟨[(255, 1), (313, -1)], 0⟩,
  -- 248 matrix[682] upper · Q9ProfileRows.exposure_cap(true, 14)
  ⟨[(30, 1), (313, 6)], 14⟩,
  -- 249 matrix[691] upper · Q9ProfileRows.midpoint_caps.2(2, 14, 10, 3, 2)
  ⟨[(2, 2), (10, 2), (14, 2), (18, 2), (26, 2), (30, 2), (34, 1), (42, 1), (46, 1), (50, 1), (58, 1), (62, 1)], 76⟩,
  -- 250 matrix[693] upper · Q9ProfileRows.midpoint_caps.2(4, 14, 12, 3, 1)
  ⟨[(4, 2), (12, 2), (14, 2), (20, 2), (28, 2), (30, 2), (36, 1), (44, 1), (46, 1), (52, 1), (60, 1), (62, 1)], 76⟩,
  -- 251 matrix[694] upper · Q9ProfileRows.midpoint_caps.2(4, 14, 6, 1, 3)
  ⟨[(4, 2), (6, 2), (14, 2), (20, 2), (22, 2), (30, 2), (36, 1), (38, 1), (46, 1), (52, 1), (54, 1), (62, 1)], 76⟩,
  -- 252 matrix[695] upper · Q9ProfileRows.midpoint_caps.2(11, 14, 10, 0, 2)
  ⟨[(10, 2), (11, 2), (14, 2), (26, 2), (27, 2), (30, 2), (42, 1), (43, 1), (46, 1), (58, 1), (59, 1), (62, 1)], 76⟩,
  -- 253 matrix[697] upper · Q9ProfileRows.midpoint_caps.2(13, 14, 12, 0, 1)
  ⟨[(12, 2), (13, 2), (14, 2), (28, 2), (29, 2), (30, 2), (44, 1), (45, 1), (46, 1), (60, 1), (61, 1), (62, 1)], 76⟩,
  -- 254 matrix[720] upper · Q9ProfileRows.edge_overlap(false, 1, 3)
  ⟨[(1, 1), (41, 1), (103, -1)], 16⟩,
  -- 255 matrix[753] upper · Q9ProfileRows.edge_overlap(false, 4, 2)
  ⟨[(4, 1), (32, 1), (114, -1)], 16⟩,
  -- 256 matrix[834] upper · Q9ProfileRows.edge_overlap(false, 11, 1)
  ⟨[(11, 1), (41, 1), (141, -1)], 16⟩,
  -- 257 matrix[861] upper · Q9ProfileRows.edge_overlap(false, 13, 2)
  ⟨[(13, 1), (41, 1), (150, -1)], 16⟩,
  -- 258 matrix[894] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 3)
  ⟨[(35, 2), (67, -1), (235, 32)], 32⟩,
  -- 259 matrix[895] upper · Q9ProfileRows.mixed_free_selector(false, 5)
  ⟨[(5, -3), (69, 1), (245, 3)], 0⟩,
  -- 260 matrix[898] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 5)
  ⟨[(37, 2), (69, -1), (245, 32)], 32⟩,
  -- 261 matrix[903] upper · Q9ProfileRows.mixed_free_selector(false, 7)
  ⟨[(7, -3), (71, 1), (265, 3)], 0⟩,
  -- 262 matrix[906] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 7)
  ⟨[(39, 2), (71, -1), (265, 32)], 32⟩,
  -- 263 matrix[911] upper · Q9ProfileRows.mixed_free_selector(false, 10)
  ⟨[(10, -3), (74, 1), (285, 3)], 0⟩,
  -- 264 matrix[915] upper · Q9ProfileRows.mixed_free_selector(false, 12)
  ⟨[(12, -3), (76, 1), (295, 3)], 0⟩,
  -- 265 matrix[919] upper · Q9ProfileRows.mixed_free_selector(false, 15)
  ⟨[(15, -3), (79, 1), (305, 3)], 0⟩,
  -- 266 matrix[924] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.1(false, 0, 3)
  ⟨[(0, 5), (64, 1)], 74⟩,
  -- 267 matrix[934] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.1(false, 9, 0)
  ⟨[(9, 5), (73, 1)], 74⟩,
  -- 268 matrix[1113] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 14, 1)
  ⟨[(30, 1), (44, 1)], 16⟩,
  -- 269 matrix[1116] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 14, 2)
  ⟨[(30, 1), (42, 1)], 16⟩,
  -- 270 matrix[1119] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 14, 3)
  ⟨[(30, 1), (38, 1)], 16⟩,
  -- 271 matrix[1133] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 3)
  ⟨[(35, 1), (226, -9), (227, -8), (228, -7), (229, -3), (230, -3), (231, -9), (232, -8), (233, -9), (234, -9), (235, -9)], 0⟩,
  -- 272 matrix[1136] upper · Q9ProfileRows.mixed_free_selector(true, 5)
  ⟨[(21, -3), (85, 1), (240, 3)], 0⟩,
  -- 273 matrix[1137] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 5)
  ⟨[(37, 1), (236, -9), (237, -8), (238, -7), (239, -3), (240, -3), (241, -9), (242, -8), (243, -9), (244, -9), (245, -9)], 0⟩,
  -- 274 matrix[1141] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 6)
  ⟨[(38, 1), (246, -9), (247, -8), (248, -7), (249, -3), (250, -3), (251, -9), (252, -8), (253, -9), (254, -9), (255, -9)], 0⟩,
  -- 275 matrix[1143] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 6)
  ⟨[(54, 2), (86, -1), (250, 32)], 32⟩,
  -- 276 matrix[1145] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 7)
  ⟨[(39, 1), (256, -9), (257, -8), (258, -7), (259, -3), (260, -3), (261, -9), (262, -8), (263, -9), (264, -9), (265, -9)], 0⟩,
  -- 277 matrix[1147] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 7)
  ⟨[(55, 2), (87, -1), (260, 32)], 32⟩,
  -- 278 matrix[1149] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 8)
  ⟨[(40, 1), (266, -9), (267, -8), (268, -7), (269, -3), (270, -3), (271, -9), (272, -8), (273, -9), (274, -9), (275, -9)], 0⟩,
  -- 279 matrix[1152] upper · Q9ProfileRows.mixed_free_selector(true, 10)
  ⟨[(26, -3), (90, 1), (280, 3)], 0⟩,
  -- 280 matrix[1153] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 10)
  ⟨[(42, 1), (276, -9), (277, -8), (278, -7), (279, -3), (280, -3), (281, -9), (282, -8), (283, -9), (284, -9), (285, -9)], 0⟩,
  -- 281 matrix[1155] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 10)
  ⟨[(58, 2), (90, -1), (280, 32)], 32⟩,
  -- 282 matrix[1157] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 12)
  ⟨[(44, 1), (286, -9), (287, -8), (288, -7), (289, -3), (290, -3), (291, -9), (292, -8), (293, -9), (294, -9), (295, -9)], 0⟩,
  -- 283 matrix[1161] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 15)
  ⟨[(47, 1), (296, -9), (297, -8), (298, -7), (299, -3), (300, -3), (301, -9), (302, -8), (303, -9), (304, -9), (305, -9)], 0⟩,
  -- 284 matrix[1165] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.2(true, 14, 0)
  ⟨[(30, 2), (46, 2), (62, 1)], 29⟩,
  -- 285 root lower column 19 · Q9ProfileRows.chosen_lower_mixed for .chosen true 3
  ⟨[(19, -1)], -1⟩,
  -- 286 root lower column 21 · Q9ProfileRows.chosen_lower_mixed for .chosen true 5
  ⟨[(21, -1)], -1⟩,
  -- 287 root lower column 46 · Q9ProfileRows.eval_nonneg for .opposite false 14
  ⟨[(46, -1)], 0⟩,
  -- 288 root lower column 48 · Q9ProfileRows.eval_nonneg for .opposite true 0
  ⟨[(48, -1)], 0⟩,
  -- 289 root lower column 49 · Q9ProfileRows.eval_nonneg for .opposite true 1
  ⟨[(49, -1)], 0⟩,
  -- 290 root lower column 50 · Q9ProfileRows.eval_nonneg for .opposite true 2
  ⟨[(50, -1)], 0⟩,
  -- 291 root lower column 52 · Q9ProfileRows.eval_nonneg for .opposite true 4
  ⟨[(52, -1)], 0⟩,
  -- 292 root lower column 57 · Q9ProfileRows.eval_nonneg for .opposite true 9
  ⟨[(57, -1)], 0⟩,
  -- 293 root lower column 59 · Q9ProfileRows.eval_nonneg for .opposite true 11
  ⟨[(59, -1)], 0⟩,
  -- 294 root lower column 61 · Q9ProfileRows.eval_nonneg for .opposite true 13
  ⟨[(61, -1)], 0⟩,
  -- 295 root lower column 80 · Q9ProfileRows.eval_nonneg for .free true 0
  ⟨[(80, -1)], 0⟩,
  -- 296 root lower column 81 · Q9ProfileRows.eval_nonneg for .free true 1
  ⟨[(81, -1)], 0⟩,
  -- 297 root lower column 82 · Q9ProfileRows.eval_nonneg for .free true 2
  ⟨[(82, -1)], 0⟩,
  -- 298 root lower column 84 · Q9ProfileRows.eval_nonneg for .free true 4
  ⟨[(84, -1)], 0⟩,
  -- 299 root lower column 89 · Q9ProfileRows.eval_nonneg for .free true 9
  ⟨[(89, -1)], 0⟩,
  -- 300 root lower column 91 · Q9ProfileRows.eval_nonneg for .free true 11
  ⟨[(91, -1)], 0⟩,
  -- 301 root lower column 93 · Q9ProfileRows.eval_nonneg for .free true 13
  ⟨[(93, -1)], 0⟩,
  -- 302 root lower column 105 · Q9ProfileRows.eval_nonneg for .edge false 2 1
  ⟨[(105, -1)], 0⟩,
  -- 303 root lower column 108 · Q9ProfileRows.eval_nonneg for .edge false 3 0
  ⟨[(108, -1)], 0⟩,
  -- 304 root lower column 109 · Q9ProfileRows.eval_nonneg for .edge false 3 1
  ⟨[(109, -1)], 0⟩,
  -- 305 root lower column 111 · Q9ProfileRows.eval_nonneg for .edge false 3 3
  ⟨[(111, -1)], 0⟩,
  -- 306 root lower column 114 · Q9ProfileRows.eval_nonneg for .edge false 4 2
  ⟨[(114, -1)], 0⟩,
  -- 307 root lower column 116 · Q9ProfileRows.eval_nonneg for .edge false 5 0
  ⟨[(116, -1)], 0⟩,
  -- 308 root lower column 118 · Q9ProfileRows.eval_nonneg for .edge false 5 2
  ⟨[(118, -1)], 0⟩,
  -- 309 root lower column 119 · Q9ProfileRows.eval_nonneg for .edge false 5 3
  ⟨[(119, -1)], 0⟩,
  -- 310 root lower column 121 · Q9ProfileRows.eval_nonneg for .edge false 6 1
  ⟨[(121, -1)], 0⟩,
  -- 311 root lower column 122 · Q9ProfileRows.eval_nonneg for .edge false 6 2
  ⟨[(122, -1)], 0⟩,
  -- 312 root lower column 123 · Q9ProfileRows.eval_nonneg for .edge false 6 3
  ⟨[(123, -1)], 0⟩,
  -- 313 root lower column 124 · Q9ProfileRows.eval_nonneg for .edge false 7 0
  ⟨[(124, -1)], 0⟩,
  -- 314 root lower column 125 · Q9ProfileRows.eval_nonneg for .edge false 7 1
  ⟨[(125, -1)], 0⟩,
  -- 315 root lower column 126 · Q9ProfileRows.eval_nonneg for .edge false 7 2
  ⟨[(126, -1)], 0⟩,
  -- 316 root lower column 127 · Q9ProfileRows.eval_nonneg for .edge false 7 3
  ⟨[(127, -1)], 0⟩,
  -- 317 root lower column 128 · Q9ProfileRows.eval_nonneg for .edge false 8 0
  ⟨[(128, -1)], 0⟩,
  -- 318 root lower column 131 · Q9ProfileRows.eval_nonneg for .edge false 8 3
  ⟨[(131, -1)], 0⟩,
  -- 319 root lower column 136 · Q9ProfileRows.eval_nonneg for .edge false 10 0
  ⟨[(136, -1)], 0⟩,
  -- 320 root lower column 137 · Q9ProfileRows.eval_nonneg for .edge false 10 1
  ⟨[(137, -1)], 0⟩,
  -- 321 root lower column 138 · Q9ProfileRows.eval_nonneg for .edge false 10 2
  ⟨[(138, -1)], 0⟩,
  -- 322 root lower column 139 · Q9ProfileRows.eval_nonneg for .edge false 10 3
  ⟨[(139, -1)], 0⟩,
  -- 323 root lower column 141 · Q9ProfileRows.eval_nonneg for .edge false 11 1
  ⟨[(141, -1)], 0⟩,
  -- 324 root lower column 144 · Q9ProfileRows.eval_nonneg for .edge false 12 0
  ⟨[(144, -1)], 0⟩,
  -- 325 root lower column 145 · Q9ProfileRows.eval_nonneg for .edge false 12 1
  ⟨[(145, -1)], 0⟩,
  -- 326 root lower column 146 · Q9ProfileRows.eval_nonneg for .edge false 12 2
  ⟨[(146, -1)], 0⟩,
  -- 327 root lower column 147 · Q9ProfileRows.eval_nonneg for .edge false 12 3
  ⟨[(147, -1)], 0⟩,
  -- 328 root lower column 150 · Q9ProfileRows.eval_nonneg for .edge false 13 2
  ⟨[(150, -1)], 0⟩,
  -- 329 root lower column 153 · Q9ProfileRows.eval_nonneg for .edge false 14 1
  ⟨[(153, -1)], 0⟩,
  -- 330 root lower column 154 · Q9ProfileRows.eval_nonneg for .edge false 14 2
  ⟨[(154, -1)], 0⟩,
  -- 331 root lower column 155 · Q9ProfileRows.eval_nonneg for .edge false 14 3
  ⟨[(155, -1)], 0⟩,
  -- 332 root lower column 156 · Q9ProfileRows.eval_nonneg for .edge false 15 0
  ⟨[(156, -1)], 0⟩,
  -- 333 root lower column 157 · Q9ProfileRows.eval_nonneg for .edge false 15 1
  ⟨[(157, -1)], 0⟩,
  -- 334 root lower column 158 · Q9ProfileRows.eval_nonneg for .edge false 15 2
  ⟨[(158, -1)], 0⟩,
  -- 335 root lower column 168 · Q9ProfileRows.eval_nonneg for .edge true 2 0
  ⟨[(168, -1)], 0⟩,
  -- 336 root lower column 169 · Q9ProfileRows.eval_nonneg for .edge true 2 1
  ⟨[(169, -1)], 0⟩,
  -- 337 root lower column 171 · Q9ProfileRows.eval_nonneg for .edge true 2 3
  ⟨[(171, -1)], 0⟩,
  -- 338 root lower column 177 · Q9ProfileRows.eval_nonneg for .edge true 4 1
  ⟨[(177, -1)], 0⟩,
  -- 339 root lower column 178 · Q9ProfileRows.eval_nonneg for .edge true 4 2
  ⟨[(178, -1)], 0⟩,
  -- 340 root lower column 180 · Q9ProfileRows.eval_nonneg for .edge true 5 0
  ⟨[(180, -1)], 0⟩,
  -- 341 root lower column 182 · Q9ProfileRows.eval_nonneg for .edge true 5 2
  ⟨[(182, -1)], 0⟩,
  -- 342 root lower column 183 · Q9ProfileRows.eval_nonneg for .edge true 5 3
  ⟨[(183, -1)], 0⟩,
  -- 343 root lower column 185 · Q9ProfileRows.eval_nonneg for .edge true 6 1
  ⟨[(185, -1)], 0⟩,
  -- 344 root lower column 186 · Q9ProfileRows.eval_nonneg for .edge true 6 2
  ⟨[(186, -1)], 0⟩,
  -- 345 root lower column 187 · Q9ProfileRows.eval_nonneg for .edge true 6 3
  ⟨[(187, -1)], 0⟩,
  -- 346 root lower column 190 · Q9ProfileRows.eval_nonneg for .edge true 7 2
  ⟨[(190, -1)], 0⟩,
  -- 347 root lower column 192 · Q9ProfileRows.eval_nonneg for .edge true 8 0
  ⟨[(192, -1)], 0⟩,
  -- 348 root lower column 195 · Q9ProfileRows.eval_nonneg for .edge true 8 3
  ⟨[(195, -1)], 0⟩,
  -- 349 root lower column 200 · Q9ProfileRows.eval_nonneg for .edge true 10 0
  ⟨[(200, -1)], 0⟩,
  -- 350 root lower column 202 · Q9ProfileRows.eval_nonneg for .edge true 10 2
  ⟨[(202, -1)], 0⟩,
  -- 351 root lower column 203 · Q9ProfileRows.eval_nonneg for .edge true 10 3
  ⟨[(203, -1)], 0⟩,
  -- 352 root lower column 204 · Q9ProfileRows.eval_nonneg for .edge true 11 0
  ⟨[(204, -1)], 0⟩,
  -- 353 root lower column 205 · Q9ProfileRows.eval_nonneg for .edge true 11 1
  ⟨[(205, -1)], 0⟩,
  -- 354 root lower column 207 · Q9ProfileRows.eval_nonneg for .edge true 11 3
  ⟨[(207, -1)], 0⟩,
  -- 355 root lower column 209 · Q9ProfileRows.eval_nonneg for .edge true 12 1
  ⟨[(209, -1)], 0⟩,
  -- 356 root lower column 212 · Q9ProfileRows.eval_nonneg for .edge true 13 0
  ⟨[(212, -1)], 0⟩,
  -- 357 root lower column 214 · Q9ProfileRows.eval_nonneg for .edge true 13 2
  ⟨[(214, -1)], 0⟩,
  -- 358 root lower column 220 · Q9ProfileRows.eval_nonneg for .edge true 15 0
  ⟨[(220, -1)], 0⟩,
  -- 359 root lower column 221 · Q9ProfileRows.eval_nonneg for .edge true 15 1
  ⟨[(221, -1)], 0⟩,
  -- 360 root lower column 225 · Q9ProfileRows.direction_lower for .direction true
  ⟨[(225, -1)], -11⟩,
  -- 361 root lower column 226 · Q9ProfileRows.eval_nonneg for .mix 3 1 1
  ⟨[(226, -1)], 0⟩,
  -- 362 root lower column 227 · Q9ProfileRows.eval_nonneg for .mix 3 1 2
  ⟨[(227, -1)], 0⟩,
  -- 363 root lower column 228 · Q9ProfileRows.eval_nonneg for .mix 3 1 3
  ⟨[(228, -1)], 0⟩,
  -- 364 root lower column 229 · Q9ProfileRows.eval_nonneg for .mix 3 1 4
  ⟨[(229, -1)], 0⟩,
  -- 365 root lower column 230 · Q9ProfileRows.eval_nonneg for .mix 3 1 5
  ⟨[(230, -1)], 0⟩,
  -- 366 root lower column 231 · Q9ProfileRows.eval_nonneg for .mix 3 2 1
  ⟨[(231, -1)], 0⟩,
  -- 367 root lower column 232 · Q9ProfileRows.eval_nonneg for .mix 3 2 2
  ⟨[(232, -1)], 0⟩,
  -- 368 root lower column 233 · Q9ProfileRows.eval_nonneg for .mix 3 3 1
  ⟨[(233, -1)], 0⟩,
  -- 369 root lower column 234 · Q9ProfileRows.eval_nonneg for .mix 3 4 1
  ⟨[(234, -1)], 0⟩,
  -- 370 root lower column 236 · Q9ProfileRows.eval_nonneg for .mix 5 1 1
  ⟨[(236, -1)], 0⟩,
  -- 371 root lower column 237 · Q9ProfileRows.eval_nonneg for .mix 5 1 2
  ⟨[(237, -1)], 0⟩,
  -- 372 root lower column 238 · Q9ProfileRows.eval_nonneg for .mix 5 1 3
  ⟨[(238, -1)], 0⟩,
  -- 373 root lower column 239 · Q9ProfileRows.eval_nonneg for .mix 5 1 4
  ⟨[(239, -1)], 0⟩,
  -- 374 root lower column 240 · Q9ProfileRows.eval_nonneg for .mix 5 1 5
  ⟨[(240, -1)], 0⟩,
  -- 375 root lower column 241 · Q9ProfileRows.eval_nonneg for .mix 5 2 1
  ⟨[(241, -1)], 0⟩,
  -- 376 root lower column 242 · Q9ProfileRows.eval_nonneg for .mix 5 2 2
  ⟨[(242, -1)], 0⟩,
  -- 377 root lower column 243 · Q9ProfileRows.eval_nonneg for .mix 5 3 1
  ⟨[(243, -1)], 0⟩,
  -- 378 root lower column 244 · Q9ProfileRows.eval_nonneg for .mix 5 4 1
  ⟨[(244, -1)], 0⟩,
  -- 379 root lower column 246 · Q9ProfileRows.eval_nonneg for .mix 6 1 1
  ⟨[(246, -1)], 0⟩,
  -- 380 root lower column 247 · Q9ProfileRows.eval_nonneg for .mix 6 1 2
  ⟨[(247, -1)], 0⟩,
  -- 381 root lower column 248 · Q9ProfileRows.eval_nonneg for .mix 6 1 3
  ⟨[(248, -1)], 0⟩,
  -- 382 root lower column 249 · Q9ProfileRows.eval_nonneg for .mix 6 1 4
  ⟨[(249, -1)], 0⟩,
  -- 383 root lower column 251 · Q9ProfileRows.eval_nonneg for .mix 6 2 1
  ⟨[(251, -1)], 0⟩,
  -- 384 root lower column 252 · Q9ProfileRows.eval_nonneg for .mix 6 2 2
  ⟨[(252, -1)], 0⟩,
  -- 385 root lower column 253 · Q9ProfileRows.eval_nonneg for .mix 6 3 1
  ⟨[(253, -1)], 0⟩,
  -- 386 root lower column 254 · Q9ProfileRows.eval_nonneg for .mix 6 4 1
  ⟨[(254, -1)], 0⟩,
  -- 387 root lower column 256 · Q9ProfileRows.eval_nonneg for .mix 7 1 1
  ⟨[(256, -1)], 0⟩,
  -- 388 root lower column 257 · Q9ProfileRows.eval_nonneg for .mix 7 1 2
  ⟨[(257, -1)], 0⟩,
  -- 389 root lower column 258 · Q9ProfileRows.eval_nonneg for .mix 7 1 3
  ⟨[(258, -1)], 0⟩,
  -- 390 root lower column 259 · Q9ProfileRows.eval_nonneg for .mix 7 1 4
  ⟨[(259, -1)], 0⟩,
  -- 391 root lower column 261 · Q9ProfileRows.eval_nonneg for .mix 7 2 1
  ⟨[(261, -1)], 0⟩,
  -- 392 root lower column 262 · Q9ProfileRows.eval_nonneg for .mix 7 2 2
  ⟨[(262, -1)], 0⟩,
  -- 393 root lower column 263 · Q9ProfileRows.eval_nonneg for .mix 7 3 1
  ⟨[(263, -1)], 0⟩,
  -- 394 root lower column 264 · Q9ProfileRows.eval_nonneg for .mix 7 4 1
  ⟨[(264, -1)], 0⟩,
  -- 395 root lower column 266 · Q9ProfileRows.eval_nonneg for .mix 8 1 1
  ⟨[(266, -1)], 0⟩,
  -- 396 root lower column 267 · Q9ProfileRows.eval_nonneg for .mix 8 1 2
  ⟨[(267, -1)], 0⟩,
  -- 397 root lower column 268 · Q9ProfileRows.eval_nonneg for .mix 8 1 3
  ⟨[(268, -1)], 0⟩,
  -- 398 root lower column 269 · Q9ProfileRows.eval_nonneg for .mix 8 1 4
  ⟨[(269, -1)], 0⟩,
  -- 399 root lower column 270 · Q9ProfileRows.eval_nonneg for .mix 8 1 5
  ⟨[(270, -1)], 0⟩,
  -- 400 root lower column 271 · Q9ProfileRows.eval_nonneg for .mix 8 2 1
  ⟨[(271, -1)], 0⟩,
  -- 401 root lower column 272 · Q9ProfileRows.eval_nonneg for .mix 8 2 2
  ⟨[(272, -1)], 0⟩,
  -- 402 root lower column 273 · Q9ProfileRows.eval_nonneg for .mix 8 3 1
  ⟨[(273, -1)], 0⟩,
  -- 403 root lower column 274 · Q9ProfileRows.eval_nonneg for .mix 8 4 1
  ⟨[(274, -1)], 0⟩,
  -- 404 root lower column 276 · Q9ProfileRows.eval_nonneg for .mix 10 1 1
  ⟨[(276, -1)], 0⟩,
  -- 405 root lower column 277 · Q9ProfileRows.eval_nonneg for .mix 10 1 2
  ⟨[(277, -1)], 0⟩,
  -- 406 root lower column 278 · Q9ProfileRows.eval_nonneg for .mix 10 1 3
  ⟨[(278, -1)], 0⟩,
  -- 407 root lower column 279 · Q9ProfileRows.eval_nonneg for .mix 10 1 4
  ⟨[(279, -1)], 0⟩,
  -- 408 root lower column 281 · Q9ProfileRows.eval_nonneg for .mix 10 2 1
  ⟨[(281, -1)], 0⟩,
  -- 409 root lower column 282 · Q9ProfileRows.eval_nonneg for .mix 10 2 2
  ⟨[(282, -1)], 0⟩,
  -- 410 root lower column 283 · Q9ProfileRows.eval_nonneg for .mix 10 3 1
  ⟨[(283, -1)], 0⟩,
  -- 411 root lower column 284 · Q9ProfileRows.eval_nonneg for .mix 10 4 1
  ⟨[(284, -1)], 0⟩,
  -- 412 root lower column 286 · Q9ProfileRows.eval_nonneg for .mix 12 1 1
  ⟨[(286, -1)], 0⟩,
  -- 413 root lower column 287 · Q9ProfileRows.eval_nonneg for .mix 12 1 2
  ⟨[(287, -1)], 0⟩,
  -- 414 root lower column 288 · Q9ProfileRows.eval_nonneg for .mix 12 1 3
  ⟨[(288, -1)], 0⟩,
  -- 415 root lower column 289 · Q9ProfileRows.eval_nonneg for .mix 12 1 4
  ⟨[(289, -1)], 0⟩,
  -- 416 root lower column 291 · Q9ProfileRows.eval_nonneg for .mix 12 2 1
  ⟨[(291, -1)], 0⟩,
  -- 417 root lower column 292 · Q9ProfileRows.eval_nonneg for .mix 12 2 2
  ⟨[(292, -1)], 0⟩,
  -- 418 root lower column 293 · Q9ProfileRows.eval_nonneg for .mix 12 3 1
  ⟨[(293, -1)], 0⟩,
  -- 419 root lower column 294 · Q9ProfileRows.eval_nonneg for .mix 12 4 1
  ⟨[(294, -1)], 0⟩,
  -- 420 root lower column 296 · Q9ProfileRows.eval_nonneg for .mix 15 1 1
  ⟨[(296, -1)], 0⟩,
  -- 421 root lower column 297 · Q9ProfileRows.eval_nonneg for .mix 15 1 2
  ⟨[(297, -1)], 0⟩,
  -- 422 root lower column 298 · Q9ProfileRows.eval_nonneg for .mix 15 1 3
  ⟨[(298, -1)], 0⟩,
  -- 423 root lower column 299 · Q9ProfileRows.eval_nonneg for .mix 15 1 4
  ⟨[(299, -1)], 0⟩,
  -- 424 root lower column 301 · Q9ProfileRows.eval_nonneg for .mix 15 2 1
  ⟨[(301, -1)], 0⟩,
  -- 425 root lower column 302 · Q9ProfileRows.eval_nonneg for .mix 15 2 2
  ⟨[(302, -1)], 0⟩,
  -- 426 root lower column 303 · Q9ProfileRows.eval_nonneg for .mix 15 3 1
  ⟨[(303, -1)], 0⟩,
  -- 427 root lower column 304 · Q9ProfileRows.eval_nonneg for .mix 15 4 1
  ⟨[(304, -1)], 0⟩,
  -- 428 root upper column 14 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 14
  ⟨[(14, 1)], 0⟩,
  -- 429 root upper column 16 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 0
  ⟨[(16, 1)], 0⟩,
  -- 430 root upper column 17 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 1
  ⟨[(17, 1)], 0⟩,
  -- 431 root upper column 18 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 2
  ⟨[(18, 1)], 0⟩,
  -- 432 root upper column 20 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 4
  ⟨[(20, 1)], 0⟩,
  -- 433 root upper column 25 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 9
  ⟨[(25, 1)], 0⟩,
  -- 434 root upper column 27 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 11
  ⟨[(27, 1)], 0⟩,
  -- 435 root upper column 29 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 13
  ⟨[(29, 1)], 0⟩,
  -- 436 root upper column 244 · Q9ProfileRows.mix_upper for .mix 5 4 1
  ⟨[(244, 1)], 1⟩
]

private def node5 : Refutation 314 :=
  (.combination [
    (0, 8372127168), (1, 6010936182), (2, 4707332838), (3, 5116077720), (4, 4416114303), (5, 3850422237),
    (6, 19299132), (9, 103931577), (11, 103931577), (12, 84632445), (14, 84632445), (15, 103931577),
    (17, 84632445), (18, 103931577), (20, 175423743), (23, 4392553), (24, 84632445), (26, 114482983),
    (27, 19299132), (30, 175423743), (32, 38598264), (35, 19299132), (36, 175423743), (37, 214022007),
    (38, 194722875), (39, 233321139), (40, 214022007), (41, 84632445), (42, 103931577), (43, 103931577),
    (44, 84632445), (47, 65333313), (48, 84632445), (50, 175423743), (52, 84632445), (53, 103931577),
    (56, 214022007), (57, 38598264), (60, 19299132), (61, 175423743), (62, 19299132), (66, 214022007),
    (67, 233321139), (68, 214022007), (71, 214022007), (72, 233321139), (73, 7489057176), (74, 1160535438),
    (77, 284847138), (78, 386845146), (79, 630489204), (81, 260790786), (82, 260790786), (86, 545637924),
    (87, 647635932), (88, 1260978408), (89, 260790786), (90, 260790786), (92, 545637924), (93, 1176904647),
    (94, 749633940), (99, 24056352), (100, 773690292), (101, 1285034760), (105, 24056352), (106, 773690292),
    (107, 630489204), (108, 126054360), (110, 403214355), (111, 545637924), (113, 487288116), (114, 529268715),
    (117, 529268715), (119, 142423569), (121, 84073761), (122, 386845146), (125, 386845146), (130, 386845146),
    (133, 386845146), (135, 427270707), (137, 369698418), (140, 369698418), (142, 569694276), (146, 141646050),
    (147, 141646050), (149, 511344468), (151, 426493188), (152, 511344468), (153, 511344468), (154, 654545556),
    (157, 654545556), (161, 143201088), (165, 511344468), (168, 487288116), (170, 17146728), (171, 17146728),
    (174, 773690292), (175, 647635932), (177, 17146728), (180, 41203080), (181, 245199096), (182, 1159757919),
    (183, 301993866), (184, 301993866), (185, 58349808), (186, 569694276), (187, 1343384568), (188, 1319328216),
    (190, 243644058), (191, 243644058), (193, 511344468), (194, 630489204), (195, 1260978408), (197, 24792173703),
    (198, 3911328252), (200, 4162216968), (202, 4162216968), (203, 64741683751), (204, 4517419627), (205, 8262747468),
    (206, 1160535438), (207, 3419824095), (208, 62181341811), (209, 4707332838), (210, 9219286890), (212, 58346517645),
    (213, 5058180324), (214, 8649592614), (215, 1319328216), (216, 57989109438), (217, 5116077720), (218, 8649592614),
    (220, 67438884258), (221, 4162216968), (222, 9167846706), (223, 825130476), (224, 3911328252), (226, 54253101834),
    (227, 4220114364), (228, 9452693844), (229, 540283338), (230, 4162216968), (231, 51516001161), (232, 3384248355),
    (233, 6289956252), (234, 1207839528), (235, 3707190009), (237, 65979709704), (238, 5173975116), (239, 8019103410),
    (240, 1949817420), (249, 1724195484), (250, 287365914), (254, 430598142), (257, 143232228), (259, 192991320),
    (261, 192991320), (262, 60940760), (269, 38598264), (270, 38598264), (271, 38598264), (272, 73716345),
    (273, 1471004442), (274, 905320719), (275, 2821902614), (277, 3792524841), (278, 1392452163), (280, 3208356216),
    (282, 3337086492), (284, 2093031792), (286, 1937138598), (287, 1628685414), (288, 1492686666), (292, 1944364104),
    (293, 1683908352), (294, 2456043606), (295, 1394614935), (296, 1331021628), (297, 1314209934), (298, 1531683918),
    (302, 126054360), (304, 143201088), (305, 17146728), (307, 99539024), (308, 99539024), (309, 99539024),
    (310, 14871834), (311, 38598264), (312, 246461418), (313, 38598264), (314, 214022007), (315, 421885161),
    (317, 38598264), (318, 214022007), (319, 421885161), (323, 38598264), (324, 38598264), (326, 38598264),
    (328, 38598264), (330, 246461418), (331, 38598264), (332, 14871834), (333, 214022007), (334, 421885161),
    (335, 38598264), (337, 214022007), (338, 421885161), (344, 529268715), (345, 403214355), (347, 101998008),
    (349, 58349808), (351, 511344468), (353, 654545556), (354, 569694276), (355, 24056352), (360, 17146728),
    (362, 58349808), (364, 2458785627), (365, 9156361560), (366, 4876052144), (367, 595742728), (368, 5941676592),
    (370, 5799477371), (371, 1519167955), (372, 2442593182), (373, 246244431), (374, 14121998514), (375, 8695236465),
    (376, 3268474416), (377, 9219286890), (379, 9414665676), (380, 3987903627), (381, 4707332838), (383, 12316752000),
    (384, 6378939765), (385, 441127530), (387, 8577899892), (388, 2640087657), (389, 4839047784), (390, 2419523892),
    (391, 15348233160), (392, 9906996762), (393, 4465760364), (394, 8649592614), (395, 10232155440), (396, 4790919042),
    (397, 5116077720), (399, 11698085016), (400, 6692455278), (401, 1686825540), (402, 7517585754), (404, 8360998524),
    (405, 3355368786), (406, 5023912032), (407, 2511956016), (408, 13638757428), (409, 6819378714), (412, 9958926402),
    (413, 3139547688), (414, 6279095376), (415, 3139547688), (416, 6289956252), (417, 3144978126), (419, 3874277196),
    (420, 4113547425), (421, 968569299), (422, 1937138598), (423, 968569299), (424, 8881201152), (425, 4440600576),
    (427, 2395273086), (428, 5657043456), (429, 1216442880), (430, 2432885760), (431, 1158545484), (432, 3968416980),
    (433, 4056334974), (434, 4267010421), (435, 5385565260), (436, 5022340272), (437, 3664135242), (438, 4755076056),
    (439, 4696363710)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node5_checked : check (⟨[(280, 1)], 0⟩ :: ⟨[(250, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(265, 1)], 0⟩ :: rows) node5 = true :=
  by decide +kernel

private def node6 : Refutation 314 :=
  (.combination [
    (0, 7354731), (1, 453612), (2, 585660), (3, 564768), (4, 463986), (5, 127860),
    (6, 11198), (7, 11198), (8, 59996), (10, 11198), (11, 48798), (12, 59996),
    (14, 48798), (15, 59996), (16, 22396), (19, 11198), (22, 22396), (25, 11198),
    (28, 37600), (29, 48798), (33, 37600), (34, 48798), (37, 33594), (38, 22396),
    (39, 33594), (40, 22396), (41, 48798), (42, 59996), (43, 48798), (44, 59996),
    (46, 22396), (49, 11198), (51, 22396), (54, 11198), (58, 37600), (59, 48798),
    (63, 37600), (64, 48798), (67, 11198), (69, 22396), (70, 22396), (71, 33594),
    (72, 22396), (73, 489564), (74, 90036), (76, 4644), (77, 22920), (78, 22920),
    (79, 4644), (81, 18276), (82, 18276), (84, 9288), (85, 46740), (87, 41196),
    (89, 13632), (90, 13632), (92, 36066), (93, 76476), (95, 5544), (97, 5544),
    (100, 45840), (102, 486), (103, 486), (104, 10674), (105, 9774), (106, 47226),
    (107, 10674), (108, 4644), (110, 39924), (111, 46740), (114, 39924), (117, 39924),
    (119, 6816), (122, 28464), (125, 28464), (130, 33108), (133, 23820), (135, 29736),
    (138, 22920), (139, 22920), (141, 9288), (143, 45840), (144, 9288), (146, 18276),
    (147, 18276), (150, 46740), (152, 41196), (153, 9288), (156, 45840), (158, 10188),
    (160, 10188), (161, 5544), (164, 5544), (167, 45840), (173, 4644), (175, 4644),
    (176, 4644), (180, 46740), (182, 39924), (183, 22920), (184, 22920), (185, 56028),
    (186, 45840), (188, 56028), (189, 28464), (192, 28464), (197, 1793928), (198, 298104),
    (199, 9744), (200, 298104), (201, 9744), (202, 94266), (203, 4039596), (204, 531174),
    (205, 535332), (206, 91494), (207, 197322), (208, 4254708), (209, 351186), (210, 616152),
    (212, 3296868), (213, 542376), (214, 552564), (215, 49476), (216, 3394008), (217, 564768),
    (218, 588888), (220, 4825236), (221, 317592), (222, 466644), (223, 158796), (224, 298104),
    (225, 9744), (226, 4056243), (227, 531174), (228, 551979), (229, 94266), (230, 94266),
    (231, 1445250), (232, 79434), (233, 217812), (235, 204114), (236, 11724), (237, 3944844),
    (238, 564768), (239, 574956), (240, 60672), (241, 2621448), (243, 436908), (246, 2621448),
    (248, 436908), (249, 40752), (250, 6792), (251, 412860), (252, 68810), (254, 65736),
    (255, 11196), (257, 70140), (272, 46126), (275, 2772), (277, 274254), (280, 60672),
    (281, 9288), (282, 149052), (283, 20805), (285, 66645), (286, 92252), (291, 30936),
    (292, 153696), (293, 148566), (295, 138378), (296, 153696), (298, 138378), (302, 4644),
    (305, 4644), (306, 142388), (308, 142388), (310, 22396), (312, 22396), (314, 142388),
    (315, 22396), (316, 22396), (318, 142388), (319, 22396), (324, 142388), (325, 22396),
    (327, 142388), (329, 22396), (330, 22396), (332, 22396), (333, 119992), (336, 22396),
    (337, 142388), (338, 22396), (339, 1386), (340, 900), (341, 46740), (344, 35280),
    (345, 30636), (346, 35280), (347, 5544), (349, 46740), (350, 10674), (356, 46740),
    (357, 900), (358, 1386), (362, 46740), (363, 5544), (365, 1575732), (366, 1134666),
    (367, 693600), (368, 352344), (370, 1136052), (371, 694986), (372, 696372), (373, 348186),
    (374, 819084), (375, 477186), (376, 135288), (377, 616152), (379, 467898), (380, 126000),
    (381, 116712), (383, 1459788), (384, 956700), (385, 453612), (387, 966888), (388, 463800),
    (389, 473988), (390, 30564), (391, 1694304), (392, 1166088), (393, 637872), (394, 291672),
    (395, 1129536), (396, 601320), (397, 564768), (399, 317592), (400, 158796), (402, 447156),
    (403, 298104), (404, 158796), (408, 1559100), (409, 1101387), (410, 643674), (411, 280227),
    (412, 1122192), (413, 664479), (414, 685284), (415, 342642), (416, 317736), (417, 192176),
    (418, 66616), (419, 217812), (420, 238302), (421, 112742), (422, 158868), (423, 79434),
    (424, 1895040), (425, 1380756), (426, 866472), (427, 412860), (428, 1390944), (429, 876660),
    (430, 886848), (431, 443424), (432, 236504), (433, 163884), (434, 243618), (435, 457770),
    (436, 238974), (437, 163884), (438, 457770), (439, 245766), (440, 234474)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node6_checked : check (⟨[(280, -1)], -1⟩ :: ⟨[(250, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(265, 1)], 0⟩ :: rows) node6 = true :=
  by decide +kernel

private def node4 : Refutation 314 :=
  .split 280 0 node5 node6

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node4_checked : check (⟨[(250, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(265, 1)], 0⟩ :: rows) node4 = true :=
  Bool.and_eq_true_iff.mpr ⟨node5_checked, node6_checked⟩

private def node7 : Refutation 314 :=
  (.combination [
    (0, 5937318), (1, 409440), (2, 390432), (3, 362850), (4, 205467), (5, 15530),
    (6, 15530), (7, 14276), (8, 15530), (10, 15530), (11, 31060), (13, 15530),
    (14, 31060), (15, 14276), (17, 1254), (21, 14276), (23, 1254), (26, 15530),
    (31, 15530), (36, 45336), (37, 29806), (38, 45336), (39, 29806), (41, 15530),
    (42, 31060), (43, 33143), (44, 31060), (46, 1254), (48, 14276), (51, 1254),
    (52, 16784), (54, 31060), (59, 15530), (63, 15530), (64, 31060), (66, 15530),
    (68, 14276), (69, 14276), (70, 29806), (71, 14276), (72, 432735), (73, 115482),
    (75, 54213), (76, 32153), (77, 37308), (83, 54213), (84, 11434), (85, 24237),
    (86, 37308), (87, 20586), (90, 54213), (91, 9820), (92, 100914), (94, 3518),
    (96, 3518), (97, 28362), (98, 28635), (101, 22333), (102, 22333), (103, 80064),
    (104, 54486), (105, 80064), (106, 5448), (109, 117819), (111, 37308), (113, 52576),
    (116, 63606), (117, 1637), (121, 74636), (123, 33790), (129, 20423), (132, 20423),
    (134, 75336), (136, 20586), (139, 20586), (140, 33627), (141, 15085), (142, 16722),
    (148, 74799), (150, 15268), (151, 37308), (153, 3518), (156, 3518), (157, 33810),
    (158, 49221), (161, 16885), (162, 16885), (164, 74616), (165, 49038), (166, 74616),
    (172, 54213), (173, 57894), (175, 37308), (178, 16905), (179, 15268), (181, 26298),
    (182, 33790), (183, 33790), (184, 108426), (185, 65943), (186, 74616), (188, 20423),
    (191, 20423), (192, 11730), (196, 1768325), (197, 281034), (198, 17613), (199, 298647),
    (201, 209229), (202, 4357251), (203, 405678), (204, 445800), (205, 182481), (206, 205467),
    (207, 4110516), (208, 409440), (209, 623553), (211, 4195374), (212, 498858), (213, 656643),
    (215, 3642303), (216, 498858), (217, 494004), (218, 54213), (219, 4888603), (220, 362850),
    (221, 526300), (222, 160839), (223, 202435), (225, 3488571), (226, 373728), (227, 364749),
    (228, 140274), (229, 216549), (230, 2948010), (231, 331790), (232, 308495), (233, 119305),
    (234, 189937), (235, 115462), (236, 4219095), (237, 452268), (238, 494004), (239, 162639),
    (241, 1178694), (242, 196449), (243, 1223838), (244, 203973), (246, 166944), (247, 27824),
    (255, 39270), (256, 62120), (257, 17613), (259, 36175), (260, 48673), (266, 31060),
    (267, 31060), (270, 13447), (271, 8512), (272, 4611), (274, 26748), (275, 11030),
    (276, 205467), (277, 116049), (278, 108426), (279, 61836), (281, 122278), (283, 9544),
    (290, 11385), (291, 63009), (292, 74466), (294, 51040), (295, 4288), (296, 35156),
    (297, 33324), (304, 37308), (305, 59612), (307, 59612), (308, 31060), (309, 62120),
    (311, 62120), (312, 31060), (313, 59612), (314, 62120), (315, 45336), (317, 59612),
    (318, 62120), (319, 31060), (320, 17613), (321, 31060), (323, 28552), (324, 14276),
    (326, 9990), (328, 14276), (329, 31060), (332, 14276), (333, 16784), (335, 14276),
    (336, 59612), (337, 62120), (341, 1637), (344, 15268), (345, 52576), (346, 42483),
    (347, 33810), (348, 108426), (349, 5448), (351, 20586), (357, 5448), (358, 1637),
    (364, 527826), (365, 291255), (366, 54684), (367, 80838), (369, 304629), (370, 68058),
    (371, 81432), (372, 40716), (373, 1228320), (374, 810234), (375, 392148), (376, 590463),
    (378, 818880), (379, 400794), (380, 409440), (382, 1995432), (383, 1454838), (384, 914244),
    (385, 721797), (386, 1496574), (387, 955980), (388, 997716), (389, 498858), (390, 1279722),
    (391, 901767), (392, 523812), (393, 385578), (394, 835077), (395, 457122), (396, 390432),
    (398, 486366), (399, 243183), (401, 284490), (402, 79868), (403, 284355), (404, 41172),
    (405, 82344), (406, 41172), (407, 560088), (408, 345157), (409, 130226), (410, 84201),
    (411, 326634), (412, 111703), (413, 93180), (415, 518150), (416, 328960), (417, 139770),
    (418, 69885), (419, 305665), (420, 116475), (421, 93180), (423, 833238), (424, 501873),
    (425, 170508), (426, 1782), (427, 543609), (428, 212244), (429, 253980), (430, 126990),
    (431, 119750), (432, 148495), (433, 244822), (434, 262422), (435, 345087), (436, 305099),
    (437, 236223), (438, 288953)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node7_checked : check (⟨[(250, -1)], -1⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(265, 1)], 0⟩ :: rows) node7 = true :=
  by decide +kernel

private def node3 : Refutation 314 :=
  .split 250 0 node4 node7

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node3_checked : check (⟨[(245, 1)], 0⟩ :: ⟨[(265, 1)], 0⟩ :: rows) node3 = true :=
  Bool.and_eq_true_iff.mpr ⟨node4_checked, node7_checked⟩

private def node8 : Refutation 314 :=
  (.combination [
    (0, 606615624), (1, 38146680), (2, 43897968), (3, 32581188), (6, 1886130), (9, 1886130),
    (10, 1886130), (11, 1641618), (12, 1886130), (13, 1886130), (18, 2858328), (19, 1641618),
    (20, 262944), (24, 2595384), (26, 1886130), (27, 1886130), (28, 2858328), (29, 1641618),
    (30, 972198), (32, 1886130), (35, 2858328), (36, 2858328), (37, 2858328), (38, 2858328),
    (39, 244512), (40, 244512), (41, 1886130), (42, 1886130), (43, 1641618), (44, 1641618),
    (47, 1641618), (48, 1216710), (53, 1641618), (54, 2858328), (56, 244512), (57, 244512),
    (59, 1216710), (61, 1886130), (62, 1886130), (63, 1641618), (64, 2858328), (65, 2858328),
    (66, 2858328), (69, 2858328), (70, 2858328), (71, 65272482), (72, 18214764), (73, 2707742),
    (74, 505006), (75, 406408), (76, 1382542), (77, 505006), (79, 3015552), (80, 307810),
    (82, 3520558), (84, 1557876), (85, 4398094), (86, 7801376), (89, 197196), (91, 10205061),
    (92, 197196), (93, 98598), (94, 1864084), (98, 1755072), (99, 1755072), (100, 3114150),
    (101, 406408), (102, 1755072), (103, 3520558), (104, 8180568), (105, 1755072), (106, 877536),
    (108, 8449989), (110, 197196), (111, 2840218), (112, 4090284), (115, 8822519), (121, 2236614),
    (123, 471128), (124, 6425496), (126, 2643022), (127, 1755072), (128, 976134), (131, 3683876),
    (133, 8252793), (135, 1573076), (138, 4280818), (140, 181996), (141, 3022214), (144, 3015552),
    (145, 307810), (147, 7801376), (149, 1557876), (150, 4398094), (151, 3520558), (153, 1359078),
    (155, 1348664), (157, 6046304), (159, 98598), (161, 1864084), (163, 1755072), (165, 1755072),
    (167, 505006), (170, 3212748), (172, 5158354), (174, 877536), (177, 2840218), (179, 197196),
    (180, 8449989), (181, 5449362), (182, 2741620), (183, 6425496), (184, 9068518), (185, 8180568),
    (186, 6425496), (188, 2236614), (190, 471128), (191, 2643022), (192, 1755072), (193, 6425496),
    (195, 227551338), (196, 38239578), (198, 38239578), (200, 23111880), (201, 580605012), (202, 47282184),
    (203, 64110600), (204, 19433988), (205, 38239578), (206, 507609531), (207, 95598945), (208, 83616813),
    (210, 594858636), (211, 52472952), (212, 64988136), (213, 23226876), (214, 508474800), (215, 52472952),
    (216, 68200884), (217, 7163136), (218, 618399720), (219, 43164432), (220, 73195920), (221, 16576968),
    (222, 38239578), (224, 182977038), (225, 10945590), (226, 23318016), (227, 3410724), (228, 23111880),
    (229, 583153410), (230, 43164432), (231, 66787500), (232, 17645038), (233, 38239578), (234, 7501008),
    (235, 594858636), (236, 52472952), (237, 64988136), (238, 23226876), (240, 11084832), (241, 1847472),
    (245, 11084832), (246, 1847472), (251, 9469308), (254, 9469308), (260, 262944), (261, 16261461),
    (262, 19119789), (270, 3204210), (271, 341946), (273, 12621312), (274, 2024493), (276, 6495984),
    (278, 16843068), (280, 20020992), (282, 8248284), (284, 15748712), (285, 6495984), (290, 18706992),
    (291, 9463140), (292, 3706152), (293, 12983698), (294, 18706992), (295, 3706152), (296, 12983698),
    (298, 2707742), (299, 4670424), (300, 3585278), (302, 4670424), (303, 3585278), (304, 3772260),
    (305, 262944), (306, 4035204), (307, 262944), (309, 2858328), (310, 2858328), (311, 2858328),
    (312, 6630588), (313, 2858328), (316, 6630588), (317, 2858328), (319, 1641618), (320, 1641618),
    (321, 1641618), (322, 3772260), (324, 1641618), (325, 3772260), (326, 1641618), (329, 1641618),
    (331, 4988970), (332, 1216710), (335, 6630588), (336, 2858328), (342, 3585278), (343, 2707742),
    (344, 3585278), (349, 1375880), (350, 1375880), (357, 2840218), (362, 12170652), (363, 64110600),
    (364, 32055300), (366, 25242624), (368, 36262404), (369, 4207104), (370, 8414208), (372, 328393773),
    (373, 244776960), (374, 161160147), (375, 77543334), (377, 232794828), (378, 149178015), (379, 137195883),
    (380, 41596938), (381, 70530552), (382, 35265276), (384, 7449552), (385, 41284476), (386, 6019200),
    (387, 12038400), (388, 6019200), (389, 128766312), (390, 84571632), (391, 40376952), (392, 53874612),
    (393, 83456496), (394, 39261816), (395, 38146680), (397, 73195920), (398, 36597960), (400, 40041984),
    (402, 46608456), (403, 10010496), (404, 20020992), (405, 10010496), (406, 23318016), (407, 11659008),
    (409, 16496568), (410, 15783150), (411, 4124142), (412, 8248284), (413, 4124142), (414, 66787500),
    (415, 33393750), (417, 31497424), (418, 41268106), (419, 7874356), (420, 15748712), (421, 7874356),
    (422, 70530552), (423, 35265276), (425, 7449552), (426, 41284476), (427, 6019200), (428, 12038400),
    (429, 6019200), (430, 7094712), (431, 25787624), (432, 37237965), (433, 27027924), (434, 40955719),
    (435, 25787624), (436, 27027924), (437, 40955719)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node8_checked : check (⟨[(245, -1)], -1⟩ :: ⟨[(265, 1)], 0⟩ :: rows) node8 = true :=
  by decide +kernel

private def node2 : Refutation 314 :=
  .split 245 0 node3 node8

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node2_checked : check (⟨[(265, 1)], 0⟩ :: rows) node2 = true :=
  Bool.and_eq_true_iff.mpr ⟨node3_checked, node8_checked⟩

private def node9 : Refutation 314 :=
  (.combination [
    (0, 20643), (1, 1644), (2, 1488), (5, 26), (6, 26), (8, 26),
    (9, 26), (11, 26), (12, 26), (34, 26), (35, 26), (36, 26),
    (37, 26), (38, 26), (39, 26), (40, 26), (41, 26), (64, 26),
    (65, 26), (68, 26), (69, 26), (70, 2874), (73, 694), (74, 66),
    (75, 66), (76, 694), (77, 434), (80, 290), (86, 208), (87, 260),
    (88, 1192), (91, 1192), (92, 368), (94, 368), (95, 52), (97, 132),
    (98, 132), (99, 274), (100, 274), (101, 1336), (102, 80), (103, 132),
    (104, 1336), (105, 368), (106, 368), (107, 52), (108, 132), (110, 132),
    (112, 274), (113, 274), (115, 1336), (116, 132), (117, 80), (118, 1336),
    (119, 434), (122, 434), (124, 52), (128, 208), (129, 208), (131, 1336),
    (133, 1336), (135, 260), (136, 260), (138, 1244), (139, 132), (140, 132),
    (141, 1244), (142, 434), (145, 290), (152, 194), (153, 194), (155, 1256),
    (157, 1256), (158, 368), (161, 368), (162, 132), (164, 132), (165, 52),
    (167, 194), (168, 194), (170, 1256), (172, 1256), (173, 368), (175, 368),
    (176, 132), (177, 132), (179, 52), (180, 260), (181, 260), (182, 1388),
    (183, 132), (184, 132), (185, 1388), (186, 434), (189, 434), (193, 52),
    (194, 9344), (195, 1566), (197, 1566), (199, 1488), (200, 23922), (201, 1644),
    (202, 2310), (203, 822), (204, 1488), (205, 23922), (206, 1644), (207, 2310),
    (208, 822), (209, 25476), (210, 1722), (211, 4176), (212, 86), (213, 33907),
    (214, 2745), (215, 4922), (216, 728), (217, 24282), (218, 1566), (219, 2358),
    (220, 780), (221, 1566), (223, 20826), (224, 1644), (225, 2292), (226, 714),
    (227, 1488), (228, 20826), (229, 1644), (230, 2292), (231, 714), (232, 1488),
    (233, 150), (234, 25476), (235, 1722), (236, 4176), (237, 86), (239, 936),
    (240, 156), (241, 936), (242, 156), (244, 936), (245, 156), (246, 936),
    (247, 156), (262, 341), (263, 341), (269, 342), (270, 342), (272, 666),
    (274, 666), (275, 1324), (279, 786), (281, 432), (283, 432), (284, 1324),
    (285, 630), (286, 126), (287, 126), (290, 626), (296, 144), (297, 52),
    (300, 144), (303, 52), (305, 52), (307, 52), (309, 52), (311, 52),
    (312, 52), (315, 52), (316, 52), (321, 52), (324, 52), (327, 52),
    (329, 52), (330, 52), (331, 52), (334, 52), (335, 52), (337, 12),
    (340, 12), (354, 12), (358, 12), (361, 798), (362, 1644), (363, 822),
    (365, 1998), (366, 1332), (367, 822), (371, 1644), (372, 822), (374, 1998),
    (375, 1332), (376, 822), (380, 6372), (381, 3606), (382, 840), (383, 2132),
    (384, 4736), (385, 1970), (386, 3100), (387, 1550), (388, 15320), (389, 11126),
    (390, 6932), (391, 3466), (392, 13303), (393, 9109), (394, 11286), (395, 9997),
    (396, 1584), (397, 792), (399, 2346), (400, 1548), (401, 798), (402, 6),
    (403, 12), (404, 6), (405, 2292), (406, 1146), (408, 864), (409, 1362),
    (410, 216), (411, 432), (412, 216), (413, 2292), (414, 1146), (416, 864),
    (417, 1362), (418, 216), (419, 432), (420, 216), (421, 6372), (422, 3606),
    (423, 840), (424, 2132), (425, 4736), (426, 1970), (427, 3100), (428, 1550),
    (429, 1572), (430, 2610), (431, 684), (432, 2806), (433, 2806), (434, 2610),
    (435, 2806), (436, 2806)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node9_checked : check (⟨[(265, -1)], -1⟩ :: rows) node9 = true :=
  by decide +kernel

private def certificate : Refutation 314 :=
  .split 265 0 node2 node9

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem checked : check (rows) certificate = true :=
  Bool.and_eq_true_iff.mpr ⟨node2_checked, node9_checked⟩

private theorem no_profile (x : Fin 314 → ℤ) (h : ∀ r ∈ rows, lhs x r ≤ r.rhs) : False :=
  false_of_checked x rows certificate checked h

open D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
open Q9DisconnectedRowCatalogue

def layout : Bool → Finset Q9MonochromaticProfiles.Mask
  | false => {0, 1, 2, 4, 9, 11, 13}
  | true => {14}

private def exposures : List (Bool × Q9MonochromaticProfiles.Mask) := [(false, 0), (false, 1), (false, 2), (false, 4), (false, 9), (false, 11), (false, 13), (true, 14)]

private def columns : Vector Q9ProfileRows.Variable 314 :=
  ⟨profileColumns layout exposures, by decide +kernel⟩

private def specs : List Spec := [
  .chosenSum false true,
  .oppositeSum false true,
  .freeSum false true,
  .edgeSum false 0 true,
  .edgeSum false 1 false,
  .edgeSum false 2 false,
  .edgeSum false 3 true,
  .chosenDegree false 0 false,
  .oppositeDegree false 0 true,
  .edgeTarget false 0 3,
  .chosenDegree false 1 false,
  .oppositeDegree false 1 true,
  .chosenDegree false 2 true,
  .chosenDegree false 2 false,
  .oppositeDegree false 2 true,
  .oppositeDegree false 2 false,
  .edgeTarget false 2 2,
  .edgeTarget false 2 3,
  .chosenDegree false 3 true,
  .chosenDegree false 3 false,
  .oppositeDegree false 3 true,
  .oppositeDegree false 3 false,
  .edgeSource false 3 2,
  .chosenDegree false 4 true,
  .chosenDegree false 4 false,
  .oppositeDegree false 4 true,
  .edgeTarget false 4 1,
  .edgeTarget false 4 3,
  .chosenDegree false 5 true,
  .chosenDegree false 5 false,
  .oppositeDegree false 5 true,
  .oppositeDegree false 5 false,
  .edgeSource false 5 1,
  .chosenDegree false 6 true,
  .oppositeDegree false 6 false,
  .chosenDegree false 7 true,
  .oppositeDegree false 7 false,
  .chosenDegree false 8 false,
  .oppositeDegree false 8 true,
  .chosenDegree false 9 false,
  .oppositeDegree false 9 true,
  .edgeTarget false 9 0,
  .chosenDegree false 10 true,
  .chosenDegree false 10 false,
  .oppositeDegree false 10 true,
  .oppositeDegree false 10 false,
  .edgeTarget false 10 2,
  .chosenDegree false 11 true,
  .chosenDegree false 11 false,
  .oppositeDegree false 11 true,
  .oppositeDegree false 11 false,
  .edgeTarget false 11 0,
  .edgeTarget false 11 2,
  .chosenDegree false 12 true,
  .chosenDegree false 12 false,
  .oppositeDegree false 12 true,
  .oppositeDegree false 12 false,
  .edgeTarget false 12 1,
  .chosenDegree false 13 true,
  .chosenDegree false 13 false,
  .oppositeDegree false 13 true,
  .edgeTarget false 13 0,
  .edgeTarget false 13 1,
  .chosenDegree false 14 true,
  .oppositeDegree false 14 false,
  .edgeSource false 14 0,
  .edgeSource false 14 3,
  .chosenDegree false 15 true,
  .oppositeDegree false 15 false,
  .chosenSum true true,
  .oppositeSum true true,
  .freeSum true false,
  .edgeSum true 0 true,
  .edgeSum true 1 true,
  .edgeSum true 2 true,
  .edgeSum true 3 true,
  .chosenDegree true 0 true,
  .chosenDegree true 0 false,
  .oppositeDegree true 0 true,
  .oppositeDegree true 0 false,
  .edgeTarget true 0 0,
  .edgeSource true 0 1,
  .edgeTarget true 0 1,
  .edgeTarget true 0 2,
  .edgeSource true 0 3,
  .chosenDegree true 1 false,
  .oppositeDegree true 1 true,
  .edgeTarget true 1 0,
  .edgeSource true 1 1,
  .edgeSource true 1 2,
  .edgeTarget true 1 3,
  .chosenDegree true 2 true,
  .oppositeDegree true 2 true,
  .oppositeDegree true 2 false,
  .edgeSource true 2 0,
  .edgeTarget true 2 1,
  .edgeSource true 2 2,
  .edgeSource true 2 3,
  .chosenDegree true 3 false,
  .oppositeDegree true 3 true,
  .edgeTarget true 3 0,
  .edgeTarget true 3 1,
  .edgeSource true 3 2,
  .edgeTarget true 3 3,
  .chosenDegree true 4 true,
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
  .edgeTarget true 5 3,
  .chosenDegree true 6 true,
  .chosenDegree true 6 false,
  .oppositeDegree true 6 true,
  .oppositeDegree true 6 false,
  .edgeSource true 6 0,
  .edgeTarget true 6 0,
  .edgeTarget true 6 1,
  .edgeTarget true 6 2,
  .chosenDegree true 7 true,
  .chosenDegree true 7 false,
  .oppositeDegree true 7 true,
  .oppositeDegree true 7 false,
  .edgeSource true 7 0,
  .edgeTarget true 7 1,
  .edgeSource true 7 3,
  .chosenDegree true 8 true,
  .chosenDegree true 8 false,
  .oppositeDegree true 8 true,
  .oppositeDegree true 8 false,
  .edgeTarget true 8 0,
  .edgeSource true 8 1,
  .edgeSource true 8 2,
  .edgeTarget true 8 3,
  .chosenDegree true 9 true,
  .chosenDegree true 9 false,
  .oppositeDegree true 9 true,
  .oppositeDegree true 9 false,
  .edgeSource true 9 0,
  .edgeSource true 9 1,
  .edgeTarget true 9 1,
  .edgeTarget true 9 2,
  .edgeTarget true 9 3,
  .chosenDegree true 10 true,
  .chosenDegree true 10 false,
  .oppositeDegree true 10 true,
  .oppositeDegree true 10 false,
  .edgeTarget true 10 0,
  .edgeTarget true 10 1,
  .edgeTarget true 10 3,
  .chosenDegree true 11 true,
  .chosenDegree true 11 false,
  .oppositeDegree true 11 true,
  .oppositeDegree true 11 false,
  .edgeSource true 11 0,
  .edgeTarget true 11 1,
  .edgeSource true 11 2,
  .edgeSource true 11 3,
  .chosenDegree true 12 true,
  .chosenDegree true 12 false,
  .oppositeDegree true 12 true,
  .oppositeDegree true 12 false,
  .edgeTarget true 12 0,
  .edgeTarget true 12 2,
  .edgeTarget true 12 3,
  .chosenDegree true 13 true,
  .oppositeDegree true 13 true,
  .oppositeDegree true 13 false,
  .edgeSource true 13 0,
  .edgeSource true 13 1,
  .edgeTarget true 13 2,
  .edgeSource true 13 3,
  .chosenDegree true 14 false,
  .oppositeDegree true 14 true,
  .edgeTarget true 14 0,
  .edgeTarget true 14 1,
  .edgeTarget true 14 2,
  .edgeTarget true 14 3,
  .chosenDegree true 15 true,
  .chosenDegree true 15 false,
  .oppositeDegree true 15 true,
  .oppositeDegree true 15 false,
  .edgeTarget true 15 1,
  .edgeTarget true 15 2,
  .edgeSource true 15 3,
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
  .totalCap 11,
  .mixedOneHot 12 false,
  .mixedChosen false 12 false,
  .mixedChosen true 12 false,
  .mixedOpposite 12,
  .totalCap 13,
  .totalCap 14,
  .mixedOneHot 15 false,
  .mixedChosen false 15 false,
  .mixedChosen true 15 false,
  .mixedOpposite 15,
  .exposureLink false 2 3,
  .exposureLink false 2 2,
  .exposureCap false 2,
  .exposureLink false 4 1,
  .exposureCap false 4,
  .exposureLink false 11 0,
  .exposureLink false 11 2,
  .exposureCap false 11,
  .exposureLink false 13 1,
  .exposureCap false 13,
  .exposureLink true 14 3,
  .exposureCap true 14,
  .midpointJoint 2 14 10 3 2,
  .midpointJoint 4 14 12 3 1,
  .midpointJoint 4 14 6 1 3,
  .midpointJoint 11 14 10 0 2,
  .midpointJoint 13 14 12 0 1,
  .edgeOverlap false 1 3,
  .edgeOverlap false 4 2,
  .edgeOverlap false 11 1,
  .edgeOverlap false 13 2,
  .mixedFiveOpposite false 3,
  .mixedFree false 5,
  .mixedFiveOpposite false 5,
  .mixedFree false 7,
  .mixedFiveOpposite false 7,
  .mixedFree false 10,
  .mixedFree false 12,
  .mixedFree false 15,
  .exposedFree false 0 3,
  .exposedFree false 9 0,
  .crossOpposite true 14 1,
  .crossOpposite true 14 2,
  .crossOpposite true 14 3,
  .receiver true 3,
  .mixedFree true 5,
  .receiver true 5,
  .receiver true 6,
  .mixedFiveOpposite true 6,
  .receiver true 7,
  .mixedFiveOpposite true 7,
  .receiver true 8,
  .mixedFree true 10,
  .receiver true 10,
  .mixedFiveOpposite true 10,
  .receiver true 12,
  .receiver true 15,
  .exposedForeign true 14 0,
  .chosenLowerMixed true 3,
  .chosenLowerMixed true 5,
  .nonneg (.opposite false 14),
  .nonneg (.opposite true 0),
  .nonneg (.opposite true 1),
  .nonneg (.opposite true 2),
  .nonneg (.opposite true 4),
  .nonneg (.opposite true 9),
  .nonneg (.opposite true 11),
  .nonneg (.opposite true 13),
  .nonneg (.free true 0),
  .nonneg (.free true 1),
  .nonneg (.free true 2),
  .nonneg (.free true 4),
  .nonneg (.free true 9),
  .nonneg (.free true 11),
  .nonneg (.free true 13),
  .nonneg (.edge false 2 1),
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
  .nonneg (.edge false 8 0),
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
  .nonneg (.edge false 13 2),
  .nonneg (.edge false 14 1),
  .nonneg (.edge false 14 2),
  .nonneg (.edge false 14 3),
  .nonneg (.edge false 15 0),
  .nonneg (.edge false 15 1),
  .nonneg (.edge false 15 2),
  .nonneg (.edge true 2 0),
  .nonneg (.edge true 2 1),
  .nonneg (.edge true 2 3),
  .nonneg (.edge true 4 1),
  .nonneg (.edge true 4 2),
  .nonneg (.edge true 5 0),
  .nonneg (.edge true 5 2),
  .nonneg (.edge true 5 3),
  .nonneg (.edge true 6 1),
  .nonneg (.edge true 6 2),
  .nonneg (.edge true 6 3),
  .nonneg (.edge true 7 2),
  .nonneg (.edge true 8 0),
  .nonneg (.edge true 8 3),
  .nonneg (.edge true 10 0),
  .nonneg (.edge true 10 2),
  .nonneg (.edge true 10 3),
  .nonneg (.edge true 11 0),
  .nonneg (.edge true 11 1),
  .nonneg (.edge true 11 3),
  .nonneg (.edge true 12 1),
  .nonneg (.edge true 13 0),
  .nonneg (.edge true 13 2),
  .nonneg (.edge true 15 0),
  .nonneg (.edge true 15 1),
  .directionLower true,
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
  .nonneg (.mix 5 1 5),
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
  .chosenZero false 14,
  .chosenZero true 0,
  .chosenZero true 1,
  .chosenZero true 2,
  .chosenZero true 4,
  .chosenZero true 9,
  .chosenZero true 11,
  .chosenZero true 13,
  .mixUpper 5 4 1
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

end Q9DisconnectedEightReplay42
