/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9DisconnectedEightReplay52
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact integer refutation for a disconnected eight-pure representative. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9IntegerProfileReplay
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9DisconnectedRowCatalogue

-- Generated from disconnected-exact.jsonl line 52 by generate.py.
-- Pure false masks [0, 1, 2] and pure true masks [7, 11, 12, 13, 14].
-- Row comments name the source and its explicit colour, mask and axis arguments.
-- Lean checks the annotations against the exact sparse rows and layout.

/-! Verified row and integer certificates for a transverse orbit representative. -/

set_option autoImplicit false

namespace Q9DisconnectedEightReplay52
open D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9IntegerProfileReplay

private def rows : List (Row 314) := [
  -- 0 matrix[0] lower · Q9ProfileRows.chosen_sum(false) [equality, right ≤ left]
  ⟨[(0, -1), (1, -1), (2, -1), (3, -1), (4, -1), (5, -1), (6, -1), (7, -1), (8, -1), (9, -1), (10, -1), (11, -1), (12, -1), (13, -1), (14, -1), (15, -1), (224, 3)], 0⟩,
  -- 1 matrix[1] lower · Q9ProfileRows.opposite_sum(false) [equality, right ≤ left]
  ⟨[(32, -1), (33, -1), (34, -1), (35, -1), (36, -1), (37, -1), (38, -1), (39, -1), (40, -1), (41, -1), (42, -1), (43, -1), (44, -1), (45, -1), (46, -1), (47, -1), (224, 3)], 0⟩,
  -- 2 matrix[5] lower · Q9ProfileRows.edge_sum(false, 2) [equality, right ≤ left]
  ⟨[(98, -1), (102, -1), (106, -1), (110, -1), (114, -1), (118, -1), (122, -1), (126, -1), (130, -1), (134, -1), (138, -1), (142, -1), (146, -1), (150, -1), (154, -1), (158, -1), (224, 1)], 0⟩,
  -- 3 matrix[6] lower · Q9ProfileRows.edge_sum(false, 3) [equality, right ≤ left]
  ⟨[(99, -1), (103, -1), (107, -1), (111, -1), (115, -1), (119, -1), (123, -1), (127, -1), (131, -1), (135, -1), (139, -1), (143, -1), (147, -1), (151, -1), (155, -1), (159, -1), (224, 1)], 0⟩,
  -- 4 matrix[7] upper · Q9ProfileRows.chosen_degree(false, 0) [equality, left ≤ right]
  ⟨[(0, 3), (64, -1), (96, -1), (97, -1), (98, -1), (99, -1)], 0⟩,
  -- 5 matrix[8] lower · Q9ProfileRows.opposite_degree(false, 0) [equality, right ≤ left]
  ⟨[(32, -3), (64, 1), (100, 1), (105, 1), (114, 1), (131, 1)], 0⟩,
  -- 6 matrix[18] upper · Q9ProfileRows.edge_target(false, 0, 2)
  ⟨[(36, -1), (98, 1)], 0⟩,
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
  -- 18 matrix[61] upper · Q9ProfileRows.chosen_degree(false, 3) [equality, left ≤ right]
  ⟨[(3, 3), (67, -1), (108, -1), (109, -1), (110, -1), (111, -1)], 0⟩,
  -- 19 matrix[62] lower · Q9ProfileRows.opposite_degree(false, 3) [equality, right ≤ left]
  ⟨[(35, -3), (67, 1), (101, 1), (104, 1), (126, 1), (143, 1)], 0⟩,
  -- 20 matrix[72] upper · Q9ProfileRows.edge_target(false, 3, 2)
  ⟨[(39, -1), (110, 1)], 0⟩,
  -- 21 matrix[75] upper · Q9ProfileRows.edge_source(false, 3, 3)
  ⟨[(3, -1), (111, 1)], 0⟩,
  -- 22 matrix[76] upper · Q9ProfileRows.edge_target(false, 3, 3)
  ⟨[(43, -1), (111, 1)], 0⟩,
  -- 23 matrix[79] lower · Q9ProfileRows.chosen_degree(false, 4) [equality, right ≤ left]
  ⟨[(4, -3), (68, 1), (112, 1), (113, 1), (114, 1), (115, 1)], 0⟩,
  -- 24 matrix[80] upper · Q9ProfileRows.opposite_degree(false, 4) [equality, left ≤ right]
  ⟨[(36, 3), (68, -1), (98, -1), (116, -1), (121, -1), (147, -1)], 0⟩,
  -- 25 matrix[94] upper · Q9ProfileRows.edge_target(false, 4, 3)
  ⟨[(44, -1), (115, 1)], 0⟩,
  -- 26 matrix[97] lower · Q9ProfileRows.chosen_degree(false, 5) [equality, right ≤ left]
  ⟨[(5, -3), (69, 1), (116, 1), (117, 1), (118, 1), (119, 1)], 0⟩,
  -- 27 matrix[98] upper · Q9ProfileRows.opposite_degree(false, 5) [equality, left ≤ right]
  ⟨[(37, 3), (69, -1), (102, -1), (112, -1), (125, -1), (151, -1)], 0⟩,
  -- 28 matrix[112] upper · Q9ProfileRows.edge_target(false, 5, 3)
  ⟨[(45, -1), (119, 1)], 0⟩,
  -- 29 matrix[115] lower · Q9ProfileRows.chosen_degree(false, 6) [equality, right ≤ left]
  ⟨[(6, -3), (70, 1), (120, 1), (121, 1), (122, 1), (123, 1)], 0⟩,
  -- 30 matrix[116] upper · Q9ProfileRows.opposite_degree(false, 6) [equality, left ≤ right]
  ⟨[(38, 3), (70, -1), (106, -1), (113, -1), (124, -1), (155, -1)], 0⟩,
  -- 31 matrix[130] upper · Q9ProfileRows.edge_target(false, 6, 3)
  ⟨[(46, -1), (123, 1)], 0⟩,
  -- 32 matrix[133] lower · Q9ProfileRows.chosen_degree(false, 7) [equality, right ≤ left]
  ⟨[(7, -3), (71, 1), (124, 1), (125, 1), (126, 1), (127, 1)], 0⟩,
  -- 33 matrix[134] upper · Q9ProfileRows.opposite_degree(false, 7) [equality, left ≤ right]
  ⟨[(39, 3), (71, -1), (110, -1), (117, -1), (120, -1), (159, -1)], 0⟩,
  -- 34 matrix[135] upper · Q9ProfileRows.edge_source(false, 7, 0)
  ⟨[(7, -1), (124, 1)], 0⟩,
  -- 35 matrix[139] upper · Q9ProfileRows.edge_source(false, 7, 1)
  ⟨[(7, -1), (125, 1)], 0⟩,
  -- 36 matrix[143] upper · Q9ProfileRows.edge_source(false, 7, 2)
  ⟨[(7, -1), (126, 1)], 0⟩,
  -- 37 matrix[147] upper · Q9ProfileRows.edge_source(false, 7, 3)
  ⟨[(7, -1), (127, 1)], 0⟩,
  -- 38 matrix[151] upper · Q9ProfileRows.chosen_degree(false, 8) [equality, left ≤ right]
  ⟨[(8, 3), (72, -1), (128, -1), (129, -1), (130, -1), (131, -1)], 0⟩,
  -- 39 matrix[152] lower · Q9ProfileRows.opposite_degree(false, 8) [equality, right ≤ left]
  ⟨[(40, -3), (72, 1), (99, 1), (132, 1), (137, 1), (146, 1)], 0⟩,
  -- 40 matrix[162] upper · Q9ProfileRows.edge_target(false, 8, 2)
  ⟨[(44, -1), (130, 1)], 0⟩,
  -- 41 matrix[165] upper · Q9ProfileRows.edge_source(false, 8, 3)
  ⟨[(8, -1), (131, 1)], 0⟩,
  -- 42 matrix[169] upper · Q9ProfileRows.chosen_degree(false, 9) [equality, left ≤ right]
  ⟨[(9, 3), (73, -1), (132, -1), (133, -1), (134, -1), (135, -1)], 0⟩,
  -- 43 matrix[170] lower · Q9ProfileRows.opposite_degree(false, 9) [equality, right ≤ left]
  ⟨[(41, -3), (73, 1), (103, 1), (128, 1), (141, 1), (150, 1)], 0⟩,
  -- 44 matrix[180] upper · Q9ProfileRows.edge_target(false, 9, 2)
  ⟨[(45, -1), (134, 1)], 0⟩,
  -- 45 matrix[183] upper · Q9ProfileRows.edge_source(false, 9, 3)
  ⟨[(9, -1), (135, 1)], 0⟩,
  -- 46 matrix[187] upper · Q9ProfileRows.chosen_degree(false, 10) [equality, left ≤ right]
  ⟨[(10, 3), (74, -1), (136, -1), (137, -1), (138, -1), (139, -1)], 0⟩,
  -- 47 matrix[188] lower · Q9ProfileRows.opposite_degree(false, 10) [equality, right ≤ left]
  ⟨[(42, -3), (74, 1), (107, 1), (129, 1), (140, 1), (154, 1)], 0⟩,
  -- 48 matrix[198] upper · Q9ProfileRows.edge_target(false, 10, 2)
  ⟨[(46, -1), (138, 1)], 0⟩,
  -- 49 matrix[201] upper · Q9ProfileRows.edge_source(false, 10, 3)
  ⟨[(10, -1), (139, 1)], 0⟩,
  -- 50 matrix[205] upper · Q9ProfileRows.chosen_degree(false, 11) [equality, left ≤ right]
  ⟨[(11, 3), (75, -1), (140, -1), (141, -1), (142, -1), (143, -1)], 0⟩,
  -- 51 matrix[206] lower · Q9ProfileRows.opposite_degree(false, 11) [equality, right ≤ left]
  ⟨[(43, -3), (75, 1), (111, 1), (133, 1), (136, 1), (158, 1)], 0⟩,
  -- 52 matrix[215] upper · Q9ProfileRows.edge_source(false, 11, 2)
  ⟨[(11, -1), (142, 1)], 0⟩,
  -- 53 matrix[219] upper · Q9ProfileRows.edge_source(false, 11, 3)
  ⟨[(11, -1), (143, 1)], 0⟩,
  -- 54 matrix[223] lower · Q9ProfileRows.chosen_degree(false, 12) [equality, right ≤ left]
  ⟨[(12, -3), (76, 1), (144, 1), (145, 1), (146, 1), (147, 1)], 0⟩,
  -- 55 matrix[224] upper · Q9ProfileRows.opposite_degree(false, 12) [equality, left ≤ right]
  ⟨[(44, 3), (76, -1), (115, -1), (130, -1), (148, -1), (153, -1)], 0⟩,
  -- 56 matrix[225] upper · Q9ProfileRows.edge_source(false, 12, 0)
  ⟨[(12, -1), (144, 1)], 0⟩,
  -- 57 matrix[233] upper · Q9ProfileRows.edge_source(false, 12, 2)
  ⟨[(12, -1), (146, 1)], 0⟩,
  -- 58 matrix[237] upper · Q9ProfileRows.edge_source(false, 12, 3)
  ⟨[(12, -1), (147, 1)], 0⟩,
  -- 59 matrix[241] lower · Q9ProfileRows.chosen_degree(false, 13) [equality, right ≤ left]
  ⟨[(13, -3), (77, 1), (148, 1), (149, 1), (150, 1), (151, 1)], 0⟩,
  -- 60 matrix[242] upper · Q9ProfileRows.opposite_degree(false, 13) [equality, left ≤ right]
  ⟨[(45, 3), (77, -1), (119, -1), (134, -1), (144, -1), (157, -1)], 0⟩,
  -- 61 matrix[251] upper · Q9ProfileRows.edge_source(false, 13, 2)
  ⟨[(13, -1), (150, 1)], 0⟩,
  -- 62 matrix[255] upper · Q9ProfileRows.edge_source(false, 13, 3)
  ⟨[(13, -1), (151, 1)], 0⟩,
  -- 63 matrix[259] lower · Q9ProfileRows.chosen_degree(false, 14) [equality, right ≤ left]
  ⟨[(14, -3), (78, 1), (152, 1), (153, 1), (154, 1), (155, 1)], 0⟩,
  -- 64 matrix[260] upper · Q9ProfileRows.opposite_degree(false, 14) [equality, left ≤ right]
  ⟨[(46, 3), (78, -1), (123, -1), (138, -1), (145, -1), (156, -1)], 0⟩,
  -- 65 matrix[269] upper · Q9ProfileRows.edge_source(false, 14, 2)
  ⟨[(14, -1), (154, 1)], 0⟩,
  -- 66 matrix[273] upper · Q9ProfileRows.edge_source(false, 14, 3)
  ⟨[(14, -1), (155, 1)], 0⟩,
  -- 67 matrix[277] lower · Q9ProfileRows.chosen_degree(false, 15) [equality, right ≤ left]
  ⟨[(15, -3), (79, 1), (156, 1), (157, 1), (158, 1), (159, 1)], 0⟩,
  -- 68 matrix[277] upper · Q9ProfileRows.chosen_degree(false, 15) [equality, left ≤ right]
  ⟨[(15, 3), (79, -1), (156, -1), (157, -1), (158, -1), (159, -1)], 0⟩,
  -- 69 matrix[278] lower · Q9ProfileRows.opposite_degree(false, 15) [equality, right ≤ left]
  ⟨[(47, -3), (79, 1), (127, 1), (142, 1), (149, 1), (152, 1)], 0⟩,
  -- 70 matrix[278] upper · Q9ProfileRows.opposite_degree(false, 15) [equality, left ≤ right]
  ⟨[(47, 3), (79, -1), (127, -1), (142, -1), (149, -1), (152, -1)], 0⟩,
  -- 71 matrix[280] upper · Q9ProfileRows.edge_target(false, 15, 0)
  ⟨[(46, -1), (156, 1)], 0⟩,
  -- 72 matrix[284] upper · Q9ProfileRows.edge_target(false, 15, 1)
  ⟨[(45, -1), (157, 1)], 0⟩,
  -- 73 matrix[287] upper · Q9ProfileRows.edge_source(false, 15, 2)
  ⟨[(15, -1), (158, 1)], 0⟩,
  -- 74 matrix[288] upper · Q9ProfileRows.edge_target(false, 15, 2)
  ⟨[(43, -1), (158, 1)], 0⟩,
  -- 75 matrix[292] upper · Q9ProfileRows.edge_target(false, 15, 3)
  ⟨[(39, -1), (159, 1)], 0⟩,
  -- 76 matrix[295] lower · Q9ProfileRows.chosen_sum(true) [equality, right ≤ left]
  ⟨[(16, -1), (17, -1), (18, -1), (19, -1), (20, -1), (21, -1), (22, -1), (23, -1), (24, -1), (25, -1), (26, -1), (27, -1), (28, -1), (29, -1), (30, -1), (31, -1), (225, 3)], 0⟩,
  -- 77 matrix[296] lower · Q9ProfileRows.opposite_sum(true) [equality, right ≤ left]
  ⟨[(48, -1), (49, -1), (50, -1), (51, -1), (52, -1), (53, -1), (54, -1), (55, -1), (56, -1), (57, -1), (58, -1), (59, -1), (60, -1), (61, -1), (62, -1), (63, -1), (225, 3)], 0⟩,
  -- 78 matrix[297] lower · Q9ProfileRows.free_sum(true) [equality, right ≤ left]
  ⟨[(80, -1), (81, -1), (82, -1), (83, -1), (84, -1), (85, -1), (86, -1), (87, -1), (88, -1), (89, -1), (90, -1), (91, -1), (92, -1), (93, -1), (94, -1), (95, -1), (225, 5)], 0⟩,
  -- 79 matrix[299] lower · Q9ProfileRows.edge_sum(true, 1) [equality, right ≤ left]
  ⟨[(161, -1), (165, -1), (169, -1), (173, -1), (177, -1), (181, -1), (185, -1), (189, -1), (193, -1), (197, -1), (201, -1), (205, -1), (209, -1), (213, -1), (217, -1), (221, -1), (225, 1)], 0⟩,
  -- 80 matrix[299] upper · Q9ProfileRows.edge_sum(true, 1) [equality, left ≤ right]
  ⟨[(161, 1), (165, 1), (169, 1), (173, 1), (177, 1), (181, 1), (185, 1), (189, 1), (193, 1), (197, 1), (201, 1), (205, 1), (209, 1), (213, 1), (217, 1), (221, 1), (225, -1)], 0⟩,
  -- 81 matrix[300] lower · Q9ProfileRows.edge_sum(true, 2) [equality, right ≤ left]
  ⟨[(162, -1), (166, -1), (170, -1), (174, -1), (178, -1), (182, -1), (186, -1), (190, -1), (194, -1), (198, -1), (202, -1), (206, -1), (210, -1), (214, -1), (218, -1), (222, -1), (225, 1)], 0⟩,
  -- 82 matrix[300] upper · Q9ProfileRows.edge_sum(true, 2) [equality, left ≤ right]
  ⟨[(162, 1), (166, 1), (170, 1), (174, 1), (178, 1), (182, 1), (186, 1), (190, 1), (194, 1), (198, 1), (202, 1), (206, 1), (210, 1), (214, 1), (218, 1), (222, 1), (225, -1)], 0⟩,
  -- 83 matrix[301] lower · Q9ProfileRows.edge_sum(true, 3) [equality, right ≤ left]
  ⟨[(163, -1), (167, -1), (171, -1), (175, -1), (179, -1), (183, -1), (187, -1), (191, -1), (195, -1), (199, -1), (203, -1), (207, -1), (211, -1), (215, -1), (219, -1), (223, -1), (225, 1)], 0⟩,
  -- 84 matrix[302] lower · Q9ProfileRows.chosen_degree(true, 0) [equality, right ≤ left]
  ⟨[(16, -3), (80, 1), (160, 1), (161, 1), (162, 1), (163, 1)], 0⟩,
  -- 85 matrix[302] upper · Q9ProfileRows.chosen_degree(true, 0) [equality, left ≤ right]
  ⟨[(16, 3), (80, -1), (160, -1), (161, -1), (162, -1), (163, -1)], 0⟩,
  -- 86 matrix[303] lower · Q9ProfileRows.opposite_degree(true, 0) [equality, right ≤ left]
  ⟨[(48, -3), (80, 1), (164, 1), (169, 1), (178, 1), (195, 1)], 0⟩,
  -- 87 matrix[303] upper · Q9ProfileRows.opposite_degree(true, 0) [equality, left ≤ right]
  ⟨[(48, 3), (80, -1), (164, -1), (169, -1), (178, -1), (195, -1)], 0⟩,
  -- 88 matrix[304] upper · Q9ProfileRows.edge_source(true, 0, 0)
  ⟨[(16, -1), (160, 1)], 0⟩,
  -- 89 matrix[308] upper · Q9ProfileRows.edge_source(true, 0, 1)
  ⟨[(16, -1), (161, 1)], 0⟩,
  -- 90 matrix[312] upper · Q9ProfileRows.edge_source(true, 0, 2)
  ⟨[(16, -1), (162, 1)], 0⟩,
  -- 91 matrix[316] upper · Q9ProfileRows.edge_source(true, 0, 3)
  ⟨[(16, -1), (163, 1)], 0⟩,
  -- 92 matrix[320] lower · Q9ProfileRows.chosen_degree(true, 1) [equality, right ≤ left]
  ⟨[(17, -3), (81, 1), (164, 1), (165, 1), (166, 1), (167, 1)], 0⟩,
  -- 93 matrix[321] lower · Q9ProfileRows.opposite_degree(true, 1) [equality, right ≤ left]
  ⟨[(49, -3), (81, 1), (160, 1), (173, 1), (182, 1), (199, 1)], 0⟩,
  -- 94 matrix[321] upper · Q9ProfileRows.opposite_degree(true, 1) [equality, left ≤ right]
  ⟨[(49, 3), (81, -1), (160, -1), (173, -1), (182, -1), (199, -1)], 0⟩,
  -- 95 matrix[326] upper · Q9ProfileRows.edge_source(true, 1, 1)
  ⟨[(17, -1), (165, 1)], 0⟩,
  -- 96 matrix[330] upper · Q9ProfileRows.edge_source(true, 1, 2)
  ⟨[(17, -1), (166, 1)], 0⟩,
  -- 97 matrix[334] upper · Q9ProfileRows.edge_source(true, 1, 3)
  ⟨[(17, -1), (167, 1)], 0⟩,
  -- 98 matrix[338] lower · Q9ProfileRows.chosen_degree(true, 2) [equality, right ≤ left]
  ⟨[(18, -3), (82, 1), (168, 1), (169, 1), (170, 1), (171, 1)], 0⟩,
  -- 99 matrix[339] lower · Q9ProfileRows.opposite_degree(true, 2) [equality, right ≤ left]
  ⟨[(50, -3), (82, 1), (161, 1), (172, 1), (186, 1), (203, 1)], 0⟩,
  -- 100 matrix[339] upper · Q9ProfileRows.opposite_degree(true, 2) [equality, left ≤ right]
  ⟨[(50, 3), (82, -1), (161, -1), (172, -1), (186, -1), (203, -1)], 0⟩,
  -- 101 matrix[340] upper · Q9ProfileRows.edge_source(true, 2, 0)
  ⟨[(18, -1), (168, 1)], 0⟩,
  -- 102 matrix[348] upper · Q9ProfileRows.edge_source(true, 2, 2)
  ⟨[(18, -1), (170, 1)], 0⟩,
  -- 103 matrix[352] upper · Q9ProfileRows.edge_source(true, 2, 3)
  ⟨[(18, -1), (171, 1)], 0⟩,
  -- 104 matrix[356] lower · Q9ProfileRows.chosen_degree(true, 3) [equality, right ≤ left]
  ⟨[(19, -3), (83, 1), (172, 1), (173, 1), (174, 1), (175, 1)], 0⟩,
  -- 105 matrix[356] upper · Q9ProfileRows.chosen_degree(true, 3) [equality, left ≤ right]
  ⟨[(19, 3), (83, -1), (172, -1), (173, -1), (174, -1), (175, -1)], 0⟩,
  -- 106 matrix[357] lower · Q9ProfileRows.opposite_degree(true, 3) [equality, right ≤ left]
  ⟨[(51, -3), (83, 1), (165, 1), (168, 1), (190, 1), (207, 1)], 0⟩,
  -- 107 matrix[357] upper · Q9ProfileRows.opposite_degree(true, 3) [equality, left ≤ right]
  ⟨[(51, 3), (83, -1), (165, -1), (168, -1), (190, -1), (207, -1)], 0⟩,
  -- 108 matrix[359] upper · Q9ProfileRows.edge_target(true, 3, 0)
  ⟨[(50, -1), (172, 1)], 0⟩,
  -- 109 matrix[363] upper · Q9ProfileRows.edge_target(true, 3, 1)
  ⟨[(49, -1), (173, 1)], 0⟩,
  -- 110 matrix[374] lower · Q9ProfileRows.chosen_degree(true, 4) [equality, right ≤ left]
  ⟨[(20, -3), (84, 1), (176, 1), (177, 1), (178, 1), (179, 1)], 0⟩,
  -- 111 matrix[374] upper · Q9ProfileRows.chosen_degree(true, 4) [equality, left ≤ right]
  ⟨[(20, 3), (84, -1), (176, -1), (177, -1), (178, -1), (179, -1)], 0⟩,
  -- 112 matrix[375] lower · Q9ProfileRows.opposite_degree(true, 4) [equality, right ≤ left]
  ⟨[(52, -3), (84, 1), (162, 1), (180, 1), (185, 1), (211, 1)], 0⟩,
  -- 113 matrix[375] upper · Q9ProfileRows.opposite_degree(true, 4) [equality, left ≤ right]
  ⟨[(52, 3), (84, -1), (162, -1), (180, -1), (185, -1), (211, -1)], 0⟩,
  -- 114 matrix[380] upper · Q9ProfileRows.edge_source(true, 4, 1)
  ⟨[(20, -1), (177, 1)], 0⟩,
  -- 115 matrix[385] upper · Q9ProfileRows.edge_target(true, 4, 2)
  ⟨[(48, -1), (178, 1)], 0⟩,
  -- 116 matrix[392] lower · Q9ProfileRows.chosen_degree(true, 5) [equality, right ≤ left]
  ⟨[(21, -3), (85, 1), (180, 1), (181, 1), (182, 1), (183, 1)], 0⟩,
  -- 117 matrix[392] upper · Q9ProfileRows.chosen_degree(true, 5) [equality, left ≤ right]
  ⟨[(21, 3), (85, -1), (180, -1), (181, -1), (182, -1), (183, -1)], 0⟩,
  -- 118 matrix[393] lower · Q9ProfileRows.opposite_degree(true, 5) [equality, right ≤ left]
  ⟨[(53, -3), (85, 1), (166, 1), (176, 1), (189, 1), (215, 1)], 0⟩,
  -- 119 matrix[393] upper · Q9ProfileRows.opposite_degree(true, 5) [equality, left ≤ right]
  ⟨[(53, 3), (85, -1), (166, -1), (176, -1), (189, -1), (215, -1)], 0⟩,
  -- 120 matrix[403] upper · Q9ProfileRows.edge_target(true, 5, 2)
  ⟨[(49, -1), (182, 1)], 0⟩,
  -- 121 matrix[410] lower · Q9ProfileRows.chosen_degree(true, 6) [equality, right ≤ left]
  ⟨[(22, -3), (86, 1), (184, 1), (185, 1), (186, 1), (187, 1)], 0⟩,
  -- 122 matrix[410] upper · Q9ProfileRows.chosen_degree(true, 6) [equality, left ≤ right]
  ⟨[(22, 3), (86, -1), (184, -1), (185, -1), (186, -1), (187, -1)], 0⟩,
  -- 123 matrix[411] lower · Q9ProfileRows.opposite_degree(true, 6) [equality, right ≤ left]
  ⟨[(54, -3), (86, 1), (170, 1), (177, 1), (188, 1), (219, 1)], 0⟩,
  -- 124 matrix[411] upper · Q9ProfileRows.opposite_degree(true, 6) [equality, left ≤ right]
  ⟨[(54, 3), (86, -1), (170, -1), (177, -1), (188, -1), (219, -1)], 0⟩,
  -- 125 matrix[421] upper · Q9ProfileRows.edge_target(true, 6, 2)
  ⟨[(50, -1), (186, 1)], 0⟩,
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
  -- 131 matrix[446] lower · Q9ProfileRows.chosen_degree(true, 8) [equality, right ≤ left]
  ⟨[(24, -3), (88, 1), (192, 1), (193, 1), (194, 1), (195, 1)], 0⟩,
  -- 132 matrix[447] upper · Q9ProfileRows.opposite_degree(true, 8) [equality, left ≤ right]
  ⟨[(56, 3), (88, -1), (163, -1), (196, -1), (201, -1), (210, -1)], 0⟩,
  -- 133 matrix[461] upper · Q9ProfileRows.edge_target(true, 8, 3)
  ⟨[(48, -1), (195, 1)], 0⟩,
  -- 134 matrix[464] lower · Q9ProfileRows.chosen_degree(true, 9) [equality, right ≤ left]
  ⟨[(25, -3), (89, 1), (196, 1), (197, 1), (198, 1), (199, 1)], 0⟩,
  -- 135 matrix[465] upper · Q9ProfileRows.opposite_degree(true, 9) [equality, left ≤ right]
  ⟨[(57, 3), (89, -1), (167, -1), (192, -1), (205, -1), (214, -1)], 0⟩,
  -- 136 matrix[479] upper · Q9ProfileRows.edge_target(true, 9, 3)
  ⟨[(49, -1), (199, 1)], 0⟩,
  -- 137 matrix[482] lower · Q9ProfileRows.chosen_degree(true, 10) [equality, right ≤ left]
  ⟨[(26, -3), (90, 1), (200, 1), (201, 1), (202, 1), (203, 1)], 0⟩,
  -- 138 matrix[483] upper · Q9ProfileRows.opposite_degree(true, 10) [equality, left ≤ right]
  ⟨[(58, 3), (90, -1), (171, -1), (193, -1), (204, -1), (218, -1)], 0⟩,
  -- 139 matrix[497] upper · Q9ProfileRows.edge_target(true, 10, 3)
  ⟨[(50, -1), (203, 1)], 0⟩,
  -- 140 matrix[500] lower · Q9ProfileRows.chosen_degree(true, 11) [equality, right ≤ left]
  ⟨[(27, -3), (91, 1), (204, 1), (205, 1), (206, 1), (207, 1)], 0⟩,
  -- 141 matrix[500] upper · Q9ProfileRows.chosen_degree(true, 11) [equality, left ≤ right]
  ⟨[(27, 3), (91, -1), (204, -1), (205, -1), (206, -1), (207, -1)], 0⟩,
  -- 142 matrix[501] lower · Q9ProfileRows.opposite_degree(true, 11) [equality, right ≤ left]
  ⟨[(59, -3), (91, 1), (175, 1), (197, 1), (200, 1), (222, 1)], 0⟩,
  -- 143 matrix[501] upper · Q9ProfileRows.opposite_degree(true, 11) [equality, left ≤ right]
  ⟨[(59, 3), (91, -1), (175, -1), (197, -1), (200, -1), (222, -1)], 0⟩,
  -- 144 matrix[503] upper · Q9ProfileRows.edge_target(true, 11, 0)
  ⟨[(58, -1), (204, 1)], 0⟩,
  -- 145 matrix[507] upper · Q9ProfileRows.edge_target(true, 11, 1)
  ⟨[(57, -1), (205, 1)], 0⟩,
  -- 146 matrix[515] upper · Q9ProfileRows.edge_target(true, 11, 3)
  ⟨[(51, -1), (207, 1)], 0⟩,
  -- 147 matrix[518] upper · Q9ProfileRows.chosen_degree(true, 12) [equality, left ≤ right]
  ⟨[(28, 3), (92, -1), (208, -1), (209, -1), (210, -1), (211, -1)], 0⟩,
  -- 148 matrix[519] lower · Q9ProfileRows.opposite_degree(true, 12) [equality, right ≤ left]
  ⟨[(60, -3), (92, 1), (179, 1), (194, 1), (212, 1), (217, 1)], 0⟩,
  -- 149 matrix[529] upper · Q9ProfileRows.edge_target(true, 12, 2)
  ⟨[(56, -1), (210, 1)], 0⟩,
  -- 150 matrix[533] upper · Q9ProfileRows.edge_target(true, 12, 3)
  ⟨[(52, -1), (211, 1)], 0⟩,
  -- 151 matrix[536] upper · Q9ProfileRows.chosen_degree(true, 13) [equality, left ≤ right]
  ⟨[(29, 3), (93, -1), (212, -1), (213, -1), (214, -1), (215, -1)], 0⟩,
  -- 152 matrix[537] lower · Q9ProfileRows.opposite_degree(true, 13) [equality, right ≤ left]
  ⟨[(61, -3), (93, 1), (183, 1), (198, 1), (208, 1), (221, 1)], 0⟩,
  -- 153 matrix[547] upper · Q9ProfileRows.edge_target(true, 13, 2)
  ⟨[(57, -1), (214, 1)], 0⟩,
  -- 154 matrix[551] upper · Q9ProfileRows.edge_target(true, 13, 3)
  ⟨[(53, -1), (215, 1)], 0⟩,
  -- 155 matrix[554] upper · Q9ProfileRows.chosen_degree(true, 14) [equality, left ≤ right]
  ⟨[(30, 3), (94, -1), (216, -1), (217, -1), (218, -1), (219, -1)], 0⟩,
  -- 156 matrix[555] lower · Q9ProfileRows.opposite_degree(true, 14) [equality, right ≤ left]
  ⟨[(62, -3), (94, 1), (187, 1), (202, 1), (209, 1), (220, 1)], 0⟩,
  -- 157 matrix[565] upper · Q9ProfileRows.edge_target(true, 14, 2)
  ⟨[(58, -1), (218, 1)], 0⟩,
  -- 158 matrix[569] upper · Q9ProfileRows.edge_target(true, 14, 3)
  ⟨[(54, -1), (219, 1)], 0⟩,
  -- 159 matrix[572] upper · Q9ProfileRows.chosen_degree(true, 15) [equality, left ≤ right]
  ⟨[(31, 3), (95, -1), (220, -1), (221, -1), (222, -1), (223, -1)], 0⟩,
  -- 160 matrix[573] lower · Q9ProfileRows.opposite_degree(true, 15) [equality, right ≤ left]
  ⟨[(63, -3), (95, 1), (191, 1), (206, 1), (213, 1), (216, 1)], 0⟩,
  -- 161 matrix[590] lower · Q9ProfileRows.direction_sum() [equality, right ≤ left]
  ⟨[(224, -1), (225, -1)], -43⟩,
  -- 162 matrix[591] upper · Q9ProfileRows.total_cap(0)
  ⟨[(0, 1), (16, 1), (32, 1), (48, 1)], 17⟩,
  -- 163 matrix[592] upper · Q9ProfileRows.exposed_joint_cap(false, 0)
  ⟨[(0, 2), (16, 2), (32, 1), (48, 1)], 29⟩,
  -- 164 matrix[594] upper · Q9ProfileRows.total_cap(1)
  ⟨[(1, 1), (17, 1), (33, 1), (49, 1)], 17⟩,
  -- 165 matrix[597] upper · Q9ProfileRows.total_cap(2)
  ⟨[(2, 1), (18, 1), (34, 1), (50, 1)], 17⟩,
  -- 166 matrix[601] upper · Q9ProfileRows.mixed_one_hot(3) [equality, left ≤ right]
  ⟨[(226, 1), (227, 1), (228, 1), (229, 1), (230, 1), (231, 1), (232, 1), (233, 1), (234, 1), (235, 1)], 1⟩,
  -- 167 matrix[602] upper · Q9ProfileRows.mixed_chosen(false, 3) [equality, left ≤ right]
  ⟨[(3, 1), (226, -1), (227, -1), (228, -1), (229, -1), (230, -1), (231, -2), (232, -2), (233, -3), (234, -4), (235, -5)], 0⟩,
  -- 168 matrix[603] upper · Q9ProfileRows.mixed_chosen(true, 3) [equality, left ≤ right]
  ⟨[(19, 1), (226, -1), (227, -2), (228, -3), (229, -4), (230, -5), (231, -1), (232, -2), (233, -1), (234, -1), (235, -1)], 0⟩,
  -- 169 matrix[604] upper · Q9ProfileRows.mixed_opposite_cap(3)
  ⟨[(35, 1), (51, 1), (226, -15), (227, -14), (228, -13), (229, -11), (230, -9), (231, -14), (232, -13), (233, -13), (234, -11), (235, -9)], 0⟩,
  -- 170 matrix[606] upper · Q9ProfileRows.mixed_one_hot(4) [equality, left ≤ right]
  ⟨[(236, 1), (237, 1), (238, 1), (239, 1), (240, 1), (241, 1), (242, 1), (243, 1), (244, 1), (245, 1)], 1⟩,
  -- 171 matrix[607] upper · Q9ProfileRows.mixed_chosen(false, 4) [equality, left ≤ right]
  ⟨[(4, 1), (236, -1), (237, -1), (238, -1), (239, -1), (240, -1), (241, -2), (242, -2), (243, -3), (244, -4), (245, -5)], 0⟩,
  -- 172 matrix[608] upper · Q9ProfileRows.mixed_chosen(true, 4) [equality, left ≤ right]
  ⟨[(20, 1), (236, -1), (237, -2), (238, -3), (239, -4), (240, -5), (241, -1), (242, -2), (243, -1), (244, -1), (245, -1)], 0⟩,
  -- 173 matrix[609] upper · Q9ProfileRows.mixed_opposite_cap(4)
  ⟨[(36, 1), (52, 1), (236, -15), (237, -14), (238, -13), (239, -11), (240, -9), (241, -14), (242, -13), (243, -13), (244, -11), (245, -9)], 0⟩,
  -- 174 matrix[611] upper · Q9ProfileRows.mixed_one_hot(5) [equality, left ≤ right]
  ⟨[(246, 1), (247, 1), (248, 1), (249, 1), (250, 1), (251, 1), (252, 1), (253, 1), (254, 1), (255, 1)], 1⟩,
  -- 175 matrix[612] upper · Q9ProfileRows.mixed_chosen(false, 5) [equality, left ≤ right]
  ⟨[(5, 1), (246, -1), (247, -1), (248, -1), (249, -1), (250, -1), (251, -2), (252, -2), (253, -3), (254, -4), (255, -5)], 0⟩,
  -- 176 matrix[613] upper · Q9ProfileRows.mixed_chosen(true, 5) [equality, left ≤ right]
  ⟨[(21, 1), (246, -1), (247, -2), (248, -3), (249, -4), (250, -5), (251, -1), (252, -2), (253, -1), (254, -1), (255, -1)], 0⟩,
  -- 177 matrix[614] upper · Q9ProfileRows.mixed_opposite_cap(5)
  ⟨[(37, 1), (53, 1), (246, -15), (247, -14), (248, -13), (249, -11), (250, -9), (251, -14), (252, -13), (253, -13), (254, -11), (255, -9)], 0⟩,
  -- 178 matrix[616] upper · Q9ProfileRows.mixed_one_hot(6) [equality, left ≤ right]
  ⟨[(256, 1), (257, 1), (258, 1), (259, 1), (260, 1), (261, 1), (262, 1), (263, 1), (264, 1), (265, 1)], 1⟩,
  -- 179 matrix[617] upper · Q9ProfileRows.mixed_chosen(false, 6) [equality, left ≤ right]
  ⟨[(6, 1), (256, -1), (257, -1), (258, -1), (259, -1), (260, -1), (261, -2), (262, -2), (263, -3), (264, -4), (265, -5)], 0⟩,
  -- 180 matrix[618] upper · Q9ProfileRows.mixed_chosen(true, 6) [equality, left ≤ right]
  ⟨[(22, 1), (256, -1), (257, -2), (258, -3), (259, -4), (260, -5), (261, -1), (262, -2), (263, -1), (264, -1), (265, -1)], 0⟩,
  -- 181 matrix[619] upper · Q9ProfileRows.mixed_opposite_cap(6)
  ⟨[(38, 1), (54, 1), (256, -15), (257, -14), (258, -13), (259, -11), (260, -9), (261, -14), (262, -13), (263, -13), (264, -11), (265, -9)], 0⟩,
  -- 182 matrix[620] upper · Q9ProfileRows.total_cap(7)
  ⟨[(7, 1), (23, 1), (39, 1), (55, 1)], 17⟩,
  -- 183 matrix[624] upper · Q9ProfileRows.mixed_one_hot(8) [equality, left ≤ right]
  ⟨[(266, 1), (267, 1), (268, 1), (269, 1), (270, 1), (271, 1), (272, 1), (273, 1), (274, 1), (275, 1)], 1⟩,
  -- 184 matrix[625] upper · Q9ProfileRows.mixed_chosen(false, 8) [equality, left ≤ right]
  ⟨[(8, 1), (266, -1), (267, -1), (268, -1), (269, -1), (270, -1), (271, -2), (272, -2), (273, -3), (274, -4), (275, -5)], 0⟩,
  -- 185 matrix[626] upper · Q9ProfileRows.mixed_chosen(true, 8) [equality, left ≤ right]
  ⟨[(24, 1), (266, -1), (267, -2), (268, -3), (269, -4), (270, -5), (271, -1), (272, -2), (273, -1), (274, -1), (275, -1)], 0⟩,
  -- 186 matrix[627] upper · Q9ProfileRows.mixed_opposite_cap(8)
  ⟨[(40, 1), (56, 1), (266, -15), (267, -14), (268, -13), (269, -11), (270, -9), (271, -14), (272, -13), (273, -13), (274, -11), (275, -9)], 0⟩,
  -- 187 matrix[629] upper · Q9ProfileRows.mixed_one_hot(9) [equality, left ≤ right]
  ⟨[(276, 1), (277, 1), (278, 1), (279, 1), (280, 1), (281, 1), (282, 1), (283, 1), (284, 1), (285, 1)], 1⟩,
  -- 188 matrix[630] upper · Q9ProfileRows.mixed_chosen(false, 9) [equality, left ≤ right]
  ⟨[(9, 1), (276, -1), (277, -1), (278, -1), (279, -1), (280, -1), (281, -2), (282, -2), (283, -3), (284, -4), (285, -5)], 0⟩,
  -- 189 matrix[631] upper · Q9ProfileRows.mixed_chosen(true, 9) [equality, left ≤ right]
  ⟨[(25, 1), (276, -1), (277, -2), (278, -3), (279, -4), (280, -5), (281, -1), (282, -2), (283, -1), (284, -1), (285, -1)], 0⟩,
  -- 190 matrix[632] upper · Q9ProfileRows.mixed_opposite_cap(9)
  ⟨[(41, 1), (57, 1), (276, -15), (277, -14), (278, -13), (279, -11), (280, -9), (281, -14), (282, -13), (283, -13), (284, -11), (285, -9)], 0⟩,
  -- 191 matrix[634] upper · Q9ProfileRows.mixed_one_hot(10) [equality, left ≤ right]
  ⟨[(286, 1), (287, 1), (288, 1), (289, 1), (290, 1), (291, 1), (292, 1), (293, 1), (294, 1), (295, 1)], 1⟩,
  -- 192 matrix[635] upper · Q9ProfileRows.mixed_chosen(false, 10) [equality, left ≤ right]
  ⟨[(10, 1), (286, -1), (287, -1), (288, -1), (289, -1), (290, -1), (291, -2), (292, -2), (293, -3), (294, -4), (295, -5)], 0⟩,
  -- 193 matrix[636] upper · Q9ProfileRows.mixed_chosen(true, 10) [equality, left ≤ right]
  ⟨[(26, 1), (286, -1), (287, -2), (288, -3), (289, -4), (290, -5), (291, -1), (292, -2), (293, -1), (294, -1), (295, -1)], 0⟩,
  -- 194 matrix[637] upper · Q9ProfileRows.mixed_opposite_cap(10)
  ⟨[(42, 1), (58, 1), (286, -15), (287, -14), (288, -13), (289, -11), (290, -9), (291, -14), (292, -13), (293, -13), (294, -11), (295, -9)], 0⟩,
  -- 195 matrix[638] upper · Q9ProfileRows.total_cap(11)
  ⟨[(11, 1), (27, 1), (43, 1), (59, 1)], 17⟩,
  -- 196 matrix[641] upper · Q9ProfileRows.total_cap(12)
  ⟨[(12, 1), (28, 1), (44, 1), (60, 1)], 17⟩,
  -- 197 matrix[644] upper · Q9ProfileRows.total_cap(13)
  ⟨[(13, 1), (29, 1), (45, 1), (61, 1)], 17⟩,
  -- 198 matrix[647] upper · Q9ProfileRows.total_cap(14)
  ⟨[(14, 1), (30, 1), (46, 1), (62, 1)], 17⟩,
  -- 199 matrix[648] upper · Q9ProfileRows.exposed_joint_cap(true, 14)
  ⟨[(14, 2), (30, 2), (46, 1), (62, 1)], 29⟩,
  -- 200 matrix[651] upper · Q9ProfileRows.mixed_one_hot(15) [equality, left ≤ right]
  ⟨[(296, 1), (297, 1), (298, 1), (299, 1), (300, 1), (301, 1), (302, 1), (303, 1), (304, 1), (305, 1)], 1⟩,
  -- 201 matrix[652] upper · Q9ProfileRows.mixed_chosen(false, 15) [equality, left ≤ right]
  ⟨[(15, 1), (296, -1), (297, -1), (298, -1), (299, -1), (300, -1), (301, -2), (302, -2), (303, -3), (304, -4), (305, -5)], 0⟩,
  -- 202 matrix[653] upper · Q9ProfileRows.mixed_chosen(true, 15) [equality, left ≤ right]
  ⟨[(31, 1), (296, -1), (297, -2), (298, -3), (299, -4), (300, -5), (301, -1), (302, -2), (303, -1), (304, -1), (305, -1)], 0⟩,
  -- 203 matrix[654] upper · Q9ProfileRows.mixed_opposite_cap(15)
  ⟨[(47, 1), (63, 1), (296, -15), (297, -14), (298, -13), (299, -11), (300, -9), (301, -14), (302, -13), (303, -13), (304, -11), (305, -9)], 0⟩,
  -- 204 matrix[667] upper · Q9ProfileRows.exposure_link(true, 7, 1)
  ⟨[(255, 1), (309, -1)], 0⟩,
  -- 205 matrix[668] upper · Q9ProfileRows.exposure_link(true, 7, 0)
  ⟨[(265, 1), (309, -1)], 0⟩,
  -- 206 matrix[670] upper · Q9ProfileRows.exposure_cap(true, 7)
  ⟨[(23, 1), (309, 6)], 14⟩,
  -- 207 matrix[671] upper · Q9ProfileRows.exposure_link(true, 11, 1)
  ⟨[(285, 1), (310, -1)], 0⟩,
  -- 208 matrix[675] upper · Q9ProfileRows.exposure_cap(true, 11)
  ⟨[(27, 1), (310, 6)], 14⟩,
  -- 209 matrix[676] upper · Q9ProfileRows.exposure_link(true, 12, 2)
  ⟨[(275, 1), (311, -1)], 0⟩,
  -- 210 matrix[677] upper · Q9ProfileRows.exposure_link(true, 12, 3)
  ⟨[(245, 1), (311, -1)], 0⟩,
  -- 211 matrix[678] upper · Q9ProfileRows.exposure_cap(true, 12)
  ⟨[(28, 1), (311, 6)], 14⟩,
  -- 212 matrix[679] upper · Q9ProfileRows.exposure_link(true, 13, 2)
  ⟨[(285, 1), (312, -1)], 0⟩,
  -- 213 matrix[680] upper · Q9ProfileRows.exposure_link(true, 13, 3)
  ⟨[(255, 1), (312, -1)], 0⟩,
  -- 214 matrix[682] upper · Q9ProfileRows.exposure_cap(true, 13)
  ⟨[(29, 1), (312, 6)], 14⟩,
  -- 215 matrix[683] upper · Q9ProfileRows.exposure_link(true, 14, 2)
  ⟨[(295, 1), (313, -1)], 0⟩,
  -- 216 matrix[684] upper · Q9ProfileRows.exposure_link(true, 14, 3)
  ⟨[(265, 1), (313, -1)], 0⟩,
  -- 217 matrix[686] upper · Q9ProfileRows.exposure_cap(true, 14)
  ⟨[(30, 1), (313, 6)], 14⟩,
  -- 218 matrix[689] upper · Q9ProfileRows.midpoint_caps.1(1, 7, 3, 1, 2)
  ⟨[(1, 1), (23, 1), (35, 1), (51, 1)], 32⟩,
  -- 219 matrix[702] upper · Q9ProfileRows.midpoint_caps.2(0, 12, 4, 2, 3)
  ⟨[(0, 2), (4, 2), (12, 2), (16, 2), (20, 2), (28, 2), (32, 1), (36, 1), (44, 1), (48, 1), (52, 1), (60, 1)], 76⟩,
  -- 220 matrix[703] upper · Q9ProfileRows.midpoint_caps.2(1, 7, 3, 1, 2)
  ⟨[(1, 2), (3, 2), (7, 2), (17, 2), (19, 2), (23, 2), (33, 1), (35, 1), (39, 1), (49, 1), (51, 1), (55, 1)], 76⟩,
  -- 221 matrix[705] upper · Q9ProfileRows.midpoint_caps.2(1, 11, 9, 3, 1)
  ⟨[(1, 2), (9, 2), (11, 2), (17, 2), (25, 2), (27, 2), (33, 1), (41, 1), (43, 1), (49, 1), (57, 1), (59, 1)], 76⟩,
  -- 222 matrix[707] upper · Q9ProfileRows.midpoint_caps.2(1, 13, 9, 3, 2)
  ⟨[(1, 2), (9, 2), (13, 2), (17, 2), (25, 2), (29, 2), (33, 1), (41, 1), (45, 1), (49, 1), (57, 1), (61, 1)], 76⟩,
  -- 223 matrix[708] upper · Q9ProfileRows.midpoint_caps.2(1, 13, 5, 2, 3)
  ⟨[(1, 2), (5, 2), (13, 2), (17, 2), (21, 2), (29, 2), (33, 1), (37, 1), (45, 1), (49, 1), (53, 1), (61, 1)], 76⟩,
  -- 224 matrix[709] upper · Q9ProfileRows.midpoint_caps.2(2, 7, 3, 0, 2)
  ⟨[(2, 2), (3, 2), (7, 2), (18, 2), (19, 2), (23, 2), (34, 1), (35, 1), (39, 1), (50, 1), (51, 1), (55, 1)], 76⟩,
  -- 225 matrix[711] upper · Q9ProfileRows.midpoint_caps.2(2, 11, 10, 3, 0)
  ⟨[(2, 2), (10, 2), (11, 2), (18, 2), (26, 2), (27, 2), (34, 1), (42, 1), (43, 1), (50, 1), (58, 1), (59, 1)], 76⟩,
  -- 226 matrix[713] upper · Q9ProfileRows.midpoint_caps.2(2, 14, 10, 3, 2)
  ⟨[(2, 2), (10, 2), (14, 2), (18, 2), (26, 2), (30, 2), (34, 1), (42, 1), (46, 1), (50, 1), (58, 1), (62, 1)], 76⟩,
  -- 227 matrix[714] upper · Q9ProfileRows.midpoint_caps.2(2, 14, 6, 2, 3)
  ⟨[(2, 2), (6, 2), (14, 2), (18, 2), (22, 2), (30, 2), (34, 1), (38, 1), (46, 1), (50, 1), (54, 1), (62, 1)], 76⟩,
  -- 228 matrix[726] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 0, 3)
  ⟨[(0, 1), (56, 1)], 16⟩,
  -- 229 matrix[732] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 1, 1)
  ⟨[(1, 1), (51, 1)], 16⟩,
  -- 230 matrix[738] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 1, 3)
  ⟨[(1, 1), (57, 1)], 16⟩,
  -- 231 matrix[741] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 2, 0)
  ⟨[(2, 1), (51, 1)], 16⟩,
  -- 232 matrix[750] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 2, 3)
  ⟨[(2, 1), (58, 1)], 16⟩,
  -- 233 matrix[912] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 4)
  ⟨[(52, 1), (236, -9), (237, -9), (238, -9), (239, -9), (240, -9), (241, -8), (242, -8), (243, -7), (244, -3), (245, -3)], 0⟩,
  -- 234 matrix[914] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 4)
  ⟨[(36, 2), (68, -1), (245, 32)], 32⟩,
  -- 235 matrix[916] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 5)
  ⟨[(53, 1), (246, -9), (247, -9), (248, -9), (249, -9), (250, -9), (251, -8), (252, -8), (253, -7), (254, -3), (255, -3)], 0⟩,
  -- 236 matrix[920] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 6)
  ⟨[(54, 1), (256, -9), (257, -9), (258, -9), (259, -9), (260, -9), (261, -8), (262, -8), (263, -7), (264, -3), (265, -3)], 0⟩,
  -- 237 matrix[923] upper · Q9ProfileRows.mixed_free_selector(false, 8)
  ⟨[(8, -3), (72, 1), (275, 3)], 0⟩,
  -- 238 matrix[926] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 8)
  ⟨[(40, 2), (72, -1), (275, 32)], 32⟩,
  -- 239 matrix[928] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 9)
  ⟨[(57, 1), (276, -9), (277, -9), (278, -9), (279, -9), (280, -9), (281, -8), (282, -8), (283, -7), (284, -3), (285, -3)], 0⟩,
  -- 240 matrix[932] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 10)
  ⟨[(58, 1), (286, -9), (287, -9), (288, -9), (289, -9), (290, -9), (291, -8), (292, -8), (293, -7), (294, -3), (295, -3)], 0⟩,
  -- 241 matrix[936] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 15)
  ⟨[(63, 1), (296, -9), (297, -9), (298, -9), (299, -9), (300, -9), (301, -8), (302, -8), (303, -7), (304, -3), (305, -3)], 0⟩,
  -- 242 matrix[1032] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 7, 0)
  ⟨[(23, 1), (38, 1)], 16⟩,
  -- 243 matrix[1035] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 7, 1)
  ⟨[(23, 1), (37, 1)], 16⟩,
  -- 244 matrix[1038] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 7, 2)
  ⟨[(23, 1), (35, 1)], 16⟩,
  -- 245 matrix[1039] upper · Q9ProfileRows.edge_overlap(true, 7, 3)
  ⟨[(23, 1), (63, 1), (191, -1)], 16⟩,
  -- 246 matrix[1080] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 11, 0)
  ⟨[(27, 1), (42, 1)], 16⟩,
  -- 247 matrix[1084] upper · Q9ProfileRows.edge_overlap(true, 11, 2)
  ⟨[(27, 1), (63, 1), (206, -1)], 16⟩,
  -- 248 matrix[1098] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 12, 2)
  ⟨[(28, 1), (40, 1)], 16⟩,
  -- 249 matrix[1101] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 12, 3)
  ⟨[(28, 1), (36, 1)], 16⟩,
  -- 250 matrix[1102] upper · Q9ProfileRows.edge_overlap(true, 13, 0)
  ⟨[(29, 1), (60, 1), (212, -1)], 16⟩,
  -- 251 matrix[1105] upper · Q9ProfileRows.edge_overlap(true, 13, 1)
  ⟨[(29, 1), (63, 1), (213, -1)], 16⟩,
  -- 252 matrix[1110] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 13, 2)
  ⟨[(29, 1), (41, 1)], 16⟩,
  -- 253 matrix[1113] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 13, 3)
  ⟨[(29, 1), (37, 1)], 16⟩,
  -- 254 matrix[1114] upper · Q9ProfileRows.edge_overlap(true, 14, 0)
  ⟨[(30, 1), (63, 1), (216, -1)], 16⟩,
  -- 255 matrix[1117] upper · Q9ProfileRows.edge_overlap(true, 14, 1)
  ⟨[(30, 1), (60, 1), (217, -1)], 16⟩,
  -- 256 matrix[1122] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 14, 2)
  ⟨[(30, 1), (42, 1)], 16⟩,
  -- 257 matrix[1125] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 14, 3)
  ⟨[(30, 1), (38, 1)], 16⟩,
  -- 258 matrix[1138] upper · Q9ProfileRows.mixed_free_selector(true, 3)
  ⟨[(19, -3), (83, 1), (230, 3)], 0⟩,
  -- 259 matrix[1142] upper · Q9ProfileRows.mixed_free_selector(true, 4)
  ⟨[(20, -3), (84, 1), (240, 3)], 0⟩,
  -- 260 matrix[1146] upper · Q9ProfileRows.mixed_free_selector(true, 5)
  ⟨[(21, -3), (85, 1), (250, 3)], 0⟩,
  -- 261 matrix[1149] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 5)
  ⟨[(53, 2), (85, -1), (250, 32)], 32⟩,
  -- 262 matrix[1150] upper · Q9ProfileRows.mixed_free_selector(true, 6)
  ⟨[(22, -3), (86, 1), (260, 3)], 0⟩,
  -- 263 matrix[1153] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 6)
  ⟨[(54, 2), (86, -1), (260, 32)], 32⟩,
  -- 264 matrix[1154] upper · Q9ProfileRows.mixed_free_selector(true, 8)
  ⟨[(24, -3), (88, 1), (270, 3)], 0⟩,
  -- 265 matrix[1158] upper · Q9ProfileRows.mixed_free_selector(true, 9)
  ⟨[(25, -3), (89, 1), (280, 3)], 0⟩,
  -- 266 matrix[1161] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 9)
  ⟨[(57, 2), (89, -1), (280, 32)], 32⟩,
  -- 267 matrix[1162] upper · Q9ProfileRows.mixed_free_selector(true, 10)
  ⟨[(26, -3), (90, 1), (290, 3)], 0⟩,
  -- 268 matrix[1169] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 15)
  ⟨[(63, 2), (95, -1), (300, 32)], 32⟩,
  -- 269 matrix[1171] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.2(true, 7, 0)
  ⟨[(23, 2), (39, 2), (55, 1)], 29⟩,
  -- 270 matrix[1173] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.2(true, 11, 0)
  ⟨[(27, 2), (43, 2), (59, 1)], 29⟩,
  -- 271 matrix[1178] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.2(true, 13, 1)
  ⟨[(29, 2), (45, 2), (61, 1)], 29⟩,
  -- 272 matrix[1180] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.2(true, 14, 0)
  ⟨[(30, 2), (46, 2), (62, 1)], 29⟩,
  -- 273 root lower column 20 · Q9ProfileRows.chosen_lower_mixed for .chosen true 4
  ⟨[(20, -1)], -1⟩,
  -- 274 root lower column 24 · Q9ProfileRows.chosen_lower_mixed for .chosen true 8
  ⟨[(24, -1)], -1⟩,
  -- 275 root lower column 48 · Q9ProfileRows.eval_nonneg for .opposite true 0
  ⟨[(48, -1)], 0⟩,
  -- 276 root lower column 49 · Q9ProfileRows.eval_nonneg for .opposite true 1
  ⟨[(49, -1)], 0⟩,
  -- 277 root lower column 50 · Q9ProfileRows.eval_nonneg for .opposite true 2
  ⟨[(50, -1)], 0⟩,
  -- 278 root lower column 76 · Q9ProfileRows.eval_nonneg for .free false 12
  ⟨[(76, -1)], 0⟩,
  -- 279 root lower column 108 · Q9ProfileRows.eval_nonneg for .edge false 3 0
  ⟨[(108, -1)], 0⟩,
  -- 280 root lower column 109 · Q9ProfileRows.eval_nonneg for .edge false 3 1
  ⟨[(109, -1)], 0⟩,
  -- 281 root lower column 115 · Q9ProfileRows.eval_nonneg for .edge false 4 3
  ⟨[(115, -1)], 0⟩,
  -- 282 root lower column 116 · Q9ProfileRows.eval_nonneg for .edge false 5 0
  ⟨[(116, -1)], 0⟩,
  -- 283 root lower column 117 · Q9ProfileRows.eval_nonneg for .edge false 5 1
  ⟨[(117, -1)], 0⟩,
  -- 284 root lower column 119 · Q9ProfileRows.eval_nonneg for .edge false 5 3
  ⟨[(119, -1)], 0⟩,
  -- 285 root lower column 120 · Q9ProfileRows.eval_nonneg for .edge false 6 0
  ⟨[(120, -1)], 0⟩,
  -- 286 root lower column 121 · Q9ProfileRows.eval_nonneg for .edge false 6 1
  ⟨[(121, -1)], 0⟩,
  -- 287 root lower column 123 · Q9ProfileRows.eval_nonneg for .edge false 6 3
  ⟨[(123, -1)], 0⟩,
  -- 288 root lower column 127 · Q9ProfileRows.eval_nonneg for .edge false 7 3
  ⟨[(127, -1)], 0⟩,
  -- 289 root lower column 148 · Q9ProfileRows.eval_nonneg for .edge false 13 0
  ⟨[(148, -1)], 0⟩,
  -- 290 root lower column 149 · Q9ProfileRows.eval_nonneg for .edge false 13 1
  ⟨[(149, -1)], 0⟩,
  -- 291 root lower column 152 · Q9ProfileRows.eval_nonneg for .edge false 14 0
  ⟨[(152, -1)], 0⟩,
  -- 292 root lower column 153 · Q9ProfileRows.eval_nonneg for .edge false 14 1
  ⟨[(153, -1)], 0⟩,
  -- 293 root lower column 160 · Q9ProfileRows.eval_nonneg for .edge true 0 0
  ⟨[(160, -1)], 0⟩,
  -- 294 root lower column 161 · Q9ProfileRows.eval_nonneg for .edge true 0 1
  ⟨[(161, -1)], 0⟩,
  -- 295 root lower column 162 · Q9ProfileRows.eval_nonneg for .edge true 0 2
  ⟨[(162, -1)], 0⟩,
  -- 296 root lower column 164 · Q9ProfileRows.eval_nonneg for .edge true 1 0
  ⟨[(164, -1)], 0⟩,
  -- 297 root lower column 165 · Q9ProfileRows.eval_nonneg for .edge true 1 1
  ⟨[(165, -1)], 0⟩,
  -- 298 root lower column 166 · Q9ProfileRows.eval_nonneg for .edge true 1 2
  ⟨[(166, -1)], 0⟩,
  -- 299 root lower column 168 · Q9ProfileRows.eval_nonneg for .edge true 2 0
  ⟨[(168, -1)], 0⟩,
  -- 300 root lower column 169 · Q9ProfileRows.eval_nonneg for .edge true 2 1
  ⟨[(169, -1)], 0⟩,
  -- 301 root lower column 170 · Q9ProfileRows.eval_nonneg for .edge true 2 2
  ⟨[(170, -1)], 0⟩,
  -- 302 root lower column 172 · Q9ProfileRows.eval_nonneg for .edge true 3 0
  ⟨[(172, -1)], 0⟩,
  -- 303 root lower column 173 · Q9ProfileRows.eval_nonneg for .edge true 3 1
  ⟨[(173, -1)], 0⟩,
  -- 304 root lower column 174 · Q9ProfileRows.eval_nonneg for .edge true 3 2
  ⟨[(174, -1)], 0⟩,
  -- 305 root lower column 175 · Q9ProfileRows.eval_nonneg for .edge true 3 3
  ⟨[(175, -1)], 0⟩,
  -- 306 root lower column 176 · Q9ProfileRows.eval_nonneg for .edge true 4 0
  ⟨[(176, -1)], 0⟩,
  -- 307 root lower column 177 · Q9ProfileRows.eval_nonneg for .edge true 4 1
  ⟨[(177, -1)], 0⟩,
  -- 308 root lower column 178 · Q9ProfileRows.eval_nonneg for .edge true 4 2
  ⟨[(178, -1)], 0⟩,
  -- 309 root lower column 179 · Q9ProfileRows.eval_nonneg for .edge true 4 3
  ⟨[(179, -1)], 0⟩,
  -- 310 root lower column 181 · Q9ProfileRows.eval_nonneg for .edge true 5 1
  ⟨[(181, -1)], 0⟩,
  -- 311 root lower column 182 · Q9ProfileRows.eval_nonneg for .edge true 5 2
  ⟨[(182, -1)], 0⟩,
  -- 312 root lower column 183 · Q9ProfileRows.eval_nonneg for .edge true 5 3
  ⟨[(183, -1)], 0⟩,
  -- 313 root lower column 184 · Q9ProfileRows.eval_nonneg for .edge true 6 0
  ⟨[(184, -1)], 0⟩,
  -- 314 root lower column 186 · Q9ProfileRows.eval_nonneg for .edge true 6 2
  ⟨[(186, -1)], 0⟩,
  -- 315 root lower column 187 · Q9ProfileRows.eval_nonneg for .edge true 6 3
  ⟨[(187, -1)], 0⟩,
  -- 316 root lower column 192 · Q9ProfileRows.eval_nonneg for .edge true 8 0
  ⟨[(192, -1)], 0⟩,
  -- 317 root lower column 193 · Q9ProfileRows.eval_nonneg for .edge true 8 1
  ⟨[(193, -1)], 0⟩,
  -- 318 root lower column 194 · Q9ProfileRows.eval_nonneg for .edge true 8 2
  ⟨[(194, -1)], 0⟩,
  -- 319 root lower column 195 · Q9ProfileRows.eval_nonneg for .edge true 8 3
  ⟨[(195, -1)], 0⟩,
  -- 320 root lower column 197 · Q9ProfileRows.eval_nonneg for .edge true 9 1
  ⟨[(197, -1)], 0⟩,
  -- 321 root lower column 198 · Q9ProfileRows.eval_nonneg for .edge true 9 2
  ⟨[(198, -1)], 0⟩,
  -- 322 root lower column 199 · Q9ProfileRows.eval_nonneg for .edge true 9 3
  ⟨[(199, -1)], 0⟩,
  -- 323 root lower column 200 · Q9ProfileRows.eval_nonneg for .edge true 10 0
  ⟨[(200, -1)], 0⟩,
  -- 324 root lower column 202 · Q9ProfileRows.eval_nonneg for .edge true 10 2
  ⟨[(202, -1)], 0⟩,
  -- 325 root lower column 203 · Q9ProfileRows.eval_nonneg for .edge true 10 3
  ⟨[(203, -1)], 0⟩,
  -- 326 root lower column 208 · Q9ProfileRows.eval_nonneg for .edge true 12 0
  ⟨[(208, -1)], 0⟩,
  -- 327 root lower column 209 · Q9ProfileRows.eval_nonneg for .edge true 12 1
  ⟨[(209, -1)], 0⟩,
  -- 328 root lower column 222 · Q9ProfileRows.eval_nonneg for .edge true 15 2
  ⟨[(222, -1)], 0⟩,
  -- 329 root lower column 226 · Q9ProfileRows.eval_nonneg for .mix 3 1 1
  ⟨[(226, -1)], 0⟩,
  -- 330 root lower column 227 · Q9ProfileRows.eval_nonneg for .mix 3 1 2
  ⟨[(227, -1)], 0⟩,
  -- 331 root lower column 228 · Q9ProfileRows.eval_nonneg for .mix 3 1 3
  ⟨[(228, -1)], 0⟩,
  -- 332 root lower column 231 · Q9ProfileRows.eval_nonneg for .mix 3 2 1
  ⟨[(231, -1)], 0⟩,
  -- 333 root lower column 232 · Q9ProfileRows.eval_nonneg for .mix 3 2 2
  ⟨[(232, -1)], 0⟩,
  -- 334 root lower column 233 · Q9ProfileRows.eval_nonneg for .mix 3 3 1
  ⟨[(233, -1)], 0⟩,
  -- 335 root lower column 234 · Q9ProfileRows.eval_nonneg for .mix 3 4 1
  ⟨[(234, -1)], 0⟩,
  -- 336 root lower column 236 · Q9ProfileRows.eval_nonneg for .mix 4 1 1
  ⟨[(236, -1)], 0⟩,
  -- 337 root lower column 237 · Q9ProfileRows.eval_nonneg for .mix 4 1 2
  ⟨[(237, -1)], 0⟩,
  -- 338 root lower column 238 · Q9ProfileRows.eval_nonneg for .mix 4 1 3
  ⟨[(238, -1)], 0⟩,
  -- 339 root lower column 239 · Q9ProfileRows.eval_nonneg for .mix 4 1 4
  ⟨[(239, -1)], 0⟩,
  -- 340 root lower column 241 · Q9ProfileRows.eval_nonneg for .mix 4 2 1
  ⟨[(241, -1)], 0⟩,
  -- 341 root lower column 242 · Q9ProfileRows.eval_nonneg for .mix 4 2 2
  ⟨[(242, -1)], 0⟩,
  -- 342 root lower column 243 · Q9ProfileRows.eval_nonneg for .mix 4 3 1
  ⟨[(243, -1)], 0⟩,
  -- 343 root lower column 244 · Q9ProfileRows.eval_nonneg for .mix 4 4 1
  ⟨[(244, -1)], 0⟩,
  -- 344 root lower column 246 · Q9ProfileRows.eval_nonneg for .mix 5 1 1
  ⟨[(246, -1)], 0⟩,
  -- 345 root lower column 247 · Q9ProfileRows.eval_nonneg for .mix 5 1 2
  ⟨[(247, -1)], 0⟩,
  -- 346 root lower column 248 · Q9ProfileRows.eval_nonneg for .mix 5 1 3
  ⟨[(248, -1)], 0⟩,
  -- 347 root lower column 249 · Q9ProfileRows.eval_nonneg for .mix 5 1 4
  ⟨[(249, -1)], 0⟩,
  -- 348 root lower column 251 · Q9ProfileRows.eval_nonneg for .mix 5 2 1
  ⟨[(251, -1)], 0⟩,
  -- 349 root lower column 252 · Q9ProfileRows.eval_nonneg for .mix 5 2 2
  ⟨[(252, -1)], 0⟩,
  -- 350 root lower column 253 · Q9ProfileRows.eval_nonneg for .mix 5 3 1
  ⟨[(253, -1)], 0⟩,
  -- 351 root lower column 256 · Q9ProfileRows.eval_nonneg for .mix 6 1 1
  ⟨[(256, -1)], 0⟩,
  -- 352 root lower column 257 · Q9ProfileRows.eval_nonneg for .mix 6 1 2
  ⟨[(257, -1)], 0⟩,
  -- 353 root lower column 258 · Q9ProfileRows.eval_nonneg for .mix 6 1 3
  ⟨[(258, -1)], 0⟩,
  -- 354 root lower column 259 · Q9ProfileRows.eval_nonneg for .mix 6 1 4
  ⟨[(259, -1)], 0⟩,
  -- 355 root lower column 261 · Q9ProfileRows.eval_nonneg for .mix 6 2 1
  ⟨[(261, -1)], 0⟩,
  -- 356 root lower column 262 · Q9ProfileRows.eval_nonneg for .mix 6 2 2
  ⟨[(262, -1)], 0⟩,
  -- 357 root lower column 263 · Q9ProfileRows.eval_nonneg for .mix 6 3 1
  ⟨[(263, -1)], 0⟩,
  -- 358 root lower column 264 · Q9ProfileRows.eval_nonneg for .mix 6 4 1
  ⟨[(264, -1)], 0⟩,
  -- 359 root lower column 266 · Q9ProfileRows.eval_nonneg for .mix 8 1 1
  ⟨[(266, -1)], 0⟩,
  -- 360 root lower column 267 · Q9ProfileRows.eval_nonneg for .mix 8 1 2
  ⟨[(267, -1)], 0⟩,
  -- 361 root lower column 268 · Q9ProfileRows.eval_nonneg for .mix 8 1 3
  ⟨[(268, -1)], 0⟩,
  -- 362 root lower column 269 · Q9ProfileRows.eval_nonneg for .mix 8 1 4
  ⟨[(269, -1)], 0⟩,
  -- 363 root lower column 271 · Q9ProfileRows.eval_nonneg for .mix 8 2 1
  ⟨[(271, -1)], 0⟩,
  -- 364 root lower column 272 · Q9ProfileRows.eval_nonneg for .mix 8 2 2
  ⟨[(272, -1)], 0⟩,
  -- 365 root lower column 273 · Q9ProfileRows.eval_nonneg for .mix 8 3 1
  ⟨[(273, -1)], 0⟩,
  -- 366 root lower column 274 · Q9ProfileRows.eval_nonneg for .mix 8 4 1
  ⟨[(274, -1)], 0⟩,
  -- 367 root lower column 276 · Q9ProfileRows.eval_nonneg for .mix 9 1 1
  ⟨[(276, -1)], 0⟩,
  -- 368 root lower column 277 · Q9ProfileRows.eval_nonneg for .mix 9 1 2
  ⟨[(277, -1)], 0⟩,
  -- 369 root lower column 278 · Q9ProfileRows.eval_nonneg for .mix 9 1 3
  ⟨[(278, -1)], 0⟩,
  -- 370 root lower column 279 · Q9ProfileRows.eval_nonneg for .mix 9 1 4
  ⟨[(279, -1)], 0⟩,
  -- 371 root lower column 281 · Q9ProfileRows.eval_nonneg for .mix 9 2 1
  ⟨[(281, -1)], 0⟩,
  -- 372 root lower column 282 · Q9ProfileRows.eval_nonneg for .mix 9 2 2
  ⟨[(282, -1)], 0⟩,
  -- 373 root lower column 283 · Q9ProfileRows.eval_nonneg for .mix 9 3 1
  ⟨[(283, -1)], 0⟩,
  -- 374 root lower column 284 · Q9ProfileRows.eval_nonneg for .mix 9 4 1
  ⟨[(284, -1)], 0⟩,
  -- 375 root lower column 286 · Q9ProfileRows.eval_nonneg for .mix 10 1 1
  ⟨[(286, -1)], 0⟩,
  -- 376 root lower column 287 · Q9ProfileRows.eval_nonneg for .mix 10 1 2
  ⟨[(287, -1)], 0⟩,
  -- 377 root lower column 288 · Q9ProfileRows.eval_nonneg for .mix 10 1 3
  ⟨[(288, -1)], 0⟩,
  -- 378 root lower column 289 · Q9ProfileRows.eval_nonneg for .mix 10 1 4
  ⟨[(289, -1)], 0⟩,
  -- 379 root lower column 291 · Q9ProfileRows.eval_nonneg for .mix 10 2 1
  ⟨[(291, -1)], 0⟩,
  -- 380 root lower column 292 · Q9ProfileRows.eval_nonneg for .mix 10 2 2
  ⟨[(292, -1)], 0⟩,
  -- 381 root lower column 293 · Q9ProfileRows.eval_nonneg for .mix 10 3 1
  ⟨[(293, -1)], 0⟩,
  -- 382 root lower column 294 · Q9ProfileRows.eval_nonneg for .mix 10 4 1
  ⟨[(294, -1)], 0⟩,
  -- 383 root lower column 296 · Q9ProfileRows.eval_nonneg for .mix 15 1 1
  ⟨[(296, -1)], 0⟩,
  -- 384 root lower column 297 · Q9ProfileRows.eval_nonneg for .mix 15 1 2
  ⟨[(297, -1)], 0⟩,
  -- 385 root lower column 298 · Q9ProfileRows.eval_nonneg for .mix 15 1 3
  ⟨[(298, -1)], 0⟩,
  -- 386 root lower column 299 · Q9ProfileRows.eval_nonneg for .mix 15 1 4
  ⟨[(299, -1)], 0⟩,
  -- 387 root lower column 301 · Q9ProfileRows.eval_nonneg for .mix 15 2 1
  ⟨[(301, -1)], 0⟩,
  -- 388 root lower column 302 · Q9ProfileRows.eval_nonneg for .mix 15 2 2
  ⟨[(302, -1)], 0⟩,
  -- 389 root lower column 303 · Q9ProfileRows.eval_nonneg for .mix 15 3 1
  ⟨[(303, -1)], 0⟩,
  -- 390 root lower column 304 · Q9ProfileRows.eval_nonneg for .mix 15 4 1
  ⟨[(304, -1)], 0⟩,
  -- 391 root lower column 305 · Q9ProfileRows.eval_nonneg for .mix 15 5 1
  ⟨[(305, -1)], 0⟩,
  -- 392 root upper column 4 · Q9ProfileRows.chosen_upper_mixed for .chosen false 4
  ⟨[(4, 1)], 5⟩,
  -- 393 root upper column 7 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 7
  ⟨[(7, 1)], 0⟩,
  -- 394 root upper column 11 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 11
  ⟨[(11, 1)], 0⟩,
  -- 395 root upper column 12 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 12
  ⟨[(12, 1)], 0⟩,
  -- 396 root upper column 13 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 13
  ⟨[(13, 1)], 0⟩,
  -- 397 root upper column 14 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 14
  ⟨[(14, 1)], 0⟩,
  -- 398 root upper column 16 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 0
  ⟨[(16, 1)], 0⟩,
  -- 399 root upper column 17 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 1
  ⟨[(17, 1)], 0⟩,
  -- 400 root upper column 18 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 2
  ⟨[(18, 1)], 0⟩
]

private def node8 : Refutation 314 :=
  (.combination [
    (0, 2747640), (1, 2747640), (3, 5495280), (5, 5495280), (7, 2400396), (8, 562164),
    (9, 1338000), (10, 306372), (11, 306372), (12, 306372), (13, 2556737), (14, 612744),
    (15, 306372), (16, 306372), (17, 306372), (18, 2676000), (19, 612744), (20, 306372),
    (21, 306372), (22, 306372), (23, 2676000), (24, 612744), (27, 1897224), (29, 306372),
    (30, 1031628), (31, 912365), (33, 1031628), (34, 1031628), (36, 1031628), (37, 1031628),
    (39, 559224), (40, 559224), (41, 472404), (42, 472404), (43, 778776), (47, 1457608),
    (51, 1569604), (55, 1569604), (59, 1279404), (60, 306372), (61, 231604), (62, 119608),
    (64, 1106396), (65, 987133), (66, 231604), (67, 231604), (68, 1106396), (69, 1106396),
    (70, 231604), (71, 231604), (72, 1106396), (73, 1106396), (75, 58596), (76, 58596),
    (78, 290200), (79, 290200), (80, 280032), (81, 1116564), (82, 924192), (83, 2349816),
    (84, 1174908), (85, 22480), (89, 154520), (92, 21912), (93, 44392), (98, 21912),
    (100, 22480), (106, 22480), (117, 110128), (120, 132608), (123, 132608), (126, 110128),
    (128, 132608), (131, 110128), (133, 154520), (134, 177000), (135, 264648), (136, 264648),
    (149, 22480), (154, 154520), (155, 177000), (157, 287128), (158, 154520), (159, 177000),
    (161, 264648), (162, 154520), (163, 177000), (165, 264648), (166, 177000), (167, 210196),
    (168, 10532052), (169, 1481280), (171, 1481280), (172, 1481280), (173, 24993408), (174, 2400396),
    (175, 2417256), (176, 1174908), (177, 28973252), (178, 5454824), (179, 2815080), (180, 143280),
    (181, 28850220), (182, 5495280), (183, 2747640), (185, 28850220), (186, 5495280), (187, 2747640),
    (189, 1705908), (190, 24993408), (191, 2400396), (192, 2417256), (193, 1174908), (194, 24993408),
    (195, 2400396), (196, 2417256), (197, 1174908), (198, 24993408), (199, 2400396), (200, 2417256),
    (201, 1174908), (202, 499596), (203, 1660948), (204, 1684660), (205, 1684660), (207, 22526688),
    (208, 2504640), (209, 1818816), (210, 737952), (217, 1351848), (218, 225308), (240, 920932),
    (241, 119263), (242, 1373820), (243, 1373820), (248, 514368), (249, 62336), (250, 62336),
    (252, 55676), (254, 364716), (257, 22480), (258, 55676), (260, 80944), (261, 55676),
    (262, 22480), (264, 80944), (265, 22480), (266, 44960), (271, 22480), (272, 22480),
    (274, 22480), (275, 10716), (277, 742752), (278, 21248), (279, 21248), (282, 173196),
    (283, 238932), (284, 238932), (285, 111996), (286, 306372), (287, 306372), (288, 605648),
    (289, 119263), (290, 472404), (291, 493652), (292, 472404), (293, 119263), (294, 493652),
    (295, 311448), (296, 111996), (297, 290200), (298, 290200), (299, 111996), (300, 568),
    (301, 568), (303, 44392), (305, 44392), (307, 44392), (308, 44392), (309, 22480),
    (310, 22480), (311, 331520), (312, 22480), (315, 309040), (316, 287128), (317, 309608),
    (318, 309608), (319, 309608), (320, 309608), (321, 309608), (322, 309608), (325, 331520),
    (326, 44392), (327, 22480), (328, 331520), (329, 22480), (330, 22480), (331, 331520),
    (332, 22480), (333, 22480), (334, 22480), (336, 2552136), (337, 1309788), (338, 67440),
    (339, 1326648), (340, 84300), (341, 101160), (342, 50580), (343, 10265760), (344, 7593960),
    (345, 4922160), (346, 2393640), (347, 5875148), (348, 3203348), (349, 1484536), (351, 8242920),
    (352, 5495280), (353, 2747640), (355, 4121460), (356, 1373820), (358, 8242920), (359, 5495280),
    (360, 2747640), (362, 4121460), (363, 1373820), (366, 2552136), (367, 1309788), (368, 67440),
    (370, 1326648), (371, 84300), (372, 101160), (373, 50580), (374, 2552136), (375, 1309788),
    (376, 67440), (378, 1326648), (379, 84300), (380, 101160), (381, 50580), (382, 2552136),
    (383, 1309788), (384, 67440), (386, 1326648), (387, 84300), (388, 101160), (389, 50580),
    (390, 2504640), (391, 1423776), (392, 342912), (394, 1252320), (395, 171456), (397, 1028736),
    (399, 40456), (400, 4095744), (401, 3486576), (402, 3527789), (403, 3623340), (404, 3623340),
    (405, 824712), (406, 868536), (407, 868536)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node8_checked : check (⟨[(260, 1)], 0⟩ :: ⟨[(250, 1)], 0⟩ :: ⟨[(224, 1)], 18⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(224, 1)], 20⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 21⟩ :: rows) node8 = true :=
  by decide +kernel

private def node9 : Refutation 314 :=
  (.combination [
    (0, 325301188), (1, 32019984), (3, 62476320), (5, 64039968), (7, 27067248), (8, 6520132),
    (9, 15617206), (10, 3366262), (11, 3292966), (12, 3292966), (13, 29637014), (14, 6659228),
    (15, 3292966), (16, 3292966), (17, 3121942), (18, 31234412), (19, 6659228), (20, 3292966),
    (21, 3292966), (22, 3121942), (23, 31234412), (24, 6659228), (25, 171024), (26, 171024),
    (27, 21830162), (29, 3537286), (30, 12324240), (31, 10726842), (33, 12324240), (34, 12324240),
    (36, 12324240), (37, 12324240), (39, 6041932), (40, 6041932), (41, 6282308), (42, 6282308),
    (43, 9404250), (47, 16839783), (48, 73296), (51, 18708220), (52, 73296), (55, 18121852),
    (56, 73296), (59, 14971346), (60, 3195238), (61, 2504646), (62, 1222577), (63, 586368),
    (64, 13112560), (65, 11588458), (66, 3091014), (67, 3091014), (68, 12526192), (69, 12599488),
    (70, 2504646), (71, 2504646), (72, 13112560), (73, 13185856), (75, 645860), (76, 645860),
    (78, 3150506), (79, 3736874), (80, 3986220), (81, 12276846), (82, 10054054), (83, 25967808),
    (84, 14697784), (87, 195456), (89, 2055712), (98, 390912), (104, 390912), (108, 195456),
    (110, 195456), (111, 195456), (114, 195456), (117, 2017392), (120, 2017392), (123, 2017392),
    (126, 2017392), (128, 1821936), (130, 1860256), (133, 1860256), (134, 1860256), (136, 3682192),
    (138, 390912), (139, 390912), (141, 390912), (142, 390912), (144, 195456), (145, 195456),
    (147, 195456), (150, 195456), (154, 1664800), (155, 1664800), (157, 3682192), (158, 1664800),
    (159, 1664800), (161, 3682192), (162, 1860256), (163, 1860256), (166, 1860256), (167, 1968744),
    (168, 119745608), (169, 15955398), (170, 443632), (171, 16399030), (172, 16399030), (173, 278818848),
    (174, 26554176), (175, 26554176), (176, 13277088), (177, 335090088), (178, 64039968), (179, 32019984),
    (180, 781824), (181, 336209832), (182, 64039968), (183, 32019984), (185, 314392068), (186, 64039968),
    (187, 49632132), (188, 781824), (189, 20278552), (190, 281457504), (191, 27140544), (192, 27140544),
    (193, 13179360), (194, 281811768), (195, 27140544), (196, 27213840), (197, 13179360), (198, 282043872),
    (199, 27140544), (200, 26554176), (201, 13179360), (202, 5888568), (203, 19692184), (204, 19692184),
    (205, 20278552), (207, 266636240), (208, 29115888), (209, 20387040), (210, 8457712), (217, 7687344),
    (218, 1281224), (235, 345688), (236, 586152), (237, 203168), (238, 248176), (239, 541144),
    (240, 11545976), (241, 1597398), (242, 16009992), (246, 93656), (247, 390912), (248, 6993040),
    (252, 108488), (254, 4219912), (258, 499400), (260, 781824), (261, 108488), (269, 6066172),
    (270, 9748364), (272, 24432), (273, 24432), (275, 108488), (277, 8222848), (282, 1701246),
    (283, 1701246), (284, 1701246), (285, 1282069), (286, 3121942), (287, 3121942), (288, 7735401),
    (289, 1597398), (290, 6282308), (291, 5866964), (292, 6282308), (293, 1597398), (294, 6453332),
    (295, 3321530), (296, 1868437), (297, 3736874), (298, 3150506), (299, 1282069), (301, 195456),
    (302, 38320), (305, 38320), (307, 195456), (308, 3915968), (309, 195456), (310, 390912),
    (311, 4111424), (314, 4073104), (315, 4073104), (316, 3682192), (317, 4073104), (318, 4073104),
    (319, 3682192), (320, 3682192), (321, 3877648), (322, 3682192), (324, 390912), (325, 4111424),
    (326, 390912), (327, 390912), (328, 4111424), (329, 390912), (331, 4111424), (332, 195456),
    (334, 390912), (336, 26554176), (337, 13277088), (339, 13277088), (343, 123388992), (344, 92150832),
    (345, 60912672), (346, 30456336), (347, 71676824), (348, 40438664), (349, 19964656), (350, 3672240),
    (351, 96059952), (352, 64039968), (353, 32019984), (355, 48029976), (356, 16009992), (358, 188992608),
    (359, 140142300), (360, 91291992), (361, 43223508), (362, 125734464), (363, 76884156), (364, 62476320),
    (366, 29486016), (367, 15524832), (368, 1563648), (369, 781824), (370, 15524832), (371, 1563648),
    (372, 1563648), (373, 781824), (374, 28924080), (375, 14889600), (376, 855120), (378, 15056552),
    (379, 1022072), (380, 1189024), (381, 781824), (382, 27140544), (383, 13765728), (384, 390912),
    (385, 195456), (386, 13570272), (387, 195456), (389, 781824), (390, 27330272), (391, 15400944),
    (392, 3471616), (394, 13665136), (395, 1735808), (397, 15771696), (398, 3571232), (400, 46883358),
    (401, 39345264), (402, 40176388), (403, 41773786), (404, 40601050), (405, 9516058), (406, 9959690),
    (407, 9959690)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node9_checked : check (⟨[(260, -1)], -1⟩ :: ⟨[(250, 1)], 0⟩ :: ⟨[(224, 1)], 18⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(224, 1)], 20⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 21⟩ :: rows) node9 = true :=
  by decide +kernel

private def node7 : Refutation 314 :=
  .split 260 0 node8 node9

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node7_checked : check (⟨[(250, 1)], 0⟩ :: ⟨[(224, 1)], 18⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(224, 1)], 20⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 21⟩ :: rows) node7 = true :=
  Bool.and_eq_true_iff.mpr ⟨node8_checked, node9_checked⟩

private def node10 : Refutation 314 :=
  (.combination [
    (0, 1688670816), (2, 293815680), (4, 317940000), (6, 137049360), (7, 23808288), (8, 78541176),
    (9, 18244296), (10, 18244296), (11, 18244296), (12, 152286777), (13, 36488592), (14, 18244296),
    (15, 18244296), (16, 14674632), (17, 157082352), (18, 36488592), (19, 18244296), (20, 18244296),
    (21, 14674632), (22, 157082352), (23, 36488592), (24, 3569664), (25, 3569664), (26, 112924952),
    (27, 1392720), (28, 20421240), (29, 60296880), (30, 55501305), (32, 60296880), (33, 60296880),
    (35, 60296880), (36, 60296880), (38, 30814112), (39, 30814112), (40, 29482768), (41, 29482768),
    (42, 44157400), (46, 85205148), (50, 87541328), (54, 85205148), (58, 73552696), (59, 14674632),
    (60, 6663972), (61, 6663972), (62, 2336180), (63, 71877204), (64, 67081629), (65, 9000152),
    (66, 9000152), (67, 69541024), (68, 69541024), (69, 6663972), (70, 6663972), (71, 71877204),
    (72, 71877204), (74, 4988480), (75, 4988480), (77, 11652452), (78, 13988632), (79, 19846512),
    (80, 63683144), (81, 54046888), (82, 109488792), (83, 78541176), (84, 3105424), (85, 3105424),
    (88, 6469456), (89, 3105424), (90, 3105424), (97, 6081432), (98, 3105424), (101, 2976008),
    (103, 2976008), (104, 3105424), (109, 6081432), (110, 6081432), (113, 2976008), (117, 388024),
    (118, 3493448), (120, 3505440), (123, 3493448), (124, 6598872), (128, 388024), (130, 11992),
    (132, 3493448), (133, 6598872), (134, 3505440), (137, 9186856), (138, 6081432), (140, 6081432),
    (141, 2976008), (143, 9186856), (144, 6081432), (146, 6081432), (149, 2976008), (153, 388024),
    (154, 3493448), (157, 3493448), (158, 6598872), (161, 388024), (162, 3493448), (164, 3505440),
    (165, 3493448), (166, 7269528), (167, 579358416), (168, 74765880), (169, 3775296), (170, 78541176),
    (171, 78541176), (172, 1341197424), (173, 127733088), (174, 127733088), (175, 63866544), (176, 1673026320),
    (177, 312681840), (178, 111830160), (180, 1518275136), (181, 317940000), (182, 246515136), (184, 1671273600),
    (185, 317940000), (186, 118841040), (188, 98337792), (189, 1364968080), (190, 137049360), (191, 137049360),
    (192, 60296880), (193, 1377519360), (194, 137049360), (195, 128402400), (196, 60296880), (197, 1364968080),
    (198, 137049360), (199, 137049360), (200, 60296880), (201, 31313632), (202, 89021520), (203, 98337792),
    (204, 76599824), (205, 769244), (206, 1254198624), (207, 141930432), (208, 99008448), (209, 38773728),
    (216, 115819200), (217, 19303200), (235, 1971312), (236, 1803984), (237, 3775296), (239, 89021520),
    (240, 4795575), (242, 85516080), (245, 7066080), (247, 32191488), (251, 670656), (253, 19820416),
    (257, 670656), (260, 6881504), (266, 49168896), (267, 49168896), (268, 3505440), (271, 223104),
    (272, 223104), (274, 670656), (276, 38299520), (278, 11652452), (285, 14674632), (286, 14674632),
    (287, 35388612), (288, 4795575), (289, 29482768), (290, 33052432), (291, 29482768), (292, 4795575),
    (293, 35388612), (294, 17558296), (295, 2336180), (296, 13988632), (297, 11652452), (299, 3105424),
    (301, 13068328), (302, 3105424), (304, 16173752), (305, 129416), (307, 9562888), (308, 6081432),
    (309, 2976008), (310, 19149760), (312, 6210848), (314, 6081432), (317, 2976008), (319, 6210848),
    (320, 6081432), (322, 6210848), (324, 19149760), (325, 6081432), (327, 19149760), (328, 2976008),
    (329, 6210848), (330, 19149760), (331, 6081432), (332, 6210848), (335, 127733088), (336, 63866544),
    (338, 63866544), (342, 447320640), (343, 335490480), (344, 223660320), (345, 111830160), (346, 223660320),
    (347, 111830160), (349, 43404240), (350, 953820000), (351, 707304864), (352, 460789728), (353, 214274592),
    (354, 635880000), (355, 389364864), (356, 317940000), (357, 464847840), (358, 346006800), (359, 227165760),
    (360, 108324720), (361, 232423920), (362, 113582880), (364, 24124320), (365, 186416160), (366, 109663680),
    (367, 32911200), (368, 16455600), (369, 109663680), (370, 32911200), (371, 32911200), (372, 16455600),
    (373, 144019680), (374, 75914160), (375, 7808640), (377, 74333280), (378, 6227760), (379, 4646880),
    (380, 16455600), (381, 186416160), (382, 109663680), (383, 32911200), (384, 16455600), (385, 109663680),
    (386, 32911200), (387, 32911200), (388, 16455600), (389, 141930432), (390, 81695712), (391, 21460992),
    (393, 70965216), (394, 10730496), (396, 64382976), (398, 5258160), (399, 234276840), (400, 193963056),
    (401, 209314769), (402, 204794072), (403, 222657372), (404, 42570024), (405, 46215904), (406, 46345320)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node10_checked : check (⟨[(250, -1)], -1⟩ :: ⟨[(224, 1)], 18⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(224, 1)], 20⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 21⟩ :: rows) node10 = true :=
  by decide +kernel

private def node6 : Refutation 314 :=
  .split 250 0 node7 node10

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node6_checked : check (⟨[(224, 1)], 18⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(224, 1)], 20⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 21⟩ :: rows) node6 = true :=
  Bool.and_eq_true_iff.mpr ⟨node7_checked, node10_checked⟩

private def node11 : Refutation 314 :=
  (.combination [
    (0, 14457088), (1, 70195200), (3, 70195200), (5, 31193760), (6, 12992528), (7, 13653584),
    (8, 215024), (9, 653104), (10, 653104), (11, 27258597), (12, 430048), (13, 653104),
    (14, 653104), (16, 27307168), (17, 430048), (18, 653104), (19, 653104), (21, 27307168),
    (22, 430048), (23, 653104), (24, 653104), (25, 24934528), (27, 430048), (28, 13000480),
    (29, 12951909), (31, 13000480), (32, 13000480), (34, 13000480), (35, 13000480), (37, 10627840),
    (38, 10627840), (39, 2372640), (40, 2372640), (41, 2372640), (43, 438080), (44, 438080),
    (45, 19190560), (47, 438080), (48, 438080), (49, 24289456), (51, 438080), (52, 438080),
    (53, 24289456), (55, 438080), (56, 438080), (57, 14091664), (59, 10197792), (60, 5098896),
    (62, 3017712), (63, 2969141), (64, 10197792), (65, 10197792), (66, 3017712), (67, 3017712),
    (68, 10197792), (69, 10197792), (70, 3017712), (71, 3017712), (76, 10197792), (77, 10197792),
    (79, 13215504), (80, 10842864), (81, 27316800), (82, 16886400), (87, 639216), (89, 647672),
    (92, 647672), (93, 8456), (94, 8456), (96, 122008), (97, 656128), (99, 656128),
    (102, 113552), (103, 656128), (105, 656128), (108, 113552), (109, 639216), (112, 639216),
    (113, 16912), (114, 16912), (120, 8456), (125, 16912), (130, 16912), (136, 769680),
    (137, 769680), (139, 769680), (140, 769680), (142, 769680), (143, 769680), (145, 639216),
    (148, 639216), (149, 130464), (150, 130464), (154, 130464), (158, 130464), (162, 130464),
    (165, 3696), (166, 131970384), (167, 669232), (168, 14282608), (169, 1003848), (170, 686144),
    (171, 122291232), (172, 11646784), (173, 11646784), (174, 5823392), (175, 355294784), (176, 66733184),
    (177, 27316800), (178, 1298256), (179, 358756800), (180, 70195200), (181, 27316800), (183, 358756800),
    (184, 70195200), (185, 27316800), (187, 8092568), (188, 311274264), (189, 29923008), (190, 29796168),
    (191, 14707824), (192, 94013136), (193, 9161408), (194, 8907728), (195, 4377760), (196, 121276512),
    (197, 11757920), (198, 11504240), (199, 5676016), (200, 1985184), (201, 16886400), (202, 6527344),
    (203, 7825600), (205, 308031408), (206, 31193760), (207, 27316800), (208, 12992528), (215, 62582400),
    (216, 10430400), (217, 405888), (219, 67648), (220, 405888), (222, 67648), (223, 334616),
    (225, 3588936), (227, 10359056), (229, 5204896), (231, 9060800), (236, 16912), (238, 15588144),
    (239, 48571), (240, 16886400), (241, 16886400), (242, 14496), (243, 14496), (244, 101472),
    (245, 101472), (246, 2604352), (248, 1298256), (250, 3696), (252, 1282128), (256, 3696),
    (259, 3696), (262, 1298256), (273, 3696), (275, 12983568), (279, 170328), (283, 5098896),
    (286, 7686560), (287, 48571), (288, 2372640), (289, 2587664), (290, 2372640), (291, 48571),
    (292, 2587664), (293, 10412816), (294, 5098896), (295, 10197792), (296, 10197792), (297, 5098896),
    (300, 1286888), (301, 8456), (302, 16912), (303, 1295344), (304, 16912), (305, 8456),
    (306, 1295344), (309, 1278432), (323, 1408896), (324, 122008), (325, 130464), (326, 1408896),
    (327, 113552), (328, 130464), (329, 1408896), (330, 113552), (334, 11646784), (335, 5823392),
    (337, 5823392), (341, 101477664), (342, 75459120), (343, 49440576), (344, 24720288), (345, 51630880),
    (346, 25612336), (347, 1784096), (349, 109267200), (350, 81950400), (351, 54633600), (352, 27316800),
    (353, 55958400), (354, 28641600), (355, 2649600), (356, 109267200), (357, 81950400), (358, 54633600),
    (359, 27316800), (360, 55958400), (361, 28641600), (362, 2649600), (364, 30937728), (365, 15849384),
    (366, 761040), (367, 380520), (368, 15722544), (369, 634200), (370, 507360), (372, 9364352),
    (373, 4834384), (374, 304416), (375, 152208), (376, 4682176), (377, 152208), (380, 11960864),
    (381, 6132640), (382, 304416), (383, 152208), (384, 5980432), (385, 152208), (388, 31193760),
    (389, 16869488), (390, 2545216), (391, 1213472), (392, 15596880), (393, 1272608), (395, 5208704),
    (397, 3462016), (398, 44514968), (399, 41986000), (400, 50887589), (401, 40577104), (402, 41875360),
    (403, 164288), (404, 498904), (405, 181200)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node11_checked : check (⟨[(224, -1)], -19⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(224, 1)], 20⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 21⟩ :: rows) node11 = true :=
  by decide +kernel

private def node5 : Refutation 314 :=
  .split 224 18 node6 node11

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node5_checked : check (⟨[(265, 1)], 0⟩ :: ⟨[(224, 1)], 20⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 21⟩ :: rows) node5 = true :=
  Bool.and_eq_true_iff.mpr ⟨node6_checked, node11_checked⟩

private def node12 : Refutation 314 :=
  (.combination [
    (0, 12), (4, 2), (5, 1), (80, 2), (81, 1), (165, 9),
    (170, 21), (171, 2), (172, 2), (173, 1), (182, 21), (183, 2),
    (184, 2), (185, 1), (186, 1), (187, 21), (188, 2), (189, 2),
    (190, 1), (191, 21), (192, 2), (193, 2), (194, 1), (202, 1),
    (204, 21), (205, 2), (206, 2), (207, 1), (209, 6), (210, 1),
    (220, 6), (221, 1), (223, 1), (227, 1), (229, 1), (333, 2),
    (334, 1), (336, 1), (355, 2), (356, 1), (359, 1), (363, 2),
    (364, 1), (367, 1), (371, 2), (372, 1), (375, 1), (387, 2),
    (388, 1), (391, 1), (397, 1), (401, 1)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node12_checked : check (⟨[(265, -1)], -1⟩ :: ⟨[(224, 1)], 20⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 21⟩ :: rows) node12 = true :=
  by decide +kernel

private def node4 : Refutation 314 :=
  .split 265 0 node5 node12

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node4_checked : check (⟨[(224, 1)], 20⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 21⟩ :: rows) node4 = true :=
  Bool.and_eq_true_iff.mpr ⟨node5_checked, node12_checked⟩

private def node13 : Refutation 314 :=
  (.combination [
    (0, 3916240), (1, 9737040), (3, 6765184), (5, 2161576), (6, 191256), (7, 1005688),
    (8, 1005688), (9, 4323152), (10, 382512), (11, 1005688), (12, 1005688), (13, 144024),
    (14, 4323152), (15, 382512), (16, 1005688), (17, 1005688), (18, 144024), (19, 4323152),
    (20, 382512), (21, 861664), (22, 861664), (23, 4179128), (25, 238488), (26, 1155888),
    (27, 1155888), (29, 1155888), (30, 1155888), (32, 1155888), (33, 1155888), (35, 1155888),
    (36, 1155888), (39, 144024), (41, 814432), (42, 814432), (43, 3458324), (45, 814432),
    (46, 814432), (47, 3940640), (49, 814432), (50, 814432), (51, 3940640), (53, 814432),
    (54, 814432), (55, 2976008), (56, 144024), (57, 964632), (58, 482316), (60, 382512),
    (61, 382512), (62, 964632), (63, 964632), (64, 382512), (65, 382512), (66, 964632),
    (67, 964632), (68, 382512), (69, 382512), (74, 964632), (75, 964632), (76, 180168),
    (77, 1166976), (78, 1347144), (79, 4227424), (80, 2011376), (86, 15744), (93, 585816),
    (94, 15744), (99, 585816), (100, 15744), (105, 585816), (106, 15744), (108, 15744),
    (109, 15744), (111, 15744), (112, 15744), (113, 585816), (116, 585816), (119, 585816),
    (122, 585816), (124, 585816), (127, 585816), (129, 15744), (130, 15744), (131, 601560),
    (132, 601560), (136, 15744), (139, 15744), (142, 15744), (144, 31488), (145, 31488),
    (147, 31488), (148, 31488), (149, 31488), (153, 601560), (157, 601560), (161, 601560),
    (163, 31488), (164, 18732144), (165, 2286008), (166, 731056), (167, 2286008), (168, 2286008),
    (169, 33745824), (170, 3213888), (171, 3213888), (172, 1606944), (173, 58444140), (174, 10232848),
    (175, 8102380), (176, 855488), (177, 48064656), (178, 9737040), (179, 5489064), (181, 48064656),
    (182, 9737040), (183, 5489064), (185, 1575456), (186, 43793001), (187, 4349932), (188, 4268137),
    (189, 2011376), (190, 33698592), (191, 3355584), (192, 3261120), (193, 1542000), (194, 43844784),
    (195, 4321888), (196, 4227424), (197, 2025152), (198, 362920), (199, 2011376), (200, 1280320),
    (201, 1763472), (203, 44893848), (204, 6945352), (205, 4227424), (208, 1487424), (209, 247904),
    (213, 8521872), (214, 1420312), (215, 271584), (217, 45264), (218, 271584), (219, 8249616),
    (220, 1420200), (225, 483152), (226, 247904), (227, 483152), (230, 247904), (238, 1209144),
    (239, 1209144), (240, 9348), (241, 9348), (242, 17712), (243, 17712), (244, 1979888),
    (245, 607584), (247, 782944), (249, 284200), (251, 795736), (254, 31488), (255, 800656),
    (256, 607584), (257, 31488), (259, 516456), (271, 31488), (273, 1742920), (276, 2117508),
    (277, 40713), (278, 989944), (279, 974200), (280, 974200), (281, 482316), (282, 144024),
    (283, 144024), (284, 482316), (291, 964632), (292, 482316), (293, 964632), (294, 964632),
    (295, 482316), (300, 15744), (302, 15744), (311, 585816), (312, 570072), (313, 601560),
    (314, 585816), (315, 570072), (316, 601560), (317, 585816), (318, 570072), (323, 31488),
    (326, 31488), (331, 31488), (332, 3213888), (333, 1606944), (335, 1606944), (339, 27276592),
    (340, 20029700), (341, 12782808), (342, 6391404), (343, 17899232), (344, 10652340), (345, 8521872),
    (347, 21956256), (348, 16467192), (349, 10978128), (350, 5489064), (351, 13428360), (352, 7939296),
    (353, 4900464), (354, 21956256), (355, 16467192), (356, 10978128), (357, 5489064), (358, 13428360),
    (359, 7939296), (360, 4900464), (362, 5004292), (363, 2747531), (364, 490770), (365, 245385),
    (366, 2665736), (367, 408975), (368, 327180), (370, 3792480), (371, 2073360), (372, 354240),
    (373, 177120), (374, 1996608), (375, 277488), (376, 200736), (378, 4758784), (379, 2556512),
    (380, 354240), (381, 177120), (382, 2479760), (383, 277488), (384, 200736), (386, 15902080),
    (387, 11674656), (388, 7447232), (389, 3219808), (390, 10936616), (391, 6709192), (392, 5971152),
    (393, 6945352), (396, 7835112), (397, 7079000), (398, 8412728), (399, 7681672), (400, 8164824),
    (401, 1080864), (402, 1080864), (403, 1080864)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node13_checked : check (⟨[(224, -1)], -21⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 21⟩ :: rows) node13 = true :=
  by decide +kernel

private def node3 : Refutation 314 :=
  .split 224 20 node4 node13

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node3_checked : check (⟨[(255, 1)], 0⟩ :: ⟨[(224, 1)], 21⟩ :: rows) node3 = true :=
  Bool.and_eq_true_iff.mpr ⟨node4_checked, node13_checked⟩

private def node14 : Refutation 314 :=
  (.combination [
    (0, 12), (2, 2), (3, 1), (78, 2), (79, 1), (163, 9),
    (168, 21), (169, 2), (170, 2), (171, 1), (176, 21), (177, 2),
    (178, 2), (179, 1), (184, 1), (185, 21), (186, 2), (187, 2),
    (188, 1), (193, 21), (194, 2), (195, 2), (196, 1), (199, 1),
    (202, 21), (203, 2), (204, 2), (205, 1), (206, 6), (208, 1),
    (215, 6), (216, 1), (221, 1), (223, 1), (229, 1), (331, 2),
    (332, 1), (334, 1), (346, 2), (347, 1), (350, 1), (361, 2),
    (362, 1), (365, 1), (377, 2), (378, 1), (381, 1), (385, 2),
    (386, 1), (389, 1), (395, 1), (398, 1)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node14_checked : check (⟨[(255, -1)], -1⟩ :: ⟨[(224, 1)], 21⟩ :: rows) node14 = true :=
  by decide +kernel

private def node2 : Refutation 314 :=
  .split 255 0 node3 node14

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node2_checked : check (⟨[(224, 1)], 21⟩ :: rows) node2 = true :=
  Bool.and_eq_true_iff.mpr ⟨node3_checked, node14_checked⟩

private def node15 : Refutation 314 :=
  (.combination [
    (0, 172720), (1, 281248), (2, 78576), (3, 26192), (4, 26192), (5, 26192),
    (6, 26192), (7, 52384), (8, 52384), (9, 26192), (10, 26192), (11, 3952),
    (12, 52384), (13, 52384), (14, 26192), (15, 26192), (16, 3952), (17, 52384),
    (18, 52384), (19, 22240), (20, 22240), (21, 48432), (23, 48432), (26, 52384),
    (29, 52384), (32, 52384), (37, 3952), (38, 52384), (41, 52384), (45, 52384),
    (49, 52384), (53, 52384), (54, 3952), (55, 26192), (56, 26192), (60, 26192),
    (61, 26192), (64, 26192), (65, 26192), (68, 26192), (71, 26192), (77, 214528),
    (78, 104768), (82, 624), (84, 624), (91, 12900), (92, 1524), (97, 12900),
    (98, 1524), (103, 12900), (104, 1524), (111, 12276), (114, 12276), (117, 12276),
    (120, 12276), (122, 12276), (125, 12276), (127, 624), (128, 624), (129, 12900),
    (130, 12900), (131, 1248), (132, 900), (133, 900), (135, 900), (136, 900),
    (138, 900), (139, 900), (142, 624), (143, 624), (145, 1524), (146, 1524),
    (147, 1248), (150, 1524), (151, 12900), (154, 1524), (155, 12900), (158, 1524),
    (159, 12900), (161, 1248), (162, 959136), (163, 111632), (164, 45520), (165, 111632),
    (166, 111632), (167, 2252544), (168, 214528), (169, 214528), (170, 107264), (171, 2265588),
    (172, 281248), (173, 251356), (174, 80840), (175, 2381688), (176, 281248), (177, 251356),
    (178, 90515), (179, 1425768), (180, 190208), (181, 160316), (182, 44995), (183, 86272),
    (184, 2527236), (185, 281248), (186, 262732), (187, 103592), (188, 1357512), (189, 190208),
    (190, 126188), (191, 36463), (192, 2313432), (193, 281248), (194, 217228), (195, 81983),
    (196, 40752), (197, 104768), (198, 104768), (199, 59248), (201, 2324208), (202, 359824),
    (203, 214528), (208, 102960), (209, 17160), (210, 74064), (211, 119568), (212, 32272),
    (213, 14322), (214, 100218), (215, 19090), (216, 117282), (217, 100218), (218, 36250),
    (222, 45520), (228, 45520), (236, 3225), (237, 3225), (240, 23133), (241, 23133),
    (242, 103520), (243, 39712), (245, 45936), (247, 22968), (249, 27368), (250, 50120),
    (252, 1248), (253, 48977), (254, 40445), (255, 1248), (257, 26009), (258, 733),
    (269, 1248), (270, 20368), (271, 20368), (275, 45504), (276, 52384), (277, 52384),
    (278, 52384), (280, 3952), (281, 3952), (309, 11652), (310, 11652), (311, 12900),
    (312, 11652), (313, 11652), (314, 12900), (315, 11652), (316, 11652), (319, 276),
    (320, 276), (321, 1524), (322, 276), (323, 276), (324, 1524), (325, 276),
    (326, 276), (330, 214528), (331, 107264), (333, 107264), (337, 520384), (338, 349868),
    (339, 179352), (340, 89676), (341, 319976), (342, 149460), (343, 119568), (345, 462334),
    (346, 301493), (347, 140652), (348, 70326), (349, 274826), (350, 113985), (351, 87318),
    (352, 371294), (353, 255973), (354, 140652), (355, 70326), (356, 229306), (357, 113985),
    (358, 87318), (360, 429376), (361, 270236), (362, 111096), (363, 55548), (364, 251720),
    (365, 92580), (366, 74064), (368, 285974), (369, 196249), (370, 106524), (371, 53262),
    (372, 155362), (373, 65637), (374, 24750), (376, 377014), (377, 241769), (378, 106524),
    (379, 53262), (380, 200882), (381, 65637), (382, 24750), (384, 818176), (385, 603648),
    (386, 389120), (387, 174592), (388, 561872), (389, 347344), (390, 305568), (391, 359824),
    (394, 251312), (395, 205792), (396, 255056), (397, 255056), (398, 209536), (399, 26280),
    (400, 26280), (401, 26280)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node15_checked : check (⟨[(224, -1)], -22⟩ :: rows) node15 = true :=
  by decide +kernel

private def certificate : Refutation 314 :=
  .split 224 21 node2 node15

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem checked : check (rows) certificate = true :=
  Bool.and_eq_true_iff.mpr ⟨node2_checked, node15_checked⟩

private theorem no_profile (x : Fin 314 → ℤ) (h : ∀ r ∈ rows, lhs x r ≤ r.rhs) : False :=
  false_of_checked x rows certificate checked h

open D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
open Q9DisconnectedRowCatalogue

def layout : Bool → Finset Q9MonochromaticProfiles.Mask
  | false => {0, 1, 2}
  | true => {7, 11, 12, 13, 14}

private def exposures : List (Bool × Q9MonochromaticProfiles.Mask) := [(false, 0), (false, 1), (false, 2), (true, 7), (true, 11), (true, 12), (true, 13), (true, 14)]

private def columns : Vector Q9ProfileRows.Variable 314 :=
  ⟨profileColumns layout exposures, by decide +kernel⟩

private def specs : List Spec := [
  .chosenSum false true,
  .oppositeSum false true,
  .edgeSum false 2 true,
  .edgeSum false 3 true,
  .chosenDegree false 0 false,
  .oppositeDegree false 0 true,
  .edgeTarget false 0 2,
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
  .chosenDegree false 3 false,
  .oppositeDegree false 3 true,
  .edgeTarget false 3 2,
  .edgeSource false 3 3,
  .edgeTarget false 3 3,
  .chosenDegree false 4 true,
  .oppositeDegree false 4 false,
  .edgeTarget false 4 3,
  .chosenDegree false 5 true,
  .oppositeDegree false 5 false,
  .edgeTarget false 5 3,
  .chosenDegree false 6 true,
  .oppositeDegree false 6 false,
  .edgeTarget false 6 3,
  .chosenDegree false 7 true,
  .oppositeDegree false 7 false,
  .edgeSource false 7 0,
  .edgeSource false 7 1,
  .edgeSource false 7 2,
  .edgeSource false 7 3,
  .chosenDegree false 8 false,
  .oppositeDegree false 8 true,
  .edgeTarget false 8 2,
  .edgeSource false 8 3,
  .chosenDegree false 9 false,
  .oppositeDegree false 9 true,
  .edgeTarget false 9 2,
  .edgeSource false 9 3,
  .chosenDegree false 10 false,
  .oppositeDegree false 10 true,
  .edgeTarget false 10 2,
  .edgeSource false 10 3,
  .chosenDegree false 11 false,
  .oppositeDegree false 11 true,
  .edgeSource false 11 2,
  .edgeSource false 11 3,
  .chosenDegree false 12 true,
  .oppositeDegree false 12 false,
  .edgeSource false 12 0,
  .edgeSource false 12 2,
  .edgeSource false 12 3,
  .chosenDegree false 13 true,
  .oppositeDegree false 13 false,
  .edgeSource false 13 2,
  .edgeSource false 13 3,
  .chosenDegree false 14 true,
  .oppositeDegree false 14 false,
  .edgeSource false 14 2,
  .edgeSource false 14 3,
  .chosenDegree false 15 true,
  .chosenDegree false 15 false,
  .oppositeDegree false 15 true,
  .oppositeDegree false 15 false,
  .edgeTarget false 15 0,
  .edgeTarget false 15 1,
  .edgeSource false 15 2,
  .edgeTarget false 15 2,
  .edgeTarget false 15 3,
  .chosenSum true true,
  .oppositeSum true true,
  .freeSum true true,
  .edgeSum true 1 true,
  .edgeSum true 1 false,
  .edgeSum true 2 true,
  .edgeSum true 2 false,
  .edgeSum true 3 true,
  .chosenDegree true 0 true,
  .chosenDegree true 0 false,
  .oppositeDegree true 0 true,
  .oppositeDegree true 0 false,
  .edgeSource true 0 0,
  .edgeSource true 0 1,
  .edgeSource true 0 2,
  .edgeSource true 0 3,
  .chosenDegree true 1 true,
  .oppositeDegree true 1 true,
  .oppositeDegree true 1 false,
  .edgeSource true 1 1,
  .edgeSource true 1 2,
  .edgeSource true 1 3,
  .chosenDegree true 2 true,
  .oppositeDegree true 2 true,
  .oppositeDegree true 2 false,
  .edgeSource true 2 0,
  .edgeSource true 2 2,
  .edgeSource true 2 3,
  .chosenDegree true 3 true,
  .chosenDegree true 3 false,
  .oppositeDegree true 3 true,
  .oppositeDegree true 3 false,
  .edgeTarget true 3 0,
  .edgeTarget true 3 1,
  .chosenDegree true 4 true,
  .chosenDegree true 4 false,
  .oppositeDegree true 4 true,
  .oppositeDegree true 4 false,
  .edgeSource true 4 1,
  .edgeTarget true 4 2,
  .chosenDegree true 5 true,
  .chosenDegree true 5 false,
  .oppositeDegree true 5 true,
  .oppositeDegree true 5 false,
  .edgeTarget true 5 2,
  .chosenDegree true 6 true,
  .chosenDegree true 6 false,
  .oppositeDegree true 6 true,
  .oppositeDegree true 6 false,
  .edgeTarget true 6 2,
  .chosenDegree true 7 false,
  .oppositeDegree true 7 true,
  .edgeTarget true 7 0,
  .edgeTarget true 7 1,
  .edgeTarget true 7 2,
  .chosenDegree true 8 true,
  .oppositeDegree true 8 false,
  .edgeTarget true 8 3,
  .chosenDegree true 9 true,
  .oppositeDegree true 9 false,
  .edgeTarget true 9 3,
  .chosenDegree true 10 true,
  .oppositeDegree true 10 false,
  .edgeTarget true 10 3,
  .chosenDegree true 11 true,
  .chosenDegree true 11 false,
  .oppositeDegree true 11 true,
  .oppositeDegree true 11 false,
  .edgeTarget true 11 0,
  .edgeTarget true 11 1,
  .edgeTarget true 11 3,
  .chosenDegree true 12 false,
  .oppositeDegree true 12 true,
  .edgeTarget true 12 2,
  .edgeTarget true 12 3,
  .chosenDegree true 13 false,
  .oppositeDegree true 13 true,
  .edgeTarget true 13 2,
  .edgeTarget true 13 3,
  .chosenDegree true 14 false,
  .oppositeDegree true 14 true,
  .edgeTarget true 14 2,
  .edgeTarget true 14 3,
  .chosenDegree true 15 false,
  .oppositeDegree true 15 true,
  .directionSum true,
  .totalCap 0,
  .exposedJoint false 0,
  .totalCap 1,
  .totalCap 2,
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
  .mixedOneHot 6 false,
  .mixedChosen false 6 false,
  .mixedChosen true 6 false,
  .mixedOpposite 6,
  .totalCap 7,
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
  .totalCap 12,
  .totalCap 13,
  .totalCap 14,
  .exposedJoint true 14,
  .mixedOneHot 15 false,
  .mixedChosen false 15 false,
  .mixedChosen true 15 false,
  .mixedOpposite 15,
  .exposureLink true 7 1,
  .exposureLink true 7 0,
  .exposureCap true 7,
  .exposureLink true 11 1,
  .exposureCap true 11,
  .exposureLink true 12 2,
  .exposureLink true 12 3,
  .exposureCap true 12,
  .exposureLink true 13 2,
  .exposureLink true 13 3,
  .exposureCap true 13,
  .exposureLink true 14 2,
  .exposureLink true 14 3,
  .exposureCap true 14,
  .midpointBank 1 7 3 1 2,
  .midpointJoint 0 12 4 2 3,
  .midpointJoint 1 7 3 1 2,
  .midpointJoint 1 11 9 3 1,
  .midpointJoint 1 13 9 3 2,
  .midpointJoint 1 13 5 2 3,
  .midpointJoint 2 7 3 0 2,
  .midpointJoint 2 11 10 3 0,
  .midpointJoint 2 14 10 3 2,
  .midpointJoint 2 14 6 2 3,
  .crossOpposite false 0 3,
  .crossOpposite false 1 1,
  .crossOpposite false 1 3,
  .crossOpposite false 2 0,
  .crossOpposite false 2 3,
  .receiver false 4,
  .mixedFiveOpposite false 4,
  .receiver false 5,
  .receiver false 6,
  .mixedFree false 8,
  .mixedFiveOpposite false 8,
  .receiver false 9,
  .receiver false 10,
  .receiver false 15,
  .crossOpposite true 7 0,
  .crossOpposite true 7 1,
  .crossOpposite true 7 2,
  .edgeOverlap true 7 3,
  .crossOpposite true 11 0,
  .edgeOverlap true 11 2,
  .crossOpposite true 12 2,
  .crossOpposite true 12 3,
  .edgeOverlap true 13 0,
  .edgeOverlap true 13 1,
  .crossOpposite true 13 2,
  .crossOpposite true 13 3,
  .edgeOverlap true 14 0,
  .edgeOverlap true 14 1,
  .crossOpposite true 14 2,
  .crossOpposite true 14 3,
  .mixedFree true 3,
  .mixedFree true 4,
  .mixedFree true 5,
  .mixedFiveOpposite true 5,
  .mixedFree true 6,
  .mixedFiveOpposite true 6,
  .mixedFree true 8,
  .mixedFree true 9,
  .mixedFiveOpposite true 9,
  .mixedFree true 10,
  .mixedFiveOpposite true 15,
  .exposedForeign true 7 0,
  .exposedForeign true 11 0,
  .exposedForeign true 13 1,
  .exposedForeign true 14 0,
  .chosenLowerMixed true 4,
  .chosenLowerMixed true 8,
  .nonneg (.opposite true 0),
  .nonneg (.opposite true 1),
  .nonneg (.opposite true 2),
  .nonneg (.free false 12),
  .nonneg (.edge false 3 0),
  .nonneg (.edge false 3 1),
  .nonneg (.edge false 4 3),
  .nonneg (.edge false 5 0),
  .nonneg (.edge false 5 1),
  .nonneg (.edge false 5 3),
  .nonneg (.edge false 6 0),
  .nonneg (.edge false 6 1),
  .nonneg (.edge false 6 3),
  .nonneg (.edge false 7 3),
  .nonneg (.edge false 13 0),
  .nonneg (.edge false 13 1),
  .nonneg (.edge false 14 0),
  .nonneg (.edge false 14 1),
  .nonneg (.edge true 0 0),
  .nonneg (.edge true 0 1),
  .nonneg (.edge true 0 2),
  .nonneg (.edge true 1 0),
  .nonneg (.edge true 1 1),
  .nonneg (.edge true 1 2),
  .nonneg (.edge true 2 0),
  .nonneg (.edge true 2 1),
  .nonneg (.edge true 2 2),
  .nonneg (.edge true 3 0),
  .nonneg (.edge true 3 1),
  .nonneg (.edge true 3 2),
  .nonneg (.edge true 3 3),
  .nonneg (.edge true 4 0),
  .nonneg (.edge true 4 1),
  .nonneg (.edge true 4 2),
  .nonneg (.edge true 4 3),
  .nonneg (.edge true 5 1),
  .nonneg (.edge true 5 2),
  .nonneg (.edge true 5 3),
  .nonneg (.edge true 6 0),
  .nonneg (.edge true 6 2),
  .nonneg (.edge true 6 3),
  .nonneg (.edge true 8 0),
  .nonneg (.edge true 8 1),
  .nonneg (.edge true 8 2),
  .nonneg (.edge true 8 3),
  .nonneg (.edge true 9 1),
  .nonneg (.edge true 9 2),
  .nonneg (.edge true 9 3),
  .nonneg (.edge true 10 0),
  .nonneg (.edge true 10 2),
  .nonneg (.edge true 10 3),
  .nonneg (.edge true 12 0),
  .nonneg (.edge true 12 1),
  .nonneg (.edge true 15 2),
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
  .nonneg (.mix 5 1 1),
  .nonneg (.mix 5 1 2),
  .nonneg (.mix 5 1 3),
  .nonneg (.mix 5 1 4),
  .nonneg (.mix 5 2 1),
  .nonneg (.mix 5 2 2),
  .nonneg (.mix 5 3 1),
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
  .nonneg (.mix 15 1 1),
  .nonneg (.mix 15 1 2),
  .nonneg (.mix 15 1 3),
  .nonneg (.mix 15 1 4),
  .nonneg (.mix 15 2 1),
  .nonneg (.mix 15 2 2),
  .nonneg (.mix 15 3 1),
  .nonneg (.mix 15 4 1),
  .nonneg (.mix 15 5 1),
  .chosenUpperMixed false 4,
  .chosenZero false 7,
  .chosenZero false 11,
  .chosenZero false 12,
  .chosenZero false 13,
  .chosenZero false 14,
  .chosenZero true 0,
  .chosenZero true 1,
  .chosenZero true 2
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

end Q9DisconnectedEightReplay52
