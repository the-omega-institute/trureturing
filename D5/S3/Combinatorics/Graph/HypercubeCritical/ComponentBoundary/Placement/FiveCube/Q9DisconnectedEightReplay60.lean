/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9DisconnectedEightReplay60
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact integer refutation for a disconnected eight-pure representative. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9IntegerProfileReplay
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9DisconnectedRowCatalogue

-- Generated from disconnected-exact.jsonl line 60 by generate.py.
-- Pure false masks [0, 3, 5] and pure true masks [6, 9, 10, 12, 15].
-- Row comments name the source and its explicit colour, mask and axis arguments.
-- Lean checks the annotations against the exact sparse rows and layout.

/-! Verified row and integer certificates for a transverse orbit representative. -/

set_option autoImplicit false

namespace Q9DisconnectedEightReplay60
open D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9IntegerProfileReplay

private def rows : List (Row 314) := [
  -- 0 matrix[0] lower · Q9ProfileRows.chosen_sum(false) [equality, right ≤ left]
  ⟨[(0, -1), (1, -1), (2, -1), (3, -1), (4, -1), (5, -1), (6, -1), (7, -1), (8, -1), (9, -1), (10, -1), (11, -1), (12, -1), (13, -1), (14, -1), (15, -1), (224, 3)], 0⟩,
  -- 1 matrix[1] lower · Q9ProfileRows.opposite_sum(false) [equality, right ≤ left]
  ⟨[(32, -1), (33, -1), (34, -1), (35, -1), (36, -1), (37, -1), (38, -1), (39, -1), (40, -1), (41, -1), (42, -1), (43, -1), (44, -1), (45, -1), (46, -1), (47, -1), (224, 3)], 0⟩,
  -- 2 matrix[3] lower · Q9ProfileRows.edge_sum(false, 0) [equality, right ≤ left]
  ⟨[(96, -1), (100, -1), (104, -1), (108, -1), (112, -1), (116, -1), (120, -1), (124, -1), (128, -1), (132, -1), (136, -1), (140, -1), (144, -1), (148, -1), (152, -1), (156, -1), (224, 1)], 0⟩,
  -- 3 matrix[4] lower · Q9ProfileRows.edge_sum(false, 1) [equality, right ≤ left]
  ⟨[(97, -1), (101, -1), (105, -1), (109, -1), (113, -1), (117, -1), (121, -1), (125, -1), (129, -1), (133, -1), (137, -1), (141, -1), (145, -1), (149, -1), (153, -1), (157, -1), (224, 1)], 0⟩,
  -- 4 matrix[5] lower · Q9ProfileRows.edge_sum(false, 2) [equality, right ≤ left]
  ⟨[(98, -1), (102, -1), (106, -1), (110, -1), (114, -1), (118, -1), (122, -1), (126, -1), (130, -1), (134, -1), (138, -1), (142, -1), (146, -1), (150, -1), (154, -1), (158, -1), (224, 1)], 0⟩,
  -- 5 matrix[6] lower · Q9ProfileRows.edge_sum(false, 3) [equality, right ≤ left]
  ⟨[(99, -1), (103, -1), (107, -1), (111, -1), (115, -1), (119, -1), (123, -1), (127, -1), (131, -1), (135, -1), (139, -1), (143, -1), (147, -1), (151, -1), (155, -1), (159, -1), (224, 1)], 0⟩,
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
  -- 15 matrix[44] upper · Q9ProfileRows.opposite_degree(false, 2) [equality, left ≤ right]
  ⟨[(34, 3), (66, -1), (97, -1), (108, -1), (122, -1), (139, -1)], 0⟩,
  -- 16 matrix[58] upper · Q9ProfileRows.edge_target(false, 2, 3)
  ⟨[(42, -1), (107, 1)], 0⟩,
  -- 17 matrix[61] upper · Q9ProfileRows.chosen_degree(false, 3) [equality, left ≤ right]
  ⟨[(3, 3), (67, -1), (108, -1), (109, -1), (110, -1), (111, -1)], 0⟩,
  -- 18 matrix[62] lower · Q9ProfileRows.opposite_degree(false, 3) [equality, right ≤ left]
  ⟨[(35, -3), (67, 1), (101, 1), (104, 1), (126, 1), (143, 1)], 0⟩,
  -- 19 matrix[64] upper · Q9ProfileRows.edge_target(false, 3, 0)
  ⟨[(34, -1), (108, 1)], 0⟩,
  -- 20 matrix[68] upper · Q9ProfileRows.edge_target(false, 3, 1)
  ⟨[(33, -1), (109, 1)], 0⟩,
  -- 21 matrix[72] upper · Q9ProfileRows.edge_target(false, 3, 2)
  ⟨[(39, -1), (110, 1)], 0⟩,
  -- 22 matrix[76] upper · Q9ProfileRows.edge_target(false, 3, 3)
  ⟨[(43, -1), (111, 1)], 0⟩,
  -- 23 matrix[94] upper · Q9ProfileRows.edge_target(false, 4, 3)
  ⟨[(44, -1), (115, 1)], 0⟩,
  -- 24 matrix[97] upper · Q9ProfileRows.chosen_degree(false, 5) [equality, left ≤ right]
  ⟨[(5, 3), (69, -1), (116, -1), (117, -1), (118, -1), (119, -1)], 0⟩,
  -- 25 matrix[98] lower · Q9ProfileRows.opposite_degree(false, 5) [equality, right ≤ left]
  ⟨[(37, -3), (69, 1), (102, 1), (112, 1), (125, 1), (151, 1)], 0⟩,
  -- 26 matrix[100] upper · Q9ProfileRows.edge_target(false, 5, 0)
  ⟨[(36, -1), (116, 1)], 0⟩,
  -- 27 matrix[104] upper · Q9ProfileRows.edge_target(false, 5, 1)
  ⟨[(39, -1), (117, 1)], 0⟩,
  -- 28 matrix[108] upper · Q9ProfileRows.edge_target(false, 5, 2)
  ⟨[(33, -1), (118, 1)], 0⟩,
  -- 29 matrix[112] upper · Q9ProfileRows.edge_target(false, 5, 3)
  ⟨[(45, -1), (119, 1)], 0⟩,
  -- 30 matrix[115] lower · Q9ProfileRows.chosen_degree(false, 6) [equality, right ≤ left]
  ⟨[(6, -3), (70, 1), (120, 1), (121, 1), (122, 1), (123, 1)], 0⟩,
  -- 31 matrix[116] lower · Q9ProfileRows.opposite_degree(false, 6) [equality, right ≤ left]
  ⟨[(38, -3), (70, 1), (106, 1), (113, 1), (124, 1), (155, 1)], 0⟩,
  -- 32 matrix[125] upper · Q9ProfileRows.edge_source(false, 6, 2)
  ⟨[(6, -1), (122, 1)], 0⟩,
  -- 33 matrix[129] upper · Q9ProfileRows.edge_source(false, 6, 3)
  ⟨[(6, -1), (123, 1)], 0⟩,
  -- 34 matrix[148] upper · Q9ProfileRows.edge_target(false, 7, 3)
  ⟨[(47, -1), (127, 1)], 0⟩,
  -- 35 matrix[151] lower · Q9ProfileRows.chosen_degree(false, 8) [equality, right ≤ left]
  ⟨[(8, -3), (72, 1), (128, 1), (129, 1), (130, 1), (131, 1)], 0⟩,
  -- 36 matrix[152] upper · Q9ProfileRows.opposite_degree(false, 8) [equality, left ≤ right]
  ⟨[(40, 3), (72, -1), (99, -1), (132, -1), (137, -1), (146, -1)], 0⟩,
  -- 37 matrix[165] upper · Q9ProfileRows.edge_source(false, 8, 3)
  ⟨[(8, -1), (131, 1)], 0⟩,
  -- 38 matrix[169] lower · Q9ProfileRows.chosen_degree(false, 9) [equality, right ≤ left]
  ⟨[(9, -3), (73, 1), (132, 1), (133, 1), (134, 1), (135, 1)], 0⟩,
  -- 39 matrix[170] upper · Q9ProfileRows.opposite_degree(false, 9) [equality, left ≤ right]
  ⟨[(41, 3), (73, -1), (103, -1), (128, -1), (141, -1), (150, -1)], 0⟩,
  -- 40 matrix[171] upper · Q9ProfileRows.edge_source(false, 9, 0)
  ⟨[(9, -1), (132, 1)], 0⟩,
  -- 41 matrix[175] upper · Q9ProfileRows.edge_source(false, 9, 1)
  ⟨[(9, -1), (133, 1)], 0⟩,
  -- 42 matrix[179] upper · Q9ProfileRows.edge_source(false, 9, 2)
  ⟨[(9, -1), (134, 1)], 0⟩,
  -- 43 matrix[187] lower · Q9ProfileRows.chosen_degree(false, 10) [equality, right ≤ left]
  ⟨[(10, -3), (74, 1), (136, 1), (137, 1), (138, 1), (139, 1)], 0⟩,
  -- 44 matrix[188] upper · Q9ProfileRows.opposite_degree(false, 10) [equality, left ≤ right]
  ⟨[(42, 3), (74, -1), (107, -1), (129, -1), (140, -1), (154, -1)], 0⟩,
  -- 45 matrix[189] upper · Q9ProfileRows.edge_source(false, 10, 0)
  ⟨[(10, -1), (136, 1)], 0⟩,
  -- 46 matrix[193] upper · Q9ProfileRows.edge_source(false, 10, 1)
  ⟨[(10, -1), (137, 1)], 0⟩,
  -- 47 matrix[197] upper · Q9ProfileRows.edge_source(false, 10, 2)
  ⟨[(10, -1), (138, 1)], 0⟩,
  -- 48 matrix[201] upper · Q9ProfileRows.edge_source(false, 10, 3)
  ⟨[(10, -1), (139, 1)], 0⟩,
  -- 49 matrix[205] lower · Q9ProfileRows.chosen_degree(false, 11) [equality, right ≤ left]
  ⟨[(11, -3), (75, 1), (140, 1), (141, 1), (142, 1), (143, 1)], 0⟩,
  -- 50 matrix[206] upper · Q9ProfileRows.opposite_degree(false, 11) [equality, left ≤ right]
  ⟨[(43, 3), (75, -1), (111, -1), (133, -1), (136, -1), (158, -1)], 0⟩,
  -- 51 matrix[219] upper · Q9ProfileRows.edge_source(false, 11, 3)
  ⟨[(11, -1), (143, 1)], 0⟩,
  -- 52 matrix[223] lower · Q9ProfileRows.chosen_degree(false, 12) [equality, right ≤ left]
  ⟨[(12, -3), (76, 1), (144, 1), (145, 1), (146, 1), (147, 1)], 0⟩,
  -- 53 matrix[224] upper · Q9ProfileRows.opposite_degree(false, 12) [equality, left ≤ right]
  ⟨[(44, 3), (76, -1), (115, -1), (130, -1), (148, -1), (153, -1)], 0⟩,
  -- 54 matrix[225] upper · Q9ProfileRows.edge_source(false, 12, 0)
  ⟨[(12, -1), (144, 1)], 0⟩,
  -- 55 matrix[229] upper · Q9ProfileRows.edge_source(false, 12, 1)
  ⟨[(12, -1), (145, 1)], 0⟩,
  -- 56 matrix[233] upper · Q9ProfileRows.edge_source(false, 12, 2)
  ⟨[(12, -1), (146, 1)], 0⟩,
  -- 57 matrix[237] upper · Q9ProfileRows.edge_source(false, 12, 3)
  ⟨[(12, -1), (147, 1)], 0⟩,
  -- 58 matrix[241] lower · Q9ProfileRows.chosen_degree(false, 13) [equality, right ≤ left]
  ⟨[(13, -3), (77, 1), (148, 1), (149, 1), (150, 1), (151, 1)], 0⟩,
  -- 59 matrix[242] upper · Q9ProfileRows.opposite_degree(false, 13) [equality, left ≤ right]
  ⟨[(45, 3), (77, -1), (119, -1), (134, -1), (144, -1), (157, -1)], 0⟩,
  -- 60 matrix[255] upper · Q9ProfileRows.edge_source(false, 13, 3)
  ⟨[(13, -1), (151, 1)], 0⟩,
  -- 61 matrix[259] lower · Q9ProfileRows.chosen_degree(false, 14) [equality, right ≤ left]
  ⟨[(14, -3), (78, 1), (152, 1), (153, 1), (154, 1), (155, 1)], 0⟩,
  -- 62 matrix[259] upper · Q9ProfileRows.chosen_degree(false, 14) [equality, left ≤ right]
  ⟨[(14, 3), (78, -1), (152, -1), (153, -1), (154, -1), (155, -1)], 0⟩,
  -- 63 matrix[260] lower · Q9ProfileRows.opposite_degree(false, 14) [equality, right ≤ left]
  ⟨[(46, -3), (78, 1), (123, 1), (138, 1), (145, 1), (156, 1)], 0⟩,
  -- 64 matrix[260] upper · Q9ProfileRows.opposite_degree(false, 14) [equality, left ≤ right]
  ⟨[(46, 3), (78, -1), (123, -1), (138, -1), (145, -1), (156, -1)], 0⟩,
  -- 65 matrix[262] upper · Q9ProfileRows.edge_target(false, 14, 0)
  ⟨[(47, -1), (152, 1)], 0⟩,
  -- 66 matrix[266] upper · Q9ProfileRows.edge_target(false, 14, 1)
  ⟨[(44, -1), (153, 1)], 0⟩,
  -- 67 matrix[270] upper · Q9ProfileRows.edge_target(false, 14, 2)
  ⟨[(42, -1), (154, 1)], 0⟩,
  -- 68 matrix[273] upper · Q9ProfileRows.edge_source(false, 14, 3)
  ⟨[(14, -1), (155, 1)], 0⟩,
  -- 69 matrix[274] upper · Q9ProfileRows.edge_target(false, 14, 3)
  ⟨[(38, -1), (155, 1)], 0⟩,
  -- 70 matrix[277] lower · Q9ProfileRows.chosen_degree(false, 15) [equality, right ≤ left]
  ⟨[(15, -3), (79, 1), (156, 1), (157, 1), (158, 1), (159, 1)], 0⟩,
  -- 71 matrix[278] upper · Q9ProfileRows.opposite_degree(false, 15) [equality, left ≤ right]
  ⟨[(47, 3), (79, -1), (127, -1), (142, -1), (149, -1), (152, -1)], 0⟩,
  -- 72 matrix[279] upper · Q9ProfileRows.edge_source(false, 15, 0)
  ⟨[(15, -1), (156, 1)], 0⟩,
  -- 73 matrix[283] upper · Q9ProfileRows.edge_source(false, 15, 1)
  ⟨[(15, -1), (157, 1)], 0⟩,
  -- 74 matrix[287] upper · Q9ProfileRows.edge_source(false, 15, 2)
  ⟨[(15, -1), (158, 1)], 0⟩,
  -- 75 matrix[291] upper · Q9ProfileRows.edge_source(false, 15, 3)
  ⟨[(15, -1), (159, 1)], 0⟩,
  -- 76 matrix[295] lower · Q9ProfileRows.chosen_sum(true) [equality, right ≤ left]
  ⟨[(16, -1), (17, -1), (18, -1), (19, -1), (20, -1), (21, -1), (22, -1), (23, -1), (24, -1), (25, -1), (26, -1), (27, -1), (28, -1), (29, -1), (30, -1), (31, -1), (225, 3)], 0⟩,
  -- 77 matrix[296] lower · Q9ProfileRows.opposite_sum(true) [equality, right ≤ left]
  ⟨[(48, -1), (49, -1), (50, -1), (51, -1), (52, -1), (53, -1), (54, -1), (55, -1), (56, -1), (57, -1), (58, -1), (59, -1), (60, -1), (61, -1), (62, -1), (63, -1), (225, 3)], 0⟩,
  -- 78 matrix[297] lower · Q9ProfileRows.free_sum(true) [equality, right ≤ left]
  ⟨[(80, -1), (81, -1), (82, -1), (83, -1), (84, -1), (85, -1), (86, -1), (87, -1), (88, -1), (89, -1), (90, -1), (91, -1), (92, -1), (93, -1), (94, -1), (95, -1), (225, 5)], 0⟩,
  -- 79 matrix[301] upper · Q9ProfileRows.edge_sum(true, 3) [equality, left ≤ right]
  ⟨[(163, 1), (167, 1), (171, 1), (175, 1), (179, 1), (183, 1), (187, 1), (191, 1), (195, 1), (199, 1), (203, 1), (207, 1), (211, 1), (215, 1), (219, 1), (223, 1), (225, -1)], 0⟩,
  -- 80 matrix[302] lower · Q9ProfileRows.chosen_degree(true, 0) [equality, right ≤ left]
  ⟨[(16, -3), (80, 1), (160, 1), (161, 1), (162, 1), (163, 1)], 0⟩,
  -- 81 matrix[303] upper · Q9ProfileRows.opposite_degree(true, 0) [equality, left ≤ right]
  ⟨[(48, 3), (80, -1), (164, -1), (169, -1), (178, -1), (195, -1)], 0⟩,
  -- 82 matrix[304] upper · Q9ProfileRows.edge_source(true, 0, 0)
  ⟨[(16, -1), (160, 1)], 0⟩,
  -- 83 matrix[308] upper · Q9ProfileRows.edge_source(true, 0, 1)
  ⟨[(16, -1), (161, 1)], 0⟩,
  -- 84 matrix[312] upper · Q9ProfileRows.edge_source(true, 0, 2)
  ⟨[(16, -1), (162, 1)], 0⟩,
  -- 85 matrix[320] lower · Q9ProfileRows.chosen_degree(true, 1) [equality, right ≤ left]
  ⟨[(17, -3), (81, 1), (164, 1), (165, 1), (166, 1), (167, 1)], 0⟩,
  -- 86 matrix[320] upper · Q9ProfileRows.chosen_degree(true, 1) [equality, left ≤ right]
  ⟨[(17, 3), (81, -1), (164, -1), (165, -1), (166, -1), (167, -1)], 0⟩,
  -- 87 matrix[321] upper · Q9ProfileRows.opposite_degree(true, 1) [equality, left ≤ right]
  ⟨[(49, 3), (81, -1), (160, -1), (173, -1), (182, -1), (199, -1)], 0⟩,
  -- 88 matrix[323] upper · Q9ProfileRows.edge_target(true, 1, 0)
  ⟨[(48, -1), (164, 1)], 0⟩,
  -- 89 matrix[327] upper · Q9ProfileRows.edge_target(true, 1, 1)
  ⟨[(51, -1), (165, 1)], 0⟩,
  -- 90 matrix[331] upper · Q9ProfileRows.edge_target(true, 1, 2)
  ⟨[(53, -1), (166, 1)], 0⟩,
  -- 91 matrix[338] lower · Q9ProfileRows.chosen_degree(true, 2) [equality, right ≤ left]
  ⟨[(18, -3), (82, 1), (168, 1), (169, 1), (170, 1), (171, 1)], 0⟩,
  -- 92 matrix[338] upper · Q9ProfileRows.chosen_degree(true, 2) [equality, left ≤ right]
  ⟨[(18, 3), (82, -1), (168, -1), (169, -1), (170, -1), (171, -1)], 0⟩,
  -- 93 matrix[339] upper · Q9ProfileRows.opposite_degree(true, 2) [equality, left ≤ right]
  ⟨[(50, 3), (82, -1), (161, -1), (172, -1), (186, -1), (203, -1)], 0⟩,
  -- 94 matrix[341] upper · Q9ProfileRows.edge_target(true, 2, 0)
  ⟨[(51, -1), (168, 1)], 0⟩,
  -- 95 matrix[345] upper · Q9ProfileRows.edge_target(true, 2, 1)
  ⟨[(48, -1), (169, 1)], 0⟩,
  -- 96 matrix[356] lower · Q9ProfileRows.chosen_degree(true, 3) [equality, right ≤ left]
  ⟨[(19, -3), (83, 1), (172, 1), (173, 1), (174, 1), (175, 1)], 0⟩,
  -- 97 matrix[357] upper · Q9ProfileRows.opposite_degree(true, 3) [equality, left ≤ right]
  ⟨[(51, 3), (83, -1), (165, -1), (168, -1), (190, -1), (207, -1)], 0⟩,
  -- 98 matrix[358] upper · Q9ProfileRows.edge_source(true, 3, 0)
  ⟨[(19, -1), (172, 1)], 0⟩,
  -- 99 matrix[362] upper · Q9ProfileRows.edge_source(true, 3, 1)
  ⟨[(19, -1), (173, 1)], 0⟩,
  -- 100 matrix[366] upper · Q9ProfileRows.edge_source(true, 3, 2)
  ⟨[(19, -1), (174, 1)], 0⟩,
  -- 101 matrix[374] lower · Q9ProfileRows.chosen_degree(true, 4) [equality, right ≤ left]
  ⟨[(20, -3), (84, 1), (176, 1), (177, 1), (178, 1), (179, 1)], 0⟩,
  -- 102 matrix[374] upper · Q9ProfileRows.chosen_degree(true, 4) [equality, left ≤ right]
  ⟨[(20, 3), (84, -1), (176, -1), (177, -1), (178, -1), (179, -1)], 0⟩,
  -- 103 matrix[375] upper · Q9ProfileRows.opposite_degree(true, 4) [equality, left ≤ right]
  ⟨[(52, 3), (84, -1), (162, -1), (180, -1), (185, -1), (211, -1)], 0⟩,
  -- 104 matrix[377] upper · Q9ProfileRows.edge_target(true, 4, 0)
  ⟨[(53, -1), (176, 1)], 0⟩,
  -- 105 matrix[385] upper · Q9ProfileRows.edge_target(true, 4, 2)
  ⟨[(48, -1), (178, 1)], 0⟩,
  -- 106 matrix[392] lower · Q9ProfileRows.chosen_degree(true, 5) [equality, right ≤ left]
  ⟨[(21, -3), (85, 1), (180, 1), (181, 1), (182, 1), (183, 1)], 0⟩,
  -- 107 matrix[393] upper · Q9ProfileRows.opposite_degree(true, 5) [equality, left ≤ right]
  ⟨[(53, 3), (85, -1), (166, -1), (176, -1), (189, -1), (215, -1)], 0⟩,
  -- 108 matrix[394] upper · Q9ProfileRows.edge_source(true, 5, 0)
  ⟨[(21, -1), (180, 1)], 0⟩,
  -- 109 matrix[398] upper · Q9ProfileRows.edge_source(true, 5, 1)
  ⟨[(21, -1), (181, 1)], 0⟩,
  -- 110 matrix[402] upper · Q9ProfileRows.edge_source(true, 5, 2)
  ⟨[(21, -1), (182, 1)], 0⟩,
  -- 111 matrix[410] lower · Q9ProfileRows.chosen_degree(true, 6) [equality, right ≤ left]
  ⟨[(22, -3), (86, 1), (184, 1), (185, 1), (186, 1), (187, 1)], 0⟩,
  -- 112 matrix[410] upper · Q9ProfileRows.chosen_degree(true, 6) [equality, left ≤ right]
  ⟨[(22, 3), (86, -1), (184, -1), (185, -1), (186, -1), (187, -1)], 0⟩,
  -- 113 matrix[411] lower · Q9ProfileRows.opposite_degree(true, 6) [equality, right ≤ left]
  ⟨[(54, -3), (86, 1), (170, 1), (177, 1), (188, 1), (219, 1)], 0⟩,
  -- 114 matrix[413] upper · Q9ProfileRows.edge_target(true, 6, 0)
  ⟨[(55, -1), (184, 1)], 0⟩,
  -- 115 matrix[417] upper · Q9ProfileRows.edge_target(true, 6, 1)
  ⟨[(52, -1), (185, 1)], 0⟩,
  -- 116 matrix[421] upper · Q9ProfileRows.edge_target(true, 6, 2)
  ⟨[(50, -1), (186, 1)], 0⟩,
  -- 117 matrix[428] lower · Q9ProfileRows.chosen_degree(true, 7) [equality, right ≤ left]
  ⟨[(23, -3), (87, 1), (188, 1), (189, 1), (190, 1), (191, 1)], 0⟩,
  -- 118 matrix[428] upper · Q9ProfileRows.chosen_degree(true, 7) [equality, left ≤ right]
  ⟨[(23, 3), (87, -1), (188, -1), (189, -1), (190, -1), (191, -1)], 0⟩,
  -- 119 matrix[429] upper · Q9ProfileRows.opposite_degree(true, 7) [equality, left ≤ right]
  ⟨[(55, 3), (87, -1), (174, -1), (181, -1), (184, -1), (223, -1)], 0⟩,
  -- 120 matrix[435] upper · Q9ProfileRows.edge_target(true, 7, 1)
  ⟨[(53, -1), (189, 1)], 0⟩,
  -- 121 matrix[439] upper · Q9ProfileRows.edge_target(true, 7, 2)
  ⟨[(51, -1), (190, 1)], 0⟩,
  -- 122 matrix[446] upper · Q9ProfileRows.chosen_degree(true, 8) [equality, left ≤ right]
  ⟨[(24, 3), (88, -1), (192, -1), (193, -1), (194, -1), (195, -1)], 0⟩,
  -- 123 matrix[447] lower · Q9ProfileRows.opposite_degree(true, 8) [equality, right ≤ left]
  ⟨[(56, -3), (88, 1), (163, 1), (196, 1), (201, 1), (210, 1)], 0⟩,
  -- 124 matrix[464] upper · Q9ProfileRows.chosen_degree(true, 9) [equality, left ≤ right]
  ⟨[(25, 3), (89, -1), (196, -1), (197, -1), (198, -1), (199, -1)], 0⟩,
  -- 125 matrix[465] lower · Q9ProfileRows.opposite_degree(true, 9) [equality, right ≤ left]
  ⟨[(57, -3), (89, 1), (167, 1), (192, 1), (205, 1), (214, 1)], 0⟩,
  -- 126 matrix[479] upper · Q9ProfileRows.edge_target(true, 9, 3)
  ⟨[(49, -1), (199, 1)], 0⟩,
  -- 127 matrix[482] upper · Q9ProfileRows.chosen_degree(true, 10) [equality, left ≤ right]
  ⟨[(26, 3), (90, -1), (200, -1), (201, -1), (202, -1), (203, -1)], 0⟩,
  -- 128 matrix[483] lower · Q9ProfileRows.opposite_degree(true, 10) [equality, right ≤ left]
  ⟨[(58, -3), (90, 1), (171, 1), (193, 1), (204, 1), (218, 1)], 0⟩,
  -- 129 matrix[497] upper · Q9ProfileRows.edge_target(true, 10, 3)
  ⟨[(50, -1), (203, 1)], 0⟩,
  -- 130 matrix[500] upper · Q9ProfileRows.chosen_degree(true, 11) [equality, left ≤ right]
  ⟨[(27, 3), (91, -1), (204, -1), (205, -1), (206, -1), (207, -1)], 0⟩,
  -- 131 matrix[501] lower · Q9ProfileRows.opposite_degree(true, 11) [equality, right ≤ left]
  ⟨[(59, -3), (91, 1), (175, 1), (197, 1), (200, 1), (222, 1)], 0⟩,
  -- 132 matrix[518] upper · Q9ProfileRows.chosen_degree(true, 12) [equality, left ≤ right]
  ⟨[(28, 3), (92, -1), (208, -1), (209, -1), (210, -1), (211, -1)], 0⟩,
  -- 133 matrix[519] lower · Q9ProfileRows.opposite_degree(true, 12) [equality, right ≤ left]
  ⟨[(60, -3), (92, 1), (179, 1), (194, 1), (212, 1), (217, 1)], 0⟩,
  -- 134 matrix[536] upper · Q9ProfileRows.chosen_degree(true, 13) [equality, left ≤ right]
  ⟨[(29, 3), (93, -1), (212, -1), (213, -1), (214, -1), (215, -1)], 0⟩,
  -- 135 matrix[537] lower · Q9ProfileRows.opposite_degree(true, 13) [equality, right ≤ left]
  ⟨[(61, -3), (93, 1), (183, 1), (198, 1), (208, 1), (221, 1)], 0⟩,
  -- 136 matrix[554] upper · Q9ProfileRows.chosen_degree(true, 14) [equality, left ≤ right]
  ⟨[(30, 3), (94, -1), (216, -1), (217, -1), (218, -1), (219, -1)], 0⟩,
  -- 137 matrix[555] lower · Q9ProfileRows.opposite_degree(true, 14) [equality, right ≤ left]
  ⟨[(62, -3), (94, 1), (187, 1), (202, 1), (209, 1), (220, 1)], 0⟩,
  -- 138 matrix[572] upper · Q9ProfileRows.chosen_degree(true, 15) [equality, left ≤ right]
  ⟨[(31, 3), (95, -1), (220, -1), (221, -1), (222, -1), (223, -1)], 0⟩,
  -- 139 matrix[573] lower · Q9ProfileRows.opposite_degree(true, 15) [equality, right ≤ left]
  ⟨[(63, -3), (95, 1), (191, 1), (206, 1), (213, 1), (216, 1)], 0⟩,
  -- 140 matrix[587] upper · Q9ProfileRows.edge_target(true, 15, 3)
  ⟨[(55, -1), (223, 1)], 0⟩,
  -- 141 matrix[590] lower · Q9ProfileRows.direction_sum() [equality, right ≤ left]
  ⟨[(224, -1), (225, -1)], -43⟩,
  -- 142 matrix[591] upper · Q9ProfileRows.total_cap(0)
  ⟨[(0, 1), (16, 1), (32, 1), (48, 1)], 17⟩,
  -- 143 matrix[595] upper · Q9ProfileRows.mixed_one_hot(1) [equality, left ≤ right]
  ⟨[(226, 1), (227, 1), (228, 1), (229, 1), (230, 1), (231, 1), (232, 1), (233, 1), (234, 1), (235, 1)], 1⟩,
  -- 144 matrix[596] upper · Q9ProfileRows.mixed_chosen(false, 1) [equality, left ≤ right]
  ⟨[(1, 1), (226, -1), (227, -1), (228, -1), (229, -1), (230, -1), (231, -2), (232, -2), (233, -3), (234, -4), (235, -5)], 0⟩,
  -- 145 matrix[597] upper · Q9ProfileRows.mixed_chosen(true, 1) [equality, left ≤ right]
  ⟨[(17, 1), (226, -1), (227, -2), (228, -3), (229, -4), (230, -5), (231, -1), (232, -2), (233, -1), (234, -1), (235, -1)], 0⟩,
  -- 146 matrix[598] upper · Q9ProfileRows.mixed_opposite_cap(1)
  ⟨[(33, 1), (49, 1), (226, -15), (227, -14), (228, -13), (229, -11), (230, -9), (231, -14), (232, -13), (233, -13), (234, -11), (235, -9)], 0⟩,
  -- 147 matrix[600] upper · Q9ProfileRows.mixed_one_hot(2) [equality, left ≤ right]
  ⟨[(236, 1), (237, 1), (238, 1), (239, 1), (240, 1), (241, 1), (242, 1), (243, 1), (244, 1), (245, 1)], 1⟩,
  -- 148 matrix[601] upper · Q9ProfileRows.mixed_chosen(false, 2) [equality, left ≤ right]
  ⟨[(2, 1), (236, -1), (237, -1), (238, -1), (239, -1), (240, -1), (241, -2), (242, -2), (243, -3), (244, -4), (245, -5)], 0⟩,
  -- 149 matrix[602] upper · Q9ProfileRows.mixed_chosen(true, 2) [equality, left ≤ right]
  ⟨[(18, 1), (236, -1), (237, -2), (238, -3), (239, -4), (240, -5), (241, -1), (242, -2), (243, -1), (244, -1), (245, -1)], 0⟩,
  -- 150 matrix[603] upper · Q9ProfileRows.mixed_opposite_cap(2)
  ⟨[(34, 1), (50, 1), (236, -15), (237, -14), (238, -13), (239, -11), (240, -9), (241, -14), (242, -13), (243, -13), (244, -11), (245, -9)], 0⟩,
  -- 151 matrix[604] upper · Q9ProfileRows.total_cap(3)
  ⟨[(3, 1), (19, 1), (35, 1), (51, 1)], 17⟩,
  -- 152 matrix[608] upper · Q9ProfileRows.mixed_one_hot(4) [equality, left ≤ right]
  ⟨[(246, 1), (247, 1), (248, 1), (249, 1), (250, 1), (251, 1), (252, 1), (253, 1), (254, 1), (255, 1)], 1⟩,
  -- 153 matrix[609] upper · Q9ProfileRows.mixed_chosen(false, 4) [equality, left ≤ right]
  ⟨[(4, 1), (246, -1), (247, -1), (248, -1), (249, -1), (250, -1), (251, -2), (252, -2), (253, -3), (254, -4), (255, -5)], 0⟩,
  -- 154 matrix[610] upper · Q9ProfileRows.mixed_chosen(true, 4) [equality, left ≤ right]
  ⟨[(20, 1), (246, -1), (247, -2), (248, -3), (249, -4), (250, -5), (251, -1), (252, -2), (253, -1), (254, -1), (255, -1)], 0⟩,
  -- 155 matrix[611] upper · Q9ProfileRows.mixed_opposite_cap(4)
  ⟨[(36, 1), (52, 1), (246, -15), (247, -14), (248, -13), (249, -11), (250, -9), (251, -14), (252, -13), (253, -13), (254, -11), (255, -9)], 0⟩,
  -- 156 matrix[612] upper · Q9ProfileRows.total_cap(5)
  ⟨[(5, 1), (21, 1), (37, 1), (53, 1)], 17⟩,
  -- 157 matrix[615] upper · Q9ProfileRows.total_cap(6)
  ⟨[(6, 1), (22, 1), (38, 1), (54, 1)], 17⟩,
  -- 158 matrix[619] upper · Q9ProfileRows.mixed_one_hot(7) [equality, left ≤ right]
  ⟨[(256, 1), (257, 1), (258, 1), (259, 1), (260, 1), (261, 1), (262, 1), (263, 1), (264, 1), (265, 1)], 1⟩,
  -- 159 matrix[620] upper · Q9ProfileRows.mixed_chosen(false, 7) [equality, left ≤ right]
  ⟨[(7, 1), (256, -1), (257, -1), (258, -1), (259, -1), (260, -1), (261, -2), (262, -2), (263, -3), (264, -4), (265, -5)], 0⟩,
  -- 160 matrix[621] upper · Q9ProfileRows.mixed_chosen(true, 7) [equality, left ≤ right]
  ⟨[(23, 1), (256, -1), (257, -2), (258, -3), (259, -4), (260, -5), (261, -1), (262, -2), (263, -1), (264, -1), (265, -1)], 0⟩,
  -- 161 matrix[622] upper · Q9ProfileRows.mixed_opposite_cap(7)
  ⟨[(39, 1), (55, 1), (256, -15), (257, -14), (258, -13), (259, -11), (260, -9), (261, -14), (262, -13), (263, -13), (264, -11), (265, -9)], 0⟩,
  -- 162 matrix[624] upper · Q9ProfileRows.mixed_one_hot(8) [equality, left ≤ right]
  ⟨[(266, 1), (267, 1), (268, 1), (269, 1), (270, 1), (271, 1), (272, 1), (273, 1), (274, 1), (275, 1)], 1⟩,
  -- 163 matrix[625] upper · Q9ProfileRows.mixed_chosen(false, 8) [equality, left ≤ right]
  ⟨[(8, 1), (266, -1), (267, -1), (268, -1), (269, -1), (270, -1), (271, -2), (272, -2), (273, -3), (274, -4), (275, -5)], 0⟩,
  -- 164 matrix[626] upper · Q9ProfileRows.mixed_chosen(true, 8) [equality, left ≤ right]
  ⟨[(24, 1), (266, -1), (267, -2), (268, -3), (269, -4), (270, -5), (271, -1), (272, -2), (273, -1), (274, -1), (275, -1)], 0⟩,
  -- 165 matrix[627] upper · Q9ProfileRows.mixed_opposite_cap(8)
  ⟨[(40, 1), (56, 1), (266, -15), (267, -14), (268, -13), (269, -11), (270, -9), (271, -14), (272, -13), (273, -13), (274, -11), (275, -9)], 0⟩,
  -- 166 matrix[628] upper · Q9ProfileRows.total_cap(9)
  ⟨[(9, 1), (25, 1), (41, 1), (57, 1)], 17⟩,
  -- 167 matrix[631] upper · Q9ProfileRows.total_cap(10)
  ⟨[(10, 1), (26, 1), (42, 1), (58, 1)], 17⟩,
  -- 168 matrix[632] upper · Q9ProfileRows.exposed_joint_cap(true, 10)
  ⟨[(10, 2), (26, 2), (42, 1), (58, 1)], 29⟩,
  -- 169 matrix[635] upper · Q9ProfileRows.mixed_one_hot(11) [equality, left ≤ right]
  ⟨[(276, 1), (277, 1), (278, 1), (279, 1), (280, 1), (281, 1), (282, 1), (283, 1), (284, 1), (285, 1)], 1⟩,
  -- 170 matrix[636] upper · Q9ProfileRows.mixed_chosen(false, 11) [equality, left ≤ right]
  ⟨[(11, 1), (276, -1), (277, -1), (278, -1), (279, -1), (280, -1), (281, -2), (282, -2), (283, -3), (284, -4), (285, -5)], 0⟩,
  -- 171 matrix[637] upper · Q9ProfileRows.mixed_chosen(true, 11) [equality, left ≤ right]
  ⟨[(27, 1), (276, -1), (277, -2), (278, -3), (279, -4), (280, -5), (281, -1), (282, -2), (283, -1), (284, -1), (285, -1)], 0⟩,
  -- 172 matrix[638] upper · Q9ProfileRows.mixed_opposite_cap(11)
  ⟨[(43, 1), (59, 1), (276, -15), (277, -14), (278, -13), (279, -11), (280, -9), (281, -14), (282, -13), (283, -13), (284, -11), (285, -9)], 0⟩,
  -- 173 matrix[639] upper · Q9ProfileRows.total_cap(12)
  ⟨[(12, 1), (28, 1), (44, 1), (60, 1)], 17⟩,
  -- 174 matrix[643] upper · Q9ProfileRows.mixed_one_hot(13) [equality, left ≤ right]
  ⟨[(286, 1), (287, 1), (288, 1), (289, 1), (290, 1), (291, 1), (292, 1), (293, 1), (294, 1), (295, 1)], 1⟩,
  -- 175 matrix[644] upper · Q9ProfileRows.mixed_chosen(false, 13) [equality, left ≤ right]
  ⟨[(13, 1), (286, -1), (287, -1), (288, -1), (289, -1), (290, -1), (291, -2), (292, -2), (293, -3), (294, -4), (295, -5)], 0⟩,
  -- 176 matrix[645] upper · Q9ProfileRows.mixed_chosen(true, 13) [equality, left ≤ right]
  ⟨[(29, 1), (286, -1), (287, -2), (288, -3), (289, -4), (290, -5), (291, -1), (292, -2), (293, -1), (294, -1), (295, -1)], 0⟩,
  -- 177 matrix[646] upper · Q9ProfileRows.mixed_opposite_cap(13)
  ⟨[(45, 1), (61, 1), (286, -15), (287, -14), (288, -13), (289, -11), (290, -9), (291, -14), (292, -13), (293, -13), (294, -11), (295, -9)], 0⟩,
  -- 178 matrix[648] upper · Q9ProfileRows.mixed_one_hot(14) [equality, left ≤ right]
  ⟨[(296, 1), (297, 1), (298, 1), (299, 1), (300, 1), (301, 1), (302, 1), (303, 1), (304, 1), (305, 1)], 1⟩,
  -- 179 matrix[649] upper · Q9ProfileRows.mixed_chosen(false, 14) [equality, left ≤ right]
  ⟨[(14, 1), (296, -1), (297, -1), (298, -1), (299, -1), (300, -1), (301, -2), (302, -2), (303, -3), (304, -4), (305, -5)], 0⟩,
  -- 180 matrix[650] upper · Q9ProfileRows.mixed_chosen(true, 14) [equality, left ≤ right]
  ⟨[(30, 1), (296, -1), (297, -2), (298, -3), (299, -4), (300, -5), (301, -1), (302, -2), (303, -1), (304, -1), (305, -1)], 0⟩,
  -- 181 matrix[651] upper · Q9ProfileRows.mixed_opposite_cap(14)
  ⟨[(46, 1), (62, 1), (296, -15), (297, -14), (298, -13), (299, -11), (300, -9), (301, -14), (302, -13), (303, -13), (304, -11), (305, -9)], 0⟩,
  -- 182 matrix[652] upper · Q9ProfileRows.total_cap(15)
  ⟨[(15, 1), (31, 1), (47, 1), (63, 1)], 17⟩,
  -- 183 matrix[656] upper · Q9ProfileRows.exposure_link(false, 0, 0)
  ⟨[(230, 1), (306, -1)], 0⟩,
  -- 184 matrix[657] upper · Q9ProfileRows.exposure_link(false, 0, 1)
  ⟨[(240, 1), (306, -1)], 0⟩,
  -- 185 matrix[658] upper · Q9ProfileRows.exposure_link(false, 0, 2)
  ⟨[(250, 1), (306, -1)], 0⟩,
  -- 186 matrix[659] upper · Q9ProfileRows.exposure_cap(false, 0)
  ⟨[(0, 1), (306, 6)], 14⟩,
  -- 187 matrix[660] upper · Q9ProfileRows.exposure_link(false, 3, 1)
  ⟨[(230, 1), (307, -1)], 0⟩,
  -- 188 matrix[662] upper · Q9ProfileRows.exposure_link(false, 3, 3)
  ⟨[(280, 1), (307, -1)], 0⟩,
  -- 189 matrix[664] upper · Q9ProfileRows.exposure_cap(false, 3)
  ⟨[(3, 1), (307, 6)], 14⟩,
  -- 190 matrix[665] upper · Q9ProfileRows.exposure_link(false, 5, 2)
  ⟨[(230, 1), (308, -1)], 0⟩,
  -- 191 matrix[667] upper · Q9ProfileRows.exposure_link(false, 5, 3)
  ⟨[(290, 1), (308, -1)], 0⟩,
  -- 192 matrix[668] upper · Q9ProfileRows.exposure_link(false, 5, 1)
  ⟨[(260, 1), (308, -1)], 0⟩,
  -- 193 matrix[669] upper · Q9ProfileRows.exposure_cap(false, 5)
  ⟨[(5, 1), (308, 6)], 14⟩,
  -- 194 matrix[671] upper · Q9ProfileRows.exposure_link(true, 6, 1)
  ⟨[(255, 1), (309, -1)], 0⟩,
  -- 195 matrix[674] upper · Q9ProfileRows.exposure_cap(true, 6)
  ⟨[(22, 1), (309, 6)], 14⟩,
  -- 196 matrix[675] upper · Q9ProfileRows.exposure_link(true, 9, 0)
  ⟨[(275, 1), (310, -1)], 0⟩,
  -- 197 matrix[676] upper · Q9ProfileRows.exposure_link(true, 9, 3)
  ⟨[(235, 1), (310, -1)], 0⟩,
  -- 198 matrix[677] upper · Q9ProfileRows.exposure_link(true, 9, 1)
  ⟨[(285, 1), (310, -1)], 0⟩,
  -- 199 matrix[678] upper · Q9ProfileRows.exposure_link(true, 9, 2)
  ⟨[(295, 1), (310, -1)], 0⟩,
  -- 200 matrix[679] upper · Q9ProfileRows.exposure_cap(true, 9)
  ⟨[(25, 1), (310, 6)], 14⟩,
  -- 201 matrix[680] upper · Q9ProfileRows.exposure_link(true, 10, 1)
  ⟨[(275, 1), (311, -1)], 0⟩,
  -- 202 matrix[681] upper · Q9ProfileRows.exposure_link(true, 10, 3)
  ⟨[(245, 1), (311, -1)], 0⟩,
  -- 203 matrix[682] upper · Q9ProfileRows.exposure_link(true, 10, 0)
  ⟨[(285, 1), (311, -1)], 0⟩,
  -- 204 matrix[684] upper · Q9ProfileRows.exposure_cap(true, 10)
  ⟨[(26, 1), (311, 6)], 14⟩,
  -- 205 matrix[685] upper · Q9ProfileRows.exposure_link(true, 12, 2)
  ⟨[(275, 1), (312, -1)], 0⟩,
  -- 206 matrix[686] upper · Q9ProfileRows.exposure_link(true, 12, 3)
  ⟨[(255, 1), (312, -1)], 0⟩,
  -- 207 matrix[687] upper · Q9ProfileRows.exposure_link(true, 12, 0)
  ⟨[(295, 1), (312, -1)], 0⟩,
  -- 208 matrix[689] upper · Q9ProfileRows.exposure_cap(true, 12)
  ⟨[(28, 1), (312, 6)], 14⟩,
  -- 209 matrix[690] upper · Q9ProfileRows.exposure_link(true, 15, 2)
  ⟨[(285, 1), (313, -1)], 0⟩,
  -- 210 matrix[691] upper · Q9ProfileRows.exposure_link(true, 15, 1)
  ⟨[(295, 1), (313, -1)], 0⟩,
  -- 211 matrix[693] upper · Q9ProfileRows.exposure_link(true, 15, 3)
  ⟨[(265, 1), (313, -1)], 0⟩,
  -- 212 matrix[694] upper · Q9ProfileRows.exposure_cap(true, 15)
  ⟨[(31, 1), (313, 6)], 14⟩,
  -- 213 matrix[695] upper · Q9ProfileRows.midpoint_caps.1(0, 6, 2, 1, 2)
  ⟨[(0, 1), (22, 1), (34, 1), (50, 1)], 32⟩,
  -- 214 matrix[711] upper · Q9ProfileRows.midpoint_caps.1(5, 6, 4, 0, 1)
  ⟨[(5, 1), (22, 1), (36, 1), (52, 1)], 32⟩,
  -- 215 matrix[715] upper · Q9ProfileRows.midpoint_caps.1(5, 12, 4, 0, 3)
  ⟨[(5, 1), (28, 1), (36, 1), (52, 1)], 32⟩,
  -- 216 matrix[718] upper · Q9ProfileRows.midpoint_caps.1(5, 15, 7, 1, 3)
  ⟨[(5, 1), (31, 1), (39, 1), (55, 1)], 32⟩,
  -- 217 matrix[719] upper · Q9ProfileRows.midpoint_caps.2(0, 6, 2, 1, 2)
  ⟨[(0, 2), (2, 2), (6, 2), (16, 2), (18, 2), (22, 2), (32, 1), (34, 1), (38, 1), (48, 1), (50, 1), (54, 1)], 76⟩,
  -- 218 matrix[720] upper · Q9ProfileRows.midpoint_caps.2(0, 6, 4, 2, 1)
  ⟨[(0, 2), (4, 2), (6, 2), (16, 2), (20, 2), (22, 2), (32, 1), (36, 1), (38, 1), (48, 1), (52, 1), (54, 1)], 76⟩,
  -- 219 matrix[722] upper · Q9ProfileRows.midpoint_caps.2(0, 9, 1, 0, 3)
  ⟨[(0, 2), (1, 2), (9, 2), (16, 2), (17, 2), (25, 2), (32, 1), (33, 1), (41, 1), (48, 1), (49, 1), (57, 1)], 76⟩,
  -- 220 matrix[724] upper · Q9ProfileRows.midpoint_caps.2(0, 10, 2, 1, 3)
  ⟨[(0, 2), (2, 2), (10, 2), (16, 2), (18, 2), (26, 2), (32, 1), (34, 1), (42, 1), (48, 1), (50, 1), (58, 1)], 76⟩,
  -- 221 matrix[726] upper · Q9ProfileRows.midpoint_caps.2(0, 12, 4, 2, 3)
  ⟨[(0, 2), (4, 2), (12, 2), (16, 2), (20, 2), (28, 2), (32, 1), (36, 1), (44, 1), (48, 1), (52, 1), (60, 1)], 76⟩,
  -- 222 matrix[728] upper · Q9ProfileRows.midpoint_caps.2(3, 6, 7, 2, 0)
  ⟨[(3, 2), (6, 2), (7, 2), (19, 2), (22, 2), (23, 2), (35, 1), (38, 1), (39, 1), (51, 1), (54, 1), (55, 1)], 76⟩,
  -- 223 matrix[729] upper · Q9ProfileRows.midpoint_caps.2(3, 9, 1, 1, 3)
  ⟨[(1, 2), (3, 2), (9, 2), (17, 2), (19, 2), (25, 2), (33, 1), (35, 1), (41, 1), (49, 1), (51, 1), (57, 1)], 76⟩,
  -- 224 matrix[730] upper · Q9ProfileRows.midpoint_caps.2(3, 9, 11, 3, 1)
  ⟨[(3, 2), (9, 2), (11, 2), (19, 2), (25, 2), (27, 2), (35, 1), (41, 1), (43, 1), (51, 1), (57, 1), (59, 1)], 76⟩,
  -- 225 matrix[732] upper · Q9ProfileRows.midpoint_caps.2(3, 10, 11, 3, 0)
  ⟨[(3, 2), (10, 2), (11, 2), (19, 2), (26, 2), (27, 2), (35, 1), (42, 1), (43, 1), (51, 1), (58, 1), (59, 1)], 76⟩,
  -- 226 matrix[733] upper · Q9ProfileRows.midpoint_caps.2(3, 15, 11, 3, 2)
  ⟨[(3, 2), (11, 2), (15, 2), (19, 2), (27, 2), (31, 2), (35, 1), (43, 1), (47, 1), (51, 1), (59, 1), (63, 1)], 76⟩,
  -- 227 matrix[734] upper · Q9ProfileRows.midpoint_caps.2(3, 15, 7, 2, 3)
  ⟨[(3, 2), (7, 2), (15, 2), (19, 2), (23, 2), (31, 2), (35, 1), (39, 1), (47, 1), (51, 1), (55, 1), (63, 1)], 76⟩,
  -- 228 matrix[735] upper · Q9ProfileRows.midpoint_caps.2(5, 6, 4, 0, 1)
  ⟨[(4, 2), (5, 2), (6, 2), (20, 2), (21, 2), (22, 2), (36, 1), (37, 1), (38, 1), (52, 1), (53, 1), (54, 1)], 76⟩,
  -- 229 matrix[736] upper · Q9ProfileRows.midpoint_caps.2(5, 6, 7, 1, 0)
  ⟨[(5, 2), (6, 2), (7, 2), (21, 2), (22, 2), (23, 2), (37, 1), (38, 1), (39, 1), (53, 1), (54, 1), (55, 1)], 76⟩,
  -- 230 matrix[737] upper · Q9ProfileRows.midpoint_caps.2(5, 9, 1, 2, 3)
  ⟨[(1, 2), (5, 2), (9, 2), (17, 2), (21, 2), (25, 2), (33, 1), (37, 1), (41, 1), (49, 1), (53, 1), (57, 1)], 76⟩,
  -- 231 matrix[738] upper · Q9ProfileRows.midpoint_caps.2(5, 9, 13, 3, 2)
  ⟨[(5, 2), (9, 2), (13, 2), (21, 2), (25, 2), (29, 2), (37, 1), (41, 1), (45, 1), (53, 1), (57, 1), (61, 1)], 76⟩,
  -- 232 matrix[739] upper · Q9ProfileRows.midpoint_caps.2(5, 12, 4, 0, 3)
  ⟨[(4, 2), (5, 2), (12, 2), (20, 2), (21, 2), (28, 2), (36, 1), (37, 1), (44, 1), (52, 1), (53, 1), (60, 1)], 76⟩,
  -- 233 matrix[740] upper · Q9ProfileRows.midpoint_caps.2(5, 12, 13, 3, 0)
  ⟨[(5, 2), (12, 2), (13, 2), (21, 2), (28, 2), (29, 2), (37, 1), (44, 1), (45, 1), (53, 1), (60, 1), (61, 1)], 76⟩,
  -- 234 matrix[741] upper · Q9ProfileRows.midpoint_caps.2(5, 15, 13, 3, 1)
  ⟨[(5, 2), (13, 2), (15, 2), (21, 2), (29, 2), (31, 2), (37, 1), (45, 1), (47, 1), (53, 1), (61, 1), (63, 1)], 76⟩,
  -- 235 matrix[742] upper · Q9ProfileRows.midpoint_caps.2(5, 15, 7, 1, 3)
  ⟨[(5, 2), (7, 2), (15, 2), (21, 2), (23, 2), (31, 2), (37, 1), (39, 1), (47, 1), (53, 1), (55, 1), (63, 1)], 76⟩,
  -- 236 matrix[745] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 0, 0)
  ⟨[(0, 1), (49, 1)], 16⟩,
  -- 237 matrix[748] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 0, 1)
  ⟨[(0, 1), (50, 1)], 16⟩,
  -- 238 matrix[751] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 0, 2)
  ⟨[(0, 1), (52, 1)], 16⟩,
  -- 239 matrix[754] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 0, 3)
  ⟨[(0, 1), (56, 1)], 16⟩,
  -- 240 matrix[784] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 3, 1)
  ⟨[(3, 1), (49, 1)], 16⟩,
  -- 241 matrix[790] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 3, 3)
  ⟨[(3, 1), (59, 1)], 16⟩,
  -- 242 matrix[808] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 5, 1)
  ⟨[(5, 1), (55, 1)], 16⟩,
  -- 243 matrix[811] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 5, 2)
  ⟨[(5, 1), (49, 1)], 16⟩,
  -- 244 matrix[814] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 5, 3)
  ⟨[(5, 1), (61, 1)], 16⟩,
  -- 245 matrix[935] upper · Q9ProfileRows.mixed_free_selector(false, 1)
  ⟨[(1, -3), (65, 1), (235, 3)], 0⟩,
  -- 246 matrix[938] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 1)
  ⟨[(33, 2), (65, -1), (235, 32)], 32⟩,
  -- 247 matrix[939] upper · Q9ProfileRows.mixed_free_selector(false, 2)
  ⟨[(2, -3), (66, 1), (245, 3)], 0⟩,
  -- 248 matrix[940] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 2)
  ⟨[(50, 1), (236, -9), (237, -9), (238, -9), (239, -9), (240, -9), (241, -8), (242, -8), (243, -7), (244, -3), (245, -3)], 0⟩,
  -- 249 matrix[944] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 4)
  ⟨[(52, 1), (246, -9), (247, -9), (248, -9), (249, -9), (250, -9), (251, -8), (252, -8), (253, -7), (254, -3), (255, -3)], 0⟩,
  -- 250 matrix[948] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 7)
  ⟨[(55, 1), (256, -9), (257, -9), (258, -9), (259, -9), (260, -9), (261, -8), (262, -8), (263, -7), (264, -3), (265, -3)], 0⟩,
  -- 251 matrix[951] upper · Q9ProfileRows.mixed_free_selector(false, 8)
  ⟨[(8, -3), (72, 1), (275, 3)], 0⟩,
  -- 252 matrix[952] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 8)
  ⟨[(56, 1), (266, -9), (267, -9), (268, -9), (269, -9), (270, -9), (271, -8), (272, -8), (273, -7), (274, -3), (275, -3)], 0⟩,
  -- 253 matrix[955] upper · Q9ProfileRows.mixed_free_selector(false, 11)
  ⟨[(11, -3), (75, 1), (285, 3)], 0⟩,
  -- 254 matrix[956] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 11)
  ⟨[(59, 1), (276, -9), (277, -9), (278, -9), (279, -9), (280, -9), (281, -8), (282, -8), (283, -7), (284, -3), (285, -3)], 0⟩,
  -- 255 matrix[959] upper · Q9ProfileRows.mixed_free_selector(false, 13)
  ⟨[(13, -3), (77, 1), (295, 3)], 0⟩,
  -- 256 matrix[960] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 13)
  ⟨[(61, 1), (286, -9), (287, -9), (288, -9), (289, -9), (290, -9), (291, -8), (292, -8), (293, -7), (294, -3), (295, -3)], 0⟩,
  -- 257 matrix[963] upper · Q9ProfileRows.mixed_free_selector(false, 14)
  ⟨[(14, -3), (78, 1), (305, 3)], 0⟩,
  -- 258 matrix[964] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 14)
  ⟨[(62, 1), (296, -9), (297, -9), (298, -9), (299, -9), (300, -9), (301, -8), (302, -8), (303, -7), (304, -3), (305, -3)], 0⟩,
  -- 259 matrix[968] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.2(false, 0, 0)
  ⟨[(0, 2), (32, 1), (48, 2)], 29⟩,
  -- 260 matrix[970] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.2(false, 3, 0)
  ⟨[(3, 2), (35, 1), (51, 2)], 29⟩,
  -- 261 matrix[972] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.2(false, 5, 0)
  ⟨[(5, 2), (37, 1), (53, 2)], 29⟩,
  -- 262 matrix[1047] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 6, 0)
  ⟨[(22, 1), (39, 1)], 16⟩,
  -- 263 matrix[1054] upper · Q9ProfileRows.edge_overlap(true, 6, 3)
  ⟨[(22, 1), (62, 1), (187, -1)], 16⟩,
  -- 264 matrix[1092] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 9, 3)
  ⟨[(25, 1), (33, 1)], 16⟩,
  -- 265 matrix[1099] upper · Q9ProfileRows.edge_overlap(true, 10, 2)
  ⟨[(26, 1), (62, 1), (202, -1)], 16⟩,
  -- 266 matrix[1104] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 10, 3)
  ⟨[(26, 1), (34, 1)], 16⟩,
  -- 267 matrix[1120] upper · Q9ProfileRows.edge_overlap(true, 12, 1)
  ⟨[(28, 1), (62, 1), (209, -1)], 16⟩,
  -- 268 matrix[1128] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 12, 3)
  ⟨[(28, 1), (36, 1)], 16⟩,
  -- 269 matrix[1153] upper · Q9ProfileRows.edge_overlap(true, 15, 0)
  ⟨[(31, 1), (62, 1), (220, -1)], 16⟩,
  -- 270 matrix[1164] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 15, 3)
  ⟨[(31, 1), (39, 1)], 16⟩,
  -- 271 matrix[1165] upper · Q9ProfileRows.mixed_free_selector(true, 1)
  ⟨[(17, -3), (81, 1), (230, 3)], 0⟩,
  -- 272 matrix[1166] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 1)
  ⟨[(33, 1), (226, -9), (227, -8), (228, -7), (229, -3), (230, -3), (231, -9), (232, -8), (233, -9), (234, -9), (235, -9)], 0⟩,
  -- 273 matrix[1169] upper · Q9ProfileRows.mixed_free_selector(true, 2)
  ⟨[(18, -3), (82, 1), (240, 3)], 0⟩,
  -- 274 matrix[1170] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 2)
  ⟨[(34, 1), (236, -9), (237, -8), (238, -7), (239, -3), (240, -3), (241, -9), (242, -8), (243, -9), (244, -9), (245, -9)], 0⟩,
  -- 275 matrix[1173] upper · Q9ProfileRows.mixed_free_selector(true, 4)
  ⟨[(20, -3), (84, 1), (250, 3)], 0⟩,
  -- 276 matrix[1174] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 4)
  ⟨[(36, 1), (246, -9), (247, -8), (248, -7), (249, -3), (250, -3), (251, -9), (252, -8), (253, -9), (254, -9), (255, -9)], 0⟩,
  -- 277 matrix[1177] upper · Q9ProfileRows.mixed_free_selector(true, 7)
  ⟨[(23, -3), (87, 1), (260, 3)], 0⟩,
  -- 278 matrix[1178] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 7)
  ⟨[(39, 1), (256, -9), (257, -8), (258, -7), (259, -3), (260, -3), (261, -9), (262, -8), (263, -9), (264, -9), (265, -9)], 0⟩,
  -- 279 matrix[1198] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.2(true, 6, 0)
  ⟨[(22, 2), (38, 2), (54, 1)], 29⟩,
  -- 280 root lower column 6 · Q9ProfileRows.eval_nonneg for .chosen false 6
  ⟨[(6, -1)], 0⟩,
  -- 281 root lower column 14 · Q9ProfileRows.chosen_lower_mixed for .chosen false 14
  ⟨[(14, -1)], -1⟩,
  -- 282 root lower column 44 · Q9ProfileRows.eval_nonneg for .opposite false 12
  ⟨[(44, -1)], 0⟩,
  -- 283 root lower column 47 · Q9ProfileRows.eval_nonneg for .opposite false 15
  ⟨[(47, -1)], 0⟩,
  -- 284 root lower column 48 · Q9ProfileRows.eval_nonneg for .opposite true 0
  ⟨[(48, -1)], 0⟩,
  -- 285 root lower column 51 · Q9ProfileRows.eval_nonneg for .opposite true 3
  ⟨[(51, -1)], 0⟩,
  -- 286 root lower column 53 · Q9ProfileRows.eval_nonneg for .opposite true 5
  ⟨[(53, -1)], 0⟩,
  -- 287 root lower column 70 · Q9ProfileRows.eval_nonneg for .free false 6
  ⟨[(70, -1)], 0⟩,
  -- 288 root lower column 73 · Q9ProfileRows.eval_nonneg for .free false 9
  ⟨[(73, -1)], 0⟩,
  -- 289 root lower column 74 · Q9ProfileRows.eval_nonneg for .free false 10
  ⟨[(74, -1)], 0⟩,
  -- 290 root lower column 104 · Q9ProfileRows.eval_nonneg for .edge false 2 0
  ⟨[(104, -1)], 0⟩,
  -- 291 root lower column 105 · Q9ProfileRows.eval_nonneg for .edge false 2 1
  ⟨[(105, -1)], 0⟩,
  -- 292 root lower column 112 · Q9ProfileRows.eval_nonneg for .edge false 4 0
  ⟨[(112, -1)], 0⟩,
  -- 293 root lower column 114 · Q9ProfileRows.eval_nonneg for .edge false 4 2
  ⟨[(114, -1)], 0⟩,
  -- 294 root lower column 125 · Q9ProfileRows.eval_nonneg for .edge false 7 1
  ⟨[(125, -1)], 0⟩,
  -- 295 root lower column 126 · Q9ProfileRows.eval_nonneg for .edge false 7 2
  ⟨[(126, -1)], 0⟩,
  -- 296 root lower column 128 · Q9ProfileRows.eval_nonneg for .edge false 8 0
  ⟨[(128, -1)], 0⟩,
  -- 297 root lower column 129 · Q9ProfileRows.eval_nonneg for .edge false 8 1
  ⟨[(129, -1)], 0⟩,
  -- 298 root lower column 130 · Q9ProfileRows.eval_nonneg for .edge false 8 2
  ⟨[(130, -1)], 0⟩,
  -- 299 root lower column 138 · Q9ProfileRows.eval_nonneg for .edge false 10 2
  ⟨[(138, -1)], 0⟩,
  -- 300 root lower column 140 · Q9ProfileRows.eval_nonneg for .edge false 11 0
  ⟨[(140, -1)], 0⟩,
  -- 301 root lower column 141 · Q9ProfileRows.eval_nonneg for .edge false 11 1
  ⟨[(141, -1)], 0⟩,
  -- 302 root lower column 142 · Q9ProfileRows.eval_nonneg for .edge false 11 2
  ⟨[(142, -1)], 0⟩,
  -- 303 root lower column 145 · Q9ProfileRows.eval_nonneg for .edge false 12 1
  ⟨[(145, -1)], 0⟩,
  -- 304 root lower column 148 · Q9ProfileRows.eval_nonneg for .edge false 13 0
  ⟨[(148, -1)], 0⟩,
  -- 305 root lower column 149 · Q9ProfileRows.eval_nonneg for .edge false 13 1
  ⟨[(149, -1)], 0⟩,
  -- 306 root lower column 150 · Q9ProfileRows.eval_nonneg for .edge false 13 2
  ⟨[(150, -1)], 0⟩,
  -- 307 root lower column 154 · Q9ProfileRows.eval_nonneg for .edge false 14 2
  ⟨[(154, -1)], 0⟩,
  -- 308 root lower column 156 · Q9ProfileRows.eval_nonneg for .edge false 15 0
  ⟨[(156, -1)], 0⟩,
  -- 309 root lower column 161 · Q9ProfileRows.eval_nonneg for .edge true 0 1
  ⟨[(161, -1)], 0⟩,
  -- 310 root lower column 162 · Q9ProfileRows.eval_nonneg for .edge true 0 2
  ⟨[(162, -1)], 0⟩,
  -- 311 root lower column 163 · Q9ProfileRows.eval_nonneg for .edge true 0 3
  ⟨[(163, -1)], 0⟩,
  -- 312 root lower column 167 · Q9ProfileRows.eval_nonneg for .edge true 1 3
  ⟨[(167, -1)], 0⟩,
  -- 313 root lower column 170 · Q9ProfileRows.eval_nonneg for .edge true 2 2
  ⟨[(170, -1)], 0⟩,
  -- 314 root lower column 171 · Q9ProfileRows.eval_nonneg for .edge true 2 3
  ⟨[(171, -1)], 0⟩,
  -- 315 root lower column 172 · Q9ProfileRows.eval_nonneg for .edge true 3 0
  ⟨[(172, -1)], 0⟩,
  -- 316 root lower column 174 · Q9ProfileRows.eval_nonneg for .edge true 3 2
  ⟨[(174, -1)], 0⟩,
  -- 317 root lower column 175 · Q9ProfileRows.eval_nonneg for .edge true 3 3
  ⟨[(175, -1)], 0⟩,
  -- 318 root lower column 177 · Q9ProfileRows.eval_nonneg for .edge true 4 1
  ⟨[(177, -1)], 0⟩,
  -- 319 root lower column 179 · Q9ProfileRows.eval_nonneg for .edge true 4 3
  ⟨[(179, -1)], 0⟩,
  -- 320 root lower column 180 · Q9ProfileRows.eval_nonneg for .edge true 5 0
  ⟨[(180, -1)], 0⟩,
  -- 321 root lower column 181 · Q9ProfileRows.eval_nonneg for .edge true 5 1
  ⟨[(181, -1)], 0⟩,
  -- 322 root lower column 183 · Q9ProfileRows.eval_nonneg for .edge true 5 3
  ⟨[(183, -1)], 0⟩,
  -- 323 root lower column 188 · Q9ProfileRows.eval_nonneg for .edge true 7 0
  ⟨[(188, -1)], 0⟩,
  -- 324 root lower column 191 · Q9ProfileRows.eval_nonneg for .edge true 7 3
  ⟨[(191, -1)], 0⟩,
  -- 325 root lower column 193 · Q9ProfileRows.eval_nonneg for .edge true 8 1
  ⟨[(193, -1)], 0⟩,
  -- 326 root lower column 194 · Q9ProfileRows.eval_nonneg for .edge true 8 2
  ⟨[(194, -1)], 0⟩,
  -- 327 root lower column 195 · Q9ProfileRows.eval_nonneg for .edge true 8 3
  ⟨[(195, -1)], 0⟩,
  -- 328 root lower column 196 · Q9ProfileRows.eval_nonneg for .edge true 9 0
  ⟨[(196, -1)], 0⟩,
  -- 329 root lower column 197 · Q9ProfileRows.eval_nonneg for .edge true 9 1
  ⟨[(197, -1)], 0⟩,
  -- 330 root lower column 198 · Q9ProfileRows.eval_nonneg for .edge true 9 2
  ⟨[(198, -1)], 0⟩,
  -- 331 root lower column 204 · Q9ProfileRows.eval_nonneg for .edge true 11 0
  ⟨[(204, -1)], 0⟩,
  -- 332 root lower column 206 · Q9ProfileRows.eval_nonneg for .edge true 11 2
  ⟨[(206, -1)], 0⟩,
  -- 333 root lower column 207 · Q9ProfileRows.eval_nonneg for .edge true 11 3
  ⟨[(207, -1)], 0⟩,
  -- 334 root lower column 212 · Q9ProfileRows.eval_nonneg for .edge true 13 0
  ⟨[(212, -1)], 0⟩,
  -- 335 root lower column 213 · Q9ProfileRows.eval_nonneg for .edge true 13 1
  ⟨[(213, -1)], 0⟩,
  -- 336 root lower column 215 · Q9ProfileRows.eval_nonneg for .edge true 13 3
  ⟨[(215, -1)], 0⟩,
  -- 337 root lower column 219 · Q9ProfileRows.eval_nonneg for .edge true 14 3
  ⟨[(219, -1)], 0⟩,
  -- 338 root lower column 226 · Q9ProfileRows.eval_nonneg for .mix 1 1 1
  ⟨[(226, -1)], 0⟩,
  -- 339 root lower column 227 · Q9ProfileRows.eval_nonneg for .mix 1 1 2
  ⟨[(227, -1)], 0⟩,
  -- 340 root lower column 228 · Q9ProfileRows.eval_nonneg for .mix 1 1 3
  ⟨[(228, -1)], 0⟩,
  -- 341 root lower column 229 · Q9ProfileRows.eval_nonneg for .mix 1 1 4
  ⟨[(229, -1)], 0⟩,
  -- 342 root lower column 231 · Q9ProfileRows.eval_nonneg for .mix 1 2 1
  ⟨[(231, -1)], 0⟩,
  -- 343 root lower column 232 · Q9ProfileRows.eval_nonneg for .mix 1 2 2
  ⟨[(232, -1)], 0⟩,
  -- 344 root lower column 233 · Q9ProfileRows.eval_nonneg for .mix 1 3 1
  ⟨[(233, -1)], 0⟩,
  -- 345 root lower column 234 · Q9ProfileRows.eval_nonneg for .mix 1 4 1
  ⟨[(234, -1)], 0⟩,
  -- 346 root lower column 235 · Q9ProfileRows.eval_nonneg for .mix 1 5 1
  ⟨[(235, -1)], 0⟩,
  -- 347 root lower column 236 · Q9ProfileRows.eval_nonneg for .mix 2 1 1
  ⟨[(236, -1)], 0⟩,
  -- 348 root lower column 237 · Q9ProfileRows.eval_nonneg for .mix 2 1 2
  ⟨[(237, -1)], 0⟩,
  -- 349 root lower column 238 · Q9ProfileRows.eval_nonneg for .mix 2 1 3
  ⟨[(238, -1)], 0⟩,
  -- 350 root lower column 239 · Q9ProfileRows.eval_nonneg for .mix 2 1 4
  ⟨[(239, -1)], 0⟩,
  -- 351 root lower column 241 · Q9ProfileRows.eval_nonneg for .mix 2 2 1
  ⟨[(241, -1)], 0⟩,
  -- 352 root lower column 242 · Q9ProfileRows.eval_nonneg for .mix 2 2 2
  ⟨[(242, -1)], 0⟩,
  -- 353 root lower column 243 · Q9ProfileRows.eval_nonneg for .mix 2 3 1
  ⟨[(243, -1)], 0⟩,
  -- 354 root lower column 244 · Q9ProfileRows.eval_nonneg for .mix 2 4 1
  ⟨[(244, -1)], 0⟩,
  -- 355 root lower column 246 · Q9ProfileRows.eval_nonneg for .mix 4 1 1
  ⟨[(246, -1)], 0⟩,
  -- 356 root lower column 247 · Q9ProfileRows.eval_nonneg for .mix 4 1 2
  ⟨[(247, -1)], 0⟩,
  -- 357 root lower column 248 · Q9ProfileRows.eval_nonneg for .mix 4 1 3
  ⟨[(248, -1)], 0⟩,
  -- 358 root lower column 249 · Q9ProfileRows.eval_nonneg for .mix 4 1 4
  ⟨[(249, -1)], 0⟩,
  -- 359 root lower column 251 · Q9ProfileRows.eval_nonneg for .mix 4 2 1
  ⟨[(251, -1)], 0⟩,
  -- 360 root lower column 252 · Q9ProfileRows.eval_nonneg for .mix 4 2 2
  ⟨[(252, -1)], 0⟩,
  -- 361 root lower column 253 · Q9ProfileRows.eval_nonneg for .mix 4 3 1
  ⟨[(253, -1)], 0⟩,
  -- 362 root lower column 256 · Q9ProfileRows.eval_nonneg for .mix 7 1 1
  ⟨[(256, -1)], 0⟩,
  -- 363 root lower column 257 · Q9ProfileRows.eval_nonneg for .mix 7 1 2
  ⟨[(257, -1)], 0⟩,
  -- 364 root lower column 258 · Q9ProfileRows.eval_nonneg for .mix 7 1 3
  ⟨[(258, -1)], 0⟩,
  -- 365 root lower column 259 · Q9ProfileRows.eval_nonneg for .mix 7 1 4
  ⟨[(259, -1)], 0⟩,
  -- 366 root lower column 261 · Q9ProfileRows.eval_nonneg for .mix 7 2 1
  ⟨[(261, -1)], 0⟩,
  -- 367 root lower column 262 · Q9ProfileRows.eval_nonneg for .mix 7 2 2
  ⟨[(262, -1)], 0⟩,
  -- 368 root lower column 263 · Q9ProfileRows.eval_nonneg for .mix 7 3 1
  ⟨[(263, -1)], 0⟩,
  -- 369 root lower column 264 · Q9ProfileRows.eval_nonneg for .mix 7 4 1
  ⟨[(264, -1)], 0⟩,
  -- 370 root lower column 266 · Q9ProfileRows.eval_nonneg for .mix 8 1 1
  ⟨[(266, -1)], 0⟩,
  -- 371 root lower column 267 · Q9ProfileRows.eval_nonneg for .mix 8 1 2
  ⟨[(267, -1)], 0⟩,
  -- 372 root lower column 268 · Q9ProfileRows.eval_nonneg for .mix 8 1 3
  ⟨[(268, -1)], 0⟩,
  -- 373 root lower column 269 · Q9ProfileRows.eval_nonneg for .mix 8 1 4
  ⟨[(269, -1)], 0⟩,
  -- 374 root lower column 271 · Q9ProfileRows.eval_nonneg for .mix 8 2 1
  ⟨[(271, -1)], 0⟩,
  -- 375 root lower column 272 · Q9ProfileRows.eval_nonneg for .mix 8 2 2
  ⟨[(272, -1)], 0⟩,
  -- 376 root lower column 273 · Q9ProfileRows.eval_nonneg for .mix 8 3 1
  ⟨[(273, -1)], 0⟩,
  -- 377 root lower column 274 · Q9ProfileRows.eval_nonneg for .mix 8 4 1
  ⟨[(274, -1)], 0⟩,
  -- 378 root lower column 276 · Q9ProfileRows.eval_nonneg for .mix 11 1 1
  ⟨[(276, -1)], 0⟩,
  -- 379 root lower column 277 · Q9ProfileRows.eval_nonneg for .mix 11 1 2
  ⟨[(277, -1)], 0⟩,
  -- 380 root lower column 278 · Q9ProfileRows.eval_nonneg for .mix 11 1 3
  ⟨[(278, -1)], 0⟩,
  -- 381 root lower column 279 · Q9ProfileRows.eval_nonneg for .mix 11 1 4
  ⟨[(279, -1)], 0⟩,
  -- 382 root lower column 281 · Q9ProfileRows.eval_nonneg for .mix 11 2 1
  ⟨[(281, -1)], 0⟩,
  -- 383 root lower column 282 · Q9ProfileRows.eval_nonneg for .mix 11 2 2
  ⟨[(282, -1)], 0⟩,
  -- 384 root lower column 283 · Q9ProfileRows.eval_nonneg for .mix 11 3 1
  ⟨[(283, -1)], 0⟩,
  -- 385 root lower column 286 · Q9ProfileRows.eval_nonneg for .mix 13 1 1
  ⟨[(286, -1)], 0⟩,
  -- 386 root lower column 287 · Q9ProfileRows.eval_nonneg for .mix 13 1 2
  ⟨[(287, -1)], 0⟩,
  -- 387 root lower column 288 · Q9ProfileRows.eval_nonneg for .mix 13 1 3
  ⟨[(288, -1)], 0⟩,
  -- 388 root lower column 289 · Q9ProfileRows.eval_nonneg for .mix 13 1 4
  ⟨[(289, -1)], 0⟩,
  -- 389 root lower column 291 · Q9ProfileRows.eval_nonneg for .mix 13 2 1
  ⟨[(291, -1)], 0⟩,
  -- 390 root lower column 292 · Q9ProfileRows.eval_nonneg for .mix 13 2 2
  ⟨[(292, -1)], 0⟩,
  -- 391 root lower column 293 · Q9ProfileRows.eval_nonneg for .mix 13 3 1
  ⟨[(293, -1)], 0⟩,
  -- 392 root lower column 296 · Q9ProfileRows.eval_nonneg for .mix 14 1 1
  ⟨[(296, -1)], 0⟩,
  -- 393 root lower column 297 · Q9ProfileRows.eval_nonneg for .mix 14 1 2
  ⟨[(297, -1)], 0⟩,
  -- 394 root lower column 298 · Q9ProfileRows.eval_nonneg for .mix 14 1 3
  ⟨[(298, -1)], 0⟩,
  -- 395 root lower column 299 · Q9ProfileRows.eval_nonneg for .mix 14 1 4
  ⟨[(299, -1)], 0⟩,
  -- 396 root lower column 301 · Q9ProfileRows.eval_nonneg for .mix 14 2 1
  ⟨[(301, -1)], 0⟩,
  -- 397 root lower column 302 · Q9ProfileRows.eval_nonneg for .mix 14 2 2
  ⟨[(302, -1)], 0⟩,
  -- 398 root lower column 303 · Q9ProfileRows.eval_nonneg for .mix 14 3 1
  ⟨[(303, -1)], 0⟩,
  -- 399 root lower column 304 · Q9ProfileRows.eval_nonneg for .mix 14 4 1
  ⟨[(304, -1)], 0⟩,
  -- 400 root lower column 305 · Q9ProfileRows.eval_nonneg for .mix 14 5 1
  ⟨[(305, -1)], 0⟩,
  -- 401 root upper column 6 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 6
  ⟨[(6, 1)], 0⟩,
  -- 402 root upper column 9 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 9
  ⟨[(9, 1)], 0⟩,
  -- 403 root upper column 10 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 10
  ⟨[(10, 1)], 0⟩,
  -- 404 root upper column 12 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 12
  ⟨[(12, 1)], 0⟩,
  -- 405 root upper column 15 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 15
  ⟨[(15, 1)], 0⟩,
  -- 406 root upper column 16 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 0
  ⟨[(16, 1)], 0⟩,
  -- 407 root upper column 19 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 3
  ⟨[(19, 1)], 0⟩,
  -- 408 root upper column 21 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 5
  ⟨[(21, 1)], 0⟩,
  -- 409 root upper column 30 · Q9ProfileRows.chosen_upper_mixed for .chosen true 14
  ⟨[(30, 1)], 5⟩
]

private def node10 : Refutation 314 :=
  (.combination [
    (0, 16800), (1, 16800), (3, 16800), (5, 4140), (7, 9624), (9, 7704),
    (10, 2124), (11, 410), (12, 410), (13, 410), (14, 3486), (15, 454),
    (16, 454), (17, 820), (18, 864), (19, 864), (20, 6972), (21, 44),
    (22, 44), (23, 3729), (25, 4592), (26, 454), (27, 454), (28, 864),
    (29, 820), (30, 864), (31, 6972), (32, 4592), (33, 454), (34, 454),
    (35, 864), (36, 864), (37, 820), (38, 6972), (39, 410), (40, 410),
    (42, 2734), (43, 4592), (44, 3032), (45, 3032), (47, 3442), (48, 199),
    (52, 1106), (53, 1106), (54, 2336), (55, 2336), (57, 2380), (58, 3032),
    (59, 3032), (61, 1106), (62, 1106), (63, 2336), (65, 2336), (66, 2380),
    (67, 3032), (68, 3032), (71, 342), (72, 342), (74, 1858), (75, 1858),
    (76, 1858), (77, 4), (78, 3414), (79, 1106), (80, 1106), (82, 2336),
    (83, 2336), (84, 2380), (85, 7704), (86, 3852), (88, 468), (91, 1404),
    (96, 1404), (108, 1404), (119, 1404), (131, 468), (132, 468), (133, 468),
    (134, 468), (135, 1404), (136, 468), (137, 468), (139, 468), (140, 468),
    (141, 468), (142, 468), (143, 468), (144, 468), (145, 468), (146, 468),
    (147, 468), (148, 468), (150, 34200), (151, 1812), (152, 60672), (153, 5484),
    (154, 9828), (156, 58968), (157, 5616), (158, 5616), (159, 2808), (160, 1686),
    (161, 58968), (162, 5616), (163, 5616), (164, 2808), (165, 1686), (166, 936),
    (167, 58968), (168, 5616), (169, 5616), (170, 2808), (171, 86100), (172, 16800),
    (173, 6300), (175, 4212), (176, 4212), (178, 86100), (179, 16800), (180, 6300),
    (182, 4212), (183, 86100), (184, 16800), (185, 6300), (187, 77850), (188, 7470),
    (189, 6300), (190, 3150), (191, 4212), (192, 756), (195, 126), (228, 264),
    (229, 1044), (232, 390), (236, 1044), (239, 390), (241, 1044), (248, 1056),
    (250, 1056), (253, 1056), (261, 4200), (263, 4200), (265, 4200), (267, 1170),
    (268, 366), (269, 366), (270, 366), (272, 936), (280, 1404), (281, 3672),
    (288, 2916), (290, 788), (296, 820), (297, 3243), (299, 44), (300, 44),
    (301, 44), (302, 44), (303, 44), (304, 44), (305, 2423), (306, 1516),
    (307, 1516), (308, 1038), (309, 1516), (310, 2423), (311, 1516), (312, 1038),
    (313, 1516), (314, 1516), (315, 2423), (317, 1038), (320, 936), (321, 936),
    (323, 936), (326, 936), (328, 936), (331, 936), (333, 936), (347, 12312),
    (348, 6156), (350, 4860), (351, 6828), (352, 672), (353, 1344), (356, 5616),
    (357, 2808), (360, 2808), (364, 5616), (365, 2808), (368, 2808), (371, 5616),
    (372, 2808), (375, 2808), (379, 25200), (380, 18900), (381, 12600), (382, 6300),
    (383, 12600), (384, 6300), (387, 25200), (388, 18900), (389, 12600), (390, 6300),
    (391, 12600), (392, 6300), (394, 25200), (395, 18900), (396, 12600), (397, 6300),
    (398, 12600), (399, 6300), (401, 6300), (402, 3150), (405, 3150), (408, 3510),
    (409, 2340), (410, 10732), (411, 11730), (412, 11774), (413, 11774), (414, 11774),
    (415, 4680), (416, 4554), (417, 4554)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node10_checked : check (⟨[(295, 1)], 0⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(224, 1)], 18⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 19⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 20⟩ :: rows) node10 = true :=
  by decide +kernel

private def node11 : Refutation 314 :=
  (.combination [
    (0, 756), (3, 72), (5, 84), (7, 168), (9, 84), (10, 42),
    (20, 18), (45, 18), (49, 18), (55, 18), (65, 18), (85, 84),
    (86, 42), (91, 14), (96, 14), (108, 14), (119, 14), (135, 14),
    (150, 378), (151, 42), (152, 756), (153, 84), (154, 126), (156, 882),
    (157, 84), (158, 84), (159, 42), (161, 882), (162, 84), (163, 84),
    (164, 42), (171, 747), (172, 138), (173, 84), (174, 6), (175, 42),
    (182, 42), (183, 882), (184, 84), (185, 84), (186, 42), (187, 882),
    (188, 84), (189, 84), (190, 42), (191, 42), (192, 42), (195, 7),
    (208, 252), (209, 42), (216, 252), (217, 42), (219, 252), (221, 42),
    (234, 42), (238, 42), (245, 14), (248, 21), (260, 18), (261, 15),
    (280, 14), (281, 42), (347, 168), (348, 84), (350, 42), (351, 84),
    (356, 84), (357, 42), (360, 42), (364, 84), (365, 42), (368, 42),
    (379, 300), (380, 222), (381, 144), (382, 72), (383, 183), (384, 105),
    (385, 66), (394, 84), (395, 42), (398, 42), (401, 84), (402, 42),
    (405, 42), (411, 60), (412, 18), (413, 60), (414, 42), (415, 56),
    (416, 14), (417, 14)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node11_checked : check (⟨[(295, -1)], -1⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(224, 1)], 18⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 19⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 20⟩ :: rows) node11 = true :=
  by decide +kernel

private def node9 : Refutation 314 :=
  .split 295 0 node10 node11

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node9_checked : check (⟨[(285, 1)], 0⟩ :: ⟨[(224, 1)], 18⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 19⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 20⟩ :: rows) node9 = true :=
  Bool.and_eq_true_iff.mpr ⟨node10_checked, node11_checked⟩

private def node12 : Refutation 314 :=
  (.combination [
    (0, 756), (2, 72), (4, 84), (6, 168), (8, 84), (9, 42),
    (19, 18), (44, 18), (48, 18), (54, 18), (64, 18), (84, 84),
    (85, 42), (90, 14), (95, 14), (107, 14), (118, 14), (134, 14),
    (149, 378), (150, 42), (151, 756), (152, 84), (153, 126), (155, 882),
    (156, 84), (157, 84), (158, 42), (170, 747), (171, 138), (172, 84),
    (173, 6), (174, 42), (175, 42), (177, 882), (178, 84), (179, 84),
    (180, 42), (182, 882), (183, 84), (184, 84), (185, 42), (186, 882),
    (187, 84), (188, 84), (189, 42), (190, 42), (191, 42), (194, 7),
    (206, 252), (208, 42), (211, 252), (212, 42), (217, 252), (220, 42),
    (230, 42), (240, 42), (244, 14), (247, 21), (259, 18), (260, 15),
    (279, 14), (280, 42), (346, 168), (347, 84), (349, 42), (350, 84),
    (355, 84), (356, 42), (359, 42), (378, 300), (379, 222), (380, 144),
    (381, 72), (382, 183), (383, 105), (384, 66), (386, 84), (387, 42),
    (390, 42), (393, 84), (394, 42), (397, 42), (400, 84), (401, 42),
    (404, 42), (410, 60), (411, 60), (412, 18), (413, 42), (414, 56),
    (415, 14), (416, 14)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node12_checked : check (⟨[(285, -1)], -1⟩ :: ⟨[(224, 1)], 18⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 19⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 20⟩ :: rows) node12 = true :=
  by decide +kernel

private def node8 : Refutation 314 :=
  .split 285 0 node9 node12

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node8_checked : check (⟨[(224, 1)], 18⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 19⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 20⟩ :: rows) node8 = true :=
  Bool.and_eq_true_iff.mpr ⟨node9_checked, node12_checked⟩

private def node13 : Refutation 314 :=
  (.combination [
    (0, 8139890), (1, 19188582), (3, 14748642), (4, 3551952), (5, 29497284), (7, 14748642),
    (8, 6810492), (12, 1479980), (18, 5625216), (21, 2219970), (23, 2219970), (29, 4278846),
    (30, 2959960), (36, 4278846), (40, 2959960), (41, 2959960), (42, 1479980), (43, 4145236),
    (45, 1479980), (46, 739990), (47, 2665256), (48, 1318886), (49, 1318886), (50, 1479980),
    (51, 739990), (52, 1318886), (53, 2665256), (56, 1479980), (57, 2798866), (59, 1479980),
    (60, 1479980), (61, 1318886), (63, 2665256), (65, 1479980), (66, 2798866), (68, 1479980),
    (71, 1479980), (77, 1479980), (78, 1479980), (80, 1318886), (81, 1318886), (83, 12528672),
    (84, 6810492), (89, 3010154), (90, 170610), (94, 3010154), (100, 170610), (105, 170610),
    (106, 3010154), (107, 170610), (116, 170610), (117, 3010154), (121, 170610), (123, 170610),
    (126, 170610), (133, 3010154), (136, 170610), (147, 170610), (148, 58017492), (149, 443107),
    (150, 127099488), (151, 14748642), (152, 21559134), (154, 74117139), (155, 8550440), (156, 6842300),
    (157, 2806342), (159, 18203754), (160, 3551952), (161, 1331982), (164, 1092312), (165, 15183957),
    (166, 2937756), (167, 1229616), (169, 136985253), (170, 27184350), (171, 12528672), (173, 1630765),
    (174, 4787504), (176, 90535488), (177, 17759760), (178, 7143192), (180, 4066523), (181, 90535488),
    (182, 17759760), (183, 7143192), (185, 143126370), (186, 19188582), (187, 12528672), (188, 2370552),
    (189, 2486987), (194, 6765948), (196, 1127658), (197, 79890), (200, 13315), (206, 3230718),
    (207, 538453), (209, 2937756), (210, 13803102), (211, 2790143), (214, 10572384), (215, 1762064),
    (218, 2937756), (219, 489626), (222, 324159), (224, 1076113), (225, 2854376), (227, 2022988),
    (228, 413908), (231, 2486987), (233, 205753), (234, 4117752), (236, 1787691), (238, 2692740),
    (239, 2330061), (246, 1570765), (250, 790184), (255, 734439), (256, 887988), (257, 734439),
    (258, 2665256), (259, 5239727), (260, 1318886), (261, 4117752), (262, 1318886), (263, 4117752),
    (265, 4439940), (273, 905049), (275, 887988), (277, 905049), (278, 3010154), (279, 6810492),
    (280, 170610), (284, 170610), (289, 1479980), (290, 1479980), (295, 739990), (296, 739990),
    (303, 739990), (304, 739990), (307, 739990), (308, 739990), (313, 739990), (314, 739990),
    (345, 29497284), (346, 14748642), (348, 5682834), (349, 14748642), (354, 10019318), (355, 5983360),
    (356, 1947402), (357, 717786), (358, 5009659), (359, 973701), (362, 5327928), (363, 3995946),
    (364, 2663964), (365, 1331982), (366, 2663964), (367, 1331982), (369, 4406634), (370, 3177018),
    (371, 1947402), (372, 717786), (373, 2203317), (374, 973701), (377, 50114688), (378, 37586016),
    (379, 25057344), (380, 12528672), (381, 28170065), (382, 15641393), (383, 6225442), (385, 28572768),
    (386, 21429576), (387, 14286384), (388, 7143192), (389, 14930760), (390, 7787568), (391, 1288752),
    (392, 28572768), (393, 21429576), (394, 14286384), (395, 7143192), (396, 14930760), (397, 7787568),
    (398, 1288752), (399, 35891376), (400, 25733256), (401, 15575136), (402, 7787568), (403, 23513286),
    (404, 13355166), (405, 11135196), (406, 14447478), (408, 5179930), (409, 12501391), (410, 14339244),
    (411, 13618263), (412, 10692357), (413, 2531559), (414, 2259062), (415, 2088452)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node13_checked : check (⟨[(224, -1)], -19⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 19⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 20⟩ :: rows) node13 = true :=
  by decide +kernel

private def node7 : Refutation 314 :=
  .split 224 18 node8 node13

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node7_checked : check (⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 19⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 20⟩ :: rows) node7 = true :=
  Bool.and_eq_true_iff.mpr ⟨node8_checked, node13_checked⟩

private def node14 : Refutation 314 :=
  (.combination [
    (0, 9521388), (1, 107730), (2, 990330), (3, 35910), (4, 1980660), (6, 990330),
    (7, 505254), (15, 450), (21, 450), (25, 450), (28, 11970), (35, 11970),
    (38, 450), (47, 11970), (48, 11970), (51, 11970), (54, 450), (56, 11970),
    (60, 11970), (65, 11970), (79, 11970), (80, 11970), (82, 1026240), (83, 505254),
    (88, 156448), (93, 156448), (105, 156448), (116, 156448), (132, 156448), (147, 4594482),
    (148, 355287), (149, 9013860), (150, 990330), (151, 1495584), (153, 10475739), (154, 991680),
    (155, 1026240), (156, 485202), (157, 54720), (158, 377055), (159, 35910), (160, 71820),
    (162, 95247), (164, 294462), (165, 21546), (166, 57456), (168, 10668816), (169, 990330),
    (170, 1026240), (171, 505254), (172, 505254), (173, 505254), (175, 10425654), (176, 1026240),
    (177, 1026240), (178, 481314), (179, 505254), (180, 9398628), (181, 928428), (182, 928428),
    (183, 432408), (184, 10610334), (185, 1010508), (186, 1010508), (187, 505254), (189, 500808),
    (190, 55836), (191, 71820), (192, 104744), (194, 63612), (195, 10602), (197, 63612),
    (198, 57456), (199, 20178), (202, 3125916), (206, 520986), (207, 3125916), (210, 520986),
    (211, 3125916), (214, 520986), (215, 27702), (216, 27702), (218, 9234), (219, 5643),
    (220, 10089), (222, 6498), (224, 149967), (233, 450534), (234, 327243), (235, 28044),
    (240, 48906), (241, 5814), (242, 192358), (243, 14409), (244, 17955), (247, 23940),
    (248, 14364), (250, 23940), (253, 450), (259, 11970), (261, 11970), (277, 156448),
    (278, 505254), (280, 13959), (282, 17955), (284, 14364), (286, 19728), (287, 20178),
    (344, 1980660), (345, 990330), (347, 525432), (348, 990330), (353, 1054158), (354, 527079),
    (357, 547680), (358, 20601), (359, 41202), (360, 19926), (361, 107730), (362, 53865),
    (365, 71820), (366, 17955), (367, 35910), (368, 86184), (369, 43092), (372, 64638),
    (373, 21546), (374, 43092), (375, 21546), (376, 1073436), (377, 552450), (378, 31464),
    (379, 15732), (380, 588360), (381, 67374), (382, 103284), (383, 123462), (384, 1153464),
    (385, 608538), (386, 63612), (388, 608538), (389, 63612), (390, 63612), (391, 1055652),
    (392, 559632), (393, 63612), (395, 559632), (396, 63612), (397, 63612), (398, 1010508),
    (399, 505254), (402, 505254), (408, 509016), (409, 497496), (410, 497046), (411, 3762),
    (412, 527467), (413, 226900), (414, 267427), (415, 15732)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node14_checked : check (⟨[(275, -1)], -1⟩ :: ⟨[(224, 1)], 19⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 20⟩ :: rows) node14 = true :=
  by decide +kernel

private def node6 : Refutation 314 :=
  .split 275 0 node7 node14

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node6_checked : check (⟨[(224, 1)], 19⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 20⟩ :: rows) node6 = true :=
  Bool.and_eq_true_iff.mpr ⟨node7_checked, node14_checked⟩

private def node15 : Refutation 314 :=
  (.combination [
    (0, 3528300), (1, 7596942), (2, 1721376), (3, 15193884), (5, 7596942), (6, 3613278),
    (10, 51552), (16, 731250), (19, 103104), (21, 103104), (27, 731250), (28, 103104),
    (34, 731250), (38, 592720), (39, 103104), (40, 51552), (41, 679698), (43, 51552),
    (44, 51552), (45, 628146), (46, 628146), (47, 628146), (48, 51552), (49, 51552),
    (50, 628146), (51, 628146), (52, 489616), (54, 51552), (55, 679698), (57, 51552),
    (58, 51552), (59, 628146), (60, 489616), (61, 628146), (63, 51552), (64, 679698),
    (66, 51552), (69, 541168), (75, 51552), (76, 51552), (77, 489616), (78, 628146),
    (79, 628146), (81, 6495306), (82, 3561726), (84, 17184), (87, 1571638), (88, 110034),
    (89, 17184), (91, 17184), (92, 1571638), (93, 17184), (94, 17184), (95, 17184),
    (97, 17184), (98, 110034), (99, 17184), (100, 17184), (103, 110034), (104, 1571638),
    (105, 110034), (107, 17184), (108, 17184), (109, 17184), (110, 17184), (113, 17184),
    (114, 110034), (115, 1571638), (117, 17184), (118, 17184), (119, 127218), (120, 34368),
    (121, 127218), (123, 17184), (124, 110034), (125, 17184), (126, 17184), (131, 1554454),
    (134, 92850), (145, 92850), (146, 30153912), (148, 66520548), (149, 7596942), (150, 11210220),
    (152, 58222161), (153, 6245952), (154, 5474418), (155, 2429418), (157, 8847828), (158, 1721376),
    (159, 671292), (162, 1102281), (163, 7204383), (164, 1387116), (165, 615582), (167, 74168100),
    (168, 9636036), (169, 6495306), (170, 2305434), (171, 1151601), (172, 1891152), (174, 36027711),
    (175, 6003618), (176, 2862888), (177, 489225), (178, 1827096), (179, 25753986), (180, 5025168),
    (181, 1884438), (183, 73752510), (184, 9220446), (185, 6495306), (186, 1989774), (187, 1048218),
    (188, 2222316), (191, 370386), (192, 978546), (194, 163091), (201, 3140730), (205, 523455),
    (207, 1387116), (208, 3140730), (209, 754641), (212, 3140730), (213, 523455), (216, 1387116),
    (217, 231186), (220, 176415), (223, 1203153), (225, 675495), (226, 1734630), (229, 104691),
    (230, 995079), (231, 716439), (232, 1797069), (234, 1307844), (236, 2305434), (245, 207295),
    (248, 193971), (253, 346779), (254, 430344), (255, 346779), (256, 628146), (257, 1256292),
    (258, 628146), (259, 1256292), (260, 628146), (261, 1256292), (262, 489616), (263, 1571952),
    (267, 319479), (271, 508365), (273, 499080), (275, 188886), (276, 1588822), (277, 3613278),
    (278, 127218), (280, 34368), (282, 127218), (316, 17184), (322, 17184), (327, 17184),
    (332, 17184), (338, 17184), (341, 17184), (342, 34368), (343, 15193884), (344, 7596942),
    (346, 3242892), (347, 7596942), (352, 6939510), (353, 3894510), (354, 849510), (355, 233928),
    (356, 3469755), (357, 424755), (360, 2582064), (361, 1910772), (362, 1239480), (363, 568188),
    (364, 1291032), (365, 619740), (367, 2080674), (368, 1465092), (369, 849510), (370, 233928),
    (371, 1040337), (372, 424755), (375, 12148620), (376, 7958748), (377, 3768876), (378, 1884438),
    (379, 6074310), (380, 1884438), (383, 8516202), (384, 6142539), (385, 3768876), (386, 1884438),
    (387, 4258101), (388, 1884438), (390, 7537752), (391, 5653314), (392, 3768876), (393, 1884438),
    (394, 3768876), (395, 1884438), (397, 14042580), (398, 9537048), (399, 5031516), (400, 2515758),
    (401, 8383860), (402, 3878328), (403, 2725140), (404, 3772050), (406, 2065387), (407, 3664185),
    (408, 4265206), (409, 4201150), (410, 3422272), (411, 967606), (412, 1060456), (413, 967606)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node15_checked : check (⟨[(224, -1)], -20⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 20⟩ :: rows) node15 = true :=
  by decide +kernel

private def node5 : Refutation 314 :=
  .split 224 19 node6 node15

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node5_checked : check (⟨[(234, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 20⟩ :: rows) node5 = true :=
  Bool.and_eq_true_iff.mpr ⟨node6_checked, node15_checked⟩

private def node16 : Refutation 314 :=
  (.combination [
    (0, 13), (4, 4), (5, 2), (80, 4), (81, 2), (86, 1),
    (91, 1), (103, 1), (114, 1), (130, 1), (145, 18), (147, 36),
    (148, 4), (149, 7), (151, 42), (152, 4), (153, 4), (154, 2),
    (166, 42), (167, 4), (168, 4), (169, 2), (170, 2), (172, 2),
    (173, 42), (174, 4), (175, 4), (176, 2), (182, 42), (183, 4),
    (184, 4), (185, 2), (222, 2), (231, 2), (237, 2), (268, 2),
    (275, 1), (342, 25), (343, 18), (344, 11), (345, 4), (346, 21),
    (347, 14), (348, 17), (350, 9), (351, 4), (352, 2), (355, 2),
    (374, 4), (375, 2), (378, 2), (382, 4), (383, 2), (386, 2),
    (396, 4), (397, 2), (400, 2), (406, 2), (410, 1), (411, 1),
    (412, 1)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node16_checked : check (⟨[(234, -1)], -1⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 20⟩ :: rows) node16 = true :=
  by decide +kernel

private def node4 : Refutation 314 :=
  .split 234 0 node5 node16

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node4_checked : check (⟨[(255, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 20⟩ :: rows) node4 = true :=
  Bool.and_eq_true_iff.mpr ⟨node5_checked, node16_checked⟩

private def node17 : Refutation 314 :=
  (.combination [
    (0, 12), (3, 2), (4, 1), (79, 2), (80, 1), (144, 9),
    (150, 21), (151, 2), (152, 2), (153, 1), (155, 21), (156, 2),
    (157, 2), (158, 1), (160, 1), (165, 21), (166, 2), (167, 2),
    (168, 1), (176, 1), (177, 21), (178, 2), (179, 2), (180, 1),
    (181, 21), (182, 2), (183, 2), (184, 1), (197, 6), (198, 1),
    (209, 6), (211, 1), (222, 1), (228, 1), (238, 1), (350, 2),
    (351, 1), (354, 1), (358, 2), (359, 1), (362, 1), (373, 2),
    (374, 1), (377, 1), (388, 2), (389, 1), (392, 1), (395, 2),
    (396, 1), (399, 1), (404, 1), (407, 1)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node17_checked : check (⟨[(255, -1)], -1⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 20⟩ :: rows) node17 = true :=
  by decide +kernel

private def node3 : Refutation 314 :=
  .split 255 0 node4 node17

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node3_checked : check (⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 20⟩ :: rows) node3 = true :=
  Bool.and_eq_true_iff.mpr ⟨node4_checked, node17_checked⟩

private def node18 : Refutation 314 :=
  (.combination [
    (0, 276802), (2, 23156), (3, 9766), (4, 554), (5, 554), (6, 554),
    (7, 3390), (8, 554), (9, 554), (11, 1108), (12, 1108), (13, 6390),
    (15, 1108), (16, 3978), (18, 5282), (19, 554), (20, 554), (21, 1108),
    (23, 1108), (24, 6390), (25, 5282), (26, 554), (27, 554), (28, 1108),
    (29, 1108), (31, 6390), (32, 554), (33, 554), (35, 2374), (36, 5282),
    (37, 2446), (38, 2446), (39, 390), (40, 2282), (41, 588), (42, 718),
    (43, 718), (44, 718), (45, 1892), (46, 1892), (47, 1108), (48, 1108),
    (50, 1498), (51, 2446), (52, 2446), (53, 390), (54, 1892), (55, 1892),
    (56, 1108), (58, 1108), (59, 1498), (60, 2446), (61, 2446), (62, 390),
    (64, 462), (65, 462), (67, 2908), (68, 2908), (69, 2908), (71, 3298),
    (72, 1892), (73, 1892), (75, 1108), (76, 1108), (77, 1498), (78, 22856),
    (79, 11728), (80, 50), (81, 184), (82, 150), (83, 100), (84, 5639),
    (87, 100), (89, 5789), (93, 100), (95, 50), (98, 150), (99, 100),
    (101, 5639), (103, 100), (105, 50), (108, 150), (109, 100), (112, 5639),
    (113, 50), (119, 100), (121, 50), (124, 84), (125, 134), (126, 34),
    (127, 84), (128, 5639), (129, 134), (130, 184), (132, 84), (133, 134),
    (134, 134), (135, 184), (136, 84), (137, 134), (138, 184), (139, 234),
    (140, 134), (141, 184), (143, 103818), (144, 1362), (145, 224115), (146, 39467),
    (147, 40373), (149, 243138), (150, 23156), (151, 23156), (152, 11578), (153, 1362),
    (158, 1362), (159, 918), (164, 253074), (165, 30884), (166, 22604), (167, 8818),
    (168, 11980), (169, 7026), (171, 142740), (172, 20376), (173, 12096), (174, 3564),
    (175, 4818), (176, 215526), (177, 27308), (178, 19028), (179, 7030), (180, 239292),
    (181, 22814), (182, 22304), (183, 11152), (184, 2610), (199, 64644), (202, 10774),
    (203, 13248), (205, 13248), (206, 4416), (209, 13248), (210, 2208), (220, 5904),
    (223, 4162), (227, 5254), (229, 4812), (231, 1908), (234, 1512), (235, 1788),
    (237, 4858), (247, 5437), (248, 6545), (254, 3312), (256, 3312), (258, 3312),
    (260, 510), (265, 468), (267, 100), (268, 404), (269, 100), (270, 404),
    (271, 100), (272, 404), (273, 5739), (281, 2998), (283, 1044), (289, 1108),
    (290, 1694), (298, 1304), (301, 1800), (303, 1304), (305, 1800), (308, 1304),
    (310, 1800), (311, 100), (312, 100), (313, 468), (314, 368), (315, 100),
    (316, 468), (317, 100), (318, 100), (319, 468), (320, 100), (321, 468),
    (322, 100), (323, 100), (324, 468), (325, 100), (326, 468), (327, 100),
    (328, 100), (330, 100), (331, 100), (332, 100), (333, 100), (334, 100),
    (336, 100), (337, 100), (340, 144275), (341, 103902), (342, 63529), (343, 23156),
    (344, 104808), (345, 64435), (346, 65341), (347, 25874), (349, 23156), (350, 11578),
    (353, 11578), (372, 37508), (373, 23722), (374, 9936), (375, 4968), (376, 18754),
    (377, 4968), (380, 27000), (381, 18468), (382, 9936), (383, 4968), (384, 13500),
    (385, 4968), (387, 33932), (388, 21934), (389, 9936), (390, 4968), (391, 16966),
    (392, 4968), (394, 22304), (395, 11152), (398, 11152), (401, 1530), (402, 1020),
    (403, 10650), (404, 20176), (405, 15012), (406, 12804), (407, 10596), (408, 7451),
    (409, 7451), (410, 7451)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node18_checked : check (⟨[(235, -1)], -1⟩ :: ⟨[(224, 1)], 20⟩ :: rows) node18 = true :=
  by decide +kernel

private def node2 : Refutation 314 :=
  .split 235 0 node3 node18

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node2_checked : check (⟨[(224, 1)], 20⟩ :: rows) node2 = true :=
  Bool.and_eq_true_iff.mpr ⟨node3_checked, node18_checked⟩

private def node19 : Refutation 314 :=
  (.combination [
    (0, 112), (1, 170), (2, 113), (6, 28), (12, 92), (15, 56),
    (17, 56), (23, 92), (24, 56), (30, 92), (34, 56), (35, 56),
    (36, 28), (37, 64), (39, 28), (40, 28), (41, 36), (42, 36),
    (43, 36), (44, 28), (45, 28), (46, 36), (47, 36), (50, 28),
    (51, 64), (53, 28), (54, 28), (55, 36), (57, 36), (59, 28),
    (60, 64), (62, 28), (65, 28), (71, 28), (72, 28), (74, 36),
    (75, 36), (77, 170), (78, 85), (142, 765), (143, 56), (144, 1764),
    (145, 168), (146, 168), (147, 84), (148, 1785), (149, 170), (150, 170),
    (151, 85), (152, 56), (157, 56), (163, 1977), (164, 362), (165, 170),
    (166, 13), (167, 84), (168, 85), (170, 1977), (171, 362), (172, 170),
    (173, 13), (174, 29), (175, 1977), (176, 362), (177, 170), (178, 13),
    (179, 1869), (180, 254), (181, 170), (182, 29), (183, 28), (197, 114),
    (200, 222), (201, 56), (202, 114), (204, 228), (205, 57), (208, 6),
    (209, 1), (219, 29), (220, 1), (222, 27), (228, 57), (230, 28),
    (233, 29), (252, 36), (253, 72), (254, 36), (255, 72), (256, 36),
    (257, 72), (259, 56), (265, 28), (267, 28), (269, 28), (271, 28),
    (280, 28), (285, 28), (286, 28), (287, 28), (339, 168), (340, 84),
    (343, 84), (348, 170), (349, 85), (352, 85), (371, 602), (372, 445),
    (373, 288), (374, 144), (375, 325), (376, 168), (377, 48), (379, 602),
    (380, 445), (381, 288), (382, 144), (383, 325), (384, 168), (385, 48),
    (386, 602), (387, 445), (388, 288), (389, 144), (390, 325), (391, 168),
    (392, 48), (393, 506), (394, 365), (395, 224), (396, 112), (397, 337),
    (398, 196), (399, 168), (400, 196), (402, 112), (403, 276), (404, 241),
    (405, 185), (406, 184)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node19_checked : check (⟨[(224, -1)], -21⟩ :: rows) node19 = true :=
  by decide +kernel

private def certificate : Refutation 314 :=
  .split 224 20 node2 node19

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
  | false => {0, 3, 5}
  | true => {6, 9, 10, 12, 15}

private def exposures : List (Bool × Q9MonochromaticProfiles.Mask) := [(false, 0), (false, 3), (false, 5), (true, 6), (true, 9), (true, 10), (true, 12), (true, 15)]

private def columns : Vector Q9ProfileRows.Variable 314 :=
  ⟨profileColumns layout exposures, by decide +kernel⟩

private def specs : List Spec := [
  .chosenSum false true,
  .oppositeSum false true,
  .edgeSum false 0 true,
  .edgeSum false 1 true,
  .edgeSum false 2 true,
  .edgeSum false 3 true,
  .chosenDegree false 0 false,
  .oppositeDegree false 0 true,
  .edgeTarget false 0 0,
  .edgeTarget false 0 1,
  .edgeTarget false 0 2,
  .edgeTarget false 0 3,
  .chosenDegree false 1 false,
  .oppositeDegree false 1 true,
  .edgeTarget false 1 3,
  .oppositeDegree false 2 false,
  .edgeTarget false 2 3,
  .chosenDegree false 3 false,
  .oppositeDegree false 3 true,
  .edgeTarget false 3 0,
  .edgeTarget false 3 1,
  .edgeTarget false 3 2,
  .edgeTarget false 3 3,
  .edgeTarget false 4 3,
  .chosenDegree false 5 false,
  .oppositeDegree false 5 true,
  .edgeTarget false 5 0,
  .edgeTarget false 5 1,
  .edgeTarget false 5 2,
  .edgeTarget false 5 3,
  .chosenDegree false 6 true,
  .oppositeDegree false 6 true,
  .edgeSource false 6 2,
  .edgeSource false 6 3,
  .edgeTarget false 7 3,
  .chosenDegree false 8 true,
  .oppositeDegree false 8 false,
  .edgeSource false 8 3,
  .chosenDegree false 9 true,
  .oppositeDegree false 9 false,
  .edgeSource false 9 0,
  .edgeSource false 9 1,
  .edgeSource false 9 2,
  .chosenDegree false 10 true,
  .oppositeDegree false 10 false,
  .edgeSource false 10 0,
  .edgeSource false 10 1,
  .edgeSource false 10 2,
  .edgeSource false 10 3,
  .chosenDegree false 11 true,
  .oppositeDegree false 11 false,
  .edgeSource false 11 3,
  .chosenDegree false 12 true,
  .oppositeDegree false 12 false,
  .edgeSource false 12 0,
  .edgeSource false 12 1,
  .edgeSource false 12 2,
  .edgeSource false 12 3,
  .chosenDegree false 13 true,
  .oppositeDegree false 13 false,
  .edgeSource false 13 3,
  .chosenDegree false 14 true,
  .chosenDegree false 14 false,
  .oppositeDegree false 14 true,
  .oppositeDegree false 14 false,
  .edgeTarget false 14 0,
  .edgeTarget false 14 1,
  .edgeTarget false 14 2,
  .edgeSource false 14 3,
  .edgeTarget false 14 3,
  .chosenDegree false 15 true,
  .oppositeDegree false 15 false,
  .edgeSource false 15 0,
  .edgeSource false 15 1,
  .edgeSource false 15 2,
  .edgeSource false 15 3,
  .chosenSum true true,
  .oppositeSum true true,
  .freeSum true true,
  .edgeSum true 3 false,
  .chosenDegree true 0 true,
  .oppositeDegree true 0 false,
  .edgeSource true 0 0,
  .edgeSource true 0 1,
  .edgeSource true 0 2,
  .chosenDegree true 1 true,
  .chosenDegree true 1 false,
  .oppositeDegree true 1 false,
  .edgeTarget true 1 0,
  .edgeTarget true 1 1,
  .edgeTarget true 1 2,
  .chosenDegree true 2 true,
  .chosenDegree true 2 false,
  .oppositeDegree true 2 false,
  .edgeTarget true 2 0,
  .edgeTarget true 2 1,
  .chosenDegree true 3 true,
  .oppositeDegree true 3 false,
  .edgeSource true 3 0,
  .edgeSource true 3 1,
  .edgeSource true 3 2,
  .chosenDegree true 4 true,
  .chosenDegree true 4 false,
  .oppositeDegree true 4 false,
  .edgeTarget true 4 0,
  .edgeTarget true 4 2,
  .chosenDegree true 5 true,
  .oppositeDegree true 5 false,
  .edgeSource true 5 0,
  .edgeSource true 5 1,
  .edgeSource true 5 2,
  .chosenDegree true 6 true,
  .chosenDegree true 6 false,
  .oppositeDegree true 6 true,
  .edgeTarget true 6 0,
  .edgeTarget true 6 1,
  .edgeTarget true 6 2,
  .chosenDegree true 7 true,
  .chosenDegree true 7 false,
  .oppositeDegree true 7 false,
  .edgeTarget true 7 1,
  .edgeTarget true 7 2,
  .chosenDegree true 8 false,
  .oppositeDegree true 8 true,
  .chosenDegree true 9 false,
  .oppositeDegree true 9 true,
  .edgeTarget true 9 3,
  .chosenDegree true 10 false,
  .oppositeDegree true 10 true,
  .edgeTarget true 10 3,
  .chosenDegree true 11 false,
  .oppositeDegree true 11 true,
  .chosenDegree true 12 false,
  .oppositeDegree true 12 true,
  .chosenDegree true 13 false,
  .oppositeDegree true 13 true,
  .chosenDegree true 14 false,
  .oppositeDegree true 14 true,
  .chosenDegree true 15 false,
  .oppositeDegree true 15 true,
  .edgeTarget true 15 3,
  .directionSum true,
  .totalCap 0,
  .mixedOneHot 1 false,
  .mixedChosen false 1 false,
  .mixedChosen true 1 false,
  .mixedOpposite 1,
  .mixedOneHot 2 false,
  .mixedChosen false 2 false,
  .mixedChosen true 2 false,
  .mixedOpposite 2,
  .totalCap 3,
  .mixedOneHot 4 false,
  .mixedChosen false 4 false,
  .mixedChosen true 4 false,
  .mixedOpposite 4,
  .totalCap 5,
  .totalCap 6,
  .mixedOneHot 7 false,
  .mixedChosen false 7 false,
  .mixedChosen true 7 false,
  .mixedOpposite 7,
  .mixedOneHot 8 false,
  .mixedChosen false 8 false,
  .mixedChosen true 8 false,
  .mixedOpposite 8,
  .totalCap 9,
  .totalCap 10,
  .exposedJoint true 10,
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
  .exposureLink false 0 0,
  .exposureLink false 0 1,
  .exposureLink false 0 2,
  .exposureCap false 0,
  .exposureLink false 3 1,
  .exposureLink false 3 3,
  .exposureCap false 3,
  .exposureLink false 5 2,
  .exposureLink false 5 3,
  .exposureLink false 5 1,
  .exposureCap false 5,
  .exposureLink true 6 1,
  .exposureCap true 6,
  .exposureLink true 9 0,
  .exposureLink true 9 3,
  .exposureLink true 9 1,
  .exposureLink true 9 2,
  .exposureCap true 9,
  .exposureLink true 10 1,
  .exposureLink true 10 3,
  .exposureLink true 10 0,
  .exposureCap true 10,
  .exposureLink true 12 2,
  .exposureLink true 12 3,
  .exposureLink true 12 0,
  .exposureCap true 12,
  .exposureLink true 15 2,
  .exposureLink true 15 1,
  .exposureLink true 15 3,
  .exposureCap true 15,
  .midpointBank 0 6 2 1 2,
  .midpointBank 5 6 4 0 1,
  .midpointBank 5 12 4 0 3,
  .midpointBank 5 15 7 1 3,
  .midpointJoint 0 6 2 1 2,
  .midpointJoint 0 6 4 2 1,
  .midpointJoint 0 9 1 0 3,
  .midpointJoint 0 10 2 1 3,
  .midpointJoint 0 12 4 2 3,
  .midpointJoint 3 6 7 2 0,
  .midpointJoint 3 9 1 1 3,
  .midpointJoint 3 9 11 3 1,
  .midpointJoint 3 10 11 3 0,
  .midpointJoint 3 15 11 3 2,
  .midpointJoint 3 15 7 2 3,
  .midpointJoint 5 6 4 0 1,
  .midpointJoint 5 6 7 1 0,
  .midpointJoint 5 9 1 2 3,
  .midpointJoint 5 9 13 3 2,
  .midpointJoint 5 12 4 0 3,
  .midpointJoint 5 12 13 3 0,
  .midpointJoint 5 15 13 3 1,
  .midpointJoint 5 15 7 1 3,
  .crossOpposite false 0 0,
  .crossOpposite false 0 1,
  .crossOpposite false 0 2,
  .crossOpposite false 0 3,
  .crossOpposite false 3 1,
  .crossOpposite false 3 3,
  .crossOpposite false 5 1,
  .crossOpposite false 5 2,
  .crossOpposite false 5 3,
  .mixedFree false 1,
  .mixedFiveOpposite false 1,
  .mixedFree false 2,
  .receiver false 2,
  .receiver false 4,
  .receiver false 7,
  .mixedFree false 8,
  .receiver false 8,
  .mixedFree false 11,
  .receiver false 11,
  .mixedFree false 13,
  .receiver false 13,
  .mixedFree false 14,
  .receiver false 14,
  .exposedForeign false 0 0,
  .exposedForeign false 3 0,
  .exposedForeign false 5 0,
  .crossOpposite true 6 0,
  .edgeOverlap true 6 3,
  .crossOpposite true 9 3,
  .edgeOverlap true 10 2,
  .crossOpposite true 10 3,
  .edgeOverlap true 12 1,
  .crossOpposite true 12 3,
  .edgeOverlap true 15 0,
  .crossOpposite true 15 3,
  .mixedFree true 1,
  .receiver true 1,
  .mixedFree true 2,
  .receiver true 2,
  .mixedFree true 4,
  .receiver true 4,
  .mixedFree true 7,
  .receiver true 7,
  .exposedForeign true 6 0,
  .nonneg (.chosen false 6),
  .chosenLowerMixed false 14,
  .nonneg (.opposite false 12),
  .nonneg (.opposite false 15),
  .nonneg (.opposite true 0),
  .nonneg (.opposite true 3),
  .nonneg (.opposite true 5),
  .nonneg (.free false 6),
  .nonneg (.free false 9),
  .nonneg (.free false 10),
  .nonneg (.edge false 2 0),
  .nonneg (.edge false 2 1),
  .nonneg (.edge false 4 0),
  .nonneg (.edge false 4 2),
  .nonneg (.edge false 7 1),
  .nonneg (.edge false 7 2),
  .nonneg (.edge false 8 0),
  .nonneg (.edge false 8 1),
  .nonneg (.edge false 8 2),
  .nonneg (.edge false 10 2),
  .nonneg (.edge false 11 0),
  .nonneg (.edge false 11 1),
  .nonneg (.edge false 11 2),
  .nonneg (.edge false 12 1),
  .nonneg (.edge false 13 0),
  .nonneg (.edge false 13 1),
  .nonneg (.edge false 13 2),
  .nonneg (.edge false 14 2),
  .nonneg (.edge false 15 0),
  .nonneg (.edge true 0 1),
  .nonneg (.edge true 0 2),
  .nonneg (.edge true 0 3),
  .nonneg (.edge true 1 3),
  .nonneg (.edge true 2 2),
  .nonneg (.edge true 2 3),
  .nonneg (.edge true 3 0),
  .nonneg (.edge true 3 2),
  .nonneg (.edge true 3 3),
  .nonneg (.edge true 4 1),
  .nonneg (.edge true 4 3),
  .nonneg (.edge true 5 0),
  .nonneg (.edge true 5 1),
  .nonneg (.edge true 5 3),
  .nonneg (.edge true 7 0),
  .nonneg (.edge true 7 3),
  .nonneg (.edge true 8 1),
  .nonneg (.edge true 8 2),
  .nonneg (.edge true 8 3),
  .nonneg (.edge true 9 0),
  .nonneg (.edge true 9 1),
  .nonneg (.edge true 9 2),
  .nonneg (.edge true 11 0),
  .nonneg (.edge true 11 2),
  .nonneg (.edge true 11 3),
  .nonneg (.edge true 13 0),
  .nonneg (.edge true 13 1),
  .nonneg (.edge true 13 3),
  .nonneg (.edge true 14 3),
  .nonneg (.mix 1 1 1),
  .nonneg (.mix 1 1 2),
  .nonneg (.mix 1 1 3),
  .nonneg (.mix 1 1 4),
  .nonneg (.mix 1 2 1),
  .nonneg (.mix 1 2 2),
  .nonneg (.mix 1 3 1),
  .nonneg (.mix 1 4 1),
  .nonneg (.mix 1 5 1),
  .nonneg (.mix 2 1 1),
  .nonneg (.mix 2 1 2),
  .nonneg (.mix 2 1 3),
  .nonneg (.mix 2 1 4),
  .nonneg (.mix 2 2 1),
  .nonneg (.mix 2 2 2),
  .nonneg (.mix 2 3 1),
  .nonneg (.mix 2 4 1),
  .nonneg (.mix 4 1 1),
  .nonneg (.mix 4 1 2),
  .nonneg (.mix 4 1 3),
  .nonneg (.mix 4 1 4),
  .nonneg (.mix 4 2 1),
  .nonneg (.mix 4 2 2),
  .nonneg (.mix 4 3 1),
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
  .nonneg (.mix 8 2 1),
  .nonneg (.mix 8 2 2),
  .nonneg (.mix 8 3 1),
  .nonneg (.mix 8 4 1),
  .nonneg (.mix 11 1 1),
  .nonneg (.mix 11 1 2),
  .nonneg (.mix 11 1 3),
  .nonneg (.mix 11 1 4),
  .nonneg (.mix 11 2 1),
  .nonneg (.mix 11 2 2),
  .nonneg (.mix 11 3 1),
  .nonneg (.mix 13 1 1),
  .nonneg (.mix 13 1 2),
  .nonneg (.mix 13 1 3),
  .nonneg (.mix 13 1 4),
  .nonneg (.mix 13 2 1),
  .nonneg (.mix 13 2 2),
  .nonneg (.mix 13 3 1),
  .nonneg (.mix 14 1 1),
  .nonneg (.mix 14 1 2),
  .nonneg (.mix 14 1 3),
  .nonneg (.mix 14 1 4),
  .nonneg (.mix 14 2 1),
  .nonneg (.mix 14 2 2),
  .nonneg (.mix 14 3 1),
  .nonneg (.mix 14 4 1),
  .nonneg (.mix 14 5 1),
  .chosenZero false 6,
  .chosenZero false 9,
  .chosenZero false 10,
  .chosenZero false 12,
  .chosenZero false 15,
  .chosenZero true 0,
  .chosenZero true 3,
  .chosenZero true 5,
  .chosenUpperMixed true 14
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

end Q9DisconnectedEightReplay60
