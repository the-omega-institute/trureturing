/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9DisconnectedEightReplay65
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact integer refutation for a disconnected eight-pure representative. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9IntegerProfileReplay
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9DisconnectedRowCatalogue

-- Generated from disconnected-exact.jsonl line 65 by generate.py.
-- Pure false masks [0, 3, 6, 9] and pure true masks [5, 10, 12, 15].
-- Row comments name the source and its explicit colour, mask and axis arguments.
-- Lean checks the annotations against the exact sparse rows and layout.

/-! Verified row and integer certificates for a transverse orbit representative. -/

set_option autoImplicit false

namespace Q9DisconnectedEightReplay65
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
  -- 5 matrix[7] upper · Q9ProfileRows.chosen_degree(false, 0) [equality, left ≤ right]
  ⟨[(0, 3), (64, -1), (96, -1), (97, -1), (98, -1), (99, -1)], 0⟩,
  -- 6 matrix[25] lower · Q9ProfileRows.chosen_degree(false, 1) [equality, right ≤ left]
  ⟨[(1, -3), (65, 1), (100, 1), (101, 1), (102, 1), (103, 1)], 0⟩,
  -- 7 matrix[26] lower · Q9ProfileRows.opposite_degree(false, 1) [equality, right ≤ left]
  ⟨[(33, -3), (65, 1), (96, 1), (109, 1), (118, 1), (135, 1)], 0⟩,
  -- 8 matrix[43] lower · Q9ProfileRows.chosen_degree(false, 2) [equality, right ≤ left]
  ⟨[(2, -3), (66, 1), (104, 1), (105, 1), (106, 1), (107, 1)], 0⟩,
  -- 9 matrix[44] lower · Q9ProfileRows.opposite_degree(false, 2) [equality, right ≤ left]
  ⟨[(34, -3), (66, 1), (97, 1), (108, 1), (122, 1), (139, 1)], 0⟩,
  -- 10 matrix[61] upper · Q9ProfileRows.chosen_degree(false, 3) [equality, left ≤ right]
  ⟨[(3, 3), (67, -1), (108, -1), (109, -1), (110, -1), (111, -1)], 0⟩,
  -- 11 matrix[80] lower · Q9ProfileRows.opposite_degree(false, 4) [equality, right ≤ left]
  ⟨[(36, -3), (68, 1), (98, 1), (116, 1), (121, 1), (147, 1)], 0⟩,
  -- 12 matrix[82] upper · Q9ProfileRows.edge_target(false, 4, 0)
  ⟨[(37, -1), (112, 1)], 0⟩,
  -- 13 matrix[97] lower · Q9ProfileRows.chosen_degree(false, 5) [equality, right ≤ left]
  ⟨[(5, -3), (69, 1), (116, 1), (117, 1), (118, 1), (119, 1)], 0⟩,
  -- 14 matrix[98] upper · Q9ProfileRows.opposite_degree(false, 5) [equality, left ≤ right]
  ⟨[(37, 3), (69, -1), (102, -1), (112, -1), (125, -1), (151, -1)], 0⟩,
  -- 15 matrix[111] upper · Q9ProfileRows.edge_source(false, 5, 3)
  ⟨[(5, -1), (119, 1)], 0⟩,
  -- 16 matrix[115] upper · Q9ProfileRows.chosen_degree(false, 6) [equality, left ≤ right]
  ⟨[(6, 3), (70, -1), (120, -1), (121, -1), (122, -1), (123, -1)], 0⟩,
  -- 17 matrix[116] lower · Q9ProfileRows.opposite_degree(false, 6) [equality, right ≤ left]
  ⟨[(38, -3), (70, 1), (106, 1), (113, 1), (124, 1), (155, 1)], 0⟩,
  -- 18 matrix[130] upper · Q9ProfileRows.edge_target(false, 6, 3)
  ⟨[(46, -1), (123, 1)], 0⟩,
  -- 19 matrix[134] lower · Q9ProfileRows.opposite_degree(false, 7) [equality, right ≤ left]
  ⟨[(39, -3), (71, 1), (110, 1), (117, 1), (120, 1), (159, 1)], 0⟩,
  -- 20 matrix[140] upper · Q9ProfileRows.edge_target(false, 7, 1)
  ⟨[(37, -1), (125, 1)], 0⟩,
  -- 21 matrix[152] lower · Q9ProfileRows.opposite_degree(false, 8) [equality, right ≤ left]
  ⟨[(40, -3), (72, 1), (99, 1), (132, 1), (137, 1), (146, 1)], 0⟩,
  -- 22 matrix[158] upper · Q9ProfileRows.edge_target(false, 8, 1)
  ⟨[(42, -1), (129, 1)], 0⟩,
  -- 23 matrix[169] upper · Q9ProfileRows.chosen_degree(false, 9) [equality, left ≤ right]
  ⟨[(9, 3), (73, -1), (132, -1), (133, -1), (134, -1), (135, -1)], 0⟩,
  -- 24 matrix[170] lower · Q9ProfileRows.opposite_degree(false, 9) [equality, right ≤ left]
  ⟨[(41, -3), (73, 1), (103, 1), (128, 1), (141, 1), (150, 1)], 0⟩,
  -- 25 matrix[180] upper · Q9ProfileRows.edge_target(false, 9, 2)
  ⟨[(45, -1), (134, 1)], 0⟩,
  -- 26 matrix[187] lower · Q9ProfileRows.chosen_degree(false, 10) [equality, right ≤ left]
  ⟨[(10, -3), (74, 1), (136, 1), (137, 1), (138, 1), (139, 1)], 0⟩,
  -- 27 matrix[188] upper · Q9ProfileRows.opposite_degree(false, 10) [equality, left ≤ right]
  ⟨[(42, 3), (74, -1), (107, -1), (129, -1), (140, -1), (154, -1)], 0⟩,
  -- 28 matrix[197] upper · Q9ProfileRows.edge_source(false, 10, 2)
  ⟨[(10, -1), (138, 1)], 0⟩,
  -- 29 matrix[206] lower · Q9ProfileRows.opposite_degree(false, 11) [equality, right ≤ left]
  ⟨[(43, -3), (75, 1), (111, 1), (133, 1), (136, 1), (158, 1)], 0⟩,
  -- 30 matrix[208] upper · Q9ProfileRows.edge_target(false, 11, 0)
  ⟨[(42, -1), (140, 1)], 0⟩,
  -- 31 matrix[223] lower · Q9ProfileRows.chosen_degree(false, 12) [equality, right ≤ left]
  ⟨[(12, -3), (76, 1), (144, 1), (145, 1), (146, 1), (147, 1)], 0⟩,
  -- 32 matrix[225] upper · Q9ProfileRows.edge_source(false, 12, 0)
  ⟨[(12, -1), (144, 1)], 0⟩,
  -- 33 matrix[229] upper · Q9ProfileRows.edge_source(false, 12, 1)
  ⟨[(12, -1), (145, 1)], 0⟩,
  -- 34 matrix[241] lower · Q9ProfileRows.chosen_degree(false, 13) [equality, right ≤ left]
  ⟨[(13, -3), (77, 1), (148, 1), (149, 1), (150, 1), (151, 1)], 0⟩,
  -- 35 matrix[242] upper · Q9ProfileRows.opposite_degree(false, 13) [equality, left ≤ right]
  ⟨[(45, 3), (77, -1), (119, -1), (134, -1), (144, -1), (157, -1)], 0⟩,
  -- 36 matrix[259] lower · Q9ProfileRows.chosen_degree(false, 14) [equality, right ≤ left]
  ⟨[(14, -3), (78, 1), (152, 1), (153, 1), (154, 1), (155, 1)], 0⟩,
  -- 37 matrix[260] upper · Q9ProfileRows.opposite_degree(false, 14) [equality, left ≤ right]
  ⟨[(46, 3), (78, -1), (123, -1), (138, -1), (145, -1), (156, -1)], 0⟩,
  -- 38 matrix[277] lower · Q9ProfileRows.chosen_degree(false, 15) [equality, right ≤ left]
  ⟨[(15, -3), (79, 1), (156, 1), (157, 1), (158, 1), (159, 1)], 0⟩,
  -- 39 matrix[279] upper · Q9ProfileRows.edge_source(false, 15, 0)
  ⟨[(15, -1), (156, 1)], 0⟩,
  -- 40 matrix[283] upper · Q9ProfileRows.edge_source(false, 15, 1)
  ⟨[(15, -1), (157, 1)], 0⟩,
  -- 41 matrix[295] lower · Q9ProfileRows.chosen_sum(true) [equality, right ≤ left]
  ⟨[(16, -1), (17, -1), (18, -1), (19, -1), (20, -1), (21, -1), (22, -1), (23, -1), (24, -1), (25, -1), (26, -1), (27, -1), (28, -1), (29, -1), (30, -1), (31, -1), (225, 3)], 0⟩,
  -- 42 matrix[296] lower · Q9ProfileRows.opposite_sum(true) [equality, right ≤ left]
  ⟨[(48, -1), (49, -1), (50, -1), (51, -1), (52, -1), (53, -1), (54, -1), (55, -1), (56, -1), (57, -1), (58, -1), (59, -1), (60, -1), (61, -1), (62, -1), (63, -1), (225, 3)], 0⟩,
  -- 43 matrix[297] upper · Q9ProfileRows.free_sum(true) [equality, left ≤ right]
  ⟨[(80, 1), (81, 1), (82, 1), (83, 1), (84, 1), (85, 1), (86, 1), (87, 1), (88, 1), (89, 1), (90, 1), (91, 1), (92, 1), (93, 1), (94, 1), (95, 1), (225, -5)], 0⟩,
  -- 44 matrix[298] lower · Q9ProfileRows.edge_sum(true, 0) [equality, right ≤ left]
  ⟨[(160, -1), (164, -1), (168, -1), (172, -1), (176, -1), (180, -1), (184, -1), (188, -1), (192, -1), (196, -1), (200, -1), (204, -1), (208, -1), (212, -1), (216, -1), (220, -1), (225, 1)], 0⟩,
  -- 45 matrix[299] lower · Q9ProfileRows.edge_sum(true, 1) [equality, right ≤ left]
  ⟨[(161, -1), (165, -1), (169, -1), (173, -1), (177, -1), (181, -1), (185, -1), (189, -1), (193, -1), (197, -1), (201, -1), (205, -1), (209, -1), (213, -1), (217, -1), (221, -1), (225, 1)], 0⟩,
  -- 46 matrix[300] lower · Q9ProfileRows.edge_sum(true, 2) [equality, right ≤ left]
  ⟨[(162, -1), (166, -1), (170, -1), (174, -1), (178, -1), (182, -1), (186, -1), (190, -1), (194, -1), (198, -1), (202, -1), (206, -1), (210, -1), (214, -1), (218, -1), (222, -1), (225, 1)], 0⟩,
  -- 47 matrix[301] lower · Q9ProfileRows.edge_sum(true, 3) [equality, right ≤ left]
  ⟨[(163, -1), (167, -1), (171, -1), (175, -1), (179, -1), (183, -1), (187, -1), (191, -1), (195, -1), (199, -1), (203, -1), (207, -1), (211, -1), (215, -1), (219, -1), (223, -1), (225, 1)], 0⟩,
  -- 48 matrix[302] lower · Q9ProfileRows.chosen_degree(true, 0) [equality, right ≤ left]
  ⟨[(16, -3), (80, 1), (160, 1), (161, 1), (162, 1), (163, 1)], 0⟩,
  -- 49 matrix[303] lower · Q9ProfileRows.opposite_degree(true, 0) [equality, right ≤ left]
  ⟨[(48, -3), (80, 1), (164, 1), (169, 1), (178, 1), (195, 1)], 0⟩,
  -- 50 matrix[304] upper · Q9ProfileRows.edge_source(true, 0, 0)
  ⟨[(16, -1), (160, 1)], 0⟩,
  -- 51 matrix[312] upper · Q9ProfileRows.edge_source(true, 0, 2)
  ⟨[(16, -1), (162, 1)], 0⟩,
  -- 52 matrix[316] upper · Q9ProfileRows.edge_source(true, 0, 3)
  ⟨[(16, -1), (163, 1)], 0⟩,
  -- 53 matrix[321] upper · Q9ProfileRows.opposite_degree(true, 1) [equality, left ≤ right]
  ⟨[(49, 3), (81, -1), (160, -1), (173, -1), (182, -1), (199, -1)], 0⟩,
  -- 54 matrix[330] upper · Q9ProfileRows.edge_source(true, 1, 2)
  ⟨[(17, -1), (166, 1)], 0⟩,
  -- 55 matrix[335] upper · Q9ProfileRows.edge_target(true, 1, 3)
  ⟨[(57, -1), (167, 1)], 0⟩,
  -- 56 matrix[339] upper · Q9ProfileRows.opposite_degree(true, 2) [equality, left ≤ right]
  ⟨[(50, 3), (82, -1), (161, -1), (172, -1), (186, -1), (203, -1)], 0⟩,
  -- 57 matrix[349] upper · Q9ProfileRows.edge_target(true, 2, 2)
  ⟨[(54, -1), (170, 1)], 0⟩,
  -- 58 matrix[352] upper · Q9ProfileRows.edge_source(true, 2, 3)
  ⟨[(18, -1), (171, 1)], 0⟩,
  -- 59 matrix[356] lower · Q9ProfileRows.chosen_degree(true, 3) [equality, right ≤ left]
  ⟨[(19, -3), (83, 1), (172, 1), (173, 1), (174, 1), (175, 1)], 0⟩,
  -- 60 matrix[357] lower · Q9ProfileRows.opposite_degree(true, 3) [equality, right ≤ left]
  ⟨[(51, -3), (83, 1), (165, 1), (168, 1), (190, 1), (207, 1)], 0⟩,
  -- 61 matrix[362] upper · Q9ProfileRows.edge_source(true, 3, 1)
  ⟨[(19, -1), (173, 1)], 0⟩,
  -- 62 matrix[366] upper · Q9ProfileRows.edge_source(true, 3, 2)
  ⟨[(19, -1), (174, 1)], 0⟩,
  -- 63 matrix[370] upper · Q9ProfileRows.edge_source(true, 3, 3)
  ⟨[(19, -1), (175, 1)], 0⟩,
  -- 64 matrix[374] lower · Q9ProfileRows.chosen_degree(true, 4) [equality, right ≤ left]
  ⟨[(20, -3), (84, 1), (176, 1), (177, 1), (178, 1), (179, 1)], 0⟩,
  -- 65 matrix[375] upper · Q9ProfileRows.opposite_degree(true, 4) [equality, left ≤ right]
  ⟨[(52, 3), (84, -1), (162, -1), (180, -1), (185, -1), (211, -1)], 0⟩,
  -- 66 matrix[385] upper · Q9ProfileRows.edge_target(true, 4, 2)
  ⟨[(48, -1), (178, 1)], 0⟩,
  -- 67 matrix[392] upper · Q9ProfileRows.chosen_degree(true, 5) [equality, left ≤ right]
  ⟨[(21, 3), (85, -1), (180, -1), (181, -1), (182, -1), (183, -1)], 0⟩,
  -- 68 matrix[393] lower · Q9ProfileRows.opposite_degree(true, 5) [equality, right ≤ left]
  ⟨[(53, -3), (85, 1), (166, 1), (176, 1), (189, 1), (215, 1)], 0⟩,
  -- 69 matrix[395] upper · Q9ProfileRows.edge_target(true, 5, 0)
  ⟨[(52, -1), (180, 1)], 0⟩,
  -- 70 matrix[399] upper · Q9ProfileRows.edge_target(true, 5, 1)
  ⟨[(55, -1), (181, 1)], 0⟩,
  -- 71 matrix[403] upper · Q9ProfileRows.edge_target(true, 5, 2)
  ⟨[(49, -1), (182, 1)], 0⟩,
  -- 72 matrix[407] upper · Q9ProfileRows.edge_target(true, 5, 3)
  ⟨[(61, -1), (183, 1)], 0⟩,
  -- 73 matrix[412] upper · Q9ProfileRows.edge_source(true, 6, 0)
  ⟨[(22, -1), (184, 1)], 0⟩,
  -- 74 matrix[416] upper · Q9ProfileRows.edge_source(true, 6, 1)
  ⟨[(22, -1), (185, 1)], 0⟩,
  -- 75 matrix[420] upper · Q9ProfileRows.edge_source(true, 6, 2)
  ⟨[(22, -1), (186, 1)], 0⟩,
  -- 76 matrix[428] lower · Q9ProfileRows.chosen_degree(true, 7) [equality, right ≤ left]
  ⟨[(23, -3), (87, 1), (188, 1), (189, 1), (190, 1), (191, 1)], 0⟩,
  -- 77 matrix[429] upper · Q9ProfileRows.opposite_degree(true, 7) [equality, left ≤ right]
  ⟨[(55, 3), (87, -1), (174, -1), (181, -1), (184, -1), (223, -1)], 0⟩,
  -- 78 matrix[439] upper · Q9ProfileRows.edge_target(true, 7, 2)
  ⟨[(51, -1), (190, 1)], 0⟩,
  -- 79 matrix[446] lower · Q9ProfileRows.chosen_degree(true, 8) [equality, right ≤ left]
  ⟨[(24, -3), (88, 1), (192, 1), (193, 1), (194, 1), (195, 1)], 0⟩,
  -- 80 matrix[447] upper · Q9ProfileRows.opposite_degree(true, 8) [equality, left ≤ right]
  ⟨[(56, 3), (88, -1), (163, -1), (196, -1), (201, -1), (210, -1)], 0⟩,
  -- 81 matrix[461] upper · Q9ProfileRows.edge_target(true, 8, 3)
  ⟨[(48, -1), (195, 1)], 0⟩,
  -- 82 matrix[466] upper · Q9ProfileRows.edge_source(true, 9, 0)
  ⟨[(25, -1), (196, 1)], 0⟩,
  -- 83 matrix[470] upper · Q9ProfileRows.edge_source(true, 9, 1)
  ⟨[(25, -1), (197, 1)], 0⟩,
  -- 84 matrix[478] upper · Q9ProfileRows.edge_source(true, 9, 3)
  ⟨[(25, -1), (199, 1)], 0⟩,
  -- 85 matrix[482] upper · Q9ProfileRows.chosen_degree(true, 10) [equality, left ≤ right]
  ⟨[(26, 3), (90, -1), (200, -1), (201, -1), (202, -1), (203, -1)], 0⟩,
  -- 86 matrix[483] lower · Q9ProfileRows.opposite_degree(true, 10) [equality, right ≤ left]
  ⟨[(58, -3), (90, 1), (171, 1), (193, 1), (204, 1), (218, 1)], 0⟩,
  -- 87 matrix[485] upper · Q9ProfileRows.edge_target(true, 10, 0)
  ⟨[(59, -1), (200, 1)], 0⟩,
  -- 88 matrix[489] upper · Q9ProfileRows.edge_target(true, 10, 1)
  ⟨[(56, -1), (201, 1)], 0⟩,
  -- 89 matrix[493] upper · Q9ProfileRows.edge_target(true, 10, 2)
  ⟨[(62, -1), (202, 1)], 0⟩,
  -- 90 matrix[497] upper · Q9ProfileRows.edge_target(true, 10, 3)
  ⟨[(50, -1), (203, 1)], 0⟩,
  -- 91 matrix[500] lower · Q9ProfileRows.chosen_degree(true, 11) [equality, right ≤ left]
  ⟨[(27, -3), (91, 1), (204, 1), (205, 1), (206, 1), (207, 1)], 0⟩,
  -- 92 matrix[501] upper · Q9ProfileRows.opposite_degree(true, 11) [equality, left ≤ right]
  ⟨[(59, 3), (91, -1), (175, -1), (197, -1), (200, -1), (222, -1)], 0⟩,
  -- 93 matrix[515] upper · Q9ProfileRows.edge_target(true, 11, 3)
  ⟨[(51, -1), (207, 1)], 0⟩,
  -- 94 matrix[518] upper · Q9ProfileRows.chosen_degree(true, 12) [equality, left ≤ right]
  ⟨[(28, 3), (92, -1), (208, -1), (209, -1), (210, -1), (211, -1)], 0⟩,
  -- 95 matrix[519] lower · Q9ProfileRows.opposite_degree(true, 12) [equality, right ≤ left]
  ⟨[(60, -3), (92, 1), (179, 1), (194, 1), (212, 1), (217, 1)], 0⟩,
  -- 96 matrix[521] upper · Q9ProfileRows.edge_target(true, 12, 0)
  ⟨[(61, -1), (208, 1)], 0⟩,
  -- 97 matrix[525] upper · Q9ProfileRows.edge_target(true, 12, 1)
  ⟨[(62, -1), (209, 1)], 0⟩,
  -- 98 matrix[529] upper · Q9ProfileRows.edge_target(true, 12, 2)
  ⟨[(56, -1), (210, 1)], 0⟩,
  -- 99 matrix[533] upper · Q9ProfileRows.edge_target(true, 12, 3)
  ⟨[(52, -1), (211, 1)], 0⟩,
  -- 100 matrix[536] upper · Q9ProfileRows.chosen_degree(true, 13) [equality, left ≤ right]
  ⟨[(29, 3), (93, -1), (212, -1), (213, -1), (214, -1), (215, -1)], 0⟩,
  -- 101 matrix[537] lower · Q9ProfileRows.opposite_degree(true, 13) [equality, right ≤ left]
  ⟨[(61, -3), (93, 1), (183, 1), (198, 1), (208, 1), (221, 1)], 0⟩,
  -- 102 matrix[547] upper · Q9ProfileRows.edge_target(true, 13, 2)
  ⟨[(57, -1), (214, 1)], 0⟩,
  -- 103 matrix[550] upper · Q9ProfileRows.edge_source(true, 13, 3)
  ⟨[(29, -1), (215, 1)], 0⟩,
  -- 104 matrix[554] upper · Q9ProfileRows.chosen_degree(true, 14) [equality, left ≤ right]
  ⟨[(30, 3), (94, -1), (216, -1), (217, -1), (218, -1), (219, -1)], 0⟩,
  -- 105 matrix[555] lower · Q9ProfileRows.opposite_degree(true, 14) [equality, right ≤ left]
  ⟨[(62, -3), (94, 1), (187, 1), (202, 1), (209, 1), (220, 1)], 0⟩,
  -- 106 matrix[564] upper · Q9ProfileRows.edge_source(true, 14, 2)
  ⟨[(30, -1), (218, 1)], 0⟩,
  -- 107 matrix[569] upper · Q9ProfileRows.edge_target(true, 14, 3)
  ⟨[(54, -1), (219, 1)], 0⟩,
  -- 108 matrix[572] upper · Q9ProfileRows.chosen_degree(true, 15) [equality, left ≤ right]
  ⟨[(31, 3), (95, -1), (220, -1), (221, -1), (222, -1), (223, -1)], 0⟩,
  -- 109 matrix[573] lower · Q9ProfileRows.opposite_degree(true, 15) [equality, right ≤ left]
  ⟨[(63, -3), (95, 1), (191, 1), (206, 1), (213, 1), (216, 1)], 0⟩,
  -- 110 matrix[575] upper · Q9ProfileRows.edge_target(true, 15, 0)
  ⟨[(62, -1), (220, 1)], 0⟩,
  -- 111 matrix[579] upper · Q9ProfileRows.edge_target(true, 15, 1)
  ⟨[(61, -1), (221, 1)], 0⟩,
  -- 112 matrix[583] upper · Q9ProfileRows.edge_target(true, 15, 2)
  ⟨[(59, -1), (222, 1)], 0⟩,
  -- 113 matrix[587] upper · Q9ProfileRows.edge_target(true, 15, 3)
  ⟨[(55, -1), (223, 1)], 0⟩,
  -- 114 matrix[590] lower · Q9ProfileRows.direction_sum() [equality, right ≤ left]
  ⟨[(224, -1), (225, -1)], -43⟩,
  -- 115 matrix[591] upper · Q9ProfileRows.total_cap(0)
  ⟨[(0, 1), (16, 1), (32, 1), (48, 1)], 17⟩,
  -- 116 matrix[592] upper · Q9ProfileRows.exposed_joint_cap(false, 0)
  ⟨[(0, 2), (16, 2), (32, 1), (48, 1)], 29⟩,
  -- 117 matrix[595] upper · Q9ProfileRows.mixed_one_hot(1) [equality, left ≤ right]
  ⟨[(226, 1), (227, 1), (228, 1), (229, 1), (230, 1), (231, 1), (232, 1), (233, 1), (234, 1), (235, 1)], 1⟩,
  -- 118 matrix[596] upper · Q9ProfileRows.mixed_chosen(false, 1) [equality, left ≤ right]
  ⟨[(1, 1), (226, -1), (227, -1), (228, -1), (229, -1), (230, -1), (231, -2), (232, -2), (233, -3), (234, -4), (235, -5)], 0⟩,
  -- 119 matrix[597] upper · Q9ProfileRows.mixed_chosen(true, 1) [equality, left ≤ right]
  ⟨[(17, 1), (226, -1), (227, -2), (228, -3), (229, -4), (230, -5), (231, -1), (232, -2), (233, -1), (234, -1), (235, -1)], 0⟩,
  -- 120 matrix[598] upper · Q9ProfileRows.mixed_opposite_cap(1)
  ⟨[(33, 1), (49, 1), (226, -15), (227, -14), (228, -13), (229, -11), (230, -9), (231, -14), (232, -13), (233, -13), (234, -11), (235, -9)], 0⟩,
  -- 121 matrix[600] upper · Q9ProfileRows.mixed_one_hot(2) [equality, left ≤ right]
  ⟨[(236, 1), (237, 1), (238, 1), (239, 1), (240, 1), (241, 1), (242, 1), (243, 1), (244, 1), (245, 1)], 1⟩,
  -- 122 matrix[601] upper · Q9ProfileRows.mixed_chosen(false, 2) [equality, left ≤ right]
  ⟨[(2, 1), (236, -1), (237, -1), (238, -1), (239, -1), (240, -1), (241, -2), (242, -2), (243, -3), (244, -4), (245, -5)], 0⟩,
  -- 123 matrix[602] upper · Q9ProfileRows.mixed_chosen(true, 2) [equality, left ≤ right]
  ⟨[(18, 1), (236, -1), (237, -2), (238, -3), (239, -4), (240, -5), (241, -1), (242, -2), (243, -1), (244, -1), (245, -1)], 0⟩,
  -- 124 matrix[603] upper · Q9ProfileRows.mixed_opposite_cap(2)
  ⟨[(34, 1), (50, 1), (236, -15), (237, -14), (238, -13), (239, -11), (240, -9), (241, -14), (242, -13), (243, -13), (244, -11), (245, -9)], 0⟩,
  -- 125 matrix[604] upper · Q9ProfileRows.total_cap(3)
  ⟨[(3, 1), (19, 1), (35, 1), (51, 1)], 17⟩,
  -- 126 matrix[608] upper · Q9ProfileRows.mixed_one_hot(4) [equality, left ≤ right]
  ⟨[(246, 1), (247, 1), (248, 1), (249, 1), (250, 1), (251, 1), (252, 1), (253, 1), (254, 1), (255, 1)], 1⟩,
  -- 127 matrix[609] upper · Q9ProfileRows.mixed_chosen(false, 4) [equality, left ≤ right]
  ⟨[(4, 1), (246, -1), (247, -1), (248, -1), (249, -1), (250, -1), (251, -2), (252, -2), (253, -3), (254, -4), (255, -5)], 0⟩,
  -- 128 matrix[610] upper · Q9ProfileRows.mixed_chosen(true, 4) [equality, left ≤ right]
  ⟨[(20, 1), (246, -1), (247, -2), (248, -3), (249, -4), (250, -5), (251, -1), (252, -2), (253, -1), (254, -1), (255, -1)], 0⟩,
  -- 129 matrix[611] upper · Q9ProfileRows.mixed_opposite_cap(4)
  ⟨[(36, 1), (52, 1), (246, -15), (247, -14), (248, -13), (249, -11), (250, -9), (251, -14), (252, -13), (253, -13), (254, -11), (255, -9)], 0⟩,
  -- 130 matrix[612] upper · Q9ProfileRows.total_cap(5)
  ⟨[(5, 1), (21, 1), (37, 1), (53, 1)], 17⟩,
  -- 131 matrix[613] upper · Q9ProfileRows.exposed_joint_cap(true, 5)
  ⟨[(5, 2), (21, 2), (37, 1), (53, 1)], 29⟩,
  -- 132 matrix[615] upper · Q9ProfileRows.total_cap(6)
  ⟨[(6, 1), (22, 1), (38, 1), (54, 1)], 17⟩,
  -- 133 matrix[619] upper · Q9ProfileRows.mixed_one_hot(7) [equality, left ≤ right]
  ⟨[(256, 1), (257, 1), (258, 1), (259, 1), (260, 1), (261, 1), (262, 1), (263, 1), (264, 1), (265, 1)], 1⟩,
  -- 134 matrix[620] upper · Q9ProfileRows.mixed_chosen(false, 7) [equality, left ≤ right]
  ⟨[(7, 1), (256, -1), (257, -1), (258, -1), (259, -1), (260, -1), (261, -2), (262, -2), (263, -3), (264, -4), (265, -5)], 0⟩,
  -- 135 matrix[621] upper · Q9ProfileRows.mixed_chosen(true, 7) [equality, left ≤ right]
  ⟨[(23, 1), (256, -1), (257, -2), (258, -3), (259, -4), (260, -5), (261, -1), (262, -2), (263, -1), (264, -1), (265, -1)], 0⟩,
  -- 136 matrix[622] upper · Q9ProfileRows.mixed_opposite_cap(7)
  ⟨[(39, 1), (55, 1), (256, -15), (257, -14), (258, -13), (259, -11), (260, -9), (261, -14), (262, -13), (263, -13), (264, -11), (265, -9)], 0⟩,
  -- 137 matrix[624] upper · Q9ProfileRows.mixed_one_hot(8) [equality, left ≤ right]
  ⟨[(266, 1), (267, 1), (268, 1), (269, 1), (270, 1), (271, 1), (272, 1), (273, 1), (274, 1), (275, 1)], 1⟩,
  -- 138 matrix[625] upper · Q9ProfileRows.mixed_chosen(false, 8) [equality, left ≤ right]
  ⟨[(8, 1), (266, -1), (267, -1), (268, -1), (269, -1), (270, -1), (271, -2), (272, -2), (273, -3), (274, -4), (275, -5)], 0⟩,
  -- 139 matrix[626] upper · Q9ProfileRows.mixed_chosen(true, 8) [equality, left ≤ right]
  ⟨[(24, 1), (266, -1), (267, -2), (268, -3), (269, -4), (270, -5), (271, -1), (272, -2), (273, -1), (274, -1), (275, -1)], 0⟩,
  -- 140 matrix[627] upper · Q9ProfileRows.mixed_opposite_cap(8)
  ⟨[(40, 1), (56, 1), (266, -15), (267, -14), (268, -13), (269, -11), (270, -9), (271, -14), (272, -13), (273, -13), (274, -11), (275, -9)], 0⟩,
  -- 141 matrix[628] upper · Q9ProfileRows.total_cap(9)
  ⟨[(9, 1), (25, 1), (41, 1), (57, 1)], 17⟩,
  -- 142 matrix[631] upper · Q9ProfileRows.total_cap(10)
  ⟨[(10, 1), (26, 1), (42, 1), (58, 1)], 17⟩,
  -- 143 matrix[632] upper · Q9ProfileRows.exposed_joint_cap(true, 10)
  ⟨[(10, 2), (26, 2), (42, 1), (58, 1)], 29⟩,
  -- 144 matrix[635] upper · Q9ProfileRows.mixed_one_hot(11) [equality, left ≤ right]
  ⟨[(276, 1), (277, 1), (278, 1), (279, 1), (280, 1), (281, 1), (282, 1), (283, 1), (284, 1), (285, 1)], 1⟩,
  -- 145 matrix[636] upper · Q9ProfileRows.mixed_chosen(false, 11) [equality, left ≤ right]
  ⟨[(11, 1), (276, -1), (277, -1), (278, -1), (279, -1), (280, -1), (281, -2), (282, -2), (283, -3), (284, -4), (285, -5)], 0⟩,
  -- 146 matrix[637] upper · Q9ProfileRows.mixed_chosen(true, 11) [equality, left ≤ right]
  ⟨[(27, 1), (276, -1), (277, -2), (278, -3), (279, -4), (280, -5), (281, -1), (282, -2), (283, -1), (284, -1), (285, -1)], 0⟩,
  -- 147 matrix[638] upper · Q9ProfileRows.mixed_opposite_cap(11)
  ⟨[(43, 1), (59, 1), (276, -15), (277, -14), (278, -13), (279, -11), (280, -9), (281, -14), (282, -13), (283, -13), (284, -11), (285, -9)], 0⟩,
  -- 148 matrix[639] upper · Q9ProfileRows.total_cap(12)
  ⟨[(12, 1), (28, 1), (44, 1), (60, 1)], 17⟩,
  -- 149 matrix[643] upper · Q9ProfileRows.mixed_one_hot(13) [equality, left ≤ right]
  ⟨[(286, 1), (287, 1), (288, 1), (289, 1), (290, 1), (291, 1), (292, 1), (293, 1), (294, 1), (295, 1)], 1⟩,
  -- 150 matrix[644] upper · Q9ProfileRows.mixed_chosen(false, 13) [equality, left ≤ right]
  ⟨[(13, 1), (286, -1), (287, -1), (288, -1), (289, -1), (290, -1), (291, -2), (292, -2), (293, -3), (294, -4), (295, -5)], 0⟩,
  -- 151 matrix[645] upper · Q9ProfileRows.mixed_chosen(true, 13) [equality, left ≤ right]
  ⟨[(29, 1), (286, -1), (287, -2), (288, -3), (289, -4), (290, -5), (291, -1), (292, -2), (293, -1), (294, -1), (295, -1)], 0⟩,
  -- 152 matrix[646] upper · Q9ProfileRows.mixed_opposite_cap(13)
  ⟨[(45, 1), (61, 1), (286, -15), (287, -14), (288, -13), (289, -11), (290, -9), (291, -14), (292, -13), (293, -13), (294, -11), (295, -9)], 0⟩,
  -- 153 matrix[648] upper · Q9ProfileRows.mixed_one_hot(14) [equality, left ≤ right]
  ⟨[(296, 1), (297, 1), (298, 1), (299, 1), (300, 1), (301, 1), (302, 1), (303, 1), (304, 1), (305, 1)], 1⟩,
  -- 154 matrix[649] upper · Q9ProfileRows.mixed_chosen(false, 14) [equality, left ≤ right]
  ⟨[(14, 1), (296, -1), (297, -1), (298, -1), (299, -1), (300, -1), (301, -2), (302, -2), (303, -3), (304, -4), (305, -5)], 0⟩,
  -- 155 matrix[650] upper · Q9ProfileRows.mixed_chosen(true, 14) [equality, left ≤ right]
  ⟨[(30, 1), (296, -1), (297, -2), (298, -3), (299, -4), (300, -5), (301, -1), (302, -2), (303, -1), (304, -1), (305, -1)], 0⟩,
  -- 156 matrix[651] upper · Q9ProfileRows.mixed_opposite_cap(14)
  ⟨[(46, 1), (62, 1), (296, -15), (297, -14), (298, -13), (299, -11), (300, -9), (301, -14), (302, -13), (303, -13), (304, -11), (305, -9)], 0⟩,
  -- 157 matrix[652] upper · Q9ProfileRows.total_cap(15)
  ⟨[(15, 1), (31, 1), (47, 1), (63, 1)], 17⟩,
  -- 158 matrix[653] upper · Q9ProfileRows.exposed_joint_cap(true, 15)
  ⟨[(15, 2), (31, 2), (47, 1), (63, 1)], 29⟩,
  -- 159 matrix[656] upper · Q9ProfileRows.exposure_link(false, 0, 0)
  ⟨[(230, 1), (306, -1)], 0⟩,
  -- 160 matrix[659] upper · Q9ProfileRows.exposure_cap(false, 0)
  ⟨[(0, 1), (306, 6)], 14⟩,
  -- 161 matrix[661] upper · Q9ProfileRows.exposure_link(false, 9, 3)
  ⟨[(230, 1), (307, -1)], 0⟩,
  -- 162 matrix[664] upper · Q9ProfileRows.exposure_cap(false, 9)
  ⟨[(9, 1), (307, 6)], 14⟩,
  -- 163 matrix[665] upper · Q9ProfileRows.exposure_link(false, 3, 1)
  ⟨[(230, 1), (308, -1)], 0⟩,
  -- 164 matrix[669] upper · Q9ProfileRows.exposure_cap(false, 3)
  ⟨[(3, 1), (308, 6)], 14⟩,
  -- 165 matrix[678] upper · Q9ProfileRows.exposure_link(true, 10, 2)
  ⟨[(305, 1), (310, -1)], 0⟩,
  -- 166 matrix[679] upper · Q9ProfileRows.exposure_cap(true, 10)
  ⟨[(26, 1), (310, 6)], 14⟩,
  -- 167 matrix[682] upper · Q9ProfileRows.exposure_link(true, 12, 0)
  ⟨[(295, 1), (311, -1)], 0⟩,
  -- 168 matrix[684] upper · Q9ProfileRows.exposure_cap(true, 12)
  ⟨[(28, 1), (311, 6)], 14⟩,
  -- 169 matrix[685] upper · Q9ProfileRows.exposure_link(true, 5, 2)
  ⟨[(235, 1), (312, -1)], 0⟩,
  -- 170 matrix[689] upper · Q9ProfileRows.exposure_cap(true, 5)
  ⟨[(21, 1), (312, 6)], 14⟩,
  -- 171 matrix[695] upper · Q9ProfileRows.midpoint_caps.1(0, 5, 1, 0, 2)
  ⟨[(0, 1), (21, 1), (33, 1), (49, 1)], 32⟩,
  -- 172 matrix[723] upper · Q9ProfileRows.midpoint_caps.2(0, 10, 8, 3, 1)
  ⟨[(0, 2), (8, 2), (10, 2), (16, 2), (24, 2), (26, 2), (32, 1), (40, 1), (42, 1), (48, 1), (56, 1), (58, 1)], 76⟩,
  -- 173 matrix[726] upper · Q9ProfileRows.midpoint_caps.2(0, 12, 4, 2, 3)
  ⟨[(0, 2), (4, 2), (12, 2), (16, 2), (20, 2), (28, 2), (32, 1), (36, 1), (44, 1), (48, 1), (52, 1), (60, 1)], 76⟩,
  -- 174 matrix[728] upper · Q9ProfileRows.midpoint_caps.2(0, 5, 4, 2, 0)
  ⟨[(0, 2), (4, 2), (5, 2), (16, 2), (20, 2), (21, 2), (32, 1), (36, 1), (37, 1), (48, 1), (52, 1), (53, 1)], 76⟩,
  -- 175 matrix[729] upper · Q9ProfileRows.midpoint_caps.2(9, 10, 8, 0, 1)
  ⟨[(8, 2), (9, 2), (10, 2), (24, 2), (25, 2), (26, 2), (40, 1), (41, 1), (42, 1), (56, 1), (57, 1), (58, 1)], 76⟩,
  -- 176 matrix[730] upper · Q9ProfileRows.midpoint_caps.2(9, 10, 11, 1, 0)
  ⟨[(9, 2), (10, 2), (11, 2), (25, 2), (26, 2), (27, 2), (41, 1), (42, 1), (43, 1), (57, 1), (58, 1), (59, 1)], 76⟩,
  -- 177 matrix[731] upper · Q9ProfileRows.midpoint_caps.2(9, 12, 8, 0, 2)
  ⟨[(8, 2), (9, 2), (12, 2), (24, 2), (25, 2), (28, 2), (40, 1), (41, 1), (44, 1), (56, 1), (57, 1), (60, 1)], 76⟩,
  -- 178 matrix[741] upper · Q9ProfileRows.midpoint_caps.2(3, 15, 11, 3, 2)
  ⟨[(3, 2), (11, 2), (15, 2), (19, 2), (27, 2), (31, 2), (35, 1), (43, 1), (47, 1), (51, 1), (59, 1), (63, 1)], 76⟩,
  -- 179 matrix[746] upper · Q9ProfileRows.midpoint_caps.2(6, 12, 14, 3, 1)
  ⟨[(6, 2), (12, 2), (14, 2), (22, 2), (28, 2), (30, 2), (38, 1), (44, 1), (46, 1), (54, 1), (60, 1), (62, 1)], 76⟩,
  -- 180 matrix[747] upper · Q9ProfileRows.midpoint_caps.2(6, 5, 4, 1, 0)
  ⟨[(4, 2), (5, 2), (6, 2), (20, 2), (21, 2), (22, 2), (36, 1), (37, 1), (38, 1), (52, 1), (53, 1), (54, 1)], 76⟩,
  -- 181 matrix[749] upper · Q9ProfileRows.midpoint_caps.2(6, 15, 14, 3, 0)
  ⟨[(6, 2), (14, 2), (15, 2), (22, 2), (30, 2), (31, 2), (38, 1), (46, 1), (47, 1), (54, 1), (62, 1), (63, 1)], 76⟩,
  -- 182 matrix[829] upper · Q9ProfileRows.edge_overlap(false, 6, 2)
  ⟨[(6, 1), (34, 1), (122, -1)], 16⟩,
  -- 183 matrix[868] upper · Q9ProfileRows.edge_overlap(false, 9, 3)
  ⟨[(9, 1), (33, 1), (135, -1)], 16⟩,
  -- 184 matrix[943] upper · Q9ProfileRows.mixed_free_selector(false, 1)
  ⟨[(1, -3), (65, 1), (235, 3)], 0⟩,
  -- 185 matrix[946] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 1)
  ⟨[(33, 2), (65, -1), (235, 32)], 32⟩,
  -- 186 matrix[947] upper · Q9ProfileRows.mixed_free_selector(false, 2)
  ⟨[(2, -3), (66, 1), (245, 3)], 0⟩,
  -- 187 matrix[950] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 2)
  ⟨[(34, 2), (66, -1), (245, 32)], 32⟩,
  -- 188 matrix[967] upper · Q9ProfileRows.mixed_free_selector(false, 13)
  ⟨[(13, -3), (77, 1), (295, 3)], 0⟩,
  -- 189 matrix[968] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 13)
  ⟨[(61, 1), (286, -9), (287, -9), (288, -9), (289, -9), (290, -9), (291, -8), (292, -8), (293, -7), (294, -3), (295, -3)], 0⟩,
  -- 190 matrix[971] upper · Q9ProfileRows.mixed_free_selector(false, 14)
  ⟨[(14, -3), (78, 1), (305, 3)], 0⟩,
  -- 191 matrix[972] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 14)
  ⟨[(62, 1), (296, -9), (297, -9), (298, -9), (299, -9), (300, -9), (301, -8), (302, -8), (303, -7), (304, -3), (305, -3)], 0⟩,
  -- 192 matrix[975] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.1(false, 0, 0)
  ⟨[(0, 5), (64, 1)], 74⟩,
  -- 193 matrix[977] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.1(false, 9, 0)
  ⟨[(9, 5), (73, 1)], 74⟩,
  -- 194 matrix[978] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.2(false, 9, 0)
  ⟨[(9, 2), (41, 1), (57, 2)], 29⟩,
  -- 195 matrix[979] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.1(false, 3, 0)
  ⟨[(3, 5), (67, 1)], 74⟩,
  -- 196 matrix[981] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.1(false, 6, 0)
  ⟨[(6, 5), (70, 1)], 74⟩,
  -- 197 matrix[982] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.2(false, 6, 0)
  ⟨[(6, 2), (38, 1), (54, 2)], 29⟩,
  -- 198 matrix[1051] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 5, 2)
  ⟨[(21, 1), (33, 1)], 16⟩,
  -- 199 matrix[1108] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 10, 1)
  ⟨[(26, 1), (40, 1)], 16⟩,
  -- 200 matrix[1114] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 10, 3)
  ⟨[(26, 1), (34, 1)], 16⟩,
  -- 201 matrix[1135] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 12, 2)
  ⟨[(28, 1), (40, 1)], 16⟩,
  -- 202 matrix[1138] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 12, 3)
  ⟨[(28, 1), (36, 1)], 16⟩,
  -- 203 matrix[1171] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 15, 2)
  ⟨[(31, 1), (43, 1)], 16⟩,
  -- 204 matrix[1174] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 15, 3)
  ⟨[(31, 1), (39, 1)], 16⟩,
  -- 205 matrix[1175] upper · Q9ProfileRows.mixed_free_selector(true, 1)
  ⟨[(17, -3), (81, 1), (230, 3)], 0⟩,
  -- 206 matrix[1176] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 1)
  ⟨[(33, 1), (226, -9), (227, -8), (228, -7), (229, -3), (230, -3), (231, -9), (232, -8), (233, -9), (234, -9), (235, -9)], 0⟩,
  -- 207 matrix[1180] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 2)
  ⟨[(34, 1), (236, -9), (237, -8), (238, -7), (239, -3), (240, -3), (241, -9), (242, -8), (243, -9), (244, -9), (245, -9)], 0⟩,
  -- 208 matrix[1184] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 4)
  ⟨[(36, 1), (246, -9), (247, -8), (248, -7), (249, -3), (250, -3), (251, -9), (252, -8), (253, -9), (254, -9), (255, -9)], 0⟩,
  -- 209 matrix[1188] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 7)
  ⟨[(39, 1), (256, -9), (257, -8), (258, -7), (259, -3), (260, -3), (261, -9), (262, -8), (263, -9), (264, -9), (265, -9)], 0⟩,
  -- 210 matrix[1192] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 8)
  ⟨[(40, 1), (266, -9), (267, -8), (268, -7), (269, -3), (270, -3), (271, -9), (272, -8), (273, -9), (274, -9), (275, -9)], 0⟩,
  -- 211 matrix[1196] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 11)
  ⟨[(43, 1), (276, -9), (277, -8), (278, -7), (279, -3), (280, -3), (281, -9), (282, -8), (283, -9), (284, -9), (285, -9)], 0⟩,
  -- 212 root lower column 48 · Q9ProfileRows.eval_nonneg for .opposite true 0
  ⟨[(48, -1)], 0⟩,
  -- 213 root lower column 51 · Q9ProfileRows.eval_nonneg for .opposite true 3
  ⟨[(51, -1)], 0⟩,
  -- 214 root lower column 80 · Q9ProfileRows.eval_nonneg for .free true 0
  ⟨[(80, -1)], 0⟩,
  -- 215 root lower column 83 · Q9ProfileRows.eval_nonneg for .free true 3
  ⟨[(83, -1)], 0⟩,
  -- 216 root lower column 86 · Q9ProfileRows.eval_nonneg for .free true 6
  ⟨[(86, -1)], 0⟩,
  -- 217 root lower column 89 · Q9ProfileRows.eval_nonneg for .free true 9
  ⟨[(89, -1)], 0⟩,
  -- 218 root lower column 93 · Q9ProfileRows.eval_nonneg for .free true 13
  ⟨[(93, -1)], 0⟩,
  -- 219 root lower column 94 · Q9ProfileRows.eval_nonneg for .free true 14
  ⟨[(94, -1)], 0⟩,
  -- 220 root lower column 103 · Q9ProfileRows.eval_nonneg for .edge false 1 3
  ⟨[(103, -1)], 0⟩,
  -- 221 root lower column 106 · Q9ProfileRows.eval_nonneg for .edge false 2 2
  ⟨[(106, -1)], 0⟩,
  -- 222 root lower column 116 · Q9ProfileRows.eval_nonneg for .edge false 5 0
  ⟨[(116, -1)], 0⟩,
  -- 223 root lower column 117 · Q9ProfileRows.eval_nonneg for .edge false 5 1
  ⟨[(117, -1)], 0⟩,
  -- 224 root lower column 118 · Q9ProfileRows.eval_nonneg for .edge false 5 2
  ⟨[(118, -1)], 0⟩,
  -- 225 root lower column 136 · Q9ProfileRows.eval_nonneg for .edge false 10 0
  ⟨[(136, -1)], 0⟩,
  -- 226 root lower column 137 · Q9ProfileRows.eval_nonneg for .edge false 10 1
  ⟨[(137, -1)], 0⟩,
  -- 227 root lower column 139 · Q9ProfileRows.eval_nonneg for .edge false 10 3
  ⟨[(139, -1)], 0⟩,
  -- 228 root lower column 146 · Q9ProfileRows.eval_nonneg for .edge false 12 2
  ⟨[(146, -1)], 0⟩,
  -- 229 root lower column 147 · Q9ProfileRows.eval_nonneg for .edge false 12 3
  ⟨[(147, -1)], 0⟩,
  -- 230 root lower column 150 · Q9ProfileRows.eval_nonneg for .edge false 13 2
  ⟨[(150, -1)], 0⟩,
  -- 231 root lower column 155 · Q9ProfileRows.eval_nonneg for .edge false 14 3
  ⟨[(155, -1)], 0⟩,
  -- 232 root lower column 158 · Q9ProfileRows.eval_nonneg for .edge false 15 2
  ⟨[(158, -1)], 0⟩,
  -- 233 root lower column 159 · Q9ProfileRows.eval_nonneg for .edge false 15 3
  ⟨[(159, -1)], 0⟩,
  -- 234 root lower column 176 · Q9ProfileRows.eval_nonneg for .edge true 4 0
  ⟨[(176, -1)], 0⟩,
  -- 235 root lower column 189 · Q9ProfileRows.eval_nonneg for .edge true 7 1
  ⟨[(189, -1)], 0⟩,
  -- 236 root lower column 193 · Q9ProfileRows.eval_nonneg for .edge true 8 1
  ⟨[(193, -1)], 0⟩,
  -- 237 root lower column 204 · Q9ProfileRows.eval_nonneg for .edge true 11 0
  ⟨[(204, -1)], 0⟩,
  -- 238 root lower column 226 · Q9ProfileRows.eval_nonneg for .mix 1 1 1
  ⟨[(226, -1)], 0⟩,
  -- 239 root lower column 227 · Q9ProfileRows.eval_nonneg for .mix 1 1 2
  ⟨[(227, -1)], 0⟩,
  -- 240 root lower column 228 · Q9ProfileRows.eval_nonneg for .mix 1 1 3
  ⟨[(228, -1)], 0⟩,
  -- 241 root lower column 229 · Q9ProfileRows.eval_nonneg for .mix 1 1 4
  ⟨[(229, -1)], 0⟩,
  -- 242 root lower column 231 · Q9ProfileRows.eval_nonneg for .mix 1 2 1
  ⟨[(231, -1)], 0⟩,
  -- 243 root lower column 232 · Q9ProfileRows.eval_nonneg for .mix 1 2 2
  ⟨[(232, -1)], 0⟩,
  -- 244 root lower column 233 · Q9ProfileRows.eval_nonneg for .mix 1 3 1
  ⟨[(233, -1)], 0⟩,
  -- 245 root lower column 234 · Q9ProfileRows.eval_nonneg for .mix 1 4 1
  ⟨[(234, -1)], 0⟩,
  -- 246 root lower column 235 · Q9ProfileRows.eval_nonneg for .mix 1 5 1
  ⟨[(235, -1)], 0⟩,
  -- 247 root lower column 236 · Q9ProfileRows.eval_nonneg for .mix 2 1 1
  ⟨[(236, -1)], 0⟩,
  -- 248 root lower column 237 · Q9ProfileRows.eval_nonneg for .mix 2 1 2
  ⟨[(237, -1)], 0⟩,
  -- 249 root lower column 238 · Q9ProfileRows.eval_nonneg for .mix 2 1 3
  ⟨[(238, -1)], 0⟩,
  -- 250 root lower column 239 · Q9ProfileRows.eval_nonneg for .mix 2 1 4
  ⟨[(239, -1)], 0⟩,
  -- 251 root lower column 241 · Q9ProfileRows.eval_nonneg for .mix 2 2 1
  ⟨[(241, -1)], 0⟩,
  -- 252 root lower column 242 · Q9ProfileRows.eval_nonneg for .mix 2 2 2
  ⟨[(242, -1)], 0⟩,
  -- 253 root lower column 243 · Q9ProfileRows.eval_nonneg for .mix 2 3 1
  ⟨[(243, -1)], 0⟩,
  -- 254 root lower column 244 · Q9ProfileRows.eval_nonneg for .mix 2 4 1
  ⟨[(244, -1)], 0⟩,
  -- 255 root lower column 246 · Q9ProfileRows.eval_nonneg for .mix 4 1 1
  ⟨[(246, -1)], 0⟩,
  -- 256 root lower column 247 · Q9ProfileRows.eval_nonneg for .mix 4 1 2
  ⟨[(247, -1)], 0⟩,
  -- 257 root lower column 249 · Q9ProfileRows.eval_nonneg for .mix 4 1 4
  ⟨[(249, -1)], 0⟩,
  -- 258 root lower column 251 · Q9ProfileRows.eval_nonneg for .mix 4 2 1
  ⟨[(251, -1)], 0⟩,
  -- 259 root lower column 252 · Q9ProfileRows.eval_nonneg for .mix 4 2 2
  ⟨[(252, -1)], 0⟩,
  -- 260 root lower column 253 · Q9ProfileRows.eval_nonneg for .mix 4 3 1
  ⟨[(253, -1)], 0⟩,
  -- 261 root lower column 254 · Q9ProfileRows.eval_nonneg for .mix 4 4 1
  ⟨[(254, -1)], 0⟩,
  -- 262 root lower column 256 · Q9ProfileRows.eval_nonneg for .mix 7 1 1
  ⟨[(256, -1)], 0⟩,
  -- 263 root lower column 257 · Q9ProfileRows.eval_nonneg for .mix 7 1 2
  ⟨[(257, -1)], 0⟩,
  -- 264 root lower column 259 · Q9ProfileRows.eval_nonneg for .mix 7 1 4
  ⟨[(259, -1)], 0⟩,
  -- 265 root lower column 261 · Q9ProfileRows.eval_nonneg for .mix 7 2 1
  ⟨[(261, -1)], 0⟩,
  -- 266 root lower column 262 · Q9ProfileRows.eval_nonneg for .mix 7 2 2
  ⟨[(262, -1)], 0⟩,
  -- 267 root lower column 263 · Q9ProfileRows.eval_nonneg for .mix 7 3 1
  ⟨[(263, -1)], 0⟩,
  -- 268 root lower column 264 · Q9ProfileRows.eval_nonneg for .mix 7 4 1
  ⟨[(264, -1)], 0⟩,
  -- 269 root lower column 266 · Q9ProfileRows.eval_nonneg for .mix 8 1 1
  ⟨[(266, -1)], 0⟩,
  -- 270 root lower column 267 · Q9ProfileRows.eval_nonneg for .mix 8 1 2
  ⟨[(267, -1)], 0⟩,
  -- 271 root lower column 269 · Q9ProfileRows.eval_nonneg for .mix 8 1 4
  ⟨[(269, -1)], 0⟩,
  -- 272 root lower column 271 · Q9ProfileRows.eval_nonneg for .mix 8 2 1
  ⟨[(271, -1)], 0⟩,
  -- 273 root lower column 272 · Q9ProfileRows.eval_nonneg for .mix 8 2 2
  ⟨[(272, -1)], 0⟩,
  -- 274 root lower column 273 · Q9ProfileRows.eval_nonneg for .mix 8 3 1
  ⟨[(273, -1)], 0⟩,
  -- 275 root lower column 274 · Q9ProfileRows.eval_nonneg for .mix 8 4 1
  ⟨[(274, -1)], 0⟩,
  -- 276 root lower column 276 · Q9ProfileRows.eval_nonneg for .mix 11 1 1
  ⟨[(276, -1)], 0⟩,
  -- 277 root lower column 277 · Q9ProfileRows.eval_nonneg for .mix 11 1 2
  ⟨[(277, -1)], 0⟩,
  -- 278 root lower column 279 · Q9ProfileRows.eval_nonneg for .mix 11 1 4
  ⟨[(279, -1)], 0⟩,
  -- 279 root lower column 281 · Q9ProfileRows.eval_nonneg for .mix 11 2 1
  ⟨[(281, -1)], 0⟩,
  -- 280 root lower column 282 · Q9ProfileRows.eval_nonneg for .mix 11 2 2
  ⟨[(282, -1)], 0⟩,
  -- 281 root lower column 283 · Q9ProfileRows.eval_nonneg for .mix 11 3 1
  ⟨[(283, -1)], 0⟩,
  -- 282 root lower column 284 · Q9ProfileRows.eval_nonneg for .mix 11 4 1
  ⟨[(284, -1)], 0⟩,
  -- 283 root lower column 286 · Q9ProfileRows.eval_nonneg for .mix 13 1 1
  ⟨[(286, -1)], 0⟩,
  -- 284 root lower column 287 · Q9ProfileRows.eval_nonneg for .mix 13 1 2
  ⟨[(287, -1)], 0⟩,
  -- 285 root lower column 288 · Q9ProfileRows.eval_nonneg for .mix 13 1 3
  ⟨[(288, -1)], 0⟩,
  -- 286 root lower column 289 · Q9ProfileRows.eval_nonneg for .mix 13 1 4
  ⟨[(289, -1)], 0⟩,
  -- 287 root lower column 291 · Q9ProfileRows.eval_nonneg for .mix 13 2 1
  ⟨[(291, -1)], 0⟩,
  -- 288 root lower column 292 · Q9ProfileRows.eval_nonneg for .mix 13 2 2
  ⟨[(292, -1)], 0⟩,
  -- 289 root lower column 293 · Q9ProfileRows.eval_nonneg for .mix 13 3 1
  ⟨[(293, -1)], 0⟩,
  -- 290 root lower column 294 · Q9ProfileRows.eval_nonneg for .mix 13 4 1
  ⟨[(294, -1)], 0⟩,
  -- 291 root lower column 296 · Q9ProfileRows.eval_nonneg for .mix 14 1 1
  ⟨[(296, -1)], 0⟩,
  -- 292 root lower column 297 · Q9ProfileRows.eval_nonneg for .mix 14 1 2
  ⟨[(297, -1)], 0⟩,
  -- 293 root lower column 298 · Q9ProfileRows.eval_nonneg for .mix 14 1 3
  ⟨[(298, -1)], 0⟩,
  -- 294 root lower column 299 · Q9ProfileRows.eval_nonneg for .mix 14 1 4
  ⟨[(299, -1)], 0⟩,
  -- 295 root lower column 301 · Q9ProfileRows.eval_nonneg for .mix 14 2 1
  ⟨[(301, -1)], 0⟩,
  -- 296 root lower column 302 · Q9ProfileRows.eval_nonneg for .mix 14 2 2
  ⟨[(302, -1)], 0⟩,
  -- 297 root lower column 303 · Q9ProfileRows.eval_nonneg for .mix 14 3 1
  ⟨[(303, -1)], 0⟩,
  -- 298 root lower column 304 · Q9ProfileRows.eval_nonneg for .mix 14 4 1
  ⟨[(304, -1)], 0⟩,
  -- 299 root upper column 5 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 5
  ⟨[(5, 1)], 0⟩,
  -- 300 root upper column 10 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 10
  ⟨[(10, 1)], 0⟩,
  -- 301 root upper column 12 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 12
  ⟨[(12, 1)], 0⟩,
  -- 302 root upper column 15 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 15
  ⟨[(15, 1)], 0⟩,
  -- 303 root upper column 16 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 0
  ⟨[(16, 1)], 0⟩,
  -- 304 root upper column 19 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 3
  ⟨[(19, 1)], 0⟩,
  -- 305 root upper column 22 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 6
  ⟨[(22, 1)], 0⟩,
  -- 306 root upper column 25 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 9
  ⟨[(25, 1)], 0⟩
]

private def node5 : Refutation 314 :=
  (.combination [
    (0, 10), (1, 6), (2, 16), (4, 10), (5, 5), (45, 10),
    (46, 5), (54, 2), (57, 2), (65, 2), (75, 2), (88, 2),
    (118, 45), (119, 1), (121, 86), (122, 10), (123, 16), (125, 105),
    (126, 10), (127, 10), (128, 5), (134, 1), (137, 105), (138, 10),
    (139, 10), (140, 5), (153, 105), (154, 10), (155, 10), (156, 5),
    (157, 21), (158, 2), (159, 2), (160, 1), (175, 1), (177, 1),
    (178, 3), (179, 5), (182, 5), (183, 4), (184, 1), (209, 2),
    (210, 4), (242, 24), (243, 12), (246, 14), (247, 2), (248, 4),
    (251, 10), (252, 5), (255, 5), (266, 10), (267, 5), (269, 5),
    (287, 10), (288, 5), (291, 5), (295, 2), (296, 1), (299, 1),
    (303, 1), (307, 3), (308, 2), (310, 2)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node5_checked : check (⟨[(230, 1)], 0⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 27⟩ :: rows) node5 = true :=
  by decide +kernel

private def node6 : Refutation 314 :=
  (.combination [
    (0, 18), (4, 2), (5, 1), (45, 2), (46, 1), (118, 9),
    (119, 1), (121, 21), (122, 2), (123, 2), (124, 1), (125, 21),
    (126, 2), (127, 2), (128, 1), (129, 1), (130, 21), (131, 2),
    (132, 2), (133, 1), (135, 1), (137, 21), (138, 2), (139, 2),
    (140, 1), (141, 21), (142, 2), (143, 2), (144, 1), (145, 1),
    (147, 1), (148, 21), (149, 2), (150, 2), (151, 1), (153, 21),
    (154, 2), (155, 2), (156, 1), (162, 1), (163, 6), (164, 1),
    (165, 6), (166, 1), (167, 6), (168, 1), (183, 1), (242, 2),
    (243, 1), (246, 1), (251, 2), (252, 1), (255, 1), (259, 2),
    (260, 1), (262, 1), (266, 2), (267, 1), (269, 1), (273, 2),
    (274, 1), (276, 1), (280, 2), (281, 1), (283, 1), (287, 2),
    (288, 1), (291, 1), (307, 1), (308, 1), (310, 1)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node6_checked : check (⟨[(230, -1)], -1⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 27⟩ :: rows) node6 = true :=
  by decide +kernel

private def node4 : Refutation 314 :=
  .split 230 0 node5 node6

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node4_checked : check (⟨[(234, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 27⟩ :: rows) node4 = true :=
  Bool.and_eq_true_iff.mpr ⟨node5_checked, node6_checked⟩

private def node7 : Refutation 314 :=
  (.combination [
    (0, 13), (3, 4), (4, 2), (44, 4), (45, 2), (53, 1),
    (56, 1), (64, 1), (74, 1), (87, 1), (117, 18), (119, 2),
    (120, 36), (121, 4), (122, 7), (124, 42), (125, 4), (126, 4),
    (127, 2), (129, 42), (130, 4), (131, 4), (132, 2), (133, 2),
    (136, 42), (137, 4), (138, 4), (139, 2), (152, 42), (153, 4),
    (154, 4), (155, 2), (178, 2), (181, 2), (182, 2), (201, 2),
    (208, 1), (241, 25), (242, 18), (243, 11), (244, 4), (245, 21),
    (246, 14), (247, 17), (249, 9), (250, 4), (251, 2), (254, 2),
    (258, 4), (259, 2), (261, 2), (265, 4), (266, 2), (268, 2),
    (286, 4), (287, 2), (290, 2), (302, 2), (306, 1), (307, 1),
    (309, 1)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node7_checked : check (⟨[(234, -1)], -1⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 27⟩ :: rows) node7 = true :=
  by decide +kernel

private def node3 : Refutation 314 :=
  .split 234 0 node4 node7

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node3_checked : check (⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 27⟩ :: rows) node3 = true :=
  Bool.and_eq_true_iff.mpr ⟨node4_checked, node7_checked⟩

private def node8 : Refutation 314 :=
  (.combination [
    (0, 133323), (2, 11566), (3, 5748), (4, 126), (7, 126), (9, 126),
    (11, 126), (12, 126), (13, 126), (15, 126), (17, 50), (18, 126),
    (20, 302), (21, 126), (23, 126), (25, 126), (27, 302), (28, 126),
    (30, 50), (31, 126), (33, 126), (34, 50), (35, 50), (37, 176),
    (39, 176), (40, 126), (41, 50), (42, 50), (43, 11776), (44, 5748),
    (52, 2874), (55, 2874), (63, 2874), (73, 2874), (86, 2874), (116, 52572),
    (117, 1568), (119, 114123), (120, 20755), (121, 20398), (123, 122598), (124, 11566),
    (125, 11776), (126, 5748), (127, 1568), (128, 100674), (129, 9478), (130, 9688),
    (131, 4704), (132, 5748), (134, 1568), (135, 122598), (136, 11566), (137, 11776),
    (138, 5748), (139, 1890), (140, 70), (141, 280), (143, 1568), (144, 283),
    (146, 1890), (147, 70), (148, 280), (150, 45), (151, 123084), (152, 12472),
    (153, 11776), (154, 5522), (155, 35304), (156, 4112), (157, 3416), (158, 1342),
    (159, 196), (167, 522), (168, 87), (169, 522), (170, 87), (171, 36168),
    (172, 6028), (174, 3136), (175, 1044), (177, 761), (178, 1568), (179, 1851),
    (180, 4180), (181, 2808), (183, 1372), (186, 3063), (187, 3063), (190, 302),
    (191, 226), (192, 302), (193, 226), (194, 252), (195, 252), (197, 252),
    (198, 252), (201, 238), (202, 238), (204, 238), (205, 238), (206, 238),
    (207, 2874), (209, 140), (210, 140), (211, 140), (212, 140), (213, 140),
    (224, 252), (225, 252), (226, 252), (227, 252), (228, 252), (229, 252),
    (230, 252), (231, 252), (234, 252), (235, 252), (240, 72970), (241, 52572),
    (242, 32174), (243, 11776), (244, 52215), (245, 31817), (246, 31460), (247, 10705),
    (249, 11776), (250, 5888), (252, 280), (253, 5958), (254, 70), (255, 140),
    (256, 70), (257, 9688), (258, 4844), (259, 280), (260, 4914), (261, 70),
    (262, 140), (263, 70), (264, 11776), (265, 5888), (266, 280), (267, 5958),
    (268, 70), (269, 140), (270, 70), (271, 280), (272, 140), (273, 280),
    (274, 210), (275, 70), (276, 140), (277, 70), (278, 280), (279, 140),
    (280, 280), (281, 210), (282, 70), (283, 140), (284, 70), (285, 13972),
    (286, 7718), (287, 1464), (288, 732), (289, 7248), (290, 994), (291, 524),
    (293, 5612), (294, 3538), (295, 1464), (296, 732), (297, 3068), (298, 994),
    (299, 524), (301, 6246), (302, 781), (303, 593), (304, 744), (305, 4722),
    (306, 4722), (307, 1848), (308, 4722)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node8_checked : check (⟨[(235, -1)], -1⟩ :: ⟨[(224, 1)], 27⟩ :: rows) node8 = true :=
  by decide +kernel

private def node2 : Refutation 314 :=
  .split 235 0 node3 node8

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node2_checked : check (⟨[(224, 1)], 27⟩ :: rows) node2 = true :=
  Bool.and_eq_true_iff.mpr ⟨node3_checked, node8_checked⟩

private def node9 : Refutation 314 :=
  (.combination [
    (0, 2317800), (1, 2530530), (2, 1211004), (3, 101502), (4, 2898), (5, 2898),
    (6, 101502), (7, 2898), (8, 104400), (9, 2898), (10, 104400), (11, 101502),
    (12, 101502), (13, 5796), (14, 104400), (15, 2898), (16, 226276), (17, 98604),
    (18, 2898), (19, 429280), (20, 101502), (21, 5796), (22, 101502), (23, 5796),
    (24, 98604), (25, 2898), (26, 429280), (27, 104400), (28, 2898), (29, 226276),
    (30, 101502), (31, 5796), (32, 101502), (33, 232072), (34, 232072), (35, 2898),
    (36, 330676), (37, 2898), (38, 330676), (39, 101502), (40, 232072), (41, 232072),
    (42, 2434896), (43, 551853), (44, 21417), (45, 31878), (46, 31878), (47, 251595),
    (48, 251595), (49, 53295), (50, 31878), (52, 251595), (53, 251595), (54, 21417),
    (55, 30912), (56, 251595), (57, 21417), (58, 251595), (59, 30912), (60, 53295),
    (61, 31878), (63, 251595), (64, 251595), (65, 31878), (66, 53295), (67, 187839),
    (68, 242100), (69, 220683), (70, 327273), (71, 327273), (72, 515112), (73, 242100),
    (74, 85173), (75, 85173), (76, 273012), (77, 31878), (78, 53295), (79, 187839),
    (80, 31878), (81, 53295), (82, 187839), (83, 85173), (84, 85173), (85, 273012),
    (86, 242100), (87, 220683), (88, 327273), (89, 327273), (90, 242100), (91, 515112),
    (92, 31878), (93, 53295), (94, 187839), (95, 241134), (96, 219717), (97, 21417),
    (98, 21417), (99, 546024), (100, 546024), (101, 187839), (102, 251595), (103, 439434),
    (104, 218751), (105, 187839), (106, 251595), (107, 218751), (108, 439434), (109, 241134),
    (110, 219717), (111, 21417), (112, 21417), (113, 546024), (114, 546024), (115, 9420108),
    (116, 1211004), (118, 23906802), (119, 2553336), (120, 2465808), (121, 1002714), (122, 23906802),
    (123, 2553336), (124, 2465808), (125, 1002714), (126, 1211004), (127, 26570565), (128, 2530530),
    (129, 2530530), (130, 1265265), (131, 1213902), (133, 1196514), (134, 26570565), (135, 2530530),
    (136, 2530530), (137, 1265265), (138, 26570565), (139, 2530530), (140, 2530530), (141, 1265265),
    (142, 1196514), (143, 1213902), (145, 26570565), (146, 2530530), (147, 2530530), (148, 1265265),
    (149, 1211004), (150, 28601862), (151, 3827064), (152, 2090130), (153, 648256), (154, 28601862),
    (155, 3827064), (156, 2090130), (157, 648256), (158, 1211004), (183, 5796), (184, 5796),
    (185, 4704), (186, 10500), (187, 4704), (188, 10500), (189, 429280), (190, 943316),
    (191, 429280), (192, 943316), (193, 203004), (194, 197208), (195, 23184), (196, 203004),
    (197, 197208), (198, 23184), (199, 494694), (201, 494694), (202, 250245), (203, 250245),
    (204, 250245), (205, 250245), (213, 187839), (214, 187839), (215, 106590), (216, 106590),
    (217, 21417), (218, 21417), (219, 85173), (220, 85173), (221, 5796), (222, 5796),
    (223, 203004), (224, 203004), (225, 208800), (226, 203004), (227, 203004), (228, 208800),
    (229, 203004), (230, 203004), (231, 5796), (232, 5796), (233, 203004), (234, 203004),
    (235, 220683), (236, 220683), (237, 220683), (238, 220683), (239, 3846948), (240, 2383854),
    (241, 920760), (242, 460380), (243, 2296326), (244, 833232), (245, 745704), (246, 197796),
    (248, 3846948), (249, 2383854), (250, 920760), (251, 460380), (252, 2296326), (253, 833232),
    (254, 745704), (255, 197796), (256, 2530530), (257, 1265265), (259, 1265265), (263, 2530530),
    (264, 1265265), (266, 1265265), (270, 2530530), (271, 1265265), (273, 1265265), (277, 2530530),
    (278, 1265265), (280, 1265265), (284, 4470984), (285, 3029110), (286, 1587236), (287, 793618),
    (288, 2235492), (289, 793618), (291, 1242712), (292, 4470984), (293, 3029110), (294, 1587236),
    (295, 793618), (296, 2235492), (297, 793618), (299, 1242712), (300, 1856104), (301, 1856104),
    (302, 2088176), (303, 2088176), (304, 1886967), (305, 1886967), (306, 1681740), (307, 1681740)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node9_checked : check (⟨[(224, -1)], -28⟩ :: rows) node9 = true :=
  by decide +kernel

private def certificate : Refutation 314 :=
  .split 224 27 node2 node9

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
  | false => {0, 3, 6, 9}
  | true => {5, 10, 12, 15}

private def exposures : List (Bool × Q9MonochromaticProfiles.Mask) := [(false, 0), (false, 9), (false, 3), (false, 6), (true, 10), (true, 12), (true, 5), (true, 15)]

private def columns : Vector Q9ProfileRows.Variable 314 :=
  ⟨profileColumns layout exposures, by decide +kernel⟩

private def specs : List Spec := [
  .chosenSum false true,
  .oppositeSum false true,
  .freeSum false true,
  .edgeSum false 0 true,
  .edgeSum false 1 true,
  .chosenDegree false 0 false,
  .chosenDegree false 1 true,
  .oppositeDegree false 1 true,
  .chosenDegree false 2 true,
  .oppositeDegree false 2 true,
  .chosenDegree false 3 false,
  .oppositeDegree false 4 true,
  .edgeTarget false 4 0,
  .chosenDegree false 5 true,
  .oppositeDegree false 5 false,
  .edgeSource false 5 3,
  .chosenDegree false 6 false,
  .oppositeDegree false 6 true,
  .edgeTarget false 6 3,
  .oppositeDegree false 7 true,
  .edgeTarget false 7 1,
  .oppositeDegree false 8 true,
  .edgeTarget false 8 1,
  .chosenDegree false 9 false,
  .oppositeDegree false 9 true,
  .edgeTarget false 9 2,
  .chosenDegree false 10 true,
  .oppositeDegree false 10 false,
  .edgeSource false 10 2,
  .oppositeDegree false 11 true,
  .edgeTarget false 11 0,
  .chosenDegree false 12 true,
  .edgeSource false 12 0,
  .edgeSource false 12 1,
  .chosenDegree false 13 true,
  .oppositeDegree false 13 false,
  .chosenDegree false 14 true,
  .oppositeDegree false 14 false,
  .chosenDegree false 15 true,
  .edgeSource false 15 0,
  .edgeSource false 15 1,
  .chosenSum true true,
  .oppositeSum true true,
  .freeSum true false,
  .edgeSum true 0 true,
  .edgeSum true 1 true,
  .edgeSum true 2 true,
  .edgeSum true 3 true,
  .chosenDegree true 0 true,
  .oppositeDegree true 0 true,
  .edgeSource true 0 0,
  .edgeSource true 0 2,
  .edgeSource true 0 3,
  .oppositeDegree true 1 false,
  .edgeSource true 1 2,
  .edgeTarget true 1 3,
  .oppositeDegree true 2 false,
  .edgeTarget true 2 2,
  .edgeSource true 2 3,
  .chosenDegree true 3 true,
  .oppositeDegree true 3 true,
  .edgeSource true 3 1,
  .edgeSource true 3 2,
  .edgeSource true 3 3,
  .chosenDegree true 4 true,
  .oppositeDegree true 4 false,
  .edgeTarget true 4 2,
  .chosenDegree true 5 false,
  .oppositeDegree true 5 true,
  .edgeTarget true 5 0,
  .edgeTarget true 5 1,
  .edgeTarget true 5 2,
  .edgeTarget true 5 3,
  .edgeSource true 6 0,
  .edgeSource true 6 1,
  .edgeSource true 6 2,
  .chosenDegree true 7 true,
  .oppositeDegree true 7 false,
  .edgeTarget true 7 2,
  .chosenDegree true 8 true,
  .oppositeDegree true 8 false,
  .edgeTarget true 8 3,
  .edgeSource true 9 0,
  .edgeSource true 9 1,
  .edgeSource true 9 3,
  .chosenDegree true 10 false,
  .oppositeDegree true 10 true,
  .edgeTarget true 10 0,
  .edgeTarget true 10 1,
  .edgeTarget true 10 2,
  .edgeTarget true 10 3,
  .chosenDegree true 11 true,
  .oppositeDegree true 11 false,
  .edgeTarget true 11 3,
  .chosenDegree true 12 false,
  .oppositeDegree true 12 true,
  .edgeTarget true 12 0,
  .edgeTarget true 12 1,
  .edgeTarget true 12 2,
  .edgeTarget true 12 3,
  .chosenDegree true 13 false,
  .oppositeDegree true 13 true,
  .edgeTarget true 13 2,
  .edgeSource true 13 3,
  .chosenDegree true 14 false,
  .oppositeDegree true 14 true,
  .edgeSource true 14 2,
  .edgeTarget true 14 3,
  .chosenDegree true 15 false,
  .oppositeDegree true 15 true,
  .edgeTarget true 15 0,
  .edgeTarget true 15 1,
  .edgeTarget true 15 2,
  .edgeTarget true 15 3,
  .directionSum true,
  .totalCap 0,
  .exposedJoint false 0,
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
  .exposedJoint true 5,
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
  .exposedJoint true 15,
  .exposureLink false 0 0,
  .exposureCap false 0,
  .exposureLink false 9 3,
  .exposureCap false 9,
  .exposureLink false 3 1,
  .exposureCap false 3,
  .exposureLink true 10 2,
  .exposureCap true 10,
  .exposureLink true 12 0,
  .exposureCap true 12,
  .exposureLink true 5 2,
  .exposureCap true 5,
  .midpointBank 0 5 1 0 2,
  .midpointJoint 0 10 8 3 1,
  .midpointJoint 0 12 4 2 3,
  .midpointJoint 0 5 4 2 0,
  .midpointJoint 9 10 8 0 1,
  .midpointJoint 9 10 11 1 0,
  .midpointJoint 9 12 8 0 2,
  .midpointJoint 3 15 11 3 2,
  .midpointJoint 6 12 14 3 1,
  .midpointJoint 6 5 4 1 0,
  .midpointJoint 6 15 14 3 0,
  .edgeOverlap false 6 2,
  .edgeOverlap false 9 3,
  .mixedFree false 1,
  .mixedFiveOpposite false 1,
  .mixedFree false 2,
  .mixedFiveOpposite false 2,
  .mixedFree false 13,
  .receiver false 13,
  .mixedFree false 14,
  .receiver false 14,
  .exposedFree false 0 0,
  .exposedFree false 9 0,
  .exposedForeign false 9 0,
  .exposedFree false 3 0,
  .exposedFree false 6 0,
  .exposedForeign false 6 0,
  .crossOpposite true 5 2,
  .crossOpposite true 10 1,
  .crossOpposite true 10 3,
  .crossOpposite true 12 2,
  .crossOpposite true 12 3,
  .crossOpposite true 15 2,
  .crossOpposite true 15 3,
  .mixedFree true 1,
  .receiver true 1,
  .receiver true 2,
  .receiver true 4,
  .receiver true 7,
  .receiver true 8,
  .receiver true 11,
  .nonneg (.opposite true 0),
  .nonneg (.opposite true 3),
  .nonneg (.free true 0),
  .nonneg (.free true 3),
  .nonneg (.free true 6),
  .nonneg (.free true 9),
  .nonneg (.free true 13),
  .nonneg (.free true 14),
  .nonneg (.edge false 1 3),
  .nonneg (.edge false 2 2),
  .nonneg (.edge false 5 0),
  .nonneg (.edge false 5 1),
  .nonneg (.edge false 5 2),
  .nonneg (.edge false 10 0),
  .nonneg (.edge false 10 1),
  .nonneg (.edge false 10 3),
  .nonneg (.edge false 12 2),
  .nonneg (.edge false 12 3),
  .nonneg (.edge false 13 2),
  .nonneg (.edge false 14 3),
  .nonneg (.edge false 15 2),
  .nonneg (.edge false 15 3),
  .nonneg (.edge true 4 0),
  .nonneg (.edge true 7 1),
  .nonneg (.edge true 8 1),
  .nonneg (.edge true 11 0),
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
  .nonneg (.mix 4 1 4),
  .nonneg (.mix 4 2 1),
  .nonneg (.mix 4 2 2),
  .nonneg (.mix 4 3 1),
  .nonneg (.mix 4 4 1),
  .nonneg (.mix 7 1 1),
  .nonneg (.mix 7 1 2),
  .nonneg (.mix 7 1 4),
  .nonneg (.mix 7 2 1),
  .nonneg (.mix 7 2 2),
  .nonneg (.mix 7 3 1),
  .nonneg (.mix 7 4 1),
  .nonneg (.mix 8 1 1),
  .nonneg (.mix 8 1 2),
  .nonneg (.mix 8 1 4),
  .nonneg (.mix 8 2 1),
  .nonneg (.mix 8 2 2),
  .nonneg (.mix 8 3 1),
  .nonneg (.mix 8 4 1),
  .nonneg (.mix 11 1 1),
  .nonneg (.mix 11 1 2),
  .nonneg (.mix 11 1 4),
  .nonneg (.mix 11 2 1),
  .nonneg (.mix 11 2 2),
  .nonneg (.mix 11 3 1),
  .nonneg (.mix 11 4 1),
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
  .nonneg (.mix 14 1 4),
  .nonneg (.mix 14 2 1),
  .nonneg (.mix 14 2 2),
  .nonneg (.mix 14 3 1),
  .nonneg (.mix 14 4 1),
  .chosenZero false 5,
  .chosenZero false 10,
  .chosenZero false 12,
  .chosenZero false 15,
  .chosenZero true 0,
  .chosenZero true 3,
  .chosenZero true 6,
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

end Q9DisconnectedEightReplay65
