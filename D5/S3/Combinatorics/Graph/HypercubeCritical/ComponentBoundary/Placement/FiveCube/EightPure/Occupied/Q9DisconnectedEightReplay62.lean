/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/EightPure/Occupied/Q9DisconnectedEightReplay62
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact integer refutation for a disconnected eight-pure representative. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9IntegerProfileReplay
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9DisconnectedRowCatalogue

-- Generated from disconnected-exact.jsonl line 62 by generate.py.
-- Pure false masks [0, 3, 5, 9] and pure true masks [6, 10, 12, 15].
-- Row comments name the source and its explicit colour, mask and axis arguments.
-- Lean checks the annotations against the exact sparse rows and layout.

/-! Verified row and integer certificates for a transverse orbit representative. -/

set_option autoImplicit false

namespace Q9DisconnectedEightReplay62
open D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9IntegerProfileReplay

private def rows : List (Row 314) := [
  -- 0 matrix[0] lower · Q9ProfileRows.chosen_sum(false) [equality, right ≤ left]
  ⟨[(0, -1), (1, -1), (2, -1), (3, -1), (4, -1), (5, -1), (6, -1), (7, -1), (8, -1), (9, -1), (10, -1), (11, -1), (12, -1), (13, -1), (14, -1), (15, -1), (224, 3)], 0⟩,
  -- 1 matrix[1] lower · Q9ProfileRows.opposite_sum(false) [equality, right ≤ left]
  ⟨[(32, -1), (33, -1), (34, -1), (35, -1), (36, -1), (37, -1), (38, -1), (39, -1), (40, -1), (41, -1), (42, -1), (43, -1), (44, -1), (45, -1), (46, -1), (47, -1), (224, 3)], 0⟩,
  -- 2 matrix[3] upper · Q9ProfileRows.edge_sum(false, 0) [equality, left ≤ right]
  ⟨[(96, 1), (100, 1), (104, 1), (108, 1), (112, 1), (116, 1), (120, 1), (124, 1), (128, 1), (132, 1), (136, 1), (140, 1), (144, 1), (148, 1), (152, 1), (156, 1), (224, -1)], 0⟩,
  -- 3 matrix[4] upper · Q9ProfileRows.edge_sum(false, 1) [equality, left ≤ right]
  ⟨[(97, 1), (101, 1), (105, 1), (109, 1), (113, 1), (117, 1), (121, 1), (125, 1), (129, 1), (133, 1), (137, 1), (141, 1), (145, 1), (149, 1), (153, 1), (157, 1), (224, -1)], 0⟩,
  -- 4 matrix[5] upper · Q9ProfileRows.edge_sum(false, 2) [equality, left ≤ right]
  ⟨[(98, 1), (102, 1), (106, 1), (110, 1), (114, 1), (118, 1), (122, 1), (126, 1), (130, 1), (134, 1), (138, 1), (142, 1), (146, 1), (150, 1), (154, 1), (158, 1), (224, -1)], 0⟩,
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
  -- 10 matrix[61] upper · Q9ProfileRows.chosen_degree(false, 3) [equality, left ≤ right]
  ⟨[(3, 3), (67, -1), (108, -1), (109, -1), (110, -1), (111, -1)], 0⟩,
  -- 11 matrix[62] lower · Q9ProfileRows.opposite_degree(false, 3) [equality, right ≤ left]
  ⟨[(35, -3), (67, 1), (101, 1), (104, 1), (126, 1), (143, 1)], 0⟩,
  -- 12 matrix[97] upper · Q9ProfileRows.chosen_degree(false, 5) [equality, left ≤ right]
  ⟨[(5, 3), (69, -1), (116, -1), (117, -1), (118, -1), (119, -1)], 0⟩,
  -- 13 matrix[98] lower · Q9ProfileRows.opposite_degree(false, 5) [equality, right ≤ left]
  ⟨[(37, -3), (69, 1), (102, 1), (112, 1), (125, 1), (151, 1)], 0⟩,
  -- 14 matrix[115] lower · Q9ProfileRows.chosen_degree(false, 6) [equality, right ≤ left]
  ⟨[(6, -3), (70, 1), (120, 1), (121, 1), (122, 1), (123, 1)], 0⟩,
  -- 15 matrix[116] upper · Q9ProfileRows.opposite_degree(false, 6) [equality, left ≤ right]
  ⟨[(38, 3), (70, -1), (106, -1), (113, -1), (124, -1), (155, -1)], 0⟩,
  -- 16 matrix[129] upper · Q9ProfileRows.edge_source(false, 6, 3)
  ⟨[(6, -1), (123, 1)], 0⟩,
  -- 17 matrix[169] upper · Q9ProfileRows.chosen_degree(false, 9) [equality, left ≤ right]
  ⟨[(9, 3), (73, -1), (132, -1), (133, -1), (134, -1), (135, -1)], 0⟩,
  -- 18 matrix[170] lower · Q9ProfileRows.opposite_degree(false, 9) [equality, right ≤ left]
  ⟨[(41, -3), (73, 1), (103, 1), (128, 1), (141, 1), (150, 1)], 0⟩,
  -- 19 matrix[187] lower · Q9ProfileRows.chosen_degree(false, 10) [equality, right ≤ left]
  ⟨[(10, -3), (74, 1), (136, 1), (137, 1), (138, 1), (139, 1)], 0⟩,
  -- 20 matrix[188] upper · Q9ProfileRows.opposite_degree(false, 10) [equality, left ≤ right]
  ⟨[(42, 3), (74, -1), (107, -1), (129, -1), (140, -1), (154, -1)], 0⟩,
  -- 21 matrix[197] upper · Q9ProfileRows.edge_source(false, 10, 2)
  ⟨[(10, -1), (138, 1)], 0⟩,
  -- 22 matrix[223] lower · Q9ProfileRows.chosen_degree(false, 12) [equality, right ≤ left]
  ⟨[(12, -3), (76, 1), (144, 1), (145, 1), (146, 1), (147, 1)], 0⟩,
  -- 23 matrix[224] upper · Q9ProfileRows.opposite_degree(false, 12) [equality, left ≤ right]
  ⟨[(44, 3), (76, -1), (115, -1), (130, -1), (148, -1), (153, -1)], 0⟩,
  -- 24 matrix[229] upper · Q9ProfileRows.edge_source(false, 12, 1)
  ⟨[(12, -1), (145, 1)], 0⟩,
  -- 25 matrix[260] upper · Q9ProfileRows.opposite_degree(false, 14) [equality, left ≤ right]
  ⟨[(46, 3), (78, -1), (123, -1), (138, -1), (145, -1), (156, -1)], 0⟩,
  -- 26 matrix[277] lower · Q9ProfileRows.chosen_degree(false, 15) [equality, right ≤ left]
  ⟨[(15, -3), (79, 1), (156, 1), (157, 1), (158, 1), (159, 1)], 0⟩,
  -- 27 matrix[278] upper · Q9ProfileRows.opposite_degree(false, 15) [equality, left ≤ right]
  ⟨[(47, 3), (79, -1), (127, -1), (142, -1), (149, -1), (152, -1)], 0⟩,
  -- 28 matrix[279] upper · Q9ProfileRows.edge_source(false, 15, 0)
  ⟨[(15, -1), (156, 1)], 0⟩,
  -- 29 matrix[295] lower · Q9ProfileRows.chosen_sum(true) [equality, right ≤ left]
  ⟨[(16, -1), (17, -1), (18, -1), (19, -1), (20, -1), (21, -1), (22, -1), (23, -1), (24, -1), (25, -1), (26, -1), (27, -1), (28, -1), (29, -1), (30, -1), (31, -1), (225, 3)], 0⟩,
  -- 30 matrix[296] lower · Q9ProfileRows.opposite_sum(true) [equality, right ≤ left]
  ⟨[(48, -1), (49, -1), (50, -1), (51, -1), (52, -1), (53, -1), (54, -1), (55, -1), (56, -1), (57, -1), (58, -1), (59, -1), (60, -1), (61, -1), (62, -1), (63, -1), (225, 3)], 0⟩,
  -- 31 matrix[297] upper · Q9ProfileRows.free_sum(true) [equality, left ≤ right]
  ⟨[(80, 1), (81, 1), (82, 1), (83, 1), (84, 1), (85, 1), (86, 1), (87, 1), (88, 1), (89, 1), (90, 1), (91, 1), (92, 1), (93, 1), (94, 1), (95, 1), (225, -5)], 0⟩,
  -- 32 matrix[302] lower · Q9ProfileRows.chosen_degree(true, 0) [equality, right ≤ left]
  ⟨[(16, -3), (80, 1), (160, 1), (161, 1), (162, 1), (163, 1)], 0⟩,
  -- 33 matrix[304] upper · Q9ProfileRows.edge_source(true, 0, 0)
  ⟨[(16, -1), (160, 1)], 0⟩,
  -- 34 matrix[308] upper · Q9ProfileRows.edge_source(true, 0, 1)
  ⟨[(16, -1), (161, 1)], 0⟩,
  -- 35 matrix[312] upper · Q9ProfileRows.edge_source(true, 0, 2)
  ⟨[(16, -1), (162, 1)], 0⟩,
  -- 36 matrix[316] upper · Q9ProfileRows.edge_source(true, 0, 3)
  ⟨[(16, -1), (163, 1)], 0⟩,
  -- 37 matrix[320] upper · Q9ProfileRows.chosen_degree(true, 1) [equality, left ≤ right]
  ⟨[(17, 3), (81, -1), (164, -1), (165, -1), (166, -1), (167, -1)], 0⟩,
  -- 38 matrix[321] upper · Q9ProfileRows.opposite_degree(true, 1) [equality, left ≤ right]
  ⟨[(49, 3), (81, -1), (160, -1), (173, -1), (182, -1), (199, -1)], 0⟩,
  -- 39 matrix[323] upper · Q9ProfileRows.edge_target(true, 1, 0)
  ⟨[(48, -1), (164, 1)], 0⟩,
  -- 40 matrix[327] upper · Q9ProfileRows.edge_target(true, 1, 1)
  ⟨[(51, -1), (165, 1)], 0⟩,
  -- 41 matrix[331] upper · Q9ProfileRows.edge_target(true, 1, 2)
  ⟨[(53, -1), (166, 1)], 0⟩,
  -- 42 matrix[335] upper · Q9ProfileRows.edge_target(true, 1, 3)
  ⟨[(57, -1), (167, 1)], 0⟩,
  -- 43 matrix[339] upper · Q9ProfileRows.opposite_degree(true, 2) [equality, left ≤ right]
  ⟨[(50, 3), (82, -1), (161, -1), (172, -1), (186, -1), (203, -1)], 0⟩,
  -- 44 matrix[356] lower · Q9ProfileRows.chosen_degree(true, 3) [equality, right ≤ left]
  ⟨[(19, -3), (83, 1), (172, 1), (173, 1), (174, 1), (175, 1)], 0⟩,
  -- 45 matrix[358] upper · Q9ProfileRows.edge_source(true, 3, 0)
  ⟨[(19, -1), (172, 1)], 0⟩,
  -- 46 matrix[362] upper · Q9ProfileRows.edge_source(true, 3, 1)
  ⟨[(19, -1), (173, 1)], 0⟩,
  -- 47 matrix[366] upper · Q9ProfileRows.edge_source(true, 3, 2)
  ⟨[(19, -1), (174, 1)], 0⟩,
  -- 48 matrix[370] upper · Q9ProfileRows.edge_source(true, 3, 3)
  ⟨[(19, -1), (175, 1)], 0⟩,
  -- 49 matrix[375] upper · Q9ProfileRows.opposite_degree(true, 4) [equality, left ≤ right]
  ⟨[(52, 3), (84, -1), (162, -1), (180, -1), (185, -1), (211, -1)], 0⟩,
  -- 50 matrix[392] lower · Q9ProfileRows.chosen_degree(true, 5) [equality, right ≤ left]
  ⟨[(21, -3), (85, 1), (180, 1), (181, 1), (182, 1), (183, 1)], 0⟩,
  -- 51 matrix[394] upper · Q9ProfileRows.edge_source(true, 5, 0)
  ⟨[(21, -1), (180, 1)], 0⟩,
  -- 52 matrix[398] upper · Q9ProfileRows.edge_source(true, 5, 1)
  ⟨[(21, -1), (181, 1)], 0⟩,
  -- 53 matrix[402] upper · Q9ProfileRows.edge_source(true, 5, 2)
  ⟨[(21, -1), (182, 1)], 0⟩,
  -- 54 matrix[406] upper · Q9ProfileRows.edge_source(true, 5, 3)
  ⟨[(21, -1), (183, 1)], 0⟩,
  -- 55 matrix[410] upper · Q9ProfileRows.chosen_degree(true, 6) [equality, left ≤ right]
  ⟨[(22, 3), (86, -1), (184, -1), (185, -1), (186, -1), (187, -1)], 0⟩,
  -- 56 matrix[413] upper · Q9ProfileRows.edge_target(true, 6, 0)
  ⟨[(55, -1), (184, 1)], 0⟩,
  -- 57 matrix[417] upper · Q9ProfileRows.edge_target(true, 6, 1)
  ⟨[(52, -1), (185, 1)], 0⟩,
  -- 58 matrix[421] upper · Q9ProfileRows.edge_target(true, 6, 2)
  ⟨[(50, -1), (186, 1)], 0⟩,
  -- 59 matrix[429] upper · Q9ProfileRows.opposite_degree(true, 7) [equality, left ≤ right]
  ⟨[(55, 3), (87, -1), (174, -1), (181, -1), (184, -1), (223, -1)], 0⟩,
  -- 60 matrix[447] upper · Q9ProfileRows.opposite_degree(true, 8) [equality, left ≤ right]
  ⟨[(56, 3), (88, -1), (163, -1), (196, -1), (201, -1), (210, -1)], 0⟩,
  -- 61 matrix[464] lower · Q9ProfileRows.chosen_degree(true, 9) [equality, right ≤ left]
  ⟨[(25, -3), (89, 1), (196, 1), (197, 1), (198, 1), (199, 1)], 0⟩,
  -- 62 matrix[466] upper · Q9ProfileRows.edge_source(true, 9, 0)
  ⟨[(25, -1), (196, 1)], 0⟩,
  -- 63 matrix[470] upper · Q9ProfileRows.edge_source(true, 9, 1)
  ⟨[(25, -1), (197, 1)], 0⟩,
  -- 64 matrix[474] upper · Q9ProfileRows.edge_source(true, 9, 2)
  ⟨[(25, -1), (198, 1)], 0⟩,
  -- 65 matrix[478] upper · Q9ProfileRows.edge_source(true, 9, 3)
  ⟨[(25, -1), (199, 1)], 0⟩,
  -- 66 matrix[482] upper · Q9ProfileRows.chosen_degree(true, 10) [equality, left ≤ right]
  ⟨[(26, 3), (90, -1), (200, -1), (201, -1), (202, -1), (203, -1)], 0⟩,
  -- 67 matrix[485] upper · Q9ProfileRows.edge_target(true, 10, 0)
  ⟨[(59, -1), (200, 1)], 0⟩,
  -- 68 matrix[489] upper · Q9ProfileRows.edge_target(true, 10, 1)
  ⟨[(56, -1), (201, 1)], 0⟩,
  -- 69 matrix[497] upper · Q9ProfileRows.edge_target(true, 10, 3)
  ⟨[(50, -1), (203, 1)], 0⟩,
  -- 70 matrix[501] upper · Q9ProfileRows.opposite_degree(true, 11) [equality, left ≤ right]
  ⟨[(59, 3), (91, -1), (175, -1), (197, -1), (200, -1), (222, -1)], 0⟩,
  -- 71 matrix[518] upper · Q9ProfileRows.chosen_degree(true, 12) [equality, left ≤ right]
  ⟨[(28, 3), (92, -1), (208, -1), (209, -1), (210, -1), (211, -1)], 0⟩,
  -- 72 matrix[521] upper · Q9ProfileRows.edge_target(true, 12, 0)
  ⟨[(61, -1), (208, 1)], 0⟩,
  -- 73 matrix[529] upper · Q9ProfileRows.edge_target(true, 12, 2)
  ⟨[(56, -1), (210, 1)], 0⟩,
  -- 74 matrix[533] upper · Q9ProfileRows.edge_target(true, 12, 3)
  ⟨[(52, -1), (211, 1)], 0⟩,
  -- 75 matrix[537] upper · Q9ProfileRows.opposite_degree(true, 13) [equality, left ≤ right]
  ⟨[(61, 3), (93, -1), (183, -1), (198, -1), (208, -1), (221, -1)], 0⟩,
  -- 76 matrix[555] lower · Q9ProfileRows.opposite_degree(true, 14) [equality, right ≤ left]
  ⟨[(62, -3), (94, 1), (187, 1), (202, 1), (209, 1), (220, 1)], 0⟩,
  -- 77 matrix[572] upper · Q9ProfileRows.chosen_degree(true, 15) [equality, left ≤ right]
  ⟨[(31, 3), (95, -1), (220, -1), (221, -1), (222, -1), (223, -1)], 0⟩,
  -- 78 matrix[579] upper · Q9ProfileRows.edge_target(true, 15, 1)
  ⟨[(61, -1), (221, 1)], 0⟩,
  -- 79 matrix[583] upper · Q9ProfileRows.edge_target(true, 15, 2)
  ⟨[(59, -1), (222, 1)], 0⟩,
  -- 80 matrix[587] upper · Q9ProfileRows.edge_target(true, 15, 3)
  ⟨[(55, -1), (223, 1)], 0⟩,
  -- 81 matrix[590] lower · Q9ProfileRows.direction_sum() [equality, right ≤ left]
  ⟨[(224, -1), (225, -1)], -43⟩,
  -- 82 matrix[591] upper · Q9ProfileRows.total_cap(0)
  ⟨[(0, 1), (16, 1), (32, 1), (48, 1)], 17⟩,
  -- 83 matrix[595] upper · Q9ProfileRows.mixed_one_hot(1) [equality, left ≤ right]
  ⟨[(226, 1), (227, 1), (228, 1), (229, 1), (230, 1), (231, 1), (232, 1), (233, 1), (234, 1), (235, 1)], 1⟩,
  -- 84 matrix[596] upper · Q9ProfileRows.mixed_chosen(false, 1) [equality, left ≤ right]
  ⟨[(1, 1), (226, -1), (227, -1), (228, -1), (229, -1), (230, -1), (231, -2), (232, -2), (233, -3), (234, -4), (235, -5)], 0⟩,
  -- 85 matrix[597] upper · Q9ProfileRows.mixed_chosen(true, 1) [equality, left ≤ right]
  ⟨[(17, 1), (226, -1), (227, -2), (228, -3), (229, -4), (230, -5), (231, -1), (232, -2), (233, -1), (234, -1), (235, -1)], 0⟩,
  -- 86 matrix[598] upper · Q9ProfileRows.mixed_opposite_cap(1)
  ⟨[(33, 1), (49, 1), (226, -15), (227, -14), (228, -13), (229, -11), (230, -9), (231, -14), (232, -13), (233, -13), (234, -11), (235, -9)], 0⟩,
  -- 87 matrix[600] upper · Q9ProfileRows.mixed_one_hot(2) [equality, left ≤ right]
  ⟨[(236, 1), (237, 1), (238, 1), (239, 1), (240, 1), (241, 1), (242, 1), (243, 1), (244, 1), (245, 1)], 1⟩,
  -- 88 matrix[601] upper · Q9ProfileRows.mixed_chosen(false, 2) [equality, left ≤ right]
  ⟨[(2, 1), (236, -1), (237, -1), (238, -1), (239, -1), (240, -1), (241, -2), (242, -2), (243, -3), (244, -4), (245, -5)], 0⟩,
  -- 89 matrix[602] upper · Q9ProfileRows.mixed_chosen(true, 2) [equality, left ≤ right]
  ⟨[(18, 1), (236, -1), (237, -2), (238, -3), (239, -4), (240, -5), (241, -1), (242, -2), (243, -1), (244, -1), (245, -1)], 0⟩,
  -- 90 matrix[603] upper · Q9ProfileRows.mixed_opposite_cap(2)
  ⟨[(34, 1), (50, 1), (236, -15), (237, -14), (238, -13), (239, -11), (240, -9), (241, -14), (242, -13), (243, -13), (244, -11), (245, -9)], 0⟩,
  -- 91 matrix[604] upper · Q9ProfileRows.total_cap(3)
  ⟨[(3, 1), (19, 1), (35, 1), (51, 1)], 17⟩,
  -- 92 matrix[608] upper · Q9ProfileRows.mixed_one_hot(4) [equality, left ≤ right]
  ⟨[(246, 1), (247, 1), (248, 1), (249, 1), (250, 1), (251, 1), (252, 1), (253, 1), (254, 1), (255, 1)], 1⟩,
  -- 93 matrix[609] upper · Q9ProfileRows.mixed_chosen(false, 4) [equality, left ≤ right]
  ⟨[(4, 1), (246, -1), (247, -1), (248, -1), (249, -1), (250, -1), (251, -2), (252, -2), (253, -3), (254, -4), (255, -5)], 0⟩,
  -- 94 matrix[610] upper · Q9ProfileRows.mixed_chosen(true, 4) [equality, left ≤ right]
  ⟨[(20, 1), (246, -1), (247, -2), (248, -3), (249, -4), (250, -5), (251, -1), (252, -2), (253, -1), (254, -1), (255, -1)], 0⟩,
  -- 95 matrix[611] upper · Q9ProfileRows.mixed_opposite_cap(4)
  ⟨[(36, 1), (52, 1), (246, -15), (247, -14), (248, -13), (249, -11), (250, -9), (251, -14), (252, -13), (253, -13), (254, -11), (255, -9)], 0⟩,
  -- 96 matrix[612] upper · Q9ProfileRows.total_cap(5)
  ⟨[(5, 1), (21, 1), (37, 1), (53, 1)], 17⟩,
  -- 97 matrix[615] upper · Q9ProfileRows.total_cap(6)
  ⟨[(6, 1), (22, 1), (38, 1), (54, 1)], 17⟩,
  -- 98 matrix[619] upper · Q9ProfileRows.mixed_one_hot(7) [equality, left ≤ right]
  ⟨[(256, 1), (257, 1), (258, 1), (259, 1), (260, 1), (261, 1), (262, 1), (263, 1), (264, 1), (265, 1)], 1⟩,
  -- 99 matrix[620] upper · Q9ProfileRows.mixed_chosen(false, 7) [equality, left ≤ right]
  ⟨[(7, 1), (256, -1), (257, -1), (258, -1), (259, -1), (260, -1), (261, -2), (262, -2), (263, -3), (264, -4), (265, -5)], 0⟩,
  -- 100 matrix[621] upper · Q9ProfileRows.mixed_chosen(true, 7) [equality, left ≤ right]
  ⟨[(23, 1), (256, -1), (257, -2), (258, -3), (259, -4), (260, -5), (261, -1), (262, -2), (263, -1), (264, -1), (265, -1)], 0⟩,
  -- 101 matrix[622] upper · Q9ProfileRows.mixed_opposite_cap(7)
  ⟨[(39, 1), (55, 1), (256, -15), (257, -14), (258, -13), (259, -11), (260, -9), (261, -14), (262, -13), (263, -13), (264, -11), (265, -9)], 0⟩,
  -- 102 matrix[624] upper · Q9ProfileRows.mixed_one_hot(8) [equality, left ≤ right]
  ⟨[(266, 1), (267, 1), (268, 1), (269, 1), (270, 1), (271, 1), (272, 1), (273, 1), (274, 1), (275, 1)], 1⟩,
  -- 103 matrix[625] upper · Q9ProfileRows.mixed_chosen(false, 8) [equality, left ≤ right]
  ⟨[(8, 1), (266, -1), (267, -1), (268, -1), (269, -1), (270, -1), (271, -2), (272, -2), (273, -3), (274, -4), (275, -5)], 0⟩,
  -- 104 matrix[626] upper · Q9ProfileRows.mixed_chosen(true, 8) [equality, left ≤ right]
  ⟨[(24, 1), (266, -1), (267, -2), (268, -3), (269, -4), (270, -5), (271, -1), (272, -2), (273, -1), (274, -1), (275, -1)], 0⟩,
  -- 105 matrix[627] upper · Q9ProfileRows.mixed_opposite_cap(8)
  ⟨[(40, 1), (56, 1), (266, -15), (267, -14), (268, -13), (269, -11), (270, -9), (271, -14), (272, -13), (273, -13), (274, -11), (275, -9)], 0⟩,
  -- 106 matrix[628] upper · Q9ProfileRows.total_cap(9)
  ⟨[(9, 1), (25, 1), (41, 1), (57, 1)], 17⟩,
  -- 107 matrix[631] upper · Q9ProfileRows.total_cap(10)
  ⟨[(10, 1), (26, 1), (42, 1), (58, 1)], 17⟩,
  -- 108 matrix[635] upper · Q9ProfileRows.mixed_one_hot(11) [equality, left ≤ right]
  ⟨[(276, 1), (277, 1), (278, 1), (279, 1), (280, 1), (281, 1), (282, 1), (283, 1), (284, 1), (285, 1)], 1⟩,
  -- 109 matrix[636] upper · Q9ProfileRows.mixed_chosen(false, 11) [equality, left ≤ right]
  ⟨[(11, 1), (276, -1), (277, -1), (278, -1), (279, -1), (280, -1), (281, -2), (282, -2), (283, -3), (284, -4), (285, -5)], 0⟩,
  -- 110 matrix[637] upper · Q9ProfileRows.mixed_chosen(true, 11) [equality, left ≤ right]
  ⟨[(27, 1), (276, -1), (277, -2), (278, -3), (279, -4), (280, -5), (281, -1), (282, -2), (283, -1), (284, -1), (285, -1)], 0⟩,
  -- 111 matrix[638] upper · Q9ProfileRows.mixed_opposite_cap(11)
  ⟨[(43, 1), (59, 1), (276, -15), (277, -14), (278, -13), (279, -11), (280, -9), (281, -14), (282, -13), (283, -13), (284, -11), (285, -9)], 0⟩,
  -- 112 matrix[639] upper · Q9ProfileRows.total_cap(12)
  ⟨[(12, 1), (28, 1), (44, 1), (60, 1)], 17⟩,
  -- 113 matrix[643] upper · Q9ProfileRows.mixed_one_hot(13) [equality, left ≤ right]
  ⟨[(286, 1), (287, 1), (288, 1), (289, 1), (290, 1), (291, 1), (292, 1), (293, 1), (294, 1), (295, 1)], 1⟩,
  -- 114 matrix[644] upper · Q9ProfileRows.mixed_chosen(false, 13) [equality, left ≤ right]
  ⟨[(13, 1), (286, -1), (287, -1), (288, -1), (289, -1), (290, -1), (291, -2), (292, -2), (293, -3), (294, -4), (295, -5)], 0⟩,
  -- 115 matrix[645] upper · Q9ProfileRows.mixed_chosen(true, 13) [equality, left ≤ right]
  ⟨[(29, 1), (286, -1), (287, -2), (288, -3), (289, -4), (290, -5), (291, -1), (292, -2), (293, -1), (294, -1), (295, -1)], 0⟩,
  -- 116 matrix[646] upper · Q9ProfileRows.mixed_opposite_cap(13)
  ⟨[(45, 1), (61, 1), (286, -15), (287, -14), (288, -13), (289, -11), (290, -9), (291, -14), (292, -13), (293, -13), (294, -11), (295, -9)], 0⟩,
  -- 117 matrix[648] upper · Q9ProfileRows.mixed_one_hot(14) [equality, left ≤ right]
  ⟨[(296, 1), (297, 1), (298, 1), (299, 1), (300, 1), (301, 1), (302, 1), (303, 1), (304, 1), (305, 1)], 1⟩,
  -- 118 matrix[649] upper · Q9ProfileRows.mixed_chosen(false, 14) [equality, left ≤ right]
  ⟨[(14, 1), (296, -1), (297, -1), (298, -1), (299, -1), (300, -1), (301, -2), (302, -2), (303, -3), (304, -4), (305, -5)], 0⟩,
  -- 119 matrix[650] upper · Q9ProfileRows.mixed_chosen(true, 14) [equality, left ≤ right]
  ⟨[(30, 1), (296, -1), (297, -2), (298, -3), (299, -4), (300, -5), (301, -1), (302, -2), (303, -1), (304, -1), (305, -1)], 0⟩,
  -- 120 matrix[652] upper · Q9ProfileRows.total_cap(15)
  ⟨[(15, 1), (31, 1), (47, 1), (63, 1)], 17⟩,
  -- 121 matrix[722] upper · Q9ProfileRows.midpoint_caps.2(0, 12, 4, 2, 3)
  ⟨[(0, 2), (4, 2), (12, 2), (16, 2), (20, 2), (28, 2), (32, 1), (36, 1), (44, 1), (48, 1), (52, 1), (60, 1)], 76⟩,
  -- 122 matrix[730] upper · Q9ProfileRows.midpoint_caps.2(9, 15, 13, 2, 1)
  ⟨[(9, 2), (13, 2), (15, 2), (25, 2), (29, 2), (31, 2), (41, 1), (45, 1), (47, 1), (57, 1), (61, 1), (63, 1)], 76⟩,
  -- 123 matrix[732] upper · Q9ProfileRows.midpoint_caps.2(3, 10, 11, 3, 0)
  ⟨[(3, 2), (10, 2), (11, 2), (19, 2), (26, 2), (27, 2), (35, 1), (42, 1), (43, 1), (51, 1), (58, 1), (59, 1)], 76⟩,
  -- 124 matrix[740] upper · Q9ProfileRows.midpoint_caps.2(5, 6, 7, 1, 0)
  ⟨[(5, 2), (6, 2), (7, 2), (21, 2), (22, 2), (23, 2), (37, 1), (38, 1), (39, 1), (53, 1), (54, 1), (55, 1)], 76⟩,
  -- 125 matrix[743] upper · Q9ProfileRows.edge_overlap(false, 0, 0)
  ⟨[(0, 1), (33, 1), (96, -1)], 16⟩,
  -- 126 matrix[782] upper · Q9ProfileRows.edge_overlap(false, 3, 1)
  ⟨[(3, 1), (33, 1), (109, -1)], 16⟩,
  -- 127 matrix[809] upper · Q9ProfileRows.edge_overlap(false, 5, 2)
  ⟨[(5, 1), (33, 1), (118, -1)], 16⟩,
  -- 128 matrix[860] upper · Q9ProfileRows.edge_overlap(false, 9, 3)
  ⟨[(9, 1), (33, 1), (135, -1)], 16⟩,
  -- 129 matrix[935] upper · Q9ProfileRows.mixed_free_selector(false, 1)
  ⟨[(1, -3), (65, 1), (235, 3)], 0⟩,
  -- 130 matrix[938] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 1)
  ⟨[(33, 2), (65, -1), (235, 32)], 32⟩,
  -- 131 matrix[963] upper · Q9ProfileRows.mixed_free_selector(false, 14)
  ⟨[(14, -3), (78, 1), (305, 3)], 0⟩,
  -- 132 matrix[964] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 14)
  ⟨[(62, 1), (296, -9), (297, -9), (298, -9), (299, -9), (300, -9), (301, -8), (302, -8), (303, -7), (304, -3), (305, -3)], 0⟩,
  -- 133 matrix[1052] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 6, 1)
  ⟨[(22, 1), (36, 1)], 16⟩,
  -- 134 matrix[1055] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 6, 2)
  ⟨[(22, 1), (34, 1)], 16⟩,
  -- 135 matrix[1097] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 10, 0)
  ⟨[(26, 1), (43, 1)], 16⟩,
  -- 136 matrix[1106] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 10, 3)
  ⟨[(26, 1), (34, 1)], 16⟩,
  -- 137 matrix[1121] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 12, 0)
  ⟨[(28, 1), (45, 1)], 16⟩,
  -- 138 matrix[1127] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 12, 2)
  ⟨[(28, 1), (40, 1)], 16⟩,
  -- 139 matrix[1160] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 15, 1)
  ⟨[(31, 1), (45, 1)], 16⟩,
  -- 140 matrix[1166] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 15, 3)
  ⟨[(31, 1), (39, 1)], 16⟩,
  -- 141 matrix[1167] upper · Q9ProfileRows.mixed_free_selector(true, 1)
  ⟨[(17, -3), (81, 1), (230, 3)], 0⟩,
  -- 142 matrix[1168] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 1)
  ⟨[(33, 1), (226, -9), (227, -8), (228, -7), (229, -3), (230, -3), (231, -9), (232, -8), (233, -9), (234, -9), (235, -9)], 0⟩,
  -- 143 matrix[1195] upper · Q9ProfileRows.mixed_free_selector(true, 14)
  ⟨[(30, -3), (94, 1), (300, 3)], 0⟩,
  -- 144 matrix[1198] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 14)
  ⟨[(62, 2), (94, -1), (300, 32)], 32⟩,
  -- 145 root lower column 17 · Q9ProfileRows.chosen_lower_mixed for .chosen true 1
  ⟨[(17, -1)], -1⟩,
  -- 146 root lower column 18 · Q9ProfileRows.chosen_lower_mixed for .chosen true 2
  ⟨[(18, -1)], -1⟩,
  -- 147 root lower column 20 · Q9ProfileRows.chosen_lower_mixed for .chosen true 4
  ⟨[(20, -1)], -1⟩,
  -- 148 root lower column 23 · Q9ProfileRows.chosen_lower_mixed for .chosen true 7
  ⟨[(23, -1)], -1⟩,
  -- 149 root lower column 24 · Q9ProfileRows.chosen_lower_mixed for .chosen true 8
  ⟨[(24, -1)], -1⟩,
  -- 150 root lower column 27 · Q9ProfileRows.chosen_lower_mixed for .chosen true 11
  ⟨[(27, -1)], -1⟩,
  -- 151 root lower column 29 · Q9ProfileRows.chosen_lower_mixed for .chosen true 13
  ⟨[(29, -1)], -1⟩,
  -- 152 root lower column 48 · Q9ProfileRows.eval_nonneg for .opposite true 0
  ⟨[(48, -1)], 0⟩,
  -- 153 root lower column 51 · Q9ProfileRows.eval_nonneg for .opposite true 3
  ⟨[(51, -1)], 0⟩,
  -- 154 root lower column 53 · Q9ProfileRows.eval_nonneg for .opposite true 5
  ⟨[(53, -1)], 0⟩,
  -- 155 root lower column 57 · Q9ProfileRows.eval_nonneg for .opposite true 9
  ⟨[(57, -1)], 0⟩,
  -- 156 root lower column 80 · Q9ProfileRows.eval_nonneg for .free true 0
  ⟨[(80, -1)], 0⟩,
  -- 157 root lower column 83 · Q9ProfileRows.eval_nonneg for .free true 3
  ⟨[(83, -1)], 0⟩,
  -- 158 root lower column 85 · Q9ProfileRows.eval_nonneg for .free true 5
  ⟨[(85, -1)], 0⟩,
  -- 159 root lower column 89 · Q9ProfileRows.eval_nonneg for .free true 9
  ⟨[(89, -1)], 0⟩,
  -- 160 root lower column 94 · Q9ProfileRows.eval_nonneg for .free true 14
  ⟨[(94, -1)], 0⟩,
  -- 161 root lower column 104 · Q9ProfileRows.eval_nonneg for .edge false 2 0
  ⟨[(104, -1)], 0⟩,
  -- 162 root lower column 105 · Q9ProfileRows.eval_nonneg for .edge false 2 1
  ⟨[(105, -1)], 0⟩,
  -- 163 root lower column 112 · Q9ProfileRows.eval_nonneg for .edge false 4 0
  ⟨[(112, -1)], 0⟩,
  -- 164 root lower column 114 · Q9ProfileRows.eval_nonneg for .edge false 4 2
  ⟨[(114, -1)], 0⟩,
  -- 165 root lower column 120 · Q9ProfileRows.eval_nonneg for .edge false 6 0
  ⟨[(120, -1)], 0⟩,
  -- 166 root lower column 121 · Q9ProfileRows.eval_nonneg for .edge false 6 1
  ⟨[(121, -1)], 0⟩,
  -- 167 root lower column 122 · Q9ProfileRows.eval_nonneg for .edge false 6 2
  ⟨[(122, -1)], 0⟩,
  -- 168 root lower column 125 · Q9ProfileRows.eval_nonneg for .edge false 7 1
  ⟨[(125, -1)], 0⟩,
  -- 169 root lower column 126 · Q9ProfileRows.eval_nonneg for .edge false 7 2
  ⟨[(126, -1)], 0⟩,
  -- 170 root lower column 128 · Q9ProfileRows.eval_nonneg for .edge false 8 0
  ⟨[(128, -1)], 0⟩,
  -- 171 root lower column 131 · Q9ProfileRows.eval_nonneg for .edge false 8 3
  ⟨[(131, -1)], 0⟩,
  -- 172 root lower column 136 · Q9ProfileRows.eval_nonneg for .edge false 10 0
  ⟨[(136, -1)], 0⟩,
  -- 173 root lower column 137 · Q9ProfileRows.eval_nonneg for .edge false 10 1
  ⟨[(137, -1)], 0⟩,
  -- 174 root lower column 139 · Q9ProfileRows.eval_nonneg for .edge false 10 3
  ⟨[(139, -1)], 0⟩,
  -- 175 root lower column 141 · Q9ProfileRows.eval_nonneg for .edge false 11 1
  ⟨[(141, -1)], 0⟩,
  -- 176 root lower column 143 · Q9ProfileRows.eval_nonneg for .edge false 11 3
  ⟨[(143, -1)], 0⟩,
  -- 177 root lower column 144 · Q9ProfileRows.eval_nonneg for .edge false 12 0
  ⟨[(144, -1)], 0⟩,
  -- 178 root lower column 146 · Q9ProfileRows.eval_nonneg for .edge false 12 2
  ⟨[(146, -1)], 0⟩,
  -- 179 root lower column 147 · Q9ProfileRows.eval_nonneg for .edge false 12 3
  ⟨[(147, -1)], 0⟩,
  -- 180 root lower column 150 · Q9ProfileRows.eval_nonneg for .edge false 13 2
  ⟨[(150, -1)], 0⟩,
  -- 181 root lower column 151 · Q9ProfileRows.eval_nonneg for .edge false 13 3
  ⟨[(151, -1)], 0⟩,
  -- 182 root lower column 157 · Q9ProfileRows.eval_nonneg for .edge false 15 1
  ⟨[(157, -1)], 0⟩,
  -- 183 root lower column 158 · Q9ProfileRows.eval_nonneg for .edge false 15 2
  ⟨[(158, -1)], 0⟩,
  -- 184 root lower column 159 · Q9ProfileRows.eval_nonneg for .edge false 15 3
  ⟨[(159, -1)], 0⟩,
  -- 185 root lower column 226 · Q9ProfileRows.eval_nonneg for .mix 1 1 1
  ⟨[(226, -1)], 0⟩,
  -- 186 root lower column 227 · Q9ProfileRows.eval_nonneg for .mix 1 1 2
  ⟨[(227, -1)], 0⟩,
  -- 187 root lower column 228 · Q9ProfileRows.eval_nonneg for .mix 1 1 3
  ⟨[(228, -1)], 0⟩,
  -- 188 root lower column 229 · Q9ProfileRows.eval_nonneg for .mix 1 1 4
  ⟨[(229, -1)], 0⟩,
  -- 189 root lower column 230 · Q9ProfileRows.eval_nonneg for .mix 1 1 5
  ⟨[(230, -1)], 0⟩,
  -- 190 root lower column 231 · Q9ProfileRows.eval_nonneg for .mix 1 2 1
  ⟨[(231, -1)], 0⟩,
  -- 191 root lower column 232 · Q9ProfileRows.eval_nonneg for .mix 1 2 2
  ⟨[(232, -1)], 0⟩,
  -- 192 root lower column 233 · Q9ProfileRows.eval_nonneg for .mix 1 3 1
  ⟨[(233, -1)], 0⟩,
  -- 193 root lower column 234 · Q9ProfileRows.eval_nonneg for .mix 1 4 1
  ⟨[(234, -1)], 0⟩,
  -- 194 root lower column 236 · Q9ProfileRows.eval_nonneg for .mix 2 1 1
  ⟨[(236, -1)], 0⟩,
  -- 195 root lower column 237 · Q9ProfileRows.eval_nonneg for .mix 2 1 2
  ⟨[(237, -1)], 0⟩,
  -- 196 root lower column 241 · Q9ProfileRows.eval_nonneg for .mix 2 2 1
  ⟨[(241, -1)], 0⟩,
  -- 197 root lower column 246 · Q9ProfileRows.eval_nonneg for .mix 4 1 1
  ⟨[(246, -1)], 0⟩,
  -- 198 root lower column 247 · Q9ProfileRows.eval_nonneg for .mix 4 1 2
  ⟨[(247, -1)], 0⟩,
  -- 199 root lower column 251 · Q9ProfileRows.eval_nonneg for .mix 4 2 1
  ⟨[(251, -1)], 0⟩,
  -- 200 root lower column 256 · Q9ProfileRows.eval_nonneg for .mix 7 1 1
  ⟨[(256, -1)], 0⟩,
  -- 201 root lower column 257 · Q9ProfileRows.eval_nonneg for .mix 7 1 2
  ⟨[(257, -1)], 0⟩,
  -- 202 root lower column 261 · Q9ProfileRows.eval_nonneg for .mix 7 2 1
  ⟨[(261, -1)], 0⟩,
  -- 203 root lower column 266 · Q9ProfileRows.eval_nonneg for .mix 8 1 1
  ⟨[(266, -1)], 0⟩,
  -- 204 root lower column 267 · Q9ProfileRows.eval_nonneg for .mix 8 1 2
  ⟨[(267, -1)], 0⟩,
  -- 205 root lower column 271 · Q9ProfileRows.eval_nonneg for .mix 8 2 1
  ⟨[(271, -1)], 0⟩,
  -- 206 root lower column 276 · Q9ProfileRows.eval_nonneg for .mix 11 1 1
  ⟨[(276, -1)], 0⟩,
  -- 207 root lower column 277 · Q9ProfileRows.eval_nonneg for .mix 11 1 2
  ⟨[(277, -1)], 0⟩,
  -- 208 root lower column 281 · Q9ProfileRows.eval_nonneg for .mix 11 2 1
  ⟨[(281, -1)], 0⟩,
  -- 209 root lower column 286 · Q9ProfileRows.eval_nonneg for .mix 13 1 1
  ⟨[(286, -1)], 0⟩,
  -- 210 root lower column 287 · Q9ProfileRows.eval_nonneg for .mix 13 1 2
  ⟨[(287, -1)], 0⟩,
  -- 211 root lower column 291 · Q9ProfileRows.eval_nonneg for .mix 13 2 1
  ⟨[(291, -1)], 0⟩,
  -- 212 root lower column 296 · Q9ProfileRows.eval_nonneg for .mix 14 1 1
  ⟨[(296, -1)], 0⟩,
  -- 213 root lower column 297 · Q9ProfileRows.eval_nonneg for .mix 14 1 2
  ⟨[(297, -1)], 0⟩,
  -- 214 root lower column 298 · Q9ProfileRows.eval_nonneg for .mix 14 1 3
  ⟨[(298, -1)], 0⟩,
  -- 215 root lower column 299 · Q9ProfileRows.eval_nonneg for .mix 14 1 4
  ⟨[(299, -1)], 0⟩,
  -- 216 root lower column 301 · Q9ProfileRows.eval_nonneg for .mix 14 2 1
  ⟨[(301, -1)], 0⟩,
  -- 217 root lower column 302 · Q9ProfileRows.eval_nonneg for .mix 14 2 2
  ⟨[(302, -1)], 0⟩,
  -- 218 root lower column 303 · Q9ProfileRows.eval_nonneg for .mix 14 3 1
  ⟨[(303, -1)], 0⟩,
  -- 219 root lower column 304 · Q9ProfileRows.eval_nonneg for .mix 14 4 1
  ⟨[(304, -1)], 0⟩,
  -- 220 root upper column 6 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 6
  ⟨[(6, 1)], 0⟩,
  -- 221 root upper column 10 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 10
  ⟨[(10, 1)], 0⟩,
  -- 222 root upper column 12 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 12
  ⟨[(12, 1)], 0⟩,
  -- 223 root upper column 15 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 15
  ⟨[(15, 1)], 0⟩,
  -- 224 root upper column 16 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 0
  ⟨[(16, 1)], 0⟩,
  -- 225 root upper column 19 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 3
  ⟨[(19, 1)], 0⟩,
  -- 226 root upper column 21 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 5
  ⟨[(21, 1)], 0⟩,
  -- 227 root upper column 25 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 9
  ⟨[(25, 1)], 0⟩,
  -- 228 root upper column 234 · Q9ProfileRows.mix_upper for .mix 1 4 1
  ⟨[(234, 1)], 1⟩,
  -- 229 root upper column 299 · Q9ProfileRows.mix_upper for .mix 14 1 4
  ⟨[(299, 1)], 1⟩
]

private def node4 : Refutation 314 :=
  (.combination [
    (0, 9), (1, 9), (3, 6), (4, 3), (19, 1), (24, 1),
    (27, 1), (28, 1), (31, 1), (32, 6), (33, 3), (36, 1),
    (41, 1), (49, 1), (56, 1), (68, 1), (84, 27), (86, 57),
    (87, 6), (88, 9), (90, 63), (91, 6), (92, 6), (93, 3),
    (105, 63), (106, 6), (107, 6), (108, 3), (120, 57), (121, 9),
    (122, 6), (124, 3), (125, 3), (126, 3), (127, 3), (134, 1),
    (135, 3), (144, 1), (145, 3), (188, 15), (189, 9), (190, 3),
    (191, 6), (193, 9), (194, 3), (195, 3), (197, 6), (198, 3),
    (199, 3), (206, 6), (207, 3), (208, 3), (215, 15), (216, 9),
    (217, 3), (219, 9), (220, 3), (221, 3), (222, 6), (223, 1),
    (224, 1), (225, 1), (226, 1), (227, 1), (228, 1), (229, 1),
    (230, 1), (231, 3), (232, 3)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node4_checked : check (⟨[(235, 1)], 0⟩ :: ⟨[(300, 1)], 0⟩ :: ⟨[(224, 1)], 27⟩ :: rows) node4 = true :=
  by decide +kernel

private def node5 : Refutation 314 :=
  (.combination [
    (0, 87), (1, 18), (3, 12), (4, 6), (19, 2), (24, 2),
    (27, 2), (28, 2), (31, 2), (32, 12), (33, 6), (36, 2),
    (41, 2), (49, 2), (56, 2), (68, 2), (84, 54), (86, 105),
    (87, 21), (88, 18), (90, 126), (91, 12), (92, 12), (93, 6),
    (105, 126), (106, 12), (107, 12), (108, 6), (120, 114), (121, 18),
    (122, 12), (124, 6), (125, 6), (126, 6), (127, 6), (132, 3),
    (133, 3), (134, 2), (135, 6), (144, 2), (188, 66), (189, 48),
    (190, 30), (191, 12), (193, 45), (194, 27), (195, 24), (196, 3),
    (197, 12), (198, 6), (199, 6), (206, 12), (207, 6), (208, 6),
    (215, 30), (216, 18), (217, 6), (219, 18), (220, 6), (221, 6),
    (222, 12), (223, 2), (224, 2), (225, 2), (226, 2), (227, 2),
    (228, 2), (229, 2), (230, 2), (232, 6)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node5_checked : check (⟨[(235, -1)], -1⟩ :: ⟨[(300, 1)], 0⟩ :: ⟨[(224, 1)], 27⟩ :: rows) node5 = true :=
  by decide +kernel

private def node3 : Refutation 314 :=
  .split 235 0 node4 node5

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node3_checked : check (⟨[(300, 1)], 0⟩ :: ⟨[(224, 1)], 27⟩ :: rows) node3 = true :=
  Bool.and_eq_true_iff.mpr ⟨node4_checked, node5_checked⟩

private def node6 : Refutation 314 :=
  (.combination [
    (0, 87), (2, 12), (3, 6), (18, 2), (23, 2), (26, 2),
    (27, 2), (30, 2), (31, 12), (32, 6), (83, 54), (85, 126),
    (86, 12), (87, 12), (88, 6), (89, 126), (90, 12), (91, 12),
    (92, 6), (104, 126), (105, 12), (106, 12), (107, 6), (119, 105),
    (120, 18), (121, 21), (123, 6), (124, 6), (125, 6), (126, 6),
    (133, 2), (145, 3), (146, 3), (187, 12), (188, 6), (192, 6),
    (196, 12), (197, 6), (198, 6), (205, 12), (206, 6), (207, 6),
    (214, 66), (215, 45), (216, 24), (217, 3), (218, 48), (219, 27),
    (220, 30), (221, 12), (222, 2), (223, 2), (224, 2), (225, 2)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node6_checked : check (⟨[(300, -1)], -1⟩ :: ⟨[(224, 1)], 27⟩ :: rows) node6 = true :=
  by decide +kernel

private def node2 : Refutation 314 :=
  .split 300 0 node3 node6

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node2_checked : check (⟨[(224, 1)], 27⟩ :: rows) node2 = true :=
  Bool.and_eq_true_iff.mpr ⟨node3_checked, node6_checked⟩

private def node7 : Refutation 314 :=
  (.combination [
    (0, 22536), (1, 17496), (2, 10320), (3, 897), (4, 897), (5, 897),
    (6, 897), (7, 897), (8, 897), (9, 1794), (10, 1794), (11, 897),
    (12, 897), (13, 897), (14, 897), (15, 897), (16, 897), (17, 1646),
    (18, 897), (19, 897), (20, 897), (21, 897), (22, 1646), (23, 897),
    (24, 897), (25, 1646), (26, 3440), (27, 897), (28, 897), (29, 1646),
    (30, 13344), (31, 7629), (32, 1119), (33, 524), (35, 595), (36, 595),
    (37, 595), (38, 595), (39, 524), (40, 595), (41, 595), (42, 595),
    (43, 595), (44, 1119), (45, 524), (46, 595), (48, 595), (49, 595),
    (50, 1119), (51, 524), (52, 595), (53, 595), (55, 595), (56, 1119),
    (57, 2238), (58, 2238), (59, 2238), (60, 1119), (61, 1119), (62, 524),
    (63, 595), (64, 595), (65, 595), (67, 1119), (68, 2238), (69, 2238),
    (70, 2238), (71, 1119), (72, 1119), (73, 2238), (74, 2238), (75, 2238),
    (76, 1119), (77, 1119), (78, 1119), (79, 2238), (80, 2238), (81, 2238),
    (82, 57324), (83, 13011), (84, 151887), (85, 12114), (86, 14583), (87, 6057),
    (88, 183708), (89, 17496), (90, 17496), (91, 8748), (92, 13011), (93, 183708),
    (94, 17496), (95, 17496), (96, 8748), (97, 13011), (98, 7629), (99, 183708),
    (100, 17496), (101, 17496), (102, 8748), (103, 183708), (104, 17496), (105, 17496),
    (106, 8748), (107, 13011), (108, 7629), (109, 183708), (110, 17496), (111, 17496),
    (112, 8748), (113, 7629), (114, 183708), (115, 17496), (116, 17496), (117, 8748),
    (118, 172560), (119, 27816), (120, 13344), (121, 7629), (126, 1794), (127, 1794),
    (128, 1794), (129, 1794), (132, 3440), (133, 10152), (134, 1572), (135, 786),
    (136, 1572), (137, 786), (138, 786), (139, 1572), (140, 786), (141, 1572),
    (143, 2469), (145, 417), (146, 3024), (147, 4152), (148, 4152), (149, 4152),
    (150, 4152), (151, 4152), (152, 4152), (153, 4787), (154, 4787), (155, 4787),
    (156, 4787), (157, 1643), (158, 1643), (159, 1643), (160, 1643), (161, 1821),
    (162, 1794), (163, 1794), (164, 1794), (165, 1794), (166, 1794), (167, 1794),
    (168, 1794), (169, 1794), (170, 1794), (171, 1794), (172, 1794), (173, 1794),
    (174, 1794), (175, 1794), (176, 1794), (177, 1794), (178, 1794), (179, 1794),
    (180, 1794), (181, 1794), (182, 1794), (183, 1794), (184, 1794), (185, 1794),
    (186, 12114), (187, 6057), (189, 7407), (190, 4938), (191, 6057), (195, 17496),
    (196, 8748), (197, 8748), (198, 17496), (199, 8748), (200, 8748), (201, 17496),
    (202, 8748), (203, 8748), (204, 17496), (205, 8748), (206, 8748), (207, 17496),
    (208, 8748), (209, 8748), (210, 17496), (211, 8748), (212, 8748), (213, 40032),
    (214, 26688), (215, 13344), (217, 22368), (218, 9024), (219, 4704), (220, 17496),
    (221, 14204), (222, 14204), (223, 14204), (224, 14204), (225, 3690), (226, 3690),
    (227, 3690), (228, 3690)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node7_checked : check (⟨[(224, -1)], -28⟩ :: rows) node7 = true :=
  by decide +kernel

private def certificate : Refutation 314 :=
  .split 224 27 node2 node7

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
  | false => {0, 3, 5, 9}
  | true => {6, 10, 12, 15}

private def exposures : List (Bool × Q9MonochromaticProfiles.Mask) := [(false, 0), (false, 9), (false, 3), (false, 5), (true, 10), (true, 12), (true, 6), (true, 15)]

private def columns : Vector Q9ProfileRows.Variable 314 :=
  ⟨profileColumns layout exposures, by decide +kernel⟩

private def specs : List Spec := [
  .chosenSum false true,
  .oppositeSum false true,
  .edgeSum false 0 false,
  .edgeSum false 1 false,
  .edgeSum false 2 false,
  .edgeSum false 3 false,
  .chosenDegree false 0 false,
  .oppositeDegree false 0 true,
  .chosenDegree false 1 false,
  .oppositeDegree false 1 true,
  .chosenDegree false 3 false,
  .oppositeDegree false 3 true,
  .chosenDegree false 5 false,
  .oppositeDegree false 5 true,
  .chosenDegree false 6 true,
  .oppositeDegree false 6 false,
  .edgeSource false 6 3,
  .chosenDegree false 9 false,
  .oppositeDegree false 9 true,
  .chosenDegree false 10 true,
  .oppositeDegree false 10 false,
  .edgeSource false 10 2,
  .chosenDegree false 12 true,
  .oppositeDegree false 12 false,
  .edgeSource false 12 1,
  .oppositeDegree false 14 false,
  .chosenDegree false 15 true,
  .oppositeDegree false 15 false,
  .edgeSource false 15 0,
  .chosenSum true true,
  .oppositeSum true true,
  .freeSum true false,
  .chosenDegree true 0 true,
  .edgeSource true 0 0,
  .edgeSource true 0 1,
  .edgeSource true 0 2,
  .edgeSource true 0 3,
  .chosenDegree true 1 false,
  .oppositeDegree true 1 false,
  .edgeTarget true 1 0,
  .edgeTarget true 1 1,
  .edgeTarget true 1 2,
  .edgeTarget true 1 3,
  .oppositeDegree true 2 false,
  .chosenDegree true 3 true,
  .edgeSource true 3 0,
  .edgeSource true 3 1,
  .edgeSource true 3 2,
  .edgeSource true 3 3,
  .oppositeDegree true 4 false,
  .chosenDegree true 5 true,
  .edgeSource true 5 0,
  .edgeSource true 5 1,
  .edgeSource true 5 2,
  .edgeSource true 5 3,
  .chosenDegree true 6 false,
  .edgeTarget true 6 0,
  .edgeTarget true 6 1,
  .edgeTarget true 6 2,
  .oppositeDegree true 7 false,
  .oppositeDegree true 8 false,
  .chosenDegree true 9 true,
  .edgeSource true 9 0,
  .edgeSource true 9 1,
  .edgeSource true 9 2,
  .edgeSource true 9 3,
  .chosenDegree true 10 false,
  .edgeTarget true 10 0,
  .edgeTarget true 10 1,
  .edgeTarget true 10 3,
  .oppositeDegree true 11 false,
  .chosenDegree true 12 false,
  .edgeTarget true 12 0,
  .edgeTarget true 12 2,
  .edgeTarget true 12 3,
  .oppositeDegree true 13 false,
  .oppositeDegree true 14 true,
  .chosenDegree true 15 false,
  .edgeTarget true 15 1,
  .edgeTarget true 15 2,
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
  .totalCap 15,
  .midpointJoint 0 12 4 2 3,
  .midpointJoint 9 15 13 2 1,
  .midpointJoint 3 10 11 3 0,
  .midpointJoint 5 6 7 1 0,
  .edgeOverlap false 0 0,
  .edgeOverlap false 3 1,
  .edgeOverlap false 5 2,
  .edgeOverlap false 9 3,
  .mixedFree false 1,
  .mixedFiveOpposite false 1,
  .mixedFree false 14,
  .receiver false 14,
  .crossOpposite true 6 1,
  .crossOpposite true 6 2,
  .crossOpposite true 10 0,
  .crossOpposite true 10 3,
  .crossOpposite true 12 0,
  .crossOpposite true 12 2,
  .crossOpposite true 15 1,
  .crossOpposite true 15 3,
  .mixedFree true 1,
  .receiver true 1,
  .mixedFree true 14,
  .mixedFiveOpposite true 14,
  .chosenLowerMixed true 1,
  .chosenLowerMixed true 2,
  .chosenLowerMixed true 4,
  .chosenLowerMixed true 7,
  .chosenLowerMixed true 8,
  .chosenLowerMixed true 11,
  .chosenLowerMixed true 13,
  .nonneg (.opposite true 0),
  .nonneg (.opposite true 3),
  .nonneg (.opposite true 5),
  .nonneg (.opposite true 9),
  .nonneg (.free true 0),
  .nonneg (.free true 3),
  .nonneg (.free true 5),
  .nonneg (.free true 9),
  .nonneg (.free true 14),
  .nonneg (.edge false 2 0),
  .nonneg (.edge false 2 1),
  .nonneg (.edge false 4 0),
  .nonneg (.edge false 4 2),
  .nonneg (.edge false 6 0),
  .nonneg (.edge false 6 1),
  .nonneg (.edge false 6 2),
  .nonneg (.edge false 7 1),
  .nonneg (.edge false 7 2),
  .nonneg (.edge false 8 0),
  .nonneg (.edge false 8 3),
  .nonneg (.edge false 10 0),
  .nonneg (.edge false 10 1),
  .nonneg (.edge false 10 3),
  .nonneg (.edge false 11 1),
  .nonneg (.edge false 11 3),
  .nonneg (.edge false 12 0),
  .nonneg (.edge false 12 2),
  .nonneg (.edge false 12 3),
  .nonneg (.edge false 13 2),
  .nonneg (.edge false 13 3),
  .nonneg (.edge false 15 1),
  .nonneg (.edge false 15 2),
  .nonneg (.edge false 15 3),
  .nonneg (.mix 1 1 1),
  .nonneg (.mix 1 1 2),
  .nonneg (.mix 1 1 3),
  .nonneg (.mix 1 1 4),
  .nonneg (.mix 1 1 5),
  .nonneg (.mix 1 2 1),
  .nonneg (.mix 1 2 2),
  .nonneg (.mix 1 3 1),
  .nonneg (.mix 1 4 1),
  .nonneg (.mix 2 1 1),
  .nonneg (.mix 2 1 2),
  .nonneg (.mix 2 2 1),
  .nonneg (.mix 4 1 1),
  .nonneg (.mix 4 1 2),
  .nonneg (.mix 4 2 1),
  .nonneg (.mix 7 1 1),
  .nonneg (.mix 7 1 2),
  .nonneg (.mix 7 2 1),
  .nonneg (.mix 8 1 1),
  .nonneg (.mix 8 1 2),
  .nonneg (.mix 8 2 1),
  .nonneg (.mix 11 1 1),
  .nonneg (.mix 11 1 2),
  .nonneg (.mix 11 2 1),
  .nonneg (.mix 13 1 1),
  .nonneg (.mix 13 1 2),
  .nonneg (.mix 13 2 1),
  .nonneg (.mix 14 1 1),
  .nonneg (.mix 14 1 2),
  .nonneg (.mix 14 1 3),
  .nonneg (.mix 14 1 4),
  .nonneg (.mix 14 2 1),
  .nonneg (.mix 14 2 2),
  .nonneg (.mix 14 3 1),
  .nonneg (.mix 14 4 1),
  .chosenZero false 6,
  .chosenZero false 10,
  .chosenZero false 12,
  .chosenZero false 15,
  .chosenZero true 0,
  .chosenZero true 3,
  .chosenZero true 5,
  .chosenZero true 9,
  .mixUpper 1 4 1,
  .mixUpper 14 1 4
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

end Q9DisconnectedEightReplay62
