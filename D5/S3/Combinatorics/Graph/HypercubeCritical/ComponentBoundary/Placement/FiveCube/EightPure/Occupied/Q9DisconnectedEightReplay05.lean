/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/EightPure/Occupied/Q9DisconnectedEightReplay05
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact integer refutation for a disconnected eight-pure representative. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9IntegerProfileReplay
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9DisconnectedRowCatalogue

-- Generated from disconnected-exact.jsonl line 5 by generate.py.
-- Pure false masks [0, 1, 2, 3, 4, 5] and pure true masks [14, 15].
-- Row comments name the source and its explicit colour, mask and axis arguments.
-- Lean checks the annotations against the exact sparse rows and layout.

/-! Verified row and integer certificates for a transverse orbit representative. -/

set_option autoImplicit false

namespace Q9DisconnectedEightReplay05
open D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9IntegerProfileReplay

private def rows : List (Row 314) := [
  -- 0 matrix[0] lower · Q9ProfileRows.chosen_sum(false) [equality, right ≤ left]
  ⟨[(0, -1), (1, -1), (2, -1), (3, -1), (4, -1), (5, -1), (6, -1), (7, -1), (8, -1), (9, -1), (10, -1), (11, -1), (12, -1), (13, -1), (14, -1), (15, -1), (224, 3)], 0⟩,
  -- 1 matrix[1] lower · Q9ProfileRows.opposite_sum(false) [equality, right ≤ left]
  ⟨[(32, -1), (33, -1), (34, -1), (35, -1), (36, -1), (37, -1), (38, -1), (39, -1), (40, -1), (41, -1), (42, -1), (43, -1), (44, -1), (45, -1), (46, -1), (47, -1), (224, 3)], 0⟩,
  -- 2 matrix[6] upper · Q9ProfileRows.edge_sum(false, 3) [equality, left ≤ right]
  ⟨[(99, 1), (103, 1), (107, 1), (111, 1), (115, 1), (119, 1), (123, 1), (127, 1), (131, 1), (135, 1), (139, 1), (143, 1), (147, 1), (151, 1), (155, 1), (159, 1), (224, -1)], 0⟩,
  -- 3 matrix[7] upper · Q9ProfileRows.chosen_degree(false, 0) [equality, left ≤ right]
  ⟨[(0, 3), (64, -1), (96, -1), (97, -1), (98, -1), (99, -1)], 0⟩,
  -- 4 matrix[8] lower · Q9ProfileRows.opposite_degree(false, 0) [equality, right ≤ left]
  ⟨[(32, -3), (64, 1), (100, 1), (105, 1), (114, 1), (131, 1)], 0⟩,
  -- 5 matrix[22] upper · Q9ProfileRows.edge_target(false, 0, 3)
  ⟨[(40, -1), (99, 1)], 0⟩,
  -- 6 matrix[25] upper · Q9ProfileRows.chosen_degree(false, 1) [equality, left ≤ right]
  ⟨[(1, 3), (65, -1), (100, -1), (101, -1), (102, -1), (103, -1)], 0⟩,
  -- 7 matrix[26] lower · Q9ProfileRows.opposite_degree(false, 1) [equality, right ≤ left]
  ⟨[(33, -3), (65, 1), (96, 1), (109, 1), (118, 1), (135, 1)], 0⟩,
  -- 8 matrix[40] upper · Q9ProfileRows.edge_target(false, 1, 3)
  ⟨[(41, -1), (103, 1)], 0⟩,
  -- 9 matrix[43] upper · Q9ProfileRows.chosen_degree(false, 2) [equality, left ≤ right]
  ⟨[(2, 3), (66, -1), (104, -1), (105, -1), (106, -1), (107, -1)], 0⟩,
  -- 10 matrix[44] lower · Q9ProfileRows.opposite_degree(false, 2) [equality, right ≤ left]
  ⟨[(34, -3), (66, 1), (97, 1), (108, 1), (122, 1), (139, 1)], 0⟩,
  -- 11 matrix[54] upper · Q9ProfileRows.edge_target(false, 2, 2)
  ⟨[(38, -1), (106, 1)], 0⟩,
  -- 12 matrix[58] upper · Q9ProfileRows.edge_target(false, 2, 3)
  ⟨[(42, -1), (107, 1)], 0⟩,
  -- 13 matrix[61] upper · Q9ProfileRows.chosen_degree(false, 3) [equality, left ≤ right]
  ⟨[(3, 3), (67, -1), (108, -1), (109, -1), (110, -1), (111, -1)], 0⟩,
  -- 14 matrix[62] lower · Q9ProfileRows.opposite_degree(false, 3) [equality, right ≤ left]
  ⟨[(35, -3), (67, 1), (101, 1), (104, 1), (126, 1), (143, 1)], 0⟩,
  -- 15 matrix[72] upper · Q9ProfileRows.edge_target(false, 3, 2)
  ⟨[(39, -1), (110, 1)], 0⟩,
  -- 16 matrix[76] upper · Q9ProfileRows.edge_target(false, 3, 3)
  ⟨[(43, -1), (111, 1)], 0⟩,
  -- 17 matrix[79] upper · Q9ProfileRows.chosen_degree(false, 4) [equality, left ≤ right]
  ⟨[(4, 3), (68, -1), (112, -1), (113, -1), (114, -1), (115, -1)], 0⟩,
  -- 18 matrix[80] lower · Q9ProfileRows.opposite_degree(false, 4) [equality, right ≤ left]
  ⟨[(36, -3), (68, 1), (98, 1), (116, 1), (121, 1), (147, 1)], 0⟩,
  -- 19 matrix[86] upper · Q9ProfileRows.edge_target(false, 4, 1)
  ⟨[(38, -1), (113, 1)], 0⟩,
  -- 20 matrix[94] upper · Q9ProfileRows.edge_target(false, 4, 3)
  ⟨[(44, -1), (115, 1)], 0⟩,
  -- 21 matrix[97] upper · Q9ProfileRows.chosen_degree(false, 5) [equality, left ≤ right]
  ⟨[(5, 3), (69, -1), (116, -1), (117, -1), (118, -1), (119, -1)], 0⟩,
  -- 22 matrix[98] lower · Q9ProfileRows.opposite_degree(false, 5) [equality, right ≤ left]
  ⟨[(37, -3), (69, 1), (102, 1), (112, 1), (125, 1), (151, 1)], 0⟩,
  -- 23 matrix[104] upper · Q9ProfileRows.edge_target(false, 5, 1)
  ⟨[(39, -1), (117, 1)], 0⟩,
  -- 24 matrix[112] upper · Q9ProfileRows.edge_target(false, 5, 3)
  ⟨[(45, -1), (119, 1)], 0⟩,
  -- 25 matrix[115] lower · Q9ProfileRows.chosen_degree(false, 6) [equality, right ≤ left]
  ⟨[(6, -3), (70, 1), (120, 1), (121, 1), (122, 1), (123, 1)], 0⟩,
  -- 26 matrix[116] upper · Q9ProfileRows.opposite_degree(false, 6) [equality, left ≤ right]
  ⟨[(38, 3), (70, -1), (106, -1), (113, -1), (124, -1), (155, -1)], 0⟩,
  -- 27 matrix[133] lower · Q9ProfileRows.chosen_degree(false, 7) [equality, right ≤ left]
  ⟨[(7, -3), (71, 1), (124, 1), (125, 1), (126, 1), (127, 1)], 0⟩,
  -- 28 matrix[134] upper · Q9ProfileRows.opposite_degree(false, 7) [equality, left ≤ right]
  ⟨[(39, 3), (71, -1), (110, -1), (117, -1), (120, -1), (159, -1)], 0⟩,
  -- 29 matrix[295] lower · Q9ProfileRows.chosen_sum(true) [equality, right ≤ left]
  ⟨[(16, -1), (17, -1), (18, -1), (19, -1), (20, -1), (21, -1), (22, -1), (23, -1), (24, -1), (25, -1), (26, -1), (27, -1), (28, -1), (29, -1), (30, -1), (31, -1), (225, 3)], 0⟩,
  -- 30 matrix[296] lower · Q9ProfileRows.opposite_sum(true) [equality, right ≤ left]
  ⟨[(48, -1), (49, -1), (50, -1), (51, -1), (52, -1), (53, -1), (54, -1), (55, -1), (56, -1), (57, -1), (58, -1), (59, -1), (60, -1), (61, -1), (62, -1), (63, -1), (225, 3)], 0⟩,
  -- 31 matrix[299] lower · Q9ProfileRows.edge_sum(true, 1) [equality, right ≤ left]
  ⟨[(161, -1), (165, -1), (169, -1), (173, -1), (177, -1), (181, -1), (185, -1), (189, -1), (193, -1), (197, -1), (201, -1), (205, -1), (209, -1), (213, -1), (217, -1), (221, -1), (225, 1)], 0⟩,
  -- 32 matrix[300] lower · Q9ProfileRows.edge_sum(true, 2) [equality, right ≤ left]
  ⟨[(162, -1), (166, -1), (170, -1), (174, -1), (178, -1), (182, -1), (186, -1), (190, -1), (194, -1), (198, -1), (202, -1), (206, -1), (210, -1), (214, -1), (218, -1), (222, -1), (225, 1)], 0⟩,
  -- 33 matrix[301] lower · Q9ProfileRows.edge_sum(true, 3) [equality, right ≤ left]
  ⟨[(163, -1), (167, -1), (171, -1), (175, -1), (179, -1), (183, -1), (187, -1), (191, -1), (195, -1), (199, -1), (203, -1), (207, -1), (211, -1), (215, -1), (219, -1), (223, -1), (225, 1)], 0⟩,
  -- 34 matrix[302] upper · Q9ProfileRows.chosen_degree(true, 0) [equality, left ≤ right]
  ⟨[(16, 3), (80, -1), (160, -1), (161, -1), (162, -1), (163, -1)], 0⟩,
  -- 35 matrix[303] lower · Q9ProfileRows.opposite_degree(true, 0) [equality, right ≤ left]
  ⟨[(48, -3), (80, 1), (164, 1), (169, 1), (178, 1), (195, 1)], 0⟩,
  -- 36 matrix[309] upper · Q9ProfileRows.edge_target(true, 0, 1)
  ⟨[(50, -1), (161, 1)], 0⟩,
  -- 37 matrix[313] upper · Q9ProfileRows.edge_target(true, 0, 2)
  ⟨[(52, -1), (162, 1)], 0⟩,
  -- 38 matrix[316] upper · Q9ProfileRows.edge_source(true, 0, 3)
  ⟨[(16, -1), (163, 1)], 0⟩,
  -- 39 matrix[320] upper · Q9ProfileRows.chosen_degree(true, 1) [equality, left ≤ right]
  ⟨[(17, 3), (81, -1), (164, -1), (165, -1), (166, -1), (167, -1)], 0⟩,
  -- 40 matrix[321] lower · Q9ProfileRows.opposite_degree(true, 1) [equality, right ≤ left]
  ⟨[(49, -3), (81, 1), (160, 1), (173, 1), (182, 1), (199, 1)], 0⟩,
  -- 41 matrix[327] upper · Q9ProfileRows.edge_target(true, 1, 1)
  ⟨[(51, -1), (165, 1)], 0⟩,
  -- 42 matrix[331] upper · Q9ProfileRows.edge_target(true, 1, 2)
  ⟨[(53, -1), (166, 1)], 0⟩,
  -- 43 matrix[334] upper · Q9ProfileRows.edge_source(true, 1, 3)
  ⟨[(17, -1), (167, 1)], 0⟩,
  -- 44 matrix[348] upper · Q9ProfileRows.edge_source(true, 2, 2)
  ⟨[(18, -1), (170, 1)], 0⟩,
  -- 45 matrix[352] upper · Q9ProfileRows.edge_source(true, 2, 3)
  ⟨[(18, -1), (171, 1)], 0⟩,
  -- 46 matrix[366] upper · Q9ProfileRows.edge_source(true, 3, 2)
  ⟨[(19, -1), (174, 1)], 0⟩,
  -- 47 matrix[370] upper · Q9ProfileRows.edge_source(true, 3, 3)
  ⟨[(19, -1), (175, 1)], 0⟩,
  -- 48 matrix[380] upper · Q9ProfileRows.edge_source(true, 4, 1)
  ⟨[(20, -1), (177, 1)], 0⟩,
  -- 49 matrix[388] upper · Q9ProfileRows.edge_source(true, 4, 3)
  ⟨[(20, -1), (179, 1)], 0⟩,
  -- 50 matrix[398] upper · Q9ProfileRows.edge_source(true, 5, 1)
  ⟨[(21, -1), (181, 1)], 0⟩,
  -- 51 matrix[406] upper · Q9ProfileRows.edge_source(true, 5, 3)
  ⟨[(21, -1), (183, 1)], 0⟩,
  -- 52 matrix[410] lower · Q9ProfileRows.chosen_degree(true, 6) [equality, right ≤ left]
  ⟨[(22, -3), (86, 1), (184, 1), (185, 1), (186, 1), (187, 1)], 0⟩,
  -- 53 matrix[411] upper · Q9ProfileRows.opposite_degree(true, 6) [equality, left ≤ right]
  ⟨[(54, 3), (86, -1), (170, -1), (177, -1), (188, -1), (219, -1)], 0⟩,
  -- 54 matrix[428] lower · Q9ProfileRows.chosen_degree(true, 7) [equality, right ≤ left]
  ⟨[(23, -3), (87, 1), (188, 1), (189, 1), (190, 1), (191, 1)], 0⟩,
  -- 55 matrix[429] upper · Q9ProfileRows.opposite_degree(true, 7) [equality, left ≤ right]
  ⟨[(55, 3), (87, -1), (174, -1), (181, -1), (184, -1), (223, -1)], 0⟩,
  -- 56 matrix[452] upper · Q9ProfileRows.edge_source(true, 8, 1)
  ⟨[(24, -1), (193, 1)], 0⟩,
  -- 57 matrix[456] upper · Q9ProfileRows.edge_source(true, 8, 2)
  ⟨[(24, -1), (194, 1)], 0⟩,
  -- 58 matrix[461] upper · Q9ProfileRows.edge_target(true, 8, 3)
  ⟨[(48, -1), (195, 1)], 0⟩,
  -- 59 matrix[470] upper · Q9ProfileRows.edge_source(true, 9, 1)
  ⟨[(25, -1), (197, 1)], 0⟩,
  -- 60 matrix[474] upper · Q9ProfileRows.edge_source(true, 9, 2)
  ⟨[(25, -1), (198, 1)], 0⟩,
  -- 61 matrix[479] upper · Q9ProfileRows.edge_target(true, 9, 3)
  ⟨[(49, -1), (199, 1)], 0⟩,
  -- 62 matrix[482] lower · Q9ProfileRows.chosen_degree(true, 10) [equality, right ≤ left]
  ⟨[(26, -3), (90, 1), (200, 1), (201, 1), (202, 1), (203, 1)], 0⟩,
  -- 63 matrix[483] upper · Q9ProfileRows.opposite_degree(true, 10) [equality, left ≤ right]
  ⟨[(58, 3), (90, -1), (171, -1), (193, -1), (204, -1), (218, -1)], 0⟩,
  -- 64 matrix[497] upper · Q9ProfileRows.edge_target(true, 10, 3)
  ⟨[(50, -1), (203, 1)], 0⟩,
  -- 65 matrix[500] lower · Q9ProfileRows.chosen_degree(true, 11) [equality, right ≤ left]
  ⟨[(27, -3), (91, 1), (204, 1), (205, 1), (206, 1), (207, 1)], 0⟩,
  -- 66 matrix[501] upper · Q9ProfileRows.opposite_degree(true, 11) [equality, left ≤ right]
  ⟨[(59, 3), (91, -1), (175, -1), (197, -1), (200, -1), (222, -1)], 0⟩,
  -- 67 matrix[515] upper · Q9ProfileRows.edge_target(true, 11, 3)
  ⟨[(51, -1), (207, 1)], 0⟩,
  -- 68 matrix[518] lower · Q9ProfileRows.chosen_degree(true, 12) [equality, right ≤ left]
  ⟨[(28, -3), (92, 1), (208, 1), (209, 1), (210, 1), (211, 1)], 0⟩,
  -- 69 matrix[519] upper · Q9ProfileRows.opposite_degree(true, 12) [equality, left ≤ right]
  ⟨[(60, 3), (92, -1), (179, -1), (194, -1), (212, -1), (217, -1)], 0⟩,
  -- 70 matrix[533] upper · Q9ProfileRows.edge_target(true, 12, 3)
  ⟨[(52, -1), (211, 1)], 0⟩,
  -- 71 matrix[536] lower · Q9ProfileRows.chosen_degree(true, 13) [equality, right ≤ left]
  ⟨[(29, -3), (93, 1), (212, 1), (213, 1), (214, 1), (215, 1)], 0⟩,
  -- 72 matrix[537] upper · Q9ProfileRows.opposite_degree(true, 13) [equality, left ≤ right]
  ⟨[(61, 3), (93, -1), (183, -1), (198, -1), (208, -1), (221, -1)], 0⟩,
  -- 73 matrix[551] upper · Q9ProfileRows.edge_target(true, 13, 3)
  ⟨[(53, -1), (215, 1)], 0⟩,
  -- 74 matrix[554] upper · Q9ProfileRows.chosen_degree(true, 14) [equality, left ≤ right]
  ⟨[(30, 3), (94, -1), (216, -1), (217, -1), (218, -1), (219, -1)], 0⟩,
  -- 75 matrix[555] lower · Q9ProfileRows.opposite_degree(true, 14) [equality, right ≤ left]
  ⟨[(62, -3), (94, 1), (187, 1), (202, 1), (209, 1), (220, 1)], 0⟩,
  -- 76 matrix[561] upper · Q9ProfileRows.edge_target(true, 14, 1)
  ⟨[(60, -1), (217, 1)], 0⟩,
  -- 77 matrix[565] upper · Q9ProfileRows.edge_target(true, 14, 2)
  ⟨[(58, -1), (218, 1)], 0⟩,
  -- 78 matrix[569] upper · Q9ProfileRows.edge_target(true, 14, 3)
  ⟨[(54, -1), (219, 1)], 0⟩,
  -- 79 matrix[572] upper · Q9ProfileRows.chosen_degree(true, 15) [equality, left ≤ right]
  ⟨[(31, 3), (95, -1), (220, -1), (221, -1), (222, -1), (223, -1)], 0⟩,
  -- 80 matrix[573] lower · Q9ProfileRows.opposite_degree(true, 15) [equality, right ≤ left]
  ⟨[(63, -3), (95, 1), (191, 1), (206, 1), (213, 1), (216, 1)], 0⟩,
  -- 81 matrix[579] upper · Q9ProfileRows.edge_target(true, 15, 1)
  ⟨[(61, -1), (221, 1)], 0⟩,
  -- 82 matrix[583] upper · Q9ProfileRows.edge_target(true, 15, 2)
  ⟨[(59, -1), (222, 1)], 0⟩,
  -- 83 matrix[587] upper · Q9ProfileRows.edge_target(true, 15, 3)
  ⟨[(55, -1), (223, 1)], 0⟩,
  -- 84 matrix[590] lower · Q9ProfileRows.direction_sum() [equality, right ≤ left]
  ⟨[(224, -1), (225, -1)], -43⟩,
  -- 85 matrix[591] upper · Q9ProfileRows.total_cap(0)
  ⟨[(0, 1), (16, 1), (32, 1), (48, 1)], 17⟩,
  -- 86 matrix[594] upper · Q9ProfileRows.total_cap(1)
  ⟨[(1, 1), (17, 1), (33, 1), (49, 1)], 17⟩,
  -- 87 matrix[597] upper · Q9ProfileRows.total_cap(2)
  ⟨[(2, 1), (18, 1), (34, 1), (50, 1)], 17⟩,
  -- 88 matrix[600] upper · Q9ProfileRows.total_cap(3)
  ⟨[(3, 1), (19, 1), (35, 1), (51, 1)], 17⟩,
  -- 89 matrix[603] upper · Q9ProfileRows.total_cap(4)
  ⟨[(4, 1), (20, 1), (36, 1), (52, 1)], 17⟩,
  -- 90 matrix[606] upper · Q9ProfileRows.total_cap(5)
  ⟨[(5, 1), (21, 1), (37, 1), (53, 1)], 17⟩,
  -- 91 matrix[610] upper · Q9ProfileRows.mixed_one_hot(6) [equality, left ≤ right]
  ⟨[(226, 1), (227, 1), (228, 1), (229, 1), (230, 1), (231, 1), (232, 1), (233, 1), (234, 1), (235, 1)], 1⟩,
  -- 92 matrix[611] upper · Q9ProfileRows.mixed_chosen(false, 6) [equality, left ≤ right]
  ⟨[(6, 1), (226, -1), (227, -1), (228, -1), (229, -1), (230, -1), (231, -2), (232, -2), (233, -3), (234, -4), (235, -5)], 0⟩,
  -- 93 matrix[612] upper · Q9ProfileRows.mixed_chosen(true, 6) [equality, left ≤ right]
  ⟨[(22, 1), (226, -1), (227, -2), (228, -3), (229, -4), (230, -5), (231, -1), (232, -2), (233, -1), (234, -1), (235, -1)], 0⟩,
  -- 94 matrix[613] upper · Q9ProfileRows.mixed_opposite_cap(6)
  ⟨[(38, 1), (54, 1), (226, -15), (227, -14), (228, -13), (229, -11), (230, -9), (231, -14), (232, -13), (233, -13), (234, -11), (235, -9)], 0⟩,
  -- 95 matrix[615] upper · Q9ProfileRows.mixed_one_hot(7) [equality, left ≤ right]
  ⟨[(236, 1), (237, 1), (238, 1), (239, 1), (240, 1), (241, 1), (242, 1), (243, 1), (244, 1), (245, 1)], 1⟩,
  -- 96 matrix[616] upper · Q9ProfileRows.mixed_chosen(false, 7) [equality, left ≤ right]
  ⟨[(7, 1), (236, -1), (237, -1), (238, -1), (239, -1), (240, -1), (241, -2), (242, -2), (243, -3), (244, -4), (245, -5)], 0⟩,
  -- 97 matrix[617] upper · Q9ProfileRows.mixed_chosen(true, 7) [equality, left ≤ right]
  ⟨[(23, 1), (236, -1), (237, -2), (238, -3), (239, -4), (240, -5), (241, -1), (242, -2), (243, -1), (244, -1), (245, -1)], 0⟩,
  -- 98 matrix[618] upper · Q9ProfileRows.mixed_opposite_cap(7)
  ⟨[(39, 1), (55, 1), (236, -15), (237, -14), (238, -13), (239, -11), (240, -9), (241, -14), (242, -13), (243, -13), (244, -11), (245, -9)], 0⟩,
  -- 99 matrix[620] upper · Q9ProfileRows.mixed_one_hot(8) [equality, left ≤ right]
  ⟨[(246, 1), (247, 1), (248, 1), (249, 1), (250, 1), (251, 1), (252, 1), (253, 1), (254, 1), (255, 1)], 1⟩,
  -- 100 matrix[621] upper · Q9ProfileRows.mixed_chosen(false, 8) [equality, left ≤ right]
  ⟨[(8, 1), (246, -1), (247, -1), (248, -1), (249, -1), (250, -1), (251, -2), (252, -2), (253, -3), (254, -4), (255, -5)], 0⟩,
  -- 101 matrix[622] upper · Q9ProfileRows.mixed_chosen(true, 8) [equality, left ≤ right]
  ⟨[(24, 1), (246, -1), (247, -2), (248, -3), (249, -4), (250, -5), (251, -1), (252, -2), (253, -1), (254, -1), (255, -1)], 0⟩,
  -- 102 matrix[623] upper · Q9ProfileRows.mixed_opposite_cap(8)
  ⟨[(40, 1), (56, 1), (246, -15), (247, -14), (248, -13), (249, -11), (250, -9), (251, -14), (252, -13), (253, -13), (254, -11), (255, -9)], 0⟩,
  -- 103 matrix[625] upper · Q9ProfileRows.mixed_one_hot(9) [equality, left ≤ right]
  ⟨[(256, 1), (257, 1), (258, 1), (259, 1), (260, 1), (261, 1), (262, 1), (263, 1), (264, 1), (265, 1)], 1⟩,
  -- 104 matrix[626] upper · Q9ProfileRows.mixed_chosen(false, 9) [equality, left ≤ right]
  ⟨[(9, 1), (256, -1), (257, -1), (258, -1), (259, -1), (260, -1), (261, -2), (262, -2), (263, -3), (264, -4), (265, -5)], 0⟩,
  -- 105 matrix[627] upper · Q9ProfileRows.mixed_chosen(true, 9) [equality, left ≤ right]
  ⟨[(25, 1), (256, -1), (257, -2), (258, -3), (259, -4), (260, -5), (261, -1), (262, -2), (263, -1), (264, -1), (265, -1)], 0⟩,
  -- 106 matrix[628] upper · Q9ProfileRows.mixed_opposite_cap(9)
  ⟨[(41, 1), (57, 1), (256, -15), (257, -14), (258, -13), (259, -11), (260, -9), (261, -14), (262, -13), (263, -13), (264, -11), (265, -9)], 0⟩,
  -- 107 matrix[630] upper · Q9ProfileRows.mixed_one_hot(10) [equality, left ≤ right]
  ⟨[(266, 1), (267, 1), (268, 1), (269, 1), (270, 1), (271, 1), (272, 1), (273, 1), (274, 1), (275, 1)], 1⟩,
  -- 108 matrix[631] upper · Q9ProfileRows.mixed_chosen(false, 10) [equality, left ≤ right]
  ⟨[(10, 1), (266, -1), (267, -1), (268, -1), (269, -1), (270, -1), (271, -2), (272, -2), (273, -3), (274, -4), (275, -5)], 0⟩,
  -- 109 matrix[632] upper · Q9ProfileRows.mixed_chosen(true, 10) [equality, left ≤ right]
  ⟨[(26, 1), (266, -1), (267, -2), (268, -3), (269, -4), (270, -5), (271, -1), (272, -2), (273, -1), (274, -1), (275, -1)], 0⟩,
  -- 110 matrix[633] upper · Q9ProfileRows.mixed_opposite_cap(10)
  ⟨[(42, 1), (58, 1), (266, -15), (267, -14), (268, -13), (269, -11), (270, -9), (271, -14), (272, -13), (273, -13), (274, -11), (275, -9)], 0⟩,
  -- 111 matrix[635] upper · Q9ProfileRows.mixed_one_hot(11) [equality, left ≤ right]
  ⟨[(276, 1), (277, 1), (278, 1), (279, 1), (280, 1), (281, 1), (282, 1), (283, 1), (284, 1), (285, 1)], 1⟩,
  -- 112 matrix[636] upper · Q9ProfileRows.mixed_chosen(false, 11) [equality, left ≤ right]
  ⟨[(11, 1), (276, -1), (277, -1), (278, -1), (279, -1), (280, -1), (281, -2), (282, -2), (283, -3), (284, -4), (285, -5)], 0⟩,
  -- 113 matrix[637] upper · Q9ProfileRows.mixed_chosen(true, 11) [equality, left ≤ right]
  ⟨[(27, 1), (276, -1), (277, -2), (278, -3), (279, -4), (280, -5), (281, -1), (282, -2), (283, -1), (284, -1), (285, -1)], 0⟩,
  -- 114 matrix[638] upper · Q9ProfileRows.mixed_opposite_cap(11)
  ⟨[(43, 1), (59, 1), (276, -15), (277, -14), (278, -13), (279, -11), (280, -9), (281, -14), (282, -13), (283, -13), (284, -11), (285, -9)], 0⟩,
  -- 115 matrix[640] upper · Q9ProfileRows.mixed_one_hot(12) [equality, left ≤ right]
  ⟨[(286, 1), (287, 1), (288, 1), (289, 1), (290, 1), (291, 1), (292, 1), (293, 1), (294, 1), (295, 1)], 1⟩,
  -- 116 matrix[641] upper · Q9ProfileRows.mixed_chosen(false, 12) [equality, left ≤ right]
  ⟨[(12, 1), (286, -1), (287, -1), (288, -1), (289, -1), (290, -1), (291, -2), (292, -2), (293, -3), (294, -4), (295, -5)], 0⟩,
  -- 117 matrix[642] upper · Q9ProfileRows.mixed_chosen(true, 12) [equality, left ≤ right]
  ⟨[(28, 1), (286, -1), (287, -2), (288, -3), (289, -4), (290, -5), (291, -1), (292, -2), (293, -1), (294, -1), (295, -1)], 0⟩,
  -- 118 matrix[643] upper · Q9ProfileRows.mixed_opposite_cap(12)
  ⟨[(44, 1), (60, 1), (286, -15), (287, -14), (288, -13), (289, -11), (290, -9), (291, -14), (292, -13), (293, -13), (294, -11), (295, -9)], 0⟩,
  -- 119 matrix[645] upper · Q9ProfileRows.mixed_one_hot(13) [equality, left ≤ right]
  ⟨[(296, 1), (297, 1), (298, 1), (299, 1), (300, 1), (301, 1), (302, 1), (303, 1), (304, 1), (305, 1)], 1⟩,
  -- 120 matrix[646] upper · Q9ProfileRows.mixed_chosen(false, 13) [equality, left ≤ right]
  ⟨[(13, 1), (296, -1), (297, -1), (298, -1), (299, -1), (300, -1), (301, -2), (302, -2), (303, -3), (304, -4), (305, -5)], 0⟩,
  -- 121 matrix[647] upper · Q9ProfileRows.mixed_chosen(true, 13) [equality, left ≤ right]
  ⟨[(29, 1), (296, -1), (297, -2), (298, -3), (299, -4), (300, -5), (301, -1), (302, -2), (303, -1), (304, -1), (305, -1)], 0⟩,
  -- 122 matrix[648] upper · Q9ProfileRows.mixed_opposite_cap(13)
  ⟨[(45, 1), (61, 1), (296, -15), (297, -14), (298, -13), (299, -11), (300, -9), (301, -14), (302, -13), (303, -13), (304, -11), (305, -9)], 0⟩,
  -- 123 matrix[649] upper · Q9ProfileRows.total_cap(14)
  ⟨[(14, 1), (30, 1), (46, 1), (62, 1)], 17⟩,
  -- 124 matrix[652] upper · Q9ProfileRows.total_cap(15)
  ⟨[(15, 1), (31, 1), (47, 1), (63, 1)], 17⟩,
  -- 125 matrix[895] upper · Q9ProfileRows.mixed_free_selector(false, 8)
  ⟨[(8, -3), (72, 1), (255, 3)], 0⟩,
  -- 126 matrix[898] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 8)
  ⟨[(40, 2), (72, -1), (255, 32)], 32⟩,
  -- 127 matrix[899] upper · Q9ProfileRows.mixed_free_selector(false, 9)
  ⟨[(9, -3), (73, 1), (265, 3)], 0⟩,
  -- 128 matrix[902] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 9)
  ⟨[(41, 2), (73, -1), (265, 32)], 32⟩,
  -- 129 matrix[1130] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 6)
  ⟨[(38, 1), (226, -9), (227, -8), (228, -7), (229, -3), (230, -3), (231, -9), (232, -8), (233, -9), (234, -9), (235, -9)], 0⟩,
  -- 130 matrix[1134] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 7)
  ⟨[(39, 1), (236, -9), (237, -8), (238, -7), (239, -3), (240, -3), (241, -9), (242, -8), (243, -9), (244, -9), (245, -9)], 0⟩,
  -- 131 matrix[1138] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 8)
  ⟨[(40, 1), (246, -9), (247, -8), (248, -7), (249, -3), (250, -3), (251, -9), (252, -8), (253, -9), (254, -9), (255, -9)], 0⟩,
  -- 132 matrix[1142] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 9)
  ⟨[(41, 1), (256, -9), (257, -8), (258, -7), (259, -3), (260, -3), (261, -9), (262, -8), (263, -9), (264, -9), (265, -9)], 0⟩,
  -- 133 root lower column 46 · Q9ProfileRows.eval_nonneg for .opposite false 14
  ⟨[(46, -1)], 0⟩,
  -- 134 root lower column 47 · Q9ProfileRows.eval_nonneg for .opposite false 15
  ⟨[(47, -1)], 0⟩,
  -- 135 root lower column 48 · Q9ProfileRows.eval_nonneg for .opposite true 0
  ⟨[(48, -1)], 0⟩,
  -- 136 root lower column 49 · Q9ProfileRows.eval_nonneg for .opposite true 1
  ⟨[(49, -1)], 0⟩,
  -- 137 root lower column 50 · Q9ProfileRows.eval_nonneg for .opposite true 2
  ⟨[(50, -1)], 0⟩,
  -- 138 root lower column 51 · Q9ProfileRows.eval_nonneg for .opposite true 3
  ⟨[(51, -1)], 0⟩,
  -- 139 root lower column 52 · Q9ProfileRows.eval_nonneg for .opposite true 4
  ⟨[(52, -1)], 0⟩,
  -- 140 root lower column 53 · Q9ProfileRows.eval_nonneg for .opposite true 5
  ⟨[(53, -1)], 0⟩,
  -- 141 root lower column 121 · Q9ProfileRows.eval_nonneg for .edge false 6 1
  ⟨[(121, -1)], 0⟩,
  -- 142 root lower column 122 · Q9ProfileRows.eval_nonneg for .edge false 6 2
  ⟨[(122, -1)], 0⟩,
  -- 143 root lower column 123 · Q9ProfileRows.eval_nonneg for .edge false 6 3
  ⟨[(123, -1)], 0⟩,
  -- 144 root lower column 125 · Q9ProfileRows.eval_nonneg for .edge false 7 1
  ⟨[(125, -1)], 0⟩,
  -- 145 root lower column 126 · Q9ProfileRows.eval_nonneg for .edge false 7 2
  ⟨[(126, -1)], 0⟩,
  -- 146 root lower column 127 · Q9ProfileRows.eval_nonneg for .edge false 7 3
  ⟨[(127, -1)], 0⟩,
  -- 147 root lower column 131 · Q9ProfileRows.eval_nonneg for .edge false 8 3
  ⟨[(131, -1)], 0⟩,
  -- 148 root lower column 135 · Q9ProfileRows.eval_nonneg for .edge false 9 3
  ⟨[(135, -1)], 0⟩,
  -- 149 root lower column 139 · Q9ProfileRows.eval_nonneg for .edge false 10 3
  ⟨[(139, -1)], 0⟩,
  -- 150 root lower column 143 · Q9ProfileRows.eval_nonneg for .edge false 11 3
  ⟨[(143, -1)], 0⟩,
  -- 151 root lower column 147 · Q9ProfileRows.eval_nonneg for .edge false 12 3
  ⟨[(147, -1)], 0⟩,
  -- 152 root lower column 151 · Q9ProfileRows.eval_nonneg for .edge false 13 3
  ⟨[(151, -1)], 0⟩,
  -- 153 root lower column 155 · Q9ProfileRows.eval_nonneg for .edge false 14 3
  ⟨[(155, -1)], 0⟩,
  -- 154 root lower column 159 · Q9ProfileRows.eval_nonneg for .edge false 15 3
  ⟨[(159, -1)], 0⟩,
  -- 155 root lower column 185 · Q9ProfileRows.eval_nonneg for .edge true 6 1
  ⟨[(185, -1)], 0⟩,
  -- 156 root lower column 186 · Q9ProfileRows.eval_nonneg for .edge true 6 2
  ⟨[(186, -1)], 0⟩,
  -- 157 root lower column 189 · Q9ProfileRows.eval_nonneg for .edge true 7 1
  ⟨[(189, -1)], 0⟩,
  -- 158 root lower column 190 · Q9ProfileRows.eval_nonneg for .edge true 7 2
  ⟨[(190, -1)], 0⟩,
  -- 159 root lower column 202 · Q9ProfileRows.eval_nonneg for .edge true 10 2
  ⟨[(202, -1)], 0⟩,
  -- 160 root lower column 206 · Q9ProfileRows.eval_nonneg for .edge true 11 2
  ⟨[(206, -1)], 0⟩,
  -- 161 root lower column 209 · Q9ProfileRows.eval_nonneg for .edge true 12 1
  ⟨[(209, -1)], 0⟩,
  -- 162 root lower column 213 · Q9ProfileRows.eval_nonneg for .edge true 13 1
  ⟨[(213, -1)], 0⟩,
  -- 163 root lower column 226 · Q9ProfileRows.eval_nonneg for .mix 6 1 1
  ⟨[(226, -1)], 0⟩,
  -- 164 root lower column 227 · Q9ProfileRows.eval_nonneg for .mix 6 1 2
  ⟨[(227, -1)], 0⟩,
  -- 165 root lower column 229 · Q9ProfileRows.eval_nonneg for .mix 6 1 4
  ⟨[(229, -1)], 0⟩,
  -- 166 root lower column 231 · Q9ProfileRows.eval_nonneg for .mix 6 2 1
  ⟨[(231, -1)], 0⟩,
  -- 167 root lower column 232 · Q9ProfileRows.eval_nonneg for .mix 6 2 2
  ⟨[(232, -1)], 0⟩,
  -- 168 root lower column 233 · Q9ProfileRows.eval_nonneg for .mix 6 3 1
  ⟨[(233, -1)], 0⟩,
  -- 169 root lower column 234 · Q9ProfileRows.eval_nonneg for .mix 6 4 1
  ⟨[(234, -1)], 0⟩,
  -- 170 root lower column 236 · Q9ProfileRows.eval_nonneg for .mix 7 1 1
  ⟨[(236, -1)], 0⟩,
  -- 171 root lower column 237 · Q9ProfileRows.eval_nonneg for .mix 7 1 2
  ⟨[(237, -1)], 0⟩,
  -- 172 root lower column 239 · Q9ProfileRows.eval_nonneg for .mix 7 1 4
  ⟨[(239, -1)], 0⟩,
  -- 173 root lower column 241 · Q9ProfileRows.eval_nonneg for .mix 7 2 1
  ⟨[(241, -1)], 0⟩,
  -- 174 root lower column 242 · Q9ProfileRows.eval_nonneg for .mix 7 2 2
  ⟨[(242, -1)], 0⟩,
  -- 175 root lower column 243 · Q9ProfileRows.eval_nonneg for .mix 7 3 1
  ⟨[(243, -1)], 0⟩,
  -- 176 root lower column 244 · Q9ProfileRows.eval_nonneg for .mix 7 4 1
  ⟨[(244, -1)], 0⟩,
  -- 177 root lower column 246 · Q9ProfileRows.eval_nonneg for .mix 8 1 1
  ⟨[(246, -1)], 0⟩,
  -- 178 root lower column 247 · Q9ProfileRows.eval_nonneg for .mix 8 1 2
  ⟨[(247, -1)], 0⟩,
  -- 179 root lower column 248 · Q9ProfileRows.eval_nonneg for .mix 8 1 3
  ⟨[(248, -1)], 0⟩,
  -- 180 root lower column 249 · Q9ProfileRows.eval_nonneg for .mix 8 1 4
  ⟨[(249, -1)], 0⟩,
  -- 181 root lower column 251 · Q9ProfileRows.eval_nonneg for .mix 8 2 1
  ⟨[(251, -1)], 0⟩,
  -- 182 root lower column 252 · Q9ProfileRows.eval_nonneg for .mix 8 2 2
  ⟨[(252, -1)], 0⟩,
  -- 183 root lower column 253 · Q9ProfileRows.eval_nonneg for .mix 8 3 1
  ⟨[(253, -1)], 0⟩,
  -- 184 root lower column 256 · Q9ProfileRows.eval_nonneg for .mix 9 1 1
  ⟨[(256, -1)], 0⟩,
  -- 185 root lower column 257 · Q9ProfileRows.eval_nonneg for .mix 9 1 2
  ⟨[(257, -1)], 0⟩,
  -- 186 root lower column 258 · Q9ProfileRows.eval_nonneg for .mix 9 1 3
  ⟨[(258, -1)], 0⟩,
  -- 187 root lower column 259 · Q9ProfileRows.eval_nonneg for .mix 9 1 4
  ⟨[(259, -1)], 0⟩,
  -- 188 root lower column 261 · Q9ProfileRows.eval_nonneg for .mix 9 2 1
  ⟨[(261, -1)], 0⟩,
  -- 189 root lower column 262 · Q9ProfileRows.eval_nonneg for .mix 9 2 2
  ⟨[(262, -1)], 0⟩,
  -- 190 root lower column 263 · Q9ProfileRows.eval_nonneg for .mix 9 3 1
  ⟨[(263, -1)], 0⟩,
  -- 191 root lower column 266 · Q9ProfileRows.eval_nonneg for .mix 10 1 1
  ⟨[(266, -1)], 0⟩,
  -- 192 root lower column 267 · Q9ProfileRows.eval_nonneg for .mix 10 1 2
  ⟨[(267, -1)], 0⟩,
  -- 193 root lower column 271 · Q9ProfileRows.eval_nonneg for .mix 10 2 1
  ⟨[(271, -1)], 0⟩,
  -- 194 root lower column 276 · Q9ProfileRows.eval_nonneg for .mix 11 1 1
  ⟨[(276, -1)], 0⟩,
  -- 195 root lower column 277 · Q9ProfileRows.eval_nonneg for .mix 11 1 2
  ⟨[(277, -1)], 0⟩,
  -- 196 root lower column 281 · Q9ProfileRows.eval_nonneg for .mix 11 2 1
  ⟨[(281, -1)], 0⟩,
  -- 197 root lower column 286 · Q9ProfileRows.eval_nonneg for .mix 12 1 1
  ⟨[(286, -1)], 0⟩,
  -- 198 root lower column 287 · Q9ProfileRows.eval_nonneg for .mix 12 1 2
  ⟨[(287, -1)], 0⟩,
  -- 199 root lower column 291 · Q9ProfileRows.eval_nonneg for .mix 12 2 1
  ⟨[(291, -1)], 0⟩,
  -- 200 root lower column 296 · Q9ProfileRows.eval_nonneg for .mix 13 1 1
  ⟨[(296, -1)], 0⟩,
  -- 201 root lower column 297 · Q9ProfileRows.eval_nonneg for .mix 13 1 2
  ⟨[(297, -1)], 0⟩,
  -- 202 root lower column 301 · Q9ProfileRows.eval_nonneg for .mix 13 2 1
  ⟨[(301, -1)], 0⟩,
  -- 203 root upper column 14 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 14
  ⟨[(14, 1)], 0⟩,
  -- 204 root upper column 15 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 15
  ⟨[(15, 1)], 0⟩,
  -- 205 root upper column 16 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 0
  ⟨[(16, 1)], 0⟩,
  -- 206 root upper column 17 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 1
  ⟨[(17, 1)], 0⟩,
  -- 207 root upper column 18 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 2
  ⟨[(18, 1)], 0⟩,
  -- 208 root upper column 19 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 3
  ⟨[(19, 1)], 0⟩,
  -- 209 root upper column 20 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 4
  ⟨[(20, 1)], 0⟩,
  -- 210 root upper column 21 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 5
  ⟨[(21, 1)], 0⟩
]

private def certificate : Refutation 314 :=
  (.combination [
    (0, 85162), (1, 39388), (2, 4436), (3, 7629), (4, 7629), (5, 3193),
    (6, 7629), (7, 7629), (8, 3193), (9, 7629), (10, 7629), (11, 8891),
    (12, 3193), (13, 7629), (14, 7629), (15, 8891), (16, 3193), (17, 7629),
    (18, 7629), (19, 8891), (20, 3193), (21, 7629), (22, 7629), (23, 8891),
    (24, 3193), (25, 1262), (26, 1262), (27, 1262), (28, 1262), (29, 76195),
    (30, 39445), (31, 2989), (32, 2989), (33, 16316), (34, 2989), (35, 2989),
    (36, 5978), (37, 5978), (38, 19305), (39, 2989), (40, 2989), (41, 5978),
    (42, 5978), (43, 19305), (44, 13180), (45, 19305), (46, 13180), (47, 19305),
    (48, 13180), (49, 19305), (50, 13180), (51, 19305), (52, 10191), (53, 10191),
    (54, 10191), (55, 10191), (56, 5978), (57, 5978), (58, 13327), (59, 5978),
    (60, 5978), (61, 13327), (62, 2989), (63, 2989), (64, 13327), (65, 2989),
    (66, 2989), (67, 13327), (68, 2989), (69, 2989), (70, 13327), (71, 2989),
    (72, 2989), (73, 13327), (74, 6125), (75, 6125), (76, 12103), (77, 12103),
    (78, 32632), (79, 6125), (80, 6125), (81, 12103), (82, 12103), (83, 32632),
    (84, 369214), (85, 62275), (86, 62275), (87, 62275), (88, 62275), (89, 62275),
    (90, 62275), (91, 1031964), (92, 88948), (93, 106768), (94, 41504), (95, 1031964),
    (96, 88948), (97, 106768), (98, 41504), (99, 889742), (100, 85750), (101, 88151),
    (102, 39445), (103, 889742), (104, 85750), (105, 88151), (106, 39445), (107, 894201),
    (108, 85162), (109, 85162), (110, 42581), (111, 894201), (112, 85162), (113, 85162),
    (114, 42581), (115, 894201), (116, 85162), (117, 85162), (118, 42581), (119, 894201),
    (120, 85162), (121, 85162), (122, 42581), (123, 57820), (124, 57820), (125, 196),
    (126, 196), (127, 196), (128, 196), (129, 11880), (130, 11880), (131, 2744),
    (132, 2744), (133, 18432), (134, 18432), (135, 536), (136, 536), (137, 3525),
    (138, 3525), (139, 3525), (140, 3525), (141, 8891), (142, 8891), (143, 5698),
    (144, 8891), (145, 8891), (146, 5698), (147, 12065), (148, 12065), (149, 12065),
    (150, 12065), (151, 12065), (152, 12065), (153, 3174), (154, 3174), (155, 7202),
    (156, 7202), (157, 7202), (158, 7202), (159, 6125), (160, 6125), (161, 6125),
    (162, 6125), (163, 106768), (164, 53384), (165, 23760), (166, 59324), (167, 5940),
    (168, 11880), (169, 5940), (170, 106768), (171, 53384), (172, 23760), (173, 59324),
    (174, 5940), (175, 11880), (176, 5940), (177, 99470), (178, 53508), (179, 7546),
    (180, 9261), (181, 53165), (182, 7203), (183, 6860), (184, 99470), (185, 53508),
    (186, 7546), (187, 9261), (188, 53165), (189, 7203), (190, 6860), (191, 85162),
    (192, 42581), (193, 42581), (194, 85162), (195, 42581), (196, 42581), (197, 85162),
    (198, 42581), (199, 42581), (200, 85162), (201, 42581), (202, 42581), (203, 27342),
    (204, 27342), (205, 24258), (206, 24258), (207, 46405), (208, 46405), (209, 46405),
    (210, 46405)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem checked : check rows certificate = true := by decide +kernel

private theorem no_profile (x : Fin 314 → ℤ) (h : ∀ r ∈ rows, lhs x r ≤ r.rhs) : False :=
  false_of_checked x rows certificate checked h

open D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
open Q9DisconnectedRowCatalogue

def layout : Bool → Finset Q9MonochromaticProfiles.Mask
  | false => {0, 1, 2, 3, 4, 5}
  | true => {14, 15}

private def exposures : List (Bool × Q9MonochromaticProfiles.Mask) := [(false, 0), (false, 1), (false, 2), (false, 3), (false, 4), (false, 5), (true, 14), (true, 15)]

private def columns : Vector Q9ProfileRows.Variable 314 :=
  ⟨profileColumns layout exposures, by decide +kernel⟩

private def specs : List Spec := [
  .chosenSum false true,
  .oppositeSum false true,
  .edgeSum false 3 false,
  .chosenDegree false 0 false,
  .oppositeDegree false 0 true,
  .edgeTarget false 0 3,
  .chosenDegree false 1 false,
  .oppositeDegree false 1 true,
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
  .edgeTarget false 4 1,
  .edgeTarget false 4 3,
  .chosenDegree false 5 false,
  .oppositeDegree false 5 true,
  .edgeTarget false 5 1,
  .edgeTarget false 5 3,
  .chosenDegree false 6 true,
  .oppositeDegree false 6 false,
  .chosenDegree false 7 true,
  .oppositeDegree false 7 false,
  .chosenSum true true,
  .oppositeSum true true,
  .edgeSum true 1 true,
  .edgeSum true 2 true,
  .edgeSum true 3 true,
  .chosenDegree true 0 false,
  .oppositeDegree true 0 true,
  .edgeTarget true 0 1,
  .edgeTarget true 0 2,
  .edgeSource true 0 3,
  .chosenDegree true 1 false,
  .oppositeDegree true 1 true,
  .edgeTarget true 1 1,
  .edgeTarget true 1 2,
  .edgeSource true 1 3,
  .edgeSource true 2 2,
  .edgeSource true 2 3,
  .edgeSource true 3 2,
  .edgeSource true 3 3,
  .edgeSource true 4 1,
  .edgeSource true 4 3,
  .edgeSource true 5 1,
  .edgeSource true 5 3,
  .chosenDegree true 6 true,
  .oppositeDegree true 6 false,
  .chosenDegree true 7 true,
  .oppositeDegree true 7 false,
  .edgeSource true 8 1,
  .edgeSource true 8 2,
  .edgeTarget true 8 3,
  .edgeSource true 9 1,
  .edgeSource true 9 2,
  .edgeTarget true 9 3,
  .chosenDegree true 10 true,
  .oppositeDegree true 10 false,
  .edgeTarget true 10 3,
  .chosenDegree true 11 true,
  .oppositeDegree true 11 false,
  .edgeTarget true 11 3,
  .chosenDegree true 12 true,
  .oppositeDegree true 12 false,
  .edgeTarget true 12 3,
  .chosenDegree true 13 true,
  .oppositeDegree true 13 false,
  .edgeTarget true 13 3,
  .chosenDegree true 14 false,
  .oppositeDegree true 14 true,
  .edgeTarget true 14 1,
  .edgeTarget true 14 2,
  .edgeTarget true 14 3,
  .chosenDegree true 15 false,
  .oppositeDegree true 15 true,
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
  .mixedOpposite 6,
  .mixedOneHot 7 false,
  .mixedChosen false 7 false,
  .mixedChosen true 7 false,
  .mixedOpposite 7,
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
  .totalCap 14,
  .totalCap 15,
  .mixedFree false 8,
  .mixedFiveOpposite false 8,
  .mixedFree false 9,
  .mixedFiveOpposite false 9,
  .receiver true 6,
  .receiver true 7,
  .receiver true 8,
  .receiver true 9,
  .nonneg (.opposite false 14),
  .nonneg (.opposite false 15),
  .nonneg (.opposite true 0),
  .nonneg (.opposite true 1),
  .nonneg (.opposite true 2),
  .nonneg (.opposite true 3),
  .nonneg (.opposite true 4),
  .nonneg (.opposite true 5),
  .nonneg (.edge false 6 1),
  .nonneg (.edge false 6 2),
  .nonneg (.edge false 6 3),
  .nonneg (.edge false 7 1),
  .nonneg (.edge false 7 2),
  .nonneg (.edge false 7 3),
  .nonneg (.edge false 8 3),
  .nonneg (.edge false 9 3),
  .nonneg (.edge false 10 3),
  .nonneg (.edge false 11 3),
  .nonneg (.edge false 12 3),
  .nonneg (.edge false 13 3),
  .nonneg (.edge false 14 3),
  .nonneg (.edge false 15 3),
  .nonneg (.edge true 6 1),
  .nonneg (.edge true 6 2),
  .nonneg (.edge true 7 1),
  .nonneg (.edge true 7 2),
  .nonneg (.edge true 10 2),
  .nonneg (.edge true 11 2),
  .nonneg (.edge true 12 1),
  .nonneg (.edge true 13 1),
  .nonneg (.mix 6 1 1),
  .nonneg (.mix 6 1 2),
  .nonneg (.mix 6 1 4),
  .nonneg (.mix 6 2 1),
  .nonneg (.mix 6 2 2),
  .nonneg (.mix 6 3 1),
  .nonneg (.mix 6 4 1),
  .nonneg (.mix 7 1 1),
  .nonneg (.mix 7 1 2),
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
  .nonneg (.mix 9 1 1),
  .nonneg (.mix 9 1 2),
  .nonneg (.mix 9 1 3),
  .nonneg (.mix 9 1 4),
  .nonneg (.mix 9 2 1),
  .nonneg (.mix 9 2 2),
  .nonneg (.mix 9 3 1),
  .nonneg (.mix 10 1 1),
  .nonneg (.mix 10 1 2),
  .nonneg (.mix 10 2 1),
  .nonneg (.mix 11 1 1),
  .nonneg (.mix 11 1 2),
  .nonneg (.mix 11 2 1),
  .nonneg (.mix 12 1 1),
  .nonneg (.mix 12 1 2),
  .nonneg (.mix 12 2 1),
  .nonneg (.mix 13 1 1),
  .nonneg (.mix 13 1 2),
  .nonneg (.mix 13 2 1),
  .chosenZero false 14,
  .chosenZero false 15,
  .chosenZero true 0,
  .chosenZero true 1,
  .chosenZero true 2,
  .chosenZero true 3,
  .chosenZero true 4,
  .chosenZero true 5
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

end Q9DisconnectedEightReplay05
