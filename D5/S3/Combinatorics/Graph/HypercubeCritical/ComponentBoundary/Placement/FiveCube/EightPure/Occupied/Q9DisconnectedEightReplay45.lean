/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/EightPure/Occupied/Q9DisconnectedEightReplay45
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact integer refutation for a disconnected eight-pure representative. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9IntegerProfileReplay
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9DisconnectedRowCatalogue

-- Generated from disconnected-exact.jsonl line 45 by generate.py.
-- Pure false masks [11] and pure true masks [0, 1, 2, 5, 6, 7, 12].
-- Row comments name the source and its explicit colour, mask and axis arguments.
-- Lean checks the annotations against the exact sparse rows and layout.

/-! Verified row and integer certificates for a transverse orbit representative. -/

set_option autoImplicit false

namespace Q9DisconnectedEightReplay45
open D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9IntegerProfileReplay

private def rows : List (Row 314) := [
  -- 0 matrix[0] lower · Q9ProfileRows.chosen_sum(false) [equality, right ≤ left]
  ⟨[(0, -1), (1, -1), (2, -1), (3, -1), (4, -1), (5, -1), (6, -1), (7, -1), (8, -1), (9, -1), (10, -1), (11, -1), (12, -1), (13, -1), (14, -1), (15, -1), (224, 3)], 0⟩,
  -- 1 matrix[1] lower · Q9ProfileRows.opposite_sum(false) [equality, right ≤ left]
  ⟨[(32, -1), (33, -1), (34, -1), (35, -1), (36, -1), (37, -1), (38, -1), (39, -1), (40, -1), (41, -1), (42, -1), (43, -1), (44, -1), (45, -1), (46, -1), (47, -1), (224, 3)], 0⟩,
  -- 2 matrix[2] upper · Q9ProfileRows.free_sum(false) [equality, left ≤ right]
  ⟨[(64, 1), (65, 1), (66, 1), (67, 1), (68, 1), (69, 1), (70, 1), (71, 1), (72, 1), (73, 1), (74, 1), (75, 1), (76, 1), (77, 1), (78, 1), (79, 1), (224, -5)], 0⟩,
  -- 3 matrix[3] lower · Q9ProfileRows.edge_sum(false, 0) [equality, right ≤ left]
  ⟨[(96, -1), (100, -1), (104, -1), (108, -1), (112, -1), (116, -1), (120, -1), (124, -1), (128, -1), (132, -1), (136, -1), (140, -1), (144, -1), (148, -1), (152, -1), (156, -1), (224, 1)], 0⟩,
  -- 4 matrix[4] lower · Q9ProfileRows.edge_sum(false, 1) [equality, right ≤ left]
  ⟨[(97, -1), (101, -1), (105, -1), (109, -1), (113, -1), (117, -1), (121, -1), (125, -1), (129, -1), (133, -1), (137, -1), (141, -1), (145, -1), (149, -1), (153, -1), (157, -1), (224, 1)], 0⟩,
  -- 5 matrix[5] lower · Q9ProfileRows.edge_sum(false, 2) [equality, right ≤ left]
  ⟨[(98, -1), (102, -1), (106, -1), (110, -1), (114, -1), (118, -1), (122, -1), (126, -1), (130, -1), (134, -1), (138, -1), (142, -1), (146, -1), (150, -1), (154, -1), (158, -1), (224, 1)], 0⟩,
  -- 6 matrix[6] lower · Q9ProfileRows.edge_sum(false, 3) [equality, right ≤ left]
  ⟨[(99, -1), (103, -1), (107, -1), (111, -1), (115, -1), (119, -1), (123, -1), (127, -1), (131, -1), (135, -1), (139, -1), (143, -1), (147, -1), (151, -1), (155, -1), (159, -1), (224, 1)], 0⟩,
  -- 7 matrix[7] lower · Q9ProfileRows.chosen_degree(false, 0) [equality, right ≤ left]
  ⟨[(0, -3), (64, 1), (96, 1), (97, 1), (98, 1), (99, 1)], 0⟩,
  -- 8 matrix[21] upper · Q9ProfileRows.edge_source(false, 0, 3)
  ⟨[(0, -1), (99, 1)], 0⟩,
  -- 9 matrix[25] lower · Q9ProfileRows.chosen_degree(false, 1) [equality, right ≤ left]
  ⟨[(1, -3), (65, 1), (100, 1), (101, 1), (102, 1), (103, 1)], 0⟩,
  -- 10 matrix[31] upper · Q9ProfileRows.edge_source(false, 1, 1)
  ⟨[(1, -1), (101, 1)], 0⟩,
  -- 11 matrix[39] upper · Q9ProfileRows.edge_source(false, 1, 3)
  ⟨[(1, -1), (103, 1)], 0⟩,
  -- 12 matrix[43] lower · Q9ProfileRows.chosen_degree(false, 2) [equality, right ≤ left]
  ⟨[(2, -3), (66, 1), (104, 1), (105, 1), (106, 1), (107, 1)], 0⟩,
  -- 13 matrix[45] upper · Q9ProfileRows.edge_source(false, 2, 0)
  ⟨[(2, -1), (104, 1)], 0⟩,
  -- 14 matrix[57] upper · Q9ProfileRows.edge_source(false, 2, 3)
  ⟨[(2, -1), (107, 1)], 0⟩,
  -- 15 matrix[61] lower · Q9ProfileRows.chosen_degree(false, 3) [equality, right ≤ left]
  ⟨[(3, -3), (67, 1), (108, 1), (109, 1), (110, 1), (111, 1)], 0⟩,
  -- 16 matrix[62] upper · Q9ProfileRows.opposite_degree(false, 3) [equality, left ≤ right]
  ⟨[(35, 3), (67, -1), (101, -1), (104, -1), (126, -1), (143, -1)], 0⟩,
  -- 17 matrix[79] upper · Q9ProfileRows.chosen_degree(false, 4) [equality, left ≤ right]
  ⟨[(4, 3), (68, -1), (112, -1), (113, -1), (114, -1), (115, -1)], 0⟩,
  -- 18 matrix[82] upper · Q9ProfileRows.edge_target(false, 4, 0)
  ⟨[(37, -1), (112, 1)], 0⟩,
  -- 19 matrix[86] upper · Q9ProfileRows.edge_target(false, 4, 1)
  ⟨[(38, -1), (113, 1)], 0⟩,
  -- 20 matrix[90] upper · Q9ProfileRows.edge_target(false, 4, 2)
  ⟨[(32, -1), (114, 1)], 0⟩,
  -- 21 matrix[93] upper · Q9ProfileRows.edge_source(false, 4, 3)
  ⟨[(4, -1), (115, 1)], 0⟩,
  -- 22 matrix[94] upper · Q9ProfileRows.edge_target(false, 4, 3)
  ⟨[(44, -1), (115, 1)], 0⟩,
  -- 23 matrix[97] lower · Q9ProfileRows.chosen_degree(false, 5) [equality, right ≤ left]
  ⟨[(5, -3), (69, 1), (116, 1), (117, 1), (118, 1), (119, 1)], 0⟩,
  -- 24 matrix[111] upper · Q9ProfileRows.edge_source(false, 5, 3)
  ⟨[(5, -1), (119, 1)], 0⟩,
  -- 25 matrix[115] lower · Q9ProfileRows.chosen_degree(false, 6) [equality, right ≤ left]
  ⟨[(6, -3), (70, 1), (120, 1), (121, 1), (122, 1), (123, 1)], 0⟩,
  -- 26 matrix[129] upper · Q9ProfileRows.edge_source(false, 6, 3)
  ⟨[(6, -1), (123, 1)], 0⟩,
  -- 27 matrix[133] lower · Q9ProfileRows.chosen_degree(false, 7) [equality, right ≤ left]
  ⟨[(7, -3), (71, 1), (124, 1), (125, 1), (126, 1), (127, 1)], 0⟩,
  -- 28 matrix[143] upper · Q9ProfileRows.edge_source(false, 7, 2)
  ⟨[(7, -1), (126, 1)], 0⟩,
  -- 29 matrix[147] upper · Q9ProfileRows.edge_source(false, 7, 3)
  ⟨[(7, -1), (127, 1)], 0⟩,
  -- 30 matrix[152] upper · Q9ProfileRows.opposite_degree(false, 8) [equality, left ≤ right]
  ⟨[(40, 3), (72, -1), (99, -1), (132, -1), (137, -1), (146, -1)], 0⟩,
  -- 31 matrix[166] upper · Q9ProfileRows.edge_target(false, 8, 3)
  ⟨[(32, -1), (131, 1)], 0⟩,
  -- 32 matrix[169] upper · Q9ProfileRows.chosen_degree(false, 9) [equality, left ≤ right]
  ⟨[(9, 3), (73, -1), (132, -1), (133, -1), (134, -1), (135, -1)], 0⟩,
  -- 33 matrix[170] lower · Q9ProfileRows.opposite_degree(false, 9) [equality, right ≤ left]
  ⟨[(41, -3), (73, 1), (103, 1), (128, 1), (141, 1), (150, 1)], 0⟩,
  -- 34 matrix[172] upper · Q9ProfileRows.edge_target(false, 9, 0)
  ⟨[(40, -1), (132, 1)], 0⟩,
  -- 35 matrix[180] upper · Q9ProfileRows.edge_target(false, 9, 2)
  ⟨[(45, -1), (134, 1)], 0⟩,
  -- 36 matrix[184] upper · Q9ProfileRows.edge_target(false, 9, 3)
  ⟨[(33, -1), (135, 1)], 0⟩,
  -- 37 matrix[187] upper · Q9ProfileRows.chosen_degree(false, 10) [equality, left ≤ right]
  ⟨[(10, 3), (74, -1), (136, -1), (137, -1), (138, -1), (139, -1)], 0⟩,
  -- 38 matrix[188] lower · Q9ProfileRows.opposite_degree(false, 10) [equality, right ≤ left]
  ⟨[(42, -3), (74, 1), (107, 1), (129, 1), (140, 1), (154, 1)], 0⟩,
  -- 39 matrix[194] upper · Q9ProfileRows.edge_target(false, 10, 1)
  ⟨[(40, -1), (137, 1)], 0⟩,
  -- 40 matrix[198] upper · Q9ProfileRows.edge_target(false, 10, 2)
  ⟨[(46, -1), (138, 1)], 0⟩,
  -- 41 matrix[202] upper · Q9ProfileRows.edge_target(false, 10, 3)
  ⟨[(34, -1), (139, 1)], 0⟩,
  -- 42 matrix[205] upper · Q9ProfileRows.chosen_degree(false, 11) [equality, left ≤ right]
  ⟨[(11, 3), (75, -1), (140, -1), (141, -1), (142, -1), (143, -1)], 0⟩,
  -- 43 matrix[206] lower · Q9ProfileRows.opposite_degree(false, 11) [equality, right ≤ left]
  ⟨[(43, -3), (75, 1), (111, 1), (133, 1), (136, 1), (158, 1)], 0⟩,
  -- 44 matrix[208] upper · Q9ProfileRows.edge_target(false, 11, 0)
  ⟨[(42, -1), (140, 1)], 0⟩,
  -- 45 matrix[212] upper · Q9ProfileRows.edge_target(false, 11, 1)
  ⟨[(41, -1), (141, 1)], 0⟩,
  -- 46 matrix[216] upper · Q9ProfileRows.edge_target(false, 11, 2)
  ⟨[(47, -1), (142, 1)], 0⟩,
  -- 47 matrix[220] upper · Q9ProfileRows.edge_target(false, 11, 3)
  ⟨[(35, -1), (143, 1)], 0⟩,
  -- 48 matrix[223] lower · Q9ProfileRows.chosen_degree(false, 12) [equality, right ≤ left]
  ⟨[(12, -3), (76, 1), (144, 1), (145, 1), (146, 1), (147, 1)], 0⟩,
  -- 49 matrix[224] lower · Q9ProfileRows.opposite_degree(false, 12) [equality, right ≤ left]
  ⟨[(44, -3), (76, 1), (115, 1), (130, 1), (148, 1), (153, 1)], 0⟩,
  -- 50 matrix[237] upper · Q9ProfileRows.edge_source(false, 12, 3)
  ⟨[(12, -1), (147, 1)], 0⟩,
  -- 51 matrix[242] upper · Q9ProfileRows.opposite_degree(false, 13) [equality, left ≤ right]
  ⟨[(45, 3), (77, -1), (119, -1), (134, -1), (144, -1), (157, -1)], 0⟩,
  -- 52 matrix[256] upper · Q9ProfileRows.edge_target(false, 13, 3)
  ⟨[(37, -1), (151, 1)], 0⟩,
  -- 53 matrix[260] upper · Q9ProfileRows.opposite_degree(false, 14) [equality, left ≤ right]
  ⟨[(46, 3), (78, -1), (123, -1), (138, -1), (145, -1), (156, -1)], 0⟩,
  -- 54 matrix[274] upper · Q9ProfileRows.edge_target(false, 14, 3)
  ⟨[(38, -1), (155, 1)], 0⟩,
  -- 55 matrix[277] upper · Q9ProfileRows.chosen_degree(false, 15) [equality, left ≤ right]
  ⟨[(15, 3), (79, -1), (156, -1), (157, -1), (158, -1), (159, -1)], 0⟩,
  -- 56 matrix[278] lower · Q9ProfileRows.opposite_degree(false, 15) [equality, right ≤ left]
  ⟨[(47, -3), (79, 1), (127, 1), (142, 1), (149, 1), (152, 1)], 0⟩,
  -- 57 matrix[280] upper · Q9ProfileRows.edge_target(false, 15, 0)
  ⟨[(46, -1), (156, 1)], 0⟩,
  -- 58 matrix[284] upper · Q9ProfileRows.edge_target(false, 15, 1)
  ⟨[(45, -1), (157, 1)], 0⟩,
  -- 59 matrix[292] upper · Q9ProfileRows.edge_target(false, 15, 3)
  ⟨[(39, -1), (159, 1)], 0⟩,
  -- 60 matrix[295] lower · Q9ProfileRows.chosen_sum(true) [equality, right ≤ left]
  ⟨[(16, -1), (17, -1), (18, -1), (19, -1), (20, -1), (21, -1), (22, -1), (23, -1), (24, -1), (25, -1), (26, -1), (27, -1), (28, -1), (29, -1), (30, -1), (31, -1), (225, 3)], 0⟩,
  -- 61 matrix[296] lower · Q9ProfileRows.opposite_sum(true) [equality, right ≤ left]
  ⟨[(48, -1), (49, -1), (50, -1), (51, -1), (52, -1), (53, -1), (54, -1), (55, -1), (56, -1), (57, -1), (58, -1), (59, -1), (60, -1), (61, -1), (62, -1), (63, -1), (225, 3)], 0⟩,
  -- 62 matrix[301] upper · Q9ProfileRows.edge_sum(true, 3) [equality, left ≤ right]
  ⟨[(163, 1), (167, 1), (171, 1), (175, 1), (179, 1), (183, 1), (187, 1), (191, 1), (195, 1), (199, 1), (203, 1), (207, 1), (211, 1), (215, 1), (219, 1), (223, 1), (225, -1)], 0⟩,
  -- 63 matrix[375] lower · Q9ProfileRows.opposite_degree(true, 4) [equality, right ≤ left]
  ⟨[(52, -3), (84, 1), (162, 1), (180, 1), (185, 1), (211, 1)], 0⟩,
  -- 64 matrix[446] lower · Q9ProfileRows.chosen_degree(true, 8) [equality, right ≤ left]
  ⟨[(24, -3), (88, 1), (192, 1), (193, 1), (194, 1), (195, 1)], 0⟩,
  -- 65 matrix[447] upper · Q9ProfileRows.opposite_degree(true, 8) [equality, left ≤ right]
  ⟨[(56, 3), (88, -1), (163, -1), (196, -1), (201, -1), (210, -1)], 0⟩,
  -- 66 matrix[464] lower · Q9ProfileRows.chosen_degree(true, 9) [equality, right ≤ left]
  ⟨[(25, -3), (89, 1), (196, 1), (197, 1), (198, 1), (199, 1)], 0⟩,
  -- 67 matrix[465] upper · Q9ProfileRows.opposite_degree(true, 9) [equality, left ≤ right]
  ⟨[(57, 3), (89, -1), (167, -1), (192, -1), (205, -1), (214, -1)], 0⟩,
  -- 68 matrix[482] lower · Q9ProfileRows.chosen_degree(true, 10) [equality, right ≤ left]
  ⟨[(26, -3), (90, 1), (200, 1), (201, 1), (202, 1), (203, 1)], 0⟩,
  -- 69 matrix[483] upper · Q9ProfileRows.opposite_degree(true, 10) [equality, left ≤ right]
  ⟨[(58, 3), (90, -1), (171, -1), (193, -1), (204, -1), (218, -1)], 0⟩,
  -- 70 matrix[500] lower · Q9ProfileRows.chosen_degree(true, 11) [equality, right ≤ left]
  ⟨[(27, -3), (91, 1), (204, 1), (205, 1), (206, 1), (207, 1)], 0⟩,
  -- 71 matrix[501] upper · Q9ProfileRows.opposite_degree(true, 11) [equality, left ≤ right]
  ⟨[(59, 3), (91, -1), (175, -1), (197, -1), (200, -1), (222, -1)], 0⟩,
  -- 72 matrix[518] lower · Q9ProfileRows.chosen_degree(true, 12) [equality, right ≤ left]
  ⟨[(28, -3), (92, 1), (208, 1), (209, 1), (210, 1), (211, 1)], 0⟩,
  -- 73 matrix[519] upper · Q9ProfileRows.opposite_degree(true, 12) [equality, left ≤ right]
  ⟨[(60, 3), (92, -1), (179, -1), (194, -1), (212, -1), (217, -1)], 0⟩,
  -- 74 matrix[536] lower · Q9ProfileRows.chosen_degree(true, 13) [equality, right ≤ left]
  ⟨[(29, -3), (93, 1), (212, 1), (213, 1), (214, 1), (215, 1)], 0⟩,
  -- 75 matrix[537] upper · Q9ProfileRows.opposite_degree(true, 13) [equality, left ≤ right]
  ⟨[(61, 3), (93, -1), (183, -1), (198, -1), (208, -1), (221, -1)], 0⟩,
  -- 76 matrix[554] lower · Q9ProfileRows.chosen_degree(true, 14) [equality, right ≤ left]
  ⟨[(30, -3), (94, 1), (216, 1), (217, 1), (218, 1), (219, 1)], 0⟩,
  -- 77 matrix[555] upper · Q9ProfileRows.opposite_degree(true, 14) [equality, left ≤ right]
  ⟨[(62, 3), (94, -1), (187, -1), (202, -1), (209, -1), (220, -1)], 0⟩,
  -- 78 matrix[572] lower · Q9ProfileRows.chosen_degree(true, 15) [equality, right ≤ left]
  ⟨[(31, -3), (95, 1), (220, 1), (221, 1), (222, 1), (223, 1)], 0⟩,
  -- 79 matrix[573] upper · Q9ProfileRows.opposite_degree(true, 15) [equality, left ≤ right]
  ⟨[(63, 3), (95, -1), (191, -1), (206, -1), (213, -1), (216, -1)], 0⟩,
  -- 80 matrix[590] lower · Q9ProfileRows.direction_sum() [equality, right ≤ left]
  ⟨[(224, -1), (225, -1)], -43⟩,
  -- 81 matrix[591] upper · Q9ProfileRows.total_cap(0)
  ⟨[(0, 1), (16, 1), (32, 1), (48, 1)], 17⟩,
  -- 82 matrix[594] upper · Q9ProfileRows.total_cap(1)
  ⟨[(1, 1), (17, 1), (33, 1), (49, 1)], 17⟩,
  -- 83 matrix[597] upper · Q9ProfileRows.total_cap(2)
  ⟨[(2, 1), (18, 1), (34, 1), (50, 1)], 17⟩,
  -- 84 matrix[601] upper · Q9ProfileRows.mixed_one_hot(3) [equality, left ≤ right]
  ⟨[(226, 1), (227, 1), (228, 1), (229, 1), (230, 1), (231, 1), (232, 1), (233, 1), (234, 1), (235, 1)], 1⟩,
  -- 85 matrix[602] upper · Q9ProfileRows.mixed_chosen(false, 3) [equality, left ≤ right]
  ⟨[(3, 1), (226, -1), (227, -1), (228, -1), (229, -1), (230, -1), (231, -2), (232, -2), (233, -3), (234, -4), (235, -5)], 0⟩,
  -- 86 matrix[603] upper · Q9ProfileRows.mixed_chosen(true, 3) [equality, left ≤ right]
  ⟨[(19, 1), (226, -1), (227, -2), (228, -3), (229, -4), (230, -5), (231, -1), (232, -2), (233, -1), (234, -1), (235, -1)], 0⟩,
  -- 87 matrix[604] upper · Q9ProfileRows.mixed_opposite_cap(3)
  ⟨[(35, 1), (51, 1), (226, -15), (227, -14), (228, -13), (229, -11), (230, -9), (231, -14), (232, -13), (233, -13), (234, -11), (235, -9)], 0⟩,
  -- 88 matrix[606] upper · Q9ProfileRows.mixed_one_hot(4) [equality, left ≤ right]
  ⟨[(236, 1), (237, 1), (238, 1), (239, 1), (240, 1), (241, 1), (242, 1), (243, 1), (244, 1), (245, 1)], 1⟩,
  -- 89 matrix[607] upper · Q9ProfileRows.mixed_chosen(false, 4) [equality, left ≤ right]
  ⟨[(4, 1), (236, -1), (237, -1), (238, -1), (239, -1), (240, -1), (241, -2), (242, -2), (243, -3), (244, -4), (245, -5)], 0⟩,
  -- 90 matrix[608] upper · Q9ProfileRows.mixed_chosen(true, 4) [equality, left ≤ right]
  ⟨[(20, 1), (236, -1), (237, -2), (238, -3), (239, -4), (240, -5), (241, -1), (242, -2), (243, -1), (244, -1), (245, -1)], 0⟩,
  -- 91 matrix[609] upper · Q9ProfileRows.mixed_opposite_cap(4)
  ⟨[(36, 1), (52, 1), (236, -15), (237, -14), (238, -13), (239, -11), (240, -9), (241, -14), (242, -13), (243, -13), (244, -11), (245, -9)], 0⟩,
  -- 92 matrix[610] upper · Q9ProfileRows.total_cap(5)
  ⟨[(5, 1), (21, 1), (37, 1), (53, 1)], 17⟩,
  -- 93 matrix[613] upper · Q9ProfileRows.total_cap(6)
  ⟨[(6, 1), (22, 1), (38, 1), (54, 1)], 17⟩,
  -- 94 matrix[616] upper · Q9ProfileRows.total_cap(7)
  ⟨[(7, 1), (23, 1), (39, 1), (55, 1)], 17⟩,
  -- 95 matrix[620] upper · Q9ProfileRows.mixed_one_hot(8) [equality, left ≤ right]
  ⟨[(246, 1), (247, 1), (248, 1), (249, 1), (250, 1), (251, 1), (252, 1), (253, 1), (254, 1), (255, 1)], 1⟩,
  -- 96 matrix[621] upper · Q9ProfileRows.mixed_chosen(false, 8) [equality, left ≤ right]
  ⟨[(8, 1), (246, -1), (247, -1), (248, -1), (249, -1), (250, -1), (251, -2), (252, -2), (253, -3), (254, -4), (255, -5)], 0⟩,
  -- 97 matrix[622] upper · Q9ProfileRows.mixed_chosen(true, 8) [equality, left ≤ right]
  ⟨[(24, 1), (246, -1), (247, -2), (248, -3), (249, -4), (250, -5), (251, -1), (252, -2), (253, -1), (254, -1), (255, -1)], 0⟩,
  -- 98 matrix[623] upper · Q9ProfileRows.mixed_opposite_cap(8)
  ⟨[(40, 1), (56, 1), (246, -15), (247, -14), (248, -13), (249, -11), (250, -9), (251, -14), (252, -13), (253, -13), (254, -11), (255, -9)], 0⟩,
  -- 99 matrix[625] upper · Q9ProfileRows.mixed_one_hot(9) [equality, left ≤ right]
  ⟨[(256, 1), (257, 1), (258, 1), (259, 1), (260, 1), (261, 1), (262, 1), (263, 1), (264, 1), (265, 1)], 1⟩,
  -- 100 matrix[626] upper · Q9ProfileRows.mixed_chosen(false, 9) [equality, left ≤ right]
  ⟨[(9, 1), (256, -1), (257, -1), (258, -1), (259, -1), (260, -1), (261, -2), (262, -2), (263, -3), (264, -4), (265, -5)], 0⟩,
  -- 101 matrix[627] upper · Q9ProfileRows.mixed_chosen(true, 9) [equality, left ≤ right]
  ⟨[(25, 1), (256, -1), (257, -2), (258, -3), (259, -4), (260, -5), (261, -1), (262, -2), (263, -1), (264, -1), (265, -1)], 0⟩,
  -- 102 matrix[628] upper · Q9ProfileRows.mixed_opposite_cap(9)
  ⟨[(41, 1), (57, 1), (256, -15), (257, -14), (258, -13), (259, -11), (260, -9), (261, -14), (262, -13), (263, -13), (264, -11), (265, -9)], 0⟩,
  -- 103 matrix[630] upper · Q9ProfileRows.mixed_one_hot(10) [equality, left ≤ right]
  ⟨[(266, 1), (267, 1), (268, 1), (269, 1), (270, 1), (271, 1), (272, 1), (273, 1), (274, 1), (275, 1)], 1⟩,
  -- 104 matrix[631] upper · Q9ProfileRows.mixed_chosen(false, 10) [equality, left ≤ right]
  ⟨[(10, 1), (266, -1), (267, -1), (268, -1), (269, -1), (270, -1), (271, -2), (272, -2), (273, -3), (274, -4), (275, -5)], 0⟩,
  -- 105 matrix[632] upper · Q9ProfileRows.mixed_chosen(true, 10) [equality, left ≤ right]
  ⟨[(26, 1), (266, -1), (267, -2), (268, -3), (269, -4), (270, -5), (271, -1), (272, -2), (273, -1), (274, -1), (275, -1)], 0⟩,
  -- 106 matrix[633] upper · Q9ProfileRows.mixed_opposite_cap(10)
  ⟨[(42, 1), (58, 1), (266, -15), (267, -14), (268, -13), (269, -11), (270, -9), (271, -14), (272, -13), (273, -13), (274, -11), (275, -9)], 0⟩,
  -- 107 matrix[634] upper · Q9ProfileRows.total_cap(11)
  ⟨[(11, 1), (27, 1), (43, 1), (59, 1)], 17⟩,
  -- 108 matrix[637] upper · Q9ProfileRows.total_cap(12)
  ⟨[(12, 1), (28, 1), (44, 1), (60, 1)], 17⟩,
  -- 109 matrix[641] upper · Q9ProfileRows.mixed_one_hot(13) [equality, left ≤ right]
  ⟨[(276, 1), (277, 1), (278, 1), (279, 1), (280, 1), (281, 1), (282, 1), (283, 1), (284, 1), (285, 1)], 1⟩,
  -- 110 matrix[642] upper · Q9ProfileRows.mixed_chosen(false, 13) [equality, left ≤ right]
  ⟨[(13, 1), (276, -1), (277, -1), (278, -1), (279, -1), (280, -1), (281, -2), (282, -2), (283, -3), (284, -4), (285, -5)], 0⟩,
  -- 111 matrix[643] upper · Q9ProfileRows.mixed_chosen(true, 13) [equality, left ≤ right]
  ⟨[(29, 1), (276, -1), (277, -2), (278, -3), (279, -4), (280, -5), (281, -1), (282, -2), (283, -1), (284, -1), (285, -1)], 0⟩,
  -- 112 matrix[644] upper · Q9ProfileRows.mixed_opposite_cap(13)
  ⟨[(45, 1), (61, 1), (276, -15), (277, -14), (278, -13), (279, -11), (280, -9), (281, -14), (282, -13), (283, -13), (284, -11), (285, -9)], 0⟩,
  -- 113 matrix[646] upper · Q9ProfileRows.mixed_one_hot(14) [equality, left ≤ right]
  ⟨[(286, 1), (287, 1), (288, 1), (289, 1), (290, 1), (291, 1), (292, 1), (293, 1), (294, 1), (295, 1)], 1⟩,
  -- 114 matrix[647] upper · Q9ProfileRows.mixed_chosen(false, 14) [equality, left ≤ right]
  ⟨[(14, 1), (286, -1), (287, -1), (288, -1), (289, -1), (290, -1), (291, -2), (292, -2), (293, -3), (294, -4), (295, -5)], 0⟩,
  -- 115 matrix[648] upper · Q9ProfileRows.mixed_chosen(true, 14) [equality, left ≤ right]
  ⟨[(30, 1), (286, -1), (287, -2), (288, -3), (289, -4), (290, -5), (291, -1), (292, -2), (293, -1), (294, -1), (295, -1)], 0⟩,
  -- 116 matrix[649] upper · Q9ProfileRows.mixed_opposite_cap(14)
  ⟨[(46, 1), (62, 1), (286, -15), (287, -14), (288, -13), (289, -11), (290, -9), (291, -14), (292, -13), (293, -13), (294, -11), (295, -9)], 0⟩,
  -- 117 matrix[651] upper · Q9ProfileRows.mixed_one_hot(15) [equality, left ≤ right]
  ⟨[(296, 1), (297, 1), (298, 1), (299, 1), (300, 1), (301, 1), (302, 1), (303, 1), (304, 1), (305, 1)], 1⟩,
  -- 118 matrix[652] upper · Q9ProfileRows.mixed_chosen(false, 15) [equality, left ≤ right]
  ⟨[(15, 1), (296, -1), (297, -1), (298, -1), (299, -1), (300, -1), (301, -2), (302, -2), (303, -3), (304, -4), (305, -5)], 0⟩,
  -- 119 matrix[653] upper · Q9ProfileRows.mixed_chosen(true, 15) [equality, left ≤ right]
  ⟨[(31, 1), (296, -1), (297, -2), (298, -3), (299, -4), (300, -5), (301, -1), (302, -2), (303, -1), (304, -1), (305, -1)], 0⟩,
  -- 120 matrix[654] upper · Q9ProfileRows.mixed_opposite_cap(15)
  ⟨[(47, 1), (63, 1), (296, -15), (297, -14), (298, -13), (299, -11), (300, -9), (301, -14), (302, -13), (303, -13), (304, -11), (305, -9)], 0⟩,
  -- 121 matrix[664] upper · Q9ProfileRows.exposure_link(true, 1, 1)
  ⟨[(235, 1), (308, -1)], 0⟩,
  -- 122 matrix[665] upper · Q9ProfileRows.exposure_cap(true, 1)
  ⟨[(17, 1), (308, 6)], 14⟩,
  -- 123 matrix[667] upper · Q9ProfileRows.exposure_link(true, 2, 0)
  ⟨[(235, 1), (309, -1)], 0⟩,
  -- 124 matrix[668] upper · Q9ProfileRows.exposure_cap(true, 2)
  ⟨[(18, 1), (309, 6)], 14⟩,
  -- 125 matrix[675] upper · Q9ProfileRows.exposure_link(true, 7, 2)
  ⟨[(235, 1), (312, -1)], 0⟩,
  -- 126 matrix[677] upper · Q9ProfileRows.exposure_cap(true, 7)
  ⟨[(23, 1), (312, 6)], 14⟩,
  -- 127 matrix[888] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 3)
  ⟨[(51, 1), (226, -9), (227, -9), (228, -9), (229, -9), (230, -9), (231, -8), (232, -8), (233, -7), (234, -3), (235, -3)], 0⟩,
  -- 128 matrix[890] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 3)
  ⟨[(35, 2), (67, -1), (235, 32)], 32⟩,
  -- 129 matrix[892] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 4)
  ⟨[(52, 1), (236, -9), (237, -9), (238, -9), (239, -9), (240, -9), (241, -8), (242, -8), (243, -7), (244, -3), (245, -3)], 0⟩,
  -- 130 matrix[896] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 8)
  ⟨[(56, 1), (246, -9), (247, -9), (248, -9), (249, -9), (250, -9), (251, -8), (252, -8), (253, -7), (254, -3), (255, -3)], 0⟩,
  -- 131 matrix[908] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 13)
  ⟨[(61, 1), (276, -9), (277, -9), (278, -9), (279, -9), (280, -9), (281, -8), (282, -8), (283, -7), (284, -3), (285, -3)], 0⟩,
  -- 132 matrix[912] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 14)
  ⟨[(62, 1), (286, -9), (287, -9), (288, -9), (289, -9), (290, -9), (291, -8), (292, -8), (293, -7), (294, -3), (295, -3)], 0⟩,
  -- 133 matrix[927] upper · Q9ProfileRows.edge_overlap(true, 0, 2)
  ⟨[(16, 1), (52, 1), (162, -1)], 16⟩,
  -- 134 matrix[981] upper · Q9ProfileRows.edge_overlap(true, 5, 0)
  ⟨[(21, 1), (52, 1), (180, -1)], 16⟩,
  -- 135 matrix[996] upper · Q9ProfileRows.edge_overlap(true, 6, 1)
  ⟨[(22, 1), (52, 1), (185, -1)], 16⟩,
  -- 136 matrix[1074] upper · Q9ProfileRows.edge_overlap(true, 12, 3)
  ⟨[(28, 1), (52, 1), (211, -1)], 16⟩,
  -- 137 matrix[1120] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 4)
  ⟨[(52, 2), (84, -1), (240, 32)], 32⟩,
  -- 138 matrix[1121] upper · Q9ProfileRows.mixed_free_selector(true, 8)
  ⟨[(24, -3), (88, 1), (250, 3)], 0⟩,
  -- 139 matrix[1124] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 8)
  ⟨[(56, 2), (88, -1), (250, 32)], 32⟩,
  -- 140 matrix[1133] upper · Q9ProfileRows.mixed_free_selector(true, 13)
  ⟨[(29, -3), (93, 1), (280, 3)], 0⟩,
  -- 141 matrix[1136] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 13)
  ⟨[(61, 2), (93, -1), (280, 32)], 32⟩,
  -- 142 matrix[1137] upper · Q9ProfileRows.mixed_free_selector(true, 14)
  ⟨[(30, -3), (94, 1), (290, 3)], 0⟩,
  -- 143 matrix[1140] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 14)
  ⟨[(62, 2), (94, -1), (290, 32)], 32⟩,
  -- 144 matrix[1145] upper · Q9ProfileRows.opposite_zero_of_mixed_degree_le_two(true, 0)
  ⟨[(32, 1)], 0⟩,
  -- 145 matrix[1148] upper · Q9ProfileRows.opposite_zero_of_mixed_degree_le_two(true, 1)
  ⟨[(33, 1)], 0⟩,
  -- 146 matrix[1151] upper · Q9ProfileRows.opposite_zero_of_mixed_degree_le_two(true, 2)
  ⟨[(34, 1)], 0⟩,
  -- 147 matrix[1154] upper · Q9ProfileRows.opposite_zero_of_mixed_degree_le_two(true, 5)
  ⟨[(37, 1)], 0⟩,
  -- 148 matrix[1157] upper · Q9ProfileRows.opposite_zero_of_mixed_degree_le_two(true, 6)
  ⟨[(38, 1)], 0⟩,
  -- 149 matrix[1160] upper · Q9ProfileRows.opposite_zero_of_mixed_degree_le_two(true, 7)
  ⟨[(39, 1)], 0⟩,
  -- 150 matrix[1164] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.2(true, 12, 0)
  ⟨[(28, 2), (44, 2), (60, 1)], 29⟩,
  -- 151 root lower column 59 · Q9ProfileRows.eval_nonneg for .opposite true 11
  ⟨[(59, -1)], 0⟩,
  -- 152 root lower column 64 · Q9ProfileRows.eval_nonneg for .free false 0
  ⟨[(64, -1)], 0⟩,
  -- 153 root lower column 65 · Q9ProfileRows.eval_nonneg for .free false 1
  ⟨[(65, -1)], 0⟩,
  -- 154 root lower column 66 · Q9ProfileRows.eval_nonneg for .free false 2
  ⟨[(66, -1)], 0⟩,
  -- 155 root lower column 69 · Q9ProfileRows.eval_nonneg for .free false 5
  ⟨[(69, -1)], 0⟩,
  -- 156 root lower column 70 · Q9ProfileRows.eval_nonneg for .free false 6
  ⟨[(70, -1)], 0⟩,
  -- 157 root lower column 71 · Q9ProfileRows.eval_nonneg for .free false 7
  ⟨[(71, -1)], 0⟩,
  -- 158 root lower column 76 · Q9ProfileRows.eval_nonneg for .free false 12
  ⟨[(76, -1)], 0⟩,
  -- 159 root lower column 108 · Q9ProfileRows.eval_nonneg for .edge false 3 0
  ⟨[(108, -1)], 0⟩,
  -- 160 root lower column 109 · Q9ProfileRows.eval_nonneg for .edge false 3 1
  ⟨[(109, -1)], 0⟩,
  -- 161 root lower column 110 · Q9ProfileRows.eval_nonneg for .edge false 3 2
  ⟨[(110, -1)], 0⟩,
  -- 162 root lower column 133 · Q9ProfileRows.eval_nonneg for .edge false 9 1
  ⟨[(133, -1)], 0⟩,
  -- 163 root lower column 136 · Q9ProfileRows.eval_nonneg for .edge false 10 0
  ⟨[(136, -1)], 0⟩,
  -- 164 root lower column 158 · Q9ProfileRows.eval_nonneg for .edge false 15 2
  ⟨[(158, -1)], 0⟩,
  -- 165 root lower column 195 · Q9ProfileRows.eval_nonneg for .edge true 8 3
  ⟨[(195, -1)], 0⟩,
  -- 166 root lower column 199 · Q9ProfileRows.eval_nonneg for .edge true 9 3
  ⟨[(199, -1)], 0⟩,
  -- 167 root lower column 203 · Q9ProfileRows.eval_nonneg for .edge true 10 3
  ⟨[(203, -1)], 0⟩,
  -- 168 root lower column 207 · Q9ProfileRows.eval_nonneg for .edge true 11 3
  ⟨[(207, -1)], 0⟩,
  -- 169 root lower column 215 · Q9ProfileRows.eval_nonneg for .edge true 13 3
  ⟨[(215, -1)], 0⟩,
  -- 170 root lower column 219 · Q9ProfileRows.eval_nonneg for .edge true 14 3
  ⟨[(219, -1)], 0⟩,
  -- 171 root lower column 223 · Q9ProfileRows.eval_nonneg for .edge true 15 3
  ⟨[(223, -1)], 0⟩,
  -- 172 root lower column 224 · Q9ProfileRows.direction_lower for .direction false
  ⟨[(224, -1)], -11⟩,
  -- 173 root lower column 226 · Q9ProfileRows.eval_nonneg for .mix 3 1 1
  ⟨[(226, -1)], 0⟩,
  -- 174 root lower column 227 · Q9ProfileRows.eval_nonneg for .mix 3 1 2
  ⟨[(227, -1)], 0⟩,
  -- 175 root lower column 228 · Q9ProfileRows.eval_nonneg for .mix 3 1 3
  ⟨[(228, -1)], 0⟩,
  -- 176 root lower column 229 · Q9ProfileRows.eval_nonneg for .mix 3 1 4
  ⟨[(229, -1)], 0⟩,
  -- 177 root lower column 231 · Q9ProfileRows.eval_nonneg for .mix 3 2 1
  ⟨[(231, -1)], 0⟩,
  -- 178 root lower column 232 · Q9ProfileRows.eval_nonneg for .mix 3 2 2
  ⟨[(232, -1)], 0⟩,
  -- 179 root lower column 234 · Q9ProfileRows.eval_nonneg for .mix 3 4 1
  ⟨[(234, -1)], 0⟩,
  -- 180 root lower column 236 · Q9ProfileRows.eval_nonneg for .mix 4 1 1
  ⟨[(236, -1)], 0⟩,
  -- 181 root lower column 237 · Q9ProfileRows.eval_nonneg for .mix 4 1 2
  ⟨[(237, -1)], 0⟩,
  -- 182 root lower column 238 · Q9ProfileRows.eval_nonneg for .mix 4 1 3
  ⟨[(238, -1)], 0⟩,
  -- 183 root lower column 241 · Q9ProfileRows.eval_nonneg for .mix 4 2 1
  ⟨[(241, -1)], 0⟩,
  -- 184 root lower column 242 · Q9ProfileRows.eval_nonneg for .mix 4 2 2
  ⟨[(242, -1)], 0⟩,
  -- 185 root lower column 244 · Q9ProfileRows.eval_nonneg for .mix 4 4 1
  ⟨[(244, -1)], 0⟩,
  -- 186 root lower column 246 · Q9ProfileRows.eval_nonneg for .mix 8 1 1
  ⟨[(246, -1)], 0⟩,
  -- 187 root lower column 247 · Q9ProfileRows.eval_nonneg for .mix 8 1 2
  ⟨[(247, -1)], 0⟩,
  -- 188 root lower column 248 · Q9ProfileRows.eval_nonneg for .mix 8 1 3
  ⟨[(248, -1)], 0⟩,
  -- 189 root lower column 251 · Q9ProfileRows.eval_nonneg for .mix 8 2 1
  ⟨[(251, -1)], 0⟩,
  -- 190 root lower column 252 · Q9ProfileRows.eval_nonneg for .mix 8 2 2
  ⟨[(252, -1)], 0⟩,
  -- 191 root lower column 253 · Q9ProfileRows.eval_nonneg for .mix 8 3 1
  ⟨[(253, -1)], 0⟩,
  -- 192 root lower column 254 · Q9ProfileRows.eval_nonneg for .mix 8 4 1
  ⟨[(254, -1)], 0⟩,
  -- 193 root lower column 256 · Q9ProfileRows.eval_nonneg for .mix 9 1 1
  ⟨[(256, -1)], 0⟩,
  -- 194 root lower column 257 · Q9ProfileRows.eval_nonneg for .mix 9 1 2
  ⟨[(257, -1)], 0⟩,
  -- 195 root lower column 261 · Q9ProfileRows.eval_nonneg for .mix 9 2 1
  ⟨[(261, -1)], 0⟩,
  -- 196 root lower column 266 · Q9ProfileRows.eval_nonneg for .mix 10 1 1
  ⟨[(266, -1)], 0⟩,
  -- 197 root lower column 267 · Q9ProfileRows.eval_nonneg for .mix 10 1 2
  ⟨[(267, -1)], 0⟩,
  -- 198 root lower column 271 · Q9ProfileRows.eval_nonneg for .mix 10 2 1
  ⟨[(271, -1)], 0⟩,
  -- 199 root lower column 276 · Q9ProfileRows.eval_nonneg for .mix 13 1 1
  ⟨[(276, -1)], 0⟩,
  -- 200 root lower column 277 · Q9ProfileRows.eval_nonneg for .mix 13 1 2
  ⟨[(277, -1)], 0⟩,
  -- 201 root lower column 278 · Q9ProfileRows.eval_nonneg for .mix 13 1 3
  ⟨[(278, -1)], 0⟩,
  -- 202 root lower column 281 · Q9ProfileRows.eval_nonneg for .mix 13 2 1
  ⟨[(281, -1)], 0⟩,
  -- 203 root lower column 282 · Q9ProfileRows.eval_nonneg for .mix 13 2 2
  ⟨[(282, -1)], 0⟩,
  -- 204 root lower column 283 · Q9ProfileRows.eval_nonneg for .mix 13 3 1
  ⟨[(283, -1)], 0⟩,
  -- 205 root lower column 284 · Q9ProfileRows.eval_nonneg for .mix 13 4 1
  ⟨[(284, -1)], 0⟩,
  -- 206 root lower column 286 · Q9ProfileRows.eval_nonneg for .mix 14 1 1
  ⟨[(286, -1)], 0⟩,
  -- 207 root lower column 287 · Q9ProfileRows.eval_nonneg for .mix 14 1 2
  ⟨[(287, -1)], 0⟩,
  -- 208 root lower column 288 · Q9ProfileRows.eval_nonneg for .mix 14 1 3
  ⟨[(288, -1)], 0⟩,
  -- 209 root lower column 291 · Q9ProfileRows.eval_nonneg for .mix 14 2 1
  ⟨[(291, -1)], 0⟩,
  -- 210 root lower column 292 · Q9ProfileRows.eval_nonneg for .mix 14 2 2
  ⟨[(292, -1)], 0⟩,
  -- 211 root lower column 293 · Q9ProfileRows.eval_nonneg for .mix 14 3 1
  ⟨[(293, -1)], 0⟩,
  -- 212 root lower column 294 · Q9ProfileRows.eval_nonneg for .mix 14 4 1
  ⟨[(294, -1)], 0⟩,
  -- 213 root lower column 296 · Q9ProfileRows.eval_nonneg for .mix 15 1 1
  ⟨[(296, -1)], 0⟩,
  -- 214 root lower column 297 · Q9ProfileRows.eval_nonneg for .mix 15 1 2
  ⟨[(297, -1)], 0⟩,
  -- 215 root lower column 301 · Q9ProfileRows.eval_nonneg for .mix 15 2 1
  ⟨[(301, -1)], 0⟩,
  -- 216 root upper column 0 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 0
  ⟨[(0, 1)], 0⟩,
  -- 217 root upper column 1 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 1
  ⟨[(1, 1)], 0⟩,
  -- 218 root upper column 2 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 2
  ⟨[(2, 1)], 0⟩,
  -- 219 root upper column 3 · Q9ProfileRows.chosen_upper_mixed for .chosen false 3
  ⟨[(3, 1)], 5⟩,
  -- 220 root upper column 5 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 5
  ⟨[(5, 1)], 0⟩,
  -- 221 root upper column 6 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 6
  ⟨[(6, 1)], 0⟩,
  -- 222 root upper column 7 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 7
  ⟨[(7, 1)], 0⟩,
  -- 223 root upper column 12 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 12
  ⟨[(12, 1)], 0⟩,
  -- 224 root upper column 27 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 11
  ⟨[(27, 1)], 0⟩
]

private def certificate : Refutation 314 :=
  (.combination [
    (0, 8082480), (1, 2071296), (2, 60752), (3, 188128), (4, 188128), (5, 188128),
    (6, 3961088), (7, 188128), (8, 3833712), (9, 188128), (10, 2907447), (11, 3584832),
    (12, 188128), (13, 2907447), (14, 3584832), (15, 2989600), (16, 2907447), (17, 60752),
    (18, 248880), (19, 248880), (20, 248880), (21, 384960), (22, 3448752), (23, 188128),
    (24, 3833712), (25, 188128), (26, 3833712), (27, 188128), (28, 2907447), (29, 3584832),
    (30, 60752), (31, 3961088), (32, 248880), (33, 188128), (34, 497760), (35, 497760),
    (36, 4209968), (37, 248880), (38, 188128), (39, 497760), (40, 497760), (41, 4209968),
    (42, 1032240), (43, 971488), (44, 1032240), (45, 1032240), (46, 1032240), (47, 7900775),
    (48, 248880), (49, 188128), (50, 3712208), (51, 60752), (52, 3961088), (53, 60752),
    (54, 3961088), (55, 248880), (56, 188128), (57, 497760), (58, 497760), (59, 4209968),
    (60, 5523456), (61, 5480304), (62, 604128), (63, 43152), (64, 604128), (65, 604128),
    (66, 604128), (67, 604128), (68, 604128), (69, 604128), (70, 604128), (71, 604128),
    (72, 604128), (73, 604128), (74, 604128), (75, 604128), (76, 604128), (77, 604128),
    (78, 604128), (79, 604128), (80, 32407152), (81, 5480304), (82, 5480304), (83, 5480304),
    (84, 90575472), (85, 13635456), (86, 5523456), (87, 963920), (88, 71804928), (89, 8285184),
    (90, 5523456), (91, 2071296), (92, 5480304), (93, 5480304), (94, 5480304), (95, 75912480),
    (96, 8082480), (97, 7482720), (98, 2884560), (99, 77026320), (100, 7335840), (101, 7335840),
    (102, 3667920), (103, 77026320), (104, 7335840), (105, 7335840), (106, 3667920), (107, 4985760),
    (108, 1251408), (109, 75912480), (110, 8082480), (111, 7482720), (112, 2884560), (113, 75912480),
    (114, 8082480), (115, 7482720), (116, 2884560), (117, 77026320), (118, 7335840), (119, 7335840),
    (120, 3667920), (121, 258912), (122, 43152), (123, 258912), (124, 43152), (125, 258912),
    (126, 43152), (127, 4516384), (128, 142905), (129, 2071296), (130, 685440), (131, 685440),
    (132, 685440), (133, 43152), (134, 43152), (135, 43152), (136, 1251408), (137, 43152),
    (138, 48960), (139, 48960), (140, 48960), (141, 48960), (142, 48960), (143, 48960),
    (144, 800960), (145, 800960), (146, 800960), (147, 800960), (148, 800960), (149, 800960),
    (150, 2416512), (151, 1317840), (152, 248880), (153, 248880), (154, 248880), (155, 248880),
    (156, 248880), (157, 248880), (158, 497760), (159, 2801472), (160, 2801472), (161, 2801472),
    (162, 534480), (163, 534480), (164, 534480), (165, 1208256), (166, 1208256), (167, 1208256),
    (168, 1208256), (169, 1208256), (170, 1208256), (171, 1208256), (172, 2275888), (173, 16310304),
    (174, 11750768), (175, 7191232), (176, 3595616), (177, 8155152), (178, 3595616), (179, 6357920),
    (180, 8285184), (181, 4833024), (182, 1380864), (183, 4142592), (184, 690432), (185, 4142592),
    (186, 10909920), (187, 6311760), (188, 1713600), (189, 6397440), (190, 1799280), (191, 1884960),
    (192, 2313360), (193, 7335840), (194, 3667920), (195, 3667920), (196, 7335840), (197, 3667920),
    (198, 3667920), (199, 10909920), (200, 6311760), (201, 1713600), (202, 6397440), (203, 1799280),
    (204, 1884960), (205, 2313360), (206, 10909920), (207, 6311760), (208, 1713600), (209, 6397440),
    (210, 1799280), (211, 1884960), (212, 2313360), (213, 7335840), (214, 3667920), (215, 3667920),
    (216, 7000272), (217, 9658839), (218, 9658839), (219, 3415824), (220, 7000272), (221, 7000272),
    (222, 9658839), (223, 11289920), (224, 2350080)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem checked : check rows certificate = true := by decide +kernel

private theorem no_profile (x : Fin 314 → ℤ) (h : ∀ r ∈ rows, lhs x r ≤ r.rhs) : False :=
  false_of_checked x rows certificate checked h

open D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
open Q9DisconnectedRowCatalogue

def layout : Bool → Finset Q9MonochromaticProfiles.Mask
  | false => {11}
  | true => {0, 1, 2, 5, 6, 7, 12}

private def exposures : List (Bool × Q9MonochromaticProfiles.Mask) := [(false, 11), (true, 0), (true, 1), (true, 2), (true, 5), (true, 6), (true, 7), (true, 12)]

private def columns : Vector Q9ProfileRows.Variable 314 :=
  ⟨profileColumns layout exposures, by decide +kernel⟩

private def specs : List Spec := [
  .chosenSum false true,
  .oppositeSum false true,
  .freeSum false false,
  .edgeSum false 0 true,
  .edgeSum false 1 true,
  .edgeSum false 2 true,
  .edgeSum false 3 true,
  .chosenDegree false 0 true,
  .edgeSource false 0 3,
  .chosenDegree false 1 true,
  .edgeSource false 1 1,
  .edgeSource false 1 3,
  .chosenDegree false 2 true,
  .edgeSource false 2 0,
  .edgeSource false 2 3,
  .chosenDegree false 3 true,
  .oppositeDegree false 3 false,
  .chosenDegree false 4 false,
  .edgeTarget false 4 0,
  .edgeTarget false 4 1,
  .edgeTarget false 4 2,
  .edgeSource false 4 3,
  .edgeTarget false 4 3,
  .chosenDegree false 5 true,
  .edgeSource false 5 3,
  .chosenDegree false 6 true,
  .edgeSource false 6 3,
  .chosenDegree false 7 true,
  .edgeSource false 7 2,
  .edgeSource false 7 3,
  .oppositeDegree false 8 false,
  .edgeTarget false 8 3,
  .chosenDegree false 9 false,
  .oppositeDegree false 9 true,
  .edgeTarget false 9 0,
  .edgeTarget false 9 2,
  .edgeTarget false 9 3,
  .chosenDegree false 10 false,
  .oppositeDegree false 10 true,
  .edgeTarget false 10 1,
  .edgeTarget false 10 2,
  .edgeTarget false 10 3,
  .chosenDegree false 11 false,
  .oppositeDegree false 11 true,
  .edgeTarget false 11 0,
  .edgeTarget false 11 1,
  .edgeTarget false 11 2,
  .edgeTarget false 11 3,
  .chosenDegree false 12 true,
  .oppositeDegree false 12 true,
  .edgeSource false 12 3,
  .oppositeDegree false 13 false,
  .edgeTarget false 13 3,
  .oppositeDegree false 14 false,
  .edgeTarget false 14 3,
  .chosenDegree false 15 false,
  .oppositeDegree false 15 true,
  .edgeTarget false 15 0,
  .edgeTarget false 15 1,
  .edgeTarget false 15 3,
  .chosenSum true true,
  .oppositeSum true true,
  .edgeSum true 3 false,
  .oppositeDegree true 4 true,
  .chosenDegree true 8 true,
  .oppositeDegree true 8 false,
  .chosenDegree true 9 true,
  .oppositeDegree true 9 false,
  .chosenDegree true 10 true,
  .oppositeDegree true 10 false,
  .chosenDegree true 11 true,
  .oppositeDegree true 11 false,
  .chosenDegree true 12 true,
  .oppositeDegree true 12 false,
  .chosenDegree true 13 true,
  .oppositeDegree true 13 false,
  .chosenDegree true 14 true,
  .oppositeDegree true 14 false,
  .chosenDegree true 15 true,
  .oppositeDegree true 15 false,
  .directionSum true,
  .totalCap 0,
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
  .totalCap 5,
  .totalCap 6,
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
  .mixedOneHot 13 false,
  .mixedChosen false 13 false,
  .mixedChosen true 13 false,
  .mixedOpposite 13,
  .mixedOneHot 14 false,
  .mixedChosen false 14 false,
  .mixedChosen true 14 false,
  .mixedOpposite 14,
  .mixedOneHot 15 false,
  .mixedChosen false 15 false,
  .mixedChosen true 15 false,
  .mixedOpposite 15,
  .exposureLink true 1 1,
  .exposureCap true 1,
  .exposureLink true 2 0,
  .exposureCap true 2,
  .exposureLink true 7 2,
  .exposureCap true 7,
  .receiver false 3,
  .mixedFiveOpposite false 3,
  .receiver false 4,
  .receiver false 8,
  .receiver false 13,
  .receiver false 14,
  .edgeOverlap true 0 2,
  .edgeOverlap true 5 0,
  .edgeOverlap true 6 1,
  .edgeOverlap true 12 3,
  .mixedFiveOpposite true 4,
  .mixedFree true 8,
  .mixedFiveOpposite true 8,
  .mixedFree true 13,
  .mixedFiveOpposite true 13,
  .mixedFree true 14,
  .mixedFiveOpposite true 14,
  .oppositeZero true 0,
  .oppositeZero true 1,
  .oppositeZero true 2,
  .oppositeZero true 5,
  .oppositeZero true 6,
  .oppositeZero true 7,
  .exposedForeign true 12 0,
  .nonneg (.opposite true 11),
  .nonneg (.free false 0),
  .nonneg (.free false 1),
  .nonneg (.free false 2),
  .nonneg (.free false 5),
  .nonneg (.free false 6),
  .nonneg (.free false 7),
  .nonneg (.free false 12),
  .nonneg (.edge false 3 0),
  .nonneg (.edge false 3 1),
  .nonneg (.edge false 3 2),
  .nonneg (.edge false 9 1),
  .nonneg (.edge false 10 0),
  .nonneg (.edge false 15 2),
  .nonneg (.edge true 8 3),
  .nonneg (.edge true 9 3),
  .nonneg (.edge true 10 3),
  .nonneg (.edge true 11 3),
  .nonneg (.edge true 13 3),
  .nonneg (.edge true 14 3),
  .nonneg (.edge true 15 3),
  .directionLower false,
  .nonneg (.mix 3 1 1),
  .nonneg (.mix 3 1 2),
  .nonneg (.mix 3 1 3),
  .nonneg (.mix 3 1 4),
  .nonneg (.mix 3 2 1),
  .nonneg (.mix 3 2 2),
  .nonneg (.mix 3 4 1),
  .nonneg (.mix 4 1 1),
  .nonneg (.mix 4 1 2),
  .nonneg (.mix 4 1 3),
  .nonneg (.mix 4 2 1),
  .nonneg (.mix 4 2 2),
  .nonneg (.mix 4 4 1),
  .nonneg (.mix 8 1 1),
  .nonneg (.mix 8 1 2),
  .nonneg (.mix 8 1 3),
  .nonneg (.mix 8 2 1),
  .nonneg (.mix 8 2 2),
  .nonneg (.mix 8 3 1),
  .nonneg (.mix 8 4 1),
  .nonneg (.mix 9 1 1),
  .nonneg (.mix 9 1 2),
  .nonneg (.mix 9 2 1),
  .nonneg (.mix 10 1 1),
  .nonneg (.mix 10 1 2),
  .nonneg (.mix 10 2 1),
  .nonneg (.mix 13 1 1),
  .nonneg (.mix 13 1 2),
  .nonneg (.mix 13 1 3),
  .nonneg (.mix 13 2 1),
  .nonneg (.mix 13 2 2),
  .nonneg (.mix 13 3 1),
  .nonneg (.mix 13 4 1),
  .nonneg (.mix 14 1 1),
  .nonneg (.mix 14 1 2),
  .nonneg (.mix 14 1 3),
  .nonneg (.mix 14 2 1),
  .nonneg (.mix 14 2 2),
  .nonneg (.mix 14 3 1),
  .nonneg (.mix 14 4 1),
  .nonneg (.mix 15 1 1),
  .nonneg (.mix 15 1 2),
  .nonneg (.mix 15 2 1),
  .chosenZero false 0,
  .chosenZero false 1,
  .chosenZero false 2,
  .chosenUpperMixed false 3,
  .chosenZero false 5,
  .chosenZero false 6,
  .chosenZero false 7,
  .chosenZero false 12,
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

end Q9DisconnectedEightReplay45
