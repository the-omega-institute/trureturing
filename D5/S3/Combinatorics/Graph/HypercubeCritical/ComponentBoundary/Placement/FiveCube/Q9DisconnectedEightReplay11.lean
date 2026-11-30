/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9DisconnectedEightReplay11
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact integer refutation for a disconnected eight-pure representative. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9IntegerProfileReplay
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9DisconnectedRowCatalogue

-- Generated from disconnected-exact.jsonl line 11 by generate.py.
-- Pure false masks [0, 1, 2, 3, 4, 8] and pure true masks [13, 14].
-- Row comments name the source and its explicit colour, mask and axis arguments.
-- Lean checks the annotations against the exact sparse rows and layout.

/-! Verified row and integer certificates for a transverse orbit representative. -/

set_option autoImplicit false

namespace Q9DisconnectedEightReplay11
open D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9IntegerProfileReplay

private def rows : List (Row 313) := [
  -- 0 matrix[0] lower · Q9ProfileRows.chosen_sum(false) [equality, right ≤ left]
  ⟨[(0, -1), (1, -1), (2, -1), (3, -1), (4, -1), (5, -1), (6, -1), (7, -1), (8, -1), (9, -1), (10, -1), (11, -1), (12, -1), (13, -1), (14, -1), (15, -1), (224, 3)], 0⟩,
  -- 1 matrix[1] lower · Q9ProfileRows.opposite_sum(false) [equality, right ≤ left]
  ⟨[(32, -1), (33, -1), (34, -1), (35, -1), (36, -1), (37, -1), (38, -1), (39, -1), (40, -1), (41, -1), (42, -1), (43, -1), (44, -1), (45, -1), (46, -1), (47, -1), (224, 3)], 0⟩,
  -- 2 matrix[2] lower · Q9ProfileRows.free_sum(false) [equality, right ≤ left]
  ⟨[(64, -1), (65, -1), (66, -1), (67, -1), (68, -1), (69, -1), (70, -1), (71, -1), (72, -1), (73, -1), (74, -1), (75, -1), (76, -1), (77, -1), (78, -1), (79, -1), (224, 5)], 0⟩,
  -- 3 matrix[3] lower · Q9ProfileRows.edge_sum(false, 0) [equality, right ≤ left]
  ⟨[(96, -1), (100, -1), (104, -1), (108, -1), (112, -1), (116, -1), (120, -1), (124, -1), (128, -1), (132, -1), (136, -1), (140, -1), (144, -1), (148, -1), (152, -1), (156, -1), (224, 1)], 0⟩,
  -- 4 matrix[3] upper · Q9ProfileRows.edge_sum(false, 0) [equality, left ≤ right]
  ⟨[(96, 1), (100, 1), (104, 1), (108, 1), (112, 1), (116, 1), (120, 1), (124, 1), (128, 1), (132, 1), (136, 1), (140, 1), (144, 1), (148, 1), (152, 1), (156, 1), (224, -1)], 0⟩,
  -- 5 matrix[4] lower · Q9ProfileRows.edge_sum(false, 1) [equality, right ≤ left]
  ⟨[(97, -1), (101, -1), (105, -1), (109, -1), (113, -1), (117, -1), (121, -1), (125, -1), (129, -1), (133, -1), (137, -1), (141, -1), (145, -1), (149, -1), (153, -1), (157, -1), (224, 1)], 0⟩,
  -- 6 matrix[5] lower · Q9ProfileRows.edge_sum(false, 2) [equality, right ≤ left]
  ⟨[(98, -1), (102, -1), (106, -1), (110, -1), (114, -1), (118, -1), (122, -1), (126, -1), (130, -1), (134, -1), (138, -1), (142, -1), (146, -1), (150, -1), (154, -1), (158, -1), (224, 1)], 0⟩,
  -- 7 matrix[5] upper · Q9ProfileRows.edge_sum(false, 2) [equality, left ≤ right]
  ⟨[(98, 1), (102, 1), (106, 1), (110, 1), (114, 1), (118, 1), (122, 1), (126, 1), (130, 1), (134, 1), (138, 1), (142, 1), (146, 1), (150, 1), (154, 1), (158, 1), (224, -1)], 0⟩,
  -- 8 matrix[6] lower · Q9ProfileRows.edge_sum(false, 3) [equality, right ≤ left]
  ⟨[(99, -1), (103, -1), (107, -1), (111, -1), (115, -1), (119, -1), (123, -1), (127, -1), (131, -1), (135, -1), (139, -1), (143, -1), (147, -1), (151, -1), (155, -1), (159, -1), (224, 1)], 0⟩,
  -- 9 matrix[6] upper · Q9ProfileRows.edge_sum(false, 3) [equality, left ≤ right]
  ⟨[(99, 1), (103, 1), (107, 1), (111, 1), (115, 1), (119, 1), (123, 1), (127, 1), (131, 1), (135, 1), (139, 1), (143, 1), (147, 1), (151, 1), (155, 1), (159, 1), (224, -1)], 0⟩,
  -- 10 matrix[7] upper · Q9ProfileRows.chosen_degree(false, 0) [equality, left ≤ right]
  ⟨[(0, 3), (64, -1), (96, -1), (97, -1), (98, -1), (99, -1)], 0⟩,
  -- 11 matrix[8] lower · Q9ProfileRows.opposite_degree(false, 0) [equality, right ≤ left]
  ⟨[(32, -3), (64, 1), (100, 1), (105, 1), (114, 1), (131, 1)], 0⟩,
  -- 12 matrix[25] upper · Q9ProfileRows.chosen_degree(false, 1) [equality, left ≤ right]
  ⟨[(1, 3), (65, -1), (100, -1), (101, -1), (102, -1), (103, -1)], 0⟩,
  -- 13 matrix[26] lower · Q9ProfileRows.opposite_degree(false, 1) [equality, right ≤ left]
  ⟨[(33, -3), (65, 1), (96, 1), (109, 1), (118, 1), (135, 1)], 0⟩,
  -- 14 matrix[36] upper · Q9ProfileRows.edge_target(false, 1, 2)
  ⟨[(37, -1), (102, 1)], 0⟩,
  -- 15 matrix[40] upper · Q9ProfileRows.edge_target(false, 1, 3)
  ⟨[(41, -1), (103, 1)], 0⟩,
  -- 16 matrix[43] upper · Q9ProfileRows.chosen_degree(false, 2) [equality, left ≤ right]
  ⟨[(2, 3), (66, -1), (104, -1), (105, -1), (106, -1), (107, -1)], 0⟩,
  -- 17 matrix[44] lower · Q9ProfileRows.opposite_degree(false, 2) [equality, right ≤ left]
  ⟨[(34, -3), (66, 1), (97, 1), (108, 1), (122, 1), (139, 1)], 0⟩,
  -- 18 matrix[54] upper · Q9ProfileRows.edge_target(false, 2, 2)
  ⟨[(38, -1), (106, 1)], 0⟩,
  -- 19 matrix[58] upper · Q9ProfileRows.edge_target(false, 2, 3)
  ⟨[(42, -1), (107, 1)], 0⟩,
  -- 20 matrix[61] lower · Q9ProfileRows.chosen_degree(false, 3) [equality, right ≤ left]
  ⟨[(3, -3), (67, 1), (108, 1), (109, 1), (110, 1), (111, 1)], 0⟩,
  -- 21 matrix[61] upper · Q9ProfileRows.chosen_degree(false, 3) [equality, left ≤ right]
  ⟨[(3, 3), (67, -1), (108, -1), (109, -1), (110, -1), (111, -1)], 0⟩,
  -- 22 matrix[62] lower · Q9ProfileRows.opposite_degree(false, 3) [equality, right ≤ left]
  ⟨[(35, -3), (67, 1), (101, 1), (104, 1), (126, 1), (143, 1)], 0⟩,
  -- 23 matrix[72] upper · Q9ProfileRows.edge_target(false, 3, 2)
  ⟨[(39, -1), (110, 1)], 0⟩,
  -- 24 matrix[76] upper · Q9ProfileRows.edge_target(false, 3, 3)
  ⟨[(43, -1), (111, 1)], 0⟩,
  -- 25 matrix[79] lower · Q9ProfileRows.chosen_degree(false, 4) [equality, right ≤ left]
  ⟨[(4, -3), (68, 1), (112, 1), (113, 1), (114, 1), (115, 1)], 0⟩,
  -- 26 matrix[79] upper · Q9ProfileRows.chosen_degree(false, 4) [equality, left ≤ right]
  ⟨[(4, 3), (68, -1), (112, -1), (113, -1), (114, -1), (115, -1)], 0⟩,
  -- 27 matrix[80] lower · Q9ProfileRows.opposite_degree(false, 4) [equality, right ≤ left]
  ⟨[(36, -3), (68, 1), (98, 1), (116, 1), (121, 1), (147, 1)], 0⟩,
  -- 28 matrix[80] upper · Q9ProfileRows.opposite_degree(false, 4) [equality, left ≤ right]
  ⟨[(36, 3), (68, -1), (98, -1), (116, -1), (121, -1), (147, -1)], 0⟩,
  -- 29 matrix[82] upper · Q9ProfileRows.edge_target(false, 4, 0)
  ⟨[(37, -1), (112, 1)], 0⟩,
  -- 30 matrix[86] upper · Q9ProfileRows.edge_target(false, 4, 1)
  ⟨[(38, -1), (113, 1)], 0⟩,
  -- 31 matrix[97] lower · Q9ProfileRows.chosen_degree(false, 5) [equality, right ≤ left]
  ⟨[(5, -3), (69, 1), (116, 1), (117, 1), (118, 1), (119, 1)], 0⟩,
  -- 32 matrix[98] lower · Q9ProfileRows.opposite_degree(false, 5) [equality, right ≤ left]
  ⟨[(37, -3), (69, 1), (102, 1), (112, 1), (125, 1), (151, 1)], 0⟩,
  -- 33 matrix[98] upper · Q9ProfileRows.opposite_degree(false, 5) [equality, left ≤ right]
  ⟨[(37, 3), (69, -1), (102, -1), (112, -1), (125, -1), (151, -1)], 0⟩,
  -- 34 matrix[103] upper · Q9ProfileRows.edge_source(false, 5, 1)
  ⟨[(5, -1), (117, 1)], 0⟩,
  -- 35 matrix[115] lower · Q9ProfileRows.chosen_degree(false, 6) [equality, right ≤ left]
  ⟨[(6, -3), (70, 1), (120, 1), (121, 1), (122, 1), (123, 1)], 0⟩,
  -- 36 matrix[116] lower · Q9ProfileRows.opposite_degree(false, 6) [equality, right ≤ left]
  ⟨[(38, -3), (70, 1), (106, 1), (113, 1), (124, 1), (155, 1)], 0⟩,
  -- 37 matrix[116] upper · Q9ProfileRows.opposite_degree(false, 6) [equality, left ≤ right]
  ⟨[(38, 3), (70, -1), (106, -1), (113, -1), (124, -1), (155, -1)], 0⟩,
  -- 38 matrix[117] upper · Q9ProfileRows.edge_source(false, 6, 0)
  ⟨[(6, -1), (120, 1)], 0⟩,
  -- 39 matrix[133] lower · Q9ProfileRows.chosen_degree(false, 7) [equality, right ≤ left]
  ⟨[(7, -3), (71, 1), (124, 1), (125, 1), (126, 1), (127, 1)], 0⟩,
  -- 40 matrix[133] upper · Q9ProfileRows.chosen_degree(false, 7) [equality, left ≤ right]
  ⟨[(7, 3), (71, -1), (124, -1), (125, -1), (126, -1), (127, -1)], 0⟩,
  -- 41 matrix[134] lower · Q9ProfileRows.opposite_degree(false, 7) [equality, right ≤ left]
  ⟨[(39, -3), (71, 1), (110, 1), (117, 1), (120, 1), (159, 1)], 0⟩,
  -- 42 matrix[134] upper · Q9ProfileRows.opposite_degree(false, 7) [equality, left ≤ right]
  ⟨[(39, 3), (71, -1), (110, -1), (117, -1), (120, -1), (159, -1)], 0⟩,
  -- 43 matrix[151] lower · Q9ProfileRows.chosen_degree(false, 8) [equality, right ≤ left]
  ⟨[(8, -3), (72, 1), (128, 1), (129, 1), (130, 1), (131, 1)], 0⟩,
  -- 44 matrix[151] upper · Q9ProfileRows.chosen_degree(false, 8) [equality, left ≤ right]
  ⟨[(8, 3), (72, -1), (128, -1), (129, -1), (130, -1), (131, -1)], 0⟩,
  -- 45 matrix[152] lower · Q9ProfileRows.opposite_degree(false, 8) [equality, right ≤ left]
  ⟨[(40, -3), (72, 1), (99, 1), (132, 1), (137, 1), (146, 1)], 0⟩,
  -- 46 matrix[154] upper · Q9ProfileRows.edge_target(false, 8, 0)
  ⟨[(41, -1), (128, 1)], 0⟩,
  -- 47 matrix[158] upper · Q9ProfileRows.edge_target(false, 8, 1)
  ⟨[(42, -1), (129, 1)], 0⟩,
  -- 48 matrix[169] lower · Q9ProfileRows.chosen_degree(false, 9) [equality, right ≤ left]
  ⟨[(9, -3), (73, 1), (132, 1), (133, 1), (134, 1), (135, 1)], 0⟩,
  -- 49 matrix[170] lower · Q9ProfileRows.opposite_degree(false, 9) [equality, right ≤ left]
  ⟨[(41, -3), (73, 1), (103, 1), (128, 1), (141, 1), (150, 1)], 0⟩,
  -- 50 matrix[170] upper · Q9ProfileRows.opposite_degree(false, 9) [equality, left ≤ right]
  ⟨[(41, 3), (73, -1), (103, -1), (128, -1), (141, -1), (150, -1)], 0⟩,
  -- 51 matrix[175] upper · Q9ProfileRows.edge_source(false, 9, 1)
  ⟨[(9, -1), (133, 1)], 0⟩,
  -- 52 matrix[180] upper · Q9ProfileRows.edge_target(false, 9, 2)
  ⟨[(45, -1), (134, 1)], 0⟩,
  -- 53 matrix[187] lower · Q9ProfileRows.chosen_degree(false, 10) [equality, right ≤ left]
  ⟨[(10, -3), (74, 1), (136, 1), (137, 1), (138, 1), (139, 1)], 0⟩,
  -- 54 matrix[187] upper · Q9ProfileRows.chosen_degree(false, 10) [equality, left ≤ right]
  ⟨[(10, 3), (74, -1), (136, -1), (137, -1), (138, -1), (139, -1)], 0⟩,
  -- 55 matrix[188] lower · Q9ProfileRows.opposite_degree(false, 10) [equality, right ≤ left]
  ⟨[(42, -3), (74, 1), (107, 1), (129, 1), (140, 1), (154, 1)], 0⟩,
  -- 56 matrix[188] upper · Q9ProfileRows.opposite_degree(false, 10) [equality, left ≤ right]
  ⟨[(42, 3), (74, -1), (107, -1), (129, -1), (140, -1), (154, -1)], 0⟩,
  -- 57 matrix[189] upper · Q9ProfileRows.edge_source(false, 10, 0)
  ⟨[(10, -1), (136, 1)], 0⟩,
  -- 58 matrix[198] upper · Q9ProfileRows.edge_target(false, 10, 2)
  ⟨[(46, -1), (138, 1)], 0⟩,
  -- 59 matrix[205] lower · Q9ProfileRows.chosen_degree(false, 11) [equality, right ≤ left]
  ⟨[(11, -3), (75, 1), (140, 1), (141, 1), (142, 1), (143, 1)], 0⟩,
  -- 60 matrix[205] upper · Q9ProfileRows.chosen_degree(false, 11) [equality, left ≤ right]
  ⟨[(11, 3), (75, -1), (140, -1), (141, -1), (142, -1), (143, -1)], 0⟩,
  -- 61 matrix[206] lower · Q9ProfileRows.opposite_degree(false, 11) [equality, right ≤ left]
  ⟨[(43, -3), (75, 1), (111, 1), (133, 1), (136, 1), (158, 1)], 0⟩,
  -- 62 matrix[206] upper · Q9ProfileRows.opposite_degree(false, 11) [equality, left ≤ right]
  ⟨[(43, 3), (75, -1), (111, -1), (133, -1), (136, -1), (158, -1)], 0⟩,
  -- 63 matrix[216] upper · Q9ProfileRows.edge_target(false, 11, 2)
  ⟨[(47, -1), (142, 1)], 0⟩,
  -- 64 matrix[223] lower · Q9ProfileRows.chosen_degree(false, 12) [equality, right ≤ left]
  ⟨[(12, -3), (76, 1), (144, 1), (145, 1), (146, 1), (147, 1)], 0⟩,
  -- 65 matrix[223] upper · Q9ProfileRows.chosen_degree(false, 12) [equality, left ≤ right]
  ⟨[(12, 3), (76, -1), (144, -1), (145, -1), (146, -1), (147, -1)], 0⟩,
  -- 66 matrix[224] lower · Q9ProfileRows.opposite_degree(false, 12) [equality, right ≤ left]
  ⟨[(44, -3), (76, 1), (115, 1), (130, 1), (148, 1), (153, 1)], 0⟩,
  -- 67 matrix[224] upper · Q9ProfileRows.opposite_degree(false, 12) [equality, left ≤ right]
  ⟨[(44, 3), (76, -1), (115, -1), (130, -1), (148, -1), (153, -1)], 0⟩,
  -- 68 matrix[226] upper · Q9ProfileRows.edge_target(false, 12, 0)
  ⟨[(45, -1), (144, 1)], 0⟩,
  -- 69 matrix[230] upper · Q9ProfileRows.edge_target(false, 12, 1)
  ⟨[(46, -1), (145, 1)], 0⟩,
  -- 70 matrix[241] lower · Q9ProfileRows.chosen_degree(false, 13) [equality, right ≤ left]
  ⟨[(13, -3), (77, 1), (148, 1), (149, 1), (150, 1), (151, 1)], 0⟩,
  -- 71 matrix[242] upper · Q9ProfileRows.opposite_degree(false, 13) [equality, left ≤ right]
  ⟨[(45, 3), (77, -1), (119, -1), (134, -1), (144, -1), (157, -1)], 0⟩,
  -- 72 matrix[243] upper · Q9ProfileRows.edge_source(false, 13, 0)
  ⟨[(13, -1), (148, 1)], 0⟩,
  -- 73 matrix[247] upper · Q9ProfileRows.edge_source(false, 13, 1)
  ⟨[(13, -1), (149, 1)], 0⟩,
  -- 74 matrix[259] lower · Q9ProfileRows.chosen_degree(false, 14) [equality, right ≤ left]
  ⟨[(14, -3), (78, 1), (152, 1), (153, 1), (154, 1), (155, 1)], 0⟩,
  -- 75 matrix[260] upper · Q9ProfileRows.opposite_degree(false, 14) [equality, left ≤ right]
  ⟨[(46, 3), (78, -1), (123, -1), (138, -1), (145, -1), (156, -1)], 0⟩,
  -- 76 matrix[261] upper · Q9ProfileRows.edge_source(false, 14, 0)
  ⟨[(14, -1), (152, 1)], 0⟩,
  -- 77 matrix[265] upper · Q9ProfileRows.edge_source(false, 14, 1)
  ⟨[(14, -1), (153, 1)], 0⟩,
  -- 78 matrix[277] lower · Q9ProfileRows.chosen_degree(false, 15) [equality, right ≤ left]
  ⟨[(15, -3), (79, 1), (156, 1), (157, 1), (158, 1), (159, 1)], 0⟩,
  -- 79 matrix[278] upper · Q9ProfileRows.opposite_degree(false, 15) [equality, left ≤ right]
  ⟨[(47, 3), (79, -1), (127, -1), (142, -1), (149, -1), (152, -1)], 0⟩,
  -- 80 matrix[280] upper · Q9ProfileRows.edge_target(false, 15, 0)
  ⟨[(46, -1), (156, 1)], 0⟩,
  -- 81 matrix[284] upper · Q9ProfileRows.edge_target(false, 15, 1)
  ⟨[(45, -1), (157, 1)], 0⟩,
  -- 82 matrix[295] lower · Q9ProfileRows.chosen_sum(true) [equality, right ≤ left]
  ⟨[(16, -1), (17, -1), (18, -1), (19, -1), (20, -1), (21, -1), (22, -1), (23, -1), (24, -1), (25, -1), (26, -1), (27, -1), (28, -1), (29, -1), (30, -1), (31, -1), (225, 3)], 0⟩,
  -- 83 matrix[296] lower · Q9ProfileRows.opposite_sum(true) [equality, right ≤ left]
  ⟨[(48, -1), (49, -1), (50, -1), (51, -1), (52, -1), (53, -1), (54, -1), (55, -1), (56, -1), (57, -1), (58, -1), (59, -1), (60, -1), (61, -1), (62, -1), (63, -1), (225, 3)], 0⟩,
  -- 84 matrix[297] lower · Q9ProfileRows.free_sum(true) [equality, right ≤ left]
  ⟨[(80, -1), (81, -1), (82, -1), (83, -1), (84, -1), (85, -1), (86, -1), (87, -1), (88, -1), (89, -1), (90, -1), (91, -1), (92, -1), (93, -1), (94, -1), (95, -1), (225, 5)], 0⟩,
  -- 85 matrix[298] upper · Q9ProfileRows.edge_sum(true, 0) [equality, left ≤ right]
  ⟨[(160, 1), (164, 1), (168, 1), (172, 1), (176, 1), (180, 1), (184, 1), (188, 1), (192, 1), (196, 1), (200, 1), (204, 1), (208, 1), (212, 1), (216, 1), (220, 1), (225, -1)], 0⟩,
  -- 86 matrix[300] lower · Q9ProfileRows.edge_sum(true, 2) [equality, right ≤ left]
  ⟨[(162, -1), (166, -1), (170, -1), (174, -1), (178, -1), (182, -1), (186, -1), (190, -1), (194, -1), (198, -1), (202, -1), (206, -1), (210, -1), (214, -1), (218, -1), (222, -1), (225, 1)], 0⟩,
  -- 87 matrix[301] lower · Q9ProfileRows.edge_sum(true, 3) [equality, right ≤ left]
  ⟨[(163, -1), (167, -1), (171, -1), (175, -1), (179, -1), (183, -1), (187, -1), (191, -1), (195, -1), (199, -1), (203, -1), (207, -1), (211, -1), (215, -1), (219, -1), (223, -1), (225, 1)], 0⟩,
  -- 88 matrix[302] upper · Q9ProfileRows.chosen_degree(true, 0) [equality, left ≤ right]
  ⟨[(16, 3), (80, -1), (160, -1), (161, -1), (162, -1), (163, -1)], 0⟩,
  -- 89 matrix[303] lower · Q9ProfileRows.opposite_degree(true, 0) [equality, right ≤ left]
  ⟨[(48, -3), (80, 1), (164, 1), (169, 1), (178, 1), (195, 1)], 0⟩,
  -- 90 matrix[305] upper · Q9ProfileRows.edge_target(true, 0, 0)
  ⟨[(49, -1), (160, 1)], 0⟩,
  -- 91 matrix[309] upper · Q9ProfileRows.edge_target(true, 0, 1)
  ⟨[(50, -1), (161, 1)], 0⟩,
  -- 92 matrix[312] upper · Q9ProfileRows.edge_source(true, 0, 2)
  ⟨[(16, -1), (162, 1)], 0⟩,
  -- 93 matrix[313] upper · Q9ProfileRows.edge_target(true, 0, 2)
  ⟨[(52, -1), (162, 1)], 0⟩,
  -- 94 matrix[316] upper · Q9ProfileRows.edge_source(true, 0, 3)
  ⟨[(16, -1), (163, 1)], 0⟩,
  -- 95 matrix[317] upper · Q9ProfileRows.edge_target(true, 0, 3)
  ⟨[(56, -1), (163, 1)], 0⟩,
  -- 96 matrix[320] upper · Q9ProfileRows.chosen_degree(true, 1) [equality, left ≤ right]
  ⟨[(17, 3), (81, -1), (164, -1), (165, -1), (166, -1), (167, -1)], 0⟩,
  -- 97 matrix[321] lower · Q9ProfileRows.opposite_degree(true, 1) [equality, right ≤ left]
  ⟨[(49, -3), (81, 1), (160, 1), (173, 1), (182, 1), (199, 1)], 0⟩,
  -- 98 matrix[330] upper · Q9ProfileRows.edge_source(true, 1, 2)
  ⟨[(17, -1), (166, 1)], 0⟩,
  -- 99 matrix[334] upper · Q9ProfileRows.edge_source(true, 1, 3)
  ⟨[(17, -1), (167, 1)], 0⟩,
  -- 100 matrix[338] upper · Q9ProfileRows.chosen_degree(true, 2) [equality, left ≤ right]
  ⟨[(18, 3), (82, -1), (168, -1), (169, -1), (170, -1), (171, -1)], 0⟩,
  -- 101 matrix[339] lower · Q9ProfileRows.opposite_degree(true, 2) [equality, right ≤ left]
  ⟨[(50, -3), (82, 1), (161, 1), (172, 1), (186, 1), (203, 1)], 0⟩,
  -- 102 matrix[348] upper · Q9ProfileRows.edge_source(true, 2, 2)
  ⟨[(18, -1), (170, 1)], 0⟩,
  -- 103 matrix[352] upper · Q9ProfileRows.edge_source(true, 2, 3)
  ⟨[(18, -1), (171, 1)], 0⟩,
  -- 104 matrix[356] upper · Q9ProfileRows.chosen_degree(true, 3) [equality, left ≤ right]
  ⟨[(19, 3), (83, -1), (172, -1), (173, -1), (174, -1), (175, -1)], 0⟩,
  -- 105 matrix[357] lower · Q9ProfileRows.opposite_degree(true, 3) [equality, right ≤ left]
  ⟨[(51, -3), (83, 1), (165, 1), (168, 1), (190, 1), (207, 1)], 0⟩,
  -- 106 matrix[366] upper · Q9ProfileRows.edge_source(true, 3, 2)
  ⟨[(19, -1), (174, 1)], 0⟩,
  -- 107 matrix[370] upper · Q9ProfileRows.edge_source(true, 3, 3)
  ⟨[(19, -1), (175, 1)], 0⟩,
  -- 108 matrix[374] lower · Q9ProfileRows.chosen_degree(true, 4) [equality, right ≤ left]
  ⟨[(20, -3), (84, 1), (176, 1), (177, 1), (178, 1), (179, 1)], 0⟩,
  -- 109 matrix[375] upper · Q9ProfileRows.opposite_degree(true, 4) [equality, left ≤ right]
  ⟨[(52, 3), (84, -1), (162, -1), (180, -1), (185, -1), (211, -1)], 0⟩,
  -- 110 matrix[376] upper · Q9ProfileRows.edge_source(true, 4, 0)
  ⟨[(20, -1), (176, 1)], 0⟩,
  -- 111 matrix[380] upper · Q9ProfileRows.edge_source(true, 4, 1)
  ⟨[(20, -1), (177, 1)], 0⟩,
  -- 112 matrix[385] upper · Q9ProfileRows.edge_target(true, 4, 2)
  ⟨[(48, -1), (178, 1)], 0⟩,
  -- 113 matrix[388] upper · Q9ProfileRows.edge_source(true, 4, 3)
  ⟨[(20, -1), (179, 1)], 0⟩,
  -- 114 matrix[392] lower · Q9ProfileRows.chosen_degree(true, 5) [equality, right ≤ left]
  ⟨[(21, -3), (85, 1), (180, 1), (181, 1), (182, 1), (183, 1)], 0⟩,
  -- 115 matrix[393] upper · Q9ProfileRows.opposite_degree(true, 5) [equality, left ≤ right]
  ⟨[(53, 3), (85, -1), (166, -1), (176, -1), (189, -1), (215, -1)], 0⟩,
  -- 116 matrix[403] upper · Q9ProfileRows.edge_target(true, 5, 2)
  ⟨[(49, -1), (182, 1)], 0⟩,
  -- 117 matrix[410] lower · Q9ProfileRows.chosen_degree(true, 6) [equality, right ≤ left]
  ⟨[(22, -3), (86, 1), (184, 1), (185, 1), (186, 1), (187, 1)], 0⟩,
  -- 118 matrix[410] upper · Q9ProfileRows.chosen_degree(true, 6) [equality, left ≤ right]
  ⟨[(22, 3), (86, -1), (184, -1), (185, -1), (186, -1), (187, -1)], 0⟩,
  -- 119 matrix[411] upper · Q9ProfileRows.opposite_degree(true, 6) [equality, left ≤ right]
  ⟨[(54, 3), (86, -1), (170, -1), (177, -1), (188, -1), (219, -1)], 0⟩,
  -- 120 matrix[417] upper · Q9ProfileRows.edge_target(true, 6, 1)
  ⟨[(52, -1), (185, 1)], 0⟩,
  -- 121 matrix[421] upper · Q9ProfileRows.edge_target(true, 6, 2)
  ⟨[(50, -1), (186, 1)], 0⟩,
  -- 122 matrix[428] lower · Q9ProfileRows.chosen_degree(true, 7) [equality, right ≤ left]
  ⟨[(23, -3), (87, 1), (188, 1), (189, 1), (190, 1), (191, 1)], 0⟩,
  -- 123 matrix[429] upper · Q9ProfileRows.opposite_degree(true, 7) [equality, left ≤ right]
  ⟨[(55, 3), (87, -1), (174, -1), (181, -1), (184, -1), (223, -1)], 0⟩,
  -- 124 matrix[430] upper · Q9ProfileRows.edge_source(true, 7, 0)
  ⟨[(23, -1), (188, 1)], 0⟩,
  -- 125 matrix[434] upper · Q9ProfileRows.edge_source(true, 7, 1)
  ⟨[(23, -1), (189, 1)], 0⟩,
  -- 126 matrix[439] upper · Q9ProfileRows.edge_target(true, 7, 2)
  ⟨[(51, -1), (190, 1)], 0⟩,
  -- 127 matrix[446] lower · Q9ProfileRows.chosen_degree(true, 8) [equality, right ≤ left]
  ⟨[(24, -3), (88, 1), (192, 1), (193, 1), (194, 1), (195, 1)], 0⟩,
  -- 128 matrix[446] upper · Q9ProfileRows.chosen_degree(true, 8) [equality, left ≤ right]
  ⟨[(24, 3), (88, -1), (192, -1), (193, -1), (194, -1), (195, -1)], 0⟩,
  -- 129 matrix[447] lower · Q9ProfileRows.opposite_degree(true, 8) [equality, right ≤ left]
  ⟨[(56, -3), (88, 1), (163, 1), (196, 1), (201, 1), (210, 1)], 0⟩,
  -- 130 matrix[448] upper · Q9ProfileRows.edge_source(true, 8, 0)
  ⟨[(24, -1), (192, 1)], 0⟩,
  -- 131 matrix[452] upper · Q9ProfileRows.edge_source(true, 8, 1)
  ⟨[(24, -1), (193, 1)], 0⟩,
  -- 132 matrix[456] upper · Q9ProfileRows.edge_source(true, 8, 2)
  ⟨[(24, -1), (194, 1)], 0⟩,
  -- 133 matrix[461] upper · Q9ProfileRows.edge_target(true, 8, 3)
  ⟨[(48, -1), (195, 1)], 0⟩,
  -- 134 matrix[464] lower · Q9ProfileRows.chosen_degree(true, 9) [equality, right ≤ left]
  ⟨[(25, -3), (89, 1), (196, 1), (197, 1), (198, 1), (199, 1)], 0⟩,
  -- 135 matrix[464] upper · Q9ProfileRows.chosen_degree(true, 9) [equality, left ≤ right]
  ⟨[(25, 3), (89, -1), (196, -1), (197, -1), (198, -1), (199, -1)], 0⟩,
  -- 136 matrix[465] lower · Q9ProfileRows.opposite_degree(true, 9) [equality, right ≤ left]
  ⟨[(57, -3), (89, 1), (167, 1), (192, 1), (205, 1), (214, 1)], 0⟩,
  -- 137 matrix[465] upper · Q9ProfileRows.opposite_degree(true, 9) [equality, left ≤ right]
  ⟨[(57, 3), (89, -1), (167, -1), (192, -1), (205, -1), (214, -1)], 0⟩,
  -- 138 matrix[474] upper · Q9ProfileRows.edge_source(true, 9, 2)
  ⟨[(25, -1), (198, 1)], 0⟩,
  -- 139 matrix[479] upper · Q9ProfileRows.edge_target(true, 9, 3)
  ⟨[(49, -1), (199, 1)], 0⟩,
  -- 140 matrix[482] lower · Q9ProfileRows.chosen_degree(true, 10) [equality, right ≤ left]
  ⟨[(26, -3), (90, 1), (200, 1), (201, 1), (202, 1), (203, 1)], 0⟩,
  -- 141 matrix[482] upper · Q9ProfileRows.chosen_degree(true, 10) [equality, left ≤ right]
  ⟨[(26, 3), (90, -1), (200, -1), (201, -1), (202, -1), (203, -1)], 0⟩,
  -- 142 matrix[483] lower · Q9ProfileRows.opposite_degree(true, 10) [equality, right ≤ left]
  ⟨[(58, -3), (90, 1), (171, 1), (193, 1), (204, 1), (218, 1)], 0⟩,
  -- 143 matrix[483] upper · Q9ProfileRows.opposite_degree(true, 10) [equality, left ≤ right]
  ⟨[(58, 3), (90, -1), (171, -1), (193, -1), (204, -1), (218, -1)], 0⟩,
  -- 144 matrix[492] upper · Q9ProfileRows.edge_source(true, 10, 2)
  ⟨[(26, -1), (202, 1)], 0⟩,
  -- 145 matrix[497] upper · Q9ProfileRows.edge_target(true, 10, 3)
  ⟨[(50, -1), (203, 1)], 0⟩,
  -- 146 matrix[500] lower · Q9ProfileRows.chosen_degree(true, 11) [equality, right ≤ left]
  ⟨[(27, -3), (91, 1), (204, 1), (205, 1), (206, 1), (207, 1)], 0⟩,
  -- 147 matrix[500] upper · Q9ProfileRows.chosen_degree(true, 11) [equality, left ≤ right]
  ⟨[(27, 3), (91, -1), (204, -1), (205, -1), (206, -1), (207, -1)], 0⟩,
  -- 148 matrix[501] lower · Q9ProfileRows.opposite_degree(true, 11) [equality, right ≤ left]
  ⟨[(59, -3), (91, 1), (175, 1), (197, 1), (200, 1), (222, 1)], 0⟩,
  -- 149 matrix[501] upper · Q9ProfileRows.opposite_degree(true, 11) [equality, left ≤ right]
  ⟨[(59, 3), (91, -1), (175, -1), (197, -1), (200, -1), (222, -1)], 0⟩,
  -- 150 matrix[510] upper · Q9ProfileRows.edge_source(true, 11, 2)
  ⟨[(27, -1), (206, 1)], 0⟩,
  -- 151 matrix[515] upper · Q9ProfileRows.edge_target(true, 11, 3)
  ⟨[(51, -1), (207, 1)], 0⟩,
  -- 152 matrix[518] upper · Q9ProfileRows.chosen_degree(true, 12) [equality, left ≤ right]
  ⟨[(28, 3), (92, -1), (208, -1), (209, -1), (210, -1), (211, -1)], 0⟩,
  -- 153 matrix[519] lower · Q9ProfileRows.opposite_degree(true, 12) [equality, right ≤ left]
  ⟨[(60, -3), (92, 1), (179, 1), (194, 1), (212, 1), (217, 1)], 0⟩,
  -- 154 matrix[519] upper · Q9ProfileRows.opposite_degree(true, 12) [equality, left ≤ right]
  ⟨[(60, 3), (92, -1), (179, -1), (194, -1), (212, -1), (217, -1)], 0⟩,
  -- 155 matrix[529] upper · Q9ProfileRows.edge_target(true, 12, 2)
  ⟨[(56, -1), (210, 1)], 0⟩,
  -- 156 matrix[533] upper · Q9ProfileRows.edge_target(true, 12, 3)
  ⟨[(52, -1), (211, 1)], 0⟩,
  -- 157 matrix[536] upper · Q9ProfileRows.chosen_degree(true, 13) [equality, left ≤ right]
  ⟨[(29, 3), (93, -1), (212, -1), (213, -1), (214, -1), (215, -1)], 0⟩,
  -- 158 matrix[537] lower · Q9ProfileRows.opposite_degree(true, 13) [equality, right ≤ left]
  ⟨[(61, -3), (93, 1), (183, 1), (198, 1), (208, 1), (221, 1)], 0⟩,
  -- 159 matrix[539] upper · Q9ProfileRows.edge_target(true, 13, 0)
  ⟨[(60, -1), (212, 1)], 0⟩,
  -- 160 matrix[547] upper · Q9ProfileRows.edge_target(true, 13, 2)
  ⟨[(57, -1), (214, 1)], 0⟩,
  -- 161 matrix[551] upper · Q9ProfileRows.edge_target(true, 13, 3)
  ⟨[(53, -1), (215, 1)], 0⟩,
  -- 162 matrix[554] upper · Q9ProfileRows.chosen_degree(true, 14) [equality, left ≤ right]
  ⟨[(30, 3), (94, -1), (216, -1), (217, -1), (218, -1), (219, -1)], 0⟩,
  -- 163 matrix[555] lower · Q9ProfileRows.opposite_degree(true, 14) [equality, right ≤ left]
  ⟨[(62, -3), (94, 1), (187, 1), (202, 1), (209, 1), (220, 1)], 0⟩,
  -- 164 matrix[561] upper · Q9ProfileRows.edge_target(true, 14, 1)
  ⟨[(60, -1), (217, 1)], 0⟩,
  -- 165 matrix[565] upper · Q9ProfileRows.edge_target(true, 14, 2)
  ⟨[(58, -1), (218, 1)], 0⟩,
  -- 166 matrix[569] upper · Q9ProfileRows.edge_target(true, 14, 3)
  ⟨[(54, -1), (219, 1)], 0⟩,
  -- 167 matrix[572] upper · Q9ProfileRows.chosen_degree(true, 15) [equality, left ≤ right]
  ⟨[(31, 3), (95, -1), (220, -1), (221, -1), (222, -1), (223, -1)], 0⟩,
  -- 168 matrix[573] lower · Q9ProfileRows.opposite_degree(true, 15) [equality, right ≤ left]
  ⟨[(63, -3), (95, 1), (191, 1), (206, 1), (213, 1), (216, 1)], 0⟩,
  -- 169 matrix[583] upper · Q9ProfileRows.edge_target(true, 15, 2)
  ⟨[(59, -1), (222, 1)], 0⟩,
  -- 170 matrix[586] upper · Q9ProfileRows.edge_source(true, 15, 3)
  ⟨[(31, -1), (223, 1)], 0⟩,
  -- 171 matrix[587] upper · Q9ProfileRows.edge_target(true, 15, 3)
  ⟨[(55, -1), (223, 1)], 0⟩,
  -- 172 matrix[590] lower · Q9ProfileRows.direction_sum() [equality, right ≤ left]
  ⟨[(224, -1), (225, -1)], -43⟩,
  -- 173 matrix[591] upper · Q9ProfileRows.total_cap(0)
  ⟨[(0, 1), (16, 1), (32, 1), (48, 1)], 17⟩,
  -- 174 matrix[593] upper · Q9ProfileRows.total_cap(1)
  ⟨[(1, 1), (17, 1), (33, 1), (49, 1)], 17⟩,
  -- 175 matrix[596] upper · Q9ProfileRows.total_cap(2)
  ⟨[(2, 1), (18, 1), (34, 1), (50, 1)], 17⟩,
  -- 176 matrix[599] upper · Q9ProfileRows.total_cap(3)
  ⟨[(3, 1), (19, 1), (35, 1), (51, 1)], 17⟩,
  -- 177 matrix[602] upper · Q9ProfileRows.total_cap(4)
  ⟨[(4, 1), (20, 1), (36, 1), (52, 1)], 17⟩,
  -- 178 matrix[606] upper · Q9ProfileRows.mixed_one_hot(5) [equality, left ≤ right]
  ⟨[(226, 1), (227, 1), (228, 1), (229, 1), (230, 1), (231, 1), (232, 1), (233, 1), (234, 1), (235, 1)], 1⟩,
  -- 179 matrix[607] upper · Q9ProfileRows.mixed_chosen(false, 5) [equality, left ≤ right]
  ⟨[(5, 1), (226, -1), (227, -1), (228, -1), (229, -1), (230, -1), (231, -2), (232, -2), (233, -3), (234, -4), (235, -5)], 0⟩,
  -- 180 matrix[608] upper · Q9ProfileRows.mixed_chosen(true, 5) [equality, left ≤ right]
  ⟨[(21, 1), (226, -1), (227, -2), (228, -3), (229, -4), (230, -5), (231, -1), (232, -2), (233, -1), (234, -1), (235, -1)], 0⟩,
  -- 181 matrix[609] upper · Q9ProfileRows.mixed_opposite_cap(5)
  ⟨[(37, 1), (53, 1), (226, -15), (227, -14), (228, -13), (229, -11), (230, -9), (231, -14), (232, -13), (233, -13), (234, -11), (235, -9)], 0⟩,
  -- 182 matrix[611] upper · Q9ProfileRows.mixed_one_hot(6) [equality, left ≤ right]
  ⟨[(236, 1), (237, 1), (238, 1), (239, 1), (240, 1), (241, 1), (242, 1), (243, 1), (244, 1), (245, 1)], 1⟩,
  -- 183 matrix[612] upper · Q9ProfileRows.mixed_chosen(false, 6) [equality, left ≤ right]
  ⟨[(6, 1), (236, -1), (237, -1), (238, -1), (239, -1), (240, -1), (241, -2), (242, -2), (243, -3), (244, -4), (245, -5)], 0⟩,
  -- 184 matrix[613] upper · Q9ProfileRows.mixed_chosen(true, 6) [equality, left ≤ right]
  ⟨[(22, 1), (236, -1), (237, -2), (238, -3), (239, -4), (240, -5), (241, -1), (242, -2), (243, -1), (244, -1), (245, -1)], 0⟩,
  -- 185 matrix[614] upper · Q9ProfileRows.mixed_opposite_cap(6)
  ⟨[(38, 1), (54, 1), (236, -15), (237, -14), (238, -13), (239, -11), (240, -9), (241, -14), (242, -13), (243, -13), (244, -11), (245, -9)], 0⟩,
  -- 186 matrix[616] upper · Q9ProfileRows.mixed_one_hot(7) [equality, left ≤ right]
  ⟨[(246, 1), (247, 1), (248, 1), (249, 1), (250, 1), (251, 1), (252, 1), (253, 1), (254, 1), (255, 1)], 1⟩,
  -- 187 matrix[617] upper · Q9ProfileRows.mixed_chosen(false, 7) [equality, left ≤ right]
  ⟨[(7, 1), (246, -1), (247, -1), (248, -1), (249, -1), (250, -1), (251, -2), (252, -2), (253, -3), (254, -4), (255, -5)], 0⟩,
  -- 188 matrix[618] upper · Q9ProfileRows.mixed_chosen(true, 7) [equality, left ≤ right]
  ⟨[(23, 1), (246, -1), (247, -2), (248, -3), (249, -4), (250, -5), (251, -1), (252, -2), (253, -1), (254, -1), (255, -1)], 0⟩,
  -- 189 matrix[619] upper · Q9ProfileRows.mixed_opposite_cap(7)
  ⟨[(39, 1), (55, 1), (246, -15), (247, -14), (248, -13), (249, -11), (250, -9), (251, -14), (252, -13), (253, -13), (254, -11), (255, -9)], 0⟩,
  -- 190 matrix[620] upper · Q9ProfileRows.total_cap(8)
  ⟨[(8, 1), (24, 1), (40, 1), (56, 1)], 17⟩,
  -- 191 matrix[624] upper · Q9ProfileRows.mixed_one_hot(9) [equality, left ≤ right]
  ⟨[(256, 1), (257, 1), (258, 1), (259, 1), (260, 1), (261, 1), (262, 1), (263, 1), (264, 1), (265, 1)], 1⟩,
  -- 192 matrix[625] upper · Q9ProfileRows.mixed_chosen(false, 9) [equality, left ≤ right]
  ⟨[(9, 1), (256, -1), (257, -1), (258, -1), (259, -1), (260, -1), (261, -2), (262, -2), (263, -3), (264, -4), (265, -5)], 0⟩,
  -- 193 matrix[626] upper · Q9ProfileRows.mixed_chosen(true, 9) [equality, left ≤ right]
  ⟨[(25, 1), (256, -1), (257, -2), (258, -3), (259, -4), (260, -5), (261, -1), (262, -2), (263, -1), (264, -1), (265, -1)], 0⟩,
  -- 194 matrix[627] upper · Q9ProfileRows.mixed_opposite_cap(9)
  ⟨[(41, 1), (57, 1), (256, -15), (257, -14), (258, -13), (259, -11), (260, -9), (261, -14), (262, -13), (263, -13), (264, -11), (265, -9)], 0⟩,
  -- 195 matrix[629] upper · Q9ProfileRows.mixed_one_hot(10) [equality, left ≤ right]
  ⟨[(266, 1), (267, 1), (268, 1), (269, 1), (270, 1), (271, 1), (272, 1), (273, 1), (274, 1), (275, 1)], 1⟩,
  -- 196 matrix[630] upper · Q9ProfileRows.mixed_chosen(false, 10) [equality, left ≤ right]
  ⟨[(10, 1), (266, -1), (267, -1), (268, -1), (269, -1), (270, -1), (271, -2), (272, -2), (273, -3), (274, -4), (275, -5)], 0⟩,
  -- 197 matrix[631] upper · Q9ProfileRows.mixed_chosen(true, 10) [equality, left ≤ right]
  ⟨[(26, 1), (266, -1), (267, -2), (268, -3), (269, -4), (270, -5), (271, -1), (272, -2), (273, -1), (274, -1), (275, -1)], 0⟩,
  -- 198 matrix[632] upper · Q9ProfileRows.mixed_opposite_cap(10)
  ⟨[(42, 1), (58, 1), (266, -15), (267, -14), (268, -13), (269, -11), (270, -9), (271, -14), (272, -13), (273, -13), (274, -11), (275, -9)], 0⟩,
  -- 199 matrix[634] upper · Q9ProfileRows.mixed_one_hot(11) [equality, left ≤ right]
  ⟨[(276, 1), (277, 1), (278, 1), (279, 1), (280, 1), (281, 1), (282, 1), (283, 1), (284, 1), (285, 1)], 1⟩,
  -- 200 matrix[635] upper · Q9ProfileRows.mixed_chosen(false, 11) [equality, left ≤ right]
  ⟨[(11, 1), (276, -1), (277, -1), (278, -1), (279, -1), (280, -1), (281, -2), (282, -2), (283, -3), (284, -4), (285, -5)], 0⟩,
  -- 201 matrix[636] upper · Q9ProfileRows.mixed_chosen(true, 11) [equality, left ≤ right]
  ⟨[(27, 1), (276, -1), (277, -2), (278, -3), (279, -4), (280, -5), (281, -1), (282, -2), (283, -1), (284, -1), (285, -1)], 0⟩,
  -- 202 matrix[637] upper · Q9ProfileRows.mixed_opposite_cap(11)
  ⟨[(43, 1), (59, 1), (276, -15), (277, -14), (278, -13), (279, -11), (280, -9), (281, -14), (282, -13), (283, -13), (284, -11), (285, -9)], 0⟩,
  -- 203 matrix[639] upper · Q9ProfileRows.mixed_one_hot(12) [equality, left ≤ right]
  ⟨[(286, 1), (287, 1), (288, 1), (289, 1), (290, 1), (291, 1), (292, 1), (293, 1), (294, 1), (295, 1)], 1⟩,
  -- 204 matrix[640] upper · Q9ProfileRows.mixed_chosen(false, 12) [equality, left ≤ right]
  ⟨[(12, 1), (286, -1), (287, -1), (288, -1), (289, -1), (290, -1), (291, -2), (292, -2), (293, -3), (294, -4), (295, -5)], 0⟩,
  -- 205 matrix[641] upper · Q9ProfileRows.mixed_chosen(true, 12) [equality, left ≤ right]
  ⟨[(28, 1), (286, -1), (287, -2), (288, -3), (289, -4), (290, -5), (291, -1), (292, -2), (293, -1), (294, -1), (295, -1)], 0⟩,
  -- 206 matrix[642] upper · Q9ProfileRows.mixed_opposite_cap(12)
  ⟨[(44, 1), (60, 1), (286, -15), (287, -14), (288, -13), (289, -11), (290, -9), (291, -14), (292, -13), (293, -13), (294, -11), (295, -9)], 0⟩,
  -- 207 matrix[643] upper · Q9ProfileRows.total_cap(13)
  ⟨[(13, 1), (29, 1), (45, 1), (61, 1)], 17⟩,
  -- 208 matrix[644] upper · Q9ProfileRows.exposed_joint_cap(true, 13)
  ⟨[(13, 2), (29, 2), (45, 1), (61, 1)], 29⟩,
  -- 209 matrix[646] upper · Q9ProfileRows.total_cap(14)
  ⟨[(14, 1), (30, 1), (46, 1), (62, 1)], 17⟩,
  -- 210 matrix[647] upper · Q9ProfileRows.exposed_joint_cap(true, 14)
  ⟨[(14, 2), (30, 2), (46, 1), (62, 1)], 29⟩,
  -- 211 matrix[650] upper · Q9ProfileRows.mixed_one_hot(15) [equality, left ≤ right]
  ⟨[(296, 1), (297, 1), (298, 1), (299, 1), (300, 1), (301, 1), (302, 1), (303, 1), (304, 1), (305, 1)], 1⟩,
  -- 212 matrix[651] upper · Q9ProfileRows.mixed_chosen(false, 15) [equality, left ≤ right]
  ⟨[(15, 1), (296, -1), (297, -1), (298, -1), (299, -1), (300, -1), (301, -2), (302, -2), (303, -3), (304, -4), (305, -5)], 0⟩,
  -- 213 matrix[652] upper · Q9ProfileRows.mixed_chosen(true, 15) [equality, left ≤ right]
  ⟨[(31, 1), (296, -1), (297, -2), (298, -3), (299, -4), (300, -5), (301, -1), (302, -2), (303, -1), (304, -1), (305, -1)], 0⟩,
  -- 214 matrix[653] upper · Q9ProfileRows.mixed_opposite_cap(15)
  ⟨[(47, 1), (63, 1), (296, -15), (297, -14), (298, -13), (299, -11), (300, -9), (301, -14), (302, -13), (303, -13), (304, -11), (305, -9)], 0⟩,
  -- 215 matrix[655] upper · Q9ProfileRows.exposure_link(false, 1, 2)
  ⟨[(230, 1), (306, -1)], 0⟩,
  -- 216 matrix[656] upper · Q9ProfileRows.exposure_cap(false, 1)
  ⟨[(1, 1), (306, 6)], 14⟩,
  -- 217 matrix[661] upper · Q9ProfileRows.exposure_link(false, 3, 2)
  ⟨[(250, 1), (308, -1)], 0⟩,
  -- 218 matrix[662] upper · Q9ProfileRows.exposure_cap(false, 3)
  ⟨[(3, 1), (308, 6)], 14⟩,
  -- 219 matrix[663] upper · Q9ProfileRows.exposure_link(false, 4, 3)
  ⟨[(290, 1), (309, -1)], 0⟩,
  -- 220 matrix[664] upper · Q9ProfileRows.exposure_link(false, 4, 0)
  ⟨[(230, 1), (309, -1)], 0⟩,
  -- 221 matrix[665] upper · Q9ProfileRows.exposure_link(false, 4, 1)
  ⟨[(240, 1), (309, -1)], 0⟩,
  -- 222 matrix[666] upper · Q9ProfileRows.exposure_cap(false, 4)
  ⟨[(4, 1), (309, 6)], 14⟩,
  -- 223 matrix[671] upper · Q9ProfileRows.exposure_link(true, 13, 2)
  ⟨[(265, 1), (311, -1)], 0⟩,
  -- 224 matrix[672] upper · Q9ProfileRows.exposure_link(true, 13, 0)
  ⟨[(295, 1), (311, -1)], 0⟩,
  -- 225 matrix[673] upper · Q9ProfileRows.exposure_link(true, 13, 3)
  ⟨[(235, 1), (311, -1)], 0⟩,
  -- 226 matrix[674] upper · Q9ProfileRows.exposure_link(true, 13, 1)
  ⟨[(305, 1), (311, -1)], 0⟩,
  -- 227 matrix[675] upper · Q9ProfileRows.exposure_cap(true, 13)
  ⟨[(29, 1), (311, 6)], 14⟩,
  -- 228 matrix[677] upper · Q9ProfileRows.exposure_link(true, 14, 1)
  ⟨[(295, 1), (312, -1)], 0⟩,
  -- 229 matrix[678] upper · Q9ProfileRows.exposure_link(true, 14, 3)
  ⟨[(245, 1), (312, -1)], 0⟩,
  -- 230 matrix[679] upper · Q9ProfileRows.exposure_link(true, 14, 0)
  ⟨[(305, 1), (312, -1)], 0⟩,
  -- 231 matrix[680] upper · Q9ProfileRows.exposure_cap(true, 14)
  ⟨[(30, 1), (312, 6)], 14⟩,
  -- 232 matrix[693] upper · Q9ProfileRows.midpoint_caps.2(1, 13, 9, 3, 2)
  ⟨[(1, 2), (9, 2), (13, 2), (17, 2), (25, 2), (29, 2), (33, 1), (41, 1), (45, 1), (49, 1), (57, 1), (61, 1)], 76⟩,
  -- 233 matrix[694] upper · Q9ProfileRows.midpoint_caps.2(1, 13, 5, 2, 3)
  ⟨[(1, 2), (5, 2), (13, 2), (17, 2), (21, 2), (29, 2), (33, 1), (37, 1), (45, 1), (49, 1), (53, 1), (61, 1)], 76⟩,
  -- 234 matrix[696] upper · Q9ProfileRows.midpoint_caps.2(2, 14, 6, 2, 3)
  ⟨[(2, 2), (6, 2), (14, 2), (18, 2), (22, 2), (30, 2), (34, 1), (38, 1), (46, 1), (50, 1), (54, 1), (62, 1)], 76⟩,
  -- 235 matrix[699] upper · Q9ProfileRows.midpoint_caps.2(4, 14, 12, 3, 1)
  ⟨[(4, 2), (12, 2), (14, 2), (20, 2), (28, 2), (30, 2), (36, 1), (44, 1), (46, 1), (52, 1), (60, 1), (62, 1)], 76⟩,
  -- 236 matrix[700] upper · Q9ProfileRows.midpoint_caps.2(4, 14, 6, 1, 3)
  ⟨[(4, 2), (6, 2), (14, 2), (20, 2), (22, 2), (30, 2), (36, 1), (38, 1), (46, 1), (52, 1), (54, 1), (62, 1)], 76⟩,
  -- 237 matrix[701] upper · Q9ProfileRows.midpoint_caps.2(8, 13, 9, 0, 2)
  ⟨[(8, 2), (9, 2), (13, 2), (24, 2), (25, 2), (29, 2), (40, 1), (41, 1), (45, 1), (56, 1), (57, 1), (61, 1)], 76⟩,
  -- 238 matrix[703] upper · Q9ProfileRows.midpoint_caps.2(8, 14, 10, 1, 2)
  ⟨[(8, 2), (10, 2), (14, 2), (24, 2), (26, 2), (30, 2), (40, 1), (42, 1), (46, 1), (56, 1), (58, 1), (62, 1)], 76⟩,
  -- 239 matrix[741] upper · Q9ProfileRows.edge_overlap(false, 3, 0)
  ⟨[(3, 1), (34, 1), (108, -1)], 16⟩,
  -- 240 matrix[744] upper · Q9ProfileRows.edge_overlap(false, 3, 1)
  ⟨[(3, 1), (33, 1), (109, -1)], 16⟩,
  -- 241 matrix[759] upper · Q9ProfileRows.edge_overlap(false, 4, 2)
  ⟨[(4, 1), (32, 1), (114, -1)], 16⟩,
  -- 242 matrix[810] upper · Q9ProfileRows.edge_overlap(false, 8, 3)
  ⟨[(8, 1), (32, 1), (131, -1)], 16⟩,
  -- 243 matrix[897] upper · Q9ProfileRows.mixed_free_selector(false, 5)
  ⟨[(5, -3), (69, 1), (235, 3)], 0⟩,
  -- 244 matrix[900] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 5)
  ⟨[(37, 2), (69, -1), (235, 32)], 32⟩,
  -- 245 matrix[901] upper · Q9ProfileRows.mixed_free_selector(false, 6)
  ⟨[(6, -3), (70, 1), (245, 3)], 0⟩,
  -- 246 matrix[904] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 6)
  ⟨[(38, 2), (70, -1), (245, 32)], 32⟩,
  -- 247 matrix[905] upper · Q9ProfileRows.mixed_free_selector(false, 7)
  ⟨[(7, -3), (71, 1), (255, 3)], 0⟩,
  -- 248 matrix[908] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 7)
  ⟨[(39, 2), (71, -1), (255, 32)], 32⟩,
  -- 249 matrix[909] upper · Q9ProfileRows.mixed_free_selector(false, 9)
  ⟨[(9, -3), (73, 1), (265, 3)], 0⟩,
  -- 250 matrix[912] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 9)
  ⟨[(41, 2), (73, -1), (265, 32)], 32⟩,
  -- 251 matrix[917] upper · Q9ProfileRows.mixed_free_selector(false, 11)
  ⟨[(11, -3), (75, 1), (285, 3)], 0⟩,
  -- 252 matrix[920] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 11)
  ⟨[(43, 2), (75, -1), (285, 32)], 32⟩,
  -- 253 matrix[921] upper · Q9ProfileRows.mixed_free_selector(false, 12)
  ⟨[(12, -3), (76, 1), (295, 3)], 0⟩,
  -- 254 matrix[922] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 12)
  ⟨[(60, 1), (286, -9), (287, -9), (288, -9), (289, -9), (290, -9), (291, -8), (292, -8), (293, -7), (294, -3), (295, -3)], 0⟩,
  -- 255 matrix[925] upper · Q9ProfileRows.mixed_free_selector(false, 15)
  ⟨[(15, -3), (79, 1), (305, 3)], 0⟩,
  -- 256 matrix[926] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 15)
  ⟨[(63, 1), (296, -9), (297, -9), (298, -9), (299, -9), (300, -9), (301, -8), (302, -8), (303, -7), (304, -3), (305, -3)], 0⟩,
  -- 257 matrix[1101] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 13, 0)
  ⟨[(29, 1), (44, 1)], 16⟩,
  -- 258 matrix[1107] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 13, 2)
  ⟨[(29, 1), (41, 1)], 16⟩,
  -- 259 matrix[1110] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 13, 3)
  ⟨[(29, 1), (37, 1)], 16⟩,
  -- 260 matrix[1116] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 14, 1)
  ⟨[(30, 1), (44, 1)], 16⟩,
  -- 261 matrix[1119] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 14, 2)
  ⟨[(30, 1), (42, 1)], 16⟩,
  -- 262 matrix[1122] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 14, 3)
  ⟨[(30, 1), (38, 1)], 16⟩,
  -- 263 matrix[1135] upper · Q9ProfileRows.mixed_free_selector(true, 5)
  ⟨[(21, -3), (85, 1), (230, 3)], 0⟩,
  -- 264 matrix[1136] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 5)
  ⟨[(37, 1), (226, -9), (227, -8), (228, -7), (229, -3), (230, -3), (231, -9), (232, -8), (233, -9), (234, -9), (235, -9)], 0⟩,
  -- 265 matrix[1139] upper · Q9ProfileRows.mixed_free_selector(true, 6)
  ⟨[(22, -3), (86, 1), (240, 3)], 0⟩,
  -- 266 matrix[1140] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 6)
  ⟨[(38, 1), (236, -9), (237, -8), (238, -7), (239, -3), (240, -3), (241, -9), (242, -8), (243, -9), (244, -9), (245, -9)], 0⟩,
  -- 267 matrix[1144] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 7)
  ⟨[(39, 1), (246, -9), (247, -8), (248, -7), (249, -3), (250, -3), (251, -9), (252, -8), (253, -9), (254, -9), (255, -9)], 0⟩,
  -- 268 matrix[1147] upper · Q9ProfileRows.mixed_free_selector(true, 9)
  ⟨[(25, -3), (89, 1), (260, 3)], 0⟩,
  -- 269 matrix[1148] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 9)
  ⟨[(41, 1), (256, -9), (257, -8), (258, -7), (259, -3), (260, -3), (261, -9), (262, -8), (263, -9), (264, -9), (265, -9)], 0⟩,
  -- 270 matrix[1152] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 10)
  ⟨[(42, 1), (266, -9), (267, -8), (268, -7), (269, -3), (270, -3), (271, -9), (272, -8), (273, -9), (274, -9), (275, -9)], 0⟩,
  -- 271 matrix[1156] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 11)
  ⟨[(43, 1), (276, -9), (277, -8), (278, -7), (279, -3), (280, -3), (281, -9), (282, -8), (283, -9), (284, -9), (285, -9)], 0⟩,
  -- 272 matrix[1159] upper · Q9ProfileRows.mixed_free_selector(true, 12)
  ⟨[(28, -3), (92, 1), (290, 3)], 0⟩,
  -- 273 matrix[1160] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 12)
  ⟨[(44, 1), (286, -9), (287, -8), (288, -7), (289, -3), (290, -3), (291, -9), (292, -8), (293, -9), (294, -9), (295, -9)], 0⟩,
  -- 274 matrix[1166] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 15)
  ⟨[(63, 2), (95, -1), (300, 32)], 32⟩,
  -- 275 matrix[1168] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.2(true, 13, 0)
  ⟨[(29, 2), (45, 2), (61, 1)], 29⟩,
  -- 276 matrix[1170] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.2(true, 14, 0)
  ⟨[(30, 2), (46, 2), (62, 1)], 29⟩,
  -- 277 root lower column 23 · Q9ProfileRows.chosen_lower_mixed for .chosen true 7
  ⟨[(23, -1)], -1⟩,
  -- 278 root lower column 27 · Q9ProfileRows.chosen_lower_mixed for .chosen true 11
  ⟨[(27, -1)], -1⟩,
  -- 279 root lower column 48 · Q9ProfileRows.eval_nonneg for .opposite true 0
  ⟨[(48, -1)], 0⟩,
  -- 280 root lower column 49 · Q9ProfileRows.eval_nonneg for .opposite true 1
  ⟨[(49, -1)], 0⟩,
  -- 281 root lower column 50 · Q9ProfileRows.eval_nonneg for .opposite true 2
  ⟨[(50, -1)], 0⟩,
  -- 282 root lower column 51 · Q9ProfileRows.eval_nonneg for .opposite true 3
  ⟨[(51, -1)], 0⟩,
  -- 283 root lower column 52 · Q9ProfileRows.eval_nonneg for .opposite true 4
  ⟨[(52, -1)], 0⟩,
  -- 284 root lower column 56 · Q9ProfileRows.eval_nonneg for .opposite true 8
  ⟨[(56, -1)], 0⟩,
  -- 285 root lower column 84 · Q9ProfileRows.eval_nonneg for .free true 4
  ⟨[(84, -1)], 0⟩,
  -- 286 root lower column 88 · Q9ProfileRows.eval_nonneg for .free true 8
  ⟨[(88, -1)], 0⟩,
  -- 287 root lower column 100 · Q9ProfileRows.eval_nonneg for .edge false 1 0
  ⟨[(100, -1)], 0⟩,
  -- 288 root lower column 105 · Q9ProfileRows.eval_nonneg for .edge false 2 1
  ⟨[(105, -1)], 0⟩,
  -- 289 root lower column 108 · Q9ProfileRows.eval_nonneg for .edge false 3 0
  ⟨[(108, -1)], 0⟩,
  -- 290 root lower column 109 · Q9ProfileRows.eval_nonneg for .edge false 3 1
  ⟨[(109, -1)], 0⟩,
  -- 291 root lower column 114 · Q9ProfileRows.eval_nonneg for .edge false 4 2
  ⟨[(114, -1)], 0⟩,
  -- 292 root lower column 116 · Q9ProfileRows.eval_nonneg for .edge false 5 0
  ⟨[(116, -1)], 0⟩,
  -- 293 root lower column 118 · Q9ProfileRows.eval_nonneg for .edge false 5 2
  ⟨[(118, -1)], 0⟩,
  -- 294 root lower column 119 · Q9ProfileRows.eval_nonneg for .edge false 5 3
  ⟨[(119, -1)], 0⟩,
  -- 295 root lower column 121 · Q9ProfileRows.eval_nonneg for .edge false 6 1
  ⟨[(121, -1)], 0⟩,
  -- 296 root lower column 122 · Q9ProfileRows.eval_nonneg for .edge false 6 2
  ⟨[(122, -1)], 0⟩,
  -- 297 root lower column 123 · Q9ProfileRows.eval_nonneg for .edge false 6 3
  ⟨[(123, -1)], 0⟩,
  -- 298 root lower column 124 · Q9ProfileRows.eval_nonneg for .edge false 7 0
  ⟨[(124, -1)], 0⟩,
  -- 299 root lower column 125 · Q9ProfileRows.eval_nonneg for .edge false 7 1
  ⟨[(125, -1)], 0⟩,
  -- 300 root lower column 126 · Q9ProfileRows.eval_nonneg for .edge false 7 2
  ⟨[(126, -1)], 0⟩,
  -- 301 root lower column 127 · Q9ProfileRows.eval_nonneg for .edge false 7 3
  ⟨[(127, -1)], 0⟩,
  -- 302 root lower column 131 · Q9ProfileRows.eval_nonneg for .edge false 8 3
  ⟨[(131, -1)], 0⟩,
  -- 303 root lower column 132 · Q9ProfileRows.eval_nonneg for .edge false 9 0
  ⟨[(132, -1)], 0⟩,
  -- 304 root lower column 134 · Q9ProfileRows.eval_nonneg for .edge false 9 2
  ⟨[(134, -1)], 0⟩,
  -- 305 root lower column 135 · Q9ProfileRows.eval_nonneg for .edge false 9 3
  ⟨[(135, -1)], 0⟩,
  -- 306 root lower column 137 · Q9ProfileRows.eval_nonneg for .edge false 10 1
  ⟨[(137, -1)], 0⟩,
  -- 307 root lower column 138 · Q9ProfileRows.eval_nonneg for .edge false 10 2
  ⟨[(138, -1)], 0⟩,
  -- 308 root lower column 139 · Q9ProfileRows.eval_nonneg for .edge false 10 3
  ⟨[(139, -1)], 0⟩,
  -- 309 root lower column 140 · Q9ProfileRows.eval_nonneg for .edge false 11 0
  ⟨[(140, -1)], 0⟩,
  -- 310 root lower column 141 · Q9ProfileRows.eval_nonneg for .edge false 11 1
  ⟨[(141, -1)], 0⟩,
  -- 311 root lower column 142 · Q9ProfileRows.eval_nonneg for .edge false 11 2
  ⟨[(142, -1)], 0⟩,
  -- 312 root lower column 143 · Q9ProfileRows.eval_nonneg for .edge false 11 3
  ⟨[(143, -1)], 0⟩,
  -- 313 root lower column 146 · Q9ProfileRows.eval_nonneg for .edge false 12 2
  ⟨[(146, -1)], 0⟩,
  -- 314 root lower column 147 · Q9ProfileRows.eval_nonneg for .edge false 12 3
  ⟨[(147, -1)], 0⟩,
  -- 315 root lower column 148 · Q9ProfileRows.eval_nonneg for .edge false 13 0
  ⟨[(148, -1)], 0⟩,
  -- 316 root lower column 149 · Q9ProfileRows.eval_nonneg for .edge false 13 1
  ⟨[(149, -1)], 0⟩,
  -- 317 root lower column 150 · Q9ProfileRows.eval_nonneg for .edge false 13 2
  ⟨[(150, -1)], 0⟩,
  -- 318 root lower column 151 · Q9ProfileRows.eval_nonneg for .edge false 13 3
  ⟨[(151, -1)], 0⟩,
  -- 319 root lower column 152 · Q9ProfileRows.eval_nonneg for .edge false 14 0
  ⟨[(152, -1)], 0⟩,
  -- 320 root lower column 153 · Q9ProfileRows.eval_nonneg for .edge false 14 1
  ⟨[(153, -1)], 0⟩,
  -- 321 root lower column 154 · Q9ProfileRows.eval_nonneg for .edge false 14 2
  ⟨[(154, -1)], 0⟩,
  -- 322 root lower column 155 · Q9ProfileRows.eval_nonneg for .edge false 14 3
  ⟨[(155, -1)], 0⟩,
  -- 323 root lower column 156 · Q9ProfileRows.eval_nonneg for .edge false 15 0
  ⟨[(156, -1)], 0⟩,
  -- 324 root lower column 157 · Q9ProfileRows.eval_nonneg for .edge false 15 1
  ⟨[(157, -1)], 0⟩,
  -- 325 root lower column 158 · Q9ProfileRows.eval_nonneg for .edge false 15 2
  ⟨[(158, -1)], 0⟩,
  -- 326 root lower column 159 · Q9ProfileRows.eval_nonneg for .edge false 15 3
  ⟨[(159, -1)], 0⟩,
  -- 327 root lower column 160 · Q9ProfileRows.eval_nonneg for .edge true 0 0
  ⟨[(160, -1)], 0⟩,
  -- 328 root lower column 164 · Q9ProfileRows.eval_nonneg for .edge true 1 0
  ⟨[(164, -1)], 0⟩,
  -- 329 root lower column 165 · Q9ProfileRows.eval_nonneg for .edge true 1 1
  ⟨[(165, -1)], 0⟩,
  -- 330 root lower column 168 · Q9ProfileRows.eval_nonneg for .edge true 2 0
  ⟨[(168, -1)], 0⟩,
  -- 331 root lower column 169 · Q9ProfileRows.eval_nonneg for .edge true 2 1
  ⟨[(169, -1)], 0⟩,
  -- 332 root lower column 172 · Q9ProfileRows.eval_nonneg for .edge true 3 0
  ⟨[(172, -1)], 0⟩,
  -- 333 root lower column 173 · Q9ProfileRows.eval_nonneg for .edge true 3 1
  ⟨[(173, -1)], 0⟩,
  -- 334 root lower column 176 · Q9ProfileRows.eval_nonneg for .edge true 4 0
  ⟨[(176, -1)], 0⟩,
  -- 335 root lower column 177 · Q9ProfileRows.eval_nonneg for .edge true 4 1
  ⟨[(177, -1)], 0⟩,
  -- 336 root lower column 178 · Q9ProfileRows.eval_nonneg for .edge true 4 2
  ⟨[(178, -1)], 0⟩,
  -- 337 root lower column 180 · Q9ProfileRows.eval_nonneg for .edge true 5 0
  ⟨[(180, -1)], 0⟩,
  -- 338 root lower column 182 · Q9ProfileRows.eval_nonneg for .edge true 5 2
  ⟨[(182, -1)], 0⟩,
  -- 339 root lower column 185 · Q9ProfileRows.eval_nonneg for .edge true 6 1
  ⟨[(185, -1)], 0⟩,
  -- 340 root lower column 186 · Q9ProfileRows.eval_nonneg for .edge true 6 2
  ⟨[(186, -1)], 0⟩,
  -- 341 root lower column 188 · Q9ProfileRows.eval_nonneg for .edge true 7 0
  ⟨[(188, -1)], 0⟩,
  -- 342 root lower column 190 · Q9ProfileRows.eval_nonneg for .edge true 7 2
  ⟨[(190, -1)], 0⟩,
  -- 343 root lower column 195 · Q9ProfileRows.eval_nonneg for .edge true 8 3
  ⟨[(195, -1)], 0⟩,
  -- 344 root lower column 196 · Q9ProfileRows.eval_nonneg for .edge true 9 0
  ⟨[(196, -1)], 0⟩,
  -- 345 root lower column 199 · Q9ProfileRows.eval_nonneg for .edge true 9 3
  ⟨[(199, -1)], 0⟩,
  -- 346 root lower column 201 · Q9ProfileRows.eval_nonneg for .edge true 10 1
  ⟨[(201, -1)], 0⟩,
  -- 347 root lower column 203 · Q9ProfileRows.eval_nonneg for .edge true 10 3
  ⟨[(203, -1)], 0⟩,
  -- 348 root lower column 204 · Q9ProfileRows.eval_nonneg for .edge true 11 0
  ⟨[(204, -1)], 0⟩,
  -- 349 root lower column 207 · Q9ProfileRows.eval_nonneg for .edge true 11 3
  ⟨[(207, -1)], 0⟩,
  -- 350 root lower column 208 · Q9ProfileRows.eval_nonneg for .edge true 12 0
  ⟨[(208, -1)], 0⟩,
  -- 351 root lower column 209 · Q9ProfileRows.eval_nonneg for .edge true 12 1
  ⟨[(209, -1)], 0⟩,
  -- 352 root lower column 220 · Q9ProfileRows.eval_nonneg for .edge true 15 0
  ⟨[(220, -1)], 0⟩,
  -- 353 root lower column 221 · Q9ProfileRows.eval_nonneg for .edge true 15 1
  ⟨[(221, -1)], 0⟩,
  -- 354 root lower column 226 · Q9ProfileRows.eval_nonneg for .mix 5 1 1
  ⟨[(226, -1)], 0⟩,
  -- 355 root lower column 227 · Q9ProfileRows.eval_nonneg for .mix 5 1 2
  ⟨[(227, -1)], 0⟩,
  -- 356 root lower column 228 · Q9ProfileRows.eval_nonneg for .mix 5 1 3
  ⟨[(228, -1)], 0⟩,
  -- 357 root lower column 229 · Q9ProfileRows.eval_nonneg for .mix 5 1 4
  ⟨[(229, -1)], 0⟩,
  -- 358 root lower column 231 · Q9ProfileRows.eval_nonneg for .mix 5 2 1
  ⟨[(231, -1)], 0⟩,
  -- 359 root lower column 232 · Q9ProfileRows.eval_nonneg for .mix 5 2 2
  ⟨[(232, -1)], 0⟩,
  -- 360 root lower column 233 · Q9ProfileRows.eval_nonneg for .mix 5 3 1
  ⟨[(233, -1)], 0⟩,
  -- 361 root lower column 234 · Q9ProfileRows.eval_nonneg for .mix 5 4 1
  ⟨[(234, -1)], 0⟩,
  -- 362 root lower column 236 · Q9ProfileRows.eval_nonneg for .mix 6 1 1
  ⟨[(236, -1)], 0⟩,
  -- 363 root lower column 237 · Q9ProfileRows.eval_nonneg for .mix 6 1 2
  ⟨[(237, -1)], 0⟩,
  -- 364 root lower column 238 · Q9ProfileRows.eval_nonneg for .mix 6 1 3
  ⟨[(238, -1)], 0⟩,
  -- 365 root lower column 239 · Q9ProfileRows.eval_nonneg for .mix 6 1 4
  ⟨[(239, -1)], 0⟩,
  -- 366 root lower column 241 · Q9ProfileRows.eval_nonneg for .mix 6 2 1
  ⟨[(241, -1)], 0⟩,
  -- 367 root lower column 242 · Q9ProfileRows.eval_nonneg for .mix 6 2 2
  ⟨[(242, -1)], 0⟩,
  -- 368 root lower column 243 · Q9ProfileRows.eval_nonneg for .mix 6 3 1
  ⟨[(243, -1)], 0⟩,
  -- 369 root lower column 244 · Q9ProfileRows.eval_nonneg for .mix 6 4 1
  ⟨[(244, -1)], 0⟩,
  -- 370 root lower column 246 · Q9ProfileRows.eval_nonneg for .mix 7 1 1
  ⟨[(246, -1)], 0⟩,
  -- 371 root lower column 247 · Q9ProfileRows.eval_nonneg for .mix 7 1 2
  ⟨[(247, -1)], 0⟩,
  -- 372 root lower column 248 · Q9ProfileRows.eval_nonneg for .mix 7 1 3
  ⟨[(248, -1)], 0⟩,
  -- 373 root lower column 249 · Q9ProfileRows.eval_nonneg for .mix 7 1 4
  ⟨[(249, -1)], 0⟩,
  -- 374 root lower column 251 · Q9ProfileRows.eval_nonneg for .mix 7 2 1
  ⟨[(251, -1)], 0⟩,
  -- 375 root lower column 252 · Q9ProfileRows.eval_nonneg for .mix 7 2 2
  ⟨[(252, -1)], 0⟩,
  -- 376 root lower column 253 · Q9ProfileRows.eval_nonneg for .mix 7 3 1
  ⟨[(253, -1)], 0⟩,
  -- 377 root lower column 254 · Q9ProfileRows.eval_nonneg for .mix 7 4 1
  ⟨[(254, -1)], 0⟩,
  -- 378 root lower column 256 · Q9ProfileRows.eval_nonneg for .mix 9 1 1
  ⟨[(256, -1)], 0⟩,
  -- 379 root lower column 257 · Q9ProfileRows.eval_nonneg for .mix 9 1 2
  ⟨[(257, -1)], 0⟩,
  -- 380 root lower column 258 · Q9ProfileRows.eval_nonneg for .mix 9 1 3
  ⟨[(258, -1)], 0⟩,
  -- 381 root lower column 259 · Q9ProfileRows.eval_nonneg for .mix 9 1 4
  ⟨[(259, -1)], 0⟩,
  -- 382 root lower column 261 · Q9ProfileRows.eval_nonneg for .mix 9 2 1
  ⟨[(261, -1)], 0⟩,
  -- 383 root lower column 262 · Q9ProfileRows.eval_nonneg for .mix 9 2 2
  ⟨[(262, -1)], 0⟩,
  -- 384 root lower column 263 · Q9ProfileRows.eval_nonneg for .mix 9 3 1
  ⟨[(263, -1)], 0⟩,
  -- 385 root lower column 264 · Q9ProfileRows.eval_nonneg for .mix 9 4 1
  ⟨[(264, -1)], 0⟩,
  -- 386 root lower column 266 · Q9ProfileRows.eval_nonneg for .mix 10 1 1
  ⟨[(266, -1)], 0⟩,
  -- 387 root lower column 267 · Q9ProfileRows.eval_nonneg for .mix 10 1 2
  ⟨[(267, -1)], 0⟩,
  -- 388 root lower column 268 · Q9ProfileRows.eval_nonneg for .mix 10 1 3
  ⟨[(268, -1)], 0⟩,
  -- 389 root lower column 269 · Q9ProfileRows.eval_nonneg for .mix 10 1 4
  ⟨[(269, -1)], 0⟩,
  -- 390 root lower column 271 · Q9ProfileRows.eval_nonneg for .mix 10 2 1
  ⟨[(271, -1)], 0⟩,
  -- 391 root lower column 272 · Q9ProfileRows.eval_nonneg for .mix 10 2 2
  ⟨[(272, -1)], 0⟩,
  -- 392 root lower column 273 · Q9ProfileRows.eval_nonneg for .mix 10 3 1
  ⟨[(273, -1)], 0⟩,
  -- 393 root lower column 274 · Q9ProfileRows.eval_nonneg for .mix 10 4 1
  ⟨[(274, -1)], 0⟩,
  -- 394 root lower column 276 · Q9ProfileRows.eval_nonneg for .mix 11 1 1
  ⟨[(276, -1)], 0⟩,
  -- 395 root lower column 277 · Q9ProfileRows.eval_nonneg for .mix 11 1 2
  ⟨[(277, -1)], 0⟩,
  -- 396 root lower column 278 · Q9ProfileRows.eval_nonneg for .mix 11 1 3
  ⟨[(278, -1)], 0⟩,
  -- 397 root lower column 279 · Q9ProfileRows.eval_nonneg for .mix 11 1 4
  ⟨[(279, -1)], 0⟩,
  -- 398 root lower column 281 · Q9ProfileRows.eval_nonneg for .mix 11 2 1
  ⟨[(281, -1)], 0⟩,
  -- 399 root lower column 282 · Q9ProfileRows.eval_nonneg for .mix 11 2 2
  ⟨[(282, -1)], 0⟩,
  -- 400 root lower column 283 · Q9ProfileRows.eval_nonneg for .mix 11 3 1
  ⟨[(283, -1)], 0⟩,
  -- 401 root lower column 284 · Q9ProfileRows.eval_nonneg for .mix 11 4 1
  ⟨[(284, -1)], 0⟩,
  -- 402 root lower column 286 · Q9ProfileRows.eval_nonneg for .mix 12 1 1
  ⟨[(286, -1)], 0⟩,
  -- 403 root lower column 287 · Q9ProfileRows.eval_nonneg for .mix 12 1 2
  ⟨[(287, -1)], 0⟩,
  -- 404 root lower column 288 · Q9ProfileRows.eval_nonneg for .mix 12 1 3
  ⟨[(288, -1)], 0⟩,
  -- 405 root lower column 289 · Q9ProfileRows.eval_nonneg for .mix 12 1 4
  ⟨[(289, -1)], 0⟩,
  -- 406 root lower column 291 · Q9ProfileRows.eval_nonneg for .mix 12 2 1
  ⟨[(291, -1)], 0⟩,
  -- 407 root lower column 292 · Q9ProfileRows.eval_nonneg for .mix 12 2 2
  ⟨[(292, -1)], 0⟩,
  -- 408 root lower column 293 · Q9ProfileRows.eval_nonneg for .mix 12 3 1
  ⟨[(293, -1)], 0⟩,
  -- 409 root lower column 294 · Q9ProfileRows.eval_nonneg for .mix 12 4 1
  ⟨[(294, -1)], 0⟩,
  -- 410 root lower column 296 · Q9ProfileRows.eval_nonneg for .mix 15 1 1
  ⟨[(296, -1)], 0⟩,
  -- 411 root lower column 297 · Q9ProfileRows.eval_nonneg for .mix 15 1 2
  ⟨[(297, -1)], 0⟩,
  -- 412 root lower column 298 · Q9ProfileRows.eval_nonneg for .mix 15 1 3
  ⟨[(298, -1)], 0⟩,
  -- 413 root lower column 299 · Q9ProfileRows.eval_nonneg for .mix 15 1 4
  ⟨[(299, -1)], 0⟩,
  -- 414 root lower column 301 · Q9ProfileRows.eval_nonneg for .mix 15 2 1
  ⟨[(301, -1)], 0⟩,
  -- 415 root lower column 302 · Q9ProfileRows.eval_nonneg for .mix 15 2 2
  ⟨[(302, -1)], 0⟩,
  -- 416 root lower column 303 · Q9ProfileRows.eval_nonneg for .mix 15 3 1
  ⟨[(303, -1)], 0⟩,
  -- 417 root lower column 304 · Q9ProfileRows.eval_nonneg for .mix 15 4 1
  ⟨[(304, -1)], 0⟩,
  -- 418 root upper column 13 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 13
  ⟨[(13, 1)], 0⟩,
  -- 419 root upper column 14 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 14
  ⟨[(14, 1)], 0⟩,
  -- 420 root upper column 16 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 0
  ⟨[(16, 1)], 0⟩,
  -- 421 root upper column 17 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 1
  ⟨[(17, 1)], 0⟩,
  -- 422 root upper column 18 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 2
  ⟨[(18, 1)], 0⟩,
  -- 423 root upper column 19 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 3
  ⟨[(19, 1)], 0⟩,
  -- 424 root upper column 20 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 4
  ⟨[(20, 1)], 0⟩,
  -- 425 root upper column 24 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 8
  ⟨[(24, 1)], 0⟩
]

private def node2 : Refutation 313 :=
  (.combination [
    (0, 41664), (1, 100608), (2, 71040), (3, 4224), (8, 4224), (10, 4224),
    (11, 8448), (12, 12672), (13, 4224), (14, 8448), (17, 4224), (18, 8448),
    (23, 4224), (28, 4224), (32, 4224), (36, 4224), (40, 7936), (43, 4224),
    (46, 4224), (49, 4224), (54, 4224), (60, 7936), (63, 4224), (68, 4224),
    (69, 8448), (70, 8448), (71, 12672), (72, 8448), (75, 12672), (76, 8448),
    (80, 12160), (81, 8448), (82, 8448), (83, 113280), (84, 44736), (87, 5952),
    (88, 5952), (89, 5952), (90, 5952), (94, 11904), (96, 11904), (97, 5952),
    (98, 5952), (99, 11904), (100, 11904), (101, 5952), (102, 5952), (103, 11904),
    (104, 11904), (105, 5952), (106, 5952), (107, 11904), (108, 11904), (114, 5952),
    (133, 5952), (153, 4224), (156, 10176), (157, 10176), (158, 5952), (159, 5952),
    (160, 5952), (161, 11904), (162, 11904), (163, 5952), (164, 5952), (165, 5952),
    (166, 11904), (167, 11904), (168, 5952), (169, 5952), (170, 11904), (172, 11904),
    (173, 527616), (174, 75264), (175, 87936), (176, 87936), (177, 83712), (178, 83712),
    (179, 1189440), (180, 113280), (181, 113280), (182, 56640), (183, 1189440), (184, 113280),
    (185, 113280), (186, 56640), (187, 1265427), (188, 126996), (189, 125115), (190, 56640),
    (191, 83712), (192, 1189440), (193, 113280), (194, 113280), (195, 56640), (196, 1189440),
    (197, 113280), (198, 113280), (199, 56640), (200, 1265427), (201, 126996), (202, 125115),
    (203, 56640), (204, 1189440), (205, 125952), (206, 113280), (207, 50304), (208, 62592),
    (210, 62592), (212, 1190208), (213, 149760), (214, 95424), (215, 34560), (240, 8448),
    (241, 8448), (242, 16896), (243, 16896), (248, 860), (249, 348), (252, 860),
    (253, 348), (254, 8448), (255, 6336), (256, 16384), (257, 28032), (258, 4032),
    (259, 14400), (260, 14400), (261, 4032), (262, 14400), (263, 14400), (268, 1032),
    (272, 1032), (273, 4224), (278, 11835), (279, 11835), (280, 12672), (281, 25344),
    (282, 25344), (283, 21120), (284, 16896), (285, 16896), (288, 8448), (289, 8448),
    (293, 8448), (294, 16896), (296, 8448), (297, 16896), (299, 7936), (300, 7936),
    (301, 16384), (304, 8448), (306, 16896), (307, 8448), (309, 16896), (310, 7936),
    (311, 7936), (313, 16384), (314, 8448), (315, 8448), (316, 8448), (317, 512),
    (318, 16896), (319, 16896), (320, 512), (321, 8448), (322, 16896), (323, 16896),
    (351, 1728), (352, 1728), (355, 113280), (356, 56640), (359, 56640), (363, 113280),
    (364, 56640), (367, 56640), (371, 154428), (372, 86985), (373, 19542), (374, 11835),
    (375, 84072), (376, 16629), (377, 13716), (379, 113280), (380, 56640), (383, 56640),
    (387, 113280), (388, 56640), (391, 56640), (395, 154428), (396, 86985), (397, 19542),
    (398, 11835), (399, 84072), (400, 16629), (401, 13716), (403, 138624), (404, 75648),
    (405, 12672), (407, 69312), (408, 6336), (411, 174336), (412, 113472), (413, 52608),
    (414, 26304), (415, 87168), (416, 26304), (418, 31488), (419, 76032), (420, 76032),
    (421, 20160), (422, 31296), (423, 31296), (424, 35520), (425, 35520), (426, 35520)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node2_checked : check (⟨[(225, 1)], 11⟩ :: rows) node2 = true :=
  by decide +kernel

private def node9 : Refutation 313 :=
  (.combination [
    (0, 136196914000), (1, 143818168480), (2, 16083262720), (4, 69799288160), (5, 79960960800), (7, 64272990880),
    (8, 36434511400), (9, 1481294920), (10, 1481294920), (12, 1481294920), (14, 2231385520), (17, 3899099120),
    (18, 5380394040), (19, 3899099120), (20, 5380394040), (21, 4428212040), (22, 4428212040), (23, 3899099120),
    (24, 5380394040), (25, 4428212040), (26, 2417804200), (28, 3899099120), (29, 5380394040), (30, 7390801880),
    (31, 9006552520), (33, 186418680), (34, 1667713600), (36, 4428212040), (37, 4428212040), (38, 4241793360),
    (40, 2760498440), (41, 2962589840), (42, 4241793360), (44, 2760498440), (45, 2962589840), (46, 4241793360),
    (49, 5723088280), (51, 2417804200), (52, 3899099120), (53, 4428212040), (54, 2417804200), (55, 2010407840),
    (57, 529112920), (58, 4578340480), (62, 1481294920), (64, 6588748320), (65, 2010407840), (66, 2010407840),
    (69, 5107453400), (72, 1667713600), (73, 186418680), (75, 6385597960), (76, 7390801880), (77, 4717884360),
    (78, 3236589440), (80, 1005203920), (81, 5723088280), (82, 4241793360), (85, 5723088280), (86, 4241793360),
    (89, 70861739200), (90, 21978256160), (93, 3710694960), (94, 28029504720), (100, 19702193560), (101, 9297342040),
    (102, 18732162680), (105, 28029504720), (106, 28029504720), (109, 30569922880), (110, 28029504720), (113, 28029504720),
    (114, 28029504720), (115, 15991498600), (116, 15991498600), (117, 8327311160), (118, 10867729320), (120, 9591899240),
    (121, 24318809760), (122, 24318809760), (124, 24318809760), (126, 26859227920), (129, 24318809760), (130, 24318809760),
    (131, 2540418160), (139, 1264588080), (140, 28029504720), (146, 28029504720), (152, 28029504720), (158, 28029504720),
    (159, 3710694960), (160, 2446106880), (162, 7421389920), (163, 47731698280), (164, 3710694960), (165, 3710694960),
    (166, 1264588080), (167, 7421389920), (168, 56059009440), (169, 3710694960), (170, 3710694960), (171, 1264588080),
    (172, 7421389920), (173, 58599427600), (174, 3710694960), (175, 3710694960), (176, 7421389920), (178, 56059009440),
    (179, 310260185760), (180, 52575693520), (181, 52575693520), (182, 52575693520), (183, 52575693520), (184, 41437652200),
    (185, 806908645760), (186, 79960960800), (187, 143818168480), (188, 5080836320), (189, 792936345880), (190, 79960960800),
    (191, 151439422960), (193, 790660697272), (194, 87160766128), (195, 146358586640), (196, 5080836320), (197, 39244039240),
    (198, 507144905680), (199, 57107015840), (200, 53086200160), (201, 20511876560), (202, 689767249920), (203, 70861739200),
    (204, 70861739200), (205, 29399646080), (206, 742405585845), (207, 85117822300), (208, 78538189765), (209, 29399646080),
    (210, 668592724800), (211, 68157619600), (212, 63523418560), (213, 29612696120), (214, 24222571520), (216, 33110341040),
    (218, 678083596680), (219, 81442255720), (220, 59729654320), (221, 23709131320), (227, 133656495840), (229, 22276082640),
    (235, 44457840), (237, 30443147280), (238, 5081267520), (244, 8887769520), (254, 3387465056), (255, 424875216),
    (258, 4937869300), (259, 359528820), (260, 2962589840), (261, 2233056840), (263, 9401209720), (264, 3427593120),
    (265, 14303950640), (267, 3953478200), (268, 16314358480), (269, 1270209080), (271, 31928603840), (272, 2540418160),
    (273, 35739231080), (274, 20725461688), (279, 1264588080), (285, 7676450565), (286, 2567932640), (287, 2567932640),
    (288, 2567932640), (289, 2567932640), (298, 7425360880), (299, 4428212040), (300, 11853572920), (301, 1005203920),
    (302, 4428212040), (303, 11853572920), (307, 11853572920), (309, 2962589840), (310, 4428212040), (311, 1005203920),
    (312, 7390801880), (313, 2417804200), (315, 5380394040), (316, 2010407840), (319, 7390801880), (320, 4462771040),
    (322, 3423008120), (324, 6420156960), (325, 1957385920), (327, 4428212040), (328, 9435768720), (329, 2962589840),
    (331, 1005203920), (332, 2847020400), (343, 12280803640), (344, 8327311160), (345, 20608114800), (346, 8327311160),
    (347, 20608114800), (349, 20608114800), (361, 219559537120), (362, 112750808800), (363, 5942080480), (365, 144679412640),
    (366, 37870684320), (367, 69799288160), (369, 239882882400), (370, 124182690520), (371, 8482498640), (373, 159921921600),
    (374, 44221729720), (375, 79960960800), (377, 294399644512), (378, 173847355880), (379, 53295067248), (381, 212319714704),
    (382, 91767426072), (383, 130239784896), (384, 53240691408), (385, 89273541280), (386, 56699217680), (387, 24124894080),
    (388, 12062447040), (389, 52678402000), (390, 20104078400), (391, 16083262720), (393, 107049080320), (394, 65586987200),
    (395, 24124894080), (396, 12062447040), (397, 65586987200), (398, 24124894080), (399, 24124894080), (400, 12062447040),
    (401, 137754882580), (402, 88616338895), (403, 39477795210), (404, 19738897605), (405, 82036706360), (406, 32898162675),
    (407, 26318530140), (409, 72623733280), (410, 38713010840), (411, 4802288400), (412, 504262080), (413, 36311866640),
    (414, 2401144200), (417, 96663829360), (418, 60643306360), (419, 24622783360), (420, 12311391680), (421, 48331914680),
    (422, 12311391680), (424, 3580845800), (425, 37433737320), (426, 48331914680), (427, 27583387720), (428, 74345055120),
    (429, 76885473280), (430, 74345055120), (431, 106185522520), (432, 15106749000)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node9_checked : check (⟨[(250, 1)], 0⟩ :: ⟨[(240, 1)], 0⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(224, 1)], 30⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(225, -1)], -12⟩ :: rows) node9 = true :=
  by decide +kernel

private def node10 : Refutation 313 :=
  (.combination [
    (0, 5619336), (1, 1132122), (2, 331464), (4, 873834), (5, 787824), (7, 1307772),
    (8, 647376), (9, 39932), (11, 28670), (13, 32578), (16, 21498), (17, 90100),
    (18, 130032), (19, 21498), (20, 61430), (21, 136098), (23, 50168), (24, 90100),
    (25, 136098), (27, 18434), (29, 21498), (30, 136098), (33, 82746), (34, 122678),
    (36, 136098), (37, 136098), (38, 121954), (40, 82022), (42, 93284), (44, 53352),
    (46, 82022), (49, 121954), (51, 28670), (52, 68602), (55, 39932), (59, 40172),
    (60, 11262), (62, 28670), (65, 126182), (69, 39932), (70, 93102), (72, 36024),
    (73, 61248), (75, 54880), (76, 140890), (77, 87458), (78, 47526), (81, 144798),
    (82, 104866), (85, 100456), (86, 60524), (89, 1407393), (90, 524529), (93, 51798),
    (94, 199950), (95, 51798), (96, 51798), (97, 51798), (98, 51798), (100, 103596),
    (102, 251748), (105, 226641), (106, 226641), (109, 226641), (110, 226641), (113, 226641),
    (114, 226641), (117, 174843), (118, 174843), (120, 174843), (121, 174843), (122, 174843),
    (124, 174843), (126, 174843), (129, 174843), (130, 174843), (134, 26691), (140, 121461),
    (141, 26691), (144, 26691), (146, 173259), (147, 26691), (150, 26691), (152, 173259),
    (153, 26691), (156, 26691), (158, 173259), (159, 25107), (160, 25107), (162, 76905),
    (163, 225057), (164, 25107), (165, 25107), (167, 103596), (168, 399900), (169, 25107),
    (170, 25107), (172, 103596), (173, 399900), (174, 4635), (175, 25107), (176, 83124),
    (177, 379428), (179, 6047514), (180, 1037472), (181, 420155), (182, 678084), (183, 711870),
    (184, 1015410), (185, 7089912), (186, 873834), (187, 1132122), (189, 9199227), (190, 1108440),
    (191, 1452738), (192, 160308), (193, 14417988), (194, 1793430), (195, 1931922), (197, 484602),
    (198, 9883944), (199, 1027668), (200, 1087566), (201, 348102), (202, 10218111), (203, 981076),
    (204, 1126984), (205, 367811), (206, 13732914), (207, 1547364), (208, 1487466), (209, 527580),
    (210, 13501392), (211, 1243824), (212, 1332072), (213, 599850), (216, 180017), (218, 14848770),
    (219, 1609140), (220, 1772916), (221, 558906), (222, 606), (223, 101), (224, 3907224),
    (225, 651204), (227, 264744), (229, 44124), (239, 11611), (240, 399900), (241, 239592),
    (244, 188339), (245, 180241), (254, 79864), (258, 79864), (260, 14708), (264, 128224),
    (265, 4148), (267, 36860), (268, 88062), (269, 187467), (271, 273606), (273, 172149),
    (274, 417612), (276, 95176), (277, 97272), (280, 66186), (281, 20472), (286, 236088),
    (287, 82080), (288, 168090), (289, 14082), (290, 162228), (293, 26691), (294, 137204),
    (295, 79864), (296, 137204), (297, 79864), (298, 14708), (299, 273302), (300, 150806),
    (301, 95926), (302, 215962), (303, 150806), (304, 9916), (305, 57340), (307, 70942),
    (308, 42996), (309, 122860), (310, 137204), (312, 122860), (313, 79864), (315, 122860),
    (316, 57340), (319, 42996), (321, 108152), (322, 177376), (323, 26934), (324, 54880),
    (325, 26934), (326, 112944), (327, 206046), (328, 140890), (329, 112944), (330, 24260),
    (331, 52930), (332, 27946), (335, 51798), (338, 51798), (344, 174843), (345, 123045),
    (346, 174843), (347, 123045), (349, 123045), (351, 26691), (353, 26691), (359, 20472),
    (360, 20472), (361, 2621502), (362, 1762986), (363, 904470), (364, 866772), (365, 1747668),
    (366, 889152), (367, 873834), (369, 2684088), (370, 1563807), (371, 443526), (373, 1735956),
    (374, 615675), (375, 787824), (377, 6934128), (378, 5419818), (379, 3905508), (380, 3644034),
    (381, 5140698), (382, 3626388), (383, 3347268), (384, 1553838), (385, 1690596), (386, 1046308),
    (387, 402020), (388, 391362), (389, 1011030), (390, 366742), (391, 331464), (393, 1717438),
    (394, 1055537), (395, 393636), (396, 391362), (397, 1104173), (398, 442272), (399, 490908),
    (400, 245454), (401, 2784384), (402, 1824498), (403, 864612), (404, 432306), (405, 1764600),
    (406, 804714), (407, 744816), (408, 252612), (409, 1332072), (410, 666036), (412, 132372),
    (413, 688098), (414, 22062), (415, 44124), (417, 3083124), (418, 1869114), (419, 655104),
    (421, 2032890), (422, 818880), (423, 982656), (424, 491328), (425, 370446), (426, 722483),
    (427, 214527), (428, 617498), (429, 703407), (430, 1148805), (431, 916512), (432, 265704)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node10_checked : check (⟨[(250, -1)], -1⟩ :: ⟨[(240, 1)], 0⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(224, 1)], 30⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(225, -1)], -12⟩ :: rows) node10 = true :=
  by decide +kernel

private def node8 : Refutation 313 :=
  .split 250 0 node9 node10

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node8_checked : check (⟨[(240, 1)], 0⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(224, 1)], 30⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(225, -1)], -12⟩ :: rows) node8 = true :=
  Bool.and_eq_true_iff.mpr ⟨node9_checked, node10_checked⟩

private def node11 : Refutation 313 :=
  (.combination [
    (0, 126128547), (1, 4006236), (3, 1722924), (6, 37057860), (7, 22378140), (8, 765180),
    (9, 765180), (11, 765180), (13, 2526240), (14, 16320), (16, 2064030), (17, 2829210),
    (18, 2064030), (19, 2829210), (20, 32130), (21, 1315170), (22, 2064030), (23, 2829210),
    (24, 32130), (25, 1315170), (27, 2064030), (28, 2829210), (29, 286650), (30, 5045130),
    (31, 1227390), (34, 462210), (35, 32130), (36, 32130), (37, 1259520), (39, 494340),
    (40, 254520), (41, 1259520), (43, 494340), (44, 254520), (45, 1259520), (48, 748860),
    (50, 1315170), (51, 2080350), (52, 1315170), (53, 1315170), (55, 765180), (57, 3729960),
    (61, 765180), (63, 3729960), (68, 2964780), (70, 478530), (73, 1211070), (74, 286650),
    (75, 286650), (76, 765180), (78, 1211070), (79, 1243200), (80, 765180), (82, 1243200),
    (83, 1211070), (84, 765180), (85, 1243200), (88, 39368016), (89, 20036430), (90, 138138),
    (91, 297024), (92, 2218308), (93, 329028), (94, 138138), (95, 276276), (98, 2653470),
    (101, 467166), (103, 138138), (104, 2654478), (105, 2356446), (107, 138138), (108, 2372259),
    (109, 1783146), (111, 138138), (112, 2218308), (113, 2218308), (114, 435162), (115, 297024),
    (118, 1506870), (119, 3756), (121, 436170), (122, 2080170), (124, 297024), (125, 153951),
    (126, 594048), (127, 2377194), (128, 138138), (131, 298032), (132, 1942032), (133, 138138),
    (136, 1592256), (137, 1315980), (138, 2190060), (140, 1889280), (143, 2027418), (146, 1592256),
    (149, 1454118), (152, 2027418), (155, 1889280), (158, 626052), (160, 109890), (161, 2844360),
    (162, 1252104), (163, 190890), (164, 329028), (165, 3756), (166, 4436616), (167, 956088),
    (168, 487914), (169, 626052), (170, 597804), (171, 4160340), (172, 970893), (173, 52752),
    (174, 190890), (175, 4160340), (177, 381780), (178, 181154340), (179, 30865770), (180, 30865770),
    (181, 30865770), (182, 30865770), (183, 20991510), (184, 421978788), (185, 41090940), (186, 41090940),
    (187, 19684008), (188, 434333403), (189, 41090940), (190, 40244283), (191, 20545470), (192, 432409320),
    (193, 41599980), (194, 41409090), (195, 20418210), (196, 24126030), (197, 352185612), (198, 31801500),
    (199, 36878364), (200, 13897632), (201, 446735412), (202, 40787820), (203, 44144784), (204, 19834416),
    (205, 442259460), (206, 48247740), (207, 45450270), (208, 18528930), (209, 423699750), (210, 42986610),
    (211, 40112100), (212, 18744930), (213, 9567268), (214, 5321810), (215, 11156526), (216, 10007856),
    (217, 424613700), (218, 43083000), (219, 39209760), (220, 18648540), (227, 118491120), (228, 19748520),
    (230, 246780), (233, 41130), (243, 4493160), (253, 254520), (257, 3729960), (259, 1497720),
    (260, 1563390), (261, 1243200), (262, 1960560), (264, 4999084), (265, 1275372), (267, 5231628),
    (269, 574308), (271, 589113), (272, 413910), (274, 276276), (275, 3914144), (276, 2237976),
    (278, 874080), (281, 1641276), (282, 750204), (283, 1328628), (285, 8493642), (286, 8334756),
    (287, 8037732), (288, 8472894), (290, 5271234), (297, 6582840), (298, 32130), (299, 6614970),
    (300, 1243200), (301, 32130), (302, 6614970), (303, 1243200), (306, 6614970), (308, 1497720),
    (309, 1315170), (310, 2526240), (311, 2812890), (312, 1315170), (313, 2526240), (314, 2812890),
    (317, 1283040), (318, 2812890), (319, 5085120), (323, 4056600), (324, 254520), (327, 4056600),
    (328, 254520), (331, 326640), (333, 297024), (334, 573300), (335, 138138), (336, 435162),
    (337, 276276), (338, 435162), (339, 138138), (340, 296016), (341, 281211), (347, 281211),
    (349, 85386), (350, 2186304), (351, 1698390), (352, 1592256), (353, 1401366), (354, 870324),
    (355, 1836528), (358, 870324), (359, 276276), (360, 44536788), (361, 23129856), (362, 1722924),
    (364, 23129856), (365, 1722924), (366, 1722924), (368, 41090940), (369, 21806037), (370, 2521134),
    (371, 5023431), (372, 20545470), (373, 1260567), (376, 43127100), (377, 22136220), (378, 1145340),
    (379, 572670), (380, 21945330), (381, 954450), (382, 763560), (384, 39813972), (385, 20747384),
    (386, 1680796), (387, 8254272), (388, 21910104), (389, 2843516), (390, 4006236), (392, 44144784),
    (393, 22072392), (395, 4475952), (396, 23191380), (397, 1118988), (398, 2237976), (399, 1118988),
    (400, 70627500), (401, 43706160), (402, 16784820), (403, 8392410), (404, 40908690), (405, 13987350),
    (406, 11189880), (408, 45356580), (409, 23989410), (410, 2622240), (412, 22678290), (413, 1311120),
    (415, 756810), (416, 44947800), (417, 24386580), (418, 3825360), (419, 1912680), (420, 22473900),
    (421, 1912680), (423, 2056320), (424, 12610462), (425, 10635432), (426, 10741302), (427, 13513170),
    (428, 12657651), (429, 12938862), (430, 19685748), (431, 11768376)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node11_checked : check (⟨[(240, -1)], -1⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(224, 1)], 30⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(225, -1)], -12⟩ :: rows) node11 = true :=
  by decide +kernel

private def node7 : Refutation 313 :=
  .split 240 0 node8 node11

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node7_checked : check (⟨[(265, 1)], 0⟩ :: ⟨[(224, 1)], 30⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(225, -1)], -12⟩ :: rows) node7 = true :=
  Bool.and_eq_true_iff.mpr ⟨node8_checked, node11_checked⟩

private def node12 : Refutation 313 :=
  (.combination [
    (0, 982995), (1, 14500), (2, 20580), (3, 20580), (5, 86810), (6, 47270),
    (7, 2880), (8, 2880), (10, 2880), (12, 5150), (13, 2880), (15, 5150),
    (16, 8030), (17, 5150), (18, 8030), (19, 2450), (21, 5150), (22, 8030),
    (23, 2450), (24, 2450), (26, 5150), (27, 8030), (28, 2450), (29, 5150),
    (30, 2880), (34, 2450), (35, 2450), (36, 5330), (38, 2450), (40, 5330),
    (42, 2450), (44, 5330), (47, 2450), (49, 5150), (50, 8030), (52, 2450),
    (54, 8030), (59, 2700), (60, 5580), (62, 2700), (65, 2700), (66, 2880),
    (69, 2880), (73, 2450), (74, 2450), (75, 5330), (76, 2450), (79, 5330),
    (80, 2450), (83, 5330), (84, 2450), (87, 102800), (88, 38590), (91, 9200),
    (92, 1260), (97, 3040), (98, 6160), (100, 1260), (103, 9200), (104, 9200),
    (107, 9200), (108, 9200), (111, 9200), (112, 9200), (117, 9200), (121, 9200),
    (126, 9200), (131, 9200), (132, 1260), (135, 6680), (136, 6680), (137, 6680),
    (139, 7940), (142, 7940), (145, 7940), (148, 7940), (151, 7940), (154, 7940),
    (157, 1260), (158, 1260), (160, 10460), (161, 2520), (162, 1260), (163, 1260),
    (165, 18400), (166, 2520), (167, 1260), (168, 1260), (170, 18400), (171, 2520),
    (172, 1260), (173, 1260), (174, 18400), (176, 2520), (177, 434630), (178, 71360),
    (179, 71360), (180, 71360), (181, 71360), (182, 4900), (183, 997080), (184, 102800),
    (185, 102800), (186, 41110), (187, 102900), (188, 20580), (189, 20580), (191, 989922),
    (192, 103448), (193, 102800), (194, 41110), (195, 71360), (196, 1060275), (197, 128645),
    (198, 126620), (199, 33170), (200, 1103460), (201, 81410), (202, 126620), (203, 33170),
    (204, 1102110), (205, 86810), (206, 126620), (207, 33170), (208, 931140), (209, 92930),
    (210, 96500), (211, 41110), (212, 42370), (216, 979230), (217, 102800), (218, 99020),
    (219, 39920), (224, 14280), (226, 20580), (227, 5810), (228, 338220), (232, 56370),
    (235, 420), (236, 70), (240, 1260), (241, 41110), (252, 216), (253, 216),
    (254, 13945), (255, 19095), (256, 2700), (261, 2450), (264, 280), (265, 4900),
    (266, 5600), (267, 3710), (269, 3430), (272, 828), (275, 30140), (276, 27890),
    (284, 23570), (285, 23570), (286, 23570), (287, 23570), (289, 21050), (291, 1260),
    (296, 16060), (297, 2450), (298, 18510), (300, 2450), (301, 18510), (305, 18510),
    (308, 5150), (309, 2700), (310, 5150), (311, 2450), (313, 2450), (315, 2450),
    (317, 2450), (318, 16060), (320, 2450), (322, 18510), (325, 2450), (326, 16060),
    (330, 13360), (349, 7940), (350, 6680), (351, 7940), (352, 6680), (354, 6680),
    (359, 143960), (360, 85700), (361, 27440), (362, 20580), (363, 82270), (364, 24010),
    (365, 20580), (367, 61740), (368, 41160), (369, 20580), (371, 41160), (372, 20580),
    (373, 20580), (375, 159572), (376, 98710), (377, 37848), (378, 20580), (379, 97234),
    (380, 36372), (381, 34896), (382, 13668), (383, 307460), (384, 214010), (385, 120560),
    (386, 60280), (387, 211985), (388, 118535), (389, 116510), (390, 54205), (391, 126620),
    (392, 63310), (394, 60280), (395, 78380), (396, 15070), (397, 30140), (398, 15070),
    (399, 140120), (400, 74560), (401, 9000), (402, 60280), (403, 86480), (404, 20920),
    (405, 32840), (406, 12370), (407, 125060), (408, 69670), (409, 14280), (411, 73240),
    (412, 17850), (413, 21420), (414, 10710), (415, 156560), (416, 97460), (417, 38360),
    (418, 19180), (419, 96130), (420, 37030), (421, 35700), (422, 22540), (423, 60430),
    (424, 18060), (425, 34480), (426, 49840), (427, 49840), (428, 49840), (429, 13160),
    (430, 55260)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node12_checked : check (⟨[(265, -1)], -1⟩ :: ⟨[(224, 1)], 30⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(225, -1)], -12⟩ :: rows) node12 = true :=
  by decide +kernel

private def node6 : Refutation 313 :=
  .split 265 0 node7 node12

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node6_checked : check (⟨[(224, 1)], 30⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(225, -1)], -12⟩ :: rows) node6 = true :=
  Bool.and_eq_true_iff.mpr ⟨node7_checked, node12_checked⟩

private def node13 : Refutation 313 :=
  (.combination [
    (0, 106239020), (1, 113875434), (2, 113875434), (4, 289189800), (5, 188300728), (6, 12668496),
    (7, 3987586), (9, 3987586), (11, 4693324), (13, 4693324), (14, 22055144), (15, 34723640),
    (16, 13374234), (17, 26042730), (18, 25477892), (19, 6499902), (20, 13374234), (21, 26042730),
    (22, 25477892), (23, 6499902), (25, 4693324), (26, 17361820), (27, 25477892), (28, 6499902),
    (30, 4693324), (31, 17361820), (33, 25477892), (34, 25477892), (35, 29465478), (37, 16796982),
    (39, 29465478), (41, 16796982), (43, 20784568), (46, 25477892), (48, 4693324), (49, 17361820),
    (50, 6499902), (51, 6499902), (52, 10487488), (53, 2181008), (56, 1616170), (57, 10487488),
    (59, 2181008), (62, 1616170), (63, 20784568), (66, 6499902), (72, 20784568), (73, 20784568),
    (74, 29465478), (75, 16796982), (78, 29465478), (79, 16796982), (82, 20784568), (83, 25477892),
    (86, 308102544), (87, 141667776), (90, 10397488), (91, 28455120), (92, 24271880), (93, 24271880),
    (94, 24271880), (95, 24271880), (97, 34669368), (99, 52727000), (102, 32638360), (103, 32638360),
    (106, 32638360), (107, 32638360), (110, 32638360), (111, 32638360), (114, 22240872), (115, 22240872),
    (117, 28455120), (118, 22240872), (119, 22240872), (121, 22240872), (123, 22240872), (126, 22240872),
    (127, 22240872), (131, 4183240), (136, 6214248), (138, 4183240), (141, 4183240), (143, 24271880),
    (144, 4183240), (147, 4183240), (149, 24271880), (150, 4183240), (153, 4183240), (155, 24271880),
    (156, 6214248), (159, 16611736), (160, 34669368), (161, 6214248), (162, 6214248), (163, 6214248),
    (164, 20794976), (165, 56910240), (166, 6214248), (167, 6214248), (168, 6214248), (169, 20794976),
    (170, 56910240), (171, 6214248), (172, 6214248), (173, 20794976), (175, 56910240), (176, 1388163568),
    (177, 223024368), (178, 249067098), (179, 249067098), (180, 240386188), (181, 240386188), (182, 3489826203),
    (183, 377586234), (184, 374825160), (185, 131855400), (186, 3489826203), (187, 377586234), (188, 374825160),
    (189, 131855400), (190, 3472687680), (191, 411863280), (192, 374825160), (193, 131855400), (194, 240386188),
    (195, 3273130872), (196, 320652264), (197, 320652264), (198, 149913032), (199, 3273130872), (200, 320652264),
    (201, 320652264), (202, 149913032), (203, 3626464808), (204, 351543504), (205, 371847472), (206, 149913032),
    (207, 3235931712), (208, 327195288), (209, 308102544), (210, 144594900), (211, 160310520), (213, 160310520),
    (215, 3293722644), (216, 403628964), (217, 289459800), (218, 111867052), (234, 113930388), (235, 18988398),
    (243, 17361820), (244, 17361820), (245, 34723640), (246, 34723640), (251, 20106592), (252, 2744772),
    (256, 1616170), (257, 12668496), (258, 9501372), (259, 17361820), (260, 48443468), (261, 31347113),
    (262, 57930524), (263, 39871643), (264, 12358715), (265, 57930524), (266, 39871643), (268, 17138523),
    (270, 17138523), (275, 22155552), (276, 6214248), (282, 51195208), (283, 8540952), (284, 58855562),
    (285, 58855562), (286, 74446532), (287, 29379676), (288, 29379676), (290, 4183240), (291, 17361820),
    (292, 17361820), (296, 42839712), (297, 60201532), (298, 17361820), (299, 42839712), (300, 60201532),
    (301, 17361820), (304, 42839712), (307, 23861722), (309, 41223542), (310, 23861722), (312, 41223542),
    (313, 18977990), (314, 18977990), (316, 42839712), (317, 22055144), (318, 22055144), (319, 25477892),
    (321, 36339810), (322, 17361820), (324, 25477892), (325, 36339810), (326, 17361820), (329, 18977990),
    (332, 24271880), (335, 24271880), (340, 13874392), (341, 22240872), (342, 11843384), (343, 22240872),
    (344, 11843384), (346, 11843384), (348, 4183240), (350, 4183240), (358, 605337102), (359, 379505865),
    (360, 153674628), (361, 111114360), (362, 359606268), (363, 133775031), (364, 113875434), (366, 605337102),
    (367, 379505865), (368, 153674628), (369, 111114360), (370, 359606268), (371, 133775031), (372, 113875434),
    (374, 708168240), (375, 465198480), (376, 222228720), (377, 111114360), (378, 428160360), (379, 185190600),
    (380, 148152480), (382, 383130864), (383, 212391632), (384, 41652400), (385, 20826200), (386, 212391632),
    (387, 41652400), (388, 41652400), (389, 20826200), (390, 383130864), (391, 212391632), (392, 41652400),
    (393, 20826200), (394, 212391632), (395, 41652400), (396, 41652400), (397, 20826200), (398, 454978384),
    (399, 255199496), (400, 55420608), (401, 72021408), (402, 253347912), (403, 53569024), (404, 51717440),
    (406, 346198032), (407, 182690388), (408, 19182744), (409, 270000), (410, 173099016), (411, 9591372),
    (414, 486636888), (415, 309044140), (416, 131451392), (417, 65725696), (418, 243318444), (419, 65725696),
    (421, 13879012), (422, 217275714), (423, 217275714), (424, 12262536), (425, 124312166), (426, 124312166),
    (427, 132993076), (428, 140653220), (429, 86480324)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node13_checked : check (⟨[(224, -1)], -31⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(225, -1)], -12⟩ :: rows) node13 = true :=
  by decide +kernel

private def node5 : Refutation 313 :=
  .split 224 30 node6 node13

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node5_checked : check (⟨[(235, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(225, -1)], -12⟩ :: rows) node5 = true :=
  Bool.and_eq_true_iff.mpr ⟨node6_checked, node13_checked⟩

private def node14 : Refutation 313 :=
  (.combination [
    (0, 7507998), (1, 136512), (2, 116818), (3, 803520), (4, 438564), (5, 9620),
    (6, 6584), (8, 6584), (9, 5572), (12, 60064), (13, 60064), (14, 69684),
    (15, 57028), (16, 66648), (19, 57028), (20, 66648), (21, 52980), (24, 53992),
    (25, 63612), (26, 52980), (29, 56016), (30, 65636), (33, 52980), (35, 62600),
    (39, 9620), (43, 3036), (44, 6584), (46, 9620), (51, 12656), (53, 3036),
    (55, 6468), (56, 12656), (59, 3036), (61, 6468), (62, 16088), (65, 6072),
    (67, 13668), (70, 4048), (71, 6468), (72, 6468), (73, 23172), (74, 13552),
    (77, 23172), (78, 13552), (81, 20136), (82, 10516), (85, 844524), (86, 410844),
    (89, 6402), (90, 77340), (96, 6402), (97, 57177), (98, 19008), (101, 83742),
    (102, 76185), (105, 83742), (106, 76185), (109, 83742), (110, 76185), (111, 6402),
    (113, 70938), (114, 70938), (116, 70938), (117, 77340), (118, 77340), (120, 77340),
    (122, 77340), (125, 77340), (126, 77340), (131, 1155), (132, 1155), (135, 7557),
    (136, 78495), (138, 1155), (139, 1155), (141, 7557), (142, 78495), (144, 1155),
    (145, 1155), (147, 7557), (148, 78495), (150, 1155), (151, 1155), (153, 7557),
    (154, 78495), (158, 5247), (159, 77340), (163, 5247), (164, 154680), (168, 5247),
    (169, 154680), (172, 5247), (173, 1188), (174, 153492), (175, 3733028), (176, 623328),
    (177, 632436), (178, 632436), (179, 629400), (180, 635472), (181, 9468126), (182, 1083870),
    (183, 1076544), (184, 333504), (185, 9802080), (186, 803520), (187, 1076544), (188, 333504),
    (189, 9723132), (190, 812628), (191, 1076544), (192, 332316), (193, 69036), (194, 8874828),
    (195, 841488), (196, 848616), (197, 419556), (198, 1114740), (199, 102432), (200, 109560),
    (201, 50028), (202, 8870868), (203, 851784), (204, 848616), (205, 419556), (206, 8764740),
    (207, 844524), (208, 844524), (209, 410844), (210, 410844), (212, 41316), (214, 8790084),
    (215, 863928), (216, 845712), (217, 407016), (228, 2571192), (230, 428532), (233, 49896),
    (234, 8316), (241, 369528), (242, 6072), (243, 6072), (245, 24288), (246, 93450),
    (247, 146430), (250, 6072), (255, 396), (259, 3828), (261, 5148), (263, 15576),
    (264, 5148), (265, 35112), (269, 204768), (270, 178980), (272, 4752), (273, 4752),
    (282, 133989), (283, 143097), (284, 143097), (285, 140061), (286, 140886), (288, 6402),
    (290, 6072), (291, 6072), (294, 8096), (295, 59052), (296, 61076), (297, 46512),
    (298, 59052), (299, 61076), (300, 46512), (302, 52980), (303, 55004), (304, 46512),
    (305, 115080), (306, 6072), (308, 139368), (309, 6072), (311, 139368), (312, 6468),
    (313, 6468), (315, 139764), (316, 8096), (317, 139368), (318, 12540), (319, 6072),
    (320, 14564), (321, 145836), (322, 6072), (323, 12540), (324, 14564), (325, 92856),
    (328, 8492), (329, 86784), (340, 77340), (341, 70938), (342, 77340), (343, 70938),
    (345, 70938), (357, 2305152), (358, 1562112), (359, 819072), (360, 409536), (361, 1554786),
    (362, 811746), (363, 804420), (364, 387558), (365, 1076544), (366, 538272), (368, 409536),
    (369, 606528), (370, 68256), (371, 136512), (373, 1238400), (374, 673152), (375, 107904),
    (376, 411912), (377, 758088), (378, 192840), (379, 277776), (380, 129780), (381, 848616),
    (382, 424308), (384, 9504), (385, 426684), (386, 2376), (387, 4752), (388, 2376),
    (389, 109560), (390, 54780), (392, 9504), (393, 57156), (394, 2376), (395, 4752),
    (396, 2376), (397, 877128), (398, 448068), (399, 19008), (400, 9504), (401, 444900),
    (402, 15840), (403, 12672), (405, 913032), (406, 479352), (407, 45672), (408, 22836),
    (409, 479352), (410, 45672), (411, 45672), (412, 22836), (413, 940752), (414, 502056),
    (415, 63360), (416, 31680), (417, 487668), (418, 48972), (419, 34584), (421, 462192),
    (422, 92664), (423, 278373), (424, 372015), (425, 372015), (426, 375051), (427, 441072),
    (428, 40524)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node14_checked : check (⟨[(235, -1)], -1⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(225, -1)], -12⟩ :: rows) node14 = true :=
  by decide +kernel

private def node4 : Refutation 313 :=
  .split 235 0 node5 node14

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node4_checked : check (⟨[(245, 1)], 0⟩ :: ⟨[(225, -1)], -12⟩ :: rows) node4 = true :=
  Bool.and_eq_true_iff.mpr ⟨node5_checked, node14_checked⟩

private def node15 : Refutation 313 :=
  (.combination [
    (0, 135441), (1, 2000), (2, 13716), (3, 7935), (4, 379), (5, 310),
    (7, 310), (8, 287), (11, 866), (12, 866), (13, 1245), (14, 797),
    (15, 1176), (16, 705), (18, 797), (19, 1176), (23, 728), (24, 1107),
    (25, 705), (28, 774), (29, 1153), (31, 705), (34, 379), (38, 1084),
    (42, 69), (43, 310), (45, 379), (50, 448), (52, 69), (54, 147),
    (55, 448), (58, 69), (60, 147), (61, 526), (64, 138), (66, 471),
    (69, 92), (70, 147), (71, 147), (72, 687), (73, 308), (76, 687),
    (77, 308), (80, 618), (81, 239), (84, 15156), (85, 7305), (88, 132),
    (89, 1374), (95, 132), (96, 909), (97, 432), (100, 1506), (101, 1341),
    (104, 1506), (105, 1341), (108, 1506), (109, 1341), (110, 132), (112, 1242),
    (113, 1242), (115, 1242), (116, 1374), (117, 1374), (119, 1374), (121, 1374),
    (124, 1374), (125, 1374), (130, 33), (131, 33), (134, 165), (135, 1407),
    (137, 33), (138, 33), (140, 165), (141, 1407), (143, 33), (144, 33),
    (146, 165), (147, 1407), (149, 33), (150, 33), (152, 165), (153, 1407),
    (157, 99), (158, 1374), (162, 99), (163, 2748), (167, 99), (168, 2748),
    (171, 99), (173, 2748), (174, 66889), (175, 11118), (176, 11325), (177, 11325),
    (178, 11256), (179, 11394), (180, 174609), (181, 13716), (182, 19278), (183, 5931),
    (184, 169254), (185, 19485), (186, 19278), (187, 5931), (188, 174609), (189, 13923),
    (190, 19278), (191, 5931), (192, 1569), (193, 25335), (194, 2328), (195, 2490),
    (196, 1137), (197, 159021), (198, 15060), (199, 15222), (200, 7503), (201, 158931),
    (202, 15294), (203, 15222), (204, 7503), (205, 156708), (206, 15129), (207, 15156),
    (208, 7305), (209, 939), (211, 7305), (213, 157095), (214, 15570), (215, 15156),
    (216, 7218), (228, 1134), (229, 189), (231, 46404), (233, 7734), (239, 6366),
    (241, 138), (242, 138), (244, 552), (247, 1923), (248, 2628), (249, 138),
    (254, 9), (258, 87), (259, 336), (260, 117), (261, 843), (263, 117),
    (266, 3708), (269, 3639), (271, 108), (272, 108), (275, 18), (281, 2406),
    (282, 2613), (283, 2613), (284, 2544), (285, 2583), (287, 132), (289, 138),
    (290, 138), (293, 184), (294, 843), (295, 889), (296, 558), (297, 843),
    (298, 889), (299, 558), (300, 705), (302, 751), (303, 558), (304, 1938),
    (305, 138), (307, 2490), (308, 138), (310, 2490), (311, 147), (312, 147),
    (314, 2499), (315, 184), (316, 2490), (317, 285), (318, 138), (319, 331),
    (320, 1932), (321, 138), (322, 285), (323, 331), (324, 2637), (327, 193),
    (328, 1794), (339, 1374), (340, 1242), (341, 1374), (342, 1242), (344, 1242),
    (356, 19278), (357, 9639), (359, 7416), (360, 11493), (361, 1854), (362, 3708),
    (363, 1854), (364, 41526), (365, 28179), (366, 14832), (367, 7416), (368, 27972),
    (369, 14625), (370, 14418), (371, 6795), (372, 19692), (373, 9984), (374, 276),
    (375, 7416), (376, 11700), (377, 1992), (378, 3708), (379, 1647), (380, 2490),
    (381, 1245), (383, 216), (384, 1299), (385, 54), (386, 108), (387, 54),
    (388, 15222), (389, 7611), (391, 216), (392, 7665), (393, 54), (394, 108),
    (395, 54), (396, 15870), (397, 8151), (398, 432), (399, 216), (400, 8079),
    (401, 360), (402, 288), (404, 16686), (405, 8853), (406, 1020), (407, 546),
    (408, 8862), (409, 1029), (410, 1038), (411, 519), (412, 17316), (413, 9378),
    (414, 1440), (415, 720), (416, 9051), (417, 1113), (418, 786), (420, 2106),
    (421, 8472), (422, 4947), (423, 6678), (424, 6678), (425, 6747), (426, 7884),
    (427, 921)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node15_checked : check (⟨[(245, -1)], -1⟩ :: ⟨[(225, -1)], -12⟩ :: rows) node15 = true :=
  by decide +kernel

private def node3 : Refutation 313 :=
  .split 245 0 node4 node15

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node3_checked : check (⟨[(225, -1)], -12⟩ :: rows) node3 = true :=
  Bool.and_eq_true_iff.mpr ⟨node4_checked, node15_checked⟩

private def certificate : Refutation 313 :=
  .split 225 11 node2 node3

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem checked : check (rows) certificate = true :=
  Bool.and_eq_true_iff.mpr ⟨node2_checked, node3_checked⟩

private theorem no_profile (x : Fin 313 → ℤ) (h : ∀ r ∈ rows, lhs x r ≤ r.rhs) : False :=
  false_of_checked x rows certificate checked h

open D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
open Q9DisconnectedRowCatalogue

def layout : Bool → Finset Q9MonochromaticProfiles.Mask
  | false => {0, 1, 2, 3, 4, 8}
  | true => {13, 14}

private def exposures : List (Bool × Q9MonochromaticProfiles.Mask) := [(false, 1), (false, 2), (false, 3), (false, 4), (false, 8), (true, 13), (true, 14)]

private def columns : Vector Q9ProfileRows.Variable 313 :=
  ⟨profileColumns layout exposures, by decide +kernel⟩

private def specs : List Spec := [
  .chosenSum false true,
  .oppositeSum false true,
  .freeSum false true,
  .edgeSum false 0 true,
  .edgeSum false 0 false,
  .edgeSum false 1 true,
  .edgeSum false 2 true,
  .edgeSum false 2 false,
  .edgeSum false 3 true,
  .edgeSum false 3 false,
  .chosenDegree false 0 false,
  .oppositeDegree false 0 true,
  .chosenDegree false 1 false,
  .oppositeDegree false 1 true,
  .edgeTarget false 1 2,
  .edgeTarget false 1 3,
  .chosenDegree false 2 false,
  .oppositeDegree false 2 true,
  .edgeTarget false 2 2,
  .edgeTarget false 2 3,
  .chosenDegree false 3 true,
  .chosenDegree false 3 false,
  .oppositeDegree false 3 true,
  .edgeTarget false 3 2,
  .edgeTarget false 3 3,
  .chosenDegree false 4 true,
  .chosenDegree false 4 false,
  .oppositeDegree false 4 true,
  .oppositeDegree false 4 false,
  .edgeTarget false 4 0,
  .edgeTarget false 4 1,
  .chosenDegree false 5 true,
  .oppositeDegree false 5 true,
  .oppositeDegree false 5 false,
  .edgeSource false 5 1,
  .chosenDegree false 6 true,
  .oppositeDegree false 6 true,
  .oppositeDegree false 6 false,
  .edgeSource false 6 0,
  .chosenDegree false 7 true,
  .chosenDegree false 7 false,
  .oppositeDegree false 7 true,
  .oppositeDegree false 7 false,
  .chosenDegree false 8 true,
  .chosenDegree false 8 false,
  .oppositeDegree false 8 true,
  .edgeTarget false 8 0,
  .edgeTarget false 8 1,
  .chosenDegree false 9 true,
  .oppositeDegree false 9 true,
  .oppositeDegree false 9 false,
  .edgeSource false 9 1,
  .edgeTarget false 9 2,
  .chosenDegree false 10 true,
  .chosenDegree false 10 false,
  .oppositeDegree false 10 true,
  .oppositeDegree false 10 false,
  .edgeSource false 10 0,
  .edgeTarget false 10 2,
  .chosenDegree false 11 true,
  .chosenDegree false 11 false,
  .oppositeDegree false 11 true,
  .oppositeDegree false 11 false,
  .edgeTarget false 11 2,
  .chosenDegree false 12 true,
  .chosenDegree false 12 false,
  .oppositeDegree false 12 true,
  .oppositeDegree false 12 false,
  .edgeTarget false 12 0,
  .edgeTarget false 12 1,
  .chosenDegree false 13 true,
  .oppositeDegree false 13 false,
  .edgeSource false 13 0,
  .edgeSource false 13 1,
  .chosenDegree false 14 true,
  .oppositeDegree false 14 false,
  .edgeSource false 14 0,
  .edgeSource false 14 1,
  .chosenDegree false 15 true,
  .oppositeDegree false 15 false,
  .edgeTarget false 15 0,
  .edgeTarget false 15 1,
  .chosenSum true true,
  .oppositeSum true true,
  .freeSum true true,
  .edgeSum true 0 false,
  .edgeSum true 2 true,
  .edgeSum true 3 true,
  .chosenDegree true 0 false,
  .oppositeDegree true 0 true,
  .edgeTarget true 0 0,
  .edgeTarget true 0 1,
  .edgeSource true 0 2,
  .edgeTarget true 0 2,
  .edgeSource true 0 3,
  .edgeTarget true 0 3,
  .chosenDegree true 1 false,
  .oppositeDegree true 1 true,
  .edgeSource true 1 2,
  .edgeSource true 1 3,
  .chosenDegree true 2 false,
  .oppositeDegree true 2 true,
  .edgeSource true 2 2,
  .edgeSource true 2 3,
  .chosenDegree true 3 false,
  .oppositeDegree true 3 true,
  .edgeSource true 3 2,
  .edgeSource true 3 3,
  .chosenDegree true 4 true,
  .oppositeDegree true 4 false,
  .edgeSource true 4 0,
  .edgeSource true 4 1,
  .edgeTarget true 4 2,
  .edgeSource true 4 3,
  .chosenDegree true 5 true,
  .oppositeDegree true 5 false,
  .edgeTarget true 5 2,
  .chosenDegree true 6 true,
  .chosenDegree true 6 false,
  .oppositeDegree true 6 false,
  .edgeTarget true 6 1,
  .edgeTarget true 6 2,
  .chosenDegree true 7 true,
  .oppositeDegree true 7 false,
  .edgeSource true 7 0,
  .edgeSource true 7 1,
  .edgeTarget true 7 2,
  .chosenDegree true 8 true,
  .chosenDegree true 8 false,
  .oppositeDegree true 8 true,
  .edgeSource true 8 0,
  .edgeSource true 8 1,
  .edgeSource true 8 2,
  .edgeTarget true 8 3,
  .chosenDegree true 9 true,
  .chosenDegree true 9 false,
  .oppositeDegree true 9 true,
  .oppositeDegree true 9 false,
  .edgeSource true 9 2,
  .edgeTarget true 9 3,
  .chosenDegree true 10 true,
  .chosenDegree true 10 false,
  .oppositeDegree true 10 true,
  .oppositeDegree true 10 false,
  .edgeSource true 10 2,
  .edgeTarget true 10 3,
  .chosenDegree true 11 true,
  .chosenDegree true 11 false,
  .oppositeDegree true 11 true,
  .oppositeDegree true 11 false,
  .edgeSource true 11 2,
  .edgeTarget true 11 3,
  .chosenDegree true 12 false,
  .oppositeDegree true 12 true,
  .oppositeDegree true 12 false,
  .edgeTarget true 12 2,
  .edgeTarget true 12 3,
  .chosenDegree true 13 false,
  .oppositeDegree true 13 true,
  .edgeTarget true 13 0,
  .edgeTarget true 13 2,
  .edgeTarget true 13 3,
  .chosenDegree true 14 false,
  .oppositeDegree true 14 true,
  .edgeTarget true 14 1,
  .edgeTarget true 14 2,
  .edgeTarget true 14 3,
  .chosenDegree true 15 false,
  .oppositeDegree true 15 true,
  .edgeTarget true 15 2,
  .edgeSource true 15 3,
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
  .totalCap 8,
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
  .totalCap 13,
  .exposedJoint true 13,
  .totalCap 14,
  .exposedJoint true 14,
  .mixedOneHot 15 false,
  .mixedChosen false 15 false,
  .mixedChosen true 15 false,
  .mixedOpposite 15,
  .exposureLink false 1 2,
  .exposureCap false 1,
  .exposureLink false 3 2,
  .exposureCap false 3,
  .exposureLink false 4 3,
  .exposureLink false 4 0,
  .exposureLink false 4 1,
  .exposureCap false 4,
  .exposureLink true 13 2,
  .exposureLink true 13 0,
  .exposureLink true 13 3,
  .exposureLink true 13 1,
  .exposureCap true 13,
  .exposureLink true 14 1,
  .exposureLink true 14 3,
  .exposureLink true 14 0,
  .exposureCap true 14,
  .midpointJoint 1 13 9 3 2,
  .midpointJoint 1 13 5 2 3,
  .midpointJoint 2 14 6 2 3,
  .midpointJoint 4 14 12 3 1,
  .midpointJoint 4 14 6 1 3,
  .midpointJoint 8 13 9 0 2,
  .midpointJoint 8 14 10 1 2,
  .edgeOverlap false 3 0,
  .edgeOverlap false 3 1,
  .edgeOverlap false 4 2,
  .edgeOverlap false 8 3,
  .mixedFree false 5,
  .mixedFiveOpposite false 5,
  .mixedFree false 6,
  .mixedFiveOpposite false 6,
  .mixedFree false 7,
  .mixedFiveOpposite false 7,
  .mixedFree false 9,
  .mixedFiveOpposite false 9,
  .mixedFree false 11,
  .mixedFiveOpposite false 11,
  .mixedFree false 12,
  .receiver false 12,
  .mixedFree false 15,
  .receiver false 15,
  .crossOpposite true 13 0,
  .crossOpposite true 13 2,
  .crossOpposite true 13 3,
  .crossOpposite true 14 1,
  .crossOpposite true 14 2,
  .crossOpposite true 14 3,
  .mixedFree true 5,
  .receiver true 5,
  .mixedFree true 6,
  .receiver true 6,
  .receiver true 7,
  .mixedFree true 9,
  .receiver true 9,
  .receiver true 10,
  .receiver true 11,
  .mixedFree true 12,
  .receiver true 12,
  .mixedFiveOpposite true 15,
  .exposedForeign true 13 0,
  .exposedForeign true 14 0,
  .chosenLowerMixed true 7,
  .chosenLowerMixed true 11,
  .nonneg (.opposite true 0),
  .nonneg (.opposite true 1),
  .nonneg (.opposite true 2),
  .nonneg (.opposite true 3),
  .nonneg (.opposite true 4),
  .nonneg (.opposite true 8),
  .nonneg (.free true 4),
  .nonneg (.free true 8),
  .nonneg (.edge false 1 0),
  .nonneg (.edge false 2 1),
  .nonneg (.edge false 3 0),
  .nonneg (.edge false 3 1),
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
  .nonneg (.edge false 9 0),
  .nonneg (.edge false 9 2),
  .nonneg (.edge false 9 3),
  .nonneg (.edge false 10 1),
  .nonneg (.edge false 10 2),
  .nonneg (.edge false 10 3),
  .nonneg (.edge false 11 0),
  .nonneg (.edge false 11 1),
  .nonneg (.edge false 11 2),
  .nonneg (.edge false 11 3),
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
  .nonneg (.edge false 15 0),
  .nonneg (.edge false 15 1),
  .nonneg (.edge false 15 2),
  .nonneg (.edge false 15 3),
  .nonneg (.edge true 0 0),
  .nonneg (.edge true 1 0),
  .nonneg (.edge true 1 1),
  .nonneg (.edge true 2 0),
  .nonneg (.edge true 2 1),
  .nonneg (.edge true 3 0),
  .nonneg (.edge true 3 1),
  .nonneg (.edge true 4 0),
  .nonneg (.edge true 4 1),
  .nonneg (.edge true 4 2),
  .nonneg (.edge true 5 0),
  .nonneg (.edge true 5 2),
  .nonneg (.edge true 6 1),
  .nonneg (.edge true 6 2),
  .nonneg (.edge true 7 0),
  .nonneg (.edge true 7 2),
  .nonneg (.edge true 8 3),
  .nonneg (.edge true 9 0),
  .nonneg (.edge true 9 3),
  .nonneg (.edge true 10 1),
  .nonneg (.edge true 10 3),
  .nonneg (.edge true 11 0),
  .nonneg (.edge true 11 3),
  .nonneg (.edge true 12 0),
  .nonneg (.edge true 12 1),
  .nonneg (.edge true 15 0),
  .nonneg (.edge true 15 1),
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
  .nonneg (.mix 7 1 1),
  .nonneg (.mix 7 1 2),
  .nonneg (.mix 7 1 3),
  .nonneg (.mix 7 1 4),
  .nonneg (.mix 7 2 1),
  .nonneg (.mix 7 2 2),
  .nonneg (.mix 7 3 1),
  .nonneg (.mix 7 4 1),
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
  .nonneg (.mix 11 1 1),
  .nonneg (.mix 11 1 2),
  .nonneg (.mix 11 1 3),
  .nonneg (.mix 11 1 4),
  .nonneg (.mix 11 2 1),
  .nonneg (.mix 11 2 2),
  .nonneg (.mix 11 3 1),
  .nonneg (.mix 11 4 1),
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
  .chosenZero false 13,
  .chosenZero false 14,
  .chosenZero true 0,
  .chosenZero true 1,
  .chosenZero true 2,
  .chosenZero true 3,
  .chosenZero true 4,
  .chosenZero true 8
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

end Q9DisconnectedEightReplay11
