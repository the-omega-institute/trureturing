/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9DisconnectedEightReplay54
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact integer refutation for a disconnected eight-pure representative. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9IntegerProfileReplay
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9DisconnectedRowCatalogue

-- Generated from disconnected-exact.jsonl line 54 by generate.py.
-- Pure false masks [0, 1, 2, 7] and pure true masks [11, 12, 13, 14].
-- Row comments name the source and its explicit colour, mask and axis arguments.
-- Lean checks the annotations against the exact sparse rows and layout.

/-! Verified row and integer certificates for a transverse orbit representative. -/

set_option autoImplicit false

namespace Q9DisconnectedEightReplay54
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
  -- 5 matrix[5] lower · Q9ProfileRows.edge_sum(false, 2) [equality, right ≤ left]
  ⟨[(98, -1), (102, -1), (106, -1), (110, -1), (114, -1), (118, -1), (122, -1), (126, -1), (130, -1), (134, -1), (138, -1), (142, -1), (146, -1), (150, -1), (154, -1), (158, -1), (224, 1)], 0⟩,
  -- 6 matrix[6] lower · Q9ProfileRows.edge_sum(false, 3) [equality, right ≤ left]
  ⟨[(99, -1), (103, -1), (107, -1), (111, -1), (115, -1), (119, -1), (123, -1), (127, -1), (131, -1), (135, -1), (139, -1), (143, -1), (147, -1), (151, -1), (155, -1), (159, -1), (224, 1)], 0⟩,
  -- 7 matrix[6] upper · Q9ProfileRows.edge_sum(false, 3) [equality, left ≤ right]
  ⟨[(99, 1), (103, 1), (107, 1), (111, 1), (115, 1), (119, 1), (123, 1), (127, 1), (131, 1), (135, 1), (139, 1), (143, 1), (147, 1), (151, 1), (155, 1), (159, 1), (224, -1)], 0⟩,
  -- 8 matrix[7] upper · Q9ProfileRows.chosen_degree(false, 0) [equality, left ≤ right]
  ⟨[(0, 3), (64, -1), (96, -1), (97, -1), (98, -1), (99, -1)], 0⟩,
  -- 9 matrix[8] lower · Q9ProfileRows.opposite_degree(false, 0) [equality, right ≤ left]
  ⟨[(32, -3), (64, 1), (100, 1), (105, 1), (114, 1), (131, 1)], 0⟩,
  -- 10 matrix[18] upper · Q9ProfileRows.edge_target(false, 0, 2)
  ⟨[(36, -1), (98, 1)], 0⟩,
  -- 11 matrix[22] upper · Q9ProfileRows.edge_target(false, 0, 3)
  ⟨[(40, -1), (99, 1)], 0⟩,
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
  -- 23 matrix[71] upper · Q9ProfileRows.edge_source(false, 3, 2)
  ⟨[(3, -1), (110, 1)], 0⟩,
  -- 24 matrix[79] lower · Q9ProfileRows.chosen_degree(false, 4) [equality, right ≤ left]
  ⟨[(4, -3), (68, 1), (112, 1), (113, 1), (114, 1), (115, 1)], 0⟩,
  -- 25 matrix[79] upper · Q9ProfileRows.chosen_degree(false, 4) [equality, left ≤ right]
  ⟨[(4, 3), (68, -1), (112, -1), (113, -1), (114, -1), (115, -1)], 0⟩,
  -- 26 matrix[80] lower · Q9ProfileRows.opposite_degree(false, 4) [equality, right ≤ left]
  ⟨[(36, -3), (68, 1), (98, 1), (116, 1), (121, 1), (147, 1)], 0⟩,
  -- 27 matrix[80] upper · Q9ProfileRows.opposite_degree(false, 4) [equality, left ≤ right]
  ⟨[(36, 3), (68, -1), (98, -1), (116, -1), (121, -1), (147, -1)], 0⟩,
  -- 28 matrix[94] upper · Q9ProfileRows.edge_target(false, 4, 3)
  ⟨[(44, -1), (115, 1)], 0⟩,
  -- 29 matrix[97] lower · Q9ProfileRows.chosen_degree(false, 5) [equality, right ≤ left]
  ⟨[(5, -3), (69, 1), (116, 1), (117, 1), (118, 1), (119, 1)], 0⟩,
  -- 30 matrix[97] upper · Q9ProfileRows.chosen_degree(false, 5) [equality, left ≤ right]
  ⟨[(5, 3), (69, -1), (116, -1), (117, -1), (118, -1), (119, -1)], 0⟩,
  -- 31 matrix[98] lower · Q9ProfileRows.opposite_degree(false, 5) [equality, right ≤ left]
  ⟨[(37, -3), (69, 1), (102, 1), (112, 1), (125, 1), (151, 1)], 0⟩,
  -- 32 matrix[98] upper · Q9ProfileRows.opposite_degree(false, 5) [equality, left ≤ right]
  ⟨[(37, 3), (69, -1), (102, -1), (112, -1), (125, -1), (151, -1)], 0⟩,
  -- 33 matrix[112] upper · Q9ProfileRows.edge_target(false, 5, 3)
  ⟨[(45, -1), (119, 1)], 0⟩,
  -- 34 matrix[115] lower · Q9ProfileRows.chosen_degree(false, 6) [equality, right ≤ left]
  ⟨[(6, -3), (70, 1), (120, 1), (121, 1), (122, 1), (123, 1)], 0⟩,
  -- 35 matrix[115] upper · Q9ProfileRows.chosen_degree(false, 6) [equality, left ≤ right]
  ⟨[(6, 3), (70, -1), (120, -1), (121, -1), (122, -1), (123, -1)], 0⟩,
  -- 36 matrix[116] lower · Q9ProfileRows.opposite_degree(false, 6) [equality, right ≤ left]
  ⟨[(38, -3), (70, 1), (106, 1), (113, 1), (124, 1), (155, 1)], 0⟩,
  -- 37 matrix[116] upper · Q9ProfileRows.opposite_degree(false, 6) [equality, left ≤ right]
  ⟨[(38, 3), (70, -1), (106, -1), (113, -1), (124, -1), (155, -1)], 0⟩,
  -- 38 matrix[130] upper · Q9ProfileRows.edge_target(false, 6, 3)
  ⟨[(46, -1), (123, 1)], 0⟩,
  -- 39 matrix[133] lower · Q9ProfileRows.chosen_degree(false, 7) [equality, right ≤ left]
  ⟨[(7, -3), (71, 1), (124, 1), (125, 1), (126, 1), (127, 1)], 0⟩,
  -- 40 matrix[133] upper · Q9ProfileRows.chosen_degree(false, 7) [equality, left ≤ right]
  ⟨[(7, 3), (71, -1), (124, -1), (125, -1), (126, -1), (127, -1)], 0⟩,
  -- 41 matrix[134] lower · Q9ProfileRows.opposite_degree(false, 7) [equality, right ≤ left]
  ⟨[(39, -3), (71, 1), (110, 1), (117, 1), (120, 1), (159, 1)], 0⟩,
  -- 42 matrix[134] upper · Q9ProfileRows.opposite_degree(false, 7) [equality, left ≤ right]
  ⟨[(39, 3), (71, -1), (110, -1), (117, -1), (120, -1), (159, -1)], 0⟩,
  -- 43 matrix[136] upper · Q9ProfileRows.edge_target(false, 7, 0)
  ⟨[(38, -1), (124, 1)], 0⟩,
  -- 44 matrix[140] upper · Q9ProfileRows.edge_target(false, 7, 1)
  ⟨[(37, -1), (125, 1)], 0⟩,
  -- 45 matrix[148] upper · Q9ProfileRows.edge_target(false, 7, 3)
  ⟨[(47, -1), (127, 1)], 0⟩,
  -- 46 matrix[151] lower · Q9ProfileRows.chosen_degree(false, 8) [equality, right ≤ left]
  ⟨[(8, -3), (72, 1), (128, 1), (129, 1), (130, 1), (131, 1)], 0⟩,
  -- 47 matrix[151] upper · Q9ProfileRows.chosen_degree(false, 8) [equality, left ≤ right]
  ⟨[(8, 3), (72, -1), (128, -1), (129, -1), (130, -1), (131, -1)], 0⟩,
  -- 48 matrix[152] lower · Q9ProfileRows.opposite_degree(false, 8) [equality, right ≤ left]
  ⟨[(40, -3), (72, 1), (99, 1), (132, 1), (137, 1), (146, 1)], 0⟩,
  -- 49 matrix[162] upper · Q9ProfileRows.edge_target(false, 8, 2)
  ⟨[(44, -1), (130, 1)], 0⟩,
  -- 50 matrix[169] lower · Q9ProfileRows.chosen_degree(false, 9) [equality, right ≤ left]
  ⟨[(9, -3), (73, 1), (132, 1), (133, 1), (134, 1), (135, 1)], 0⟩,
  -- 51 matrix[169] upper · Q9ProfileRows.chosen_degree(false, 9) [equality, left ≤ right]
  ⟨[(9, 3), (73, -1), (132, -1), (133, -1), (134, -1), (135, -1)], 0⟩,
  -- 52 matrix[170] lower · Q9ProfileRows.opposite_degree(false, 9) [equality, right ≤ left]
  ⟨[(41, -3), (73, 1), (103, 1), (128, 1), (141, 1), (150, 1)], 0⟩,
  -- 53 matrix[180] upper · Q9ProfileRows.edge_target(false, 9, 2)
  ⟨[(45, -1), (134, 1)], 0⟩,
  -- 54 matrix[187] lower · Q9ProfileRows.chosen_degree(false, 10) [equality, right ≤ left]
  ⟨[(10, -3), (74, 1), (136, 1), (137, 1), (138, 1), (139, 1)], 0⟩,
  -- 55 matrix[187] upper · Q9ProfileRows.chosen_degree(false, 10) [equality, left ≤ right]
  ⟨[(10, 3), (74, -1), (136, -1), (137, -1), (138, -1), (139, -1)], 0⟩,
  -- 56 matrix[188] lower · Q9ProfileRows.opposite_degree(false, 10) [equality, right ≤ left]
  ⟨[(42, -3), (74, 1), (107, 1), (129, 1), (140, 1), (154, 1)], 0⟩,
  -- 57 matrix[198] upper · Q9ProfileRows.edge_target(false, 10, 2)
  ⟨[(46, -1), (138, 1)], 0⟩,
  -- 58 matrix[205] lower · Q9ProfileRows.chosen_degree(false, 11) [equality, right ≤ left]
  ⟨[(11, -3), (75, 1), (140, 1), (141, 1), (142, 1), (143, 1)], 0⟩,
  -- 59 matrix[205] upper · Q9ProfileRows.chosen_degree(false, 11) [equality, left ≤ right]
  ⟨[(11, 3), (75, -1), (140, -1), (141, -1), (142, -1), (143, -1)], 0⟩,
  -- 60 matrix[206] lower · Q9ProfileRows.opposite_degree(false, 11) [equality, right ≤ left]
  ⟨[(43, -3), (75, 1), (111, 1), (133, 1), (136, 1), (158, 1)], 0⟩,
  -- 61 matrix[215] upper · Q9ProfileRows.edge_source(false, 11, 2)
  ⟨[(11, -1), (142, 1)], 0⟩,
  -- 62 matrix[223] lower · Q9ProfileRows.chosen_degree(false, 12) [equality, right ≤ left]
  ⟨[(12, -3), (76, 1), (144, 1), (145, 1), (146, 1), (147, 1)], 0⟩,
  -- 63 matrix[224] upper · Q9ProfileRows.opposite_degree(false, 12) [equality, left ≤ right]
  ⟨[(44, 3), (76, -1), (115, -1), (130, -1), (148, -1), (153, -1)], 0⟩,
  -- 64 matrix[225] upper · Q9ProfileRows.edge_source(false, 12, 0)
  ⟨[(12, -1), (144, 1)], 0⟩,
  -- 65 matrix[229] upper · Q9ProfileRows.edge_source(false, 12, 1)
  ⟨[(12, -1), (145, 1)], 0⟩,
  -- 66 matrix[233] upper · Q9ProfileRows.edge_source(false, 12, 2)
  ⟨[(12, -1), (146, 1)], 0⟩,
  -- 67 matrix[237] upper · Q9ProfileRows.edge_source(false, 12, 3)
  ⟨[(12, -1), (147, 1)], 0⟩,
  -- 68 matrix[241] lower · Q9ProfileRows.chosen_degree(false, 13) [equality, right ≤ left]
  ⟨[(13, -3), (77, 1), (148, 1), (149, 1), (150, 1), (151, 1)], 0⟩,
  -- 69 matrix[242] upper · Q9ProfileRows.opposite_degree(false, 13) [equality, left ≤ right]
  ⟨[(45, 3), (77, -1), (119, -1), (134, -1), (144, -1), (157, -1)], 0⟩,
  -- 70 matrix[247] upper · Q9ProfileRows.edge_source(false, 13, 1)
  ⟨[(13, -1), (149, 1)], 0⟩,
  -- 71 matrix[251] upper · Q9ProfileRows.edge_source(false, 13, 2)
  ⟨[(13, -1), (150, 1)], 0⟩,
  -- 72 matrix[255] upper · Q9ProfileRows.edge_source(false, 13, 3)
  ⟨[(13, -1), (151, 1)], 0⟩,
  -- 73 matrix[259] lower · Q9ProfileRows.chosen_degree(false, 14) [equality, right ≤ left]
  ⟨[(14, -3), (78, 1), (152, 1), (153, 1), (154, 1), (155, 1)], 0⟩,
  -- 74 matrix[260] upper · Q9ProfileRows.opposite_degree(false, 14) [equality, left ≤ right]
  ⟨[(46, 3), (78, -1), (123, -1), (138, -1), (145, -1), (156, -1)], 0⟩,
  -- 75 matrix[261] upper · Q9ProfileRows.edge_source(false, 14, 0)
  ⟨[(14, -1), (152, 1)], 0⟩,
  -- 76 matrix[269] upper · Q9ProfileRows.edge_source(false, 14, 2)
  ⟨[(14, -1), (154, 1)], 0⟩,
  -- 77 matrix[273] upper · Q9ProfileRows.edge_source(false, 14, 3)
  ⟨[(14, -1), (155, 1)], 0⟩,
  -- 78 matrix[277] lower · Q9ProfileRows.chosen_degree(false, 15) [equality, right ≤ left]
  ⟨[(15, -3), (79, 1), (156, 1), (157, 1), (158, 1), (159, 1)], 0⟩,
  -- 79 matrix[278] upper · Q9ProfileRows.opposite_degree(false, 15) [equality, left ≤ right]
  ⟨[(47, 3), (79, -1), (127, -1), (142, -1), (149, -1), (152, -1)], 0⟩,
  -- 80 matrix[280] upper · Q9ProfileRows.edge_target(false, 15, 0)
  ⟨[(46, -1), (156, 1)], 0⟩,
  -- 81 matrix[284] upper · Q9ProfileRows.edge_target(false, 15, 1)
  ⟨[(45, -1), (157, 1)], 0⟩,
  -- 82 matrix[288] upper · Q9ProfileRows.edge_target(false, 15, 2)
  ⟨[(43, -1), (158, 1)], 0⟩,
  -- 83 matrix[295] lower · Q9ProfileRows.chosen_sum(true) [equality, right ≤ left]
  ⟨[(16, -1), (17, -1), (18, -1), (19, -1), (20, -1), (21, -1), (22, -1), (23, -1), (24, -1), (25, -1), (26, -1), (27, -1), (28, -1), (29, -1), (30, -1), (31, -1), (225, 3)], 0⟩,
  -- 84 matrix[296] lower · Q9ProfileRows.opposite_sum(true) [equality, right ≤ left]
  ⟨[(48, -1), (49, -1), (50, -1), (51, -1), (52, -1), (53, -1), (54, -1), (55, -1), (56, -1), (57, -1), (58, -1), (59, -1), (60, -1), (61, -1), (62, -1), (63, -1), (225, 3)], 0⟩,
  -- 85 matrix[300] lower · Q9ProfileRows.edge_sum(true, 2) [equality, right ≤ left]
  ⟨[(162, -1), (166, -1), (170, -1), (174, -1), (178, -1), (182, -1), (186, -1), (190, -1), (194, -1), (198, -1), (202, -1), (206, -1), (210, -1), (214, -1), (218, -1), (222, -1), (225, 1)], 0⟩,
  -- 86 matrix[301] lower · Q9ProfileRows.edge_sum(true, 3) [equality, right ≤ left]
  ⟨[(163, -1), (167, -1), (171, -1), (175, -1), (179, -1), (183, -1), (187, -1), (191, -1), (195, -1), (199, -1), (203, -1), (207, -1), (211, -1), (215, -1), (219, -1), (223, -1), (225, 1)], 0⟩,
  -- 87 matrix[302] lower · Q9ProfileRows.chosen_degree(true, 0) [equality, right ≤ left]
  ⟨[(16, -3), (80, 1), (160, 1), (161, 1), (162, 1), (163, 1)], 0⟩,
  -- 88 matrix[303] upper · Q9ProfileRows.opposite_degree(true, 0) [equality, left ≤ right]
  ⟨[(48, 3), (80, -1), (164, -1), (169, -1), (178, -1), (195, -1)], 0⟩,
  -- 89 matrix[312] upper · Q9ProfileRows.edge_source(true, 0, 2)
  ⟨[(16, -1), (162, 1)], 0⟩,
  -- 90 matrix[316] upper · Q9ProfileRows.edge_source(true, 0, 3)
  ⟨[(16, -1), (163, 1)], 0⟩,
  -- 91 matrix[320] lower · Q9ProfileRows.chosen_degree(true, 1) [equality, right ≤ left]
  ⟨[(17, -3), (81, 1), (164, 1), (165, 1), (166, 1), (167, 1)], 0⟩,
  -- 92 matrix[321] upper · Q9ProfileRows.opposite_degree(true, 1) [equality, left ≤ right]
  ⟨[(49, 3), (81, -1), (160, -1), (173, -1), (182, -1), (199, -1)], 0⟩,
  -- 93 matrix[326] upper · Q9ProfileRows.edge_source(true, 1, 1)
  ⟨[(17, -1), (165, 1)], 0⟩,
  -- 94 matrix[330] upper · Q9ProfileRows.edge_source(true, 1, 2)
  ⟨[(17, -1), (166, 1)], 0⟩,
  -- 95 matrix[334] upper · Q9ProfileRows.edge_source(true, 1, 3)
  ⟨[(17, -1), (167, 1)], 0⟩,
  -- 96 matrix[338] lower · Q9ProfileRows.chosen_degree(true, 2) [equality, right ≤ left]
  ⟨[(18, -3), (82, 1), (168, 1), (169, 1), (170, 1), (171, 1)], 0⟩,
  -- 97 matrix[339] upper · Q9ProfileRows.opposite_degree(true, 2) [equality, left ≤ right]
  ⟨[(50, 3), (82, -1), (161, -1), (172, -1), (186, -1), (203, -1)], 0⟩,
  -- 98 matrix[340] upper · Q9ProfileRows.edge_source(true, 2, 0)
  ⟨[(18, -1), (168, 1)], 0⟩,
  -- 99 matrix[348] upper · Q9ProfileRows.edge_source(true, 2, 2)
  ⟨[(18, -1), (170, 1)], 0⟩,
  -- 100 matrix[352] upper · Q9ProfileRows.edge_source(true, 2, 3)
  ⟨[(18, -1), (171, 1)], 0⟩,
  -- 101 matrix[356] lower · Q9ProfileRows.chosen_degree(true, 3) [equality, right ≤ left]
  ⟨[(19, -3), (83, 1), (172, 1), (173, 1), (174, 1), (175, 1)], 0⟩,
  -- 102 matrix[357] upper · Q9ProfileRows.opposite_degree(true, 3) [equality, left ≤ right]
  ⟨[(51, 3), (83, -1), (165, -1), (168, -1), (190, -1), (207, -1)], 0⟩,
  -- 103 matrix[367] upper · Q9ProfileRows.edge_target(true, 3, 2)
  ⟨[(55, -1), (174, 1)], 0⟩,
  -- 104 matrix[374] lower · Q9ProfileRows.chosen_degree(true, 4) [equality, right ≤ left]
  ⟨[(20, -3), (84, 1), (176, 1), (177, 1), (178, 1), (179, 1)], 0⟩,
  -- 105 matrix[375] upper · Q9ProfileRows.opposite_degree(true, 4) [equality, left ≤ right]
  ⟨[(52, 3), (84, -1), (162, -1), (180, -1), (185, -1), (211, -1)], 0⟩,
  -- 106 matrix[385] upper · Q9ProfileRows.edge_target(true, 4, 2)
  ⟨[(48, -1), (178, 1)], 0⟩,
  -- 107 matrix[392] lower · Q9ProfileRows.chosen_degree(true, 5) [equality, right ≤ left]
  ⟨[(21, -3), (85, 1), (180, 1), (181, 1), (182, 1), (183, 1)], 0⟩,
  -- 108 matrix[393] upper · Q9ProfileRows.opposite_degree(true, 5) [equality, left ≤ right]
  ⟨[(53, 3), (85, -1), (166, -1), (176, -1), (189, -1), (215, -1)], 0⟩,
  -- 109 matrix[403] upper · Q9ProfileRows.edge_target(true, 5, 2)
  ⟨[(49, -1), (182, 1)], 0⟩,
  -- 110 matrix[410] lower · Q9ProfileRows.chosen_degree(true, 6) [equality, right ≤ left]
  ⟨[(22, -3), (86, 1), (184, 1), (185, 1), (186, 1), (187, 1)], 0⟩,
  -- 111 matrix[411] upper · Q9ProfileRows.opposite_degree(true, 6) [equality, left ≤ right]
  ⟨[(54, 3), (86, -1), (170, -1), (177, -1), (188, -1), (219, -1)], 0⟩,
  -- 112 matrix[421] upper · Q9ProfileRows.edge_target(true, 6, 2)
  ⟨[(50, -1), (186, 1)], 0⟩,
  -- 113 matrix[428] lower · Q9ProfileRows.chosen_degree(true, 7) [equality, right ≤ left]
  ⟨[(23, -3), (87, 1), (188, 1), (189, 1), (190, 1), (191, 1)], 0⟩,
  -- 114 matrix[429] upper · Q9ProfileRows.opposite_degree(true, 7) [equality, left ≤ right]
  ⟨[(55, 3), (87, -1), (174, -1), (181, -1), (184, -1), (223, -1)], 0⟩,
  -- 115 matrix[438] upper · Q9ProfileRows.edge_source(true, 7, 2)
  ⟨[(23, -1), (190, 1)], 0⟩,
  -- 116 matrix[446] lower · Q9ProfileRows.chosen_degree(true, 8) [equality, right ≤ left]
  ⟨[(24, -3), (88, 1), (192, 1), (193, 1), (194, 1), (195, 1)], 0⟩,
  -- 117 matrix[446] upper · Q9ProfileRows.chosen_degree(true, 8) [equality, left ≤ right]
  ⟨[(24, 3), (88, -1), (192, -1), (193, -1), (194, -1), (195, -1)], 0⟩,
  -- 118 matrix[447] lower · Q9ProfileRows.opposite_degree(true, 8) [equality, right ≤ left]
  ⟨[(56, -3), (88, 1), (163, 1), (196, 1), (201, 1), (210, 1)], 0⟩,
  -- 119 matrix[447] upper · Q9ProfileRows.opposite_degree(true, 8) [equality, left ≤ right]
  ⟨[(56, 3), (88, -1), (163, -1), (196, -1), (201, -1), (210, -1)], 0⟩,
  -- 120 matrix[461] upper · Q9ProfileRows.edge_target(true, 8, 3)
  ⟨[(48, -1), (195, 1)], 0⟩,
  -- 121 matrix[464] lower · Q9ProfileRows.chosen_degree(true, 9) [equality, right ≤ left]
  ⟨[(25, -3), (89, 1), (196, 1), (197, 1), (198, 1), (199, 1)], 0⟩,
  -- 122 matrix[464] upper · Q9ProfileRows.chosen_degree(true, 9) [equality, left ≤ right]
  ⟨[(25, 3), (89, -1), (196, -1), (197, -1), (198, -1), (199, -1)], 0⟩,
  -- 123 matrix[465] lower · Q9ProfileRows.opposite_degree(true, 9) [equality, right ≤ left]
  ⟨[(57, -3), (89, 1), (167, 1), (192, 1), (205, 1), (214, 1)], 0⟩,
  -- 124 matrix[465] upper · Q9ProfileRows.opposite_degree(true, 9) [equality, left ≤ right]
  ⟨[(57, 3), (89, -1), (167, -1), (192, -1), (205, -1), (214, -1)], 0⟩,
  -- 125 matrix[479] upper · Q9ProfileRows.edge_target(true, 9, 3)
  ⟨[(49, -1), (199, 1)], 0⟩,
  -- 126 matrix[482] lower · Q9ProfileRows.chosen_degree(true, 10) [equality, right ≤ left]
  ⟨[(26, -3), (90, 1), (200, 1), (201, 1), (202, 1), (203, 1)], 0⟩,
  -- 127 matrix[482] upper · Q9ProfileRows.chosen_degree(true, 10) [equality, left ≤ right]
  ⟨[(26, 3), (90, -1), (200, -1), (201, -1), (202, -1), (203, -1)], 0⟩,
  -- 128 matrix[483] lower · Q9ProfileRows.opposite_degree(true, 10) [equality, right ≤ left]
  ⟨[(58, -3), (90, 1), (171, 1), (193, 1), (204, 1), (218, 1)], 0⟩,
  -- 129 matrix[483] upper · Q9ProfileRows.opposite_degree(true, 10) [equality, left ≤ right]
  ⟨[(58, 3), (90, -1), (171, -1), (193, -1), (204, -1), (218, -1)], 0⟩,
  -- 130 matrix[497] upper · Q9ProfileRows.edge_target(true, 10, 3)
  ⟨[(50, -1), (203, 1)], 0⟩,
  -- 131 matrix[500] upper · Q9ProfileRows.chosen_degree(true, 11) [equality, left ≤ right]
  ⟨[(27, 3), (91, -1), (204, -1), (205, -1), (206, -1), (207, -1)], 0⟩,
  -- 132 matrix[501] lower · Q9ProfileRows.opposite_degree(true, 11) [equality, right ≤ left]
  ⟨[(59, -3), (91, 1), (175, 1), (197, 1), (200, 1), (222, 1)], 0⟩,
  -- 133 matrix[503] upper · Q9ProfileRows.edge_target(true, 11, 0)
  ⟨[(58, -1), (204, 1)], 0⟩,
  -- 134 matrix[507] upper · Q9ProfileRows.edge_target(true, 11, 1)
  ⟨[(57, -1), (205, 1)], 0⟩,
  -- 135 matrix[511] upper · Q9ProfileRows.edge_target(true, 11, 2)
  ⟨[(63, -1), (206, 1)], 0⟩,
  -- 136 matrix[515] upper · Q9ProfileRows.edge_target(true, 11, 3)
  ⟨[(51, -1), (207, 1)], 0⟩,
  -- 137 matrix[518] upper · Q9ProfileRows.chosen_degree(true, 12) [equality, left ≤ right]
  ⟨[(28, 3), (92, -1), (208, -1), (209, -1), (210, -1), (211, -1)], 0⟩,
  -- 138 matrix[519] lower · Q9ProfileRows.opposite_degree(true, 12) [equality, right ≤ left]
  ⟨[(60, -3), (92, 1), (179, 1), (194, 1), (212, 1), (217, 1)], 0⟩,
  -- 139 matrix[529] upper · Q9ProfileRows.edge_target(true, 12, 2)
  ⟨[(56, -1), (210, 1)], 0⟩,
  -- 140 matrix[533] upper · Q9ProfileRows.edge_target(true, 12, 3)
  ⟨[(52, -1), (211, 1)], 0⟩,
  -- 141 matrix[536] upper · Q9ProfileRows.chosen_degree(true, 13) [equality, left ≤ right]
  ⟨[(29, 3), (93, -1), (212, -1), (213, -1), (214, -1), (215, -1)], 0⟩,
  -- 142 matrix[537] lower · Q9ProfileRows.opposite_degree(true, 13) [equality, right ≤ left]
  ⟨[(61, -3), (93, 1), (183, 1), (198, 1), (208, 1), (221, 1)], 0⟩,
  -- 143 matrix[547] upper · Q9ProfileRows.edge_target(true, 13, 2)
  ⟨[(57, -1), (214, 1)], 0⟩,
  -- 144 matrix[551] upper · Q9ProfileRows.edge_target(true, 13, 3)
  ⟨[(53, -1), (215, 1)], 0⟩,
  -- 145 matrix[554] upper · Q9ProfileRows.chosen_degree(true, 14) [equality, left ≤ right]
  ⟨[(30, 3), (94, -1), (216, -1), (217, -1), (218, -1), (219, -1)], 0⟩,
  -- 146 matrix[555] lower · Q9ProfileRows.opposite_degree(true, 14) [equality, right ≤ left]
  ⟨[(62, -3), (94, 1), (187, 1), (202, 1), (209, 1), (220, 1)], 0⟩,
  -- 147 matrix[565] upper · Q9ProfileRows.edge_target(true, 14, 2)
  ⟨[(58, -1), (218, 1)], 0⟩,
  -- 148 matrix[569] upper · Q9ProfileRows.edge_target(true, 14, 3)
  ⟨[(54, -1), (219, 1)], 0⟩,
  -- 149 matrix[572] upper · Q9ProfileRows.chosen_degree(true, 15) [equality, left ≤ right]
  ⟨[(31, 3), (95, -1), (220, -1), (221, -1), (222, -1), (223, -1)], 0⟩,
  -- 150 matrix[573] lower · Q9ProfileRows.opposite_degree(true, 15) [equality, right ≤ left]
  ⟨[(63, -3), (95, 1), (191, 1), (206, 1), (213, 1), (216, 1)], 0⟩,
  -- 151 matrix[582] upper · Q9ProfileRows.edge_source(true, 15, 2)
  ⟨[(31, -1), (222, 1)], 0⟩,
  -- 152 matrix[587] upper · Q9ProfileRows.edge_target(true, 15, 3)
  ⟨[(55, -1), (223, 1)], 0⟩,
  -- 153 matrix[590] lower · Q9ProfileRows.direction_sum() [equality, right ≤ left]
  ⟨[(224, -1), (225, -1)], -43⟩,
  -- 154 matrix[591] upper · Q9ProfileRows.total_cap(0)
  ⟨[(0, 1), (16, 1), (32, 1), (48, 1)], 17⟩,
  -- 155 matrix[594] upper · Q9ProfileRows.total_cap(1)
  ⟨[(1, 1), (17, 1), (33, 1), (49, 1)], 17⟩,
  -- 156 matrix[597] upper · Q9ProfileRows.total_cap(2)
  ⟨[(2, 1), (18, 1), (34, 1), (50, 1)], 17⟩,
  -- 157 matrix[601] upper · Q9ProfileRows.mixed_one_hot(3) [equality, left ≤ right]
  ⟨[(226, 1), (227, 1), (228, 1), (229, 1), (230, 1), (231, 1), (232, 1), (233, 1), (234, 1), (235, 1)], 1⟩,
  -- 158 matrix[602] upper · Q9ProfileRows.mixed_chosen(false, 3) [equality, left ≤ right]
  ⟨[(3, 1), (226, -1), (227, -1), (228, -1), (229, -1), (230, -1), (231, -2), (232, -2), (233, -3), (234, -4), (235, -5)], 0⟩,
  -- 159 matrix[603] upper · Q9ProfileRows.mixed_chosen(true, 3) [equality, left ≤ right]
  ⟨[(19, 1), (226, -1), (227, -2), (228, -3), (229, -4), (230, -5), (231, -1), (232, -2), (233, -1), (234, -1), (235, -1)], 0⟩,
  -- 160 matrix[604] upper · Q9ProfileRows.mixed_opposite_cap(3)
  ⟨[(35, 1), (51, 1), (226, -15), (227, -14), (228, -13), (229, -11), (230, -9), (231, -14), (232, -13), (233, -13), (234, -11), (235, -9)], 0⟩,
  -- 161 matrix[606] upper · Q9ProfileRows.mixed_one_hot(4) [equality, left ≤ right]
  ⟨[(236, 1), (237, 1), (238, 1), (239, 1), (240, 1), (241, 1), (242, 1), (243, 1), (244, 1), (245, 1)], 1⟩,
  -- 162 matrix[607] upper · Q9ProfileRows.mixed_chosen(false, 4) [equality, left ≤ right]
  ⟨[(4, 1), (236, -1), (237, -1), (238, -1), (239, -1), (240, -1), (241, -2), (242, -2), (243, -3), (244, -4), (245, -5)], 0⟩,
  -- 163 matrix[608] upper · Q9ProfileRows.mixed_chosen(true, 4) [equality, left ≤ right]
  ⟨[(20, 1), (236, -1), (237, -2), (238, -3), (239, -4), (240, -5), (241, -1), (242, -2), (243, -1), (244, -1), (245, -1)], 0⟩,
  -- 164 matrix[609] upper · Q9ProfileRows.mixed_opposite_cap(4)
  ⟨[(36, 1), (52, 1), (236, -15), (237, -14), (238, -13), (239, -11), (240, -9), (241, -14), (242, -13), (243, -13), (244, -11), (245, -9)], 0⟩,
  -- 165 matrix[611] upper · Q9ProfileRows.mixed_one_hot(5) [equality, left ≤ right]
  ⟨[(246, 1), (247, 1), (248, 1), (249, 1), (250, 1), (251, 1), (252, 1), (253, 1), (254, 1), (255, 1)], 1⟩,
  -- 166 matrix[612] upper · Q9ProfileRows.mixed_chosen(false, 5) [equality, left ≤ right]
  ⟨[(5, 1), (246, -1), (247, -1), (248, -1), (249, -1), (250, -1), (251, -2), (252, -2), (253, -3), (254, -4), (255, -5)], 0⟩,
  -- 167 matrix[613] upper · Q9ProfileRows.mixed_chosen(true, 5) [equality, left ≤ right]
  ⟨[(21, 1), (246, -1), (247, -2), (248, -3), (249, -4), (250, -5), (251, -1), (252, -2), (253, -1), (254, -1), (255, -1)], 0⟩,
  -- 168 matrix[614] upper · Q9ProfileRows.mixed_opposite_cap(5)
  ⟨[(37, 1), (53, 1), (246, -15), (247, -14), (248, -13), (249, -11), (250, -9), (251, -14), (252, -13), (253, -13), (254, -11), (255, -9)], 0⟩,
  -- 169 matrix[616] upper · Q9ProfileRows.mixed_one_hot(6) [equality, left ≤ right]
  ⟨[(256, 1), (257, 1), (258, 1), (259, 1), (260, 1), (261, 1), (262, 1), (263, 1), (264, 1), (265, 1)], 1⟩,
  -- 170 matrix[617] upper · Q9ProfileRows.mixed_chosen(false, 6) [equality, left ≤ right]
  ⟨[(6, 1), (256, -1), (257, -1), (258, -1), (259, -1), (260, -1), (261, -2), (262, -2), (263, -3), (264, -4), (265, -5)], 0⟩,
  -- 171 matrix[618] upper · Q9ProfileRows.mixed_chosen(true, 6) [equality, left ≤ right]
  ⟨[(22, 1), (256, -1), (257, -2), (258, -3), (259, -4), (260, -5), (261, -1), (262, -2), (263, -1), (264, -1), (265, -1)], 0⟩,
  -- 172 matrix[619] upper · Q9ProfileRows.mixed_opposite_cap(6)
  ⟨[(38, 1), (54, 1), (256, -15), (257, -14), (258, -13), (259, -11), (260, -9), (261, -14), (262, -13), (263, -13), (264, -11), (265, -9)], 0⟩,
  -- 173 matrix[620] upper · Q9ProfileRows.total_cap(7)
  ⟨[(7, 1), (23, 1), (39, 1), (55, 1)], 17⟩,
  -- 174 matrix[624] upper · Q9ProfileRows.mixed_one_hot(8) [equality, left ≤ right]
  ⟨[(266, 1), (267, 1), (268, 1), (269, 1), (270, 1), (271, 1), (272, 1), (273, 1), (274, 1), (275, 1)], 1⟩,
  -- 175 matrix[625] upper · Q9ProfileRows.mixed_chosen(false, 8) [equality, left ≤ right]
  ⟨[(8, 1), (266, -1), (267, -1), (268, -1), (269, -1), (270, -1), (271, -2), (272, -2), (273, -3), (274, -4), (275, -5)], 0⟩,
  -- 176 matrix[626] upper · Q9ProfileRows.mixed_chosen(true, 8) [equality, left ≤ right]
  ⟨[(24, 1), (266, -1), (267, -2), (268, -3), (269, -4), (270, -5), (271, -1), (272, -2), (273, -1), (274, -1), (275, -1)], 0⟩,
  -- 177 matrix[627] upper · Q9ProfileRows.mixed_opposite_cap(8)
  ⟨[(40, 1), (56, 1), (266, -15), (267, -14), (268, -13), (269, -11), (270, -9), (271, -14), (272, -13), (273, -13), (274, -11), (275, -9)], 0⟩,
  -- 178 matrix[629] upper · Q9ProfileRows.mixed_one_hot(9) [equality, left ≤ right]
  ⟨[(276, 1), (277, 1), (278, 1), (279, 1), (280, 1), (281, 1), (282, 1), (283, 1), (284, 1), (285, 1)], 1⟩,
  -- 179 matrix[630] upper · Q9ProfileRows.mixed_chosen(false, 9) [equality, left ≤ right]
  ⟨[(9, 1), (276, -1), (277, -1), (278, -1), (279, -1), (280, -1), (281, -2), (282, -2), (283, -3), (284, -4), (285, -5)], 0⟩,
  -- 180 matrix[631] upper · Q9ProfileRows.mixed_chosen(true, 9) [equality, left ≤ right]
  ⟨[(25, 1), (276, -1), (277, -2), (278, -3), (279, -4), (280, -5), (281, -1), (282, -2), (283, -1), (284, -1), (285, -1)], 0⟩,
  -- 181 matrix[632] upper · Q9ProfileRows.mixed_opposite_cap(9)
  ⟨[(41, 1), (57, 1), (276, -15), (277, -14), (278, -13), (279, -11), (280, -9), (281, -14), (282, -13), (283, -13), (284, -11), (285, -9)], 0⟩,
  -- 182 matrix[634] upper · Q9ProfileRows.mixed_one_hot(10) [equality, left ≤ right]
  ⟨[(286, 1), (287, 1), (288, 1), (289, 1), (290, 1), (291, 1), (292, 1), (293, 1), (294, 1), (295, 1)], 1⟩,
  -- 183 matrix[635] upper · Q9ProfileRows.mixed_chosen(false, 10) [equality, left ≤ right]
  ⟨[(10, 1), (286, -1), (287, -1), (288, -1), (289, -1), (290, -1), (291, -2), (292, -2), (293, -3), (294, -4), (295, -5)], 0⟩,
  -- 184 matrix[636] upper · Q9ProfileRows.mixed_chosen(true, 10) [equality, left ≤ right]
  ⟨[(26, 1), (286, -1), (287, -2), (288, -3), (289, -4), (290, -5), (291, -1), (292, -2), (293, -1), (294, -1), (295, -1)], 0⟩,
  -- 185 matrix[637] upper · Q9ProfileRows.mixed_opposite_cap(10)
  ⟨[(42, 1), (58, 1), (286, -15), (287, -14), (288, -13), (289, -11), (290, -9), (291, -14), (292, -13), (293, -13), (294, -11), (295, -9)], 0⟩,
  -- 186 matrix[638] upper · Q9ProfileRows.total_cap(11)
  ⟨[(11, 1), (27, 1), (43, 1), (59, 1)], 17⟩,
  -- 187 matrix[639] upper · Q9ProfileRows.exposed_joint_cap(true, 11)
  ⟨[(11, 2), (27, 2), (43, 1), (59, 1)], 29⟩,
  -- 188 matrix[641] upper · Q9ProfileRows.total_cap(12)
  ⟨[(12, 1), (28, 1), (44, 1), (60, 1)], 17⟩,
  -- 189 matrix[642] upper · Q9ProfileRows.exposed_joint_cap(true, 12)
  ⟨[(12, 2), (28, 2), (44, 1), (60, 1)], 29⟩,
  -- 190 matrix[644] upper · Q9ProfileRows.total_cap(13)
  ⟨[(13, 1), (29, 1), (45, 1), (61, 1)], 17⟩,
  -- 191 matrix[645] upper · Q9ProfileRows.exposed_joint_cap(true, 13)
  ⟨[(13, 2), (29, 2), (45, 1), (61, 1)], 29⟩,
  -- 192 matrix[647] upper · Q9ProfileRows.total_cap(14)
  ⟨[(14, 1), (30, 1), (46, 1), (62, 1)], 17⟩,
  -- 193 matrix[648] upper · Q9ProfileRows.exposed_joint_cap(true, 14)
  ⟨[(14, 2), (30, 2), (46, 1), (62, 1)], 29⟩,
  -- 194 matrix[651] upper · Q9ProfileRows.mixed_one_hot(15) [equality, left ≤ right]
  ⟨[(296, 1), (297, 1), (298, 1), (299, 1), (300, 1), (301, 1), (302, 1), (303, 1), (304, 1), (305, 1)], 1⟩,
  -- 195 matrix[652] upper · Q9ProfileRows.mixed_chosen(false, 15) [equality, left ≤ right]
  ⟨[(15, 1), (296, -1), (297, -1), (298, -1), (299, -1), (300, -1), (301, -2), (302, -2), (303, -3), (304, -4), (305, -5)], 0⟩,
  -- 196 matrix[653] upper · Q9ProfileRows.mixed_chosen(true, 15) [equality, left ≤ right]
  ⟨[(31, 1), (296, -1), (297, -2), (298, -3), (299, -4), (300, -5), (301, -1), (302, -2), (303, -1), (304, -1), (305, -1)], 0⟩,
  -- 197 matrix[654] upper · Q9ProfileRows.mixed_opposite_cap(15)
  ⟨[(47, 1), (63, 1), (296, -15), (297, -14), (298, -13), (299, -11), (300, -9), (301, -14), (302, -13), (303, -13), (304, -11), (305, -9)], 0⟩,
  -- 198 matrix[656] upper · Q9ProfileRows.exposure_link(false, 0, 2)
  ⟨[(240, 1), (306, -1)], 0⟩,
  -- 199 matrix[657] upper · Q9ProfileRows.exposure_cap(false, 0)
  ⟨[(0, 1), (306, 6)], 14⟩,
  -- 200 matrix[659] upper · Q9ProfileRows.exposure_link(false, 1, 1)
  ⟨[(230, 1), (307, -1)], 0⟩,
  -- 201 matrix[660] upper · Q9ProfileRows.exposure_link(false, 1, 2)
  ⟨[(250, 1), (307, -1)], 0⟩,
  -- 202 matrix[661] upper · Q9ProfileRows.exposure_cap(false, 1)
  ⟨[(1, 1), (307, 6)], 14⟩,
  -- 203 matrix[663] upper · Q9ProfileRows.exposure_link(false, 2, 0)
  ⟨[(230, 1), (308, -1)], 0⟩,
  -- 204 matrix[664] upper · Q9ProfileRows.exposure_link(false, 2, 2)
  ⟨[(260, 1), (308, -1)], 0⟩,
  -- 205 matrix[665] upper · Q9ProfileRows.exposure_cap(false, 2)
  ⟨[(2, 1), (308, 6)], 14⟩,
  -- 206 matrix[666] upper · Q9ProfileRows.exposure_link(false, 7, 2)
  ⟨[(230, 1), (309, -1)], 0⟩,
  -- 207 matrix[667] upper · Q9ProfileRows.exposure_link(false, 7, 1)
  ⟨[(250, 1), (309, -1)], 0⟩,
  -- 208 matrix[668] upper · Q9ProfileRows.exposure_link(false, 7, 0)
  ⟨[(260, 1), (309, -1)], 0⟩,
  -- 209 matrix[670] upper · Q9ProfileRows.exposure_cap(false, 7)
  ⟨[(7, 1), (309, 6)], 14⟩,
  -- 210 matrix[671] upper · Q9ProfileRows.exposure_link(true, 11, 1)
  ⟨[(285, 1), (310, -1)], 0⟩,
  -- 211 matrix[672] upper · Q9ProfileRows.exposure_link(true, 11, 0)
  ⟨[(295, 1), (310, -1)], 0⟩,
  -- 212 matrix[673] upper · Q9ProfileRows.exposure_link(true, 11, 3)
  ⟨[(235, 1), (310, -1)], 0⟩,
  -- 213 matrix[674] upper · Q9ProfileRows.exposure_link(true, 11, 2)
  ⟨[(305, 1), (310, -1)], 0⟩,
  -- 214 matrix[675] upper · Q9ProfileRows.exposure_cap(true, 11)
  ⟨[(27, 1), (310, 6)], 14⟩,
  -- 215 matrix[676] upper · Q9ProfileRows.exposure_link(true, 12, 2)
  ⟨[(275, 1), (311, -1)], 0⟩,
  -- 216 matrix[678] upper · Q9ProfileRows.exposure_cap(true, 12)
  ⟨[(28, 1), (311, 6)], 14⟩,
  -- 217 matrix[679] upper · Q9ProfileRows.exposure_link(true, 13, 2)
  ⟨[(285, 1), (312, -1)], 0⟩,
  -- 218 matrix[680] upper · Q9ProfileRows.exposure_link(true, 13, 3)
  ⟨[(255, 1), (312, -1)], 0⟩,
  -- 219 matrix[681] upper · Q9ProfileRows.exposure_link(true, 13, 1)
  ⟨[(305, 1), (312, -1)], 0⟩,
  -- 220 matrix[682] upper · Q9ProfileRows.exposure_cap(true, 13)
  ⟨[(29, 1), (312, 6)], 14⟩,
  -- 221 matrix[683] upper · Q9ProfileRows.exposure_link(true, 14, 2)
  ⟨[(295, 1), (313, -1)], 0⟩,
  -- 222 matrix[684] upper · Q9ProfileRows.exposure_link(true, 14, 3)
  ⟨[(265, 1), (313, -1)], 0⟩,
  -- 223 matrix[685] upper · Q9ProfileRows.exposure_link(true, 14, 0)
  ⟨[(305, 1), (313, -1)], 0⟩,
  -- 224 matrix[686] upper · Q9ProfileRows.exposure_cap(true, 14)
  ⟨[(30, 1), (313, 6)], 14⟩,
  -- 225 matrix[703] upper · Q9ProfileRows.midpoint_caps.2(0, 12, 8, 3, 2)
  ⟨[(0, 2), (8, 2), (12, 2), (16, 2), (24, 2), (28, 2), (32, 1), (40, 1), (44, 1), (48, 1), (56, 1), (60, 1)], 76⟩,
  -- 226 matrix[704] upper · Q9ProfileRows.midpoint_caps.2(0, 12, 4, 2, 3)
  ⟨[(0, 2), (4, 2), (12, 2), (16, 2), (20, 2), (28, 2), (32, 1), (36, 1), (44, 1), (48, 1), (52, 1), (60, 1)], 76⟩,
  -- 227 matrix[705] upper · Q9ProfileRows.midpoint_caps.2(1, 11, 9, 3, 1)
  ⟨[(1, 2), (9, 2), (11, 2), (17, 2), (25, 2), (27, 2), (33, 1), (41, 1), (43, 1), (49, 1), (57, 1), (59, 1)], 76⟩,
  -- 228 matrix[707] upper · Q9ProfileRows.midpoint_caps.2(1, 13, 9, 3, 2)
  ⟨[(1, 2), (9, 2), (13, 2), (17, 2), (25, 2), (29, 2), (33, 1), (41, 1), (45, 1), (49, 1), (57, 1), (61, 1)], 76⟩,
  -- 229 matrix[708] upper · Q9ProfileRows.midpoint_caps.2(1, 13, 5, 2, 3)
  ⟨[(1, 2), (5, 2), (13, 2), (17, 2), (21, 2), (29, 2), (33, 1), (37, 1), (45, 1), (49, 1), (53, 1), (61, 1)], 76⟩,
  -- 230 matrix[709] upper · Q9ProfileRows.midpoint_caps.2(2, 11, 10, 3, 0)
  ⟨[(2, 2), (10, 2), (11, 2), (18, 2), (26, 2), (27, 2), (34, 1), (42, 1), (43, 1), (50, 1), (58, 1), (59, 1)], 76⟩,
  -- 231 matrix[710] upper · Q9ProfileRows.midpoint_caps.2(2, 11, 3, 0, 3)
  ⟨[(2, 2), (3, 2), (11, 2), (18, 2), (19, 2), (27, 2), (34, 1), (35, 1), (43, 1), (50, 1), (51, 1), (59, 1)], 76⟩,
  -- 232 matrix[711] upper · Q9ProfileRows.midpoint_caps.2(2, 14, 10, 3, 2)
  ⟨[(2, 2), (10, 2), (14, 2), (18, 2), (26, 2), (30, 2), (34, 1), (42, 1), (46, 1), (50, 1), (58, 1), (62, 1)], 76⟩,
  -- 233 matrix[712] upper · Q9ProfileRows.midpoint_caps.2(2, 14, 6, 2, 3)
  ⟨[(2, 2), (6, 2), (14, 2), (18, 2), (22, 2), (30, 2), (34, 1), (38, 1), (46, 1), (50, 1), (54, 1), (62, 1)], 76⟩,
  -- 234 matrix[714] upper · Q9ProfileRows.midpoint_caps.2(7, 11, 15, 3, 2)
  ⟨[(7, 2), (11, 2), (15, 2), (23, 2), (27, 2), (31, 2), (39, 1), (43, 1), (47, 1), (55, 1), (59, 1), (63, 1)], 76⟩,
  -- 235 matrix[715] upper · Q9ProfileRows.midpoint_caps.2(7, 13, 5, 1, 3)
  ⟨[(5, 2), (7, 2), (13, 2), (21, 2), (23, 2), (29, 2), (37, 1), (39, 1), (45, 1), (53, 1), (55, 1), (61, 1)], 76⟩,
  -- 236 matrix[717] upper · Q9ProfileRows.midpoint_caps.2(7, 14, 6, 0, 3)
  ⟨[(6, 2), (7, 2), (14, 2), (22, 2), (23, 2), (30, 2), (38, 1), (39, 1), (46, 1), (54, 1), (55, 1), (62, 1)], 76⟩,
  -- 237 matrix[805] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 7, 0)
  ⟨[(7, 1), (54, 1)], 16⟩,
  -- 238 matrix[808] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 7, 1)
  ⟨[(7, 1), (53, 1)], 16⟩,
  -- 239 matrix[809] upper · Q9ProfileRows.edge_overlap(false, 7, 2)
  ⟨[(7, 1), (35, 1), (126, -1)], 16⟩,
  -- 240 matrix[811] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 7, 2)
  ⟨[(7, 1), (51, 1)], 16⟩,
  -- 241 matrix[814] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 7, 3)
  ⟨[(7, 1), (63, 1)], 16⟩,
  -- 242 matrix[911] upper · Q9ProfileRows.mixed_free_selector(false, 3)
  ⟨[(3, -3), (67, 1), (235, 3)], 0⟩,
  -- 243 matrix[914] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 3)
  ⟨[(35, 2), (67, -1), (235, 32)], 32⟩,
  -- 244 matrix[919] upper · Q9ProfileRows.mixed_free_selector(false, 5)
  ⟨[(5, -3), (69, 1), (255, 3)], 0⟩,
  -- 245 matrix[922] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 5)
  ⟨[(37, 2), (69, -1), (255, 32)], 32⟩,
  -- 246 matrix[923] upper · Q9ProfileRows.mixed_free_selector(false, 6)
  ⟨[(6, -3), (70, 1), (265, 3)], 0⟩,
  -- 247 matrix[924] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 6)
  ⟨[(54, 1), (256, -9), (257, -9), (258, -9), (259, -9), (260, -9), (261, -8), (262, -8), (263, -7), (264, -3), (265, -3)], 0⟩,
  -- 248 matrix[926] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 6)
  ⟨[(38, 2), (70, -1), (265, 32)], 32⟩,
  -- 249 matrix[927] upper · Q9ProfileRows.mixed_free_selector(false, 8)
  ⟨[(8, -3), (72, 1), (275, 3)], 0⟩,
  -- 250 matrix[930] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 8)
  ⟨[(40, 2), (72, -1), (275, 32)], 32⟩,
  -- 251 matrix[932] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 9)
  ⟨[(57, 1), (276, -9), (277, -9), (278, -9), (279, -9), (280, -9), (281, -8), (282, -8), (283, -7), (284, -3), (285, -3)], 0⟩,
  -- 252 matrix[936] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 10)
  ⟨[(58, 1), (286, -9), (287, -9), (288, -9), (289, -9), (290, -9), (291, -8), (292, -8), (293, -7), (294, -3), (295, -3)], 0⟩,
  -- 253 matrix[939] upper · Q9ProfileRows.mixed_free_selector(false, 15)
  ⟨[(15, -3), (79, 1), (305, 3)], 0⟩,
  -- 254 matrix[940] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 15)
  ⟨[(63, 1), (296, -9), (297, -9), (298, -9), (299, -9), (300, -9), (301, -8), (302, -8), (303, -7), (304, -3), (305, -3)], 0⟩,
  -- 255 matrix[950] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.1(false, 7, 0)
  ⟨[(7, 5), (71, 1)], 74⟩,
  -- 256 matrix[951] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.2(false, 7, 0)
  ⟨[(7, 2), (39, 1), (55, 2)], 29⟩,
  -- 257 matrix[1095] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 11, 3)
  ⟨[(27, 1), (35, 1)], 16⟩,
  -- 258 matrix[1104] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 12, 2)
  ⟨[(28, 1), (40, 1)], 16⟩,
  -- 259 matrix[1107] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 12, 3)
  ⟨[(28, 1), (36, 1)], 16⟩,
  -- 260 matrix[1119] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 13, 3)
  ⟨[(29, 1), (37, 1)], 16⟩,
  -- 261 matrix[1131] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 14, 3)
  ⟨[(30, 1), (38, 1)], 16⟩,
  -- 262 matrix[1144] upper · Q9ProfileRows.mixed_free_selector(true, 3)
  ⟨[(19, -3), (83, 1), (230, 3)], 0⟩,
  -- 263 matrix[1145] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 3)
  ⟨[(35, 1), (226, -9), (227, -8), (228, -7), (229, -3), (230, -3), (231, -9), (232, -8), (233, -9), (234, -9), (235, -9)], 0⟩,
  -- 264 matrix[1149] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 4)
  ⟨[(36, 1), (236, -9), (237, -8), (238, -7), (239, -3), (240, -3), (241, -9), (242, -8), (243, -9), (244, -9), (245, -9)], 0⟩,
  -- 265 matrix[1153] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 5)
  ⟨[(37, 1), (246, -9), (247, -8), (248, -7), (249, -3), (250, -3), (251, -9), (252, -8), (253, -9), (254, -9), (255, -9)], 0⟩,
  -- 266 matrix[1157] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 6)
  ⟨[(38, 1), (256, -9), (257, -8), (258, -7), (259, -3), (260, -3), (261, -9), (262, -8), (263, -9), (264, -9), (265, -9)], 0⟩,
  -- 267 matrix[1177] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.2(true, 11, 0)
  ⟨[(27, 2), (43, 2), (59, 1)], 29⟩,
  -- 268 root lower column 4 · Q9ProfileRows.chosen_lower_mixed for .chosen false 4
  ⟨[(4, -1)], -1⟩,
  -- 269 root lower column 44 · Q9ProfileRows.eval_nonneg for .opposite false 12
  ⟨[(44, -1)], 0⟩,
  -- 270 root lower column 45 · Q9ProfileRows.eval_nonneg for .opposite false 13
  ⟨[(45, -1)], 0⟩,
  -- 271 root lower column 46 · Q9ProfileRows.eval_nonneg for .opposite false 14
  ⟨[(46, -1)], 0⟩,
  -- 272 root lower column 48 · Q9ProfileRows.eval_nonneg for .opposite true 0
  ⟨[(48, -1)], 0⟩,
  -- 273 root lower column 49 · Q9ProfileRows.eval_nonneg for .opposite true 1
  ⟨[(49, -1)], 0⟩,
  -- 274 root lower column 50 · Q9ProfileRows.eval_nonneg for .opposite true 2
  ⟨[(50, -1)], 0⟩,
  -- 275 root lower column 55 · Q9ProfileRows.eval_nonneg for .opposite true 7
  ⟨[(55, -1)], 0⟩,
  -- 276 root lower column 87 · Q9ProfileRows.eval_nonneg for .free true 7
  ⟨[(87, -1)], 0⟩,
  -- 277 root lower column 108 · Q9ProfileRows.eval_nonneg for .edge false 3 0
  ⟨[(108, -1)], 0⟩,
  -- 278 root lower column 109 · Q9ProfileRows.eval_nonneg for .edge false 3 1
  ⟨[(109, -1)], 0⟩,
  -- 279 root lower column 113 · Q9ProfileRows.eval_nonneg for .edge false 4 1
  ⟨[(113, -1)], 0⟩,
  -- 280 root lower column 114 · Q9ProfileRows.eval_nonneg for .edge false 4 2
  ⟨[(114, -1)], 0⟩,
  -- 281 root lower column 115 · Q9ProfileRows.eval_nonneg for .edge false 4 3
  ⟨[(115, -1)], 0⟩,
  -- 282 root lower column 117 · Q9ProfileRows.eval_nonneg for .edge false 5 1
  ⟨[(117, -1)], 0⟩,
  -- 283 root lower column 118 · Q9ProfileRows.eval_nonneg for .edge false 5 2
  ⟨[(118, -1)], 0⟩,
  -- 284 root lower column 119 · Q9ProfileRows.eval_nonneg for .edge false 5 3
  ⟨[(119, -1)], 0⟩,
  -- 285 root lower column 120 · Q9ProfileRows.eval_nonneg for .edge false 6 0
  ⟨[(120, -1)], 0⟩,
  -- 286 root lower column 122 · Q9ProfileRows.eval_nonneg for .edge false 6 2
  ⟨[(122, -1)], 0⟩,
  -- 287 root lower column 123 · Q9ProfileRows.eval_nonneg for .edge false 6 3
  ⟨[(123, -1)], 0⟩,
  -- 288 root lower column 130 · Q9ProfileRows.eval_nonneg for .edge false 8 2
  ⟨[(130, -1)], 0⟩,
  -- 289 root lower column 131 · Q9ProfileRows.eval_nonneg for .edge false 8 3
  ⟨[(131, -1)], 0⟩,
  -- 290 root lower column 134 · Q9ProfileRows.eval_nonneg for .edge false 9 2
  ⟨[(134, -1)], 0⟩,
  -- 291 root lower column 135 · Q9ProfileRows.eval_nonneg for .edge false 9 3
  ⟨[(135, -1)], 0⟩,
  -- 292 root lower column 138 · Q9ProfileRows.eval_nonneg for .edge false 10 2
  ⟨[(138, -1)], 0⟩,
  -- 293 root lower column 139 · Q9ProfileRows.eval_nonneg for .edge false 10 3
  ⟨[(139, -1)], 0⟩,
  -- 294 root lower column 143 · Q9ProfileRows.eval_nonneg for .edge false 11 3
  ⟨[(143, -1)], 0⟩,
  -- 295 root lower column 146 · Q9ProfileRows.eval_nonneg for .edge false 12 2
  ⟨[(146, -1)], 0⟩,
  -- 296 root lower column 147 · Q9ProfileRows.eval_nonneg for .edge false 12 3
  ⟨[(147, -1)], 0⟩,
  -- 297 root lower column 148 · Q9ProfileRows.eval_nonneg for .edge false 13 0
  ⟨[(148, -1)], 0⟩,
  -- 298 root lower column 149 · Q9ProfileRows.eval_nonneg for .edge false 13 1
  ⟨[(149, -1)], 0⟩,
  -- 299 root lower column 150 · Q9ProfileRows.eval_nonneg for .edge false 13 2
  ⟨[(150, -1)], 0⟩,
  -- 300 root lower column 151 · Q9ProfileRows.eval_nonneg for .edge false 13 3
  ⟨[(151, -1)], 0⟩,
  -- 301 root lower column 152 · Q9ProfileRows.eval_nonneg for .edge false 14 0
  ⟨[(152, -1)], 0⟩,
  -- 302 root lower column 153 · Q9ProfileRows.eval_nonneg for .edge false 14 1
  ⟨[(153, -1)], 0⟩,
  -- 303 root lower column 154 · Q9ProfileRows.eval_nonneg for .edge false 14 2
  ⟨[(154, -1)], 0⟩,
  -- 304 root lower column 155 · Q9ProfileRows.eval_nonneg for .edge false 14 3
  ⟨[(155, -1)], 0⟩,
  -- 305 root lower column 156 · Q9ProfileRows.eval_nonneg for .edge false 15 0
  ⟨[(156, -1)], 0⟩,
  -- 306 root lower column 157 · Q9ProfileRows.eval_nonneg for .edge false 15 1
  ⟨[(157, -1)], 0⟩,
  -- 307 root lower column 159 · Q9ProfileRows.eval_nonneg for .edge false 15 3
  ⟨[(159, -1)], 0⟩,
  -- 308 root lower column 172 · Q9ProfileRows.eval_nonneg for .edge true 3 0
  ⟨[(172, -1)], 0⟩,
  -- 309 root lower column 173 · Q9ProfileRows.eval_nonneg for .edge true 3 1
  ⟨[(173, -1)], 0⟩,
  -- 310 root lower column 175 · Q9ProfileRows.eval_nonneg for .edge true 3 3
  ⟨[(175, -1)], 0⟩,
  -- 311 root lower column 178 · Q9ProfileRows.eval_nonneg for .edge true 4 2
  ⟨[(178, -1)], 0⟩,
  -- 312 root lower column 181 · Q9ProfileRows.eval_nonneg for .edge true 5 1
  ⟨[(181, -1)], 0⟩,
  -- 313 root lower column 182 · Q9ProfileRows.eval_nonneg for .edge true 5 2
  ⟨[(182, -1)], 0⟩,
  -- 314 root lower column 184 · Q9ProfileRows.eval_nonneg for .edge true 6 0
  ⟨[(184, -1)], 0⟩,
  -- 315 root lower column 186 · Q9ProfileRows.eval_nonneg for .edge true 6 2
  ⟨[(186, -1)], 0⟩,
  -- 316 root lower column 194 · Q9ProfileRows.eval_nonneg for .edge true 8 2
  ⟨[(194, -1)], 0⟩,
  -- 317 root lower column 195 · Q9ProfileRows.eval_nonneg for .edge true 8 3
  ⟨[(195, -1)], 0⟩,
  -- 318 root lower column 197 · Q9ProfileRows.eval_nonneg for .edge true 9 1
  ⟨[(197, -1)], 0⟩,
  -- 319 root lower column 198 · Q9ProfileRows.eval_nonneg for .edge true 9 2
  ⟨[(198, -1)], 0⟩,
  -- 320 root lower column 199 · Q9ProfileRows.eval_nonneg for .edge true 9 3
  ⟨[(199, -1)], 0⟩,
  -- 321 root lower column 200 · Q9ProfileRows.eval_nonneg for .edge true 10 0
  ⟨[(200, -1)], 0⟩,
  -- 322 root lower column 202 · Q9ProfileRows.eval_nonneg for .edge true 10 2
  ⟨[(202, -1)], 0⟩,
  -- 323 root lower column 203 · Q9ProfileRows.eval_nonneg for .edge true 10 3
  ⟨[(203, -1)], 0⟩,
  -- 324 root lower column 226 · Q9ProfileRows.eval_nonneg for .mix 3 1 1
  ⟨[(226, -1)], 0⟩,
  -- 325 root lower column 227 · Q9ProfileRows.eval_nonneg for .mix 3 1 2
  ⟨[(227, -1)], 0⟩,
  -- 326 root lower column 228 · Q9ProfileRows.eval_nonneg for .mix 3 1 3
  ⟨[(228, -1)], 0⟩,
  -- 327 root lower column 229 · Q9ProfileRows.eval_nonneg for .mix 3 1 4
  ⟨[(229, -1)], 0⟩,
  -- 328 root lower column 231 · Q9ProfileRows.eval_nonneg for .mix 3 2 1
  ⟨[(231, -1)], 0⟩,
  -- 329 root lower column 232 · Q9ProfileRows.eval_nonneg for .mix 3 2 2
  ⟨[(232, -1)], 0⟩,
  -- 330 root lower column 233 · Q9ProfileRows.eval_nonneg for .mix 3 3 1
  ⟨[(233, -1)], 0⟩,
  -- 331 root lower column 234 · Q9ProfileRows.eval_nonneg for .mix 3 4 1
  ⟨[(234, -1)], 0⟩,
  -- 332 root lower column 236 · Q9ProfileRows.eval_nonneg for .mix 4 1 1
  ⟨[(236, -1)], 0⟩,
  -- 333 root lower column 237 · Q9ProfileRows.eval_nonneg for .mix 4 1 2
  ⟨[(237, -1)], 0⟩,
  -- 334 root lower column 238 · Q9ProfileRows.eval_nonneg for .mix 4 1 3
  ⟨[(238, -1)], 0⟩,
  -- 335 root lower column 239 · Q9ProfileRows.eval_nonneg for .mix 4 1 4
  ⟨[(239, -1)], 0⟩,
  -- 336 root lower column 241 · Q9ProfileRows.eval_nonneg for .mix 4 2 1
  ⟨[(241, -1)], 0⟩,
  -- 337 root lower column 242 · Q9ProfileRows.eval_nonneg for .mix 4 2 2
  ⟨[(242, -1)], 0⟩,
  -- 338 root lower column 243 · Q9ProfileRows.eval_nonneg for .mix 4 3 1
  ⟨[(243, -1)], 0⟩,
  -- 339 root lower column 244 · Q9ProfileRows.eval_nonneg for .mix 4 4 1
  ⟨[(244, -1)], 0⟩,
  -- 340 root lower column 246 · Q9ProfileRows.eval_nonneg for .mix 5 1 1
  ⟨[(246, -1)], 0⟩,
  -- 341 root lower column 247 · Q9ProfileRows.eval_nonneg for .mix 5 1 2
  ⟨[(247, -1)], 0⟩,
  -- 342 root lower column 248 · Q9ProfileRows.eval_nonneg for .mix 5 1 3
  ⟨[(248, -1)], 0⟩,
  -- 343 root lower column 249 · Q9ProfileRows.eval_nonneg for .mix 5 1 4
  ⟨[(249, -1)], 0⟩,
  -- 344 root lower column 251 · Q9ProfileRows.eval_nonneg for .mix 5 2 1
  ⟨[(251, -1)], 0⟩,
  -- 345 root lower column 252 · Q9ProfileRows.eval_nonneg for .mix 5 2 2
  ⟨[(252, -1)], 0⟩,
  -- 346 root lower column 253 · Q9ProfileRows.eval_nonneg for .mix 5 3 1
  ⟨[(253, -1)], 0⟩,
  -- 347 root lower column 254 · Q9ProfileRows.eval_nonneg for .mix 5 4 1
  ⟨[(254, -1)], 0⟩,
  -- 348 root lower column 256 · Q9ProfileRows.eval_nonneg for .mix 6 1 1
  ⟨[(256, -1)], 0⟩,
  -- 349 root lower column 257 · Q9ProfileRows.eval_nonneg for .mix 6 1 2
  ⟨[(257, -1)], 0⟩,
  -- 350 root lower column 258 · Q9ProfileRows.eval_nonneg for .mix 6 1 3
  ⟨[(258, -1)], 0⟩,
  -- 351 root lower column 259 · Q9ProfileRows.eval_nonneg for .mix 6 1 4
  ⟨[(259, -1)], 0⟩,
  -- 352 root lower column 261 · Q9ProfileRows.eval_nonneg for .mix 6 2 1
  ⟨[(261, -1)], 0⟩,
  -- 353 root lower column 262 · Q9ProfileRows.eval_nonneg for .mix 6 2 2
  ⟨[(262, -1)], 0⟩,
  -- 354 root lower column 263 · Q9ProfileRows.eval_nonneg for .mix 6 3 1
  ⟨[(263, -1)], 0⟩,
  -- 355 root lower column 264 · Q9ProfileRows.eval_nonneg for .mix 6 4 1
  ⟨[(264, -1)], 0⟩,
  -- 356 root lower column 265 · Q9ProfileRows.eval_nonneg for .mix 6 5 1
  ⟨[(265, -1)], 0⟩,
  -- 357 root lower column 266 · Q9ProfileRows.eval_nonneg for .mix 8 1 1
  ⟨[(266, -1)], 0⟩,
  -- 358 root lower column 267 · Q9ProfileRows.eval_nonneg for .mix 8 1 2
  ⟨[(267, -1)], 0⟩,
  -- 359 root lower column 268 · Q9ProfileRows.eval_nonneg for .mix 8 1 3
  ⟨[(268, -1)], 0⟩,
  -- 360 root lower column 269 · Q9ProfileRows.eval_nonneg for .mix 8 1 4
  ⟨[(269, -1)], 0⟩,
  -- 361 root lower column 271 · Q9ProfileRows.eval_nonneg for .mix 8 2 1
  ⟨[(271, -1)], 0⟩,
  -- 362 root lower column 272 · Q9ProfileRows.eval_nonneg for .mix 8 2 2
  ⟨[(272, -1)], 0⟩,
  -- 363 root lower column 273 · Q9ProfileRows.eval_nonneg for .mix 8 3 1
  ⟨[(273, -1)], 0⟩,
  -- 364 root lower column 274 · Q9ProfileRows.eval_nonneg for .mix 8 4 1
  ⟨[(274, -1)], 0⟩,
  -- 365 root lower column 276 · Q9ProfileRows.eval_nonneg for .mix 9 1 1
  ⟨[(276, -1)], 0⟩,
  -- 366 root lower column 277 · Q9ProfileRows.eval_nonneg for .mix 9 1 2
  ⟨[(277, -1)], 0⟩,
  -- 367 root lower column 278 · Q9ProfileRows.eval_nonneg for .mix 9 1 3
  ⟨[(278, -1)], 0⟩,
  -- 368 root lower column 279 · Q9ProfileRows.eval_nonneg for .mix 9 1 4
  ⟨[(279, -1)], 0⟩,
  -- 369 root lower column 281 · Q9ProfileRows.eval_nonneg for .mix 9 2 1
  ⟨[(281, -1)], 0⟩,
  -- 370 root lower column 282 · Q9ProfileRows.eval_nonneg for .mix 9 2 2
  ⟨[(282, -1)], 0⟩,
  -- 371 root lower column 283 · Q9ProfileRows.eval_nonneg for .mix 9 3 1
  ⟨[(283, -1)], 0⟩,
  -- 372 root lower column 286 · Q9ProfileRows.eval_nonneg for .mix 10 1 1
  ⟨[(286, -1)], 0⟩,
  -- 373 root lower column 287 · Q9ProfileRows.eval_nonneg for .mix 10 1 2
  ⟨[(287, -1)], 0⟩,
  -- 374 root lower column 288 · Q9ProfileRows.eval_nonneg for .mix 10 1 3
  ⟨[(288, -1)], 0⟩,
  -- 375 root lower column 289 · Q9ProfileRows.eval_nonneg for .mix 10 1 4
  ⟨[(289, -1)], 0⟩,
  -- 376 root lower column 291 · Q9ProfileRows.eval_nonneg for .mix 10 2 1
  ⟨[(291, -1)], 0⟩,
  -- 377 root lower column 292 · Q9ProfileRows.eval_nonneg for .mix 10 2 2
  ⟨[(292, -1)], 0⟩,
  -- 378 root lower column 293 · Q9ProfileRows.eval_nonneg for .mix 10 3 1
  ⟨[(293, -1)], 0⟩,
  -- 379 root lower column 296 · Q9ProfileRows.eval_nonneg for .mix 15 1 1
  ⟨[(296, -1)], 0⟩,
  -- 380 root lower column 297 · Q9ProfileRows.eval_nonneg for .mix 15 1 2
  ⟨[(297, -1)], 0⟩,
  -- 381 root lower column 298 · Q9ProfileRows.eval_nonneg for .mix 15 1 3
  ⟨[(298, -1)], 0⟩,
  -- 382 root lower column 299 · Q9ProfileRows.eval_nonneg for .mix 15 1 4
  ⟨[(299, -1)], 0⟩,
  -- 383 root lower column 301 · Q9ProfileRows.eval_nonneg for .mix 15 2 1
  ⟨[(301, -1)], 0⟩,
  -- 384 root lower column 302 · Q9ProfileRows.eval_nonneg for .mix 15 2 2
  ⟨[(302, -1)], 0⟩,
  -- 385 root lower column 303 · Q9ProfileRows.eval_nonneg for .mix 15 3 1
  ⟨[(303, -1)], 0⟩,
  -- 386 root lower column 304 · Q9ProfileRows.eval_nonneg for .mix 15 4 1
  ⟨[(304, -1)], 0⟩,
  -- 387 root upper column 11 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 11
  ⟨[(11, 1)], 0⟩,
  -- 388 root upper column 12 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 12
  ⟨[(12, 1)], 0⟩,
  -- 389 root upper column 13 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 13
  ⟨[(13, 1)], 0⟩,
  -- 390 root upper column 14 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 14
  ⟨[(14, 1)], 0⟩,
  -- 391 root upper column 16 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 0
  ⟨[(16, 1)], 0⟩,
  -- 392 root upper column 17 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 1
  ⟨[(17, 1)], 0⟩,
  -- 393 root upper column 18 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 2
  ⟨[(18, 1)], 0⟩,
  -- 394 root upper column 23 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 7
  ⟨[(23, 1)], 0⟩
]

private def node7 : Refutation 314 :=
  (.combination [
    (0, 34622), (1, 24066), (2, 16044), (3, 25580), (4, 48132), (6, 24191),
    (7, 10399), (11, 1212), (14, 345), (15, 345), (16, 3636), (18, 345),
    (19, 345), (20, 3636), (22, 345), (23, 345), (24, 3636), (27, 345),
    (28, 345), (29, 2424), (30, 2079), (33, 2079), (35, 2079), (38, 2079),
    (40, 2079), (43, 2079), (45, 867), (48, 867), (49, 1212), (50, 1212),
    (53, 345), (54, 345), (55, 1557), (57, 345), (58, 345), (59, 1557),
    (61, 345), (62, 345), (63, 1557), (65, 345), (66, 345), (67, 2424),
    (72, 867), (73, 2079), (76, 867), (77, 867), (78, 2079), (81, 867),
    (82, 867), (83, 2079), (84, 867), (85, 867), (89, 27917), (90, 5629),
    (91, 186), (92, 4158), (95, 2235), (96, 2511), (99, 5861), (100, 2235),
    (101, 2511), (104, 5861), (105, 2235), (106, 2511), (107, 2235), (108, 5861),
    (110, 2049), (111, 2049), (113, 2049), (114, 2049), (116, 2049), (117, 2049),
    (119, 2049), (120, 2049), (121, 3998), (123, 1647), (124, 1647), (126, 5805),
    (128, 1647), (129, 1647), (131, 5805), (133, 1647), (134, 1647), (136, 5805),
    (137, 1935), (138, 1935), (139, 288), (140, 288), (141, 12), (142, 11954),
    (143, 2109), (144, 2109), (145, 648), (146, 8316), (147, 2109), (148, 2109),
    (149, 648), (150, 8316), (151, 2109), (152, 2109), (153, 648), (154, 8316),
    (155, 2109), (156, 2109), (157, 360), (158, 8316), (159, 104982), (160, 2136),
    (162, 2290), (163, 237460), (164, 25580), (165, 45500), (167, 92628), (168, 14832),
    (169, 18468), (171, 100218), (172, 16044), (173, 19680), (175, 152361), (176, 24066),
    (177, 27702), (180, 207498), (181, 20156), (182, 19976), (183, 9718), (184, 1476),
    (185, 288), (186, 108), (188, 103641), (189, 10018), (190, 9838), (191, 4865),
    (192, 2326), (194, 2658), (196, 2322), (198, 2322), (200, 235776), (201, 26792),
    (202, 21950), (203, 7798), (204, 14544), (205, 2424), (207, 1728), (208, 288),
    (210, 15468), (211, 2578), (213, 17952), (214, 12234), (215, 5031), (216, 288),
    (217, 288), (220, 96), (221, 720), (222, 120), (231, 1500), (232, 7798),
    (233, 8992), (234, 2442), (236, 116), (238, 6453), (239, 2575), (241, 7192),
    (242, 606), (243, 4617), (244, 606), (247, 942), (257, 72), (258, 72),
    (260, 3228), (263, 1474), (264, 216), (268, 3626), (269, 9960), (271, 1818),
    (272, 5829), (286, 1212), (287, 2079), (288, 1212), (289, 1212), (290, 2079),
    (291, 1212), (292, 1212), (293, 2079), (311, 867), (312, 867), (314, 2235),
    (315, 2235), (316, 12), (317, 1863), (319, 1863), (321, 1863), (322, 276),
    (324, 288), (325, 276), (327, 288), (328, 276), (330, 76740), (331, 41200),
    (332, 5660), (334, 51160), (335, 15620), (336, 25580), (338, 59328), (339, 40860),
    (340, 22392), (341, 3924), (342, 44496), (343, 26028), (344, 29664), (345, 14832),
    (346, 48132), (347, 30270), (348, 12408), (350, 32088), (351, 14226), (352, 16044),
    (354, 48132), (355, 26259), (356, 4386), (358, 24066), (359, 2193), (363, 21596),
    (364, 11338), (365, 1080), (366, 540), (367, 11158), (368, 900), (369, 720),
    (371, 432), (372, 324), (373, 216), (374, 108), (375, 216), (376, 108),
    (378, 10162), (379, 5189), (380, 216), (381, 108), (382, 5081), (383, 108),
    (385, 41012), (386, 26860), (387, 12708), (388, 6354), (389, 25246), (390, 11094),
    (391, 9480), (392, 11196), (393, 5038), (394, 5883), (395, 6414), (396, 6414),
    (397, 11931), (398, 15656), (399, 17946), (400, 22466)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node7_checked : check (⟨[(230, 1)], 0⟩ :: ⟨[(264, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: rows) node7 = true :=
  by decide +kernel

private def node8 : Refutation 314 :=
  (.combination [
    (0, 18), (6, 2), (7, 1), (89, 2), (90, 1), (159, 9),
    (161, 1), (162, 1), (163, 21), (164, 2), (165, 2), (166, 1),
    (171, 21), (172, 2), (173, 2), (174, 1), (175, 21), (176, 2),
    (177, 2), (178, 1), (179, 1), (180, 21), (181, 2), (182, 2),
    (183, 1), (184, 21), (185, 2), (186, 2), (187, 1), (188, 21),
    (189, 2), (190, 2), (191, 1), (193, 1), (197, 1), (199, 1),
    (200, 21), (201, 2), (202, 2), (203, 1), (206, 6), (208, 1),
    (209, 6), (211, 1), (212, 6), (215, 1), (232, 1), (330, 2),
    (331, 1), (334, 1), (346, 2), (347, 1), (350, 1), (354, 2),
    (355, 1), (358, 1), (363, 2), (364, 1), (367, 1), (371, 2),
    (372, 1), (375, 1), (378, 2), (379, 1), (382, 1), (385, 2),
    (386, 1), (389, 1), (398, 1), (399, 1), (400, 1)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node8_checked : check (⟨[(230, -1)], -1⟩ :: ⟨[(264, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: rows) node8 = true :=
  by decide +kernel

private def node6 : Refutation 314 :=
  .split 230 0 node7 node8

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node6_checked : check (⟨[(264, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: rows) node6 = true :=
  Bool.and_eq_true_iff.mpr ⟨node7_checked, node8_checked⟩

private def node9 : Refutation 314 :=
  (.combination [
    (0, 464442), (1, 89478), (2, 89478), (5, 90252), (6, 39234), (12, 258),
    (13, 258), (14, 258), (17, 258), (18, 258), (21, 258), (22, 258),
    (26, 258), (27, 258), (30, 258), (31, 258), (35, 258), (36, 258),
    (40, 258), (41, 258), (45, 258), (46, 258), (50, 768), (66, 768),
    (75, 768), (80, 768), (84, 768), (88, 118476), (90, 2688), (91, 30084),
    (92, 233), (93, 233), (94, 19461), (95, 19461), (96, 233), (97, 233),
    (98, 16773), (99, 19461), (100, 19461), (101, 233), (102, 233), (103, 16773),
    (104, 19461), (105, 19461), (106, 17006), (107, 17006), (109, 17006), (110, 17006),
    (112, 17006), (113, 17006), (115, 17006), (116, 17006), (118, 17006), (119, 14318),
    (120, 2688), (122, 10390), (123, 10390), (125, 40707), (127, 10390), (128, 10390),
    (130, 40707), (132, 10390), (133, 10390), (135, 40707), (136, 13078), (137, 13078),
    (138, 2688), (139, 2688), (140, 2688), (141, 60168), (142, 13078), (143, 13078),
    (144, 5376), (145, 60168), (146, 13078), (147, 13078), (148, 5376), (149, 60168),
    (150, 13078), (151, 13078), (152, 5376), (153, 60168), (154, 13078), (155, 13078),
    (156, 2688), (157, 57480), (158, 388200), (159, 13024), (160, 774), (161, 18787),
    (162, 887478), (163, 89478), (164, 169494), (166, 784806), (167, 71178), (168, 151194),
    (170, 887478), (171, 89478), (172, 169494), (174, 1019298), (175, 89478), (176, 169494),
    (178, 26851), (179, 481182), (180, 54584), (181, 51638), (182, 18712), (183, 55974),
    (184, 11784), (185, 8838), (187, 434247), (188, 47810), (189, 44864), (190, 18013),
    (191, 4856), (193, 3878), (194, 8372), (197, 39234), (199, 603207), (200, 66242),
    (201, 55616), (202, 24541), (203, 134916), (204, 22486), (206, 61416), (207, 10236),
    (208, 169494), (210, 28249), (212, 108078), (214, 18013), (215, 11784), (216, 11784),
    (218, 10212), (219, 5630), (220, 11784), (221, 1964), (224, 4644), (225, 774),
    (230, 17834), (231, 9150), (233, 39234), (235, 21221), (239, 13157), (243, 9150),
    (245, 9150), (252, 9150), (258, 768), (259, 4224), (263, 2688), (266, 40008),
    (268, 40008), (269, 30858), (270, 40008), (280, 25482), (281, 2688), (294, 516),
    (296, 516), (298, 516), (299, 516), (301, 516), (305, 516), (309, 516),
    (312, 516), (313, 16773), (314, 16773), (316, 14085), (317, 2688), (318, 14085),
    (319, 2688), (320, 14085), (323, 2688), (326, 2688), (329, 268434), (330, 138948),
    (331, 9462), (333, 178956), (334, 49470), (335, 89478), (337, 284712), (338, 164376),
    (339, 44040), (340, 16278), (341, 213534), (342, 93198), (343, 142356), (344, 71178),
    (345, 268434), (346, 138948), (347, 9462), (349, 178956), (350, 49470), (351, 89478),
    (353, 677976), (354, 508482), (355, 338988), (356, 169494), (357, 597648), (358, 428154),
    (359, 517320), (361, 374964), (362, 94280), (363, 61354), (364, 28428), (365, 14214),
    (366, 58408), (367, 25482), (368, 22536), (369, 5376), (370, 35352), (371, 26514),
    (372, 17676), (373, 8838), (374, 23568), (375, 14730), (376, 11784), (377, 71378),
    (378, 44527), (379, 17676), (380, 8838), (381, 41581), (382, 14730), (383, 11784),
    (384, 75218), (385, 44143), (386, 13068), (387, 6534), (388, 37741), (389, 6666),
    (390, 264), (392, 17408), (393, 15662), (394, 12552), (395, 51786), (396, 91105),
    (397, 95628), (398, 113641), (399, 119017)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node9_checked : check (⟨[(264, -1)], -1⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: rows) node9 = true :=
  by decide +kernel

private def node5 : Refutation 314 :=
  .split 264 0 node6 node9

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node5_checked : check (⟨[(255, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: rows) node5 = true :=
  Bool.and_eq_true_iff.mpr ⟨node6_checked, node9_checked⟩

private def node10 : Refutation 314 :=
  (.combination [
    (0, 2789163), (1, 309432), (2, 207498), (4, 324300), (5, 142650), (11, 4956),
    (12, 4956), (13, 4956), (16, 4956), (17, 4956), (20, 4956), (21, 4956),
    (25, 4956), (26, 4956), (29, 4956), (30, 4956), (34, 4956), (35, 4956),
    (39, 4956), (40, 4956), (44, 4956), (45, 4956), (49, 1800), (65, 1800),
    (74, 1800), (79, 1800), (83, 1800), (87, 375939), (88, 62361), (89, 6300),
    (90, 74694), (93, 54231), (94, 54231), (97, 81909), (98, 54231), (99, 54231),
    (102, 81909), (103, 54231), (104, 54231), (105, 47931), (106, 81909), (108, 47931),
    (109, 47931), (111, 47931), (112, 47931), (114, 47931), (115, 47931), (117, 47931),
    (118, 41631), (119, 40278), (121, 20463), (122, 20463), (124, 95157), (126, 20463),
    (127, 20463), (129, 95157), (131, 20463), (132, 20463), (134, 95157), (135, 26763),
    (136, 26763), (137, 6300), (138, 6300), (139, 6300), (140, 183366), (141, 26763),
    (142, 26763), (143, 12600), (144, 149388), (145, 26763), (146, 26763), (147, 12600),
    (148, 149388), (149, 26763), (150, 26763), (151, 12600), (152, 149388), (153, 26763),
    (154, 26763), (155, 6300), (156, 143088), (157, 1395894), (158, 56242), (159, 14868),
    (160, 65835), (161, 3277056), (162, 309432), (163, 621666), (165, 2057478), (166, 173520),
    (167, 383820), (169, 3654039), (170, 443775), (171, 519732), (172, 67956), (173, 2206749),
    (174, 207498), (175, 417798), (177, 106551), (178, 2424480), (179, 257660), (180, 247910),
    (181, 103030), (182, 185250), (183, 39000), (184, 29250), (186, 1255557), (187, 140934),
    (188, 131184), (189, 50967), (192, 2450), (193, 38924), (194, 142650), (198, 3180000),
    (199, 329700), (200, 301950), (201, 139050), (202, 303828), (203, 50638), (204, 55584),
    (206, 9264), (207, 361386), (209, 60231), (210, 94356), (212, 409392), (213, 83958),
    (214, 39000), (217, 23100), (218, 10350), (219, 39000), (220, 6500), (222, 918000),
    (224, 153000), (225, 39000), (227, 23100), (228, 10350), (229, 33320), (230, 67956),
    (231, 142650), (236, 91683), (240, 50967), (241, 16989), (248, 44781), (249, 44781),
    (257, 1800), (258, 9900), (262, 6300), (266, 33978), (267, 157518), (268, 89562),
    (270, 106551), (279, 76962), (280, 6300), (293, 9912), (295, 9912), (297, 9912),
    (298, 9912), (300, 9912), (304, 9912), (308, 9912), (311, 9912), (312, 47931),
    (313, 47931), (315, 41631), (316, 6300), (317, 41631), (318, 6300), (319, 41631),
    (322, 6300), (325, 6300), (328, 928296), (329, 464148), (331, 8406), (332, 618864),
    (333, 154716), (334, 309432), (336, 694080), (337, 399822), (338, 105564), (339, 79992),
    (340, 520560), (341, 226302), (342, 347040), (343, 173520), (344, 1671192), (345, 1219416),
    (346, 767640), (347, 383820), (348, 1295373), (349, 843597), (350, 919554), (351, 611691),
    (352, 622494), (353, 311247), (355, 8406), (356, 414996), (357, 103749), (358, 207498),
    (361, 373460), (362, 228580), (363, 83700), (364, 41850), (365, 218830), (366, 73950),
    (367, 64200), (368, 12600), (369, 117000), (370, 87750), (371, 58500), (372, 29250),
    (373, 78000), (374, 48750), (375, 39000), (376, 218934), (377, 138717), (378, 58500),
    (379, 29250), (380, 128967), (381, 48750), (382, 39000), (383, 373500), (384, 210600),
    (385, 47700), (386, 23850), (387, 192750), (388, 29850), (389, 12000), (391, 40800),
    (392, 41450), (393, 183450), (394, 40800), (395, 225607), (396, 266142), (397, 317109),
    (398, 351525)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node10_checked : check (⟨[(255, -1)], -1⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: rows) node10 = true :=
  by decide +kernel

private def node4 : Refutation 314 :=
  .split 255 0 node5 node10

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node4_checked : check (⟨[(235, 1)], 0⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: rows) node4 = true :=
  Bool.and_eq_true_iff.mpr ⟨node5_checked, node10_checked⟩

private def node11 : Refutation 314 :=
  (.combination [
    (0, 53392), (2, 64), (3, 3664), (4, 1108), (8, 298), (9, 298),
    (11, 426), (12, 426), (13, 724), (14, 724), (15, 426), (16, 426),
    (17, 724), (18, 724), (19, 426), (20, 426), (21, 724), (22, 724),
    (23, 298), (25, 426), (31, 298), (36, 298), (41, 298), (43, 128),
    (46, 128), (47, 128), (48, 724), (52, 298), (56, 298), (60, 298),
    (64, 596), (69, 298), (70, 298), (73, 298), (74, 298), (75, 298),
    (78, 298), (79, 298), (80, 298), (81, 298), (82, 298), (86, 3664),
    (87, 1076), (88, 378), (89, 378), (92, 378), (93, 378), (96, 727),
    (97, 378), (98, 378), (101, 727), (102, 378), (103, 378), (104, 378),
    (105, 727), (109, 378), (112, 378), (115, 378), (118, 1105), (123, 378),
    (128, 378), (133, 378), (139, 1105), (140, 378), (141, 378), (142, 756),
    (143, 756), (144, 378), (145, 378), (146, 756), (147, 756), (148, 378),
    (149, 378), (150, 756), (151, 756), (152, 378), (153, 378), (154, 756),
    (155, 756), (156, 14976), (157, 2386), (158, 2386), (159, 2386), (160, 34143),
    (161, 5965), (162, 5845), (164, 38472), (165, 3664), (166, 3664), (167, 1832),
    (168, 34440), (169, 3280), (170, 3280), (171, 1640), (172, 34440), (173, 3280),
    (174, 3280), (175, 1640), (177, 38472), (178, 3664), (179, 3664), (180, 1832),
    (181, 38472), (182, 3664), (183, 3664), (184, 1832), (185, 38472), (186, 3664),
    (187, 3664), (188, 1832), (189, 1044), (191, 1890), (192, 320), (193, 2018),
    (195, 2018), (197, 37062), (198, 4558), (199, 3286), (200, 938), (215, 15336),
    (217, 2556), (238, 192), (239, 192), (244, 424), (245, 469), (246, 1193),
    (257, 848), (258, 128), (259, 724), (263, 128), (264, 128), (265, 349),
    (270, 32), (272, 506), (273, 506), (274, 506), (275, 554), (276, 554),
    (277, 554), (280, 724), (281, 724), (283, 128), (286, 128), (289, 128),
    (292, 128), (294, 128), (296, 128), (297, 128), (308, 298), (309, 298),
    (311, 378), (312, 378), (327, 22333), (328, 16488), (329, 10643), (330, 4798),
    (331, 16368), (332, 10523), (333, 10403), (334, 4438), (335, 3664), (336, 1832),
    (339, 1832), (343, 3280), (344, 1640), (347, 1640), (351, 3280), (352, 1640),
    (355, 1640), (360, 3664), (361, 1832), (364, 1832), (368, 3664), (369, 1832),
    (372, 1832), (375, 3664), (376, 1832), (379, 1832), (382, 7516), (383, 5168),
    (384, 2820), (385, 1410), (386, 4744), (387, 2396), (388, 1972), (389, 2682),
    (390, 3216), (391, 1730), (392, 2156), (393, 2156), (394, 2034), (395, 2761),
    (396, 2761), (397, 4001)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node11_checked : check (⟨[(235, -1)], -1⟩ :: ⟨[(265, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: rows) node11 = true :=
  by decide +kernel

private def node3 : Refutation 314 :=
  .split 235 0 node4 node11

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node3_checked : check (⟨[(265, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: rows) node3 = true :=
  Bool.and_eq_true_iff.mpr ⟨node4_checked, node11_checked⟩

private def node12 : Refutation 314 :=
  (.combination [
    (0, 5985841), (2, 1013666), (3, 486787), (4, 2548), (5, 2548), (6, 2548),
    (7, 2548), (9, 32506), (10, 32506), (11, 35054), (12, 3966), (14, 32506),
    (15, 35054), (16, 3966), (18, 32506), (19, 35054), (23, 32506), (24, 35054),
    (27, 28540), (28, 31088), (32, 28540), (33, 31088), (37, 28540), (38, 35054),
    (42, 32506), (43, 35054), (46, 3966), (47, 2808), (48, 2548), (51, 637),
    (52, 2548), (55, 3822), (56, 2548), (59, 3822), (60, 2548), (63, 2808),
    (64, 3185), (65, 637), (66, 3185), (67, 3185), (70, 6370), (71, 3822),
    (75, 6370), (76, 3822), (81, 2808), (82, 6370), (83, 6370), (84, 2548),
    (85, 1009376), (86, 463673), (87, 7280), (88, 62810), (91, 62810), (92, 62810),
    (95, 63414), (96, 62810), (97, 62810), (100, 63414), (101, 62810), (102, 62810),
    (103, 54256), (104, 63414), (106, 55530), (107, 55530), (109, 55530), (110, 55530),
    (112, 55530), (113, 55530), (115, 55530), (116, 46976), (117, 15164), (122, 62810),
    (127, 62810), (132, 62810), (133, 8554), (134, 8554), (135, 8554), (136, 8554),
    (137, 8554), (138, 134778), (139, 7280), (140, 7280), (141, 14560), (142, 125620),
    (143, 7280), (144, 7280), (145, 14560), (146, 125620), (147, 7280), (148, 7280),
    (149, 14560), (150, 125620), (151, 7280), (152, 7280), (153, 6006), (154, 117066),
    (155, 4489237), (156, 270394), (157, 267750), (158, 268411), (159, 4313601), (160, 269072),
    (161, 552542), (162, 84671), (163, 4329609), (164, 286919), (165, 532856), (166, 101148),
    (167, 2231280), (168, 82640), (169, 330560), (171, 10854174), (172, 1170017), (173, 1175966),
    (174, 422703), (175, 267750), (176, 10372287), (177, 1021310), (178, 1009376), (179, 478233),
    (180, 5709678), (181, 569920), (182, 557986), (183, 261092), (184, 10449273), (185, 1021310),
    (186, 1009376), (187, 486787), (188, 2912), (191, 163958), (194, 485513), (196, 10444047),
    (197, 1029734), (198, 993542), (199, 481171), (200, 15864), (201, 2644), (205, 3966),
    (207, 661), (213, 47736), (216, 7956), (217, 47736), (218, 7956), (219, 47736),
    (221, 51324), (222, 16510), (224, 3012138), (226, 502023), (228, 321555), (229, 162885),
    (230, 62810), (231, 98504), (233, 323538), (237, 324199), (248, 80657), (250, 84623),
    (255, 5356), (256, 12896), (260, 8554), (264, 9158), (265, 183740), (266, 161314),
    (267, 165280), (270, 1983), (274, 65466), (275, 65466), (276, 65466), (277, 152138),
    (278, 8554), (281, 3966), (282, 3966), (283, 3329), (284, 3966), (285, 3966),
    (286, 144), (287, 3966), (288, 3966), (289, 144), (291, 70108), (293, 70108),
    (295, 70108), (296, 70108), (297, 637), (298, 66779), (299, 3185), (300, 1014),
    (301, 3822), (302, 69964), (303, 1014), (304, 3185), (305, 3822), (306, 73930),
    (309, 67560), (310, 54256), (311, 54256), (313, 48250), (314, 8554), (315, 48250),
    (316, 8554), (317, 48250), (320, 8554), (323, 8554), (326, 568262), (327, 284131),
    (329, 351760), (330, 383861), (331, 99730), (332, 199460), (333, 99730), (334, 540788),
    (335, 270394), (337, 314696), (338, 355017), (339, 84623), (340, 169246), (341, 84623),
    (342, 330560), (343, 165280), (345, 330560), (346, 247920), (347, 82640), (348, 165280),
    (349, 82640), (350, 2167646), (351, 1414383), (352, 661120), (353, 330560), (354, 1420332),
    (355, 667069), (356, 673018), (357, 348407), (359, 1168106), (360, 636963), (361, 105820),
    (362, 52910), (363, 625029), (364, 93886), (365, 81952), (366, 17108), (367, 665392),
    (368, 368498), (369, 71604), (370, 35802), (371, 356564), (372, 59670), (373, 47736),
    (374, 1116782), (375, 594193), (376, 71604), (377, 35802), (378, 582259), (379, 59670),
    (380, 47736), (381, 1087142), (382, 574771), (383, 62400), (384, 31200), (385, 551475),
    (386, 39104), (387, 15808), (389, 48360), (390, 58565), (391, 61750), (392, 547263),
    (393, 221492), (394, 282262), (395, 282923), (396, 274982)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node12_checked : check (⟨[(265, -1)], -1⟩ :: ⟨[(224, 1)], 24⟩ :: rows) node12 = true :=
  by decide +kernel

private def node2 : Refutation 314 :=
  .split 265 0 node3 node12

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node2_checked : check (⟨[(224, 1)], 24⟩ :: rows) node2 = true :=
  Bool.and_eq_true_iff.mpr ⟨node3_checked, node12_checked⟩

private def node13 : Refutation 314 :=
  (.combination [
    (0, 59892), (1, 84798), (2, 30996), (3, 910), (4, 910), (5, 910),
    (8, 8512), (9, 8512), (10, 9422), (13, 8512), (14, 9422), (17, 8512),
    (18, 9422), (22, 8512), (23, 9422), (26, 7602), (27, 8512), (31, 7602),
    (32, 8512), (36, 7602), (37, 8512), (41, 7602), (42, 8512), (46, 308),
    (47, 910), (51, 910), (55, 910), (59, 910), (62, 308), (63, 910),
    (65, 455), (66, 455), (69, 1365), (70, 455), (71, 763), (74, 1365),
    (75, 455), (76, 763), (80, 1218), (81, 1365), (82, 1365), (84, 61992),
    (85, 30996), (86, 6384), (90, 6384), (91, 6384), (94, 1456), (95, 6384),
    (96, 6384), (99, 1456), (100, 6384), (101, 6384), (103, 1456), (104, 6384),
    (107, 6384), (110, 6384), (113, 6384), (116, 7840), (117, 6384), (120, 6384),
    (122, 6384), (125, 6384), (127, 6384), (130, 6384), (134, 6384), (135, 6384),
    (136, 6384), (137, 1456), (140, 12768), (144, 12768), (148, 12768), (152, 6384),
    (154, 285348), (155, 59262), (156, 59262), (157, 59262), (158, 651462), (159, 59262),
    (160, 66360), (161, 28084), (162, 650916), (163, 61992), (164, 61992), (165, 30996),
    (166, 628866), (167, 59892), (168, 59892), (169, 29946), (170, 596526), (171, 56812),
    (172, 56812), (173, 28406), (174, 52892), (175, 717420), (176, 90192), (177, 81144),
    (178, 24612), (179, 772212), (180, 87528), (181, 81144), (182, 30996), (183, 772212),
    (184, 87528), (185, 81144), (186, 30996), (187, 30996), (189, 30996), (191, 29946),
    (193, 28406), (195, 769482), (196, 91182), (197, 68376), (198, 27650), (211, 25536),
    (212, 8316), (215, 5642), (216, 5112), (217, 852), (220, 26460), (221, 4410),
    (222, 17220), (225, 2870), (236, 1050), (237, 2590), (240, 1820), (250, 888),
    (251, 888), (254, 2128), (255, 9730), (258, 25354), (259, 4608), (260, 25536),
    (261, 25536), (262, 25536), (263, 1456), (264, 4004), (273, 21882), (274, 21882),
    (275, 21882), (276, 19152), (281, 1820), (282, 910), (284, 1820), (285, 455),
    (287, 1820), (288, 455), (289, 910), (290, 18844), (291, 455), (292, 18844),
    (293, 455), (294, 18844), (295, 18844), (296, 910), (297, 17934), (298, 455),
    (300, 1365), (301, 18389), (303, 455), (304, 1365), (305, 18389), (308, 17024),
    (318, 6384), (319, 6384), (321, 6384), (322, 6384), (324, 6384), (325, 68544),
    (326, 34272), (328, 5824), (329, 37366), (330, 3094), (331, 6188), (332, 3094),
    (333, 61992), (334, 30996), (337, 30996), (341, 59892), (342, 29946), (345, 29946),
    (349, 56812), (350, 28406), (353, 28406), (358, 176904), (359, 120372), (360, 63840),
    (361, 31920), (362, 111324), (363, 54792), (364, 45744), (365, 4776), (366, 138600),
    (367, 88452), (368, 38304), (369, 19152), (370, 82068), (371, 31920), (372, 25536),
    (373, 138600), (374, 88452), (375, 38304), (376, 19152), (377, 82068), (378, 31920),
    (379, 25536), (380, 107604), (381, 66878), (382, 26152), (383, 13076), (384, 53802),
    (385, 13076), (387, 3038), (388, 56840), (389, 57442), (390, 57610), (391, 56070),
    (392, 15498), (393, 16954), (394, 16954), (395, 9660)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node13_checked : check (⟨[(224, -1)], -25⟩ :: rows) node13 = true :=
  by decide +kernel

private def certificate : Refutation 314 :=
  .split 224 24 node2 node13

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem checked : check (rows) certificate = true :=
  Bool.and_eq_true_iff.mpr ⟨node2_checked, node13_checked⟩

private theorem no_profile (x : Fin 314 → ℤ) (h : ∀ r ∈ rows, lhs x r ≤ r.rhs) : False :=
  false_of_checked x rows certificate checked h

open D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
open Q9DisconnectedRowCatalogue

def layout : Bool → Finset Q9MonochromaticProfiles.Mask
  | false => {0, 1, 2, 7}
  | true => {11, 12, 13, 14}

private def exposures : List (Bool × Q9MonochromaticProfiles.Mask) := [(false, 0), (false, 1), (false, 2), (false, 7), (true, 11), (true, 12), (true, 13), (true, 14)]

private def columns : Vector Q9ProfileRows.Variable 314 :=
  ⟨profileColumns layout exposures, by decide +kernel⟩

private def specs : List Spec := [
  .chosenSum false true,
  .oppositeSum false true,
  .freeSum false true,
  .edgeSum false 0 true,
  .edgeSum false 1 true,
  .edgeSum false 2 true,
  .edgeSum false 3 true,
  .edgeSum false 3 false,
  .chosenDegree false 0 false,
  .oppositeDegree false 0 true,
  .edgeTarget false 0 2,
  .edgeTarget false 0 3,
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
  .edgeSource false 3 2,
  .chosenDegree false 4 true,
  .chosenDegree false 4 false,
  .oppositeDegree false 4 true,
  .oppositeDegree false 4 false,
  .edgeTarget false 4 3,
  .chosenDegree false 5 true,
  .chosenDegree false 5 false,
  .oppositeDegree false 5 true,
  .oppositeDegree false 5 false,
  .edgeTarget false 5 3,
  .chosenDegree false 6 true,
  .chosenDegree false 6 false,
  .oppositeDegree false 6 true,
  .oppositeDegree false 6 false,
  .edgeTarget false 6 3,
  .chosenDegree false 7 true,
  .chosenDegree false 7 false,
  .oppositeDegree false 7 true,
  .oppositeDegree false 7 false,
  .edgeTarget false 7 0,
  .edgeTarget false 7 1,
  .edgeTarget false 7 3,
  .chosenDegree false 8 true,
  .chosenDegree false 8 false,
  .oppositeDegree false 8 true,
  .edgeTarget false 8 2,
  .chosenDegree false 9 true,
  .chosenDegree false 9 false,
  .oppositeDegree false 9 true,
  .edgeTarget false 9 2,
  .chosenDegree false 10 true,
  .chosenDegree false 10 false,
  .oppositeDegree false 10 true,
  .edgeTarget false 10 2,
  .chosenDegree false 11 true,
  .chosenDegree false 11 false,
  .oppositeDegree false 11 true,
  .edgeSource false 11 2,
  .chosenDegree false 12 true,
  .oppositeDegree false 12 false,
  .edgeSource false 12 0,
  .edgeSource false 12 1,
  .edgeSource false 12 2,
  .edgeSource false 12 3,
  .chosenDegree false 13 true,
  .oppositeDegree false 13 false,
  .edgeSource false 13 1,
  .edgeSource false 13 2,
  .edgeSource false 13 3,
  .chosenDegree false 14 true,
  .oppositeDegree false 14 false,
  .edgeSource false 14 0,
  .edgeSource false 14 2,
  .edgeSource false 14 3,
  .chosenDegree false 15 true,
  .oppositeDegree false 15 false,
  .edgeTarget false 15 0,
  .edgeTarget false 15 1,
  .edgeTarget false 15 2,
  .chosenSum true true,
  .oppositeSum true true,
  .edgeSum true 2 true,
  .edgeSum true 3 true,
  .chosenDegree true 0 true,
  .oppositeDegree true 0 false,
  .edgeSource true 0 2,
  .edgeSource true 0 3,
  .chosenDegree true 1 true,
  .oppositeDegree true 1 false,
  .edgeSource true 1 1,
  .edgeSource true 1 2,
  .edgeSource true 1 3,
  .chosenDegree true 2 true,
  .oppositeDegree true 2 false,
  .edgeSource true 2 0,
  .edgeSource true 2 2,
  .edgeSource true 2 3,
  .chosenDegree true 3 true,
  .oppositeDegree true 3 false,
  .edgeTarget true 3 2,
  .chosenDegree true 4 true,
  .oppositeDegree true 4 false,
  .edgeTarget true 4 2,
  .chosenDegree true 5 true,
  .oppositeDegree true 5 false,
  .edgeTarget true 5 2,
  .chosenDegree true 6 true,
  .oppositeDegree true 6 false,
  .edgeTarget true 6 2,
  .chosenDegree true 7 true,
  .oppositeDegree true 7 false,
  .edgeSource true 7 2,
  .chosenDegree true 8 true,
  .chosenDegree true 8 false,
  .oppositeDegree true 8 true,
  .oppositeDegree true 8 false,
  .edgeTarget true 8 3,
  .chosenDegree true 9 true,
  .chosenDegree true 9 false,
  .oppositeDegree true 9 true,
  .oppositeDegree true 9 false,
  .edgeTarget true 9 3,
  .chosenDegree true 10 true,
  .chosenDegree true 10 false,
  .oppositeDegree true 10 true,
  .oppositeDegree true 10 false,
  .edgeTarget true 10 3,
  .chosenDegree true 11 false,
  .oppositeDegree true 11 true,
  .edgeTarget true 11 0,
  .edgeTarget true 11 1,
  .edgeTarget true 11 2,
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
  .edgeSource true 15 2,
  .edgeTarget true 15 3,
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
  .exposedJoint true 11,
  .totalCap 12,
  .exposedJoint true 12,
  .totalCap 13,
  .exposedJoint true 13,
  .totalCap 14,
  .exposedJoint true 14,
  .mixedOneHot 15 false,
  .mixedChosen false 15 false,
  .mixedChosen true 15 false,
  .mixedOpposite 15,
  .exposureLink false 0 2,
  .exposureCap false 0,
  .exposureLink false 1 1,
  .exposureLink false 1 2,
  .exposureCap false 1,
  .exposureLink false 2 0,
  .exposureLink false 2 2,
  .exposureCap false 2,
  .exposureLink false 7 2,
  .exposureLink false 7 1,
  .exposureLink false 7 0,
  .exposureCap false 7,
  .exposureLink true 11 1,
  .exposureLink true 11 0,
  .exposureLink true 11 3,
  .exposureLink true 11 2,
  .exposureCap true 11,
  .exposureLink true 12 2,
  .exposureCap true 12,
  .exposureLink true 13 2,
  .exposureLink true 13 3,
  .exposureLink true 13 1,
  .exposureCap true 13,
  .exposureLink true 14 2,
  .exposureLink true 14 3,
  .exposureLink true 14 0,
  .exposureCap true 14,
  .midpointJoint 0 12 8 3 2,
  .midpointJoint 0 12 4 2 3,
  .midpointJoint 1 11 9 3 1,
  .midpointJoint 1 13 9 3 2,
  .midpointJoint 1 13 5 2 3,
  .midpointJoint 2 11 10 3 0,
  .midpointJoint 2 11 3 0 3,
  .midpointJoint 2 14 10 3 2,
  .midpointJoint 2 14 6 2 3,
  .midpointJoint 7 11 15 3 2,
  .midpointJoint 7 13 5 1 3,
  .midpointJoint 7 14 6 0 3,
  .crossOpposite false 7 0,
  .crossOpposite false 7 1,
  .edgeOverlap false 7 2,
  .crossOpposite false 7 2,
  .crossOpposite false 7 3,
  .mixedFree false 3,
  .mixedFiveOpposite false 3,
  .mixedFree false 5,
  .mixedFiveOpposite false 5,
  .mixedFree false 6,
  .receiver false 6,
  .mixedFiveOpposite false 6,
  .mixedFree false 8,
  .mixedFiveOpposite false 8,
  .receiver false 9,
  .receiver false 10,
  .mixedFree false 15,
  .receiver false 15,
  .exposedFree false 7 0,
  .exposedForeign false 7 0,
  .crossOpposite true 11 3,
  .crossOpposite true 12 2,
  .crossOpposite true 12 3,
  .crossOpposite true 13 3,
  .crossOpposite true 14 3,
  .mixedFree true 3,
  .receiver true 3,
  .receiver true 4,
  .receiver true 5,
  .receiver true 6,
  .exposedForeign true 11 0,
  .chosenLowerMixed false 4,
  .nonneg (.opposite false 12),
  .nonneg (.opposite false 13),
  .nonneg (.opposite false 14),
  .nonneg (.opposite true 0),
  .nonneg (.opposite true 1),
  .nonneg (.opposite true 2),
  .nonneg (.opposite true 7),
  .nonneg (.free true 7),
  .nonneg (.edge false 3 0),
  .nonneg (.edge false 3 1),
  .nonneg (.edge false 4 1),
  .nonneg (.edge false 4 2),
  .nonneg (.edge false 4 3),
  .nonneg (.edge false 5 1),
  .nonneg (.edge false 5 2),
  .nonneg (.edge false 5 3),
  .nonneg (.edge false 6 0),
  .nonneg (.edge false 6 2),
  .nonneg (.edge false 6 3),
  .nonneg (.edge false 8 2),
  .nonneg (.edge false 8 3),
  .nonneg (.edge false 9 2),
  .nonneg (.edge false 9 3),
  .nonneg (.edge false 10 2),
  .nonneg (.edge false 10 3),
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
  .nonneg (.edge false 15 3),
  .nonneg (.edge true 3 0),
  .nonneg (.edge true 3 1),
  .nonneg (.edge true 3 3),
  .nonneg (.edge true 4 2),
  .nonneg (.edge true 5 1),
  .nonneg (.edge true 5 2),
  .nonneg (.edge true 6 0),
  .nonneg (.edge true 6 2),
  .nonneg (.edge true 8 2),
  .nonneg (.edge true 8 3),
  .nonneg (.edge true 9 1),
  .nonneg (.edge true 9 2),
  .nonneg (.edge true 9 3),
  .nonneg (.edge true 10 0),
  .nonneg (.edge true 10 2),
  .nonneg (.edge true 10 3),
  .nonneg (.mix 3 1 1),
  .nonneg (.mix 3 1 2),
  .nonneg (.mix 3 1 3),
  .nonneg (.mix 3 1 4),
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
  .nonneg (.mix 5 4 1),
  .nonneg (.mix 6 1 1),
  .nonneg (.mix 6 1 2),
  .nonneg (.mix 6 1 3),
  .nonneg (.mix 6 1 4),
  .nonneg (.mix 6 2 1),
  .nonneg (.mix 6 2 2),
  .nonneg (.mix 6 3 1),
  .nonneg (.mix 6 4 1),
  .nonneg (.mix 6 5 1),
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
  .nonneg (.mix 10 1 1),
  .nonneg (.mix 10 1 2),
  .nonneg (.mix 10 1 3),
  .nonneg (.mix 10 1 4),
  .nonneg (.mix 10 2 1),
  .nonneg (.mix 10 2 2),
  .nonneg (.mix 10 3 1),
  .nonneg (.mix 15 1 1),
  .nonneg (.mix 15 1 2),
  .nonneg (.mix 15 1 3),
  .nonneg (.mix 15 1 4),
  .nonneg (.mix 15 2 1),
  .nonneg (.mix 15 2 2),
  .nonneg (.mix 15 3 1),
  .nonneg (.mix 15 4 1),
  .chosenZero false 11,
  .chosenZero false 12,
  .chosenZero false 13,
  .chosenZero false 14,
  .chosenZero true 0,
  .chosenZero true 1,
  .chosenZero true 2,
  .chosenZero true 7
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

end Q9DisconnectedEightReplay54
