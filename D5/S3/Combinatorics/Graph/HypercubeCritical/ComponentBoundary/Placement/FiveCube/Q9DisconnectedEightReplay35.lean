/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9DisconnectedEightReplay35
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact integer refutation for a disconnected eight-pure representative. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9IntegerProfileReplay
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9DisconnectedRowCatalogue

-- Generated from disconnected-exact.jsonl line 35 by generate.py.
-- Pure false masks [0, 1, 2, 4, 7] and pure true masks [11, 13, 14].
-- Row comments name the source and its explicit colour, mask and axis arguments.
-- Lean checks the annotations against the exact sparse rows and layout.

/-! Verified row and integer certificates for a transverse orbit representative. -/

set_option autoImplicit false

namespace Q9DisconnectedEightReplay35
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
  -- 11 matrix[58] upper · Q9ProfileRows.edge_target(false, 2, 3)
  ⟨[(42, -1), (107, 1)], 0⟩,
  -- 12 matrix[61] upper · Q9ProfileRows.chosen_degree(false, 3) [equality, left ≤ right]
  ⟨[(3, 3), (67, -1), (108, -1), (109, -1), (110, -1), (111, -1)], 0⟩,
  -- 13 matrix[62] lower · Q9ProfileRows.opposite_degree(false, 3) [equality, right ≤ left]
  ⟨[(35, -3), (67, 1), (101, 1), (104, 1), (126, 1), (143, 1)], 0⟩,
  -- 14 matrix[75] upper · Q9ProfileRows.edge_source(false, 3, 3)
  ⟨[(3, -1), (111, 1)], 0⟩,
  -- 15 matrix[76] upper · Q9ProfileRows.edge_target(false, 3, 3)
  ⟨[(43, -1), (111, 1)], 0⟩,
  -- 16 matrix[79] upper · Q9ProfileRows.chosen_degree(false, 4) [equality, left ≤ right]
  ⟨[(4, 3), (68, -1), (112, -1), (113, -1), (114, -1), (115, -1)], 0⟩,
  -- 17 matrix[80] lower · Q9ProfileRows.opposite_degree(false, 4) [equality, right ≤ left]
  ⟨[(36, -3), (68, 1), (98, 1), (116, 1), (121, 1), (147, 1)], 0⟩,
  -- 18 matrix[94] upper · Q9ProfileRows.edge_target(false, 4, 3)
  ⟨[(44, -1), (115, 1)], 0⟩,
  -- 19 matrix[97] upper · Q9ProfileRows.chosen_degree(false, 5) [equality, left ≤ right]
  ⟨[(5, 3), (69, -1), (116, -1), (117, -1), (118, -1), (119, -1)], 0⟩,
  -- 20 matrix[98] lower · Q9ProfileRows.opposite_degree(false, 5) [equality, right ≤ left]
  ⟨[(37, -3), (69, 1), (102, 1), (112, 1), (125, 1), (151, 1)], 0⟩,
  -- 21 matrix[112] upper · Q9ProfileRows.edge_target(false, 5, 3)
  ⟨[(45, -1), (119, 1)], 0⟩,
  -- 22 matrix[115] upper · Q9ProfileRows.chosen_degree(false, 6) [equality, left ≤ right]
  ⟨[(6, 3), (70, -1), (120, -1), (121, -1), (122, -1), (123, -1)], 0⟩,
  -- 23 matrix[116] lower · Q9ProfileRows.opposite_degree(false, 6) [equality, right ≤ left]
  ⟨[(38, -3), (70, 1), (106, 1), (113, 1), (124, 1), (155, 1)], 0⟩,
  -- 24 matrix[130] upper · Q9ProfileRows.edge_target(false, 6, 3)
  ⟨[(46, -1), (123, 1)], 0⟩,
  -- 25 matrix[133] upper · Q9ProfileRows.chosen_degree(false, 7) [equality, left ≤ right]
  ⟨[(7, 3), (71, -1), (124, -1), (125, -1), (126, -1), (127, -1)], 0⟩,
  -- 26 matrix[134] lower · Q9ProfileRows.opposite_degree(false, 7) [equality, right ≤ left]
  ⟨[(39, -3), (71, 1), (110, 1), (117, 1), (120, 1), (159, 1)], 0⟩,
  -- 27 matrix[148] upper · Q9ProfileRows.edge_target(false, 7, 3)
  ⟨[(47, -1), (127, 1)], 0⟩,
  -- 28 matrix[151] lower · Q9ProfileRows.chosen_degree(false, 8) [equality, right ≤ left]
  ⟨[(8, -3), (72, 1), (128, 1), (129, 1), (130, 1), (131, 1)], 0⟩,
  -- 29 matrix[152] upper · Q9ProfileRows.opposite_degree(false, 8) [equality, left ≤ right]
  ⟨[(40, 3), (72, -1), (99, -1), (132, -1), (137, -1), (146, -1)], 0⟩,
  -- 30 matrix[169] lower · Q9ProfileRows.chosen_degree(false, 9) [equality, right ≤ left]
  ⟨[(9, -3), (73, 1), (132, 1), (133, 1), (134, 1), (135, 1)], 0⟩,
  -- 31 matrix[170] upper · Q9ProfileRows.opposite_degree(false, 9) [equality, left ≤ right]
  ⟨[(41, 3), (73, -1), (103, -1), (128, -1), (141, -1), (150, -1)], 0⟩,
  -- 32 matrix[187] lower · Q9ProfileRows.chosen_degree(false, 10) [equality, right ≤ left]
  ⟨[(10, -3), (74, 1), (136, 1), (137, 1), (138, 1), (139, 1)], 0⟩,
  -- 33 matrix[188] upper · Q9ProfileRows.opposite_degree(false, 10) [equality, left ≤ right]
  ⟨[(42, 3), (74, -1), (107, -1), (129, -1), (140, -1), (154, -1)], 0⟩,
  -- 34 matrix[189] upper · Q9ProfileRows.edge_source(false, 10, 0)
  ⟨[(10, -1), (136, 1)], 0⟩,
  -- 35 matrix[205] lower · Q9ProfileRows.chosen_degree(false, 11) [equality, right ≤ left]
  ⟨[(11, -3), (75, 1), (140, 1), (141, 1), (142, 1), (143, 1)], 0⟩,
  -- 36 matrix[206] upper · Q9ProfileRows.opposite_degree(false, 11) [equality, left ≤ right]
  ⟨[(43, 3), (75, -1), (111, -1), (133, -1), (136, -1), (158, -1)], 0⟩,
  -- 37 matrix[215] upper · Q9ProfileRows.edge_source(false, 11, 2)
  ⟨[(11, -1), (142, 1)], 0⟩,
  -- 38 matrix[223] lower · Q9ProfileRows.chosen_degree(false, 12) [equality, right ≤ left]
  ⟨[(12, -3), (76, 1), (144, 1), (145, 1), (146, 1), (147, 1)], 0⟩,
  -- 39 matrix[224] upper · Q9ProfileRows.opposite_degree(false, 12) [equality, left ≤ right]
  ⟨[(44, 3), (76, -1), (115, -1), (130, -1), (148, -1), (153, -1)], 0⟩,
  -- 40 matrix[225] upper · Q9ProfileRows.edge_source(false, 12, 0)
  ⟨[(12, -1), (144, 1)], 0⟩,
  -- 41 matrix[226] upper · Q9ProfileRows.edge_target(false, 12, 0)
  ⟨[(45, -1), (144, 1)], 0⟩,
  -- 42 matrix[230] upper · Q9ProfileRows.edge_target(false, 12, 1)
  ⟨[(46, -1), (145, 1)], 0⟩,
  -- 43 matrix[241] lower · Q9ProfileRows.chosen_degree(false, 13) [equality, right ≤ left]
  ⟨[(13, -3), (77, 1), (148, 1), (149, 1), (150, 1), (151, 1)], 0⟩,
  -- 44 matrix[242] upper · Q9ProfileRows.opposite_degree(false, 13) [equality, left ≤ right]
  ⟨[(45, 3), (77, -1), (119, -1), (134, -1), (144, -1), (157, -1)], 0⟩,
  -- 45 matrix[247] upper · Q9ProfileRows.edge_source(false, 13, 1)
  ⟨[(13, -1), (149, 1)], 0⟩,
  -- 46 matrix[259] lower · Q9ProfileRows.chosen_degree(false, 14) [equality, right ≤ left]
  ⟨[(14, -3), (78, 1), (152, 1), (153, 1), (154, 1), (155, 1)], 0⟩,
  -- 47 matrix[260] upper · Q9ProfileRows.opposite_degree(false, 14) [equality, left ≤ right]
  ⟨[(46, 3), (78, -1), (123, -1), (138, -1), (145, -1), (156, -1)], 0⟩,
  -- 48 matrix[261] upper · Q9ProfileRows.edge_source(false, 14, 0)
  ⟨[(14, -1), (152, 1)], 0⟩,
  -- 49 matrix[277] lower · Q9ProfileRows.chosen_degree(false, 15) [equality, right ≤ left]
  ⟨[(15, -3), (79, 1), (156, 1), (157, 1), (158, 1), (159, 1)], 0⟩,
  -- 50 matrix[278] upper · Q9ProfileRows.opposite_degree(false, 15) [equality, left ≤ right]
  ⟨[(47, 3), (79, -1), (127, -1), (142, -1), (149, -1), (152, -1)], 0⟩,
  -- 51 matrix[280] upper · Q9ProfileRows.edge_target(false, 15, 0)
  ⟨[(46, -1), (156, 1)], 0⟩,
  -- 52 matrix[284] upper · Q9ProfileRows.edge_target(false, 15, 1)
  ⟨[(45, -1), (157, 1)], 0⟩,
  -- 53 matrix[288] upper · Q9ProfileRows.edge_target(false, 15, 2)
  ⟨[(43, -1), (158, 1)], 0⟩,
  -- 54 matrix[295] lower · Q9ProfileRows.chosen_sum(true) [equality, right ≤ left]
  ⟨[(16, -1), (17, -1), (18, -1), (19, -1), (20, -1), (21, -1), (22, -1), (23, -1), (24, -1), (25, -1), (26, -1), (27, -1), (28, -1), (29, -1), (30, -1), (31, -1), (225, 3)], 0⟩,
  -- 55 matrix[296] lower · Q9ProfileRows.opposite_sum(true) [equality, right ≤ left]
  ⟨[(48, -1), (49, -1), (50, -1), (51, -1), (52, -1), (53, -1), (54, -1), (55, -1), (56, -1), (57, -1), (58, -1), (59, -1), (60, -1), (61, -1), (62, -1), (63, -1), (225, 3)], 0⟩,
  -- 56 matrix[300] lower · Q9ProfileRows.edge_sum(true, 2) [equality, right ≤ left]
  ⟨[(162, -1), (166, -1), (170, -1), (174, -1), (178, -1), (182, -1), (186, -1), (190, -1), (194, -1), (198, -1), (202, -1), (206, -1), (210, -1), (214, -1), (218, -1), (222, -1), (225, 1)], 0⟩,
  -- 57 matrix[301] lower · Q9ProfileRows.edge_sum(true, 3) [equality, right ≤ left]
  ⟨[(163, -1), (167, -1), (171, -1), (175, -1), (179, -1), (183, -1), (187, -1), (191, -1), (195, -1), (199, -1), (203, -1), (207, -1), (211, -1), (215, -1), (219, -1), (223, -1), (225, 1)], 0⟩,
  -- 58 matrix[301] upper · Q9ProfileRows.edge_sum(true, 3) [equality, left ≤ right]
  ⟨[(163, 1), (167, 1), (171, 1), (175, 1), (179, 1), (183, 1), (187, 1), (191, 1), (195, 1), (199, 1), (203, 1), (207, 1), (211, 1), (215, 1), (219, 1), (223, 1), (225, -1)], 0⟩,
  -- 59 matrix[302] upper · Q9ProfileRows.chosen_degree(true, 0) [equality, left ≤ right]
  ⟨[(16, 3), (80, -1), (160, -1), (161, -1), (162, -1), (163, -1)], 0⟩,
  -- 60 matrix[303] lower · Q9ProfileRows.opposite_degree(true, 0) [equality, right ≤ left]
  ⟨[(48, -3), (80, 1), (164, 1), (169, 1), (178, 1), (195, 1)], 0⟩,
  -- 61 matrix[305] upper · Q9ProfileRows.edge_target(true, 0, 0)
  ⟨[(49, -1), (160, 1)], 0⟩,
  -- 62 matrix[309] upper · Q9ProfileRows.edge_target(true, 0, 1)
  ⟨[(50, -1), (161, 1)], 0⟩,
  -- 63 matrix[313] upper · Q9ProfileRows.edge_target(true, 0, 2)
  ⟨[(52, -1), (162, 1)], 0⟩,
  -- 64 matrix[316] upper · Q9ProfileRows.edge_source(true, 0, 3)
  ⟨[(16, -1), (163, 1)], 0⟩,
  -- 65 matrix[326] upper · Q9ProfileRows.edge_source(true, 1, 1)
  ⟨[(17, -1), (165, 1)], 0⟩,
  -- 66 matrix[330] upper · Q9ProfileRows.edge_source(true, 1, 2)
  ⟨[(17, -1), (166, 1)], 0⟩,
  -- 67 matrix[334] upper · Q9ProfileRows.edge_source(true, 1, 3)
  ⟨[(17, -1), (167, 1)], 0⟩,
  -- 68 matrix[340] upper · Q9ProfileRows.edge_source(true, 2, 0)
  ⟨[(18, -1), (168, 1)], 0⟩,
  -- 69 matrix[348] upper · Q9ProfileRows.edge_source(true, 2, 2)
  ⟨[(18, -1), (170, 1)], 0⟩,
  -- 70 matrix[352] upper · Q9ProfileRows.edge_source(true, 2, 3)
  ⟨[(18, -1), (171, 1)], 0⟩,
  -- 71 matrix[356] lower · Q9ProfileRows.chosen_degree(true, 3) [equality, right ≤ left]
  ⟨[(19, -3), (83, 1), (172, 1), (173, 1), (174, 1), (175, 1)], 0⟩,
  -- 72 matrix[357] upper · Q9ProfileRows.opposite_degree(true, 3) [equality, left ≤ right]
  ⟨[(51, 3), (83, -1), (165, -1), (168, -1), (190, -1), (207, -1)], 0⟩,
  -- 73 matrix[374] lower · Q9ProfileRows.chosen_degree(true, 4) [equality, right ≤ left]
  ⟨[(20, -3), (84, 1), (176, 1), (177, 1), (178, 1), (179, 1)], 0⟩,
  -- 74 matrix[374] upper · Q9ProfileRows.chosen_degree(true, 4) [equality, left ≤ right]
  ⟨[(20, 3), (84, -1), (176, -1), (177, -1), (178, -1), (179, -1)], 0⟩,
  -- 75 matrix[375] lower · Q9ProfileRows.opposite_degree(true, 4) [equality, right ≤ left]
  ⟨[(52, -3), (84, 1), (162, 1), (180, 1), (185, 1), (211, 1)], 0⟩,
  -- 76 matrix[376] upper · Q9ProfileRows.edge_source(true, 4, 0)
  ⟨[(20, -1), (176, 1)], 0⟩,
  -- 77 matrix[380] upper · Q9ProfileRows.edge_source(true, 4, 1)
  ⟨[(20, -1), (177, 1)], 0⟩,
  -- 78 matrix[388] upper · Q9ProfileRows.edge_source(true, 4, 3)
  ⟨[(20, -1), (179, 1)], 0⟩,
  -- 79 matrix[392] lower · Q9ProfileRows.chosen_degree(true, 5) [equality, right ≤ left]
  ⟨[(21, -3), (85, 1), (180, 1), (181, 1), (182, 1), (183, 1)], 0⟩,
  -- 80 matrix[392] upper · Q9ProfileRows.chosen_degree(true, 5) [equality, left ≤ right]
  ⟨[(21, 3), (85, -1), (180, -1), (181, -1), (182, -1), (183, -1)], 0⟩,
  -- 81 matrix[393] upper · Q9ProfileRows.opposite_degree(true, 5) [equality, left ≤ right]
  ⟨[(53, 3), (85, -1), (166, -1), (176, -1), (189, -1), (215, -1)], 0⟩,
  -- 82 matrix[399] upper · Q9ProfileRows.edge_target(true, 5, 1)
  ⟨[(55, -1), (181, 1)], 0⟩,
  -- 83 matrix[403] upper · Q9ProfileRows.edge_target(true, 5, 2)
  ⟨[(49, -1), (182, 1)], 0⟩,
  -- 84 matrix[410] lower · Q9ProfileRows.chosen_degree(true, 6) [equality, right ≤ left]
  ⟨[(22, -3), (86, 1), (184, 1), (185, 1), (186, 1), (187, 1)], 0⟩,
  -- 85 matrix[410] upper · Q9ProfileRows.chosen_degree(true, 6) [equality, left ≤ right]
  ⟨[(22, 3), (86, -1), (184, -1), (185, -1), (186, -1), (187, -1)], 0⟩,
  -- 86 matrix[411] upper · Q9ProfileRows.opposite_degree(true, 6) [equality, left ≤ right]
  ⟨[(54, 3), (86, -1), (170, -1), (177, -1), (188, -1), (219, -1)], 0⟩,
  -- 87 matrix[413] upper · Q9ProfileRows.edge_target(true, 6, 0)
  ⟨[(55, -1), (184, 1)], 0⟩,
  -- 88 matrix[421] upper · Q9ProfileRows.edge_target(true, 6, 2)
  ⟨[(50, -1), (186, 1)], 0⟩,
  -- 89 matrix[428] lower · Q9ProfileRows.chosen_degree(true, 7) [equality, right ≤ left]
  ⟨[(23, -3), (87, 1), (188, 1), (189, 1), (190, 1), (191, 1)], 0⟩,
  -- 90 matrix[430] upper · Q9ProfileRows.edge_source(true, 7, 0)
  ⟨[(23, -1), (188, 1)], 0⟩,
  -- 91 matrix[434] upper · Q9ProfileRows.edge_source(true, 7, 1)
  ⟨[(23, -1), (189, 1)], 0⟩,
  -- 92 matrix[438] upper · Q9ProfileRows.edge_source(true, 7, 2)
  ⟨[(23, -1), (190, 1)], 0⟩,
  -- 93 matrix[446] lower · Q9ProfileRows.chosen_degree(true, 8) [equality, right ≤ left]
  ⟨[(24, -3), (88, 1), (192, 1), (193, 1), (194, 1), (195, 1)], 0⟩,
  -- 94 matrix[447] upper · Q9ProfileRows.opposite_degree(true, 8) [equality, left ≤ right]
  ⟨[(56, 3), (88, -1), (163, -1), (196, -1), (201, -1), (210, -1)], 0⟩,
  -- 95 matrix[461] upper · Q9ProfileRows.edge_target(true, 8, 3)
  ⟨[(48, -1), (195, 1)], 0⟩,
  -- 96 matrix[464] lower · Q9ProfileRows.chosen_degree(true, 9) [equality, right ≤ left]
  ⟨[(25, -3), (89, 1), (196, 1), (197, 1), (198, 1), (199, 1)], 0⟩,
  -- 97 matrix[465] upper · Q9ProfileRows.opposite_degree(true, 9) [equality, left ≤ right]
  ⟨[(57, 3), (89, -1), (167, -1), (192, -1), (205, -1), (214, -1)], 0⟩,
  -- 98 matrix[479] upper · Q9ProfileRows.edge_target(true, 9, 3)
  ⟨[(49, -1), (199, 1)], 0⟩,
  -- 99 matrix[482] lower · Q9ProfileRows.chosen_degree(true, 10) [equality, right ≤ left]
  ⟨[(26, -3), (90, 1), (200, 1), (201, 1), (202, 1), (203, 1)], 0⟩,
  -- 100 matrix[483] upper · Q9ProfileRows.opposite_degree(true, 10) [equality, left ≤ right]
  ⟨[(58, 3), (90, -1), (171, -1), (193, -1), (204, -1), (218, -1)], 0⟩,
  -- 101 matrix[497] upper · Q9ProfileRows.edge_target(true, 10, 3)
  ⟨[(50, -1), (203, 1)], 0⟩,
  -- 102 matrix[503] upper · Q9ProfileRows.edge_target(true, 11, 0)
  ⟨[(58, -1), (204, 1)], 0⟩,
  -- 103 matrix[507] upper · Q9ProfileRows.edge_target(true, 11, 1)
  ⟨[(57, -1), (205, 1)], 0⟩,
  -- 104 matrix[515] upper · Q9ProfileRows.edge_target(true, 11, 3)
  ⟨[(51, -1), (207, 1)], 0⟩,
  -- 105 matrix[518] lower · Q9ProfileRows.chosen_degree(true, 12) [equality, right ≤ left]
  ⟨[(28, -3), (92, 1), (208, 1), (209, 1), (210, 1), (211, 1)], 0⟩,
  -- 106 matrix[518] upper · Q9ProfileRows.chosen_degree(true, 12) [equality, left ≤ right]
  ⟨[(28, 3), (92, -1), (208, -1), (209, -1), (210, -1), (211, -1)], 0⟩,
  -- 107 matrix[519] lower · Q9ProfileRows.opposite_degree(true, 12) [equality, right ≤ left]
  ⟨[(60, -3), (92, 1), (179, 1), (194, 1), (212, 1), (217, 1)], 0⟩,
  -- 108 matrix[519] upper · Q9ProfileRows.opposite_degree(true, 12) [equality, left ≤ right]
  ⟨[(60, 3), (92, -1), (179, -1), (194, -1), (212, -1), (217, -1)], 0⟩,
  -- 109 matrix[528] upper · Q9ProfileRows.edge_source(true, 12, 2)
  ⟨[(28, -1), (210, 1)], 0⟩,
  -- 110 matrix[533] upper · Q9ProfileRows.edge_target(true, 12, 3)
  ⟨[(52, -1), (211, 1)], 0⟩,
  -- 111 matrix[536] upper · Q9ProfileRows.chosen_degree(true, 13) [equality, left ≤ right]
  ⟨[(29, 3), (93, -1), (212, -1), (213, -1), (214, -1), (215, -1)], 0⟩,
  -- 112 matrix[537] lower · Q9ProfileRows.opposite_degree(true, 13) [equality, right ≤ left]
  ⟨[(61, -3), (93, 1), (183, 1), (198, 1), (208, 1), (221, 1)], 0⟩,
  -- 113 matrix[539] upper · Q9ProfileRows.edge_target(true, 13, 0)
  ⟨[(60, -1), (212, 1)], 0⟩,
  -- 114 matrix[547] upper · Q9ProfileRows.edge_target(true, 13, 2)
  ⟨[(57, -1), (214, 1)], 0⟩,
  -- 115 matrix[551] upper · Q9ProfileRows.edge_target(true, 13, 3)
  ⟨[(53, -1), (215, 1)], 0⟩,
  -- 116 matrix[554] upper · Q9ProfileRows.chosen_degree(true, 14) [equality, left ≤ right]
  ⟨[(30, 3), (94, -1), (216, -1), (217, -1), (218, -1), (219, -1)], 0⟩,
  -- 117 matrix[555] lower · Q9ProfileRows.opposite_degree(true, 14) [equality, right ≤ left]
  ⟨[(62, -3), (94, 1), (187, 1), (202, 1), (209, 1), (220, 1)], 0⟩,
  -- 118 matrix[557] upper · Q9ProfileRows.edge_target(true, 14, 0)
  ⟨[(63, -1), (216, 1)], 0⟩,
  -- 119 matrix[561] upper · Q9ProfileRows.edge_target(true, 14, 1)
  ⟨[(60, -1), (217, 1)], 0⟩,
  -- 120 matrix[565] upper · Q9ProfileRows.edge_target(true, 14, 2)
  ⟨[(58, -1), (218, 1)], 0⟩,
  -- 121 matrix[569] upper · Q9ProfileRows.edge_target(true, 14, 3)
  ⟨[(54, -1), (219, 1)], 0⟩,
  -- 122 matrix[572] upper · Q9ProfileRows.chosen_degree(true, 15) [equality, left ≤ right]
  ⟨[(31, 3), (95, -1), (220, -1), (221, -1), (222, -1), (223, -1)], 0⟩,
  -- 123 matrix[573] lower · Q9ProfileRows.opposite_degree(true, 15) [equality, right ≤ left]
  ⟨[(63, -3), (95, 1), (191, 1), (206, 1), (213, 1), (216, 1)], 0⟩,
  -- 124 matrix[582] upper · Q9ProfileRows.edge_source(true, 15, 2)
  ⟨[(31, -1), (222, 1)], 0⟩,
  -- 125 matrix[587] upper · Q9ProfileRows.edge_target(true, 15, 3)
  ⟨[(55, -1), (223, 1)], 0⟩,
  -- 126 matrix[590] lower · Q9ProfileRows.direction_sum() [equality, right ≤ left]
  ⟨[(224, -1), (225, -1)], -43⟩,
  -- 127 matrix[591] upper · Q9ProfileRows.total_cap(0)
  ⟨[(0, 1), (16, 1), (32, 1), (48, 1)], 17⟩,
  -- 128 matrix[592] upper · Q9ProfileRows.exposed_joint_cap(false, 0)
  ⟨[(0, 2), (16, 2), (32, 1), (48, 1)], 29⟩,
  -- 129 matrix[594] upper · Q9ProfileRows.total_cap(1)
  ⟨[(1, 1), (17, 1), (33, 1), (49, 1)], 17⟩,
  -- 130 matrix[595] upper · Q9ProfileRows.exposed_joint_cap(false, 1)
  ⟨[(1, 2), (17, 2), (33, 1), (49, 1)], 29⟩,
  -- 131 matrix[597] upper · Q9ProfileRows.total_cap(2)
  ⟨[(2, 1), (18, 1), (34, 1), (50, 1)], 17⟩,
  -- 132 matrix[601] upper · Q9ProfileRows.mixed_one_hot(3) [equality, left ≤ right]
  ⟨[(226, 1), (227, 1), (228, 1), (229, 1), (230, 1), (231, 1), (232, 1), (233, 1), (234, 1), (235, 1)], 1⟩,
  -- 133 matrix[602] upper · Q9ProfileRows.mixed_chosen(false, 3) [equality, left ≤ right]
  ⟨[(3, 1), (226, -1), (227, -1), (228, -1), (229, -1), (230, -1), (231, -2), (232, -2), (233, -3), (234, -4), (235, -5)], 0⟩,
  -- 134 matrix[603] upper · Q9ProfileRows.mixed_chosen(true, 3) [equality, left ≤ right]
  ⟨[(19, 1), (226, -1), (227, -2), (228, -3), (229, -4), (230, -5), (231, -1), (232, -2), (233, -1), (234, -1), (235, -1)], 0⟩,
  -- 135 matrix[604] upper · Q9ProfileRows.mixed_opposite_cap(3)
  ⟨[(35, 1), (51, 1), (226, -15), (227, -14), (228, -13), (229, -11), (230, -9), (231, -14), (232, -13), (233, -13), (234, -11), (235, -9)], 0⟩,
  -- 136 matrix[605] upper · Q9ProfileRows.total_cap(4)
  ⟨[(4, 1), (20, 1), (36, 1), (52, 1)], 17⟩,
  -- 137 matrix[609] upper · Q9ProfileRows.mixed_one_hot(5) [equality, left ≤ right]
  ⟨[(236, 1), (237, 1), (238, 1), (239, 1), (240, 1), (241, 1), (242, 1), (243, 1), (244, 1), (245, 1)], 1⟩,
  -- 138 matrix[610] upper · Q9ProfileRows.mixed_chosen(false, 5) [equality, left ≤ right]
  ⟨[(5, 1), (236, -1), (237, -1), (238, -1), (239, -1), (240, -1), (241, -2), (242, -2), (243, -3), (244, -4), (245, -5)], 0⟩,
  -- 139 matrix[611] upper · Q9ProfileRows.mixed_chosen(true, 5) [equality, left ≤ right]
  ⟨[(21, 1), (236, -1), (237, -2), (238, -3), (239, -4), (240, -5), (241, -1), (242, -2), (243, -1), (244, -1), (245, -1)], 0⟩,
  -- 140 matrix[612] upper · Q9ProfileRows.mixed_opposite_cap(5)
  ⟨[(37, 1), (53, 1), (236, -15), (237, -14), (238, -13), (239, -11), (240, -9), (241, -14), (242, -13), (243, -13), (244, -11), (245, -9)], 0⟩,
  -- 141 matrix[614] upper · Q9ProfileRows.mixed_one_hot(6) [equality, left ≤ right]
  ⟨[(246, 1), (247, 1), (248, 1), (249, 1), (250, 1), (251, 1), (252, 1), (253, 1), (254, 1), (255, 1)], 1⟩,
  -- 142 matrix[615] upper · Q9ProfileRows.mixed_chosen(false, 6) [equality, left ≤ right]
  ⟨[(6, 1), (246, -1), (247, -1), (248, -1), (249, -1), (250, -1), (251, -2), (252, -2), (253, -3), (254, -4), (255, -5)], 0⟩,
  -- 143 matrix[616] upper · Q9ProfileRows.mixed_chosen(true, 6) [equality, left ≤ right]
  ⟨[(22, 1), (246, -1), (247, -2), (248, -3), (249, -4), (250, -5), (251, -1), (252, -2), (253, -1), (254, -1), (255, -1)], 0⟩,
  -- 144 matrix[617] upper · Q9ProfileRows.mixed_opposite_cap(6)
  ⟨[(38, 1), (54, 1), (246, -15), (247, -14), (248, -13), (249, -11), (250, -9), (251, -14), (252, -13), (253, -13), (254, -11), (255, -9)], 0⟩,
  -- 145 matrix[618] upper · Q9ProfileRows.total_cap(7)
  ⟨[(7, 1), (23, 1), (39, 1), (55, 1)], 17⟩,
  -- 146 matrix[622] upper · Q9ProfileRows.mixed_one_hot(8) [equality, left ≤ right]
  ⟨[(256, 1), (257, 1), (258, 1), (259, 1), (260, 1), (261, 1), (262, 1), (263, 1), (264, 1), (265, 1)], 1⟩,
  -- 147 matrix[623] upper · Q9ProfileRows.mixed_chosen(false, 8) [equality, left ≤ right]
  ⟨[(8, 1), (256, -1), (257, -1), (258, -1), (259, -1), (260, -1), (261, -2), (262, -2), (263, -3), (264, -4), (265, -5)], 0⟩,
  -- 148 matrix[624] upper · Q9ProfileRows.mixed_chosen(true, 8) [equality, left ≤ right]
  ⟨[(24, 1), (256, -1), (257, -2), (258, -3), (259, -4), (260, -5), (261, -1), (262, -2), (263, -1), (264, -1), (265, -1)], 0⟩,
  -- 149 matrix[625] upper · Q9ProfileRows.mixed_opposite_cap(8)
  ⟨[(40, 1), (56, 1), (256, -15), (257, -14), (258, -13), (259, -11), (260, -9), (261, -14), (262, -13), (263, -13), (264, -11), (265, -9)], 0⟩,
  -- 150 matrix[627] upper · Q9ProfileRows.mixed_one_hot(9) [equality, left ≤ right]
  ⟨[(266, 1), (267, 1), (268, 1), (269, 1), (270, 1), (271, 1), (272, 1), (273, 1), (274, 1), (275, 1)], 1⟩,
  -- 151 matrix[628] upper · Q9ProfileRows.mixed_chosen(false, 9) [equality, left ≤ right]
  ⟨[(9, 1), (266, -1), (267, -1), (268, -1), (269, -1), (270, -1), (271, -2), (272, -2), (273, -3), (274, -4), (275, -5)], 0⟩,
  -- 152 matrix[629] upper · Q9ProfileRows.mixed_chosen(true, 9) [equality, left ≤ right]
  ⟨[(25, 1), (266, -1), (267, -2), (268, -3), (269, -4), (270, -5), (271, -1), (272, -2), (273, -1), (274, -1), (275, -1)], 0⟩,
  -- 153 matrix[630] upper · Q9ProfileRows.mixed_opposite_cap(9)
  ⟨[(41, 1), (57, 1), (266, -15), (267, -14), (268, -13), (269, -11), (270, -9), (271, -14), (272, -13), (273, -13), (274, -11), (275, -9)], 0⟩,
  -- 154 matrix[632] upper · Q9ProfileRows.mixed_one_hot(10) [equality, left ≤ right]
  ⟨[(276, 1), (277, 1), (278, 1), (279, 1), (280, 1), (281, 1), (282, 1), (283, 1), (284, 1), (285, 1)], 1⟩,
  -- 155 matrix[633] upper · Q9ProfileRows.mixed_chosen(false, 10) [equality, left ≤ right]
  ⟨[(10, 1), (276, -1), (277, -1), (278, -1), (279, -1), (280, -1), (281, -2), (282, -2), (283, -3), (284, -4), (285, -5)], 0⟩,
  -- 156 matrix[634] upper · Q9ProfileRows.mixed_chosen(true, 10) [equality, left ≤ right]
  ⟨[(26, 1), (276, -1), (277, -2), (278, -3), (279, -4), (280, -5), (281, -1), (282, -2), (283, -1), (284, -1), (285, -1)], 0⟩,
  -- 157 matrix[635] upper · Q9ProfileRows.mixed_opposite_cap(10)
  ⟨[(42, 1), (58, 1), (276, -15), (277, -14), (278, -13), (279, -11), (280, -9), (281, -14), (282, -13), (283, -13), (284, -11), (285, -9)], 0⟩,
  -- 158 matrix[636] upper · Q9ProfileRows.total_cap(11)
  ⟨[(11, 1), (27, 1), (43, 1), (59, 1)], 17⟩,
  -- 159 matrix[637] upper · Q9ProfileRows.exposed_joint_cap(true, 11)
  ⟨[(11, 2), (27, 2), (43, 1), (59, 1)], 29⟩,
  -- 160 matrix[640] upper · Q9ProfileRows.mixed_one_hot(12) [equality, left ≤ right]
  ⟨[(286, 1), (287, 1), (288, 1), (289, 1), (290, 1), (291, 1), (292, 1), (293, 1), (294, 1), (295, 1)], 1⟩,
  -- 161 matrix[641] upper · Q9ProfileRows.mixed_chosen(false, 12) [equality, left ≤ right]
  ⟨[(12, 1), (286, -1), (287, -1), (288, -1), (289, -1), (290, -1), (291, -2), (292, -2), (293, -3), (294, -4), (295, -5)], 0⟩,
  -- 162 matrix[642] upper · Q9ProfileRows.mixed_chosen(true, 12) [equality, left ≤ right]
  ⟨[(28, 1), (286, -1), (287, -2), (288, -3), (289, -4), (290, -5), (291, -1), (292, -2), (293, -1), (294, -1), (295, -1)], 0⟩,
  -- 163 matrix[643] upper · Q9ProfileRows.mixed_opposite_cap(12)
  ⟨[(44, 1), (60, 1), (286, -15), (287, -14), (288, -13), (289, -11), (290, -9), (291, -14), (292, -13), (293, -13), (294, -11), (295, -9)], 0⟩,
  -- 164 matrix[644] upper · Q9ProfileRows.total_cap(13)
  ⟨[(13, 1), (29, 1), (45, 1), (61, 1)], 17⟩,
  -- 165 matrix[647] upper · Q9ProfileRows.total_cap(14)
  ⟨[(14, 1), (30, 1), (46, 1), (62, 1)], 17⟩,
  -- 166 matrix[648] upper · Q9ProfileRows.exposed_joint_cap(true, 14)
  ⟨[(14, 2), (30, 2), (46, 1), (62, 1)], 29⟩,
  -- 167 matrix[651] upper · Q9ProfileRows.mixed_one_hot(15) [equality, left ≤ right]
  ⟨[(296, 1), (297, 1), (298, 1), (299, 1), (300, 1), (301, 1), (302, 1), (303, 1), (304, 1), (305, 1)], 1⟩,
  -- 168 matrix[652] upper · Q9ProfileRows.mixed_chosen(false, 15) [equality, left ≤ right]
  ⟨[(15, 1), (296, -1), (297, -1), (298, -1), (299, -1), (300, -1), (301, -2), (302, -2), (303, -3), (304, -4), (305, -5)], 0⟩,
  -- 169 matrix[653] upper · Q9ProfileRows.mixed_chosen(true, 15) [equality, left ≤ right]
  ⟨[(31, 1), (296, -1), (297, -2), (298, -3), (299, -4), (300, -5), (301, -1), (302, -2), (303, -1), (304, -1), (305, -1)], 0⟩,
  -- 170 matrix[654] upper · Q9ProfileRows.mixed_opposite_cap(15)
  ⟨[(47, 1), (63, 1), (296, -15), (297, -14), (298, -13), (299, -11), (300, -9), (301, -14), (302, -13), (303, -13), (304, -11), (305, -9)], 0⟩,
  -- 171 matrix[658] upper · Q9ProfileRows.exposure_link(false, 1, 1)
  ⟨[(230, 1), (307, -1)], 0⟩,
  -- 172 matrix[660] upper · Q9ProfileRows.exposure_cap(false, 1)
  ⟨[(1, 1), (307, 6)], 14⟩,
  -- 173 matrix[662] upper · Q9ProfileRows.exposure_link(false, 2, 0)
  ⟨[(230, 1), (308, -1)], 0⟩,
  -- 174 matrix[664] upper · Q9ProfileRows.exposure_cap(false, 2)
  ⟨[(2, 1), (308, 6)], 14⟩,
  -- 175 matrix[669] upper · Q9ProfileRows.exposure_link(false, 7, 2)
  ⟨[(230, 1), (310, -1)], 0⟩,
  -- 176 matrix[670] upper · Q9ProfileRows.exposure_link(false, 7, 1)
  ⟨[(240, 1), (310, -1)], 0⟩,
  -- 177 matrix[671] upper · Q9ProfileRows.exposure_link(false, 7, 0)
  ⟨[(250, 1), (310, -1)], 0⟩,
  -- 178 matrix[673] upper · Q9ProfileRows.exposure_cap(false, 7)
  ⟨[(7, 1), (310, 6)], 14⟩,
  -- 179 matrix[674] upper · Q9ProfileRows.exposure_link(true, 11, 1)
  ⟨[(275, 1), (311, -1)], 0⟩,
  -- 180 matrix[675] upper · Q9ProfileRows.exposure_link(true, 11, 0)
  ⟨[(285, 1), (311, -1)], 0⟩,
  -- 181 matrix[677] upper · Q9ProfileRows.exposure_link(true, 11, 2)
  ⟨[(305, 1), (311, -1)], 0⟩,
  -- 182 matrix[678] upper · Q9ProfileRows.exposure_cap(true, 11)
  ⟨[(27, 1), (311, 6)], 14⟩,
  -- 183 matrix[679] upper · Q9ProfileRows.exposure_link(true, 13, 2)
  ⟨[(275, 1), (312, -1)], 0⟩,
  -- 184 matrix[680] upper · Q9ProfileRows.exposure_link(true, 13, 0)
  ⟨[(295, 1), (312, -1)], 0⟩,
  -- 185 matrix[682] upper · Q9ProfileRows.exposure_link(true, 13, 1)
  ⟨[(305, 1), (312, -1)], 0⟩,
  -- 186 matrix[683] upper · Q9ProfileRows.exposure_cap(true, 13)
  ⟨[(29, 1), (312, 6)], 14⟩,
  -- 187 matrix[684] upper · Q9ProfileRows.exposure_link(true, 14, 2)
  ⟨[(285, 1), (313, -1)], 0⟩,
  -- 188 matrix[685] upper · Q9ProfileRows.exposure_link(true, 14, 1)
  ⟨[(295, 1), (313, -1)], 0⟩,
  -- 189 matrix[687] upper · Q9ProfileRows.exposure_link(true, 14, 0)
  ⟨[(305, 1), (313, -1)], 0⟩,
  -- 190 matrix[688] upper · Q9ProfileRows.exposure_cap(true, 14)
  ⟨[(30, 1), (313, 6)], 14⟩,
  -- 191 matrix[710] upper · Q9ProfileRows.midpoint_caps.2(1, 13, 5, 2, 3)
  ⟨[(1, 2), (5, 2), (13, 2), (17, 2), (21, 2), (29, 2), (33, 1), (37, 1), (45, 1), (49, 1), (53, 1), (61, 1)], 76⟩,
  -- 192 matrix[711] upper · Q9ProfileRows.midpoint_caps.2(2, 11, 10, 3, 0)
  ⟨[(2, 2), (10, 2), (11, 2), (18, 2), (26, 2), (27, 2), (34, 1), (42, 1), (43, 1), (50, 1), (58, 1), (59, 1)], 76⟩,
  -- 193 matrix[713] upper · Q9ProfileRows.midpoint_caps.2(2, 14, 10, 3, 2)
  ⟨[(2, 2), (10, 2), (14, 2), (18, 2), (26, 2), (30, 2), (34, 1), (42, 1), (46, 1), (50, 1), (58, 1), (62, 1)], 76⟩,
  -- 194 matrix[716] upper · Q9ProfileRows.midpoint_caps.2(4, 13, 5, 0, 3)
  ⟨[(4, 2), (5, 2), (13, 2), (20, 2), (21, 2), (29, 2), (36, 1), (37, 1), (45, 1), (52, 1), (53, 1), (61, 1)], 76⟩,
  -- 195 matrix[717] upper · Q9ProfileRows.midpoint_caps.2(4, 14, 12, 3, 1)
  ⟨[(4, 2), (12, 2), (14, 2), (20, 2), (28, 2), (30, 2), (36, 1), (44, 1), (46, 1), (52, 1), (60, 1), (62, 1)], 76⟩,
  -- 196 matrix[720] upper · Q9ProfileRows.midpoint_caps.2(7, 11, 15, 3, 2)
  ⟨[(7, 2), (11, 2), (15, 2), (23, 2), (27, 2), (31, 2), (39, 1), (43, 1), (47, 1), (55, 1), (59, 1), (63, 1)], 76⟩,
  -- 197 matrix[721] upper · Q9ProfileRows.midpoint_caps.2(7, 13, 5, 1, 3)
  ⟨[(5, 2), (7, 2), (13, 2), (21, 2), (23, 2), (29, 2), (37, 1), (39, 1), (45, 1), (53, 1), (55, 1), (61, 1)], 76⟩,
  -- 198 matrix[722] upper · Q9ProfileRows.midpoint_caps.2(7, 13, 15, 3, 1)
  ⟨[(7, 2), (13, 2), (15, 2), (23, 2), (29, 2), (31, 2), (39, 1), (45, 1), (47, 1), (55, 1), (61, 1), (63, 1)], 76⟩,
  -- 199 matrix[724] upper · Q9ProfileRows.midpoint_caps.2(7, 14, 15, 3, 0)
  ⟨[(7, 2), (14, 2), (15, 2), (23, 2), (30, 2), (31, 2), (39, 1), (46, 1), (47, 1), (55, 1), (62, 1), (63, 1)], 76⟩,
  -- 200 matrix[820] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 7, 3)
  ⟨[(7, 1), (63, 1)], 16⟩,
  -- 201 matrix[929] upper · Q9ProfileRows.mixed_free_selector(false, 8)
  ⟨[(8, -3), (72, 1), (265, 3)], 0⟩,
  -- 202 matrix[931] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and free_upper/eval_nonneg(false, 8)
  ⟨[(40, -2), (72, 1), (265, 48)], 48⟩,
  -- 203 matrix[932] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 8)
  ⟨[(40, 2), (72, -1), (265, 32)], 32⟩,
  -- 204 matrix[934] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 9)
  ⟨[(57, 1), (266, -9), (267, -9), (268, -9), (269, -9), (270, -9), (271, -8), (272, -8), (273, -7), (274, -3), (275, -3)], 0⟩,
  -- 205 matrix[936] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 9)
  ⟨[(41, 2), (73, -1), (275, 32)], 32⟩,
  -- 206 matrix[938] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 10)
  ⟨[(58, 1), (276, -9), (277, -9), (278, -9), (279, -9), (280, -9), (281, -8), (282, -8), (283, -7), (284, -3), (285, -3)], 0⟩,
  -- 207 matrix[941] upper · Q9ProfileRows.mixed_free_selector(false, 12)
  ⟨[(12, -3), (76, 1), (295, 3)], 0⟩,
  -- 208 matrix[942] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 12)
  ⟨[(60, 1), (286, -9), (287, -9), (288, -9), (289, -9), (290, -9), (291, -8), (292, -8), (293, -7), (294, -3), (295, -3)], 0⟩,
  -- 209 matrix[945] upper · Q9ProfileRows.mixed_free_selector(false, 15)
  ⟨[(15, -3), (79, 1), (305, 3)], 0⟩,
  -- 210 matrix[946] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 15)
  ⟨[(63, 1), (296, -9), (297, -9), (298, -9), (299, -9), (300, -9), (301, -8), (302, -8), (303, -7), (304, -3), (305, -3)], 0⟩,
  -- 211 matrix[1103] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 11, 3)
  ⟨[(27, 1), (35, 1)], 16⟩,
  -- 212 matrix[1118] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 13, 0)
  ⟨[(29, 1), (44, 1)], 16⟩,
  -- 213 matrix[1127] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 13, 3)
  ⟨[(29, 1), (37, 1)], 16⟩,
  -- 214 matrix[1139] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 14, 3)
  ⟨[(30, 1), (38, 1)], 16⟩,
  -- 215 matrix[1152] upper · Q9ProfileRows.mixed_free_selector(true, 3)
  ⟨[(19, -3), (83, 1), (230, 3)], 0⟩,
  -- 216 matrix[1153] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 3)
  ⟨[(35, 1), (226, -9), (227, -8), (228, -7), (229, -3), (230, -3), (231, -9), (232, -8), (233, -9), (234, -9), (235, -9)], 0⟩,
  -- 217 matrix[1156] upper · Q9ProfileRows.mixed_free_selector(true, 5)
  ⟨[(21, -3), (85, 1), (240, 3)], 0⟩,
  -- 218 matrix[1157] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 5)
  ⟨[(37, 1), (236, -9), (237, -8), (238, -7), (239, -3), (240, -3), (241, -9), (242, -8), (243, -9), (244, -9), (245, -9)], 0⟩,
  -- 219 matrix[1160] upper · Q9ProfileRows.mixed_free_selector(true, 6)
  ⟨[(22, -3), (86, 1), (250, 3)], 0⟩,
  -- 220 matrix[1161] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 6)
  ⟨[(38, 1), (246, -9), (247, -8), (248, -7), (249, -3), (250, -3), (251, -9), (252, -8), (253, -9), (254, -9), (255, -9)], 0⟩,
  -- 221 root lower column 24 · Q9ProfileRows.chosen_lower_mixed for .chosen true 8
  ⟨[(24, -1)], -1⟩,
  -- 222 root lower column 46 · Q9ProfileRows.eval_nonneg for .opposite false 14
  ⟨[(46, -1)], 0⟩,
  -- 223 root lower column 48 · Q9ProfileRows.eval_nonneg for .opposite true 0
  ⟨[(48, -1)], 0⟩,
  -- 224 root lower column 49 · Q9ProfileRows.eval_nonneg for .opposite true 1
  ⟨[(49, -1)], 0⟩,
  -- 225 root lower column 50 · Q9ProfileRows.eval_nonneg for .opposite true 2
  ⟨[(50, -1)], 0⟩,
  -- 226 root lower column 52 · Q9ProfileRows.eval_nonneg for .opposite true 4
  ⟨[(52, -1)], 0⟩,
  -- 227 root lower column 55 · Q9ProfileRows.eval_nonneg for .opposite true 7
  ⟨[(55, -1)], 0⟩,
  -- 228 root lower column 84 · Q9ProfileRows.eval_nonneg for .free true 4
  ⟨[(84, -1)], 0⟩,
  -- 229 root lower column 87 · Q9ProfileRows.eval_nonneg for .free true 7
  ⟨[(87, -1)], 0⟩,
  -- 230 root lower column 130 · Q9ProfileRows.eval_nonneg for .edge false 8 2
  ⟨[(130, -1)], 0⟩,
  -- 231 root lower column 131 · Q9ProfileRows.eval_nonneg for .edge false 8 3
  ⟨[(131, -1)], 0⟩,
  -- 232 root lower column 132 · Q9ProfileRows.eval_nonneg for .edge false 9 0
  ⟨[(132, -1)], 0⟩,
  -- 233 root lower column 135 · Q9ProfileRows.eval_nonneg for .edge false 9 3
  ⟨[(135, -1)], 0⟩,
  -- 234 root lower column 137 · Q9ProfileRows.eval_nonneg for .edge false 10 1
  ⟨[(137, -1)], 0⟩,
  -- 235 root lower column 139 · Q9ProfileRows.eval_nonneg for .edge false 10 3
  ⟨[(139, -1)], 0⟩,
  -- 236 root lower column 140 · Q9ProfileRows.eval_nonneg for .edge false 11 0
  ⟨[(140, -1)], 0⟩,
  -- 237 root lower column 141 · Q9ProfileRows.eval_nonneg for .edge false 11 1
  ⟨[(141, -1)], 0⟩,
  -- 238 root lower column 143 · Q9ProfileRows.eval_nonneg for .edge false 11 3
  ⟨[(143, -1)], 0⟩,
  -- 239 root lower column 147 · Q9ProfileRows.eval_nonneg for .edge false 12 3
  ⟨[(147, -1)], 0⟩,
  -- 240 root lower column 148 · Q9ProfileRows.eval_nonneg for .edge false 13 0
  ⟨[(148, -1)], 0⟩,
  -- 241 root lower column 150 · Q9ProfileRows.eval_nonneg for .edge false 13 2
  ⟨[(150, -1)], 0⟩,
  -- 242 root lower column 151 · Q9ProfileRows.eval_nonneg for .edge false 13 3
  ⟨[(151, -1)], 0⟩,
  -- 243 root lower column 153 · Q9ProfileRows.eval_nonneg for .edge false 14 1
  ⟨[(153, -1)], 0⟩,
  -- 244 root lower column 155 · Q9ProfileRows.eval_nonneg for .edge false 14 3
  ⟨[(155, -1)], 0⟩,
  -- 245 root lower column 156 · Q9ProfileRows.eval_nonneg for .edge false 15 0
  ⟨[(156, -1)], 0⟩,
  -- 246 root lower column 159 · Q9ProfileRows.eval_nonneg for .edge false 15 3
  ⟨[(159, -1)], 0⟩,
  -- 247 root lower column 164 · Q9ProfileRows.eval_nonneg for .edge true 1 0
  ⟨[(164, -1)], 0⟩,
  -- 248 root lower column 167 · Q9ProfileRows.eval_nonneg for .edge true 1 3
  ⟨[(167, -1)], 0⟩,
  -- 249 root lower column 169 · Q9ProfileRows.eval_nonneg for .edge true 2 1
  ⟨[(169, -1)], 0⟩,
  -- 250 root lower column 171 · Q9ProfileRows.eval_nonneg for .edge true 2 3
  ⟨[(171, -1)], 0⟩,
  -- 251 root lower column 172 · Q9ProfileRows.eval_nonneg for .edge true 3 0
  ⟨[(172, -1)], 0⟩,
  -- 252 root lower column 173 · Q9ProfileRows.eval_nonneg for .edge true 3 1
  ⟨[(173, -1)], 0⟩,
  -- 253 root lower column 174 · Q9ProfileRows.eval_nonneg for .edge true 3 2
  ⟨[(174, -1)], 0⟩,
  -- 254 root lower column 175 · Q9ProfileRows.eval_nonneg for .edge true 3 3
  ⟨[(175, -1)], 0⟩,
  -- 255 root lower column 180 · Q9ProfileRows.eval_nonneg for .edge true 5 0
  ⟨[(180, -1)], 0⟩,
  -- 256 root lower column 181 · Q9ProfileRows.eval_nonneg for .edge true 5 1
  ⟨[(181, -1)], 0⟩,
  -- 257 root lower column 182 · Q9ProfileRows.eval_nonneg for .edge true 5 2
  ⟨[(182, -1)], 0⟩,
  -- 258 root lower column 184 · Q9ProfileRows.eval_nonneg for .edge true 6 0
  ⟨[(184, -1)], 0⟩,
  -- 259 root lower column 185 · Q9ProfileRows.eval_nonneg for .edge true 6 1
  ⟨[(185, -1)], 0⟩,
  -- 260 root lower column 186 · Q9ProfileRows.eval_nonneg for .edge true 6 2
  ⟨[(186, -1)], 0⟩,
  -- 261 root lower column 191 · Q9ProfileRows.eval_nonneg for .edge true 7 3
  ⟨[(191, -1)], 0⟩,
  -- 262 root lower column 195 · Q9ProfileRows.eval_nonneg for .edge true 8 3
  ⟨[(195, -1)], 0⟩,
  -- 263 root lower column 197 · Q9ProfileRows.eval_nonneg for .edge true 9 1
  ⟨[(197, -1)], 0⟩,
  -- 264 root lower column 198 · Q9ProfileRows.eval_nonneg for .edge true 9 2
  ⟨[(198, -1)], 0⟩,
  -- 265 root lower column 199 · Q9ProfileRows.eval_nonneg for .edge true 9 3
  ⟨[(199, -1)], 0⟩,
  -- 266 root lower column 200 · Q9ProfileRows.eval_nonneg for .edge true 10 0
  ⟨[(200, -1)], 0⟩,
  -- 267 root lower column 202 · Q9ProfileRows.eval_nonneg for .edge true 10 2
  ⟨[(202, -1)], 0⟩,
  -- 268 root lower column 203 · Q9ProfileRows.eval_nonneg for .edge true 10 3
  ⟨[(203, -1)], 0⟩,
  -- 269 root lower column 208 · Q9ProfileRows.eval_nonneg for .edge true 12 0
  ⟨[(208, -1)], 0⟩,
  -- 270 root lower column 209 · Q9ProfileRows.eval_nonneg for .edge true 12 1
  ⟨[(209, -1)], 0⟩,
  -- 271 root lower column 211 · Q9ProfileRows.eval_nonneg for .edge true 12 3
  ⟨[(211, -1)], 0⟩,
  -- 272 root lower column 220 · Q9ProfileRows.eval_nonneg for .edge true 15 0
  ⟨[(220, -1)], 0⟩,
  -- 273 root lower column 223 · Q9ProfileRows.eval_nonneg for .edge true 15 3
  ⟨[(223, -1)], 0⟩,
  -- 274 root lower column 226 · Q9ProfileRows.eval_nonneg for .mix 3 1 1
  ⟨[(226, -1)], 0⟩,
  -- 275 root lower column 227 · Q9ProfileRows.eval_nonneg for .mix 3 1 2
  ⟨[(227, -1)], 0⟩,
  -- 276 root lower column 228 · Q9ProfileRows.eval_nonneg for .mix 3 1 3
  ⟨[(228, -1)], 0⟩,
  -- 277 root lower column 229 · Q9ProfileRows.eval_nonneg for .mix 3 1 4
  ⟨[(229, -1)], 0⟩,
  -- 278 root lower column 230 · Q9ProfileRows.eval_nonneg for .mix 3 1 5
  ⟨[(230, -1)], 0⟩,
  -- 279 root lower column 231 · Q9ProfileRows.eval_nonneg for .mix 3 2 1
  ⟨[(231, -1)], 0⟩,
  -- 280 root lower column 232 · Q9ProfileRows.eval_nonneg for .mix 3 2 2
  ⟨[(232, -1)], 0⟩,
  -- 281 root lower column 233 · Q9ProfileRows.eval_nonneg for .mix 3 3 1
  ⟨[(233, -1)], 0⟩,
  -- 282 root lower column 234 · Q9ProfileRows.eval_nonneg for .mix 3 4 1
  ⟨[(234, -1)], 0⟩,
  -- 283 root lower column 236 · Q9ProfileRows.eval_nonneg for .mix 5 1 1
  ⟨[(236, -1)], 0⟩,
  -- 284 root lower column 237 · Q9ProfileRows.eval_nonneg for .mix 5 1 2
  ⟨[(237, -1)], 0⟩,
  -- 285 root lower column 239 · Q9ProfileRows.eval_nonneg for .mix 5 1 4
  ⟨[(239, -1)], 0⟩,
  -- 286 root lower column 241 · Q9ProfileRows.eval_nonneg for .mix 5 2 1
  ⟨[(241, -1)], 0⟩,
  -- 287 root lower column 242 · Q9ProfileRows.eval_nonneg for .mix 5 2 2
  ⟨[(242, -1)], 0⟩,
  -- 288 root lower column 243 · Q9ProfileRows.eval_nonneg for .mix 5 3 1
  ⟨[(243, -1)], 0⟩,
  -- 289 root lower column 244 · Q9ProfileRows.eval_nonneg for .mix 5 4 1
  ⟨[(244, -1)], 0⟩,
  -- 290 root lower column 246 · Q9ProfileRows.eval_nonneg for .mix 6 1 1
  ⟨[(246, -1)], 0⟩,
  -- 291 root lower column 247 · Q9ProfileRows.eval_nonneg for .mix 6 1 2
  ⟨[(247, -1)], 0⟩,
  -- 292 root lower column 249 · Q9ProfileRows.eval_nonneg for .mix 6 1 4
  ⟨[(249, -1)], 0⟩,
  -- 293 root lower column 251 · Q9ProfileRows.eval_nonneg for .mix 6 2 1
  ⟨[(251, -1)], 0⟩,
  -- 294 root lower column 252 · Q9ProfileRows.eval_nonneg for .mix 6 2 2
  ⟨[(252, -1)], 0⟩,
  -- 295 root lower column 253 · Q9ProfileRows.eval_nonneg for .mix 6 3 1
  ⟨[(253, -1)], 0⟩,
  -- 296 root lower column 254 · Q9ProfileRows.eval_nonneg for .mix 6 4 1
  ⟨[(254, -1)], 0⟩,
  -- 297 root lower column 256 · Q9ProfileRows.eval_nonneg for .mix 8 1 1
  ⟨[(256, -1)], 0⟩,
  -- 298 root lower column 257 · Q9ProfileRows.eval_nonneg for .mix 8 1 2
  ⟨[(257, -1)], 0⟩,
  -- 299 root lower column 258 · Q9ProfileRows.eval_nonneg for .mix 8 1 3
  ⟨[(258, -1)], 0⟩,
  -- 300 root lower column 259 · Q9ProfileRows.eval_nonneg for .mix 8 1 4
  ⟨[(259, -1)], 0⟩,
  -- 301 root lower column 261 · Q9ProfileRows.eval_nonneg for .mix 8 2 1
  ⟨[(261, -1)], 0⟩,
  -- 302 root lower column 262 · Q9ProfileRows.eval_nonneg for .mix 8 2 2
  ⟨[(262, -1)], 0⟩,
  -- 303 root lower column 263 · Q9ProfileRows.eval_nonneg for .mix 8 3 1
  ⟨[(263, -1)], 0⟩,
  -- 304 root lower column 266 · Q9ProfileRows.eval_nonneg for .mix 9 1 1
  ⟨[(266, -1)], 0⟩,
  -- 305 root lower column 267 · Q9ProfileRows.eval_nonneg for .mix 9 1 2
  ⟨[(267, -1)], 0⟩,
  -- 306 root lower column 268 · Q9ProfileRows.eval_nonneg for .mix 9 1 3
  ⟨[(268, -1)], 0⟩,
  -- 307 root lower column 269 · Q9ProfileRows.eval_nonneg for .mix 9 1 4
  ⟨[(269, -1)], 0⟩,
  -- 308 root lower column 271 · Q9ProfileRows.eval_nonneg for .mix 9 2 1
  ⟨[(271, -1)], 0⟩,
  -- 309 root lower column 272 · Q9ProfileRows.eval_nonneg for .mix 9 2 2
  ⟨[(272, -1)], 0⟩,
  -- 310 root lower column 273 · Q9ProfileRows.eval_nonneg for .mix 9 3 1
  ⟨[(273, -1)], 0⟩,
  -- 311 root lower column 276 · Q9ProfileRows.eval_nonneg for .mix 10 1 1
  ⟨[(276, -1)], 0⟩,
  -- 312 root lower column 277 · Q9ProfileRows.eval_nonneg for .mix 10 1 2
  ⟨[(277, -1)], 0⟩,
  -- 313 root lower column 278 · Q9ProfileRows.eval_nonneg for .mix 10 1 3
  ⟨[(278, -1)], 0⟩,
  -- 314 root lower column 279 · Q9ProfileRows.eval_nonneg for .mix 10 1 4
  ⟨[(279, -1)], 0⟩,
  -- 315 root lower column 281 · Q9ProfileRows.eval_nonneg for .mix 10 2 1
  ⟨[(281, -1)], 0⟩,
  -- 316 root lower column 282 · Q9ProfileRows.eval_nonneg for .mix 10 2 2
  ⟨[(282, -1)], 0⟩,
  -- 317 root lower column 283 · Q9ProfileRows.eval_nonneg for .mix 10 3 1
  ⟨[(283, -1)], 0⟩,
  -- 318 root lower column 284 · Q9ProfileRows.eval_nonneg for .mix 10 4 1
  ⟨[(284, -1)], 0⟩,
  -- 319 root lower column 286 · Q9ProfileRows.eval_nonneg for .mix 12 1 1
  ⟨[(286, -1)], 0⟩,
  -- 320 root lower column 287 · Q9ProfileRows.eval_nonneg for .mix 12 1 2
  ⟨[(287, -1)], 0⟩,
  -- 321 root lower column 288 · Q9ProfileRows.eval_nonneg for .mix 12 1 3
  ⟨[(288, -1)], 0⟩,
  -- 322 root lower column 289 · Q9ProfileRows.eval_nonneg for .mix 12 1 4
  ⟨[(289, -1)], 0⟩,
  -- 323 root lower column 291 · Q9ProfileRows.eval_nonneg for .mix 12 2 1
  ⟨[(291, -1)], 0⟩,
  -- 324 root lower column 292 · Q9ProfileRows.eval_nonneg for .mix 12 2 2
  ⟨[(292, -1)], 0⟩,
  -- 325 root lower column 293 · Q9ProfileRows.eval_nonneg for .mix 12 3 1
  ⟨[(293, -1)], 0⟩,
  -- 326 root lower column 294 · Q9ProfileRows.eval_nonneg for .mix 12 4 1
  ⟨[(294, -1)], 0⟩,
  -- 327 root lower column 296 · Q9ProfileRows.eval_nonneg for .mix 15 1 1
  ⟨[(296, -1)], 0⟩,
  -- 328 root lower column 297 · Q9ProfileRows.eval_nonneg for .mix 15 1 2
  ⟨[(297, -1)], 0⟩,
  -- 329 root lower column 298 · Q9ProfileRows.eval_nonneg for .mix 15 1 3
  ⟨[(298, -1)], 0⟩,
  -- 330 root lower column 299 · Q9ProfileRows.eval_nonneg for .mix 15 1 4
  ⟨[(299, -1)], 0⟩,
  -- 331 root lower column 301 · Q9ProfileRows.eval_nonneg for .mix 15 2 1
  ⟨[(301, -1)], 0⟩,
  -- 332 root lower column 302 · Q9ProfileRows.eval_nonneg for .mix 15 2 2
  ⟨[(302, -1)], 0⟩,
  -- 333 root lower column 303 · Q9ProfileRows.eval_nonneg for .mix 15 3 1
  ⟨[(303, -1)], 0⟩,
  -- 334 root upper column 8 · Q9ProfileRows.chosen_upper_mixed for .chosen false 8
  ⟨[(8, 1)], 5⟩,
  -- 335 root upper column 11 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 11
  ⟨[(11, 1)], 0⟩,
  -- 336 root upper column 13 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 13
  ⟨[(13, 1)], 0⟩,
  -- 337 root upper column 14 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 14
  ⟨[(14, 1)], 0⟩,
  -- 338 root upper column 16 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 0
  ⟨[(16, 1)], 0⟩,
  -- 339 root upper column 17 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 1
  ⟨[(17, 1)], 0⟩,
  -- 340 root upper column 18 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 2
  ⟨[(18, 1)], 0⟩,
  -- 341 root upper column 20 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 4
  ⟨[(20, 1)], 0⟩,
  -- 342 root upper column 23 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 7
  ⟨[(23, 1)], 0⟩
]

private def node5 : Refutation 314 :=
  (.combination [
    (0, 723519), (1, 1278459), (2, 86580), (4, 456318), (5, 188379), (6, 24846),
    (7, 26250), (8, 26250), (9, 1404), (10, 26250), (11, 26250), (12, 2808),
    (13, 26250), (14, 26250), (15, 2808), (16, 26250), (17, 26250), (18, 2808),
    (20, 26250), (21, 26250), (22, 1872), (23, 26250), (24, 26250), (25, 2808),
    (26, 26250), (27, 26250), (28, 2808), (29, 26250), (30, 26250), (31, 2808),
    (32, 1404), (34, 1404), (35, 1404), (36, 1404), (37, 1404), (39, 1404),
    (40, 1404), (43, 468), (45, 1404), (46, 1404), (47, 1404), (48, 1404),
    (50, 1404), (51, 1404), (53, 1404), (54, 1404), (58, 438885), (59, 184167),
    (60, 1404), (61, 38685), (67, 1404), (68, 38685), (69, 111426), (70, 41119),
    (71, 38685), (72, 111426), (73, 45695), (74, 38685), (75, 38685), (76, 111426),
    (77, 1404), (80, 38311), (81, 42887), (82, 35877), (83, 37281), (85, 39715),
    (88, 37281), (90, 44291), (93, 37281), (94, 7010), (95, 2434), (96, 75549),
    (99, 38685), (102, 38685), (105, 38685), (108, 150111), (110, 1404), (111, 1404),
    (113, 2808), (114, 40089), (115, 1404), (116, 1404), (118, 2808), (119, 79804),
    (120, 1404), (121, 1404), (124, 2808), (125, 84380), (126, 1404), (127, 1404),
    (128, 2808), (129, 40089), (130, 1909245), (131, 156690), (132, 110439), (133, 156690),
    (135, 156690), (136, 2786742), (137, 380376), (138, 773163), (140, 156690), (141, 1540872),
    (142, 87916), (143, 268378), (145, 4472394), (146, 377568), (147, 571758), (148, 135674),
    (149, 221688), (150, 4314330), (151, 462402), (152, 438885), (153, 184167), (154, 4337730),
    (155, 460530), (156, 438885), (157, 186975), (158, 2018511), (159, 239652), (160, 218007),
    (161, 76536), (162, 184167), (164, 2703798), (165, 301842), (166, 281601), (167, 110439),
    (171, 3424521), (172, 373424), (173, 350375), (174, 143422), (180, 159270), (181, 227910),
    (182, 64530), (188, 79560), (189, 86580), (190, 27690), (191, 86580), (194, 14430),
    (195, 110439), (197, 110439), (198, 32499), (199, 77940), (201, 1888), (202, 43553),
    (204, 468), (205, 1404), (207, 2808), (211, 468), (214, 936), (215, 254718),
    (216, 468), (217, 29757), (218, 43485), (219, 72741), (220, 12411), (221, 2434),
    (222, 92546), (223, 7010), (224, 87970), (227, 44277), (228, 44277), (229, 44277),
    (230, 41469), (231, 42873), (232, 1404), (233, 37281), (234, 936), (235, 52500),
    (236, 1404), (237, 52500), (238, 1404), (239, 52500), (242, 52500), (243, 51096),
    (244, 936), (246, 52500), (247, 936), (248, 52500), (250, 52500), (255, 38685),
    (256, 38685), (257, 37281), (259, 37281), (260, 37281), (261, 35877), (262, 37281),
    (263, 37281), (264, 35877), (278, 1521504), (279, 760752), (283, 1141128), (284, 380376),
    (285, 760752), (286, 380376), (287, 351664), (288, 175832), (289, 101806), (290, 263748),
    (291, 87916), (292, 175832), (293, 87916), (294, 696228), (295, 348114), (296, 51470),
    (297, 454334), (298, 106220), (299, 212440), (300, 106220), (301, 650538), (302, 395820),
    (303, 141102), (304, 70551), (305, 372303), (306, 117585), (307, 94068), (308, 633690),
    (309, 381780), (310, 129870), (311, 64935), (312, 360135), (313, 108225), (314, 86580),
    (315, 412812), (316, 271341), (317, 129870), (318, 64935), (319, 249696), (320, 108225),
    (321, 86580), (323, 463770), (324, 292608), (325, 121446), (326, 60723), (327, 272367),
    (328, 101205), (329, 80964), (331, 540968), (332, 334015), (333, 127062), (334, 63531),
    (335, 311902), (336, 104949), (337, 82836), (338, 2340), (339, 276363), (340, 83772),
    (341, 83772), (342, 100002), (343, 252547), (344, 257123), (345, 182604), (346, 323151)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node5_checked : check (⟨[(229, 1)], 0⟩ :: ⟨[(230, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: rows) node5 = true :=
  by decide +kernel

private def node6 : Refutation 314 :=
  (.combination [
    (0, 147), (4, 72), (5, 36), (6, 2), (7, 2), (8, 2),
    (10, 2), (11, 2), (13, 2), (14, 2), (16, 2), (17, 2),
    (20, 2), (21, 2), (23, 2), (24, 2), (26, 2), (27, 2),
    (29, 2), (30, 2), (58, 72), (59, 36), (62, 2), (63, 2),
    (64, 2), (65, 2), (66, 2), (69, 17), (70, 2), (72, 17),
    (73, 2), (76, 17), (78, 2), (79, 2), (80, 4), (81, 4),
    (84, 2), (85, 2), (86, 2), (87, 2), (89, 2), (90, 2),
    (91, 2), (92, 2), (94, 2), (95, 2), (96, 17), (108, 15),
    (130, 322), (131, 18), (132, 24), (133, 18), (135, 18), (136, 831),
    (137, 66), (138, 123), (140, 18), (141, 102), (142, 6), (143, 18),
    (145, 732), (146, 66), (147, 78), (148, 30), (149, 18), (150, 756),
    (151, 72), (152, 72), (153, 36), (154, 756), (155, 72), (156, 72),
    (157, 36), (158, 252), (159, 24), (160, 24), (161, 12), (164, 252),
    (165, 24), (166, 24), (167, 12), (168, 6), (169, 6), (171, 378),
    (172, 36), (173, 36), (174, 18), (195, 24), (196, 24), (199, 24),
    (200, 12), (201, 6), (203, 6), (217, 6), (218, 6), (219, 17),
    (220, 42), (221, 4), (222, 6), (223, 4), (224, 6), (228, 2),
    (229, 2), (231, 2), (235, 4), (237, 4), (239, 4), (242, 4),
    (243, 4), (246, 4), (248, 4), (250, 4), (251, 2), (252, 2),
    (253, 2), (254, 2), (258, 2), (265, 2), (266, 4), (269, 2),
    (272, 2), (275, 4), (277, 2), (278, 264), (279, 183), (280, 102),
    (282, 75), (283, 198), (284, 117), (285, 132), (286, 66), (287, 24),
    (288, 12), (289, 6), (290, 18), (291, 6), (292, 12), (293, 6),
    (294, 84), (295, 42), (296, 6), (297, 48), (298, 6), (299, 12),
    (300, 6), (301, 72), (302, 36), (305, 36), (308, 72), (309, 36),
    (312, 36), (315, 24), (316, 12), (319, 12), (323, 24), (324, 12),
    (327, 12), (331, 36), (332, 18), (335, 18), (340, 6), (341, 6),
    (343, 25), (344, 25), (345, 8), (346, 27)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node6_checked : check (⟨[(229, -1)], -1⟩ :: ⟨[(230, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: rows) node6 = true :=
  by decide +kernel

private def node4 : Refutation 314 :=
  .split 229 0 node5 node6

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node4_checked : check (⟨[(230, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: rows) node4 = true :=
  Bool.and_eq_true_iff.mpr ⟨node5_checked, node6_checked⟩

private def node7 : Refutation 314 :=
  (.combination [
    (0, 18), (3, 2), (4, 1), (57, 2), (58, 1), (129, 9),
    (131, 1), (132, 1), (134, 1), (135, 21), (136, 2), (137, 2),
    (138, 1), (144, 21), (145, 2), (146, 2), (147, 1), (148, 1),
    (149, 21), (150, 2), (151, 2), (152, 1), (153, 21), (154, 2),
    (155, 2), (156, 1), (157, 21), (158, 2), (159, 2), (160, 1),
    (162, 1), (163, 21), (164, 2), (165, 2), (166, 1), (169, 1),
    (170, 21), (171, 2), (172, 2), (173, 1), (174, 6), (175, 1),
    (176, 6), (177, 1), (178, 6), (181, 1), (197, 1), (277, 2),
    (278, 1), (282, 1), (293, 2), (294, 1), (296, 1), (300, 2),
    (301, 1), (304, 1), (307, 2), (308, 1), (311, 1), (314, 2),
    (315, 1), (318, 1), (322, 2), (323, 1), (326, 1), (330, 2),
    (331, 1), (334, 1), (342, 1), (343, 1), (345, 1)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node7_checked : check (⟨[(230, -1)], -1⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: rows) node7 = true :=
  by decide +kernel

private def node3 : Refutation 314 :=
  .split 230 0 node4 node7

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node3_checked : check (⟨[(275, 1)], 0⟩ :: ⟨[(224, 1)], 26⟩ :: rows) node3 = true :=
  Bool.and_eq_true_iff.mpr ⟨node4_checked, node7_checked⟩

private def node8 : Refutation 314 :=
  (.combination [
    (0, 1564320), (1, 11280), (2, 240000), (3, 100440), (4, 17440), (5, 17440),
    (6, 17440), (8, 17440), (9, 17440), (11, 17440), (12, 17440), (14, 17440),
    (15, 17440), (17, 720), (18, 17440), (19, 17440), (21, 17440), (22, 17440),
    (23, 720), (24, 17440), (25, 17440), (27, 17440), (28, 17440), (29, 720),
    (32, 720), (36, 720), (37, 720), (38, 720), (42, 720), (45, 720),
    (46, 720), (50, 720), (51, 720), (52, 720), (56, 231120), (57, 99000),
    (59, 24800), (66, 24800), (67, 24800), (68, 24800), (69, 24800), (70, 24800),
    (71, 26240), (72, 24800), (73, 24800), (74, 24800), (78, 24800), (79, 26240),
    (80, 24800), (81, 24800), (83, 24800), (86, 23360), (88, 26240), (91, 24800),
    (92, 1440), (97, 24800), (100, 24800), (103, 24800), (106, 49600), (112, 24800),
    (117, 49600), (118, 1440), (119, 1440), (120, 1440), (121, 1440), (122, 1440),
    (123, 52480), (127, 24800), (128, 1015160), (129, 117840), (130, 34920), (131, 117840),
    (132, 34920), (133, 117840), (134, 2618760), (135, 187680), (136, 305520), (137, 74200),
    (138, 117840), (139, 2618760), (140, 187680), (141, 305520), (142, 74200), (143, 2623080),
    (144, 187680), (145, 309840), (146, 72760), (147, 119280), (148, 2288760), (149, 242160),
    (150, 231120), (151, 99000), (152, 2288760), (153, 242160), (154, 231120), (155, 99000),
    (156, 1566960), (157, 170880), (158, 161280), (159, 65520), (160, 99000), (162, 1566960),
    (163, 170880), (164, 161280), (165, 65520), (166, 99000), (169, 1585680), (170, 175200),
    (171, 164160), (172, 65520), (181, 792720), (184, 132120), (185, 792720), (188, 132120),
    (189, 38400), (190, 38400), (191, 44160), (192, 20160), (195, 34920), (197, 34920),
    (201, 33480), (202, 1440), (203, 720), (204, 237), (205, 957), (207, 720),
    (218, 78560), (220, 78560), (221, 2880), (222, 80000), (224, 2880), (225, 28960),
    (226, 28960), (227, 28960), (228, 28960), (229, 28960), (231, 24800), (233, 34880),
    (234, 720), (235, 35600), (237, 34880), (238, 720), (239, 720), (240, 35600),
    (241, 34880), (242, 720), (243, 720), (244, 35600), (246, 34880), (247, 720),
    (248, 35600), (253, 24800), (254, 24800), (255, 24800), (257, 24800), (258, 24800),
    (259, 24800), (260, 23360), (261, 23360), (262, 23360), (269, 1440), (272, 1440),
    (274, 1440), (276, 305520), (277, 152760), (279, 157120), (281, 192040), (282, 39280),
    (283, 78560), (284, 39280), (285, 305520), (286, 152760), (287, 157120), (288, 192040),
    (289, 39280), (290, 78560), (291, 39280), (292, 314160), (293, 157080), (294, 155680),
    (295, 199240), (296, 42160), (297, 84320), (298, 42160), (299, 330480), (300, 198360),
    (301, 66240), (302, 33120), (303, 187320), (304, 55200), (305, 44160), (306, 330480),
    (307, 198360), (308, 66240), (309, 33120), (310, 187320), (311, 55200), (312, 44160),
    (313, 252000), (314, 156240), (315, 60480), (316, 30240), (317, 146640), (318, 50880),
    (319, 41280), (320, 1440), (321, 252000), (322, 156240), (323, 60480), (324, 30240),
    (325, 146640), (326, 50880), (327, 41280), (328, 1440), (329, 263520), (330, 164880),
    (331, 66240), (332, 33120), (333, 153840), (334, 55200), (335, 44160), (337, 143160),
    (338, 143160), (339, 34080), (340, 68240), (341, 117840), (342, 119280), (343, 119280),
    (344, 120720)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node8_checked : check (⟨[(275, -1)], -1⟩ :: ⟨[(224, 1)], 26⟩ :: rows) node8 = true :=
  by decide +kernel

private def node2 : Refutation 314 :=
  .split 275 0 node3 node8

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node2_checked : check (⟨[(224, 1)], 26⟩ :: rows) node2 = true :=
  Bool.and_eq_true_iff.mpr ⟨node3_checked, node8_checked⟩

private def node9 : Refutation 314 :=
  (.combination [
    (0, 214932), (1, 276456), (2, 161472), (3, 47364), (4, 19164), (5, 19164),
    (7, 19164), (8, 19164), (10, 19164), (11, 19164), (13, 19164), (14, 19164),
    (17, 19164), (18, 19164), (20, 19164), (21, 19164), (23, 19164), (24, 19164),
    (26, 19164), (27, 19164), (28, 12288), (29, 28200), (30, 28200), (31, 28200),
    (32, 28200), (33, 28200), (34, 28200), (36, 28200), (37, 28200), (38, 12288),
    (39, 28200), (40, 28200), (44, 28200), (45, 28200), (46, 12288), (47, 28200),
    (48, 28200), (49, 12288), (51, 40488), (52, 28200), (53, 28200), (54, 28200),
    (55, 245424), (56, 105072), (65, 14336), (68, 14336), (71, 14336), (79, 14336),
    (94, 14336), (95, 14336), (97, 14336), (98, 14336), (100, 14336), (101, 14336),
    (103, 14336), (104, 14336), (106, 14336), (109, 14336), (114, 14336), (115, 14336),
    (120, 14336), (121, 14336), (127, 1051488), (128, 218964), (130, 218964), (132, 218964),
    (133, 2444652), (134, 218964), (135, 245424), (136, 105072), (137, 218964), (138, 2444652),
    (139, 218964), (140, 245424), (141, 105072), (142, 2444652), (143, 218964), (144, 245424),
    (145, 105072), (146, 218964), (147, 2534259), (148, 383268), (149, 318483), (150, 62064),
    (151, 2619840), (152, 361056), (153, 288432), (154, 76872), (155, 2619840), (156, 361056),
    (157, 288432), (158, 76872), (159, 105072), (161, 2619840), (162, 361056), (163, 288432),
    (164, 76872), (165, 105072), (166, 105072), (168, 2570688), (169, 397920), (170, 245424),
    (171, 52296), (181, 92736), (182, 171864), (183, 44100), (184, 207312), (185, 57288),
    (187, 44100), (188, 114576), (189, 150024), (191, 44100), (202, 7404), (204, 7404),
    (205, 13864), (207, 13864), (209, 13864), (210, 40488), (211, 52776), (212, 96252),
    (214, 96252), (215, 96252), (217, 17640), (219, 17640), (221, 17640), (222, 30051),
    (224, 113892), (225, 113892), (226, 113892), (227, 113892), (228, 113892), (232, 94728),
    (234, 94728), (236, 94728), (239, 94728), (240, 94728), (243, 94728), (245, 94728),
    (247, 66528), (263, 14336), (264, 14336), (265, 14336), (266, 14336), (267, 14336),
    (268, 14336), (269, 14336), (270, 14336), (271, 14336), (272, 14336), (275, 245424),
    (276, 122712), (278, 35280), (280, 131532), (281, 8820), (282, 17640), (283, 8820),
    (284, 245424), (285, 122712), (286, 35280), (287, 131532), (288, 8820), (289, 17640),
    (290, 8820), (291, 245424), (292, 122712), (293, 35280), (294, 131532), (295, 8820),
    (296, 17640), (297, 8820), (298, 901548), (299, 645129), (300, 388710), (301, 194355),
    (302, 580344), (303, 323925), (304, 259140), (305, 692496), (306, 480936), (307, 269376),
    (308, 134688), (309, 422176), (310, 210616), (311, 151856), (312, 692496), (313, 480936),
    (314, 269376), (315, 134688), (316, 422176), (317, 210616), (318, 151856), (320, 692496),
    (321, 480936), (322, 269376), (323, 134688), (324, 422176), (325, 210616), (326, 151856),
    (328, 667920), (329, 474792), (330, 281664), (331, 140832), (332, 375072), (333, 181944),
    (334, 82224), (336, 268272), (337, 268272), (338, 268272), (339, 40796), (340, 40796),
    (341, 40796), (342, 40796), (343, 26460)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node9_checked : check (⟨[(224, -1)], -27⟩ :: rows) node9 = true :=
  by decide +kernel

private def certificate : Refutation 314 :=
  .split 224 26 node2 node9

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
  | false => {0, 1, 2, 4, 7}
  | true => {11, 13, 14}

private def exposures : List (Bool × Q9MonochromaticProfiles.Mask) := [(false, 0), (false, 1), (false, 2), (false, 4), (false, 7), (true, 11), (true, 13), (true, 14)]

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
  .edgeTarget false 2 3,
  .chosenDegree false 3 false,
  .oppositeDegree false 3 true,
  .edgeSource false 3 3,
  .edgeTarget false 3 3,
  .chosenDegree false 4 false,
  .oppositeDegree false 4 true,
  .edgeTarget false 4 3,
  .chosenDegree false 5 false,
  .oppositeDegree false 5 true,
  .edgeTarget false 5 3,
  .chosenDegree false 6 false,
  .oppositeDegree false 6 true,
  .edgeTarget false 6 3,
  .chosenDegree false 7 false,
  .oppositeDegree false 7 true,
  .edgeTarget false 7 3,
  .chosenDegree false 8 true,
  .oppositeDegree false 8 false,
  .chosenDegree false 9 true,
  .oppositeDegree false 9 false,
  .chosenDegree false 10 true,
  .oppositeDegree false 10 false,
  .edgeSource false 10 0,
  .chosenDegree false 11 true,
  .oppositeDegree false 11 false,
  .edgeSource false 11 2,
  .chosenDegree false 12 true,
  .oppositeDegree false 12 false,
  .edgeSource false 12 0,
  .edgeTarget false 12 0,
  .edgeTarget false 12 1,
  .chosenDegree false 13 true,
  .oppositeDegree false 13 false,
  .edgeSource false 13 1,
  .chosenDegree false 14 true,
  .oppositeDegree false 14 false,
  .edgeSource false 14 0,
  .chosenDegree false 15 true,
  .oppositeDegree false 15 false,
  .edgeTarget false 15 0,
  .edgeTarget false 15 1,
  .edgeTarget false 15 2,
  .chosenSum true true,
  .oppositeSum true true,
  .edgeSum true 2 true,
  .edgeSum true 3 true,
  .edgeSum true 3 false,
  .chosenDegree true 0 false,
  .oppositeDegree true 0 true,
  .edgeTarget true 0 0,
  .edgeTarget true 0 1,
  .edgeTarget true 0 2,
  .edgeSource true 0 3,
  .edgeSource true 1 1,
  .edgeSource true 1 2,
  .edgeSource true 1 3,
  .edgeSource true 2 0,
  .edgeSource true 2 2,
  .edgeSource true 2 3,
  .chosenDegree true 3 true,
  .oppositeDegree true 3 false,
  .chosenDegree true 4 true,
  .chosenDegree true 4 false,
  .oppositeDegree true 4 true,
  .edgeSource true 4 0,
  .edgeSource true 4 1,
  .edgeSource true 4 3,
  .chosenDegree true 5 true,
  .chosenDegree true 5 false,
  .oppositeDegree true 5 false,
  .edgeTarget true 5 1,
  .edgeTarget true 5 2,
  .chosenDegree true 6 true,
  .chosenDegree true 6 false,
  .oppositeDegree true 6 false,
  .edgeTarget true 6 0,
  .edgeTarget true 6 2,
  .chosenDegree true 7 true,
  .edgeSource true 7 0,
  .edgeSource true 7 1,
  .edgeSource true 7 2,
  .chosenDegree true 8 true,
  .oppositeDegree true 8 false,
  .edgeTarget true 8 3,
  .chosenDegree true 9 true,
  .oppositeDegree true 9 false,
  .edgeTarget true 9 3,
  .chosenDegree true 10 true,
  .oppositeDegree true 10 false,
  .edgeTarget true 10 3,
  .edgeTarget true 11 0,
  .edgeTarget true 11 1,
  .edgeTarget true 11 3,
  .chosenDegree true 12 true,
  .chosenDegree true 12 false,
  .oppositeDegree true 12 true,
  .oppositeDegree true 12 false,
  .edgeSource true 12 2,
  .edgeTarget true 12 3,
  .chosenDegree true 13 false,
  .oppositeDegree true 13 true,
  .edgeTarget true 13 0,
  .edgeTarget true 13 2,
  .edgeTarget true 13 3,
  .chosenDegree true 14 false,
  .oppositeDegree true 14 true,
  .edgeTarget true 14 0,
  .edgeTarget true 14 1,
  .edgeTarget true 14 2,
  .edgeTarget true 14 3,
  .chosenDegree true 15 false,
  .oppositeDegree true 15 true,
  .edgeSource true 15 2,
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
  .mixedOneHot 12 false,
  .mixedChosen false 12 false,
  .mixedChosen true 12 false,
  .mixedOpposite 12,
  .totalCap 13,
  .totalCap 14,
  .exposedJoint true 14,
  .mixedOneHot 15 false,
  .mixedChosen false 15 false,
  .mixedChosen true 15 false,
  .mixedOpposite 15,
  .exposureLink false 1 1,
  .exposureCap false 1,
  .exposureLink false 2 0,
  .exposureCap false 2,
  .exposureLink false 7 2,
  .exposureLink false 7 1,
  .exposureLink false 7 0,
  .exposureCap false 7,
  .exposureLink true 11 1,
  .exposureLink true 11 0,
  .exposureLink true 11 2,
  .exposureCap true 11,
  .exposureLink true 13 2,
  .exposureLink true 13 0,
  .exposureLink true 13 1,
  .exposureCap true 13,
  .exposureLink true 14 2,
  .exposureLink true 14 1,
  .exposureLink true 14 0,
  .exposureCap true 14,
  .midpointJoint 1 13 5 2 3,
  .midpointJoint 2 11 10 3 0,
  .midpointJoint 2 14 10 3 2,
  .midpointJoint 4 13 5 0 3,
  .midpointJoint 4 14 12 3 1,
  .midpointJoint 7 11 15 3 2,
  .midpointJoint 7 13 5 1 3,
  .midpointJoint 7 13 15 3 1,
  .midpointJoint 7 14 15 3 0,
  .crossOpposite false 7 3,
  .mixedFree false 8,
  .mixedFiveFree false 8,
  .mixedFiveOpposite false 8,
  .receiver false 9,
  .mixedFiveOpposite false 9,
  .receiver false 10,
  .mixedFree false 12,
  .receiver false 12,
  .mixedFree false 15,
  .receiver false 15,
  .crossOpposite true 11 3,
  .crossOpposite true 13 0,
  .crossOpposite true 13 3,
  .crossOpposite true 14 3,
  .mixedFree true 3,
  .receiver true 3,
  .mixedFree true 5,
  .receiver true 5,
  .mixedFree true 6,
  .receiver true 6,
  .chosenLowerMixed true 8,
  .nonneg (.opposite false 14),
  .nonneg (.opposite true 0),
  .nonneg (.opposite true 1),
  .nonneg (.opposite true 2),
  .nonneg (.opposite true 4),
  .nonneg (.opposite true 7),
  .nonneg (.free true 4),
  .nonneg (.free true 7),
  .nonneg (.edge false 8 2),
  .nonneg (.edge false 8 3),
  .nonneg (.edge false 9 0),
  .nonneg (.edge false 9 3),
  .nonneg (.edge false 10 1),
  .nonneg (.edge false 10 3),
  .nonneg (.edge false 11 0),
  .nonneg (.edge false 11 1),
  .nonneg (.edge false 11 3),
  .nonneg (.edge false 12 3),
  .nonneg (.edge false 13 0),
  .nonneg (.edge false 13 2),
  .nonneg (.edge false 13 3),
  .nonneg (.edge false 14 1),
  .nonneg (.edge false 14 3),
  .nonneg (.edge false 15 0),
  .nonneg (.edge false 15 3),
  .nonneg (.edge true 1 0),
  .nonneg (.edge true 1 3),
  .nonneg (.edge true 2 1),
  .nonneg (.edge true 2 3),
  .nonneg (.edge true 3 0),
  .nonneg (.edge true 3 1),
  .nonneg (.edge true 3 2),
  .nonneg (.edge true 3 3),
  .nonneg (.edge true 5 0),
  .nonneg (.edge true 5 1),
  .nonneg (.edge true 5 2),
  .nonneg (.edge true 6 0),
  .nonneg (.edge true 6 1),
  .nonneg (.edge true 6 2),
  .nonneg (.edge true 7 3),
  .nonneg (.edge true 8 3),
  .nonneg (.edge true 9 1),
  .nonneg (.edge true 9 2),
  .nonneg (.edge true 9 3),
  .nonneg (.edge true 10 0),
  .nonneg (.edge true 10 2),
  .nonneg (.edge true 10 3),
  .nonneg (.edge true 12 0),
  .nonneg (.edge true 12 1),
  .nonneg (.edge true 12 3),
  .nonneg (.edge true 15 0),
  .nonneg (.edge true 15 3),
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
  .nonneg (.mix 5 1 4),
  .nonneg (.mix 5 2 1),
  .nonneg (.mix 5 2 2),
  .nonneg (.mix 5 3 1),
  .nonneg (.mix 5 4 1),
  .nonneg (.mix 6 1 1),
  .nonneg (.mix 6 1 2),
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
  .chosenUpperMixed false 8,
  .chosenZero false 11,
  .chosenZero false 13,
  .chosenZero false 14,
  .chosenZero true 0,
  .chosenZero true 1,
  .chosenZero true 2,
  .chosenZero true 4,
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

end Q9DisconnectedEightReplay35
