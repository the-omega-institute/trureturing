/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9DisconnectedEightReplay61
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact integer refutation for a disconnected eight-pure representative. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9IntegerProfileReplay
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9DisconnectedRowCatalogue

-- Generated from disconnected-exact.jsonl line 61 by generate.py.
-- Pure false masks [0, 3, 5, 6] and pure true masks [9, 10, 12, 15].
-- Row comments name the source and its explicit colour, mask and axis arguments.
-- Lean checks the annotations against the exact sparse rows and layout.

/-! Verified row and integer certificates for a transverse orbit representative. -/

set_option autoImplicit false

namespace Q9DisconnectedEightReplay61
open D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9IntegerProfileReplay

private def rows : List (Row 314) := [
  -- 0 matrix[0] lower · Q9ProfileRows.chosen_sum(false) [equality, right ≤ left]
  ⟨[(0, -1), (1, -1), (2, -1), (3, -1), (4, -1), (5, -1), (6, -1), (7, -1), (8, -1), (9, -1), (10, -1), (11, -1), (12, -1), (13, -1), (14, -1), (15, -1), (224, 3)], 0⟩,
  -- 1 matrix[1] lower · Q9ProfileRows.opposite_sum(false) [equality, right ≤ left]
  ⟨[(32, -1), (33, -1), (34, -1), (35, -1), (36, -1), (37, -1), (38, -1), (39, -1), (40, -1), (41, -1), (42, -1), (43, -1), (44, -1), (45, -1), (46, -1), (47, -1), (224, 3)], 0⟩,
  -- 2 matrix[6] lower · Q9ProfileRows.edge_sum(false, 3) [equality, right ≤ left]
  ⟨[(99, -1), (103, -1), (107, -1), (111, -1), (115, -1), (119, -1), (123, -1), (127, -1), (131, -1), (135, -1), (139, -1), (143, -1), (147, -1), (151, -1), (155, -1), (159, -1), (224, 1)], 0⟩,
  -- 3 matrix[6] upper · Q9ProfileRows.edge_sum(false, 3) [equality, left ≤ right]
  ⟨[(99, 1), (103, 1), (107, 1), (111, 1), (115, 1), (119, 1), (123, 1), (127, 1), (131, 1), (135, 1), (139, 1), (143, 1), (147, 1), (151, 1), (155, 1), (159, 1), (224, -1)], 0⟩,
  -- 4 matrix[7] upper · Q9ProfileRows.chosen_degree(false, 0) [equality, left ≤ right]
  ⟨[(0, 3), (64, -1), (96, -1), (97, -1), (98, -1), (99, -1)], 0⟩,
  -- 5 matrix[8] lower · Q9ProfileRows.opposite_degree(false, 0) [equality, right ≤ left]
  ⟨[(32, -3), (64, 1), (100, 1), (105, 1), (114, 1), (131, 1)], 0⟩,
  -- 6 matrix[22] upper · Q9ProfileRows.edge_target(false, 0, 3)
  ⟨[(40, -1), (99, 1)], 0⟩,
  -- 7 matrix[25] upper · Q9ProfileRows.chosen_degree(false, 1) [equality, left ≤ right]
  ⟨[(1, 3), (65, -1), (100, -1), (101, -1), (102, -1), (103, -1)], 0⟩,
  -- 8 matrix[26] lower · Q9ProfileRows.opposite_degree(false, 1) [equality, right ≤ left]
  ⟨[(33, -3), (65, 1), (96, 1), (109, 1), (118, 1), (135, 1)], 0⟩,
  -- 9 matrix[40] upper · Q9ProfileRows.edge_target(false, 1, 3)
  ⟨[(41, -1), (103, 1)], 0⟩,
  -- 10 matrix[43] upper · Q9ProfileRows.chosen_degree(false, 2) [equality, left ≤ right]
  ⟨[(2, 3), (66, -1), (104, -1), (105, -1), (106, -1), (107, -1)], 0⟩,
  -- 11 matrix[44] lower · Q9ProfileRows.opposite_degree(false, 2) [equality, right ≤ left]
  ⟨[(34, -3), (66, 1), (97, 1), (108, 1), (122, 1), (139, 1)], 0⟩,
  -- 12 matrix[58] upper · Q9ProfileRows.edge_target(false, 2, 3)
  ⟨[(42, -1), (107, 1)], 0⟩,
  -- 13 matrix[61] upper · Q9ProfileRows.chosen_degree(false, 3) [equality, left ≤ right]
  ⟨[(3, 3), (67, -1), (108, -1), (109, -1), (110, -1), (111, -1)], 0⟩,
  -- 14 matrix[62] lower · Q9ProfileRows.opposite_degree(false, 3) [equality, right ≤ left]
  ⟨[(35, -3), (67, 1), (101, 1), (104, 1), (126, 1), (143, 1)], 0⟩,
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
  -- 28 matrix[151] upper · Q9ProfileRows.chosen_degree(false, 8) [equality, left ≤ right]
  ⟨[(8, 3), (72, -1), (128, -1), (129, -1), (130, -1), (131, -1)], 0⟩,
  -- 29 matrix[152] lower · Q9ProfileRows.opposite_degree(false, 8) [equality, right ≤ left]
  ⟨[(40, -3), (72, 1), (99, 1), (132, 1), (137, 1), (146, 1)], 0⟩,
  -- 30 matrix[152] upper · Q9ProfileRows.opposite_degree(false, 8) [equality, left ≤ right]
  ⟨[(40, 3), (72, -1), (99, -1), (132, -1), (137, -1), (146, -1)], 0⟩,
  -- 31 matrix[165] upper · Q9ProfileRows.edge_source(false, 8, 3)
  ⟨[(8, -1), (131, 1)], 0⟩,
  -- 32 matrix[169] upper · Q9ProfileRows.chosen_degree(false, 9) [equality, left ≤ right]
  ⟨[(9, 3), (73, -1), (132, -1), (133, -1), (134, -1), (135, -1)], 0⟩,
  -- 33 matrix[170] lower · Q9ProfileRows.opposite_degree(false, 9) [equality, right ≤ left]
  ⟨[(41, -3), (73, 1), (103, 1), (128, 1), (141, 1), (150, 1)], 0⟩,
  -- 34 matrix[171] upper · Q9ProfileRows.edge_source(false, 9, 0)
  ⟨[(9, -1), (132, 1)], 0⟩,
  -- 35 matrix[175] upper · Q9ProfileRows.edge_source(false, 9, 1)
  ⟨[(9, -1), (133, 1)], 0⟩,
  -- 36 matrix[179] upper · Q9ProfileRows.edge_source(false, 9, 2)
  ⟨[(9, -1), (134, 1)], 0⟩,
  -- 37 matrix[183] upper · Q9ProfileRows.edge_source(false, 9, 3)
  ⟨[(9, -1), (135, 1)], 0⟩,
  -- 38 matrix[187] upper · Q9ProfileRows.chosen_degree(false, 10) [equality, left ≤ right]
  ⟨[(10, 3), (74, -1), (136, -1), (137, -1), (138, -1), (139, -1)], 0⟩,
  -- 39 matrix[188] lower · Q9ProfileRows.opposite_degree(false, 10) [equality, right ≤ left]
  ⟨[(42, -3), (74, 1), (107, 1), (129, 1), (140, 1), (154, 1)], 0⟩,
  -- 40 matrix[189] upper · Q9ProfileRows.edge_source(false, 10, 0)
  ⟨[(10, -1), (136, 1)], 0⟩,
  -- 41 matrix[193] upper · Q9ProfileRows.edge_source(false, 10, 1)
  ⟨[(10, -1), (137, 1)], 0⟩,
  -- 42 matrix[197] upper · Q9ProfileRows.edge_source(false, 10, 2)
  ⟨[(10, -1), (138, 1)], 0⟩,
  -- 43 matrix[201] upper · Q9ProfileRows.edge_source(false, 10, 3)
  ⟨[(10, -1), (139, 1)], 0⟩,
  -- 44 matrix[205] upper · Q9ProfileRows.chosen_degree(false, 11) [equality, left ≤ right]
  ⟨[(11, 3), (75, -1), (140, -1), (141, -1), (142, -1), (143, -1)], 0⟩,
  -- 45 matrix[206] lower · Q9ProfileRows.opposite_degree(false, 11) [equality, right ≤ left]
  ⟨[(43, -3), (75, 1), (111, 1), (133, 1), (136, 1), (158, 1)], 0⟩,
  -- 46 matrix[206] upper · Q9ProfileRows.opposite_degree(false, 11) [equality, left ≤ right]
  ⟨[(43, 3), (75, -1), (111, -1), (133, -1), (136, -1), (158, -1)], 0⟩,
  -- 47 matrix[219] upper · Q9ProfileRows.edge_source(false, 11, 3)
  ⟨[(11, -1), (143, 1)], 0⟩,
  -- 48 matrix[223] upper · Q9ProfileRows.chosen_degree(false, 12) [equality, left ≤ right]
  ⟨[(12, 3), (76, -1), (144, -1), (145, -1), (146, -1), (147, -1)], 0⟩,
  -- 49 matrix[224] lower · Q9ProfileRows.opposite_degree(false, 12) [equality, right ≤ left]
  ⟨[(44, -3), (76, 1), (115, 1), (130, 1), (148, 1), (153, 1)], 0⟩,
  -- 50 matrix[225] upper · Q9ProfileRows.edge_source(false, 12, 0)
  ⟨[(12, -1), (144, 1)], 0⟩,
  -- 51 matrix[229] upper · Q9ProfileRows.edge_source(false, 12, 1)
  ⟨[(12, -1), (145, 1)], 0⟩,
  -- 52 matrix[233] upper · Q9ProfileRows.edge_source(false, 12, 2)
  ⟨[(12, -1), (146, 1)], 0⟩,
  -- 53 matrix[237] upper · Q9ProfileRows.edge_source(false, 12, 3)
  ⟨[(12, -1), (147, 1)], 0⟩,
  -- 54 matrix[241] lower · Q9ProfileRows.chosen_degree(false, 13) [equality, right ≤ left]
  ⟨[(13, -3), (77, 1), (148, 1), (149, 1), (150, 1), (151, 1)], 0⟩,
  -- 55 matrix[242] upper · Q9ProfileRows.opposite_degree(false, 13) [equality, left ≤ right]
  ⟨[(45, 3), (77, -1), (119, -1), (134, -1), (144, -1), (157, -1)], 0⟩,
  -- 56 matrix[255] upper · Q9ProfileRows.edge_source(false, 13, 3)
  ⟨[(13, -1), (151, 1)], 0⟩,
  -- 57 matrix[259] upper · Q9ProfileRows.chosen_degree(false, 14) [equality, left ≤ right]
  ⟨[(14, 3), (78, -1), (152, -1), (153, -1), (154, -1), (155, -1)], 0⟩,
  -- 58 matrix[260] lower · Q9ProfileRows.opposite_degree(false, 14) [equality, right ≤ left]
  ⟨[(46, -3), (78, 1), (123, 1), (138, 1), (145, 1), (156, 1)], 0⟩,
  -- 59 matrix[260] upper · Q9ProfileRows.opposite_degree(false, 14) [equality, left ≤ right]
  ⟨[(46, 3), (78, -1), (123, -1), (138, -1), (145, -1), (156, -1)], 0⟩,
  -- 60 matrix[273] upper · Q9ProfileRows.edge_source(false, 14, 3)
  ⟨[(14, -1), (155, 1)], 0⟩,
  -- 61 matrix[277] upper · Q9ProfileRows.chosen_degree(false, 15) [equality, left ≤ right]
  ⟨[(15, 3), (79, -1), (156, -1), (157, -1), (158, -1), (159, -1)], 0⟩,
  -- 62 matrix[278] lower · Q9ProfileRows.opposite_degree(false, 15) [equality, right ≤ left]
  ⟨[(47, -3), (79, 1), (127, 1), (142, 1), (149, 1), (152, 1)], 0⟩,
  -- 63 matrix[279] upper · Q9ProfileRows.edge_source(false, 15, 0)
  ⟨[(15, -1), (156, 1)], 0⟩,
  -- 64 matrix[283] upper · Q9ProfileRows.edge_source(false, 15, 1)
  ⟨[(15, -1), (157, 1)], 0⟩,
  -- 65 matrix[287] upper · Q9ProfileRows.edge_source(false, 15, 2)
  ⟨[(15, -1), (158, 1)], 0⟩,
  -- 66 matrix[291] upper · Q9ProfileRows.edge_source(false, 15, 3)
  ⟨[(15, -1), (159, 1)], 0⟩,
  -- 67 matrix[295] lower · Q9ProfileRows.chosen_sum(true) [equality, right ≤ left]
  ⟨[(16, -1), (17, -1), (18, -1), (19, -1), (20, -1), (21, -1), (22, -1), (23, -1), (24, -1), (25, -1), (26, -1), (27, -1), (28, -1), (29, -1), (30, -1), (31, -1), (225, 3)], 0⟩,
  -- 68 matrix[296] lower · Q9ProfileRows.opposite_sum(true) [equality, right ≤ left]
  ⟨[(48, -1), (49, -1), (50, -1), (51, -1), (52, -1), (53, -1), (54, -1), (55, -1), (56, -1), (57, -1), (58, -1), (59, -1), (60, -1), (61, -1), (62, -1), (63, -1), (225, 3)], 0⟩,
  -- 69 matrix[301] lower · Q9ProfileRows.edge_sum(true, 3) [equality, right ≤ left]
  ⟨[(163, -1), (167, -1), (171, -1), (175, -1), (179, -1), (183, -1), (187, -1), (191, -1), (195, -1), (199, -1), (203, -1), (207, -1), (211, -1), (215, -1), (219, -1), (223, -1), (225, 1)], 0⟩,
  -- 70 matrix[304] upper · Q9ProfileRows.edge_source(true, 0, 0)
  ⟨[(16, -1), (160, 1)], 0⟩,
  -- 71 matrix[308] upper · Q9ProfileRows.edge_source(true, 0, 1)
  ⟨[(16, -1), (161, 1)], 0⟩,
  -- 72 matrix[312] upper · Q9ProfileRows.edge_source(true, 0, 2)
  ⟨[(16, -1), (162, 1)], 0⟩,
  -- 73 matrix[321] upper · Q9ProfileRows.opposite_degree(true, 1) [equality, left ≤ right]
  ⟨[(49, 3), (81, -1), (160, -1), (173, -1), (182, -1), (199, -1)], 0⟩,
  -- 74 matrix[339] upper · Q9ProfileRows.opposite_degree(true, 2) [equality, left ≤ right]
  ⟨[(50, 3), (82, -1), (161, -1), (172, -1), (186, -1), (203, -1)], 0⟩,
  -- 75 matrix[358] upper · Q9ProfileRows.edge_source(true, 3, 0)
  ⟨[(19, -1), (172, 1)], 0⟩,
  -- 76 matrix[362] upper · Q9ProfileRows.edge_source(true, 3, 1)
  ⟨[(19, -1), (173, 1)], 0⟩,
  -- 77 matrix[366] upper · Q9ProfileRows.edge_source(true, 3, 2)
  ⟨[(19, -1), (174, 1)], 0⟩,
  -- 78 matrix[375] upper · Q9ProfileRows.opposite_degree(true, 4) [equality, left ≤ right]
  ⟨[(52, 3), (84, -1), (162, -1), (180, -1), (185, -1), (211, -1)], 0⟩,
  -- 79 matrix[394] upper · Q9ProfileRows.edge_source(true, 5, 0)
  ⟨[(21, -1), (180, 1)], 0⟩,
  -- 80 matrix[398] upper · Q9ProfileRows.edge_source(true, 5, 1)
  ⟨[(21, -1), (181, 1)], 0⟩,
  -- 81 matrix[402] upper · Q9ProfileRows.edge_source(true, 5, 2)
  ⟨[(21, -1), (182, 1)], 0⟩,
  -- 82 matrix[412] upper · Q9ProfileRows.edge_source(true, 6, 0)
  ⟨[(22, -1), (184, 1)], 0⟩,
  -- 83 matrix[416] upper · Q9ProfileRows.edge_source(true, 6, 1)
  ⟨[(22, -1), (185, 1)], 0⟩,
  -- 84 matrix[420] upper · Q9ProfileRows.edge_source(true, 6, 2)
  ⟨[(22, -1), (186, 1)], 0⟩,
  -- 85 matrix[429] upper · Q9ProfileRows.opposite_degree(true, 7) [equality, left ≤ right]
  ⟨[(55, 3), (87, -1), (174, -1), (181, -1), (184, -1), (223, -1)], 0⟩,
  -- 86 matrix[446] upper · Q9ProfileRows.chosen_degree(true, 8) [equality, left ≤ right]
  ⟨[(24, 3), (88, -1), (192, -1), (193, -1), (194, -1), (195, -1)], 0⟩,
  -- 87 matrix[447] lower · Q9ProfileRows.opposite_degree(true, 8) [equality, right ≤ left]
  ⟨[(56, -3), (88, 1), (163, 1), (196, 1), (201, 1), (210, 1)], 0⟩,
  -- 88 matrix[461] upper · Q9ProfileRows.edge_target(true, 8, 3)
  ⟨[(48, -1), (195, 1)], 0⟩,
  -- 89 matrix[464] upper · Q9ProfileRows.chosen_degree(true, 9) [equality, left ≤ right]
  ⟨[(25, 3), (89, -1), (196, -1), (197, -1), (198, -1), (199, -1)], 0⟩,
  -- 90 matrix[465] lower · Q9ProfileRows.opposite_degree(true, 9) [equality, right ≤ left]
  ⟨[(57, -3), (89, 1), (167, 1), (192, 1), (205, 1), (214, 1)], 0⟩,
  -- 91 matrix[479] upper · Q9ProfileRows.edge_target(true, 9, 3)
  ⟨[(49, -1), (199, 1)], 0⟩,
  -- 92 matrix[482] upper · Q9ProfileRows.chosen_degree(true, 10) [equality, left ≤ right]
  ⟨[(26, 3), (90, -1), (200, -1), (201, -1), (202, -1), (203, -1)], 0⟩,
  -- 93 matrix[483] lower · Q9ProfileRows.opposite_degree(true, 10) [equality, right ≤ left]
  ⟨[(58, -3), (90, 1), (171, 1), (193, 1), (204, 1), (218, 1)], 0⟩,
  -- 94 matrix[497] upper · Q9ProfileRows.edge_target(true, 10, 3)
  ⟨[(50, -1), (203, 1)], 0⟩,
  -- 95 matrix[500] upper · Q9ProfileRows.chosen_degree(true, 11) [equality, left ≤ right]
  ⟨[(27, 3), (91, -1), (204, -1), (205, -1), (206, -1), (207, -1)], 0⟩,
  -- 96 matrix[501] lower · Q9ProfileRows.opposite_degree(true, 11) [equality, right ≤ left]
  ⟨[(59, -3), (91, 1), (175, 1), (197, 1), (200, 1), (222, 1)], 0⟩,
  -- 97 matrix[515] upper · Q9ProfileRows.edge_target(true, 11, 3)
  ⟨[(51, -1), (207, 1)], 0⟩,
  -- 98 matrix[518] upper · Q9ProfileRows.chosen_degree(true, 12) [equality, left ≤ right]
  ⟨[(28, 3), (92, -1), (208, -1), (209, -1), (210, -1), (211, -1)], 0⟩,
  -- 99 matrix[519] lower · Q9ProfileRows.opposite_degree(true, 12) [equality, right ≤ left]
  ⟨[(60, -3), (92, 1), (179, 1), (194, 1), (212, 1), (217, 1)], 0⟩,
  -- 100 matrix[533] upper · Q9ProfileRows.edge_target(true, 12, 3)
  ⟨[(52, -1), (211, 1)], 0⟩,
  -- 101 matrix[536] upper · Q9ProfileRows.chosen_degree(true, 13) [equality, left ≤ right]
  ⟨[(29, 3), (93, -1), (212, -1), (213, -1), (214, -1), (215, -1)], 0⟩,
  -- 102 matrix[537] lower · Q9ProfileRows.opposite_degree(true, 13) [equality, right ≤ left]
  ⟨[(61, -3), (93, 1), (183, 1), (198, 1), (208, 1), (221, 1)], 0⟩,
  -- 103 matrix[551] upper · Q9ProfileRows.edge_target(true, 13, 3)
  ⟨[(53, -1), (215, 1)], 0⟩,
  -- 104 matrix[554] upper · Q9ProfileRows.chosen_degree(true, 14) [equality, left ≤ right]
  ⟨[(30, 3), (94, -1), (216, -1), (217, -1), (218, -1), (219, -1)], 0⟩,
  -- 105 matrix[555] lower · Q9ProfileRows.opposite_degree(true, 14) [equality, right ≤ left]
  ⟨[(62, -3), (94, 1), (187, 1), (202, 1), (209, 1), (220, 1)], 0⟩,
  -- 106 matrix[569] upper · Q9ProfileRows.edge_target(true, 14, 3)
  ⟨[(54, -1), (219, 1)], 0⟩,
  -- 107 matrix[572] upper · Q9ProfileRows.chosen_degree(true, 15) [equality, left ≤ right]
  ⟨[(31, 3), (95, -1), (220, -1), (221, -1), (222, -1), (223, -1)], 0⟩,
  -- 108 matrix[573] lower · Q9ProfileRows.opposite_degree(true, 15) [equality, right ≤ left]
  ⟨[(63, -3), (95, 1), (191, 1), (206, 1), (213, 1), (216, 1)], 0⟩,
  -- 109 matrix[587] upper · Q9ProfileRows.edge_target(true, 15, 3)
  ⟨[(55, -1), (223, 1)], 0⟩,
  -- 110 matrix[590] lower · Q9ProfileRows.direction_sum() [equality, right ≤ left]
  ⟨[(224, -1), (225, -1)], -43⟩,
  -- 111 matrix[591] upper · Q9ProfileRows.total_cap(0)
  ⟨[(0, 1), (16, 1), (32, 1), (48, 1)], 17⟩,
  -- 112 matrix[595] upper · Q9ProfileRows.mixed_one_hot(1) [equality, left ≤ right]
  ⟨[(226, 1), (227, 1), (228, 1), (229, 1), (230, 1), (231, 1), (232, 1), (233, 1), (234, 1), (235, 1)], 1⟩,
  -- 113 matrix[596] upper · Q9ProfileRows.mixed_chosen(false, 1) [equality, left ≤ right]
  ⟨[(1, 1), (226, -1), (227, -1), (228, -1), (229, -1), (230, -1), (231, -2), (232, -2), (233, -3), (234, -4), (235, -5)], 0⟩,
  -- 114 matrix[597] upper · Q9ProfileRows.mixed_chosen(true, 1) [equality, left ≤ right]
  ⟨[(17, 1), (226, -1), (227, -2), (228, -3), (229, -4), (230, -5), (231, -1), (232, -2), (233, -1), (234, -1), (235, -1)], 0⟩,
  -- 115 matrix[598] upper · Q9ProfileRows.mixed_opposite_cap(1)
  ⟨[(33, 1), (49, 1), (226, -15), (227, -14), (228, -13), (229, -11), (230, -9), (231, -14), (232, -13), (233, -13), (234, -11), (235, -9)], 0⟩,
  -- 116 matrix[600] upper · Q9ProfileRows.mixed_one_hot(2) [equality, left ≤ right]
  ⟨[(236, 1), (237, 1), (238, 1), (239, 1), (240, 1), (241, 1), (242, 1), (243, 1), (244, 1), (245, 1)], 1⟩,
  -- 117 matrix[601] upper · Q9ProfileRows.mixed_chosen(false, 2) [equality, left ≤ right]
  ⟨[(2, 1), (236, -1), (237, -1), (238, -1), (239, -1), (240, -1), (241, -2), (242, -2), (243, -3), (244, -4), (245, -5)], 0⟩,
  -- 118 matrix[602] upper · Q9ProfileRows.mixed_chosen(true, 2) [equality, left ≤ right]
  ⟨[(18, 1), (236, -1), (237, -2), (238, -3), (239, -4), (240, -5), (241, -1), (242, -2), (243, -1), (244, -1), (245, -1)], 0⟩,
  -- 119 matrix[603] upper · Q9ProfileRows.mixed_opposite_cap(2)
  ⟨[(34, 1), (50, 1), (236, -15), (237, -14), (238, -13), (239, -11), (240, -9), (241, -14), (242, -13), (243, -13), (244, -11), (245, -9)], 0⟩,
  -- 120 matrix[604] upper · Q9ProfileRows.total_cap(3)
  ⟨[(3, 1), (19, 1), (35, 1), (51, 1)], 17⟩,
  -- 121 matrix[608] upper · Q9ProfileRows.mixed_one_hot(4) [equality, left ≤ right]
  ⟨[(246, 1), (247, 1), (248, 1), (249, 1), (250, 1), (251, 1), (252, 1), (253, 1), (254, 1), (255, 1)], 1⟩,
  -- 122 matrix[609] upper · Q9ProfileRows.mixed_chosen(false, 4) [equality, left ≤ right]
  ⟨[(4, 1), (246, -1), (247, -1), (248, -1), (249, -1), (250, -1), (251, -2), (252, -2), (253, -3), (254, -4), (255, -5)], 0⟩,
  -- 123 matrix[610] upper · Q9ProfileRows.mixed_chosen(true, 4) [equality, left ≤ right]
  ⟨[(20, 1), (246, -1), (247, -2), (248, -3), (249, -4), (250, -5), (251, -1), (252, -2), (253, -1), (254, -1), (255, -1)], 0⟩,
  -- 124 matrix[611] upper · Q9ProfileRows.mixed_opposite_cap(4)
  ⟨[(36, 1), (52, 1), (246, -15), (247, -14), (248, -13), (249, -11), (250, -9), (251, -14), (252, -13), (253, -13), (254, -11), (255, -9)], 0⟩,
  -- 125 matrix[612] upper · Q9ProfileRows.total_cap(5)
  ⟨[(5, 1), (21, 1), (37, 1), (53, 1)], 17⟩,
  -- 126 matrix[615] upper · Q9ProfileRows.total_cap(6)
  ⟨[(6, 1), (22, 1), (38, 1), (54, 1)], 17⟩,
  -- 127 matrix[619] upper · Q9ProfileRows.mixed_one_hot(7) [equality, left ≤ right]
  ⟨[(256, 1), (257, 1), (258, 1), (259, 1), (260, 1), (261, 1), (262, 1), (263, 1), (264, 1), (265, 1)], 1⟩,
  -- 128 matrix[620] upper · Q9ProfileRows.mixed_chosen(false, 7) [equality, left ≤ right]
  ⟨[(7, 1), (256, -1), (257, -1), (258, -1), (259, -1), (260, -1), (261, -2), (262, -2), (263, -3), (264, -4), (265, -5)], 0⟩,
  -- 129 matrix[621] upper · Q9ProfileRows.mixed_chosen(true, 7) [equality, left ≤ right]
  ⟨[(23, 1), (256, -1), (257, -2), (258, -3), (259, -4), (260, -5), (261, -1), (262, -2), (263, -1), (264, -1), (265, -1)], 0⟩,
  -- 130 matrix[622] upper · Q9ProfileRows.mixed_opposite_cap(7)
  ⟨[(39, 1), (55, 1), (256, -15), (257, -14), (258, -13), (259, -11), (260, -9), (261, -14), (262, -13), (263, -13), (264, -11), (265, -9)], 0⟩,
  -- 131 matrix[624] upper · Q9ProfileRows.mixed_one_hot(8) [equality, left ≤ right]
  ⟨[(266, 1), (267, 1), (268, 1), (269, 1), (270, 1), (271, 1), (272, 1), (273, 1), (274, 1), (275, 1)], 1⟩,
  -- 132 matrix[625] upper · Q9ProfileRows.mixed_chosen(false, 8) [equality, left ≤ right]
  ⟨[(8, 1), (266, -1), (267, -1), (268, -1), (269, -1), (270, -1), (271, -2), (272, -2), (273, -3), (274, -4), (275, -5)], 0⟩,
  -- 133 matrix[626] upper · Q9ProfileRows.mixed_chosen(true, 8) [equality, left ≤ right]
  ⟨[(24, 1), (266, -1), (267, -2), (268, -3), (269, -4), (270, -5), (271, -1), (272, -2), (273, -1), (274, -1), (275, -1)], 0⟩,
  -- 134 matrix[627] upper · Q9ProfileRows.mixed_opposite_cap(8)
  ⟨[(40, 1), (56, 1), (266, -15), (267, -14), (268, -13), (269, -11), (270, -9), (271, -14), (272, -13), (273, -13), (274, -11), (275, -9)], 0⟩,
  -- 135 matrix[628] upper · Q9ProfileRows.total_cap(9)
  ⟨[(9, 1), (25, 1), (41, 1), (57, 1)], 17⟩,
  -- 136 matrix[631] upper · Q9ProfileRows.total_cap(10)
  ⟨[(10, 1), (26, 1), (42, 1), (58, 1)], 17⟩,
  -- 137 matrix[632] upper · Q9ProfileRows.exposed_joint_cap(true, 10)
  ⟨[(10, 2), (26, 2), (42, 1), (58, 1)], 29⟩,
  -- 138 matrix[635] upper · Q9ProfileRows.mixed_one_hot(11) [equality, left ≤ right]
  ⟨[(276, 1), (277, 1), (278, 1), (279, 1), (280, 1), (281, 1), (282, 1), (283, 1), (284, 1), (285, 1)], 1⟩,
  -- 139 matrix[636] upper · Q9ProfileRows.mixed_chosen(false, 11) [equality, left ≤ right]
  ⟨[(11, 1), (276, -1), (277, -1), (278, -1), (279, -1), (280, -1), (281, -2), (282, -2), (283, -3), (284, -4), (285, -5)], 0⟩,
  -- 140 matrix[637] upper · Q9ProfileRows.mixed_chosen(true, 11) [equality, left ≤ right]
  ⟨[(27, 1), (276, -1), (277, -2), (278, -3), (279, -4), (280, -5), (281, -1), (282, -2), (283, -1), (284, -1), (285, -1)], 0⟩,
  -- 141 matrix[638] upper · Q9ProfileRows.mixed_opposite_cap(11)
  ⟨[(43, 1), (59, 1), (276, -15), (277, -14), (278, -13), (279, -11), (280, -9), (281, -14), (282, -13), (283, -13), (284, -11), (285, -9)], 0⟩,
  -- 142 matrix[639] upper · Q9ProfileRows.total_cap(12)
  ⟨[(12, 1), (28, 1), (44, 1), (60, 1)], 17⟩,
  -- 143 matrix[643] upper · Q9ProfileRows.mixed_one_hot(13) [equality, left ≤ right]
  ⟨[(286, 1), (287, 1), (288, 1), (289, 1), (290, 1), (291, 1), (292, 1), (293, 1), (294, 1), (295, 1)], 1⟩,
  -- 144 matrix[644] upper · Q9ProfileRows.mixed_chosen(false, 13) [equality, left ≤ right]
  ⟨[(13, 1), (286, -1), (287, -1), (288, -1), (289, -1), (290, -1), (291, -2), (292, -2), (293, -3), (294, -4), (295, -5)], 0⟩,
  -- 145 matrix[645] upper · Q9ProfileRows.mixed_chosen(true, 13) [equality, left ≤ right]
  ⟨[(29, 1), (286, -1), (287, -2), (288, -3), (289, -4), (290, -5), (291, -1), (292, -2), (293, -1), (294, -1), (295, -1)], 0⟩,
  -- 146 matrix[646] upper · Q9ProfileRows.mixed_opposite_cap(13)
  ⟨[(45, 1), (61, 1), (286, -15), (287, -14), (288, -13), (289, -11), (290, -9), (291, -14), (292, -13), (293, -13), (294, -11), (295, -9)], 0⟩,
  -- 147 matrix[648] upper · Q9ProfileRows.mixed_one_hot(14) [equality, left ≤ right]
  ⟨[(296, 1), (297, 1), (298, 1), (299, 1), (300, 1), (301, 1), (302, 1), (303, 1), (304, 1), (305, 1)], 1⟩,
  -- 148 matrix[649] upper · Q9ProfileRows.mixed_chosen(false, 14) [equality, left ≤ right]
  ⟨[(14, 1), (296, -1), (297, -1), (298, -1), (299, -1), (300, -1), (301, -2), (302, -2), (303, -3), (304, -4), (305, -5)], 0⟩,
  -- 149 matrix[650] upper · Q9ProfileRows.mixed_chosen(true, 14) [equality, left ≤ right]
  ⟨[(30, 1), (296, -1), (297, -2), (298, -3), (299, -4), (300, -5), (301, -1), (302, -2), (303, -1), (304, -1), (305, -1)], 0⟩,
  -- 150 matrix[651] upper · Q9ProfileRows.mixed_opposite_cap(14)
  ⟨[(46, 1), (62, 1), (296, -15), (297, -14), (298, -13), (299, -11), (300, -9), (301, -14), (302, -13), (303, -13), (304, -11), (305, -9)], 0⟩,
  -- 151 matrix[652] upper · Q9ProfileRows.total_cap(15)
  ⟨[(15, 1), (31, 1), (47, 1), (63, 1)], 17⟩,
  -- 152 matrix[657] upper · Q9ProfileRows.exposure_link(false, 0, 1)
  ⟨[(240, 1), (306, -1)], 0⟩,
  -- 153 matrix[659] upper · Q9ProfileRows.exposure_cap(false, 0)
  ⟨[(0, 1), (306, 6)], 14⟩,
  -- 154 matrix[661] upper · Q9ProfileRows.exposure_link(false, 3, 0)
  ⟨[(240, 1), (307, -1)], 0⟩,
  -- 155 matrix[664] upper · Q9ProfileRows.exposure_cap(false, 3)
  ⟨[(3, 1), (307, 6)], 14⟩,
  -- 156 matrix[665] upper · Q9ProfileRows.exposure_link(false, 5, 2)
  ⟨[(230, 1), (308, -1)], 0⟩,
  -- 157 matrix[666] upper · Q9ProfileRows.exposure_link(false, 5, 0)
  ⟨[(250, 1), (308, -1)], 0⟩,
  -- 158 matrix[668] upper · Q9ProfileRows.exposure_link(false, 5, 1)
  ⟨[(260, 1), (308, -1)], 0⟩,
  -- 159 matrix[669] upper · Q9ProfileRows.exposure_cap(false, 5)
  ⟨[(5, 1), (308, 6)], 14⟩,
  -- 160 matrix[670] upper · Q9ProfileRows.exposure_link(false, 6, 2)
  ⟨[(240, 1), (309, -1)], 0⟩,
  -- 161 matrix[674] upper · Q9ProfileRows.exposure_cap(false, 6)
  ⟨[(6, 1), (309, 6)], 14⟩,
  -- 162 matrix[675] upper · Q9ProfileRows.exposure_link(true, 9, 0)
  ⟨[(275, 1), (310, -1)], 0⟩,
  -- 163 matrix[678] upper · Q9ProfileRows.exposure_link(true, 9, 2)
  ⟨[(295, 1), (310, -1)], 0⟩,
  -- 164 matrix[679] upper · Q9ProfileRows.exposure_cap(true, 9)
  ⟨[(25, 1), (310, 6)], 14⟩,
  -- 165 matrix[681] upper · Q9ProfileRows.exposure_link(true, 10, 3)
  ⟨[(245, 1), (311, -1)], 0⟩,
  -- 166 matrix[682] upper · Q9ProfileRows.exposure_link(true, 10, 0)
  ⟨[(285, 1), (311, -1)], 0⟩,
  -- 167 matrix[684] upper · Q9ProfileRows.exposure_cap(true, 10)
  ⟨[(26, 1), (311, 6)], 14⟩,
  -- 168 matrix[688] upper · Q9ProfileRows.exposure_link(true, 12, 1)
  ⟨[(305, 1), (312, -1)], 0⟩,
  -- 169 matrix[689] upper · Q9ProfileRows.exposure_cap(true, 12)
  ⟨[(28, 1), (312, 6)], 14⟩,
  -- 170 matrix[691] upper · Q9ProfileRows.exposure_link(true, 15, 1)
  ⟨[(295, 1), (313, -1)], 0⟩,
  -- 171 matrix[694] upper · Q9ProfileRows.exposure_cap(true, 15)
  ⟨[(31, 1), (313, 6)], 14⟩,
  -- 172 matrix[698] upper · Q9ProfileRows.midpoint_caps.1(0, 10, 2, 1, 3)
  ⟨[(0, 1), (26, 1), (34, 1), (50, 1)], 32⟩,
  -- 173 matrix[720] upper · Q9ProfileRows.midpoint_caps.2(0, 9, 1, 0, 3)
  ⟨[(0, 2), (1, 2), (9, 2), (16, 2), (17, 2), (25, 2), (32, 1), (33, 1), (41, 1), (48, 1), (49, 1), (57, 1)], 76⟩,
  -- 174 matrix[724] upper · Q9ProfileRows.midpoint_caps.2(0, 12, 4, 2, 3)
  ⟨[(0, 2), (4, 2), (12, 2), (16, 2), (20, 2), (28, 2), (32, 1), (36, 1), (44, 1), (48, 1), (52, 1), (60, 1)], 76⟩,
  -- 175 matrix[726] upper · Q9ProfileRows.midpoint_caps.2(3, 9, 11, 3, 1)
  ⟨[(3, 2), (9, 2), (11, 2), (19, 2), (25, 2), (27, 2), (35, 1), (41, 1), (43, 1), (51, 1), (57, 1), (59, 1)], 76⟩,
  -- 176 matrix[728] upper · Q9ProfileRows.midpoint_caps.2(3, 10, 11, 3, 0)
  ⟨[(3, 2), (10, 2), (11, 2), (19, 2), (26, 2), (27, 2), (35, 1), (42, 1), (43, 1), (51, 1), (58, 1), (59, 1)], 76⟩,
  -- 177 matrix[729] upper · Q9ProfileRows.midpoint_caps.2(3, 15, 11, 3, 2)
  ⟨[(3, 2), (11, 2), (15, 2), (19, 2), (27, 2), (31, 2), (35, 1), (43, 1), (47, 1), (51, 1), (59, 1), (63, 1)], 76⟩,
  -- 178 matrix[730] upper · Q9ProfileRows.midpoint_caps.2(3, 15, 7, 2, 3)
  ⟨[(3, 2), (7, 2), (15, 2), (19, 2), (23, 2), (31, 2), (35, 1), (39, 1), (47, 1), (51, 1), (55, 1), (63, 1)], 76⟩,
  -- 179 matrix[732] upper · Q9ProfileRows.midpoint_caps.2(5, 9, 13, 3, 2)
  ⟨[(5, 2), (9, 2), (13, 2), (21, 2), (25, 2), (29, 2), (37, 1), (41, 1), (45, 1), (53, 1), (57, 1), (61, 1)], 76⟩,
  -- 180 matrix[733] upper · Q9ProfileRows.midpoint_caps.2(5, 12, 4, 0, 3)
  ⟨[(4, 2), (5, 2), (12, 2), (20, 2), (21, 2), (28, 2), (36, 1), (37, 1), (44, 1), (52, 1), (53, 1), (60, 1)], 76⟩,
  -- 181 matrix[736] upper · Q9ProfileRows.midpoint_caps.2(5, 15, 7, 1, 3)
  ⟨[(5, 2), (7, 2), (15, 2), (21, 2), (23, 2), (31, 2), (37, 1), (39, 1), (47, 1), (53, 1), (55, 1), (63, 1)], 76⟩,
  -- 182 matrix[740] upper · Q9ProfileRows.midpoint_caps.2(6, 12, 14, 3, 1)
  ⟨[(6, 2), (12, 2), (14, 2), (22, 2), (28, 2), (30, 2), (38, 1), (44, 1), (46, 1), (54, 1), (60, 1), (62, 1)], 76⟩,
  -- 183 matrix[745] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 0, 0)
  ⟨[(0, 1), (49, 1)], 16⟩,
  -- 184 matrix[751] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 0, 2)
  ⟨[(0, 1), (52, 1)], 16⟩,
  -- 185 matrix[754] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 0, 3)
  ⟨[(0, 1), (56, 1)], 16⟩,
  -- 186 matrix[787] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 3, 2)
  ⟨[(3, 1), (55, 1)], 16⟩,
  -- 187 matrix[790] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 3, 3)
  ⟨[(3, 1), (59, 1)], 16⟩,
  -- 188 matrix[814] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 5, 3)
  ⟨[(5, 1), (61, 1)], 16⟩,
  -- 189 matrix[826] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 6, 3)
  ⟨[(6, 1), (62, 1)], 16⟩,
  -- 190 matrix[939] upper · Q9ProfileRows.mixed_free_selector(false, 2)
  ⟨[(2, -3), (66, 1), (245, 3)], 0⟩,
  -- 191 matrix[942] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 2)
  ⟨[(34, 2), (66, -1), (245, 32)], 32⟩,
  -- 192 matrix[951] upper · Q9ProfileRows.mixed_free_selector(false, 8)
  ⟨[(8, -3), (72, 1), (275, 3)], 0⟩,
  -- 193 matrix[952] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 8)
  ⟨[(56, 1), (266, -9), (267, -9), (268, -9), (269, -9), (270, -9), (271, -8), (272, -8), (273, -7), (274, -3), (275, -3)], 0⟩,
  -- 194 matrix[955] upper · Q9ProfileRows.mixed_free_selector(false, 11)
  ⟨[(11, -3), (75, 1), (285, 3)], 0⟩,
  -- 195 matrix[956] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 11)
  ⟨[(59, 1), (276, -9), (277, -9), (278, -9), (279, -9), (280, -9), (281, -8), (282, -8), (283, -7), (284, -3), (285, -3)], 0⟩,
  -- 196 matrix[959] upper · Q9ProfileRows.mixed_free_selector(false, 13)
  ⟨[(13, -3), (77, 1), (295, 3)], 0⟩,
  -- 197 matrix[960] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 13)
  ⟨[(61, 1), (286, -9), (287, -9), (288, -9), (289, -9), (290, -9), (291, -8), (292, -8), (293, -7), (294, -3), (295, -3)], 0⟩,
  -- 198 matrix[963] upper · Q9ProfileRows.mixed_free_selector(false, 14)
  ⟨[(14, -3), (78, 1), (305, 3)], 0⟩,
  -- 199 matrix[964] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 14)
  ⟨[(62, 1), (296, -9), (297, -9), (298, -9), (299, -9), (300, -9), (301, -8), (302, -8), (303, -7), (304, -3), (305, -3)], 0⟩,
  -- 200 matrix[1094] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 9, 3)
  ⟨[(25, 1), (33, 1)], 16⟩,
  -- 201 matrix[1106] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 10, 3)
  ⟨[(26, 1), (34, 1)], 16⟩,
  -- 202 matrix[1130] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 12, 3)
  ⟨[(28, 1), (36, 1)], 16⟩,
  -- 203 matrix[1166] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 15, 3)
  ⟨[(31, 1), (39, 1)], 16⟩,
  -- 204 matrix[1167] upper · Q9ProfileRows.mixed_free_selector(true, 1)
  ⟨[(17, -3), (81, 1), (230, 3)], 0⟩,
  -- 205 matrix[1168] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 1)
  ⟨[(33, 1), (226, -9), (227, -8), (228, -7), (229, -3), (230, -3), (231, -9), (232, -8), (233, -9), (234, -9), (235, -9)], 0⟩,
  -- 206 matrix[1171] upper · Q9ProfileRows.mixed_free_selector(true, 2)
  ⟨[(18, -3), (82, 1), (240, 3)], 0⟩,
  -- 207 matrix[1172] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 2)
  ⟨[(34, 1), (236, -9), (237, -8), (238, -7), (239, -3), (240, -3), (241, -9), (242, -8), (243, -9), (244, -9), (245, -9)], 0⟩,
  -- 208 matrix[1175] upper · Q9ProfileRows.mixed_free_selector(true, 4)
  ⟨[(20, -3), (84, 1), (250, 3)], 0⟩,
  -- 209 matrix[1176] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 4)
  ⟨[(36, 1), (246, -9), (247, -8), (248, -7), (249, -3), (250, -3), (251, -9), (252, -8), (253, -9), (254, -9), (255, -9)], 0⟩,
  -- 210 matrix[1179] upper · Q9ProfileRows.mixed_free_selector(true, 7)
  ⟨[(23, -3), (87, 1), (260, 3)], 0⟩,
  -- 211 matrix[1180] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 7)
  ⟨[(39, 1), (256, -9), (257, -8), (258, -7), (259, -3), (260, -3), (261, -9), (262, -8), (263, -9), (264, -9), (265, -9)], 0⟩,
  -- 212 root lower column 41 · Q9ProfileRows.eval_nonneg for .opposite false 9
  ⟨[(41, -1)], 0⟩,
  -- 213 root lower column 42 · Q9ProfileRows.eval_nonneg for .opposite false 10
  ⟨[(42, -1)], 0⟩,
  -- 214 root lower column 44 · Q9ProfileRows.eval_nonneg for .opposite false 12
  ⟨[(44, -1)], 0⟩,
  -- 215 root lower column 47 · Q9ProfileRows.eval_nonneg for .opposite false 15
  ⟨[(47, -1)], 0⟩,
  -- 216 root lower column 48 · Q9ProfileRows.eval_nonneg for .opposite true 0
  ⟨[(48, -1)], 0⟩,
  -- 217 root lower column 51 · Q9ProfileRows.eval_nonneg for .opposite true 3
  ⟨[(51, -1)], 0⟩,
  -- 218 root lower column 53 · Q9ProfileRows.eval_nonneg for .opposite true 5
  ⟨[(53, -1)], 0⟩,
  -- 219 root lower column 54 · Q9ProfileRows.eval_nonneg for .opposite true 6
  ⟨[(54, -1)], 0⟩,
  -- 220 root lower column 131 · Q9ProfileRows.eval_nonneg for .edge false 8 3
  ⟨[(131, -1)], 0⟩,
  -- 221 root lower column 135 · Q9ProfileRows.eval_nonneg for .edge false 9 3
  ⟨[(135, -1)], 0⟩,
  -- 222 root lower column 139 · Q9ProfileRows.eval_nonneg for .edge false 10 3
  ⟨[(139, -1)], 0⟩,
  -- 223 root lower column 143 · Q9ProfileRows.eval_nonneg for .edge false 11 3
  ⟨[(143, -1)], 0⟩,
  -- 224 root lower column 147 · Q9ProfileRows.eval_nonneg for .edge false 12 3
  ⟨[(147, -1)], 0⟩,
  -- 225 root lower column 148 · Q9ProfileRows.eval_nonneg for .edge false 13 0
  ⟨[(148, -1)], 0⟩,
  -- 226 root lower column 149 · Q9ProfileRows.eval_nonneg for .edge false 13 1
  ⟨[(149, -1)], 0⟩,
  -- 227 root lower column 150 · Q9ProfileRows.eval_nonneg for .edge false 13 2
  ⟨[(150, -1)], 0⟩,
  -- 228 root lower column 151 · Q9ProfileRows.eval_nonneg for .edge false 13 3
  ⟨[(151, -1)], 0⟩,
  -- 229 root lower column 155 · Q9ProfileRows.eval_nonneg for .edge false 14 3
  ⟨[(155, -1)], 0⟩,
  -- 230 root lower column 159 · Q9ProfileRows.eval_nonneg for .edge false 15 3
  ⟨[(159, -1)], 0⟩,
  -- 231 root lower column 163 · Q9ProfileRows.eval_nonneg for .edge true 0 3
  ⟨[(163, -1)], 0⟩,
  -- 232 root lower column 167 · Q9ProfileRows.eval_nonneg for .edge true 1 3
  ⟨[(167, -1)], 0⟩,
  -- 233 root lower column 171 · Q9ProfileRows.eval_nonneg for .edge true 2 3
  ⟨[(171, -1)], 0⟩,
  -- 234 root lower column 175 · Q9ProfileRows.eval_nonneg for .edge true 3 3
  ⟨[(175, -1)], 0⟩,
  -- 235 root lower column 179 · Q9ProfileRows.eval_nonneg for .edge true 4 3
  ⟨[(179, -1)], 0⟩,
  -- 236 root lower column 183 · Q9ProfileRows.eval_nonneg for .edge true 5 3
  ⟨[(183, -1)], 0⟩,
  -- 237 root lower column 187 · Q9ProfileRows.eval_nonneg for .edge true 6 3
  ⟨[(187, -1)], 0⟩,
  -- 238 root lower column 191 · Q9ProfileRows.eval_nonneg for .edge true 7 3
  ⟨[(191, -1)], 0⟩,
  -- 239 root lower column 226 · Q9ProfileRows.eval_nonneg for .mix 1 1 1
  ⟨[(226, -1)], 0⟩,
  -- 240 root lower column 227 · Q9ProfileRows.eval_nonneg for .mix 1 1 2
  ⟨[(227, -1)], 0⟩,
  -- 241 root lower column 228 · Q9ProfileRows.eval_nonneg for .mix 1 1 3
  ⟨[(228, -1)], 0⟩,
  -- 242 root lower column 229 · Q9ProfileRows.eval_nonneg for .mix 1 1 4
  ⟨[(229, -1)], 0⟩,
  -- 243 root lower column 231 · Q9ProfileRows.eval_nonneg for .mix 1 2 1
  ⟨[(231, -1)], 0⟩,
  -- 244 root lower column 232 · Q9ProfileRows.eval_nonneg for .mix 1 2 2
  ⟨[(232, -1)], 0⟩,
  -- 245 root lower column 233 · Q9ProfileRows.eval_nonneg for .mix 1 3 1
  ⟨[(233, -1)], 0⟩,
  -- 246 root lower column 234 · Q9ProfileRows.eval_nonneg for .mix 1 4 1
  ⟨[(234, -1)], 0⟩,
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
  -- 255 root lower column 245 · Q9ProfileRows.eval_nonneg for .mix 2 5 1
  ⟨[(245, -1)], 0⟩,
  -- 256 root lower column 246 · Q9ProfileRows.eval_nonneg for .mix 4 1 1
  ⟨[(246, -1)], 0⟩,
  -- 257 root lower column 247 · Q9ProfileRows.eval_nonneg for .mix 4 1 2
  ⟨[(247, -1)], 0⟩,
  -- 258 root lower column 248 · Q9ProfileRows.eval_nonneg for .mix 4 1 3
  ⟨[(248, -1)], 0⟩,
  -- 259 root lower column 249 · Q9ProfileRows.eval_nonneg for .mix 4 1 4
  ⟨[(249, -1)], 0⟩,
  -- 260 root lower column 251 · Q9ProfileRows.eval_nonneg for .mix 4 2 1
  ⟨[(251, -1)], 0⟩,
  -- 261 root lower column 252 · Q9ProfileRows.eval_nonneg for .mix 4 2 2
  ⟨[(252, -1)], 0⟩,
  -- 262 root lower column 253 · Q9ProfileRows.eval_nonneg for .mix 4 3 1
  ⟨[(253, -1)], 0⟩,
  -- 263 root lower column 254 · Q9ProfileRows.eval_nonneg for .mix 4 4 1
  ⟨[(254, -1)], 0⟩,
  -- 264 root lower column 256 · Q9ProfileRows.eval_nonneg for .mix 7 1 1
  ⟨[(256, -1)], 0⟩,
  -- 265 root lower column 257 · Q9ProfileRows.eval_nonneg for .mix 7 1 2
  ⟨[(257, -1)], 0⟩,
  -- 266 root lower column 258 · Q9ProfileRows.eval_nonneg for .mix 7 1 3
  ⟨[(258, -1)], 0⟩,
  -- 267 root lower column 259 · Q9ProfileRows.eval_nonneg for .mix 7 1 4
  ⟨[(259, -1)], 0⟩,
  -- 268 root lower column 261 · Q9ProfileRows.eval_nonneg for .mix 7 2 1
  ⟨[(261, -1)], 0⟩,
  -- 269 root lower column 262 · Q9ProfileRows.eval_nonneg for .mix 7 2 2
  ⟨[(262, -1)], 0⟩,
  -- 270 root lower column 263 · Q9ProfileRows.eval_nonneg for .mix 7 3 1
  ⟨[(263, -1)], 0⟩,
  -- 271 root lower column 264 · Q9ProfileRows.eval_nonneg for .mix 7 4 1
  ⟨[(264, -1)], 0⟩,
  -- 272 root lower column 266 · Q9ProfileRows.eval_nonneg for .mix 8 1 1
  ⟨[(266, -1)], 0⟩,
  -- 273 root lower column 267 · Q9ProfileRows.eval_nonneg for .mix 8 1 2
  ⟨[(267, -1)], 0⟩,
  -- 274 root lower column 268 · Q9ProfileRows.eval_nonneg for .mix 8 1 3
  ⟨[(268, -1)], 0⟩,
  -- 275 root lower column 269 · Q9ProfileRows.eval_nonneg for .mix 8 1 4
  ⟨[(269, -1)], 0⟩,
  -- 276 root lower column 271 · Q9ProfileRows.eval_nonneg for .mix 8 2 1
  ⟨[(271, -1)], 0⟩,
  -- 277 root lower column 272 · Q9ProfileRows.eval_nonneg for .mix 8 2 2
  ⟨[(272, -1)], 0⟩,
  -- 278 root lower column 273 · Q9ProfileRows.eval_nonneg for .mix 8 3 1
  ⟨[(273, -1)], 0⟩,
  -- 279 root lower column 274 · Q9ProfileRows.eval_nonneg for .mix 8 4 1
  ⟨[(274, -1)], 0⟩,
  -- 280 root lower column 276 · Q9ProfileRows.eval_nonneg for .mix 11 1 1
  ⟨[(276, -1)], 0⟩,
  -- 281 root lower column 277 · Q9ProfileRows.eval_nonneg for .mix 11 1 2
  ⟨[(277, -1)], 0⟩,
  -- 282 root lower column 278 · Q9ProfileRows.eval_nonneg for .mix 11 1 3
  ⟨[(278, -1)], 0⟩,
  -- 283 root lower column 279 · Q9ProfileRows.eval_nonneg for .mix 11 1 4
  ⟨[(279, -1)], 0⟩,
  -- 284 root lower column 281 · Q9ProfileRows.eval_nonneg for .mix 11 2 1
  ⟨[(281, -1)], 0⟩,
  -- 285 root lower column 282 · Q9ProfileRows.eval_nonneg for .mix 11 2 2
  ⟨[(282, -1)], 0⟩,
  -- 286 root lower column 283 · Q9ProfileRows.eval_nonneg for .mix 11 3 1
  ⟨[(283, -1)], 0⟩,
  -- 287 root lower column 284 · Q9ProfileRows.eval_nonneg for .mix 11 4 1
  ⟨[(284, -1)], 0⟩,
  -- 288 root lower column 286 · Q9ProfileRows.eval_nonneg for .mix 13 1 1
  ⟨[(286, -1)], 0⟩,
  -- 289 root lower column 287 · Q9ProfileRows.eval_nonneg for .mix 13 1 2
  ⟨[(287, -1)], 0⟩,
  -- 290 root lower column 288 · Q9ProfileRows.eval_nonneg for .mix 13 1 3
  ⟨[(288, -1)], 0⟩,
  -- 291 root lower column 289 · Q9ProfileRows.eval_nonneg for .mix 13 1 4
  ⟨[(289, -1)], 0⟩,
  -- 292 root lower column 291 · Q9ProfileRows.eval_nonneg for .mix 13 2 1
  ⟨[(291, -1)], 0⟩,
  -- 293 root lower column 292 · Q9ProfileRows.eval_nonneg for .mix 13 2 2
  ⟨[(292, -1)], 0⟩,
  -- 294 root lower column 293 · Q9ProfileRows.eval_nonneg for .mix 13 3 1
  ⟨[(293, -1)], 0⟩,
  -- 295 root lower column 296 · Q9ProfileRows.eval_nonneg for .mix 14 1 1
  ⟨[(296, -1)], 0⟩,
  -- 296 root lower column 297 · Q9ProfileRows.eval_nonneg for .mix 14 1 2
  ⟨[(297, -1)], 0⟩,
  -- 297 root lower column 298 · Q9ProfileRows.eval_nonneg for .mix 14 1 3
  ⟨[(298, -1)], 0⟩,
  -- 298 root lower column 299 · Q9ProfileRows.eval_nonneg for .mix 14 1 4
  ⟨[(299, -1)], 0⟩,
  -- 299 root lower column 301 · Q9ProfileRows.eval_nonneg for .mix 14 2 1
  ⟨[(301, -1)], 0⟩,
  -- 300 root lower column 302 · Q9ProfileRows.eval_nonneg for .mix 14 2 2
  ⟨[(302, -1)], 0⟩,
  -- 301 root lower column 303 · Q9ProfileRows.eval_nonneg for .mix 14 3 1
  ⟨[(303, -1)], 0⟩,
  -- 302 root lower column 304 · Q9ProfileRows.eval_nonneg for .mix 14 4 1
  ⟨[(304, -1)], 0⟩,
  -- 303 root upper column 9 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 9
  ⟨[(9, 1)], 0⟩,
  -- 304 root upper column 10 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 10
  ⟨[(10, 1)], 0⟩,
  -- 305 root upper column 12 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 12
  ⟨[(12, 1)], 0⟩,
  -- 306 root upper column 15 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 15
  ⟨[(15, 1)], 0⟩,
  -- 307 root upper column 16 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 0
  ⟨[(16, 1)], 0⟩,
  -- 308 root upper column 18 · Q9ProfileRows.chosen_upper_mixed for .chosen true 2
  ⟨[(18, 1)], 5⟩,
  -- 309 root upper column 19 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 3
  ⟨[(19, 1)], 0⟩,
  -- 310 root upper column 21 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 5
  ⟨[(21, 1)], 0⟩,
  -- 311 root upper column 22 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 6
  ⟨[(22, 1)], 0⟩
]

private def node5 : Refutation 314 :=
  (.combination [
    (0, 10), (1, 6), (2, 16), (4, 10), (5, 5), (71, 10),
    (72, 5), (75, 2), (78, 2), (79, 2), (88, 2), (98, 2),
    (114, 45), (115, 1), (116, 21), (117, 2), (118, 2), (119, 1),
    (120, 86), (121, 10), (122, 16), (125, 105), (126, 10), (127, 10),
    (128, 5), (135, 105), (136, 10), (137, 10), (138, 5), (140, 1),
    (147, 105), (148, 10), (149, 10), (150, 5), (176, 1), (177, 4),
    (179, 1), (180, 4), (185, 5), (186, 5), (210, 2), (211, 4),
    (243, 2), (244, 1), (247, 1), (251, 24), (252, 12), (255, 14),
    (256, 2), (257, 4), (260, 10), (261, 5), (264, 5), (276, 10),
    (277, 5), (280, 5), (292, 10), (293, 5), (296, 5), (308, 1),
    (311, 3), (313, 2), (315, 2)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node5_checked : check (⟨[(240, 1)], 0⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: rows) node5 = true :=
  by decide +kernel

private def node6 : Refutation 314 :=
  (.combination [
    (0, 199176), (1, 9009), (2, 18018), (4, 15955), (5, 3473), (6, 327),
    (25, 480), (32, 327), (33, 327), (35, 654), (36, 327), (37, 327),
    (40, 480), (41, 654), (42, 327), (43, 327), (47, 654), (48, 327),
    (49, 327), (51, 654), (52, 327), (53, 327), (54, 480), (57, 654),
    (58, 153), (59, 153), (60, 174), (61, 327), (62, 327), (64, 654),
    (65, 327), (66, 327), (68, 480), (70, 654), (71, 18958), (72, 527),
    (73, 156), (90, 2790), (91, 2790), (92, 2946), (93, 2790), (94, 2790),
    (95, 2946), (96, 2790), (97, 2790), (98, 2946), (99, 2790), (100, 2790),
    (101, 2946), (102, 2790), (103, 2790), (104, 2946), (105, 2790), (106, 2790),
    (107, 2946), (108, 2790), (109, 2790), (110, 2946), (111, 2790), (112, 2790),
    (113, 2946), (114, 58611), (115, 3473), (116, 129990), (117, 15955), (118, 18958),
    (119, 3473), (120, 105966), (121, 15955), (122, 12952), (123, 3473), (124, 3473),
    (125, 94479), (126, 12573), (127, 15576), (128, 1782), (130, 3473), (131, 94479),
    (132, 12573), (133, 15576), (134, 1782), (135, 138894), (136, 15628), (137, 10588),
    (138, 4454), (139, 8806), (140, 7206), (141, 1691), (142, 138894), (143, 15628),
    (144, 10588), (145, 4454), (146, 7206), (147, 120663), (148, 16406), (149, 10406),
    (150, 3403), (151, 138894), (152, 15628), (153, 10588), (154, 4454), (155, 7206),
    (156, 68394), (157, 11399), (158, 68394), (159, 11399), (160, 12012), (161, 12012),
    (162, 12012), (163, 6006), (164, 68394), (165, 11399), (167, 9600), (168, 1600),
    (183, 91), (184, 1691), (185, 1691), (189, 1083), (191, 1083), (192, 3003),
    (193, 1083), (197, 3360), (199, 3360), (201, 2400), (203, 3360), (216, 4443),
    (217, 4443), (218, 4443), (219, 4443), (229, 480), (230, 480), (231, 480),
    (235, 2634), (236, 2634), (237, 2634), (238, 2634), (239, 2634), (240, 2634),
    (241, 2634), (242, 2634), (243, 42982), (244, 27497), (245, 12012), (247, 30500),
    (248, 15015), (249, 18018), (250, 9009), (251, 24964), (252, 15485), (253, 6006),
    (255, 12482), (256, 3003), (260, 39600), (261, 25806), (262, 12012), (264, 28809),
    (265, 15015), (266, 18018), (267, 9009), (268, 39600), (269, 25806), (270, 12012),
    (272, 28809), (273, 15015), (274, 18018), (275, 9009), (276, 15628), (277, 9494),
    (278, 3360), (279, 1680), (280, 7814), (281, 1680), (283, 6720), (284, 15628),
    (285, 9494), (286, 3360), (287, 1680), (288, 7814), (289, 1680), (291, 6720),
    (292, 21206), (293, 14203), (294, 7200), (295, 3600), (296, 10603), (297, 3600),
    (299, 15628), (300, 9494), (301, 3360), (302, 1680), (303, 7814), (304, 1680),
    (306, 6720), (307, 7120), (308, 5040), (309, 5520), (310, 5520), (311, 15485),
    (312, 6006), (313, 15485), (314, 12012), (315, 15485)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node6_checked : check (⟨[(240, -1)], -1⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: rows) node6 = true :=
  by decide +kernel

private def node4 : Refutation 314 :=
  .split 240 0 node5 node6

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node4_checked : check (⟨[(244, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: rows) node4 = true :=
  Bool.and_eq_true_iff.mpr ⟨node5_checked, node6_checked⟩

private def node7 : Refutation 314 :=
  (.combination [
    (0, 681), (2, 30), (3, 204), (4, 90), (5, 6), (7, 6),
    (8, 6), (9, 12), (10, 6), (11, 6), (12, 12), (13, 6),
    (14, 6), (15, 12), (16, 6), (17, 6), (18, 12), (19, 6),
    (20, 6), (21, 12), (22, 6), (23, 6), (24, 12), (25, 6),
    (26, 6), (27, 12), (28, 6), (29, 6), (30, 12), (70, 204),
    (71, 102), (73, 8), (74, 51), (75, 8), (76, 8), (77, 51),
    (78, 51), (79, 8), (80, 8), (81, 8), (82, 8), (83, 8),
    (84, 8), (85, 8), (86, 8), (87, 51), (88, 8), (94, 8),
    (97, 51), (103, 8), (112, 8), (113, 918), (114, 34), (115, 1080),
    (116, 86), (117, 128), (118, 34), (119, 1836), (120, 186), (121, 357),
    (123, 32), (124, 1626), (125, 138), (126, 180), (127, 60), (128, 30),
    (129, 30), (130, 366), (131, 18), (132, 60), (134, 2142), (135, 204),
    (136, 204), (137, 102), (139, 102), (141, 672), (142, 64), (143, 64),
    (144, 32), (146, 2142), (147, 204), (148, 204), (149, 102), (150, 504),
    (151, 48), (152, 48), (153, 24), (176, 50), (177, 24), (178, 52),
    (180, 18), (181, 6), (184, 78), (185, 78), (186, 2), (187, 2),
    (189, 2), (204, 102), (207, 8), (208, 24), (209, 51), (210, 6),
    (211, 8), (212, 24), (213, 8), (214, 24), (219, 6), (220, 6),
    (221, 6), (222, 6), (242, 140), (243, 70), (245, 36), (246, 88),
    (247, 18), (248, 36), (249, 18), (250, 1239), (251, 888), (252, 537),
    (253, 204), (254, 1053), (255, 702), (256, 867), (258, 495), (259, 192),
    (260, 96), (262, 36), (263, 114), (264, 18), (265, 36), (266, 18),
    (267, 72), (268, 36), (270, 36), (271, 54), (272, 18), (273, 36),
    (274, 18), (275, 204), (276, 102), (279, 102), (283, 64), (284, 32),
    (287, 32), (291, 204), (292, 102), (295, 102), (298, 48), (299, 24),
    (302, 24), (307, 102), (310, 89), (312, 87), (313, 42), (314, 85)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node7_checked : check (⟨[(244, -1)], -1⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: rows) node7 = true :=
  by decide +kernel

private def node3 : Refutation 314 :=
  .split 244 0 node4 node7

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node3_checked : check (⟨[(245, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: rows) node3 = true :=
  Bool.and_eq_true_iff.mpr ⟨node4_checked, node7_checked⟩

private def node8 : Refutation 314 :=
  (.combination [
    (0, 2343), (1, 10), (2, 192), (3, 96), (5, 4), (6, 4),
    (7, 4), (9, 4), (10, 4), (12, 4), (13, 4), (15, 4),
    (16, 4), (18, 4), (19, 4), (21, 4), (22, 4), (24, 4),
    (25, 4), (27, 4), (28, 4), (69, 210), (70, 78), (71, 6),
    (72, 4), (73, 45), (74, 4), (75, 4), (76, 45), (77, 45),
    (78, 4), (79, 4), (80, 4), (81, 4), (82, 4), (83, 4),
    (84, 4), (85, 4), (86, 45), (87, 4), (88, 6), (89, 6),
    (90, 12), (91, 6), (92, 6), (93, 16), (94, 6), (95, 6),
    (96, 57), (97, 6), (98, 6), (99, 12), (100, 6), (101, 6),
    (102, 16), (103, 6), (104, 6), (105, 12), (106, 6), (107, 6),
    (108, 12), (109, 6), (110, 6), (111, 16), (112, 870), (113, 36),
    (114, 1086), (115, 84), (116, 126), (117, 34), (118, 1932), (119, 342),
    (120, 345), (122, 36), (123, 1590), (124, 132), (125, 174), (126, 58),
    (127, 36), (128, 36), (129, 372), (130, 16), (131, 58), (133, 2016),
    (134, 192), (135, 192), (136, 96), (138, 96), (140, 714), (141, 68),
    (142, 68), (143, 34), (145, 2016), (146, 192), (147, 192), (148, 96),
    (149, 504), (150, 48), (151, 48), (152, 24), (167, 576), (169, 96),
    (175, 48), (176, 24), (177, 48), (179, 14), (180, 10), (183, 72),
    (184, 72), (192, 54), (193, 54), (206, 4), (207, 26), (208, 45),
    (210, 4), (211, 26), (212, 4), (213, 26), (218, 18), (219, 18),
    (220, 18), (221, 18), (222, 8), (223, 8), (224, 8), (225, 8),
    (226, 8), (230, 8), (231, 8), (232, 8), (241, 132), (242, 66),
    (244, 46), (245, 82), (246, 16), (247, 32), (248, 16), (249, 1245),
    (250, 900), (251, 555), (252, 210), (253, 903), (254, 558), (255, 561),
    (256, 219), (258, 180), (259, 90), (261, 46), (262, 106), (263, 16),
    (264, 32), (265, 16), (266, 64), (267, 32), (269, 46), (270, 48),
    (271, 16), (272, 32), (273, 16), (274, 192), (275, 96), (278, 96),
    (282, 68), (283, 34), (286, 34), (290, 192), (291, 96), (294, 96),
    (297, 48), (298, 24), (301, 24), (306, 96), (309, 83), (311, 83),
    (312, 42), (313, 83)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node8_checked : check (⟨[(245, -1)], -1⟩ :: ⟨[(224, 1)], 24⟩ :: rows) node8 = true :=
  by decide +kernel

private def node2 : Refutation 314 :=
  .split 245 0 node3 node8

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node2_checked : check (⟨[(224, 1)], 24⟩ :: rows) node2 = true :=
  Bool.and_eq_true_iff.mpr ⟨node3_checked, node8_checked⟩

private def node9 : Refutation 314 :=
  (.combination [
    (0, 509), (1, 746), (2, 236), (4, 85), (5, 85), (6, 85),
    (7, 74), (8, 85), (9, 85), (11, 85), (12, 85), (14, 85),
    (15, 85), (16, 74), (17, 85), (18, 85), (20, 85), (21, 85),
    (22, 74), (23, 85), (24, 85), (25, 74), (26, 85), (27, 85),
    (31, 74), (35, 74), (36, 74), (37, 74), (41, 74), (42, 74),
    (43, 74), (47, 74), (51, 74), (52, 74), (53, 74), (56, 74),
    (60, 74), (64, 74), (65, 74), (66, 74), (68, 548), (69, 236),
    (111, 2352), (112, 491), (113, 5469), (114, 491), (115, 548), (116, 236),
    (117, 5469), (118, 491), (119, 548), (120, 236), (121, 491), (122, 5469),
    (123, 491), (124, 548), (125, 236), (126, 491), (127, 491), (128, 5469),
    (129, 491), (130, 548), (131, 236), (132, 5832), (133, 968), (134, 548),
    (135, 88), (136, 236), (137, 236), (139, 5832), (140, 968), (141, 548),
    (142, 88), (143, 236), (144, 5832), (145, 968), (146, 548), (147, 88),
    (148, 5832), (149, 968), (150, 548), (151, 88), (152, 236), (163, 570),
    (165, 95), (167, 570), (168, 95), (169, 570), (170, 95), (171, 570),
    (172, 95), (193, 74), (194, 148), (195, 74), (196, 148), (197, 74),
    (198, 148), (199, 74), (200, 148), (201, 217), (202, 217), (203, 217),
    (204, 217), (206, 38), (208, 38), (210, 38), (212, 38), (217, 255),
    (218, 255), (219, 255), (220, 255), (221, 170), (222, 170), (223, 170),
    (224, 170), (225, 170), (229, 170), (230, 170), (231, 170), (240, 548),
    (241, 274), (243, 76), (244, 293), (245, 19), (246, 38), (247, 19),
    (248, 548), (249, 274), (251, 76), (252, 293), (253, 19), (254, 38),
    (255, 19), (257, 548), (258, 274), (260, 76), (261, 293), (262, 19),
    (263, 38), (264, 19), (265, 548), (266, 274), (268, 76), (269, 293),
    (270, 19), (271, 38), (272, 19), (273, 1664), (274, 1204), (275, 744),
    (276, 372), (277, 932), (278, 472), (279, 200), (281, 1664), (282, 1204),
    (283, 744), (284, 372), (285, 932), (286, 472), (287, 200), (289, 1664),
    (290, 1204), (291, 744), (292, 372), (293, 932), (294, 472), (295, 200),
    (296, 1664), (297, 1204), (298, 744), (299, 372), (300, 932), (301, 472),
    (302, 200), (304, 732), (305, 732), (306, 732), (307, 732), (308, 57),
    (310, 57), (311, 57), (312, 57)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node9_checked : check (⟨[(224, -1)], -25⟩ :: rows) node9 = true :=
  by decide +kernel

private def certificate : Refutation 314 :=
  .split 224 24 node2 node9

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
  | false => {0, 3, 5, 6}
  | true => {9, 10, 12, 15}

private def exposures : List (Bool × Q9MonochromaticProfiles.Mask) := [(false, 0), (false, 3), (false, 5), (false, 6), (true, 9), (true, 10), (true, 12), (true, 15)]

private def columns : Vector Q9ProfileRows.Variable 314 :=
  ⟨profileColumns layout exposures, by decide +kernel⟩

private def specs : List Spec := [
  .chosenSum false true,
  .oppositeSum false true,
  .edgeSum false 3 true,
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
  .chosenDegree false 8 false,
  .oppositeDegree false 8 true,
  .oppositeDegree false 8 false,
  .edgeSource false 8 3,
  .chosenDegree false 9 false,
  .oppositeDegree false 9 true,
  .edgeSource false 9 0,
  .edgeSource false 9 1,
  .edgeSource false 9 2,
  .edgeSource false 9 3,
  .chosenDegree false 10 false,
  .oppositeDegree false 10 true,
  .edgeSource false 10 0,
  .edgeSource false 10 1,
  .edgeSource false 10 2,
  .edgeSource false 10 3,
  .chosenDegree false 11 false,
  .oppositeDegree false 11 true,
  .oppositeDegree false 11 false,
  .edgeSource false 11 3,
  .chosenDegree false 12 false,
  .oppositeDegree false 12 true,
  .edgeSource false 12 0,
  .edgeSource false 12 1,
  .edgeSource false 12 2,
  .edgeSource false 12 3,
  .chosenDegree false 13 true,
  .oppositeDegree false 13 false,
  .edgeSource false 13 3,
  .chosenDegree false 14 false,
  .oppositeDegree false 14 true,
  .oppositeDegree false 14 false,
  .edgeSource false 14 3,
  .chosenDegree false 15 false,
  .oppositeDegree false 15 true,
  .edgeSource false 15 0,
  .edgeSource false 15 1,
  .edgeSource false 15 2,
  .edgeSource false 15 3,
  .chosenSum true true,
  .oppositeSum true true,
  .edgeSum true 3 true,
  .edgeSource true 0 0,
  .edgeSource true 0 1,
  .edgeSource true 0 2,
  .oppositeDegree true 1 false,
  .oppositeDegree true 2 false,
  .edgeSource true 3 0,
  .edgeSource true 3 1,
  .edgeSource true 3 2,
  .oppositeDegree true 4 false,
  .edgeSource true 5 0,
  .edgeSource true 5 1,
  .edgeSource true 5 2,
  .edgeSource true 6 0,
  .edgeSource true 6 1,
  .edgeSource true 6 2,
  .oppositeDegree true 7 false,
  .chosenDegree true 8 false,
  .oppositeDegree true 8 true,
  .edgeTarget true 8 3,
  .chosenDegree true 9 false,
  .oppositeDegree true 9 true,
  .edgeTarget true 9 3,
  .chosenDegree true 10 false,
  .oppositeDegree true 10 true,
  .edgeTarget true 10 3,
  .chosenDegree true 11 false,
  .oppositeDegree true 11 true,
  .edgeTarget true 11 3,
  .chosenDegree true 12 false,
  .oppositeDegree true 12 true,
  .edgeTarget true 12 3,
  .chosenDegree true 13 false,
  .oppositeDegree true 13 true,
  .edgeTarget true 13 3,
  .chosenDegree true 14 false,
  .oppositeDegree true 14 true,
  .edgeTarget true 14 3,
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
  .exposureLink false 0 1,
  .exposureCap false 0,
  .exposureLink false 3 0,
  .exposureCap false 3,
  .exposureLink false 5 2,
  .exposureLink false 5 0,
  .exposureLink false 5 1,
  .exposureCap false 5,
  .exposureLink false 6 2,
  .exposureCap false 6,
  .exposureLink true 9 0,
  .exposureLink true 9 2,
  .exposureCap true 9,
  .exposureLink true 10 3,
  .exposureLink true 10 0,
  .exposureCap true 10,
  .exposureLink true 12 1,
  .exposureCap true 12,
  .exposureLink true 15 1,
  .exposureCap true 15,
  .midpointBank 0 10 2 1 3,
  .midpointJoint 0 9 1 0 3,
  .midpointJoint 0 12 4 2 3,
  .midpointJoint 3 9 11 3 1,
  .midpointJoint 3 10 11 3 0,
  .midpointJoint 3 15 11 3 2,
  .midpointJoint 3 15 7 2 3,
  .midpointJoint 5 9 13 3 2,
  .midpointJoint 5 12 4 0 3,
  .midpointJoint 5 15 7 1 3,
  .midpointJoint 6 12 14 3 1,
  .crossOpposite false 0 0,
  .crossOpposite false 0 2,
  .crossOpposite false 0 3,
  .crossOpposite false 3 2,
  .crossOpposite false 3 3,
  .crossOpposite false 5 3,
  .crossOpposite false 6 3,
  .mixedFree false 2,
  .mixedFiveOpposite false 2,
  .mixedFree false 8,
  .receiver false 8,
  .mixedFree false 11,
  .receiver false 11,
  .mixedFree false 13,
  .receiver false 13,
  .mixedFree false 14,
  .receiver false 14,
  .crossOpposite true 9 3,
  .crossOpposite true 10 3,
  .crossOpposite true 12 3,
  .crossOpposite true 15 3,
  .mixedFree true 1,
  .receiver true 1,
  .mixedFree true 2,
  .receiver true 2,
  .mixedFree true 4,
  .receiver true 4,
  .mixedFree true 7,
  .receiver true 7,
  .nonneg (.opposite false 9),
  .nonneg (.opposite false 10),
  .nonneg (.opposite false 12),
  .nonneg (.opposite false 15),
  .nonneg (.opposite true 0),
  .nonneg (.opposite true 3),
  .nonneg (.opposite true 5),
  .nonneg (.opposite true 6),
  .nonneg (.edge false 8 3),
  .nonneg (.edge false 9 3),
  .nonneg (.edge false 10 3),
  .nonneg (.edge false 11 3),
  .nonneg (.edge false 12 3),
  .nonneg (.edge false 13 0),
  .nonneg (.edge false 13 1),
  .nonneg (.edge false 13 2),
  .nonneg (.edge false 13 3),
  .nonneg (.edge false 14 3),
  .nonneg (.edge false 15 3),
  .nonneg (.edge true 0 3),
  .nonneg (.edge true 1 3),
  .nonneg (.edge true 2 3),
  .nonneg (.edge true 3 3),
  .nonneg (.edge true 4 3),
  .nonneg (.edge true 5 3),
  .nonneg (.edge true 6 3),
  .nonneg (.edge true 7 3),
  .nonneg (.mix 1 1 1),
  .nonneg (.mix 1 1 2),
  .nonneg (.mix 1 1 3),
  .nonneg (.mix 1 1 4),
  .nonneg (.mix 1 2 1),
  .nonneg (.mix 1 2 2),
  .nonneg (.mix 1 3 1),
  .nonneg (.mix 1 4 1),
  .nonneg (.mix 2 1 1),
  .nonneg (.mix 2 1 2),
  .nonneg (.mix 2 1 3),
  .nonneg (.mix 2 1 4),
  .nonneg (.mix 2 2 1),
  .nonneg (.mix 2 2 2),
  .nonneg (.mix 2 3 1),
  .nonneg (.mix 2 4 1),
  .nonneg (.mix 2 5 1),
  .nonneg (.mix 4 1 1),
  .nonneg (.mix 4 1 2),
  .nonneg (.mix 4 1 3),
  .nonneg (.mix 4 1 4),
  .nonneg (.mix 4 2 1),
  .nonneg (.mix 4 2 2),
  .nonneg (.mix 4 3 1),
  .nonneg (.mix 4 4 1),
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
  .nonneg (.mix 11 4 1),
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
  .chosenZero false 9,
  .chosenZero false 10,
  .chosenZero false 12,
  .chosenZero false 15,
  .chosenZero true 0,
  .chosenUpperMixed true 2,
  .chosenZero true 3,
  .chosenZero true 5,
  .chosenZero true 6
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

end Q9DisconnectedEightReplay61
