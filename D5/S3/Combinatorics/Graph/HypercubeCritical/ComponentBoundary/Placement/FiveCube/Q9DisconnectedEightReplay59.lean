/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9DisconnectedEightReplay59
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact integer refutation for a disconnected eight-pure representative. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9IntegerProfileReplay
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9DisconnectedRowCatalogue

-- Generated from disconnected-exact.jsonl line 59 by generate.py.
-- Pure false masks [0, 3] and pure true masks [5, 6, 9, 10, 12, 15].
-- Row comments name the source and its explicit colour, mask and axis arguments.
-- Lean checks the annotations against the exact sparse rows and layout.

/-! Verified row and integer certificates for a transverse orbit representative. -/

set_option autoImplicit false

namespace Q9DisconnectedEightReplay59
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
  -- 7 matrix[7] upper · Q9ProfileRows.chosen_degree(false, 0) [equality, left ≤ right]
  ⟨[(0, 3), (64, -1), (96, -1), (97, -1), (98, -1), (99, -1)], 0⟩,
  -- 8 matrix[8] lower · Q9ProfileRows.opposite_degree(false, 0) [equality, right ≤ left]
  ⟨[(32, -3), (64, 1), (100, 1), (105, 1), (114, 1), (131, 1)], 0⟩,
  -- 9 matrix[10] upper · Q9ProfileRows.edge_target(false, 0, 0)
  ⟨[(33, -1), (96, 1)], 0⟩,
  -- 10 matrix[14] upper · Q9ProfileRows.edge_target(false, 0, 1)
  ⟨[(34, -1), (97, 1)], 0⟩,
  -- 11 matrix[18] upper · Q9ProfileRows.edge_target(false, 0, 2)
  ⟨[(36, -1), (98, 1)], 0⟩,
  -- 12 matrix[22] upper · Q9ProfileRows.edge_target(false, 0, 3)
  ⟨[(40, -1), (99, 1)], 0⟩,
  -- 13 matrix[25] upper · Q9ProfileRows.chosen_degree(false, 1) [equality, left ≤ right]
  ⟨[(1, 3), (65, -1), (100, -1), (101, -1), (102, -1), (103, -1)], 0⟩,
  -- 14 matrix[26] lower · Q9ProfileRows.opposite_degree(false, 1) [equality, right ≤ left]
  ⟨[(33, -3), (65, 1), (96, 1), (109, 1), (118, 1), (135, 1)], 0⟩,
  -- 15 matrix[26] upper · Q9ProfileRows.opposite_degree(false, 1) [equality, left ≤ right]
  ⟨[(33, 3), (65, -1), (96, -1), (109, -1), (118, -1), (135, -1)], 0⟩,
  -- 16 matrix[36] upper · Q9ProfileRows.edge_target(false, 1, 2)
  ⟨[(37, -1), (102, 1)], 0⟩,
  -- 17 matrix[40] upper · Q9ProfileRows.edge_target(false, 1, 3)
  ⟨[(41, -1), (103, 1)], 0⟩,
  -- 18 matrix[43] upper · Q9ProfileRows.chosen_degree(false, 2) [equality, left ≤ right]
  ⟨[(2, 3), (66, -1), (104, -1), (105, -1), (106, -1), (107, -1)], 0⟩,
  -- 19 matrix[44] lower · Q9ProfileRows.opposite_degree(false, 2) [equality, right ≤ left]
  ⟨[(34, -3), (66, 1), (97, 1), (108, 1), (122, 1), (139, 1)], 0⟩,
  -- 20 matrix[44] upper · Q9ProfileRows.opposite_degree(false, 2) [equality, left ≤ right]
  ⟨[(34, 3), (66, -1), (97, -1), (108, -1), (122, -1), (139, -1)], 0⟩,
  -- 21 matrix[54] upper · Q9ProfileRows.edge_target(false, 2, 2)
  ⟨[(38, -1), (106, 1)], 0⟩,
  -- 22 matrix[58] upper · Q9ProfileRows.edge_target(false, 2, 3)
  ⟨[(42, -1), (107, 1)], 0⟩,
  -- 23 matrix[61] upper · Q9ProfileRows.chosen_degree(false, 3) [equality, left ≤ right]
  ⟨[(3, 3), (67, -1), (108, -1), (109, -1), (110, -1), (111, -1)], 0⟩,
  -- 24 matrix[62] lower · Q9ProfileRows.opposite_degree(false, 3) [equality, right ≤ left]
  ⟨[(35, -3), (67, 1), (101, 1), (104, 1), (126, 1), (143, 1)], 0⟩,
  -- 25 matrix[64] upper · Q9ProfileRows.edge_target(false, 3, 0)
  ⟨[(34, -1), (108, 1)], 0⟩,
  -- 26 matrix[68] upper · Q9ProfileRows.edge_target(false, 3, 1)
  ⟨[(33, -1), (109, 1)], 0⟩,
  -- 27 matrix[72] upper · Q9ProfileRows.edge_target(false, 3, 2)
  ⟨[(39, -1), (110, 1)], 0⟩,
  -- 28 matrix[76] upper · Q9ProfileRows.edge_target(false, 3, 3)
  ⟨[(43, -1), (111, 1)], 0⟩,
  -- 29 matrix[79] lower · Q9ProfileRows.chosen_degree(false, 4) [equality, right ≤ left]
  ⟨[(4, -3), (68, 1), (112, 1), (113, 1), (114, 1), (115, 1)], 0⟩,
  -- 30 matrix[80] upper · Q9ProfileRows.opposite_degree(false, 4) [equality, left ≤ right]
  ⟨[(36, 3), (68, -1), (98, -1), (116, -1), (121, -1), (147, -1)], 0⟩,
  -- 31 matrix[89] upper · Q9ProfileRows.edge_source(false, 4, 2)
  ⟨[(4, -1), (114, 1)], 0⟩,
  -- 32 matrix[94] upper · Q9ProfileRows.edge_target(false, 4, 3)
  ⟨[(44, -1), (115, 1)], 0⟩,
  -- 33 matrix[97] lower · Q9ProfileRows.chosen_degree(false, 5) [equality, right ≤ left]
  ⟨[(5, -3), (69, 1), (116, 1), (117, 1), (118, 1), (119, 1)], 0⟩,
  -- 34 matrix[98] lower · Q9ProfileRows.opposite_degree(false, 5) [equality, right ≤ left]
  ⟨[(37, -3), (69, 1), (102, 1), (112, 1), (125, 1), (151, 1)], 0⟩,
  -- 35 matrix[98] upper · Q9ProfileRows.opposite_degree(false, 5) [equality, left ≤ right]
  ⟨[(37, 3), (69, -1), (102, -1), (112, -1), (125, -1), (151, -1)], 0⟩,
  -- 36 matrix[99] upper · Q9ProfileRows.edge_source(false, 5, 0)
  ⟨[(5, -1), (116, 1)], 0⟩,
  -- 37 matrix[103] upper · Q9ProfileRows.edge_source(false, 5, 1)
  ⟨[(5, -1), (117, 1)], 0⟩,
  -- 38 matrix[107] upper · Q9ProfileRows.edge_source(false, 5, 2)
  ⟨[(5, -1), (118, 1)], 0⟩,
  -- 39 matrix[111] upper · Q9ProfileRows.edge_source(false, 5, 3)
  ⟨[(5, -1), (119, 1)], 0⟩,
  -- 40 matrix[115] lower · Q9ProfileRows.chosen_degree(false, 6) [equality, right ≤ left]
  ⟨[(6, -3), (70, 1), (120, 1), (121, 1), (122, 1), (123, 1)], 0⟩,
  -- 41 matrix[116] lower · Q9ProfileRows.opposite_degree(false, 6) [equality, right ≤ left]
  ⟨[(38, -3), (70, 1), (106, 1), (113, 1), (124, 1), (155, 1)], 0⟩,
  -- 42 matrix[116] upper · Q9ProfileRows.opposite_degree(false, 6) [equality, left ≤ right]
  ⟨[(38, 3), (70, -1), (106, -1), (113, -1), (124, -1), (155, -1)], 0⟩,
  -- 43 matrix[117] upper · Q9ProfileRows.edge_source(false, 6, 0)
  ⟨[(6, -1), (120, 1)], 0⟩,
  -- 44 matrix[121] upper · Q9ProfileRows.edge_source(false, 6, 1)
  ⟨[(6, -1), (121, 1)], 0⟩,
  -- 45 matrix[125] upper · Q9ProfileRows.edge_source(false, 6, 2)
  ⟨[(6, -1), (122, 1)], 0⟩,
  -- 46 matrix[129] upper · Q9ProfileRows.edge_source(false, 6, 3)
  ⟨[(6, -1), (123, 1)], 0⟩,
  -- 47 matrix[133] lower · Q9ProfileRows.chosen_degree(false, 7) [equality, right ≤ left]
  ⟨[(7, -3), (71, 1), (124, 1), (125, 1), (126, 1), (127, 1)], 0⟩,
  -- 48 matrix[134] upper · Q9ProfileRows.opposite_degree(false, 7) [equality, left ≤ right]
  ⟨[(39, 3), (71, -1), (110, -1), (117, -1), (120, -1), (159, -1)], 0⟩,
  -- 49 matrix[143] upper · Q9ProfileRows.edge_source(false, 7, 2)
  ⟨[(7, -1), (126, 1)], 0⟩,
  -- 50 matrix[148] upper · Q9ProfileRows.edge_target(false, 7, 3)
  ⟨[(47, -1), (127, 1)], 0⟩,
  -- 51 matrix[151] lower · Q9ProfileRows.chosen_degree(false, 8) [equality, right ≤ left]
  ⟨[(8, -3), (72, 1), (128, 1), (129, 1), (130, 1), (131, 1)], 0⟩,
  -- 52 matrix[152] upper · Q9ProfileRows.opposite_degree(false, 8) [equality, left ≤ right]
  ⟨[(40, 3), (72, -1), (99, -1), (132, -1), (137, -1), (146, -1)], 0⟩,
  -- 53 matrix[162] upper · Q9ProfileRows.edge_target(false, 8, 2)
  ⟨[(44, -1), (130, 1)], 0⟩,
  -- 54 matrix[165] upper · Q9ProfileRows.edge_source(false, 8, 3)
  ⟨[(8, -1), (131, 1)], 0⟩,
  -- 55 matrix[169] lower · Q9ProfileRows.chosen_degree(false, 9) [equality, right ≤ left]
  ⟨[(9, -3), (73, 1), (132, 1), (133, 1), (134, 1), (135, 1)], 0⟩,
  -- 56 matrix[170] upper · Q9ProfileRows.opposite_degree(false, 9) [equality, left ≤ right]
  ⟨[(41, 3), (73, -1), (103, -1), (128, -1), (141, -1), (150, -1)], 0⟩,
  -- 57 matrix[171] upper · Q9ProfileRows.edge_source(false, 9, 0)
  ⟨[(9, -1), (132, 1)], 0⟩,
  -- 58 matrix[175] upper · Q9ProfileRows.edge_source(false, 9, 1)
  ⟨[(9, -1), (133, 1)], 0⟩,
  -- 59 matrix[179] upper · Q9ProfileRows.edge_source(false, 9, 2)
  ⟨[(9, -1), (134, 1)], 0⟩,
  -- 60 matrix[183] upper · Q9ProfileRows.edge_source(false, 9, 3)
  ⟨[(9, -1), (135, 1)], 0⟩,
  -- 61 matrix[187] lower · Q9ProfileRows.chosen_degree(false, 10) [equality, right ≤ left]
  ⟨[(10, -3), (74, 1), (136, 1), (137, 1), (138, 1), (139, 1)], 0⟩,
  -- 62 matrix[188] upper · Q9ProfileRows.opposite_degree(false, 10) [equality, left ≤ right]
  ⟨[(42, 3), (74, -1), (107, -1), (129, -1), (140, -1), (154, -1)], 0⟩,
  -- 63 matrix[189] upper · Q9ProfileRows.edge_source(false, 10, 0)
  ⟨[(10, -1), (136, 1)], 0⟩,
  -- 64 matrix[193] upper · Q9ProfileRows.edge_source(false, 10, 1)
  ⟨[(10, -1), (137, 1)], 0⟩,
  -- 65 matrix[197] upper · Q9ProfileRows.edge_source(false, 10, 2)
  ⟨[(10, -1), (138, 1)], 0⟩,
  -- 66 matrix[201] upper · Q9ProfileRows.edge_source(false, 10, 3)
  ⟨[(10, -1), (139, 1)], 0⟩,
  -- 67 matrix[205] lower · Q9ProfileRows.chosen_degree(false, 11) [equality, right ≤ left]
  ⟨[(11, -3), (75, 1), (140, 1), (141, 1), (142, 1), (143, 1)], 0⟩,
  -- 68 matrix[206] upper · Q9ProfileRows.opposite_degree(false, 11) [equality, left ≤ right]
  ⟨[(43, 3), (75, -1), (111, -1), (133, -1), (136, -1), (158, -1)], 0⟩,
  -- 69 matrix[216] upper · Q9ProfileRows.edge_target(false, 11, 2)
  ⟨[(47, -1), (142, 1)], 0⟩,
  -- 70 matrix[219] upper · Q9ProfileRows.edge_source(false, 11, 3)
  ⟨[(11, -1), (143, 1)], 0⟩,
  -- 71 matrix[223] lower · Q9ProfileRows.chosen_degree(false, 12) [equality, right ≤ left]
  ⟨[(12, -3), (76, 1), (144, 1), (145, 1), (146, 1), (147, 1)], 0⟩,
  -- 72 matrix[224] lower · Q9ProfileRows.opposite_degree(false, 12) [equality, right ≤ left]
  ⟨[(44, -3), (76, 1), (115, 1), (130, 1), (148, 1), (153, 1)], 0⟩,
  -- 73 matrix[225] upper · Q9ProfileRows.edge_source(false, 12, 0)
  ⟨[(12, -1), (144, 1)], 0⟩,
  -- 74 matrix[233] upper · Q9ProfileRows.edge_source(false, 12, 2)
  ⟨[(12, -1), (146, 1)], 0⟩,
  -- 75 matrix[237] upper · Q9ProfileRows.edge_source(false, 12, 3)
  ⟨[(12, -1), (147, 1)], 0⟩,
  -- 76 matrix[241] upper · Q9ProfileRows.chosen_degree(false, 13) [equality, left ≤ right]
  ⟨[(13, 3), (77, -1), (148, -1), (149, -1), (150, -1), (151, -1)], 0⟩,
  -- 77 matrix[242] lower · Q9ProfileRows.opposite_degree(false, 13) [equality, right ≤ left]
  ⟨[(45, -3), (77, 1), (119, 1), (134, 1), (144, 1), (157, 1)], 0⟩,
  -- 78 matrix[242] upper · Q9ProfileRows.opposite_degree(false, 13) [equality, left ≤ right]
  ⟨[(45, 3), (77, -1), (119, -1), (134, -1), (144, -1), (157, -1)], 0⟩,
  -- 79 matrix[244] upper · Q9ProfileRows.edge_target(false, 13, 0)
  ⟨[(44, -1), (148, 1)], 0⟩,
  -- 80 matrix[248] upper · Q9ProfileRows.edge_target(false, 13, 1)
  ⟨[(47, -1), (149, 1)], 0⟩,
  -- 81 matrix[251] upper · Q9ProfileRows.edge_source(false, 13, 2)
  ⟨[(13, -1), (150, 1)], 0⟩,
  -- 82 matrix[252] upper · Q9ProfileRows.edge_target(false, 13, 2)
  ⟨[(41, -1), (150, 1)], 0⟩,
  -- 83 matrix[255] upper · Q9ProfileRows.edge_source(false, 13, 3)
  ⟨[(13, -1), (151, 1)], 0⟩,
  -- 84 matrix[256] upper · Q9ProfileRows.edge_target(false, 13, 3)
  ⟨[(37, -1), (151, 1)], 0⟩,
  -- 85 matrix[259] upper · Q9ProfileRows.chosen_degree(false, 14) [equality, left ≤ right]
  ⟨[(14, 3), (78, -1), (152, -1), (153, -1), (154, -1), (155, -1)], 0⟩,
  -- 86 matrix[260] lower · Q9ProfileRows.opposite_degree(false, 14) [equality, right ≤ left]
  ⟨[(46, -3), (78, 1), (123, 1), (138, 1), (145, 1), (156, 1)], 0⟩,
  -- 87 matrix[260] upper · Q9ProfileRows.opposite_degree(false, 14) [equality, left ≤ right]
  ⟨[(46, 3), (78, -1), (123, -1), (138, -1), (145, -1), (156, -1)], 0⟩,
  -- 88 matrix[262] upper · Q9ProfileRows.edge_target(false, 14, 0)
  ⟨[(47, -1), (152, 1)], 0⟩,
  -- 89 matrix[266] upper · Q9ProfileRows.edge_target(false, 14, 1)
  ⟨[(44, -1), (153, 1)], 0⟩,
  -- 90 matrix[269] upper · Q9ProfileRows.edge_source(false, 14, 2)
  ⟨[(14, -1), (154, 1)], 0⟩,
  -- 91 matrix[270] upper · Q9ProfileRows.edge_target(false, 14, 2)
  ⟨[(42, -1), (154, 1)], 0⟩,
  -- 92 matrix[273] upper · Q9ProfileRows.edge_source(false, 14, 3)
  ⟨[(14, -1), (155, 1)], 0⟩,
  -- 93 matrix[274] upper · Q9ProfileRows.edge_target(false, 14, 3)
  ⟨[(38, -1), (155, 1)], 0⟩,
  -- 94 matrix[277] lower · Q9ProfileRows.chosen_degree(false, 15) [equality, right ≤ left]
  ⟨[(15, -3), (79, 1), (156, 1), (157, 1), (158, 1), (159, 1)], 0⟩,
  -- 95 matrix[278] lower · Q9ProfileRows.opposite_degree(false, 15) [equality, right ≤ left]
  ⟨[(47, -3), (79, 1), (127, 1), (142, 1), (149, 1), (152, 1)], 0⟩,
  -- 96 matrix[283] upper · Q9ProfileRows.edge_source(false, 15, 1)
  ⟨[(15, -1), (157, 1)], 0⟩,
  -- 97 matrix[287] upper · Q9ProfileRows.edge_source(false, 15, 2)
  ⟨[(15, -1), (158, 1)], 0⟩,
  -- 98 matrix[291] upper · Q9ProfileRows.edge_source(false, 15, 3)
  ⟨[(15, -1), (159, 1)], 0⟩,
  -- 99 matrix[295] lower · Q9ProfileRows.chosen_sum(true) [equality, right ≤ left]
  ⟨[(16, -1), (17, -1), (18, -1), (19, -1), (20, -1), (21, -1), (22, -1), (23, -1), (24, -1), (25, -1), (26, -1), (27, -1), (28, -1), (29, -1), (30, -1), (31, -1), (225, 3)], 0⟩,
  -- 100 matrix[296] lower · Q9ProfileRows.opposite_sum(true) [equality, right ≤ left]
  ⟨[(48, -1), (49, -1), (50, -1), (51, -1), (52, -1), (53, -1), (54, -1), (55, -1), (56, -1), (57, -1), (58, -1), (59, -1), (60, -1), (61, -1), (62, -1), (63, -1), (225, 3)], 0⟩,
  -- 101 matrix[297] lower · Q9ProfileRows.free_sum(true) [equality, right ≤ left]
  ⟨[(80, -1), (81, -1), (82, -1), (83, -1), (84, -1), (85, -1), (86, -1), (87, -1), (88, -1), (89, -1), (90, -1), (91, -1), (92, -1), (93, -1), (94, -1), (95, -1), (225, 5)], 0⟩,
  -- 102 matrix[298] lower · Q9ProfileRows.edge_sum(true, 0) [equality, right ≤ left]
  ⟨[(160, -1), (164, -1), (168, -1), (172, -1), (176, -1), (180, -1), (184, -1), (188, -1), (192, -1), (196, -1), (200, -1), (204, -1), (208, -1), (212, -1), (216, -1), (220, -1), (225, 1)], 0⟩,
  -- 103 matrix[299] lower · Q9ProfileRows.edge_sum(true, 1) [equality, right ≤ left]
  ⟨[(161, -1), (165, -1), (169, -1), (173, -1), (177, -1), (181, -1), (185, -1), (189, -1), (193, -1), (197, -1), (201, -1), (205, -1), (209, -1), (213, -1), (217, -1), (221, -1), (225, 1)], 0⟩,
  -- 104 matrix[300] lower · Q9ProfileRows.edge_sum(true, 2) [equality, right ≤ left]
  ⟨[(162, -1), (166, -1), (170, -1), (174, -1), (178, -1), (182, -1), (186, -1), (190, -1), (194, -1), (198, -1), (202, -1), (206, -1), (210, -1), (214, -1), (218, -1), (222, -1), (225, 1)], 0⟩,
  -- 105 matrix[300] upper · Q9ProfileRows.edge_sum(true, 2) [equality, left ≤ right]
  ⟨[(162, 1), (166, 1), (170, 1), (174, 1), (178, 1), (182, 1), (186, 1), (190, 1), (194, 1), (198, 1), (202, 1), (206, 1), (210, 1), (214, 1), (218, 1), (222, 1), (225, -1)], 0⟩,
  -- 106 matrix[301] upper · Q9ProfileRows.edge_sum(true, 3) [equality, left ≤ right]
  ⟨[(163, 1), (167, 1), (171, 1), (175, 1), (179, 1), (183, 1), (187, 1), (191, 1), (195, 1), (199, 1), (203, 1), (207, 1), (211, 1), (215, 1), (219, 1), (223, 1), (225, -1)], 0⟩,
  -- 107 matrix[302] lower · Q9ProfileRows.chosen_degree(true, 0) [equality, right ≤ left]
  ⟨[(16, -3), (80, 1), (160, 1), (161, 1), (162, 1), (163, 1)], 0⟩,
  -- 108 matrix[303] upper · Q9ProfileRows.opposite_degree(true, 0) [equality, left ≤ right]
  ⟨[(48, 3), (80, -1), (164, -1), (169, -1), (178, -1), (195, -1)], 0⟩,
  -- 109 matrix[308] upper · Q9ProfileRows.edge_source(true, 0, 1)
  ⟨[(16, -1), (161, 1)], 0⟩,
  -- 110 matrix[320] lower · Q9ProfileRows.chosen_degree(true, 1) [equality, right ≤ left]
  ⟨[(17, -3), (81, 1), (164, 1), (165, 1), (166, 1), (167, 1)], 0⟩,
  -- 111 matrix[321] upper · Q9ProfileRows.opposite_degree(true, 1) [equality, left ≤ right]
  ⟨[(49, 3), (81, -1), (160, -1), (173, -1), (182, -1), (199, -1)], 0⟩,
  -- 112 matrix[322] upper · Q9ProfileRows.edge_source(true, 1, 0)
  ⟨[(17, -1), (164, 1)], 0⟩,
  -- 113 matrix[338] lower · Q9ProfileRows.chosen_degree(true, 2) [equality, right ≤ left]
  ⟨[(18, -3), (82, 1), (168, 1), (169, 1), (170, 1), (171, 1)], 0⟩,
  -- 114 matrix[339] upper · Q9ProfileRows.opposite_degree(true, 2) [equality, left ≤ right]
  ⟨[(50, 3), (82, -1), (161, -1), (172, -1), (186, -1), (203, -1)], 0⟩,
  -- 115 matrix[344] upper · Q9ProfileRows.edge_source(true, 2, 1)
  ⟨[(18, -1), (169, 1)], 0⟩,
  -- 116 matrix[356] lower · Q9ProfileRows.chosen_degree(true, 3) [equality, right ≤ left]
  ⟨[(19, -3), (83, 1), (172, 1), (173, 1), (174, 1), (175, 1)], 0⟩,
  -- 117 matrix[357] upper · Q9ProfileRows.opposite_degree(true, 3) [equality, left ≤ right]
  ⟨[(51, 3), (83, -1), (165, -1), (168, -1), (190, -1), (207, -1)], 0⟩,
  -- 118 matrix[358] upper · Q9ProfileRows.edge_source(true, 3, 0)
  ⟨[(19, -1), (172, 1)], 0⟩,
  -- 119 matrix[374] lower · Q9ProfileRows.chosen_degree(true, 4) [equality, right ≤ left]
  ⟨[(20, -3), (84, 1), (176, 1), (177, 1), (178, 1), (179, 1)], 0⟩,
  -- 120 matrix[375] lower · Q9ProfileRows.opposite_degree(true, 4) [equality, right ≤ left]
  ⟨[(52, -3), (84, 1), (162, 1), (180, 1), (185, 1), (211, 1)], 0⟩,
  -- 121 matrix[375] upper · Q9ProfileRows.opposite_degree(true, 4) [equality, left ≤ right]
  ⟨[(52, 3), (84, -1), (162, -1), (180, -1), (185, -1), (211, -1)], 0⟩,
  -- 122 matrix[384] upper · Q9ProfileRows.edge_source(true, 4, 2)
  ⟨[(20, -1), (178, 1)], 0⟩,
  -- 123 matrix[385] upper · Q9ProfileRows.edge_target(true, 4, 2)
  ⟨[(48, -1), (178, 1)], 0⟩,
  -- 124 matrix[392] lower · Q9ProfileRows.chosen_degree(true, 5) [equality, right ≤ left]
  ⟨[(21, -3), (85, 1), (180, 1), (181, 1), (182, 1), (183, 1)], 0⟩,
  -- 125 matrix[393] lower · Q9ProfileRows.opposite_degree(true, 5) [equality, right ≤ left]
  ⟨[(53, -3), (85, 1), (166, 1), (176, 1), (189, 1), (215, 1)], 0⟩,
  -- 126 matrix[403] upper · Q9ProfileRows.edge_target(true, 5, 2)
  ⟨[(49, -1), (182, 1)], 0⟩,
  -- 127 matrix[410] lower · Q9ProfileRows.chosen_degree(true, 6) [equality, right ≤ left]
  ⟨[(22, -3), (86, 1), (184, 1), (185, 1), (186, 1), (187, 1)], 0⟩,
  -- 128 matrix[411] lower · Q9ProfileRows.opposite_degree(true, 6) [equality, right ≤ left]
  ⟨[(54, -3), (86, 1), (170, 1), (177, 1), (188, 1), (219, 1)], 0⟩,
  -- 129 matrix[421] upper · Q9ProfileRows.edge_target(true, 6, 2)
  ⟨[(50, -1), (186, 1)], 0⟩,
  -- 130 matrix[428] lower · Q9ProfileRows.chosen_degree(true, 7) [equality, right ≤ left]
  ⟨[(23, -3), (87, 1), (188, 1), (189, 1), (190, 1), (191, 1)], 0⟩,
  -- 131 matrix[429] lower · Q9ProfileRows.opposite_degree(true, 7) [equality, right ≤ left]
  ⟨[(55, -3), (87, 1), (174, 1), (181, 1), (184, 1), (223, 1)], 0⟩,
  -- 132 matrix[429] upper · Q9ProfileRows.opposite_degree(true, 7) [equality, left ≤ right]
  ⟨[(55, 3), (87, -1), (174, -1), (181, -1), (184, -1), (223, -1)], 0⟩,
  -- 133 matrix[439] upper · Q9ProfileRows.edge_target(true, 7, 2)
  ⟨[(51, -1), (190, 1)], 0⟩,
  -- 134 matrix[446] lower · Q9ProfileRows.chosen_degree(true, 8) [equality, right ≤ left]
  ⟨[(24, -3), (88, 1), (192, 1), (193, 1), (194, 1), (195, 1)], 0⟩,
  -- 135 matrix[447] lower · Q9ProfileRows.opposite_degree(true, 8) [equality, right ≤ left]
  ⟨[(56, -3), (88, 1), (163, 1), (196, 1), (201, 1), (210, 1)], 0⟩,
  -- 136 matrix[461] upper · Q9ProfileRows.edge_target(true, 8, 3)
  ⟨[(48, -1), (195, 1)], 0⟩,
  -- 137 matrix[464] lower · Q9ProfileRows.chosen_degree(true, 9) [equality, right ≤ left]
  ⟨[(25, -3), (89, 1), (196, 1), (197, 1), (198, 1), (199, 1)], 0⟩,
  -- 138 matrix[464] upper · Q9ProfileRows.chosen_degree(true, 9) [equality, left ≤ right]
  ⟨[(25, 3), (89, -1), (196, -1), (197, -1), (198, -1), (199, -1)], 0⟩,
  -- 139 matrix[465] lower · Q9ProfileRows.opposite_degree(true, 9) [equality, right ≤ left]
  ⟨[(57, -3), (89, 1), (167, 1), (192, 1), (205, 1), (214, 1)], 0⟩,
  -- 140 matrix[479] upper · Q9ProfileRows.edge_target(true, 9, 3)
  ⟨[(49, -1), (199, 1)], 0⟩,
  -- 141 matrix[482] lower · Q9ProfileRows.chosen_degree(true, 10) [equality, right ≤ left]
  ⟨[(26, -3), (90, 1), (200, 1), (201, 1), (202, 1), (203, 1)], 0⟩,
  -- 142 matrix[482] upper · Q9ProfileRows.chosen_degree(true, 10) [equality, left ≤ right]
  ⟨[(26, 3), (90, -1), (200, -1), (201, -1), (202, -1), (203, -1)], 0⟩,
  -- 143 matrix[483] lower · Q9ProfileRows.opposite_degree(true, 10) [equality, right ≤ left]
  ⟨[(58, -3), (90, 1), (171, 1), (193, 1), (204, 1), (218, 1)], 0⟩,
  -- 144 matrix[497] upper · Q9ProfileRows.edge_target(true, 10, 3)
  ⟨[(50, -1), (203, 1)], 0⟩,
  -- 145 matrix[500] lower · Q9ProfileRows.chosen_degree(true, 11) [equality, right ≤ left]
  ⟨[(27, -3), (91, 1), (204, 1), (205, 1), (206, 1), (207, 1)], 0⟩,
  -- 146 matrix[500] upper · Q9ProfileRows.chosen_degree(true, 11) [equality, left ≤ right]
  ⟨[(27, 3), (91, -1), (204, -1), (205, -1), (206, -1), (207, -1)], 0⟩,
  -- 147 matrix[501] lower · Q9ProfileRows.opposite_degree(true, 11) [equality, right ≤ left]
  ⟨[(59, -3), (91, 1), (175, 1), (197, 1), (200, 1), (222, 1)], 0⟩,
  -- 148 matrix[515] upper · Q9ProfileRows.edge_target(true, 11, 3)
  ⟨[(51, -1), (207, 1)], 0⟩,
  -- 149 matrix[518] upper · Q9ProfileRows.chosen_degree(true, 12) [equality, left ≤ right]
  ⟨[(28, 3), (92, -1), (208, -1), (209, -1), (210, -1), (211, -1)], 0⟩,
  -- 150 matrix[519] lower · Q9ProfileRows.opposite_degree(true, 12) [equality, right ≤ left]
  ⟨[(60, -3), (92, 1), (179, 1), (194, 1), (212, 1), (217, 1)], 0⟩,
  -- 151 matrix[536] upper · Q9ProfileRows.chosen_degree(true, 13) [equality, left ≤ right]
  ⟨[(29, 3), (93, -1), (212, -1), (213, -1), (214, -1), (215, -1)], 0⟩,
  -- 152 matrix[537] lower · Q9ProfileRows.opposite_degree(true, 13) [equality, right ≤ left]
  ⟨[(61, -3), (93, 1), (183, 1), (198, 1), (208, 1), (221, 1)], 0⟩,
  -- 153 matrix[554] upper · Q9ProfileRows.chosen_degree(true, 14) [equality, left ≤ right]
  ⟨[(30, 3), (94, -1), (216, -1), (217, -1), (218, -1), (219, -1)], 0⟩,
  -- 154 matrix[555] lower · Q9ProfileRows.opposite_degree(true, 14) [equality, right ≤ left]
  ⟨[(62, -3), (94, 1), (187, 1), (202, 1), (209, 1), (220, 1)], 0⟩,
  -- 155 matrix[572] upper · Q9ProfileRows.chosen_degree(true, 15) [equality, left ≤ right]
  ⟨[(31, 3), (95, -1), (220, -1), (221, -1), (222, -1), (223, -1)], 0⟩,
  -- 156 matrix[573] lower · Q9ProfileRows.opposite_degree(true, 15) [equality, right ≤ left]
  ⟨[(63, -3), (95, 1), (191, 1), (206, 1), (213, 1), (216, 1)], 0⟩,
  -- 157 matrix[590] lower · Q9ProfileRows.direction_sum() [equality, right ≤ left]
  ⟨[(224, -1), (225, -1)], -43⟩,
  -- 158 matrix[591] upper · Q9ProfileRows.total_cap(0)
  ⟨[(0, 1), (16, 1), (32, 1), (48, 1)], 17⟩,
  -- 159 matrix[595] upper · Q9ProfileRows.mixed_one_hot(1) [equality, left ≤ right]
  ⟨[(226, 1), (227, 1), (228, 1), (229, 1), (230, 1), (231, 1), (232, 1), (233, 1), (234, 1), (235, 1)], 1⟩,
  -- 160 matrix[596] upper · Q9ProfileRows.mixed_chosen(false, 1) [equality, left ≤ right]
  ⟨[(1, 1), (226, -1), (227, -1), (228, -1), (229, -1), (230, -1), (231, -2), (232, -2), (233, -3), (234, -4), (235, -5)], 0⟩,
  -- 161 matrix[597] upper · Q9ProfileRows.mixed_chosen(true, 1) [equality, left ≤ right]
  ⟨[(17, 1), (226, -1), (227, -2), (228, -3), (229, -4), (230, -5), (231, -1), (232, -2), (233, -1), (234, -1), (235, -1)], 0⟩,
  -- 162 matrix[598] upper · Q9ProfileRows.mixed_opposite_cap(1)
  ⟨[(33, 1), (49, 1), (226, -15), (227, -14), (228, -13), (229, -11), (230, -9), (231, -14), (232, -13), (233, -13), (234, -11), (235, -9)], 0⟩,
  -- 163 matrix[600] upper · Q9ProfileRows.mixed_one_hot(2) [equality, left ≤ right]
  ⟨[(236, 1), (237, 1), (238, 1), (239, 1), (240, 1), (241, 1), (242, 1), (243, 1), (244, 1), (245, 1)], 1⟩,
  -- 164 matrix[601] upper · Q9ProfileRows.mixed_chosen(false, 2) [equality, left ≤ right]
  ⟨[(2, 1), (236, -1), (237, -1), (238, -1), (239, -1), (240, -1), (241, -2), (242, -2), (243, -3), (244, -4), (245, -5)], 0⟩,
  -- 165 matrix[602] upper · Q9ProfileRows.mixed_chosen(true, 2) [equality, left ≤ right]
  ⟨[(18, 1), (236, -1), (237, -2), (238, -3), (239, -4), (240, -5), (241, -1), (242, -2), (243, -1), (244, -1), (245, -1)], 0⟩,
  -- 166 matrix[603] upper · Q9ProfileRows.mixed_opposite_cap(2)
  ⟨[(34, 1), (50, 1), (236, -15), (237, -14), (238, -13), (239, -11), (240, -9), (241, -14), (242, -13), (243, -13), (244, -11), (245, -9)], 0⟩,
  -- 167 matrix[604] upper · Q9ProfileRows.total_cap(3)
  ⟨[(3, 1), (19, 1), (35, 1), (51, 1)], 17⟩,
  -- 168 matrix[608] upper · Q9ProfileRows.mixed_one_hot(4) [equality, left ≤ right]
  ⟨[(246, 1), (247, 1), (248, 1), (249, 1), (250, 1), (251, 1), (252, 1), (253, 1), (254, 1), (255, 1)], 1⟩,
  -- 169 matrix[609] upper · Q9ProfileRows.mixed_chosen(false, 4) [equality, left ≤ right]
  ⟨[(4, 1), (246, -1), (247, -1), (248, -1), (249, -1), (250, -1), (251, -2), (252, -2), (253, -3), (254, -4), (255, -5)], 0⟩,
  -- 170 matrix[610] upper · Q9ProfileRows.mixed_chosen(true, 4) [equality, left ≤ right]
  ⟨[(20, 1), (246, -1), (247, -2), (248, -3), (249, -4), (250, -5), (251, -1), (252, -2), (253, -1), (254, -1), (255, -1)], 0⟩,
  -- 171 matrix[611] upper · Q9ProfileRows.mixed_opposite_cap(4)
  ⟨[(36, 1), (52, 1), (246, -15), (247, -14), (248, -13), (249, -11), (250, -9), (251, -14), (252, -13), (253, -13), (254, -11), (255, -9)], 0⟩,
  -- 172 matrix[612] upper · Q9ProfileRows.total_cap(5)
  ⟨[(5, 1), (21, 1), (37, 1), (53, 1)], 17⟩,
  -- 173 matrix[615] upper · Q9ProfileRows.total_cap(6)
  ⟨[(6, 1), (22, 1), (38, 1), (54, 1)], 17⟩,
  -- 174 matrix[619] upper · Q9ProfileRows.mixed_one_hot(7) [equality, left ≤ right]
  ⟨[(256, 1), (257, 1), (258, 1), (259, 1), (260, 1), (261, 1), (262, 1), (263, 1), (264, 1), (265, 1)], 1⟩,
  -- 175 matrix[620] upper · Q9ProfileRows.mixed_chosen(false, 7) [equality, left ≤ right]
  ⟨[(7, 1), (256, -1), (257, -1), (258, -1), (259, -1), (260, -1), (261, -2), (262, -2), (263, -3), (264, -4), (265, -5)], 0⟩,
  -- 176 matrix[621] upper · Q9ProfileRows.mixed_chosen(true, 7) [equality, left ≤ right]
  ⟨[(23, 1), (256, -1), (257, -2), (258, -3), (259, -4), (260, -5), (261, -1), (262, -2), (263, -1), (264, -1), (265, -1)], 0⟩,
  -- 177 matrix[622] upper · Q9ProfileRows.mixed_opposite_cap(7)
  ⟨[(39, 1), (55, 1), (256, -15), (257, -14), (258, -13), (259, -11), (260, -9), (261, -14), (262, -13), (263, -13), (264, -11), (265, -9)], 0⟩,
  -- 178 matrix[624] upper · Q9ProfileRows.mixed_one_hot(8) [equality, left ≤ right]
  ⟨[(266, 1), (267, 1), (268, 1), (269, 1), (270, 1), (271, 1), (272, 1), (273, 1), (274, 1), (275, 1)], 1⟩,
  -- 179 matrix[625] upper · Q9ProfileRows.mixed_chosen(false, 8) [equality, left ≤ right]
  ⟨[(8, 1), (266, -1), (267, -1), (268, -1), (269, -1), (270, -1), (271, -2), (272, -2), (273, -3), (274, -4), (275, -5)], 0⟩,
  -- 180 matrix[626] upper · Q9ProfileRows.mixed_chosen(true, 8) [equality, left ≤ right]
  ⟨[(24, 1), (266, -1), (267, -2), (268, -3), (269, -4), (270, -5), (271, -1), (272, -2), (273, -1), (274, -1), (275, -1)], 0⟩,
  -- 181 matrix[627] upper · Q9ProfileRows.mixed_opposite_cap(8)
  ⟨[(40, 1), (56, 1), (266, -15), (267, -14), (268, -13), (269, -11), (270, -9), (271, -14), (272, -13), (273, -13), (274, -11), (275, -9)], 0⟩,
  -- 182 matrix[628] upper · Q9ProfileRows.total_cap(9)
  ⟨[(9, 1), (25, 1), (41, 1), (57, 1)], 17⟩,
  -- 183 matrix[631] upper · Q9ProfileRows.total_cap(10)
  ⟨[(10, 1), (26, 1), (42, 1), (58, 1)], 17⟩,
  -- 184 matrix[635] upper · Q9ProfileRows.mixed_one_hot(11) [equality, left ≤ right]
  ⟨[(276, 1), (277, 1), (278, 1), (279, 1), (280, 1), (281, 1), (282, 1), (283, 1), (284, 1), (285, 1)], 1⟩,
  -- 185 matrix[636] upper · Q9ProfileRows.mixed_chosen(false, 11) [equality, left ≤ right]
  ⟨[(11, 1), (276, -1), (277, -1), (278, -1), (279, -1), (280, -1), (281, -2), (282, -2), (283, -3), (284, -4), (285, -5)], 0⟩,
  -- 186 matrix[637] upper · Q9ProfileRows.mixed_chosen(true, 11) [equality, left ≤ right]
  ⟨[(27, 1), (276, -1), (277, -2), (278, -3), (279, -4), (280, -5), (281, -1), (282, -2), (283, -1), (284, -1), (285, -1)], 0⟩,
  -- 187 matrix[638] upper · Q9ProfileRows.mixed_opposite_cap(11)
  ⟨[(43, 1), (59, 1), (276, -15), (277, -14), (278, -13), (279, -11), (280, -9), (281, -14), (282, -13), (283, -13), (284, -11), (285, -9)], 0⟩,
  -- 188 matrix[639] upper · Q9ProfileRows.total_cap(12)
  ⟨[(12, 1), (28, 1), (44, 1), (60, 1)], 17⟩,
  -- 189 matrix[643] upper · Q9ProfileRows.mixed_one_hot(13) [equality, left ≤ right]
  ⟨[(286, 1), (287, 1), (288, 1), (289, 1), (290, 1), (291, 1), (292, 1), (293, 1), (294, 1), (295, 1)], 1⟩,
  -- 190 matrix[644] upper · Q9ProfileRows.mixed_chosen(false, 13) [equality, left ≤ right]
  ⟨[(13, 1), (286, -1), (287, -1), (288, -1), (289, -1), (290, -1), (291, -2), (292, -2), (293, -3), (294, -4), (295, -5)], 0⟩,
  -- 191 matrix[645] upper · Q9ProfileRows.mixed_chosen(true, 13) [equality, left ≤ right]
  ⟨[(29, 1), (286, -1), (287, -2), (288, -3), (289, -4), (290, -5), (291, -1), (292, -2), (293, -1), (294, -1), (295, -1)], 0⟩,
  -- 192 matrix[646] upper · Q9ProfileRows.mixed_opposite_cap(13)
  ⟨[(45, 1), (61, 1), (286, -15), (287, -14), (288, -13), (289, -11), (290, -9), (291, -14), (292, -13), (293, -13), (294, -11), (295, -9)], 0⟩,
  -- 193 matrix[648] upper · Q9ProfileRows.mixed_one_hot(14) [equality, left ≤ right]
  ⟨[(296, 1), (297, 1), (298, 1), (299, 1), (300, 1), (301, 1), (302, 1), (303, 1), (304, 1), (305, 1)], 1⟩,
  -- 194 matrix[649] upper · Q9ProfileRows.mixed_chosen(false, 14) [equality, left ≤ right]
  ⟨[(14, 1), (296, -1), (297, -1), (298, -1), (299, -1), (300, -1), (301, -2), (302, -2), (303, -3), (304, -4), (305, -5)], 0⟩,
  -- 195 matrix[650] upper · Q9ProfileRows.mixed_chosen(true, 14) [equality, left ≤ right]
  ⟨[(30, 1), (296, -1), (297, -2), (298, -3), (299, -4), (300, -5), (301, -1), (302, -2), (303, -1), (304, -1), (305, -1)], 0⟩,
  -- 196 matrix[651] upper · Q9ProfileRows.mixed_opposite_cap(14)
  ⟨[(46, 1), (62, 1), (296, -15), (297, -14), (298, -13), (299, -11), (300, -9), (301, -14), (302, -13), (303, -13), (304, -11), (305, -9)], 0⟩,
  -- 197 matrix[652] upper · Q9ProfileRows.total_cap(15)
  ⟨[(15, 1), (31, 1), (47, 1), (63, 1)], 17⟩,
  -- 198 matrix[653] upper · Q9ProfileRows.exposed_joint_cap(true, 15)
  ⟨[(15, 2), (31, 2), (47, 1), (63, 1)], 29⟩,
  -- 199 matrix[665] upper · Q9ProfileRows.exposure_link(true, 5, 2)
  ⟨[(235, 1), (308, -1)], 0⟩,
  -- 200 matrix[666] upper · Q9ProfileRows.exposure_link(true, 5, 0)
  ⟨[(255, 1), (308, -1)], 0⟩,
  -- 201 matrix[668] upper · Q9ProfileRows.exposure_link(true, 5, 1)
  ⟨[(265, 1), (308, -1)], 0⟩,
  -- 202 matrix[669] upper · Q9ProfileRows.exposure_cap(true, 5)
  ⟨[(21, 1), (308, 6)], 14⟩,
  -- 203 matrix[670] upper · Q9ProfileRows.exposure_link(true, 6, 2)
  ⟨[(245, 1), (309, -1)], 0⟩,
  -- 204 matrix[671] upper · Q9ProfileRows.exposure_link(true, 6, 1)
  ⟨[(255, 1), (309, -1)], 0⟩,
  -- 205 matrix[673] upper · Q9ProfileRows.exposure_link(true, 6, 0)
  ⟨[(265, 1), (309, -1)], 0⟩,
  -- 206 matrix[674] upper · Q9ProfileRows.exposure_cap(true, 6)
  ⟨[(22, 1), (309, 6)], 14⟩,
  -- 207 matrix[676] upper · Q9ProfileRows.exposure_link(true, 9, 3)
  ⟨[(235, 1), (310, -1)], 0⟩,
  -- 208 matrix[677] upper · Q9ProfileRows.exposure_link(true, 9, 1)
  ⟨[(285, 1), (310, -1)], 0⟩,
  -- 209 matrix[679] upper · Q9ProfileRows.exposure_cap(true, 9)
  ⟨[(25, 1), (310, 6)], 14⟩,
  -- 210 matrix[680] upper · Q9ProfileRows.exposure_link(true, 10, 1)
  ⟨[(275, 1), (311, -1)], 0⟩,
  -- 211 matrix[681] upper · Q9ProfileRows.exposure_link(true, 10, 3)
  ⟨[(245, 1), (311, -1)], 0⟩,
  -- 212 matrix[684] upper · Q9ProfileRows.exposure_cap(true, 10)
  ⟨[(26, 1), (311, 6)], 14⟩,
  -- 213 matrix[685] upper · Q9ProfileRows.exposure_link(true, 12, 2)
  ⟨[(275, 1), (312, -1)], 0⟩,
  -- 214 matrix[686] upper · Q9ProfileRows.exposure_link(true, 12, 3)
  ⟨[(255, 1), (312, -1)], 0⟩,
  -- 215 matrix[689] upper · Q9ProfileRows.exposure_cap(true, 12)
  ⟨[(28, 1), (312, 6)], 14⟩,
  -- 216 matrix[690] upper · Q9ProfileRows.exposure_link(true, 15, 2)
  ⟨[(285, 1), (313, -1)], 0⟩,
  -- 217 matrix[693] upper · Q9ProfileRows.exposure_link(true, 15, 3)
  ⟨[(265, 1), (313, -1)], 0⟩,
  -- 218 matrix[694] upper · Q9ProfileRows.exposure_cap(true, 15)
  ⟨[(31, 1), (313, 6)], 14⟩,
  -- 219 matrix[715] upper · Q9ProfileRows.midpoint_caps.2(0, 5, 1, 0, 2)
  ⟨[(0, 2), (1, 2), (5, 2), (16, 2), (17, 2), (21, 2), (32, 1), (33, 1), (37, 1), (48, 1), (49, 1), (53, 1)], 76⟩,
  -- 220 matrix[722] upper · Q9ProfileRows.midpoint_caps.2(0, 10, 2, 1, 3)
  ⟨[(0, 2), (2, 2), (10, 2), (16, 2), (18, 2), (26, 2), (32, 1), (34, 1), (42, 1), (48, 1), (50, 1), (58, 1)], 76⟩,
  -- 221 matrix[723] upper · Q9ProfileRows.midpoint_caps.2(0, 12, 8, 3, 2)
  ⟨[(0, 2), (8, 2), (12, 2), (16, 2), (24, 2), (28, 2), (32, 1), (40, 1), (44, 1), (48, 1), (56, 1), (60, 1)], 76⟩,
  -- 222 matrix[725] upper · Q9ProfileRows.midpoint_caps.2(3, 5, 1, 1, 2)
  ⟨[(1, 2), (3, 2), (5, 2), (17, 2), (19, 2), (21, 2), (33, 1), (35, 1), (37, 1), (49, 1), (51, 1), (53, 1)], 76⟩,
  -- 223 matrix[727] upper · Q9ProfileRows.midpoint_caps.2(3, 6, 2, 0, 2)
  ⟨[(2, 2), (3, 2), (6, 2), (18, 2), (19, 2), (22, 2), (34, 1), (35, 1), (38, 1), (50, 1), (51, 1), (54, 1)], 76⟩,
  -- 224 matrix[729] upper · Q9ProfileRows.midpoint_caps.2(3, 9, 1, 1, 3)
  ⟨[(1, 2), (3, 2), (9, 2), (17, 2), (19, 2), (25, 2), (33, 1), (35, 1), (41, 1), (49, 1), (51, 1), (57, 1)], 76⟩,
  -- 225 matrix[733] upper · Q9ProfileRows.midpoint_caps.2(3, 15, 11, 3, 2)
  ⟨[(3, 2), (11, 2), (15, 2), (19, 2), (27, 2), (31, 2), (35, 1), (43, 1), (47, 1), (51, 1), (59, 1), (63, 1)], 76⟩,
  -- 226 matrix[743] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 0, 2)
  ⟨[(0, 1), (52, 1)], 16⟩,
  -- 227 matrix[782] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 3, 3)
  ⟨[(3, 1), (59, 1)], 16⟩,
  -- 228 matrix[928] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 1)
  ⟨[(49, 1), (226, -9), (227, -9), (228, -9), (229, -9), (230, -9), (231, -8), (232, -8), (233, -7), (234, -3), (235, -3)], 0⟩,
  -- 229 matrix[930] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 1)
  ⟨[(33, 2), (65, -1), (235, 32)], 32⟩,
  -- 230 matrix[932] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 2)
  ⟨[(50, 1), (236, -9), (237, -9), (238, -9), (239, -9), (240, -9), (241, -8), (242, -8), (243, -7), (244, -3), (245, -3)], 0⟩,
  -- 231 matrix[934] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 2)
  ⟨[(34, 2), (66, -1), (245, 32)], 32⟩,
  -- 232 matrix[935] upper · Q9ProfileRows.mixed_free_selector(false, 4)
  ⟨[(4, -3), (68, 1), (255, 3)], 0⟩,
  -- 233 matrix[936] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 4)
  ⟨[(52, 1), (246, -9), (247, -9), (248, -9), (249, -9), (250, -9), (251, -8), (252, -8), (253, -7), (254, -3), (255, -3)], 0⟩,
  -- 234 matrix[939] upper · Q9ProfileRows.mixed_free_selector(false, 7)
  ⟨[(7, -3), (71, 1), (265, 3)], 0⟩,
  -- 235 matrix[940] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 7)
  ⟨[(55, 1), (256, -9), (257, -9), (258, -9), (259, -9), (260, -9), (261, -8), (262, -8), (263, -7), (264, -3), (265, -3)], 0⟩,
  -- 236 matrix[943] upper · Q9ProfileRows.mixed_free_selector(false, 8)
  ⟨[(8, -3), (72, 1), (275, 3)], 0⟩,
  -- 237 matrix[944] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 8)
  ⟨[(56, 1), (266, -9), (267, -9), (268, -9), (269, -9), (270, -9), (271, -8), (272, -8), (273, -7), (274, -3), (275, -3)], 0⟩,
  -- 238 matrix[947] upper · Q9ProfileRows.mixed_free_selector(false, 11)
  ⟨[(11, -3), (75, 1), (285, 3)], 0⟩,
  -- 239 matrix[948] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 11)
  ⟨[(59, 1), (276, -9), (277, -9), (278, -9), (279, -9), (280, -9), (281, -8), (282, -8), (283, -7), (284, -3), (285, -3)], 0⟩,
  -- 240 matrix[952] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 13)
  ⟨[(61, 1), (286, -9), (287, -9), (288, -9), (289, -9), (290, -9), (291, -8), (292, -8), (293, -7), (294, -3), (295, -3)], 0⟩,
  -- 241 matrix[956] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 14)
  ⟨[(62, 1), (296, -9), (297, -9), (298, -9), (299, -9), (300, -9), (301, -8), (302, -8), (303, -7), (304, -3), (305, -3)], 0⟩,
  -- 242 matrix[960] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.2(false, 0, 0)
  ⟨[(0, 2), (32, 1), (48, 2)], 29⟩,
  -- 243 matrix[1025] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 5, 0)
  ⟨[(21, 1), (36, 1)], 16⟩,
  -- 244 matrix[1031] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 5, 2)
  ⟨[(21, 1), (33, 1)], 16⟩,
  -- 245 matrix[1032] upper · Q9ProfileRows.edge_overlap(true, 5, 3)
  ⟨[(21, 1), (61, 1), (183, -1)], 16⟩,
  -- 246 matrix[1040] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 6, 1)
  ⟨[(22, 1), (36, 1)], 16⟩,
  -- 247 matrix[1043] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 6, 2)
  ⟨[(22, 1), (34, 1)], 16⟩,
  -- 248 matrix[1044] upper · Q9ProfileRows.edge_overlap(true, 6, 3)
  ⟨[(22, 1), (62, 1), (187, -1)], 16⟩,
  -- 249 matrix[1077] upper · Q9ProfileRows.edge_overlap(true, 9, 2)
  ⟨[(25, 1), (61, 1), (198, -1)], 16⟩,
  -- 250 matrix[1082] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 9, 3)
  ⟨[(25, 1), (33, 1)], 16⟩,
  -- 251 matrix[1089] upper · Q9ProfileRows.edge_overlap(true, 10, 2)
  ⟨[(26, 1), (62, 1), (202, -1)], 16⟩,
  -- 252 matrix[1094] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 10, 3)
  ⟨[(26, 1), (34, 1)], 16⟩,
  -- 253 matrix[1107] upper · Q9ProfileRows.edge_overlap(true, 12, 0)
  ⟨[(28, 1), (61, 1), (208, -1)], 16⟩,
  -- 254 matrix[1110] upper · Q9ProfileRows.edge_overlap(true, 12, 1)
  ⟨[(28, 1), (62, 1), (209, -1)], 16⟩,
  -- 255 matrix[1118] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 12, 3)
  ⟨[(28, 1), (36, 1)], 16⟩,
  -- 256 matrix[1143] upper · Q9ProfileRows.edge_overlap(true, 15, 0)
  ⟨[(31, 1), (62, 1), (220, -1)], 16⟩,
  -- 257 matrix[1146] upper · Q9ProfileRows.edge_overlap(true, 15, 1)
  ⟨[(31, 1), (61, 1), (221, -1)], 16⟩,
  -- 258 matrix[1159] upper · Q9ProfileRows.mixed_free_selector(true, 2)
  ⟨[(18, -3), (82, 1), (240, 3)], 0⟩,
  -- 259 matrix[1166] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 4)
  ⟨[(52, 2), (84, -1), (250, 32)], 32⟩,
  -- 260 matrix[1167] upper · Q9ProfileRows.mixed_free_selector(true, 7)
  ⟨[(23, -3), (87, 1), (260, 3)], 0⟩,
  -- 261 matrix[1174] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 8)
  ⟨[(56, 2), (88, -1), (270, 32)], 32⟩,
  -- 262 matrix[1179] upper · Q9ProfileRows.mixed_free_selector(true, 13)
  ⟨[(29, -3), (93, 1), (290, 3)], 0⟩,
  -- 263 matrix[1182] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 13)
  ⟨[(61, 2), (93, -1), (290, 32)], 32⟩,
  -- 264 matrix[1183] upper · Q9ProfileRows.mixed_free_selector(true, 14)
  ⟨[(30, -3), (94, 1), (300, 3)], 0⟩,
  -- 265 matrix[1186] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 14)
  ⟨[(62, 2), (94, -1), (300, 32)], 32⟩,
  -- 266 matrix[1188] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.2(true, 5, 0)
  ⟨[(21, 2), (37, 2), (53, 1)], 29⟩,
  -- 267 matrix[1190] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.2(true, 6, 0)
  ⟨[(22, 2), (38, 2), (54, 1)], 29⟩,
  -- 268 matrix[1192] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.2(true, 9, 0)
  ⟨[(25, 2), (41, 2), (57, 1)], 29⟩,
  -- 269 matrix[1194] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.2(true, 10, 0)
  ⟨[(26, 2), (42, 2), (58, 1)], 29⟩,
  -- 270 matrix[1196] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.2(true, 12, 0)
  ⟨[(28, 2), (44, 2), (60, 1)], 29⟩,
  -- 271 matrix[1198] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.2(true, 15, 0)
  ⟨[(31, 2), (47, 2), (63, 1)], 29⟩,
  -- 272 root lower column 13 · Q9ProfileRows.chosen_lower_mixed for .chosen false 13
  ⟨[(13, -1)], -1⟩,
  -- 273 root lower column 14 · Q9ProfileRows.chosen_lower_mixed for .chosen false 14
  ⟨[(14, -1)], -1⟩,
  -- 274 root lower column 44 · Q9ProfileRows.eval_nonneg for .opposite false 12
  ⟨[(44, -1)], 0⟩,
  -- 275 root lower column 47 · Q9ProfileRows.eval_nonneg for .opposite false 15
  ⟨[(47, -1)], 0⟩,
  -- 276 root lower column 69 · Q9ProfileRows.eval_nonneg for .free false 5
  ⟨[(69, -1)], 0⟩,
  -- 277 root lower column 70 · Q9ProfileRows.eval_nonneg for .free false 6
  ⟨[(70, -1)], 0⟩,
  -- 278 root lower column 73 · Q9ProfileRows.eval_nonneg for .free false 9
  ⟨[(73, -1)], 0⟩,
  -- 279 root lower column 74 · Q9ProfileRows.eval_nonneg for .free false 10
  ⟨[(74, -1)], 0⟩,
  -- 280 root lower column 76 · Q9ProfileRows.eval_nonneg for .free false 12
  ⟨[(76, -1)], 0⟩,
  -- 281 root lower column 79 · Q9ProfileRows.eval_nonneg for .free false 15
  ⟨[(79, -1)], 0⟩,
  -- 282 root lower column 101 · Q9ProfileRows.eval_nonneg for .edge false 1 1
  ⟨[(101, -1)], 0⟩,
  -- 283 root lower column 104 · Q9ProfileRows.eval_nonneg for .edge false 2 0
  ⟨[(104, -1)], 0⟩,
  -- 284 root lower column 112 · Q9ProfileRows.eval_nonneg for .edge false 4 0
  ⟨[(112, -1)], 0⟩,
  -- 285 root lower column 113 · Q9ProfileRows.eval_nonneg for .edge false 4 1
  ⟨[(113, -1)], 0⟩,
  -- 286 root lower column 115 · Q9ProfileRows.eval_nonneg for .edge false 4 3
  ⟨[(115, -1)], 0⟩,
  -- 287 root lower column 118 · Q9ProfileRows.eval_nonneg for .edge false 5 2
  ⟨[(118, -1)], 0⟩,
  -- 288 root lower column 119 · Q9ProfileRows.eval_nonneg for .edge false 5 3
  ⟨[(119, -1)], 0⟩,
  -- 289 root lower column 122 · Q9ProfileRows.eval_nonneg for .edge false 6 2
  ⟨[(122, -1)], 0⟩,
  -- 290 root lower column 123 · Q9ProfileRows.eval_nonneg for .edge false 6 3
  ⟨[(123, -1)], 0⟩,
  -- 291 root lower column 127 · Q9ProfileRows.eval_nonneg for .edge false 7 3
  ⟨[(127, -1)], 0⟩,
  -- 292 root lower column 135 · Q9ProfileRows.eval_nonneg for .edge false 9 3
  ⟨[(135, -1)], 0⟩,
  -- 293 root lower column 138 · Q9ProfileRows.eval_nonneg for .edge false 10 2
  ⟨[(138, -1)], 0⟩,
  -- 294 root lower column 139 · Q9ProfileRows.eval_nonneg for .edge false 10 3
  ⟨[(139, -1)], 0⟩,
  -- 295 root lower column 160 · Q9ProfileRows.eval_nonneg for .edge true 0 0
  ⟨[(160, -1)], 0⟩,
  -- 296 root lower column 161 · Q9ProfileRows.eval_nonneg for .edge true 0 1
  ⟨[(161, -1)], 0⟩,
  -- 297 root lower column 162 · Q9ProfileRows.eval_nonneg for .edge true 0 2
  ⟨[(162, -1)], 0⟩,
  -- 298 root lower column 163 · Q9ProfileRows.eval_nonneg for .edge true 0 3
  ⟨[(163, -1)], 0⟩,
  -- 299 root lower column 166 · Q9ProfileRows.eval_nonneg for .edge true 1 2
  ⟨[(166, -1)], 0⟩,
  -- 300 root lower column 167 · Q9ProfileRows.eval_nonneg for .edge true 1 3
  ⟨[(167, -1)], 0⟩,
  -- 301 root lower column 170 · Q9ProfileRows.eval_nonneg for .edge true 2 2
  ⟨[(170, -1)], 0⟩,
  -- 302 root lower column 171 · Q9ProfileRows.eval_nonneg for .edge true 2 3
  ⟨[(171, -1)], 0⟩,
  -- 303 root lower column 172 · Q9ProfileRows.eval_nonneg for .edge true 3 0
  ⟨[(172, -1)], 0⟩,
  -- 304 root lower column 173 · Q9ProfileRows.eval_nonneg for .edge true 3 1
  ⟨[(173, -1)], 0⟩,
  -- 305 root lower column 174 · Q9ProfileRows.eval_nonneg for .edge true 3 2
  ⟨[(174, -1)], 0⟩,
  -- 306 root lower column 175 · Q9ProfileRows.eval_nonneg for .edge true 3 3
  ⟨[(175, -1)], 0⟩,
  -- 307 root lower column 176 · Q9ProfileRows.eval_nonneg for .edge true 4 0
  ⟨[(176, -1)], 0⟩,
  -- 308 root lower column 177 · Q9ProfileRows.eval_nonneg for .edge true 4 1
  ⟨[(177, -1)], 0⟩,
  -- 309 root lower column 179 · Q9ProfileRows.eval_nonneg for .edge true 4 3
  ⟨[(179, -1)], 0⟩,
  -- 310 root lower column 191 · Q9ProfileRows.eval_nonneg for .edge true 7 3
  ⟨[(191, -1)], 0⟩,
  -- 311 root lower column 192 · Q9ProfileRows.eval_nonneg for .edge true 8 0
  ⟨[(192, -1)], 0⟩,
  -- 312 root lower column 193 · Q9ProfileRows.eval_nonneg for .edge true 8 1
  ⟨[(193, -1)], 0⟩,
  -- 313 root lower column 194 · Q9ProfileRows.eval_nonneg for .edge true 8 2
  ⟨[(194, -1)], 0⟩,
  -- 314 root lower column 204 · Q9ProfileRows.eval_nonneg for .edge true 11 0
  ⟨[(204, -1)], 0⟩,
  -- 315 root lower column 205 · Q9ProfileRows.eval_nonneg for .edge true 11 1
  ⟨[(205, -1)], 0⟩,
  -- 316 root lower column 206 · Q9ProfileRows.eval_nonneg for .edge true 11 2
  ⟨[(206, -1)], 0⟩,
  -- 317 root lower column 224 · Q9ProfileRows.direction_lower for .direction false
  ⟨[(224, -1)], -11⟩,
  -- 318 root lower column 226 · Q9ProfileRows.eval_nonneg for .mix 1 1 1
  ⟨[(226, -1)], 0⟩,
  -- 319 root lower column 227 · Q9ProfileRows.eval_nonneg for .mix 1 1 2
  ⟨[(227, -1)], 0⟩,
  -- 320 root lower column 228 · Q9ProfileRows.eval_nonneg for .mix 1 1 3
  ⟨[(228, -1)], 0⟩,
  -- 321 root lower column 229 · Q9ProfileRows.eval_nonneg for .mix 1 1 4
  ⟨[(229, -1)], 0⟩,
  -- 322 root lower column 231 · Q9ProfileRows.eval_nonneg for .mix 1 2 1
  ⟨[(231, -1)], 0⟩,
  -- 323 root lower column 232 · Q9ProfileRows.eval_nonneg for .mix 1 2 2
  ⟨[(232, -1)], 0⟩,
  -- 324 root lower column 233 · Q9ProfileRows.eval_nonneg for .mix 1 3 1
  ⟨[(233, -1)], 0⟩,
  -- 325 root lower column 234 · Q9ProfileRows.eval_nonneg for .mix 1 4 1
  ⟨[(234, -1)], 0⟩,
  -- 326 root lower column 236 · Q9ProfileRows.eval_nonneg for .mix 2 1 1
  ⟨[(236, -1)], 0⟩,
  -- 327 root lower column 237 · Q9ProfileRows.eval_nonneg for .mix 2 1 2
  ⟨[(237, -1)], 0⟩,
  -- 328 root lower column 238 · Q9ProfileRows.eval_nonneg for .mix 2 1 3
  ⟨[(238, -1)], 0⟩,
  -- 329 root lower column 239 · Q9ProfileRows.eval_nonneg for .mix 2 1 4
  ⟨[(239, -1)], 0⟩,
  -- 330 root lower column 241 · Q9ProfileRows.eval_nonneg for .mix 2 2 1
  ⟨[(241, -1)], 0⟩,
  -- 331 root lower column 242 · Q9ProfileRows.eval_nonneg for .mix 2 2 2
  ⟨[(242, -1)], 0⟩,
  -- 332 root lower column 243 · Q9ProfileRows.eval_nonneg for .mix 2 3 1
  ⟨[(243, -1)], 0⟩,
  -- 333 root lower column 244 · Q9ProfileRows.eval_nonneg for .mix 2 4 1
  ⟨[(244, -1)], 0⟩,
  -- 334 root lower column 246 · Q9ProfileRows.eval_nonneg for .mix 4 1 1
  ⟨[(246, -1)], 0⟩,
  -- 335 root lower column 247 · Q9ProfileRows.eval_nonneg for .mix 4 1 2
  ⟨[(247, -1)], 0⟩,
  -- 336 root lower column 248 · Q9ProfileRows.eval_nonneg for .mix 4 1 3
  ⟨[(248, -1)], 0⟩,
  -- 337 root lower column 249 · Q9ProfileRows.eval_nonneg for .mix 4 1 4
  ⟨[(249, -1)], 0⟩,
  -- 338 root lower column 251 · Q9ProfileRows.eval_nonneg for .mix 4 2 1
  ⟨[(251, -1)], 0⟩,
  -- 339 root lower column 252 · Q9ProfileRows.eval_nonneg for .mix 4 2 2
  ⟨[(252, -1)], 0⟩,
  -- 340 root lower column 253 · Q9ProfileRows.eval_nonneg for .mix 4 3 1
  ⟨[(253, -1)], 0⟩,
  -- 341 root lower column 254 · Q9ProfileRows.eval_nonneg for .mix 4 4 1
  ⟨[(254, -1)], 0⟩,
  -- 342 root lower column 255 · Q9ProfileRows.eval_nonneg for .mix 4 5 1
  ⟨[(255, -1)], 0⟩,
  -- 343 root lower column 256 · Q9ProfileRows.eval_nonneg for .mix 7 1 1
  ⟨[(256, -1)], 0⟩,
  -- 344 root lower column 257 · Q9ProfileRows.eval_nonneg for .mix 7 1 2
  ⟨[(257, -1)], 0⟩,
  -- 345 root lower column 258 · Q9ProfileRows.eval_nonneg for .mix 7 1 3
  ⟨[(258, -1)], 0⟩,
  -- 346 root lower column 259 · Q9ProfileRows.eval_nonneg for .mix 7 1 4
  ⟨[(259, -1)], 0⟩,
  -- 347 root lower column 261 · Q9ProfileRows.eval_nonneg for .mix 7 2 1
  ⟨[(261, -1)], 0⟩,
  -- 348 root lower column 262 · Q9ProfileRows.eval_nonneg for .mix 7 2 2
  ⟨[(262, -1)], 0⟩,
  -- 349 root lower column 263 · Q9ProfileRows.eval_nonneg for .mix 7 3 1
  ⟨[(263, -1)], 0⟩,
  -- 350 root lower column 264 · Q9ProfileRows.eval_nonneg for .mix 7 4 1
  ⟨[(264, -1)], 0⟩,
  -- 351 root lower column 266 · Q9ProfileRows.eval_nonneg for .mix 8 1 1
  ⟨[(266, -1)], 0⟩,
  -- 352 root lower column 267 · Q9ProfileRows.eval_nonneg for .mix 8 1 2
  ⟨[(267, -1)], 0⟩,
  -- 353 root lower column 268 · Q9ProfileRows.eval_nonneg for .mix 8 1 3
  ⟨[(268, -1)], 0⟩,
  -- 354 root lower column 269 · Q9ProfileRows.eval_nonneg for .mix 8 1 4
  ⟨[(269, -1)], 0⟩,
  -- 355 root lower column 271 · Q9ProfileRows.eval_nonneg for .mix 8 2 1
  ⟨[(271, -1)], 0⟩,
  -- 356 root lower column 272 · Q9ProfileRows.eval_nonneg for .mix 8 2 2
  ⟨[(272, -1)], 0⟩,
  -- 357 root lower column 273 · Q9ProfileRows.eval_nonneg for .mix 8 3 1
  ⟨[(273, -1)], 0⟩,
  -- 358 root lower column 274 · Q9ProfileRows.eval_nonneg for .mix 8 4 1
  ⟨[(274, -1)], 0⟩,
  -- 359 root lower column 276 · Q9ProfileRows.eval_nonneg for .mix 11 1 1
  ⟨[(276, -1)], 0⟩,
  -- 360 root lower column 277 · Q9ProfileRows.eval_nonneg for .mix 11 1 2
  ⟨[(277, -1)], 0⟩,
  -- 361 root lower column 278 · Q9ProfileRows.eval_nonneg for .mix 11 1 3
  ⟨[(278, -1)], 0⟩,
  -- 362 root lower column 279 · Q9ProfileRows.eval_nonneg for .mix 11 1 4
  ⟨[(279, -1)], 0⟩,
  -- 363 root lower column 281 · Q9ProfileRows.eval_nonneg for .mix 11 2 1
  ⟨[(281, -1)], 0⟩,
  -- 364 root lower column 282 · Q9ProfileRows.eval_nonneg for .mix 11 2 2
  ⟨[(282, -1)], 0⟩,
  -- 365 root lower column 283 · Q9ProfileRows.eval_nonneg for .mix 11 3 1
  ⟨[(283, -1)], 0⟩,
  -- 366 root lower column 284 · Q9ProfileRows.eval_nonneg for .mix 11 4 1
  ⟨[(284, -1)], 0⟩,
  -- 367 root lower column 286 · Q9ProfileRows.eval_nonneg for .mix 13 1 1
  ⟨[(286, -1)], 0⟩,
  -- 368 root lower column 287 · Q9ProfileRows.eval_nonneg for .mix 13 1 2
  ⟨[(287, -1)], 0⟩,
  -- 369 root lower column 288 · Q9ProfileRows.eval_nonneg for .mix 13 1 3
  ⟨[(288, -1)], 0⟩,
  -- 370 root lower column 289 · Q9ProfileRows.eval_nonneg for .mix 13 1 4
  ⟨[(289, -1)], 0⟩,
  -- 371 root lower column 291 · Q9ProfileRows.eval_nonneg for .mix 13 2 1
  ⟨[(291, -1)], 0⟩,
  -- 372 root lower column 292 · Q9ProfileRows.eval_nonneg for .mix 13 2 2
  ⟨[(292, -1)], 0⟩,
  -- 373 root lower column 293 · Q9ProfileRows.eval_nonneg for .mix 13 3 1
  ⟨[(293, -1)], 0⟩,
  -- 374 root lower column 294 · Q9ProfileRows.eval_nonneg for .mix 13 4 1
  ⟨[(294, -1)], 0⟩,
  -- 375 root lower column 295 · Q9ProfileRows.eval_nonneg for .mix 13 5 1
  ⟨[(295, -1)], 0⟩,
  -- 376 root lower column 296 · Q9ProfileRows.eval_nonneg for .mix 14 1 1
  ⟨[(296, -1)], 0⟩,
  -- 377 root lower column 297 · Q9ProfileRows.eval_nonneg for .mix 14 1 2
  ⟨[(297, -1)], 0⟩,
  -- 378 root lower column 298 · Q9ProfileRows.eval_nonneg for .mix 14 1 3
  ⟨[(298, -1)], 0⟩,
  -- 379 root lower column 299 · Q9ProfileRows.eval_nonneg for .mix 14 1 4
  ⟨[(299, -1)], 0⟩,
  -- 380 root lower column 301 · Q9ProfileRows.eval_nonneg for .mix 14 2 1
  ⟨[(301, -1)], 0⟩,
  -- 381 root lower column 302 · Q9ProfileRows.eval_nonneg for .mix 14 2 2
  ⟨[(302, -1)], 0⟩,
  -- 382 root lower column 303 · Q9ProfileRows.eval_nonneg for .mix 14 3 1
  ⟨[(303, -1)], 0⟩,
  -- 383 root lower column 304 · Q9ProfileRows.eval_nonneg for .mix 14 4 1
  ⟨[(304, -1)], 0⟩,
  -- 384 root lower column 305 · Q9ProfileRows.eval_nonneg for .mix 14 5 1
  ⟨[(305, -1)], 0⟩,
  -- 385 root upper column 5 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 5
  ⟨[(5, 1)], 0⟩,
  -- 386 root upper column 6 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 6
  ⟨[(6, 1)], 0⟩,
  -- 387 root upper column 9 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 9
  ⟨[(9, 1)], 0⟩,
  -- 388 root upper column 10 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 10
  ⟨[(10, 1)], 0⟩,
  -- 389 root upper column 12 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 12
  ⟨[(12, 1)], 0⟩,
  -- 390 root upper column 15 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 15
  ⟨[(15, 1)], 0⟩,
  -- 391 root upper column 16 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 0
  ⟨[(16, 1)], 0⟩,
  -- 392 root upper column 19 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 3
  ⟨[(19, 1)], 0⟩
]

private def node6 : Refutation 314 :=
  (.combination [
    (0, 27170), (1, 59052), (5, 20208), (6, 732), (7, 582), (8, 180),
    (9, 180), (10, 5822), (11, 2396), (12, 2486), (13, 1904), (14, 1524),
    (15, 1524), (16, 12808), (17, 5644), (18, 1724), (19, 1142), (21, 10972),
    (22, 4120), (23, 1724), (24, 1142), (26, 10972), (27, 4120), (28, 2798),
    (29, 2216), (30, 1836), (31, 1836), (32, 12808), (33, 5956), (34, 3918),
    (35, 4500), (38, 2844), (40, 3426), (41, 1836), (42, 1524), (43, 1836),
    (45, 4368), (47, 3426), (49, 312), (50, 312), (52, 3606), (53, 4188),
    (56, 180), (57, 762), (58, 5642), (59, 312), (60, 942), (64, 4700),
    (65, 312), (66, 942), (70, 4700), (71, 312), (72, 180), (73, 762),
    (74, 5642), (79, 6584), (80, 6896), (81, 762), (82, 180), (84, 942),
    (85, 942), (86, 336), (87, 6248), (89, 6584), (90, 762), (91, 180),
    (93, 942), (94, 942), (95, 336), (96, 6248), (98, 6584), (102, 6584),
    (103, 6584), (104, 12024), (105, 7518), (106, 978), (107, 840), (108, 840),
    (109, 978), (111, 216), (112, 1194), (113, 216), (115, 978), (117, 78),
    (118, 978), (120, 78), (121, 1116), (122, 138), (124, 1119), (126, 138),
    (127, 75), (129, 978), (132, 978), (135, 840), (137, 138), (138, 276),
    (140, 1056), (143, 216), (144, 1194), (147, 216), (148, 1194), (151, 78),
    (152, 1056), (154, 78), (155, 1056), (156, 216), (157, 1470), (158, 216),
    (159, 1470), (160, 78), (161, 1056), (162, 65958), (163, 6018), (164, 71316),
    (165, 6792), (166, 6792), (167, 3396), (168, 157878), (169, 15036), (170, 15036),
    (171, 7518), (172, 3258), (173, 120108), (174, 31962), (175, 15456), (176, 40),
    (177, 2904), (178, 7026), (179, 170994), (180, 31026), (181, 15372), (182, 976),
    (183, 173454), (184, 21060), (185, 12024), (186, 4090), (187, 11100), (188, 11100),
    (189, 173064), (190, 20748), (191, 11790), (192, 4402), (193, 10686), (194, 132294),
    (195, 18258), (196, 11376), (197, 1272), (198, 132294), (199, 18258), (200, 11376),
    (201, 1272), (202, 10686), (206, 972), (207, 162), (210, 25704), (211, 4284),
    (227, 4122), (231, 5880), (232, 312), (238, 1178), (240, 6128), (242, 6440),
    (244, 5972), (245, 6060), (246, 6060), (247, 426), (250, 2664), (253, 2664),
    (254, 276), (256, 276), (258, 552), (259, 552), (261, 552), (262, 552),
    (264, 3), (265, 276), (266, 78), (268, 276), (270, 276), (271, 492),
    (272, 492), (279, 2428), (280, 2428), (282, 1524), (283, 1524), (284, 1524),
    (285, 582), (286, 582), (287, 312), (288, 312), (289, 312), (290, 312),
    (291, 1522), (293, 628), (295, 2152), (296, 1210), (300, 354), (301, 354),
    (302, 78), (303, 2466), (305, 2388), (307, 2388), (308, 276), (309, 276),
    (311, 2388), (312, 279), (313, 279), (314, 2391), (315, 2112), (316, 354),
    (317, 354), (318, 78), (319, 276), (320, 276), (322, 2530), (323, 6792),
    (324, 3396), (327, 3396), (331, 15036), (332, 7518), (335, 7518), (339, 61488),
    (340, 46072), (341, 30656), (342, 15280), (343, 30744), (344, 15328), (348, 54804),
    (349, 40408), (350, 26012), (351, 12592), (352, 30882), (353, 16486), (354, 6960),
    (355, 2398), (356, 21060), (357, 13126), (358, 5192), (359, 1348), (360, 10530),
    (361, 2596), (363, 12880), (364, 20748), (365, 13360), (366, 5972), (367, 2986),
    (368, 10374), (369, 2986), (371, 11944), (372, 29040), (373, 18936), (374, 8832),
    (376, 18114), (377, 8010), (378, 7188), (379, 15714), (381, 29040), (382, 18936),
    (383, 8832), (385, 18114), (386, 8010), (387, 7188), (388, 15714), (390, 22788),
    (391, 26910), (392, 16946), (393, 16946), (394, 23002), (395, 22690), (396, 9588),
    (397, 3870)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node6_checked : check (⟨[(254, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 15⟩ :: rows) node6 = true :=
  by decide +kernel

private def node7 : Refutation 314 :=
  (.combination [
    (0, 12593), (5, 4079), (6, 1132), (7, 136), (8, 106), (9, 106),
    (10, 337), (11, 343), (12, 373), (13, 237), (14, 484), (15, 484),
    (16, 946), (17, 958), (18, 131), (20, 5), (21, 462), (22, 474),
    (23, 131), (25, 5), (26, 462), (27, 474), (28, 373), (29, 237),
    (30, 484), (31, 484), (32, 948), (33, 958), (34, 100), (35, 236),
    (37, 12), (38, 237), (39, 6), (41, 105), (42, 107), (43, 105),
    (45, 342), (46, 6), (48, 2), (52, 100), (53, 238), (55, 12),
    (56, 106), (57, 242), (60, 231), (62, 117), (63, 117), (65, 117),
    (66, 231), (68, 117), (69, 117), (71, 117), (72, 106), (73, 242),
    (77, 231), (79, 579), (80, 579), (81, 242), (82, 106), (84, 117),
    (85, 117), (87, 579), (89, 579), (90, 242), (91, 106), (93, 117),
    (94, 117), (96, 579), (98, 579), (100, 231), (102, 579), (103, 581),
    (104, 3146), (105, 2185), (106, 2), (107, 2), (108, 2), (110, 82),
    (111, 80), (112, 180), (113, 178), (115, 180), (116, 178), (118, 180),
    (119, 178), (121, 180), (122, 178), (125, 2), (128, 96), (130, 2),
    (131, 96), (133, 2), (134, 96), (136, 2), (138, 96), (139, 2),
    (141, 96), (142, 2), (145, 96), (146, 2), (149, 96), (150, 2),
    (153, 96), (154, 82), (155, 84), (156, 82), (157, 84), (158, 82),
    (159, 84), (160, 82), (161, 84), (162, 15845), (163, 726), (164, 12831),
    (165, 1222), (166, 1222), (167, 611), (168, 27195), (169, 2590), (170, 2590),
    (171, 1295), (172, 726), (173, 39828), (174, 4379), (175, 3146), (177, 1622),
    (178, 2191), (179, 39834), (180, 4385), (181, 3146), (182, 1366), (183, 39822),
    (184, 4397), (185, 3152), (186, 1364), (187, 1522), (188, 1637), (189, 30288),
    (190, 3489), (191, 2244), (192, 910), (193, 2437), (194, 37000), (195, 3555),
    (196, 2900), (197, 1450), (198, 37000), (199, 3555), (200, 2900), (201, 1450),
    (202, 1983), (215, 54), (217, 9), (221, 54), (223, 9), (224, 569),
    (225, 548), (229, 663), (230, 454), (238, 2191), (239, 2), (240, 825),
    (242, 821), (244, 821), (245, 655), (246, 655), (248, 116), (249, 106),
    (250, 164), (251, 791), (253, 164), (254, 168), (255, 136), (256, 168),
    (257, 242), (260, 463), (277, 202), (278, 202), (279, 366), (280, 366),
    (281, 379), (282, 484), (283, 367), (284, 367), (285, 367), (286, 367),
    (295, 105), (302, 264), (303, 260), (304, 264), (305, 260), (306, 264),
    (307, 260), (310, 264), (311, 260), (314, 164), (315, 164), (318, 168),
    (321, 168), (323, 1222), (324, 611), (327, 611), (331, 2590), (332, 1295),
    (335, 1295), (339, 12584), (340, 9438), (341, 6292), (342, 3146), (343, 10396),
    (344, 7250), (345, 8208), (347, 8214), (348, 4388), (349, 2608), (350, 828),
    (351, 414), (352, 2194), (353, 414), (355, 1647), (356, 4424), (357, 2636),
    (358, 848), (359, 424), (360, 2212), (361, 424), (363, 1615), (364, 3516),
    (365, 2182), (366, 848), (367, 424), (368, 1758), (369, 424), (371, 1615),
    (372, 2900), (373, 1450), (376, 1450), (379, 1965), (380, 1310), (381, 2900),
    (382, 1450), (385, 1450), (388, 1965), (389, 1310), (390, 2347), (391, 2916),
    (392, 2275), (393, 2390), (394, 2800), (395, 2348), (396, 726), (397, 726)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node7_checked : check (⟨[(254, -1)], -1⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 15⟩ :: rows) node7 = true :=
  by decide +kernel

private def node5 : Refutation 314 :=
  .split 254 0 node6 node7

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node5_checked : check (⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 15⟩ :: rows) node5 = true :=
  Bool.and_eq_true_iff.mpr ⟨node6_checked, node7_checked⟩

private def node8 : Refutation 314 :=
  (.combination [
    (0, 18), (4, 2), (5, 1), (103, 2), (104, 1), (161, 9),
    (172, 21), (173, 2), (174, 2), (175, 1), (176, 1), (177, 1),
    (178, 21), (179, 2), (180, 2), (181, 1), (182, 21), (183, 2),
    (184, 2), (185, 1), (188, 21), (189, 2), (190, 2), (191, 1),
    (192, 1), (193, 21), (194, 2), (195, 2), (196, 1), (197, 21),
    (198, 2), (199, 2), (200, 1), (202, 1), (204, 6), (206, 1),
    (208, 6), (210, 1), (218, 6), (219, 1), (224, 1), (228, 1),
    (338, 2), (339, 1), (342, 1), (347, 2), (348, 1), (351, 1),
    (355, 2), (356, 1), (359, 1), (363, 2), (364, 1), (367, 1),
    (371, 2), (372, 1), (375, 1), (380, 2), (381, 1), (384, 1),
    (389, 1), (390, 1), (393, 1)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node8_checked : check (⟨[(255, -1)], -1⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 15⟩ :: rows) node8 = true :=
  by decide +kernel

private def node4 : Refutation 314 :=
  .split 255 0 node5 node8

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node4_checked : check (⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 15⟩ :: rows) node4 = true :=
  Bool.and_eq_true_iff.mpr ⟨node5_checked, node8_checked⟩

private def node9 : Refutation 314 :=
  (.combination [
    (0, 84024), (1, 2784), (3, 5072), (4, 1840), (5, 1044), (10, 1044),
    (12, 2088), (14, 2088), (15, 2088), (18, 1044), (22, 1044), (26, 1044),
    (29, 2088), (30, 2088), (31, 2088), (33, 1044), (36, 506), (39, 538),
    (40, 538), (41, 538), (43, 506), (46, 538), (47, 538), (51, 1044),
    (55, 1044), (58, 506), (60, 538), (61, 538), (63, 538), (66, 1044),
    (67, 1044), (68, 506), (71, 1044), (74, 506), (77, 538), (78, 538),
    (79, 538), (81, 506), (82, 538), (83, 538), (85, 538), (87, 538),
    (88, 538), (90, 506), (91, 538), (92, 538), (93, 538), (95, 538),
    (97, 506), (100, 538), (101, 538), (102, 3332), (103, 1840), (155, 84),
    (160, 15516), (161, 1740), (162, 38292), (163, 5072), (164, 3332), (165, 1144),
    (166, 38292), (167, 5072), (168, 3332), (169, 796), (170, 1740), (171, 38292),
    (172, 5072), (173, 3332), (174, 796), (175, 1302), (176, 1840), (177, 38292),
    (178, 5072), (179, 3332), (180, 796), (181, 36192), (182, 4872), (183, 3132),
    (184, 696), (185, 1302), (186, 1840), (187, 36192), (188, 4872), (189, 3132),
    (190, 696), (191, 664), (192, 32823), (193, 4559), (194, 3332), (195, 322),
    (196, 34902), (197, 4874), (198, 3584), (199, 322), (200, 664), (206, 8952),
    (209, 1492), (214, 8952), (215, 1492), (216, 696), (217, 696), (218, 232),
    (219, 696), (220, 696), (221, 232), (224, 100), (228, 100), (231, 696),
    (233, 1044), (234, 2088), (236, 1044), (238, 1044), (240, 1044), (242, 1044),
    (243, 1266), (244, 1350), (247, 870), (248, 84), (252, 84), (253, 870),
    (256, 84), (260, 84), (266, 84), (267, 84), (268, 84), (269, 538),
    (271, 538), (273, 1076), (274, 1076), (275, 1101), (276, 340), (279, 1550),
    (280, 1550), (281, 1550), (282, 1044), (283, 1550), (284, 1550), (292, 1550),
    (297, 1044), (321, 6464), (322, 4276), (323, 2088), (324, 1044), (325, 3232),
    (326, 1044), (329, 8552), (330, 6016), (331, 3480), (332, 1740), (333, 5320),
    (334, 2784), (335, 2088), (336, 2784), (337, 8552), (338, 6016), (339, 3480),
    (340, 1740), (341, 5320), (342, 2784), (343, 2088), (344, 2784), (346, 8552),
    (347, 6016), (348, 3480), (349, 1740), (350, 5320), (351, 2784), (352, 2088),
    (353, 2784), (354, 8352), (355, 5916), (356, 3480), (357, 1740), (358, 5220),
    (359, 2784), (360, 2088), (361, 2784), (362, 8352), (363, 5916), (364, 3480),
    (365, 1740), (366, 5220), (367, 2784), (368, 2088), (369, 2784), (370, 8708),
    (371, 5698), (372, 2688), (374, 5737), (375, 2727), (376, 2766), (377, 3915),
    (379, 9464), (380, 6202), (381, 2940), (383, 6262), (384, 3000), (385, 3060),
    (386, 4230), (388, 6902), (389, 5826), (390, 6902), (391, 5826), (392, 6802),
    (393, 6802), (394, 1392), (395, 1392)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node9_checked : check (⟨[(245, -1)], -1⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 15⟩ :: rows) node9 = true :=
  by decide +kernel

private def node3 : Refutation 314 :=
  .split 245 0 node4 node9

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node3_checked : check (⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 15⟩ :: rows) node3 = true :=
  Bool.and_eq_true_iff.mpr ⟨node4_checked, node9_checked⟩

private def node10 : Refutation 314 :=
  (.combination [
    (0, 212572), (2, 17798), (3, 6211), (4, 2404), (7, 718), (8, 718),
    (9, 2936), (10, 532), (12, 4808), (13, 6058), (14, 6058), (15, 532),
    (16, 2936), (18, 1250), (19, 1250), (20, 532), (22, 1872), (23, 1250),
    (24, 1250), (25, 2936), (26, 532), (27, 4808), (29, 6058), (30, 6058),
    (32, 2404), (33, 186), (38, 2404), (39, 2404), (41, 2404), (42, 2404),
    (47, 186), (50, 2404), (51, 186), (54, 2404), (56, 186), (59, 2404),
    (60, 2404), (61, 2404), (63, 2404), (68, 186), (70, 2404), (72, 186),
    (73, 182), (74, 718), (75, 1504), (76, 2940), (77, 2940), (78, 718),
    (80, 1686), (83, 1090), (84, 346), (85, 1090), (86, 346), (87, 2222),
    (89, 182), (90, 1504), (91, 1504), (93, 2940), (95, 2940), (96, 182),
    (97, 718), (98, 1504), (99, 2940), (100, 2940), (101, 12674), (102, 7807),
    (111, 588), (116, 588), (120, 588), (131, 588), (146, 588), (156, 42),
    (159, 61443), (160, 6624), (161, 149835), (162, 16202), (163, 12674), (164, 5403),
    (165, 151599), (166, 16202), (167, 14438), (168, 6337), (169, 6624), (170, 151617),
    (171, 17984), (172, 12674), (173, 5057), (174, 7807), (175, 5213), (176, 151617),
    (177, 17984), (178, 12674), (179, 5057), (180, 126774), (181, 15618), (182, 10308),
    (183, 3874), (184, 7807), (185, 5213), (186, 126774), (187, 15618), (188, 10308),
    (189, 3874), (190, 4562), (191, 141141), (192, 19820), (193, 13646), (194, 1153),
    (195, 146517), (196, 15362), (197, 12674), (198, 5665), (199, 4562), (201, 29202),
    (204, 4867), (205, 3528), (208, 588), (209, 29202), (211, 4867), (215, 4740),
    (216, 4740), (217, 1580), (218, 4740), (219, 4740), (220, 1580), (223, 1183),
    (227, 1183), (230, 2404), (231, 4808), (232, 882), (235, 2750), (237, 2750),
    (239, 2750), (241, 2750), (242, 6006), (243, 2016), (249, 1643), (250, 42),
    (253, 42), (254, 2231), (256, 42), (258, 42), (260, 588), (264, 324),
    (265, 324), (267, 42), (269, 2594), (271, 2594), (272, 2062), (273, 2062),
    (274, 1996), (275, 4230), (278, 2404), (279, 4808), (280, 2404), (281, 4808),
    (282, 3304), (283, 3304), (289, 2218), (292, 1504), (294, 2218), (295, 1504),
    (320, 18278), (321, 11007), (322, 3736), (323, 1868), (324, 9883), (325, 2612),
    (326, 1488), (327, 5708), (328, 17966), (329, 9865), (330, 1764), (332, 8983),
    (333, 882), (336, 20354), (337, 12737), (338, 5120), (339, 2560), (340, 10177),
    (341, 2560), (343, 3130), (345, 20354), (346, 12737), (347, 5120), (348, 2560),
    (349, 10177), (350, 2560), (352, 3130), (353, 17988), (354, 11554), (355, 5120),
    (356, 2560), (357, 8994), (358, 2560), (360, 3130), (361, 17988), (362, 11554),
    (363, 5120), (364, 2560), (365, 8994), (366, 2560), (368, 3130), (369, 36326),
    (370, 23833), (371, 11340), (373, 23665), (374, 11172), (375, 11004), (376, 17514),
    (378, 15362), (379, 8353), (380, 1344), (382, 7681), (383, 672), (385, 4032),
    (387, 17203), (388, 19983), (389, 17203), (390, 19983), (391, 18800), (392, 18800),
    (393, 4272), (394, 4272)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node10_checked : check (⟨[(235, -1)], -1⟩ :: ⟨[(224, 1)], 15⟩ :: rows) node10 = true :=
  by decide +kernel

private def node2 : Refutation 314 :=
  .split 235 0 node3 node10

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node2_checked : check (⟨[(224, 1)], 15⟩ :: rows) node2 = true :=
  Bool.and_eq_true_iff.mpr ⟨node3_checked, node10_checked⟩

private def node11 : Refutation 314 :=
  (.combination [
    (0, 6370), (1, 13545), (6, 1925), (7, 1925), (8, 1505), (9, 1505),
    (12, 4550), (13, 4550), (14, 1505), (15, 1505), (17, 3850), (18, 3850),
    (19, 1505), (20, 1505), (22, 3850), (23, 3850), (24, 1505), (25, 1505),
    (28, 4550), (29, 4550), (30, 420), (31, 1120), (33, 1505), (34, 420),
    (36, 420), (37, 700), (38, 700), (40, 1505), (41, 1120), (43, 420),
    (47, 805), (48, 420), (49, 1120), (51, 1505), (52, 420), (53, 1120),
    (54, 1505), (56, 420), (57, 420), (58, 700), (59, 700), (60, 1505),
    (62, 420), (63, 420), (64, 700), (65, 700), (66, 1505), (68, 420),
    (69, 1120), (70, 1505), (75, 3045), (76, 3045), (83, 2345), (85, 2345),
    (92, 2345), (94, 2345), (98, 3045), (99, 3045), (100, 7770), (101, 4935),
    (108, 420), (109, 420), (111, 420), (112, 420), (114, 420), (115, 420),
    (117, 420), (118, 420), (124, 420), (127, 420), (130, 420), (134, 420),
    (137, 420), (141, 420), (145, 420), (149, 420), (158, 38115), (164, 17640),
    (165, 1680), (166, 1680), (167, 840), (169, 100170), (170, 16905), (171, 7770),
    (172, 1190), (173, 2100), (174, 2100), (175, 100170), (176, 16905), (177, 7770),
    (178, 1190), (179, 82530), (180, 15225), (181, 6090), (182, 350), (183, 3255),
    (184, 4095), (185, 100170), (186, 16905), (187, 7770), (188, 1190), (189, 4095),
    (190, 89742), (191, 13545), (192, 8328), (194, 89742), (195, 13545), (196, 8328),
    (198, 4935), (209, 6930), (210, 1155), (211, 11970), (213, 1995), (215, 11970),
    (216, 1995), (217, 5040), (218, 11970), (219, 2835), (220, 2835), (221, 840),
    (222, 840), (224, 2835), (225, 1680), (233, 700), (234, 3745), (235, 700),
    (236, 3745), (237, 700), (238, 3745), (239, 700), (240, 3745), (241, 4563),
    (242, 4563), (263, 186), (264, 186), (265, 186), (266, 186), (275, 1925),
    (276, 1925), (278, 700), (290, 700), (298, 420), (299, 420), (300, 420),
    (301, 420), (302, 420), (303, 420), (306, 420), (307, 420), (327, 1680),
    (328, 840), (331, 840), (335, 23940), (336, 17360), (337, 10780), (338, 5390),
    (339, 11970), (340, 5390), (342, 455), (344, 23940), (345, 17360), (346, 10780),
    (347, 5390), (348, 11970), (349, 5390), (351, 455), (352, 22260), (353, 16520),
    (354, 10780), (355, 5390), (356, 11130), (357, 5390), (359, 455), (360, 23940),
    (361, 17360), (362, 10780), (363, 5390), (364, 11970), (365, 5390), (367, 455),
    (368, 26802), (369, 18474), (370, 10146), (371, 1818), (372, 17820), (373, 9492),
    (374, 8838), (375, 13545), (377, 26802), (378, 18474), (379, 10146), (380, 1818),
    (381, 17820), (382, 9492), (383, 8838), (384, 13545), (386, 9940), (387, 9940),
    (388, 11095), (389, 11935), (390, 13860), (391, 14700)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node11_checked : check (⟨[(224, -1)], -16⟩ :: rows) node11 = true :=
  by decide +kernel

private def certificate : Refutation 314 :=
  .split 224 15 node2 node11

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem checked : check (rows) certificate = true :=
  Bool.and_eq_true_iff.mpr ⟨node2_checked, node11_checked⟩

private theorem no_profile (x : Fin 314 → ℤ) (h : ∀ r ∈ rows, lhs x r ≤ r.rhs) : False :=
  false_of_checked x rows certificate checked h

open D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
open Q9DisconnectedRowCatalogue

def layout : Bool → Finset Q9MonochromaticProfiles.Mask
  | false => {0, 3}
  | true => {5, 6, 9, 10, 12, 15}

private def exposures : List (Bool × Q9MonochromaticProfiles.Mask) := [(false, 0), (false, 3), (true, 5), (true, 6), (true, 9), (true, 10), (true, 12), (true, 15)]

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
  .chosenDegree false 0 false,
  .oppositeDegree false 0 true,
  .edgeTarget false 0 0,
  .edgeTarget false 0 1,
  .edgeTarget false 0 2,
  .edgeTarget false 0 3,
  .chosenDegree false 1 false,
  .oppositeDegree false 1 true,
  .oppositeDegree false 1 false,
  .edgeTarget false 1 2,
  .edgeTarget false 1 3,
  .chosenDegree false 2 false,
  .oppositeDegree false 2 true,
  .oppositeDegree false 2 false,
  .edgeTarget false 2 2,
  .edgeTarget false 2 3,
  .chosenDegree false 3 false,
  .oppositeDegree false 3 true,
  .edgeTarget false 3 0,
  .edgeTarget false 3 1,
  .edgeTarget false 3 2,
  .edgeTarget false 3 3,
  .chosenDegree false 4 true,
  .oppositeDegree false 4 false,
  .edgeSource false 4 2,
  .edgeTarget false 4 3,
  .chosenDegree false 5 true,
  .oppositeDegree false 5 true,
  .oppositeDegree false 5 false,
  .edgeSource false 5 0,
  .edgeSource false 5 1,
  .edgeSource false 5 2,
  .edgeSource false 5 3,
  .chosenDegree false 6 true,
  .oppositeDegree false 6 true,
  .oppositeDegree false 6 false,
  .edgeSource false 6 0,
  .edgeSource false 6 1,
  .edgeSource false 6 2,
  .edgeSource false 6 3,
  .chosenDegree false 7 true,
  .oppositeDegree false 7 false,
  .edgeSource false 7 2,
  .edgeTarget false 7 3,
  .chosenDegree false 8 true,
  .oppositeDegree false 8 false,
  .edgeTarget false 8 2,
  .edgeSource false 8 3,
  .chosenDegree false 9 true,
  .oppositeDegree false 9 false,
  .edgeSource false 9 0,
  .edgeSource false 9 1,
  .edgeSource false 9 2,
  .edgeSource false 9 3,
  .chosenDegree false 10 true,
  .oppositeDegree false 10 false,
  .edgeSource false 10 0,
  .edgeSource false 10 1,
  .edgeSource false 10 2,
  .edgeSource false 10 3,
  .chosenDegree false 11 true,
  .oppositeDegree false 11 false,
  .edgeTarget false 11 2,
  .edgeSource false 11 3,
  .chosenDegree false 12 true,
  .oppositeDegree false 12 true,
  .edgeSource false 12 0,
  .edgeSource false 12 2,
  .edgeSource false 12 3,
  .chosenDegree false 13 false,
  .oppositeDegree false 13 true,
  .oppositeDegree false 13 false,
  .edgeTarget false 13 0,
  .edgeTarget false 13 1,
  .edgeSource false 13 2,
  .edgeTarget false 13 2,
  .edgeSource false 13 3,
  .edgeTarget false 13 3,
  .chosenDegree false 14 false,
  .oppositeDegree false 14 true,
  .oppositeDegree false 14 false,
  .edgeTarget false 14 0,
  .edgeTarget false 14 1,
  .edgeSource false 14 2,
  .edgeTarget false 14 2,
  .edgeSource false 14 3,
  .edgeTarget false 14 3,
  .chosenDegree false 15 true,
  .oppositeDegree false 15 true,
  .edgeSource false 15 1,
  .edgeSource false 15 2,
  .edgeSource false 15 3,
  .chosenSum true true,
  .oppositeSum true true,
  .freeSum true true,
  .edgeSum true 0 true,
  .edgeSum true 1 true,
  .edgeSum true 2 true,
  .edgeSum true 2 false,
  .edgeSum true 3 false,
  .chosenDegree true 0 true,
  .oppositeDegree true 0 false,
  .edgeSource true 0 1,
  .chosenDegree true 1 true,
  .oppositeDegree true 1 false,
  .edgeSource true 1 0,
  .chosenDegree true 2 true,
  .oppositeDegree true 2 false,
  .edgeSource true 2 1,
  .chosenDegree true 3 true,
  .oppositeDegree true 3 false,
  .edgeSource true 3 0,
  .chosenDegree true 4 true,
  .oppositeDegree true 4 true,
  .oppositeDegree true 4 false,
  .edgeSource true 4 2,
  .edgeTarget true 4 2,
  .chosenDegree true 5 true,
  .oppositeDegree true 5 true,
  .edgeTarget true 5 2,
  .chosenDegree true 6 true,
  .oppositeDegree true 6 true,
  .edgeTarget true 6 2,
  .chosenDegree true 7 true,
  .oppositeDegree true 7 true,
  .oppositeDegree true 7 false,
  .edgeTarget true 7 2,
  .chosenDegree true 8 true,
  .oppositeDegree true 8 true,
  .edgeTarget true 8 3,
  .chosenDegree true 9 true,
  .chosenDegree true 9 false,
  .oppositeDegree true 9 true,
  .edgeTarget true 9 3,
  .chosenDegree true 10 true,
  .chosenDegree true 10 false,
  .oppositeDegree true 10 true,
  .edgeTarget true 10 3,
  .chosenDegree true 11 true,
  .chosenDegree true 11 false,
  .oppositeDegree true 11 true,
  .edgeTarget true 11 3,
  .chosenDegree true 12 false,
  .oppositeDegree true 12 true,
  .chosenDegree true 13 false,
  .oppositeDegree true 13 true,
  .chosenDegree true 14 false,
  .oppositeDegree true 14 true,
  .chosenDegree true 15 false,
  .oppositeDegree true 15 true,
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
  .mixedOpposite 14,
  .totalCap 15,
  .exposedJoint true 15,
  .exposureLink true 5 2,
  .exposureLink true 5 0,
  .exposureLink true 5 1,
  .exposureCap true 5,
  .exposureLink true 6 2,
  .exposureLink true 6 1,
  .exposureLink true 6 0,
  .exposureCap true 6,
  .exposureLink true 9 3,
  .exposureLink true 9 1,
  .exposureCap true 9,
  .exposureLink true 10 1,
  .exposureLink true 10 3,
  .exposureCap true 10,
  .exposureLink true 12 2,
  .exposureLink true 12 3,
  .exposureCap true 12,
  .exposureLink true 15 2,
  .exposureLink true 15 3,
  .exposureCap true 15,
  .midpointJoint 0 5 1 0 2,
  .midpointJoint 0 10 2 1 3,
  .midpointJoint 0 12 8 3 2,
  .midpointJoint 3 5 1 1 2,
  .midpointJoint 3 6 2 0 2,
  .midpointJoint 3 9 1 1 3,
  .midpointJoint 3 15 11 3 2,
  .crossOpposite false 0 2,
  .crossOpposite false 3 3,
  .receiver false 1,
  .mixedFiveOpposite false 1,
  .receiver false 2,
  .mixedFiveOpposite false 2,
  .mixedFree false 4,
  .receiver false 4,
  .mixedFree false 7,
  .receiver false 7,
  .mixedFree false 8,
  .receiver false 8,
  .mixedFree false 11,
  .receiver false 11,
  .receiver false 13,
  .receiver false 14,
  .exposedForeign false 0 0,
  .crossOpposite true 5 0,
  .crossOpposite true 5 2,
  .edgeOverlap true 5 3,
  .crossOpposite true 6 1,
  .crossOpposite true 6 2,
  .edgeOverlap true 6 3,
  .edgeOverlap true 9 2,
  .crossOpposite true 9 3,
  .edgeOverlap true 10 2,
  .crossOpposite true 10 3,
  .edgeOverlap true 12 0,
  .edgeOverlap true 12 1,
  .crossOpposite true 12 3,
  .edgeOverlap true 15 0,
  .edgeOverlap true 15 1,
  .mixedFree true 2,
  .mixedFiveOpposite true 4,
  .mixedFree true 7,
  .mixedFiveOpposite true 8,
  .mixedFree true 13,
  .mixedFiveOpposite true 13,
  .mixedFree true 14,
  .mixedFiveOpposite true 14,
  .exposedForeign true 5 0,
  .exposedForeign true 6 0,
  .exposedForeign true 9 0,
  .exposedForeign true 10 0,
  .exposedForeign true 12 0,
  .exposedForeign true 15 0,
  .chosenLowerMixed false 13,
  .chosenLowerMixed false 14,
  .nonneg (.opposite false 12),
  .nonneg (.opposite false 15),
  .nonneg (.free false 5),
  .nonneg (.free false 6),
  .nonneg (.free false 9),
  .nonneg (.free false 10),
  .nonneg (.free false 12),
  .nonneg (.free false 15),
  .nonneg (.edge false 1 1),
  .nonneg (.edge false 2 0),
  .nonneg (.edge false 4 0),
  .nonneg (.edge false 4 1),
  .nonneg (.edge false 4 3),
  .nonneg (.edge false 5 2),
  .nonneg (.edge false 5 3),
  .nonneg (.edge false 6 2),
  .nonneg (.edge false 6 3),
  .nonneg (.edge false 7 3),
  .nonneg (.edge false 9 3),
  .nonneg (.edge false 10 2),
  .nonneg (.edge false 10 3),
  .nonneg (.edge true 0 0),
  .nonneg (.edge true 0 1),
  .nonneg (.edge true 0 2),
  .nonneg (.edge true 0 3),
  .nonneg (.edge true 1 2),
  .nonneg (.edge true 1 3),
  .nonneg (.edge true 2 2),
  .nonneg (.edge true 2 3),
  .nonneg (.edge true 3 0),
  .nonneg (.edge true 3 1),
  .nonneg (.edge true 3 2),
  .nonneg (.edge true 3 3),
  .nonneg (.edge true 4 0),
  .nonneg (.edge true 4 1),
  .nonneg (.edge true 4 3),
  .nonneg (.edge true 7 3),
  .nonneg (.edge true 8 0),
  .nonneg (.edge true 8 1),
  .nonneg (.edge true 8 2),
  .nonneg (.edge true 11 0),
  .nonneg (.edge true 11 1),
  .nonneg (.edge true 11 2),
  .directionLower false,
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
  .nonneg (.mix 4 1 1),
  .nonneg (.mix 4 1 2),
  .nonneg (.mix 4 1 3),
  .nonneg (.mix 4 1 4),
  .nonneg (.mix 4 2 1),
  .nonneg (.mix 4 2 2),
  .nonneg (.mix 4 3 1),
  .nonneg (.mix 4 4 1),
  .nonneg (.mix 4 5 1),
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
  .nonneg (.mix 13 4 1),
  .nonneg (.mix 13 5 1),
  .nonneg (.mix 14 1 1),
  .nonneg (.mix 14 1 2),
  .nonneg (.mix 14 1 3),
  .nonneg (.mix 14 1 4),
  .nonneg (.mix 14 2 1),
  .nonneg (.mix 14 2 2),
  .nonneg (.mix 14 3 1),
  .nonneg (.mix 14 4 1),
  .nonneg (.mix 14 5 1),
  .chosenZero false 5,
  .chosenZero false 6,
  .chosenZero false 9,
  .chosenZero false 10,
  .chosenZero false 12,
  .chosenZero false 15,
  .chosenZero true 0,
  .chosenZero true 3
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

end Q9DisconnectedEightReplay59
