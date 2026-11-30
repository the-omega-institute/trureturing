/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9DisconnectedEightReplay29
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact integer refutation for a disconnected eight-pure representative. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9IntegerProfileReplay
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9DisconnectedRowCatalogue

-- Generated from disconnected-exact.jsonl line 29 by generate.py.
-- Pure false masks [7] and pure true masks [0, 1, 2, 4, 9, 11, 14].
-- Row comments name the source and its explicit colour, mask and axis arguments.
-- Lean checks the annotations against the exact sparse rows and layout.

/-! Verified row and integer certificates for a transverse orbit representative. -/

set_option autoImplicit false

namespace Q9DisconnectedEightReplay29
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
  -- 5 matrix[4] upper · Q9ProfileRows.edge_sum(false, 1) [equality, left ≤ right]
  ⟨[(97, 1), (101, 1), (105, 1), (109, 1), (113, 1), (117, 1), (121, 1), (125, 1), (129, 1), (133, 1), (137, 1), (141, 1), (145, 1), (149, 1), (153, 1), (157, 1), (224, -1)], 0⟩,
  -- 6 matrix[5] lower · Q9ProfileRows.edge_sum(false, 2) [equality, right ≤ left]
  ⟨[(98, -1), (102, -1), (106, -1), (110, -1), (114, -1), (118, -1), (122, -1), (126, -1), (130, -1), (134, -1), (138, -1), (142, -1), (146, -1), (150, -1), (154, -1), (158, -1), (224, 1)], 0⟩,
  -- 7 matrix[6] lower · Q9ProfileRows.edge_sum(false, 3) [equality, right ≤ left]
  ⟨[(99, -1), (103, -1), (107, -1), (111, -1), (115, -1), (119, -1), (123, -1), (127, -1), (131, -1), (135, -1), (139, -1), (143, -1), (147, -1), (151, -1), (155, -1), (159, -1), (224, 1)], 0⟩,
  -- 8 matrix[7] upper · Q9ProfileRows.chosen_degree(false, 0) [equality, left ≤ right]
  ⟨[(0, 3), (64, -1), (96, -1), (97, -1), (98, -1), (99, -1)], 0⟩,
  -- 9 matrix[8] lower · Q9ProfileRows.opposite_degree(false, 0) [equality, right ≤ left]
  ⟨[(32, -3), (64, 1), (100, 1), (105, 1), (114, 1), (131, 1)], 0⟩,
  -- 10 matrix[10] upper · Q9ProfileRows.edge_target(false, 0, 0)
  ⟨[(33, -1), (96, 1)], 0⟩,
  -- 11 matrix[13] upper · Q9ProfileRows.edge_source(false, 0, 1)
  ⟨[(0, -1), (97, 1)], 0⟩,
  -- 12 matrix[17] upper · Q9ProfileRows.edge_source(false, 0, 2)
  ⟨[(0, -1), (98, 1)], 0⟩,
  -- 13 matrix[18] upper · Q9ProfileRows.edge_target(false, 0, 2)
  ⟨[(36, -1), (98, 1)], 0⟩,
  -- 14 matrix[21] upper · Q9ProfileRows.edge_source(false, 0, 3)
  ⟨[(0, -1), (99, 1)], 0⟩,
  -- 15 matrix[28] upper · Q9ProfileRows.edge_target(false, 1, 0)
  ⟨[(32, -1), (100, 1)], 0⟩,
  -- 16 matrix[31] upper · Q9ProfileRows.edge_source(false, 1, 1)
  ⟨[(1, -1), (101, 1)], 0⟩,
  -- 17 matrix[35] upper · Q9ProfileRows.edge_source(false, 1, 2)
  ⟨[(1, -1), (102, 1)], 0⟩,
  -- 18 matrix[40] upper · Q9ProfileRows.edge_target(false, 1, 3)
  ⟨[(41, -1), (103, 1)], 0⟩,
  -- 19 matrix[43] lower · Q9ProfileRows.chosen_degree(false, 2) [equality, right ≤ left]
  ⟨[(2, -3), (66, 1), (104, 1), (105, 1), (106, 1), (107, 1)], 0⟩,
  -- 20 matrix[44] lower · Q9ProfileRows.opposite_degree(false, 2) [equality, right ≤ left]
  ⟨[(34, -3), (66, 1), (97, 1), (108, 1), (122, 1), (139, 1)], 0⟩,
  -- 21 matrix[44] upper · Q9ProfileRows.opposite_degree(false, 2) [equality, left ≤ right]
  ⟨[(34, 3), (66, -1), (97, -1), (108, -1), (122, -1), (139, -1)], 0⟩,
  -- 22 matrix[45] upper · Q9ProfileRows.edge_source(false, 2, 0)
  ⟨[(2, -1), (104, 1)], 0⟩,
  -- 23 matrix[50] upper · Q9ProfileRows.edge_target(false, 2, 1)
  ⟨[(32, -1), (105, 1)], 0⟩,
  -- 24 matrix[53] upper · Q9ProfileRows.edge_source(false, 2, 2)
  ⟨[(2, -1), (106, 1)], 0⟩,
  -- 25 matrix[57] upper · Q9ProfileRows.edge_source(false, 2, 3)
  ⟨[(2, -1), (107, 1)], 0⟩,
  -- 26 matrix[61] lower · Q9ProfileRows.chosen_degree(false, 3) [equality, right ≤ left]
  ⟨[(3, -3), (67, 1), (108, 1), (109, 1), (110, 1), (111, 1)], 0⟩,
  -- 27 matrix[62] upper · Q9ProfileRows.opposite_degree(false, 3) [equality, left ≤ right]
  ⟨[(35, 3), (67, -1), (101, -1), (104, -1), (126, -1), (143, -1)], 0⟩,
  -- 28 matrix[64] upper · Q9ProfileRows.edge_target(false, 3, 0)
  ⟨[(34, -1), (108, 1)], 0⟩,
  -- 29 matrix[76] upper · Q9ProfileRows.edge_target(false, 3, 3)
  ⟨[(43, -1), (111, 1)], 0⟩,
  -- 30 matrix[79] lower · Q9ProfileRows.chosen_degree(false, 4) [equality, right ≤ left]
  ⟨[(4, -3), (68, 1), (112, 1), (113, 1), (114, 1), (115, 1)], 0⟩,
  -- 31 matrix[79] upper · Q9ProfileRows.chosen_degree(false, 4) [equality, left ≤ right]
  ⟨[(4, 3), (68, -1), (112, -1), (113, -1), (114, -1), (115, -1)], 0⟩,
  -- 32 matrix[80] lower · Q9ProfileRows.opposite_degree(false, 4) [equality, right ≤ left]
  ⟨[(36, -3), (68, 1), (98, 1), (116, 1), (121, 1), (147, 1)], 0⟩,
  -- 33 matrix[80] upper · Q9ProfileRows.opposite_degree(false, 4) [equality, left ≤ right]
  ⟨[(36, 3), (68, -1), (98, -1), (116, -1), (121, -1), (147, -1)], 0⟩,
  -- 34 matrix[81] upper · Q9ProfileRows.edge_source(false, 4, 0)
  ⟨[(4, -1), (112, 1)], 0⟩,
  -- 35 matrix[85] upper · Q9ProfileRows.edge_source(false, 4, 1)
  ⟨[(4, -1), (113, 1)], 0⟩,
  -- 36 matrix[90] upper · Q9ProfileRows.edge_target(false, 4, 2)
  ⟨[(32, -1), (114, 1)], 0⟩,
  -- 37 matrix[93] upper · Q9ProfileRows.edge_source(false, 4, 3)
  ⟨[(4, -1), (115, 1)], 0⟩,
  -- 38 matrix[97] upper · Q9ProfileRows.chosen_degree(false, 5) [equality, left ≤ right]
  ⟨[(5, 3), (69, -1), (116, -1), (117, -1), (118, -1), (119, -1)], 0⟩,
  -- 39 matrix[98] lower · Q9ProfileRows.opposite_degree(false, 5) [equality, right ≤ left]
  ⟨[(37, -3), (69, 1), (102, 1), (112, 1), (125, 1), (151, 1)], 0⟩,
  -- 40 matrix[100] upper · Q9ProfileRows.edge_target(false, 5, 0)
  ⟨[(36, -1), (116, 1)], 0⟩,
  -- 41 matrix[108] upper · Q9ProfileRows.edge_target(false, 5, 2)
  ⟨[(33, -1), (118, 1)], 0⟩,
  -- 42 matrix[111] upper · Q9ProfileRows.edge_source(false, 5, 3)
  ⟨[(5, -1), (119, 1)], 0⟩,
  -- 43 matrix[112] upper · Q9ProfileRows.edge_target(false, 5, 3)
  ⟨[(45, -1), (119, 1)], 0⟩,
  -- 44 matrix[115] lower · Q9ProfileRows.chosen_degree(false, 6) [equality, right ≤ left]
  ⟨[(6, -3), (70, 1), (120, 1), (121, 1), (122, 1), (123, 1)], 0⟩,
  -- 45 matrix[115] upper · Q9ProfileRows.chosen_degree(false, 6) [equality, left ≤ right]
  ⟨[(6, 3), (70, -1), (120, -1), (121, -1), (122, -1), (123, -1)], 0⟩,
  -- 46 matrix[116] upper · Q9ProfileRows.opposite_degree(false, 6) [equality, left ≤ right]
  ⟨[(38, 3), (70, -1), (106, -1), (113, -1), (124, -1), (155, -1)], 0⟩,
  -- 47 matrix[122] upper · Q9ProfileRows.edge_target(false, 6, 1)
  ⟨[(36, -1), (121, 1)], 0⟩,
  -- 48 matrix[126] upper · Q9ProfileRows.edge_target(false, 6, 2)
  ⟨[(34, -1), (122, 1)], 0⟩,
  -- 49 matrix[130] upper · Q9ProfileRows.edge_target(false, 6, 3)
  ⟨[(46, -1), (123, 1)], 0⟩,
  -- 50 matrix[133] upper · Q9ProfileRows.chosen_degree(false, 7) [equality, left ≤ right]
  ⟨[(7, 3), (71, -1), (124, -1), (125, -1), (126, -1), (127, -1)], 0⟩,
  -- 51 matrix[134] lower · Q9ProfileRows.opposite_degree(false, 7) [equality, right ≤ left]
  ⟨[(39, -3), (71, 1), (110, 1), (117, 1), (120, 1), (159, 1)], 0⟩,
  -- 52 matrix[136] upper · Q9ProfileRows.edge_target(false, 7, 0)
  ⟨[(38, -1), (124, 1)], 0⟩,
  -- 53 matrix[140] upper · Q9ProfileRows.edge_target(false, 7, 1)
  ⟨[(37, -1), (125, 1)], 0⟩,
  -- 54 matrix[144] upper · Q9ProfileRows.edge_target(false, 7, 2)
  ⟨[(35, -1), (126, 1)], 0⟩,
  -- 55 matrix[148] upper · Q9ProfileRows.edge_target(false, 7, 3)
  ⟨[(47, -1), (127, 1)], 0⟩,
  -- 56 matrix[151] upper · Q9ProfileRows.chosen_degree(false, 8) [equality, left ≤ right]
  ⟨[(8, 3), (72, -1), (128, -1), (129, -1), (130, -1), (131, -1)], 0⟩,
  -- 57 matrix[152] upper · Q9ProfileRows.opposite_degree(false, 8) [equality, left ≤ right]
  ⟨[(40, 3), (72, -1), (99, -1), (132, -1), (137, -1), (146, -1)], 0⟩,
  -- 58 matrix[154] upper · Q9ProfileRows.edge_target(false, 8, 0)
  ⟨[(41, -1), (128, 1)], 0⟩,
  -- 59 matrix[158] upper · Q9ProfileRows.edge_target(false, 8, 1)
  ⟨[(42, -1), (129, 1)], 0⟩,
  -- 60 matrix[161] upper · Q9ProfileRows.edge_source(false, 8, 2)
  ⟨[(8, -1), (130, 1)], 0⟩,
  -- 61 matrix[162] upper · Q9ProfileRows.edge_target(false, 8, 2)
  ⟨[(44, -1), (130, 1)], 0⟩,
  -- 62 matrix[166] upper · Q9ProfileRows.edge_target(false, 8, 3)
  ⟨[(32, -1), (131, 1)], 0⟩,
  -- 63 matrix[169] lower · Q9ProfileRows.chosen_degree(false, 9) [equality, right ≤ left]
  ⟨[(9, -3), (73, 1), (132, 1), (133, 1), (134, 1), (135, 1)], 0⟩,
  -- 64 matrix[169] upper · Q9ProfileRows.chosen_degree(false, 9) [equality, left ≤ right]
  ⟨[(9, 3), (73, -1), (132, -1), (133, -1), (134, -1), (135, -1)], 0⟩,
  -- 65 matrix[171] upper · Q9ProfileRows.edge_source(false, 9, 0)
  ⟨[(9, -1), (132, 1)], 0⟩,
  -- 66 matrix[175] upper · Q9ProfileRows.edge_source(false, 9, 1)
  ⟨[(9, -1), (133, 1)], 0⟩,
  -- 67 matrix[179] upper · Q9ProfileRows.edge_source(false, 9, 2)
  ⟨[(9, -1), (134, 1)], 0⟩,
  -- 68 matrix[184] upper · Q9ProfileRows.edge_target(false, 9, 3)
  ⟨[(33, -1), (135, 1)], 0⟩,
  -- 69 matrix[187] lower · Q9ProfileRows.chosen_degree(false, 10) [equality, right ≤ left]
  ⟨[(10, -3), (74, 1), (136, 1), (137, 1), (138, 1), (139, 1)], 0⟩,
  -- 70 matrix[187] upper · Q9ProfileRows.chosen_degree(false, 10) [equality, left ≤ right]
  ⟨[(10, 3), (74, -1), (136, -1), (137, -1), (138, -1), (139, -1)], 0⟩,
  -- 71 matrix[188] lower · Q9ProfileRows.opposite_degree(false, 10) [equality, right ≤ left]
  ⟨[(42, -3), (74, 1), (107, 1), (129, 1), (140, 1), (154, 1)], 0⟩,
  -- 72 matrix[188] upper · Q9ProfileRows.opposite_degree(false, 10) [equality, left ≤ right]
  ⟨[(42, 3), (74, -1), (107, -1), (129, -1), (140, -1), (154, -1)], 0⟩,
  -- 73 matrix[190] upper · Q9ProfileRows.edge_target(false, 10, 0)
  ⟨[(43, -1), (136, 1)], 0⟩,
  -- 74 matrix[193] upper · Q9ProfileRows.edge_source(false, 10, 1)
  ⟨[(10, -1), (137, 1)], 0⟩,
  -- 75 matrix[197] upper · Q9ProfileRows.edge_source(false, 10, 2)
  ⟨[(10, -1), (138, 1)], 0⟩,
  -- 76 matrix[198] upper · Q9ProfileRows.edge_target(false, 10, 2)
  ⟨[(46, -1), (138, 1)], 0⟩,
  -- 77 matrix[202] upper · Q9ProfileRows.edge_target(false, 10, 3)
  ⟨[(34, -1), (139, 1)], 0⟩,
  -- 78 matrix[205] lower · Q9ProfileRows.chosen_degree(false, 11) [equality, right ≤ left]
  ⟨[(11, -3), (75, 1), (140, 1), (141, 1), (142, 1), (143, 1)], 0⟩,
  -- 79 matrix[206] lower · Q9ProfileRows.opposite_degree(false, 11) [equality, right ≤ left]
  ⟨[(43, -3), (75, 1), (111, 1), (133, 1), (136, 1), (158, 1)], 0⟩,
  -- 80 matrix[206] upper · Q9ProfileRows.opposite_degree(false, 11) [equality, left ≤ right]
  ⟨[(43, 3), (75, -1), (111, -1), (133, -1), (136, -1), (158, -1)], 0⟩,
  -- 81 matrix[207] upper · Q9ProfileRows.edge_source(false, 11, 0)
  ⟨[(11, -1), (140, 1)], 0⟩,
  -- 82 matrix[215] upper · Q9ProfileRows.edge_source(false, 11, 2)
  ⟨[(11, -1), (142, 1)], 0⟩,
  -- 83 matrix[219] upper · Q9ProfileRows.edge_source(false, 11, 3)
  ⟨[(11, -1), (143, 1)], 0⟩,
  -- 84 matrix[223] lower · Q9ProfileRows.chosen_degree(false, 12) [equality, right ≤ left]
  ⟨[(12, -3), (76, 1), (144, 1), (145, 1), (146, 1), (147, 1)], 0⟩,
  -- 85 matrix[224] upper · Q9ProfileRows.opposite_degree(false, 12) [equality, left ≤ right]
  ⟨[(44, 3), (76, -1), (115, -1), (130, -1), (148, -1), (153, -1)], 0⟩,
  -- 86 matrix[225] upper · Q9ProfileRows.edge_source(false, 12, 0)
  ⟨[(12, -1), (144, 1)], 0⟩,
  -- 87 matrix[233] upper · Q9ProfileRows.edge_source(false, 12, 2)
  ⟨[(12, -1), (146, 1)], 0⟩,
  -- 88 matrix[241] lower · Q9ProfileRows.chosen_degree(false, 13) [equality, right ≤ left]
  ⟨[(13, -3), (77, 1), (148, 1), (149, 1), (150, 1), (151, 1)], 0⟩,
  -- 89 matrix[241] upper · Q9ProfileRows.chosen_degree(false, 13) [equality, left ≤ right]
  ⟨[(13, 3), (77, -1), (148, -1), (149, -1), (150, -1), (151, -1)], 0⟩,
  -- 90 matrix[242] lower · Q9ProfileRows.opposite_degree(false, 13) [equality, right ≤ left]
  ⟨[(45, -3), (77, 1), (119, 1), (134, 1), (144, 1), (157, 1)], 0⟩,
  -- 91 matrix[242] upper · Q9ProfileRows.opposite_degree(false, 13) [equality, left ≤ right]
  ⟨[(45, 3), (77, -1), (119, -1), (134, -1), (144, -1), (157, -1)], 0⟩,
  -- 92 matrix[243] upper · Q9ProfileRows.edge_source(false, 13, 0)
  ⟨[(13, -1), (148, 1)], 0⟩,
  -- 93 matrix[244] upper · Q9ProfileRows.edge_target(false, 13, 0)
  ⟨[(44, -1), (148, 1)], 0⟩,
  -- 94 matrix[252] upper · Q9ProfileRows.edge_target(false, 13, 2)
  ⟨[(41, -1), (150, 1)], 0⟩,
  -- 95 matrix[255] upper · Q9ProfileRows.edge_source(false, 13, 3)
  ⟨[(13, -1), (151, 1)], 0⟩,
  -- 96 matrix[259] lower · Q9ProfileRows.chosen_degree(false, 14) [equality, right ≤ left]
  ⟨[(14, -3), (78, 1), (152, 1), (153, 1), (154, 1), (155, 1)], 0⟩,
  -- 97 matrix[260] upper · Q9ProfileRows.opposite_degree(false, 14) [equality, left ≤ right]
  ⟨[(46, 3), (78, -1), (123, -1), (138, -1), (145, -1), (156, -1)], 0⟩,
  -- 98 matrix[261] upper · Q9ProfileRows.edge_source(false, 14, 0)
  ⟨[(14, -1), (152, 1)], 0⟩,
  -- 99 matrix[265] upper · Q9ProfileRows.edge_source(false, 14, 1)
  ⟨[(14, -1), (153, 1)], 0⟩,
  -- 100 matrix[269] upper · Q9ProfileRows.edge_source(false, 14, 2)
  ⟨[(14, -1), (154, 1)], 0⟩,
  -- 101 matrix[273] upper · Q9ProfileRows.edge_source(false, 14, 3)
  ⟨[(14, -1), (155, 1)], 0⟩,
  -- 102 matrix[277] lower · Q9ProfileRows.chosen_degree(false, 15) [equality, right ≤ left]
  ⟨[(15, -3), (79, 1), (156, 1), (157, 1), (158, 1), (159, 1)], 0⟩,
  -- 103 matrix[277] upper · Q9ProfileRows.chosen_degree(false, 15) [equality, left ≤ right]
  ⟨[(15, 3), (79, -1), (156, -1), (157, -1), (158, -1), (159, -1)], 0⟩,
  -- 104 matrix[278] lower · Q9ProfileRows.opposite_degree(false, 15) [equality, right ≤ left]
  ⟨[(47, -3), (79, 1), (127, 1), (142, 1), (149, 1), (152, 1)], 0⟩,
  -- 105 matrix[278] upper · Q9ProfileRows.opposite_degree(false, 15) [equality, left ≤ right]
  ⟨[(47, 3), (79, -1), (127, -1), (142, -1), (149, -1), (152, -1)], 0⟩,
  -- 106 matrix[280] upper · Q9ProfileRows.edge_target(false, 15, 0)
  ⟨[(46, -1), (156, 1)], 0⟩,
  -- 107 matrix[284] upper · Q9ProfileRows.edge_target(false, 15, 1)
  ⟨[(45, -1), (157, 1)], 0⟩,
  -- 108 matrix[288] upper · Q9ProfileRows.edge_target(false, 15, 2)
  ⟨[(43, -1), (158, 1)], 0⟩,
  -- 109 matrix[295] lower · Q9ProfileRows.chosen_sum(true) [equality, right ≤ left]
  ⟨[(16, -1), (17, -1), (18, -1), (19, -1), (20, -1), (21, -1), (22, -1), (23, -1), (24, -1), (25, -1), (26, -1), (27, -1), (28, -1), (29, -1), (30, -1), (31, -1), (225, 3)], 0⟩,
  -- 110 matrix[296] lower · Q9ProfileRows.opposite_sum(true) [equality, right ≤ left]
  ⟨[(48, -1), (49, -1), (50, -1), (51, -1), (52, -1), (53, -1), (54, -1), (55, -1), (56, -1), (57, -1), (58, -1), (59, -1), (60, -1), (61, -1), (62, -1), (63, -1), (225, 3)], 0⟩,
  -- 111 matrix[297] lower · Q9ProfileRows.free_sum(true) [equality, right ≤ left]
  ⟨[(80, -1), (81, -1), (82, -1), (83, -1), (84, -1), (85, -1), (86, -1), (87, -1), (88, -1), (89, -1), (90, -1), (91, -1), (92, -1), (93, -1), (94, -1), (95, -1), (225, 5)], 0⟩,
  -- 112 matrix[300] upper · Q9ProfileRows.edge_sum(true, 2) [equality, left ≤ right]
  ⟨[(162, 1), (166, 1), (170, 1), (174, 1), (178, 1), (182, 1), (186, 1), (190, 1), (194, 1), (198, 1), (202, 1), (206, 1), (210, 1), (214, 1), (218, 1), (222, 1), (225, -1)], 0⟩,
  -- 113 matrix[302] upper · Q9ProfileRows.chosen_degree(true, 0) [equality, left ≤ right]
  ⟨[(16, 3), (80, -1), (160, -1), (161, -1), (162, -1), (163, -1)], 0⟩,
  -- 114 matrix[303] lower · Q9ProfileRows.opposite_degree(true, 0) [equality, right ≤ left]
  ⟨[(48, -3), (80, 1), (164, 1), (169, 1), (178, 1), (195, 1)], 0⟩,
  -- 115 matrix[309] upper · Q9ProfileRows.edge_target(true, 0, 1)
  ⟨[(50, -1), (161, 1)], 0⟩,
  -- 116 matrix[317] upper · Q9ProfileRows.edge_target(true, 0, 3)
  ⟨[(56, -1), (163, 1)], 0⟩,
  -- 117 matrix[320] upper · Q9ProfileRows.chosen_degree(true, 1) [equality, left ≤ right]
  ⟨[(17, 3), (81, -1), (164, -1), (165, -1), (166, -1), (167, -1)], 0⟩,
  -- 118 matrix[321] lower · Q9ProfileRows.opposite_degree(true, 1) [equality, right ≤ left]
  ⟨[(49, -3), (81, 1), (160, 1), (173, 1), (182, 1), (199, 1)], 0⟩,
  -- 119 matrix[327] upper · Q9ProfileRows.edge_target(true, 1, 1)
  ⟨[(51, -1), (165, 1)], 0⟩,
  -- 120 matrix[331] upper · Q9ProfileRows.edge_target(true, 1, 2)
  ⟨[(53, -1), (166, 1)], 0⟩,
  -- 121 matrix[338] upper · Q9ProfileRows.chosen_degree(true, 2) [equality, left ≤ right]
  ⟨[(18, 3), (82, -1), (168, -1), (169, -1), (170, -1), (171, -1)], 0⟩,
  -- 122 matrix[339] lower · Q9ProfileRows.opposite_degree(true, 2) [equality, right ≤ left]
  ⟨[(50, -3), (82, 1), (161, 1), (172, 1), (186, 1), (203, 1)], 0⟩,
  -- 123 matrix[356] upper · Q9ProfileRows.chosen_degree(true, 3) [equality, left ≤ right]
  ⟨[(19, 3), (83, -1), (172, -1), (173, -1), (174, -1), (175, -1)], 0⟩,
  -- 124 matrix[357] lower · Q9ProfileRows.opposite_degree(true, 3) [equality, right ≤ left]
  ⟨[(51, -3), (83, 1), (165, 1), (168, 1), (190, 1), (207, 1)], 0⟩,
  -- 125 matrix[366] upper · Q9ProfileRows.edge_source(true, 3, 2)
  ⟨[(19, -1), (174, 1)], 0⟩,
  -- 126 matrix[367] upper · Q9ProfileRows.edge_target(true, 3, 2)
  ⟨[(55, -1), (174, 1)], 0⟩,
  -- 127 matrix[374] lower · Q9ProfileRows.chosen_degree(true, 4) [equality, right ≤ left]
  ⟨[(20, -3), (84, 1), (176, 1), (177, 1), (178, 1), (179, 1)], 0⟩,
  -- 128 matrix[377] upper · Q9ProfileRows.edge_target(true, 4, 0)
  ⟨[(53, -1), (176, 1)], 0⟩,
  -- 129 matrix[381] upper · Q9ProfileRows.edge_target(true, 4, 1)
  ⟨[(54, -1), (177, 1)], 0⟩,
  -- 130 matrix[389] upper · Q9ProfileRows.edge_target(true, 4, 3)
  ⟨[(60, -1), (179, 1)], 0⟩,
  -- 131 matrix[392] lower · Q9ProfileRows.chosen_degree(true, 5) [equality, right ≤ left]
  ⟨[(21, -3), (85, 1), (180, 1), (181, 1), (182, 1), (183, 1)], 0⟩,
  -- 132 matrix[393] upper · Q9ProfileRows.opposite_degree(true, 5) [equality, left ≤ right]
  ⟨[(53, 3), (85, -1), (166, -1), (176, -1), (189, -1), (215, -1)], 0⟩,
  -- 133 matrix[410] lower · Q9ProfileRows.chosen_degree(true, 6) [equality, right ≤ left]
  ⟨[(22, -3), (86, 1), (184, 1), (185, 1), (186, 1), (187, 1)], 0⟩,
  -- 134 matrix[411] upper · Q9ProfileRows.opposite_degree(true, 6) [equality, left ≤ right]
  ⟨[(54, 3), (86, -1), (170, -1), (177, -1), (188, -1), (219, -1)], 0⟩,
  -- 135 matrix[413] upper · Q9ProfileRows.edge_target(true, 6, 0)
  ⟨[(55, -1), (184, 1)], 0⟩,
  -- 136 matrix[428] lower · Q9ProfileRows.chosen_degree(true, 7) [equality, right ≤ left]
  ⟨[(23, -3), (87, 1), (188, 1), (189, 1), (190, 1), (191, 1)], 0⟩,
  -- 137 matrix[429] upper · Q9ProfileRows.opposite_degree(true, 7) [equality, left ≤ right]
  ⟨[(55, 3), (87, -1), (174, -1), (181, -1), (184, -1), (223, -1)], 0⟩,
  -- 138 matrix[434] upper · Q9ProfileRows.edge_source(true, 7, 1)
  ⟨[(23, -1), (189, 1)], 0⟩,
  -- 139 matrix[442] upper · Q9ProfileRows.edge_source(true, 7, 3)
  ⟨[(23, -1), (191, 1)], 0⟩,
  -- 140 matrix[446] upper · Q9ProfileRows.chosen_degree(true, 8) [equality, left ≤ right]
  ⟨[(24, 3), (88, -1), (192, -1), (193, -1), (194, -1), (195, -1)], 0⟩,
  -- 141 matrix[447] lower · Q9ProfileRows.opposite_degree(true, 8) [equality, right ≤ left]
  ⟨[(56, -3), (88, 1), (163, 1), (196, 1), (201, 1), (210, 1)], 0⟩,
  -- 142 matrix[464] upper · Q9ProfileRows.chosen_degree(true, 9) [equality, left ≤ right]
  ⟨[(25, 3), (89, -1), (196, -1), (197, -1), (198, -1), (199, -1)], 0⟩,
  -- 143 matrix[465] lower · Q9ProfileRows.opposite_degree(true, 9) [equality, right ≤ left]
  ⟨[(57, -3), (89, 1), (167, 1), (192, 1), (205, 1), (214, 1)], 0⟩,
  -- 144 matrix[475] upper · Q9ProfileRows.edge_target(true, 9, 2)
  ⟨[(61, -1), (198, 1)], 0⟩,
  -- 145 matrix[482] upper · Q9ProfileRows.chosen_degree(true, 10) [equality, left ≤ right]
  ⟨[(26, 3), (90, -1), (200, -1), (201, -1), (202, -1), (203, -1)], 0⟩,
  -- 146 matrix[483] lower · Q9ProfileRows.opposite_degree(true, 10) [equality, right ≤ left]
  ⟨[(58, -3), (90, 1), (171, 1), (193, 1), (204, 1), (218, 1)], 0⟩,
  -- 147 matrix[500] upper · Q9ProfileRows.chosen_degree(true, 11) [equality, left ≤ right]
  ⟨[(27, 3), (91, -1), (204, -1), (205, -1), (206, -1), (207, -1)], 0⟩,
  -- 148 matrix[501] lower · Q9ProfileRows.opposite_degree(true, 11) [equality, right ≤ left]
  ⟨[(59, -3), (91, 1), (175, 1), (197, 1), (200, 1), (222, 1)], 0⟩,
  -- 149 matrix[511] upper · Q9ProfileRows.edge_target(true, 11, 2)
  ⟨[(63, -1), (206, 1)], 0⟩,
  -- 150 matrix[518] lower · Q9ProfileRows.chosen_degree(true, 12) [equality, right ≤ left]
  ⟨[(28, -3), (92, 1), (208, 1), (209, 1), (210, 1), (211, 1)], 0⟩,
  -- 151 matrix[519] upper · Q9ProfileRows.opposite_degree(true, 12) [equality, left ≤ right]
  ⟨[(60, 3), (92, -1), (179, -1), (194, -1), (212, -1), (217, -1)], 0⟩,
  -- 152 matrix[520] upper · Q9ProfileRows.edge_source(true, 12, 0)
  ⟨[(28, -1), (208, 1)], 0⟩,
  -- 153 matrix[536] lower · Q9ProfileRows.chosen_degree(true, 13) [equality, right ≤ left]
  ⟨[(29, -3), (93, 1), (212, 1), (213, 1), (214, 1), (215, 1)], 0⟩,
  -- 154 matrix[537] upper · Q9ProfileRows.opposite_degree(true, 13) [equality, left ≤ right]
  ⟨[(61, 3), (93, -1), (183, -1), (198, -1), (208, -1), (221, -1)], 0⟩,
  -- 155 matrix[554] lower · Q9ProfileRows.chosen_degree(true, 14) [equality, right ≤ left]
  ⟨[(30, -3), (94, 1), (216, 1), (217, 1), (218, 1), (219, 1)], 0⟩,
  -- 156 matrix[555] upper · Q9ProfileRows.opposite_degree(true, 14) [equality, left ≤ right]
  ⟨[(62, 3), (94, -1), (187, -1), (202, -1), (209, -1), (220, -1)], 0⟩,
  -- 157 matrix[557] upper · Q9ProfileRows.edge_target(true, 14, 0)
  ⟨[(63, -1), (216, 1)], 0⟩,
  -- 158 matrix[572] lower · Q9ProfileRows.chosen_degree(true, 15) [equality, right ≤ left]
  ⟨[(31, -3), (95, 1), (220, 1), (221, 1), (222, 1), (223, 1)], 0⟩,
  -- 159 matrix[573] upper · Q9ProfileRows.opposite_degree(true, 15) [equality, left ≤ right]
  ⟨[(63, 3), (95, -1), (191, -1), (206, -1), (213, -1), (216, -1)], 0⟩,
  -- 160 matrix[590] lower · Q9ProfileRows.direction_sum() [equality, right ≤ left]
  ⟨[(224, -1), (225, -1)], -43⟩,
  -- 161 matrix[591] upper · Q9ProfileRows.total_cap(0)
  ⟨[(0, 1), (16, 1), (32, 1), (48, 1)], 17⟩,
  -- 162 matrix[592] upper · Q9ProfileRows.exposed_joint_cap(true, 0)
  ⟨[(0, 2), (16, 2), (32, 1), (48, 1)], 29⟩,
  -- 163 matrix[594] upper · Q9ProfileRows.total_cap(1)
  ⟨[(1, 1), (17, 1), (33, 1), (49, 1)], 17⟩,
  -- 164 matrix[597] upper · Q9ProfileRows.total_cap(2)
  ⟨[(2, 1), (18, 1), (34, 1), (50, 1)], 17⟩,
  -- 165 matrix[601] upper · Q9ProfileRows.mixed_one_hot(3) [equality, left ≤ right]
  ⟨[(226, 1), (227, 1), (228, 1), (229, 1), (230, 1), (231, 1), (232, 1), (233, 1), (234, 1), (235, 1)], 1⟩,
  -- 166 matrix[602] upper · Q9ProfileRows.mixed_chosen(false, 3) [equality, left ≤ right]
  ⟨[(3, 1), (226, -1), (227, -1), (228, -1), (229, -1), (230, -1), (231, -2), (232, -2), (233, -3), (234, -4), (235, -5)], 0⟩,
  -- 167 matrix[603] upper · Q9ProfileRows.mixed_chosen(true, 3) [equality, left ≤ right]
  ⟨[(19, 1), (226, -1), (227, -2), (228, -3), (229, -4), (230, -5), (231, -1), (232, -2), (233, -1), (234, -1), (235, -1)], 0⟩,
  -- 168 matrix[604] upper · Q9ProfileRows.mixed_opposite_cap(3)
  ⟨[(35, 1), (51, 1), (226, -15), (227, -14), (228, -13), (229, -11), (230, -9), (231, -14), (232, -13), (233, -13), (234, -11), (235, -9)], 0⟩,
  -- 169 matrix[605] upper · Q9ProfileRows.total_cap(4)
  ⟨[(4, 1), (20, 1), (36, 1), (52, 1)], 17⟩,
  -- 170 matrix[609] upper · Q9ProfileRows.mixed_one_hot(5) [equality, left ≤ right]
  ⟨[(236, 1), (237, 1), (238, 1), (239, 1), (240, 1), (241, 1), (242, 1), (243, 1), (244, 1), (245, 1)], 1⟩,
  -- 171 matrix[610] upper · Q9ProfileRows.mixed_chosen(false, 5) [equality, left ≤ right]
  ⟨[(5, 1), (236, -1), (237, -1), (238, -1), (239, -1), (240, -1), (241, -2), (242, -2), (243, -3), (244, -4), (245, -5)], 0⟩,
  -- 172 matrix[611] upper · Q9ProfileRows.mixed_chosen(true, 5) [equality, left ≤ right]
  ⟨[(21, 1), (236, -1), (237, -2), (238, -3), (239, -4), (240, -5), (241, -1), (242, -2), (243, -1), (244, -1), (245, -1)], 0⟩,
  -- 173 matrix[612] upper · Q9ProfileRows.mixed_opposite_cap(5)
  ⟨[(37, 1), (53, 1), (236, -15), (237, -14), (238, -13), (239, -11), (240, -9), (241, -14), (242, -13), (243, -13), (244, -11), (245, -9)], 0⟩,
  -- 174 matrix[614] upper · Q9ProfileRows.mixed_one_hot(6) [equality, left ≤ right]
  ⟨[(246, 1), (247, 1), (248, 1), (249, 1), (250, 1), (251, 1), (252, 1), (253, 1), (254, 1), (255, 1)], 1⟩,
  -- 175 matrix[615] upper · Q9ProfileRows.mixed_chosen(false, 6) [equality, left ≤ right]
  ⟨[(6, 1), (246, -1), (247, -1), (248, -1), (249, -1), (250, -1), (251, -2), (252, -2), (253, -3), (254, -4), (255, -5)], 0⟩,
  -- 176 matrix[616] upper · Q9ProfileRows.mixed_chosen(true, 6) [equality, left ≤ right]
  ⟨[(22, 1), (246, -1), (247, -2), (248, -3), (249, -4), (250, -5), (251, -1), (252, -2), (253, -1), (254, -1), (255, -1)], 0⟩,
  -- 177 matrix[617] upper · Q9ProfileRows.mixed_opposite_cap(6)
  ⟨[(38, 1), (54, 1), (246, -15), (247, -14), (248, -13), (249, -11), (250, -9), (251, -14), (252, -13), (253, -13), (254, -11), (255, -9)], 0⟩,
  -- 178 matrix[618] upper · Q9ProfileRows.total_cap(7)
  ⟨[(7, 1), (23, 1), (39, 1), (55, 1)], 17⟩,
  -- 179 matrix[622] upper · Q9ProfileRows.mixed_one_hot(8) [equality, left ≤ right]
  ⟨[(256, 1), (257, 1), (258, 1), (259, 1), (260, 1), (261, 1), (262, 1), (263, 1), (264, 1), (265, 1)], 1⟩,
  -- 180 matrix[623] upper · Q9ProfileRows.mixed_chosen(false, 8) [equality, left ≤ right]
  ⟨[(8, 1), (256, -1), (257, -1), (258, -1), (259, -1), (260, -1), (261, -2), (262, -2), (263, -3), (264, -4), (265, -5)], 0⟩,
  -- 181 matrix[624] upper · Q9ProfileRows.mixed_chosen(true, 8) [equality, left ≤ right]
  ⟨[(24, 1), (256, -1), (257, -2), (258, -3), (259, -4), (260, -5), (261, -1), (262, -2), (263, -1), (264, -1), (265, -1)], 0⟩,
  -- 182 matrix[625] upper · Q9ProfileRows.mixed_opposite_cap(8)
  ⟨[(40, 1), (56, 1), (256, -15), (257, -14), (258, -13), (259, -11), (260, -9), (261, -14), (262, -13), (263, -13), (264, -11), (265, -9)], 0⟩,
  -- 183 matrix[626] upper · Q9ProfileRows.total_cap(9)
  ⟨[(9, 1), (25, 1), (41, 1), (57, 1)], 17⟩,
  -- 184 matrix[630] upper · Q9ProfileRows.mixed_one_hot(10) [equality, left ≤ right]
  ⟨[(266, 1), (267, 1), (268, 1), (269, 1), (270, 1), (271, 1), (272, 1), (273, 1), (274, 1), (275, 1)], 1⟩,
  -- 185 matrix[631] upper · Q9ProfileRows.mixed_chosen(false, 10) [equality, left ≤ right]
  ⟨[(10, 1), (266, -1), (267, -1), (268, -1), (269, -1), (270, -1), (271, -2), (272, -2), (273, -3), (274, -4), (275, -5)], 0⟩,
  -- 186 matrix[632] upper · Q9ProfileRows.mixed_chosen(true, 10) [equality, left ≤ right]
  ⟨[(26, 1), (266, -1), (267, -2), (268, -3), (269, -4), (270, -5), (271, -1), (272, -2), (273, -1), (274, -1), (275, -1)], 0⟩,
  -- 187 matrix[633] upper · Q9ProfileRows.mixed_opposite_cap(10)
  ⟨[(42, 1), (58, 1), (266, -15), (267, -14), (268, -13), (269, -11), (270, -9), (271, -14), (272, -13), (273, -13), (274, -11), (275, -9)], 0⟩,
  -- 188 matrix[634] upper · Q9ProfileRows.total_cap(11)
  ⟨[(11, 1), (27, 1), (43, 1), (59, 1)], 17⟩,
  -- 189 matrix[638] upper · Q9ProfileRows.mixed_one_hot(12) [equality, left ≤ right]
  ⟨[(276, 1), (277, 1), (278, 1), (279, 1), (280, 1), (281, 1), (282, 1), (283, 1), (284, 1), (285, 1)], 1⟩,
  -- 190 matrix[639] upper · Q9ProfileRows.mixed_chosen(false, 12) [equality, left ≤ right]
  ⟨[(12, 1), (276, -1), (277, -1), (278, -1), (279, -1), (280, -1), (281, -2), (282, -2), (283, -3), (284, -4), (285, -5)], 0⟩,
  -- 191 matrix[640] upper · Q9ProfileRows.mixed_chosen(true, 12) [equality, left ≤ right]
  ⟨[(28, 1), (276, -1), (277, -2), (278, -3), (279, -4), (280, -5), (281, -1), (282, -2), (283, -1), (284, -1), (285, -1)], 0⟩,
  -- 192 matrix[643] upper · Q9ProfileRows.mixed_one_hot(13) [equality, left ≤ right]
  ⟨[(286, 1), (287, 1), (288, 1), (289, 1), (290, 1), (291, 1), (292, 1), (293, 1), (294, 1), (295, 1)], 1⟩,
  -- 193 matrix[644] upper · Q9ProfileRows.mixed_chosen(false, 13) [equality, left ≤ right]
  ⟨[(13, 1), (286, -1), (287, -1), (288, -1), (289, -1), (290, -1), (291, -2), (292, -2), (293, -3), (294, -4), (295, -5)], 0⟩,
  -- 194 matrix[645] upper · Q9ProfileRows.mixed_chosen(true, 13) [equality, left ≤ right]
  ⟨[(29, 1), (286, -1), (287, -2), (288, -3), (289, -4), (290, -5), (291, -1), (292, -2), (293, -1), (294, -1), (295, -1)], 0⟩,
  -- 195 matrix[646] upper · Q9ProfileRows.mixed_opposite_cap(13)
  ⟨[(45, 1), (61, 1), (286, -15), (287, -14), (288, -13), (289, -11), (290, -9), (291, -14), (292, -13), (293, -13), (294, -11), (295, -9)], 0⟩,
  -- 196 matrix[647] upper · Q9ProfileRows.total_cap(14)
  ⟨[(14, 1), (30, 1), (46, 1), (62, 1)], 17⟩,
  -- 197 matrix[651] upper · Q9ProfileRows.mixed_one_hot(15) [equality, left ≤ right]
  ⟨[(296, 1), (297, 1), (298, 1), (299, 1), (300, 1), (301, 1), (302, 1), (303, 1), (304, 1), (305, 1)], 1⟩,
  -- 198 matrix[652] upper · Q9ProfileRows.mixed_chosen(false, 15) [equality, left ≤ right]
  ⟨[(15, 1), (296, -1), (297, -1), (298, -1), (299, -1), (300, -1), (301, -2), (302, -2), (303, -3), (304, -4), (305, -5)], 0⟩,
  -- 199 matrix[653] upper · Q9ProfileRows.mixed_chosen(true, 15) [equality, left ≤ right]
  ⟨[(31, 1), (296, -1), (297, -2), (298, -3), (299, -4), (300, -5), (301, -1), (302, -2), (303, -1), (304, -1), (305, -1)], 0⟩,
  -- 200 matrix[654] upper · Q9ProfileRows.mixed_opposite_cap(15)
  ⟨[(47, 1), (63, 1), (296, -15), (297, -14), (298, -13), (299, -11), (300, -9), (301, -14), (302, -13), (303, -13), (304, -11), (305, -9)], 0⟩,
  -- 201 matrix[660] upper · Q9ProfileRows.exposure_link(true, 0, 3)
  ⟨[(265, 1), (307, -1)], 0⟩,
  -- 202 matrix[661] upper · Q9ProfileRows.exposure_cap(true, 0)
  ⟨[(16, 1), (307, 6)], 14⟩,
  -- 203 matrix[662] upper · Q9ProfileRows.exposure_link(true, 1, 1)
  ⟨[(235, 1), (308, -1)], 0⟩,
  -- 204 matrix[664] upper · Q9ProfileRows.exposure_cap(true, 1)
  ⟨[(17, 1), (308, 6)], 14⟩,
  -- 205 matrix[666] upper · Q9ProfileRows.exposure_link(true, 2, 0)
  ⟨[(235, 1), (309, -1)], 0⟩,
  -- 206 matrix[667] upper · Q9ProfileRows.exposure_link(true, 2, 2)
  ⟨[(255, 1), (309, -1)], 0⟩,
  -- 207 matrix[668] upper · Q9ProfileRows.exposure_cap(true, 2)
  ⟨[(18, 1), (309, 6)], 14⟩,
  -- 208 matrix[669] upper · Q9ProfileRows.exposure_link(true, 4, 3)
  ⟨[(285, 1), (310, -1)], 0⟩,
  -- 209 matrix[670] upper · Q9ProfileRows.exposure_link(true, 4, 0)
  ⟨[(245, 1), (310, -1)], 0⟩,
  -- 210 matrix[671] upper · Q9ProfileRows.exposure_link(true, 4, 1)
  ⟨[(255, 1), (310, -1)], 0⟩,
  -- 211 matrix[672] upper · Q9ProfileRows.exposure_cap(true, 4)
  ⟨[(20, 1), (310, 6)], 14⟩,
  -- 212 matrix[674] upper · Q9ProfileRows.exposure_link(true, 9, 2)
  ⟨[(295, 1), (311, -1)], 0⟩,
  -- 213 matrix[675] upper · Q9ProfileRows.exposure_cap(true, 9)
  ⟨[(25, 1), (311, 6)], 14⟩,
  -- 214 matrix[677] upper · Q9ProfileRows.exposure_link(true, 11, 3)
  ⟨[(235, 1), (312, -1)], 0⟩,
  -- 215 matrix[678] upper · Q9ProfileRows.exposure_link(true, 11, 2)
  ⟨[(305, 1), (312, -1)], 0⟩,
  -- 216 matrix[679] upper · Q9ProfileRows.exposure_cap(true, 11)
  ⟨[(27, 1), (312, 6)], 14⟩,
  -- 217 matrix[681] upper · Q9ProfileRows.exposure_link(true, 14, 1)
  ⟨[(285, 1), (313, -1)], 0⟩,
  -- 218 matrix[682] upper · Q9ProfileRows.exposure_link(true, 14, 3)
  ⟨[(255, 1), (313, -1)], 0⟩,
  -- 219 matrix[683] upper · Q9ProfileRows.exposure_link(true, 14, 0)
  ⟨[(305, 1), (313, -1)], 0⟩,
  -- 220 matrix[684] upper · Q9ProfileRows.exposure_cap(true, 14)
  ⟨[(30, 1), (313, 6)], 14⟩,
  -- 221 matrix[695] upper · Q9ProfileRows.midpoint_caps.2(7, 1, 3, 2, 1)
  ⟨[(1, 2), (3, 2), (7, 2), (17, 2), (19, 2), (23, 2), (33, 1), (35, 1), (39, 1), (49, 1), (51, 1), (55, 1)], 76⟩,
  -- 222 matrix[696] upper · Q9ProfileRows.midpoint_caps.2(7, 1, 5, 1, 2)
  ⟨[(1, 2), (5, 2), (7, 2), (17, 2), (21, 2), (23, 2), (33, 1), (37, 1), (39, 1), (49, 1), (53, 1), (55, 1)], 76⟩,
  -- 223 matrix[697] upper · Q9ProfileRows.midpoint_caps.2(7, 2, 3, 2, 0)
  ⟨[(2, 2), (3, 2), (7, 2), (18, 2), (19, 2), (23, 2), (34, 1), (35, 1), (39, 1), (50, 1), (51, 1), (55, 1)], 76⟩,
  -- 224 matrix[698] upper · Q9ProfileRows.midpoint_caps.2(7, 2, 6, 0, 2)
  ⟨[(2, 2), (6, 2), (7, 2), (18, 2), (22, 2), (23, 2), (34, 1), (38, 1), (39, 1), (50, 1), (54, 1), (55, 1)], 76⟩,
  -- 225 matrix[699] upper · Q9ProfileRows.midpoint_caps.2(7, 4, 5, 1, 0)
  ⟨[(4, 2), (5, 2), (7, 2), (20, 2), (21, 2), (23, 2), (36, 1), (37, 1), (39, 1), (52, 1), (53, 1), (55, 1)], 76⟩,
  -- 226 matrix[700] upper · Q9ProfileRows.midpoint_caps.2(7, 4, 6, 0, 1)
  ⟨[(4, 2), (6, 2), (7, 2), (20, 2), (22, 2), (23, 2), (36, 1), (38, 1), (39, 1), (52, 1), (54, 1), (55, 1)], 76⟩,
  -- 227 matrix[701] upper · Q9ProfileRows.midpoint_caps.2(7, 11, 3, 2, 3)
  ⟨[(3, 2), (7, 2), (11, 2), (19, 2), (23, 2), (27, 2), (35, 1), (39, 1), (43, 1), (51, 1), (55, 1), (59, 1)], 76⟩,
  -- 228 matrix[703] upper · Q9ProfileRows.midpoint_caps.2(7, 14, 6, 0, 3)
  ⟨[(6, 2), (7, 2), (14, 2), (22, 2), (23, 2), (30, 2), (38, 1), (39, 1), (46, 1), (54, 1), (55, 1), (62, 1)], 76⟩,
  -- 229 matrix[794] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 7, 1)
  ⟨[(7, 1), (53, 1)], 16⟩,
  -- 230 matrix[797] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 7, 2)
  ⟨[(7, 1), (51, 1)], 16⟩,
  -- 231 matrix[800] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 7, 3)
  ⟨[(7, 1), (63, 1)], 16⟩,
  -- 232 matrix[897] upper · Q9ProfileRows.mixed_free_selector(false, 3)
  ⟨[(3, -3), (67, 1), (235, 3)], 0⟩,
  -- 233 matrix[898] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 3)
  ⟨[(51, 1), (226, -9), (227, -9), (228, -9), (229, -9), (230, -9), (231, -8), (232, -8), (233, -7), (234, -3), (235, -3)], 0⟩,
  -- 234 matrix[902] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 5)
  ⟨[(53, 1), (236, -9), (237, -9), (238, -9), (239, -9), (240, -9), (241, -8), (242, -8), (243, -7), (244, -3), (245, -3)], 0⟩,
  -- 235 matrix[905] upper · Q9ProfileRows.mixed_free_selector(false, 6)
  ⟨[(6, -3), (70, 1), (255, 3)], 0⟩,
  -- 236 matrix[906] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 6)
  ⟨[(54, 1), (246, -9), (247, -9), (248, -9), (249, -9), (250, -9), (251, -8), (252, -8), (253, -7), (254, -3), (255, -3)], 0⟩,
  -- 237 matrix[910] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 8)
  ⟨[(56, 1), (256, -9), (257, -9), (258, -9), (259, -9), (260, -9), (261, -8), (262, -8), (263, -7), (264, -3), (265, -3)], 0⟩,
  -- 238 matrix[914] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 10)
  ⟨[(58, 1), (266, -9), (267, -9), (268, -9), (269, -9), (270, -9), (271, -8), (272, -8), (273, -7), (274, -3), (275, -3)], 0⟩,
  -- 239 matrix[918] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 12)
  ⟨[(60, 1), (276, -9), (277, -9), (278, -9), (279, -9), (280, -9), (281, -8), (282, -8), (283, -7), (284, -3), (285, -3)], 0⟩,
  -- 240 matrix[919] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and free_upper/eval_nonneg(false, 12)
  ⟨[(44, -2), (76, 1), (285, 48)], 48⟩,
  -- 241 matrix[922] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 13)
  ⟨[(61, 1), (286, -9), (287, -9), (288, -9), (289, -9), (290, -9), (291, -8), (292, -8), (293, -7), (294, -3), (295, -3)], 0⟩,
  -- 242 matrix[926] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 15)
  ⟨[(63, 1), (296, -9), (297, -9), (298, -9), (299, -9), (300, -9), (301, -8), (302, -8), (303, -7), (304, -3), (305, -3)], 0⟩,
  -- 243 matrix[985] upper · Q9ProfileRows.edge_overlap(true, 4, 2)
  ⟨[(20, 1), (48, 1), (178, -1)], 16⟩,
  -- 244 matrix[1047] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 9, 2)
  ⟨[(25, 1), (45, 1)], 16⟩,
  -- 245 matrix[1048] upper · Q9ProfileRows.edge_overlap(true, 9, 3)
  ⟨[(25, 1), (49, 1), (199, -1)], 16⟩,
  -- 246 matrix[1105] upper · Q9ProfileRows.edge_overlap(true, 14, 2)
  ⟨[(30, 1), (58, 1), (218, -1)], 16⟩,
  -- 247 matrix[1139] upper · Q9ProfileRows.mixed_free_selector(true, 10)
  ⟨[(26, -3), (90, 1), (270, 3)], 0⟩,
  -- 248 matrix[1142] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 10)
  ⟨[(58, 2), (90, -1), (270, 32)], 32⟩,
  -- 249 matrix[1143] upper · Q9ProfileRows.mixed_free_selector(true, 12)
  ⟨[(28, -3), (92, 1), (280, 3)], 0⟩,
  -- 250 matrix[1146] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 12)
  ⟨[(60, 2), (92, -1), (280, 32)], 32⟩,
  -- 251 matrix[1147] upper · Q9ProfileRows.mixed_free_selector(true, 13)
  ⟨[(29, -3), (93, 1), (290, 3)], 0⟩,
  -- 252 matrix[1156] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.1(true, 0, 3)
  ⟨[(16, 5), (80, 1)], 74⟩,
  -- 253 matrix[1171] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.2(true, 14, 0)
  ⟨[(30, 2), (46, 2), (62, 1)], 29⟩,
  -- 254 root lower column 10 · Q9ProfileRows.chosen_lower_mixed for .chosen false 10
  ⟨[(10, -1)], -1⟩,
  -- 255 root lower column 21 · Q9ProfileRows.chosen_lower_mixed for .chosen true 5
  ⟨[(21, -1)], -1⟩,
  -- 256 root lower column 23 · Q9ProfileRows.eval_nonneg for .chosen true 7
  ⟨[(23, -1)], 0⟩,
  -- 257 root lower column 31 · Q9ProfileRows.chosen_lower_mixed for .chosen true 15
  ⟨[(31, -1)], -1⟩,
  -- 258 root lower column 32 · Q9ProfileRows.eval_nonneg for .opposite false 0
  ⟨[(32, -1)], 0⟩,
  -- 259 root lower column 33 · Q9ProfileRows.eval_nonneg for .opposite false 1
  ⟨[(33, -1)], 0⟩,
  -- 260 root lower column 34 · Q9ProfileRows.eval_nonneg for .opposite false 2
  ⟨[(34, -1)], 0⟩,
  -- 261 root lower column 36 · Q9ProfileRows.eval_nonneg for .opposite false 4
  ⟨[(36, -1)], 0⟩,
  -- 262 root lower column 41 · Q9ProfileRows.eval_nonneg for .opposite false 9
  ⟨[(41, -1)], 0⟩,
  -- 263 root lower column 43 · Q9ProfileRows.eval_nonneg for .opposite false 11
  ⟨[(43, -1)], 0⟩,
  -- 264 root lower column 55 · Q9ProfileRows.eval_nonneg for .opposite true 7
  ⟨[(55, -1)], 0⟩,
  -- 265 root lower column 64 · Q9ProfileRows.eval_nonneg for .free false 0
  ⟨[(64, -1)], 0⟩,
  -- 266 root lower column 65 · Q9ProfileRows.eval_nonneg for .free false 1
  ⟨[(65, -1)], 0⟩,
  -- 267 root lower column 66 · Q9ProfileRows.eval_nonneg for .free false 2
  ⟨[(66, -1)], 0⟩,
  -- 268 root lower column 68 · Q9ProfileRows.eval_nonneg for .free false 4
  ⟨[(68, -1)], 0⟩,
  -- 269 root lower column 73 · Q9ProfileRows.eval_nonneg for .free false 9
  ⟨[(73, -1)], 0⟩,
  -- 270 root lower column 75 · Q9ProfileRows.eval_nonneg for .free false 11
  ⟨[(75, -1)], 0⟩,
  -- 271 root lower column 78 · Q9ProfileRows.eval_nonneg for .free false 14
  ⟨[(78, -1)], 0⟩,
  -- 272 root lower column 97 · Q9ProfileRows.eval_nonneg for .edge false 0 1
  ⟨[(97, -1)], 0⟩,
  -- 273 root lower column 105 · Q9ProfileRows.eval_nonneg for .edge false 2 1
  ⟨[(105, -1)], 0⟩,
  -- 274 root lower column 108 · Q9ProfileRows.eval_nonneg for .edge false 3 0
  ⟨[(108, -1)], 0⟩,
  -- 275 root lower column 109 · Q9ProfileRows.eval_nonneg for .edge false 3 1
  ⟨[(109, -1)], 0⟩,
  -- 276 root lower column 117 · Q9ProfileRows.eval_nonneg for .edge false 5 1
  ⟨[(117, -1)], 0⟩,
  -- 277 root lower column 121 · Q9ProfileRows.eval_nonneg for .edge false 6 1
  ⟨[(121, -1)], 0⟩,
  -- 278 root lower column 133 · Q9ProfileRows.eval_nonneg for .edge false 9 1
  ⟨[(133, -1)], 0⟩,
  -- 279 root lower column 141 · Q9ProfileRows.eval_nonneg for .edge false 11 1
  ⟨[(141, -1)], 0⟩,
  -- 280 root lower column 145 · Q9ProfileRows.eval_nonneg for .edge false 12 1
  ⟨[(145, -1)], 0⟩,
  -- 281 root lower column 147 · Q9ProfileRows.eval_nonneg for .edge false 12 3
  ⟨[(147, -1)], 0⟩,
  -- 282 root lower column 156 · Q9ProfileRows.eval_nonneg for .edge false 15 0
  ⟨[(156, -1)], 0⟩,
  -- 283 root lower column 159 · Q9ProfileRows.eval_nonneg for .edge false 15 3
  ⟨[(159, -1)], 0⟩,
  -- 284 root lower column 169 · Q9ProfileRows.eval_nonneg for .edge true 2 1
  ⟨[(169, -1)], 0⟩,
  -- 285 root lower column 172 · Q9ProfileRows.eval_nonneg for .edge true 3 0
  ⟨[(172, -1)], 0⟩,
  -- 286 root lower column 173 · Q9ProfileRows.eval_nonneg for .edge true 3 1
  ⟨[(173, -1)], 0⟩,
  -- 287 root lower column 175 · Q9ProfileRows.eval_nonneg for .edge true 3 3
  ⟨[(175, -1)], 0⟩,
  -- 288 root lower column 178 · Q9ProfileRows.eval_nonneg for .edge true 4 2
  ⟨[(178, -1)], 0⟩,
  -- 289 root lower column 180 · Q9ProfileRows.eval_nonneg for .edge true 5 0
  ⟨[(180, -1)], 0⟩,
  -- 290 root lower column 181 · Q9ProfileRows.eval_nonneg for .edge true 5 1
  ⟨[(181, -1)], 0⟩,
  -- 291 root lower column 182 · Q9ProfileRows.eval_nonneg for .edge true 5 2
  ⟨[(182, -1)], 0⟩,
  -- 292 root lower column 185 · Q9ProfileRows.eval_nonneg for .edge true 6 1
  ⟨[(185, -1)], 0⟩,
  -- 293 root lower column 186 · Q9ProfileRows.eval_nonneg for .edge true 6 2
  ⟨[(186, -1)], 0⟩,
  -- 294 root lower column 187 · Q9ProfileRows.eval_nonneg for .edge true 6 3
  ⟨[(187, -1)], 0⟩,
  -- 295 root lower column 188 · Q9ProfileRows.eval_nonneg for .edge true 7 0
  ⟨[(188, -1)], 0⟩,
  -- 296 root lower column 189 · Q9ProfileRows.eval_nonneg for .edge true 7 1
  ⟨[(189, -1)], 0⟩,
  -- 297 root lower column 190 · Q9ProfileRows.eval_nonneg for .edge true 7 2
  ⟨[(190, -1)], 0⟩,
  -- 298 root lower column 191 · Q9ProfileRows.eval_nonneg for .edge true 7 3
  ⟨[(191, -1)], 0⟩,
  -- 299 root lower column 192 · Q9ProfileRows.eval_nonneg for .edge true 8 0
  ⟨[(192, -1)], 0⟩,
  -- 300 root lower column 195 · Q9ProfileRows.eval_nonneg for .edge true 8 3
  ⟨[(195, -1)], 0⟩,
  -- 301 root lower column 205 · Q9ProfileRows.eval_nonneg for .edge true 11 1
  ⟨[(205, -1)], 0⟩,
  -- 302 root lower column 209 · Q9ProfileRows.eval_nonneg for .edge true 12 1
  ⟨[(209, -1)], 0⟩,
  -- 303 root lower column 210 · Q9ProfileRows.eval_nonneg for .edge true 12 2
  ⟨[(210, -1)], 0⟩,
  -- 304 root lower column 211 · Q9ProfileRows.eval_nonneg for .edge true 12 3
  ⟨[(211, -1)], 0⟩,
  -- 305 root lower column 212 · Q9ProfileRows.eval_nonneg for .edge true 13 0
  ⟨[(212, -1)], 0⟩,
  -- 306 root lower column 214 · Q9ProfileRows.eval_nonneg for .edge true 13 2
  ⟨[(214, -1)], 0⟩,
  -- 307 root lower column 218 · Q9ProfileRows.eval_nonneg for .edge true 14 2
  ⟨[(218, -1)], 0⟩,
  -- 308 root lower column 220 · Q9ProfileRows.eval_nonneg for .edge true 15 0
  ⟨[(220, -1)], 0⟩,
  -- 309 root lower column 222 · Q9ProfileRows.eval_nonneg for .edge true 15 2
  ⟨[(222, -1)], 0⟩,
  -- 310 root lower column 223 · Q9ProfileRows.eval_nonneg for .edge true 15 3
  ⟨[(223, -1)], 0⟩,
  -- 311 root lower column 224 · Q9ProfileRows.direction_lower for .direction false
  ⟨[(224, -1)], -11⟩,
  -- 312 root lower column 226 · Q9ProfileRows.eval_nonneg for .mix 3 1 1
  ⟨[(226, -1)], 0⟩,
  -- 313 root lower column 227 · Q9ProfileRows.eval_nonneg for .mix 3 1 2
  ⟨[(227, -1)], 0⟩,
  -- 314 root lower column 228 · Q9ProfileRows.eval_nonneg for .mix 3 1 3
  ⟨[(228, -1)], 0⟩,
  -- 315 root lower column 229 · Q9ProfileRows.eval_nonneg for .mix 3 1 4
  ⟨[(229, -1)], 0⟩,
  -- 316 root lower column 231 · Q9ProfileRows.eval_nonneg for .mix 3 2 1
  ⟨[(231, -1)], 0⟩,
  -- 317 root lower column 232 · Q9ProfileRows.eval_nonneg for .mix 3 2 2
  ⟨[(232, -1)], 0⟩,
  -- 318 root lower column 234 · Q9ProfileRows.eval_nonneg for .mix 3 4 1
  ⟨[(234, -1)], 0⟩,
  -- 319 root lower column 236 · Q9ProfileRows.eval_nonneg for .mix 5 1 1
  ⟨[(236, -1)], 0⟩,
  -- 320 root lower column 237 · Q9ProfileRows.eval_nonneg for .mix 5 1 2
  ⟨[(237, -1)], 0⟩,
  -- 321 root lower column 238 · Q9ProfileRows.eval_nonneg for .mix 5 1 3
  ⟨[(238, -1)], 0⟩,
  -- 322 root lower column 239 · Q9ProfileRows.eval_nonneg for .mix 5 1 4
  ⟨[(239, -1)], 0⟩,
  -- 323 root lower column 241 · Q9ProfileRows.eval_nonneg for .mix 5 2 1
  ⟨[(241, -1)], 0⟩,
  -- 324 root lower column 242 · Q9ProfileRows.eval_nonneg for .mix 5 2 2
  ⟨[(242, -1)], 0⟩,
  -- 325 root lower column 243 · Q9ProfileRows.eval_nonneg for .mix 5 3 1
  ⟨[(243, -1)], 0⟩,
  -- 326 root lower column 244 · Q9ProfileRows.eval_nonneg for .mix 5 4 1
  ⟨[(244, -1)], 0⟩,
  -- 327 root lower column 246 · Q9ProfileRows.eval_nonneg for .mix 6 1 1
  ⟨[(246, -1)], 0⟩,
  -- 328 root lower column 247 · Q9ProfileRows.eval_nonneg for .mix 6 1 2
  ⟨[(247, -1)], 0⟩,
  -- 329 root lower column 248 · Q9ProfileRows.eval_nonneg for .mix 6 1 3
  ⟨[(248, -1)], 0⟩,
  -- 330 root lower column 249 · Q9ProfileRows.eval_nonneg for .mix 6 1 4
  ⟨[(249, -1)], 0⟩,
  -- 331 root lower column 251 · Q9ProfileRows.eval_nonneg for .mix 6 2 1
  ⟨[(251, -1)], 0⟩,
  -- 332 root lower column 252 · Q9ProfileRows.eval_nonneg for .mix 6 2 2
  ⟨[(252, -1)], 0⟩,
  -- 333 root lower column 253 · Q9ProfileRows.eval_nonneg for .mix 6 3 1
  ⟨[(253, -1)], 0⟩,
  -- 334 root lower column 254 · Q9ProfileRows.eval_nonneg for .mix 6 4 1
  ⟨[(254, -1)], 0⟩,
  -- 335 root lower column 256 · Q9ProfileRows.eval_nonneg for .mix 8 1 1
  ⟨[(256, -1)], 0⟩,
  -- 336 root lower column 257 · Q9ProfileRows.eval_nonneg for .mix 8 1 2
  ⟨[(257, -1)], 0⟩,
  -- 337 root lower column 258 · Q9ProfileRows.eval_nonneg for .mix 8 1 3
  ⟨[(258, -1)], 0⟩,
  -- 338 root lower column 259 · Q9ProfileRows.eval_nonneg for .mix 8 1 4
  ⟨[(259, -1)], 0⟩,
  -- 339 root lower column 261 · Q9ProfileRows.eval_nonneg for .mix 8 2 1
  ⟨[(261, -1)], 0⟩,
  -- 340 root lower column 262 · Q9ProfileRows.eval_nonneg for .mix 8 2 2
  ⟨[(262, -1)], 0⟩,
  -- 341 root lower column 263 · Q9ProfileRows.eval_nonneg for .mix 8 3 1
  ⟨[(263, -1)], 0⟩,
  -- 342 root lower column 264 · Q9ProfileRows.eval_nonneg for .mix 8 4 1
  ⟨[(264, -1)], 0⟩,
  -- 343 root lower column 265 · Q9ProfileRows.eval_nonneg for .mix 8 5 1
  ⟨[(265, -1)], 0⟩,
  -- 344 root lower column 266 · Q9ProfileRows.eval_nonneg for .mix 10 1 1
  ⟨[(266, -1)], 0⟩,
  -- 345 root lower column 267 · Q9ProfileRows.eval_nonneg for .mix 10 1 2
  ⟨[(267, -1)], 0⟩,
  -- 346 root lower column 268 · Q9ProfileRows.eval_nonneg for .mix 10 1 3
  ⟨[(268, -1)], 0⟩,
  -- 347 root lower column 269 · Q9ProfileRows.eval_nonneg for .mix 10 1 4
  ⟨[(269, -1)], 0⟩,
  -- 348 root lower column 271 · Q9ProfileRows.eval_nonneg for .mix 10 2 1
  ⟨[(271, -1)], 0⟩,
  -- 349 root lower column 272 · Q9ProfileRows.eval_nonneg for .mix 10 2 2
  ⟨[(272, -1)], 0⟩,
  -- 350 root lower column 273 · Q9ProfileRows.eval_nonneg for .mix 10 3 1
  ⟨[(273, -1)], 0⟩,
  -- 351 root lower column 274 · Q9ProfileRows.eval_nonneg for .mix 10 4 1
  ⟨[(274, -1)], 0⟩,
  -- 352 root lower column 275 · Q9ProfileRows.eval_nonneg for .mix 10 5 1
  ⟨[(275, -1)], 0⟩,
  -- 353 root lower column 276 · Q9ProfileRows.eval_nonneg for .mix 12 1 1
  ⟨[(276, -1)], 0⟩,
  -- 354 root lower column 277 · Q9ProfileRows.eval_nonneg for .mix 12 1 2
  ⟨[(277, -1)], 0⟩,
  -- 355 root lower column 278 · Q9ProfileRows.eval_nonneg for .mix 12 1 3
  ⟨[(278, -1)], 0⟩,
  -- 356 root lower column 279 · Q9ProfileRows.eval_nonneg for .mix 12 1 4
  ⟨[(279, -1)], 0⟩,
  -- 357 root lower column 281 · Q9ProfileRows.eval_nonneg for .mix 12 2 1
  ⟨[(281, -1)], 0⟩,
  -- 358 root lower column 282 · Q9ProfileRows.eval_nonneg for .mix 12 2 2
  ⟨[(282, -1)], 0⟩,
  -- 359 root lower column 283 · Q9ProfileRows.eval_nonneg for .mix 12 3 1
  ⟨[(283, -1)], 0⟩,
  -- 360 root lower column 284 · Q9ProfileRows.eval_nonneg for .mix 12 4 1
  ⟨[(284, -1)], 0⟩,
  -- 361 root lower column 286 · Q9ProfileRows.eval_nonneg for .mix 13 1 1
  ⟨[(286, -1)], 0⟩,
  -- 362 root lower column 287 · Q9ProfileRows.eval_nonneg for .mix 13 1 2
  ⟨[(287, -1)], 0⟩,
  -- 363 root lower column 288 · Q9ProfileRows.eval_nonneg for .mix 13 1 3
  ⟨[(288, -1)], 0⟩,
  -- 364 root lower column 289 · Q9ProfileRows.eval_nonneg for .mix 13 1 4
  ⟨[(289, -1)], 0⟩,
  -- 365 root lower column 291 · Q9ProfileRows.eval_nonneg for .mix 13 2 1
  ⟨[(291, -1)], 0⟩,
  -- 366 root lower column 292 · Q9ProfileRows.eval_nonneg for .mix 13 2 2
  ⟨[(292, -1)], 0⟩,
  -- 367 root lower column 293 · Q9ProfileRows.eval_nonneg for .mix 13 3 1
  ⟨[(293, -1)], 0⟩,
  -- 368 root lower column 294 · Q9ProfileRows.eval_nonneg for .mix 13 4 1
  ⟨[(294, -1)], 0⟩,
  -- 369 root lower column 296 · Q9ProfileRows.eval_nonneg for .mix 15 1 1
  ⟨[(296, -1)], 0⟩,
  -- 370 root lower column 297 · Q9ProfileRows.eval_nonneg for .mix 15 1 2
  ⟨[(297, -1)], 0⟩,
  -- 371 root lower column 298 · Q9ProfileRows.eval_nonneg for .mix 15 1 3
  ⟨[(298, -1)], 0⟩,
  -- 372 root lower column 299 · Q9ProfileRows.eval_nonneg for .mix 15 1 4
  ⟨[(299, -1)], 0⟩,
  -- 373 root lower column 301 · Q9ProfileRows.eval_nonneg for .mix 15 2 1
  ⟨[(301, -1)], 0⟩,
  -- 374 root lower column 302 · Q9ProfileRows.eval_nonneg for .mix 15 2 2
  ⟨[(302, -1)], 0⟩,
  -- 375 root lower column 303 · Q9ProfileRows.eval_nonneg for .mix 15 3 1
  ⟨[(303, -1)], 0⟩,
  -- 376 root lower column 304 · Q9ProfileRows.eval_nonneg for .mix 15 4 1
  ⟨[(304, -1)], 0⟩,
  -- 377 root upper column 0 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 0
  ⟨[(0, 1)], 0⟩,
  -- 378 root upper column 1 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 1
  ⟨[(1, 1)], 0⟩,
  -- 379 root upper column 2 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 2
  ⟨[(2, 1)], 0⟩,
  -- 380 root upper column 4 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 4
  ⟨[(4, 1)], 0⟩,
  -- 381 root upper column 9 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 9
  ⟨[(9, 1)], 0⟩,
  -- 382 root upper column 11 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 11
  ⟨[(11, 1)], 0⟩,
  -- 383 root upper column 14 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 14
  ⟨[(14, 1)], 0⟩,
  -- 384 root upper column 23 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 7
  ⟨[(23, 1)], 0⟩
]

private def node4 : Refutation 314 :=
  (.combination [
    (0, 17369995272), (1, 8947624512), (3, 12733036521), (4, 488992428), (5, 34757475), (6, 2485302213),
    (8, 34757475), (9, 1808279793), (10, 658540113), (13, 2485302213), (15, 47321655), (16, 2910697818),
    (17, 658540113), (18, 2485302213), (19, 970016249), (20, 501029883), (21, 658540113), (25, 3490075937),
    (27, 3052870713), (28, 658540113), (29, 437959785), (30, 1004773724), (31, 2047342428), (32, 220580328),
    (33, 1178052303), (36, 1149739680), (38, 31781142), (39, 630227490), (40, 1323525078), (41, 1342007385),
    (42, 1307249910), (43, 4977049278), (44, 3150287178), (45, 240610146), (46, 1082914932), (47, 1114982205),
    (49, 1244590920), (51, 693297588), (53, 1405077483), (54, 1370320008), (55, 5134970616), (56, 63070098),
    (57, 4218131000), (58, 1386595176), (59, 34757475), (61, 2520059688), (63, 3686074536), (65, 693297588),
    (68, 2485302213), (70, 1131257373), (71, 658540113), (73, 34757475), (76, 2520059688), (79, 2299479360),
    (80, 693297588), (84, 2485302213), (85, 1131257373), (86, 1663313837), (87, 1808279793), (88, 1843037268),
    (92, 711779895), (93, 677022420), (96, 5040119376), (97, 2520059688), (98, 63070098), (99, 1808279793),
    (100, 456442092), (104, 94851240), (106, 711779895), (107, 677022420), (109, 3653524200), (111, 2520059688),
    (112, 8620056480), (113, 4927520484), (114, 27297336), (115, 636732040), (116, 636732040), (117, 609434704),
    (118, 54594672), (119, 54594672), (120, 609434704), (121, 636732040), (122, 54594672), (123, 54594672),
    (124, 554840032), (125, 582137368), (126, 527542696), (127, 554840032), (130, 27297336), (131, 54594672),
    (132, 54594672), (133, 54594672), (134, 109189344), (135, 81892008), (136, 109189344), (137, 81892008),
    (139, 136486680), (140, 109189344), (143, 554840032), (144, 582137368), (145, 582137368), (146, 609434704),
    (147, 54594672), (148, 582137368), (149, 554840032), (150, 554840032), (151, 582137368), (153, 109189344),
    (154, 81892008), (156, 81892008), (157, 109189344), (158, 81892008), (159, 54594672), (161, 109189344),
    (162, 81892008), (163, 40142485532), (164, 6436887000), (166, 6783121932), (167, 6728527260), (168, 110649944496),
    (169, 15643085268), (170, 7037428392), (171, 1692802256), (172, 3217080696), (173, 58030821828), (174, 5526744936),
    (175, 5526744936), (176, 2763372468), (177, 64034615640), (178, 12582156288), (179, 5167243944), (181, 999322380),
    (182, 111649265892), (183, 16314838632), (184, 6955536384), (185, 488992428), (186, 6755824596), (187, 88518214860),
    (188, 12628764096), (189, 7590146472), (190, 488992428), (191, 6673932588), (192, 96576326136), (193, 18157875900),
    (194, 8947624512), (195, 97535489634), (196, 10660766934), (197, 9029516520), (198, 3602974620), (199, 2564612940),
    (200, 97472419536), (201, 10597696836), (202, 8947624512), (203, 3906654864), (206, 51782616), (207, 8630436),
    (208, 1362054744), (210, 227009124), (213, 10470303720), (214, 1745050620), (215, 379350648), (216, 63225108),
    (217, 1689622776), (219, 281603796), (221, 1827298848), (222, 1949151720), (223, 629408428), (228, 1710439788),
    (231, 1890190284), (232, 317221548), (235, 532056464), (236, 4953832996), (238, 94851240), (239, 2846248848),
    (240, 6239534832), (241, 4461105352), (242, 4736439132), (244, 1051572504), (245, 775189596), (246, 318937596),
    (248, 54594672), (249, 1273464080), (250, 238834032), (251, 184239360), (254, 54594672), (255, 54594672),
    (256, 308933244), (261, 2139067281), (263, 2805597228), (265, 568172679), (266, 924240456), (268, 34757475),
    (269, 34757475), (270, 34757475), (271, 63070098), (272, 34757475), (273, 34757475), (274, 1386595176),
    (275, 34757475), (276, 34757475), (278, 472717260), (279, 63070098), (281, 34757475), (282, 34757475),
    (283, 1386595176), (287, 54594672), (288, 54594672), (289, 109189344), (290, 54594672), (291, 954526484),
    (292, 109189344), (294, 1382653424), (295, 109189344), (296, 1328058752), (297, 54594672), (298, 54594672),
    (299, 54594672), (300, 1328058752), (301, 54594672), (302, 54594672), (303, 54594672), (304, 54594672),
    (305, 54594672), (306, 1328058752), (307, 109189344), (309, 1328058752), (311, 54594672), (312, 1328058752),
    (314, 4267178584), (315, 17992900032), (316, 12648273896), (317, 7303647760), (318, 3651823880), (319, 8996450016),
    (320, 3651823880), (321, 7557851228), (322, 5526744936), (323, 2763372468), (326, 2763372468), (330, 20668975776),
    (331, 15501731832), (332, 10334487888), (333, 5167243944), (334, 10933068336), (335, 5765824392), (336, 1197160896),
    (338, 24888190968), (339, 18421647012), (340, 11955103056), (341, 5977551528), (342, 15301879596), (343, 8835335640),
    (344, 5715568224), (345, 15336853776), (347, 20814469704), (348, 13713315660), (349, 6612161616), (351, 13135803388),
    (352, 6034649344), (353, 5457137072), (354, 11650779240), (356, 26842873536), (357, 17895249024), (358, 8947624512),
    (360, 13421436768), (361, 4473812256), (363, 787880628), (364, 14336434344), (365, 8909892444), (366, 3483350544),
    (367, 1659783264), (368, 8330214534), (369, 2903672634), (370, 2323994724), (371, 3075467046), (372, 12350568864),
    (373, 7309599216), (374, 2268629568), (375, 1134314784), (376, 6434716488), (377, 1393746840), (378, 518864112),
    (379, 835235388), (380, 7002011289), (381, 7420960721), (382, 13205996024), (383, 10984539378), (384, 9593771511),
    (385, 11338977356), (386, 11907733632), (387, 828933996)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node4_checked : check (⟨[(285, 1)], 0⟩ :: ⟨[(280, 1)], 0⟩ :: ⟨[(224, 1)], 13⟩ :: rows) node4 = true :=
  by decide +kernel

private def node5 : Refutation 314 :=
  (.combination [
    (0, 326871954), (1, 24813696), (3, 26017536), (4, 8764800), (5, 401280), (6, 622656),
    (8, 316224), (9, 1023936), (10, 1340160), (11, 401280), (13, 1023936), (15, 955776),
    (16, 469440), (17, 2142720), (18, 622656), (19, 1637952), (20, 554496), (21, 1340160),
    (23, 85056), (25, 2576832), (27, 1023936), (28, 1826496), (30, 1954176), (31, 537600),
    (32, 1255104), (34, 316224), (37, 469440), (39, 1340160), (40, 6768192), (41, 870720),
    (42, 469440), (43, 1493376), (44, 1894656), (45, 1408320), (46, 1605120), (48, 401280),
    (50, 85056), (51, 1340160), (52, 1741440), (53, 1425216), (54, 1023936), (55, 2047872),
    (56, 639552), (57, 4403328), (58, 3482880), (60, 401280), (61, 622656), (62, 170112),
    (63, 6135744), (65, 1340160), (67, 401280), (68, 1425216), (70, 2227776), (71, 1741440),
    (72, 85056), (75, 486336), (76, 452544), (78, 938880), (80, 1170048), (82, 85056),
    (84, 1108992), (85, 1741440), (86, 3294336), (87, 1425216), (88, 5111808), (91, 401280),
    (94, 802560), (95, 5333184), (97, 622656), (98, 469440), (99, 1340160), (102, 3455424),
    (103, 170112), (105, 316224), (108, 717504), (109, 306432), (110, 170112), (111, 622656),
    (112, 24813696), (113, 10812672), (115, 1867968), (116, 1867968), (117, 1867968), (120, 1867968),
    (121, 1867968), (124, 1867968), (125, 1867968), (126, 1867968), (127, 1867968), (143, 1867968),
    (144, 1867968), (145, 1867968), (146, 1867968), (148, 1867968), (149, 1867968), (150, 1867968),
    (151, 1867968), (163, 105011136), (164, 13623360), (165, 2793216), (166, 13623360), (167, 13623360),
    (168, 100868544), (169, 16065024), (170, 4598592), (172, 10812672), (173, 246196224), (174, 24813696),
    (175, 24813696), (176, 10812672), (177, 238708800), (178, 24100608), (179, 24100608), (180, 10456128),
    (181, 4174464), (182, 275951424), (183, 32153280), (184, 19209792), (185, 7560960), (186, 16416576),
    (187, 240483831), (188, 27211584), (189, 19608978), (190, 7475904), (191, 14340864), (192, 226862016),
    (193, 30293184), (194, 24813696), (195, 254406528), (196, 33024000), (197, 24813696), (198, 8132352),
    (199, 10812672), (200, 248348736), (201, 26966208), (202, 24813696), (203, 10095168), (211, 84006144),
    (214, 14001024), (215, 16759296), (216, 2793216), (218, 4305024), (219, 717504), (220, 67026450),
    (223, 11171075), (224, 2793216), (226, 2436672), (227, 356544), (230, 2075712), (233, 2243136),
    (235, 1552896), (236, 6867840), (240, 8855616), (241, 5844599), (242, 10812672), (243, 3285312),
    (244, 2680320), (245, 717504), (249, 2829949), (250, 133062), (251, 133062), (261, 4348800),
    (262, 2991744), (263, 4348800), (265, 5066304), (266, 5066304), (267, 1023936), (269, 401280),
    (270, 486336), (271, 85056), (273, 486336), (274, 1741440), (276, 316224), (278, 316224),
    (279, 469440), (282, 316224), (283, 1741440), (284, 85056), (291, 3735936), (294, 3735936),
    (296, 3735936), (300, 3735936), (306, 3735936), (309, 3735936), (310, 905987), (312, 3735936),
    (315, 18394368), (316, 13795776), (317, 9197184), (318, 4598592), (319, 9197184), (320, 4598592),
    (321, 11406336), (322, 34378752), (323, 20377728), (324, 6376704), (325, 3188352), (326, 20377728),
    (327, 6376704), (328, 6376704), (329, 3188352), (330, 33665664), (331, 20021184), (332, 6376704),
    (333, 3188352), (334, 20021184), (335, 6376704), (336, 6376704), (337, 3188352), (338, 31473408),
    (339, 19824576), (340, 8175744), (341, 4087872), (342, 15736704), (343, 4087872), (345, 18391104),
    (346, 1359744), (347, 28923318), (348, 16790244), (349, 4657170), (351, 15032237), (352, 2899163),
    (353, 1141156), (354, 12259776), (356, 74441088), (357, 49627392), (358, 24813696), (360, 54960576),
    (361, 30146880), (362, 35480064), (363, 48437568), (364, 50460672), (365, 33779328), (366, 17097984),
    (367, 8548992), (368, 28249344), (369, 11568000), (370, 6038016), (372, 38683776), (373, 23965248),
    (374, 9246720), (375, 4623360), (376, 22530240), (377, 7811712), (378, 6376704), (379, 2470848),
    (380, 8702400), (381, 9000192), (382, 12235008), (383, 21493824), (384, 12050112), (385, 13670016),
    (386, 22850880), (387, 5314944)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node5_checked : check (⟨[(285, -1)], -1⟩ :: ⟨[(280, 1)], 0⟩ :: ⟨[(224, 1)], 13⟩ :: rows) node5 = true :=
  by decide +kernel

private def node3 : Refutation 314 :=
  .split 285 0 node4 node5

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node3_checked : check (⟨[(280, 1)], 0⟩ :: ⟨[(224, 1)], 13⟩ :: rows) node3 = true :=
  Bool.and_eq_true_iff.mpr ⟨node4_checked, node5_checked⟩

private def node6 : Refutation 314 :=
  (.combination [
    (0, 271302912), (2, 26804544), (3, 3028416), (5, 5314944), (6, 1322688), (8, 4895232),
    (9, 1322688), (10, 790272), (11, 1297728), (12, 6105216), (15, 6105216), (16, 2112960),
    (17, 4017216), (18, 4319808), (19, 3177792), (20, 1322688), (22, 2112960), (24, 8312064),
    (25, 24960), (26, 9135488), (28, 1855104), (29, 2997120), (30, 1346880), (32, 3597504),
    (35, 419712), (37, 1965440), (39, 2620416), (40, 1717440), (41, 1717440), (42, 7452096),
    (43, 6612672), (45, 2645376), (46, 2274816), (48, 4240256), (50, 507456), (52, 3040128),
    (53, 3040128), (54, 12595328), (55, 2645376), (56, 10932480), (57, 2645376), (60, 5314944),
    (62, 8738112), (63, 1052352), (64, 24960), (65, 1322688), (67, 3992256), (68, 532416),
    (69, 3177792), (72, 1322688), (73, 1322688), (75, 7170048), (76, 2645376), (78, 7170048),
    (79, 532416), (80, 1322688), (82, 532416), (83, 2669568), (84, 1855104), (85, 2997120),
    (86, 4895232), (87, 4895232), (88, 24960), (91, 394752), (92, 394752), (95, 10604928),
    (96, 5289984), (98, 3572544), (99, 952128), (100, 24960), (101, 2645376), (103, 1990400),
    (105, 1717440), (106, 1717440), (108, 7984512), (109, 2645376), (110, 7145088), (111, 16453824),
    (112, 15326592), (114, 139904), (115, 139904), (116, 139904), (119, 139904), (120, 139904),
    (122, 1732800), (123, 139904), (124, 139904), (125, 139904), (126, 139904), (127, 1444992),
    (128, 287808), (130, 1732800), (133, 1732800), (134, 1732800), (137, 1732800), (138, 1732800),
    (139, 1732800), (142, 139904), (143, 139904), (144, 139904), (145, 139904), (146, 1732800),
    (147, 139904), (148, 139904), (149, 139904), (150, 139904), (151, 1732800), (152, 1732800),
    (155, 1732800), (156, 1732800), (159, 1732800), (160, 1732800), (161, 1732800), (162, 95201344),
    (163, 15746304), (165, 15746304), (166, 15746304), (167, 264908160), (168, 35795904), (169, 17479104),
    (170, 4969536), (171, 15326592), (172, 227348352), (173, 21652224), (174, 21652224), (175, 10826112),
    (176, 259733760), (177, 39525312), (178, 16453824), (179, 2902976), (180, 12148800), (181, 257429952),
    (182, 35542656), (183, 16034112), (184, 3028416), (185, 15746304), (186, 242629325), (187, 25684169),
    (188, 16225470), (189, 6996480), (190, 15746304), (191, 247019712), (192, 41515200), (193, 39443712),
    (194, 240630336), (195, 25620288), (196, 21652224), (197, 9503424), (198, 15326592), (199, 227348352),
    (200, 21652224), (201, 21652224), (202, 10826112), (203, 1726848), (204, 287808), (205, 1726848),
    (206, 287808), (207, 1726848), (209, 287808), (212, 6763392), (213, 1127232), (214, 1726848),
    (215, 287808), (216, 1726848), (218, 287808), (220, 5084544), (222, 847424), (231, 2767680),
    (233, 2767680), (234, 1142016), (235, 10776768), (237, 1965440), (238, 12423616), (239, 12717888),
    (240, 8342444), (243, 2357568), (248, 279808), (249, 63786), (250, 63786), (251, 5930496),
    (252, 7663296), (256, 202313), (260, 4757568), (262, 3992256), (264, 790272), (267, 507456),
    (269, 2112960), (270, 3177792), (271, 1322688), (272, 790272), (273, 2620416), (277, 532416),
    (279, 532416), (282, 2620416), (283, 3152832), (290, 279808), (291, 1732800), (293, 2012608),
    (295, 279808), (297, 1732800), (299, 2012608), (304, 1732800), (305, 2012608), (306, 1732800),
    (307, 1732800), (308, 2012608), (310, 1732800), (311, 2012608), (313, 7153088), (314, 40099200),
    (315, 27589632), (316, 15080064), (317, 7540032), (318, 20049600), (319, 7540032), (320, 17250240),
    (321, 21652224), (322, 10826112), (325, 10826112), (329, 48397440), (330, 34846592), (331, 21295744),
    (332, 10647872), (333, 24198720), (334, 10647872), (336, 15975104), (337, 45965952), (338, 32960256),
    (339, 19954560), (340, 9977280), (341, 26169600), (342, 13163904), (343, 6373248), (344, 27758976),
    (346, 20690490), (347, 11461500), (348, 2232510), (350, 10345245), (351, 1116255), (353, 21678567),
    (354, 9987358), (355, 166060800), (356, 126617088), (357, 87173376), (358, 47729664), (359, 124545600),
    (360, 85101888), (361, 83030400), (362, 41515200), (363, 29588352), (364, 17439552), (365, 5290752),
    (366, 2645376), (367, 15829056), (368, 3680256), (369, 2069760), (370, 4886592), (371, 21652224),
    (372, 10826112), (375, 10826112), (379, 10800384), (380, 18555840), (381, 28505792), (382, 26856320),
    (383, 22728768), (384, 22548096), (385, 26856320), (386, 9503424)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node6_checked : check (⟨[(280, -1)], -1⟩ :: ⟨[(224, 1)], 13⟩ :: rows) node6 = true :=
  by decide +kernel

private def node2 : Refutation 314 :=
  .split 280 0 node3 node6

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node2_checked : check (⟨[(224, 1)], 13⟩ :: rows) node2 = true :=
  Bool.and_eq_true_iff.mpr ⟨node3_checked, node6_checked⟩

private def node7 : Refutation 314 :=
  (.combination [
    (0, 757932), (1, 1117836), (2, 126972), (7, 158448), (8, 102144), (12, 25020),
    (14, 98628), (15, 102144), (17, 187512), (18, 98628), (19, 102144), (20, 25020),
    (22, 25020), (23, 162492), (25, 162492), (26, 77124), (27, 62460), (28, 187512),
    (30, 39684), (32, 59820), (33, 59820), (36, 88884), (37, 218268), (38, 204288),
    (39, 59820), (40, 59820), (42, 218268), (44, 204288), (46, 95988), (47, 29064),
    (48, 36168), (49, 279456), (50, 223152), (51, 95988), (52, 95988), (53, 125052),
    (54, 36168), (55, 441948), (56, 240456), (61, 200772), (63, 102144), (68, 200772),
    (69, 102144), (77, 183468), (78, 127164), (83, 200772), (84, 289656), (85, 42324),
    (86, 42324), (88, 116124), (89, 42324), (92, 42324), (95, 116124), (97, 42324),
    (98, 25020), (101, 116124), (102, 88884), (103, 42324), (106, 42324), (109, 116124),
    (110, 620496), (111, 458532), (121, 52638), (127, 43596), (129, 52638), (132, 52638),
    (133, 52638), (136, 43596), (137, 43596), (138, 43596), (139, 9042), (140, 9042),
    (145, 52638), (150, 52638), (153, 52638), (154, 52638), (155, 52638), (158, 52638),
    (159, 52638), (160, 52638), (161, 3237084), (162, 430416), (163, 28116), (164, 296568),
    (165, 359976), (166, 8775576), (167, 1667604), (168, 607728), (170, 338764), (171, 3374007),
    (172, 450936), (173, 292701), (174, 98880), (175, 4972824), (176, 875364), (177, 290832),
    (180, 8547876), (181, 1318608), (182, 620496), (183, 126972), (184, 458532), (185, 8347104),
    (186, 1117836), (187, 620496), (188, 126972), (189, 458532), (190, 8853390), (191, 1360932),
    (192, 673134), (193, 8316162), (194, 1244808), (195, 778410), (196, 187344), (197, 423884),
    (198, 8926239), (199, 1244808), (200, 805677), (201, 240456), (202, 803088), (203, 133848),
    (206, 179676), (207, 200772), (208, 63408), (210, 253176), (212, 42196), (213, 870120),
    (214, 145020), (215, 971784), (217, 161964), (220, 763896), (221, 127316), (223, 161964),
    (224, 6384), (225, 92172), (226, 81756), (227, 38012), (229, 34648), (233, 125052),
    (234, 452148), (235, 63294), (236, 125052), (237, 293700), (238, 331560), (239, 331560),
    (240, 458532), (242, 165912), (243, 165438), (245, 16944), (256, 1731), (257, 60504),
    (258, 27267), (259, 11148), (260, 11148), (262, 17304), (263, 113292), (264, 175752),
    (272, 17304), (274, 25020), (275, 37440), (276, 62460), (277, 36168), (281, 17304),
    (283, 17304), (284, 36168), (290, 52638), (291, 9042), (292, 52638), (296, 43596),
    (298, 43596), (306, 52638), (307, 52638), (309, 52638), (310, 52638), (311, 9042),
    (313, 2430912), (314, 1823184), (315, 1215456), (316, 607728), (317, 1215456), (318, 607728),
    (319, 140988), (320, 577524), (321, 383703), (322, 189882), (323, 94941), (324, 288762),
    (325, 94941), (328, 1163328), (329, 872496), (330, 581664), (331, 290832), (332, 581664),
    (333, 290832), (335, 299436), (336, 1720152), (337, 1226628), (338, 733104), (339, 366552),
    (340, 860076), (341, 366552), (343, 261576), (345, 1720152), (346, 1226628), (347, 733104),
    (348, 366552), (349, 1060848), (350, 567324), (351, 401544), (352, 863892), (354, 2692536),
    (355, 2019402), (356, 1346268), (357, 673134), (358, 1790136), (359, 1117002), (360, 887736),
    (361, 1360932), (362, 1989576), (363, 1398510), (364, 807444), (365, 403722), (366, 1098024),
    (367, 506958), (368, 206472), (370, 1779972), (371, 1214751), (372, 649530), (373, 324765),
    (374, 941058), (375, 375837), (376, 102144), (378, 758352), (379, 783480), (380, 1037916),
    (381, 653248), (382, 860076), (383, 1149732), (384, 956636)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node7_checked : check (⟨[(224, -1)], -14⟩ :: rows) node7 = true :=
  by decide +kernel

private def certificate : Refutation 314 :=
  .split 224 13 node2 node7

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
  | false => {7}
  | true => {0, 1, 2, 4, 9, 11, 14}

private def exposures : List (Bool × Q9MonochromaticProfiles.Mask) := [(false, 7), (true, 0), (true, 1), (true, 2), (true, 4), (true, 9), (true, 11), (true, 14)]

private def columns : Vector Q9ProfileRows.Variable 314 :=
  ⟨profileColumns layout exposures, by decide +kernel⟩

private def specs : List Spec := [
  .chosenSum false true,
  .oppositeSum false true,
  .freeSum false false,
  .edgeSum false 0 true,
  .edgeSum false 1 true,
  .edgeSum false 1 false,
  .edgeSum false 2 true,
  .edgeSum false 3 true,
  .chosenDegree false 0 false,
  .oppositeDegree false 0 true,
  .edgeTarget false 0 0,
  .edgeSource false 0 1,
  .edgeSource false 0 2,
  .edgeTarget false 0 2,
  .edgeSource false 0 3,
  .edgeTarget false 1 0,
  .edgeSource false 1 1,
  .edgeSource false 1 2,
  .edgeTarget false 1 3,
  .chosenDegree false 2 true,
  .oppositeDegree false 2 true,
  .oppositeDegree false 2 false,
  .edgeSource false 2 0,
  .edgeTarget false 2 1,
  .edgeSource false 2 2,
  .edgeSource false 2 3,
  .chosenDegree false 3 true,
  .oppositeDegree false 3 false,
  .edgeTarget false 3 0,
  .edgeTarget false 3 3,
  .chosenDegree false 4 true,
  .chosenDegree false 4 false,
  .oppositeDegree false 4 true,
  .oppositeDegree false 4 false,
  .edgeSource false 4 0,
  .edgeSource false 4 1,
  .edgeTarget false 4 2,
  .edgeSource false 4 3,
  .chosenDegree false 5 false,
  .oppositeDegree false 5 true,
  .edgeTarget false 5 0,
  .edgeTarget false 5 2,
  .edgeSource false 5 3,
  .edgeTarget false 5 3,
  .chosenDegree false 6 true,
  .chosenDegree false 6 false,
  .oppositeDegree false 6 false,
  .edgeTarget false 6 1,
  .edgeTarget false 6 2,
  .edgeTarget false 6 3,
  .chosenDegree false 7 false,
  .oppositeDegree false 7 true,
  .edgeTarget false 7 0,
  .edgeTarget false 7 1,
  .edgeTarget false 7 2,
  .edgeTarget false 7 3,
  .chosenDegree false 8 false,
  .oppositeDegree false 8 false,
  .edgeTarget false 8 0,
  .edgeTarget false 8 1,
  .edgeSource false 8 2,
  .edgeTarget false 8 2,
  .edgeTarget false 8 3,
  .chosenDegree false 9 true,
  .chosenDegree false 9 false,
  .edgeSource false 9 0,
  .edgeSource false 9 1,
  .edgeSource false 9 2,
  .edgeTarget false 9 3,
  .chosenDegree false 10 true,
  .chosenDegree false 10 false,
  .oppositeDegree false 10 true,
  .oppositeDegree false 10 false,
  .edgeTarget false 10 0,
  .edgeSource false 10 1,
  .edgeSource false 10 2,
  .edgeTarget false 10 2,
  .edgeTarget false 10 3,
  .chosenDegree false 11 true,
  .oppositeDegree false 11 true,
  .oppositeDegree false 11 false,
  .edgeSource false 11 0,
  .edgeSource false 11 2,
  .edgeSource false 11 3,
  .chosenDegree false 12 true,
  .oppositeDegree false 12 false,
  .edgeSource false 12 0,
  .edgeSource false 12 2,
  .chosenDegree false 13 true,
  .chosenDegree false 13 false,
  .oppositeDegree false 13 true,
  .oppositeDegree false 13 false,
  .edgeSource false 13 0,
  .edgeTarget false 13 0,
  .edgeTarget false 13 2,
  .edgeSource false 13 3,
  .chosenDegree false 14 true,
  .oppositeDegree false 14 false,
  .edgeSource false 14 0,
  .edgeSource false 14 1,
  .edgeSource false 14 2,
  .edgeSource false 14 3,
  .chosenDegree false 15 true,
  .chosenDegree false 15 false,
  .oppositeDegree false 15 true,
  .oppositeDegree false 15 false,
  .edgeTarget false 15 0,
  .edgeTarget false 15 1,
  .edgeTarget false 15 2,
  .chosenSum true true,
  .oppositeSum true true,
  .freeSum true true,
  .edgeSum true 2 false,
  .chosenDegree true 0 false,
  .oppositeDegree true 0 true,
  .edgeTarget true 0 1,
  .edgeTarget true 0 3,
  .chosenDegree true 1 false,
  .oppositeDegree true 1 true,
  .edgeTarget true 1 1,
  .edgeTarget true 1 2,
  .chosenDegree true 2 false,
  .oppositeDegree true 2 true,
  .chosenDegree true 3 false,
  .oppositeDegree true 3 true,
  .edgeSource true 3 2,
  .edgeTarget true 3 2,
  .chosenDegree true 4 true,
  .edgeTarget true 4 0,
  .edgeTarget true 4 1,
  .edgeTarget true 4 3,
  .chosenDegree true 5 true,
  .oppositeDegree true 5 false,
  .chosenDegree true 6 true,
  .oppositeDegree true 6 false,
  .edgeTarget true 6 0,
  .chosenDegree true 7 true,
  .oppositeDegree true 7 false,
  .edgeSource true 7 1,
  .edgeSource true 7 3,
  .chosenDegree true 8 false,
  .oppositeDegree true 8 true,
  .chosenDegree true 9 false,
  .oppositeDegree true 9 true,
  .edgeTarget true 9 2,
  .chosenDegree true 10 false,
  .oppositeDegree true 10 true,
  .chosenDegree true 11 false,
  .oppositeDegree true 11 true,
  .edgeTarget true 11 2,
  .chosenDegree true 12 true,
  .oppositeDegree true 12 false,
  .edgeSource true 12 0,
  .chosenDegree true 13 true,
  .oppositeDegree true 13 false,
  .chosenDegree true 14 true,
  .oppositeDegree true 14 false,
  .edgeTarget true 14 0,
  .chosenDegree true 15 true,
  .oppositeDegree true 15 false,
  .directionSum true,
  .totalCap 0,
  .exposedJoint true 0,
  .totalCap 1,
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
  .totalCap 9,
  .mixedOneHot 10 false,
  .mixedChosen false 10 false,
  .mixedChosen true 10 false,
  .mixedOpposite 10,
  .totalCap 11,
  .mixedOneHot 12 false,
  .mixedChosen false 12 false,
  .mixedChosen true 12 false,
  .mixedOneHot 13 false,
  .mixedChosen false 13 false,
  .mixedChosen true 13 false,
  .mixedOpposite 13,
  .totalCap 14,
  .mixedOneHot 15 false,
  .mixedChosen false 15 false,
  .mixedChosen true 15 false,
  .mixedOpposite 15,
  .exposureLink true 0 3,
  .exposureCap true 0,
  .exposureLink true 1 1,
  .exposureCap true 1,
  .exposureLink true 2 0,
  .exposureLink true 2 2,
  .exposureCap true 2,
  .exposureLink true 4 3,
  .exposureLink true 4 0,
  .exposureLink true 4 1,
  .exposureCap true 4,
  .exposureLink true 9 2,
  .exposureCap true 9,
  .exposureLink true 11 3,
  .exposureLink true 11 2,
  .exposureCap true 11,
  .exposureLink true 14 1,
  .exposureLink true 14 3,
  .exposureLink true 14 0,
  .exposureCap true 14,
  .midpointJoint 7 1 3 2 1,
  .midpointJoint 7 1 5 1 2,
  .midpointJoint 7 2 3 2 0,
  .midpointJoint 7 2 6 0 2,
  .midpointJoint 7 4 5 1 0,
  .midpointJoint 7 4 6 0 1,
  .midpointJoint 7 11 3 2 3,
  .midpointJoint 7 14 6 0 3,
  .crossOpposite false 7 1,
  .crossOpposite false 7 2,
  .crossOpposite false 7 3,
  .mixedFree false 3,
  .receiver false 3,
  .receiver false 5,
  .mixedFree false 6,
  .receiver false 6,
  .receiver false 8,
  .receiver false 10,
  .receiver false 12,
  .mixedFiveFree false 12,
  .receiver false 13,
  .receiver false 15,
  .edgeOverlap true 4 2,
  .crossOpposite true 9 2,
  .edgeOverlap true 9 3,
  .edgeOverlap true 14 2,
  .mixedFree true 10,
  .mixedFiveOpposite true 10,
  .mixedFree true 12,
  .mixedFiveOpposite true 12,
  .mixedFree true 13,
  .exposedFree true 0 3,
  .exposedForeign true 14 0,
  .chosenLowerMixed false 10,
  .chosenLowerMixed true 5,
  .nonneg (.chosen true 7),
  .chosenLowerMixed true 15,
  .nonneg (.opposite false 0),
  .nonneg (.opposite false 1),
  .nonneg (.opposite false 2),
  .nonneg (.opposite false 4),
  .nonneg (.opposite false 9),
  .nonneg (.opposite false 11),
  .nonneg (.opposite true 7),
  .nonneg (.free false 0),
  .nonneg (.free false 1),
  .nonneg (.free false 2),
  .nonneg (.free false 4),
  .nonneg (.free false 9),
  .nonneg (.free false 11),
  .nonneg (.free false 14),
  .nonneg (.edge false 0 1),
  .nonneg (.edge false 2 1),
  .nonneg (.edge false 3 0),
  .nonneg (.edge false 3 1),
  .nonneg (.edge false 5 1),
  .nonneg (.edge false 6 1),
  .nonneg (.edge false 9 1),
  .nonneg (.edge false 11 1),
  .nonneg (.edge false 12 1),
  .nonneg (.edge false 12 3),
  .nonneg (.edge false 15 0),
  .nonneg (.edge false 15 3),
  .nonneg (.edge true 2 1),
  .nonneg (.edge true 3 0),
  .nonneg (.edge true 3 1),
  .nonneg (.edge true 3 3),
  .nonneg (.edge true 4 2),
  .nonneg (.edge true 5 0),
  .nonneg (.edge true 5 1),
  .nonneg (.edge true 5 2),
  .nonneg (.edge true 6 1),
  .nonneg (.edge true 6 2),
  .nonneg (.edge true 6 3),
  .nonneg (.edge true 7 0),
  .nonneg (.edge true 7 1),
  .nonneg (.edge true 7 2),
  .nonneg (.edge true 7 3),
  .nonneg (.edge true 8 0),
  .nonneg (.edge true 8 3),
  .nonneg (.edge true 11 1),
  .nonneg (.edge true 12 1),
  .nonneg (.edge true 12 2),
  .nonneg (.edge true 12 3),
  .nonneg (.edge true 13 0),
  .nonneg (.edge true 13 2),
  .nonneg (.edge true 14 2),
  .nonneg (.edge true 15 0),
  .nonneg (.edge true 15 2),
  .nonneg (.edge true 15 3),
  .directionLower false,
  .nonneg (.mix 3 1 1),
  .nonneg (.mix 3 1 2),
  .nonneg (.mix 3 1 3),
  .nonneg (.mix 3 1 4),
  .nonneg (.mix 3 2 1),
  .nonneg (.mix 3 2 2),
  .nonneg (.mix 3 4 1),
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
  .nonneg (.mix 8 1 1),
  .nonneg (.mix 8 1 2),
  .nonneg (.mix 8 1 3),
  .nonneg (.mix 8 1 4),
  .nonneg (.mix 8 2 1),
  .nonneg (.mix 8 2 2),
  .nonneg (.mix 8 3 1),
  .nonneg (.mix 8 4 1),
  .nonneg (.mix 8 5 1),
  .nonneg (.mix 10 1 1),
  .nonneg (.mix 10 1 2),
  .nonneg (.mix 10 1 3),
  .nonneg (.mix 10 1 4),
  .nonneg (.mix 10 2 1),
  .nonneg (.mix 10 2 2),
  .nonneg (.mix 10 3 1),
  .nonneg (.mix 10 4 1),
  .nonneg (.mix 10 5 1),
  .nonneg (.mix 12 1 1),
  .nonneg (.mix 12 1 2),
  .nonneg (.mix 12 1 3),
  .nonneg (.mix 12 1 4),
  .nonneg (.mix 12 2 1),
  .nonneg (.mix 12 2 2),
  .nonneg (.mix 12 3 1),
  .nonneg (.mix 12 4 1),
  .nonneg (.mix 13 1 1),
  .nonneg (.mix 13 1 2),
  .nonneg (.mix 13 1 3),
  .nonneg (.mix 13 1 4),
  .nonneg (.mix 13 2 1),
  .nonneg (.mix 13 2 2),
  .nonneg (.mix 13 3 1),
  .nonneg (.mix 13 4 1),
  .nonneg (.mix 15 1 1),
  .nonneg (.mix 15 1 2),
  .nonneg (.mix 15 1 3),
  .nonneg (.mix 15 1 4),
  .nonneg (.mix 15 2 1),
  .nonneg (.mix 15 2 2),
  .nonneg (.mix 15 3 1),
  .nonneg (.mix 15 4 1),
  .chosenZero false 0,
  .chosenZero false 1,
  .chosenZero false 2,
  .chosenZero false 4,
  .chosenZero false 9,
  .chosenZero false 11,
  .chosenZero false 14,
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

end Q9DisconnectedEightReplay29
