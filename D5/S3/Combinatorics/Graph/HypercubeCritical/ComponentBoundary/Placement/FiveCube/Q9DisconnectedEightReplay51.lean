/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9DisconnectedEightReplay51
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact integer refutation for a disconnected eight-pure representative. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9IntegerProfileReplay
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9DisconnectedRowCatalogue

-- Generated from disconnected-exact.jsonl line 51 by generate.py.
-- Pure false masks [0, 1, 2, 5] and pure true masks [11, 12, 14, 15].
-- Row comments name the source and its explicit colour, mask and axis arguments.
-- Lean checks the annotations against the exact sparse rows and layout.

/-! Verified row and integer certificates for a transverse orbit representative. -/

set_option autoImplicit false

namespace Q9DisconnectedEightReplay51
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
  -- 4 matrix[3] upper · Q9ProfileRows.edge_sum(false, 0) [equality, left ≤ right]
  ⟨[(96, 1), (100, 1), (104, 1), (108, 1), (112, 1), (116, 1), (120, 1), (124, 1), (128, 1), (132, 1), (136, 1), (140, 1), (144, 1), (148, 1), (152, 1), (156, 1), (224, -1)], 0⟩,
  -- 5 matrix[4] upper · Q9ProfileRows.edge_sum(false, 1) [equality, left ≤ right]
  ⟨[(97, 1), (101, 1), (105, 1), (109, 1), (113, 1), (117, 1), (121, 1), (125, 1), (129, 1), (133, 1), (137, 1), (141, 1), (145, 1), (149, 1), (153, 1), (157, 1), (224, -1)], 0⟩,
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
  -- 12 matrix[18] upper · Q9ProfileRows.edge_target(false, 0, 2)
  ⟨[(36, -1), (98, 1)], 0⟩,
  -- 13 matrix[22] upper · Q9ProfileRows.edge_target(false, 0, 3)
  ⟨[(40, -1), (99, 1)], 0⟩,
  -- 14 matrix[25] upper · Q9ProfileRows.chosen_degree(false, 1) [equality, left ≤ right]
  ⟨[(1, 3), (65, -1), (100, -1), (101, -1), (102, -1), (103, -1)], 0⟩,
  -- 15 matrix[26] lower · Q9ProfileRows.opposite_degree(false, 1) [equality, right ≤ left]
  ⟨[(33, -3), (65, 1), (96, 1), (109, 1), (118, 1), (135, 1)], 0⟩,
  -- 16 matrix[32] upper · Q9ProfileRows.edge_target(false, 1, 1)
  ⟨[(35, -1), (101, 1)], 0⟩,
  -- 17 matrix[36] upper · Q9ProfileRows.edge_target(false, 1, 2)
  ⟨[(37, -1), (102, 1)], 0⟩,
  -- 18 matrix[40] upper · Q9ProfileRows.edge_target(false, 1, 3)
  ⟨[(41, -1), (103, 1)], 0⟩,
  -- 19 matrix[43] lower · Q9ProfileRows.chosen_degree(false, 2) [equality, right ≤ left]
  ⟨[(2, -3), (66, 1), (104, 1), (105, 1), (106, 1), (107, 1)], 0⟩,
  -- 20 matrix[43] upper · Q9ProfileRows.chosen_degree(false, 2) [equality, left ≤ right]
  ⟨[(2, 3), (66, -1), (104, -1), (105, -1), (106, -1), (107, -1)], 0⟩,
  -- 21 matrix[44] lower · Q9ProfileRows.opposite_degree(false, 2) [equality, right ≤ left]
  ⟨[(34, -3), (66, 1), (97, 1), (108, 1), (122, 1), (139, 1)], 0⟩,
  -- 22 matrix[46] upper · Q9ProfileRows.edge_target(false, 2, 0)
  ⟨[(35, -1), (104, 1)], 0⟩,
  -- 23 matrix[54] upper · Q9ProfileRows.edge_target(false, 2, 2)
  ⟨[(38, -1), (106, 1)], 0⟩,
  -- 24 matrix[58] upper · Q9ProfileRows.edge_target(false, 2, 3)
  ⟨[(42, -1), (107, 1)], 0⟩,
  -- 25 matrix[61] lower · Q9ProfileRows.chosen_degree(false, 3) [equality, right ≤ left]
  ⟨[(3, -3), (67, 1), (108, 1), (109, 1), (110, 1), (111, 1)], 0⟩,
  -- 26 matrix[61] upper · Q9ProfileRows.chosen_degree(false, 3) [equality, left ≤ right]
  ⟨[(3, 3), (67, -1), (108, -1), (109, -1), (110, -1), (111, -1)], 0⟩,
  -- 27 matrix[62] lower · Q9ProfileRows.opposite_degree(false, 3) [equality, right ≤ left]
  ⟨[(35, -3), (67, 1), (101, 1), (104, 1), (126, 1), (143, 1)], 0⟩,
  -- 28 matrix[62] upper · Q9ProfileRows.opposite_degree(false, 3) [equality, left ≤ right]
  ⟨[(35, 3), (67, -1), (101, -1), (104, -1), (126, -1), (143, -1)], 0⟩,
  -- 29 matrix[71] upper · Q9ProfileRows.edge_source(false, 3, 2)
  ⟨[(3, -1), (110, 1)], 0⟩,
  -- 30 matrix[72] upper · Q9ProfileRows.edge_target(false, 3, 2)
  ⟨[(39, -1), (110, 1)], 0⟩,
  -- 31 matrix[76] upper · Q9ProfileRows.edge_target(false, 3, 3)
  ⟨[(43, -1), (111, 1)], 0⟩,
  -- 32 matrix[79] lower · Q9ProfileRows.chosen_degree(false, 4) [equality, right ≤ left]
  ⟨[(4, -3), (68, 1), (112, 1), (113, 1), (114, 1), (115, 1)], 0⟩,
  -- 33 matrix[79] upper · Q9ProfileRows.chosen_degree(false, 4) [equality, left ≤ right]
  ⟨[(4, 3), (68, -1), (112, -1), (113, -1), (114, -1), (115, -1)], 0⟩,
  -- 34 matrix[80] lower · Q9ProfileRows.opposite_degree(false, 4) [equality, right ≤ left]
  ⟨[(36, -3), (68, 1), (98, 1), (116, 1), (121, 1), (147, 1)], 0⟩,
  -- 35 matrix[80] upper · Q9ProfileRows.opposite_degree(false, 4) [equality, left ≤ right]
  ⟨[(36, 3), (68, -1), (98, -1), (116, -1), (121, -1), (147, -1)], 0⟩,
  -- 36 matrix[85] upper · Q9ProfileRows.edge_source(false, 4, 1)
  ⟨[(4, -1), (113, 1)], 0⟩,
  -- 37 matrix[86] upper · Q9ProfileRows.edge_target(false, 4, 1)
  ⟨[(38, -1), (113, 1)], 0⟩,
  -- 38 matrix[94] upper · Q9ProfileRows.edge_target(false, 4, 3)
  ⟨[(44, -1), (115, 1)], 0⟩,
  -- 39 matrix[97] lower · Q9ProfileRows.chosen_degree(false, 5) [equality, right ≤ left]
  ⟨[(5, -3), (69, 1), (116, 1), (117, 1), (118, 1), (119, 1)], 0⟩,
  -- 40 matrix[97] upper · Q9ProfileRows.chosen_degree(false, 5) [equality, left ≤ right]
  ⟨[(5, 3), (69, -1), (116, -1), (117, -1), (118, -1), (119, -1)], 0⟩,
  -- 41 matrix[98] lower · Q9ProfileRows.opposite_degree(false, 5) [equality, right ≤ left]
  ⟨[(37, -3), (69, 1), (102, 1), (112, 1), (125, 1), (151, 1)], 0⟩,
  -- 42 matrix[98] upper · Q9ProfileRows.opposite_degree(false, 5) [equality, left ≤ right]
  ⟨[(37, 3), (69, -1), (102, -1), (112, -1), (125, -1), (151, -1)], 0⟩,
  -- 43 matrix[100] upper · Q9ProfileRows.edge_target(false, 5, 0)
  ⟨[(36, -1), (116, 1)], 0⟩,
  -- 44 matrix[104] upper · Q9ProfileRows.edge_target(false, 5, 1)
  ⟨[(39, -1), (117, 1)], 0⟩,
  -- 45 matrix[112] upper · Q9ProfileRows.edge_target(false, 5, 3)
  ⟨[(45, -1), (119, 1)], 0⟩,
  -- 46 matrix[115] lower · Q9ProfileRows.chosen_degree(false, 6) [equality, right ≤ left]
  ⟨[(6, -3), (70, 1), (120, 1), (121, 1), (122, 1), (123, 1)], 0⟩,
  -- 47 matrix[115] upper · Q9ProfileRows.chosen_degree(false, 6) [equality, left ≤ right]
  ⟨[(6, 3), (70, -1), (120, -1), (121, -1), (122, -1), (123, -1)], 0⟩,
  -- 48 matrix[116] lower · Q9ProfileRows.opposite_degree(false, 6) [equality, right ≤ left]
  ⟨[(38, -3), (70, 1), (106, 1), (113, 1), (124, 1), (155, 1)], 0⟩,
  -- 49 matrix[116] upper · Q9ProfileRows.opposite_degree(false, 6) [equality, left ≤ right]
  ⟨[(38, 3), (70, -1), (106, -1), (113, -1), (124, -1), (155, -1)], 0⟩,
  -- 50 matrix[117] upper · Q9ProfileRows.edge_source(false, 6, 0)
  ⟨[(6, -1), (120, 1)], 0⟩,
  -- 51 matrix[133] lower · Q9ProfileRows.chosen_degree(false, 7) [equality, right ≤ left]
  ⟨[(7, -3), (71, 1), (124, 1), (125, 1), (126, 1), (127, 1)], 0⟩,
  -- 52 matrix[133] upper · Q9ProfileRows.chosen_degree(false, 7) [equality, left ≤ right]
  ⟨[(7, 3), (71, -1), (124, -1), (125, -1), (126, -1), (127, -1)], 0⟩,
  -- 53 matrix[134] lower · Q9ProfileRows.opposite_degree(false, 7) [equality, right ≤ left]
  ⟨[(39, -3), (71, 1), (110, 1), (117, 1), (120, 1), (159, 1)], 0⟩,
  -- 54 matrix[134] upper · Q9ProfileRows.opposite_degree(false, 7) [equality, left ≤ right]
  ⟨[(39, 3), (71, -1), (110, -1), (117, -1), (120, -1), (159, -1)], 0⟩,
  -- 55 matrix[148] upper · Q9ProfileRows.edge_target(false, 7, 3)
  ⟨[(47, -1), (127, 1)], 0⟩,
  -- 56 matrix[151] lower · Q9ProfileRows.chosen_degree(false, 8) [equality, right ≤ left]
  ⟨[(8, -3), (72, 1), (128, 1), (129, 1), (130, 1), (131, 1)], 0⟩,
  -- 57 matrix[152] lower · Q9ProfileRows.opposite_degree(false, 8) [equality, right ≤ left]
  ⟨[(40, -3), (72, 1), (99, 1), (132, 1), (137, 1), (146, 1)], 0⟩,
  -- 58 matrix[152] upper · Q9ProfileRows.opposite_degree(false, 8) [equality, left ≤ right]
  ⟨[(40, 3), (72, -1), (99, -1), (132, -1), (137, -1), (146, -1)], 0⟩,
  -- 59 matrix[162] upper · Q9ProfileRows.edge_target(false, 8, 2)
  ⟨[(44, -1), (130, 1)], 0⟩,
  -- 60 matrix[169] lower · Q9ProfileRows.chosen_degree(false, 9) [equality, right ≤ left]
  ⟨[(9, -3), (73, 1), (132, 1), (133, 1), (134, 1), (135, 1)], 0⟩,
  -- 61 matrix[170] lower · Q9ProfileRows.opposite_degree(false, 9) [equality, right ≤ left]
  ⟨[(41, -3), (73, 1), (103, 1), (128, 1), (141, 1), (150, 1)], 0⟩,
  -- 62 matrix[170] upper · Q9ProfileRows.opposite_degree(false, 9) [equality, left ≤ right]
  ⟨[(41, 3), (73, -1), (103, -1), (128, -1), (141, -1), (150, -1)], 0⟩,
  -- 63 matrix[176] upper · Q9ProfileRows.edge_target(false, 9, 1)
  ⟨[(43, -1), (133, 1)], 0⟩,
  -- 64 matrix[187] lower · Q9ProfileRows.chosen_degree(false, 10) [equality, right ≤ left]
  ⟨[(10, -3), (74, 1), (136, 1), (137, 1), (138, 1), (139, 1)], 0⟩,
  -- 65 matrix[187] upper · Q9ProfileRows.chosen_degree(false, 10) [equality, left ≤ right]
  ⟨[(10, 3), (74, -1), (136, -1), (137, -1), (138, -1), (139, -1)], 0⟩,
  -- 66 matrix[188] upper · Q9ProfileRows.opposite_degree(false, 10) [equality, left ≤ right]
  ⟨[(42, 3), (74, -1), (107, -1), (129, -1), (140, -1), (154, -1)], 0⟩,
  -- 67 matrix[190] upper · Q9ProfileRows.edge_target(false, 10, 0)
  ⟨[(43, -1), (136, 1)], 0⟩,
  -- 68 matrix[198] upper · Q9ProfileRows.edge_target(false, 10, 2)
  ⟨[(46, -1), (138, 1)], 0⟩,
  -- 69 matrix[205] lower · Q9ProfileRows.chosen_degree(false, 11) [equality, right ≤ left]
  ⟨[(11, -3), (75, 1), (140, 1), (141, 1), (142, 1), (143, 1)], 0⟩,
  -- 70 matrix[206] upper · Q9ProfileRows.opposite_degree(false, 11) [equality, left ≤ right]
  ⟨[(43, 3), (75, -1), (111, -1), (133, -1), (136, -1), (158, -1)], 0⟩,
  -- 71 matrix[207] upper · Q9ProfileRows.edge_source(false, 11, 0)
  ⟨[(11, -1), (140, 1)], 0⟩,
  -- 72 matrix[211] upper · Q9ProfileRows.edge_source(false, 11, 1)
  ⟨[(11, -1), (141, 1)], 0⟩,
  -- 73 matrix[219] upper · Q9ProfileRows.edge_source(false, 11, 3)
  ⟨[(11, -1), (143, 1)], 0⟩,
  -- 74 matrix[223] lower · Q9ProfileRows.chosen_degree(false, 12) [equality, right ≤ left]
  ⟨[(12, -3), (76, 1), (144, 1), (145, 1), (146, 1), (147, 1)], 0⟩,
  -- 75 matrix[224] lower · Q9ProfileRows.opposite_degree(false, 12) [equality, right ≤ left]
  ⟨[(44, -3), (76, 1), (115, 1), (130, 1), (148, 1), (153, 1)], 0⟩,
  -- 76 matrix[224] upper · Q9ProfileRows.opposite_degree(false, 12) [equality, left ≤ right]
  ⟨[(44, 3), (76, -1), (115, -1), (130, -1), (148, -1), (153, -1)], 0⟩,
  -- 77 matrix[225] upper · Q9ProfileRows.edge_source(false, 12, 0)
  ⟨[(12, -1), (144, 1)], 0⟩,
  -- 78 matrix[233] upper · Q9ProfileRows.edge_source(false, 12, 2)
  ⟨[(12, -1), (146, 1)], 0⟩,
  -- 79 matrix[237] upper · Q9ProfileRows.edge_source(false, 12, 3)
  ⟨[(12, -1), (147, 1)], 0⟩,
  -- 80 matrix[241] lower · Q9ProfileRows.chosen_degree(false, 13) [equality, right ≤ left]
  ⟨[(13, -3), (77, 1), (148, 1), (149, 1), (150, 1), (151, 1)], 0⟩,
  -- 81 matrix[242] lower · Q9ProfileRows.opposite_degree(false, 13) [equality, right ≤ left]
  ⟨[(45, -3), (77, 1), (119, 1), (134, 1), (144, 1), (157, 1)], 0⟩,
  -- 82 matrix[242] upper · Q9ProfileRows.opposite_degree(false, 13) [equality, left ≤ right]
  ⟨[(45, 3), (77, -1), (119, -1), (134, -1), (144, -1), (157, -1)], 0⟩,
  -- 83 matrix[244] upper · Q9ProfileRows.edge_target(false, 13, 0)
  ⟨[(44, -1), (148, 1)], 0⟩,
  -- 84 matrix[255] upper · Q9ProfileRows.edge_source(false, 13, 3)
  ⟨[(13, -1), (151, 1)], 0⟩,
  -- 85 matrix[259] lower · Q9ProfileRows.chosen_degree(false, 14) [equality, right ≤ left]
  ⟨[(14, -3), (78, 1), (152, 1), (153, 1), (154, 1), (155, 1)], 0⟩,
  -- 86 matrix[265] upper · Q9ProfileRows.edge_source(false, 14, 1)
  ⟨[(14, -1), (153, 1)], 0⟩,
  -- 87 matrix[269] upper · Q9ProfileRows.edge_source(false, 14, 2)
  ⟨[(14, -1), (154, 1)], 0⟩,
  -- 88 matrix[273] upper · Q9ProfileRows.edge_source(false, 14, 3)
  ⟨[(14, -1), (155, 1)], 0⟩,
  -- 89 matrix[277] lower · Q9ProfileRows.chosen_degree(false, 15) [equality, right ≤ left]
  ⟨[(15, -3), (79, 1), (156, 1), (157, 1), (158, 1), (159, 1)], 0⟩,
  -- 90 matrix[283] upper · Q9ProfileRows.edge_source(false, 15, 1)
  ⟨[(15, -1), (157, 1)], 0⟩,
  -- 91 matrix[287] upper · Q9ProfileRows.edge_source(false, 15, 2)
  ⟨[(15, -1), (158, 1)], 0⟩,
  -- 92 matrix[291] upper · Q9ProfileRows.edge_source(false, 15, 3)
  ⟨[(15, -1), (159, 1)], 0⟩,
  -- 93 matrix[295] lower · Q9ProfileRows.chosen_sum(true) [equality, right ≤ left]
  ⟨[(16, -1), (17, -1), (18, -1), (19, -1), (20, -1), (21, -1), (22, -1), (23, -1), (24, -1), (25, -1), (26, -1), (27, -1), (28, -1), (29, -1), (30, -1), (31, -1), (225, 3)], 0⟩,
  -- 94 matrix[296] lower · Q9ProfileRows.opposite_sum(true) [equality, right ≤ left]
  ⟨[(48, -1), (49, -1), (50, -1), (51, -1), (52, -1), (53, -1), (54, -1), (55, -1), (56, -1), (57, -1), (58, -1), (59, -1), (60, -1), (61, -1), (62, -1), (63, -1), (225, 3)], 0⟩,
  -- 95 matrix[297] lower · Q9ProfileRows.free_sum(true) [equality, right ≤ left]
  ⟨[(80, -1), (81, -1), (82, -1), (83, -1), (84, -1), (85, -1), (86, -1), (87, -1), (88, -1), (89, -1), (90, -1), (91, -1), (92, -1), (93, -1), (94, -1), (95, -1), (225, 5)], 0⟩,
  -- 96 matrix[298] lower · Q9ProfileRows.edge_sum(true, 0) [equality, right ≤ left]
  ⟨[(160, -1), (164, -1), (168, -1), (172, -1), (176, -1), (180, -1), (184, -1), (188, -1), (192, -1), (196, -1), (200, -1), (204, -1), (208, -1), (212, -1), (216, -1), (220, -1), (225, 1)], 0⟩,
  -- 97 matrix[298] upper · Q9ProfileRows.edge_sum(true, 0) [equality, left ≤ right]
  ⟨[(160, 1), (164, 1), (168, 1), (172, 1), (176, 1), (180, 1), (184, 1), (188, 1), (192, 1), (196, 1), (200, 1), (204, 1), (208, 1), (212, 1), (216, 1), (220, 1), (225, -1)], 0⟩,
  -- 98 matrix[299] lower · Q9ProfileRows.edge_sum(true, 1) [equality, right ≤ left]
  ⟨[(161, -1), (165, -1), (169, -1), (173, -1), (177, -1), (181, -1), (185, -1), (189, -1), (193, -1), (197, -1), (201, -1), (205, -1), (209, -1), (213, -1), (217, -1), (221, -1), (225, 1)], 0⟩,
  -- 99 matrix[300] upper · Q9ProfileRows.edge_sum(true, 2) [equality, left ≤ right]
  ⟨[(162, 1), (166, 1), (170, 1), (174, 1), (178, 1), (182, 1), (186, 1), (190, 1), (194, 1), (198, 1), (202, 1), (206, 1), (210, 1), (214, 1), (218, 1), (222, 1), (225, -1)], 0⟩,
  -- 100 matrix[301] lower · Q9ProfileRows.edge_sum(true, 3) [equality, right ≤ left]
  ⟨[(163, -1), (167, -1), (171, -1), (175, -1), (179, -1), (183, -1), (187, -1), (191, -1), (195, -1), (199, -1), (203, -1), (207, -1), (211, -1), (215, -1), (219, -1), (223, -1), (225, 1)], 0⟩,
  -- 101 matrix[302] lower · Q9ProfileRows.chosen_degree(true, 0) [equality, right ≤ left]
  ⟨[(16, -3), (80, 1), (160, 1), (161, 1), (162, 1), (163, 1)], 0⟩,
  -- 102 matrix[303] upper · Q9ProfileRows.opposite_degree(true, 0) [equality, left ≤ right]
  ⟨[(48, 3), (80, -1), (164, -1), (169, -1), (178, -1), (195, -1)], 0⟩,
  -- 103 matrix[309] upper · Q9ProfileRows.edge_target(true, 0, 1)
  ⟨[(50, -1), (161, 1)], 0⟩,
  -- 104 matrix[312] upper · Q9ProfileRows.edge_source(true, 0, 2)
  ⟨[(16, -1), (162, 1)], 0⟩,
  -- 105 matrix[316] upper · Q9ProfileRows.edge_source(true, 0, 3)
  ⟨[(16, -1), (163, 1)], 0⟩,
  -- 106 matrix[320] lower · Q9ProfileRows.chosen_degree(true, 1) [equality, right ≤ left]
  ⟨[(17, -3), (81, 1), (164, 1), (165, 1), (166, 1), (167, 1)], 0⟩,
  -- 107 matrix[321] upper · Q9ProfileRows.opposite_degree(true, 1) [equality, left ≤ right]
  ⟨[(49, 3), (81, -1), (160, -1), (173, -1), (182, -1), (199, -1)], 0⟩,
  -- 108 matrix[326] upper · Q9ProfileRows.edge_source(true, 1, 1)
  ⟨[(17, -1), (165, 1)], 0⟩,
  -- 109 matrix[330] upper · Q9ProfileRows.edge_source(true, 1, 2)
  ⟨[(17, -1), (166, 1)], 0⟩,
  -- 110 matrix[334] upper · Q9ProfileRows.edge_source(true, 1, 3)
  ⟨[(17, -1), (167, 1)], 0⟩,
  -- 111 matrix[338] lower · Q9ProfileRows.chosen_degree(true, 2) [equality, right ≤ left]
  ⟨[(18, -3), (82, 1), (168, 1), (169, 1), (170, 1), (171, 1)], 0⟩,
  -- 112 matrix[339] upper · Q9ProfileRows.opposite_degree(true, 2) [equality, left ≤ right]
  ⟨[(50, 3), (82, -1), (161, -1), (172, -1), (186, -1), (203, -1)], 0⟩,
  -- 113 matrix[340] upper · Q9ProfileRows.edge_source(true, 2, 0)
  ⟨[(18, -1), (168, 1)], 0⟩,
  -- 114 matrix[348] upper · Q9ProfileRows.edge_source(true, 2, 2)
  ⟨[(18, -1), (170, 1)], 0⟩,
  -- 115 matrix[352] upper · Q9ProfileRows.edge_source(true, 2, 3)
  ⟨[(18, -1), (171, 1)], 0⟩,
  -- 116 matrix[356] lower · Q9ProfileRows.chosen_degree(true, 3) [equality, right ≤ left]
  ⟨[(19, -3), (83, 1), (172, 1), (173, 1), (174, 1), (175, 1)], 0⟩,
  -- 117 matrix[357] upper · Q9ProfileRows.opposite_degree(true, 3) [equality, left ≤ right]
  ⟨[(51, 3), (83, -1), (165, -1), (168, -1), (190, -1), (207, -1)], 0⟩,
  -- 118 matrix[374] lower · Q9ProfileRows.chosen_degree(true, 4) [equality, right ≤ left]
  ⟨[(20, -3), (84, 1), (176, 1), (177, 1), (178, 1), (179, 1)], 0⟩,
  -- 119 matrix[375] upper · Q9ProfileRows.opposite_degree(true, 4) [equality, left ≤ right]
  ⟨[(52, 3), (84, -1), (162, -1), (180, -1), (185, -1), (211, -1)], 0⟩,
  -- 120 matrix[392] lower · Q9ProfileRows.chosen_degree(true, 5) [equality, right ≤ left]
  ⟨[(21, -3), (85, 1), (180, 1), (181, 1), (182, 1), (183, 1)], 0⟩,
  -- 121 matrix[393] upper · Q9ProfileRows.opposite_degree(true, 5) [equality, left ≤ right]
  ⟨[(53, 3), (85, -1), (166, -1), (176, -1), (189, -1), (215, -1)], 0⟩,
  -- 122 matrix[394] upper · Q9ProfileRows.edge_source(true, 5, 0)
  ⟨[(21, -1), (180, 1)], 0⟩,
  -- 123 matrix[398] upper · Q9ProfileRows.edge_source(true, 5, 1)
  ⟨[(21, -1), (181, 1)], 0⟩,
  -- 124 matrix[406] upper · Q9ProfileRows.edge_source(true, 5, 3)
  ⟨[(21, -1), (183, 1)], 0⟩,
  -- 125 matrix[410] lower · Q9ProfileRows.chosen_degree(true, 6) [equality, right ≤ left]
  ⟨[(22, -3), (86, 1), (184, 1), (185, 1), (186, 1), (187, 1)], 0⟩,
  -- 126 matrix[411] upper · Q9ProfileRows.opposite_degree(true, 6) [equality, left ≤ right]
  ⟨[(54, 3), (86, -1), (170, -1), (177, -1), (188, -1), (219, -1)], 0⟩,
  -- 127 matrix[428] lower · Q9ProfileRows.chosen_degree(true, 7) [equality, right ≤ left]
  ⟨[(23, -3), (87, 1), (188, 1), (189, 1), (190, 1), (191, 1)], 0⟩,
  -- 128 matrix[429] upper · Q9ProfileRows.opposite_degree(true, 7) [equality, left ≤ right]
  ⟨[(55, 3), (87, -1), (174, -1), (181, -1), (184, -1), (223, -1)], 0⟩,
  -- 129 matrix[438] upper · Q9ProfileRows.edge_source(true, 7, 2)
  ⟨[(23, -1), (190, 1)], 0⟩,
  -- 130 matrix[439] upper · Q9ProfileRows.edge_target(true, 7, 2)
  ⟨[(51, -1), (190, 1)], 0⟩,
  -- 131 matrix[446] lower · Q9ProfileRows.chosen_degree(true, 8) [equality, right ≤ left]
  ⟨[(24, -3), (88, 1), (192, 1), (193, 1), (194, 1), (195, 1)], 0⟩,
  -- 132 matrix[446] upper · Q9ProfileRows.chosen_degree(true, 8) [equality, left ≤ right]
  ⟨[(24, 3), (88, -1), (192, -1), (193, -1), (194, -1), (195, -1)], 0⟩,
  -- 133 matrix[447] lower · Q9ProfileRows.opposite_degree(true, 8) [equality, right ≤ left]
  ⟨[(56, -3), (88, 1), (163, 1), (196, 1), (201, 1), (210, 1)], 0⟩,
  -- 134 matrix[447] upper · Q9ProfileRows.opposite_degree(true, 8) [equality, left ≤ right]
  ⟨[(56, 3), (88, -1), (163, -1), (196, -1), (201, -1), (210, -1)], 0⟩,
  -- 135 matrix[461] upper · Q9ProfileRows.edge_target(true, 8, 3)
  ⟨[(48, -1), (195, 1)], 0⟩,
  -- 136 matrix[464] lower · Q9ProfileRows.chosen_degree(true, 9) [equality, right ≤ left]
  ⟨[(25, -3), (89, 1), (196, 1), (197, 1), (198, 1), (199, 1)], 0⟩,
  -- 137 matrix[464] upper · Q9ProfileRows.chosen_degree(true, 9) [equality, left ≤ right]
  ⟨[(25, 3), (89, -1), (196, -1), (197, -1), (198, -1), (199, -1)], 0⟩,
  -- 138 matrix[465] lower · Q9ProfileRows.opposite_degree(true, 9) [equality, right ≤ left]
  ⟨[(57, -3), (89, 1), (167, 1), (192, 1), (205, 1), (214, 1)], 0⟩,
  -- 139 matrix[465] upper · Q9ProfileRows.opposite_degree(true, 9) [equality, left ≤ right]
  ⟨[(57, 3), (89, -1), (167, -1), (192, -1), (205, -1), (214, -1)], 0⟩,
  -- 140 matrix[466] upper · Q9ProfileRows.edge_source(true, 9, 0)
  ⟨[(25, -1), (196, 1)], 0⟩,
  -- 141 matrix[479] upper · Q9ProfileRows.edge_target(true, 9, 3)
  ⟨[(49, -1), (199, 1)], 0⟩,
  -- 142 matrix[482] lower · Q9ProfileRows.chosen_degree(true, 10) [equality, right ≤ left]
  ⟨[(26, -3), (90, 1), (200, 1), (201, 1), (202, 1), (203, 1)], 0⟩,
  -- 143 matrix[482] upper · Q9ProfileRows.chosen_degree(true, 10) [equality, left ≤ right]
  ⟨[(26, 3), (90, -1), (200, -1), (201, -1), (202, -1), (203, -1)], 0⟩,
  -- 144 matrix[483] lower · Q9ProfileRows.opposite_degree(true, 10) [equality, right ≤ left]
  ⟨[(58, -3), (90, 1), (171, 1), (193, 1), (204, 1), (218, 1)], 0⟩,
  -- 145 matrix[483] upper · Q9ProfileRows.opposite_degree(true, 10) [equality, left ≤ right]
  ⟨[(58, 3), (90, -1), (171, -1), (193, -1), (204, -1), (218, -1)], 0⟩,
  -- 146 matrix[488] upper · Q9ProfileRows.edge_source(true, 10, 1)
  ⟨[(26, -1), (201, 1)], 0⟩,
  -- 147 matrix[497] upper · Q9ProfileRows.edge_target(true, 10, 3)
  ⟨[(50, -1), (203, 1)], 0⟩,
  -- 148 matrix[500] upper · Q9ProfileRows.chosen_degree(true, 11) [equality, left ≤ right]
  ⟨[(27, 3), (91, -1), (204, -1), (205, -1), (206, -1), (207, -1)], 0⟩,
  -- 149 matrix[501] lower · Q9ProfileRows.opposite_degree(true, 11) [equality, right ≤ left]
  ⟨[(59, -3), (91, 1), (175, 1), (197, 1), (200, 1), (222, 1)], 0⟩,
  -- 150 matrix[503] upper · Q9ProfileRows.edge_target(true, 11, 0)
  ⟨[(58, -1), (204, 1)], 0⟩,
  -- 151 matrix[507] upper · Q9ProfileRows.edge_target(true, 11, 1)
  ⟨[(57, -1), (205, 1)], 0⟩,
  -- 152 matrix[515] upper · Q9ProfileRows.edge_target(true, 11, 3)
  ⟨[(51, -1), (207, 1)], 0⟩,
  -- 153 matrix[518] upper · Q9ProfileRows.chosen_degree(true, 12) [equality, left ≤ right]
  ⟨[(28, 3), (92, -1), (208, -1), (209, -1), (210, -1), (211, -1)], 0⟩,
  -- 154 matrix[519] lower · Q9ProfileRows.opposite_degree(true, 12) [equality, right ≤ left]
  ⟨[(60, -3), (92, 1), (179, 1), (194, 1), (212, 1), (217, 1)], 0⟩,
  -- 155 matrix[521] upper · Q9ProfileRows.edge_target(true, 12, 0)
  ⟨[(61, -1), (208, 1)], 0⟩,
  -- 156 matrix[529] upper · Q9ProfileRows.edge_target(true, 12, 2)
  ⟨[(56, -1), (210, 1)], 0⟩,
  -- 157 matrix[533] upper · Q9ProfileRows.edge_target(true, 12, 3)
  ⟨[(52, -1), (211, 1)], 0⟩,
  -- 158 matrix[536] lower · Q9ProfileRows.chosen_degree(true, 13) [equality, right ≤ left]
  ⟨[(29, -3), (93, 1), (212, 1), (213, 1), (214, 1), (215, 1)], 0⟩,
  -- 159 matrix[536] upper · Q9ProfileRows.chosen_degree(true, 13) [equality, left ≤ right]
  ⟨[(29, 3), (93, -1), (212, -1), (213, -1), (214, -1), (215, -1)], 0⟩,
  -- 160 matrix[537] lower · Q9ProfileRows.opposite_degree(true, 13) [equality, right ≤ left]
  ⟨[(61, -3), (93, 1), (183, 1), (198, 1), (208, 1), (221, 1)], 0⟩,
  -- 161 matrix[537] upper · Q9ProfileRows.opposite_degree(true, 13) [equality, left ≤ right]
  ⟨[(61, 3), (93, -1), (183, -1), (198, -1), (208, -1), (221, -1)], 0⟩,
  -- 162 matrix[547] upper · Q9ProfileRows.edge_target(true, 13, 2)
  ⟨[(57, -1), (214, 1)], 0⟩,
  -- 163 matrix[551] upper · Q9ProfileRows.edge_target(true, 13, 3)
  ⟨[(53, -1), (215, 1)], 0⟩,
  -- 164 matrix[554] upper · Q9ProfileRows.chosen_degree(true, 14) [equality, left ≤ right]
  ⟨[(30, 3), (94, -1), (216, -1), (217, -1), (218, -1), (219, -1)], 0⟩,
  -- 165 matrix[555] lower · Q9ProfileRows.opposite_degree(true, 14) [equality, right ≤ left]
  ⟨[(62, -3), (94, 1), (187, 1), (202, 1), (209, 1), (220, 1)], 0⟩,
  -- 166 matrix[565] upper · Q9ProfileRows.edge_target(true, 14, 2)
  ⟨[(58, -1), (218, 1)], 0⟩,
  -- 167 matrix[569] upper · Q9ProfileRows.edge_target(true, 14, 3)
  ⟨[(54, -1), (219, 1)], 0⟩,
  -- 168 matrix[572] upper · Q9ProfileRows.chosen_degree(true, 15) [equality, left ≤ right]
  ⟨[(31, 3), (95, -1), (220, -1), (221, -1), (222, -1), (223, -1)], 0⟩,
  -- 169 matrix[573] lower · Q9ProfileRows.opposite_degree(true, 15) [equality, right ≤ left]
  ⟨[(63, -3), (95, 1), (191, 1), (206, 1), (213, 1), (216, 1)], 0⟩,
  -- 170 matrix[579] upper · Q9ProfileRows.edge_target(true, 15, 1)
  ⟨[(61, -1), (221, 1)], 0⟩,
  -- 171 matrix[583] upper · Q9ProfileRows.edge_target(true, 15, 2)
  ⟨[(59, -1), (222, 1)], 0⟩,
  -- 172 matrix[587] upper · Q9ProfileRows.edge_target(true, 15, 3)
  ⟨[(55, -1), (223, 1)], 0⟩,
  -- 173 matrix[590] lower · Q9ProfileRows.direction_sum() [equality, right ≤ left]
  ⟨[(224, -1), (225, -1)], -43⟩,
  -- 174 matrix[591] upper · Q9ProfileRows.total_cap(0)
  ⟨[(0, 1), (16, 1), (32, 1), (48, 1)], 17⟩,
  -- 175 matrix[592] upper · Q9ProfileRows.exposed_joint_cap(false, 0)
  ⟨[(0, 2), (16, 2), (32, 1), (48, 1)], 29⟩,
  -- 176 matrix[594] upper · Q9ProfileRows.total_cap(1)
  ⟨[(1, 1), (17, 1), (33, 1), (49, 1)], 17⟩,
  -- 177 matrix[595] upper · Q9ProfileRows.exposed_joint_cap(false, 1)
  ⟨[(1, 2), (17, 2), (33, 1), (49, 1)], 29⟩,
  -- 178 matrix[597] upper · Q9ProfileRows.total_cap(2)
  ⟨[(2, 1), (18, 1), (34, 1), (50, 1)], 17⟩,
  -- 179 matrix[598] upper · Q9ProfileRows.exposed_joint_cap(false, 2)
  ⟨[(2, 2), (18, 2), (34, 1), (50, 1)], 29⟩,
  -- 180 matrix[601] upper · Q9ProfileRows.mixed_one_hot(3) [equality, left ≤ right]
  ⟨[(226, 1), (227, 1), (228, 1), (229, 1), (230, 1), (231, 1), (232, 1), (233, 1), (234, 1), (235, 1)], 1⟩,
  -- 181 matrix[602] upper · Q9ProfileRows.mixed_chosen(false, 3) [equality, left ≤ right]
  ⟨[(3, 1), (226, -1), (227, -1), (228, -1), (229, -1), (230, -1), (231, -2), (232, -2), (233, -3), (234, -4), (235, -5)], 0⟩,
  -- 182 matrix[603] upper · Q9ProfileRows.mixed_chosen(true, 3) [equality, left ≤ right]
  ⟨[(19, 1), (226, -1), (227, -2), (228, -3), (229, -4), (230, -5), (231, -1), (232, -2), (233, -1), (234, -1), (235, -1)], 0⟩,
  -- 183 matrix[604] upper · Q9ProfileRows.mixed_opposite_cap(3)
  ⟨[(35, 1), (51, 1), (226, -15), (227, -14), (228, -13), (229, -11), (230, -9), (231, -14), (232, -13), (233, -13), (234, -11), (235, -9)], 0⟩,
  -- 184 matrix[606] upper · Q9ProfileRows.mixed_one_hot(4) [equality, left ≤ right]
  ⟨[(236, 1), (237, 1), (238, 1), (239, 1), (240, 1), (241, 1), (242, 1), (243, 1), (244, 1), (245, 1)], 1⟩,
  -- 185 matrix[607] upper · Q9ProfileRows.mixed_chosen(false, 4) [equality, left ≤ right]
  ⟨[(4, 1), (236, -1), (237, -1), (238, -1), (239, -1), (240, -1), (241, -2), (242, -2), (243, -3), (244, -4), (245, -5)], 0⟩,
  -- 186 matrix[608] upper · Q9ProfileRows.mixed_chosen(true, 4) [equality, left ≤ right]
  ⟨[(20, 1), (236, -1), (237, -2), (238, -3), (239, -4), (240, -5), (241, -1), (242, -2), (243, -1), (244, -1), (245, -1)], 0⟩,
  -- 187 matrix[609] upper · Q9ProfileRows.mixed_opposite_cap(4)
  ⟨[(36, 1), (52, 1), (236, -15), (237, -14), (238, -13), (239, -11), (240, -9), (241, -14), (242, -13), (243, -13), (244, -11), (245, -9)], 0⟩,
  -- 188 matrix[610] upper · Q9ProfileRows.total_cap(5)
  ⟨[(5, 1), (21, 1), (37, 1), (53, 1)], 17⟩,
  -- 189 matrix[614] upper · Q9ProfileRows.mixed_one_hot(6) [equality, left ≤ right]
  ⟨[(246, 1), (247, 1), (248, 1), (249, 1), (250, 1), (251, 1), (252, 1), (253, 1), (254, 1), (255, 1)], 1⟩,
  -- 190 matrix[615] upper · Q9ProfileRows.mixed_chosen(false, 6) [equality, left ≤ right]
  ⟨[(6, 1), (246, -1), (247, -1), (248, -1), (249, -1), (250, -1), (251, -2), (252, -2), (253, -3), (254, -4), (255, -5)], 0⟩,
  -- 191 matrix[616] upper · Q9ProfileRows.mixed_chosen(true, 6) [equality, left ≤ right]
  ⟨[(22, 1), (246, -1), (247, -2), (248, -3), (249, -4), (250, -5), (251, -1), (252, -2), (253, -1), (254, -1), (255, -1)], 0⟩,
  -- 192 matrix[617] upper · Q9ProfileRows.mixed_opposite_cap(6)
  ⟨[(38, 1), (54, 1), (246, -15), (247, -14), (248, -13), (249, -11), (250, -9), (251, -14), (252, -13), (253, -13), (254, -11), (255, -9)], 0⟩,
  -- 193 matrix[619] upper · Q9ProfileRows.mixed_one_hot(7) [equality, left ≤ right]
  ⟨[(256, 1), (257, 1), (258, 1), (259, 1), (260, 1), (261, 1), (262, 1), (263, 1), (264, 1), (265, 1)], 1⟩,
  -- 194 matrix[620] upper · Q9ProfileRows.mixed_chosen(false, 7) [equality, left ≤ right]
  ⟨[(7, 1), (256, -1), (257, -1), (258, -1), (259, -1), (260, -1), (261, -2), (262, -2), (263, -3), (264, -4), (265, -5)], 0⟩,
  -- 195 matrix[621] upper · Q9ProfileRows.mixed_chosen(true, 7) [equality, left ≤ right]
  ⟨[(23, 1), (256, -1), (257, -2), (258, -3), (259, -4), (260, -5), (261, -1), (262, -2), (263, -1), (264, -1), (265, -1)], 0⟩,
  -- 196 matrix[622] upper · Q9ProfileRows.mixed_opposite_cap(7)
  ⟨[(39, 1), (55, 1), (256, -15), (257, -14), (258, -13), (259, -11), (260, -9), (261, -14), (262, -13), (263, -13), (264, -11), (265, -9)], 0⟩,
  -- 197 matrix[624] upper · Q9ProfileRows.mixed_one_hot(8) [equality, left ≤ right]
  ⟨[(266, 1), (267, 1), (268, 1), (269, 1), (270, 1), (271, 1), (272, 1), (273, 1), (274, 1), (275, 1)], 1⟩,
  -- 198 matrix[625] upper · Q9ProfileRows.mixed_chosen(false, 8) [equality, left ≤ right]
  ⟨[(8, 1), (266, -1), (267, -1), (268, -1), (269, -1), (270, -1), (271, -2), (272, -2), (273, -3), (274, -4), (275, -5)], 0⟩,
  -- 199 matrix[626] upper · Q9ProfileRows.mixed_chosen(true, 8) [equality, left ≤ right]
  ⟨[(24, 1), (266, -1), (267, -2), (268, -3), (269, -4), (270, -5), (271, -1), (272, -2), (273, -1), (274, -1), (275, -1)], 0⟩,
  -- 200 matrix[627] upper · Q9ProfileRows.mixed_opposite_cap(8)
  ⟨[(40, 1), (56, 1), (266, -15), (267, -14), (268, -13), (269, -11), (270, -9), (271, -14), (272, -13), (273, -13), (274, -11), (275, -9)], 0⟩,
  -- 201 matrix[629] upper · Q9ProfileRows.mixed_one_hot(9) [equality, left ≤ right]
  ⟨[(276, 1), (277, 1), (278, 1), (279, 1), (280, 1), (281, 1), (282, 1), (283, 1), (284, 1), (285, 1)], 1⟩,
  -- 202 matrix[630] upper · Q9ProfileRows.mixed_chosen(false, 9) [equality, left ≤ right]
  ⟨[(9, 1), (276, -1), (277, -1), (278, -1), (279, -1), (280, -1), (281, -2), (282, -2), (283, -3), (284, -4), (285, -5)], 0⟩,
  -- 203 matrix[631] upper · Q9ProfileRows.mixed_chosen(true, 9) [equality, left ≤ right]
  ⟨[(25, 1), (276, -1), (277, -2), (278, -3), (279, -4), (280, -5), (281, -1), (282, -2), (283, -1), (284, -1), (285, -1)], 0⟩,
  -- 204 matrix[632] upper · Q9ProfileRows.mixed_opposite_cap(9)
  ⟨[(41, 1), (57, 1), (276, -15), (277, -14), (278, -13), (279, -11), (280, -9), (281, -14), (282, -13), (283, -13), (284, -11), (285, -9)], 0⟩,
  -- 205 matrix[634] upper · Q9ProfileRows.mixed_one_hot(10) [equality, left ≤ right]
  ⟨[(286, 1), (287, 1), (288, 1), (289, 1), (290, 1), (291, 1), (292, 1), (293, 1), (294, 1), (295, 1)], 1⟩,
  -- 206 matrix[635] upper · Q9ProfileRows.mixed_chosen(false, 10) [equality, left ≤ right]
  ⟨[(10, 1), (286, -1), (287, -1), (288, -1), (289, -1), (290, -1), (291, -2), (292, -2), (293, -3), (294, -4), (295, -5)], 0⟩,
  -- 207 matrix[636] upper · Q9ProfileRows.mixed_chosen(true, 10) [equality, left ≤ right]
  ⟨[(26, 1), (286, -1), (287, -2), (288, -3), (289, -4), (290, -5), (291, -1), (292, -2), (293, -1), (294, -1), (295, -1)], 0⟩,
  -- 208 matrix[637] upper · Q9ProfileRows.mixed_opposite_cap(10)
  ⟨[(42, 1), (58, 1), (286, -15), (287, -14), (288, -13), (289, -11), (290, -9), (291, -14), (292, -13), (293, -13), (294, -11), (295, -9)], 0⟩,
  -- 209 matrix[638] upper · Q9ProfileRows.total_cap(11)
  ⟨[(11, 1), (27, 1), (43, 1), (59, 1)], 17⟩,
  -- 210 matrix[639] upper · Q9ProfileRows.exposed_joint_cap(true, 11)
  ⟨[(11, 2), (27, 2), (43, 1), (59, 1)], 29⟩,
  -- 211 matrix[641] upper · Q9ProfileRows.total_cap(12)
  ⟨[(12, 1), (28, 1), (44, 1), (60, 1)], 17⟩,
  -- 212 matrix[642] upper · Q9ProfileRows.exposed_joint_cap(true, 12)
  ⟨[(12, 2), (28, 2), (44, 1), (60, 1)], 29⟩,
  -- 213 matrix[645] upper · Q9ProfileRows.mixed_one_hot(13) [equality, left ≤ right]
  ⟨[(296, 1), (297, 1), (298, 1), (299, 1), (300, 1), (301, 1), (302, 1), (303, 1), (304, 1), (305, 1)], 1⟩,
  -- 214 matrix[646] upper · Q9ProfileRows.mixed_chosen(false, 13) [equality, left ≤ right]
  ⟨[(13, 1), (296, -1), (297, -1), (298, -1), (299, -1), (300, -1), (301, -2), (302, -2), (303, -3), (304, -4), (305, -5)], 0⟩,
  -- 215 matrix[647] upper · Q9ProfileRows.mixed_chosen(true, 13) [equality, left ≤ right]
  ⟨[(29, 1), (296, -1), (297, -2), (298, -3), (299, -4), (300, -5), (301, -1), (302, -2), (303, -1), (304, -1), (305, -1)], 0⟩,
  -- 216 matrix[648] upper · Q9ProfileRows.mixed_opposite_cap(13)
  ⟨[(45, 1), (61, 1), (296, -15), (297, -14), (298, -13), (299, -11), (300, -9), (301, -14), (302, -13), (303, -13), (304, -11), (305, -9)], 0⟩,
  -- 217 matrix[649] upper · Q9ProfileRows.total_cap(14)
  ⟨[(14, 1), (30, 1), (46, 1), (62, 1)], 17⟩,
  -- 218 matrix[650] upper · Q9ProfileRows.exposed_joint_cap(true, 14)
  ⟨[(14, 2), (30, 2), (46, 1), (62, 1)], 29⟩,
  -- 219 matrix[652] upper · Q9ProfileRows.total_cap(15)
  ⟨[(15, 1), (31, 1), (47, 1), (63, 1)], 17⟩,
  -- 220 matrix[653] upper · Q9ProfileRows.exposed_joint_cap(true, 15)
  ⟨[(15, 2), (31, 2), (47, 1), (63, 1)], 29⟩,
  -- 221 matrix[656] upper · Q9ProfileRows.exposure_link(false, 0, 2)
  ⟨[(240, 1), (306, -1)], 0⟩,
  -- 222 matrix[657] upper · Q9ProfileRows.exposure_cap(false, 0)
  ⟨[(0, 1), (306, 6)], 14⟩,
  -- 223 matrix[659] upper · Q9ProfileRows.exposure_link(false, 1, 1)
  ⟨[(230, 1), (307, -1)], 0⟩,
  -- 224 matrix[660] upper · Q9ProfileRows.exposure_cap(false, 1)
  ⟨[(1, 1), (307, 6)], 14⟩,
  -- 225 matrix[662] upper · Q9ProfileRows.exposure_link(false, 2, 0)
  ⟨[(230, 1), (308, -1)], 0⟩,
  -- 226 matrix[663] upper · Q9ProfileRows.exposure_link(false, 2, 2)
  ⟨[(250, 1), (308, -1)], 0⟩,
  -- 227 matrix[664] upper · Q9ProfileRows.exposure_cap(false, 2)
  ⟨[(2, 1), (308, 6)], 14⟩,
  -- 228 matrix[667] upper · Q9ProfileRows.exposure_link(false, 5, 1)
  ⟨[(260, 1), (309, -1)], 0⟩,
  -- 229 matrix[668] upper · Q9ProfileRows.exposure_cap(false, 5)
  ⟨[(5, 1), (309, 6)], 14⟩,
  -- 230 matrix[669] upper · Q9ProfileRows.exposure_link(true, 11, 1)
  ⟨[(285, 1), (310, -1)], 0⟩,
  -- 231 matrix[671] upper · Q9ProfileRows.exposure_link(true, 11, 3)
  ⟨[(235, 1), (310, -1)], 0⟩,
  -- 232 matrix[672] upper · Q9ProfileRows.exposure_cap(true, 11)
  ⟨[(27, 1), (310, 6)], 14⟩,
  -- 233 matrix[673] upper · Q9ProfileRows.exposure_link(true, 12, 2)
  ⟨[(275, 1), (311, -1)], 0⟩,
  -- 234 matrix[676] upper · Q9ProfileRows.exposure_cap(true, 12)
  ⟨[(28, 1), (311, 6)], 14⟩,
  -- 235 matrix[677] upper · Q9ProfileRows.exposure_link(true, 14, 2)
  ⟨[(295, 1), (312, -1)], 0⟩,
  -- 236 matrix[678] upper · Q9ProfileRows.exposure_link(true, 14, 3)
  ⟨[(255, 1), (312, -1)], 0⟩,
  -- 237 matrix[679] upper · Q9ProfileRows.exposure_cap(true, 14)
  ⟨[(30, 1), (312, 6)], 14⟩,
  -- 238 matrix[680] upper · Q9ProfileRows.exposure_link(true, 15, 1)
  ⟨[(305, 1), (313, -1)], 0⟩,
  -- 239 matrix[682] upper · Q9ProfileRows.exposure_cap(true, 15)
  ⟨[(31, 1), (313, 6)], 14⟩,
  -- 240 matrix[686] upper · Q9ProfileRows.midpoint_caps.1(1, 11, 3, 1, 3)
  ⟨[(1, 1), (27, 1), (35, 1), (51, 1)], 32⟩,
  -- 241 matrix[695] upper · Q9ProfileRows.midpoint_caps.2(0, 12, 8, 3, 2)
  ⟨[(0, 2), (8, 2), (12, 2), (16, 2), (24, 2), (28, 2), (32, 1), (40, 1), (44, 1), (48, 1), (56, 1), (60, 1)], 76⟩,
  -- 242 matrix[696] upper · Q9ProfileRows.midpoint_caps.2(0, 12, 4, 2, 3)
  ⟨[(0, 2), (4, 2), (12, 2), (16, 2), (20, 2), (28, 2), (32, 1), (36, 1), (44, 1), (48, 1), (52, 1), (60, 1)], 76⟩,
  -- 243 matrix[697] upper · Q9ProfileRows.midpoint_caps.2(1, 11, 9, 3, 1)
  ⟨[(1, 2), (9, 2), (11, 2), (17, 2), (25, 2), (27, 2), (33, 1), (41, 1), (43, 1), (49, 1), (57, 1), (59, 1)], 76⟩,
  -- 244 matrix[698] upper · Q9ProfileRows.midpoint_caps.2(1, 11, 3, 1, 3)
  ⟨[(1, 2), (3, 2), (11, 2), (17, 2), (19, 2), (27, 2), (33, 1), (35, 1), (43, 1), (49, 1), (51, 1), (59, 1)], 76⟩,
  -- 245 matrix[699] upper · Q9ProfileRows.midpoint_caps.2(2, 11, 10, 3, 0)
  ⟨[(2, 2), (10, 2), (11, 2), (18, 2), (26, 2), (27, 2), (34, 1), (42, 1), (43, 1), (50, 1), (58, 1), (59, 1)], 76⟩,
  -- 246 matrix[701] upper · Q9ProfileRows.midpoint_caps.2(2, 14, 10, 3, 2)
  ⟨[(2, 2), (10, 2), (14, 2), (18, 2), (26, 2), (30, 2), (34, 1), (42, 1), (46, 1), (50, 1), (58, 1), (62, 1)], 76⟩,
  -- 247 matrix[702] upper · Q9ProfileRows.midpoint_caps.2(2, 14, 6, 2, 3)
  ⟨[(2, 2), (6, 2), (14, 2), (18, 2), (22, 2), (30, 2), (34, 1), (38, 1), (46, 1), (50, 1), (54, 1), (62, 1)], 76⟩,
  -- 248 matrix[705] upper · Q9ProfileRows.midpoint_caps.2(5, 15, 13, 3, 1)
  ⟨[(5, 2), (13, 2), (15, 2), (21, 2), (29, 2), (31, 2), (37, 1), (45, 1), (47, 1), (53, 1), (61, 1), (63, 1)], 76⟩,
  -- 249 matrix[707] upper · Q9ProfileRows.edge_overlap(false, 0, 0)
  ⟨[(0, 1), (33, 1), (96, -1)], 16⟩,
  -- 250 matrix[724] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 1, 1)
  ⟨[(1, 1), (51, 1)], 16⟩,
  -- 251 matrix[739] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 2, 2)
  ⟨[(2, 1), (54, 1)], 16⟩,
  -- 252 matrix[772] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 5, 1)
  ⟨[(5, 1), (55, 1)], 16⟩,
  -- 253 matrix[778] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 5, 3)
  ⟨[(5, 1), (61, 1)], 16⟩,
  -- 254 matrix[899] upper · Q9ProfileRows.mixed_free_selector(false, 3)
  ⟨[(3, -3), (67, 1), (235, 3)], 0⟩,
  -- 255 matrix[902] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 3)
  ⟨[(35, 2), (67, -1), (235, 32)], 32⟩,
  -- 256 matrix[907] upper · Q9ProfileRows.mixed_free_selector(false, 6)
  ⟨[(6, -3), (70, 1), (255, 3)], 0⟩,
  -- 257 matrix[910] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 6)
  ⟨[(38, 2), (70, -1), (255, 32)], 32⟩,
  -- 258 matrix[911] upper · Q9ProfileRows.mixed_free_selector(false, 7)
  ⟨[(7, -3), (71, 1), (265, 3)], 0⟩,
  -- 259 matrix[915] upper · Q9ProfileRows.mixed_free_selector(false, 8)
  ⟨[(8, -3), (72, 1), (275, 3)], 0⟩,
  -- 260 matrix[918] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 8)
  ⟨[(40, 2), (72, -1), (275, 32)], 32⟩,
  -- 261 matrix[919] upper · Q9ProfileRows.mixed_free_selector(false, 9)
  ⟨[(9, -3), (73, 1), (285, 3)], 0⟩,
  -- 262 matrix[922] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 9)
  ⟨[(41, 2), (73, -1), (285, 32)], 32⟩,
  -- 263 matrix[923] upper · Q9ProfileRows.mixed_free_selector(false, 10)
  ⟨[(10, -3), (74, 1), (295, 3)], 0⟩,
  -- 264 matrix[924] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 10)
  ⟨[(58, 1), (286, -9), (287, -9), (288, -9), (289, -9), (290, -9), (291, -8), (292, -8), (293, -7), (294, -3), (295, -3)], 0⟩,
  -- 265 matrix[928] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 13)
  ⟨[(61, 1), (296, -9), (297, -9), (298, -9), (299, -9), (300, -9), (301, -8), (302, -8), (303, -7), (304, -3), (305, -3)], 0⟩,
  -- 266 matrix[1078] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 11, 1)
  ⟨[(27, 1), (41, 1)], 16⟩,
  -- 267 matrix[1084] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 11, 3)
  ⟨[(27, 1), (35, 1)], 16⟩,
  -- 268 matrix[1087] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 12, 0)
  ⟨[(28, 1), (45, 1)], 16⟩,
  -- 269 matrix[1093] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 12, 2)
  ⟨[(28, 1), (40, 1)], 16⟩,
  -- 270 matrix[1096] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 12, 3)
  ⟨[(28, 1), (36, 1)], 16⟩,
  -- 271 matrix[1117] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 14, 2)
  ⟨[(30, 1), (42, 1)], 16⟩,
  -- 272 matrix[1120] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 14, 3)
  ⟨[(30, 1), (38, 1)], 16⟩,
  -- 273 matrix[1126] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 15, 1)
  ⟨[(31, 1), (45, 1)], 16⟩,
  -- 274 matrix[1132] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 15, 3)
  ⟨[(31, 1), (39, 1)], 16⟩,
  -- 275 matrix[1133] upper · Q9ProfileRows.mixed_free_selector(true, 3)
  ⟨[(19, -3), (83, 1), (230, 3)], 0⟩,
  -- 276 matrix[1134] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 3)
  ⟨[(35, 1), (226, -9), (227, -8), (228, -7), (229, -3), (230, -3), (231, -9), (232, -8), (233, -9), (234, -9), (235, -9)], 0⟩,
  -- 277 matrix[1138] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 4)
  ⟨[(36, 1), (236, -9), (237, -8), (238, -7), (239, -3), (240, -3), (241, -9), (242, -8), (243, -9), (244, -9), (245, -9)], 0⟩,
  -- 278 matrix[1142] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 6)
  ⟨[(38, 1), (246, -9), (247, -8), (248, -7), (249, -3), (250, -3), (251, -9), (252, -8), (253, -9), (254, -9), (255, -9)], 0⟩,
  -- 279 matrix[1145] upper · Q9ProfileRows.mixed_free_selector(true, 7)
  ⟨[(23, -3), (87, 1), (260, 3)], 0⟩,
  -- 280 matrix[1146] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 7)
  ⟨[(39, 1), (256, -9), (257, -8), (258, -7), (259, -3), (260, -3), (261, -9), (262, -8), (263, -9), (264, -9), (265, -9)], 0⟩,
  -- 281 matrix[1148] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 7)
  ⟨[(55, 2), (87, -1), (260, 32)], 32⟩,
  -- 282 matrix[1149] upper · Q9ProfileRows.mixed_free_selector(true, 8)
  ⟨[(24, -3), (88, 1), (270, 3)], 0⟩,
  -- 283 matrix[1161] upper · Q9ProfileRows.mixed_free_selector(true, 13)
  ⟨[(29, -3), (93, 1), (300, 3)], 0⟩,
  -- 284 matrix[1169] upper · Q9ProfileRows.opposite_zero_of_mixed_degree_le_two(true, 14)
  ⟨[(46, 1)], 0⟩,
  -- 285 matrix[1172] upper · Q9ProfileRows.opposite_zero_of_mixed_degree_le_two(true, 15)
  ⟨[(47, 1)], 0⟩,
  -- 286 root lower column 6 · Q9ProfileRows.chosen_lower_mixed for .chosen false 6
  ⟨[(6, -1)], -1⟩,
  -- 287 root lower column 7 · Q9ProfileRows.chosen_lower_mixed for .chosen false 7
  ⟨[(7, -1)], -1⟩,
  -- 288 root lower column 24 · Q9ProfileRows.chosen_lower_mixed for .chosen true 8
  ⟨[(24, -1)], -1⟩,
  -- 289 root lower column 25 · Q9ProfileRows.chosen_lower_mixed for .chosen true 9
  ⟨[(25, -1)], -1⟩,
  -- 290 root lower column 26 · Q9ProfileRows.chosen_lower_mixed for .chosen true 10
  ⟨[(26, -1)], -1⟩,
  -- 291 root lower column 43 · Q9ProfileRows.eval_nonneg for .opposite false 11
  ⟨[(43, -1)], 0⟩,
  -- 292 root lower column 44 · Q9ProfileRows.eval_nonneg for .opposite false 12
  ⟨[(44, -1)], 0⟩,
  -- 293 root lower column 46 · Q9ProfileRows.eval_nonneg for .opposite false 14
  ⟨[(46, -1)], 0⟩,
  -- 294 root lower column 47 · Q9ProfileRows.eval_nonneg for .opposite false 15
  ⟨[(47, -1)], 0⟩,
  -- 295 root lower column 48 · Q9ProfileRows.eval_nonneg for .opposite true 0
  ⟨[(48, -1)], 0⟩,
  -- 296 root lower column 49 · Q9ProfileRows.eval_nonneg for .opposite true 1
  ⟨[(49, -1)], 0⟩,
  -- 297 root lower column 50 · Q9ProfileRows.eval_nonneg for .opposite true 2
  ⟨[(50, -1)], 0⟩,
  -- 298 root lower column 53 · Q9ProfileRows.eval_nonneg for .opposite true 5
  ⟨[(53, -1)], 0⟩,
  -- 299 root lower column 105 · Q9ProfileRows.eval_nonneg for .edge false 2 1
  ⟨[(105, -1)], 0⟩,
  -- 300 root lower column 108 · Q9ProfileRows.eval_nonneg for .edge false 3 0
  ⟨[(108, -1)], 0⟩,
  -- 301 root lower column 109 · Q9ProfileRows.eval_nonneg for .edge false 3 1
  ⟨[(109, -1)], 0⟩,
  -- 302 root lower column 111 · Q9ProfileRows.eval_nonneg for .edge false 3 3
  ⟨[(111, -1)], 0⟩,
  -- 303 root lower column 112 · Q9ProfileRows.eval_nonneg for .edge false 4 0
  ⟨[(112, -1)], 0⟩,
  -- 304 root lower column 114 · Q9ProfileRows.eval_nonneg for .edge false 4 2
  ⟨[(114, -1)], 0⟩,
  -- 305 root lower column 115 · Q9ProfileRows.eval_nonneg for .edge false 4 3
  ⟨[(115, -1)], 0⟩,
  -- 306 root lower column 118 · Q9ProfileRows.eval_nonneg for .edge false 5 2
  ⟨[(118, -1)], 0⟩,
  -- 307 root lower column 119 · Q9ProfileRows.eval_nonneg for .edge false 5 3
  ⟨[(119, -1)], 0⟩,
  -- 308 root lower column 121 · Q9ProfileRows.eval_nonneg for .edge false 6 1
  ⟨[(121, -1)], 0⟩,
  -- 309 root lower column 122 · Q9ProfileRows.eval_nonneg for .edge false 6 2
  ⟨[(122, -1)], 0⟩,
  -- 310 root lower column 123 · Q9ProfileRows.eval_nonneg for .edge false 6 3
  ⟨[(123, -1)], 0⟩,
  -- 311 root lower column 125 · Q9ProfileRows.eval_nonneg for .edge false 7 1
  ⟨[(125, -1)], 0⟩,
  -- 312 root lower column 126 · Q9ProfileRows.eval_nonneg for .edge false 7 2
  ⟨[(126, -1)], 0⟩,
  -- 313 root lower column 127 · Q9ProfileRows.eval_nonneg for .edge false 7 3
  ⟨[(127, -1)], 0⟩,
  -- 314 root lower column 130 · Q9ProfileRows.eval_nonneg for .edge false 8 2
  ⟨[(130, -1)], 0⟩,
  -- 315 root lower column 131 · Q9ProfileRows.eval_nonneg for .edge false 8 3
  ⟨[(131, -1)], 0⟩,
  -- 316 root lower column 133 · Q9ProfileRows.eval_nonneg for .edge false 9 1
  ⟨[(133, -1)], 0⟩,
  -- 317 root lower column 135 · Q9ProfileRows.eval_nonneg for .edge false 9 3
  ⟨[(135, -1)], 0⟩,
  -- 318 root lower column 136 · Q9ProfileRows.eval_nonneg for .edge false 10 0
  ⟨[(136, -1)], 0⟩,
  -- 319 root lower column 137 · Q9ProfileRows.eval_nonneg for .edge false 10 1
  ⟨[(137, -1)], 0⟩,
  -- 320 root lower column 138 · Q9ProfileRows.eval_nonneg for .edge false 10 2
  ⟨[(138, -1)], 0⟩,
  -- 321 root lower column 139 · Q9ProfileRows.eval_nonneg for .edge false 10 3
  ⟨[(139, -1)], 0⟩,
  -- 322 root lower column 140 · Q9ProfileRows.eval_nonneg for .edge false 11 0
  ⟨[(140, -1)], 0⟩,
  -- 323 root lower column 141 · Q9ProfileRows.eval_nonneg for .edge false 11 1
  ⟨[(141, -1)], 0⟩,
  -- 324 root lower column 142 · Q9ProfileRows.eval_nonneg for .edge false 11 2
  ⟨[(142, -1)], 0⟩,
  -- 325 root lower column 143 · Q9ProfileRows.eval_nonneg for .edge false 11 3
  ⟨[(143, -1)], 0⟩,
  -- 326 root lower column 144 · Q9ProfileRows.eval_nonneg for .edge false 12 0
  ⟨[(144, -1)], 0⟩,
  -- 327 root lower column 145 · Q9ProfileRows.eval_nonneg for .edge false 12 1
  ⟨[(145, -1)], 0⟩,
  -- 328 root lower column 146 · Q9ProfileRows.eval_nonneg for .edge false 12 2
  ⟨[(146, -1)], 0⟩,
  -- 329 root lower column 147 · Q9ProfileRows.eval_nonneg for .edge false 12 3
  ⟨[(147, -1)], 0⟩,
  -- 330 root lower column 148 · Q9ProfileRows.eval_nonneg for .edge false 13 0
  ⟨[(148, -1)], 0⟩,
  -- 331 root lower column 149 · Q9ProfileRows.eval_nonneg for .edge false 13 1
  ⟨[(149, -1)], 0⟩,
  -- 332 root lower column 150 · Q9ProfileRows.eval_nonneg for .edge false 13 2
  ⟨[(150, -1)], 0⟩,
  -- 333 root lower column 151 · Q9ProfileRows.eval_nonneg for .edge false 13 3
  ⟨[(151, -1)], 0⟩,
  -- 334 root lower column 152 · Q9ProfileRows.eval_nonneg for .edge false 14 0
  ⟨[(152, -1)], 0⟩,
  -- 335 root lower column 153 · Q9ProfileRows.eval_nonneg for .edge false 14 1
  ⟨[(153, -1)], 0⟩,
  -- 336 root lower column 154 · Q9ProfileRows.eval_nonneg for .edge false 14 2
  ⟨[(154, -1)], 0⟩,
  -- 337 root lower column 155 · Q9ProfileRows.eval_nonneg for .edge false 14 3
  ⟨[(155, -1)], 0⟩,
  -- 338 root lower column 156 · Q9ProfileRows.eval_nonneg for .edge false 15 0
  ⟨[(156, -1)], 0⟩,
  -- 339 root lower column 157 · Q9ProfileRows.eval_nonneg for .edge false 15 1
  ⟨[(157, -1)], 0⟩,
  -- 340 root lower column 158 · Q9ProfileRows.eval_nonneg for .edge false 15 2
  ⟨[(158, -1)], 0⟩,
  -- 341 root lower column 159 · Q9ProfileRows.eval_nonneg for .edge false 15 3
  ⟨[(159, -1)], 0⟩,
  -- 342 root lower column 160 · Q9ProfileRows.eval_nonneg for .edge true 0 0
  ⟨[(160, -1)], 0⟩,
  -- 343 root lower column 162 · Q9ProfileRows.eval_nonneg for .edge true 0 2
  ⟨[(162, -1)], 0⟩,
  -- 344 root lower column 164 · Q9ProfileRows.eval_nonneg for .edge true 1 0
  ⟨[(164, -1)], 0⟩,
  -- 345 root lower column 166 · Q9ProfileRows.eval_nonneg for .edge true 1 2
  ⟨[(166, -1)], 0⟩,
  -- 346 root lower column 169 · Q9ProfileRows.eval_nonneg for .edge true 2 1
  ⟨[(169, -1)], 0⟩,
  -- 347 root lower column 170 · Q9ProfileRows.eval_nonneg for .edge true 2 2
  ⟨[(170, -1)], 0⟩,
  -- 348 root lower column 172 · Q9ProfileRows.eval_nonneg for .edge true 3 0
  ⟨[(172, -1)], 0⟩,
  -- 349 root lower column 173 · Q9ProfileRows.eval_nonneg for .edge true 3 1
  ⟨[(173, -1)], 0⟩,
  -- 350 root lower column 174 · Q9ProfileRows.eval_nonneg for .edge true 3 2
  ⟨[(174, -1)], 0⟩,
  -- 351 root lower column 176 · Q9ProfileRows.eval_nonneg for .edge true 4 0
  ⟨[(176, -1)], 0⟩,
  -- 352 root lower column 178 · Q9ProfileRows.eval_nonneg for .edge true 4 2
  ⟨[(178, -1)], 0⟩,
  -- 353 root lower column 182 · Q9ProfileRows.eval_nonneg for .edge true 5 2
  ⟨[(182, -1)], 0⟩,
  -- 354 root lower column 186 · Q9ProfileRows.eval_nonneg for .edge true 6 2
  ⟨[(186, -1)], 0⟩,
  -- 355 root lower column 188 · Q9ProfileRows.eval_nonneg for .edge true 7 0
  ⟨[(188, -1)], 0⟩,
  -- 356 root lower column 189 · Q9ProfileRows.eval_nonneg for .edge true 7 1
  ⟨[(189, -1)], 0⟩,
  -- 357 root lower column 192 · Q9ProfileRows.eval_nonneg for .edge true 8 0
  ⟨[(192, -1)], 0⟩,
  -- 358 root lower column 194 · Q9ProfileRows.eval_nonneg for .edge true 8 2
  ⟨[(194, -1)], 0⟩,
  -- 359 root lower column 195 · Q9ProfileRows.eval_nonneg for .edge true 8 3
  ⟨[(195, -1)], 0⟩,
  -- 360 root lower column 196 · Q9ProfileRows.eval_nonneg for .edge true 9 0
  ⟨[(196, -1)], 0⟩,
  -- 361 root lower column 197 · Q9ProfileRows.eval_nonneg for .edge true 9 1
  ⟨[(197, -1)], 0⟩,
  -- 362 root lower column 198 · Q9ProfileRows.eval_nonneg for .edge true 9 2
  ⟨[(198, -1)], 0⟩,
  -- 363 root lower column 199 · Q9ProfileRows.eval_nonneg for .edge true 9 3
  ⟨[(199, -1)], 0⟩,
  -- 364 root lower column 200 · Q9ProfileRows.eval_nonneg for .edge true 10 0
  ⟨[(200, -1)], 0⟩,
  -- 365 root lower column 202 · Q9ProfileRows.eval_nonneg for .edge true 10 2
  ⟨[(202, -1)], 0⟩,
  -- 366 root lower column 203 · Q9ProfileRows.eval_nonneg for .edge true 10 3
  ⟨[(203, -1)], 0⟩,
  -- 367 root lower column 206 · Q9ProfileRows.eval_nonneg for .edge true 11 2
  ⟨[(206, -1)], 0⟩,
  -- 368 root lower column 212 · Q9ProfileRows.eval_nonneg for .edge true 13 0
  ⟨[(212, -1)], 0⟩,
  -- 369 root lower column 213 · Q9ProfileRows.eval_nonneg for .edge true 13 1
  ⟨[(213, -1)], 0⟩,
  -- 370 root lower column 215 · Q9ProfileRows.eval_nonneg for .edge true 13 3
  ⟨[(215, -1)], 0⟩,
  -- 371 root lower column 220 · Q9ProfileRows.eval_nonneg for .edge true 15 0
  ⟨[(220, -1)], 0⟩,
  -- 372 root lower column 226 · Q9ProfileRows.eval_nonneg for .mix 3 1 1
  ⟨[(226, -1)], 0⟩,
  -- 373 root lower column 227 · Q9ProfileRows.eval_nonneg for .mix 3 1 2
  ⟨[(227, -1)], 0⟩,
  -- 374 root lower column 228 · Q9ProfileRows.eval_nonneg for .mix 3 1 3
  ⟨[(228, -1)], 0⟩,
  -- 375 root lower column 229 · Q9ProfileRows.eval_nonneg for .mix 3 1 4
  ⟨[(229, -1)], 0⟩,
  -- 376 root lower column 231 · Q9ProfileRows.eval_nonneg for .mix 3 2 1
  ⟨[(231, -1)], 0⟩,
  -- 377 root lower column 232 · Q9ProfileRows.eval_nonneg for .mix 3 2 2
  ⟨[(232, -1)], 0⟩,
  -- 378 root lower column 233 · Q9ProfileRows.eval_nonneg for .mix 3 3 1
  ⟨[(233, -1)], 0⟩,
  -- 379 root lower column 234 · Q9ProfileRows.eval_nonneg for .mix 3 4 1
  ⟨[(234, -1)], 0⟩,
  -- 380 root lower column 236 · Q9ProfileRows.eval_nonneg for .mix 4 1 1
  ⟨[(236, -1)], 0⟩,
  -- 381 root lower column 237 · Q9ProfileRows.eval_nonneg for .mix 4 1 2
  ⟨[(237, -1)], 0⟩,
  -- 382 root lower column 238 · Q9ProfileRows.eval_nonneg for .mix 4 1 3
  ⟨[(238, -1)], 0⟩,
  -- 383 root lower column 239 · Q9ProfileRows.eval_nonneg for .mix 4 1 4
  ⟨[(239, -1)], 0⟩,
  -- 384 root lower column 241 · Q9ProfileRows.eval_nonneg for .mix 4 2 1
  ⟨[(241, -1)], 0⟩,
  -- 385 root lower column 242 · Q9ProfileRows.eval_nonneg for .mix 4 2 2
  ⟨[(242, -1)], 0⟩,
  -- 386 root lower column 243 · Q9ProfileRows.eval_nonneg for .mix 4 3 1
  ⟨[(243, -1)], 0⟩,
  -- 387 root lower column 244 · Q9ProfileRows.eval_nonneg for .mix 4 4 1
  ⟨[(244, -1)], 0⟩,
  -- 388 root lower column 246 · Q9ProfileRows.eval_nonneg for .mix 6 1 1
  ⟨[(246, -1)], 0⟩,
  -- 389 root lower column 247 · Q9ProfileRows.eval_nonneg for .mix 6 1 2
  ⟨[(247, -1)], 0⟩,
  -- 390 root lower column 248 · Q9ProfileRows.eval_nonneg for .mix 6 1 3
  ⟨[(248, -1)], 0⟩,
  -- 391 root lower column 249 · Q9ProfileRows.eval_nonneg for .mix 6 1 4
  ⟨[(249, -1)], 0⟩,
  -- 392 root lower column 251 · Q9ProfileRows.eval_nonneg for .mix 6 2 1
  ⟨[(251, -1)], 0⟩,
  -- 393 root lower column 252 · Q9ProfileRows.eval_nonneg for .mix 6 2 2
  ⟨[(252, -1)], 0⟩,
  -- 394 root lower column 253 · Q9ProfileRows.eval_nonneg for .mix 6 3 1
  ⟨[(253, -1)], 0⟩,
  -- 395 root lower column 254 · Q9ProfileRows.eval_nonneg for .mix 6 4 1
  ⟨[(254, -1)], 0⟩,
  -- 396 root lower column 256 · Q9ProfileRows.eval_nonneg for .mix 7 1 1
  ⟨[(256, -1)], 0⟩,
  -- 397 root lower column 257 · Q9ProfileRows.eval_nonneg for .mix 7 1 2
  ⟨[(257, -1)], 0⟩,
  -- 398 root lower column 258 · Q9ProfileRows.eval_nonneg for .mix 7 1 3
  ⟨[(258, -1)], 0⟩,
  -- 399 root lower column 259 · Q9ProfileRows.eval_nonneg for .mix 7 1 4
  ⟨[(259, -1)], 0⟩,
  -- 400 root lower column 261 · Q9ProfileRows.eval_nonneg for .mix 7 2 1
  ⟨[(261, -1)], 0⟩,
  -- 401 root lower column 262 · Q9ProfileRows.eval_nonneg for .mix 7 2 2
  ⟨[(262, -1)], 0⟩,
  -- 402 root lower column 263 · Q9ProfileRows.eval_nonneg for .mix 7 3 1
  ⟨[(263, -1)], 0⟩,
  -- 403 root lower column 264 · Q9ProfileRows.eval_nonneg for .mix 7 4 1
  ⟨[(264, -1)], 0⟩,
  -- 404 root lower column 266 · Q9ProfileRows.eval_nonneg for .mix 8 1 1
  ⟨[(266, -1)], 0⟩,
  -- 405 root lower column 267 · Q9ProfileRows.eval_nonneg for .mix 8 1 2
  ⟨[(267, -1)], 0⟩,
  -- 406 root lower column 268 · Q9ProfileRows.eval_nonneg for .mix 8 1 3
  ⟨[(268, -1)], 0⟩,
  -- 407 root lower column 269 · Q9ProfileRows.eval_nonneg for .mix 8 1 4
  ⟨[(269, -1)], 0⟩,
  -- 408 root lower column 271 · Q9ProfileRows.eval_nonneg for .mix 8 2 1
  ⟨[(271, -1)], 0⟩,
  -- 409 root lower column 272 · Q9ProfileRows.eval_nonneg for .mix 8 2 2
  ⟨[(272, -1)], 0⟩,
  -- 410 root lower column 273 · Q9ProfileRows.eval_nonneg for .mix 8 3 1
  ⟨[(273, -1)], 0⟩,
  -- 411 root lower column 276 · Q9ProfileRows.eval_nonneg for .mix 9 1 1
  ⟨[(276, -1)], 0⟩,
  -- 412 root lower column 277 · Q9ProfileRows.eval_nonneg for .mix 9 1 2
  ⟨[(277, -1)], 0⟩,
  -- 413 root lower column 278 · Q9ProfileRows.eval_nonneg for .mix 9 1 3
  ⟨[(278, -1)], 0⟩,
  -- 414 root lower column 279 · Q9ProfileRows.eval_nonneg for .mix 9 1 4
  ⟨[(279, -1)], 0⟩,
  -- 415 root lower column 281 · Q9ProfileRows.eval_nonneg for .mix 9 2 1
  ⟨[(281, -1)], 0⟩,
  -- 416 root lower column 282 · Q9ProfileRows.eval_nonneg for .mix 9 2 2
  ⟨[(282, -1)], 0⟩,
  -- 417 root lower column 283 · Q9ProfileRows.eval_nonneg for .mix 9 3 1
  ⟨[(283, -1)], 0⟩,
  -- 418 root lower column 284 · Q9ProfileRows.eval_nonneg for .mix 9 4 1
  ⟨[(284, -1)], 0⟩,
  -- 419 root lower column 286 · Q9ProfileRows.eval_nonneg for .mix 10 1 1
  ⟨[(286, -1)], 0⟩,
  -- 420 root lower column 287 · Q9ProfileRows.eval_nonneg for .mix 10 1 2
  ⟨[(287, -1)], 0⟩,
  -- 421 root lower column 288 · Q9ProfileRows.eval_nonneg for .mix 10 1 3
  ⟨[(288, -1)], 0⟩,
  -- 422 root lower column 289 · Q9ProfileRows.eval_nonneg for .mix 10 1 4
  ⟨[(289, -1)], 0⟩,
  -- 423 root lower column 291 · Q9ProfileRows.eval_nonneg for .mix 10 2 1
  ⟨[(291, -1)], 0⟩,
  -- 424 root lower column 292 · Q9ProfileRows.eval_nonneg for .mix 10 2 2
  ⟨[(292, -1)], 0⟩,
  -- 425 root lower column 293 · Q9ProfileRows.eval_nonneg for .mix 10 3 1
  ⟨[(293, -1)], 0⟩,
  -- 426 root lower column 296 · Q9ProfileRows.eval_nonneg for .mix 13 1 1
  ⟨[(296, -1)], 0⟩,
  -- 427 root lower column 297 · Q9ProfileRows.eval_nonneg for .mix 13 1 2
  ⟨[(297, -1)], 0⟩,
  -- 428 root lower column 298 · Q9ProfileRows.eval_nonneg for .mix 13 1 3
  ⟨[(298, -1)], 0⟩,
  -- 429 root lower column 299 · Q9ProfileRows.eval_nonneg for .mix 13 1 4
  ⟨[(299, -1)], 0⟩,
  -- 430 root lower column 301 · Q9ProfileRows.eval_nonneg for .mix 13 2 1
  ⟨[(301, -1)], 0⟩,
  -- 431 root lower column 302 · Q9ProfileRows.eval_nonneg for .mix 13 2 2
  ⟨[(302, -1)], 0⟩,
  -- 432 root lower column 303 · Q9ProfileRows.eval_nonneg for .mix 13 3 1
  ⟨[(303, -1)], 0⟩,
  -- 433 root lower column 304 · Q9ProfileRows.eval_nonneg for .mix 13 4 1
  ⟨[(304, -1)], 0⟩,
  -- 434 root lower column 305 · Q9ProfileRows.eval_nonneg for .mix 13 5 1
  ⟨[(305, -1)], 0⟩,
  -- 435 root upper column 11 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 11
  ⟨[(11, 1)], 0⟩,
  -- 436 root upper column 12 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 12
  ⟨[(12, 1)], 0⟩,
  -- 437 root upper column 14 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 14
  ⟨[(14, 1)], 0⟩,
  -- 438 root upper column 15 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 15
  ⟨[(15, 1)], 0⟩,
  -- 439 root upper column 16 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 0
  ⟨[(16, 1)], 0⟩,
  -- 440 root upper column 17 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 1
  ⟨[(17, 1)], 0⟩,
  -- 441 root upper column 18 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 2
  ⟨[(18, 1)], 0⟩,
  -- 442 root upper column 21 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 5
  ⟨[(21, 1)], 0⟩
]

private def node8 : Refutation 314 :=
  (.combination [
    (0, 222977280), (2, 197863392), (3, 1753560), (4, 228066732), (5, 172322412), (7, 95683212),
    (8, 52154934), (9, 567186), (10, 567186), (12, 3355402), (13, 567186), (16, 3136436),
    (17, 3703622), (18, 4270808), (19, 15364932), (21, 3703622), (22, 4270808), (23, 25327434),
    (26, 218966), (28, 348220), (29, 25327434), (30, 25327434), (32, 25546400), (35, 24979214),
    (39, 11661310), (42, 11094124), (43, 1591206), (44, 8371296), (47, 3703622), (48, 4270808),
    (50, 15364932), (51, 25327434), (53, 25546400), (56, 24979214), (58, 25546400), (61, 24979214),
    (64, 567186), (68, 567186), (72, 3484656), (73, 3355402), (74, 6077763), (75, 4051842),
    (76, 2593107), (77, 2025921), (78, 1329481), (80, 19249671), (82, 567186), (86, 7957688),
    (88, 567186), (92, 567186), (94, 3355402), (95, 21275592), (96, 567186), (98, 2025921),
    (99, 21275592), (100, 126647622), (101, 4743420), (104, 2790432), (107, 49610208), (108, 471141),
    (109, 471141), (110, 11767764), (111, 30544797), (112, 38508495), (115, 33806370), (117, 38996478),
    (118, 12238905), (119, 12238905), (120, 18777033), (121, 18777033), (122, 25815291), (123, 33806370),
    (124, 33806370), (125, 31015938), (126, 31015938), (129, 28225506), (130, 33806370), (131, 38996478),
    (132, 31015938), (133, 31015938), (134, 33806370), (135, 33806370), (139, 11556012), (140, 10630572),
    (142, 61637361), (144, 10613730), (145, 10613730), (148, 60223938), (150, 11556012), (151, 11556012),
    (153, 925440), (154, 73405125), (155, 15803838), (156, 15803838), (157, 1457394), (158, 5190108),
    (159, 99220416), (160, 18594270), (161, 18594270), (162, 5190108), (163, 7963698), (164, 99220416),
    (166, 10613730), (167, 10613730), (170, 60223938), (171, 18594270), (172, 18594270), (173, 7038258),
    (174, 99220416), (175, 15803838), (176, 15803838), (177, 5190108), (179, 99220416), (180, 440992902),
    (181, 64967358), (183, 47907096), (184, 2645382), (185, 43036310), (187, 1168205820), (188, 172322412),
    (189, 228066732), (191, 1327409010), (192, 132258348), (193, 219695436), (194, 10916022), (195, 45362370),
    (196, 1005124458), (197, 199368868), (198, 199368868), (199, 752738), (200, 1112581326), (201, 172322412),
    (202, 228066732), (203, 2544726), (204, 968075928), (205, 95683212), (206, 94755906), (207, 44598834),
    (208, 642975354), (209, 66853452), (210, 65976672), (211, 27359838), (212, 1003140078), (213, 107450976),
    (214, 92905026), (215, 42088728), (216, 37740054), (218, 60526230), (220, 580694058), (221, 56473236),
    (222, 55596456), (223, 27359838), (224, 50362946), (226, 32549946), (228, 117629928), (229, 19604988),
    (233, 197863392), (234, 32977232), (237, 3507120), (239, 584520), (240, 6485544), (241, 1080924),
    (242, 1051788), (244, 175298), (245, 3507120), (246, 584520), (250, 14414880), (254, 10163284),
    (255, 19604988), (257, 2544726), (270, 7407244), (271, 5818380), (273, 12081774), (276, 9257658),
    (280, 6891666), (283, 27872160), (284, 38686404), (289, 925440), (293, 47373024), (299, 6669738),
    (300, 4319454), (306, 7845176), (307, 25327434), (308, 33172610), (309, 26656915), (310, 15364932),
    (311, 15364932), (312, 15364932), (315, 17807678), (316, 25327434), (317, 28682836), (318, 33172610),
    (320, 28682836), (322, 7407244), (323, 1329481), (324, 7407244), (326, 437932), (330, 6515695),
    (331, 2025921), (334, 3355402), (338, 3355402), (340, 7407244), (342, 4489774), (346, 4489774),
    (349, 3261573), (351, 2319291), (353, 11767764), (355, 24357897), (356, 33806370), (358, 33806370),
    (359, 30544797), (361, 18777033), (362, 5580864), (363, 33806370), (364, 1848150), (365, 7038258),
    (367, 2807274), (368, 5190108), (371, 7038258), (372, 7038258), (375, 10770972), (376, 5190108),
    (378, 5580864), (379, 516967236), (380, 316772664), (381, 116578092), (383, 344644824), (384, 144450252),
    (385, 172322412), (387, 463537260), (388, 293444250), (389, 123351240), (390, 80233464), (391, 342194934),
    (392, 172101924), (393, 220852608), (394, 110426304), (395, 595095652), (396, 396479522), (397, 197863392),
    (399, 396479522), (400, 197863392), (401, 197863392), (403, 674021292), (404, 448499286), (405, 222977280),
    (407, 504243606), (408, 278721600), (409, 334465920), (410, 167232960), (411, 108654300), (412, 58497228),
    (413, 8340156), (414, 2781918), (415, 57569922), (416, 7412850), (417, 6485544), (418, 99747660),
    (419, 61130826), (420, 22513992), (421, 11256996), (422, 60254046), (423, 21637212), (424, 20760432),
    (425, 8626656), (426, 119087736), (427, 68271438), (428, 17455140), (429, 8727570), (430, 59543868),
    (431, 8727570), (433, 58226796), (434, 29990178), (435, 1753560), (436, 876780), (437, 29113398),
    (438, 876780), (442, 57471871), (443, 43114670), (444, 51326250), (445, 48926361), (446, 132146979),
    (447, 117422850), (448, 163370816), (449, 143103630)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node8_checked : check (⟨[(260, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(230, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: rows) node8 = true :=
  by decide +kernel

private def node10 : Refutation 314 :=
  (.combination [
    (0, 4090680), (1, 17941632), (3, 3527280), (5, 4128300), (6, 3236292), (8, 2535768),
    (9, 1039704), (15, 96996), (20, 127368), (24, 233508), (25, 127368), (30, 233508),
    (31, 233508), (33, 233508), (36, 233508), (40, 224364), (43, 224364), (44, 106140),
    (47, 224364), (50, 224364), (52, 106140), (54, 330504), (57, 330504), (59, 330504),
    (62, 330504), (81, 233508), (85, 96996), (87, 224364), (88, 96996), (90, 96996),
    (92, 127368), (96, 330504), (98, 96996), (100, 330504), (101, 3157074), (102, 145158),
    (103, 12540), (104, 12540), (106, 12540), (108, 634944), (109, 12540), (112, 286122),
    (113, 350262), (114, 12540), (116, 311202), (117, 286122), (118, 350262), (119, 12540),
    (121, 311202), (122, 286122), (123, 350262), (124, 323742), (125, 311202), (126, 311202),
    (127, 298662), (128, 311202), (129, 298662), (133, 311202), (134, 298662), (135, 311202),
    (136, 298662), (140, 259602), (141, 272142), (143, 894546), (145, 259602), (146, 272142),
    (149, 894546), (151, 259602), (152, 272142), (155, 894546), (156, 298662), (157, 311202),
    (158, 39060), (159, 39060), (160, 1244808), (161, 311202), (162, 323742), (164, 39060),
    (165, 1244808), (167, 311202), (168, 323742), (170, 39060), (171, 1244808), (172, 311202),
    (173, 323742), (174, 39060), (175, 1244808), (176, 311202), (177, 323742), (180, 1244808),
    (181, 10629420), (182, 60760), (185, 293632), (186, 37620), (188, 21087504), (189, 3236292),
    (190, 4128300), (192, 14737920), (193, 2327040), (194, 3102720), (196, 493980), (197, 20735100),
    (198, 3527280), (199, 4090680), (201, 23625540), (202, 3527280), (203, 4600152), (204, 154332),
    (205, 13368060), (206, 1565840), (207, 1432220), (208, 515680), (209, 8333982), (210, 1043624),
    (211, 929534), (212, 293632), (213, 2740680), (214, 531600), (215, 374100), (216, 15915),
    (217, 332692), (219, 137440), (221, 24118920), (222, 2954124), (223, 2223468), (224, 748716),
    (225, 114300), (227, 128736), (228, 987648), (229, 3102720), (230, 517120), (236, 16289280),
    (237, 2714880), (238, 456360), (240, 76060), (241, 534480), (242, 89080), (243, 499770),
    (245, 83295), (246, 716616), (247, 119436), (248, 360192), (249, 484964), (250, 493980),
    (251, 746072), (254, 1002084), (258, 96168), (259, 493980), (272, 21705), (273, 367668),
    (277, 39060), (279, 21705), (284, 446004), (286, 281700), (287, 169824), (289, 169824),
    (296, 23880), (297, 43410), (299, 39060), (300, 76680), (301, 76680), (302, 76680),
    (308, 233508), (309, 233508), (310, 233508), (312, 321360), (313, 224364), (314, 321360),
    (315, 127368), (316, 106140), (317, 427500), (318, 330504), (319, 106140), (320, 193992),
    (321, 330504), (322, 96996), (328, 96996), (332, 96996), (336, 96996), (338, 96996),
    (339, 96996), (340, 193992), (344, 96996), (348, 96996), (356, 311202), (357, 311202),
    (358, 25080), (360, 311202), (361, 311202), (362, 311202), (366, 64140), (369, 39060),
    (370, 64140), (372, 39060), (373, 64140), (375, 25080), (380, 9708876), (381, 6026580),
    (382, 2344284), (384, 6472584), (385, 2790288), (386, 3236292), (388, 9308160), (389, 6205440),
    (390, 3102720), (392, 6981120), (393, 3878400), (394, 4654080), (395, 2327040), (396, 10581840),
    (397, 6772860), (398, 2963880), (400, 7054560), (401, 3245580), (402, 3527280), (404, 13183128),
    (405, 8737308), (406, 4291488), (408, 9810180), (409, 5364360), (410, 6437232), (411, 3218616),
    (412, 2634800), (413, 1718260), (414, 801720), (415, 400860), (416, 1584640), (417, 668100),
    (418, 534480), (419, 1956344), (420, 1320442), (421, 684540), (422, 342270), (423, 1206352),
    (424, 570450), (425, 456360), (427, 1400910), (428, 1042725), (429, 684540), (430, 342270),
    (431, 906930), (432, 548745), (433, 412950), (434, 4401576), (435, 2926824), (436, 1452072),
    (437, 726036), (438, 2563836), (439, 1089084), (440, 726096), (441, 740076), (443, 944440),
    (444, 761800), (445, 747804), (446, 859236), (447, 1812430), (448, 2062872), (449, 2100492),
    (450, 3596700)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node10_checked : check (⟨[(250, 1)], 0⟩ :: ⟨[(260, -1)], -1⟩ :: ⟨[(224, 1)], 24⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(230, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: rows) node10 = true :=
  by decide +kernel

private def node11 : Refutation 314 :=
  (.combination [
    (0, 6), (1, 6), (8, 2), (9, 1), (101, 2), (102, 1),
    (181, 9), (186, 1), (196, 1), (197, 21), (198, 2), (199, 2),
    (200, 1), (201, 21), (202, 2), (203, 2), (204, 1), (205, 21),
    (206, 2), (207, 2), (208, 1), (209, 21), (210, 2), (211, 2),
    (212, 1), (213, 21), (214, 2), (215, 2), (216, 1), (221, 21),
    (222, 2), (223, 2), (224, 1), (226, 1), (228, 1), (234, 6),
    (235, 1), (236, 6), (237, 1), (250, 1), (252, 1), (396, 2),
    (397, 1), (400, 1), (404, 2), (405, 1), (408, 1), (412, 2),
    (413, 1), (416, 1), (419, 2), (420, 1), (423, 1), (427, 2),
    (428, 1), (431, 1), (434, 2), (435, 1), (438, 1), (449, 1),
    (450, 1)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node11_checked : check (⟨[(250, -1)], -1⟩ :: ⟨[(260, -1)], -1⟩ :: ⟨[(224, 1)], 24⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(230, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: rows) node11 = true :=
  by decide +kernel

private def node9 : Refutation 314 :=
  .split 250 0 node10 node11

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node9_checked : check (⟨[(260, -1)], -1⟩ :: ⟨[(224, 1)], 24⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(230, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: rows) node9 = true :=
  Bool.and_eq_true_iff.mpr ⟨node10_checked, node11_checked⟩

private def node7 : Refutation 314 :=
  .split 260 0 node8 node9

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node7_checked : check (⟨[(224, 1)], 24⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(230, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: rows) node7 = true :=
  Bool.and_eq_true_iff.mpr ⟨node8_checked, node9_checked⟩

private def node12 : Refutation 314 :=
  (.combination [
    (0, 99317064), (1, 111500928), (2, 83570256), (3, 111500928), (4, 111500928), (6, 122478048),
    (7, 20644272), (11, 4645872), (15, 16972296), (16, 16972296), (17, 16972296), (20, 16972296),
    (21, 16972296), (22, 12341208), (26, 12326424), (27, 12326424), (28, 12341208), (29, 12341208),
    (31, 14784), (34, 14784), (39, 16972296), (40, 16972296), (42, 12341208), (46, 16972296),
    (47, 16972296), (50, 12341208), (52, 14784), (55, 14784), (57, 14784), (60, 14784),
    (71, 4645872), (72, 4645872), (73, 6968808), (74, 4645872), (75, 2322936), (76, 2322936),
    (77, 2322936), (93, 4645872), (97, 2322936), (99, 80692920), (100, 17073144), (106, 15133536),
    (110, 13943160), (111, 15133536), (114, 13943160), (116, 15133536), (119, 13943160), (120, 13943160),
    (121, 15133536), (122, 13943160), (123, 13943160), (124, 13943160), (125, 13943160), (128, 13943160),
    (129, 13943160), (130, 15133536), (131, 13943160), (132, 13943160), (133, 13943160), (134, 13943160),
    (141, 15133536), (147, 15133536), (153, 15133536), (154, 1190376), (155, 1190376), (156, 1190376),
    (157, 1190376), (158, 30267072), (159, 1190376), (160, 1190376), (161, 1190376), (162, 1190376),
    (163, 30267072), (169, 15133536), (170, 1190376), (171, 1190376), (172, 1190376), (173, 30267072),
    (174, 1190376), (175, 1190376), (176, 1190376), (178, 30267072), (179, 308431728), (180, 71561160),
    (182, 71561160), (184, 48331800), (186, 673230096), (187, 122522400), (188, 122522400), (189, 5510736),
    (190, 823351056), (191, 83902368), (192, 122522400), (193, 5510736), (194, 71561160), (195, 557504640),
    (196, 111500928), (197, 111500928), (199, 784731024), (200, 122522400), (201, 122522400), (202, 5510736),
    (203, 792835245), (204, 122695740), (205, 101153565), (206, 18263520), (207, 791801208), (208, 122478048),
    (209, 100990296), (210, 18263520), (211, 635564160), (212, 128853648), (213, 73130904), (215, 20644272),
    (217, 20644272), (219, 701027712), (220, 122478048), (221, 80692920), (222, 19453896), (223, 11352528),
    (225, 20644272), (232, 111500928), (233, 18583488), (236, 85951008), (238, 14325168), (239, 83628960),
    (240, 13938160), (241, 100978416), (243, 16829736), (244, 167140512), (245, 27856752), (252, 3781008),
    (253, 5510736), (265, 72564), (266, 72564), (269, 9291744), (270, 15672888), (272, 2380752),
    (273, 39771600), (275, 2235624), (276, 40303736), (277, 2925648), (278, 27430392), (279, 1190376),
    (280, 27430392), (283, 25746688), (290, 4645872), (294, 20460645), (295, 20297376), (301, 39354480),
    (302, 39354480), (303, 25416864), (304, 39354480), (305, 9291744), (306, 12341208), (307, 21632952),
    (308, 14664144), (314, 21632952), (315, 12341208), (316, 16987080), (317, 21632952), (319, 16987080),
    (321, 33944592), (322, 2322936), (323, 33944592), (327, 24652848), (329, 6968808), (330, 2322936),
    (331, 19280448), (333, 4645872), (335, 33944592), (337, 4645872), (339, 33944592), (341, 4645872),
    (343, 16957512), (345, 4645872), (347, 16957512), (354, 13943160), (355, 13943160), (357, 13943160),
    (358, 13943160), (360, 13943160), (362, 13943160), (364, 1190376), (367, 1190376), (370, 1190376),
    (371, 1190376), (374, 1190376), (375, 1190376), (378, 345524256), (379, 228512592), (380, 111500928),
    (382, 228512592), (383, 111500928), (384, 111500928), (386, 302545056), (387, 211280080), (388, 120015104),
    (389, 111500928), (390, 224153424), (391, 132888448), (392, 145761792), (393, 72880896), (394, 334502784),
    (395, 223001856), (396, 111500928), (398, 223001856), (399, 111500928), (400, 111500928), (402, 457025184),
    (403, 340013520), (404, 223001856), (405, 111500928), (406, 340013520), (407, 223001856), (408, 223001856),
    (409, 111500928), (410, 295033140), (411, 212143095), (412, 129253050), (413, 64626525), (414, 190600920),
    (415, 107710875), (416, 86168700), (417, 294380064), (418, 211653288), (419, 128926512), (420, 64463256),
    (421, 190165536), (422, 107438760), (423, 85951008), (425, 292523616), (426, 219392712), (427, 146261808),
    (428, 73130904), (429, 179342856), (430, 106211952), (431, 66162096), (432, 206048304), (433, 144809280),
    (434, 83570256), (435, 41785128), (436, 103024152), (437, 41785128), (441, 111125520), (442, 101833776),
    (443, 97187904), (444, 104156712), (445, 38208456), (446, 38208456), (447, 56797488), (448, 52151616)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node12_checked : check (⟨[(224, -1)], -25⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(230, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: rows) node12 = true :=
  by decide +kernel

private def node6 : Refutation 314 :=
  .split 224 24 node7 node12

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node6_checked : check (⟨[(255, 1)], 0⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(230, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: rows) node6 = true :=
  Bool.and_eq_true_iff.mpr ⟨node7_checked, node12_checked⟩

private def node13 : Refutation 314 :=
  (.combination [
    (0, 6591), (2, 1248), (3, 624), (5, 624), (6, 312), (98, 858),
    (105, 234), (106, 13), (107, 13), (109, 117), (110, 141), (111, 13),
    (112, 13), (113, 117), (115, 117), (116, 13), (117, 13), (118, 117),
    (119, 117), (120, 117), (121, 130), (122, 130), (123, 130), (124, 130),
    (125, 13), (126, 13), (127, 117), (128, 117), (129, 117), (130, 130),
    (131, 130), (132, 130), (133, 130), (137, 104), (138, 80), (140, 351),
    (142, 104), (143, 104), (145, 24), (146, 351), (148, 104), (149, 104),
    (151, 24), (152, 351), (153, 104), (154, 104), (157, 468), (158, 104),
    (159, 104), (161, 24), (162, 468), (164, 104), (165, 104), (168, 351),
    (169, 104), (170, 104), (172, 468), (173, 104), (174, 104), (177, 468),
    (178, 2808), (179, 182), (181, 78), (182, 234), (184, 78), (185, 6552),
    (186, 624), (187, 1248), (189, 5538), (190, 468), (191, 1092), (193, 182),
    (194, 7917), (195, 975), (196, 1248), (197, 78), (198, 7176), (199, 624),
    (200, 1248), (201, 78), (202, 4926), (203, 520), (204, 514), (205, 212),
    (206, 6552), (207, 624), (208, 624), (209, 312), (210, 1638), (211, 156),
    (212, 156), (213, 78), (214, 78), (216, 142), (217, 40), (218, 3432),
    (219, 364), (220, 286), (221, 130), (222, 312), (224, 130), (225, 52),
    (226, 1092), (227, 182), (233, 1092), (234, 182), (238, 96), (239, 16),
    (241, 1404), (242, 234), (246, 52), (247, 78), (250, 234), (253, 130),
    (255, 78), (261, 117), (262, 117), (270, 52), (274, 48), (278, 52),
    (281, 312), (282, 234), (285, 234), (287, 24), (294, 54), (295, 54),
    (353, 117), (354, 117), (356, 117), (357, 117), (359, 117), (361, 117),
    (377, 1872), (378, 936), (381, 1248), (382, 312), (383, 624), (385, 1872),
    (386, 1014), (387, 156), (389, 1404), (390, 546), (391, 936), (392, 468),
    (393, 4524), (394, 3354), (395, 2184), (396, 1092), (397, 3627), (398, 2457),
    (399, 2730), (400, 1911), (401, 2028), (402, 1092), (403, 156), (405, 1482),
    (406, 546), (407, 936), (408, 468), (409, 712), (410, 410), (411, 108),
    (412, 18), (413, 404), (414, 102), (415, 96), (416, 624), (417, 312),
    (420, 312), (424, 156), (425, 78), (428, 78), (431, 364), (432, 208),
    (433, 52), (434, 26), (435, 182), (436, 26), (438, 104), (440, 78),
    (441, 142), (442, 312), (443, 130), (444, 713), (445, 585), (446, 624),
    (447, 806)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node13_checked : check (⟨[(255, -1)], -1⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(230, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: rows) node13 = true :=
  by decide +kernel

private def node5 : Refutation 314 :=
  .split 255 0 node6 node13

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node5_checked : check (⟨[(304, 1)], 0⟩ :: ⟨[(230, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: rows) node5 = true :=
  Bool.and_eq_true_iff.mpr ⟨node6_checked, node13_checked⟩

private def node14 : Refutation 314 :=
  (.combination [
    (0, 83516848), (1, 16118832), (2, 14496636), (4, 20312392), (5, 10779338), (8, 422028),
    (9, 422028), (12, 317736), (14, 608616), (15, 608616), (16, 568044), (17, 1770408),
    (18, 1030644), (19, 1030644), (20, 851148), (22, 1770408), (24, 186588), (25, 186588),
    (26, 7092), (27, 851148), (28, 926352), (29, 242532), (32, 242532), (33, 1412100),
    (35, 75204), (37, 40572), (38, 40572), (40, 283104), (42, 358308), (44, 1030644),
    (45, 1030644), (47, 568044), (48, 2263248), (49, 1770408), (50, 664560), (53, 664560),
    (54, 568044), (55, 242532), (58, 1654632), (59, 75204), (62, 844056), (64, 422028),
    (66, 422028), (68, 422028), (70, 422028), (77, 560268), (82, 844056), (83, 277164),
    (84, 422028), (86, 422028), (91, 422028), (92, 982296), (96, 1972368), (97, 21141436),
    (98, 9215894), (104, 1676880), (108, 977616), (109, 1676880), (112, 3807156), (114, 1676880),
    (117, 3807156), (118, 977616), (119, 1676880), (120, 977616), (121, 3807156), (122, 977616),
    (123, 977616), (126, 977616), (127, 977616), (128, 1676880), (129, 977616), (130, 977616),
    (131, 977616), (132, 977616), (133, 2829540), (139, 1676880), (145, 1676880), (151, 1676880),
    (152, 699264), (153, 699264), (154, 699264), (155, 699264), (156, 6183300), (157, 699264),
    (158, 699264), (159, 699264), (160, 699264), (161, 3353760), (167, 1676880), (168, 699264),
    (169, 699264), (170, 699264), (171, 3353760), (172, 699264), (173, 699264), (174, 699264),
    (176, 3353760), (177, 92748870), (178, 7567884), (179, 1043814), (180, 8833968), (182, 3725688),
    (184, 128092668), (185, 14496636), (186, 24607452), (188, 150914214), (189, 12486804), (190, 16087308),
    (191, 5643318), (192, 13871270), (193, 65294424), (194, 7647288), (195, 8847456), (196, 2023392),
    (197, 221757174), (198, 25276288), (199, 26903824), (200, 8078690), (201, 222535977), (202, 22844560),
    (203, 22090999), (204, 9915158), (205, 211996158), (206, 21147436), (207, 20710396), (208, 9699638),
    (209, 222815454), (210, 21578476), (211, 21141436), (212, 10439606), (213, 7120440), (215, 7320198),
    (217, 222815454), (218, 21578476), (219, 21141436), (221, 3700272), (223, 11313686), (230, 4800672),
    (231, 800112), (232, 10746444), (233, 1791074), (234, 1748160), (236, 291360), (237, 482076),
    (238, 80346), (239, 699264), (241, 116544), (246, 3993488), (247, 215520), (248, 3977726),
    (251, 7613414), (253, 844056), (256, 1558116), (262, 1412100), (263, 844056), (268, 174816),
    (269, 10614422), (270, 1368504), (271, 1876848), (272, 3553704), (273, 102420), (277, 7729958),
    (279, 2829540), (280, 5055408), (281, 2400336), (292, 949563), (295, 459144), (296, 176040),
    (297, 534348), (298, 459144), (299, 1712412), (300, 2134440), (301, 446328), (302, 2978496),
    (303, 844056), (304, 851148), (305, 1695204), (307, 1412100), (308, 568044), (312, 1127160),
    (313, 851148), (314, 346824), (315, 1695204), (319, 290880), (320, 844056), (321, 1134936),
    (322, 844056), (324, 422028), (325, 290880), (331, 422028), (334, 844056), (335, 844056),
    (337, 1134936), (338, 422028), (339, 422028), (342, 422028), (352, 977616), (353, 977616),
    (355, 977616), (356, 977616), (358, 977616), (360, 977616), (362, 699264), (365, 699264),
    (368, 699264), (369, 699264), (372, 699264), (373, 699264), (376, 43489908), (377, 23937864),
    (378, 4385820), (380, 28993272), (381, 9441228), (382, 14496636), (384, 16087308), (385, 8043654),
    (387, 4800672), (388, 9243822), (389, 1200168), (390, 2400336), (391, 1200168), (392, 18448800),
    (393, 11624736), (394, 4800672), (396, 12824904), (397, 6000840), (398, 7201008), (399, 3600504),
    (400, 48396712), (401, 29571578), (402, 10746444), (404, 31199114), (405, 12373980), (406, 14001516),
    (407, 4882608), (408, 28873048), (409, 16697207), (410, 4521366), (411, 2260683), (412, 15943646),
    (413, 3767805), (414, 3014244), (415, 24643756), (416, 13632998), (417, 2622240), (418, 1311120),
    (419, 13195958), (420, 2185200), (421, 1748160), (423, 21928108), (424, 11226278), (425, 524448),
    (426, 262224), (427, 10964054), (428, 262224), (430, 84565744), (431, 63424308), (432, 42282872),
    (433, 21141436), (434, 73601690), (435, 52460254), (436, 62637636), (438, 61938372), (439, 5365728),
    (440, 6126438), (441, 2789616), (442, 10971074), (443, 6153444), (444, 9405012), (445, 8650572),
    (446, 10902278)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node14_checked : check (⟨[(304, -1)], -1⟩ :: ⟨[(230, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: rows) node14 = true :=
  by decide +kernel

private def node4 : Refutation 314 :=
  .split 304 0 node5 node14

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node4_checked : check (⟨[(230, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: rows) node4 = true :=
  Bool.and_eq_true_iff.mpr ⟨node5_checked, node14_checked⟩

private def node15 : Refutation 314 :=
  (.combination [
    (0, 12), (3, 2), (4, 1), (96, 2), (97, 1), (176, 9),
    (179, 1), (181, 1), (183, 21), (184, 2), (185, 2), (186, 1),
    (192, 21), (193, 2), (194, 2), (195, 1), (196, 21), (197, 2),
    (198, 2), (199, 1), (200, 21), (201, 2), (202, 2), (203, 1),
    (204, 21), (205, 2), (206, 2), (207, 1), (208, 21), (209, 2),
    (210, 2), (211, 1), (213, 1), (221, 1), (226, 6), (227, 1),
    (228, 6), (230, 1), (245, 1), (251, 1), (375, 2), (376, 1),
    (379, 1), (391, 2), (392, 1), (395, 1), (399, 2), (400, 1),
    (403, 1), (407, 2), (408, 1), (411, 1), (414, 2), (415, 1),
    (418, 1), (422, 2), (423, 1), (426, 1), (443, 1), (444, 1)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node15_checked : check (⟨[(230, -1)], -1⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: rows) node15 = true :=
  by decide +kernel

private def node3 : Refutation 314 :=
  .split 230 0 node4 node15

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node3_checked : check (⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: rows) node3 = true :=
  Bool.and_eq_true_iff.mpr ⟨node4_checked, node15_checked⟩

private def node16 : Refutation 314 :=
  (.combination [
    (0, 115339401), (2, 11733145), (3, 4721363), (11, 796650), (12, 1022763), (13, 1022763),
    (14, 1175322), (15, 290058), (16, 1022763), (17, 1022763), (19, 290058), (20, 290058),
    (22, 1022763), (23, 1022763), (25, 1175322), (26, 290058), (28, 870189), (29, 1022763),
    (32, 1022748), (33, 73539), (34, 152559), (37, 152559), (42, 732705), (43, 732705),
    (45, 885264), (46, 885264), (48, 152559), (51, 152559), (53, 152559), (56, 152559),
    (58, 63945), (60, 63945), (62, 63945), (64, 63945), (66, 63945), (68, 63945),
    (73, 63945), (74, 63945), (79, 63945), (80, 63945), (82, 63945), (84, 63945),
    (89, 63945), (92, 63945), (95, 11341186), (96, 4656314), (101, 760710), (102, 1335084),
    (107, 1335084), (110, 1335084), (112, 1335084), (115, 1335084), (117, 1335084), (118, 1335084),
    (119, 1335084), (120, 435786), (121, 435786), (124, 435786), (125, 435786), (126, 892810),
    (127, 435786), (128, 435786), (129, 435786), (130, 435786), (132, 138588), (137, 1335084),
    (143, 1335084), (149, 1335084), (154, 2670168), (155, 899298), (156, 899298), (157, 457024),
    (158, 138588), (159, 2670168), (161, 760710), (162, 442274), (165, 2095794), (166, 899298),
    (167, 899298), (168, 138588), (169, 2670168), (170, 899298), (171, 899298), (172, 457024),
    (173, 138588), (174, 2670168), (175, 48566874), (176, 6914448), (178, 6914448), (179, 875204),
    (180, 7789652), (182, 123030159), (183, 15159607), (184, 15346438), (185, 3459818), (186, 112141818),
    (187, 10440414), (188, 10898136), (189, 5143920), (190, 5920452), (191, 122629176), (192, 12205912),
    (193, 12648544), (194, 5439008), (195, 129529371), (196, 12267109), (197, 12648544), (198, 6019124),
    (199, 111785028), (200, 11924980), (201, 11341186), (202, 4794902), (203, 111354579), (204, 12169888),
    (205, 11455573), (206, 4656314), (207, 111785028), (208, 11924980), (209, 11341186), (210, 4794902),
    (211, 4794902), (213, 6479004), (215, 87633138), (216, 9346812), (217, 7436196), (218, 3240444),
    (219, 6479004), (220, 875204), (221, 6065124), (228, 1770528), (229, 295088), (230, 610296),
    (231, 101716), (233, 39277704), (234, 6546284), (235, 2335176), (236, 389196), (237, 2335176),
    (239, 389196), (244, 875204), (250, 1289084), (253, 580116), (255, 934694), (256, 2012343),
    (257, 2164917), (263, 81636), (264, 81636), (267, 1432962), (271, 24684), (273, 24684),
    (279, 305148), (282, 152574), (285, 318436), (288, 15090), (289, 76287), (291, 114387),
    (294, 2632845), (295, 2632845), (296, 2632845), (297, 1798254), (298, 1798254), (299, 1798254),
    (300, 457428), (302, 152574), (303, 152574), (305, 885264), (306, 1175322), (307, 949209),
    (308, 290058), (311, 1175322), (312, 949209), (313, 885264), (314, 1175322), (315, 949209),
    (316, 63945), (317, 1883358), (318, 63945), (319, 1883358), (320, 63945), (322, 63945),
    (323, 1883358), (327, 1819413), (331, 644091), (332, 63945), (333, 63945), (335, 1593300),
    (339, 644091), (343, 644091), (345, 324924), (347, 760710), (349, 324924), (350, 1335084),
    (351, 1335084), (352, 1660008), (353, 435786), (354, 1196496), (355, 760710), (356, 1196496),
    (358, 435786), (360, 1660008), (364, 1202984), (367, 1660008), (369, 1660008), (370, 138588),
    (371, 138588), (374, 40626844), (375, 28740224), (376, 16853604), (377, 8426802), (378, 28927055),
    (379, 17040435), (380, 17227266), (381, 8987295), (382, 10898136), (383, 5449068), (385, 610296),
    (386, 5601642), (387, 152574), (388, 305148), (389, 152574), (390, 16189600), (391, 8980064),
    (392, 1770528), (394, 9422696), (395, 2213160), (396, 2655792), (397, 1327896), (398, 12953692),
    (399, 6476846), (402, 6705707), (403, 228861), (404, 457722), (405, 228861), (406, 16595332),
    (407, 10049048), (408, 3502764), (409, 1751382), (410, 9465254), (411, 2918970), (412, 2335176),
    (413, 17884408), (414, 11085149), (415, 4285890), (416, 2142945), (417, 10370834), (418, 3571575),
    (419, 2857260), (421, 16595332), (422, 10049048), (423, 3502764), (424, 1751382), (425, 9465254),
    (426, 2918970), (427, 2335176), (428, 9346812), (429, 5151060), (430, 955308), (432, 4673406),
    (433, 477654), (435, 2865924), (437, 7066133), (438, 3631623), (439, 3567678), (440, 3153798),
    (441, 4011414), (442, 5346498), (443, 6221702), (444, 4606948)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node16_checked : check (⟨[(235, -1)], -1⟩ :: ⟨[(224, 1)], 25⟩ :: rows) node16 = true :=
  by decide +kernel

private def node2 : Refutation 314 :=
  .split 235 0 node3 node16

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node2_checked : check (⟨[(224, 1)], 25⟩ :: rows) node2 = true :=
  Bool.and_eq_true_iff.mpr ⟨node3_checked, node16_checked⟩

private def node17 : Refutation 314 :=
  (.combination [
    (0, 2904), (1, 4912), (2, 2104), (10, 468), (11, 468), (12, 468),
    (13, 140), (15, 468), (16, 468), (17, 140), (21, 468), (22, 468),
    (23, 140), (24, 140), (27, 328), (28, 328), (34, 328), (35, 328),
    (41, 468), (42, 468), (44, 140), (45, 140), (48, 328), (49, 328),
    (53, 328), (54, 328), (60, 140), (64, 140), (68, 140), (70, 140),
    (71, 140), (75, 140), (77, 140), (84, 140), (87, 140), (92, 140),
    (94, 3928), (95, 1964), (106, 96), (111, 96), (116, 96), (125, 96),
    (132, 96), (135, 96), (137, 96), (140, 96), (143, 96), (146, 96),
    (151, 96), (152, 96), (156, 96), (157, 96), (159, 96), (162, 96),
    (167, 96), (171, 96), (174, 17676), (175, 3508), (177, 3508), (179, 3508),
    (181, 41244), (182, 3928), (183, 3928), (184, 1964), (185, 41244), (186, 3928),
    (187, 3928), (188, 1964), (189, 3508), (190, 41244), (191, 3928), (192, 3928),
    (193, 1964), (194, 41244), (195, 3928), (196, 3928), (197, 1964), (198, 43710),
    (199, 4912), (200, 4570), (201, 1772), (202, 43710), (203, 4912), (204, 4570),
    (205, 1772), (206, 42804), (207, 4912), (208, 4216), (209, 1667), (210, 1964),
    (212, 1964), (214, 42804), (215, 4912), (216, 4216), (217, 1667), (218, 1964),
    (220, 1964), (231, 1368), (233, 228), (234, 1368), (235, 228), (236, 1578),
    (238, 263), (239, 1578), (240, 263), (265, 201), (266, 201), (267, 332),
    (268, 1404), (270, 332), (271, 1404), (272, 437), (273, 1264), (274, 437),
    (275, 1264), (285, 140), (286, 140), (289, 354), (290, 354), (296, 1544),
    (297, 1544), (298, 1544), (299, 1544), (301, 140), (302, 140), (304, 140),
    (305, 140), (310, 140), (311, 140), (312, 140), (314, 140), (316, 936),
    (318, 936), (322, 936), (323, 140), (324, 140), (325, 140), (326, 936),
    (327, 140), (328, 140), (329, 140), (330, 936), (334, 936), (338, 796),
    (342, 796), (359, 96), (360, 96), (362, 96), (364, 96), (365, 96),
    (366, 96), (367, 96), (369, 96), (370, 96), (371, 96), (373, 3928),
    (374, 1964), (377, 1964), (381, 3928), (382, 1964), (385, 1964), (389, 3928),
    (390, 1964), (393, 1964), (397, 3928), (398, 1964), (401, 1964), (405, 7648),
    (406, 4850), (407, 2052), (408, 1026), (409, 4508), (410, 1710), (411, 1368),
    (412, 7648), (413, 4850), (414, 2052), (415, 1026), (416, 4508), (417, 1710),
    (418, 1368), (420, 6862), (421, 4313), (422, 1764), (423, 882), (424, 3818),
    (425, 1269), (426, 774), (427, 6862), (428, 4313), (429, 1764), (430, 882),
    (431, 3818), (432, 1269), (433, 774), (436, 3368), (437, 3368), (438, 3088),
    (439, 3088), (440, 516), (441, 516), (442, 516), (443, 516)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node17_checked : check (⟨[(224, -1)], -26⟩ :: rows) node17 = true :=
  by decide +kernel

private def certificate : Refutation 314 :=
  .split 224 25 node2 node17

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem checked : check (rows) certificate = true :=
  Bool.and_eq_true_iff.mpr ⟨node2_checked, node17_checked⟩

private theorem no_profile (x : Fin 314 → ℤ) (h : ∀ r ∈ rows, lhs x r ≤ r.rhs) : False :=
  false_of_checked x rows certificate checked h

open D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
open Q9DisconnectedRowCatalogue

def layout : Bool → Finset Q9MonochromaticProfiles.Mask
  | false => {0, 1, 2, 5}
  | true => {11, 12, 14, 15}

private def exposures : List (Bool × Q9MonochromaticProfiles.Mask) := [(false, 0), (false, 1), (false, 2), (false, 5), (true, 11), (true, 12), (true, 14), (true, 15)]

private def columns : Vector Q9ProfileRows.Variable 314 :=
  ⟨profileColumns layout exposures, by decide +kernel⟩

private def specs : List Spec := [
  .chosenSum false true,
  .oppositeSum false true,
  .freeSum false true,
  .edgeSum false 0 true,
  .edgeSum false 0 false,
  .edgeSum false 1 false,
  .edgeSum false 2 true,
  .edgeSum false 2 false,
  .edgeSum false 3 true,
  .edgeSum false 3 false,
  .chosenDegree false 0 false,
  .oppositeDegree false 0 true,
  .edgeTarget false 0 2,
  .edgeTarget false 0 3,
  .chosenDegree false 1 false,
  .oppositeDegree false 1 true,
  .edgeTarget false 1 1,
  .edgeTarget false 1 2,
  .edgeTarget false 1 3,
  .chosenDegree false 2 true,
  .chosenDegree false 2 false,
  .oppositeDegree false 2 true,
  .edgeTarget false 2 0,
  .edgeTarget false 2 2,
  .edgeTarget false 2 3,
  .chosenDegree false 3 true,
  .chosenDegree false 3 false,
  .oppositeDegree false 3 true,
  .oppositeDegree false 3 false,
  .edgeSource false 3 2,
  .edgeTarget false 3 2,
  .edgeTarget false 3 3,
  .chosenDegree false 4 true,
  .chosenDegree false 4 false,
  .oppositeDegree false 4 true,
  .oppositeDegree false 4 false,
  .edgeSource false 4 1,
  .edgeTarget false 4 1,
  .edgeTarget false 4 3,
  .chosenDegree false 5 true,
  .chosenDegree false 5 false,
  .oppositeDegree false 5 true,
  .oppositeDegree false 5 false,
  .edgeTarget false 5 0,
  .edgeTarget false 5 1,
  .edgeTarget false 5 3,
  .chosenDegree false 6 true,
  .chosenDegree false 6 false,
  .oppositeDegree false 6 true,
  .oppositeDegree false 6 false,
  .edgeSource false 6 0,
  .chosenDegree false 7 true,
  .chosenDegree false 7 false,
  .oppositeDegree false 7 true,
  .oppositeDegree false 7 false,
  .edgeTarget false 7 3,
  .chosenDegree false 8 true,
  .oppositeDegree false 8 true,
  .oppositeDegree false 8 false,
  .edgeTarget false 8 2,
  .chosenDegree false 9 true,
  .oppositeDegree false 9 true,
  .oppositeDegree false 9 false,
  .edgeTarget false 9 1,
  .chosenDegree false 10 true,
  .chosenDegree false 10 false,
  .oppositeDegree false 10 false,
  .edgeTarget false 10 0,
  .edgeTarget false 10 2,
  .chosenDegree false 11 true,
  .oppositeDegree false 11 false,
  .edgeSource false 11 0,
  .edgeSource false 11 1,
  .edgeSource false 11 3,
  .chosenDegree false 12 true,
  .oppositeDegree false 12 true,
  .oppositeDegree false 12 false,
  .edgeSource false 12 0,
  .edgeSource false 12 2,
  .edgeSource false 12 3,
  .chosenDegree false 13 true,
  .oppositeDegree false 13 true,
  .oppositeDegree false 13 false,
  .edgeTarget false 13 0,
  .edgeSource false 13 3,
  .chosenDegree false 14 true,
  .edgeSource false 14 1,
  .edgeSource false 14 2,
  .edgeSource false 14 3,
  .chosenDegree false 15 true,
  .edgeSource false 15 1,
  .edgeSource false 15 2,
  .edgeSource false 15 3,
  .chosenSum true true,
  .oppositeSum true true,
  .freeSum true true,
  .edgeSum true 0 true,
  .edgeSum true 0 false,
  .edgeSum true 1 true,
  .edgeSum true 2 false,
  .edgeSum true 3 true,
  .chosenDegree true 0 true,
  .oppositeDegree true 0 false,
  .edgeTarget true 0 1,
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
  .chosenDegree true 4 true,
  .oppositeDegree true 4 false,
  .chosenDegree true 5 true,
  .oppositeDegree true 5 false,
  .edgeSource true 5 0,
  .edgeSource true 5 1,
  .edgeSource true 5 3,
  .chosenDegree true 6 true,
  .oppositeDegree true 6 false,
  .chosenDegree true 7 true,
  .oppositeDegree true 7 false,
  .edgeSource true 7 2,
  .edgeTarget true 7 2,
  .chosenDegree true 8 true,
  .chosenDegree true 8 false,
  .oppositeDegree true 8 true,
  .oppositeDegree true 8 false,
  .edgeTarget true 8 3,
  .chosenDegree true 9 true,
  .chosenDegree true 9 false,
  .oppositeDegree true 9 true,
  .oppositeDegree true 9 false,
  .edgeSource true 9 0,
  .edgeTarget true 9 3,
  .chosenDegree true 10 true,
  .chosenDegree true 10 false,
  .oppositeDegree true 10 true,
  .oppositeDegree true 10 false,
  .edgeSource true 10 1,
  .edgeTarget true 10 3,
  .chosenDegree true 11 false,
  .oppositeDegree true 11 true,
  .edgeTarget true 11 0,
  .edgeTarget true 11 1,
  .edgeTarget true 11 3,
  .chosenDegree true 12 false,
  .oppositeDegree true 12 true,
  .edgeTarget true 12 0,
  .edgeTarget true 12 2,
  .edgeTarget true 12 3,
  .chosenDegree true 13 true,
  .chosenDegree true 13 false,
  .oppositeDegree true 13 true,
  .oppositeDegree true 13 false,
  .edgeTarget true 13 2,
  .edgeTarget true 13 3,
  .chosenDegree true 14 false,
  .oppositeDegree true 14 true,
  .edgeTarget true 14 2,
  .edgeTarget true 14 3,
  .chosenDegree true 15 false,
  .oppositeDegree true 15 true,
  .edgeTarget true 15 1,
  .edgeTarget true 15 2,
  .edgeTarget true 15 3,
  .directionSum true,
  .totalCap 0,
  .exposedJoint false 0,
  .totalCap 1,
  .exposedJoint false 1,
  .totalCap 2,
  .exposedJoint false 2,
  .mixedOneHot 3 false,
  .mixedChosen false 3 false,
  .mixedChosen true 3 false,
  .mixedOpposite 3,
  .mixedOneHot 4 false,
  .mixedChosen false 4 false,
  .mixedChosen true 4 false,
  .mixedOpposite 4,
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
  .totalCap 11,
  .exposedJoint true 11,
  .totalCap 12,
  .exposedJoint true 12,
  .mixedOneHot 13 false,
  .mixedChosen false 13 false,
  .mixedChosen true 13 false,
  .mixedOpposite 13,
  .totalCap 14,
  .exposedJoint true 14,
  .totalCap 15,
  .exposedJoint true 15,
  .exposureLink false 0 2,
  .exposureCap false 0,
  .exposureLink false 1 1,
  .exposureCap false 1,
  .exposureLink false 2 0,
  .exposureLink false 2 2,
  .exposureCap false 2,
  .exposureLink false 5 1,
  .exposureCap false 5,
  .exposureLink true 11 1,
  .exposureLink true 11 3,
  .exposureCap true 11,
  .exposureLink true 12 2,
  .exposureCap true 12,
  .exposureLink true 14 2,
  .exposureLink true 14 3,
  .exposureCap true 14,
  .exposureLink true 15 1,
  .exposureCap true 15,
  .midpointBank 1 11 3 1 3,
  .midpointJoint 0 12 8 3 2,
  .midpointJoint 0 12 4 2 3,
  .midpointJoint 1 11 9 3 1,
  .midpointJoint 1 11 3 1 3,
  .midpointJoint 2 11 10 3 0,
  .midpointJoint 2 14 10 3 2,
  .midpointJoint 2 14 6 2 3,
  .midpointJoint 5 15 13 3 1,
  .edgeOverlap false 0 0,
  .crossOpposite false 1 1,
  .crossOpposite false 2 2,
  .crossOpposite false 5 1,
  .crossOpposite false 5 3,
  .mixedFree false 3,
  .mixedFiveOpposite false 3,
  .mixedFree false 6,
  .mixedFiveOpposite false 6,
  .mixedFree false 7,
  .mixedFree false 8,
  .mixedFiveOpposite false 8,
  .mixedFree false 9,
  .mixedFiveOpposite false 9,
  .mixedFree false 10,
  .receiver false 10,
  .receiver false 13,
  .crossOpposite true 11 1,
  .crossOpposite true 11 3,
  .crossOpposite true 12 0,
  .crossOpposite true 12 2,
  .crossOpposite true 12 3,
  .crossOpposite true 14 2,
  .crossOpposite true 14 3,
  .crossOpposite true 15 1,
  .crossOpposite true 15 3,
  .mixedFree true 3,
  .receiver true 3,
  .receiver true 4,
  .receiver true 6,
  .mixedFree true 7,
  .receiver true 7,
  .mixedFiveOpposite true 7,
  .mixedFree true 8,
  .mixedFree true 13,
  .oppositeZero true 14,
  .oppositeZero true 15,
  .chosenLowerMixed false 6,
  .chosenLowerMixed false 7,
  .chosenLowerMixed true 8,
  .chosenLowerMixed true 9,
  .chosenLowerMixed true 10,
  .nonneg (.opposite false 11),
  .nonneg (.opposite false 12),
  .nonneg (.opposite false 14),
  .nonneg (.opposite false 15),
  .nonneg (.opposite true 0),
  .nonneg (.opposite true 1),
  .nonneg (.opposite true 2),
  .nonneg (.opposite true 5),
  .nonneg (.edge false 2 1),
  .nonneg (.edge false 3 0),
  .nonneg (.edge false 3 1),
  .nonneg (.edge false 3 3),
  .nonneg (.edge false 4 0),
  .nonneg (.edge false 4 2),
  .nonneg (.edge false 4 3),
  .nonneg (.edge false 5 2),
  .nonneg (.edge false 5 3),
  .nonneg (.edge false 6 1),
  .nonneg (.edge false 6 2),
  .nonneg (.edge false 6 3),
  .nonneg (.edge false 7 1),
  .nonneg (.edge false 7 2),
  .nonneg (.edge false 7 3),
  .nonneg (.edge false 8 2),
  .nonneg (.edge false 8 3),
  .nonneg (.edge false 9 1),
  .nonneg (.edge false 9 3),
  .nonneg (.edge false 10 0),
  .nonneg (.edge false 10 1),
  .nonneg (.edge false 10 2),
  .nonneg (.edge false 10 3),
  .nonneg (.edge false 11 0),
  .nonneg (.edge false 11 1),
  .nonneg (.edge false 11 2),
  .nonneg (.edge false 11 3),
  .nonneg (.edge false 12 0),
  .nonneg (.edge false 12 1),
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
  .nonneg (.edge true 0 2),
  .nonneg (.edge true 1 0),
  .nonneg (.edge true 1 2),
  .nonneg (.edge true 2 1),
  .nonneg (.edge true 2 2),
  .nonneg (.edge true 3 0),
  .nonneg (.edge true 3 1),
  .nonneg (.edge true 3 2),
  .nonneg (.edge true 4 0),
  .nonneg (.edge true 4 2),
  .nonneg (.edge true 5 2),
  .nonneg (.edge true 6 2),
  .nonneg (.edge true 7 0),
  .nonneg (.edge true 7 1),
  .nonneg (.edge true 8 0),
  .nonneg (.edge true 8 2),
  .nonneg (.edge true 8 3),
  .nonneg (.edge true 9 0),
  .nonneg (.edge true 9 1),
  .nonneg (.edge true 9 2),
  .nonneg (.edge true 9 3),
  .nonneg (.edge true 10 0),
  .nonneg (.edge true 10 2),
  .nonneg (.edge true 10 3),
  .nonneg (.edge true 11 2),
  .nonneg (.edge true 13 0),
  .nonneg (.edge true 13 1),
  .nonneg (.edge true 13 3),
  .nonneg (.edge true 15 0),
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
  .nonneg (.mix 9 4 1),
  .nonneg (.mix 10 1 1),
  .nonneg (.mix 10 1 2),
  .nonneg (.mix 10 1 3),
  .nonneg (.mix 10 1 4),
  .nonneg (.mix 10 2 1),
  .nonneg (.mix 10 2 2),
  .nonneg (.mix 10 3 1),
  .nonneg (.mix 13 1 1),
  .nonneg (.mix 13 1 2),
  .nonneg (.mix 13 1 3),
  .nonneg (.mix 13 1 4),
  .nonneg (.mix 13 2 1),
  .nonneg (.mix 13 2 2),
  .nonneg (.mix 13 3 1),
  .nonneg (.mix 13 4 1),
  .nonneg (.mix 13 5 1),
  .chosenZero false 11,
  .chosenZero false 12,
  .chosenZero false 14,
  .chosenZero false 15,
  .chosenZero true 0,
  .chosenZero true 1,
  .chosenZero true 2,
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

end Q9DisconnectedEightReplay51
