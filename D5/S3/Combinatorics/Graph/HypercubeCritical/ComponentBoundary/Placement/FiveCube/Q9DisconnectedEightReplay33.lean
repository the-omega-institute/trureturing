/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9DisconnectedEightReplay33
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact integer refutation for a disconnected eight-pure representative. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9IntegerProfileReplay
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9DisconnectedRowCatalogue

-- Generated from disconnected-exact.jsonl line 33 by generate.py.
-- Pure false masks [0, 1, 2, 4] and pure true masks [7, 11, 13, 14].
-- Row comments name the source and its explicit colour, mask and axis arguments.
-- Lean checks the annotations against the exact sparse rows and layout.

/-! Verified row and integer certificates for a transverse orbit representative. -/

set_option autoImplicit false

namespace Q9DisconnectedEightReplay33
open D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9IntegerProfileReplay

private def rows : List (Row 314) := [
  -- 0 matrix[0] lower · Q9ProfileRows.chosen_sum(false) [equality, right ≤ left]
  ⟨[(0, -1), (1, -1), (2, -1), (3, -1), (4, -1), (5, -1), (6, -1), (7, -1), (8, -1), (9, -1), (10, -1), (11, -1), (12, -1), (13, -1), (14, -1), (15, -1), (224, 3)], 0⟩,
  -- 1 matrix[1] lower · Q9ProfileRows.opposite_sum(false) [equality, right ≤ left]
  ⟨[(32, -1), (33, -1), (34, -1), (35, -1), (36, -1), (37, -1), (38, -1), (39, -1), (40, -1), (41, -1), (42, -1), (43, -1), (44, -1), (45, -1), (46, -1), (47, -1), (224, 3)], 0⟩,
  -- 2 matrix[1] upper · Q9ProfileRows.opposite_sum(false) [equality, left ≤ right]
  ⟨[(32, 1), (33, 1), (34, 1), (35, 1), (36, 1), (37, 1), (38, 1), (39, 1), (40, 1), (41, 1), (42, 1), (43, 1), (44, 1), (45, 1), (46, 1), (47, 1), (224, -3)], 0⟩,
  -- 3 matrix[2] upper · Q9ProfileRows.free_sum(false) [equality, left ≤ right]
  ⟨[(64, 1), (65, 1), (66, 1), (67, 1), (68, 1), (69, 1), (70, 1), (71, 1), (72, 1), (73, 1), (74, 1), (75, 1), (76, 1), (77, 1), (78, 1), (79, 1), (224, -5)], 0⟩,
  -- 4 matrix[3] lower · Q9ProfileRows.edge_sum(false, 0) [equality, right ≤ left]
  ⟨[(96, -1), (100, -1), (104, -1), (108, -1), (112, -1), (116, -1), (120, -1), (124, -1), (128, -1), (132, -1), (136, -1), (140, -1), (144, -1), (148, -1), (152, -1), (156, -1), (224, 1)], 0⟩,
  -- 5 matrix[4] lower · Q9ProfileRows.edge_sum(false, 1) [equality, right ≤ left]
  ⟨[(97, -1), (101, -1), (105, -1), (109, -1), (113, -1), (117, -1), (121, -1), (125, -1), (129, -1), (133, -1), (137, -1), (141, -1), (145, -1), (149, -1), (153, -1), (157, -1), (224, 1)], 0⟩,
  -- 6 matrix[5] lower · Q9ProfileRows.edge_sum(false, 2) [equality, right ≤ left]
  ⟨[(98, -1), (102, -1), (106, -1), (110, -1), (114, -1), (118, -1), (122, -1), (126, -1), (130, -1), (134, -1), (138, -1), (142, -1), (146, -1), (150, -1), (154, -1), (158, -1), (224, 1)], 0⟩,
  -- 7 matrix[6] lower · Q9ProfileRows.edge_sum(false, 3) [equality, right ≤ left]
  ⟨[(99, -1), (103, -1), (107, -1), (111, -1), (115, -1), (119, -1), (123, -1), (127, -1), (131, -1), (135, -1), (139, -1), (143, -1), (147, -1), (151, -1), (155, -1), (159, -1), (224, 1)], 0⟩,
  -- 8 matrix[6] upper · Q9ProfileRows.edge_sum(false, 3) [equality, left ≤ right]
  ⟨[(99, 1), (103, 1), (107, 1), (111, 1), (115, 1), (119, 1), (123, 1), (127, 1), (131, 1), (135, 1), (139, 1), (143, 1), (147, 1), (151, 1), (155, 1), (159, 1), (224, -1)], 0⟩,
  -- 9 matrix[7] upper · Q9ProfileRows.chosen_degree(false, 0) [equality, left ≤ right]
  ⟨[(0, 3), (64, -1), (96, -1), (97, -1), (98, -1), (99, -1)], 0⟩,
  -- 10 matrix[8] lower · Q9ProfileRows.opposite_degree(false, 0) [equality, right ≤ left]
  ⟨[(32, -3), (64, 1), (100, 1), (105, 1), (114, 1), (131, 1)], 0⟩,
  -- 11 matrix[10] upper · Q9ProfileRows.edge_target(false, 0, 0)
  ⟨[(33, -1), (96, 1)], 0⟩,
  -- 12 matrix[14] upper · Q9ProfileRows.edge_target(false, 0, 1)
  ⟨[(34, -1), (97, 1)], 0⟩,
  -- 13 matrix[18] upper · Q9ProfileRows.edge_target(false, 0, 2)
  ⟨[(36, -1), (98, 1)], 0⟩,
  -- 14 matrix[22] upper · Q9ProfileRows.edge_target(false, 0, 3)
  ⟨[(40, -1), (99, 1)], 0⟩,
  -- 15 matrix[25] upper · Q9ProfileRows.chosen_degree(false, 1) [equality, left ≤ right]
  ⟨[(1, 3), (65, -1), (100, -1), (101, -1), (102, -1), (103, -1)], 0⟩,
  -- 16 matrix[26] lower · Q9ProfileRows.opposite_degree(false, 1) [equality, right ≤ left]
  ⟨[(33, -3), (65, 1), (96, 1), (109, 1), (118, 1), (135, 1)], 0⟩,
  -- 17 matrix[32] upper · Q9ProfileRows.edge_target(false, 1, 1)
  ⟨[(35, -1), (101, 1)], 0⟩,
  -- 18 matrix[36] upper · Q9ProfileRows.edge_target(false, 1, 2)
  ⟨[(37, -1), (102, 1)], 0⟩,
  -- 19 matrix[40] upper · Q9ProfileRows.edge_target(false, 1, 3)
  ⟨[(41, -1), (103, 1)], 0⟩,
  -- 20 matrix[43] upper · Q9ProfileRows.chosen_degree(false, 2) [equality, left ≤ right]
  ⟨[(2, 3), (66, -1), (104, -1), (105, -1), (106, -1), (107, -1)], 0⟩,
  -- 21 matrix[44] lower · Q9ProfileRows.opposite_degree(false, 2) [equality, right ≤ left]
  ⟨[(34, -3), (66, 1), (97, 1), (108, 1), (122, 1), (139, 1)], 0⟩,
  -- 22 matrix[46] upper · Q9ProfileRows.edge_target(false, 2, 0)
  ⟨[(35, -1), (104, 1)], 0⟩,
  -- 23 matrix[50] upper · Q9ProfileRows.edge_target(false, 2, 1)
  ⟨[(32, -1), (105, 1)], 0⟩,
  -- 24 matrix[54] upper · Q9ProfileRows.edge_target(false, 2, 2)
  ⟨[(38, -1), (106, 1)], 0⟩,
  -- 25 matrix[58] upper · Q9ProfileRows.edge_target(false, 2, 3)
  ⟨[(42, -1), (107, 1)], 0⟩,
  -- 26 matrix[61] lower · Q9ProfileRows.chosen_degree(false, 3) [equality, right ≤ left]
  ⟨[(3, -3), (67, 1), (108, 1), (109, 1), (110, 1), (111, 1)], 0⟩,
  -- 27 matrix[61] upper · Q9ProfileRows.chosen_degree(false, 3) [equality, left ≤ right]
  ⟨[(3, 3), (67, -1), (108, -1), (109, -1), (110, -1), (111, -1)], 0⟩,
  -- 28 matrix[62] lower · Q9ProfileRows.opposite_degree(false, 3) [equality, right ≤ left]
  ⟨[(35, -3), (67, 1), (101, 1), (104, 1), (126, 1), (143, 1)], 0⟩,
  -- 29 matrix[62] upper · Q9ProfileRows.opposite_degree(false, 3) [equality, left ≤ right]
  ⟨[(35, 3), (67, -1), (101, -1), (104, -1), (126, -1), (143, -1)], 0⟩,
  -- 30 matrix[71] upper · Q9ProfileRows.edge_source(false, 3, 2)
  ⟨[(3, -1), (110, 1)], 0⟩,
  -- 31 matrix[72] upper · Q9ProfileRows.edge_target(false, 3, 2)
  ⟨[(39, -1), (110, 1)], 0⟩,
  -- 32 matrix[76] upper · Q9ProfileRows.edge_target(false, 3, 3)
  ⟨[(43, -1), (111, 1)], 0⟩,
  -- 33 matrix[79] upper · Q9ProfileRows.chosen_degree(false, 4) [equality, left ≤ right]
  ⟨[(4, 3), (68, -1), (112, -1), (113, -1), (114, -1), (115, -1)], 0⟩,
  -- 34 matrix[80] lower · Q9ProfileRows.opposite_degree(false, 4) [equality, right ≤ left]
  ⟨[(36, -3), (68, 1), (98, 1), (116, 1), (121, 1), (147, 1)], 0⟩,
  -- 35 matrix[82] upper · Q9ProfileRows.edge_target(false, 4, 0)
  ⟨[(37, -1), (112, 1)], 0⟩,
  -- 36 matrix[86] upper · Q9ProfileRows.edge_target(false, 4, 1)
  ⟨[(38, -1), (113, 1)], 0⟩,
  -- 37 matrix[94] upper · Q9ProfileRows.edge_target(false, 4, 3)
  ⟨[(44, -1), (115, 1)], 0⟩,
  -- 38 matrix[97] lower · Q9ProfileRows.chosen_degree(false, 5) [equality, right ≤ left]
  ⟨[(5, -3), (69, 1), (116, 1), (117, 1), (118, 1), (119, 1)], 0⟩,
  -- 39 matrix[97] upper · Q9ProfileRows.chosen_degree(false, 5) [equality, left ≤ right]
  ⟨[(5, 3), (69, -1), (116, -1), (117, -1), (118, -1), (119, -1)], 0⟩,
  -- 40 matrix[98] lower · Q9ProfileRows.opposite_degree(false, 5) [equality, right ≤ left]
  ⟨[(37, -3), (69, 1), (102, 1), (112, 1), (125, 1), (151, 1)], 0⟩,
  -- 41 matrix[98] upper · Q9ProfileRows.opposite_degree(false, 5) [equality, left ≤ right]
  ⟨[(37, 3), (69, -1), (102, -1), (112, -1), (125, -1), (151, -1)], 0⟩,
  -- 42 matrix[103] upper · Q9ProfileRows.edge_source(false, 5, 1)
  ⟨[(5, -1), (117, 1)], 0⟩,
  -- 43 matrix[104] upper · Q9ProfileRows.edge_target(false, 5, 1)
  ⟨[(39, -1), (117, 1)], 0⟩,
  -- 44 matrix[112] upper · Q9ProfileRows.edge_target(false, 5, 3)
  ⟨[(45, -1), (119, 1)], 0⟩,
  -- 45 matrix[115] lower · Q9ProfileRows.chosen_degree(false, 6) [equality, right ≤ left]
  ⟨[(6, -3), (70, 1), (120, 1), (121, 1), (122, 1), (123, 1)], 0⟩,
  -- 46 matrix[115] upper · Q9ProfileRows.chosen_degree(false, 6) [equality, left ≤ right]
  ⟨[(6, 3), (70, -1), (120, -1), (121, -1), (122, -1), (123, -1)], 0⟩,
  -- 47 matrix[116] lower · Q9ProfileRows.opposite_degree(false, 6) [equality, right ≤ left]
  ⟨[(38, -3), (70, 1), (106, 1), (113, 1), (124, 1), (155, 1)], 0⟩,
  -- 48 matrix[116] upper · Q9ProfileRows.opposite_degree(false, 6) [equality, left ≤ right]
  ⟨[(38, 3), (70, -1), (106, -1), (113, -1), (124, -1), (155, -1)], 0⟩,
  -- 49 matrix[117] upper · Q9ProfileRows.edge_source(false, 6, 0)
  ⟨[(6, -1), (120, 1)], 0⟩,
  -- 50 matrix[118] upper · Q9ProfileRows.edge_target(false, 6, 0)
  ⟨[(39, -1), (120, 1)], 0⟩,
  -- 51 matrix[130] upper · Q9ProfileRows.edge_target(false, 6, 3)
  ⟨[(46, -1), (123, 1)], 0⟩,
  -- 52 matrix[133] lower · Q9ProfileRows.chosen_degree(false, 7) [equality, right ≤ left]
  ⟨[(7, -3), (71, 1), (124, 1), (125, 1), (126, 1), (127, 1)], 0⟩,
  -- 53 matrix[133] upper · Q9ProfileRows.chosen_degree(false, 7) [equality, left ≤ right]
  ⟨[(7, 3), (71, -1), (124, -1), (125, -1), (126, -1), (127, -1)], 0⟩,
  -- 54 matrix[134] lower · Q9ProfileRows.opposite_degree(false, 7) [equality, right ≤ left]
  ⟨[(39, -3), (71, 1), (110, 1), (117, 1), (120, 1), (159, 1)], 0⟩,
  -- 55 matrix[134] upper · Q9ProfileRows.opposite_degree(false, 7) [equality, left ≤ right]
  ⟨[(39, 3), (71, -1), (110, -1), (117, -1), (120, -1), (159, -1)], 0⟩,
  -- 56 matrix[135] upper · Q9ProfileRows.edge_source(false, 7, 0)
  ⟨[(7, -1), (124, 1)], 0⟩,
  -- 57 matrix[139] upper · Q9ProfileRows.edge_source(false, 7, 1)
  ⟨[(7, -1), (125, 1)], 0⟩,
  -- 58 matrix[143] upper · Q9ProfileRows.edge_source(false, 7, 2)
  ⟨[(7, -1), (126, 1)], 0⟩,
  -- 59 matrix[147] upper · Q9ProfileRows.edge_source(false, 7, 3)
  ⟨[(7, -1), (127, 1)], 0⟩,
  -- 60 matrix[151] lower · Q9ProfileRows.chosen_degree(false, 8) [equality, right ≤ left]
  ⟨[(8, -3), (72, 1), (128, 1), (129, 1), (130, 1), (131, 1)], 0⟩,
  -- 61 matrix[152] lower · Q9ProfileRows.opposite_degree(false, 8) [equality, right ≤ left]
  ⟨[(40, -3), (72, 1), (99, 1), (132, 1), (137, 1), (146, 1)], 0⟩,
  -- 62 matrix[152] upper · Q9ProfileRows.opposite_degree(false, 8) [equality, left ≤ right]
  ⟨[(40, 3), (72, -1), (99, -1), (132, -1), (137, -1), (146, -1)], 0⟩,
  -- 63 matrix[169] lower · Q9ProfileRows.chosen_degree(false, 9) [equality, right ≤ left]
  ⟨[(9, -3), (73, 1), (132, 1), (133, 1), (134, 1), (135, 1)], 0⟩,
  -- 64 matrix[170] upper · Q9ProfileRows.opposite_degree(false, 9) [equality, left ≤ right]
  ⟨[(41, 3), (73, -1), (103, -1), (128, -1), (141, -1), (150, -1)], 0⟩,
  -- 65 matrix[176] upper · Q9ProfileRows.edge_target(false, 9, 1)
  ⟨[(43, -1), (133, 1)], 0⟩,
  -- 66 matrix[180] upper · Q9ProfileRows.edge_target(false, 9, 2)
  ⟨[(45, -1), (134, 1)], 0⟩,
  -- 67 matrix[187] lower · Q9ProfileRows.chosen_degree(false, 10) [equality, right ≤ left]
  ⟨[(10, -3), (74, 1), (136, 1), (137, 1), (138, 1), (139, 1)], 0⟩,
  -- 68 matrix[188] upper · Q9ProfileRows.opposite_degree(false, 10) [equality, left ≤ right]
  ⟨[(42, 3), (74, -1), (107, -1), (129, -1), (140, -1), (154, -1)], 0⟩,
  -- 69 matrix[190] upper · Q9ProfileRows.edge_target(false, 10, 0)
  ⟨[(43, -1), (136, 1)], 0⟩,
  -- 70 matrix[198] upper · Q9ProfileRows.edge_target(false, 10, 2)
  ⟨[(46, -1), (138, 1)], 0⟩,
  -- 71 matrix[205] lower · Q9ProfileRows.chosen_degree(false, 11) [equality, right ≤ left]
  ⟨[(11, -3), (75, 1), (140, 1), (141, 1), (142, 1), (143, 1)], 0⟩,
  -- 72 matrix[206] upper · Q9ProfileRows.opposite_degree(false, 11) [equality, left ≤ right]
  ⟨[(43, 3), (75, -1), (111, -1), (133, -1), (136, -1), (158, -1)], 0⟩,
  -- 73 matrix[207] upper · Q9ProfileRows.edge_source(false, 11, 0)
  ⟨[(11, -1), (140, 1)], 0⟩,
  -- 74 matrix[211] upper · Q9ProfileRows.edge_source(false, 11, 1)
  ⟨[(11, -1), (141, 1)], 0⟩,
  -- 75 matrix[215] upper · Q9ProfileRows.edge_source(false, 11, 2)
  ⟨[(11, -1), (142, 1)], 0⟩,
  -- 76 matrix[219] upper · Q9ProfileRows.edge_source(false, 11, 3)
  ⟨[(11, -1), (143, 1)], 0⟩,
  -- 77 matrix[223] lower · Q9ProfileRows.chosen_degree(false, 12) [equality, right ≤ left]
  ⟨[(12, -3), (76, 1), (144, 1), (145, 1), (146, 1), (147, 1)], 0⟩,
  -- 78 matrix[224] lower · Q9ProfileRows.opposite_degree(false, 12) [equality, right ≤ left]
  ⟨[(44, -3), (76, 1), (115, 1), (130, 1), (148, 1), (153, 1)], 0⟩,
  -- 79 matrix[224] upper · Q9ProfileRows.opposite_degree(false, 12) [equality, left ≤ right]
  ⟨[(44, 3), (76, -1), (115, -1), (130, -1), (148, -1), (153, -1)], 0⟩,
  -- 80 matrix[226] upper · Q9ProfileRows.edge_target(false, 12, 0)
  ⟨[(45, -1), (144, 1)], 0⟩,
  -- 81 matrix[230] upper · Q9ProfileRows.edge_target(false, 12, 1)
  ⟨[(46, -1), (145, 1)], 0⟩,
  -- 82 matrix[237] upper · Q9ProfileRows.edge_source(false, 12, 3)
  ⟨[(12, -1), (147, 1)], 0⟩,
  -- 83 matrix[241] lower · Q9ProfileRows.chosen_degree(false, 13) [equality, right ≤ left]
  ⟨[(13, -3), (77, 1), (148, 1), (149, 1), (150, 1), (151, 1)], 0⟩,
  -- 84 matrix[242] upper · Q9ProfileRows.opposite_degree(false, 13) [equality, left ≤ right]
  ⟨[(45, 3), (77, -1), (119, -1), (134, -1), (144, -1), (157, -1)], 0⟩,
  -- 85 matrix[243] upper · Q9ProfileRows.edge_source(false, 13, 0)
  ⟨[(13, -1), (148, 1)], 0⟩,
  -- 86 matrix[247] upper · Q9ProfileRows.edge_source(false, 13, 1)
  ⟨[(13, -1), (149, 1)], 0⟩,
  -- 87 matrix[251] upper · Q9ProfileRows.edge_source(false, 13, 2)
  ⟨[(13, -1), (150, 1)], 0⟩,
  -- 88 matrix[255] upper · Q9ProfileRows.edge_source(false, 13, 3)
  ⟨[(13, -1), (151, 1)], 0⟩,
  -- 89 matrix[259] lower · Q9ProfileRows.chosen_degree(false, 14) [equality, right ≤ left]
  ⟨[(14, -3), (78, 1), (152, 1), (153, 1), (154, 1), (155, 1)], 0⟩,
  -- 90 matrix[260] upper · Q9ProfileRows.opposite_degree(false, 14) [equality, left ≤ right]
  ⟨[(46, 3), (78, -1), (123, -1), (138, -1), (145, -1), (156, -1)], 0⟩,
  -- 91 matrix[261] upper · Q9ProfileRows.edge_source(false, 14, 0)
  ⟨[(14, -1), (152, 1)], 0⟩,
  -- 92 matrix[265] upper · Q9ProfileRows.edge_source(false, 14, 1)
  ⟨[(14, -1), (153, 1)], 0⟩,
  -- 93 matrix[269] upper · Q9ProfileRows.edge_source(false, 14, 2)
  ⟨[(14, -1), (154, 1)], 0⟩,
  -- 94 matrix[273] upper · Q9ProfileRows.edge_source(false, 14, 3)
  ⟨[(14, -1), (155, 1)], 0⟩,
  -- 95 matrix[277] lower · Q9ProfileRows.chosen_degree(false, 15) [equality, right ≤ left]
  ⟨[(15, -3), (79, 1), (156, 1), (157, 1), (158, 1), (159, 1)], 0⟩,
  -- 96 matrix[277] upper · Q9ProfileRows.chosen_degree(false, 15) [equality, left ≤ right]
  ⟨[(15, 3), (79, -1), (156, -1), (157, -1), (158, -1), (159, -1)], 0⟩,
  -- 97 matrix[278] lower · Q9ProfileRows.opposite_degree(false, 15) [equality, right ≤ left]
  ⟨[(47, -3), (79, 1), (127, 1), (142, 1), (149, 1), (152, 1)], 0⟩,
  -- 98 matrix[278] upper · Q9ProfileRows.opposite_degree(false, 15) [equality, left ≤ right]
  ⟨[(47, 3), (79, -1), (127, -1), (142, -1), (149, -1), (152, -1)], 0⟩,
  -- 99 matrix[280] upper · Q9ProfileRows.edge_target(false, 15, 0)
  ⟨[(46, -1), (156, 1)], 0⟩,
  -- 100 matrix[284] upper · Q9ProfileRows.edge_target(false, 15, 1)
  ⟨[(45, -1), (157, 1)], 0⟩,
  -- 101 matrix[288] upper · Q9ProfileRows.edge_target(false, 15, 2)
  ⟨[(43, -1), (158, 1)], 0⟩,
  -- 102 matrix[292] upper · Q9ProfileRows.edge_target(false, 15, 3)
  ⟨[(39, -1), (159, 1)], 0⟩,
  -- 103 matrix[295] lower · Q9ProfileRows.chosen_sum(true) [equality, right ≤ left]
  ⟨[(16, -1), (17, -1), (18, -1), (19, -1), (20, -1), (21, -1), (22, -1), (23, -1), (24, -1), (25, -1), (26, -1), (27, -1), (28, -1), (29, -1), (30, -1), (31, -1), (225, 3)], 0⟩,
  -- 104 matrix[296] lower · Q9ProfileRows.opposite_sum(true) [equality, right ≤ left]
  ⟨[(48, -1), (49, -1), (50, -1), (51, -1), (52, -1), (53, -1), (54, -1), (55, -1), (56, -1), (57, -1), (58, -1), (59, -1), (60, -1), (61, -1), (62, -1), (63, -1), (225, 3)], 0⟩,
  -- 105 matrix[297] lower · Q9ProfileRows.free_sum(true) [equality, right ≤ left]
  ⟨[(80, -1), (81, -1), (82, -1), (83, -1), (84, -1), (85, -1), (86, -1), (87, -1), (88, -1), (89, -1), (90, -1), (91, -1), (92, -1), (93, -1), (94, -1), (95, -1), (225, 5)], 0⟩,
  -- 106 matrix[298] lower · Q9ProfileRows.edge_sum(true, 0) [equality, right ≤ left]
  ⟨[(160, -1), (164, -1), (168, -1), (172, -1), (176, -1), (180, -1), (184, -1), (188, -1), (192, -1), (196, -1), (200, -1), (204, -1), (208, -1), (212, -1), (216, -1), (220, -1), (225, 1)], 0⟩,
  -- 107 matrix[298] upper · Q9ProfileRows.edge_sum(true, 0) [equality, left ≤ right]
  ⟨[(160, 1), (164, 1), (168, 1), (172, 1), (176, 1), (180, 1), (184, 1), (188, 1), (192, 1), (196, 1), (200, 1), (204, 1), (208, 1), (212, 1), (216, 1), (220, 1), (225, -1)], 0⟩,
  -- 108 matrix[299] lower · Q9ProfileRows.edge_sum(true, 1) [equality, right ≤ left]
  ⟨[(161, -1), (165, -1), (169, -1), (173, -1), (177, -1), (181, -1), (185, -1), (189, -1), (193, -1), (197, -1), (201, -1), (205, -1), (209, -1), (213, -1), (217, -1), (221, -1), (225, 1)], 0⟩,
  -- 109 matrix[299] upper · Q9ProfileRows.edge_sum(true, 1) [equality, left ≤ right]
  ⟨[(161, 1), (165, 1), (169, 1), (173, 1), (177, 1), (181, 1), (185, 1), (189, 1), (193, 1), (197, 1), (201, 1), (205, 1), (209, 1), (213, 1), (217, 1), (221, 1), (225, -1)], 0⟩,
  -- 110 matrix[300] lower · Q9ProfileRows.edge_sum(true, 2) [equality, right ≤ left]
  ⟨[(162, -1), (166, -1), (170, -1), (174, -1), (178, -1), (182, -1), (186, -1), (190, -1), (194, -1), (198, -1), (202, -1), (206, -1), (210, -1), (214, -1), (218, -1), (222, -1), (225, 1)], 0⟩,
  -- 111 matrix[300] upper · Q9ProfileRows.edge_sum(true, 2) [equality, left ≤ right]
  ⟨[(162, 1), (166, 1), (170, 1), (174, 1), (178, 1), (182, 1), (186, 1), (190, 1), (194, 1), (198, 1), (202, 1), (206, 1), (210, 1), (214, 1), (218, 1), (222, 1), (225, -1)], 0⟩,
  -- 112 matrix[301] lower · Q9ProfileRows.edge_sum(true, 3) [equality, right ≤ left]
  ⟨[(163, -1), (167, -1), (171, -1), (175, -1), (179, -1), (183, -1), (187, -1), (191, -1), (195, -1), (199, -1), (203, -1), (207, -1), (211, -1), (215, -1), (219, -1), (223, -1), (225, 1)], 0⟩,
  -- 113 matrix[302] lower · Q9ProfileRows.chosen_degree(true, 0) [equality, right ≤ left]
  ⟨[(16, -3), (80, 1), (160, 1), (161, 1), (162, 1), (163, 1)], 0⟩,
  -- 114 matrix[302] upper · Q9ProfileRows.chosen_degree(true, 0) [equality, left ≤ right]
  ⟨[(16, 3), (80, -1), (160, -1), (161, -1), (162, -1), (163, -1)], 0⟩,
  -- 115 matrix[303] lower · Q9ProfileRows.opposite_degree(true, 0) [equality, right ≤ left]
  ⟨[(48, -3), (80, 1), (164, 1), (169, 1), (178, 1), (195, 1)], 0⟩,
  -- 116 matrix[303] upper · Q9ProfileRows.opposite_degree(true, 0) [equality, left ≤ right]
  ⟨[(48, 3), (80, -1), (164, -1), (169, -1), (178, -1), (195, -1)], 0⟩,
  -- 117 matrix[304] upper · Q9ProfileRows.edge_source(true, 0, 0)
  ⟨[(16, -1), (160, 1)], 0⟩,
  -- 118 matrix[305] upper · Q9ProfileRows.edge_target(true, 0, 0)
  ⟨[(49, -1), (160, 1)], 0⟩,
  -- 119 matrix[309] upper · Q9ProfileRows.edge_target(true, 0, 1)
  ⟨[(50, -1), (161, 1)], 0⟩,
  -- 120 matrix[312] upper · Q9ProfileRows.edge_source(true, 0, 2)
  ⟨[(16, -1), (162, 1)], 0⟩,
  -- 121 matrix[313] upper · Q9ProfileRows.edge_target(true, 0, 2)
  ⟨[(52, -1), (162, 1)], 0⟩,
  -- 122 matrix[316] upper · Q9ProfileRows.edge_source(true, 0, 3)
  ⟨[(16, -1), (163, 1)], 0⟩,
  -- 123 matrix[320] lower · Q9ProfileRows.chosen_degree(true, 1) [equality, right ≤ left]
  ⟨[(17, -3), (81, 1), (164, 1), (165, 1), (166, 1), (167, 1)], 0⟩,
  -- 124 matrix[320] upper · Q9ProfileRows.chosen_degree(true, 1) [equality, left ≤ right]
  ⟨[(17, 3), (81, -1), (164, -1), (165, -1), (166, -1), (167, -1)], 0⟩,
  -- 125 matrix[321] lower · Q9ProfileRows.opposite_degree(true, 1) [equality, right ≤ left]
  ⟨[(49, -3), (81, 1), (160, 1), (173, 1), (182, 1), (199, 1)], 0⟩,
  -- 126 matrix[321] upper · Q9ProfileRows.opposite_degree(true, 1) [equality, left ≤ right]
  ⟨[(49, 3), (81, -1), (160, -1), (173, -1), (182, -1), (199, -1)], 0⟩,
  -- 127 matrix[323] upper · Q9ProfileRows.edge_target(true, 1, 0)
  ⟨[(48, -1), (164, 1)], 0⟩,
  -- 128 matrix[326] upper · Q9ProfileRows.edge_source(true, 1, 1)
  ⟨[(17, -1), (165, 1)], 0⟩,
  -- 129 matrix[330] upper · Q9ProfileRows.edge_source(true, 1, 2)
  ⟨[(17, -1), (166, 1)], 0⟩,
  -- 130 matrix[334] upper · Q9ProfileRows.edge_source(true, 1, 3)
  ⟨[(17, -1), (167, 1)], 0⟩,
  -- 131 matrix[338] lower · Q9ProfileRows.chosen_degree(true, 2) [equality, right ≤ left]
  ⟨[(18, -3), (82, 1), (168, 1), (169, 1), (170, 1), (171, 1)], 0⟩,
  -- 132 matrix[339] lower · Q9ProfileRows.opposite_degree(true, 2) [equality, right ≤ left]
  ⟨[(50, -3), (82, 1), (161, 1), (172, 1), (186, 1), (203, 1)], 0⟩,
  -- 133 matrix[339] upper · Q9ProfileRows.opposite_degree(true, 2) [equality, left ≤ right]
  ⟨[(50, 3), (82, -1), (161, -1), (172, -1), (186, -1), (203, -1)], 0⟩,
  -- 134 matrix[340] upper · Q9ProfileRows.edge_source(true, 2, 0)
  ⟨[(18, -1), (168, 1)], 0⟩,
  -- 135 matrix[344] upper · Q9ProfileRows.edge_source(true, 2, 1)
  ⟨[(18, -1), (169, 1)], 0⟩,
  -- 136 matrix[345] upper · Q9ProfileRows.edge_target(true, 2, 1)
  ⟨[(48, -1), (169, 1)], 0⟩,
  -- 137 matrix[348] upper · Q9ProfileRows.edge_source(true, 2, 2)
  ⟨[(18, -1), (170, 1)], 0⟩,
  -- 138 matrix[352] upper · Q9ProfileRows.edge_source(true, 2, 3)
  ⟨[(18, -1), (171, 1)], 0⟩,
  -- 139 matrix[356] lower · Q9ProfileRows.chosen_degree(true, 3) [equality, right ≤ left]
  ⟨[(19, -3), (83, 1), (172, 1), (173, 1), (174, 1), (175, 1)], 0⟩,
  -- 140 matrix[356] upper · Q9ProfileRows.chosen_degree(true, 3) [equality, left ≤ right]
  ⟨[(19, 3), (83, -1), (172, -1), (173, -1), (174, -1), (175, -1)], 0⟩,
  -- 141 matrix[357] lower · Q9ProfileRows.opposite_degree(true, 3) [equality, right ≤ left]
  ⟨[(51, -3), (83, 1), (165, 1), (168, 1), (190, 1), (207, 1)], 0⟩,
  -- 142 matrix[357] upper · Q9ProfileRows.opposite_degree(true, 3) [equality, left ≤ right]
  ⟨[(51, 3), (83, -1), (165, -1), (168, -1), (190, -1), (207, -1)], 0⟩,
  -- 143 matrix[359] upper · Q9ProfileRows.edge_target(true, 3, 0)
  ⟨[(50, -1), (172, 1)], 0⟩,
  -- 144 matrix[363] upper · Q9ProfileRows.edge_target(true, 3, 1)
  ⟨[(49, -1), (173, 1)], 0⟩,
  -- 145 matrix[374] lower · Q9ProfileRows.chosen_degree(true, 4) [equality, right ≤ left]
  ⟨[(20, -3), (84, 1), (176, 1), (177, 1), (178, 1), (179, 1)], 0⟩,
  -- 146 matrix[375] upper · Q9ProfileRows.opposite_degree(true, 4) [equality, left ≤ right]
  ⟨[(52, 3), (84, -1), (162, -1), (180, -1), (185, -1), (211, -1)], 0⟩,
  -- 147 matrix[376] upper · Q9ProfileRows.edge_source(true, 4, 0)
  ⟨[(20, -1), (176, 1)], 0⟩,
  -- 148 matrix[380] upper · Q9ProfileRows.edge_source(true, 4, 1)
  ⟨[(20, -1), (177, 1)], 0⟩,
  -- 149 matrix[388] upper · Q9ProfileRows.edge_source(true, 4, 3)
  ⟨[(20, -1), (179, 1)], 0⟩,
  -- 150 matrix[392] lower · Q9ProfileRows.chosen_degree(true, 5) [equality, right ≤ left]
  ⟨[(21, -3), (85, 1), (180, 1), (181, 1), (182, 1), (183, 1)], 0⟩,
  -- 151 matrix[392] upper · Q9ProfileRows.chosen_degree(true, 5) [equality, left ≤ right]
  ⟨[(21, 3), (85, -1), (180, -1), (181, -1), (182, -1), (183, -1)], 0⟩,
  -- 152 matrix[393] lower · Q9ProfileRows.opposite_degree(true, 5) [equality, right ≤ left]
  ⟨[(53, -3), (85, 1), (166, 1), (176, 1), (189, 1), (215, 1)], 0⟩,
  -- 153 matrix[393] upper · Q9ProfileRows.opposite_degree(true, 5) [equality, left ≤ right]
  ⟨[(53, 3), (85, -1), (166, -1), (176, -1), (189, -1), (215, -1)], 0⟩,
  -- 154 matrix[395] upper · Q9ProfileRows.edge_target(true, 5, 0)
  ⟨[(52, -1), (180, 1)], 0⟩,
  -- 155 matrix[403] upper · Q9ProfileRows.edge_target(true, 5, 2)
  ⟨[(49, -1), (182, 1)], 0⟩,
  -- 156 matrix[410] upper · Q9ProfileRows.chosen_degree(true, 6) [equality, left ≤ right]
  ⟨[(22, 3), (86, -1), (184, -1), (185, -1), (186, -1), (187, -1)], 0⟩,
  -- 157 matrix[411] lower · Q9ProfileRows.opposite_degree(true, 6) [equality, right ≤ left]
  ⟨[(54, -3), (86, 1), (170, 1), (177, 1), (188, 1), (219, 1)], 0⟩,
  -- 158 matrix[411] upper · Q9ProfileRows.opposite_degree(true, 6) [equality, left ≤ right]
  ⟨[(54, 3), (86, -1), (170, -1), (177, -1), (188, -1), (219, -1)], 0⟩,
  -- 159 matrix[417] upper · Q9ProfileRows.edge_target(true, 6, 1)
  ⟨[(52, -1), (185, 1)], 0⟩,
  -- 160 matrix[421] upper · Q9ProfileRows.edge_target(true, 6, 2)
  ⟨[(50, -1), (186, 1)], 0⟩,
  -- 161 matrix[428] upper · Q9ProfileRows.chosen_degree(true, 7) [equality, left ≤ right]
  ⟨[(23, 3), (87, -1), (188, -1), (189, -1), (190, -1), (191, -1)], 0⟩,
  -- 162 matrix[429] lower · Q9ProfileRows.opposite_degree(true, 7) [equality, right ≤ left]
  ⟨[(55, -3), (87, 1), (174, 1), (181, 1), (184, 1), (223, 1)], 0⟩,
  -- 163 matrix[431] upper · Q9ProfileRows.edge_target(true, 7, 0)
  ⟨[(54, -1), (188, 1)], 0⟩,
  -- 164 matrix[435] upper · Q9ProfileRows.edge_target(true, 7, 1)
  ⟨[(53, -1), (189, 1)], 0⟩,
  -- 165 matrix[439] upper · Q9ProfileRows.edge_target(true, 7, 2)
  ⟨[(51, -1), (190, 1)], 0⟩,
  -- 166 matrix[443] upper · Q9ProfileRows.edge_target(true, 7, 3)
  ⟨[(63, -1), (191, 1)], 0⟩,
  -- 167 matrix[446] lower · Q9ProfileRows.chosen_degree(true, 8) [equality, right ≤ left]
  ⟨[(24, -3), (88, 1), (192, 1), (193, 1), (194, 1), (195, 1)], 0⟩,
  -- 168 matrix[446] upper · Q9ProfileRows.chosen_degree(true, 8) [equality, left ≤ right]
  ⟨[(24, 3), (88, -1), (192, -1), (193, -1), (194, -1), (195, -1)], 0⟩,
  -- 169 matrix[447] upper · Q9ProfileRows.opposite_degree(true, 8) [equality, left ≤ right]
  ⟨[(56, 3), (88, -1), (163, -1), (196, -1), (201, -1), (210, -1)], 0⟩,
  -- 170 matrix[461] upper · Q9ProfileRows.edge_target(true, 8, 3)
  ⟨[(48, -1), (195, 1)], 0⟩,
  -- 171 matrix[464] lower · Q9ProfileRows.chosen_degree(true, 9) [equality, right ≤ left]
  ⟨[(25, -3), (89, 1), (196, 1), (197, 1), (198, 1), (199, 1)], 0⟩,
  -- 172 matrix[465] lower · Q9ProfileRows.opposite_degree(true, 9) [equality, right ≤ left]
  ⟨[(57, -3), (89, 1), (167, 1), (192, 1), (205, 1), (214, 1)], 0⟩,
  -- 173 matrix[465] upper · Q9ProfileRows.opposite_degree(true, 9) [equality, left ≤ right]
  ⟨[(57, 3), (89, -1), (167, -1), (192, -1), (205, -1), (214, -1)], 0⟩,
  -- 174 matrix[467] upper · Q9ProfileRows.edge_target(true, 9, 0)
  ⟨[(56, -1), (196, 1)], 0⟩,
  -- 175 matrix[482] lower · Q9ProfileRows.chosen_degree(true, 10) [equality, right ≤ left]
  ⟨[(26, -3), (90, 1), (200, 1), (201, 1), (202, 1), (203, 1)], 0⟩,
  -- 176 matrix[483] lower · Q9ProfileRows.opposite_degree(true, 10) [equality, right ≤ left]
  ⟨[(58, -3), (90, 1), (171, 1), (193, 1), (204, 1), (218, 1)], 0⟩,
  -- 177 matrix[483] upper · Q9ProfileRows.opposite_degree(true, 10) [equality, left ≤ right]
  ⟨[(58, 3), (90, -1), (171, -1), (193, -1), (204, -1), (218, -1)], 0⟩,
  -- 178 matrix[488] upper · Q9ProfileRows.edge_source(true, 10, 1)
  ⟨[(26, -1), (201, 1)], 0⟩,
  -- 179 matrix[489] upper · Q9ProfileRows.edge_target(true, 10, 1)
  ⟨[(56, -1), (201, 1)], 0⟩,
  -- 180 matrix[500] lower · Q9ProfileRows.chosen_degree(true, 11) [equality, right ≤ left]
  ⟨[(27, -3), (91, 1), (204, 1), (205, 1), (206, 1), (207, 1)], 0⟩,
  -- 181 matrix[500] upper · Q9ProfileRows.chosen_degree(true, 11) [equality, left ≤ right]
  ⟨[(27, 3), (91, -1), (204, -1), (205, -1), (206, -1), (207, -1)], 0⟩,
  -- 182 matrix[501] lower · Q9ProfileRows.opposite_degree(true, 11) [equality, right ≤ left]
  ⟨[(59, -3), (91, 1), (175, 1), (197, 1), (200, 1), (222, 1)], 0⟩,
  -- 183 matrix[501] upper · Q9ProfileRows.opposite_degree(true, 11) [equality, left ≤ right]
  ⟨[(59, 3), (91, -1), (175, -1), (197, -1), (200, -1), (222, -1)], 0⟩,
  -- 184 matrix[503] upper · Q9ProfileRows.edge_target(true, 11, 0)
  ⟨[(58, -1), (204, 1)], 0⟩,
  -- 185 matrix[507] upper · Q9ProfileRows.edge_target(true, 11, 1)
  ⟨[(57, -1), (205, 1)], 0⟩,
  -- 186 matrix[511] upper · Q9ProfileRows.edge_target(true, 11, 2)
  ⟨[(63, -1), (206, 1)], 0⟩,
  -- 187 matrix[515] upper · Q9ProfileRows.edge_target(true, 11, 3)
  ⟨[(51, -1), (207, 1)], 0⟩,
  -- 188 matrix[518] lower · Q9ProfileRows.chosen_degree(true, 12) [equality, right ≤ left]
  ⟨[(28, -3), (92, 1), (208, 1), (209, 1), (210, 1), (211, 1)], 0⟩,
  -- 189 matrix[519] lower · Q9ProfileRows.opposite_degree(true, 12) [equality, right ≤ left]
  ⟨[(60, -3), (92, 1), (179, 1), (194, 1), (212, 1), (217, 1)], 0⟩,
  -- 190 matrix[519] upper · Q9ProfileRows.opposite_degree(true, 12) [equality, left ≤ right]
  ⟨[(60, 3), (92, -1), (179, -1), (194, -1), (212, -1), (217, -1)], 0⟩,
  -- 191 matrix[529] upper · Q9ProfileRows.edge_target(true, 12, 2)
  ⟨[(56, -1), (210, 1)], 0⟩,
  -- 192 matrix[532] upper · Q9ProfileRows.edge_source(true, 12, 3)
  ⟨[(28, -1), (211, 1)], 0⟩,
  -- 193 matrix[536] lower · Q9ProfileRows.chosen_degree(true, 13) [equality, right ≤ left]
  ⟨[(29, -3), (93, 1), (212, 1), (213, 1), (214, 1), (215, 1)], 0⟩,
  -- 194 matrix[536] upper · Q9ProfileRows.chosen_degree(true, 13) [equality, left ≤ right]
  ⟨[(29, 3), (93, -1), (212, -1), (213, -1), (214, -1), (215, -1)], 0⟩,
  -- 195 matrix[537] lower · Q9ProfileRows.opposite_degree(true, 13) [equality, right ≤ left]
  ⟨[(61, -3), (93, 1), (183, 1), (198, 1), (208, 1), (221, 1)], 0⟩,
  -- 196 matrix[537] upper · Q9ProfileRows.opposite_degree(true, 13) [equality, left ≤ right]
  ⟨[(61, 3), (93, -1), (183, -1), (198, -1), (208, -1), (221, -1)], 0⟩,
  -- 197 matrix[539] upper · Q9ProfileRows.edge_target(true, 13, 0)
  ⟨[(60, -1), (212, 1)], 0⟩,
  -- 198 matrix[547] upper · Q9ProfileRows.edge_target(true, 13, 2)
  ⟨[(57, -1), (214, 1)], 0⟩,
  -- 199 matrix[551] upper · Q9ProfileRows.edge_target(true, 13, 3)
  ⟨[(53, -1), (215, 1)], 0⟩,
  -- 200 matrix[554] lower · Q9ProfileRows.chosen_degree(true, 14) [equality, right ≤ left]
  ⟨[(30, -3), (94, 1), (216, 1), (217, 1), (218, 1), (219, 1)], 0⟩,
  -- 201 matrix[554] upper · Q9ProfileRows.chosen_degree(true, 14) [equality, left ≤ right]
  ⟨[(30, 3), (94, -1), (216, -1), (217, -1), (218, -1), (219, -1)], 0⟩,
  -- 202 matrix[555] lower · Q9ProfileRows.opposite_degree(true, 14) [equality, right ≤ left]
  ⟨[(62, -3), (94, 1), (187, 1), (202, 1), (209, 1), (220, 1)], 0⟩,
  -- 203 matrix[561] upper · Q9ProfileRows.edge_target(true, 14, 1)
  ⟨[(60, -1), (217, 1)], 0⟩,
  -- 204 matrix[565] upper · Q9ProfileRows.edge_target(true, 14, 2)
  ⟨[(58, -1), (218, 1)], 0⟩,
  -- 205 matrix[569] upper · Q9ProfileRows.edge_target(true, 14, 3)
  ⟨[(54, -1), (219, 1)], 0⟩,
  -- 206 matrix[572] lower · Q9ProfileRows.chosen_degree(true, 15) [equality, right ≤ left]
  ⟨[(31, -3), (95, 1), (220, 1), (221, 1), (222, 1), (223, 1)], 0⟩,
  -- 207 matrix[572] upper · Q9ProfileRows.chosen_degree(true, 15) [equality, left ≤ right]
  ⟨[(31, 3), (95, -1), (220, -1), (221, -1), (222, -1), (223, -1)], 0⟩,
  -- 208 matrix[573] lower · Q9ProfileRows.opposite_degree(true, 15) [equality, right ≤ left]
  ⟨[(63, -3), (95, 1), (191, 1), (206, 1), (213, 1), (216, 1)], 0⟩,
  -- 209 matrix[578] upper · Q9ProfileRows.edge_source(true, 15, 1)
  ⟨[(31, -1), (221, 1)], 0⟩,
  -- 210 matrix[590] lower · Q9ProfileRows.direction_sum() [equality, right ≤ left]
  ⟨[(224, -1), (225, -1)], -43⟩,
  -- 211 matrix[591] upper · Q9ProfileRows.total_cap(0)
  ⟨[(0, 1), (16, 1), (32, 1), (48, 1)], 17⟩,
  -- 212 matrix[592] upper · Q9ProfileRows.exposed_joint_cap(false, 0)
  ⟨[(0, 2), (16, 2), (32, 1), (48, 1)], 29⟩,
  -- 213 matrix[594] upper · Q9ProfileRows.total_cap(1)
  ⟨[(1, 1), (17, 1), (33, 1), (49, 1)], 17⟩,
  -- 214 matrix[597] upper · Q9ProfileRows.total_cap(2)
  ⟨[(2, 1), (18, 1), (34, 1), (50, 1)], 17⟩,
  -- 215 matrix[601] upper · Q9ProfileRows.mixed_one_hot(3) [equality, left ≤ right]
  ⟨[(226, 1), (227, 1), (228, 1), (229, 1), (230, 1), (231, 1), (232, 1), (233, 1), (234, 1), (235, 1)], 1⟩,
  -- 216 matrix[602] upper · Q9ProfileRows.mixed_chosen(false, 3) [equality, left ≤ right]
  ⟨[(3, 1), (226, -1), (227, -1), (228, -1), (229, -1), (230, -1), (231, -2), (232, -2), (233, -3), (234, -4), (235, -5)], 0⟩,
  -- 217 matrix[603] upper · Q9ProfileRows.mixed_chosen(true, 3) [equality, left ≤ right]
  ⟨[(19, 1), (226, -1), (227, -2), (228, -3), (229, -4), (230, -5), (231, -1), (232, -2), (233, -1), (234, -1), (235, -1)], 0⟩,
  -- 218 matrix[604] upper · Q9ProfileRows.mixed_opposite_cap(3)
  ⟨[(35, 1), (51, 1), (226, -15), (227, -14), (228, -13), (229, -11), (230, -9), (231, -14), (232, -13), (233, -13), (234, -11), (235, -9)], 0⟩,
  -- 219 matrix[605] upper · Q9ProfileRows.total_cap(4)
  ⟨[(4, 1), (20, 1), (36, 1), (52, 1)], 17⟩,
  -- 220 matrix[609] upper · Q9ProfileRows.mixed_one_hot(5) [equality, left ≤ right]
  ⟨[(236, 1), (237, 1), (238, 1), (239, 1), (240, 1), (241, 1), (242, 1), (243, 1), (244, 1), (245, 1)], 1⟩,
  -- 221 matrix[610] upper · Q9ProfileRows.mixed_chosen(false, 5) [equality, left ≤ right]
  ⟨[(5, 1), (236, -1), (237, -1), (238, -1), (239, -1), (240, -1), (241, -2), (242, -2), (243, -3), (244, -4), (245, -5)], 0⟩,
  -- 222 matrix[611] upper · Q9ProfileRows.mixed_chosen(true, 5) [equality, left ≤ right]
  ⟨[(21, 1), (236, -1), (237, -2), (238, -3), (239, -4), (240, -5), (241, -1), (242, -2), (243, -1), (244, -1), (245, -1)], 0⟩,
  -- 223 matrix[612] upper · Q9ProfileRows.mixed_opposite_cap(5)
  ⟨[(37, 1), (53, 1), (236, -15), (237, -14), (238, -13), (239, -11), (240, -9), (241, -14), (242, -13), (243, -13), (244, -11), (245, -9)], 0⟩,
  -- 224 matrix[614] upper · Q9ProfileRows.mixed_one_hot(6) [equality, left ≤ right]
  ⟨[(246, 1), (247, 1), (248, 1), (249, 1), (250, 1), (251, 1), (252, 1), (253, 1), (254, 1), (255, 1)], 1⟩,
  -- 225 matrix[615] upper · Q9ProfileRows.mixed_chosen(false, 6) [equality, left ≤ right]
  ⟨[(6, 1), (246, -1), (247, -1), (248, -1), (249, -1), (250, -1), (251, -2), (252, -2), (253, -3), (254, -4), (255, -5)], 0⟩,
  -- 226 matrix[616] upper · Q9ProfileRows.mixed_chosen(true, 6) [equality, left ≤ right]
  ⟨[(22, 1), (246, -1), (247, -2), (248, -3), (249, -4), (250, -5), (251, -1), (252, -2), (253, -1), (254, -1), (255, -1)], 0⟩,
  -- 227 matrix[617] upper · Q9ProfileRows.mixed_opposite_cap(6)
  ⟨[(38, 1), (54, 1), (246, -15), (247, -14), (248, -13), (249, -11), (250, -9), (251, -14), (252, -13), (253, -13), (254, -11), (255, -9)], 0⟩,
  -- 228 matrix[618] upper · Q9ProfileRows.total_cap(7)
  ⟨[(7, 1), (23, 1), (39, 1), (55, 1)], 17⟩,
  -- 229 matrix[622] upper · Q9ProfileRows.mixed_one_hot(8) [equality, left ≤ right]
  ⟨[(256, 1), (257, 1), (258, 1), (259, 1), (260, 1), (261, 1), (262, 1), (263, 1), (264, 1), (265, 1)], 1⟩,
  -- 230 matrix[623] upper · Q9ProfileRows.mixed_chosen(false, 8) [equality, left ≤ right]
  ⟨[(8, 1), (256, -1), (257, -1), (258, -1), (259, -1), (260, -1), (261, -2), (262, -2), (263, -3), (264, -4), (265, -5)], 0⟩,
  -- 231 matrix[624] upper · Q9ProfileRows.mixed_chosen(true, 8) [equality, left ≤ right]
  ⟨[(24, 1), (256, -1), (257, -2), (258, -3), (259, -4), (260, -5), (261, -1), (262, -2), (263, -1), (264, -1), (265, -1)], 0⟩,
  -- 232 matrix[625] upper · Q9ProfileRows.mixed_opposite_cap(8)
  ⟨[(40, 1), (56, 1), (256, -15), (257, -14), (258, -13), (259, -11), (260, -9), (261, -14), (262, -13), (263, -13), (264, -11), (265, -9)], 0⟩,
  -- 233 matrix[627] upper · Q9ProfileRows.mixed_one_hot(9) [equality, left ≤ right]
  ⟨[(266, 1), (267, 1), (268, 1), (269, 1), (270, 1), (271, 1), (272, 1), (273, 1), (274, 1), (275, 1)], 1⟩,
  -- 234 matrix[628] upper · Q9ProfileRows.mixed_chosen(false, 9) [equality, left ≤ right]
  ⟨[(9, 1), (266, -1), (267, -1), (268, -1), (269, -1), (270, -1), (271, -2), (272, -2), (273, -3), (274, -4), (275, -5)], 0⟩,
  -- 235 matrix[629] upper · Q9ProfileRows.mixed_chosen(true, 9) [equality, left ≤ right]
  ⟨[(25, 1), (266, -1), (267, -2), (268, -3), (269, -4), (270, -5), (271, -1), (272, -2), (273, -1), (274, -1), (275, -1)], 0⟩,
  -- 236 matrix[630] upper · Q9ProfileRows.mixed_opposite_cap(9)
  ⟨[(41, 1), (57, 1), (266, -15), (267, -14), (268, -13), (269, -11), (270, -9), (271, -14), (272, -13), (273, -13), (274, -11), (275, -9)], 0⟩,
  -- 237 matrix[632] upper · Q9ProfileRows.mixed_one_hot(10) [equality, left ≤ right]
  ⟨[(276, 1), (277, 1), (278, 1), (279, 1), (280, 1), (281, 1), (282, 1), (283, 1), (284, 1), (285, 1)], 1⟩,
  -- 238 matrix[633] upper · Q9ProfileRows.mixed_chosen(false, 10) [equality, left ≤ right]
  ⟨[(10, 1), (276, -1), (277, -1), (278, -1), (279, -1), (280, -1), (281, -2), (282, -2), (283, -3), (284, -4), (285, -5)], 0⟩,
  -- 239 matrix[634] upper · Q9ProfileRows.mixed_chosen(true, 10) [equality, left ≤ right]
  ⟨[(26, 1), (276, -1), (277, -2), (278, -3), (279, -4), (280, -5), (281, -1), (282, -2), (283, -1), (284, -1), (285, -1)], 0⟩,
  -- 240 matrix[635] upper · Q9ProfileRows.mixed_opposite_cap(10)
  ⟨[(42, 1), (58, 1), (276, -15), (277, -14), (278, -13), (279, -11), (280, -9), (281, -14), (282, -13), (283, -13), (284, -11), (285, -9)], 0⟩,
  -- 241 matrix[636] upper · Q9ProfileRows.total_cap(11)
  ⟨[(11, 1), (27, 1), (43, 1), (59, 1)], 17⟩,
  -- 242 matrix[637] upper · Q9ProfileRows.exposed_joint_cap(true, 11)
  ⟨[(11, 2), (27, 2), (43, 1), (59, 1)], 29⟩,
  -- 243 matrix[640] upper · Q9ProfileRows.mixed_one_hot(12) [equality, left ≤ right]
  ⟨[(286, 1), (287, 1), (288, 1), (289, 1), (290, 1), (291, 1), (292, 1), (293, 1), (294, 1), (295, 1)], 1⟩,
  -- 244 matrix[641] upper · Q9ProfileRows.mixed_chosen(false, 12) [equality, left ≤ right]
  ⟨[(12, 1), (286, -1), (287, -1), (288, -1), (289, -1), (290, -1), (291, -2), (292, -2), (293, -3), (294, -4), (295, -5)], 0⟩,
  -- 245 matrix[642] upper · Q9ProfileRows.mixed_chosen(true, 12) [equality, left ≤ right]
  ⟨[(28, 1), (286, -1), (287, -2), (288, -3), (289, -4), (290, -5), (291, -1), (292, -2), (293, -1), (294, -1), (295, -1)], 0⟩,
  -- 246 matrix[643] upper · Q9ProfileRows.mixed_opposite_cap(12)
  ⟨[(44, 1), (60, 1), (286, -15), (287, -14), (288, -13), (289, -11), (290, -9), (291, -14), (292, -13), (293, -13), (294, -11), (295, -9)], 0⟩,
  -- 247 matrix[644] upper · Q9ProfileRows.total_cap(13)
  ⟨[(13, 1), (29, 1), (45, 1), (61, 1)], 17⟩,
  -- 248 matrix[645] upper · Q9ProfileRows.exposed_joint_cap(true, 13)
  ⟨[(13, 2), (29, 2), (45, 1), (61, 1)], 29⟩,
  -- 249 matrix[647] upper · Q9ProfileRows.total_cap(14)
  ⟨[(14, 1), (30, 1), (46, 1), (62, 1)], 17⟩,
  -- 250 matrix[648] upper · Q9ProfileRows.exposed_joint_cap(true, 14)
  ⟨[(14, 2), (30, 2), (46, 1), (62, 1)], 29⟩,
  -- 251 matrix[651] upper · Q9ProfileRows.mixed_one_hot(15) [equality, left ≤ right]
  ⟨[(296, 1), (297, 1), (298, 1), (299, 1), (300, 1), (301, 1), (302, 1), (303, 1), (304, 1), (305, 1)], 1⟩,
  -- 252 matrix[652] upper · Q9ProfileRows.mixed_chosen(false, 15) [equality, left ≤ right]
  ⟨[(15, 1), (296, -1), (297, -1), (298, -1), (299, -1), (300, -1), (301, -2), (302, -2), (303, -3), (304, -4), (305, -5)], 0⟩,
  -- 253 matrix[653] upper · Q9ProfileRows.mixed_chosen(true, 15) [equality, left ≤ right]
  ⟨[(31, 1), (296, -1), (297, -2), (298, -3), (299, -4), (300, -5), (301, -1), (302, -2), (303, -1), (304, -1), (305, -1)], 0⟩,
  -- 254 matrix[654] upper · Q9ProfileRows.mixed_opposite_cap(15)
  ⟨[(47, 1), (63, 1), (296, -15), (297, -14), (298, -13), (299, -11), (300, -9), (301, -14), (302, -13), (303, -13), (304, -11), (305, -9)], 0⟩,
  -- 255 matrix[657] upper · Q9ProfileRows.exposure_link(false, 1, 3)
  ⟨[(270, 1), (307, -1)], 0⟩,
  -- 256 matrix[658] upper · Q9ProfileRows.exposure_link(false, 1, 1)
  ⟨[(230, 1), (307, -1)], 0⟩,
  -- 257 matrix[659] upper · Q9ProfileRows.exposure_link(false, 1, 2)
  ⟨[(240, 1), (307, -1)], 0⟩,
  -- 258 matrix[660] upper · Q9ProfileRows.exposure_cap(false, 1)
  ⟨[(1, 1), (307, 6)], 14⟩,
  -- 259 matrix[661] upper · Q9ProfileRows.exposure_link(false, 2, 3)
  ⟨[(280, 1), (308, -1)], 0⟩,
  -- 260 matrix[664] upper · Q9ProfileRows.exposure_cap(false, 2)
  ⟨[(2, 1), (308, 6)], 14⟩,
  -- 261 matrix[666] upper · Q9ProfileRows.exposure_link(false, 4, 0)
  ⟨[(240, 1), (309, -1)], 0⟩,
  -- 262 matrix[667] upper · Q9ProfileRows.exposure_link(false, 4, 1)
  ⟨[(250, 1), (309, -1)], 0⟩,
  -- 263 matrix[668] upper · Q9ProfileRows.exposure_cap(false, 4)
  ⟨[(4, 1), (309, 6)], 14⟩,
  -- 264 matrix[669] upper · Q9ProfileRows.exposure_link(true, 11, 1)
  ⟨[(275, 1), (310, -1)], 0⟩,
  -- 265 matrix[670] upper · Q9ProfileRows.exposure_link(true, 11, 0)
  ⟨[(285, 1), (310, -1)], 0⟩,
  -- 266 matrix[671] upper · Q9ProfileRows.exposure_link(true, 11, 3)
  ⟨[(235, 1), (310, -1)], 0⟩,
  -- 267 matrix[673] upper · Q9ProfileRows.exposure_cap(true, 11)
  ⟨[(27, 1), (310, 6)], 14⟩,
  -- 268 matrix[674] upper · Q9ProfileRows.exposure_link(true, 13, 2)
  ⟨[(275, 1), (311, -1)], 0⟩,
  -- 269 matrix[675] upper · Q9ProfileRows.exposure_link(true, 13, 0)
  ⟨[(295, 1), (311, -1)], 0⟩,
  -- 270 matrix[676] upper · Q9ProfileRows.exposure_link(true, 13, 3)
  ⟨[(245, 1), (311, -1)], 0⟩,
  -- 271 matrix[677] upper · Q9ProfileRows.exposure_link(true, 13, 1)
  ⟨[(305, 1), (311, -1)], 0⟩,
  -- 272 matrix[678] upper · Q9ProfileRows.exposure_cap(true, 13)
  ⟨[(29, 1), (311, 6)], 14⟩,
  -- 273 matrix[679] upper · Q9ProfileRows.exposure_link(true, 14, 2)
  ⟨[(285, 1), (312, -1)], 0⟩,
  -- 274 matrix[680] upper · Q9ProfileRows.exposure_link(true, 14, 1)
  ⟨[(295, 1), (312, -1)], 0⟩,
  -- 275 matrix[681] upper · Q9ProfileRows.exposure_link(true, 14, 3)
  ⟨[(255, 1), (312, -1)], 0⟩,
  -- 276 matrix[682] upper · Q9ProfileRows.exposure_link(true, 14, 0)
  ⟨[(305, 1), (312, -1)], 0⟩,
  -- 277 matrix[683] upper · Q9ProfileRows.exposure_cap(true, 14)
  ⟨[(30, 1), (312, 6)], 14⟩,
  -- 278 matrix[684] upper · Q9ProfileRows.exposure_link(true, 7, 2)
  ⟨[(235, 1), (313, -1)], 0⟩,
  -- 279 matrix[685] upper · Q9ProfileRows.exposure_link(true, 7, 1)
  ⟨[(245, 1), (313, -1)], 0⟩,
  -- 280 matrix[686] upper · Q9ProfileRows.exposure_link(true, 7, 0)
  ⟨[(255, 1), (313, -1)], 0⟩,
  -- 281 matrix[688] upper · Q9ProfileRows.exposure_cap(true, 7)
  ⟨[(23, 1), (313, 6)], 14⟩,
  -- 282 matrix[692] upper · Q9ProfileRows.midpoint_caps.1(1, 11, 3, 1, 3)
  ⟨[(1, 1), (27, 1), (35, 1), (51, 1)], 32⟩,
  -- 283 matrix[694] upper · Q9ProfileRows.midpoint_caps.1(1, 13, 5, 2, 3)
  ⟨[(1, 1), (29, 1), (37, 1), (53, 1)], 32⟩,
  -- 284 matrix[696] upper · Q9ProfileRows.midpoint_caps.1(2, 7, 6, 2, 0)
  ⟨[(2, 1), (23, 1), (38, 1), (54, 1)], 32⟩,
  -- 285 matrix[698] upper · Q9ProfileRows.midpoint_caps.1(2, 11, 3, 0, 3)
  ⟨[(2, 1), (27, 1), (35, 1), (51, 1)], 32⟩,
  -- 286 matrix[700] upper · Q9ProfileRows.midpoint_caps.1(2, 14, 6, 2, 3)
  ⟨[(2, 1), (30, 1), (38, 1), (54, 1)], 32⟩,
  -- 287 matrix[701] upper · Q9ProfileRows.midpoint_caps.1(4, 7, 5, 0, 1)
  ⟨[(4, 1), (23, 1), (37, 1), (53, 1)], 32⟩,
  -- 288 matrix[702] upper · Q9ProfileRows.midpoint_caps.1(4, 7, 6, 1, 0)
  ⟨[(4, 1), (23, 1), (38, 1), (54, 1)], 32⟩,
  -- 289 matrix[703] upper · Q9ProfileRows.midpoint_caps.1(4, 13, 12, 3, 0)
  ⟨[(4, 1), (29, 1), (44, 1), (60, 1)], 32⟩,
  -- 290 matrix[704] upper · Q9ProfileRows.midpoint_caps.1(4, 13, 5, 0, 3)
  ⟨[(4, 1), (29, 1), (37, 1), (53, 1)], 32⟩,
  -- 291 matrix[706] upper · Q9ProfileRows.midpoint_caps.1(4, 14, 6, 1, 3)
  ⟨[(4, 1), (30, 1), (38, 1), (54, 1)], 32⟩,
  -- 292 matrix[707] upper · Q9ProfileRows.midpoint_caps.2(1, 11, 9, 3, 1)
  ⟨[(1, 2), (9, 2), (11, 2), (17, 2), (25, 2), (27, 2), (33, 1), (41, 1), (43, 1), (49, 1), (57, 1), (59, 1)], 76⟩,
  -- 293 matrix[708] upper · Q9ProfileRows.midpoint_caps.2(1, 11, 3, 1, 3)
  ⟨[(1, 2), (3, 2), (11, 2), (17, 2), (19, 2), (27, 2), (33, 1), (35, 1), (43, 1), (49, 1), (51, 1), (59, 1)], 76⟩,
  -- 294 matrix[709] upper · Q9ProfileRows.midpoint_caps.2(1, 13, 9, 3, 2)
  ⟨[(1, 2), (9, 2), (13, 2), (17, 2), (25, 2), (29, 2), (33, 1), (41, 1), (45, 1), (49, 1), (57, 1), (61, 1)], 76⟩,
  -- 295 matrix[710] upper · Q9ProfileRows.midpoint_caps.2(1, 13, 5, 2, 3)
  ⟨[(1, 2), (5, 2), (13, 2), (17, 2), (21, 2), (29, 2), (33, 1), (37, 1), (45, 1), (49, 1), (53, 1), (61, 1)], 76⟩,
  -- 296 matrix[711] upper · Q9ProfileRows.midpoint_caps.2(1, 7, 3, 1, 2)
  ⟨[(1, 2), (3, 2), (7, 2), (17, 2), (19, 2), (23, 2), (33, 1), (35, 1), (39, 1), (49, 1), (51, 1), (55, 1)], 76⟩,
  -- 297 matrix[712] upper · Q9ProfileRows.midpoint_caps.2(1, 7, 5, 2, 1)
  ⟨[(1, 2), (5, 2), (7, 2), (17, 2), (21, 2), (23, 2), (33, 1), (37, 1), (39, 1), (49, 1), (53, 1), (55, 1)], 76⟩,
  -- 298 matrix[713] upper · Q9ProfileRows.midpoint_caps.2(2, 11, 10, 3, 0)
  ⟨[(2, 2), (10, 2), (11, 2), (18, 2), (26, 2), (27, 2), (34, 1), (42, 1), (43, 1), (50, 1), (58, 1), (59, 1)], 76⟩,
  -- 299 matrix[715] upper · Q9ProfileRows.midpoint_caps.2(2, 14, 10, 3, 2)
  ⟨[(2, 2), (10, 2), (14, 2), (18, 2), (26, 2), (30, 2), (34, 1), (42, 1), (46, 1), (50, 1), (58, 1), (62, 1)], 76⟩,
  -- 300 matrix[716] upper · Q9ProfileRows.midpoint_caps.2(2, 14, 6, 2, 3)
  ⟨[(2, 2), (6, 2), (14, 2), (18, 2), (22, 2), (30, 2), (34, 1), (38, 1), (46, 1), (50, 1), (54, 1), (62, 1)], 76⟩,
  -- 301 matrix[717] upper · Q9ProfileRows.midpoint_caps.2(2, 7, 3, 0, 2)
  ⟨[(2, 2), (3, 2), (7, 2), (18, 2), (19, 2), (23, 2), (34, 1), (35, 1), (39, 1), (50, 1), (51, 1), (55, 1)], 76⟩,
  -- 302 matrix[718] upper · Q9ProfileRows.midpoint_caps.2(2, 7, 6, 2, 0)
  ⟨[(2, 2), (6, 2), (7, 2), (18, 2), (22, 2), (23, 2), (34, 1), (38, 1), (39, 1), (50, 1), (54, 1), (55, 1)], 76⟩,
  -- 303 matrix[719] upper · Q9ProfileRows.midpoint_caps.2(4, 13, 12, 3, 0)
  ⟨[(4, 2), (12, 2), (13, 2), (20, 2), (28, 2), (29, 2), (36, 1), (44, 1), (45, 1), (52, 1), (60, 1), (61, 1)], 76⟩,
  -- 304 matrix[720] upper · Q9ProfileRows.midpoint_caps.2(4, 13, 5, 0, 3)
  ⟨[(4, 2), (5, 2), (13, 2), (20, 2), (21, 2), (29, 2), (36, 1), (37, 1), (45, 1), (52, 1), (53, 1), (61, 1)], 76⟩,
  -- 305 matrix[721] upper · Q9ProfileRows.midpoint_caps.2(4, 14, 12, 3, 1)
  ⟨[(4, 2), (12, 2), (14, 2), (20, 2), (28, 2), (30, 2), (36, 1), (44, 1), (46, 1), (52, 1), (60, 1), (62, 1)], 76⟩,
  -- 306 matrix[723] upper · Q9ProfileRows.midpoint_caps.2(4, 7, 5, 0, 1)
  ⟨[(4, 2), (5, 2), (7, 2), (20, 2), (21, 2), (23, 2), (36, 1), (37, 1), (39, 1), (52, 1), (53, 1), (55, 1)], 76⟩,
  -- 307 matrix[742] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 1, 1)
  ⟨[(1, 1), (51, 1)], 16⟩,
  -- 308 matrix[745] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 1, 2)
  ⟨[(1, 1), (53, 1)], 16⟩,
  -- 309 matrix[748] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 1, 3)
  ⟨[(1, 1), (57, 1)], 16⟩,
  -- 310 matrix[751] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 2, 0)
  ⟨[(2, 1), (51, 1)], 16⟩,
  -- 311 matrix[757] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 2, 2)
  ⟨[(2, 1), (54, 1)], 16⟩,
  -- 312 matrix[760] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 2, 3)
  ⟨[(2, 1), (58, 1)], 16⟩,
  -- 313 matrix[775] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 4, 0)
  ⟨[(4, 1), (53, 1)], 16⟩,
  -- 314 matrix[778] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 4, 1)
  ⟨[(4, 1), (54, 1)], 16⟩,
  -- 315 matrix[784] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 4, 3)
  ⟨[(4, 1), (60, 1)], 16⟩,
  -- 316 matrix[917] upper · Q9ProfileRows.mixed_free_selector(false, 3)
  ⟨[(3, -3), (67, 1), (235, 3)], 0⟩,
  -- 317 matrix[918] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 3)
  ⟨[(51, 1), (226, -9), (227, -9), (228, -9), (229, -9), (230, -9), (231, -8), (232, -8), (233, -7), (234, -3), (235, -3)], 0⟩,
  -- 318 matrix[920] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 3)
  ⟨[(35, 2), (67, -1), (235, 32)], 32⟩,
  -- 319 matrix[921] upper · Q9ProfileRows.mixed_free_selector(false, 5)
  ⟨[(5, -3), (69, 1), (245, 3)], 0⟩,
  -- 320 matrix[922] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 5)
  ⟨[(53, 1), (236, -9), (237, -9), (238, -9), (239, -9), (240, -9), (241, -8), (242, -8), (243, -7), (244, -3), (245, -3)], 0⟩,
  -- 321 matrix[924] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 5)
  ⟨[(37, 2), (69, -1), (245, 32)], 32⟩,
  -- 322 matrix[925] upper · Q9ProfileRows.mixed_free_selector(false, 6)
  ⟨[(6, -3), (70, 1), (255, 3)], 0⟩,
  -- 323 matrix[926] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 6)
  ⟨[(54, 1), (246, -9), (247, -9), (248, -9), (249, -9), (250, -9), (251, -8), (252, -8), (253, -7), (254, -3), (255, -3)], 0⟩,
  -- 324 matrix[928] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 6)
  ⟨[(38, 2), (70, -1), (255, 32)], 32⟩,
  -- 325 matrix[929] upper · Q9ProfileRows.mixed_free_selector(false, 8)
  ⟨[(8, -3), (72, 1), (265, 3)], 0⟩,
  -- 326 matrix[930] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 8)
  ⟨[(56, 1), (256, -9), (257, -9), (258, -9), (259, -9), (260, -9), (261, -8), (262, -8), (263, -7), (264, -3), (265, -3)], 0⟩,
  -- 327 matrix[931] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and free_upper/eval_nonneg(false, 8)
  ⟨[(40, -2), (72, 1), (265, 48)], 48⟩,
  -- 328 matrix[932] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 8)
  ⟨[(40, 2), (72, -1), (265, 32)], 32⟩,
  -- 329 matrix[933] upper · Q9ProfileRows.mixed_free_selector(false, 9)
  ⟨[(9, -3), (73, 1), (275, 3)], 0⟩,
  -- 330 matrix[934] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 9)
  ⟨[(57, 1), (266, -9), (267, -9), (268, -9), (269, -9), (270, -9), (271, -8), (272, -8), (273, -7), (274, -3), (275, -3)], 0⟩,
  -- 331 matrix[937] upper · Q9ProfileRows.mixed_free_selector(false, 10)
  ⟨[(10, -3), (74, 1), (285, 3)], 0⟩,
  -- 332 matrix[938] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 10)
  ⟨[(58, 1), (276, -9), (277, -9), (278, -9), (279, -9), (280, -9), (281, -8), (282, -8), (283, -7), (284, -3), (285, -3)], 0⟩,
  -- 333 matrix[941] upper · Q9ProfileRows.mixed_free_selector(false, 12)
  ⟨[(12, -3), (76, 1), (295, 3)], 0⟩,
  -- 334 matrix[942] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 12)
  ⟨[(60, 1), (286, -9), (287, -9), (288, -9), (289, -9), (290, -9), (291, -8), (292, -8), (293, -7), (294, -3), (295, -3)], 0⟩,
  -- 335 matrix[944] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 12)
  ⟨[(44, 2), (76, -1), (295, 32)], 32⟩,
  -- 336 matrix[945] upper · Q9ProfileRows.mixed_free_selector(false, 15)
  ⟨[(15, -3), (79, 1), (305, 3)], 0⟩,
  -- 337 matrix[946] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 15)
  ⟨[(63, 1), (296, -9), (297, -9), (298, -9), (299, -9), (300, -9), (301, -8), (302, -8), (303, -7), (304, -3), (305, -3)], 0⟩,
  -- 338 matrix[949] upper · Q9ProfileRows.opposite_zero_of_mixed_degree_le_two(false, 0)
  ⟨[(48, 1)], 0⟩,
  -- 339 matrix[951] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.2(false, 0, 3)
  ⟨[(0, 2), (32, 1), (48, 2)], 29⟩,
  -- 340 matrix[1044] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 7, 0)
  ⟨[(23, 1), (38, 1)], 16⟩,
  -- 341 matrix[1047] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 7, 1)
  ⟨[(23, 1), (37, 1)], 16⟩,
  -- 342 matrix[1050] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 7, 2)
  ⟨[(23, 1), (35, 1)], 16⟩,
  -- 343 matrix[1051] upper · Q9ProfileRows.edge_overlap(true, 7, 3)
  ⟨[(23, 1), (63, 1), (191, -1)], 16⟩,
  -- 344 matrix[1092] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 11, 0)
  ⟨[(27, 1), (42, 1)], 16⟩,
  -- 345 matrix[1095] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 11, 1)
  ⟨[(27, 1), (41, 1)], 16⟩,
  -- 346 matrix[1096] upper · Q9ProfileRows.edge_overlap(true, 11, 2)
  ⟨[(27, 1), (63, 1), (206, -1)], 16⟩,
  -- 347 matrix[1101] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 11, 3)
  ⟨[(27, 1), (35, 1)], 16⟩,
  -- 348 matrix[1116] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 13, 0)
  ⟨[(29, 1), (44, 1)], 16⟩,
  -- 349 matrix[1117] upper · Q9ProfileRows.edge_overlap(true, 13, 1)
  ⟨[(29, 1), (63, 1), (213, -1)], 16⟩,
  -- 350 matrix[1122] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 13, 2)
  ⟨[(29, 1), (41, 1)], 16⟩,
  -- 351 matrix[1125] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 13, 3)
  ⟨[(29, 1), (37, 1)], 16⟩,
  -- 352 matrix[1126] upper · Q9ProfileRows.edge_overlap(true, 14, 0)
  ⟨[(30, 1), (63, 1), (216, -1)], 16⟩,
  -- 353 matrix[1131] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 14, 1)
  ⟨[(30, 1), (44, 1)], 16⟩,
  -- 354 matrix[1134] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 14, 2)
  ⟨[(30, 1), (42, 1)], 16⟩,
  -- 355 matrix[1137] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 14, 3)
  ⟨[(30, 1), (38, 1)], 16⟩,
  -- 356 matrix[1150] upper · Q9ProfileRows.mixed_free_selector(true, 3)
  ⟨[(19, -3), (83, 1), (230, 3)], 0⟩,
  -- 357 matrix[1151] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 3)
  ⟨[(35, 1), (226, -9), (227, -8), (228, -7), (229, -3), (230, -3), (231, -9), (232, -8), (233, -9), (234, -9), (235, -9)], 0⟩,
  -- 358 matrix[1154] upper · Q9ProfileRows.mixed_free_selector(true, 5)
  ⟨[(21, -3), (85, 1), (240, 3)], 0⟩,
  -- 359 matrix[1155] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 5)
  ⟨[(37, 1), (236, -9), (237, -8), (238, -7), (239, -3), (240, -3), (241, -9), (242, -8), (243, -9), (244, -9), (245, -9)], 0⟩,
  -- 360 matrix[1158] upper · Q9ProfileRows.mixed_free_selector(true, 6)
  ⟨[(22, -3), (86, 1), (250, 3)], 0⟩,
  -- 361 matrix[1159] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 6)
  ⟨[(38, 1), (246, -9), (247, -8), (248, -7), (249, -3), (250, -3), (251, -9), (252, -8), (253, -9), (254, -9), (255, -9)], 0⟩,
  -- 362 matrix[1162] upper · Q9ProfileRows.mixed_free_selector(true, 8)
  ⟨[(24, -3), (88, 1), (260, 3)], 0⟩,
  -- 363 matrix[1166] upper · Q9ProfileRows.mixed_free_selector(true, 9)
  ⟨[(25, -3), (89, 1), (270, 3)], 0⟩,
  -- 364 matrix[1169] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 9)
  ⟨[(57, 2), (89, -1), (270, 32)], 32⟩,
  -- 365 matrix[1170] upper · Q9ProfileRows.mixed_free_selector(true, 10)
  ⟨[(26, -3), (90, 1), (280, 3)], 0⟩,
  -- 366 matrix[1173] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 10)
  ⟨[(58, 2), (90, -1), (280, 32)], 32⟩,
  -- 367 matrix[1174] upper · Q9ProfileRows.mixed_free_selector(true, 12)
  ⟨[(28, -3), (92, 1), (290, 3)], 0⟩,
  -- 368 matrix[1177] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 12)
  ⟨[(60, 2), (92, -1), (290, 32)], 32⟩,
  -- 369 matrix[1178] upper · Q9ProfileRows.mixed_free_selector(true, 15)
  ⟨[(31, -3), (95, 1), (300, 3)], 0⟩,
  -- 370 matrix[1181] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 15)
  ⟨[(63, 2), (95, -1), (300, 32)], 32⟩,
  -- 371 matrix[1182] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.1(true, 11, 0)
  ⟨[(27, 5), (91, 1)], 74⟩,
  -- 372 matrix[1183] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.2(true, 11, 0)
  ⟨[(27, 2), (43, 2), (59, 1)], 29⟩,
  -- 373 matrix[1184] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.1(true, 13, 0)
  ⟨[(29, 5), (93, 1)], 74⟩,
  -- 374 matrix[1186] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.1(true, 14, 0)
  ⟨[(30, 5), (94, 1)], 74⟩,
  -- 375 matrix[1188] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.1(true, 7, 0)
  ⟨[(23, 5), (87, 1)], 74⟩,
  -- 376 matrix[1189] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.2(true, 7, 0)
  ⟨[(23, 2), (39, 2), (55, 1)], 29⟩,
  -- 377 root lower column 5 · Q9ProfileRows.chosen_lower_mixed for .chosen false 5
  ⟨[(5, -1)], -1⟩,
  -- 378 root lower column 6 · Q9ProfileRows.chosen_lower_mixed for .chosen false 6
  ⟨[(6, -1)], -1⟩,
  -- 379 root lower column 18 · Q9ProfileRows.eval_nonneg for .chosen true 2
  ⟨[(18, -1)], 0⟩,
  -- 380 root lower column 24 · Q9ProfileRows.chosen_lower_mixed for .chosen true 8
  ⟨[(24, -1)], -1⟩,
  -- 381 root lower column 39 · Q9ProfileRows.eval_nonneg for .opposite false 7
  ⟨[(39, -1)], 0⟩,
  -- 382 root lower column 43 · Q9ProfileRows.eval_nonneg for .opposite false 11
  ⟨[(43, -1)], 0⟩,
  -- 383 root lower column 45 · Q9ProfileRows.eval_nonneg for .opposite false 13
  ⟨[(45, -1)], 0⟩,
  -- 384 root lower column 46 · Q9ProfileRows.eval_nonneg for .opposite false 14
  ⟨[(46, -1)], 0⟩,
  -- 385 root lower column 48 · Q9ProfileRows.eval_nonneg for .opposite true 0
  ⟨[(48, -1)], 0⟩,
  -- 386 root lower column 49 · Q9ProfileRows.eval_nonneg for .opposite true 1
  ⟨[(49, -1)], 0⟩,
  -- 387 root lower column 50 · Q9ProfileRows.eval_nonneg for .opposite true 2
  ⟨[(50, -1)], 0⟩,
  -- 388 root lower column 52 · Q9ProfileRows.eval_nonneg for .opposite true 4
  ⟨[(52, -1)], 0⟩,
  -- 389 root lower column 71 · Q9ProfileRows.eval_nonneg for .free false 7
  ⟨[(71, -1)], 0⟩,
  -- 390 root lower column 75 · Q9ProfileRows.eval_nonneg for .free false 11
  ⟨[(75, -1)], 0⟩,
  -- 391 root lower column 77 · Q9ProfileRows.eval_nonneg for .free false 13
  ⟨[(77, -1)], 0⟩,
  -- 392 root lower column 78 · Q9ProfileRows.eval_nonneg for .free false 14
  ⟨[(78, -1)], 0⟩,
  -- 393 root lower column 108 · Q9ProfileRows.eval_nonneg for .edge false 3 0
  ⟨[(108, -1)], 0⟩,
  -- 394 root lower column 109 · Q9ProfileRows.eval_nonneg for .edge false 3 1
  ⟨[(109, -1)], 0⟩,
  -- 395 root lower column 110 · Q9ProfileRows.eval_nonneg for .edge false 3 2
  ⟨[(110, -1)], 0⟩,
  -- 396 root lower column 111 · Q9ProfileRows.eval_nonneg for .edge false 3 3
  ⟨[(111, -1)], 0⟩,
  -- 397 root lower column 116 · Q9ProfileRows.eval_nonneg for .edge false 5 0
  ⟨[(116, -1)], 0⟩,
  -- 398 root lower column 117 · Q9ProfileRows.eval_nonneg for .edge false 5 1
  ⟨[(117, -1)], 0⟩,
  -- 399 root lower column 118 · Q9ProfileRows.eval_nonneg for .edge false 5 2
  ⟨[(118, -1)], 0⟩,
  -- 400 root lower column 119 · Q9ProfileRows.eval_nonneg for .edge false 5 3
  ⟨[(119, -1)], 0⟩,
  -- 401 root lower column 120 · Q9ProfileRows.eval_nonneg for .edge false 6 0
  ⟨[(120, -1)], 0⟩,
  -- 402 root lower column 121 · Q9ProfileRows.eval_nonneg for .edge false 6 1
  ⟨[(121, -1)], 0⟩,
  -- 403 root lower column 122 · Q9ProfileRows.eval_nonneg for .edge false 6 2
  ⟨[(122, -1)], 0⟩,
  -- 404 root lower column 123 · Q9ProfileRows.eval_nonneg for .edge false 6 3
  ⟨[(123, -1)], 0⟩,
  -- 405 root lower column 124 · Q9ProfileRows.eval_nonneg for .edge false 7 0
  ⟨[(124, -1)], 0⟩,
  -- 406 root lower column 125 · Q9ProfileRows.eval_nonneg for .edge false 7 1
  ⟨[(125, -1)], 0⟩,
  -- 407 root lower column 126 · Q9ProfileRows.eval_nonneg for .edge false 7 2
  ⟨[(126, -1)], 0⟩,
  -- 408 root lower column 127 · Q9ProfileRows.eval_nonneg for .edge false 7 3
  ⟨[(127, -1)], 0⟩,
  -- 409 root lower column 129 · Q9ProfileRows.eval_nonneg for .edge false 8 1
  ⟨[(129, -1)], 0⟩,
  -- 410 root lower column 131 · Q9ProfileRows.eval_nonneg for .edge false 8 3
  ⟨[(131, -1)], 0⟩,
  -- 411 root lower column 132 · Q9ProfileRows.eval_nonneg for .edge false 9 0
  ⟨[(132, -1)], 0⟩,
  -- 412 root lower column 133 · Q9ProfileRows.eval_nonneg for .edge false 9 1
  ⟨[(133, -1)], 0⟩,
  -- 413 root lower column 134 · Q9ProfileRows.eval_nonneg for .edge false 9 2
  ⟨[(134, -1)], 0⟩,
  -- 414 root lower column 135 · Q9ProfileRows.eval_nonneg for .edge false 9 3
  ⟨[(135, -1)], 0⟩,
  -- 415 root lower column 136 · Q9ProfileRows.eval_nonneg for .edge false 10 0
  ⟨[(136, -1)], 0⟩,
  -- 416 root lower column 137 · Q9ProfileRows.eval_nonneg for .edge false 10 1
  ⟨[(137, -1)], 0⟩,
  -- 417 root lower column 138 · Q9ProfileRows.eval_nonneg for .edge false 10 2
  ⟨[(138, -1)], 0⟩,
  -- 418 root lower column 139 · Q9ProfileRows.eval_nonneg for .edge false 10 3
  ⟨[(139, -1)], 0⟩,
  -- 419 root lower column 142 · Q9ProfileRows.eval_nonneg for .edge false 11 2
  ⟨[(142, -1)], 0⟩,
  -- 420 root lower column 143 · Q9ProfileRows.eval_nonneg for .edge false 11 3
  ⟨[(143, -1)], 0⟩,
  -- 421 root lower column 144 · Q9ProfileRows.eval_nonneg for .edge false 12 0
  ⟨[(144, -1)], 0⟩,
  -- 422 root lower column 145 · Q9ProfileRows.eval_nonneg for .edge false 12 1
  ⟨[(145, -1)], 0⟩,
  -- 423 root lower column 146 · Q9ProfileRows.eval_nonneg for .edge false 12 2
  ⟨[(146, -1)], 0⟩,
  -- 424 root lower column 147 · Q9ProfileRows.eval_nonneg for .edge false 12 3
  ⟨[(147, -1)], 0⟩,
  -- 425 root lower column 148 · Q9ProfileRows.eval_nonneg for .edge false 13 0
  ⟨[(148, -1)], 0⟩,
  -- 426 root lower column 149 · Q9ProfileRows.eval_nonneg for .edge false 13 1
  ⟨[(149, -1)], 0⟩,
  -- 427 root lower column 150 · Q9ProfileRows.eval_nonneg for .edge false 13 2
  ⟨[(150, -1)], 0⟩,
  -- 428 root lower column 151 · Q9ProfileRows.eval_nonneg for .edge false 13 3
  ⟨[(151, -1)], 0⟩,
  -- 429 root lower column 152 · Q9ProfileRows.eval_nonneg for .edge false 14 0
  ⟨[(152, -1)], 0⟩,
  -- 430 root lower column 153 · Q9ProfileRows.eval_nonneg for .edge false 14 1
  ⟨[(153, -1)], 0⟩,
  -- 431 root lower column 155 · Q9ProfileRows.eval_nonneg for .edge false 14 3
  ⟨[(155, -1)], 0⟩,
  -- 432 root lower column 156 · Q9ProfileRows.eval_nonneg for .edge false 15 0
  ⟨[(156, -1)], 0⟩,
  -- 433 root lower column 157 · Q9ProfileRows.eval_nonneg for .edge false 15 1
  ⟨[(157, -1)], 0⟩,
  -- 434 root lower column 158 · Q9ProfileRows.eval_nonneg for .edge false 15 2
  ⟨[(158, -1)], 0⟩,
  -- 435 root lower column 159 · Q9ProfileRows.eval_nonneg for .edge false 15 3
  ⟨[(159, -1)], 0⟩,
  -- 436 root lower column 160 · Q9ProfileRows.eval_nonneg for .edge true 0 0
  ⟨[(160, -1)], 0⟩,
  -- 437 root lower column 161 · Q9ProfileRows.eval_nonneg for .edge true 0 1
  ⟨[(161, -1)], 0⟩,
  -- 438 root lower column 162 · Q9ProfileRows.eval_nonneg for .edge true 0 2
  ⟨[(162, -1)], 0⟩,
  -- 439 root lower column 163 · Q9ProfileRows.eval_nonneg for .edge true 0 3
  ⟨[(163, -1)], 0⟩,
  -- 440 root lower column 164 · Q9ProfileRows.eval_nonneg for .edge true 1 0
  ⟨[(164, -1)], 0⟩,
  -- 441 root lower column 165 · Q9ProfileRows.eval_nonneg for .edge true 1 1
  ⟨[(165, -1)], 0⟩,
  -- 442 root lower column 166 · Q9ProfileRows.eval_nonneg for .edge true 1 2
  ⟨[(166, -1)], 0⟩,
  -- 443 root lower column 167 · Q9ProfileRows.eval_nonneg for .edge true 1 3
  ⟨[(167, -1)], 0⟩,
  -- 444 root lower column 168 · Q9ProfileRows.eval_nonneg for .edge true 2 0
  ⟨[(168, -1)], 0⟩,
  -- 445 root lower column 169 · Q9ProfileRows.eval_nonneg for .edge true 2 1
  ⟨[(169, -1)], 0⟩,
  -- 446 root lower column 170 · Q9ProfileRows.eval_nonneg for .edge true 2 2
  ⟨[(170, -1)], 0⟩,
  -- 447 root lower column 171 · Q9ProfileRows.eval_nonneg for .edge true 2 3
  ⟨[(171, -1)], 0⟩,
  -- 448 root lower column 172 · Q9ProfileRows.eval_nonneg for .edge true 3 0
  ⟨[(172, -1)], 0⟩,
  -- 449 root lower column 173 · Q9ProfileRows.eval_nonneg for .edge true 3 1
  ⟨[(173, -1)], 0⟩,
  -- 450 root lower column 174 · Q9ProfileRows.eval_nonneg for .edge true 3 2
  ⟨[(174, -1)], 0⟩,
  -- 451 root lower column 175 · Q9ProfileRows.eval_nonneg for .edge true 3 3
  ⟨[(175, -1)], 0⟩,
  -- 452 root lower column 176 · Q9ProfileRows.eval_nonneg for .edge true 4 0
  ⟨[(176, -1)], 0⟩,
  -- 453 root lower column 177 · Q9ProfileRows.eval_nonneg for .edge true 4 1
  ⟨[(177, -1)], 0⟩,
  -- 454 root lower column 178 · Q9ProfileRows.eval_nonneg for .edge true 4 2
  ⟨[(178, -1)], 0⟩,
  -- 455 root lower column 179 · Q9ProfileRows.eval_nonneg for .edge true 4 3
  ⟨[(179, -1)], 0⟩,
  -- 456 root lower column 180 · Q9ProfileRows.eval_nonneg for .edge true 5 0
  ⟨[(180, -1)], 0⟩,
  -- 457 root lower column 181 · Q9ProfileRows.eval_nonneg for .edge true 5 1
  ⟨[(181, -1)], 0⟩,
  -- 458 root lower column 182 · Q9ProfileRows.eval_nonneg for .edge true 5 2
  ⟨[(182, -1)], 0⟩,
  -- 459 root lower column 183 · Q9ProfileRows.eval_nonneg for .edge true 5 3
  ⟨[(183, -1)], 0⟩,
  -- 460 root lower column 184 · Q9ProfileRows.eval_nonneg for .edge true 6 0
  ⟨[(184, -1)], 0⟩,
  -- 461 root lower column 185 · Q9ProfileRows.eval_nonneg for .edge true 6 1
  ⟨[(185, -1)], 0⟩,
  -- 462 root lower column 186 · Q9ProfileRows.eval_nonneg for .edge true 6 2
  ⟨[(186, -1)], 0⟩,
  -- 463 root lower column 187 · Q9ProfileRows.eval_nonneg for .edge true 6 3
  ⟨[(187, -1)], 0⟩,
  -- 464 root lower column 192 · Q9ProfileRows.eval_nonneg for .edge true 8 0
  ⟨[(192, -1)], 0⟩,
  -- 465 root lower column 193 · Q9ProfileRows.eval_nonneg for .edge true 8 1
  ⟨[(193, -1)], 0⟩,
  -- 466 root lower column 194 · Q9ProfileRows.eval_nonneg for .edge true 8 2
  ⟨[(194, -1)], 0⟩,
  -- 467 root lower column 195 · Q9ProfileRows.eval_nonneg for .edge true 8 3
  ⟨[(195, -1)], 0⟩,
  -- 468 root lower column 197 · Q9ProfileRows.eval_nonneg for .edge true 9 1
  ⟨[(197, -1)], 0⟩,
  -- 469 root lower column 198 · Q9ProfileRows.eval_nonneg for .edge true 9 2
  ⟨[(198, -1)], 0⟩,
  -- 470 root lower column 199 · Q9ProfileRows.eval_nonneg for .edge true 9 3
  ⟨[(199, -1)], 0⟩,
  -- 471 root lower column 200 · Q9ProfileRows.eval_nonneg for .edge true 10 0
  ⟨[(200, -1)], 0⟩,
  -- 472 root lower column 202 · Q9ProfileRows.eval_nonneg for .edge true 10 2
  ⟨[(202, -1)], 0⟩,
  -- 473 root lower column 203 · Q9ProfileRows.eval_nonneg for .edge true 10 3
  ⟨[(203, -1)], 0⟩,
  -- 474 root lower column 208 · Q9ProfileRows.eval_nonneg for .edge true 12 0
  ⟨[(208, -1)], 0⟩,
  -- 475 root lower column 209 · Q9ProfileRows.eval_nonneg for .edge true 12 1
  ⟨[(209, -1)], 0⟩,
  -- 476 root lower column 210 · Q9ProfileRows.eval_nonneg for .edge true 12 2
  ⟨[(210, -1)], 0⟩,
  -- 477 root lower column 211 · Q9ProfileRows.eval_nonneg for .edge true 12 3
  ⟨[(211, -1)], 0⟩,
  -- 478 root lower column 220 · Q9ProfileRows.eval_nonneg for .edge true 15 0
  ⟨[(220, -1)], 0⟩,
  -- 479 root lower column 221 · Q9ProfileRows.eval_nonneg for .edge true 15 1
  ⟨[(221, -1)], 0⟩,
  -- 480 root lower column 222 · Q9ProfileRows.eval_nonneg for .edge true 15 2
  ⟨[(222, -1)], 0⟩,
  -- 481 root lower column 223 · Q9ProfileRows.eval_nonneg for .edge true 15 3
  ⟨[(223, -1)], 0⟩,
  -- 482 root lower column 226 · Q9ProfileRows.eval_nonneg for .mix 3 1 1
  ⟨[(226, -1)], 0⟩,
  -- 483 root lower column 227 · Q9ProfileRows.eval_nonneg for .mix 3 1 2
  ⟨[(227, -1)], 0⟩,
  -- 484 root lower column 228 · Q9ProfileRows.eval_nonneg for .mix 3 1 3
  ⟨[(228, -1)], 0⟩,
  -- 485 root lower column 229 · Q9ProfileRows.eval_nonneg for .mix 3 1 4
  ⟨[(229, -1)], 0⟩,
  -- 486 root lower column 231 · Q9ProfileRows.eval_nonneg for .mix 3 2 1
  ⟨[(231, -1)], 0⟩,
  -- 487 root lower column 232 · Q9ProfileRows.eval_nonneg for .mix 3 2 2
  ⟨[(232, -1)], 0⟩,
  -- 488 root lower column 233 · Q9ProfileRows.eval_nonneg for .mix 3 3 1
  ⟨[(233, -1)], 0⟩,
  -- 489 root lower column 234 · Q9ProfileRows.eval_nonneg for .mix 3 4 1
  ⟨[(234, -1)], 0⟩,
  -- 490 root lower column 235 · Q9ProfileRows.eval_nonneg for .mix 3 5 1
  ⟨[(235, -1)], 0⟩,
  -- 491 root lower column 236 · Q9ProfileRows.eval_nonneg for .mix 5 1 1
  ⟨[(236, -1)], 0⟩,
  -- 492 root lower column 237 · Q9ProfileRows.eval_nonneg for .mix 5 1 2
  ⟨[(237, -1)], 0⟩,
  -- 493 root lower column 238 · Q9ProfileRows.eval_nonneg for .mix 5 1 3
  ⟨[(238, -1)], 0⟩,
  -- 494 root lower column 239 · Q9ProfileRows.eval_nonneg for .mix 5 1 4
  ⟨[(239, -1)], 0⟩,
  -- 495 root lower column 241 · Q9ProfileRows.eval_nonneg for .mix 5 2 1
  ⟨[(241, -1)], 0⟩,
  -- 496 root lower column 242 · Q9ProfileRows.eval_nonneg for .mix 5 2 2
  ⟨[(242, -1)], 0⟩,
  -- 497 root lower column 243 · Q9ProfileRows.eval_nonneg for .mix 5 3 1
  ⟨[(243, -1)], 0⟩,
  -- 498 root lower column 244 · Q9ProfileRows.eval_nonneg for .mix 5 4 1
  ⟨[(244, -1)], 0⟩,
  -- 499 root lower column 245 · Q9ProfileRows.eval_nonneg for .mix 5 5 1
  ⟨[(245, -1)], 0⟩,
  -- 500 root lower column 246 · Q9ProfileRows.eval_nonneg for .mix 6 1 1
  ⟨[(246, -1)], 0⟩,
  -- 501 root lower column 247 · Q9ProfileRows.eval_nonneg for .mix 6 1 2
  ⟨[(247, -1)], 0⟩,
  -- 502 root lower column 248 · Q9ProfileRows.eval_nonneg for .mix 6 1 3
  ⟨[(248, -1)], 0⟩,
  -- 503 root lower column 249 · Q9ProfileRows.eval_nonneg for .mix 6 1 4
  ⟨[(249, -1)], 0⟩,
  -- 504 root lower column 251 · Q9ProfileRows.eval_nonneg for .mix 6 2 1
  ⟨[(251, -1)], 0⟩,
  -- 505 root lower column 252 · Q9ProfileRows.eval_nonneg for .mix 6 2 2
  ⟨[(252, -1)], 0⟩,
  -- 506 root lower column 253 · Q9ProfileRows.eval_nonneg for .mix 6 3 1
  ⟨[(253, -1)], 0⟩,
  -- 507 root lower column 254 · Q9ProfileRows.eval_nonneg for .mix 6 4 1
  ⟨[(254, -1)], 0⟩,
  -- 508 root lower column 255 · Q9ProfileRows.eval_nonneg for .mix 6 5 1
  ⟨[(255, -1)], 0⟩,
  -- 509 root lower column 256 · Q9ProfileRows.eval_nonneg for .mix 8 1 1
  ⟨[(256, -1)], 0⟩,
  -- 510 root lower column 257 · Q9ProfileRows.eval_nonneg for .mix 8 1 2
  ⟨[(257, -1)], 0⟩,
  -- 511 root lower column 258 · Q9ProfileRows.eval_nonneg for .mix 8 1 3
  ⟨[(258, -1)], 0⟩,
  -- 512 root lower column 259 · Q9ProfileRows.eval_nonneg for .mix 8 1 4
  ⟨[(259, -1)], 0⟩,
  -- 513 root lower column 261 · Q9ProfileRows.eval_nonneg for .mix 8 2 1
  ⟨[(261, -1)], 0⟩,
  -- 514 root lower column 262 · Q9ProfileRows.eval_nonneg for .mix 8 2 2
  ⟨[(262, -1)], 0⟩,
  -- 515 root lower column 263 · Q9ProfileRows.eval_nonneg for .mix 8 3 1
  ⟨[(263, -1)], 0⟩,
  -- 516 root lower column 264 · Q9ProfileRows.eval_nonneg for .mix 8 4 1
  ⟨[(264, -1)], 0⟩,
  -- 517 root lower column 266 · Q9ProfileRows.eval_nonneg for .mix 9 1 1
  ⟨[(266, -1)], 0⟩,
  -- 518 root lower column 267 · Q9ProfileRows.eval_nonneg for .mix 9 1 2
  ⟨[(267, -1)], 0⟩,
  -- 519 root lower column 268 · Q9ProfileRows.eval_nonneg for .mix 9 1 3
  ⟨[(268, -1)], 0⟩,
  -- 520 root lower column 269 · Q9ProfileRows.eval_nonneg for .mix 9 1 4
  ⟨[(269, -1)], 0⟩,
  -- 521 root lower column 271 · Q9ProfileRows.eval_nonneg for .mix 9 2 1
  ⟨[(271, -1)], 0⟩,
  -- 522 root lower column 272 · Q9ProfileRows.eval_nonneg for .mix 9 2 2
  ⟨[(272, -1)], 0⟩,
  -- 523 root lower column 273 · Q9ProfileRows.eval_nonneg for .mix 9 3 1
  ⟨[(273, -1)], 0⟩,
  -- 524 root lower column 274 · Q9ProfileRows.eval_nonneg for .mix 9 4 1
  ⟨[(274, -1)], 0⟩,
  -- 525 root lower column 276 · Q9ProfileRows.eval_nonneg for .mix 10 1 1
  ⟨[(276, -1)], 0⟩,
  -- 526 root lower column 277 · Q9ProfileRows.eval_nonneg for .mix 10 1 2
  ⟨[(277, -1)], 0⟩,
  -- 527 root lower column 278 · Q9ProfileRows.eval_nonneg for .mix 10 1 3
  ⟨[(278, -1)], 0⟩,
  -- 528 root lower column 279 · Q9ProfileRows.eval_nonneg for .mix 10 1 4
  ⟨[(279, -1)], 0⟩,
  -- 529 root lower column 281 · Q9ProfileRows.eval_nonneg for .mix 10 2 1
  ⟨[(281, -1)], 0⟩,
  -- 530 root lower column 282 · Q9ProfileRows.eval_nonneg for .mix 10 2 2
  ⟨[(282, -1)], 0⟩,
  -- 531 root lower column 283 · Q9ProfileRows.eval_nonneg for .mix 10 3 1
  ⟨[(283, -1)], 0⟩,
  -- 532 root lower column 284 · Q9ProfileRows.eval_nonneg for .mix 10 4 1
  ⟨[(284, -1)], 0⟩,
  -- 533 root lower column 286 · Q9ProfileRows.eval_nonneg for .mix 12 1 1
  ⟨[(286, -1)], 0⟩,
  -- 534 root lower column 287 · Q9ProfileRows.eval_nonneg for .mix 12 1 2
  ⟨[(287, -1)], 0⟩,
  -- 535 root lower column 288 · Q9ProfileRows.eval_nonneg for .mix 12 1 3
  ⟨[(288, -1)], 0⟩,
  -- 536 root lower column 289 · Q9ProfileRows.eval_nonneg for .mix 12 1 4
  ⟨[(289, -1)], 0⟩,
  -- 537 root lower column 291 · Q9ProfileRows.eval_nonneg for .mix 12 2 1
  ⟨[(291, -1)], 0⟩,
  -- 538 root lower column 292 · Q9ProfileRows.eval_nonneg for .mix 12 2 2
  ⟨[(292, -1)], 0⟩,
  -- 539 root lower column 293 · Q9ProfileRows.eval_nonneg for .mix 12 3 1
  ⟨[(293, -1)], 0⟩,
  -- 540 root lower column 294 · Q9ProfileRows.eval_nonneg for .mix 12 4 1
  ⟨[(294, -1)], 0⟩,
  -- 541 root lower column 295 · Q9ProfileRows.eval_nonneg for .mix 12 5 1
  ⟨[(295, -1)], 0⟩,
  -- 542 root lower column 296 · Q9ProfileRows.eval_nonneg for .mix 15 1 1
  ⟨[(296, -1)], 0⟩,
  -- 543 root lower column 297 · Q9ProfileRows.eval_nonneg for .mix 15 1 2
  ⟨[(297, -1)], 0⟩,
  -- 544 root lower column 298 · Q9ProfileRows.eval_nonneg for .mix 15 1 3
  ⟨[(298, -1)], 0⟩,
  -- 545 root lower column 299 · Q9ProfileRows.eval_nonneg for .mix 15 1 4
  ⟨[(299, -1)], 0⟩,
  -- 546 root lower column 301 · Q9ProfileRows.eval_nonneg for .mix 15 2 1
  ⟨[(301, -1)], 0⟩,
  -- 547 root lower column 302 · Q9ProfileRows.eval_nonneg for .mix 15 2 2
  ⟨[(302, -1)], 0⟩,
  -- 548 root lower column 303 · Q9ProfileRows.eval_nonneg for .mix 15 3 1
  ⟨[(303, -1)], 0⟩,
  -- 549 root lower column 304 · Q9ProfileRows.eval_nonneg for .mix 15 4 1
  ⟨[(304, -1)], 0⟩,
  -- 550 root lower column 305 · Q9ProfileRows.eval_nonneg for .mix 15 5 1
  ⟨[(305, -1)], 0⟩,
  -- 551 root upper column 3 · Q9ProfileRows.chosen_upper_mixed for .chosen false 3
  ⟨[(3, 1)], 5⟩,
  -- 552 root upper column 5 · Q9ProfileRows.chosen_upper_mixed for .chosen false 5
  ⟨[(5, 1)], 5⟩,
  -- 553 root upper column 6 · Q9ProfileRows.chosen_upper_mixed for .chosen false 6
  ⟨[(6, 1)], 5⟩,
  -- 554 root upper column 7 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 7
  ⟨[(7, 1)], 0⟩,
  -- 555 root upper column 8 · Q9ProfileRows.chosen_upper_mixed for .chosen false 8
  ⟨[(8, 1)], 5⟩,
  -- 556 root upper column 11 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 11
  ⟨[(11, 1)], 0⟩,
  -- 557 root upper column 13 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 13
  ⟨[(13, 1)], 0⟩,
  -- 558 root upper column 14 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 14
  ⟨[(14, 1)], 0⟩,
  -- 559 root upper column 16 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 0
  ⟨[(16, 1)], 0⟩,
  -- 560 root upper column 17 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 1
  ⟨[(17, 1)], 0⟩,
  -- 561 root upper column 18 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 2
  ⟨[(18, 1)], 0⟩,
  -- 562 root upper column 20 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 4
  ⟨[(20, 1)], 0⟩
]

private def node25 : Refutation 314 :=
  (.combination [
    (0, 4097400), (1, 4097400), (3, 100920), (4, 450360), (5, 7218720), (7, 1678320),
    (9, 14437440), (10, 409320), (12, 1077840), (14, 7406520), (16, 785160), (17, 7406520),
    (18, 2346840), (19, 1746360), (20, 1207680), (21, 362640), (22, 1009800), (24, 3983460),
    (25, 1016580), (27, 93900), (31, 1297140), (33, 343920), (34, 250020), (35, 187800),
    (36, 187800), (37, 187800), (38, 2782080), (39, 250020), (40, 156120), (41, 250020),
    (42, 200820), (43, 2782080), (44, 250020), (45, 156120), (46, 250020), (48, 250020),
    (49, 2782080), (51, 93900), (56, 1602540), (57, 250020), (58, 156120), (59, 200820),
    (60, 250020), (61, 2782080), (63, 143100), (64, 49200), (67, 49200), (68, 1851060),
    (70, 93900), (75, 1752660), (78, 93900), (83, 1223220), (84, 1234920), (86, 1141020),
    (87, 1141020), (88, 1234920), (91, 1141020), (92, 1234920), (95, 117600), (96, 211500),
    (97, 1117320), (98, 1117320), (100, 1179540), (101, 1141020), (103, 1234920), (107, 316920),
    (108, 410820), (109, 918000), (111, 918000), (112, 931020), (113, 267720), (114, 361620),
    (116, 967200), (117, 967200), (118, 1029420), (120, 167820), (121, 73920), (123, 529440),
    (124, 578640), (125, 379320), (126, 1371060), (127, 3237900), (128, 1654560), (129, 186420),
    (134, 50040), (136, 168240), (137, 164460), (139, 21960), (146, 290280), (147, 304680),
    (150, 118260), (155, 304680), (157, 118260), (164, 68220), (165, 218280), (167, 186480),
    (168, 186480), (169, 204600), (170, 18180), (175, 18180), (176, 168240), (178, 36360),
    (179, 186480), (180, 18180), (181, 168240), (183, 36360), (184, 186480), (185, 168240),
    (186, 354660), (191, 100080), (193, 286500), (194, 46200), (195, 286500), (197, 100080),
    (199, 286500), (201, 100080), (205, 50040), (206, 236460), (208, 150120), (209, 150120),
    (212, 186420), (215, 150120), (219, 186420), (222, 150120), (226, 186420), (228, 150120),
    (231, 186420), (232, 351120), (234, 15827760), (235, 581580), (236, 1185060), (237, 999780),
    (238, 1261900), (239, 32953860), (240, 3701760), (241, 3142320), (242, 1516620), (243, 1672740),
    (244, 19815780), (245, 2208240), (246, 1946520), (247, 892860), (248, 25076820), (249, 2880080),
    (250, 2470760), (251, 1105780), (252, 2718540), (253, 38359620), (254, 7688220), (255, 4656660),
    (257, 38687160), (258, 7406520), (259, 4097400), (261, 38687160), (262, 7406520), (263, 4097400),
    (265, 2078940), (266, 285000), (267, 27237420), (268, 7406520), (269, 3797160), (270, 93900),
    (271, 1540860), (273, 1540860), (274, 262120), (275, 32793840), (276, 3480000), (277, 2743800),
    (278, 1238340), (281, 51720), (282, 8620), (319, 672960), (324, 410840), (331, 285620),
    (332, 593460), (334, 507160), (335, 642660), (339, 1560660), (350, 945180), (351, 19551),
    (352, 207351), (354, 1654560), (356, 1654560), (361, 501660), (367, 14640), (368, 93900),
    (369, 93900), (370, 251040), (373, 351120), (376, 351120), (380, 36360), (382, 36360),
    (384, 36360), (386, 372840), (393, 21720), (413, 187800), (417, 62220), (418, 62220),
    (421, 13020), (423, 13020), (426, 62220), (427, 62220), (430, 49200), (434, 187800),
    (436, 929520), (437, 730200), (439, 929520), (441, 779400), (443, 191520), (445, 730200),
    (446, 779400), (450, 390840), (453, 341640), (460, 46200), (461, 46200), (462, 96240),
    (464, 326640), (465, 522960), (466, 422880), (467, 36360), (468, 522960), (469, 326640),
    (470, 422880), (471, 36360), (474, 236400), (476, 372840), (477, 372840), (478, 176520),
    (479, 36360), (481, 336480), (484, 336480), (490, 50040), (492, 522960), (493, 422880),
    (495, 522960), (496, 422880), (498, 372840), (499, 372840), (506, 3360480), (507, 1734780),
    (508, 109080), (510, 1175340), (515, 2268120), (516, 1214460), (517, 160800), (519, 952740),
    (524, 3139280), (525, 1774300), (526, 409320), (527, 150120), (528, 1364980), (533, 17508120),
    (534, 12851460), (535, 8194800), (536, 3538140), (537, 10765080), (538, 6108420), (539, 4022040),
    (540, 114540), (541, 12292200), (542, 8194800), (543, 4097400), (545, 6540240), (546, 2442840),
    (547, 788280), (549, 12292200), (550, 8194800), (551, 4097400), (553, 6540240), (554, 2442840),
    (555, 788280), (557, 14625240), (558, 10921980), (559, 7218720), (560, 3609360), (561, 7312620),
    (562, 3609360), (566, 3480000), (567, 1974540), (568, 469080), (569, 201960), (570, 1740000),
    (571, 234540), (573, 1003320), (578, 2488140), (580, 5101500), (581, 4814460), (582, 4863660),
    (583, 1069860), (584, 1806240), (585, 2068360), (586, 2178960)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node25_checked : check (⟨[(280, 1)], 0⟩ :: ⟨[(270, 1)], 0⟩ :: ⟨[(224, 1)], 19⟩ :: ⟨[(242, 1)], 0⟩ :: ⟨[(232, 1)], 0⟩ :: ⟨[(294, 1)], 0⟩ :: ⟨[(224, 1)], 20⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(224, 1)], 21⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(253, 1)], 0⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(224, 1)], 22⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(224, 1)], 23⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(243, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: rows) node25 = true :=
  by decide +kernel

private def node26 : Refutation 314 :=
  (.combination [
    (0, 12853625973), (1, 1310722024), (4, 287719986), (5, 2292807576), (7, 863159958), (9, 4585615152),
    (14, 2350147644), (17, 2378577064), (18, 1150879944), (19, 47615652), (20, 36604656), (22, 575439972),
    (24, 1092123600), (25, 354715464), (28, 14130696), (30, 37954284), (31, 479915682), (33, 60574334),
    (34, 60574334), (35, 28261392), (37, 75908568), (38, 912184188), (39, 46443638), (40, 46443638),
    (41, 75908568), (42, 75908568), (43, 959831364), (44, 60574334), (45, 60574334), (46, 104169960),
    (48, 75908568), (49, 988092756), (50, 29464930), (53, 29464930), (56, 460562482), (57, 22620050),
    (58, 22620050), (59, 28261392), (61, 912184188), (63, 8489354), (64, 8489354), (68, 692821870),
    (70, 22620050), (71, 22620050), (73, 28261392), (75, 703282234), (77, 8489354), (78, 8489354),
    (82, 75908568), (83, 488405036), (84, 447602740), (86, 371694172), (87, 433472044), (88, 433472044),
    (91, 419341348), (92, 447602740), (95, 37954284), (96, 10111730), (97, 423779152), (98, 395517760),
    (100, 471426328), (101, 409648456), (103, 409648456), (106, 47647176), (107, 204416834), (108, 204416834),
    (109, 219362318), (111, 267009494), (112, 267009494), (113, 200746502), (114, 200746502), (116, 208901954),
    (117, 284810522), (118, 256549130), (123, 214877198), (124, 204416834), (125, 48066014), (126, 471426328),
    (127, 999368532), (128, 582900414), (129, 29244992), (131, 24879468), (133, 35523376), (134, 29244992),
    (136, 10643908), (137, 62991962), (140, 33746970), (141, 9923382), (146, 80970134), (147, 127039804),
    (150, 97794812), (155, 116395896), (157, 87150904), (164, 35523376), (165, 64768368), (167, 97794812),
    (168, 97794812), (169, 62991962), (170, 33746970), (175, 7957176), (178, 16824678), (179, 134996980),
    (180, 800056), (181, 10643908), (184, 117195952), (185, 35523376), (186, 64768368), (191, 74314608),
    (193, 133318188), (195, 108438720), (197, 79193728), (199, 97794812), (200, 29244992), (205, 54124460),
    (206, 83369452), (209, 97794812), (212, 74314608), (214, 45069616), (215, 88248572), (217, 10643908),
    (219, 18601084), (221, 9546240), (222, 97794812), (226, 29244992), (227, 9546240), (231, 54124460),
    (232, 87355834), (234, 4872517854), (235, 162476334), (236, 373962132), (237, 522307770), (238, 536438466),
    (239, 9662103228), (240, 1180518390), (241, 892798404), (242, 446399202), (243, 498484182), (244, 10742957916),
    (245, 1066655538), (246, 1087103508), (247, 484353486), (248, 10756537980), (249, 1052524842), (250, 1055171784),
    (251, 498484182), (252, 702801182), (253, 12046226262), (254, 2434931820), (255, 1487058072), (257, 12573420854),
    (258, 2392539732), (259, 1324684692), (260, 6981334), (261, 11745048897), (262, 2434931820), (263, 2005321617),
    (265, 833008770), (267, 8821866480), (268, 2368716144), (269, 1222312356), (270, 37954284), (271, 386779556),
    (272, 251924110), (273, 454137550), (274, 216497840), (275, 10064091336), (276, 1092123600), (277, 836995152),
    (278, 354715464), (281, 6790032), (282, 1131672), (283, 2127382092), (284, 354563682), (331, 330806316),
    (332, 98546928), (335, 19398450), (338, 96949506), (339, 428829762), (350, 271194422), (352, 75908568),
    (354, 533927520), (355, 28261392), (361, 191346336), (367, 41188550), (370, 3986382), (373, 133523118),
    (374, 7149362), (376, 112235302), (382, 37202168), (384, 19401140), (386, 88248572), (389, 237522883),
    (390, 335317695), (394, 3986382), (400, 74404336), (409, 54778962), (414, 27842554), (417, 75908568),
    (418, 75908568), (434, 28261392), (435, 47647176), (436, 423360314), (437, 191100926), (439, 395098922),
    (440, 47647176), (441, 180640562), (445, 191100926), (446, 208901954), (450, 204416834), (453, 186615806),
    (461, 11364434), (464, 118172302), (465, 227331548), (466, 97794812), (467, 37202168), (468, 206043732),
    (469, 118172302), (470, 97794812), (471, 134996980), (475, 37202168), (476, 87871430), (477, 109159246),
    (479, 7278438), (481, 92334568), (484, 88847780), (485, 976350), (487, 17801028), (488, 20000348),
    (489, 139082976), (491, 29923730), (492, 227331548), (493, 97794812), (495, 206043732), (496, 97794812),
    (498, 117795160), (499, 139082976), (501, 29923730), (506, 892798404), (507, 446399202), (510, 158679216),
    (515, 1323896580), (516, 721146558), (517, 118396536), (519, 741594528), (520, 138844506), (521, 159292476),
    (522, 61343910), (524, 1171578624), (525, 614891022), (526, 58203420), (528, 617537964), (529, 60850362),
    (530, 63497304), (531, 7940826), (533, 5683486572), (534, 4196428500), (535, 2709370428), (536, 1222312356),
    (537, 3519749174), (538, 2032691102), (539, 1356011776), (540, 5857644), (541, 3946128740), (542, 2628425382),
    (543, 1310722024), (545, 2094497862), (546, 776794504), (547, 242866984), (549, 7304795460), (550, 5299473843),
    (551, 3294152226), (552, 1288830609), (553, 4869863640), (554, 2864542023), (555, 2434931820), (557, 4661523720),
    (558, 3477165648), (559, 2292807576), (560, 1146403788), (561, 2330761860), (562, 1146403788), (566, 1092123600),
    (567, 609843912), (568, 127564224), (570, 546061800), (571, 63782112), (573, 382692672), (578, 928167960),
    (580, 1663700922), (581, 1568127632), (582, 1557491482), (583, 368837336), (584, 858180174), (585, 812117754),
    (586, 689860236)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node26_checked : check (⟨[(280, -1)], -1⟩ :: ⟨[(270, 1)], 0⟩ :: ⟨[(224, 1)], 19⟩ :: ⟨[(242, 1)], 0⟩ :: ⟨[(232, 1)], 0⟩ :: ⟨[(294, 1)], 0⟩ :: ⟨[(224, 1)], 20⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(224, 1)], 21⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(253, 1)], 0⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(224, 1)], 22⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(224, 1)], 23⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(243, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: rows) node26 = true :=
  by decide +kernel

private def node24 : Refutation 314 :=
  .split 280 0 node25 node26

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node24_checked : check (⟨[(270, 1)], 0⟩ :: ⟨[(224, 1)], 19⟩ :: ⟨[(242, 1)], 0⟩ :: ⟨[(232, 1)], 0⟩ :: ⟨[(294, 1)], 0⟩ :: ⟨[(224, 1)], 20⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(224, 1)], 21⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(253, 1)], 0⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(224, 1)], 22⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(224, 1)], 23⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(243, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: rows) node24 = true :=
  Bool.and_eq_true_iff.mpr ⟨node25_checked, node26_checked⟩

private def node27 : Refutation 314 :=
  (.combination [
    (0, 116458500), (3, 2062260), (4, 22194480), (6, 6186780), (8, 44388960), (13, 21520560),
    (16, 22500240), (17, 8249040), (21, 4124520), (23, 10029660), (24, 3327780), (29, 265200),
    (30, 4816320), (32, 659460), (33, 659460), (36, 530400), (37, 9347160), (38, 659460),
    (39, 659460), (40, 924660), (41, 530400), (42, 9877560), (43, 659460), (44, 659460),
    (45, 924660), (47, 924660), (48, 9632640), (49, 265200), (52, 265200), (55, 5411080),
    (56, 394260), (57, 394260), (59, 394260), (60, 9347160), (62, 394260), (63, 394260),
    (65, 394260), (67, 7783720), (74, 7615960), (81, 530400), (82, 4667180), (83, 4401780),
    (85, 3871380), (86, 4156860), (87, 4401780), (90, 4156860), (91, 4156860), (94, 859960),
    (95, 859960), (96, 3296900), (97, 3541820), (99, 4221560), (100, 4136580), (102, 4136580),
    (105, 285480), (106, 2573140), (107, 2573140), (108, 1563440), (110, 2093840), (111, 1848920),
    (112, 2799640), (113, 2799640), (115, 1336940), (116, 1622420), (117, 2016680), (119, 149140),
    (120, 149140), (122, 2948780), (123, 2722280), (124, 1274300), (125, 4965460), (126, 9687960),
    (127, 5099040), (128, 234880), (130, 411680), (132, 204760), (133, 234880), (136, 234880),
    (143, 19360), (145, 176800), (146, 234880), (154, 314520), (156, 79640), (160, 23720),
    (163, 308320), (164, 543200), (167, 103560), (168, 254240), (169, 19360), (172, 157440),
    (173, 131320), (175, 103560), (178, 103560), (179, 131520), (181, 103360), (183, 446040),
    (184, 308320), (185, 543200), (190, 646560), (192, 411680), (195, 338440), (198, 103360),
    (199, 131520), (202, 103560), (204, 543200), (205, 778080), (211, 646560), (213, 411680),
    (217, 103560), (218, 338440), (220, 103560), (223, 103360), (225, 131520), (226, 103560),
    (230, 543200), (231, 778080), (233, 45153840), (234, 2561040), (235, 2745120), (236, 5306160),
    (237, 5306160), (238, 94073760), (239, 10825260), (240, 8763000), (241, 4381500), (242, 5040960),
    (243, 105860160), (244, 10081920), (245, 10081920), (246, 5040960), (247, 104274780), (248, 10350360),
    (249, 10702680), (250, 4646700), (251, 5164040), (252, 117081240), (253, 23235000), (254, 11627640),
    (256, 111488820), (257, 23235000), (258, 18548820), (260, 119631360), (261, 22500240), (262, 9998040),
    (263, 489840), (264, 6808200), (265, 625080), (266, 83249880), (267, 22724880), (268, 11627640),
    (269, 265200), (270, 3730720), (271, 2383640), (272, 2282280), (273, 3211320), (274, 92994120),
    (275, 9582240), (276, 8058360), (277, 3775200), (278, 14258160), (281, 2376360), (331, 368760),
    (333, 2347140), (334, 142260), (335, 255720), (338, 3805920), (349, 3967560), (350, 70641),
    (351, 601041), (352, 244920), (355, 4748040), (360, 1015920), (366, 469760), (372, 879280),
    (375, 1293120), (383, 469760), (386, 2953620), (387, 3057180), (399, 1564600), (400, 840780),
    (401, 320700), (408, 207120), (416, 924660), (417, 924660), (425, 394260), (426, 394260),
    (429, 394260), (432, 244920), (433, 244920), (434, 285480), (435, 3296900), (436, 1318520),
    (438, 3296900), (439, 285480), (440, 1092020), (442, 743900), (444, 1563440), (445, 1336940),
    (449, 2722280), (452, 2948780), (459, 646560), (460, 360000), (463, 646560), (464, 982840),
    (465, 103560), (466, 573320), (467, 1269400), (468, 519280), (470, 446040), (471, 23720),
    (474, 469760), (475, 769480), (476, 355640), (477, 19360), (479, 523640), (480, 879280),
    (482, 469760), (483, 823360), (484, 53880), (487, 1396680), (488, 982840), (490, 646560),
    (491, 982840), (492, 103560), (494, 1293120), (496, 23720), (497, 1396680), (498, 982840),
    (500, 627200), (505, 8763000), (506, 4381500), (509, 2319240), (514, 10081920), (515, 5040960),
    (518, 5040960), (523, 13521240), (524, 7465260), (525, 1409280), (527, 7817580), (528, 1761600),
    (529, 2113920), (530, 1056960), (532, 46510560), (533, 34882920), (534, 23255280), (535, 11627640),
    (536, 27243120), (537, 15615480), (538, 7975680), (539, 610920), (540, 69705000), (541, 51156180),
    (542, 32607360), (543, 14058540), (544, 46470000), (545, 27921180), (546, 23235000), (548, 37053120),
    (549, 27544920), (550, 18036720), (551, 9018360), (552, 19790760), (553, 10282560), (554, 2528400),
    (556, 44919360), (557, 33556920), (558, 22194480), (559, 11097240), (560, 22459680), (561, 11097240),
    (565, 9582240), (566, 5299080), (567, 1015920), (568, 507960), (569, 4791120), (570, 507960),
    (572, 2031840), (577, 10063200), (579, 15611460), (580, 14757280), (581, 14699700), (582, 2537480),
    (583, 5086440), (584, 5349080), (585, 5567160)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node27_checked : check (⟨[(270, -1)], -1⟩ :: ⟨[(224, 1)], 19⟩ :: ⟨[(242, 1)], 0⟩ :: ⟨[(232, 1)], 0⟩ :: ⟨[(294, 1)], 0⟩ :: ⟨[(224, 1)], 20⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(224, 1)], 21⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(253, 1)], 0⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(224, 1)], 22⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(224, 1)], 23⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(243, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: rows) node27 = true :=
  by decide +kernel

private def node23 : Refutation 314 :=
  .split 270 0 node24 node27

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node23_checked : check (⟨[(224, 1)], 19⟩ :: ⟨[(242, 1)], 0⟩ :: ⟨[(232, 1)], 0⟩ :: ⟨[(294, 1)], 0⟩ :: ⟨[(224, 1)], 20⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(224, 1)], 21⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(253, 1)], 0⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(224, 1)], 22⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(224, 1)], 23⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(243, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: rows) node23 = true :=
  Bool.and_eq_true_iff.mpr ⟨node24_checked, node27_checked⟩

private def node28 : Refutation 314 :=
  (.combination [
    (0, 1228996), (1, 525528), (2, 525528), (3, 1766544), (5, 4129440), (7, 3533088),
    (8, 1087968), (10, 2738616), (12, 1799256), (14, 4129440), (15, 1780680), (16, 5552739),
    (17, 4161915), (18, 5552739), (19, 2064720), (20, 2064720), (22, 1423299), (24, 95979),
    (25, 29496), (29, 265464), (31, 199137), (32, 169641), (33, 58992), (34, 58992),
    (35, 58992), (36, 589920), (37, 169641), (38, 140145), (39, 412944), (40, 412944),
    (41, 589920), (42, 169641), (43, 140145), (44, 412944), (46, 274920), (47, 589920),
    (51, 243303), (54, 265464), (55, 169641), (56, 140145), (57, 412944), (58, 274920),
    (59, 589920), (63, 243303), (66, 265464), (70, 105279), (73, 302616), (74, 105279),
    (79, 138024), (80, 138024), (81, 92750), (82, 154815), (84, 125319), (85, 125319),
    (86, 154815), (89, 125319), (90, 154815), (95, 154815), (96, 154815), (98, 508767),
    (99, 125319), (101, 154815), (107, 154815), (109, 154815), (110, 508767), (111, 7656),
    (112, 37152), (114, 147159), (115, 147159), (116, 363087), (118, 293103), (119, 67435),
    (121, 330255), (122, 293103), (123, 293103), (124, 558567), (125, 632556), (126, 318168),
    (127, 6232), (129, 12384), (135, 6232), (139, 12384), (144, 88244), (145, 37232),
    (148, 31000), (152, 38628), (153, 12464), (155, 6232), (160, 75780), (162, 48140),
    (163, 41908), (165, 41988), (166, 79140), (167, 12464), (168, 6232), (171, 75780),
    (173, 48140), (174, 41908), (176, 41988), (177, 79140), (178, 35756), (179, 29524),
    (181, 41988), (182, 41988), (183, 41908), (184, 48140), (189, 88244), (191, 94476),
    (193, 82092), (195, 75860), (197, 94476), (199, 88244), (203, 41908), (204, 48140),
    (206, 117768), (207, 117768), (210, 94476), (212, 88244), (216, 41908), (217, 48140),
    (219, 117768), (220, 117768), (223, 29524), (224, 35756), (225, 117768), (226, 117768),
    (229, 48140), (230, 41908), (232, 2870948), (234, 375940), (235, 374160), (236, 383448),
    (237, 4654968), (238, 2064720), (239, 525528), (241, 367092), (242, 4654968), (243, 2064720),
    (244, 525528), (246, 4426656), (247, 1650648), (248, 562680), (250, 462588), (251, 9028242),
    (252, 1887744), (253, 1373046), (255, 8933484), (256, 1780680), (257, 860256), (259, 8979924),
    (260, 1799256), (261, 915984), (263, 453300), (265, 6182904), (266, 1766544), (267, 883272),
    (269, 446232), (271, 425436), (273, 7494870), (274, 1132506), (275, 525528), (276, 106326),
    (306, 44244), (308, 93780), (311, 13140), (314, 9288), (325, 16356), (329, 77748),
    (330, 443892), (332, 366144), (333, 26760), (336, 241956), (337, 259476), (338, 213807),
    (341, 213807), (344, 75783), (348, 34740), (350, 58992), (352, 316836), (354, 288972),
    (358, 196172), (359, 312798), (361, 37004), (366, 29496), (367, 5460), (372, 14748),
    (374, 24768), (378, 12464), (380, 12464), (382, 12464), (384, 12464), (391, 12464),
    (402, 438366), (407, 131780), (411, 134775), (412, 29496), (413, 29496), (415, 140145),
    (416, 140145), (419, 140145), (421, 140145), (424, 140145), (425, 140145), (432, 58992),
    (434, 125319), (435, 125319), (437, 125319), (439, 88167), (441, 67435), (443, 125319),
    (444, 88167), (448, 67435), (451, 75091), (462, 49616), (463, 79140), (464, 79140),
    (466, 66756), (467, 12464), (468, 41988), (474, 66756), (475, 41988), (476, 12464),
    (482, 24768), (486, 24768), (489, 88244), (490, 130232), (491, 130232), (492, 51092),
    (493, 155000), (494, 130232), (495, 88244), (496, 155000), (497, 130232), (499, 88244),
    (504, 2064720), (505, 1539192), (506, 1013664), (507, 488136), (513, 2064720), (514, 1539192),
    (515, 1013664), (516, 488136), (522, 2213328), (523, 1650648), (524, 1087968), (525, 525288),
    (526, 562680), (531, 5454792), (532, 4081746), (533, 2708700), (534, 1335654), (535, 3601788),
    (536, 2228742), (537, 1748784), (539, 3441024), (540, 2580768), (541, 1720512), (542, 860256),
    (543, 1977180), (544, 1116924), (545, 513336), (547, 3663936), (548, 2747952), (549, 1831968),
    (550, 915984), (551, 2153652), (552, 1237668), (553, 643368), (555, 3533088), (556, 2649816),
    (557, 1766544), (558, 883272), (559, 1766544), (560, 883272), (564, 1426764), (565, 1007562),
    (566, 588360), (567, 275484), (568, 713382), (569, 294180), (571, 331338), (576, 1645346),
    (578, 1769820), (579, 1762752), (580, 1678236), (582, 390144), (583, 362280), (584, 345924)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node28_checked : check (⟨[(224, -1)], -20⟩ :: ⟨[(242, 1)], 0⟩ :: ⟨[(232, 1)], 0⟩ :: ⟨[(294, 1)], 0⟩ :: ⟨[(224, 1)], 20⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(224, 1)], 21⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(253, 1)], 0⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(224, 1)], 22⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(224, 1)], 23⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(243, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: rows) node28 = true :=
  by decide +kernel

private def node22 : Refutation 314 :=
  .split 224 19 node23 node28

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node22_checked : check (⟨[(242, 1)], 0⟩ :: ⟨[(232, 1)], 0⟩ :: ⟨[(294, 1)], 0⟩ :: ⟨[(224, 1)], 20⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(224, 1)], 21⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(253, 1)], 0⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(224, 1)], 22⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(224, 1)], 23⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(243, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: rows) node22 = true :=
  Bool.and_eq_true_iff.mpr ⟨node23_checked, node28_checked⟩

private def node29 : Refutation 314 :=
  (.combination [
    (0, 70006920), (1, 3518880), (2, 31704120), (4, 10556640), (6, 63408240), (7, 2307120),
    (9, 5767800), (11, 28849680), (14, 31704120), (15, 14040600), (16, 9228480), (19, 7037760),
    (21, 15519240), (22, 2753280), (26, 317160), (28, 6715800), (30, 1320840), (31, 1320840),
    (35, 12797280), (36, 1320840), (37, 1320840), (38, 1649640), (39, 331840), (40, 13431600),
    (41, 1638000), (42, 1638000), (43, 1649640), (44, 634320), (45, 1638000), (46, 13431600),
    (50, 11640), (53, 8092000), (54, 1320840), (55, 1320840), (56, 331840), (57, 1638000),
    (58, 13431600), (60, 989000), (61, 989000), (64, 1306160), (65, 13099760), (72, 9268840),
    (79, 11640), (80, 5710160), (81, 5394960), (83, 4760640), (84, 5394960), (85, 5394960),
    (88, 5077800), (89, 5077800), (92, 1376200), (93, 1376200), (94, 3701600), (95, 4335920),
    (97, 5351240), (98, 5394960), (100, 5394960), (104, 5394960), (105, 5394960), (109, 331840),
    (110, 2553040), (111, 2553040), (113, 3159080), (114, 2524760), (115, 4162760), (117, 1005640),
    (118, 1005640), (120, 3558680), (121, 6717760), (122, 2381840), (123, 7721440), (124, 13466520),
    (125, 6715800), (126, 317160), (128, 159920), (130, 671840), (131, 232360), (133, 317160),
    (134, 105720), (136, 211440), (142, 189960), (143, 883280), (144, 317160), (150, 6411080),
    (151, 194760), (153, 317160), (161, 477080), (162, 794240), (166, 380480), (167, 63320),
    (168, 5955480), (170, 523720), (171, 427120), (174, 6495880), (177, 84800), (178, 401960),
    (182, 561880), (183, 879040), (185, 6385920), (188, 819400), (190, 671840), (192, 511920),
    (194, 194760), (197, 317160), (202, 477080), (203, 794240), (209, 904200), (211, 587040),
    (214, 427120), (217, 109960), (220, 6385920), (222, 84800), (223, 401960), (228, 561880),
    (229, 879040), (231, 61850520), (232, 3143520), (233, 4206600), (234, 5236740), (235, 6621720),
    (236, 98829060), (237, 12596040), (238, 9077160), (239, 4538580), (240, 6715800), (241, 162922680),
    (242, 12552240), (243, 33905640), (245, 133867680), (246, 15331080), (247, 13023960), (248, 5935200),
    (249, 6924960), (250, 155103640), (251, 31142320), (252, 16433520), (254, 159370380), (255, 31704120),
    (256, 15002280), (258, 147109680), (259, 28849680), (260, 11563560), (262, 6331360), (263, 1288100),
    (264, 111462120), (265, 31704120), (266, 16349760), (268, 6385920), (270, 3585400), (271, 3290720),
    (272, 127667160), (273, 12502320), (274, 11780880), (275, 5770200), (314, 1479060), (320, 951480),
    (321, 94080), (328, 3080880), (330, 280980), (332, 1892400), (336, 4840920), (337, 11640),
    (347, 4700280), (348, 135551), (349, 769871), (351, 5850540), (353, 6715800), (358, 480960),
    (367, 169600), (370, 1978000), (372, 6383960), (373, 954160), (379, 6385920), (383, 169600),
    (388, 56880), (389, 56880), (397, 2427960), (414, 1638000), (415, 1003680), (418, 331840),
    (420, 331840), (423, 1003680), (424, 1638000), (427, 671840), (432, 634320), (433, 3701600),
    (436, 3701600), (438, 2524760), (440, 2381840), (443, 2524760), (444, 634320), (447, 6083440),
    (450, 3558680), (457, 265640), (458, 1094720), (461, 688520), (462, 1783240), (465, 954160),
    (466, 883280), (467, 169600), (470, 194760), (471, 169600), (474, 1454280), (475, 359560),
    (477, 523720), (478, 1978000), (479, 194760), (481, 954160), (482, 523720), (485, 784560),
    (486, 1808400), (488, 713680), (489, 1978000), (490, 169600), (491, 194760), (492, 954160),
    (493, 169600), (495, 954160), (496, 1978000), (498, 523720), (503, 9077160), (504, 4538580),
    (507, 1019700), (512, 116464800), (513, 82559160), (514, 48653520), (515, 14747880), (516, 103912560),
    (518, 91360320), (519, 78808080), (520, 66255840), (521, 16484640), (522, 9395880), (523, 2307120),
    (524, 1153560), (525, 7088760), (530, 65225280), (531, 48791760), (532, 32358240), (533, 15924720),
    (534, 38783240), (535, 22349720), (536, 12341200), (538, 60009120), (539, 45006840), (540, 30004560),
    (541, 15002280), (542, 34155540), (543, 19153260), (544, 8301960), (546, 46254240), (547, 34690680),
    (548, 23127120), (549, 11563560), (550, 24120360), (551, 12556800), (552, 1986480), (554, 63408240),
    (555, 47058480), (556, 30708720), (557, 14358960), (558, 31704120), (559, 15354360), (563, 12502320),
    (564, 6491640), (565, 480960), (566, 240480), (567, 6251160), (568, 240480), (570, 961920),
    (575, 14316080), (576, 561800), (577, 21170920), (578, 25650040), (579, 20767000), (580, 3110240),
    (581, 12828980), (582, 4753680), (583, 14371360)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node29_checked : check (⟨[(242, -1)], -1⟩ :: ⟨[(232, 1)], 0⟩ :: ⟨[(294, 1)], 0⟩ :: ⟨[(224, 1)], 20⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(224, 1)], 21⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(253, 1)], 0⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(224, 1)], 22⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(224, 1)], 23⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(243, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: rows) node29 = true :=
  by decide +kernel

private def node21 : Refutation 314 :=
  .split 242 0 node22 node29

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node21_checked : check (⟨[(232, 1)], 0⟩ :: ⟨[(294, 1)], 0⟩ :: ⟨[(224, 1)], 20⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(224, 1)], 21⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(253, 1)], 0⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(224, 1)], 22⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(224, 1)], 23⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(243, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: rows) node21 = true :=
  Bool.and_eq_true_iff.mpr ⟨node22_checked, node29_checked⟩

private def node30 : Refutation 314 :=
  (.combination [
    (0, 1539240), (1, 583920), (5, 1167840), (10, 583920), (13, 583920), (20, 298560),
    (21, 124680), (23, 4080), (27, 114600), (29, 13320), (30, 9240), (31, 8160),
    (32, 8160), (33, 8160), (34, 237360), (35, 9240), (36, 5160), (37, 8160),
    (38, 9240), (39, 237360), (40, 9240), (41, 5160), (42, 8160), (44, 9240),
    (45, 237360), (47, 5160), (48, 1080), (51, 1080), (52, 229200), (53, 9240),
    (54, 5160), (55, 9240), (56, 9240), (57, 237360), (59, 4080), (64, 173760),
    (66, 4080), (71, 173760), (74, 4080), (79, 141520), (80, 113520), (82, 109440),
    (83, 109440), (84, 113520), (87, 109440), (88, 113520), (91, 105360), (92, 109440),
    (93, 8160), (94, 8160), (96, 8160), (97, 109440), (99, 113520), (103, 51000),
    (104, 55080), (105, 62520), (107, 62520), (108, 63600), (109, 51000), (110, 55080),
    (112, 62520), (113, 62520), (114, 63600), (115, 1080), (118, 26920), (119, 54000),
    (120, 54000), (121, 108360), (122, 109440), (123, 321120), (124, 148320), (125, 1360),
    (127, 11600), (129, 11600), (131, 29360), (132, 1360), (135, 1360), (142, 32080),
    (143, 1360), (148, 125760), (150, 17760), (151, 1360), (154, 125760), (158, 17760),
    (159, 6160), (162, 138720), (165, 1360), (169, 4320), (171, 11600), (172, 12960),
    (176, 11600), (177, 12960), (181, 24560), (182, 25920), (185, 133920), (187, 6160),
    (189, 30720), (191, 19120), (193, 17760), (195, 19120), (197, 17760), (200, 6160),
    (203, 4800), (207, 133920), (208, 1360), (210, 4320), (214, 11600), (215, 12960),
    (217, 4320), (221, 11600), (222, 12960), (223, 4320), (227, 24560), (228, 25920),
    (230, 1363920), (231, 46200), (232, 106200), (233, 75120), (234, 75120), (235, 3588120),
    (236, 283080), (237, 741360), (239, 148320), (240, 1469160), (241, 139920), (242, 139920),
    (243, 69960), (244, 1920240), (245, 182880), (246, 182880), (247, 91440), (248, 204720),
    (249, 3110960), (250, 596480), (251, 417360), (252, 17400), (253, 3327120), (254, 626880),
    (255, 378480), (256, 21480), (257, 2876040), (258, 583920), (259, 335520), (261, 133920),
    (263, 2498040), (264, 626880), (265, 338160), (266, 21480), (267, 114000), (269, 114000),
    (271, 2619480), (272, 367080), (273, 247440), (274, 43920), (315, 73200), (319, 21480),
    (320, 51720), (328, 44040), (329, 5280), (331, 44040), (332, 5280), (335, 122520),
    (346, 38760), (347, 3757), (348, 11917), (350, 68280), (352, 68280), (356, 21760),
    (357, 68880), (366, 61440), (367, 144240), (369, 25920), (372, 25920), (376, 133920),
    (382, 25920), (387, 4320), (396, 21360), (409, 8160), (417, 1080), (419, 1080),
    (422, 1080), (423, 1080), (427, 1080), (430, 8160), (433, 54360), (437, 54360),
    (439, 78440), (441, 54360), (442, 54360), (446, 24080), (449, 24080), (456, 11600),
    (457, 11600), (458, 29360), (460, 14320), (462, 43680), (465, 14320), (466, 43680),
    (468, 17760), (469, 17760), (470, 61440), (472, 25920), (473, 25920), (474, 32080),
    (477, 25920), (478, 17760), (480, 25920), (482, 17760), (486, 31200), (487, 6160),
    (488, 25920), (489, 61440), (490, 17760), (491, 25920), (492, 61440), (493, 17760),
    (494, 25920), (495, 25920), (502, 2563680), (503, 1822320), (504, 1080960), (505, 339600),
    (506, 2280600), (508, 1997520), (509, 1714440), (510, 1431360), (511, 139920), (512, 69960),
    (515, 69960), (520, 182880), (521, 91440), (524, 91440), (529, 1487280), (530, 1087320),
    (531, 687360), (532, 304800), (533, 946960), (534, 547000), (535, 406640), (537, 1385040),
    (538, 1028040), (539, 671040), (540, 335520), (541, 847920), (542, 490920), (543, 310800),
    (545, 1342080), (546, 1006560), (547, 671040), (548, 335520), (549, 826440), (550, 490920),
    (551, 310800), (553, 1210800), (554, 894120), (555, 577440), (556, 282240), (557, 605400),
    (558, 288720), (562, 726240), (563, 522720), (564, 319200), (565, 159600), (566, 471960),
    (567, 268440), (568, 217680), (569, 213960), (574, 235360), (575, 42640), (576, 505200),
    (577, 379800), (578, 379800), (579, 94600), (580, 247200), (581, 247200), (582, 181200)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node30_checked : check (⟨[(232, -1)], -1⟩ :: ⟨[(294, 1)], 0⟩ :: ⟨[(224, 1)], 20⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(224, 1)], 21⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(253, 1)], 0⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(224, 1)], 22⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(224, 1)], 23⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(243, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: rows) node30 = true :=
  by decide +kernel

private def node20 : Refutation 314 :=
  .split 232 0 node21 node30

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node20_checked : check (⟨[(294, 1)], 0⟩ :: ⟨[(224, 1)], 20⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(224, 1)], 21⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(253, 1)], 0⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(224, 1)], 22⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(224, 1)], 23⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(243, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: rows) node20 = true :=
  Bool.and_eq_true_iff.mpr ⟨node21_checked, node30_checked⟩

private def node31 : Refutation 314 :=
  (.combination [
    (0, 3516), (5, 492), (7, 1230), (11, 1830), (14, 1548), (15, 2268),
    (16, 732), (19, 720), (20, 348), (26, 6), (28, 6), (29, 6),
    (33, 12), (34, 6), (35, 6), (36, 6), (37, 220), (38, 12),
    (39, 6), (40, 6), (41, 6), (43, 140), (44, 12), (51, 6),
    (52, 6), (53, 6), (54, 220), (55, 140), (56, 12), (58, 6),
    (60, 214), (62, 6), (63, 12), (65, 6), (67, 134), (69, 6),
    (70, 12), (75, 134), (76, 214), (78, 25), (94, 19), (95, 6),
    (105, 19), (107, 220), (110, 19), (113, 140), (117, 19), (121, 6),
    (122, 720), (123, 360), (130, 30), (139, 24), (164, 54), (165, 54),
    (170, 30), (171, 30), (173, 84), (175, 30), (176, 30), (178, 84),
    (180, 30), (181, 30), (207, 30), (209, 30), (211, 24), (213, 30),
    (214, 30), (216, 60), (220, 30), (221, 30), (222, 60), (226, 30),
    (227, 30), (229, 3210), (230, 30), (231, 336), (232, 234), (233, 66),
    (234, 7560), (235, 720), (236, 720), (237, 360), (238, 366), (239, 2928),
    (240, 1098), (241, 366), (243, 6000), (244, 1122), (245, 630), (246, 192),
    (247, 318), (248, 7560), (249, 720), (250, 720), (251, 360), (252, 7560),
    (253, 720), (254, 720), (255, 360), (256, 1260), (257, 120), (258, 120),
    (259, 60), (260, 60), (262, 8400), (263, 720), (264, 834), (266, 450),
    (268, 450), (270, 7437), (271, 777), (272, 630), (273, 291), (303, 34),
    (306, 14), (316, 132), (317, 300), (327, 204), (330, 2), (332, 100),
    (333, 222), (338, 220), (341, 140), (353, 390), (355, 19), (356, 99),
    (365, 60), (367, 180), (372, 180), (400, 84), (401, 6), (402, 90),
    (403, 90), (404, 6), (405, 6), (406, 6), (412, 6), (413, 6),
    (461, 60), (465, 60), (469, 60), (471, 84), (472, 84), (473, 84),
    (474, 24), (488, 60), (491, 60), (493, 60), (494, 60), (495, 60),
    (501, 720), (502, 360), (505, 360), (510, 1464), (511, 1098), (512, 732),
    (513, 366), (514, 366), (519, 1368), (520, 930), (521, 492), (522, 246),
    (523, 438), (528, 720), (529, 360), (532, 360), (536, 720), (537, 360),
    (540, 360), (544, 120), (545, 60), (548, 60), (552, 3336), (553, 2502),
    (554, 1668), (555, 834), (556, 3006), (557, 2172), (558, 2676), (560, 2796),
    (561, 774), (562, 435), (563, 96), (564, 48), (565, 387), (566, 48),
    (568, 201), (569, 63), (573, 511), (575, 85), (576, 509), (577, 429),
    (578, 42), (579, 222), (580, 54), (581, 516)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node31_checked : check (⟨[(294, -1)], -1⟩ :: ⟨[(224, 1)], 20⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(224, 1)], 21⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(253, 1)], 0⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(224, 1)], 22⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(224, 1)], 23⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(243, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: rows) node31 = true :=
  by decide +kernel

private def node19 : Refutation 314 :=
  .split 294 0 node20 node31

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node19_checked : check (⟨[(224, 1)], 20⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(224, 1)], 21⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(253, 1)], 0⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(224, 1)], 22⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(224, 1)], 23⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(243, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: rows) node19 = true :=
  Bool.and_eq_true_iff.mpr ⟨node20_checked, node31_checked⟩

private def node32 : Refutation 314 :=
  (.combination [
    (0, 7124), (1, 16560), (3, 8082), (4, 6624), (5, 484), (6, 16560),
    (8, 8082), (10, 16560), (11, 8082), (12, 26496), (13, 26496), (14, 26496),
    (15, 6624), (16, 6624), (18, 8082), (20, 595), (21, 104), (25, 618),
    (27, 1262), (28, 1158), (29, 208), (30, 208), (31, 208), (32, 1880),
    (33, 1158), (34, 1054), (35, 1880), (36, 1880), (37, 1880), (38, 1158),
    (39, 1054), (40, 1880), (42, 1880), (43, 1880), (44, 618), (47, 722),
    (51, 1158), (52, 1054), (53, 1880), (54, 1880), (55, 1880), (56, 618),
    (59, 722), (63, 618), (66, 722), (70, 206), (73, 309), (74, 516),
    (75, 516), (76, 516), (78, 104), (82, 104), (86, 104), (91, 104),
    (92, 104), (94, 1340), (97, 104), (103, 104), (105, 104), (106, 1340),
    (110, 104), (111, 104), (112, 1340), (114, 2428), (115, 412), (117, 2428),
    (118, 2428), (119, 2428), (120, 3355), (121, 3312), (122, 1833), (228, 15435),
    (229, 1462), (230, 925), (231, 2775), (232, 2775), (233, 26496), (234, 9936),
    (235, 3312), (237, 2775), (238, 26496), (239, 9936), (240, 3312), (242, 26496),
    (243, 9936), (244, 3312), (246, 1833), (247, 51311), (248, 8394), (249, 5284),
    (250, 869), (251, 41139), (252, 8082), (253, 3312), (255, 41139), (256, 8082),
    (257, 3312), (259, 1833), (261, 41139), (262, 8082), (263, 3312), (265, 1833),
    (267, 1833), (269, 39591), (270, 6534), (271, 3312), (272, 641), (301, 519),
    (302, 834), (303, 999), (305, 480), (306, 165), (325, 834), (326, 480),
    (331, 354), (332, 834), (344, 964), (346, 208), (348, 1833), (350, 1833),
    (352, 1833), (354, 1912), (355, 1192), (357, 492), (362, 467), (363, 13),
    (368, 960), (371, 973), (372, 506), (398, 1972), (403, 1538), (404, 942),
    (405, 942), (406, 942), (407, 1), (408, 104), (409, 104), (410, 104),
    (411, 1672), (412, 1672), (413, 309), (415, 1672), (416, 309), (417, 1672),
    (419, 309), (420, 1672), (421, 1672), (428, 644), (432, 436), (436, 436),
    (437, 412), (442, 436), (444, 412), (447, 412), (500, 13248), (501, 9936),
    (502, 6624), (503, 3312), (504, 3312), (509, 13248), (510, 9936), (511, 6624),
    (512, 3312), (513, 3312), (518, 13248), (519, 9936), (520, 6624), (521, 3312),
    (522, 3312), (527, 15922), (528, 11507), (529, 7092), (530, 3546), (531, 9361),
    (532, 4946), (533, 2800), (535, 13248), (536, 9936), (537, 6624), (538, 3312),
    (539, 6999), (540, 3687), (541, 750), (543, 13248), (544, 9936), (545, 6624),
    (546, 3312), (547, 6999), (548, 3687), (549, 750), (551, 13248), (552, 9936),
    (553, 6624), (554, 3312), (555, 6999), (556, 3687), (557, 750), (560, 9402),
    (561, 6731), (562, 4060), (563, 2030), (564, 4701), (565, 2030), (572, 8415),
    (574, 7797), (575, 7797), (576, 7797), (578, 537), (579, 537), (580, 537)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node32_checked : check (⟨[(224, -1)], -21⟩ :: ⟨[(234, 1)], 0⟩ :: ⟨[(224, 1)], 21⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(253, 1)], 0⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(224, 1)], 22⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(224, 1)], 23⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(243, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: rows) node32 = true :=
  by decide +kernel

private def node18 : Refutation 314 :=
  .split 224 20 node19 node32

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node18_checked : check (⟨[(234, 1)], 0⟩ :: ⟨[(224, 1)], 21⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(253, 1)], 0⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(224, 1)], 22⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(224, 1)], 23⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(243, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: rows) node18 = true :=
  Bool.and_eq_true_iff.mpr ⟨node19_checked, node32_checked⟩

private def node33 : Refutation 314 :=
  (.combination [
    (0, 3046828200), (2, 694986240), (3, 198164640), (5, 495411600), (7, 667716240), (9, 495411600),
    (10, 667716240), (12, 792658560), (13, 792658560), (14, 198164640), (17, 829342080), (18, 90943800),
    (23, 2832960), (24, 157113000), (26, 87551880), (27, 87551880), (30, 5665920), (31, 314226000),
    (32, 87551880), (33, 87551880), (35, 90384840), (36, 319891920), (37, 87551880), (38, 87551880),
    (41, 90384840), (42, 319891920), (44, 87551880), (45, 87551880), (48, 90384840), (49, 244664880),
    (50, 84718920), (51, 84718920), (52, 84718920), (53, 84718920), (54, 314226000), (61, 157113000),
    (68, 157113000), (76, 91664640), (77, 75227040), (79, 69561120), (80, 69561120), (81, 75227040),
    (84, 69561120), (85, 75227040), (90, 75227040), (91, 75227040), (93, 69561120), (94, 72394080),
    (96, 72394080), (102, 72394080), (104, 78060000), (105, 157113000), (109, 72394080), (110, 78060000),
    (111, 157113000), (113, 65448360), (114, 65448360), (116, 65448360), (117, 65448360), (118, 68281320),
    (119, 222561360), (120, 631177440), (121, 353599440), (124, 16763520), (126, 16763520), (137, 944320),
    (139, 16763520), (157, 16763520), (158, 16763520), (162, 944320), (163, 944320), (166, 15819200),
    (178, 16763520), (179, 16763520), (184, 16763520), (186, 16763520), (198, 16763520), (199, 16763520),
    (205, 16763520), (207, 16763520), (224, 16763520), (225, 16960680), (227, 2920803600), (228, 140512440),
    (229, 213087000), (230, 140512440), (231, 168444840), (232, 7106130840), (233, 566686440), (234, 580886880),
    (236, 273519000), (237, 1258727520), (238, 341634480), (239, 143469840), (240, 22193760), (241, 6379657320),
    (242, 829342080), (243, 631177440), (244, 266047560), (245, 403890000), (246, 7158616080), (247, 1021496160),
    (248, 681468000), (249, 185154600), (250, 7393305360), (251, 1055023200), (252, 631177440), (253, 185154600),
    (254, 3505058760), (255, 684714000), (256, 260868240), (258, 403890000), (260, 6207549960), (261, 953562960),
    (262, 588506640), (263, 129288360), (264, 109745640), (266, 121964160), (268, 6557322240), (269, 632997000),
    (270, 580886880), (271, 287288880), (312, 213087000), (316, 185154600), (321, 30766800), (322, 46480680),
    (328, 27932400), (330, 87551880), (331, 59619480), (334, 403890000), (343, 118154280), (344, 5873469),
    (345, 11539389), (346, 5665920), (347, 168444840), (348, 5665920), (349, 168444840), (351, 127539840),
    (354, 48955560), (359, 176799720), (360, 197160), (363, 197160), (364, 176799720), (366, 33724200),
    (369, 33724200), (370, 12218520), (387, 197160), (400, 40094280), (401, 40094280), (414, 84718920),
    (416, 84718920), (419, 84718920), (420, 84718920), (424, 84718920), (427, 5665920), (429, 69561120),
    (430, 66728160), (432, 69561120), (434, 66728160), (436, 62615400), (438, 72394080), (439, 72394080),
    (443, 65448360), (446, 65448360), (453, 16763520), (454, 16763520), (457, 16763520), (458, 33527040),
    (461, 33527040), (462, 16763520), (469, 17707840), (470, 17707840), (471, 944320), (473, 15819200),
    (474, 33527040), (477, 33527040), (478, 15819200), (481, 33527040), (482, 33527040), (484, 16763520),
    (485, 33527040), (488, 33527040), (491, 33527040), (492, 33527040), (494, 15819200), (499, 2323547520),
    (500, 1742660640), (501, 1161773760), (502, 580886880), (503, 2160751080), (504, 1579864200), (505, 1997954640),
    (507, 2480141760), (508, 440716800), (509, 319440720), (510, 198164640), (511, 99082320), (512, 121276080),
    (517, 928424400), (518, 563294520), (519, 198164640), (520, 99082320), (521, 365129880), (526, 1614944400),
    (527, 1118631000), (528, 622317600), (529, 311158800), (530, 896757120), (531, 400443720), (532, 178569840),
    (534, 1413782160), (535, 967759320), (536, 521736480), (537, 260868240), (538, 712358400), (539, 266335560),
    (540, 10934640), (542, 1043472960), (543, 782604720), (544, 521736480), (545, 260868240), (546, 527203800),
    (547, 266335560), (548, 10934640), (550, 1578296400), (551, 1119078120), (552, 659859840), (553, 329929920),
    (554, 881561640), (555, 422343360), (556, 184826880), (559, 593505120), (560, 299907120), (561, 6309120),
    (563, 296752560), (564, 3154560), (566, 137403000), (567, 78983760), (571, 517116720), (572, 33527040),
    (573, 645467280), (574, 539455920), (575, 551674440), (576, 82198840), (577, 64491000), (578, 92423400),
    (579, 221815640)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node33_checked : check (⟨[(234, -1)], -1⟩ :: ⟨[(224, 1)], 21⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(253, 1)], 0⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(224, 1)], 22⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(224, 1)], 23⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(243, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: rows) node33 = true :=
  by decide +kernel

private def node17 : Refutation 314 :=
  .split 234 0 node18 node33

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node17_checked : check (⟨[(224, 1)], 21⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(253, 1)], 0⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(224, 1)], 22⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(224, 1)], 23⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(243, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: rows) node17 = true :=
  Bool.and_eq_true_iff.mpr ⟨node18_checked, node33_checked⟩

private def node34 : Refutation 314 :=
  (.combination [
    (0, 25718838), (1, 24005160), (2, 20461428), (3, 3900267), (4, 51153570), (6, 25603344),
    (8, 51153570), (9, 25603344), (10, 7292322), (11, 80972271), (12, 80972271), (13, 20461428),
    (16, 24690096), (18, 758235), (22, 304416), (24, 2202789), (25, 3607908), (26, 3607908),
    (29, 608832), (30, 1100703), (31, 3607908), (32, 3607908), (34, 5913006), (35, 1709535),
    (36, 3607908), (37, 3607908), (40, 5913006), (41, 1709535), (43, 3607908), (44, 3607908),
    (47, 5621859), (48, 1709535), (49, 3303492), (50, 3303492), (51, 5304174), (52, 5304174),
    (53, 1100703), (54, 1709535), (57, 2000682), (61, 1709535), (64, 2000682), (68, 1709535),
    (71, 1709535), (72, 291147), (73, 291147), (76, 304416), (77, 304416), (79, 304416),
    (80, 304416), (83, 304416), (84, 304416), (87, 304416), (88, 304416), (103, 608832),
    (109, 608832), (112, 5253645), (113, 252745), (115, 5253645), (116, 5253645), (117, 5862477),
    (118, 4760391), (119, 10230714), (120, 4495410), (138, 1485786), (146, 1485786), (154, 1485786),
    (165, 1485786), (183, 1485786), (185, 1485786), (187, 1485786), (189, 1485786), (191, 1485786),
    (193, 1485786), (200, 1485786), (201, 1485786), (204, 1485786), (206, 1485786), (213, 1485786),
    (214, 1485786), (219, 1485786), (220, 1485786), (226, 44178372), (227, 6264606), (228, 2725947),
    (229, 8429475), (230, 8414478), (231, 36451107), (232, 7292322), (233, 3656664), (235, 9418605),
    (236, 81845712), (237, 30692142), (238, 10230714), (240, 81845712), (241, 30692142), (242, 10230714),
    (244, 1208385), (245, 93341556), (246, 19558728), (247, 14688072), (248, 38052), (249, 126130320),
    (250, 25603344), (251, 14688072), (253, 126130320), (254, 25603344), (255, 14688072), (257, 3090291),
    (259, 118025244), (260, 24005160), (261, 14003136), (263, 4495410), (265, 4152942), (267, 115544121),
    (268, 23931861), (269, 10230714), (287, 7442118), (288, 1240353), (292, 5387310), (293, 897885),
    (299, 2164869), (302, 2149872), (306, 2292030), (307, 2307027), (312, 1636014), (317, 1651011),
    (321, 342468), (329, 38511), (330, 38511), (333, 1208385), (335, 291147), (338, 291147),
    (344, 608832), (346, 3009624), (348, 3009624), (350, 2667156), (352, 5000900), (353, 4495410),
    (355, 1074936), (358, 2448279), (363, 4330185), (366, 38052), (370, 38052), (388, 1405119),
    (401, 6645015), (402, 5570079), (403, 5570079), (404, 5265663), (413, 5013027), (415, 5013027),
    (416, 3912324), (418, 5013027), (419, 5013027), (420, 3912324), (423, 5013027), (424, 4165069),
    (426, 6115113), (427, 608832), (430, 6115113), (432, 608832), (434, 6115113), (435, 252745),
    (436, 6115113), (440, 5506281), (442, 252745), (444, 202107), (445, 252745), (447, 202107),
    (483, 1485786), (484, 1485786), (485, 1485786), (486, 1485786), (487, 1485786), (488, 1485786),
    (489, 1485786), (490, 1485786), (491, 1485786), (493, 1485786), (498, 14626656), (499, 10969992),
    (500, 7313328), (501, 3656664), (502, 8542719), (503, 4886055), (504, 2458782), (507, 40922856),
    (508, 30692142), (509, 20461428), (510, 10230714), (511, 10230714), (516, 40922856), (517, 30692142),
    (518, 20461428), (519, 10230714), (520, 10230714), (525, 58523976), (526, 43873956), (527, 29223936),
    (528, 14611968), (529, 39003300), (530, 24353280), (531, 19482624), (533, 58752288), (534, 44064216),
    (535, 29376144), (536, 14688072), (537, 36158568), (538, 21470496), (539, 13564848), (541, 58752288),
    (542, 44064216), (543, 29376144), (544, 14688072), (545, 36158568), (546, 21470496), (547, 13564848),
    (549, 56012544), (550, 42009408), (551, 28006272), (552, 14003136), (553, 34674540), (554, 20671404),
    (555, 13336536), (558, 40922856), (559, 30692142), (560, 20461428), (561, 10230714), (562, 21486405),
    (563, 11255691), (564, 2049954), (570, 22618560), (571, 6044616), (572, 22513053), (573, 20803518),
    (574, 20461050), (576, 14997), (578, 1612959)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node34_checked : check (⟨[(224, -1)], -22⟩ :: ⟨[(295, 1)], 0⟩ :: ⟨[(253, 1)], 0⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(224, 1)], 22⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(224, 1)], 23⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(243, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: rows) node34 = true :=
  by decide +kernel

private def node16 : Refutation 314 :=
  .split 224 21 node17 node34

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node16_checked : check (⟨[(295, 1)], 0⟩ :: ⟨[(253, 1)], 0⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(224, 1)], 22⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(224, 1)], 23⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(243, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: rows) node16 = true :=
  Bool.and_eq_true_iff.mpr ⟨node17_checked, node34_checked⟩

private def node35 : Refutation 314 :=
  (.combination [
    (0, 101819000), (1, 1973736), (3, 5921208), (5, 2536314), (7, 5921208), (8, 2536314),
    (9, 446580), (10, 8360526), (11, 8360526), (12, 1973736), (15, 14914310), (16, 5612380),
    (21, 54416), (23, 96638), (24, 786418), (25, 786418), (28, 108832), (29, 722112),
    (30, 786418), (31, 786418), (32, 319116), (33, 1343552), (34, 722112), (35, 786418),
    (36, 786418), (37, 319116), (39, 1343552), (40, 722112), (42, 467302), (43, 467302),
    (46, 521718), (47, 370664), (48, 732002), (49, 732002), (50, 1234720), (51, 1234720),
    (52, 613280), (56, 502718), (63, 502718), (71, 502718), (72, 502718), (75, 32332),
    (77, 32332), (78, 32332), (79, 32332), (81, 108832), (82, 32332), (83, 32332),
    (85, 108832), (88, 32332), (89, 32332), (92, 86748), (93, 22084), (98, 86748),
    (99, 86748), (103, 319332), (104, 86748), (105, 86748), (109, 319332), (111, 495452),
    (112, 221348), (114, 582200), (115, 582200), (116, 549868), (117, 398814), (118, 14448728),
    (119, 6043168), (121, 31080), (123, 31080), (133, 31080), (134, 31080), (137, 31080),
    (142, 31080), (151, 31080), (155, 163248), (156, 163248), (158, 194328), (159, 194328),
    (162, 31080), (163, 31080), (164, 31080), (169, 31080), (174, 31080), (176, 163248),
    (177, 163248), (178, 194328), (179, 194328), (181, 132168), (182, 31080), (184, 31080),
    (189, 62160), (194, 62160), (196, 163248), (197, 163248), (199, 194328), (200, 194328),
    (201, 132168), (203, 31080), (205, 31080), (212, 62160), (218, 62160), (221, 31080),
    (223, 31080), (225, 61537848), (226, 3388212), (227, 4583422), (228, 3584739), (229, 3435879),
    (230, 141880242), (231, 13512404), (232, 13958984), (233, 6532912), (234, 3774044), (235, 11842416),
    (236, 3947472), (237, 1973736), (239, 136626096), (240, 15831632), (241, 13857896), (242, 5942080),
    (244, 142634250), (245, 15256178), (246, 14541968), (247, 6074248), (248, 94962375), (249, 10426160),
    (250, 9863582), (251, 3944923), (252, 54059289), (253, 6530628), (254, 5968050), (255, 1997157),
    (258, 142552626), (259, 15174554), (260, 14541968), (261, 6074248), (262, 6043168), (264, 6043168),
    (266, 141458802), (267, 14250266), (268, 14541968), (269, 6276424), (270, 286002), (271, 893160),
    (273, 196527), (274, 286002), (275, 47667), (276, 1973736), (277, 1973736), (278, 657912),
    (284, 50433360), (287, 8405560), (289, 50433360), (292, 8405560), (307, 2292573), (312, 2094322),
    (313, 4240339), (317, 295416), (321, 4143174), (334, 502718), (337, 502718), (340, 81624),
    (343, 81624), (350, 108832), (351, 274104), (355, 445002), (356, 445002), (357, 3156),
    (362, 893160), (372, 223290), (385, 62160), (400, 1866306), (401, 1703058), (402, 1703058),
    (403, 1811890), (408, 319116), (409, 319116), (412, 732002), (414, 732002), (415, 9890),
    (417, 732002), (418, 732002), (419, 9890), (422, 412886), (423, 317986), (425, 915388),
    (427, 32332), (429, 915388), (430, 32332), (433, 915388), (434, 166932), (435, 563940),
    (439, 915388), (440, 108832), (441, 308096), (444, 308096), (445, 108832), (456, 132168),
    (459, 132168), (472, 132168), (475, 132168), (482, 31080), (483, 132168), (486, 132168),
    (492, 31080), (495, 194328), (496, 194328), (497, 14405564), (498, 7202782), (501, 7426072),
    (502, 223290), (503, 446580), (506, 5921208), (507, 3947472), (508, 1973736), (510, 1973736),
    (515, 17805368), (516, 9889552), (517, 1973736), (519, 7915816), (524, 21722384), (525, 13254664),
    (526, 4786944), (527, 2393472), (528, 12540454), (529, 4072734), (530, 3358524), (531, 250842),
    (532, 15498788), (533, 9580129), (534, 3661470), (535, 1687734), (536, 9017551), (537, 3098892),
    (538, 2536314), (540, 11603256), (541, 7632363), (542, 3661470), (543, 1687734), (544, 7069785),
    (545, 3098892), (546, 2536314), (548, 21722384), (549, 13254664), (550, 4786944), (551, 2393472),
    (552, 12622078), (553, 4154358), (554, 3521772), (555, 495714), (557, 18520208), (558, 10254664),
    (559, 1989120), (561, 10546366), (562, 2280822), (563, 2572524), (564, 875106), (569, 2853922),
    (571, 1913150), (572, 9450718), (573, 9450718), (574, 1924752), (575, 2090199), (576, 1941339),
    (577, 2481576)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node35_checked : check (⟨[(295, -1)], -1⟩ :: ⟨[(253, 1)], 0⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(224, 1)], 22⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(224, 1)], 23⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(243, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: rows) node35 = true :=
  by decide +kernel

private def node15 : Refutation 314 :=
  .split 295 0 node16 node35

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node15_checked : check (⟨[(253, 1)], 0⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(224, 1)], 22⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(224, 1)], 23⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(243, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: rows) node15 = true :=
  Bool.and_eq_true_iff.mpr ⟨node16_checked, node35_checked⟩

private def node36 : Refutation 314 :=
  (.combination [
    (0, 13), (14, 2), (15, 1), (117, 2), (118, 1), (151, 1),
    (162, 1), (172, 1), (177, 1), (219, 1), (224, 9), (226, 1),
    (229, 21), (230, 2), (231, 2), (232, 1), (238, 24), (239, 2),
    (240, 5), (242, 1), (243, 21), (244, 2), (245, 2), (246, 1),
    (247, 21), (248, 2), (249, 2), (250, 1), (265, 21), (266, 2),
    (267, 2), (268, 1), (309, 1), (312, 1), (319, 1), (354, 1),
    (374, 1), (496, 2), (497, 1), (500, 1), (514, 17), (515, 12),
    (516, 7), (517, 2), (518, 15), (519, 10), (521, 11), (522, 9),
    (523, 2), (524, 1), (527, 1), (531, 2), (532, 1), (535, 1),
    (556, 2), (557, 1), (560, 1), (568, 1), (575, 1), (576, 1)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node36_checked : check (⟨[(253, -1)], -1⟩ :: ⟨[(304, 1)], 0⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(224, 1)], 22⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(224, 1)], 23⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(243, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: rows) node36 = true :=
  by decide +kernel

private def node14 : Refutation 314 :=
  .split 253 0 node15 node36

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node14_checked : check (⟨[(304, 1)], 0⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(224, 1)], 22⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(224, 1)], 23⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(243, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: rows) node14 = true :=
  Bool.and_eq_true_iff.mpr ⟨node15_checked, node36_checked⟩

private def node37 : Refutation 314 :=
  (.combination [
    (0, 747480), (1, 6804), (3, 15120), (5, 13608), (6, 15120), (7, 3402),
    (8, 13608), (9, 20412), (10, 4536), (11, 1134), (13, 285384), (14, 139290),
    (20, 3024), (22, 756), (23, 756), (27, 6048), (28, 756), (29, 756),
    (31, 756), (32, 6048), (33, 756), (34, 756), (38, 6048), (40, 756),
    (41, 756), (45, 5481), (46, 756), (47, 756), (48, 756), (50, 6048),
    (52, 756), (57, 3780), (59, 756), (60, 756), (64, 5481), (66, 756),
    (67, 756), (70, 756), (72, 50210), (73, 2268), (75, 2268), (76, 2268),
    (77, 2268), (80, 2268), (81, 2268), (84, 2268), (85, 1701), (88, 44162),
    (90, 2268), (92, 2268), (96, 2268), (99, 44162), (101, 756), (102, 2268),
    (103, 1701), (104, 44162), (108, 1701), (111, 46430), (115, 567), (116, 276312),
    (117, 143070), (118, 3780), (126, 2268), (128, 1512), (136, 4536), (139, 756),
    (144, 4536), (146, 756), (152, 1134), (154, 2268), (158, 5292), (159, 1512),
    (165, 2268), (167, 1512), (168, 756), (170, 2268), (172, 1512), (173, 756),
    (174, 2268), (181, 468), (182, 2052), (184, 2052), (185, 1608), (188, 2052),
    (189, 1608), (194, 2268), (196, 1134), (197, 660), (198, 660), (201, 1512),
    (202, 2268), (204, 540), (207, 2268), (211, 660), (214, 2268), (217, 660),
    (219, 1134), (221, 2268), (223, 1277046), (225, 141558), (226, 14082), (227, 8601),
    (228, 2955141), (229, 283116), (230, 280848), (231, 139857), (232, 27216), (233, 27216),
    (234, 9072), (235, 4536), (237, 2070936), (238, 201660), (239, 199392), (240, 97428),
    (241, 50274), (242, 2981034), (243, 293808), (244, 293808), (245, 137454), (246, 2986794),
    (247, 292188), (248, 282828), (249, 138534), (250, 1049985), (251, 107730), (252, 98370),
    (253, 46305), (254, 47439), (256, 834372), (257, 84864), (258, 73524), (259, 34872),
    (260, 49518), (262, 46872), (264, 3176646), (265, 424674), (266, 280848), (298, 1701),
    (301, 3402), (303, 2646), (308, 75408), (310, 52068), (311, 92229), (315, 40728),
    (316, 7464), (317, 10680), (318, 96198), (320, 7182), (322, 6900), (325, 6900),
    (326, 9072), (327, 8316), (328, 3780), (330, 1134), (332, 756), (338, 540),
    (341, 540), (343, 3780), (345, 3780), (347, 7560), (349, 44729), (350, 149874),
    (351, 6048), (369, 378), (371, 1512), (373, 1512), (375, 6300), (376, 120),
    (378, 120), (382, 378), (384, 7182), (386, 6048), (387, 6048), (388, 6048),
    (394, 945), (397, 3402), (403, 567), (404, 2268), (405, 567), (425, 567),
    (426, 2268), (428, 567), (430, 567), (434, 2268), (435, 567), (446, 1701),
    (449, 1512), (450, 1512), (451, 756), (452, 216), (453, 6048), (454, 6804),
    (455, 6804), (456, 6144), (457, 6804), (458, 6048), (459, 6804), (460, 6144),
    (461, 378), (462, 378), (463, 1134), (465, 7560), (466, 7560), (467, 6804),
    (468, 7560), (477, 1140), (478, 1140), (479, 1800), (480, 1044), (481, 918),
    (482, 2052), (483, 1296), (484, 918), (485, 2052), (486, 1296), (487, 1512),
    (488, 1512), (491, 1134), (492, 1134), (494, 1134), (495, 283116), (496, 142125),
    (497, 1134), (499, 140991), (504, 13608), (505, 9072), (506, 4536), (508, 4536),
    (513, 208464), (514, 106500), (515, 4536), (517, 104232), (518, 2268), (522, 331608),
    (523, 175254), (524, 18900), (526, 175254), (527, 18900), (528, 18900), (530, 299748),
    (531, 155454), (532, 11160), (533, 5400), (534, 149874), (535, 5580), (538, 115290),
    (539, 63225), (540, 11160), (541, 5400), (542, 57645), (543, 5580), (546, 84864),
    (547, 46212), (548, 7560), (549, 3780), (550, 42432), (551, 3780), (553, 15120),
    (555, 1122258), (556, 841410), (557, 560562), (558, 279714), (559, 847458), (560, 566610),
    (561, 572658), (563, 456993), (567, 98216), (569, 104453), (570, 100484), (571, 97082),
    (573, 20886), (574, 15405), (575, 36288)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node37_checked : check (⟨[(304, -1)], -1⟩ :: ⟨[(254, 1)], 0⟩ :: ⟨[(224, 1)], 22⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(224, 1)], 23⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(243, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: rows) node37 = true :=
  by decide +kernel

private def node13 : Refutation 314 :=
  .split 304 0 node14 node37

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node13_checked : check (⟨[(254, 1)], 0⟩ :: ⟨[(224, 1)], 22⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(224, 1)], 23⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(243, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: rows) node13 = true :=
  Bool.and_eq_true_iff.mpr ⟨node14_checked, node37_checked⟩

private def node38 : Refutation 314 :=
  (.combination [
    (0, 9964872354), (2, 719593056), (4, 4596808050), (5, 793429524), (8, 5580426672), (9, 1838723220),
    (12, 2153390286), (13, 980048496), (16, 10236600), (19, 225178530), (21, 89706216), (22, 89706216),
    (23, 20473200), (26, 450357060), (27, 79469616), (28, 79469616), (29, 72704160), (30, 664192896),
    (31, 450357060), (32, 89706216), (33, 89706216), (34, 93177360), (37, 470830260), (39, 6765456),
    (40, 6765456), (44, 328576218), (45, 89706216), (46, 89706216), (47, 684666096), (49, 470830260),
    (51, 6765456), (53, 584723280), (56, 264319206), (58, 89706216), (59, 89706216), (62, 93177360),
    (63, 314884746), (65, 6765456), (66, 6765456), (69, 591488736), (71, 253248118), (72, 155945514),
    (74, 135472314), (75, 145708914), (76, 145708914), (79, 135472314), (80, 155945514), (83, 96632232),
    (84, 96632232), (85, 69549882), (86, 49076682), (88, 121780842), (89, 135472314), (91, 155945514),
    (95, 32375220), (96, 32375220), (97, 133806894), (99, 113333694), (100, 777526590), (101, 31540732),
    (104, 124404782), (105, 124404782), (106, 103931582), (110, 21304132), (111, 10236600), (112, 32375220),
    (113, 96632232), (114, 218413074), (115, 2068836906), (116, 1179617262), (121, 44106012), (123, 65525016),
    (126, 19771094), (127, 19771094), (134, 85296110), (136, 19771094), (137, 19771094), (142, 85296110),
    (146, 21419004), (150, 21419004), (151, 21419004), (154, 21419004), (161, 47347272), (168, 44106012),
    (169, 44106012), (173, 44106012), (174, 44106012), (179, 65525016), (181, 65525016), (183, 65525016),
    (185, 65525016), (187, 21419004), (189, 21419004), (192, 21419004), (195, 21419004), (202, 47347272),
    (209, 47347272), (213, 44106012), (214, 44106012), (215, 47347272), (219, 44106012), (220, 44106012),
    (222, 9635731476), (223, 614062650), (224, 635104494), (225, 611692941), (226, 614062650), (227, 22397486139),
    (228, 2133093918), (229, 2133093918), (230, 1066546959), (231, 1218942264), (232, 7354892880), (233, 2758084830),
    (234, 919361610), (236, 23374283670), (237, 1884271638), (238, 1936518870), (240, 1311935298), (241, 23755812894),
    (242, 2621226828), (243, 2457441228), (244, 983042214), (245, 21662457669), (246, 2485517118), (247, 2160412044),
    (248, 846043797), (249, 9987744294), (250, 1351017840), (251, 862884930), (252, 285002592), (253, 427755801),
    (255, 23089286052), (256, 2560777068), (257, 2150428962), (258, 923701686), (259, 574654734), (261, 1311935298),
    (263, 21733956210), (264, 2217302682), (265, 1936518870), (266, 916136100), (281, 651954096), (284, 108659016),
    (294, 48813291), (304, 52499955), (307, 574737648), (310, 635104494), (315, 30224880), (325, 604879614),
    (331, 591488736), (335, 1311935298), (340, 20473200), (342, 84498462), (343, 20473200), (344, 195253164),
    (345, 20473200), (346, 178343424), (348, 21304132), (349, 176537142), (352, 624583572), (356, 62935128),
    (357, 36464634), (358, 131050032), (359, 50866134), (360, 29115648), (361, 88212024), (362, 58270428),
    (367, 624583572), (379, 47347272), (392, 192029274), (396, 6765456), (397, 10236600), (399, 69549882),
    (400, 69549882), (404, 31540732), (405, 72704160), (406, 72704160), (409, 72704160), (411, 72704160),
    (417, 72704160), (422, 20473200), (424, 49076682), (425, 113333694), (427, 28603482), (429, 135472314),
    (431, 75328100), (433, 92860494), (434, 135472314), (438, 11071088), (449, 24334918), (450, 45753922),
    (453, 2915914), (454, 45753922), (457, 63877106), (458, 109631028), (460, 21419004), (461, 85296110),
    (462, 131050032), (465, 88212024), (466, 85296110), (469, 88212024), (470, 85296110), (474, 21419004),
    (477, 88212024), (478, 83702760), (479, 85296110), (480, 88212024), (481, 131050032), (482, 85296110),
    (484, 131050032), (485, 21419004), (487, 88212024), (494, 2133093918), (495, 1066546959), (498, 1066546959),
    (503, 3677446440), (504, 2758084830), (505, 1838723220), (506, 919361610), (507, 919361610), (512, 7746075480),
    (513, 5809556610), (514, 3873037740), (515, 1936518870), (516, 7173739140), (517, 5237220270), (518, 6601402800),
    (520, 8080600716), (521, 3931511628), (522, 2457112614), (523, 982713600), (524, 491356800), (525, 2293327014),
    (526, 818928000), (527, 655142400), (529, 3565385394), (530, 2251017147), (531, 936648900), (532, 468324450),
    (533, 2010410535), (534, 696042288), (535, 455435676), (537, 1741524168), (538, 1163641830), (539, 585759492),
    (540, 292879746), (541, 870762084), (542, 292879746), (545, 2917463916), (546, 1690736640), (547, 464009364),
    (548, 160983774), (549, 1458731958), (550, 232004682), (554, 2249258880), (555, 1228876110), (556, 208493340),
    (557, 104246670), (558, 1124629440), (559, 104246670), (561, 321118086), (566, 1665895474), (568, 880729689),
    (569, 1490603334), (570, 1288818330), (571, 210548096), (572, 228651587), (573, 227403276), (574, 836792154)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node38_checked : check (⟨[(254, -1)], -1⟩ :: ⟨[(224, 1)], 22⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(224, 1)], 23⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(243, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: rows) node38 = true :=
  by decide +kernel

private def node12 : Refutation 314 :=
  .split 254 0 node13 node38

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node12_checked : check (⟨[(224, 1)], 22⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(224, 1)], 23⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(243, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: rows) node12 = true :=
  Bool.and_eq_true_iff.mpr ⟨node13_checked, node38_checked⟩

private def node39 : Refutation 314 :=
  (.combination [
    (0, 4172640), (1, 3759354), (3, 11480760), (4, 3703302), (5, 966432), (6, 966432),
    (7, 16430592), (8, 4592304), (11, 4128744), (12, 504120), (15, 24912), (17, 24912),
    (19, 530328), (20, 555240), (21, 555240), (22, 49824), (24, 49824), (26, 530328),
    (27, 530328), (29, 1475144), (30, 24912), (31, 555240), (32, 555240), (33, 49824),
    (35, 49824), (36, 74736), (38, 530328), (39, 530328), (42, 828936), (44, 530328),
    (45, 530328), (46, 1475144), (48, 24912), (49, 273696), (52, 919904), (57, 530328),
    (58, 530328), (61, 828936), (63, 273696), (66, 273696), (68, 646208), (71, 49824),
    (72, 24912), (74, 24912), (75, 24912), (78, 24912), (79, 49824), (84, 74736),
    (85, 24912), (86, 192952), (90, 24912), (91, 24912), (94, 49824), (97, 118216),
    (99, 339752), (102, 192952), (103, 24912), (104, 74736), (107, 256632), (109, 168040),
    (110, 281544), (111, 256632), (112, 281544), (114, 2296152), (115, 785664), (133, 118760),
    (141, 118760), (149, 118760), (160, 118760), (178, 118760), (180, 118760), (182, 118760),
    (184, 118760), (186, 118760), (188, 118760), (195, 118760), (196, 118760), (199, 118760),
    (201, 118760), (208, 118760), (209, 118760), (214, 118760), (215, 118760), (221, 9245448),
    (222, 1876656), (223, 269128), (224, 2144928), (225, 1876656), (226, 21089496), (227, 2537760),
    (228, 2296152), (229, 785664), (230, 2144928), (231, 18369216), (232, 6888456), (233, 2296152),
    (235, 19595955), (236, 2395518), (237, 2153910), (238, 714543), (239, 159303), (240, 20376936),
    (241, 3250320), (242, 2652432), (243, 429384), (244, 23467776), (245, 4203480), (246, 2652432),
    (247, 250089), (248, 18879189), (249, 3834090), (250, 2208306), (252, 785664), (254, 23467776),
    (255, 4203480), (256, 2652432), (257, 250089), (258, 785664), (260, 563601), (262, 23184600),
    (263, 4632864), (264, 2296152), (280, 2121846), (282, 3358848), (283, 913449), (285, 1506720),
    (288, 251120), (294, 392832), (298, 301864), (310, 222063), (313, 71121), (324, 90968),
    (330, 646208), (339, 74736), (341, 416815), (342, 24912), (343, 444841), (344, 24912),
    (345, 416815), (347, 424672), (348, 785664), (350, 24056), (351, 582263), (355, 151224),
    (358, 1359264), (361, 204207), (364, 204207), (365, 56097), (366, 777001), (387, 555240),
    (390, 48112), (396, 1408232), (397, 1359264), (398, 1384176), (399, 1359264), (402, 49824),
    (408, 779112), (410, 779112), (411, 804024), (416, 779112), (418, 779112), (419, 635984),
    (421, 1135392), (422, 24912), (423, 24912), (425, 1085568), (427, 49824), (429, 1110480),
    (431, 1060656), (435, 1060656), (442, 1060656), (478, 118760), (479, 118760), (480, 118760),
    (481, 118760), (482, 118760), (483, 118760), (484, 118760), (485, 118760), (486, 118760),
    (488, 118760), (493, 4470624), (494, 2960136), (495, 1449648), (496, 724824), (497, 2718528),
    (498, 1208040), (499, 966432), (502, 9184608), (503, 6888456), (504, 4592304), (505, 2296152),
    (506, 2296152), (511, 4328382), (512, 2889015), (513, 1449648), (514, 724824), (515, 2647407),
    (516, 1208040), (517, 966432), (520, 8033424), (521, 5810376), (522, 3587328), (523, 1793664),
    (524, 5212488), (525, 2989440), (526, 2391552), (528, 9109194), (529, 6706851), (530, 4304508),
    (531, 2152254), (532, 5572618), (533, 3170275), (534, 2036042), (536, 8833224), (537, 6624918),
    (538, 4416612), (539, 2208306), (540, 5443975), (541, 3235669), (542, 2054726), (544, 9109194),
    (545, 6706851), (546, 4304508), (547, 2152254), (548, 5572618), (549, 3170275), (550, 2036042),
    (553, 9184608), (554, 6888456), (555, 4592304), (556, 2296152), (557, 5337408), (558, 3041256),
    (559, 1490208), (565, 5294495), (566, 1027896), (567, 3635680), (568, 3950520), (569, 3413617),
    (571, 269984), (573, 269984)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node39_checked : check (⟨[(224, -1)], -23⟩ :: ⟨[(285, 1)], 0⟩ :: ⟨[(224, 1)], 23⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(243, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: rows) node39 = true :=
  by decide +kernel

private def node11 : Refutation 314 :=
  .split 224 22 node12 node39

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node11_checked : check (⟨[(285, 1)], 0⟩ :: ⟨[(224, 1)], 23⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(243, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: rows) node11 = true :=
  Bool.and_eq_true_iff.mpr ⟨node12_checked, node39_checked⟩

private def node40 : Refutation 314 :=
  (.combination [
    (0, 84), (2, 48), (6, 60), (7, 18), (10, 14), (11, 7),
    (28, 6), (45, 6), (51, 6), (67, 6), (98, 6), (113, 14),
    (114, 7), (220, 63), (222, 7), (223, 6), (225, 147), (226, 14),
    (227, 14), (228, 7), (229, 1), (230, 84), (231, 30), (232, 12),
    (239, 147), (240, 14), (241, 14), (242, 7), (243, 147), (244, 14),
    (245, 14), (246, 7), (247, 147), (248, 14), (249, 14), (250, 7),
    (251, 7), (253, 21), (254, 2), (255, 2), (256, 1), (259, 7),
    (261, 147), (262, 14), (263, 14), (264, 7), (271, 6), (273, 1),
    (275, 42), (277, 7), (283, 42), (287, 7), (305, 1), (312, 7),
    (313, 6), (318, 6), (329, 6), (492, 14), (493, 7), (496, 7),
    (501, 42), (502, 30), (503, 18), (504, 6), (505, 12), (519, 14),
    (520, 7), (523, 7), (527, 14), (528, 7), (531, 7), (535, 14),
    (536, 7), (539, 7), (543, 2), (544, 1), (547, 1), (552, 14),
    (553, 7), (556, 7), (564, 6), (566, 7), (567, 6), (568, 7),
    (570, 6), (572, 1)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node40_checked : check (⟨[(285, -1)], -1⟩ :: ⟨[(224, 1)], 23⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(243, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: rows) node40 = true :=
  by decide +kernel

private def node10 : Refutation 314 :=
  .split 285 0 node11 node40

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node10_checked : check (⟨[(224, 1)], 23⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(243, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: rows) node10 = true :=
  Bool.and_eq_true_iff.mpr ⟨node11_checked, node40_checked⟩

private def node41 : Refutation 314 :=
  (.combination [
    (0, 8273308), (1, 23581680), (2, 7157424), (3, 2316336), (4, 2316336), (5, 35376264),
    (6, 9432672), (9, 7738656), (10, 875496), (13, 64464), (14, 64464), (15, 64464),
    (17, 1029656), (18, 1094120), (19, 1094120), (20, 128928), (21, 128928), (22, 128928),
    (24, 1029656), (25, 1029656), (26, 128928), (27, 3230904), (29, 1029656), (30, 1029656),
    (31, 128928), (33, 128928), (36, 965192), (37, 965192), (40, 2317168), (42, 1029656),
    (43, 1029656), (44, 3230904), (45, 128928), (47, 1351976), (50, 2136784), (55, 965192),
    (56, 965192), (59, 2317168), (61, 1287512), (64, 1287512), (66, 913736), (69, 64464),
    (70, 64464), (74, 64464), (75, 257856), (78, 64464), (79, 64464), (82, 64464),
    (83, 64464), (84, 356296), (89, 257856), (90, 64464), (92, 193392), (93, 193392),
    (95, 162904), (97, 913736), (100, 356296), (101, 64464), (102, 64464), (104, 257856),
    (107, 291832), (112, 4263996), (113, 1263372), (117, 150780), (128, 150780), (131, 150780),
    (137, 150780), (138, 150780), (139, 150780), (144, 150780), (153, 150780), (156, 150780),
    (157, 150780), (158, 150780), (159, 150780), (162, 150780), (168, 150780), (173, 301560),
    (176, 150780), (178, 150780), (180, 150780), (182, 150780), (187, 301560), (194, 301560),
    (197, 150780), (199, 150780), (202, 150780), (205, 150780), (212, 301560), (218, 301560),
    (219, 16732884), (220, 3859416), (221, 277680), (222, 4093392), (223, 3537096), (224, 37533408),
    (225, 4843080), (226, 4263996), (227, 1263372), (228, 4093392), (229, 37730688), (230, 14149008),
    (231, 4716336), (233, 32745723), (234, 4387110), (235, 3808026), (236, 1035387), (237, 651463),
    (238, 36628728), (239, 5747760), (240, 4716336), (241, 811032), (242, 41333664), (243, 7738656),
    (244, 4716336), (245, 290616), (246, 35042253), (247, 7082034), (248, 3908934), (250, 1263372),
    (252, 41333664), (253, 7738656), (254, 4716336), (255, 290616), (256, 811032), (258, 935061),
    (260, 42812280), (261, 8614152), (262, 4565556), (274, 1410408), (276, 235068), (278, 7157424),
    (280, 8512224), (281, 2611608), (282, 5671626), (286, 945271), (292, 556296), (296, 218136),
    (299, 152520), (308, 328311), (311, 227985), (322, 185640), (328, 784808), (337, 128928),
    (339, 821976), (341, 935061), (343, 821976), (345, 33976), (346, 1263372), (348, 20760),
    (349, 2170579), (356, 2765556), (359, 584880), (362, 584880), (363, 547185), (364, 594977),
    (385, 383924), (388, 234912), (391, 258948), (393, 258948), (394, 2915244), (395, 2679240),
    (396, 2679240), (397, 2679240), (405, 64464), (406, 2317168), (408, 2317168), (409, 2188240),
    (413, 64464), (414, 2188240), (416, 2188240), (417, 2025336), (419, 2188240), (423, 2059312),
    (427, 2059312), (429, 1994848), (433, 2059312), (434, 128928), (436, 128928), (440, 1994848),
    (441, 193392), (443, 193392), (465, 150780), (467, 150780), (476, 150780), (479, 150780),
    (486, 150780), (491, 9475752), (492, 6475128), (493, 3474504), (494, 1737252), (495, 5896044),
    (496, 2895420), (497, 2316336), (500, 18865344), (501, 14149008), (502, 9432672), (503, 4716336),
    (504, 4716336), (509, 9019782), (510, 6247143), (511, 3474504), (512, 1737252), (513, 5668059),
    (514, 2895420), (515, 2316336), (518, 13999152), (519, 10093848), (520, 6188544), (521, 3094272),
    (522, 9062424), (523, 5157120), (524, 4125696), (526, 17121648), (527, 12695928), (528, 8270208),
    (529, 4135104), (530, 10495584), (531, 6069864), (532, 3869520), (534, 15635736), (535, 11726802),
    (536, 7817868), (537, 3908934), (538, 9488763), (539, 5579829), (540, 3341790), (542, 17121648),
    (543, 12695928), (544, 8270208), (545, 4135104), (546, 10495584), (547, 6069864), (548, 3869520),
    (551, 18262224), (552, 13696668), (553, 9131112), (554, 4565556), (555, 10911444), (556, 6345888),
    (557, 3560664), (563, 11407495), (564, 2184288), (565, 6960508), (566, 8584440), (567, 6632197),
    (569, 622944), (571, 622944)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node41_checked : check (⟨[(224, -1)], -24⟩ :: ⟨[(244, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(243, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: rows) node41 = true :=
  by decide +kernel

private def node9 : Refutation 314 :=
  .split 224 23 node10 node41

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node9_checked : check (⟨[(244, 1)], 0⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(243, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: rows) node9 = true :=
  Bool.and_eq_true_iff.mpr ⟨node10_checked, node41_checked⟩

private def node43 : Refutation 314 :=
  (.combination [
    (0, 328607616), (1, 6135199016), (2, 303208416), (9, 1288432232), (10, 631205136), (14, 3839168),
    (16, 64269452), (18, 70331456), (19, 70331456), (21, 7678336), (23, 196763516), (24, 70331456),
    (25, 70331456), (26, 74170624), (28, 204441852), (29, 66492288), (30, 66492288), (31, 66492288),
    (33, 46624900), (34, 196763516), (41, 77361626), (42, 70331456), (43, 70331456), (45, 54303236),
    (46, 204441852), (48, 70331456), (49, 70331456), (52, 54303236), (53, 134600908), (55, 19867388),
    (56, 19867388), (60, 105338080), (62, 19867388), (63, 19867388), (67, 19867388), (68, 105338080),
    (69, 69840944), (71, 62162608), (72, 62162608), (73, 69840944), (76, 66001776), (77, 66001776),
    (80, 21201240), (81, 13092174), (82, 44800536), (83, 52478872), (85, 43068212), (86, 62162608),
    (88, 69840944), (94, 69840944), (95, 25040408), (96, 69840944), (98, 21201240), (99, 21201240),
    (101, 52478872), (102, 44800536), (103, 23200824), (104, 21201240), (107, 21201240), (111, 23200824),
    (112, 1228830068), (113, 728892404), (116, 13139652), (120, 33007040), (131, 34880604), (137, 19867388),
    (139, 21740952), (143, 6727736), (147, 33007040), (148, 19867388), (151, 19867388), (158, 45790948),
    (160, 13139652), (161, 13139652), (170, 13139652), (171, 13139652), (176, 33007040), (178, 34880604),
    (180, 21740952), (182, 21740952), (184, 33007040), (186, 33007040), (188, 1873564), (189, 19867388),
    (192, 19867388), (194, 1873564), (197, 1873564), (199, 45790948), (203, 13139652), (204, 13139652),
    (206, 45790948), (207, 1873564), (212, 45790948), (216, 13139652), (217, 13139652), (219, 5827020724),
    (220, 606961144), (221, 235238360), (222, 632035268), (223, 587765304), (224, 13528538436), (225, 1288432232),
    (226, 1288432232), (227, 644216116), (228, 721438514), (229, 13939295664), (230, 1077437864), (231, 1189411112),
    (233, 12902715714), (234, 1228830068), (235, 1228830068), (236, 614415034), (237, 768311360), (238, 14317119521),
    (239, 1497955064), (240, 1437933549), (241, 626124156), (242, 9561520812), (243, 1077626592), (244, 873724452),
    (245, 375691584), (246, 8532039384), (247, 985247496), (248, 826661124), (249, 328319940), (250, 335130948),
    (252, 11809149786), (253, 1256433084), (254, 1124680932), (255, 496464390), (256, 768311360), (258, 481531438),
    (260, 13383253296), (261, 1352035952), (262, 1189411112), (263, 567601416), (283, 240469296), (286, 40078216),
    (291, 25074124), (300, 114477370), (301, 210164236), (307, 123995056), (308, 126599976), (314, 120760990),
    (329, 768311360), (337, 7678336), (338, 7678336), (339, 81560856), (341, 50956312), (342, 7678336),
    (343, 65876076), (346, 108416560), (350, 421099752), (353, 51048352), (354, 40268336), (355, 66014080),
    (356, 102577808), (360, 421099752), (361, 26279304), (362, 8898776), (364, 62843032), (371, 1873564),
    (376, 43917384), (389, 104461669), (392, 2505316), (393, 55952908), (394, 113307100), (395, 113307100),
    (396, 109467932), (397, 113307100), (399, 8109066), (402, 66492288), (403, 66492288), (404, 19867388),
    (411, 46624900), (412, 46624900), (415, 46624900), (419, 75902948), (421, 45231266), (422, 62162608),
    (423, 68224612), (424, 52909602), (426, 44800536), (427, 68224612), (430, 62162608), (431, 37122200),
    (433, 68224612), (437, 6062004), (442, 17362072), (443, 8109066), (445, 13139652), (447, 33007040),
    (449, 13139652), (451, 46146692), (455, 33007040), (457, 33007040), (458, 19867388), (459, 66014080),
    (461, 26279304), (463, 33007040), (467, 19867388), (469, 26279304), (471, 33007040), (473, 24405740),
    (475, 20223132), (476, 33007040), (477, 1873564), (478, 67887644), (479, 21740952), (480, 26279304),
    (481, 66014080), (482, 33007040), (483, 28152868), (484, 1873564), (486, 1873564), (491, 1288432232),
    (492, 644216116), (495, 644216116), (500, 4757644448), (501, 3568233336), (502, 2378822224), (503, 1189411112),
    (504, 4448517944), (505, 3259106832), (506, 4139391440), (508, 5057761152), (509, 1228830068), (510, 614415034),
    (513, 614415034), (518, 1989368568), (519, 1177559175), (520, 365749782), (521, 180064545), (522, 1117537660),
    (523, 305728267), (524, 245706752), (526, 1240748304), (527, 742715436), (528, 244682568), (529, 122341284),
    (530, 620374152), (531, 122341284), (534, 1336724856), (535, 838383672), (536, 340042488), (537, 170021244),
    (538, 730753612), (539, 232412428), (540, 124782368), (542, 1388185236), (543, 759968694), (544, 131752152),
    (546, 694092618), (547, 65876076), (551, 1352035952), (552, 730226256), (553, 108416560), (554, 54208280),
    (555, 676017976), (556, 54208280), (558, 216833120), (563, 585724176), (565, 488934040), (566, 684843168),
    (567, 496262814), (568, 186272808), (569, 218074668), (570, 179609476), (571, 311660522)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node43_checked : check (⟨[(285, 1)], 0⟩ :: ⟨[(244, -1)], -1⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(243, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: rows) node43 = true :=
  by decide +kernel

private def node44 : Refutation 314 :=
  (.combination [
    (0, 188685), (1, 77772), (2, 10386), (3, 9630), (4, 9630), (9, 22368),
    (10, 7026), (17, 2079), (18, 1926), (19, 1926), (24, 1926), (25, 1926),
    (26, 1926), (28, 99), (29, 1926), (30, 1926), (31, 1926), (33, 1926),
    (34, 99), (42, 1926), (43, 1926), (45, 1926), (46, 99), (48, 1926),
    (49, 1926), (52, 1926), (53, 99), (69, 252), (71, 153), (72, 252),
    (73, 252), (76, 153), (77, 252), (78, 99), (79, 99), (80, 252),
    (81, 252), (84, 286), (86, 252), (88, 252), (92, 252), (93, 252),
    (95, 286), (98, 252), (99, 252), (100, 286), (104, 252), (107, 538),
    (112, 22332), (113, 6369), (219, 86103), (220, 9018), (221, 3786), (222, 10221),
    (223, 9018), (224, 196092), (225, 22368), (226, 22332), (227, 6369), (228, 9018),
    (229, 185571), (230, 16590), (231, 22332), (233, 116586), (234, 14796), (235, 14760),
    (236, 2583), (238, 192105), (239, 23124), (240, 22332), (241, 6369), (242, 130644),
    (243, 17958), (244, 17166), (245, 3786), (246, 192105), (247, 23124), (248, 22332),
    (249, 6369), (250, 6369), (252, 112599), (253, 15552), (254, 14760), (255, 2583),
    (258, 6369), (260, 192963), (261, 23982), (262, 22332), (263, 5412), (264, 7218),
    (267, 1203), (274, 95778), (276, 15963), (278, 3168), (281, 528), (282, 95778),
    (286, 15963), (303, 2583), (311, 3786), (312, 3786), (329, 6369), (337, 99),
    (340, 99), (345, 286), (346, 957), (349, 2928), (350, 3738), (351, 2928),
    (360, 9066), (366, 1581), (370, 1581), (385, 2583), (394, 6435), (395, 6435),
    (396, 6435), (397, 6435), (402, 1926), (403, 1926), (405, 1827), (411, 1926),
    (412, 1926), (413, 1827), (415, 1926), (417, 1541), (419, 4257), (420, 99),
    (423, 4257), (427, 4158), (429, 2331), (432, 99), (433, 4257), (437, 4257),
    (440, 2331), (444, 2331), (491, 41628), (492, 27246), (493, 12864), (494, 9594),
    (495, 25629), (496, 11247), (497, 9630), (500, 89328), (501, 66996), (502, 44664),
    (503, 22332), (504, 79107), (505, 56775), (506, 68886), (508, 61182), (509, 34056),
    (510, 23460), (511, 12864), (512, 9594), (513, 21843), (514, 11247), (515, 9630),
    (518, 51114), (519, 35151), (520, 19188), (521, 9594), (522, 34359), (523, 18396),
    (524, 17604), (525, 7218), (526, 38730), (527, 25350), (528, 11970), (529, 2376),
    (530, 24558), (531, 11178), (532, 10386), (534, 51114), (535, 35151), (536, 19188),
    (537, 9594), (538, 34359), (539, 18396), (540, 17604), (541, 7218), (542, 43542),
    (543, 31365), (544, 19188), (545, 9594), (546, 30573), (547, 18396), (548, 17604),
    (549, 7218), (551, 56856), (552, 39936), (553, 23016), (554, 11508), (555, 39243),
    (556, 22323), (557, 21630), (558, 12300), (563, 14796), (565, 17041), (566, 10672),
    (567, 17041), (568, 5742), (569, 6945), (570, 5742), (571, 5742)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node44_checked : check (⟨[(285, -1)], -1⟩ :: ⟨[(244, -1)], -1⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(243, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: rows) node44 = true :=
  by decide +kernel

private def node42 : Refutation 314 :=
  .split 285 0 node43 node44

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node42_checked : check (⟨[(244, -1)], -1⟩ :: ⟨[(275, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(243, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: rows) node42 = true :=
  Bool.and_eq_true_iff.mpr ⟨node43_checked, node44_checked⟩

private def node8 : Refutation 314 :=
  .split 244 0 node9 node42

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node8_checked : check (⟨[(275, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(243, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: rows) node8 = true :=
  Bool.and_eq_true_iff.mpr ⟨node9_checked, node42_checked⟩

private def node45 : Refutation 314 :=
  (.combination [
    (0, 78237), (1, 1668), (2, 1668), (3, 1668), (7, 11886), (8, 5109),
    (15, 315), (16, 581), (17, 581), (21, 336), (22, 581), (23, 581),
    (24, 581), (25, 581), (26, 399), (27, 581), (28, 581), (29, 581),
    (31, 581), (32, 399), (40, 581), (41, 581), (42, 581), (43, 581),
    (44, 399), (67, 133), (69, 70), (70, 70), (71, 133), (74, 70),
    (75, 133), (78, 70), (79, 70), (80, 63), (81, 63), (84, 70),
    (86, 133), (90, 70), (91, 70), (92, 63), (94, 63), (96, 70),
    (97, 70), (99, 63), (100, 63), (103, 140), (106, 210), (107, 210),
    (108, 210), (110, 11781), (111, 5109), (217, 50670), (218, 3561), (219, 3291),
    (220, 3561), (221, 3561), (222, 117396), (223, 11886), (224, 11781), (225, 5109),
    (226, 3561), (227, 17352), (228, 2358), (229, 2253), (230, 345), (231, 117396),
    (232, 11886), (233, 11781), (234, 5109), (235, 345), (236, 117171), (237, 12285),
    (238, 11781), (239, 5109), (240, 117171), (241, 12285), (242, 11781), (243, 5109),
    (244, 48060), (245, 5703), (246, 5199), (247, 1818), (248, 5109), (250, 78993),
    (251, 8649), (252, 8145), (253, 3291), (254, 5109), (258, 116772), (259, 11886),
    (260, 11781), (261, 5109), (271, 40032), (274, 6672), (275, 40032), (279, 6672),
    (280, 1827), (281, 1827), (284, 609), (304, 3291), (306, 3291), (312, 1818),
    (313, 1473), (335, 63), (336, 63), (338, 63), (340, 63), (343, 140),
    (348, 954), (349, 954), (362, 954), (364, 208), (366, 208), (368, 208),
    (392, 1743), (393, 1743), (394, 1743), (395, 1743), (400, 581), (401, 581),
    (403, 245), (404, 581), (406, 581), (407, 245), (409, 581), (410, 581),
    (411, 245), (415, 315), (417, 1029), (421, 966), (425, 966), (426, 70),
    (427, 385), (431, 966), (433, 70), (435, 385), (436, 70), (438, 385),
    (442, 175), (489, 15222), (490, 8758), (491, 2294), (492, 1563), (493, 8445),
    (494, 1981), (495, 1668), (498, 5694), (499, 3994), (500, 2294), (501, 1563),
    (502, 3681), (503, 1981), (504, 1668), (507, 15222), (508, 8758), (509, 2294),
    (510, 1563), (511, 8445), (512, 1981), (513, 1668), (516, 16470), (517, 9798),
    (518, 3126), (519, 1563), (520, 9294), (521, 2622), (522, 2118), (523, 51),
    (524, 16470), (525, 9798), (526, 3126), (527, 1563), (528, 9294), (529, 2622),
    (530, 2118), (531, 51), (532, 9888), (533, 6507), (534, 3126), (535, 1563),
    (536, 6003), (537, 2622), (538, 2118), (539, 51), (540, 12834), (541, 7980),
    (542, 3126), (543, 1563), (544, 7476), (545, 2622), (546, 2118), (547, 51),
    (549, 16470), (550, 9798), (551, 3126), (552, 1563), (553, 9693), (554, 3021),
    (555, 2916), (556, 1248), (561, 2013), (563, 7113), (564, 7113), (565, 2004),
    (566, 1638), (567, 1638), (568, 1638), (569, 1638)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node45_checked : check (⟨[(275, -1)], -1⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(243, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: rows) node45 = true :=
  by decide +kernel

private def node7 : Refutation 314 :=
  .split 275 0 node8 node45

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node7_checked : check (⟨[(235, 1)], 0⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(243, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: rows) node7 = true :=
  Bool.and_eq_true_iff.mpr ⟨node8_checked, node45_checked⟩

private def node46 : Refutation 314 :=
  (.combination [
    (0, 132597), (1, 2304), (2, 2304), (6, 15372), (7, 6408), (14, 378),
    (15, 756), (16, 756), (20, 378), (21, 756), (22, 756), (24, 828),
    (25, 450), (26, 756), (27, 756), (30, 828), (31, 450), (33, 378),
    (34, 756), (37, 450), (39, 756), (40, 756), (41, 828), (42, 828),
    (43, 450), (44, 72), (47, 72), (51, 72), (54, 72), (58, 72),
    (61, 72), (66, 72), (70, 72), (74, 72), (79, 72), (80, 72),
    (85, 72), (91, 72), (93, 72), (98, 72), (99, 72), (102, 234),
    (103, 74), (105, 234), (106, 234), (107, 234), (109, 15012), (110, 6642),
    (216, 64962), (217, 4248), (218, 4428), (219, 4248), (220, 4248), (221, 150426),
    (222, 15588), (223, 15012), (224, 6642), (225, 4248), (226, 10944), (227, 2304),
    (228, 1728), (230, 150426), (231, 15588), (232, 15012), (233, 6642), (234, 6642),
    (235, 150426), (236, 15588), (237, 15012), (238, 6642), (239, 150426), (240, 15588),
    (241, 15012), (242, 6642), (243, 57438), (244, 6732), (245, 6156), (246, 2214),
    (247, 6642), (249, 103932), (250, 11160), (251, 10584), (252, 4428), (257, 149988),
    (258, 15150), (259, 15012), (260, 6630), (272, 50220), (273, 8370), (274, 2088),
    (275, 1044), (278, 522), (279, 2088), (280, 1044), (283, 522), (284, 50220),
    (287, 8370), (301, 4428), (305, 4428), (310, 2214), (311, 2214), (322, 639),
    (324, 1017), (334, 72), (335, 72), (337, 72), (339, 72), (342, 160),
    (343, 12), (357, 1206), (361, 1206), (391, 2034), (392, 2034), (393, 2034),
    (394, 2034), (399, 378), (400, 378), (403, 828), (405, 828), (406, 450),
    (408, 828), (409, 828), (410, 450), (413, 828), (414, 524), (416, 1206),
    (420, 1134), (424, 1134), (425, 74), (426, 1134), (430, 1134), (432, 74),
    (434, 306), (435, 74), (437, 306), (441, 72), (488, 20196), (489, 11826),
    (490, 3456), (491, 1728), (492, 11250), (493, 2880), (494, 2304), (497, 6912),
    (498, 5184), (499, 3456), (500, 1728), (501, 4608), (502, 2880), (503, 2304),
    (506, 20196), (507, 11826), (508, 3456), (509, 1728), (510, 11250), (511, 2880),
    (512, 2304), (515, 20196), (516, 11826), (517, 3456), (518, 1728), (519, 11250),
    (520, 2880), (521, 2304), (523, 20196), (524, 11826), (525, 3456), (526, 1728),
    (527, 11250), (528, 2880), (529, 2304), (531, 11340), (532, 7398), (533, 3456),
    (534, 1728), (535, 6822), (536, 2880), (537, 2304), (539, 15768), (540, 9612),
    (541, 3456), (542, 1728), (543, 9036), (544, 2880), (545, 2304), (548, 20268),
    (549, 11886), (550, 3504), (551, 1752), (552, 11760), (553, 3378), (554, 3252),
    (555, 1410), (557, 567), (560, 8946), (562, 8874), (563, 2232), (564, 2232),
    (565, 1908), (566, 1908), (567, 1908), (568, 1908)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node46_checked : check (⟨[(235, -1)], -1⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(243, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: rows) node46 = true :=
  by decide +kernel

private def node6 : Refutation 314 :=
  .split 235 0 node7 node46

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node6_checked : check (⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(243, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: rows) node6 = true :=
  Bool.and_eq_true_iff.mpr ⟨node7_checked, node46_checked⟩

private def node47 : Refutation 314 :=
  (.combination [
    (0, 858), (4, 4), (5, 108), (6, 54), (13, 4), (14, 4),
    (15, 4), (20, 4), (21, 4), (22, 3), (23, 3), (25, 4),
    (26, 4), (27, 3), (32, 1), (33, 1), (35, 3), (38, 4),
    (39, 4), (40, 3), (44, 1), (45, 1), (47, 3), (51, 4),
    (52, 4), (55, 6), (57, 2), (60, 2), (108, 108), (109, 54),
    (215, 486), (216, 36), (217, 30), (218, 36), (219, 36), (220, 1134),
    (221, 108), (222, 108), (223, 54), (224, 36), (225, 189), (226, 18),
    (227, 18), (228, 9), (229, 1134), (230, 108), (231, 108), (232, 54),
    (233, 54), (234, 1134), (235, 108), (236, 108), (237, 54), (238, 819),
    (239, 78), (240, 78), (241, 39), (242, 504), (243, 48), (244, 48),
    (245, 24), (246, 9), (248, 1134), (249, 108), (250, 108), (251, 54),
    (252, 9), (254, 54), (256, 1134), (257, 108), (258, 108), (259, 54),
    (280, 324), (282, 54), (285, 324), (286, 54), (297, 15), (300, 15),
    (303, 30), (309, 30), (327, 6), (329, 6), (352, 9), (356, 9),
    (390, 12), (391, 12), (392, 12), (393, 12), (398, 3), (399, 3),
    (401, 3), (402, 3), (404, 3), (405, 3), (410, 6), (411, 3),
    (412, 3), (413, 6), (415, 8), (419, 8), (423, 8), (425, 5),
    (429, 8), (433, 5), (436, 8), (440, 2), (487, 108), (488, 54),
    (491, 54), (496, 18), (497, 9), (500, 9), (505, 108), (506, 54),
    (509, 54), (514, 108), (515, 54), (518, 54), (522, 78), (523, 39),
    (526, 39), (530, 48), (531, 24), (534, 24), (538, 108), (539, 54),
    (542, 54), (547, 108), (548, 54), (551, 54), (558, 6), (559, 60),
    (561, 9), (562, 9), (563, 54), (564, 12), (565, 12), (566, 12),
    (567, 12)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node47_checked : check (⟨[(255, -1)], -1⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(243, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: rows) node47 = true :=
  by decide +kernel

private def node5 : Refutation 314 :=
  .split 255 0 node6 node47

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node5_checked : check (⟨[(245, 1)], 0⟩ :: ⟨[(243, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: rows) node5 = true :=
  Bool.and_eq_true_iff.mpr ⟨node6_checked, node47_checked⟩

private def node48 : Refutation 314 :=
  (.combination [
    (0, 858), (3, 4), (4, 108), (5, 54), (12, 4), (13, 4),
    (14, 4), (19, 4), (20, 4), (21, 3), (24, 4), (25, 4),
    (26, 3), (28, 3), (31, 1), (32, 1), (34, 3), (37, 4),
    (38, 4), (40, 3), (43, 4), (44, 4), (47, 6), (50, 1),
    (51, 1), (53, 3), (56, 2), (59, 2), (107, 108), (108, 54),
    (214, 486), (215, 36), (216, 30), (217, 36), (218, 36), (219, 1134),
    (220, 108), (221, 108), (222, 54), (223, 36), (224, 1134), (225, 108),
    (226, 108), (227, 54), (228, 1134), (229, 108), (230, 108), (231, 54),
    (232, 54), (233, 1134), (234, 108), (235, 108), (236, 54), (237, 504),
    (238, 48), (239, 48), (240, 24), (241, 504), (242, 48), (243, 48),
    (244, 24), (245, 9), (247, 504), (248, 48), (249, 48), (250, 24),
    (251, 54), (253, 9), (255, 1134), (256, 108), (257, 108), (258, 54),
    (274, 324), (276, 54), (283, 324), (285, 54), (296, 30), (302, 15),
    (303, 15), (309, 30), (323, 6), (325, 6), (351, 9), (359, 9),
    (389, 12), (390, 12), (391, 12), (392, 12), (397, 3), (398, 3),
    (400, 3), (406, 3), (407, 3), (408, 3), (409, 3), (410, 6),
    (411, 3), (412, 6), (414, 8), (418, 8), (422, 8), (424, 5),
    (428, 8), (432, 8), (435, 5), (439, 2), (486, 108), (487, 54),
    (490, 54), (495, 108), (496, 54), (499, 54), (504, 108), (505, 54),
    (508, 54), (513, 108), (514, 54), (517, 54), (521, 48), (522, 24),
    (525, 24), (529, 48), (530, 24), (533, 24), (537, 48), (538, 24),
    (541, 24), (546, 108), (547, 54), (550, 54), (556, 6), (558, 60),
    (560, 9), (561, 54), (562, 9), (563, 12), (564, 12), (565, 12),
    (566, 12)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node48_checked : check (⟨[(245, -1)], -1⟩ :: ⟨[(243, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: rows) node48 = true :=
  by decide +kernel

private def node4 : Refutation 314 :=
  .split 245 0 node5 node48

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node4_checked : check (⟨[(243, 1)], 0⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: rows) node4 = true :=
  Bool.and_eq_true_iff.mpr ⟨node5_checked, node48_checked⟩

private def node49 : Refutation 314 :=
  (.combination [
    (0, 13), (3, 2), (4, 1), (106, 2), (107, 1), (132, 1),
    (150, 1), (156, 1), (167, 1), (202, 1), (213, 9), (215, 1),
    (218, 21), (219, 2), (220, 2), (221, 1), (223, 24), (224, 2),
    (225, 5), (232, 21), (233, 2), (234, 2), (235, 1), (240, 21),
    (241, 2), (242, 2), (243, 1), (250, 1), (254, 21), (255, 2),
    (256, 2), (257, 1), (295, 1), (305, 1), (308, 1), (354, 1),
    (361, 1), (485, 2), (486, 1), (489, 1), (494, 17), (495, 12),
    (496, 7), (497, 2), (498, 15), (499, 10), (501, 11), (502, 9),
    (512, 2), (513, 1), (516, 1), (528, 2), (529, 1), (532, 1),
    (545, 2), (546, 1), (549, 1), (560, 1), (563, 1), (565, 1)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node49_checked : check (⟨[(243, -1)], -1⟩ :: ⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: rows) node49 = true :=
  by decide +kernel

private def node3 : Refutation 314 :=
  .split 243 0 node4 node49

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node3_checked : check (⟨[(233, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: rows) node3 = true :=
  Bool.and_eq_true_iff.mpr ⟨node4_checked, node49_checked⟩

private def node50 : Refutation 314 :=
  (.combination [
    (0, 13), (2, 2), (3, 1), (105, 2), (106, 1), (130, 1),
    (136, 1), (144, 1), (167, 1), (189, 1), (212, 9), (214, 1),
    (217, 24), (218, 2), (219, 5), (231, 21), (232, 2), (233, 2),
    (234, 1), (235, 21), (236, 2), (237, 2), (238, 1), (239, 21),
    (240, 2), (241, 2), (242, 1), (243, 1), (253, 21), (254, 2),
    (255, 2), (256, 1), (297, 1), (304, 1), (307, 1), (349, 1),
    (358, 1), (484, 17), (485, 12), (486, 7), (487, 2), (488, 15),
    (489, 10), (491, 11), (492, 9), (511, 2), (512, 1), (515, 1),
    (519, 2), (520, 1), (523, 1), (527, 2), (528, 1), (531, 1),
    (544, 2), (545, 1), (548, 1), (558, 1), (562, 1), (563, 1)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node50_checked : check (⟨[(233, -1)], -1⟩ :: ⟨[(224, 1)], 24⟩ :: rows) node50 = true :=
  by decide +kernel

private def node2 : Refutation 314 :=
  .split 233 0 node3 node50

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node2_checked : check (⟨[(224, 1)], 24⟩ :: rows) node2 = true :=
  Bool.and_eq_true_iff.mpr ⟨node3_checked, node50_checked⟩

private def node51 : Refutation 314 :=
  (.combination [
    (0, 1160), (1, 1272), (2, 1104), (9, 244), (10, 28), (11, 28),
    (16, 28), (17, 28), (18, 28), (19, 28), (21, 28), (22, 28),
    (23, 28), (25, 28), (34, 28), (35, 28), (36, 28), (37, 28),
    (60, 80), (61, 216), (63, 216), (64, 216), (65, 216), (68, 216),
    (69, 216), (72, 216), (73, 216), (76, 108), (78, 216), (80, 216),
    (84, 216), (85, 216), (87, 108), (90, 216), (91, 216), (92, 108),
    (96, 36), (99, 324), (100, 180), (101, 180), (102, 180), (104, 1272),
    (105, 636), (123, 84), (131, 84), (139, 84), (150, 84), (168, 84),
    (170, 84), (172, 84), (174, 84), (176, 84), (178, 84), (185, 84),
    (186, 84), (189, 84), (191, 84), (198, 84), (199, 84), (204, 84),
    (205, 84), (211, 5724), (212, 1188), (214, 1188), (215, 1188), (216, 13356),
    (217, 1272), (218, 1272), (219, 636), (220, 1188), (221, 13356), (222, 1272),
    (223, 1272), (224, 636), (225, 13356), (226, 1272), (227, 1272), (228, 636),
    (229, 168), (230, 14049), (231, 2028), (232, 1713), (233, 384), (234, 14508),
    (235, 1920), (236, 1524), (237, 456), (238, 14508), (239, 1920), (240, 1524),
    (241, 456), (242, 636), (244, 14508), (245, 1920), (246, 1524), (247, 456),
    (248, 636), (250, 636), (252, 14328), (253, 2244), (254, 1272), (255, 132),
    (266, 672), (268, 112), (269, 1008), (270, 672), (273, 280), (274, 336),
    (275, 336), (278, 112), (326, 36), (329, 36), (331, 96), (333, 96),
    (335, 96), (337, 288), (338, 504), (342, 168), (348, 524), (352, 356),
    (356, 524), (377, 468), (381, 189), (386, 552), (387, 552), (388, 552),
    (389, 552), (394, 28), (395, 28), (397, 28), (398, 28), (400, 28),
    (401, 28), (403, 28), (404, 28), (405, 28), (411, 488), (415, 488),
    (419, 488), (421, 460), (425, 488), (429, 460), (432, 460), (436, 280),
    (468, 84), (469, 84), (470, 84), (471, 84), (472, 84), (473, 84),
    (474, 84), (475, 84), (476, 84), (478, 84), (483, 1272), (484, 636),
    (487, 636), (492, 1272), (493, 636), (496, 636), (501, 1272), (502, 636),
    (505, 636), (510, 4548), (511, 3219), (512, 1890), (513, 945), (514, 2904),
    (515, 1575), (516, 1260), (518, 3360), (519, 2292), (520, 1224), (521, 612),
    (522, 1992), (523, 924), (524, 624), (526, 3360), (527, 2292), (528, 1224),
    (529, 612), (530, 1992), (531, 924), (532, 624), (534, 3360), (535, 2292),
    (536, 1224), (537, 612), (538, 1992), (539, 924), (540, 624), (543, 4296),
    (544, 3156), (545, 2016), (546, 1008), (547, 2688), (548, 1548), (549, 1080),
    (550, 1116), (555, 1184), (557, 1392), (558, 1392), (559, 1392), (560, 168),
    (561, 168), (562, 168), (563, 168)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node51_checked : check (⟨[(224, -1)], -25⟩ :: rows) node51 = true :=
  by decide +kernel

private def certificate : Refutation 314 :=
  .split 224 24 node2 node51

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem checked : check (rows) certificate = true :=
  Bool.and_eq_true_iff.mpr ⟨node2_checked, node51_checked⟩

private theorem no_profile (x : Fin 314 → ℤ) (h : ∀ r ∈ rows, lhs x r ≤ r.rhs) : False :=
  false_of_checked x rows certificate checked h

open D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
open Q9DisconnectedRowCatalogue

def layout : Bool → Finset Q9MonochromaticProfiles.Mask
  | false => {0, 1, 2, 4}
  | true => {7, 11, 13, 14}

private def exposures : List (Bool × Q9MonochromaticProfiles.Mask) := [(false, 0), (false, 1), (false, 2), (false, 4), (true, 11), (true, 13), (true, 14), (true, 7)]

private def columns : Vector Q9ProfileRows.Variable 314 :=
  ⟨profileColumns layout exposures, by decide +kernel⟩

private def specs : List Spec := [
  .chosenSum false true,
  .oppositeSum false true,
  .oppositeSum false false,
  .freeSum false false,
  .edgeSum false 0 true,
  .edgeSum false 1 true,
  .edgeSum false 2 true,
  .edgeSum false 3 true,
  .edgeSum false 3 false,
  .chosenDegree false 0 false,
  .oppositeDegree false 0 true,
  .edgeTarget false 0 0,
  .edgeTarget false 0 1,
  .edgeTarget false 0 2,
  .edgeTarget false 0 3,
  .chosenDegree false 1 false,
  .oppositeDegree false 1 true,
  .edgeTarget false 1 1,
  .edgeTarget false 1 2,
  .edgeTarget false 1 3,
  .chosenDegree false 2 false,
  .oppositeDegree false 2 true,
  .edgeTarget false 2 0,
  .edgeTarget false 2 1,
  .edgeTarget false 2 2,
  .edgeTarget false 2 3,
  .chosenDegree false 3 true,
  .chosenDegree false 3 false,
  .oppositeDegree false 3 true,
  .oppositeDegree false 3 false,
  .edgeSource false 3 2,
  .edgeTarget false 3 2,
  .edgeTarget false 3 3,
  .chosenDegree false 4 false,
  .oppositeDegree false 4 true,
  .edgeTarget false 4 0,
  .edgeTarget false 4 1,
  .edgeTarget false 4 3,
  .chosenDegree false 5 true,
  .chosenDegree false 5 false,
  .oppositeDegree false 5 true,
  .oppositeDegree false 5 false,
  .edgeSource false 5 1,
  .edgeTarget false 5 1,
  .edgeTarget false 5 3,
  .chosenDegree false 6 true,
  .chosenDegree false 6 false,
  .oppositeDegree false 6 true,
  .oppositeDegree false 6 false,
  .edgeSource false 6 0,
  .edgeTarget false 6 0,
  .edgeTarget false 6 3,
  .chosenDegree false 7 true,
  .chosenDegree false 7 false,
  .oppositeDegree false 7 true,
  .oppositeDegree false 7 false,
  .edgeSource false 7 0,
  .edgeSource false 7 1,
  .edgeSource false 7 2,
  .edgeSource false 7 3,
  .chosenDegree false 8 true,
  .oppositeDegree false 8 true,
  .oppositeDegree false 8 false,
  .chosenDegree false 9 true,
  .oppositeDegree false 9 false,
  .edgeTarget false 9 1,
  .edgeTarget false 9 2,
  .chosenDegree false 10 true,
  .oppositeDegree false 10 false,
  .edgeTarget false 10 0,
  .edgeTarget false 10 2,
  .chosenDegree false 11 true,
  .oppositeDegree false 11 false,
  .edgeSource false 11 0,
  .edgeSource false 11 1,
  .edgeSource false 11 2,
  .edgeSource false 11 3,
  .chosenDegree false 12 true,
  .oppositeDegree false 12 true,
  .oppositeDegree false 12 false,
  .edgeTarget false 12 0,
  .edgeTarget false 12 1,
  .edgeSource false 12 3,
  .chosenDegree false 13 true,
  .oppositeDegree false 13 false,
  .edgeSource false 13 0,
  .edgeSource false 13 1,
  .edgeSource false 13 2,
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
  .edgeTarget false 15 3,
  .chosenSum true true,
  .oppositeSum true true,
  .freeSum true true,
  .edgeSum true 0 true,
  .edgeSum true 0 false,
  .edgeSum true 1 true,
  .edgeSum true 1 false,
  .edgeSum true 2 true,
  .edgeSum true 2 false,
  .edgeSum true 3 true,
  .chosenDegree true 0 true,
  .chosenDegree true 0 false,
  .oppositeDegree true 0 true,
  .oppositeDegree true 0 false,
  .edgeSource true 0 0,
  .edgeTarget true 0 0,
  .edgeTarget true 0 1,
  .edgeSource true 0 2,
  .edgeTarget true 0 2,
  .edgeSource true 0 3,
  .chosenDegree true 1 true,
  .chosenDegree true 1 false,
  .oppositeDegree true 1 true,
  .oppositeDegree true 1 false,
  .edgeTarget true 1 0,
  .edgeSource true 1 1,
  .edgeSource true 1 2,
  .edgeSource true 1 3,
  .chosenDegree true 2 true,
  .oppositeDegree true 2 true,
  .oppositeDegree true 2 false,
  .edgeSource true 2 0,
  .edgeSource true 2 1,
  .edgeTarget true 2 1,
  .edgeSource true 2 2,
  .edgeSource true 2 3,
  .chosenDegree true 3 true,
  .chosenDegree true 3 false,
  .oppositeDegree true 3 true,
  .oppositeDegree true 3 false,
  .edgeTarget true 3 0,
  .edgeTarget true 3 1,
  .chosenDegree true 4 true,
  .oppositeDegree true 4 false,
  .edgeSource true 4 0,
  .edgeSource true 4 1,
  .edgeSource true 4 3,
  .chosenDegree true 5 true,
  .chosenDegree true 5 false,
  .oppositeDegree true 5 true,
  .oppositeDegree true 5 false,
  .edgeTarget true 5 0,
  .edgeTarget true 5 2,
  .chosenDegree true 6 false,
  .oppositeDegree true 6 true,
  .oppositeDegree true 6 false,
  .edgeTarget true 6 1,
  .edgeTarget true 6 2,
  .chosenDegree true 7 false,
  .oppositeDegree true 7 true,
  .edgeTarget true 7 0,
  .edgeTarget true 7 1,
  .edgeTarget true 7 2,
  .edgeTarget true 7 3,
  .chosenDegree true 8 true,
  .chosenDegree true 8 false,
  .oppositeDegree true 8 false,
  .edgeTarget true 8 3,
  .chosenDegree true 9 true,
  .oppositeDegree true 9 true,
  .oppositeDegree true 9 false,
  .edgeTarget true 9 0,
  .chosenDegree true 10 true,
  .oppositeDegree true 10 true,
  .oppositeDegree true 10 false,
  .edgeSource true 10 1,
  .edgeTarget true 10 1,
  .chosenDegree true 11 true,
  .chosenDegree true 11 false,
  .oppositeDegree true 11 true,
  .oppositeDegree true 11 false,
  .edgeTarget true 11 0,
  .edgeTarget true 11 1,
  .edgeTarget true 11 2,
  .edgeTarget true 11 3,
  .chosenDegree true 12 true,
  .oppositeDegree true 12 true,
  .oppositeDegree true 12 false,
  .edgeTarget true 12 2,
  .edgeSource true 12 3,
  .chosenDegree true 13 true,
  .chosenDegree true 13 false,
  .oppositeDegree true 13 true,
  .oppositeDegree true 13 false,
  .edgeTarget true 13 0,
  .edgeTarget true 13 2,
  .edgeTarget true 13 3,
  .chosenDegree true 14 true,
  .chosenDegree true 14 false,
  .oppositeDegree true 14 true,
  .edgeTarget true 14 1,
  .edgeTarget true 14 2,
  .edgeTarget true 14 3,
  .chosenDegree true 15 true,
  .chosenDegree true 15 false,
  .oppositeDegree true 15 true,
  .edgeSource true 15 1,
  .directionSum true,
  .totalCap 0,
  .exposedJoint false 0,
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
  .exposedJoint true 13,
  .totalCap 14,
  .exposedJoint true 14,
  .mixedOneHot 15 false,
  .mixedChosen false 15 false,
  .mixedChosen true 15 false,
  .mixedOpposite 15,
  .exposureLink false 1 3,
  .exposureLink false 1 1,
  .exposureLink false 1 2,
  .exposureCap false 1,
  .exposureLink false 2 3,
  .exposureCap false 2,
  .exposureLink false 4 0,
  .exposureLink false 4 1,
  .exposureCap false 4,
  .exposureLink true 11 1,
  .exposureLink true 11 0,
  .exposureLink true 11 3,
  .exposureCap true 11,
  .exposureLink true 13 2,
  .exposureLink true 13 0,
  .exposureLink true 13 3,
  .exposureLink true 13 1,
  .exposureCap true 13,
  .exposureLink true 14 2,
  .exposureLink true 14 1,
  .exposureLink true 14 3,
  .exposureLink true 14 0,
  .exposureCap true 14,
  .exposureLink true 7 2,
  .exposureLink true 7 1,
  .exposureLink true 7 0,
  .exposureCap true 7,
  .midpointBank 1 11 3 1 3,
  .midpointBank 1 13 5 2 3,
  .midpointBank 2 7 6 2 0,
  .midpointBank 2 11 3 0 3,
  .midpointBank 2 14 6 2 3,
  .midpointBank 4 7 5 0 1,
  .midpointBank 4 7 6 1 0,
  .midpointBank 4 13 12 3 0,
  .midpointBank 4 13 5 0 3,
  .midpointBank 4 14 6 1 3,
  .midpointJoint 1 11 9 3 1,
  .midpointJoint 1 11 3 1 3,
  .midpointJoint 1 13 9 3 2,
  .midpointJoint 1 13 5 2 3,
  .midpointJoint 1 7 3 1 2,
  .midpointJoint 1 7 5 2 1,
  .midpointJoint 2 11 10 3 0,
  .midpointJoint 2 14 10 3 2,
  .midpointJoint 2 14 6 2 3,
  .midpointJoint 2 7 3 0 2,
  .midpointJoint 2 7 6 2 0,
  .midpointJoint 4 13 12 3 0,
  .midpointJoint 4 13 5 0 3,
  .midpointJoint 4 14 12 3 1,
  .midpointJoint 4 7 5 0 1,
  .crossOpposite false 1 1,
  .crossOpposite false 1 2,
  .crossOpposite false 1 3,
  .crossOpposite false 2 0,
  .crossOpposite false 2 2,
  .crossOpposite false 2 3,
  .crossOpposite false 4 0,
  .crossOpposite false 4 1,
  .crossOpposite false 4 3,
  .mixedFree false 3,
  .receiver false 3,
  .mixedFiveOpposite false 3,
  .mixedFree false 5,
  .receiver false 5,
  .mixedFiveOpposite false 5,
  .mixedFree false 6,
  .receiver false 6,
  .mixedFiveOpposite false 6,
  .mixedFree false 8,
  .receiver false 8,
  .mixedFiveFree false 8,
  .mixedFiveOpposite false 8,
  .mixedFree false 9,
  .receiver false 9,
  .mixedFree false 10,
  .receiver false 10,
  .mixedFree false 12,
  .receiver false 12,
  .mixedFiveOpposite false 12,
  .mixedFree false 15,
  .receiver false 15,
  .oppositeZero false 0,
  .exposedForeign false 0 3,
  .crossOpposite true 7 0,
  .crossOpposite true 7 1,
  .crossOpposite true 7 2,
  .edgeOverlap true 7 3,
  .crossOpposite true 11 0,
  .crossOpposite true 11 1,
  .edgeOverlap true 11 2,
  .crossOpposite true 11 3,
  .crossOpposite true 13 0,
  .edgeOverlap true 13 1,
  .crossOpposite true 13 2,
  .crossOpposite true 13 3,
  .edgeOverlap true 14 0,
  .crossOpposite true 14 1,
  .crossOpposite true 14 2,
  .crossOpposite true 14 3,
  .mixedFree true 3,
  .receiver true 3,
  .mixedFree true 5,
  .receiver true 5,
  .mixedFree true 6,
  .receiver true 6,
  .mixedFree true 8,
  .mixedFree true 9,
  .mixedFiveOpposite true 9,
  .mixedFree true 10,
  .mixedFiveOpposite true 10,
  .mixedFree true 12,
  .mixedFiveOpposite true 12,
  .mixedFree true 15,
  .mixedFiveOpposite true 15,
  .exposedFree true 11 0,
  .exposedForeign true 11 0,
  .exposedFree true 13 0,
  .exposedFree true 14 0,
  .exposedFree true 7 0,
  .exposedForeign true 7 0,
  .chosenLowerMixed false 5,
  .chosenLowerMixed false 6,
  .nonneg (.chosen true 2),
  .chosenLowerMixed true 8,
  .nonneg (.opposite false 7),
  .nonneg (.opposite false 11),
  .nonneg (.opposite false 13),
  .nonneg (.opposite false 14),
  .nonneg (.opposite true 0),
  .nonneg (.opposite true 1),
  .nonneg (.opposite true 2),
  .nonneg (.opposite true 4),
  .nonneg (.free false 7),
  .nonneg (.free false 11),
  .nonneg (.free false 13),
  .nonneg (.free false 14),
  .nonneg (.edge false 3 0),
  .nonneg (.edge false 3 1),
  .nonneg (.edge false 3 2),
  .nonneg (.edge false 3 3),
  .nonneg (.edge false 5 0),
  .nonneg (.edge false 5 1),
  .nonneg (.edge false 5 2),
  .nonneg (.edge false 5 3),
  .nonneg (.edge false 6 0),
  .nonneg (.edge false 6 1),
  .nonneg (.edge false 6 2),
  .nonneg (.edge false 6 3),
  .nonneg (.edge false 7 0),
  .nonneg (.edge false 7 1),
  .nonneg (.edge false 7 2),
  .nonneg (.edge false 7 3),
  .nonneg (.edge false 8 1),
  .nonneg (.edge false 8 3),
  .nonneg (.edge false 9 0),
  .nonneg (.edge false 9 1),
  .nonneg (.edge false 9 2),
  .nonneg (.edge false 9 3),
  .nonneg (.edge false 10 0),
  .nonneg (.edge false 10 1),
  .nonneg (.edge false 10 2),
  .nonneg (.edge false 10 3),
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
  .nonneg (.edge false 14 3),
  .nonneg (.edge false 15 0),
  .nonneg (.edge false 15 1),
  .nonneg (.edge false 15 2),
  .nonneg (.edge false 15 3),
  .nonneg (.edge true 0 0),
  .nonneg (.edge true 0 1),
  .nonneg (.edge true 0 2),
  .nonneg (.edge true 0 3),
  .nonneg (.edge true 1 0),
  .nonneg (.edge true 1 1),
  .nonneg (.edge true 1 2),
  .nonneg (.edge true 1 3),
  .nonneg (.edge true 2 0),
  .nonneg (.edge true 2 1),
  .nonneg (.edge true 2 2),
  .nonneg (.edge true 2 3),
  .nonneg (.edge true 3 0),
  .nonneg (.edge true 3 1),
  .nonneg (.edge true 3 2),
  .nonneg (.edge true 3 3),
  .nonneg (.edge true 4 0),
  .nonneg (.edge true 4 1),
  .nonneg (.edge true 4 2),
  .nonneg (.edge true 4 3),
  .nonneg (.edge true 5 0),
  .nonneg (.edge true 5 1),
  .nonneg (.edge true 5 2),
  .nonneg (.edge true 5 3),
  .nonneg (.edge true 6 0),
  .nonneg (.edge true 6 1),
  .nonneg (.edge true 6 2),
  .nonneg (.edge true 6 3),
  .nonneg (.edge true 8 0),
  .nonneg (.edge true 8 1),
  .nonneg (.edge true 8 2),
  .nonneg (.edge true 8 3),
  .nonneg (.edge true 9 1),
  .nonneg (.edge true 9 2),
  .nonneg (.edge true 9 3),
  .nonneg (.edge true 10 0),
  .nonneg (.edge true 10 2),
  .nonneg (.edge true 10 3),
  .nonneg (.edge true 12 0),
  .nonneg (.edge true 12 1),
  .nonneg (.edge true 12 2),
  .nonneg (.edge true 12 3),
  .nonneg (.edge true 15 0),
  .nonneg (.edge true 15 1),
  .nonneg (.edge true 15 2),
  .nonneg (.edge true 15 3),
  .nonneg (.mix 3 1 1),
  .nonneg (.mix 3 1 2),
  .nonneg (.mix 3 1 3),
  .nonneg (.mix 3 1 4),
  .nonneg (.mix 3 2 1),
  .nonneg (.mix 3 2 2),
  .nonneg (.mix 3 3 1),
  .nonneg (.mix 3 4 1),
  .nonneg (.mix 3 5 1),
  .nonneg (.mix 5 1 1),
  .nonneg (.mix 5 1 2),
  .nonneg (.mix 5 1 3),
  .nonneg (.mix 5 1 4),
  .nonneg (.mix 5 2 1),
  .nonneg (.mix 5 2 2),
  .nonneg (.mix 5 3 1),
  .nonneg (.mix 5 4 1),
  .nonneg (.mix 5 5 1),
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
  .nonneg (.mix 9 4 1),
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
  .nonneg (.mix 12 5 1),
  .nonneg (.mix 15 1 1),
  .nonneg (.mix 15 1 2),
  .nonneg (.mix 15 1 3),
  .nonneg (.mix 15 1 4),
  .nonneg (.mix 15 2 1),
  .nonneg (.mix 15 2 2),
  .nonneg (.mix 15 3 1),
  .nonneg (.mix 15 4 1),
  .nonneg (.mix 15 5 1),
  .chosenUpperMixed false 3,
  .chosenUpperMixed false 5,
  .chosenUpperMixed false 6,
  .chosenZero false 7,
  .chosenUpperMixed false 8,
  .chosenZero false 11,
  .chosenZero false 13,
  .chosenZero false 14,
  .chosenZero true 0,
  .chosenZero true 1,
  .chosenZero true 2,
  .chosenZero true 4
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

end Q9DisconnectedEightReplay33
