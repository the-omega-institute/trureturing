/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9DisconnectedEightReplay40
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact integer refutation for a disconnected eight-pure representative. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9IntegerProfileReplay
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9DisconnectedRowCatalogue

-- Generated from disconnected-exact.jsonl line 40 by generate.py.
-- Pure false masks [0, 1, 2, 4] and pure true masks [7, 11, 13, 15].
-- Row comments name the source and its explicit colour, mask and axis arguments.
-- Lean checks the annotations against the exact sparse rows and layout.

/-! Verified row and integer certificates for a transverse orbit representative. -/

set_option autoImplicit false

namespace Q9DisconnectedEightReplay40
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
  -- 4 matrix[4] upper · Q9ProfileRows.edge_sum(false, 1) [equality, left ≤ right]
  ⟨[(97, 1), (101, 1), (105, 1), (109, 1), (113, 1), (117, 1), (121, 1), (125, 1), (129, 1), (133, 1), (137, 1), (141, 1), (145, 1), (149, 1), (153, 1), (157, 1), (224, -1)], 0⟩,
  -- 5 matrix[5] upper · Q9ProfileRows.edge_sum(false, 2) [equality, left ≤ right]
  ⟨[(98, 1), (102, 1), (106, 1), (110, 1), (114, 1), (118, 1), (122, 1), (126, 1), (130, 1), (134, 1), (138, 1), (142, 1), (146, 1), (150, 1), (154, 1), (158, 1), (224, -1)], 0⟩,
  -- 6 matrix[6] lower · Q9ProfileRows.edge_sum(false, 3) [equality, right ≤ left]
  ⟨[(99, -1), (103, -1), (107, -1), (111, -1), (115, -1), (119, -1), (123, -1), (127, -1), (131, -1), (135, -1), (139, -1), (143, -1), (147, -1), (151, -1), (155, -1), (159, -1), (224, 1)], 0⟩,
  -- 7 matrix[6] upper · Q9ProfileRows.edge_sum(false, 3) [equality, left ≤ right]
  ⟨[(99, 1), (103, 1), (107, 1), (111, 1), (115, 1), (119, 1), (123, 1), (127, 1), (131, 1), (135, 1), (139, 1), (143, 1), (147, 1), (151, 1), (155, 1), (159, 1), (224, -1)], 0⟩,
  -- 8 matrix[7] upper · Q9ProfileRows.chosen_degree(false, 0) [equality, left ≤ right]
  ⟨[(0, 3), (64, -1), (96, -1), (97, -1), (98, -1), (99, -1)], 0⟩,
  -- 9 matrix[8] lower · Q9ProfileRows.opposite_degree(false, 0) [equality, right ≤ left]
  ⟨[(32, -3), (64, 1), (100, 1), (105, 1), (114, 1), (131, 1)], 0⟩,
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
  -- 15 matrix[32] upper · Q9ProfileRows.edge_target(false, 1, 1)
  ⟨[(35, -1), (101, 1)], 0⟩,
  -- 16 matrix[36] upper · Q9ProfileRows.edge_target(false, 1, 2)
  ⟨[(37, -1), (102, 1)], 0⟩,
  -- 17 matrix[40] upper · Q9ProfileRows.edge_target(false, 1, 3)
  ⟨[(41, -1), (103, 1)], 0⟩,
  -- 18 matrix[43] lower · Q9ProfileRows.chosen_degree(false, 2) [equality, right ≤ left]
  ⟨[(2, -3), (66, 1), (104, 1), (105, 1), (106, 1), (107, 1)], 0⟩,
  -- 19 matrix[43] upper · Q9ProfileRows.chosen_degree(false, 2) [equality, left ≤ right]
  ⟨[(2, 3), (66, -1), (104, -1), (105, -1), (106, -1), (107, -1)], 0⟩,
  -- 20 matrix[44] lower · Q9ProfileRows.opposite_degree(false, 2) [equality, right ≤ left]
  ⟨[(34, -3), (66, 1), (97, 1), (108, 1), (122, 1), (139, 1)], 0⟩,
  -- 21 matrix[44] upper · Q9ProfileRows.opposite_degree(false, 2) [equality, left ≤ right]
  ⟨[(34, 3), (66, -1), (97, -1), (108, -1), (122, -1), (139, -1)], 0⟩,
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
  -- 36 matrix[82] upper · Q9ProfileRows.edge_target(false, 4, 0)
  ⟨[(37, -1), (112, 1)], 0⟩,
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
  -- 43 matrix[103] upper · Q9ProfileRows.edge_source(false, 5, 1)
  ⟨[(5, -1), (117, 1)], 0⟩,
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
  -- 50 matrix[118] upper · Q9ProfileRows.edge_target(false, 6, 0)
  ⟨[(39, -1), (120, 1)], 0⟩,
  -- 51 matrix[130] upper · Q9ProfileRows.edge_target(false, 6, 3)
  ⟨[(46, -1), (123, 1)], 0⟩,
  -- 52 matrix[133] lower · Q9ProfileRows.chosen_degree(false, 7) [equality, right ≤ left]
  ⟨[(7, -3), (71, 1), (124, 1), (125, 1), (126, 1), (127, 1)], 0⟩,
  -- 53 matrix[134] lower · Q9ProfileRows.opposite_degree(false, 7) [equality, right ≤ left]
  ⟨[(39, -3), (71, 1), (110, 1), (117, 1), (120, 1), (159, 1)], 0⟩,
  -- 54 matrix[134] upper · Q9ProfileRows.opposite_degree(false, 7) [equality, left ≤ right]
  ⟨[(39, 3), (71, -1), (110, -1), (117, -1), (120, -1), (159, -1)], 0⟩,
  -- 55 matrix[135] upper · Q9ProfileRows.edge_source(false, 7, 0)
  ⟨[(7, -1), (124, 1)], 0⟩,
  -- 56 matrix[139] upper · Q9ProfileRows.edge_source(false, 7, 1)
  ⟨[(7, -1), (125, 1)], 0⟩,
  -- 57 matrix[143] upper · Q9ProfileRows.edge_source(false, 7, 2)
  ⟨[(7, -1), (126, 1)], 0⟩,
  -- 58 matrix[148] upper · Q9ProfileRows.edge_target(false, 7, 3)
  ⟨[(47, -1), (127, 1)], 0⟩,
  -- 59 matrix[151] lower · Q9ProfileRows.chosen_degree(false, 8) [equality, right ≤ left]
  ⟨[(8, -3), (72, 1), (128, 1), (129, 1), (130, 1), (131, 1)], 0⟩,
  -- 60 matrix[152] upper · Q9ProfileRows.opposite_degree(false, 8) [equality, left ≤ right]
  ⟨[(40, 3), (72, -1), (99, -1), (132, -1), (137, -1), (146, -1)], 0⟩,
  -- 61 matrix[169] lower · Q9ProfileRows.chosen_degree(false, 9) [equality, right ≤ left]
  ⟨[(9, -3), (73, 1), (132, 1), (133, 1), (134, 1), (135, 1)], 0⟩,
  -- 62 matrix[170] upper · Q9ProfileRows.opposite_degree(false, 9) [equality, left ≤ right]
  ⟨[(41, 3), (73, -1), (103, -1), (128, -1), (141, -1), (150, -1)], 0⟩,
  -- 63 matrix[171] upper · Q9ProfileRows.edge_source(false, 9, 0)
  ⟨[(9, -1), (132, 1)], 0⟩,
  -- 64 matrix[187] lower · Q9ProfileRows.chosen_degree(false, 10) [equality, right ≤ left]
  ⟨[(10, -3), (74, 1), (136, 1), (137, 1), (138, 1), (139, 1)], 0⟩,
  -- 65 matrix[188] upper · Q9ProfileRows.opposite_degree(false, 10) [equality, left ≤ right]
  ⟨[(42, 3), (74, -1), (107, -1), (129, -1), (140, -1), (154, -1)], 0⟩,
  -- 66 matrix[205] lower · Q9ProfileRows.chosen_degree(false, 11) [equality, right ≤ left]
  ⟨[(11, -3), (75, 1), (140, 1), (141, 1), (142, 1), (143, 1)], 0⟩,
  -- 67 matrix[206] upper · Q9ProfileRows.opposite_degree(false, 11) [equality, left ≤ right]
  ⟨[(43, 3), (75, -1), (111, -1), (133, -1), (136, -1), (158, -1)], 0⟩,
  -- 68 matrix[207] upper · Q9ProfileRows.edge_source(false, 11, 0)
  ⟨[(11, -1), (140, 1)], 0⟩,
  -- 69 matrix[211] upper · Q9ProfileRows.edge_source(false, 11, 1)
  ⟨[(11, -1), (141, 1)], 0⟩,
  -- 70 matrix[219] upper · Q9ProfileRows.edge_source(false, 11, 3)
  ⟨[(11, -1), (143, 1)], 0⟩,
  -- 71 matrix[223] lower · Q9ProfileRows.chosen_degree(false, 12) [equality, right ≤ left]
  ⟨[(12, -3), (76, 1), (144, 1), (145, 1), (146, 1), (147, 1)], 0⟩,
  -- 72 matrix[224] upper · Q9ProfileRows.opposite_degree(false, 12) [equality, left ≤ right]
  ⟨[(44, 3), (76, -1), (115, -1), (130, -1), (148, -1), (153, -1)], 0⟩,
  -- 73 matrix[241] lower · Q9ProfileRows.chosen_degree(false, 13) [equality, right ≤ left]
  ⟨[(13, -3), (77, 1), (148, 1), (149, 1), (150, 1), (151, 1)], 0⟩,
  -- 74 matrix[242] upper · Q9ProfileRows.opposite_degree(false, 13) [equality, left ≤ right]
  ⟨[(45, 3), (77, -1), (119, -1), (134, -1), (144, -1), (157, -1)], 0⟩,
  -- 75 matrix[243] upper · Q9ProfileRows.edge_source(false, 13, 0)
  ⟨[(13, -1), (148, 1)], 0⟩,
  -- 76 matrix[251] upper · Q9ProfileRows.edge_source(false, 13, 2)
  ⟨[(13, -1), (150, 1)], 0⟩,
  -- 77 matrix[255] upper · Q9ProfileRows.edge_source(false, 13, 3)
  ⟨[(13, -1), (151, 1)], 0⟩,
  -- 78 matrix[259] lower · Q9ProfileRows.chosen_degree(false, 14) [equality, right ≤ left]
  ⟨[(14, -3), (78, 1), (152, 1), (153, 1), (154, 1), (155, 1)], 0⟩,
  -- 79 matrix[260] upper · Q9ProfileRows.opposite_degree(false, 14) [equality, left ≤ right]
  ⟨[(46, 3), (78, -1), (123, -1), (138, -1), (145, -1), (156, -1)], 0⟩,
  -- 80 matrix[277] lower · Q9ProfileRows.chosen_degree(false, 15) [equality, right ≤ left]
  ⟨[(15, -3), (79, 1), (156, 1), (157, 1), (158, 1), (159, 1)], 0⟩,
  -- 81 matrix[278] lower · Q9ProfileRows.opposite_degree(false, 15) [equality, right ≤ left]
  ⟨[(47, -3), (79, 1), (127, 1), (142, 1), (149, 1), (152, 1)], 0⟩,
  -- 82 matrix[278] upper · Q9ProfileRows.opposite_degree(false, 15) [equality, left ≤ right]
  ⟨[(47, 3), (79, -1), (127, -1), (142, -1), (149, -1), (152, -1)], 0⟩,
  -- 83 matrix[279] upper · Q9ProfileRows.edge_source(false, 15, 0)
  ⟨[(15, -1), (156, 1)], 0⟩,
  -- 84 matrix[291] upper · Q9ProfileRows.edge_source(false, 15, 3)
  ⟨[(15, -1), (159, 1)], 0⟩,
  -- 85 matrix[292] upper · Q9ProfileRows.edge_target(false, 15, 3)
  ⟨[(39, -1), (159, 1)], 0⟩,
  -- 86 matrix[295] lower · Q9ProfileRows.chosen_sum(true) [equality, right ≤ left]
  ⟨[(16, -1), (17, -1), (18, -1), (19, -1), (20, -1), (21, -1), (22, -1), (23, -1), (24, -1), (25, -1), (26, -1), (27, -1), (28, -1), (29, -1), (30, -1), (31, -1), (225, 3)], 0⟩,
  -- 87 matrix[296] lower · Q9ProfileRows.opposite_sum(true) [equality, right ≤ left]
  ⟨[(48, -1), (49, -1), (50, -1), (51, -1), (52, -1), (53, -1), (54, -1), (55, -1), (56, -1), (57, -1), (58, -1), (59, -1), (60, -1), (61, -1), (62, -1), (63, -1), (225, 3)], 0⟩,
  -- 88 matrix[297] lower · Q9ProfileRows.free_sum(true) [equality, right ≤ left]
  ⟨[(80, -1), (81, -1), (82, -1), (83, -1), (84, -1), (85, -1), (86, -1), (87, -1), (88, -1), (89, -1), (90, -1), (91, -1), (92, -1), (93, -1), (94, -1), (95, -1), (225, 5)], 0⟩,
  -- 89 matrix[298] lower · Q9ProfileRows.edge_sum(true, 0) [equality, right ≤ left]
  ⟨[(160, -1), (164, -1), (168, -1), (172, -1), (176, -1), (180, -1), (184, -1), (188, -1), (192, -1), (196, -1), (200, -1), (204, -1), (208, -1), (212, -1), (216, -1), (220, -1), (225, 1)], 0⟩,
  -- 90 matrix[298] upper · Q9ProfileRows.edge_sum(true, 0) [equality, left ≤ right]
  ⟨[(160, 1), (164, 1), (168, 1), (172, 1), (176, 1), (180, 1), (184, 1), (188, 1), (192, 1), (196, 1), (200, 1), (204, 1), (208, 1), (212, 1), (216, 1), (220, 1), (225, -1)], 0⟩,
  -- 91 matrix[300] upper · Q9ProfileRows.edge_sum(true, 2) [equality, left ≤ right]
  ⟨[(162, 1), (166, 1), (170, 1), (174, 1), (178, 1), (182, 1), (186, 1), (190, 1), (194, 1), (198, 1), (202, 1), (206, 1), (210, 1), (214, 1), (218, 1), (222, 1), (225, -1)], 0⟩,
  -- 92 matrix[301] lower · Q9ProfileRows.edge_sum(true, 3) [equality, right ≤ left]
  ⟨[(163, -1), (167, -1), (171, -1), (175, -1), (179, -1), (183, -1), (187, -1), (191, -1), (195, -1), (199, -1), (203, -1), (207, -1), (211, -1), (215, -1), (219, -1), (223, -1), (225, 1)], 0⟩,
  -- 93 matrix[301] upper · Q9ProfileRows.edge_sum(true, 3) [equality, left ≤ right]
  ⟨[(163, 1), (167, 1), (171, 1), (175, 1), (179, 1), (183, 1), (187, 1), (191, 1), (195, 1), (199, 1), (203, 1), (207, 1), (211, 1), (215, 1), (219, 1), (223, 1), (225, -1)], 0⟩,
  -- 94 matrix[302] lower · Q9ProfileRows.chosen_degree(true, 0) [equality, right ≤ left]
  ⟨[(16, -3), (80, 1), (160, 1), (161, 1), (162, 1), (163, 1)], 0⟩,
  -- 95 matrix[303] upper · Q9ProfileRows.opposite_degree(true, 0) [equality, left ≤ right]
  ⟨[(48, 3), (80, -1), (164, -1), (169, -1), (178, -1), (195, -1)], 0⟩,
  -- 96 matrix[304] upper · Q9ProfileRows.edge_source(true, 0, 0)
  ⟨[(16, -1), (160, 1)], 0⟩,
  -- 97 matrix[305] upper · Q9ProfileRows.edge_target(true, 0, 0)
  ⟨[(49, -1), (160, 1)], 0⟩,
  -- 98 matrix[308] upper · Q9ProfileRows.edge_source(true, 0, 1)
  ⟨[(16, -1), (161, 1)], 0⟩,
  -- 99 matrix[312] upper · Q9ProfileRows.edge_source(true, 0, 2)
  ⟨[(16, -1), (162, 1)], 0⟩,
  -- 100 matrix[316] upper · Q9ProfileRows.edge_source(true, 0, 3)
  ⟨[(16, -1), (163, 1)], 0⟩,
  -- 101 matrix[320] lower · Q9ProfileRows.chosen_degree(true, 1) [equality, right ≤ left]
  ⟨[(17, -3), (81, 1), (164, 1), (165, 1), (166, 1), (167, 1)], 0⟩,
  -- 102 matrix[323] upper · Q9ProfileRows.edge_target(true, 1, 0)
  ⟨[(48, -1), (164, 1)], 0⟩,
  -- 103 matrix[326] upper · Q9ProfileRows.edge_source(true, 1, 1)
  ⟨[(17, -1), (165, 1)], 0⟩,
  -- 104 matrix[334] upper · Q9ProfileRows.edge_source(true, 1, 3)
  ⟨[(17, -1), (167, 1)], 0⟩,
  -- 105 matrix[338] lower · Q9ProfileRows.chosen_degree(true, 2) [equality, right ≤ left]
  ⟨[(18, -3), (82, 1), (168, 1), (169, 1), (170, 1), (171, 1)], 0⟩,
  -- 106 matrix[339] upper · Q9ProfileRows.opposite_degree(true, 2) [equality, left ≤ right]
  ⟨[(50, 3), (82, -1), (161, -1), (172, -1), (186, -1), (203, -1)], 0⟩,
  -- 107 matrix[340] upper · Q9ProfileRows.edge_source(true, 2, 0)
  ⟨[(18, -1), (168, 1)], 0⟩,
  -- 108 matrix[348] upper · Q9ProfileRows.edge_source(true, 2, 2)
  ⟨[(18, -1), (170, 1)], 0⟩,
  -- 109 matrix[352] upper · Q9ProfileRows.edge_source(true, 2, 3)
  ⟨[(18, -1), (171, 1)], 0⟩,
  -- 110 matrix[356] lower · Q9ProfileRows.chosen_degree(true, 3) [equality, right ≤ left]
  ⟨[(19, -3), (83, 1), (172, 1), (173, 1), (174, 1), (175, 1)], 0⟩,
  -- 111 matrix[356] upper · Q9ProfileRows.chosen_degree(true, 3) [equality, left ≤ right]
  ⟨[(19, 3), (83, -1), (172, -1), (173, -1), (174, -1), (175, -1)], 0⟩,
  -- 112 matrix[357] lower · Q9ProfileRows.opposite_degree(true, 3) [equality, right ≤ left]
  ⟨[(51, -3), (83, 1), (165, 1), (168, 1), (190, 1), (207, 1)], 0⟩,
  -- 113 matrix[357] upper · Q9ProfileRows.opposite_degree(true, 3) [equality, left ≤ right]
  ⟨[(51, 3), (83, -1), (165, -1), (168, -1), (190, -1), (207, -1)], 0⟩,
  -- 114 matrix[359] upper · Q9ProfileRows.edge_target(true, 3, 0)
  ⟨[(50, -1), (172, 1)], 0⟩,
  -- 115 matrix[363] upper · Q9ProfileRows.edge_target(true, 3, 1)
  ⟨[(49, -1), (173, 1)], 0⟩,
  -- 116 matrix[374] lower · Q9ProfileRows.chosen_degree(true, 4) [equality, right ≤ left]
  ⟨[(20, -3), (84, 1), (176, 1), (177, 1), (178, 1), (179, 1)], 0⟩,
  -- 117 matrix[375] upper · Q9ProfileRows.opposite_degree(true, 4) [equality, left ≤ right]
  ⟨[(52, 3), (84, -1), (162, -1), (180, -1), (185, -1), (211, -1)], 0⟩,
  -- 118 matrix[376] upper · Q9ProfileRows.edge_source(true, 4, 0)
  ⟨[(20, -1), (176, 1)], 0⟩,
  -- 119 matrix[380] upper · Q9ProfileRows.edge_source(true, 4, 1)
  ⟨[(20, -1), (177, 1)], 0⟩,
  -- 120 matrix[388] upper · Q9ProfileRows.edge_source(true, 4, 3)
  ⟨[(20, -1), (179, 1)], 0⟩,
  -- 121 matrix[392] upper · Q9ProfileRows.chosen_degree(true, 5) [equality, left ≤ right]
  ⟨[(21, 3), (85, -1), (180, -1), (181, -1), (182, -1), (183, -1)], 0⟩,
  -- 122 matrix[393] lower · Q9ProfileRows.opposite_degree(true, 5) [equality, right ≤ left]
  ⟨[(53, -3), (85, 1), (166, 1), (176, 1), (189, 1), (215, 1)], 0⟩,
  -- 123 matrix[395] upper · Q9ProfileRows.edge_target(true, 5, 0)
  ⟨[(52, -1), (180, 1)], 0⟩,
  -- 124 matrix[403] upper · Q9ProfileRows.edge_target(true, 5, 2)
  ⟨[(49, -1), (182, 1)], 0⟩,
  -- 125 matrix[410] lower · Q9ProfileRows.chosen_degree(true, 6) [equality, right ≤ left]
  ⟨[(22, -3), (86, 1), (184, 1), (185, 1), (186, 1), (187, 1)], 0⟩,
  -- 126 matrix[411] upper · Q9ProfileRows.opposite_degree(true, 6) [equality, left ≤ right]
  ⟨[(54, 3), (86, -1), (170, -1), (177, -1), (188, -1), (219, -1)], 0⟩,
  -- 127 matrix[424] upper · Q9ProfileRows.edge_source(true, 6, 3)
  ⟨[(22, -1), (187, 1)], 0⟩,
  -- 128 matrix[428] upper · Q9ProfileRows.chosen_degree(true, 7) [equality, left ≤ right]
  ⟨[(23, 3), (87, -1), (188, -1), (189, -1), (190, -1), (191, -1)], 0⟩,
  -- 129 matrix[429] lower · Q9ProfileRows.opposite_degree(true, 7) [equality, right ≤ left]
  ⟨[(55, -3), (87, 1), (174, 1), (181, 1), (184, 1), (223, 1)], 0⟩,
  -- 130 matrix[431] upper · Q9ProfileRows.edge_target(true, 7, 0)
  ⟨[(54, -1), (188, 1)], 0⟩,
  -- 131 matrix[435] upper · Q9ProfileRows.edge_target(true, 7, 1)
  ⟨[(53, -1), (189, 1)], 0⟩,
  -- 132 matrix[439] upper · Q9ProfileRows.edge_target(true, 7, 2)
  ⟨[(51, -1), (190, 1)], 0⟩,
  -- 133 matrix[443] upper · Q9ProfileRows.edge_target(true, 7, 3)
  ⟨[(63, -1), (191, 1)], 0⟩,
  -- 134 matrix[446] lower · Q9ProfileRows.chosen_degree(true, 8) [equality, right ≤ left]
  ⟨[(24, -3), (88, 1), (192, 1), (193, 1), (194, 1), (195, 1)], 0⟩,
  -- 135 matrix[447] upper · Q9ProfileRows.opposite_degree(true, 8) [equality, left ≤ right]
  ⟨[(56, 3), (88, -1), (163, -1), (196, -1), (201, -1), (210, -1)], 0⟩,
  -- 136 matrix[452] upper · Q9ProfileRows.edge_source(true, 8, 1)
  ⟨[(24, -1), (193, 1)], 0⟩,
  -- 137 matrix[456] upper · Q9ProfileRows.edge_source(true, 8, 2)
  ⟨[(24, -1), (194, 1)], 0⟩,
  -- 138 matrix[464] lower · Q9ProfileRows.chosen_degree(true, 9) [equality, right ≤ left]
  ⟨[(25, -3), (89, 1), (196, 1), (197, 1), (198, 1), (199, 1)], 0⟩,
  -- 139 matrix[464] upper · Q9ProfileRows.chosen_degree(true, 9) [equality, left ≤ right]
  ⟨[(25, 3), (89, -1), (196, -1), (197, -1), (198, -1), (199, -1)], 0⟩,
  -- 140 matrix[465] lower · Q9ProfileRows.opposite_degree(true, 9) [equality, right ≤ left]
  ⟨[(57, -3), (89, 1), (167, 1), (192, 1), (205, 1), (214, 1)], 0⟩,
  -- 141 matrix[465] upper · Q9ProfileRows.opposite_degree(true, 9) [equality, left ≤ right]
  ⟨[(57, 3), (89, -1), (167, -1), (192, -1), (205, -1), (214, -1)], 0⟩,
  -- 142 matrix[466] upper · Q9ProfileRows.edge_source(true, 9, 0)
  ⟨[(25, -1), (196, 1)], 0⟩,
  -- 143 matrix[467] upper · Q9ProfileRows.edge_target(true, 9, 0)
  ⟨[(56, -1), (196, 1)], 0⟩,
  -- 144 matrix[479] upper · Q9ProfileRows.edge_target(true, 9, 3)
  ⟨[(49, -1), (199, 1)], 0⟩,
  -- 145 matrix[482] lower · Q9ProfileRows.chosen_degree(true, 10) [equality, right ≤ left]
  ⟨[(26, -3), (90, 1), (200, 1), (201, 1), (202, 1), (203, 1)], 0⟩,
  -- 146 matrix[483] upper · Q9ProfileRows.opposite_degree(true, 10) [equality, left ≤ right]
  ⟨[(58, 3), (90, -1), (171, -1), (193, -1), (204, -1), (218, -1)], 0⟩,
  -- 147 matrix[492] upper · Q9ProfileRows.edge_source(true, 10, 2)
  ⟨[(26, -1), (202, 1)], 0⟩,
  -- 148 matrix[500] lower · Q9ProfileRows.chosen_degree(true, 11) [equality, right ≤ left]
  ⟨[(27, -3), (91, 1), (204, 1), (205, 1), (206, 1), (207, 1)], 0⟩,
  -- 149 matrix[500] upper · Q9ProfileRows.chosen_degree(true, 11) [equality, left ≤ right]
  ⟨[(27, 3), (91, -1), (204, -1), (205, -1), (206, -1), (207, -1)], 0⟩,
  -- 150 matrix[501] lower · Q9ProfileRows.opposite_degree(true, 11) [equality, right ≤ left]
  ⟨[(59, -3), (91, 1), (175, 1), (197, 1), (200, 1), (222, 1)], 0⟩,
  -- 151 matrix[501] upper · Q9ProfileRows.opposite_degree(true, 11) [equality, left ≤ right]
  ⟨[(59, 3), (91, -1), (175, -1), (197, -1), (200, -1), (222, -1)], 0⟩,
  -- 152 matrix[503] upper · Q9ProfileRows.edge_target(true, 11, 0)
  ⟨[(58, -1), (204, 1)], 0⟩,
  -- 153 matrix[507] upper · Q9ProfileRows.edge_target(true, 11, 1)
  ⟨[(57, -1), (205, 1)], 0⟩,
  -- 154 matrix[515] upper · Q9ProfileRows.edge_target(true, 11, 3)
  ⟨[(51, -1), (207, 1)], 0⟩,
  -- 155 matrix[518] lower · Q9ProfileRows.chosen_degree(true, 12) [equality, right ≤ left]
  ⟨[(28, -3), (92, 1), (208, 1), (209, 1), (210, 1), (211, 1)], 0⟩,
  -- 156 matrix[519] upper · Q9ProfileRows.opposite_degree(true, 12) [equality, left ≤ right]
  ⟨[(60, 3), (92, -1), (179, -1), (194, -1), (212, -1), (217, -1)], 0⟩,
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
  -- 162 matrix[554] lower · Q9ProfileRows.chosen_degree(true, 14) [equality, right ≤ left]
  ⟨[(30, -3), (94, 1), (216, 1), (217, 1), (218, 1), (219, 1)], 0⟩,
  -- 163 matrix[555] upper · Q9ProfileRows.opposite_degree(true, 14) [equality, left ≤ right]
  ⟨[(62, 3), (94, -1), (187, -1), (202, -1), (209, -1), (220, -1)], 0⟩,
  -- 164 matrix[572] upper · Q9ProfileRows.chosen_degree(true, 15) [equality, left ≤ right]
  ⟨[(31, 3), (95, -1), (220, -1), (221, -1), (222, -1), (223, -1)], 0⟩,
  -- 165 matrix[573] lower · Q9ProfileRows.opposite_degree(true, 15) [equality, right ≤ left]
  ⟨[(63, -3), (95, 1), (191, 1), (206, 1), (213, 1), (216, 1)], 0⟩,
  -- 166 matrix[575] upper · Q9ProfileRows.edge_target(true, 15, 0)
  ⟨[(62, -1), (220, 1)], 0⟩,
  -- 167 matrix[579] upper · Q9ProfileRows.edge_target(true, 15, 1)
  ⟨[(61, -1), (221, 1)], 0⟩,
  -- 168 matrix[583] upper · Q9ProfileRows.edge_target(true, 15, 2)
  ⟨[(59, -1), (222, 1)], 0⟩,
  -- 169 matrix[587] upper · Q9ProfileRows.edge_target(true, 15, 3)
  ⟨[(55, -1), (223, 1)], 0⟩,
  -- 170 matrix[590] lower · Q9ProfileRows.direction_sum() [equality, right ≤ left]
  ⟨[(224, -1), (225, -1)], -43⟩,
  -- 171 matrix[591] upper · Q9ProfileRows.total_cap(0)
  ⟨[(0, 1), (16, 1), (32, 1), (48, 1)], 17⟩,
  -- 172 matrix[592] upper · Q9ProfileRows.exposed_joint_cap(false, 0)
  ⟨[(0, 2), (16, 2), (32, 1), (48, 1)], 29⟩,
  -- 173 matrix[594] upper · Q9ProfileRows.total_cap(1)
  ⟨[(1, 1), (17, 1), (33, 1), (49, 1)], 17⟩,
  -- 174 matrix[597] upper · Q9ProfileRows.total_cap(2)
  ⟨[(2, 1), (18, 1), (34, 1), (50, 1)], 17⟩,
  -- 175 matrix[601] upper · Q9ProfileRows.mixed_one_hot(3) [equality, left ≤ right]
  ⟨[(226, 1), (227, 1), (228, 1), (229, 1), (230, 1), (231, 1), (232, 1), (233, 1), (234, 1), (235, 1)], 1⟩,
  -- 176 matrix[602] upper · Q9ProfileRows.mixed_chosen(false, 3) [equality, left ≤ right]
  ⟨[(3, 1), (226, -1), (227, -1), (228, -1), (229, -1), (230, -1), (231, -2), (232, -2), (233, -3), (234, -4), (235, -5)], 0⟩,
  -- 177 matrix[603] upper · Q9ProfileRows.mixed_chosen(true, 3) [equality, left ≤ right]
  ⟨[(19, 1), (226, -1), (227, -2), (228, -3), (229, -4), (230, -5), (231, -1), (232, -2), (233, -1), (234, -1), (235, -1)], 0⟩,
  -- 178 matrix[604] upper · Q9ProfileRows.mixed_opposite_cap(3)
  ⟨[(35, 1), (51, 1), (226, -15), (227, -14), (228, -13), (229, -11), (230, -9), (231, -14), (232, -13), (233, -13), (234, -11), (235, -9)], 0⟩,
  -- 179 matrix[605] upper · Q9ProfileRows.total_cap(4)
  ⟨[(4, 1), (20, 1), (36, 1), (52, 1)], 17⟩,
  -- 180 matrix[609] upper · Q9ProfileRows.mixed_one_hot(5) [equality, left ≤ right]
  ⟨[(236, 1), (237, 1), (238, 1), (239, 1), (240, 1), (241, 1), (242, 1), (243, 1), (244, 1), (245, 1)], 1⟩,
  -- 181 matrix[610] upper · Q9ProfileRows.mixed_chosen(false, 5) [equality, left ≤ right]
  ⟨[(5, 1), (236, -1), (237, -1), (238, -1), (239, -1), (240, -1), (241, -2), (242, -2), (243, -3), (244, -4), (245, -5)], 0⟩,
  -- 182 matrix[611] upper · Q9ProfileRows.mixed_chosen(true, 5) [equality, left ≤ right]
  ⟨[(21, 1), (236, -1), (237, -2), (238, -3), (239, -4), (240, -5), (241, -1), (242, -2), (243, -1), (244, -1), (245, -1)], 0⟩,
  -- 183 matrix[612] upper · Q9ProfileRows.mixed_opposite_cap(5)
  ⟨[(37, 1), (53, 1), (236, -15), (237, -14), (238, -13), (239, -11), (240, -9), (241, -14), (242, -13), (243, -13), (244, -11), (245, -9)], 0⟩,
  -- 184 matrix[614] upper · Q9ProfileRows.mixed_one_hot(6) [equality, left ≤ right]
  ⟨[(246, 1), (247, 1), (248, 1), (249, 1), (250, 1), (251, 1), (252, 1), (253, 1), (254, 1), (255, 1)], 1⟩,
  -- 185 matrix[615] upper · Q9ProfileRows.mixed_chosen(false, 6) [equality, left ≤ right]
  ⟨[(6, 1), (246, -1), (247, -1), (248, -1), (249, -1), (250, -1), (251, -2), (252, -2), (253, -3), (254, -4), (255, -5)], 0⟩,
  -- 186 matrix[616] upper · Q9ProfileRows.mixed_chosen(true, 6) [equality, left ≤ right]
  ⟨[(22, 1), (246, -1), (247, -2), (248, -3), (249, -4), (250, -5), (251, -1), (252, -2), (253, -1), (254, -1), (255, -1)], 0⟩,
  -- 187 matrix[617] upper · Q9ProfileRows.mixed_opposite_cap(6)
  ⟨[(38, 1), (54, 1), (246, -15), (247, -14), (248, -13), (249, -11), (250, -9), (251, -14), (252, -13), (253, -13), (254, -11), (255, -9)], 0⟩,
  -- 188 matrix[618] upper · Q9ProfileRows.total_cap(7)
  ⟨[(7, 1), (23, 1), (39, 1), (55, 1)], 17⟩,
  -- 189 matrix[622] upper · Q9ProfileRows.mixed_one_hot(8) [equality, left ≤ right]
  ⟨[(256, 1), (257, 1), (258, 1), (259, 1), (260, 1), (261, 1), (262, 1), (263, 1), (264, 1), (265, 1)], 1⟩,
  -- 190 matrix[623] upper · Q9ProfileRows.mixed_chosen(false, 8) [equality, left ≤ right]
  ⟨[(8, 1), (256, -1), (257, -1), (258, -1), (259, -1), (260, -1), (261, -2), (262, -2), (263, -3), (264, -4), (265, -5)], 0⟩,
  -- 191 matrix[624] upper · Q9ProfileRows.mixed_chosen(true, 8) [equality, left ≤ right]
  ⟨[(24, 1), (256, -1), (257, -2), (258, -3), (259, -4), (260, -5), (261, -1), (262, -2), (263, -1), (264, -1), (265, -1)], 0⟩,
  -- 192 matrix[625] upper · Q9ProfileRows.mixed_opposite_cap(8)
  ⟨[(40, 1), (56, 1), (256, -15), (257, -14), (258, -13), (259, -11), (260, -9), (261, -14), (262, -13), (263, -13), (264, -11), (265, -9)], 0⟩,
  -- 193 matrix[627] upper · Q9ProfileRows.mixed_one_hot(9) [equality, left ≤ right]
  ⟨[(266, 1), (267, 1), (268, 1), (269, 1), (270, 1), (271, 1), (272, 1), (273, 1), (274, 1), (275, 1)], 1⟩,
  -- 194 matrix[628] upper · Q9ProfileRows.mixed_chosen(false, 9) [equality, left ≤ right]
  ⟨[(9, 1), (266, -1), (267, -1), (268, -1), (269, -1), (270, -1), (271, -2), (272, -2), (273, -3), (274, -4), (275, -5)], 0⟩,
  -- 195 matrix[629] upper · Q9ProfileRows.mixed_chosen(true, 9) [equality, left ≤ right]
  ⟨[(25, 1), (266, -1), (267, -2), (268, -3), (269, -4), (270, -5), (271, -1), (272, -2), (273, -1), (274, -1), (275, -1)], 0⟩,
  -- 196 matrix[630] upper · Q9ProfileRows.mixed_opposite_cap(9)
  ⟨[(41, 1), (57, 1), (266, -15), (267, -14), (268, -13), (269, -11), (270, -9), (271, -14), (272, -13), (273, -13), (274, -11), (275, -9)], 0⟩,
  -- 197 matrix[632] upper · Q9ProfileRows.mixed_one_hot(10) [equality, left ≤ right]
  ⟨[(276, 1), (277, 1), (278, 1), (279, 1), (280, 1), (281, 1), (282, 1), (283, 1), (284, 1), (285, 1)], 1⟩,
  -- 198 matrix[633] upper · Q9ProfileRows.mixed_chosen(false, 10) [equality, left ≤ right]
  ⟨[(10, 1), (276, -1), (277, -1), (278, -1), (279, -1), (280, -1), (281, -2), (282, -2), (283, -3), (284, -4), (285, -5)], 0⟩,
  -- 199 matrix[634] upper · Q9ProfileRows.mixed_chosen(true, 10) [equality, left ≤ right]
  ⟨[(26, 1), (276, -1), (277, -2), (278, -3), (279, -4), (280, -5), (281, -1), (282, -2), (283, -1), (284, -1), (285, -1)], 0⟩,
  -- 200 matrix[635] upper · Q9ProfileRows.mixed_opposite_cap(10)
  ⟨[(42, 1), (58, 1), (276, -15), (277, -14), (278, -13), (279, -11), (280, -9), (281, -14), (282, -13), (283, -13), (284, -11), (285, -9)], 0⟩,
  -- 201 matrix[636] upper · Q9ProfileRows.total_cap(11)
  ⟨[(11, 1), (27, 1), (43, 1), (59, 1)], 17⟩,
  -- 202 matrix[637] upper · Q9ProfileRows.exposed_joint_cap(true, 11)
  ⟨[(11, 2), (27, 2), (43, 1), (59, 1)], 29⟩,
  -- 203 matrix[640] upper · Q9ProfileRows.mixed_one_hot(12) [equality, left ≤ right]
  ⟨[(286, 1), (287, 1), (288, 1), (289, 1), (290, 1), (291, 1), (292, 1), (293, 1), (294, 1), (295, 1)], 1⟩,
  -- 204 matrix[641] upper · Q9ProfileRows.mixed_chosen(false, 12) [equality, left ≤ right]
  ⟨[(12, 1), (286, -1), (287, -1), (288, -1), (289, -1), (290, -1), (291, -2), (292, -2), (293, -3), (294, -4), (295, -5)], 0⟩,
  -- 205 matrix[642] upper · Q9ProfileRows.mixed_chosen(true, 12) [equality, left ≤ right]
  ⟨[(28, 1), (286, -1), (287, -2), (288, -3), (289, -4), (290, -5), (291, -1), (292, -2), (293, -1), (294, -1), (295, -1)], 0⟩,
  -- 206 matrix[643] upper · Q9ProfileRows.mixed_opposite_cap(12)
  ⟨[(44, 1), (60, 1), (286, -15), (287, -14), (288, -13), (289, -11), (290, -9), (291, -14), (292, -13), (293, -13), (294, -11), (295, -9)], 0⟩,
  -- 207 matrix[644] upper · Q9ProfileRows.total_cap(13)
  ⟨[(13, 1), (29, 1), (45, 1), (61, 1)], 17⟩,
  -- 208 matrix[645] upper · Q9ProfileRows.exposed_joint_cap(true, 13)
  ⟨[(13, 2), (29, 2), (45, 1), (61, 1)], 29⟩,
  -- 209 matrix[648] upper · Q9ProfileRows.mixed_one_hot(14) [equality, left ≤ right]
  ⟨[(296, 1), (297, 1), (298, 1), (299, 1), (300, 1), (301, 1), (302, 1), (303, 1), (304, 1), (305, 1)], 1⟩,
  -- 210 matrix[649] upper · Q9ProfileRows.mixed_chosen(false, 14) [equality, left ≤ right]
  ⟨[(14, 1), (296, -1), (297, -1), (298, -1), (299, -1), (300, -1), (301, -2), (302, -2), (303, -3), (304, -4), (305, -5)], 0⟩,
  -- 211 matrix[650] upper · Q9ProfileRows.mixed_chosen(true, 14) [equality, left ≤ right]
  ⟨[(30, 1), (296, -1), (297, -2), (298, -3), (299, -4), (300, -5), (301, -1), (302, -2), (303, -1), (304, -1), (305, -1)], 0⟩,
  -- 212 matrix[651] upper · Q9ProfileRows.mixed_opposite_cap(14)
  ⟨[(46, 1), (62, 1), (296, -15), (297, -14), (298, -13), (299, -11), (300, -9), (301, -14), (302, -13), (303, -13), (304, -11), (305, -9)], 0⟩,
  -- 213 matrix[652] upper · Q9ProfileRows.total_cap(15)
  ⟨[(15, 1), (31, 1), (47, 1), (63, 1)], 17⟩,
  -- 214 matrix[653] upper · Q9ProfileRows.exposed_joint_cap(true, 15)
  ⟨[(15, 2), (31, 2), (47, 1), (63, 1)], 29⟩,
  -- 215 matrix[655] upper · Q9ProfileRows.exposure_link(false, 0, 3)
  ⟨[(260, 1), (306, -1)], 0⟩,
  -- 216 matrix[656] upper · Q9ProfileRows.exposure_cap(false, 0)
  ⟨[(0, 1), (306, 6)], 14⟩,
  -- 217 matrix[661] upper · Q9ProfileRows.exposure_link(false, 2, 3)
  ⟨[(280, 1), (308, -1)], 0⟩,
  -- 218 matrix[663] upper · Q9ProfileRows.exposure_link(false, 2, 2)
  ⟨[(250, 1), (308, -1)], 0⟩,
  -- 219 matrix[664] upper · Q9ProfileRows.exposure_cap(false, 2)
  ⟨[(2, 1), (308, 6)], 14⟩,
  -- 220 matrix[665] upper · Q9ProfileRows.exposure_link(false, 4, 3)
  ⟨[(290, 1), (309, -1)], 0⟩,
  -- 221 matrix[667] upper · Q9ProfileRows.exposure_link(false, 4, 1)
  ⟨[(250, 1), (309, -1)], 0⟩,
  -- 222 matrix[668] upper · Q9ProfileRows.exposure_cap(false, 4)
  ⟨[(4, 1), (309, 6)], 14⟩,
  -- 223 matrix[669] upper · Q9ProfileRows.exposure_link(true, 11, 1)
  ⟨[(275, 1), (310, -1)], 0⟩,
  -- 224 matrix[670] upper · Q9ProfileRows.exposure_link(true, 11, 0)
  ⟨[(285, 1), (310, -1)], 0⟩,
  -- 225 matrix[671] upper · Q9ProfileRows.exposure_link(true, 11, 3)
  ⟨[(235, 1), (310, -1)], 0⟩,
  -- 226 matrix[672] upper · Q9ProfileRows.exposure_cap(true, 11)
  ⟨[(27, 1), (310, 6)], 14⟩,
  -- 227 matrix[675] upper · Q9ProfileRows.exposure_link(true, 13, 2)
  ⟨[(275, 1), (312, -1)], 0⟩,
  -- 228 matrix[676] upper · Q9ProfileRows.exposure_link(true, 13, 0)
  ⟨[(295, 1), (312, -1)], 0⟩,
  -- 229 matrix[677] upper · Q9ProfileRows.exposure_link(true, 13, 3)
  ⟨[(245, 1), (312, -1)], 0⟩,
  -- 230 matrix[678] upper · Q9ProfileRows.exposure_cap(true, 13)
  ⟨[(29, 1), (312, 6)], 14⟩,
  -- 231 matrix[679] upper · Q9ProfileRows.exposure_link(true, 7, 2)
  ⟨[(235, 1), (313, -1)], 0⟩,
  -- 232 matrix[680] upper · Q9ProfileRows.exposure_link(true, 7, 1)
  ⟨[(245, 1), (313, -1)], 0⟩,
  -- 233 matrix[681] upper · Q9ProfileRows.exposure_link(true, 7, 0)
  ⟨[(255, 1), (313, -1)], 0⟩,
  -- 234 matrix[682] upper · Q9ProfileRows.exposure_cap(true, 7)
  ⟨[(23, 1), (313, 6)], 14⟩,
  -- 235 matrix[689] upper · Q9ProfileRows.midpoint_caps.1(2, 7, 3, 0, 2)
  ⟨[(2, 1), (23, 1), (35, 1), (51, 1)], 32⟩,
  -- 236 matrix[692] upper · Q9ProfileRows.midpoint_caps.1(2, 11, 3, 0, 3)
  ⟨[(2, 1), (27, 1), (35, 1), (51, 1)], 32⟩,
  -- 237 matrix[693] upper · Q9ProfileRows.midpoint_caps.1(4, 7, 5, 0, 1)
  ⟨[(4, 1), (23, 1), (37, 1), (53, 1)], 32⟩,
  -- 238 matrix[696] upper · Q9ProfileRows.midpoint_caps.1(4, 13, 5, 0, 3)
  ⟨[(4, 1), (29, 1), (37, 1), (53, 1)], 32⟩,
  -- 239 matrix[697] upper · Q9ProfileRows.midpoint_caps.2(1, 11, 9, 3, 1)
  ⟨[(1, 2), (9, 2), (11, 2), (17, 2), (25, 2), (27, 2), (33, 1), (41, 1), (43, 1), (49, 1), (57, 1), (59, 1)], 76⟩,
  -- 240 matrix[704] upper · Q9ProfileRows.midpoint_caps.2(2, 11, 3, 0, 3)
  ⟨[(2, 2), (3, 2), (11, 2), (18, 2), (19, 2), (27, 2), (34, 1), (35, 1), (43, 1), (50, 1), (51, 1), (59, 1)], 76⟩,
  -- 241 matrix[707] upper · Q9ProfileRows.midpoint_caps.2(4, 13, 12, 3, 0)
  ⟨[(4, 2), (12, 2), (13, 2), (20, 2), (28, 2), (29, 2), (36, 1), (44, 1), (45, 1), (52, 1), (60, 1), (61, 1)], 76⟩,
  -- 242 matrix[708] upper · Q9ProfileRows.midpoint_caps.2(4, 13, 5, 0, 3)
  ⟨[(4, 2), (5, 2), (13, 2), (20, 2), (21, 2), (29, 2), (36, 1), (37, 1), (45, 1), (52, 1), (53, 1), (61, 1)], 76⟩,
  -- 243 matrix[709] upper · Q9ProfileRows.midpoint_caps.2(4, 7, 5, 0, 1)
  ⟨[(4, 2), (5, 2), (7, 2), (20, 2), (21, 2), (23, 2), (36, 1), (37, 1), (39, 1), (52, 1), (53, 1), (55, 1)], 76⟩,
  -- 244 matrix[710] upper · Q9ProfileRows.midpoint_caps.2(4, 7, 6, 1, 0)
  ⟨[(4, 2), (6, 2), (7, 2), (20, 2), (22, 2), (23, 2), (36, 1), (38, 1), (39, 1), (52, 1), (54, 1), (55, 1)], 76⟩,
  -- 245 matrix[728] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 1, 1)
  ⟨[(1, 1), (51, 1)], 16⟩,
  -- 246 matrix[731] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 1, 2)
  ⟨[(1, 1), (53, 1)], 16⟩,
  -- 247 matrix[734] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 1, 3)
  ⟨[(1, 1), (57, 1)], 16⟩,
  -- 248 matrix[737] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 2, 0)
  ⟨[(2, 1), (51, 1)], 16⟩,
  -- 249 matrix[738] upper · Q9ProfileRows.edge_overlap(false, 2, 1)
  ⟨[(2, 1), (32, 1), (105, -1)], 16⟩,
  -- 250 matrix[761] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(false, 4, 0)
  ⟨[(4, 1), (53, 1)], 16⟩,
  -- 251 matrix[765] upper · Q9ProfileRows.edge_overlap(false, 4, 2)
  ⟨[(4, 1), (32, 1), (114, -1)], 16⟩,
  -- 252 matrix[903] upper · Q9ProfileRows.mixed_free_selector(false, 3)
  ⟨[(3, -3), (67, 1), (235, 3)], 0⟩,
  -- 253 matrix[904] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 3)
  ⟨[(51, 1), (226, -9), (227, -9), (228, -9), (229, -9), (230, -9), (231, -8), (232, -8), (233, -7), (234, -3), (235, -3)], 0⟩,
  -- 254 matrix[906] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 3)
  ⟨[(35, 2), (67, -1), (235, 32)], 32⟩,
  -- 255 matrix[907] upper · Q9ProfileRows.mixed_free_selector(false, 5)
  ⟨[(5, -3), (69, 1), (245, 3)], 0⟩,
  -- 256 matrix[908] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 5)
  ⟨[(53, 1), (236, -9), (237, -9), (238, -9), (239, -9), (240, -9), (241, -8), (242, -8), (243, -7), (244, -3), (245, -3)], 0⟩,
  -- 257 matrix[910] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 5)
  ⟨[(37, 2), (69, -1), (245, 32)], 32⟩,
  -- 258 matrix[911] upper · Q9ProfileRows.mixed_free_selector(false, 6)
  ⟨[(6, -3), (70, 1), (255, 3)], 0⟩,
  -- 259 matrix[914] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 6)
  ⟨[(38, 2), (70, -1), (255, 32)], 32⟩,
  -- 260 matrix[915] upper · Q9ProfileRows.mixed_free_selector(false, 8)
  ⟨[(8, -3), (72, 1), (265, 3)], 0⟩,
  -- 261 matrix[918] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 8)
  ⟨[(40, 2), (72, -1), (265, 32)], 32⟩,
  -- 262 matrix[919] upper · Q9ProfileRows.mixed_free_selector(false, 9)
  ⟨[(9, -3), (73, 1), (275, 3)], 0⟩,
  -- 263 matrix[920] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 9)
  ⟨[(57, 1), (266, -9), (267, -9), (268, -9), (269, -9), (270, -9), (271, -8), (272, -8), (273, -7), (274, -3), (275, -3)], 0⟩,
  -- 264 matrix[923] upper · Q9ProfileRows.mixed_free_selector(false, 10)
  ⟨[(10, -3), (74, 1), (285, 3)], 0⟩,
  -- 265 matrix[926] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 10)
  ⟨[(42, 2), (74, -1), (285, 32)], 32⟩,
  -- 266 matrix[927] upper · Q9ProfileRows.mixed_free_selector(false, 12)
  ⟨[(12, -3), (76, 1), (295, 3)], 0⟩,
  -- 267 matrix[930] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(false, 12)
  ⟨[(44, 2), (76, -1), (295, 32)], 32⟩,
  -- 268 matrix[931] upper · Q9ProfileRows.mixed_free_selector(false, 14)
  ⟨[(14, -3), (78, 1), (305, 3)], 0⟩,
  -- 269 matrix[932] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(false, 14)
  ⟨[(62, 1), (296, -9), (297, -9), (298, -9), (299, -9), (300, -9), (301, -8), (302, -8), (303, -7), (304, -3), (305, -3)], 0⟩,
  -- 270 matrix[935] upper · Q9ProfileRows.opposite_zero_of_mixed_degree_le_two(false, 0)
  ⟨[(48, 1)], 0⟩,
  -- 271 matrix[939] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.2(false, 1, 1)
  ⟨[(1, 2), (33, 1), (49, 2)], 29⟩,
  -- 272 matrix[1030] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 7, 0)
  ⟨[(23, 1), (38, 1)], 16⟩,
  -- 273 matrix[1033] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 7, 1)
  ⟨[(23, 1), (37, 1)], 16⟩,
  -- 274 matrix[1037] upper · Q9ProfileRows.edge_overlap(true, 7, 3)
  ⟨[(23, 1), (63, 1), (191, -1)], 16⟩,
  -- 275 matrix[1082] upper · Q9ProfileRows.edge_overlap(true, 11, 2)
  ⟨[(27, 1), (63, 1), (206, -1)], 16⟩,
  -- 276 matrix[1087] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 11, 3)
  ⟨[(27, 1), (35, 1)], 16⟩,
  -- 277 matrix[1102] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 13, 0)
  ⟨[(29, 1), (44, 1)], 16⟩,
  -- 278 matrix[1103] upper · Q9ProfileRows.edge_overlap(true, 13, 1)
  ⟨[(29, 1), (63, 1), (213, -1)], 16⟩,
  -- 279 matrix[1111] upper · Q9DisconnectedEightPureRows.transverse_cross_colour_caps.2(true, 13, 3)
  ⟨[(29, 1), (37, 1)], 16⟩,
  -- 280 matrix[1144] upper · Q9ProfileRows.mixed_free_selector(true, 6)
  ⟨[(22, -3), (86, 1), (250, 3)], 0⟩,
  -- 281 matrix[1145] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 6)
  ⟨[(38, 1), (246, -9), (247, -8), (248, -7), (249, -3), (250, -3), (251, -9), (252, -8), (253, -9), (254, -9), (255, -9)], 0⟩,
  -- 282 matrix[1148] upper · Q9ProfileRows.mixed_free_selector(true, 8)
  ⟨[(24, -3), (88, 1), (260, 3)], 0⟩,
  -- 283 matrix[1149] upper · Q9DisconnectedEightPureRows.mixed_receiver_caps via mixed selector(true, 8)
  ⟨[(40, 1), (256, -9), (257, -8), (258, -7), (259, -3), (260, -3), (261, -9), (262, -8), (263, -9), (264, -9), (265, -9)], 0⟩,
  -- 284 matrix[1156] upper · Q9ProfileRows.mixed_free_selector(true, 10)
  ⟨[(26, -3), (90, 1), (280, 3)], 0⟩,
  -- 285 matrix[1159] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 10)
  ⟨[(58, 2), (90, -1), (280, 32)], 32⟩,
  -- 286 matrix[1160] upper · Q9ProfileRows.mixed_free_selector(true, 12)
  ⟨[(28, -3), (92, 1), (290, 3)], 0⟩,
  -- 287 matrix[1163] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 12)
  ⟨[(60, 2), (92, -1), (290, 32)], 32⟩,
  -- 288 matrix[1164] upper · Q9ProfileRows.mixed_free_selector(true, 14)
  ⟨[(30, -3), (94, 1), (300, 3)], 0⟩,
  -- 289 matrix[1167] upper · Q9DisconnectedEightPureRows.mixed_five_free_eq via selector and opposite_upper/eval_nonneg(true, 14)
  ⟨[(62, 2), (94, -1), (300, 32)], 32⟩,
  -- 290 matrix[1171] upper · Q9DisconnectedEightPureRows.exposed_free_and_foreign_caps.1(true, 15, 0)
  ⟨[(31, 5), (95, 1)], 74⟩,
  -- 291 root lower column 24 · Q9ProfileRows.chosen_lower_mixed for .chosen true 8
  ⟨[(24, -1)], -1⟩,
  -- 292 root lower column 26 · Q9ProfileRows.chosen_lower_mixed for .chosen true 10
  ⟨[(26, -1)], -1⟩,
  -- 293 root lower column 28 · Q9ProfileRows.chosen_lower_mixed for .chosen true 12
  ⟨[(28, -1)], -1⟩,
  -- 294 root lower column 39 · Q9ProfileRows.eval_nonneg for .opposite false 7
  ⟨[(39, -1)], 0⟩,
  -- 295 root lower column 43 · Q9ProfileRows.eval_nonneg for .opposite false 11
  ⟨[(43, -1)], 0⟩,
  -- 296 root lower column 45 · Q9ProfileRows.eval_nonneg for .opposite false 13
  ⟨[(45, -1)], 0⟩,
  -- 297 root lower column 47 · Q9ProfileRows.eval_nonneg for .opposite false 15
  ⟨[(47, -1)], 0⟩,
  -- 298 root lower column 48 · Q9ProfileRows.eval_nonneg for .opposite true 0
  ⟨[(48, -1)], 0⟩,
  -- 299 root lower column 49 · Q9ProfileRows.eval_nonneg for .opposite true 1
  ⟨[(49, -1)], 0⟩,
  -- 300 root lower column 50 · Q9ProfileRows.eval_nonneg for .opposite true 2
  ⟨[(50, -1)], 0⟩,
  -- 301 root lower column 52 · Q9ProfileRows.eval_nonneg for .opposite true 4
  ⟨[(52, -1)], 0⟩,
  -- 302 root lower column 100 · Q9ProfileRows.eval_nonneg for .edge false 1 0
  ⟨[(100, -1)], 0⟩,
  -- 303 root lower column 105 · Q9ProfileRows.eval_nonneg for .edge false 2 1
  ⟨[(105, -1)], 0⟩,
  -- 304 root lower column 108 · Q9ProfileRows.eval_nonneg for .edge false 3 0
  ⟨[(108, -1)], 0⟩,
  -- 305 root lower column 109 · Q9ProfileRows.eval_nonneg for .edge false 3 1
  ⟨[(109, -1)], 0⟩,
  -- 306 root lower column 110 · Q9ProfileRows.eval_nonneg for .edge false 3 2
  ⟨[(110, -1)], 0⟩,
  -- 307 root lower column 111 · Q9ProfileRows.eval_nonneg for .edge false 3 3
  ⟨[(111, -1)], 0⟩,
  -- 308 root lower column 114 · Q9ProfileRows.eval_nonneg for .edge false 4 2
  ⟨[(114, -1)], 0⟩,
  -- 309 root lower column 116 · Q9ProfileRows.eval_nonneg for .edge false 5 0
  ⟨[(116, -1)], 0⟩,
  -- 310 root lower column 117 · Q9ProfileRows.eval_nonneg for .edge false 5 1
  ⟨[(117, -1)], 0⟩,
  -- 311 root lower column 118 · Q9ProfileRows.eval_nonneg for .edge false 5 2
  ⟨[(118, -1)], 0⟩,
  -- 312 root lower column 119 · Q9ProfileRows.eval_nonneg for .edge false 5 3
  ⟨[(119, -1)], 0⟩,
  -- 313 root lower column 120 · Q9ProfileRows.eval_nonneg for .edge false 6 0
  ⟨[(120, -1)], 0⟩,
  -- 314 root lower column 121 · Q9ProfileRows.eval_nonneg for .edge false 6 1
  ⟨[(121, -1)], 0⟩,
  -- 315 root lower column 122 · Q9ProfileRows.eval_nonneg for .edge false 6 2
  ⟨[(122, -1)], 0⟩,
  -- 316 root lower column 123 · Q9ProfileRows.eval_nonneg for .edge false 6 3
  ⟨[(123, -1)], 0⟩,
  -- 317 root lower column 124 · Q9ProfileRows.eval_nonneg for .edge false 7 0
  ⟨[(124, -1)], 0⟩,
  -- 318 root lower column 125 · Q9ProfileRows.eval_nonneg for .edge false 7 1
  ⟨[(125, -1)], 0⟩,
  -- 319 root lower column 126 · Q9ProfileRows.eval_nonneg for .edge false 7 2
  ⟨[(126, -1)], 0⟩,
  -- 320 root lower column 127 · Q9ProfileRows.eval_nonneg for .edge false 7 3
  ⟨[(127, -1)], 0⟩,
  -- 321 root lower column 128 · Q9ProfileRows.eval_nonneg for .edge false 8 0
  ⟨[(128, -1)], 0⟩,
  -- 322 root lower column 129 · Q9ProfileRows.eval_nonneg for .edge false 8 1
  ⟨[(129, -1)], 0⟩,
  -- 323 root lower column 130 · Q9ProfileRows.eval_nonneg for .edge false 8 2
  ⟨[(130, -1)], 0⟩,
  -- 324 root lower column 131 · Q9ProfileRows.eval_nonneg for .edge false 8 3
  ⟨[(131, -1)], 0⟩,
  -- 325 root lower column 133 · Q9ProfileRows.eval_nonneg for .edge false 9 1
  ⟨[(133, -1)], 0⟩,
  -- 326 root lower column 134 · Q9ProfileRows.eval_nonneg for .edge false 9 2
  ⟨[(134, -1)], 0⟩,
  -- 327 root lower column 135 · Q9ProfileRows.eval_nonneg for .edge false 9 3
  ⟨[(135, -1)], 0⟩,
  -- 328 root lower column 136 · Q9ProfileRows.eval_nonneg for .edge false 10 0
  ⟨[(136, -1)], 0⟩,
  -- 329 root lower column 138 · Q9ProfileRows.eval_nonneg for .edge false 10 2
  ⟨[(138, -1)], 0⟩,
  -- 330 root lower column 139 · Q9ProfileRows.eval_nonneg for .edge false 10 3
  ⟨[(139, -1)], 0⟩,
  -- 331 root lower column 142 · Q9ProfileRows.eval_nonneg for .edge false 11 2
  ⟨[(142, -1)], 0⟩,
  -- 332 root lower column 143 · Q9ProfileRows.eval_nonneg for .edge false 11 3
  ⟨[(143, -1)], 0⟩,
  -- 333 root lower column 144 · Q9ProfileRows.eval_nonneg for .edge false 12 0
  ⟨[(144, -1)], 0⟩,
  -- 334 root lower column 145 · Q9ProfileRows.eval_nonneg for .edge false 12 1
  ⟨[(145, -1)], 0⟩,
  -- 335 root lower column 147 · Q9ProfileRows.eval_nonneg for .edge false 12 3
  ⟨[(147, -1)], 0⟩,
  -- 336 root lower column 149 · Q9ProfileRows.eval_nonneg for .edge false 13 1
  ⟨[(149, -1)], 0⟩,
  -- 337 root lower column 151 · Q9ProfileRows.eval_nonneg for .edge false 13 3
  ⟨[(151, -1)], 0⟩,
  -- 338 root lower column 152 · Q9ProfileRows.eval_nonneg for .edge false 14 0
  ⟨[(152, -1)], 0⟩,
  -- 339 root lower column 155 · Q9ProfileRows.eval_nonneg for .edge false 14 3
  ⟨[(155, -1)], 0⟩,
  -- 340 root lower column 157 · Q9ProfileRows.eval_nonneg for .edge false 15 1
  ⟨[(157, -1)], 0⟩,
  -- 341 root lower column 158 · Q9ProfileRows.eval_nonneg for .edge false 15 2
  ⟨[(158, -1)], 0⟩,
  -- 342 root lower column 159 · Q9ProfileRows.eval_nonneg for .edge false 15 3
  ⟨[(159, -1)], 0⟩,
  -- 343 root lower column 160 · Q9ProfileRows.eval_nonneg for .edge true 0 0
  ⟨[(160, -1)], 0⟩,
  -- 344 root lower column 161 · Q9ProfileRows.eval_nonneg for .edge true 0 1
  ⟨[(161, -1)], 0⟩,
  -- 345 root lower column 162 · Q9ProfileRows.eval_nonneg for .edge true 0 2
  ⟨[(162, -1)], 0⟩,
  -- 346 root lower column 163 · Q9ProfileRows.eval_nonneg for .edge true 0 3
  ⟨[(163, -1)], 0⟩,
  -- 347 root lower column 164 · Q9ProfileRows.eval_nonneg for .edge true 1 0
  ⟨[(164, -1)], 0⟩,
  -- 348 root lower column 165 · Q9ProfileRows.eval_nonneg for .edge true 1 1
  ⟨[(165, -1)], 0⟩,
  -- 349 root lower column 166 · Q9ProfileRows.eval_nonneg for .edge true 1 2
  ⟨[(166, -1)], 0⟩,
  -- 350 root lower column 167 · Q9ProfileRows.eval_nonneg for .edge true 1 3
  ⟨[(167, -1)], 0⟩,
  -- 351 root lower column 168 · Q9ProfileRows.eval_nonneg for .edge true 2 0
  ⟨[(168, -1)], 0⟩,
  -- 352 root lower column 169 · Q9ProfileRows.eval_nonneg for .edge true 2 1
  ⟨[(169, -1)], 0⟩,
  -- 353 root lower column 170 · Q9ProfileRows.eval_nonneg for .edge true 2 2
  ⟨[(170, -1)], 0⟩,
  -- 354 root lower column 171 · Q9ProfileRows.eval_nonneg for .edge true 2 3
  ⟨[(171, -1)], 0⟩,
  -- 355 root lower column 172 · Q9ProfileRows.eval_nonneg for .edge true 3 0
  ⟨[(172, -1)], 0⟩,
  -- 356 root lower column 173 · Q9ProfileRows.eval_nonneg for .edge true 3 1
  ⟨[(173, -1)], 0⟩,
  -- 357 root lower column 174 · Q9ProfileRows.eval_nonneg for .edge true 3 2
  ⟨[(174, -1)], 0⟩,
  -- 358 root lower column 175 · Q9ProfileRows.eval_nonneg for .edge true 3 3
  ⟨[(175, -1)], 0⟩,
  -- 359 root lower column 176 · Q9ProfileRows.eval_nonneg for .edge true 4 0
  ⟨[(176, -1)], 0⟩,
  -- 360 root lower column 177 · Q9ProfileRows.eval_nonneg for .edge true 4 1
  ⟨[(177, -1)], 0⟩,
  -- 361 root lower column 178 · Q9ProfileRows.eval_nonneg for .edge true 4 2
  ⟨[(178, -1)], 0⟩,
  -- 362 root lower column 179 · Q9ProfileRows.eval_nonneg for .edge true 4 3
  ⟨[(179, -1)], 0⟩,
  -- 363 root lower column 180 · Q9ProfileRows.eval_nonneg for .edge true 5 0
  ⟨[(180, -1)], 0⟩,
  -- 364 root lower column 181 · Q9ProfileRows.eval_nonneg for .edge true 5 1
  ⟨[(181, -1)], 0⟩,
  -- 365 root lower column 183 · Q9ProfileRows.eval_nonneg for .edge true 5 3
  ⟨[(183, -1)], 0⟩,
  -- 366 root lower column 184 · Q9ProfileRows.eval_nonneg for .edge true 6 0
  ⟨[(184, -1)], 0⟩,
  -- 367 root lower column 185 · Q9ProfileRows.eval_nonneg for .edge true 6 1
  ⟨[(185, -1)], 0⟩,
  -- 368 root lower column 186 · Q9ProfileRows.eval_nonneg for .edge true 6 2
  ⟨[(186, -1)], 0⟩,
  -- 369 root lower column 191 · Q9ProfileRows.eval_nonneg for .edge true 7 3
  ⟨[(191, -1)], 0⟩,
  -- 370 root lower column 192 · Q9ProfileRows.eval_nonneg for .edge true 8 0
  ⟨[(192, -1)], 0⟩,
  -- 371 root lower column 195 · Q9ProfileRows.eval_nonneg for .edge true 8 3
  ⟨[(195, -1)], 0⟩,
  -- 372 root lower column 196 · Q9ProfileRows.eval_nonneg for .edge true 9 0
  ⟨[(196, -1)], 0⟩,
  -- 373 root lower column 197 · Q9ProfileRows.eval_nonneg for .edge true 9 1
  ⟨[(197, -1)], 0⟩,
  -- 374 root lower column 198 · Q9ProfileRows.eval_nonneg for .edge true 9 2
  ⟨[(198, -1)], 0⟩,
  -- 375 root lower column 199 · Q9ProfileRows.eval_nonneg for .edge true 9 3
  ⟨[(199, -1)], 0⟩,
  -- 376 root lower column 200 · Q9ProfileRows.eval_nonneg for .edge true 10 0
  ⟨[(200, -1)], 0⟩,
  -- 377 root lower column 201 · Q9ProfileRows.eval_nonneg for .edge true 10 1
  ⟨[(201, -1)], 0⟩,
  -- 378 root lower column 202 · Q9ProfileRows.eval_nonneg for .edge true 10 2
  ⟨[(202, -1)], 0⟩,
  -- 379 root lower column 203 · Q9ProfileRows.eval_nonneg for .edge true 10 3
  ⟨[(203, -1)], 0⟩,
  -- 380 root lower column 206 · Q9ProfileRows.eval_nonneg for .edge true 11 2
  ⟨[(206, -1)], 0⟩,
  -- 381 root lower column 208 · Q9ProfileRows.eval_nonneg for .edge true 12 0
  ⟨[(208, -1)], 0⟩,
  -- 382 root lower column 209 · Q9ProfileRows.eval_nonneg for .edge true 12 1
  ⟨[(209, -1)], 0⟩,
  -- 383 root lower column 210 · Q9ProfileRows.eval_nonneg for .edge true 12 2
  ⟨[(210, -1)], 0⟩,
  -- 384 root lower column 211 · Q9ProfileRows.eval_nonneg for .edge true 12 3
  ⟨[(211, -1)], 0⟩,
  -- 385 root lower column 213 · Q9ProfileRows.eval_nonneg for .edge true 13 1
  ⟨[(213, -1)], 0⟩,
  -- 386 root lower column 216 · Q9ProfileRows.eval_nonneg for .edge true 14 0
  ⟨[(216, -1)], 0⟩,
  -- 387 root lower column 217 · Q9ProfileRows.eval_nonneg for .edge true 14 1
  ⟨[(217, -1)], 0⟩,
  -- 388 root lower column 218 · Q9ProfileRows.eval_nonneg for .edge true 14 2
  ⟨[(218, -1)], 0⟩,
  -- 389 root lower column 219 · Q9ProfileRows.eval_nonneg for .edge true 14 3
  ⟨[(219, -1)], 0⟩,
  -- 390 root lower column 226 · Q9ProfileRows.eval_nonneg for .mix 3 1 1
  ⟨[(226, -1)], 0⟩,
  -- 391 root lower column 227 · Q9ProfileRows.eval_nonneg for .mix 3 1 2
  ⟨[(227, -1)], 0⟩,
  -- 392 root lower column 228 · Q9ProfileRows.eval_nonneg for .mix 3 1 3
  ⟨[(228, -1)], 0⟩,
  -- 393 root lower column 229 · Q9ProfileRows.eval_nonneg for .mix 3 1 4
  ⟨[(229, -1)], 0⟩,
  -- 394 root lower column 231 · Q9ProfileRows.eval_nonneg for .mix 3 2 1
  ⟨[(231, -1)], 0⟩,
  -- 395 root lower column 232 · Q9ProfileRows.eval_nonneg for .mix 3 2 2
  ⟨[(232, -1)], 0⟩,
  -- 396 root lower column 233 · Q9ProfileRows.eval_nonneg for .mix 3 3 1
  ⟨[(233, -1)], 0⟩,
  -- 397 root lower column 236 · Q9ProfileRows.eval_nonneg for .mix 5 1 1
  ⟨[(236, -1)], 0⟩,
  -- 398 root lower column 237 · Q9ProfileRows.eval_nonneg for .mix 5 1 2
  ⟨[(237, -1)], 0⟩,
  -- 399 root lower column 238 · Q9ProfileRows.eval_nonneg for .mix 5 1 3
  ⟨[(238, -1)], 0⟩,
  -- 400 root lower column 239 · Q9ProfileRows.eval_nonneg for .mix 5 1 4
  ⟨[(239, -1)], 0⟩,
  -- 401 root lower column 241 · Q9ProfileRows.eval_nonneg for .mix 5 2 1
  ⟨[(241, -1)], 0⟩,
  -- 402 root lower column 242 · Q9ProfileRows.eval_nonneg for .mix 5 2 2
  ⟨[(242, -1)], 0⟩,
  -- 403 root lower column 243 · Q9ProfileRows.eval_nonneg for .mix 5 3 1
  ⟨[(243, -1)], 0⟩,
  -- 404 root lower column 246 · Q9ProfileRows.eval_nonneg for .mix 6 1 1
  ⟨[(246, -1)], 0⟩,
  -- 405 root lower column 247 · Q9ProfileRows.eval_nonneg for .mix 6 1 2
  ⟨[(247, -1)], 0⟩,
  -- 406 root lower column 248 · Q9ProfileRows.eval_nonneg for .mix 6 1 3
  ⟨[(248, -1)], 0⟩,
  -- 407 root lower column 249 · Q9ProfileRows.eval_nonneg for .mix 6 1 4
  ⟨[(249, -1)], 0⟩,
  -- 408 root lower column 251 · Q9ProfileRows.eval_nonneg for .mix 6 2 1
  ⟨[(251, -1)], 0⟩,
  -- 409 root lower column 252 · Q9ProfileRows.eval_nonneg for .mix 6 2 2
  ⟨[(252, -1)], 0⟩,
  -- 410 root lower column 253 · Q9ProfileRows.eval_nonneg for .mix 6 3 1
  ⟨[(253, -1)], 0⟩,
  -- 411 root lower column 254 · Q9ProfileRows.eval_nonneg for .mix 6 4 1
  ⟨[(254, -1)], 0⟩,
  -- 412 root lower column 256 · Q9ProfileRows.eval_nonneg for .mix 8 1 1
  ⟨[(256, -1)], 0⟩,
  -- 413 root lower column 257 · Q9ProfileRows.eval_nonneg for .mix 8 1 2
  ⟨[(257, -1)], 0⟩,
  -- 414 root lower column 258 · Q9ProfileRows.eval_nonneg for .mix 8 1 3
  ⟨[(258, -1)], 0⟩,
  -- 415 root lower column 259 · Q9ProfileRows.eval_nonneg for .mix 8 1 4
  ⟨[(259, -1)], 0⟩,
  -- 416 root lower column 261 · Q9ProfileRows.eval_nonneg for .mix 8 2 1
  ⟨[(261, -1)], 0⟩,
  -- 417 root lower column 262 · Q9ProfileRows.eval_nonneg for .mix 8 2 2
  ⟨[(262, -1)], 0⟩,
  -- 418 root lower column 263 · Q9ProfileRows.eval_nonneg for .mix 8 3 1
  ⟨[(263, -1)], 0⟩,
  -- 419 root lower column 264 · Q9ProfileRows.eval_nonneg for .mix 8 4 1
  ⟨[(264, -1)], 0⟩,
  -- 420 root lower column 266 · Q9ProfileRows.eval_nonneg for .mix 9 1 1
  ⟨[(266, -1)], 0⟩,
  -- 421 root lower column 267 · Q9ProfileRows.eval_nonneg for .mix 9 1 2
  ⟨[(267, -1)], 0⟩,
  -- 422 root lower column 268 · Q9ProfileRows.eval_nonneg for .mix 9 1 3
  ⟨[(268, -1)], 0⟩,
  -- 423 root lower column 269 · Q9ProfileRows.eval_nonneg for .mix 9 1 4
  ⟨[(269, -1)], 0⟩,
  -- 424 root lower column 271 · Q9ProfileRows.eval_nonneg for .mix 9 2 1
  ⟨[(271, -1)], 0⟩,
  -- 425 root lower column 272 · Q9ProfileRows.eval_nonneg for .mix 9 2 2
  ⟨[(272, -1)], 0⟩,
  -- 426 root lower column 273 · Q9ProfileRows.eval_nonneg for .mix 9 3 1
  ⟨[(273, -1)], 0⟩,
  -- 427 root lower column 274 · Q9ProfileRows.eval_nonneg for .mix 9 4 1
  ⟨[(274, -1)], 0⟩,
  -- 428 root lower column 276 · Q9ProfileRows.eval_nonneg for .mix 10 1 1
  ⟨[(276, -1)], 0⟩,
  -- 429 root lower column 277 · Q9ProfileRows.eval_nonneg for .mix 10 1 2
  ⟨[(277, -1)], 0⟩,
  -- 430 root lower column 278 · Q9ProfileRows.eval_nonneg for .mix 10 1 3
  ⟨[(278, -1)], 0⟩,
  -- 431 root lower column 279 · Q9ProfileRows.eval_nonneg for .mix 10 1 4
  ⟨[(279, -1)], 0⟩,
  -- 432 root lower column 281 · Q9ProfileRows.eval_nonneg for .mix 10 2 1
  ⟨[(281, -1)], 0⟩,
  -- 433 root lower column 282 · Q9ProfileRows.eval_nonneg for .mix 10 2 2
  ⟨[(282, -1)], 0⟩,
  -- 434 root lower column 283 · Q9ProfileRows.eval_nonneg for .mix 10 3 1
  ⟨[(283, -1)], 0⟩,
  -- 435 root lower column 284 · Q9ProfileRows.eval_nonneg for .mix 10 4 1
  ⟨[(284, -1)], 0⟩,
  -- 436 root lower column 286 · Q9ProfileRows.eval_nonneg for .mix 12 1 1
  ⟨[(286, -1)], 0⟩,
  -- 437 root lower column 287 · Q9ProfileRows.eval_nonneg for .mix 12 1 2
  ⟨[(287, -1)], 0⟩,
  -- 438 root lower column 288 · Q9ProfileRows.eval_nonneg for .mix 12 1 3
  ⟨[(288, -1)], 0⟩,
  -- 439 root lower column 289 · Q9ProfileRows.eval_nonneg for .mix 12 1 4
  ⟨[(289, -1)], 0⟩,
  -- 440 root lower column 291 · Q9ProfileRows.eval_nonneg for .mix 12 2 1
  ⟨[(291, -1)], 0⟩,
  -- 441 root lower column 292 · Q9ProfileRows.eval_nonneg for .mix 12 2 2
  ⟨[(292, -1)], 0⟩,
  -- 442 root lower column 293 · Q9ProfileRows.eval_nonneg for .mix 12 3 1
  ⟨[(293, -1)], 0⟩,
  -- 443 root lower column 294 · Q9ProfileRows.eval_nonneg for .mix 12 4 1
  ⟨[(294, -1)], 0⟩,
  -- 444 root lower column 296 · Q9ProfileRows.eval_nonneg for .mix 14 1 1
  ⟨[(296, -1)], 0⟩,
  -- 445 root lower column 297 · Q9ProfileRows.eval_nonneg for .mix 14 1 2
  ⟨[(297, -1)], 0⟩,
  -- 446 root lower column 298 · Q9ProfileRows.eval_nonneg for .mix 14 1 3
  ⟨[(298, -1)], 0⟩,
  -- 447 root lower column 299 · Q9ProfileRows.eval_nonneg for .mix 14 1 4
  ⟨[(299, -1)], 0⟩,
  -- 448 root lower column 301 · Q9ProfileRows.eval_nonneg for .mix 14 2 1
  ⟨[(301, -1)], 0⟩,
  -- 449 root lower column 302 · Q9ProfileRows.eval_nonneg for .mix 14 2 2
  ⟨[(302, -1)], 0⟩,
  -- 450 root lower column 303 · Q9ProfileRows.eval_nonneg for .mix 14 3 1
  ⟨[(303, -1)], 0⟩,
  -- 451 root lower column 304 · Q9ProfileRows.eval_nonneg for .mix 14 4 1
  ⟨[(304, -1)], 0⟩,
  -- 452 root upper column 3 · Q9ProfileRows.chosen_upper_mixed for .chosen false 3
  ⟨[(3, 1)], 5⟩,
  -- 453 root upper column 5 · Q9ProfileRows.chosen_upper_mixed for .chosen false 5
  ⟨[(5, 1)], 5⟩,
  -- 454 root upper column 7 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 7
  ⟨[(7, 1)], 0⟩,
  -- 455 root upper column 11 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 11
  ⟨[(11, 1)], 0⟩,
  -- 456 root upper column 13 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 13
  ⟨[(13, 1)], 0⟩,
  -- 457 root upper column 15 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen false 15
  ⟨[(15, 1)], 0⟩,
  -- 458 root upper column 16 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 0
  ⟨[(16, 1)], 0⟩,
  -- 459 root upper column 17 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 1
  ⟨[(17, 1)], 0⟩,
  -- 460 root upper column 18 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 2
  ⟨[(18, 1)], 0⟩,
  -- 461 root upper column 20 · Q9ProfileRows.chosen_zero_of_other_pure for .chosen true 4
  ⟨[(20, 1)], 0⟩,
  -- 462 root upper column 22 · Q9ProfileRows.chosen_upper_mixed for .chosen true 6
  ⟨[(22, 1)], 5⟩
]

private def node9 : Refutation 314 :=
  (.combination [
    (0, 1823040), (1, 1823040), (2, 1712151), (4, 1007424), (8, 958272), (9, 501696),
    (10, 20608), (11, 20608), (12, 3968), (13, 3968), (15, 146624), (16, 59456),
    (17, 80064), (20, 80064), (21, 59456), (22, 80064), (25, 80064), (27, 34880),
    (28, 55488), (31, 30912), (32, 80064), (34, 34880), (35, 55488), (38, 30912),
    (41, 34880), (42, 55488), (45, 30912), (46, 80064), (48, 34880), (49, 55488),
    (52, 30912), (54, 20608), (60, 20608), (67, 187840), (68, 167232), (69, 187840),
    (70, 167232), (72, 163264), (73, 191808), (74, 20608), (76, 191808), (77, 142656),
    (79, 163264), (80, 191808), (81, 20608), (83, 191808), (84, 142656), (86, 187840),
    (87, 167232), (89, 20608), (91, 187840), (94, 853632), (95, 563520), (97, 97536),
    (105, 97536), (108, 327360), (110, 97536), (115, 97536), (116, 327360), (117, 327360),
    (122, 97536), (126, 97536), (127, 327360), (128, 327360), (131, 97536), (133, 290397),
    (134, 327360), (138, 424896), (142, 327360), (143, 327360), (151, 424896), (153, 327360),
    (154, 327360), (160, 424896), (163, 327360), (164, 327360), (167, 424896), (170, 327360),
    (171, 290397), (174, 387933), (178, 4348992), (179, 644352), (181, 741888), (182, 668160),
    (183, 8963136), (184, 853632), (185, 853632), (186, 426816), (187, 668160), (188, 8963136),
    (189, 853632), (190, 853632), (191, 426816), (192, 9656064), (193, 1020096), (194, 1835712),
    (195, 6336), (196, 563520), (197, 10165248), (198, 1521792), (199, 1835712), (200, 6336),
    (201, 10519488), (202, 1521792), (203, 853632), (204, 80064), (205, 9008064), (206, 1595520),
    (207, 1835712), (208, 6336), (209, 563520), (211, 9008064), (212, 1595520), (213, 1835712),
    (214, 6336), (215, 563520), (217, 9454176), (218, 1521792), (219, 1845216), (221, 273408),
    (222, 290112), (223, 813312), (224, 135552), (232, 714816), (234, 119136), (236, 714816),
    (238, 119136), (243, 70368), (244, 66336), (246, 136704), (255, 38016), (257, 48768),
    (259, 48768), (271, 445440), (272, 49152), (274, 49152), (278, 16704), (280, 149376),
    (281, 70368), (284, 104640), (287, 34272), (288, 36963), (289, 407808), (291, 73728),
    (296, 3168), (297, 40131), (303, 61824), (304, 61824), (307, 80832), (308, 7104),
    (309, 7104), (311, 384), (313, 49152), (315, 111744), (316, 384), (319, 49152),
    (320, 111744), (322, 80064), (323, 80064), (326, 80064), (327, 80064), (328, 187840),
    (332, 414528), (333, 191808), (334, 191808), (335, 414528), (336, 142656), (338, 365376),
    (339, 45184), (340, 222720), (341, 142656), (343, 365376), (344, 45184), (345, 222720),
    (346, 187840), (347, 334464), (348, 3968), (349, 3968), (350, 146624), (374, 192861),
    (375, 290397), (376, 290397), (378, 229824), (379, 327360), (384, 229824), (386, 36963),
    (387, 327360), (389, 229824), (390, 36963), (392, 327360), (394, 229824), (398, 853632),
    (399, 426816), (402, 426816), (405, 853632), (406, 426816), (409, 426816), (412, 3034944),
    (413, 1613376), (414, 191808), (416, 2021184), (417, 599616), (418, 1007424), (420, 6049152),
    (421, 4293504), (422, 2537856), (423, 1009728), (424, 4533696), (425, 2778048), (426, 3018240),
    (427, 1509120), (428, 2934144), (429, 2160576), (430, 1387008), (431, 693504), (432, 1937856),
    (433, 1164288), (434, 941568), (435, 1361664), (436, 5481792), (437, 3652416), (438, 1823040),
    (440, 3892608), (441, 2063232), (442, 2303424), (443, 720576), (444, 5481792), (445, 3652416),
    (446, 1823040), (448, 3892608), (449, 2063232), (450, 2303424), (451, 720576), (452, 6087168),
    (453, 4241952), (454, 2396736), (455, 551520), (456, 4565376), (457, 2720160), (458, 3043584),
    (459, 1521792), (462, 456576), (463, 791040), (464, 791040), (465, 292480), (466, 536640),
    (467, 111744), (468, 937728), (469, 937728)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node9_checked : check (⟨[(280, 1)], 0⟩ :: ⟨[(290, 1)], 0⟩ :: ⟨[(250, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: rows) node9 = true :=
  by decide +kernel

private def node10 : Refutation 314 :=
  (.combination [
    (0, 14095760), (1, 2082456), (2, 2082456), (4, 1919892), (6, 1545660), (8, 1427550),
    (9, 605430), (16, 41850), (17, 41850), (18, 243660), (20, 243660), (21, 41850),
    (22, 41850), (23, 243660), (25, 41850), (26, 201810), (29, 201810), (33, 201810),
    (36, 201810), (41, 41850), (42, 41850), (45, 243660), (46, 243660), (48, 41850),
    (49, 41850), (52, 41850), (53, 41850), (54, 201810), (57, 201810), (63, 201810),
    (65, 201810), (67, 201810), (68, 201810), (71, 201810), (72, 201810), (73, 201810),
    (76, 201810), (78, 201810), (79, 201810), (80, 201810), (83, 201810), (86, 201810),
    (87, 201810), (91, 201810), (94, 1420110), (95, 652240), (98, 118110), (106, 164920),
    (108, 153483), (113, 164920), (114, 164920), (116, 93558), (119, 39370), (120, 39370),
    (122, 86180), (123, 39370), (127, 258478), (128, 258478), (129, 39370), (130, 39370),
    (132, 39370), (133, 258478), (134, 258478), (136, 39370), (137, 39370), (138, 179738),
    (142, 153483), (143, 153483), (145, 104995), (151, 35373), (153, 258478), (154, 153483),
    (157, 39370), (158, 39370), (160, 74743), (161, 39370), (163, 258478), (164, 258478),
    (165, 39370), (166, 39370), (167, 179738), (168, 39370), (170, 258478), (171, 258478),
    (172, 39370), (173, 39370), (174, 179738), (178, 6098940), (179, 159960), (180, 571020),
    (181, 456940), (182, 243660), (183, 12803310), (184, 2032980), (185, 1302000), (186, 243660),
    (187, 279310), (188, 6560778), (189, 624836), (190, 624836), (191, 312418), (192, 10493562),
    (193, 1919892), (194, 2082456), (196, 424514), (197, 14029970), (198, 2057724), (199, 1985554),
    (200, 227164), (201, 9553890), (202, 1081280), (203, 872030), (204, 373240), (205, 12445260),
    (206, 2032980), (207, 2280360), (209, 294500), (210, 201810), (211, 10249716), (212, 1919892),
    (213, 2082456), (215, 664516), (217, 12445260), (218, 2032980), (219, 2280360), (221, 238700),
    (222, 531650), (225, 10735920), (227, 1789320), (231, 334800), (234, 55800), (236, 1432200),
    (238, 238700), (245, 79980), (247, 274040), (249, 56544), (250, 49290), (251, 289292),
    (252, 56544), (253, 296980), (258, 39370), (261, 229710), (268, 8248), (269, 8248),
    (271, 83700), (280, 105834), (285, 187116), (289, 81282), (292, 28272), (293, 133267),
    (296, 28272), (297, 28272), (302, 123070), (303, 164920), (304, 123070), (305, 164920),
    (306, 78740), (309, 78740), (311, 243660), (313, 243660), (314, 201810), (315, 201810),
    (321, 201810), (322, 243660), (326, 41850), (329, 201810), (332, 243660), (335, 41850),
    (336, 201810), (341, 201810), (343, 243660), (345, 41850), (346, 201810), (351, 118110),
    (355, 118110), (356, 39370), (357, 39370), (359, 322400), (360, 164920), (362, 11437),
    (367, 157480), (371, 78740), (374, 415958), (375, 258478), (376, 93558), (378, 271593),
    (379, 153483), (381, 39370), (382, 39370), (384, 415958), (385, 104995), (387, 93558),
    (389, 415958), (391, 104995), (392, 258478), (394, 415958), (396, 104995), (398, 3746040),
    (399, 2687700), (400, 1629360), (401, 814680), (402, 2186430), (403, 1128090), (404, 626820),
    (405, 624836), (406, 312418), (409, 312418), (412, 5759676), (413, 3758502), (414, 1757328),
    (416, 3839784), (417, 1838610), (418, 1919892), (420, 6579232), (421, 4820842), (422, 3062452),
    (423, 1531226), (424, 4748672), (425, 2990282), (426, 2918112), (427, 1314716), (428, 1248680),
    (429, 749890), (430, 251100), (431, 125550), (432, 624340), (433, 125550), (436, 8131920),
    (437, 5851560), (438, 3571200), (439, 1290840), (440, 6098940), (441, 3818580), (442, 4065960),
    (443, 2032980), (444, 6247368), (445, 4164912), (446, 2082456), (448, 4327476), (449, 2245020),
    (450, 2407584), (451, 487692), (452, 8131920), (453, 5851560), (454, 3571200), (455, 1290840),
    (456, 6098940), (457, 3818580), (458, 4065960), (459, 2032980), (462, 714984), (463, 584970),
    (464, 753176), (465, 327360), (466, 436513), (467, 415090), (468, 1764768), (469, 754416)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node10_checked : check (⟨[(280, -1)], -1⟩ :: ⟨[(290, 1)], 0⟩ :: ⟨[(250, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: rows) node10 = true :=
  by decide +kernel

private def node8 : Refutation 314 :=
  .split 280 0 node9 node10

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node8_checked : check (⟨[(290, 1)], 0⟩ :: ⟨[(250, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: rows) node8 = true :=
  Bool.and_eq_true_iff.mpr ⟨node9_checked, node10_checked⟩

private def node11 : Refutation 314 :=
  (.combination [
    (0, 1375960624), (1, 209672316), (3, 190154976), (4, 146936688), (7, 151419252), (8, 52313004),
    (15, 10960116), (16, 10960116), (18, 28397784), (19, 28397784), (20, 10960116), (21, 10960116),
    (23, 28397784), (24, 10960116), (26, 10960116), (27, 10960116), (30, 28397784), (31, 28397784),
    (33, 10960116), (34, 10960116), (37, 10960116), (38, 10960116), (39, 17437668), (42, 17437668),
    (46, 17437668), (49, 17437668), (53, 17437668), (56, 17437668), (62, 17437668), (63, 17437668),
    (66, 17437668), (67, 17437668), (70, 17437668), (71, 17437668), (72, 17437668), (75, 17437668),
    (78, 17437668), (79, 17437668), (82, 17437668), (84, 17437668), (85, 17437668), (86, 17437668),
    (90, 17437668), (93, 137123910), (94, 72803348), (97, 16688796), (98, 1896210), (106, 16007780),
    (107, 16688796), (115, 26812352), (116, 16955885), (118, 6195002), (119, 6195002), (122, 6195002),
    (123, 17903990), (124, 17903990), (126, 10804572), (127, 681016), (128, 8091212), (129, 8091212),
    (130, 9306406), (131, 6195002), (132, 28708562), (133, 28708562), (135, 8091212), (136, 8091212),
    (137, 20110978), (141, 16688796), (142, 16688796), (143, 267089), (152, 16955885), (153, 16955885),
    (154, 9856467), (156, 6195002), (157, 6195002), (159, 6462091), (160, 6195002), (162, 28708562),
    (163, 18585006), (164, 8091212), (165, 8091212), (166, 9987422), (167, 6195002), (169, 28708562),
    (170, 28708562), (171, 8091212), (172, 8091212), (173, 20110978), (177, 611196768), (178, 51847800),
    (179, 33345552), (180, 85193352), (181, 83966702), (182, 1218898842), (183, 116085604), (184, 116085604),
    (185, 58042802), (186, 28397784), (187, 1348450542), (188, 203732256), (189, 112850274), (190, 28397784),
    (191, 1200681690), (192, 203732256), (193, 223249596), (194, 6788640), (195, 97076984), (196, 1354143067),
    (197, 212223492), (198, 187457387), (199, 22736960), (200, 1614332610), (201, 168856920), (202, 137123910),
    (203, 63273120), (204, 1448552472), (205, 203732256), (206, 197848032), (207, 28397784), (208, 90161704),
    (210, 1252093836), (211, 203732256), (212, 233432556), (214, 81303694), (215, 15773290), (216, 1252093836),
    (217, 203732256), (218, 233432556), (220, 81303694), (221, 15773290), (227, 1052006832), (229, 175334472),
    (231, 23536896), (233, 3922816), (242, 3922816), (243, 22001084), (247, 1226650), (253, 32580660),
    (254, 764892), (255, 6195002), (263, 36098540), (267, 2830412), (268, 2830412), (270, 21155340),
    (279, 11850474), (288, 9758670), (293, 3394320), (294, 13517876), (295, 3394320), (296, 3394320),
    (301, 33803864), (302, 28115234), (303, 44763980), (304, 44763980), (305, 12390004), (307, 12390004),
    (315, 28397784), (317, 17437668), (318, 28397784), (319, 17437668), (320, 17437668), (322, 28397784),
    (326, 10960116), (328, 17437668), (331, 28397784), (334, 10960116), (335, 17437668), (337, 28397784),
    (339, 10960116), (340, 17437668), (345, 17437668), (350, 16688796), (354, 16688796), (355, 6195002),
    (356, 9987422), (358, 22883798), (362, 10493794), (364, 3792420), (366, 42683998), (368, 19800200),
    (373, 53488570), (374, 10804572), (375, 30604772), (377, 33377592), (378, 16688796), (380, 6195002),
    (381, 9987422), (383, 39839683), (384, 267089), (386, 16955885), (387, 3792420), (388, 53488570),
    (390, 13915976), (391, 10804572), (393, 53488570), (394, 10123556), (395, 13648887), (397, 116085604),
    (398, 58042802), (401, 58042802), (404, 281014392), (405, 196561902), (406, 112109412), (407, 56054706),
    (408, 141778460), (409, 57325970), (410, 2542528), (411, 584042208), (412, 377339922), (413, 170637636),
    (415, 387098592), (416, 180396306), (417, 190154976), (419, 613407788), (420, 448687361), (421, 283966934),
    (422, 141983467), (423, 423921256), (424, 259200829), (425, 234434724), (426, 67685152), (427, 168856920),
    (428, 95006130), (429, 21155340), (430, 10577670), (431, 84428460), (432, 10577670), (434, 42310680),
    (435, 621005424), (436, 451555176), (437, 282104928), (438, 141052464), (439, 445670952), (440, 276220704),
    (441, 270336480), (442, 123399792), (443, 814929024), (444, 581496468), (445, 348063912), (446, 114631356),
    (447, 611196768), (448, 377764212), (449, 407464512), (450, 203732256), (451, 814929024), (452, 581496468),
    (453, 348063912), (454, 114631356), (455, 611196768), (456, 377764212), (457, 407464512), (458, 203732256),
    (461, 89217604), (462, 76241916), (463, 73444314), (464, 56006646), (465, 51281582), (466, 51930558),
    (467, 94472145), (468, 173923684)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node11_checked : check (⟨[(290, -1)], -1⟩ :: ⟨[(250, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: rows) node11 = true :=
  by decide +kernel

private def node7 : Refutation 314 :=
  .split 290 0 node8 node11

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node7_checked : check (⟨[(250, 1)], 0⟩ :: ⟨[(224, 1)], 24⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: rows) node7 = true :=
  Bool.and_eq_true_iff.mpr ⟨node8_checked, node11_checked⟩

private def node12 : Refutation 314 :=
  (.combination [
    (0, 2411472), (2, 16968), (6, 405048), (7, 202524), (12, 8484), (18, 16968),
    (23, 16968), (30, 16968), (37, 8484), (44, 16968), (51, 8484), (57, 16968),
    (64, 8484), (65, 8484), (66, 8484), (67, 8484), (68, 8484), (70, 8484),
    (71, 8484), (74, 8484), (75, 8484), (76, 8484), (77, 8484), (78, 8484),
    (81, 8484), (82, 8484), (83, 8484), (84, 8484), (85, 8484), (89, 8484),
    (91, 8484), (92, 405048), (93, 208152), (94, 5040), (96, 33600), (100, 5040),
    (107, 5040), (111, 6916), (112, 1876), (118, 5040), (122, 6916), (123, 1876),
    (128, 5040), (131, 4704), (132, 4704), (134, 28896), (135, 33936), (137, 23856),
    (138, 23856), (140, 4704), (141, 4704), (145, 2121), (146, 7161), (150, 2121),
    (151, 4704), (152, 4704), (155, 28896), (156, 33936), (159, 21735), (160, 23856),
    (161, 4704), (162, 4704), (163, 28896), (164, 33936), (166, 21735), (167, 23856),
    (168, 4704), (169, 4704), (170, 33936), (171, 37296), (172, 5040), (176, 1831200),
    (178, 202524), (179, 194775), (180, 202524), (181, 4253004), (182, 405048), (183, 405048),
    (184, 202524), (185, 202524), (186, 4253004), (187, 405048), (188, 405048), (189, 202524),
    (190, 4253004), (191, 405048), (192, 422016), (193, 194040), (194, 309960), (195, 4333140),
    (196, 430500), (197, 434280), (198, 194040), (199, 4361175), (200, 430500), (201, 398685),
    (202, 194040), (203, 4333140), (204, 430500), (205, 434280), (206, 194040), (207, 309960),
    (209, 4333140), (210, 430500), (211, 434280), (212, 194040), (213, 309960), (215, 4345668),
    (216, 430500), (217, 436872), (218, 194040), (219, 294840), (224, 1215144), (225, 202524),
    (227, 1215144), (228, 202524), (251, 68460), (252, 68460), (253, 57855), (269, 21210),
    (275, 3312), (276, 5628), (277, 7749), (280, 8400), (281, 8400), (284, 8400),
    (286, 5040), (287, 8484), (288, 5040), (290, 5040), (292, 5040), (294, 5904),
    (295, 864), (296, 1680), (300, 98952), (301, 98952), (302, 98952), (303, 83832),
    (331, 8484), (332, 8484), (334, 8484), (339, 8484), (344, 8484), (349, 38640),
    (350, 3164), (351, 3164), (352, 336), (353, 38640), (354, 10080), (355, 10080),
    (356, 12201), (357, 45556), (358, 6916), (359, 2212), (360, 2212), (361, 31724),
    (363, 33936), (364, 33936), (365, 45556), (366, 2212), (367, 6916), (368, 2212),
    (369, 31724), (370, 33936), (371, 33936), (372, 72240), (373, 2828), (374, 2828),
    (376, 45465), (377, 4704), (378, 26775), (379, 31815), (380, 31815), (382, 72240),
    (385, 2828), (387, 72240), (390, 2828), (392, 75600), (396, 405048), (397, 202524),
    (400, 202524), (403, 405048), (404, 202524), (407, 202524), (410, 438984), (411, 219492),
    (414, 227976), (415, 8484), (416, 16968), (418, 557760), (419, 317520), (420, 77280),
    (421, 31080), (422, 321300), (423, 81060), (424, 84840), (425, 42420), (426, 430500),
    (427, 225855), (428, 21210), (429, 10605), (430, 215250), (431, 10605), (433, 42420),
    (434, 557760), (435, 317520), (436, 77280), (437, 31080), (438, 321300), (439, 81060),
    (440, 84840), (441, 42420), (442, 557760), (443, 317520), (444, 77280), (445, 31080),
    (446, 321300), (447, 81060), (448, 84840), (449, 42420), (450, 537888), (451, 295056),
    (452, 52224), (453, 3432), (454, 304740), (455, 61908), (456, 71592), (457, 42420),
    (460, 95088), (461, 120540), (462, 120540), (463, 118692), (464, 15120), (465, 225393),
    (466, 223272), (467, 223272), (468, 12264)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node12_checked : check (⟨[(250, -1)], -1⟩ :: ⟨[(224, 1)], 24⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: rows) node12 = true :=
  by decide +kernel

private def node6 : Refutation 314 :=
  .split 250 0 node7 node12

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node6_checked : check (⟨[(224, 1)], 24⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: rows) node6 = true :=
  Bool.and_eq_true_iff.mpr ⟨node7_checked, node12_checked⟩

private def node13 : Refutation 314 :=
  (.combination [
    (0, 5998865), (1, 11382060), (2, 729540), (3, 729540), (5, 8677005), (6, 2395230),
    (7, 83205), (8, 27735), (12, 1492710), (13, 1060830), (14, 1144035), (17, 61010),
    (18, 1005360), (19, 1088565), (24, 977625), (25, 1060830), (28, 2414865), (31, 922155),
    (32, 1005360), (35, 2414865), (38, 977625), (39, 1060830), (42, 2414865), (45, 922155),
    (46, 1005360), (49, 2414865), (51, 1520445), (54, 1437240), (57, 1575915), (59, 1492710),
    (64, 515085), (65, 492890), (66, 520625), (67, 487350), (69, 492890), (70, 515085),
    (71, 83205), (73, 459615), (74, 404145), (76, 492890), (77, 515085), (78, 83205),
    (80, 459615), (81, 404145), (83, 515085), (84, 492890), (86, 83205), (88, 520625),
    (91, 5728155), (92, 2512335), (94, 1447420), (102, 1447420), (105, 1554890), (107, 1447420),
    (109, 107470), (112, 1447420), (113, 1554890), (114, 1554890), (119, 1447420), (123, 1447420),
    (124, 1554890), (125, 1554890), (128, 1447420), (130, 1554890), (131, 1554890), (133, 78165),
    (134, 78165), (135, 3080475), (136, 78165), (137, 78165), (139, 1554890), (140, 1554890),
    (143, 107470), (146, 107470), (148, 2894840), (150, 1554890), (151, 1554890), (157, 3002310),
    (158, 107470), (160, 1554890), (161, 1554890), (164, 3002310), (165, 107470), (167, 1554890),
    (168, 1554890), (169, 78165), (170, 78165), (171, 3080475), (172, 78165), (173, 78165),
    (175, 26168890), (176, 5494515), (178, 5660925), (179, 5577720), (180, 57865815), (181, 5910540),
    (182, 5728155), (183, 2590500), (184, 5577720), (185, 57865815), (186, 5910540), (187, 5728155),
    (188, 2590500), (189, 73555725), (190, 13238340), (191, 10392825), (192, 928140), (193, 2746830),
    (194, 69647679), (195, 10514766), (196, 10392825), (197, 742505), (198, 62285280), (199, 10388670),
    (200, 6050565), (201, 933180), (202, 70085775), (203, 10471875), (204, 10392825), (205, 849975),
    (206, 2590500), (208, 70085775), (209, 10471875), (210, 10392825), (211, 849975), (212, 2590500),
    (214, 70502655), (215, 10405290), (216, 10410195), (217, 916560), (219, 2746830), (228, 1901070),
    (231, 316845), (232, 6471450), (235, 1078575), (254, 166410), (256, 166410), (265, 97502),
    (266, 36492), (267, 49930), (268, 1471685), (269, 105400), (271, 105400), (273, 61010),
    (277, 1985100), (278, 761730), (281, 2820810), (284, 2059080), (288, 162081), (293, 5790),
    (294, 5790), (300, 195270), (301, 195270), (302, 101985), (303, 1534760), (304, 1701170),
    (305, 1617965), (306, 1617965), (307, 110940), (309, 110940), (310, 166410), (312, 570555),
    (314, 110940), (316, 166410), (317, 570555), (319, 2581275), (320, 2581275), (321, 2520265),
    (322, 110940), (323, 2581275), (324, 2581275), (325, 3151830), (329, 3151830), (330, 520625),
    (331, 520625), (332, 3101900), (333, 465155), (335, 3046430), (336, 166410), (337, 2581275),
    (338, 465155), (340, 3046430), (341, 166410), (342, 2581275), (343, 570555), (344, 570555),
    (362, 78165), (369, 78165), (371, 185635), (372, 1554890), (373, 1554890), (376, 1554890),
    (378, 107470), (379, 107470), (380, 107470), (381, 107470), (384, 1554890), (385, 78165),
    (386, 107470), (389, 1554890), (390, 78165), (391, 185635), (395, 7369620), (396, 4231965),
    (397, 1094310), (398, 547155), (399, 4049580), (400, 911925), (401, 729540), (402, 7369620),
    (403, 4231965), (404, 1094310), (405, 547155), (406, 4049580), (407, 911925), (408, 729540),
    (409, 36002460), (410, 26537775), (411, 17073090), (412, 8536545), (413, 23692260), (414, 14227575),
    (415, 11382060), (417, 36143784), (418, 26655545), (419, 17167306), (420, 8907815), (421, 26371523),
    (422, 16883284), (423, 16599262), (424, 7569506), (425, 18603180), (426, 13485795), (427, 8368410),
    (428, 4184205), (429, 10619375), (430, 5501990), (431, 2635570), (433, 36471450), (434, 26928600),
    (435, 17385750), (436, 8692875), (437, 26849550), (438, 17306700), (439, 17227650), (440, 8455725),
    (441, 36471450), (442, 26928600), (443, 17385750), (444, 8692875), (445, 26849550), (446, 17306700),
    (447, 17227650), (448, 8455725), (449, 35938770), (450, 26445135), (451, 16951500), (452, 8374425),
    (453, 26450040), (454, 16956405), (455, 16961310), (456, 8389140), (459, 10657920), (460, 7199880),
    (461, 7199880), (462, 3703970), (463, 1788530), (464, 174700), (465, 4707635), (466, 4707635)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node13_checked : check (⟨[(224, -1)], -25⟩ :: ⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: rows) node13 = true :=
  by decide +kernel

private def node5 : Refutation 314 :=
  .split 224 24 node6 node13

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node5_checked : check (⟨[(255, 1)], 0⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: rows) node5 = true :=
  Bool.and_eq_true_iff.mpr ⟨node6_checked, node13_checked⟩

private def node14 : Refutation 314 :=
  (.combination [
    (0, 125763), (4, 7356), (5, 3672), (10, 1875), (12, 614), (13, 614),
    (16, 5259), (17, 614), (18, 614), (19, 614), (20, 614), (21, 5259),
    (23, 614), (24, 614), (26, 614), (28, 5259), (35, 2535), (37, 614),
    (38, 614), (40, 614), (42, 5259), (49, 2535), (51, 6), (52, 614),
    (54, 6), (55, 4651), (62, 2535), (63, 2770), (64, 2770), (65, 2770),
    (66, 2770), (68, 2770), (69, 2770), (70, 660), (71, 660), (72, 2110),
    (73, 2110), (74, 1215), (75, 2770), (76, 2770), (77, 660), (78, 660),
    (79, 2110), (80, 2110), (81, 1215), (82, 2770), (83, 2770), (84, 660),
    (86, 660), (87, 2110), (88, 1215), (90, 7356), (91, 3522), (93, 2404),
    (97, 79), (98, 206), (99, 206), (100, 362), (101, 1836), (104, 2485),
    (106, 2610), (109, 206), (110, 206), (111, 2198), (112, 2757), (113, 2485),
    (118, 2610), (120, 206), (121, 206), (122, 2198), (123, 2757), (124, 2485),
    (127, 2610), (129, 2691), (130, 2963), (134, 5367), (138, 2770), (139, 2770),
    (143, 235), (144, 235), (147, 5409), (148, 156), (149, 2770), (150, 2770),
    (153, 235), (154, 235), (156, 5409), (158, 156), (159, 2770), (160, 2770),
    (161, 235), (162, 235), (163, 5409), (165, 156), (166, 2884), (167, 2770),
    (168, 235), (169, 235), (170, 5409), (173, 156), (174, 34959), (175, 5514),
    (177, 5514), (178, 5514), (179, 77238), (180, 7356), (181, 7356), (182, 3678),
    (183, 5514), (184, 77238), (185, 7356), (186, 7356), (187, 3678), (188, 94194),
    (189, 13785), (190, 16245), (192, 3678), (193, 99585), (194, 15666), (195, 15666),
    (196, 621), (197, 86964), (198, 15666), (199, 6651), (200, 621), (201, 99585),
    (202, 15666), (203, 15666), (204, 621), (205, 4227), (207, 99585), (208, 15666),
    (209, 15666), (210, 621), (211, 4227), (213, 95595), (214, 15666), (215, 16008),
    (216, 13), (217, 1803), (218, 2424), (227, 7212), (230, 1202), (231, 7212),
    (234, 1202), (237, 22068), (238, 3678), (262, 2149), (263, 2757), (267, 3606),
    (273, 380), (280, 1222), (283, 1222), (284, 272), (293, 114), (308, 614),
    (309, 614), (313, 614), (315, 614), (318, 608), (319, 608), (321, 614),
    (328, 1509), (329, 2110), (330, 2110), (331, 1509), (332, 2110), (334, 1509),
    (337, 2110), (339, 1509), (342, 2110), (343, 1509), (354, 314), (362, 314),
    (369, 314), (370, 287), (371, 2485), (372, 2485), (373, 314), (374, 601),
    (375, 2643), (380, 601), (383, 2643), (385, 601), (388, 2643), (390, 715),
    (391, 114), (392, 114), (394, 7356), (395, 3678), (398, 3678), (401, 7356),
    (402, 3678), (405, 3678), (408, 64164), (409, 47919), (410, 31674), (411, 15429),
    (412, 50379), (413, 34134), (414, 36594), (415, 22809), (416, 58938), (417, 43893),
    (418, 28848), (419, 14424), (420, 43893), (421, 28848), (422, 28848), (423, 14424),
    (424, 22878), (425, 16848), (426, 10818), (427, 5409), (428, 11439), (429, 5409),
    (432, 58938), (433, 43893), (434, 28848), (435, 14424), (436, 43893), (437, 28848),
    (438, 28848), (439, 14424), (440, 58938), (441, 43893), (442, 28848), (443, 14424),
    (444, 43893), (445, 28848), (446, 28848), (447, 14424), (448, 60306), (449, 44311),
    (450, 28316), (451, 12334), (452, 45033), (453, 29038), (454, 29760), (455, 15640),
    (458, 3678), (459, 10544), (460, 10544), (461, 6010), (462, 5307), (463, 1842),
    (464, 9900), (465, 9900)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node14_checked : check (⟨[(255, -1)], -1⟩ :: ⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: rows) node14 = true :=
  by decide +kernel

private def node4 : Refutation 314 :=
  .split 255 0 node5 node14

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node4_checked : check (⟨[(245, 1)], 0⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: rows) node4 = true :=
  Bool.and_eq_true_iff.mpr ⟨node5_checked, node14_checked⟩

private def node15 : Refutation 314 :=
  (.combination [
    (0, 1858236310), (1, 12719616), (3, 170103150), (4, 71685918), (7, 4875708), (10, 8363340),
    (11, 16402872), (12, 16402872), (13, 3690318), (15, 13770054), (16, 16402872), (17, 16402872),
    (18, 3690318), (20, 13770054), (22, 7836846), (23, 7836846), (26, 328320), (27, 328320),
    (29, 7836846), (30, 7836846), (32, 18961368), (36, 16402872), (37, 16402872), (40, 4018638),
    (41, 13770054), (43, 16402872), (44, 16402872), (47, 22651686), (48, 12915240), (50, 7508526),
    (51, 7508526), (53, 18633048), (55, 11124522), (57, 11124522), (62, 5730522), (63, 5730522),
    (64, 5730522), (65, 5730522), (67, 854814), (68, 854814), (71, 854814), (72, 854814),
    (74, 5730522), (75, 5730522), (76, 4875708), (77, 4875708), (78, 854814), (79, 854814),
    (81, 854814), (82, 854814), (86, 854814), (87, 2761182), (89, 172038798), (90, 65162508),
    (92, 524238), (100, 524238), (103, 524238), (105, 524238), (111, 524238), (112, 524238),
    (114, 4811526), (115, 4811526), (117, 5335764), (118, 4811526), (121, 524238), (122, 524238),
    (123, 524238), (126, 524238), (128, 524238), (129, 524238), (131, 4811526), (132, 4811526),
    (133, 5860002), (134, 4811526), (137, 524238), (138, 524238), (146, 1048476), (148, 524238),
    (149, 524238), (152, 4811526), (153, 4811526), (155, 5860002), (156, 4811526), (158, 524238),
    (159, 524238), (162, 1048476), (165, 524238), (166, 524238), (167, 4811526), (168, 4811526),
    (169, 5860002), (170, 4811526), (173, 712128156), (174, 120894534), (176, 120894534), (177, 51810216),
    (178, 681341136), (179, 71400864), (180, 63451104), (181, 29340624), (182, 120894534), (183, 1672696004),
    (184, 182735708), (185, 172038798), (186, 69974034), (187, 1692751176), (188, 147577572), (189, 173611512),
    (190, 69449796), (191, 79597086), (192, 1658826225), (193, 192733920), (194, 176869575), (195, 64638270),
    (196, 1677255012), (197, 187294716), (198, 172038798), (199, 68264406), (200, 1661997636), (201, 172667592),
    (202, 173611512), (203, 69449796), (204, 32520528), (206, 1658826225), (207, 192733920), (208, 176869575),
    (209, 64638270), (210, 69974034), (212, 1659535236), (213, 172667592), (214, 174103992), (215, 69121476),
    (216, 1589952), (217, 78007134), (220, 3775680), (222, 629280), (226, 50765904), (229, 8460984),
    (232, 612388584), (233, 102064764), (235, 397526616), (237, 66254436), (243, 47076558), (256, 3179904),
    (258, 25460250), (260, 25460250), (263, 1813068), (264, 1813068), (266, 1709628), (269, 1813068),
    (270, 1813068), (275, 11752698), (279, 22469592), (284, 17355960), (291, 164160), (292, 164160),
    (294, 3258063), (296, 3258063), (298, 7911168), (300, 7911168), (301, 55207788), (302, 50396262),
    (303, 28388502), (304, 55207788), (306, 13441734), (308, 13441734), (310, 526494), (317, 13770054),
    (318, 328320), (320, 18633048), (321, 32403102), (322, 18961368), (323, 19487862), (325, 9751416),
    (327, 30496734), (328, 10606230), (329, 854814), (330, 30496734), (331, 854814), (333, 17055000),
    (335, 16200186), (336, 854814), (337, 9751416), (338, 30496734), (339, 9751416), (340, 29641920),
    (341, 854814), (342, 16726680), (351, 4811526), (354, 4287288), (367, 4811526), (369, 4811526),
    (370, 524238), (371, 524238), (374, 524238), (376, 4811526), (379, 4811526), (382, 524238),
    (387, 524238), (388, 4811526), (389, 4811526), (393, 77760672), (394, 43650192), (395, 9539712),
    (396, 4769856), (397, 38880336), (398, 4769856), (400, 268310988), (401, 166246224), (402, 64181460),
    (403, 32090730), (404, 155549314), (405, 53484550), (406, 42787640), (407, 173611512), (408, 86805756),
    (410, 34711920), (411, 95483736), (412, 8677980), (413, 17355960), (414, 8677980), (415, 319648680),
    (416, 207417375), (417, 95186070), (418, 47593035), (419, 191553030), (420, 79321725), (421, 63457380),
    (423, 278568756), (424, 174794364), (425, 71019972), (426, 35509986), (427, 161248074), (428, 57473682),
    (429, 43927392), (431, 273971592), (432, 169809876), (433, 65648160), (434, 30936240), (435, 170753796),
    (436, 66592080), (437, 67536000), (438, 33768000), (439, 319648680), (440, 207417375), (441, 95186070),
    (442, 47593035), (443, 191553030), (444, 79321725), (445, 63457380), (447, 275941512), (448, 170958996),
    (449, 65976480), (450, 30115440), (451, 172395396), (452, 67412880), (453, 68849280), (454, 34424640),
    (456, 14539576), (457, 123879630), (458, 45139134), (459, 116465868), (460, 16114926), (461, 51668502),
    (462, 51144264), (463, 27123942), (464, 52716978)])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node15_checked : check (⟨[(245, -1)], -1⟩ :: ⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: rows) node15 = true :=
  by decide +kernel

private def node3 : Refutation 314 :=
  .split 245 0 node4 node15

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
-- Replay one leaf or join already checked branches.
private theorem node3_checked : check (⟨[(235, 1)], 0⟩ :: ⟨[(224, 1)], 25⟩ :: rows) node3 = true :=
  Bool.and_eq_true_iff.mpr ⟨node4_checked, node15_checked⟩

private def node16 : Refutation 314 :=
  (.combination [
    (0, 124430596), (2, 10752120), (3, 5231400), (7, 358920), (9, 509040), (10, 920120),
    (11, 920120), (13, 272640), (14, 1004880), (15, 920120), (16, 920120), (18, 272640),
    (19, 1004880), (21, 920120), (22, 920120), (25, 287040), (26, 1004880), (28, 372560),
    (29, 920120), (32, 301440), (33, 140400), (35, 288560), (36, 288560), (39, 14400),
    (40, 14400), (42, 288560), (43, 288560), (45, 576360), (49, 274160), (50, 274160),
    (52, 561960), (54, 287800), (56, 287800), (61, 593800), (62, 593800), (63, 593800),
    (64, 593800), (66, 593800), (67, 593800), (68, 276880), (69, 276880), (70, 316920),
    (71, 316920), (73, 234880), (74, 234880), (77, 234880), (78, 234880), (80, 234880),
    (81, 234880), (85, 234880), (88, 11206128), (89, 4488072), (102, 97344), (105, 97344),
    (106, 97344), (109, 97344), (111, 97344), (112, 97344), (115, 97344), (122, 97344),
    (123, 247776), (124, 247776), (125, 247776), (126, 247776), (129, 97344), (130, 247776),
    (131, 247776), (132, 247776), (134, 345120), (136, 97344), (137, 97344), (140, 97344),
    (143, 97344), (147, 97344), (148, 97344), (150, 97344), (153, 97344), (157, 97344),
    (158, 97344), (159, 247776), (160, 247776), (161, 345120), (162, 345120), (164, 97344),
    (165, 97344), (166, 247776), (167, 247776), (168, 345120), (170, 345120), (172, 47082600),
    (173, 7991760), (175, 7991760), (176, 7991760), (177, 110664680), (178, 12303440), (179, 11498160),
    (180, 4541160), (181, 2880600), (182, 109859400), (183, 10462800), (184, 10462800), (185, 5231400),
    (186, 111817296), (187, 9929640), (188, 11303472), (189, 4735848), (190, 5231400), (191, 109632915),
    (192, 12921780), (193, 11789355), (194, 4196040), (195, 110894760), (196, 12533520), (197, 11498160),
    (198, 4454880), (199, 109632915), (200, 12921780), (201, 11789355), (202, 4196040), (203, 4541160),
    (205, 36380880), (206, 4478520), (207, 4519920), (208, 1052040), (209, 1742280), (211, 109544400),
    (212, 11456760), (213, 11519760), (214, 4526760), (216, 5231400), (222, 165600), (224, 27600),
    (227, 41742000), (228, 6957000), (229, 3623760), (232, 603960), (233, 27166896), (236, 4527816),
    (243, 3489120), (254, 1177740), (256, 1725300), (262, 129420), (263, 129420), (265, 86280),
    (266, 129420), (267, 129420), (274, 703584), (281, 1138320), (283, 915888), (290, 7200),
    (291, 7200), (293, 291195), (294, 291195), (300, 3503688), (301, 3255912), (302, 3503688),
    (303, 1633872), (306, 547560), (307, 547560), (310, 990480), (313, 990480), (314, 220480),
    (316, 14400), (317, 1004880), (319, 561960), (320, 576360), (321, 1566840), (322, 796840),
    (325, 717840), (326, 2022960), (327, 316920), (328, 952720), (329, 2022960), (330, 316920),
    (331, 717840), (332, 2022960), (333, 635800), (334, 1706040), (335, 234880), (337, 1032480),
    (339, 797600), (340, 234880), (341, 1018080), (343, 82040), (344, 221240), (351, 247776),
    (357, 97344), (358, 97344), (359, 345120), (361, 247776), (368, 247776), (373, 97344),
    (376, 345120), (377, 97344), (381, 97344), (382, 345120), (383, 345120), (386, 97344),
    (388, 345120), (391, 97344), (392, 18745680), (393, 11788680), (394, 4831680), (395, 2415840),
    (396, 10983400), (397, 4026400), (398, 3221120), (399, 10462800), (400, 5231400), (403, 5231400),
    (406, 11303472), (407, 5651736), (409, 1831776), (410, 6109680), (411, 457944), (412, 915888),
    (413, 457944), (414, 21981180), (415, 14387865), (416, 6794550), (417, 3397275), (418, 13255440),
    (419, 5662125), (420, 4529700), (422, 19263360), (423, 12220080), (424, 5176800), (425, 2588400),
    (426, 11271000), (427, 4227720), (428, 3278640), (430, 21981180), (431, 14387865), (432, 6794550),
    (433, 3397275), (434, 13255440), (435, 5662125), (436, 4529700), (438, 11601840), (439, 8133960),
    (440, 4666080), (441, 2250240), (442, 8175360), (443, 4707480), (444, 4748880), (445, 2374440),
    (446, 18666480), (447, 11673480), (448, 4680480), (449, 2214240), (450, 11736480), (451, 4743480),
    (452, 4806480), (453, 2403240), (454, 864220), (456, 6384120), (457, 7675440), (458, 2501360),
    (459, 524200), (460, 3311712), (461, 3409056), (462, 3409056), (463, 1444632)])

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
    (0, 434578270), (1, 515782260), (2, 272122620), (3, 19745880), (4, 6581960), (8, 78287020),
    (9, 43900920), (10, 63646800), (13, 19745880), (14, 30737000), (15, 50482880), (20, 24155040),
    (21, 43900920), (27, 10991120), (28, 30737000), (31, 4409160), (34, 24155040), (35, 43900920),
    (41, 10991120), (42, 30737000), (45, 4409160), (49, 24155040), (53, 13163920), (54, 6581960),
    (60, 54131980), (61, 54131980), (62, 60713940), (63, 47550020), (65, 54131980), (66, 54131980),
    (67, 36097110), (68, 16351230), (69, 24616830), (70, 11452910), (72, 54131980), (73, 54131980),
    (74, 36097110), (75, 16351230), (76, 24616830), (77, 11452910), (79, 54131980), (80, 54131980),
    (81, 18848690), (82, 897190), (84, 41865250), (87, 482808900), (88, 122839710), (90, 113342250),
    (93, 25872630), (98, 113342250), (101, 105805140), (103, 113342250), (108, 113342250), (109, 54059880),
    (110, 105805140), (115, 113342250), (119, 113342250), (120, 54059880), (121, 105805140), (124, 113342250),
    (126, 54059880), (127, 54059880), (128, 51745260), (129, 59282370), (130, 59282370), (131, 226684500),
    (132, 59282370), (133, 59282370), (134, 51745260), (135, 79932510), (136, 79932510), (140, 33409740),
    (141, 33409740), (143, 80014515), (144, 146669985), (145, 59282370), (146, 79932510), (147, 79932510),
    (150, 33409740), (151, 33409740), (153, 226684500), (155, 59282370), (156, 79932510), (157, 79932510),
    (158, 33409740), (159, 33409740), (160, 226684500), (162, 59282370), (163, 79932510), (164, 79932510),
    (165, 33409740), (166, 33409740), (167, 226684500), (171, 1956160710), (172, 384079500), (174, 423571260),
    (175, 403825380), (176, 5069493450), (177, 482808900), (178, 482808900), (179, 241404450), (180, 403825380),
    (181, 5069493450), (182, 482808900), (183, 482808900), (184, 241404450), (185, 6118002030), (186, 515782260),
    (187, 696733800), (188, 187344570), (189, 300686820), (190, 4865833314), (191, 788721186), (192, 722606430),
    (193, 29712165), (194, 5038261305), (195, 717669960), (196, 462594195), (197, 129472560), (198, 5337988110),
    (199, 737415840), (200, 722606430), (201, 109726680), (202, 223068930), (204, 5337988110), (205, 737415840),
    (206, 722606430), (207, 109726680), (208, 223068930), (210, 5337988110), (211, 737415840), (212, 722606430),
    (213, 109726680), (214, 167048700), (215, 107765490), (224, 219489480), (227, 36581580), (228, 219489480),
    (231, 36581580), (250, 39491760), (252, 39491760), (260, 4409160), (261, 36847662), (262, 17101782),
    (263, 6581960), (264, 93596370), (265, 19745880), (267, 19745880), (269, 19745880), (273, 4274970),
    (277, 122929170), (280, 122929170), (282, 144149880), (284, 65556831), (299, 147897540), (300, 128106930),
    (301, 167643420), (302, 167643420), (303, 26327840), (305, 26327840), (306, 39491760), (308, 50944670),
    (310, 26327840), (312, 39491760), (313, 50944670), (315, 43900920), (316, 43900920), (317, 24155040),
    (318, 30737000), (319, 43900920), (320, 43900920), (321, 92348130), (325, 196065800), (326, 44362710),
    (327, 44362710), (328, 189483840), (329, 31198790), (331, 176319920), (332, 36994300), (333, 145121130),
    (334, 31198790), (336, 176319920), (337, 36994300), (338, 145121130), (339, 48447210), (340, 156574040),
    (341, 2497460), (342, 2497460), (343, 103717670), (351, 7537110), (358, 59282370), (359, 7537110),
    (365, 59282370), (366, 7537110), (368, 54059880), (369, 54059880), (372, 54059880), (380, 54059880),
    (385, 54059880), (391, 482808900), (392, 241404450), (395, 241404450), (398, 482808900), (399, 241404450),
    (402, 241404450), (405, 797968500), (406, 432729150), (407, 67489800), (408, 322044660), (409, 469530810),
    (410, 104291460), (411, 141093120), (413, 2318811744), (414, 1691474310), (415, 1064136876), (416, 663182100),
    (417, 1559802723), (418, 932465289), (419, 800793702), (420, 71496846), (421, 1073541420), (422, 740419785),
    (423, 407298150), (424, 203649075), (425, 578940390), (426, 245818755), (427, 84339360), (429, 2232065640),
    (430, 1619185890), (431, 1006306140), (432, 503153070), (433, 1604376480), (434, 991496730), (435, 976687320),
    (436, 458724840), (437, 2232065640), (438, 1619185890), (439, 1006306140), (440, 503153070), (441, 1604376480),
    (442, 991496730), (443, 976687320), (444, 458724840), (445, 2232065640), (446, 1619185890), (447, 1006306140),
    (448, 503153070), (449, 1604376480), (450, 991496730), (451, 976687320), (452, 458724840), (455, 254587200),
    (456, 437074400), (457, 437074400), (458, 231613900), (459, 204534540), (460, 59237640), (461, 352190790),
    (462, 352190790)])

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
  | false => {0, 1, 2, 4}
  | true => {7, 11, 13, 15}

private def exposures : List (Bool × Q9MonochromaticProfiles.Mask) := [(false, 0), (false, 1), (false, 2), (false, 4), (true, 11), (true, 15), (true, 13), (true, 7)]

private def columns : Vector Q9ProfileRows.Variable 314 :=
  ⟨profileColumns layout exposures, by decide +kernel⟩

private def specs : List Spec := [
  .chosenSum false true,
  .oppositeSum false true,
  .freeSum false true,
  .edgeSum false 0 true,
  .edgeSum false 1 false,
  .edgeSum false 2 false,
  .edgeSum false 3 true,
  .edgeSum false 3 false,
  .chosenDegree false 0 false,
  .oppositeDegree false 0 true,
  .edgeTarget false 0 1,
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
  .oppositeDegree false 2 false,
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
  .edgeTarget false 6 0,
  .edgeTarget false 6 3,
  .chosenDegree false 7 true,
  .oppositeDegree false 7 true,
  .oppositeDegree false 7 false,
  .edgeSource false 7 0,
  .edgeSource false 7 1,
  .edgeSource false 7 2,
  .edgeTarget false 7 3,
  .chosenDegree false 8 true,
  .oppositeDegree false 8 false,
  .chosenDegree false 9 true,
  .oppositeDegree false 9 false,
  .edgeSource false 9 0,
  .chosenDegree false 10 true,
  .oppositeDegree false 10 false,
  .chosenDegree false 11 true,
  .oppositeDegree false 11 false,
  .edgeSource false 11 0,
  .edgeSource false 11 1,
  .edgeSource false 11 3,
  .chosenDegree false 12 true,
  .oppositeDegree false 12 false,
  .chosenDegree false 13 true,
  .oppositeDegree false 13 false,
  .edgeSource false 13 0,
  .edgeSource false 13 2,
  .edgeSource false 13 3,
  .chosenDegree false 14 true,
  .oppositeDegree false 14 false,
  .chosenDegree false 15 true,
  .oppositeDegree false 15 true,
  .oppositeDegree false 15 false,
  .edgeSource false 15 0,
  .edgeSource false 15 3,
  .edgeTarget false 15 3,
  .chosenSum true true,
  .oppositeSum true true,
  .freeSum true true,
  .edgeSum true 0 true,
  .edgeSum true 0 false,
  .edgeSum true 2 false,
  .edgeSum true 3 true,
  .edgeSum true 3 false,
  .chosenDegree true 0 true,
  .oppositeDegree true 0 false,
  .edgeSource true 0 0,
  .edgeTarget true 0 0,
  .edgeSource true 0 1,
  .edgeSource true 0 2,
  .edgeSource true 0 3,
  .chosenDegree true 1 true,
  .edgeTarget true 1 0,
  .edgeSource true 1 1,
  .edgeSource true 1 3,
  .chosenDegree true 2 true,
  .oppositeDegree true 2 false,
  .edgeSource true 2 0,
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
  .chosenDegree true 5 false,
  .oppositeDegree true 5 true,
  .edgeTarget true 5 0,
  .edgeTarget true 5 2,
  .chosenDegree true 6 true,
  .oppositeDegree true 6 false,
  .edgeSource true 6 3,
  .chosenDegree true 7 false,
  .oppositeDegree true 7 true,
  .edgeTarget true 7 0,
  .edgeTarget true 7 1,
  .edgeTarget true 7 2,
  .edgeTarget true 7 3,
  .chosenDegree true 8 true,
  .oppositeDegree true 8 false,
  .edgeSource true 8 1,
  .edgeSource true 8 2,
  .chosenDegree true 9 true,
  .chosenDegree true 9 false,
  .oppositeDegree true 9 true,
  .oppositeDegree true 9 false,
  .edgeSource true 9 0,
  .edgeTarget true 9 0,
  .edgeTarget true 9 3,
  .chosenDegree true 10 true,
  .oppositeDegree true 10 false,
  .edgeSource true 10 2,
  .chosenDegree true 11 true,
  .chosenDegree true 11 false,
  .oppositeDegree true 11 true,
  .oppositeDegree true 11 false,
  .edgeTarget true 11 0,
  .edgeTarget true 11 1,
  .edgeTarget true 11 3,
  .chosenDegree true 12 true,
  .oppositeDegree true 12 false,
  .chosenDegree true 13 false,
  .oppositeDegree true 13 true,
  .edgeTarget true 13 0,
  .edgeTarget true 13 2,
  .edgeTarget true 13 3,
  .chosenDegree true 14 true,
  .oppositeDegree true 14 false,
  .chosenDegree true 15 false,
  .oppositeDegree true 15 true,
  .edgeTarget true 15 0,
  .edgeTarget true 15 1,
  .edgeTarget true 15 2,
  .edgeTarget true 15 3,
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
  .mixedOneHot 14 false,
  .mixedChosen false 14 false,
  .mixedChosen true 14 false,
  .mixedOpposite 14,
  .totalCap 15,
  .exposedJoint true 15,
  .exposureLink false 0 3,
  .exposureCap false 0,
  .exposureLink false 2 3,
  .exposureLink false 2 2,
  .exposureCap false 2,
  .exposureLink false 4 3,
  .exposureLink false 4 1,
  .exposureCap false 4,
  .exposureLink true 11 1,
  .exposureLink true 11 0,
  .exposureLink true 11 3,
  .exposureCap true 11,
  .exposureLink true 13 2,
  .exposureLink true 13 0,
  .exposureLink true 13 3,
  .exposureCap true 13,
  .exposureLink true 7 2,
  .exposureLink true 7 1,
  .exposureLink true 7 0,
  .exposureCap true 7,
  .midpointBank 2 7 3 0 2,
  .midpointBank 2 11 3 0 3,
  .midpointBank 4 7 5 0 1,
  .midpointBank 4 13 5 0 3,
  .midpointJoint 1 11 9 3 1,
  .midpointJoint 2 11 3 0 3,
  .midpointJoint 4 13 12 3 0,
  .midpointJoint 4 13 5 0 3,
  .midpointJoint 4 7 5 0 1,
  .midpointJoint 4 7 6 1 0,
  .crossOpposite false 1 1,
  .crossOpposite false 1 2,
  .crossOpposite false 1 3,
  .crossOpposite false 2 0,
  .edgeOverlap false 2 1,
  .crossOpposite false 4 0,
  .edgeOverlap false 4 2,
  .mixedFree false 3,
  .receiver false 3,
  .mixedFiveOpposite false 3,
  .mixedFree false 5,
  .receiver false 5,
  .mixedFiveOpposite false 5,
  .mixedFree false 6,
  .mixedFiveOpposite false 6,
  .mixedFree false 8,
  .mixedFiveOpposite false 8,
  .mixedFree false 9,
  .receiver false 9,
  .mixedFree false 10,
  .mixedFiveOpposite false 10,
  .mixedFree false 12,
  .mixedFiveOpposite false 12,
  .mixedFree false 14,
  .receiver false 14,
  .oppositeZero false 0,
  .exposedForeign false 1 1,
  .crossOpposite true 7 0,
  .crossOpposite true 7 1,
  .edgeOverlap true 7 3,
  .edgeOverlap true 11 2,
  .crossOpposite true 11 3,
  .crossOpposite true 13 0,
  .edgeOverlap true 13 1,
  .crossOpposite true 13 3,
  .mixedFree true 6,
  .receiver true 6,
  .mixedFree true 8,
  .receiver true 8,
  .mixedFree true 10,
  .mixedFiveOpposite true 10,
  .mixedFree true 12,
  .mixedFiveOpposite true 12,
  .mixedFree true 14,
  .mixedFiveOpposite true 14,
  .exposedFree true 15 0,
  .chosenLowerMixed true 8,
  .chosenLowerMixed true 10,
  .chosenLowerMixed true 12,
  .nonneg (.opposite false 7),
  .nonneg (.opposite false 11),
  .nonneg (.opposite false 13),
  .nonneg (.opposite false 15),
  .nonneg (.opposite true 0),
  .nonneg (.opposite true 1),
  .nonneg (.opposite true 2),
  .nonneg (.opposite true 4),
  .nonneg (.edge false 1 0),
  .nonneg (.edge false 2 1),
  .nonneg (.edge false 3 0),
  .nonneg (.edge false 3 1),
  .nonneg (.edge false 3 2),
  .nonneg (.edge false 3 3),
  .nonneg (.edge false 4 2),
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
  .nonneg (.edge false 8 0),
  .nonneg (.edge false 8 1),
  .nonneg (.edge false 8 2),
  .nonneg (.edge false 8 3),
  .nonneg (.edge false 9 1),
  .nonneg (.edge false 9 2),
  .nonneg (.edge false 9 3),
  .nonneg (.edge false 10 0),
  .nonneg (.edge false 10 2),
  .nonneg (.edge false 10 3),
  .nonneg (.edge false 11 2),
  .nonneg (.edge false 11 3),
  .nonneg (.edge false 12 0),
  .nonneg (.edge false 12 1),
  .nonneg (.edge false 12 3),
  .nonneg (.edge false 13 1),
  .nonneg (.edge false 13 3),
  .nonneg (.edge false 14 0),
  .nonneg (.edge false 14 3),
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
  .nonneg (.edge true 5 3),
  .nonneg (.edge true 6 0),
  .nonneg (.edge true 6 1),
  .nonneg (.edge true 6 2),
  .nonneg (.edge true 7 3),
  .nonneg (.edge true 8 0),
  .nonneg (.edge true 8 3),
  .nonneg (.edge true 9 0),
  .nonneg (.edge true 9 1),
  .nonneg (.edge true 9 2),
  .nonneg (.edge true 9 3),
  .nonneg (.edge true 10 0),
  .nonneg (.edge true 10 1),
  .nonneg (.edge true 10 2),
  .nonneg (.edge true 10 3),
  .nonneg (.edge true 11 2),
  .nonneg (.edge true 12 0),
  .nonneg (.edge true 12 1),
  .nonneg (.edge true 12 2),
  .nonneg (.edge true 12 3),
  .nonneg (.edge true 13 1),
  .nonneg (.edge true 14 0),
  .nonneg (.edge true 14 1),
  .nonneg (.edge true 14 2),
  .nonneg (.edge true 14 3),
  .nonneg (.mix 3 1 1),
  .nonneg (.mix 3 1 2),
  .nonneg (.mix 3 1 3),
  .nonneg (.mix 3 1 4),
  .nonneg (.mix 3 2 1),
  .nonneg (.mix 3 2 2),
  .nonneg (.mix 3 3 1),
  .nonneg (.mix 5 1 1),
  .nonneg (.mix 5 1 2),
  .nonneg (.mix 5 1 3),
  .nonneg (.mix 5 1 4),
  .nonneg (.mix 5 2 1),
  .nonneg (.mix 5 2 2),
  .nonneg (.mix 5 3 1),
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
  .nonneg (.mix 14 1 1),
  .nonneg (.mix 14 1 2),
  .nonneg (.mix 14 1 3),
  .nonneg (.mix 14 1 4),
  .nonneg (.mix 14 2 1),
  .nonneg (.mix 14 2 2),
  .nonneg (.mix 14 3 1),
  .nonneg (.mix 14 4 1),
  .chosenUpperMixed false 3,
  .chosenUpperMixed false 5,
  .chosenZero false 7,
  .chosenZero false 11,
  .chosenZero false 13,
  .chosenZero false 15,
  .chosenZero true 0,
  .chosenZero true 1,
  .chosenZero true 2,
  .chosenZero true 4,
  .chosenUpperMixed true 6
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

end Q9DisconnectedEightReplay40
