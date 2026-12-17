/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target51/TreeData/Branches0000/Roots0000
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target51/Upper.roots_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target51/Upper.roots_checked
   digest: Store the catalog-indexed adaptive prefix trees. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.PrefixTree

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target51

open D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven

private def tree0 : Tree 3 :=
  branch [ (0, leaf 422), (1, leaf 1605), (3, leaf 1804), (7, leaf 1913), (15, leaf 2079), (31, leaf 2145), (63, leaf
  2161), (127, leaf 2177), (255, branch [ (0, leaf 11), (1, leaf 64), (3, leaf 80), (7, leaf 87), (15, leaf 91), (31,
  leaf 95), (63, leaf 99), (127, leaf 103), (255, leaf 105), (511, branch [ (0, leaf 1), (1, leaf 2)])])]
private def tree1 : Tree 3 :=
  branch [ (0, leaf 2177), (128, leaf 422), (129, leaf 1605), (131, leaf 1804), (135, leaf 1913), (143, leaf 2079),
  (159, leaf 2145), (191, leaf 2161), (255, branch [ (0, leaf 105), (256, leaf 11), (257, leaf 64), (259, leaf 80),
  (263, leaf 107)])]
private def tree2 : Tree 3 :=
  branch [ (0, leaf 422), (1, leaf 1605), (3, leaf 1804), (7, leaf 1913), (15, leaf 2079), (31, leaf 2145), (63, leaf
  2161), (127, leaf 2177), (255, branch [ (0, leaf 11), (1, leaf 64), (3, leaf 80), (7, leaf 81)])]
private def tree3 : Tree 3 :=
  branch [ (0, leaf 2177), (128, leaf 422), (129, leaf 1605), (131, leaf 1784), (135, leaf 1913), (143, leaf 2079),
  (159, leaf 2145), (191, leaf 2161), (255, branch [ (0, leaf 11), (1, leaf 49)])]
private def tree4 : Tree 3 :=
  branch [ (0, leaf 422), (1, leaf 1605), (3, leaf 1784), (7, leaf 1913), (15, leaf 2079), (31, leaf 2145), (63, leaf
  2161), (127, leaf 2177), (255, branch [ (0, leaf 11), (1, leaf 3)])]
private def tree5 : Tree 3 :=
  branch [ (0, leaf 2177), (128, leaf 422), (129, leaf 1672), (131, leaf 1804), (135, leaf 1997), (143, leaf 2115),
  (159, leaf 2145), (191, leaf 2161), (255, branch [ (0, leaf 11), (1, leaf 3)])]
private def tree6 : Tree 3 :=
  branch [ (0, leaf 422), (1, leaf 1672), (3, leaf 1804), (7, leaf 1997), (15, leaf 2115), (31, leaf 2145), (63, leaf
  2161), (127, leaf 2177), (255, branch [ (0, leaf 11), (1, leaf 3)])]
private def tree7 : Tree 3 :=
  branch [ (0, leaf 2177), (128, branch [ (0, leaf 1), (1, leaf 63), (3, leaf 79), (7, leaf 88), (15, leaf 92), (31,
  leaf 96), (63, leaf 100), (127, leaf 103), (255, leaf 105), (511, branch [ (0, leaf 3), (1, leaf 4)])]), (129, branch
  [ (0, leaf 105), (256, leaf 1), (257, leaf 63), (259, leaf 79), (263, leaf 108)]), (130, branch [ (0, leaf 2), (1,
  leaf 65), (3, leaf 79), (7, leaf 110)]), (131, branch [ (0, leaf 2), (1, leaf 65), (3, leaf 79), (7, leaf 82)]), (132,
  branch [ (0, leaf 1), (1, leaf 63), (3, leaf 111)]), (133, branch [ (0, leaf 1), (1, leaf 63), (3, leaf 66)]), (134,
  branch [ (0, leaf 6), (1, leaf 4)]), (135, branch [ (0, leaf 7), (1, leaf 4)]), (136, branch [ (0, leaf 1), (1, leaf
  63), (3, leaf 112)]), (137, branch [ (0, leaf 1), (1, leaf 63), (3, leaf 68)]), (138, branch [ (0, leaf 2), (1, leaf
  29)]), (139, branch [ (0, leaf 2), (1, leaf 29)]), (140, branch [ (0, leaf 1), (1, leaf 13)]), (141, branch [ (0, leaf
  1), (1, leaf 13)]), (142, branch [ (0, leaf 6), (1, leaf 4)]), (143, branch [ (0, leaf 17), (1, leaf 4)]), (144,
  branch [ (0, leaf 1), (1, leaf 63), (3, leaf 113)]), (145, branch [ (0, leaf 1), (1, leaf 63), (3, leaf 69)]), (146,
  branch [ (0, leaf 2), (1, leaf 14)]), (147, branch [ (0, leaf 2), (1, leaf 14)]), (148, branch [ (0, leaf 1), (1, leaf
  30)]), (149, branch [ (0, leaf 1), (1, leaf 30)]), (150, branch [ (0, leaf 6), (1, leaf 4)]), (151, branch [ (0, leaf
  7), (1, leaf 4)]), (152, branch [ (0, leaf 1), (1, leaf 31)]), (153, branch [ (0, leaf 1), (1, leaf 31)]), (154,
  branch [ (0, leaf 2), (1, leaf 14)]), (155, branch [ (0, leaf 2), (1, leaf 14)]), (156, branch [ (0, leaf 1), (1, leaf
  13)]), (157, branch [ (0, leaf 1), (1, leaf 13)]), (158, branch [ (0, leaf 6), (1, leaf 4)]), (159, branch [ (0, leaf
  32), (1, leaf 4)]), (160, branch [ (0, leaf 1), (1, leaf 63), (3, leaf 114)]), (161, branch [ (0, leaf 1), (1, leaf
  63), (3, leaf 70)]), (162, branch [ (0, leaf 2), (1, leaf 12)]), (163, branch [ (0, leaf 2), (1, leaf 12)]), (164,
  branch [ (0, leaf 1), (1, leaf 33)]), (165, branch [ (0, leaf 1), (1, leaf 33)]), (166, branch [ (0, leaf 6), (1, leaf
  4)]), (167, branch [ (0, leaf 7), (1, leaf 4)]), (168, branch [ (0, leaf 1), (1, leaf 34)]), (169, branch [ (0, leaf
  1), (1, leaf 34)]), (170, branch [ (0, leaf 2), (1, leaf 12)]), (171, branch [ (0, leaf 2), (1, leaf 12)]), (172,
  branch [ (0, leaf 1), (1, leaf 13)]), (173, branch [ (0, leaf 1), (1, leaf 13)]), (174, branch [ (0, leaf 6), (1, leaf
  4)]), (175, branch [ (0, leaf 17), (1, leaf 4)]), (176, branch [ (0, leaf 1), (1, leaf 3)]), (177, branch [ (0, leaf
  1), (1, leaf 3)]), (178, branch [ (0, leaf 2), (1, leaf 3)]), (179, branch [ (0, leaf 2), (1, leaf 3)]), (180, branch
  [ (0, leaf 1), (1, leaf 3)]), (181, branch [ (0, leaf 1), (1, leaf 3)]), (182, branch [ (0, leaf 6), (1, leaf 3)]),
  (183, branch [ (0, leaf 7), (1, leaf 3)]), (184, branch [ (0, leaf 1), (1, leaf 3)]), (185, branch [ (0, leaf 1), (1,
  leaf 3)]), (186, branch [ (0, leaf 2), (1, leaf 3)]), (187, branch [ (0, leaf 2), (1, leaf 3)]), (188, branch [ (0,
  leaf 1), (1, leaf 3)]), (189, branch [ (0, leaf 1), (1, leaf 3)]), (190, branch [ (0, leaf 6), (1, leaf 3)]), (191,
  branch [ (0, leaf 50), (1, leaf 3)]), (192, branch [ (0, leaf 1), (1, leaf 63), (3, leaf 115)]), (193, branch [ (0,
  leaf 1), (1, leaf 63), (3, leaf 71)]), (194, branch [ (0, leaf 2), (1, leaf 35)]), (195, branch [ (0, leaf 2), (1,
  leaf 35)]), (196, branch [ (0, leaf 1), (1, leaf 15)]), (197, branch [ (0, leaf 1), (1, leaf 15)]), (198, branch [ (0,
  leaf 6), (1, leaf 4)]), (199, branch [ (0, leaf 7), (1, leaf 4)]), (200, branch [ (0, leaf 1), (1, leaf 5)]), (201,
  branch [ (0, leaf 1), (1, leaf 5)]), (202, branch [ (0, leaf 2), (1, leaf 5)]), (203, branch [ (0, leaf 2), (1, leaf
  5)]), (204, branch [ (0, leaf 1), (1, leaf 5)]), (205, branch [ (0, leaf 1), (1, leaf 5)]), (206, branch [ (0, leaf
  6), (1, leaf 4)]), (207, branch [ (0, leaf 17), (1, leaf 4)]), (208, branch [ (0, leaf 1), (1, leaf 36)]), (209,
  branch [ (0, leaf 1), (1, leaf 36)]), (210, branch [ (0, leaf 2), (1, leaf 14)]), (211, branch [ (0, leaf 2), (1, leaf
  14)]), (212, branch [ (0, leaf 1), (1, leaf 15)]), (213, branch [ (0, leaf 1), (1, leaf 15)]), (214, branch [ (0, leaf
  6), (1, leaf 4)]), (215, branch [ (0, leaf 7), (1, leaf 4)]), (216, branch [ (0, leaf 1), (1, leaf 5)]), (217, branch
  [ (0, leaf 1), (1, leaf 5)]), (218, branch [ (0, leaf 2), (1, leaf 5)]), (219, branch [ (0, leaf 2), (1, leaf 5)]),
  (220, branch [ (0, leaf 1), (1, leaf 5)]), (221, branch [ (0, leaf 1), (1, leaf 5)]), (222, branch [ (0, leaf 6), (1,
  leaf 4)]), (223, branch [ (0, leaf 32), (1, leaf 4)]), (224, branch [ (0, leaf 1), (1, leaf 37)]), (225, branch [ (0,
  leaf 1), (1, leaf 37)]), (226, branch [ (0, leaf 2), (1, leaf 12)]), (227, branch [ (0, leaf 2), (1, leaf 12)]), (228,
  branch [ (0, leaf 1), (1, leaf 15)]), (229, branch [ (0, leaf 1), (1, leaf 15)]), (230, branch [ (0, leaf 6), (1, leaf
  4)]), (231, branch [ (0, leaf 7), (1, leaf 4)]), (232, branch [ (0, leaf 1), (1, leaf 5)]), (233, branch [ (0, leaf
  1), (1, leaf 5)]), (234, branch [ (0, leaf 2), (1, leaf 5)]), (235, branch [ (0, leaf 2), (1, leaf 5)]), (236, branch
  [ (0, leaf 1), (1, leaf 5)]), (237, branch [ (0, leaf 1), (1, leaf 5)]), (238, branch [ (0, leaf 6), (1, leaf 4)]),
  (239, branch [ (0, leaf 17), (1, leaf 4)]), (240, branch [ (0, leaf 1), (1, leaf 3)]), (241, branch [ (0, leaf 1), (1,
  leaf 3)]), (242, branch [ (0, leaf 2), (1, leaf 3)]), (243, branch [ (0, leaf 2), (1, leaf 3)]), (244, branch [ (0,
  leaf 1), (1, leaf 3)]), (245, branch [ (0, leaf 1), (1, leaf 3)]), (246, branch [ (0, leaf 6), (1, leaf 3)]), (247,
  branch [ (0, leaf 7), (1, leaf 3)]), (248, branch [ (0, leaf 1), (1, leaf 3)]), (249, branch [ (0, leaf 1), (1, leaf
  3)]), (250, branch [ (0, leaf 2), (1, leaf 3)]), (251, branch [ (0, leaf 2), (1, leaf 3)]), (252, branch [ (0, leaf
  1), (1, leaf 3)]), (253, branch [ (0, leaf 1), (1, leaf 3)]), (254, branch [ (0, leaf 6), (1, leaf 3)]), (255, branch
  [ (0, leaf 103), (128, leaf 105), (384, branch [ (0, leaf 5), (1, leaf 6)]), (385, leaf 3), (386, leaf 66), (388, leaf
  81), (392, leaf 89), (400, leaf 93), (416, leaf 97), (448, leaf 101)])]
private def tree8 : Tree 3 :=
  branch [ (0, leaf 59), (1, leaf 1617), (3, leaf 1772), (7, leaf 1926), (15, leaf 2086), (31, leaf 2144), (63, leaf
  2162), (127, leaf 2179), (255, branch [ (0, leaf 18), (1, leaf 27)])]
private def tree9 : Tree 3 :=
  branch [ (0, leaf 2179), (128, leaf 59), (129, leaf 1617), (131, leaf 1772), (135, leaf 1926), (143, leaf 2086), (159,
  leaf 2144), (191, leaf 2162), (255, branch [ (0, leaf 18), (1, leaf 27)])]
private def tree10 : Tree 3 :=
  branch [ (0, leaf 59), (1, leaf 1617), (3, leaf 1772), (7, leaf 1926), (15, leaf 2086), (31, leaf 2144), (63, leaf
  2413)]
private def tree11 : Tree 3 :=
  branch [ (0, leaf 59), (1, leaf 1617), (3, leaf 1772), (7, leaf 1926), (15, leaf 2086), (31, leaf 2144), (63, leaf
  2162), (127, leaf 2179), (255, branch [ (0, leaf 18), (1, leaf 72), (3, leaf 73)])]
private def tree12 : Tree 3 :=
  branch [ (0, leaf 2179), (128, leaf 59), (129, leaf 1617), (131, leaf 1772), (135, leaf 1926), (143, leaf 2086), (159,
  leaf 2144), (191, leaf 2413)]
private def tree13 : Tree 3 :=
  branch [ (0, leaf 59), (1, leaf 1617), (3, leaf 1772), (7, leaf 1926), (15, leaf 2086), (31, leaf 2144), (63, leaf
  2416)]
private def tree14 : Tree 3 :=
  branch [ (0, leaf 59), (1, leaf 1617), (3, leaf 1772), (7, leaf 1926), (15, leaf 2086), (31, leaf 2144), (63, leaf
  2162), (127, leaf 2179), (255, branch [ (0, leaf 18), (1, leaf 27)])]
private def tree15 : Tree 3 :=
  branch [ (0, leaf 2179), (128, leaf 59), (129, leaf 1617), (131, leaf 1772), (135, leaf 1926), (143, leaf 2086), (159,
  leaf 2144), (191, leaf 2416)]
private def tree16 : Tree 3 :=
  branch [ (0, leaf 59), (1, leaf 1617), (3, leaf 1772), (7, leaf 1926), (15, leaf 2086), (31, leaf 2144), (63, leaf
  2420)]
private def tree17 : Tree 3 :=
  branch [ (0, leaf 59), (1, leaf 1617), (3, leaf 1772), (7, leaf 1926), (15, leaf 2086), (31, leaf 2144), (63, leaf
  2413)]
private def tree18 : Tree 3 :=
  branch [ (0, leaf 59), (1, leaf 1617), (3, leaf 1772), (7, leaf 1926), (15, leaf 2086), (31, leaf 2144), (63, leaf
  2420)]
private def tree19 : Tree 3 :=
  branch [ (0, leaf 863), (1, leaf 1673), (3, leaf 1833), (7, leaf 2421)]
private def tree20 : Tree 3 :=
  branch [ (0, leaf 59), (1, leaf 1617), (3, leaf 1772), (7, leaf 1926), (15, leaf 2086), (31, leaf 2144), (63, leaf
  2416)]
private def tree21 : Tree 3 :=
  branch [ (0, leaf 863), (1, leaf 1673), (3, leaf 1833), (7, leaf 2421)]
private def tree22 : Tree 3 :=
  branch [ (0, leaf 59), (1, leaf 1617), (3, leaf 1772), (7, leaf 1926), (15, leaf 2086), (31, leaf 2144), (63, leaf
  2420)]
private def tree23 : Tree 3 :=
  branch [ (0, leaf 2179), (128, branch [ (0, leaf 1), (1, leaf 63), (3, leaf 83), (7, leaf 109)]), (129, branch [ (0,
  leaf 1), (1, leaf 63), (3, leaf 67)]), (130, branch [ (0, leaf 2), (1, leaf 8)]), (131, branch [ (0, leaf 2), (1, leaf
  8)]), (132, branch [ (0, leaf 1), (1, leaf 19)]), (133, branch [ (0, leaf 1), (1, leaf 19)]), (134, leaf 2421), (136,
  branch [ (0, leaf 1), (1, leaf 20)]), (137, branch [ (0, leaf 1), (1, leaf 20)]), (138, leaf 2425), (140, leaf 2434),
  (144, branch [ (0, leaf 1), (1, leaf 21)]), (145, branch [ (0, leaf 1), (1, leaf 21)]), (146, leaf 2440), (148, leaf
  2444), (152, leaf 2454), (160, branch [ (0, leaf 1), (1, leaf 22)]), (161, branch [ (0, leaf 1), (1, leaf 22)]), (162,
  leaf 2420), (164, leaf 2457), (168, leaf 2458), (176, leaf 2416), (192, branch [ (0, leaf 1), (1, leaf 63), (3, leaf
  74)]), (193, branch [ (0, leaf 1), (1, leaf 63), (3, leaf 67)]), (194, branch [ (0, leaf 2), (1, leaf 8)]), (195,
  branch [ (0, leaf 2), (1, leaf 8)]), (196, branch [ (0, leaf 1), (1, leaf 19)]), (197, branch [ (0, leaf 1), (1, leaf
  19)]), (200, branch [ (0, leaf 1), (1, leaf 20)]), (201, branch [ (0, leaf 1), (1, leaf 20)]), (208, branch [ (0, leaf
  1), (1, leaf 21)]), (209, branch [ (0, leaf 1), (1, leaf 21)]), (224, branch [ (0, leaf 1), (1, leaf 22)]), (225,
  branch [ (0, leaf 1), (1, leaf 22)])]
private def tree24 : Tree 3 :=
  branch [ (0, leaf 59), (1, leaf 1598), (3, leaf 1754), (7, leaf 1901), (15, leaf 2074), (31, leaf 2143), (63, leaf
  2165), (127, leaf 2183), (255, branch [ (0, leaf 38), (1, leaf 39)])]
private def tree25 : Tree 3 :=
  branch [ (0, leaf 2183), (128, leaf 59), (129, leaf 1598), (131, leaf 1754), (135, leaf 1901), (143, leaf 2074), (159,
  leaf 2143), (191, leaf 2459)]
private def tree26 : Tree 3 :=
  branch [ (0, leaf 59), (1, leaf 1598), (3, leaf 1754), (7, leaf 1901), (15, leaf 2074), (31, leaf 2143), (63, leaf
  2414)]
private def tree27 : Tree 3 :=
  branch [ (0, leaf 59), (1, leaf 1598), (3, leaf 1754), (7, leaf 1901), (15, leaf 2074), (31, leaf 2143), (63, leaf
  2417)]
private def tree28 : Tree 3 :=
  branch [ (0, leaf 59), (1, leaf 1598), (3, leaf 1754), (7, leaf 1901), (15, leaf 2074), (31, leaf 2143), (63, leaf
  2146)]
private def tree29 : Tree 3 :=
  branch [ (0, leaf 59), (1, leaf 1598), (3, leaf 1754), (7, leaf 1901), (15, leaf 2074), (31, leaf 2143), (63, leaf
  2165), (127, leaf 2183), (255, branch [ (0, leaf 38), (1, leaf 39)])]
private def tree30 : Tree 3 :=
  branch [ (0, leaf 2183), (128, leaf 59), (129, leaf 1598), (131, leaf 1754), (135, leaf 1901), (143, leaf 2074), (159,
  leaf 2143), (191, leaf 2414)]
private def tree31 : Tree 3 :=
  branch [ (0, leaf 59), (1, leaf 1598), (3, leaf 1754), (7, leaf 1901), (15, leaf 2074), (31, leaf 2143), (63, leaf
  2459)]
private def tree32 : Tree 3 :=
  branch [ (0, leaf 59), (1, leaf 1598), (3, leaf 1754), (7, leaf 1901), (15, leaf 2074), (31, leaf 2143), (63, leaf
  2417)]
private def tree33 : Tree 3 :=
  branch [ (0, leaf 59), (1, leaf 1598), (3, leaf 1754), (7, leaf 1901), (15, leaf 2074), (31, leaf 2143), (63, leaf
  2146)]
private def tree34 : Tree 3 :=
  branch [ (0, leaf 610), (1, leaf 1652), (3, leaf 1813), (7, leaf 1791)]
private def tree35 : Tree 3 :=
  branch [ (0, leaf 59), (1, leaf 1598), (3, leaf 1754), (7, leaf 1901), (15, leaf 2074), (31, leaf 2143), (63, leaf
  2414)]
private def tree36 : Tree 3 :=
  branch [ (0, leaf 59), (1, leaf 1598), (3, leaf 1754), (7, leaf 1901), (15, leaf 2074), (31, leaf 2143), (63, leaf
  2417)]
private def tree37 : Tree 3 :=
  branch [ (0, leaf 59), (1, leaf 1598), (3, leaf 1754), (7, leaf 1901), (15, leaf 2074), (31, leaf 2143), (63, leaf
  2146)]
private def tree38 : Tree 3 :=
  branch [ (0, leaf 59), (1, leaf 1598), (3, leaf 1754), (7, leaf 1901), (15, leaf 2074), (31, leaf 2143), (63, leaf
  2146)]
private def tree39 : Tree 3 :=
  branch [ (0, leaf 610), (1, leaf 1652), (3, leaf 1813), (7, leaf 1791)]
private def tree40 : Tree 3 :=
  branch [ (0, leaf 59), (1, leaf 1598), (3, leaf 1754), (7, leaf 1901), (15, leaf 2074), (31, leaf 2143), (63, leaf
  2417)]
private def tree41 : Tree 3 :=
  branch [ (0, leaf 59), (1, leaf 1598), (3, leaf 1754), (7, leaf 1901), (15, leaf 2074), (31, leaf 2143), (63, leaf
  2146)]
private def tree42 : Tree 3 :=
  branch [ (0, leaf 610), (1, leaf 1652), (3, leaf 1813), (7, leaf 1791)]
private def tree43 : Tree 3 :=
  branch [ (0, leaf 1111), (1, leaf 1699), (3, leaf 1859), (7, leaf 1791)]
private def tree44 : Tree 3 :=
  branch [ (0, leaf 59), (1, leaf 1598), (3, leaf 1754), (7, leaf 1901), (15, leaf 2074), (31, leaf 2143), (63, leaf
  2146)]
private def tree45 : Tree 3 :=
  branch [ (0, leaf 610), (1, leaf 1652), (3, leaf 1813), (7, leaf 1791)]
private def tree46 : Tree 3 :=
  branch [ (0, leaf 2183), (128, branch [ (0, leaf 9), (1, leaf 75), (3, leaf 84), (7, leaf 85)]), (129, branch [ (0,
  leaf 9), (1, leaf 40)]), (130, branch [ (0, leaf 9), (1, leaf 8)]), (131, branch [ (0, leaf 9), (1, leaf 8)]), (132,
  leaf 1791), (136, leaf 2031), (144, leaf 2125), (160, leaf 2146), (192, branch [ (0, leaf 9), (1, leaf 51)]), (193,
  branch [ (0, leaf 9), (1, leaf 40)]), (194, branch [ (0, leaf 9), (1, leaf 8)]), (195, branch [ (0, leaf 9), (1, leaf
  8)])]
private def tree47 : Tree 3 :=
  branch [ (0, leaf 239), (1, leaf 1598), (3, leaf 1754), (7, leaf 1901), (15, leaf 2074), (31, leaf 2143), (63, leaf
  2415)]
private def tree48 : Tree 3 :=
  branch [ (0, leaf 74), (1, leaf 1598), (3, leaf 1754), (7, leaf 1901), (15, leaf 2074), (31, leaf 2143), (63, leaf
  2418)]
private def tree49 : Tree 3 :=
  branch [ (0, leaf 74), (1, leaf 1598), (3, leaf 1754), (7, leaf 1901), (15, leaf 2074), (31, leaf 2143), (63, leaf
  2147)]
private def tree50 : Tree 3 :=
  branch [ (0, leaf 74), (1, leaf 373)]
private def tree51 : Tree 3 :=
  branch [ (0, leaf 239), (1, leaf 1598), (3, leaf 1754), (7, leaf 1901), (15, leaf 2074), (31, leaf 2143), (63, leaf
  2418)]
private def tree52 : Tree 3 :=
  branch [ (0, leaf 74), (1, leaf 1598), (3, leaf 1754), (7, leaf 1901), (15, leaf 2074), (31, leaf 2143), (63, leaf
  2147)]
private def tree53 : Tree 3 :=
  branch [ (0, leaf 74), (1, leaf 373)]
private def tree54 : Tree 3 :=
  branch [ (0, leaf 468), (1, leaf 1598), (3, leaf 1754), (7, leaf 1901), (15, leaf 2074), (31, leaf 2143), (63, leaf
  2415)]
private def tree55 : Tree 3 :=
  branch [ (0, leaf 74), (1, leaf 1598), (3, leaf 1754), (7, leaf 1901), (15, leaf 2074), (31, leaf 2143), (63, leaf
  2418)]
private def tree56 : Tree 3 :=
  branch [ (0, leaf 74), (1, leaf 1598), (3, leaf 1754), (7, leaf 1901), (15, leaf 2074), (31, leaf 2143), (63, leaf
  2147)]
private def tree57 : Tree 3 :=
  branch [ (0, leaf 74), (1, leaf 373)]
private def tree58 : Tree 3 :=
  branch [ (0, leaf 239), (1, leaf 1598), (3, leaf 1754), (7, leaf 1901), (15, leaf 2074), (31, leaf 2143), (63, leaf
  2147)]
private def tree59 : Tree 3 :=
  branch [ (0, leaf 74), (1, leaf 373)]
private def tree60 : Tree 3 :=
  branch [ (0, leaf 468), (1, leaf 1598), (3, leaf 1754), (7, leaf 1901), (15, leaf 2074), (31, leaf 2143), (63, leaf
  2418)]
private def tree61 : Tree 3 :=
  branch [ (0, leaf 74), (1, leaf 1598), (3, leaf 1754), (7, leaf 1901), (15, leaf 2074), (31, leaf 2143), (63, leaf
  2147)]
private def tree62 : Tree 3 :=
  branch [ (0, leaf 74), (1, leaf 373)]
private def tree63 : Tree 3 :=
  branch [ (0, leaf 239), (1, leaf 373)]
private def tree64 : Tree 3 :=
  branch [ (0, leaf 468), (1, leaf 1598), (3, leaf 1754), (7, leaf 1901), (15, leaf 2074), (31, leaf 2143), (63, leaf
  2147)]
private def tree65 : Tree 3 :=
  branch [ (0, leaf 74), (1, leaf 373)]
private def tree66 : Tree 3 :=
  branch [ (0, leaf 2208), (128, branch [ (0, leaf 23), (1, leaf 41)]), (129, leaf 373), (130, leaf 1700), (132, leaf
  1791), (136, leaf 1998), (144, leaf 2126), (160, leaf 2147), (192, branch [ (0, leaf 23), (1, leaf 41)])]
private def tree67 : Tree 3 :=
  branch [ (0, leaf 239), (1, leaf 1598), (3, leaf 1754), (7, leaf 1901), (15, leaf 2074), (31, leaf 2143), (63, leaf
  2419)]
private def tree68 : Tree 3 :=
  branch [ (0, leaf 239), (1, leaf 1598), (3, leaf 1754), (7, leaf 1901), (15, leaf 2074), (31, leaf 2143), (63, leaf
  2148)]
private def tree69 : Tree 3 :=
  branch [ (0, leaf 239), (1, leaf 467)]
private def tree70 : Tree 3 :=
  branch [ (0, leaf 239), (1, leaf 1598), (3, leaf 1754), (7, leaf 1901), (15, leaf 2074), (31, leaf 2143), (63, leaf
  2148)]
private def tree71 : Tree 3 :=
  branch [ (0, leaf 239), (1, leaf 467)]
private def tree72 : Tree 3 :=
  branch [ (0, leaf 468), (1, leaf 1598), (3, leaf 1754), (7, leaf 1901), (15, leaf 2074), (31, leaf 2143), (63, leaf
  2419)]
private def tree73 : Tree 3 :=
  branch [ (0, leaf 468), (1, leaf 1598), (3, leaf 1754), (7, leaf 1901), (15, leaf 2074), (31, leaf 2143), (63, leaf
  2148)]
private def tree74 : Tree 3 :=
  branch [ (0, leaf 864), (1, leaf 467)]
private def tree75 : Tree 3 :=
  branch [ (0, leaf 239), (1, leaf 467)]
private def tree76 : Tree 3 :=
  branch [ (0, leaf 468), (1, leaf 1598), (3, leaf 1754), (7, leaf 1901), (15, leaf 2074), (31, leaf 2143), (63, leaf
  2148)]
private def tree77 : Tree 3 :=
  branch [ (0, leaf 864), (1, leaf 467)]
private def tree78 : Tree 3 :=
  branch [ (0, leaf 2208), (128, branch [ (0, leaf 23), (1, leaf 42)]), (129, leaf 467), (130, leaf 1701), (132, leaf
  1860), (136, leaf 1998), (144, leaf 2117), (160, leaf 2148), (192, branch [ (0, leaf 23), (1, leaf 42)])]
private def tree79 : Tree 3 :=
  branch [ (0, leaf 239), (1, leaf 1674), (3, leaf 1834), (7, leaf 1999), (15, leaf 2116), (31, leaf 2152), (63, leaf
  2149)]
private def tree80 : Tree 3 :=
  branch [ (0, leaf 239), (1, leaf 611)]
private def tree81 : Tree 3 :=
  branch [ (0, leaf 239), (1, leaf 611)]
private def tree82 : Tree 3 :=
  branch [ (0, leaf 1112), (1, leaf 1674), (3, leaf 1834), (7, leaf 1999), (15, leaf 2116), (31, leaf 2152), (63, leaf
  2149)]
private def tree83 : Tree 3 :=
  branch [ (0, leaf 1113), (1, leaf 611)]
private def tree84 : Tree 3 :=
  branch [ (0, leaf 2276), (128, branch [ (0, leaf 43), (1, leaf 44)]), (129, leaf 611), (130, leaf 1702), (132, leaf
  1861), (136, leaf 2032), (144, leaf 2117), (160, leaf 2149), (192, branch [ (0, leaf 43), (1, leaf 44)])]
private def tree85 : Tree 3 :=
  branch [ (0, leaf 1114), (1, leaf 865)]
private def tree86 : Tree 3 :=
  branch [ (0, leaf 2461), (64, branch [ (0, leaf 52), (1, leaf 28)]), (65, leaf 865), (66, leaf 1703), (68, leaf 1862),
  (72, leaf 2033), (80, leaf 2127), (96, leaf 2155), (128, branch [ (0, leaf 53), (1, leaf 28)]), (192, branch [ (0,
  leaf 102), (64, leaf 104), (192, branch [ (0, leaf 7), (1, leaf 8)]), (193, leaf 28), (194, leaf 76), (196, leaf 86),
  (200, leaf 90), (208, leaf 94), (224, leaf 98), (448, leaf 106)])]
private def tree87 : Tree 3 :=
  branch [ (0, leaf 162), (1, leaf 1605), (3, leaf 1768), (7, leaf 1913), (15, leaf 2079), (31, leaf 2153), (63, leaf
  2167), (127, leaf 2277), (255, branch [ (0, leaf 54), (1, leaf 55)])]
private def tree88 : Tree 3 :=
  branch [ (0, leaf 2209), (128, leaf 162), (129, leaf 1605), (131, leaf 1768), (135, leaf 1913), (143, leaf 2079),
  (159, leaf 2469)]
private def tree89 : Tree 3 :=
  branch [ (0, leaf 162), (1, leaf 1605), (3, leaf 1768), (7, leaf 1913), (15, leaf 2079), (31, leaf 2469)]
private def tree90 : Tree 3 :=
  branch [ (0, leaf 162), (1, leaf 1605), (3, leaf 1768), (7, leaf 1913), (15, leaf 2079), (31, leaf 2153), (63, leaf
  2460)]
private def tree91 : Tree 3 :=
  branch [ (0, leaf 162), (1, leaf 1605), (3, leaf 1768), (7, leaf 1913), (15, leaf 2079), (31, leaf 2469)]
private def tree92 : Tree 3 :=
  branch [ (0, leaf 162), (1, leaf 1605), (3, leaf 1768), (7, leaf 1913), (15, leaf 2079), (31, leaf 2469)]
private def tree93 : Tree 3 :=
  branch [ (0, leaf 162), (1, leaf 1605), (3, leaf 1768), (7, leaf 1913), (15, leaf 2079), (31, leaf 2469)]
private def tree94 : Tree 3 :=
  branch [ (0, leaf 162), (1, leaf 87)]
private def tree95 : Tree 3 :=
  branch [ (0, leaf 162), (1, leaf 1605), (3, leaf 1768), (7, leaf 1913), (15, leaf 2079), (31, leaf 2469)]
private def tree96 : Tree 3 :=
  branch [ (0, leaf 162), (1, leaf 1605), (3, leaf 1768), (7, leaf 1913), (15, leaf 2079), (31, leaf 2448)]
private def tree97 : Tree 3 :=
  branch [ (0, leaf 162), (1, leaf 1605), (3, leaf 1768), (7, leaf 1913), (15, leaf 2079), (31, leaf 2469)]
private def tree98 : Tree 3 :=
  branch [ (0, leaf 162), (1, leaf 87)]
private def tree99 : Tree 3 :=
  branch [ (0, leaf 162), (1, leaf 1605), (3, leaf 1768), (7, leaf 1913), (15, leaf 2079), (31, leaf 2448)]
private def tree100 : Tree 3 :=
  branch [ (0, leaf 162), (1, leaf 1605), (3, leaf 1768), (7, leaf 1913), (15, leaf 2079), (31, leaf 2472)]
private def tree101 : Tree 3 :=
  branch [ (0, leaf 712), (1, leaf 1605), (3, leaf 1768), (7, leaf 1913), (15, leaf 2079), (31, leaf 2469)]
private def tree102 : Tree 3 :=
  branch [ (0, leaf 162), (1, leaf 87)]
private def tree103 : Tree 3 :=
  branch [ (0, leaf 162), (1, leaf 1605), (3, leaf 1768), (7, leaf 1913), (15, leaf 2079), (31, leaf 2472)]
private def tree104 : Tree 3 :=
  branch [ (0, leaf 162), (1, leaf 87)]
private def tree105 : Tree 3 :=
  branch [ (0, leaf 712), (1, leaf 1605), (3, leaf 1768), (7, leaf 1913), (15, leaf 2079), (31, leaf 2448)]
private def tree106 : Tree 3 :=
  branch [ (0, leaf 162), (1, leaf 87)]
private def tree107 : Tree 3 :=
  branch [ (0, leaf 712), (1, leaf 1605), (3, leaf 1768), (7, leaf 1913), (15, leaf 2079), (31, leaf 2472)]
private def tree108 : Tree 3 :=
  branch [ (0, leaf 2209), (128, branch [ (0, leaf 24), (1, leaf 16)]), (129, leaf 87), (130, leaf 1704), (132, branch [
  (0, leaf 24), (1, leaf 16)]), (136, branch [ (0, leaf 24), (1, leaf 16)]), (140, leaf 2435), (144, branch [ (0, leaf
  24), (1, leaf 16)]), (148, leaf 2443), (152, leaf 2448), (160, leaf 2150), (192, leaf 2163)]
private def tree109 : Tree 3 :=
  branch [ (0, leaf 138), (1, leaf 1635), (3, leaf 1805), (7, leaf 1898), (15, leaf 2073), (31, leaf 2471)]
private def tree110 : Tree 3 :=
  branch [ (0, leaf 16), (1, leaf 1596), (3, leaf 1753), (7, leaf 1898), (15, leaf 2073), (31, leaf 2474)]
private def tree111 : Tree 3 :=
  branch [ (0, leaf 138), (1, leaf 1635), (3, leaf 1805), (7, leaf 1898), (15, leaf 2073), (31, leaf 2075)]
private def tree112 : Tree 3 :=
  branch [ (0, leaf 138), (1, leaf 87)]
private def tree113 : Tree 3 :=
  branch [ (0, leaf 16), (1, leaf 1596), (3, leaf 1753), (7, leaf 1898), (15, leaf 2073), (31, leaf 2469)]
private def tree114 : Tree 3 :=
  branch [ (0, leaf 138), (1, leaf 1635), (3, leaf 1805), (7, leaf 1898), (15, leaf 2073), (31, leaf 2451)]
private def tree115 : Tree 3 :=
  branch [ (0, leaf 16), (1, leaf 1596), (3, leaf 1753), (7, leaf 1898), (15, leaf 2073), (31, leaf 2469)]
private def tree116 : Tree 3 :=
  branch [ (0, leaf 16), (1, leaf 1596), (3, leaf 1753), (7, leaf 1898), (15, leaf 2073), (31, leaf 2474)]
private def tree117 : Tree 3 :=
  branch [ (0, leaf 16), (1, leaf 1596), (3, leaf 1753), (7, leaf 1898), (15, leaf 2073), (31, leaf 2075)]
private def tree118 : Tree 3 :=
  branch [ (0, leaf 138), (1, leaf 87)]
private def tree119 : Tree 3 :=
  branch [ (0, leaf 138), (1, leaf 87)]
private def tree120 : Tree 3 :=
  branch [ (0, leaf 16), (1, leaf 1596), (3, leaf 1753), (7, leaf 1898), (15, leaf 2073), (31, leaf 2448)]
private def tree121 : Tree 3 :=
  branch [ (0, leaf 16), (1, leaf 1596), (3, leaf 1753), (7, leaf 1898), (15, leaf 2073), (31, leaf 2111)]
private def tree122 : Tree 3 :=
  branch [ (0, leaf 138), (1, leaf 1635), (3, leaf 1805), (7, leaf 1898), (15, leaf 2073), (31, leaf 2075)]
private def tree123 : Tree 3 :=
  branch [ (0, leaf 16), (1, leaf 1596), (3, leaf 1753), (7, leaf 1898), (15, leaf 2073), (31, leaf 2455)]
private def tree124 : Tree 3 :=
  branch [ (0, leaf 16), (1, leaf 1596), (3, leaf 1753), (7, leaf 1898), (15, leaf 2073), (31, leaf 2441)]
private def tree125 : Tree 3 :=
  branch [ (0, leaf 16), (1, leaf 1596), (3, leaf 1753), (7, leaf 1898), (15, leaf 2073), (31, leaf 2469)]
private def tree126 : Tree 3 :=
  branch [ (0, leaf 138), (1, leaf 87)]
private def tree127 : Tree 3 :=
  branch [ (0, leaf 16), (1, leaf 1596), (3, leaf 1753), (7, leaf 1898), (15, leaf 2073), (31, leaf 2075)]
private def tree128 : Tree 3 :=
  branch [ (0, leaf 138), (1, leaf 87)]
private def tree129 : Tree 3 :=
  branch [ (0, leaf 138), (1, leaf 87)]
private def tree130 : Tree 3 :=
  branch [ (0, leaf 16), (1, leaf 1596), (3, leaf 1753), (7, leaf 1898), (15, leaf 2073), (31, leaf 2075)]
private def tree131 : Tree 3 :=
  branch [ (0, leaf 536), (1, leaf 87)]
private def tree132 : Tree 3 :=
  branch [ (0, leaf 16), (1, leaf 1596), (3, leaf 1753), (7, leaf 1898), (15, leaf 2073), (31, leaf 2448)]
private def tree133 : Tree 3 :=
  branch [ (0, leaf 138), (1, leaf 87)]
private def tree134 : Tree 3 :=
  branch [ (0, leaf 536), (1, leaf 87)]
private def tree135 : Tree 3 :=
  branch [ (0, leaf 16), (1, leaf 1596), (3, leaf 1753), (7, leaf 1898), (15, leaf 2073), (31, leaf 2075)]
private def tree136 : Tree 3 :=
  branch [ (0, leaf 2210), (128, branch [ (0, leaf 26), (1, leaf 16)]), (129, leaf 87), (130, leaf 1636), (132, leaf
  1822), (136, leaf 1985), (144, leaf 2075), (160, leaf 2150), (192, leaf 2163)]
private def tree137 : Tree 3 :=
  branch [ (0, leaf 36), (1, leaf 1609), (3, leaf 1764), (7, leaf 1920), (15, leaf 2085), (31, leaf 2473)]
private def tree138 : Tree 3 :=
  branch [ (0, leaf 36), (1, leaf 1653), (3, leaf 1814), (7, leaf 1969), (15, leaf 2101), (31, leaf 2475)]
private def tree139 : Tree 3 :=
  branch [ (0, leaf 36), (1, leaf 1609), (3, leaf 1764), (7, leaf 1920), (15, leaf 2085), (31, leaf 2473)]
private def tree140 : Tree 3 :=
  branch [ (0, leaf 36), (1, leaf 1609), (3, leaf 1764), (7, leaf 1920), (15, leaf 2101), (31, leaf 2156), (63, leaf
  2476)]
private def tree141 : Tree 3 :=
  branch [ (0, leaf 36), (1, leaf 1609), (3, leaf 1764), (7, leaf 1920), (15, leaf 2085), (31, leaf 2480)]
private def tree142 : Tree 3 :=
  branch [ (0, leaf 36), (1, leaf 1628), (3, leaf 1784), (7, leaf 1941), (15, leaf 2094), (31, leaf 2473)]
private def tree143 : Tree 3 :=
  branch [ (0, leaf 36), (1, leaf 1609), (3, leaf 1764), (7, leaf 1920), (15, leaf 2085), (31, leaf 2473)]
private def tree144 : Tree 3 :=
  branch [ (0, leaf 36), (1, leaf 1653), (3, leaf 1814), (7, leaf 1969), (15, leaf 2101), (31, leaf 2475)]
private def tree145 : Tree 3 :=
  branch [ (0, leaf 36), (1, leaf 1609), (3, leaf 1764), (7, leaf 1920), (15, leaf 2128), (31, leaf 2473)]
private def tree146 : Tree 3 :=
  branch [ (0, leaf 36), (1, leaf 67)]
private def tree147 : Tree 3 :=
  branch [ (0, leaf 36), (1, leaf 1609), (3, leaf 1764), (7, leaf 1920), (15, leaf 2085), (31, leaf 2453)]
private def tree148 : Tree 3 :=
  branch [ (0, leaf 36), (1, leaf 1609), (3, leaf 1764), (7, leaf 1920), (15, leaf 2085), (31, leaf 2097)]
private def tree149 : Tree 3 :=
  branch [ (0, leaf 222), (1, leaf 1609), (3, leaf 1764), (7, leaf 1920), (15, leaf 2085), (31, leaf 2447)]
private def tree150 : Tree 3 :=
  branch [ (0, leaf 469), (1, leaf 1653), (3, leaf 1814), (7, leaf 1969), (15, leaf 2101), (31, leaf 2447)]
private def tree151 : Tree 3 :=
  branch [ (0, leaf 222), (1, leaf 1609), (3, leaf 1764), (7, leaf 1920), (15, leaf 2085), (31, leaf 2484)]
private def tree152 : Tree 3 :=
  branch [ (0, leaf 222), (1, leaf 1609), (3, leaf 1764), (7, leaf 1920), (15, leaf 2085), (31, leaf 2443)]
private def tree153 : Tree 3 :=
  branch [ (0, leaf 222), (1, leaf 1609), (3, leaf 1764), (7, leaf 2422)]
private def tree154 : Tree 3 :=
  branch [ (0, leaf 222), (1, leaf 1609), (3, leaf 1764), (7, leaf 1920), (15, leaf 2085), (31, leaf 2447)]
private def tree155 : Tree 3 :=
  branch [ (0, leaf 36), (1, leaf 1628), (3, leaf 1784), (7, leaf 1941), (15, leaf 2094), (31, leaf 2473)]
private def tree156 : Tree 3 :=
  branch [ (0, leaf 36), (1, leaf 67)]
private def tree157 : Tree 3 :=
  branch [ (0, leaf 36), (1, leaf 67)]

def rootsFrom0000 (i : Nat) : Tree 3 :=
  if i < 79 then
    if i < 39 then
      if i < 19 then
        if i < 9 then
          if i < 4 then
            if i < 2 then
              if i < 1 then tree0 else tree1
            else
              if i < 3 then tree2 else tree3
          else
            if i < 6 then
              if i < 5 then tree4 else tree5
            else
              if i < 7 then
                tree6
              else
                if i < 8 then tree7 else tree8
        else
          if i < 14 then
            if i < 11 then
              if i < 10 then tree9 else tree10
            else
              if i < 12 then
                tree11
              else
                if i < 13 then tree12 else tree13
          else
            if i < 16 then
              if i < 15 then tree14 else tree15
            else
              if i < 17 then
                tree16
              else
                if i < 18 then tree17 else tree18
      else
        if i < 29 then
          if i < 24 then
            if i < 21 then
              if i < 20 then tree19 else tree20
            else
              if i < 22 then
                tree21
              else
                if i < 23 then tree22 else tree23
          else
            if i < 26 then
              if i < 25 then tree24 else tree25
            else
              if i < 27 then
                tree26
              else
                if i < 28 then tree27 else tree28
        else
          if i < 34 then
            if i < 31 then
              if i < 30 then tree29 else tree30
            else
              if i < 32 then
                tree31
              else
                if i < 33 then tree32 else tree33
          else
            if i < 36 then
              if i < 35 then tree34 else tree35
            else
              if i < 37 then
                tree36
              else
                if i < 38 then tree37 else tree38
    else
      if i < 59 then
        if i < 49 then
          if i < 44 then
            if i < 41 then
              if i < 40 then tree39 else tree40
            else
              if i < 42 then
                tree41
              else
                if i < 43 then tree42 else tree43
          else
            if i < 46 then
              if i < 45 then tree44 else tree45
            else
              if i < 47 then
                tree46
              else
                if i < 48 then tree47 else tree48
        else
          if i < 54 then
            if i < 51 then
              if i < 50 then tree49 else tree50
            else
              if i < 52 then
                tree51
              else
                if i < 53 then tree52 else tree53
          else
            if i < 56 then
              if i < 55 then tree54 else tree55
            else
              if i < 57 then
                tree56
              else
                if i < 58 then tree57 else tree58
      else
        if i < 69 then
          if i < 64 then
            if i < 61 then
              if i < 60 then tree59 else tree60
            else
              if i < 62 then
                tree61
              else
                if i < 63 then tree62 else tree63
          else
            if i < 66 then
              if i < 65 then tree64 else tree65
            else
              if i < 67 then
                tree66
              else
                if i < 68 then tree67 else tree68
        else
          if i < 74 then
            if i < 71 then
              if i < 70 then tree69 else tree70
            else
              if i < 72 then
                tree71
              else
                if i < 73 then tree72 else tree73
          else
            if i < 76 then
              if i < 75 then tree74 else tree75
            else
              if i < 77 then
                tree76
              else
                if i < 78 then tree77 else tree78
  else
    if i < 118 then
      if i < 98 then
        if i < 88 then
          if i < 83 then
            if i < 81 then
              if i < 80 then tree79 else tree80
            else
              if i < 82 then tree81 else tree82
          else
            if i < 85 then
              if i < 84 then tree83 else tree84
            else
              if i < 86 then
                tree85
              else
                if i < 87 then tree86 else tree87
        else
          if i < 93 then
            if i < 90 then
              if i < 89 then tree88 else tree89
            else
              if i < 91 then
                tree90
              else
                if i < 92 then tree91 else tree92
          else
            if i < 95 then
              if i < 94 then tree93 else tree94
            else
              if i < 96 then
                tree95
              else
                if i < 97 then tree96 else tree97
      else
        if i < 108 then
          if i < 103 then
            if i < 100 then
              if i < 99 then tree98 else tree99
            else
              if i < 101 then
                tree100
              else
                if i < 102 then tree101 else tree102
          else
            if i < 105 then
              if i < 104 then tree103 else tree104
            else
              if i < 106 then
                tree105
              else
                if i < 107 then tree106 else tree107
        else
          if i < 113 then
            if i < 110 then
              if i < 109 then tree108 else tree109
            else
              if i < 111 then
                tree110
              else
                if i < 112 then tree111 else tree112
          else
            if i < 115 then
              if i < 114 then tree113 else tree114
            else
              if i < 116 then
                tree115
              else
                if i < 117 then tree116 else tree117
    else
      if i < 138 then
        if i < 128 then
          if i < 123 then
            if i < 120 then
              if i < 119 then tree118 else tree119
            else
              if i < 121 then
                tree120
              else
                if i < 122 then tree121 else tree122
          else
            if i < 125 then
              if i < 124 then tree123 else tree124
            else
              if i < 126 then
                tree125
              else
                if i < 127 then tree126 else tree127
        else
          if i < 133 then
            if i < 130 then
              if i < 129 then tree128 else tree129
            else
              if i < 131 then
                tree130
              else
                if i < 132 then tree131 else tree132
          else
            if i < 135 then
              if i < 134 then tree133 else tree134
            else
              if i < 136 then
                tree135
              else
                if i < 137 then tree136 else tree137
      else
        if i < 148 then
          if i < 143 then
            if i < 140 then
              if i < 139 then tree138 else tree139
            else
              if i < 141 then
                tree140
              else
                if i < 142 then tree141 else tree142
          else
            if i < 145 then
              if i < 144 then tree143 else tree144
            else
              if i < 146 then
                tree145
              else
                if i < 147 then tree146 else tree147
        else
          if i < 153 then
            if i < 150 then
              if i < 149 then tree148 else tree149
            else
              if i < 151 then
                tree150
              else
                if i < 152 then tree151 else tree152
          else
            if i < 155 then
              if i < 154 then tree153 else tree154
            else
              if i < 156 then
                tree155
              else
                if i < 157 then tree156 else tree157

set_option linter.style.longLine.maxLineLength 121

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target51
