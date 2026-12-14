/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target53/TreeData/Branches0000/Roots0000
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target53/Upper.roots_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target53/Upper.roots_checked
   digest: Store the catalog-indexed adaptive prefix trees. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.PrefixTree

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target53

open D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven

private def tree0 : Tree 3 :=
  branch [ (0, leaf 72), (1, leaf 1899), (3, leaf 2659), (7, leaf 3335), (15, leaf 3938), (31, leaf 4356), (63, leaf
  4647), (127, leaf 4653), (255, branch [ (0, leaf 9), (1, leaf 31), (3, leaf 38), (7, leaf 42), (15, leaf 46), (31,
  leaf 50), (63, leaf 54), (127, leaf 58), (255, leaf 60), (511, branch [ (0, leaf 1), (1, leaf 2)])])]
private def tree1 : Tree 3 :=
  branch [ (0, leaf 4653), (128, leaf 72), (129, leaf 1899), (131, leaf 2659), (135, leaf 3335), (143, leaf 3938), (159,
  leaf 4356), (191, leaf 4647), (255, branch [ (0, leaf 60), (256, leaf 9), (257, leaf 31), (259, leaf 32)])]
private def tree2 : Tree 3 :=
  branch [ (0, leaf 72), (1, leaf 1899), (3, leaf 2659), (7, leaf 3335), (15, leaf 3938), (31, leaf 4356), (63, leaf
  4647), (127, leaf 4653), (255, branch [ (0, leaf 9), (1, leaf 14)])]
private def tree3 : Tree 3 :=
  branch [ (0, leaf 4653), (128, leaf 72), (129, leaf 1899), (131, leaf 2659), (135, leaf 3364), (143, leaf 3938), (159,
  leaf 4356), (191, leaf 4647), (255, branch [ (0, leaf 9), (1, leaf 14)])]
private def tree4 : Tree 3 :=
  branch [ (0, leaf 72), (1, leaf 1899), (3, leaf 2659), (7, leaf 3462), (15, leaf 3938), (31, leaf 4356), (63, leaf
  4647), (127, leaf 4653), (255, branch [ (0, leaf 9), (1, leaf 14)])]
private def tree5 : Tree 3 :=
  branch [ (0, leaf 4653), (128, leaf 72), (129, leaf 2193), (131, leaf 2897), (135, leaf 3462), (143, leaf 3938), (159,
  leaf 4356), (191, leaf 4647), (255, branch [ (0, leaf 9), (1, leaf 1)])]
private def tree6 : Tree 3 :=
  branch [ (0, leaf 72), (1, leaf 2193), (3, leaf 2897), (7, leaf 3462), (15, leaf 3938), (31, leaf 4505), (63, leaf
  4647), (127, leaf 4653), (255, branch [ (0, leaf 9), (1, leaf 1)])]
private def tree7 : Tree 3 :=
  branch [ (0, leaf 4653), (128, branch [ (0, leaf 2), (1, leaf 33), (3, leaf 39), (7, leaf 43), (15, leaf 47), (31,
  leaf 51), (63, leaf 55), (127, leaf 58), (255, leaf 60), (511, branch [ (0, leaf 3), (1, leaf 4)])]), (129, branch [
  (0, leaf 60), (256, leaf 4), (257, leaf 33), (259, leaf 36)]), (130, branch [ (0, leaf 2), (1, leaf 5)]), (131, branch
  [ (0, leaf 6), (1, leaf 5)]), (132, branch [ (0, leaf 2), (1, leaf 7)]), (133, branch [ (0, leaf 4), (1, leaf 7)]),
  (134, branch [ (0, leaf 2), (1, leaf 5)]), (135, branch [ (0, leaf 8), (1, leaf 5)]), (136, branch [ (0, leaf 2), (1,
  leaf 10)]), (137, branch [ (0, leaf 4), (1, leaf 10)]), (138, branch [ (0, leaf 2), (1, leaf 5)]), (139, branch [ (0,
  leaf 6), (1, leaf 5)]), (140, branch [ (0, leaf 2), (1, leaf 7)]), (141, branch [ (0, leaf 4), (1, leaf 7)]), (142,
  branch [ (0, leaf 2), (1, leaf 5)]), (143, branch [ (0, leaf 11), (1, leaf 5)]), (144, branch [ (0, leaf 2), (1, leaf
  16)]), (145, branch [ (0, leaf 4), (1, leaf 16)]), (146, branch [ (0, leaf 2), (1, leaf 5)]), (147, branch [ (0, leaf
  6), (1, leaf 5)]), (148, branch [ (0, leaf 2), (1, leaf 7)]), (149, branch [ (0, leaf 4), (1, leaf 7)]), (150, branch
  [ (0, leaf 2), (1, leaf 5)]), (151, branch [ (0, leaf 8), (1, leaf 5)]), (152, branch [ (0, leaf 2), (1, leaf 10)]),
  (153, branch [ (0, leaf 4), (1, leaf 10)]), (154, branch [ (0, leaf 2), (1, leaf 5)]), (155, branch [ (0, leaf 6), (1,
  leaf 5)]), (156, branch [ (0, leaf 2), (1, leaf 7)]), (157, branch [ (0, leaf 4), (1, leaf 7)]), (158, branch [ (0,
  leaf 2), (1, leaf 5)]), (159, branch [ (0, leaf 17), (1, leaf 5)]), (160, branch [ (0, leaf 2), (1, leaf 3)]), (161,
  branch [ (0, leaf 4), (1, leaf 3)]), (162, branch [ (0, leaf 2), (1, leaf 3)]), (163, branch [ (0, leaf 6), (1, leaf
  3)]), (164, branch [ (0, leaf 2), (1, leaf 3)]), (165, branch [ (0, leaf 4), (1, leaf 3)]), (166, branch [ (0, leaf
  2), (1, leaf 3)]), (167, branch [ (0, leaf 8), (1, leaf 3)]), (168, branch [ (0, leaf 2), (1, leaf 3)]), (169, branch
  [ (0, leaf 4), (1, leaf 3)]), (170, branch [ (0, leaf 2), (1, leaf 3)]), (171, branch [ (0, leaf 6), (1, leaf 3)]),
  (172, branch [ (0, leaf 2), (1, leaf 3)]), (173, branch [ (0, leaf 4), (1, leaf 3)]), (174, branch [ (0, leaf 2), (1,
  leaf 3)]), (175, branch [ (0, leaf 11), (1, leaf 3)]), (176, branch [ (0, leaf 2), (1, leaf 3)]), (177, branch [ (0,
  leaf 4), (1, leaf 3)]), (178, branch [ (0, leaf 2), (1, leaf 3)]), (179, branch [ (0, leaf 6), (1, leaf 3)]), (180,
  branch [ (0, leaf 2), (1, leaf 3)]), (181, branch [ (0, leaf 4), (1, leaf 3)]), (182, branch [ (0, leaf 2), (1, leaf
  3)]), (183, branch [ (0, leaf 8), (1, leaf 3)]), (184, branch [ (0, leaf 2), (1, leaf 3)]), (185, branch [ (0, leaf
  4), (1, leaf 3)]), (186, branch [ (0, leaf 2), (1, leaf 3)]), (187, branch [ (0, leaf 6), (1, leaf 3)]), (188, branch
  [ (0, leaf 2), (1, leaf 3)]), (189, branch [ (0, leaf 4), (1, leaf 3)]), (190, branch [ (0, leaf 2), (1, leaf 3)]),
  (191, branch [ (0, leaf 24), (1, leaf 3)]), (192, branch [ (0, leaf 2), (1, leaf 1)]), (193, branch [ (0, leaf 4), (1,
  leaf 1)]), (194, branch [ (0, leaf 2), (1, leaf 1)]), (195, branch [ (0, leaf 6), (1, leaf 1)]), (196, branch [ (0,
  leaf 2), (1, leaf 1)]), (197, branch [ (0, leaf 4), (1, leaf 1)]), (198, branch [ (0, leaf 2), (1, leaf 1)]), (199,
  branch [ (0, leaf 8), (1, leaf 1)]), (200, branch [ (0, leaf 2), (1, leaf 1)]), (201, branch [ (0, leaf 4), (1, leaf
  1)]), (202, branch [ (0, leaf 2), (1, leaf 1)]), (203, branch [ (0, leaf 6), (1, leaf 1)]), (204, branch [ (0, leaf
  2), (1, leaf 1)]), (205, branch [ (0, leaf 4), (1, leaf 1)]), (206, branch [ (0, leaf 2), (1, leaf 1)]), (207, branch
  [ (0, leaf 11), (1, leaf 1)]), (208, branch [ (0, leaf 2), (1, leaf 1)]), (209, branch [ (0, leaf 4), (1, leaf 1)]),
  (210, branch [ (0, leaf 2), (1, leaf 1)]), (211, branch [ (0, leaf 6), (1, leaf 1)]), (212, branch [ (0, leaf 2), (1,
  leaf 1)]), (213, branch [ (0, leaf 4), (1, leaf 1)]), (214, branch [ (0, leaf 2), (1, leaf 1)]), (215, branch [ (0,
  leaf 8), (1, leaf 1)]), (216, branch [ (0, leaf 2), (1, leaf 1)]), (217, branch [ (0, leaf 4), (1, leaf 1)]), (218,
  branch [ (0, leaf 2), (1, leaf 1)]), (219, branch [ (0, leaf 6), (1, leaf 1)]), (220, branch [ (0, leaf 2), (1, leaf
  1)]), (221, branch [ (0, leaf 4), (1, leaf 1)]), (222, branch [ (0, leaf 2), (1, leaf 1)]), (223, branch [ (0, leaf
  17), (1, leaf 1)]), (224, branch [ (0, leaf 2), (1, leaf 1)]), (225, branch [ (0, leaf 4), (1, leaf 1)]), (226, branch
  [ (0, leaf 2), (1, leaf 1)]), (227, branch [ (0, leaf 6), (1, leaf 1)]), (228, branch [ (0, leaf 2), (1, leaf 1)]),
  (229, branch [ (0, leaf 4), (1, leaf 1)]), (230, branch [ (0, leaf 2), (1, leaf 1)]), (231, branch [ (0, leaf 8), (1,
  leaf 1)]), (232, branch [ (0, leaf 2), (1, leaf 1)]), (233, branch [ (0, leaf 4), (1, leaf 1)]), (234, branch [ (0,
  leaf 2), (1, leaf 1)]), (235, branch [ (0, leaf 6), (1, leaf 1)]), (236, branch [ (0, leaf 2), (1, leaf 1)]), (237,
  branch [ (0, leaf 4), (1, leaf 1)]), (238, branch [ (0, leaf 2), (1, leaf 1)]), (239, branch [ (0, leaf 11), (1, leaf
  1)]), (240, branch [ (0, leaf 2), (1, leaf 1)]), (241, branch [ (0, leaf 4), (1, leaf 1)]), (242, branch [ (0, leaf
  2), (1, leaf 1)]), (243, branch [ (0, leaf 6), (1, leaf 1)]), (244, branch [ (0, leaf 2), (1, leaf 1)]), (245, branch
  [ (0, leaf 4), (1, leaf 1)]), (246, branch [ (0, leaf 2), (1, leaf 1)]), (247, branch [ (0, leaf 8), (1, leaf 1)]),
  (248, branch [ (0, leaf 2), (1, leaf 1)]), (249, branch [ (0, leaf 4), (1, leaf 1)]), (250, branch [ (0, leaf 2), (1,
  leaf 1)]), (251, branch [ (0, leaf 6), (1, leaf 1)]), (252, branch [ (0, leaf 2), (1, leaf 1)]), (253, branch [ (0,
  leaf 4), (1, leaf 1)]), (254, branch [ (0, leaf 2), (1, leaf 1)]), (255, branch [ (0, leaf 58), (128, leaf 60), (384,
  branch [ (0, leaf 5), (1, leaf 6)]), (385, leaf 1), (386, leaf 32), (388, leaf 40), (392, leaf 44), (400, leaf 48),
  (416, leaf 52), (448, leaf 56)])]
private def tree8 : Tree 3 :=
  branch [ (0, leaf 148), (1, leaf 1914), (3, leaf 2653), (7, leaf 3313), (15, leaf 3907), (31, leaf 4358), (63, leaf
  4833)]
private def tree9 : Tree 3 :=
  branch [ (0, leaf 148), (1, leaf 1914), (3, leaf 2653), (7, leaf 3313), (15, leaf 3907), (31, leaf 4358), (63, leaf
  4833)]
private def tree10 : Tree 3 :=
  branch [ (0, leaf 148), (1, leaf 1914), (3, leaf 2653), (7, leaf 3313), (15, leaf 3907), (31, leaf 4358), (63, leaf
  4836)]
private def tree11 : Tree 3 :=
  branch [ (0, leaf 148), (1, leaf 1914), (3, leaf 2653), (7, leaf 3313), (15, leaf 3907), (31, leaf 4358), (63, leaf
  4650), (127, leaf 4686), (255, branch [ (0, leaf 25), (1, leaf 26)])]
private def tree12 : Tree 3 :=
  branch [ (0, leaf 4686), (128, leaf 148), (129, leaf 1914), (131, leaf 2653), (135, leaf 3313), (143, leaf 3907),
  (159, leaf 4358), (191, leaf 4836)]
private def tree13 : Tree 3 :=
  branch [ (0, leaf 148), (1, leaf 1914), (3, leaf 2653), (7, leaf 3313), (15, leaf 3907), (31, leaf 4358), (63, leaf
  4837)]
private def tree14 : Tree 3 :=
  branch [ (0, leaf 148), (1, leaf 1914), (3, leaf 2653), (7, leaf 3313), (15, leaf 3907), (31, leaf 4358), (63, leaf
  4833)]
private def tree15 : Tree 3 :=
  branch [ (0, leaf 148), (1, leaf 1914), (3, leaf 2653), (7, leaf 3313), (15, leaf 3907), (31, leaf 4358), (63, leaf
  4837)]
private def tree16 : Tree 3 :=
  branch [ (0, leaf 148), (1, leaf 1914), (3, leaf 2653), (7, leaf 3406), (15, leaf 3907), (31, leaf 4358), (63, leaf
  4369)]
private def tree17 : Tree 3 :=
  branch [ (0, leaf 148), (1, leaf 1914), (3, leaf 2653), (7, leaf 3313), (15, leaf 3907), (31, leaf 4358), (63, leaf
  4836)]
private def tree18 : Tree 3 :=
  branch [ (0, leaf 148), (1, leaf 1914), (3, leaf 2653), (7, leaf 3516), (15, leaf 3907), (31, leaf 4358), (63, leaf
  4369)]
private def tree19 : Tree 3 :=
  branch [ (0, leaf 717), (1, leaf 2103), (3, leaf 2061)]
private def tree20 : Tree 3 :=
  branch [ (0, leaf 148), (1, leaf 1914), (3, leaf 2653), (7, leaf 3313), (15, leaf 3907), (31, leaf 4358), (63, leaf
  4837)]
private def tree21 : Tree 3 :=
  branch [ (0, leaf 1174), (1, leaf 2349), (3, leaf 2061)]
private def tree22 : Tree 3 :=
  branch [ (0, leaf 148), (1, leaf 1914), (3, leaf 2653), (7, leaf 3516), (15, leaf 3907), (31, leaf 4358), (63, leaf
  4369)]
private def tree23 : Tree 3 :=
  branch [ (0, leaf 4686), (128, branch [ (0, leaf 12), (1, leaf 35), (3, leaf 34)]), (129, branch [ (0, leaf 12), (1,
  leaf 35), (3, leaf 34)]), (130, leaf 2061), (132, leaf 3030), (136, leaf 3538), (144, leaf 3966), (160, leaf 4369),
  (192, branch [ (0, leaf 12), (1, leaf 1)]), (193, branch [ (0, leaf 12), (1, leaf 1)])]
private def tree24 : Tree 3 :=
  branch [ (0, leaf 96), (1, leaf 1896), (3, leaf 2653), (7, leaf 3313), (15, leaf 3891), (31, leaf 4355), (63, leaf
  4834)]
private def tree25 : Tree 3 :=
  branch [ (0, leaf 96), (1, leaf 1896), (3, leaf 2653), (7, leaf 3313), (15, leaf 3891), (31, leaf 4355), (63, leaf
  4838)]
private def tree26 : Tree 3 :=
  branch [ (0, leaf 96), (1, leaf 1896), (3, leaf 2653), (7, leaf 3313), (15, leaf 3891), (31, leaf 4355), (63, leaf
  4844)]
private def tree27 : Tree 3 :=
  branch [ (0, leaf 96), (1, leaf 1896), (3, leaf 2653), (7, leaf 3313), (15, leaf 3891), (31, leaf 4355), (63, leaf
  4838)]
private def tree28 : Tree 3 :=
  branch [ (0, leaf 96), (1, leaf 1896), (3, leaf 2653), (7, leaf 3381), (15, leaf 3891), (31, leaf 4355), (63, leaf
  4855)]
private def tree29 : Tree 3 :=
  branch [ (0, leaf 96), (1, leaf 1896), (3, leaf 2653), (7, leaf 3313), (15, leaf 3891), (31, leaf 4355), (63, leaf
  4834)]
private def tree30 : Tree 3 :=
  branch [ (0, leaf 96), (1, leaf 1896), (3, leaf 2653), (7, leaf 3313), (15, leaf 3891), (31, leaf 4355), (63, leaf
  4844)]
private def tree31 : Tree 3 :=
  branch [ (0, leaf 96), (1, leaf 1896), (3, leaf 2653), (7, leaf 3313), (15, leaf 3891), (31, leaf 4355), (63, leaf
  4838)]
private def tree32 : Tree 3 :=
  branch [ (0, leaf 96), (1, leaf 1896), (3, leaf 2653), (7, leaf 3313), (15, leaf 3891), (31, leaf 4355), (63, leaf
  4838)]
private def tree33 : Tree 3 :=
  branch [ (0, leaf 96), (1, leaf 1896), (3, leaf 2653), (7, leaf 3381), (15, leaf 3891), (31, leaf 4355), (63, leaf
  4389)]
private def tree34 : Tree 3 :=
  branch [ (0, leaf 291), (1, leaf 397)]
private def tree35 : Tree 3 :=
  branch [ (0, leaf 96), (1, leaf 1896), (3, leaf 2653), (7, leaf 3313), (15, leaf 3891), (31, leaf 4355), (63, leaf
  4844)]
private def tree36 : Tree 3 :=
  branch [ (0, leaf 96), (1, leaf 1896), (3, leaf 2653), (7, leaf 3313), (15, leaf 3891), (31, leaf 4355), (63, leaf
  4838)]
private def tree37 : Tree 3 :=
  branch [ (0, leaf 96), (1, leaf 1896), (3, leaf 2653), (7, leaf 3381), (15, leaf 3891), (31, leaf 4355), (63, leaf
  4855)]
private def tree38 : Tree 3 :=
  branch [ (0, leaf 96), (1, leaf 1896), (3, leaf 2653), (7, leaf 3381), (15, leaf 3891), (31, leaf 4355), (63, leaf
  4389)]
private def tree39 : Tree 3 :=
  branch [ (0, leaf 291), (1, leaf 397)]
private def tree40 : Tree 3 :=
  branch [ (0, leaf 96), (1, leaf 1896), (3, leaf 2653), (7, leaf 3313), (15, leaf 3891), (31, leaf 4355), (63, leaf
  4838)]
private def tree41 : Tree 3 :=
  branch [ (0, leaf 96), (1, leaf 1896), (3, leaf 2653), (7, leaf 3381), (15, leaf 3891), (31, leaf 4355), (63, leaf
  4389)]
private def tree42 : Tree 3 :=
  branch [ (0, leaf 291), (1, leaf 397)]
private def tree43 : Tree 3 :=
  branch [ (0, leaf 1175), (1, leaf 397)]
private def tree44 : Tree 3 :=
  branch [ (0, leaf 96), (1, leaf 1896), (3, leaf 2653), (7, leaf 3381), (15, leaf 3891), (31, leaf 4355), (63, leaf
  4389)]
private def tree45 : Tree 3 :=
  branch [ (0, leaf 291), (1, leaf 397)]
private def tree46 : Tree 3 :=
  branch [ (0, leaf 4747), (128, branch [ (0, leaf 18), (1, leaf 19)]), (129, leaf 397), (130, leaf 2061), (132, leaf
  2898), (136, leaf 3622), (144, leaf 4156), (160, leaf 4389), (192, branch [ (0, leaf 18), (1, leaf 19)])]
private def tree47 : Tree 3 :=
  branch [ (0, leaf 22), (1, leaf 1877), (3, leaf 2651), (7, leaf 3303), (15, leaf 3891), (31, leaf 4355), (63, leaf
  4847)]
private def tree48 : Tree 3 :=
  branch [ (0, leaf 22), (1, leaf 1877), (3, leaf 2651), (7, leaf 3303), (15, leaf 3891), (31, leaf 4355), (63, leaf
  4865)]
private def tree49 : Tree 3 :=
  branch [ (0, leaf 22), (1, leaf 1877), (3, leaf 2651), (7, leaf 3303), (15, leaf 3891), (31, leaf 4355), (63, leaf
  4900)]
private def tree50 : Tree 3 :=
  branch [ (0, leaf 291), (1, leaf 1994), (3, leaf 2788), (7, leaf 3517), (15, leaf 3918), (31, leaf 4917)]
private def tree51 : Tree 3 :=
  branch [ (0, leaf 22), (1, leaf 1877), (3, leaf 2651), (7, leaf 3303), (15, leaf 3891), (31, leaf 4355), (63, leaf
  4865)]
private def tree52 : Tree 3 :=
  branch [ (0, leaf 22), (1, leaf 1877), (3, leaf 2651), (7, leaf 3303), (15, leaf 3891), (31, leaf 4355), (63, leaf
  4390)]
private def tree53 : Tree 3 :=
  branch [ (0, leaf 291), (1, leaf 1994), (3, leaf 2102)]
private def tree54 : Tree 3 :=
  branch [ (0, leaf 22), (1, leaf 1877), (3, leaf 2651), (7, leaf 3303), (15, leaf 3891), (31, leaf 4355), (63, leaf
  4847)]
private def tree55 : Tree 3 :=
  branch [ (0, leaf 22), (1, leaf 1877), (3, leaf 2651), (7, leaf 3303), (15, leaf 3891), (31, leaf 4355), (63, leaf
  4865)]
private def tree56 : Tree 3 :=
  branch [ (0, leaf 22), (1, leaf 1877), (3, leaf 2651), (7, leaf 3303), (15, leaf 3891), (31, leaf 4355), (63, leaf
  4900)]
private def tree57 : Tree 3 :=
  branch [ (0, leaf 291), (1, leaf 1994), (3, leaf 2788), (7, leaf 3517), (15, leaf 3918), (31, leaf 4917)]
private def tree58 : Tree 3 :=
  branch [ (0, leaf 22), (1, leaf 1877), (3, leaf 2651), (7, leaf 3303), (15, leaf 3891), (31, leaf 4355), (63, leaf
  4390)]
private def tree59 : Tree 3 :=
  branch [ (0, leaf 707), (1, leaf 557)]
private def tree60 : Tree 3 :=
  branch [ (0, leaf 22), (1, leaf 1877), (3, leaf 2651), (7, leaf 3303), (15, leaf 3891), (31, leaf 4355), (63, leaf
  4865)]
private def tree61 : Tree 3 :=
  branch [ (0, leaf 22), (1, leaf 1877), (3, leaf 2651), (7, leaf 3303), (15, leaf 3891), (31, leaf 4355), (63, leaf
  4390)]
private def tree62 : Tree 3 :=
  branch [ (0, leaf 291), (1, leaf 1994), (3, leaf 2102)]
private def tree63 : Tree 3 :=
  branch [ (0, leaf 1176), (1, leaf 557)]
private def tree64 : Tree 3 :=
  branch [ (0, leaf 22), (1, leaf 1877), (3, leaf 2651), (7, leaf 3303), (15, leaf 3891), (31, leaf 4355), (63, leaf
  4390)]
private def tree65 : Tree 3 :=
  branch [ (0, leaf 707), (1, leaf 557)]
private def tree66 : Tree 3 :=
  branch [ (0, leaf 4660), (128, branch [ (0, leaf 13), (1, leaf 20)]), (129, leaf 557), (130, leaf 2102), (132, leaf
  2898), (136, leaf 3518), (144, leaf 4157), (160, leaf 4390), (192, branch [ (0, leaf 13), (1, leaf 20)])]
private def tree67 : Tree 3 :=
  branch [ (0, leaf 22), (1, leaf 1877), (3, leaf 2651), (7, leaf 3303), (15, leaf 3902), (31, leaf 4377), (63, leaf
  4874)]
private def tree68 : Tree 3 :=
  branch [ (0, leaf 22), (1, leaf 1877), (3, leaf 2651), (7, leaf 3303), (15, leaf 3902), (31, leaf 4377), (63, leaf
  4391)]
private def tree69 : Tree 3 :=
  branch [ (0, leaf 398), (1, leaf 1994), (3, leaf 2788), (7, leaf 2835)]
private def tree70 : Tree 3 :=
  branch [ (0, leaf 22), (1, leaf 1877), (3, leaf 2651), (7, leaf 3303), (15, leaf 3902), (31, leaf 4377), (63, leaf
  4391)]
private def tree71 : Tree 3 :=
  branch [ (0, leaf 398), (1, leaf 558)]
private def tree72 : Tree 3 :=
  branch [ (0, leaf 22), (1, leaf 1877), (3, leaf 2651), (7, leaf 3303), (15, leaf 3902), (31, leaf 4377), (63, leaf
  4874)]
private def tree73 : Tree 3 :=
  branch [ (0, leaf 22), (1, leaf 1877), (3, leaf 2651), (7, leaf 3303), (15, leaf 3902), (31, leaf 4377), (63, leaf
  4391)]
private def tree74 : Tree 3 :=
  branch [ (0, leaf 707), (1, leaf 1994), (3, leaf 2788), (7, leaf 2835)]
private def tree75 : Tree 3 :=
  branch [ (0, leaf 398), (1, leaf 558)]
private def tree76 : Tree 3 :=
  branch [ (0, leaf 22), (1, leaf 1877), (3, leaf 2651), (7, leaf 3303), (15, leaf 3902), (31, leaf 4377), (63, leaf
  4391)]
private def tree77 : Tree 3 :=
  branch [ (0, leaf 1177), (1, leaf 558)]
private def tree78 : Tree 3 :=
  branch [ (0, leaf 4748), (128, branch [ (0, leaf 13), (1, leaf 21)]), (129, leaf 558), (130, leaf 2350), (132, leaf
  2835), (136, leaf 3518), (144, leaf 4059), (160, leaf 4391), (192, branch [ (0, leaf 13), (1, leaf 21)])]
private def tree79 : Tree 3 :=
  branch [ (0, leaf 398), (1, leaf 2194), (3, leaf 2899), (7, leaf 3519), (15, leaf 4058), (31, leaf 4453), (63, leaf
  4360)]
private def tree80 : Tree 3 :=
  branch [ (0, leaf 398), (1, leaf 559)]
private def tree81 : Tree 3 :=
  branch [ (0, leaf 398), (1, leaf 559)]
private def tree82 : Tree 3 :=
  branch [ (0, leaf 1178), (1, leaf 2194), (3, leaf 2899), (7, leaf 3519), (15, leaf 4058), (31, leaf 4453), (63, leaf
  4360)]
private def tree83 : Tree 3 :=
  branch [ (0, leaf 1179), (1, leaf 559)]
private def tree84 : Tree 3 :=
  branch [ (0, leaf 4749), (128, branch [ (0, leaf 22), (1, leaf 23)]), (129, leaf 559), (130, leaf 2351), (132, leaf
  3031), (136, leaf 3623), (144, leaf 4059), (160, leaf 4360), (192, branch [ (0, leaf 22), (1, leaf 23)])]
private def tree85 : Tree 3 :=
  branch [ (0, leaf 1180), (1, leaf 223)]
private def tree86 : Tree 3 :=
  branch [ (0, leaf 4928), (1, leaf 223), (2, leaf 2019), (64, branch [ (0, leaf 27), (1, leaf 15)]), (68, leaf 3032),
  (72, leaf 3624), (80, leaf 4158), (96, leaf 4360), (128, branch [ (0, leaf 28), (1, leaf 15)]), (192, branch [ (0,
  leaf 57), (64, leaf 59), (192, branch [ (0, leaf 7), (1, leaf 8)]), (193, leaf 15), (194, leaf 37), (196, leaf 41),
  (200, leaf 45), (208, leaf 49), (224, leaf 53), (448, leaf 61)])]
private def tree87 : Tree 3 :=
  branch [ (0, leaf 72), (1, leaf 1899), (3, leaf 2659), (7, leaf 3301), (15, leaf 3908), (31, leaf 4356), (63, leaf
  4842)]
private def tree88 : Tree 3 :=
  branch [ (0, leaf 72), (1, leaf 1899), (3, leaf 2659), (7, leaf 3301), (15, leaf 3908), (31, leaf 4356), (63, leaf
  4835)]
private def tree89 : Tree 3 :=
  branch [ (0, leaf 72), (1, leaf 1899), (3, leaf 2659), (7, leaf 3301), (15, leaf 3908), (31, leaf 4356), (63, leaf
  4842)]
private def tree90 : Tree 3 :=
  branch [ (0, leaf 72), (1, leaf 1899), (3, leaf 2659), (7, leaf 3301), (15, leaf 3908), (31, leaf 4356), (63, leaf
  4839)]
private def tree91 : Tree 3 :=
  branch [ (0, leaf 72), (1, leaf 1899), (3, leaf 2659), (7, leaf 3353), (15, leaf 3908), (31, leaf 4937)]
private def tree92 : Tree 3 :=
  branch [ (0, leaf 31), (1, leaf 1899), (3, leaf 2659), (7, leaf 3301), (15, leaf 3908), (31, leaf 4356), (63, leaf
  4842)]
private def tree93 : Tree 3 :=
  branch [ (0, leaf 72), (1, leaf 1899), (3, leaf 2659), (7, leaf 3301), (15, leaf 3908), (31, leaf 4356), (63, leaf
  4839)]
private def tree94 : Tree 3 :=
  branch [ (0, leaf 72), (1, leaf 2195), (3, leaf 2706), (7, leaf 3301), (15, leaf 4015), (31, leaf 4356), (63, leaf
  4854)]
private def tree95 : Tree 3 :=
  branch [ (0, leaf 72), (1, leaf 1899), (3, leaf 2659), (7, leaf 3353), (15, leaf 3908), (31, leaf 4937)]
private def tree96 : Tree 3 :=
  branch [ (0, leaf 72), (1, leaf 1899), (3, leaf 2659), (7, leaf 3353), (15, leaf 3908), (31, leaf 4937)]
private def tree97 : Tree 3 :=
  branch [ (0, leaf 31), (1, leaf 1875), (3, leaf 2659), (7, leaf 3301), (15, leaf 3889), (31, leaf 4356), (63, leaf
  4839)]
private def tree98 : Tree 3 :=
  branch [ (0, leaf 72), (1, leaf 2013), (3, leaf 2706), (7, leaf 3301), (15, leaf 4015), (31, leaf 4356), (63, leaf
  4378)]
private def tree99 : Tree 3 :=
  branch [ (0, leaf 31), (1, leaf 1884), (3, leaf 2659), (7, leaf 3353), (15, leaf 3908), (31, leaf 4937)]
private def tree100 : Tree 3 :=
  branch [ (0, leaf 72), (1, leaf 1899), (3, leaf 2659), (7, leaf 3353), (15, leaf 3908), (31, leaf 3898)]
private def tree101 : Tree 3 :=
  branch [ (0, leaf 1181), (1, leaf 1899), (3, leaf 2659), (7, leaf 3353), (15, leaf 3908), (31, leaf 4937)]
private def tree102 : Tree 3 :=
  branch [ (0, leaf 31), (1, leaf 2195), (3, leaf 2706), (7, leaf 3301), (15, leaf 4015), (31, leaf 4356), (63, leaf
  4378)]
private def tree103 : Tree 3 :=
  branch [ (0, leaf 31), (1, leaf 1875), (3, leaf 2659), (7, leaf 3353), (15, leaf 3889), (31, leaf 3898)]
private def tree104 : Tree 3 :=
  branch [ (0, leaf 72), (1, leaf 171)]
private def tree105 : Tree 3 :=
  branch [ (0, leaf 117), (1, leaf 1884), (3, leaf 2659), (7, leaf 3353), (15, leaf 3908), (31, leaf 4937)]
private def tree106 : Tree 3 :=
  branch [ (0, leaf 31), (1, leaf 171)]
private def tree107 : Tree 3 :=
  branch [ (0, leaf 62), (1, leaf 1875), (3, leaf 2659), (7, leaf 3353), (15, leaf 3889), (31, leaf 3898)]
private def tree108 : Tree 3 :=
  branch [ (0, leaf 4687), (128, leaf 4671)]
private def tree109 : Tree 3 :=
  branch [ (0, leaf 17), (1, leaf 1900), (3, leaf 3033), (7, leaf 3520), (15, leaf 3892), (31, leaf 4937)]
private def tree110 : Tree 3 :=
  branch [ (0, leaf 17), (1, leaf 1900), (3, leaf 2652), (7, leaf 3302), (15, leaf 3892), (31, leaf 4371), (63, leaf
  4848)]
private def tree111 : Tree 3 :=
  branch [ (0, leaf 17), (1, leaf 1900), (3, leaf 2706), (7, leaf 3406), (15, leaf 3892), (31, leaf 4371), (63, leaf
  4839)]
private def tree112 : Tree 3 :=
  branch [ (0, leaf 17), (1, leaf 1945), (3, leaf 2706), (7, leaf 3625), (15, leaf 3929), (31, leaf 4371), (63, leaf
  4854)]
private def tree113 : Tree 3 :=
  branch [ (0, leaf 17), (1, leaf 1900), (3, leaf 2652), (7, leaf 3302), (15, leaf 3892), (31, leaf 4937)]
private def tree114 : Tree 3 :=
  branch [ (0, leaf 17), (1, leaf 1900), (3, leaf 3034), (7, leaf 3520), (15, leaf 3892), (31, leaf 4937)]
private def tree115 : Tree 3 :=
  branch [ (0, leaf 258), (1, leaf 1900), (3, leaf 2652), (7, leaf 3302), (15, leaf 3892), (31, leaf 4945)]
private def tree116 : Tree 3 :=
  branch [ (0, leaf 258), (1, leaf 1900), (3, leaf 2652), (7, leaf 3302), (15, leaf 3892), (31, leaf 4945)]
private def tree117 : Tree 3 :=
  branch [ (0, leaf 17), (1, leaf 1875), (3, leaf 2652), (7, leaf 3302), (15, leaf 3889), (31, leaf 4371), (63, leaf
  4839)]
private def tree118 : Tree 3 :=
  branch [ (0, leaf 17), (1, leaf 1945), (3, leaf 2706), (7, leaf 3431), (15, leaf 3929), (31, leaf 4371), (63, leaf
  4378)]
private def tree119 : Tree 3 :=
  branch [ (0, leaf 17), (1, leaf 1945), (3, leaf 2706), (7, leaf 3406), (15, leaf 3929), (31, leaf 4371), (63, leaf
  4405)]
private def tree120 : Tree 3 :=
  branch [ (0, leaf 17), (1, leaf 1884), (3, leaf 2652), (7, leaf 3302), (15, leaf 3892), (31, leaf 4937)]
private def tree121 : Tree 3 :=
  branch [ (0, leaf 17), (1, leaf 1900), (3, leaf 2652), (7, leaf 3302), (15, leaf 3892), (31, leaf 3898)]
private def tree122 : Tree 3 :=
  branch [ (0, leaf 17), (1, leaf 1900), (3, leaf 2900), (7, leaf 3406), (15, leaf 3892), (31, leaf 4061)]
private def tree123 : Tree 3 :=
  branch [ (0, leaf 258), (1, leaf 1900), (3, leaf 2652), (7, leaf 3302), (15, leaf 3892), (31, leaf 4945)]
private def tree124 : Tree 3 :=
  branch [ (0, leaf 258), (1, leaf 1900), (3, leaf 2652), (7, leaf 3302), (15, leaf 3892), (31, leaf 4945)]
private def tree125 : Tree 3 :=
  branch [ (0, leaf 881), (1, leaf 1900), (3, leaf 2652), (7, leaf 3302), (15, leaf 3892), (31, leaf 4937)]
private def tree126 : Tree 3 :=
  branch [ (0, leaf 17), (1, leaf 1945), (3, leaf 2706), (7, leaf 3431), (15, leaf 3929), (31, leaf 4371), (63, leaf
  4378)]
private def tree127 : Tree 3 :=
  branch [ (0, leaf 17), (1, leaf 1875), (3, leaf 2652), (7, leaf 3302), (15, leaf 3889), (31, leaf 3898)]
private def tree128 : Tree 3 :=
  branch [ (0, leaf 17), (1, leaf 171)]
private def tree129 : Tree 3 :=
  branch [ (0, leaf 17), (1, leaf 171)]
private def tree130 : Tree 3 :=
  branch [ (0, leaf 62), (1, leaf 1875), (3, leaf 2652), (7, leaf 3302), (15, leaf 3889), (31, leaf 3930)]
private def tree131 : Tree 3 :=
  branch [ (0, leaf 258), (1, leaf 1945), (3, leaf 1928)]
private def tree132 : Tree 3 :=
  branch [ (0, leaf 117), (1, leaf 1884), (3, leaf 2652), (7, leaf 3302), (15, leaf 3892), (31, leaf 4937)]
private def tree133 : Tree 3 :=
  branch [ (0, leaf 17), (1, leaf 171)]
private def tree134 : Tree 3 :=
  branch [ (0, leaf 258), (1, leaf 1945), (3, leaf 1928)]
private def tree135 : Tree 3 :=
  branch [ (0, leaf 62), (1, leaf 1875), (3, leaf 2652), (7, leaf 3302), (15, leaf 3889), (31, leaf 3898)]
private def tree136 : Tree 3 :=
  branch [ (0, leaf 4699), (128, leaf 4700)]
private def tree137 : Tree 3 :=
  branch [ (0, leaf 29), (1, leaf 1883), (3, leaf 2655), (7, leaf 3301), (15, leaf 3890), (31, leaf 4359), (63, leaf
  4850)]
private def tree138 : Tree 3 :=
  branch [ (0, leaf 292), (1, leaf 1935), (3, leaf 2655), (7, leaf 3301), (15, leaf 3890), (31, leaf 4359), (63, leaf
  4842)]
private def tree139 : Tree 3 :=
  branch [ (0, leaf 29), (1, leaf 1883), (3, leaf 2655), (7, leaf 3301), (15, leaf 3890), (31, leaf 4359), (63, leaf
  4862)]
private def tree140 : Tree 3 :=
  branch [ (0, leaf 29), (1, leaf 1883), (3, leaf 2655), (7, leaf 3301), (15, leaf 3890), (31, leaf 4359), (63, leaf
  4897)]
private def tree141 : Tree 3 :=
  branch [ (0, leaf 29), (1, leaf 1883), (3, leaf 2789), (7, leaf 3382), (15, leaf 3984), (31, leaf 4910)]
private def tree142 : Tree 3 :=
  branch [ (0, leaf 31), (1, leaf 1935), (3, leaf 2655), (7, leaf 3301), (15, leaf 3890), (31, leaf 4359), (63, leaf
  4842)]
private def tree143 : Tree 3 :=
  branch [ (0, leaf 29), (1, leaf 1883), (3, leaf 2655), (7, leaf 3301), (15, leaf 3890), (31, leaf 4359), (63, leaf
  4862)]
private def tree144 : Tree 3 :=
  branch [ (0, leaf 292), (1, leaf 1935), (3, leaf 2655), (7, leaf 3301), (15, leaf 3890), (31, leaf 4359), (63, leaf
  4862)]
private def tree145 : Tree 3 :=
  branch [ (0, leaf 29), (1, leaf 1883), (3, leaf 2655), (7, leaf 3301), (15, leaf 3890), (31, leaf 4359), (63, leaf
  4897)]
private def tree146 : Tree 3 :=
  branch [ (0, leaf 29), (1, leaf 1883), (3, leaf 2655), (7, leaf 3301), (15, leaf 3890), (31, leaf 4359), (63, leaf
  4897)]
private def tree147 : Tree 3 :=
  branch [ (0, leaf 29), (1, leaf 1883), (3, leaf 2790), (7, leaf 3382), (15, leaf 3985), (31, leaf 4910)]
private def tree148 : Tree 3 :=
  branch [ (0, leaf 29), (1, leaf 1883), (3, leaf 2789), (7, leaf 3521), (15, leaf 3984), (31, leaf 4910)]
private def tree149 : Tree 3 :=
  branch [ (0, leaf 29), (1, leaf 1883), (3, leaf 2655), (7, leaf 3301), (15, leaf 3890), (31, leaf 4945)]
private def tree150 : Tree 3 :=
  branch [ (0, leaf 292), (1, leaf 1935), (3, leaf 2655), (7, leaf 3301), (15, leaf 3890), (31, leaf 4945)]
private def tree151 : Tree 3 :=
  branch [ (0, leaf 29), (1, leaf 1883), (3, leaf 2655), (7, leaf 3301), (15, leaf 3890), (31, leaf 4945)]
private def tree152 : Tree 3 :=
  branch [ (0, leaf 29), (1, leaf 1883), (3, leaf 2655), (7, leaf 3301), (15, leaf 3890), (31, leaf 4945)]
private def tree153 : Tree 3 :=
  branch [ (0, leaf 29), (1, leaf 1883), (3, leaf 2655), (7, leaf 3301), (15, leaf 3890), (31, leaf 4945)]
private def tree154 : Tree 3 :=
  branch [ (0, leaf 29), (1, leaf 1883), (3, leaf 2789), (7, leaf 3382), (15, leaf 3984), (31, leaf 4910)]
private def tree155 : Tree 3 :=
  branch [ (0, leaf 31), (1, leaf 1875), (3, leaf 2655), (7, leaf 3301), (15, leaf 3889), (31, leaf 4359), (63, leaf
  4862)]
private def tree156 : Tree 3 :=
  branch [ (0, leaf 29), (1, leaf 1883), (3, leaf 2655), (7, leaf 3301), (15, leaf 3890), (31, leaf 4359), (63, leaf
  4404)]

def rootsFrom0000 (i : Nat) : Tree 3 :=
  if i < 78 then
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
      if i < 58 then
        if i < 48 then
          if i < 43 then
            if i < 41 then
              if i < 40 then tree39 else tree40
            else
              if i < 42 then tree41 else tree42
          else
            if i < 45 then
              if i < 44 then tree43 else tree44
            else
              if i < 46 then
                tree45
              else
                if i < 47 then tree46 else tree47
        else
          if i < 53 then
            if i < 50 then
              if i < 49 then tree48 else tree49
            else
              if i < 51 then
                tree50
              else
                if i < 52 then tree51 else tree52
          else
            if i < 55 then
              if i < 54 then tree53 else tree54
            else
              if i < 56 then
                tree55
              else
                if i < 57 then tree56 else tree57
      else
        if i < 68 then
          if i < 63 then
            if i < 60 then
              if i < 59 then tree58 else tree59
            else
              if i < 61 then
                tree60
              else
                if i < 62 then tree61 else tree62
          else
            if i < 65 then
              if i < 64 then tree63 else tree64
            else
              if i < 66 then
                tree65
              else
                if i < 67 then tree66 else tree67
        else
          if i < 73 then
            if i < 70 then
              if i < 69 then tree68 else tree69
            else
              if i < 71 then
                tree70
              else
                if i < 72 then tree71 else tree72
          else
            if i < 75 then
              if i < 74 then tree73 else tree74
            else
              if i < 76 then
                tree75
              else
                if i < 77 then tree76 else tree77
  else
    if i < 117 then
      if i < 97 then
        if i < 87 then
          if i < 82 then
            if i < 80 then
              if i < 79 then tree78 else tree79
            else
              if i < 81 then tree80 else tree81
          else
            if i < 84 then
              if i < 83 then tree82 else tree83
            else
              if i < 85 then
                tree84
              else
                if i < 86 then tree85 else tree86
        else
          if i < 92 then
            if i < 89 then
              if i < 88 then tree87 else tree88
            else
              if i < 90 then
                tree89
              else
                if i < 91 then tree90 else tree91
          else
            if i < 94 then
              if i < 93 then tree92 else tree93
            else
              if i < 95 then
                tree94
              else
                if i < 96 then tree95 else tree96
      else
        if i < 107 then
          if i < 102 then
            if i < 99 then
              if i < 98 then tree97 else tree98
            else
              if i < 100 then
                tree99
              else
                if i < 101 then tree100 else tree101
          else
            if i < 104 then
              if i < 103 then tree102 else tree103
            else
              if i < 105 then
                tree104
              else
                if i < 106 then tree105 else tree106
        else
          if i < 112 then
            if i < 109 then
              if i < 108 then tree107 else tree108
            else
              if i < 110 then
                tree109
              else
                if i < 111 then tree110 else tree111
          else
            if i < 114 then
              if i < 113 then tree112 else tree113
            else
              if i < 115 then
                tree114
              else
                if i < 116 then tree115 else tree116
    else
      if i < 137 then
        if i < 127 then
          if i < 122 then
            if i < 119 then
              if i < 118 then tree117 else tree118
            else
              if i < 120 then
                tree119
              else
                if i < 121 then tree120 else tree121
          else
            if i < 124 then
              if i < 123 then tree122 else tree123
            else
              if i < 125 then
                tree124
              else
                if i < 126 then tree125 else tree126
        else
          if i < 132 then
            if i < 129 then
              if i < 128 then tree127 else tree128
            else
              if i < 130 then
                tree129
              else
                if i < 131 then tree130 else tree131
          else
            if i < 134 then
              if i < 133 then tree132 else tree133
            else
              if i < 135 then
                tree134
              else
                if i < 136 then tree135 else tree136
      else
        if i < 147 then
          if i < 142 then
            if i < 139 then
              if i < 138 then tree137 else tree138
            else
              if i < 140 then
                tree139
              else
                if i < 141 then tree140 else tree141
          else
            if i < 144 then
              if i < 143 then tree142 else tree143
            else
              if i < 145 then
                tree144
              else
                if i < 146 then tree145 else tree146
        else
          if i < 152 then
            if i < 149 then
              if i < 148 then tree147 else tree148
            else
              if i < 150 then
                tree149
              else
                if i < 151 then tree150 else tree151
          else
            if i < 154 then
              if i < 153 then tree152 else tree153
            else
              if i < 155 then
                tree154
              else
                if i < 156 then tree155 else tree156

set_option linter.style.longLine.maxLineLength 121

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target53
