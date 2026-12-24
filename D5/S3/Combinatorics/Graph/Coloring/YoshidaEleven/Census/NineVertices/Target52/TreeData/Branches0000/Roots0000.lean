/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target52/TreeData/Branches0000/Roots0000
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target52/Upper.roots_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target52/Upper.roots_checked
   digest: Store the catalog-indexed adaptive prefix trees. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.PrefixTree

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target52

open D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven

private def tree0 : Tree 3 :=
  branch [ (0, leaf 379), (1, leaf 1520), (3, leaf 1781), (7, leaf 1979), (15, leaf 2126), (31, leaf 2193), (63, leaf
  2239), (127, leaf 2313), (255, branch [ (0, leaf 44), (1, leaf 368), (3, leaf 447), (7, leaf 472), (15, leaf 493),
  (31, leaf 516), (63, leaf 542), (127, leaf 563), (255, branch [ (0, leaf 24), (1, leaf 55), (3, leaf 63)]), (511,
  branch [ (0, leaf 24), (1, leaf 55), (3, leaf 63)])])]
private def tree1 : Tree 3 :=
  branch [ (0, leaf 379), (1, leaf 1520), (3, leaf 1781), (7, leaf 1979), (15, leaf 2126), (31, leaf 2193), (63, leaf
  2239), (127, leaf 2313), (255, branch [ (0, leaf 44), (1, leaf 368), (3, leaf 447), (7, leaf 472), (15, leaf 493),
  (31, leaf 516), (63, leaf 542), (127, leaf 563), (255, branch [ (0, leaf 24), (1, leaf 29)]), (511, branch [ (0, leaf
  24), (1, leaf 29)])])]
private def tree2 : Tree 3 :=
  branch [ (0, leaf 379), (1, leaf 1520), (3, leaf 1781), (7, leaf 1979), (15, leaf 2126), (31, leaf 2193), (63, leaf
  2239), (127, leaf 2313), (255, branch [ (0, leaf 44), (1, leaf 368), (3, leaf 447), (7, leaf 472), (15, leaf 582)])]
private def tree3 : Tree 3 :=
  branch [ (0, leaf 379), (1, leaf 1520), (3, leaf 1781), (7, leaf 1979), (15, leaf 2126), (31, leaf 2193), (63, leaf
  2239), (127, leaf 2313), (255, branch [ (0, leaf 44), (1, leaf 380), (3, leaf 457), (7, leaf 472), (15, leaf 595)])]
private def tree4 : Tree 3 :=
  branch [ (0, leaf 379), (1, leaf 1520), (3, leaf 1781), (7, leaf 1979), (15, leaf 2126), (31, leaf 2193), (63, leaf
  2239), (127, leaf 2313), (255, branch [ (0, leaf 44), (1, leaf 380), (3, leaf 629)])]
private def tree5 : Tree 3 :=
  branch [ (0, leaf 379), (1, leaf 1520), (3, leaf 1781), (7, leaf 1979), (15, leaf 2126), (31, leaf 2193), (63, leaf
  2239), (127, leaf 2313), (255, branch [ (0, leaf 44), (1, leaf 380), (3, leaf 630)])]
private def tree6 : Tree 3 :=
  branch [ (0, leaf 2503), (1, leaf 2620), (2, leaf 2688), (3, leaf 2738), (5, leaf 2767), (6, leaf 2839), (7, leaf
  2894), (11, leaf 2900), (13, leaf 2909), (14, leaf 2940), (15, leaf 2969), (23, leaf 2973), (27, leaf 2977), (29, leaf
  2983), (30, leaf 3002), (31, leaf 3030), (47, leaf 3034), (55, leaf 3038), (59, leaf 3041), (61, leaf 3045), (62, leaf
  3056), (63, leaf 3081), (95, leaf 3098), (111, leaf 3102), (119, leaf 3105), (123, leaf 3108), (125, leaf 3113), (126,
  leaf 3186), (127, branch [ (0, leaf 189), (1, leaf 190)]), (191, branch [ (0, leaf 191), (1, leaf 192)]), (223, branch
  [ (0, leaf 193), (1, leaf 194)]), (239, branch [ (0, leaf 195), (1, leaf 196)]), (247, branch [ (0, leaf 197), (1,
  leaf 198)]), (251, branch [ (0, leaf 199), (1, leaf 200)]), (253, branch [ (0, leaf 201), (1, leaf 202)]), (254,
  branch [ (0, leaf 203), (1, leaf 204)]), (255, branch [ (0, leaf 631), (1, leaf 632), (2, leaf 633), (3, leaf 634)])]
private def tree7 : Tree 3 :=
  branch [ (0, leaf 3253), (1, leaf 3267), (2, leaf 3281), (3, leaf 3288), (5, leaf 3295), (6, leaf 3298), (7, leaf
  3305), (11, leaf 3308), (13, leaf 3311), (14, leaf 3314), (15, leaf 3319), (23, leaf 3321), (27, leaf 3323), (29, leaf
  3325), (30, leaf 3327), (31, leaf 3334), (47, leaf 3336), (55, leaf 3338), (59, leaf 3340), (61, leaf 3342), (62, leaf
  3344), (63, branch [ (0, leaf 205), (1, leaf 206)]), (95, branch [ (0, leaf 207), (1, leaf 208)]), (111, branch [ (0,
  leaf 209), (1, leaf 210)]), (119, branch [ (0, leaf 211), (1, leaf 212)]), (123, branch [ (0, leaf 213), (1, leaf
  214)]), (125, branch [ (0, leaf 215), (1, leaf 216)]), (126, branch [ (0, leaf 217), (1, leaf 218)]), (127, branch [
  (0, leaf 697), (1, leaf 698), (128, leaf 711), (129, leaf 712), (384, branch [ (0, leaf 8), (1, leaf 49), (3, leaf
  62)]), (385, branch [ (0, leaf 33), (1, leaf 34)]), (386, branch [ (0, leaf 35), (1, leaf 58), (3, leaf 59)]), (387,
  leaf 635), (388, branch [ (0, leaf 8), (1, leaf 49), (3, leaf 62)]), (389, leaf 744), (390, leaf 761), (392, branch [
  (0, leaf 8), (1, leaf 49), (3, leaf 62)]), (393, leaf 596), (394, leaf 777), (396, leaf 581), (400, branch [ (0, leaf
  8), (1, leaf 49), (3, leaf 62)]), (401, leaf 786), (402, leaf 798), (404, leaf 807), (408, leaf 817), (416, branch [
  (0, leaf 8), (1, leaf 49), (3, leaf 62)]), (417, leaf 827), (418, leaf 839), (420, leaf 845), (424, leaf 851), (432,
  leaf 857), (448, branch [ (0, leaf 8), (1, leaf 49), (3, leaf 62)]), (449, leaf 864), (450, leaf 877), (452, leaf
  883), (456, leaf 884), (464, leaf 885), (480, leaf 886)]), (128, branch [ (0, leaf 2), (1, leaf 351), (3, leaf 443),
  (7, leaf 471), (15, leaf 487), (31, leaf 510), (63, leaf 537), (127, leaf 887), (383, branch [ (0, leaf 7), (1, leaf
  48), (3, leaf 61)]), (511, branch [ (0, leaf 7), (1, leaf 48), (3, leaf 61)])]), (129, branch [ (0, leaf 2), (1, leaf
  351), (3, leaf 443), (7, leaf 471), (15, leaf 495), (31, leaf 519), (63, leaf 544), (127, leaf 891), (383, branch [
  (0, leaf 30), (1, leaf 31)]), (511, branch [ (0, leaf 30), (1, leaf 31)])]), (130, branch [ (0, leaf 23), (1, leaf
  351), (3, leaf 443), (7, leaf 471), (15, leaf 496), (31, leaf 520), (63, leaf 545), (127, leaf 892), (383, branch [
  (0, leaf 32), (1, leaf 56), (3, leaf 57)]), (511, branch [ (0, leaf 32), (1, leaf 56), (3, leaf 57)])]), (131, branch
  [ (0, leaf 32), (1, leaf 351), (3, leaf 443), (7, leaf 471), (15, leaf 583)]), (132, branch [ (0, leaf 2), (1, leaf
  353), (3, leaf 449), (7, leaf 471), (15, leaf 487), (31, leaf 510), (63, leaf 537), (127, leaf 887), (383, branch [
  (0, leaf 7), (1, leaf 48), (3, leaf 61)]), (511, branch [ (0, leaf 7), (1, leaf 48), (3, leaf 61)])]), (133, branch [
  (0, leaf 2), (1, leaf 356), (3, leaf 449), (7, leaf 471), (15, leaf 778)]), (134, branch [ (0, leaf 32), (1, leaf
  356), (3, leaf 449), (7, leaf 471), (15, leaf 594)]), (135, branch [ (0, leaf 32), (1, leaf 356), (3, leaf 449), (7,
  leaf 471), (15, leaf 594)]), (136, branch [ (0, leaf 23), (1, leaf 353), (3, leaf 450), (7, leaf 474), (15, leaf 487),
  (31, leaf 510), (63, leaf 537), (127, leaf 887), (383, branch [ (0, leaf 7), (1, leaf 48), (3, leaf 61)]), (511,
  branch [ (0, leaf 7), (1, leaf 48), (3, leaf 61)])]), (137, branch [ (0, leaf 32), (1, leaf 356), (3, leaf 450), (7,
  leaf 763)]), (138, branch [ (0, leaf 23), (1, leaf 356), (3, leaf 450), (7, leaf 739)]), (139, branch [ (0, leaf 32),
  (1, leaf 356), (3, leaf 450), (7, leaf 739)]), (140, branch [ (0, leaf 32), (1, leaf 353), (3, leaf 608)]), (141,
  branch [ (0, leaf 32), (1, leaf 356), (3, leaf 608)]), (142, branch [ (0, leaf 32), (1, leaf 356), (3, leaf 608)]),
  (143, branch [ (0, leaf 32), (1, leaf 356), (3, leaf 608)]), (144, branch [ (0, leaf 2), (1, leaf 351), (3, leaf 443),
  (7, leaf 474), (15, leaf 487), (31, leaf 510), (63, leaf 537), (127, leaf 887), (383, branch [ (0, leaf 7), (1, leaf
  48), (3, leaf 61)]), (511, branch [ (0, leaf 7), (1, leaf 48), (3, leaf 61)])]), (145, branch [ (0, leaf 2), (1, leaf
  351), (3, leaf 443), (7, leaf 764)]), (146, branch [ (0, leaf 23), (1, leaf 351), (3, leaf 443), (7, leaf 740)]),
  (147, branch [ (0, leaf 59), (1, leaf 351), (3, leaf 443), (7, leaf 740)]), (148, branch [ (0, leaf 2), (1, leaf 353),
  (3, leaf 609)]), (149, branch [ (0, leaf 2), (1, leaf 361), (3, leaf 609)]), (150, branch [ (0, leaf 59), (1, leaf
  361), (3, leaf 609)]), (151, branch [ (0, leaf 59), (1, leaf 361), (3, leaf 609)]), (152, branch [ (0, leaf 23), (1,
  leaf 353), (3, leaf 607)]), (153, branch [ (0, leaf 59), (1, leaf 361), (3, leaf 607)]), (154, branch [ (0, leaf 23),
  (1, leaf 361), (3, leaf 607)]), (155, branch [ (0, leaf 59), (1, leaf 361), (3, leaf 607)]), (156, branch [ (0, leaf
  59), (1, leaf 353), (3, leaf 608)]), (157, branch [ (0, leaf 59), (1, leaf 361), (3, leaf 608)]), (158, branch [ (0,
  leaf 59), (1, leaf 361), (3, leaf 608)]), (159, branch [ (0, leaf 59), (1, leaf 361), (3, leaf 608)]), (160, branch [
  (0, leaf 2), (1, leaf 351), (3, leaf 443), (7, leaf 471), (15, leaf 487), (31, leaf 510), (63, leaf 537), (127, leaf
  887), (383, branch [ (0, leaf 7), (1, leaf 48), (3, leaf 61)]), (511, branch [ (0, leaf 7), (1, leaf 48), (3, leaf
  61)])]), (161, branch [ (0, leaf 2), (1, leaf 351), (3, leaf 443), (7, leaf 765)]), (162, branch [ (0, leaf 23), (1,
  leaf 351), (3, leaf 443), (7, leaf 741)]), (163, branch [ (0, leaf 60), (1, leaf 351), (3, leaf 443), (7, leaf 741)]),
  (164, branch [ (0, leaf 2), (1, leaf 353), (3, leaf 614)]), (165, branch [ (0, leaf 2), (1, leaf 362), (3, leaf
  614)]), (166, branch [ (0, leaf 60), (1, leaf 362), (3, leaf 614)]), (167, branch [ (0, leaf 60), (1, leaf 362), (3,
  leaf 614)]), (168, branch [ (0, leaf 23), (1, leaf 353), (3, leaf 619)]), (169, branch [ (0, leaf 60), (1, leaf 362),
  (3, leaf 619)]), (170, branch [ (0, leaf 23), (1, leaf 362), (3, leaf 619)]), (171, branch [ (0, leaf 60), (1, leaf
  362), (3, leaf 619)]), (172, branch [ (0, leaf 60), (1, leaf 353), (3, leaf 608)]), (173, branch [ (0, leaf 60), (1,
  leaf 362), (3, leaf 608)]), (174, branch [ (0, leaf 60), (1, leaf 362), (3, leaf 608)]), (175, branch [ (0, leaf 60),
  (1, leaf 362), (3, leaf 608)]), (176, branch [ (0, leaf 2), (1, leaf 351), (3, leaf 620)]), (177, branch [ (0, leaf
  2), (1, leaf 351), (3, leaf 620)]), (178, branch [ (0, leaf 23), (1, leaf 351), (3, leaf 620)]), (179, branch [ (0,
  leaf 103), (1, leaf 351), (3, leaf 620)]), (180, branch [ (0, leaf 2), (1, leaf 353), (3, leaf 609)]), (181, branch [
  (0, leaf 2), (1, leaf 369), (3, leaf 609)]), (182, branch [ (0, leaf 104), (1, leaf 374), (3, leaf 609)]), (183,
  branch [ (0, leaf 227), (1, leaf 406), (3, leaf 609)]), (184, branch [ (0, leaf 23), (1, leaf 353), (3, leaf 607)]),
  (185, branch [ (0, leaf 102), (1, leaf 372), (3, leaf 607)]), (186, branch [ (0, leaf 23), (1, leaf 373), (3, leaf
  607)]), (187, branch [ (0, leaf 228), (1, leaf 407), (3, leaf 607)]), (188, branch [ (0, leaf 101), (1, leaf 353), (3,
  leaf 608)]), (189, branch [ (0, leaf 229), (1, leaf 408), (3, leaf 608)]), (190, branch [ (0, leaf 230), (1, leaf
  409), (3, leaf 608)]), (191, branch [ (0, leaf 637), (1, leaf 638), (2, leaf 639), (3, leaf 608)]), (192, branch [ (0,
  leaf 2), (1, leaf 351), (3, leaf 443), (7, leaf 471), (15, leaf 487), (31, leaf 510), (63, leaf 537), (127, leaf 887),
  (383, branch [ (0, leaf 7), (1, leaf 48), (3, leaf 61)]), (511, branch [ (0, leaf 7), (1, leaf 48), (3, leaf 61)])]),
  (193, branch [ (0, leaf 2), (1, leaf 351), (3, leaf 443), (7, leaf 766)]), (194, branch [ (0, leaf 23), (1, leaf 351),
  (3, leaf 443), (7, leaf 736)]), (195, branch [ (0, leaf 32), (1, leaf 351), (3, leaf 443), (7, leaf 736)]), (196,
  branch [ (0, leaf 2), (1, leaf 353), (3, leaf 606)]), (197, branch [ (0, leaf 2), (1, leaf 356), (3, leaf 606)]),
  (198, branch [ (0, leaf 32), (1, leaf 356), (3, leaf 624)]), (199, branch [ (0, leaf 32), (1, leaf 356), (3, leaf
  624)]), (200, branch [ (0, leaf 23), (1, leaf 353), (3, leaf 613)]), (201, branch [ (0, leaf 32), (1, leaf 356), (3,
  leaf 625)]), (202, branch [ (0, leaf 23), (1, leaf 356), (3, leaf 613)]), (203, branch [ (0, leaf 32), (1, leaf 356),
  (3, leaf 625)]), (204, branch [ (0, leaf 32), (1, leaf 353), (3, leaf 606)]), (205, branch [ (0, leaf 32), (1, leaf
  356), (3, leaf 606)]), (206, branch [ (0, leaf 32), (1, leaf 356), (3, leaf 613)]), (207, branch [ (0, leaf 32), (1,
  leaf 356), (3, leaf 623)]), (208, branch [ (0, leaf 2), (1, leaf 351), (3, leaf 621)]), (209, branch [ (0, leaf 2),
  (1, leaf 351), (3, leaf 621)]), (210, branch [ (0, leaf 23), (1, leaf 351), (3, leaf 621)]), (211, branch [ (0, leaf
  103), (1, leaf 351), (3, leaf 621)]), (212, branch [ (0, leaf 2), (1, leaf 353), (3, leaf 606)]), (213, branch [ (0,
  leaf 2), (1, leaf 369), (3, leaf 606)]), (214, branch [ (0, leaf 104), (1, leaf 374), (3, leaf 609)]), (215, branch [
  (0, leaf 223), (1, leaf 402), (3, leaf 609)]), (216, branch [ (0, leaf 23), (1, leaf 353), (3, leaf 607)]), (217,
  branch [ (0, leaf 102), (1, leaf 372), (3, leaf 607)]), (218, branch [ (0, leaf 23), (1, leaf 373), (3, leaf 607)]),
  (219, branch [ (0, leaf 224), (1, leaf 403), (3, leaf 607)]), (220, branch [ (0, leaf 101), (1, leaf 353), (3, leaf
  606)]), (221, branch [ (0, leaf 225), (1, leaf 404), (3, leaf 606)]), (222, branch [ (0, leaf 226), (1, leaf 405), (3,
  leaf 613)]), (223, branch [ (0, leaf 640), (1, leaf 641), (2, leaf 642), (3, leaf 636)]), (224, branch [ (0, leaf 2),
  (1, leaf 351), (3, leaf 610)]), (225, branch [ (0, leaf 2), (1, leaf 351), (3, leaf 610)]), (226, branch [ (0, leaf
  23), (1, leaf 351), (3, leaf 610)]), (227, branch [ (0, leaf 103), (1, leaf 351), (3, leaf 610)]), (228, branch [ (0,
  leaf 2), (1, leaf 353), (3, leaf 606)]), (229, branch [ (0, leaf 2), (1, leaf 369), (3, leaf 606)]), (230, branch [
  (0, leaf 104), (1, leaf 374), (3, leaf 614)]), (231, branch [ (0, leaf 219), (1, leaf 398), (3, leaf 614)]), (232,
  branch [ (0, leaf 23), (1, leaf 353), (3, leaf 610)]), (233, branch [ (0, leaf 102), (1, leaf 372), (3, leaf 610)]),
  (234, branch [ (0, leaf 23), (1, leaf 373), (3, leaf 610)]), (235, branch [ (0, leaf 220), (1, leaf 399), (3, leaf
  610)]), (236, branch [ (0, leaf 101), (1, leaf 353), (3, leaf 606)]), (237, branch [ (0, leaf 221), (1, leaf 400), (3,
  leaf 606)]), (238, branch [ (0, leaf 222), (1, leaf 401), (3, leaf 613)]), (239, branch [ (0, leaf 643), (1, leaf
  644), (2, leaf 645), (3, leaf 623)]), (240, branch [ (0, leaf 2), (1, leaf 351), (3, leaf 610)]), (241, branch [ (0,
  leaf 2), (1, leaf 351), (3, leaf 610)]), (242, branch [ (0, leaf 23), (1, leaf 351), (3, leaf 610)]), (243, branch [
  (0, leaf 103), (1, leaf 351), (3, leaf 610)]), (244, branch [ (0, leaf 2), (1, leaf 353), (3, leaf 606)]), (245,
  branch [ (0, leaf 2), (1, leaf 369), (3, leaf 606)]), (246, branch [ (0, leaf 104), (1, leaf 374), (3, leaf 609)]),
  (247, branch [ (0, leaf 646), (1, leaf 647), (2, leaf 648), (3, leaf 609)]), (248, branch [ (0, leaf 23), (1, leaf
  353), (3, leaf 607)]), (249, branch [ (0, leaf 102), (1, leaf 372), (3, leaf 607)]), (250, branch [ (0, leaf 23), (1,
  leaf 373), (3, leaf 607)]), (251, branch [ (0, leaf 649), (1, leaf 650), (2, leaf 651), (3, leaf 607)]), (252, branch
  [ (0, leaf 101), (1, leaf 353), (3, leaf 606)]), (253, branch [ (0, leaf 652), (1, leaf 653), (2, leaf 654), (3, leaf
  606)]), (254, branch [ (0, leaf 655), (1, leaf 656), (2, leaf 657), (3, leaf 613)]), (255, branch [ (0, leaf 909), (1,
  leaf 910), (2, leaf 911), (3, leaf 915), (7, leaf 916), (128, leaf 925), (129, leaf 926), (130, leaf 927), (384,
  branch [ (0, leaf 8), (1, leaf 49), (3, leaf 62)]), (385, branch [ (0, leaf 33), (1, leaf 34)]), (386, branch [ (0,
  leaf 35), (1, leaf 58), (3, leaf 59)]), (388, branch [ (0, leaf 8), (1, leaf 49), (3, leaf 62)]), (389, leaf 917),
  (390, leaf 918), (392, branch [ (0, leaf 8), (1, leaf 49), (3, leaf 62)]), (393, leaf 931), (394, leaf 932), (396,
  leaf 937), (400, branch [ (0, leaf 8), (1, leaf 49), (3, leaf 62)]), (401, leaf 943), (402, leaf 944), (404, leaf
  949), (408, leaf 954), (416, branch [ (0, leaf 8), (1, leaf 49), (3, leaf 62)]), (417, leaf 959), (418, leaf 960),
  (420, leaf 964), (424, leaf 967), (432, leaf 970), (448, branch [ (0, leaf 8), (1, leaf 49), (3, leaf 62)]), (449,
  leaf 973), (450, leaf 974), (452, leaf 978), (456, leaf 979), (464, leaf 980), (480, leaf 981)])]
private def tree8 : Tree 3 :=
  branch [ (0, leaf 74), (1, leaf 1484), (3, leaf 1757), (7, leaf 1958), (15, leaf 2109), (31, leaf 2186), (63, leaf
  2239), (127, leaf 2307), (255, branch [ (0, leaf 44), (1, leaf 368), (3, leaf 447), (7, leaf 476), (15, leaf 497),
  (31, leaf 521), (63, leaf 546), (127, leaf 564), (255, branch [ (0, leaf 36), (1, leaf 37)]), (511, branch [ (0, leaf
  36), (1, leaf 37)])])]
private def tree9 : Tree 3 :=
  branch [ (0, leaf 74), (1, leaf 1484), (3, leaf 1757), (7, leaf 1958), (15, leaf 2109), (31, leaf 2186), (63, leaf
  2239), (127, leaf 2307), (255, branch [ (0, leaf 44), (1, leaf 368), (3, leaf 447), (7, leaf 762)])]
private def tree10 : Tree 3 :=
  branch [ (0, leaf 74), (1, leaf 1484), (3, leaf 1757), (7, leaf 1958), (15, leaf 2109), (31, leaf 2186), (63, leaf
  2239), (127, leaf 2307), (255, branch [ (0, leaf 44), (1, leaf 95)])]
private def tree11 : Tree 3 :=
  branch [ (0, leaf 74), (1, leaf 1484), (3, leaf 1757), (7, leaf 1958), (15, leaf 2109), (31, leaf 2186), (63, leaf
  2242), (127, leaf 2307), (255, branch [ (0, leaf 57), (1, leaf 368), (3, leaf 447), (7, leaf 762)])]
private def tree12 : Tree 3 :=
  branch [ (0, leaf 74), (1, leaf 1484), (3, leaf 1757), (7, leaf 1958), (15, leaf 2109), (31, leaf 2186), (63, leaf
  2239), (127, leaf 2307), (255, branch [ (0, leaf 44), (1, leaf 95)])]
private def tree13 : Tree 3 :=
  branch [ (0, leaf 74), (1, leaf 1484), (3, leaf 1757), (7, leaf 1958), (15, leaf 2109), (31, leaf 2186), (63, leaf
  2239), (127, leaf 2318), (255, branch [ (0, leaf 44), (1, leaf 137)])]
private def tree14 : Tree 3 :=
  branch [ (0, leaf 74), (1, leaf 1484), (3, leaf 1757), (7, leaf 1958), (15, leaf 2109), (31, leaf 2186), (63, leaf
  2242), (127, leaf 2307), (255, branch [ (0, leaf 57), (1, leaf 368), (3, leaf 447), (7, leaf 745)])]
private def tree15 : Tree 3 :=
  branch [ (0, leaf 74), (1, leaf 1484), (3, leaf 1757), (7, leaf 1958), (15, leaf 2109), (31, leaf 2186), (63, leaf
  2239), (127, leaf 2318), (255, branch [ (0, leaf 44), (1, leaf 137)])]
private def tree16 : Tree 3 :=
  branch [ (0, leaf 379), (1, leaf 1520), (3, leaf 1781), (7, leaf 1979), (15, leaf 2119), (31, leaf 2189), (63, leaf
  2239), (127, leaf 2318), (255, branch [ (0, leaf 44), (1, leaf 94)])]
private def tree17 : Tree 3 :=
  branch [ (0, leaf 74), (1, leaf 1484), (3, leaf 1757), (7, leaf 1958), (15, leaf 2109), (31, leaf 2186), (63, leaf
  2242), (127, leaf 2307), (255, branch [ (0, leaf 57), (1, leaf 95)])]
private def tree18 : Tree 3 :=
  branch [ (0, leaf 379), (1, leaf 1520), (3, leaf 1781), (7, leaf 1979), (15, leaf 2119), (31, leaf 2189), (63, leaf
  2239), (127, leaf 2318), (255, branch [ (0, leaf 44), (1, leaf 94)])]
private def tree19 : Tree 3 :=
  branch [ (0, leaf 1054), (1, leaf 1645), (3, leaf 1876), (7, leaf 2048), (15, leaf 2154), (31, leaf 2210), (63, leaf
  2259), (127, leaf 2344), (255, branch [ (0, leaf 147), (1, leaf 94)])]
private def tree20 : Tree 3 :=
  branch [ (0, leaf 74), (1, leaf 1484), (3, leaf 1757), (7, leaf 1958), (15, leaf 2109), (31, leaf 2186), (63, leaf
  2258), (127, leaf 2343), (255, branch [ (0, leaf 231), (1, leaf 137)])]
private def tree21 : Tree 3 :=
  branch [ (0, leaf 2404), (1, leaf 2621), (2, leaf 2689), (3, leaf 2738), (5, leaf 2768), (6, leaf 3355), (7, leaf
  3372), (11, leaf 3373), (13, leaf 3374), (15, leaf 3382), (31, leaf 3387), (63, leaf 3390), (127, leaf 3268), (255,
  branch [ (0, leaf 147), (1, leaf 94)])]
private def tree22 : Tree 3 :=
  branch [ (0, leaf 2405), (1, leaf 2615), (2, leaf 2663), (3, leaf 2744), (5, leaf 2769), (6, leaf 3356), (7, leaf
  3375), (11, leaf 3376), (13, leaf 3377), (15, leaf 3383), (31, leaf 3388), (63, leaf 3391), (127, leaf 3269), (255,
  branch [ (0, leaf 233), (1, leaf 232)])]
private def tree23 : Tree 3 :=
  branch [ (0, leaf 3248), (1, leaf 3270), (2, leaf 3279), (3, leaf 3288), (5, leaf 3295), (6, leaf 3394), (7, leaf
  3395), (11, leaf 3396), (13, leaf 3397), (15, leaf 3398), (31, leaf 3399), (63, leaf 3400), (127, branch [ (0, leaf
  565), (128, leaf 893), (384, branch [ (0, leaf 9), (1, leaf 11)]), (385, leaf 148), (386, branch [ (0, leaf 9), (1,
  leaf 11)]), (388, branch [ (0, leaf 9), (1, leaf 11)]), (390, leaf 761), (392, branch [ (0, leaf 9), (1, leaf 11)]),
  (394, leaf 777), (396, leaf 581), (400, branch [ (0, leaf 9), (1, leaf 11)]), (402, leaf 798), (404, leaf 807), (408,
  leaf 817), (416, branch [ (0, leaf 9), (1, leaf 11)]), (418, leaf 839), (420, leaf 845), (424, leaf 851), (432, leaf
  857), (448, leaf 547)]), (128, branch [ (0, leaf 2), (1, leaf 351), (3, leaf 443), (7, leaf 470), (15, leaf 488), (31,
  leaf 512), (63, leaf 538), (127, leaf 888), (383, branch [ (0, leaf 15), (1, leaf 10)]), (511, branch [ (0, leaf 15),
  (1, leaf 10)])]), (129, branch [ (0, leaf 2), (1, leaf 351), (3, leaf 443), (7, leaf 756)]), (130, branch [ (0, leaf
  24), (1, leaf 351), (3, leaf 443), (7, leaf 477), (15, leaf 498), (31, leaf 522), (63, leaf 548), (127, leaf 894),
  (383, branch [ (0, leaf 38), (1, leaf 10)]), (511, branch [ (0, leaf 38), (1, leaf 10)])]), (131, branch [ (0, leaf
  62), (1, leaf 351), (3, leaf 443), (7, leaf 767)]), (132, branch [ (0, leaf 2), (1, leaf 352), (3, leaf 444), (7, leaf
  470), (15, leaf 488), (31, leaf 512), (63, leaf 538), (127, leaf 888), (383, branch [ (0, leaf 15), (1, leaf 10)]),
  (511, branch [ (0, leaf 15), (1, leaf 10)])]), (133, branch [ (0, leaf 2), (1, leaf 369), (3, leaf 459), (7, leaf
  756)]), (134, branch [ (0, leaf 35), (1, leaf 27)]), (135, branch [ (0, leaf 63), (1, leaf 27)]), (136, branch [ (0,
  leaf 7), (1, leaf 352), (3, leaf 444), (7, leaf 470), (15, leaf 488), (31, leaf 512), (63, leaf 538), (127, leaf 888),
  (383, branch [ (0, leaf 15), (1, leaf 10)]), (511, branch [ (0, leaf 15), (1, leaf 10)])]), (137, branch [ (0, leaf
  36), (1, leaf 384), (3, leaf 458), (7, leaf 756)]), (138, branch [ (0, leaf 24), (1, leaf 28)]), (139, branch [ (0,
  leaf 64), (1, leaf 28)]), (140, branch [ (0, leaf 7), (1, leaf 86)]), (141, branch [ (0, leaf 65), (1, leaf 149)]),
  (142, branch [ (0, leaf 35), (1, leaf 27)]), (143, branch [ (0, leaf 105), (1, leaf 27)]), (144, branch [ (0, leaf 2),
  (1, leaf 351), (3, leaf 443), (7, leaf 470), (15, leaf 488), (31, leaf 512), (63, leaf 538), (127, leaf 888), (383,
  branch [ (0, leaf 15), (1, leaf 10)]), (511, branch [ (0, leaf 15), (1, leaf 10)])]), (145, branch [ (0, leaf 2), (1,
  leaf 351), (3, leaf 443), (7, leaf 756)]), (146, branch [ (0, leaf 24), (1, leaf 50)]), (147, branch [ (0, leaf 62),
  (1, leaf 50)]), (148, branch [ (0, leaf 2), (1, leaf 106)]), (149, branch [ (0, leaf 2), (1, leaf 106)]), (150, branch
  [ (0, leaf 35), (1, leaf 27)]), (151, branch [ (0, leaf 63), (1, leaf 27)]), (152, branch [ (0, leaf 7), (1, leaf
  49)]), (153, branch [ (0, leaf 36), (1, leaf 49)]), (154, branch [ (0, leaf 24), (1, leaf 28)]), (155, branch [ (0,
  leaf 64), (1, leaf 28)]), (156, branch [ (0, leaf 7), (1, leaf 49)]), (157, branch [ (0, leaf 65), (1, leaf 49)]),
  (158, branch [ (0, leaf 35), (1, leaf 27)]), (159, branch [ (0, leaf 151), (1, leaf 27)]), (160, branch [ (0, leaf 2),
  (1, leaf 351), (3, leaf 443), (7, leaf 470), (15, leaf 488), (31, leaf 512), (63, leaf 538), (127, leaf 888), (383,
  branch [ (0, leaf 15), (1, leaf 10)]), (511, branch [ (0, leaf 15), (1, leaf 10)])]), (161, branch [ (0, leaf 2), (1,
  leaf 351), (3, leaf 443), (7, leaf 756)]), (162, branch [ (0, leaf 24), (1, leaf 66)]), (163, branch [ (0, leaf 62),
  (1, leaf 66)]), (164, branch [ (0, leaf 2), (1, leaf 29)]), (165, branch [ (0, leaf 2), (1, leaf 29)]), (166, branch [
  (0, leaf 35), (1, leaf 27)]), (167, branch [ (0, leaf 63), (1, leaf 27)]), (168, branch [ (0, leaf 7), (1, leaf 71)]),
  (169, branch [ (0, leaf 36), (1, leaf 71)]), (170, branch [ (0, leaf 24), (1, leaf 28)]), (171, branch [ (0, leaf 64),
  (1, leaf 28)]), (172, branch [ (0, leaf 7), (1, leaf 29)]), (173, branch [ (0, leaf 65), (1, leaf 29)]), (174, branch
  [ (0, leaf 35), (1, leaf 27)]), (175, branch [ (0, leaf 105), (1, leaf 27)]), (176, branch [ (0, leaf 2), (1, leaf
  72)]), (177, branch [ (0, leaf 2), (1, leaf 72)]), (178, branch [ (0, leaf 24), (1, leaf 50)]), (179, branch [ (0,
  leaf 62), (1, leaf 50)]), (180, branch [ (0, leaf 2), (1, leaf 29)]), (181, branch [ (0, leaf 2), (1, leaf 29)]),
  (182, branch [ (0, leaf 35), (1, leaf 27)]), (183, branch [ (0, leaf 63), (1, leaf 27)]), (184, branch [ (0, leaf 7),
  (1, leaf 49)]), (185, branch [ (0, leaf 36), (1, leaf 49)]), (186, branch [ (0, leaf 24), (1, leaf 28)]), (187, branch
  [ (0, leaf 64), (1, leaf 28)]), (188, branch [ (0, leaf 7), (1, leaf 29)]), (189, branch [ (0, leaf 65), (1, leaf
  29)]), (190, branch [ (0, leaf 35), (1, leaf 27)]), (191, branch [ (0, leaf 235), (1, leaf 27)]), (192, branch [ (0,
  leaf 2), (1, leaf 351), (3, leaf 443), (7, leaf 768)]), (193, branch [ (0, leaf 2), (1, leaf 351), (3, leaf 443), (7,
  leaf 756)]), (194, branch [ (0, leaf 24), (1, leaf 351), (3, leaf 443), (7, leaf 736)]), (195, branch [ (0, leaf 62),
  (1, leaf 351), (3, leaf 443), (7, leaf 736)]), (196, branch [ (0, leaf 2), (1, leaf 352), (3, leaf 606)]), (197,
  branch [ (0, leaf 2), (1, leaf 369), (3, leaf 606)]), (198, branch [ (0, leaf 35), (1, leaf 56)]), (199, branch [ (0,
  leaf 63), (1, leaf 56)]), (200, branch [ (0, leaf 7), (1, leaf 352), (3, leaf 613)]), (201, branch [ (0, leaf 36), (1,
  leaf 384), (3, leaf 658)]), (202, branch [ (0, leaf 24), (1, leaf 28)]), (203, branch [ (0, leaf 64), (1, leaf 28)]),
  (204, branch [ (0, leaf 7), (1, leaf 86)]), (205, branch [ (0, leaf 65), (1, leaf 149)]), (206, branch [ (0, leaf 35),
  (1, leaf 86)]), (207, branch [ (0, leaf 105), (1, leaf 150)]), (208, branch [ (0, leaf 2), (1, leaf 351), (3, leaf
  626)]), (209, branch [ (0, leaf 2), (1, leaf 351), (3, leaf 626)]), (210, branch [ (0, leaf 24), (1, leaf 50)]), (211,
  branch [ (0, leaf 62), (1, leaf 50)]), (212, branch [ (0, leaf 2), (1, leaf 106)]), (213, branch [ (0, leaf 2), (1,
  leaf 106)]), (214, branch [ (0, leaf 35), (1, leaf 56)]), (215, branch [ (0, leaf 63), (1, leaf 56)]), (216, branch [
  (0, leaf 7), (1, leaf 49)]), (217, branch [ (0, leaf 36), (1, leaf 49)]), (218, branch [ (0, leaf 24), (1, leaf 28)]),
  (219, branch [ (0, leaf 64), (1, leaf 28)]), (220, branch [ (0, leaf 7), (1, leaf 49)]), (221, branch [ (0, leaf 65),
  (1, leaf 49)]), (222, branch [ (0, leaf 35), (1, leaf 86)]), (223, branch [ (0, leaf 151), (1, leaf 234)]), (224,
  branch [ (0, leaf 2), (1, leaf 351), (3, leaf 627)]), (225, branch [ (0, leaf 2), (1, leaf 351), (3, leaf 627)]),
  (226, branch [ (0, leaf 24), (1, leaf 66)]), (227, branch [ (0, leaf 62), (1, leaf 66)]), (228, branch [ (0, leaf 2),
  (1, leaf 29)]), (229, branch [ (0, leaf 2), (1, leaf 29)]), (230, branch [ (0, leaf 35), (1, leaf 56)]), (231, branch
  [ (0, leaf 63), (1, leaf 56)]), (232, branch [ (0, leaf 7), (1, leaf 71)]), (233, branch [ (0, leaf 36), (1, leaf
  71)]), (234, branch [ (0, leaf 24), (1, leaf 28)]), (235, branch [ (0, leaf 64), (1, leaf 28)]), (236, branch [ (0,
  leaf 7), (1, leaf 29)]), (237, branch [ (0, leaf 65), (1, leaf 29)]), (238, branch [ (0, leaf 35), (1, leaf 86)]),
  (239, branch [ (0, leaf 105), (1, leaf 150)]), (240, branch [ (0, leaf 2), (1, leaf 72)]), (241, branch [ (0, leaf 2),
  (1, leaf 72)]), (242, branch [ (0, leaf 24), (1, leaf 50)]), (243, branch [ (0, leaf 62), (1, leaf 50)]), (244, branch
  [ (0, leaf 2), (1, leaf 29)]), (245, branch [ (0, leaf 2), (1, leaf 29)]), (246, branch [ (0, leaf 35), (1, leaf
  56)]), (247, branch [ (0, leaf 63), (1, leaf 56)]), (248, branch [ (0, leaf 7), (1, leaf 49)]), (249, branch [ (0,
  leaf 36), (1, leaf 49)]), (250, branch [ (0, leaf 24), (1, leaf 28)]), (251, branch [ (0, leaf 64), (1, leaf 28)]),
  (252, branch [ (0, leaf 7), (1, leaf 29)]), (253, branch [ (0, leaf 65), (1, leaf 29)]), (254, branch [ (0, leaf 35),
  (1, leaf 86)]), (255, branch [ (0, leaf 699), (1, leaf 659), (3, leaf 660), (128, leaf 713), (384, branch [ (0, leaf
  9), (1, leaf 11)]), (386, branch [ (0, leaf 9), (1, leaf 11)]), (388, branch [ (0, leaf 9), (1, leaf 11)]), (390, leaf
  919), (392, branch [ (0, leaf 9), (1, leaf 11)]), (394, leaf 933), (396, leaf 938), (400, branch [ (0, leaf 9), (1,
  leaf 11)]), (402, leaf 945), (404, leaf 950), (408, leaf 955), (416, branch [ (0, leaf 9), (1, leaf 11)]), (418, leaf
  961), (420, leaf 965), (424, leaf 968), (432, leaf 971), (448, leaf 865)])]
private def tree24 : Tree 3 :=
  branch [ (0, leaf 74), (1, leaf 1484), (3, leaf 1757), (7, leaf 1958), (15, leaf 2109), (31, leaf 2186), (63, leaf
  2242), (127, leaf 2307), (255, branch [ (0, leaf 57), (1, leaf 385), (3, leaf 454), (7, leaf 742)])]
private def tree25 : Tree 3 :=
  branch [ (0, leaf 74), (1, leaf 1484), (3, leaf 1757), (7, leaf 1958), (15, leaf 2109), (31, leaf 2186), (63, leaf
  2966)]
private def tree26 : Tree 3 :=
  branch [ (0, leaf 74), (1, leaf 1484), (3, leaf 1757), (7, leaf 1958), (15, leaf 2109), (31, leaf 2186), (63, leaf
  2242), (127, leaf 2307), (255, branch [ (0, leaf 57), (1, leaf 95)])]
private def tree27 : Tree 3 :=
  branch [ (0, leaf 74), (1, leaf 1484), (3, leaf 1757), (7, leaf 1958), (15, leaf 2109), (31, leaf 2186), (63, leaf
  2966)]
private def tree28 : Tree 3 :=
  branch [ (0, leaf 343), (1, leaf 1521), (3, leaf 1782), (7, leaf 1980), (15, leaf 2119), (31, leaf 2189), (63, leaf
  2976)]
private def tree29 : Tree 3 :=
  branch [ (0, leaf 74), (1, leaf 1484), (3, leaf 1757), (7, leaf 1958), (15, leaf 2109), (31, leaf 2186), (63, leaf
  2242), (127, leaf 2307), (255, branch [ (0, leaf 57), (1, leaf 385), (3, leaf 454), (7, leaf 742)])]
private def tree30 : Tree 3 :=
  branch [ (0, leaf 74), (1, leaf 1484), (3, leaf 1757), (7, leaf 1958), (15, leaf 2109), (31, leaf 2186), (63, leaf
  2242), (127, leaf 2307), (255, branch [ (0, leaf 57), (1, leaf 410), (3, leaf 411)])]
private def tree31 : Tree 3 :=
  branch [ (0, leaf 74), (1, leaf 1484), (3, leaf 1757), (7, leaf 1958), (15, leaf 2109), (31, leaf 2186), (63, leaf
  2966)]
private def tree32 : Tree 3 :=
  branch [ (0, leaf 74), (1, leaf 1484), (3, leaf 1757), (7, leaf 1958), (15, leaf 2109), (31, leaf 2186), (63, leaf
  2966)]
private def tree33 : Tree 3 :=
  branch [ (0, leaf 343), (1, leaf 1521), (3, leaf 1782), (7, leaf 1980), (15, leaf 2119), (31, leaf 2189), (63, leaf
  2976)]
private def tree34 : Tree 3 :=
  branch [ (0, leaf 722), (1, leaf 1567), (3, leaf 1822), (7, leaf 2011), (15, leaf 2736)]
private def tree35 : Tree 3 :=
  branch [ (0, leaf 74), (1, leaf 1484), (3, leaf 1757), (7, leaf 1958), (15, leaf 2109), (31, leaf 2186), (63, leaf
  2242), (127, leaf 2307), (255, branch [ (0, leaf 57), (1, leaf 95)])]
private def tree36 : Tree 3 :=
  branch [ (0, leaf 74), (1, leaf 1484), (3, leaf 1757), (7, leaf 1958), (15, leaf 2109), (31, leaf 2186), (63, leaf
  2966)]
private def tree37 : Tree 3 :=
  branch [ (0, leaf 722), (1, leaf 1567), (3, leaf 1822), (7, leaf 2011), (15, leaf 2138), (31, leaf 2198), (63, leaf
  2976)]
private def tree38 : Tree 3 :=
  branch [ (0, leaf 343), (1, leaf 1521), (3, leaf 1782), (7, leaf 1980), (15, leaf 2119), (31, leaf 2189), (63, leaf
  2976)]
private def tree39 : Tree 3 :=
  branch [ (0, leaf 1056), (1, leaf 1647), (3, leaf 1878), (7, leaf 2050), (15, leaf 2736)]
private def tree40 : Tree 3 :=
  branch [ (0, leaf 74), (1, leaf 1484), (3, leaf 1757), (7, leaf 1958), (15, leaf 2109), (31, leaf 2186), (63, leaf
  2966)]
private def tree41 : Tree 3 :=
  branch [ (0, leaf 1055), (1, leaf 1646), (3, leaf 1877), (7, leaf 2049), (15, leaf 2138), (31, leaf 2198), (63, leaf
  2976)]
private def tree42 : Tree 3 :=
  branch [ (0, leaf 722), (1, leaf 1567), (3, leaf 1822), (7, leaf 2011), (15, leaf 2736)]
private def tree43 : Tree 3 :=
  branch [ (0, leaf 2404), (1, leaf 2622), (2, leaf 2690), (3, leaf 2745), (5, leaf 2623), (6, leaf 2691), (7, leaf
  2746), (11, leaf 2747), (15, leaf 2739)]
private def tree44 : Tree 3 :=
  branch [ (0, leaf 2405), (1, leaf 2615), (2, leaf 2663), (3, leaf 2748), (5, leaf 2624), (6, leaf 2692), (7, leaf
  2749), (11, leaf 2750), (15, leaf 2901), (31, leaf 2978), (63, leaf 2976)]
private def tree45 : Tree 3 :=
  branch [ (0, leaf 2504), (1, leaf 2625), (2, leaf 2693), (3, leaf 2751), (5, leaf 2626), (6, leaf 2694), (7, leaf
  2752), (11, leaf 2753), (15, leaf 2736)]
private def tree46 : Tree 3 :=
  branch [ (0, leaf 3248), (1, leaf 3271), (2, leaf 3279), (3, leaf 3290), (5, leaf 3272), (6, leaf 3282), (7, leaf
  3291), (11, leaf 3292), (15, leaf 3401), (31, leaf 3405), (63, leaf 3409), (127, leaf 3289), (128, branch [ (0, leaf
  7), (1, leaf 352), (3, leaf 444), (7, leaf 470), (15, leaf 579)]), (129, branch [ (0, leaf 36), (1, leaf 360), (3,
  leaf 448), (7, leaf 756)]), (130, branch [ (0, leaf 24), (1, leaf 360), (3, leaf 448), (7, leaf 737)]), (131, branch [
  (0, leaf 87), (1, leaf 360), (3, leaf 448), (7, leaf 737)]), (132, branch [ (0, leaf 7), (1, leaf 352), (3, leaf 444),
  (7, leaf 460)]), (133, branch [ (0, leaf 96), (1, leaf 387), (3, leaf 388)]), (134, branch [ (0, leaf 58), (1, leaf
  27)]), (135, branch [ (0, leaf 96), (1, leaf 27)]), (136, branch [ (0, leaf 7), (1, leaf 352), (3, leaf 444), (7, leaf
  470), (15, leaf 478)]), (137, branch [ (0, leaf 36), (1, leaf 386), (3, leaf 389)]), (138, branch [ (0, leaf 24), (1,
  leaf 28)]), (139, branch [ (0, leaf 152), (1, leaf 28)]), (144, branch [ (0, leaf 7), (1, leaf 352), (3, leaf 444),
  (7, leaf 470), (15, leaf 579)]), (145, branch [ (0, leaf 36), (1, leaf 360), (3, leaf 390)]), (146, branch [ (0, leaf
  24), (1, leaf 50)]), (147, branch [ (0, leaf 87), (1, leaf 50)]), (148, leaf 3414), (149, leaf 3384), (151, leaf
  3402), (152, leaf 3430), (153, leaf 3435), (155, leaf 3403), (160, branch [ (0, leaf 7), (1, leaf 352), (3, leaf 444),
  (7, leaf 470), (15, leaf 579)]), (161, branch [ (0, leaf 36), (1, leaf 360), (3, leaf 391)]), (162, branch [ (0, leaf
  24), (1, leaf 66)]), (163, branch [ (0, leaf 87), (1, leaf 66)]), (164, leaf 3439), (165, leaf 3386), (167, leaf
  3406), (168, leaf 3447), (169, leaf 3455), (171, leaf 3407), (176, leaf 3457), (177, leaf 3463), (179, leaf 3465),
  (192, branch [ (0, leaf 7), (1, leaf 352), (3, leaf 444), (7, leaf 743)]), (193, branch [ (0, leaf 36), (1, leaf 360),
  (3, leaf 448), (7, leaf 743)]), (194, branch [ (0, leaf 24), (1, leaf 360), (3, leaf 448), (7, leaf 737)]), (195,
  branch [ (0, leaf 87), (1, leaf 360), (3, leaf 448), (7, leaf 737)]), (196, branch [ (0, leaf 7), (1, leaf 352), (3,
  leaf 661)]), (197, branch [ (0, leaf 96), (1, leaf 387), (3, leaf 388)]), (198, branch [ (0, leaf 96), (1, leaf 56)]),
  (199, branch [ (0, leaf 96), (1, leaf 56)]), (200, branch [ (0, leaf 7), (1, leaf 352), (3, leaf 613)]), (201, branch
  [ (0, leaf 36), (1, leaf 386), (3, leaf 389)]), (202, branch [ (0, leaf 24), (1, leaf 28)]), (203, branch [ (0, leaf
  152), (1, leaf 28)]), (208, branch [ (0, leaf 7), (1, leaf 352), (3, leaf 662)]), (209, branch [ (0, leaf 36), (1,
  leaf 360), (3, leaf 390)]), (210, branch [ (0, leaf 24), (1, leaf 50)]), (211, branch [ (0, leaf 87), (1, leaf 50)]),
  (224, branch [ (0, leaf 7), (1, leaf 352), (3, leaf 663)]), (225, branch [ (0, leaf 36), (1, leaf 360), (3, leaf
  391)]), (226, branch [ (0, leaf 24), (1, leaf 66)]), (227, branch [ (0, leaf 87), (1, leaf 66)]), (255, branch [ (0,
  leaf 236), (1, leaf 237)])]
private def tree47 : Tree 3 :=
  branch [ (0, leaf 74), (1, leaf 1484), (3, leaf 1757), (7, leaf 1958), (15, leaf 2109), (31, leaf 2186), (63, leaf
  2242), (127, leaf 2307), (255, branch [ (0, leaf 57), (1, leaf 153)])]
private def tree48 : Tree 3 :=
  branch [ (0, leaf 74), (1, leaf 1484), (3, leaf 1757), (7, leaf 1958), (15, leaf 2109), (31, leaf 2186), (63, leaf
  2967)]
private def tree49 : Tree 3 :=
  branch [ (0, leaf 343), (1, leaf 1521), (3, leaf 1782), (7, leaf 1980), (15, leaf 2119), (31, leaf 2189), (63, leaf
  2989)]
private def tree50 : Tree 3 :=
  branch [ (0, leaf 537), (1, leaf 1541), (3, leaf 1794), (7, leaf 1994), (15, leaf 2794)]
private def tree51 : Tree 3 :=
  branch [ (0, leaf 74), (1, leaf 1484), (3, leaf 1757), (7, leaf 1958), (15, leaf 2109), (31, leaf 2186), (63, leaf
  2967)]
private def tree52 : Tree 3 :=
  branch [ (0, leaf 343), (1, leaf 1521), (3, leaf 1782), (7, leaf 1980), (15, leaf 2119), (31, leaf 2189), (63, leaf
  2989)]
private def tree53 : Tree 3 :=
  branch [ (0, leaf 537), (1, leaf 1541), (3, leaf 1794), (7, leaf 1994), (15, leaf 2794)]
private def tree54 : Tree 3 :=
  branch [ (0, leaf 74), (1, leaf 1484), (3, leaf 1757), (7, leaf 1958), (15, leaf 2109), (31, leaf 2186), (63, leaf
  2242), (127, leaf 2307), (255, branch [ (0, leaf 57), (1, leaf 153)])]
private def tree55 : Tree 3 :=
  branch [ (0, leaf 74), (1, leaf 1484), (3, leaf 1757), (7, leaf 1958), (15, leaf 2109), (31, leaf 2186), (63, leaf
  2967)]
private def tree56 : Tree 3 :=
  branch [ (0, leaf 537), (1, leaf 1541), (3, leaf 1794), (7, leaf 1994), (15, leaf 2139), (31, leaf 2199), (63, leaf
  2989)]
private def tree57 : Tree 3 :=
  branch [ (0, leaf 537), (1, leaf 1541), (3, leaf 1794), (7, leaf 1994), (15, leaf 2794)]
private def tree58 : Tree 3 :=
  branch [ (0, leaf 343), (1, leaf 1521), (3, leaf 1782), (7, leaf 1980), (15, leaf 2119), (31, leaf 2189), (63, leaf
  2989)]
private def tree59 : Tree 3 :=
  branch [ (0, leaf 1058), (1, leaf 1649), (3, leaf 1880), (7, leaf 2052), (15, leaf 2794)]
private def tree60 : Tree 3 :=
  branch [ (0, leaf 74), (1, leaf 1484), (3, leaf 1757), (7, leaf 1958), (15, leaf 2109), (31, leaf 2186), (63, leaf
  2967)]
private def tree61 : Tree 3 :=
  branch [ (0, leaf 1057), (1, leaf 1648), (3, leaf 1879), (7, leaf 2051), (15, leaf 2139), (31, leaf 2199), (63, leaf
  2989)]
private def tree62 : Tree 3 :=
  branch [ (0, leaf 537), (1, leaf 1541), (3, leaf 1794), (7, leaf 1994), (15, leaf 2794)]
private def tree63 : Tree 3 :=
  branch [ (0, leaf 2404), (1, leaf 2505), (2, leaf 2506), (3, leaf 2695), (7, leaf 2840), (15, leaf 2813)]
private def tree64 : Tree 3 :=
  branch [ (0, leaf 2405), (1, leaf 2507), (2, leaf 2508), (3, leaf 2696), (7, leaf 2841), (15, leaf 2941), (31, leaf
  3003), (63, leaf 2989)]
private def tree65 : Tree 3 :=
  branch [ (0, leaf 2509), (1, leaf 2510), (2, leaf 2511), (3, leaf 2697), (7, leaf 2842), (15, leaf 2794)]
private def tree66 : Tree 3 :=
  branch [ (0, leaf 3248), (1, leaf 3254), (2, leaf 3255), (3, leaf 3283), (7, leaf 3299), (15, leaf 3431), (31, leaf
  3467), (128, branch [ (0, leaf 7), (1, leaf 352), (3, leaf 444), (7, leaf 470), (15, leaf 593)]), (129, branch [ (0,
  leaf 67), (1, leaf 80)]), (130, branch [ (0, leaf 58), (1, leaf 365), (3, leaf 392)]), (131, branch [ (0, leaf 67),
  (1, leaf 80)]), (132, branch [ (0, leaf 7), (1, leaf 352), (3, leaf 664)]), (133, branch [ (0, leaf 67), (1, leaf
  80)]), (134, branch [ (0, leaf 58), (1, leaf 27)]), (135, branch [ (0, leaf 67), (1, leaf 27)]), (136, branch [ (0,
  leaf 7), (1, leaf 352), (3, leaf 444), (7, leaf 470), (15, leaf 479)]), (138, leaf 3469), (140, leaf 3488), (144,
  branch [ (0, leaf 7), (1, leaf 352), (3, leaf 444), (7, leaf 470), (15, leaf 593)]), (145, leaf 3513), (146, leaf
  3514), (147, leaf 3418), (148, leaf 3414), (151, leaf 3432), (152, leaf 3423), (160, branch [ (0, leaf 7), (1, leaf
  352), (3, leaf 444), (7, leaf 470), (15, leaf 593)]), (161, leaf 3521), (162, leaf 3522), (163, leaf 3441), (164, leaf
  3442), (167, leaf 3451), (168, leaf 3448), (176, leaf 3460), (192, branch [ (0, leaf 7), (1, leaf 352), (3, leaf
  615)]), (193, branch [ (0, leaf 67), (1, leaf 80)]), (194, branch [ (0, leaf 154), (1, leaf 412), (3, leaf 392)]),
  (195, branch [ (0, leaf 67), (1, leaf 80)]), (196, branch [ (0, leaf 7), (1, leaf 352), (3, leaf 615)]), (197, branch
  [ (0, leaf 67), (1, leaf 80)]), (198, branch [ (0, leaf 154), (1, leaf 238)]), (199, branch [ (0, leaf 67), (1, leaf
  80)]), (200, branch [ (0, leaf 7), (1, leaf 352), (3, leaf 615)]), (208, branch [ (0, leaf 7), (1, leaf 352), (3, leaf
  615)]), (224, branch [ (0, leaf 7), (1, leaf 352), (3, leaf 615)])]
private def tree67 : Tree 3 :=
  branch [ (0, leaf 343), (1, leaf 1484), (3, leaf 1757), (7, leaf 1958), (15, leaf 2109), (31, leaf 2189), (63, leaf
  2968)]
private def tree68 : Tree 3 :=
  branch [ (0, leaf 343), (1, leaf 1521), (3, leaf 1782), (7, leaf 1980), (15, leaf 2119), (31, leaf 2189), (63, leaf
  2991)]
private def tree69 : Tree 3 :=
  branch [ (0, leaf 837), (1, leaf 1589), (3, leaf 2391)]
private def tree70 : Tree 3 :=
  branch [ (0, leaf 343), (1, leaf 1521), (3, leaf 1782), (7, leaf 1980), (15, leaf 2119), (31, leaf 2189), (63, leaf
  2991)]
private def tree71 : Tree 3 :=
  branch [ (0, leaf 1061), (1, leaf 1651), (3, leaf 2391)]
private def tree72 : Tree 3 :=
  branch [ (0, leaf 1059), (1, leaf 1484), (3, leaf 1757), (7, leaf 1958), (15, leaf 2109), (31, leaf 2211), (63, leaf
  2968)]
private def tree73 : Tree 3 :=
  branch [ (0, leaf 1060), (1, leaf 1650), (3, leaf 1881), (7, leaf 2053), (15, leaf 2155), (31, leaf 2212), (63, leaf
  2991)]
private def tree74 : Tree 3 :=
  branch [ (0, leaf 837), (1, leaf 1589), (3, leaf 2442)]
private def tree75 : Tree 3 :=
  branch [ (0, leaf 2404), (1, leaf 2512), (2, leaf 2513), (3, leaf 2391)]
private def tree76 : Tree 3 :=
  branch [ (0, leaf 2405), (1, leaf 2514), (2, leaf 2515), (3, leaf 2698), (7, leaf 2843), (15, leaf 2942), (31, leaf
  3004), (63, leaf 2991)]
private def tree77 : Tree 3 :=
  branch [ (0, leaf 2516), (1, leaf 2517), (2, leaf 2518), (3, leaf 2442)]
private def tree78 : Tree 3 :=
  branch [ (0, leaf 3248), (1, leaf 3256), (2, leaf 3257), (3, leaf 3357), (7, leaf 3475), (15, leaf 3515), (31, leaf
  3508), (128, branch [ (0, leaf 7), (1, leaf 352), (3, leaf 611)]), (129, branch [ (0, leaf 155), (1, leaf 156)]),
  (130, branch [ (0, leaf 58), (1, leaf 365), (3, leaf 393)]), (132, branch [ (0, leaf 7), (1, leaf 352), (3, leaf
  611)]), (133, leaf 3358), (134, leaf 3359), (136, branch [ (0, leaf 7), (1, leaf 352), (3, leaf 611)]), (137, leaf
  3476), (138, leaf 3469), (140, leaf 3488), (144, branch [ (0, leaf 7), (1, leaf 352), (3, leaf 611)]), (145, leaf
  3509), (146, leaf 3510), (148, leaf 3415), (152, leaf 3423), (160, branch [ (0, leaf 7), (1, leaf 352), (3, leaf
  611)]), (161, leaf 3523), (162, leaf 3524), (164, leaf 3443), (168, leaf 3448), (176, leaf 3458), (192, branch [ (0,
  leaf 7), (1, leaf 352), (3, leaf 611)]), (193, branch [ (0, leaf 155), (1, leaf 156)]), (194, branch [ (0, leaf 239),
  (1, leaf 413), (3, leaf 393)]), (196, branch [ (0, leaf 7), (1, leaf 352), (3, leaf 611)]), (200, branch [ (0, leaf
  7), (1, leaf 352), (3, leaf 611)]), (208, branch [ (0, leaf 7), (1, leaf 352), (3, leaf 611)]), (224, branch [ (0,
  leaf 7), (1, leaf 352), (3, leaf 611)])]
private def tree79 : Tree 3 :=
  branch [ (0, leaf 1062), (1, leaf 1652), (3, leaf 1882), (7, leaf 2054), (15, leaf 2156), (31, leaf 2260), (95, leaf
  2345), (223, branch [ (0, leaf 107), (1, leaf 94)]), (255, leaf 2996)]
private def tree80 : Tree 3 :=
  branch [ (0, leaf 1063), (1, leaf 1653), (3, leaf 2443)]
private def tree81 : Tree 3 :=
  branch [ (0, leaf 3057), (1, leaf 2519), (3, leaf 2391), (64, leaf 3187), (192, branch [ (0, leaf 241), (1, leaf
  242)]), (194, leaf 2520), (196, leaf 2699), (200, leaf 2844), (208, leaf 2943), (224, leaf 3005)]
private def tree82 : Tree 3 :=
  branch [ (0, leaf 3058), (1, leaf 2521), (3, leaf 2700), (7, leaf 2845), (15, leaf 2944), (31, leaf 3082), (64, leaf
  3188), (95, branch [ (0, leaf 107), (1, leaf 148)]), (127, leaf 2996), (159, branch [ (0, leaf 107), (1, leaf 27)]),
  (192, branch [ (0, leaf 243), (1, leaf 244)]), (194, leaf 2522), (196, leaf 2701), (200, leaf 2846), (208, leaf 2945),
  (223, branch [ (0, leaf 107), (1, leaf 240)]), (224, leaf 3006)]
private def tree83 : Tree 3 :=
  branch [ (0, leaf 3059), (1, leaf 2523), (3, leaf 2443), (64, leaf 3189), (192, branch [ (0, leaf 245), (1, leaf
  246)]), (194, leaf 2524), (196, leaf 2702), (200, leaf 2847), (208, leaf 2946), (224, leaf 3007)]
private def tree84 : Tree 3 :=
  branch [ (0, leaf 3345), (1, leaf 3258), (3, leaf 3360), (7, leaf 3352), (64, branch [ (0, leaf 247), (1, leaf 248)]),
  (66, leaf 3259), (68, leaf 3284), (72, leaf 3300), (80, leaf 3315), (96, leaf 3328), (128, branch [ (0, leaf 58), (1,
  leaf 365), (3, leaf 612)]), (129, branch [ (0, leaf 157), (1, leaf 158)]), (130, branch [ (0, leaf 58), (1, leaf 365),
  (3, leaf 394)]), (132, branch [ (0, leaf 58), (1, leaf 365), (3, leaf 612)]), (133, leaf 3361), (134, leaf 3362),
  (136, branch [ (0, leaf 58), (1, leaf 365), (3, leaf 612)]), (137, leaf 3477), (138, leaf 3478), (140, leaf 3496),
  (144, branch [ (0, leaf 58), (1, leaf 365), (3, leaf 612)]), (145, leaf 3509), (146, leaf 3510), (148, leaf 3415),
  (152, leaf 3423), (160, branch [ (0, leaf 58), (1, leaf 365), (3, leaf 612)]), (161, leaf 3525), (162, leaf 3526),
  (164, leaf 3444), (168, leaf 3452), (176, leaf 3458), (192, branch [ (0, leaf 665), (1, leaf 666), (2, leaf 667), (3,
  leaf 612)]), (193, branch [ (0, leaf 157), (1, leaf 158)]), (194, branch [ (0, leaf 249), (1, leaf 414), (3, leaf
  394)]), (196, branch [ (0, leaf 250), (1, leaf 415), (3, leaf 612)]), (200, branch [ (0, leaf 251), (1, leaf 416), (3,
  leaf 612)]), (208, branch [ (0, leaf 252), (1, leaf 417), (3, leaf 612)]), (224, branch [ (0, leaf 253), (1, leaf
  418), (3, leaf 612)])]
private def tree85 : Tree 3 :=
  branch [ (0, leaf 3083), (64, branch [ (0, leaf 254), (1, leaf 255)]), (65, leaf 3190), (66, leaf 3114), (68, leaf
  3109), (72, leaf 3106), (80, leaf 3103), (96, leaf 3099), (128, branch [ (0, leaf 256), (1, leaf 257)]), (129, leaf
  3060), (130, leaf 3046), (132, leaf 3042), (136, leaf 3039), (144, leaf 3035), (160, leaf 3031), (192, branch [ (0,
  leaf 866), (1, leaf 867), (64, leaf 700), (65, leaf 701), (192, branch [ (0, leaf 1), (1, leaf 47), (3, leaf 60)]),
  (193, branch [ (0, leaf 12), (1, leaf 13)]), (194, branch [ (0, leaf 6), (1, leaf 50), (3, leaf 51)]), (195, leaf
  616), (196, branch [ (0, leaf 1), (1, leaf 47), (3, leaf 60)]), (197, leaf 735), (198, leaf 758), (200, branch [ (0,
  leaf 1), (1, leaf 47), (3, leaf 60)]), (201, leaf 592), (202, leaf 775), (204, leaf 578), (208, branch [ (0, leaf 1),
  (1, leaf 47), (3, leaf 60)]), (209, leaf 785), (210, leaf 796), (212, leaf 805), (216, leaf 815), (224, branch [ (0,
  leaf 1), (1, leaf 47), (3, leaf 60)]), (225, leaf 825), (226, leaf 838), (228, leaf 844), (232, leaf 850), (240, leaf
  856), (448, branch [ (0, leaf 1), (1, leaf 47), (3, leaf 60)]), (449, leaf 714), (450, leaf 982), (452, leaf 984),
  (456, leaf 987), (464, leaf 990), (480, leaf 992)]), (193, branch [ (0, leaf 549), (64, leaf 566), (192, branch [ (0,
  leaf 6), (1, leaf 14)]), (193, leaf 258), (194, branch [ (0, leaf 6), (1, leaf 14)]), (196, branch [ (0, leaf 6), (1,
  leaf 14)]), (198, leaf 758), (200, branch [ (0, leaf 6), (1, leaf 14)]), (202, leaf 775), (204, leaf 578), (208,
  branch [ (0, leaf 6), (1, leaf 14)]), (210, leaf 796), (212, leaf 805), (216, leaf 815), (224, branch [ (0, leaf 6),
  (1, leaf 14)]), (226, leaf 838), (228, leaf 844), (232, leaf 850), (240, leaf 856), (448, leaf 895)]), (194, branch [
  (0, leaf 550), (64, leaf 567), (192, branch [ (0, leaf 6), (1, leaf 50), (3, leaf 52)]), (193, branch [ (0, leaf 12),
  (1, leaf 13)]), (194, leaf 419), (196, branch [ (0, leaf 6), (1, leaf 50), (3, leaf 52)]), (197, leaf 735), (200,
  branch [ (0, leaf 6), (1, leaf 50), (3, leaf 52)]), (201, leaf 592), (204, leaf 578), (208, branch [ (0, leaf 6), (1,
  leaf 50), (3, leaf 52)]), (209, leaf 785), (212, leaf 805), (216, leaf 815), (224, branch [ (0, leaf 6), (1, leaf 50),
  (3, leaf 52)]), (225, leaf 825), (228, leaf 844), (232, leaf 850), (240, leaf 856), (448, leaf 896)]), (195, leaf
  2391), (196, branch [ (0, leaf 551), (64, leaf 568), (192, branch [ (0, leaf 1), (1, leaf 47), (3, leaf 60)]), (193,
  branch [ (0, leaf 12), (1, leaf 13)]), (194, branch [ (0, leaf 21), (1, leaf 50), (3, leaf 51)]), (195, leaf 616),
  (196, leaf 461), (200, branch [ (0, leaf 1), (1, leaf 47), (3, leaf 60)]), (201, leaf 592), (202, leaf 775), (208,
  branch [ (0, leaf 1), (1, leaf 47), (3, leaf 60)]), (209, leaf 785), (210, leaf 796), (216, leaf 815), (224, branch [
  (0, leaf 1), (1, leaf 47), (3, leaf 60)]), (225, leaf 825), (226, leaf 838), (232, leaf 850), (240, leaf 856), (448,
  leaf 897)]), (197, leaf 2703), (198, leaf 2627), (200, branch [ (0, leaf 552), (64, leaf 569), (192, branch [ (0, leaf
  1), (1, leaf 47), (3, leaf 60)]), (193, branch [ (0, leaf 12), (1, leaf 13)]), (194, branch [ (0, leaf 6), (1, leaf
  50), (3, leaf 51)]), (195, leaf 616), (196, branch [ (0, leaf 1), (1, leaf 47), (3, leaf 60)]), (197, leaf 735), (198,
  leaf 758), (200, leaf 480), (208, branch [ (0, leaf 1), (1, leaf 47), (3, leaf 60)]), (209, leaf 785), (210, leaf
  796), (212, leaf 805), (224, branch [ (0, leaf 1), (1, leaf 47), (3, leaf 60)]), (225, leaf 825), (226, leaf 838),
  (228, leaf 844), (240, leaf 856), (448, leaf 898)]), (201, leaf 2813), (202, leaf 2770), (204, leaf 2739), (208,
  branch [ (0, leaf 553), (64, leaf 570), (192, branch [ (0, leaf 1), (1, leaf 47), (3, leaf 60)]), (193, branch [ (0,
  leaf 12), (1, leaf 13)]), (194, branch [ (0, leaf 6), (1, leaf 50), (3, leaf 51)]), (195, leaf 616), (196, branch [
  (0, leaf 1), (1, leaf 47), (3, leaf 60)]), (197, leaf 735), (198, leaf 758), (200, branch [ (0, leaf 1), (1, leaf 47),
  (3, leaf 60)]), (201, leaf 592), (202, leaf 775), (204, leaf 578), (208, leaf 499), (224, branch [ (0, leaf 1), (1,
  leaf 47), (3, leaf 60)]), (225, leaf 825), (226, leaf 838), (228, leaf 844), (232, leaf 850), (448, leaf 899)]), (209,
  leaf 2947), (210, leaf 2910), (212, leaf 2902), (216, leaf 2895), (224, branch [ (0, leaf 554), (64, leaf 571), (192,
  branch [ (0, leaf 1), (1, leaf 47), (3, leaf 60)]), (193, branch [ (0, leaf 12), (1, leaf 13)]), (194, branch [ (0,
  leaf 6), (1, leaf 50), (3, leaf 51)]), (195, leaf 616), (196, branch [ (0, leaf 1), (1, leaf 47), (3, leaf 60)]),
  (197, leaf 735), (198, leaf 758), (200, branch [ (0, leaf 1), (1, leaf 47), (3, leaf 60)]), (201, leaf 592), (202,
  leaf 775), (204, leaf 578), (208, branch [ (0, leaf 1), (1, leaf 47), (3, leaf 60)]), (209, leaf 785), (210, leaf
  796), (212, leaf 805), (216, leaf 815), (224, leaf 523), (448, leaf 900)]), (225, leaf 3008), (226, leaf 2984), (228,
  leaf 2979), (232, leaf 2974), (240, leaf 2970)]
private def tree86 : Tree 3 :=
  branch [ (0, branch [ (0, leaf 259), (1, leaf 260)]), (1, leaf 3346), (2, leaf 3343), (4, leaf 3341), (8, leaf 3339),
  (16, leaf 3337), (32, leaf 3335), (64, branch [ (0, leaf 668), (1, leaf 669), (2, leaf 670), (3, leaf 617)]), (65,
  branch [ (0, leaf 261), (1, leaf 262)]), (66, branch [ (0, leaf 263), (1, leaf 420), (3, leaf 421)]), (67, leaf 3260),
  (68, branch [ (0, leaf 264), (1, leaf 422), (3, leaf 617)]), (69, leaf 3285), (70, leaf 3273), (72, branch [ (0, leaf
  265), (1, leaf 423), (3, leaf 617)]), (73, leaf 3301), (74, leaf 3296), (76, leaf 3289), (80, branch [ (0, leaf 266),
  (1, leaf 424), (3, leaf 617)]), (81, leaf 3316), (82, leaf 3312), (84, leaf 3309), (88, leaf 3306), (96, branch [ (0,
  leaf 267), (1, leaf 425), (3, leaf 617)]), (97, leaf 3329), (98, leaf 3326), (100, leaf 3324), (104, leaf 3322), (112,
  leaf 3320), (128, branch [ (0, leaf 675), (1, leaf 676), (2, leaf 677), (3, leaf 618)]), (129, branch [ (0, leaf 268),
  (1, leaf 269)]), (130, branch [ (0, leaf 270), (1, leaf 426), (3, leaf 427)]), (131, leaf 3529), (132, branch [ (0,
  leaf 271), (1, leaf 428), (3, leaf 618)]), (133, leaf 3532), (134, leaf 3392), (136, branch [ (0, leaf 272), (1, leaf
  429), (3, leaf 618)]), (137, leaf 3536), (138, leaf 3538), (140, leaf 3409), (144, branch [ (0, leaf 273), (1, leaf
  430), (3, leaf 618)]), (145, leaf 3541), (146, leaf 3542), (148, leaf 3544), (152, leaf 3546), (160, branch [ (0, leaf
  274), (1, leaf 431), (3, leaf 618)]), (161, leaf 3548), (162, leaf 3553), (164, leaf 3554), (168, leaf 3555), (176,
  leaf 3556), (192, branch [ (0, leaf 975), (1, leaf 976), (2, leaf 977), (3, leaf 920), (7, leaf 921), (64, leaf 912),
  (65, leaf 913), (66, leaf 914), (192, branch [ (0, leaf 1), (1, leaf 47), (3, leaf 60)]), (193, branch [ (0, leaf 12),
  (1, leaf 13)]), (194, branch [ (0, leaf 21), (1, leaf 53), (3, leaf 51)]), (196, branch [ (0, leaf 1), (1, leaf 47),
  (3, leaf 60)]), (197, leaf 922), (198, leaf 923), (200, branch [ (0, leaf 1), (1, leaf 47), (3, leaf 60)]), (201, leaf
  934), (202, leaf 935), (204, leaf 939), (208, branch [ (0, leaf 1), (1, leaf 47), (3, leaf 60)]), (209, leaf 946),
  (210, leaf 947), (212, leaf 951), (216, leaf 956), (224, branch [ (0, leaf 1), (1, leaf 47), (3, leaf 60)]), (225,
  leaf 962), (226, leaf 963), (228, leaf 966), (232, leaf 969), (240, leaf 972), (448, branch [ (0, leaf 1), (1, leaf
  47), (3, leaf 60)]), (449, leaf 928), (450, leaf 929), (452, leaf 993), (456, leaf 996), (464, leaf 999), (480, leaf
  1001)]), (193, branch [ (0, leaf 868), (1, leaf 678), (3, leaf 679), (64, leaf 702), (192, branch [ (0, leaf 22), (1,
  leaf 14)]), (194, branch [ (0, leaf 21), (1, leaf 14)]), (196, branch [ (0, leaf 22), (1, leaf 14)]), (198, leaf 769),
  (200, branch [ (0, leaf 22), (1, leaf 14)]), (202, leaf 779), (204, leaf 584), (208, branch [ (0, leaf 22), (1, leaf
  14)]), (210, leaf 799), (212, leaf 808), (216, leaf 818), (224, branch [ (0, leaf 22), (1, leaf 14)]), (226, leaf
  840), (228, leaf 846), (232, leaf 852), (240, leaf 858), (448, leaf 715)]), (194, branch [ (0, leaf 869), (1, leaf
  878), (3, leaf 680), (64, leaf 703), (65, leaf 1002), (192, branch [ (0, leaf 23), (1, leaf 54), (3, leaf 52)]), (193,
  branch [ (0, leaf 12), (1, leaf 13)]), (194, leaf 681), (196, branch [ (0, leaf 23), (1, leaf 54), (3, leaf 52)]),
  (197, leaf 746), (200, branch [ (0, leaf 23), (1, leaf 54), (3, leaf 52)]), (201, leaf 597), (204, leaf 585), (208,
  branch [ (0, leaf 23), (1, leaf 54), (3, leaf 52)]), (209, leaf 787), (212, leaf 809), (216, leaf 819), (224, branch [
  (0, leaf 23), (1, leaf 54), (3, leaf 52)]), (225, leaf 828), (228, leaf 847), (232, leaf 853), (240, leaf 859), (448,
  leaf 716), (449, leaf 717)]), (195, branch [ (0, leaf 275), (1, leaf 276)]), (196, branch [ (0, leaf 870), (1, leaf
  879), (3, leaf 671), (64, leaf 704), (65, leaf 1003), (192, branch [ (0, leaf 1), (1, leaf 47), (3, leaf 60)]), (193,
  branch [ (0, leaf 12), (1, leaf 13)]), (194, branch [ (0, leaf 21), (1, leaf 53), (3, leaf 51)]), (196, leaf 747),
  (197, leaf 748), (200, branch [ (0, leaf 1), (1, leaf 47), (3, leaf 60)]), (201, leaf 598), (202, leaf 780), (208,
  branch [ (0, leaf 1), (1, leaf 47), (3, leaf 60)]), (209, leaf 788), (210, leaf 800), (216, leaf 820), (224, branch [
  (0, leaf 1), (1, leaf 47), (3, leaf 60)]), (225, leaf 829), (226, leaf 841), (232, leaf 854), (240, leaf 860), (448,
  leaf 718), (449, leaf 719)]), (197, branch [ (0, leaf 277), (1, leaf 278)]), (198, branch [ (0, leaf 279), (1, leaf
  280)]), (199, leaf 3352), (200, branch [ (0, leaf 871), (1, leaf 880), (3, leaf 672), (64, leaf 705), (65, leaf 1004),
  (192, branch [ (0, leaf 1), (1, leaf 47), (3, leaf 60)]), (193, branch [ (0, leaf 12), (1, leaf 13)]), (194, branch [
  (0, leaf 21), (1, leaf 53), (3, leaf 51)]), (196, branch [ (0, leaf 1), (1, leaf 47), (3, leaf 60)]), (197, leaf 749),
  (198, leaf 770), (200, leaf 599), (201, leaf 600), (208, branch [ (0, leaf 1), (1, leaf 47), (3, leaf 60)]), (209,
  leaf 789), (210, leaf 801), (212, leaf 810), (224, branch [ (0, leaf 1), (1, leaf 47), (3, leaf 60)]), (225, leaf
  830), (226, leaf 842), (228, leaf 848), (240, leaf 861), (448, leaf 720), (449, leaf 721)]), (201, branch [ (0, leaf
  281), (1, leaf 282)]), (202, branch [ (0, leaf 283), (1, leaf 284)]), (203, leaf 3479), (204, branch [ (0, leaf 285),
  (1, leaf 286)]), (205, leaf 3497), (206, leaf 3378), (208, branch [ (0, leaf 872), (1, leaf 881), (3, leaf 673), (64,
  leaf 706), (65, leaf 1005), (192, branch [ (0, leaf 1), (1, leaf 47), (3, leaf 60)]), (193, branch [ (0, leaf 12), (1,
  leaf 13)]), (194, branch [ (0, leaf 21), (1, leaf 53), (3, leaf 51)]), (196, branch [ (0, leaf 1), (1, leaf 47), (3,
  leaf 60)]), (197, leaf 750), (198, leaf 771), (200, branch [ (0, leaf 1), (1, leaf 47), (3, leaf 60)]), (201, leaf
  601), (202, leaf 781), (204, leaf 586), (208, leaf 790), (209, leaf 791), (224, branch [ (0, leaf 1), (1, leaf 47),
  (3, leaf 60)]), (225, leaf 831), (226, leaf 843), (228, leaf 849), (232, leaf 855), (448, leaf 722), (449, leaf
  723)]), (209, branch [ (0, leaf 287), (1, leaf 288)]), (210, branch [ (0, leaf 289), (1, leaf 290)]), (211, leaf
  3508), (212, branch [ (0, leaf 291), (1, leaf 292)]), (213, leaf 3419), (214, leaf 3385), (216, branch [ (0, leaf
  293), (1, leaf 294)]), (217, leaf 3433), (218, leaf 3436), (220, leaf 3404), (224, branch [ (0, leaf 873), (1, leaf
  882), (3, leaf 674), (64, leaf 707), (65, leaf 1006), (192, branch [ (0, leaf 1), (1, leaf 47), (3, leaf 60)]), (193,
  branch [ (0, leaf 12), (1, leaf 13)]), (194, branch [ (0, leaf 21), (1, leaf 53), (3, leaf 51)]), (196, branch [ (0,
  leaf 1), (1, leaf 47), (3, leaf 60)]), (197, leaf 751), (198, leaf 772), (200, branch [ (0, leaf 1), (1, leaf 47), (3,
  leaf 60)]), (201, leaf 602), (202, leaf 782), (204, leaf 587), (208, branch [ (0, leaf 1), (1, leaf 47), (3, leaf
  60)]), (209, leaf 792), (210, leaf 802), (212, leaf 811), (216, leaf 821), (224, leaf 832), (225, leaf 833), (448,
  leaf 724), (449, leaf 725)]), (225, branch [ (0, leaf 295), (1, leaf 296)]), (226, branch [ (0, leaf 297), (1, leaf
  298)]), (227, leaf 3527), (228, branch [ (0, leaf 299), (1, leaf 300)]), (229, leaf 3445), (230, leaf 3389), (232,
  branch [ (0, leaf 301), (1, leaf 302)]), (233, leaf 3453), (234, leaf 3456), (236, leaf 3408), (240, branch [ (0, leaf
  303), (1, leaf 304)]), (241, leaf 3461), (242, leaf 3464), (244, leaf 3466), (248, leaf 3557)]
private def tree87 : Tree 3 :=
  branch [ (0, leaf 236), (1, leaf 1479), (3, leaf 1766), (7, leaf 1967), (15, leaf 2113), (31, leaf 2187), (63, leaf
  2240), (127, leaf 2308), (255, branch [ (0, leaf 47), (1, leaf 375), (3, leaf 462), (7, leaf 481), (15, leaf 500),
  (31, leaf 524), (63, leaf 555), (127, leaf 572), (255, branch [ (0, leaf 39), (1, leaf 40)]), (511, branch [ (0, leaf
  39), (1, leaf 40)])])]
private def tree88 : Tree 3 :=
  branch [ (0, leaf 236), (1, leaf 1479), (3, leaf 1766), (7, leaf 1967), (15, leaf 2113), (31, leaf 2187), (63, leaf
  2240), (127, leaf 2308), (255, branch [ (0, leaf 47), (1, leaf 68)])]
private def tree89 : Tree 3 :=
  branch [ (0, leaf 236), (1, leaf 1479), (3, leaf 1766), (7, leaf 1967), (15, leaf 2113), (31, leaf 2187), (63, leaf
  2240), (127, leaf 2308), (255, branch [ (0, leaf 47), (1, leaf 375), (3, leaf 381)])]
private def tree90 : Tree 3 :=
  branch [ (0, leaf 236), (1, leaf 1535), (3, leaf 1766), (7, leaf 1967), (15, leaf 2113), (31, leaf 2187), (63, leaf
  2240), (127, leaf 2308), (255, branch [ (0, leaf 47), (1, leaf 45)])]
private def tree91 : Tree 3 :=
  branch [ (0, leaf 236), (1, leaf 1479), (3, leaf 1788), (7, leaf 1967), (15, leaf 2113), (31, leaf 2187), (63, leaf
  2240), (127, leaf 2308), (255, branch [ (0, leaf 47), (1, leaf 375), (3, leaf 381)])]
private def tree92 : Tree 3 :=
  branch [ (0, leaf 236), (1, leaf 1479), (3, leaf 1766), (7, leaf 1967), (15, leaf 2113), (31, leaf 2187), (63, leaf
  2240), (127, leaf 2308), (255, branch [ (0, leaf 47), (1, leaf 68)])]
private def tree93 : Tree 3 :=
  branch [ (0, leaf 236), (1, leaf 1535), (3, leaf 1766), (7, leaf 1967), (15, leaf 2113), (31, leaf 2187), (63, leaf
  2240), (127, leaf 2308), (255, branch [ (0, leaf 47), (1, leaf 45)])]
private def tree94 : Tree 3 :=
  branch [ (0, leaf 723), (1, leaf 1535), (3, leaf 1805), (7, leaf 2012), (15, leaf 2132), (31, leaf 2194), (63, leaf
  2246), (127, leaf 2320), (255, branch [ (0, leaf 97), (1, leaf 45)])]
private def tree95 : Tree 3 :=
  branch [ (0, leaf 236), (1, leaf 1479), (3, leaf 1788), (7, leaf 1967), (15, leaf 2113), (31, leaf 2187), (63, leaf
  2240), (127, leaf 2308), (255, branch [ (0, leaf 47), (1, leaf 68)])]
private def tree96 : Tree 3 :=
  branch [ (0, leaf 236), (1, leaf 1479), (3, leaf 1788), (7, leaf 1967), (15, leaf 2113), (31, leaf 2187), (63, leaf
  2240), (127, leaf 2308), (255, branch [ (0, leaf 47), (1, leaf 375), (3, leaf 381)])]
private def tree97 : Tree 3 :=
  branch [ (0, leaf 236), (1, leaf 1535), (3, leaf 1766), (7, leaf 1967), (15, leaf 2113), (31, leaf 2187), (63, leaf
  2240), (127, leaf 2308), (255, branch [ (0, leaf 47), (1, leaf 45)])]
private def tree98 : Tree 3 :=
  branch [ (0, leaf 723), (1, leaf 1535), (3, leaf 1805), (7, leaf 2012), (15, leaf 2132), (31, leaf 2194), (63, leaf
  2246), (127, leaf 2320), (255, branch [ (0, leaf 97), (1, leaf 45)])]

def rootsFrom0000 (i : Nat) : Tree 3 :=
  if i < 49 then
    if i < 24 then
      if i < 12 then
        if i < 6 then
          if i < 3 then
            if i < 1 then
              tree0
            else
              if i < 2 then tree1 else tree2
          else
            if i < 4 then
              tree3
            else
              if i < 5 then tree4 else tree5
        else
          if i < 9 then
            if i < 7 then
              tree6
            else
              if i < 8 then tree7 else tree8
          else
            if i < 10 then
              tree9
            else
              if i < 11 then tree10 else tree11
      else
        if i < 18 then
          if i < 15 then
            if i < 13 then
              tree12
            else
              if i < 14 then tree13 else tree14
          else
            if i < 16 then
              tree15
            else
              if i < 17 then tree16 else tree17
        else
          if i < 21 then
            if i < 19 then
              tree18
            else
              if i < 20 then tree19 else tree20
          else
            if i < 22 then
              tree21
            else
              if i < 23 then tree22 else tree23
    else
      if i < 36 then
        if i < 30 then
          if i < 27 then
            if i < 25 then
              tree24
            else
              if i < 26 then tree25 else tree26
          else
            if i < 28 then
              tree27
            else
              if i < 29 then tree28 else tree29
        else
          if i < 33 then
            if i < 31 then
              tree30
            else
              if i < 32 then tree31 else tree32
          else
            if i < 34 then
              tree33
            else
              if i < 35 then tree34 else tree35
      else
        if i < 42 then
          if i < 39 then
            if i < 37 then
              tree36
            else
              if i < 38 then tree37 else tree38
          else
            if i < 40 then
              tree39
            else
              if i < 41 then tree40 else tree41
        else
          if i < 45 then
            if i < 43 then
              tree42
            else
              if i < 44 then tree43 else tree44
          else
            if i < 47 then
              if i < 46 then tree45 else tree46
            else
              if i < 48 then tree47 else tree48
  else
    if i < 74 then
      if i < 61 then
        if i < 55 then
          if i < 52 then
            if i < 50 then
              tree49
            else
              if i < 51 then tree50 else tree51
          else
            if i < 53 then
              tree52
            else
              if i < 54 then tree53 else tree54
        else
          if i < 58 then
            if i < 56 then
              tree55
            else
              if i < 57 then tree56 else tree57
          else
            if i < 59 then
              tree58
            else
              if i < 60 then tree59 else tree60
      else
        if i < 67 then
          if i < 64 then
            if i < 62 then
              tree61
            else
              if i < 63 then tree62 else tree63
          else
            if i < 65 then
              tree64
            else
              if i < 66 then tree65 else tree66
        else
          if i < 70 then
            if i < 68 then
              tree67
            else
              if i < 69 then tree68 else tree69
          else
            if i < 72 then
              if i < 71 then tree70 else tree71
            else
              if i < 73 then tree72 else tree73
    else
      if i < 86 then
        if i < 80 then
          if i < 77 then
            if i < 75 then
              tree74
            else
              if i < 76 then tree75 else tree76
          else
            if i < 78 then
              tree77
            else
              if i < 79 then tree78 else tree79
        else
          if i < 83 then
            if i < 81 then
              tree80
            else
              if i < 82 then tree81 else tree82
          else
            if i < 84 then
              tree83
            else
              if i < 85 then tree84 else tree85
      else
        if i < 92 then
          if i < 89 then
            if i < 87 then
              tree86
            else
              if i < 88 then tree87 else tree88
          else
            if i < 90 then
              tree89
            else
              if i < 91 then tree90 else tree91
        else
          if i < 95 then
            if i < 93 then
              tree92
            else
              if i < 94 then tree93 else tree94
          else
            if i < 97 then
              if i < 96 then tree95 else tree96
            else
              if i < 98 then tree97 else tree98

set_option linter.style.longLine.maxLineLength 121

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target52
