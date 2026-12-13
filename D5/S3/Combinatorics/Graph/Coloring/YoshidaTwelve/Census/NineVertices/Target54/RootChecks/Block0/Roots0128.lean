/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block0/Roots0128
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block0/Roots0128.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Data

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots0128

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 626), (1, leaf 627), (3, leaf 628), (7, leaf 629)],
  branch [(0, leaf 630), (1, leaf 631), (3, leaf 632), (7, leaf 633)],
  branch [(0, leaf 620), (1, leaf 621), (3, leaf 622), (7, leaf 623), (15, leaf 624), (31, leaf 625)],
  branch [(0, leaf 626), (1, leaf 627), (3, leaf 628), (7, leaf 629)],
  branch [(0, leaf 584), (1, leaf 585), (3, leaf 586), (7, leaf 587), (15, leaf 588), (31, leaf 589)],
  branch [(0, leaf 552), (1, leaf 553), (3, leaf 554), (7, leaf 555)],
  branch [(0, leaf 640), (1, leaf 641), (3, leaf 642), (7, leaf 643)],
  branch [(0, leaf 649), (1, leaf 650), (2, leaf 651), (3, leaf 652), (7, leaf 653), (15, leaf 654), (31, leaf 625)],
  branch [(0, leaf 655), (128, branch [(0, leaf 825), (1, leaf 849), (3, leaf 850), (7, leaf 851)]), (129, branch [(0, leaf 852), (1, leaf 853), (3, leaf 854), (7, leaf 855)]), (130, branch [(0, leaf 825), (1, leaf 849), (3, leaf 850), (7, leaf 851)]), (131, branch [(0, leaf 856), (1, leaf 857), (3, leaf 858), (7, leaf 859)]),
    (132, leaf 656), (133, leaf 657), (135, leaf 658), (136, leaf 659), (137, leaf 660), (139, leaf 661), (143, leaf 662), (144, leaf 663), (145, leaf 664), (147, leaf 665), (160, branch [(0, leaf 825), (1, leaf 860)]), (161, branch [(0, leaf 852), (1, leaf 861)]), (162, branch [(0, leaf 825), (1, leaf 860)]), (163, branch [(0,
    leaf 856), (1, leaf 862)]), (192, branch [(0, leaf 825), (1, leaf 849), (3, leaf 863)]), (193, branch [(0, leaf 852), (1, leaf 853), (3, leaf 864)]), (194, branch [(0, leaf 825), (1, leaf 849), (3, leaf 863)]), (195, branch [(0, leaf 856), (1, leaf 857), (3, leaf 865)]), (224, branch [(0, leaf 825), (1, leaf 860)]), (225,
    branch [(0, leaf 852), (1, leaf 861)]), (226, branch [(0, leaf 825), (1, leaf 860)]), (227, branch [(0, leaf 856), (1, leaf 862)])],
  branch [(0, leaf 666), (1, leaf 667), (3, leaf 668), (7, leaf 669), (15, leaf 670), (31, leaf 671)],
  branch [(0, leaf 672), (1, leaf 673), (3, leaf 674), (7, leaf 675), (15, leaf 676), (31, leaf 677)],
  branch [(0, leaf 678), (1, leaf 679), (3, leaf 680), (7, leaf 681), (15, leaf 682), (31, leaf 683)],
  branch [(0, leaf 684), (1, leaf 685), (3, leaf 686), (7, leaf 687), (15, leaf 688)],
  branch [(0, leaf 678), (1, leaf 679), (3, leaf 680), (7, leaf 681), (15, leaf 682), (31, leaf 689), (63, leaf 690), (127, leaf 691), (255, branch [(0, leaf 866), (1, leaf 867)])],
  branch [(0, leaf 692), (1, leaf 693), (3, leaf 694), (7, leaf 695), (15, leaf 696), (31, leaf 697)],
  branch [(0, leaf 698), (1, leaf 699), (3, leaf 700), (7, leaf 701), (15, leaf 702), (31, leaf 703)],
  branch [(0, leaf 704), (1, leaf 705), (3, leaf 706), (7, leaf 707), (15, leaf 708), (31, leaf 709)],
  branch [(0, leaf 678), (1, leaf 679), (3, leaf 710)],
  branch [(0, leaf 711), (1, leaf 712), (3, leaf 713)],
  branch [(0, leaf 666), (1, leaf 667), (3, leaf 668), (7, leaf 669), (15, leaf 670), (31, leaf 671)],
  branch [(0, leaf 678), (1, leaf 679), (3, leaf 680), (7, leaf 681), (15, leaf 682), (31, leaf 683)],
  branch [(0, leaf 666), (1, leaf 667), (3, leaf 668), (7, leaf 669), (15, leaf 670), (31, leaf 671)],
  branch [(0, leaf 672), (1, leaf 673), (3, leaf 674), (7, leaf 675), (15, leaf 676), (31, leaf 677)],
  branch [(0, leaf 678), (1, leaf 679), (3, leaf 680), (7, leaf 681), (15, leaf 682), (31, leaf 714)],
  branch [(0, leaf 711), (1, leaf 712), (3, leaf 715), (7, leaf 716), (15, leaf 717), (31, leaf 718)],
  branch [(0, leaf 684), (1, leaf 685), (3, leaf 719)],
  branch [(0, leaf 678), (1, leaf 679), (3, leaf 680), (7, leaf 681), (15, leaf 682), (31, leaf 689), (63, leaf 690), (127, leaf 691), (255, branch [(0, leaf 866), (1, leaf 868)])],
  branch [(0, leaf 720), (1, leaf 721), (3, leaf 722), (7, leaf 723), (15, leaf 724), (31, leaf 725)],
  branch [(0, leaf 726), (1, leaf 727), (3, leaf 728)],
  branch [(0, leaf 729), (1, leaf 730), (3, leaf 713)],
  branch [(0, leaf 692), (1, leaf 693), (3, leaf 694), (7, leaf 695), (15, leaf 696), (31, leaf 697)],
  branch [(0, leaf 698), (1, leaf 699), (3, leaf 700), (7, leaf 701), (15, leaf 702), (31, leaf 703)],
  branch [(0, leaf 678), (1, leaf 679), (3, leaf 710)],
  branch [(0, leaf 692), (1, leaf 693), (3, leaf 694), (7, leaf 695), (15, leaf 696), (31, leaf 697)],
  branch [(0, leaf 698), (1, leaf 699), (3, leaf 700), (7, leaf 701), (15, leaf 702), (31, leaf 703)],
  branch [(0, leaf 704), (1, leaf 705), (3, leaf 706), (7, leaf 707), (15, leaf 708), (31, leaf 709)],
  branch [(0, leaf 678), (1, leaf 679), (3, leaf 710)],
  branch [(0, leaf 711), (1, leaf 712), (3, leaf 713)],
  branch [(0, leaf 666), (1, leaf 667), (3, leaf 668), (7, leaf 669), (15, leaf 670), (31, leaf 671)],
  branch [(0, leaf 678), (1, leaf 679), (3, leaf 680), (7, leaf 681), (15, leaf 682), (31, leaf 714)],
  branch [(0, leaf 731), (1, leaf 732), (3, leaf 733)],
  branch [(0, leaf 734), (1, leaf 735), (3, leaf 736), (7, leaf 737), (15, leaf 738), (31, leaf 725)],
  branch [(0, leaf 726), (1, leaf 727), (3, leaf 728)],
  branch [(0, leaf 720), (1, leaf 721), (3, leaf 722), (7, leaf 723), (15, leaf 724), (31, leaf 725)],
  branch [(0, leaf 726), (1, leaf 727), (3, leaf 728)],
  branch [(0, leaf 729), (1, leaf 730), (3, leaf 713)],
  branch [(0, leaf 692), (1, leaf 693), (3, leaf 694), (7, leaf 695), (15, leaf 696), (31, leaf 697)],
  branch [(0, leaf 698), (1, leaf 699), (3, leaf 700), (7, leaf 701), (15, leaf 702), (31, leaf 703)],
  branch [(0, leaf 678), (1, leaf 679), (3, leaf 710)],
  branch [(0, leaf 739), (1, leaf 740), (3, leaf 741)],
  branch [(0, leaf 731), (1, leaf 732), (3, leaf 733)],
  branch [(0, leaf 742), (1, leaf 743), (2, leaf 744), (3, leaf 745), (7, leaf 746), (15, leaf 747), (31, leaf 725)],
  branch [(0, leaf 726), (1, leaf 727), (3, leaf 728)],
  branch [(0, leaf 748), (128, branch [(0, leaf 869), (1, leaf 870), (3, leaf 871)]), (129, branch [(0, leaf 872), (1, leaf 873), (3, leaf 874)]), (130, leaf 749), (131, leaf 750), (132, leaf 563), (133, leaf 564), (135, leaf 751), (136, leaf 752), (137, leaf 753), (144, leaf 754), (145, leaf 755), (160, branch [(0, leaf 869),
    (1, leaf 875)]), (161, branch [(0, leaf 872), (1, leaf 876)]), (192, branch [(0, leaf 869), (1, leaf 870), (3, leaf 871)]), (193, branch [(0, leaf 872), (1, leaf 873), (3, leaf 874)]), (224, branch [(0, leaf 869), (1, leaf 875)]), (225, branch [(0, leaf 872), (1, leaf 876)])],
  branch [(0, leaf 756), (1, leaf 757), (3, leaf 758), (7, leaf 759), (15, leaf 760), (31, leaf 761), (63, leaf 762), (127, leaf 763), (255, branch [(0, leaf 877), (1, leaf 878)])],
  branch [(0, leaf 764), (1, leaf 765), (3, leaf 766), (7, leaf 767), (15, leaf 768), (31, leaf 769), (63, leaf 770), (127, leaf 771), (255, branch [(0, leaf 879), (1, leaf 880), (3, leaf 881)])],
  branch [(0, leaf 772), (1, leaf 773), (3, leaf 774), (7, leaf 775), (15, leaf 776), (31, leaf 777), (63, leaf 778), (127, leaf 779), (255, branch [(0, leaf 882), (1, leaf 883)])],
  branch [(0, leaf 780), (1, leaf 781), (3, leaf 782), (7, leaf 783), (15, leaf 784), (31, leaf 785), (63, leaf 786), (127, leaf 763), (255, branch [(0, leaf 884), (1, leaf 878)])],
  branch [(0, leaf 787), (1, leaf 788), (3, leaf 789), (7, leaf 790), (15, leaf 791), (31, leaf 792), (63, leaf 793), (127, leaf 794), (255, branch [(0, leaf 885), (1, leaf 886)])],
  branch [(0, leaf 794), (128, leaf 795), (129, leaf 796), (131, leaf 797), (135, leaf 798), (143, leaf 799), (159, leaf 800), (191, leaf 801), (255, branch [(0, leaf 887), (1, leaf 888)])],
  branch [(0, leaf 802), (1, leaf 803), (3, leaf 804), (7, leaf 805), (15, leaf 806), (31, leaf 807), (63, leaf 808), (127, leaf 809), (255, branch [(0, leaf 889), (1, leaf 890)])],
  branch [(0, leaf 810), (1, leaf 811), (3, leaf 812), (7, leaf 813), (15, leaf 814), (31, leaf 815), (63, leaf 816), (127, leaf 779), (255, branch [(0, leaf 891), (1, leaf 883)])],
  branch [(0, leaf 779), (128, leaf 787), (129, leaf 788), (131, leaf 789), (135, leaf 790), (143, leaf 791), (159, leaf 792), (191, leaf 793), (255, branch [(0, leaf 885), (1, leaf 886)])],
  branch [(0, leaf 817), (1, leaf 818), (2, leaf 819), (3, leaf 820), (7, leaf 821), (15, leaf 822), (31, leaf 823), (63, leaf 824), (127, leaf 825), (255, branch [(0, leaf 892), (1, leaf 893)])],
  branch [(0, leaf 826), (1, leaf 827), (2, leaf 828), (3, leaf 829), (7, leaf 830), (15, leaf 831), (31, leaf 832), (63, leaf 833), (127, leaf 779), (255, branch [(0, leaf 894), (1, leaf 883)])],
  branch [(0, leaf 834), (1, leaf 835), (128, branch [(0, leaf 895), (1, leaf 896), (3, leaf 897), (7, leaf 898), (15, leaf 899), (31, leaf 900), (63, leaf 901), (127, leaf 902), (255, leaf 903), (511, branch [(0, leaf 254), (1, leaf 255)])]), (129, branch [(0, leaf 904), (1, leaf 905), (3, leaf 906)]), (130, branch [(0, leaf
    907), (1, leaf 908)]), (131, branch [(0, leaf 909), (1, leaf 910)]), (132, branch [(0, leaf 895), (1, leaf 911)]), (133, branch [(0, leaf 904), (1, leaf 912)]), (134, branch [(0, leaf 907), (1, leaf 908)]), (135, branch [(0, leaf 913), (1, leaf 914)]), (136, branch [(0, leaf 895), (1, leaf 915)]), (137, branch [(0, leaf
    904), (1, leaf 916)]), (138, branch [(0, leaf 907), (1, leaf 908)]), (139, branch [(0, leaf 909), (1, leaf 910)]), (140, branch [(0, leaf 895), (1, leaf 911)]), (141, branch [(0, leaf 904), (1, leaf 912)]), (142, branch [(0, leaf 907), (1, leaf 908)]), (143, branch [(0, leaf 917), (1, leaf 914)]), (144, branch [(0, leaf
    895), (1, leaf 918)]), (145, branch [(0, leaf 904), (1, leaf 919)]), (146, branch [(0, leaf 907), (1, leaf 908)]), (147, branch [(0, leaf 909), (1, leaf 910)]), (148, branch [(0, leaf 895), (1, leaf 911)]), (149, branch [(0, leaf 904), (1, leaf 912)]), (150, branch [(0, leaf 907), (1, leaf 908)]), (151, branch [(0, leaf
    913), (1, leaf 914)]), (152, branch [(0, leaf 895), (1, leaf 915)]), (153, branch [(0, leaf 904), (1, leaf 916)]), (154, branch [(0, leaf 907), (1, leaf 908)]), (155, branch [(0, leaf 909), (1, leaf 910)]), (156, branch [(0, leaf 895), (1, leaf 911)]), (157, branch [(0, leaf 904), (1, leaf 912)]), (158, branch [(0, leaf
    907), (1, leaf 908)]), (159, branch [(0, leaf 920), (1, leaf 914)]), (160, branch [(0, leaf 895), (1, leaf 896), (3, leaf 921)]), (161, branch [(0, leaf 904), (1, leaf 905), (3, leaf 906)]), (162, branch [(0, leaf 907), (1, leaf 908)]), (163, branch [(0, leaf 909), (1, leaf 910)]), (164, branch [(0, leaf 895), (1, leaf
    911)]), (165, branch [(0, leaf 904), (1, leaf 912)]), (166, branch [(0, leaf 907), (1, leaf 908)]), (167, branch [(0, leaf 913), (1, leaf 914)]), (168, branch [(0, leaf 895), (1, leaf 915)]), (169, branch [(0, leaf 904), (1, leaf 916)]), (170, branch [(0, leaf 907), (1, leaf 908)]), (171, branch [(0, leaf 909), (1, leaf
    910)]), (172, branch [(0, leaf 895), (1, leaf 911)]), (173, branch [(0, leaf 904), (1, leaf 912)]), (174, branch [(0, leaf 907), (1, leaf 908)]), (175, branch [(0, leaf 917), (1, leaf 914)]), (176, branch [(0, leaf 895), (1, leaf 918)]), (177, branch [(0, leaf 904), (1, leaf 919)]), (178, branch [(0, leaf 907), (1, leaf
    908)]), (179, branch [(0, leaf 909), (1, leaf 910)]), (180, branch [(0, leaf 895), (1, leaf 911)]), (181, branch [(0, leaf 904), (1, leaf 912)]), (182, branch [(0, leaf 907), (1, leaf 908)]), (183, branch [(0, leaf 913), (1, leaf 914)]), (184, branch [(0, leaf 895), (1, leaf 915)]), (185, branch [(0, leaf 904), (1, leaf
    916)]), (186, branch [(0, leaf 907), (1, leaf 908)]), (187, branch [(0, leaf 909), (1, leaf 910)]), (188, branch [(0, leaf 895), (1, leaf 911)]), (189, branch [(0, leaf 904), (1, leaf 912)]), (190, branch [(0, leaf 907), (1, leaf 908)]), (191, branch [(0, leaf 922), (1, leaf 914)]), (192, branch [(0, leaf 895), (1, leaf
    896), (3, leaf 923)]), (193, branch [(0, leaf 904), (1, leaf 905), (3, leaf 906)]), (194, branch [(0, leaf 907), (1, leaf 908)]), (195, branch [(0, leaf 909), (1, leaf 910)]), (196, branch [(0, leaf 895), (1, leaf 911)]), (197, branch [(0, leaf 904), (1, leaf 912)]), (198, branch [(0, leaf 907), (1, leaf 908)]), (199, branch
    [(0, leaf 913), (1, leaf 914)]), (200, branch [(0, leaf 895), (1, leaf 915)]), (201, branch [(0, leaf 904), (1, leaf 916)]), (202, branch [(0, leaf 907), (1, leaf 908)]), (203, branch [(0, leaf 909), (1, leaf 910)]), (204, branch [(0, leaf 895), (1, leaf 911)]), (205, branch [(0, leaf 904), (1, leaf 912)]), (206, branch [(0,
    leaf 907), (1, leaf 908)]), (207, branch [(0, leaf 917), (1, leaf 914)]), (208, branch [(0, leaf 895), (1, leaf 918)]), (209, branch [(0, leaf 904), (1, leaf 919)]), (210, branch [(0, leaf 907), (1, leaf 908)]), (211, branch [(0, leaf 909), (1, leaf 910)]), (212, branch [(0, leaf 895), (1, leaf 911)]), (213, branch [(0, leaf
    904), (1, leaf 912)]), (214, branch [(0, leaf 907), (1, leaf 908)]), (215, branch [(0, leaf 913), (1, leaf 914)]), (216, branch [(0, leaf 895), (1, leaf 915)]), (217, branch [(0, leaf 904), (1, leaf 916)]), (218, branch [(0, leaf 907), (1, leaf 908)]), (219, branch [(0, leaf 909), (1, leaf 910)]), (220, branch [(0, leaf
    895), (1, leaf 911)]), (221, branch [(0, leaf 904), (1, leaf 912)]), (222, branch [(0, leaf 907), (1, leaf 908)]), (223, branch [(0, leaf 920), (1, leaf 914)]), (224, branch [(0, leaf 895), (1, leaf 896), (3, leaf 921)]), (225, branch [(0, leaf 904), (1, leaf 905), (3, leaf 906)]), (226, branch [(0, leaf 907), (1, leaf
    908)]), (227, branch [(0, leaf 909), (1, leaf 910)]), (228, branch [(0, leaf 895), (1, leaf 911)]), (229, branch [(0, leaf 904), (1, leaf 912)]), (230, branch [(0, leaf 907), (1, leaf 908)]), (231, branch [(0, leaf 913), (1, leaf 914)]), (232, branch [(0, leaf 895), (1, leaf 915)]), (233, branch [(0, leaf 904), (1, leaf
    916)]), (234, branch [(0, leaf 907), (1, leaf 908)]), (235, branch [(0, leaf 909), (1, leaf 910)]), (236, branch [(0, leaf 895), (1, leaf 911)]), (237, branch [(0, leaf 904), (1, leaf 912)]), (238, branch [(0, leaf 907), (1, leaf 908)]), (239, branch [(0, leaf 917), (1, leaf 914)]), (240, branch [(0, leaf 895), (1, leaf
    918)]), (241, branch [(0, leaf 904), (1, leaf 919)]), (242, branch [(0, leaf 907), (1, leaf 908)]), (243, branch [(0, leaf 909), (1, leaf 910)]), (244, branch [(0, leaf 895), (1, leaf 911)]), (245, branch [(0, leaf 904), (1, leaf 912)]), (246, branch [(0, leaf 907), (1, leaf 908)]), (247, branch [(0, leaf 913), (1, leaf
    914)]), (248, branch [(0, leaf 895), (1, leaf 915)]), (249, branch [(0, leaf 904), (1, leaf 916)]), (250, branch [(0, leaf 907), (1, leaf 908)]), (251, branch [(0, leaf 909), (1, leaf 910)]), (252, branch [(0, leaf 895), (1, leaf 911)]), (253, branch [(0, leaf 904), (1, leaf 912)]), (254, branch [(0, leaf 907), (1, leaf
    908)]), (255, branch [(0, leaf 924), (128, leaf 925), (384, branch [(0, leaf 256), (1, leaf 257)]), (385, leaf 914), (386, leaf 926), (388, leaf 927), (392, leaf 928), (400, leaf 929), (416, leaf 930), (448, leaf 931)])],
  branch [(0, leaf 836), (1, leaf 837), (3, leaf 838), (7, leaf 839), (15, leaf 840), (31, leaf 841)],
  branch [(0, leaf 842), (1, leaf 843), (3, leaf 844), (7, leaf 845), (15, leaf 846), (31, leaf 847)],
  branch [(0, leaf 848), (1, leaf 849), (3, leaf 850)],
  branch [(0, leaf 851), (1, leaf 852), (3, leaf 853), (7, leaf 854), (15, leaf 855), (31, leaf 856)],
  branch [(0, leaf 857), (1, leaf 858), (3, leaf 859)],
  branch [(0, leaf 729), (1, leaf 860), (3, leaf 861)],
  branch [(0, leaf 862), (1, leaf 863), (3, leaf 864), (7, leaf 865), (15, leaf 866), (31, leaf 867)],
  branch [(0, leaf 868), (1, leaf 869), (3, leaf 870), (7, leaf 871), (15, leaf 872), (31, leaf 873)],
  branch [(0, leaf 874), (1, leaf 875), (3, leaf 876), (7, leaf 877), (15, leaf 878), (31, leaf 847)],
  branch [(0, leaf 879), (1, leaf 880), (3, leaf 881)],
  branch [(0, leaf 842), (1, leaf 843), (3, leaf 861)],
  branch [(0, leaf 862), (1, leaf 863), (3, leaf 864), (7, leaf 865), (15, leaf 866), (31, leaf 867)],
  branch [(0, leaf 868), (1, leaf 869), (3, leaf 870), (7, leaf 871), (15, leaf 872), (31, leaf 873)],
  branch [(0, leaf 879), (1, leaf 880), (3, leaf 881)],
  branch [(0, leaf 882), (1, leaf 883), (3, leaf 884), (7, leaf 885), (15, leaf 886), (31, leaf 887)],
  branch [(0, leaf 836), (1, leaf 837), (3, leaf 838), (7, leaf 839), (15, leaf 840), (31, leaf 841)],
  branch [(0, leaf 879), (1, leaf 880), (3, leaf 888), (7, leaf 889), (15, leaf 890), (31, leaf 891)],
  branch [(0, leaf 842), (1, leaf 843), (3, leaf 844), (7, leaf 845), (15, leaf 846), (31, leaf 847)],
  branch [(0, leaf 848), (1, leaf 849), (3, leaf 850)],
  branch [(0, leaf 892), (1, leaf 893), (3, leaf 894)],
  branch [(0, leaf 895), (1, leaf 896), (3, leaf 897), (7, leaf 898), (15, leaf 899), (31, leaf 856)],
  branch [(0, leaf 857), (1, leaf 858), (3, leaf 859)],
  branch [(0, leaf 729), (1, leaf 860), (3, leaf 861)],
  branch [(0, leaf 851), (1, leaf 852), (3, leaf 853), (7, leaf 854), (15, leaf 855), (31, leaf 856)],
  branch [(0, leaf 857), (1, leaf 858), (3, leaf 859)],
  branch [(0, leaf 729), (1, leaf 860), (3, leaf 861)],
  branch [(0, leaf 862), (1, leaf 863), (3, leaf 864), (7, leaf 865), (15, leaf 866), (31, leaf 867)],
  branch [(0, leaf 868), (1, leaf 869), (3, leaf 870), (7, leaf 871), (15, leaf 872), (31, leaf 873)],
  branch [(0, leaf 874), (1, leaf 875), (3, leaf 876), (7, leaf 877), (15, leaf 878), (31, leaf 847)],
  branch [(0, leaf 879), (1, leaf 880), (3, leaf 881)],
  branch [(0, leaf 842), (1, leaf 843), (3, leaf 861)],
  branch [(0, leaf 739), (1, leaf 740), (3, leaf 741)],
  branch [(0, leaf 892), (1, leaf 893), (3, leaf 894)],
  branch [(0, leaf 900), (1, leaf 901), (2, leaf 902), (3, leaf 903), (7, leaf 904), (15, leaf 905), (31, leaf 856)],
  branch [(0, leaf 857), (1, leaf 858), (3, leaf 859)],
  branch [(0, leaf 729), (1, leaf 860), (3, leaf 861)],
  branch [(0, leaf 906), (128, branch [(0, leaf 869), (1, leaf 932), (3, leaf 933)]), (129, branch [(0, leaf 934), (1, leaf 935), (3, leaf 936)]), (130, leaf 907), (131, leaf 908), (132, leaf 909), (133, leaf 910), (135, leaf 911), (136, leaf 912), (137, leaf 913), (143, leaf 914), (144, leaf 915), (145, leaf 916), (160, branch
    [(0, leaf 869), (1, leaf 937)]), (161, branch [(0, leaf 934), (1, leaf 938)]), (192, branch [(0, leaf 869), (1, leaf 932), (3, leaf 933)]), (193, branch [(0, leaf 934), (1, leaf 935), (3, leaf 936)]), (224, branch [(0, leaf 869), (1, leaf 937)]), (225, branch [(0, leaf 934), (1, leaf 938)])],
  branch [(0, leaf 917), (1, leaf 918), (3, leaf 919), (7, leaf 920), (15, leaf 921), (31, leaf 922)],
  branch [(0, leaf 923), (1, leaf 924), (3, leaf 925), (7, leaf 926), (15, leaf 927), (31, leaf 928)],
  branch [(0, leaf 929), (1, leaf 930), (3, leaf 931)],
  branch [(0, leaf 932), (1, leaf 933), (3, leaf 934)],
  branch [(0, leaf 929), (1, leaf 930), (3, leaf 935), (7, leaf 936), (15, leaf 937), (31, leaf 938)],
  branch [(0, leaf 939), (1, leaf 940), (3, leaf 941)],
  branch [(0, leaf 942), (1, leaf 943), (3, leaf 944), (7, leaf 945), (15, leaf 946), (31, leaf 947)],
  branch [(0, leaf 948), (1, leaf 949), (3, leaf 950)],
  branch [(0, leaf 951), (1, leaf 952), (3, leaf 934)],
  branch [(0, leaf 917), (1, leaf 918), (3, leaf 919), (7, leaf 920), (15, leaf 921), (31, leaf 922)],
  branch [(0, leaf 929), (1, leaf 930), (3, leaf 931)],
  branch [(0, leaf 917), (1, leaf 918), (3, leaf 919), (7, leaf 920), (15, leaf 921), (31, leaf 922)],
  branch [(0, leaf 923), (1, leaf 924), (3, leaf 925), (7, leaf 926), (15, leaf 927), (31, leaf 928)],
  branch [(0, leaf 929), (1, leaf 930), (3, leaf 931)],
  branch [(0, leaf 932), (1, leaf 933), (3, leaf 934)],
  branch [(0, leaf 929), (1, leaf 930), (3, leaf 935), (7, leaf 936), (15, leaf 937), (31, leaf 938)],
  branch [(0, leaf 939), (1, leaf 940), (3, leaf 941)],
  branch [(0, leaf 953), (1, leaf 954), (3, leaf 955)],
  branch [(0, leaf 734), (1, leaf 735), (3, leaf 736), (7, leaf 737), (15, leaf 956), (31, leaf 947)],
  branch [(0, leaf 948), (1, leaf 949), (3, leaf 950)],
  branch [(0, leaf 942), (1, leaf 943), (3, leaf 944), (7, leaf 945), (15, leaf 946), (31, leaf 947)],
  branch [(0, leaf 948), (1, leaf 949), (3, leaf 950)],
  branch [(0, leaf 951), (1, leaf 952), (3, leaf 934)],
  branch [(0, leaf 917), (1, leaf 918), (3, leaf 919), (7, leaf 920), (15, leaf 921), (31, leaf 922)],
  branch [(0, leaf 929), (1, leaf 930), (3, leaf 931)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 4 8 (catalog8 i) (roots.getD (i - 128) (leaf 0))

private theorem checked128_132 (i : Nat) (hl : 128 ≤ i) (hh : i < 132) :
    checkRoot i = true :=
  checkBlock_sound (start := 128) (count := 4) rfl i hl hh
private theorem checked132_136 (i : Nat) (hl : 132 ≤ i) (hh : i < 136) :
    checkRoot i = true :=
  checkBlock_sound (start := 132) (count := 4) rfl i hl hh
private theorem checked128_136 (i : Nat) (hl : 128 ≤ i) (hh : i < 136) :
    checkRoot i = true :=
  replay_split checked128_132 checked132_136 i hl hh
private theorem checked136_140 (i : Nat) (hl : 136 ≤ i) (hh : i < 140) :
    checkRoot i = true :=
  checkBlock_sound (start := 136) (count := 4) rfl i hl hh
private theorem checked140_144 (i : Nat) (hl : 140 ≤ i) (hh : i < 144) :
    checkRoot i = true :=
  checkBlock_sound (start := 140) (count := 4) rfl i hl hh
private theorem checked136_144 (i : Nat) (hl : 136 ≤ i) (hh : i < 144) :
    checkRoot i = true :=
  replay_split checked136_140 checked140_144 i hl hh
private theorem checked128_144 (i : Nat) (hl : 128 ≤ i) (hh : i < 144) :
    checkRoot i = true :=
  replay_split checked128_136 checked136_144 i hl hh
private theorem checked144_148 (i : Nat) (hl : 144 ≤ i) (hh : i < 148) :
    checkRoot i = true :=
  checkBlock_sound (start := 144) (count := 4) rfl i hl hh
private theorem checked148_152 (i : Nat) (hl : 148 ≤ i) (hh : i < 152) :
    checkRoot i = true :=
  checkBlock_sound (start := 148) (count := 4) rfl i hl hh
private theorem checked144_152 (i : Nat) (hl : 144 ≤ i) (hh : i < 152) :
    checkRoot i = true :=
  replay_split checked144_148 checked148_152 i hl hh
private theorem checked152_156 (i : Nat) (hl : 152 ≤ i) (hh : i < 156) :
    checkRoot i = true :=
  checkBlock_sound (start := 152) (count := 4) rfl i hl hh
private theorem checked156_160 (i : Nat) (hl : 156 ≤ i) (hh : i < 160) :
    checkRoot i = true :=
  checkBlock_sound (start := 156) (count := 4) rfl i hl hh
private theorem checked152_160 (i : Nat) (hl : 152 ≤ i) (hh : i < 160) :
    checkRoot i = true :=
  replay_split checked152_156 checked156_160 i hl hh
private theorem checked144_160 (i : Nat) (hl : 144 ≤ i) (hh : i < 160) :
    checkRoot i = true :=
  replay_split checked144_152 checked152_160 i hl hh
private theorem checked128_160 (i : Nat) (hl : 128 ≤ i) (hh : i < 160) :
    checkRoot i = true :=
  replay_split checked128_144 checked144_160 i hl hh
private theorem checked160_164 (i : Nat) (hl : 160 ≤ i) (hh : i < 164) :
    checkRoot i = true :=
  checkBlock_sound (start := 160) (count := 4) rfl i hl hh
private theorem checked164_168 (i : Nat) (hl : 164 ≤ i) (hh : i < 168) :
    checkRoot i = true :=
  checkBlock_sound (start := 164) (count := 4) rfl i hl hh
private theorem checked160_168 (i : Nat) (hl : 160 ≤ i) (hh : i < 168) :
    checkRoot i = true :=
  replay_split checked160_164 checked164_168 i hl hh
private theorem checked168_172 (i : Nat) (hl : 168 ≤ i) (hh : i < 172) :
    checkRoot i = true :=
  checkBlock_sound (start := 168) (count := 4) rfl i hl hh
private theorem checked172_176 (i : Nat) (hl : 172 ≤ i) (hh : i < 176) :
    checkRoot i = true :=
  checkBlock_sound (start := 172) (count := 4) rfl i hl hh
private theorem checked168_176 (i : Nat) (hl : 168 ≤ i) (hh : i < 176) :
    checkRoot i = true :=
  replay_split checked168_172 checked172_176 i hl hh
private theorem checked160_176 (i : Nat) (hl : 160 ≤ i) (hh : i < 176) :
    checkRoot i = true :=
  replay_split checked160_168 checked168_176 i hl hh
private theorem checked176_180 (i : Nat) (hl : 176 ≤ i) (hh : i < 180) :
    checkRoot i = true :=
  checkBlock_sound (start := 176) (count := 4) rfl i hl hh
private theorem checked180_184 (i : Nat) (hl : 180 ≤ i) (hh : i < 184) :
    checkRoot i = true :=
  checkBlock_sound (start := 180) (count := 4) rfl i hl hh
private theorem checked176_184 (i : Nat) (hl : 176 ≤ i) (hh : i < 184) :
    checkRoot i = true :=
  replay_split checked176_180 checked180_184 i hl hh
private theorem checked184_188 (i : Nat) (hl : 184 ≤ i) (hh : i < 188) :
    checkRoot i = true :=
  checkBlock_sound (start := 184) (count := 4) rfl i hl hh
private theorem checked188_192 (i : Nat) (hl : 188 ≤ i) (hh : i < 192) :
    checkRoot i = true :=
  checkBlock_sound (start := 188) (count := 4) rfl i hl hh
private theorem checked184_192 (i : Nat) (hl : 184 ≤ i) (hh : i < 192) :
    checkRoot i = true :=
  replay_split checked184_188 checked188_192 i hl hh
private theorem checked176_192 (i : Nat) (hl : 176 ≤ i) (hh : i < 192) :
    checkRoot i = true :=
  replay_split checked176_184 checked184_192 i hl hh
private theorem checked160_192 (i : Nat) (hl : 160 ≤ i) (hh : i < 192) :
    checkRoot i = true :=
  replay_split checked160_176 checked176_192 i hl hh
private theorem checked128_192 (i : Nat) (hl : 128 ≤ i) (hh : i < 192) :
    checkRoot i = true :=
  replay_split checked128_160 checked160_192 i hl hh
private theorem checked192_196 (i : Nat) (hl : 192 ≤ i) (hh : i < 196) :
    checkRoot i = true :=
  checkBlock_sound (start := 192) (count := 4) rfl i hl hh
private theorem checked196_200 (i : Nat) (hl : 196 ≤ i) (hh : i < 200) :
    checkRoot i = true :=
  checkBlock_sound (start := 196) (count := 4) rfl i hl hh
private theorem checked192_200 (i : Nat) (hl : 192 ≤ i) (hh : i < 200) :
    checkRoot i = true :=
  replay_split checked192_196 checked196_200 i hl hh
private theorem checked200_204 (i : Nat) (hl : 200 ≤ i) (hh : i < 204) :
    checkRoot i = true :=
  checkBlock_sound (start := 200) (count := 4) rfl i hl hh
private theorem checked204_208 (i : Nat) (hl : 204 ≤ i) (hh : i < 208) :
    checkRoot i = true :=
  checkBlock_sound (start := 204) (count := 4) rfl i hl hh
private theorem checked200_208 (i : Nat) (hl : 200 ≤ i) (hh : i < 208) :
    checkRoot i = true :=
  replay_split checked200_204 checked204_208 i hl hh
private theorem checked192_208 (i : Nat) (hl : 192 ≤ i) (hh : i < 208) :
    checkRoot i = true :=
  replay_split checked192_200 checked200_208 i hl hh
private theorem checked208_212 (i : Nat) (hl : 208 ≤ i) (hh : i < 212) :
    checkRoot i = true :=
  checkBlock_sound (start := 208) (count := 4) rfl i hl hh
private theorem checked212_216 (i : Nat) (hl : 212 ≤ i) (hh : i < 216) :
    checkRoot i = true :=
  checkBlock_sound (start := 212) (count := 4) rfl i hl hh
private theorem checked208_216 (i : Nat) (hl : 208 ≤ i) (hh : i < 216) :
    checkRoot i = true :=
  replay_split checked208_212 checked212_216 i hl hh
private theorem checked216_220 (i : Nat) (hl : 216 ≤ i) (hh : i < 220) :
    checkRoot i = true :=
  checkBlock_sound (start := 216) (count := 4) rfl i hl hh
private theorem checked220_224 (i : Nat) (hl : 220 ≤ i) (hh : i < 224) :
    checkRoot i = true :=
  checkBlock_sound (start := 220) (count := 4) rfl i hl hh
private theorem checked216_224 (i : Nat) (hl : 216 ≤ i) (hh : i < 224) :
    checkRoot i = true :=
  replay_split checked216_220 checked220_224 i hl hh
private theorem checked208_224 (i : Nat) (hl : 208 ≤ i) (hh : i < 224) :
    checkRoot i = true :=
  replay_split checked208_216 checked216_224 i hl hh
private theorem checked192_224 (i : Nat) (hl : 192 ≤ i) (hh : i < 224) :
    checkRoot i = true :=
  replay_split checked192_208 checked208_224 i hl hh
private theorem checked224_228 (i : Nat) (hl : 224 ≤ i) (hh : i < 228) :
    checkRoot i = true :=
  checkBlock_sound (start := 224) (count := 4) rfl i hl hh
private theorem checked228_232 (i : Nat) (hl : 228 ≤ i) (hh : i < 232) :
    checkRoot i = true :=
  checkBlock_sound (start := 228) (count := 4) rfl i hl hh
private theorem checked224_232 (i : Nat) (hl : 224 ≤ i) (hh : i < 232) :
    checkRoot i = true :=
  replay_split checked224_228 checked228_232 i hl hh
private theorem checked232_236 (i : Nat) (hl : 232 ≤ i) (hh : i < 236) :
    checkRoot i = true :=
  checkBlock_sound (start := 232) (count := 4) rfl i hl hh
private theorem checked236_240 (i : Nat) (hl : 236 ≤ i) (hh : i < 240) :
    checkRoot i = true :=
  checkBlock_sound (start := 236) (count := 4) rfl i hl hh
private theorem checked232_240 (i : Nat) (hl : 232 ≤ i) (hh : i < 240) :
    checkRoot i = true :=
  replay_split checked232_236 checked236_240 i hl hh
private theorem checked224_240 (i : Nat) (hl : 224 ≤ i) (hh : i < 240) :
    checkRoot i = true :=
  replay_split checked224_232 checked232_240 i hl hh
private theorem checked240_244 (i : Nat) (hl : 240 ≤ i) (hh : i < 244) :
    checkRoot i = true :=
  checkBlock_sound (start := 240) (count := 4) rfl i hl hh
private theorem checked244_248 (i : Nat) (hl : 244 ≤ i) (hh : i < 248) :
    checkRoot i = true :=
  checkBlock_sound (start := 244) (count := 4) rfl i hl hh
private theorem checked240_248 (i : Nat) (hl : 240 ≤ i) (hh : i < 248) :
    checkRoot i = true :=
  replay_split checked240_244 checked244_248 i hl hh
private theorem checked248_252 (i : Nat) (hl : 248 ≤ i) (hh : i < 252) :
    checkRoot i = true :=
  checkBlock_sound (start := 248) (count := 4) rfl i hl hh
private theorem checked252_256 (i : Nat) (hl : 252 ≤ i) (hh : i < 256) :
    checkRoot i = true :=
  checkBlock_sound (start := 252) (count := 4) rfl i hl hh
private theorem checked248_256 (i : Nat) (hl : 248 ≤ i) (hh : i < 256) :
    checkRoot i = true :=
  replay_split checked248_252 checked252_256 i hl hh
private theorem checked240_256 (i : Nat) (hl : 240 ≤ i) (hh : i < 256) :
    checkRoot i = true :=
  replay_split checked240_248 checked248_256 i hl hh
private theorem checked224_256 (i : Nat) (hl : 224 ≤ i) (hh : i < 256) :
    checkRoot i = true :=
  replay_split checked224_240 checked240_256 i hl hh
private theorem checked192_256 (i : Nat) (hl : 192 ≤ i) (hh : i < 256) :
    checkRoot i = true :=
  replay_split checked192_224 checked224_256 i hl hh
private theorem checked128_256 (i : Nat) (hl : 128 ≤ i) (hh : i < 256) :
    checkRoot i = true :=
  replay_split checked128_192 checked192_256 i hl hh

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 128 ≤ i)
    (hh : i < 256) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked128_256 i hl hh)

set_option linter.style.longLine.maxLineLength 330

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots0128
