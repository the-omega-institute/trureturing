/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block0/Roots0128
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block0/Roots0128.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots0128

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 680), (1, leaf 681), (3, leaf 682), (7, leaf 661)],
  branch [(0, leaf 683), (1, leaf 684), (3, leaf 685), (7, leaf 631)],
  branch [(0, leaf 652), (1, leaf 653), (3, leaf 654), (7, leaf 655), (15, leaf 656), (31, leaf 657)],
  branch [(0, leaf 658), (1, leaf 659), (3, leaf 660), (7, leaf 661)],
  branch [(0, leaf 616), (1, leaf 617), (3, leaf 618), (7, leaf 619), (15, leaf 620), (31, leaf 621)],
  branch [(0, leaf 686), (1, leaf 574), (2, leaf 687), (3, leaf 576), (7, leaf 688)],
  branch [(0, leaf 689), (1, leaf 690), (2, leaf 691), (3, leaf 692), (7, leaf 674)],
  branch [(0, leaf 693), (1, leaf 694), (2, leaf 695), (3, leaf 696), (7, leaf 697), (15, leaf 698), (31, leaf 657)],
  branch [(0, leaf 699), (1, leaf 700), (128, branch [(0, leaf 884), (1, leaf 885), (3, leaf 886), (7, leaf 887)]), (129, branch [(0, leaf 888), (1, leaf 889), (3, leaf 890), (7, leaf 891)]), (130, branch [(0, leaf 892), (1, leaf 893), (3,
    leaf 894), (7, leaf 887)]), (131, branch [(0, leaf 895), (1, leaf 896), (3, leaf 897), (7, leaf 898)]), (132, leaf 701), (133, leaf 702), (135, leaf 703), (136, leaf 704), (137, leaf 705), (139, leaf 706), (143, leaf 707), (144, leaf
    708), (145, leaf 709), (147, leaf 710), (159, leaf 711), (160, branch [(0, leaf 884), (1, leaf 899)]), (161, branch [(0, leaf 888), (1, leaf 900)]), (162, branch [(0, leaf 892), (1, leaf 899)]), (163, branch [(0, leaf 895), (1, leaf
    901)]), (191, leaf 712), (192, branch [(0, leaf 884), (1, leaf 885), (3, leaf 902)]), (193, branch [(0, leaf 888), (1, leaf 889), (3, leaf 903)]), (194, branch [(0, leaf 892), (1, leaf 893), (3, leaf 902)]), (195, branch [(0, leaf 895),
    (1, leaf 896), (3, leaf 904)]), (224, branch [(0, leaf 884), (1, leaf 899)]), (225, branch [(0, leaf 888), (1, leaf 900)]), (226, branch [(0, leaf 892), (1, leaf 899)]), (227, branch [(0, leaf 895), (1, leaf 901)]), (255, leaf 713)],
  branch [(0, leaf 714), (1, leaf 715), (3, leaf 716), (7, leaf 717), (15, leaf 718), (31, leaf 719)],
  branch [(0, leaf 720), (1, leaf 721), (3, leaf 722), (7, leaf 723), (15, leaf 724), (31, leaf 725)],
  branch [(0, leaf 726), (1, leaf 727), (3, leaf 728), (7, leaf 729), (15, leaf 730), (31, leaf 731)],
  branch [(0, leaf 732), (1, leaf 733), (3, leaf 734)],
  branch [(0, leaf 726), (1, leaf 727), (3, leaf 728), (7, leaf 729), (15, leaf 730), (31, leaf 735), (63, leaf 736), (127, leaf 737), (255, branch [(0, leaf 905), (1, leaf 906)])],
  branch [(0, leaf 738), (1, leaf 739), (3, leaf 740), (7, leaf 741), (15, leaf 742), (31, leaf 743)],
  branch [(0, leaf 744), (1, leaf 745), (3, leaf 746), (7, leaf 747), (15, leaf 748), (31, leaf 749)],
  branch [(0, leaf 750), (1, leaf 751), (3, leaf 752), (7, leaf 753), (15, leaf 754), (31, leaf 755)],
  branch [(0, leaf 726), (1, leaf 727), (3, leaf 756)],
  branch [(0, leaf 757), (1, leaf 758), (3, leaf 734)],
  branch [(0, leaf 714), (1, leaf 715), (3, leaf 716), (7, leaf 717), (15, leaf 718), (31, leaf 719)],
  branch [(0, leaf 726), (1, leaf 727), (3, leaf 728), (7, leaf 729), (15, leaf 730), (31, leaf 731)],
  branch [(0, leaf 714), (1, leaf 715), (3, leaf 716), (7, leaf 717), (15, leaf 718), (31, leaf 719)],
  branch [(0, leaf 720), (1, leaf 721), (3, leaf 722), (7, leaf 723), (15, leaf 724), (31, leaf 725)],
  branch [(0, leaf 726), (1, leaf 727), (3, leaf 728), (7, leaf 729), (15, leaf 730), (31, leaf 731)],
  branch [(0, leaf 757), (1, leaf 758), (3, leaf 759), (7, leaf 760), (15, leaf 761), (31, leaf 755)],
  branch [(0, leaf 732), (1, leaf 733), (3, leaf 734)],
  branch [(0, leaf 726), (1, leaf 727), (3, leaf 728), (7, leaf 729), (15, leaf 730), (31, leaf 735), (63, leaf 736), (127, leaf 737), (255, branch [(0, leaf 905), (1, leaf 906)])],
  branch [(0, leaf 762), (1, leaf 763), (3, leaf 764), (7, leaf 765), (15, leaf 766), (31, leaf 767)],
  branch [(0, leaf 768), (1, leaf 769), (3, leaf 770)],
  branch [(0, leaf 771), (1, leaf 772), (3, leaf 734)],
  branch [(0, leaf 738), (1, leaf 739), (3, leaf 740), (7, leaf 741), (15, leaf 742), (31, leaf 743)],
  branch [(0, leaf 744), (1, leaf 745), (3, leaf 746), (7, leaf 747), (15, leaf 748), (31, leaf 749)],
  branch [(0, leaf 726), (1, leaf 727), (3, leaf 756)],
  branch [(0, leaf 738), (1, leaf 739), (3, leaf 740), (7, leaf 741), (15, leaf 742), (31, leaf 743)],
  branch [(0, leaf 744), (1, leaf 745), (3, leaf 746), (7, leaf 747), (15, leaf 748), (31, leaf 749)],
  branch [(0, leaf 750), (1, leaf 751), (3, leaf 752), (7, leaf 753), (15, leaf 754), (31, leaf 755)],
  branch [(0, leaf 726), (1, leaf 727), (3, leaf 756)],
  branch [(0, leaf 757), (1, leaf 758), (3, leaf 734)],
  branch [(0, leaf 714), (1, leaf 715), (3, leaf 716), (7, leaf 717), (15, leaf 718), (31, leaf 719)],
  branch [(0, leaf 726), (1, leaf 727), (3, leaf 728), (7, leaf 729), (15, leaf 730), (31, leaf 731)],
  branch [(0, leaf 773), (1, leaf 774), (3, leaf 775)],
  branch [(0, leaf 776), (1, leaf 777), (3, leaf 778), (7, leaf 779), (15, leaf 780), (31, leaf 767)],
  branch [(0, leaf 768), (1, leaf 769), (3, leaf 770)],
  branch [(0, leaf 762), (1, leaf 763), (3, leaf 764), (7, leaf 765), (15, leaf 766), (31, leaf 767)],
  branch [(0, leaf 768), (1, leaf 769), (3, leaf 770)],
  branch [(0, leaf 771), (1, leaf 772), (3, leaf 734)],
  branch [(0, leaf 738), (1, leaf 739), (3, leaf 740), (7, leaf 741), (15, leaf 742), (31, leaf 743)],
  branch [(0, leaf 744), (1, leaf 745), (3, leaf 746), (7, leaf 747), (15, leaf 748), (31, leaf 749)],
  branch [(0, leaf 726), (1, leaf 727), (3, leaf 756)],
  branch [(0, leaf 781), (1, leaf 782), (3, leaf 783)],
  branch [(0, leaf 773), (1, leaf 774), (3, leaf 775)],
  branch [(0, leaf 784), (1, leaf 785), (2, leaf 580), (3, leaf 786), (7, leaf 787), (15, leaf 788), (31, leaf 767)],
  branch [(0, leaf 768), (1, leaf 769), (3, leaf 770)],
  branch [(0, leaf 789), (128, branch [(0, leaf 907), (1, leaf 908), (3, leaf 909)]), (129, branch [(0, leaf 910), (1, leaf 911), (3, leaf 912)]), (130, leaf 790), (131, leaf 791), (132, leaf 792), (133, leaf 793), (135, leaf 794), (136,
    leaf 795), (137, leaf 796), (143, leaf 797), (144, leaf 798), (145, leaf 799), (159, leaf 800), (160, branch [(0, leaf 907), (1, leaf 913)]), (161, branch [(0, leaf 910), (1, leaf 914)]), (191, leaf 801), (192, branch [(0, leaf 907),
    (1, leaf 908), (3, leaf 909)]), (193, branch [(0, leaf 910), (1, leaf 911), (3, leaf 912)]), (224, branch [(0, leaf 907), (1, leaf 913)]), (225, branch [(0, leaf 910), (1, leaf 914)]), (255, leaf 802)],
  branch [(0, leaf 803), (1, leaf 804), (3, leaf 805), (7, leaf 806), (15, leaf 807), (31, leaf 808), (63, leaf 809), (127, leaf 810), (255, branch [(0, leaf 915), (1, leaf 916)])],
  branch [(0, leaf 811), (1, leaf 812), (3, leaf 813), (7, leaf 814), (15, leaf 815), (31, leaf 816), (63, leaf 817), (127, leaf 818), (255, branch [(0, leaf 917), (1, leaf 918), (3, leaf 919)])],
  branch [(0, leaf 819), (1, leaf 820), (3, leaf 821), (7, leaf 822), (15, leaf 823), (31, leaf 824), (63, leaf 825), (127, leaf 826), (255, branch [(0, leaf 920), (1, leaf 921)])],
  branch [(0, leaf 827), (1, leaf 828), (3, leaf 829), (7, leaf 830), (15, leaf 831), (31, leaf 832), (63, leaf 833), (127, leaf 810), (255, branch [(0, leaf 922), (1, leaf 916)])],
  branch [(0, leaf 834), (1, leaf 835), (3, leaf 836), (7, leaf 837), (15, leaf 838), (31, leaf 839), (63, leaf 840), (127, leaf 841), (255, branch [(0, leaf 923), (1, leaf 924)])],
  branch [(0, leaf 841), (128, leaf 842), (129, leaf 843), (131, leaf 844), (135, leaf 845), (143, leaf 846), (159, leaf 847), (191, leaf 848), (255, branch [(0, leaf 925), (1, leaf 926)])],
  branch [(0, leaf 849), (1, leaf 850), (3, leaf 851), (7, leaf 852), (15, leaf 853), (31, leaf 854), (63, leaf 855), (127, leaf 856), (255, branch [(0, leaf 927), (1, leaf 928)])],
  branch [(0, leaf 857), (1, leaf 858), (3, leaf 859), (7, leaf 860), (15, leaf 861), (31, leaf 862), (63, leaf 863), (127, leaf 826), (255, branch [(0, leaf 929), (1, leaf 921)])],
  branch [(0, leaf 826), (128, leaf 834), (129, leaf 835), (131, leaf 836), (135, leaf 837), (143, leaf 838), (159, leaf 839), (191, leaf 840), (255, branch [(0, leaf 923), (1, leaf 924)])],
  branch [(0, leaf 864), (1, leaf 865), (2, leaf 687), (3, leaf 866), (5, leaf 867), (7, leaf 868), (15, leaf 869), (31, leaf 870), (63, leaf 871), (127, leaf 872), (255, branch [(0, leaf 930), (1, leaf 931)])],
  branch [(0, leaf 873), (1, leaf 874), (2, leaf 875), (3, leaf 876), (5, leaf 877), (7, leaf 878), (15, leaf 879), (31, leaf 880), (63, leaf 881), (127, leaf 826), (255, branch [(0, leaf 932), (1, leaf 921)])],
  branch [(0, leaf 882), (1, leaf 883), (3, leaf 884), (128, branch [(0, leaf 933), (1, leaf 934), (3, leaf 935), (7, leaf 936), (15, leaf 937), (31, leaf 938), (63, leaf 939), (127, leaf 940), (255, leaf 941), (511, branch [(0, leaf 270),
    (1, leaf 271)])]), (129, branch [(0, leaf 942), (1, leaf 943), (3, leaf 944)]), (130, branch [(0, leaf 945), (1, leaf 946)]), (131, branch [(0, leaf 947), (1, leaf 948)]), (132, branch [(0, leaf 933), (1, leaf 949)]), (133, branch [(0,
    leaf 950), (1, leaf 951)]), (134, branch [(0, leaf 945), (1, leaf 946)]), (135, branch [(0, leaf 952), (1, leaf 953)]), (136, branch [(0, leaf 933), (1, leaf 954)]), (137, branch [(0, leaf 942), (1, leaf 955)]), (138, branch [(0, leaf
    945), (1, leaf 946)]), (139, branch [(0, leaf 947), (1, leaf 948)]), (140, branch [(0, leaf 933), (1, leaf 949)]), (141, branch [(0, leaf 950), (1, leaf 951)]), (142, branch [(0, leaf 945), (1, leaf 946)]), (143, branch [(0, leaf 956),
    (1, leaf 957)]), (144, branch [(0, leaf 933), (1, leaf 958)]), (145, branch [(0, leaf 942), (1, leaf 959)]), (146, branch [(0, leaf 945), (1, leaf 946)]), (147, branch [(0, leaf 947), (1, leaf 948)]), (148, branch [(0, leaf 933), (1,
    leaf 949)]), (149, branch [(0, leaf 950), (1, leaf 951)]), (150, branch [(0, leaf 945), (1, leaf 946)]), (151, branch [(0, leaf 952), (1, leaf 953)]), (152, branch [(0, leaf 933), (1, leaf 954)]), (153, branch [(0, leaf 942), (1, leaf
    955)]), (154, branch [(0, leaf 945), (1, leaf 946)]), (155, branch [(0, leaf 947), (1, leaf 948)]), (156, branch [(0, leaf 933), (1, leaf 949)]), (157, branch [(0, leaf 950), (1, leaf 951)]), (158, branch [(0, leaf 945), (1, leaf
    946)]), (159, branch [(0, leaf 960), (1, leaf 957)]), (160, branch [(0, leaf 933), (1, leaf 934), (3, leaf 961)]), (161, branch [(0, leaf 942), (1, leaf 943), (3, leaf 944)]), (162, branch [(0, leaf 945), (1, leaf 946)]), (163, branch
    [(0, leaf 947), (1, leaf 948)]), (164, branch [(0, leaf 933), (1, leaf 949)]), (165, branch [(0, leaf 950), (1, leaf 951)]), (166, branch [(0, leaf 945), (1, leaf 946)]), (167, branch [(0, leaf 952), (1, leaf 953)]), (168, branch [(0,
    leaf 933), (1, leaf 954)]), (169, branch [(0, leaf 942), (1, leaf 955)]), (170, branch [(0, leaf 945), (1, leaf 946)]), (171, branch [(0, leaf 947), (1, leaf 948)]), (172, branch [(0, leaf 933), (1, leaf 949)]), (173, branch [(0, leaf
    950), (1, leaf 951)]), (174, branch [(0, leaf 945), (1, leaf 946)]), (175, branch [(0, leaf 956), (1, leaf 957)]), (176, branch [(0, leaf 933), (1, leaf 958)]), (177, branch [(0, leaf 942), (1, leaf 959)]), (178, branch [(0, leaf 945),
    (1, leaf 946)]), (179, branch [(0, leaf 947), (1, leaf 948)]), (180, branch [(0, leaf 933), (1, leaf 949)]), (181, branch [(0, leaf 950), (1, leaf 951)]), (182, branch [(0, leaf 945), (1, leaf 946)]), (183, branch [(0, leaf 952), (1,
    leaf 953)]), (184, branch [(0, leaf 933), (1, leaf 954)]), (185, branch [(0, leaf 942), (1, leaf 955)]), (186, branch [(0, leaf 945), (1, leaf 946)]), (187, branch [(0, leaf 947), (1, leaf 948)]), (188, branch [(0, leaf 933), (1, leaf
    949)]), (189, branch [(0, leaf 950), (1, leaf 951)]), (190, branch [(0, leaf 945), (1, leaf 946)]), (191, branch [(0, leaf 962), (1, leaf 957)]), (192, branch [(0, leaf 933), (1, leaf 934), (3, leaf 963)]), (193, branch [(0, leaf 942),
    (1, leaf 943), (3, leaf 944)]), (194, branch [(0, leaf 945), (1, leaf 946)]), (195, branch [(0, leaf 947), (1, leaf 948)]), (196, branch [(0, leaf 933), (1, leaf 949)]), (197, branch [(0, leaf 950), (1, leaf 951)]), (198, branch [(0,
    leaf 945), (1, leaf 946)]), (199, branch [(0, leaf 952), (1, leaf 953)]), (200, branch [(0, leaf 933), (1, leaf 954)]), (201, branch [(0, leaf 942), (1, leaf 955)]), (202, branch [(0, leaf 945), (1, leaf 946)]), (203, branch [(0, leaf
    947), (1, leaf 948)]), (204, branch [(0, leaf 933), (1, leaf 949)]), (205, branch [(0, leaf 950), (1, leaf 951)]), (206, branch [(0, leaf 945), (1, leaf 946)]), (207, branch [(0, leaf 956), (1, leaf 957)]), (208, branch [(0, leaf 933),
    (1, leaf 958)]), (209, branch [(0, leaf 942), (1, leaf 959)]), (210, branch [(0, leaf 945), (1, leaf 946)]), (211, branch [(0, leaf 947), (1, leaf 948)]), (212, branch [(0, leaf 933), (1, leaf 949)]), (213, branch [(0, leaf 950), (1,
    leaf 951)]), (214, branch [(0, leaf 945), (1, leaf 946)]), (215, branch [(0, leaf 952), (1, leaf 953)]), (216, branch [(0, leaf 933), (1, leaf 954)]), (217, branch [(0, leaf 942), (1, leaf 955)]), (218, branch [(0, leaf 945), (1, leaf
    946)]), (219, branch [(0, leaf 947), (1, leaf 948)]), (220, branch [(0, leaf 933), (1, leaf 949)]), (221, branch [(0, leaf 950), (1, leaf 951)]), (222, branch [(0, leaf 945), (1, leaf 946)]), (223, branch [(0, leaf 960), (1, leaf
    957)]), (224, branch [(0, leaf 933), (1, leaf 934), (3, leaf 961)]), (225, branch [(0, leaf 942), (1, leaf 943), (3, leaf 944)]), (226, branch [(0, leaf 945), (1, leaf 946)]), (227, branch [(0, leaf 947), (1, leaf 948)]), (228, branch
    [(0, leaf 933), (1, leaf 949)]), (229, branch [(0, leaf 950), (1, leaf 951)]), (230, branch [(0, leaf 945), (1, leaf 946)]), (231, branch [(0, leaf 952), (1, leaf 953)]), (232, branch [(0, leaf 933), (1, leaf 954)]), (233, branch [(0,
    leaf 942), (1, leaf 955)]), (234, branch [(0, leaf 945), (1, leaf 946)]), (235, branch [(0, leaf 947), (1, leaf 948)]), (236, branch [(0, leaf 933), (1, leaf 949)]), (237, branch [(0, leaf 950), (1, leaf 951)]), (238, branch [(0, leaf
    945), (1, leaf 946)]), (239, branch [(0, leaf 956), (1, leaf 957)]), (240, branch [(0, leaf 933), (1, leaf 958)]), (241, branch [(0, leaf 942), (1, leaf 959)]), (242, branch [(0, leaf 945), (1, leaf 946)]), (243, branch [(0, leaf 947),
    (1, leaf 948)]), (244, branch [(0, leaf 933), (1, leaf 949)]), (245, branch [(0, leaf 950), (1, leaf 951)]), (246, branch [(0, leaf 945), (1, leaf 946)]), (247, branch [(0, leaf 952), (1, leaf 953)]), (248, branch [(0, leaf 933), (1,
    leaf 954)]), (249, branch [(0, leaf 942), (1, leaf 955)]), (250, branch [(0, leaf 945), (1, leaf 946)]), (251, branch [(0, leaf 947), (1, leaf 948)]), (252, branch [(0, leaf 933), (1, leaf 949)]), (253, branch [(0, leaf 950), (1, leaf
    951)]), (254, branch [(0, leaf 945), (1, leaf 946)]), (255, branch [(0, leaf 964), (128, leaf 965), (384, branch [(0, leaf 272), (1, leaf 273)]), (385, leaf 957), (386, leaf 966), (388, leaf 967), (392, leaf 968), (400, leaf 969), (416,
    leaf 970), (448, leaf 971)])],
  branch [(0, leaf 885), (1, leaf 886), (3, leaf 887), (7, leaf 888), (15, leaf 889), (31, leaf 890)],
  branch [(0, leaf 891), (1, leaf 892), (3, leaf 893), (7, leaf 894), (15, leaf 895), (31, leaf 896)],
  branch [(0, leaf 897), (1, leaf 898), (3, leaf 899)],
  branch [(0, leaf 900), (1, leaf 901), (3, leaf 902), (7, leaf 903), (15, leaf 904), (31, leaf 905)],
  branch [(0, leaf 906), (1, leaf 907), (3, leaf 908)],
  branch [(0, leaf 771), (1, leaf 909), (3, leaf 899)],
  branch [(0, leaf 910), (1, leaf 911), (3, leaf 912), (7, leaf 913), (15, leaf 914), (31, leaf 915)],
  branch [(0, leaf 916), (1, leaf 917), (3, leaf 918), (7, leaf 919), (15, leaf 920), (31, leaf 921)],
  branch [(0, leaf 922), (1, leaf 923), (3, leaf 924), (7, leaf 925), (15, leaf 926), (31, leaf 896)],
  branch [(0, leaf 927), (1, leaf 928), (3, leaf 929)],
  branch [(0, leaf 891), (1, leaf 892), (3, leaf 899)],
  branch [(0, leaf 910), (1, leaf 911), (3, leaf 912), (7, leaf 913), (15, leaf 914), (31, leaf 915)],
  branch [(0, leaf 916), (1, leaf 917), (3, leaf 918), (7, leaf 919), (15, leaf 920), (31, leaf 921)],
  branch [(0, leaf 927), (1, leaf 928), (3, leaf 929)],
  branch [(0, leaf 930), (1, leaf 931), (3, leaf 932), (7, leaf 933), (15, leaf 934), (31, leaf 935)],
  branch [(0, leaf 885), (1, leaf 886), (3, leaf 887), (7, leaf 888), (15, leaf 889), (31, leaf 890)],
  branch [(0, leaf 927), (1, leaf 928), (3, leaf 936), (7, leaf 937), (15, leaf 938), (31, leaf 939)],
  branch [(0, leaf 891), (1, leaf 892), (3, leaf 893), (7, leaf 894), (15, leaf 895), (31, leaf 896)],
  branch [(0, leaf 897), (1, leaf 898), (3, leaf 899)],
  branch [(0, leaf 940), (1, leaf 941), (3, leaf 942)],
  branch [(0, leaf 943), (1, leaf 944), (3, leaf 945), (7, leaf 946), (15, leaf 947), (31, leaf 905)],
  branch [(0, leaf 906), (1, leaf 907), (3, leaf 908)],
  branch [(0, leaf 771), (1, leaf 909), (3, leaf 899)],
  branch [(0, leaf 900), (1, leaf 901), (3, leaf 902), (7, leaf 903), (15, leaf 904), (31, leaf 905)],
  branch [(0, leaf 906), (1, leaf 907), (3, leaf 908)],
  branch [(0, leaf 771), (1, leaf 909), (3, leaf 899)],
  branch [(0, leaf 910), (1, leaf 911), (3, leaf 912), (7, leaf 913), (15, leaf 914), (31, leaf 915)],
  branch [(0, leaf 916), (1, leaf 917), (3, leaf 918), (7, leaf 919), (15, leaf 920), (31, leaf 921)],
  branch [(0, leaf 922), (1, leaf 923), (3, leaf 924), (7, leaf 925), (15, leaf 926), (31, leaf 896)],
  branch [(0, leaf 927), (1, leaf 928), (3, leaf 929)],
  branch [(0, leaf 891), (1, leaf 892), (3, leaf 899)],
  branch [(0, leaf 781), (1, leaf 782), (3, leaf 948)],
  branch [(0, leaf 940), (1, leaf 941), (3, leaf 942)],
  branch [(0, leaf 949), (1, leaf 950), (2, leaf 951), (3, leaf 952), (7, leaf 953), (15, leaf 954), (31, leaf 905)],
  branch [(0, leaf 906), (1, leaf 907), (3, leaf 908)],
  branch [(0, leaf 771), (1, leaf 909), (3, leaf 899)],
  branch [(0, leaf 955), (128, branch [(0, leaf 907), (1, leaf 972), (3, leaf 973)]), (129, branch [(0, leaf 974), (1, leaf 975), (3, leaf 976)]), (130, leaf 956), (131, leaf 957), (132, leaf 958), (133, leaf 959), (135, leaf 960), (136,
    leaf 961), (137, leaf 962), (143, leaf 963), (144, leaf 964), (145, leaf 965), (160, branch [(0, leaf 907), (1, leaf 977)]), (161, branch [(0, leaf 974), (1, leaf 978)]), (192, branch [(0, leaf 907), (1, leaf 972), (3, leaf 973)]),
    (193, branch [(0, leaf 974), (1, leaf 975), (3, leaf 976)]), (224, branch [(0, leaf 907), (1, leaf 977)]), (225, branch [(0, leaf 974), (1, leaf 978)])],
  branch [(0, leaf 966), (1, leaf 967), (3, leaf 968), (7, leaf 969), (15, leaf 970), (31, leaf 971)],
  branch [(0, leaf 972), (1, leaf 973), (3, leaf 974), (7, leaf 975), (15, leaf 976), (31, leaf 977)],
  branch [(0, leaf 978), (1, leaf 979), (3, leaf 980)],
  branch [(0, leaf 981), (1, leaf 982), (3, leaf 983)],
  branch [(0, leaf 978), (1, leaf 979), (3, leaf 984), (7, leaf 985), (15, leaf 986), (31, leaf 987)],
  branch [(0, leaf 988), (1, leaf 989), (3, leaf 990)],
  branch [(0, leaf 991), (1, leaf 992), (3, leaf 993), (7, leaf 994), (15, leaf 995), (31, leaf 996)],
  branch [(0, leaf 997), (1, leaf 998), (3, leaf 999)],
  branch [(0, leaf 1000), (1, leaf 1001), (3, leaf 983)],
  branch [(0, leaf 966), (1, leaf 967), (3, leaf 968), (7, leaf 969), (15, leaf 970), (31, leaf 971)],
  branch [(0, leaf 978), (1, leaf 979), (3, leaf 980)],
  branch [(0, leaf 966), (1, leaf 967), (3, leaf 968), (7, leaf 969), (15, leaf 970), (31, leaf 971)],
  branch [(0, leaf 972), (1, leaf 973), (3, leaf 974), (7, leaf 975), (15, leaf 976), (31, leaf 977)],
  branch [(0, leaf 978), (1, leaf 979), (3, leaf 980)],
  branch [(0, leaf 981), (1, leaf 982), (3, leaf 983)],
  branch [(0, leaf 978), (1, leaf 979), (3, leaf 984), (7, leaf 985), (15, leaf 986), (31, leaf 987)],
  branch [(0, leaf 988), (1, leaf 989), (3, leaf 990)],
  branch [(0, leaf 1002), (1, leaf 1003), (3, leaf 1004)],
  branch [(0, leaf 776), (1, leaf 777), (3, leaf 778), (7, leaf 779), (15, leaf 780), (31, leaf 996)],
  branch [(0, leaf 997), (1, leaf 998), (3, leaf 999)],
  branch [(0, leaf 991), (1, leaf 992), (3, leaf 993), (7, leaf 994), (15, leaf 995), (31, leaf 996)],
  branch [(0, leaf 997), (1, leaf 998), (3, leaf 999)],
  branch [(0, leaf 1000), (1, leaf 1001), (3, leaf 983)],
  branch [(0, leaf 966), (1, leaf 967), (3, leaf 968), (7, leaf 969), (15, leaf 970), (31, leaf 971)],
  branch [(0, leaf 978), (1, leaf 979), (3, leaf 980)]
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

theorem covered (i : Nat) (hl : 128 ≤ i)
    (hh : i < 256) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns_checked (YoshidaTen.catalog_bound i) (checked128_256 i hl hh)

set_option linter.style.longLine.maxLineLength 330

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots0128
