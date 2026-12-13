/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block0/Roots0256
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block0/Roots0256.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Data

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots0256

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 957), (1, leaf 958), (3, leaf 959)],
  branch [(0, leaf 953), (1, leaf 954), (3, leaf 955)],
  branch [(0, leaf 960), (1, leaf 961), (2, leaf 962), (3, leaf 963), (7, leaf 964), (15, leaf 965), (31, leaf 947)],
  branch [(0, leaf 948), (1, leaf 949), (3, leaf 950)],
  branch [(0, leaf 966), (128, branch [(0, leaf 939), (1, leaf 940), (3, leaf 941)]), (129, branch [(0, leaf 942), (1, leaf 943), (3, leaf 944)]), (130, leaf 967), (131, leaf 968), (132, leaf 969), (133, leaf 970), (135, leaf 971), (136, leaf 972), (137, leaf 973), (143, leaf 974), (144, leaf 975), (145, leaf 976), (159, leaf
    977), (160, branch [(0, leaf 939), (1, leaf 945)]), (161, branch [(0, leaf 942), (1, leaf 946)]), (191, leaf 978), (192, branch [(0, leaf 939), (1, leaf 940), (3, leaf 941)]), (193, branch [(0, leaf 942), (1, leaf 943), (3, leaf 944)]), (224, branch [(0, leaf 939), (1, leaf 945)]), (225, branch [(0, leaf 942), (1, leaf
    946)]), (255, leaf 979)],
  branch [(0, leaf 620), (1, leaf 621), (3, leaf 622), (7, leaf 980), (15, leaf 624), (31, leaf 625)],
  branch [(0, leaf 626), (1, leaf 627), (3, leaf 628), (7, leaf 629)],
  branch [(0, leaf 630), (1, leaf 631), (3, leaf 632), (7, leaf 633)],
  branch [(0, leaf 584), (1, leaf 585), (3, leaf 586), (7, leaf 587), (15, leaf 588), (31, leaf 589)],
  branch [(0, leaf 634), (1, leaf 635), (3, leaf 636), (7, leaf 637), (15, leaf 638), (31, leaf 639)],
  branch [(0, leaf 600), (1, leaf 601), (3, leaf 602), (7, leaf 603), (15, leaf 604), (31, leaf 605), (63, leaf 606), (127, leaf 607), (255, branch [(0, leaf 845), (1, leaf 947)])],
  branch [(0, leaf 614), (1, leaf 615), (3, leaf 616), (7, leaf 617), (15, leaf 618), (31, leaf 619)],
  branch [(0, leaf 640), (1, leaf 641), (3, leaf 642), (7, leaf 643)],
  branch [(0, leaf 644), (1, leaf 645), (3, leaf 646), (7, leaf 647), (15, leaf 648), (31, leaf 625)],
  branch [(0, leaf 626), (1, leaf 627), (3, leaf 628), (7, leaf 629)],
  branch [(0, leaf 620), (1, leaf 621), (3, leaf 622), (7, leaf 980), (15, leaf 624), (31, leaf 625)],
  branch [(0, leaf 626), (1, leaf 627), (3, leaf 628), (7, leaf 629)],
  branch [(0, leaf 630), (1, leaf 631), (3, leaf 632), (7, leaf 633)],
  branch [(0, leaf 584), (1, leaf 585), (3, leaf 586), (7, leaf 587), (15, leaf 588), (31, leaf 589)],
  branch [(0, leaf 634), (1, leaf 635), (3, leaf 636), (7, leaf 637), (15, leaf 638), (31, leaf 639)],
  branch [(0, leaf 552), (1, leaf 553), (3, leaf 554), (7, leaf 555)],
  branch [(0, leaf 640), (1, leaf 641), (3, leaf 642), (7, leaf 643)],
  branch [(0, leaf 649), (1, leaf 981), (2, leaf 982), (3, leaf 983), (7, leaf 984), (15, leaf 985), (31, leaf 625)],
  branch [(0, leaf 626), (1, leaf 627), (3, leaf 628), (7, leaf 629)],
  branch [(0, leaf 655), (128, branch [(0, leaf 825), (1, leaf 849), (3, leaf 850), (7, leaf 851)]), (129, branch [(0, leaf 852), (1, leaf 853), (3, leaf 948)]), (130, branch [(0, leaf 825), (1, leaf 949)]), (131, branch [(0, leaf 856), (1, leaf 950)]), (132, leaf 656), (133, leaf 657), (135, leaf 658), (136, leaf 659), (137,
    leaf 660), (139, leaf 661), (143, leaf 662), (144, leaf 663), (145, leaf 664), (147, leaf 665), (160, branch [(0, leaf 825), (1, leaf 860)]), (161, branch [(0, leaf 852), (1, leaf 861)]), (162, branch [(0, leaf 825), (1, leaf 949)]), (163, branch [(0, leaf 856), (1, leaf 950)]), (192, branch [(0, leaf 825), (1, leaf 849),
    (3, leaf 863)]), (193, branch [(0, leaf 852), (1, leaf 853), (3, leaf 948)]), (194, branch [(0, leaf 825), (1, leaf 949)]), (195, branch [(0, leaf 856), (1, leaf 950)]), (224, branch [(0, leaf 825), (1, leaf 860)]), (225, branch [(0, leaf 852), (1, leaf 861)]), (226, branch [(0, leaf 825), (1, leaf 949)]), (227, branch [(0,
    leaf 856), (1, leaf 950)])],
  branch [(0, leaf 986), (1, leaf 987), (3, leaf 988), (7, leaf 989), (15, leaf 990), (31, leaf 991)],
  branch [(0, leaf 992), (1, leaf 993), (3, leaf 994)],
  branch [(0, leaf 995), (1, leaf 996), (3, leaf 997), (7, leaf 998), (15, leaf 999), (31, leaf 1000)],
  branch [(0, leaf 1001), (1, leaf 1002), (3, leaf 1003), (7, leaf 1004), (15, leaf 1005), (31, leaf 1006)],
  branch [(0, leaf 1007), (1, leaf 1008), (3, leaf 1009)],
  branch [(0, leaf 1010), (1, leaf 1011), (3, leaf 1012)],
  branch [(0, leaf 1013), (1, leaf 1014), (3, leaf 1015)],
  branch [(0, leaf 1016), (1, leaf 1017), (3, leaf 1018), (7, leaf 1019), (15, leaf 1020), (31, leaf 991)],
  branch [(0, leaf 992), (1, leaf 993), (3, leaf 994)],
  branch [(0, leaf 951), (1, leaf 1021), (3, leaf 1012)],
  branch [(0, leaf 986), (1, leaf 987), (3, leaf 988), (7, leaf 989), (15, leaf 990), (31, leaf 991)],
  branch [(0, leaf 992), (1, leaf 993), (3, leaf 994)],
  branch [(0, leaf 995), (1, leaf 996), (3, leaf 997), (7, leaf 998), (15, leaf 999), (31, leaf 1000)],
  branch [(0, leaf 1001), (1, leaf 1002), (3, leaf 1003), (7, leaf 1004), (15, leaf 1005), (31, leaf 1006)],
  branch [(0, leaf 1007), (1, leaf 1008), (3, leaf 1009)],
  branch [(0, leaf 1010), (1, leaf 1011), (3, leaf 1012)],
  branch [(0, leaf 957), (1, leaf 958), (3, leaf 1022)],
  branch [(0, leaf 1013), (1, leaf 1014), (3, leaf 1015)],
  branch [(0, leaf 1023), (1, leaf 1024), (2, leaf 1025), (3, leaf 1026), (7, leaf 1027), (15, leaf 1028), (31, leaf 991)],
  branch [(0, leaf 992), (1, leaf 993), (3, leaf 994)],
  branch [(0, leaf 951), (1, leaf 1021), (3, leaf 1012)],
  branch [(0, leaf 1029), (128, branch [(0, leaf 939), (1, leaf 951), (3, leaf 952)]), (129, branch [(0, leaf 953), (1, leaf 954), (3, leaf 955)]), (130, leaf 1030), (131, leaf 1031), (132, leaf 1032), (133, leaf 1033), (136, leaf 1034), (137, leaf 1035), (144, leaf 1036), (145, leaf 1037), (160, branch [(0, leaf 939), (1, leaf
    956)]), (161, branch [(0, leaf 953), (1, leaf 956)]), (192, branch [(0, leaf 939), (1, leaf 951), (3, leaf 952)]), (193, branch [(0, leaf 953), (1, leaf 954), (3, leaf 955)]), (224, branch [(0, leaf 939), (1, leaf 956)]), (225, branch [(0, leaf 953), (1, leaf 956)])],
  branch [(0, leaf 1038), (1, leaf 1039), (3, leaf 1040)],
  branch [(0, leaf 1041), (1, leaf 1042), (3, leaf 1043)],
  branch [(0, leaf 1044), (1, leaf 1045), (3, leaf 1046)],
  branch [(0, leaf 1047), (1, leaf 1048), (3, leaf 1049)],
  branch [(0, leaf 1038), (1, leaf 1039), (3, leaf 1040)],
  branch [(0, leaf 1038), (1, leaf 1039), (3, leaf 1040)],
  branch [(0, leaf 1041), (1, leaf 1042), (3, leaf 1043)],
  branch [(0, leaf 1044), (1, leaf 1045), (3, leaf 1046)],
  branch [(0, leaf 1050), (1, leaf 1051), (3, leaf 1052)],
  branch [(0, leaf 1047), (1, leaf 1048), (3, leaf 1049)],
  branch [(0, leaf 1038), (1, leaf 1039), (3, leaf 1040)],
  branch [(0, leaf 1053), (128, branch [(0, leaf 957), (1, leaf 958), (3, leaf 959)]), (129, branch [(0, leaf 960), (1, leaf 961), (3, leaf 962)]), (130, leaf 1054), (131, leaf 1055), (132, leaf 1056), (133, leaf 1057), (136, leaf 1058), (137, leaf 1059), (144, leaf 975), (145, leaf 1060), (160, branch [(0, leaf 957), (1, leaf
    945)]), (161, branch [(0, leaf 960), (1, leaf 963)]), (192, branch [(0, leaf 957), (1, leaf 958), (3, leaf 959)]), (193, branch [(0, leaf 960), (1, leaf 961), (3, leaf 962)]), (224, branch [(0, leaf 957), (1, leaf 945)]), (225, branch [(0, leaf 960), (1, leaf 963)])],
  branch [(0, leaf 862), (1, leaf 863), (3, leaf 864), (7, leaf 865), (15, leaf 866), (31, leaf 867)],
  branch [(0, leaf 868), (1, leaf 869), (3, leaf 870), (7, leaf 871), (15, leaf 872), (31, leaf 873)],
  branch [(0, leaf 879), (1, leaf 880), (3, leaf 881)],
  branch [(0, leaf 892), (1, leaf 893), (3, leaf 894)],
  branch [(0, leaf 895), (1, leaf 896), (3, leaf 897), (7, leaf 898), (15, leaf 899), (31, leaf 856)],
  branch [(0, leaf 857), (1, leaf 858), (3, leaf 859)],
  branch [(0, leaf 862), (1, leaf 863), (3, leaf 864), (7, leaf 865), (15, leaf 866), (31, leaf 867)],
  branch [(0, leaf 868), (1, leaf 869), (3, leaf 870), (7, leaf 871), (15, leaf 872), (31, leaf 873)],
  branch [(0, leaf 879), (1, leaf 880), (3, leaf 881)],
  branch [(0, leaf 739), (1, leaf 740), (3, leaf 741)],
  branch [(0, leaf 892), (1, leaf 893), (3, leaf 894)],
  branch [(0, leaf 900), (1, leaf 1061), (2, leaf 1062), (3, leaf 1063), (7, leaf 1064), (15, leaf 1065), (31, leaf 856)],
  branch [(0, leaf 857), (1, leaf 858), (3, leaf 859)],
  branch [(0, leaf 906), (128, branch [(0, leaf 869), (1, leaf 932), (3, leaf 933)]), (129, branch [(0, leaf 934), (1, leaf 935), (3, leaf 936)]), (130, leaf 907), (131, leaf 908), (132, leaf 909), (133, leaf 910), (135, leaf 911), (136, leaf 912), (137, leaf 1066), (144, leaf 915), (145, leaf 1067), (160, branch [(0, leaf 869),
    (1, leaf 937)]), (161, branch [(0, leaf 934), (1, leaf 964)]), (192, branch [(0, leaf 869), (1, leaf 932), (3, leaf 933)]), (193, branch [(0, leaf 934), (1, leaf 935), (3, leaf 936)]), (224, branch [(0, leaf 869), (1, leaf 937)]), (225, branch [(0, leaf 934), (1, leaf 964)])],
  branch [(0, leaf 1068), (1, leaf 1069), (3, leaf 1070)],
  branch [(0, leaf 1071), (1, leaf 1072), (3, leaf 1073)],
  branch [(0, leaf 1041), (1, leaf 1074), (3, leaf 1075)],
  branch [(0, leaf 1050), (1, leaf 1051), (3, leaf 1076)],
  branch [(0, leaf 1068), (1, leaf 1069), (3, leaf 1070)],
  branch [(0, leaf 1071), (1, leaf 1072), (3, leaf 1073)],
  branch [(0, leaf 1041), (1, leaf 1074), (3, leaf 1075)],
  branch [(0, leaf 1077), (128, branch [(0, leaf 957), (1, leaf 965), (3, leaf 966)]), (129, branch [(0, leaf 967), (1, leaf 968), (3, leaf 969)]), (130, leaf 1078), (131, leaf 1079), (132, leaf 1080), (133, leaf 1081), (136, leaf 1082), (137, leaf 1083), (144, leaf 1084), (145, leaf 1037), (160, branch [(0, leaf 957), (1, leaf
    956)]), (161, branch [(0, leaf 967), (1, leaf 956)]), (192, branch [(0, leaf 957), (1, leaf 965), (3, leaf 966)]), (193, branch [(0, leaf 967), (1, leaf 968), (3, leaf 969)]), (224, branch [(0, leaf 957), (1, leaf 956)]), (225, branch [(0, leaf 967), (1, leaf 956)])],
  branch [(0, leaf 1016), (1, leaf 1017), (3, leaf 1018), (7, leaf 1019), (15, leaf 1085), (31, leaf 991)],
  branch [(0, leaf 992), (1, leaf 993), (3, leaf 994)],
  branch [(0, leaf 957), (1, leaf 958), (3, leaf 1022)],
  branch [(0, leaf 1086), (1, leaf 1087), (3, leaf 1088), (7, leaf 1089), (15, leaf 1090), (47, leaf 1091), (64, leaf 1092), (111, leaf 1093), (239, branch [(0, leaf 970), (1, leaf 971)]), (255, leaf 991)],
  branch [(0, leaf 992), (1, leaf 993), (3, leaf 994)],
  branch [(0, leaf 1029), (128, branch [(0, leaf 939), (1, leaf 951), (3, leaf 952)]), (129, branch [(0, leaf 953), (1, leaf 954), (3, leaf 972)]), (130, leaf 1030), (131, leaf 1094), (132, leaf 1032), (133, leaf 1095), (136, leaf 1034), (137, leaf 1066), (144, leaf 1036), (145, leaf 1037), (160, branch [(0, leaf 939), (1, leaf
    956)]), (161, branch [(0, leaf 953), (1, leaf 956)]), (192, branch [(0, leaf 939), (1, leaf 951), (3, leaf 952)]), (193, branch [(0, leaf 953), (1, leaf 954), (3, leaf 972)]), (224, branch [(0, leaf 939), (1, leaf 956)]), (225, branch [(0, leaf 953), (1, leaf 956)])],
  branch [(0, leaf 1050), (1, leaf 1051), (3, leaf 1076)],
  branch [(0, leaf 1096), (1, leaf 1097), (3, leaf 1098), (64, branch [(0, leaf 973), (1, leaf 974), (3, leaf 975)]), (65, branch [(0, leaf 973), (1, leaf 974), (3, leaf 976)]), (66, leaf 1099), (68, leaf 1100), (72, leaf 1101), (80, leaf 1102), (96, branch [(0, leaf 973), (1, leaf 956)]), (97, branch [(0, leaf 973), (1, leaf
    956)]), (128, branch [(0, leaf 977), (1, leaf 978), (3, leaf 979)]), (129, branch [(0, leaf 977), (1, leaf 978), (3, leaf 976)]), (130, leaf 1103), (132, leaf 1104), (136, leaf 1105), (144, leaf 1106), (160, branch [(0, leaf 977), (1, leaf 956)]), (161, branch [(0, leaf 977), (1, leaf 956)]), (192, branch [(0, leaf 980),
    (64, leaf 981), (192, branch [(0, leaf 258), (1, leaf 259), (3, leaf 260)]), (193, branch [(0, leaf 261), (1, leaf 262), (3, leaf 263)]), (194, leaf 982), (195, leaf 983), (196, leaf 984), (197, leaf 985), (200, leaf 986), (201, leaf 987), (208, leaf 988), (209, leaf 989), (224, branch [(0, leaf 258), (1, leaf 264)]), (225,
    branch [(0, leaf 261), (1, leaf 264)]), (448, leaf 990), (449, leaf 991)]), (193, branch [(0, leaf 992), (64, leaf 993), (192, branch [(0, leaf 258), (1, leaf 265), (3, leaf 266)]), (193, branch [(0, leaf 267), (1, leaf 268), (3, leaf 266)]), (194, leaf 976), (196, leaf 994), (200, leaf 995), (208, leaf 996), (224, leaf
    997), (448, leaf 998)]), (194, leaf 1107), (196, leaf 1108), (197, leaf 1109), (200, leaf 1110), (201, leaf 1111), (208, leaf 1112), (209, leaf 1113), (224, branch [(0, leaf 980), (64, leaf 981), (192, branch [(0, leaf 258), (1, leaf 269)]), (193, leaf 956), (194, leaf 999), (196, leaf 1000), (200, leaf 1001), (208, leaf
    1002), (224, branch [(0, leaf 258), (1, leaf 269)]), (448, leaf 1003)]), (225, branch [(0, leaf 992), (64, leaf 993), (192, branch [(0, leaf 258), (1, leaf 269)]), (193, leaf 956), (194, leaf 976), (196, leaf 994), (200, leaf 995), (208, leaf 996), (224, leaf 997), (448, leaf 998)])],
  branch [(0, leaf 1114), (1, leaf 1115), (3, leaf 1116), (7, leaf 1117), (15, leaf 1118), (31, leaf 1119)],
  branch [(0, leaf 1120), (1, leaf 1121), (3, leaf 1122), (7, leaf 1123)],
  branch [(0, leaf 1124), (1, leaf 1125), (3, leaf 1126), (7, leaf 1127), (15, leaf 1128), (31, leaf 1129), (63, leaf 1130), (127, leaf 1131), (255, branch [(0, leaf 1004), (1, leaf 1005)])],
  branch [(0, leaf 1132), (1, leaf 1133), (3, leaf 1134), (7, leaf 1135), (15, leaf 1136), (31, leaf 1137)],
  branch [(0, leaf 1138), (1, leaf 1139), (3, leaf 1140), (7, leaf 1141)],
  branch [(0, leaf 1114), (1, leaf 1115), (3, leaf 1116), (7, leaf 1117), (15, leaf 1118), (31, leaf 1119)],
  branch [(0, leaf 1142), (1, leaf 1143), (3, leaf 1144), (7, leaf 1145), (15, leaf 1146), (31, leaf 1147)],
  branch [(0, leaf 1124), (1, leaf 1125), (3, leaf 1126), (7, leaf 1127), (15, leaf 1128), (31, leaf 1129), (63, leaf 1130), (127, leaf 1131), (255, branch [(0, leaf 1004), (1, leaf 1005)])],
  branch [(0, leaf 1148), (1, leaf 1149), (3, leaf 1150), (7, leaf 1151)],
  branch [(0, leaf 1152), (1, leaf 1153), (3, leaf 1154), (7, leaf 1155), (15, leaf 1156), (31, leaf 1137)],
  branch [(0, leaf 1138), (1, leaf 1139), (3, leaf 1140), (7, leaf 1141)],
  branch [(0, leaf 1114), (1, leaf 1115), (3, leaf 1116), (7, leaf 1117), (15, leaf 1118), (31, leaf 1119)],
  branch [(0, leaf 1157), (1, leaf 1158), (3, leaf 1159), (7, leaf 1160)],
  branch [(0, leaf 1161), (1, leaf 1162), (2, leaf 1163), (3, leaf 1164), (7, leaf 1165), (15, leaf 1166), (31, leaf 1137)],
  branch [(0, leaf 1167), (128, branch [(0, leaf 1006), (1, leaf 1007), (3, leaf 1008), (7, leaf 1009)]), (129, branch [(0, leaf 1010), (1, leaf 1011), (3, leaf 1012), (7, leaf 1013)]), (130, branch [(0, leaf 1006), (1, leaf 1007), (3, leaf 1008), (7, leaf 1009)]), (131, branch [(0, leaf 1014), (1, leaf 1015), (3, leaf 1016),
    (7, leaf 1017)]), (132, leaf 1168), (133, leaf 1169), (135, leaf 1170), (136, leaf 1171), (137, leaf 1172), (139, leaf 1173), (143, leaf 1174), (144, leaf 1175), (145, leaf 1176), (147, leaf 1177), (160, branch [(0, leaf 1006), (1, leaf 1018)]), (161, branch [(0, leaf 1010), (1, leaf 1019)]), (162, branch [(0, leaf 1006),
    (1, leaf 1018)]), (163, branch [(0, leaf 1014), (1, leaf 1020)]), (192, branch [(0, leaf 1006), (1, leaf 1021)]), (193, branch [(0, leaf 1010), (1, leaf 1022)]), (194, branch [(0, leaf 1006), (1, leaf 1021)]), (195, branch [(0, leaf 1014), (1, leaf 1023)]), (224, branch [(0, leaf 1006), (1, leaf 1018)]), (225, branch [(0,
    leaf 1010), (1, leaf 1019)]), (226, branch [(0, leaf 1006), (1, leaf 1018)]), (227, branch [(0, leaf 1014), (1, leaf 1020)])],
  branch [(0, leaf 1178), (1, leaf 1179), (3, leaf 1180), (7, leaf 1181), (15, leaf 1182), (31, leaf 1183)],
  branch [(0, leaf 1184), (1, leaf 1185), (3, leaf 1186), (7, leaf 1187), (15, leaf 1188), (31, leaf 1189)],
  branch [(0, leaf 1190), (1, leaf 1191), (3, leaf 1192), (7, leaf 1193), (15, leaf 1194), (31, leaf 1195)],
  branch [(0, leaf 1196), (1, leaf 1197)],
  branch [(0, leaf 1198), (1, leaf 1199), (3, leaf 1200), (7, leaf 1201), (15, leaf 1202), (31, leaf 1203)],
  branch [(0, leaf 1178), (1, leaf 1179), (3, leaf 1180), (7, leaf 1181), (15, leaf 1182), (31, leaf 1183)],
  branch [(0, leaf 1204), (1, leaf 1205), (3, leaf 1206), (7, leaf 1207), (15, leaf 1208), (31, leaf 1209)],
  branch [(0, leaf 1210), (1, leaf 1211), (3, leaf 1212), (7, leaf 1213), (15, leaf 1214), (31, leaf 1203)],
  branch [(0, leaf 1196), (1, leaf 1215), (3, leaf 1216), (7, leaf 1217), (15, leaf 1218), (31, leaf 1183)],
  branch [(0, leaf 1219), (1, leaf 1220), (3, leaf 1206), (7, leaf 1207), (15, leaf 1221), (31, leaf 1209)],
  branch [(0, leaf 1222), (1, leaf 1223), (3, leaf 1224), (7, leaf 1225), (15, leaf 1226), (31, leaf 1227)],
  branch [(0, leaf 1228), (1, leaf 1229)],
  branch [(0, leaf 1230), (1, leaf 1197)],
  branch [(0, leaf 1184), (1, leaf 1185), (3, leaf 1186), (7, leaf 1187), (15, leaf 1188), (31, leaf 1189)],
  branch [(0, leaf 1231), (1, leaf 1232), (3, leaf 1233), (7, leaf 1234), (15, leaf 1235), (31, leaf 1236)],
  branch [(0, leaf 1237), (1, leaf 1238), (3, leaf 1239), (7, leaf 1240), (15, leaf 1241), (31, leaf 1242)],
  branch [(0, leaf 1190), (1, leaf 1191), (3, leaf 1192), (7, leaf 1193), (15, leaf 1194), (31, leaf 1195)],
  branch [(0, leaf 1210), (1, leaf 1243)],
  branch [(0, leaf 1196), (1, leaf 1197)],
  branch [(0, leaf 1244), (1, leaf 1245)],
  branch [(0, leaf 1246), (1, leaf 1247), (3, leaf 1248), (7, leaf 1249), (15, leaf 1250), (31, leaf 1251)],
  branch [(0, leaf 1178), (1, leaf 1179), (3, leaf 1180), (7, leaf 1181), (15, leaf 1182), (31, leaf 1183)],
  branch [(0, leaf 1210), (1, leaf 1211), (3, leaf 1212), (7, leaf 1213), (15, leaf 1214), (31, leaf 1252)],
  branch [(0, leaf 1196), (1, leaf 1215), (3, leaf 1216), (7, leaf 1217), (15, leaf 1218), (31, leaf 1209)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 4 8 (catalog8 i) (roots.getD (i - 256) (leaf 0))

private theorem checked256_260 (i : Nat) (hl : 256 ≤ i) (hh : i < 260) :
    checkRoot i = true :=
  checkBlock_sound (start := 256) (count := 4) rfl i hl hh
private theorem checked260_264 (i : Nat) (hl : 260 ≤ i) (hh : i < 264) :
    checkRoot i = true :=
  checkBlock_sound (start := 260) (count := 4) rfl i hl hh
private theorem checked256_264 (i : Nat) (hl : 256 ≤ i) (hh : i < 264) :
    checkRoot i = true :=
  replay_split checked256_260 checked260_264 i hl hh
private theorem checked264_268 (i : Nat) (hl : 264 ≤ i) (hh : i < 268) :
    checkRoot i = true :=
  checkBlock_sound (start := 264) (count := 4) rfl i hl hh
private theorem checked268_272 (i : Nat) (hl : 268 ≤ i) (hh : i < 272) :
    checkRoot i = true :=
  checkBlock_sound (start := 268) (count := 4) rfl i hl hh
private theorem checked264_272 (i : Nat) (hl : 264 ≤ i) (hh : i < 272) :
    checkRoot i = true :=
  replay_split checked264_268 checked268_272 i hl hh
private theorem checked256_272 (i : Nat) (hl : 256 ≤ i) (hh : i < 272) :
    checkRoot i = true :=
  replay_split checked256_264 checked264_272 i hl hh
private theorem checked272_276 (i : Nat) (hl : 272 ≤ i) (hh : i < 276) :
    checkRoot i = true :=
  checkBlock_sound (start := 272) (count := 4) rfl i hl hh
private theorem checked276_280 (i : Nat) (hl : 276 ≤ i) (hh : i < 280) :
    checkRoot i = true :=
  checkBlock_sound (start := 276) (count := 4) rfl i hl hh
private theorem checked272_280 (i : Nat) (hl : 272 ≤ i) (hh : i < 280) :
    checkRoot i = true :=
  replay_split checked272_276 checked276_280 i hl hh
private theorem checked280_284 (i : Nat) (hl : 280 ≤ i) (hh : i < 284) :
    checkRoot i = true :=
  checkBlock_sound (start := 280) (count := 4) rfl i hl hh
private theorem checked284_288 (i : Nat) (hl : 284 ≤ i) (hh : i < 288) :
    checkRoot i = true :=
  checkBlock_sound (start := 284) (count := 4) rfl i hl hh
private theorem checked280_288 (i : Nat) (hl : 280 ≤ i) (hh : i < 288) :
    checkRoot i = true :=
  replay_split checked280_284 checked284_288 i hl hh
private theorem checked272_288 (i : Nat) (hl : 272 ≤ i) (hh : i < 288) :
    checkRoot i = true :=
  replay_split checked272_280 checked280_288 i hl hh
private theorem checked256_288 (i : Nat) (hl : 256 ≤ i) (hh : i < 288) :
    checkRoot i = true :=
  replay_split checked256_272 checked272_288 i hl hh
private theorem checked288_292 (i : Nat) (hl : 288 ≤ i) (hh : i < 292) :
    checkRoot i = true :=
  checkBlock_sound (start := 288) (count := 4) rfl i hl hh
private theorem checked292_296 (i : Nat) (hl : 292 ≤ i) (hh : i < 296) :
    checkRoot i = true :=
  checkBlock_sound (start := 292) (count := 4) rfl i hl hh
private theorem checked288_296 (i : Nat) (hl : 288 ≤ i) (hh : i < 296) :
    checkRoot i = true :=
  replay_split checked288_292 checked292_296 i hl hh
private theorem checked296_300 (i : Nat) (hl : 296 ≤ i) (hh : i < 300) :
    checkRoot i = true :=
  checkBlock_sound (start := 296) (count := 4) rfl i hl hh
private theorem checked300_304 (i : Nat) (hl : 300 ≤ i) (hh : i < 304) :
    checkRoot i = true :=
  checkBlock_sound (start := 300) (count := 4) rfl i hl hh
private theorem checked296_304 (i : Nat) (hl : 296 ≤ i) (hh : i < 304) :
    checkRoot i = true :=
  replay_split checked296_300 checked300_304 i hl hh
private theorem checked288_304 (i : Nat) (hl : 288 ≤ i) (hh : i < 304) :
    checkRoot i = true :=
  replay_split checked288_296 checked296_304 i hl hh
private theorem checked304_308 (i : Nat) (hl : 304 ≤ i) (hh : i < 308) :
    checkRoot i = true :=
  checkBlock_sound (start := 304) (count := 4) rfl i hl hh
private theorem checked308_312 (i : Nat) (hl : 308 ≤ i) (hh : i < 312) :
    checkRoot i = true :=
  checkBlock_sound (start := 308) (count := 4) rfl i hl hh
private theorem checked304_312 (i : Nat) (hl : 304 ≤ i) (hh : i < 312) :
    checkRoot i = true :=
  replay_split checked304_308 checked308_312 i hl hh
private theorem checked312_316 (i : Nat) (hl : 312 ≤ i) (hh : i < 316) :
    checkRoot i = true :=
  checkBlock_sound (start := 312) (count := 4) rfl i hl hh
private theorem checked316_320 (i : Nat) (hl : 316 ≤ i) (hh : i < 320) :
    checkRoot i = true :=
  checkBlock_sound (start := 316) (count := 4) rfl i hl hh
private theorem checked312_320 (i : Nat) (hl : 312 ≤ i) (hh : i < 320) :
    checkRoot i = true :=
  replay_split checked312_316 checked316_320 i hl hh
private theorem checked304_320 (i : Nat) (hl : 304 ≤ i) (hh : i < 320) :
    checkRoot i = true :=
  replay_split checked304_312 checked312_320 i hl hh
private theorem checked288_320 (i : Nat) (hl : 288 ≤ i) (hh : i < 320) :
    checkRoot i = true :=
  replay_split checked288_304 checked304_320 i hl hh
private theorem checked256_320 (i : Nat) (hl : 256 ≤ i) (hh : i < 320) :
    checkRoot i = true :=
  replay_split checked256_288 checked288_320 i hl hh
private theorem checked320_324 (i : Nat) (hl : 320 ≤ i) (hh : i < 324) :
    checkRoot i = true :=
  checkBlock_sound (start := 320) (count := 4) rfl i hl hh
private theorem checked324_328 (i : Nat) (hl : 324 ≤ i) (hh : i < 328) :
    checkRoot i = true :=
  checkBlock_sound (start := 324) (count := 4) rfl i hl hh
private theorem checked320_328 (i : Nat) (hl : 320 ≤ i) (hh : i < 328) :
    checkRoot i = true :=
  replay_split checked320_324 checked324_328 i hl hh
private theorem checked328_332 (i : Nat) (hl : 328 ≤ i) (hh : i < 332) :
    checkRoot i = true :=
  checkBlock_sound (start := 328) (count := 4) rfl i hl hh
private theorem checked332_336 (i : Nat) (hl : 332 ≤ i) (hh : i < 336) :
    checkRoot i = true :=
  checkBlock_sound (start := 332) (count := 4) rfl i hl hh
private theorem checked328_336 (i : Nat) (hl : 328 ≤ i) (hh : i < 336) :
    checkRoot i = true :=
  replay_split checked328_332 checked332_336 i hl hh
private theorem checked320_336 (i : Nat) (hl : 320 ≤ i) (hh : i < 336) :
    checkRoot i = true :=
  replay_split checked320_328 checked328_336 i hl hh
private theorem checked336_340 (i : Nat) (hl : 336 ≤ i) (hh : i < 340) :
    checkRoot i = true :=
  checkBlock_sound (start := 336) (count := 4) rfl i hl hh
private theorem checked340_344 (i : Nat) (hl : 340 ≤ i) (hh : i < 344) :
    checkRoot i = true :=
  checkBlock_sound (start := 340) (count := 4) rfl i hl hh
private theorem checked336_344 (i : Nat) (hl : 336 ≤ i) (hh : i < 344) :
    checkRoot i = true :=
  replay_split checked336_340 checked340_344 i hl hh
private theorem checked344_348 (i : Nat) (hl : 344 ≤ i) (hh : i < 348) :
    checkRoot i = true :=
  checkBlock_sound (start := 344) (count := 4) rfl i hl hh
private theorem checked348_352 (i : Nat) (hl : 348 ≤ i) (hh : i < 352) :
    checkRoot i = true :=
  checkBlock_sound (start := 348) (count := 4) rfl i hl hh
private theorem checked344_352 (i : Nat) (hl : 344 ≤ i) (hh : i < 352) :
    checkRoot i = true :=
  replay_split checked344_348 checked348_352 i hl hh
private theorem checked336_352 (i : Nat) (hl : 336 ≤ i) (hh : i < 352) :
    checkRoot i = true :=
  replay_split checked336_344 checked344_352 i hl hh
private theorem checked320_352 (i : Nat) (hl : 320 ≤ i) (hh : i < 352) :
    checkRoot i = true :=
  replay_split checked320_336 checked336_352 i hl hh
private theorem checked352_356 (i : Nat) (hl : 352 ≤ i) (hh : i < 356) :
    checkRoot i = true :=
  checkBlock_sound (start := 352) (count := 4) rfl i hl hh
private theorem checked356_360 (i : Nat) (hl : 356 ≤ i) (hh : i < 360) :
    checkRoot i = true :=
  checkBlock_sound (start := 356) (count := 4) rfl i hl hh
private theorem checked352_360 (i : Nat) (hl : 352 ≤ i) (hh : i < 360) :
    checkRoot i = true :=
  replay_split checked352_356 checked356_360 i hl hh
private theorem checked360_364 (i : Nat) (hl : 360 ≤ i) (hh : i < 364) :
    checkRoot i = true :=
  checkBlock_sound (start := 360) (count := 4) rfl i hl hh
private theorem checked364_368 (i : Nat) (hl : 364 ≤ i) (hh : i < 368) :
    checkRoot i = true :=
  checkBlock_sound (start := 364) (count := 4) rfl i hl hh
private theorem checked360_368 (i : Nat) (hl : 360 ≤ i) (hh : i < 368) :
    checkRoot i = true :=
  replay_split checked360_364 checked364_368 i hl hh
private theorem checked352_368 (i : Nat) (hl : 352 ≤ i) (hh : i < 368) :
    checkRoot i = true :=
  replay_split checked352_360 checked360_368 i hl hh
private theorem checked368_372 (i : Nat) (hl : 368 ≤ i) (hh : i < 372) :
    checkRoot i = true :=
  checkBlock_sound (start := 368) (count := 4) rfl i hl hh
private theorem checked372_376 (i : Nat) (hl : 372 ≤ i) (hh : i < 376) :
    checkRoot i = true :=
  checkBlock_sound (start := 372) (count := 4) rfl i hl hh
private theorem checked368_376 (i : Nat) (hl : 368 ≤ i) (hh : i < 376) :
    checkRoot i = true :=
  replay_split checked368_372 checked372_376 i hl hh
private theorem checked376_380 (i : Nat) (hl : 376 ≤ i) (hh : i < 380) :
    checkRoot i = true :=
  checkBlock_sound (start := 376) (count := 4) rfl i hl hh
private theorem checked380_384 (i : Nat) (hl : 380 ≤ i) (hh : i < 384) :
    checkRoot i = true :=
  checkBlock_sound (start := 380) (count := 4) rfl i hl hh
private theorem checked376_384 (i : Nat) (hl : 376 ≤ i) (hh : i < 384) :
    checkRoot i = true :=
  replay_split checked376_380 checked380_384 i hl hh
private theorem checked368_384 (i : Nat) (hl : 368 ≤ i) (hh : i < 384) :
    checkRoot i = true :=
  replay_split checked368_376 checked376_384 i hl hh
private theorem checked352_384 (i : Nat) (hl : 352 ≤ i) (hh : i < 384) :
    checkRoot i = true :=
  replay_split checked352_368 checked368_384 i hl hh
private theorem checked320_384 (i : Nat) (hl : 320 ≤ i) (hh : i < 384) :
    checkRoot i = true :=
  replay_split checked320_352 checked352_384 i hl hh
private theorem checked256_384 (i : Nat) (hl : 256 ≤ i) (hh : i < 384) :
    checkRoot i = true :=
  replay_split checked256_320 checked320_384 i hl hh

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 256 ≤ i)
    (hh : i < 384) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked256_384 i hl hh)

set_option linter.style.longLine.maxLineLength 330

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots0256
