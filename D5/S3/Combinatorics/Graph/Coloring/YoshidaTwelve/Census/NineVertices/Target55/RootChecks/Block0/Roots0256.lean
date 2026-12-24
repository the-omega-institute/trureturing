/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block0/Roots0256
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block0/Roots0256.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots0256

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 1005), (1, leaf 1006), (3, leaf 1007)],
  branch [(0, leaf 1002), (1, leaf 1003), (3, leaf 1004)],
  branch [(0, leaf 1008), (1, leaf 1009), (2, leaf 1010), (3, leaf 1011), (7, leaf 1012), (15, leaf 1013), (31, leaf 996)],
  branch [(0, leaf 997), (1, leaf 998), (3, leaf 999)],
  branch [(0, leaf 1014), (128, branch [(0, leaf 979), (1, leaf 980), (3, leaf 981)]), (129, branch [(0, leaf 982), (1, leaf 983), (3, leaf 984)]), (130, leaf 1015), (131, leaf 1016), (132, leaf 1017), (133, leaf 1018), (135, leaf 1019),
    (136, leaf 795), (137, leaf 796), (144, leaf 1020), (145, leaf 1021), (160, branch [(0, leaf 979), (1, leaf 985)]), (161, branch [(0, leaf 982), (1, leaf 986)]), (192, branch [(0, leaf 979), (1, leaf 980), (3, leaf 981)]), (193, branch
    [(0, leaf 982), (1, leaf 983), (3, leaf 984)]), (224, branch [(0, leaf 979), (1, leaf 985)]), (225, branch [(0, leaf 982), (1, leaf 986)])],
  branch [(0, leaf 652), (1, leaf 653), (3, leaf 654), (7, leaf 655), (15, leaf 656), (31, leaf 657)],
  branch [(0, leaf 658), (1, leaf 659), (3, leaf 660), (7, leaf 661)],
  branch [(0, leaf 662), (1, leaf 663), (3, leaf 664), (7, leaf 631)],
  branch [(0, leaf 616), (1, leaf 617), (3, leaf 618), (7, leaf 619), (15, leaf 1022), (31, leaf 621)],
  branch [(0, leaf 665), (1, leaf 666), (3, leaf 667), (7, leaf 668), (15, leaf 669), (31, leaf 670)],
  branch [(0, leaf 632), (1, leaf 633), (3, leaf 634), (7, leaf 635), (15, leaf 636), (31, leaf 637), (63, leaf 638), (127, leaf 639), (255, branch [(0, leaf 880), (1, leaf 987)])],
  branch [(0, leaf 646), (1, leaf 647), (3, leaf 648), (7, leaf 649), (15, leaf 650), (31, leaf 651)],
  branch [(0, leaf 1023), (1, leaf 672), (3, leaf 673), (7, leaf 674)],
  branch [(0, leaf 675), (1, leaf 676), (3, leaf 677), (7, leaf 678), (15, leaf 679), (31, leaf 657)],
  branch [(0, leaf 680), (1, leaf 681), (3, leaf 682), (7, leaf 661)],
  branch [(0, leaf 652), (1, leaf 653), (3, leaf 654), (7, leaf 655), (15, leaf 656), (31, leaf 657)],
  branch [(0, leaf 658), (1, leaf 659), (3, leaf 660), (7, leaf 661)],
  branch [(0, leaf 662), (1, leaf 663), (3, leaf 664), (7, leaf 631)],
  branch [(0, leaf 616), (1, leaf 617), (3, leaf 618), (7, leaf 619), (15, leaf 1022), (31, leaf 621)],
  branch [(0, leaf 665), (1, leaf 666), (3, leaf 667), (7, leaf 668), (15, leaf 669), (31, leaf 670)],
  branch [(0, leaf 686), (1, leaf 574), (2, leaf 687), (3, leaf 576), (7, leaf 688)],
  branch [(0, leaf 689), (1, leaf 690), (2, leaf 691), (3, leaf 692), (7, leaf 674)],
  branch [(0, leaf 693), (1, leaf 694), (2, leaf 695), (3, leaf 696), (7, leaf 697), (15, leaf 698), (31, leaf 657)],
  branch [(0, leaf 1024), (1, leaf 1025), (2, leaf 1026), (3, leaf 1027), (7, leaf 661)],
  branch [(0, leaf 699), (1, leaf 700), (128, branch [(0, leaf 884), (1, leaf 885), (3, leaf 886), (7, leaf 887)]), (129, branch [(0, leaf 888), (1, leaf 889), (3, leaf 988)]), (130, branch [(0, leaf 892), (1, leaf 989)]), (131, branch [(0,
    leaf 895), (1, leaf 990)]), (132, leaf 701), (133, leaf 702), (135, leaf 703), (136, leaf 704), (137, leaf 705), (139, leaf 706), (143, leaf 1028), (144, leaf 708), (145, leaf 709), (147, leaf 710), (160, branch [(0, leaf 884), (1, leaf
    899)]), (161, branch [(0, leaf 888), (1, leaf 900)]), (162, branch [(0, leaf 892), (1, leaf 989)]), (163, branch [(0, leaf 895), (1, leaf 990)]), (192, branch [(0, leaf 884), (1, leaf 885), (3, leaf 902)]), (193, branch [(0, leaf 888),
    (1, leaf 889), (3, leaf 988)]), (194, branch [(0, leaf 892), (1, leaf 989)]), (195, branch [(0, leaf 895), (1, leaf 990)]), (224, branch [(0, leaf 884), (1, leaf 899)]), (225, branch [(0, leaf 888), (1, leaf 900)]), (226, branch [(0,
    leaf 892), (1, leaf 989)]), (227, branch [(0, leaf 895), (1, leaf 990)])],
  branch [(0, leaf 1029), (1, leaf 1030), (3, leaf 1031), (7, leaf 1032), (15, leaf 1033), (31, leaf 1034)],
  branch [(0, leaf 1035), (1, leaf 1036), (3, leaf 1037)],
  branch [(0, leaf 1038), (1, leaf 1039), (3, leaf 1040), (7, leaf 1041), (15, leaf 1042), (31, leaf 1043)],
  branch [(0, leaf 1044), (1, leaf 1045), (3, leaf 1046), (7, leaf 1047), (15, leaf 1048), (31, leaf 1049)],
  branch [(0, leaf 1050), (1, leaf 1051), (3, leaf 1052)],
  branch [(0, leaf 1053), (1, leaf 1054), (3, leaf 1055)],
  branch [(0, leaf 1056), (1, leaf 1057), (3, leaf 1058)],
  branch [(0, leaf 1059), (1, leaf 1060), (3, leaf 1061), (7, leaf 1062), (15, leaf 1063), (31, leaf 1034)],
  branch [(0, leaf 1035), (1, leaf 1036), (3, leaf 1037)],
  branch [(0, leaf 1000), (1, leaf 1064), (3, leaf 1055)],
  branch [(0, leaf 1029), (1, leaf 1030), (3, leaf 1031), (7, leaf 1032), (15, leaf 1033), (31, leaf 1034)],
  branch [(0, leaf 1035), (1, leaf 1036), (3, leaf 1037)],
  branch [(0, leaf 1038), (1, leaf 1039), (3, leaf 1040), (7, leaf 1041), (15, leaf 1042), (31, leaf 1043)],
  branch [(0, leaf 1044), (1, leaf 1045), (3, leaf 1046), (7, leaf 1047), (15, leaf 1048), (31, leaf 1049)],
  branch [(0, leaf 1050), (1, leaf 1051), (3, leaf 1052)],
  branch [(0, leaf 1053), (1, leaf 1054), (3, leaf 1055)],
  branch [(0, leaf 1005), (1, leaf 1006), (3, leaf 1007)],
  branch [(0, leaf 1056), (1, leaf 1057), (3, leaf 1058)],
  branch [(0, leaf 1065), (1, leaf 1066), (2, leaf 1067), (3, leaf 1068), (7, leaf 1069), (15, leaf 1070), (31, leaf 1034)],
  branch [(0, leaf 1035), (1, leaf 1036), (3, leaf 1037)],
  branch [(0, leaf 1000), (1, leaf 1064), (3, leaf 1055)],
  branch [(0, leaf 1071), (128, branch [(0, leaf 979), (1, leaf 991), (3, leaf 992)]), (129, branch [(0, leaf 993), (1, leaf 994), (3, leaf 995)]), (130, leaf 1072), (131, leaf 1073), (132, leaf 1074), (133, leaf 1075), (135, leaf 1076),
    (136, leaf 1077), (137, leaf 1078), (144, leaf 1079), (145, leaf 1080), (160, branch [(0, leaf 979), (1, leaf 996)]), (161, branch [(0, leaf 993), (1, leaf 997)]), (192, branch [(0, leaf 979), (1, leaf 991), (3, leaf 992)]), (193,
    branch [(0, leaf 993), (1, leaf 994), (3, leaf 995)]), (224, branch [(0, leaf 979), (1, leaf 996)]), (225, branch [(0, leaf 993), (1, leaf 997)])],
  branch [(0, leaf 1081), (1, leaf 1082), (3, leaf 1083)],
  branch [(0, leaf 1084), (1, leaf 1085), (3, leaf 1086)],
  branch [(0, leaf 1087), (1, leaf 1088), (3, leaf 1089)],
  branch [(0, leaf 1090), (1, leaf 1091), (3, leaf 1092)],
  branch [(0, leaf 1081), (1, leaf 1082), (3, leaf 1083)],
  branch [(0, leaf 1081), (1, leaf 1082), (3, leaf 1083)],
  branch [(0, leaf 1084), (1, leaf 1085), (3, leaf 1086)],
  branch [(0, leaf 1087), (1, leaf 1088), (3, leaf 1089)],
  branch [(0, leaf 1093), (1, leaf 1094), (3, leaf 1095)],
  branch [(0, leaf 1090), (1, leaf 1091), (3, leaf 1092)],
  branch [(0, leaf 1081), (1, leaf 1082), (3, leaf 1083)],
  branch [(0, leaf 1096), (128, branch [(0, leaf 998), (1, leaf 999), (3, leaf 1000)]), (129, branch [(0, leaf 1001), (1, leaf 1002), (3, leaf 1003)]), (130, leaf 1097), (131, leaf 1098), (132, leaf 1099), (133, leaf 1100), (136, leaf
    1101), (137, leaf 1102), (144, leaf 1020), (145, leaf 1103), (160, branch [(0, leaf 998), (1, leaf 985)]), (161, branch [(0, leaf 1001), (1, leaf 1004)]), (192, branch [(0, leaf 998), (1, leaf 999), (3, leaf 1000)]), (193, branch [(0,
    leaf 1001), (1, leaf 1002), (3, leaf 1003)]), (224, branch [(0, leaf 998), (1, leaf 985)]), (225, branch [(0, leaf 1001), (1, leaf 1004)])],
  branch [(0, leaf 910), (1, leaf 1104), (3, leaf 912), (7, leaf 913), (15, leaf 914), (31, leaf 915)],
  branch [(0, leaf 916), (1, leaf 1105), (3, leaf 918), (7, leaf 919), (15, leaf 920), (31, leaf 921)],
  branch [(0, leaf 927), (1, leaf 928), (3, leaf 929)],
  branch [(0, leaf 940), (1, leaf 941), (3, leaf 942)],
  branch [(0, leaf 943), (1, leaf 944), (3, leaf 945), (7, leaf 946), (15, leaf 947), (31, leaf 905)],
  branch [(0, leaf 906), (1, leaf 907), (3, leaf 908)],
  branch [(0, leaf 910), (1, leaf 1104), (3, leaf 912), (7, leaf 913), (15, leaf 914), (31, leaf 915)],
  branch [(0, leaf 916), (1, leaf 1105), (3, leaf 918), (7, leaf 919), (15, leaf 920), (31, leaf 921)],
  branch [(0, leaf 927), (1, leaf 928), (3, leaf 929)],
  branch [(0, leaf 781), (1, leaf 782), (3, leaf 948)],
  branch [(0, leaf 940), (1, leaf 941), (3, leaf 942)],
  branch [(0, leaf 949), (1, leaf 950), (2, leaf 1106), (3, leaf 952), (7, leaf 953), (15, leaf 954), (31, leaf 905)],
  branch [(0, leaf 906), (1, leaf 907), (3, leaf 908)],
  branch [(0, leaf 955), (128, branch [(0, leaf 907), (1, leaf 972), (3, leaf 973)]), (129, branch [(0, leaf 974), (1, leaf 975), (3, leaf 976)]), (130, leaf 956), (131, leaf 957), (132, leaf 958), (133, leaf 959), (135, leaf 960), (136,
    leaf 961), (137, leaf 962), (143, leaf 1107), (144, leaf 964), (145, leaf 965), (160, branch [(0, leaf 907), (1, leaf 977)]), (161, branch [(0, leaf 974), (1, leaf 978)]), (192, branch [(0, leaf 907), (1, leaf 972), (3, leaf 973)]),
    (193, branch [(0, leaf 974), (1, leaf 975), (3, leaf 976)]), (224, branch [(0, leaf 907), (1, leaf 977)]), (225, branch [(0, leaf 974), (1, leaf 978)])],
  branch [(0, leaf 1108), (1, leaf 1109), (3, leaf 1110)],
  branch [(0, leaf 1111), (1, leaf 1112), (3, leaf 1113)],
  branch [(0, leaf 1084), (1, leaf 1114), (3, leaf 1115)],
  branch [(0, leaf 1093), (1, leaf 1094), (3, leaf 1095)],
  branch [(0, leaf 1108), (1, leaf 1109), (3, leaf 1110)],
  branch [(0, leaf 1111), (1, leaf 1112), (3, leaf 1113)],
  branch [(0, leaf 1084), (1, leaf 1114), (3, leaf 1115)],
  branch [(0, leaf 1116), (128, branch [(0, leaf 998), (1, leaf 1005), (3, leaf 1006)]), (129, branch [(0, leaf 1007), (1, leaf 1008), (3, leaf 1003)]), (130, leaf 1117), (131, leaf 1098), (132, leaf 1118), (133, leaf 1100), (136, leaf
    1119), (137, leaf 1102), (144, leaf 1120), (145, leaf 1103), (160, branch [(0, leaf 998), (1, leaf 1009)]), (161, branch [(0, leaf 1007), (1, leaf 1004)]), (192, branch [(0, leaf 998), (1, leaf 1005), (3, leaf 1006)]), (193, branch [(0,
    leaf 1007), (1, leaf 1008), (3, leaf 1003)]), (224, branch [(0, leaf 998), (1, leaf 1009)]), (225, branch [(0, leaf 1007), (1, leaf 1004)])],
  branch [(0, leaf 1059), (1, leaf 1121), (3, leaf 1061), (7, leaf 1122), (15, leaf 1123), (31, leaf 1034)],
  branch [(0, leaf 1035), (1, leaf 1036), (3, leaf 1037)],
  branch [(0, leaf 1005), (1, leaf 1006), (3, leaf 1007)],
  branch [(0, leaf 1124), (1, leaf 1066), (3, leaf 1068), (7, leaf 1069), (15, leaf 1125), (47, leaf 1126), (64, leaf 1127), (111, leaf 1128), (239, branch [(0, leaf 1010), (1, leaf 1011)]), (255, leaf 1034)],
  branch [(0, leaf 1035), (1, leaf 1036), (3, leaf 1037)],
  branch [(0, leaf 1071), (128, branch [(0, leaf 979), (1, leaf 991), (3, leaf 992)]), (129, branch [(0, leaf 993), (1, leaf 994), (3, leaf 1012)]), (130, leaf 1072), (131, leaf 1129), (132, leaf 1074), (133, leaf 1130), (136, leaf 1077),
    (137, leaf 1131), (144, leaf 1079), (145, leaf 1132), (160, branch [(0, leaf 979), (1, leaf 996)]), (161, branch [(0, leaf 993), (1, leaf 1013)]), (192, branch [(0, leaf 979), (1, leaf 991), (3, leaf 992)]), (193, branch [(0, leaf 993),
    (1, leaf 994), (3, leaf 1012)]), (224, branch [(0, leaf 979), (1, leaf 996)]), (225, branch [(0, leaf 993), (1, leaf 1013)])],
  branch [(0, leaf 1093), (1, leaf 1094), (3, leaf 1095)],
  branch [(0, leaf 1133), (64, branch [(0, leaf 1014), (1, leaf 1015), (3, leaf 1016)]), (65, branch [(0, leaf 1014), (1, leaf 1015), (3, leaf 1017)]), (66, leaf 1134), (68, leaf 1135), (72, leaf 1136), (80, leaf 1137), (96, branch [(0,
    leaf 1014), (1, leaf 1018)]), (97, branch [(0, leaf 1014), (1, leaf 1004)]), (128, branch [(0, leaf 1019), (1, leaf 1020), (3, leaf 1021)]), (129, branch [(0, leaf 1019), (1, leaf 1020), (3, leaf 1017)]), (130, leaf 1138), (132, leaf
    1139), (136, leaf 1140), (144, leaf 1141), (160, branch [(0, leaf 1019), (1, leaf 1022)]), (161, branch [(0, leaf 1019), (1, leaf 1004)]), (192, branch [(0, leaf 1023), (64, leaf 1024), (192, branch [(0, leaf 274), (1, leaf 275), (3,
    leaf 276)]), (193, branch [(0, leaf 277), (1, leaf 278), (3, leaf 279)]), (194, leaf 1025), (195, leaf 1026), (196, leaf 1027), (197, leaf 1028), (200, leaf 1029), (201, leaf 1030), (208, leaf 1031), (209, leaf 1032), (224, branch [(0,
    leaf 274), (1, leaf 280)]), (225, branch [(0, leaf 277), (1, leaf 281)]), (448, leaf 1033), (449, leaf 1034)]), (193, branch [(0, leaf 1035), (64, leaf 1036), (192, branch [(0, leaf 274), (1, leaf 282), (3, leaf 283)]), (193, branch
    [(0, leaf 284), (1, leaf 285), (3, leaf 283)]), (194, leaf 1017), (196, leaf 1037), (200, leaf 1038), (208, leaf 1039), (224, leaf 1040), (225, leaf 1041), (448, leaf 1042)]), (194, leaf 1142), (195, leaf 1143), (196, leaf 1144), (197,
    leaf 1145), (200, leaf 1146), (201, leaf 1147), (208, leaf 1148), (209, leaf 1103), (224, branch [(0, leaf 1023), (64, leaf 1024), (192, branch [(0, leaf 274), (1, leaf 286)]), (193, leaf 1043), (194, leaf 1044), (196, leaf 1045), (200,
    leaf 1046), (208, leaf 1047), (224, branch [(0, leaf 274), (1, leaf 286)]), (448, leaf 1048)]), (225, branch [(0, leaf 1035), (64, leaf 1036), (192, branch [(0, leaf 274), (1, leaf 287)]), (193, leaf 1004), (194, leaf 1017), (196, leaf
    1037), (200, leaf 1038), (208, leaf 1039), (224, leaf 1049), (448, leaf 1042)])],
  branch [(0, leaf 1149), (1, leaf 1150), (3, leaf 1151), (7, leaf 1152), (15, leaf 1153), (31, leaf 1154)],
  branch [(0, leaf 1155), (1, leaf 1156), (3, leaf 1157), (7, leaf 1158)],
  branch [(0, leaf 1159), (1, leaf 1160), (3, leaf 1161), (7, leaf 1162), (15, leaf 1163), (31, leaf 1164), (63, leaf 1165), (127, leaf 1166), (255, branch [(0, leaf 1050), (1, leaf 1051)])],
  branch [(0, leaf 1167), (1, leaf 1168), (3, leaf 1169), (7, leaf 1170), (15, leaf 1171), (31, leaf 1172)],
  branch [(0, leaf 1173), (1, leaf 1174), (3, leaf 1175), (7, leaf 1176)],
  branch [(0, leaf 1149), (1, leaf 1150), (3, leaf 1151), (7, leaf 1152), (15, leaf 1153), (31, leaf 1154)],
  branch [(0, leaf 1177), (1, leaf 1178), (3, leaf 1179), (7, leaf 1180), (15, leaf 1181), (31, leaf 1182)],
  branch [(0, leaf 1159), (1, leaf 1160), (3, leaf 1161), (7, leaf 1162), (15, leaf 1163), (31, leaf 1164), (63, leaf 1165), (127, leaf 1166), (255, branch [(0, leaf 1050), (1, leaf 1051)])],
  branch [(0, leaf 1183), (1, leaf 1184), (3, leaf 1185), (7, leaf 1186)],
  branch [(0, leaf 1187), (1, leaf 1188), (3, leaf 1189), (7, leaf 1190), (15, leaf 1191), (31, leaf 1172)],
  branch [(0, leaf 1192), (1, leaf 1193), (3, leaf 1194), (7, leaf 1176)],
  branch [(0, leaf 1149), (1, leaf 1150), (3, leaf 1151), (7, leaf 1152), (15, leaf 1153), (31, leaf 1154)],
  branch [(0, leaf 1195), (1, leaf 1196), (2, leaf 1197), (3, leaf 1198), (7, leaf 1199)],
  branch [(0, leaf 1200), (1, leaf 1201), (2, leaf 1202), (3, leaf 1203), (7, leaf 1204), (15, leaf 1205), (31, leaf 1172)],
  branch [(0, leaf 1206), (1, leaf 1207), (128, branch [(0, leaf 1052), (1, leaf 1053), (3, leaf 1054), (7, leaf 1055)]), (129, branch [(0, leaf 1056), (1, leaf 1057), (3, leaf 1058), (7, leaf 1059)]), (130, branch [(0, leaf 1060), (1, leaf
    1061), (3, leaf 1062), (7, leaf 1055)]), (131, branch [(0, leaf 1063), (1, leaf 1064), (3, leaf 1065), (7, leaf 1066)]), (132, leaf 1208), (133, leaf 1209), (135, leaf 1210), (136, leaf 1211), (137, leaf 1212), (139, leaf 1213), (143,
    leaf 1214), (144, leaf 1215), (145, leaf 1216), (147, leaf 1217), (160, branch [(0, leaf 1052), (1, leaf 1067)]), (161, branch [(0, leaf 1056), (1, leaf 1068)]), (162, branch [(0, leaf 1060), (1, leaf 1067)]), (163, branch [(0, leaf
    1063), (1, leaf 1069)]), (192, branch [(0, leaf 1052), (1, leaf 1070)]), (193, branch [(0, leaf 1056), (1, leaf 1071)]), (194, branch [(0, leaf 1060), (1, leaf 1070)]), (195, branch [(0, leaf 1063), (1, leaf 1072)]), (224, branch [(0,
    leaf 1052), (1, leaf 1067)]), (225, branch [(0, leaf 1056), (1, leaf 1068)]), (226, branch [(0, leaf 1060), (1, leaf 1067)]), (227, branch [(0, leaf 1063), (1, leaf 1069)])],
  branch [(0, leaf 1218), (1, leaf 1219), (3, leaf 1220), (7, leaf 1221), (15, leaf 1222), (31, leaf 1223)],
  branch [(0, leaf 1224), (1, leaf 1225), (3, leaf 1226), (7, leaf 1227), (15, leaf 1228), (31, leaf 1229)],
  branch [(0, leaf 1230), (1, leaf 1231), (3, leaf 1232), (7, leaf 1233), (15, leaf 1234), (31, leaf 1235)],
  branch [(0, leaf 1236), (1, leaf 1237)],
  branch [(0, leaf 1238), (1, leaf 1239), (3, leaf 1240), (7, leaf 1241), (15, leaf 1242), (31, leaf 1243)],
  branch [(0, leaf 1218), (1, leaf 1219), (3, leaf 1220), (7, leaf 1221), (15, leaf 1222), (31, leaf 1223)],
  branch [(0, leaf 1244), (1, leaf 1245), (3, leaf 1246), (7, leaf 1247), (15, leaf 1248), (31, leaf 1249)],
  branch [(0, leaf 1250), (1, leaf 1251), (3, leaf 1252), (7, leaf 1253), (15, leaf 1254), (31, leaf 1243)],
  branch [(0, leaf 1236), (1, leaf 1255), (3, leaf 1256), (7, leaf 1257), (15, leaf 1258), (31, leaf 1223)],
  branch [(0, leaf 1244), (1, leaf 1245), (3, leaf 1246), (7, leaf 1247), (15, leaf 1248), (31, leaf 1259)],
  branch [(0, leaf 1260), (1, leaf 1261), (3, leaf 1262), (7, leaf 1263), (15, leaf 1264), (31, leaf 1265)],
  branch [(0, leaf 1266), (1, leaf 1267)],
  branch [(0, leaf 1268), (1, leaf 1237)],
  branch [(0, leaf 1224), (1, leaf 1225), (3, leaf 1226), (7, leaf 1227), (15, leaf 1228), (31, leaf 1229)],
  branch [(0, leaf 1269), (1, leaf 1270), (3, leaf 1271), (7, leaf 1272), (15, leaf 1273), (31, leaf 1274)],
  branch [(0, leaf 1275), (1, leaf 1276), (3, leaf 1277), (7, leaf 1278), (15, leaf 1279), (31, leaf 1280)],
  branch [(0, leaf 1230), (1, leaf 1231), (3, leaf 1232), (7, leaf 1233), (15, leaf 1234), (31, leaf 1235)],
  branch [(0, leaf 1250), (1, leaf 1281)],
  branch [(0, leaf 1236), (1, leaf 1237)],
  branch [(0, leaf 1244), (1, leaf 1237)],
  branch [(0, leaf 1282), (1, leaf 1283), (3, leaf 1284), (7, leaf 1285), (15, leaf 1286), (31, leaf 1287)],
  branch [(0, leaf 1218), (1, leaf 1219), (3, leaf 1220), (7, leaf 1221), (15, leaf 1222), (31, leaf 1223)],
  branch [(0, leaf 1250), (1, leaf 1251), (3, leaf 1252), (7, leaf 1253), (15, leaf 1254), (31, leaf 1288)],
  branch [(0, leaf 1236), (1, leaf 1255), (3, leaf 1256), (7, leaf 1257), (15, leaf 1258), (31, leaf 1235)]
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

theorem covered (i : Nat) (hl : 256 ≤ i)
    (hh : i < 384) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns_checked (YoshidaTen.catalog_bound i) (checked256_384 i hl hh)

set_option linter.style.longLine.maxLineLength 330

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots0256
