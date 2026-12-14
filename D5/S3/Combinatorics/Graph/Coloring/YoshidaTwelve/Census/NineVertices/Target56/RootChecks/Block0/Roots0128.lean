/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block0/Roots0128
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block0/Roots0128.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots0128

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 1019), (1, leaf 1020), (3, leaf 1021), (7, leaf 1022), (15, leaf 995)],
  branch [(0, leaf 1023), (1, leaf 1024), (3, leaf 1025), (7, leaf 1026), (15, leaf 961)],
  branch [(0, leaf 985), (1, leaf 986), (3, leaf 987), (7, leaf 988), (15, leaf 989), (31, leaf 990)],
  branch [(0, leaf 991), (1, leaf 992), (3, leaf 993), (7, leaf 994), (15, leaf 995)],
  branch [(0, leaf 943), (1, leaf 944), (3, leaf 945), (7, leaf 1027), (15, leaf 947), (31, leaf 1028),
    (63, leaf 1029), (127, leaf 950), (255, branch [(0, leaf 1743), (1, leaf 1753)])],
  branch [(0, leaf 1030), (1, leaf 1031), (2, leaf 1032), (3, leaf 1033), (5, leaf 1034), (6, leaf 1035),
    (7, leaf 1036), (11, leaf 1037), (15, leaf 1038)],
  branch [(0, leaf 1039), (1, leaf 1040), (2, leaf 1041), (3, leaf 1042), (5, leaf 1043), (6, leaf 1044),
    (7, leaf 1045), (11, leaf 1046), (15, leaf 1013)],
  branch [(0, leaf 1047), (1, leaf 1048), (2, leaf 1049), (3, leaf 1050), (5, leaf 1051), (6, leaf 1052),
    (7, leaf 1053), (11, leaf 1054), (15, leaf 1055), (47, leaf 1056), (111, leaf 1057), (239, branch [(0,
    leaf 1754), (1, leaf 1755)]), (255, leaf 990)],
  branch [(0, leaf 1058), (1, leaf 1059), (3, leaf 1060), (7, leaf 1061), (128, branch [(0, leaf 1756),
    (1, leaf 1757), (3, leaf 1758), (7, leaf 1759), (15, leaf 1760)]), (129, branch [(0, leaf 1761), (1,
    leaf 1762), (3, leaf 1763), (7, leaf 1764)]), (130, branch [(0, leaf 1765), (1, leaf 1766), (3, leaf
    1767), (7, leaf 1768)]), (131, branch [(0, leaf 1769), (1, leaf 1770), (3, leaf 1771), (7, leaf
    1772)]), (132, branch [(0, leaf 1756), (1, leaf 1773)]), (133, branch [(0, leaf 1774), (1, leaf
    1775)]), (134, branch [(0, leaf 1776), (1, leaf 1773)]), (135, branch [(0, leaf 1777), (1, leaf
    1778)]), (136, branch [(0, leaf 1756), (1, leaf 1779)]), (137, branch [(0, leaf 1761), (1, leaf
    1780)]), (138, branch [(0, leaf 1765), (1, leaf 1779)]), (139, branch [(0, leaf 1781), (1, leaf
    1782)]), (140, leaf 1062), (141, leaf 1063), (143, leaf 1064), (144, branch [(0, leaf 1756), (1, leaf
    1783)]), (145, branch [(0, leaf 1761), (1, leaf 1784)]), (146, branch [(0, leaf 1765), (1, leaf
    1783)]), (147, branch [(0, leaf 1769), (1, leaf 1785)]), (148, leaf 1065), (149, leaf 1066), (151,
    leaf 1067), (152, leaf 1068), (153, leaf 1069), (155, leaf 1070), (159, leaf 1071), (160, branch [(0,
    leaf 1756), (1, leaf 1757), (3, leaf 1758), (7, leaf 1786)]), (161, branch [(0, leaf 1761), (1, leaf
    1762), (3, leaf 1763), (7, leaf 1764)]), (162, branch [(0, leaf 1765), (1, leaf 1766), (3, leaf 1767),
    (7, leaf 1768)]), (163, branch [(0, leaf 1769), (1, leaf 1770), (3, leaf 1771), (7, leaf 1772)]),
    (164, branch [(0, leaf 1756), (1, leaf 1773)]), (165, branch [(0, leaf 1774), (1, leaf 1775)]), (166,
    branch [(0, leaf 1776), (1, leaf 1773)]), (167, branch [(0, leaf 1777), (1, leaf 1778)]), (168, branch
    [(0, leaf 1756), (1, leaf 1779)]), (169, branch [(0, leaf 1761), (1, leaf 1780)]), (170, branch [(0,
    leaf 1765), (1, leaf 1779)]), (171, branch [(0, leaf 1781), (1, leaf 1782)]), (176, branch [(0, leaf
    1756), (1, leaf 1783)]), (177, branch [(0, leaf 1761), (1, leaf 1784)]), (178, branch [(0, leaf 1765),
    (1, leaf 1783)]), (179, branch [(0, leaf 1769), (1, leaf 1785)]), (191, leaf 1072), (192, branch [(0,
    leaf 1756), (1, leaf 1757), (3, leaf 1758), (7, leaf 1787)]), (193, branch [(0, leaf 1761), (1, leaf
    1762), (3, leaf 1763), (7, leaf 1764)]), (194, branch [(0, leaf 1765), (1, leaf 1766), (3, leaf 1767),
    (7, leaf 1768)]), (195, branch [(0, leaf 1769), (1, leaf 1770), (3, leaf 1771), (7, leaf 1772)]),
    (196, branch [(0, leaf 1756), (1, leaf 1773)]), (197, branch [(0, leaf 1774), (1, leaf 1775)]), (198,
    branch [(0, leaf 1776), (1, leaf 1773)]), (199, branch [(0, leaf 1777), (1, leaf 1778)]), (200, branch
    [(0, leaf 1756), (1, leaf 1779)]), (201, branch [(0, leaf 1761), (1, leaf 1780)]), (202, branch [(0,
    leaf 1765), (1, leaf 1779)]), (203, branch [(0, leaf 1781), (1, leaf 1782)]), (208, branch [(0, leaf
    1756), (1, leaf 1783)]), (209, branch [(0, leaf 1761), (1, leaf 1784)]), (210, branch [(0, leaf 1765),
    (1, leaf 1783)]), (211, branch [(0, leaf 1769), (1, leaf 1785)]), (224, branch [(0, leaf 1756), (1,
    leaf 1757), (3, leaf 1758), (7, leaf 1786)]), (225, branch [(0, leaf 1761), (1, leaf 1762), (3, leaf
    1763), (7, leaf 1764)]), (226, branch [(0, leaf 1765), (1, leaf 1766), (3, leaf 1767), (7, leaf
    1768)]), (227, branch [(0, leaf 1769), (1, leaf 1770), (3, leaf 1771), (7, leaf 1772)]), (228, branch
    [(0, leaf 1756), (1, leaf 1773)]), (229, branch [(0, leaf 1774), (1, leaf 1775)]), (230, branch [(0,
    leaf 1776), (1, leaf 1773)]), (231, branch [(0, leaf 1777), (1, leaf 1778)]), (232, branch [(0, leaf
    1756), (1, leaf 1779)]), (233, branch [(0, leaf 1761), (1, leaf 1780)]), (234, branch [(0, leaf 1765),
    (1, leaf 1779)]), (235, branch [(0, leaf 1781), (1, leaf 1782)]), (240, branch [(0, leaf 1756), (1,
    leaf 1783)]), (241, branch [(0, leaf 1761), (1, leaf 1784)]), (242, branch [(0, leaf 1765), (1, leaf
    1783)]), (243, branch [(0, leaf 1769), (1, leaf 1785)]), (255, leaf 1073)],
  branch [(0, leaf 1074), (1, leaf 1075), (3, leaf 837), (7, leaf 1076), (15, leaf 1077), (31, leaf 1078),
    (63, leaf 1079), (127, leaf 1080), (255, branch [(0, leaf 1788), (1, leaf 1789)])],
  branch [(0, leaf 1081), (1, leaf 1082), (3, leaf 1083), (7, leaf 1084), (15, leaf 1085), (31, leaf
    1086), (63, leaf 1087), (127, leaf 1088), (255, branch [(0, leaf 1790), (1, leaf 1791)])],
  branch [(0, leaf 1089), (1, leaf 1090), (3, leaf 1091), (7, leaf 1092), (15, leaf 1093), (31, leaf
    1094)],
  branch [(0, leaf 1095), (1, leaf 1096), (3, leaf 1097), (7, leaf 1098), (15, leaf 1099)],
  branch [(0, leaf 1089), (1, leaf 1090), (3, leaf 1091), (7, leaf 1092), (15, leaf 1093), (31, leaf
    1100), (63, leaf 1101), (127, leaf 1102), (255, branch [(0, leaf 1792), (1, leaf 1793)])],
  branch [(0, leaf 1103), (1, leaf 1104), (3, leaf 1105), (7, leaf 1106), (15, leaf 1107), (31, leaf
    1108), (63, leaf 1109), (127, leaf 1110), (255, branch [(0, leaf 1794), (1, leaf 1795)])],
  branch [(0, leaf 1111), (1, leaf 1112), (3, leaf 1113), (7, leaf 1114), (15, leaf 1115), (31, leaf
    1116)],
  branch [(0, leaf 1117), (1, leaf 1118), (3, leaf 1119), (7, leaf 1120), (15, leaf 1121), (31, leaf
    1122)],
  branch [(0, leaf 1089), (1, leaf 1090), (3, leaf 1091), (7, leaf 1092), (15, leaf 1123)],
  branch [(0, leaf 1124), (1, leaf 1125), (3, leaf 1126), (7, leaf 1127), (15, leaf 1128)],
  branch [(0, leaf 1074), (1, leaf 1075), (3, leaf 837), (7, leaf 1076), (15, leaf 1077), (31, leaf 1078),
    (63, leaf 1079), (127, leaf 1080), (255, branch [(0, leaf 1788), (1, leaf 1796)])],
  branch [(0, leaf 1080), (128, leaf 1089), (129, leaf 1090), (131, leaf 1091), (135, leaf 1092), (143,
    leaf 1093), (159, leaf 1094)],
  branch [(0, leaf 1074), (1, leaf 1075), (3, leaf 837), (7, leaf 1076), (15, leaf 1077), (31, leaf 1078),
    (63, leaf 1079), (127, leaf 1080), (255, branch [(0, leaf 1788), (1, leaf 1789)])],
  branch [(0, leaf 1081), (1, leaf 1082), (3, leaf 1083), (7, leaf 1084), (15, leaf 1085), (31, leaf
    1086), (63, leaf 1087), (127, leaf 1088), (255, branch [(0, leaf 1790), (1, leaf 1791)])],
  branch [(0, leaf 1089), (1, leaf 1090), (3, leaf 1091), (7, leaf 1092), (15, leaf 1093), (31, leaf
    1094)],
  branch [(0, leaf 1124), (1, leaf 1125), (3, leaf 1126), (7, leaf 1127), (15, leaf 1129), (31, leaf
    1122)],
  branch [(0, leaf 1095), (1, leaf 1096), (3, leaf 1097), (7, leaf 1098), (15, leaf 1099)],
  branch [(0, leaf 1089), (1, leaf 1090), (3, leaf 1091), (7, leaf 1092), (15, leaf 1093), (31, leaf
    1100), (63, leaf 1101), (127, leaf 1102), (255, branch [(0, leaf 1792), (1, leaf 1793)])],
  branch [(0, leaf 1130), (1, leaf 1131), (3, leaf 1132), (7, leaf 1133), (15, leaf 1134), (31, leaf
    1135)],
  branch [(0, leaf 1136), (1, leaf 1137), (3, leaf 1138), (7, leaf 1139), (15, leaf 1140)],
  branch [(0, leaf 1141), (1, leaf 1142), (3, leaf 1143), (7, leaf 1144), (15, leaf 1128)],
  branch [(0, leaf 1103), (1, leaf 1104), (3, leaf 1105), (7, leaf 1106), (15, leaf 1107), (31, leaf
    1108), (63, leaf 1109), (127, leaf 1110), (255, branch [(0, leaf 1794), (1, leaf 1797)])],
  branch [(0, leaf 1111), (1, leaf 1112), (3, leaf 1113), (7, leaf 1114), (15, leaf 1115), (31, leaf
    1116)],
  branch [(0, leaf 1089), (1, leaf 1090), (3, leaf 1091), (7, leaf 1092), (15, leaf 1123)],
  branch [(0, leaf 1103), (1, leaf 1104), (3, leaf 1105), (7, leaf 1106), (15, leaf 1107), (31, leaf
    1108), (63, leaf 1109), (127, leaf 1110), (255, branch [(0, leaf 1794), (1, leaf 1795)])],
  branch [(0, leaf 1111), (1, leaf 1112), (3, leaf 1113), (7, leaf 1114), (15, leaf 1115), (31, leaf
    1116)],
  branch [(0, leaf 1117), (1, leaf 1118), (3, leaf 1119), (7, leaf 1120), (15, leaf 1121), (31, leaf
    1122)],
  branch [(0, leaf 1089), (1, leaf 1090), (3, leaf 1091), (7, leaf 1092), (15, leaf 1123)],
  branch [(0, leaf 1124), (1, leaf 1125), (3, leaf 1126), (7, leaf 1127), (15, leaf 1128)],
  branch [(0, leaf 1074), (1, leaf 1075), (3, leaf 837), (7, leaf 1076), (15, leaf 1077), (31, leaf 1078),
    (63, leaf 1079), (127, leaf 1080), (255, branch [(0, leaf 1788), (1, leaf 1796)])],
  branch [(0, leaf 1080), (128, leaf 1089), (129, leaf 1090), (131, leaf 1091), (135, leaf 1092), (143,
    leaf 1093), (159, leaf 1094)],
  branch [(0, leaf 1145), (1, leaf 1146), (3, leaf 1147), (7, leaf 1148), (15, leaf 1149)],
  branch [(0, leaf 1150), (1, leaf 1151), (3, leaf 1152), (7, leaf 1153), (15, leaf 1154), (31, leaf
    1135)],
  branch [(0, leaf 1155), (1, leaf 1156), (3, leaf 1157), (7, leaf 1158), (15, leaf 1140)],
  branch [(0, leaf 1130), (1, leaf 1131), (3, leaf 1132), (7, leaf 1133), (15, leaf 1134), (31, leaf
    1135)],
  branch [(0, leaf 1136), (1, leaf 1137), (3, leaf 1138), (7, leaf 1139), (15, leaf 1140)],
  branch [(0, leaf 1141), (1, leaf 1142), (3, leaf 1143), (7, leaf 1144), (15, leaf 1128)],
  branch [(0, leaf 1103), (1, leaf 1104), (3, leaf 1105), (7, leaf 1106), (15, leaf 1107), (31, leaf
    1108), (63, leaf 1109), (127, leaf 1110), (255, branch [(0, leaf 1794), (1, leaf 1797)])],
  branch [(0, leaf 1111), (1, leaf 1112), (3, leaf 1113), (7, leaf 1114), (15, leaf 1115), (31, leaf
    1116)],
  branch [(0, leaf 1089), (1, leaf 1090), (3, leaf 1091), (7, leaf 1092), (15, leaf 1123)],
  branch [(0, leaf 1159), (1, leaf 1160), (2, leaf 1161), (3, leaf 1162), (5, leaf 1163), (7, leaf 1164),
    (15, leaf 1165)],
  branch [(0, leaf 1166), (1, leaf 1167), (2, leaf 1168), (3, leaf 1169), (5, leaf 1170), (7, leaf 1171),
    (15, leaf 1149)],
  branch [(0, leaf 1172), (1, leaf 1173), (2, leaf 1174), (3, leaf 1175), (5, leaf 1176), (7, leaf 1177),
    (15, leaf 1178), (47, leaf 1179), (111, leaf 1180), (239, branch [(0, leaf 1798), (1, leaf 1799)]),
    (255, leaf 1135)],
  branch [(0, leaf 1181), (1, leaf 1182), (2, leaf 1183), (3, leaf 1184), (5, leaf 1185), (11, leaf
    1140)],
  branch [(0, leaf 1186), (1, leaf 1187), (3, leaf 1188), (128, branch [(0, leaf 1800), (1, leaf 1801),
    (3, leaf 1802), (7, leaf 1803), (15, leaf 1804)]), (129, branch [(0, leaf 1805), (1, leaf 1806), (3,
    leaf 1807)]), (130, branch [(0, leaf 1808), (1, leaf 1809)]), (131, branch [(0, leaf 1810), (1, leaf
    1811)]), (132, branch [(0, leaf 1800), (1, leaf 1812)]), (133, branch [(0, leaf 1813), (1, leaf
    1814)]), (134, branch [(0, leaf 1815), (1, leaf 1809)]), (135, branch [(0, leaf 1816), (1, leaf
    1817)]), (136, leaf 1189), (137, leaf 1190), (139, leaf 1191), (143, leaf 1192), (144, leaf 1193),
    (145, leaf 1194), (147, leaf 1195), (151, leaf 1196), (159, leaf 1197), (160, branch [(0, leaf 1800),
    (1, leaf 1818)]), (161, branch [(0, leaf 1805), (1, leaf 1819)]), (162, branch [(0, leaf 1808), (1,
    leaf 1809)]), (163, branch [(0, leaf 1810), (1, leaf 1811)]), (164, branch [(0, leaf 1800), (1, leaf
    1812)]), (165, branch [(0, leaf 1813), (1, leaf 1814)]), (166, branch [(0, leaf 1815), (1, leaf
    1809)]), (167, branch [(0, leaf 1816), (1, leaf 1817)]), (191, leaf 1198), (192, branch [(0, leaf
    1800), (1, leaf 1801), (3, leaf 1820)]), (193, branch [(0, leaf 1805), (1, leaf 1806), (3, leaf
    1807)]), (194, branch [(0, leaf 1808), (1, leaf 1809)]), (195, branch [(0, leaf 1810), (1, leaf
    1811)]), (196, branch [(0, leaf 1800), (1, leaf 1812)]), (197, branch [(0, leaf 1813), (1, leaf
    1814)]), (198, branch [(0, leaf 1815), (1, leaf 1809)]), (199, branch [(0, leaf 1816), (1, leaf
    1817)]), (224, branch [(0, leaf 1800), (1, leaf 1818)]), (225, branch [(0, leaf 1805), (1, leaf
    1819)]), (226, branch [(0, leaf 1808), (1, leaf 1809)]), (227, branch [(0, leaf 1810), (1, leaf
    1811)]), (228, branch [(0, leaf 1800), (1, leaf 1812)]), (229, branch [(0, leaf 1813), (1, leaf
    1814)]), (230, branch [(0, leaf 1815), (1, leaf 1809)]), (231, branch [(0, leaf 1816), (1, leaf
    1817)]), (255, leaf 1199)],
  branch [(0, leaf 1200), (1, leaf 1201), (3, leaf 1202), (7, leaf 1203), (15, leaf 1204), (31, leaf
    1205), (63, leaf 1206), (127, leaf 1207), (255, branch [(0, leaf 1821), (1, leaf 1822)])],
  branch [(0, leaf 1208), (1, leaf 1209), (3, leaf 1210), (7, leaf 1211), (15, leaf 1212), (31, leaf
    1213), (63, leaf 1214), (127, leaf 1215), (255, branch [(0, leaf 1823), (1, leaf 1824), (3, leaf
    1825), (7, leaf 1826)])],
  branch [(0, leaf 1216), (1, leaf 1217), (3, leaf 1218), (7, leaf 1219), (15, leaf 1220), (31, leaf
    1221), (63, leaf 1222), (127, leaf 1223), (255, branch [(0, leaf 1827), (1, leaf 1828)])],
  branch [(0, leaf 1224), (1, leaf 1225), (3, leaf 1226), (7, leaf 1227), (15, leaf 1228), (31, leaf
    1229), (63, leaf 1230), (127, leaf 1207), (255, branch [(0, leaf 1829), (1, leaf 1822)])],
  branch [(0, leaf 1231), (1, leaf 1232), (3, leaf 1233), (7, leaf 1234), (15, leaf 1235), (31, leaf
    1236), (63, leaf 1237), (127, leaf 1238), (255, branch [(0, leaf 1830), (1, leaf 1831)])],
  branch [(0, leaf 1238), (128, leaf 1239), (129, leaf 1240), (131, leaf 1241), (135, leaf 1242), (143,
    leaf 1243), (159, leaf 1244), (191, leaf 1245), (255, branch [(0, leaf 1832), (1, leaf 1833), (3, leaf
    1834), (7, leaf 1835)])],
  branch [(0, leaf 1246), (1, leaf 1247), (3, leaf 1248), (7, leaf 1249), (15, leaf 1250), (31, leaf
    1251), (63, leaf 1252), (127, leaf 1253), (255, branch [(0, leaf 1836), (1, leaf 1837)])],
  branch [(0, leaf 1254), (1, leaf 1255), (3, leaf 1256), (7, leaf 1257), (15, leaf 1258), (31, leaf
    1259), (63, leaf 1260), (127, leaf 1261), (255, branch [(0, leaf 1838), (1, leaf 1828)])],
  branch [(0, leaf 1231), (1, leaf 1232), (3, leaf 1233), (7, leaf 1262), (15, leaf 1263), (31, leaf
    1264), (63, leaf 1265), (127, leaf 1238), (255, branch [(0, leaf 1830), (1, leaf 1831)])],
  branch [(0, leaf 1266), (1, leaf 1267), (2, leaf 1268), (3, leaf 1269), (5, leaf 1270), (6, leaf 1271),
    (7, leaf 1272), (11, leaf 1273), (13, leaf 1274), (14, leaf 1275), (15, leaf 1276), (23, leaf 1277),
    (27, leaf 1278), (29, leaf 1279), (30, leaf 1280), (31, leaf 1281), (47, leaf 1282), (55, leaf 1283),
    (59, leaf 1284), (61, leaf 1285), (62, leaf 1286), (63, leaf 1287), (126, leaf 1288), (191, branch
    [(0, leaf 1839), (1, leaf 1840)]), (223, leaf 1289), (239, leaf 1290), (247, leaf 1291), (251, leaf
    1292), (253, leaf 1293), (254, leaf 1294), (255, branch [(0, leaf 1841), (1, leaf 1840), (2, leaf
    1842)])],
  branch [(0, leaf 1295), (1, leaf 1296), (2, leaf 1297), (3, leaf 1298), (5, leaf 1299), (6, leaf 1300),
    (7, leaf 1301), (11, leaf 1302), (13, leaf 1303), (14, leaf 1304), (15, leaf 1305), (23, leaf 1306),
    (27, leaf 1307), (29, leaf 1308), (30, leaf 1309), (31, leaf 1310), (47, leaf 1311), (55, leaf 1312),
    (59, leaf 1313), (61, leaf 1314), (62, leaf 1315), (63, leaf 1316), (95, leaf 1317), (111, leaf 1318),
    (126, leaf 1319), (191, leaf 1320), (223, leaf 1321), (239, branch [(0, leaf 1843), (1, leaf 1828)]),
    (247, leaf 1322), (251, leaf 1323), (253, leaf 1324), (254, leaf 1325), (255, branch [(0, leaf 1844),
    (1, leaf 1828), (2, leaf 1845)])],
  branch [(0, leaf 1326), (1, leaf 1327), (3, leaf 1328), (7, leaf 1329), (15, leaf 1330), (31, leaf
    1331), (63, leaf 1332), (127, leaf 1333), (128, branch [(0, leaf 1846), (1, leaf 1847), (3, leaf
    1848), (7, leaf 1849), (15, leaf 1850), (31, leaf 1851), (63, leaf 1852), (127, leaf 1853), (255, leaf
    1854), (511, branch [(0, leaf 430), (1, leaf 431)])]), (129, branch [(0, leaf 1855), (1, leaf 1856),
    (3, leaf 1857), (7, leaf 1858)]), (130, branch [(0, leaf 1859), (1, leaf 1860), (3, leaf 1861), (7,
    leaf 1862)]), (131, branch [(0, leaf 1863), (1, leaf 1864), (3, leaf 1865), (7, leaf 1866)]), (132,
    branch [(0, leaf 1846), (1, leaf 1847), (3, leaf 1867)]), (133, branch [(0, leaf 1868), (1, leaf
    1869), (3, leaf 1870)]), (134, branch [(0, leaf 1871), (1, leaf 1872)]), (135, branch [(0, leaf 1873),
    (1, leaf 1874)]), (136, branch [(0, leaf 1846), (1, leaf 1847), (3, leaf 1875)]), (137, branch [(0,
    leaf 1855), (1, leaf 1856), (3, leaf 1876)]), (138, branch [(0, leaf 1859), (1, leaf 1877)]), (139,
    branch [(0, leaf 1878), (1, leaf 1879)]), (140, branch [(0, leaf 1846), (1, leaf 1880)]), (141, branch
    [(0, leaf 1881), (1, leaf 1882)]), (142, branch [(0, leaf 1883), (1, leaf 1872)]), (143, branch [(0,
    leaf 1884), (1, leaf 1885)]), (144, branch [(0, leaf 1846), (1, leaf 1847), (3, leaf 1886)]), (145,
    branch [(0, leaf 1855), (1, leaf 1856), (3, leaf 1887)]), (146, branch [(0, leaf 1859), (1, leaf
    1888)]), (147, branch [(0, leaf 1863), (1, leaf 1889)]), (148, branch [(0, leaf 1846), (1, leaf
    1890)]), (149, branch [(0, leaf 1868), (1, leaf 1891)]), (150, branch [(0, leaf 1871), (1, leaf
    1872)]), (151, branch [(0, leaf 1892), (1, leaf 1874)]), (152, branch [(0, leaf 1846), (1, leaf
    1893)]), (153, branch [(0, leaf 1855), (1, leaf 1894)]), (154, branch [(0, leaf 1859), (1, leaf
    1877)]), (155, branch [(0, leaf 1895), (1, leaf 1879)]), (156, branch [(0, leaf 1846), (1, leaf
    1880)]), (157, branch [(0, leaf 1896), (1, leaf 1882)]), (158, branch [(0, leaf 1897), (1, leaf
    1872)]), (159, branch [(0, leaf 1898), (1, leaf 1899)]), (160, branch [(0, leaf 1846), (1, leaf 1847),
    (3, leaf 1848), (7, leaf 1900)]), (161, branch [(0, leaf 1855), (1, leaf 1856), (3, leaf 1857), (7,
    leaf 1858)]), (162, branch [(0, leaf 1859), (1, leaf 1860), (3, leaf 1861), (7, leaf 1862)]), (163,
    branch [(0, leaf 1863), (1, leaf 1864), (3, leaf 1865), (7, leaf 1866)]), (164, branch [(0, leaf
    1846), (1, leaf 1847), (3, leaf 1867)]), (165, branch [(0, leaf 1868), (1, leaf 1869), (3, leaf
    1870)]), (166, branch [(0, leaf 1871), (1, leaf 1872)]), (167, branch [(0, leaf 1873), (1, leaf
    1874)]), (168, branch [(0, leaf 1846), (1, leaf 1847), (3, leaf 1875)]), (169, branch [(0, leaf 1855),
    (1, leaf 1856), (3, leaf 1876)]), (170, branch [(0, leaf 1859), (1, leaf 1877)]), (171, branch [(0,
    leaf 1878), (1, leaf 1879)]), (172, branch [(0, leaf 1846), (1, leaf 1880)]), (173, branch [(0, leaf
    1881), (1, leaf 1882)]), (174, branch [(0, leaf 1883), (1, leaf 1872)]), (175, branch [(0, leaf 1901),
    (1, leaf 1885)]), (176, branch [(0, leaf 1846), (1, leaf 1847), (3, leaf 1886)]), (177, branch [(0,
    leaf 1855), (1, leaf 1856), (3, leaf 1887)]), (178, branch [(0, leaf 1859), (1, leaf 1888)]), (179,
    branch [(0, leaf 1863), (1, leaf 1889)]), (180, branch [(0, leaf 1846), (1, leaf 1890)]), (181, branch
    [(0, leaf 1868), (1, leaf 1891)]), (182, branch [(0, leaf 1871), (1, leaf 1872)]), (183, branch [(0,
    leaf 1902), (1, leaf 1874)]), (184, branch [(0, leaf 1846), (1, leaf 1893)]), (185, branch [(0, leaf
    1855), (1, leaf 1894)]), (186, branch [(0, leaf 1859), (1, leaf 1877)]), (187, branch [(0, leaf 1903),
    (1, leaf 1879)]), (188, branch [(0, leaf 1846), (1, leaf 1880)]), (189, branch [(0, leaf 1904), (1,
    leaf 1882)]), (190, branch [(0, leaf 1905), (1, leaf 1872)]), (191, branch [(0, leaf 1906), (1, leaf
    1907), (2, leaf 1908)]), (192, branch [(0, leaf 1846), (1, leaf 1847), (3, leaf 1848), (7, leaf
    1909)]), (193, branch [(0, leaf 1855), (1, leaf 1856), (3, leaf 1857), (7, leaf 1858)]), (194, branch
    [(0, leaf 1859), (1, leaf 1860), (3, leaf 1861), (7, leaf 1862)]), (195, branch [(0, leaf 1863), (1,
    leaf 1864), (3, leaf 1865), (7, leaf 1866)]), (196, branch [(0, leaf 1846), (1, leaf 1847), (3, leaf
    1867)]), (197, branch [(0, leaf 1868), (1, leaf 1869), (3, leaf 1870)]), (198, branch [(0, leaf 1871),
    (1, leaf 1872)]), (199, branch [(0, leaf 1873), (1, leaf 1874)]), (200, branch [(0, leaf 1846), (1,
    leaf 1847), (3, leaf 1875)]), (201, branch [(0, leaf 1855), (1, leaf 1856), (3, leaf 1876)]), (202,
    branch [(0, leaf 1859), (1, leaf 1877)]), (203, branch [(0, leaf 1878), (1, leaf 1879)]), (204, branch
    [(0, leaf 1846), (1, leaf 1880)]), (205, branch [(0, leaf 1881), (1, leaf 1882)]), (206, branch [(0,
    leaf 1883), (1, leaf 1872)]), (207, branch [(0, leaf 1884), (1, leaf 1885)]), (208, branch [(0, leaf
    1846), (1, leaf 1847), (3, leaf 1886)]), (209, branch [(0, leaf 1855), (1, leaf 1856), (3, leaf
    1887)]), (210, branch [(0, leaf 1859), (1, leaf 1888)]), (211, branch [(0, leaf 1863), (1, leaf
    1889)]), (212, branch [(0, leaf 1846), (1, leaf 1890)]), (213, branch [(0, leaf 1868), (1, leaf
    1891)]), (214, branch [(0, leaf 1871), (1, leaf 1872)]), (215, branch [(0, leaf 1892), (1, leaf
    1874)]), (216, branch [(0, leaf 1846), (1, leaf 1893)]), (217, branch [(0, leaf 1855), (1, leaf
    1894)]), (218, branch [(0, leaf 1859), (1, leaf 1877)]), (219, branch [(0, leaf 1895), (1, leaf
    1879)]), (220, branch [(0, leaf 1846), (1, leaf 1880)]), (221, branch [(0, leaf 1896), (1, leaf
    1882)]), (222, branch [(0, leaf 1897), (1, leaf 1872)]), (223, branch [(0, leaf 1910), (1, leaf 1899),
    (2, leaf 1911)]), (224, branch [(0, leaf 1846), (1, leaf 1847), (3, leaf 1848), (7, leaf 1900)]),
    (225, branch [(0, leaf 1855), (1, leaf 1856), (3, leaf 1857), (7, leaf 1858)]), (226, branch [(0, leaf
    1859), (1, leaf 1860), (3, leaf 1861), (7, leaf 1862)]), (227, branch [(0, leaf 1863), (1, leaf 1864),
    (3, leaf 1865), (7, leaf 1866)]), (228, branch [(0, leaf 1846), (1, leaf 1847), (3, leaf 1867)]),
    (229, branch [(0, leaf 1868), (1, leaf 1869), (3, leaf 1870)]), (230, branch [(0, leaf 1871), (1, leaf
    1872)]), (231, branch [(0, leaf 1873), (1, leaf 1874)]), (232, branch [(0, leaf 1846), (1, leaf 1847),
    (3, leaf 1875)]), (233, branch [(0, leaf 1855), (1, leaf 1856), (3, leaf 1876)]), (234, branch [(0,
    leaf 1859), (1, leaf 1877)]), (235, branch [(0, leaf 1878), (1, leaf 1879)]), (236, branch [(0, leaf
    1846), (1, leaf 1880)]), (237, branch [(0, leaf 1881), (1, leaf 1882)]), (238, branch [(0, leaf 1883),
    (1, leaf 1872)]), (239, branch [(0, leaf 1912), (1, leaf 1885), (2, leaf 1913)]), (240, branch [(0,
    leaf 1846), (1, leaf 1847), (3, leaf 1886)]), (241, branch [(0, leaf 1855), (1, leaf 1856), (3, leaf
    1887)]), (242, branch [(0, leaf 1859), (1, leaf 1888)]), (243, branch [(0, leaf 1863), (1, leaf
    1889)]), (244, branch [(0, leaf 1846), (1, leaf 1890)]), (245, branch [(0, leaf 1868), (1, leaf
    1891)]), (246, branch [(0, leaf 1871), (1, leaf 1872)]), (247, branch [(0, leaf 1914), (1, leaf 1874),
    (2, leaf 1915)]), (248, branch [(0, leaf 1846), (1, leaf 1893)]), (249, branch [(0, leaf 1855), (1,
    leaf 1894)]), (250, branch [(0, leaf 1859), (1, leaf 1877)]), (251, branch [(0, leaf 1916), (1, leaf
    1879), (2, leaf 1917)]), (252, branch [(0, leaf 1846), (1, leaf 1880)]), (253, branch [(0, leaf 1918),
    (1, leaf 1882), (2, leaf 1919)]), (254, branch [(0, leaf 1920), (1, leaf 1872), (2, leaf 1867)]),
    (255, branch [(0, leaf 1921), (1, leaf 1922), (3, leaf 1923), (128, leaf 1924), (384, branch [(0, leaf
    432), (1, leaf 433)]), (386, leaf 1925), (388, leaf 1926), (392, leaf 1927), (400, leaf 1928), (416,
    leaf 1929), (448, leaf 1930)])],
  branch [(0, leaf 1334), (1, leaf 1335), (3, leaf 1336), (7, leaf 1337), (15, leaf 1338), (31, leaf
    1339), (63, leaf 1340), (127, leaf 1341), (255, branch [(0, leaf 1931), (1, leaf 1932)])],
  branch [(0, leaf 1341), (128, leaf 1342), (129, leaf 1343), (131, leaf 1344), (135, leaf 1345), (143,
    leaf 1346), (159, leaf 1347)],
  branch [(0, leaf 1348), (1, leaf 1349), (3, leaf 1350), (7, leaf 1351), (15, leaf 1352)],
  branch [(0, leaf 1353), (1, leaf 1354), (3, leaf 1355), (7, leaf 1356), (15, leaf 1357), (31, leaf
    1358)],
  branch [(0, leaf 1359), (1, leaf 1360), (3, leaf 1361), (7, leaf 1362), (15, leaf 1363)],
  branch [(0, leaf 1364), (1, leaf 1365), (3, leaf 1366), (7, leaf 1367), (15, leaf 1368)],
  branch [(0, leaf 1369), (1, leaf 1370), (3, leaf 1371), (7, leaf 1372), (15, leaf 1373), (31, leaf
    1374), (63, leaf 1375), (127, leaf 1376), (255, branch [(0, leaf 1933), (1, leaf 1934)])],
  branch [(0, leaf 1377), (1, leaf 1378), (3, leaf 1379), (7, leaf 1380), (15, leaf 1381), (31, leaf
    1382)],
  branch [(0, leaf 1383), (1, leaf 1384), (3, leaf 1385), (7, leaf 1386), (15, leaf 1387), (31, leaf
    1347)],
  branch [(0, leaf 1388), (1, leaf 1389), (3, leaf 1390), (7, leaf 1391), (15, leaf 1392)],
  branch [(0, leaf 1342), (1, leaf 1343), (3, leaf 1344), (7, leaf 1345), (15, leaf 1368)],
  branch [(0, leaf 1369), (1, leaf 1370), (3, leaf 1371), (7, leaf 1393), (15, leaf 1394), (31, leaf
    1374), (63, leaf 1395), (127, leaf 1376), (255, branch [(0, leaf 1933), (1, leaf 1935)])],
  branch [(0, leaf 1377), (1, leaf 1378), (3, leaf 1379), (7, leaf 1380), (15, leaf 1381), (31, leaf
    1382)],
  branch [(0, leaf 1388), (1, leaf 1389), (3, leaf 1390), (7, leaf 1391), (15, leaf 1392)],
  branch [(0, leaf 1396), (1, leaf 1397), (3, leaf 1398), (7, leaf 1399), (15, leaf 1400), (31, leaf
    1401), (63, leaf 1402), (127, leaf 1403), (255, branch [(0, leaf 1936), (1, leaf 1937)])],
  branch [(0, leaf 1334), (1, leaf 1335), (3, leaf 1336), (7, leaf 1337), (15, leaf 1338), (31, leaf
    1339), (63, leaf 1340), (127, leaf 1341), (255, branch [(0, leaf 1931), (1, leaf 1932)])],
  branch [(0, leaf 1388), (1, leaf 1389), (3, leaf 1390), (7, leaf 1391), (15, leaf 1404), (31, leaf
    1405)],
  branch [(0, leaf 1342), (1, leaf 1343), (3, leaf 1344), (7, leaf 1345), (15, leaf 1346), (31, leaf
    1347)],
  branch [(0, leaf 1348), (1, leaf 1349), (3, leaf 1350), (7, leaf 1351), (15, leaf 1352)],
  branch [(0, leaf 1406), (1, leaf 1407), (3, leaf 1408), (7, leaf 1409), (15, leaf 1410)],
  branch [(0, leaf 1411), (1, leaf 1412), (3, leaf 1413), (7, leaf 1356), (15, leaf 1414), (31, leaf
    1358)],
  branch [(0, leaf 1415), (1, leaf 1416), (3, leaf 1417), (7, leaf 1418), (15, leaf 1363)],
  branch [(0, leaf 1419), (1, leaf 1420), (3, leaf 1421), (7, leaf 1422), (15, leaf 1368)],
  branch [(0, leaf 1353), (1, leaf 1354), (3, leaf 1355), (7, leaf 1423), (15, leaf 1357), (31, leaf
    1358)],
  branch [(0, leaf 1359), (1, leaf 1360), (3, leaf 1361), (7, leaf 1362), (15, leaf 1363)],
  branch [(0, leaf 1364), (1, leaf 1365), (3, leaf 1366), (7, leaf 1367), (15, leaf 1368)],
  branch [(0, leaf 1369), (1, leaf 1370), (3, leaf 1371), (7, leaf 1424), (15, leaf 1425), (31, leaf
    1374), (63, leaf 1426), (127, leaf 1376), (255, branch [(0, leaf 1933), (1, leaf 1934)])],
  branch [(0, leaf 1377), (1, leaf 1378), (3, leaf 1379), (7, leaf 1380), (15, leaf 1381), (31, leaf
    1382)],
  branch [(0, leaf 1383), (1, leaf 1384), (3, leaf 1385), (7, leaf 1386), (15, leaf 1387), (31, leaf
    1347)],
  branch [(0, leaf 1388), (1, leaf 1389), (3, leaf 1390), (7, leaf 1391), (15, leaf 1392)],
  branch [(0, leaf 1342), (1, leaf 1343), (3, leaf 1344), (7, leaf 1345), (15, leaf 1368)],
  branch [(0, leaf 1427), (1, leaf 1428), (2, leaf 1429), (3, leaf 1430), (5, leaf 1431), (7, leaf 1432),
    (15, leaf 1433)],
  branch [(0, leaf 1434), (1, leaf 1435), (2, leaf 1436), (3, leaf 1437), (5, leaf 1438), (7, leaf 1439),
    (15, leaf 1410)],
  branch [(0, leaf 1440), (1, leaf 1441), (2, leaf 1442), (3, leaf 1443), (5, leaf 1444), (7, leaf 1423),
    (15, leaf 1445), (47, leaf 1446), (111, leaf 1447), (239, branch [(0, leaf 1938), (1, leaf 1939)]),
    (255, leaf 1358)],
  branch [(0, leaf 1448), (1, leaf 1449), (2, leaf 1450), (3, leaf 1451), (5, leaf 1452), (11, leaf
    1363)],
  branch [(0, leaf 1453), (1, leaf 1454), (2, leaf 1455), (3, leaf 1456), (5, leaf 1457), (6, leaf 1458),
    (7, leaf 1459), (14, leaf 1368)],
  branch [(0, leaf 1460), (1, leaf 1461), (3, leaf 1462), (128, branch [(0, leaf 1940), (1, leaf 1941),
    (3, leaf 1942), (7, leaf 1943), (15, leaf 1944)]), (129, branch [(0, leaf 1945), (1, leaf 1946), (3,
    leaf 1947)]), (130, branch [(0, leaf 1948), (1, leaf 1949)]), (131, branch [(0, leaf 1950), (1, leaf
    1951)]), (132, branch [(0, leaf 1940), (1, leaf 1952)]), (133, branch [(0, leaf 1953), (1, leaf
    1954)]), (134, branch [(0, leaf 1955), (1, leaf 1949)]), (135, branch [(0, leaf 1956), (1, leaf
    1957)]), (136, leaf 1463), (137, leaf 1464), (139, leaf 1465), (143, leaf 1466), (144, leaf 1467),
    (145, leaf 1468), (147, leaf 1469), (151, leaf 1470), (159, leaf 1471), (160, branch [(0, leaf 1940),
    (1, leaf 1958)]), (161, branch [(0, leaf 1945), (1, leaf 1959)]), (162, branch [(0, leaf 1948), (1,
    leaf 1949)]), (163, branch [(0, leaf 1950), (1, leaf 1951)]), (164, branch [(0, leaf 1940), (1, leaf
    1952)]), (165, branch [(0, leaf 1953), (1, leaf 1954)]), (166, branch [(0, leaf 1955), (1, leaf
    1949)]), (167, branch [(0, leaf 1956), (1, leaf 1957)]), (191, leaf 1472), (192, branch [(0, leaf
    1940), (1, leaf 1941), (3, leaf 1960)]), (193, branch [(0, leaf 1945), (1, leaf 1946), (3, leaf
    1947)]), (194, branch [(0, leaf 1948), (1, leaf 1949)]), (195, branch [(0, leaf 1950), (1, leaf
    1951)]), (196, branch [(0, leaf 1940), (1, leaf 1952)]), (197, branch [(0, leaf 1953), (1, leaf
    1954)]), (198, branch [(0, leaf 1955), (1, leaf 1949)]), (199, branch [(0, leaf 1956), (1, leaf
    1957)]), (224, branch [(0, leaf 1940), (1, leaf 1958)]), (225, branch [(0, leaf 1945), (1, leaf
    1959)]), (226, branch [(0, leaf 1948), (1, leaf 1949)]), (227, branch [(0, leaf 1950), (1, leaf
    1951)]), (228, branch [(0, leaf 1940), (1, leaf 1952)]), (229, branch [(0, leaf 1953), (1, leaf
    1954)]), (230, branch [(0, leaf 1955), (1, leaf 1949)]), (231, branch [(0, leaf 1956), (1, leaf
    1957)]), (255, leaf 1473)],
  branch [(0, leaf 1474), (1, leaf 1475), (3, leaf 1476), (7, leaf 1106), (15, leaf 1477), (31, leaf
    1478)],
  branch [(0, leaf 1479), (1, leaf 1480), (3, leaf 1481), (7, leaf 1482), (15, leaf 1483), (31, leaf
    1484)],
  branch [(0, leaf 1485), (1, leaf 1486), (3, leaf 1487), (7, leaf 1488)],
  branch [(0, leaf 1489), (1, leaf 1490), (3, leaf 1491)],
  branch [(0, leaf 1485), (1, leaf 1486), (3, leaf 1487), (7, leaf 1492), (15, leaf 1493), (31, leaf
    1494)],
  branch [(0, leaf 1495), (1, leaf 1496), (3, leaf 1497), (7, leaf 1498)],
  branch [(0, leaf 1499), (1, leaf 1500), (3, leaf 1501), (7, leaf 1502), (15, leaf 1503), (31, leaf
    1504)],
  branch [(0, leaf 1505), (1, leaf 1506), (3, leaf 1507)],
  branch [(0, leaf 1508), (1, leaf 1509), (3, leaf 1491)],
  branch [(0, leaf 1474), (1, leaf 1475), (3, leaf 1476), (7, leaf 1106), (15, leaf 1477), (31, leaf
    1478)],
  branch [(0, leaf 1485), (1, leaf 1486), (3, leaf 1487), (7, leaf 1488)],
  branch [(0, leaf 1474), (1, leaf 1475), (3, leaf 1476), (7, leaf 1106), (15, leaf 1477), (31, leaf
    1478)],
  branch [(0, leaf 1479), (1, leaf 1480), (3, leaf 1481), (7, leaf 1482), (15, leaf 1483), (31, leaf
    1484)],
  branch [(0, leaf 1485), (1, leaf 1486), (3, leaf 1487), (7, leaf 1488)],
  branch [(0, leaf 1489), (1, leaf 1490), (3, leaf 1491)],
  branch [(0, leaf 1485), (1, leaf 1486), (3, leaf 1487), (7, leaf 1492), (15, leaf 1493), (31, leaf
    1494)],
  branch [(0, leaf 1495), (1, leaf 1496), (3, leaf 1497), (7, leaf 1498)],
  branch [(0, leaf 1510), (1, leaf 1511), (3, leaf 1512)],
  branch [(0, leaf 1499), (1, leaf 1513), (3, leaf 1514), (7, leaf 1153), (15, leaf 1154), (31, leaf
    1504)],
  branch [(0, leaf 1515), (1, leaf 1516), (3, leaf 1507)],
  branch [(0, leaf 1517), (1, leaf 1500), (2, leaf 1518), (3, leaf 1501), (7, leaf 1502), (15, leaf 1503),
    (31, leaf 1504)],
  branch [(0, leaf 1505), (1, leaf 1506), (3, leaf 1507)],
  branch [(0, leaf 1508), (1, leaf 1509), (3, leaf 1491)],
  branch [(0, leaf 1474), (1, leaf 1475), (3, leaf 1476), (7, leaf 1106), (15, leaf 1477), (31, leaf
    1478)],
  branch [(0, leaf 1485), (1, leaf 1486), (3, leaf 1487), (7, leaf 1488)]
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

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots0128
